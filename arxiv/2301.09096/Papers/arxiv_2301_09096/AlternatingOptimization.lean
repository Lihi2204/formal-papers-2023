module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charbel Bou Chaaya, Mohamad Assaad, Tijani
   Chahed, "Initial Access Optimization for RIS-assisted Millimeter Wave Wireless Networks",
   arXiv:2301.09096 (v1), https://arxiv.org/abs/2301.09096. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2301_09096.FirstSubproblem
public import Papers.arxiv_2301_09096.SecondSubproblem
import Mathlib.Tactic

/-!
# Alternating Optimization and Multi-Timeslot Initial Access

This module formalizes the alternating optimization algorithm combining the beam/zone selection
sub-problem and the RIS phase-shift sub-problem, proves monotonic objective increase,
finite-step stabilization, and convergence of the objective sequence, and formalizes the
multi-timeslot initial access weight-update procedure and its finite-timeslot termination guarantee
under standard Lean axioms. Concrete Section IV benchmark parameters, intended-domain non-vacuity,
the literal (P2) erratum counterexample, and a strictly improving alternating trajectory are
provided in `Papers.«arxiv-2301.09096».Benchmarks`.

## Main declarations

* `Papers.«arxiv-2301.09096».altObjective`,
  `Papers.«arxiv-2301.09096».altObjective_p2StackedVec`,
  `Papers.«arxiv-2301.09096».altObjective_indep_of_theta`:
  Joint objective function $f(\bm{v}, \bm{\theta}) = \sum_{q=1}^Q r_q w_q$, its coincidence with
  the initial access objective on stacked decision vectors $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$,
  and its invariance with respect to the RIS phase-shift vector $\bm{\theta}$.
* `Papers.«arxiv-2301.09096».IsAlternatingOptStep`,
  `Papers.«arxiv-2301.09096».IsAlternatingOptSeq`,
  `Papers.«arxiv-2301.09096».p1Objective_le_of_isP2RepairedOptimal_step`,
  `Papers.«arxiv-2301.09096».isAlternatingOptStep_of_subproblems`,
  `Papers.«arxiv-2301.09096».altObjective_step_a`,
  `Papers.«arxiv-2301.09096».altObjective_step_b`,
  `Papers.«arxiv-2301.09096».altObjective_step_le`:
  Single-step and full-trajectory predicates for alternating optimization between the repaired
  first sub-problem and the second sub-problem, direct sub-problem bridges, and the two-step chain
  of inequalities
  $f(\bm{v}^{k+1}, \bm{\theta}^{k+1}) \ge f(\bm{v}^k, \bm{\theta}^{k+1}) =
  f(\bm{v}^k, \bm{\theta}^k)$.
* `Papers.«arxiv-2301.09096».monotone_alternatingOpt_objective`,
  `Papers.«arxiv-2301.09096».alternatingOpt_objective_bddAbove`,
  `Papers.«arxiv-2301.09096».alternatingOpt_objective_tendsto`,
  `Papers.«arxiv-2301.09096».alternatingOpt_objective_eventually_const`,
  `Papers.«arxiv-2301.09096».exists_optimal_firstSubproblem`,
  `Papers.«arxiv-2301.09096».exists_alternatingOptSeq`:
  Monotonicity, upper boundedness, convergence in $\mathbb{R}$, finite-step stabilization, and
  existence of alternating optimization trajectories from any valid initial RIS phase shift when
  at least one candidate beam is available ($N > 0$).
* `Papers.«arxiv-2301.09096».updateZoneWeights`,
  `Papers.«arxiv-2301.09096».trace_p2MatrixF_updateZoneWeights_eq_sub`,
  `Papers.«arxiv-2301.09096».trace_p2MatrixF_updateZoneWeights_lt`,
  `Papers.«arxiv-2301.09096».remainingZones`,
  `Papers.«arxiv-2301.09096».remainingZones_nonempty_iff_trace_p2MatrixF_pos`,
  `Papers.«arxiv-2301.09096».card_remainingZones_updateZoneWeights_lt`,
  `Papers.«arxiv-2301.09096».initialAccess_terminates_le_numZones`:
  Multi-timeslot initial access diagonal weight-zeroing update (zeroing zone $q$'s diagonal entry
  $[\bm{F}]_{N+q, N+q}$ for activated zones, written shorthand $[\bm{F}]_{q,q} \gets 0$ in
  Algorithm 4), trace decrease identity
  $\mathrm{tr}(\bm{F}^+) = \mathrm{tr}(\bm{F}) - \sum_{q=1}^Q r_q w_q$, characterization of the
  loop condition $\mathrm{tr}(\bm{F}) > 0$, and termination in at most $Q$ timeslots.

## Source correspondence

* Section III-C (`\label{alg: alt}`, `\label{alg:acc}`, lines 297–347):
  - Algorithm 3 (lines 299–313): `IsAlternatingOptStep`, `IsAlternatingOptSeq`,
    `isP1Feasible_of_isP3Feasible_step`, `isP1Feasible_of_isP4Feasible_step`,
    `p1Objective_le_of_isP2RepairedOptimal_step`, `isAlternatingOptStep_of_subproblems`,
    `exists_optimal_firstSubproblem`, `exists_alternatingOptSeq`.
  - Proposition 1 and Eq. (16) (lines 317–327): `altObjective`, `altObjective_p2StackedVec`,
    `altObjective_indep_of_theta`, `altObjective_step_a`, `altObjective_step_b`,
    `altObjective_step_le`, `monotone_alternatingOpt_objective`,
    `alternatingOpt_objective_bddAbove`, `alternatingOpt_objective_tendsto`,
    `alternatingOpt_objective_eventually_const`.
  - Algorithm 4 (lines 330–347): `updateZoneWeights`,
    `trace_p2MatrixF_updateZoneWeights_eq_sub`, `trace_p2MatrixF_updateZoneWeights_le`,
    `trace_p2MatrixF_updateZoneWeights_lt`, `remainingZones`,
    `remainingZones_nonempty_iff_trace_p2MatrixF_pos`,
    `card_remainingZones_updateZoneWeights_lt`,
    `initialAccess_terminates_le_card_remainingZones`,
    `initialAccess_terminates_le_numZones`.
-/

public section

open Matrix Complex Filter
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2301_09096

/-! ### Joint Objective Function $f(\bm{v}, \bm{\theta})$ and Independence of $\bm{\theta}$ -/

/-- Joint alternating-optimization objective function
$f(\bm{v}, \bm{\theta}) = \sum_{q=1}^Q v_{N+q} w_q$ evaluated on a stacked decision vector
$\bm{v} \in \mathbb{R}^{N+Q+1}$ and an RIS phase-shift vector $\bm{\theta} \in \mathbb{R}^M$. -/
def altObjective {N Q M : ℕ} (w : Fin Q → ℝ) (v : P2Index N Q → ℝ) (_θ : Fin M → ℝ) : ℝ :=
  ∑ q : Fin Q, v (Sum.inl (Sum.inr q)) * w q

theorem altObjective_def {N Q M : ℕ} (w : Fin Q → ℝ) (v : P2Index N Q → ℝ) (θ : Fin M → ℝ) :
    altObjective w v θ = ∑ q : Fin Q, v (Sum.inl (Sum.inr q)) * w q := by
  rfl

/-- On any stacked decision vector $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$, the joint objective
$f(\bm{v}, \bm{\theta})$ equals the weighted covered-zone objective $\sum_{q=1}^Q r_q w_q$. -/
@[simp, grind =]
theorem altObjective_p2StackedVec {N Q M : ℕ}
    (w : Fin Q → ℝ) (y : Fin N → ℝ) (r : Fin Q → ℝ) (θ : Fin M → ℝ) :
    altObjective w (p2StackedVec y r) θ = p1Objective w r := by
  rw [altObjective_def, p1Objective_def]
  simp

/-- When the zone coverage vector $\bm{r} \in \{0, 1\}^Q$ is binary, the joint objective
$f(\bm{v}, \bm{\theta})$ on $\bm{v} = [\bm{y}^T, \bm{r}^T, 1]^T$ coincides with the lifted matrix
objective $\mathrm{Tr}(\bm{F} \bm{v}\bm{v}^T)$. -/
theorem altObjective_eq_p2Objective_of_isBinaryVec {N Q M : ℕ}
    (w : Fin Q → ℝ) (y : Fin N → ℝ) {r : Fin Q → ℝ} (hr : IsBinaryVec r) (θ : Fin M → ℝ) :
    altObjective w (p2StackedVec y r) θ =
      p2Objective w (p2RankOneMatrix (p2StackedVec y r)) := by
  rw [altObjective_p2StackedVec, p2Objective_stacked_of_isBinaryVec w y hr]

/-- The objective function $f(\bm{v}, \bm{\theta}) = \sum_{q=1}^Q r_q w_q$ is independent of the
RIS phase-shift vector $\bm{\theta}$:
$f(\bm{v}, \bm{\theta}_1) = f(\bm{v}, \bm{\theta}_2)$ for all $\bm{\theta}_1, \bm{\theta}_2$. -/
theorem altObjective_indep_of_theta {N Q M : ℕ}
    (w : Fin Q → ℝ) (v : P2Index N Q → ℝ) (θ₁ θ₂ : Fin M → ℝ) :
    altObjective w v θ₁ = altObjective w v θ₂ := by
  rfl

/-! ### Alternating Optimization Step, Trajectory, and Monotone Convergence -/

/-- Single iteration of the alternating optimization procedure between consecutive iterates
$(\bm{y}^k, \bm{r}^k, \bm{\theta}^k)$ and $(\bm{y}^{k+1}, \bm{r}^{k+1}, \bm{\theta}^{k+1})$:
- $(\bm{y}^k, \bm{r}^k, \bm{\theta}^k)$ is feasible at iteration $k$,
- updating the RIS phase shifts to $\bm{\theta}^{k+1}$ via the second sub-problem preserves
  feasibility of $(\bm{y}^k, \bm{r}^k)$ at $\bm{\theta}^{k+1}$,
- updating $(\bm{y}^{k+1}, \bm{r}^{k+1})$ via the first sub-problem at fixed $\bm{\theta}^{k+1}$
  produces a feasible pair maximizing the objective $\sum_{q=1}^Q r_q w_q$ among all pairs
  $(\bm{y}', \bm{r}')$ feasible at $\bm{\theta}^{k+1}$. -/
def IsAlternatingOptStep {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ) (w : Fin Q → ℝ)
    (y_curr y_next : Fin N → ℝ) (r_curr r_next : Fin Q → ℝ)
    (θ_curr θ_next : Fin M → ℝ) : Prop :=
  IsP1Feasible h_r G h_d b σ τ y_curr r_curr θ_curr ∧
    IsP1Feasible h_r G h_d b σ τ y_curr r_curr θ_next ∧
    IsP1Feasible h_r G h_d b σ τ y_next r_next θ_next ∧
    ∀ (y' : Fin N → ℝ) (r' : Fin Q → ℝ),
      IsP1Feasible h_r G h_d b σ τ y' r' θ_next →
        p1Objective w r' ≤ p1Objective w r_next

theorem isAlternatingOptStep_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ) (w : Fin Q → ℝ)
    (y_curr y_next : Fin N → ℝ) (r_curr r_next : Fin Q → ℝ)
    (θ_curr θ_next : Fin M → ℝ) :
    IsAlternatingOptStep h_r G h_d b σ τ w y_curr y_next r_curr r_next θ_curr θ_next ↔
      IsP1Feasible h_r G h_d b σ τ y_curr r_curr θ_curr ∧
        IsP1Feasible h_r G h_d b σ τ y_curr r_curr θ_next ∧
        IsP1Feasible h_r G h_d b σ τ y_next r_next θ_next ∧
        ∀ (y' : Fin N → ℝ) (r' : Fin Q → ℝ),
          IsP1Feasible h_r G h_d b σ τ y' r' θ_next →
            p1Objective w r' ≤ p1Objective w r_next :=
  Iff.rfl

/-- Full alternating optimization sequence
$\{(\bm{y}^k, \bm{r}^k, \bm{\theta}^k)\}_{k \in \mathbb{N}}$ in which every consecutive pair of
iterates satisfies `IsAlternatingOptStep`. -/
def IsAlternatingOptSeq {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ) (w : Fin Q → ℝ)
    (ySeq : ℕ → Fin N → ℝ) (rSeq : ℕ → Fin Q → ℝ) (θSeq : ℕ → Fin M → ℝ) : Prop :=
  ∀ k : ℕ,
    IsAlternatingOptStep h_r G h_d b σ τ w
      (ySeq k) (ySeq (k + 1)) (rSeq k) (rSeq (k + 1)) (θSeq k) (θSeq (k + 1))

theorem isAlternatingOptSeq_iff {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ) (w : Fin Q → ℝ)
    (ySeq : ℕ → Fin N → ℝ) (rSeq : ℕ → Fin Q → ℝ) (θSeq : ℕ → Fin M → ℝ) :
    IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq ↔
      ∀ k : ℕ,
        IsAlternatingOptStep h_r G h_d b σ τ w
          (ySeq k) (ySeq (k + 1)) (rSeq k) (rSeq (k + 1)) (θSeq k) (θSeq (k + 1)) :=
  Iff.rfl

/-- Every iterate $(\bm{y}^k, \bm{r}^k, \bm{\theta}^k)$ of an alternating optimization sequence is
feasible for the initial access problem. -/
theorem IsAlternatingOptSeq.isP1Feasible {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) (k : ℕ) :
    IsP1Feasible h_r G h_d b σ τ (ySeq k) (rSeq k) (θSeq k) :=
  (hSeq k).1

/-- At every iteration $k$, the previous beam and zone vectors $(\bm{y}^k, \bm{r}^k)$ remain
feasible under the updated RIS phase-shift vector $\bm{\theta}^{k+1}$. -/
theorem IsAlternatingOptSeq.isP1Feasible_theta_succ {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) (k : ℕ) :
    IsP1Feasible h_r G h_d b σ τ (ySeq k) (rSeq k) (θSeq (k + 1)) :=
  (hSeq k).2.1

/-- Every zone indicator iterate $\bm{r}^k$ in an alternating optimization sequence is a binary
vector in $\{0, 1\}^Q$. -/
theorem IsAlternatingOptSeq.isBinaryVec_rSeq {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) (k : ℕ) :
    IsBinaryVec (rSeq k) :=
  ((isP1Feasible_iff h_r G h_d b σ τ (ySeq k) (rSeq k) (θSeq k)).mp (hSeq.isP1Feasible k)).2.2.1

/-- Every beam indicator iterate $\bm{y}^k$ in an alternating optimization sequence is a binary
vector in $\{0, 1\}^N$. -/
theorem IsAlternatingOptSeq.isBinaryVec_ySeq {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) (k : ℕ) :
    IsBinaryVec (ySeq k) :=
  ((isP1Feasible_iff h_r G h_d b σ τ (ySeq k) (rSeq k) (θSeq k)).mp (hSeq.isP1Feasible k)).2.2.2.1

/-- Every beam indicator iterate $\bm{y}^k$ in an alternating optimization sequence activates at
least one base-station beam ($\sum_{n=1}^N y_n^k > 0$). -/
theorem IsAlternatingOptSeq.sum_ySeq_pos {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) (k : ℕ) :
    0 < ∑ n : Fin N, ySeq k n :=
  ((isP1Feasible_iff h_r G h_d b σ τ (ySeq k) (rSeq k) (θSeq k)).mp (hSeq.isP1Feasible k)).2.2.2.2

/-- Every RIS phase-shift iterate $\bm{\theta}^k$ in an alternating optimization sequence satisfies
$\bm{\theta}^k \in [0, 2\pi]^M$. -/
theorem IsAlternatingOptSeq.isValidPhaseShift_thetaSeq {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) (k : ℕ) :
    IsValidPhaseShift (θSeq k) :=
  ((isP1Feasible_iff h_r G h_d b σ τ (ySeq k) (rSeq k) (θSeq k)).mp (hSeq.isP1Feasible k)).2.1

/-- Second-subproblem bridge via the feasibility formulation: if $(\bm{y}^k, \bm{r}^k)$ is binary
with $\sum_{n=1}^N y_n^k > 0$, $\sigma \ne 0$, and the updated phase-shift vector
$\bm{\theta}^{k+1} \in [0, 2\pi]^M$ yields a feasible rank-one matrix
$\bm{T}(\bm{\theta}^{k+1}) = \overline{\bm{t}}\,\overline{\bm{t}}^H$ for the second sub-problem,
then $(\bm{y}^k, \bm{r}^k, \bm{\theta}^{k+1})$ is feasible for the initial access problem. -/
theorem isP1Feasible_of_isP3Feasible_step {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ : ℝ} (hσ : σ ≠ 0) {τ : ℝ}
    {y : Fin N → ℝ} (hy : IsBinaryVec y) (hy_pos : 0 < ∑ n : Fin N, y n)
    {r : Fin Q → ℝ} (hr : IsBinaryVec r) {θ_next : Fin M → ℝ} (hθ : IsValidPhaseShift θ_next)
    (hP3 : IsP3Feasible h_r G h_d b σ τ y r
      (p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ_next)))) :
    IsP1Feasible h_r G h_d b σ τ y r θ_next :=
  (isP3Feasible_p3RankOneMatrix_phaseConjVec_iff h_r G h_d b hσ τ hy hy_pos hr hθ).mp hP3

/-- Second-subproblem bridge via the residual SNR maximization formulation: if
$(\bm{y}^k, \bm{r}^k)$ is binary with $\sum_{n=1}^N y_n^k > 0$, $\sigma \ne 0$, and the updated
phase-shift vector $\bm{\theta}^{k+1} \in [0, 2\pi]^M$ together with some residual SNR vector
$\bm{\gamma} \in \mathbb{R}^Q$ is feasible for the residual SNR maximization problem, then
$(\bm{y}^k, \bm{r}^k, \bm{\theta}^{k+1})$ is feasible for the initial access problem. -/
theorem isP1Feasible_of_isP4Feasible_step {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ : ℝ} (hσ : σ ≠ 0) {τ : ℝ}
    {y : Fin N → ℝ} (hy : IsBinaryVec y) (hy_pos : 0 < ∑ n : Fin N, y n)
    {r : Fin Q → ℝ} (hr : IsBinaryVec r) {θ_next : Fin M → ℝ} (hθ : IsValidPhaseShift θ_next)
    {γ : Fin Q → ℝ}
    (hP4 : IsP4Feasible h_r G h_d b σ τ y r
      (p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ_next))) γ) :
    IsP1Feasible h_r G h_d b σ τ y r θ_next := by
  have hP3 : IsP3Feasible h_r G h_d b σ τ y r
      (p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ_next))) :=
    (exists_isP4Feasible_iff_isP3Feasible h_r G h_d b σ τ (nonneg_of_isBinaryVec hy) hr _).mp
      ⟨γ, hP4⟩
  exact isP1Feasible_of_isP3Feasible_step hσ hy hy_pos hr hθ hP3

/-- Repaired first-subproblem bridge: if $\sigma \ne 0$, $\bm{\theta}^{k+1} \in [0, 2\pi]^M$,
and the stacked rank-one matrix $\bm{V}^{k+1} = \bm{v}^{k+1}(\bm{v}^{k+1})^T$ is optimal for the
repaired first sub-problem at $\bm{\theta}^{k+1}$, then $(\bm{y}^{k+1}, \bm{r}^{k+1},
\bm{\theta}^{k+1})$ is feasible for the initial access problem and maximizes $\sum_{q=1}^Q r_q w_q$
over all pairs $(\bm{y}', \bm{r}')$ feasible at $\bm{\theta}^{k+1}$. -/
theorem p1Objective_le_of_isP2RepairedOptimal_step {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ : ℝ} (hσ : σ ≠ 0) {τ : ℝ}
    {w : Fin Q → ℝ} {θ_next : Fin M → ℝ} (hθ : IsValidPhaseShift θ_next)
    {y_next : Fin N → ℝ} {r_next : Fin Q → ℝ}
    (hP2Opt : IsP2RepairedOptimal h_r θ_next G h_d b σ τ w
      (p2RankOneMatrix (p2StackedVec y_next r_next))) :
    IsP1Feasible h_r G h_d b σ τ y_next r_next θ_next ∧
      ∀ (y' : Fin N → ℝ) (r' : Fin Q → ℝ),
        IsP1Feasible h_r G h_d b σ τ y' r' θ_next →
          p1Objective w r' ≤ p1Objective w r_next :=
  (isP1FixedThetaOptimal_iff ..).mp
    ((isP2RepairedOptimal_p2RankOneMatrix_stacked_iff h_r hθ G h_d b hσ τ w y_next r_next).mp
      hP2Opt)

/-- Combined Algorithm 3 step constructor from exact rank-one solutions of the residual-SNR second
sub-problem and the repaired first sub-problem. -/
theorem isAlternatingOptStep_of_subproblems {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ : ℝ} (hσ : σ ≠ 0) {τ : ℝ}
    {w : Fin Q → ℝ} {y_curr y_next : Fin N → ℝ} {r_curr r_next : Fin Q → ℝ}
    {θ_curr θ_next : Fin M → ℝ} {γ : Fin Q → ℝ}
    (hfeas_curr : IsP1Feasible h_r G h_d b σ τ y_curr r_curr θ_curr)
    (hθ_next : IsValidPhaseShift θ_next)
    (hP4 : IsP4Feasible h_r G h_d b σ τ y_curr r_curr
      (p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ_next))) γ)
    (hP2Opt : IsP2RepairedOptimal h_r θ_next G h_d b σ τ w
      (p2RankOneMatrix (p2StackedVec y_next r_next))) :
    IsAlternatingOptStep h_r G h_d b σ τ w y_curr y_next r_curr r_next θ_curr θ_next := by
  have ⟨_, _, hr_curr, hy_curr, hy_curr_pos⟩ := (isP1Feasible_iff ..).mp hfeas_curr
  have hfeas_mid : IsP1Feasible h_r G h_d b σ τ y_curr r_curr θ_next :=
    isP1Feasible_of_isP4Feasible_step hσ hy_curr hy_curr_pos hr_curr hθ_next hP4
  have ⟨hfeas_next, hopt_next⟩ :=
    p1Objective_le_of_isP2RepairedOptimal_step hσ hθ_next hP2Opt
  exact ⟨hfeas_curr, hfeas_mid, hfeas_next, hopt_next⟩

/-- First inequality step in the alternating optimization monotonicity proof:
$f(\bm{v}^k, \bm{\theta}^{k+1}) \le f(\bm{v}^{k+1}, \bm{\theta}^{k+1})$, which holds because
$\bm{v}^{k+1}$ is an optimal solution to the first sub-problem given $\bm{\theta}^{k+1}$ while
$\bm{v}^k$ is feasible given $\bm{\theta}^{k+1}$. -/
theorem altObjective_step_a {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) (k : ℕ) :
    altObjective w (p2StackedVec (ySeq k) (rSeq k)) (θSeq (k + 1)) ≤
      altObjective w (p2StackedVec (ySeq (k + 1)) (rSeq (k + 1))) (θSeq (k + 1)) := by
  simp only [altObjective_p2StackedVec]
  exact (hSeq k).2.2.2 (ySeq k) (rSeq k) (hSeq k).2.1

/-- Second equality step in the alternating optimization monotonicity proof:
$f(\bm{v}^k, \bm{\theta}^{k+1}) = f(\bm{v}^k, \bm{\theta}^k)$, which holds because the objective
function $f$ is independent of $\bm{\theta}$. -/
theorem altObjective_step_b {N Q M : ℕ}
    (w : Fin Q → ℝ) (ySeq : ℕ → Fin N → ℝ) (rSeq : ℕ → Fin Q → ℝ) (θSeq : ℕ → Fin M → ℝ)
    (k : ℕ) :
    altObjective w (p2StackedVec (ySeq k) (rSeq k)) (θSeq (k + 1)) =
      altObjective w (p2StackedVec (ySeq k) (rSeq k)) (θSeq k) :=
  altObjective_indep_of_theta w (p2StackedVec (ySeq k) (rSeq k)) (θSeq (k + 1)) (θSeq k)

/-- Combined single-iteration non-decreasing inequality
$f(\bm{v}^k, \bm{\theta}^k) \le f(\bm{v}^{k+1}, \bm{\theta}^{k+1})$ for the alternating
optimization objective. -/
theorem altObjective_step_le {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) (k : ℕ) :
    altObjective w (p2StackedVec (ySeq k) (rSeq k)) (θSeq k) ≤
      altObjective w (p2StackedVec (ySeq (k + 1)) (rSeq (k + 1))) (θSeq (k + 1)) := by
  rw [← altObjective_step_b w ySeq rSeq θSeq k]
  exact altObjective_step_a hSeq k

/-- Single-iteration non-decreasing inequality $\sum_{q=1}^Q r_q^k w_q \le
\sum_{q=1}^Q r_q^{k+1} w_q$ for the covered-zone objective along an alternating optimization
sequence. -/
theorem p1Objective_step_le {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) (k : ℕ) :
    p1Objective w (rSeq k) ≤ p1Objective w (rSeq (k + 1)) := by
  simpa only [altObjective_p2StackedVec] using altObjective_step_le hSeq k

/-- The objective sequence $k \mapsto f(\bm{v}^k, \bm{\theta}^k)$ generated by alternating
optimization is monotonically non-decreasing. -/
theorem monotone_alternatingOpt_objective {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) :
    Monotone (fun k : ℕ => altObjective w (p2StackedVec (ySeq k) (rSeq k)) (θSeq k)) :=
  monotone_nat_of_le_succ (altObjective_step_le hSeq)

/-- The covered-zone objective sequence $k \mapsto \sum_{q=1}^Q r_q^k w_q$ generated by
alternating optimization is monotonically non-decreasing. -/
theorem monotone_alternatingOpt_p1Objective {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) :
    Monotone (fun k : ℕ => p1Objective w (rSeq k)) :=
  monotone_nat_of_le_succ (p1Objective_step_le hSeq)

/-- For any binary zone indicator vector $\bm{r} \in \{0, 1\}^Q$ and arbitrary real weights
$\bm{w} \in \mathbb{R}^Q$, the objective $\sum_{q=1}^Q r_q w_q$ is bounded above by
$\sum_{q=1}^Q \max(w_q, 0)$. -/
theorem p1Objective_le_sum_max_zero_of_isBinaryVec {Q : ℕ}
    (w : Fin Q → ℝ) {r : Fin Q → ℝ} (hr : IsBinaryVec r) :
    p1Objective w r ≤ ∑ q : Fin Q, max (w q) 0 := by
  rw [p1Objective_def]
  refine Finset.sum_le_sum fun q _ => ?_
  rcases (isBinaryVec_iff r).mp hr q with h0 | h1
  · rw [h0, zero_mul]
    exact le_max_right (w q) 0
  · rw [h1, one_mul]
    exact le_max_left (w q) 0

/-- Every objective value $f(\bm{v}^k, \bm{\theta}^k)$ along an alternating optimization sequence
is bounded above by $\sum_{q=1}^Q \max(w_q, 0)$. -/
theorem alternatingOpt_objective_le_sum_max {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) (k : ℕ) :
    altObjective w (p2StackedVec (ySeq k) (rSeq k)) (θSeq k) ≤
      ∑ q : Fin Q, max (w q) 0 := by
  rw [altObjective_p2StackedVec]
  exact p1Objective_le_sum_max_zero_of_isBinaryVec w (hSeq.isBinaryVec_rSeq k)

/-- The range of objective values $\{f(\bm{v}^k, \bm{\theta}^k) \mid k \in \mathbb{N}\}$ along an
alternating optimization sequence is bounded above in $\mathbb{R}$. -/
theorem alternatingOpt_objective_bddAbove {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) :
    BddAbove (Set.range (fun k : ℕ =>
      altObjective w (p2StackedVec (ySeq k) (rSeq k)) (θSeq k))) := by
  refine ⟨∑ q : Fin Q, max (w q) 0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact alternatingOpt_objective_le_sum_max hSeq k

/-- Convergence of the alternating optimization algorithm: the sequence of objective values
$k \mapsto f(\bm{v}^k, \bm{\theta}^k)$ is monotonically non-decreasing and converges to a finite
limit $L \in \mathbb{R}$. -/
theorem alternatingOpt_objective_tendsto {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) :
    Monotone (fun k : ℕ => altObjective w (p2StackedVec (ySeq k) (rSeq k)) (θSeq k)) ∧
      ∃ L : ℝ,
        Tendsto (fun k : ℕ => altObjective w (p2StackedVec (ySeq k) (rSeq k)) (θSeq k))
          atTop (nhds L) :=
  ⟨monotone_alternatingOpt_objective hSeq,
    ⟨⨆ k : ℕ, altObjective w (p2StackedVec (ySeq k) (rSeq k)) (θSeq k),
      tendsto_atTop_ciSup (monotone_alternatingOpt_objective hSeq)
        (alternatingOpt_objective_bddAbove hSeq)⟩⟩

/-- The sequence of single-timeslot initial access objective values
$k \mapsto \sum_{q=1}^Q r_q^k w_q$ along an alternating optimization trajectory is monotonically
non-decreasing and converges in $\mathbb{R}$. -/
theorem alternatingOpt_p1Objective_tendsto {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) :
    Monotone (fun k : ℕ => p1Objective w (rSeq k)) ∧
      ∃ L : ℝ, Tendsto (fun k : ℕ => p1Objective w (rSeq k)) atTop (nhds L) := by
  simpa only [altObjective_p2StackedVec] using alternatingOpt_objective_tendsto hSeq

/-- Embeds a Boolean vector $b \in \{\mathrm{false}, \mathrm{true}\}^k$ into a binary real vector
in $\{0, 1\}^k$. -/
private def boolToBinaryVec {k : ℕ} (b : Fin k → Bool) (i : Fin k) : ℝ :=
  if b i then 1 else 0

private theorem isBinaryVec_boolToBinaryVec {k : ℕ} (b : Fin k → Bool) :
    IsBinaryVec (boolToBinaryVec b) := by
  rw [isBinaryVec_iff]
  intro i
  rw [boolToBinaryVec]
  cases b i
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem exists_boolToBinaryVec_eq_of_isBinaryVec {k : ℕ} {x : Fin k → ℝ}
    (hx : IsBinaryVec x) : ∃ b : Fin k → Bool, boolToBinaryVec b = x := by
  classical
  refine ⟨fun i => decide (x i = 1), ?_⟩
  ext i
  rw [boolToBinaryVec]
  rcases (isBinaryVec_iff x).mp hx i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Finite-step stabilization of the alternating optimization objective: because the binary zone
coverage vector $\bm{r}^k \in \{0, 1\}^Q$ ranges over at most $2^Q$ possible states, the
monotonically non-decreasing objective sequence $k \mapsto f(\bm{v}^k, \bm{\theta}^k)$ attains its
limiting value after finitely many iterations $K \in \mathbb{N}$. -/
theorem alternatingOpt_objective_eventually_const {M N_a N Q : ℕ}
    {h_r : Fin Q → Fin M → ℂ} {G : Matrix (Fin M) (Fin N_a) ℂ}
    {h_d : Fin Q → Fin N_a → ℂ} {b : Fin N → Fin N_a → ℂ} {σ τ : ℝ} {w : Fin Q → ℝ}
    {ySeq : ℕ → Fin N → ℝ} {rSeq : ℕ → Fin Q → ℝ} {θSeq : ℕ → Fin M → ℝ}
    (hSeq : IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      altObjective w (p2StackedVec (ySeq k) (rSeq k)) (θSeq k) =
        altObjective w (p2StackedVec (ySeq K) (rSeq K)) (θSeq K) := by
  classical
  let f : ℕ → ℝ := fun k => altObjective w (p2StackedVec (ySeq k) (rSeq k)) (θSeq k)
  let vals : Finset ℝ :=
    (Finset.univ.image (fun b : Fin Q → Bool => p1Objective w (boolToBinaryVec b))).filter
      (fun v => ∃ k : ℕ, f k = v)
  have hmem : ∀ k : ℕ, f k ∈ vals := by
    intro k
    rw [Finset.mem_filter, Finset.mem_image]
    rcases exists_boolToBinaryVec_eq_of_isBinaryVec (hSeq.isBinaryVec_rSeq k) with ⟨b, hb⟩
    refine ⟨⟨b, Finset.mem_univ b, ?_⟩, k, rfl⟩
    simp [f, hb]
  have hne : vals.Nonempty := ⟨f 0, hmem 0⟩
  have hmax_mem : vals.max' hne ∈ vals := Finset.max'_mem vals hne
  rcases (Finset.mem_filter.mp hmax_mem).2 with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  have hle₁ : f K ≤ f k := monotone_alternatingOpt_objective hSeq hk
  have hle₂ : f k ≤ f K := by
    rw [hK]
    exact Finset.le_max' vals (f k) (hmem k)
  exact le_antisymm hle₂ hle₁

/-! ### Existence of Optimal Subproblem Solutions and Alternating Optimization Trajectories -/

/-- For any fixed valid RIS phase-shift vector $\bm{\theta} \in [0, 2\pi]^M$ and nonempty beam
codebook ($N > 0$), the first sub-problem always admits an optimal binary beam and zone selection
pair $(\bm{y}^\star, \bm{r}^\star) \in \{0, 1\}^N \times \{0, 1\}^Q$ with
$\sum_{n=1}^N y_n^\star > 0$ maximizing $\sum_{q=1}^Q r_q w_q$ over all pairs feasible at
$\bm{\theta}$. -/
theorem exists_optimal_firstSubproblem {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ) (w : Fin Q → ℝ)
    (hN : 0 < N) {θ : Fin M → ℝ} (hθ : IsValidPhaseShift θ) :
    ∃ (y : Fin N → ℝ) (r : Fin Q → ℝ),
      IsP1Feasible h_r G h_d b σ τ y r θ ∧
        ∀ (y' : Fin N → ℝ) (r' : Fin Q → ℝ),
          IsP1Feasible h_r G h_d b σ τ y' r' θ → p1Objective w r' ≤ p1Objective w r := by
  classical
  let feasPairs : Finset ((Fin N → Bool) × (Fin Q → Bool)) :=
    Finset.univ.filter (fun p =>
      IsP1Feasible h_r G h_d b σ τ (boolToBinaryVec p.1) (boolToBinaryVec p.2) θ)
  have hone_bool : (boolToBinaryVec (fun _ : Fin N => true)) = (1 : Fin N → ℝ) := by
    ext n; rfl
  have hzero_bool_q : (boolToBinaryVec (fun _ : Fin Q => false)) = (0 : Fin Q → ℝ) := by
    ext q; rfl
  have hne : feasPairs.Nonempty := by
    refine ⟨((fun _ => true), (fun _ => false)), ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hone_bool, hzero_bool_q]
    exact isP1Feasible_all_beams_zero_zones hN h_r G h_d b σ τ hθ
  let objImg : Finset ℝ :=
    feasPairs.image (fun p => p1Objective w (boolToBinaryVec p.2))
  have hImg_ne : objImg.Nonempty := hne.image _
  have hmax_mem : objImg.max' hImg_ne ∈ objImg := Finset.max'_mem objImg hImg_ne
  rcases Finset.mem_image.mp hmax_mem with ⟨p_star, hp_mem, hp_eq⟩
  refine ⟨boolToBinaryVec p_star.1, boolToBinaryVec p_star.2,
    (Finset.mem_filter.mp hp_mem).2, fun y' r' hfeas' => ?_⟩
  rcases (isP1Feasible_iff h_r G h_d b σ τ y' r' θ).mp hfeas' with ⟨_, _, hr', hy', _⟩
  rcases exists_boolToBinaryVec_eq_of_isBinaryVec hy' with ⟨by', hby'⟩
  rcases exists_boolToBinaryVec_eq_of_isBinaryVec hr' with ⟨br', hbr'⟩
  have hp'_mem : (by', br') ∈ feasPairs := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [hby', hbr'] using hfeas'
  have hval_mem : p1Objective w r' ∈ objImg := by
    rw [← hbr']
    exact Finset.mem_image_of_mem _ hp'_mem
  rw [hp_eq]
  exact Finset.le_max' objImg (p1Objective w r') hval_mem

/-- From any valid initial RIS phase-shift vector $\bm{\theta}^0 \in [0, 2\pi]^M$ with $N > 0$
candidate beams, there exists an infinite alternating optimization trajectory
$\{(\bm{y}^k, \bm{r}^k, \bm{\theta}^k)\}_{k \in \mathbb{N}}$ with initial phase shifts
$\bm{\theta}^0$ satisfying `IsAlternatingOptSeq`. -/
theorem exists_alternatingOptSeq {M N_a N Q : ℕ}
    (h_r : Fin Q → Fin M → ℂ) (G : Matrix (Fin M) (Fin N_a) ℂ)
    (h_d : Fin Q → Fin N_a → ℂ) (b : Fin N → Fin N_a → ℂ) (σ τ : ℝ) (w : Fin Q → ℝ)
    (hN : 0 < N) {θ₀ : Fin M → ℝ} (hθ₀ : IsValidPhaseShift θ₀) :
    ∃ (ySeq : ℕ → Fin N → ℝ) (rSeq : ℕ → Fin Q → ℝ) (θSeq : ℕ → Fin M → ℝ),
      θSeq 0 = θ₀ ∧ IsAlternatingOptSeq h_r G h_d b σ τ w ySeq rSeq θSeq := by
  rcases exists_optimal_firstSubproblem h_r G h_d b σ τ w hN hθ₀ with
    ⟨y_star, r_star, hfeas, hopt⟩
  refine ⟨fun _ => y_star, fun _ => r_star, fun _ => θ₀, rfl, fun _ => ?_⟩
  exact ⟨hfeas, hfeas, hfeas, hopt⟩

/-! ### Multi-Timeslot Initial Access Procedure and Termination Guarantee -/

/-- Multi-timeslot zone weight update rule: for each zone $q \in \{1, \dots, Q\}$, if zone $q$ is
activated in the current timeslot ($r_q = 1$), its diagonal weight $[\bm{F}]_{N+q, N+q}$ in Eq. (13)
(written shorthand $[\bm{F}]_{q,q} \gets 0$ in Algorithm 4) is set to $0$; otherwise its weight
$w_q$ is preserved. -/
noncomputable def updateZoneWeights {Q : ℕ} (w r : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  if r q = 1 then 0 else w q

theorem updateZoneWeights_def {Q : ℕ} (w r : Fin Q → ℝ) :
    updateZoneWeights w r = fun q => if r q = 1 then 0 else w q := by rfl

@[simp, grind =]
theorem updateZoneWeights_apply {Q : ℕ} (w r : Fin Q → ℝ) (q : Fin Q) :
    updateZoneWeights w r q = if r q = 1 then 0 else w q := by rfl

/-- If zone $q$ is activated ($r_q = 1$), its updated weight is $0$. -/
theorem updateZoneWeights_of_activated {Q : ℕ}
    (w : Fin Q → ℝ) {r : Fin Q → ℝ} {q : Fin Q} (hq : r q = 1) :
    updateZoneWeights w r q = 0 := by simp [updateZoneWeights, hq]

/-- If zone $q$ is not activated ($r_q \ne 1$), its updated weight remains $w_q$. -/
theorem updateZoneWeights_of_not_activated {Q : ℕ}
    (w : Fin Q → ℝ) {r : Fin Q → ℝ} {q : Fin Q} (hq : r q ≠ 1) :
    updateZoneWeights w r q = w q := by simp [updateZoneWeights, hq]

/-- If $r_q = 0$, the updated weight of zone $q$ remains $w_q$. -/
theorem updateZoneWeights_of_eq_zero {Q : ℕ}
    (w : Fin Q → ℝ) {r : Fin Q → ℝ} {q : Fin Q} (hq : r q = 0) :
    updateZoneWeights w r q = w q :=
  updateZoneWeights_of_not_activated w (by linarith)

/-- The weight update preserves nonnegativity of zone weights. -/
theorem updateZoneWeights_nonneg {Q : ℕ}
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) (r : Fin Q → ℝ) (q : Fin Q) :
    0 ≤ updateZoneWeights w r q := by
  rw [updateZoneWeights_apply]; split_ifs; exacts [le_rfl, hw q]

/-- The updated zone weight never exceeds the previous zone weight when $w_q \ge 0$. -/
theorem updateZoneWeights_le {Q : ℕ}
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) (r : Fin Q → ℝ) (q : Fin Q) :
    updateZoneWeights w r q ≤ w q := by
  rw [updateZoneWeights_apply]; split_ifs; exacts [hw q, le_rfl]

/-- For a binary zone coverage vector $\bm{r} \in \{0, 1\}^Q$, the updated weight of zone $q$ is
given algebraically by $(1 - r_q) w_q$. -/
theorem updateZoneWeights_eq_one_sub_mul_of_isBinaryVec {Q : ℕ}
    (w : Fin Q → ℝ) {r : Fin Q → ℝ} (hr : IsBinaryVec r) (q : Fin Q) :
    updateZoneWeights w r q = (1 - r q) * w q := by
  rcases (isBinaryVec_iff r).mp hr q with h0 | h1
  · rw [updateZoneWeights_of_eq_zero w h0, h0, sub_zero, one_mul]
  · rw [updateZoneWeights_of_activated w h1, h1, sub_self, zero_mul]

/-- Exact trace reduction identity for the diagonal weight matrix $\bm{F}$ after one timeslot of
the initial access algorithm: for any binary zone coverage vector $\bm{r} \in \{0, 1\}^Q$,
$$\mathrm{tr}(\bm{F}(\bm{w}^+)) = \mathrm{tr}(\bm{F}(\bm{w})) - \sum_{q=1}^Q r_q w_q.$$ -/
theorem trace_p2MatrixF_updateZoneWeights_eq_sub {N Q : ℕ}
    (w : Fin Q → ℝ) {r : Fin Q → ℝ} (hr : IsBinaryVec r) :
    (p2MatrixF (updateZoneWeights w r) : Matrix (P2Index N Q) (P2Index N Q) ℝ).trace =
      (p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ).trace - p1Objective w r := by
  rw [trace_p2MatrixF, trace_p2MatrixF, p1Objective_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [updateZoneWeights_eq_one_sub_mul_of_isBinaryVec w hr q]; ring

/-- When all zone weights are nonnegative ($w_q \ge 0$), updating the diagonal matrix $\bm{F}$
cannot increase its trace: $\mathrm{tr}(\bm{F}(\bm{w}^+)) \le \mathrm{tr}(\bm{F}(\bm{w}))$. -/
theorem trace_p2MatrixF_updateZoneWeights_le {N Q : ℕ}
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) (r : Fin Q → ℝ) :
    (p2MatrixF (updateZoneWeights w r) : Matrix (P2Index N Q) (P2Index N Q) ℝ).trace ≤
      (p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ).trace := by
  rw [trace_p2MatrixF, trace_p2MatrixF]
  exact Finset.sum_le_sum fun q _ => updateZoneWeights_le hw r q

/-- Strict trace decrease: when all zone weights are nonnegative ($w_q \ge 0$), $\bm{r} \in
\{0, 1\}^Q$ is binary, and at least one zone with positive weight $w_q > 0$ is activated
($r_q = 1$), the trace of $\bm{F}$ strictly decreases:
$\mathrm{tr}(\bm{F}(\bm{w}^+)) < \mathrm{tr}(\bm{F}(\bm{w}))$. -/
theorem trace_p2MatrixF_updateZoneWeights_lt {N Q : ℕ}
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) {r : Fin Q → ℝ} (hr : IsBinaryVec r)
    (hact : ∃ q : Fin Q, 0 < w q ∧ r q = 1) :
    (p2MatrixF (updateZoneWeights w r) : Matrix (P2Index N Q) (P2Index N Q) ℝ).trace <
      (p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ).trace := by
  rw [trace_p2MatrixF_updateZoneWeights_eq_sub w hr, sub_lt_self_iff, p1Objective_def]
  rcases hact with ⟨q₀, hwq₀, hrq₀⟩
  have hpos : 0 < r q₀ * w q₀ := by rw [hrq₀, one_mul]; exact hwq₀
  exact Finset.sum_pos' (fun q _ => mul_nonneg (nonneg_of_isBinaryVec hr q) (hw q))
    ⟨q₀, Finset.mem_univ q₀, hpos⟩

/-- Finite set of remaining uncovered zones with strictly positive user weight $w_q > 0$. -/
noncomputable def remainingZones {Q : ℕ} (w : Fin Q → ℝ) : Finset (Fin Q) :=
  Finset.univ.filter (fun q => 0 < w q)

theorem remainingZones_def {Q : ℕ} (w : Fin Q → ℝ) :
    remainingZones w = Finset.univ.filter (fun q => 0 < w q) := by rfl

@[simp, grind =]
theorem mem_remainingZones_iff {Q : ℕ} (w : Fin Q → ℝ) (q : Fin Q) :
    q ∈ remainingZones w ↔ 0 < w q := by simp [remainingZones]

/-- When all zone weights are nonnegative ($w_q \ge 0$), the set of remaining zones with $w_q > 0$
is nonempty if and only if the while-loop condition $\mathrm{tr}(\bm{F}) > 0$ holds. -/
theorem remainingZones_nonempty_iff_trace_p2MatrixF_pos {N Q : ℕ}
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) :
    (remainingZones w).Nonempty ↔
      0 < (p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ).trace := by
  rw [trace_p2MatrixF]
  constructor
  · rintro ⟨q₀, hq₀⟩
    rw [mem_remainingZones_iff] at hq₀
    exact Finset.sum_pos' (fun q _ => hw q) ⟨q₀, Finset.mem_univ q₀, hq₀⟩
  · intro hsum
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ q : Fin Q, w q = 0 := by
      intro q
      have hnot : q ∉ remainingZones w := by rw [hne]; exact Finset.notMem_empty q
      rw [mem_remainingZones_iff, not_lt] at hnot
      exact le_antisymm hnot (hw q)
    have hsum_zero : (∑ q : Fin Q, w q) = 0 := Finset.sum_eq_zero fun q _ => hzero q
    linarith

/-- When all zone weights are nonnegative ($w_q \ge 0$), all zones with positive weight have been
covered ($\mathrm{remainingZones}(\bm{w}) = \emptyset$) if and only if $\mathrm{tr}(\bm{F}) = 0$. -/
theorem remainingZones_eq_empty_iff_trace_p2MatrixF_eq_zero {N Q : ℕ}
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) :
    remainingZones w = ∅ ↔
      (p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ).trace = 0 := by
  have htrace_nonneg : 0 ≤ (p2MatrixF w : Matrix (P2Index N Q) (P2Index N Q) ℝ).trace := by
    rw [trace_p2MatrixF]; exact Finset.sum_nonneg fun q _ => hw q
  rw [← Finset.not_nonempty_iff_eq_empty,
    remainingZones_nonempty_iff_trace_p2MatrixF_pos (N := N) hw, not_lt]
  exact ⟨fun h => le_antisymm h htrace_nonneg, fun h => by linarith⟩

/-- Updating zone weights preserves or shrinks the set of remaining uncovered zones. -/
theorem remainingZones_updateZoneWeights_subset {Q : ℕ} (w r : Fin Q → ℝ) :
    remainingZones (updateZoneWeights w r) ⊆ remainingZones w := by
  intro q hq
  rw [mem_remainingZones_iff, updateZoneWeights_apply] at hq
  rw [mem_remainingZones_iff]
  split_ifs at hq
  · exact (lt_irrefl (0 : ℝ) hq).elim
  · exact hq

/-- Whenever at least one zone $q$ with positive weight $w_q > 0$ is activated ($r_q = 1$), the set
of remaining zones strictly shrinks:
$\mathrm{remainingZones}(\bm{w}^+) \subset \mathrm{remainingZones}(\bm{w})$. -/
theorem remainingZones_updateZoneWeights_ssubset {Q : ℕ}
    (w r : Fin Q → ℝ) (hact : ∃ q : Fin Q, 0 < w q ∧ r q = 1) :
    remainingZones (updateZoneWeights w r) ⊂ remainingZones w := by
  rw [Finset.ssubset_iff_of_subset (remainingZones_updateZoneWeights_subset w r)]
  rcases hact with ⟨q₀, hwq₀, hrq₀⟩
  refine ⟨q₀, (mem_remainingZones_iff w q₀).mpr hwq₀, ?_⟩
  rw [mem_remainingZones_iff, updateZoneWeights_of_activated w hrq₀]
  exact lt_irrefl 0

/-- Whenever at least one zone $q$ with positive weight $w_q > 0$ is activated ($r_q = 1$), the
number of remaining uncovered zones strictly decreases by at least $1$. -/
theorem card_remainingZones_updateZoneWeights_lt {Q : ℕ}
    (w r : Fin Q → ℝ) (hact : ∃ q : Fin Q, 0 < w q ∧ r q = 1) :
    (remainingZones (updateZoneWeights w r)).card < (remainingZones w).card :=
  Finset.card_lt_card (remainingZones_updateZoneWeights_ssubset w r hact)

/-- Along any multi-timeslot initial access execution $\bm{w}^{t+1} =
\mathrm{updateZoneWeights}(\bm{w}^t, \bm{r}^t)$ in which each active timeslot $t < T$ activates at
least one remaining zone with positive weight, the number of remaining zones after $T$ timeslots
satisfies $|\mathrm{remainingZones}(\bm{w}^T)| + T \le |\mathrm{remainingZones}(\bm{w}^0)|$. -/
theorem card_remainingZones_add_timeslots_le {Q : ℕ}
    (wSeq rSeq : ℕ → Fin Q → ℝ)
    (hstep : ∀ t : ℕ, wSeq (t + 1) = updateZoneWeights (wSeq t) (rSeq t))
    {T : ℕ} (hact : ∀ t < T, ∃ q : Fin Q, 0 < wSeq t q ∧ rSeq t q = 1) :
    (remainingZones (wSeq T)).card + T ≤ (remainingZones (wSeq 0)).card := by
  induction T with
  | zero => simp
  | succ t ih =>
    have ih' := ih (fun s hs => hact s (Nat.lt_succ_of_lt hs))
    have hlt : (remainingZones (wSeq (t + 1))).card < (remainingZones (wSeq t)).card := by
      rw [hstep t]
      exact card_remainingZones_updateZoneWeights_lt (wSeq t) (rSeq t) (hact t (Nat.lt_succ_self t))
    omega

/-- Any multi-timeslot initial access execution that activates at least one positive-weight zone in
each active timeslot terminates in at most $|\mathrm{remainingZones}(\bm{w}^0)|$ timeslots. -/
theorem initialAccess_terminates_le_card_remainingZones {Q : ℕ}
    (wSeq rSeq : ℕ → Fin Q → ℝ)
    (hstep : ∀ t : ℕ, wSeq (t + 1) = updateZoneWeights (wSeq t) (rSeq t))
    {T : ℕ} (hact : ∀ t < T, ∃ q : Fin Q, 0 < wSeq t q ∧ rSeq t q = 1) :
    T ≤ (remainingZones (wSeq 0)).card := by
  have h := card_remainingZones_add_timeslots_le wSeq rSeq hstep hact
  omega

/-- Any multi-timeslot initial access execution that activates at least one positive-weight zone in
each active timeslot terminates in at most $Q$ timeslots. -/
theorem initialAccess_terminates_le_numZones {Q : ℕ}
    (wSeq rSeq : ℕ → Fin Q → ℝ)
    (hstep : ∀ t : ℕ, wSeq (t + 1) = updateZoneWeights (wSeq t) (rSeq t))
    {T : ℕ} (hact : ∀ t < T, ∃ q : Fin Q, 0 < wSeq t q ∧ rSeq t q = 1) :
    T ≤ Q := by
  calc
    T ≤ (remainingZones (wSeq 0)).card :=
      initialAccess_terminates_le_card_remainingZones wSeq rSeq hstep hact
    _ ≤ (Finset.univ : Finset (Fin Q)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = Q := Finset.card_fin Q

end Papers.arxiv_2301_09096
