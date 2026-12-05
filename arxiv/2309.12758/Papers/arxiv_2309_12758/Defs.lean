module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v1, https://arxiv.org/abs/2309.12758v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.MomentDuality.GelbrichBall
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Problem Formulation, Ambiguity Sets, and Closed-Loop Definitions for DRMPC

Formalization of the core mathematical objects, cost functions, Gelbrich distributionally
robust ambiguity sets, closed-loop trajectories, and standing technical assumptions of Robert D.
McAllister and Peyman Mohajerin Esfahani, *Distributionally Robust Model Predictive Control:
Closed-loop Guarantees and Scalable Algorithms*, `arXiv:2309.12758v1` (`paper.tex`, Sections 2–3),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».openLoopState`, `stackedA`, `stackedB`, `stackedG`: discrete-time
  linear dynamics $x^+ = A x + B u + G w$ and stacked $N$-step state trajectory matrices.
- `Papers.«arxiv-2309.12758».causalPolicySpace`, `policyInput`, `feasiblePolicies`,
  `feasibleSet`, `jointFeasibleSet`: causal disturbance-feedback parameterization $\Theta$,
  affine input map $\mathbf{u} = \mathbf{M}\mathbf{w} + \mathbf{v}$, robust policy constraint
  set $\Pi(x)$, state feasible set $\mathcal{X}$, and joint feasible set $\mathcal{Z}$.
- `Papers.«arxiv-2309.12758».stageCost`, `terminalCost`, `detHorizonCost`, `costMatrixHx`,
  `costMatrixHu`, `costMatrixHw`, `paramHorizonCost`, `expectedCostL`: quadratic stage/terminal
  costs $\ell(x, u)$ and $V_f(x)$, deterministic cost $\Phi$, square-root factor matrices
  $H_x, H_u, H_w$, parameterized cost $J(x, \theta, \mathbf{w})$, and quadratic-trace expected
  objective $L(x, \theta, \mathbf{\Sigma})$.
- `Papers.«arxiv-2309.12758».zeroMeanMeasures`, `secondMomentMatrix`, `gelbrichAmbiguitySet`,
  `compatibleAmbiguityParams`, `blockDiagCov`, `horizonGelbrichSet`, `horizonAmbiguitySet`,
  `worstCaseCost`, `optimalValue`, `optimalPolicySet`, `worstCaseStageTrace`: zero-mean
  probability distributions $\mathcal{M}(\mathbb{W})$, Gelbrich ambiguity sets $\mathcal{P}_d$
  and $\mathcal{P}_d^N$, compatible ambiguity parameters $\mathcal{D}$, worst-case objective
  $V_d(x, \theta)$, optimal value $V_d^0(x)$, and minimizer set $\theta_d^0(x)$.
- `Papers.«arxiv-2309.12758».firstInput`, `firstInputSet`, `IsPointwiseOptimalControl`,
  `IsDRMPCControlLaw`, `closedLoopStep`, `closedLoopTraj`, `seqInfNorm`, `infiniteAmbiguitySet`,
  `IsRPI`, `avgClosedLoopCost`, `iidSmallBallMeasures`, `IsClassK`,
  `IsBorelMeasurableSetValued`: closed-loop DRMPC control law $\kappa_d$, closed-loop trajectory
  $\phi_d(k; x, \mathbf{w}_\infty)$, robust positive invariance, expected time-average stage cost
  $\mathcal{J}_k(x, d, \mathbb{P})$, infinite-horizon disturbance distribution classes
  $\mathcal{P}_d^\infty$ and $\mathcal{Q}$, class $\mathcal{K}$ comparison functions, and Borel
  measurability of set-valued mappings.
- `Papers.«arxiv-2309.12758».DynamicsRegularities`, `PosSemidefCost`, `TerminalCostConstraint`,
  `PosDefStageCost`, `dareGain`, `DARETerminalCost`: standing assumptions (`as:convex`,
  `as:cost`, `as:term`, `as:track`, `as:term_lqr`).

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v1`):

- Notation (`paper.tex:207`, `1267`): `IsClassK`, `IsBorelMeasurableSetValued`.
- Equations `\eqref{eq:f}`–`\eqref{eq:bbZ}` (`paper.tex:215-221`): `openLoopState`.
- Assumption 2.1 (`\label{as:convex}`, `paper.tex:229-237`): `DynamicsRegularities`,
  `IsAdmissibleDisturbanceSeq`.
- Equations `\eqref{eq:feedbackaffine}`–`\eqref{eq:bfx}` and sets $\Theta, \Pi(x), \mathcal{X}$
  (`paper.tex:241-273`): `causalPolicySpace`, `policyInput`, `stackedA`, `stackedB`, `stackedG`,
  `feasiblePolicies`, `feasibleSet`, `jointFeasibleSet`.
- Assumption 2.2 (`\label{as:cost}`, `paper.tex:284-286`) and costs $\ell, V_f, \Phi, J, L$
  (`\eqref{eq:L_obj}`, `paper.tex:280-307`): `PosSemidefCost`, `stageCost`, `terminalCost`,
  `detHorizonCost`, `costMatrixHx`, `costMatrixHu`, `costMatrixHw`, `paramHorizonCost`,
  `expectedCostL`.
- Ambiguity sets $\mathcal{M}(\mathbb{W}), \mathbb{B}_d, \mathcal{P}_d, \mathcal{D},
  \mathcal{P}_d^N, \mathbb{B}_d^N$ and DRO problem `\eqref{eq:V_d}`–`\eqref{eq:dro}`
  (`paper.tex:299-370`): `zeroMeanMeasures`, `secondMomentMatrix`, `gelbrichAmbiguitySet`,
  `compatibleAmbiguityParams`, `blockDiagCov`, `horizonGelbrichSet`, `horizonAmbiguitySet`,
  `worstCaseCost`, `optimalValue`, `optimalPolicySet`.
- Closed-loop system `\eqref{eq:cl}`, $\mathcal{P}_d^\infty$, Definition 3.1 (RPI), and
  $\mathcal{J}_k, \mathcal{Q}$ (`paper.tex:383-413`, `489-491`): `firstInput`, `firstInputSet`,
  `IsPointwiseOptimalControl`, `IsDRMPCControlLaw`, `closedLoopStep`, `closedLoopTraj`,
  `seqInfNorm`, `infiniteAmbiguitySet`, `IsRPI`, `avgClosedLoopCost`, `iidSmallBallMeasures`.
- Assumptions 3.1 (`\label{as:term}`, `paper.tex:418-424`), 3.2 (`\label{as:track}`,
  `paper.tex:441-443`), and 3.3 (`\label{as:term_lqr}`, `paper.tex:468-474`):
  `TerminalCostConstraint`, `PosDefStageCost`, `dareGain`, `DARETerminalCost`.

## Formalization notes

None in this module (see `Papers/arxiv-2309.12758/README.md` under `## Formalization Notes` for
Appendix B and Remark 3.1 notes).
-/

public section

namespace Papers.arxiv_2309_12758

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators MatrixOrder

/-! ### Euclidean state, input, disturbance, and stacked trajectory carriers -/

/-- State space $\mathbb{R}^n$ equipped with the Euclidean $L^2$ norm. -/
abbrev StateSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Input space $\mathbb{R}^m$ equipped with the Euclidean $L^2$ norm. -/
abbrev InputSpace (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- Disturbance space $\mathbb{R}^q$ equipped with the Euclidean $L^2$ norm. -/
abbrev DistSpace (q : ℕ) : Type := EuclideanSpace ℝ (Fin q)

/-- Stacked horizon input vector space $\mathbb{R}^{N m}$ with Euclidean $L^2$ norm. -/
abbrev StackedInput (N m : ℕ) : Type := EuclideanSpace ℝ (Fin N × Fin m)

/-- Stacked horizon disturbance vector space $\mathbb{R}^{N q}$ with Euclidean $L^2$ norm. -/
abbrev StackedDist (N q : ℕ) : Type := EuclideanSpace ℝ (Fin N × Fin q)

/-- Disturbance-feedback parameter pair $\theta = (\mathbf{M}, \mathbf{v}) \in
\mathbb{R}^{N m \times N q} \times \mathbb{R}^{N m}$. -/
abbrev PolicyParam (N m q : ℕ) : Type :=
  Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ × StackedInput N m

/-- Ambiguity parameter pair $d = (\varepsilon, \widehat{\Sigma}) \in \mathbb{R} \times
\mathbb{R}^{q \times q}$. -/
abbrev AmbiguityParam (q : ℕ) : Type := ℝ × Matrix (Fin q) (Fin q) ℝ

/-- Flatten a horizon sequence $w : \mathrm{Fin}\,N \to \mathbb{R}^d$ into a stacked Euclidean
vector in $\mathbb{R}^{N d}$. -/
noncomputable def stackSeq {N d : ℕ} (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 fun p : Fin N × Fin d ↦ (w p.1).ofLp p.2

theorem stackSeq_def {N d : ℕ} (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    stackSeq w = WithLp.toLp 2 fun p : Fin N × Fin d ↦ (w p.1).ofLp p.2 := by
  rfl

@[simp, grind =]
theorem stackSeq_apply {N d : ℕ} (w : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin N)
    (i : Fin d) : (stackSeq w).ofLp (k, i) = (w k).ofLp i := by
  rfl

/-- Extract the $k$-th slice in $\mathbb{R}^d$ from a stacked Euclidean vector in
$\mathbb{R}^{N d}$. -/
noncomputable def unstackSeq {N d : ℕ} (z : EuclideanSpace ℝ (Fin N × Fin d)) (k : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ z.ofLp (k, i)

theorem unstackSeq_def {N d : ℕ} (z : EuclideanSpace ℝ (Fin N × Fin d)) (k : Fin N) :
    unstackSeq z k = WithLp.toLp 2 fun i : Fin d ↦ z.ofLp (k, i) := by
  rfl

@[simp, grind =]
theorem unstackSeq_apply {N d : ℕ} (z : EuclideanSpace ℝ (Fin N × Fin d)) (k : Fin N)
    (i : Fin d) : (unstackSeq z k).ofLp i = z.ofLp (k, i) := by
  rfl

@[simp]
theorem unstackSeq_stackSeq {N d : ℕ} (w : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin N) :
    unstackSeq (stackSeq w) k = w k := by
  ext i; rfl

@[simp]
theorem stackSeq_unstackSeq {N d : ℕ} (z : EuclideanSpace ℝ (Fin N × Fin d)) :
    stackSeq (unstackSeq z) = z := by
  ext ⟨k, i⟩; rfl

/-! ### Open-loop linear dynamics, disturbance-feedback policies, and feasible sets -/

section OpenLoop
variable {n m q N : ℕ}

/-- Recursive open-loop state trajectory $x(k)$ for $k \in \{0, \dots, N\}$ driven by initial
state $x \in \mathbb{R}^n$, input sequence $u$, and disturbance sequence $w$ under
$x^+ = A x + B u + G w$. -/
noncomputable def openLoopState (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n) (u : Fin N → InputSpace m)
    (w : Fin N → DistSpace q) (k : Fin (N + 1)) : StateSpace n :=
  Fin.induction x
    (fun i xi ↦ A.toEuclideanLin xi + B.toEuclideanLin (u i) + G.toEuclideanLin (w i)) k

theorem openLoopState_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n) (u : Fin N → InputSpace m)
    (w : Fin N → DistSpace q) (k : Fin (N + 1)) :
    openLoopState A B G x u w k = Fin.induction x
      (fun i xi ↦ A.toEuclideanLin xi + B.toEuclideanLin (u i) + G.toEuclideanLin (w i)) k := by
  rfl

@[simp, grind =]
theorem openLoopState_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n) (u : Fin N → InputSpace m)
    (w : Fin N → DistSpace q) : openLoopState A B G x u w 0 = x := by
  simp [openLoopState]

@[simp, grind =]
theorem openLoopState_castSucc_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n) (u : Fin N → InputSpace m)
    (w : Fin N → DistSpace q) (k : Fin N) :
    openLoopState A B G x u w k.succ =
      A.toEuclideanLin (openLoopState A B G x u w k.castSucc) +
        B.toEuclideanLin (u k) + G.toEuclideanLin (w k) := by
  simp [openLoopState]

/-- Stacked state-transition matrix $\mathbf{A} \in \mathbb{R}^{(N+1)n \times n}$ with $k$-th
block row $A^k$. -/
def stackedA (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) : Matrix (Fin (N + 1) × Fin n) (Fin n) ℝ :=
  Matrix.of fun (k, r) c ↦ (A ^ (k : ℕ)) r c

theorem stackedA_def (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    stackedA A N = Matrix.of fun (k, r) c ↦ (A ^ (k : ℕ)) r c := by rfl

@[simp, grind =]
theorem stackedA_apply (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (k : Fin (N + 1)) (r c : Fin n) :
    stackedA A N (k, r) c = (A ^ (k : ℕ)) r c := by rfl

/-- Stacked input-to-state convolution matrix $\mathbf{B} \in \mathbb{R}^{(N+1)n \times N m}$
with $(k, j)$ block $A^{k - 1 - j} B$ for $j < k$ and $0$ otherwise. -/
def stackedB (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × Fin n) (Fin N × Fin m) ℝ :=
  Matrix.of fun (k, r) (j, c) ↦
    if (j : ℕ) < (k : ℕ) then (A ^ ((k : ℕ) - 1 - (j : ℕ)) * B) r c else 0

theorem stackedB_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) :
    stackedB A B N = Matrix.of fun (k, r) (j, c) ↦
      if (j : ℕ) < (k : ℕ) then (A ^ ((k : ℕ) - 1 - (j : ℕ)) * B) r c else 0 := by rfl

@[simp, grind =]
theorem stackedB_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (k : Fin (N + 1)) (r : Fin n) (j : Fin N) (c : Fin m) :
    stackedB A B N (k, r) (j, c) =
      if (j : ℕ) < (k : ℕ) then (A ^ ((k : ℕ) - 1 - (j : ℕ)) * B) r c else 0 := by rfl

/-- Stacked disturbance-to-state convolution matrix $\mathbf{G} \in
\mathbb{R}^{(N+1)n \times N q}$ with $(k, j)$ block $A^{k - 1 - j} G$ for $j < k$ and $0$
otherwise. -/
def stackedG (A : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × Fin n) (Fin N × Fin q) ℝ :=
  stackedB A G N

theorem stackedG_def (A : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) (N : ℕ) :
    stackedG A G N = stackedB A G N := by rfl

@[simp, grind =]
theorem stackedG_apply (A : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) (N : ℕ)
    (k : Fin (N + 1)) (r : Fin n) (j : Fin N) (c : Fin q) :
    stackedG A G N (k, r) (j, c) =
      if (j : ℕ) < (k : ℕ) then (A ^ ((k : ℕ) - 1 - (j : ℕ)) * G) r c else 0 := by rfl

/-- Causal disturbance-feedback parameter space
$\Theta := \{(\mathbf{M}, \mathbf{v}) \mid M(i, j) = 0 \;\forall j \ge i\}$. -/
def causalPolicySpace (N m q : ℕ) : Set (PolicyParam N m q) :=
  {θ | ∀ i j : Fin N, i ≤ j → ∀ (r : Fin m) (c : Fin q), θ.1 (i, r) (j, c) = 0}

theorem causalPolicySpace_def (N m q : ℕ) :
    causalPolicySpace N m q =
      {θ | ∀ i j : Fin N, i ≤ j → ∀ (r : Fin m) (c : Fin q), θ.1 (i, r) (j, c) = 0} := by rfl

@[simp, grind =]
theorem mem_causalPolicySpace_iff {θ : PolicyParam N m q} :
    θ ∈ causalPolicySpace N m q ↔
      ∀ i j : Fin N, i ≤ j → ∀ (r : Fin m) (c : Fin q), θ.1 (i, r) (j, c) = 0 := by rfl

/-- Stacked input vector $\mathbf{u} = \mathbf{M}\mathbf{w} + \mathbf{v} \in \mathbb{R}^{N m}$
evaluated on a disturbance trajectory $w : \mathrm{Fin}\,N \to \mathbb{R}^q$. -/
noncomputable def policyInputStacked (θ : PolicyParam N m q) (w : Fin N → DistSpace q) :
    StackedInput N m :=
  θ.1.toEuclideanLin (stackSeq w) + θ.2

theorem policyInputStacked_def (θ : PolicyParam N m q) (w : Fin N → DistSpace q) :
    policyInputStacked θ w = θ.1.toEuclideanLin (stackSeq w) + θ.2 := by rfl

/-- Disturbance-feedback control sequence $u(0), \dots, u(N-1) \in \mathbb{R}^m$ generated by
$\theta = (\mathbf{M}, \mathbf{v})$ and disturbance sequence $w$. -/
noncomputable def policyInput (θ : PolicyParam N m q) (w : Fin N → DistSpace q) :
    Fin N → InputSpace m :=
  unstackSeq (policyInputStacked θ w)

theorem policyInput_def (θ : PolicyParam N m q) (w : Fin N → DistSpace q) :
    policyInput θ w = unstackSeq (policyInputStacked θ w) := by rfl

@[simp]
theorem stackSeq_policyInput (θ : PolicyParam N m q) (w : Fin N → DistSpace q) :
    stackSeq (policyInput θ w) = θ.1.toEuclideanLin (stackSeq w) + θ.2 := by
  simp [policyInput, policyInputStacked]

/-- Robustly feasible causal policy set $\Pi(x) \subseteq \Theta$ at state $x \in \mathbb{R}^n$:
causal parameters $(\mathbf{M}, \mathbf{v}) \in \Theta$ satisfying $(x(k), u(k)) \in \mathbb{Z}$
for all $k \in \{0, \dots, N-1\}$ and $x(N) \in \mathbb{X}_f$ for every disturbance sequence
$\mathbf{w} \in \mathbb{W}^N$. -/
def feasiblePolicies (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Z : Set (StateSpace n × InputSpace m))
    (Xf : Set (StateSpace n)) (W : Set (DistSpace q)) (N : ℕ) (x : StateSpace n) :
    Set (PolicyParam N m q) :=
  {θ ∈ causalPolicySpace N m q |
    ∀ w : Fin N → DistSpace q, (∀ k, w k ∈ W) →
      (∀ k : Fin N,
        (openLoopState A B G x (policyInput θ w) w k.castSucc, policyInput θ w k) ∈ Z) ∧
      openLoopState A B G x (policyInput θ w) w (Fin.last N) ∈ Xf}

theorem feasiblePolicies_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Z : Set (StateSpace n × InputSpace m))
    (Xf : Set (StateSpace n)) (W : Set (DistSpace q)) (N : ℕ) (x : StateSpace n) :
    feasiblePolicies A B G Z Xf W N x =
      {θ ∈ causalPolicySpace N m q |
        ∀ w : Fin N → DistSpace q, (∀ k, w k ∈ W) →
          (∀ k : Fin N,
            (openLoopState A B G x (policyInput θ w) w k.castSucc, policyInput θ w k) ∈ Z) ∧
          openLoopState A B G x (policyInput θ w) w (Fin.last N) ∈ Xf} := by rfl

@[simp, grind =]
theorem mem_feasiblePolicies_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} {W : Set (DistSpace q)} {x : StateSpace n}
    {θ : PolicyParam N m q} :
    θ ∈ feasiblePolicies A B G Z Xf W N x ↔
      θ ∈ causalPolicySpace N m q ∧
        ∀ w : Fin N → DistSpace q, (∀ k, w k ∈ W) →
          (∀ k : Fin N,
            (openLoopState A B G x (policyInput θ w) w k.castSucc, policyInput θ w k) ∈ Z) ∧
          openLoopState A B G x (policyInput θ w) w (Fin.last N) ∈ Xf := by rfl

/-- State feasible set $\mathcal{X} := \{x \in \mathbb{R}^n \mid \Pi(x) \neq \emptyset\}$. -/
def feasibleSet (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Z : Set (StateSpace n × InputSpace m))
    (Xf : Set (StateSpace n)) (W : Set (DistSpace q)) (N : ℕ) : Set (StateSpace n) :=
  {x | (feasiblePolicies A B G Z Xf W N x).Nonempty}

theorem feasibleSet_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Z : Set (StateSpace n × InputSpace m))
    (Xf : Set (StateSpace n)) (W : Set (DistSpace q)) (N : ℕ) :
    feasibleSet A B G Z Xf W N = {x | (feasiblePolicies A B G Z Xf W N x).Nonempty} := by rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} {W : Set (DistSpace q)} {x : StateSpace n} :
    x ∈ feasibleSet A B G Z Xf W N ↔ (feasiblePolicies A B G Z Xf W N x).Nonempty := by rfl

/-- Joint state-policy feasible graph
$\mathcal{Z} := \{(x, \theta) \in \mathbb{R}^n \times \Theta \mid \theta \in \Pi(x)\}$. -/
def jointFeasibleSet (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Z : Set (StateSpace n × InputSpace m))
    (Xf : Set (StateSpace n)) (W : Set (DistSpace q)) (N : ℕ) :
    Set (StateSpace n × PolicyParam N m q) :=
  {p | p.2 ∈ feasiblePolicies A B G Z Xf W N p.1}

theorem jointFeasibleSet_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Z : Set (StateSpace n × InputSpace m))
    (Xf : Set (StateSpace n)) (W : Set (DistSpace q)) (N : ℕ) :
    jointFeasibleSet A B G Z Xf W N = {p | p.2 ∈ feasiblePolicies A B G Z Xf W N p.1} := by rfl

@[simp, grind =]
theorem mem_jointFeasibleSet_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} {W : Set (DistSpace q)} {p : StateSpace n × PolicyParam N m q} :
    p ∈ jointFeasibleSet A B G Z Xf W N ↔ p.2 ∈ feasiblePolicies A B G Z Xf W N p.1 := by rfl

end OpenLoop

/-! ### Quadratic stage, terminal, deterministic, and parameterized cost functions -/

section Costs
variable {n m q N : ℕ}

/-- Quadratic form $|x|_M^2 := x' M x = \langle x, M x \rangle$ on $\mathbb{R}^d$. -/
noncomputable def quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x, M.toEuclideanLin x⟫_ℝ

theorem quadForm_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadForm M x = ⟪x, M.toEuclideanLin x⟫_ℝ := by rfl

@[simp, grind =]
theorem quadForm_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadForm M x = ⟪x, M.toEuclideanLin x⟫_ℝ := by rfl

/-- Quadratic stage cost $\ell(x, u) := x' Q x + u' R u$. -/
noncomputable def stageCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : StateSpace n) (u : InputSpace m) : ℝ :=
  quadForm Q x + quadForm R u

theorem stageCost_def (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    stageCost Q R = fun x u ↦ quadForm Q x + quadForm R u := by rfl

@[simp, grind =]
theorem stageCost_apply (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : StateSpace n) (u : InputSpace m) :
    stageCost Q R x u = ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪u, R.toEuclideanLin u⟫_ℝ := by rfl

/-- Quadratic terminal cost $V_f(x) := x' P x$. -/
noncomputable def terminalCost (P : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n) : ℝ :=
  quadForm P x

theorem terminalCost_def (P : Matrix (Fin n) (Fin n) ℝ) : terminalCost P = quadForm P := by rfl

@[simp, grind =]
theorem terminalCost_apply (P : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n) :
    terminalCost P x = ⟪x, P.toEuclideanLin x⟫_ℝ := by rfl

/-- Deterministic $N$-step horizon cost
$\Phi(x, \mathbf{u}, \mathbf{w}) := \sum_{k=0}^{N-1} \ell(x(k), u(k)) + V_f(x(N))$. -/
noncomputable def detHorizonCost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n)
    (u : Fin N → InputSpace m) (w : Fin N → DistSpace q) : ℝ :=
  (∑ k : Fin N, stageCost Q R (openLoopState A B G x u w k.castSucc) (u k)) +
    terminalCost P (openLoopState A B G x u w (Fin.last N))

theorem detHorizonCost_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n)
    (u : Fin N → InputSpace m) (w : Fin N → DistSpace q) :
    detHorizonCost A B G Q R P x u w =
      (∑ k : Fin N, stageCost Q R (openLoopState A B G x u w k.castSucc) (u k)) +
        terminalCost P (openLoopState A B G x u w (Fin.last N)) := by rfl

/-- Parameterized deterministic horizon cost
$J(x, \theta, \mathbf{w}) := \Phi(x, \mathbf{M}\mathbf{w} + \mathbf{v}, \mathbf{w})$. -/
noncomputable def paramHorizonCost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n)
    (θ : PolicyParam N m q) (w : Fin N → DistSpace q) : ℝ :=
  detHorizonCost A B G Q R P x (policyInput θ w) w

theorem paramHorizonCost_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n)
    (θ : PolicyParam N m q) (w : Fin N → DistSpace q) :
    paramHorizonCost A B G Q R P x θ w = detHorizonCost A B G Q R P x (policyInput θ w) w := by
  rfl

/-- Row index type of the square-root cost factor matrices $H_x, H_u, H_w$, partitioning stage
state costs, stage input costs, and terminal state cost. -/
abbrev CostOutIdx (N n m : ℕ) : Type := ((Fin N × Fin n) ⊕ (Fin N × Fin m)) ⊕ Fin n

private noncomputable def stateCostWeight (Q P : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    Matrix (CostOutIdx N n m) (Fin (N + 1) × Fin n) ℝ :=
  Matrix.of fun row (k, c) ↦
    match row with
    | Sum.inl (Sum.inl (j, r)) => if k = j.castSucc then CFC.sqrt Q r c else 0
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr r => if k = Fin.last N then CFC.sqrt P r c else 0

private noncomputable def inputCostWeight (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) :
    Matrix (CostOutIdx N n m) (Fin N × Fin m) ℝ :=
  Matrix.of fun row (j, c) ↦
    match row with
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr (i, r)) => if i = j then CFC.sqrt R r c else 0
    | Sum.inr _ => 0

/-- Square-root state cost factor matrix $H_x$ in
$J(x, \theta, \mathbf{w}) = |H_x x + H_u \mathbf{v} + (H_u \mathbf{M} + H_w)\mathbf{w}|^2$. -/
noncomputable def costMatrixHx (A Q P : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    Matrix (CostOutIdx N n m) (Fin n) ℝ :=
  stateCostWeight Q P N * stackedA A N

theorem costMatrixHx_def (A Q P : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    costMatrixHx (m := m) A Q P N =
      (Matrix.of fun row (k, c) ↦
        match row with
        | Sum.inl (Sum.inl (j, r)) => if k = j.castSucc then CFC.sqrt Q r c else 0
        | Sum.inl (Sum.inr _) => 0
        | Sum.inr r => if k = Fin.last N then CFC.sqrt P r c else 0) * stackedA A N := by rfl

/-- Square-root input cost factor matrix $H_u$ in
$J(x, \theta, \mathbf{w}) = |H_x x + H_u \mathbf{v} + (H_u \mathbf{M} + H_w)\mathbf{w}|^2$. -/
noncomputable def costMatrixHu (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    Matrix (CostOutIdx N n m) (Fin N × Fin m) ℝ :=
  stateCostWeight Q P N * stackedB A B N + inputCostWeight R N

theorem costMatrixHu_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    costMatrixHu A B Q R P N =
      (Matrix.of fun row (k, c) ↦
        match row with
        | Sum.inl (Sum.inl (j, r)) => if k = j.castSucc then CFC.sqrt Q r c else 0
        | Sum.inl (Sum.inr _) => 0
        | Sum.inr r => if k = Fin.last N then CFC.sqrt P r c else 0) * stackedB A B N +
      Matrix.of fun row (j, c) ↦
        match row with
        | Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inr (i, r)) => if i = j then CFC.sqrt R r c else 0
        | Sum.inr _ => 0 := by rfl

/-- Square-root disturbance cost factor matrix $H_w$ in
$J(x, \theta, \mathbf{w}) = |H_x x + H_u \mathbf{v} + (H_u \mathbf{M} + H_w)\mathbf{w}|^2$. -/
noncomputable def costMatrixHw (A : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Q P : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    Matrix (CostOutIdx N n m) (Fin N × Fin q) ℝ :=
  stateCostWeight Q P N * stackedG A G N

theorem costMatrixHw_def (A : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Q P : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    costMatrixHw (m := m) A G Q P N =
      (Matrix.of fun row (k, c) ↦
        match row with
        | Sum.inl (Sum.inl (j, r)) => if k = j.castSucc then CFC.sqrt Q r c else 0
        | Sum.inl (Sum.inr _) => 0
        | Sum.inr r => if k = Fin.last N then CFC.sqrt P r c else 0) * stackedG A G N := by rfl

/-- Expected quadratic-trace objective
$L(x, \theta, \mathbf{\Sigma}) := |H_x x + H_u \mathbf{v}|^2 +
\mathrm{tr}((H_u \mathbf{M} + H_w)' (H_u \mathbf{M} + H_w) \mathbf{\Sigma})$
(equation `\eqref{eq:L_obj}`). -/
noncomputable def expectedCostL (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n)
    (θ : PolicyParam N m q) (bfSigma : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) : ℝ :=
  let Hx := costMatrixHx (m := m) A Q P N
  let Hu := costMatrixHu A B Q R P N
  let Hw := costMatrixHw (m := m) A G Q P N
  ‖Hx.toEuclideanLin x + Hu.toEuclideanLin θ.2‖ ^ 2 +
    ((Hu * θ.1 + Hw)ᵀ * (Hu * θ.1 + Hw) * bfSigma).trace

theorem expectedCostL_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n)
    (θ : PolicyParam N m q) (bfSigma : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :
    expectedCostL A B G Q R P x θ bfSigma =
      ‖(costMatrixHx (m := m) A Q P N).toEuclideanLin x +
          (costMatrixHu A B Q R P N).toEuclideanLin θ.2‖ ^ 2 +
        (((costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N)ᵀ *
          (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N)) *
          bfSigma).trace := by rfl

end Costs

/-! ### Probability distributions, Gelbrich ambiguity sets, and DRO value functions -/

section AmbiguityAndDRO
variable {n m q N : ℕ}

/-- Second-moment matrix $\mathbb{E}_{\mathbb{P}}[w w'] \in \mathbb{R}^{q \times q}$ of a measure
on $\mathbb{R}^q$. -/
noncomputable def secondMomentMatrix (μ : Measure (DistSpace q)) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦ ∫ w, w.ofLp i * w.ofLp j ∂μ

theorem secondMomentMatrix_def (μ : Measure (DistSpace q)) :
    secondMomentMatrix μ = Matrix.of fun i j ↦ ∫ w, w.ofLp i * w.ofLp j ∂μ := by rfl

@[simp, grind =]
theorem secondMomentMatrix_apply (μ : Measure (DistSpace q)) (i j : Fin q) :
    secondMomentMatrix μ i j = ∫ w, w.ofLp i * w.ofLp j ∂μ := by rfl

/-- Set $\mathcal{M}(\mathbb{W})$ of zero-mean probability measures on $\mathbb{R}^q$ supported
almost surely on $\mathbb{W}$ with integrable first moment. -/
def zeroMeanMeasures (W : Set (DistSpace q)) : Set (Measure (DistSpace q)) :=
  {μ | IsProbabilityMeasure μ ∧ μ Wᶜ = 0 ∧ Integrable id μ ∧ ∫ w, w ∂μ = 0}

theorem zeroMeanMeasures_def (W : Set (DistSpace q)) :
    zeroMeanMeasures W =
      {μ | IsProbabilityMeasure μ ∧ μ Wᶜ = 0 ∧ Integrable id μ ∧ ∫ w, w ∂μ = 0} := by rfl

@[simp, grind =]
theorem mem_zeroMeanMeasures_iff {W : Set (DistSpace q)} {μ : Measure (DistSpace q)} :
    μ ∈ zeroMeanMeasures W ↔
      IsProbabilityMeasure μ ∧ μ Wᶜ = 0 ∧ Integrable id μ ∧ ∫ w, w ∂μ = 0 := by rfl

/-- Gelbrich ambiguity set
$\mathcal{P}_d := \{\mathbb{P} \in \mathcal{M}(\mathbb{W}) \mid
\mathbb{E}_{\mathbb{P}}[w w'] \in \mathbb{B}_d\}$ for $d = (\varepsilon, \widehat{\Sigma})$. -/
def gelbrichAmbiguitySet (W : Set (DistSpace q)) (d : AmbiguityParam q) :
    Set (Measure (DistSpace q)) :=
  {μ ∈ zeroMeanMeasures W |
    MemLp id 2 μ ∧ secondMomentMatrix μ ∈ MeasureTheory.gelbrichCovBall d.2 d.1}

theorem gelbrichAmbiguitySet_def (W : Set (DistSpace q)) (d : AmbiguityParam q) :
    gelbrichAmbiguitySet W d =
      {μ ∈ zeroMeanMeasures W |
        MemLp id 2 μ ∧ secondMomentMatrix μ ∈ MeasureTheory.gelbrichCovBall d.2 d.1} := by rfl

@[simp, grind =]
theorem mem_gelbrichAmbiguitySet_iff {W : Set (DistSpace q)} {d : AmbiguityParam q}
    {μ : Measure (DistSpace q)} :
    μ ∈ gelbrichAmbiguitySet W d ↔
      μ ∈ zeroMeanMeasures W ∧
        MemLp id 2 μ ∧ secondMomentMatrix μ ∈ MeasureTheory.gelbrichCovBall d.2 d.1 := by rfl

/-- Compatible ambiguity parameter set $\mathcal{D}$ (`paper.tex:326-328`): pairs
$d = (\varepsilon, \widehat{\Sigma})$ with $\varepsilon \ge 0$, $\widehat{\Sigma} \succeq 0$, such
that every covariance $\Sigma \in \mathbb{B}_d$ is realized as $\mathbb{E}_{\mathbb{P}}[w w']$ by
some $\mathbb{P} \in \mathcal{M}(\mathbb{W})$. -/
def compatibleAmbiguityParams (W : Set (DistSpace q)) : Set (AmbiguityParam q) :=
  {d | 0 ≤ d.1 ∧ d.2.PosSemidef ∧
    ∀ S ∈ MeasureTheory.gelbrichCovBall d.2 d.1,
      ∃ μ ∈ zeroMeanMeasures W, MemLp id 2 μ ∧ secondMomentMatrix μ = S}

theorem compatibleAmbiguityParams_def (W : Set (DistSpace q)) :
    compatibleAmbiguityParams W =
      {d | 0 ≤ d.1 ∧ d.2.PosSemidef ∧
        ∀ S ∈ MeasureTheory.gelbrichCovBall d.2 d.1,
          ∃ μ ∈ zeroMeanMeasures W, MemLp id 2 μ ∧ secondMomentMatrix μ = S} := by rfl

@[simp, grind =]
theorem mem_compatibleAmbiguityParams_iff {W : Set (DistSpace q)} {d : AmbiguityParam q} :
    d ∈ compatibleAmbiguityParams W ↔
      0 ≤ d.1 ∧ d.2.PosSemidef ∧
        ∀ S ∈ MeasureTheory.gelbrichCovBall d.2 d.1,
          ∃ μ ∈ zeroMeanMeasures W, MemLp id 2 μ ∧ secondMomentMatrix μ = S := by rfl

/-- Block-diagonal $N q \times N q$ covariance matrix
$\mathrm{diag}([\Sigma_0, \dots, \Sigma_{N-1}])$. -/
def blockDiagCov (S : Fin N → Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ :=
  Matrix.of fun (i, r) (j, c) ↦ if i = j then S i r c else 0

theorem blockDiagCov_def (S : Fin N → Matrix (Fin q) (Fin q) ℝ) :
    blockDiagCov S = Matrix.of fun (i, r) (j, c) ↦ if i = j then S i r c else 0 := by rfl

@[simp, grind =]
theorem blockDiagCov_apply (S : Fin N → Matrix (Fin q) (Fin q) ℝ) (i j : Fin N) (r c : Fin q) :
    blockDiagCov S (i, r) (j, c) = if i = j then S i r c else 0 := by rfl

/-- Horizon-$N$ block-diagonal Gelbrich covariance set $\mathbb{B}_d^N$ (`\eqref{B^N_d}`). -/
def horizonGelbrichSet (N : ℕ) (d : AmbiguityParam q) :
    Set (Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :=
  {bfS | ∃ S : Fin N → Matrix (Fin q) (Fin q) ℝ,
    (∀ k, S k ∈ MeasureTheory.gelbrichCovBall d.2 d.1) ∧ bfS = blockDiagCov S}

theorem horizonGelbrichSet_def (N : ℕ) (d : AmbiguityParam q) :
    horizonGelbrichSet N d =
      {bfS | ∃ S : Fin N → Matrix (Fin q) (Fin q) ℝ,
        (∀ k, S k ∈ MeasureTheory.gelbrichCovBall d.2 d.1) ∧ bfS = blockDiagCov S} := by rfl

@[simp, grind =]
theorem mem_horizonGelbrichSet_iff {d : AmbiguityParam q}
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} :
    bfS ∈ horizonGelbrichSet N d ↔
      ∃ S : Fin N → Matrix (Fin q) (Fin q) ℝ,
        (∀ k, S k ∈ MeasureTheory.gelbrichCovBall d.2 d.1) ∧ bfS = blockDiagCov S := by rfl

/-- Horizon-$N$ independent Gelbrich ambiguity set $\mathcal{P}_d^N$ (`paper.tex:334-337`):
probability measures on $(\mathbb{R}^q)^N$ whose coordinates $w(0), \dots, w(N-1)$ are mutually
independent with marginals in $\mathcal{P}_d$ and almost surely supported on $\mathbb{W}^N$. -/
def horizonAmbiguitySet (W : Set (DistSpace q)) (N : ℕ) (d : AmbiguityParam q) :
    Set (Measure (Fin N → DistSpace q)) :=
  {μ | IsProbabilityMeasure μ ∧ μ (Set.univ.pi fun _ : Fin N ↦ W)ᶜ = 0 ∧
    iIndepFun (fun (k : Fin N) (w : Fin N → DistSpace q) ↦ w k) μ ∧
    ∀ k : Fin N, μ.map (fun w ↦ w k) ∈ gelbrichAmbiguitySet W d}

theorem horizonAmbiguitySet_def (W : Set (DistSpace q)) (N : ℕ) (d : AmbiguityParam q) :
    horizonAmbiguitySet W N d =
      {μ | IsProbabilityMeasure μ ∧ μ (Set.univ.pi fun _ : Fin N ↦ W)ᶜ = 0 ∧
        iIndepFun (fun (k : Fin N) (w : Fin N → DistSpace q) ↦ w k) μ ∧
        ∀ k : Fin N, μ.map (fun w ↦ w k) ∈ gelbrichAmbiguitySet W d} := by rfl

@[simp, grind =]
theorem mem_horizonAmbiguitySet_iff {W : Set (DistSpace q)} {d : AmbiguityParam q}
    {μ : Measure (Fin N → DistSpace q)} :
    μ ∈ horizonAmbiguitySet W N d ↔
      IsProbabilityMeasure μ ∧ μ (Set.univ.pi fun _ : Fin N ↦ W)ᶜ = 0 ∧
        iIndepFun (fun (k : Fin N) (w : Fin N → DistSpace q) ↦ w k) μ ∧
        ∀ k : Fin N, μ.map (fun w ↦ w k) ∈ gelbrichAmbiguitySet W d := by rfl

/-- Worst-case expected cost $V_d(x, \theta) := \sup_{\mathbf{\Sigma} \in \mathbb{B}_d^N}
L(x, \theta, \mathbf{\Sigma})$ (`\eqref{eq:V_d}`). -/
noncomputable def worstCaseCost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (d : AmbiguityParam q)
    (x : StateSpace n) (θ : PolicyParam N m q) : ℝ :=
  sSup ((fun bfS ↦ expectedCostL A B G Q R P x θ bfS) '' horizonGelbrichSet N d)

theorem worstCaseCost_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (d : AmbiguityParam q)
    (x : StateSpace n) (θ : PolicyParam N m q) :
    worstCaseCost A B G Q R P d x θ =
      sSup ((fun bfS ↦ expectedCostL A B G Q R P x θ bfS) '' horizonGelbrichSet N d) := by rfl

/-- Optimal DRMPC value function $V_d^0(x) := \inf_{\theta \in \Pi(x)} V_d(x, \theta)$
(`\eqref{eq:dro}`). -/
noncomputable def optimalValue (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n)) (W : Set (DistSpace q))
    (N : ℕ) (d : AmbiguityParam q) (x : StateSpace n) : ℝ :=
  sInf (worstCaseCost A B G Q R P d x '' feasiblePolicies A B G Z Xf W N x)

theorem optimalValue_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n)) (W : Set (DistSpace q))
    (N : ℕ) (d : AmbiguityParam q) (x : StateSpace n) :
    optimalValue A B G Q R P Z Xf W N d x =
      sInf (worstCaseCost A B G Q R P d x '' feasiblePolicies A B G Z Xf W N x) := by rfl

/-- Optimal DRMPC policy set
$\theta_d^0(x) := \{\theta \in \Pi(x) \mid V_d(x, \theta) = V_d^0(x)\}$ (`\eqref{eq:dro_theta}`). -/
def optimalPolicySet (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n)) (W : Set (DistSpace q))
    (N : ℕ) (d : AmbiguityParam q) (x : StateSpace n) : Set (PolicyParam N m q) :=
  {θ ∈ feasiblePolicies A B G Z Xf W N x |
    worstCaseCost A B G Q R P d x θ = optimalValue A B G Q R P Z Xf W N d x}

theorem optimalPolicySet_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n)) (W : Set (DistSpace q))
    (N : ℕ) (d : AmbiguityParam q) (x : StateSpace n) :
    optimalPolicySet A B G Q R P Z Xf W N d x =
      {θ ∈ feasiblePolicies A B G Z Xf W N x |
        worstCaseCost A B G Q R P d x θ = optimalValue A B G Q R P Z Xf W N d x} := by rfl

@[simp, grind =]
theorem mem_optimalPolicySet_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)} {W : Set (DistSpace q)}
    {d : AmbiguityParam q} {x : StateSpace n} {θ : PolicyParam N m q} :
    θ ∈ optimalPolicySet A B G Q R P Z Xf W N d x ↔
      θ ∈ feasiblePolicies A B G Z Xf W N x ∧
        worstCaseCost A B G Q R P d x θ = optimalValue A B G Q R P Z Xf W N d x := by rfl

/-- Worst-case single-stage disturbance trace
$\delta_d := \sup_{\Sigma \in \mathbb{B}_d} \mathrm{tr}(G' P G \Sigma)$. -/
noncomputable def worstCaseStageTrace (G : Matrix (Fin n) (Fin q) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (d : AmbiguityParam q) : ℝ :=
  sSup ((fun S ↦ (Gᵀ * P * G * S).trace) '' MeasureTheory.gelbrichCovBall d.2 d.1)

theorem worstCaseStageTrace_def (G : Matrix (Fin n) (Fin q) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (d : AmbiguityParam q) :
    worstCaseStageTrace G P d =
      sSup ((fun S ↦ (Gᵀ * P * G * S).trace) ''
        MeasureTheory.gelbrichCovBall d.2 d.1) := by rfl

end AmbiguityAndDRO

/-! ### Closed-loop DRMPC control law, trajectories, RPI, and infinite-horizon distributions -/

section ClosedLoop
variable {n m q N : ℕ}

/-- Extract the initial nominal control input $v(0) \in \mathbb{R}^m$ from a policy parameter
$\theta = (\mathbf{M}, \mathbf{v})$ (returning $0$ when $N = 0$). -/
noncomputable def firstInput (θ : PolicyParam N m q) : InputSpace m :=
  if hN : 0 < N then unstackSeq θ.2 ⟨0, hN⟩ else 0

theorem firstInput_def (θ : PolicyParam N m q) :
    firstInput θ = if hN : 0 < N then unstackSeq θ.2 ⟨0, hN⟩ else 0 := by rfl

@[simp, grind =]
theorem firstInput_of_pos (hN : 1 ≤ N) (θ : PolicyParam N m q) :
    firstInput θ = unstackSeq θ.2 ⟨0, hN⟩ := by
  have hpos : 0 < N := hN
  simp [firstInput, hpos]

/-- Set $\{v^0(0) \mid (\mathbf{M}^0, \mathbf{v}^0) \in \theta_d^0(x)\}$ of optimal initial
control inputs (`paper.tex:385`). -/
def firstInputSet (S : Set (PolicyParam N m q)) : Set (InputSpace m) :=
  {u | ∃ θ ∈ S, firstInput θ = u}

theorem firstInputSet_def (S : Set (PolicyParam N m q)) :
    firstInputSet S = {u | ∃ θ ∈ S, firstInput θ = u} := by rfl

@[simp, grind =]
theorem mem_firstInputSet_iff {S : Set (PolicyParam N m q)} {u : InputSpace m} :
    u ∈ firstInputSet S ↔ ∃ θ ∈ S, firstInput θ = u := by rfl

/-- Pointwise optimal DRMPC selection rule (`paper.tex:385`): for all $d \in \mathcal{D}$ and
$x \in \mathcal{X}$, $\kappa_d(x) \in \{v^0(0) \mid (\mathbf{M}^0, \mathbf{v}^0) \in
\theta_d^0(x)\}$. -/
def IsPointwiseOptimalControl (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n)) (W : Set (DistSpace q))
    (N : ℕ) (κ : AmbiguityParam q → StateSpace n → InputSpace m) : Prop :=
  ∀ d ∈ compatibleAmbiguityParams W, ∀ x ∈ feasibleSet A B G Z Xf W N,
    κ d x ∈ firstInputSet (optimalPolicySet A B G Q R P Z Xf W N d x)

theorem isPointwiseOptimalControl_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n)) (W : Set (DistSpace q))
    (N : ℕ) (κ : AmbiguityParam q → StateSpace n → InputSpace m) :
    IsPointwiseOptimalControl A B G Q R P Z Xf W N κ =
      (∀ d ∈ compatibleAmbiguityParams W, ∀ x ∈ feasibleSet A B G Z Xf W N,
        κ d x ∈ firstInputSet (optimalPolicySet A B G Q R P Z Xf W N d x)) := by rfl

@[simp, grind =]
theorem isPointwiseOptimalControl_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} {W : Set (DistSpace q)}
    {κ : AmbiguityParam q → StateSpace n → InputSpace m} :
    IsPointwiseOptimalControl A B G Q R P Z Xf W N κ ↔
      ∀ d ∈ compatibleAmbiguityParams W, ∀ x ∈ feasibleSet A B G Z Xf W N,
        κ d x ∈ firstInputSet (optimalPolicySet A B G Q R P Z Xf W N d x) := by rfl

/-- Borel-measurable DRMPC control law (`paper.tex:383-386`, `1292`): a pointwise optimal
selection rule $\kappa_d$ that is Borel measurable on $\mathbb{R}^n$ for every $d \in
\mathcal{D}$. -/
def IsDRMPCControlLaw (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n)) (W : Set (DistSpace q))
    (N : ℕ) (κ : AmbiguityParam q → StateSpace n → InputSpace m) : Prop :=
  IsPointwiseOptimalControl A B G Q R P Z Xf W N κ ∧
    ∀ d ∈ compatibleAmbiguityParams W, Measurable (κ d)

theorem isDRMPCControlLaw_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n)) (W : Set (DistSpace q))
    (N : ℕ) (κ : AmbiguityParam q → StateSpace n → InputSpace m) :
    IsDRMPCControlLaw A B G Q R P Z Xf W N κ =
      (IsPointwiseOptimalControl A B G Q R P Z Xf W N κ ∧
        ∀ d ∈ compatibleAmbiguityParams W, Measurable (κ d)) := by rfl

@[simp, grind =]
theorem isDRMPCControlLaw_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)} {W : Set (DistSpace q)}
    {κ : AmbiguityParam q → StateSpace n → InputSpace m} :
    IsDRMPCControlLaw A B G Q R P Z Xf W N κ ↔
      IsPointwiseOptimalControl A B G Q R P Z Xf W N κ ∧
        ∀ d ∈ compatibleAmbiguityParams W, Measurable (κ d) := by rfl

/-- One-step closed-loop map $x^+ = A x + B \kappa_d(x) + G w$ (`\eqref{eq:cl}`). -/
noncomputable def closedLoopStep (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (κ : AmbiguityParam q → StateSpace n → InputSpace m)
    (d : AmbiguityParam q) (x : StateSpace n) (w : DistSpace q) : StateSpace n :=
  A.toEuclideanLin x + B.toEuclideanLin (κ d x) + G.toEuclideanLin w

theorem closedLoopStep_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (κ : AmbiguityParam q → StateSpace n → InputSpace m)
    (d : AmbiguityParam q) (x : StateSpace n) (w : DistSpace q) :
    closedLoopStep A B G κ d x w =
      A.toEuclideanLin x + B.toEuclideanLin (κ d x) + G.toEuclideanLin w := by rfl

@[simp, grind =]
theorem closedLoopStep_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (κ : AmbiguityParam q → StateSpace n → InputSpace m)
    (d : AmbiguityParam q) (x : StateSpace n) (w : DistSpace q) :
    closedLoopStep A B G κ d x w =
      A.toEuclideanLin x + B.toEuclideanLin (κ d x) + G.toEuclideanLin w := by rfl

/-- Closed-loop state trajectory $\phi_d(k; x, \mathbf{w}_\infty)$ at step $k \ge 0$ starting
from $x \in \mathbb{R}^n$ under infinite disturbance sequence $\mathbf{w}_\infty : \mathbb{N} \to
\mathbb{R}^q$. -/
noncomputable def closedLoopTraj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (κ : AmbiguityParam q → StateSpace n → InputSpace m)
    (d : AmbiguityParam q) (k : ℕ) (x : StateSpace n) (w : ℕ → DistSpace q) : StateSpace n :=
  Nat.rec x (fun i xi ↦ closedLoopStep A B G κ d xi (w i)) k

theorem closedLoopTraj_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (κ : AmbiguityParam q → StateSpace n → InputSpace m)
    (d : AmbiguityParam q) (k : ℕ) (x : StateSpace n) (w : ℕ → DistSpace q) :
    closedLoopTraj A B G κ d k x w =
      Nat.rec x (fun i xi ↦ closedLoopStep A B G κ d xi (w i)) k := by rfl

@[simp, grind =]
theorem closedLoopTraj_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (κ : AmbiguityParam q → StateSpace n → InputSpace m)
    (d : AmbiguityParam q) (x : StateSpace n) (w : ℕ → DistSpace q) :
    closedLoopTraj A B G κ d 0 x w = x := by rfl

@[simp, grind =]
theorem closedLoopTraj_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (κ : AmbiguityParam q → StateSpace n → InputSpace m)
    (d : AmbiguityParam q) (k : ℕ) (x : StateSpace n) (w : ℕ → DistSpace q) :
    closedLoopTraj A B G κ d (k + 1) x w =
      closedLoopStep A B G κ d (closedLoopTraj A B G κ d k x w) (w k) := by rfl

/-- Sequence supremum norm $\|\mathbf{w}_\infty\| := \sup_{k \ge 0} |w(k)|$ (`paper.tex:392`). -/
noncomputable def seqInfNorm (w : ℕ → DistSpace q) : ℝ :=
  sSup (Set.range fun k : ℕ ↦ ‖w k‖)

theorem seqInfNorm_def (w : ℕ → DistSpace q) :
    seqInfNorm w = sSup (Set.range fun k : ℕ ↦ ‖w k‖) := by rfl

/-- Robust positive invariance (Definition 3.1, `paper.tex:405-407`): a subset $X \subseteq
\mathcal{X} \subseteq \mathbb{R}^n$ is robustly positively invariant (RPI) for
$x^+ = A x + B \kappa_d(x) + G w$ if $x^+ \in X$ for all $x \in X$, $w \in \mathbb{W}$, and
$d \in \mathcal{D}$. -/
def IsRPI (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Z : Set (StateSpace n × InputSpace m))
    (Xf : Set (StateSpace n)) (W : Set (DistSpace q)) (N : ℕ)
    (κ : AmbiguityParam q → StateSpace n → InputSpace m) (X : Set (StateSpace n)) : Prop :=
  X ⊆ feasibleSet A B G Z Xf W N ∧
    ∀ x ∈ X, ∀ w ∈ W, ∀ d ∈ compatibleAmbiguityParams W, closedLoopStep A B G κ d x w ∈ X

theorem isRPI_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Z : Set (StateSpace n × InputSpace m))
    (Xf : Set (StateSpace n)) (W : Set (DistSpace q)) (N : ℕ)
    (κ : AmbiguityParam q → StateSpace n → InputSpace m) (X : Set (StateSpace n)) :
    IsRPI A B G Z Xf W N κ X =
      (X ⊆ feasibleSet A B G Z Xf W N ∧
        ∀ x ∈ X, ∀ w ∈ W, ∀ d ∈ compatibleAmbiguityParams W,
          closedLoopStep A B G κ d x w ∈ X) := by rfl

@[simp, grind =]
theorem isRPI_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} {W : Set (DistSpace q)}
    {κ : AmbiguityParam q → StateSpace n → InputSpace m} {X : Set (StateSpace n)} :
    IsRPI A B G Z Xf W N κ X ↔
      X ⊆ feasibleSet A B G Z Xf W N ∧
        ∀ x ∈ X, ∀ w ∈ W, ∀ d ∈ compatibleAmbiguityParams W,
          closedLoopStep A B G κ d x w ∈ X := by rfl

/-- Infinite-horizon disturbance statistics (Assumption 2.1(i), `paper.tex:233`): probability
measures on $(\mathbb{R}^q)^{\mathbb{N}}$ whose coordinates $w(k)$ are independent in time, zero
mean, and supported on $\mathbb{W}$ with probability one. -/
def IsAdmissibleDisturbanceSeq (W : Set (DistSpace q)) (μ : Measure (ℕ → DistSpace q)) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.univ.pi fun _ : ℕ ↦ W)ᶜ = 0 ∧
    iIndepFun (fun (k : ℕ) (w : ℕ → DistSpace q) ↦ w k) μ ∧
    ∀ k : ℕ, μ.map (fun w ↦ w k) ∈ zeroMeanMeasures W

theorem isAdmissibleDisturbanceSeq_def (W : Set (DistSpace q)) (μ : Measure (ℕ → DistSpace q)) :
    IsAdmissibleDisturbanceSeq W μ =
      (IsProbabilityMeasure μ ∧ μ (Set.univ.pi fun _ : ℕ ↦ W)ᶜ = 0 ∧
        iIndepFun (fun (k : ℕ) (w : ℕ → DistSpace q) ↦ w k) μ ∧
        ∀ k : ℕ, μ.map (fun w ↦ w k) ∈ zeroMeanMeasures W) := by rfl

@[simp, grind =]
theorem isAdmissibleDisturbanceSeq_iff {W : Set (DistSpace q)} {μ : Measure (ℕ → DistSpace q)} :
    IsAdmissibleDisturbanceSeq W μ ↔
      IsProbabilityMeasure μ ∧ μ (Set.univ.pi fun _ : ℕ ↦ W)ᶜ = 0 ∧
        iIndepFun (fun (k : ℕ) (w : ℕ → DistSpace q) ↦ w k) μ ∧
        ∀ k : ℕ, μ.map (fun w ↦ w k) ∈ zeroMeanMeasures W := by rfl

/-- Infinite-horizon Gelbrich ambiguity set $\mathcal{P}_d^\infty$ (`paper.tex:396-399`):
probability measures on $(\mathbb{R}^q)^{\mathbb{N}}$ with independent coordinates and marginals
in $\mathcal{P}_d$. -/
def infiniteAmbiguitySet (W : Set (DistSpace q)) (d : AmbiguityParam q) :
    Set (Measure (ℕ → DistSpace q)) :=
  {μ | IsProbabilityMeasure μ ∧ μ (Set.univ.pi fun _ : ℕ ↦ W)ᶜ = 0 ∧
    iIndepFun (fun (k : ℕ) (w : ℕ → DistSpace q) ↦ w k) μ ∧
    ∀ k : ℕ, μ.map (fun w ↦ w k) ∈ gelbrichAmbiguitySet W d}

theorem infiniteAmbiguitySet_def (W : Set (DistSpace q)) (d : AmbiguityParam q) :
    infiniteAmbiguitySet W d =
      {μ | IsProbabilityMeasure μ ∧ μ (Set.univ.pi fun _ : ℕ ↦ W)ᶜ = 0 ∧
        iIndepFun (fun (k : ℕ) (w : ℕ → DistSpace q) ↦ w k) μ ∧
        ∀ k : ℕ, μ.map (fun w ↦ w k) ∈ gelbrichAmbiguitySet W d} := by rfl

@[simp, grind =]
theorem mem_infiniteAmbiguitySet_iff {W : Set (DistSpace q)} {d : AmbiguityParam q}
    {μ : Measure (ℕ → DistSpace q)} :
    μ ∈ infiniteAmbiguitySet W d ↔
      IsProbabilityMeasure μ ∧ μ (Set.univ.pi fun _ : ℕ ↦ W)ᶜ = 0 ∧
        iIndepFun (fun (k : ℕ) (w : ℕ → DistSpace q) ↦ w k) μ ∧
        ∀ k : ℕ, μ.map (fun w ↦ w k) ∈ gelbrichAmbiguitySet W d := by rfl

/-- Expected average closed-loop stage cost at horizon $k \ge 1$ (`paper.tex:410-412`):
$\mathcal{J}_k(x, d, \mathbb{P}) := \mathbb{E}_{\mathbb{P}}\!\left[\frac{1}{k} \sum_{i=0}^{k-1}
\ell(\phi_d(i; x, \mathbf{w}_\infty), \kappa_d(\phi_d(i; x, \mathbf{w}_\infty)))\right]$. -/
noncomputable def avgClosedLoopCost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (κ : AmbiguityParam q → StateSpace n → InputSpace m) (k : ℕ)
    (x : StateSpace n) (d : AmbiguityParam q) (μ : Measure (ℕ → DistSpace q)) : ℝ :=
  ∫ w, ((k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
    stageCost Q R (closedLoopTraj A B G κ d i x w)
      (κ d (closedLoopTraj A B G κ d i x w))) ∂μ

theorem avgClosedLoopCost_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (κ : AmbiguityParam q → StateSpace n → InputSpace m) (k : ℕ)
    (x : StateSpace n) (d : AmbiguityParam q) (μ : Measure (ℕ → DistSpace q)) :
    avgClosedLoopCost A B G Q R κ k x d μ =
      ∫ w, ((k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
        stageCost Q R (closedLoopTraj A B G κ d i x w)
          (κ d (closedLoopTraj A B G κ d i x w))) ∂μ := by rfl

/-- Set $\mathcal{Q}$ of i.i.d. disturbance sequence distributions (`paper.tex:488-490`):
independent and identically distributed probability measures with marginals in
$\mathcal{M}(\mathbb{W})$ assigning positive probability to every closed ball around $0$. -/
def iidSmallBallMeasures (W : Set (DistSpace q)) : Set (Measure (ℕ → DistSpace q)) :=
  {μ | IsAdmissibleDisturbanceSeq W μ ∧
    (∀ k : ℕ, μ.map (fun w ↦ w k) = μ.map (fun w ↦ w 0)) ∧
    MemLp (fun w : ℕ → DistSpace q ↦ w 0) 2 μ ∧
    ∀ ε : ℝ, 0 < ε → 0 < μ {w | ‖w 0‖ ≤ ε}}

theorem iidSmallBallMeasures_def (W : Set (DistSpace q)) :
    iidSmallBallMeasures W =
      {μ | IsAdmissibleDisturbanceSeq W μ ∧
        (∀ k : ℕ, μ.map (fun w ↦ w k) = μ.map (fun w ↦ w 0)) ∧
        MemLp (fun w : ℕ → DistSpace q ↦ w 0) 2 μ ∧
        ∀ ε : ℝ, 0 < ε → 0 < μ {w | ‖w 0‖ ≤ ε}} := by rfl

@[simp, grind =]
theorem mem_iidSmallBallMeasures_iff {W : Set (DistSpace q)} {μ : Measure (ℕ → DistSpace q)} :
    μ ∈ iidSmallBallMeasures W ↔
      IsAdmissibleDisturbanceSeq W μ ∧
        (∀ k : ℕ, μ.map (fun w ↦ w k) = μ.map (fun w ↦ w 0)) ∧
        MemLp (fun w : ℕ → DistSpace q ↦ w 0) 2 μ ∧
        ∀ ε : ℝ, 0 < ε → 0 < μ {w | ‖w 0‖ ≤ ε} := by rfl

/-- Class $\mathcal{K}$ comparison function (`paper.tex:207`): continuous and strictly increasing
on $[0, \infty)$ with $\gamma(0) = 0$. -/
def IsClassK (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ (Set.Ici 0) ∧ StrictMonoOn γ (Set.Ici 0) ∧ γ 0 = 0

theorem isClassK_def (γ : ℝ → ℝ) :
    IsClassK γ = (ContinuousOn γ (Set.Ici 0) ∧ StrictMonoOn γ (Set.Ici 0) ∧ γ 0 = 0) := by rfl

@[simp, grind =]
theorem isClassK_iff {γ : ℝ → ℝ} :
    IsClassK γ ↔ ContinuousOn γ (Set.Ici 0) ∧ StrictMonoOn γ (Set.Ici 0) ∧ γ 0 = 0 := by rfl

/-- Every class $\mathcal{K}$ function maps $[0, \infty)$ into $[0, \infty)$. -/
theorem IsClassK.nonneg {γ : ℝ → ℝ} (hγ : IsClassK γ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ γ r := by
  rcases hγ with ⟨_, hmono, h0⟩
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [h0]
  · exact le_of_lt (h0 ▸ hmono (le_refl (0 : ℝ)) hr hpos)

/-- Borel measurability of a set-valued mapping $F : X \rightrightarrows Y$ (`paper.tex:1267`,
Rockafellar and Wets, Definition 14.1): for every open set $O \subseteq Y$,
$F^{-1}(O) = \{x \in X \mid F(x) \cap O \neq \emptyset\}$ is measurable in $X$. -/
def IsBorelMeasurableSetValued {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (F : X → Set Y) : Prop :=
  ∀ O : Set Y, IsOpen O → MeasurableSet {x : X | (F x ∩ O).Nonempty}

theorem isBorelMeasurableSetValued_def {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (F : X → Set Y) :
    IsBorelMeasurableSetValued F =
      (∀ O : Set Y, IsOpen O → MeasurableSet {x : X | (F x ∩ O).Nonempty}) := by rfl

@[simp, grind =]
theorem isBorelMeasurableSetValued_iff {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {F : X → Set Y} :
    IsBorelMeasurableSetValued F ↔
      ∀ O : Set Y, IsOpen O → MeasurableSet {x : X | (F x ∩ O).Nonempty} := by rfl

end ClosedLoop

/-! ### Standing technical assumptions (Assumptions 2.1, 2.2, 3.1, 3.2, and 3.3) -/

section Assumptions
variable {n m q N : ℕ}

/-- Assumption 2.1(ii) (`\label{as:convex}`, `paper.tex:220, 229-237`): $\mathbb{Z} \subseteq
\mathbb{R}^n \times \mathbb{U}$; $\mathbb{U}, \mathbb{W}, \mathbb{Z}, \mathbb{X}_f$ are closed,
convex, and contain the origin; $\mathbb{U}$ and $\mathbb{W}$ are bounded; and $0 \in
\mathrm{int}(\mathbb{W})$. -/
def DynamicsRegularities (U : Set (InputSpace m)) (W : Set (DistSpace q))
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n)) : Prop :=
  Z ⊆ Set.univ ×ˢ U ∧
    IsClosed U ∧ Convex ℝ U ∧ (0 : InputSpace m) ∈ U ∧ Bornology.IsBounded U ∧
    IsClosed W ∧ Convex ℝ W ∧ (0 : DistSpace q) ∈ W ∧ Bornology.IsBounded W ∧
    (0 : DistSpace q) ∈ interior W ∧
    IsClosed Z ∧ Convex ℝ Z ∧ (0 : StateSpace n × InputSpace m) ∈ Z ∧
    IsClosed Xf ∧ Convex ℝ Xf ∧ (0 : StateSpace n) ∈ Xf

theorem dynamicsRegularities_def (U : Set (InputSpace m)) (W : Set (DistSpace q))
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n)) :
    DynamicsRegularities U W Z Xf =
      (Z ⊆ Set.univ ×ˢ U ∧
        IsClosed U ∧ Convex ℝ U ∧ (0 : InputSpace m) ∈ U ∧ Bornology.IsBounded U ∧
        IsClosed W ∧ Convex ℝ W ∧ (0 : DistSpace q) ∈ W ∧ Bornology.IsBounded W ∧
        (0 : DistSpace q) ∈ interior W ∧
        IsClosed Z ∧ Convex ℝ Z ∧ (0 : StateSpace n × InputSpace m) ∈ Z ∧
        IsClosed Xf ∧ Convex ℝ Xf ∧ (0 : StateSpace n) ∈ Xf) := by rfl

@[simp, grind =]
theorem dynamicsRegularities_iff {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)} :
    DynamicsRegularities U W Z Xf ↔
      Z ⊆ Set.univ ×ˢ U ∧
        IsClosed U ∧ Convex ℝ U ∧ (0 : InputSpace m) ∈ U ∧ Bornology.IsBounded U ∧
        IsClosed W ∧ Convex ℝ W ∧ (0 : DistSpace q) ∈ W ∧ Bornology.IsBounded W ∧
        (0 : DistSpace q) ∈ interior W ∧
        IsClosed Z ∧ Convex ℝ Z ∧ (0 : StateSpace n × InputSpace m) ∈ Z ∧
        IsClosed Xf ∧ Convex ℝ Xf ∧ (0 : StateSpace n) ∈ Xf := by rfl

/-- Assumption 2.2 (`\label{as:cost}`, `paper.tex:284-286`): the cost matrices $Q$, $R$, and $P$
are positive semidefinite ($Q, R, P \succeq 0$). -/
def PosSemidefCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q.PosSemidef ∧ R.PosSemidef ∧ P.PosSemidef

theorem posSemidefCost_def (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    PosSemidefCost Q R P = (Q.PosSemidef ∧ R.PosSemidef ∧ P.PosSemidef) := by rfl

@[simp, grind =]
theorem posSemidefCost_iff {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} :
    PosSemidefCost Q R P ↔ Q.PosSemidef ∧ R.PosSemidef ∧ P.PosSemidef := by rfl

/-- Assumption 3.1 (`\label{as:term}`, `paper.tex:418-424`): $P \succeq 0$, $0 \in
\mathrm{int}(\mathbb{X}_f)$, and there exists $K_f \in \mathbb{R}^{m \times n}$ such that
$P - Q - K_f' R K_f \succeq (A + B K_f)' P (A + B K_f)$, $(x, K_f x) \in \mathbb{Z}$, and
$(A + B K_f) x + G w \in \mathbb{X}_f$ for all $x \in \mathbb{X}_f$ and $w \in \mathbb{W}$. -/
def TerminalCostConstraint (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n))
    (W : Set (DistSpace q)) : Prop :=
  P.PosSemidef ∧ (0 : StateSpace n) ∈ interior Xf ∧
    ∃ Kf : Matrix (Fin m) (Fin n) ℝ,
      (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef ∧
      (∀ x ∈ Xf, (x, Kf.toEuclideanLin x) ∈ Z) ∧
      (∀ x ∈ Xf, ∀ w ∈ W, (A + B * Kf).toEuclideanLin x + G.toEuclideanLin w ∈ Xf)

theorem terminalCostConstraint_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n))
    (W : Set (DistSpace q)) :
    TerminalCostConstraint A B G Q R P Z Xf W =
      (P.PosSemidef ∧ (0 : StateSpace n) ∈ interior Xf ∧
        ∃ Kf : Matrix (Fin m) (Fin n) ℝ,
          (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef ∧
          (∀ x ∈ Xf, (x, Kf.toEuclideanLin x) ∈ Z) ∧
          (∀ x ∈ Xf, ∀ w ∈ W, (A + B * Kf).toEuclideanLin x + G.toEuclideanLin w ∈ Xf)) := by rfl

@[simp, grind =]
theorem terminalCostConstraint_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)} {W : Set (DistSpace q)} :
    TerminalCostConstraint A B G Q R P Z Xf W ↔
      P.PosSemidef ∧ (0 : StateSpace n) ∈ interior Xf ∧
        ∃ Kf : Matrix (Fin m) (Fin n) ℝ,
          (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef ∧
          (∀ x ∈ Xf, (x, Kf.toEuclideanLin x) ∈ Z) ∧
          (∀ x ∈ Xf, ∀ w ∈ W, (A + B * Kf).toEuclideanLin x + G.toEuclideanLin w ∈ Xf) := by rfl

/-- Assumption 3.2 (`\label{as:track}`, `paper.tex:441-443`): $Q \succ 0$, and either the
feasible set $\mathcal{X}$ is bounded or $\mathbb{X}_f = \mathbb{R}^n$. -/
def PosDefStageCost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n))
    (W : Set (DistSpace q)) (N : ℕ) : Prop :=
  Q.PosDef ∧ (Bornology.IsBounded (feasibleSet A B G Z Xf W N) ∨ Xf = Set.univ)

theorem posDefStageCost_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n))
    (W : Set (DistSpace q)) (N : ℕ) :
    PosDefStageCost A B G Q Z Xf W N =
      (Q.PosDef ∧ (Bornology.IsBounded (feasibleSet A B G Z Xf W N) ∨ Xf = Set.univ)) := by rfl

@[simp, grind =]
theorem posDefStageCost_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)} {W : Set (DistSpace q)} :
    PosDefStageCost A B G Q Z Xf W N ↔
      Q.PosDef ∧ (Bornology.IsBounded (feasibleSet A B G Z Xf W N) ∨ Xf = Set.univ) := by rfl

/-- LQR feedback gain matrix $K_f := -(R + B' P B)^{-1} B' P A$ associated with the DARE
(`paper.tex:473`). -/
noncomputable def dareGain (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  -(R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A)

theorem dareGain_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    dareGain A B R P = -(R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) := by rfl

@[simp]
theorem dareGain_eq_neg_lqrGain (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    dareGain A B R P = -Matrix.lqrGain A B R P := by
  rw [dareGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def, Matrix.neg_mul]

/-- Assumption 3.3 (`\label{as:term_lqr}`, `paper.tex:468-474`): $R, P \succ 0$, $P$ satisfies
the discrete algebraic Riccati equation $P = A' P A - A' P B (R + B' P B)^{-1} B' P A + Q$, and
for $K_f := -(R + B' P B)^{-1} B' P A$ one has $(x, K_f x) \in \mathbb{Z}$ and
$(A + B K_f) x + G w \in \mathbb{X}_f$ for all $x \in \mathbb{X}_f$ and $w \in \mathbb{W}$, with
$0 \in \mathrm{int}(\mathbb{X}_f)$. -/
def DARETerminalCost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n))
    (W : Set (DistSpace q)) : Prop :=
  R.PosDef ∧ P.PosDef ∧
    P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) + Q ∧
    (∀ x ∈ Xf, (x, (dareGain A B R P).toEuclideanLin x) ∈ Z) ∧
    (∀ x ∈ Xf, ∀ w ∈ W,
      (A + B * dareGain A B R P).toEuclideanLin x + G.toEuclideanLin w ∈ Xf) ∧
    (0 : StateSpace n) ∈ interior Xf

theorem dareTerminalCost_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n))
    (W : Set (DistSpace q)) :
    DARETerminalCost A B G Q R P Z Xf W =
      (R.PosDef ∧ P.PosDef ∧
        P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) + Q ∧
        (∀ x ∈ Xf, (x, (dareGain A B R P).toEuclideanLin x) ∈ Z) ∧
        (∀ x ∈ Xf, ∀ w ∈ W,
          (A + B * dareGain A B R P).toEuclideanLin x + G.toEuclideanLin w ∈ Xf) ∧
        (0 : StateSpace n) ∈ interior Xf) := by rfl

@[simp, grind =]
theorem dareTerminalCost_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)} {W : Set (DistSpace q)} :
    DARETerminalCost A B G Q R P Z Xf W ↔
      R.PosDef ∧ P.PosDef ∧
        P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) + Q ∧
        (∀ x ∈ Xf, (x, (dareGain A B R P).toEuclideanLin x) ∈ Z) ∧
        (∀ x ∈ Xf, ∀ w ∈ W,
          (A + B * dareGain A B R P).toEuclideanLin x + G.toEuclideanLin w ∈ Xf) ∧
        (0 : StateSpace n) ∈ interior Xf := by rfl

/-- Under Assumption 3.3 (`DARETerminalCost`) and `PosSemidefCost`, Assumption 3.1
(`TerminalCostConstraint`) holds with $K_f = \mathrm{dareGain}(A, B, R, P)$. -/
theorem DARETerminalCost.terminalCostConstraint {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} {W : Set (DistSpace q)} (hcost : PosSemidefCost Q R P)
    (hdare : DARETerminalCost A B G Q R P Z Xf W) :
    TerminalCostConstraint A B G Q R P Z Xf W := by
  rcases hcost with ⟨hQ, _, _⟩
  rcases hdare with ⟨hR, hP, hP_eq, hZ_mem, hXf_mem, hint⟩
  refine ⟨hP.posSemidef, hint, dareGain A B R P, ?_, hZ_mem, hXf_mem⟩
  have hricc : Matrix.riccatiStep A B Q R P = P := by
    rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
    calc
      Q + Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A)
          = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) + Q := by abel
      _ = P := hP_eq.symm
  have hjoseph := Matrix.riccatiStep_eq_joseph A B hQ hR hP.posSemidef
  rw [hricc] at hjoseph
  have hgain : A + B * dareGain A B R P = A - B * Matrix.lqrGain A B R P := by
    rw [dareGain_eq_neg_lqrGain, Matrix.mul_neg, sub_eq_add_neg]
  have hRgain : (dareGain A B R P)ᵀ * R * dareGain A B R P =
      (Matrix.lqrGain A B R P)ᵀ * R * Matrix.lqrGain A B R P := by
    rw [dareGain_eq_neg_lqrGain, transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg]
  rw [hgain, hRgain]
  have hzero :
      P - Q - (Matrix.lqrGain A B R P)ᵀ * R * Matrix.lqrGain A B R P -
        (A - B * Matrix.lqrGain A B R P)ᵀ * P * (A - B * Matrix.lqrGain A B R P) = 0 := by
    calc
      P - Q - (Matrix.lqrGain A B R P)ᵀ * R * Matrix.lqrGain A B R P -
            (A - B * Matrix.lqrGain A B R P)ᵀ * P * (A - B * Matrix.lqrGain A B R P)
          = P - (Q + (Matrix.lqrGain A B R P)ᵀ * R * Matrix.lqrGain A B R P +
              (A - B * Matrix.lqrGain A B R P)ᵀ * P * (A - B * Matrix.lqrGain A B R P)) := by abel
      _ = 0 := sub_eq_zero.mpr hjoseph
  rw [hzero]
  exact Matrix.PosSemidef.zero

end Assumptions

end Papers.arxiv_2309_12758
