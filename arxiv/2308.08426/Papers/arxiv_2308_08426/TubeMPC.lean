module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oshin, Hassan Almubarak, Evangelos A.
   Theodorou, "Differentiable Robust Model Predictive Control", arXiv:2308.08426v3,
   https://arxiv.org/abs/2308.08426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Tube-Based Model Predictive Control and Discrete Barrier States

Formalization of tube-based MPC, quadratic ancillary tracking costs, robust tube invariance, and
discrete barrier states (DBaS) from Section 2 of Oshin, Almubarak, and Theodorou, *Differentiable
Robust Model Predictive Control* (`arXiv:2308.08426v3`), verified under standard Lean axioms:

1. **Uncertain dynamics and MPC formulations**: additive uncertain dynamics `uncertainStep`,
   rollout `uncertainTrajectory` via `Dynamics.stateRollout`, finite-horizon cost
   `mpcTrajectoryCost`, admissible controls `admissibleControls`, nominal and ancillary MPC
   optimality predicates (`IsNominalMpcSolution`, `IsAncillaryMpcSolution`), Hilbert-space
   quadratic tracking costs (`quadraticTrackingRunningCost`, `quadraticTrackingTerminalCost`) with
   nonnegativity, zero-cost trajectory matching under strict positivity, zero-cost ancillary
   optimality when initialized on a feasible nominal trajectory, and concrete 2D Euclidean
   non-vacuity producers (`exists_nominalMpcSolution_quadratic`,
   `exists_ancillaryMpcSolution_quadratic`).
2. **Tube tightening and robust positive invariance**: safety invariance under metric tightening
   (`mem_of_tightened_tube`), time-varying closed-loop trajectory tube invariance
   (`uncertainTrajectory_mem_tube`), and closed-loop robust positive invariance
   (`isRobustPositiveInvariantSet_tube`, `stateRollout_mem_of_isRobustPositiveInvariantSet`,
   `isRobustPositiveInvariantSet_closedBall_tube`) on `Dynamics.IsRobustPositiveInvariantSet`.
3. **Discrete Barrier States (DBaS)**: strict superlevel safe set `safeSet`, inverse and
   logarithmic barriers (`invBarrier`, `logBarrier`), DBaS step `dbasStep`, safety-embedded
   system `safetyEmbeddedStep`, geometric barrier-error recursion, equivalence of barrier-state
   boundedness with a uniform positive safety margin $\exists \delta > 0, \forall k, \delta \le
   h(x_k)$, and a smooth Euclidean counterexample
   (`isPositiveInvariantSet_counterexample_dbas`,
   `counterexample_dbas_bounded_of_forward_invariant`) showing forward invariance of `safeSet h`
   alone does not keep `invBarrier` or `logBarrier` bounded as $h(x_k) \to 0^+$.

## Main declarations

- `Papers.arxiv_2308_08426.uncertainStep`, `Papers.arxiv_2308_08426.uncertainTrajectory`,
  `Papers.arxiv_2308_08426.mpcTrajectoryCost`, `Papers.arxiv_2308_08426.admissibleControls`,
  `Papers.arxiv_2308_08426.IsNominalMpcSolution`,
  `Papers.arxiv_2308_08426.exists_nominalMpcSolution_quadratic`,
  `Papers.arxiv_2308_08426.ancillaryMpcCost`,
  `Papers.arxiv_2308_08426.IsAncillaryMpcSolution`,
  `Papers.arxiv_2308_08426.exists_ancillaryMpcSolution_quadratic`.
- `Papers.arxiv_2308_08426.quadraticTrackingRunningCost`,
  `Papers.arxiv_2308_08426.quadraticTrackingTerminalCost`,
  `Papers.arxiv_2308_08426.ancillaryMpcCost_quadraticTracking_nonneg`,
  `Papers.arxiv_2308_08426.ancillaryMpcCost_quadraticTracking_eq_zero_iff`,
  `Papers.arxiv_2308_08426.isAncillaryMpcSolution_quadraticTracking_of_eq_init`.
- `Papers.arxiv_2308_08426.mem_of_tightened_tube`,
  `Papers.arxiv_2308_08426.uncertainTrajectory_mem_tube`,
  `Papers.arxiv_2308_08426.isRobustPositiveInvariantSet_tube`,
  `Papers.arxiv_2308_08426.stateRollout_mem_of_isRobustPositiveInvariantSet`,
  `Papers.arxiv_2308_08426.isRobustPositiveInvariantSet_closedBall_tube`.
- `Papers.arxiv_2308_08426.safeSet`, `Papers.arxiv_2308_08426.invBarrier`,
  `Papers.arxiv_2308_08426.logBarrier`, `Papers.arxiv_2308_08426.dbasStep`,
  `Papers.arxiv_2308_08426.safetyEmbeddedStep`,
  `Papers.arxiv_2308_08426.safetyEmbedded_rollout_error_eq`,
  `Papers.arxiv_2308_08426.safetyEmbedded_rollout_bdd_iff`,
  `Papers.arxiv_2308_08426.safetyEmbedded_rollout_invBarrier_bdd_iff_margin`,
  `Papers.arxiv_2308_08426.safetyEmbedded_rollout_logBarrier_bdd_iff_margin`,
  `Papers.arxiv_2308_08426.safetyEmbedded_rollout_logBarrier_bddAbove_iff_margin`,
  `Papers.arxiv_2308_08426.isPositiveInvariantSet_counterexample_dbas`,
  `Papers.arxiv_2308_08426.counterexample_dbas_bounded_of_forward_invariant`.

## Source correspondence

In `sections/2_tube_mpc.tex`:
- : `Papers.arxiv_2308_08426.uncertainStep`,
  `Papers.arxiv_2308_08426.uncertainTrajectory`,
  `Papers.arxiv_2308_08426.uncertainTrajectory_zero_disturbance`.
- : `Papers.arxiv_2308_08426.mpcTrajectoryCost`,
  `Papers.arxiv_2308_08426.admissibleControls`, `Papers.arxiv_2308_08426.IsNominalMpcSolution`,
  `Papers.arxiv_2308_08426.exists_nominalMpcSolution_quadratic`,
  `Papers.arxiv_2308_08426.mem_of_tightened_tube`,
  `Papers.arxiv_2308_08426.uncertainTrajectory_mem_tube`,
  `Papers.arxiv_2308_08426.isRobustPositiveInvariantSet_tube`.
- : `Papers.arxiv_2308_08426.ancillaryMpcCost`,
  `Papers.arxiv_2308_08426.IsAncillaryMpcSolution`,
  `Papers.arxiv_2308_08426.exists_ancillaryMpcSolution_quadratic`,
  `Papers.arxiv_2308_08426.quadraticTrackingRunningCost`,
  `Papers.arxiv_2308_08426.quadraticTrackingTerminalCost`,
  `Papers.arxiv_2308_08426.ancillaryMpcCost_quadraticTracking_eq_zero_iff`,
  `Papers.arxiv_2308_08426.isAncillaryMpcSolution_quadraticTracking_of_eq_init`.
- , : `Papers.arxiv_2308_08426.safeSet`,
  `Papers.arxiv_2308_08426.invBarrier`, `Papers.arxiv_2308_08426.logBarrier`,
  `Papers.arxiv_2308_08426.dbasStep`, `Papers.arxiv_2308_08426.safetyEmbeddedStep`,
  `Papers.arxiv_2308_08426.safetyEmbedded_rollout_error_eq`,
  `Papers.arxiv_2308_08426.safetyEmbedded_rollout_invBarrier_bdd_iff_margin`,
  `Papers.arxiv_2308_08426.safetyEmbedded_rollout_logBarrier_bdd_iff_margin`,
  `Papers.arxiv_2308_08426.safetyEmbedded_rollout_logBarrier_bddAbove_iff_margin`,
  `Papers.arxiv_2308_08426.isPositiveInvariantSet_counterexample_dbas`,
  `Papers.arxiv_2308_08426.counterexample_dbas_bounded_of_forward_invariant`.

## Formalization Notes

In `sections/2_tube_mpc.tex` (, `arXiv:2308.08426v3`):
- The prose states that $\mathbb{X} = \{x \mid h(x) > 0\}$ is forward invariant if and only if
  the barrier state $b_k$ remains bounded for all time when starting in $\mathbb{X}$. Because
  $1/\zeta$ and $-\log\zeta$ diverge as $\zeta \to 0^+$, safe trajectories approaching
  $\partial\mathbb{X}$ satisfy $h(x_k) > 0$ for all $k$ while $b_k \to +\infty$
  (`counterexample_dbas_bounded_of_forward_invariant`). Along a safe rollout with $|\gamma| \le 1$,
  boundedness of $b_k$ (or upper-boundedness for `logBarrier`) is equivalent to a uniform positive
  margin $\exists \delta > 0, \forall k, \delta \le h(x_k)$.
-/

@[expose] public section

namespace Papers.arxiv_2308_08426

open PaperLib
open scoped RealInnerProductSpace

/-! ## Part 1: Uncertain Dynamics, Nominal and Ancillary MPC, and Quadratic Tracking -/

section UncertainDynamics
variable {X U : Type*} [Add X]

/-- One-step additive uncertain dynamics $f_{\mathrm{true}}(x, u, w) = f(x, u) + w$. -/
def uncertainStep (f : X → U → X) (x : X) (u : U) (w : X) : X := f x u + w

theorem uncertainStep_def (f : X → U → X) : uncertainStep f = fun x u w ↦ f x u + w := rfl
@[simp, grind =] lemma uncertainStep_apply (f : X → U → X) (x : X) (u : U) (w : X) :
    uncertainStep f x u w = f x u + w := rfl

/-- Discrete-time uncertain state trajectory under `uncertainStep f` rolled out via
`Dynamics.stateRollout`, with control sequence `u` and disturbance sequence `w`. -/
def uncertainTrajectory (f : X → U → X) (x₀ : X) (u : ℕ → U) (w : ℕ → X) : ℕ → X :=
  Dynamics.stateRollout (fun _ x p ↦ uncertainStep f x p.1 p.2) x₀ (fun k ↦ (u k, w k))

theorem uncertainTrajectory_def (f : X → U → X) (x₀ : X) (u : ℕ → U) (w : ℕ → X) :
    uncertainTrajectory f x₀ u w =
      Dynamics.stateRollout (fun _ x p ↦ uncertainStep f x p.1 p.2) x₀ (fun k ↦ (u k, w k)) := rfl
@[simp, grind =] lemma uncertainTrajectory_zero (f : X → U → X) (x₀ : X) (u : ℕ → U) (w : ℕ → X) :
    uncertainTrajectory f x₀ u w 0 = x₀ := rfl
@[simp, grind =]
lemma uncertainTrajectory_succ (f : X → U → X) (x₀ : X) (u : ℕ → U) (w : ℕ → X) (k : ℕ) :
    uncertainTrajectory f x₀ u w (k + 1) = f (uncertainTrajectory f x₀ u w k) (u k) + w k := rfl

end UncertainDynamics

section UncertainZero
variable {X U : Type*} [AddMonoid X]

/-- Under zero disturbance, `uncertainTrajectory` coincides with the nominal `stateRollout`. -/
theorem uncertainTrajectory_zero_disturbance (f : X → U → X) (x₀ : X) (u : ℕ → U) :
    uncertainTrajectory f x₀ u (fun _ ↦ 0) = Dynamics.stateRollout (fun _ ↦ f) x₀ u := by
  funext k; induction k with | zero => rfl | succ k ih => simp [ih]

end UncertainZero

section MpcFormulation
variable {X U : Type*}

/-- Finite-horizon MPC trajectory cost $\sum_{k=0}^{N-1} \ell(x_k, u_k) + \varphi(x_N)$ along the
nominal rollout of `f` from `x₀`. -/
def mpcTrajectoryCost (ℓ : X → U → ℝ) (φ : X → ℝ) (f : X → U → X) (N : ℕ)
    (x₀ : X) (u : ℕ → U) : ℝ :=
  (∑ k ∈ Finset.range N, ℓ (Dynamics.stateRollout (fun _ ↦ f) x₀ u k) (u k)) +
    φ (Dynamics.stateRollout (fun _ ↦ f) x₀ u N)

theorem mpcTrajectoryCost_def (ℓ : X → U → ℝ) (φ : X → ℝ) (f : X → U → X) (N : ℕ)
    (x₀ : X) (u : ℕ → U) :
    mpcTrajectoryCost ℓ φ f N x₀ u =
      (∑ k ∈ Finset.range N, ℓ (Dynamics.stateRollout (fun _ ↦ f) x₀ u k) (u k)) +
        φ (Dynamics.stateRollout (fun _ ↦ f) x₀ u N) := rfl
@[simp, grind =] lemma mpcTrajectoryCost_zero (ℓ : X → U → ℝ) (φ : X → ℝ) (f : X → U → X)
    (x₀ : X) (u : ℕ → U) : mpcTrajectoryCost ℓ φ f 0 x₀ u = φ x₀ := by simp [mpcTrajectoryCost]

/-- Admissible open-loop control sequences for horizon `N` from initial state `x₀`:
all controls up to `N - 1` lie in `𝕌` and all rolled-out states up to `N` lie in `𝕏`. -/
def admissibleControls (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (N : ℕ) (x₀ : X) : Set (ℕ → U) :=
  {u | (∀ k < N, u k ∈ 𝕌) ∧ ∀ k ≤ N, Dynamics.stateRollout (fun _ ↦ f) x₀ u k ∈ 𝕏}

theorem admissibleControls_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (N : ℕ) (x₀ : X) :
    admissibleControls f 𝕏 𝕌 N x₀ =
      {u | (∀ k < N, u k ∈ 𝕌) ∧ ∀ k ≤ N, Dynamics.stateRollout (fun _ ↦ f) x₀ u k ∈ 𝕏} := rfl
@[simp, grind =]
lemma mem_admissibleControls_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {N : ℕ} {x₀ : X}
    {u : ℕ → U} :
    u ∈ admissibleControls f 𝕏 𝕌 N x₀ ↔
      (∀ k < N, u k ∈ 𝕌) ∧ ∀ k ≤ N, Dynamics.stateRollout (fun _ ↦ f) x₀ u k ∈ 𝕏 := Iff.rfl

/-- Tightening the state constraint set `𝕏Bar ⊆ 𝕏` preserves open-loop admissibility in `𝕏`. -/
theorem admissibleControls_mono {f : X → U → X} {𝕏Bar 𝕏 : Set X} (hX : 𝕏Bar ⊆ 𝕏)
    {𝕌 : Set U} {N : ℕ} {x₀ : X} :
    admissibleControls f 𝕏Bar 𝕌 N x₀ ⊆ admissibleControls f 𝕏 𝕌 N x₀ :=
  fun _ ⟨hu, hx⟩ ↦ ⟨hu, fun k hk ↦ hX (hx k hk)⟩

/-- Nominal MPC optimality predicate: `uBar` is admissible for tightened state constraints `𝕏Bar`
and input constraints `𝕌`, and minimizes `mpcTrajectoryCost ℓBar φBar f N xBar₀` over
`admissibleControls f 𝕏Bar 𝕌 N xBar₀`. -/
def IsNominalMpcSolution (ℓBar : X → U → ℝ) (φBar : X → ℝ) (f : X → U → X)
    (𝕏Bar : Set X) (𝕌 : Set U) (N : ℕ) (xBar₀ : X) (uBar : ℕ → U) : Prop :=
  uBar ∈ admissibleControls f 𝕏Bar 𝕌 N xBar₀ ∧
    ∀ u ∈ admissibleControls f 𝕏Bar 𝕌 N xBar₀,
      mpcTrajectoryCost ℓBar φBar f N xBar₀ uBar ≤ mpcTrajectoryCost ℓBar φBar f N xBar₀ u

theorem isNominalMpcSolution_def (ℓBar : X → U → ℝ) (φBar : X → ℝ) (f : X → U → X)
    (𝕏Bar : Set X) (𝕌 : Set U) (N : ℕ) (xBar₀ : X) (uBar : ℕ → U) :
    IsNominalMpcSolution ℓBar φBar f 𝕏Bar 𝕌 N xBar₀ uBar =
      (uBar ∈ admissibleControls f 𝕏Bar 𝕌 N xBar₀ ∧
        ∀ u ∈ admissibleControls f 𝕏Bar 𝕌 N xBar₀,
          mpcTrajectoryCost ℓBar φBar f N xBar₀ uBar ≤
            mpcTrajectoryCost ℓBar φBar f N xBar₀ u) := rfl
@[simp, grind =]
lemma isNominalMpcSolution_iff {ℓBar : X → U → ℝ} {φBar : X → ℝ} {f : X → U → X}
    {𝕏Bar : Set X} {𝕌 : Set U} {N : ℕ} {xBar₀ : X} {uBar : ℕ → U} :
    IsNominalMpcSolution ℓBar φBar f 𝕏Bar 𝕌 N xBar₀ uBar ↔
      uBar ∈ admissibleControls f 𝕏Bar 𝕌 N xBar₀ ∧
        ∀ u ∈ admissibleControls f 𝕏Bar 𝕌 N xBar₀,
          mpcTrajectoryCost ℓBar φBar f N xBar₀ uBar ≤
            mpcTrajectoryCost ℓBar φBar f N xBar₀ u := Iff.rfl

/-- Finite-horizon ancillary MPC tracking cost
$\sum_{k=0}^{N-1} \ell(x_k, u_k, \bar{x}_k, \bar{u}_k) + \varphi(x_N, \bar{x}_N)$
tracking a nominal reference pair `(xBar, uBar)` under nominal dynamics `f`. -/
def ancillaryMpcCost (ℓ : X → U → X → U → ℝ) (φ : X → X → ℝ) (f : X → U → X) (N : ℕ)
    (xBar : ℕ → X) (uBar : ℕ → U) (x₀ : X) (u : ℕ → U) : ℝ :=
  (∑ k ∈ Finset.range N, ℓ (Dynamics.stateRollout (fun _ ↦ f) x₀ u k) (u k) (xBar k) (uBar k)) +
    φ (Dynamics.stateRollout (fun _ ↦ f) x₀ u N) (xBar N)

theorem ancillaryMpcCost_def (ℓ : X → U → X → U → ℝ) (φ : X → X → ℝ) (f : X → U → X) (N : ℕ)
    (xBar : ℕ → X) (uBar : ℕ → U) (x₀ : X) (u : ℕ → U) :
    ancillaryMpcCost ℓ φ f N xBar uBar x₀ u =
      (∑ k ∈ Finset.range N,
        ℓ (Dynamics.stateRollout (fun _ ↦ f) x₀ u k) (u k) (xBar k) (uBar k)) +
        φ (Dynamics.stateRollout (fun _ ↦ f) x₀ u N) (xBar N) := rfl
@[simp, grind =] lemma ancillaryMpcCost_zero (ℓ : X → U → X → U → ℝ) (φ : X → X → ℝ)
    (f : X → U → X) (xBar : ℕ → X) (uBar : ℕ → U) (x₀ : X) (u : ℕ → U) :
    ancillaryMpcCost ℓ φ f 0 xBar uBar x₀ u = φ x₀ (xBar 0) := by simp [ancillaryMpcCost]

/-- Ancillary MPC optimality predicate: `uStar` is admissible for `(𝕏, 𝕌)` from `x₀` and
minimizes `ancillaryMpcCost ℓ φ f N xBar uBar x₀` over `admissibleControls f 𝕏 𝕌 N x₀`. -/
def IsAncillaryMpcSolution (ℓ : X → U → X → U → ℝ) (φ : X → X → ℝ) (f : X → U → X)
    (𝕏 : Set X) (𝕌 : Set U) (N : ℕ) (xBar : ℕ → X) (uBar : ℕ → U)
    (x₀ : X) (uStar : ℕ → U) : Prop :=
  uStar ∈ admissibleControls f 𝕏 𝕌 N x₀ ∧
    ∀ u ∈ admissibleControls f 𝕏 𝕌 N x₀,
      ancillaryMpcCost ℓ φ f N xBar uBar x₀ uStar ≤ ancillaryMpcCost ℓ φ f N xBar uBar x₀ u

theorem isAncillaryMpcSolution_def (ℓ : X → U → X → U → ℝ) (φ : X → X → ℝ) (f : X → U → X)
    (𝕏 : Set X) (𝕌 : Set U) (N : ℕ) (xBar : ℕ → X) (uBar : ℕ → U)
    (x₀ : X) (uStar : ℕ → U) :
    IsAncillaryMpcSolution ℓ φ f 𝕏 𝕌 N xBar uBar x₀ uStar =
      (uStar ∈ admissibleControls f 𝕏 𝕌 N x₀ ∧
        ∀ u ∈ admissibleControls f 𝕏 𝕌 N x₀,
          ancillaryMpcCost ℓ φ f N xBar uBar x₀ uStar ≤
            ancillaryMpcCost ℓ φ f N xBar uBar x₀ u) := rfl
@[simp, grind =]
lemma isAncillaryMpcSolution_iff {ℓ : X → U → X → U → ℝ} {φ : X → X → ℝ} {f : X → U → X}
    {𝕏 : Set X} {𝕌 : Set U} {N : ℕ} {xBar : ℕ → X} {uBar : ℕ → U}
    {x₀ : X} {uStar : ℕ → U} :
    IsAncillaryMpcSolution ℓ φ f 𝕏 𝕌 N xBar uBar x₀ uStar ↔
      uStar ∈ admissibleControls f 𝕏 𝕌 N x₀ ∧
        ∀ u ∈ admissibleControls f 𝕏 𝕌 N x₀,
          ancillaryMpcCost ℓ φ f N xBar uBar x₀ uStar ≤
            ancillaryMpcCost ℓ φ f N xBar uBar x₀ u := Iff.rfl

end MpcFormulation

section QuadraticTracking

private lemma inner_clm_nonneg_of_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : V →L[ℝ] V} (hA : ∀ v ≠ 0, 0 < ⟪A v, v⟫) (v : V) : 0 ≤ ⟪A v, v⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (hA v hv).le

private lemma inner_clm_eq_zero_iff_of_pos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A : V →L[ℝ] V} (hA : ∀ v ≠ 0, 0 < ⟪A v, v⟫) (v : V) :
    ⟪A v, v⟫ = 0 ↔ v = 0 :=
  ⟨fun h0 ↦ by by_contra hv; exact (hA v hv).ne' h0, fun hv ↦ by simp [hv]⟩

section Terminal
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Quadratic ancillary terminal tracking cost
$\varphi(x, \bar{x}) = \langle Q(x - \bar{x}), x - \bar{x} \rangle$. -/
def quadraticTrackingTerminalCost (Q : X →L[ℝ] X) (x xBar : X) : ℝ := ⟪Q (x - xBar), x - xBar⟫

theorem quadraticTrackingTerminalCost_def (Q : X →L[ℝ] X) :
    quadraticTrackingTerminalCost Q = fun x xBar ↦ ⟪Q (x - xBar), x - xBar⟫ := rfl
@[simp, grind =] lemma quadraticTrackingTerminalCost_apply (Q : X →L[ℝ] X) (x xBar : X) :
    quadraticTrackingTerminalCost Q x xBar = ⟪Q (x - xBar), x - xBar⟫ := rfl

/-- Nonnegativity of `quadraticTrackingTerminalCost` for positive semidefinite `Q`. -/
theorem quadraticTrackingTerminalCost_nonneg {Q : X →L[ℝ] X} (hQ : ∀ v, 0 ≤ ⟪Q v, v⟫)
    (x xBar : X) : 0 ≤ quadraticTrackingTerminalCost Q x xBar := hQ (x - xBar)

end Terminal

section Running
variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Quadratic ancillary running tracking cost
$\ell(x, u, \bar{x}, \bar{u}) = \langle Q(x - \bar{x}), x - \bar{x} \rangle +
\langle R(u - \bar{u}), u - \bar{u} \rangle$. -/
def quadraticTrackingRunningCost (Q : X →L[ℝ] X) (R : U →L[ℝ] U)
    (x : X) (u : U) (xBar : X) (uBar : U) : ℝ :=
  ⟪Q (x - xBar), x - xBar⟫ + ⟪R (u - uBar), u - uBar⟫

theorem quadraticTrackingRunningCost_def (Q : X →L[ℝ] X) (R : U →L[ℝ] U) :
    quadraticTrackingRunningCost Q R =
      fun x u xBar uBar ↦ ⟪Q (x - xBar), x - xBar⟫ + ⟪R (u - uBar), u - uBar⟫ := rfl
@[simp, grind =] lemma quadraticTrackingRunningCost_apply (Q : X →L[ℝ] X) (R : U →L[ℝ] U)
    (x : X) (u : U) (xBar : X) (uBar : U) :
    quadraticTrackingRunningCost Q R x u xBar uBar =
      ⟪Q (x - xBar), x - xBar⟫ + ⟪R (u - uBar), u - uBar⟫ := rfl

/-- Nonnegativity of `quadraticTrackingRunningCost` for positive semidefinite `Q` and `R`. -/
theorem quadraticTrackingRunningCost_nonneg {Q : X →L[ℝ] X} {R : U →L[ℝ] U}
    (hQ : ∀ v, 0 ≤ ⟪Q v, v⟫) (hR : ∀ v, 0 ≤ ⟪R v, v⟫)
    (x : X) (u : U) (xBar : X) (uBar : U) :
    0 ≤ quadraticTrackingRunningCost Q R x u xBar uBar :=
  add_nonneg (hQ (x - xBar)) (hR (u - uBar))

/-- Nonnegativity of the finite-horizon quadratic ancillary tracking cost when `Q` and `R` are
positive semidefinite. -/
theorem ancillaryMpcCost_quadraticTracking_nonneg {Q : X →L[ℝ] X} {R : U →L[ℝ] U}
    (hQ : ∀ v, 0 ≤ ⟪Q v, v⟫) (hR : ∀ v, 0 ≤ ⟪R v, v⟫)
    (f : X → U → X) (N : ℕ) (xBar : ℕ → X) (uBar : ℕ → U) (x₀ : X) (u : ℕ → U) :
    0 ≤ ancillaryMpcCost (quadraticTrackingRunningCost Q R) (quadraticTrackingTerminalCost Q)
      f N xBar uBar x₀ u :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ quadraticTrackingRunningCost_nonneg hQ hR _ _ _ _)
    (quadraticTrackingTerminalCost_nonneg hQ _ _)

/-- Under strictly positive definite weights `Q` and `R`, the quadratic ancillary MPC tracking cost
vanishes if and only if the rolled-out states match `xBar` through step `N` and the controls match
`uBar` prior to step `N`. -/
theorem ancillaryMpcCost_quadraticTracking_eq_zero_iff {Q : X →L[ℝ] X} {R : U →L[ℝ] U}
    (hQ : ∀ v ≠ 0, 0 < ⟪Q v, v⟫) (hR : ∀ v ≠ 0, 0 < ⟪R v, v⟫)
    (f : X → U → X) (N : ℕ) (xBar : ℕ → X) (uBar : ℕ → U) (x₀ : X) (u : ℕ → U) :
    ancillaryMpcCost (quadraticTrackingRunningCost Q R) (quadraticTrackingTerminalCost Q)
        f N xBar uBar x₀ u = 0 ↔
      (∀ k ≤ N, Dynamics.stateRollout (fun _ ↦ f) x₀ u k = xBar k) ∧
        ∀ k < N, u k = uBar k := by
  have hQ0 := inner_clm_nonneg_of_pos hQ
  have hR0 := inner_clm_nonneg_of_pos hR
  rw [ancillaryMpcCost_def, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ quadraticTrackingRunningCost_nonneg hQ0 hR0 _ _ _ _)
    (quadraticTrackingTerminalCost_nonneg hQ0 _ _),
    Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ quadraticTrackingRunningCost_nonneg hQ0 hR0 _ _ _ _)]
  constructor
  · rintro ⟨hsum, hterm⟩
    have hN : Dynamics.stateRollout (fun _ ↦ f) x₀ u N = xBar N :=
      sub_eq_zero.mp ((inner_clm_eq_zero_iff_of_pos hQ _).mp hterm)
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rcases lt_or_eq_of_le hk with hlt | rfl
      · have hk0 := hsum k (Finset.mem_range.mpr hlt)
        rw [quadraticTrackingRunningCost_apply, add_eq_zero_iff_of_nonneg (hQ0 _) (hR0 _)] at hk0
        exact sub_eq_zero.mp ((inner_clm_eq_zero_iff_of_pos hQ _).mp hk0.1)
      · exact hN
    · have hk0 := hsum k (Finset.mem_range.mpr hk)
      rw [quadraticTrackingRunningCost_apply, add_eq_zero_iff_of_nonneg (hQ0 _) (hR0 _)] at hk0
      exact sub_eq_zero.mp ((inner_clm_eq_zero_iff_of_pos hR _).mp hk0.2)
  · rintro ⟨hx, hu⟩
    exact ⟨fun k hk ↦ by simp [hx k (Finset.mem_range.mp hk).le, hu k (Finset.mem_range.mp hk)],
      by simp [hx N le_rfl]⟩

/-- When `x₀ = xBar 0` and `(xBar, uBar)` is a feasible trajectory for `(f, 𝕏, 𝕌)` over horizon `N`
under positive semidefinite weights `Q` and `R`, `uBar` achieves zero quadratic tracking cost and
is an optimal solution of the ancillary MPC problem. -/
theorem isAncillaryMpcSolution_quadraticTracking_of_eq_init {Q : X →L[ℝ] X} {R : U →L[ℝ] U}
    (hQ : ∀ v, 0 ≤ ⟪Q v, v⟫) (hR : ∀ v, 0 ≤ ⟪R v, v⟫)
    (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (N : ℕ)
    (xBar : ℕ → X) (uBar : ℕ → U) {x₀ : X} (hx₀ : x₀ = xBar 0)
    (hdyn : ∀ k < N, xBar (k + 1) = f (xBar k) (uBar k))
    (hu : ∀ k < N, uBar k ∈ 𝕌) (hx : ∀ k ≤ N, xBar k ∈ 𝕏) :
    ancillaryMpcCost (quadraticTrackingRunningCost Q R) (quadraticTrackingTerminalCost Q)
        f N xBar uBar x₀ uBar = 0 ∧
      IsAncillaryMpcSolution (quadraticTrackingRunningCost Q R) (quadraticTrackingTerminalCost Q)
        f 𝕏 𝕌 N xBar uBar x₀ uBar := by
  have hroll : ∀ k ≤ N, Dynamics.stateRollout (fun _ ↦ f) x₀ uBar k = xBar k := by
    intro k hk
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      rw [Dynamics.stateRollout_succ, ih (Nat.le_of_succ_le hk), hdyn k (Nat.lt_of_succ_le hk)]
  have hzero : ancillaryMpcCost (quadraticTrackingRunningCost Q R)
      (quadraticTrackingTerminalCost Q) f N xBar uBar x₀ uBar = 0 := by
    rw [ancillaryMpcCost_def, Finset.sum_eq_zero fun k hk ↦ by
      simp [hroll k (Finset.mem_range.mp hk).le]]
    simp [hroll N le_rfl]
  exact ⟨hzero, ⟨⟨hu, fun k hk ↦ hroll k hk ▸ hx k hk⟩, fun u _ ↦ hzero.trans_le
    (ancillaryMpcCost_quadraticTracking_nonneg hQ hR f N xBar uBar x₀ u)⟩⟩

end Running
end QuadraticTracking

/-! ## Part 2: Tube Tightening and Robust Positive Invariance -/

section TubeTightening

/-- **Tube-tightening safety invariance**: if `𝕏Bar ⊆ 𝕏` is tightened by margin `r ≥ 0` so that
`Metric.closedBall xBar r ⊆ 𝕏` for every `xBar ∈ 𝕏Bar`, and the true trajectory `x` stays within
distance `r` of a nominal trajectory `xBar` taking values in `𝕏Bar`, then `x t ∈ 𝕏` for all `t`. -/
theorem mem_of_tightened_tube {X : Type*} [PseudoMetricSpace X] {𝕏 𝕏Bar : Set X} {r : ℝ}
    (htight : ∀ xBar ∈ 𝕏Bar, Metric.closedBall xBar r ⊆ 𝕏)
    {x xBar : ℕ → X} (hnom : ∀ t, xBar t ∈ 𝕏Bar) (htube : ∀ t, dist (x t) (xBar t) ≤ r) :
    ∀ t, x t ∈ 𝕏 :=
  fun t ↦ htight (xBar t) (hnom t) (Metric.mem_closedBall.mpr (htube t))

/-- **Robust positive invariance of a closed-loop tube set**: given a closed-loop state-feedback
law `π : X → U` for additive uncertain dynamics `uncertainStep f` under disturbances `𝕎`, if `Ω`
satisfies `Ω ⊆ 𝕏` and `f x (π x) + w ∈ Ω` for all `x ∈ Ω` and `w ∈ 𝕎`, then `Ω` is robust
positive invariant (`Dynamics.IsRobustPositiveInvariantSet`). -/
theorem isRobustPositiveInvariantSet_tube {X U : Type*} [Add X]
    (f : X → U → X) (π : X → U) (𝕏 𝕎 Ω : Set X)
    (hΩX : Ω ⊆ 𝕏) (hstep : ∀ x ∈ Ω, ∀ w ∈ 𝕎, uncertainStep f x (π x) w ∈ Ω) :
    Dynamics.IsRobustPositiveInvariantSet (fun x w ↦ uncertainStep f x (π x) w) 𝕏 𝕎 Ω :=
  ⟨hΩX, hstep⟩

/-- Every trajectory of a closed-loop system starting inside a robust positive invariant set `Ω`
under disturbances in `𝕎` stays inside `Ω` and hence inside `𝕏` for all steps `t`. -/
theorem stateRollout_mem_of_isRobustPositiveInvariantSet {X W : Type*}
    {g : X → W → X} {𝕏 Ω : Set X} {𝕎 : Set W}
    (hinv : Dynamics.IsRobustPositiveInvariantSet g 𝕏 𝕎 Ω)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {w : ℕ → W} (hw : ∀ t, w t ∈ 𝕎) (t : ℕ) :
    Dynamics.stateRollout (fun _ ↦ g) x₀ w t ∈ Ω ∧
      Dynamics.stateRollout (fun _ ↦ g) x₀ w t ∈ 𝕏 := by
  have hmem : ∀ k, Dynamics.stateRollout (fun _ ↦ g) x₀ w k ∈ Ω := fun k ↦ by
    induction k with | zero => exact hx₀ | succ k ih => exact hinv.step_mem ih (hw k)
  exact ⟨hmem t, hinv.subset (hmem t)⟩

/-- Metric ball tube invariance: if `Ω = Metric.closedBall xBar r` satisfies `Ω ⊆ 𝕏`,
`dist (f x (π x)) xBar ≤ c` on `Ω`, and `‖w‖ ≤ d` on `𝕎` with `c + d ≤ r`, then `Ω` is
robust positive invariant for `(x, w) ↦ uncertainStep f x (π x) w`. -/
theorem isRobustPositiveInvariantSet_closedBall_tube {X U : Type*} [SeminormedAddCommGroup X]
    (f : X → U → X) (π : X → U) (𝕏 𝕎 : Set X) (xBar : X) {r c d : ℝ}
    (hball : Metric.closedBall xBar r ⊆ 𝕏)
    (hf : ∀ x ∈ Metric.closedBall xBar r, dist (f x (π x)) xBar ≤ c)
    (hW : ∀ w ∈ 𝕎, ‖w‖ ≤ d) (hcd : c + d ≤ r) :
    Dynamics.IsRobustPositiveInvariantSet (fun x w ↦ uncertainStep f x (π x) w) 𝕏 𝕎
      (Metric.closedBall xBar r) := by
  refine ⟨hball, fun x hx w hw ↦ Metric.mem_closedBall.mpr ?_⟩
  calc dist (uncertainStep f x (π x) w) xBar
      ≤ dist (f x (π x) + w) (f x (π x)) + dist (f x (π x)) xBar := dist_triangle _ _ _
    _ = ‖w‖ + dist (f x (π x)) xBar := by rw [dist_eq_norm, add_sub_cancel_left]
    _ ≤ d + c := add_le_add (hW w hw) (hf x hx)
    _ ≤ r := by linarith

/-- **Time-varying trajectory tube invariance**: if `𝕏Bar` is tightened by margin `r` so that
`Metric.closedBall z r ⊆ 𝕏` for all `z ∈ 𝕏Bar`, `xBar` is a nominal trajectory in `𝕏Bar` under
`uBar`, `dist x₀ (xBar 0) ≤ r`, the feedback policy `π t` contracts closed-loop nominal steps within
`c` on the `r`-tube around `xBar t`, and disturbances satisfy `‖w t‖ ≤ d` with `c + d ≤ r`, then
the closed-loop uncertain rollout stays within distance `r` of `xBar t` and inside `𝕏` for all `t`.
-/
theorem uncertainTrajectory_mem_tube {X U : Type*} [SeminormedAddCommGroup X]
    (f : X → U → X) (π : ℕ → X → U) (𝕏 𝕏Bar : Set X) {r c d : ℝ}
    (htight : ∀ z ∈ 𝕏Bar, Metric.closedBall z r ⊆ 𝕏)
    {xBar : ℕ → X} {uBar : ℕ → U}
    (hnom_dyn : ∀ t, xBar (t + 1) = f (xBar t) (uBar t))
    (hnom_mem : ∀ t, xBar t ∈ 𝕏Bar) {x₀ : X} (hx₀ : dist x₀ (xBar 0) ≤ r)
    (hf_contract : ∀ t z, dist z (xBar t) ≤ r →
      dist (f z (π t z)) (f (xBar t) (uBar t)) ≤ c)
    {w : ℕ → X} (hw : ∀ t, ‖w t‖ ≤ d) (hcd : c + d ≤ r) :
    let x := Dynamics.stateRollout (fun t xt wt ↦ uncertainStep f xt (π t xt) wt) x₀ w
    (∀ t, dist (x t) (xBar t) ≤ r) ∧ ∀ t, x t ∈ 𝕏 := by
  intro x
  have htube : ∀ t, dist (x t) (xBar t) ≤ r := by
    intro t
    induction t with
    | zero => exact hx₀
    | succ t ih =>
      rw [show x (t + 1) = f (x t) (π t (x t)) + w t by rfl, hnom_dyn t]
      calc dist (f (x t) (π t (x t)) + w t) (f (xBar t) (uBar t))
          ≤ dist (f (x t) (π t (x t)) + w t) (f (x t) (π t (x t))) +
              dist (f (x t) (π t (x t))) (f (xBar t) (uBar t)) := dist_triangle _ _ _
        _ = ‖w t‖ + dist (f (x t) (π t (x t))) (f (xBar t) (uBar t)) := by
            rw [dist_eq_norm, add_sub_cancel_left]
        _ ≤ d + c := add_le_add (hw t) (hf_contract t (x t) ih)
        _ ≤ r := by linarith
  exact ⟨htube, mem_of_tightened_tube htight hnom_mem htube⟩

end TubeTightening

/-! ## Part 3: Discrete Barrier States (DBaS) and Safety-Embedded Dynamics -/

section DiscreteBarrierStates
variable {X U : Type*}

/-- Safe set $\mathbb{X} = \{x \mid h(x) > 0\}$ defined as the strict superlevel set of `h`. -/
def safeSet (h : X → ℝ) : Set X := {x | 0 < h x}

theorem safeSet_def (h : X → ℝ) : safeSet h = {x | 0 < h x} := rfl
@[simp, grind =] lemma mem_safeSet_iff {h : X → ℝ} {x : X} : x ∈ safeSet h ↔ 0 < h x := Iff.rfl

/-- Inverse barrier function $B(\zeta) = 1 / \zeta$. -/
noncomputable def invBarrier (ζ : ℝ) : ℝ := 1 / ζ

theorem invBarrier_def : invBarrier = fun ζ : ℝ ↦ 1 / ζ := rfl
@[simp, grind =] lemma invBarrier_apply (ζ : ℝ) : invBarrier ζ = 1 / ζ := rfl

/-- Logarithmic barrier function $B(\zeta) = -\log \zeta$. -/
noncomputable def logBarrier (ζ : ℝ) : ℝ := -Real.log ζ

theorem logBarrier_def : logBarrier = fun ζ : ℝ ↦ -Real.log ζ := rfl
@[simp, grind =] lemma logBarrier_apply (ζ : ℝ) : logBarrier ζ = -Real.log ζ := rfl

/-- Discrete Barrier State (DBaS) transition
$g(x, u, b) = B(h(f(x, u))) - \gamma (B(h(x)) - b)$. -/
def dbasStep (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ) (γ : ℝ) (x : X) (u : U) (b : ℝ) : ℝ :=
  B (h (f x u)) - γ * (B (h x) - b)

theorem dbasStep_def (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ) (γ : ℝ) :
    dbasStep f h B γ = fun x u b ↦ B (h (f x u)) - γ * (B (h x) - b) := rfl
@[simp, grind =] lemma dbasStep_apply (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ) (γ : ℝ)
    (x : X) (u : U) (b : ℝ) : dbasStep f h B γ x u b = B (h (f x u)) - γ * (B (h x) - b) := rfl

/-- Safety-embedded transition $\hat{f}((x, b), u) = (f(x, u), g(x, u, b))$. -/
def safetyEmbeddedStep (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ) (γ : ℝ)
    (xb : X × ℝ) (u : U) : X × ℝ :=
  (f xb.1 u, dbasStep f h B γ xb.1 u xb.2)

theorem safetyEmbeddedStep_def (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ) (γ : ℝ) :
    safetyEmbeddedStep f h B γ = fun xb u ↦ (f xb.1 u, dbasStep f h B γ xb.1 u xb.2) := rfl
@[simp, grind =] lemma safetyEmbeddedStep_apply (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ) (γ : ℝ)
    (xb : X × ℝ) (u : U) :
    safetyEmbeddedStep f h B γ xb u = (f xb.1 u, dbasStep f h B γ xb.1 u xb.2) := rfl

/-- The first component of the safety-embedded rollout agrees with the nominal state rollout. -/
theorem safetyEmbedded_rollout_fst (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ) (γ : ℝ)
    (x₀ : X) (b₀ : ℝ) (u : ℕ → U) (k : ℕ) :
    (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B γ) (x₀, b₀) u k).1 =
      Dynamics.stateRollout (fun _ ↦ f) x₀ u k := by
  induction k with | zero => rfl | succ k ih => simp [ih]

/-- **Exact geometric barrier-error recursion**: along any rollout of the safety-embedded system,
$b_k - B(h(x_k)) = \gamma^k (b_0 - B(h(x_0)))$. -/
theorem safetyEmbedded_rollout_error_eq (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ) (γ : ℝ)
    (x₀ : X) (b₀ : ℝ) (u : ℕ → U) (k : ℕ) :
    (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B γ) (x₀, b₀) u k).2 -
        B (h (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B γ) (x₀, b₀) u k).1) =
      γ ^ k * (b₀ - B (h x₀)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Dynamics.stateRollout_succ, safetyEmbeddedStep_apply, dbasStep_apply]
    have hring : ∀ a c d : ℝ, a - γ * (c - d) - a = γ * (d - c) := fun _ _ _ ↦ by ring
    rw [hring, ih, ← mul_assoc, ← pow_succ']

/-- Exact barrier tracking when initialized consistently ($b_0 = B(h(x_0))$):
$b_k = B(h(x_k))$ for all $k \in \mathbb{N}$. -/
theorem safetyEmbedded_rollout_eq_of_init (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ) (γ : ℝ)
    (x₀ : X) {b₀ : ℝ} (hb₀ : b₀ = B (h x₀)) (u : ℕ → U) (k : ℕ) :
    (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B γ) (x₀, b₀) u k).2 =
      B (h (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B γ) (x₀, b₀) u k).1) := by
  have herr := safetyEmbedded_rollout_error_eq f h B γ x₀ b₀ u k
  rw [sub_eq_zero.mpr hb₀, mul_zero] at herr; linarith

/-- Exact barrier tracking for $k \ge 1$ when the DBaS feedback gain vanishes ($\gamma = 0$). -/
theorem safetyEmbedded_rollout_eq_of_gamma_zero (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ)
    (x₀ : X) (b₀ : ℝ) (u : ℕ → U) {k : ℕ} (hk : 1 ≤ k) :
    (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B 0) (x₀, b₀) u k).2 =
      B (h (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B 0) (x₀, b₀) u k).1) := by
  have herr := safetyEmbedded_rollout_error_eq f h B 0 x₀ b₀ u k
  rw [zero_pow (by omega), zero_mul] at herr; linarith

/-- When $|\gamma| \le 1$, the embedded barrier state $b_k$ is uniformly bounded along a rollout
if and only if the barrier value $B(h(x_k))$ is uniformly bounded along that rollout. -/
theorem safetyEmbedded_rollout_bdd_iff (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ) {γ : ℝ}
    (hγ : |γ| ≤ 1) (x₀ : X) (b₀ : ℝ) (u : ℕ → U) :
    (∃ M, ∀ k, |(Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B γ) (x₀, b₀) u k).2| ≤ M) ↔
      ∃ M, ∀ k, |B (h (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B γ)
        (x₀, b₀) u k).1)| ≤ M := by
  let r := Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B γ) (x₀, b₀) u
  have hpow : ∀ k : ℕ, |γ ^ k * (b₀ - B (h x₀))| ≤ |b₀ - B (h x₀)| := fun k ↦ by
    rw [abs_mul, abs_pow]
    simpa using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg γ) hγ k) (abs_nonneg _)
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M + |b₀ - B (h x₀)|, fun k ↦ ?_⟩
    have herr := safetyEmbedded_rollout_error_eq f h B γ x₀ b₀ u k
    rw [show B (h (r k).1) = (r k).2 - γ ^ k * (b₀ - B (h x₀)) by dsimp [r]; linarith]
    exact (abs_sub _ _).trans (add_le_add (hM k) (hpow k))
  · rintro ⟨M, hM⟩
    refine ⟨M + |b₀ - B (h x₀)|, fun k ↦ ?_⟩
    have herr := safetyEmbedded_rollout_error_eq f h B γ x₀ b₀ u k
    rw [show (r k).2 = B (h (r k).1) + γ ^ k * (b₀ - B (h x₀)) by dsimp [r]; linarith]
    exact (abs_add_le _ _).trans (add_le_add (hM k) (hpow k))

/-- For the inverse barrier `invBarrier` with $|\gamma| \le 1$, along a rollout lying in
`safeSet h`, uniform boundedness of the barrier state $b_k$ is equivalent to a uniform positive
safety margin $\exists \delta > 0, \forall k, \delta \le h(x_k)$. -/
theorem safetyEmbedded_rollout_invBarrier_bdd_iff_margin (f : X → U → X) (h : X → ℝ) {γ : ℝ}
    (hγ : |γ| ≤ 1) (x₀ : X) (b₀ : ℝ) (u : ℕ → U)
    (hsafe : ∀ k, (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h invBarrier γ)
      (x₀, b₀) u k).1 ∈ safeSet h) :
    (∃ M, ∀ k, |(Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h invBarrier γ)
      (x₀, b₀) u k).2| ≤ M) ↔
      ∃ δ > 0, ∀ k, δ ≤ h (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h invBarrier γ)
        (x₀, b₀) u k).1 := by
  rw [safetyEmbedded_rollout_bdd_iff f h invBarrier hγ x₀ b₀ u]
  let r := Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h invBarrier γ) (x₀, b₀) u
  constructor
  · rintro ⟨M, hM⟩
    have hMpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine ⟨1 / max M 1, one_div_pos.mpr hMpos, fun k ↦ ?_⟩
    have hk_pos : 0 < h (r k).1 := hsafe k
    have h1 := hM k
    rw [invBarrier_apply, abs_of_pos (one_div_pos.mpr hk_pos)] at h1
    rw [div_le_iff₀ hMpos]
    have := (div_le_iff₀ hk_pos).mp (h1.trans (le_max_left M 1))
    linarith
  · rintro ⟨δ, hδ, hmargin⟩
    refine ⟨1 / δ, fun k ↦ ?_⟩
    rw [invBarrier_apply, abs_of_pos (one_div_pos.mpr (hsafe k))]
    exact one_div_le_one_div_of_le hδ (hmargin k)

/-- For the logarithmic barrier `logBarrier` with $|\gamma| \le 1$, along a rollout lying in
`safeSet h` whose safety value is bounded above (`∃ H, ∀ k, h x_k ≤ H`), uniform boundedness of
the barrier state $b_k$ is equivalent to a uniform positive safety margin
$\exists \delta > 0, \forall k, \delta \le h(x_k)$. -/
theorem safetyEmbedded_rollout_logBarrier_bdd_iff_margin (f : X → U → X) (h : X → ℝ) {γ : ℝ}
    (hγ : |γ| ≤ 1) (x₀ : X) (b₀ : ℝ) (u : ℕ → U)
    (hsafe : ∀ k, (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h logBarrier γ)
      (x₀, b₀) u k).1 ∈ safeSet h)
    (hupper : ∃ H, ∀ k, h (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h logBarrier γ)
      (x₀, b₀) u k).1 ≤ H) :
    (∃ M, ∀ k, |(Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h logBarrier γ)
      (x₀, b₀) u k).2| ≤ M) ↔
      ∃ δ > 0, ∀ k, δ ≤ h (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h logBarrier γ)
        (x₀, b₀) u k).1 := by
  rw [safetyEmbedded_rollout_bdd_iff f h logBarrier hγ x₀ b₀ u]
  let r := Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h logBarrier γ) (x₀, b₀) u
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨Real.exp (-M), Real.exp_pos (-M), fun k ↦ ?_⟩
    have h1 := hM k
    rw [logBarrier_apply, abs_neg] at h1
    have hexp := Real.exp_le_exp.mpr (abs_le.mp h1).1
    rwa [Real.exp_log (hsafe k)] at hexp
  · rintro ⟨δ, hδ, hmargin⟩
    rcases hupper with ⟨H, hH⟩
    refine ⟨max |Real.log δ| |Real.log (max H δ)|, fun k ↦ ?_⟩
    have hlo : Real.log δ ≤ Real.log (h (r k).1) := Real.log_le_log hδ (hmargin k)
    have hhi : Real.log (h (r k).1) ≤ Real.log (max H δ) :=
      Real.log_le_log (hsafe k) ((hH k).trans (le_max_left H δ))
    rw [logBarrier_apply, abs_neg, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo),
      hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- For the logarithmic barrier `logBarrier` with $|\gamma| \le 1$, along any rollout lying in
`safeSet h` (without assuming an upper bound on $h(x_k)$), upper-boundedness of the barrier state
$b_k$ is equivalent to a uniform positive safety margin
$\exists \delta > 0, \forall k, \delta \le h(x_k)$. -/
theorem safetyEmbedded_rollout_logBarrier_bddAbove_iff_margin (f : X → U → X) (h : X → ℝ) {γ : ℝ}
    (hγ : |γ| ≤ 1) (x₀ : X) (b₀ : ℝ) (u : ℕ → U)
    (hsafe : ∀ k, (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h logBarrier γ)
      (x₀, b₀) u k).1 ∈ safeSet h) :
    (∃ M, ∀ k, (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h logBarrier γ)
      (x₀, b₀) u k).2 ≤ M) ↔
      ∃ δ > 0, ∀ k, δ ≤ h (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h logBarrier γ)
        (x₀, b₀) u k).1 := by
  have hpow : ∀ k : ℕ, |γ ^ k * (b₀ - logBarrier (h x₀))| ≤ |b₀ - logBarrier (h x₀)| := fun k ↦ by
    rw [abs_mul, abs_pow]
    simpa using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg γ) hγ k) (abs_nonneg _)
  constructor
  · rintro ⟨M, hM⟩
    let C := M + |b₀ - logBarrier (h x₀)|
    refine ⟨Real.exp (-C), Real.exp_pos (-C), fun k ↦ ?_⟩
    have herr := safetyEmbedded_rollout_error_eq f h logBarrier γ x₀ b₀ u k
    rw [logBarrier_apply] at herr
    have hexp := Real.exp_le_exp.mpr (show -C ≤ Real.log _ by
      dsimp only [C]
      linarith [hM k, neg_abs_le (γ ^ k * (b₀ - logBarrier (h x₀))), hpow k])
    rwa [Real.exp_log (hsafe k)] at hexp
  · rintro ⟨δ, hδ, hmargin⟩
    refine ⟨-Real.log δ + |b₀ - logBarrier (h x₀)|, fun k ↦ ?_⟩
    have herr := safetyEmbedded_rollout_error_eq f h logBarrier γ x₀ b₀ u k
    rw [logBarrier_apply] at herr
    linarith [Real.log_le_log hδ (hmargin k),
      le_abs_self (γ ^ k * (b₀ - logBarrier (h x₀))), hpow k]

/-- **Smooth Euclidean counterexample to sufficiency of forward invariance for DBaS boundedness**:
on `EuclideanSpace ℝ (Fin 1)` with smooth linear safety function $h(x) = x_0$, smooth contracting
dynamics $f(x, u) = \tfrac{1}{2} x$, zero control $u_k = 0$, $\gamma = 0$, and initial state
$x_0 = 1 \in \mathbb{X}$, the trajectory stays strictly inside `safeSet h` for all
$k \in \mathbb{N}$ ($h(x_k) = 2^{-k} > 0$), yet the embedded barrier state diverges to $+\infty$
for both `invBarrier` ($b_k = 2^k$) and `logBarrier` ($b_k = k \log 2$). -/
theorem counterexample_dbas_bounded_of_forward_invariant :
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun x _ ↦ (1 / 2 : ℝ) • x
    let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let γ : ℝ := 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let b₀ : ℝ := invBarrier (h x₀)
    ContDiff ℝ (⊤ : ℕ∞) h ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ f p.1 p.2) ∧
      |γ| ≤ 1 ∧
      x₀ ∈ safeSet h ∧
      b₀ = invBarrier (h x₀) ∧
      (∀ k, (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h invBarrier γ)
        (x₀, b₀) u k).1 ∈ safeSet h) ∧
      (¬ ∃ M, ∀ k, |(Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h invBarrier γ)
        (x₀, b₀) u k).2| ≤ M) ∧
      (∀ k, (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h logBarrier γ)
        (x₀, logBarrier (h x₀)) u k).1 ∈ safeSet h) ∧
      (¬ ∃ M, ∀ k, (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h logBarrier γ)
        (x₀, logBarrier (h x₀)) u k).2 ≤ M) := by
  intro h f u γ x₀ b₀
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ f p.1 p.2) :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).contDiff
  have hγ : |γ| ≤ 1 := by norm_num [γ]
  have htraj : ∀ k, h (Dynamics.stateRollout (fun _ ↦ f) x₀ u k) = (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [h, x₀]
    | succ k ih =>
      rw [Dynamics.stateRollout_succ]
      dsimp only [h, f] at ih ⊢
      rw [PiLp.smul_apply, smul_eq_mul, ih, pow_succ']
  have hx₀ : x₀ ∈ safeSet h := by
    rw [mem_safeSet_iff]
    simpa using (show (0 : ℝ) < (1 / 2 : ℝ) ^ 0 by norm_num).trans_eq (htraj 0).symm
  have hsafe_inv : ∀ k, (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h invBarrier γ)
      (x₀, b₀) u k).1 ∈ safeSet h := fun k ↦ by
    rw [mem_safeSet_iff, safetyEmbedded_rollout_fst, htraj k]; exact pow_pos (by norm_num) k
  have hsafe_log : ∀ k, (Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h logBarrier γ)
      (x₀, logBarrier (h x₀)) u k).1 ∈ safeSet h := fun k ↦ by
    rw [mem_safeSet_iff, safetyEmbedded_rollout_fst, htraj k]; exact pow_pos (by norm_num) k
  have hn2 : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ m ihm =>
      push_cast; rw [pow_succ]; linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ m from one_le_pow₀ (by norm_num)]
  have hnomargin : ¬ ∃ δ > 0, ∀ k : ℕ, δ ≤ (1 / 2 : ℝ) ^ k := by
    rintro ⟨δ, hδ, hle⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hlt : (1 / 2 : ℝ) ^ n < δ := by
      rw [one_div_pow, div_lt_iff₀ (pow_pos (by norm_num) n)]
      have := (div_lt_iff₀ hδ).mp (hn.trans (hn2 n))
      linarith
    linarith [hle n]
  refine ⟨hh_smooth, hf_smooth, hγ, hx₀, rfl, hsafe_inv, ?_, hsafe_log, ?_⟩
  · intro hM
    rcases (safetyEmbedded_rollout_invBarrier_bdd_iff_margin f h hγ x₀ b₀ u hsafe_inv).mp hM with
      ⟨δ, hδ, hm⟩
    exact hnomargin ⟨δ, hδ, fun k ↦ by simpa [safetyEmbedded_rollout_fst, htraj k] using hm k⟩
  · intro hM
    rcases (safetyEmbedded_rollout_logBarrier_bddAbove_iff_margin f h hγ x₀
      (logBarrier (h x₀)) u hsafe_log).mp hM with ⟨δ, hδ, hm⟩
    exact hnomargin ⟨δ, hδ, fun k ↦ by simpa [safetyEmbedded_rollout_fst, htraj k] using hm k⟩

/-- For the DBaS counterexample system $h(x) = x_0$, $f(x, u) = \tfrac{1}{2} x$, the safe set
`safeSet h` itself is forward invariant (`Dynamics.IsPositiveInvariantSet`) and every trajectory
starting in `safeSet h` remains in `safeSet h` for all $t \in \mathbb{N}$. -/
theorem isPositiveInvariantSet_counterexample_dbas :
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun x _ ↦ (1 / 2 : ℝ) • x
    Dynamics.IsPositiveInvariantSet (fun x ↦ f x 0) (safeSet h) (safeSet h) ∧
      ∀ x₀ ∈ safeSet h, ∀ t,
        Dynamics.stateRollout (fun _ x _ ↦ f x 0) x₀ (fun _ ↦ ()) t ∈ safeSet h := by
  intro h f
  have hinv : Dynamics.IsPositiveInvariantSet (fun x ↦ f x 0) (safeSet h) (safeSet h) := by
    refine Dynamics.isPositiveInvariantSet_iff.mpr ⟨Set.Subset.rfl, fun x hx ↦ ?_⟩
    rw [mem_safeSet_iff] at hx ⊢
    dsimp only [h, f] at hx ⊢
    rw [PiLp.smul_apply, smul_eq_mul]
    positivity
  refine ⟨hinv, fun x₀ hx₀ t ↦ ?_⟩
  induction t with
  | zero => exact hx₀
  | succ t ih => exact hinv.2 _ ih

end DiscreteBarrierStates

/-- Concrete 2D Euclidean non-vacuity producer for `IsNominalMpcSolution`: tracking the non-zero
equilibrium `xTarget = (1, 0)` under `x_{k+1} = x_k + u_k`, quadratic cost
`ℓBar x u = ‖x - xTarget‖^2 + ‖u‖^2`, `φBar x = ‖x - xTarget‖^2`, tightened closed-ball state
constraints `Metric.closedBall xTarget 1`, and horizon `N = 2` from `xBar₀ = xTarget` with
`uBar = 0` yields `xBar₀ ≠ 0`, `IsNominalMpcSolution`, and zero optimal cost. -/
theorem exists_nominalMpcSolution_quadratic :
    let xTarget : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xBar₀ : EuclideanSpace ℝ (Fin 2) := xTarget
    let uBar : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ x + u
    let ℓBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x u ↦ ‖x - xTarget‖ ^ 2 + ‖u‖ ^ 2
    let φBar : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - xTarget‖ ^ 2
    let 𝕏Bar : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall xTarget 1
    let 𝕌 : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    xBar₀ ≠ 0 ∧ IsNominalMpcSolution ℓBar φBar f 𝕏Bar 𝕌 2 xBar₀ uBar ∧
      mpcTrajectoryCost ℓBar φBar f 2 xBar₀ uBar = 0 := by
  intro xTarget xBar₀ uBar f ℓBar φBar 𝕏Bar 𝕌
  have hxBar₀ : xBar₀ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [xBar₀, xTarget] at hcoord
  have hroll : ∀ k, Dynamics.stateRollout (fun _ ↦ f) xBar₀ uBar k = xTarget := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Dynamics.stateRollout_succ, ih]; simp [f, uBar]
  have hcost : mpcTrajectoryCost ℓBar φBar f 2 xBar₀ uBar = 0 := by
    rw [mpcTrajectoryCost_def, hroll 2, Finset.sum_eq_zero fun k _ ↦ by
      rw [hroll k]; simp [ℓBar, uBar]]
    simp [φBar]
  have hadm : uBar ∈ admissibleControls f 𝕏Bar 𝕌 2 xBar₀ :=
    mem_admissibleControls_iff.mpr
      ⟨fun _ _ ↦ Set.mem_univ _, fun k _ ↦ by
        rw [hroll k]; exact Metric.mem_closedBall_self zero_le_one⟩
  have hmin : ∀ u ∈ admissibleControls f 𝕏Bar 𝕌 2 xBar₀,
      mpcTrajectoryCost ℓBar φBar f 2 xBar₀ uBar ≤ mpcTrajectoryCost ℓBar φBar f 2 xBar₀ u := by
    intro u _
    rw [hcost, mpcTrajectoryCost_def]
    exact add_nonneg (Finset.sum_nonneg fun k _ ↦ by dsimp only [ℓBar]; positivity)
      (by dsimp only [φBar]; positivity)
  exact ⟨hxBar₀, isNominalMpcSolution_iff.mpr ⟨hadm, hmin⟩, hcost⟩

private lemma euclideanFin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Concrete 2D Euclidean non-vacuity producer for `IsAncillaryMpcSolution`: tracking the
stationary nominal trajectory `xBar k = (1, 0)`, `uBar k = 0` under `x_{k+1} = x_k + u_k`,
quadratic tracking cost `ℓ x u xb ub = ‖x - xb‖^2 + ‖u - ub‖^2`, `φ x xb = ‖x - xb‖^2`,
`𝕏 = Set.univ`, `𝕌 = Metric.closedBall 0 1`, and horizon `N = 2` from the non-zero initial
tracking offset `x₀ = (1 / 2, 0) ≠ xBar 0` yields `IsAncillaryMpcSolution` for the interior
control sequence `uStar 0 = (3 / 10, 0)`, `uStar 1 = (1 / 10, 0)` with optimal cost `2 / 5`. -/
theorem exists_ancillaryMpcSolution_quadratic :
    let xBar : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let uBar : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let uStar : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then WithLp.toLp 2 ![3 / 10, 0]
      else if k = 1 then WithLp.toLp 2 ![1 / 10, 0]
      else 0
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ x + u
    let ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x u xb ub ↦ ‖x - xb‖ ^ 2 + ‖u - ub‖ ^ 2
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x xb ↦ ‖x - xb‖ ^ 2
    let 𝕏 : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let 𝕌 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    x₀ ≠ xBar 0 ∧ IsAncillaryMpcSolution ℓ φ f 𝕏 𝕌 2 xBar uBar x₀ uStar ∧
      ancillaryMpcCost ℓ φ f 2 xBar uBar x₀ uStar = 2 / 5 := by
  intro xBar uBar x₀ uStar f ℓ φ 𝕏 𝕌
  have hx₀ : x₀ ≠ xBar 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [x₀, xBar] at hcoord
  have hcost_eq : ∀ u : ℕ → EuclideanSpace ℝ (Fin 2),
      ancillaryMpcCost ℓ φ f 2 xBar uBar x₀ u =
        2 / 5 + 2 * (u 0 0 - 3 / 10) ^ 2 +
          (u 0 0 - 3 / 10 + (u 1 0 - 1 / 10)) ^ 2 +
          (u 1 0 - 1 / 10) ^ 2 +
          2 * (u 0 1) ^ 2 + (u 0 1 + u 1 1) ^ 2 + (u 1 1) ^ 2 := by
    intro u
    rw [ancillaryMpcCost_def, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [ℓ, φ, f, xBar, uBar, x₀]
    simp only [Dynamics.stateRollout_zero, Dynamics.stateRollout_succ, sub_zero,
      euclideanFin2_norm_sq, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hcost : ancillaryMpcCost ℓ φ f 2 xBar uBar x₀ uStar = 2 / 5 := by
    rw [hcost_eq uStar]
    dsimp only [uStar]
    norm_num
  have hadm : uStar ∈ admissibleControls f 𝕏 𝕌 2 x₀ := by
    refine mem_admissibleControls_iff.mpr ⟨fun k hk ↦ ?_, fun _ _ ↦ Set.mem_univ _⟩
    have hball : ∀ v : EuclideanSpace ℝ (Fin 2),
        (v 0) ^ 2 + (v 1) ^ 2 ≤ 1 → v ∈ 𝕌 := fun v hv ↦ by
      rw [show 𝕌 = Metric.closedBall 0 1 from rfl, Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖v‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
        rw [euclideanFin2_norm_sq]; linarith
      exact (sq_le_sq₀ (norm_nonneg v) zero_le_one).mp hsq
    interval_cases k
    · apply hball
      dsimp only [uStar]
      norm_num
    · apply hball
      dsimp only [uStar]
      norm_num
  have hmin : ∀ u ∈ admissibleControls f 𝕏 𝕌 2 x₀,
      ancillaryMpcCost ℓ φ f 2 xBar uBar x₀ uStar ≤ ancillaryMpcCost ℓ φ f 2 xBar uBar x₀ u := by
    intro u _
    rw [hcost, hcost_eq u]
    have h1 := sq_nonneg (u 0 0 - 3 / 10)
    have h2 := sq_nonneg (u 0 0 - 3 / 10 + (u 1 0 - 1 / 10))
    have h3 := sq_nonneg (u 1 0 - 1 / 10)
    have h4 := sq_nonneg (u 0 1)
    have h5 := sq_nonneg (u 0 1 + u 1 1)
    have h6 := sq_nonneg (u 1 1)
    linarith
  exact ⟨hx₀, isAncillaryMpcSolution_iff.mpr ⟨hadm, hmin⟩, hcost⟩

end Papers.arxiv_2308_08426
