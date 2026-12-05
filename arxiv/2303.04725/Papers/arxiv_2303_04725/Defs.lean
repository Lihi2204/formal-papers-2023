module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Bethge, Maik Pfefferkorn, Alexander
   Rose, Jan Peters, Rolf Findeisen, "Model Predictive Control with Gaussian-Process-Supported
   Dynamical Constraints for Autonomous Vehicles", arXiv:2303.04725 (v1),
   https://arxiv.org/abs/2303.04725v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shared Definitions for Learning-Supported Multi-Mode MPC

Shared carrier structures and basic rollout definitions for the formalization of Johanna Bethge,
Maik Pfefferkorn, Alexander Rose, Jan Peters, and Rolf Findeisen, *Model Predictive Control with
Gaussian-Process-Supported Dynamical Constraints for Autonomous Vehicles*, `arXiv:2303.04725v1`,
under standard Lean axioms:

- `EgoVehicleSystem`: discrete-time nonlinear autonomous ego vehicle dynamics $x(k+1) = f(x(k),
  u(k))$ with linear output mapping $y(k) = C x(k)$ and constraint sets $\mathcal{X}, \mathcal{Y},
  \mathcal{U}, \mathcal{X}_f$ (Section 2.1, Equations (1a)–(1b)).
- `GeometricReferencePath` and `PathTimingLaw`: speed-assigned geometric path $\mathcal{P}(s) =
  (x_{\mathrm{ref}}(s), y_{\mathrm{ref}}(s))$ and virtual path timing law $s(k+1) = \alpha(s(k),
  u_s(k))$ with virtual control bounds $[\underline{u}_s, \bar{u}_s]$ (Section 2.1).
- `TargetIntention`: three-mode target vehicle intention type $\mathcal{I} = \{\text{turning right},
  \text{turning left}, \text{straight on}\}$ (Section 2.2, Equation (2)).
- `HumanDriverVelocityGP`: two independent planar Gaussian process posterior surrogates for the
  directed velocity profiles $v_x = \chi_x(p_x, p_y)$ and $v_y = \chi_y(p_x, p_y)$ on
  `EuclideanSpace ℝ (Fin 2)` (Section 3.4).

## Main declarations

- `Papers.arxiv_2303_04725.EgoVehicleSystem`, `EgoVehicleSystem.egoOutput`,
  `EgoVehicleSystem.egoStateRollout`, `EgoVehicleSystem.egoOutputRollout`
- `Papers.arxiv_2303_04725.GeometricReferencePath`, `PathTimingLaw`, `PathTimingLaw.pathRollout`
- `Papers.arxiv_2303_04725.TargetIntention`, `card_targetIntention`
- `Papers.arxiv_2303_04725.HumanDriverVelocityGP`

## Source correspondence

- `MMConstrained.tex` Section 2.1–2.2 (Equations (1a)–(1b), (2)):
  `EgoVehicleSystem`, `GeometricReferencePath`, `PathTimingLaw`, `TargetIntention`.
- `GPModelling.tex` Section 3.4:
  `HumanDriverVelocityGP`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2303_04725

open Matrix PaperLib

/-! ## Autonomous Ego Vehicle System -/

/-- Nonlinear time-invariant discrete-time ego vehicle dynamical system on Euclidean spaces
$\mathbb{R}^{n_x}$, $\mathbb{R}^{n_u}$, and $\mathbb{R}^{n_y}$ with transition map $x(k+1) =
f(x(k), u(k))$, output matrix $C \in \mathbb{R}^{n_y \times n_x}$ ($y(k) = C x(k)$), constraint
sets $\mathcal{X}, \mathcal{Y}, \mathcal{U}$, and terminal region $\mathcal{X}_f$. -/
structure EgoVehicleSystem (n_x n_u n_y : ℕ) where
  /-- State transition map $f : \mathbb{R}^{n_x} \times \mathbb{R}^{n_u} \to \mathbb{R}^{n_x}$. -/
  step : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)
  /-- Linear output matrix $C \in \mathbb{R}^{n_y \times n_x}$. -/
  outputMat : Matrix (Fin n_y) (Fin n_x) ℝ
  /-- Admissible state constraint set $\mathcal{X} \subseteq \mathbb{R}^{n_x}$. -/
  stateSet : Set (EuclideanSpace ℝ (Fin n_x))
  /-- Admissible output constraint set $\mathcal{Y} \subseteq \mathbb{R}^{n_y}$. -/
  outputSet : Set (EuclideanSpace ℝ (Fin n_y))
  /-- Admissible control input constraint set $\mathcal{U} \subseteq \mathbb{R}^{n_u}$. -/
  inputSet : Set (EuclideanSpace ℝ (Fin n_u))
  /-- Terminal state constraint region $\mathcal{X}_f \subseteq \mathbb{R}^{n_x}$. -/
  terminalSet : Set (EuclideanSpace ℝ (Fin n_x))

namespace EgoVehicleSystem

variable {n_x n_u n_y : ℕ} (sys : EgoVehicleSystem n_x n_u n_y)

/-- Linear output readout $y = C x$ in Euclidean $L^2$ space. -/
def egoOutput (x : EuclideanSpace ℝ (Fin n_x)) : EuclideanSpace ℝ (Fin n_y) :=
  WithLp.toLp 2 (sys.outputMat *ᵥ x.ofLp)

/-- Definitional characterization of `EgoVehicleSystem.egoOutput`. -/
theorem egoOutput_def (x : EuclideanSpace ℝ (Fin n_x)) :
    sys.egoOutput x = WithLp.toLp 2 (sys.outputMat *ᵥ x.ofLp) := rfl

/-- Underlying coordinate vector of `EgoVehicleSystem.egoOutput`. -/
@[simp, grind =] lemma egoOutput_ofLp (x : EuclideanSpace ℝ (Fin n_x)) :
    (sys.egoOutput x).ofLp = sys.outputMat *ᵥ x.ofLp := rfl

/-- `EgoVehicleSystem.egoOutput` maps the zero state to the zero output. -/
@[simp, grind =] lemma egoOutput_zero : sys.egoOutput 0 = 0 := by
  ext i; simp [egoOutput]

/-- `EgoVehicleSystem.egoOutput` is additive in the state vector. -/
lemma egoOutput_add (x₁ x₂ : EuclideanSpace ℝ (Fin n_x)) :
    sys.egoOutput (x₁ + x₂) = sys.egoOutput x₁ + sys.egoOutput x₂ := by
  ext i; simp [egoOutput, mulVec_add]

/-- `EgoVehicleSystem.egoOutput` is homogeneous under real scalar multiplication. -/
lemma egoOutput_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n_x)) :
    sys.egoOutput (c • x) = c • sys.egoOutput x := by
  ext i; simp [egoOutput, mulVec_smul]

/-- Discrete-time state trajectory rollout $k \mapsto \hat{x}(k)$ of the ego vehicle from $x_0$. -/
def egoStateRollout (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) : ℕ → EuclideanSpace ℝ (Fin n_x) :=
  Dynamics.stateRollout (fun _ ↦ sys.step) x₀ u

/-- Definitional bridge from `EgoVehicleSystem.egoStateRollout` to `Dynamics.stateRollout`. -/
theorem egoStateRollout_def (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    sys.egoStateRollout x₀ u = Dynamics.stateRollout (fun _ ↦ sys.step) x₀ u := rfl

/-- Initial state evaluation of `EgoVehicleSystem.egoStateRollout` at $k = 0$. -/
@[simp, grind =] lemma egoStateRollout_zero (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) : sys.egoStateRollout x₀ u 0 = x₀ := rfl

/-- One-step state recurrence $\hat{x}(k+1) = f(\hat{x}(k), u(k))$ for `egoStateRollout`. -/
@[simp, grind =] lemma egoStateRollout_succ (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (k : ℕ) :
    sys.egoStateRollout x₀ u (k + 1) = sys.step (sys.egoStateRollout x₀ u k) (u k) := rfl

/-- Strict causality of `EgoVehicleSystem.egoStateRollout`: depends only on controls at $t < k$. -/
theorem egoStateRollout_congr_control {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n_u)} {k : ℕ} (hu : ∀ t < k, u₁ t = u₂ t) :
    sys.egoStateRollout x₀ u₁ k = sys.egoStateRollout x₀ u₂ k :=
  Dynamics.stateRollout_congr_control hu

/-- Time-shift semigroup property of `EgoVehicleSystem.egoStateRollout` across $m + n$ steps. -/
theorem egoStateRollout_add (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (m n : ℕ) :
    sys.egoStateRollout x₀ u (m + n) =
      sys.egoStateRollout (sys.egoStateRollout x₀ u m) (fun k ↦ u (m + k)) n :=
  Dynamics.stateRollout_add (fun _ ↦ sys.step) x₀ u m n

/-- One-step time-shift identity for `EgoVehicleSystem.egoStateRollout`. -/
theorem egoStateRollout_add_one (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (k : ℕ) :
    sys.egoStateRollout x₀ u (k + 1) =
      sys.egoStateRollout (sys.step x₀ (u 0)) (fun j ↦ u (j + 1)) k := by
  simpa [Nat.add_comm] using sys.egoStateRollout_add x₀ u 1 k

/-- Discrete-time output rollout $k \mapsto \hat{y}(k) = C \hat{x}(k)$ along `egoStateRollout`. -/
def egoOutputRollout (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) : ℕ → EuclideanSpace ℝ (Fin n_y) :=
  Dynamics.rolledOutOutput (fun _ x _ ↦ sys.egoOutput x) (fun _ ↦ sys.step) x₀ u

/-- Definitional bridge from `EgoVehicleSystem.egoOutputRollout` to `Dynamics.rolledOutOutput`. -/
theorem egoOutputRollout_def (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    sys.egoOutputRollout x₀ u =
      Dynamics.rolledOutOutput (fun _ x _ ↦ sys.egoOutput x) (fun _ ↦ sys.step) x₀ u := rfl

/-- Pointwise evaluation of `EgoVehicleSystem.egoOutputRollout`: $\hat{y}(k) = C \hat{x}(k)$. -/
@[simp, grind =] lemma egoOutputRollout_apply (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (k : ℕ) :
    sys.egoOutputRollout x₀ u k = sys.egoOutput (sys.egoStateRollout x₀ u k) := rfl

/-- Initial output evaluation of `EgoVehicleSystem.egoOutputRollout` at $k = 0$. -/
@[simp, grind =] lemma egoOutputRollout_zero (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) : sys.egoOutputRollout x₀ u 0 = sys.egoOutput x₀ := rfl

/-- Strict causality of `EgoVehicleSystem.egoOutputRollout`: depends only on controls at $t < k$.
-/
theorem egoOutputRollout_congr_control {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n_u)} {k : ℕ} (hu : ∀ t < k, u₁ t = u₂ t) :
    sys.egoOutputRollout x₀ u₁ k = sys.egoOutputRollout x₀ u₂ k := by
  simp only [egoOutputRollout_apply, sys.egoStateRollout_congr_control hu]

/-- Time-shift property of `EgoVehicleSystem.egoOutputRollout` across $m + n$ steps. -/
theorem egoOutputRollout_add (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (m n : ℕ) :
    sys.egoOutputRollout x₀ u (m + n) =
      sys.egoOutputRollout (sys.egoStateRollout x₀ u m) (fun k ↦ u (m + k)) n :=
  Dynamics.rolledOutOutput_add (fun _ x _ ↦ sys.egoOutput x) (fun _ ↦ sys.step) x₀ u m n

/-- One-step time-shift identity for `EgoVehicleSystem.egoOutputRollout`. -/
theorem egoOutputRollout_add_one (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (k : ℕ) :
    sys.egoOutputRollout x₀ u (k + 1) =
      sys.egoOutputRollout (sys.step x₀ (u 0)) (fun j ↦ u (j + 1)) k := by
  simpa [Nat.add_comm] using sys.egoOutputRollout_add x₀ u 1 k

end EgoVehicleSystem

/-! ## Geometric Reference Path and Virtual Path Timing Law -/

/-- Geometric reference path $\mathcal{P} : s \mapsto (x_{\mathrm{ref}}(s), y_{\mathrm{ref}}(s))$
parameterized by the scalar path parameter $s \in \mathbb{R}$ independently of time. -/
abbrev GeometricReferencePath (n_x n_y : ℕ) : Type :=
  ℝ → EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_y)

namespace GeometricReferencePath

variable {n_x n_y : ℕ} (P : GeometricReferencePath n_x n_y)

/-- State reference component $x_{\mathrm{ref}}(s)$ of a geometric reference path $\mathcal{P}$. -/
def stateRef (s : ℝ) : EuclideanSpace ℝ (Fin n_x) := (P s).1

/-- Output reference component $y_{\mathrm{ref}}(s)$ of a geometric reference path $\mathcal{P}$.
-/
def outputRef (s : ℝ) : EuclideanSpace ℝ (Fin n_y) := (P s).2

/-- First projection evaluation of `GeometricReferencePath.stateRef`. -/
@[simp, grind =] lemma stateRef_apply (s : ℝ) : P.stateRef s = (P s).1 := rfl

/-- Second projection evaluation of `GeometricReferencePath.outputRef`. -/
@[simp, grind =] lemma outputRef_apply (s : ℝ) : P.outputRef s = (P s).2 := rfl

end GeometricReferencePath

/-- Virtual timing law $s(k+1) = \alpha(s(k), u_s(k))$ governing the evolution of the path
parameter $s \in [0, \infty)$ under virtual control $u_s \in [\underline{u}_s, \bar{u}_s]$. -/
structure PathTimingLaw where
  /-- One-step path timing transition map $\alpha : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
  alpha : ℝ → ℝ → ℝ
  /-- Lower bound $\underline{u}_s$ on the virtual path control input $u_s$. -/
  uMin : ℝ
  /-- Upper bound $\bar{u}_s$ on the virtual path control input $u_s$. -/
  uMax : ℝ

namespace PathTimingLaw

variable (law : PathTimingLaw)

/-- Admissible interval $[\underline{u}_s, \bar{u}_s]$ for the virtual path control input $u_s$. -/
def inputSet : Set ℝ := Set.Icc law.uMin law.uMax

/-- Membership characterization for `PathTimingLaw.inputSet`. -/
@[simp, grind =] lemma mem_inputSet_iff (u_s : ℝ) :
    u_s ∈ law.inputSet ↔ law.uMin ≤ u_s ∧ u_s ≤ law.uMax := Iff.rfl

/-- Discrete-time rollout $k \mapsto \hat{s}(k)$ of the path parameter from $s_0 \in \mathbb{R}$.
-/
def pathRollout (s₀ : ℝ) (u_s : ℕ → ℝ) : ℕ → ℝ :=
  Dynamics.stateRollout (fun _ ↦ law.alpha) s₀ u_s

/-- Definitional bridge from `PathTimingLaw.pathRollout` to `Dynamics.stateRollout`. -/
theorem pathRollout_def (s₀ : ℝ) (u_s : ℕ → ℝ) :
    law.pathRollout s₀ u_s = Dynamics.stateRollout (fun _ ↦ law.alpha) s₀ u_s := rfl

/-- Initial path parameter evaluation at step $k = 0$. -/
@[simp, grind =] lemma pathRollout_zero (s₀ : ℝ) (u_s : ℕ → ℝ) :
    law.pathRollout s₀ u_s 0 = s₀ := rfl

/-- One-step recurrence $\hat{s}(k+1) = \alpha(\hat{s}(k), u_s(k))$ for `pathRollout`. -/
@[simp, grind =] lemma pathRollout_succ (s₀ : ℝ) (u_s : ℕ → ℝ) (k : ℕ) :
    law.pathRollout s₀ u_s (k + 1) = law.alpha (law.pathRollout s₀ u_s k) (u_s k) := rfl

/-- Strict causality of `PathTimingLaw.pathRollout`: depends only on virtual inputs at $t < k$. -/
theorem pathRollout_congr_control {s₀ : ℝ} {u₁ u₂ : ℕ → ℝ} {k : ℕ} (hu : ∀ t < k, u₁ t = u₂ t) :
    law.pathRollout s₀ u₁ k = law.pathRollout s₀ u₂ k :=
  Dynamics.stateRollout_congr_control hu

/-- Time-shift semigroup property of `PathTimingLaw.pathRollout` across $m + n$ steps. -/
theorem pathRollout_add (s₀ : ℝ) (u_s : ℕ → ℝ) (m n : ℕ) :
    law.pathRollout s₀ u_s (m + n) =
      law.pathRollout (law.pathRollout s₀ u_s m) (fun k ↦ u_s (m + k)) n :=
  Dynamics.stateRollout_add (fun _ ↦ law.alpha) s₀ u_s m n

/-- One-step time-shift identity for `PathTimingLaw.pathRollout`. -/
theorem pathRollout_add_one (s₀ : ℝ) (u_s : ℕ → ℝ) (k : ℕ) :
    law.pathRollout s₀ u_s (k + 1) =
      law.pathRollout (law.alpha s₀ (u_s 0)) (fun j ↦ u_s (j + 1)) k := by
  simpa [Nat.add_comm] using law.pathRollout_add s₀ u_s 1 k

end PathTimingLaw

/-! ## Target Vehicle Intentions and Human-Driver Velocity GP Surrogate -/

/-- Discrete set of driving intentions $\mathcal{I} = \{\text{turning right}, \text{turning left},
\text{straight on}\}$ for a human-driven target vehicle at an intersection. -/
inductive TargetIntention : Type
  /-- Target vehicle turns right at the intersection. -/
  | turningRight
  /-- Target vehicle turns left at the intersection. -/
  | turningLeft
  /-- Target vehicle proceeds straight on across the intersection. -/
  | straightOn
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance enumerating all three elements of `TargetIntention`. -/
instance : Fintype TargetIntention where
  elems := {.turningRight, .turningLeft, .straightOn}
  complete := fun i ↦ by cases i <;> decide

/-- The set of target vehicle intentions `TargetIntention` has cardinality $3$. -/
@[simp, grind =] lemma card_targetIntention : Fintype.card TargetIntention = 3 := rfl

/-- Every `TargetIntention` belongs to `Finset.univ`. -/
lemma mem_univ_targetIntention (i : TargetIntention) :
    i ∈ (Finset.univ : Finset TargetIntention) := Finset.mem_univ i

/-- Two independent planar Gaussian process posterior surrogates for the directed human-driver
velocity components $v_x = \chi_x(p_x, p_y)$ and $v_y = \chi_y(p_x, p_y)$ on
`EuclideanSpace ℝ (Fin 2)`. Their posterior mean gradients $\nabla m_x^+$ and $\nabla m_y^+$ are
computed directly via Mathlib's `gradient` rather than supplied as detached parameters. -/
structure HumanDriverVelocityGP where
  /-- Posterior predictive mean $m_x^+(p)$ of longitudinal velocity $v_x$ at $p \in \mathbb{R}^2$.
  -/
  meanX : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Posterior predictive mean $m_y^+(p)$ of lateral velocity $v_y$ at $p \in \mathbb{R}^2$. -/
  meanY : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Posterior predictive variance $\kappa_x^+(p)$ of longitudinal velocity $v_x$ at
  $p \in \mathbb{R}^2$. -/
  varX : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Posterior predictive variance $\kappa_y^+(p)$ of lateral velocity $v_y$ at
  $p \in \mathbb{R}^2$. -/
  varY : EuclideanSpace ℝ (Fin 2) → ℝ

end Papers.arxiv_2303_04725
