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

public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2303_04725.Defs

/-!
# Learning-Supported Multi-Mode Model Predictive Control and Probabilistic Safety Guarantees

Formalization of Section 2 (`MMConstrained.tex`, ) of Johanna Bethge,
Maik Pfefferkorn, Alexander Rose, Jan Peters, and Rolf Findeisen, *Model Predictive Control with
Gaussian-Process-Supported Dynamical Constraints for Autonomous Vehicles*, `arXiv:2303.04725v1`,
under standard Lean axioms:

1. **Reference Trackability and Forward Virtual Path Timing (Section 2.1)**:
   simultaneous state-and-output trackability (`EgoVehicleSystem.IsTrackableReference`), forward
   path timing invariance (`PathTimingLaw.IsForwardTimingLaw`), and forward-integrator law.
2. **Target Vehicle Mode Dynamics and Online Classification (Section 2.2)**:
   mode-specific target rollouts (`targetModeRollout`) with Lipschitz sensitivity bounds
   (`norm_targetModeRollout_sub_le`), online threshold pruning (`updateLikelyIntentions`,
   `likelyIntentionsSeq`), and classifier upper/lower probability bounds
   (`SatisfiesClassificationBounds`).
3. **Multi-Mode MPC OCP and Theorem 3 Guarantees (Section 2.3)**:
   predicted Euclidean distance (`predictedDistance`), tightened reference safety distance
   (`referenceSafetyDistance`), finite-horizon cost (`multiModeMPCCost`), full OCP feasibility
   (`IsMultiModeMPCFeasible`), deterministic reverse-triangle-inequality safety guarantee, and
   probabilistic constraint satisfaction in both realized-confidence and conditional-on-intention
   forms (`thm_probability_guarantees_constraint_satisfaction`,
   `thm_probability_guarantees_all_constraints`, `thm_probability_guarantees_conditional`).
## Main declarations

- `Papers.arxiv_2303_04725.EgoVehicleSystem.IsTrackableReference`,
  `Papers.arxiv_2303_04725.PathTimingLaw.IsForwardTimingLaw`,
  `Papers.arxiv_2303_04725.targetModeRollout`,
  `Papers.arxiv_2303_04725.norm_targetModeRollout_sub_le`
- `Papers.arxiv_2303_04725.updateLikelyIntentions`,
  `Papers.arxiv_2303_04725.likelyIntentionsSeq`,
  `Papers.arxiv_2303_04725.SatisfiesClassificationBounds`
- `Papers.arxiv_2303_04725.predictedDistance`,
  `Papers.arxiv_2303_04725.referenceSafetyDistance`,
  `Papers.arxiv_2303_04725.multiModeMPCCost`, `Papers.arxiv_2303_04725.IsMultiModeMPCFeasible`,
  `Papers.arxiv_2303_04725.thm_probability_guarantees_constraint_satisfaction`,
  `Papers.arxiv_2303_04725.thm_probability_guarantees_all_constraints`,
  `Papers.arxiv_2303_04725.thm_probability_guarantees_conditional`

## Source correspondence

In `MMConstrained.tex`:
- Subsection 2.1 (`MMConstrained.tex:8-42`), Assumption 1, virtual timing law:
  `EgoVehicleSystem.IsTrackableReference`, `PathTimingLaw.IsForwardTimingLaw`.
- Subsection 2.2 (`MMConstrained.tex:43-99`), Equation (3), Assumption 2:
  `targetModeRollout`, `updateLikelyIntentions`, `likelyIntentionsSeq`,
  `SatisfiesClassificationBounds`.
- Subsection 2.3 (`MMConstrained.tex:100-185`), Equations (4a)–(4h), and Theorem 3:
  `predictedDistance` through `thm_probability_guarantees_conditional`
  (recursive feasibility analysis and counterexample are in `RecursiveFeasibility.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2303_04725

open Matrix MeasureTheory BigOperators PaperLib

/-! ## Reference Trackability and Forward Virtual Path Timing -/

namespace EgoVehicleSystem

variable {n_x n_u n_y : ℕ} (sys : EgoVehicleSystem n_x n_u n_y)

/-- Simultaneous state and output reference trackability within $\mathcal{X}$, $\mathcal{Y}$, and
$\mathcal{U}$ at all time steps $k \in \mathbb{N}$ (Assumption 1). -/
def IsTrackableReference (xRef : ℕ → EuclideanSpace ℝ (Fin n_x))
    (yRef : ℕ → EuclideanSpace ℝ (Fin n_y)) : Prop :=
  ∀ k, xRef k ∈ sys.stateSet ∧ yRef k ∈ sys.outputSet ∧
    yRef k = sys.egoOutput (xRef k) ∧ ∃ u ∈ sys.inputSet, xRef (k + 1) = sys.step (xRef k) u

/-- Definitional characterization of `EgoVehicleSystem.IsTrackableReference`. -/
theorem isTrackableReference_def (xRef : ℕ → EuclideanSpace ℝ (Fin n_x))
    (yRef : ℕ → EuclideanSpace ℝ (Fin n_y)) :
    sys.IsTrackableReference xRef yRef =
      (∀ k, xRef k ∈ sys.stateSet ∧ yRef k ∈ sys.outputSet ∧ yRef k = sys.egoOutput (xRef k) ∧
        ∃ u ∈ sys.inputSet, xRef (k + 1) = sys.step (xRef k) u) := rfl

/-- Unfolding equivalence for `EgoVehicleSystem.IsTrackableReference`. -/
@[simp, grind =] lemma isTrackableReference_iff (xRef : ℕ → EuclideanSpace ℝ (Fin n_x))
    (yRef : ℕ → EuclideanSpace ℝ (Fin n_y)) :
    sys.IsTrackableReference xRef yRef ↔
      ∀ k, xRef k ∈ sys.stateSet ∧ yRef k ∈ sys.outputSet ∧ yRef k = sys.egoOutput (xRef k) ∧
        ∃ u ∈ sys.inputSet, xRef (k + 1) = sys.step (xRef k) u := Iff.rfl

/-- A reference pair $(x_{\mathrm{ref}}, y_{\mathrm{ref}})$ satisfies `IsTrackableReference` iff it
is generated by an admissible rollout input sequence $u_{\mathrm{ref}}(k) \in \mathcal{U}$ whose
state and output trajectories stay in $\mathcal{X}$ and $\mathcal{Y}$. -/
theorem isTrackableReference_iff_exists_rollout (xRef : ℕ → EuclideanSpace ℝ (Fin n_x))
    (yRef : ℕ → EuclideanSpace ℝ (Fin n_y)) :
    sys.IsTrackableReference xRef yRef ↔
      ∃ uRef : ℕ → EuclideanSpace ℝ (Fin n_u), (∀ k, uRef k ∈ sys.inputSet) ∧
        xRef = sys.egoStateRollout (xRef 0) uRef ∧ yRef = sys.egoOutputRollout (xRef 0) uRef ∧
        (∀ k, xRef k ∈ sys.stateSet) ∧ (∀ k, yRef k ∈ sys.outputSet) := by
  constructor
  · intro h
    choose uRef huRef_mem huRef_step using fun k ↦ (h k).2.2.2
    have hxEq : xRef = sys.egoStateRollout (xRef 0) uRef :=
      (Dynamics.isStateTrajectory_iff_eq_stateRollout
        (fun _ ↦ sys.step) (xRef 0) uRef xRef).mp ⟨rfl, huRef_step⟩
    have hyEq : yRef = sys.egoOutputRollout (xRef 0) uRef := by
      funext k; rw [(h k).2.2.1, egoOutputRollout_apply, ← congr_fun hxEq k]
    exact ⟨uRef, huRef_mem, hxEq, hyEq, fun k ↦ (h k).1, fun k ↦ (h k).2.1⟩
  · rintro ⟨uRef, huRef_mem, hxEq, hyEq, hxMem, hyMem⟩ k
    refine ⟨hxMem k, hyMem k, ?_, uRef k, huRef_mem k, ?_⟩
    · rw [congr_fun hyEq k, congr_fun hxEq k, egoOutputRollout_apply]
    · conv_lhs => rw [congr_fun hxEq (k + 1)]
      conv_rhs => rw [congr_fun hxEq k]
      rfl

/-- Any state and output rollout generated by an admissible input sequence within $\mathcal{X}$ and
$\mathcal{Y}$ forms a trackable reference. -/
theorem isTrackableReference_of_admissible_rollout (x₀ : EuclideanSpace ℝ (Fin n_x))
    (uRef : ℕ → EuclideanSpace ℝ (Fin n_u)) (hu : ∀ k, uRef k ∈ sys.inputSet)
    (hx : ∀ k, sys.egoStateRollout x₀ uRef k ∈ sys.stateSet)
    (hy : ∀ k, sys.egoOutputRollout x₀ uRef k ∈ sys.outputSet) :
    sys.IsTrackableReference (sys.egoStateRollout x₀ uRef) (sys.egoOutputRollout x₀ uRef) :=
  (sys.isTrackableReference_iff_exists_rollout _ _).mpr ⟨uRef, hu, rfl, rfl, hx, hy⟩

end EgoVehicleSystem

namespace PathTimingLaw

variable (law : PathTimingLaw)

/-- Forward-motion condition on a virtual path timing law: $\underline{u}_s \le \bar{u}_s$ and
every admissible input $u_s \in [\underline{u}_s, \bar{u}_s]$ advances any $s \ge 0$ forward
($s \le \alpha(s, u_s)$). -/
def IsForwardTimingLaw : Prop :=
  law.uMin ≤ law.uMax ∧ ∀ s ≥ 0, ∀ u_s ∈ Set.Icc law.uMin law.uMax, s ≤ law.alpha s u_s

/-- Definitional characterization of `PathTimingLaw.IsForwardTimingLaw`. -/
theorem isForwardTimingLaw_def :
    law.IsForwardTimingLaw =
      (law.uMin ≤ law.uMax ∧ ∀ s ≥ 0, ∀ u_s ∈ Set.Icc law.uMin law.uMax, s ≤ law.alpha s u_s) :=
  rfl

/-- Unfolding equivalence for `PathTimingLaw.IsForwardTimingLaw`. -/
@[simp, grind =] lemma isForwardTimingLaw_iff :
    law.IsForwardTimingLaw ↔
      law.uMin ≤ law.uMax ∧ ∀ s ≥ 0, ∀ u_s ∈ Set.Icc law.uMin law.uMax, s ≤ law.alpha s u_s :=
  Iff.rfl

/-- Under `IsForwardTimingLaw`, any path rollout from $s_0 \ge 0$ with admissible virtual inputs
remains nonnegative and monotonically advancing at every step $k \in \mathbb{N}$. -/
theorem IsForwardTimingLaw.pathRollout_nonneg_and_succ_le {law : PathTimingLaw}
    (hlaw : law.IsForwardTimingLaw) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    {u_s : ℕ → ℝ} (hu : ∀ k, u_s k ∈ Set.Icc law.uMin law.uMax) (k : ℕ) :
    0 ≤ law.pathRollout s₀ u_s k ∧ law.pathRollout s₀ u_s k ≤ law.pathRollout s₀ u_s (k + 1) := by
  induction k with
  | zero => exact ⟨hs₀, hlaw.2 s₀ hs₀ (u_s 0) (hu 0)⟩
  | succ k ih =>
    have hnext : 0 ≤ law.pathRollout s₀ u_s (k + 1) := ih.1.trans ih.2
    exact ⟨hnext, hlaw.2 _ hnext (u_s (k + 1)) (hu (k + 1))⟩

/-- Under `IsForwardTimingLaw`, the path parameter rollout remains nonnegative at all steps. -/
theorem IsForwardTimingLaw.pathRollout_nonneg {law : PathTimingLaw}
    (hlaw : law.IsForwardTimingLaw) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    {u_s : ℕ → ℝ} (hu : ∀ k, u_s k ∈ Set.Icc law.uMin law.uMax) (k : ℕ) :
    0 ≤ law.pathRollout s₀ u_s k := (hlaw.pathRollout_nonneg_and_succ_le hs₀ hu k).1

/-- Under `IsForwardTimingLaw`, the path parameter rollout remains in $[0, \infty)$ at all steps.
-/
theorem IsForwardTimingLaw.pathRollout_mem_Ici {law : PathTimingLaw}
    (hlaw : law.IsForwardTimingLaw) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    {u_s : ℕ → ℝ} (hu : ∀ k, u_s k ∈ Set.Icc law.uMin law.uMax) (k : ℕ) :
    law.pathRollout s₀ u_s k ∈ Set.Ici (0 : ℝ) := hlaw.pathRollout_nonneg hs₀ hu k

/-- Under `IsForwardTimingLaw`, the path parameter trajectory $k \mapsto \hat{s}(k)$ is
monotonically non-decreasing. -/
theorem IsForwardTimingLaw.pathRollout_monotone {law : PathTimingLaw}
    (hlaw : law.IsForwardTimingLaw) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    {u_s : ℕ → ℝ} (hu : ∀ k, u_s k ∈ Set.Icc law.uMin law.uMax) :
    Monotone (law.pathRollout s₀ u_s) :=
  monotone_nat_of_le_succ fun k ↦ (hlaw.pathRollout_nonneg_and_succ_le hs₀ hu k).2

/-- Standard forward-integrator path timing law $\alpha(s, u_s) = s + u_s$ on $[0, \bar{u}_s]$. -/
def integrator (uMax : ℝ) : PathTimingLaw := ⟨fun s u_s ↦ s + u_s, 0, uMax⟩

/-- Step map of `PathTimingLaw.integrator`. -/
@[simp, grind =] lemma integrator_alpha (uMax s u_s : ℝ) :
    (integrator uMax).alpha s u_s = s + u_s := rfl

/-- Lower virtual control bound of `PathTimingLaw.integrator`. -/
@[simp, grind =] lemma integrator_uMin (uMax : ℝ) : (integrator uMax).uMin = 0 := rfl

/-- Upper virtual control bound of `PathTimingLaw.integrator`. -/
@[simp, grind =] lemma integrator_uMax (uMax : ℝ) : (integrator uMax).uMax = uMax := rfl

/-- `PathTimingLaw.integrator uMax` satisfies `IsForwardTimingLaw` whenever $\bar{u}_s \ge 0$. -/
theorem isForwardTimingLaw_integrator {uMax : ℝ} (huMax : 0 ≤ uMax) :
    (integrator uMax).IsForwardTimingLaw :=
  ⟨huMax, fun _ _ _ hu_s ↦ by simpa [integrator] using hu_s.1⟩

end PathTimingLaw

/-! ## Target Vehicle Mode Dynamics and Online Classification -/

/-- Mode-specific discrete-time target vehicle output prediction rollout $\hat{\xi}_i(j+1) =
g_i(\hat{\xi}_i(j))$ from $\hat{\xi}_i(0) = \xi_0 \in \mathbb{R}^{n_y}$ (Equation (3)). -/
def targetModeRollout {I : Type*} {n_y : ℕ}
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y))
    (i : I) (ξ₀ : EuclideanSpace ℝ (Fin n_y)) : ℕ → EuclideanSpace ℝ (Fin n_y) :=
  Dynamics.stateRollout (fun _ x _ ↦ g i x) ξ₀ (fun _ ↦ ())

/-- Definitional bridge from `targetModeRollout` to `Dynamics.stateRollout`. -/
theorem targetModeRollout_def {I : Type*} {n_y : ℕ}
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y))
    (i : I) (ξ₀ : EuclideanSpace ℝ (Fin n_y)) :
    targetModeRollout g i ξ₀ = Dynamics.stateRollout (fun _ x _ ↦ g i x) ξ₀ (fun _ ↦ ()) := rfl

/-- Initial prediction of `targetModeRollout` at step $j = 0$: $\hat{\xi}_i(0) = \xi_0$. -/
@[simp, grind =] lemma targetModeRollout_zero {I : Type*} {n_y : ℕ}
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y))
    (i : I) (ξ₀ : EuclideanSpace ℝ (Fin n_y)) : targetModeRollout g i ξ₀ 0 = ξ₀ := rfl

/-- One-step recurrence for `targetModeRollout`: $\hat{\xi}_i(j+1) = g_i(\hat{\xi}_i(j))$. -/
@[simp, grind =] lemma targetModeRollout_succ {I : Type*} {n_y : ℕ}
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y))
    (i : I) (ξ₀ : EuclideanSpace ℝ (Fin n_y)) (j : ℕ) :
    targetModeRollout g i ξ₀ (j + 1) = g i (targetModeRollout g i ξ₀ j) := rfl

/-- Semigroup time-shift identity for `targetModeRollout` across $m + n$ prediction steps. -/
theorem targetModeRollout_add {I : Type*} {n_y : ℕ}
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y))
    (i : I) (ξ₀ : EuclideanSpace ℝ (Fin n_y)) (m n : ℕ) :
    targetModeRollout g i ξ₀ (m + n) = targetModeRollout g i (targetModeRollout g i ξ₀ m) n :=
  Dynamics.stateRollout_add (fun _ x _ ↦ g i x) ξ₀ (fun _ ↦ ()) m n

/-- One-step time-shift identity for `targetModeRollout`. -/
theorem targetModeRollout_add_one {I : Type*} {n_y : ℕ}
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y))
    (i : I) (ξ₀ : EuclideanSpace ℝ (Fin n_y)) (j : ℕ) :
    targetModeRollout g i ξ₀ (j + 1) = targetModeRollout g i (g i ξ₀) j := by
  simpa [Nat.add_comm] using targetModeRollout_add g i ξ₀ 1 j

/-- Lipschitz sensitivity bound for `targetModeRollout`: if $g_i$ is $L$-Lipschitz ($L \ge 0$),
then $\|\hat{\xi}_i^{(1)}(j) - \hat{\xi}_i^{(2)}(j)\|_2 \le L^j \|\xi_1 - \xi_2\|_2$. -/
theorem norm_targetModeRollout_sub_le {I : Type*} {n_y : ℕ}
    {g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y)} {i : I} {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ x y, ‖g i x - g i y‖ ≤ L * ‖x - y‖)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_y)) (j : ℕ) :
    ‖targetModeRollout g i ξ₁ j - targetModeRollout g i ξ₂ j‖ ≤ L ^ j * ‖ξ₁ - ξ₂‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [targetModeRollout_succ, targetModeRollout_succ, pow_succ', mul_assoc]
    exact (hLip _ _).trans (mul_le_mul_of_nonneg_left ih hL)

/-- Single-step online classification pruning: removes all intentions $i \in \tilde{\mathcal{I}}_k$
whose estimated probability $\mathrm{P}(i \mid \{\xi\}(k))$ is strictly below
$\epsilon_{\mathrm{P}}$. -/
noncomputable def updateLikelyIntentions {I : Type*} (ε_P : ℝ) (active : Finset I)
    (prob : I → ℝ) : Finset I := active.filter (fun i ↦ ε_P ≤ prob i)

/-- Definitional characterization of `updateLikelyIntentions`. -/
theorem updateLikelyIntentions_def {I : Type*} (ε_P : ℝ) (active : Finset I) (prob : I → ℝ) :
    updateLikelyIntentions ε_P active prob = active.filter (fun i ↦ ε_P ≤ prob i) := rfl

/-- Membership characterization for `updateLikelyIntentions`. -/
@[simp, grind =] lemma mem_updateLikelyIntentions_iff {I : Type*} {ε_P : ℝ} {active : Finset I}
    {prob : I → ℝ} {i : I} :
    i ∈ updateLikelyIntentions ε_P active prob ↔ i ∈ active ∧ ε_P ≤ prob i := Finset.mem_filter

/-- Online classification pruning only removes intentions: $\tilde{\mathcal{I}}_{k+1} \subseteq
\tilde{\mathcal{I}}_k$. -/
theorem updateLikelyIntentions_subset {I : Type*} (ε_P : ℝ) (active : Finset I) (prob : I → ℝ) :
    updateLikelyIntentions ε_P active prob ⊆ active := Finset.filter_subset _ active

/-- Set-difference characterization of online intention pruning: removed intentions are precisely
those $i \in \tilde{\mathcal{I}}_k$ with $\mathrm{P}(i \mid \{\xi\}(k)) < \epsilon_{\mathrm{P}}$.
-/
theorem sdiff_updateLikelyIntentions_eq_filter_lt {I : Type*} [DecidableEq I]
    (ε_P : ℝ) (active : Finset I) (prob : I → ℝ) :
    active \ updateLikelyIntentions ε_P active prob = active.filter (fun i ↦ prob i < ε_P) := by
  ext i
  simp only [Finset.mem_sdiff, mem_updateLikelyIntentions_iff, Finset.mem_filter, not_and, not_le]
  exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨hi, hlt hi⟩, fun ⟨hi, hlt⟩ ↦ ⟨hi, fun _ ↦ hlt⟩⟩

/-- Recursive sequence of likely intention sets $k \mapsto \tilde{\mathcal{I}}_k$ initialized with
$\tilde{\mathcal{I}}_0 = \mathcal{I}$ (`Finset.univ`) and updated via `updateLikelyIntentions`. -/
noncomputable def likelyIntentionsSeq {I : Type*} [Fintype I] (ε_P : ℝ)
    (probSeq : ℕ → I → ℝ) : ℕ → Finset I
  | 0 => Finset.univ
  | k + 1 => updateLikelyIntentions ε_P (likelyIntentionsSeq ε_P probSeq k) (probSeq k)

/-- At initial time step $k = 0$, $\tilde{\mathcal{I}}_0 = \mathcal{I}$. -/
@[simp, grind =] lemma likelyIntentionsSeq_zero {I : Type*} [Fintype I] (ε_P : ℝ)
    (probSeq : ℕ → I → ℝ) : likelyIntentionsSeq ε_P probSeq 0 = Finset.univ := rfl

/-- One-step update equation for `likelyIntentionsSeq`. -/
@[simp, grind =] lemma likelyIntentionsSeq_succ {I : Type*} [Fintype I] (ε_P : ℝ)
    (probSeq : ℕ → I → ℝ) (k : ℕ) :
    likelyIntentionsSeq ε_P probSeq (k + 1) =
      updateLikelyIntentions ε_P (likelyIntentionsSeq ε_P probSeq k) (probSeq k) := rfl

/-- One-step inclusion $\tilde{\mathcal{I}}_{k+1} \subseteq \tilde{\mathcal{I}}_k$. -/
theorem likelyIntentionsSeq_succ_subset {I : Type*} [Fintype I] (ε_P : ℝ)
    (probSeq : ℕ → I → ℝ) (k : ℕ) :
    likelyIntentionsSeq ε_P probSeq (k + 1) ⊆ likelyIntentionsSeq ε_P probSeq k :=
  updateLikelyIntentions_subset ε_P _ _

/-- The sequence of likely intention sets $k \mapsto \tilde{\mathcal{I}}_k$ is antitone. -/
theorem likelyIntentionsSeq_antitone {I : Type*} [Fintype I] (ε_P : ℝ) (probSeq : ℕ → I → ℝ) :
    Antitone (likelyIntentionsSeq ε_P probSeq) :=
  antitone_nat_of_succ_le (likelyIntentionsSeq_succ_subset ε_P probSeq)

/-- Exact membership characterization for `likelyIntentionsSeq`: $i \in \tilde{\mathcal{I}}_k$ iff
its classified probability was at least $\epsilon_{\mathrm{P}}$ at every step $t < k$. -/
theorem mem_likelyIntentionsSeq_iff {I : Type*} [Fintype I] (ε_P : ℝ)
    (probSeq : ℕ → I → ℝ) (k : ℕ) (i : I) :
    i ∈ likelyIntentionsSeq ε_P probSeq k ↔ ∀ t < k, ε_P ≤ probSeq t i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [likelyIntentionsSeq_succ, mem_updateLikelyIntentions_iff, ih]
    refine ⟨fun ⟨hprev, hcurr⟩ t ht ↦ ?_, fun hall ↦
      ⟨fun t ht ↦ hall t (Nat.lt_succ_of_lt ht), hall k (Nat.lt_succ_self k)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact hprev t hlt
    · exact hcurr

/-- Online classification probability bound condition (Assumption 2): `classProb` upper-bounds
`trueProb` on all removed intentions $i \in \mathcal{I} \setminus \tilde{\mathcal{I}}$ and
lower-bounds `trueProb` on all active likely intentions $i \in \tilde{\mathcal{I}}$. -/
def SatisfiesClassificationBounds {I : Type*} [Fintype I] [DecidableEq I]
    (active : Finset I) (classProb trueProb : I → ℝ) : Prop :=
  (∀ i ∈ Finset.univ \ active, trueProb i ≤ classProb i) ∧ (∀ i ∈ active, classProb i ≤ trueProb i)

/-- Definitional characterization of `SatisfiesClassificationBounds`. -/
theorem satisfiesClassificationBounds_def {I : Type*} [Fintype I] [DecidableEq I]
    (active : Finset I) (classProb trueProb : I → ℝ) :
    SatisfiesClassificationBounds active classProb trueProb =
      ((∀ i ∈ Finset.univ \ active, trueProb i ≤ classProb i) ∧
        (∀ i ∈ active, classProb i ≤ trueProb i)) := rfl

/-- Unfolding equivalence for `SatisfiesClassificationBounds`. -/
@[simp, grind =] lemma satisfiesClassificationBounds_iff {I : Type*} [Fintype I] [DecidableEq I]
    (active : Finset I) (classProb trueProb : I → ℝ) :
    SatisfiesClassificationBounds active classProb trueProb ↔
      (∀ i ∈ Finset.univ \ active, trueProb i ≤ classProb i) ∧
        (∀ i ∈ active, classProb i ≤ trueProb i) := Iff.rfl

namespace SatisfiesClassificationBounds

variable {I : Type*} [Fintype I] [DecidableEq I]
  {active : Finset I} {classProb trueProb : I → ℝ}

/-- For any removed intention $i \notin \tilde{\mathcal{I}}$, `trueProb i ≤ classProb i`. -/
theorem trueProb_le_classProb_of_notMem
    (h : SatisfiesClassificationBounds active classProb trueProb) {i : I} (hi : i ∉ active) :
    trueProb i ≤ classProb i := h.1 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)

/-- For any active likely intention $i \in \tilde{\mathcal{I}}$, `classProb i ≤ trueProb i`. -/
theorem classProb_le_trueProb_of_mem
    (h : SatisfiesClassificationBounds active classProb trueProb) {i : I} (hi : i ∈ active) :
    classProb i ≤ trueProb i := h.2 i hi

/-- Sum of true probabilities over removed intentions $\mathcal{I} \setminus \tilde{\mathcal{I}}$
is bounded above by the sum of classified probabilities. -/
theorem sum_inactive_le (h : SatisfiesClassificationBounds active classProb trueProb) :
    ∑ j ∈ Finset.univ \ active, trueProb j ≤ ∑ j ∈ Finset.univ \ active, classProb j :=
  Finset.sum_le_sum h.1

/-- Sum of classified probabilities over $\tilde{\mathcal{I}}$ is bounded above by the sum of true
probabilities over $\tilde{\mathcal{I}}$. -/
theorem sum_active_le (h : SatisfiesClassificationBounds active classProb trueProb) :
    ∑ i ∈ active, classProb i ≤ ∑ i ∈ active, trueProb i := Finset.sum_le_sum h.2

/-- When true intention probabilities sum to $1$, the total true probability of active intentions
is at least $1 - \sum_{j \in \mathcal{I} \setminus \tilde{\mathcal{I}}} \mathrm{classProb}(j)$. -/
theorem one_sub_sum_inactive_le_sum_active
    (h : SatisfiesClassificationBounds active classProb trueProb) (hsum : ∑ i : I, trueProb i = 1) :
    1 - ∑ j ∈ Finset.univ \ active, classProb j ≤ ∑ i ∈ active, trueProb i := by
  have hpart : ∑ j ∈ Finset.univ \ active, trueProb j + ∑ i ∈ active, trueProb i = 1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ active), hsum]
  linarith [h.sum_inactive_le]

/-- When all removed modes satisfy $\mathrm{classProb}(j) \le \epsilon_{\mathrm{P}}$, the total
true probability of removed modes is at most $|\mathcal{I} \setminus \tilde{\mathcal{I}}| \cdot
\epsilon_{\mathrm{P}}$. -/
theorem sum_inactive_le_card_mul_threshold
    (h : SatisfiesClassificationBounds active classProb trueProb)
    {ε_P : ℝ} (hε : ∀ j ∈ Finset.univ \ active, classProb j ≤ ε_P) :
    ∑ j ∈ Finset.univ \ active, trueProb j ≤ ((Finset.univ \ active).card : ℝ) * ε_P := by
  calc
    ∑ j ∈ Finset.univ \ active, trueProb j
      ≤ ∑ j ∈ Finset.univ \ active, classProb j := h.sum_inactive_le
    _ ≤ ∑ _j ∈ Finset.univ \ active, ε_P := Finset.sum_le_sum hε
    _ = ((Finset.univ \ active).card : ℝ) * ε_P := by simp [Finset.sum_const, nsmul_eq_mul]

end SatisfiesClassificationBounds

/-! ## Multi-Mode MPC Optimal Control Problem and Theorem 3 Guarantees -/

/-- Predicted Euclidean distance $\hat{d}_i(j) = \|\hat{y}(j) - \hat{\xi}_i(j)\|_2$ between ego and
target vehicle output predictions. -/
noncomputable def predictedDistance {n_y : ℕ} (yHat ξHat : EuclideanSpace ℝ (Fin n_y)) : ℝ :=
  ‖yHat - ξHat‖

/-- Definitional characterization of `predictedDistance`. -/
theorem predictedDistance_def {n_y : ℕ} (yHat ξHat : EuclideanSpace ℝ (Fin n_y)) :
    predictedDistance yHat ξHat = ‖yHat - ξHat‖ := rfl

/-- Evaluation of `predictedDistance` as the Euclidean norm of the difference. -/
@[simp, grind =] lemma predictedDistance_apply {n_y : ℕ} (yHat ξHat : EuclideanSpace ℝ (Fin n_y)) :
    predictedDistance yHat ξHat = ‖yHat - ξHat‖ := rfl

/-- `predictedDistance` is always nonnegative. -/
lemma predictedDistance_nonneg {n_y : ℕ} (yHat ξHat : EuclideanSpace ℝ (Fin n_y)) :
    0 ≤ predictedDistance yHat ξHat := norm_nonneg _

/-- Symmetry of `predictedDistance`. -/
lemma predictedDistance_comm {n_y : ℕ} (yHat ξHat : EuclideanSpace ℝ (Fin n_y)) :
    predictedDistance yHat ξHat = predictedDistance ξHat yHat := norm_sub_rev yHat ξHat

/-- Required minimum reference safety distance $d_{\mathrm{ref},i}(j) = d_{\mathrm{safe}}(j) +
d_{\sigma,i}(j)$. -/
def referenceSafetyDistance (dSafe dSigma : ℝ) : ℝ := dSafe + dSigma

/-- Definitional characterization of `referenceSafetyDistance`. -/
theorem referenceSafetyDistance_def (dSafe dSigma : ℝ) :
    referenceSafetyDistance dSafe dSigma = dSafe + dSigma := rfl

/-- Evaluation of `referenceSafetyDistance` as $d_{\mathrm{safe}} + d_\sigma$. -/
@[simp, grind =] lemma referenceSafetyDistance_apply (dSafe dSigma : ℝ) :
    referenceSafetyDistance dSafe dSigma = dSafe + dSigma := rfl

/-- Finite-horizon objective functional of OCP (4) over horizon $N$:
$\sum_{j=0}^{N-1} l(\hat{x}(j), \hat{y}(j), u(j), \hat{s}(j)) + E(\hat{x}(N), \hat{y}(N),
\hat{s}(N))$. -/
def multiModeMPCCost {n_x n_u n_y : ℕ}
    (sys : EgoVehicleSystem n_x n_u n_y) (law : PathTimingLaw) (N : ℕ)
    (stageCost : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y) →
      EuclideanSpace ℝ (Fin n_u) → ℝ → ℝ)
    (terminalCost : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y) → ℝ → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ) : ℝ :=
  let xHat := sys.egoStateRollout x_k u
  let yHat := sys.egoOutputRollout x_k u
  let sHat := law.pathRollout s_k u_s
  (∑ j ∈ Finset.range N, stageCost (xHat j) (yHat j) (u j) (sHat j)) +
    terminalCost (xHat N) (yHat N) (sHat N)

/-- Zero-horizon evaluation of `multiModeMPCCost`. -/
@[simp, grind =] lemma multiModeMPCCost_zero {n_x n_u n_y : ℕ}
    (sys : EgoVehicleSystem n_x n_u n_y) (law : PathTimingLaw)
    (stageCost : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y) →
      EuclideanSpace ℝ (Fin n_u) → ℝ → ℝ)
    (terminalCost : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y) → ℝ → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ) :
    multiModeMPCCost sys law 0 stageCost terminalCost x_k s_k u u_s =
      terminalCost x_k (sys.egoOutput x_k) s_k := by simp [multiModeMPCCost]

/-- Complete constraint feasibility predicate for the learning-supported multi-mode MPC optimal
control problem (Equations (4a)–(4h)) over horizon $N$ from current state $(x_k, s_k, \xi_k)$ and
active intention set $\tilde{\mathcal{I}}_k$. -/
def IsMultiModeMPCFeasible {I : Type*} {n_x n_u n_y : ℕ}
    (sys : EgoVehicleSystem n_x n_u n_y) (law : PathTimingLaw)
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y))
    (N : ℕ) (active : Finset I) (dSafe : ℕ → ℝ) (dSigma : I → ℕ → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ) (ξ_k : I → EuclideanSpace ℝ (Fin n_y))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ) : Prop :=
  let xHat := sys.egoStateRollout x_k u
  let yHat := sys.egoOutputRollout x_k u
  let sHat := law.pathRollout s_k u_s
  let ξHat := fun i ↦ targetModeRollout g i (ξ_k i)
  (∀ j < N,
    xHat j ∈ sys.stateSet ∧ yHat j ∈ sys.outputSet ∧ u j ∈ sys.inputSet ∧
    u_s j ∈ Set.Icc law.uMin law.uMax ∧ sHat j ∈ Set.Ici (0 : ℝ) ∧
    ∀ i ∈ active,
      referenceSafetyDistance (dSafe j) (dSigma i j) ≤ predictedDistance (yHat j) (ξHat i j)) ∧
  xHat N ∈ sys.terminalSet ∧ sHat N ∈ Set.Ici (0 : ℝ)

/-- Unfolding equivalence for `IsMultiModeMPCFeasible`. -/
@[simp, grind =] lemma isMultiModeMPCFeasible_iff {I : Type*} {n_x n_u n_y : ℕ}
    (sys : EgoVehicleSystem n_x n_u n_y) (law : PathTimingLaw)
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y))
    (N : ℕ) (active : Finset I) (dSafe : ℕ → ℝ) (dSigma : I → ℕ → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ) (ξ_k : I → EuclideanSpace ℝ (Fin n_y))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ) :
    IsMultiModeMPCFeasible sys law g N active dSafe dSigma x_k s_k ξ_k u u_s ↔
      (∀ j < N, sys.egoStateRollout x_k u j ∈ sys.stateSet ∧
        sys.egoOutputRollout x_k u j ∈ sys.outputSet ∧ u j ∈ sys.inputSet ∧
        u_s j ∈ Set.Icc law.uMin law.uMax ∧ law.pathRollout s_k u_s j ∈ Set.Ici (0 : ℝ) ∧
        ∀ i ∈ active, referenceSafetyDistance (dSafe j) (dSigma i j) ≤
          predictedDistance (sys.egoOutputRollout x_k u j) (targetModeRollout g i (ξ_k i) j)) ∧
      sys.egoStateRollout x_k u N ∈ sys.terminalSet ∧
      law.pathRollout s_k u_s N ∈ Set.Ici (0 : ℝ) := Iff.rfl

/-- Deterministic geometric safety guarantee via the reverse triangle inequality: if $\|\hat{y} -
\hat{\xi}_i\|_2 \ge d_{\mathrm{safe}} + \nu \sigma_i$ and $\|\xi_i - \hat{\xi}_i\|_2 \le \nu
\sigma_i$, then $\|\hat{y} - \xi_i\|_2 \ge d_{\mathrm{safe}}$. -/
theorem actualDistance_ge_dSafe_of_tightened_and_confidence {n_y : ℕ}
    {yHat ξHat ξActual : EuclideanSpace ℝ (Fin n_y)} {dSafe ν σ : ℝ}
    (htight : referenceSafetyDistance dSafe (ν * σ) ≤ predictedDistance yHat ξHat)
    (hconf : ‖ξActual - ξHat‖ ≤ ν * σ) : dSafe ≤ predictedDistance yHat ξActual := by
  simp only [referenceSafetyDistance, predictedDistance] at htight ⊢
  linarith [norm_sub_le_norm_sub_add_norm_sub yHat ξActual ξHat]

/-- Upper bound $\omega + \sum_{j \in \mathcal{I} \setminus \tilde{\mathcal{I}}_k} \mathrm{P}(j
\mid \{\xi\}(k))$ on the probability of constraint violation at time step $k$. -/
def probConstraintViolationBound {I : Type*} [Fintype I] [DecidableEq I]
    (ω : ℝ) (active : Finset I) (classProb : I → ℝ) : ℝ :=
  ω + ∑ j ∈ Finset.univ \ active, classProb j

/-- Evaluation of `probConstraintViolationBound`. -/
@[simp, grind =] lemma probConstraintViolationBound_apply {I : Type*} [Fintype I] [DecidableEq I]
    (ω : ℝ) (active : Finset I) (classProb : I → ℝ) :
    probConstraintViolationBound ω active classProb =
      ω + ∑ j ∈ Finset.univ \ active, classProb j := rfl

/-- Lower bound $1 - \omega - \sum_{j \in \mathcal{I} \setminus \tilde{\mathcal{I}}_k} \mathrm{P}(j
\mid \{\xi\}(k))$ on the probability of constraint satisfaction at time step $k$. -/
def probConstraintSatisfactionBound {I : Type*} [Fintype I] [DecidableEq I]
    (ω : ℝ) (active : Finset I) (classProb : I → ℝ) : ℝ :=
  1 - ω - ∑ j ∈ Finset.univ \ active, classProb j

/-- Definitional characterization of `probConstraintSatisfactionBound`. -/
theorem probConstraintSatisfactionBound_def {I : Type*} [Fintype I] [DecidableEq I]
    (ω : ℝ) (active : Finset I) (classProb : I → ℝ) :
    probConstraintSatisfactionBound ω active classProb =
      1 - ω - ∑ j ∈ Finset.univ \ active, classProb j := rfl

/-- Evaluation of `probConstraintSatisfactionBound`. -/
@[simp, grind =] lemma probConstraintSatisfactionBound_apply {I : Type*} [Fintype I] [DecidableEq I]
    (ω : ℝ) (active : Finset I) (classProb : I → ℝ) :
    probConstraintSatisfactionBound ω active classProb =
      1 - ω - ∑ j ∈ Finset.univ \ active, classProb j := rfl

/-- Algebraic relation $\mathrm{P}_{\mathrm{cs,bound}} = 1 - \mathrm{P}_{\mathrm{cv,bound}}$. -/
theorem probConstraintSatisfactionBound_eq_one_sub_violation
    {I : Type*} [Fintype I] [DecidableEq I] (ω : ℝ) (active : Finset I) (classProb : I → ℝ) :
    probConstraintSatisfactionBound ω active classProb =
      1 - probConstraintViolationBound ω active classProb := by
  simp only [probConstraintSatisfactionBound, probConstraintViolationBound]; ring

private lemma measureReal_mem_finset_eq_sum {Ω I : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (iStar : Ω → I)
    (hMeas : ∀ i : I, MeasurableSet {ω' : Ω | iStar ω' = i}) (s : Finset I) :
    P.real {ω' : Ω | iStar ω' ∈ s} = ∑ i ∈ s, P.real {ω' : Ω | iStar ω' = i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hEq : {ω' : Ω | iStar ω' ∈ insert a s} =
        {ω' : Ω | iStar ω' = a} ∪ {ω' : Ω | iStar ω' ∈ s} := by ext ω'; simp [Finset.mem_insert]
    have hDisj : Disjoint {ω' : Ω | iStar ω' = a} {ω' : Ω | iStar ω' ∈ s} := by
      rw [Set.disjoint_iff]; rintro ω' ⟨rfl, hmem⟩; exact ha hmem
    have hMeasS : MeasurableSet {ω' : Ω | iStar ω' ∈ s} := by
      have hU : {ω' : Ω | iStar ω' ∈ s} = ⋃ i ∈ s, {ω' : Ω | iStar ω' = i} := by ext ω'; simp
      rw [hU]; exact Finset.measurableSet_biUnion s fun i _ ↦ hMeas i
    rw [hEq, measureReal_union hDisj hMeasS, Finset.sum_insert ha, ih]

private lemma sum_measureReal_eq_one {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (iStar : Ω → I)
    (hMeas : ∀ i : I, MeasurableSet {ω' : Ω | iStar ω' = i}) :
    ∑ i : I, P.real {ω' : Ω | iStar ω' = i} = 1 := by
  have hUniv := measureReal_mem_finset_eq_sum P iStar hMeas Finset.univ
  have hSetUniv : {ω' : Ω | iStar ω' ∈ (Finset.univ : Finset I)} = Set.univ := by ext ω'; simp
  rw [hSetUniv, probReal_univ] at hUniv
  exact hUniv.symm

/-- **Theorem 3 — Probabilistic safety and constraint satisfaction guarantee (realized confidence
form)**: Under `IsMultiModeMPCFeasible` with uncertainty margin $d_{\sigma,i}(j) = \nu \sigma_i(j)$,
`SatisfiesClassificationBounds`, and $(1 - \omega)$-confidence on the realized target vehicle
position at prediction step $j < N$, the actual ego-to-target distance $\|\hat{y}(j) -
\xi_{i_*}\|_2$ is at least $d_{\mathrm{safe}}(j)$ with probability at least $1 - \omega - \sum_{j'
\in \mathcal{I} \setminus \mathrm{active}} \mathrm{classProb}(j')$. -/
theorem thm_probability_guarantees_constraint_satisfaction
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {n_x n_u n_y : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : EgoVehicleSystem n_x n_u n_y) (law : PathTimingLaw)
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y))
    (N : ℕ) (active : Finset I) (classProb : I → ℝ) (dSafe : ℕ → ℝ) (ν : ℝ) (σ : I → ℕ → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ) (ξ_k : I → EuclideanSpace ℝ (Fin n_y))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ)
    (iStar : Ω → I) (ξActual : I → Ω → EuclideanSpace ℝ (Fin n_y)) (ω : ℝ) {j : ℕ} (hj : j < N)
    (hFeas : IsMultiModeMPCFeasible sys law g N active dSafe (fun i t ↦ ν * σ i t)
      x_k s_k ξ_k u u_s)
    (hClass : SatisfiesClassificationBounds active classProb
      (fun i ↦ P.real {ω' : Ω | iStar ω' = i}))
    (hMeasI : ∀ i : I, MeasurableSet {ω' : Ω | iStar ω' = i}) (hConf : 1 - ω ≤ P.real
      {ω' : Ω | ‖ξActual (iStar ω') ω' - targetModeRollout g (iStar ω') (ξ_k (iStar ω')) j‖ ≤
        ν * σ (iStar ω') j}) :
    probConstraintSatisfactionBound ω active classProb ≤
      P.real {ω' : Ω | dSafe j ≤
        predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')} := by
  set E_conf : Set Ω :=
    {ω' : Ω | ‖ξActual (iStar ω') ω' - targetModeRollout g (iStar ω') (ξ_k (iStar ω')) j‖ ≤
      ν * σ (iStar ω') j}
  set E_act : Set Ω := {ω' : Ω | iStar ω' ∈ active}
  set E_safe : Set Ω :=
    {ω' : Ω | dSafe j ≤ predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')}
  have hSub : E_conf ∩ E_act ⊆ E_safe := fun ω' ⟨hω_conf, hω_act⟩ ↦
    actualDistance_ge_dSafe_of_tightened_and_confidence
      ((hFeas.1 j hj).2.2.2.2.2 (iStar ω') hω_act) hω_conf
  have hMeasAct : MeasurableSet E_act := by
    have hUnion : E_act = ⋃ i ∈ active, {ω' : Ω | iStar ω' = i} := by ext ω'; simp [E_act]
    rw [hUnion]; exact Finset.measurableSet_biUnion active fun i _ ↦ hMeasI i
  have hInterBound : P.real E_conf + P.real E_act - 1 ≤ P.real (E_conf ∩ E_act) := by
    have hUnionLe : P.real (E_conf ∪ E_act) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith [measureReal_union_add_inter (μ := P) (s := E_conf) hMeasAct]
  have hActLower : 1 - ∑ j' ∈ Finset.univ \ active, classProb j' ≤ P.real E_act := by
    rw [measureReal_mem_finset_eq_sum P iStar hMeasI active]
    exact hClass.one_sub_sum_inactive_le_sum_active (sum_measureReal_eq_one P iStar hMeasI)
  have hMono : P.real (E_conf ∩ E_act) ≤ P.real E_safe := measureReal_mono hSub
  simp only [probConstraintSatisfactionBound]; linarith

/-- Joint probabilistic satisfaction of all multi-mode MPC constraints (ego state, output, control,
terminal, path-timing, and actual ego-to-target safety distance) at horizon step $j < N$. -/
theorem thm_probability_guarantees_all_constraints
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {n_x n_u n_y : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : EgoVehicleSystem n_x n_u n_y) (law : PathTimingLaw)
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y))
    (N : ℕ) (active : Finset I) (classProb : I → ℝ) (dSafe : ℕ → ℝ) (ν : ℝ) (σ : I → ℕ → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ) (ξ_k : I → EuclideanSpace ℝ (Fin n_y))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ)
    (iStar : Ω → I) (ξActual : I → Ω → EuclideanSpace ℝ (Fin n_y)) (ω : ℝ) {j : ℕ} (hj : j < N)
    (hFeas : IsMultiModeMPCFeasible sys law g N active dSafe (fun i t ↦ ν * σ i t)
      x_k s_k ξ_k u u_s)
    (hClass : SatisfiesClassificationBounds active classProb
      (fun i ↦ P.real {ω' : Ω | iStar ω' = i}))
    (hMeasI : ∀ i : I, MeasurableSet {ω' : Ω | iStar ω' = i}) (hConf : 1 - ω ≤ P.real
      {ω' : Ω | ‖ξActual (iStar ω') ω' - targetModeRollout g (iStar ω') (ξ_k (iStar ω')) j‖ ≤
        ν * σ (iStar ω') j}) :
    probConstraintSatisfactionBound ω active classProb ≤
      P.real {ω' : Ω |
        sys.egoStateRollout x_k u j ∈ sys.stateSet ∧
        sys.egoOutputRollout x_k u j ∈ sys.outputSet ∧
        u j ∈ sys.inputSet ∧ u_s j ∈ Set.Icc law.uMin law.uMax ∧
        law.pathRollout s_k u_s j ∈ Set.Ici (0 : ℝ) ∧
        sys.egoStateRollout x_k u N ∈ sys.terminalSet ∧
        law.pathRollout s_k u_s N ∈ Set.Ici (0 : ℝ) ∧
        dSafe j ≤ predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')} := by
  have hDet := hFeas.1 j hj
  have hEq :
      {ω' : Ω | sys.egoStateRollout x_k u j ∈ sys.stateSet ∧
        sys.egoOutputRollout x_k u j ∈ sys.outputSet ∧ u j ∈ sys.inputSet ∧
        u_s j ∈ Set.Icc law.uMin law.uMax ∧ law.pathRollout s_k u_s j ∈ Set.Ici (0 : ℝ) ∧
        sys.egoStateRollout x_k u N ∈ sys.terminalSet ∧
        law.pathRollout s_k u_s N ∈ Set.Ici (0 : ℝ) ∧
        dSafe j ≤ predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')} =
      {ω' : Ω | dSafe j ≤
        predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')} := by
    ext ω'
    simp only [Set.mem_ofPred_eq, hDet.1, hDet.2.1, hDet.2.2.1, hDet.2.2.2.1, hDet.2.2.2.2.1,
      hFeas.2.1, hFeas.2.2, true_and]
  rw [hEq]
  exact thm_probability_guarantees_constraint_satisfaction P sys law g N active classProb
    dSafe ν σ x_k s_k ξ_k u u_s iStar ξActual ω hj hFeas hClass hMeasI hConf

/-- **Theorem 3 — Probabilistic safety and constraint violation decomposition
(conditional-on-intention form)**: When each active mode $i \in \tilde{\mathcal{I}}_k$ has
conditional confidence-violation probability at most $\omega$ and
`SatisfiesClassificationBounds` holds on removed modes
$\mathcal{I} \setminus \tilde{\mathcal{I}}_k$, the total violation probability is at most $\omega +
\sum_{j' \in \mathcal{I} \setminus \tilde{\mathcal{I}}_k} \mathrm{classProb}(j')$ and constraint
satisfaction holds with probability at least $1 - \omega - \sum_{j' \in \mathcal{I} \setminus
\tilde{\mathcal{I}}_k} \mathrm{classProb}(j')$. -/
theorem thm_probability_guarantees_conditional
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {n_x n_u n_y : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : EgoVehicleSystem n_x n_u n_y) (law : PathTimingLaw)
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y))
    (N : ℕ) (active : Finset I) (classProb : I → ℝ) (dSafe : ℕ → ℝ) (ν : ℝ) (σ : I → ℕ → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ) (ξ_k : I → EuclideanSpace ℝ (Fin n_y))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ)
    (iStar : Ω → I) (ξActual : I → Ω → EuclideanSpace ℝ (Fin n_y))
    (ω : ℝ) (hω : 0 ≤ ω) {j : ℕ} (hj : j < N)
    (hFeas : IsMultiModeMPCFeasible sys law g N active dSafe (fun i t ↦ ν * σ i t)
      x_k s_k ξ_k u u_s)
    (hClass : SatisfiesClassificationBounds active classProb
      (fun i ↦ P.real {ω' : Ω | iStar ω' = i}))
    (hMeasI : ∀ i : I, MeasurableSet {ω' : Ω | iStar ω' = i})
    (hCondViol : ∀ i ∈ active,
      P.real {ω' : Ω | iStar ω' = i ∧
        ν * σ i j < ‖ξActual i ω' - targetModeRollout g i (ξ_k i) j‖} ≤
        ω * P.real {ω' : Ω | iStar ω' = i}) :
    P.real {ω' : Ω |
      predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω') < dSafe j} ≤
      probConstraintViolationBound ω active classProb ∧
    probConstraintSatisfactionBound ω active classProb ≤
      P.real {ω' : Ω | dSafe j ≤
        predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')} := by
  set E_safe : Set Ω :=
    {ω' : Ω | dSafe j ≤ predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')}
  set E_viol : Set Ω :=
    {ω' : Ω | predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω') < dSafe j}
  set B : I → Set Ω := fun i ↦
    {ω' : Ω | iStar ω' = i ∧ ν * σ i j < ‖ξActual i ω' - targetModeRollout g i (ξ_k i) j‖}
  set C : I → Set Ω := fun i ↦ {ω' : Ω | iStar ω' = i}
  have hViolSub : E_viol ⊆ (⋃ i ∈ active, B i) ∪ (⋃ j' ∈ Finset.univ \ active, C j') := by
    intro ω' hω_viol
    by_cases hact : iStar ω' ∈ active
    · left; rw [Set.mem_iUnion₂]; refine ⟨iStar ω', hact, rfl, ?_⟩
      by_contra hle; push Not at hle
      exact not_le_of_gt hω_viol (actualDistance_ge_dSafe_of_tightened_and_confidence
        ((hFeas.1 j hj).2.2.2.2.2 (iStar ω') hact) hle)
    · right; rw [Set.mem_iUnion₂]
      exact ⟨iStar ω', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hact⟩, rfl⟩
  have hActiveSumLe : ∑ i ∈ active, P.real (C i) ≤ 1 := by
    rw [← sum_measureReal_eq_one P iStar hMeasI]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
  have hCase1 : P.real (⋃ i ∈ active, B i) ≤ ω := by
    calc
      P.real (⋃ i ∈ active, B i) ≤ ∑ i ∈ active, P.real (B i) :=
        measureReal_biUnion_finset_le active B
      _ ≤ ∑ i ∈ active, ω * P.real (C i) := Finset.sum_le_sum hCondViol
      _ = ω * ∑ i ∈ active, P.real (C i) := by rw [← Finset.mul_sum]
      _ ≤ ω * 1 := mul_le_mul_of_nonneg_left hActiveSumLe hω
      _ = ω := mul_one ω
  have hCase2 : P.real (⋃ j' ∈ Finset.univ \ active, C j') ≤
      ∑ j' ∈ Finset.univ \ active, classProb j' :=
    (measureReal_biUnion_finset_le (Finset.univ \ active) C).trans hClass.sum_inactive_le
  have hViolLe : P.real E_viol ≤ probConstraintViolationBound ω active classProb := by
    calc
      P.real E_viol ≤ P.real ((⋃ i ∈ active, B i) ∪ (⋃ j' ∈ Finset.univ \ active, C j')) :=
        measureReal_mono hViolSub
      _ ≤ P.real (⋃ i ∈ active, B i) + P.real (⋃ j' ∈ Finset.univ \ active, C j') :=
        measureReal_union_le _ _
      _ ≤ ω + ∑ j' ∈ Finset.univ \ active, classProb j' := add_le_add hCase1 hCase2
      _ = probConstraintViolationBound ω active classProb := rfl
  have hCover : (Set.univ : Set Ω) ⊆ E_safe ∪ E_viol := fun ω' _ ↦
    (le_or_gt (dSafe j) _).elim Or.inl Or.inr
  have hSumGe : 1 ≤ P.real E_safe + P.real E_viol :=
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ ≤ P.real (E_safe ∪ E_viol) := measureReal_mono hCover
      _ ≤ P.real E_safe + P.real E_viol := measureReal_union_le _ _
  have hSafeGe : probConstraintSatisfactionBound ω active classProb ≤ P.real E_safe := by
    rw [probConstraintSatisfactionBound_eq_one_sub_violation]; linarith
  exact ⟨hViolLe, hSafeGe⟩

end Papers.arxiv_2303_04725
