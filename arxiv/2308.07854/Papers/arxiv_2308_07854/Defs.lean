module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentina Breschi, Simone Formentin,
   Alberto Leva, "Model predictive control with dynamic move blocking", arXiv:2308.07854 (v1),
   https://arxiv.org/abs/2308.07854. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Core Definitions for Dynamic Move Blocking MPC (`arXiv:2308.07854v1`)

Defines the discrete-time nonlinear control problem, finite- and infinite-horizon cost
functionals, optimal value functions, Bellman's optimality principle, receding-horizon feedback
laws, dynamic move blocking (MPC-DMB) value functions and control sequences, and the Grüne–Rantzer
value-function growth assumption from Sections 2–3 of Breschi, Formentin, and Leva,
*Model predictive control with dynamic move blocking* (`arXiv:2308.07854v1`).

## Main declarations

- `Papers.arxiv_2308_07854.openLoopState`, `closedLoopState`, `closedLoopControl`
- `Papers.arxiv_2308_07854.finiteCost`, `optValue`, `optValue_succ`
- `Papers.arxiv_2308_07854.IsRHFeedback`, `isRHFeedback_iff_isMinOn`
- `Papers.arxiv_2308_07854.infCost`, `infOptValue`, `closedLoopInfCost`
- `Papers.arxiv_2308_07854.blockedPrefix`, `IsBlockedControl`, `concatControl`,
  `predictedState`, `blockedCost`, `dmbOptValue`, `dmbInfCost`, `dmbControlSeq`
- `Papers.arxiv_2308_07854.GruneValueBound`, `etaPaper`, `etaSharp`, `alphaBound`, `upsilonBound`
-/

@[expose] public section

namespace Papers.arxiv_2308_07854

open scoped ENNReal
open PaperLib

section Trajectories

variable {X U : Type*}

/-- Open-loop discrete-time state trajectory `x_u(k)` starting at `x` under time-invariant
dynamics `f : X → U → X` and control sequence `u : ℕ → U`, expressed via the canonical
`Dynamics.stateRollout`. -/
def openLoopState (f : X → U → X) (x : X) (u : ℕ → U) : ℕ → X :=
  Dynamics.stateRollout (fun _ ↦ f) x u

/-- Definitional identity for `openLoopState`. -/
theorem openLoopState_def (f : X → U → X) (x : X) (u : ℕ → U) :
    openLoopState f x u = Dynamics.stateRollout (fun _ ↦ f) x u := rfl

/-- Initial state of `openLoopState`. -/
@[simp]
lemma openLoopState_zero (f : X → U → X) (x : X) (u : ℕ → U) :
    openLoopState f x u 0 = x := rfl

/-- One-step transition of `openLoopState`. -/
@[simp]
lemma openLoopState_succ (f : X → U → X) (x : X) (u : ℕ → U) (k : ℕ) :
    openLoopState f x u (k + 1) = f (openLoopState f x u k) (u k) := rfl

/-- Markov semigroup property of `openLoopState`: advancing `m + n` steps equals advancing `n`
steps from the `m`-step state under the `m`-shifted control sequence. -/
theorem openLoopState_add (f : X → U → X) (x : X) (u : ℕ → U) (m n : ℕ) :
    openLoopState f x u (m + n) =
      openLoopState f (openLoopState f x u m) (fun k ↦ u (m + k)) n :=
  Dynamics.stateRollout_add (fun _ ↦ f) x u m n

/-- Strict causality of `openLoopState`: the state at time `k` depends only on `u t` for `t < k`. -/
theorem openLoopState_congr_control {f : X → U → X} {x : X} {u₁ u₂ : ℕ → U} {k : ℕ}
    (hu : ∀ t < k, u₁ t = u₂ t) :
    openLoopState f x u₁ k = openLoopState f x u₂ k :=
  Dynamics.stateRollout_congr_control hu

/-- Closed-loop discrete-time state trajectory `x_μ(k)` starting at `x` under feedback law
`μ : X → U`. -/
def closedLoopState (f : X → U → X) (μ : X → U) (x : X) (k : ℕ) : X :=
  (fun y ↦ f y (μ y))^[k] x

/-- Definitional identity for `closedLoopState`. -/
theorem closedLoopState_def (f : X → U → X) (μ : X → U) (x : X) :
    closedLoopState f μ x = fun k ↦ (fun y ↦ f y (μ y))^[k] x := rfl

/-- Initial state of `closedLoopState`. -/
@[simp]
lemma closedLoopState_zero (f : X → U → X) (μ : X → U) (x : X) :
    closedLoopState f μ x 0 = x := rfl

/-- One-step transition of `closedLoopState`. -/
@[simp]
lemma closedLoopState_succ (f : X → U → X) (μ : X → U) (x : X) (k : ℕ) :
    closedLoopState f μ x (k + 1) = f (closedLoopState f μ x k) (μ (closedLoopState f μ x k)) := by
  simp [closedLoopState, Function.iterate_succ_apply']

/-- Control sequence realized along the closed-loop trajectory of feedback law `μ` from `x`. -/
def closedLoopControl (f : X → U → X) (μ : X → U) (x : X) (k : ℕ) : U :=
  μ (closedLoopState f μ x k)

/-- Definitional identity for `closedLoopControl`. -/
theorem closedLoopControl_def (f : X → U → X) (μ : X → U) (x : X) :
    closedLoopControl f μ x = fun k ↦ μ (closedLoopState f μ x k) := rfl

/-- Pointwise evaluation of `closedLoopControl`. -/
@[simp]
lemma closedLoopControl_apply (f : X → U → X) (μ : X → U) (x : X) (k : ℕ) :
    closedLoopControl f μ x k = μ (closedLoopState f μ x k) := rfl

/-- The closed-loop trajectory coincides with the open-loop trajectory driven by
`closedLoopControl`. -/
theorem closedLoopState_eq_openLoopState (f : X → U → X) (μ : X → U) (x : X) :
    closedLoopState f μ x = openLoopState f x (closedLoopControl f μ x) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [closedLoopState_succ, openLoopState_succ, closedLoopControl_apply, ih]

/-- Time-shift identity for `closedLoopState`. -/
theorem closedLoopState_add (f : X → U → X) (μ : X → U) (x : X) (m n : ℕ) :
    closedLoopState f μ x (m + n) = closedLoopState f μ (closedLoopState f μ x m) n := by
  simp only [closedLoopState, Nat.add_comm m n, Function.iterate_add_apply]

end Trajectories

section FiniteHorizon

variable {X U : Type*}

/-- Finite-horizon cost `J_N(x, u) = ∑_{k=0}^{N-1} ℓ(x_u(k), u(k))` (eq. (3e) of the paper). -/
def finiteCost (f : X → U → X) (ℓ : X → U → ℝ) (N : ℕ) (x : X) (u : ℕ → U) : ℝ :=
  ∑ k ∈ Finset.range N, ℓ (openLoopState f x u k) (u k)

/-- Definitional identity for `finiteCost`. -/
theorem finiteCost_def (f : X → U → X) (ℓ : X → U → ℝ) (N : ℕ) (x : X) (u : ℕ → U) :
    finiteCost f ℓ N x u = ∑ k ∈ Finset.range N, ℓ (openLoopState f x u k) (u k) := rfl

/-- Zero-horizon cost vanishes identically. -/
@[simp]
lemma finiteCost_zero (f : X → U → X) (ℓ : X → U → ℝ) (x : X) (u : ℕ → U) :
    finiteCost f ℓ 0 x u = 0 := by
  simp [finiteCost]

/-- One-step Bellman decomposition of `finiteCost`. -/
theorem finiteCost_succ (f : X → U → X) (ℓ : X → U → ℝ) (N : ℕ) (x : X) (u : ℕ → U) :
    finiteCost f ℓ (N + 1) x u =
      ℓ x (u 0) + finiteCost f ℓ N (f x (u 0)) (fun k ↦ u (k + 1)) := by
  unfold finiteCost
  rw [Finset.sum_range_succ']
  simp only [openLoopState_zero, add_comm (ℓ x (u 0))]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hst : openLoopState f x u (k + 1) =
      openLoopState f (f x (u 0)) (fun j ↦ u (j + 1)) k := by
    have h1 : openLoopState f x u 1 = f x (u 0) := rfl
    have h := openLoopState_add f x u 1 k
    rw [Nat.add_comm 1 k, h1] at h
    exact h.trans (openLoopState_congr_control fun t _ ↦ by rw [Nat.add_comm])
  rw [hst]

/-- Prefix-suffix splitting of `finiteCost` over horizon `m + n`. -/
theorem finiteCost_add (f : X → U → X) (ℓ : X → U → ℝ) (m n : ℕ) (x : X) (u : ℕ → U) :
    finiteCost f ℓ (m + n) x u =
      finiteCost f ℓ m x u +
        finiteCost f ℓ n (openLoopState f x u m) (fun k ↦ u (m + k)) := by
  unfold finiteCost
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [openLoopState_add]

/-- Causality of `finiteCost`: `J_N(x, u)` depends only on `u k` for `k < N`. -/
theorem finiteCost_congr_control {f : X → U → X} {ℓ : X → U → ℝ} {N : ℕ} {x : X}
    {u₁ u₂ : ℕ → U} (hu : ∀ k < N, u₁ k = u₂ k) :
    finiteCost f ℓ N x u₁ = finiteCost f ℓ N x u₂ := by
  unfold finiteCost
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < N := Finset.mem_range.mp hk
  rw [openLoopState_congr_control (fun t ht ↦ hu t (lt_trans ht hk')), hu k hk']

/-- Nonnegativity of `finiteCost` for a nonnegative running cost `ℓ`. -/
theorem finiteCost_nonneg {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    (N : ℕ) (x : X) (u : ℕ → U) :
    0 ≤ finiteCost f ℓ N x u :=
  Finset.sum_nonneg fun _ _ ↦ hℓ _ _

/-- Horizon monotonicity of `finiteCost` for a nonnegative running cost `ℓ`. -/
theorem finiteCost_mono {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    {M N : ℕ} (hMN : M ≤ N) (x : X) (u : ℕ → U) :
    finiteCost f ℓ M x u ≤ finiteCost f ℓ N x u := by
  unfold finiteCost
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun _ _ _ ↦ hℓ _ _

/-- Finite-horizon optimal value function `V_N(x) = inf_{u} J_N(x, u)` (eq. (4) of the paper). -/
noncomputable def optValue (f : X → U → X) (ℓ : X → U → ℝ) (N : ℕ) (x : X) : ℝ :=
  sInf (Set.range (finiteCost f ℓ N x))

/-- Definitional identity for `optValue`. -/
theorem optValue_def (f : X → U → X) (ℓ : X → U → ℝ) (N : ℕ) (x : X) :
    optValue f ℓ N x = sInf (Set.range (finiteCost f ℓ N x)) := rfl

/-- Zero-horizon optimal value vanishes identically (when `U` is nonempty). -/
@[simp]
lemma optValue_zero [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) (x : X) :
    optValue f ℓ 0 x = 0 := by
  unfold optValue
  have hrange : Set.range (finiteCost f ℓ 0 x) = {0} := by
    ext r
    simp [finiteCost_zero, eq_comm]
  rw [hrange, csInf_singleton]

/-- Nonnegativity of `optValue` for a nonnegative running cost `ℓ`. -/
theorem optValue_nonneg {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    (N : ℕ) (x : X) :
    0 ≤ optValue f ℓ N x :=
  Real.sInf_nonneg fun _ ⟨u, hu⟩ ↦ hu ▸ finiteCost_nonneg hℓ N x u

/-- Every feasible control sequence upper-bounds `optValue`. -/
theorem optValue_le_finiteCost {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    (N : ℕ) (x : X) (u : ℕ → U) :
    optValue f ℓ N x ≤ finiteCost f ℓ N x u :=
  csInf_le ⟨0, fun _ ⟨v, hv⟩ ↦ hv ▸ finiteCost_nonneg hℓ N x v⟩ ⟨u, rfl⟩

/-- Lower bound characterization of `optValue`. -/
theorem le_optValue [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ} {N : ℕ} {x : X} {c : ℝ}
    (hc : ∀ u : ℕ → U, c ≤ finiteCost f ℓ N x u) :
    c ≤ optValue f ℓ N x :=
  le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ hu ▸ hc u

/-- Horizon monotonicity of `optValue`: `V_M(x) ≤ V_N(x)` for `M ≤ N`. -/
theorem optValue_mono [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    {M N : ℕ} (hMN : M ≤ N) (x : X) :
    optValue f ℓ M x ≤ optValue f ℓ N x :=
  le_optValue fun u ↦ le_trans (optValue_le_finiteCost hℓ M x u) (finiteCost_mono hℓ hMN x u)

/-- One-step optimal value `V_1(x) = inf_{u ∈ U} ℓ(x, u)`. -/
theorem optValue_one (f : X → U → X) (ℓ : X → U → ℝ) (x : X) :
    optValue f ℓ 1 x = sInf (Set.range (ℓ x)) := by
  unfold optValue
  congr 1
  ext r
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u 0, by simp [finiteCost]⟩
  · rintro ⟨u₀, rfl⟩
    exact ⟨fun _ ↦ u₀, by simp [finiteCost]⟩

/-- **Bellman's optimality principle**: for every horizon `N`,
`V_{N+1}(x) = inf_{u₀ ∈ U} (ℓ(x, u₀) + V_N(f(x, u₀)))`. -/
theorem optValue_succ [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    (N : ℕ) (x : X) :
    optValue f ℓ (N + 1) x = sInf (Set.range fun u₀ : U ↦ ℓ x u₀ + optValue f ℓ N (f x u₀)) := by
  have hbdd : BddBelow (Set.range fun u₀ : U ↦ ℓ x u₀ + optValue f ℓ N (f x u₀)) :=
    ⟨0, fun _ ⟨u₀, hu₀⟩ ↦ hu₀ ▸ add_nonneg (hℓ x u₀) (optValue_nonneg hℓ N (f x u₀))⟩
  apply le_antisymm
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨u₀, rfl⟩
    have hle : optValue f ℓ (N + 1) x - ℓ x u₀ ≤ optValue f ℓ N (f x u₀) := by
      apply le_optValue
      intro v
      let u : ℕ → U := fun k ↦ Nat.casesOn k u₀ v
      have hcost : finiteCost f ℓ (N + 1) x u = ℓ x u₀ + finiteCost f ℓ N (f x u₀) v := by
        rw [finiteCost_succ]; rfl
      have hbound := optValue_le_finiteCost (f := f) hℓ (N + 1) x u
      linarith
    linarith
  · apply le_optValue
    intro u
    rw [finiteCost_succ]
    refine le_trans (csInf_le hbdd ⟨u 0, rfl⟩) ?_
    exact add_le_add_right (optValue_le_finiteCost hℓ N (f x (u 0)) (fun k ↦ u (k + 1))) _

/-- Pointwise Bellman inequality: `V_{N+1}(x) ≤ ℓ(x, u₀) + V_N(f(x, u₀))` for every `u₀ : U`. -/
theorem optValue_succ_le [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    (N : ℕ) (x : X) (u₀ : U) :
    optValue f ℓ (N + 1) x ≤ ℓ x u₀ + optValue f ℓ N (f x u₀) := by
  rw [optValue_succ hℓ]
  exact csInf_le
    ⟨0, fun _ ⟨v, hv⟩ ↦ hv ▸ add_nonneg (hℓ x v) (optValue_nonneg hℓ N (f x v))⟩ ⟨u₀, rfl⟩

/-- A feedback law `μ : X → U` is a receding-horizon optimal feedback law for horizon `N`
(eq. (5) of the paper) if it attains the Bellman minimum at every state `x : X`. -/
def IsRHFeedback (f : X → U → X) (ℓ : X → U → ℝ) (N : ℕ) (μ : X → U) : Prop :=
  ∀ x : X, optValue f ℓ N x = ℓ x (μ x) + optValue f ℓ (N - 1) (f x (μ x))

/-- Definitional unfolding of `IsRHFeedback`. -/
theorem isRHFeedback_def (f : X → U → X) (ℓ : X → U → ℝ) (N : ℕ) (μ : X → U) :
    IsRHFeedback f ℓ N μ ↔
      ∀ x : X, optValue f ℓ N x = ℓ x (μ x) + optValue f ℓ (N - 1) (f x (μ x)) := Iff.rfl

/-- For `N ≥ 1`, `IsRHFeedback f ℓ N μ` holds if and only if `μ x` minimizes
`u ↦ optValue f ℓ (N - 1) (f x u) + ℓ x u` over `U` for every `x : X`. -/
theorem isRHFeedback_iff_isMinOn [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N : ℕ} (hN : 1 ≤ N) (μ : X → U) :
    IsRHFeedback f ℓ N μ ↔
      ∀ x : X, IsMinOn (fun u : U ↦ optValue f ℓ (N - 1) (f x u) + ℓ x u) Set.univ (μ x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  simp only [IsRHFeedback, Nat.succ_sub_one, IsMinOn, IsMinFilter, Filter.eventually_principal,
    Set.mem_univ, true_implies]
  constructor
  · intro h x u
    have hle := optValue_succ_le (f := f) hℓ m x u
    linarith [h x]
  · intro h x
    apply le_antisymm
    · exact optValue_succ_le hℓ m x (μ x)
    · rw [optValue_succ hℓ]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩
      linarith [h x u]

end FiniteHorizon

section InfiniteHorizon

variable {X U : Type*}

/-- Infinite-horizon cost `J_∞(x, u) = ∑_{k=0}^∞ ℓ(x_u(k), u(k))` valued in `ℝ≥0∞`
(eq. (2) of the paper). Using `ℝ≥0∞` avoids `tsum` truncation of divergent series. -/
noncomputable def infCost (f : X → U → X) (ℓ : X → U → ℝ) (x : X) (u : ℕ → U) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (ℓ (openLoopState f x u k) (u k))

/-- Definitional identity for `infCost`. -/
theorem infCost_def (f : X → U → X) (ℓ : X → U → ℝ) (x : X) (u : ℕ → U) :
    infCost f ℓ x u = ∑' k : ℕ, ENNReal.ofReal (ℓ (openLoopState f x u k) (u k)) := rfl

/-- Infinite-horizon optimal value function `V_∞(x) = inf_{u} J_∞(x, u)` in `ℝ≥0∞`
(eq. (19) of the paper). -/
noncomputable def infOptValue (f : X → U → X) (ℓ : X → U → ℝ) (x : X) : ℝ≥0∞ :=
  ⨅ u : ℕ → U, infCost f ℓ x u

/-- Definitional identity for `infOptValue`. -/
theorem infOptValue_def (f : X → U → X) (ℓ : X → U → ℝ) (x : X) :
    infOptValue f ℓ x = ⨅ u : ℕ → U, infCost f ℓ x u := rfl

/-- Infinite-horizon closed-loop cost `V_∞^μ(x) = ∑_{k=0}^∞ ℓ(x_μ(k), μ(x_μ(k)))` in `ℝ≥0∞`
(eq. (20a) of the paper). -/
noncomputable def closedLoopInfCost (f : X → U → X) (ℓ : X → U → ℝ) (μ : X → U) (x : X) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (ℓ (closedLoopState f μ x k) (μ (closedLoopState f μ x k)))

/-- Definitional identity for `closedLoopInfCost`. -/
theorem closedLoopInfCost_def (f : X → U → X) (ℓ : X → U → ℝ) (μ : X → U) (x : X) :
    closedLoopInfCost f ℓ μ x =
      ∑' k : ℕ, ENNReal.ofReal (ℓ (closedLoopState f μ x k) (μ (closedLoopState f μ x k))) := rfl

/-- `closedLoopInfCost` equals `infCost` along the realized feedback control sequence. -/
theorem closedLoopInfCost_eq_infCost (f : X → U → X) (ℓ : X → U → ℝ) (μ : X → U) (x : X) :
    closedLoopInfCost f ℓ μ x = infCost f ℓ x (closedLoopControl f μ x) := by
  unfold closedLoopInfCost infCost
  congr 1
  funext k
  rw [← closedLoopState_eq_openLoopState, closedLoopControl_apply]

/-- Every feasible control sequence upper-bounds `infOptValue`. -/
theorem infOptValue_le_infCost (f : X → U → X) (ℓ : X → U → ℝ) (x : X) (u : ℕ → U) :
    infOptValue f ℓ x ≤ infCost f ℓ x u :=
  iInf_le (infCost f ℓ x) u

/-- Every feedback law `μ` has infinite-horizon cost at least `V_∞(x)`. -/
theorem infOptValue_le_closedLoopInfCost (f : X → U → X) (ℓ : X → U → ℝ) (μ : X → U) (x : X) :
    infOptValue f ℓ x ≤ closedLoopInfCost f ℓ μ x := by
  rw [closedLoopInfCost_eq_infCost]
  exact infOptValue_le_infCost f ℓ x (closedLoopControl f μ x)

/-- Finite-horizon cost is bounded above by infinite-horizon cost. -/
theorem ofReal_finiteCost_le_infCost {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    (N : ℕ) (x : X) (u : ℕ → U) :
    ENNReal.ofReal (finiteCost f ℓ N x u) ≤ infCost f ℓ x u := by
  unfold finiteCost infCost
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hℓ _ _)]
  exact sum_le_tsum (Finset.range N)

/-- Finite-horizon optimal value `V_N(x)` is bounded above by `V_∞(x)`. -/
theorem ofReal_optValue_le_infOptValue {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    (N : ℕ) (x : X) :
    ENNReal.ofReal (optValue f ℓ N x) ≤ infOptValue f ℓ x := by
  refine le_iInf fun u ↦ le_trans ?_ (ofReal_finiteCost_le_infCost hℓ N x u)
  exact ENNReal.ofReal_le_ofReal (optValue_le_finiteCost hℓ N x u)

/-- Splitting an infinite-horizon cost at step `m` into prefix finite cost plus shifted tail. -/
theorem infCost_split {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    (m : ℕ) (x : X) (u : ℕ → U) :
    infCost f ℓ x u =
      ENNReal.ofReal (finiteCost f ℓ m x u) +
        infCost f ℓ (openLoopState f x u m) (fun k ↦ u (m + k)) := by
  unfold infCost finiteCost
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hℓ _ _)]
  set g : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (ℓ (openLoopState f x u k) (u k))
  have hshift :
      (fun k : ℕ ↦ ENNReal.ofReal (ℓ (openLoopState f (openLoopState f x u m) (fun j ↦ u (m + j)) k)
        (u (m + k)))) = fun k ↦ g (m + k) := by
    funext k
    simp [g, openLoopState_add]
  rw [hshift, ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun N ↦ le_iSup_of_le N ?_
    rw [← Finset.sum_range_add]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N m))
  · refine iSup_le fun N ↦ le_iSup_of_le (m + N) ?_
    rw [Finset.sum_range_add]

/-- When `closedLoopInfCost f ℓ μ x ≠ ⊤`, the real stage-cost series is summable and its `tsum`
equals `(closedLoopInfCost f ℓ μ x).toReal`. -/
theorem summable_and_toReal_closedLoopInfCost {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {μ : X → U} {x : X}
    (hfin : closedLoopInfCost f ℓ μ x ≠ ⊤) :
    Summable (fun k ↦ ℓ (closedLoopState f μ x k) (μ (closedLoopState f μ x k))) ∧
      (closedLoopInfCost f ℓ μ x).toReal =
        ∑' k : ℕ, ℓ (closedLoopState f μ x k) (μ (closedLoopState f μ x k)) := by
  have hne : ∑' k : ℕ, ENNReal.ofReal (ℓ (closedLoopState f μ x k) (μ (closedLoopState f μ x k))) ≠
      ⊤ := hfin
  have hsum : Summable (fun k ↦ ℓ (closedLoopState f μ x k) (μ (closedLoopState f μ x k))) :=
    ENNReal.summable_toReal hne |>.congr fun k ↦ ENNReal.toReal_ofReal (hℓ _ _)
  refine ⟨hsum, ?_⟩
  unfold closedLoopInfCost
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k ↦ ENNReal.toReal_ofReal (hℓ _ _)

end InfiniteHorizon

section DMBDefinitions

variable {X U : Type*}

/-- Blocked prefix control sequence `k ↦ u_tilde (N - N_B + k)` used for the first `N_B` steps
of the MPC-DMB problem (eq. (6d) of the paper). -/
def blockedPrefix (N N_B : ℕ) (u_tilde : ℕ → U) (k : ℕ) : U :=
  u_tilde (N - N_B + k)

/-- Definitional identity for `blockedPrefix`. -/
theorem blockedPrefix_def (N N_B : ℕ) (u_tilde : ℕ → U) :
    blockedPrefix N N_B u_tilde = fun k ↦ u_tilde (N - N_B + k) := rfl

/-- Pointwise evaluation of `blockedPrefix`. -/
@[simp]
lemma blockedPrefix_apply (N N_B : ℕ) (u_tilde : ℕ → U) (k : ℕ) :
    blockedPrefix N N_B u_tilde k = u_tilde (N - N_B + k) := rfl

/-- Predicate stating that control sequence `u` satisfies the dynamic move-blocking constraint
`u(k) = u_tilde(N - N_B + k)` for `k = 0, ..., N_B - 1` (eq. (6d) of the paper). -/
def IsBlockedControl (N N_B : ℕ) (u_tilde : ℕ → U) (u : ℕ → U) : Prop :=
  ∀ k < N_B, u k = u_tilde (N - N_B + k)

/-- Definitional unfolding of `IsBlockedControl`. -/
theorem isBlockedControl_def (N N_B : ℕ) (u_tilde u : ℕ → U) :
    IsBlockedControl N N_B u_tilde u ↔ ∀ k < N_B, u k = u_tilde (N - N_B + k) := Iff.rfl

/-- Concatenation of a prefix control sequence `w` (for `k < N_B`) with a suffix sequence `v`
(for `k ≥ N_B`, shifted by `N_B`). -/
def concatControl (N_B : ℕ) (w v : ℕ → U) (k : ℕ) : U :=
  if k < N_B then w k else v (k - N_B)

/-- Definitional identity for `concatControl`. -/
theorem concatControl_def (N_B : ℕ) (w v : ℕ → U) :
    concatControl N_B w v = fun k ↦ if k < N_B then w k else v (k - N_B) := rfl

/-- Prefix evaluation of `concatControl`. -/
@[simp]
lemma concatControl_of_lt {N_B : ℕ} {w v : ℕ → U} {k : ℕ} (hk : k < N_B) :
    concatControl N_B w v k = w k := by
  simp [concatControl, hk]

/-- Suffix evaluation of `concatControl`. -/
@[simp]
lemma concatControl_add (N_B : ℕ) (w v : ℕ → U) (j : ℕ) :
    concatControl N_B w v (N_B + j) = v j := by
  simp [concatControl]

/-- `concatControl N_B (blockedPrefix N N_B u_tilde) v` satisfies `IsBlockedControl`. -/
theorem isBlockedControl_concatControl (N N_B : ℕ) (u_tilde v : ℕ → U) :
    IsBlockedControl N N_B u_tilde (concatControl N_B (blockedPrefix N N_B u_tilde) v) := by
  intro k hk
  simp [concatControl_of_lt hk]

/-- `N_B`-step ahead predicted state `x_{N_B} = x(t + N_B)` starting from `x` under the blocked
controls `u_tilde(N - N_B), ..., u_tilde(N - 1)` (eq. (9) of the paper). -/
def predictedState (f : X → U → X) (N N_B : ℕ) (u_tilde : ℕ → U) (x : X) : X :=
  openLoopState f x (blockedPrefix N N_B u_tilde) N_B

/-- Definitional identity for `predictedState`. -/
theorem predictedState_def (f : X → U → X) (N N_B : ℕ) (u_tilde : ℕ → U) (x : X) :
    predictedState f N N_B u_tilde x =
      openLoopState f x (blockedPrefix N N_B u_tilde) N_B := rfl

/-- Cumulative running cost `δ(x) = ∑_{k=0}^{N_B-1} ℓ(x_{u_tilde}(k), u_tilde(N - N_B + k))`
incurred during the `N_B` blocked steps (eq. (12c) of the paper). -/
def blockedCost (f : X → U → X) (ℓ : X → U → ℝ) (N N_B : ℕ) (u_tilde : ℕ → U) (x : X) : ℝ :=
  finiteCost f ℓ N_B x (blockedPrefix N N_B u_tilde)

/-- Definitional identity for `blockedCost`. -/
theorem blockedCost_def (f : X → U → X) (ℓ : X → U → ℝ) (N N_B : ℕ) (u_tilde : ℕ → U) (x : X) :
    blockedCost f ℓ N N_B u_tilde x =
      finiteCost f ℓ N_B x (blockedPrefix N N_B u_tilde) := rfl

/-- Nonnegativity of `blockedCost`. -/
theorem blockedCost_nonneg {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    (N N_B : ℕ) (u_tilde : ℕ → U) (x : X) :
    0 ≤ blockedCost f ℓ N N_B u_tilde x :=
  finiteCost_nonneg hℓ N_B x (blockedPrefix N N_B u_tilde)

/-- Finite-horizon optimal value function `V_N^{DMB}(x) = δ(x) + V_{N - N_B}(x_{N_B})` of the
MPC-DMB problem (eq. (12a) of the paper). -/
noncomputable def dmbOptValue (f : X → U → X) (ℓ : X → U → ℝ) (N N_B : ℕ)
    (u_tilde : ℕ → U) (x : X) : ℝ :=
  blockedCost f ℓ N N_B u_tilde x +
    optValue f ℓ (N - N_B) (predictedState f N N_B u_tilde x)

/-- Definitional identity for `dmbOptValue`. -/
theorem dmbOptValue_def (f : X → U → X) (ℓ : X → U → ℝ) (N N_B : ℕ)
    (u_tilde : ℕ → U) (x : X) :
    dmbOptValue f ℓ N N_B u_tilde x =
      blockedCost f ℓ N N_B u_tilde x +
        optValue f ℓ (N - N_B) (predictedState f N N_B u_tilde x) := rfl

/-- Infinite-horizon cost `V_∞^{μ_N^{DMB}}(x) = δ(x) + V_∞^{μ_red}(x_{N_B})` of the MPC-DMB
strategy in `ℝ≥0∞` (eq. (20b) of the paper), where `μ_red` is the reduced-horizon feedback law
applied from step `N_B` onward. -/
noncomputable def dmbInfCost (f : X → U → X) (ℓ : X → U → ℝ) (N N_B : ℕ)
    (u_tilde : ℕ → U) (μ_red : X → U) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (blockedCost f ℓ N N_B u_tilde x) +
    closedLoopInfCost f ℓ μ_red (predictedState f N N_B u_tilde x)

/-- Definitional identity for `dmbInfCost`. -/
theorem dmbInfCost_def (f : X → U → X) (ℓ : X → U → ℝ) (N N_B : ℕ)
    (u_tilde : ℕ → U) (μ_red : X → U) (x : X) :
    dmbInfCost f ℓ N N_B u_tilde μ_red x =
      ENNReal.ofReal (blockedCost f ℓ N N_B u_tilde x) +
        closedLoopInfCost f ℓ μ_red (predictedState f N N_B u_tilde x) := rfl

/-- Realized infinite-horizon control sequence of the MPC-DMB strategy: apply the blocked prefix
for `k < N_B`, then follow `μ_red` in closed loop from `x_{N_B}`. -/
def dmbControlSeq (f : X → U → X) (N N_B : ℕ) (u_tilde : ℕ → U) (μ_red : X → U) (x : X) :
    ℕ → U :=
  concatControl N_B (blockedPrefix N N_B u_tilde)
    (closedLoopControl f μ_red (predictedState f N N_B u_tilde x))

/-- Definitional identity for `dmbControlSeq`. -/
theorem dmbControlSeq_def (f : X → U → X) (N N_B : ℕ) (u_tilde : ℕ → U) (μ_red : X → U) (x : X) :
    dmbControlSeq f N N_B u_tilde μ_red x =
      concatControl N_B (blockedPrefix N N_B u_tilde)
        (closedLoopControl f μ_red (predictedState f N N_B u_tilde x)) := rfl

/-- The infinite-horizon cost of `dmbControlSeq` equals `dmbInfCost`. -/
theorem infCost_dmbControlSeq_eq_dmbInfCost {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) (N N_B : ℕ) (u_tilde : ℕ → U) (μ_red : X → U) (x : X) :
    infCost f ℓ x (dmbControlSeq f N N_B u_tilde μ_red x) =
      dmbInfCost f ℓ N N_B u_tilde μ_red x := by
  rw [infCost_split hℓ N_B]
  unfold dmbInfCost blockedCost dmbControlSeq
  set xNB := predictedState f N N_B u_tilde x
  have hpre : finiteCost f ℓ N_B x
      (concatControl N_B (blockedPrefix N N_B u_tilde) (closedLoopControl f μ_red xNB)) =
      finiteCost f ℓ N_B x (blockedPrefix N N_B u_tilde) :=
    finiteCost_congr_control fun k hk ↦ concatControl_of_lt hk
  have hst : openLoopState f x
      (concatControl N_B (blockedPrefix N N_B u_tilde) (closedLoopControl f μ_red xNB)) N_B =
      xNB :=
    openLoopState_congr_control fun k hk ↦ concatControl_of_lt hk
  have hsuf : (fun k ↦ concatControl N_B (blockedPrefix N N_B u_tilde)
      (closedLoopControl f μ_red xNB) (N_B + k)) = closedLoopControl f μ_red xNB := by
    funext k
    exact concatControl_add _ _ _ k
  rw [hpre, hst, hsuf, ← closedLoopInfCost_eq_infCost]

/-- Assumption 1 of the paper (Grüne & Rantzer 2008, eqs. (29)–(30)) for horizon `M`, feedback
family `μ`, and growth constant `γ > 0`:
1. `V_2(x) ≤ (γ + 1) V_1(x)` for all `x ∈ X`;
2. `V_k(x) ≤ (γ + 1) ℓ(x, μ_k(x))` for all `2 ≤ k ≤ M` and all `x ∈ X`. -/
def GruneValueBound (f : X → U → X) (ℓ : X → U → ℝ) (M : ℕ) (μ : ℕ → X → U) (γ : ℝ) : Prop :=
  (∀ x : X, optValue f ℓ 2 x ≤ (γ + 1) * optValue f ℓ 1 x) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ M → ∀ x : X, optValue f ℓ k x ≤ (γ + 1) * ℓ x (μ k x))

/-- Definitional unfolding of `GruneValueBound`. -/
theorem gruneValueBound_def (f : X → U → X) (ℓ : X → U → ℝ) (M : ℕ) (μ : ℕ → X → U) (γ : ℝ) :
    GruneValueBound f ℓ M μ γ ↔
      (∀ x : X, optValue f ℓ 2 x ≤ (γ + 1) * optValue f ℓ 1 x) ∧
        (∀ k : ℕ, 2 ≤ k → k ≤ M → ∀ x : X, optValue f ℓ k x ≤ (γ + 1) * ℓ x (μ k x)) := Iff.rfl

/-- Paper's shrinking factor `η(γ, M) = (γ + 1)^{M - 2} / ((γ + 1)^{M - 2} + γ^M)` from
Proposition 2 (eq. (32)). -/
noncomputable def etaPaper (γ : ℝ) (M : ℕ) : ℝ :=
  (γ + 1) ^ (M - 2) / ((γ + 1) ^ (M - 2) + γ ^ M)

/-- Definitional identity for `etaPaper`. -/
theorem etaPaper_def (γ : ℝ) (M : ℕ) :
    etaPaper γ M = (γ + 1) ^ (M - 2) / ((γ + 1) ^ (M - 2) + γ ^ M) := rfl

/-- Sharp Grüne–Rantzer shrinking factor
`η_sharp(γ, M) = (γ + 1)^{M - 2} / ((γ + 1)^{M - 2} + γ^{M - 1})` valid for all `γ > 0`
and `M ≥ 2`. -/
noncomputable def etaSharp (γ : ℝ) (M : ℕ) : ℝ :=
  (γ + 1) ^ (M - 2) / ((γ + 1) ^ (M - 2) + γ ^ (M - 1))

/-- Definitional identity for `etaSharp`. -/
theorem etaSharp_def (γ : ℝ) (M : ℕ) :
    etaSharp γ M = (γ + 1) ^ (M - 2) / ((γ + 1) ^ (M - 2) + γ ^ (M - 1)) := rfl

/-- Suboptimality factor `α(γ, M) = 1 - γ^M / (γ + 1)^{M - 2}` from Theorem 1 (eq. (37)). -/
noncomputable def alphaBound (γ : ℝ) (M : ℕ) : ℝ :=
  1 - γ ^ M / (γ + 1) ^ (M - 2)

/-- Definitional identity for `alphaBound`. -/
theorem alphaBound_def (γ : ℝ) (M : ℕ) :
    alphaBound γ M = 1 - γ ^ M / (γ + 1) ^ (M - 2) := rfl

/-- Performance inflation factor
`υ(γ, M) = (γ + 1)^{M - 2} / ((γ + 1)^{M - 2} - γ^M)` from Theorems 1 and 2. -/
noncomputable def upsilonBound (γ : ℝ) (M : ℕ) : ℝ :=
  (γ + 1) ^ (M - 2) / ((γ + 1) ^ (M - 2) - γ ^ M)

/-- Definitional identity for `upsilonBound`. -/
theorem upsilonBound_def (γ : ℝ) (M : ℕ) :
    upsilonBound γ M = (γ + 1) ^ (M - 2) / ((γ + 1) ^ (M - 2) - γ ^ M) := rfl

end DMBDefinitions

end Papers.arxiv_2308_07854
