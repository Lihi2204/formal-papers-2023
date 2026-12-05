module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Dai, Claudio De Persis, Nima
   Monshizadeh, Pietro Tesi, "Data-driven control of nonlinear systems from input-output data",
   arXiv:2309.09208 (v1), https://arxiv.org/abs/2309.09208v1, DOI:
   https://doi.org/10.1109/CDC49753.2023.10384071. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09208.StabilizationSDP
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dynamic Output-Feedback Convergence (Section IV) and Pendulum Dictionary (Section V)

This module formalizes Section IV (`\label{sec:convergence-true-state}`, lines 1011–1080) and
Section V (Numerical example, lines 1082–1116) of `arXiv:2309.09208v1`:

1. **Deadbeat observer and input integrator chain (`\label{chain-integrators-with-y}` and
   Remark 2)**:
   deadbeat convergence `deadbeat_observer_and_input_reconstruction` showing that
   $\eta(k) = y_{[k - N, k - 1]}$ and $\xi(k) = u_{[k - N, k - 1]}$ for all $k \ge k_0 + N$
   independently of $(\eta(k_0), \xi(k_0))$, and Remark 2
   (`deadbeat_observer_reconstructs_true_state`) proving that $\psi(\eta(k), \xi(k)) = x(k)$ for
   all $k \ge k_0 + N$.
2. **Time-varying dynamic output-feedback controller and Proposition 2**:
   the two-phase control law `timeVaryingOutputFeedbackControl` (equation `(25)`), open-loop
   neighborhood existence `exists_nhds_origin_observabilityMap_mem_lyapunovSublevelSet` (first
   paragraph of the proof of Proposition 2, line 1051), deadbeat handoff at $k = k_0 + N$
   (`IsTimeVaryingClosedLoopTrajectory.handoff_at_add_N`), and asymptotic convergence of the true
   plant state $x(k)$ and controller states $(\eta(k), \xi(k))$ to the origin
   (`prop_approx_cancell_via_output_feedback`,
   `prop_approx_cancell_via_output_feedback_of_sublevel_mapsTo`).
3. **Section V Discretized Pendulum Dictionary Verification**:
   the nonlinear dictionary block `pendulumDictionaryQ`
   ($Q(w, \xi) = [\sin w_1 - w_1, \xi_1 \cos w_1 - \xi_1]^\top$), true coefficient vector
   `pendulumTrueAlpha`, verification of Assumption 2 (`pendulum_isDictionarySpanOn`) and condition
   `(19)` (`pendulum_hasVanishingNonlinearityAtOrigin`), and the reported SDP feedback gain
   `pendulumNumericalGain` (equation `(26)` `\label{kappa.example}`).

## Main declarations

- `Papers.arxiv_2309_09208.deadbeat_observer_and_input_reconstruction`,
  `Papers.arxiv_2309_09208.deadbeat_observer_reconstructs_true_state`.
- `Papers.arxiv_2309_09208.timeVaryingOutputFeedbackControl`,
  `Papers.arxiv_2309_09208.IsTimeVaryingClosedLoopTrajectory`,
  `Papers.arxiv_2309_09208.exists_nhds_origin_observabilityMap_mem_lyapunovSublevelSet`,
  `Papers.arxiv_2309_09208.IsTimeVaryingClosedLoopTrajectory.handoff_at_add_N`,
  `Papers.arxiv_2309_09208.prop_approx_cancell_via_output_feedback`,
  `Papers.arxiv_2309_09208.prop_approx_cancell_via_output_feedback_of_sublevel_mapsTo`.
- `Papers.arxiv_2309_09208.pendulumDictionaryQ`,
  `Papers.arxiv_2309_09208.pendulumTrueAlpha`,
  `Papers.arxiv_2309_09208.pendulum_isDictionarySpanOn`,
  `Papers.arxiv_2309_09208.pendulum_hasVanishingNonlinearityAtOrigin`,
  `Papers.arxiv_2309_09208.pendulumNumericalGain`,
  `Papers.arxiv_2309_09208.pendulum_joint_assumptions_verified`,
  `Papers.arxiv_2309_09208.exists_nonvacuous_nonlinear_dataDriven_stabilization`.

## Source correspondence

- `root_31-03-2023.tex` (`arXiv:2309.09208v1`, Sections IV and V):
  - `\label{chain-integrators-with-y}` (lines 1015–1020) and Remark 2 (lines 1025–1027):
    `deadbeat_observer_and_input_reconstruction`, `deadbeat_observer_reconstructs_true_state`.
  - `\label{prop:approx-cancell-via-output-feedback}`, `\label{u-tv}` (lines 1033–1065):
    `timeVaryingOutputFeedbackControl`, `IsTimeVaryingClosedLoopTrajectory`,
    `exists_nhds_origin_observabilityMap_mem_lyapunovSublevelSet`,
    `IsTimeVaryingClosedLoopTrajectory.handoff_at_add_N`,
    `prop_approx_cancell_via_output_feedback`,
    `prop_approx_cancell_via_output_feedback_of_sublevel_mapsTo`.
  - Section V and `\label{kappa.example}` (lines 1082–1116):
    `pendulumDictionaryQ`, `pendulumTrueAlpha`, `pendulum_isDictionarySpanOn`,
    `pendulum_hasVanishingNonlinearityAtOrigin`, `pendulumNumericalGain`,
    `pendulum_joint_assumptions_verified`,
    `exists_nonvacuous_nonlinear_dataDriven_stabilization`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_09208

open Filter Matrix
open scoped Topology

/-! ### 1. Deadbeat Observer and True-State Reconstruction (Section IV, Remark 2) -/

/-- **Simultaneous deadbeat reconstruction of output and input windows** (Section IV,
lines 1015–1020): for any $k_0 \in \mathbb{Z}$ and arbitrary initial conditions
$\eta(k_0), \xi(k_0) \in \mathbb{R}^N$, the observer $\eta^+ = A_c \eta + B_c y$ (equation `(24)`)
and input chain $\xi^+ = A_c \xi + B_c u$ (equation `(20)`) satisfy
$\eta(k) = y_{[k - N, k - 1]}$ and $\xi(k) = u_{[k - N, k - 1]}$ for all $k \ge k_0 + N$. -/
theorem deadbeat_observer_and_input_reconstruction {N : ℕ}
    {η ξ : ℤ → (Fin N → ℝ)} {u y : ℤ → ℝ} {k₀ : ℤ}
    (hη : IsIntegratorChainTrajectory N η y k₀)
    (hξ : IsIntegratorChainTrajectory N ξ u k₀) :
    ∀ k ≥ k₀ + (N : ℤ),
      η k = windowVec y (k - (N : ℤ)) N ∧
        ξ k = windowVec u (k - (N : ℤ)) N := fun k hk ↦
  ⟨hη.eq_windowVec_of_ge_add k hk, hξ.eq_windowVec_of_ge_add k hk⟩

/-- **Remark 2 (Deadbeat observer true-state reconstruction, lines 1025–1027)**:
under Assumption 1, along any trajectory $(x, u, y)$ of `(1)` with $x(k - N) \in \mathcal{X}$ and
$u_{[k - N, k - 1]} \in \mathcal{U}^N$ for $k \ge k_0 + N$, the deadbeat observer `(24)` and input
chain `(20)` reconstruct the internal state via $\psi(\eta(k), \xi(k)) = x(k)$ for all
$k \ge k_0 + N$, independently of $(\eta(k_0), \xi(k_0))$. -/
theorem deadbeat_observer_reconstructs_true_state {n N : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N)
    {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ}
    (htraj : IsSystemTrajectory f h x u y)
    {η ξ : ℤ → (Fin N → ℝ)} {k₀ : ℤ}
    (hη : IsIntegratorChainTrajectory N η y k₀)
    (hξ : IsIntegratorChainTrajectory N ξ u k₀)
    (hx_mem : ∀ k ≥ k₀ + (N : ℤ), x (k - (N : ℤ)) ∈ 𝒳)
    (hu_mem : ∀ k ≥ k₀ + (N : ℤ), ∀ i : Fin N, windowVec u (k - (N : ℤ)) N i ∈ 𝒰) :
    ∀ k ≥ k₀ + (N : ℤ),
      auxStateMap f h 𝒳 N (η k) (ξ k) = x k ∧
        auxOutputMap f h 𝒳 N (η k) (ξ k) = y k := by
  intro k hk
  have hηk := hη.eq_windowVec_of_ge_add k hk
  have hξk := hξ.eq_windowVec_of_ge_add k hk
  have hobs := htraj.windowVec_output_eq_observabilityMap k N
  have hinv : observabilityLeftInv f h 𝒳 N (windowVec y (k - (N : ℤ)) N)
      (initVec (windowVec u (k - (N : ℤ)) N)) = x (k - (N : ℤ)) := by
    rw [hobs, initVec_windowVec]
    exact huo.observabilityLeftInv_eq (hx_mem k hk) fun i ↦
      hu_mem k hk ⟨i.1, by omega⟩
  have hstate : auxStateMap f h 𝒳 N (η k) (ξ k) = x k := by
    rw [hηk, hξk, auxStateMap_def, hinv, ← htraj.state_eq_iteratedTransition k N]
  refine ⟨hstate, ?_⟩
  rw [auxOutputMap_def, hstate, (htraj k).2]

/-! ### 2. Time-Varying Dynamic Output-Feedback Controller and Proposition 2 -/

/-- Two-phase time-varying output-feedback control law `(25)` (`\label{u-tv}`, lines 1039–1046):
$u(k) = v_{k - k_0}$ during the initial $N$-step open-loop horizon $k_0 \le k \le k_0 + N - 1$,
and $u(k) = \kappa Z(\eta(k), \xi(k))$ for $k \ge k_0 + N$. -/
def timeVaryingOutputFeedbackControl {N m : ℕ}
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ)
    (k₀ : ℤ) (v : Fin N → ℝ)
    (η ξ : ℤ → (Fin N → ℝ)) (k : ℤ) : ℝ :=
  if hk : k₀ ≤ k ∧ k < k₀ + (N : ℤ) then
    v ⟨(k - k₀).toNat, by omega⟩
  else
    feedbackControl Q κ (η k) (ξ k)

/-- Definitional unfolding of `timeVaryingOutputFeedbackControl`. -/
theorem timeVaryingOutputFeedbackControl_def {N m : ℕ}
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ)
    (k₀ : ℤ) (v : Fin N → ℝ)
    (η ξ : ℤ → (Fin N → ℝ)) (k : ℤ) :
    timeVaryingOutputFeedbackControl Q κ k₀ v η ξ k =
      if hk : k₀ ≤ k ∧ k < k₀ + (N : ℤ) then
        v ⟨(k - k₀).toNat, by omega⟩
      else
        feedbackControl Q κ (η k) (ξ k) := rfl

/-- During the initial $N$ steps $k_0 \le k < k_0 + N$, the control input is
$u(k) = v_{k - k_0}$. -/
theorem timeVaryingOutputFeedbackControl_of_lt {N m : ℕ}
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ)
    (k₀ : ℤ) (v : Fin N → ℝ)
    (η ξ : ℤ → (Fin N → ℝ)) {k : ℤ}
    (hk₀ : k₀ ≤ k) (hkN : k < k₀ + (N : ℤ)) :
    timeVaryingOutputFeedbackControl Q κ k₀ v η ξ k =
      v ⟨(k - k₀).toNat, by omega⟩ :=
  dite_eq_left ⟨hk₀, hkN⟩

/-- From time $k \ge k_0 + N$ onward, the control input is the feedback law
$u(k) = \kappa Z(\eta(k), \xi(k))$. -/
theorem timeVaryingOutputFeedbackControl_of_ge {N m : ℕ}
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ)
    (k₀ : ℤ) (v : Fin N → ℝ)
    (η ξ : ℤ → (Fin N → ℝ)) {k : ℤ}
    (hk : k₀ + (N : ℤ) ≤ k) :
    timeVaryingOutputFeedbackControl Q κ k₀ v η ξ k =
      feedbackControl Q κ (η k) (ξ k) := by
  have hnot : ¬ (k₀ ≤ k ∧ k < k₀ + (N : ℤ)) := by omega
  exact dite_eq_right hnot

/-- Predicate stating that $(x, u, y, \xi, \eta)$ is a closed-loop solution of plant `(1)` coupled
with the dynamic output-feedback controller `(20)`, `(24)`, `(25)` starting at time $k_0$ from
$(x_0, \xi_0, \eta_0)$ with open-loop sequence $v \in \mathbb{R}^N$. -/
def IsTimeVaryingClosedLoopTrajectory {n N m : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ)
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ)
    (k₀ : ℤ) (x₀ : Fin n → ℝ) (ξ₀ η₀ v : Fin N → ℝ)
    (x : ℤ → (Fin n → ℝ)) (u y : ℤ → ℝ) (ξ η : ℤ → (Fin N → ℝ)) : Prop :=
  x k₀ = x₀ ∧ ξ k₀ = ξ₀ ∧ η k₀ = η₀ ∧
    IsSystemTrajectory f h x u y ∧
    IsIntegratorChainTrajectory N ξ u k₀ ∧
    IsIntegratorChainTrajectory N η y k₀ ∧
    ∀ k ≥ k₀, u k = timeVaryingOutputFeedbackControl Q κ k₀ v η ξ k

/-- Definitional unfolding of `IsTimeVaryingClosedLoopTrajectory`. -/
theorem isTimeVaryingClosedLoopTrajectory_def {n N m : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ)
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ)
    (k₀ : ℤ) (x₀ : Fin n → ℝ) (ξ₀ η₀ v : Fin N → ℝ)
    (x : ℤ → (Fin n → ℝ)) (u y : ℤ → ℝ) (ξ η : ℤ → (Fin N → ℝ)) :
    IsTimeVaryingClosedLoopTrajectory f h Q κ k₀ x₀ ξ₀ η₀ v x u y ξ η =
      (x k₀ = x₀ ∧ ξ k₀ = ξ₀ ∧ η k₀ = η₀ ∧
        IsSystemTrajectory f h x u y ∧
        IsIntegratorChainTrajectory N ξ u k₀ ∧
        IsIntegratorChainTrajectory N η y k₀ ∧
        ∀ k ≥ k₀, u k = timeVaryingOutputFeedbackControl Q κ k₀ v η ξ k) := rfl

/-- **Neighborhood existence at the origin** (first paragraph of Proof of Proposition 2,
line 1051): since $f, h$ are continuous with $f(0, 0) = 0$ and $h(0) = 0$, $\Phi_N$ is continuous
and vanishes at $(0, 0)$, so for every $\gamma > 0$ there exists a neighborhood of
$(x, v) = (0, 0)$ mapped into $\mathcal{R}_\gamma$ by
$(x, v) \mapsto (\Phi_N(x, v_{[0, N - 2]}), v)$. -/
theorem exists_nhds_origin_observabilityMap_mem_lyapunovSublevelSet {n N : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    (hf : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2))
    (hh : Continuous h)
    (hf0 : f 0 0 = 0) (hh0 : h 0 = 0)
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ p : (Fin n → ℝ) × (Fin N → ℝ) in 𝓝 (0, 0),
      Sum.elim (observabilityMap f h N p.1 (initVec p.2)) p.2 ∈
        lyapunovSublevelSet P₁ γ := by
  have hobs_cont : Continuous (fun p : (Fin n → ℝ) × (Fin N → ℝ) ↦
      observabilityMap f h N p.1 (initVec p.2)) :=
    (continuous_observabilityMap hf hh N).comp
      (continuous_prodMk.mpr ⟨continuous_fst, (continuous_initVec N).comp continuous_snd⟩)
  have hsum_cont : Continuous (fun p : (Fin n → ℝ) × (Fin N → ℝ) ↦
      Sum.elim (observabilityMap f h N p.1 (initVec p.2)) p.2) := by
    refine continuous_pi fun idx ↦ ?_
    rcases idx with i | i
    · exact (continuous_apply i).comp hobs_cont
    · exact (continuous_apply i).comp continuous_snd
  have hV_cont : Continuous (fun p : (Fin n → ℝ) × (Fin N → ℝ) ↦
      sdpLyapunovV P₁ (Sum.elim (observabilityMap f h N p.1 (initVec p.2)) p.2)) :=
    (continuous_sdpLyapunovV P₁).comp hsum_cont
  have hV_zero : sdpLyapunovV P₁
      (Sum.elim (observabilityMap f h N (0 : Fin n → ℝ) (initVec (0 : Fin N → ℝ))) 0) = 0 := by
    rw [initVec_zero, observabilityMap_zero hf0 hh0]
    have h0 : Sum.elim (0 : Fin N → ℝ) (0 : Fin N → ℝ) = 0 := by
      ext idx; rcases idx with i | i <;> rfl
    rw [h0, sdpLyapunovV_zero]
  have hlim := hV_cont.tendsto ((0 : Fin n → ℝ), (0 : Fin N → ℝ))
  rw [hV_zero] at hlim
  exact hlim (Iic_mem_nhds hγ)

/-- **Deadbeat handoff at $k = k_0 + N$** (Proof of Proposition 2, lines 1053–1056):
along any trajectory of the time-varying closed-loop system, the initial $N$-step input window is
$u_{[k_0, k_0 + N - 1]} = v$, the output window is
$y_{[k_0, k_0 + N - 1]} = \Phi_N(x_0, v_{[0, N - 2]})$, and at time $k = k_0 + N$ the controller
states satisfy $\eta(k_0 + N) = \Phi_N(x_0, v_{[0, N - 2]})$ and $\xi(k_0 + N) = v$. -/
theorem IsTimeVaryingClosedLoopTrajectory.handoff_at_add_N {n N m : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    {k₀ : ℤ} {x₀ : Fin n → ℝ} {ξ₀ η₀ v : Fin N → ℝ}
    {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ} {ξ η : ℤ → (Fin N → ℝ)}
    (hcl : IsTimeVaryingClosedLoopTrajectory f h Q κ k₀ x₀ ξ₀ η₀ v x u y ξ η) :
    windowVec u k₀ N = v ∧
      windowVec y k₀ N = observabilityMap f h N x₀ (initVec v) ∧
      η (k₀ + (N : ℤ)) = observabilityMap f h N x₀ (initVec v) ∧
      ξ (k₀ + (N : ℤ)) = v := by
  obtain ⟨hx0, _, _, htraj, hξ, hη, hu_tv⟩ := hcl
  have hu_win : windowVec u k₀ N = v := by
    ext i
    rw [windowVec_apply, hu_tv (k₀ + (i.1 : ℤ)) (by omega),
      timeVaryingOutputFeedbackControl_of_lt _ _ _ _ _ _ (by omega) (by omega)]
    congr 1
    ext
    dsimp
    omega
  have hy_win : windowVec y k₀ N = observabilityMap f h N x₀ (initVec v) := by
    have hobs := htraj.windowVec_output_eq_observabilityMap (k₀ + (N : ℤ)) N
    rw [add_sub_cancel_right] at hobs
    rw [hobs, hx0, ← initVec_windowVec, hu_win]
  have hη_N : η (k₀ + (N : ℤ)) = observabilityMap f h N x₀ (initVec v) := by
    have h1 := hη.eq_windowVec_of_ge_add (k₀ + (N : ℤ)) (le_refl _)
    rwa [add_sub_cancel_right, hy_win] at h1
  have hξ_N : ξ (k₀ + (N : ℤ)) = v := by
    have h1 := hξ.eq_windowVec_of_ge_add (k₀ + (N : ℤ)) (le_refl _)
    rwa [add_sub_cancel_right, hu_win] at h1
  exact ⟨hu_win, hy_win, hη_N, hξ_N⟩

/-- **Proposition 2 (`\label{prop:approx-cancell-via-output-feedback}`, lines 1033–1059)**:
under Assumptions 1, 2, 3, SDP feasibility `(18)`, condition `(19)`, and standing continuity/origin
conditions on $f, h$, for any $(x_0, \xi_0, \eta_0) \in \mathcal{X} \times \mathbb{R}^N \times
\mathbb{R}^N$ and $v \in \mathcal{U}^N$ with
$(\Phi_N(x_0, v_{[0, N - 2]}), v) \in \mathcal{R}_\gamma$
(where $\mathcal{R}_\gamma \subseteq \mathcal{V} \cup \{0\}$ and
$\mathcal{R}_\gamma \subseteq \Omega_{\mathcal{X}, \mathcal{U}}$), any closed-loop trajectory with
$x(k - N) \in \mathcal{X}$ for $k \ge k_0 + N$ satisfies:
1. $(\eta(k_0 + N + m), \xi(k_0 + N + m)) \in \mathcal{R}_\gamma$ for all $m \in \mathbb{N}$,
2. $\eta(k) \to 0$ and $\xi(k) \to 0$ as $k \to \infty$, and
3. $x(k) = \psi(\eta(k), \xi(k))$ for all $k \ge k_0 + N$ and $x(k) \to 0$ as $k \to \infty$. -/
theorem prop_approx_cancell_via_output_feedback {n N m T : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    (hf : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2))
    (hh : Continuous h)
    (hf0 : f 0 0 = 0) (hh0 : h 0 = 0)
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N)
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {α : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    (hdict : IsDictionarySpanOn f h 𝒳 𝒰 Q α)
    {x_data : ℤ → (Fin n → ℝ)} {u_data y_data : ℤ → ℝ}
    (htraj_data : IsSystemTrajectory f h x_data u_data y_data)
    (hx_data : ∀ j : Fin T, x_data (j.1 : ℤ) ∈ 𝒳)
    (hu_data : ∀ j : Fin T, ∀ i : Fin N, windowVec u_data (j.1 : ℤ) N i ∈ 𝒰)
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible (datasetY0 N T y_data) (datasetV0 N T u_data)
      (datasetY1 N T y_data) (datasetV1 N T u_data) (datasetQ0 T Q u_data y_data)
      P₁ Y_sdp G₂)
    (hQ0 : Q 0 0 = 0)
    {γ : ℝ}
    (hsub : lyapunovSublevelSet P₁ γ ⊆
      lyapunovDecreaseSet (datasetY1 N T y_data) (datasetV1 N T u_data) P₁ Y_sdp G₂ Q ∪ {0})
    (hdom_sub : ∀ z ∈ lyapunovSublevelSet P₁ γ,
      InExtendedDomain f h 𝒳 𝒰 N (z ∘ Sum.inl) (z ∘ Sum.inr))
    {k₀ : ℤ} {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ 𝒳) {ξ₀ η₀ v : Fin N → ℝ}
    (hv : ∀ i : Fin N, v i ∈ 𝒰)
    (hinit_roa : Sum.elim (observabilityMap f h N x₀ (initVec v)) v ∈ lyapunovSublevelSet P₁ γ)
    {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ} {ξ η : ℤ → (Fin N → ℝ)}
    (hcl : IsTimeVaryingClosedLoopTrajectory f h Q
      (sdpGain (datasetU0 N T u_data) P₁ Y_sdp G₂) k₀ x₀ ξ₀ η₀ v x u y ξ η)
    (hx_mem : ∀ k ≥ k₀ + (N : ℤ), x (k - (N : ℤ)) ∈ 𝒳) :
    (∀ k ≥ k₀ + (N : ℤ),
      Sum.elim (η k) (ξ k) ∈ lyapunovSublevelSet P₁ γ ∧
        x k = auxStateMap f h 𝒳 N (η k) (ξ k)) ∧
      Tendsto (fun k : ℕ ↦ η (k₀ + (N : ℤ) + (k : ℤ))) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ ξ (k₀ + (N : ℤ) + (k : ℤ))) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ x (k₀ + (N : ℤ) + (k : ℤ))) atTop (𝓝 0) := by
  let κ := sdpGain (datasetU0 N T u_data) P₁ Y_sdp G₂
  let g_act := actualExtendedClosedLoopStep f h 𝒳 Q κ
  let z₀ := Sum.elim (observabilityMap f h N x₀ (initVec v)) v
  obtain ⟨hinv_act, hroa_act⟩ :=
    corol1_actualClosedLoop_positiveInvariant_and_roa huo hdict htraj_data hx_data hu_data
      hsdp hQ0 hsub hdom_sub
  obtain ⟨hu_win, _, hη_N, hξ_N⟩ := hcl.handoff_at_add_N
  have ⟨hx0_eq, _, _, htraj, hξ, hη, hu_tv⟩ := hcl
  have horb : ∀ m : ℕ,
      let t := k₀ + (N : ℤ) + (m : ℤ)
      Sum.elim (η t) (ξ t) = g_act^[m] z₀ ∧
        Sum.elim (η t) (ξ t) ∈ lyapunovSublevelSet P₁ γ ∧
        x t = auxStateMap f h 𝒳 N (η t) (ξ t) := by
    intro m
    induction m with
    | zero =>
      dsimp only
      push_cast
      rw [add_zero]
      have hz0_eq : Sum.elim (η (k₀ + (N : ℤ))) (ξ (k₀ + (N : ℤ))) = z₀ := by
        rw [hη_N, hξ_N]
      have hobs := htraj.windowVec_output_eq_observabilityMap (k₀ + (N : ℤ)) N
      have hη_win := hη.eq_windowVec_of_ge_add (k₀ + (N : ℤ)) (le_refl _)
      have hξ_win := hξ.eq_windowVec_of_ge_add (k₀ + (N : ℤ)) (le_refl _)
      have hinv : observabilityLeftInv f h 𝒳 N (η (k₀ + (N : ℤ)))
          (initVec (ξ (k₀ + (N : ℤ)))) = x (k₀ + (N : ℤ) - (N : ℤ)) := by
        rw [hη_win, hξ_win, hobs, initVec_windowVec]
        exact huo.observabilityLeftInv_eq (by simpa [hx0_eq] using hx₀) fun i ↦ by
          rw [← initVec_windowVec, add_sub_cancel_right, hu_win]
          exact hv ⟨i.1, by omega⟩
      have hx_eq : x (k₀ + (N : ℤ)) =
          auxStateMap f h 𝒳 N (η (k₀ + (N : ℤ))) (ξ (k₀ + (N : ℤ))) := by
        rw [auxStateMap_def, hinv, hξ_win,
          ← htraj.state_eq_iteratedTransition (k₀ + (N : ℤ)) N]
      exact ⟨hz0_eq, hz0_eq.symm ▸ hinit_roa, hx_eq⟩
    | succ m ih =>
      let t := k₀ + (N : ℤ) + (m : ℤ)
      have ht_ge : k₀ + (N : ℤ) ≤ t := by omega
      have ht_ge0 : k₀ ≤ t := by omega
      have ht_succ : k₀ + (N : ℤ) + ((m + 1 : ℕ) : ℤ) = t + 1 := by push_cast; ring
      have hyt : y t = auxOutputMap f h 𝒳 N (η t) (ξ t) := by
        rw [(htraj t).2, ih.2.2, auxOutputMap_def]
      have hut : u t = feedbackControl Q κ (η t) (ξ t) := by
        rw [hu_tv t ht_ge0, timeVaryingOutputFeedbackControl_of_ge _ _ _ _ _ _ ht_ge]
      have hstep : Sum.elim (η (t + 1)) (ξ (t + 1)) = g_act (Sum.elim (η t) (ξ t)) := by
        rw [hη t ht_ge0, hξ t ht_ge0, hyt, hut]
        ext idx
        rcases idx with i | i <;>
          simp [g_act, actualExtendedClosedLoopStep_def, auxTransitionMap_def]
      have hiter_succ : Sum.elim (η (t + 1)) (ξ (t + 1)) = g_act^[m + 1] z₀ := by
        rw [hstep, ih.1, ← Function.iterate_succ_apply' g_act m z₀]
      have hmem_succ : Sum.elim (η (t + 1)) (ξ (t + 1)) ∈ lyapunovSublevelSet P₁ γ := by
        rw [hstep]
        exact hinv_act.2 _ ih.2.1
      have hdom_succ := hdom_sub _ hmem_succ
      have ht1_ge : k₀ + (N : ℤ) ≤ t + 1 := by omega
      have hη_win := hη.eq_windowVec_of_ge_add (t + 1) ht1_ge
      have hξ_win := hξ.eq_windowVec_of_ge_add (t + 1) ht1_ge
      have hobs := htraj.windowVec_output_eq_observabilityMap (t + 1) N
      have hinv : observabilityLeftInv f h 𝒳 N (η (t + 1)) (initVec (ξ (t + 1))) =
          x (t + 1 - (N : ℤ)) := by
        rw [hη_win, hξ_win, hobs, initVec_windowVec]
        exact huo.observabilityLeftInv_eq (hx_mem (t + 1) ht1_ge) fun i ↦ by
          rw [← initVec_windowVec, ← hξ_win]
          exact hdom_succ.1 ⟨i.1, by omega⟩
      have hx_succ : x (t + 1) = auxStateMap f h 𝒳 N (η (t + 1)) (ξ (t + 1)) := by
        rw [auxStateMap_def, hinv, hξ_win, ← htraj.state_eq_iteratedTransition (t + 1) N]
      dsimp only
      rw [ht_succ]
      exact ⟨hiter_succ, hmem_succ, hx_succ⟩
  have hmem_and_x : ∀ k ≥ k₀ + (N : ℤ),
      Sum.elim (η k) (ξ k) ∈ lyapunovSublevelSet P₁ γ ∧
        x k = auxStateMap f h 𝒳 N (η k) (ξ k) := by
    intro k hk
    have hk_eq : k = k₀ + (N : ℤ) + ((k - (k₀ + (N : ℤ))).toNat : ℤ) := by omega
    rw [hk_eq]
    have hm := horb (k - (k₀ + (N : ℤ))).toNat
    exact ⟨hm.2.1, hm.2.2⟩
  have hz_tendsto : Tendsto
      (fun m : ℕ ↦ Sum.elim (η (k₀ + (N : ℤ) + (m : ℤ))) (ξ (k₀ + (N : ℤ) + (m : ℤ))))
      atTop (𝓝 0) :=
    (mem_regionOfAttraction_iff.mp (hroa_act hinit_roa)).congr fun m ↦ (horb m).1.symm
  have hη_tendsto : Tendsto (fun m : ℕ ↦ η (k₀ + (N : ℤ) + (m : ℤ))) atTop (𝓝 0) := by
    have hproj : Continuous (fun z : Fin N ⊕ Fin N → ℝ ↦ z ∘ Sum.inl) :=
      continuous_pi fun i ↦ continuous_apply (Sum.inl i)
    exact (hproj.tendsto (0 : Fin N ⊕ Fin N → ℝ)).comp hz_tendsto
  have hξ_tendsto : Tendsto (fun m : ℕ ↦ ξ (k₀ + (N : ℤ) + (m : ℤ))) atTop (𝓝 0) := by
    have hproj : Continuous (fun z : Fin N ⊕ Fin N → ℝ ↦ z ∘ Sum.inr) :=
      continuous_pi fun i ↦ continuous_apply (Sum.inr i)
    exact (hproj.tendsto (0 : Fin N ⊕ Fin N → ℝ)).comp hz_tendsto
  have hx_tendsto : Tendsto (fun m : ℕ ↦ x (k₀ + (N : ℤ) + (m : ℤ))) atTop (𝓝 0) := by
    have hdom_ev : ∀ᶠ m : ℕ in atTop,
        ∃ z ∈ 𝒳, observabilityMap f h N z
          (initVec (ξ (k₀ + (N : ℤ) + (m : ℤ)))) = η (k₀ + (N : ℤ) + (m : ℤ)) :=
      Eventually.of_forall fun m ↦ (hdom_sub _ (horb m).2.1).2
    have hpsi_tendsto := huo.tendsto_auxStateMap_zero hf hh hf0 hh0 hdom_ev hη_tendsto hξ_tendsto
    exact hpsi_tendsto.congr fun m ↦ (horb m).2.2.symm
  exact ⟨hmem_and_x, hη_tendsto, hξ_tendsto, hx_tendsto⟩

/-- **Inductive domain invariance for Proposition 2**: if the initial open-loop rollout
$x(k_0 + j) = F^j(x_0, v_{[0, j - 1]}) \in \mathcal{X}$ for $0 \le j < N$ and the reconstructed
state $\psi(w, \xi) \in \mathcal{X}$ for all $(w, \xi) \in \mathcal{R}_\gamma$, then
$x(k - N) \in \mathcal{X}$ holds automatically for all $k \ge k_0 + N$, so the closed-loop
trajectory $(x(k), \eta(k), \xi(k))$ converges to the origin without any external trajectory
hypothesis. -/
theorem prop_approx_cancell_via_output_feedback_of_sublevel_mapsTo {n N m T : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    (hf : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2))
    (hh : Continuous h)
    (hf0 : f 0 0 = 0) (hh0 : h 0 = 0)
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N)
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {α : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    (hdict : IsDictionarySpanOn f h 𝒳 𝒰 Q α)
    {x_data : ℤ → (Fin n → ℝ)} {u_data y_data : ℤ → ℝ}
    (htraj_data : IsSystemTrajectory f h x_data u_data y_data)
    (hx_data : ∀ j : Fin T, x_data (j.1 : ℤ) ∈ 𝒳)
    (hu_data : ∀ j : Fin T, ∀ i : Fin N, windowVec u_data (j.1 : ℤ) N i ∈ 𝒰)
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible (datasetY0 N T y_data) (datasetV0 N T u_data)
      (datasetY1 N T y_data) (datasetV1 N T u_data) (datasetQ0 T Q u_data y_data)
      P₁ Y_sdp G₂)
    (hQ0 : Q 0 0 = 0)
    {γ : ℝ}
    (hsub : lyapunovSublevelSet P₁ γ ⊆
      lyapunovDecreaseSet (datasetY1 N T y_data) (datasetV1 N T u_data) P₁ Y_sdp G₂ Q ∪ {0})
    (hdom_sub : ∀ z ∈ lyapunovSublevelSet P₁ γ,
      InExtendedDomain f h 𝒳 𝒰 N (z ∘ Sum.inl) (z ∘ Sum.inr))
    (hpsi_sub : ∀ z ∈ lyapunovSublevelSet P₁ γ,
      auxStateMap f h 𝒳 N (z ∘ Sum.inl) (z ∘ Sum.inr) ∈ 𝒳)
    {k₀ : ℤ} {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ 𝒳) {ξ₀ η₀ v : Fin N → ℝ}
    (hv : ∀ i : Fin N, v i ∈ 𝒰)
    (hopen_mem : ∀ j : Fin N,
      iteratedTransition f j.1 x₀ (fun i : Fin j.1 ↦ v ⟨i.1, by omega⟩) ∈ 𝒳)
    (hinit_roa : Sum.elim (observabilityMap f h N x₀ (initVec v)) v ∈ lyapunovSublevelSet P₁ γ)
    {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ} {ξ η : ℤ → (Fin N → ℝ)}
    (hcl : IsTimeVaryingClosedLoopTrajectory f h Q
      (sdpGain (datasetU0 N T u_data) P₁ Y_sdp G₂) k₀ x₀ ξ₀ η₀ v x u y ξ η) :
    (∀ k ≥ k₀, x k ∈ 𝒳) ∧
      Tendsto (fun k : ℕ ↦ η (k₀ + (N : ℤ) + (k : ℤ))) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ ξ (k₀ + (N : ℤ) + (k : ℤ))) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ x (k₀ + (N : ℤ) + (k : ℤ))) atTop (𝓝 0) := by
  let κ := sdpGain (datasetU0 N T u_data) P₁ Y_sdp G₂
  let g_act := actualExtendedClosedLoopStep f h 𝒳 Q κ
  obtain ⟨hinv_act, _⟩ :=
    corol1_actualClosedLoop_positiveInvariant_and_roa huo hdict htraj_data hx_data hu_data
      hsdp hQ0 hsub hdom_sub
  obtain ⟨hu_win, _, hη_N, hξ_N⟩ := hcl.handoff_at_add_N
  have ⟨hx0_eq, _, _, htraj, hξ, hη, hu_tv⟩ := hcl
  have hx_open : ∀ j < N, x (k₀ + (j : ℤ)) ∈ 𝒳 := by
    intro j hj
    rw [htraj.state_add_nat k₀ j, hx0_eq]
    have hwin_j : windowVec u k₀ j = fun i : Fin j ↦ v ⟨i.1, by omega⟩ := by
      ext i
      have hi := congr_fun hu_win ⟨i.1, by omega⟩
      simpa [windowVec_apply] using hi
    rw [hwin_j]
    exact hopen_mem ⟨j, hj⟩
  have hind : ∀ m : ℕ,
      (∀ r ≤ m, x (k₀ + (r : ℤ)) ∈ 𝒳) ∧
        (∀ r : ℕ, r + N ≤ m →
          Sum.elim (η (k₀ + ((r + N : ℕ) : ℤ))) (ξ (k₀ + ((r + N : ℕ) : ℤ))) ∈
            lyapunovSublevelSet P₁ γ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · have hr0 : r = 0 := by omega
        subst hr0
        simpa [hx0_eq] using hx₀
      · have hN_pos := huo.2.2.2.2.1
        omega
    | succ m ih =>
      have hN_pos := huo.2.2.2.2.1
      by_cases hmN : m + 1 < N
      · refine ⟨fun r hr ↦ hx_open r (by omega), fun r hr ↦ by omega⟩
      · have hgeN : N ≤ m + 1 := by omega
        let r₀ := m + 1 - N
        have hr₀_eq : r₀ + N = m + 1 := by omega
        have hz_r₀ : Sum.elim (η (k₀ + ((r₀ + N : ℕ) : ℤ)))
            (ξ (k₀ + ((r₀ + N : ℕ) : ℤ))) ∈ lyapunovSublevelSet P₁ γ := by
          by_cases hr₀ : r₀ = 0
          · rw [hr₀, zero_add, hη_N, hξ_N]
            exact hinit_roa
          · let r_prev := r₀ - 1
            have hr_prev_le : r_prev + N ≤ m := by omega
            have hprev_mem := ih.2 r_prev hr_prev_le
            let t := k₀ + ((r_prev + N : ℕ) : ℤ)
            have ht_ge0 : k₀ ≤ t := by omega
            have ht_geN : k₀ + (N : ℤ) ≤ t := by omega
            have hxr_prev : x (t - (N : ℤ)) ∈ 𝒳 := by
              have hidx : t - (N : ℤ) = k₀ + (r_prev : ℤ) := by dsimp [t]; omega
              rw [hidx]
              exact ih.1 r_prev (by omega)
            have hη_win := hη.eq_windowVec_of_ge_add t ht_geN
            have hξ_win := hξ.eq_windowVec_of_ge_add t ht_geN
            have hdom_prev := hdom_sub _ hprev_mem
            have hobs := htraj.windowVec_output_eq_observabilityMap t N
            have hinv : observabilityLeftInv f h 𝒳 N (η t) (initVec (ξ t)) = x (t - (N : ℤ)) := by
              rw [hη_win, hξ_win, hobs, initVec_windowVec]
              exact huo.observabilityLeftInv_eq hxr_prev fun i ↦ by
                rw [← initVec_windowVec, ← hξ_win]
                exact hdom_prev.1 ⟨i.1, by omega⟩
            have hyt : y t = auxOutputMap f h 𝒳 N (η t) (ξ t) := by
              rw [(htraj t).2, auxOutputMap_def, auxStateMap_def, hinv, hξ_win,
                ← htraj.state_eq_iteratedTransition t N]
            have hut : u t = feedbackControl Q κ (η t) (ξ t) := by
              rw [hu_tv t ht_ge0, timeVaryingOutputFeedbackControl_of_ge _ _ _ _ _ _ ht_geN]
            have hstep : Sum.elim (η (t + 1)) (ξ (t + 1)) = g_act (Sum.elim (η t) (ξ t)) := by
              rw [hη t ht_ge0, hξ t ht_ge0, hyt, hut]
              ext idx
              rcases idx with i | i <;>
                simp [g_act, actualExtendedClosedLoopStep_def, auxTransitionMap_def]
            have ht_succ : k₀ + ((r₀ + N : ℕ) : ℤ) = t + 1 := by
              dsimp [t]
              omega
            rw [ht_succ, hstep]
            exact hinv_act.2 _ hprev_mem
        have hx_m1 : x (k₀ + ((m + 1 : ℕ) : ℤ)) ∈ 𝒳 := by
          rw [← hr₀_eq]
          let t := k₀ + ((r₀ + N : ℕ) : ℤ)
          have ht_geN : k₀ + (N : ℤ) ≤ t := by dsimp [t]; omega
          have hxr₀ : x (t - (N : ℤ)) ∈ 𝒳 := by
            have hidx : t - (N : ℤ) = k₀ + (r₀ : ℤ) := by dsimp [t]; omega
            rw [hidx]
            exact ih.1 r₀ (by omega)
          have hη_win := hη.eq_windowVec_of_ge_add t ht_geN
          have hξ_win := hξ.eq_windowVec_of_ge_add t ht_geN
          have hdom_r₀ := hdom_sub _ hz_r₀
          have hobs := htraj.windowVec_output_eq_observabilityMap t N
          have hinv : observabilityLeftInv f h 𝒳 N (η t) (initVec (ξ t)) = x (t - (N : ℤ)) := by
            rw [hη_win, hξ_win, hobs, initVec_windowVec]
            exact huo.observabilityLeftInv_eq hxr₀ fun i ↦ by
              rw [← initVec_windowVec, ← hξ_win]
              exact hdom_r₀.1 ⟨i.1, by omega⟩
          have hx_eq : x t = auxStateMap f h 𝒳 N (η t) (ξ t) := by
            rw [auxStateMap_def, hinv, hξ_win, ← htraj.state_eq_iteratedTransition t N]
          rw [hx_eq]
          exact hpsi_sub _ hz_r₀
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · by_cases hrm : r ≤ m
          · exact ih.1 r hrm
          · have hreq : r = m + 1 := by omega
            subst hreq
            exact hx_m1
        · by_cases hrm : r + N ≤ m
          · exact ih.2 r hrm
          · have hreq : r = r₀ := by omega
            subst hreq
            exact hz_r₀
  have hx_all : ∀ k ≥ k₀, x k ∈ 𝒳 := by
    intro k hk
    have hk_eq : k = k₀ + ((k - k₀).toNat : ℤ) := by omega
    rw [hk_eq]
    exact (hind (k - k₀).toNat).1 (k - k₀).toNat (le_refl _)
  have hx_shift : ∀ k ≥ k₀ + (N : ℤ), x (k - (N : ℤ)) ∈ 𝒳 := fun k hk ↦
    hx_all (k - (N : ℤ)) (by omega)
  obtain ⟨_, hη_lim, hξ_lim, hx_lim⟩ :=
    prop_approx_cancell_via_output_feedback hf hh hf0 hh0 huo hdict htraj_data hx_data hu_data
      hsdp hQ0 hsub hdom_sub hx₀ hv hinit_roa hcl hx_shift
  exact ⟨hx_all, hη_lim, hξ_lim, hx_lim⟩

/-! ### 3. Section V Numerical Example: Discretized Pendulum Dictionary Verification -/

/-- Nonlinear dictionary block
$Q(w, \xi) = [\sin w_1 - w_1, \xi_1 \cos w_1 - \xi_1]^\top \in \mathbb{R}^2$ selected for the
discretized nonlinear pendulum in Section V (lines 1091–1099). -/
noncomputable def pendulumDictionaryQ (w ξ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.sin (w 0) - w 0, ξ 0 * Real.cos (w 0) - ξ 0]

@[simp]
lemma pendulumDictionaryQ_zero : pendulumDictionaryQ 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [pendulumDictionaryQ]

/-- Continuous dependence of `pendulumDictionaryQ` on
$(w, \xi) \in \mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem continuous_pendulumDictionaryQ :
    Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ pendulumDictionaryQ p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · dsimp [pendulumDictionaryQ]
    exact (Real.continuous_sin.comp ((continuous_apply 0).comp continuous_fst)).sub
      ((continuous_apply 0).comp continuous_fst)
  · dsimp [pendulumDictionaryQ]
    exact (((continuous_apply 0).comp continuous_snd).mul
      (Real.continuous_cos.comp ((continuous_apply 0).comp continuous_fst))).sub
      ((continuous_apply 0).comp continuous_snd)

/-- True dictionary coefficient vector $\alpha \in \mathbb{R}^6$ such that
$\tilde{h}(w, \xi) = \alpha Z(w, \xi)$ for the discretized nonlinear pendulum in Section V
(lines 320–323 and 1091–1100). -/
noncomputable def pendulumTrueAlpha (Ts g ell mu m : ℝ) :
    (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → ℝ :=
  Sum.elim
    (Sum.elim
      ![-1 + Ts * mu / (m * ell ^ 2) + Ts ^ 2 * g / ell, 2 - Ts * mu / (m * ell ^ 2)]
      ![Ts ^ 2 / (m * ell), 0])
    ![Ts ^ 2 * g / ell, Ts ^ 2 / (m * ell)]

/-- **Verification of Assumption 2 for the discretized pendulum**
(Section V, line 1100): when $T_s \ne 0$, the auxiliary output mapping $\tilde{h}(w, \xi)$ of the
discretized pendulum satisfies $\tilde{h}(w, \xi) = \alpha Z(w, \xi)$ for all
$(w, \xi) \in \Omega_{\mathcal{X}, \mathcal{U}}$. -/
theorem pendulum_isDictionarySpanOn {Ts g ell mu m : ℝ} (hTs : Ts ≠ 0)
    (𝒳 : Set (Fin 2 → ℝ)) (𝒰 : Set ℝ) :
    IsDictionarySpanOn (pendulumTransition Ts g ell mu m) pendulumOutput 𝒳 𝒰
      pendulumDictionaryQ (pendulumTrueAlpha Ts g ell mu m) := by
  refine ⟨continuous_pendulumDictionaryQ, fun w ξ ⟨_, z, hz, hobs⟩ ↦ ?_⟩
  have hinj := pendulum_injective_observabilityMap_two Ts g ell mu m hTs (initVec ξ)
  have hinv_eq : observabilityLeftInv (pendulumTransition Ts g ell mu m) pendulumOutput
      𝒳 2 w (initVec ξ) =
      observabilityLeftInv (pendulumTransition Ts g ell mu m) pendulumOutput
        Set.univ 2 w (initVec ξ) := by
    rw [← hobs, observabilityLeftInv_observabilityMap hinj.injOn hz,
      observabilityLeftInv_observabilityMap hinj.injOn trivial]
  have hout_eq : auxOutputMap (pendulumTransition Ts g ell mu m) pendulumOutput 𝒳 2 w ξ =
      auxOutputMap (pendulumTransition Ts g ell mu m) pendulumOutput Set.univ 2 w ξ := by
    simp only [auxOutputMap_def, auxStateMap_def, hinv_eq]
  rw [hout_eq, pendulum_auxOutputMap_two Ts g ell mu m hTs w ξ]
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
    dictionaryVec_inl_inl, dictionaryVec_inl_inr, dictionaryVec_inr,
    pendulumTrueAlpha, pendulumDictionaryQ, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Verification of condition `(19)` for the discretized pendulum**
(Section V, line 1100): the nonlinear dictionary block
$Q(w, \xi) = [\sin w_1 - w_1, \xi_1 \cos w_1 - \xi_1]^\top$ has vanishing Fréchet derivative at
the origin and satisfies $\lim_{|(w, \xi)| \to 0} \frac{|Q(w, \xi)|}{|(w, \xi)|} = 0$. -/
theorem pendulum_hasVanishingNonlinearityAtOrigin :
    HasVanishingNonlinearityAtOrigin pendulumDictionaryQ := by
  have hQ0 : pendulumDictionaryQ 0 0 = 0 := pendulumDictionaryQ_zero
  have hfderiv : HasFDerivAt
      (fun z : Fin 2 ⊕ Fin 2 → ℝ ↦ pendulumDictionaryQ (z ∘ Sum.inl) (z ∘ Sum.inr))
      (0 : (Fin 2 ⊕ Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
    have h0 : (0 : (Fin 2 ⊕ Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) =
        ContinuousLinearMap.pi (fun _ ↦ 0) := by ext; rfl
    rw [h0, hasFDerivAt_pi]
    intro i
    fin_cases i
    · dsimp [pendulumDictionaryQ]
      let Lw0 : (Fin 2 ⊕ Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inl 0)
      have h1 : HasFDerivAt (fun z : Fin 2 ⊕ Fin 2 → ℝ ↦ Real.sin (Lw0 z))
          ((Real.cos (Lw0 0)) • Lw0) 0 :=
        (Real.hasDerivAt_sin (Lw0 0)).comp_hasFDerivAt 0 Lw0.hasFDerivAt
      have hsub : HasFDerivAt (fun z : Fin 2 ⊕ Fin 2 → ℝ ↦ Real.sin (Lw0 z) - Lw0 z)
          ((Real.cos (Lw0 0)) • Lw0 - Lw0) 0 :=
        h1.sub Lw0.hasFDerivAt
      have hderiv0 : (Real.cos (Lw0 0)) • Lw0 - Lw0 = 0 := by
        change Real.cos 0 • Lw0 - Lw0 = 0
        rw [Real.cos_zero, one_smul, sub_self]
      rw [hderiv0] at hsub
      exact hsub
    · dsimp [pendulumDictionaryQ]
      let Lw0 : (Fin 2 ⊕ Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inl 0)
      let Lξ0 : (Fin 2 ⊕ Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inr 0)
      have hc : HasFDerivAt (fun z : Fin 2 ⊕ Fin 2 → ℝ ↦ Real.cos (Lw0 z))
          ((-Real.sin (Lw0 0)) • Lw0) 0 :=
        (Real.hasDerivAt_cos (Lw0 0)).comp_hasFDerivAt 0 Lw0.hasFDerivAt
      have hmul : HasFDerivAt (fun z : Fin 2 ⊕ Fin 2 → ℝ ↦ Lξ0 z * Real.cos (Lw0 z))
          (Lξ0 0 • ((-Real.sin (Lw0 0)) • Lw0) + Real.cos (Lw0 0) • Lξ0) 0 :=
        Lξ0.hasFDerivAt.mul hc
      have hsub : HasFDerivAt
          (fun z : Fin 2 ⊕ Fin 2 → ℝ ↦ Lξ0 z * Real.cos (Lw0 z) - Lξ0 z)
          ((Lξ0 0 • ((-Real.sin (Lw0 0)) • Lw0) + Real.cos (Lw0 0) • Lξ0) - Lξ0) 0 :=
        hmul.sub Lξ0.hasFDerivAt
      have hderiv0 :
          (Lξ0 0 • ((-Real.sin (Lw0 0)) • Lw0) + Real.cos (Lw0 0) • Lξ0) - Lξ0 = 0 := by
        change ((0 : ℝ) • ((-Real.sin 0) • Lw0) + Real.cos 0 • Lξ0) - Lξ0 = 0
        rw [zero_smul, zero_add, Real.cos_zero, one_smul, sub_self]
      rw [hderiv0] at hsub
      exact hsub
  refine ⟨hQ0, ?_⟩
  have hlo0 : (fun z : Fin 2 ⊕ Fin 2 → ℝ ↦
      pendulumDictionaryQ (z ∘ Sum.inl) (z ∘ Sum.inr)) =o[𝓝 0] (fun z ↦ z) := by
    simpa [hQ0] using (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfderiv)
  exact (hlo0.norm_norm.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero

/-- Numerical SDP controller gain
$\kappa = [52.4412, -76.1179, -0.5782, -0.4467, 0, 0]$ reported in equation `(26)`
(`\label{kappa.example}`, line 1104) for parameters
$T_s = 0.1, m = 1, \ell = 1, g = 9.8, \mu = 0.01$. -/
def pendulumNumericalGain : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → ℝ :=
  Sum.elim (Sum.elim ![52.4412, -76.1179] ![-0.5782, -0.4467]) ![0, 0]

/-- **Joint verification of Assumptions 1, 2, and condition `(19)` for the discretized pendulum**
(Section V, lines 1091–1100): on compact unit balls $\mathcal{X} \subset \mathbb{R}^2$ and
$\mathcal{U} \subset \mathbb{R}$, the discretized nonlinear pendulum with $T_s \ne 0$ jointly
satisfies uniform observability (`IsUniformlyObservableOn`, $N = 2$), exact dictionary span
(`IsDictionarySpanOn`, $m = 2$), and vanishing nonlinearity at the origin
(`HasVanishingNonlinearityAtOrigin`). -/
theorem pendulum_joint_assumptions_verified {Ts g ell mu m : ℝ} (hTs : Ts ≠ 0) :
    let 𝒳 : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
    let 𝒰 : Set ℝ := Metric.closedBall 0 1
    IsUniformlyObservableOn (pendulumTransition Ts g ell mu m) pendulumOutput 𝒳 𝒰 2 ∧
      IsDictionarySpanOn (pendulumTransition Ts g ell mu m) pendulumOutput 𝒳 𝒰
        pendulumDictionaryQ (pendulumTrueAlpha Ts g ell mu m) ∧
      HasVanishingNonlinearityAtOrigin pendulumDictionaryQ :=
  ⟨pendulum_isUniformlyObservableOn_two hTs (isCompact_closedBall 0 1)
    (isCompact_closedBall 0 1) (Metric.mem_closedBall_self zero_le_one)
    (Metric.mem_closedBall_self zero_le_one),
   pendulum_isDictionarySpanOn hTs (Metric.closedBall 0 1) (Metric.closedBall 0 1),
   pendulum_hasVanishingNonlinearityAtOrigin⟩

/-- **Joint non-vacuity witness for the data-driven nonlinear stabilization pipeline**
(Propositions 1–2 and Corollary 1): there exist a nonlinear plant $(f, h)$ with state dimension
$n = 1$, observability horizon $N = 1$, nonlinear dictionary $Q$ of dimension $m = 1$ with
coefficient vector $\alpha$, compact sets $\mathcal{X}, \mathcal{U}$, an offline trajectory
$(x_{\mathrm{data}}, u_{\mathrm{data}}, y_{\mathrm{data}})$ of length $T = 4$, and SDP matrices
$(P_1, Y_{\mathrm{sdp}}, G_2)$ that jointly satisfy Assumptions 1, 2, 3, SDP feasibility `(18)`,
and vanishing-nonlinearity condition `(19)`, yielding local asymptotic stability of the closed-loop
system and a positive Lyapunov sublevel region of attraction. -/
theorem exists_nonvacuous_nonlinear_dataDriven_stabilization :
    ∃ (f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)) (h : (Fin 1 → ℝ) → ℝ)
      (𝒳 : Set (Fin 1 → ℝ)) (𝒰 : Set ℝ)
      (Q : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (α : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℝ)
      (x_data : ℤ → (Fin 1 → ℝ)) (u_data y_data : ℤ → ℝ)
      (P₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (Y_sdp : Matrix (Fin 4) (Fin 1 ⊕ Fin 1) ℝ)
      (G₂ : Matrix (Fin 4) (Fin 1) ℝ),
      IsUniformlyObservableOn f h 𝒳 𝒰 1 ∧
      IsDictionarySpanOn f h 𝒳 𝒰 Q α ∧
      IsSystemTrajectory f h x_data u_data y_data ∧
      IsDatasetInDomain f h 𝒳 𝒰 1 4 u_data y_data ∧
      IsSDPFeasible (datasetY0 1 4 y_data) (datasetV0 1 4 u_data)
        (datasetY1 1 4 y_data) (datasetV1 1 4 u_data)
        (datasetQ0 4 Q u_data y_data) P₁ Y_sdp G₂ ∧
      HasVanishingNonlinearityAtOrigin Q ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (dictExtendedClosedLoopStep Q α
          (sdpGain (datasetU0 1 4 u_data) P₁ Y_sdp G₂)) 0 ∧
      (∃ γ > 0, lyapunovSublevelSet P₁ γ ∈ 𝓝 0 ∧ lyapunovSublevelSet P₁ γ ⊆
        lyapunovDecreaseSet (datasetY1 1 4 y_data) (datasetV1 1 4 u_data)
          P₁ Y_sdp G₂ Q ∪ {0}) := by
  let f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun x u ↦ ![x 0 * u]
  let h : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  let 𝒳 : Set (Fin 1 → ℝ) := Metric.closedBall 0 1
  let 𝒰 : Set ℝ := Metric.closedBall 0 1
  let Q : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w ξ ↦ ![w 0 * ξ 0]
  let α : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℝ := Sum.elim 0 ![1]
  let u_data : ℤ → ℝ := fun k ↦ if k ≤ 0 ∨ k = 3 then 1 else 0
  let x_data : ℤ → (Fin 1 → ℝ) := fun k ↦ if k ≤ 1 then ![1] else 0
  let y_data : ℤ → ℝ := fun k ↦ if k ≤ 1 then 1 else 0
  let P₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
  let Y_sdp : Matrix (Fin 4) (Fin 1 ⊕ Fin 1) ℝ := fun j c ↦
    match c with
    | Sum.inl _ => if j = 1 then 1 else 0
    | Sum.inr _ => if j = 3 then 1 else 0
  let G₂ : Matrix (Fin 4) (Fin 1) ℝ := fun j _ ↦
    if j = 0 then 1 else if j = 1 then -1 else if j = 3 then -1 else 0
  have huo : IsUniformlyObservableOn f h 𝒳 𝒰 1 := by
    refine ⟨isCompact_closedBall 0 1, isCompact_closedBall 0 1,
      Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one,
      Nat.zero_lt_one, fun v _ x₁ _ x₂ _ hEq ↦ ?_⟩
    ext i
    fin_cases i
    exact congrFun hEq 0
  have hQ_cont : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ Q p.1 p.2) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    exact (((continuous_apply 0).comp continuous_fst).mul
      ((continuous_apply 0).comp continuous_snd))
  have hdict : IsDictionarySpanOn f h 𝒳 𝒰 Q α := by
    refine ⟨hQ_cont, fun w ξ ⟨_, x, hx, hobs⟩ ↦ ?_⟩
    have hinv : observabilityLeftInv f h 𝒳 1 w (initVec ξ) = x := by
      rw [← hobs]
      exact huo.observabilityLeftInv_eq hx fun i ↦ Fin.elim0 i
    have hx0 : x 0 = w 0 := congrFun hobs 0
    simp [auxOutputMap_def, auxStateMap_def, hinv, f, h, hx0,
      α, Q, dotProduct, Fintype.sum_sum_type]
  have htraj : IsSystemTrajectory f h x_data u_data y_data := by
    intro k
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i
      dsimp [x_data, u_data, f]
      by_cases hk0 : k ≤ 0
      · have hk1 : k + 1 ≤ 1 := by omega
        have hk_le1 : k ≤ 1 := by omega
        simp [hk0, hk1, hk_le1]
      · by_cases hk1 : k = 1
        · subst hk1
          simp
        · have hk_gt1 : ¬ (k ≤ 1) := by omega
          have hk1_gt1 : ¬ (k + 1 ≤ 1) := by omega
          simp [hk_gt1, hk1_gt1]
    · dsimp [y_data, x_data, h]
      split_ifs <;> rfl
  have hx_mem : ∀ j : Fin 4, x_data (j.1 : ℤ) ∈ 𝒳 := by
    intro j
    dsimp [𝒳, x_data]
    split_ifs
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i; simp
    · exact Metric.mem_closedBall_self zero_le_one
  have hu_mem : ∀ j : Fin 4, ∀ i : Fin 1, windowVec u_data (j.1 : ℤ) 1 i ∈ 𝒰 := by
    intro j i
    rw [windowVec_apply]
    dsimp [𝒰, u_data]
    split_ifs <;> simp [Metric.mem_closedBall, dist_zero_right]
  have hdata : IsDatasetInDomain f h 𝒳 𝒰 1 4 u_data y_data := by
    intro j
    refine ⟨hu_mem j, x_data (j.1 : ℤ), hx_mem j, ?_⟩
    ext i
    fin_cases i
    rw [windowVec_apply, observabilityMap_apply]
    dsimp
    rw [add_zero, (htraj (j.1 : ℤ)).2]
  have hsdp : IsSDPFeasible (datasetY0 1 4 y_data) (datasetV0 1 4 u_data)
      (datasetY1 1 4 y_data) (datasetV1 1 4 u_data)
      (datasetQ0 4 Q u_data y_data) P₁ Y_sdp G₂ := by
    have h1 : stackZ0 (datasetY0 1 4 y_data) (datasetV0 1 4 u_data)
        (datasetQ0 4 Q u_data y_data) * Y_sdp = stackBlocksCol P₁ 0 := by
      ext r c
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      rcases r with (i | i) | i <;> rcases c with k | k <;>
        fin_cases i <;> fin_cases k <;>
        simp [y_data, u_data, Q, Y_sdp, P₁]
    have hzero : stackXY (datasetY1 1 4 y_data) (datasetV1 1 4 u_data) * Y_sdp = 0 := by
      ext r c
      change (stackXY (datasetY1 1 4 y_data) (datasetV1 1 4 u_data) * Y_sdp) r c = 0
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      rcases r with i | i <;> rcases c with k | k <;> fin_cases i <;> fin_cases k <;>
        simp [y_data, u_data, Y_sdp]
    have h3 : stackZ0 (datasetY0 1 4 y_data) (datasetV0 1 4 u_data)
        (datasetQ0 4 Q u_data y_data) * G₂ = stackBlocksCol 0 1 := by
      ext r c
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases c
      rcases r with (i | i) | i <;> fin_cases i <;>
        simp [y_data, u_data, Q, G₂]
    refine ⟨Matrix.isSymm_one, h1, ?_, h3⟩
    rw [hzero, Matrix.transpose_zero]
    have hfb : Matrix.fromBlocks P₁ (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 0 P₁ = 1 :=
      Matrix.fromBlocks_one
    rw [hfb, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
    rw [Matrix.one_mulVec, star_trivial]
    obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨idx, Finset.mem_univ idx, mul_self_pos.mpr hidx⟩
  have hQ : HasVanishingNonlinearityAtOrigin Q := by
    have hQ0 : Q 0 0 = 0 := by ext i; fin_cases i; simp [Q]
    have hfderiv : HasFDerivAt
        (fun z : Fin 1 ⊕ Fin 1 → ℝ ↦ Q (z ∘ Sum.inl) (z ∘ Sum.inr))
        (0 : (Fin 1 ⊕ Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) 0 := by
      have h0 : (0 : (Fin 1 ⊕ Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) =
          ContinuousLinearMap.pi (fun _ ↦ 0) := by ext; rfl
      rw [h0, hasFDerivAt_pi]
      intro i
      fin_cases i
      dsimp [Q]
      let Lw : (Fin 1 ⊕ Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inl 0)
      let Lξ : (Fin 1 ⊕ Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inr 0)
      have hmul : HasFDerivAt (fun z : Fin 1 ⊕ Fin 1 → ℝ ↦ Lw z * Lξ z)
          (Lw 0 • Lξ + Lξ 0 • Lw) 0 := Lw.hasFDerivAt.mul Lξ.hasFDerivAt
      have hd0 : Lw 0 • Lξ + Lξ 0 • Lw = 0 := by
        change (0 : ℝ) • Lξ + (0 : ℝ) • Lw = 0
        simp
      rw [hd0] at hmul
      exact hmul
    refine ⟨hQ0, ?_⟩
    have hlo0 : (fun z : Fin 1 ⊕ Fin 1 → ℝ ↦ Q (z ∘ Sum.inl) (z ∘ Sum.inr)) =o[𝓝 0]
        (fun z ↦ z) := by
      simpa [hQ0] using (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfderiv)
    exact (hlo0.norm_norm.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
  have hid := datasetMatrices_identity huo hdict htraj hx_mem hu_mem
  exact ⟨f, h, 𝒳, 𝒰, Q, α, x_data, u_data, y_data, P₁, Y_sdp, G₂,
    huo, hdict, htraj, hdata, hsdp, hQ,
    prop_approx_dictClosedLoop_asymptoticallyStable (datasetU0 1 4 u_data) hid hsdp hQ,
    hsdp.exists_pos_lyapunovSublevelSet_subset_decreaseSet hQ⟩

end Papers.arxiv_2309_09208
