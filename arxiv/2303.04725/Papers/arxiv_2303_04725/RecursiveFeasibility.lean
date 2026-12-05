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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2303_04725.MultiModeMPC

/-!
# Multi-Mode MPC Recursive Feasibility: Counterexample and Repaired Guarantees

Formalization of the recursive feasibility analysis for Theorem 3 (`MMConstrained.tex:163-185`,
) of Johanna Bethge, Maik Pfefferkorn, Alexander Rose, Jan
Peters, and Rolf Findeisen, *Model Predictive Control with Gaussian-Process-Supported Dynamical
Constraints for Autonomous Vehicles*, `arXiv:2303.04725v1`, under standard Lean axioms:

1. **Mode-Pruning Monotonicity and Shifted Candidate Sequences**:
   `isMultiModeMPCFeasible_of_subset`, `isMultiModeMPCFeasible_updateLikelyIntentions`,
   `shiftControlSeq`, and rollout shift identities.
2. **Deterministic Ego-and-Path Recursive Feasibility (`MMConstrained.tex:174`, Rawlings 2019)**:
   `exists_shifted_ego_path_feasible` proves that under standard MPC terminal assumptions
   (`IsControlInvariantSet` on $\mathcal{X}_f$, $C(\mathcal{X}_f) \subseteq \mathcal{Y}$, and
   `IsForwardTimingLaw`), any feasible OCP solution yields a shifted control sequence satisfying
   all deterministic ego state, output, control, terminal, and path-timing constraints at $k + 1$.
3. **Counterexample to Unaugmented Recursive Feasibility**:
   `exists_counterexample_unaugmented_recursive_feasibility` exhibits a concrete bounded 2D vehicle
   system satisfying every stated assumption of Theorem 3 with $\omega = 1/10 \in (0, 1)$,
   $\nu = \sqrt{10}$, $\sigma > 0$, exact classifier bounds, and probability-$1$ confidence
   satisfaction, yet zero probability of next-step OCP feasibility because OCP (4) imposes no
   distance constraint at the terminal step $j = N$.
4. **Sharp Repaired Probabilistic Recursive Feasibility Theorems**:
   `thm_repaired_recursive_feasibility` and `thm_repaired_recursive_feasibility_of_card_le_one`
   prove shifted probabilistic recursive feasibility directly from Lipschitz stability of the mode
   predictors $g_i$, the robust-MPC horizon-shift tightening recursion, and a terminal step
   distance constraint at $j = N$.

## Main declarations

- `Papers.arxiv_2303_04725.isMultiModeMPCFeasible_of_subset`,
  `Papers.arxiv_2303_04725.isMultiModeMPCFeasible_updateLikelyIntentions`,
  `Papers.arxiv_2303_04725.shiftControlSeq`,
  `Papers.arxiv_2303_04725.exists_shifted_ego_path_feasible`
- `Papers.arxiv_2303_04725.exists_counterexample_unaugmented_recursive_feasibility`
- `Papers.arxiv_2303_04725.thm_repaired_recursive_feasibility`,
  `Papers.arxiv_2303_04725.thm_repaired_recursive_feasibility_of_card_le_one`

## Source correspondence

- `MMConstrained.tex` Section 2.3 (`MMConstrained.tex:163-185`,
  Theorem 3 ): all declarations in this module.

## Formalization Notes

See `README.md#formalization-notes` for the recursive feasibility gap in Theorem 3
(`MMConstrained.tex:163-185`), witnessed by
`exists_counterexample_unaugmented_recursive_feasibility` and repaired by
`thm_repaired_recursive_feasibility` and `thm_repaired_recursive_feasibility_of_card_le_one`.
-/

@[expose] public section

namespace Papers.arxiv_2303_04725

open Matrix MeasureTheory BigOperators

/-! ## Mode-Pruning Monotonicity and Shifted Candidate Sequences -/

/-- Monotonicity of multi-mode MPC feasibility under intention pruning: if `(u, u_s)` is feasible
for `active₁` and `active₂ ⊆ active₁`, then `(u, u_s)` is feasible for `active₂`. -/
theorem isMultiModeMPCFeasible_of_subset {I : Type*} {n_x n_u n_y : ℕ}
    {sys : EgoVehicleSystem n_x n_u n_y} {law : PathTimingLaw}
    {g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y)}
    {N : ℕ} {active₁ active₂ : Finset I} {dSafe : ℕ → ℝ} {dSigma : I → ℕ → ℝ}
    {x_k : EuclideanSpace ℝ (Fin n_x)} {s_k : ℝ} {ξ_k : I → EuclideanSpace ℝ (Fin n_y)}
    {u : ℕ → EuclideanSpace ℝ (Fin n_u)} {u_s : ℕ → ℝ}
    (hFeas : IsMultiModeMPCFeasible sys law g N active₁ dSafe dSigma x_k s_k ξ_k u u_s)
    (hSub : active₂ ⊆ active₁) :
    IsMultiModeMPCFeasible sys law g N active₂ dSafe dSigma x_k s_k ξ_k u u_s := by
  refine ⟨fun j hj ↦ ?_, hFeas.2⟩
  obtain ⟨hx, hy, hu, hus, hs, hdist⟩ := hFeas.1 j hj
  exact ⟨hx, hy, hu, hus, hs, fun i hi ↦ hdist i (hSub hi)⟩

/-- Online classification pruning via `updateLikelyIntentions` preserves multi-mode MPC
feasibility. -/
theorem isMultiModeMPCFeasible_updateLikelyIntentions {I : Type*} {n_x n_u n_y : ℕ}
    {sys : EgoVehicleSystem n_x n_u n_y} {law : PathTimingLaw}
    {g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y)}
    {N : ℕ} {active : Finset I} (ε_P : ℝ) (classProb : I → ℝ) {dSafe : ℕ → ℝ} {dSigma : I → ℕ → ℝ}
    {x_k : EuclideanSpace ℝ (Fin n_x)} {s_k : ℝ} {ξ_k : I → EuclideanSpace ℝ (Fin n_y)}
    {u : ℕ → EuclideanSpace ℝ (Fin n_u)} {u_s : ℕ → ℝ}
    (hFeas : IsMultiModeMPCFeasible sys law g N active dSafe dSigma x_k s_k ξ_k u u_s) :
    IsMultiModeMPCFeasible sys law g N (updateLikelyIntentions ε_P active classProb)
      dSafe dSigma x_k s_k ξ_k u u_s :=
  isMultiModeMPCFeasible_of_subset hFeas (updateLikelyIntentions_subset ε_P active classProb)

/-- Shifted MPC candidate control sequence over horizon $N$: shifts $u(1), \ldots, u(N-1)$ to
indices $0, \ldots, N-2$ and appends terminal control $u_{\mathrm{term}}$ at index $N-1$. -/
def shiftControlSeq {U : Type*} (u : ℕ → U) (N : ℕ) (uTerm : U) (j : ℕ) : U :=
  if j < N - 1 then u (j + 1) else uTerm

/-- On indices $j < N - 1$, `shiftControlSeq u N uTerm j` equals `u (j + 1)`. -/
@[simp, grind =] lemma shiftControlSeq_of_lt {U : Type*} (u : ℕ → U) (N : ℕ) (uTerm : U) {j : ℕ}
    (hj : j < N - 1) : shiftControlSeq u N uTerm j = u (j + 1) := by simp [shiftControlSeq, hj]

/-- On indices $j \ge N - 1$, `shiftControlSeq u N uTerm j` equals `uTerm`. -/
@[simp, grind =] lemma shiftControlSeq_of_ge {U : Type*} (u : ℕ → U) (N : ℕ) (uTerm : U) {j : ℕ}
    (hj : N - 1 ≤ j) : shiftControlSeq u N uTerm j = uTerm := by
  simp [shiftControlSeq, Nat.not_lt.mpr hj]

/-- Along `shiftControlSeq u N uTerm`, the state rollout from $f(x_k, u(0))$ at step $j \le N - 1$
coincides with step $j + 1$ of the original rollout from $x_k$. -/
theorem egoStateRollout_shiftControlSeq_of_le {n_x n_u n_y : ℕ}
    (sys : EgoVehicleSystem n_x n_u n_y) (x_k : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (N : ℕ)
    (uTerm : EuclideanSpace ℝ (Fin n_u)) {j : ℕ} (hj : j ≤ N - 1) :
    sys.egoStateRollout (sys.step x_k (u 0)) (shiftControlSeq u N uTerm) j =
      sys.egoStateRollout x_k u (j + 1) := by
  rw [sys.egoStateRollout_add_one x_k u j]
  exact sys.egoStateRollout_congr_control fun t ht ↦
    shiftControlSeq_of_lt u N uTerm (lt_of_lt_of_le ht hj)

/-- At terminal step $N \ge 1$, the state rollout from $f(x_k, u(0))$ under `shiftControlSeq u N
uTerm` equals $f(\hat{x}(N), u_{\mathrm{term}})$. -/
theorem egoStateRollout_shiftControlSeq_terminal {n_x n_u n_y : ℕ}
    (sys : EgoVehicleSystem n_x n_u n_y) (x_k : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) {N : ℕ} (hN : 1 ≤ N)
    (uTerm : EuclideanSpace ℝ (Fin n_u)) :
    sys.egoStateRollout (sys.step x_k (u 0)) (shiftControlSeq u N uTerm) N =
      sys.step (sys.egoStateRollout x_k u N) uTerm := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_comm 1 m, EgoVehicleSystem.egoStateRollout_succ]
  rw [egoStateRollout_shiftControlSeq_of_le sys x_k u (m + 1) uTerm (by omega),
    shiftControlSeq_of_ge u (m + 1) uTerm (by omega)]

/-- Along `shiftControlSeq u_s N u_sTerm`, the path rollout from $\alpha(s_k, u_s(0))$ at step $j
\le N - 1$ coincides with step $j + 1$ of the original path rollout from $s_k$. -/
theorem pathRollout_shiftControlSeq_of_le
    (law : PathTimingLaw) (s_k : ℝ) (u_s : ℕ → ℝ) (N : ℕ) (u_sTerm : ℝ) {j : ℕ} (hj : j ≤ N - 1) :
    law.pathRollout (law.alpha s_k (u_s 0)) (shiftControlSeq u_s N u_sTerm) j =
      law.pathRollout s_k u_s (j + 1) := by
  rw [law.pathRollout_add_one s_k u_s j]
  exact law.pathRollout_congr_control fun t ht ↦
    shiftControlSeq_of_lt u_s N u_sTerm (lt_of_lt_of_le ht hj)

/-- At terminal step $N \ge 1$, the path rollout from $\alpha(s_k, u_s(0))$ under `shiftControlSeq
u_s N u_sTerm` equals $\alpha(\hat{s}(N), u_{s,\mathrm{term}})$. -/
theorem pathRollout_shiftControlSeq_terminal
    (law : PathTimingLaw) (s_k : ℝ) (u_s : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) (u_sTerm : ℝ) :
    law.pathRollout (law.alpha s_k (u_s 0)) (shiftControlSeq u_s N u_sTerm) N =
      law.alpha (law.pathRollout s_k u_s N) u_sTerm := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_comm 1 m, PathTimingLaw.pathRollout_succ]
  rw [pathRollout_shiftControlSeq_of_le law s_k u_s (m + 1) u_sTerm (by omega),
    shiftControlSeq_of_ge u_s (m + 1) u_sTerm (by omega)]

/-- **Deterministic shifted ego-and-path feasibility (`MMConstrained.tex:174`, Rawlings 2019)**:
under standard MPC terminal assumptions (`IsControlInvariantSet` on $\mathcal{X}_f$,
$C(\mathcal{X}_f) \subseteq \mathcal{Y}$, and `IsForwardTimingLaw`), any feasible OCP solution
$(u, u_s)$ induces a shifted candidate $(u^+, u_s^+)$ satisfying all deterministic ego state,
output, control, terminal, and path-timing constraints at step $k + 1$, with $\hat{y}^+(j) =
\hat{y}(j + 1)$ for all $j < N$. -/
theorem exists_shifted_ego_path_feasible {I : Type*} {n_x n_u n_y : ℕ}
    (sys : EgoVehicleSystem n_x n_u n_y) (law : PathTimingLaw)
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y)) {N : ℕ} (hN : 1 ≤ N)
    (active : Finset I) (dSafe : ℕ → ℝ) (dSigma : I → ℕ → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ) (ξ_k : I → EuclideanSpace ℝ (Fin n_y))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ)
    (hInv : Dynamics.IsControlInvariantSet sys.step sys.stateSet sys.inputSet sys.terminalSet)
    (hTermOut : ∀ x ∈ sys.terminalSet, sys.egoOutput x ∈ sys.outputSet)
    (hLaw : law.IsForwardTimingLaw)
    (hFeas : IsMultiModeMPCFeasible sys law g N active dSafe dSigma x_k s_k ξ_k u u_s) :
    ∃ (uPlus : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_sPlus : ℕ → ℝ),
      let xNext := sys.step x_k (u 0)
      let sNext := law.alpha s_k (u_s 0)
      (∀ j < N,
        sys.egoStateRollout xNext uPlus j ∈ sys.stateSet ∧
        sys.egoOutputRollout xNext uPlus j ∈ sys.outputSet ∧
        uPlus j ∈ sys.inputSet ∧ u_sPlus j ∈ Set.Icc law.uMin law.uMax ∧
        law.pathRollout sNext u_sPlus j ∈ Set.Ici (0 : ℝ) ∧
        sys.egoOutputRollout xNext uPlus j = sys.egoOutputRollout x_k u (j + 1)) ∧
      sys.egoStateRollout xNext uPlus N ∈ sys.terminalSet ∧
      law.pathRollout sNext u_sPlus N ∈ Set.Ici (0 : ℝ) := by
  obtain ⟨uTerm, huTerm_mem, huTerm_step⟩ := hInv.exists_step_mem hFeas.2.1
  let uPlus := shiftControlSeq u N uTerm
  let u_sPlus := shiftControlSeq u_s N law.uMin
  let xNext := sys.step x_k (u 0)
  let sNext := law.alpha s_k (u_s 0)
  have hu_sMin : law.uMin ∈ Set.Icc law.uMin law.uMax := ⟨le_rfl, hLaw.1⟩
  refine ⟨uPlus, u_sPlus, fun j hj ↦ ?_, ?_, ?_⟩
  · have hj_le : j ≤ N - 1 := by omega
    have hx_eq : sys.egoStateRollout xNext uPlus j = sys.egoStateRollout x_k u (j + 1) :=
      egoStateRollout_shiftControlSeq_of_le sys x_k u N uTerm hj_le
    have hy_eq : sys.egoOutputRollout xNext uPlus j = sys.egoOutputRollout x_k u (j + 1) := by
      simp only [EgoVehicleSystem.egoOutputRollout_apply, hx_eq]
    have hs_eq : law.pathRollout sNext u_sPlus j = law.pathRollout s_k u_s (j + 1) :=
      pathRollout_shiftControlSeq_of_le law s_k u_s N law.uMin hj_le
    rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
    · have hOrig := hFeas.1 (j + 1) (by omega)
      refine ⟨hx_eq ▸ hOrig.1, hy_eq ▸ hOrig.2.1, ?_, ?_, hs_eq ▸ hOrig.2.2.2.2.1, hy_eq⟩
      · simpa [uPlus, shiftControlSeq_of_lt u N uTerm hj_lt] using hOrig.2.2.1
      · simpa [u_sPlus, shiftControlSeq_of_lt u_s N law.uMin hj_lt] using hOrig.2.2.2.1
    · have hj1_eq : j + 1 = N := by omega
      refine ⟨hx_eq ▸ hj1_eq ▸ hInv.subset hFeas.2.1,
        hy_eq ▸ hj1_eq ▸ hTermOut _ hFeas.2.1, ?_, ?_, hs_eq ▸ hj1_eq ▸ hFeas.2.2, hy_eq⟩
      · simpa [uPlus, shiftControlSeq_of_ge u N uTerm (j := j) (by omega)] using huTerm_mem
      · simpa [u_sPlus, shiftControlSeq_of_ge u_s N law.uMin (j := j) (by omega)] using hu_sMin
  · rw [egoStateRollout_shiftControlSeq_terminal sys x_k u hN uTerm]; exact huTerm_step
  · rw [pathRollout_shiftControlSeq_terminal law s_k u_s hN law.uMin]
    exact le_trans hFeas.2.2 (hLaw.2 _ hFeas.2.2 law.uMin hu_sMin)

/-! ## Counterexample to Unaugmented Recursive Feasibility -/

/-- **Counterexample to unaugmented recursive feasibility in Theorem 3
(`MMConstrained.tex:163-185`)**:
Exhibits a concrete 2D ego vehicle with bounded constraint sets ($\mathcal{X}, \mathcal{Y},
\mathcal{U} \ne \mathrm{univ}$), control-invariant terminal set $\mathcal{X}_f$, trackable
reference, forward timing law, three-mode `TargetIntention`, $\omega = 1/10 \in (0, 1)$,
$\nu = \sqrt{10}$, $\sigma > 0$, exact classifier bounds (`active = {.turningRight}`),
`IsMultiModeMPCFeasible` at step $k$ over horizon $N = 1$, and $(1 - \omega)$-confidence holding
with probability $1$, yet **no** control pair `(uPlus, u_sPlus)` is feasible for OCP (4) at step
$k + 1$ (because OCP (4) imposes no distance constraint at the terminal step $j = N$). -/
theorem exists_counterexample_unaugmented_recursive_feasibility :
    ∃ (sys : EgoVehicleSystem 2 2 2) (law : PathTimingLaw)
      (g : TargetIntention → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xRef yRef : ℕ → EuclideanSpace ℝ (Fin 2)) (active : Finset TargetIntention)
      (classProb : TargetIntention → ℝ) (dSafe : ℕ → ℝ) (ν ω : ℝ) (σ : TargetIntention → ℕ → ℝ)
      (x_k : EuclideanSpace ℝ (Fin 2)) (s_k : ℝ)
      (ξ_k : TargetIntention → EuclideanSpace ℝ (Fin 2))
      (u : ℕ → EuclideanSpace ℝ (Fin 2)) (u_s : ℕ → ℝ)
      (iStar : Unit → TargetIntention)
      (ξNext : Unit → TargetIntention → EuclideanSpace ℝ (Fin 2)),
      sys.stateSet ≠ Set.univ ∧ sys.outputSet ≠ Set.univ ∧ sys.inputSet ≠ Set.univ ∧
      0 < ω ∧ ω < 1 ∧ 0 < ν ∧ (∀ i j, 0 < σ i j) ∧
      sys.IsTrackableReference xRef yRef ∧
      Dynamics.IsControlInvariantSet sys.step sys.stateSet sys.inputSet sys.terminalSet ∧
      (∀ x ∈ sys.terminalSet, sys.egoOutput x ∈ sys.outputSet) ∧
      law.IsForwardTimingLaw ∧
      SatisfiesClassificationBounds active classProb
        (fun i ↦ (Measure.dirac ()).real {ω' : Unit | iStar ω' = i}) ∧
      IsMultiModeMPCFeasible sys law g 1 active dSafe (fun i t ↦ ν * σ i t) x_k s_k ξ_k u u_s ∧
      1 - ω ≤ (Measure.dirac ()).real {ω' : Unit |
        ‖ξNext ω' (iStar ω') - targetModeRollout g (iStar ω') (ξ_k (iStar ω')) 1‖ ≤
          ν * σ (iStar ω') 1} ∧
      0 < probConstraintSatisfactionBound ω active classProb ∧
      (Measure.dirac ()).real {ω' : Unit |
        ∃ uPlus u_sPlus, IsMultiModeMPCFeasible sys law g 1 active dSafe (fun i t ↦ ν * σ i t)
          (sys.step x_k (u 0)) (law.alpha s_k (u_s 0)) (ξNext ω') uPlus u_sPlus} = 0 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 5
  let sys : EgoVehicleSystem 2 2 2 := ⟨fun x u ↦ x + u, 1, B, B, B, {0}⟩
  let law : PathTimingLaw := PathTimingLaw.integrator 1
  let g : TargetIntention → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  let active : Finset TargetIntention := {.turningRight}
  let classProb : TargetIntention → ℝ := fun
    | .turningRight => 1 | .turningLeft => 0 | .straightOn => 0
  let dSafe : ℕ → ℝ := fun _ ↦ 1
  let ω : ℝ := 1 / 10
  let ν : ℝ := Real.sqrt 10
  let σ : TargetIntention → ℕ → ℝ := fun _ _ ↦ 1 / 10
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  let iStar : Unit → TargetIntention := fun _ ↦ .turningRight
  let ξNext : Unit → TargetIntention → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  have hB_ne : B ≠ Set.univ := by
    intro hEq
    have hmem : (WithLp.toLp 2 ![6, 0] : EuclideanSpace ℝ (Fin 2)) ∈ B := by rw [hEq]; trivial
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hmem
    have hsq : (6 : ℝ) ^ 2 ≤ 5 ^ 2 := by
      have h1 := Real.sqrt_le_iff.mp hmem
      simpa [Fin.sum_univ_two] using h1.2
    norm_num at hsq
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B := by simp [B]
  have hν_pos : 0 < ν := Real.sqrt_pos.mpr (by norm_num)
  have hν_le : ν * (1 / 10 : ℝ) ≤ 1 := by
    have hsq : ν ≤ 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hFeas0 : IsMultiModeMPCFeasible sys law g 1 active dSafe (fun i t ↦ ν * σ i t)
      0 0 (fun _ ↦ ξ₀) (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨fun j hj ↦ ?_, by simp [sys], by simp [law]⟩
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨h0B, by simpa [sys] using h0B, h0B, ⟨le_rfl, zero_le_one⟩, by simp, fun i _ ↦ ?_⟩
    simp only [referenceSafetyDistance_apply, predictedDistance_apply,
      EgoVehicleSystem.egoOutputRollout_zero, EgoVehicleSystem.egoOutput_zero,
      targetModeRollout_zero, zero_sub, norm_neg, dSafe, σ]
    have hnorm : ‖ξ₀‖ = 10 := by
      rw [EuclideanSpace.norm_eq]; simp [ξ₀, Fin.sum_univ_two]
    rw [hnorm]; linarith
  have hClass : SatisfiesClassificationBounds active classProb
      (fun i ↦ (Measure.dirac ()).real {ω' : Unit | iStar ω' = i}) := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i
      · simp [active] at hi
      · dsimp only
        have hE : {ω' : Unit | iStar ω' = .turningLeft} = ∅ := by ext x; simp [iStar]
        rw [hE, measureReal_empty]
      · dsimp only
        have hE : {ω' : Unit | iStar ω' = .straightOn} = ∅ := by ext x; simp [iStar]
        rw [hE, measureReal_empty]
    · rw [Finset.mem_singleton.mp hi]; dsimp only
      have hU : {ω' : Unit | iStar ω' = .turningRight} = Set.univ := by ext x; simp [iStar]
      rw [hU, probReal_univ]
  have hConf : 1 - ω ≤ (Measure.dirac ()).real {ω' : Unit |
      ‖ξNext ω' (iStar ω') - targetModeRollout g (iStar ω') ξ₀ 1‖ ≤ ν * σ (iStar ω') 1} := by
    have hU : {ω' : Unit |
        ‖ξNext ω' (iStar ω') - targetModeRollout g (iStar ω') ξ₀ 1‖ ≤ ν * σ (iStar ω') 1} =
        Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ξNext, targetModeRollout_succ, g,
        sub_self, norm_zero, σ]
      positivity
    rw [hU, probReal_univ]; norm_num [ω]
  have hBoundPos : 0 < probConstraintSatisfactionBound ω active classProb := by
    have hSdiff : (Finset.univ : Finset TargetIntention) \ active =
        {.turningLeft, .straightOn} := by decide
    rw [probConstraintSatisfactionBound_def, hSdiff]; simp [ω, classProb]; norm_num
  have hInfeas : {ω' : Unit |
      ∃ uPlus u_sPlus, IsMultiModeMPCFeasible sys law g 1 active dSafe (fun i t ↦ ν * σ i t)
        (sys.step 0 0) (law.alpha 0 0) (ξNext ω') uPlus u_sPlus} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro uPlus u_sPlus hF
    have h0 := (hF.1 0 Nat.zero_lt_one).2.2.2.2.2 .turningRight (Finset.mem_singleton_self _)
    simp only [referenceSafetyDistance_apply, predictedDistance_apply,
      EgoVehicleSystem.egoOutputRollout_zero, sys, zero_add, EgoVehicleSystem.egoOutput_zero,
      targetModeRollout_zero, ξNext, sub_self, norm_zero, dSafe, σ] at h0
    have hpos : 0 < ν * (1 / 10 : ℝ) := by positivity
    linarith
  refine ⟨sys, law, g, fun _ ↦ 0, fun _ ↦ 0, active, classProb, dSafe, ν, ω, σ, 0, 0,
    fun _ ↦ ξ₀, fun _ ↦ 0, fun _ ↦ 0, iStar, ξNext, hB_ne, hB_ne, hB_ne, by norm_num [ω],
    by norm_num [ω], hν_pos, fun _ _ ↦ by norm_num [σ], ?_, ?_, ?_,
    PathTimingLaw.isForwardTimingLaw_integrator zero_le_one, hClass, hFeas0, hConf, hBoundPos, ?_⟩
  · exact fun _ ↦ ⟨h0B, h0B, (sys.egoOutput_zero).symm, 0, h0B, by simp [sys]⟩
  · refine ⟨by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact h0B,
      fun x hx ↦ ⟨0, h0B, by rw [Set.mem_singleton_iff.mp hx]; simp [sys]⟩⟩
  · intro x hx; rw [Set.mem_singleton_iff.mp hx, sys.egoOutput_zero]; exact h0B
  · rw [hInfeas, measureReal_empty]

/-! ## Sharp Repaired Probabilistic Recursive Feasibility Theorems -/

private lemma measureReal_mem_finset_eq_sum' {Ω I : Type*} [MeasurableSpace Ω]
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

private lemma sum_measureReal_eq_one' {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (iStar : Ω → I)
    (hMeas : ∀ i : I, MeasurableSet {ω' : Ω | iStar ω' = i}) :
    ∑ i : I, P.real {ω' : Ω | iStar ω' = i} = 1 := by
  have hUniv := measureReal_mem_finset_eq_sum' P iStar hMeas Finset.univ
  have hSetUniv : {ω' : Ω | iStar ω' ∈ (Finset.univ : Finset I)} = Set.univ := by ext ω'; simp
  rw [hSetUniv, probReal_univ] at hUniv
  exact hUniv.symm

/-- **Repaired probabilistic recursive feasibility of Multi-Mode MPC (Lipschitz tightening-shift
form)**: When $N \ge 1$, $\mathcal{X}_f$ is control-invariant with $C(\mathcal{X}_f) \subseteq
\mathcal{Y}$, `law.IsForwardTimingLaw` holds, each mode predictor $g_i$ for $i \in
\tilde{\mathcal{I}}_{k+1}$ is $L_i$-Lipschitz ($L_i \ge 0$), the tightening margins satisfy the
horizon-shift recursion $d_{\mathrm{ref,next},i}(j) + L_i^j \nu \sigma_i(1) \le
d_{\mathrm{ref},i}(j+1)$ for $j < N - 1$, and the terminal state $\hat{x}(N) \in \mathcal{X}_f$
satisfies the tightened distance constraint $d_{\mathrm{ref,next},i}(N-1) + L_i^{N-1} \nu
\sigma_i(1) \le \|C \hat{x}(N) - \hat{\xi}_i(N)\|_2$, then under joint $(1 - \omega)$-confidence on
the active next-step target positions, the shifted control pair `(uPlus, u_sPlus)` is feasible for
OCP (4) at step $k + 1$ with probability at least $1 - \omega$. -/
theorem thm_repaired_recursive_feasibility
    {Ω I : Type*} [MeasurableSpace Ω] {n_x n_u n_y : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : EgoVehicleSystem n_x n_u n_y) (law : PathTimingLaw)
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y)) {N : ℕ} (hN : 1 ≤ N)
    (active nextActive : Finset I) (hSubActive : nextActive ⊆ active)
    (dSafe dSafeNext : ℕ → ℝ) (dSigma dSigmaNext : I → ℕ → ℝ) (L : I → ℝ)
    (ν ω : ℝ) (σ : I → ℕ → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ) (ξ_k : I → EuclideanSpace ℝ (Fin n_y))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ)
    (ξNext : Ω → I → EuclideanSpace ℝ (Fin n_y))
    (hInv : Dynamics.IsControlInvariantSet sys.step sys.stateSet sys.inputSet sys.terminalSet)
    (hTermOut : ∀ x ∈ sys.terminalSet, sys.egoOutput x ∈ sys.outputSet)
    (hLaw : law.IsForwardTimingLaw)
    (hFeas : IsMultiModeMPCFeasible sys law g N active dSafe dSigma x_k s_k ξ_k u u_s)
    (hL_nn : ∀ i ∈ nextActive, 0 ≤ L i)
    (hLip : ∀ i ∈ nextActive, ∀ x y, ‖g i x - g i y‖ ≤ L i * ‖x - y‖)
    (hShiftMargin : ∀ i ∈ nextActive, ∀ j < N - 1,
      referenceSafetyDistance (dSafeNext j) (dSigmaNext i j) + L i ^ j * (ν * σ i 1) ≤
        referenceSafetyDistance (dSafe (j + 1)) (dSigma i (j + 1)))
    (hTermDist : ∀ i ∈ nextActive,
      referenceSafetyDistance (dSafeNext (N - 1)) (dSigmaNext i (N - 1)) +
        L i ^ (N - 1) * (ν * σ i 1) ≤
        predictedDistance (sys.egoOutputRollout x_k u N) (targetModeRollout g i (ξ_k i) N))
    (hConfNext : 1 - ω ≤ P.real {ω' : Ω | ∀ i ∈ nextActive,
      ‖ξNext ω' i - targetModeRollout g i (ξ_k i) 1‖ ≤ ν * σ i 1}) :
    ∃ (uPlus : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_sPlus : ℕ → ℝ),
      1 - ω ≤
        P.real {ω' : Ω | IsMultiModeMPCFeasible sys law g N nextActive dSafeNext dSigmaNext
          (sys.step x_k (u 0)) (law.alpha s_k (u_s 0)) (ξNext ω') uPlus u_sPlus} := by
  obtain ⟨uPlus, u_sPlus, hDetStage, hDetTermX, hDetTermS⟩ :=
    exists_shifted_ego_path_feasible sys law g hN active dSafe dSigma x_k s_k ξ_k u u_s
      hInv hTermOut hLaw hFeas
  refine ⟨uPlus, u_sPlus, ?_⟩
  set xNext := sys.step x_k (u 0)
  set sNext := law.alpha s_k (u_s 0)
  set E_conf : Set Ω := {ω' : Ω | ∀ i ∈ nextActive,
    ‖ξNext ω' i - targetModeRollout g i (ξ_k i) 1‖ ≤ ν * σ i 1}
  set E_feas : Set Ω := {ω' : Ω |
    IsMultiModeMPCFeasible sys law g N nextActive dSafeNext dSigmaNext
      xNext sNext (ξNext ω') uPlus u_sPlus}
  have hSub : E_conf ⊆ E_feas := by
    intro ω' hω_conf
    refine ⟨fun j hj ↦ ?_, hDetTermX, hDetTermS⟩
    obtain ⟨hx, hy, hu, hus, hs, hyEq⟩ := hDetStage j hj
    refine ⟨hx, hy, hu, hus, hs, fun i hi ↦ ?_⟩
    have hShiftErr : ‖targetModeRollout g i (ξNext ω' i) j -
        targetModeRollout g i (ξ_k i) (j + 1)‖ ≤ L i ^ j * (ν * σ i 1) := by
      rw [targetModeRollout_add_one g i (ξ_k i) j]
      calc ‖targetModeRollout g i (ξNext ω' i) j - targetModeRollout g i (g i (ξ_k i)) j‖
        _ ≤ L i ^ j * ‖ξNext ω' i - g i (ξ_k i)‖ :=
            norm_targetModeRollout_sub_le (hL_nn i hi) (hLip i hi) _ _ j
        _ ≤ L i ^ j * (ν * σ i 1) :=
            mul_le_mul_of_nonneg_left (hω_conf i hi) (pow_nonneg (hL_nn i hi) j)
    have hTri : predictedDistance (sys.egoOutputRollout x_k u (j + 1))
        (targetModeRollout g i (ξ_k i) (j + 1)) - L i ^ j * (ν * σ i 1) ≤
        predictedDistance (sys.egoOutputRollout xNext uPlus j)
          (targetModeRollout g i (ξNext ω' i) j) := by
      rw [hyEq]; simp only [predictedDistance_apply]
      linarith [norm_sub_le_norm_sub_add_norm_sub (sys.egoOutputRollout x_k u (j + 1))
        (targetModeRollout g i (ξNext ω' i) j) (targetModeRollout g i (ξ_k i) (j + 1))]
    rcases Nat.lt_or_eq_of_le (show j ≤ N - 1 by omega) with hj_lt | rfl
    · have hPrev := (hFeas.1 (j + 1) (by omega)).2.2.2.2.2 i (hSubActive hi)
      linarith [hShiftMargin i hi j hj_lt]
    · have hN_eq : N - 1 + 1 = N := by omega
      rw [hN_eq] at hTri
      linarith [hTermDist i hi]
  exact hConfNext.trans (measureReal_mono hSub)

/-- **Single-mode specialization of `thm_repaired_recursive_feasibility`**: once online
classification has pruned $\tilde{\mathcal{I}}_{k+1}$ to at most one mode (`nextActive.card ≤ 1`),
the single-mode one-step confidence event $\|\xi_{\mathrm{next}}(i_*) - \hat{\xi}_{i_*}(1)\|_2 \le
\nu \sigma_{i_*}(1)$ suffices directly for probabilistic recursive feasibility with probability at
least $1 - \omega - \sum_{j' \in \mathcal{I} \setminus \tilde{\mathcal{I}}_{k+1}}
\mathrm{classProb}(j')$. -/
theorem thm_repaired_recursive_feasibility_of_card_le_one
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {n_x n_u n_y : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : EgoVehicleSystem n_x n_u n_y) (law : PathTimingLaw)
    (g : I → EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_y)) {N : ℕ} (hN : 1 ≤ N)
    (active nextActive : Finset I) (hSubActive : nextActive ⊆ active) (hCard : nextActive.card ≤ 1)
    (classProb : I → ℝ) (dSafe dSafeNext : ℕ → ℝ) (dSigma dSigmaNext : I → ℕ → ℝ) (L : I → ℝ)
    (ν ω : ℝ) (σ : I → ℕ → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ) (ξ_k : I → EuclideanSpace ℝ (Fin n_y))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ)
    (iStar : Ω → I) (ξNext : Ω → I → EuclideanSpace ℝ (Fin n_y))
    (hInv : Dynamics.IsControlInvariantSet sys.step sys.stateSet sys.inputSet sys.terminalSet)
    (hTermOut : ∀ x ∈ sys.terminalSet, sys.egoOutput x ∈ sys.outputSet)
    (hLaw : law.IsForwardTimingLaw)
    (hFeas : IsMultiModeMPCFeasible sys law g N active dSafe dSigma x_k s_k ξ_k u u_s)
    (hL_nn : ∀ i ∈ nextActive, 0 ≤ L i)
    (hLip : ∀ i ∈ nextActive, ∀ x y, ‖g i x - g i y‖ ≤ L i * ‖x - y‖)
    (hShiftMargin : ∀ i ∈ nextActive, ∀ j < N - 1,
      referenceSafetyDistance (dSafeNext j) (dSigmaNext i j) + L i ^ j * (ν * σ i 1) ≤
        referenceSafetyDistance (dSafe (j + 1)) (dSigma i (j + 1)))
    (hTermDist : ∀ i ∈ nextActive,
      referenceSafetyDistance (dSafeNext (N - 1)) (dSigmaNext i (N - 1)) +
        L i ^ (N - 1) * (ν * σ i 1) ≤
        predictedDistance (sys.egoOutputRollout x_k u N) (targetModeRollout g i (ξ_k i) N))
    (hClass : SatisfiesClassificationBounds nextActive classProb
      (fun i ↦ P.real {ω' : Ω | iStar ω' = i}))
    (hMeasI : ∀ i : I, MeasurableSet {ω' : Ω | iStar ω' = i})
    (hConfSingle : 1 - ω ≤ P.real {ω' : Ω |
      ‖ξNext ω' (iStar ω') - targetModeRollout g (iStar ω') (ξ_k (iStar ω')) 1‖ ≤
        ν * σ (iStar ω') 1}) :
    ∃ (uPlus : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_sPlus : ℕ → ℝ),
      probConstraintSatisfactionBound ω nextActive classProb ≤
        P.real {ω' : Ω | IsMultiModeMPCFeasible sys law g N nextActive dSafeNext dSigmaNext
          (sys.step x_k (u 0)) (law.alpha s_k (u_s 0)) (ξNext ω') uPlus u_sPlus} := by
  obtain ⟨uPlus, u_sPlus, hDetStage, hDetTermX, hDetTermS⟩ :=
    exists_shifted_ego_path_feasible sys law g hN active dSafe dSigma x_k s_k ξ_k u u_s
      hInv hTermOut hLaw hFeas
  refine ⟨uPlus, u_sPlus, ?_⟩
  set xNext := sys.step x_k (u 0)
  set sNext := law.alpha s_k (u_s 0)
  set E_conf : Set Ω := {ω' : Ω |
    ‖ξNext ω' (iStar ω') - targetModeRollout g (iStar ω') (ξ_k (iStar ω')) 1‖ ≤
      ν * σ (iStar ω') 1}
  set E_act : Set Ω := {ω' : Ω | iStar ω' ∈ nextActive}
  set E_feas : Set Ω := {ω' : Ω |
    IsMultiModeMPCFeasible sys law g N nextActive dSafeNext dSigmaNext
      xNext sNext (ξNext ω') uPlus u_sPlus}
  have hSub : E_conf ∩ E_act ⊆ E_feas := by
    rintro ω' ⟨hω_conf, hω_act⟩
    refine ⟨fun j hj ↦ ?_, hDetTermX, hDetTermS⟩
    obtain ⟨hx, hy, hu, hus, hs, hyEq⟩ := hDetStage j hj
    refine ⟨hx, hy, hu, hus, hs, fun i hi ↦ ?_⟩
    have hi_eq : i = iStar ω' := Finset.card_le_one.mp hCard i hi (iStar ω') hω_act
    subst hi_eq
    have hShiftErr : ‖targetModeRollout g (iStar ω') (ξNext ω' (iStar ω')) j -
        targetModeRollout g (iStar ω') (ξ_k (iStar ω')) (j + 1)‖ ≤
        L (iStar ω') ^ j * (ν * σ (iStar ω') 1) := by
      rw [targetModeRollout_add_one g (iStar ω') (ξ_k (iStar ω')) j]
      calc ‖targetModeRollout g (iStar ω') (ξNext ω' (iStar ω')) j -
            targetModeRollout g (iStar ω') (g (iStar ω') (ξ_k (iStar ω'))) j‖
        _ ≤ L (iStar ω') ^ j * ‖ξNext ω' (iStar ω') - g (iStar ω') (ξ_k (iStar ω'))‖ :=
            norm_targetModeRollout_sub_le (hL_nn _ hi) (hLip _ hi) _ _ j
        _ ≤ L (iStar ω') ^ j * (ν * σ (iStar ω') 1) :=
            mul_le_mul_of_nonneg_left hω_conf (pow_nonneg (hL_nn _ hi) j)
    have hTri : predictedDistance (sys.egoOutputRollout x_k u (j + 1))
        (targetModeRollout g (iStar ω') (ξ_k (iStar ω')) (j + 1)) -
        L (iStar ω') ^ j * (ν * σ (iStar ω') 1) ≤
        predictedDistance (sys.egoOutputRollout xNext uPlus j)
          (targetModeRollout g (iStar ω') (ξNext ω' (iStar ω')) j) := by
      rw [hyEq]; simp only [predictedDistance_apply]
      linarith [norm_sub_le_norm_sub_add_norm_sub (sys.egoOutputRollout x_k u (j + 1))
        (targetModeRollout g (iStar ω') (ξNext ω' (iStar ω')) j)
        (targetModeRollout g (iStar ω') (ξ_k (iStar ω')) (j + 1))]
    rcases Nat.lt_or_eq_of_le (show j ≤ N - 1 by omega) with hj_lt | rfl
    · have hPrev := (hFeas.1 (j + 1) (by omega)).2.2.2.2.2 (iStar ω') (hSubActive hi)
      linarith [hShiftMargin (iStar ω') hi j hj_lt]
    · have hN_eq : N - 1 + 1 = N := by omega
      rw [hN_eq] at hTri
      linarith [hTermDist (iStar ω') hi]
  have hMeasAct : MeasurableSet E_act := by
    have hUnion : E_act = ⋃ i ∈ nextActive, {ω' : Ω | iStar ω' = i} := by ext ω'; simp [E_act]
    rw [hUnion]; exact Finset.measurableSet_biUnion nextActive fun i _ ↦ hMeasI i
  have hInterBound : P.real E_conf + P.real E_act - 1 ≤ P.real (E_conf ∩ E_act) := by
    have hUnionLe : P.real (E_conf ∪ E_act) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith [measureReal_union_add_inter (μ := P) (s := E_conf) hMeasAct]
  have hActLower : 1 - ∑ j' ∈ Finset.univ \ nextActive, classProb j' ≤ P.real E_act := by
    rw [measureReal_mem_finset_eq_sum' P iStar hMeasI nextActive]
    exact hClass.one_sub_sum_inactive_le_sum_active (sum_measureReal_eq_one' P iStar hMeasI)
  have hMono : P.real (E_conf ∩ E_act) ≤ P.real E_feas := measureReal_mono hSub
  simp only [probConstraintSatisfactionBound_apply]; linarith

end Papers.arxiv_2303_04725
