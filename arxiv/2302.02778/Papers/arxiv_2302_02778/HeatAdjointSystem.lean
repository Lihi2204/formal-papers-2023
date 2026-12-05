module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Løvbak, Frédéric Blondeel, Adam Lee,
   Lander Vanroye, Andreas Van Barel, Giovanni Samaey, "Reversible random number generation for
   adjoint Monte Carlo simulation of the heat equation", arXiv:2302.02778,
   https://arxiv.org/abs/2302.02778, DOI: https://doi.org/10.1007/978-3-031-59762-6_22. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2302_02778.AdjointWitness
public import Papers.arxiv_2302_02778.DiscreteAdjoint
public import Papers.arxiv_2302_02778.HeatControlModel
public import Papers.arxiv_2302_02778.ParticleEnsemble

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heat-Equation Particle Adjoint System and Reduced Design Gradient

This module formalizes the heat-transfer Monte Carlo particle constraint system, interior Fréchet
Jacobians, backward adjoint weight recursion, zero position-adjoint invariant, reduced design
gradient, non-degenerate KKT stationary point witness, and Section 2.1 index/quadrature errata
counterexamples from Emil Løvbak, Frédéric Blondeel, Adam Lee, Lander Vanroye, Andreas Van Barel,
and Giovanni Samaey, *Reversible random number generation for adjoint Monte Carlo simulation of
the heat equation* (`arXiv:2302.02778`). All theorems use standard Lean axioms.

## Main declarations

- `heatStepResidual`, `heatEnsembleResidual`, `heatForwardStates`,
  `heatEnsembleResidual_eq_zero_iff`, and `heatEnsembleResidual_eq_zero_iff_eq_heatForwardStates`:
  algebraic particle step residual, aggregated ensemble residual, and exact equivalence with
  `diffusionStep`, `weightUpdate`, `heatForwardPositions`, and `heatForwardWeights`.
- `heatBinnedField`, `piecewiseBinnedTemp`, `heatBinnedObjective`, `heatBinnedObjectiveFlat`, and
  `heatEnsembleResidualFlat`: particle-binned temperature field and discrete objective on
  structured and flattened state spaces.
- `heatSubdiagBlock`, `euclideanAdjoint_heatSubdiagBlock`,
  `hasDerivAt_heatStepResidual_one_pos_zero`, `hasFDerivAt_heatStepResidual_next`,
  `hasFDerivAt_heatStepResidual_prev`, `heatControlBlock`, `hasFDerivAt_heatBinnedObjective`, and
  `hasFDerivAt_heatEnsembleResidual`: exact interior $2 \times 2$ diagonal and sub-diagonal
  Jacobians (proving the bottom-left entry vanishes identically away from cell boundaries) and
  joint Fréchet derivatives of the binned objective and ensemble residual.
- `heatAdjointStates`, `heatAdjoint_kkt_iff`, `heatAdjoint_solves_kkt`, `heatAdjoint_X_eq_zero`,
  `heatAdjoint_W_last`, `heatAdjoint_W_castSucc`, `heatForwardStateBranch`,
  `differentiable_heatForwardStateBranch`, `heatReducedGradCLM`, and
  `heat_adjoint_reduced_hasFDerivAt`: unique KKT adjoint multipliers, $X^\ast_{p,\tau} \equiv 0$,
  terminal condition, reverse-time Monte Carlo recursion, smooth forward trajectory branch, and
  closed-form reduced objective Fréchet derivative without callback hypotheses.
- `witness_heat_adjoint_stationary`, `erratum_eq22_terminal_half_discrepancy`,
  `erratum_eq25_adjoint_index_discrepancy`, and `erratum_eq26_sum_range_discrepancy`:
  non-degenerate stationary heat-particle ensemble and compiling counterexamples to the three
  Section 2.1 statement discrepancies.

## Source correspondence

- Heat-transfer particle algebraic step residual and binned discrete objective: Section 2.1,
  eqs. (14)--(15) and (19) (`Loevbak.tex`, lines 183--205, 222--229).
- Block-diagonal and block-bidiagonal state Jacobians and zero bottom-left diagonal block entry
  from piecewise-constant cooling: Section 2.1, eqs. (20)--(21) and line 251 (`Loevbak.tex`,
  lines 230--252).
- Terminal adjoint condition, backward recursion, $X^\ast_{p,\tau} \equiv 0$, per-step control
  pairing, and total design gradient: Section 2.1, eqs. (22)--(26) (`Loevbak.tex`,
  lines 253--280).

## Formalization Notes

- Equation (22) (`Loevbak.tex`, line 258) omits the terminal trapezoid-rule factor `1 / 2` from
  eq. (14): the exact KKT terminal adjoint weight is
  $W^\ast_{p,T} = -\frac{1}{2}\Delta t\,\hat{\Theta}_T(X_{p,T})$ (`heatAdjoint_W_last`), whereas
  the unhalved $-\Delta t\,\hat{\Theta}_T(X_{p,T})$ violates the KKT adjoint equation
  (`erratum_eq22_terminal_half_discrepancy`).
- Equation (25) (`Loevbak.tex`, lines 272--275) pairs the step `τ → τ + 1` control sensitivity
  $\Delta t W_{p,\tau}\exp(-\Delta t\,\hat{u}'(X_{p,\tau+1}))\mathcal{I}_n(X_{p,\tau+1})$ with
  $W^\ast_{p,\tau}$ instead of the post-step multiplier $W^\ast_{p,\tau+1}$ (alongside 0-based
  cell indices $n = 0, \dots, N - 1$); substituting $W^\ast_{p,\tau}$ disagrees with both the
  per-step pairing and reduced objective derivative (`erratum_eq25_adjoint_index_discrepancy`).
- Equation (26) (`Loevbak.tex`, line 279, and similarly the state layout at line 161) sums over
  `p = 0, ..., P` (`P + 1` particle indices) instead of the `P` particles `p = 1, ..., P` in
  eqs. (13), (15), and (20); summing over `P + 1` particle indices disagrees with the `P`-particle
  reduced objective derivative (`erratum_eq26_sum_range_discrepancy`).
-/

public section

namespace Papers.arxiv_2302_02778

open scoped Topology

/-! ### Primal Heat-Particle Residual, Forward Trajectory, and Binned Objective -/

/-- Single-step algebraic residual $B_{p,\tau+1}(Y_{p,\tau+1}, Y_{p,\tau}; \hat{u})$ for
heat-transfer particle `p` at step `τ` (`Loevbak.tex`, eq. 19). -/
noncomputable def heatStepResidual (P T N : ℕ) (dx dt : ℝ) (xi : Fin P → Fin T → ℝ) :
    Fin P → Fin T → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin N → ℝ) → (Fin 2 → ℝ) :=
  fun p τ y_next y_prev u j ↦
    if j.1 = 0 then y_next 0 - y_prev 0 - Real.sqrt (2 * dt) * xi p τ
    else y_next 1 - y_prev 1 * Real.exp (-dt * piecewiseControl dx u (y_next 0))

/-- Unfolding identity for `heatStepResidual`. -/
theorem heatStepResidual_def (P T N : ℕ) (dx dt : ℝ) (xi : Fin P → Fin T → ℝ) :
    heatStepResidual P T N dx dt xi = fun p τ y_next y_prev u j ↦
      if j.1 = 0 then y_next 0 - y_prev 0 - Real.sqrt (2 * dt) * xi p τ
      else y_next 1 - y_prev 1 * Real.exp (-dt * piecewiseControl dx u (y_next 0)) := by rfl
/-- Position-coordinate evaluation of `heatStepResidual`. -/
@[simp, grind =] theorem heatStepResidual_apply_zero (P T N : ℕ) (dx dt : ℝ)
    (xi : Fin P → Fin T → ℝ) (p : Fin P) (τ : Fin T) (y_next y_prev : Fin 2 → ℝ) (u : Fin N → ℝ) :
    heatStepResidual P T N dx dt xi p τ y_next y_prev u 0 =
      y_next 0 - y_prev 0 - Real.sqrt (2 * dt) * xi p τ := by rfl
/-- Weight-coordinate evaluation of `heatStepResidual`. -/
@[simp, grind =] theorem heatStepResidual_apply_one (P T N : ℕ) (dx dt : ℝ)
    (xi : Fin P → Fin T → ℝ) (p : Fin P) (τ : Fin T) (y_next y_prev : Fin 2 → ℝ) (u : Fin N → ℝ) :
    heatStepResidual P T N dx dt xi p τ y_next y_prev u 1 =
      y_next 1 - y_prev 1 * Real.exp (-dt * piecewiseControl dx u (y_next 0)) := by rfl
/-- General coordinate evaluation of `heatStepResidual`. -/
theorem heatStepResidual_apply (P T N : ℕ) (dx dt : ℝ) (xi : Fin P → Fin T → ℝ)
    (p : Fin P) (τ : Fin T) (y_next y_prev : Fin 2 → ℝ) (u : Fin N → ℝ) (j : Fin 2) :
    heatStepResidual P T N dx dt xi p τ y_next y_prev u j =
      if j.1 = 0 then y_next 0 - y_prev 0 - Real.sqrt (2 * dt) * xi p τ
      else y_next 1 - y_prev 1 * Real.exp (-dt * piecewiseControl dx u (y_next 0)) := by rfl

/-- Aggregated `P`-particle, `T`-step heat constraint residual
$\hat{\mathcal{B}}(\hat{y}; \hat{u})$ via `ensembleResidual` (`Loevbak.tex`, eqs. 9, 19). -/
noncomputable def heatEnsembleResidual {P T N : ℕ} (dx dt : ℝ) (xi : Fin P → Fin T → ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (u : Fin N → ℝ) : ParticleStates P T 2 :=
  ensembleResidual (heatStepResidual P T N dx dt xi) y₀ y u

/-- Unfolding identity for `heatEnsembleResidual`. -/
theorem heatEnsembleResidual_def {P T N : ℕ} (dx dt : ℝ) (xi : Fin P → Fin T → ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) :
    heatEnsembleResidual (P := P) (T := T) (N := N) dx dt xi y₀ =
      ensembleResidual (heatStepResidual P T N dx dt xi) y₀ := by rfl
/-- Pointwise evaluation of `heatEnsembleResidual` at particle `p` and step `τ`. -/
@[simp, grind =] theorem heatEnsembleResidual_apply {P T N : ℕ} (dx dt : ℝ)
    (xi : Fin P → Fin T → ℝ) (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2)
    (u : Fin N → ℝ) (p : Fin P) (τ : Fin T) :
    heatEnsembleResidual dx dt xi y₀ y u p τ =
      heatStepResidual P T N dx dt xi p τ (y p τ) (fullTrajectory y₀ y p τ.castSucc) u := by
  rw [heatEnsembleResidual_def, ensembleResidual_eq_fullTrajectory, fullTrajectory_succ]

/-- Vanishing of `heatEnsembleResidual` is equivalent to every particle step obeying
`diffusionStep` on position (`j = 0`) and `weightUpdate` on weight (`j = 1`). -/
theorem heatEnsembleResidual_eq_zero_iff {P T N : ℕ} {dx dt : ℝ} {xi : Fin P → Fin T → ℝ}
    {y₀ : Fin P → (Fin 2 → ℝ)} {y : ParticleStates P T 2} {u : Fin N → ℝ} :
    heatEnsembleResidual dx dt xi y₀ y u = 0 ↔ ∀ (p : Fin P) (τ : Fin T),
      y p τ 0 = diffusionStep dt (fullTrajectory y₀ y p τ.castSucc 0) (xi p τ) ∧
      y p τ 1 = weightUpdate dt (piecewiseControl dx u) (y p τ 0)
        (fullTrajectory y₀ y p τ.castSucc 1) := by
  constructor
  · intro h p τ
    have h0 := congrFun (congrFun (congrFun h p) τ) 0
    have h1 := congrFun (congrFun (congrFun h p) τ) 1
    simp only [heatEnsembleResidual_apply, heatStepResidual_apply_zero,
      heatStepResidual_apply_one, Pi.zero_apply] at h0 h1
    rw [diffusionStep_apply, weightUpdate_apply]; exact ⟨by linarith, by linarith⟩
  · intro h; ext p τ j; obtain ⟨h0, h1⟩ := h p τ
    rw [diffusionStep_apply] at h0; rw [weightUpdate_apply] at h1
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, heatEnsembleResidual_apply,
      heatStepResidual_apply_zero, heatStepResidual_apply_one, Pi.zero_apply] <;> linarith

/-- Zero-extended step-increment sequence `ℕ → ℝ` associated to `Fin T → ℝ`. -/
def extendIncrements {T : ℕ} (xi : Fin T → ℝ) (k : ℕ) : ℝ :=
  if hk : k < T then xi ⟨k, hk⟩ else 0
/-- Unfolding identity for `extendIncrements`. -/
theorem extendIncrements_def {T : ℕ} (xi : Fin T → ℝ) :
    extendIncrements xi = fun k ↦ if hk : k < T then xi ⟨k, hk⟩ else 0 := by rfl
/-- Evaluation of `extendIncrements` on an in-bounds index `τ : Fin T`. -/
@[simp, grind =] theorem extendIncrements_val {T : ℕ} (xi : Fin T → ℝ) (τ : Fin T) :
    extendIncrements xi τ.1 = xi τ := by
  rw [extendIncrements_def]; simp only [τ.2, ↓reduceDIte, Fin.eta]

/-- Forward particle state ensemble generated from `y₀` and `xi` via `heatForwardPositions` and
`heatForwardWeights`. -/
noncomputable def heatForwardStates {P T N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (xi : Fin P → Fin T → ℝ) (u : Fin N → ℝ) : ParticleStates P T 2 :=
  fun p τ j ↦
    if j.1 = 0 then heatForwardPositions dt (y₀ p 0) (extendIncrements (xi p)) (τ.1 + 1)
    else heatForwardWeights dt (piecewiseControl dx u) (y₀ p 0) (y₀ p 1)
      (extendIncrements (xi p)) (τ.1 + 1)

/-- Unfolding identity for `heatForwardStates`. -/
theorem heatForwardStates_def {P T N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (xi : Fin P → Fin T → ℝ) :
    heatForwardStates (P := P) (T := T) (N := N) dx dt y₀ xi = fun u p τ j ↦
      if j.1 = 0 then heatForwardPositions dt (y₀ p 0) (extendIncrements (xi p)) (τ.1 + 1)
      else heatForwardWeights dt (piecewiseControl dx u) (y₀ p 0) (y₀ p 1)
        (extendIncrements (xi p)) (τ.1 + 1) := by rfl
/-- Position-coordinate evaluation of `heatForwardStates`. -/
@[simp, grind =] theorem heatForwardStates_apply_zero {P T N : ℕ} (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (xi : Fin P → Fin T → ℝ) (u : Fin N → ℝ) (p : Fin P) (τ : Fin T) :
    heatForwardStates dx dt y₀ xi u p τ 0 =
      heatForwardPositions dt (y₀ p 0) (extendIncrements (xi p)) (τ.1 + 1) := by rfl
/-- Weight-coordinate evaluation of `heatForwardStates`. -/
@[simp, grind =] theorem heatForwardStates_apply_one {P T N : ℕ} (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (xi : Fin P → Fin T → ℝ) (u : Fin N → ℝ) (p : Fin P) (τ : Fin T) :
    heatForwardStates dx dt y₀ xi u p τ 1 =
      heatForwardWeights dt (piecewiseControl dx u) (y₀ p 0) (y₀ p 1)
        (extendIncrements (xi p)) (τ.1 + 1) := by rfl

/-- Agreement of `fullTrajectory` on `heatForwardStates` with `heatForwardPositions` and
`heatForwardWeights` at every `t : Fin (T + 1)`. -/
theorem fullTrajectory_heatForwardStates {P T N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (xi : Fin P → Fin T → ℝ) (u : Fin N → ℝ) (p : Fin P) (t : Fin (T + 1)) :
    fullTrajectory y₀ (heatForwardStates dx dt y₀ xi u) p t 0 =
      heatForwardPositions dt (y₀ p 0) (extendIncrements (xi p)) t.1 ∧
    fullTrajectory y₀ (heatForwardStates dx dt y₀ xi u) p t 1 =
      heatForwardWeights dt (piecewiseControl dx u) (y₀ p 0) (y₀ p 1)
        (extendIncrements (xi p)) t.1 :=
  Fin.cases (by simp) (fun _ ↦ by simp) t

/-- Forward states `heatForwardStates` identically solve `heatEnsembleResidual = 0`. -/
theorem heatEnsembleResidual_heatForwardStates {P T N : ℕ} (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (xi : Fin P → Fin T → ℝ) (u : Fin N → ℝ) :
    heatEnsembleResidual dx dt xi y₀ (heatForwardStates dx dt y₀ xi u) u = 0 := by
  rw [heatEnsembleResidual_eq_zero_iff]; intro p τ
  obtain ⟨hx, hw⟩ := fullTrajectory_heatForwardStates dx dt y₀ xi u p τ.castSucc
  simp only [Fin.val_castSucc] at hx hw
  exact ⟨by rw [heatForwardStates_apply_zero, heatForwardPositions_succ, hx, extendIncrements_val],
    by rw [heatForwardStates_apply_one, heatForwardWeights_succ, heatForwardStates_apply_zero, hw]⟩

/-- Unique characterization of solutions to `heatEnsembleResidual = 0`. -/
theorem heatEnsembleResidual_eq_zero_iff_eq_heatForwardStates {P T N : ℕ} {dx dt : ℝ}
    {xi : Fin P → Fin T → ℝ} {y₀ : Fin P → (Fin 2 → ℝ)} {y : ParticleStates P T 2} {u : Fin N → ℝ} :
    heatEnsembleResidual dx dt xi y₀ y u = 0 ↔ y = heatForwardStates dx dt y₀ xi u := by
  constructor
  · intro h
    have h1 := heatEnsembleResidual_eq_zero_iff.mp h
    have h2 := heatEnsembleResidual_eq_zero_iff.mp
      (heatEnsembleResidual_heatForwardStates dx dt y₀ xi u)
    have hft : ∀ (p : Fin P) (t : Fin (T + 1)),
        fullTrajectory y₀ y p t = fullTrajectory y₀ (heatForwardStates dx dt y₀ xi u) p t := by
      intro p; refine Fin.induction (by simp) fun τ ih ↦ ?_
      ext j; fin_cases j <;> simp only [fullTrajectory_succ, Fin.zero_eta, Fin.mk_one,
        (h1 p τ).1, (h2 p τ).1, (h1 p τ).2, (h2 p τ).2, ih]
    ext p τ j; simpa [fullTrajectory_succ] using congrFun (hft p τ.succ) j
  · rintro rfl; exact heatEnsembleResidual_heatForwardStates dx dt y₀ xi u

/-- Particle-binned temperature grid $\hat{\Theta}_{\tau, n}$ (`Loevbak.tex`, eq. 15). -/
noncomputable def heatBinnedField {P T N : ℕ} (dx : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y : ParticleStates P T 2) : Fin (T + 1) → Fin N → ℝ :=
  fun t n ↦ binnedTemp dx (fun p ↦ fullTrajectory y₀ y p t 0)
    (fun p ↦ fullTrajectory y₀ y p t 1) n.1
/-- Unfolding identity for `heatBinnedField`. -/
theorem heatBinnedField_def {P T N : ℕ} (dx : ℝ) (y₀ : Fin P → (Fin 2 → ℝ)) :
    heatBinnedField (P := P) (T := T) (N := N) dx y₀ = fun y t n ↦
      binnedTemp dx (fun p ↦ fullTrajectory y₀ y p t 0)
        (fun p ↦ fullTrajectory y₀ y p t 1) n.1 := by rfl
/-- Pointwise evaluation of `heatBinnedField` at time `t` and cell `n`. -/
@[simp, grind =] theorem heatBinnedField_apply {P T N : ℕ} (dx : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y : ParticleStates P T 2) (t : Fin (T + 1)) (n : Fin N) :
    heatBinnedField dx y₀ y t n = binnedTemp dx (fun p ↦ fullTrajectory y₀ y p t 0)
      (fun p ↦ fullTrajectory y₀ y p t 1) n.1 := by rfl

/-- Piecewise-constant spatial evaluation $\hat{\Theta}_t(x)$ of `heatBinnedField`. -/
noncomputable def piecewiseBinnedTemp {P T : ℕ} (N : ℕ) (dx : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y : ParticleStates P T 2) (t : Fin (T + 1)) (x : ℝ) : ℝ :=
  ∑ n : Fin N, cellIndicator dx n.1 x * heatBinnedField dx y₀ y t n
/-- Unfolding identity for `piecewiseBinnedTemp`. -/
theorem piecewiseBinnedTemp_def {P T : ℕ} (N : ℕ) (dx : ℝ) (y₀ : Fin P → (Fin 2 → ℝ)) :
    piecewiseBinnedTemp (P := P) (T := T) N dx y₀ = fun y t x ↦
      ∑ n : Fin N, cellIndicator dx n.1 x * heatBinnedField dx y₀ y t n := by rfl
/-- Pointwise evaluation of `piecewiseBinnedTemp`. -/
@[simp, grind =] theorem piecewiseBinnedTemp_apply {P T : ℕ} (N : ℕ) (dx : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (t : Fin (T + 1)) (x : ℝ) :
    piecewiseBinnedTemp N dx y₀ y t x =
      ∑ n : Fin N, cellIndicator dx n.1 x * heatBinnedField dx y₀ y t n := by rfl
/-- Equality of `piecewiseBinnedTemp` and `piecewiseControl` on `heatBinnedField`. -/
theorem piecewiseBinnedTemp_eq_piecewiseControl {P T : ℕ} (N : ℕ) (dx : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (t : Fin (T + 1)) (x : ℝ) :
    piecewiseBinnedTemp N dx y₀ y t x =
      piecewiseControl dx (heatBinnedField (N := N) dx y₀ y t) x := by
  rw [piecewiseBinnedTemp_apply, piecewiseControl_apply]

/-- Stochastic particle-binned discrete cooling objective (`Loevbak.tex`, eqs. 14--15). -/
noncomputable def heatBinnedObjective {P T N : ℕ} (dx dt nu : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y : ParticleStates P T 2) (u : Fin N → ℝ) : ℝ :=
  heatDiscreteObjective dx dt nu (heatBinnedField dx y₀ y) u
/-- Unfolding identity for `heatBinnedObjective`. -/
theorem heatBinnedObjective_def {P T N : ℕ} (dx dt nu : ℝ) (y₀ : Fin P → (Fin 2 → ℝ)) :
    heatBinnedObjective (P := P) (T := T) (N := N) dx dt nu y₀ =
      fun y u ↦ heatDiscreteObjective dx dt nu (heatBinnedField dx y₀ y) u := by rfl
/-- Pointwise evaluation of `heatBinnedObjective`. -/
@[simp, grind =] theorem heatBinnedObjective_apply {P T N : ℕ} (dx dt nu : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (u : Fin N → ℝ) :
    heatBinnedObjective dx dt nu y₀ y u =
      heatDiscreteObjective dx dt nu (heatBinnedField dx y₀ y) u := by rfl
/-- Nonnegativity of `heatBinnedObjective` for `0 ≤ dx`, `0 ≤ dt`, and `0 ≤ nu`. -/
theorem heatBinnedObjective_nonneg {P T N : ℕ} {dx dt nu : ℝ} (hdx : 0 ≤ dx) (hdt : 0 ≤ dt)
    (hnu : 0 ≤ nu) (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (u : Fin N → ℝ) :
    0 ≤ heatBinnedObjective dx dt nu y₀ y u := by
  rw [heatBinnedObjective_apply]
  exact heatDiscreteObjective_nonneg hdx hdt hnu (heatBinnedField dx y₀ y) u

/-- Flattened coordinate form of `heatBinnedObjective` interfacing with `discreteLagrangian`. -/
noncomputable def heatBinnedObjectiveFlat {P T N : ℕ} (dx dt nu : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y_flat : Fin (P * T * 2) → ℝ) (u : Fin N → ℝ) : ℝ :=
  heatBinnedObjective dx dt nu y₀ ((flattenStatesCLE P T 2).symm y_flat) u
/-- Unfolding identity for `heatBinnedObjectiveFlat`. -/
theorem heatBinnedObjectiveFlat_def {P T N : ℕ} (dx dt nu : ℝ) (y₀ : Fin P → (Fin 2 → ℝ)) :
    heatBinnedObjectiveFlat (P := P) (T := T) (N := N) dx dt nu y₀ = fun y_flat u ↦
      heatBinnedObjective dx dt nu y₀ ((flattenStatesCLE P T 2).symm y_flat) u := by rfl
/-- Pointwise evaluation of `heatBinnedObjectiveFlat`. -/
@[simp, grind =] theorem heatBinnedObjectiveFlat_apply {P T N : ℕ} (dx dt nu : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y_flat : Fin (P * T * 2) → ℝ) (u : Fin N → ℝ) :
    heatBinnedObjectiveFlat dx dt nu y₀ y_flat u =
      heatBinnedObjective dx dt nu y₀ ((flattenStatesCLE P T 2).symm y_flat) u := by rfl

/-- Flattened coordinate form of `heatEnsembleResidual` interfacing with `discreteLagrangian`. -/
noncomputable def heatEnsembleResidualFlat {P T N : ℕ} (dx dt : ℝ) (xi : Fin P → Fin T → ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y_flat : Fin (P * T * 2) → ℝ) (u : Fin N → ℝ) :
    Fin (P * T * 2) → ℝ :=
  flattenStatesCLE P T 2 (heatEnsembleResidual dx dt xi y₀ ((flattenStatesCLE P T 2).symm y_flat) u)
/-- Unfolding identity for `heatEnsembleResidualFlat`. -/
theorem heatEnsembleResidualFlat_def {P T N : ℕ} (dx dt : ℝ) (xi : Fin P → Fin T → ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) :
    heatEnsembleResidualFlat (P := P) (T := T) (N := N) dx dt xi y₀ = fun y_flat u ↦
      flattenStatesCLE P T 2
        (heatEnsembleResidual dx dt xi y₀ ((flattenStatesCLE P T 2).symm y_flat) u) := by rfl
/-- Pointwise evaluation of `heatEnsembleResidualFlat`. -/
@[simp, grind =] theorem heatEnsembleResidualFlat_apply {P T N : ℕ} (dx dt : ℝ)
    (xi : Fin P → Fin T → ℝ) (y₀ : Fin P → (Fin 2 → ℝ)) (y_flat : Fin (P * T * 2) → ℝ)
    (u : Fin N → ℝ) :
    heatEnsembleResidualFlat dx dt xi y₀ y_flat u = flattenStatesCLE P T 2
      (heatEnsembleResidual dx dt xi y₀ ((flattenStatesCLE P T 2).symm y_flat) u) := by rfl

/-! ### Exact Interior Fréchet Derivatives and Zero Bottom-Left Jacobian Entry -/

private noncomputable def piecewiseControlCLM (dx : ℝ) (N : ℕ) (x : ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ n : Fin N, cellIndicator dx n.1 x •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n

private lemma piecewiseControlCLM_apply (dx : ℝ) (N : ℕ) (x : ℝ) (w : Fin N → ℝ) :
    piecewiseControlCLM dx N x w = piecewiseControl dx w x := by
  simp only [piecewiseControlCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, piecewiseControl_apply,
    cellIndicator_apply]

private lemma eventually_cellIndicator_eq_of_not_boundary {dx : ℝ} {N : ℕ} {x : ℝ}
    (hx : ¬ IsCellBoundary dx N x) :
    ∀ᶠ y in 𝓝 x, ∀ n : Fin N, cellIndicator dx n.1 y = cellIndicator dx n.1 x := by
  rw [Filter.eventually_all]; intro n
  have hlo : x ≠ (n.1 : ℝ) * dx := fun heq ↦ hx (isCellBoundary_iff.mpr ⟨n.1, n.2.le, heq⟩)
  have hhi : x ≠ ((n.1 : ℝ) + 1) * dx := fun heq ↦
    hx (isCellBoundary_iff.mpr ⟨n.1 + 1, Nat.succ_le_of_lt n.2, by push_cast; exact heq⟩)
  obtain ⟨s, hs, c, hc⟩ := exists_nhds_cellIndicator_eq_const dx n.1 hlo hhi
  exact Filter.eventually_of_mem hs fun y hy ↦ (hc y hy).trans (hc x (mem_of_mem_nhds hs)).symm

private lemma hasFDerivAt_particleStates {P T d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → ParticleStates P T d} {Φ' : E →L[ℝ] ParticleStates P T d} {x : E}
    (h : ∀ (p : Fin P) (τ : Fin T) (j : Fin d),
      HasFDerivAt (fun z ↦ Φ z p τ j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ (Fin d → ℝ)) τ).comp
            ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin P ↦ Fin T → (Fin d → ℝ)) p).comp Φ'))) x) :
    HasFDerivAt Φ Φ' x :=
  hasFDerivAt_pi'' fun p ↦ hasFDerivAt_pi'' fun τ ↦ hasFDerivAt_pi'' fun j ↦ h p τ j

private lemma sum_flattenStatesCLE_mul {P T d : ℕ} (a b : ParticleStates P T d) :
    ∑ i : Fin (P * T * d), flattenStatesCLE P T d a i * flattenStatesCLE P T d b i =
      ∑ p : Fin P, ∑ τ : Fin T, ∑ j : Fin d, a p τ j * b p τ j := by
  rw [Fintype.sum_equiv (particleIndexEquiv P T d).symm _
    (fun ptj : (Fin P × Fin T) × Fin d ↦ a ptj.1.1 ptj.1.2 ptj.2 * b ptj.1.1 ptj.1.2 ptj.2)
    (fun idx ↦ by rw [flattenStatesCLE_apply, flattenStatesCLE_apply]),
    Fintype.sum_prod_type, Fintype.sum_prod_type]

/-- Off-diagonal $2 \times 2$ sub-diagonal Jacobian block
$\mathrm{diag}(-1, -\exp(-\Delta t\,\hat{u}'(X_{p,\tau+1})))$ (`Loevbak.tex`, eq. 21). -/
noncomputable def heatSubdiagBlock (dx dt : ℝ) {N : ℕ} (x_next : ℝ) (u : Fin N → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin 2 ↦
    if j.1 = 0 then -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
    else (-Real.exp (-dt * piecewiseControl dx u x_next)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
/-- Unfolding identity for `heatSubdiagBlock`. -/
theorem heatSubdiagBlock_def (dx dt : ℝ) {N : ℕ} (x_next : ℝ) (u : Fin N → ℝ) :
    (heatSubdiagBlock dx dt x_next u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = fun v j ↦
      if j.1 = 0 then -v 0 else -Real.exp (-dt * piecewiseControl dx u x_next) * v 1 := by
  ext v j; fin_cases j <;> rfl
/-- Position-coordinate evaluation of `heatSubdiagBlock`. -/
@[simp, grind =] theorem heatSubdiagBlock_apply_zero (dx dt : ℝ) {N : ℕ} (x_next : ℝ)
    (u : Fin N → ℝ) (v : Fin 2 → ℝ) : heatSubdiagBlock dx dt x_next u v 0 = -v 0 := by rfl
/-- Weight-coordinate evaluation of `heatSubdiagBlock`. -/
@[simp, grind =] theorem heatSubdiagBlock_apply_one (dx dt : ℝ) {N : ℕ} (x_next : ℝ)
    (u : Fin N → ℝ) (v : Fin 2 → ℝ) : heatSubdiagBlock dx dt x_next u v 1 =
      -Real.exp (-dt * piecewiseControl dx u x_next) * v 1 := by rfl
/-- Symmetry of the diagonal $2 \times 2$ operator `heatSubdiagBlock` under `euclideanAdjoint`. -/
@[simp, grind =] theorem euclideanAdjoint_heatSubdiagBlock (dx dt : ℝ) {N : ℕ} (x_next : ℝ)
    (u : Fin N → ℝ) :
    euclideanAdjoint (heatSubdiagBlock dx dt x_next u) = heatSubdiagBlock dx dt x_next u := by
  ext v j; rw [euclideanAdjoint_apply, Fin.sum_univ_two]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, heatSubdiagBlock_apply_zero,
    heatSubdiagBlock_apply_one, Pi.single_apply, zero_ne_one, one_ne_zero, ↓reduceIte] <;> ring

/-- The bottom-left entry $\partial (B_{p,\tau+1})_1 / \partial X_{p,\tau+1}$ of the diagonal
step Jacobian vanishes identically away from spatial cell boundaries (`Loevbak.tex`, line 251). -/
theorem hasDerivAt_heatStepResidual_one_pos_zero {P T N : ℕ} {dx : ℝ} (hdx : 0 < dx)
    (dt : ℝ) (xi : Fin P → Fin T → ℝ) (p : Fin P) (τ : Fin T) (x_next w_next : ℝ)
    (y_prev : Fin 2 → ℝ) (u' : Fin N → ℝ) (hx : ¬ IsCellBoundary dx N x_next) :
    HasDerivAt (fun x : ℝ ↦
      heatStepResidual P T N dx dt xi p τ (fun j ↦ if j.1 = 0 then x else w_next) y_prev u' 1)
      0 x_next := by
  have hexp := ((hasDerivAt_piecewiseControl_zero hdx u' hx).const_mul (-dt)).exp
  rw [show (fun x : ℝ ↦
      heatStepResidual P T N dx dt xi p τ (fun j ↦ if j.1 = 0 then x else w_next) y_prev u' 1) =
      fun x ↦ w_next - y_prev 1 * Real.exp (-dt * piecewiseControl dx u' x) by ext x; simp]
  convert (hasDerivAt_const x_next w_next).sub (hexp.const_mul (y_prev 1)) using 1; ring

/-- At any interior particle position (`0 < dx`, `¬ IsCellBoundary dx N (y_next 0)`), the
post-step map `z ↦ heatStepResidual P T N dx dt xi p τ z y_prev u'` has Fréchet derivative
`ContinuousLinearMap.id ℝ (Fin 2 → ℝ)` (`Loevbak.tex`, eq. 20 and line 251). -/
theorem hasFDerivAt_heatStepResidual_next {P T N : ℕ} {dx : ℝ} (hdx : 0 < dx)
    (dt : ℝ) (xi : Fin P → Fin T → ℝ) (p : Fin P) (τ : Fin T) (y_next y_prev : Fin 2 → ℝ)
    (u' : Fin N → ℝ) (hx : ¬ IsCellBoundary dx N (y_next 0)) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ heatStepResidual P T N dx dt xi p τ z y_prev u')
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) y_next := by
  refine hasFDerivAt_pi'' fun j ↦ ?_; fin_cases j
  · simp only [Fin.zero_eta, heatStepResidual_apply_zero, ContinuousLinearMap.comp_id]
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
      (x := y_next)).sub_const (y_prev 0)).sub_const (Real.sqrt (2 * dt) * xi p τ)
  · simp only [Fin.mk_one, heatStepResidual_apply_one, ContinuousLinearMap.comp_id]
    obtain ⟨s, hs, c, hc⟩ := exists_nhds_piecewiseControl_eq_const hdx u' hx
    have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      0).continuous.continuousAt (x := y_next)
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
      (x := y_next)).sub_const
      (y_prev 1 * Real.exp (-dt * piecewiseControl dx u' (y_next 0)))).congr_of_eventuallyEq
      (by filter_upwards [hp0.eventually_mem hs] with z hz
          dsimp; rw [hc (z 0) hz, hc (y_next 0) (mem_of_mem_nhds hs)])

/-- For any particle state, `z ↦ heatStepResidual P T N dx dt xi p τ y_next z u'` has Fréchet
derivative `heatSubdiagBlock dx dt (y_next 0) u'` (`Loevbak.tex`, eq. 21). -/
theorem hasFDerivAt_heatStepResidual_prev (P T N : ℕ) (dx dt : ℝ) (xi : Fin P → Fin T → ℝ)
    (p : Fin P) (τ : Fin T) (y_next y_prev : Fin 2 → ℝ) (u' : Fin N → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ heatStepResidual P T N dx dt xi p τ y_next z u')
      (heatSubdiagBlock dx dt (y_next 0) u') y_prev := by
  rw [show (fun z : Fin 2 → ℝ ↦ heatStepResidual P T N dx dt xi p τ y_next z u') =
      fun z ↦ heatSubdiagBlock dx dt (y_next 0) u' z +
        heatStepResidual P T N dx dt xi p τ y_next 0 u' by
    ext z j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, heatStepResidual_apply_zero,
      heatStepResidual_apply_one, Pi.add_apply, heatSubdiagBlock_apply_zero,
      heatSubdiagBlock_apply_one, Pi.zero_apply] <;> ring]
  exact (heatSubdiagBlock dx dt (y_next 0) u').hasFDerivAt.add_const _

/-- Control Jacobian operator $\partial \hat{\mathcal{B}} / \partial \hat{u}$ on structured
particle states `ParticleStates P T 2` (`Loevbak.tex`, eq. 25). -/
noncomputable def heatControlBlock (P T N : ℕ) (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y : ParticleStates P T 2) (u : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ParticleStates P T 2 :=
  ContinuousLinearMap.pi fun p : Fin P ↦ ContinuousLinearMap.pi fun τ : Fin T ↦
    ContinuousLinearMap.pi fun j : Fin 2 ↦
      if j.1 = 0 then 0
      else (dt * fullTrajectory y₀ y p τ.castSucc 1 *
        Real.exp (-dt * piecewiseControl dx u (y p τ 0))) • piecewiseControlCLM dx N (y p τ 0)
/-- Unfolding identity for `heatControlBlock`. -/
theorem heatControlBlock_def (P T N : ℕ) (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y : ParticleStates P T 2) (u : Fin N → ℝ) :
    (heatControlBlock P T N dx dt y₀ y u : (Fin N → ℝ) → ParticleStates P T 2) = fun w p τ j ↦
      if j.1 = 0 then 0
      else dt * fullTrajectory y₀ y p τ.castSucc 1 *
        Real.exp (-dt * piecewiseControl dx u (y p τ 0)) * piecewiseControl dx w (y p τ 0) := by
  ext w p τ j; fin_cases j <;> [rfl; exact congrArg (_ * ·) (piecewiseControlCLM_apply dx N _ w)]
/-- Position-coordinate evaluation of `heatControlBlock`. -/
@[simp, grind =] theorem heatControlBlock_apply_zero (P T N : ℕ) (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (u w : Fin N → ℝ) (p : Fin P)
    (τ : Fin T) : heatControlBlock P T N dx dt y₀ y u w p τ 0 = 0 := by rfl
/-- Weight-coordinate evaluation of `heatControlBlock`. -/
@[simp, grind =] theorem heatControlBlock_apply_one (P T N : ℕ) (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (u w : Fin N → ℝ) (p : Fin P)
    (τ : Fin T) : heatControlBlock P T N dx dt y₀ y u w p τ 1 =
      dt * fullTrajectory y₀ y p τ.castSucc 1 *
        Real.exp (-dt * piecewiseControl dx u (y p τ 0)) * piecewiseControl dx w (y p τ 0) := by
  rw [heatControlBlock_def]; rfl

/-- Riesz gradient state $\nabla_y \hat{\mathcal{J}} \in \mathrm{ParticleStates}\ P\ T\ 2$ of
`heatBinnedObjective` across `N` spatial cells at an interior configuration `y`. -/
noncomputable def heatBinnedObjectiveStateGrad {P T : ℕ} (N : ℕ) (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) : ParticleStates P T 2 :=
  fun p τ j ↦ if j.1 = 0 then 0
    else dt * trapezoidTimeWeight T τ.succ * piecewiseBinnedTemp N dx y₀ y τ.succ (y p τ 0)
/-- Unfolding identity for `heatBinnedObjectiveStateGrad`. -/
theorem heatBinnedObjectiveStateGrad_def {P T : ℕ} (N : ℕ) (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ)) :
    heatBinnedObjectiveStateGrad (P := P) (T := T) N dx dt y₀ = fun y p τ j ↦
      if j.1 = 0 then 0
      else dt * trapezoidTimeWeight T τ.succ * piecewiseBinnedTemp N dx y₀ y τ.succ (y p τ 0) := by
  rfl
/-- Position-coordinate evaluation of `heatBinnedObjectiveStateGrad`. -/
@[simp, grind =] theorem heatBinnedObjectiveStateGrad_apply_zero {P T : ℕ} (N : ℕ) (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (p : Fin P) (τ : Fin T) :
    heatBinnedObjectiveStateGrad N dx dt y₀ y p τ 0 = 0 := by rfl
/-- Weight-coordinate evaluation of `heatBinnedObjectiveStateGrad`. -/
@[simp, grind =] theorem heatBinnedObjectiveStateGrad_apply_one {P T : ℕ} (N : ℕ) (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (p : Fin P) (τ : Fin T) :
    heatBinnedObjectiveStateGrad N dx dt y₀ y p τ 1 =
      dt * trapezoidTimeWeight T τ.succ * piecewiseBinnedTemp N dx y₀ y τ.succ (y p τ 0) := by rfl

/-- Flattened state Fréchet derivative functional $\partial_y \hat{\mathcal{J}}$ of
`heatBinnedObjectiveFlat` across `N` spatial cells at an interior particle configuration `y`. -/
noncomputable def heatBinnedObjectiveYDeriv {P T : ℕ} (N : ℕ) (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) : (Fin (P * T * 2) → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin (P * T * 2), flattenStatesCLE P T 2 (heatBinnedObjectiveStateGrad N dx dt y₀ y) i •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (P * T * 2) ↦ ℝ) i
/-- Unfolding identity for `heatBinnedObjectiveYDeriv`. -/
theorem heatBinnedObjectiveYDeriv_def {P T : ℕ} (N : ℕ) (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) :
    heatBinnedObjectiveYDeriv N dx dt y₀ y = ∑ i : Fin (P * T * 2),
      flattenStatesCLE P T 2 (heatBinnedObjectiveStateGrad N dx dt y₀ y) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (P * T * 2) ↦ ℝ) i := by rfl

private lemma heatBinnedObjectiveYDeriv_eq_sum {P T : ℕ} (N : ℕ) (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (v_flat : Fin (P * T * 2) → ℝ) :
    heatBinnedObjectiveYDeriv N dx dt y₀ y v_flat = ∑ p : Fin P, ∑ τ : Fin T, ∑ j : Fin 2,
      heatBinnedObjectiveStateGrad N dx dt y₀ y p τ j *
        (flattenStatesCLE P T 2).symm v_flat p τ j := by
  rw [heatBinnedObjectiveYDeriv_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  conv_lhs => enter [2, i]; rw [← (flattenStatesCLE P T 2).apply_symm_apply v_flat]
  exact sum_flattenStatesCLE_mul _ _

/-- Explicit coordinate sum evaluation of `heatBinnedObjectiveYDeriv`. -/
@[simp, grind =] theorem heatBinnedObjectiveYDeriv_apply {P T : ℕ} (N : ℕ) (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (v_flat : Fin (P * T * 2) → ℝ) :
    heatBinnedObjectiveYDeriv N dx dt y₀ y v_flat = ∑ p : Fin P, ∑ τ : Fin T,
      dt * trapezoidTimeWeight T τ.succ *
        (∑ n : Fin N, cellIndicator dx n.1 (y p τ 0) * heatBinnedField dx y₀ y τ.succ n) *
        (flattenStatesCLE P T 2).symm v_flat p τ 1 := by
  rw [heatBinnedObjectiveYDeriv_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Fin.sum_univ_two, heatBinnedObjectiveStateGrad_apply_zero, zero_mul, zero_add,
    heatBinnedObjectiveStateGrad_apply_one, piecewiseBinnedTemp_apply]

/-- Flattened state Jacobian $\partial_y \hat{\mathcal{B}}$ on `Fin (P * T * 2) → ℝ`, conjugating
`blockBidiagForwardCLM (fun p τ ↦ heatSubdiagBlock dx dt (y p τ 0) u)` by `flattenStatesCLE`. -/
noncomputable def heatEnsembleStateJacobian {P T N : ℕ} (dx dt : ℝ)
    (y : ParticleStates P T 2) (u : Fin N → ℝ) :
    (Fin (P * T * 2) → ℝ) →L[ℝ] (Fin (P * T * 2) → ℝ) :=
  (flattenStatesCLE P T 2).toContinuousLinearMap.comp
    ((blockBidiagForwardCLM (fun p τ ↦ heatSubdiagBlock dx dt (y p τ 0) u)).comp
      (flattenStatesCLE P T 2).symm.toContinuousLinearMap)
/-- Unfolding identity for `heatEnsembleStateJacobian`. -/
theorem heatEnsembleStateJacobian_def {P T N : ℕ} (dx dt : ℝ)
    (y : ParticleStates P T 2) (u : Fin N → ℝ) :
    heatEnsembleStateJacobian dx dt y u = (flattenStatesCLE P T 2).toContinuousLinearMap.comp
      ((blockBidiagForwardCLM (fun p τ ↦ heatSubdiagBlock dx dt (y p τ 0) u)).comp
        (flattenStatesCLE P T 2).symm.toContinuousLinearMap) := by rfl
/-- Pointwise evaluation of `heatEnsembleStateJacobian`. -/
@[simp, grind =] theorem heatEnsembleStateJacobian_apply {P T N : ℕ} (dx dt : ℝ)
    (y : ParticleStates P T 2) (u : Fin N → ℝ) (v_flat : Fin (P * T * 2) → ℝ) :
    heatEnsembleStateJacobian dx dt y u v_flat = flattenStatesCLE P T 2
      (blockBidiagForward (fun p τ ↦ heatSubdiagBlock dx dt (y p τ 0) u)
        ((flattenStatesCLE P T 2).symm v_flat)) := by rfl

/-- Flattened control Jacobian $\partial_u \hat{\mathcal{B}}$ composing `flattenStatesCLE` with
`heatControlBlock`. -/
noncomputable def heatEnsembleControlJacobian {P T N : ℕ} (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (u : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin (P * T * 2) → ℝ) :=
  (flattenStatesCLE P T 2).toContinuousLinearMap.comp (heatControlBlock P T N dx dt y₀ y u)
/-- Unfolding identity for `heatEnsembleControlJacobian`. -/
theorem heatEnsembleControlJacobian_def {P T N : ℕ} (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (u : Fin N → ℝ) :
    heatEnsembleControlJacobian dx dt y₀ y u =
      (flattenStatesCLE P T 2).toContinuousLinearMap.comp
        (heatControlBlock P T N dx dt y₀ y u) := by rfl
/-- Pointwise evaluation of `heatEnsembleControlJacobian`. -/
@[simp, grind =] theorem heatEnsembleControlJacobian_apply {P T N : ℕ} (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y : ParticleStates P T 2) (u w : Fin N → ℝ) :
    heatEnsembleControlJacobian dx dt y₀ y u w =
      flattenStatesCLE P T 2 (heatControlBlock P T N dx dt y₀ y u w) := by rfl

private noncomputable def heatBinnedFieldDeriv {P T N : ℕ} (dx : ℝ)
    (y' : ParticleStates P T 2) : ParticleStates P T 2 →L[ℝ] (Fin (T + 1) → Fin N → ℝ) :=
  ContinuousLinearMap.pi fun t : Fin (T + 1) ↦ ContinuousLinearMap.pi fun n : Fin N ↦
    Fin.cases 0 (fun τ ↦ ∑ p : Fin P, ((1 / dx) * cellIndicator dx n.1 (y' p τ 0)) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ (Fin 2 → ℝ)) τ).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin P ↦ Fin T → (Fin 2 → ℝ)) p)))) t

private lemma hasFDerivAt_heatBinnedField {P T N : ℕ} (dx : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y' : ParticleStates P T 2)
    (hint : ∀ (p : Fin P) (τ : Fin T), ¬ IsCellBoundary dx N (y' p τ 0)) :
    HasFDerivAt (heatBinnedField (N := N) dx y₀) (heatBinnedFieldDeriv dx y') y' := by
  have hall : ∀ᶠ z in 𝓝 y', ∀ (p : Fin P) (τ : Fin T) (n : Fin N),
      cellIndicator dx n.1 (z p τ 0) = cellIndicator dx n.1 (y' p τ 0) := by
    rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro τ
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ (Fin 2 → ℝ)) τ).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin P ↦ Fin T → (Fin 2 → ℝ)) p))).continuous.continuousAt.eventually
      (eventually_cellIndicator_eq_of_not_boundary (hint p τ))
  refine ((heatBinnedFieldDeriv dx y').hasFDerivAt.add_const
    (heatBinnedField dx y₀ y' - heatBinnedFieldDeriv dx y' y')).congr_of_eventuallyEq ?_
  filter_upwards [hall] with z hz
  ext t n; refine Fin.cases (by simp [heatBinnedFieldDeriv]) (fun τ ↦ ?_) t
  simp only [heatBinnedField_apply, fullTrajectory_succ, binnedTemp_apply, Pi.add_apply,
    Pi.sub_apply, heatBinnedFieldDeriv, ContinuousLinearMap.pi_apply, Fin.cases_succ,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  linarith [show ∑ p : Fin P, (1 / dx) * cellIndicator dx n.1 (z p τ 0) * z p τ 1 =
      ∑ p : Fin P, (1 / dx) * cellIndicator dx n.1 (y' p τ 0) * z p τ 1 from
    Finset.sum_congr rfl fun p _ ↦ by rw [hz p τ n]]

/-- Exact joint Fréchet derivative of `heatBinnedObjectiveFlat` on
`(Fin (P * T * 2) → ℝ) × (Fin N → ℝ)` at any interior particle configuration (`0 < dx`,
`∀ p τ, ¬ IsCellBoundary dx N (y' p τ 0)`). -/
theorem hasFDerivAt_heatBinnedObjective {P T N : ℕ} {dx : ℝ} (hdx : 0 < dx) (dt nu : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y' : ParticleStates P T 2) (u' : Fin N → ℝ)
    (hint : ∀ (p : Fin P) (τ : Fin T), ¬ IsCellBoundary dx N (y' p τ 0)) :
    HasFDerivAt (Function.uncurry (heatBinnedObjectiveFlat dx dt nu y₀))
      ((heatBinnedObjectiveYDeriv N dx dt y₀ y').coprod (heatDiscreteObjectiveUDeriv dx nu u'))
      (flattenStatesCLE P T 2 y', u') := by
  let y'_flat := flattenStatesCLE P T 2 y'
  have hsymm_eq : (flattenStatesCLE P T 2).symm y'_flat = y' :=
    (flattenStatesCLE P T 2).symm_apply_apply y'
  have hfst := (flattenStatesCLE P T 2).symm.toContinuousLinearMap.hasFDerivAt.comp (y'_flat, u')
    (ContinuousLinearMap.fst ℝ (Fin (P * T * 2) → ℝ) (Fin N → ℝ)).hasFDerivAt
  have hpair := ((hasFDerivAt_heatBinnedField (N := N) dx y₀
    ((flattenStatesCLE P T 2).symm y'_flat) (hsymm_eq ▸ hint)).comp (y'_flat, u') hfst).prodMk
    (ContinuousLinearMap.snd ℝ (Fin (P * T * 2) → ℝ) (Fin N → ℝ)).hasFDerivAt
  have hcomp := (hasFDerivAt_heatDiscreteObjective (T := T) (N := N) dx dt nu
    (heatBinnedField dx y₀ ((flattenStatesCLE P T 2).symm y'_flat)) u').comp (y'_flat, u') hpair
  change HasFDerivAt (Function.uncurry (heatBinnedObjectiveFlat dx dt nu y₀)) _ (y'_flat, u')
    at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun ⟨v_flat, w⟩ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hsymm_eq,
    ContinuousLinearMap.coprod_apply, ContinuousLinearEquiv.coe_coe,
    heatDiscreteObjectiveThetaDeriv_apply, heatBinnedObjectiveYDeriv_apply]
  congr 1; rw [Fin.sum_univ_succ, show ∑ n : Fin N, dt * trapezoidTimeWeight T 0 * dx *
    heatBinnedField dx y₀ y' 0 n *
    heatBinnedFieldDeriv dx y' ((flattenStatesCLE P T 2).symm v_flat) 0 n = 0 by
      simp [heatBinnedFieldDeriv], zero_add]
  have hstep (τ : Fin T) (n : Fin N) :
      dt * trapezoidTimeWeight T τ.succ * dx * heatBinnedField dx y₀ y' τ.succ n *
        heatBinnedFieldDeriv dx y' ((flattenStatesCLE P T 2).symm v_flat) τ.succ n =
      ∑ p : Fin P, dt * trapezoidTimeWeight T τ.succ *
        (cellIndicator dx n.1 (y' p τ 0) * heatBinnedField dx y₀ y' τ.succ n) *
        (flattenStatesCLE P T 2).symm v_flat p τ 1 := by
    simp only [heatBinnedFieldDeriv, ContinuousLinearMap.pi_apply, Fin.cases_succ,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by field_simp [hdx.ne']
  simp_rw [hstep]; rw [Finset.sum_congr rfl fun τ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]

private lemma hasFDerivAt_heatEnsembleResidual_states {P T N : ℕ} {dx : ℝ} (_hdx : 0 < dx)
    (dt : ℝ) (xi : Fin P → Fin T → ℝ) (y₀ : Fin P → (Fin 2 → ℝ)) (y' : ParticleStates P T 2)
    (u' : Fin N → ℝ) (hint : ∀ (p : Fin P) (τ : Fin T), ¬ IsCellBoundary dx N (y' p τ 0)) :
    HasFDerivAt (Function.uncurry (heatEnsembleResidual (N := N) dx dt xi y₀))
      ((blockBidiagForwardCLM (fun p τ ↦ heatSubdiagBlock dx dt (y' p τ 0) u')).coprod
        (heatControlBlock P T N dx dt y₀ y' u')) (y', u') := by
  let coordCLM (p : Fin P) (τ : Fin T) (j : Fin 2) :
      ParticleStates P T 2 × (Fin N → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ (Fin 2 → ℝ)) τ).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P ↦ Fin T → (Fin 2 → ℝ)) p).comp
          (ContinuousLinearMap.fst ℝ (ParticleStates P T 2) (Fin N → ℝ))))
  let prevCLM (p : Fin P) (τ : Fin T) (j : Fin 2) :
      ParticleStates P T 2 × (Fin N → ℝ) →L[ℝ] ℝ :=
    if h : τ.1 = 0 then 0
    else coordCLM p ⟨τ.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) τ.2⟩ j
  have hprev (p : Fin P) (τ : Fin T) (j : Fin 2) :
      HasFDerivAt (fun z : ParticleStates P T 2 × (Fin N → ℝ) ↦
        fullTrajectory y₀ z.1 p τ.castSucc j) (prevCLM p τ j) (y', u') := by
    by_cases hτ : τ.1 = 0
    · rw [show (fun z : ParticleStates P T 2 × (Fin N → ℝ) ↦
        fullTrajectory y₀ z.1 p τ.castSucc j) = fun _ ↦ y₀ p j by
          ext z; simp [show τ.castSucc = 0 from Fin.ext hτ]]
      simpa [prevCLM, hτ] using hasFDerivAt_const (y₀ p j) (y', u')
    · let τp : Fin T := ⟨τ.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hτ) Nat.one_pos) τ.2⟩
      rw [show (fun z : ParticleStates P T 2 × (Fin N → ℝ) ↦
        fullTrajectory y₀ z.1 p τ.castSucc j) = coordCLM p τp j by
          ext z; simp [show τ.castSucc = τp.succ from Fin.ext (by simp [τp]; omega), coordCLM]]
      simpa [prevCLM, hτ, τp] using (coordCLM p τp j).hasFDerivAt (x := (y', u'))
  refine hasFDerivAt_particleStates fun p τ j ↦ ?_
  fin_cases j
  · simp only [Fin.zero_eta]
    have hd := (((coordCLM p τ 0).hasFDerivAt (x := (y', u'))).sub (hprev p τ 0)).sub_const
      (Real.sqrt (2 * dt) * xi p τ)
    change HasFDerivAt (fun z : ParticleStates P T 2 × (Fin N → ℝ) ↦
      (coordCLM p τ 0 z - fullTrajectory y₀ z.1 p τ.castSucc 0) - Real.sqrt (2 * dt) * xi p τ) _
      (y', u') at hd
    rw [show (fun z : ParticleStates P T 2 × (Fin N → ℝ) ↦
      (coordCLM p τ 0 z - fullTrajectory y₀ z.1 p τ.castSucc 0) - Real.sqrt (2 * dt) * xi p τ) =
      fun z ↦ Function.uncurry (heatEnsembleResidual dx dt xi y₀) z p τ 0 by
        ext z; simp [Function.uncurry, coordCLM]] at hd
    exact hd.congr_fderiv (ContinuousLinearMap.ext fun ⟨v, w⟩ ↦ by
      by_cases hτ : τ.1 = 0 <;>
        simp [blockBidiagForward_def, prevCLM, coordCLM, hτ, sub_eq_add_neg])
  · simp only [Fin.mk_one]
    let uLin : ParticleStates P T 2 × (Fin N → ℝ) →L[ℝ] ℝ := (-dt) •
      ((piecewiseControlCLM dx N (y' p τ 0)).comp
        (ContinuousLinearMap.snd ℝ (ParticleStates P T 2) (Fin N → ℝ)))
    have harg (z : ParticleStates P T 2 × (Fin N → ℝ)) :
        -dt * piecewiseControl dx z.2 (y' p τ 0) = uLin z := by
      simp [uLin, piecewiseControlCLM_apply]
    have hexp : HasFDerivAt (fun z : ParticleStates P T 2 × (Fin N → ℝ) ↦
        Real.exp (-dt * piecewiseControl dx z.2 (y' p τ 0)))
        (Real.exp (-dt * piecewiseControl dx u' (y' p τ 0)) • uLin) (y', u') := by
      rw [show (fun z : ParticleStates P T 2 × (Fin N → ℝ) ↦
        Real.exp (-dt * piecewiseControl dx z.2 (y' p τ 0))) = fun z ↦ Real.exp (uLin z) by
          ext z; rw [harg], harg (y', u')]
      exact (uLin.hasFDerivAt (x := (y', u'))).exp
    refine ((((coordCLM p τ 1).hasFDerivAt (x := (y', u'))).sub
      ((hprev p τ 1).mul hexp)).congr_of_eventuallyEq ?_).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v, w⟩ ↦ ?_)
    · filter_upwards [(coordCLM p τ 0).continuous.continuousAt.eventually
        (eventually_cellIndicator_eq_of_not_boundary (hint p τ))] with z hz
      dsimp only [Function.uncurry, Pi.sub_apply, Pi.mul_apply, coordCLM]
      rw [heatEnsembleResidual_apply, heatStepResidual_apply_one, show piecewiseControl dx z.2
        (z.1 p τ 0) = piecewiseControl dx z.2 (y' p τ 0) by
          rw [piecewiseControl_apply, piecewiseControl_apply]
          exact Finset.sum_congr rfl fun n _ ↦ by
            rw [show cellIndicator dx n.1 (z.1 p τ 0) = cellIndicator dx n.1 (y' p τ 0) from hz n]]
      rfl
    · by_cases hτ : τ.1 = 0
      · simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
          ContinuousLinearMap.proj_apply, coe_blockBidiagForwardCLM, Pi.add_apply,
          heatControlBlock_apply_one, blockBidiagForward_def, prevCLM, coordCLM, uLin, hτ,
          show τ.castSucc = 0 from Fin.ext hτ, ↓reduceDIte, zero_apply, mul_zero, add_zero,
          fullTrajectory_zero, piecewiseControlCLM_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd']; ring
      · let τp : Fin T :=
          ⟨τ.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hτ) Nat.one_pos) τ.2⟩
        simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
          ContinuousLinearMap.proj_apply, coe_blockBidiagForwardCLM, Pi.add_apply,
          heatControlBlock_apply_one, blockBidiagForward_def, prevCLM, coordCLM, uLin, hτ,
          show τ.castSucc = τp.succ from Fin.ext (by simp [τp]; omega), ↓reduceDIte,
          fullTrajectory_succ, heatSubdiagBlock_apply_one, piecewiseControlCLM_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', τp]; ring

/-- Exact joint Fréchet derivative of `heatEnsembleResidualFlat` on
`(Fin (P * T * 2) → ℝ) × (Fin N → ℝ)` at any interior particle configuration (`0 < dx`,
`∀ p τ, ¬ IsCellBoundary dx N (y' p τ 0)`). -/
theorem hasFDerivAt_heatEnsembleResidual {P T N : ℕ} {dx : ℝ} (hdx : 0 < dx) (dt : ℝ)
    (xi : Fin P → Fin T → ℝ) (y₀ : Fin P → (Fin 2 → ℝ)) (y' : ParticleStates P T 2)
    (u' : Fin N → ℝ) (hint : ∀ (p : Fin P) (τ : Fin T), ¬ IsCellBoundary dx N (y' p τ 0)) :
    HasFDerivAt (Function.uncurry (heatEnsembleResidualFlat dx dt xi y₀))
      ((heatEnsembleStateJacobian dx dt y' u').coprod
        (heatEnsembleControlJacobian dx dt y₀ y' u')) (flattenStatesCLE P T 2 y', u') := by
  let y'_flat := flattenStatesCLE P T 2 y'
  have hsymm_eq : (flattenStatesCLE P T 2).symm y'_flat = y' :=
    (flattenStatesCLE P T 2).symm_apply_apply y'
  have hpair := ((flattenStatesCLE P T 2).symm.toContinuousLinearMap.hasFDerivAt.comp (y'_flat, u')
    (ContinuousLinearMap.fst ℝ (Fin (P * T * 2) → ℝ) (Fin N → ℝ)).hasFDerivAt).prodMk
    (ContinuousLinearMap.snd ℝ (Fin (P * T * 2) → ℝ) (Fin N → ℝ)).hasFDerivAt
  have hres : HasFDerivAt (Function.uncurry (heatEnsembleResidual (N := N) dx dt xi y₀))
      ((blockBidiagForwardCLM (fun p τ ↦ heatSubdiagBlock dx dt (y' p τ 0) u')).coprod
        (heatControlBlock P T N dx dt y₀ y' u')) ((flattenStatesCLE P T 2).symm y'_flat, u') :=
    hsymm_eq ▸ hasFDerivAt_heatEnsembleResidual_states hdx dt xi y₀ y' u' hint
  have hcomp := (flattenStatesCLE P T 2).toContinuousLinearMap.hasFDerivAt.comp
    (y'_flat, u') (hres.comp (y'_flat, u') hpair)
  change HasFDerivAt (Function.uncurry (heatEnsembleResidualFlat dx dt xi y₀)) _ (y'_flat, u')
    at hcomp
  exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun ⟨v_flat, w⟩ ↦ by ext idx; simp)

/-! ### Adjoint Terminal Condition, Backward Recursion, `X* ≡ 0`, and Design Gradient -/

/-- Adjoint particle multipliers computed via `blockBidiagBackwardSolve` against
`-heatBinnedObjectiveStateGrad` (`Loevbak.tex`, eqs. 22--24). -/
noncomputable def heatAdjointStates {P T N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y' : ParticleStates P T 2) (u' : Fin N → ℝ) : ParticleStates P T 2 :=
  blockBidiagBackwardSolve (fun p τ ↦ heatSubdiagBlock dx dt (y' p τ 0) u')
    (-heatBinnedObjectiveStateGrad N dx dt y₀ y')
/-- Unfolding identity for `heatAdjointStates`. -/
theorem heatAdjointStates_def {P T N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y' : ParticleStates P T 2) (u' : Fin N → ℝ) :
    heatAdjointStates dx dt y₀ y' u' =
      blockBidiagBackwardSolve (fun p τ ↦ heatSubdiagBlock dx dt (y' p τ 0) u')
        (-heatBinnedObjectiveStateGrad N dx dt y₀ y') := by rfl

/-- Exact characterization of the KKT adjoint equation: `lam_flat` solves
$\partial_y \hat{\mathcal{J}} + (\partial_y \hat{\mathcal{B}})^\top \lambda = 0$ if and only if
`lam_flat = flattenStatesCLE P T 2 (heatAdjointStates dx dt y₀ y' u')`. -/
theorem heatAdjoint_kkt_iff {P T N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y' : ParticleStates P T 2) (u' : Fin N → ℝ) (lam_flat : Fin (P * T * 2) → ℝ) :
    (∀ v : Fin (P * T * 2) → ℝ, heatBinnedObjectiveYDeriv N dx dt y₀ y' v +
      ∑ i : Fin (P * T * 2), lam_flat i * heatEnsembleStateJacobian dx dt y' u' v i = 0) ↔
      lam_flat = flattenStatesCLE P T 2 (heatAdjointStates dx dt y₀ y' u') := by
  let C := fun (p : Fin P) (τ : Fin T) ↦ heatSubdiagBlock dx dt (y' p τ 0) u'
  let lam := (flattenStatesCLE P T 2).symm lam_flat
  let g := heatBinnedObjectiveStateGrad N dx dt y₀ y' + blockBidiagBackward C lam
  have hpairing (v : Fin (P * T * 2) → ℝ) :
      heatBinnedObjectiveYDeriv N dx dt y₀ y' v +
        ∑ i : Fin (P * T * 2), lam_flat i * heatEnsembleStateJacobian dx dt y' u' v i =
      ∑ p : Fin P, ∑ τ : Fin T, ∑ j : Fin 2, g p τ j * (flattenStatesCLE P T 2).symm v p τ j := by
    have hsum : ∑ i : Fin (P * T * 2), lam_flat i * heatEnsembleStateJacobian dx dt y' u' v i =
        ∑ p : Fin P, ∑ τ : Fin T, ∑ j : Fin 2,
          blockBidiagBackward C lam p τ j * (flattenStatesCLE P T 2).symm v p τ j := by
      conv_lhs => rw [← (flattenStatesCLE P T 2).apply_symm_apply lam_flat]
      simp only [heatEnsembleStateJacobian_apply]
      rw [sum_flattenStatesCLE_mul, inner_blockBidiagForward_eq_inner_blockBidiagBackward]
    rw [hsum, heatBinnedObjectiveYDeriv_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [g]; ring
  constructor
  · intro hkkt
    have hv := hkkt (flattenStatesCLE P T 2 g)
    rw [hpairing, ContinuousLinearEquiv.symm_apply_apply] at hv
    have hbwd : blockBidiagBackward C lam = -heatBinnedObjectiveStateGrad N dx dt y₀ y' := by
      ext p τ j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦ Finset.sum_nonneg fun τ' _ ↦
        Finset.sum_nonneg fun j' _ ↦ mul_self_nonneg (g p' τ' j')).mp hv p (Finset.mem_univ p)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun τ' _ ↦ Finset.sum_nonneg fun j' _ ↦
        mul_self_nonneg (g p τ' j')).mp h1 τ (Finset.mem_univ τ)
      have h3 := mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        mul_self_nonneg (g p τ j')).mp h2 j (Finset.mem_univ j))
      simp only [g, Pi.add_apply, Pi.neg_apply] at h3 ⊢; linarith
    rw [← (flattenStatesCLE P T 2).apply_symm_apply lam_flat]
    exact congrArg (flattenStatesCLE P T 2) (((blockBidiagBackward_eq_iff C lam _).mp hbwd).trans
      (heatAdjointStates_def dx dt y₀ y' u').symm)
  · rintro rfl v
    have hbwd : blockBidiagBackward C lam = -heatBinnedObjectiveStateGrad N dx dt y₀ y' := by
      change blockBidiagBackward C ((flattenStatesCLE P T 2).symm
        (flattenStatesCLE P T 2 (heatAdjointStates dx dt y₀ y' u'))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply, heatAdjointStates_def]
      exact blockBidiagBackward_blockBidiagBackwardSolve C _
    rw [hpairing]
    exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun τ _ ↦
      Finset.sum_eq_zero fun j _ ↦ by simp [g, hbwd]

/-- Flattened `heatAdjointStates` solves the KKT adjoint equation. -/
theorem heatAdjoint_solves_kkt {P T N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y' : ParticleStates P T 2) (u' : Fin N → ℝ) (v : Fin (P * T * 2) → ℝ) :
    heatBinnedObjectiveYDeriv N dx dt y₀ y' v + ∑ i : Fin (P * T * 2),
      flattenStatesCLE P T 2 (heatAdjointStates dx dt y₀ y' u') i *
        heatEnsembleStateJacobian dx dt y' u' v i = 0 :=
  (heatAdjoint_kkt_iff dx dt y₀ y' u' _).mpr rfl v

/-- Repaired terminal adjoint weight condition (`Loevbak.tex`, eq. 22 with trapezoid factor
`1 / 2`): $W^\ast_{p, T'+1} = -\frac{1}{2}\Delta t\,\hat{\Theta}_{T'+1}(X_{p, T'+1})$. -/
theorem heatAdjoint_W_last {P T' N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y' : ParticleStates P (T' + 1) 2) (u' : Fin N → ℝ) (p : Fin P) :
    heatAdjointStates dx dt y₀ y' u' p (Fin.last T') 1 =
      -(1 / 2 : ℝ) * dt *
        piecewiseBinnedTemp N dx y₀ y' (Fin.last (T' + 1)) (y' p (Fin.last T') 0) := by
  let C := fun (q : Fin P) (τ : Fin (T' + 1)) ↦ heatSubdiagBlock dx dt (y' q τ 0) u'
  have hbwd := congrFun (congrFun (congrFun
    (blockBidiagBackward_blockBidiagBackwardSolve C (-heatBinnedObjectiveStateGrad N dx dt y₀ y'))
    p) (Fin.last T')) 1
  rw [blockBidiagBackward_apply_last] at hbwd
  simp only [Pi.neg_apply, heatBinnedObjectiveStateGrad_apply_one, Fin.succ_last,
    trapezoidTimeWeight_last] at hbwd
  rw [heatAdjointStates_def, hbwd]; ring

/-- Reverse-time adjoint Monte Carlo weight recursion (`Loevbak.tex`, eqs. 23--24):
$W^\ast_{p, k+1} = \exp(-\Delta t\,\hat{u}'(X_{p, k+2})) W^\ast_{p, k+2} -
\Delta t\,\hat{\Theta}_{k+1}(X_{p, k+1})$. -/
theorem heatAdjoint_W_castSucc {P T' N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y' : ParticleStates P (T' + 1) 2) (u' : Fin N → ℝ) (p : Fin P) (k : Fin T') :
    heatAdjointStates dx dt y₀ y' u' p k.castSucc 1 =
      Real.exp (-dt * piecewiseControl dx u' (y' p k.succ 0)) *
        heatAdjointStates dx dt y₀ y' u' p k.succ 1 -
      dt * piecewiseBinnedTemp N dx y₀ y' k.castSucc.succ (y' p k.castSucc 0) := by
  let C := fun (q : Fin P) (τ : Fin (T' + 1)) ↦ heatSubdiagBlock dx dt (y' q τ 0) u'
  have hbwd := congrFun (congrFun (congrFun
    (blockBidiagBackward_blockBidiagBackwardSolve C (-heatBinnedObjectiveStateGrad N dx dt y₀ y'))
    p) k.castSucc) 1
  rw [blockBidiagBackward_apply_castSucc] at hbwd
  simp only [C, Pi.add_apply, euclideanAdjoint_heatSubdiagBlock, heatSubdiagBlock_apply_one,
    Pi.neg_apply, heatBinnedObjectiveStateGrad_apply_one,
    trapezoidTimeWeight_interior (by simp : 0 < k.castSucc.succ.1) (Nat.succ_lt_succ k.2)] at hbwd
  rw [heatAdjointStates_def]; linarith

/-- Identical vanishing of all position adjoint multipliers $X^\ast_{p,\tau} \equiv 0$
(`Loevbak.tex`, line 265). -/
theorem heatAdjoint_X_eq_zero {P T N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y' : ParticleStates P T 2) (u' : Fin N → ℝ) (p : Fin P) (τ : Fin T) :
    heatAdjointStates dx dt y₀ y' u' p τ 0 = 0 := by
  let zeroStates : ParticleStates P T 2 := fun q σ j ↦
    if j.1 = 0 then 0 else heatAdjointStates dx dt y₀ y' u' q σ 1
  suffices h : zeroStates = heatAdjointStates dx dt y₀ y' u' by
    simpa [zeroStates] using (congrFun (congrFun (congrFun h p) τ) 0).symm
  let C := fun (q : Fin P) (σ : Fin T) ↦ heatSubdiagBlock dx dt (y' q σ 0) u'
  have hbwd_all := blockBidiagBackward_blockBidiagBackwardSolve C
    (-heatBinnedObjectiveStateGrad N dx dt y₀ y')
  rw [← heatAdjointStates_def] at hbwd_all
  refine ((blockBidiagBackward_eq_iff C zeroStates _).mp ?_).trans
    (heatAdjointStates_def dx dt y₀ y' u').symm
  cases T with
  | zero => ext q σ; exact Fin.elim0 σ
  | succ T' =>
      ext q σ j; refine Fin.lastCases ?_ (fun k ↦ ?_) σ
      · rw [blockBidiagBackward_apply_last]; fin_cases j
        · simp [zeroStates]
        · simpa [zeroStates] using congrFun (congrFun (congrFun hbwd_all q) (Fin.last T')) 1
      · rw [blockBidiagBackward_apply_castSucc]; fin_cases j
        · simp [C, zeroStates]
        · simpa [C, zeroStates] using congrFun (congrFun (congrFun hbwd_all q) k.castSucc) 1

/-- Repaired per-step control-adjoint inner-product pairing (`Loevbak.tex`, eq. 25). -/
theorem heatStep_control_adjoint_pairing {P T N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y' : ParticleStates P T 2) (u' w : Fin N → ℝ) (p : Fin P) (τ : Fin T) :
    ∑ j : Fin 2, heatAdjointStates dx dt y₀ y' u' p τ j *
        heatControlBlock P T N dx dt y₀ y' u' w p τ j =
      ∑ n : Fin N, dt * fullTrajectory y₀ y' p τ.castSucc 1 *
        Real.exp (-dt * piecewiseControl dx u' (y' p τ 0)) *
        cellIndicator dx n.1 (y' p τ 0) * heatAdjointStates dx dt y₀ y' u' p τ 1 * w n := by
  rw [Fin.sum_univ_two, heatControlBlock_apply_zero, mul_zero, zero_add,
    heatControlBlock_apply_one, piecewiseControl_apply dx w, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Flattened forward trajectory branch solving `heatEnsembleResidualFlat = 0` for every `u`. -/
noncomputable def heatForwardStateBranch {P T N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (xi : Fin P → Fin T → ℝ) (u : Fin N → ℝ) : Fin (P * T * 2) → ℝ :=
  flattenStatesCLE P T 2 (heatForwardStates dx dt y₀ xi u)
/-- Unfolding identity for `heatForwardStateBranch`. -/
theorem heatForwardStateBranch_def {P T N : ℕ} (dx dt : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (xi : Fin P → Fin T → ℝ) :
    heatForwardStateBranch (P := P) (T := T) (N := N) dx dt y₀ xi =
      fun u ↦ flattenStatesCLE P T 2 (heatForwardStates dx dt y₀ xi u) := by rfl
/-- Pointwise evaluation of `heatForwardStateBranch`. -/
@[simp, grind =] theorem heatForwardStateBranch_apply {P T N : ℕ} (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (xi : Fin P → Fin T → ℝ) (u : Fin N → ℝ) :
    heatForwardStateBranch dx dt y₀ xi u =
      flattenStatesCLE P T 2 (heatForwardStates dx dt y₀ xi u) := by rfl
/-- `heatForwardStateBranch` satisfies `heatEnsembleResidualFlat = 0` identically for all `u`. -/
theorem heatEnsembleResidualFlat_heatForwardStateBranch {P T N : ℕ} (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (xi : Fin P → Fin T → ℝ) (u : Fin N → ℝ) :
    heatEnsembleResidualFlat dx dt xi y₀ (heatForwardStateBranch dx dt y₀ xi u) u = 0 := by
  rw [heatEnsembleResidualFlat_apply, heatForwardStateBranch_apply,
    ContinuousLinearEquiv.symm_apply_apply, heatEnsembleResidual_heatForwardStates, map_zero]

private noncomputable def heatForwardStatesDeriv {P T N : ℕ} (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (xi : Fin P → Fin T → ℝ) (u' : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] ParticleStates P T 2 :=
  ContinuousLinearMap.pi fun p : Fin P ↦ ContinuousLinearMap.pi fun τ : Fin T ↦
    ContinuousLinearMap.pi fun j : Fin 2 ↦
      if j.1 = 0 then 0
      else (heatForwardStates dx dt y₀ xi u' p τ 1 * (-dt)) • ∑ k : Fin (τ.1 + 1),
        piecewiseControlCLM dx N
          (heatForwardPositions dt (y₀ p 0) (extendIncrements (xi p)) (k.1 + 1))

private noncomputable def heatForwardStateBranchDeriv {P T N : ℕ} (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (xi : Fin P → Fin T → ℝ) (u' : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin (P * T * 2) → ℝ) :=
  (flattenStatesCLE P T 2).toContinuousLinearMap.comp (heatForwardStatesDeriv dx dt y₀ xi u')

private lemma hasFDerivAt_heatForwardStateBranch {P T N : ℕ} (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (xi : Fin P → Fin T → ℝ) (u' : Fin N → ℝ) :
    HasFDerivAt (heatForwardStateBranch dx dt y₀ xi)
      (heatForwardStateBranchDeriv dx dt y₀ xi u') u' := by
  refine (flattenStatesCLE P T 2).toContinuousLinearMap.hasFDerivAt.comp u'
    (hasFDerivAt_particleStates fun p τ j ↦ ?_)
  fin_cases j
  · simp only [Fin.zero_eta, heatForwardStates_apply_zero]
    exact (hasFDerivAt_const _ u').congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [heatForwardStatesDeriv])
  · simp only [Fin.mk_one, heatForwardStates_apply_one]
    let sumCLM : (Fin N → ℝ) →L[ℝ] ℝ := (-dt) • ∑ k : Fin (τ.1 + 1), piecewiseControlCLM dx N
      (heatForwardPositions dt (y₀ p 0) (extendIncrements (xi p)) (k.1 + 1))
    have hsum_eq (u : Fin N → ℝ) :
        heatForwardWeights dt (piecewiseControl dx u) (y₀ p 0) (y₀ p 1)
          (extendIncrements (xi p)) (τ.1 + 1) = y₀ p 1 * Real.exp (sumCLM u) := by
      rw [heatForwardWeights_eq_exp_sum]; congr 2
      simp [sumCLM, piecewiseControlCLM_apply]
    rw [funext hsum_eq]
    refine ((sumCLM.hasFDerivAt (x := u')).exp.const_mul (y₀ p 1)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    have hw_u' : heatForwardStates dx dt y₀ xi u' p τ 1 = y₀ p 1 * Real.exp (sumCLM u') := by
      rw [heatForwardStates_apply_one, hsum_eq]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, heatForwardStatesDeriv,
      Fin.val_one, one_ne_zero, ↓reduceIte, hw_u', sumCLM, FunLike.coe_sum, Finset.sum_apply,
      piecewiseControlCLM_apply]; ring

/-- Everywhere Fréchet differentiability of `heatForwardStateBranch` with respect to `u`. -/
theorem differentiable_heatForwardStateBranch {P T N : ℕ} (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (xi : Fin P → Fin T → ℝ) :
    Differentiable ℝ (heatForwardStateBranch (N := N) dx dt y₀ xi) := fun u' ↦
  (hasFDerivAt_heatForwardStateBranch dx dt y₀ xi u').differentiableAt

/-- Continuous linear functional representing the reduced objective Fréchet derivative (and
Lagrangian design partial derivative) in repaired eqs. (25)--(26). -/
noncomputable def heatReducedGradCLM {P T N : ℕ} (dx dt nu : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y' : ParticleStates P T 2) (u' : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ n : Fin N, (nu * dx * u' n + ∑ p : Fin P, ∑ τ : Fin T,
    dt * fullTrajectory y₀ y' p τ.castSucc 1 * Real.exp (-dt * piecewiseControl dx u' (y' p τ 0)) *
      cellIndicator dx n.1 (y' p τ 0) * heatAdjointStates dx dt y₀ y' u' p τ 1) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n
/-- Unfolding identity for `heatReducedGradCLM`. -/
theorem heatReducedGradCLM_def {P T N : ℕ} (dx dt nu : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y' : ParticleStates P T 2) (u' : Fin N → ℝ) :
    heatReducedGradCLM dx dt nu y₀ y' u' =
      ∑ n : Fin N, (nu * dx * u' n + ∑ p : Fin P, ∑ τ : Fin T,
        dt * fullTrajectory y₀ y' p τ.castSucc 1 *
          Real.exp (-dt * piecewiseControl dx u' (y' p τ 0)) *
          cellIndicator dx n.1 (y' p τ 0) * heatAdjointStates dx dt y₀ y' u' p τ 1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n := by rfl
/-- Pointwise evaluation of `heatReducedGradCLM`. -/
@[simp, grind =] theorem heatReducedGradCLM_apply {P T N : ℕ} (dx dt nu : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (y' : ParticleStates P T 2) (u' w : Fin N → ℝ) :
    heatReducedGradCLM dx dt nu y₀ y' u' w =
      ∑ n : Fin N, (nu * dx * u' n + ∑ p : Fin P, ∑ τ : Fin T,
        dt * fullTrajectory y₀ y' p τ.castSucc 1 *
          Real.exp (-dt * piecewiseControl dx u' (y' p τ 0)) *
          cellIndicator dx n.1 (y' p τ 0) * heatAdjointStates dx dt y₀ y' u' p τ 1) * w n := by
  rw [heatReducedGradCLM_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- Agreement of the KKT Lagrangian design partial derivative with `heatReducedGradCLM`. -/
theorem heatLagrangian_design_deriv_eq {P T N : ℕ} (dx dt nu : ℝ) (y₀ : Fin P → (Fin 2 → ℝ))
    (y' : ParticleStates P T 2) (u' w : Fin N → ℝ) :
    heatDiscreteObjectiveUDeriv dx nu u' w + ∑ i : Fin (P * T * 2),
      flattenStatesCLE P T 2 (heatAdjointStates dx dt y₀ y' u') i *
        heatEnsembleControlJacobian dx dt y₀ y' u' w i =
      heatReducedGradCLM dx dt nu y₀ y' u' w := by
  simp only [heatEnsembleControlJacobian_apply]; rw [sum_flattenStatesCLE_mul]
  have hstep_sum : (∑ p : Fin P, ∑ τ : Fin T, ∑ j : Fin 2,
      heatAdjointStates dx dt y₀ y' u' p τ j * heatControlBlock P T N dx dt y₀ y' u' w p τ j) =
      ∑ n : Fin N, (∑ p : Fin P, ∑ τ : Fin T,
        dt * fullTrajectory y₀ y' p τ.castSucc 1 *
          Real.exp (-dt * piecewiseControl dx u' (y' p τ 0)) *
          cellIndicator dx n.1 (y' p τ 0) * heatAdjointStates dx dt y₀ y' u' p τ 1) * w n := by
    simp_rw [heatStep_control_adjoint_pairing]
    rw [Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_mul ..).symm
  rw [hstep_sum, heatDiscreteObjectiveUDeriv_apply, heatReducedGradCLM_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Reduced discrete adjoint gradient theorem for the heat-equation particle ensemble (repaired
eqs. 25--26): for any primal solution `y'` (`heatEnsembleResidual dx dt xi y₀ y' u' = 0`) with
interior positions (`0 < dx`, `∀ p τ, ¬ IsCellBoundary dx N (y' p τ 0)`), the reduced objective
along `heatForwardStateBranch` has Fréchet derivative `heatReducedGradCLM dx dt nu y₀ y' u'` at
`u'` with zero callback hypotheses. -/
theorem heat_adjoint_reduced_hasFDerivAt {P T N : ℕ} {dx : ℝ} (hdx : 0 < dx) (dt nu : ℝ)
    (xi : Fin P → Fin T → ℝ) (y₀ : Fin P → (Fin 2 → ℝ)) (y' : ParticleStates P T 2)
    (u' : Fin N → ℝ) (hy' : heatEnsembleResidual dx dt xi y₀ y' u' = 0)
    (hint : ∀ (p : Fin P) (τ : Fin T), ¬ IsCellBoundary dx N (y' p τ 0)) :
    HasFDerivAt (fun u ↦ heatBinnedObjective dx dt nu y₀
      ((flattenStatesCLE P T 2).symm (heatForwardStateBranch dx dt y₀ xi u)) u)
      (heatReducedGradCLM dx dt nu y₀ y' u') u' := by
  have hbranch_u' : heatForwardStateBranch dx dt y₀ xi u' = flattenStatesCLE P T 2 y' := by
    rw [heatForwardStateBranch_apply,
      ← heatEnsembleResidual_eq_zero_iff_eq_heatForwardStates.mp hy']
  have hJ := hasFDerivAt_heatBinnedObjective hdx dt nu y₀ y' u' hint
  have hB := hasFDerivAt_heatEnsembleResidual hdx dt xi y₀ y' u' hint
  rw [← hbranch_u'] at hJ hB
  refine (adjoint_reduced_hasFDerivAt
    (heatBinnedObjectiveFlat dx dt nu y₀) (heatEnsembleResidualFlat dx dt xi y₀)
    (heatForwardStateBranch dx dt y₀ xi) (heatForwardStateBranchDeriv dx dt y₀ xi u')
    (heatBinnedObjectiveYDeriv N dx dt y₀ y') (heatDiscreteObjectiveUDeriv dx nu u')
    (heatEnsembleStateJacobian dx dt y' u') (heatEnsembleControlJacobian dx dt y₀ y' u')
    u' (flattenStatesCLE P T 2 (heatAdjointStates dx dt y₀ y' u'))
    (Filter.Eventually.of_forall (heatEnsembleResidualFlat_heatForwardStateBranch dx dt y₀ xi))
    (hasFDerivAt_heatForwardStateBranch dx dt y₀ xi u') hJ hB
    (heatAdjoint_solves_kkt dx dt y₀ y' u')).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact heatLagrangian_design_deriv_eq dx dt nu y₀ y' u' w

/-! ### Non-Degenerate Stationary Point Witness and Section 2.1 Errata Counterexamples -/

private noncomputable def sec21WitnessY0 : Fin 1 → (Fin 2 → ℝ) :=
  fun _ j ↦ if j.1 = 0 then 1 / 4 else 1
private noncomputable def sec21WitnessXi : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / (4 * Real.sqrt 2)
private def sec21WitnessU : Fin 1 → ℝ := fun _ ↦ 1
private noncomputable def sec21WitnessY : ParticleStates 1 2 2 :=
  heatForwardStates 1 1 sec21WitnessY0 sec21WitnessXi sec21WitnessU

private lemma not_isCellBoundary_unit {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ¬ IsCellBoundary 1 1 x := by
  rw [isCellBoundary_iff]; rintro ⟨k, hk, rfl⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> [norm_num at hx0; norm_num at hx1]

private lemma sec21_piecewiseBinnedTemp_eq {T : ℕ} (y₀ : Fin 1 → (Fin 2 → ℝ))
    (y : ParticleStates 1 T 2) (τ : Fin T) (hx0 : 0 ≤ y 0 τ 0) (hx1 : y 0 τ 0 < 1) :
    piecewiseBinnedTemp 1 1 y₀ y τ.succ (y 0 τ 0) = y 0 τ 1 := by
  have hcell : cellIndicator 1 0 (y 0 τ 0) = 1 :=
    cellIndicator_of_mem (by norm_num; linarith) (by norm_num; linarith)
  rw [piecewiseBinnedTemp_apply, Fin.sum_univ_one, Fin.val_zero, hcell, one_mul,
    heatBinnedField_apply, binnedTemp_apply, Fin.sum_univ_one, Fin.val_zero,
    fullTrajectory_succ, hcell]; ring

private lemma sec21_unit_step_eq {T : ℕ} (y₀ : Fin 1 → (Fin 2 → ℝ)) (xi : Fin 1 → Fin T → ℝ)
    (u : Fin 1 → ℝ) (τ : Fin T) {x_prev w_prev x_next : ℝ}
    (hxp : fullTrajectory y₀ (heatForwardStates 1 1 y₀ xi u) 0 τ.castSucc 0 = x_prev)
    (hwp : fullTrajectory y₀ (heatForwardStates 1 1 y₀ xi u) 0 τ.castSucc 1 = w_prev)
    (hx : x_prev + Real.sqrt 2 * xi 0 τ = x_next) (hx0 : 0 ≤ x_next) (hx1 : x_next < 1) :
    heatForwardStates 1 1 y₀ xi u 0 τ 0 = x_next ∧
      heatForwardStates 1 1 y₀ xi u 0 τ 1 = w_prev * Real.exp (-1 * u 0) := by
  have hzero := (heatEnsembleResidual_eq_zero_iff.mp
    (heatEnsembleResidual_heatForwardStates 1 1 y₀ xi u)) 0 τ
  rw [hxp, diffusionStep_apply, show (2 : ℝ) * 1 = 2 by norm_num] at hzero
  have hx_eq : heatForwardStates 1 1 y₀ xi u 0 τ 0 = x_next := by linarith [hzero.1]
  have hw := hzero.2
  rw [hx_eq, hwp, weightUpdate_apply,
    piecewiseControl_eq_of_mem u 0 (by norm_num; linarith) (by norm_num; linarith)] at hw
  exact ⟨hx_eq, hw⟩

private lemma sec21Witness_eval :
    sec21WitnessY 0 0 0 = 1 / 2 ∧ sec21WitnessY 0 1 0 = 3 / 4 ∧
      sec21WitnessY 0 0 1 = Real.exp (-1) ∧ sec21WitnessY 0 1 1 = Real.exp (-2) ∧
      (∀ p τ, ¬ IsCellBoundary 1 1 (sec21WitnessY p τ 0)) ∧
      heatAdjointStates 1 1 sec21WitnessY0 sec21WitnessY sec21WitnessU 0 1 1 =
        -(1 / 2 : ℝ) * Real.exp (-2) ∧
      heatAdjointStates 1 1 sec21WitnessY0 sec21WitnessY sec21WitnessU 0 0 1 =
        -(1 / 2 : ℝ) * Real.exp (-3) - Real.exp (-1) := by
  have hstep : Real.sqrt 2 * (1 / (4 * Real.sqrt 2)) = 1 / 4 := by
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hs0 := sec21_unit_step_eq sec21WitnessY0 sec21WitnessXi sec21WitnessU 0
    (x_prev := 1 / 4) (w_prev := 1) (x_next := 1 / 2)
    (by change fullTrajectory _ _ 0 0 0 = _; rw [fullTrajectory_zero]; simp [sec21WitnessY0])
    (by change fullTrajectory _ _ 0 0 1 = _; rw [fullTrajectory_zero]; simp [sec21WitnessY0])
    (by simp only [sec21WitnessXi, hstep]; norm_num) (by norm_num) (by norm_num)
  have hx0 : sec21WitnessY 0 0 0 = 1 / 2 := hs0.1
  have hw0 : sec21WitnessY 0 0 1 = Real.exp (-1) := by
    dsimp only [sec21WitnessY]; rw [hs0.2]; simp [sec21WitnessU]
  have hs1 := sec21_unit_step_eq sec21WitnessY0 sec21WitnessXi sec21WitnessU 1
    (x_prev := 1 / 2) (w_prev := Real.exp (-1)) (x_next := 3 / 4)
    (by change fullTrajectory sec21WitnessY0 sec21WitnessY 0 ((0 : Fin 2).succ) 0 = _
        rw [fullTrajectory_succ, hx0])
    (by change fullTrajectory sec21WitnessY0 sec21WitnessY 0 ((0 : Fin 2).succ) 1 = _
        rw [fullTrajectory_succ, hw0])
    (by simp only [sec21WitnessXi, hstep]; norm_num) (by norm_num) (by norm_num)
  have hx1 : sec21WitnessY 0 1 0 = 3 / 4 := hs1.1
  have hw1 : sec21WitnessY 0 1 1 = Real.exp (-2) := by
    dsimp only [sec21WitnessY]; rw [hs1.2, ← Real.exp_add]; congr 1; simp [sec21WitnessU]; norm_num
  have hint (p : Fin 1) (τ : Fin 2) : ¬ IsCellBoundary 1 1 (sec21WitnessY p τ 0) := by
    fin_cases p; fin_cases τ
    · simpa [hx0] using not_isCellBoundary_unit (x := 1 / 2) (by norm_num) (by norm_num)
    · simpa [hx1] using not_isCellBoundary_unit (x := 3 / 4) (by norm_num) (by norm_num)
  have hlam1 : heatAdjointStates 1 1 sec21WitnessY0 sec21WitnessY sec21WitnessU 0 1 1 =
      -(1 / 2 : ℝ) * Real.exp (-2) := by
    change heatAdjointStates 1 1 sec21WitnessY0 sec21WitnessY sec21WitnessU 0 (Fin.last 1) 1 = _
    rw [heatAdjoint_W_last]
    change -(1 / 2 : ℝ) * 1 * piecewiseBinnedTemp 1 1 sec21WitnessY0 sec21WitnessY
      ((1 : Fin 2).succ) (sec21WitnessY 0 1 0) = _
    rw [sec21_piecewiseBinnedTemp_eq _ _ 1 (by linarith) (by linarith), hw1]; ring
  have hlam0 : heatAdjointStates 1 1 sec21WitnessY0 sec21WitnessY sec21WitnessU 0 0 1 =
      -(1 / 2 : ℝ) * Real.exp (-3) - Real.exp (-1) := by
    change heatAdjointStates 1 1 sec21WitnessY0 sec21WitnessY sec21WitnessU 0
      ((0 : Fin 1).castSucc) 1 = _
    rw [heatAdjoint_W_castSucc]
    change Real.exp (-1 * piecewiseControl 1 sec21WitnessU (sec21WitnessY 0 1 0)) *
      heatAdjointStates 1 1 sec21WitnessY0 sec21WitnessY sec21WitnessU 0 1 1 -
      1 * piecewiseBinnedTemp 1 1 sec21WitnessY0 sec21WitnessY ((0 : Fin 2).succ)
        (sec21WitnessY 0 0 0) = _
    rw [sec21_piecewiseBinnedTemp_eq _ _ 0 (by linarith) (by linarith), hw0, hx1,
      piecewiseControl_eq_of_mem sec21WitnessU 0 (by norm_num) (by norm_num), hlam1]
    dsimp only [sec21WitnessU]
    linarith [show Real.exp (-1 * (1 : ℝ)) * (-(1 / 2 : ℝ) * Real.exp (-2)) =
        -(1 / 2 : ℝ) * Real.exp (-3) by
      rw [show -1 * (1 : ℝ) = -1 by ring, mul_left_comm, ← Real.exp_add]; congr 1; norm_num]
  exact ⟨hx0, hx1, hw0, hw1, hint, hlam1, hlam0⟩

private lemma sec21_exp_mul (a b c : ℝ) (h : a + b = c) :
    Real.exp a * Real.exp b = Real.exp c := by rw [← Real.exp_add, h]

private lemma sec21Witness_grad_coeff (nu : ℝ) :
    nu * 1 * sec21WitnessU 0 + (∑ p : Fin 1, ∑ τ : Fin 2,
      1 * fullTrajectory sec21WitnessY0 sec21WitnessY p τ.castSucc 1 *
        Real.exp (-1 * piecewiseControl 1 sec21WitnessU (sec21WitnessY p τ 0)) *
        cellIndicator 1 0 (sec21WitnessY p τ 0) *
        heatAdjointStates 1 1 sec21WitnessY0 sec21WitnessY sec21WitnessU p τ 1) =
      nu - Real.exp (-2) - Real.exp (-4) := by
  obtain ⟨hx0, hx1, hw0, _, _, hlam1, hlam0⟩ := sec21Witness_eval
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  have hft0 : fullTrajectory sec21WitnessY0 sec21WitnessY 0 ((0 : Fin 2).castSucc) 1 = 1 := by
    change fullTrajectory sec21WitnessY0 sec21WitnessY 0 0 1 = 1; rw [fullTrajectory_zero]; rfl
  have hft1 : fullTrajectory sec21WitnessY0 sec21WitnessY 0 ((1 : Fin 2).castSucc) 1 =
      Real.exp (-1) := by
    change fullTrajectory sec21WitnessY0 sec21WitnessY 0 ((0 : Fin 2).succ) 1 = _
    rw [fullTrajectory_succ, hw0]
  rw [hft0, hft1, hx0, hx1, cellIndicator_of_mem (by norm_num) (by norm_num),
    cellIndicator_of_mem (by norm_num) (by norm_num),
    piecewiseControl_eq_of_mem sec21WitnessU 0 (by norm_num) (by norm_num),
    piecewiseControl_eq_of_mem sec21WitnessU 0 (by norm_num) (by norm_num), hlam0, hlam1]
  have h13 := sec21_exp_mul (-1 * 1) (-3) (-4) (by norm_num)
  have h11 := sec21_exp_mul (-1 * 1) (-1) (-2) (by norm_num)
  have h112 : Real.exp (-1) * Real.exp (-1 * (1 : ℝ)) * Real.exp (-2) = Real.exp (-4) := by
    rw [sec21_exp_mul (-1) (-1 * 1) (-2) (by norm_num),
      sec21_exp_mul (-2) (-2) (-4) (by norm_num)]
  dsimp only [sec21WitnessU]; linear_combination -(1 / 2 : ℝ) * h13 - h11 - (1 / 2 : ℝ) * h112

/-- Concrete non-degenerate stationary witness for the genuine heat-equation particle adjoint
system (`P = 1`, `T = 2`, `N = 1`, `dx = 1 > 0`, `dt = 1 > 0`, `nu = e^{-2} + e^{-4} > 0`) with
dynamic interior positions (`1/4 → 1/2 → 3/4`), strictly positive weights (`1 → e^{-1} → e^{-2}`),
positive control (`u' = 1`), and non-zero adjoint multipliers satisfying `IsLagrangianStationary`
and exact joint Fréchet differentiability. -/
theorem witness_heat_adjoint_stationary :
    ∃ (dx dt nu : ℝ) (xi : Fin 1 → Fin 2 → ℝ) (y₀ : Fin 1 → (Fin 2 → ℝ))
      (y' : ParticleStates 1 2 2) (u' : Fin 1 → ℝ) (lam' : Fin (1 * 2 * 2) → ℝ),
      0 < dx ∧ 0 < dt ∧ 0 < nu ∧ (∀ p τ, ¬ IsCellBoundary dx 1 (y' p τ 0)) ∧
      (∀ p τ, 0 < y' p τ 1) ∧ flattenStatesCLE 1 2 2 y' ≠ 0 ∧ u' ≠ 0 ∧ lam' ≠ 0 ∧
      HasFDerivAt (Function.uncurry (heatBinnedObjectiveFlat dx dt nu y₀))
        ((heatBinnedObjectiveYDeriv 1 dx dt y₀ y').coprod (heatDiscreteObjectiveUDeriv dx nu u'))
        (flattenStatesCLE 1 2 2 y', u') ∧
      HasFDerivAt (Function.uncurry (heatEnsembleResidualFlat dx dt xi y₀))
        ((heatEnsembleStateJacobian dx dt y' u').coprod
          (heatEnsembleControlJacobian dx dt y₀ y' u')) (flattenStatesCLE 1 2 2 y', u') ∧
      IsLagrangianStationary (heatEnsembleResidualFlat dx dt xi y₀)
        (heatBinnedObjectiveYDeriv 1 dx dt y₀ y') (heatDiscreteObjectiveUDeriv dx nu u')
        (heatEnsembleStateJacobian dx dt y' u') (heatEnsembleControlJacobian dx dt y₀ y' u')
        (flattenStatesCLE 1 2 2 y') u' lam' := by
  let nu : ℝ := Real.exp (-2) + Real.exp (-4)
  let lam := heatAdjointStates 1 1 sec21WitnessY0 sec21WitnessY sec21WitnessU
  obtain ⟨hx0, _, hw0, hw1, hint, hlam1, _⟩ := sec21Witness_eval
  refine ⟨1, 1, nu, sec21WitnessXi, sec21WitnessY0, sec21WitnessY, sec21WitnessU,
    flattenStatesCLE 1 2 2 lam, by norm_num, by norm_num, by positivity, hint, ?_, ?_, ?_, ?_,
    hasFDerivAt_heatBinnedObjective (by norm_num) 1 nu sec21WitnessY0 sec21WitnessY sec21WitnessU
      hint,
    hasFDerivAt_heatEnsembleResidual (by norm_num) 1 sec21WitnessXi sec21WitnessY0 sec21WitnessY
      sec21WitnessU hint, ?_⟩
  · intro p τ; fin_cases p; fin_cases τ
    · change 0 < sec21WitnessY 0 0 1; rw [hw0]; positivity
    · change 0 < sec21WitnessY 0 1 1; rw [hw1]; positivity
  · intro hy_zero
    have h0 : sec21WitnessY 0 0 0 = 0 := by
      rw [(flattenStatesCLE 1 2 2).injective (hy_zero.trans (map_zero _).symm)]; rfl
    linarith [hx0]
  · intro hu_zero; have h0 := congrFun hu_zero 0; norm_num [sec21WitnessU] at h0
  · intro hlam_zero
    have h0 : lam 0 1 1 = 0 := by
      rw [(flattenStatesCLE 1 2 2).injective (hlam_zero.trans (map_zero _).symm)]; rfl
    linarith [hlam1, Real.exp_pos (-2)]
  · rw [isLagrangianStationary_iff]
    refine ⟨?_, heatAdjoint_solves_kkt 1 1 sec21WitnessY0 sec21WitnessY sec21WitnessU, fun w ↦ ?_⟩
    · dsimp only [sec21WitnessY]
      rw [heatEnsembleResidualFlat_apply, ContinuousLinearEquiv.symm_apply_apply,
        heatEnsembleResidual_heatForwardStates, map_zero]
    · rw [heatLagrangian_design_deriv_eq, heatReducedGradCLM_apply, Fin.sum_univ_one,
        Fin.val_zero, sec21Witness_grad_coeff nu]; dsimp only [nu]; ring

/-- Compiling counterexample for Section 2.1, eq. (22) (`Loevbak.tex`, line 258): on a concrete
`P = 1, T = 1, N = 1` heat-particle trajectory satisfying all standing assumptions (`dx = 1`,
`dt = 1`, interior position `1 / 2`, positive weight, and exact forward residual `B = 0`),
replacing `-(1 / 2) * dt * Θ_1(X_{0, 1})` by the unhalved `-dt * Θ_1(X_{0, 1})` written in
eq. (22) violates the KKT adjoint equation. -/
theorem erratum_eq22_terminal_half_discrepancy :
    ∃ (y₀ : Fin 1 → (Fin 2 → ℝ)) (xi : Fin 1 → Fin 1 → ℝ) (y' : ParticleStates 1 1 2)
      (u' : Fin 1 → ℝ) (lam_paper : ParticleStates 1 1 2),
      (∀ p τ, ¬ IsCellBoundary 1 1 (y' p τ 0)) ∧ heatEnsembleResidual 1 1 xi y₀ y' u' = 0 ∧
      (∀ p, lam_paper p (Fin.last 0) 0 = 0 ∧ lam_paper p (Fin.last 0) 1 =
        -1 * piecewiseBinnedTemp 1 1 y₀ y' (Fin.last 1) (y' p (Fin.last 0) 0)) ∧
      ∃ v : Fin (1 * 1 * 2) → ℝ, heatBinnedObjectiveYDeriv 1 1 1 y₀ y' v + ∑ i : Fin (1 * 1 * 2),
        flattenStatesCLE 1 1 2 lam_paper i * heatEnsembleStateJacobian 1 1 y' u' v i ≠ 0 := by
  let y₀ : Fin 1 → (Fin 2 → ℝ) := fun _ j ↦ if j.1 = 0 then 1 / 2 else 1
  let xi : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let u' : Fin 1 → ℝ := fun _ ↦ 1
  let y' : ParticleStates 1 1 2 := heatForwardStates 1 1 y₀ xi u'
  let lam_paper : ParticleStates 1 1 2 := fun p _ j ↦
    if j.1 = 0 then 0 else -1 * piecewiseBinnedTemp 1 1 y₀ y' (Fin.last 1) (y' p (Fin.last 0) 0)
  have hs := sec21_unit_step_eq y₀ xi u' 0 (x_prev := 1 / 2) (w_prev := 1) (x_next := 1 / 2)
    (by change fullTrajectory _ _ 0 0 0 = _; rw [fullTrajectory_zero]; simp [y₀])
    (by change fullTrajectory _ _ 0 0 1 = _; rw [fullTrajectory_zero]; simp [y₀])
    (by simp [xi]) (by norm_num) (by norm_num)
  have hx0 : y' 0 0 0 = 1 / 2 := hs.1
  have hw0 : y' 0 0 1 = Real.exp (-1) := by dsimp only [y']; rw [hs.2]; simp [u']
  have hint (p : Fin 1) (τ : Fin 1) : ¬ IsCellBoundary 1 1 (y' p τ 0) := by
    fin_cases p; fin_cases τ
    simpa [hx0] using not_isCellBoundary_unit (x := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨y₀, xi, y', u', lam_paper, hint, heatEnsembleResidual_heatForwardStates 1 1 y₀ xi u',
    fun _ ↦ ⟨rfl, rfl⟩, ?_⟩
  by_contra hall; push Not at hall
  have heq_states : lam_paper = heatAdjointStates 1 1 y₀ y' u' :=
    (flattenStatesCLE 1 1 2).injective
      ((heatAdjoint_kkt_iff 1 1 y₀ y' u' (flattenStatesCLE 1 1 2 lam_paper)).mp hall)
  have hpaper : lam_paper 0 (Fin.last 0) 1 =
      -1 * piecewiseBinnedTemp 1 1 y₀ y' (Fin.last 1) (y' 0 (Fin.last 0) 0) := rfl
  rw [heq_states, heatAdjoint_W_last (T' := 0) 1 1 y₀ y' u' 0] at hpaper
  change -(1 / 2 : ℝ) * 1 * piecewiseBinnedTemp 1 1 y₀ y' ((0 : Fin 1).succ) (y' 0 0 0) =
    -1 * piecewiseBinnedTemp 1 1 y₀ y' ((0 : Fin 1).succ) (y' 0 0 0) at hpaper
  rw [sec21_piecewiseBinnedTemp_eq _ _ 0 (by linarith) (by linarith), hw0] at hpaper
  linarith [Real.exp_pos (-1)]

/-- Compiling counterexample for Section 2.1, eq. (25) (`Loevbak.tex`, lines 272--275): on a
concrete `P = 1, T = 2, N = 1` heat-particle trajectory satisfying `0 < dx`, `0 < dt`, `0 < nu`,
interior positions, `B = 0`, and exact KKT adjoint multipliers, pairing step `τ`'s control
sensitivity with `W*_{p, τ}` instead of `W*_{p, τ+1}` disagrees both on the interior step `τ = 1`
contribution and on `(fderiv ℝ reducedJ u') 1`. -/
theorem erratum_eq25_adjoint_index_discrepancy :
    ∃ (y₀ : Fin 1 → (Fin 2 → ℝ)) (xi : Fin 1 → Fin 2 → ℝ) (y' : ParticleStates 1 2 2)
      (u' : Fin 1 → ℝ), (∀ p τ, ¬ IsCellBoundary 1 1 (y' p τ 0)) ∧
      heatEnsembleResidual 1 1 xi y₀ y' u' = 0 ∧
      DifferentiableAt ℝ (fun u ↦ heatBinnedObjective 1 1 1 y₀
        ((flattenStatesCLE 1 2 2).symm (heatForwardStateBranch 1 1 y₀ xi u)) u) u' ∧
      (1 * fullTrajectory y₀ y' 0 ((1 : Fin 2).castSucc) 1 *
          Real.exp (-1 * piecewiseControl 1 u' (y' 0 1 0)) *
          cellIndicator 1 0 (y' 0 1 0) * heatAdjointStates 1 1 y₀ y' u' 0 0 1 ≠
        1 * fullTrajectory y₀ y' 0 ((1 : Fin 2).castSucc) 1 *
          Real.exp (-1 * piecewiseControl 1 u' (y' 0 1 0)) *
          cellIndicator 1 0 (y' 0 1 0) * heatAdjointStates 1 1 y₀ y' u' 0 1 1) ∧
      (1 * 1 * u' 0 + ∑ τ : Fin 2, 1 * fullTrajectory y₀ y' 0 τ.castSucc 1 *
          Real.exp (-1 * piecewiseControl 1 u' (y' 0 τ 0)) * cellIndicator 1 0 (y' 0 τ 0) *
          (if h : τ.1 = 0 then 0
           else heatAdjointStates 1 1 y₀ y' u' 0 ⟨τ.1 - 1, by omega⟩ 1)) ≠
        (fderiv ℝ (fun u ↦ heatBinnedObjective 1 1 1 y₀
          ((flattenStatesCLE 1 2 2).symm (heatForwardStateBranch 1 1 y₀ xi u)) u) u') 1 := by
  obtain ⟨_, hx1, hw0, _, hint, hlam1, hlam0⟩ := sec21Witness_eval
  have hres := heatEnsembleResidual_heatForwardStates 1 1 sec21WitnessY0 sec21WitnessXi
    sec21WitnessU
  have hred := heat_adjoint_reduced_hasFDerivAt (by norm_num) 1 1 sec21WitnessXi
    sec21WitnessY0 sec21WitnessY sec21WitnessU hres hint
  have hcell_tq : cellIndicator 1 0 (3 / 4 : ℝ) = 1 :=
    cellIndicator_of_mem (by norm_num) (by norm_num)
  have hpc_tq : piecewiseControl 1 sec21WitnessU (3 / 4) = 1 :=
    piecewiseControl_eq_of_mem sec21WitnessU 0 (by norm_num) (by norm_num)
  have hft1 : fullTrajectory sec21WitnessY0 sec21WitnessY 0 ((1 : Fin 2).castSucc) 1 =
      Real.exp (-1) := by
    change fullTrajectory sec21WitnessY0 sec21WitnessY 0 ((0 : Fin 2).succ) 1 = _
    rw [fullTrajectory_succ, hw0]
  refine ⟨sec21WitnessY0, sec21WitnessXi, sec21WitnessY, sec21WitnessU, hint, hres,
    hred.differentiableAt, ?_, ?_⟩
  · rw [hft1, hx1, hpc_tq, hcell_tq, hlam0, hlam1]
    exact (mul_lt_mul_of_pos_left
      (by linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1), Real.exp_pos (-3),
          Real.exp_pos (-1)]) (by positivity)).ne
  · rw [hred.fderiv, heatReducedGradCLM_apply, Fin.sum_univ_one, Fin.val_zero, Pi.one_apply,
      sec21Witness_grad_coeff 1, mul_one, Fin.sum_univ_two]
    simp only [Fin.val_zero, ↓reduceDIte, mul_zero, zero_add, Fin.val_one, one_ne_zero,
      Nat.sub_self, Fin.zero_eta, hft1, hx1, hcell_tq, hpc_tq, hlam0, sec21WitnessU]
    have h23 : Real.exp (-1) * Real.exp (-1 * (1 : ℝ)) * Real.exp (-3) = Real.exp (-5) := by
      rw [sec21_exp_mul (-1) (-1 * 1) (-2) (by norm_num),
        sec21_exp_mul (-2) (-3) (-5) (by norm_num)]
    have h21 : Real.exp (-1) * Real.exp (-1 * (1 : ℝ)) * Real.exp (-1) = Real.exp (-3) := by
      rw [sec21_exp_mul (-1) (-1 * 1) (-2) (by norm_num),
        sec21_exp_mul (-2) (-1) (-3) (by norm_num)]
    rw [show 1 * (1 : ℝ) +
        1 * Real.exp (-1) * Real.exp (-1 * 1) * 1 * (-(1 / 2) * Real.exp (-3) - Real.exp (-1)) =
        1 - (1 / 2) * Real.exp (-5) - Real.exp (-3) by
      linear_combination -(1 / 2 : ℝ) * h23 - h21]
    linarith [Real.exp_lt_exp.mpr (by norm_num : (-3 : ℝ) < -2),
      Real.exp_lt_exp.mpr (by norm_num : (-5 : ℝ) < -4), Real.exp_pos (-5)]

/-- Compiling counterexample for Section 2.1, eq. (26) (`Loevbak.tex`, line 279; see also line
161): on the concrete `P = 1, T = 2, N = 1` heat-particle solution `(y₀, xi, y', u')` and a
consistent `(P + 1) = 2`-particle extension `(y₀_ext, xi_ext, y'_ext)` satisfying all standing
assumptions (`0 < dx`, `0 < dt`, interior positions, `B = 0`, `y'_ext p.succ = y' p`), summing the
control gradient over `p = 0..P` (`Fin (1 + 1)`) strictly disagrees with `(fderiv ℝ reducedJ u') 1`
under both `(P + 1)`-particle and `P`-particle adjoint weights. -/
theorem erratum_eq26_sum_range_discrepancy :
    ∃ (y₀ : Fin 1 → (Fin 2 → ℝ)) (xi : Fin 1 → Fin 2 → ℝ) (y' : ParticleStates 1 2 2)
      (y₀_ext : Fin (1 + 1) → (Fin 2 → ℝ)) (xi_ext : Fin (1 + 1) → Fin 2 → ℝ)
      (y'_ext : ParticleStates (1 + 1) 2 2) (u' : Fin 1 → ℝ),
      (∀ p : Fin 1, y₀_ext p.succ = y₀ p ∧ xi_ext p.succ = xi p ∧ y'_ext p.succ = y' p) ∧
      (∀ p τ, ¬ IsCellBoundary 1 1 (y' p τ 0)) ∧
      (∀ p τ, ¬ IsCellBoundary 1 1 (y'_ext p τ 0)) ∧
      heatEnsembleResidual 1 1 xi y₀ y' u' = 0 ∧
      heatEnsembleResidual 1 1 xi_ext y₀_ext y'_ext u' = 0 ∧
      DifferentiableAt ℝ (fun u ↦ heatBinnedObjective 1 1 1 y₀
        ((flattenStatesCLE 1 2 2).symm (heatForwardStateBranch 1 1 y₀ xi u)) u) u' ∧
      (1 * 1 * u' 0 + ∑ p : Fin (1 + 1), ∑ τ : Fin 2,
          1 * fullTrajectory y₀_ext y'_ext p τ.castSucc 1 *
            Real.exp (-1 * piecewiseControl 1 u' (y'_ext p τ 0)) *
            cellIndicator 1 0 (y'_ext p τ 0) *
            heatAdjointStates 1 1 y₀_ext y'_ext u' p τ 1) ≠
        (fderiv ℝ (fun u ↦ heatBinnedObjective 1 1 1 y₀
          ((flattenStatesCLE 1 2 2).symm (heatForwardStateBranch 1 1 y₀ xi u)) u) u') 1 ∧
      (1 * 1 * u' 0 + ∑ p : Fin (1 + 1), ∑ τ : Fin 2,
          1 * fullTrajectory y₀_ext y'_ext p τ.castSucc 1 *
            Real.exp (-1 * piecewiseControl 1 u' (y'_ext p τ 0)) *
            cellIndicator 1 0 (y'_ext p τ 0) *
            (Fin.cases (heatAdjointStates 1 1 y₀ y' u' 0)
              (heatAdjointStates 1 1 y₀ y' u') p τ 1)) ≠
        (fderiv ℝ (fun u ↦ heatBinnedObjective 1 1 1 y₀
          ((flattenStatesCLE 1 2 2).symm (heatForwardStateBranch 1 1 y₀ xi u)) u) u') 1 := by
  let y₀_ext : Fin (1 + 1) → (Fin 2 → ℝ) := fun _ ↦ sec21WitnessY0 0
  let xi_ext : Fin (1 + 1) → Fin 2 → ℝ := fun _ ↦ sec21WitnessXi 0
  let y'_ext : ParticleStates (1 + 1) 2 2 := fun _ ↦ sec21WitnessY 0
  obtain ⟨hx0, hx1, hw0, hw1, hint, hlam1, _⟩ := sec21Witness_eval
  have hres : heatEnsembleResidual 1 1 sec21WitnessXi sec21WitnessY0 sec21WitnessY
      sec21WitnessU = 0 :=
    heatEnsembleResidual_heatForwardStates 1 1 sec21WitnessY0 sec21WitnessXi sec21WitnessU
  have hext_match : ∀ p : Fin 1, y₀_ext p.succ = sec21WitnessY0 p ∧
      xi_ext p.succ = sec21WitnessXi p ∧ y'_ext p.succ = sec21WitnessY p := fun p ↦ by
    rw [Fin.eq_zero p]; exact ⟨rfl, rfl, rfl⟩
  have hft_ext : ∀ (p : Fin (1 + 1)) (t : Fin 3),
      fullTrajectory y₀_ext y'_ext p t = fullTrajectory sec21WitnessY0 sec21WitnessY 0 t :=
    fun _ ↦ Fin.cases rfl (fun _ ↦ rfl)
  have hint_ext : ∀ p τ, ¬ IsCellBoundary 1 1 (y'_ext p τ 0) := fun _ τ ↦ hint 0 τ
  have hres_ext : heatEnsembleResidual 1 1 xi_ext y₀_ext y'_ext sec21WitnessU = 0 := by
    rw [heatEnsembleResidual_eq_zero_iff]; intro p τ
    simpa [xi_ext, y'_ext, hft_ext p τ.castSucc] using
      (heatEnsembleResidual_eq_zero_iff.mp hres) 0 τ
  have hred := heat_adjoint_reduced_hasFDerivAt (by norm_num) 1 1 sec21WitnessXi
    sec21WitnessY0 sec21WitnessY sec21WitnessU hres hint
  have hf : (fderiv ℝ (fun u ↦ heatBinnedObjective 1 1 1 sec21WitnessY0
      ((flattenStatesCLE 1 2 2).symm (heatForwardStateBranch 1 1 sec21WitnessY0
        sec21WitnessXi u)) u) sec21WitnessU) 1 = 1 - Real.exp (-2) - Real.exp (-4) := by
    rw [hred.fderiv, heatReducedGradCLM_apply, Fin.sum_univ_one, Fin.val_zero, Pi.one_apply,
      sec21Witness_grad_coeff 1, mul_one]
  have hp_single : (∑ τ : Fin 2, 1 * fullTrajectory sec21WitnessY0 sec21WitnessY 0 τ.castSucc 1 *
      Real.exp (-1 * piecewiseControl 1 sec21WitnessU (sec21WitnessY 0 τ 0)) *
      cellIndicator 1 0 (sec21WitnessY 0 τ 0) *
      heatAdjointStates 1 1 sec21WitnessY0 sec21WitnessY sec21WitnessU 0 τ 1) =
      -Real.exp (-2) - Real.exp (-4) := by
    have h := sec21Witness_grad_coeff 1
    rw [Fin.sum_univ_one] at h; dsimp only [sec21WitnessU] at h; linarith
  have hpbt_ext : ∀ (p : Fin (1 + 1)) (τ : Fin 2),
      piecewiseBinnedTemp 1 1 y₀_ext y'_ext τ.succ (y'_ext p τ 0) = 2 * sec21WitnessY 0 τ 1 := by
    intro p τ
    have hcell : cellIndicator 1 0 (sec21WitnessY 0 τ 0) = 1 := by
      rcases Fin.eq_zero_or_eq_succ τ with rfl | ⟨j, rfl⟩
      · exact cellIndicator_of_mem (by rw [hx0]; norm_num) (by rw [hx0]; norm_num)
      · rw [Fin.eq_zero j, show ((0 : Fin 1).succ : Fin 2) = 1 from rfl, hx1]
        exact cellIndicator_of_mem (by norm_num) (by norm_num)
    rw [piecewiseBinnedTemp_apply, Fin.sum_univ_one, Fin.val_zero, heatBinnedField_apply,
      binnedTemp_apply, Fin.sum_univ_two]
    dsimp only [y'_ext]; rw [fullTrajectory_succ, fullTrajectory_succ, Fin.val_zero, hcell]; ring
  have hlam1_ext (p : Fin (1 + 1)) :
      heatAdjointStates 1 1 y₀_ext y'_ext sec21WitnessU p 1 1 = -Real.exp (-2) := by
    change heatAdjointStates 1 1 y₀_ext y'_ext sec21WitnessU p (Fin.last 1) 1 = _
    rw [heatAdjoint_W_last]
    change -(1 / 2 : ℝ) * 1 * piecewiseBinnedTemp 1 1 y₀_ext y'_ext
      ((1 : Fin 2).succ) (y'_ext p 1 0) = _
    rw [hpbt_ext p 1, hw1]; ring
  have hlam0_ext (p : Fin (1 + 1)) :
      heatAdjointStates 1 1 y₀_ext y'_ext sec21WitnessU p 0 1 =
        -Real.exp (-3) - 2 * Real.exp (-1) := by
    change heatAdjointStates 1 1 y₀_ext y'_ext sec21WitnessU p ((0 : Fin 1).castSucc) 1 = _
    rw [heatAdjoint_W_castSucc]
    change Real.exp (-1 * piecewiseControl 1 sec21WitnessU (y'_ext p 1 0)) *
      heatAdjointStates 1 1 y₀_ext y'_ext sec21WitnessU p 1 1 -
      1 * piecewiseBinnedTemp 1 1 y₀_ext y'_ext ((0 : Fin 2).succ) (y'_ext p 0 0) = _
    rw [hpbt_ext p 0, hw0, show y'_ext p 1 0 = 3 / 4 from hx1,
      piecewiseControl_eq_of_mem sec21WitnessU 0 (by norm_num) (by norm_num), hlam1_ext p]
    dsimp only [sec21WitnessU]
    linear_combination -sec21_exp_mul (-1 * 1) (-2) (-3) (by norm_num)
  refine ⟨sec21WitnessY0, sec21WitnessXi, sec21WitnessY, y₀_ext, xi_ext, y'_ext, sec21WitnessU,
    hext_match, hint, hint_ext, hres, hres_ext, hred.differentiableAt, ?_, ?_⟩
  · rw [hf, Fin.sum_univ_two]
    have hsum_ext (p : Fin (1 + 1)) :
        (∑ τ : Fin 2, 1 * fullTrajectory y₀_ext y'_ext p τ.castSucc 1 *
          Real.exp (-1 * piecewiseControl 1 sec21WitnessU (y'_ext p τ 0)) *
          cellIndicator 1 0 (y'_ext p τ 0) *
          heatAdjointStates 1 1 y₀_ext y'_ext sec21WitnessU p τ 1) =
        -2 * Real.exp (-2) - 2 * Real.exp (-4) := by
      have hft0 : fullTrajectory y₀_ext y'_ext p ((0 : Fin 2).castSucc) 1 = 1 :=
        (congrFun (hft_ext p 0) 1).trans (by rw [fullTrajectory_zero]; rfl)
      have hft1 : fullTrajectory y₀_ext y'_ext p ((1 : Fin 2).castSucc) 1 = Real.exp (-1) :=
        (congrFun (hft_ext p ((1 : Fin 2).castSucc)) 1).trans
          (by rw [show ((1 : Fin 2).castSucc : Fin 3) = (0 : Fin 2).succ from rfl,
            fullTrajectory_succ, hw0])
      rw [Fin.sum_univ_two, hft0, hft1, show y'_ext p 0 0 = 1 / 2 from hx0,
        show y'_ext p 1 0 = 3 / 4 from hx1, cellIndicator_of_mem (by norm_num) (by norm_num),
        cellIndicator_of_mem (by norm_num) (by norm_num),
        piecewiseControl_eq_of_mem sec21WitnessU 0 (by norm_num) (by norm_num),
        piecewiseControl_eq_of_mem sec21WitnessU 0 (by norm_num) (by norm_num),
        hlam0_ext p, hlam1_ext p]
      dsimp only [sec21WitnessU]
      have h112 : Real.exp (-1) * Real.exp (-1 * (1 : ℝ)) * Real.exp (-2) = Real.exp (-4) := by
        rw [sec21_exp_mul (-1) (-1 * 1) (-2) (by norm_num),
          sec21_exp_mul (-2) (-2) (-4) (by norm_num)]
      linear_combination -sec21_exp_mul (-1 * 1) (-3) (-4) (by norm_num) -
        2 * sec21_exp_mul (-1 * 1) (-1) (-2) (by norm_num) - h112
    rw [hsum_ext 0, hsum_ext 1]; dsimp only [sec21WitnessU]
    linarith [Real.exp_pos (-2), Real.exp_pos (-4)]
  · rw [hf, Fin.sum_univ_two, show (1 : Fin 2) = (0 : Fin 1).succ from rfl]
    simp only [Fin.cases_zero, Fin.cases_succ]
    have hsum_copy (p : Fin (1 + 1)) :
        (∑ τ : Fin 2, 1 * fullTrajectory y₀_ext y'_ext p τ.castSucc 1 *
          Real.exp (-1 * piecewiseControl 1 sec21WitnessU (y'_ext p τ 0)) *
          cellIndicator 1 0 (y'_ext p τ 0) *
          heatAdjointStates 1 1 sec21WitnessY0 sec21WitnessY sec21WitnessU 0 τ 1) =
        -Real.exp (-2) - Real.exp (-4) := by
      convert hp_single using 2 with τ; rw [hft_ext p τ.castSucc]
    rw [show (Fin.succ (0 : Fin 1) : Fin 2) = 1 from rfl, hsum_copy 0, hsum_copy 1]
    dsimp only [sec21WitnessU]; linarith [Real.exp_pos (-2), Real.exp_pos (-4)]

end Papers.arxiv_2302_02778
