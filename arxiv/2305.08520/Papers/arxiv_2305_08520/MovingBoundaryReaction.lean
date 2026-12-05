module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Nepal, Magnus Ogren, Yosief
   Wondmagegne, Adrian Muntean, "Random walks and moving boundaries: Estimating the penetration
   of diffusants into dense rubbers", arXiv:2305.08520 (v1), https://arxiv.org/abs/2305.08520v1,
   DOI: https://doi.org/10.1016/j.probengmech.2023.103546. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2305_08520.Discretization

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Positivity

/-!
# Moving-Boundary Reaction Probabilities, Partial-Reflection Law, and Step-Size Stability

This module formalizes the moving-boundary partial-reflection discretization, reaction probability
identities, uniform threshold sampling law, time-step stability bounds, and statement-discrepancy
witnesses of Surendra Nepal, Magnus Ögren, Yosief Wondmagegne, and Adrian Muntean,
*Random walks and moving boundaries: Estimating the penetration of diffusants into dense rubbers*
(`arXiv:2305.08520v1`), Section 3.4 and Algorithm 1, together with concrete parameter checks from
Sections 3.2, 4.1, and 4.2:

1. **Reaction probabilities and kinetic-diffusive bridges**: the continuum reaction probability
   `continuumReactionProb`, dimensionless interface driving `kineticDriving`, per-walker scaled
   reaction probability `reactionProb`, exact scaling identities connecting `reactionProb` to
   `continuumReactionProb` and `walkerBoundaryIncrement`, and sign characterizations.
2. **Uniform `(0, 1)` threshold law and partial-reflection `PMF` at `z_{k_j}`**: Lebesgue measure
   evaluations on `Set.Ioo (0 : ℝ) 1` justifying uniform random comparison against `Pb ∈ [0, 1]`,
   the Bernoulli coin `adsorptionCoinPMF` via `ProbabilityTheory.bernoulliMeasure`, the monadically
   composed Step 1–Step 3 transition law `boundaryWalkerStepPMF` on `ℤ × Bool` built via
   `symmetricStepPMF.bind`, real transition weights `boundaryWalkerProb`, the `1 / 2` lower bound
   on left-reflection probability, support formulas, expected single-walker boundary displacement,
   post-crossing node interiorization, and independent multi-walker `Measure.pi` laws
   (`boundaryWalkers_zero_adsorbed_prob`, `expected_adsorbed_count`,
   `expected_eulerBoundaryStep_eq`).
3. **Finite-horizon driving extrema and time-step stability**: guarded extrema `maxKineticDriving`
   and `minKineticDriving` over `Finset.range M` (`0 < M`), positivity of `maxKineticDriving`
   from the upper time-step bound (`pos_maxKineticDriving_of_step_bound`), the unconditional
   upper-bound and sub-cell step theorem `reactionProb_le_one_and_increment_lt_of_step_bound`,
   single-walker cell-jump bounds (`boundaryIndex_add_walkerBoundaryIncrement_le_succ`,
   `boundaryIndex_add_ge_of_mul_le`), and the sharp repaired full stability and monotonicity theorem
   `reactionProb_pos_le_one_and_front_monotone_of_step_bound`.
4. **Statement-discrepancy witnesses on genuine model carriers**: exact characterization of when
   replacing `mref` by `m₀` preserves `unroundedRobinWalkers`, a concrete Section 4.2 witness
   separating `robinBoundaryWalkers` at `m₀ = 1` vs `mref = 1 / 2`, a concrete coupled two-step
   trajectory showing `reactionProb < 0` without positive minimum driving, and a concrete
   trajectory showing positive probability of zero adsorbed walkers (`h_{j+1} = h_j`) under
   positive minimum driving.

## Main declarations

* `Papers.arxiv_2305_08520.continuumReactionProb`,
  `Papers.arxiv_2305_08520.kineticDriving`, `Papers.arxiv_2305_08520.reactionProb`:
  continuum and `n`-scaled moving-boundary reaction probabilities.
* `Papers.arxiv_2305_08520.mul_reactionProb_eq_continuumReactionProb`,
  `Papers.arxiv_2305_08520.reactionProb_eq_continuumReactionProb_div`,
  `Papers.arxiv_2305_08520.walkerBoundaryIncrement_eq_half_mul_reactionProb`: exact bridges
  between `reactionProb`, `continuumReactionProb`, and `walkerBoundaryIncrement`.
* `Papers.arxiv_2305_08520.volume_Ioo_zero_one`,
  `Papers.arxiv_2305_08520.volume_Ioo_zero_one_lt`,
  `Papers.arxiv_2305_08520.volume_Ioo_zero_one_ge`,
  `Papers.arxiv_2305_08520.volume_Ioo_zero_one_threshold`: Lebesgue measure laws for uniform
  `(0, 1)` threshold comparison against `Pb ∈ [0, 1]`.
* `Papers.arxiv_2305_08520.adsorptionCoinPMF`,
  `Papers.arxiv_2305_08520.boundaryWalkerStepPMF`,
  `Papers.arxiv_2305_08520.boundaryWalkerProb`: Bernoulli adsorption coin and monadic
  Step 1–Step 3 partial-reflection transition law at `z_{k_j}`.
* `Papers.arxiv_2305_08520.half_le_boundaryWalkerProb_reflectLeft`,
  `Papers.arxiv_2305_08520.expected_boundaryWalker_displacement`,
  `Papers.arxiv_2305_08520.expected_boundaryWalker_walkerBoundaryIncrement`,
  `Papers.arxiv_2305_08520.boundaryIndex_lt_and_le_pred_of_crossing`: reflection probability
  lower bound, expected single-walker front advance, and post-crossing node interiorization.
* `Papers.arxiv_2305_08520.boundaryWalkers_zero_adsorbed_prob`,
  `Papers.arxiv_2305_08520.expected_adsorbed_count`,
  `Papers.arxiv_2305_08520.expected_eulerBoundaryStep_eq`,
  `Papers.arxiv_2305_08520.lt_expected_eulerBoundaryStep_of_pos`: independent multi-walker
  `Measure.pi` zero-adsorption probability, expected adsorbed count, and expected front step.
* `Papers.arxiv_2305_08520.maxKineticDriving`, `Papers.arxiv_2305_08520.minKineticDriving`,
  `Papers.arxiv_2305_08520.pos_maxKineticDriving_of_step_bound`,
  `Papers.arxiv_2305_08520.reactionProb_le_one_and_increment_lt_of_step_bound`,
  `Papers.arxiv_2305_08520.boundaryIndex_add_walkerBoundaryIncrement_le_succ`,
  `Papers.arxiv_2305_08520.boundaryIndex_add_ge_of_mul_le`,
  `Papers.arxiv_2305_08520.reactionProb_pos_le_one_and_front_monotone_of_step_bound`: guarded
  driving extrema, sub-cell jump bounds, and time-step stability theorems.
* `Papers.arxiv_2305_08520.unroundedRobinWalkers_eq_iff_mref_eq`,
  `Papers.arxiv_2305_08520.robinBoundaryWalkers_m0_ne_mref_witness`,
  `Papers.arxiv_2305_08520.claim_positivity_counterexample_without_minDriving`,
  `Papers.arxiv_2305_08520.claim_strict_front_growth_counterexample_zero_adsorbed`: exact
  characterizations and Section 4.1/4.2 witnesses for the three formalization discrepancies listed
  below.

## Source correspondence

`Random_walk_method.tex` (`arXiv:2305.08520v1`):
* Section 3.4 (`\label{interface_discrete}`, lines 246–256):
  `Papers.arxiv_2305_08520.continuumReactionProb`,
  `Papers.arxiv_2305_08520.kineticDriving`, `Papers.arxiv_2305_08520.reactionProb`,
  `Papers.arxiv_2305_08520.reactionProb_eq_continuumReactionProb_div`,
  `Papers.arxiv_2305_08520.mul_reactionProb_eq_continuumReactionProb`,
  `Papers.arxiv_2305_08520.walkerBoundaryIncrement_eq_half_mul_reactionProb`,
  `Papers.arxiv_2305_08520.reactionProb_pos_iff`,
  `Papers.arxiv_2305_08520.reactionProb_nonneg_iff`.
* Section 3.4 (`\label{interface_discrete}`, Step 1–Step 3, lines 234–262; Figure 1
  `\label{Fig:2}`, lines 373–377) and Algorithm 1 (`\label{alg:cap}`, lines 403–415):
  `Papers.arxiv_2305_08520.volume_Ioo_zero_one`,
  `Papers.arxiv_2305_08520.volume_Ioo_zero_one_lt`,
  `Papers.arxiv_2305_08520.volume_Ioo_zero_one_ge`,
  `Papers.arxiv_2305_08520.volume_Ioo_zero_one_threshold`,
  `Papers.arxiv_2305_08520.adsorptionCoinPMF`,
  `Papers.arxiv_2305_08520.boundaryWalkerStepPMF`,
  `Papers.arxiv_2305_08520.boundaryWalkerProb`,
  `Papers.arxiv_2305_08520.boundaryWalkerStepPMF_apply_adsorb`,
  `Papers.arxiv_2305_08520.boundaryWalkerProb_adsorb`,
  `Papers.arxiv_2305_08520.boundaryWalkerStepPMF_apply_reflectLeft`,
  `Papers.arxiv_2305_08520.boundaryWalkerProb_reflectLeft`,
  `Papers.arxiv_2305_08520.half_le_boundaryWalkerProb_reflectLeft`,
  `Papers.arxiv_2305_08520.support_boundaryWalkerStepPMF_of_pos`,
  `Papers.arxiv_2305_08520.support_boundaryWalkerStepPMF_of_eq_zero`,
  `Papers.arxiv_2305_08520.expected_boundaryWalker_displacement`,
  `Papers.arxiv_2305_08520.expected_boundaryWalker_walkerBoundaryIncrement`,
  `Papers.arxiv_2305_08520.boundaryIndex_lt_and_le_pred_of_crossing`,
  `Papers.arxiv_2305_08520.interior_step_bounds_of_crossing`,
  `Papers.arxiv_2305_08520.boundaryWalkers_zero_adsorbed_prob`,
  `Papers.arxiv_2305_08520.expected_adsorbed_count`,
  `Papers.arxiv_2305_08520.expected_eulerBoundaryStep_eq`,
  `Papers.arxiv_2305_08520.lt_expected_eulerBoundaryStep_of_pos`.
* Section 3.4 (`\label{interface_discrete}`, lines 265–287):
  `Papers.arxiv_2305_08520.maxKineticDriving`, `Papers.arxiv_2305_08520.minKineticDriving`,
  `Papers.arxiv_2305_08520.pos_maxKineticDriving_of_step_bound`,
  `Papers.arxiv_2305_08520.reactionProb_le_one_and_increment_lt_of_step_bound`,
  `Papers.arxiv_2305_08520.boundaryIndex_add_walkerBoundaryIncrement_le_succ`,
  `Papers.arxiv_2305_08520.boundaryIndex_add_ge_of_mul_le`,
  `Papers.arxiv_2305_08520.reactionProb_pos_le_one_and_front_monotone_of_step_bound`.
* Section 3.2 (`\label{fixedbc}`, lines 195 and 201), Section 3.4
  (`\label{interface_discrete}`, lines 265–280), and Sections 4.1–4.2 (lines 432 and 471–473):
  `Papers.arxiv_2305_08520.unroundedRobinWalkers_eq_iff_mref_eq`,
  `Papers.arxiv_2305_08520.robinBoundaryWalkers_m0_ne_mref_witness`,
  `Papers.arxiv_2305_08520.claim_positivity_counterexample_without_minDriving`,
  `Papers.arxiv_2305_08520.claim_strict_front_growth_counterexample_zero_adsorbed`.

## Formalization notes

Three statement discrepancies in `arXiv:2305.08520v1` are recorded with exact characterizations,
concrete witnesses on Sections 4.1–4.2 model parameters, and repaired statements:
1. **Left Robin boundary scaling constant (`\label{4a28}`, lines 195 and 201)**: the discretized
   inflow Robin formula writes `b(τ_j) / m_0` in place of the dimensionless ratio `b(τ_j) / m_{ref}`
   from `\label{4a18}`. While `m_0 = m_{ref} = 0.5` in the constant-initial-profile simulations of
   Sections 4.1–4.3 (`u_0 = 1`), for any initial concentration `m_0 ≠ m_{ref}` (for example
   `m_{ref} = 0.5` and `m_0 = 1`, i.e. `u_0 = 2`, with Section 4.2 inflow parameters),
   `unroundedRobinWalkers` and `robinBoundaryWalkers` differ at `m_0` vs `m_{ref}`
   (`unroundedRobinWalkers_eq_iff_mref_eq`, `robinBoundaryWalkers_m0_ne_mref_witness`).
2. **Positivity hypothesis in the Section 3.4 Claim (lines 265–277)**: lines 265–268 state that
   `\label{4a25}` and the upper step-size bound `\label{4a30}` imply `0 < P_b(τ_j) ≤ 1`, before
   lines 274–277 note separately that preserving positivity requires
   `min_j (u(τ_j, z_{k_j}) - σ(h_j) / m_{ref}) > 0`. Without that minimum-driving hypothesis,
   `\label{4a30}` automatically implies `0 < maxKineticDriving`
   (`pos_maxKineticDriving_of_step_bound`) and guarantees `P_b(τ_j) ≤ 1` and sub-cell increments
   (`reactionProb_le_one_and_increment_lt_of_step_bound`), whereas a coupled two-step trajectory on
   positive Section 4.1/4.2 parameters satisfies `\label{4a25}` and `\label{4a30}` with positive
   maximum driving yet `P_b(τ_1) < 0` (`claim_positivity_counterexample_without_minDriving`).
3. **Strict step-by-step front advancement `h_{j+1} > h_j` (line 279)**: even when
   `min_j (u(τ_j, z_{k_j}) - σ(h_j) / m_{ref}) > 0` so that `0 < P_b(τ_j) ≤ 1`, each walker at
   `z_{k_j}` reflects left with probability `1 - P_b(τ_j) / 2 ≥ 1 / 2 > 0`. For any finite walker
   count `U_{k_j}`, the zero-adsorption outcome `N_j = 0` occurs with strictly positive probability
   `(1 - P_b(τ_j) / 2) ^ U_{k_j} > 0` and yields `h_{j+1} = h_j`
   (`claim_strict_front_growth_counterexample_zero_adsorbed`). The sharp repaired statement
   (`reactionProb_pos_le_one_and_front_monotone_of_step_bound`) establishes unconditional
   monotonicity `h_j ≤ h_{j+1}`, the equivalence `h_j < h_{j+1} ↔ 0 < N_j`, and strict front
   advancement in conditional expectation whenever `0 < U_{k_j}`.
-/

public section

namespace Papers.arxiv_2305_08520

/-! ### Reaction Probabilities and Kinetic-Diffusive Bridge -/

section ReactionProbability

/-- Continuum moving-boundary reaction probability `√(2 * Δτ) * h_deriv` associated with time step
`Δτ` and interface velocity `h_deriv`. -/
@[expose] noncomputable def continuumReactionProb (Δτ h_deriv : ℝ) : ℝ :=
  Real.sqrt (2 * Δτ) * h_deriv

/-- Definitional expansion of `Papers.arxiv_2305_08520.continuumReactionProb`. -/
theorem continuumReactionProb_def (Δτ h_deriv : ℝ) :
    continuumReactionProb Δτ h_deriv = Real.sqrt (2 * Δτ) * h_deriv := rfl

@[simp, grind =]
theorem continuumReactionProb_zero_left (h_deriv : ℝ) : continuumReactionProb 0 h_deriv = 0 := by
  simp [continuumReactionProb]

@[simp, grind =]
theorem continuumReactionProb_zero_right (Δτ : ℝ) : continuumReactionProb Δτ 0 = 0 := by
  simp [continuumReactionProb]

/-- Dimensionless kinetic driving term `u_val - σ hj / mref` at local concentration `u_val`, front
position `hj`, stress-response function `σ`, and reference concentration `mref`. -/
@[expose] noncomputable def kineticDriving (mref : ℝ) (σ : ℝ → ℝ) (u_val hj : ℝ) : ℝ :=
  u_val - σ hj / mref

/-- Definitional expansion of `Papers.arxiv_2305_08520.kineticDriving`. -/
theorem kineticDriving_def (mref : ℝ) (σ : ℝ → ℝ) (u_val hj : ℝ) :
    kineticDriving mref σ u_val hj = u_val - σ hj / mref := rfl

@[simp, grind =]
theorem kineticDriving_pos_iff {mref : ℝ} {σ : ℝ → ℝ} {u_val hj : ℝ} :
    0 < kineticDriving mref σ u_val hj ↔ σ hj / mref < u_val :=
  sub_pos

@[simp, grind =]
theorem kineticDriving_nonneg_iff {mref : ℝ} {σ : ℝ → ℝ} {u_val hj : ℝ} :
    0 ≤ kineticDriving mref σ u_val hj ↔ σ hj / mref ≤ u_val :=
  sub_nonneg

/-- Per-walker moving-boundary reaction probability
`(√(2 * Δτ) * A₀ / n) * (u_val - σ hj / mref)` for an `n`-scaled random walk with time step `Δτ`
and Thiele modulus `A₀`. -/
@[expose] noncomputable def reactionProb (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ)
    (u_val hj : ℝ) : ℝ :=
  (Real.sqrt (2 * Δτ) * A₀ / (n : ℝ)) * (u_val - σ hj / mref)

/-- Definitional expansion of `Papers.arxiv_2305_08520.reactionProb`. -/
theorem reactionProb_def (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ) (u_val hj : ℝ) :
    reactionProb Δτ A₀ mref σ n u_val hj =
      (Real.sqrt (2 * Δτ) * A₀ / (n : ℝ)) * (u_val - σ hj / mref) := rfl

@[simp, grind =]
theorem reactionProb_zero_time (A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ) (u_val hj : ℝ) :
    reactionProb 0 A₀ mref σ n u_val hj = 0 := by
  simp [reactionProb]

@[simp, grind =]
theorem reactionProb_zero_thiele (Δτ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ) (u_val hj : ℝ) :
    reactionProb Δτ 0 mref σ n u_val hj = 0 := by
  simp [reactionProb]

@[simp, grind =]
theorem reactionProb_zero_walkers (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (u_val hj : ℝ) :
    reactionProb Δτ A₀ mref σ 0 u_val hj = 0 := by
  simp [reactionProb]

/-- Factorization of `reactionProb` through `kineticDriving`. -/
theorem reactionProb_eq_mul_kineticDriving (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ)
    (u_val hj : ℝ) :
    reactionProb Δτ A₀ mref σ n u_val hj =
      (Real.sqrt (2 * Δτ) * A₀ / (n : ℝ)) * kineticDriving mref σ u_val hj := rfl

/-- The `n`-scaled per-walker `reactionProb` equals `continuumReactionProb` at kinetic velocity
`A₀ * (u_val - σ hj / mref)` divided by `n`. -/
theorem reactionProb_eq_continuumReactionProb_div (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ)
    (u_val hj : ℝ) :
    reactionProb Δτ A₀ mref σ n u_val hj =
      continuumReactionProb Δτ (A₀ * (u_val - σ hj / mref)) / (n : ℝ) := by
  rw [reactionProb_def, continuumReactionProb_def]
  ring

/-- Multiplying the per-walker `reactionProb` by a positive scaling factor `n > 0` recovers the
continuum reaction probability `continuumReactionProb Δτ (A₀ * (u_val - σ hj / mref))`. -/
theorem mul_reactionProb_eq_continuumReactionProb {n : ℕ} (hn : 0 < n) (Δτ A₀ mref : ℝ)
    (σ : ℝ → ℝ) (u_val hj : ℝ) :
    (n : ℝ) * reactionProb Δτ A₀ mref σ n u_val hj =
      continuumReactionProb Δτ (A₀ * (u_val - σ hj / mref)) := by
  rw [reactionProb_eq_continuumReactionProb_div]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')

/-- Under diffusive mesh scaling `Δz = √(2 * Δτ)` with `0 < Δτ`, the single-walker front
displacement `walkerBoundaryIncrement` equals `(Δz / 2) * reactionProb`. -/
theorem walkerBoundaryIncrement_eq_half_mul_reactionProb {Δτ Δz : ℝ} (hΔτ : 0 < Δτ)
    (hΔz : Δz = Real.sqrt (2 * Δτ)) (A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ) (u_val hj : ℝ) :
    walkerBoundaryIncrement Δτ A₀ mref σ n u_val hj =
      (Δz / 2) * reactionProb Δτ A₀ mref σ n u_val hj := by
  rw [walkerBoundaryIncrement_def, reactionProb_def, hΔz]
  have hsq : Real.sqrt (2 * Δτ) * Real.sqrt (2 * Δτ) = 2 * Δτ :=
    Real.mul_self_sqrt (by linarith)
  calc
    (Δτ * A₀ / (n : ℝ)) * (u_val - σ hj / mref)
      = ((2 * Δτ) / 2) * (A₀ / (n : ℝ)) * (u_val - σ hj / mref) := by ring
    _ = ((Real.sqrt (2 * Δτ) * Real.sqrt (2 * Δτ)) / 2) * (A₀ / (n : ℝ)) *
          (u_val - σ hj / mref) := by rw [hsq]
    _ = (Real.sqrt (2 * Δτ) / 2) *
          ((Real.sqrt (2 * Δτ) * A₀ / (n : ℝ)) * (u_val - σ hj / mref)) := by ring

/-- Strict positivity characterization of `reactionProb` for `0 < Δτ`, `0 < A₀`, and `0 < n`. -/
theorem reactionProb_pos_iff {Δτ A₀ mref : ℝ} {σ : ℝ → ℝ} {n : ℕ} {u_val hj : ℝ}
    (hΔτ : 0 < Δτ) (hA₀ : 0 < A₀) (hn : 0 < n) :
    0 < reactionProb Δτ A₀ mref σ n u_val hj ↔ σ hj / mref < u_val := by
  rw [reactionProb_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2Δτ : 0 < 2 * Δτ := by linarith
  have hc : 0 < Real.sqrt (2 * Δτ) * A₀ / (n : ℝ) := by positivity
  rw [mul_pos_iff_of_pos_left hc, sub_pos]

/-- Non-negativity characterization of `reactionProb` for `0 < Δτ`, `0 < A₀`, and `0 < n`. -/
theorem reactionProb_nonneg_iff {Δτ A₀ mref : ℝ} {σ : ℝ → ℝ} {n : ℕ} {u_val hj : ℝ}
    (hΔτ : 0 < Δτ) (hA₀ : 0 < A₀) (hn : 0 < n) :
    0 ≤ reactionProb Δτ A₀ mref σ n u_val hj ↔ σ hj / mref ≤ u_val := by
  rw [reactionProb_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2Δτ : 0 < 2 * Δτ := by linarith
  have hc : 0 < Real.sqrt (2 * Δτ) * A₀ / (n : ℝ) := by positivity
  rw [mul_nonneg_iff_of_pos_left hc, sub_nonneg]

/-- Strict negativity characterization of `reactionProb` for `0 < Δτ`, `0 < A₀`, and `0 < n`. -/
theorem reactionProb_neg_iff {Δτ A₀ mref : ℝ} {σ : ℝ → ℝ} {n : ℕ} {u_val hj : ℝ}
    (hΔτ : 0 < Δτ) (hA₀ : 0 < A₀) (hn : 0 < n) :
    reactionProb Δτ A₀ mref σ n u_val hj < 0 ↔ u_val < σ hj / mref := by
  rw [← not_le, reactionProb_nonneg_iff hΔτ hA₀ hn, not_le]

end ReactionProbability

/-! ### Uniform `(0, 1)` Threshold Law and Partial-Reflection `PMF` at `z_{k_j}` -/

section PartialReflectionPMF

/-- The open unit interval `(0, 1)` has unit Lebesgue measure on `ℝ`. -/
theorem volume_Ioo_zero_one : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) = 1 := by
  rw [Real.volume_Ioo]
  norm_num

/-- For `Pb ≤ 1`, the sub-threshold set `{r ∈ (0, 1) | r < Pb}` has Lebesgue measure
`ENNReal.ofReal Pb`. -/
theorem volume_Ioo_zero_one_lt {Pb : ℝ} (hPb₁ : Pb ≤ 1) :
    MeasureTheory.volume {r ∈ Set.Ioo (0 : ℝ) 1 | r < Pb} = ENNReal.ofReal Pb := by
  have hset : {r ∈ Set.Ioo (0 : ℝ) 1 | r < Pb} = Set.Ioo (0 : ℝ) Pb := by
    ext r
    simp only [Set.mem_Ioo]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_le hPb₁⟩, h.2⟩⟩
  rw [hset, Real.volume_Ioo, sub_zero]

/-- For `0 ≤ Pb`, the complementary reflection set `{r ∈ (0, 1) | Pb ≤ r}` has Lebesgue measure
`ENNReal.ofReal (1 - Pb)`. -/
theorem volume_Ioo_zero_one_ge {Pb : ℝ} (hPb₀ : 0 ≤ Pb) :
    MeasureTheory.volume {r ∈ Set.Ioo (0 : ℝ) 1 | Pb ≤ r} = ENNReal.ofReal (1 - Pb) := by
  apply le_antisymm
  · calc
      MeasureTheory.volume {r ∈ Set.Ioo (0 : ℝ) 1 | Pb ≤ r}
        ≤ MeasureTheory.volume (Set.Ico Pb 1) := by
            refine MeasureTheory.measure_mono fun r hr ↦ ?_
            exact ⟨hr.2, hr.1.2⟩
      _ = ENNReal.ofReal (1 - Pb) := Real.volume_Ico
  · calc
      ENNReal.ofReal (1 - Pb)
        = MeasureTheory.volume (Set.Ioo Pb 1) := Real.volume_Ioo.symm
      _ ≤ MeasureTheory.volume {r ∈ Set.Ioo (0 : ℝ) 1 | Pb ≤ r} := by
            refine MeasureTheory.measure_mono fun r hr ↦ ?_
            exact ⟨⟨hPb₀.trans_lt hr.1, hr.2⟩, hr.1.le⟩

/-- Combined Lebesgue threshold law on `(0, 1)` for a reaction probability `Pb ∈ [0, 1]`:
comparing a uniform draw `r ∈ (0, 1)` against `r < Pb` and `Pb ≤ r` yields exact probabilities
`ENNReal.ofReal Pb` and `ENNReal.ofReal (1 - Pb)` summing to `1`. -/
theorem volume_Ioo_zero_one_threshold {Pb : ℝ} (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    MeasureTheory.volume {r ∈ Set.Ioo (0 : ℝ) 1 | r < Pb} = ENNReal.ofReal Pb ∧
      MeasureTheory.volume {r ∈ Set.Ioo (0 : ℝ) 1 | Pb ≤ r} = ENNReal.ofReal (1 - Pb) ∧
      ENNReal.ofReal Pb + ENNReal.ofReal (1 - Pb) = 1 := by
  refine ⟨volume_Ioo_zero_one_lt hPb₁, volume_Ioo_zero_one_ge hPb₀, ?_⟩
  rw [← ENNReal.ofReal_add hPb₀ (sub_nonneg.mpr hPb₁), add_sub_cancel, ENNReal.ofReal_one]

/-- Bernoulli adsorption coin on `Bool` for reaction probability `Pb ∈ [0, 1]`, assigning
`ENNReal.ofReal Pb` to `true` (adsorption at `z_{k_j}`) and `ENNReal.ofReal (1 - Pb)` to `false`
(reflection to `z_{k_j - 1}`). -/
noncomputable abbrev adsorptionCoinPMF (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) : PMF Bool :=
  (ProbabilityTheory.bernoulliMeasure true false ⟨Pb, hPb₀, hPb₁⟩).toPMF

@[simp, grind =]
theorem adsorptionCoinPMF_apply_true (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    adsorptionCoinPMF Pb hPb₀ hPb₁ true = ENNReal.ofReal Pb := by
  rw [MeasureTheory.Measure.toPMF_apply,
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by decide : false ∉ ({true} : Set Bool))]
  exact (ENNReal.ofReal_eq_coe_nnreal hPb₀).symm

@[simp, grind =]
theorem adsorptionCoinPMF_apply_false (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    adsorptionCoinPMF Pb hPb₀ hPb₁ false = ENNReal.ofReal (1 - Pb) := by
  rw [MeasureTheory.Measure.toPMF_apply,
    ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by decide : true ∉ ({false} : Set Bool)) rfl]
  exact (ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hPb₁)).symm

/-- Pointwise evaluation formula for `Papers.arxiv_2305_08520.adsorptionCoinPMF`. -/
theorem adsorptionCoinPMF_def (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) (c : Bool) :
    adsorptionCoinPMF Pb hPb₀ hPb₁ c =
      if c then ENNReal.ofReal Pb else ENNReal.ofReal (1 - Pb) := by
  cases c
  · simp [adsorptionCoinPMF_apply_false]
  · simp [adsorptionCoinPMF_apply_true]

/-- `adsorptionCoinPMF` at `true` coincides with the Lebesgue measure of `{r ∈ (0, 1) | r < Pb}`. -/
theorem adsorptionCoinPMF_true_eq_volume (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    adsorptionCoinPMF Pb hPb₀ hPb₁ true =
      MeasureTheory.volume {r ∈ Set.Ioo (0 : ℝ) 1 | r < Pb} := by
  rw [adsorptionCoinPMF_apply_true, volume_Ioo_zero_one_lt hPb₁]

/-- `adsorptionCoinPMF` at `false` coincides with the Lebesgue measure of
`{r ∈ (0, 1) | Pb ≤ r}`. -/
theorem adsorptionCoinPMF_false_eq_volume (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    adsorptionCoinPMF Pb hPb₀ hPb₁ false =
      MeasureTheory.volume {r ∈ Set.Ioo (0 : ℝ) 1 | Pb ≤ r} := by
  rw [adsorptionCoinPMF_apply_false, volume_Ioo_zero_one_ge hPb₀]

/-- Coupled one-step transition law on `ℤ × Bool` for a walker at the moving-boundary node
`z_{k_j}` with reaction probability `Pb ∈ [0, 1]`, constructed via monadic bind on
`symmetricStepPMF`:
* if the step draw `p` satisfies `p ≠ 1` (i.e. `p = -1`), the walker steps left to relative offset
  `-1` without pushing the front (`(-1, false)`);
* if `p = 1`, `adsorptionCoinPMF` is sampled so `true` yields adsorption at relative offset `0`
  with front advancement (`(0, true)`) and `false` yields reflection to relative offset `-1`
  without front advancement (`(-1, false)`). -/
@[expose] noncomputable def boundaryWalkerStepPMF (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    PMF (ℤ × Bool) :=
  symmetricStepPMF.bind fun p ↦
    if p = 1 then
      (adsorptionCoinPMF Pb hPb₀ hPb₁).bind fun c ↦
        if c then PMF.pure (0, true) else PMF.pure (-1, false)
    else
      PMF.pure (-1, false)

/-- Definitional expansion of `Papers.arxiv_2305_08520.boundaryWalkerStepPMF`. -/
theorem boundaryWalkerStepPMF_def (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    boundaryWalkerStepPMF Pb hPb₀ hPb₁ =
      symmetricStepPMF.bind fun p ↦
        if p = 1 then
          (adsorptionCoinPMF Pb hPb₀ hPb₁).bind fun c ↦
            if c then PMF.pure (0, true) else PMF.pure (-1, false)
        else
          PMF.pure (-1, false) := rfl

private lemma tsum_symmetricStepPMF_ennreal (f : ℤ → ENNReal) :
    (∑' p : ℤ, symmetricStepPMF p * f p) =
      (1 / 2 : ENNReal) * f (-1) + (1 / 2 : ENNReal) * f 1 := by
  rw [tsum_eq_sum (s := ({-1, 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1), symmetricStepPMF_apply_neg_one,
      symmetricStepPMF_apply_one]
  · intro p hp
    have h_neg : p ≠ -1 := fun h ↦ hp (by simp [h])
    have h_one : p ≠ 1 := fun h ↦ hp (by simp [h])
    rw [symmetricStepPMF_apply_of_ne h_neg h_one, zero_mul]

private lemma half_ennreal_eq_ofReal : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma boundaryWalkerStepPMF_apply_raw (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1)
    (x : ℤ × Bool) :
    boundaryWalkerStepPMF Pb hPb₀ hPb₁ x =
      (1 / 2 : ENNReal) * PMF.pure (-1, false) x +
        (1 / 2 : ENNReal) *
          (ENNReal.ofReal Pb * PMF.pure (0, true) x +
            ENNReal.ofReal (1 - Pb) * PMF.pure (-1, false) x) := by
  rw [boundaryWalkerStepPMF_def, PMF.bind_apply, tsum_symmetricStepPMF_ennreal]
  have hneg : ((-1 : ℤ) = 1) = False := by decide
  simp only [hneg, Bool.false_eq_true, ↓reduceIte, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    adsorptionCoinPMF_apply_true, adsorptionCoinPMF_apply_false]

/-- Adsorption outcome `(0, true)` under `boundaryWalkerStepPMF` has probability mass
`ENNReal.ofReal (Pb / 2)`. -/
@[simp, grind =]
theorem boundaryWalkerStepPMF_apply_adsorb (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    boundaryWalkerStepPMF Pb hPb₀ hPb₁ (0, true) = ENNReal.ofReal (Pb / 2) := by
  rw [boundaryWalkerStepPMF_apply_raw, PMF.pure_apply_self,
    PMF.pure_apply_of_ne _ _ (by decide : ((0 : ℤ), true) ≠ (-1, false)), mul_zero, zero_add,
    mul_zero, add_zero, mul_one, half_ennreal_eq_ofReal,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

/-- Left-step and partial-reflection outcome `(-1, false)` under `boundaryWalkerStepPMF` has
probability mass `ENNReal.ofReal (1 - Pb / 2)`. -/
@[simp, grind =]
theorem boundaryWalkerStepPMF_apply_reflectLeft (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    boundaryWalkerStepPMF Pb hPb₀ hPb₁ (-1, false) = ENNReal.ofReal (1 - Pb / 2) := by
  rw [boundaryWalkerStepPMF_apply_raw, PMF.pure_apply_self,
    PMF.pure_apply_of_ne _ _ (by decide : ((-1 : ℤ), false) ≠ (0, true)), mul_zero, zero_add,
    mul_one, mul_one, half_ennreal_eq_ofReal,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hPb₁))]
  congr 1
  ring

/-- `boundaryWalkerStepPMF` assigns zero mass to every outcome outside
`{(-1, false), (0, true)}`. -/
theorem boundaryWalkerStepPMF_apply_of_ne (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1)
    {x : ℤ × Bool} (hx₁ : x ≠ (-1, false)) (hx₂ : x ≠ (0, true)) :
    boundaryWalkerStepPMF Pb hPb₀ hPb₁ x = 0 := by
  rw [boundaryWalkerStepPMF_apply_raw, PMF.pure_apply_of_ne _ _ hx₁,
    PMF.pure_apply_of_ne _ _ hx₂]
  simp

/-- Real-valued transition probability `(boundaryWalkerStepPMF Pb hPb₀ hPb₁ x).toReal` of outcome
`x : ℤ × Bool` for a walker at the moving-boundary node `z_{k_j}`. -/
@[expose] noncomputable def boundaryWalkerProb (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1)
    (x : ℤ × Bool) : ℝ :=
  (boundaryWalkerStepPMF Pb hPb₀ hPb₁ x).toReal

/-- Definitional expansion of `Papers.arxiv_2305_08520.boundaryWalkerProb`. -/
theorem boundaryWalkerProb_def (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) (x : ℤ × Bool) :
    boundaryWalkerProb Pb hPb₀ hPb₁ x = (boundaryWalkerStepPMF Pb hPb₀ hPb₁ x).toReal := rfl

/-- Real-valued adsorption probability `boundaryWalkerProb Pb hPb₀ hPb₁ (0, true) = Pb / 2`. -/
@[simp, grind =]
theorem boundaryWalkerProb_adsorb (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    boundaryWalkerProb Pb hPb₀ hPb₁ (0, true) = Pb / 2 := by
  rw [boundaryWalkerProb_def, boundaryWalkerStepPMF_apply_adsorb,
    ENNReal.toReal_ofReal (by linarith)]

/-- Real-valued left-transition probability
`boundaryWalkerProb Pb hPb₀ hPb₁ (-1, false) = 1 - Pb / 2`. -/
@[simp, grind =]
theorem boundaryWalkerProb_reflectLeft (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    boundaryWalkerProb Pb hPb₀ hPb₁ (-1, false) = 1 - Pb / 2 := by
  rw [boundaryWalkerProb_def, boundaryWalkerStepPMF_apply_reflectLeft,
    ENNReal.toReal_ofReal (by linarith)]

/-- The real transition probability of moving left from the boundary node `z_{k_j}` to `z_{k_j - 1}`
is always at least `1 / 2`. -/
theorem half_le_boundaryWalkerProb_reflectLeft (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    1 / 2 ≤ boundaryWalkerProb Pb hPb₀ hPb₁ (-1, false) := by
  rw [boundaryWalkerProb_reflectLeft]
  linarith

/-- Strict positivity of the left-transition probability `boundaryWalkerProb ... (-1, false)`. -/
theorem boundaryWalkerProb_reflectLeft_pos (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    0 < boundaryWalkerProb Pb hPb₀ hPb₁ (-1, false) := by
  linarith [half_le_boundaryWalkerProb_reflectLeft Pb hPb₀ hPb₁]

/-- Real transition probability `boundaryWalkerProb` vanishes outside `{(-1, false), (0, true)}`. -/
theorem boundaryWalkerProb_of_ne (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1)
    {x : ℤ × Bool} (hx₁ : x ≠ (-1, false)) (hx₂ : x ≠ (0, true)) :
    boundaryWalkerProb Pb hPb₀ hPb₁ x = 0 := by
  rw [boundaryWalkerProb_def, boundaryWalkerStepPMF_apply_of_ne Pb hPb₀ hPb₁ hx₁ hx₂,
    ENNReal.toReal_zero]

/-- Total real probability mass of the two boundary outcomes `(-1, false)` and `(0, true)` equals
`1`. -/
theorem boundaryWalkerProb_reflectLeft_add_adsorb (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    boundaryWalkerProb Pb hPb₀ hPb₁ (-1, false) +
      boundaryWalkerProb Pb hPb₀ hPb₁ (0, true) = 1 := by
  rw [boundaryWalkerProb_reflectLeft, boundaryWalkerProb_adsorb]
  ring

/-- For strictly positive reaction probability `0 < Pb`, the support of `boundaryWalkerStepPMF` is
`{(-1, false), (0, true)}`. -/
theorem support_boundaryWalkerStepPMF_of_pos {Pb : ℝ} (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1)
    (hPb : 0 < Pb) :
    (boundaryWalkerStepPMF Pb hPb₀ hPb₁).support = {(-1, false), (0, true)} := by
  ext x
  simp only [PMF.mem_support_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases Decidable.eq_or_ne x (-1, false) with rfl | hx₁
  · simp only [boundaryWalkerStepPMF_apply_reflectLeft, ne_eq, ENNReal.ofReal_eq_zero, not_le,
      true_or, iff_true]
    linarith
  · rcases Decidable.eq_or_ne x (0, true) with rfl | hx₂
    · simp only [boundaryWalkerStepPMF_apply_adsorb, ne_eq, ENNReal.ofReal_eq_zero, not_le,
        or_true, iff_true]
      linarith
    · simp [boundaryWalkerStepPMF_apply_of_ne Pb hPb₀ hPb₁ hx₁ hx₂, hx₁, hx₂]

/-- When the reaction probability vanishes (`Pb = 0`), every boundary walker transitions to
`(-1, false)`, so the support of `boundaryWalkerStepPMF` is `{(-1, false)}`. -/
theorem support_boundaryWalkerStepPMF_of_eq_zero {Pb : ℝ} (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1)
    (hPb : Pb = 0) :
    (boundaryWalkerStepPMF Pb hPb₀ hPb₁).support = {(-1, false)} := by
  ext x
  simp only [PMF.mem_support_iff, Set.mem_singleton_iff]
  rcases Decidable.eq_or_ne x (-1, false) with rfl | hx₁
  · simp [boundaryWalkerStepPMF_apply_reflectLeft, hPb]
  · rcases Decidable.eq_or_ne x (0, true) with rfl | hx₂
    · simp [boundaryWalkerStepPMF_apply_adsorb, hPb]
    · simp [boundaryWalkerStepPMF_apply_of_ne Pb hPb₀ hPb₁ hx₁ hx₂, hx₁]

@[simp, grind =]
theorem support_boundaryWalkerStepPMF_zero (hPb₀ : (0 : ℝ) ≤ 0) (hPb₁ : (0 : ℝ) ≤ 1) :
    (boundaryWalkerStepPMF 0 hPb₀ hPb₁).support = {(-1, false)} :=
  support_boundaryWalkerStepPMF_of_eq_zero hPb₀ hPb₁ rfl

/-- Expectation of any observable `f : ℤ × Bool → ℝ` under `boundaryWalkerProb` reduces to the
two-outcome weighted sum `(1 - Pb / 2) * f (-1, false) + (Pb / 2) * f (0, true)`. -/
theorem tsum_boundaryWalkerProb_mul (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1)
    (f : ℤ × Bool → ℝ) :
    (∑' outcome : ℤ × Bool, boundaryWalkerProb Pb hPb₀ hPb₁ outcome * f outcome) =
      (1 - Pb / 2) * f (-1, false) + (Pb / 2) * f (0, true) := by
  rw [tsum_eq_sum (s := ({(-1, false), (0, true)} : Finset (ℤ × Bool)))]
  · rw [Finset.sum_pair (by decide : ((-1 : ℤ), false) ≠ (0, true)),
      boundaryWalkerProb_reflectLeft, boundaryWalkerProb_adsorb]
  · intro x hx
    have hx₁ : x ≠ (-1, false) := fun h ↦ hx (by simp [h])
    have hx₂ : x ≠ (0, true) := fun h ↦ hx (by simp [h])
    rw [boundaryWalkerProb_of_ne Pb hPb₀ hPb₁ hx₁ hx₂, zero_mul]

/-- Expected single-walker front displacement under `boundaryWalkerProb` when adsorption (`true`)
contributes `δh` and left-movement/reflection (`false`) contributes `0` equals `(Pb / 2) * δh`. -/
theorem expected_boundaryWalker_displacement (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1)
    (δh : ℝ) :
    (∑' outcome : ℤ × Bool,
        boundaryWalkerProb Pb hPb₀ hPb₁ outcome * (if outcome.2 then δh else 0)) =
      (Pb / 2) * δh := by
  rw [tsum_boundaryWalkerProb_mul]
  simp

/-- Expected single-walker moving-boundary increment under `boundaryWalkerProb` equals
`(Pb / 2) * walkerBoundaryIncrement Δτ A₀ mref σ n u_val hj`. -/
theorem expected_boundaryWalker_walkerBoundaryIncrement (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1)
    (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ) (u_val hj : ℝ) :
    (∑' outcome : ℤ × Bool,
        boundaryWalkerProb Pb hPb₀ hPb₁ outcome *
          (if outcome.2 then walkerBoundaryIncrement Δτ A₀ mref σ n u_val hj else 0)) =
      (Pb / 2) * walkerBoundaryIncrement Δτ A₀ mref σ n u_val hj :=
  expected_boundaryWalker_displacement Pb hPb₀ hPb₁
    (walkerBoundaryIncrement Δτ A₀ mref σ n u_val hj)

/-- Post-crossing node interiorization: if `0 < Δz` and an updated front position `h'` reaches or
crosses the right neighbor node `spaceNode Δz (boundaryIndex Δz hj + 1)`, then the previous
boundary index `boundaryIndex Δz hj` becomes strictly smaller than `boundaryIndex Δz h'` and hence
at most `boundaryIndex Δz h' - 1`. -/
theorem boundaryIndex_lt_and_le_pred_of_crossing {Δz hj h' : ℝ} (hΔz : 0 < Δz)
    (hcross : spaceNode Δz (boundaryIndex Δz hj + 1) ≤ h') :
    boundaryIndex Δz hj < boundaryIndex Δz h' ∧
      boundaryIndex Δz hj ≤ boundaryIndex Δz h' - 1 := by
  have hle : boundaryIndex Δz hj + 1 ≤ boundaryIndex Δz h' :=
    (spaceNode_boundaryIndex_succ_le_iff hΔz).mp hcross
  omega

/-- Once an updated front `h'` crosses `spaceNode Δz (boundaryIndex Δz hj + 1)` at an interior
lattice index `1 ≤ boundaryIndex Δz hj`, both symmetric walk steps `p ∈ symmetricStepPMF.support`
from `boundaryIndex Δz hj` land inside `[0, boundaryIndex Δz h']`. -/
theorem interior_step_bounds_of_crossing {Δz hj h' : ℝ} {p : ℤ} (hΔz : 0 < Δz)
    (hk : 1 ≤ boundaryIndex Δz hj) (hcross : spaceNode Δz (boundaryIndex Δz hj + 1) ≤ h')
    (hp : p ∈ symmetricStepPMF.support) :
    0 ≤ boundaryIndex Δz hj + p ∧ boundaryIndex Δz hj + p ≤ boundaryIndex Δz h' := by
  have hpred := (boundaryIndex_lt_and_le_pred_of_crossing hΔz hcross).2
  rw [support_symmetricStepPMF, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl <;> omega

end PartialReflectionPMF

/-! ### Multi-Walker Product Measure at the Moving Boundary -/

section MultiWalkerProductMeasure

private lemma integrable_adsorbed_indicator_single (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    MeasureTheory.Integrable (fun x : ℤ × Bool ↦ if x.2 then (1 : ℝ) else 0)
      (boundaryWalkerStepPMF Pb hPb₀ hPb₁).toMeasure := by
  refine MeasureTheory.Integrable.of_mem_Icc 0 1 ?_ ?_
  · exact (Measurable.ite (measurable_snd (measurableSet_singleton true))
      measurable_const measurable_const).aemeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x.2 <;> simp [hx]

private lemma integrable_adsorbed_indicator_coord (U : ℕ) (Pb : ℝ) (hPb₀ : 0 ≤ Pb)
    (hPb₁ : Pb ≤ 1) (k : Fin U) :
    MeasureTheory.Integrable (fun ω : Fin U → ℤ × Bool ↦ if (ω k).2 then (1 : ℝ) else 0)
      (MeasureTheory.Measure.pi fun _ : Fin U ↦
        (boundaryWalkerStepPMF Pb hPb₀ hPb₁).toMeasure) := by
  refine MeasureTheory.Integrable.of_mem_Icc 0 1 ?_ ?_
  · exact (Measurable.ite ((measurable_snd.comp (measurable_pi_apply k))
      (measurableSet_singleton true)) measurable_const measurable_const).aemeasurable
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    by_cases hω : (ω k).2 <;> simp [hω]

/-- Under the `U`-fold independent product measure of `boundaryWalkerStepPMF Pb hPb₀ hPb₁`, the
probability that all `U` walkers at `z_{k_j}` fail to adsorb (`(ω k).2 = false` for all `k`)
equals `ENNReal.ofReal ((1 - Pb / 2) ^ U)`. -/
theorem boundaryWalkers_zero_adsorbed_prob (U : ℕ) (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    MeasureTheory.Measure.pi
        (fun _ : Fin U ↦ (boundaryWalkerStepPMF Pb hPb₀ hPb₁).toMeasure)
        {ω : Fin U → ℤ × Bool | ∀ k, (ω k).2 = false} =
      ENNReal.ofReal ((1 - Pb / 2) ^ U) := by
  have hset :
      {ω : Fin U → ℤ × Bool | ∀ k, (ω k).2 = false} =
        Set.pi Set.univ (fun _ : Fin U ↦ {x : ℤ × Bool | x.2 = false}) := by
    ext ω
    simp
  have hsingle :
      (boundaryWalkerStepPMF Pb hPb₀ hPb₁).toMeasure {x : ℤ × Bool | x.2 = false} =
        ENNReal.ofReal (1 - Pb / 2) := by
    rw [PMF.toMeasure_apply_eq_tsum, tsum_eq_single ((-1 : ℤ), false)]
    · rw [Set.indicator_of_mem (by simp : ((-1 : ℤ), false).2 = false),
        boundaryWalkerStepPMF_apply_reflectLeft]
    · intro x hx
      by_cases hx₂ : x.2 = false
      · have hx_adsorb : x ≠ (0, true) := by
          intro h
          have h2 := congrArg Prod.snd h
          simp [hx₂] at h2
        rw [Set.indicator_of_mem hx₂, boundaryWalkerStepPMF_apply_of_ne Pb hPb₀ hPb₁ hx hx_adsorb]
      · exact Set.indicator_of_notMem hx₂ _
  rw [hset, MeasureTheory.Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hsingle, ← ENNReal.ofReal_pow (by linarith)]

/-- Expected number of adsorbing walkers among `U` independent walkers at `z_{k_j}` under the
product measure `MeasureTheory.Measure.pi` of `boundaryWalkerStepPMF Pb hPb₀ hPb₁` equals
`(U : ℝ) * (Pb / 2)`. -/
theorem expected_adsorbed_count (U : ℕ) (Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    ∫ ω : Fin U → ℤ × Bool, (∑ k : Fin U, if (ω k).2 then (1 : ℝ) else 0)
        ∂(MeasureTheory.Measure.pi fun _ ↦ (boundaryWalkerStepPMF Pb hPb₀ hPb₁).toMeasure) =
      (U : ℝ) * (Pb / 2) := by
  let μ₀ : MeasureTheory.Measure (ℤ × Bool) := (boundaryWalkerStepPMF Pb hPb₀ hPb₁).toMeasure
  let μ : MeasureTheory.Measure (Fin U → ℤ × Bool) := MeasureTheory.Measure.pi fun _ ↦ μ₀
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin U)),
      MeasureTheory.Integrable (fun ω : Fin U → ℤ × Bool ↦ if (ω k).2 then (1 : ℝ) else 0) μ :=
    fun k _ ↦ integrable_adsorbed_indicator_coord U Pb hPb₀ hPb₁ k
  have hg_aesm :
      MeasureTheory.AEStronglyMeasurable (fun x : ℤ × Bool ↦ if x.2 then (1 : ℝ) else 0) μ₀ :=
    (Measurable.ite (measurable_snd (measurableSet_singleton true))
      measurable_const measurable_const).aestronglyMeasurable
  have hsingle :
      ∫ x : ℤ × Bool, (if x.2 then (1 : ℝ) else 0) ∂μ₀ = Pb / 2 := by
    rw [PMF.integral_eq_tsum (boundaryWalkerStepPMF Pb hPb₀ hPb₁) _
      (integrable_adsorbed_indicator_single Pb hPb₀ hPb₁)]
    simpa [boundaryWalkerProb_def, smul_eq_mul] using
      expected_boundaryWalker_displacement Pb hPb₀ hPb₁ 1
  calc
    ∫ ω : Fin U → ℤ × Bool, (∑ k : Fin U, if (ω k).2 then (1 : ℝ) else 0) ∂μ
      = ∑ k : Fin U, ∫ ω : Fin U → ℤ × Bool, (if (ω k).2 then (1 : ℝ) else 0) ∂μ :=
          MeasureTheory.integral_finsetSum Finset.univ hint
    _ = ∑ _k : Fin U, ∫ x : ℤ × Bool, (if x.2 then (1 : ℝ) else 0) ∂μ₀ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hmp := (MeasureTheory.measurePreserving_eval (fun _ : Fin U ↦ μ₀) k).map_eq
          have himap := MeasureTheory.integral_map (μ := μ)
            (measurable_pi_apply k).aemeasurable (hmp ▸ hg_aesm)
          rw [hmp] at himap
          exact himap.symm
    _ = ∑ _k : Fin U, (Pb / 2) := by simp only [hsingle]
    _ = (U : ℝ) * (Pb / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Expected explicit Euler front update `eulerBoundaryStep` driven by `U` independent walkers at
`z_{k_j}` under the product measure `MeasureTheory.Measure.pi` of
`boundaryWalkerStepPMF Pb hPb₀ hPb₁` equals
`hj + (U : ℝ) * (Pb / 2) * walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj`. -/
theorem expected_eulerBoundaryStep_eq (U : ℕ) (hj Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ)
    (u_bdry Pb : ℝ) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) :
    ∫ ω : Fin U → ℤ × Bool,
        eulerBoundaryStep hj (∑ k : Fin U, if (ω k).2 then (1 : ℕ) else 0)
          Δτ A₀ mref σ n u_bdry
        ∂(MeasureTheory.Measure.pi fun _ ↦ (boundaryWalkerStepPMF Pb hPb₀ hPb₁).toMeasure) =
      hj + (U : ℝ) * (Pb / 2) * walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj := by
  let μ₀ : MeasureTheory.Measure (ℤ × Bool) := (boundaryWalkerStepPMF Pb hPb₀ hPb₁).toMeasure
  let μ : MeasureTheory.Measure (Fin U → ℤ × Bool) := MeasureTheory.Measure.pi fun _ ↦ μ₀
  let f : (Fin U → ℤ × Bool) → ℝ := fun ω ↦ ∑ k : Fin U, if (ω k).2 then (1 : ℝ) else 0
  let δh : ℝ := walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj
  have hcast : ∀ ω : Fin U → ℤ × Bool,
      eulerBoundaryStep hj (∑ k : Fin U, if (ω k).2 then (1 : ℕ) else 0)
          Δτ A₀ mref σ n u_bdry =
        hj + f ω * δh := by
    intro ω
    rw [eulerBoundaryStep_def, totalBoundaryIncrement_def]
    simp only [f, δh, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  have hf_int : MeasureTheory.Integrable f μ := by
    refine MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ ?_
    exact integrable_adsorbed_indicator_coord U Pb hPb₀ hPb₁ k
  have hconst_int : MeasureTheory.Integrable (fun _ : Fin U → ℤ × Bool ↦ hj) μ :=
    MeasureTheory.integrable_const hj
  have hmul_int : MeasureTheory.Integrable (fun ω ↦ f ω * δh) μ :=
    hf_int.mul_const δh
  simp_rw [hcast]
  rw [MeasureTheory.integral_add hconst_int hmul_int, MeasureTheory.integral_const,
    MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul,
    MeasureTheory.integral_mul_const, expected_adsorbed_count U Pb hPb₀ hPb₁]

/-- Strict front advancement in expectation under the `U`-fold product measure of
`boundaryWalkerStepPMF Pb hPb₀ hPb₁` whenever `0 < U`, `0 < Pb ≤ 1`, and
`0 < walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj`. -/
theorem lt_expected_eulerBoundaryStep_of_pos {U : ℕ} {hj Δτ A₀ mref : ℝ} {σ : ℝ → ℝ}
    {n : ℕ} {u_bdry Pb : ℝ} (hU : 0 < U) (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1) (hPb : 0 < Pb)
    (hinc : 0 < walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj) :
    hj < ∫ ω : Fin U → ℤ × Bool,
      eulerBoundaryStep hj (∑ k : Fin U, if (ω k).2 then (1 : ℕ) else 0)
        Δτ A₀ mref σ n u_bdry
      ∂(MeasureTheory.Measure.pi fun _ ↦ (boundaryWalkerStepPMF Pb hPb₀ hPb₁).toMeasure) := by
  rw [expected_eulerBoundaryStep_eq]
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
  have hpos :
      0 < (U : ℝ) * (Pb / 2) * walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj := by
    positivity
  linarith

end MultiWalkerProductMeasure

/-! ### Time-Step Stability and Sub-Cell Increment Bounds -/

section StepBoundAndStability

/-- Maximum dimensionless kinetic driving `max_{0 ≤ j < M} (u_bdry j - σ (h j) / mref)` across a
non-empty finite horizon of `M > 0` time steps. -/
@[expose] noncomputable def maxKineticDriving (M : ℕ) (hM : 0 < M) (mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry h : ℕ → ℝ) : ℝ :=
  (Finset.range M).sup' (Finset.nonempty_range_iff.mpr hM.ne')
    (fun j ↦ u_bdry j - σ (h j) / mref)

/-- Definitional expansion of `Papers.arxiv_2305_08520.maxKineticDriving`. -/
theorem maxKineticDriving_def (M : ℕ) (hM : 0 < M) (mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry h : ℕ → ℝ) :
    maxKineticDriving M hM mref σ u_bdry h =
      (Finset.range M).sup' (Finset.nonempty_range_iff.mpr hM.ne')
        (fun j ↦ u_bdry j - σ (h j) / mref) := rfl

/-- Minimum dimensionless kinetic driving `min_{0 ≤ j < M} (u_bdry j - σ (h j) / mref)` across a
non-empty finite horizon of `M > 0` time steps. -/
@[expose] noncomputable def minKineticDriving (M : ℕ) (hM : 0 < M) (mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry h : ℕ → ℝ) : ℝ :=
  (Finset.range M).inf' (Finset.nonempty_range_iff.mpr hM.ne')
    (fun j ↦ u_bdry j - σ (h j) / mref)

/-- Definitional expansion of `Papers.arxiv_2305_08520.minKineticDriving`. -/
theorem minKineticDriving_def (M : ℕ) (hM : 0 < M) (mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry h : ℕ → ℝ) :
    minKineticDriving M hM mref σ u_bdry h =
      (Finset.range M).inf' (Finset.nonempty_range_iff.mpr hM.ne')
        (fun j ↦ u_bdry j - σ (h j) / mref) := rfl

/-- Pointwise lower bound `minKineticDriving ≤ u_bdry j - σ (h j) / mref` for `j < M`. -/
theorem minKineticDriving_le_of_lt {M j : ℕ} (hM : 0 < M) (hj : j < M) (mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry h : ℕ → ℝ) :
    minKineticDriving M hM mref σ u_bdry h ≤ u_bdry j - σ (h j) / mref :=
  Finset.inf'_le _ (Finset.mem_range.mpr hj)

/-- Pointwise upper bound `u_bdry j - σ (h j) / mref ≤ maxKineticDriving` for `j < M`. -/
theorem le_maxKineticDriving_of_lt {M j : ℕ} (hM : 0 < M) (hj : j < M) (mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry h : ℕ → ℝ) :
    u_bdry j - σ (h j) / mref ≤ maxKineticDriving M hM mref σ u_bdry h :=
  Finset.le_sup' (fun k ↦ u_bdry k - σ (h k) / mref) (Finset.mem_range.mpr hj)

/-- Ordering `minKineticDriving ≤ maxKineticDriving` over any non-empty horizon `0 < M`. -/
theorem minKineticDriving_le_maxKineticDriving {M : ℕ} (hM : 0 < M) (mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry h : ℕ → ℝ) :
    minKineticDriving M hM mref σ u_bdry h ≤ maxKineticDriving M hM mref σ u_bdry h :=
  (minKineticDriving_le_of_lt hM hM mref σ u_bdry h).trans
    (le_maxKineticDriving_of_lt hM hM mref σ u_bdry h)

/-- Positive minimum kinetic driving implies positive maximum kinetic driving. -/
theorem pos_maxKineticDriving_of_pos_minKineticDriving {M : ℕ} (hM : 0 < M) {mref : ℝ}
    {σ : ℝ → ℝ} {u_bdry h : ℕ → ℝ} (hmin : 0 < minKineticDriving M hM mref σ u_bdry h) :
    0 < maxKineticDriving M hM mref σ u_bdry h :=
  hmin.trans_le (minKineticDriving_le_maxKineticDriving hM mref σ u_bdry h)

/-- Under `0 < Δτ` and `0 < A₀`, the upper time-step bound
`√Δτ ≤ n / (√2 * A₀ * maxKineticDriving)` automatically forces `0 < maxKineticDriving`. -/
theorem pos_maxKineticDriving_of_step_bound {M n : ℕ} (hM : 0 < M)
    {Δτ A₀ mref : ℝ} {σ : ℝ → ℝ} {u_bdry h : ℕ → ℝ}
    (hΔτ : 0 < Δτ) (hA₀ : 0 < A₀)
    (hstep :
      Real.sqrt Δτ ≤ (n : ℝ) / (Real.sqrt 2 * A₀ * maxKineticDriving M hM mref σ u_bdry h)) :
    0 < maxKineticDriving M hM mref σ u_bdry h := by
  by_contra hle
  have hle' : maxKineticDriving M hM mref σ u_bdry h ≤ 0 := not_lt.mp hle
  have hsqrt_pos : 0 < Real.sqrt Δτ := Real.sqrt_pos.mpr hΔτ
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hdenom_nonpos : Real.sqrt 2 * A₀ * maxKineticDriving M hM mref σ u_bdry h ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hle'
  have hdiv_nonpos :
      (n : ℝ) / (Real.sqrt 2 * A₀ * maxKineticDriving M hM mref σ u_bdry h) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos hn_nonneg hdenom_nonpos
  linarith

/-- Unconditional upper-bound and sub-cell step theorem: if `0 < M`, `0 < Δτ`,
`Δz = √(2 * Δτ)`, `0 < A₀`, `0 < n`, and `√Δτ ≤ n / (√2 * A₀ * maxKineticDriving)`, then across
all `j < M` the reaction probability is bounded above by `1` and both the worst-case and per-step
single-walker boundary increments are at most `Δz / 2` and strictly less than `Δz`. -/
theorem reactionProb_le_one_and_increment_lt_of_step_bound {M n : ℕ} (hM : 0 < M)
    {Δτ Δz A₀ mref : ℝ} {σ : ℝ → ℝ} {u_bdry h : ℕ → ℝ}
    (hΔτ : 0 < Δτ) (hΔz : Δz = Real.sqrt (2 * Δτ)) (hA₀ : 0 < A₀) (hn : 0 < n)
    (hstep :
      Real.sqrt Δτ ≤ (n : ℝ) / (Real.sqrt 2 * A₀ * maxKineticDriving M hM mref σ u_bdry h)) :
    (∀ j < M, reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) ≤ 1) ∧
      ((Δτ * A₀ / (n : ℝ)) * maxKineticDriving M hM mref σ u_bdry h ≤ Δz / 2 ∧
        (Δτ * A₀ / (n : ℝ)) * maxKineticDriving M hM mref σ u_bdry h < Δz) ∧
      (∀ j < M,
        walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) ≤ Δz / 2 ∧
          walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) < Δz) := by
  have hmax : 0 < maxKineticDriving M hM mref σ u_bdry h :=
    pos_maxKineticDriving_of_step_bound hM hΔτ hA₀ hstep
  set K := maxKineticDriving M hM mref σ u_bdry h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2Δτ : 0 < 2 * Δτ := by linarith
  have hΔz_pos : 0 < Δz := by
    rw [hΔz]
    exact Real.sqrt_pos.mpr h2Δτ
  have hdenom_pos : 0 < Real.sqrt 2 * A₀ * K := by positivity
  have hmul_le_n : Real.sqrt (2 * Δτ) * A₀ * K ≤ (n : ℝ) := by
    have h1 : Real.sqrt Δτ * (Real.sqrt 2 * A₀ * K) ≤ (n : ℝ) :=
      (le_div_iff₀ hdenom_pos).mp hstep
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Δτ]
    linarith
  have hmax_prob_le_one : (Real.sqrt (2 * Δτ) * A₀ / (n : ℝ)) * K ≤ 1 := by
    have hdiv : (Real.sqrt (2 * Δτ) * A₀ * K) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr hmul_le_n
    linarith [show (Real.sqrt (2 * Δτ) * A₀ / (n : ℝ)) * K =
      (Real.sqrt (2 * Δτ) * A₀ * K) / (n : ℝ) by ring]
  have hprob_le : ∀ j < M, reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) ≤ 1 := by
    intro j hj
    rw [reactionProb_def]
    have hcoeff_nonneg : 0 ≤ Real.sqrt (2 * Δτ) * A₀ / (n : ℝ) := by positivity
    have hj_le : u_bdry j - σ (h j) / mref ≤ K :=
      le_maxKineticDriving_of_lt hM hj mref σ u_bdry h
    exact (mul_le_mul_of_nonneg_left hj_le hcoeff_nonneg).trans hmax_prob_le_one
  have hmax_inc_eq :
      (Δτ * A₀ / (n : ℝ)) * K = (Δz / 2) * ((Real.sqrt (2 * Δτ) * A₀ / (n : ℝ)) * K) := by
    rw [hΔz]
    have hsq : Real.sqrt (2 * Δτ) * Real.sqrt (2 * Δτ) = 2 * Δτ :=
      Real.mul_self_sqrt h2Δτ.le
    calc
      (Δτ * A₀ / (n : ℝ)) * K = ((2 * Δτ) / 2) * (A₀ / (n : ℝ)) * K := by ring
      _ = ((Real.sqrt (2 * Δτ) * Real.sqrt (2 * Δτ)) / 2) * (A₀ / (n : ℝ)) * K := by rw [hsq]
      _ = (Real.sqrt (2 * Δτ) / 2) * ((Real.sqrt (2 * Δτ) * A₀ / (n : ℝ)) * K) := by ring
  have hmax_inc_half : (Δτ * A₀ / (n : ℝ)) * K ≤ Δz / 2 := by
    rw [hmax_inc_eq]
    nlinarith
  refine ⟨hprob_le, ⟨hmax_inc_half, by linarith⟩, ?_⟩
  intro j hj
  rw [walkerBoundaryIncrement_eq_half_mul_reactionProb hΔτ hΔz]
  have hpj := hprob_le j hj
  exact ⟨by nlinarith, by nlinarith⟩

/-- Under the upper time-step condition `√Δτ ≤ n / (√2 * A₀ * maxKineticDriving)`, a single
adsorbing walker at step `j < M` advances `h j` by less than `Δz`, so the updated floor index
`boundaryIndex Δz (h j + δh)` increases by at most `1` (`≤ boundaryIndex Δz (h j) + 1`). -/
theorem boundaryIndex_add_walkerBoundaryIncrement_le_succ {M n : ℕ} (hM : 0 < M)
    {Δτ Δz A₀ mref : ℝ} {σ : ℝ → ℝ} {u_bdry h : ℕ → ℝ}
    (hΔτ : 0 < Δτ) (hΔz : Δz = Real.sqrt (2 * Δτ)) (hA₀ : 0 < A₀) (hn : 0 < n)
    (hstep :
      Real.sqrt Δτ ≤ (n : ℝ) / (Real.sqrt 2 * A₀ * maxKineticDriving M hM mref σ u_bdry h))
    {j : ℕ} (hj : j < M) (hdrive : σ (h j) / mref ≤ u_bdry j) :
    boundaryIndex Δz (h j + walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j)) ≤
      boundaryIndex Δz (h j) + 1 := by
  have hΔz_pos : 0 < Δz := by
    rw [hΔz]
    exact Real.sqrt_pos.mpr (by linarith)
  have hinc_lt :
      walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) < Δz :=
    ((reactionProb_le_one_and_increment_lt_of_step_bound hM hΔτ hΔz hA₀ hn hstep).2.2 j hj).2
  have hinc_nonneg :
      0 ≤ walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) := by
    rw [walkerBoundaryIncrement_def]
    have hsub : 0 ≤ u_bdry j - σ (h j) / mref := sub_nonneg.mpr hdrive
    positivity
  have hhj_lt : h j < spaceNode Δz (boundaryIndex Δz (h j) + 1) :=
    lt_spaceNode_boundaryIndex_succ hΔz_pos (h j)
  have hsum_lt :
      h j + walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) <
        ((boundaryIndex Δz (h j) + 2 : ℤ) : ℝ) * Δz := by
    have hsucc :
        spaceNode Δz (boundaryIndex Δz (h j) + 1) + Δz =
          ((boundaryIndex Δz (h j) + 2 : ℤ) : ℝ) * Δz := by
      rw [spaceNode_def]
      push_cast
      ring
    linarith [hinc_nonneg]
  have hfloor_lt :
      boundaryIndex Δz (h j + walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j)) <
        boundaryIndex Δz (h j) + 2 := by
    rw [boundaryIndex_def, Int.floor_lt, div_lt_iff₀ hΔz_pos]
    exact hsum_lt
  omega

/-- Conversely, if a single-walker boundary increment `δh` is at least `m * Δz` (`m : ℕ`), then
the moving-boundary floor index advances by at least `m` lattice steps. -/
theorem boundaryIndex_add_ge_of_mul_le {Δz hj δh : ℝ} {m : ℕ} (hΔz : 0 < Δz)
    (hm : (m : ℝ) * Δz ≤ δh) :
    boundaryIndex Δz hj + (m : ℤ) ≤ boundaryIndex Δz (hj + δh) := by
  rw [← spaceNode_le_iff_le_boundaryIndex hΔz, spaceNode_add, spaceNode_def Δz (m : ℤ),
    Int.cast_natCast]
  linarith [spaceNode_boundaryIndex_le hΔz hj]

/-- Sharp repaired stability and front-monotonicity theorem: if `0 < M`, `Δτ ∈ (0, 1)`,
`Δz = √(2 * Δτ)`, `0 < A₀`, `0 < n`, `0 < minKineticDriving`, and
`√Δτ ≤ n / (√2 * A₀ * maxKineticDriving)`, then for every step `j < M`:
1. `0 < reactionProb ... ≤ 1`;
2. `0 < walkerBoundaryIncrement ... ≤ Δz / 2 < Δz`;
3. `h j ≤ eulerBoundaryStep (h j) Nj ...` for every adsorbed count `Nj : ℕ`, with strict growth if
   and only if `0 < Nj`;
4. the conditionally expected front position advances strictly whenever the boundary walker count
   satisfies `0 < U_kj`. -/
theorem reactionProb_pos_le_one_and_front_monotone_of_step_bound {M n : ℕ} (hM : 0 < M)
    {Δτ Δz A₀ mref : ℝ} {σ : ℝ → ℝ} {u_bdry h : ℕ → ℝ}
    (hΔτ : Δτ ∈ Set.Ioo (0 : ℝ) 1) (hΔz : Δz = Real.sqrt (2 * Δτ))
    (hA₀ : 0 < A₀) (hn : 0 < n)
    (hmin : 0 < minKineticDriving M hM mref σ u_bdry h)
    (hstep :
      Real.sqrt Δτ ≤ (n : ℝ) / (Real.sqrt 2 * A₀ * maxKineticDriving M hM mref σ u_bdry h)) :
    ∀ j < M,
      (0 < reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) ∧
        reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) ≤ 1) ∧
      (0 < walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) ∧
        walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) ≤ Δz / 2 ∧
        walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) < Δz) ∧
      (∀ Nj : ℕ,
        h j ≤ eulerBoundaryStep (h j) Nj Δτ A₀ mref σ n (u_bdry j) ∧
          (h j < eulerBoundaryStep (h j) Nj Δτ A₀ mref σ n (u_bdry j) ↔ 0 < Nj)) ∧
      (∀ U_kj : ℕ, 0 < U_kj →
        h j < h j + (U_kj : ℝ) *
          (reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) / 2) *
          walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j)) := by
  obtain ⟨hprob_le, _, hinc_le⟩ :=
    reactionProb_le_one_and_increment_lt_of_step_bound hM hΔτ.1 hΔz hA₀ hn hstep
  intro j hj
  have hdrive_pos : σ (h j) / mref < u_bdry j := by
    linarith [minKineticDriving_le_of_lt hM hj mref σ u_bdry h]
  have hprob_pos : 0 < reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) :=
    (reactionProb_pos_iff hΔτ.1 hA₀ hn).mpr hdrive_pos
  have hinc_pos : 0 < walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) :=
    walkerBoundaryIncrement_pos hΔτ.1 hA₀ hn hdrive_pos
  refine ⟨⟨hprob_pos, hprob_le j hj⟩,
    ⟨hinc_pos, (hinc_le j hj).1, (hinc_le j hj).2⟩, ?_, ?_⟩
  · intro Nj
    rw [eulerBoundaryStep_def, totalBoundaryIncrement_def]
    have hNj_nonneg : (0 : ℝ) ≤ (Nj : ℝ) := Nat.cast_nonneg Nj
    have hprod_nonneg :
        0 ≤ (Nj : ℝ) * walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) :=
      mul_nonneg hNj_nonneg hinc_pos.le
    refine ⟨by linarith, ?_⟩
    rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_right hinc_pos, Nat.cast_pos]
  · intro U_kj hU
    have hU_pos : (0 : ℝ) < (U_kj : ℝ) := Nat.cast_pos.mpr hU
    have hexp_pos :
        0 < (U_kj : ℝ) * (reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) / 2) *
          walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) := by positivity
    linarith

end StepBoundAndStability

/-! ### Statement-Discrepancy Characterizations and Concrete Witnesses -/

section DiscrepancyWitnesses

/-- On positive physical parameters (`0 < n`, `0 < Δz`, `0 < Bi`, `0 ≤ H`, `0 < mref`, `0 < m₀`,
`0 < b_val`), replacing `mref` by `m₀` in `unroundedRobinWalkers` preserves the unrounded left
boundary walker count if and only if `m₀ = mref`. -/
theorem unroundedRobinWalkers_eq_iff_mref_eq {n : ℕ} {Δz Bi H mref m₀ b_val : ℝ}
    (hn : 0 < n) (hΔz : 0 < Δz) (hBi : 0 < Bi) (hH : 0 ≤ H)
    (hmref : 0 < mref) (hm₀ : 0 < m₀) (hb : 0 < b_val) (U₁ : ℝ) :
    unroundedRobinWalkers n Δz Bi H m₀ b_val U₁ =
        unroundedRobinWalkers n Δz Bi H mref b_val U₁ ↔
      m₀ = mref := by
  rw [unroundedRobinWalkers_def, unroundedRobinWalkers_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdenom_ne : 1 + Δz * Bi * H ≠ 0 := (robinDenominator_pos hΔz.le hBi.le hH).ne'
  have hC_ne : (n : ℝ) * Δz * Bi * b_val ≠ 0 := (by positivity : 0 < (n : ℝ) * Δz * Bi * b_val).ne'
  have hm₀_ne : m₀ ≠ 0 := hm₀.ne'
  have hmref_ne : mref ≠ 0 := hmref.ne'
  rw [div_left_inj₀ hdenom_ne, add_left_inj]
  constructor
  · intro h
    have hdiv : ((n : ℝ) * Δz * Bi * b_val) / m₀ = ((n : ℝ) * Δz * Bi * b_val) / mref := by
      calc
        ((n : ℝ) * Δz * Bi * b_val) / m₀ = (n : ℝ) * Δz * Bi * (b_val / m₀) := by ring
        _ = (n : ℝ) * Δz * Bi * (b_val / mref) := h
        _ = ((n : ℝ) * Δz * Bi * b_val) / mref := by ring
    field_simp [hm₀_ne, hmref_ne, hC_ne] at hdiv
    exact hdiv.symm
  · rintro rfl
    rfl

/-- Concrete witness on positive inflow Robin simulation parameters (`n = 1000`, `Δz = 1 / 1000`,
`Bi = 5000`, `H = 5 / 2`, `mref = 1 / 2`, `m₀ = 1`, `b_val = 10`, `U₁ = 1000`): substituting
`m₀ = 1` in place of `mref = 1 / 2` changes the rounded walker count `robinBoundaryWalkers` (`3778`
vs `7481`) and causes `unroundedRobinWalkers` at `m₀ = 1` to violate the forward-difference
dimensionless Robin equation with `mref = 1 / 2`. -/
theorem robinBoundaryWalkers_m0_ne_mref_witness :
    robinBoundaryWalkers 1000 (1 / 1000) 5000 (5 / 2) 1 10 1000 ≠
        robinBoundaryWalkers 1000 (1 / 1000) 5000 (5 / 2) (1 / 2) 10 1000 ∧
      ((unroundedRobinWalkers 1000 (1 / 1000) 5000 (5 / 2) 1 10 1000 / (1000 : ℝ)) -
          (1000 / (1000 : ℝ))) / (1 / 1000) ≠
        5000 * (10 / (1 / 2) - (5 / 2) *
          (unroundedRobinWalkers 1000 (1 / 1000) 5000 (5 / 2) 1 10 1000 / (1000 : ℝ))) := by
  constructor
  · have h₁ : robinBoundaryWalkers 1000 (1 / 1000) 5000 (5 / 2) 1 10 1000 = 3778 := by
      rw [robinBoundaryWalkers_def, round_eq, unroundedRobinWalkers_def, Int.floor_eq_iff]
      norm_num
    have h₂ : robinBoundaryWalkers 1000 (1 / 1000) 5000 (5 / 2) (1 / 2) 10 1000 = 7481 := by
      rw [robinBoundaryWalkers_def, round_eq, unroundedRobinWalkers_def, Int.floor_eq_iff]
      norm_num
    rw [h₁, h₂]
    decide
  · intro hfd
    have heq :
        unroundedRobinWalkers 1000 (1 / 1000) 5000 (5 / 2) 1 10 1000 =
          unroundedRobinWalkers 1000 (1 / 1000) 5000 (5 / 2) (1 / 2) 10 1000 :=
      (robinForwardDiff_iff_eq_unroundedRobinWalkers (by decide : 0 < 1000)
        (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num)).mp hfd
    have hm : (1 : ℝ) = 1 / 2 :=
      (unroundedRobinWalkers_eq_iff_mref_eq (by decide : 0 < 1000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1000).mp heq
    norm_num at hm

private lemma benchmark_step_bound :
    Real.sqrt (5 / 10 ^ 8 : ℝ) ≤
      (1000 : ℝ) / (Real.sqrt 2 * 2500 * (9999 / 10000)) := by
  have hdenom : 0 < Real.sqrt 2 * 2500 * (9999 / 10000 : ℝ) := by positivity
  rw [le_div_iff₀ hdenom]
  have hprod :
      Real.sqrt (5 / 10 ^ 8 : ℝ) * (Real.sqrt 2 * 2500 * (9999 / 10000)) =
        Real.sqrt (2 * (5 / 10 ^ 8 : ℝ)) * (2500 * (9999 / 10000)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hprod]
  have hsqrt : Real.sqrt (2 * (5 / 10 ^ 8 : ℝ)) ≤ 1 / 1000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  nlinarith

/-- Concrete two-step (`M = 2`) counterexample on positive simulation parameters (`Δτ = 5 / 10 ^ 8`,
`Δz = √(2 * Δτ)`, `A₀ = 2500`, `mref = 1 / 2`, `σ x = x / 20`, `n = 1000`, `h 0 = 1 / 1000`,
`h 1 = eulerBoundaryStep (h 0) 800 Δτ A₀ mref σ n (u_bdry 0) = 109999 / 100000000`,
`u_bdry 0 = 1`, `u_bdry 1 = 0`): the coupled Euler boundary update, diffusive scaling, positive
maximum kinetic driving, and upper step-size condition all hold, yet at `j = 1` the reaction
probability satisfies `reactionProb < 0` because `minKineticDriving` is negative. -/
theorem claim_positivity_counterexample_without_minDriving :
    let Δτ : ℝ := 5 / 10 ^ 8
    let Δz : ℝ := Real.sqrt (2 * Δτ)
    let A₀ : ℝ := 2500
    let mref : ℝ := 1 / 2
    let σ : ℝ → ℝ := fun x ↦ x / 20
    let n : ℕ := 1000
    let u_bdry : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
    let h : ℕ → ℝ := fun j ↦
      if j = 0 then 1 / 1000 else eulerBoundaryStep (1 / 1000) 800 Δτ A₀ mref σ n (u_bdry 0)
    Δτ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Δz = Real.sqrt (2 * Δτ) ∧
      h 1 = eulerBoundaryStep (h 0) 800 Δτ A₀ mref σ n (u_bdry 0) ∧
      (0 < h 0 ∧ h 0 < h 1 ∧ h 1 < 1) ∧
      0 < maxKineticDriving 2 (by decide) mref σ u_bdry h ∧
      Real.sqrt Δτ ≤
        (n : ℝ) / (Real.sqrt 2 * A₀ * maxKineticDriving 2 (by decide) mref σ u_bdry h) ∧
      reactionProb Δτ A₀ mref σ n (u_bdry 1) (h 1) < 0 ∧
      ¬ (0 < reactionProb Δτ A₀ mref σ n (u_bdry 1) (h 1)) := by
  dsimp only
  have hh1_val :
      eulerBoundaryStep (1 / 1000 : ℝ) 800 (5 / 10 ^ 8) 2500 (1 / 2)
        (fun x ↦ x / 20) 1000 1 = 109999 / 100000000 := by
    rw [eulerBoundaryStep_def, totalBoundaryIncrement_def, walkerBoundaryIncrement_def]
    norm_num
  have hmax_eq :
      maxKineticDriving 2 (by decide) (1 / 2) (fun x ↦ x / 20)
        (fun j ↦ if j = 0 then 1 else 0)
        (fun j ↦
          if j = 0 then 1 / 1000
          else
            eulerBoundaryStep (1 / 1000) 800 (5 / 10 ^ 8) 2500 (1 / 2)
              (fun x ↦ x / 20) 1000 ((fun j : ℕ ↦ if j = 0 then (1 : ℝ) else 0) 0)) =
        9999 / 10000 := by
    rw [maxKineticDriving_def]
    have hr2 : Finset.range 2 = {0, 1} := by decide
    simp only [hr2, Finset.sup'_insert, Finset.singleton_nonempty, Finset.sup'_singleton,
      ↓reduceIte, one_ne_zero]
    rw [hh1_val]
    norm_num
  have hneg :
      reactionProb (5 / 10 ^ 8) 2500 (1 / 2) (fun x ↦ x / 20) 1000
        ((fun j : ℕ ↦ if j = 0 then (1 : ℝ) else 0) 1)
        ((fun j : ℕ ↦
            if j = 0 then (1 / 1000 : ℝ)
            else
              eulerBoundaryStep (1 / 1000) 800 (5 / 10 ^ 8) 2500 (1 / 2)
                (fun x ↦ x / 20) 1000 ((fun j : ℕ ↦ if j = 0 then (1 : ℝ) else 0) 0)) 1) <
        0 := by
    simp only [one_ne_zero, ↓reduceIte]
    rw [hh1_val, reactionProb_neg_iff (by norm_num) (by norm_num) (by decide)]
    norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, rfl, rfl, ?_, ?_, ?_, hneg, not_lt_of_gt hneg⟩
  · simp only [↓reduceIte, one_ne_zero]
    rw [hh1_val]
    norm_num
  · rw [hmax_eq]
    norm_num
  · rw [hmax_eq]
    exact benchmark_step_bound

/-- Concrete single-step (`M = 1`) witness on positive simulation parameters (`Δτ = 5 / 10 ^ 8`,
`Δz = √(2 * Δτ)`, `A₀ = 2500`, `mref = 1 / 2`, `σ x = x / 20`, `n = 1000`, `h _ = 1 / 1000`,
`u_bdry _ = 1`): even when `0 < minKineticDriving` and the upper time-step bound hold so that
`0 < Pb < 1`, the `1000`-walker zero-adsorption event has strictly positive probability
`boundaryWalkerProb Pb hPb₀ hPb₁ (-1, false) ^ 1000 > 0` and produces zero front displacement
`eulerBoundaryStep (h 0) 0 ... = h 0`. -/
theorem claim_strict_front_growth_counterexample_zero_adsorbed :
    let Δτ : ℝ := 5 / 10 ^ 8
    let Δz : ℝ := Real.sqrt (2 * Δτ)
    let A₀ : ℝ := 2500
    let mref : ℝ := 1 / 2
    let σ : ℝ → ℝ := fun x ↦ x / 20
    let n : ℕ := 1000
    let h : ℕ → ℝ := fun _ ↦ 1 / 1000
    let u_bdry : ℕ → ℝ := fun _ ↦ 1
    let Pb : ℝ := reactionProb Δτ A₀ mref σ n (u_bdry 0) (h 0)
    Δτ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Δz = Real.sqrt (2 * Δτ) ∧
      0 < minKineticDriving 1 (by decide) mref σ u_bdry h ∧
      Real.sqrt Δτ ≤
        (n : ℝ) / (Real.sqrt 2 * A₀ * maxKineticDriving 1 (by decide) mref σ u_bdry h) ∧
      (∃ (hPb₀ : 0 ≤ Pb) (hPb₁ : Pb ≤ 1),
        0 < Pb ∧ Pb < 1 ∧ 0 < boundaryWalkerProb Pb hPb₀ hPb₁ (-1, false) ^ 1000) ∧
      eulerBoundaryStep (h 0) 0 Δτ A₀ mref σ n (u_bdry 0) = h 0 ∧
      ¬ (h 0 < eulerBoundaryStep (h 0) 0 Δτ A₀ mref σ n (u_bdry 0)) := by
  dsimp only
  have hmin_eq :
      minKineticDriving 1 (by decide) (1 / 2) (fun x ↦ x / 20)
        (fun _ ↦ 1) (fun _ ↦ 1 / 1000) = 9999 / 10000 := by
    rw [minKineticDriving_def]
    have hr1 : Finset.range 1 = {0} := by decide
    simp only [hr1, Finset.inf'_singleton]
    norm_num
  have hmax_eq :
      maxKineticDriving 1 (by decide) (1 / 2) (fun x ↦ x / 20)
        (fun _ ↦ 1) (fun _ ↦ 1 / 1000) = 9999 / 10000 := by
    rw [maxKineticDriving_def]
    have hr1 : Finset.range 1 = {0} := by decide
    simp only [hr1, Finset.sup'_singleton]
    norm_num
  have hPb_pos :
      0 < reactionProb (5 / 10 ^ 8) 2500 (1 / 2) (fun x ↦ x / 20) 1000 1 (1 / 1000) := by
    rw [reactionProb_pos_iff (by norm_num) (by norm_num) (by decide)]
    norm_num
  have hPb_lt_one :
      reactionProb (5 / 10 ^ 8) 2500 (1 / 2) (fun x ↦ x / 20) 1000 1 (1 / 1000) < 1 := by
    rw [reactionProb_def]
    have hsqrt : Real.sqrt (2 * (5 / 10 ^ 8 : ℝ)) < 1 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    nlinarith
  refine ⟨⟨by norm_num, by norm_num⟩, rfl, ?_, ?_, ?_,
    eulerBoundaryStep_zero _ _ _ _ _ _ _, by simp [eulerBoundaryStep_zero]⟩
  · rw [hmin_eq]
    norm_num
  · rw [hmax_eq]
    exact benchmark_step_bound
  · refine ⟨hPb_pos.le, hPb_lt_one.le, hPb_pos, hPb_lt_one,
      pow_pos (boundaryWalkerProb_reflectLeft_pos _ hPb_pos.le hPb_lt_one.le) 1000⟩

end DiscrepancyWitnesses

end Papers.arxiv_2305_08520
