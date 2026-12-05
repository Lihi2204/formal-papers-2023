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

public import Papers.arxiv_2305_08520.LandauAndMass
public import Papers.arxiv_2305_08520.MovingBoundaryReaction

import Mathlib.Tactic.Positivity

/-!
# Decoupled Euler–Random-Walk Algorithm, Mass Quadrature, and Simulation Benchmarks

This module formalizes Algorithm 1 and the Section 4 simulation benchmarks of Surendra Nepal,
Magnus Ögren, Yosief Wondmagegne, and Adrian Muntean, *Random walks and moving boundaries:
Estimating the penetration of diffusants into dense rubbers* (`arXiv:2305.08520v1`), connecting
`ContinuumModel`, `LandauAndMass`, `Discretization`, and `MovingBoundaryReaction`:

1. **Active-grid guard, initial sampling, and left-boundary injection**: `algorithmActive` (implying
   `hj < L - Δz < L`), `initWalkerProfile` (`1 / (2 * n)` error and exact integer initialization
   via Mathlib's `round`), and `robinLeftBoundaryUpdate`.
2. **Algorithm 1 transition, post-crossing interiorization, and dimensional transfer**:
   `algorithmWalkerStep` on `(hj, U_next)`, branch evaluations (matching `eulerBoundaryStep hj 1` on
   adsorption), post-crossing interiorization `algorithmWalkerStep_after_crossing`, interior and
   boundary-adjacent arrival bridges (`walkerBalanceStep (1 / 2)`,
   `algorithmWalkerStep_expected_arrivals_at_pred_boundary`,
   `algorithmWalkerStep_expected_arrivals_at_boundary`), product-measure
   (`symmetricStepPMF × volume`) consistency at `z_{k_j}` with `boundaryWalkerProb`, and
   `recoverConc` / `recoverBoundary` grid identities.
3. **Discrete total mass quadrature**: `discreteTotalMass`, `piecewiseWalkerConc`, exact identity
   with continuum `totalMass` at `z_k`, sub-cell decomposition at `hj ≥ 0`, and `O(Δz)` error bound.
4. **Section 4 simulation benchmarks**: `dirichletSimulation_benchmark_valid` (Section 4.1),
   `robinSimulation_benchmark_valid` (Section 4.2), `epdmLaboratory_benchmark_valid` (Section 4.3
   Table 2), and `isDimensionalStefanSolution_epdmParams_zeroStress_witness`.

## Main declarations

* `Papers.arxiv_2305_08520.algorithmActive`,
  `Papers.arxiv_2305_08520.algorithmActive_of_lt_sub`,
  `Papers.arxiv_2305_08520.lt_sub_and_lt_L_of_algorithmActive`: Algorithm 1 loop guard and
  continuum domain-containment bound `hj < L - Δz < L`.
* `Papers.arxiv_2305_08520.initWalkerProfile`,
  `Papers.arxiv_2305_08520.abs_recoverFromWalkers_initWalkerProfile_sub_le`,
  `Papers.arxiv_2305_08520.initWalkerProfile_intCast_const`: initial `n`-scaled walker profile via
  `round` and bounds.
* `Papers.arxiv_2305_08520.robinLeftBoundaryUpdate`,
  `Papers.arxiv_2305_08520.abs_recoverFromWalkers_robinLeftBoundaryUpdate_zero_sub_le`: lattice
  inflow Robin left-boundary update.
* `Papers.arxiv_2305_08520.algorithmWalkerStep`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_adsorb_fst_eq_eulerBoundaryStep`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_after_crossing`,
  `Papers.arxiv_2305_08520.interior_branch_expected_arrivals_eq_walkerBalanceStep`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_expected_arrivals_eq_walkerBalanceStep`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_expected_arrivals_at_pred_boundary`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_expected_arrivals_at_boundary`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_adsorb_prob_eq`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_reflectLeft_prob_eq`: Algorithm 1 transition
  operator, post-crossing interiorization, interior and boundary-adjacent mean arrival bridges, and
  boundary product-measure consistency.
* `Papers.arxiv_2305_08520.recoverConc_at_gridNode`,
  `Papers.arxiv_2305_08520.recoverBoundary_at_timeNode`: dimensional transfer on lattice nodes.
* `Papers.arxiv_2305_08520.discreteTotalMass`, `Papers.arxiv_2305_08520.piecewiseWalkerConc`,
  `Papers.arxiv_2305_08520.totalMass_piecewiseWalkerConc_spaceNode`,
  `Papers.arxiv_2305_08520.totalMass_piecewiseWalkerConc_eq_add_subcell`,
  `Papers.arxiv_2305_08520.abs_totalMass_piecewiseWalkerConc_sub_discreteTotalMass_le`: discrete
  mass quadrature and continuum `totalMass` bridges.
* `Papers.arxiv_2305_08520.dirichletSimulation_benchmark_valid`,
  `Papers.arxiv_2305_08520.robinSimulation_benchmark_valid`,
  `Papers.arxiv_2305_08520.epdmLaboratory_benchmark_valid`,
  `Papers.arxiv_2305_08520.isDimensionalStefanSolution_epdmParams_zeroStress_witness`: Section
  4.1–4.3 benchmark theorems and zero-stress traveling-front witness.

## Source correspondence

`Random_walk_method.tex` (`arXiv:2305.08520v1`):
* Section 3.1 (`\label{ic}`, lines 180–183) and Algorithm 1 (`\label{alg:cap}`, lines 390–397):
  `Papers.arxiv_2305_08520.algorithmActive`,
  `Papers.arxiv_2305_08520.algorithmActive_of_lt_sub`,
  `Papers.arxiv_2305_08520.lt_sub_and_lt_L_of_algorithmActive`,
  `Papers.arxiv_2305_08520.initWalkerProfile`,
  `Papers.arxiv_2305_08520.abs_recoverFromWalkers_initWalkerProfile_sub_le`,
  `Papers.arxiv_2305_08520.initWalkerProfile_intCast_const`,
  `Papers.arxiv_2305_08520.robinLeftBoundaryUpdate`,
  `Papers.arxiv_2305_08520.abs_recoverFromWalkers_robinLeftBoundaryUpdate_zero_sub_le`.
* Section 3.4 Step 2 (`\label{interface_discrete}`, line 237) and Algorithm 1 (`\label{alg:cap}`,
  lines 398–420): `Papers.arxiv_2305_08520.algorithmWalkerStep`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_of_interior`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_absorb_one_neg_one`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_absorb_zero_neg_one`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_adsorb`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_adsorb_fst_eq_eulerBoundaryStep`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_reflect_right`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_boundary_left_of_two_le`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_boundary_left_of_eq_one`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_after_crossing`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_after_crossing_of_pos`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_after_crossing_eq_one_neg_one`,
  `Papers.arxiv_2305_08520.interior_branch_expected_arrivals_eq_walkerBalanceStep`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_expected_arrivals_eq_walkerBalanceStep`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_expected_arrivals_at_pred_boundary`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_expected_arrivals_at_boundary`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_adsorb_prob_eq`,
  `Papers.arxiv_2305_08520.algorithmWalkerStep_reflectLeft_prob_eq`,
  `Papers.arxiv_2305_08520.recoverConc_at_gridNode`,
  `Papers.arxiv_2305_08520.recoverBoundary_at_timeNode`.
* Section 4.1 (`\label{nonhomdirichlet}`, line 456): `Papers.arxiv_2305_08520.discreteTotalMass`,
  `Papers.arxiv_2305_08520.piecewiseWalkerConc`,
  `Papers.arxiv_2305_08520.totalMass_piecewiseWalkerConc_spaceNode`,
  `Papers.arxiv_2305_08520.totalMass_piecewiseWalkerConc_eq_add_subcell`,
  `Papers.arxiv_2305_08520.abs_totalMass_piecewiseWalkerConc_sub_discreteTotalMass_le`.
* Sections 4.1–4.3 (`\label{simulation}`, lines 428–589) and Section 5 (line 598):
  `Papers.arxiv_2305_08520.dirichletSimulation_benchmark_valid`,
  `Papers.arxiv_2305_08520.robinSimulation_benchmark_valid`,
  `Papers.arxiv_2305_08520.epdmLaboratory_benchmark_valid`,
  `Papers.arxiv_2305_08520.isDimensionalStefanSolution_epdmParams_zeroStress_witness`.

## Formalization notes

* Beyond the three Section 3.2 and Section 3.4 statement discrepancies documented in
  `MovingBoundaryReaction`, note in Algorithm 1 line 394 that `u[0, 0] = u_0 n` abbreviates the full
  active-domain initialization `u(\tau_0, z_i) = n u_0(z_i)` on `0 ≤ i ≤ k_0` stated in Section 3.1
  (lines 182–183) and Sections 4.1–4.2 (lines 432 and 473), modeled by `initWalkerProfile` via
  Mathlib's `round`.
* **Section 4.3 prose order-of-magnitude swap (`Random_walk_method.tex:566`,
  `arXiv:2305.08520v1`)**:
  line 566 states that the dimensionless numbers `Bi` and `A_0` are of order `10^4` and `10^2`,
  respectively, swapping their orders of magnitude. From the Table 2 parameters (`D = 0.01`,
  `β = 0.564`, `a_0 = 50`, `x_{ref} = 10`, `m_{ref} = 0.5`), the Section 2 definitions yield
  `Bi = 564 ~ O(10^2)` (`10^2 ≤ biotNumber β xref D < 10^3`) and `A_0 = 25000 ~ O(10^4)`
  (`10^4 ≤ thieleModulus xref mref a₀ D < 10^5`), as verified in
  `epdmLaboratory_benchmark_valid`.
-/

public section

namespace Papers.arxiv_2305_08520

/-! ### Active-Grid Termination, Initial Walker Sampling, and Left-Boundary Injection -/

section InitializationAndLoopGuard

/-- Loop continuation predicate `j + 1 < M ∧ boundaryIndex Δz hj + 1 < (N : ℤ)` for the coupled
explicit Euler and random walk time-stepping loop. -/
@[expose] def algorithmActive (M N j : ℕ) (Δz hj : ℝ) : Prop :=
  j + 1 < M ∧ boundaryIndex Δz hj + 1 < (N : ℤ)

/-- Definitional expansion of `Papers.arxiv_2305_08520.algorithmActive`. -/
theorem algorithmActive_def (M N j : ℕ) (Δz hj : ℝ) :
    algorithmActive M N j Δz hj = (j + 1 < M ∧ boundaryIndex Δz hj + 1 < (N : ℤ)) := rfl

@[simp, grind =]
theorem algorithmActive_iff {M N j : ℕ} {Δz hj : ℝ} :
    algorithmActive M N j Δz hj ↔ j + 1 < M ∧ boundaryIndex Δz hj + 1 < (N : ℤ) := Iff.rfl

/-- Domain-containment guarantee of `algorithmActive`: when `0 < Δz` and `N * Δz = L`, the active
loop guard `boundaryIndex Δz hj + 1 < N` ensures `hj < L - Δz` and hence `hj < L`. -/
theorem lt_sub_and_lt_L_of_algorithmActive {M N j : ℕ} {Δz hj L : ℝ}
    (hΔz : 0 < Δz) (hL : (N : ℝ) * Δz = L) (hact : algorithmActive M N j Δz hj) :
    hj < L - Δz ∧ hj < L := by
  have hk : boundaryIndex Δz hj + 1 ≤ (N : ℤ) - 1 := by have := hact.2; omega
  have hlt_succ : hj < spaceNode Δz (boundaryIndex Δz hj + 1) :=
    lt_spaceNode_boundaryIndex_succ hΔz hj
  have hmono : spaceNode Δz (boundaryIndex Δz hj + 1) ≤ spaceNode Δz ((N : ℤ) - 1) :=
    spaceNode_mono hΔz.le hk
  have hpred : spaceNode Δz ((N : ℤ) - 1) = L - Δz := by
    rw [spaceNode_pred, spaceNode_natCast_eq_L hL]
  exact ⟨by linarith, by linarith⟩

/-- Sufficient domain condition for `algorithmActive`: when `j + 1 < M`, `0 < Δz`, `N * Δz = L`,
and `hj < L - Δz`, the active loop guard `algorithmActive M N j Δz hj` holds. -/
theorem algorithmActive_of_lt_sub {M N j : ℕ} {Δz hj L : ℝ}
    (hjM : j + 1 < M) (hΔz : 0 < Δz) (hL : (N : ℝ) * Δz = L) (hhj : hj < L - Δz) :
    algorithmActive M N j Δz hj := by
  refine ⟨hjM, ?_⟩
  by_contra hnot
  have h1 : spaceNode Δz ((N : ℤ) - 1) ≤ spaceNode Δz (boundaryIndex Δz hj) :=
    spaceNode_mono hΔz.le (by omega)
  have h2 : spaceNode Δz (boundaryIndex Δz hj) ≤ hj := spaceNode_boundaryIndex_le hΔz hj
  have h3 : spaceNode Δz ((N : ℤ) - 1) = L - Δz := by
    rw [spaceNode_pred, spaceNode_natCast_eq_L hL]
  linarith

/-- Initial lattice walker profile assigning `round (scaledWalkers n (u₀ (spaceNode Δz i)))` to
each active node `0 ≤ i ≤ boundaryIndex Δz h₀` and `0` outside `[0, boundaryIndex Δz h₀]`. -/
@[expose] noncomputable def initWalkerProfile (n : ℕ) (Δz h₀ : ℝ) (u₀ : ℝ → ℝ) (i : ℤ) : ℤ :=
  if 0 ≤ i ∧ i ≤ boundaryIndex Δz h₀ then round (scaledWalkers n (u₀ (spaceNode Δz i)))
  else 0

/-- Definitional expansion of `Papers.arxiv_2305_08520.initWalkerProfile`. -/
theorem initWalkerProfile_def (n : ℕ) (Δz h₀ : ℝ) (u₀ : ℝ → ℝ) (i : ℤ) :
    initWalkerProfile n Δz h₀ u₀ i =
      if 0 ≤ i ∧ i ≤ boundaryIndex Δz h₀ then round (scaledWalkers n (u₀ (spaceNode Δz i)))
      else 0 := rfl

/-- Evaluation of `initWalkerProfile` on active initial nodes `0 ≤ i ≤ boundaryIndex Δz h₀`. -/
theorem initWalkerProfile_of_mem {n : ℕ} {Δz h₀ : ℝ} {u₀ : ℝ → ℝ} {i : ℤ}
    (hi₀ : 0 ≤ i) (hi₁ : i ≤ boundaryIndex Δz h₀) :
    initWalkerProfile n Δz h₀ u₀ i = round (scaledWalkers n (u₀ (spaceNode Δz i))) := by
  simp [initWalkerProfile, hi₀, hi₁]

@[simp, grind =]
theorem initWalkerProfile_of_lt_zero {n : ℕ} {Δz h₀ : ℝ} {u₀ : ℝ → ℝ} {i : ℤ} (hi : i < 0) :
    initWalkerProfile n Δz h₀ u₀ i = 0 := by simp [initWalkerProfile, not_le.mpr hi]

@[simp, grind =]
theorem initWalkerProfile_of_gt {n : ℕ} {Δz h₀ : ℝ} {u₀ : ℝ → ℝ} {i : ℤ}
    (hi : boundaryIndex Δz h₀ < i) :
    initWalkerProfile n Δz h₀ u₀ i = 0 := by simp [initWalkerProfile, not_le.mpr hi]

/-- Non-negativity of `initWalkerProfile` when `u₀` is non-negative on active initial grid nodes. -/
theorem initWalkerProfile_nonneg {n : ℕ} {Δz h₀ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀ : ∀ i : ℤ, 0 ≤ i → i ≤ boundaryIndex Δz h₀ → 0 ≤ u₀ (spaceNode Δz i)) (i : ℤ) :
    0 ≤ initWalkerProfile n Δz h₀ u₀ i := by
  rw [initWalkerProfile_def]; split_ifs with h
  · have hval : 0 ≤ scaledWalkers n (u₀ (spaceNode Δz i)) := by
      rw [scaledWalkers_def]; exact mul_nonneg (Nat.cast_nonneg n) (hu₀ i h.1 h.2)
    exact round_nonneg_of_neg_half_le (by linarith)
  · exact le_rfl

/-- Recovering concentration from `initWalkerProfile` approximates `u₀ (spaceNode Δz i)` within
`1 / (2 * n)` at every active initial node `0 ≤ i ≤ boundaryIndex Δz h₀` for `0 < n`. -/
theorem abs_recoverFromWalkers_initWalkerProfile_sub_le {n : ℕ} (hn : 0 < n) {Δz h₀ : ℝ}
    (u₀ : ℝ → ℝ) {i : ℤ} (hi₀ : 0 ≤ i) (hi₁ : i ≤ boundaryIndex Δz h₀) :
    |recoverFromWalkers n (initWalkerProfile n Δz h₀ u₀ i : ℝ) - u₀ (spaceNode Δz i)| ≤
      1 / (2 * (n : ℝ)) := by
  rw [initWalkerProfile_of_mem hi₀ hi₁]
  exact abs_recoverFromWalkers_round_scaledWalkers_sub_le hn (u₀ (spaceNode Δz i))

/-- Constant integer initial concentration `u₀ ≡ k` initializes every active node
`0 ≤ i ≤ boundaryIndex Δz h₀` with exactly `n * k` walkers. -/
theorem initWalkerProfile_intCast_const (n : ℕ) (Δz h₀ : ℝ) (k : ℤ) {i : ℤ}
    (hi₀ : 0 ≤ i) (hi₁ : i ≤ boundaryIndex Δz h₀) :
    initWalkerProfile n Δz h₀ (fun _ ↦ (k : ℝ)) i = (n : ℤ) * k := by
  rw [initWalkerProfile_of_mem hi₀ hi₁, round_scaledWalkers_intCast]

/-- Left-boundary lattice profile update for the inflow Robin boundary condition: places
`robinBoundaryWalkers n Δz Bi H mref b_val (U 1 : ℝ)` walkers at `i = 0`, eliminates walkers at
`i < 0`, and preserves interior counts at `0 < i`. -/
@[expose] noncomputable def robinLeftBoundaryUpdate (n : ℕ) (Δz Bi H mref b_val : ℝ)
    (U : ℤ → ℤ) (i : ℤ) : ℤ :=
  if i = 0 then robinBoundaryWalkers n Δz Bi H mref b_val (U 1 : ℝ) else if i < 0 then 0 else U i

/-- Definitional expansion of `Papers.arxiv_2305_08520.robinLeftBoundaryUpdate`. -/
theorem robinLeftBoundaryUpdate_def (n : ℕ) (Δz Bi H mref b_val : ℝ) (U : ℤ → ℤ) (i : ℤ) :
    robinLeftBoundaryUpdate n Δz Bi H mref b_val U i =
      if i = 0 then robinBoundaryWalkers n Δz Bi H mref b_val (U 1 : ℝ)
      else if i < 0 then 0 else U i := rfl

@[simp, grind =]
theorem robinLeftBoundaryUpdate_zero (n : ℕ) (Δz Bi H mref b_val : ℝ) (U : ℤ → ℤ) :
    robinLeftBoundaryUpdate n Δz Bi H mref b_val U 0 =
      robinBoundaryWalkers n Δz Bi H mref b_val (U 1 : ℝ) := by simp [robinLeftBoundaryUpdate]

@[simp, grind =]
theorem robinLeftBoundaryUpdate_of_neg {n : ℕ} {Δz Bi H mref b_val : ℝ} {U : ℤ → ℤ} {i : ℤ}
    (hi : i < 0) : robinLeftBoundaryUpdate n Δz Bi H mref b_val U i = 0 := by
  simp [robinLeftBoundaryUpdate, hi.ne, hi]

@[simp, grind =]
theorem robinLeftBoundaryUpdate_of_pos {n : ℕ} {Δz Bi H mref b_val : ℝ} {U : ℤ → ℤ} {i : ℤ}
    (hi : 0 < i) : robinLeftBoundaryUpdate n Δz Bi H mref b_val U i = U i := by
  simp [robinLeftBoundaryUpdate, hi.ne', not_lt.mpr hi.le]

/-- Non-negativity preservation of `robinLeftBoundaryUpdate` on non-negative physical parameters and
walker profiles. -/
theorem robinLeftBoundaryUpdate_nonneg (n : ℕ) {Δz Bi H mref b_val : ℝ} {U : ℤ → ℤ}
    (hΔz : 0 ≤ Δz) (hBi : 0 ≤ Bi) (hH : 0 ≤ H) (hmref : 0 < mref) (hb : 0 ≤ b_val)
    (hU : ∀ k : ℤ, 0 ≤ U k) (i : ℤ) :
    0 ≤ robinLeftBoundaryUpdate n Δz Bi H mref b_val U i := by
  rw [robinLeftBoundaryUpdate_def]; split_ifs with h0 hneg
  · exact robinBoundaryWalkers_nonneg n hΔz hBi hH hmref hb (by exact_mod_cast hU 1)
  · exact le_rfl
  · exact hU i

/-- Rescaled concentration rounding error of `robinLeftBoundaryUpdate` at `i = 0` is at most
`1 / (2 * n)` for `0 < n`. -/
theorem abs_recoverFromWalkers_robinLeftBoundaryUpdate_zero_sub_le {n : ℕ} (hn : 0 < n)
    (Δz Bi H mref b_val : ℝ) (U : ℤ → ℤ) :
    |recoverFromWalkers n (robinLeftBoundaryUpdate n Δz Bi H mref b_val U 0 : ℝ) -
        unroundedRobinWalkers n Δz Bi H mref b_val (U 1 : ℝ) / (n : ℝ)| ≤
      1 / (2 * (n : ℝ)) := by
  rw [robinLeftBoundaryUpdate_zero]
  exact abs_recoverFromWalkers_robinBoundaryWalkers_sub_le hn Δz Bi H mref b_val (U 1 : ℝ)

end InitializationAndLoopGuard

/-! ### Single-Walker Transition, Mean-Field Balance, and Dimensional Recovery -/

section AlgorithmTransition

/-- Single-walker transition operator on `(hj, U_next) : ℝ × (ℤ → ℤ)` for a walker at node `i`
drawing step `p : ℤ` and uniform threshold `r : ℝ` at local boundary concentration `u_bdry`:
* interior landing (`0 < i + p ≤ boundaryIndex Δz hj` and `i ≤ N - 1`): increments `U_next (i + p)`;
* moving-boundary attempt (`i + p = boundaryIndex Δz hj + 1`): adsorbs at `boundaryIndex Δz hj` and
  advances `hj` by `walkerBoundaryIncrement` if `r < reactionProb`, or reflects to
  `boundaryIndex Δz hj - 1` otherwise;
* left-boundary or out-of-range landings leave `(hj, U_next)` unchanged. -/
@[expose] noncomputable def algorithmWalkerStep (N n : ℕ) (Δτ Δz A₀ mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry : ℝ) (i p : ℤ) (r : ℝ) (state : ℝ × (ℤ → ℤ)) : ℝ × (ℤ → ℤ) :=
  let hj := state.1; let U_next := state.2; let kj := boundaryIndex Δz hj
  if 0 < i + p ∧ i + p ≤ kj ∧ i ≤ (N : ℤ) - 1 then
    (hj, Function.update U_next (i + p) (U_next (i + p) + 1))
  else if i + p = kj + 1 then
    if r < reactionProb Δτ A₀ mref σ n u_bdry hj then
      (hj + walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj,
        Function.update U_next kj (U_next kj + 1))
    else (hj, Function.update U_next (kj - 1) (U_next (kj - 1) + 1))
  else (hj, U_next)

/-- Definitional expansion of `Papers.arxiv_2305_08520.algorithmWalkerStep`. -/
theorem algorithmWalkerStep_def (N n : ℕ) (Δτ Δz A₀ mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry : ℝ) (i p : ℤ) (r : ℝ) (state : ℝ × (ℤ → ℤ)) :
    algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p r state =
      let hj := state.1; let U_next := state.2; let kj := boundaryIndex Δz hj
      if 0 < i + p ∧ i + p ≤ kj ∧ i ≤ (N : ℤ) - 1 then
        (hj, Function.update U_next (i + p) (U_next (i + p) + 1))
      else if i + p = kj + 1 then
        if r < reactionProb Δτ A₀ mref σ n u_bdry hj then
          (hj + walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj,
            Function.update U_next kj (U_next kj + 1))
        else (hj, Function.update U_next (kj - 1) (U_next (kj - 1) + 1))
      else (hj, U_next) := rfl

/-- Interior branch evaluation of `algorithmWalkerStep` when `0 < i + p ≤ boundaryIndex Δz hj` and
`i ≤ N - 1`. -/
theorem algorithmWalkerStep_of_interior {N n : ℕ} {Δτ Δz A₀ mref : ℝ} {σ : ℝ → ℝ}
    {u_bdry : ℝ} {i p : ℤ} {r hj : ℝ} {U_next : ℤ → ℤ}
    (hpos : 0 < i + p) (hle : i + p ≤ boundaryIndex Δz hj) (hiN : i ≤ (N : ℤ) - 1) :
    algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p r (hj, U_next) =
      (hj, Function.update U_next (i + p) (U_next (i + p) + 1)) := by
  simp [algorithmWalkerStep, hpos, hle, hiN]

/-- Left-boundary absorption when a walker at `i = 1` steps left (`p = -1`) to `z_0` under
`0 ≤ boundaryIndex Δz hj`. -/
theorem algorithmWalkerStep_absorb_one_neg_one (N n : ℕ) (Δτ Δz A₀ mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry r : ℝ) {hj : ℝ} (U_next : ℤ → ℤ) (hk : 0 ≤ boundaryIndex Δz hj) :
    algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry 1 (-1) r (hj, U_next) = (hj, U_next) := by
  have hne : (0 : ℤ) ≠ boundaryIndex Δz hj + 1 := by omega
  simp [algorithmWalkerStep, hne]

/-- Left-boundary elimination when a walker at `i = 0` steps left (`p = -1`) outside the domain
under `0 ≤ boundaryIndex Δz hj`. -/
theorem algorithmWalkerStep_absorb_zero_neg_one (N n : ℕ) (Δτ Δz A₀ mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry r : ℝ) {hj : ℝ} (U_next : ℤ → ℤ) (hk : 0 ≤ boundaryIndex Δz hj) :
    algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry 0 (-1) r (hj, U_next) = (hj, U_next) := by
  have hne : (-1 : ℤ) ≠ boundaryIndex Δz hj + 1 := by omega
  simp [algorithmWalkerStep, hne]

/-- Boundary adsorption branch (`i = boundaryIndex Δz hj`, `p = 1`, `r < reactionProb`): advances
`hj` by `walkerBoundaryIncrement` and increments `U_next (boundaryIndex Δz hj)` by `1`. -/
theorem algorithmWalkerStep_adsorb (N n : ℕ) (Δτ Δz A₀ mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry : ℝ) {r hj : ℝ} (U_next : ℤ → ℤ)
    (hr : r < reactionProb Δτ A₀ mref σ n u_bdry hj) :
    algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) 1 r (hj, U_next) =
      (hj + walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj,
        Function.update U_next (boundaryIndex Δz hj) (U_next (boundaryIndex Δz hj) + 1)) := by
  have hnot_le : ¬ (boundaryIndex Δz hj + 1 ≤ boundaryIndex Δz hj) := by omega
  simp [algorithmWalkerStep, hnot_le, hr]

/-- The front component of `algorithmWalkerStep` upon adsorption coincides with the single-walker
explicit Euler update `eulerBoundaryStep hj 1 Δτ A₀ mref σ n u_bdry`. -/
theorem algorithmWalkerStep_adsorb_fst_eq_eulerBoundaryStep (N n : ℕ) (Δτ Δz A₀ mref : ℝ)
    (σ : ℝ → ℝ) (u_bdry : ℝ) {r hj : ℝ} (U_next : ℤ → ℤ)
    (hr : r < reactionProb Δτ A₀ mref σ n u_bdry hj) :
    (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) 1 r (hj, U_next)).1 =
      eulerBoundaryStep hj 1 Δτ A₀ mref σ n u_bdry := by
  rw [algorithmWalkerStep_adsorb N n Δτ Δz A₀ mref σ u_bdry U_next hr, eulerBoundaryStep_def,
    totalBoundaryIncrement_one]

/-- Boundary partial-reflection branch (`i = boundaryIndex Δz hj`, `p = 1`, `reactionProb ≤ r`):
leaves `hj` unchanged and increments `U_next (boundaryIndex Δz hj - 1)` by `1`. -/
theorem algorithmWalkerStep_reflect_right (N n : ℕ) (Δτ Δz A₀ mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry : ℝ) {r hj : ℝ} (U_next : ℤ → ℤ)
    (hr : reactionProb Δτ A₀ mref σ n u_bdry hj ≤ r) :
    algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) 1 r (hj, U_next) =
      (hj,
        Function.update U_next (boundaryIndex Δz hj - 1)
          (U_next (boundaryIndex Δz hj - 1) + 1)) := by
  have hnot_le : ¬ (boundaryIndex Δz hj + 1 ≤ boundaryIndex Δz hj) := by omega
  simp [algorithmWalkerStep, hnot_le, not_lt.mpr hr]

/-- Boundary left-step branch (`i = boundaryIndex Δz hj`, `p = -1`): when `2 ≤ boundaryIndex Δz hj`
and `boundaryIndex Δz hj ≤ N - 1`, `i + p = boundaryIndex Δz hj - 1 > 0` lands at an interior node
and increments `U_next (boundaryIndex Δz hj - 1)` by `1`. -/
theorem algorithmWalkerStep_boundary_left_of_two_le {N n : ℕ} (Δτ Δz A₀ mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry r : ℝ) {hj : ℝ} (U_next : ℤ → ℤ)
    (hk₂ : 2 ≤ boundaryIndex Δz hj) (hkN : boundaryIndex Δz hj ≤ (N : ℤ) - 1) :
    algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) (-1) r (hj, U_next) =
      (hj,
        Function.update U_next (boundaryIndex Δz hj - 1)
          (U_next (boundaryIndex Δz hj - 1) + 1)) := by
  have hsub : boundaryIndex Δz hj + (-1) = boundaryIndex Δz hj - 1 := by ring
  rw [algorithmWalkerStep_of_interior (by omega) (by omega) hkN, hsub]

/-- Degenerate single-cell boundary left-step (`boundaryIndex Δz hj = 1`, `p = -1`): the walker
reaches `z_0` (`i + p = 0`) and is absorbed at the left boundary without incrementing `U_next 0`. -/
theorem algorithmWalkerStep_boundary_left_of_eq_one (N n : ℕ) (Δτ Δz A₀ mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry r : ℝ) {hj : ℝ} (U_next : ℤ → ℤ) (hk₁ : boundaryIndex Δz hj = 1) :
    algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) (-1) r (hj, U_next) =
      (hj, U_next) := by
  rw [hk₁]
  exact algorithmWalkerStep_absorb_one_neg_one N n Δτ Δz A₀ mref σ u_bdry r U_next (by omega)

/-- Post-crossing interiorization of `algorithmWalkerStep` (Section 3.4 Step 2 and Algorithm 1):
when `0 < Δz` and `2 ≤ boundaryIndex Δz hj ≤ N - 1`, once the updated front `h'` crosses
`spaceNode Δz (boundaryIndex Δz hj + 1)`, any remaining walker at `i = boundaryIndex Δz hj`
taking a step `p ∈ symmetricStepPMF.support` (`p = -1` or `p = 1`) enters the interior branch and
increments `U_next (boundaryIndex Δz hj + p)` by `1`. -/
theorem algorithmWalkerStep_after_crossing {N n : ℕ} {Δτ Δz A₀ mref : ℝ} {σ : ℝ → ℝ}
    {u_bdry : ℝ} {p : ℤ} {r hj h' : ℝ} {U_next : ℤ → ℤ}
    (hΔz : 0 < Δz) (hk₂ : 2 ≤ boundaryIndex Δz hj) (hkN : boundaryIndex Δz hj ≤ (N : ℤ) - 1)
    (hcross : spaceNode Δz (boundaryIndex Δz hj + 1) ≤ h')
    (hp : p ∈ symmetricStepPMF.support) :
    algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) p r (h', U_next) =
      (h',
        Function.update U_next (boundaryIndex Δz hj + p)
          (U_next (boundaryIndex Δz hj + p) + 1)) := by
  have hbounds := interior_step_bounds_of_crossing hΔz (by omega) hcross hp
  rw [support_symmetricStepPMF, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  exact algorithmWalkerStep_of_interior (by rcases hp with rfl | rfl <;> omega) hbounds.2 hkN

/-- Post-crossing interiorization of `algorithmWalkerStep` for `1 ≤ boundaryIndex Δz hj ≤ N - 1`
whenever the target node `boundaryIndex Δz hj + p` lies strictly to the right of `z_0` (covering
`p = 1` at `boundaryIndex Δz hj = 1` as well as both `p = ±1` at `2 ≤ boundaryIndex Δz hj`). -/
theorem algorithmWalkerStep_after_crossing_of_pos {N n : ℕ} {Δτ Δz A₀ mref : ℝ} {σ : ℝ → ℝ}
    {u_bdry : ℝ} {p : ℤ} {r hj h' : ℝ} {U_next : ℤ → ℤ}
    (hΔz : 0 < Δz) (hk : 1 ≤ boundaryIndex Δz hj) (hkN : boundaryIndex Δz hj ≤ (N : ℤ) - 1)
    (hcross : spaceNode Δz (boundaryIndex Δz hj + 1) ≤ h')
    (hp : p ∈ symmetricStepPMF.support) (hpos : 0 < boundaryIndex Δz hj + p) :
    algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) p r (h', U_next) =
      (h',
        Function.update U_next (boundaryIndex Δz hj + p)
          (U_next (boundaryIndex Δz hj + p) + 1)) := by
  have hbounds := interior_step_bounds_of_crossing hΔz hk hcross hp
  exact algorithmWalkerStep_of_interior hpos hbounds.2 hkN

/-- Post-crossing left-boundary absorption when `boundaryIndex Δz hj = 1` and `p = -1`: once `h'`
crosses `spaceNode Δz 2`, a remaining walker at `i = 1` stepping left lands at `z_0` and is
absorbed without incrementing `U_next 0`. -/
theorem algorithmWalkerStep_after_crossing_eq_one_neg_one (N n : ℕ) (Δτ Δz A₀ mref : ℝ)
    (σ : ℝ → ℝ) (u_bdry r : ℝ) {hj h' : ℝ} (U_next : ℤ → ℤ)
    (hΔz : 0 < Δz) (hk₁ : boundaryIndex Δz hj = 1)
    (hcross : spaceNode Δz (boundaryIndex Δz hj + 1) ≤ h') :
    algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) (-1) r (h', U_next) =
      (h', U_next) := by
  have hle := (boundaryIndex_lt_and_le_pred_of_crossing hΔz hcross).1
  rw [hk₁]
  exact algorithmWalkerStep_absorb_one_neg_one N n Δτ Δz A₀ mref σ u_bdry r U_next (by omega)

/-- `algorithmWalkerStep` preserves non-negativity of the next-step walker profile `state.2`. -/
theorem algorithmWalkerStep_snd_nonneg (N n : ℕ) (Δτ Δz A₀ mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry : ℝ) (i p : ℤ) (r : ℝ) {state : ℝ × (ℤ → ℤ)}
    (hU : ∀ m : ℤ, 0 ≤ state.2 m) (m : ℤ) :
    0 ≤ (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p r state).2 m := by
  rw [algorithmWalkerStep_def]
  dsimp only
  split_ifs
  · rcases eq_or_ne m (i + p) with rfl | hne
    · simp only [Function.update_self]; linarith [hU (i + p)]
    · simp only [Function.update_of_ne hne]; exact hU m
  · rcases eq_or_ne m (boundaryIndex Δz state.1) with rfl | hne
    · simp only [Function.update_self]; linarith [hU (boundaryIndex Δz state.1)]
    · simp only [Function.update_of_ne hne]; exact hU m
  · rcases eq_or_ne m (boundaryIndex Δz state.1 - 1) with rfl | hne
    · simp only [Function.update_self]; linarith [hU (boundaryIndex Δz state.1 - 1)]
    · simp only [Function.update_of_ne hne]; exact hU m
  · exact hU m

/-- Mean-field interior arrival balance for the interior diffusion branch: at any target node `m`
with `1 ≤ m`, `m + 1 ≤ boundaryIndex Δz hj`, and `m + 1 ≤ N - 1`, the expected number of
interior-branch arrivals at `m` from `U (m - 1)` walkers at `m - 1` and `U (m + 1)` walkers at
`m + 1` under `symmetricStepPMF` equals `walkerBalanceStep (1 / 2) (fun k ↦ (U k : ℝ)) m`. -/
theorem interior_branch_expected_arrivals_eq_walkerBalanceStep {N : ℕ} {Δz hj : ℝ} {m : ℤ}
    (hm₁ : 1 ≤ m) (hmk : m + 1 ≤ boundaryIndex Δz hj) (hmN : m + 1 ≤ (N : ℤ) - 1)
    (U : ℤ → ℤ) :
    (U (m - 1) : ℝ) *
        (∑' p : ℤ, (symmetricStepPMF p).toReal *
          (if 0 < (m - 1) + p ∧ (m - 1) + p ≤ boundaryIndex Δz hj ∧
              m - 1 ≤ (N : ℤ) - 1 ∧ m - 1 ≤ boundaryIndex Δz hj ∧ (m - 1) + p = m
            then (1 : ℝ) else 0)) +
      (U (m + 1) : ℝ) *
        (∑' p : ℤ, (symmetricStepPMF p).toReal *
          (if 0 < (m + 1) + p ∧ (m + 1) + p ≤ boundaryIndex Δz hj ∧
              m + 1 ≤ (N : ℤ) - 1 ∧ m + 1 ≤ boundaryIndex Δz hj ∧ (m + 1) + p = m
            then (1 : ℝ) else 0)) =
      walkerBalanceStep (1 / 2) (fun k ↦ (U k : ℝ)) m := by
  rw [tsum_symmetricStepPMF_mul, tsum_symmetricStepPMF_mul, walkerBalanceStep_half]
  have hpos_m : 0 < m := by omega
  have hle_mk : m ≤ boundaryIndex Δz hj := by omega
  have hm_sub_N : m - 1 ≤ (N : ℤ) - 1 := by omega
  have hm_sub_k : m - 1 ≤ boundaryIndex Δz hj := by omega
  have h1 : (m - 1) + (-1) ≠ m := by omega
  have h2 : (m - 1) + 1 = m := by ring
  have h3 : (m + 1) + (-1) = m := by ring
  have h4 : (m + 1) + 1 ≠ m := by omega
  simp only [h1, h2, h3, h4, hpos_m, hle_mk, hm_sub_N, hm_sub_k, hmN, hmk, and_self, and_false,
    ↓reduceIte, mul_zero, mul_one, zero_add, add_zero]
  ring

/-- Full `algorithmWalkerStep` mean-field interior arrival balance at strictly interior stencils
(`1 ≤ m`, `m + 2 ≤ boundaryIndex Δz hj`, `m + 1 ≤ N - 1`): expected occupancy contributed to node
`m` by `U (m - 1)` walkers at `m - 1` and `U (m + 1)` walkers at `m + 1` equals
`walkerBalanceStep (1 / 2) (fun k ↦ (U k : ℝ)) m`. -/
theorem algorithmWalkerStep_expected_arrivals_eq_walkerBalanceStep {N n : ℕ}
    {Δτ Δz A₀ mref : ℝ} {σ : ℝ → ℝ} {u_bdry r hj : ℝ} {m : ℤ}
    (hm₁ : 1 ≤ m) (hmk : m + 2 ≤ boundaryIndex Δz hj) (hmN : m + 1 ≤ (N : ℤ) - 1)
    (U : ℤ → ℤ) :
    (U (m - 1) : ℝ) *
        (∑' p : ℤ, (symmetricStepPMF p).toReal *
          ((algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (m - 1) p r (hj, 0)).2 m : ℝ)) +
      (U (m + 1) : ℝ) *
        (∑' p : ℤ, (symmetricStepPMF p).toReal *
          ((algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (m + 1) p r (hj, 0)).2 m : ℝ)) =
      walkerBalanceStep (1 / 2) (fun k ↦ (U k : ℝ)) m := by
  rw [tsum_symmetricStepPMF_mul, tsum_symmetricStepPMF_mul, walkerBalanceStep_half]
  have h_left_pos :
      (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (m - 1) 1 r (hj, 0)).2 m = 1 := by
    rw [algorithmWalkerStep_of_interior (by omega) (by omega) (by omega)]
    have h_eq : (m - 1) + 1 = m := by ring
    simp [h_eq]
  have h_left_neg :
      (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (m - 1) (-1) r (hj, 0)).2 m = 0 := by
    rw [algorithmWalkerStep_def]
    dsimp only
    have hnot_bdry : (m - 1) + (-1) ≠ boundaryIndex Δz hj + 1 := by omega
    simp only [hnot_bdry, ↓reduceIte]
    split_ifs with hint
    · have hne : m ≠ (m - 1) + (-1) := by omega
      simp [Function.update_of_ne hne]
    · rfl
  have h_right_neg :
      (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (m + 1) (-1) r (hj, 0)).2 m = 1 := by
    rw [algorithmWalkerStep_of_interior (by omega) (by omega) hmN]
    have h_eq : (m + 1) + (-1) = m := by ring
    simp [h_eq]
  have h_right_pos :
      (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (m + 1) 1 r (hj, 0)).2 m = 0 := by
    rw [algorithmWalkerStep_of_interior (by omega) (by omega) hmN]
    have hne : m ≠ (m + 1) + 1 := by omega
    simp [Function.update_of_ne hne]
  rw [h_left_neg, h_left_pos, h_right_neg, h_right_pos]
  norm_num
  ring

private lemma symmetricStepPMF_prod_volume_eq_tsum {P : ℤ → ℝ → Prop}
    (hmeas : ∀ p : ℤ, MeasurableSet {r : ℝ | P p r}) :
    (symmetricStepPMF.toMeasure.prod MeasureTheory.volume) {q : ℤ × ℝ | P q.1 q.2} =
      ∑' p : ℤ, symmetricStepPMF p * MeasureTheory.volume {r : ℝ | P p r} := by
  have hunion :
      {q : ℤ × ℝ | P q.1 q.2} = ⋃ p : ℤ, ({p} : Set ℤ) ×ˢ {r : ℝ | P p r} := by
    ext ⟨p, r⟩; simp
  have hdisj : Pairwise fun p₁ p₂ : ℤ ↦
      Disjoint (({p₁} : Set ℤ) ×ˢ {r : ℝ | P p₁ r}) (({p₂} : Set ℤ) ×ˢ {r : ℝ | P p₂ r}) := by
    intro p₁ p₂ hp
    exact Set.disjoint_left.mpr fun q hq₁ hq₂ ↦ hp (hq₁.1.symm.trans hq₂.1)
  have hset_meas : ∀ p : ℤ, MeasurableSet (({p} : Set ℤ) ×ˢ {r : ℝ | P p r}) := fun p ↦
    (measurableSet_singleton p).prod (hmeas p)
  rw [hunion, MeasureTheory.measure_iUnion hdisj hset_meas]
  refine tsum_congr fun p ↦ ?_
  rw [MeasureTheory.Measure.prod_prod,
    symmetricStepPMF.toMeasure_apply_singleton p (measurableSet_singleton p)]

private lemma boundary_event_prod_volume (N n : ℕ) (Δτ Δz A₀ mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry hj : ℝ) (U_next : ℤ → ℤ) (target : ℝ × (ℤ → ℤ))
    (hmeas₁ : MeasurableSet
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) 1 r
          (hj, U_next) = target}) :
    (symmetricStepPMF.toMeasure.prod MeasureTheory.volume)
        {q : ℤ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
          algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) q.1 q.2
            (hj, U_next) = target} =
      (1 / 2 : ENNReal) * MeasureTheory.volume
        {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
          algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) (-1) r
            (hj, U_next) = target} +
      (1 / 2 : ENNReal) * MeasureTheory.volume
        {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
          algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) 1 r
            (hj, U_next) = target} := by
  have hmeas : ∀ p : ℤ, MeasurableSet
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) p r
          (hj, U_next) = target} := by
    intro p
    rcases eq_or_ne p 1 with rfl | hp1
    · exact hmeas₁
    · have hconst : ∀ r : ℝ,
          algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) p r (hj, U_next) =
            algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) p 0 (hj, U_next) :=
        fun r ↦ by
          have hne_bdry : boundaryIndex Δz hj + p ≠ boundaryIndex Δz hj + 1 := by omega
          simp [algorithmWalkerStep_def, hne_bdry]
      by_cases h0 :
          algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) p 0 (hj, U_next) =
            target
      · have heq : {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
            algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) p r
              (hj, U_next) = target} = Set.Ioo (0 : ℝ) 1 := by ext r; simp [hconst r, h0]
        rw [heq]; exact measurableSet_Ioo
      · have heq : {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
            algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) p r
              (hj, U_next) = target} = ∅ := by ext r; simp [hconst r, h0]
        rw [heq]; exact MeasurableSet.empty
  rw [symmetricStepPMF_prod_volume_eq_tsum hmeas,
    tsum_eq_sum (s := ({-1, 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1), symmetricStepPMF_apply_neg_one,
      symmetricStepPMF_apply_one]
  · intro p hp
    have h_neg : p ≠ -1 := fun h ↦ hp (by simp [h])
    have h_one : p ≠ 1 := fun h ↦ hp (by simp [h])
    rw [symmetricStepPMF_apply_of_ne h_neg h_one, zero_mul]

private lemma update_succ_ne_update_succ_of_ne (U_next : ℤ → ℤ) {m₁ m₂ : ℤ} (h : m₁ ≠ m₂) :
    Function.update U_next m₁ (U_next m₁ + 1) ≠
      Function.update U_next m₂ (U_next m₂ + 1) := by
  intro heq
  have hval := congrFun heq m₁
  rw [Function.update_self, Function.update_of_ne h] at hval
  omega

/-- Product-measure adsorption consistency at `z_{k_j}`: for `2 ≤ boundaryIndex Δz hj ≤ N - 1` and
`0 ≤ Pb ≤ 1` (`Pb = reactionProb Δτ A₀ mref σ n u_bdry hj`), the
`symmetricStepPMF.toMeasure.prod volume` mass of `(p, r)` with `r ∈ (0, 1)` causing
`algorithmWalkerStep` at `i = boundaryIndex Δz hj` to adsorb equals
`ENNReal.ofReal (boundaryWalkerProb Pb hPb₀ hPb₁ (0, true))` (`= ENNReal.ofReal (Pb / 2)`). -/
theorem algorithmWalkerStep_adsorb_prob_eq {N n : ℕ} {Δτ Δz A₀ mref : ℝ} {σ : ℝ → ℝ}
    {u_bdry hj : ℝ} (U_next : ℤ → ℤ)
    (hk₂ : 2 ≤ boundaryIndex Δz hj) (hkN : boundaryIndex Δz hj ≤ (N : ℤ) - 1)
    (hPb₀ : 0 ≤ reactionProb Δτ A₀ mref σ n u_bdry hj)
    (hPb₁ : reactionProb Δτ A₀ mref σ n u_bdry hj ≤ 1) :
    let kj := boundaryIndex Δz hj
    let Pb := reactionProb Δτ A₀ mref σ n u_bdry hj
    let δh := walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj
    (symmetricStepPMF.toMeasure.prod MeasureTheory.volume)
        {q : ℤ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
          algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry kj q.1 q.2 (hj, U_next) =
            (hj + δh, Function.update U_next kj (U_next kj + 1))} =
      ENNReal.ofReal (boundaryWalkerProb Pb hPb₀ hPb₁ (0, true)) := by
  dsimp only
  have hfiber_neg :
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) (-1) r (hj, U_next) =
          (hj + walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj,
            Function.update U_next (boundaryIndex Δz hj)
              (U_next (boundaryIndex Δz hj) + 1))} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ heq
    rw [algorithmWalkerStep_boundary_left_of_two_le Δτ Δz A₀ mref σ u_bdry r U_next hk₂ hkN] at heq
    exact update_succ_ne_update_succ_of_ne U_next (by omega) (Prod.mk.inj heq).2
  have hfiber_one :
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) 1 r (hj, U_next) =
          (hj + walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj,
            Function.update U_next (boundaryIndex Δz hj)
              (U_next (boundaryIndex Δz hj) + 1))} =
        {r ∈ Set.Ioo (0 : ℝ) 1 | r < reactionProb Δτ A₀ mref σ n u_bdry hj} := by
    ext r; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hrI, heq⟩ ↦ ⟨hrI, ?_⟩, fun ⟨hrI, hrlt⟩ ↦ ⟨hrI, ?_⟩⟩
    · by_contra hnot
      rw [algorithmWalkerStep_reflect_right N n Δτ Δz A₀ mref σ u_bdry U_next
        (not_lt.mp hnot)] at heq
      exact update_succ_ne_update_succ_of_ne U_next (by omega) (Prod.mk.inj heq).2
    · exact algorithmWalkerStep_adsorb N n Δτ Δz A₀ mref σ u_bdry U_next hrlt
  have hmeas₁ : MeasurableSet
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) 1 r (hj, U_next) =
          (hj + walkerBoundaryIncrement Δτ A₀ mref σ n u_bdry hj,
            Function.update U_next (boundaryIndex Δz hj)
              (U_next (boundaryIndex Δz hj) + 1))} := by
    rw [hfiber_one]; exact measurableSet_Ioo.inter measurableSet_Iio
  have hhalf : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [boundary_event_prod_volume N n Δτ Δz A₀ mref σ u_bdry hj U_next _ hmeas₁,
    hfiber_neg, MeasureTheory.measure_empty, mul_zero, zero_add, hfiber_one,
    volume_Ioo_zero_one_lt hPb₁, boundaryWalkerProb_adsorb, hhalf,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1; ring

/-- Product-measure left-transition consistency at `z_{k_j}`: for `2 ≤ boundaryIndex Δz hj ≤ N - 1`
and `0 ≤ Pb ≤ 1` (`Pb = reactionProb Δτ A₀ mref σ n u_bdry hj`), the
`symmetricStepPMF.toMeasure.prod volume` mass of `(p, r)` with `r ∈ (0, 1)` causing
`algorithmWalkerStep` at `i = boundaryIndex Δz hj` to move or reflect left to `kj - 1` equals
`ENNReal.ofReal (boundaryWalkerProb Pb hPb₀ hPb₁ (-1, false))` (`= ENNReal.ofReal (1 - Pb / 2)`). -/
theorem algorithmWalkerStep_reflectLeft_prob_eq {N n : ℕ} {Δτ Δz A₀ mref : ℝ} {σ : ℝ → ℝ}
    {u_bdry hj : ℝ} (U_next : ℤ → ℤ)
    (hk₂ : 2 ≤ boundaryIndex Δz hj) (hkN : boundaryIndex Δz hj ≤ (N : ℤ) - 1)
    (hPb₀ : 0 ≤ reactionProb Δτ A₀ mref σ n u_bdry hj)
    (hPb₁ : reactionProb Δτ A₀ mref σ n u_bdry hj ≤ 1) :
    let kj := boundaryIndex Δz hj
    let Pb := reactionProb Δτ A₀ mref σ n u_bdry hj
    (symmetricStepPMF.toMeasure.prod MeasureTheory.volume)
        {q : ℤ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
          algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry kj q.1 q.2 (hj, U_next) =
            (hj, Function.update U_next (kj - 1) (U_next (kj - 1) + 1))} =
      ENNReal.ofReal (boundaryWalkerProb Pb hPb₀ hPb₁ (-1, false)) := by
  dsimp only
  have hfiber_neg :
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) (-1) r (hj, U_next) =
          (hj, Function.update U_next (boundaryIndex Δz hj - 1)
            (U_next (boundaryIndex Δz hj - 1) + 1))} = Set.Ioo (0 : ℝ) 1 := by
    ext r; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro _
    exact algorithmWalkerStep_boundary_left_of_two_le Δτ Δz A₀ mref σ u_bdry r U_next hk₂ hkN
  have hfiber_one :
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) 1 r (hj, U_next) =
          (hj, Function.update U_next (boundaryIndex Δz hj - 1)
            (U_next (boundaryIndex Δz hj - 1) + 1))} =
        {r ∈ Set.Ioo (0 : ℝ) 1 | reactionProb Δτ A₀ mref σ n u_bdry hj ≤ r} := by
    ext r; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hrI, heq⟩ ↦ ⟨hrI, ?_⟩, fun ⟨hrI, hrge⟩ ↦ ⟨hrI, ?_⟩⟩
    · by_contra hnot
      rw [algorithmWalkerStep_adsorb N n Δτ Δz A₀ mref σ u_bdry U_next
        (not_le.mp hnot)] at heq
      exact update_succ_ne_update_succ_of_ne U_next (by omega) (Prod.mk.inj heq).2
    · exact algorithmWalkerStep_reflect_right N n Δτ Δz A₀ mref σ u_bdry U_next hrge
  have hmeas₁ : MeasurableSet
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) 1 r (hj, U_next) =
          (hj, Function.update U_next (boundaryIndex Δz hj - 1)
            (U_next (boundaryIndex Δz hj - 1) + 1))} := by
    rw [hfiber_one]; exact measurableSet_Ioo.inter measurableSet_Ici
  have hhalf : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [boundary_event_prod_volume N n Δτ Δz A₀ mref σ u_bdry hj U_next _ hmeas₁,
    hfiber_neg, volume_Ioo_zero_one, mul_one, hfiber_one, volume_Ioo_zero_one_ge hPb₀, hhalf,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hPb₁)),
    boundaryWalkerProb_reflectLeft]
  congr 1; ring

private lemma algorithmWalkerStep_arrival_prod_volume (N n : ℕ) (Δτ Δz A₀ mref : ℝ) (σ : ℝ → ℝ)
    (u_bdry hj : ℝ) (i m : ℤ) :
    (symmetricStepPMF.toMeasure.prod MeasureTheory.volume)
        {q : ℤ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
          (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i q.1 q.2 (hj, 0)).2 m = 1} =
      (1 / 2 : ENNReal) * MeasureTheory.volume
        {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
          (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i (-1) r (hj, 0)).2 m = 1} +
      (1 / 2 : ENNReal) * MeasureTheory.volume
        {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
          (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i 1 r (hj, 0)).2 m = 1} := by
  have hmeas : ∀ p : ℤ, MeasurableSet
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p r (hj, 0)).2 m = 1} := by
    intro p
    by_cases hbdry : i + p = boundaryIndex Δz hj + 1
    · have heval : ∀ r : ℝ,
          (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p r (hj, 0)).2 =
            if r < reactionProb Δτ A₀ mref σ n u_bdry hj then
              Function.update (0 : ℤ → ℤ) (boundaryIndex Δz hj) 1
            else Function.update (0 : ℤ → ℤ) (boundaryIndex Δz hj - 1) 1 := by
        intro r
        rw [algorithmWalkerStep_def]
        dsimp only
        have hnot : ¬ (boundaryIndex Δz hj + 1 ≤ boundaryIndex Δz hj) := by omega
        by_cases hr : r < reactionProb Δτ A₀ mref σ n u_bdry hj <;>
          simp [hbdry, hnot, hr]
      rcases eq_or_ne m (boundaryIndex Δz hj) with rfl | hm0
      · have hne : boundaryIndex Δz hj ≠ boundaryIndex Δz hj - 1 := by omega
        have heq : {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
            (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p r
              (hj, 0)).2 (boundaryIndex Δz hj) = 1} =
            {r ∈ Set.Ioo (0 : ℝ) 1 | r < reactionProb Δτ A₀ mref σ n u_bdry hj} := by
          ext r; rw [Set.mem_ofPred_eq, heval r]
          split_ifs with hr
          · simp [hr]
          · rw [Function.update_of_ne hne]; simp [hr]
        rw [heq]; exact measurableSet_Ioo.inter measurableSet_Iio
      · rcases eq_or_ne m (boundaryIndex Δz hj - 1) with rfl | hm1
        · have heq : {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
              (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p r
                (hj, 0)).2 (boundaryIndex Δz hj - 1) = 1} =
              {r ∈ Set.Ioo (0 : ℝ) 1 | reactionProb Δτ A₀ mref σ n u_bdry hj ≤ r} := by
            ext r; rw [Set.mem_ofPred_eq, heval r]
            split_ifs with hr
            · rw [Function.update_of_ne hm0]; simp [hr]
            · simp [not_lt.mp hr]
          rw [heq]; exact measurableSet_Ioo.inter measurableSet_Ici
        · have heq : {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
              (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p r (hj, 0)).2 m = 1} = ∅ := by
            ext r; rw [Set.mem_ofPred_eq, heval r]
            split_ifs
            · rw [Function.update_of_ne hm0]; simp
            · rw [Function.update_of_ne hm1]; simp
          rw [heq]; exact MeasurableSet.empty
    · have hconst : ∀ r : ℝ,
          algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p r (hj, 0) =
            algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p 0 (hj, 0) :=
        fun r ↦ by simp [algorithmWalkerStep_def, hbdry]
      by_cases h0 :
          (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p 0 (hj, 0)).2 m = 1
      · have heq : {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
            (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p r (hj, 0)).2 m = 1} =
            Set.Ioo (0 : ℝ) 1 := by ext r; simp [hconst r, h0]
        rw [heq]; exact measurableSet_Ioo
      · have heq : {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
            (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry i p r (hj, 0)).2 m = 1} = ∅ := by
          ext r; simp [hconst r, h0]
        rw [heq]; exact MeasurableSet.empty
  rw [symmetricStepPMF_prod_volume_eq_tsum hmeas,
    tsum_eq_sum (s := ({-1, 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1), symmetricStepPMF_apply_neg_one,
      symmetricStepPMF_apply_one]
  · intro p hp
    have h_neg : p ≠ -1 := fun h ↦ hp (by simp [h])
    have h_one : p ≠ 1 := fun h ↦ hp (by simp [h])
    rw [symmetricStepPMF_apply_of_ne h_neg h_one, zero_mul]

/-- Boundary-adjacent mean arrival formula at `m = kj - 1` (`2 ≤ kj ≤ N - 1` and `0 ≤ Pb ≤ 1`):
expected occupancy contributed to `kj - 1` under `symmetricStepPMF.toMeasure.prod volume` from
`U (kj - 2)` walkers at `kj - 2` and `U kj` walkers at `kj` equals
`(1 / 2) * U (kj - 2) + (1 - Pb / 2) * U kj`. -/
theorem algorithmWalkerStep_expected_arrivals_at_pred_boundary {N n : ℕ}
    {Δτ Δz A₀ mref : ℝ} {σ : ℝ → ℝ} {u_bdry hj : ℝ}
    (hk₂ : 2 ≤ boundaryIndex Δz hj) (hkN : boundaryIndex Δz hj ≤ (N : ℤ) - 1)
    (hPb₀ : 0 ≤ reactionProb Δτ A₀ mref σ n u_bdry hj)
    (hPb₁ : reactionProb Δτ A₀ mref σ n u_bdry hj ≤ 1) (U : ℤ → ℤ) :
    let kj := boundaryIndex Δz hj
    let Pb := reactionProb Δτ A₀ mref σ n u_bdry hj
    (U (kj - 2) : ℝ) *
        ((symmetricStepPMF.toMeasure.prod MeasureTheory.volume)
          {q : ℤ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
            (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (kj - 2) q.1 q.2
              (hj, 0)).2 (kj - 1) = 1}).toReal +
      (U kj : ℝ) *
        ((symmetricStepPMF.toMeasure.prod MeasureTheory.volume)
          {q : ℤ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
            (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry kj q.1 q.2
              (hj, 0)).2 (kj - 1) = 1}).toReal =
      (1 / 2 : ℝ) * (U (kj - 2) : ℝ) + (1 - Pb / 2) * (U kj : ℝ) := by
  dsimp only
  have hf1_neg :
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj - 2) (-1) r
          (hj, 0)).2 (boundaryIndex Δz hj - 1) = 1} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    rw [algorithmWalkerStep_def]; dsimp only
    have hne_bdry : (boundaryIndex Δz hj - 2) + (-1) ≠ boundaryIndex Δz hj + 1 := by omega
    simp only [hne_bdry, ↓reduceIte]
    split_ifs
    · have hne : boundaryIndex Δz hj - 1 ≠ (boundaryIndex Δz hj - 2) + (-1) := by omega
      simp [hne]
    · simp
  have hf1_pos :
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj - 2) 1 r
          (hj, 0)).2 (boundaryIndex Δz hj - 1) = 1} = Set.Ioo (0 : ℝ) 1 := by
    ext r; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro _
    rw [algorithmWalkerStep_of_interior (by omega) (by omega) (by omega)]
    have heq : (boundaryIndex Δz hj - 2) + 1 = boundaryIndex Δz hj - 1 := by ring
    dsimp only; rw [heq, Function.update_self]; simp
  have hf2_neg :
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) (-1) r
          (hj, 0)).2 (boundaryIndex Δz hj - 1) = 1} = Set.Ioo (0 : ℝ) 1 := by
    ext r; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro _
    rw [algorithmWalkerStep_boundary_left_of_two_le Δτ Δz A₀ mref σ u_bdry r 0 hk₂ hkN]
    simp
  have hf2_pos :
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) 1 r
          (hj, 0)).2 (boundaryIndex Δz hj - 1) = 1} =
        {r ∈ Set.Ioo (0 : ℝ) 1 | reactionProb Δτ A₀ mref σ n u_bdry hj ≤ r} := by
    ext r; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hrI, heq⟩ ↦ ⟨hrI, ?_⟩, fun ⟨hrI, hrge⟩ ↦ ⟨hrI, ?_⟩⟩
    · by_contra hnot
      rw [algorithmWalkerStep_adsorb N n Δτ Δz A₀ mref σ u_bdry 0 (not_le.mp hnot)] at heq
      have hne : boundaryIndex Δz hj - 1 ≠ boundaryIndex Δz hj := by omega
      simp [hne] at heq
    · rw [algorithmWalkerStep_reflect_right N n Δτ Δz A₀ mref σ u_bdry 0 hrge]
      simp
  have hhalf : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [algorithmWalkerStep_arrival_prod_volume, algorithmWalkerStep_arrival_prod_volume,
    hf1_neg, hf1_pos, hf2_neg, hf2_pos, MeasureTheory.measure_empty, mul_zero, zero_add,
    volume_Ioo_zero_one, mul_one, volume_Ioo_zero_one_ge hPb₀, hhalf,
    ENNReal.toReal_ofReal (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hPb₁)),
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Boundary-adjacent mean arrival formula at `m = kj` (`2 ≤ kj ≤ N - 1` and `0 ≤ Pb ≤ 1`):
expected occupancy contributed to `kj` under `symmetricStepPMF.toMeasure.prod volume` from
`U (kj - 1)` walkers at `kj - 1` and `U kj` walkers at `kj` equals
`(1 / 2) * U (kj - 1) + (Pb / 2) * U kj`. -/
theorem algorithmWalkerStep_expected_arrivals_at_boundary {N n : ℕ}
    {Δτ Δz A₀ mref : ℝ} {σ : ℝ → ℝ} {u_bdry hj : ℝ}
    (hk₂ : 2 ≤ boundaryIndex Δz hj) (hkN : boundaryIndex Δz hj ≤ (N : ℤ) - 1)
    (hPb₀ : 0 ≤ reactionProb Δτ A₀ mref σ n u_bdry hj)
    (hPb₁ : reactionProb Δτ A₀ mref σ n u_bdry hj ≤ 1) (U : ℤ → ℤ) :
    let kj := boundaryIndex Δz hj
    let Pb := reactionProb Δτ A₀ mref σ n u_bdry hj
    (U (kj - 1) : ℝ) *
        ((symmetricStepPMF.toMeasure.prod MeasureTheory.volume)
          {q : ℤ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
            (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (kj - 1) q.1 q.2
              (hj, 0)).2 kj = 1}).toReal +
      (U kj : ℝ) *
        ((symmetricStepPMF.toMeasure.prod MeasureTheory.volume)
          {q : ℤ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
            (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry kj q.1 q.2
              (hj, 0)).2 kj = 1}).toReal =
      (1 / 2 : ℝ) * (U (kj - 1) : ℝ) + (Pb / 2) * (U kj : ℝ) := by
  dsimp only
  have hf1_neg :
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj - 1) (-1) r
          (hj, 0)).2 (boundaryIndex Δz hj) = 1} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    rw [algorithmWalkerStep_def]; dsimp only
    have hne_bdry : (boundaryIndex Δz hj - 1) + (-1) ≠ boundaryIndex Δz hj + 1 := by omega
    simp only [hne_bdry, ↓reduceIte]
    split_ifs
    · have hne : boundaryIndex Δz hj ≠ (boundaryIndex Δz hj - 1) + (-1) := by omega
      simp [hne]
    · simp
  have hf1_pos :
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj - 1) 1 r
          (hj, 0)).2 (boundaryIndex Δz hj) = 1} = Set.Ioo (0 : ℝ) 1 := by
    ext r; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro _
    rw [algorithmWalkerStep_of_interior (by omega) (by omega) (by omega)]
    have heq : (boundaryIndex Δz hj - 1) + 1 = boundaryIndex Δz hj := by ring
    dsimp only; rw [heq, Function.update_self]; simp
  have hf2_neg :
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) (-1) r
          (hj, 0)).2 (boundaryIndex Δz hj) = 1} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    rw [algorithmWalkerStep_boundary_left_of_two_le Δτ Δz A₀ mref σ u_bdry r 0 hk₂ hkN]
    have hne : boundaryIndex Δz hj ≠ boundaryIndex Δz hj - 1 := by omega
    simp [hne]
  have hf2_pos :
      {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
        (algorithmWalkerStep N n Δτ Δz A₀ mref σ u_bdry (boundaryIndex Δz hj) 1 r
          (hj, 0)).2 (boundaryIndex Δz hj) = 1} =
        {r ∈ Set.Ioo (0 : ℝ) 1 | r < reactionProb Δτ A₀ mref σ n u_bdry hj} := by
    ext r; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hrI, heq⟩ ↦ ⟨hrI, ?_⟩, fun ⟨hrI, hrlt⟩ ↦ ⟨hrI, ?_⟩⟩
    · by_contra hnot
      rw [algorithmWalkerStep_reflect_right N n Δτ Δz A₀ mref σ u_bdry 0
        (not_lt.mp hnot)] at heq
      have hne : boundaryIndex Δz hj ≠ boundaryIndex Δz hj - 1 := by omega
      simp [hne] at heq
    · rw [algorithmWalkerStep_adsorb N n Δτ Δz A₀ mref σ u_bdry 0 hrlt]
      simp
  have hhalf : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [algorithmWalkerStep_arrival_prod_volume, algorithmWalkerStep_arrival_prod_volume,
    hf1_neg, hf1_pos, hf2_neg, hf2_pos, MeasureTheory.measure_empty, mul_zero, zero_add,
    volume_Ioo_zero_one, mul_one, zero_add, volume_Ioo_zero_one_lt hPb₁, hhalf,
    ENNReal.toReal_ofReal (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Dimensional concentration transfer on space-time grid nodes: for `0 < D` and `0 < xref`,
evaluating `recoverConc mref D xref u_approx` at physical coordinates
`(timeNode Δτ j * xref ^ 2 / D, spaceNode Δz i * xref)` recovers
`mref * u_approx (timeNode Δτ j) (spaceNode Δz i)`. -/
theorem recoverConc_at_gridNode {D xref : ℝ} (hD : 0 < D) (hx : 0 < xref)
    (mref Δτ Δz : ℝ) (u_approx : ℝ → ℝ → ℝ) (j : ℕ) (i : ℤ) :
    recoverConc mref D xref u_approx (timeNode Δτ j * xref ^ 2 / D) (spaceNode Δz i * xref) =
      mref * u_approx (timeNode Δτ j) (spaceNode Δz i) := by
  rw [recoverConc_apply]
  have ht : timeNode Δτ j * xref ^ 2 / D * D / xref ^ 2 = timeNode Δτ j := by
    field_simp [hD.ne', hx.ne']
  rw [ht, mul_div_cancel_right₀ _ hx.ne']

/-- Dimensional moving-boundary transfer on temporal grid nodes: for `0 < D` and `0 < xref`,
evaluating `recoverBoundary D xref h_approx` at physical time `timeNode Δτ j * xref ^ 2 / D`
recovers `xref * h_approx (timeNode Δτ j)`. -/
theorem recoverBoundary_at_timeNode {D xref : ℝ} (hD : 0 < D) (hx : 0 < xref)
    (Δτ : ℝ) (h_approx : ℝ → ℝ) (j : ℕ) :
    recoverBoundary D xref h_approx (timeNode Δτ j * xref ^ 2 / D) =
      xref * h_approx (timeNode Δτ j) := by
  rw [recoverBoundary_apply]
  have ht : timeNode Δτ j * xref ^ 2 / D * D / xref ^ 2 = timeNode Δτ j := by
    field_simp [hD.ne', hx.ne']
  rw [ht]

end AlgorithmTransition

/-! ### Discrete Total Mass Quadrature and Continuum `totalMass` Bridge -/

section TotalMassQuadrature

/-- Left-Riemann discrete total diffusant mass quadrature
`∑ i ∈ Finset.range k, recoverFromWalkers n (U i) * Δz` across the first `k` lattice cells. -/
@[expose] noncomputable def discreteTotalMass (n : ℕ) (Δz : ℝ) (k : ℕ) (U : ℤ → ℤ) : ℝ :=
  ∑ i ∈ Finset.range k, recoverFromWalkers n (U (i : ℤ) : ℝ) * Δz

/-- Definitional expansion of `Papers.arxiv_2305_08520.discreteTotalMass`. -/
theorem discreteTotalMass_def (n : ℕ) (Δz : ℝ) (k : ℕ) (U : ℤ → ℤ) :
    discreteTotalMass n Δz k U =
      ∑ i ∈ Finset.range k, recoverFromWalkers n (U (i : ℤ) : ℝ) * Δz := rfl

@[simp, grind =] theorem discreteTotalMass_zero (n : ℕ) (Δz : ℝ) (U : ℤ → ℤ) :
    discreteTotalMass n Δz 0 U = 0 := by simp [discreteTotalMass]

@[simp, grind =] theorem discreteTotalMass_succ (n : ℕ) (Δz : ℝ) (k : ℕ) (U : ℤ → ℤ) :
    discreteTotalMass n Δz (k + 1) U =
      discreteTotalMass n Δz k U + recoverFromWalkers n (U (k : ℤ) : ℝ) * Δz := by
  rw [discreteTotalMass_def, discreteTotalMass_def, Finset.sum_range_succ]

/-- Non-negativity of `discreteTotalMass` for `0 ≤ Δz` and non-negative counts on `0 ≤ i < k`. -/
theorem discreteTotalMass_nonneg (n : ℕ) {Δz : ℝ} {k : ℕ} {U : ℤ → ℤ}
    (hΔz : 0 ≤ Δz) (hU : ∀ i : ℕ, i < k → 0 ≤ U (i : ℤ)) :
    0 ≤ discreteTotalMass n Δz k U := by
  rw [discreteTotalMass_def]; refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [recoverFromWalkers_def]
  have hUi : (0 : ℝ) ≤ (U (i : ℤ) : ℝ) := by exact_mod_cast hU i (Finset.mem_range.mp hi)
  exact mul_nonneg (div_nonneg hUi (Nat.cast_nonneg n)) hΔz

/-- Piecewise-constant concentration reconstruction on `ℝ` assigning
`recoverFromWalkers n (U (boundaryIndex Δz z))` to every coordinate `z` in cell `[z_i, z_{i+1})`. -/
@[expose] noncomputable def piecewiseWalkerConc (n : ℕ) (Δz : ℝ) (U : ℤ → ℤ) (z : ℝ) : ℝ :=
  recoverFromWalkers n (U (boundaryIndex Δz z) : ℝ)

/-- Definitional expansion of `Papers.arxiv_2305_08520.piecewiseWalkerConc`. -/
theorem piecewiseWalkerConc_def (n : ℕ) (Δz : ℝ) (U : ℤ → ℤ) (z : ℝ) :
    piecewiseWalkerConc n Δz U z = recoverFromWalkers n (U (boundaryIndex Δz z) : ℝ) := rfl

/-- Cell-constancy of `piecewiseWalkerConc` on `[z_i, z_{i+1})` for positive mesh `0 < Δz`. -/
theorem piecewiseWalkerConc_eq_on_cell {Δz : ℝ} (hΔz : 0 < Δz) (n : ℕ) (U : ℤ → ℤ) (i : ℤ)
    {z : ℝ} (hz : z ∈ Set.Ico (spaceNode Δz i) (spaceNode Δz (i + 1))) :
    piecewiseWalkerConc n Δz U z = recoverFromWalkers n (U i : ℝ) := by
  rw [piecewiseWalkerConc_def, ← (eq_boundaryIndex_iff hΔz i).mpr ⟨hz.1, hz.2⟩]

private lemma intervalIntegrable_piecewiseWalkerConc_subcell {Δz a b : ℝ} (hΔz : 0 < Δz)
    (n : ℕ) (U : ℤ → ℤ) (i : ℤ) (ha : spaceNode Δz i ≤ a) (hab : a ≤ b)
    (hb : b ≤ spaceNode Δz (i + 1)) :
    IntervalIntegrable (piecewiseWalkerConc n Δz U) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (intervalIntegrable_const (c := recoverFromWalkers n (U i : ℝ)))).congr_fun
    (fun _ h ↦ (piecewiseWalkerConc_eq_on_cell hΔz n U i ⟨ha.trans h.1.le, h.2.trans_le hb⟩).symm)
    measurableSet_Ioo

private lemma integral_piecewiseWalkerConc_subcell {Δz a b : ℝ} (hΔz : 0 < Δz)
    (n : ℕ) (U : ℤ → ℤ) (i : ℤ) (ha : spaceNode Δz i ≤ a) (hab : a ≤ b)
    (hb : b ≤ spaceNode Δz (i + 1)) :
    (∫ z in a..b, piecewiseWalkerConc n Δz U z) =
      recoverFromWalkers n (U i : ℝ) * (b - a) := by
  rw [intervalIntegral.integral_congr_Ioo_of_le hab (g := fun _ ↦ recoverFromWalkers n (U i : ℝ))
    (fun z hz ↦ piecewiseWalkerConc_eq_on_cell hΔz n U i ⟨ha.trans hz.1.le, hz.2.trans_le hb⟩),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma intervalIntegrable_piecewiseWalkerConc_cell {Δz : ℝ} (hΔz : 0 < Δz)
    (n : ℕ) (U : ℤ → ℤ) (m : ℕ) :
    IntervalIntegrable (piecewiseWalkerConc n Δz U) MeasureTheory.volume
      (spaceNode Δz (m : ℤ)) (spaceNode Δz ((m + 1 : ℕ) : ℤ)) := by
  rw [Nat.cast_add, Nat.cast_one]
  have hle : spaceNode Δz (m : ℤ) ≤ spaceNode Δz ((m : ℤ) + 1) := by rw [spaceNode_succ]; linarith
  exact intervalIntegrable_piecewiseWalkerConc_subcell hΔz n U (m : ℤ) le_rfl hle le_rfl

/-- Exact quadrature agreement at grid nodes: when the moving boundary lies on `spaceNode Δz k`
(`0 < Δz`), continuum `totalMass` of `piecewiseWalkerConc` equals `discreteTotalMass n Δz k U`. -/
theorem totalMass_piecewiseWalkerConc_spaceNode {Δz : ℝ} (hΔz : 0 < Δz) (n k : ℕ)
    (U : ℤ → ℤ) (τ : ℝ) :
    totalMass (fun _ z ↦ piecewiseWalkerConc n Δz U z) (fun _ ↦ spaceNode Δz (k : ℤ)) τ =
      discreteTotalMass n Δz k U := by
  rw [totalMass_apply, discreteTotalMass_def]
  have hz0 : (0 : ℝ) = spaceNode Δz ((0 : ℕ) : ℤ) := by simp
  rw [hz0, ← intervalIntegral.sum_integral_adjacent_intervals
    (a := fun m : ℕ ↦ spaceNode Δz (m : ℤ))
    (fun m _ ↦ intervalIntegrable_piecewiseWalkerConc_cell hΔz n U m)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hle : spaceNode Δz (m : ℤ) ≤ spaceNode Δz ((m : ℤ) + 1) := by rw [spaceNode_succ]; linarith
  rw [Nat.cast_add, Nat.cast_one,
    integral_piecewiseWalkerConc_subcell hΔz n U (m : ℤ) le_rfl hle le_rfl, spaceNode_succ_sub]

/-- Exact sub-cell decomposition of continuum `totalMass` on `piecewiseWalkerConc` for arbitrary
front position `0 ≤ hj` and `0 < Δz`. -/
theorem totalMass_piecewiseWalkerConc_eq_add_subcell {Δz hj : ℝ} (hΔz : 0 < Δz) (hhj : 0 ≤ hj)
    (n : ℕ) (U : ℤ → ℤ) (τ : ℝ) :
    totalMass (fun _ z ↦ piecewiseWalkerConc n Δz U z) (fun _ ↦ hj) τ =
      discreteTotalMass n Δz (boundaryNatIndex Δz hj) U +
        recoverFromWalkers n (U (boundaryIndex Δz hj) : ℝ) *
          (hj - spaceNode Δz (boundaryIndex Δz hj)) := by
  have hk_cast : (boundaryNatIndex Δz hj : ℤ) = boundaryIndex Δz hj :=
    natCast_boundaryNatIndex hΔz hhj
  have hle_left : spaceNode Δz (boundaryIndex Δz hj) ≤ hj := spaceNode_boundaryIndex_le hΔz hj
  have hle_right : hj ≤ spaceNode Δz (boundaryIndex Δz hj + 1) :=
    (lt_spaceNode_boundaryIndex_succ hΔz hj).le
  have hint₁ : IntervalIntegrable (piecewiseWalkerConc n Δz U) MeasureTheory.volume 0
      (spaceNode Δz (boundaryIndex Δz hj)) := by
    have hz0 : (0 : ℝ) = spaceNode Δz ((0 : ℕ) : ℤ) := by simp
    rw [hz0, ← hk_cast]
    exact IntervalIntegrable.trans_iterate (a := fun m : ℕ ↦ spaceNode Δz (m : ℤ))
      fun m _ ↦ intervalIntegrable_piecewiseWalkerConc_cell hΔz n U m
  have hint₂ : IntervalIntegrable (piecewiseWalkerConc n Δz U) MeasureTheory.volume
      (spaceNode Δz (boundaryIndex Δz hj)) hj :=
    intervalIntegrable_piecewiseWalkerConc_subcell hΔz n U (boundaryIndex Δz hj) le_rfl hle_left
      hle_right
  rw [totalMass_apply, ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  have hhead :
      (∫ z in (0 : ℝ)..spaceNode Δz (boundaryIndex Δz hj), piecewiseWalkerConc n Δz U z) =
        discreteTotalMass n Δz (boundaryNatIndex Δz hj) U := by
    rw [← hk_cast, ← totalMass_apply (fun _ z ↦ piecewiseWalkerConc n Δz U z)
      (fun _ ↦ spaceNode Δz (boundaryNatIndex Δz hj : ℤ)) τ]
    exact totalMass_piecewiseWalkerConc_spaceNode hΔz n (boundaryNatIndex Δz hj) U τ
  rw [hhead, integral_piecewiseWalkerConc_subcell hΔz n U (boundaryIndex Δz hj) le_rfl hle_left
    hle_right]

/-- Sub-cell truncation error bound between continuum `totalMass` of `piecewiseWalkerConc` and
`discreteTotalMass` at `boundaryNatIndex Δz hj` for `0 < Δz` and `0 ≤ hj`. -/
theorem abs_totalMass_piecewiseWalkerConc_sub_discreteTotalMass_le {Δz hj : ℝ}
    (hΔz : 0 < Δz) (hhj : 0 ≤ hj) (n : ℕ) (U : ℤ → ℤ) (τ : ℝ) :
    |totalMass (fun _ z ↦ piecewiseWalkerConc n Δz U z) (fun _ ↦ hj) τ -
        discreteTotalMass n Δz (boundaryNatIndex Δz hj) U| ≤
      |recoverFromWalkers n (U (boundaryIndex Δz hj) : ℝ)| * Δz := by
  rw [totalMass_piecewiseWalkerConc_eq_add_subcell hΔz hhj n U τ, add_sub_cancel_left, abs_mul]
  have hbounds := sub_spaceNode_boundaryIndex_bounds hΔz hj
  rw [abs_of_nonneg hbounds.1]
  exact mul_le_mul_of_nonneg_left hbounds.2.le (abs_nonneg _)

end TotalMassQuadrature

/-! ### Concrete Simulation Parameter Regimes and Joint Non-Vacuity -/

section SimulationBenchmarks

private lemma trajectory_stability_of_box_bounds {M n : ℕ} (hM : 0 < M) (hn : 0 < n)
    {Δτ A₀ mref u_lo u_hi σ_hi : ℝ} {σ : ℝ → ℝ} {u_bdry h : ℕ → ℝ}
    (hΔτ : Δτ ∈ Set.Ioo (0 : ℝ) 1) (hA₀ : 0 < A₀) (hgap : σ_hi < u_lo)
    (hbox : ∀ j < M, u_lo ≤ u_bdry j ∧ u_bdry j ≤ u_hi ∧
      0 ≤ σ (h j) / mref ∧ σ (h j) / mref ≤ σ_hi)
    (hsq_step : (2 * Δτ) * (A₀ * u_hi) ^ 2 ≤ (n : ℝ) ^ 2) :
    ∀ j < M,
      (0 < reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) ∧
        reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) ≤ 1) ∧
      (0 < walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) ∧
        walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) < Real.sqrt (2 * Δτ)) := by
  have hu_hi_pos : 0 < u_hi := by
    obtain ⟨h1, h2, h3, h4⟩ := hbox 0 hM; linarith
  have hmin_pos : 0 < minKineticDriving M hM mref σ u_bdry h := by
    have hle : u_lo - σ_hi ≤ minKineticDriving M hM mref σ u_bdry h := by
      rw [minKineticDriving_def]; refine Finset.le_inf' _ _ fun j hj ↦ ?_
      obtain ⟨h1, _, _, h4⟩ := hbox j (Finset.mem_range.mp hj); linarith
    linarith
  have hmax_le : maxKineticDriving M hM mref σ u_bdry h ≤ u_hi := by
    rw [maxKineticDriving_def]; refine Finset.sup'_le _ _ fun j hj ↦ ?_
    obtain ⟨_, h2, h3, _⟩ := hbox j (Finset.mem_range.mp hj); linarith
  have hmax_pos : 0 < maxKineticDriving M hM mref σ u_bdry h :=
    pos_maxKineticDriving_of_pos_minKineticDriving hM hmin_pos
  have hstep :
      Real.sqrt Δτ ≤
        (n : ℝ) / (Real.sqrt 2 * A₀ * maxKineticDriving M hM mref σ u_bdry h) := by
    have hdenom : 0 < Real.sqrt 2 * A₀ * maxKineticDriving M hM mref σ u_bdry h := by positivity
    rw [le_div_iff₀ hdenom]
    have hprod_eq :
        Real.sqrt Δτ * (Real.sqrt 2 * A₀ * maxKineticDriving M hM mref σ u_bdry h) =
          Real.sqrt (2 * Δτ) * (A₀ * maxKineticDriving M hM mref σ u_bdry h) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Δτ]; ring
    have hub_le_n : Real.sqrt (2 * Δτ) * (A₀ * u_hi) ≤ (n : ℝ) := by
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq : (Real.sqrt (2 * Δτ) * (A₀ * u_hi)) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith [hΔτ.1])]; exact hsq_step
      nlinarith [sq_nonneg (Real.sqrt (2 * Δτ) * (A₀ * u_hi) - (n : ℝ)),
        show 0 ≤ Real.sqrt (2 * Δτ) * (A₀ * u_hi) by positivity]
    rw [hprod_eq]
    have hc : 0 ≤ Real.sqrt (2 * Δτ) * A₀ := by positivity
    nlinarith
  have hfull := reactionProb_pos_le_one_and_front_monotone_of_step_bound hM hΔτ rfl hA₀ hn
    hmin_pos hstep
  intro j hj; obtain ⟨hp, hi, _, _⟩ := hfull j hj; exact ⟨hp, hi.1, hi.2.2⟩

/-- Non-homogeneous Dirichlet simulation benchmark (`xref = 10`, `mref = 1 / 2`, `σ h = h / 20`,
`h₀ = 1 / 1000`, `uD = 10`, `A₀ = 2500`, `Δτ = 5 / 10 ^ 8`, `Δz = √(2 * Δτ)`, `100 ≤ n`):
establishes at least `3` initial interior cells, exact `10 * n` Söderholm left-boundary injection,
exact `n`-walker unit-initial sampling, and strict reaction-probability and sub-cell step bounds
across every bounded trajectory with `1 ≤ u_bdry j ≤ 10` and `0 < h j ≤ 1`. -/
theorem dirichletSimulation_benchmark_valid {n : ℕ} (hn : 100 ≤ n) :
    let mref : ℝ := 1 / 2; let σ : ℝ → ℝ := fun h ↦ h / 20
    let h₀ : ℝ := 1 / 1000; let uD : ℝ := 10; let A₀ : ℝ := 2500
    let Δτ : ℝ := 5 / 10 ^ 8; let Δz : ℝ := Real.sqrt (2 * Δτ)
    3 ≤ boundaryNatIndex Δz h₀ ∧
      (∀ U : ℤ → ℤ, soderholmDirichletUpdate n uD U 0 = 10 * (n : ℤ)) ∧
      (∀ i : ℤ, 0 ≤ i → i ≤ boundaryIndex Δz h₀ →
        initWalkerProfile n Δz h₀ (fun _ ↦ 1) i = (n : ℤ)) ∧
      (∀ {M : ℕ} (_ : 0 < M) {u_bdry h : ℕ → ℝ},
        (∀ j < M, 1 ≤ u_bdry j ∧ u_bdry j ≤ 10 ∧ 0 < h j ∧ h j ≤ 1) →
        ∀ j < M,
          (0 < reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) ∧
            reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) ≤ 1) ∧
          (0 < walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) ∧
            walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) < Δz)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [boundaryNatIndex_def]
    have hΔz_pos : 0 < Real.sqrt (2 * (5 / 10 ^ 8 : ℝ)) := by positivity
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hΔz_pos]
    have hle : Real.sqrt (2 * (5 / 10 ^ 8 : ℝ)) ≤ 1 / 3000 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  · intro U
    have h10 : (10 : ℝ) = ((10 : ℤ) : ℝ) := by norm_num
    rw [h10, soderholmDirichletUpdate_intCast_zero]; ring
  · intro i hi₀ hi₁
    have h1 : (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ ((1 : ℤ) : ℝ) := by ext; norm_num
    rw [h1, initWalkerProfile_intCast_const n _ _ 1 hi₀ hi₁, mul_one]
  · intro M hM u_bdry h htraj
    have hn_real : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine trajectory_stability_of_box_bounds hM (by omega) ⟨by norm_num, by norm_num⟩
      (by norm_num) (u_lo := 1) (u_hi := 10) (σ_hi := 1 / 10) (by norm_num)
      (fun j hj ↦ ?_) (by nlinarith)
    obtain ⟨hu₁, hu₂, hh₁, hh₂⟩ := htraj j hj
    exact ⟨hu₁, hu₂, by linarith, by linarith⟩

/-- Inflow Robin simulation benchmark (`Bi = 5000`, `H = 5 / 2`, `b_val = 10`, `mref = 1 / 2`,
`A₀ = 2500`, `σ h = h / 20`, `h₀ = 1 / 1000`, `Δτ = 25 / 10 ^ 9`, `Δz = √(2 * Δτ)`, `100 ≤ n`):
establishes at least `4` initial interior cells, strictly positive inflow walker counts
`0 < robinBoundaryWalkers ...` for all `0 ≤ U₁`, and strict reaction-probability and sub-cell step
bounds across every bounded trajectory with `1 ≤ u_bdry j ≤ 8` and `0 < h j ≤ 1`. -/
theorem robinSimulation_benchmark_valid {n : ℕ} (hn : 100 ≤ n) :
    let Bi : ℝ := 5000; let H : ℝ := 5 / 2; let b_val : ℝ := 10
    let mref : ℝ := 1 / 2; let A₀ : ℝ := 2500; let σ : ℝ → ℝ := fun h ↦ h / 20
    let h₀ : ℝ := 1 / 1000; let Δτ : ℝ := 25 / 10 ^ 9; let Δz : ℝ := Real.sqrt (2 * Δτ)
    4 ≤ boundaryNatIndex Δz h₀ ∧
      (∀ U₁ : ℝ, 0 ≤ U₁ → 0 < robinBoundaryWalkers n Δz Bi H mref b_val U₁) ∧
      (∀ {M : ℕ} (_ : 0 < M) {u_bdry h : ℕ → ℝ},
        (∀ j < M, 1 ≤ u_bdry j ∧ u_bdry j ≤ 8 ∧ 0 < h j ∧ h j ≤ 1) →
        ∀ j < M,
          (0 < reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) ∧
            reactionProb Δτ A₀ mref σ n (u_bdry j) (h j) ≤ 1) ∧
          (0 < walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) ∧
            walkerBoundaryIncrement Δτ A₀ mref σ n (u_bdry j) (h j) < Δz)) := by
  dsimp only
  have hn_real : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · rw [boundaryNatIndex_def]
    have hΔz_pos : 0 < Real.sqrt (2 * (25 / 10 ^ 9 : ℝ)) := by positivity
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hΔz_pos]
    have hle : Real.sqrt (2 * (25 / 10 ^ 9 : ℝ)) ≤ 1 / 4000 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  · intro U₁ hU₁
    rw [robinBoundaryWalkers_def, round_eq, unroundedRobinWalkers_def]
    have hΔz_lo : 1 / 5000 ≤ Real.sqrt (2 * (25 / 10 ^ 9 : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hΔz_hi : Real.sqrt (2 * (25 / 10 ^ 9 : ℝ)) ≤ 1 / 4000 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hdenom_pos : 0 < 1 + Real.sqrt (2 * (25 / 10 ^ 9 : ℝ)) * 5000 * (5 / 2) := by positivity
    have hquot_ge_one :
        1 ≤ ((n : ℝ) * Real.sqrt (2 * (25 / 10 ^ 9 : ℝ)) * 5000 * (10 / (1 / 2)) + U₁) /
          (1 + Real.sqrt (2 * (25 / 10 ^ 9 : ℝ)) * 5000 * (5 / 2)) := by
      rw [one_le_div hdenom_pos]; nlinarith
    exact lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (Int.le_floor.mpr (by push_cast; linarith))
  · intro M hM u_bdry h htraj
    refine trajectory_stability_of_box_bounds hM (by omega) ⟨by norm_num, by norm_num⟩
      (by norm_num) (u_lo := 1) (u_hi := 8) (σ_hi := 1 / 10) (by norm_num)
      (fun j hj ↦ ?_) (by nlinarith)
    obtain ⟨hu₁, hu₂, hh₁, hh₂⟩ := htraj j hj
    exact ⟨hu₁, hu₂, by linarith, by linarith⟩

/-- EPDM rubber laboratory penetration benchmark (`D = 1 / 100`, `β = 564 / 1000`, `a₀ = 50`,
`s₀ = 1 / 100`, `σ_dim s = (1 / 2) * s`, `m₀_val = 1 / 2`, `H = 5 / 2`, `Tf = 31`, `xref = 10`,
`mref = 1 / 2`, `Δτ = 5 / 10 ^ 8`, `500 ≤ n`): verifies exact dimensionless numbers
`Bi = 564` (`10 ^ 2 ≤ Bi < 10 ^ 3`), `A₀ = 25000` (`10 ^ 4 ≤ A₀ < 10 ^ 5`), `T = 31 / 10000`,
dimensionless step `Δτ = 5 / 10 ^ 8` from `Δt = 1 / 2000` min, snapshot time `T(3) = 3 / 10000`,
`h₀ = 1 / 1000`, `u₀ = 1`, at least `3` initial interior cells, strictly positive Robin inflow
walker counts for `0 ≤ U₁`, and strict reaction-probability and sub-cell step stability for
`σ_rescaled ζ = σ_dim (ζ * xref)` across trajectories with `1 ≤ u_bdry j ≤ 8` and
`0 < h j ≤ 1 / 20`. -/
theorem epdmLaboratory_benchmark_valid {n : ℕ} (hn : 500 ≤ n) :
    let D : ℝ := 1 / 100; let β : ℝ := 564 / 1000; let a₀ : ℝ := 50; let s₀ : ℝ := 1 / 100
    let σ_dim : ℝ → ℝ := fun s ↦ (1 / 2) * s; let m₀_val : ℝ := 1 / 2; let H : ℝ := 5 / 2
    let Tf : ℝ := 31; let xref : ℝ := 10; let mref : ℝ := 1 / 2; let Δτ : ℝ := 5 / 10 ^ 8
    let σ_rescaled : ℝ → ℝ := fun ζ ↦ σ_dim (ζ * xref)
    biotNumber β xref D = 564 ∧
      ((10 : ℝ) ^ 2 ≤ biotNumber β xref D ∧ biotNumber β xref D < 10 ^ 3) ∧
      thieleModulus xref mref a₀ D = 25000 ∧
      ((10 : ℝ) ^ 4 ≤ thieleModulus xref mref a₀ D ∧ thieleModulus xref mref a₀ D < 10 ^ 5) ∧
      dimensionlessTime Tf D xref = 31 / 10000 ∧
      dimensionlessTime (1 / 2000) D xref = 5 / 10 ^ 8 ∧
      dimensionlessTime 3 D xref = 3 / 10000 ∧
      s₀ / xref = 1 / 1000 ∧
      m₀_val / mref = 1 ∧
      3 ≤ boundaryNatIndex (Real.sqrt (2 * Δτ)) (s₀ / xref) ∧
      (∀ U₁ : ℝ, 0 ≤ U₁ →
        0 < robinBoundaryWalkers n (Real.sqrt (2 * Δτ)) (biotNumber β xref D) H mref 10 U₁) ∧
      (∀ {M : ℕ} (_ : 0 < M) {u_bdry h : ℕ → ℝ},
        (∀ j < M, 1 ≤ u_bdry j ∧ u_bdry j ≤ 8 ∧ 0 < h j ∧ h j ≤ 1 / 20) →
        ∀ j < M,
          (0 < reactionProb Δτ (thieleModulus xref mref a₀ D) mref σ_rescaled n (u_bdry j) (h j) ∧
            reactionProb Δτ (thieleModulus xref mref a₀ D) mref σ_rescaled n (u_bdry j) (h j) ≤
              1) ∧
          (0 < walkerBoundaryIncrement Δτ (thieleModulus xref mref a₀ D) mref σ_rescaled n
              (u_bdry j) (h j) ∧
            walkerBoundaryIncrement Δτ (thieleModulus xref mref a₀ D) mref σ_rescaled n
              (u_bdry j) (h j) < Real.sqrt (2 * Δτ))) := by
  dsimp only
  have hn_real : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hBi : biotNumber (564 / 1000) 10 (1 / 100) = 564 := by rw [biotNumber_def]; norm_num
  have hA₀ : thieleModulus 10 (1 / 2) 50 (1 / 100) = 25000 := by rw [thieleModulus_def]; norm_num
  have hT : dimensionlessTime 31 (1 / 100) 10 = 31 / 10000 := by
    rw [dimensionlessTime_def]; norm_num
  have hΔτ : dimensionlessTime (1 / 2000) (1 / 100) 10 = 5 / 10 ^ 8 := by
    rw [dimensionlessTime_def]; norm_num
  have hT₃ : dimensionlessTime 3 (1 / 100) 10 = 3 / 10000 := by
    rw [dimensionlessTime_def]; norm_num
  refine ⟨hBi, by rw [hBi]; norm_num, hA₀, by rw [hA₀]; norm_num, hT, hΔτ, hT₃, by norm_num,
    by norm_num, ?_, ?_, ?_⟩
  · rw [boundaryNatIndex_def]
    have hΔz_pos : 0 < Real.sqrt (2 * (5 / 10 ^ 8 : ℝ)) := by positivity
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hΔz_pos]
    have hle : Real.sqrt (2 * (5 / 10 ^ 8 : ℝ)) ≤ 1 / 3000 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  · intro U₁ hU₁
    rw [hBi, robinBoundaryWalkers_def, round_eq, unroundedRobinWalkers_def]
    have hΔz_lo : 1 / 4000 ≤ Real.sqrt (2 * (5 / 10 ^ 8 : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hΔz_hi : Real.sqrt (2 * (5 / 10 ^ 8 : ℝ)) ≤ 1 / 3000 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hdenom_pos : 0 < 1 + Real.sqrt (2 * (5 / 10 ^ 8 : ℝ)) * 564 * (5 / 2) := by positivity
    have hquot_ge_one :
        1 ≤ ((n : ℝ) * Real.sqrt (2 * (5 / 10 ^ 8 : ℝ)) * 564 * (10 / (1 / 2)) + U₁) /
          (1 + Real.sqrt (2 * (5 / 10 ^ 8 : ℝ)) * 564 * (5 / 2)) := by
      rw [one_le_div hdenom_pos]; nlinarith
    exact lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (Int.le_floor.mpr (by push_cast; linarith))
  · intro M hM u_bdry h htraj
    rw [hA₀]
    refine trajectory_stability_of_box_bounds hM (by omega) ⟨by norm_num, by norm_num⟩
      (by norm_num) (u_lo := 1) (u_hi := 8) (σ_hi := 1 / 2) (by norm_num)
      (fun j hj ↦ ?_) (by nlinarith)
    obtain ⟨hu₁, hu₂, hh₁, hh₂⟩ := htraj j hj
    exact ⟨hu₁, hu₂, by linarith, by linarith⟩

/-- Zero-stress (`σ = 0`) analytical traveling-front existence witness on the EPDM laboratory
parameter set (`D = 1 / 100`, `β = 564 / 1000`, `a₀ = 50`, `s₀ = 1 / 100`, `H = 5 / 2`, `Tf = 31`,
`ℓ = 10`): exhibits boundary/initial data `(b, m₀)` and a smooth classical solution `(m, s)` of
`IsDimensionalStefanSolution` on a nonempty domain `noncylindricalDomain s Tf`. -/
theorem isDimensionalStefanSolution_epdmParams_zeroStress_witness :
    let D : ℝ := 1 / 100; let β : ℝ := 564 / 1000; let a₀ : ℝ := 50; let s₀ : ℝ := 1 / 100
    let H : ℝ := 5 / 2; let Tf : ℝ := 31
    ∃ (b m₀ : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      (Tf / 2, s₀ / 2) ∈ noncylindricalDomain s Tf ∧
        IsDimensionalStefanSolution D a₀ β H Tf s₀ 10 b (fun _ ↦ 0) m₀ m s := by
  dsimp only
  have hT : dimensionlessTime 31 (1 / 100) 10 = 31 / 10000 := by
    rw [dimensionlessTime_def]; norm_num
  have hℓ : (1 / 100 : ℝ) / 10 + 1 * dimensionlessTime 31 (1 / 100) 10 < 10 / 10 := by
    rw [hT]; norm_num
  have hw := isDimensionalStefanSolution_recover_travelingFront
    (H := 5 / 2) (σ₀ := 0) (c := 1) (ℓ := 10)
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (0 : ℝ) < 50)
    (by norm_num : (0 : ℝ) < 564 / 1000) (by norm_num : (0 : ℝ) < 31)
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1) hℓ
  exact ⟨_, _, _, _, hw.1, hw.2⟩

end SimulationBenchmarks

end Papers.arxiv_2305_08520
