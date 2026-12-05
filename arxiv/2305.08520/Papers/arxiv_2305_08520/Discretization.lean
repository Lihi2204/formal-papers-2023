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

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic

import Mathlib.Tactic.Positivity

/-!
# Space-Time Grids, Random Walk Balance Laws, and Moving-Boundary Discretization

This module formalizes the deterministic and probabilistic discretization primitives of
Surendra Nepal, Magnus Ögren, Yosief Wondmagegne, and Adrian Muntean,
*Random walks and moving boundaries: Estimating the penetration of diffusants into dense rubbers*
(`arXiv:2305.08520v1`), Sections 3, 3.1, 3.2, and 3.3:

1. **Uniform space-time grids**: spatial lattice nodes `spaceNode Δz i = i * Δz` (`i : ℤ`) and
   temporal nodes `timeNode Δτ j = j * Δτ` (`j : ℕ`), mesh spacing identities, strict monotonicity,
   and endpoint partition relations `N * Δz = L` and `M * Δτ = T`.
2. **Symmetric random walk `PMF`, `TauCeti.Probability.integerWalk` bridge, and diffusive scaling**:
   the fair nearest-neighbor step law `symmetricStepPMF : PMF ℤ` supported on `{-1, 1}`, its zero
   first moment, unit second moment, lattice occupancy pushforward, exact pushforward identification
   with `TauCeti.Probability.integerWalk` and its `M`-step binomial law from `z = 0`, together
   with the discrete walker balance operator `walkerBalanceStep`, effective discrete diffusivity
   `discreteDiffusivity`, exact equivalence with the forward-time centered-space (FTCS) diffusion
   stencil, mass conservation on summable profiles, discrete two-sided maximum principle, and
   unit-diffusivity scaling `Δz = √(2 Δτ)`.
3. **Moving-boundary floor index**: integer and natural cell indices `boundaryIndex` and
   `boundaryNatIndex`, sub-cell localization `0 ≤ hj - z_{k_j} < Δz`, uniqueness characterization,
   monotonicity, node-crossing criterion, and non-negative `ℕ`/`ℤ` index agreement.
4. **Initial walker scaling and fixed-boundary discretizations**: nearest-integer rounding
   via Mathlib's `round` (with monotonicity, `-1 / 2 ≤ x` non-negativity, and `1 / (2 n)` scaling
   error), concentration-to-walker scaling `scaledWalkers` / `recoverFromWalkers`, the two-step
   Söderholm non-homogeneous Dirichlet update (`soderholmAbsorb`, `soderholmDirichletUpdate`), and
   the forward-difference inflow Robin update (`unroundedRobinWalkers`, `robinBoundaryWalkers`).
5. **Explicit Euler moving-boundary step**: per-walker front displacement
   `walkerBoundaryIncrement`, cumulative walker displacement `totalBoundaryIncrement`, and explicit
   Euler front update `eulerBoundaryStep`, including sequential push additivity and exact recovery
   of the continuum explicit Euler step when `N_j = n`.

## Main declarations

* `Papers.arxiv_2305_08520.spaceNode`, `Papers.arxiv_2305_08520.timeNode`: uniform spatial and
  temporal mesh node maps.
* `Papers.arxiv_2305_08520.symmetricStepPMF`: fair `±1` step probability mass function on `ℤ`.
* `Papers.arxiv_2305_08520.symmetricStepPMF_map_add_eq_integerWalk`,
  `Papers.arxiv_2305_08520.freeDomainWalk_m_moves_prob`,
  `Papers.arxiv_2305_08520.freeDomainWalk_m_moves_prob_eq_zero`: bridge between `symmetricStepPMF`
  and `TauCeti.Probability.integerWalk`, plus the `M`-move free-domain transition law from `0`.
* `Papers.arxiv_2305_08520.walkerBalanceStep`, `Papers.arxiv_2305_08520.discreteDiffusivity`:
  discrete random walk balance operator and effective diffusion coefficient `(P / Δτ) * Δz ^ 2`.
* `Papers.arxiv_2305_08520.walkerBalance_iff_ftcsDiffusion`: algebraic equivalence between the
  discrete walker balance law and the FTCS finite-difference diffusion equation.
* `Papers.arxiv_2305_08520.tsum_walkerBalanceStep`,
  `Papers.arxiv_2305_08520.walkerBalanceStep_bounds`: discrete mass conservation and two-sided
  maximum principle for `0 ≤ P ≤ 1 / 2`.
* `Papers.arxiv_2305_08520.discreteDiffusivity_half_eq_one_iff`: diffusive mesh scaling
  `Δz = √(2 Δτ)` for `P = 1 / 2` and unit dimensionless diffusivity.
* `Papers.arxiv_2305_08520.boundaryIndex`, `Papers.arxiv_2305_08520.boundaryNatIndex`,
  `Papers.arxiv_2305_08520.eq_boundaryIndex_iff`,
  `Papers.arxiv_2305_08520.spaceNode_boundaryIndex_succ_le_iff`: floor-index localization and
  node-crossing characterization for the moving front.
* `Papers.arxiv_2305_08520.scaledWalkers`, `Papers.arxiv_2305_08520.recoverFromWalkers`,
  `Papers.arxiv_2305_08520.abs_recoverFromWalkers_round_scaledWalkers_sub_le`: `n`-walker scaling
  and `1 / (2 n)` rounding error via `round`.
* `Papers.arxiv_2305_08520.soderholmAbsorb`, `Papers.arxiv_2305_08520.soderholmDirichletUpdate`:
  two-step Söderholm non-homogeneous Dirichlet boundary update at `z = 0`.
* `Papers.arxiv_2305_08520.unroundedRobinWalkers`,
  `Papers.arxiv_2305_08520.robinBoundaryWalkers`,
  `Papers.arxiv_2305_08520.robinForwardDiff_iff_eq_unroundedRobinWalkers`: forward-difference
  inflow Robin boundary update and rounding accuracy at `z = 0`.
* `Papers.arxiv_2305_08520.walkerBoundaryIncrement`,
  `Papers.arxiv_2305_08520.totalBoundaryIncrement`, `Papers.arxiv_2305_08520.eulerBoundaryStep`,
  `Papers.arxiv_2305_08520.eulerBoundaryStep_self_eq_explicitEuler`: explicit Euler
  moving-boundary update driven by adsorbing walkers.

## Source correspondence

`Random_walk_method.tex` (`arXiv:2305.08520v1`):
* Section 3 (`\label{rwm}`, lines 135–140) and Algorithm 1 (`\label{alg:cap}`, lines 387–389):
  `Papers.arxiv_2305_08520.spaceNode`, `Papers.arxiv_2305_08520.timeNode`,
  `Papers.arxiv_2305_08520.spaceNode_natCast_eq_L`, `Papers.arxiv_2305_08520.timeNode_eq_T`.
* Section 3 (`\label{rwm}`, lines 141–162):
  `Papers.arxiv_2305_08520.symmetricStepPMF`,
  `Papers.arxiv_2305_08520.symmetricStepPMF_mean_eq_zero`,
  `Papers.arxiv_2305_08520.symmetricStepPMF_secondMoment_eq_one`,
  `Papers.arxiv_2305_08520.symmetricStepPMF_expected_occupancy`,
  `Papers.arxiv_2305_08520.symmetricStepPMF_map_add_eq_integerWalk`,
  `Papers.arxiv_2305_08520.freeDomainWalk_m_moves_prob`,
  `Papers.arxiv_2305_08520.freeDomainWalk_m_moves_prob_eq_zero`,
  `Papers.arxiv_2305_08520.walkerBalanceStep`, `Papers.arxiv_2305_08520.discreteDiffusivity`,
  `Papers.arxiv_2305_08520.walkerBalance_iff_ftcsDiffusion`,
  `Papers.arxiv_2305_08520.tsum_walkerBalanceStep`,
  `Papers.arxiv_2305_08520.walkerBalanceStep_bounds`,
  `Papers.arxiv_2305_08520.discreteDiffusivity_half_eq_one_iff`,
  `Papers.arxiv_2305_08520.discreteDiffusivity_half_eq_one_iff_sq`.
* Section 3 (`\label{index}`, lines 165–178) and Section 3.3 (lines 223–227):
  `Papers.arxiv_2305_08520.boundaryIndex`, `Papers.arxiv_2305_08520.boundaryNatIndex`,
  `Papers.arxiv_2305_08520.spaceNode_boundaryIndex_le`,
  `Papers.arxiv_2305_08520.lt_spaceNode_boundaryIndex_succ`,
  `Papers.arxiv_2305_08520.sub_spaceNode_boundaryIndex_bounds`,
  `Papers.arxiv_2305_08520.eq_boundaryIndex_iff`,
  `Papers.arxiv_2305_08520.spaceNode_boundaryIndex_succ_le_iff`,
  `Papers.arxiv_2305_08520.natCast_boundaryNatIndex`.
* Section 3.1 (`\label{ic}`, lines 180–183) and Section 3.2 (`\label{fixedbc}`,
  lines 184–204): `round` (from `Mathlib.Algebra.Order.Round`),
  `Papers.arxiv_2305_08520.round_nonneg_of_neg_half_le`,
  `Papers.arxiv_2305_08520.round_mono`,
  `Papers.arxiv_2305_08520.scaledWalkers`,
  `Papers.arxiv_2305_08520.recoverFromWalkers`,
  `Papers.arxiv_2305_08520.abs_recoverFromWalkers_round_scaledWalkers_sub_le`,
  `Papers.arxiv_2305_08520.round_scaledWalkers_intCast`,
  `Papers.arxiv_2305_08520.soderholmAbsorb`, `Papers.arxiv_2305_08520.soderholmDirichletUpdate`,
  `Papers.arxiv_2305_08520.unroundedRobinWalkers`,
  `Papers.arxiv_2305_08520.robinBoundaryWalkers`,
  `Papers.arxiv_2305_08520.robinForwardDiff_iff_eq_unroundedRobinWalkers`,
  `Papers.arxiv_2305_08520.abs_recoverFromWalkers_robinBoundaryWalkers_sub_le`.
  Note that `\label{4a28}` writes `m_0` in place of the reference concentration `m_{ref}` from
  `\label{4a18}` (the two constants coincide in Table 2) and overloads `u(τ_j, z_i)` for the
  `n`-scaled walker count `U_i`; `unroundedRobinWalkers` takes a general reference scalar `mref`
  and explicit walker count `U₁`.
* Section 3.3 (`\label{ode_discrete}`, lines 205–227):
  `Papers.arxiv_2305_08520.walkerBoundaryIncrement`,
  `Papers.arxiv_2305_08520.totalBoundaryIncrement`,
  `Papers.arxiv_2305_08520.eulerBoundaryStep`,
  `Papers.arxiv_2305_08520.eulerBoundaryStep_add_totalBoundaryIncrement`,
  `Papers.arxiv_2305_08520.eulerBoundaryStep_self_eq_explicitEuler`.

## Formalization notes

* **Left Robin boundary scaling constant (`\label{4a28}`, lines 195 and 201)**: the discretized
  inflow Robin formula writes `b(τ_j) / m_0` in place of the dimensionless ratio `b(τ_j) / m_{ref}`
  from `\label{4a18}`. Although `m_0` and `m_{ref}` coincide at `0.5` in the reference parameter
  sets of Sections 4.1–4.3, they play distinct roles whenever `m_0 ≠ m_{ref}`;
  `unroundedRobinWalkers` and `robinBoundaryWalkers` take `mref` explicitly (see
  `MovingBoundaryReaction` and `README.md`).
-/

public section

namespace Papers.arxiv_2305_08520

/-! ### Uniform Space-Time Grids -/

section Grids

/-- Uniform spatial grid node `z_i = i * Δz` indexed over `i : ℤ` with mesh size `Δz`. -/
noncomputable def spaceNode (Δz : ℝ) (i : ℤ) : ℝ := (i : ℝ) * Δz

/-- Definitional expansion of `Papers.arxiv_2305_08520.spaceNode`. -/
theorem spaceNode_def (Δz : ℝ) (i : ℤ) : spaceNode Δz i = (i : ℝ) * Δz := by
  unfold spaceNode; rfl

@[simp, grind =]
theorem spaceNode_zero (Δz : ℝ) : spaceNode Δz 0 = 0 := by simp [spaceNode]

@[simp, grind =]
theorem spaceNode_one (Δz : ℝ) : spaceNode Δz 1 = Δz := by simp [spaceNode]

@[simp, grind =]
theorem spaceNode_neg (Δz : ℝ) (i : ℤ) : spaceNode Δz (-i) = -spaceNode Δz i := by simp [spaceNode]

/-- Additivity of `spaceNode` in the integer lattice index. -/
theorem spaceNode_add (Δz : ℝ) (i k : ℤ) :
    spaceNode Δz (i + k) = spaceNode Δz i + spaceNode Δz k := by
  simp [spaceNode, add_mul]

/-- Subtractivity of `spaceNode` in the integer lattice index. -/
theorem spaceNode_sub (Δz : ℝ) (i k : ℤ) :
    spaceNode Δz (i - k) = spaceNode Δz i - spaceNode Δz k := by
  simp [spaceNode, sub_mul]

/-- Right-neighbor shift formula `z_{i+1} = z_i + Δz`. -/
theorem spaceNode_succ (Δz : ℝ) (i : ℤ) : spaceNode Δz (i + 1) = spaceNode Δz i + Δz := by
  simp [spaceNode, add_mul]

/-- Left-neighbor shift formula `z_{i-1} = z_i - Δz`. -/
theorem spaceNode_pred (Δz : ℝ) (i : ℤ) : spaceNode Δz (i - 1) = spaceNode Δz i - Δz := by
  simp [spaceNode, sub_mul]

/-- Uniform spatial step relation `z_{i+1} - z_i = Δz`. -/
@[simp, grind =]
theorem spaceNode_succ_sub (Δz : ℝ) (i : ℤ) : spaceNode Δz (i + 1) - spaceNode Δz i = Δz := by
  rw [spaceNode_succ]
  ring

/-- Monotonicity of `spaceNode Δz` for non-negative mesh size `0 ≤ Δz`. -/
theorem spaceNode_mono {Δz : ℝ} (hΔz : 0 ≤ Δz) : Monotone (spaceNode Δz) :=
  fun _ _ hik ↦ mul_le_mul_of_nonneg_right (Int.cast_le.mpr hik) hΔz

/-- Strict monotonicity of `spaceNode Δz` for positive mesh size `0 < Δz`. -/
theorem spaceNode_strictMono {Δz : ℝ} (hΔz : 0 < Δz) : StrictMono (spaceNode Δz) :=
  fun _ _ hik ↦ mul_lt_mul_of_pos_right (Int.cast_lt.mpr hik) hΔz

/-- Order-embedding inequality characterization of `spaceNode Δz` for `0 < Δz`. -/
theorem spaceNode_le_spaceNode_iff {Δz : ℝ} (hΔz : 0 < Δz) {i k : ℤ} :
    spaceNode Δz i ≤ spaceNode Δz k ↔ i ≤ k :=
  (spaceNode_strictMono hΔz).le_iff_le

/-- Strict order-embedding characterization of `spaceNode Δz` for `0 < Δz`. -/
theorem spaceNode_lt_spaceNode_iff {Δz : ℝ} (hΔz : 0 < Δz) {i k : ℤ} :
    spaceNode Δz i < spaceNode Δz k ↔ i < k :=
  (spaceNode_strictMono hΔz).lt_iff_lt

/-- If `N` spatial subintervals of length `Δz` partition `[0, L]`, then `z_N = L`. -/
theorem spaceNode_natCast_eq_L {Δz L : ℝ} {N : ℕ} (hL : (N : ℝ) * Δz = L) :
    spaceNode Δz (N : ℤ) = L := by
  simpa [spaceNode] using hL

/-- Uniform temporal grid node `τ_j = j * Δτ` indexed over `j : ℕ` with time step `Δτ`. -/
noncomputable def timeNode (Δτ : ℝ) (j : ℕ) : ℝ := (j : ℝ) * Δτ

/-- Definitional expansion of `Papers.arxiv_2305_08520.timeNode`. -/
theorem timeNode_def (Δτ : ℝ) (j : ℕ) : timeNode Δτ j = (j : ℝ) * Δτ := by
  unfold timeNode; rfl

@[simp, grind =]
theorem timeNode_zero (Δτ : ℝ) : timeNode Δτ 0 = 0 := by simp [timeNode]

@[simp, grind =]
theorem timeNode_one (Δτ : ℝ) : timeNode Δτ 1 = Δτ := by simp [timeNode]

/-- Forward time-step shift formula `τ_{j+1} = τ_j + Δτ`. -/
theorem timeNode_succ (Δτ : ℝ) (j : ℕ) : timeNode Δτ (j + 1) = timeNode Δτ j + Δτ := by
  simp [timeNode, add_mul]

/-- Uniform temporal step relation `τ_{j+1} - τ_j = Δτ`. -/
@[simp, grind =]
theorem timeNode_succ_sub (Δτ : ℝ) (j : ℕ) : timeNode Δτ (j + 1) - timeNode Δτ j = Δτ := by
  rw [timeNode_succ]
  ring

/-- Non-negativity of `timeNode Δτ j` for `0 ≤ Δτ`. -/
theorem timeNode_nonneg {Δτ : ℝ} (hΔτ : 0 ≤ Δτ) (j : ℕ) : 0 ≤ timeNode Δτ j :=
  mul_nonneg (Nat.cast_nonneg j) hΔτ

/-- Monotonicity of `timeNode Δτ` for non-negative time step `0 ≤ Δτ`. -/
theorem timeNode_mono {Δτ : ℝ} (hΔτ : 0 ≤ Δτ) : Monotone (timeNode Δτ) :=
  fun _ _ hjk ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hΔτ

/-- Strict monotonicity of `timeNode Δτ` for positive time step `0 < Δτ`. -/
theorem timeNode_strictMono {Δτ : ℝ} (hΔτ : 0 < Δτ) : StrictMono (timeNode Δτ) :=
  fun _ _ hjk ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) hΔτ

/-- If `M` uniform time steps of size `Δτ` partition `[0, T]`, then `τ_M = T`. -/
theorem timeNode_eq_T {Δτ T : ℝ} {M : ℕ} (hT : (M : ℝ) * Δτ = T) : timeNode Δτ M = T := by
  simpa [timeNode] using hT

end Grids

/-! ### Symmetric Random Walk `PMF`, Balance Equation, and Diffusive Scaling -/

section SymmetricWalk

/-- Symmetric nearest-neighbor random walk step law on `ℤ` assigning probability `1 / 2` to `-1`
and `1`, and `0` to all other integers. -/
noncomputable def symmetricStepPMF : PMF ℤ :=
  ⟨fun p ↦ if p = -1 ∨ p = 1 then (1 / 2 : ENNReal) else 0, by
    have hsum :
        ∑ p ∈ ({-1, 1} : Finset ℤ),
          (if p = -1 ∨ p = 1 then (1 / 2 : ENNReal) else 0) = 1 := by
      rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1), ite_eq_left (Or.inl rfl),
        ite_eq_left (Or.inr rfl)]
      exact ENNReal.add_halves 1
    have hfin :
        HasSum (fun p : ℤ ↦ if p = -1 ∨ p = 1 then (1 / 2 : ENNReal) else 0)
          (∑ p ∈ ({-1, 1} : Finset ℤ),
            (if p = -1 ∨ p = 1 then (1 / 2 : ENNReal) else 0)) := by
      refine hasSum_sum_of_ne_finset_zero fun p hp ↦ ?_
      have h_neg : p ≠ -1 := fun h ↦ hp (by simp [h])
      have h_one : p ≠ 1 := fun h ↦ hp (by simp [h])
      simp [h_neg, h_one]
    rwa [hsum] at hfin⟩

/-- Pointwise evaluation formula for `Papers.arxiv_2305_08520.symmetricStepPMF`. -/
theorem symmetricStepPMF_def (p : ℤ) :
    symmetricStepPMF p = if p = -1 ∨ p = 1 then (1 / 2 : ENNReal) else 0 := by
  unfold symmetricStepPMF; rfl

@[simp, grind =]
theorem symmetricStepPMF_apply_one : symmetricStepPMF 1 = (1 / 2 : ENNReal) := by
  simp [symmetricStepPMF_def]

@[simp, grind =]
theorem symmetricStepPMF_apply_neg_one : symmetricStepPMF (-1) = (1 / 2 : ENNReal) := by
  simp [symmetricStepPMF_def]

@[simp, grind =]
theorem symmetricStepPMF_apply_zero : symmetricStepPMF 0 = 0 := by simp [symmetricStepPMF_def]

/-- `symmetricStepPMF` assigns zero mass to every integer distinct from `-1` and `1`. -/
theorem symmetricStepPMF_apply_of_ne {p : ℤ} (h_neg : p ≠ -1) (h_one : p ≠ 1) :
    symmetricStepPMF p = 0 := by
  simp [symmetricStepPMF_def, h_neg, h_one]

/-- The support of `symmetricStepPMF` is `{ -1, 1 }`. -/
@[simp, grind =]
theorem support_symmetricStepPMF : symmetricStepPMF.support = {-1, 1} := by
  ext p
  simp only [PMF.mem_support_iff, symmetricStepPMF_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  split_ifs with h <;> simp [h]

/-- Real-valued probability weight `(symmetricStepPMF 1).toReal` equals `1 / 2`. -/
theorem toReal_symmetricStepPMF_one : (symmetricStepPMF 1).toReal = 1 / 2 := by simp

/-- Real-valued probability weight `(symmetricStepPMF (-1)).toReal` equals `1 / 2`. -/
theorem toReal_symmetricStepPMF_neg_one : (symmetricStepPMF (-1)).toReal = 1 / 2 := by simp

/-- Real-valued probability weight `(symmetricStepPMF p).toReal` vanishes outside `{-1, 1}`. -/
theorem toReal_symmetricStepPMF_of_ne {p : ℤ} (h_neg : p ≠ -1) (h_one : p ≠ 1) :
    (symmetricStepPMF p).toReal = 0 := by
  simp [symmetricStepPMF_apply_of_ne h_neg h_one]

/-- Expectation of any function `f : ℤ → ℝ` under `symmetricStepPMF` reduces to the two-point
average `(1 / 2) * f (-1) + (1 / 2) * f 1`. -/
theorem tsum_symmetricStepPMF_mul (f : ℤ → ℝ) :
    (∑' p : ℤ, (symmetricStepPMF p).toReal * f p) =
      (1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1 := by
  rw [tsum_eq_sum (s := ({-1, 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
    simp
  · intro p hp
    have h_neg : p ≠ -1 := fun h ↦ hp (by simp [h])
    have h_one : p ≠ 1 := fun h ↦ hp (by simp [h])
    simp [symmetricStepPMF_apply_of_ne h_neg h_one]

/-- The symmetric step distribution `symmetricStepPMF` has mean `0`. -/
@[simp]
theorem symmetricStepPMF_mean_eq_zero :
    (∑' p : ℤ, (symmetricStepPMF p).toReal * (p : ℝ)) = 0 := by
  rw [tsum_symmetricStepPMF_mul]
  norm_num

/-- The symmetric step distribution `symmetricStepPMF` has second moment (variance) equal to `1`. -/
@[simp]
theorem symmetricStepPMF_secondMoment_eq_one :
    (∑' p : ℤ, (symmetricStepPMF p).toReal * (p : ℝ) ^ 2) = 1 := by
  rw [tsum_symmetricStepPMF_mul]
  norm_num

/-- Expected lattice occupancy at node `i` after one independent step drawn from
`symmetricStepPMF` equals `(1 / 2) * N (i - 1) + (1 / 2) * N (i + 1)`. -/
theorem symmetricStepPMF_expected_occupancy (N : ℤ → ℝ) (i : ℤ) :
    (∑' p : ℤ, (symmetricStepPMF p).toReal * N (i - p)) =
      (1 / 2 : ℝ) * N (i - 1) + (1 / 2 : ℝ) * N (i + 1) := by
  rw [tsum_symmetricStepPMF_mul, sub_neg_eq_add]
  ring

/-- Pushing forward the step distribution `symmetricStepPMF` by translation `p ↦ x + p`
produces row `x` of `TauCeti`'s canonical 1D nearest-neighbor integer walk
`TauCeti.Probability.integerWalk ⟨1 / 2, _⟩`. -/
theorem symmetricStepPMF_map_add_eq_integerWalk (x : ℤ) :
    symmetricStepPMF.toMeasure.map (fun p ↦ x + p) =
      TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num⟩ x := by
  rw [MeasureTheory.Measure.ext_iff_singleton]
  intro y
  rw [MeasureTheory.Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  have hpre : (fun p : ℤ ↦ x + p) ⁻¹' {y} = {y - x} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [hpre, PMF.toMeasure_apply_singleton symmetricStepPMF (y - x) (MeasurableSet.of_discrete)]
  rcases eq_or_ne y (x + 1) with rfl | hy1
  · have hy_sub : (x + 1) - x = 1 := by omega
    rw [hy_sub, symmetricStepPMF_apply_one, TauCeti.Probability.integerWalk_apply_add_one]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  · rcases eq_or_ne y (x - 1) with rfl | hy2
    · have hy_sub : (x - 1) - x = -1 := by omega
      rw [hy_sub, symmetricStepPMF_apply_neg_one, TauCeti.Probability.integerWalk_apply_sub_one]
      rw [show (1 : ℝ) - ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) = 1 / 2 by norm_num,
        ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    · have hne1 : y - x ≠ -1 := by omega
      have hne2 : y - x ≠ 1 := by omega
      rw [symmetricStepPMF_apply_of_ne hne1 hne2, TauCeti.Probability.integerWalk_apply,
        ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _ (MeasurableSet.of_discrete)
          (by simpa [Set.mem_singleton_iff] using hy1.symm)
          (by simpa [Set.mem_singleton_iff] using hy2.symm)]

/-- Exact `M`-move free-domain transition weight starting from `z = z_0 = 0`: the probability of
reaching node `2 * k - M` after `M` symmetric steps with `k ≤ M` equals
`M.choose k * (1 / 2) ^ M`. -/
theorem freeDomainWalk_m_moves_prob (M k : ℕ) (hk : k ≤ M) :
    (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num⟩ ^ M) 0 {2 * (k : ℤ) - M} =
      ENNReal.ofReal ((M.choose k : ℝ) * (1 / 2 : ℝ) ^ M) := by
  have h := TauCeti.Probability.integerWalk_pow_apply_singleton
    (⟨1 / 2, by norm_num⟩ : unitInterval) M k 0
  rw [zero_add] at h
  rw [h]
  congr 1
  have hpow : (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (M - k) = (1 / 2 : ℝ) ^ M := by
    rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, ← pow_add, Nat.add_sub_of_le hk]
  calc
    (M.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (M - k)
      = (M.choose k : ℝ) * ((1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (M - k)) := by ring
    _ = (M.choose k : ℝ) * (1 / 2 : ℝ) ^ M := by rw [hpow]

/-- Any lattice site `i : ℤ` not of the form `2 * k - M` with `k ≤ M` has zero probability of
being reached in `M` symmetric steps from `z = z_0 = 0`. -/
theorem freeDomainWalk_m_moves_prob_eq_zero {M : ℕ} {i : ℤ}
    (hi : ¬ ∃ k : ℕ, k ≤ M ∧ i = 2 * (k : ℤ) - M) :
    (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num⟩ ^ M) 0 {i} = 0 := by
  refine TauCeti.Probability.integerWalk_pow_apply_singleton_eq_zero _ M 0 i ?_
  simpa only [zero_add] using hi

/-- One-step discrete walker balance operator at node `i` when a fraction `P` of walkers at each
site jumps to each nearest neighbor `i - 1` and `i + 1`. -/
noncomputable def walkerBalanceStep (P : ℝ) (N : ℤ → ℝ) (i : ℤ) : ℝ :=
  N i - P * N i - P * N i + P * N (i + 1) + P * N (i - 1)

/-- Definitional expansion of `Papers.arxiv_2305_08520.walkerBalanceStep`. -/
theorem walkerBalanceStep_def (P : ℝ) (N : ℤ → ℝ) (i : ℤ) :
    walkerBalanceStep P N i = N i - P * N i - P * N i + P * N (i + 1) + P * N (i - 1) := by
  unfold walkerBalanceStep; rfl

/-- Three-point stencil grouping `(1 - 2 P) N_i + P N_{i-1} + P N_{i+1}` of
`walkerBalanceStep`. -/
theorem walkerBalanceStep_eq_stencil (P : ℝ) (N : ℤ → ℝ) (i : ℤ) :
    walkerBalanceStep P N i = (1 - 2 * P) * N i + P * N (i - 1) + P * N (i + 1) := by
  rw [walkerBalanceStep_def]
  ring

@[simp, grind =]
theorem walkerBalanceStep_zero_prob (N : ℤ → ℝ) (i : ℤ) : walkerBalanceStep 0 N i = N i := by
  simp [walkerBalanceStep]

/-- At jump probability `P = 1 / 2`, `walkerBalanceStep` reduces to the symmetric neighbor average
`(1 / 2) * N (i - 1) + (1 / 2) * N (i + 1)`. -/
@[grind =]
theorem walkerBalanceStep_half (N : ℤ → ℝ) (i : ℤ) :
    walkerBalanceStep (1 / 2) N i = (1 / 2 : ℝ) * N (i - 1) + (1 / 2 : ℝ) * N (i + 1) := by
  rw [walkerBalanceStep_def]
  ring

@[simp]
theorem walkerBalanceStep_inv_two (N : ℤ → ℝ) (i : ℤ) :
    walkerBalanceStep 2⁻¹ N i = 2⁻¹ * N (i - 1) + 2⁻¹ * N (i + 1) := by
  rw [walkerBalanceStep_def]
  ring

/-- Expected occupancy pushforward under `symmetricStepPMF` coincides with
`walkerBalanceStep (1 / 2)`. -/
theorem symmetricStepPMF_expected_occupancy_eq_walkerBalanceStep (N : ℤ → ℝ) (i : ℤ) :
    (∑' p : ℤ, (symmetricStepPMF p).toReal * N (i - p)) = walkerBalanceStep (1 / 2) N i := by
  rw [symmetricStepPMF_expected_occupancy, walkerBalanceStep_half]

/-- Effective discrete diffusion coefficient `d = (P / Δτ) * Δz ^ 2` induced by jump probability
`P`, time step `Δτ`, and spatial mesh size `Δz`. -/
noncomputable def discreteDiffusivity (P Δτ Δz : ℝ) : ℝ := (P / Δτ) * Δz ^ 2

/-- Definitional expansion of `Papers.arxiv_2305_08520.discreteDiffusivity`. -/
theorem discreteDiffusivity_def (P Δτ Δz : ℝ) :
    discreteDiffusivity P Δτ Δz = (P / Δτ) * Δz ^ 2 := by
  unfold discreteDiffusivity; rfl

@[simp, grind =]
theorem discreteDiffusivity_zero_prob (Δτ Δz : ℝ) : discreteDiffusivity 0 Δτ Δz = 0 := by
  simp [discreteDiffusivity]

@[simp, grind =]
theorem discreteDiffusivity_zero_space (P Δτ : ℝ) : discreteDiffusivity P Δτ 0 = 0 := by
  simp [discreteDiffusivity]

/-- Positivity of `discreteDiffusivity P Δτ Δz` for positive `P`, `Δτ`, and `Δz`. -/
theorem discreteDiffusivity_pos {P Δτ Δz : ℝ} (hP : 0 < P) (hΔτ : 0 < Δτ) (hΔz : 0 < Δz) :
    0 < discreteDiffusivity P Δτ Δz := by
  rw [discreteDiffusivity_def]
  positivity

/-- For nonzero time step `Δτ` and spatial step `Δz`, the discrete walker balance update
`N_next = walkerBalanceStep P N i` is equivalent to the forward-time centered-space (FTCS)
diffusion equation with diffusivity `discreteDiffusivity P Δτ Δz`. -/
theorem walkerBalance_iff_ftcsDiffusion {P Δτ Δz N_next : ℝ} (hΔτ : Δτ ≠ 0) (hΔz : Δz ≠ 0)
    (N : ℤ → ℝ) (i : ℤ) :
    N_next = walkerBalanceStep P N i ↔
      (N_next - N i) / Δτ =
        discreteDiffusivity P Δτ Δz * ((N (i - 1) - 2 * N i + N (i + 1)) / Δz ^ 2) := by
  rw [walkerBalanceStep_def, discreteDiffusivity_def]
  have hΔz2 : Δz ^ 2 ≠ 0 := pow_ne_zero 2 hΔz
  constructor
  · intro h
    subst h
    field_simp [hΔτ, hΔz2]
    ring
  · intro h
    have h' : N_next - N i = P * (N (i - 1) - 2 * N i + N (i + 1)) := by
      field_simp [hΔτ, hΔz2] at h
      linarith
    linarith

/-- `walkerBalanceStep P N` preserves summability of lattice walker profiles on `ℤ`. -/
theorem summable_walkerBalanceStep {N : ℤ → ℝ} (hN : Summable N) (P : ℝ) :
    Summable (walkerBalanceStep P N) := by
  have h_sub : Summable (fun i : ℤ ↦ N (i - 1)) :=
    ((Equiv.subRight (1 : ℤ)).summable_iff).mpr hN
  have h_add : Summable (fun i : ℤ ↦ N (i + 1)) :=
    ((Equiv.addRight (1 : ℤ)).summable_iff).mpr hN
  have h_eq : walkerBalanceStep P N =
      fun i ↦ ((1 - 2 * P) * N i + P * N (i - 1)) + P * N (i + 1) := by
    ext i
    rw [walkerBalanceStep_eq_stencil]
  rw [h_eq]
  exact ((hN.mul_left (1 - 2 * P)).add (h_sub.mul_left P)).add (h_add.mul_left P)

/-- Total walker mass across `ℤ` is conserved by `walkerBalanceStep` on every summable profile. -/
theorem tsum_walkerBalanceStep {N : ℤ → ℝ} (hN : Summable N) (P : ℝ) :
    (∑' i : ℤ, walkerBalanceStep P N i) = ∑' i : ℤ, N i := by
  have h_sub_sum : Summable (fun i : ℤ ↦ N (i - 1)) :=
    ((Equiv.subRight (1 : ℤ)).summable_iff).mpr hN
  have h_add_sum : Summable (fun i : ℤ ↦ N (i + 1)) :=
    ((Equiv.addRight (1 : ℤ)).summable_iff).mpr hN
  have h_sub_tsum : (∑' i : ℤ, N (i - 1)) = ∑' i : ℤ, N i :=
    (Equiv.subRight (1 : ℤ)).tsum_eq N
  have h_add_tsum : (∑' i : ℤ, N (i + 1)) = ∑' i : ℤ, N i :=
    (Equiv.addRight (1 : ℤ)).tsum_eq N
  have h1 : Summable (fun i : ℤ ↦ (1 - 2 * P) * N i) := hN.mul_left (1 - 2 * P)
  have h2 : Summable (fun i : ℤ ↦ P * N (i - 1)) := h_sub_sum.mul_left P
  have h3 : Summable (fun i : ℤ ↦ P * N (i + 1)) := h_add_sum.mul_left P
  calc
    (∑' i : ℤ, walkerBalanceStep P N i)
      = ∑' i : ℤ, (((1 - 2 * P) * N i + P * N (i - 1)) + P * N (i + 1)) := by
          refine tsum_congr fun i ↦ ?_
          rw [walkerBalanceStep_eq_stencil]
    _ = (∑' i : ℤ, ((1 - 2 * P) * N i + P * N (i - 1))) + ∑' i : ℤ, P * N (i + 1) :=
          (h1.add h2).tsum_add h3
    _ = (∑' i : ℤ, (1 - 2 * P) * N i) + (∑' i : ℤ, P * N (i - 1)) +
          ∑' i : ℤ, P * N (i + 1) := by rw [h1.tsum_add h2]
    _ = (1 - 2 * P) * (∑' i : ℤ, N i) + P * (∑' i : ℤ, N (i - 1)) +
          P * (∑' i : ℤ, N (i + 1)) := by rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]
    _ = ∑' i : ℤ, N i := by rw [h_sub_tsum, h_add_tsum]; ring

/-- Discrete two-sided maximum principle: under the stability condition `0 ≤ P ≤ 1 / 2`,
pointwise bounds `a ≤ N k ≤ b` are preserved by `walkerBalanceStep P N`. -/
theorem walkerBalanceStep_bounds {P a b : ℝ} {N : ℤ → ℝ} (hP₀ : 0 ≤ P) (hP₁ : P ≤ 1 / 2)
    (hN : ∀ k : ℤ, a ≤ N k ∧ N k ≤ b) (i : ℤ) :
    a ≤ walkerBalanceStep P N i ∧ walkerBalanceStep P N i ≤ b := by
  rw [walkerBalanceStep_eq_stencil]
  have h_center := hN i
  have h_left := hN (i - 1)
  have h_right := hN (i + 1)
  constructor <;> nlinarith

/-- Non-negativity preservation of `walkerBalanceStep P N` when `0 ≤ P ≤ 1 / 2`. -/
theorem walkerBalanceStep_nonneg {P : ℝ} {N : ℤ → ℝ} (hP₀ : 0 ≤ P) (hP₁ : P ≤ 1 / 2)
    (hN : ∀ k : ℤ, 0 ≤ N k) (i : ℤ) :
    0 ≤ walkerBalanceStep P N i := by
  rw [walkerBalanceStep_eq_stencil]
  have h_center := hN i
  have h_left := hN (i - 1)
  have h_right := hN (i + 1)
  nlinarith

/-- Squared-step characterization of unit dimensionless diffusivity at `P = 1 / 2`: for `0 < Δτ`,
`discreteDiffusivity (1 / 2) Δτ Δz = 1` holds if and only if `Δz ^ 2 = 2 * Δτ`. -/
theorem discreteDiffusivity_half_eq_one_iff_sq {Δτ Δz : ℝ} (hΔτ : 0 < Δτ) :
    discreteDiffusivity (1 / 2) Δτ Δz = 1 ↔ Δz ^ 2 = 2 * Δτ := by
  rw [discreteDiffusivity_def]
  have hΔτ_ne : Δτ ≠ 0 := hΔτ.ne'
  constructor
  · intro h
    field_simp [hΔτ_ne] at h
    linarith
  · intro h
    rw [h]
    field_simp [hΔτ_ne]

/-- Diffusive mesh-scaling law at `P = 1 / 2`: for `0 < Δτ` and `0 < Δz`, unit discrete
diffusivity `discreteDiffusivity (1 / 2) Δτ Δz = 1` holds if and only if
`Δz = Real.sqrt (2 * Δτ)`. -/
theorem discreteDiffusivity_half_eq_one_iff {Δτ Δz : ℝ} (hΔτ : 0 < Δτ) (hΔz : 0 < Δz) :
    discreteDiffusivity (1 / 2) Δτ Δz = 1 ↔ Δz = Real.sqrt (2 * Δτ) := by
  rw [discreteDiffusivity_half_eq_one_iff_sq hΔτ]
  have h2Δτ : 0 ≤ 2 * Δτ := by linarith
  constructor
  · intro hsq
    calc
      Δz = Real.sqrt (Δz ^ 2) := (Real.sqrt_sq hΔz.le).symm
      _ = Real.sqrt (2 * Δτ) := by rw [hsq]
  · intro hsqrt
    rw [hsqrt, Real.sq_sqrt h2Δτ]

end SymmetricWalk

/-! ### Moving-Boundary Floor Index -/

section BoundaryIndex

/-- Integer spatial lattice index `k_j = ⌊h_j / Δz⌋` locating the discrete node immediately to the
left of a moving front position `hj`. -/
noncomputable def boundaryIndex (Δz hj : ℝ) : ℤ := ⌊hj / Δz⌋

/-- Definitional expansion of `Papers.arxiv_2305_08520.boundaryIndex`. -/
theorem boundaryIndex_def (Δz hj : ℝ) : boundaryIndex Δz hj = ⌊hj / Δz⌋ := by
  unfold boundaryIndex; rfl

/-- Natural-number spatial lattice index `⌊h_j / Δz⌋₊` for non-negative front positions `hj`. -/
noncomputable def boundaryNatIndex (Δz hj : ℝ) : ℕ := ⌊hj / Δz⌋₊

/-- Definitional expansion of `Papers.arxiv_2305_08520.boundaryNatIndex`. -/
theorem boundaryNatIndex_def (Δz hj : ℝ) : boundaryNatIndex Δz hj = ⌊hj / Δz⌋₊ := by
  unfold boundaryNatIndex; rfl

@[simp, grind =]
theorem boundaryIndex_zero_right (Δz : ℝ) : boundaryIndex Δz 0 = 0 := by simp [boundaryIndex]

@[simp, grind =]
theorem boundaryNatIndex_zero_right (Δz : ℝ) : boundaryNatIndex Δz 0 = 0 := by
  simp [boundaryNatIndex]

/-- The grid node `z_{k_j}` at `boundaryIndex Δz hj` lies at or to the left of `hj`. -/
theorem spaceNode_boundaryIndex_le {Δz : ℝ} (hΔz : 0 < Δz) (hj : ℝ) :
    spaceNode Δz (boundaryIndex Δz hj) ≤ hj := by
  rw [spaceNode_def, boundaryIndex_def]
  exact (le_div_iff₀ hΔz).mp (Int.floor_le (hj / Δz))

/-- The moving front `hj` lies strictly to the left of the next grid node `z_{k_j + 1}`. -/
theorem lt_spaceNode_boundaryIndex_succ {Δz : ℝ} (hΔz : 0 < Δz) (hj : ℝ) :
    hj < spaceNode Δz (boundaryIndex Δz hj + 1) := by
  rw [spaceNode_def, boundaryIndex_def, Int.cast_add, Int.cast_one]
  exact (div_lt_iff₀ hΔz).mp (Int.lt_floor_add_one (hj / Δz))

/-- Sub-cell localization of the moving boundary relative to its neighbor lattice node `z_{k_j}`:
`0 ≤ hj - z_{k_j} < Δz`. -/
theorem sub_spaceNode_boundaryIndex_bounds {Δz : ℝ} (hΔz : 0 < Δz) (hj : ℝ) :
    0 ≤ hj - spaceNode Δz (boundaryIndex Δz hj) ∧
      hj - spaceNode Δz (boundaryIndex Δz hj) < Δz := by
  have h_le := spaceNode_boundaryIndex_le hΔz hj
  have h_lt := lt_spaceNode_boundaryIndex_succ hΔz hj
  rw [spaceNode_succ] at h_lt
  exact ⟨sub_nonneg.mpr h_le, by linarith⟩

/-- Closed sub-cell distance bound `hj - z_{k_j} ≤ Δz`. -/
theorem sub_spaceNode_boundaryIndex_le {Δz : ℝ} (hΔz : 0 < Δz) (hj : ℝ) :
    hj - spaceNode Δz (boundaryIndex Δz hj) ≤ Δz :=
  (sub_spaceNode_boundaryIndex_bounds hΔz hj).2.le

/-- Uniqueness characterization of `boundaryIndex`: an integer `k` equals `boundaryIndex Δz hj` if
and only if `z_k ≤ hj < z_{k+1}`. -/
theorem eq_boundaryIndex_iff {Δz hj : ℝ} (hΔz : 0 < Δz) (k : ℤ) :
    k = boundaryIndex Δz hj ↔ spaceNode Δz k ≤ hj ∧ hj < spaceNode Δz (k + 1) := by
  rw [boundaryIndex_def, eq_comm, Int.floor_eq_iff, spaceNode_def, spaceNode_def,
    Int.cast_add, Int.cast_one, le_div_iff₀ hΔz, div_lt_iff₀ hΔz]

@[simp, grind =]
theorem boundaryIndex_spaceNode {Δz : ℝ} (hΔz : 0 < Δz) (k : ℤ) :
    boundaryIndex Δz (spaceNode Δz k) = k := by
  symm
  rw [eq_boundaryIndex_iff hΔz, spaceNode_succ]
  exact ⟨le_rfl, by linarith⟩

/-- Monotonicity of `boundaryIndex Δz` with respect to the front position for `0 < Δz`. -/
theorem boundaryIndex_mono {Δz h₁ h₂ : ℝ} (hΔz : 0 < Δz) (h : h₁ ≤ h₂) :
    boundaryIndex Δz h₁ ≤ boundaryIndex Δz h₂ :=
  Int.floor_mono (div_le_div_of_nonneg_right h hΔz.le)

/-- Monotonicity of `boundaryNatIndex Δz` with respect to the front position for `0 < Δz`. -/
theorem boundaryNatIndex_mono {Δz h₁ h₂ : ℝ} (hΔz : 0 < Δz) (h : h₁ ≤ h₂) :
    boundaryNatIndex Δz h₁ ≤ boundaryNatIndex Δz h₂ :=
  Nat.floor_mono (div_le_div_of_nonneg_right h hΔz.le)

/-- General lattice threshold equivalence: `z_m ≤ h'` holds if and only if
`m ≤ boundaryIndex Δz h'`. -/
theorem spaceNode_le_iff_le_boundaryIndex {Δz h' : ℝ} (hΔz : 0 < Δz) (m : ℤ) :
    spaceNode Δz m ≤ h' ↔ m ≤ boundaryIndex Δz h' := by
  rw [spaceNode_def, boundaryIndex_def, ← le_div_iff₀ hΔz, Int.le_floor]

/-- Node-crossing criterion for an updated front position `h'`: `h'` reaches or crosses the right
neighbor node `z_{k_j + 1}` if and only if `boundaryIndex Δz hj + 1 ≤ boundaryIndex Δz h'`. -/
theorem spaceNode_boundaryIndex_succ_le_iff {Δz hj h' : ℝ} (hΔz : 0 < Δz) :
    spaceNode Δz (boundaryIndex Δz hj + 1) ≤ h' ↔
      boundaryIndex Δz hj + 1 ≤ boundaryIndex Δz h' :=
  spaceNode_le_iff_le_boundaryIndex hΔz (boundaryIndex Δz hj + 1)

/-- For `0 < Δz` and `0 ≤ hj`, `boundaryIndex Δz hj` is non-negative. -/
theorem boundaryIndex_nonneg {Δz hj : ℝ} (hΔz : 0 < Δz) (hhj : 0 ≤ hj) :
    0 ≤ boundaryIndex Δz hj :=
  Int.floor_nonneg.mpr (div_nonneg hhj hΔz.le)

/-- For `0 < Δz` and `0 ≤ hj`, casting `boundaryNatIndex Δz hj` to `ℤ` agrees with
`boundaryIndex Δz hj`. -/
@[simp, grind =]
theorem natCast_boundaryNatIndex {Δz hj : ℝ} (hΔz : 0 < Δz) (hhj : 0 ≤ hj) :
    (boundaryNatIndex Δz hj : ℤ) = boundaryIndex Δz hj :=
  Int.natCast_floor_eq_floor (div_nonneg hhj hΔz.le)

end BoundaryIndex

/-! ### Initial Scaling, Nearest-Integer Rounding, and Fixed-Boundary Conditions -/

section ScalingAndFixedBC

/-- Non-negativity of `round x` whenever `-1 / 2 ≤ x`. -/
theorem round_nonneg_of_neg_half_le {x : ℝ} (hx : -1 / 2 ≤ x) : 0 ≤ round x := by
  rw [round_eq]
  exact Int.floor_nonneg.mpr (by linarith)

/-- Monotonicity of `round` on `ℝ`. -/
theorem round_mono {x y : ℝ} (h : x ≤ y) : round x ≤ round y := by
  rw [round_eq, round_eq]
  exact Int.floor_mono (by linarith)

/-- Real walker count `(n : ℝ) * u_val` obtained by multiplying concentration `u_val` by the
scaling factor `n : ℕ`. -/
noncomputable def scaledWalkers (n : ℕ) (u_val : ℝ) : ℝ := (n : ℝ) * u_val

/-- Definitional expansion of `Papers.arxiv_2305_08520.scaledWalkers`. -/
theorem scaledWalkers_def (n : ℕ) (u_val : ℝ) : scaledWalkers n u_val = (n : ℝ) * u_val := by
  unfold scaledWalkers; rfl

@[simp, grind =]
theorem scaledWalkers_zero_left (u_val : ℝ) : scaledWalkers 0 u_val = 0 := by simp [scaledWalkers]

@[simp, grind =]
theorem scaledWalkers_zero_right (n : ℕ) : scaledWalkers n 0 = 0 := by simp [scaledWalkers]

/-- Rescaled concentration `W / (n : ℝ)` recovered from a walker count `W` at scaling factor
`n : ℕ`. -/
noncomputable def recoverFromWalkers (n : ℕ) (W : ℝ) : ℝ := W / (n : ℝ)

/-- Definitional expansion of `Papers.arxiv_2305_08520.recoverFromWalkers`. -/
theorem recoverFromWalkers_def (n : ℕ) (W : ℝ) : recoverFromWalkers n W = W / (n : ℝ) := by
  unfold recoverFromWalkers; rfl

@[simp, grind =]
theorem recoverFromWalkers_zero_right (n : ℕ) : recoverFromWalkers n 0 = 0 := by
  simp [recoverFromWalkers]

/-- Exact left-inverse identity `recoverFromWalkers n (scaledWalkers n u_val) = u_val` for
`0 < n`. -/
@[simp, grind =]
theorem recoverFromWalkers_scaledWalkers {n : ℕ} (hn : 0 < n) (u_val : ℝ) :
    recoverFromWalkers n (scaledWalkers n u_val) = u_val :=
  mul_div_cancel_left₀ u_val (Nat.cast_ne_zero.mpr hn.ne')

/-- Exact right-inverse identity `scaledWalkers n (recoverFromWalkers n W) = W` for `0 < n`. -/
@[simp, grind =]
theorem scaledWalkers_recoverFromWalkers {n : ℕ} (hn : 0 < n) (W : ℝ) :
    scaledWalkers n (recoverFromWalkers n W) = W :=
  mul_div_cancel₀ W (Nat.cast_ne_zero.mpr hn.ne')

/-- Scaling a concentration `u_val` by `n > 0`, rounding with `round`, and dividing by `n`
approximates `u_val` within `1 / (2 * n)`. -/
theorem abs_recoverFromWalkers_round_scaledWalkers_sub_le {n : ℕ} (hn : 0 < n)
    (u_val : ℝ) :
    |recoverFromWalkers n (round (scaledWalkers n u_val) : ℝ) - u_val| ≤
      1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h_diff :
      recoverFromWalkers n (round (scaledWalkers n u_val) : ℝ) - u_val =
        ((round (scaledWalkers n u_val) : ℝ) - scaledWalkers n u_val) / (n : ℝ) := by
    rw [recoverFromWalkers_def, scaledWalkers_def]
    field_simp [hn_ne]
  rw [h_diff, abs_div, abs_of_pos hn_pos, abs_sub_comm]
  calc
    |scaledWalkers n u_val - (round (scaledWalkers n u_val) : ℝ)| / (n : ℝ)
      ≤ (1 / 2 : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (abs_sub_round _) hn_pos.le
    _ = 1 / (2 * (n : ℝ)) := by ring

/-- First step of the Söderholm Dirichlet boundary procedure at `z = z_0`: walkers reaching or
crossing the left boundary (`i ≤ 0`) are absorbed, while interior walker counts (`i ≥ 1`) are
retained. -/
def soderholmAbsorb (U : ℤ → ℤ) (i : ℤ) : ℤ := if i ≤ 0 then 0 else U i

/-- Definitional expansion of `Papers.arxiv_2305_08520.soderholmAbsorb`. -/
theorem soderholmAbsorb_def (U : ℤ → ℤ) (i : ℤ) :
    soderholmAbsorb U i = if i ≤ 0 then 0 else U i := by
  unfold soderholmAbsorb; rfl

@[simp, grind =]
theorem soderholmAbsorb_of_nonpos {U : ℤ → ℤ} {i : ℤ} (hi : i ≤ 0) : soderholmAbsorb U i = 0 := by
  simp [soderholmAbsorb, hi]

@[simp, grind =]
theorem soderholmAbsorb_of_pos {U : ℤ → ℤ} {i : ℤ} (hi : 0 < i) : soderholmAbsorb U i = U i := by
  simp [soderholmAbsorb, not_le.mpr hi]

/-- Two-step Söderholm non-homogeneous Dirichlet boundary update at `z = z_0`: absorbs walkers on
`i ≤ 0` and injects `round (scaledWalkers n uD)` walkers at `i = 0`. -/
noncomputable def soderholmDirichletUpdate (n : ℕ) (uD : ℝ) (U : ℤ → ℤ) (i : ℤ) : ℤ :=
  if i = 0 then round (scaledWalkers n uD) else soderholmAbsorb U i

/-- Definitional expansion of `Papers.arxiv_2305_08520.soderholmDirichletUpdate`. -/
theorem soderholmDirichletUpdate_def (n : ℕ) (uD : ℝ) (U : ℤ → ℤ) (i : ℤ) :
    soderholmDirichletUpdate n uD U i =
      if i = 0 then round (scaledWalkers n uD) else soderholmAbsorb U i := by
  unfold soderholmDirichletUpdate; rfl

@[simp, grind =]
theorem soderholmDirichletUpdate_zero (n : ℕ) (uD : ℝ) (U : ℤ → ℤ) :
    soderholmDirichletUpdate n uD U 0 = round (scaledWalkers n uD) := by
  simp [soderholmDirichletUpdate]

/-- Elimination of walkers strictly outside the left boundary (`i < 0`) under
`soderholmDirichletUpdate`. -/
@[simp, grind =]
theorem soderholmDirichletUpdate_of_neg {n : ℕ} {uD : ℝ} {U : ℤ → ℤ} {i : ℤ} (hi : i < 0) :
    soderholmDirichletUpdate n uD U i = 0 := by
  simp [soderholmDirichletUpdate, hi.ne, hi.le]

/-- Interior walker preservation (`0 < i`) under `soderholmDirichletUpdate`. -/
@[simp, grind =]
theorem soderholmDirichletUpdate_of_pos {n : ℕ} {uD : ℝ} {U : ℤ → ℤ} {i : ℤ} (hi : 0 < i) :
    soderholmDirichletUpdate n uD U i = U i := by
  simp [soderholmDirichletUpdate, hi.ne', hi]

/-- Interior walker preservation for lattice nodes `1 ≤ i` under `soderholmDirichletUpdate`. -/
theorem soderholmDirichletUpdate_of_one_le {n : ℕ} {uD : ℝ} {U : ℤ → ℤ} {i : ℤ} (hi : 1 ≤ i) :
    soderholmDirichletUpdate n uD U i = U i :=
  soderholmDirichletUpdate_of_pos (by omega)

/-- Concentration rounding error of `soderholmDirichletUpdate` at `i = 0` is bounded by
`1 / (2 * n)` for `0 < n`. -/
theorem abs_recoverFromWalkers_soderholmDirichletUpdate_zero_sub_le {n : ℕ} (hn : 0 < n)
    (uD : ℝ) (U : ℤ → ℤ) :
    |recoverFromWalkers n (soderholmDirichletUpdate n uD U 0 : ℝ) - uD| ≤
      1 / (2 * (n : ℝ)) := by
  rw [soderholmDirichletUpdate_zero]
  exact abs_recoverFromWalkers_round_scaledWalkers_sub_le hn uD

/-- Nearest-integer rounding of `scaledWalkers n (k : ℝ)` is exact for integer data `k : ℤ`. -/
@[simp, grind =]
theorem round_scaledWalkers_intCast (n : ℕ) (k : ℤ) :
    round (scaledWalkers n (k : ℝ)) = (n : ℤ) * k := by
  rw [scaledWalkers_def]
  have hcast : (n : ℝ) * (k : ℝ) = (((n : ℤ) * k : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, round_intCast]

/-- When the Dirichlet boundary value `uD` is an integer `k : ℤ`, `soderholmDirichletUpdate` places
exactly `n * k` walkers at `i = 0` with zero rounding error. -/
@[grind =]
theorem soderholmDirichletUpdate_intCast_zero (n : ℕ) (k : ℤ) (U : ℤ → ℤ) :
    soderholmDirichletUpdate n (k : ℝ) U 0 = (n : ℤ) * k := by
  simp

/-- Exact recovery of an integer Dirichlet datum `uD = (k : ℝ)` at `i = 0` for `0 < n`. -/
theorem recoverFromWalkers_soderholmDirichletUpdate_zero_intCast {n : ℕ} (hn : 0 < n) (k : ℤ)
    (U : ℤ → ℤ) :
    recoverFromWalkers n (soderholmDirichletUpdate n (k : ℝ) U 0 : ℝ) = (k : ℝ) := by
  rw [soderholmDirichletUpdate_intCast_zero, recoverFromWalkers_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  exact mul_div_cancel_left₀ (k : ℝ) hn_ne

/-- Unrounded `n`-scaled boundary walker count at `z = z_0` obtained by solving the forward
finite-difference discretization of the inflow Robin boundary condition. -/
noncomputable def unroundedRobinWalkers (n : ℕ) (Δz Bi H mref b_val U₁ : ℝ) : ℝ :=
  ((n : ℝ) * Δz * Bi * (b_val / mref) + U₁) / (1 + Δz * Bi * H)

/-- Definitional expansion of `Papers.arxiv_2305_08520.unroundedRobinWalkers`. -/
theorem unroundedRobinWalkers_def (n : ℕ) (Δz Bi H mref b_val U₁ : ℝ) :
    unroundedRobinWalkers n Δz Bi H mref b_val U₁ =
      ((n : ℝ) * Δz * Bi * (b_val / mref) + U₁) / (1 + Δz * Bi * H) := by
  unfold unroundedRobinWalkers; rfl

/-- Nearest-integer boundary walker count at `z = z_0` for the inflow Robin boundary condition. -/
noncomputable def robinBoundaryWalkers (n : ℕ) (Δz Bi H mref b_val U₁ : ℝ) : ℤ :=
  round (unroundedRobinWalkers n Δz Bi H mref b_val U₁)

/-- Definitional expansion of `Papers.arxiv_2305_08520.robinBoundaryWalkers`. -/
theorem robinBoundaryWalkers_def (n : ℕ) (Δz Bi H mref b_val U₁ : ℝ) :
    robinBoundaryWalkers n Δz Bi H mref b_val U₁ =
      round (unroundedRobinWalkers n Δz Bi H mref b_val U₁) := by
  unfold robinBoundaryWalkers; rfl

/-- Positivity of the Robin denominator `1 + Δz * Bi * H` for non-negative `Δz`, `Bi`, and `H`. -/
theorem robinDenominator_pos {Δz Bi H : ℝ} (hΔz : 0 ≤ Δz) (hBi : 0 ≤ Bi) (hH : 0 ≤ H) :
    0 < 1 + Δz * Bi * H := by
  have hprod : 0 ≤ Δz * Bi * H := by positivity
  linarith

/-- For `0 < n`, `0 < Δz`, and `1 + Δz * Bi * H ≠ 0`, a real walker count `U₀` at `z = z_0`
satisfies the forward-difference dimensionless Robin relation
`((U₀ / n) - (U₁ / n)) / Δz = Bi * (b_val / mref - H * (U₀ / n))` if and only if
`U₀ = unroundedRobinWalkers n Δz Bi H mref b_val U₁`. -/
theorem robinForwardDiff_iff_eq_unroundedRobinWalkers {n : ℕ} {Δz Bi H mref b_val U₀ U₁ : ℝ}
    (hn : 0 < n) (hΔz : 0 < Δz) (hdenom : 1 + Δz * Bi * H ≠ 0) :
    ((U₀ / (n : ℝ)) - (U₁ / (n : ℝ))) / Δz = Bi * (b_val / mref - H * (U₀ / (n : ℝ))) ↔
      U₀ = unroundedRobinWalkers n Δz Bi H mref b_val U₁ := by
  rw [unroundedRobinWalkers_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hΔz_ne : Δz ≠ 0 := hΔz.ne'
  constructor
  · intro h
    have hlin : U₀ * (1 + Δz * Bi * H) = (n : ℝ) * Δz * Bi * (b_val / mref) + U₁ := by
      field_simp [hn_ne, hΔz_ne] at h
      calc
        U₀ * (1 + Δz * Bi * H) = (U₀ - U₁) + Δz * Bi * (U₀ * H) + U₁ := by ring
        _ = Δz * Bi * ((n : ℝ) * b_val / mref - U₀ * H) + Δz * Bi * (U₀ * H) + U₁ := by rw [h]
        _ = (n : ℝ) * Δz * Bi * (b_val / mref) + U₁ := by ring
    exact (eq_div_iff hdenom).mpr hlin
  · intro h
    have hlin : U₀ * (1 + Δz * Bi * H) = (n : ℝ) * Δz * Bi * (b_val / mref) + U₁ :=
      (eq_div_iff hdenom).mp h
    have hdiff : U₀ - U₁ = Δz * Bi * ((n : ℝ) * b_val / mref - U₀ * H) := by
      calc
        U₀ - U₁ = U₀ * (1 + Δz * Bi * H) - Δz * Bi * (U₀ * H) - U₁ := by ring
        _ = ((n : ℝ) * Δz * Bi * (b_val / mref) + U₁) - Δz * Bi * (U₀ * H) - U₁ := by rw [hlin]
        _ = Δz * Bi * ((n : ℝ) * b_val / mref - U₀ * H) := by ring
    field_simp [hn_ne, hΔz_ne]
    exact hdiff

/-- Dimensional-concentration form of the forward-difference Robin boundary solve for `0 < n`,
`0 < Δz`, `0 < mref`, and `1 + Δz * Bi * H ≠ 0`. -/
theorem dimensionalRobinForwardDiff_iff_eq_unroundedRobinWalkers {n : ℕ}
    {Δz Bi H mref b_val U₀ U₁ : ℝ} (hn : 0 < n) (hΔz : 0 < Δz) (hmref : 0 < mref)
    (hdenom : 1 + Δz * Bi * H ≠ 0) :
    ((mref * (U₀ / (n : ℝ))) - (mref * (U₁ / (n : ℝ)))) / Δz =
        Bi * (b_val - H * (mref * (U₀ / (n : ℝ)))) ↔
      U₀ = unroundedRobinWalkers n Δz Bi H mref b_val U₁ := by
  rw [← robinForwardDiff_iff_eq_unroundedRobinWalkers hn hΔz hdenom]
  have hmref_ne : mref ≠ 0 := hmref.ne'
  constructor
  · intro h
    have hdiv : (((mref * (U₀ / (n : ℝ))) - (mref * (U₁ / (n : ℝ)))) / Δz) / mref =
        (Bi * (b_val - H * (mref * (U₀ / (n : ℝ))))) / mref :=
      congrArg (fun x ↦ x / mref) h
    field_simp [hmref_ne] at hdiv ⊢
    linarith
  · intro h
    have hmul : mref * (((U₀ / (n : ℝ)) - (U₁ / (n : ℝ))) / Δz) =
        mref * (Bi * (b_val / mref - H * (U₀ / (n : ℝ)))) :=
      congrArg (fun x ↦ mref * x) h
    field_simp [hmref_ne] at hmul ⊢
    linarith

/-- Non-negativity of `unroundedRobinWalkers` on non-negative physical data with `0 < mref`. -/
theorem unroundedRobinWalkers_nonneg (n : ℕ) {Δz Bi H mref b_val U₁ : ℝ}
    (hΔz : 0 ≤ Δz) (hBi : 0 ≤ Bi) (hH : 0 ≤ H) (hmref : 0 < mref) (hb : 0 ≤ b_val)
    (hU₁ : 0 ≤ U₁) :
    0 ≤ unroundedRobinWalkers n Δz Bi H mref b_val U₁ := by
  rw [unroundedRobinWalkers_def]
  have h_num : 0 ≤ (n : ℝ) * Δz * Bi * (b_val / mref) + U₁ := by
    have hb_div : 0 ≤ b_val / mref := div_nonneg hb hmref.le
    positivity
  exact div_nonneg h_num (robinDenominator_pos hΔz hBi hH).le

/-- Non-negativity of the rounded Robin walker count `robinBoundaryWalkers` on non-negative
physical inputs with `0 < mref`. -/
theorem robinBoundaryWalkers_nonneg (n : ℕ) {Δz Bi H mref b_val U₁ : ℝ}
    (hΔz : 0 ≤ Δz) (hBi : 0 ≤ Bi) (hH : 0 ≤ H) (hmref : 0 < mref) (hb : 0 ≤ b_val)
    (hU₁ : 0 ≤ U₁) :
    0 ≤ robinBoundaryWalkers n Δz Bi H mref b_val U₁ := by
  rw [robinBoundaryWalkers_def]
  have h_unrounded := unroundedRobinWalkers_nonneg n hΔz hBi hH hmref hb hU₁
  exact round_nonneg_of_neg_half_le (by linarith)

/-- Rescaled concentration error of `robinBoundaryWalkers` relative to the exact forward-difference
Robin boundary value `unroundedRobinWalkers ... / n` is bounded by `1 / (2 * n)` for `0 < n`. -/
theorem abs_recoverFromWalkers_robinBoundaryWalkers_sub_le {n : ℕ} (hn : 0 < n)
    (Δz Bi H mref b_val U₁ : ℝ) :
    |recoverFromWalkers n (robinBoundaryWalkers n Δz Bi H mref b_val U₁ : ℝ) -
        unroundedRobinWalkers n Δz Bi H mref b_val U₁ / (n : ℝ)| ≤
      1 / (2 * (n : ℝ)) := by
  rw [robinBoundaryWalkers_def, recoverFromWalkers_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← sub_div, abs_div, abs_of_pos hn_pos, abs_sub_comm]
  calc
    |unroundedRobinWalkers n Δz Bi H mref b_val U₁ -
        (round (unroundedRobinWalkers n Δz Bi H mref b_val U₁) : ℝ)| / (n : ℝ)
      ≤ (1 / 2 : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (abs_sub_round _) hn_pos.le
    _ = 1 / (2 * (n : ℝ)) := by ring

end ScalingAndFixedBC

/-! ### Explicit Euler Moving-Boundary Discretization -/

section EulerMovingBoundary

/-- Single-walker moving-boundary increment `(Δτ * A₀ / n) * (u_val - σ hj / mref)` induced by one
adsorbed `n`-scaled walker at front position `hj` and local concentration `u_val`. -/
noncomputable def walkerBoundaryIncrement (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ)
    (u_val hj : ℝ) : ℝ :=
  (Δτ * A₀ / (n : ℝ)) * (u_val - σ hj / mref)

/-- Definitional expansion of `Papers.arxiv_2305_08520.walkerBoundaryIncrement`. -/
theorem walkerBoundaryIncrement_def (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ) (u_val hj : ℝ) :
    walkerBoundaryIncrement Δτ A₀ mref σ n u_val hj =
      (Δτ * A₀ / (n : ℝ)) * (u_val - σ hj / mref) := by
  unfold walkerBoundaryIncrement; rfl

@[simp, grind =]
theorem walkerBoundaryIncrement_zero_time (A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ) (u_val hj : ℝ) :
    walkerBoundaryIncrement 0 A₀ mref σ n u_val hj = 0 := by simp [walkerBoundaryIncrement]

@[simp, grind =]
theorem walkerBoundaryIncrement_zero_thiele (Δτ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ) (u_val hj : ℝ) :
    walkerBoundaryIncrement Δτ 0 mref σ n u_val hj = 0 := by simp [walkerBoundaryIncrement]

/-- Strict positivity of `walkerBoundaryIncrement` when `0 < Δτ`, `0 < A₀`, `0 < n`, and
`σ hj / mref < u_val`. -/
theorem walkerBoundaryIncrement_pos {Δτ A₀ mref : ℝ} {σ : ℝ → ℝ} {n : ℕ} {u_val hj : ℝ}
    (hΔτ : 0 < Δτ) (hA₀ : 0 < A₀) (hn : 0 < n) (hdrive : σ hj / mref < u_val) :
    0 < walkerBoundaryIncrement Δτ A₀ mref σ n u_val hj := by
  rw [walkerBoundaryIncrement_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_sub : 0 < u_val - σ hj / mref := sub_pos.mpr hdrive
  positivity

/-- Cumulative moving-boundary displacement `Δh_j / n` produced by `Nj` adsorbing walkers during
time step `j`. -/
noncomputable def totalBoundaryIncrement (Nj : ℕ) (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ)
    (u_val hj : ℝ) : ℝ :=
  (Nj : ℝ) * walkerBoundaryIncrement Δτ A₀ mref σ n u_val hj

/-- Definitional expansion of `Papers.arxiv_2305_08520.totalBoundaryIncrement`. -/
theorem totalBoundaryIncrement_def (Nj : ℕ) (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ)
    (u_val hj : ℝ) :
    totalBoundaryIncrement Nj Δτ A₀ mref σ n u_val hj =
      (Nj : ℝ) * walkerBoundaryIncrement Δτ A₀ mref σ n u_val hj := by
  unfold totalBoundaryIncrement; rfl

@[simp, grind =]
theorem totalBoundaryIncrement_zero (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ) (u_val hj : ℝ) :
    totalBoundaryIncrement 0 Δτ A₀ mref σ n u_val hj = 0 := by simp [totalBoundaryIncrement]

/-- A single adsorbing walker contributes `walkerBoundaryIncrement` to `totalBoundaryIncrement`. -/
@[grind =]
theorem totalBoundaryIncrement_one (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ) (u_val hj : ℝ) :
    totalBoundaryIncrement 1 Δτ A₀ mref σ n u_val hj =
      walkerBoundaryIncrement Δτ A₀ mref σ n u_val hj := by simp [totalBoundaryIncrement]

@[simp, grind =]
theorem totalBoundaryIncrement_succ (Nj : ℕ) (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ)
    (u_val hj : ℝ) :
    totalBoundaryIncrement (Nj + 1) Δτ A₀ mref σ n u_val hj =
      totalBoundaryIncrement Nj Δτ A₀ mref σ n u_val hj +
        walkerBoundaryIncrement Δτ A₀ mref σ n u_val hj := by
  simp [totalBoundaryIncrement, add_mul]

/-- Additivity of `totalBoundaryIncrement` in the adsorbing walker count `Nj`. -/
theorem totalBoundaryIncrement_add (N₁ N₂ : ℕ) (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ)
    (u_val hj : ℝ) :
    totalBoundaryIncrement (N₁ + N₂) Δτ A₀ mref σ n u_val hj =
      totalBoundaryIncrement N₁ Δτ A₀ mref σ n u_val hj +
        totalBoundaryIncrement N₂ Δτ A₀ mref σ n u_val hj := by
  simp [totalBoundaryIncrement, add_mul]

/-- Explicit Euler moving-boundary update `h_{j+1} = h_j + Δh_j / n` driven by `Nj` adsorbing
walkers at time step `j`. -/
noncomputable def eulerBoundaryStep (hj : ℝ) (Nj : ℕ) (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ)
    (u_val : ℝ) : ℝ :=
  hj + totalBoundaryIncrement Nj Δτ A₀ mref σ n u_val hj

/-- Definitional expansion of `Papers.arxiv_2305_08520.eulerBoundaryStep`. -/
theorem eulerBoundaryStep_def (hj : ℝ) (Nj : ℕ) (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ)
    (u_val : ℝ) :
    eulerBoundaryStep hj Nj Δτ A₀ mref σ n u_val =
      hj + totalBoundaryIncrement Nj Δτ A₀ mref σ n u_val hj := by
  unfold eulerBoundaryStep; rfl

@[simp, grind =]
theorem eulerBoundaryStep_zero (hj Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ) (u_val : ℝ) :
    eulerBoundaryStep hj 0 Δτ A₀ mref σ n u_val = hj := by simp [eulerBoundaryStep]

/-- One additional adsorbing walker advances `eulerBoundaryStep` by `walkerBoundaryIncrement`
evaluated at `hj`. -/
theorem eulerBoundaryStep_succ (hj : ℝ) (Nj : ℕ) (Δτ A₀ mref : ℝ) (σ : ℝ → ℝ) (n : ℕ)
    (u_val : ℝ) :
    eulerBoundaryStep hj (Nj + 1) Δτ A₀ mref σ n u_val =
      eulerBoundaryStep hj Nj Δτ A₀ mref σ n u_val +
        walkerBoundaryIncrement Δτ A₀ mref σ n u_val hj := by
  rw [eulerBoundaryStep_def, eulerBoundaryStep_def, totalBoundaryIncrement_succ, add_assoc]

/-- Sequential walker push additivity: advancing the front by `N₁` walkers and adding the
contribution of `N₂` further walkers at the time-slice front `hj` equals the combined `N₁ + N₂`
update. -/
theorem eulerBoundaryStep_add_totalBoundaryIncrement (hj : ℝ) (N₁ N₂ : ℕ) (Δτ A₀ mref : ℝ)
    (σ : ℝ → ℝ) (n : ℕ) (u_val : ℝ) :
    eulerBoundaryStep hj N₁ Δτ A₀ mref σ n u_val +
        totalBoundaryIncrement N₂ Δτ A₀ mref σ n u_val hj =
      eulerBoundaryStep hj (N₁ + N₂) Δτ A₀ mref σ n u_val := by
  rw [eulerBoundaryStep_def, eulerBoundaryStep_def, totalBoundaryIncrement_add, add_assoc]

/-- Consistency with the continuum explicit Euler step: when `Nj = n` (`0 < n`), the `n`-rescaled
walker front update coincides with `hj + Δτ * A₀ * (u_val - σ hj / mref)`. -/
@[simp, grind =]
theorem eulerBoundaryStep_self_eq_explicitEuler {n : ℕ} (hn : 0 < n) (hj Δτ A₀ mref : ℝ)
    (σ : ℝ → ℝ) (u_val : ℝ) :
    eulerBoundaryStep hj n Δτ A₀ mref σ n u_val =
      hj + Δτ * A₀ * (u_val - σ hj / mref) := by
  rw [eulerBoundaryStep_def, totalBoundaryIncrement_def, walkerBoundaryIncrement_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]

/-- Strict advancement `hj < eulerBoundaryStep hj Nj ...` whenever at least one walker (`0 < Nj`)
adsorbs under positive kinetic driving `σ hj / mref < u_val`. -/
theorem lt_eulerBoundaryStep_of_pos {hj Δτ A₀ mref : ℝ} {Nj n : ℕ} {σ : ℝ → ℝ} {u_val : ℝ}
    (hNj : 0 < Nj) (hΔτ : 0 < Δτ) (hA₀ : 0 < A₀) (hn : 0 < n)
    (hdrive : σ hj / mref < u_val) :
    hj < eulerBoundaryStep hj Nj Δτ A₀ mref σ n u_val := by
  rw [eulerBoundaryStep_def, totalBoundaryIncrement_def]
  have hNj_pos : (0 : ℝ) < (Nj : ℝ) := Nat.cast_pos.mpr hNj
  have h_inc := walkerBoundaryIncrement_pos hΔτ hA₀ hn hdrive
  linarith [mul_pos hNj_pos h_inc]

end EulerMovingBoundary

end Papers.arxiv_2305_08520
