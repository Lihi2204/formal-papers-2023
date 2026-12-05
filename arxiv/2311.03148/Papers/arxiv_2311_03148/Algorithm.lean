module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rebecca Richter, Alberto De Marchi, Matthias Gerdts, "Collision Avoidance using Iterative Dynamic
and Nonlinear Programming with Adaptive Grid Refinements", arXiv:2311.03148,
https://arxiv.org/abs/2311.03148 (DOI: 10.23919/ECC64448.2024.10591064). Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical problem formulations, operators, and structural properties translated
and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2311_03148/README.md. -/

public import Papers.arxiv_2311_03148.AdaptiveGrid
public import Papers.arxiv_2311_03148.DiscreteDP
public import Papers.arxiv_2311_03148.TrajectoryNLP

/-!
# Iterative Dynamic and Nonlinear Programming Algorithm and Adaptive Refinement Coupling

Formalization of the cross-block space-mapping-to-penalty bridge, infeasible waypoint extraction,
multi-step adaptive grid refinement, and Algorithm 1 from
`Alg/Algorithm.tex` (compiled lines 1–35), `Text/space_mapping.tex` (lines 16–21), and
`Text/splitting.tex` (lines 13–34) of Rebecca Richter, Alberto De Marchi, and Matthias Gerdts,
*Collision Avoidance using Iterative Dynamic and Nonlinear Programming with Adaptive Grid
Refinements* (`arXiv:2311.03148`).

## Main declarations

- `Papers.arxiv_2311_03148.not_exists_isSpaceMappingFeasible_of_penaltyFun_pos`,
  `Papers.arxiv_2311_03148.penaltyFun_pos_of_not_exists_isSpaceMappingFeasible`,
  `Papers.arxiv_2311_03148.penaltyFun_pos_iff_not_exists_isSpaceMappingFeasible`:
  bridge between infeasibility of `\label{eq:SpaceMapping}` and strict positivity of the DP
  penalty function $\mathcal{P}(w)$.
- `Papers.arxiv_2311_03148.failedSpaceMappingWaypoints`,
  `Papers.arxiv_2311_03148.failedSpaceMappingWaypoints_nonempty_iff`,
  `Papers.arxiv_2311_03148.failedSpaceMappingWaypoints_time_mem_Icc`,
  `Papers.arxiv_2311_03148.collidingNLPWaypoints`,
  `Papers.arxiv_2311_03148.collidingNLPWaypoints_nonempty_iff`,
  `Papers.arxiv_2311_03148.collidingNLPWaypoints_time_mem_Icc`:
  timestamped waypoint extraction from failed inverse space mappings and colliding NLP iterates.
- `Papers.arxiv_2311_03148.idnpRefineGrids`, `Papers.arxiv_2311_03148.subset_idnpRefineGrids`,
  `Papers.arxiv_2311_03148.exists_refined_pair_of_mem_waypoints`,
  `Papers.arxiv_2311_03148.idnpGridSeq`, `Papers.arxiv_2311_03148.monotone_idnpGridSeq`:
  simultaneous refinement of all time-indexed state grids $\mathbb{G}_w^j$, adjacent-pair
  refinement on every subinterval $[\tau_k, \tau_{k+1}]$ containing an infeasible waypoint, and
  monotonicity of the iterated grid sequence.
- `Papers.arxiv_2311_03148.IDNPStepOutcome`, `Papers.arxiv_2311_03148.IsIDNPStep`,
  `Papers.arxiv_2311_03148.IsIDNPStep.grids_subset_next`,
  `Papers.arxiv_2311_03148.IsIDNPStep.penaltyFun_pos_of_refinedFromSpaceMapping`,
  `Papers.arxiv_2311_03148.IsIDNPStep.exists_refined_pair_of_spaceMapping`,
  `Papers.arxiv_2311_03148.IsIDNPStep.exists_refined_pair_of_nlp`,
  `Papers.arxiv_2311_03148.IsIDNPStep.terminated_sound`:
  step relation for Algorithm 1, monotonicity and paired-grid
  refinement across both refinement branches, strict penalty positivity on space-mapping failures,
  and soundness of terminated trajectories.
- `Papers.arxiv_2311_03148.erratum_algorithm1_skips_i0`:
  concrete `N = 1` witness showing that checking only $i \in \{1, \ldots, N\}$ in Algorithm 1 can
  accept a trajectory with `¬ IsCompNonpos (g (xSeq 0))`.
- `Papers.arxiv_2311_03148.exists_idnp_two_iteration_witness`:
  concrete `2D → 1D` two-iteration execution with `M = 1, N = 2` using `CubeCell` / `dyadicCell`,
  taking `refinedFromNLP` at Iteration 0 (strictly expanding grids) and `terminated` at
  Iteration 1.

## Source correspondence

- `Text/space_mapping.tex` (lines 16–21):
  `Papers.arxiv_2311_03148.penaltyFun_pos_of_not_exists_isSpaceMappingFeasible`,
  `Papers.arxiv_2311_03148.penaltyFun_pos_iff_not_exists_isSpaceMappingFeasible`,
  `Papers.arxiv_2311_03148.IsIDNPStep.penaltyFun_pos_of_refinedFromSpaceMapping`.
- `Text/splitting.tex` (lines 13–34) and
  `Alg/Algorithm.tex` (lines 1–35):
  `Papers.arxiv_2311_03148.failedSpaceMappingWaypoints`,
  `Papers.arxiv_2311_03148.collidingNLPWaypoints`,
  `Papers.arxiv_2311_03148.idnpRefineGrids`,
  `Papers.arxiv_2311_03148.exists_refined_pair_of_mem_waypoints`,
  `Papers.arxiv_2311_03148.idnpGridSeq`, `Papers.arxiv_2311_03148.monotone_idnpGridSeq`,
  `Papers.arxiv_2311_03148.IDNPStepOutcome`, `Papers.arxiv_2311_03148.IsIDNPStep`,
  `Papers.arxiv_2311_03148.IsIDNPStep.grids_subset_next`,
  `Papers.arxiv_2311_03148.IsIDNPStep.exists_refined_pair_of_spaceMapping`,
  `Papers.arxiv_2311_03148.IsIDNPStep.exists_refined_pair_of_nlp`,
  `Papers.arxiv_2311_03148.IsIDNPStep.terminated_sound`,
  `Papers.arxiv_2311_03148.erratum_algorithm1_skips_i0`,
  `Papers.arxiv_2311_03148.exists_idnp_two_iteration_witness`.

## Formalization Notes

- **Initial node omitted in Algorithm 1 termination test** (`Alg/Algorithm.tex`, line 25): the
  condition checks
  $\forall i \in \{1, \ldots, N\},\, g(x_i) \le 0$, omitting $i = 0$. When $\Omega$ is not
  injective, inverse space mapping can succeed at $w_0 = \Omega(x_0)$ via a distinct fiber point
  $y \in X$ with $\Omega(y) = w_0$ and $g(y) \le 0$ even when $g(x_0) \not\le 0$, so the literal
  check accepts an initial collision (`Papers.arxiv_2311_03148.erratum_algorithm1_skips_i0`).
  `Papers.arxiv_2311_03148.IsIDNPStep` checks `∀ i : Fin (N + 1), IsCompNonpos (g (xSeq i))`
  across all
  nodes $0, \dots, N$.
- **Colliding-waypoint notation in Algorithm 1** (`Alg/Algorithm.tex`, line 30): the step writes
  $\{w_k\}_{k=0}^K \subset \{\Omega(x_i)\}_{i=0}^N$ with $g(x_k) > 0$, reusing the re-indexed
  variable $k$ on $x$ and writing vector `>` in place of `¬ (g (x_i) ≤ 0)`; we formalize this set
  with `¬ IsCompNonpos (g (x i))` (`Papers.arxiv_2311_03148.collidingNLPWaypoints`).
- **Initial-endpoint subinterval case** (`Text/splitting.tex`, line 20): the prose asks for a
  unique index $j$ with $\tau_{j-1} < \tau_k \le \tau_j$, which excludes $\tau_k = \tau_0 = 0$;
  closed subintervals $[\tau_k, \tau_{k+1}]$ cover $[0, \tau_M]$
  (`Papers.arxiv_2311_03148.exists_refined_pair_of_mem_waypoints`).
-/

@[expose] public section

namespace Papers.arxiv_2311_03148

/-! ### 1. Space-Mapping Infeasibility to DP Penalty Bridge -/

section SpaceMappingPenaltyBridge

/-- If `penaltyFun X Ω g w` is strictly positive, no pair `(x, σ)` satisfies
`IsSpaceMappingFeasible X Ω g w x σ`. -/
theorem not_exists_isSpaceMappingFeasible_of_penaltyFun_pos {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {w : EuclideanSpace ℝ (Fin n_w)}
    (hpos : 0 < penaltyFun X Ω g w) :
    ¬ ∃ x σ, IsSpaceMappingFeasible X Ω g w x σ := by
  rintro ⟨x, σ, hσ⟩
  rcases exists_isSpaceMappingFeasible_iff.mp ⟨σ, hσ⟩ with ⟨hx, hΩx, hgx⟩
  have hzero : penaltyFun X Ω g w = 0 := penaltyFun_eq_zero_of_feasible hx hΩx hgx
  linarith

/-- When `X` is compact and nonempty and `Ω`, `g` are continuous on `X`, infeasibility of the
inverse space-mapping problem `\label{eq:SpaceMapping}` at `w` implies `0 < penaltyFun X Ω g w`. -/
theorem penaltyFun_pos_of_not_exists_isSpaceMappingFeasible {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {w : EuclideanSpace ℝ (Fin n_w)}
    (hX : IsCompact X) (hne : X.Nonempty)
    (hΩ : ContinuousOn Ω X) (hg : ContinuousOn g X)
    (hinfeas : ¬ ∃ x σ, IsSpaceMappingFeasible X Ω g w x σ) :
    0 < penaltyFun X Ω g w := by
  refine lt_of_le_of_ne (penaltyFun_nonneg X Ω g w) ?_
  intro hzero
  have hzero' : penaltyFun X Ω g w = 0 := hzero.symm
  rw [penaltyFun_eq_zero_iff_of_isCompact hX hne hΩ hg w] at hzero'
  rcases hzero' with ⟨x, hx, hΩx, hgx⟩
  obtain ⟨σ, hσ⟩ := exists_isSpaceMappingFeasible_iff.mpr ⟨hx, hΩx, hgx⟩
  exact hinfeas ⟨x, σ, hσ⟩

/-- Under compactness and nonemptiness of `X` and continuity of `Ω`, `g` on `X`, strict positivity
of `penaltyFun X Ω g w` is equivalent to infeasibility of `\label{eq:SpaceMapping}` at `w`. -/
theorem penaltyFun_pos_iff_not_exists_isSpaceMappingFeasible {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {w : EuclideanSpace ℝ (Fin n_w)}
    (hX : IsCompact X) (hne : X.Nonempty)
    (hΩ : ContinuousOn Ω X) (hg : ContinuousOn g X) :
    0 < penaltyFun X Ω g w ↔ ¬ ∃ x σ, IsSpaceMappingFeasible X Ω g w x σ :=
  ⟨not_exists_isSpaceMappingFeasible_of_penaltyFun_pos,
    penaltyFun_pos_of_not_exists_isSpaceMappingFeasible hX hne hΩ hg⟩

end SpaceMappingPenaltyBridge

/-! ### 2. Infeasible Waypoint Extraction -/

section WaypointExtraction

/-- Timestamped low-dimensional waypoints `{ (τ k, w k) | k ∈ failed }` extracted from the
indices `failed` at which the inverse space-mapping problem `\label{eq:SpaceMapping}` failed. -/
def failedSpaceMappingWaypoints {M n_w : ℕ} (τ : Fin (M + 1) → ℝ)
    (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
    (failed : Finset (Fin (M + 1))) : Set (ℝ × EuclideanSpace ℝ (Fin n_w)) :=
  {(τ k, w k) | k ∈ failed}

/-- Definitional unfolding of `Papers.arxiv_2311_03148.failedSpaceMappingWaypoints`. -/
lemma failedSpaceMappingWaypoints_def {M n_w : ℕ} (τ : Fin (M + 1) → ℝ)
    (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
    (failed : Finset (Fin (M + 1))) :
    failedSpaceMappingWaypoints τ w failed = {(τ k, w k) | k ∈ failed} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2311_03148.failedSpaceMappingWaypoints`. -/
@[simp, grind =]
lemma mem_failedSpaceMappingWaypoints_iff {M n_w : ℕ} (τ : Fin (M + 1) → ℝ)
    (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
    (failed : Finset (Fin (M + 1))) (p : ℝ × EuclideanSpace ℝ (Fin n_w)) :
    p ∈ failedSpaceMappingWaypoints τ w failed ↔ ∃ k ∈ failed, p = (τ k, w k) := by
  simp only [failedSpaceMappingWaypoints, Set.mem_ofPred_eq, eq_comm]

/-- `failedSpaceMappingWaypoints τ w failed` is nonempty iff `failed` is nonempty. -/
theorem failedSpaceMappingWaypoints_nonempty_iff {M n_w : ℕ} (τ : Fin (M + 1) → ℝ)
    (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)) (failed : Finset (Fin (M + 1))) :
    (failedSpaceMappingWaypoints τ w failed).Nonempty ↔ failed.Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    rcases (mem_failedSpaceMappingWaypoints_iff τ w failed p).mp hp with ⟨k, hk, _⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨(τ k, w k), (mem_failedSpaceMappingWaypoints_iff τ w failed _).mpr ⟨k, hk, rfl⟩⟩

/-- Every timestamped waypoint extracted by `failedSpaceMappingWaypoints` has timestamp in
`[0, τ (Fin.last M)]` whenever `τ 0 = 0` and `Monotone τ`. -/
theorem failedSpaceMappingWaypoints_time_mem_Icc {M n_w : ℕ}
    {τ : Fin (M + 1) → ℝ} {w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {failed : Finset (Fin (M + 1))} {s : ℝ} {u : EuclideanSpace ℝ (Fin n_w)}
    (hτ0 : τ 0 = 0) (hτ : Monotone τ)
    (hp : (s, u) ∈ failedSpaceMappingWaypoints τ w failed) :
    s ∈ Set.Icc 0 (τ (Fin.last M)) := by
  rcases (mem_failedSpaceMappingWaypoints_iff τ w failed (s, u)).mp hp with ⟨k, _, heq⟩
  have hs : s = τ k := congrArg Prod.fst heq
  rw [hs]
  exact ⟨hτ0 ▸ hτ (Fin.zero_le k), hτ (Fin.le_last k)⟩

/-- Timestamped low-dimensional waypoints `(τ_M * t i / T, Ω (x i))` extracted from the discrete
NLP nodes `i : Fin (N + 1)` that violate the obstacle-avoidance constraint `IsCompNonpos (g (x i))`.
-/
def collidingNLPWaypoints {N n_x n_w n_g : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (τ_M T : ℝ) (t : Fin (N + 1) → ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)) :
    Set (ℝ × EuclideanSpace ℝ (Fin n_w)) :=
  {p | ∃ i : Fin (N + 1), ¬ IsCompNonpos (g (x i)) ∧ p = (τ_M * t i / T, Ω (x i))}

/-- Definitional unfolding of `Papers.arxiv_2311_03148.collidingNLPWaypoints`. -/
lemma collidingNLPWaypoints_def {N n_x n_w n_g : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (τ_M T : ℝ) (t : Fin (N + 1) → ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)) :
    collidingNLPWaypoints Ω g τ_M T t x =
      {p | ∃ i : Fin (N + 1), ¬ IsCompNonpos (g (x i)) ∧ p = (τ_M * t i / T, Ω (x i))} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2311_03148.collidingNLPWaypoints`. -/
@[simp, grind =]
lemma mem_collidingNLPWaypoints_iff {N n_x n_w n_g : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (τ_M T : ℝ) (t : Fin (N + 1) → ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
    (p : ℝ × EuclideanSpace ℝ (Fin n_w)) :
    p ∈ collidingNLPWaypoints Ω g τ_M T t x ↔
      ∃ i : Fin (N + 1), ¬ IsCompNonpos (g (x i)) ∧ p = (τ_M * t i / T, Ω (x i)) :=
  Iff.rfl

/-- `collidingNLPWaypoints Ω g τ_M T t x` is nonempty iff some node `i` violates
`IsCompNonpos (g (x i))`. -/
theorem collidingNLPWaypoints_nonempty_iff {N n_x n_w n_g : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (τ_M T : ℝ) (t : Fin (N + 1) → ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)) :
    (collidingNLPWaypoints Ω g τ_M T t x).Nonempty ↔
      ∃ i : Fin (N + 1), ¬ IsCompNonpos (g (x i)) := by
  constructor
  · rintro ⟨p, hp⟩
    rcases (mem_collidingNLPWaypoints_iff Ω g τ_M T t x p).mp hp with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨(τ_M * t i / T, Ω (x i)),
      (mem_collidingNLPWaypoints_iff Ω g τ_M T t x _).mpr ⟨i, hi, rfl⟩⟩

/-- Every colliding waypoint generated by `collidingNLPWaypoints` has rescaled DP timestamp
`s = τ_M * t i / T` inside `[0, τ_M]` whenever `0 < T`, `0 ≤ τ_M`, `t 0 = 0`, `t (Fin.last N) = T`,
and `Monotone t`. -/
theorem collidingNLPWaypoints_time_mem_Icc {N n_x n_w n_g : ℕ}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {τ_M T : ℝ} {t : Fin (N + 1) → ℝ} {x : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)}
    {s : ℝ} {w : EuclideanSpace ℝ (Fin n_w)}
    (hT : 0 < T) (hτM : 0 ≤ τ_M) (ht0 : t 0 = 0) (htN : t (Fin.last N) = T)
    (ht : Monotone t) (hp : (s, w) ∈ collidingNLPWaypoints Ω g τ_M T t x) :
    s ∈ Set.Icc 0 τ_M := by
  rcases (mem_collidingNLPWaypoints_iff Ω g τ_M T t x (s, w)).mp hp with ⟨i, _, heq⟩
  have hs : s = τ_M * t i / T := congrArg Prod.fst heq
  have hti_nonneg : 0 ≤ t i := ht0 ▸ ht (Fin.zero_le i)
  have hti_le : t i ≤ T := htN ▸ ht (Fin.le_last i)
  rw [hs]
  refine ⟨div_nonneg (mul_nonneg hτM hti_nonneg) hT.le, ?_⟩
  calc
    τ_M * t i / T ≤ τ_M * T / T :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hti_le hτM) hT.le
    _ = τ_M := mul_div_cancel_right₀ τ_M hT.ne'

end WaypointExtraction

/-! ### 3. Multi-Step Adaptive Grid Refinement -/

section MultiStepRefinement

/-- Simultaneous adaptive refinement of all time-indexed state grids `G : Fin (M + 1) → Set W`
using `splittingCellSet` and `refineGrid` relative to time grid `τ` and infeasible waypoint set
`waypoints`. -/
def idnpRefineGrids {M : ℕ} {W C : Type*} (G : Fin (M + 1) → Set W) (cellOf : W → C)
    (split : C → Set W) (τ : Fin (M + 1) → ℝ) (waypoints : Set (ℝ × W)) :
    Fin (M + 1) → Set W :=
  fun j ↦ refineGrid (G j) (splittingCellSet cellOf τ j waypoints) split

/-- Definitional unfolding of `Papers.arxiv_2311_03148.idnpRefineGrids`. -/
lemma idnpRefineGrids_def {M : ℕ} {W C : Type*} (G : Fin (M + 1) → Set W) (cellOf : W → C)
    (split : C → Set W) (τ : Fin (M + 1) → ℝ) (waypoints : Set (ℝ × W)) :
    idnpRefineGrids G cellOf split τ waypoints =
      fun j ↦ refineGrid (G j) (splittingCellSet cellOf τ j waypoints) split :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2311_03148.idnpRefineGrids`. -/
@[simp, grind =]
lemma idnpRefineGrids_apply {M : ℕ} {W C : Type*} (G : Fin (M + 1) → Set W) (cellOf : W → C)
    (split : C → Set W) (τ : Fin (M + 1) → ℝ) (waypoints : Set (ℝ × W)) (j : Fin (M + 1)) :
    idnpRefineGrids G cellOf split τ waypoints j =
      refineGrid (G j) (splittingCellSet cellOf τ j waypoints) split :=
  rfl

/-- Multi-step adaptive grid refinement never drops existing grid points at any stage `j`. -/
theorem subset_idnpRefineGrids {M : ℕ} {W C : Type*} (G : Fin (M + 1) → Set W)
    (cellOf : W → C) (split : C → Set W) (τ : Fin (M + 1) → ℝ) (waypoints : Set (ℝ × W))
    (j : Fin (M + 1)) :
    G j ⊆ idnpRefineGrids G cellOf split τ waypoints j := by
  rw [idnpRefineGrids_apply]
  exact subset_refineGrid _ _ _

private lemma exists_mem_Icc_subinterval {M : ℕ} {τ : Fin (M + 1) → ℝ} {s : ℝ}
    (hM : 0 < M) (hτ0 : τ 0 = 0) (hs : s ∈ Set.Icc 0 (τ (Fin.last M))) :
    ∃ k : Fin M, s ∈ Set.Icc (τ k.castSucc) (τ k.succ) := by
  classical
  let S : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ s ≤ τ k.succ
  have hk_last_mem : (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsucc : (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M).succ = Fin.last M := by
      ext
      simp only [Fin.val_succ, Fin.val_last]
      omega
    rw [hsucc]
    exact hs.2
  have hS_ne : S.Nonempty := ⟨⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, hk_last_mem⟩
  let k : Fin M := S.min' hS_ne
  have hk_mem : k ∈ S := Finset.min'_mem S hS_ne
  refine ⟨k, ?_, (Finset.mem_filter.mp hk_mem).2⟩
  by_cases hk0 : k.1 = 0
  · have hcast0 : k.castSucc = 0 := Fin.ext (by simp [Fin.val_castSucc, hk0])
    rw [hcast0, hτ0]
    exact hs.1
  · let k' : Fin M := ⟨k.1 - 1, by omega⟩
    have hk'_lt : k' < k := by
      change k'.1 < k.1
      dsimp only [k']
      omega
    have hk'_not : k' ∉ S := fun hmem ↦ not_le_of_gt hk'_lt (Finset.min'_le S k' hmem)
    have hlt : τ k'.succ < s := by
      by_contra hle
      exact hk'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
    have hsucc_eq : k'.succ = k.castSucc := by
      ext
      simp only [Fin.val_succ, Fin.val_castSucc, k']
      omega
    rw [← hsucc_eq]
    exact hlt.le

/-- Any infeasible waypoint `(s, w) ∈ waypoints` with timestamp `s ∈ [0, τ (Fin.last M)]` lies in
some subinterval `[τ k.castSucc, τ k.succ]` and triggers refinement of `cellOf w` at BOTH
adjacent state grids `k.castSucc` and `k.succ`. -/
theorem exists_refined_pair_of_mem_waypoints {M : ℕ} {W C : Type*}
    (G : Fin (M + 1) → Set W) (cellOf : W → C) (split : C → Set W)
    (τ : Fin (M + 1) → ℝ) (waypoints : Set (ℝ × W)) {s : ℝ} {w : W}
    (hM : 0 < M) (hτ0 : τ 0 = 0) (hτ : Monotone τ)
    (hp : (s, w) ∈ waypoints) (hs : s ∈ Set.Icc 0 (τ (Fin.last M))) :
    ∃ k : Fin M,
      s ∈ Set.Icc (τ k.castSucc) (τ k.succ) ∧
      split (cellOf w) ⊆ idnpRefineGrids G cellOf split τ waypoints k.castSucc ∧
      split (cellOf w) ⊆ idnpRefineGrids G cellOf split τ waypoints k.succ := by
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_mem_Icc_subinterval hM hτ0 hs
  refine ⟨k, ⟨hk_lo, hk_hi⟩, ?_, ?_⟩
  · have hlo_idx : (⟨k.castSucc.1 - 1, by have := k.castSucc.isLt; omega⟩ : Fin (M + 1)) ≤
        k.castSucc := by
      change k.castSucc.1 - 1 ≤ k.castSucc.1
      omega
    have hhi_idx : (⟨min (k.castSucc.1 + 1) M, by omega⟩ : Fin (M + 1)) = k.succ := by
      ext
      simp only [Fin.val_castSucc, Fin.val_succ]
      have hk_lt : k.1 < M := k.isLt
      omega
    have hwin : s ∈ Set.Icc
        (τ ⟨k.castSucc.1 - 1, by have := k.castSucc.isLt; omega⟩)
        (τ ⟨min (k.castSucc.1 + 1) M, by omega⟩) := by
      refine ⟨(hτ hlo_idx).trans hk_lo, ?_⟩
      rw [hhi_idx]
      exact hk_hi
    rw [idnpRefineGrids_apply]
    exact split_subset_refineGrid_of_waypoint (G k.castSucc) cellOf split τ k.castSucc
      waypoints hp hwin
  · have hlo_idx : (⟨k.succ.1 - 1, by have := k.succ.isLt; omega⟩ : Fin (M + 1)) =
        k.castSucc := by
      ext
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    have hhi_idx : k.succ ≤ (⟨min (k.succ.1 + 1) M, by omega⟩ : Fin (M + 1)) := by
      change k.succ.1 ≤ min (k.succ.1 + 1) M
      have hk_succ_le : k.succ.1 ≤ M := by
        rw [Fin.val_succ]
        exact k.isLt
      omega
    have hwin : s ∈ Set.Icc
        (τ ⟨k.succ.1 - 1, by have := k.succ.isLt; omega⟩)
        (τ ⟨min (k.succ.1 + 1) M, by omega⟩) := by
      refine ⟨?_, hk_hi.trans (hτ hhi_idx)⟩
      rw [hlo_idx]
      exact hk_lo
    rw [idnpRefineGrids_apply]
    exact split_subset_refineGrid_of_waypoint (G k.succ) cellOf split τ k.succ
      waypoints hp hwin

/-- Iterated sequence of time-indexed state grids starting from `G₀` and applying
`idnpRefineGrids` with per-iteration time grid `τ_iter n` and infeasible waypoint set
`waypoints_iter n`. -/
def idnpGridSeq {M : ℕ} {W C : Type*}
    (G₀ : Fin (M + 1) → Set W) (cellOf : W → C) (split : C → Set W)
    (τ_iter : ℕ → Fin (M + 1) → ℝ) (waypoints_iter : ℕ → Set (ℝ × W)) :
    ℕ → Fin (M + 1) → Set W
  | 0 => G₀
  | n + 1 =>
    idnpRefineGrids (idnpGridSeq G₀ cellOf split τ_iter waypoints_iter n)
      cellOf split (τ_iter n) (waypoints_iter n)

/-- Base evaluation of `Papers.arxiv_2311_03148.idnpGridSeq` at iteration `0`. -/
@[simp]
lemma idnpGridSeq_zero {M : ℕ} {W C : Type*}
    (G₀ : Fin (M + 1) → Set W) (cellOf : W → C) (split : C → Set W)
    (τ_iter : ℕ → Fin (M + 1) → ℝ) (waypoints_iter : ℕ → Set (ℝ × W)) :
    idnpGridSeq G₀ cellOf split τ_iter waypoints_iter 0 = G₀ :=
  rfl

/-- Recursive evaluation of `Papers.arxiv_2311_03148.idnpGridSeq` at iteration `n + 1`. -/
lemma idnpGridSeq_succ {M : ℕ} {W C : Type*}
    (G₀ : Fin (M + 1) → Set W) (cellOf : W → C) (split : C → Set W)
    (τ_iter : ℕ → Fin (M + 1) → ℝ) (waypoints_iter : ℕ → Set (ℝ × W)) (n : ℕ) :
    idnpGridSeq G₀ cellOf split τ_iter waypoints_iter (n + 1) =
      idnpRefineGrids (idnpGridSeq G₀ cellOf split τ_iter waypoints_iter n)
        cellOf split (τ_iter n) (waypoints_iter n) :=
  rfl

/-- The iterated grid sequence `Papers.arxiv_2311_03148.idnpGridSeq` is monotone in iteration
count:
`m ≤ n → idnpGridSeq ... m j ⊆ idnpGridSeq ... n j`. -/
theorem monotone_idnpGridSeq {M : ℕ} {W C : Type*}
    (G₀ : Fin (M + 1) → Set W) (cellOf : W → C) (split : C → Set W)
    (τ_iter : ℕ → Fin (M + 1) → ℝ) (waypoints_iter : ℕ → Set (ℝ × W))
    {m n : ℕ} (hmn : m ≤ n) (j : Fin (M + 1)) :
    idnpGridSeq G₀ cellOf split τ_iter waypoints_iter m j ⊆
      idnpGridSeq G₀ cellOf split τ_iter waypoints_iter n j := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | @step n hmn ih =>
    rw [idnpGridSeq_succ]
    exact ih.trans (subset_idnpRefineGrids _ _ _ _ _ j)

end MultiStepRefinement

/-! ### 4. Algorithm 1 Execution Step and Soundness -/

section AlgorithmOne

/-- Possible outcomes of one iteration of Algorithm 1. -/
inductive IDNPStepOutcome (N n_x n_u M n_w : ℕ) where
  /-- Algorithm 1 terminates with a collision-free discrete NLP trajectory `(xSeq, uSeq, T)`. -/
  | terminated (xSeq : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
      (uSeq : Fin N → EuclideanSpace ℝ (Fin n_u)) (T : ℝ)
  /-- Inverse space mapping failed at one or more DP waypoints, yielding refined grids
  `nextGrids`. -/
  | refinedFromSpaceMapping
      (nextGrids : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w)))
  /-- The NLP trajectory hit an obstacle at one or more nodes, yielding refined grids
  `nextGrids`. -/
  | refinedFromNLP
      (nextGrids : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w)))

/-- Characterization of a single execution step of Algorithm 1
starting from state grids `G` and DP solution `(wDP, vDP, hDP)` with cumulative time grid
`τ = cumTimeGrid hDP` and resulting `IDNPStepOutcome`. -/
def IsIDNPStep {n_x n_u n_g n_p M N n_w n_v : ℕ} {C : Type*}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (W : Set (EuclideanSpace ℝ (Fin n_w))) (V : Set (EuclideanSpace ℝ (Fin n_v)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop)
    (p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (tGrid : Fin (N + 1) → ℝ) (emb : Fin (M + 1) → Fin (N + 1))
    (cellOf : EuclideanSpace ℝ (Fin n_w) → C)
    (split : C → Set (EuclideanSpace ℝ (Fin n_w)))
    (G : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w)))
    (wDP : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
    (vDP : Fin M → EuclideanSpace ℝ (Fin n_v)) (hDP : Fin M → ℝ)
    (outcome : IDNPStepOutcome N n_x n_u M n_w) : Prop :=
  IsDiscDPFeasible W V Ω f_bar x₀ T_min T_max wDP vDP hDP ∧
    match outcome with
    | .refinedFromSpaceMapping nextGrids =>
      ∃ failed : Finset (Fin (M + 1)),
        failed.Nonempty ∧
        (∀ k ∈ failed, ¬ ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ) ∧
        nextGrids = idnpRefineGrids G cellOf split (cumTimeGrid hDP)
          (failedSpaceMappingWaypoints (cumTimeGrid hDP) wDP failed)
    | .terminated xSeq uSeq T =>
      (∀ k : Fin (M + 1), ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ) ∧
        IsDiscHDPFeasible X U stepRel p x₀ T_min T_max tGrid emb xSeq uSeq T ∧
        ∀ i : Fin (N + 1), IsCompNonpos (g (xSeq i))
    | .refinedFromNLP nextGrids =>
      (∀ k : Fin (M + 1), ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ) ∧
        ∃ (xSeq : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
          (uSeq : Fin N → EuclideanSpace ℝ (Fin n_u)) (T : ℝ),
          IsDiscHDPFeasible X U stepRel p x₀ T_min T_max tGrid emb xSeq uSeq T ∧
          (∃ i : Fin (N + 1), ¬ IsCompNonpos (g (xSeq i))) ∧
          nextGrids = idnpRefineGrids G cellOf split (cumTimeGrid hDP)
            (collidingNLPWaypoints Ω g (cumTimeGrid hDP (Fin.last M)) T tGrid xSeq)

/-- Definitional unfolding of `Papers.arxiv_2311_03148.IsIDNPStep`. -/
lemma isIDNPStep_def {n_x n_u n_g n_p M N n_w n_v : ℕ} {C : Type*}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (W : Set (EuclideanSpace ℝ (Fin n_w))) (V : Set (EuclideanSpace ℝ (Fin n_v)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop)
    (p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (tGrid : Fin (N + 1) → ℝ) (emb : Fin (M + 1) → Fin (N + 1))
    (cellOf : EuclideanSpace ℝ (Fin n_w) → C)
    (split : C → Set (EuclideanSpace ℝ (Fin n_w)))
    (G : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w)))
    (wDP : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
    (vDP : Fin M → EuclideanSpace ℝ (Fin n_v)) (hDP : Fin M → ℝ)
    (outcome : IDNPStepOutcome N n_x n_u M n_w) :
    IsIDNPStep X U W V Ω f_bar g stepRel p x₀ T_min T_max tGrid emb cellOf split
        G wDP vDP hDP outcome =
      (IsDiscDPFeasible W V Ω f_bar x₀ T_min T_max wDP vDP hDP ∧
        match outcome with
        | .refinedFromSpaceMapping nextGrids =>
          ∃ failed : Finset (Fin (M + 1)),
            failed.Nonempty ∧
            (∀ k ∈ failed, ¬ ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ) ∧
            nextGrids = idnpRefineGrids G cellOf split (cumTimeGrid hDP)
              (failedSpaceMappingWaypoints (cumTimeGrid hDP) wDP failed)
        | .terminated xSeq uSeq T =>
          (∀ k : Fin (M + 1), ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ) ∧
            IsDiscHDPFeasible X U stepRel p x₀ T_min T_max tGrid emb xSeq uSeq T ∧
            ∀ i : Fin (N + 1), IsCompNonpos (g (xSeq i))
        | .refinedFromNLP nextGrids =>
          (∀ k : Fin (M + 1), ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ) ∧
            ∃ (xSeq : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
              (uSeq : Fin N → EuclideanSpace ℝ (Fin n_u)) (T : ℝ),
              IsDiscHDPFeasible X U stepRel p x₀ T_min T_max tGrid emb xSeq uSeq T ∧
              (∃ i : Fin (N + 1), ¬ IsCompNonpos (g (xSeq i))) ∧
              nextGrids = idnpRefineGrids G cellOf split (cumTimeGrid hDP)
                (collidingNLPWaypoints Ω g (cumTimeGrid hDP (Fin.last M)) T tGrid xSeq)) :=
  rfl

/-- Characterization of `Papers.arxiv_2311_03148.IsIDNPStep` on the space-mapping refinement
branch.
-/
@[simp, grind =]
lemma isIDNPStep_refinedFromSpaceMapping_iff {n_x n_u n_g n_p M N n_w n_v : ℕ} {C : Type*}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {tGrid : Fin (N + 1) → ℝ} {emb : Fin (M + 1) → Fin (N + 1)}
    {cellOf : EuclideanSpace ℝ (Fin n_w) → C}
    {split : C → Set (EuclideanSpace ℝ (Fin n_w))}
    {G : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    {wDP : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {vDP : Fin M → EuclideanSpace ℝ (Fin n_v)} {hDP : Fin M → ℝ}
    {nextGrids : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))} :
    IsIDNPStep X U W V Ω f_bar g stepRel p x₀ T_min T_max tGrid emb cellOf split
        G wDP vDP hDP (.refinedFromSpaceMapping nextGrids) ↔
      IsDiscDPFeasible W V Ω f_bar x₀ T_min T_max wDP vDP hDP ∧
        ∃ failed : Finset (Fin (M + 1)),
          failed.Nonempty ∧
          (∀ k ∈ failed, ¬ ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ) ∧
          nextGrids = idnpRefineGrids G cellOf split (cumTimeGrid hDP)
            (failedSpaceMappingWaypoints (cumTimeGrid hDP) wDP failed) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2311_03148.IsIDNPStep` on the termination branch. -/
@[simp, grind =]
lemma isIDNPStep_terminated_iff {n_x n_u n_g n_p M N n_w n_v : ℕ} {C : Type*}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {tGrid : Fin (N + 1) → ℝ} {emb : Fin (M + 1) → Fin (N + 1)}
    {cellOf : EuclideanSpace ℝ (Fin n_w) → C}
    {split : C → Set (EuclideanSpace ℝ (Fin n_w))}
    {G : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    {wDP : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {vDP : Fin M → EuclideanSpace ℝ (Fin n_v)} {hDP : Fin M → ℝ}
    {xSeq : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)}
    {uSeq : Fin N → EuclideanSpace ℝ (Fin n_u)} {T : ℝ} :
    IsIDNPStep X U W V Ω f_bar g stepRel p x₀ T_min T_max tGrid emb cellOf split
        G wDP vDP hDP (.terminated xSeq uSeq T) ↔
      IsDiscDPFeasible W V Ω f_bar x₀ T_min T_max wDP vDP hDP ∧
        (∀ k : Fin (M + 1), ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ) ∧
        IsDiscHDPFeasible X U stepRel p x₀ T_min T_max tGrid emb xSeq uSeq T ∧
        ∀ i : Fin (N + 1), IsCompNonpos (g (xSeq i)) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2311_03148.IsIDNPStep` on the NLP refinement branch. -/
@[simp, grind =]
lemma isIDNPStep_refinedFromNLP_iff {n_x n_u n_g n_p M N n_w n_v : ℕ} {C : Type*}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {tGrid : Fin (N + 1) → ℝ} {emb : Fin (M + 1) → Fin (N + 1)}
    {cellOf : EuclideanSpace ℝ (Fin n_w) → C}
    {split : C → Set (EuclideanSpace ℝ (Fin n_w))}
    {G : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    {wDP : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {vDP : Fin M → EuclideanSpace ℝ (Fin n_v)} {hDP : Fin M → ℝ}
    {nextGrids : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))} :
    IsIDNPStep X U W V Ω f_bar g stepRel p x₀ T_min T_max tGrid emb cellOf split
        G wDP vDP hDP (.refinedFromNLP nextGrids) ↔
      IsDiscDPFeasible W V Ω f_bar x₀ T_min T_max wDP vDP hDP ∧
        (∀ k : Fin (M + 1), ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ) ∧
        ∃ (xSeq : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
          (uSeq : Fin N → EuclideanSpace ℝ (Fin n_u)) (T : ℝ),
          IsDiscHDPFeasible X U stepRel p x₀ T_min T_max tGrid emb xSeq uSeq T ∧
          (∃ i : Fin (N + 1), ¬ IsCompNonpos (g (xSeq i))) ∧
          nextGrids = idnpRefineGrids G cellOf split (cumTimeGrid hDP)
            (collidingNLPWaypoints Ω g (cumTimeGrid hDP (Fin.last M)) T tGrid xSeq) :=
  Iff.rfl

/-- On both refinement branches of `Papers.arxiv_2311_03148.IsIDNPStep`, every current grid `G j`
is contained in `nextGrids j`. -/
theorem IsIDNPStep.grids_subset_next {n_x n_u n_g n_p M N n_w n_v : ℕ} {C : Type*}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {tGrid : Fin (N + 1) → ℝ} {emb : Fin (M + 1) → Fin (N + 1)}
    {cellOf : EuclideanSpace ℝ (Fin n_w) → C}
    {split : C → Set (EuclideanSpace ℝ (Fin n_w))}
    {G : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    {wDP : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {vDP : Fin M → EuclideanSpace ℝ (Fin n_v)} {hDP : Fin M → ℝ}
    {outcome : IDNPStepOutcome N n_x n_u M n_w}
    (h : IsIDNPStep X U W V Ω f_bar g stepRel p x₀ T_min T_max tGrid emb cellOf split
      G wDP vDP hDP outcome)
    {nextGrids : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    (h_ref : outcome = .refinedFromSpaceMapping nextGrids ∨
      outcome = .refinedFromNLP nextGrids)
    (j : Fin (M + 1)) :
    G j ⊆ nextGrids j := by
  rcases h_ref with rfl | rfl
  · rcases (isIDNPStep_refinedFromSpaceMapping_iff.mp h).2 with ⟨failed, _, _, rfl⟩
    exact subset_idnpRefineGrids G cellOf split _ _ j
  · rcases (isIDNPStep_refinedFromNLP_iff.mp h).2.2 with ⟨xSeq, uSeq, T, _, _, rfl⟩
    exact subset_idnpRefineGrids G cellOf split _ _ j

/-- On the space-mapping refinement branch of `Papers.arxiv_2311_03148.IsIDNPStep`, when `X` is
compact and nonempty and `Ω`, `g` are continuous on `X`, every failed waypoint `wDP k` has
strictly positive penalty `0 < penaltyFun X Ω g (wDP k)`. -/
theorem IsIDNPStep.penaltyFun_pos_of_refinedFromSpaceMapping
    {n_x n_u n_g n_p M N n_w n_v : ℕ} {C : Type*}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {tGrid : Fin (N + 1) → ℝ} {emb : Fin (M + 1) → Fin (N + 1)}
    {cellOf : EuclideanSpace ℝ (Fin n_w) → C}
    {split : C → Set (EuclideanSpace ℝ (Fin n_w))}
    {G : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    {wDP : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {vDP : Fin M → EuclideanSpace ℝ (Fin n_v)} {hDP : Fin M → ℝ}
    {nextGrids : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    (h : IsIDNPStep X U W V Ω f_bar g stepRel p x₀ T_min T_max tGrid emb cellOf split
      G wDP vDP hDP (.refinedFromSpaceMapping nextGrids))
    (hX : IsCompact X) (hne : X.Nonempty)
    (hΩ : ContinuousOn Ω X) (hg : ContinuousOn g X) :
    ∃ failed : Finset (Fin (M + 1)),
      failed.Nonempty ∧
      (∀ k ∈ failed, 0 < penaltyFun X Ω g (wDP k)) ∧
      nextGrids = idnpRefineGrids G cellOf split (cumTimeGrid hDP)
        (failedSpaceMappingWaypoints (cumTimeGrid hDP) wDP failed) := by
  rcases (isIDNPStep_refinedFromSpaceMapping_iff.mp h).2 with ⟨failed, hne_f, hinfeas, rfl⟩
  exact ⟨failed, hne_f, fun k hk ↦
    penaltyFun_pos_of_not_exists_isSpaceMappingFeasible hX hne hΩ hg (hinfeas k hk), rfl⟩

/-- When `0 < M`, any `refinedFromSpaceMapping` step of `IsIDNPStep` refines BOTH adjacent grids
`m.castSucc` and `m.succ` bracketing the timestamp of a failed DP waypoint `wDP k`. -/
theorem IsIDNPStep.exists_refined_pair_of_spaceMapping
    {n_x n_u n_g n_p M N n_w n_v : ℕ} {C : Type*}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {tGrid : Fin (N + 1) → ℝ} {emb : Fin (M + 1) → Fin (N + 1)}
    {cellOf : EuclideanSpace ℝ (Fin n_w) → C}
    {split : C → Set (EuclideanSpace ℝ (Fin n_w))}
    {G : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    {wDP : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {vDP : Fin M → EuclideanSpace ℝ (Fin n_v)} {hDP : Fin M → ℝ}
    {nextGrids : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    (h : IsIDNPStep X U W V Ω f_bar g stepRel p x₀ T_min T_max tGrid emb cellOf split
      G wDP vDP hDP (.refinedFromSpaceMapping nextGrids))
    (hM : 0 < M) :
    ∃ (k : Fin (M + 1)) (m : Fin M),
      (¬ ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ) ∧
      cumTimeGrid hDP k ∈
        Set.Icc (cumTimeGrid hDP m.castSucc) (cumTimeGrid hDP m.succ) ∧
      split (cellOf (wDP k)) ⊆ nextGrids m.castSucc ∧
      split (cellOf (wDP k)) ⊆ nextGrids m.succ := by
  rcases isIDNPStep_refinedFromSpaceMapping_iff.mp h with ⟨hdp, failed, ⟨k, hk⟩, hinfeas, rfl⟩
  have hh_nonneg := (mem_stepSeqSet_iff.mp (isDiscDPFeasible_iff.mp hdp).1).1
  have hτ_mono := cumTimeGrid_monotone hh_nonneg
  have hwp : (cumTimeGrid hDP k, wDP k) ∈
      failedSpaceMappingWaypoints (cumTimeGrid hDP) wDP failed :=
    (mem_failedSpaceMappingWaypoints_iff _ _ _ _).mpr ⟨k, hk, rfl⟩
  have hs := failedSpaceMappingWaypoints_time_mem_Icc (cumTimeGrid_zero hDP) hτ_mono hwp
  obtain ⟨m, hm_icc, hm0, hm1⟩ := exists_refined_pair_of_mem_waypoints G cellOf split
    (cumTimeGrid hDP) (failedSpaceMappingWaypoints (cumTimeGrid hDP) wDP failed)
    hM (cumTimeGrid_zero hDP) hτ_mono hwp hs
  exact ⟨k, m, hinfeas k hk, hm_icc, hm0, hm1⟩

/-- When `0 < M`, any `refinedFromNLP` step of `IsIDNPStep` extracts a colliding NLP waypoint
whose rescaled DP timestamp lies in `[0, cumTimeGrid hDP (Fin.last M)]` and refines BOTH
adjacent grids `m.castSucc` and `m.succ` bracketing it. -/
theorem IsIDNPStep.exists_refined_pair_of_nlp
    {n_x n_u n_g n_p M N n_w n_v : ℕ} {C : Type*}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {tGrid : Fin (N + 1) → ℝ} {emb : Fin (M + 1) → Fin (N + 1)}
    {cellOf : EuclideanSpace ℝ (Fin n_w) → C}
    {split : C → Set (EuclideanSpace ℝ (Fin n_w))}
    {G : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    {wDP : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {vDP : Fin M → EuclideanSpace ℝ (Fin n_v)} {hDP : Fin M → ℝ}
    {nextGrids : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    (h : IsIDNPStep X U W V Ω f_bar g stepRel p x₀ T_min T_max tGrid emb cellOf split
      G wDP vDP hDP (.refinedFromNLP nextGrids))
    (hM : 0 < M) :
    ∃ (xSeq : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
      (uSeq : Fin N → EuclideanSpace ℝ (Fin n_u)) (T : ℝ)
      (i : Fin (N + 1)) (m : Fin M),
      IsDiscHDPFeasible X U stepRel p x₀ T_min T_max tGrid emb xSeq uSeq T ∧
      ¬ IsCompNonpos (g (xSeq i)) ∧
      cumTimeGrid hDP (Fin.last M) * tGrid i / T ∈
        Set.Icc (cumTimeGrid hDP m.castSucc) (cumTimeGrid hDP m.succ) ∧
      split (cellOf (Ω (xSeq i))) ⊆ nextGrids m.castSucc ∧
      split (cellOf (Ω (xSeq i))) ⊆ nextGrids m.succ := by
  rcases isIDNPStep_refinedFromNLP_iff.mp h with
    ⟨hdp, _, xSeq, uSeq, T, hnlp, ⟨i, hcoll⟩, rfl⟩
  have hh_nonneg := (mem_stepSeqSet_iff.mp (isDiscDPFeasible_iff.mp hdp).1).1
  have hτ_mono := cumTimeGrid_monotone hh_nonneg
  have hτM_nonneg : 0 ≤ cumTimeGrid hDP (Fin.last M) :=
    cumTimeGrid_nonneg hh_nonneg (Fin.last M)
  rcases isDiscHDPFeasible_iff.mp hnlp with ⟨hT, _, ht0, htN, ht_mono, _, _, _, _⟩
  have hwp : (cumTimeGrid hDP (Fin.last M) * tGrid i / T, Ω (xSeq i)) ∈
      collidingNLPWaypoints Ω g (cumTimeGrid hDP (Fin.last M)) T tGrid xSeq :=
    (mem_collidingNLPWaypoints_iff _ _ _ _ _ _ _).mpr ⟨i, hcoll, rfl⟩
  have hs := collidingNLPWaypoints_time_mem_Icc hT hτM_nonneg ht0 htN ht_mono hwp
  obtain ⟨m, hm_icc, hm0, hm1⟩ := exists_refined_pair_of_mem_waypoints G cellOf split
    (cumTimeGrid hDP) (collidingNLPWaypoints Ω g (cumTimeGrid hDP (Fin.last M)) T tGrid xSeq)
    hM (cumTimeGrid_zero hDP) hτ_mono hwp hs
  exact ⟨xSeq, uSeq, T, i, m, hnlp, hcoll, hm_icc, hm0, hm1⟩

/-- **Soundness of terminated Algorithm 1 outputs**: when `IsIDNPStep` yields
`IDNPStepOutcome.terminated xSeq uSeq T` under explicit Euler dynamics `stepRel`, the returned
trajectory `(xSeq, uSeq, T)` satisfies `0 < T`, `T ∈ [T_min, T_max]`, initial condition
`xSeq 0 = x₀`, state and control bounds (`X, U`), explicit Euler transitions, waypoint constraints
`p j (xSeq (emb j)) = 0`, and collision avoidance `∀ i, IsCompNonpos (g (xSeq i))` (equivalently
`posPartVec (g (xSeq i)) = 0`). -/
theorem IsIDNPStep.terminated_sound {n_x n_u n_g n_p M N n_w n_v : ℕ} {C : Type*}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {tGrid : Fin (N + 1) → ℝ} {emb : Fin (M + 1) → Fin (N + 1)}
    {cellOf : EuclideanSpace ℝ (Fin n_w) → C}
    {split : C → Set (EuclideanSpace ℝ (Fin n_w))}
    {G : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    {wDP : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {vDP : Fin M → EuclideanSpace ℝ (Fin n_v)} {hDP : Fin M → ℝ}
    {xSeq : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)}
    {uSeq : Fin N → EuclideanSpace ℝ (Fin n_u)} {T : ℝ}
    (h : IsIDNPStep X U W V Ω f_bar g stepRel p x₀ T_min T_max tGrid emb cellOf split
      G wDP vDP hDP (.terminated xSeq uSeq T))
    (hstep : ∀ t₀ t₁ x u x', stepRel t₀ t₁ x u x' ↔ x' = x + (t₁ - t₀) • f x u) :
    0 < T ∧ T ∈ Set.Icc T_min T_max ∧ xSeq 0 = x₀ ∧
      (∀ i : Fin (N + 1), xSeq i ∈ X) ∧
      (∀ i : Fin N, uSeq i ∈ U) ∧
      (∀ i : Fin N, xSeq i.succ =
        xSeq i.castSucc + (tGrid i.succ - tGrid i.castSucc) • f (xSeq i.castSucc) (uSeq i)) ∧
      (∀ j : Fin (M + 1), p j (xSeq (emb j)) = 0) ∧
      (∀ i : Fin (N + 1), IsCompNonpos (g (xSeq i))) ∧
      ∀ i : Fin (N + 1), posPartVec (g (xSeq i)) = 0 := by
  rcases isIDNPStep_terminated_iff.mp h with ⟨_, _, h_nlp, h_coll⟩
  rcases isDiscHDPFeasible_iff.mp h_nlp with
    ⟨hT, hTIcc, _, _, _, hx0, hxX, hustep, hp⟩
  obtain ⟨heuler, hpos0⟩ := h_nlp.explicitEuler_of_isCompNonpos hstep h_coll
  exact ⟨hT, hTIcc, hx0, hxX, fun i ↦ (hustep i).1, heuler, hp, h_coll, hpos0⟩

/-- **Erratum witness for Algorithm 1 line 25**:
with `N = 1`, `M = 1`, `2D → 1D` projection `Ω(x₀, x₁) = x₀`, and circular obstacle centered at
the origin `g(x) = 1/4 - ‖x‖²`, the trajectory satisfies `IsDiscDPFeasible`, inverse space-mapping
feasibility at every DP waypoint `wDP k` (since `(0, 1)` lies on the fiber of `wDP 0 = (0)` and
avoids the obstacle), `IsDiscHDPFeasible` with explicit Euler dynamics, and the literal line 25
check `∀ i : Fin 2, 0 < i.1 → IsCompNonpos (g (xSeq i))`, yet `¬ IsCompNonpos (g (xSeq 0))` and
`¬ IsIDNPStep ... (.terminated xSeq uSeq T)`. -/
theorem erratum_algorithm1_skips_i0 :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}
    let U : Set (EuclideanSpace ℝ (Fin 1)) :=
      {u | u 0 ∈ Set.Icc (-2) 2}
    let W : Set (EuclideanSpace ℝ (Fin 1)) := {w | w 0 ∈ Set.Icc 0 1}
    let V : Set (EuclideanSpace ℝ (Fin 1)) := {v | v 0 ∈ Set.Icc (-2) 2}
    let Ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦ !₂[x 0]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun _ u ↦ !₂[1, u 0]
    let f_bar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ v ↦ v
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ !₂[1 / 4 - (x 0 ^ 2 + x 1 ^ 2)]
    let stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 2) → Prop :=
      fun t₀ t₁ x u x' ↦ x' = x + (t₁ - t₀) • f x u
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let wDP : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[1]]
    let vDP : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![!₂[1]]
    let hDP : Fin 1 → ℝ := ![1]
    let p : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun j z ↦ Ω z - wDP j
    let tGrid : Fin 2 → ℝ := ![0, 1]
    let emb : Fin 2 → Fin 2 := ![0, 1]
    let xSeq : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 1]]
    let uSeq : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![!₂[1]]
    let T : ℝ := 1
    let cellOf : EuclideanSpace ℝ (Fin 1) → Unit := fun _ ↦ ()
    let split : Unit → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ∅
    let G : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ {!₂[0], !₂[1]}
    IsDiscDPFeasible W V Ω f_bar x₀ (1 / 2) 2 wDP vDP hDP ∧
      (∀ k : Fin 2, ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ) ∧
      IsDiscHDPFeasible X U stepRel p x₀ (1 / 2) 2 tGrid emb xSeq uSeq T ∧
      (∀ i : Fin 2, 0 < i.1 → IsCompNonpos (g (xSeq i))) ∧
      ¬ IsCompNonpos (g (xSeq 0)) ∧
      ¬ IsIDNPStep X U W V Ω f_bar g stepRel p x₀ (1 / 2) 2 tGrid emb cellOf split
        G wDP vDP hDP (.terminated xSeq uSeq T) := by
  intro X U W V Ω f f_bar g stepRel x₀ wDP vDP hDP p tGrid emb xSeq uSeq T cellOf split G
  have hdp : IsDiscDPFeasible W V Ω f_bar x₀ (1 / 2) 2 wDP vDP hDP := by
    refine isDiscDPFeasible_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · refine mem_stepSeqSet_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i; dsimp [hDP]; norm_num
      · rw [Fin.sum_univ_one]; dsimp [hDP]; constructor <;> norm_num
    · ext r; fin_cases r; simp [wDP, Ω, x₀]
    · intro i; fin_cases i <;> simp only [W, Set.mem_ofPred_eq, Set.mem_Icc, wDP] <;> norm_num
    · intro i
      fin_cases i
      refine ⟨?_, ?_⟩
      · simp only [V, Set.mem_ofPred_eq, Set.mem_Icc, vDP]; norm_num
      · ext r; fin_cases r; rw [eulerStep_apply]; simp [wDP, vDP, hDP, f_bar]
  have hsm : ∀ k : Fin 2, ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ := by
    intro k
    fin_cases k
    · let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
      refine ⟨y, g y, isSpaceMappingFeasible_iff.mpr ⟨⟨?_, ?_⟩, ?_, fun r ↦ ?_⟩⟩
      · simp only [y, Matrix.cons_val_zero, Set.mem_Icc]; norm_num
      · simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc]; norm_num
      · ext r; fin_cases r; rfl
      · fin_cases r
        refine ⟨le_rfl, ?_⟩
        change (1 / 4 : ℝ) - (0 ^ 2 + 1 ^ 2) ≤ 0
        norm_num
    · let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
      refine ⟨y, g y, isSpaceMappingFeasible_iff.mpr ⟨⟨?_, ?_⟩, ?_, fun r ↦ ?_⟩⟩
      · simp only [y, Matrix.cons_val_zero, Set.mem_Icc]; norm_num
      · simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc]; norm_num
      · ext r; fin_cases r; rfl
      · fin_cases r
        refine ⟨le_rfl, ?_⟩
        change (1 / 4 : ℝ) - (1 ^ 2 + 1 ^ 2) ≤ 0
        norm_num
  have hnlp : IsDiscHDPFeasible X U stepRel p x₀ (1 / 2) 2 tGrid emb xSeq uSeq T := by
    refine isDiscHDPFeasible_iff.mpr ⟨by norm_num, ⟨by norm_num, by norm_num⟩, rfl, rfl,
      ?_, rfl, ?_, ?_, ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp [tGrid] at hab ⊢
    · intro i
      fin_cases i
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [xSeq] <;> norm_num
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [xSeq] <;> norm_num
    · intro i
      fin_cases i
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · dsimp [uSeq]; norm_num
      · dsimp [uSeq]; norm_num
      · ext r; fin_cases r <;> simp [xSeq, tGrid, uSeq, f]
    · intro j
      fin_cases j <;> ext r <;> fin_cases r <;> simp [p, Ω, xSeq, emb, wDP]
  have hlit : ∀ i : Fin 2, 0 < i.1 → IsCompNonpos (g (xSeq i)) := by
    intro i hi
    fin_cases i
    · exact False.elim (Nat.not_lt_zero 0 hi)
    · refine isCompNonpos_iff.mpr fun r ↦ ?_
      fin_cases r
      change (1 / 4 : ℝ) - (1 ^ 2 + 1 ^ 2) ≤ 0
      norm_num
  have h0_coll : ¬ IsCompNonpos (g (xSeq 0)) := by
    intro hle
    have h0 := isCompNonpos_iff.mp hle 0
    change (1 / 4 : ℝ) - (0 ^ 2 + 0 ^ 2) ≤ 0 at h0
    norm_num at h0
  refine ⟨hdp, hsm, hnlp, hlit, h0_coll, ?_⟩
  intro hstep
  exact h0_coll ((isIDNPStep_terminated_iff.mp hstep).2.2.2 0)

/-- **Concrete two-iteration `2D → 1D` execution witness** with `M = 1, N = 2`, state space
`[0, 2] × [0, 2]`, projection `Ω(x₀, x₁) = x₀`, and circular obstacle centered at `(1, 0)`:
- Iteration 0 uses `dyadicCell` (depth `1`) on bounding box `[0, 2]`: the coarse grid
  `G₀ = {!₂[0], !₂[2]}` leads to an NLP straight-line trajectory colliding at `(1, 0)`, so
  `IsIDNPStep` selects `refinedFromNLP G₁`, strictly expanding both `G₀ 0 ⊂ G₁ 0` and
  `G₀ 1 ⊂ G₁ 1` by splitting the enclosing dyadic cell `[1, 2]` around `(1, !₂[1])`;
- Iteration 1 operates on the refined grids `G₁` and returns `terminated xSeq₁ uSeq₁ T₁` via
  the collision-free detour `(0, 0) → (1, 1) → (2, 0)`. -/
theorem exists_idnp_two_iteration_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc 0 2 ∧ x 1 ∈ Set.Icc 0 2}
    let U : Set (EuclideanSpace ℝ (Fin 1)) :=
      {u | u 0 ∈ Set.Icc (-2) 2}
    let W : Set (EuclideanSpace ℝ (Fin 1)) := {w | w 0 ∈ Set.Icc 0 2}
    let V : Set (EuclideanSpace ℝ (Fin 1)) := {v | v 0 ∈ Set.Icc (-2) 2}
    let Ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦ !₂[x 0]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun _ u ↦ !₂[1, u 0]
    let f_bar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ v ↦ v
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ !₂[1 / 4 - ((x 0 - 1) ^ 2 + x 1 ^ 2)]
    let stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 2) → Prop :=
      fun t₀ t₁ x u x' ↦ x' = x + (t₁ - t₀) • f x u
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : CubeCell 1 :=
      { lower := !₂[0]
        upper := !₂[2]
        lower_lt := fun i ↦ by fin_cases i; norm_num }
    let cellOf : EuclideanSpace ℝ (Fin 1) → CubeCell 1 :=
      fun w ↦ dyadicCell B 1 (dyadicCellIdx B 1 w)
    let G₀ : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ {!₂[0], !₂[2]}
    let tGrid : Fin 3 → ℝ := ![0, 1, 2]
    let emb : Fin 2 → Fin 3 := ![0, 2]
    ∃ (G₁ : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)))
      (wDP₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (vDP₀ : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (hDP₀ : Fin 1 → ℝ)
      (wDP₁ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (vDP₁ : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (hDP₁ : Fin 1 → ℝ)
      (xSeq₁ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (uSeq₁ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (T₁ : ℝ),
      let p : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
        fun j z ↦ Ω z - wDP₀ j
      (∀ j : Fin 2, wDP₀ j ∈ G₀ j) ∧
      IsIDNPStep X U W V Ω f_bar g stepRel p x₀ 1 3 tGrid emb cellOf CubeCell.splitPoints
        G₀ wDP₀ vDP₀ hDP₀ (.refinedFromNLP G₁) ∧
      (∀ j : Fin 2, G₀ j ⊂ G₁ j) ∧
      (∀ j : Fin 2, (cellOf !₂[1]).midpoint ∈ G₁ j ∧ (cellOf !₂[1]).midpoint ∉ G₀ j) ∧
      (∀ j : Fin 2, wDP₁ j ∈ G₁ j) ∧
      IsIDNPStep X U W V Ω f_bar g stepRel p x₀ 1 3 tGrid emb cellOf CubeCell.splitPoints
        G₁ wDP₁ vDP₁ hDP₁ (.terminated xSeq₁ uSeq₁ T₁) ∧
      ∀ i : Fin 3, IsCompNonpos (g (xSeq₁ i)) := by
  intro X U W V Ω f f_bar g stepRel x₀ B cellOf G₀ tGrid emb
  let wDP : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[2]]
  let vDP : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![!₂[1]]
  let hDP : Fin 1 → ℝ := ![2]
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun j z ↦ Ω z - wDP j
  let xSeq₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[2, 0]]
  let uSeq₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[0]]
  let T₀ : ℝ := 2
  let G₁ : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
    idnpRefineGrids G₀ cellOf CubeCell.splitPoints (cumTimeGrid hDP)
      (collidingNLPWaypoints Ω g (cumTimeGrid hDP (Fin.last 1)) T₀ tGrid xSeq₀)
  let xSeq₁ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 1], !₂[2, 0]]
  let uSeq₁ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[1], !₂[-1]]
  let T₁ : ℝ := 2
  have hdp : IsDiscDPFeasible W V Ω f_bar x₀ 1 3 wDP vDP hDP := by
    refine isDiscDPFeasible_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · refine mem_stepSeqSet_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i; dsimp [hDP]; norm_num
      · rw [Fin.sum_univ_one]; dsimp [hDP]; constructor <;> norm_num
    · ext r; fin_cases r; simp [wDP, Ω, x₀]
    · intro i; fin_cases i <;> simp only [W, Set.mem_ofPred_eq, Set.mem_Icc, wDP] <;> norm_num
    · intro i
      fin_cases i
      refine ⟨?_, ?_⟩
      · simp only [V, Set.mem_ofPred_eq, Set.mem_Icc, vDP]; norm_num
      · ext r; fin_cases r; rw [eulerStep_apply]; simp [wDP, vDP, hDP, f_bar]
  have hsm : ∀ k : Fin 2, ∃ x σ, IsSpaceMappingFeasible X Ω g (wDP k) x σ := by
    intro k
    fin_cases k
    · let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
      refine ⟨y, g y, isSpaceMappingFeasible_iff.mpr ⟨⟨?_, ?_⟩, ?_, fun r ↦ ?_⟩⟩
      · simp only [y, Matrix.cons_val_zero, Set.mem_Icc]; norm_num
      · simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc]; norm_num
      · ext r; fin_cases r; rfl
      · fin_cases r; refine ⟨le_rfl, ?_⟩
        change (1 / 4 : ℝ) - ((0 - 1) ^ 2 + 0 ^ 2) ≤ 0; norm_num
    · let y : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
      refine ⟨y, g y, isSpaceMappingFeasible_iff.mpr ⟨⟨?_, ?_⟩, ?_, fun r ↦ ?_⟩⟩
      · simp only [y, Matrix.cons_val_zero, Set.mem_Icc]; norm_num
      · simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc]; norm_num
      · ext r; fin_cases r; rfl
      · fin_cases r; refine ⟨le_rfl, ?_⟩
        change (1 / 4 : ℝ) - ((2 - 1) ^ 2 + 0 ^ 2) ≤ 0; norm_num
  have ht_mono : Monotone tGrid := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [tGrid] at hab ⊢
  have hnlp₀ : IsDiscHDPFeasible X U stepRel p x₀ 1 3 tGrid emb xSeq₀ uSeq₀ T₀ := by
    refine isDiscHDPFeasible_iff.mpr ⟨by norm_num, ⟨by norm_num, by norm_num⟩, rfl, rfl,
      ht_mono, rfl, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [xSeq₀] <;> norm_num
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [xSeq₀] <;> norm_num
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [xSeq₀] <;> norm_num
    · intro i
      fin_cases i
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · dsimp [uSeq₀]; norm_num
        · dsimp [uSeq₀]; norm_num
        · ext r; fin_cases r <;> simp [xSeq₀, tGrid, uSeq₀, f]
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · dsimp [uSeq₀]; norm_num
        · dsimp [uSeq₀]; norm_num
        · ext r; fin_cases r <;> simp [xSeq₀, tGrid, uSeq₀, f]
    · intro j
      fin_cases j <;> ext r <;> fin_cases r <;> simp [p, Ω, xSeq₀, emb, wDP]
  have hcoll₀ : ¬ IsCompNonpos (g (xSeq₀ 1)) := by
    intro hle
    have h0 := isCompNonpos_iff.mp hle 0
    change (1 / 4 : ℝ) - ((1 - 1) ^ 2 + 0 ^ 2) ≤ 0 at h0
    norm_num at h0
  have hstep₀ :
      IsIDNPStep X U W V Ω f_bar g stepRel p x₀ 1 3 tGrid emb cellOf CubeCell.splitPoints
        G₀ wDP vDP hDP (.refinedFromNLP G₁) :=
    isIDNPStep_refinedFromNLP_iff.mpr ⟨hdp, hsm, xSeq₀, uSeq₀, T₀, hnlp₀, ⟨1, hcoll₀⟩, rfl⟩
  have hw₀_mem : ∀ j : Fin 2, wDP j ∈ G₀ j := by
    intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hτ_last : cumTimeGrid hDP (Fin.last 1) = 2 := by
    rw [cumTimeGrid_last, Fin.sum_univ_one]
    rfl
  let w1 : EuclideanSpace ℝ (Fin 1) := !₂[1]
  have hwp_mem : (1, w1) ∈
      collidingNLPWaypoints Ω g (cumTimeGrid hDP (Fin.last 1)) T₀ tGrid xSeq₀ := by
    refine (mem_collidingNLPWaypoints_iff _ _ _ _ _ _ _).mpr ⟨1, hcoll₀, ?_⟩
    have htime : cumTimeGrid hDP (Fin.last 1) * tGrid 1 / T₀ = 1 := by
      rw [hτ_last]
      change (2 : ℝ) * 1 / 2 = 1
      norm_num
    have hΩ1 : Ω (xSeq₀ 1) = w1 := by
      ext r; fin_cases r; rfl
    rw [htime, hΩ1]
  have hsplit_pair : ∀ j : Fin 2,
      CubeCell.splitPoints (cellOf w1) ⊆ G₁ j := by
    have hτ_mono : Monotone (cumTimeGrid hDP) :=
      cumTimeGrid_monotone (mem_stepSeqSet_iff.mp (isDiscDPFeasible_iff.mp hdp).1).1
    have hhs : (1 : ℝ) ∈ Set.Icc 0 (cumTimeGrid hDP (Fin.last 1)) := by
      rw [hτ_last]; constructor <;> norm_num
    obtain ⟨k, _, hk0, hk1⟩ := exists_refined_pair_of_mem_waypoints G₀ cellOf CubeCell.splitPoints
      (cumTimeGrid hDP) (collidingNLPWaypoints Ω g (cumTimeGrid hDP (Fin.last 1)) T₀ tGrid xSeq₀)
      Nat.one_pos (cumTimeGrid_zero hDP) hτ_mono hwp_mem hhs
    have hk_eq : k = 0 := Subsingleton.elim k 0
    subst hk_eq
    intro j
    fin_cases j
    · exact hk0
    · exact hk1
  have hidx_eq : (dyadicCellIdx B 1 w1 0).1 = 1 := by
    rw [dyadicCellIdx_val_def]
    have hfl : Nat.floor ((w1 0 - B.lower 0) / (B.upper 0 - B.lower 0) * (2 : ℝ) ^ 1) = 1 := by
      have hval : (w1 0 - B.lower 0) / (B.upper 0 - B.lower 0) * (2 : ℝ) ^ 1 = (1 : ℝ) := by
        simp only [w1, B, Matrix.cons_val_zero]
        norm_num
      rw [hval]
      exact Nat.floor_one
    rw [hfl]
    norm_num
  have hmid_eq : (cellOf w1).midpoint 0 = 3 / 2 := by
    simp only [cellOf, CubeCell.midpoint_apply, dyadicCell_lower_apply, dyadicCell_upper_apply,
      B, Matrix.cons_val_zero]
    rw [hidx_eq]
    norm_num
  have hmid_not_G₀ : ∀ j : Fin 2, (cellOf w1).midpoint ∉ G₀ j := by
    intro j hmem
    rcases hmem with h0 | h2
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      rw [hmid_eq] at hc
      simp only [Matrix.cons_val_zero] at hc
      norm_num at hc
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h2
      rw [hmid_eq] at hc
      simp only [Matrix.cons_val_zero] at hc
      norm_num at hc
  have hmid_mem_G₁ : ∀ j : Fin 2, (cellOf w1).midpoint ∈ G₁ j := fun j ↦
    hsplit_pair j (CubeCell.midpoint_mem_splitPoints (cellOf w1))
  have hG_strict : ∀ j : Fin 2, G₀ j ⊂ G₁ j := fun j ↦ by
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨subset_idnpRefineGrids G₀ cellOf CubeCell.splitPoints _ _ j, fun heq ↦ ?_⟩
    exact hmid_not_G₀ j (heq ▸ hmid_mem_G₁ j)
  have hw₁_mem : ∀ j : Fin 2, wDP j ∈ G₁ j := fun j ↦
    subset_idnpRefineGrids G₀ cellOf CubeCell.splitPoints _ _ j (hw₀_mem j)
  have hnlp₁ : IsDiscHDPFeasible X U stepRel p x₀ 1 3 tGrid emb xSeq₁ uSeq₁ T₁ := by
    refine isDiscHDPFeasible_iff.mpr ⟨by norm_num, ⟨by norm_num, by norm_num⟩, rfl, rfl,
      ht_mono, rfl, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [xSeq₁] <;> norm_num
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [xSeq₁] <;> norm_num
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [xSeq₁] <;> norm_num
    · intro i
      fin_cases i
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · dsimp [uSeq₁]; norm_num
        · dsimp [uSeq₁]; norm_num
        · ext r; fin_cases r <;> simp [xSeq₁, tGrid, uSeq₁, f]
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · dsimp [uSeq₁]; norm_num
        · dsimp [uSeq₁]; norm_num
        · ext r; fin_cases r <;> simp [xSeq₁, tGrid, uSeq₁, f]; norm_num
    · intro j
      fin_cases j <;> ext r <;> fin_cases r <;> simp [p, Ω, xSeq₁, emb, wDP]
  have hcoll₁ : ∀ i : Fin 3, IsCompNonpos (g (xSeq₁ i)) := by
    intro i
    refine isCompNonpos_iff.mpr fun r ↦ ?_
    fin_cases r
    fin_cases i
    · change (1 / 4 : ℝ) - ((0 - 1) ^ 2 + 0 ^ 2) ≤ 0; norm_num
    · change (1 / 4 : ℝ) - ((1 - 1) ^ 2 + 1 ^ 2) ≤ 0; norm_num
    · change (1 / 4 : ℝ) - ((2 - 1) ^ 2 + 0 ^ 2) ≤ 0; norm_num
  have hstep₁ :
      IsIDNPStep X U W V Ω f_bar g stepRel p x₀ 1 3 tGrid emb cellOf CubeCell.splitPoints
        G₁ wDP vDP hDP (.terminated xSeq₁ uSeq₁ T₁) :=
    isIDNPStep_terminated_iff.mpr ⟨hdp, hsm, hnlp₁, hcoll₁⟩
  exact ⟨G₁, wDP, vDP, hDP, wDP, vDP, hDP, xSeq₁, uSeq₁, T₁, hw₀_mem, hstep₀, hG_strict,
    fun j ↦ ⟨hmid_mem_G₁ j, hmid_not_G₀ j⟩, hw₁_mem, hstep₁, hcoll₁⟩

end AlgorithmOne

end Papers.arxiv_2311_03148
