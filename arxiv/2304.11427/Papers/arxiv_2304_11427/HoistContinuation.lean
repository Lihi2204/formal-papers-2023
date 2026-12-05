module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianci Huang, Charles Naudet, Matthew J.
   Zahr, "High-order implicit shock tracking boundary conditions for flows with parametrized
   shocks", arXiv:2304.11427 (v1), https://arxiv.org/abs/2304.11427v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton
public import Papers.arxiv_2304_11427.HoistOptimization

/-!
# Parametrized Shock Tracking, Many-Query Analysis, and Continuation

This module formalizes under standard Lean axioms the parametrized lead-shock many-query
analysis, fixed-mesh Newton–Raphson flow polishing, and early-terminated parameter continuation
solver of Huang, Naudet, and Zahr (`arXiv:2304.11427v1`) on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ (Fin N)`.

## Main declarations

- **Parametrized setting and solver operator**:
  `paramHoistFeasibleSet`, `hoistSolSet`, `r_eq_zero_of_mem_hoistSolSet`,
  `mem_hoistSolSet_of_isHoistGlobalMin`, `IsHoistSolverOp`.
- **Sequential many-query recurrence and optional fixed-mesh DG solve**:
  `manyQueryStep`, `manyQueryTrajectory`, `manyQueryTrajectory_mem_solSet`,
  `manyQueryTrajectory_feasible_of_isHoistSolverOp`, `alg1StageStep`, `alg1ManyQueryTrajectory`,
  `alg1ManyQueryTrajectory_id`, `alg1ManyQueryTrajectory_eq_manyQueryTrajectory_of_isHoistSolverOp`,
  `tendsto_alg1StageStep_fixedMeshNewtonIter`.
- **Fixed-mesh Newton–Raphson iteration and Q-superlinear convergence**:
  `fixedMeshNewtonStep`, `fixedMeshNewtonIter`, `fixedMeshNewtonStep_eq_self_iff`,
  `fixedMeshNewtonIter_eq_self_of_eq_zero`, `norm_fixedMeshNewtonStep_sub_le`,
  `tendsto_fixedMeshNewtonIter`, `convergesQSuperlinearlyTo_fixedMeshNewtonIter`.
- **Early-termination operator $\Upsilon_{n,\xi}$ and parameter continuation solver**:
  `MeetsRelTol`, `earlyStopIndex`, `approxHoistOp`, `earlyStopIndex_le`,
  `not_meetsRelTol_of_lt_earlyStopIndex`, `meetsRelTol_approxHoistOp_of_exists`,
  `earlyStopIndex_eq_of_forall_not`, `approxHoistOp_eq_of_forall_not`, `one_le_earlyStopIndex`,
  `earlyStopIndex_mono`, `meetsRelTol_approxHoistOp_of_contraction`, `alg2IntermTrajectory`,
  `alg2Continuation`, `alg2TotalIterations`, `alg2IntermTrajectory_stop_or_max`,
  `alg2IntermTrajectory_meetsRelTol_of_contraction`,
  `convergesQSuperlinearlyTo_alg2Continuation_newton`, `alg2TotalIterations_le_budget`,
  `alg2_budget_le_uniform`, `alg2_budget_lt_uniform`.

## Source correspondence

- `arXiv:2304.11427v1`, `bndmov_solve.tex`:
  - : `paramHoistFeasibleSet`, `hoistSolSet`,
    `r_eq_zero_of_mem_hoistSolSet`, `mem_hoistSolSet_of_isHoistGlobalMin`, `IsHoistSolverOp`.
  -  and : `manyQueryStep`, `manyQueryTrajectory`,
    `manyQueryTrajectory_mem_solSet`, `manyQueryTrajectory_feasible_of_isHoistSolverOp`,
    `alg1StageStep`, `alg1ManyQueryTrajectory`, `alg1ManyQueryTrajectory_id`,
    `alg1ManyQueryTrajectory_eq_manyQueryTrajectory_of_isHoistSolverOp`.
  - : `fixedMeshNewtonStep`, `fixedMeshNewtonIter`,
    `fixedMeshNewtonStep_eq_self_iff`, `fixedMeshNewtonIter_eq_self_of_eq_zero`,
    `norm_fixedMeshNewtonStep_sub_le`, `tendsto_fixedMeshNewtonIter`,
    `convergesQSuperlinearlyTo_fixedMeshNewtonIter`, `tendsto_alg1StageStep_fixedMeshNewtonIter`.
  -  and : `MeetsRelTol`, `earlyStopIndex`,
    `approxHoistOp`, `earlyStopIndex_le`, `not_meetsRelTol_of_lt_earlyStopIndex`,
    `meetsRelTol_approxHoistOp_of_exists`, `earlyStopIndex_eq_of_forall_not`,
    `approxHoistOp_eq_of_forall_not`, `one_le_earlyStopIndex`, `earlyStopIndex_mono`,
    `meetsRelTol_approxHoistOp_of_contraction`, `alg2IntermTrajectory`, `alg2Continuation`,
    `alg2TotalIterations`, `alg2IntermTrajectory_stop_or_max`,
    `alg2IntermTrajectory_meetsRelTol_of_contraction`,
    `convergesQSuperlinearlyTo_alg2Continuation_newton`, `alg2TotalIterations_le_budget`,
    `alg2_budget_le_uniform`, `alg2_budget_lt_uniform`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2304_11427

/-! ### 1. Parametrized Setting, Many-Query Solver, and Fixed-Mesh Newton Update -/

/-- Parametrized discrete DG feasible set at parameter vector `μ`. -/
def paramHoistFeasibleSet {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (μ : EuclideanSpace ℝ (Fin Nμ)) :
    Set (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :=
  hoistFeasibleSet (fun u x ↦ r u x μ) ϕ

lemma paramHoistFeasibleSet_def {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (μ : EuclideanSpace ℝ (Fin Nμ)) :
    paramHoistFeasibleSet r ϕ μ = hoistFeasibleSet (fun u x ↦ r u x μ) ϕ := by rfl

@[simp, grind =]
lemma mem_paramHoistFeasibleSet_iff {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {μ : EuclideanSpace ℝ (Fin Nμ)}
    {z : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)} :
    z ∈ paramHoistFeasibleSet r ϕ μ ↔ r z.1 (ϕ z.2) μ = 0 := by
  rw [paramHoistFeasibleSet, mem_hoistFeasibleSet_iff]

/-- Parametrized HOIST solution set `(u_μ^⋆, y_μ^⋆)` consisting of local minimizers of the
parametrized HOIST optimization problem at parameter `μ`. -/
def hoistSolSet {Nu Ny Nx Nu' Ne Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (κ : ℝ) (μ : EuclideanSpace ℝ (Fin Nμ)) :
    Set (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :=
  { zStar | IsHoistLocalMin (fun u x ↦ r u x μ) (fun u x ↦ R u x μ) Rmsh ϕ κ zStar }

lemma hoistSolSet_def {Nu Ny Nx Nu' Ne Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (κ : ℝ) (μ : EuclideanSpace ℝ (Fin Nμ)) :
    hoistSolSet r R Rmsh ϕ κ μ =
      { zStar | IsHoistLocalMin (fun u x ↦ r u x μ) (fun u x ↦ R u x μ) Rmsh ϕ κ zStar } := by rfl

/-- Every element of `hoistSolSet` satisfies exact discrete conservation-law feasibility. -/
theorem r_eq_zero_of_mem_hoistSolSet {Nu Ny Nx Nu' Ne Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu')}
    {Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {κ : ℝ} {μ : EuclideanSpace ℝ (Fin Nμ)}
    {zStar : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    (hz : zStar ∈ hoistSolSet r R Rmsh ϕ κ μ) :
    r zStar.1 (ϕ zStar.2) μ = 0 := by
  exact hz.r_eq_zero

/-- Every global minimizer of the parametrized HOIST problem belongs to `hoistSolSet`. -/
theorem mem_hoistSolSet_of_isHoistGlobalMin {Nu Ny Nx Nu' Ne Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu')}
    {Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {κ : ℝ} {μ : EuclideanSpace ℝ (Fin Nμ)}
    {zStar : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    (hz : IsHoistGlobalMin (fun u x ↦ r u x μ) (fun u x ↦ R u x μ) Rmsh ϕ κ zStar) :
    zStar ∈ hoistSolSet r R Rmsh ϕ κ μ := by
  exact hz.isHoistLocalMin

/-- Specification of a parametrized HOIST solver operator `Upsilon` mapping any starting guess
`(u0, y0)` and admissible parameter `μ ∈ Dcal` into `solSet μ`. -/
def IsHoistSolverOp {Nu Ny Nμ : ℕ}
    (Dcal : Set (EuclideanSpace ℝ (Fin Nμ)))
    (solSet : EuclideanSpace ℝ (Fin Nμ) →
      Set (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)))
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) : Prop :=
  ∀ u0 y0, ∀ μ ∈ Dcal, Upsilon u0 y0 μ ∈ solSet μ

lemma isHoistSolverOp_def {Nu Ny Nμ : ℕ}
    (Dcal : Set (EuclideanSpace ℝ (Fin Nμ)))
    (solSet : EuclideanSpace ℝ (Fin Nμ) →
      Set (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)))
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    IsHoistSolverOp Dcal solSet Upsilon =
      (∀ u0 y0, ∀ μ ∈ Dcal, Upsilon u0 y0 μ ∈ solSet μ) := by rfl

@[simp, grind =]
lemma isHoistSolverOp_iff {Nu Ny Nμ : ℕ}
    {Dcal : Set (EuclideanSpace ℝ (Fin Nμ))}
    {solSet : EuclideanSpace ℝ (Fin Nμ) →
      Set (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))}
    {Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)} :
    IsHoistSolverOp Dcal solSet Upsilon ↔ ∀ u0 y0, ∀ μ ∈ Dcal, Upsilon u0 y0 μ ∈ solSet μ := by
  rfl

/-- Single sequential many-query step evaluating `Upsilon` from the previous state `zPrev`. -/
def manyQueryStep {Nu Ny Nμ : ℕ}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (zPrev : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (μ : EuclideanSpace ℝ (Fin Nμ)) :
    EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) :=
  Upsilon zPrev.1 zPrev.2 μ

lemma manyQueryStep_def {Nu Ny Nμ : ℕ}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (zPrev : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (μ : EuclideanSpace ℝ (Fin Nμ)) :
    manyQueryStep Upsilon zPrev μ = Upsilon zPrev.1 zPrev.2 μ := by rfl

/-- Sequential many-query trajectory across an ordered parameter tuple `Ξ : Fin (N + 1) → P`,
initialized at the reduced-mesh solution `z1Star` for `Ξ 0`. -/
def manyQueryTrajectory {Nu Ny Nμ N : ℕ}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (Ξ : Fin (N + 1) → EuclideanSpace ℝ (Fin Nμ))
    (z1Star : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) :=
  Fin.induction z1Star (fun k zPrev ↦ manyQueryStep Upsilon zPrev (Ξ k.succ))

lemma manyQueryTrajectory_def {Nu Ny Nμ N : ℕ}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (Ξ : Fin (N + 1) → EuclideanSpace ℝ (Fin Nμ))
    (z1Star : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    manyQueryTrajectory Upsilon Ξ z1Star =
      Fin.induction z1Star (fun k zPrev ↦ manyQueryStep Upsilon zPrev (Ξ k.succ)) := by rfl

@[simp, grind =]
lemma manyQueryTrajectory_zero {Nu Ny Nμ N : ℕ}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (Ξ : Fin (N + 1) → EuclideanSpace ℝ (Fin Nμ))
    (z1Star : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    manyQueryTrajectory Upsilon Ξ z1Star 0 = z1Star := by rfl

@[simp, grind =]
lemma manyQueryTrajectory_succ {Nu Ny Nμ N : ℕ}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (Ξ : Fin (N + 1) → EuclideanSpace ℝ (Fin Nμ))
    (z1Star : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) (k : Fin N) :
    manyQueryTrajectory Upsilon Ξ z1Star k.succ =
      manyQueryStep Upsilon (manyQueryTrajectory Upsilon Ξ z1Star (Fin.castSucc k)) (Ξ k.succ) := by
  exact Fin.induction_succ _ _ k

/-- Solution-set invariance of `manyQueryTrajectory` across all parameters in `Ξ`. -/
theorem manyQueryTrajectory_mem_solSet {Nu Ny Nμ N : ℕ}
    {Dcal : Set (EuclideanSpace ℝ (Fin Nμ))}
    {solSet : EuclideanSpace ℝ (Fin Nμ) →
      Set (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))}
    {Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {Ξ : Fin (N + 1) → EuclideanSpace ℝ (Fin Nμ)}
    {z1Star : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    (hOp : IsHoistSolverOp Dcal solSet Upsilon)
    (hΞ : ∀ k : Fin (N + 1), Ξ k ∈ Dcal)
    (hz1 : z1Star ∈ solSet (Ξ 0)) :
    ∀ k : Fin (N + 1), manyQueryTrajectory Upsilon Ξ z1Star k ∈ solSet (Ξ k) := by
  intro k
  refine Fin.induction hz1 (fun i _ ↦ ?_) k
  rw [manyQueryTrajectory_succ, manyQueryStep_def]
  exact hOp _ _ (Ξ i.succ) (hΞ i.succ)

/-- Every stage of `manyQueryTrajectory` under a parametrized HOIST solver operator belongs to
`hoistSolSet` and satisfies exact discrete conservation-law feasibility without requiring an
auxiliary fixed-mesh solve. -/
theorem manyQueryTrajectory_feasible_of_isHoistSolverOp {Nu Ny Nx Nu' Ne Nμ N : ℕ}
    {Dcal : Set (EuclideanSpace ℝ (Fin Nμ))}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu')}
    {Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {κ : ℝ}
    {Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {Ξ : Fin (N + 1) → EuclideanSpace ℝ (Fin Nμ)}
    {z1Star : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    (hOp : IsHoistSolverOp Dcal (hoistSolSet r R Rmsh ϕ κ) Upsilon)
    (hΞ : ∀ k : Fin (N + 1), Ξ k ∈ Dcal)
    (hz1 : z1Star ∈ hoistSolSet r R Rmsh ϕ κ (Ξ 0)) (k : Fin (N + 1)) :
    manyQueryTrajectory Upsilon Ξ z1Star k ∈ hoistSolSet r R Rmsh ϕ κ (Ξ k) ∧
      r (manyQueryTrajectory Upsilon Ξ z1Star k).1
        (ϕ (manyQueryTrajectory Upsilon Ξ z1Star k).2) (Ξ k) = 0 := by
  have hmem := manyQueryTrajectory_mem_solSet hOp hΞ hz1 k
  exact ⟨hmem, r_eq_zero_of_mem_hoistSolSet hmem⟩

/-- Single many-query stage incorporating the post-HOIST fixed-mesh DG solve
`fixedSolve y_k^⋆ μ_k u_k^⋆` while preserving the shock-aligned mesh DoFs `y_k^⋆`. -/
def alg1StageStep {Nu Ny Nμ : ℕ}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (fixedSolve : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nu))
    (zPrev : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (μ : EuclideanSpace ℝ (Fin Nμ)) :
    EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) :=
  let zHoist := Upsilon zPrev.1 zPrev.2 μ
  (fixedSolve zHoist.2 μ zHoist.1, zHoist.2)

lemma alg1StageStep_def {Nu Ny Nμ : ℕ}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (fixedSolve : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nu))
    (zPrev : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (μ : EuclideanSpace ℝ (Fin Nμ)) :
    alg1StageStep Upsilon fixedSolve zPrev μ =
      (fixedSolve (Upsilon zPrev.1 zPrev.2 μ).2 μ (Upsilon zPrev.1 zPrev.2 μ).1,
        (Upsilon zPrev.1 zPrev.2 μ).2) := by rfl

/-- Full sequential many-query trajectory with fixed-mesh DG polishing at every parameter stage
`k ≥ 1`. -/
def alg1ManyQueryTrajectory {Nu Ny Nμ N : ℕ}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (fixedSolve : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nu))
    (Ξ : Fin (N + 1) → EuclideanSpace ℝ (Fin Nμ))
    (z1Star : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) :=
  Fin.induction z1Star (fun k zPrev ↦ alg1StageStep Upsilon fixedSolve zPrev (Ξ k.succ))

@[simp, grind =]
lemma alg1ManyQueryTrajectory_zero {Nu Ny Nμ N : ℕ}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (fixedSolve : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nu))
    (Ξ : Fin (N + 1) → EuclideanSpace ℝ (Fin Nμ))
    (z1Star : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    alg1ManyQueryTrajectory Upsilon fixedSolve Ξ z1Star 0 = z1Star := by rfl

@[simp, grind =]
lemma alg1ManyQueryTrajectory_succ {Nu Ny Nμ N : ℕ}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (fixedSolve : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nu))
    (Ξ : Fin (N + 1) → EuclideanSpace ℝ (Fin Nμ))
    (z1Star : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) (k : Fin N) :
    alg1ManyQueryTrajectory Upsilon fixedSolve Ξ z1Star k.succ =
      alg1StageStep Upsilon fixedSolve
        (alg1ManyQueryTrajectory Upsilon fixedSolve Ξ z1Star (Fin.castSucc k)) (Ξ k.succ) := by
  exact Fin.induction_succ _ _ k

/-- When the optional fixed-mesh solve is the identity `fun _ _ u ↦ u`, `alg1ManyQueryTrajectory`
reduces identically to `manyQueryTrajectory`. -/
@[simp, grind =]
theorem alg1ManyQueryTrajectory_id {Nu Ny Nμ N : ℕ}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (Ξ : Fin (N + 1) → EuclideanSpace ℝ (Fin Nμ))
    (z1Star : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    alg1ManyQueryTrajectory Upsilon (fun _ _ u ↦ u) Ξ z1Star =
      manyQueryTrajectory Upsilon Ξ z1Star := by rfl

/-- Single Newton–Raphson step on the fixed-mesh DG flow residual `u ↦ r u (ϕ yStar) μ` via
`NumericalAnalysis.NonlinearEquations.newtonStep`. -/
noncomputable def fixedMeshNewtonStep {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu)))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (yStar : EuclideanSpace ℝ (Fin Ny)) (μ : EuclideanSpace ℝ (Fin Nμ))
    (u : EuclideanSpace ℝ (Fin Nu)) : EuclideanSpace ℝ (Fin Nu) :=
  NumericalAnalysis.NonlinearEquations.newtonStep
    (fun w ↦ Jr w (ϕ yStar) μ) (fun w ↦ r w (ϕ yStar) μ) u

lemma fixedMeshNewtonStep_def {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu)))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (yStar : EuclideanSpace ℝ (Fin Ny)) (μ : EuclideanSpace ℝ (Fin Nμ))
    (u : EuclideanSpace ℝ (Fin Nu)) :
    fixedMeshNewtonStep r Jr ϕ yStar μ u =
      NumericalAnalysis.NonlinearEquations.newtonStep
        (fun w ↦ Jr w (ϕ yStar) μ) (fun w ↦ r w (ϕ yStar) μ) u := by rfl

/-- Fixed-mesh Newton–Raphson iterate sequence starting from the HOIST flow output `u0`. -/
noncomputable def fixedMeshNewtonIter {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu)))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (yStar : EuclideanSpace ℝ (Fin Ny)) (μ : EuclideanSpace ℝ (Fin Nμ))
    (u0 : EuclideanSpace ℝ (Fin Nu)) (k : ℕ) : EuclideanSpace ℝ (Fin Nu) :=
  NumericalAnalysis.NonlinearEquations.newtonIter
    (fun w ↦ Jr w (ϕ yStar) μ) (fun w ↦ r w (ϕ yStar) μ) u0 k

lemma fixedMeshNewtonIter_def {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu)))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (yStar : EuclideanSpace ℝ (Fin Ny)) (μ : EuclideanSpace ℝ (Fin Nμ))
    (u0 : EuclideanSpace ℝ (Fin Nu)) (k : ℕ) :
    fixedMeshNewtonIter r Jr ϕ yStar μ u0 k =
      NumericalAnalysis.NonlinearEquations.newtonIter
        (fun w ↦ Jr w (ϕ yStar) μ) (fun w ↦ r w (ϕ yStar) μ) u0 k := by rfl

@[simp, grind =]
lemma fixedMeshNewtonIter_zero {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu)))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (yStar : EuclideanSpace ℝ (Fin Ny)) (μ : EuclideanSpace ℝ (Fin Nμ))
    (u0 : EuclideanSpace ℝ (Fin Nu)) :
    fixedMeshNewtonIter r Jr ϕ yStar μ u0 0 = u0 := by rfl

@[simp, grind =]
lemma fixedMeshNewtonIter_succ {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu)))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (yStar : EuclideanSpace ℝ (Fin Ny)) (μ : EuclideanSpace ℝ (Fin Nμ))
    (u0 : EuclideanSpace ℝ (Fin Nu)) (k : ℕ) :
    fixedMeshNewtonIter r Jr ϕ yStar μ u0 (k + 1) =
      fixedMeshNewtonStep r Jr ϕ yStar μ (fixedMeshNewtonIter r Jr ϕ yStar μ u0 k) := by
  exact NumericalAnalysis.NonlinearEquations.newtonIter_succ _ _ u0 k

/-- Fixed-point characterization of `fixedMeshNewtonStep`: `u` is a fixed point iff
`r u (ϕ yStar) μ = 0`. -/
theorem fixedMeshNewtonStep_eq_self_iff {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu))}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {yStar : EuclideanSpace ℝ (Fin Ny)} {μ : EuclideanSpace ℝ (Fin Nμ)}
    {u : EuclideanSpace ℝ (Fin Nu)} :
    fixedMeshNewtonStep r Jr ϕ yStar μ u = u ↔ r u (ϕ yStar) μ = 0 := by
  exact NumericalAnalysis.NonlinearEquations.newtonStep_eq_self_iff

/-- Any exact fixed-mesh DG root `r u (ϕ yStar) μ = 0` is a fixed point of `fixedMeshNewtonIter`
for every iteration count `m`. -/
theorem fixedMeshNewtonIter_eq_self_of_eq_zero {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    (Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu)))
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {yStar : EuclideanSpace ℝ (Fin Ny)} {μ : EuclideanSpace ℝ (Fin Nμ)}
    {u : EuclideanSpace ℝ (Fin Nu)} (hroot : r u (ϕ yStar) μ = 0) (m : ℕ) :
    fixedMeshNewtonIter r Jr ϕ yStar μ u m = u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [fixedMeshNewtonIter_succ, ih, fixedMeshNewtonStep_eq_self_iff]
    exact hroot

/-- Local single-step quadratic error bound for the fixed-mesh Newton update around a nonsingular
DG root `uStar` satisfying `r uStar (ϕ yStar) μ = 0`. -/
theorem norm_fixedMeshNewtonStep_sub_le {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu))}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {yStar : EuclideanSpace ℝ (Fin Ny)} {μ : EuclideanSpace ℝ (Fin Nμ)}
    {uStar : EuclideanSpace ℝ (Fin Nu)} {rad M : ℝ} {L : ℝ≥0}
    (hroot : r uStar (ϕ yStar) μ = 0)
    (hF : ∀ w ∈ closedBall uStar rad,
      HasFDerivAt (fun v ↦ r v (ϕ yStar) μ)
        (Jr w (ϕ yStar) μ : EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) w)
    (hJ : LipschitzOnWith L
      (fun w ↦ (Jr w (ϕ yStar) μ : EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu)))
      (closedBall uStar rad))
    {u : EuclideanSpace ℝ (Fin Nu)} (hu : u ∈ closedBall uStar rad)
    (hM : ‖((Jr u (ϕ yStar) μ).symm :
      EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu))‖ ≤ M) :
    ‖fixedMeshNewtonStep r Jr ϕ yStar μ u - uStar‖ ≤ (M * (L : ℝ) / 2) * ‖u - uStar‖ ^ 2 := by
  exact NumericalAnalysis.NonlinearEquations.norm_newtonStep_sub_le hroot hF hJ hu hM

/-- Topological convergence of `fixedMeshNewtonIter` to `uStar` inside Newton's quadratic basin. -/
theorem tendsto_fixedMeshNewtonIter {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu))}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {yStar : EuclideanSpace ℝ (Fin Ny)} {μ : EuclideanSpace ℝ (Fin Nμ)}
    {uStar : EuclideanSpace ℝ (Fin Nu)} {rad M : ℝ} {L : ℝ≥0}
    (hroot : r uStar (ϕ yStar) μ = 0)
    (hF : ∀ w ∈ closedBall uStar rad,
      HasFDerivAt (fun v ↦ r v (ϕ yStar) μ)
        (Jr w (ϕ yStar) μ : EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) w)
    (hJ : LipschitzOnWith L
      (fun w ↦ (Jr w (ϕ yStar) μ : EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu)))
      (closedBall uStar rad))
    (hM : ∀ w ∈ closedBall uStar rad, ‖((Jr w (ϕ yStar) μ).symm :
      EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu))‖ ≤ M)
    {u0 : EuclideanSpace ℝ (Fin Nu)} (hu0 : u0 ∈ closedBall uStar rad)
    (hq : (M * (L : ℝ) / 2) * ‖u0 - uStar‖ < 1) :
    Tendsto (fixedMeshNewtonIter r Jr ϕ yStar μ u0) atTop (𝓝 uStar) := by
  exact NumericalAnalysis.NonlinearEquations.tendsto_newtonIter hroot hF hJ hM hu0 hq

/-- Local Q-superlinear convergence of `fixedMeshNewtonIter` to `uStar` inside Newton's quadratic
basin. -/
theorem convergesQSuperlinearlyTo_fixedMeshNewtonIter {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu))}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {yStar : EuclideanSpace ℝ (Fin Ny)} {μ : EuclideanSpace ℝ (Fin Nμ)}
    {uStar : EuclideanSpace ℝ (Fin Nu)} {rad M : ℝ} {L : ℝ≥0}
    (hroot : r uStar (ϕ yStar) μ = 0)
    (hF : ∀ w ∈ closedBall uStar rad,
      HasFDerivAt (fun v ↦ r v (ϕ yStar) μ)
        (Jr w (ϕ yStar) μ : EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) w)
    (hJ : LipschitzOnWith L
      (fun w ↦ (Jr w (ϕ yStar) μ : EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu)))
      (closedBall uStar rad))
    (hM : ∀ w ∈ closedBall uStar rad, ‖((Jr w (ϕ yStar) μ).symm :
      EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu))‖ ≤ M)
    {u0 : EuclideanSpace ℝ (Fin Nu)} (hu0 : u0 ∈ closedBall uStar rad)
    (hq : (M * (L : ℝ) / 2) * ‖u0 - uStar‖ < 1) :
    Optimization.ConvergesQSuperlinearlyTo (fixedMeshNewtonIter r Jr ϕ yStar μ u0) uStar := by
  exact NumericalAnalysis.NonlinearEquations.convergesQSuperlinearlyTo_newtonIter
    hroot hF hJ hM hu0 hq

/-- Under an exact HOIST solver operator `IsHoistSolverOp Dcal (hoistSolSet r R Rmsh ϕ κ) Upsilon`,
every `m`-step fixed-mesh Newton-polished stage of `alg1ManyQueryTrajectory` coincides with
`manyQueryTrajectory`, belongs to `hoistSolSet`, and satisfies exact discrete DG feasibility. -/
theorem alg1ManyQueryTrajectory_eq_manyQueryTrajectory_of_isHoistSolverOp
    {Nu Ny Nx Nu' Ne Nμ N : ℕ}
    {Dcal : Set (EuclideanSpace ℝ (Fin Nμ))}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    (Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu)))
    {R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu')}
    {Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {κ : ℝ}
    {Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {Ξ : Fin (N + 1) → EuclideanSpace ℝ (Fin Nμ)}
    {z1Star : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    (hOp : IsHoistSolverOp Dcal (hoistSolSet r R Rmsh ϕ κ) Upsilon)
    (hΞ : ∀ k : Fin (N + 1), Ξ k ∈ Dcal)
    (hz1 : z1Star ∈ hoistSolSet r R Rmsh ϕ κ (Ξ 0))
    (m : ℕ) (k : Fin (N + 1)) :
    let z := alg1ManyQueryTrajectory Upsilon
      (fun y μ u0 ↦ fixedMeshNewtonIter r Jr ϕ y μ u0 m) Ξ z1Star k
    z = manyQueryTrajectory Upsilon Ξ z1Star k ∧
      z ∈ hoistSolSet r R Rmsh ϕ κ (Ξ k) ∧
      r z.1 (ϕ z.2) (Ξ k) = 0 := by
  have heq : ∀ j : Fin (N + 1),
      alg1ManyQueryTrajectory Upsilon
        (fun y μ u0 ↦ fixedMeshNewtonIter r Jr ϕ y μ u0 m) Ξ z1Star j =
        manyQueryTrajectory Upsilon Ξ z1Star j := by
    intro j
    refine Fin.induction rfl (fun i ih ↦ ?_) j
    rw [alg1ManyQueryTrajectory_succ, ih, manyQueryTrajectory_succ,
      alg1StageStep_def, manyQueryStep_def]
    have hmem :
        Upsilon (manyQueryTrajectory Upsilon Ξ z1Star (Fin.castSucc i)).1
          (manyQueryTrajectory Upsilon Ξ z1Star (Fin.castSucc i)).2 (Ξ i.succ) ∈
        hoistSolSet r R Rmsh ϕ κ (Ξ i.succ) :=
      hOp _ _ (Ξ i.succ) (hΞ i.succ)
    have hroot := r_eq_zero_of_mem_hoistSolSet hmem
    rw [fixedMeshNewtonIter_eq_self_of_eq_zero Jr hroot m]
  dsimp only
  rw [heq k]
  have hfeas := manyQueryTrajectory_feasible_of_isHoistSolverOp hOp hΞ hz1 k
  exact ⟨rfl, hfeas.1, hfeas.2⟩

/-- When an inexact or stalled HOIST output `(u0, yStar) := Upsilon uPrev yPrev μ` places `u0`
inside the Kantorovich Newton basin of a fixed-mesh DG root `uStar` on `ϕ yStar`, the `m`-step
fixed-mesh Newton-polished stage `alg1StageStep` converges Q-superlinearly to `uStar` as `m → ∞`
with DG residual converging to `0` while preserving `yStar`. -/
theorem tendsto_alg1StageStep_fixedMeshNewtonIter {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu))}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    (Upsilon : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (uPrev : EuclideanSpace ℝ (Fin Nu)) (yPrev : EuclideanSpace ℝ (Fin Ny))
    (μ : EuclideanSpace ℝ (Fin Nμ))
    {uStar : EuclideanSpace ℝ (Fin Nu)} {rad M : ℝ} {L : ℝ≥0}
    (hroot : r uStar (ϕ (Upsilon uPrev yPrev μ).2) μ = 0)
    (hF : ∀ w ∈ closedBall uStar rad,
      HasFDerivAt (fun v ↦ r v (ϕ (Upsilon uPrev yPrev μ).2) μ)
        (Jr w (ϕ (Upsilon uPrev yPrev μ).2) μ :
          EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) w)
    (hJ : LipschitzOnWith L
      (fun w ↦ (Jr w (ϕ (Upsilon uPrev yPrev μ).2) μ :
        EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu)))
      (closedBall uStar rad))
    (hM : ∀ w ∈ closedBall uStar rad,
      ‖((Jr w (ϕ (Upsilon uPrev yPrev μ).2) μ).symm :
        EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu))‖ ≤ M)
    (hu0 : (Upsilon uPrev yPrev μ).1 ∈ closedBall uStar rad)
    (hq : (M * (L : ℝ) / 2) * ‖(Upsilon uPrev yPrev μ).1 - uStar‖ < 1) :
    let zStage := fun m ↦ alg1StageStep Upsilon
      (fun y μ' w ↦ fixedMeshNewtonIter r Jr ϕ y μ' w m) (uPrev, yPrev) μ
    Optimization.ConvergesQSuperlinearlyTo (fun m ↦ (zStage m).1) uStar ∧
      Tendsto (fun m ↦ r (zStage m).1 (ϕ (zStage m).2) μ) atTop (𝓝 0) ∧
      ∀ m, (zStage m).2 = (Upsilon uPrev yPrev μ).2 := by
  have hrad : 0 ≤ rad := dist_nonneg.trans (mem_closedBall.mp hu0)
  have huStar : uStar ∈ closedBall uStar rad := mem_closedBall_self hrad
  have htend := tendsto_fixedMeshNewtonIter hroot hF hJ hM hu0 hq
  have hqsup := convergesQSuperlinearlyTo_fixedMeshNewtonIter hroot hF hJ hM hu0 hq
  have hcont : Tendsto (fun v ↦ r v (ϕ (Upsilon uPrev yPrev μ).2) μ)
      (𝓝 uStar) (𝓝 0) := by
    simpa only [hroot] using (hF uStar huStar).continuousAt.tendsto
  exact ⟨hqsup, hcont.comp htend, fun _ ↦ rfl⟩

/-! ### 2. Early-Termination Operator $\Upsilon_{n,\xi}$ and Parameter Continuation -/

/-- Relative DG residual convergence criterion `‖r(u, ϕ y; μ)‖ ≤ ξ * ‖r(u₀, ϕ y₀; μ)‖`. -/
def MeetsRelTol {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (z0 : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (μ : EuclideanSpace ℝ (Fin Nμ)) (ξ : ℝ)
    (z : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) : Prop :=
  ‖r z.1 (ϕ z.2) μ‖ ≤ ξ * ‖r z0.1 (ϕ z0.2) μ‖

lemma meetsRelTol_def {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (z0 : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (μ : EuclideanSpace ℝ (Fin Nμ)) (ξ : ℝ)
    (z : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    MeetsRelTol r ϕ z0 μ ξ z = (‖r z.1 (ϕ z.2) μ‖ ≤ ξ * ‖r z0.1 (ϕ z0.2) μ‖) := by rfl

@[simp, grind =]
lemma meetsRelTol_iff {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {z0 : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {μ : EuclideanSpace ℝ (Fin Nμ)} {ξ : ℝ}
    {z : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)} :
    MeetsRelTol r ϕ z0 μ ξ z ↔ ‖r z.1 (ϕ z.2) μ‖ ≤ ξ * ‖r z0.1 (ϕ z0.2) μ‖ := by rfl

/-- Relaxing the relative tolerance (`ξ₂ ≤ ξ₁`) preserves `MeetsRelTol`. -/
theorem MeetsRelTol.mono_tol {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {z0 : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {μ : EuclideanSpace ℝ (Fin Nμ)} {ξ₁ ξ₂ : ℝ}
    {z : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    (hξ : ξ₂ ≤ ξ₁) (h : MeetsRelTol r ϕ z0 μ ξ₂ z) :
    MeetsRelTol r ϕ z0 μ ξ₁ z := by
  exact le_trans h (mul_le_mul_of_nonneg_right hξ (norm_nonneg _))

/-- Early-termination index `I ≤ n`: the smallest SQP iteration index `i ≤ n` satisfying the
relative DG residual tolerance `ξ`, or `n` if no iterate up to `n` meets `ξ`. -/
noncomputable def earlyStopIndex {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (z0 : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (μ : EuclideanSpace ℝ (Fin Nμ)) (n : ℕ) (ξ : ℝ) : ℕ := by
  classical
  exact if h : ∃ i, i ≤ n ∧ MeetsRelTol r ϕ z0 μ ξ (sqpIter z0 μ i) then Nat.find h else n

/-- Early-terminated approximate HOIST operator `Υ_{n,ξ}` returning the SQP iterate at
`earlyStopIndex`. -/
noncomputable def approxHoistOp {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (n : ℕ) (ξ : ℝ)
    (u0 : EuclideanSpace ℝ (Fin Nu)) (y0 : EuclideanSpace ℝ (Fin Ny))
    (μ : EuclideanSpace ℝ (Fin Nμ)) :
    EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) :=
  sqpIter (u0, y0) μ (earlyStopIndex r ϕ sqpIter (u0, y0) μ n ξ)

lemma approxHoistOp_def {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (n : ℕ) (ξ : ℝ)
    (u0 : EuclideanSpace ℝ (Fin Nu)) (y0 : EuclideanSpace ℝ (Fin Ny))
    (μ : EuclideanSpace ℝ (Fin Nμ)) :
    approxHoistOp r ϕ sqpIter n ξ u0 y0 μ =
      sqpIter (u0, y0) μ (earlyStopIndex r ϕ sqpIter (u0, y0) μ n ξ) := by rfl

/-- The early-termination index never exceeds the prescribed iteration cap `n`. -/
theorem earlyStopIndex_le {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (z0 : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (μ : EuclideanSpace ℝ (Fin Nμ)) (n : ℕ) (ξ : ℝ) :
    earlyStopIndex r ϕ sqpIter z0 μ n ξ ≤ n := by
  classical
  rw [earlyStopIndex]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- Minimality property: no iterate strictly prior to `earlyStopIndex` satisfies `MeetsRelTol`. -/
theorem not_meetsRelTol_of_lt_earlyStopIndex {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {z0 : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {μ : EuclideanSpace ℝ (Fin Nμ)} {n : ℕ} {ξ : ℝ} {j : ℕ}
    (hj : j < earlyStopIndex r ϕ sqpIter z0 μ n ξ) :
    ¬ MeetsRelTol r ϕ z0 μ ξ (sqpIter z0 μ j) := by
  classical
  have hj_le : j ≤ n := le_trans hj.le (earlyStopIndex_le r ϕ sqpIter z0 μ n ξ)
  rw [earlyStopIndex] at hj
  split_ifs at hj with h
  · intro htol
    exact Nat.find_min h hj ⟨hj_le, htol⟩
  · intro htol
    exact h ⟨j, hj_le, htol⟩

/-- Exact relative-tolerance satisfaction and strict minimality of `earlyStopIndex` whenever some
iterate `i ≤ n` meets tolerance `ξ`. -/
theorem meetsRelTol_approxHoistOp_of_exists {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {u0 : EuclideanSpace ℝ (Fin Nu)} {y0 : EuclideanSpace ℝ (Fin Ny)}
    {μ : EuclideanSpace ℝ (Fin Nμ)} {n : ℕ} {ξ : ℝ}
    (hex : ∃ i, i ≤ n ∧ MeetsRelTol r ϕ (u0, y0) μ ξ (sqpIter (u0, y0) μ i)) :
    MeetsRelTol r ϕ (u0, y0) μ ξ (approxHoistOp r ϕ sqpIter n ξ u0 y0 μ) ∧
      ∀ j < earlyStopIndex r ϕ sqpIter (u0, y0) μ n ξ,
        ¬ MeetsRelTol r ϕ (u0, y0) μ ξ (sqpIter (u0, y0) μ j) := by
  classical
  refine ⟨?_, fun j hj ↦ not_meetsRelTol_of_lt_earlyStopIndex hj⟩
  rw [approxHoistOp_def, earlyStopIndex]
  split_ifs
  exact (Nat.find_spec hex).2

/-- Iteration-cap fallback: if no iterate `i ≤ n` meets relative tolerance `ξ`, `earlyStopIndex`
equals `n`. -/
theorem earlyStopIndex_eq_of_forall_not {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {z0 : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {μ : EuclideanSpace ℝ (Fin Nμ)} {n : ℕ} {ξ : ℝ}
    (hall : ∀ i ≤ n, ¬ MeetsRelTol r ϕ z0 μ ξ (sqpIter z0 μ i)) :
    earlyStopIndex r ϕ sqpIter z0 μ n ξ = n := by
  classical
  rw [earlyStopIndex]
  split_ifs with h
  · obtain ⟨i, hi, htol⟩ := h
    exact absurd htol (hall i hi)
  · rfl

/-- Fallback characterization of `approxHoistOp`: when no iterate `i ≤ n` meets `ξ`,
`approxHoistOp` returns the `n`-th SQP iterate. -/
theorem approxHoistOp_eq_of_forall_not {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {u0 : EuclideanSpace ℝ (Fin Nu)} {y0 : EuclideanSpace ℝ (Fin Ny)}
    {μ : EuclideanSpace ℝ (Fin Nμ)} {n : ℕ} {ξ : ℝ}
    (hall : ∀ i ≤ n, ¬ MeetsRelTol r ϕ (u0, y0) μ ξ (sqpIter (u0, y0) μ i)) :
    approxHoistOp r ϕ sqpIter n ξ u0 y0 μ = sqpIter (u0, y0) μ n := by
  rw [approxHoistOp_def, earlyStopIndex_eq_of_forall_not hall]

/-- Nontrivial progress lower bound: whenever `sqpIter z0 μ 0 = z0`, `1 ≤ n`, `ξ < 1`, and the
initial DG residual is nonzero (`r z0.1 (ϕ z0.2) μ ≠ 0`), at least one SQP step is taken
(`1 ≤ earlyStopIndex`). -/
theorem one_le_earlyStopIndex {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {z0 : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {μ : EuclideanSpace ℝ (Fin Nμ)} {n : ℕ} {ξ : ℝ}
    (h0 : sqpIter z0 μ 0 = z0) (hn : 1 ≤ n) (hξ : ξ < 1)
    (hr0 : r z0.1 (ϕ z0.2) μ ≠ 0) :
    1 ≤ earlyStopIndex r ϕ sqpIter z0 μ n ξ := by
  classical
  by_contra hlt
  push Not at hlt
  have heq0 : earlyStopIndex r ϕ sqpIter z0 μ n ξ = 0 := Nat.lt_one_iff.mp hlt
  rw [earlyStopIndex] at heq0
  split_ifs at heq0 with h
  · have hspec := (Nat.find_spec h).2
    rw [heq0, h0, meetsRelTol_iff] at hspec
    have hpos : 0 < ‖r z0.1 (ϕ z0.2) μ‖ := norm_pos_iff.mpr hr0
    nlinarith
  · omega

/-- Joint monotonicity of `earlyStopIndex` in the iteration cap and relative tolerance: for
`n₁ ≤ n₂` and `ξ₂ ≤ ξ₁`, an intermediate stage with looser tolerance `ξ₁` and cap `n₁` terminates
no later than a stage with tighter tolerance `ξ₂` and cap `n₂`. -/
theorem earlyStopIndex_mono {Nu Ny Nx Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (z0 : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (μ : EuclideanSpace ℝ (Fin Nμ))
    {n₁ n₂ : ℕ} {ξ₁ ξ₂ : ℝ} (hn : n₁ ≤ n₂) (hξ : ξ₂ ≤ ξ₁) :
    earlyStopIndex r ϕ sqpIter z0 μ n₁ ξ₁ ≤ earlyStopIndex r ϕ sqpIter z0 μ n₂ ξ₂ := by
  classical
  have hle1 : earlyStopIndex r ϕ sqpIter z0 μ n₁ ξ₁ ≤ n₁ :=
    earlyStopIndex_le r ϕ sqpIter z0 μ n₁ ξ₁
  conv_rhs => rw [earlyStopIndex]
  split_ifs with h2
  · let I₂ := Nat.find h2
    have hI₂_tol : MeetsRelTol r ϕ z0 μ ξ₂ (sqpIter z0 μ I₂) := (Nat.find_spec h2).2
    by_cases hI₂_n₁ : I₂ ≤ n₁
    · have hI₂_tol₁ : MeetsRelTol r ϕ z0 μ ξ₁ (sqpIter z0 μ I₂) := hI₂_tol.mono_tol hξ
      have h1 : ∃ i, i ≤ n₁ ∧ MeetsRelTol r ϕ z0 μ ξ₁ (sqpIter z0 μ i) := ⟨I₂, hI₂_n₁, hI₂_tol₁⟩
      rw [earlyStopIndex]
      split_ifs
      exact Nat.find_min' h1 ⟨hI₂_n₁, hI₂_tol₁⟩
    · omega
  · exact le_trans hle1 hn

/-- Whenever the SQP residual sequence initialized at `sqpIter z0 μ 0 = z0` contracts by factor
`q ≥ 0` per step up to iteration `n` with `q ^ n ≤ ξ`, the early-terminated operator
`approxHoistOp r ϕ sqpIter n ξ z0.1 z0.2 μ` achieves `MeetsRelTol` within `earlyStopIndex ≤ n`
steps. -/
theorem meetsRelTol_approxHoistOp_of_contraction {Nu Ny Nx Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {z0 : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {μ : EuclideanSpace ℝ (Fin Nμ)} {n : ℕ} {q ξ : ℝ}
    (h0 : sqpIter z0 μ 0 = z0) (hq0 : 0 ≤ q)
    (hcontract : ∀ i < n,
      ‖r (sqpIter z0 μ (i + 1)).1 (ϕ (sqpIter z0 μ (i + 1)).2) μ‖ ≤
        q * ‖r (sqpIter z0 μ i).1 (ϕ (sqpIter z0 μ i).2) μ‖)
    (hqn : q ^ n ≤ ξ) :
    MeetsRelTol r ϕ z0 μ ξ (approxHoistOp r ϕ sqpIter n ξ z0.1 z0.2 μ) ∧
      earlyStopIndex r ϕ sqpIter z0 μ n ξ ≤ n := by
  have hpow : ∀ k ≤ n,
      ‖r (sqpIter z0 μ k).1 (ϕ (sqpIter z0 μ k).2) μ‖ ≤
        q ^ k * ‖r z0.1 (ϕ z0.2) μ‖ := by
    intro k hk
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hstep := hcontract k (Nat.lt_of_succ_le hk)
      have hih := ih (Nat.le_of_succ_le hk)
      calc
        ‖r (sqpIter z0 μ (k + 1)).1 (ϕ (sqpIter z0 μ (k + 1)).2) μ‖
            ≤ q * ‖r (sqpIter z0 μ k).1 (ϕ (sqpIter z0 μ k).2) μ‖ := hstep
        _ ≤ q * (q ^ k * ‖r z0.1 (ϕ z0.2) μ‖) := mul_le_mul_of_nonneg_left hih hq0
        _ = q ^ (k + 1) * ‖r z0.1 (ϕ z0.2) μ‖ := by ring
  have htol_n : MeetsRelTol r ϕ z0 μ ξ (sqpIter z0 μ n) := by
    rw [meetsRelTol_iff]
    exact (hpow n le_rfl).trans (mul_le_mul_of_nonneg_right hqn (norm_nonneg _))
  have hex : ∃ i, i ≤ n ∧ MeetsRelTol r ϕ z0 μ ξ (sqpIter z0 μ i) :=
    ⟨n, le_rfl, htol_n⟩
  have hprod : (z0.1, z0.2) = z0 := Prod.mk.eta
  refine ⟨?_, earlyStopIndex_le r ϕ sqpIter z0 μ n ξ⟩
  have h1 := (meetsRelTol_approxHoistOp_of_exists (u0 := z0.1) (y0 := z0.2)
    (by rwa [hprod])).1
  rwa [hprod] at h1

/-- Intermediate continuation trajectory over the first `M + 1` parameters of `Ξ : Fin (M + 2) → P`
using the early-terminated operator `approxHoistOp r ϕ sqpIter n₁ ξ₁`. -/
noncomputable def alg2IntermTrajectory {Nu Ny Nx Nμ M : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (n₁ : ℕ) (ξ₁ : ℝ)
    (Ξ : Fin (M + 2) → EuclideanSpace ℝ (Fin Nμ))
    (z1Tilde : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    Fin (M + 1) → EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) :=
  Fin.induction z1Tilde (fun k zPrev ↦
    approxHoistOp r ϕ sqpIter n₁ ξ₁ zPrev.1 zPrev.2 (Ξ (Fin.castSucc k).succ))

lemma alg2IntermTrajectory_def {Nu Ny Nx Nμ M : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (n₁ : ℕ) (ξ₁ : ℝ)
    (Ξ : Fin (M + 2) → EuclideanSpace ℝ (Fin Nμ))
    (z1Tilde : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde =
      Fin.induction z1Tilde (fun k zPrev ↦
        approxHoistOp r ϕ sqpIter n₁ ξ₁ zPrev.1 zPrev.2 (Ξ (Fin.castSucc k).succ)) := by rfl

@[simp, grind =]
lemma alg2IntermTrajectory_zero {Nu Ny Nx Nμ M : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (n₁ : ℕ) (ξ₁ : ℝ)
    (Ξ : Fin (M + 2) → EuclideanSpace ℝ (Fin Nμ))
    (z1Tilde : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde 0 = z1Tilde := by rfl

@[simp, grind =]
lemma alg2IntermTrajectory_succ {Nu Ny Nx Nμ M : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (n₁ : ℕ) (ξ₁ : ℝ)
    (Ξ : Fin (M + 2) → EuclideanSpace ℝ (Fin Nμ))
    (z1Tilde : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) (s : Fin M) :
    alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde s.succ =
      approxHoistOp r ϕ sqpIter n₁ ξ₁
        (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc s)).1
        (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc s)).2
        (Ξ (Fin.castSucc s).succ) := by
  exact Fin.induction_succ _ _ s

/-- At every intermediate continuation stage `s : Fin M`, `alg2IntermTrajectory` executes
`I := earlyStopIndex r ϕ sqpIter zPrev (Ξ (Fin.castSucc s).succ) n₁ ξ₁ ≤ n₁` SQP steps and either
achieves `MeetsRelTol` at relative tolerance `ξ₁` or reaches the iteration cap `I = n₁`. -/
theorem alg2IntermTrajectory_stop_or_max {Nu Ny Nx Nμ M : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (n₁ : ℕ) (ξ₁ : ℝ)
    (Ξ : Fin (M + 2) → EuclideanSpace ℝ (Fin Nμ))
    (z1Tilde : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (s : Fin M) :
    let zPrev := alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc s)
    let μ := Ξ (Fin.castSucc s).succ
    let I := earlyStopIndex r ϕ sqpIter zPrev μ n₁ ξ₁
    let zNext := alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde s.succ
    zNext = sqpIter zPrev μ I ∧ I ≤ n₁ ∧ (MeetsRelTol r ϕ zPrev μ ξ₁ zNext ∨ I = n₁) := by
  classical
  dsimp only
  have hsucc :
      alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde s.succ =
        sqpIter (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc s))
          (Ξ (Fin.castSucc s).succ)
          (earlyStopIndex r ϕ sqpIter
            (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc s))
            (Ξ (Fin.castSucc s).succ) n₁ ξ₁) := by
    rw [alg2IntermTrajectory_succ, approxHoistOp_def, Prod.mk.eta]
  refine ⟨hsucc, earlyStopIndex_le _ _ _ _ _ _ _, ?_⟩
  let zPrev := alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc s)
  let μ := Ξ (Fin.castSucc s).succ
  by_cases hex : ∃ i, i ≤ n₁ ∧ MeetsRelTol r ϕ zPrev μ ξ₁ (sqpIter zPrev μ i)
  · left
    rw [alg2IntermTrajectory_succ]
    have h1 := (meetsRelTol_approxHoistOp_of_exists (u0 := zPrev.1) (y0 := zPrev.2)
      (by simpa only [Prod.mk.eta] using hex)).1
    simpa only [Prod.mk.eta] using h1
  · right
    push Not at hex
    exact earlyStopIndex_eq_of_forall_not hex

/-- Under per-step residual contraction by factor `q ≥ 0` with `q ^ n₁ ≤ ξ₁`, every intermediate
stage `s : Fin M` along `alg2IntermTrajectory` satisfies `MeetsRelTol` within `≤ n₁` SQP steps. -/
theorem alg2IntermTrajectory_meetsRelTol_of_contraction {Nu Ny Nx Nμ M : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    {n₁ : ℕ} {q ξ₁ : ℝ}
    {Ξ : Fin (M + 2) → EuclideanSpace ℝ (Fin Nμ)}
    {z1Tilde : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    (s : Fin M)
    (h0 :
      sqpIter (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc s))
        (Ξ (Fin.castSucc s).succ) 0 =
        alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc s))
    (hq0 : 0 ≤ q)
    (hcontract : ∀ i < n₁,
      let zPrev := alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc s)
      let μ := Ξ (Fin.castSucc s).succ
      ‖r (sqpIter zPrev μ (i + 1)).1 (ϕ (sqpIter zPrev μ (i + 1)).2) μ‖ ≤
        q * ‖r (sqpIter zPrev μ i).1 (ϕ (sqpIter zPrev μ i).2) μ‖)
    (hqn : q ^ n₁ ≤ ξ₁) :
    let zPrev := alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc s)
    let μ := Ξ (Fin.castSucc s).succ
    MeetsRelTol r ϕ zPrev μ ξ₁ (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde s.succ) ∧
      earlyStopIndex r ϕ sqpIter zPrev μ n₁ ξ₁ ≤ n₁ := by
  dsimp only
  rw [alg2IntermTrajectory_succ]
  exact meetsRelTol_approxHoistOp_of_contraction h0 hq0 hcontract hqn

/-- Parameter continuation solver with early termination: runs `approxHoistOp r ϕ sqpIter n₁ ξ₁`
across all intermediate parameters, applies `approxHoistOp r ϕ sqpIter n₂ ξ₂` at the final target
parameter `Ξ (Fin.last (M + 1))`, and polishes the flow coefficients via `fixedSolve`. -/
noncomputable def alg2Continuation {Nu Ny Nx Nμ M : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (fixedSolve : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nu))
    (n₁ n₂ : ℕ) (ξ₁ ξ₂ : ℝ)
    (Ξ : Fin (M + 2) → EuclideanSpace ℝ (Fin Nμ))
    (z1Tilde : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) :=
  let zPenult := alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.last M)
  let μFinal := Ξ (Fin.last (M + 1))
  let zFinalHoist := approxHoistOp r ϕ sqpIter n₂ ξ₂ zPenult.1 zPenult.2 μFinal
  (fixedSolve zFinalHoist.2 μFinal zFinalHoist.1, zFinalHoist.2)

lemma alg2Continuation_def {Nu Ny Nx Nμ M : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (fixedSolve : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nu))
    (n₁ n₂ : ℕ) (ξ₁ ξ₂ : ℝ)
    (Ξ : Fin (M + 2) → EuclideanSpace ℝ (Fin Nμ))
    (z1Tilde : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    alg2Continuation r ϕ sqpIter fixedSolve n₁ n₂ ξ₁ ξ₂ Ξ z1Tilde =
      let zPenult := alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.last M)
      let μFinal := Ξ (Fin.last (M + 1))
      let zFinalHoist := approxHoistOp r ϕ sqpIter n₂ ξ₂ zPenult.1 zPenult.2 μFinal
      (fixedSolve zFinalHoist.2 μFinal zFinalHoist.1, zFinalHoist.2) := by rfl

/-- Total SQP iteration count executed across all `M` intermediate continuation stages and the
final target stage of `alg2Continuation`. -/
noncomputable def alg2TotalIterations {Nu Ny Nx Nμ M : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (n₁ n₂ : ℕ) (ξ₁ ξ₂ : ℝ)
    (Ξ : Fin (M + 2) → EuclideanSpace ℝ (Fin Nμ))
    (z1Tilde : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) : ℕ :=
  (∑ k : Fin M,
    earlyStopIndex r ϕ sqpIter
      (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc k))
      (Ξ (Fin.castSucc k).succ) n₁ ξ₁) +
    earlyStopIndex r ϕ sqpIter
      (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.last M))
      (Ξ (Fin.last (M + 1))) n₂ ξ₂

lemma alg2TotalIterations_def {Nu Ny Nx Nμ M : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (n₁ n₂ : ℕ) (ξ₁ ξ₂ : ℝ)
    (Ξ : Fin (M + 2) → EuclideanSpace ℝ (Fin Nμ))
    (z1Tilde : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    alg2TotalIterations r ϕ sqpIter n₁ n₂ ξ₁ ξ₂ Ξ z1Tilde =
      (∑ k : Fin M,
        earlyStopIndex r ϕ sqpIter
          (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc k))
          (Ξ (Fin.castSucc k).succ) n₁ ξ₁) +
        earlyStopIndex r ϕ sqpIter
          (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.last M))
          (Ξ (Fin.last (M + 1))) n₂ ξ₂ := by rfl

/-- Upper bound `alg2TotalIterations ≤ M * n₁ + n₂` on the total SQP iterations of
`alg2Continuation`. -/
theorem alg2TotalIterations_le_budget {Nu Ny Nx Nμ M : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (n₁ n₂ : ℕ) (ξ₁ ξ₂ : ℝ)
    (Ξ : Fin (M + 2) → EuclideanSpace ℝ (Fin Nμ))
    (z1Tilde : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    alg2TotalIterations r ϕ sqpIter n₁ n₂ ξ₁ ξ₂ Ξ z1Tilde ≤ M * n₁ + n₂ := by
  rw [alg2TotalIterations]
  have hsum : ∑ k : Fin M,
      earlyStopIndex r ϕ sqpIter
        (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Tilde (Fin.castSucc k))
        (Ξ (Fin.castSucc k).succ) n₁ ξ₁ ≤ M * n₁ := by
    calc
      _ ≤ ∑ _k : Fin M, n₁ := Finset.sum_le_sum fun k _ ↦ earlyStopIndex_le _ _ _ _ _ _ _
      _ = M * n₁ := by simp
  exact add_le_add hsum (earlyStopIndex_le _ _ _ _ _ _ _)

/-- When the final-stage approximate HOIST output `(uN0, yN)` of `alg2Continuation` lies inside the
Kantorovich Newton basin of a fixed-mesh DG root `uNStar` on `ϕ yN` at `Ξ (Fin.last (M + 1))`, the
`m`-step fixed-mesh Newton-polished continuation output converges Q-superlinearly to `uNStar` as
`m → ∞` with DG residual converging to `0`, preserves `yN` for every `m`, and executes at most
`M * n₁ + n₂` SQP iterations in total. -/
theorem convergesQSuperlinearlyTo_alg2Continuation_newton {Nu Ny Nx Nμ M : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {Jr : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) →
      EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nu) ≃L[ℝ] EuclideanSpace ℝ (Fin Nu))}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    (sqpIter : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) →
      EuclideanSpace ℝ (Fin Nμ) → ℕ →
      EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    (n₁ n₂ : ℕ) (ξ₁ ξ₂ : ℝ)
    (Ξ : Fin (M + 2) → EuclideanSpace ℝ (Fin Nμ))
    (z1Star : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))
    {uNStar : EuclideanSpace ℝ (Fin Nu)} {rad M_inv : ℝ} {L : ℝ≥0}
    (hroot :
      r uNStar
        (ϕ (approxHoistOp r ϕ sqpIter n₂ ξ₂
          (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).1
          (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).2
          (Ξ (Fin.last (M + 1)))).2)
        (Ξ (Fin.last (M + 1))) = 0)
    (hF : ∀ w ∈ closedBall uNStar rad,
      HasFDerivAt
        (fun v ↦ r v
          (ϕ (approxHoistOp r ϕ sqpIter n₂ ξ₂
            (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).1
            (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).2
            (Ξ (Fin.last (M + 1)))).2)
          (Ξ (Fin.last (M + 1))))
        (Jr w
          (ϕ (approxHoistOp r ϕ sqpIter n₂ ξ₂
            (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).1
            (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).2
            (Ξ (Fin.last (M + 1)))).2)
          (Ξ (Fin.last (M + 1))) :
            EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) w)
    (hJ : LipschitzOnWith L
      (fun w ↦ (Jr w
        (ϕ (approxHoistOp r ϕ sqpIter n₂ ξ₂
          (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).1
          (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).2
          (Ξ (Fin.last (M + 1)))).2)
        (Ξ (Fin.last (M + 1))) :
          EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu)))
      (closedBall uNStar rad))
    (hM : ∀ w ∈ closedBall uNStar rad,
      ‖((Jr w
        (ϕ (approxHoistOp r ϕ sqpIter n₂ ξ₂
          (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).1
          (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).2
          (Ξ (Fin.last (M + 1)))).2)
        (Ξ (Fin.last (M + 1)))).symm :
          EuclideanSpace ℝ (Fin Nu) →L[ℝ] EuclideanSpace ℝ (Fin Nu))‖ ≤ M_inv)
    (hu0 :
      (approxHoistOp r ϕ sqpIter n₂ ξ₂
        (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).1
        (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).2
        (Ξ (Fin.last (M + 1)))).1 ∈ closedBall uNStar rad)
    (hq :
      (M_inv * (L : ℝ) / 2) *
        ‖(approxHoistOp r ϕ sqpIter n₂ ξ₂
          (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).1
          (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).2
          (Ξ (Fin.last (M + 1)))).1 - uNStar‖ < 1) :
    let zFinalHoist := approxHoistOp r ϕ sqpIter n₂ ξ₂
      (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).1
      (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).2
      (Ξ (Fin.last (M + 1)))
    let zOut := fun m ↦ alg2Continuation r ϕ sqpIter
      (fun y μ u0 ↦ fixedMeshNewtonIter r Jr ϕ y μ u0 m) n₁ n₂ ξ₁ ξ₂ Ξ z1Star
    Optimization.ConvergesQSuperlinearlyTo (fun m ↦ (zOut m).1) uNStar ∧
      Tendsto (fun m ↦ r (zOut m).1 (ϕ (zOut m).2) (Ξ (Fin.last (M + 1)))) atTop (𝓝 0) ∧
      (∀ m, (zOut m).2 = zFinalHoist.2) ∧
      alg2TotalIterations r ϕ sqpIter n₁ n₂ ξ₁ ξ₂ Ξ z1Star ≤ M * n₁ + n₂ := by
  have hrad : 0 ≤ rad := dist_nonneg.trans (mem_closedBall.mp hu0)
  have huStar : uNStar ∈ closedBall uNStar rad := mem_closedBall_self hrad
  have htend := tendsto_fixedMeshNewtonIter hroot hF hJ hM hu0 hq
  have hqsup := convergesQSuperlinearlyTo_fixedMeshNewtonIter hroot hF hJ hM hu0 hq
  have hcont :
      Tendsto
        (fun v ↦ r v
          (ϕ (approxHoistOp r ϕ sqpIter n₂ ξ₂
            (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).1
            (alg2IntermTrajectory r ϕ sqpIter n₁ ξ₁ Ξ z1Star (Fin.last M)).2
            (Ξ (Fin.last (M + 1)))).2)
          (Ξ (Fin.last (M + 1))))
        (𝓝 uNStar) (𝓝 0) := by
    simpa only [hroot] using (hF uNStar huStar).continuousAt.tendsto
  exact ⟨hqsup, hcont.comp htend, fun _ ↦ rfl,
    alg2TotalIterations_le_budget r ϕ sqpIter n₁ n₂ ξ₁ ξ₂ Ξ z1Star⟩

/-- Continuation iteration budget bound `(N - 2) * n₁ + n₂ ≤ (N - 1) * n₂` for `2 ≤ N` and
`n₁ ≤ n₂`. -/
theorem alg2_budget_le_uniform {N n₁ n₂ : ℕ} (hN : 2 ≤ N) (hn : n₁ ≤ n₂) :
    (N - 2) * n₁ + n₂ ≤ (N - 1) * n₂ := by
  have hmul : (N - 2) * n₁ ≤ (N - 2) * n₂ := Nat.mul_le_mul_left (N - 2) hn
  have hsplit : (N - 2) * n₂ + n₂ = (N - 1) * n₂ := by
    have hsub : N - 2 + 1 = N - 1 := by omega
    calc
      (N - 2) * n₂ + n₂ = (N - 2 + 1) * n₂ := by ring
      _ = (N - 1) * n₂ := by rw [hsub]
  omega

/-- Strict iteration budget savings `(N - 2) * n₁ + n₂ < (N - 1) * n₂` whenever there is at least
one intermediate stage (`3 ≤ N`) and `n₁ < n₂`. -/
theorem alg2_budget_lt_uniform {N n₁ n₂ : ℕ} (hN : 3 ≤ N) (hn : n₁ < n₂) :
    (N - 2) * n₁ + n₂ < (N - 1) * n₂ := by
  have hpos : 0 < N - 2 := by omega
  have hmul : (N - 2) * n₁ < (N - 2) * n₂ := Nat.mul_lt_mul_of_pos_left hn hpos
  have hsplit : (N - 2) * n₂ + n₂ = (N - 1) * n₂ := by
    have hsub : N - 2 + 1 = N - 1 := by omega
    calc
      (N - 2) * n₂ + n₂ = (N - 2 + 1) * n₂ := by ring
      _ = (N - 1) * n₂ := by rw [hsub]
  omega

end Papers.arxiv_2304_11427
