module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2308_05082.ContinuousAction
public import Papers.arxiv_2308_05082.DiscreteMeshAction

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Skeleton Discrete Action, Incident-Cell DEL Equations, and Exact Discrete Lagrangians

This module formalizes Appendix B (`Appendix.tex` `sec:ExactLd`, lines 131–180) up through
Observation 1:

1. **Hypercubes, Cell Boundaries `∂X^l`, and `n`-Skeleton `∂X_d`**: `gridPoint`, `cellBox`,
   `cellBoundary` (`frontier_cellBox_eq_cellBoundary`), `meshSkeleton`.
2. **Skeleton Discrete Action (`def:Sd`, `eq:DiscreteS`) and DEL (`def:DEL`, `eq:DEL`)**:
   `cellBoundaryRestrictCLM`, `skeletonDiscreteAction`, `hasFDerivAt_skeletonDiscreteAction`,
   `skeletonDEL_incidentCells_iff`, `skeletonDEL_incidentCells`,
   `skeletonDiscreteAction_vertexFactor_eq_generalDiscreteAction`.
3. **Exact Discrete Lagrangian (`eq:ExactLd`) & Observation 1**: `boxAction_eq_sum_cellBoxes`,
   `exactCellLagrangian`, `exactDiscreteAction_eq_boxAction_of_unique_dirichlet`.

## Main declarations

* `Papers.arxiv_2308_05082.gridPoint`, `Papers.arxiv_2308_05082.cellBox`,
  `Papers.arxiv_2308_05082.cellBoundary`, `Papers.arxiv_2308_05082.meshSkeleton`,
  `Papers.arxiv_2308_05082.frontier_cellBox_eq_cellBoundary`: hypercube mesh geometry and
  `n`-skeleton.
* `Papers.arxiv_2308_05082.cellBoundaryRestrictCLM`,
  `Papers.arxiv_2308_05082.skeletonDiscreteAction`,
  `Papers.arxiv_2308_05082.hasFDerivAt_skeletonDiscreteAction`,
  `Papers.arxiv_2308_05082.skeletonDEL_incidentCells`,
  `Papers.arxiv_2308_05082.skeletonDiscreteAction_vertexFactor_eq_generalDiscreteAction`:
  skeleton discrete action, Fréchet differentiation, incident-cell DEL reduction, and vertex
  factorization (`def:Sd`, `def:DEL`).
* `Papers.arxiv_2308_05082.boxAction_eq_sum_cellBoxes`,
  `Papers.arxiv_2308_05082.exactCellLagrangian`,
  `Papers.arxiv_2308_05082.exactDiscreteAction_eq_boxAction_of_unique_dirichlet`: exact
  cell Lagrangian and Observation 1 (`eq:ExactLd`).

## Source correspondence

* `Appendix.tex`: `sec:ExactLd` (lines 131–180), `def:Sd` (`eq:DiscreteS`), `def:DEL` (`eq:DEL`),
  and `eq:ExactLd` (Observation 1).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology ContDiff

namespace Papers.arxiv_2308_05082

/-! ### 1. Cell Hypercubes, Cell Boundaries `∂X^l`, and the `n`-Skeleton `∂X_d` -/

section MeshSkeletonGeometry
variable {n : ℕ}

/-- Uniform spacetime grid point `x_r^{m_r} = x₀ r + m r * Δx r` in `Fin (n + 1) → ℝ`. -/
def gridPoint (x₀ Δx : Fin (n + 1) → ℝ) (m : Fin (n + 1) → ℕ) : Fin (n + 1) → ℝ :=
  fun r ↦ x₀ r + (m r : ℝ) * Δx r

theorem gridPoint_def (x₀ Δx : Fin (n + 1) → ℝ) (m : Fin (n + 1) → ℕ) :
    gridPoint x₀ Δx m = fun r ↦ x₀ r + (m r : ℝ) * Δx r := rfl

@[simp] theorem gridPoint_apply (x₀ Δx : Fin (n + 1) → ℝ) (m : Fin (n + 1) → ℕ)
    (r : Fin (n + 1)) :
    gridPoint x₀ Δx m r = x₀ r + (m r : ℝ) * Δx r := rfl

/-- The `l`-th elementary hypercube `X^l = [x^l, x^{l + 1}] ⊆ Fin (n + 1) → ℝ`. -/
def cellBox (x₀ Δx : Fin (n + 1) → ℝ) (l : Fin (n + 1) → ℕ) : Set (Fin (n + 1) → ℝ) :=
  Set.Icc (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1))

theorem cellBox_def (x₀ Δx : Fin (n + 1) → ℝ) (l : Fin (n + 1) → ℕ) :
    cellBox x₀ Δx l = Set.Icc (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1)) := rfl

/-- Every cell `cellBox x₀ Δx l` (`l ∈ cellIndices N`) lies in `[x₀, gridPoint x₀ Δx N]`. -/
theorem cellBox_subset_Icc {x₀ Δx : Fin (n + 1) → ℝ} (hΔx : ∀ r, 0 ≤ Δx r)
    {N l : Fin (n + 1) → ℕ} (hl : l ∈ cellIndices N) :
    cellBox x₀ Δx l ⊆ Set.Icc x₀ (gridPoint x₀ Δx N) := fun _ hx ↦
  ⟨fun r ↦ by
    have hmul := mul_nonneg (Nat.cast_nonneg (l r)) (hΔx r)
    have h1 : x₀ r + (l r : ℝ) * Δx r ≤ _ := hx.1 r
    linarith,
   fun r ↦ by
    have hmul : ((l r + 1 : ℕ) : ℝ) * Δx r ≤ (N r : ℝ) * Δx r := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt (mem_cellIndices_iff.mp hl r)) (hΔx r)
    have h2 : _ ≤ x₀ r + ((l r + 1 : ℕ) : ℝ) * Δx r := hx.2 r
    dsimp only [gridPoint_apply] at h2 ⊢; linarith⟩

/-- Open interior of `cellBox x₀ Δx l` (`l ∈ cellIndices N`) lies in `openBox x₀ (gridPoint N)`. -/
theorem openBox_cell_subset_openBox {x₀ Δx : Fin (n + 1) → ℝ} (hΔx : ∀ r, 0 ≤ Δx r)
    {N l : Fin (n + 1) → ℕ} (hl : l ∈ cellIndices N) :
    openBox (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1)) ⊆
      openBox x₀ (gridPoint x₀ Δx N) := by
  intro _ hx; rw [openBox_def] at hx ⊢; intro r _; obtain ⟨h1, h2⟩ := hx r (Set.mem_univ r)
  have hmul0 := mul_nonneg (Nat.cast_nonneg (l r)) (hΔx r)
  have hmulN : ((l r + 1 : ℕ) : ℝ) * Δx r ≤ (N r : ℝ) * Δx r := mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_of_lt (mem_cellIndices_iff.mp hl r)) (hΔx r)
  dsimp only [gridPoint_apply] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩

/-- Cell boundary `∂X^l = X^l \ openBox(x^l, x^{l + 1})` (`Appendix.tex` line 137). -/
def cellBoundary (x₀ Δx : Fin (n + 1) → ℝ) (l : Fin (n + 1) → ℕ) : Set (Fin (n + 1) → ℝ) :=
  cellBox x₀ Δx l \ openBox (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1))

theorem cellBoundary_def (x₀ Δx : Fin (n + 1) → ℝ) (l : Fin (n + 1) → ℕ) :
    cellBoundary x₀ Δx l =
      cellBox x₀ Δx l \ openBox (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1)) := rfl

/-- Compact-space topology on `cellBoundary x₀ Δx l`. -/
instance instCompactSpaceCellBoundary (x₀ Δx : Fin (n + 1) → ℝ) (l : Fin (n + 1) → ℕ) :
    CompactSpace (cellBoundary x₀ Δx l) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.diff (isOpen_openBox _ _))

/-- Topological frontier of `cellBox x₀ Δx l` coincides with `cellBoundary x₀ Δx l`. -/
theorem frontier_cellBox_eq_cellBoundary (x₀ Δx : Fin (n + 1) → ℝ) (l : Fin (n + 1) → ℕ) :
    frontier (cellBox x₀ Δx l) = cellBoundary x₀ Δx l := by
  have hint : interior (cellBox x₀ Δx l) =
      openBox (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1)) := by
    rw [cellBox_def, openBox_def, ← Set.pi_univ_Icc, interior_pi_set Set.finite_univ]
    ext x; simp [interior_Icc]
  rw [cellBox_def, isClosed_Icc.frontier_eq, ← cellBox_def, hint, cellBoundary_def]

/-- Every cell vertex `gridPoint x₀ Δx (cellVertex l ε)` belongs to `cellBoundary x₀ Δx l`. -/
theorem gridPoint_cellVertex_mem_cellBoundary {x₀ Δx : Fin (n + 1) → ℝ}
    (hΔx : ∀ r, 0 ≤ Δx r) (l : Fin (n + 1) → ℕ) (ε : Fin (n + 1) → Bool) :
    gridPoint x₀ Δx (cellVertex l ε) ∈ cellBoundary x₀ Δx l := by
  rw [cellBoundary_def, cellBox_def, openBox_def]
  refine ⟨⟨fun r ↦ ?_, fun r ↦ ?_⟩, fun hopen ↦ ?_⟩
  · simp only [gridPoint_apply, cellVertex_def]; cases ε r <;> simp [hΔx r, add_mul]
  · simp only [gridPoint_apply, cellVertex_def]; cases ε r <;> simp [hΔx r, add_mul]
  · have h0 := hopen 0 (Set.mem_univ 0); simp only [gridPoint_apply, cellVertex_def] at h0
    cases hε : ε 0 <;> simp only [hε, Bool.false_eq_true, ↓reduceIte, add_zero] at h0
    · exact lt_irrefl _ h0.1
    · exact lt_irrefl _ h0.2

/-- Lower corner `gridPoint x₀ Δx l` belongs to `cellBoundary x₀ Δx l`. -/
theorem gridPoint_lower_mem_cellBoundary {x₀ Δx : Fin (n + 1) → ℝ}
    (hΔx : ∀ r, 0 ≤ Δx r) (l : Fin (n + 1) → ℕ) :
    gridPoint x₀ Δx l ∈ cellBoundary x₀ Δx l :=
  (by ext r; simp [cellVertex_def] :
    gridPoint x₀ Δx (cellVertex l (fun _ ↦ false)) = gridPoint x₀ Δx l) ▸
    gridPoint_cellVertex_mem_cellBoundary hΔx l _

/-- Upper corner `gridPoint x₀ Δx (fun r ↦ l r + 1)` belongs to `cellBoundary x₀ Δx l`. -/
theorem gridPoint_upper_mem_cellBoundary {x₀ Δx : Fin (n + 1) → ℝ}
    (hΔx : ∀ r, 0 ≤ Δx r) (l : Fin (n + 1) → ℕ) :
    gridPoint x₀ Δx (fun r ↦ l r + 1) ∈ cellBoundary x₀ Δx l :=
  (by ext r; simp [cellVertex_def] :
    gridPoint x₀ Δx (cellVertex l (fun _ ↦ true)) = gridPoint x₀ Δx (fun r ↦ l r + 1)) ▸
    gridPoint_cellVertex_mem_cellBoundary hΔx l _

/-- The `n`-skeleton `∂X_d = ⋃_{l ∈ cellIndices N} ∂X^l` (`Appendix.tex` line 137). -/
def meshSkeleton (x₀ Δx : Fin (n + 1) → ℝ) (N : Fin (n + 1) → ℕ) : Set (Fin (n + 1) → ℝ) :=
  ⋃ l ∈ cellIndices N, cellBoundary x₀ Δx l

theorem meshSkeleton_def (x₀ Δx : Fin (n + 1) → ℝ) (N : Fin (n + 1) → ℕ) :
    meshSkeleton x₀ Δx N = ⋃ l ∈ cellIndices N, cellBoundary x₀ Δx l := rfl

/-- Inclusion of each active cell boundary `∂X^l` into the `n`-skeleton `∂X_d`. -/
theorem subset_meshSkeleton_of_mem_cellIndices {x₀ Δx : Fin (n + 1) → ℝ} {N l : Fin (n + 1) → ℕ}
    (hl : l ∈ cellIndices N) : cellBoundary x₀ Δx l ⊆ meshSkeleton x₀ Δx N :=
  Set.subset_biUnion_of_mem hl

/-- Compact-space topology on `meshSkeleton x₀ Δx N`. -/
instance instCompactSpaceMeshSkeleton (x₀ Δx : Fin (n + 1) → ℝ) (N : Fin (n + 1) → ℕ) :
    CompactSpace (meshSkeleton x₀ Δx N) :=
  isCompact_iff_compactSpace.mp <|
    (cellIndices N).isCompact_biUnion fun _ _ ↦ isCompact_Icc.diff (isOpen_openBox _ _)

/-- `meshSkeleton x₀ Δx N` lies inside `[x₀, gridPoint x₀ Δx N]` whenever `∀ r, 0 ≤ Δx r`. -/
theorem meshSkeleton_subset_Icc {x₀ Δx : Fin (n + 1) → ℝ} (hΔx : ∀ r, 0 ≤ Δx r)
    (N : Fin (n + 1) → ℕ) : meshSkeleton x₀ Δx N ⊆ Set.Icc x₀ (gridPoint x₀ Δx N) :=
  Set.iUnion₂_subset fun _ hl ↦ Set.sdiff_subset.trans (cellBox_subset_Icc hΔx hl)

end MeshSkeletonGeometry

/-! ### 2. Skeleton Discrete Action (`def:Sd`) and DEL Equations (`def:DEL`) -/

section SkeletonRestrictions
variable {n : ℕ} {E : Type*} [TopologicalSpace E]

/-- Restriction `u|_{∂X^l} : C(cellBoundary x₀ Δx l, E)` of an ambient map continuous on `∂X^l`. -/
def restrictToCellBoundary (x₀ Δx : Fin (n + 1) → ℝ) (l : Fin (n + 1) → ℕ)
    (u : (Fin (n + 1) → ℝ) → E) (hu : ContinuousOn u (cellBoundary x₀ Δx l)) :
    C(cellBoundary x₀ Δx l, E) :=
  ⟨(cellBoundary x₀ Δx l).domRestrict u, continuousOn_iff_continuous_domRestrict.mp hu⟩

@[simp] theorem restrictToCellBoundary_apply (x₀ Δx : Fin (n + 1) → ℝ) (l : Fin (n + 1) → ℕ)
    (u : (Fin (n + 1) → ℝ) → E) (hu : ContinuousOn u (cellBoundary x₀ Δx l))
    (x : cellBoundary x₀ Δx l) : restrictToCellBoundary x₀ Δx l u hu x = u x.1 := rfl

/-- Restriction `u|_{∂X_d} : C(meshSkeleton x₀ Δx N, E)` of an ambient map continuous on `∂X_d`. -/
def restrictToMeshSkeleton (x₀ Δx : Fin (n + 1) → ℝ) (N : Fin (n + 1) → ℕ)
    (u : (Fin (n + 1) → ℝ) → E) (hu : ContinuousOn u (meshSkeleton x₀ Δx N)) :
    C(meshSkeleton x₀ Δx N, E) :=
  ⟨(meshSkeleton x₀ Δx N).domRestrict u, continuousOn_iff_continuous_domRestrict.mp hu⟩

@[simp] theorem restrictToMeshSkeleton_apply (x₀ Δx : Fin (n + 1) → ℝ) (N : Fin (n + 1) → ℕ)
    (u : (Fin (n + 1) → ℝ) → E) (hu : ContinuousOn u (meshSkeleton x₀ Δx N))
    (x : meshSkeleton x₀ Δx N) : restrictToMeshSkeleton x₀ Δx N u hu x = u x.1 := rfl

/-- Vertex-evaluating cell Lagrangian `u_{∂X^l} ↦ L_d(l, u_{∂X^l}(X^l_vrtx)) * Δvol`. -/
def vertexCellLagrangian {x₀ Δx : Fin (n + 1) → ℝ} (hΔx : ∀ r, 0 ≤ Δx r) (Δvol : ℝ)
    (Ld : (Fin (n + 1) → ℕ) → ((Fin (n + 1) → Bool) → E) → ℝ)
    (l : Fin (n + 1) → ℕ) (u_bd : C(cellBoundary x₀ Δx l, E)) : ℝ :=
  Ld l (fun ε ↦ u_bd ⟨gridPoint x₀ Δx (cellVertex l ε),
    gridPoint_cellVertex_mem_cellBoundary hΔx l ε⟩) * Δvol

theorem vertexCellLagrangian_def {x₀ Δx : Fin (n + 1) → ℝ} (hΔx : ∀ r, 0 ≤ Δx r) (Δvol : ℝ)
    (Ld : (Fin (n + 1) → ℕ) → ((Fin (n + 1) → Bool) → E) → ℝ)
    (l : Fin (n + 1) → ℕ) (u_bd : C(cellBoundary x₀ Δx l, E)) :
    vertexCellLagrangian hΔx Δvol Ld l u_bd =
      Ld l (fun ε ↦ u_bd ⟨gridPoint x₀ Δx (cellVertex l ε),
        gridPoint_cellVertex_mem_cellBoundary hΔx l ε⟩) * Δvol := rfl

end SkeletonRestrictions

section SkeletonVariationalPrinciple
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous linear restriction `u_{∂X_d} ↦ u_{∂X_d}|_{∂X^l}` (`Appendix.tex` line 145). -/
noncomputable def cellBoundaryRestrictCLM (x₀ Δx : Fin (n + 1) → ℝ) (N l : Fin (n + 1) → ℕ)
    (hl : l ∈ cellIndices N) : C(meshSkeleton x₀ Δx N, E) →L[ℝ] C(cellBoundary x₀ Δx l, E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        u.comp ⟨Set.inclusion (subset_meshSkeleton_of_mem_cellIndices hl), continuous_inclusion _⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl } 1 fun u ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
    exact fun x ↦ u.norm_coe_le_norm (Set.inclusion (subset_meshSkeleton_of_mem_cellIndices hl) x)

@[simp] theorem cellBoundaryRestrictCLM_apply (x₀ Δx : Fin (n + 1) → ℝ) (N l : Fin (n + 1) → ℕ)
    (hl : l ∈ cellIndices N) (u : C(meshSkeleton x₀ Δx N, E)) (x : cellBoundary x₀ Δx l) :
    cellBoundaryRestrictCLM x₀ Δx N l hl u x =
      u ⟨x.1, subset_meshSkeleton_of_mem_cellIndices hl x.2⟩ := rfl

@[simp] theorem cellBoundaryRestrictCLM_restrictToMeshSkeleton (x₀ Δx : Fin (n + 1) → ℝ)
    (N l : Fin (n + 1) → ℕ) (hl : l ∈ cellIndices N) (u : (Fin (n + 1) → ℝ) → E)
    (hu : ContinuousOn u (meshSkeleton x₀ Δx N)) :
    cellBoundaryRestrictCLM x₀ Δx N l hl (restrictToMeshSkeleton x₀ Δx N u hu) =
      restrictToCellBoundary x₀ Δx l u
        (hu.mono (subset_meshSkeleton_of_mem_cellIndices hl)) := by ext x; rfl

/-- Skeleton discrete action `S_d(u_{∂X_d}) = ∑_{l ∈ I} L_d(u_{∂X_d}|_{∂X^l})` (`def:Sd`). -/
noncomputable def skeletonDiscreteAction (x₀ Δx : Fin (n + 1) → ℝ) (N : Fin (n + 1) → ℕ)
    (Ld : (l : Fin (n + 1) → ℕ) → C(cellBoundary x₀ Δx l, E) → ℝ)
    (u_skel : C(meshSkeleton x₀ Δx N, E)) : ℝ :=
  ∑ l ∈ (cellIndices N).attach, Ld l.1 (cellBoundaryRestrictCLM x₀ Δx N l.1 l.2 u_skel)

theorem skeletonDiscreteAction_def (x₀ Δx : Fin (n + 1) → ℝ) (N : Fin (n + 1) → ℕ)
    (Ld : (l : Fin (n + 1) → ℕ) → C(cellBoundary x₀ Δx l, E) → ℝ)
    (u_skel : C(meshSkeleton x₀ Δx N, E)) :
    skeletonDiscreteAction x₀ Δx N Ld u_skel =
      ∑ l ∈ (cellIndices N).attach, Ld l.1 (cellBoundaryRestrictCLM x₀ Δx N l.1 l.2 u_skel) := rfl

/-- Exact Fréchet derivative of `skeletonDiscreteAction` for differentiable cell Lagrangians. -/
theorem hasFDerivAt_skeletonDiscreteAction {x₀ Δx : Fin (n + 1) → ℝ} {N : Fin (n + 1) → ℕ}
    {Ld : (l : Fin (n + 1) → ℕ) → C(cellBoundary x₀ Δx l, E) → ℝ}
    {u_skel : C(meshSkeleton x₀ Δx N, E)}
    (hLd : ∀ (l : Fin (n + 1) → ℕ) (hl : l ∈ cellIndices N),
      DifferentiableAt ℝ (Ld l) (cellBoundaryRestrictCLM x₀ Δx N l hl u_skel)) :
    HasFDerivAt (skeletonDiscreteAction x₀ Δx N Ld)
      (∑ l ∈ (cellIndices N).attach,
        (fderiv ℝ (Ld l.1) (cellBoundaryRestrictCLM x₀ Δx N l.1 l.2 u_skel)).comp
          (cellBoundaryRestrictCLM x₀ Δx N l.1 l.2)) u_skel := by
  change HasFDerivAt
    (fun u ↦ ∑ l ∈ (cellIndices N).attach, Ld l.1 (cellBoundaryRestrictCLM x₀ Δx N l.1 l.2 u)) _ _
  exact HasFDerivAt.fun_sum fun l _ ↦
    (hLd l.1 l.2).hasFDerivAt.comp u_skel (ContinuousLinearMap.hasFDerivAt _)

/-- Every incident cell index `l ∈ incidentCells N v` belongs to `cellIndices N`. -/
theorem incidentCells_subset_cellIndices {N v : Fin (n + 1) → ℕ} :
    incidentCells N v ⊆ cellIndices N := fun _ hl ↦ (mem_incidentCells_iff.mp hl).1

/-- **Incident-cell reduction of the skeleton variational derivative (`def:DEL`, `eq:DEL`):**
For any `δu` vanishing on `∂X^l` whenever `l ∉ incidentCells N v`, stationarity of
`skeletonDiscreteAction` along `δu` reduces to the incident-cell sum. -/
theorem skeletonDEL_incidentCells_iff {x₀ Δx : Fin (n + 1) → ℝ} {N v : Fin (n + 1) → ℕ}
    {Ld : (l : Fin (n + 1) → ℕ) → C(cellBoundary x₀ Δx l, E) → ℝ}
    {u_skel : C(meshSkeleton x₀ Δx N, E)}
    (hLd : ∀ (l : Fin (n + 1) → ℕ) (hl : l ∈ cellIndices N),
      DifferentiableAt ℝ (Ld l) (cellBoundaryRestrictCLM x₀ Δx N l hl u_skel))
    {δu : C(meshSkeleton x₀ Δx N, E)}
    (hsupp : ∀ (l : Fin (n + 1) → ℕ) (hl : l ∈ cellIndices N),
      l ∉ incidentCells N v → cellBoundaryRestrictCLM x₀ Δx N l hl δu = 0) :
    HasDerivAt (fun s : ℝ ↦ skeletonDiscreteAction x₀ Δx N Ld (u_skel + s • δu)) 0 0 ↔
      ∑ l ∈ (incidentCells N v).attach,
        fderiv ℝ (Ld l.1)
          (cellBoundaryRestrictCLM x₀ Δx N l.1 (incidentCells_subset_cellIndices l.2) u_skel)
          (cellBoundaryRestrictCLM x₀ Δx N l.1 (incidentCells_subset_cellIndices l.2) δu) = 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ u_skel + s • δu) δu 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δu).const_add u_skel
  have hfd : HasFDerivAt (skeletonDiscreteAction x₀ Δx N Ld)
      (∑ l ∈ (cellIndices N).attach,
        (fderiv ℝ (Ld l.1) (cellBoundaryRestrictCLM x₀ Δx N l.1 l.2 u_skel)).comp
          (cellBoundaryRestrictCLM x₀ Δx N l.1 l.2)) ((fun s : ℝ ↦ u_skel + s • δu) 0) := by
    simpa using hasFDerivAt_skeletonDiscreteAction hLd
  have hdir := hfd.comp_hasDerivAt 0 hline
  let emb : {l // l ∈ incidentCells N v} ↪ {l // l ∈ cellIndices N} :=
    ⟨fun l ↦ ⟨l.1, incidentCells_subset_cellIndices l.2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let F : {l // l ∈ cellIndices N} → ℝ := fun l ↦
    fderiv ℝ (Ld l.1) (cellBoundaryRestrictCLM x₀ Δx N l.1 l.2 u_skel)
      (cellBoundaryRestrictCLM x₀ Δx N l.1 l.2 δu)
  have hsum_eq : ((∑ l ∈ (cellIndices N).attach,
      (fderiv ℝ (Ld l.1) (cellBoundaryRestrictCLM x₀ Δx N l.1 l.2 u_skel)).comp
        (cellBoundaryRestrictCLM x₀ Δx N l.1 l.2)) δu) =
      ∑ l ∈ (incidentCells N v).attach, F (emb l) := by
    rw [sum_apply]; change ∑ l ∈ (cellIndices N).attach, F l = _
    rw [← Finset.sum_map (incidentCells N v).attach emb F]; symm
    refine Finset.sum_subset (fun _ _ ↦ Finset.mem_attach _ _) fun l _ hnotMem ↦ ?_
    have hnot : l.1 ∉ incidentCells N v := fun hmem ↦
      hnotMem (Finset.mem_map.mpr ⟨⟨l.1, hmem⟩, Finset.mem_attach _ _, rfl⟩)
    simp only [F, hsupp l.1 l.2 hnot, map_zero]
  rw [hsum_eq] at hdir; exact ⟨fun h0 ↦ hdir.unique h0, fun h0 ↦ h0 ▸ hdir⟩

/-- Open `2 Δx`-star `∏ r, (x_v r - Δx r, x_v r + Δx r)` around grid vertex `v`. -/
def vertexStarOpenBox (x₀ Δx : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℕ) : Set (Fin (n + 1) → ℝ) :=
  openBox (fun r ↦ gridPoint x₀ Δx v r - Δx r) (fun r ↦ gridPoint x₀ Δx v r + Δx r)

theorem vertexStarOpenBox_def (x₀ Δx : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℕ) :
    vertexStarOpenBox x₀ Δx v =
      openBox (fun r ↦ gridPoint x₀ Δx v r - Δx r) (fun r ↦ gridPoint x₀ Δx v r + Δx r) := rfl

/-- **Discrete Euler--Lagrange equations at interior vertices (`def:DEL`, `\eqref{eq:DEL}`):**
For `v ∈ interiorVertices N`, `0 < Δx r`, and `δu` supported in `vertexStarOpenBox x₀ Δx v`, `δu`
vanishes outside `openBox x₀ (gridPoint N)` and on `∂X^l` (`l ∉ incidentCells N v`), reducing
stationarity to the incident-cell DEL equation. -/
theorem skeletonDEL_incidentCells {x₀ Δx : Fin (n + 1) → ℝ} (hΔx : ∀ r, 0 < Δx r)
    {N v : Fin (n + 1) → ℕ} (hv : v ∈ interiorVertices N)
    {Ld : (l : Fin (n + 1) → ℕ) → C(cellBoundary x₀ Δx l, E) → ℝ}
    {u_skel : C(meshSkeleton x₀ Δx N, E)}
    (hLd : ∀ (l : Fin (n + 1) → ℕ) (hl : l ∈ cellIndices N),
      DifferentiableAt ℝ (Ld l) (cellBoundaryRestrictCLM x₀ Δx N l hl u_skel))
    {δu : C(meshSkeleton x₀ Δx N, E)}
    (hsupp_star : ∀ x : meshSkeleton x₀ Δx N, x.1 ∉ vertexStarOpenBox x₀ Δx v → δu x = 0) :
    (∀ x : meshSkeleton x₀ Δx N, x.1 ∉ openBox x₀ (gridPoint x₀ Δx N) → δu x = 0) ∧
    (∀ (l : Fin (n + 1) → ℕ) (hl : l ∈ cellIndices N),
      l ∉ incidentCells N v → cellBoundaryRestrictCLM x₀ Δx N l hl δu = 0) ∧
    (HasDerivAt (fun s : ℝ ↦ skeletonDiscreteAction x₀ Δx N Ld (u_skel + s • δu)) 0 0 ↔
      ∑ l ∈ (incidentCells N v).attach,
        fderiv ℝ (Ld l.1)
          (cellBoundaryRestrictCLM x₀ Δx N l.1 (incidentCells_subset_cellIndices l.2) u_skel)
          (cellBoundaryRestrictCLM x₀ Δx N l.1 (incidentCells_subset_cellIndices l.2) δu) = 0) := by
  have hstar_open : vertexStarOpenBox x₀ Δx v ⊆ openBox x₀ (gridPoint x₀ Δx N) := by
    intro x hx; rw [vertexStarOpenBox_def, openBox_def] at hx; rw [openBox_def]; intro r _
    obtain ⟨hv_pos, hv_lt⟩ := mem_interiorVertices_iff.mp hv r
    obtain ⟨hx1, hx2⟩ := hx r (Set.mem_univ r)
    have hge1 : (1 : ℝ) ≤ (v r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hv_pos
    have hleN : (v r : ℝ) + 1 ≤ (N r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hv_lt
    have hmul0 := mul_nonneg (show 0 ≤ (v r : ℝ) - 1 by linarith) (hΔx r).le
    have hmulN := mul_le_mul_of_nonneg_right hleN (hΔx r).le
    dsimp only [gridPoint_apply] at hx1 hx2 ⊢; exact ⟨by linarith, by linarith⟩
  have hsupp_cells : ∀ (l : Fin (n + 1) → ℕ) (hl : l ∈ cellIndices N),
      l ∉ incidentCells N v → cellBoundaryRestrictCLM x₀ Δx N l hl δu = 0 := by
    intro l hl hnot; ext x; apply hsupp_star ⟨x.1, subset_meshSkeleton_of_mem_cellIndices hl x.2⟩
    intro hxv; apply hnot; rw [mem_incidentCells_iff]
    refine ⟨hl, fun r ↦ decide (v r = l r + 1), ?_⟩; ext r; rw [cellVertex_def]
    have hxl : x.1 ∈ cellBox x₀ Δx l := Set.sdiff_subset x.2
    have h1 : x₀ r + (l r : ℝ) * Δx r ≤ x.1 r := hxl.1 r
    have h2 : x.1 r ≤ x₀ r + ((l r + 1 : ℕ) : ℝ) * Δx r := hxl.2 r
    rw [vertexStarOpenBox_def, openBox_def] at hxv
    obtain ⟨h3, h4⟩ := hxv r (Set.mem_univ r); dsimp only [gridPoint_apply] at h3 h4
    have hc1 : (l r : ℝ) < (v r : ℝ) + 1 := lt_of_mul_lt_mul_right (by linarith) (hΔx r).le
    have hc2 : (v r : ℝ) - 1 < ((l r + 1 : ℕ) : ℝ) :=
      lt_of_mul_lt_mul_right (by linarith) (hΔx r).le
    have hn1 : l r < v r + 1 := by exact_mod_cast hc1
    have hn2 : v r < l r + 2 := by
      exact_mod_cast (show (v r : ℝ) < (l r : ℝ) + 2 by push_cast at hc2; linarith)
    by_cases heq : v r = l r + 1
    · simp [heq]
    · simp [show v r = l r by omega]
  exact ⟨fun x hx ↦ hsupp_star x fun hs ↦ hx (hstar_open hs),
    hsupp_cells, skeletonDEL_incidentCells_iff hLd hsupp_cells⟩

/-- **Vertex-factorization bridge (`\eqref{eq:DiscreteS}` vs `\eqref{eq:DiscreteS1}`):**
When the skeleton discrete Lagrangian evaluates cell vertex values scaled by `Δvol`,
`skeletonDiscreteAction` on `u|_{∂X_d}` equals `generalDiscreteAction` on `m ↦ u(x^m)`. -/
theorem skeletonDiscreteAction_vertexFactor_eq_generalDiscreteAction
    {x₀ Δx : Fin (n + 1) → ℝ} (hΔx : ∀ r, 0 ≤ Δx r) (N : Fin (n + 1) → ℕ) (Δvol : ℝ)
    (Ld : (Fin (n + 1) → ℕ) → ((Fin (n + 1) → Bool) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (hu : ContinuousOn u (meshSkeleton x₀ Δx N)) :
    skeletonDiscreteAction x₀ Δx N (vertexCellLagrangian hΔx Δvol Ld)
        (restrictToMeshSkeleton x₀ Δx N u hu) =
      generalDiscreteAction N Δvol Ld (fun m ↦ u (gridPoint x₀ Δx m)) := by
  rw [skeletonDiscreteAction_def, generalDiscreteAction_def]
  simp only [cellBoundaryRestrictCLM_restrictToMeshSkeleton, vertexCellLagrangian_def,
    restrictToCellBoundary_apply]
  exact Finset.sum_attach (cellIndices N) fun l ↦
    Ld l (fun ε ↦ u (gridPoint x₀ Δx (cellVertex l ε))) * Δvol

end SkeletonVariationalPrinciple

/-! ### 3. Exact Discrete Lagrangian (`eq:ExactLd`), Box Additivity & Observation 1 -/

section ExactDiscreteLagrangian
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def halfOpenCellBox (x₀ Δx : Fin (n + 1) → ℝ) (l : Fin (n + 1) → ℕ) :
    Set (Fin (n + 1) → ℝ) :=
  Set.pi Set.univ fun r ↦ Set.Ico (gridPoint x₀ Δx l r) (gridPoint x₀ Δx (fun r' ↦ l r' + 1) r)

private lemma biUnion_halfOpenCellBox_eq {x₀ Δx : Fin (n + 1) → ℝ} (hΔx : ∀ r, 0 < Δx r)
    (N : Fin (n + 1) → ℕ) : (⋃ l ∈ cellIndices N, halfOpenCellBox x₀ Δx l) =
      Set.pi Set.univ fun r ↦ Set.Ico (x₀ r) (gridPoint x₀ Δx N r) := by
  ext x; simp only [halfOpenCellBox, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Ico]
  refine ⟨fun ⟨l, hl, hxl⟩ r ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hxl r
    have hmul0 := mul_nonneg (Nat.cast_nonneg (l r)) (hΔx r).le
    have hmulN : ((l r + 1 : ℕ) : ℝ) * Δx r ≤ (N r : ℝ) * Δx r := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt (mem_cellIndices_iff.mp hl r)) (hΔx r).le
    dsimp only [gridPoint_apply] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
  · let l : Fin (n + 1) → ℕ := fun r ↦ ⌊(x r - x₀ r) / Δx r⌋₊
    have hq0 : ∀ r, 0 ≤ (x r - x₀ r) / Δx r := fun r ↦
      div_nonneg (sub_nonneg.mpr (hx r).1) (hΔx r).le
    have hqN : ∀ r, (x r - x₀ r) / Δx r < (N r : ℝ) := fun r ↦ by
      rw [div_lt_iff₀ (hΔx r)]; have h2 := (hx r).2; dsimp only [gridPoint_apply] at h2; linarith
    refine ⟨l, mem_cellIndices_iff.mpr fun r ↦ (Nat.floor_lt (hq0 r)).mpr (hqN r), fun r ↦ ?_⟩
    have hfl := (le_div_iff₀ (hΔx r)).mp (Nat.floor_le (hq0 r))
    have hfl1 := (div_lt_iff₀ (hΔx r)).mp (Nat.lt_floor_add_one ((x r - x₀ r) / Δx r))
    dsimp only [gridPoint_apply]; push_cast; exact ⟨by linarith, by linarith⟩

private lemma halfOpenCellBox_disjoint_lt {x₀ Δx : Fin (n + 1) → ℝ} (hΔx : ∀ r, 0 < Δx r)
    {l₁ l₂ : Fin (n + 1) → ℕ} {r : Fin (n + 1)} (hlt : l₁ r < l₂ r)
    {x : Fin (n + 1) → ℝ} (hx₁ : x ∈ halfOpenCellBox x₀ Δx l₁)
    (hx₂ : x ∈ halfOpenCellBox x₀ Δx l₂) : False := by
  have h1 := (hx₁ r (Set.mem_univ r)).2; have h2 := (hx₂ r (Set.mem_univ r)).1
  have hle : ((l₁ r + 1 : ℕ) : ℝ) * Δx r ≤ (l₂ r : ℝ) * Δx r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (hΔx r).le
  dsimp only [gridPoint_apply] at h1 h2; linarith

/-- **Box-partition additivity of `boxAction`:** for `0 < Δx r` and integrable Lagrangian density
on `[x₀, gridPoint x₀ Δx N]`, the total action equals the sum of cell actions. -/
theorem boxAction_eq_sum_cellBoxes {x₀ Δx : Fin (n + 1) → ℝ} (hΔx : ∀ r, 0 < Δx r)
    (N : Fin (n + 1) → ℕ) (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E)
    (hint : IntegrableOn (fun x ↦ L x (u x) (gradCoord u x)) (Set.Icc x₀ (gridPoint x₀ Δx N))) :
    boxAction L u x₀ (gridPoint x₀ Δx N) =
      ∑ l ∈ cellIndices N,
        boxAction L u (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1)) := by
  let f : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ L x (u x) (gradCoord u x)
  have hae_full : (Set.pi Set.univ fun r ↦ Set.Ico (x₀ r) (gridPoint x₀ Δx N r)) =ᵐ[volume]
      Set.Icc x₀ (gridPoint x₀ Δx N) := Measure.univ_pi_Ico_ae_eq_Icc
  rw [boxAction_def, setIntegral_congr_set hae_full.symm, ← biUnion_halfOpenCellBox_eq hΔx N]
  have hdisj :
      Set.Pairwise (↑(cellIndices N)) (Function.onFun Disjoint (halfOpenCellBox x₀ Δx)) := by
    intro l₁ _ l₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    rcases lt_or_gt_of_ne (Function.ne_iff.mp hne).choose_spec with hlt | hgt
    · exact halfOpenCellBox_disjoint_lt hΔx hlt hx₁ hx₂
    · exact halfOpenCellBox_disjoint_lt hΔx hgt hx₂ hx₁
  have hint_cells : ∀ l ∈ cellIndices N, IntegrableOn f (halfOpenCellBox x₀ Δx l) := fun l hl ↦
    hint.mono_set fun x hx ↦ by
      have hmem : x ∈ ⋃ m ∈ cellIndices N, halfOpenCellBox x₀ Δx m := Set.mem_biUnion hl hx
      rw [biUnion_halfOpenCellBox_eq hΔx N] at hmem
      exact ⟨fun r ↦ (hmem r (Set.mem_univ r)).1, fun r ↦ (hmem r (Set.mem_univ r)).2.le⟩
  rw [MeasureTheory.integral_biUnion_finset (cellIndices N) (s := halfOpenCellBox x₀ Δx)
    (fun _ _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) hdisj hint_cells]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hae_cell : halfOpenCellBox x₀ Δx l =ᵐ[volume]
      Set.Icc (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1)) :=
    Measure.univ_pi_Ico_ae_eq_Icc
  rw [boxAction_def, setIntegral_congr_set hae_cell]

/-- Agreement of `u` and `v` on `[a, b]` implies `boxAction L u a b = boxAction L v a b`. -/
theorem boxAction_congr_Icc {a b : Fin (n + 1) → ℝ}
    (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ)
    {u v : (Fin (n + 1) → ℝ) → E} (h : Set.EqOn u v (Set.Icc a b)) :
    boxAction L u a b = boxAction L v a b := by
  have hae : openBox a b =ᵐ[volume] Set.Icc a b := by
    rw [openBox_def]; exact Measure.univ_pi_Ioo_ae_eq_Icc
  rw [boxAction_def, boxAction_def, setIntegral_congr_set hae.symm, setIntegral_congr_set hae.symm]
  refine setIntegral_congr_fun (isOpen_openBox a b).measurableSet fun x hx ↦ ?_
  have hev : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem ((isOpen_openBox a b).mem_nhds hx)
    fun y hy ↦ h (openBox_subset_Icc a b hy)
  have hgrad : gradCoord u x = gradCoord v x := by
    ext j; simp only [gradCoord_def, partialDerivCoord_def, hev.fderiv_eq]
  rw [h (openBox_subset_Icc a b hx), hgrad]

/-- Exact discrete Lagrangian `L_d^exact(u_{∂X^l}) = ∫_{X^l} L(x, u(x), ∇u(x)) dx`. -/
noncomputable def exactCellLagrangian
    (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ) (x₀ Δx : Fin (n + 1) → ℝ)
    (sol : (l : Fin (n + 1) → ℕ) → C(cellBoundary x₀ Δx l, E) → ((Fin (n + 1) → ℝ) → E))
    (l : Fin (n + 1) → ℕ) (u_bd : C(cellBoundary x₀ Δx l, E)) : ℝ :=
  boxAction L (sol l u_bd) (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1))

theorem exactCellLagrangian_def
    (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ) (x₀ Δx : Fin (n + 1) → ℝ)
    (sol : (l : Fin (n + 1) → ℕ) → C(cellBoundary x₀ Δx l, E) → ((Fin (n + 1) → ℝ) → E))
    (l : Fin (n + 1) → ℕ) (u_bd : C(cellBoundary x₀ Δx l, E)) :
    exactCellLagrangian L x₀ Δx sol l u_bd =
      boxAction L (sol l u_bd) (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1)) := rfl

/-- **Observation 1 (`Appendix.tex` line 175): `S(u) = S_d^exact(u|_{∂X_d})` on EL solutions.** -/
theorem exactDiscreteAction_eq_boxAction_of_unique_dirichlet
    {x₀ Δx : Fin (n + 1) → ℝ} (hΔx : ∀ r, 0 < Δx r) (N : Fin (n + 1) → ℕ)
    {L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ}
    (hL : Continuous fun z : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦ L z.1 z.2.1 z.2.2)
    {sol : (l : Fin (n + 1) → ℕ) → C(cellBoundary x₀ Δx l, E) → ((Fin (n + 1) → ℝ) → E)}
    (huniq : ∀ (l : Fin (n + 1) → ℕ), l ∈ cellIndices N →
      ∀ (u_bd : C(cellBoundary x₀ Δx l, E)) (v : (Fin (n + 1) → ℝ) → E),
        (∀ x ∈ cellBox x₀ Δx l, ContDiffAt ℝ 2 v x) →
        (∀ x ∈ openBox (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1)),
          boxEulerLagrange L v x = 0) →
        (∀ x : cellBoundary x₀ Δx l, v x.1 = u_bd x) →
        Set.EqOn (sol l u_bd) v (cellBox x₀ Δx l))
    {u : (Fin (n + 1) → ℝ) → E}
    (hu : ∀ x ∈ Set.Icc x₀ (gridPoint x₀ Δx N), ContDiffAt ℝ 2 u x)
    (hEL : ∀ x ∈ openBox x₀ (gridPoint x₀ Δx N), boxEulerLagrange L u x = 0) :
    let hu_skel : ContinuousOn u (meshSkeleton x₀ Δx N) :=
      ContinuousOn.mono (fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt)
        (meshSkeleton_subset_Icc (fun r ↦ (hΔx r).le) N)
    boxAction L u x₀ (gridPoint x₀ Δx N) =
      skeletonDiscreteAction x₀ Δx N (exactCellLagrangian L x₀ Δx sol)
        (restrictToMeshSkeleton x₀ Δx N u hu_skel) := by
  intro hu_skel
  have hu_cont : ContinuousOn u (Set.Icc x₀ (gridPoint x₀ Δx N)) :=
    fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hgu_cont : ContinuousOn (gradCoord u) (Set.Icc x₀ (gridPoint x₀ Δx N)) := fun x hx ↦
    (continuousAt_pi.mpr fun _ ↦ (((hu x hx).fderiv_right (m := 0) one_le_two).clm_apply
      contDiffAt_const).continuousAt).continuousWithinAt
  have hint : IntegrableOn (fun x ↦ L x (u x) (gradCoord u x)) (Set.Icc x₀ (gridPoint x₀ Δx N)) :=
    (hL.comp_continuousOn (continuousOn_id.prodMk (hu_cont.prodMk hgu_cont))).integrableOn_Icc
  rw [boxAction_eq_sum_cellBoxes hΔx N L u hint, skeletonDiscreteAction_def,
    ← Finset.sum_attach (cellIndices N)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [exactCellLagrangian_def]
  exact (boxAction_congr_Icc L <| huniq l.1 l.2
    (cellBoundaryRestrictCLM x₀ Δx N l.1 l.2 (restrictToMeshSkeleton x₀ Δx N u hu_skel)) u
    (fun x hx ↦ hu x (cellBox_subset_Icc (fun r ↦ (hΔx r).le) l.2 hx))
    (fun x hx ↦ hEL x (openBox_cell_subset_openBox (fun r ↦ (hΔx r).le) l.2 hx))
    (fun _ ↦ rfl)).symm

end ExactDiscreteLagrangian

end Papers.arxiv_2308_05082
