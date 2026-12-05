module

public import Papers.arxiv_2302_02279.Defs

import PaperLib.Optimization.Minimax.EnvelopeDirDeriv

/-!
# Semi-Infinite Linear Systems, Hoffman Constants, Interior-Boundary Geometry, and Examples

Semi-infinite linear inequality systems, Hoffman constants, interior and boundary characterizations
with non-degeneracy counterexamples, and explicit two-dimensional minimax and perturbation examples
for Section 4 of Zhou Wei, Michel Théra, and Jen-Chih Yao, *Primal Characterizations of Stability of
Error Bounds for Semi-infinite Convex Constraint Systems in Banach Spaces* (`arXiv:2302.02279v1`).

## Main declarations

* **Semi-infinite linear system carriers and constraint-map bridges**:
  `Papers.arxiv_2302_02279.linearSolSet`, `Papers.arxiv_2302_02279.linearSolSet_def`,
  `Papers.arxiv_2302_02279.mem_linearSolSet_iff`,
  `Papers.arxiv_2302_02279.isClosed_linearSolSet`,
  `Papers.arxiv_2302_02279.convex_linearSolSet`,
  `Papers.arxiv_2302_02279.linearSolSet_eq_interior_union_frontier`,
  `Papers.arxiv_2302_02279.linearMaxResidual`, `Papers.arxiv_2302_02279.linearMaxResidual_def`,
  `Papers.arxiv_2302_02279.linearMaxResidual_apply_eq_sSup`,
  `Papers.arxiv_2302_02279.linearActiveSet`, `Papers.arxiv_2302_02279.linearActiveSet_def`,
  `Papers.arxiv_2302_02279.mem_linearActiveSet_iff`,
  `Papers.arxiv_2302_02279.isCompact_linearActiveSet`,
  `Papers.arxiv_2302_02279.nonempty_linearActiveSet`,
  `Papers.arxiv_2302_02279.linearConstraintMap`,
  `Papers.arxiv_2302_02279.linearConstraintMap_def`,
  `Papers.arxiv_2302_02279.linearConstraintMap_apply`,
  `Papers.arxiv_2302_02279.convexOn_constraintSlice_linearConstraintMap`,
  `Papers.arxiv_2302_02279.rightDirDeriv_constraintSlice_linearConstraintMap`,
  `Papers.arxiv_2302_02279.systemSolSet_linearConstraintMap`,
  `Papers.arxiv_2302_02279.maxConstraintFun_linearConstraintMap`,
  `Papers.arxiv_2302_02279.systemActiveSet_linearConstraintMap`,
  `Papers.arxiv_2302_02279.le_linearMaxResidual`,
  `Papers.arxiv_2302_02279.linearMaxResidual_le_iff`,
  `Papers.arxiv_2302_02279.exists_apply_eq_linearMaxResidual`,
  `Papers.arxiv_2302_02279.continuous_linearMaxResidual`,
  `Papers.arxiv_2302_02279.convexOn_linearMaxResidual`,
  `Papers.arxiv_2302_02279.linearSolSet_eq_sublevelZero`,
  `Papers.arxiv_2302_02279.notMem_linearSolSet_iff_pos`,
  `Papers.arxiv_2302_02279.linearMaxResidual_eq_zero_of_mem_frontier`,
  `Papers.arxiv_2302_02279.mem_linearActiveSet_iff_eq_of_mem_frontier`.
* **Hoffman constant, minimax value, and linear data perturbations**:
  `Papers.arxiv_2302_02279.HasLinearGlobalErrorBound`,
  `Papers.arxiv_2302_02279.hasLinearGlobalErrorBound_def`,
  `Papers.arxiv_2302_02279.hasLinearGlobalErrorBound_iff`,
  `Papers.arxiv_2302_02279.systemHasGlobalErrorBound_linearConstraintMap`,
  `Papers.arxiv_2302_02279.hoffmanConstant`, `Papers.arxiv_2302_02279.hoffmanConstant_def`,
  `Papers.arxiv_2302_02279.hoffmanConstant_eq_systemGlobalErrorModulus`,
  `Papers.arxiv_2302_02279.hoffmanConstant_eq_iInf`,
  `Papers.arxiv_2302_02279.le_hoffmanConstant_iff`,
  `Papers.arxiv_2302_02279.hasLinearGlobalErrorBound_iff_pos_hoffmanConstant`,
  `Papers.arxiv_2302_02279.hoffmanConstant_le_of_notMem`,
  `Papers.arxiv_2302_02279.linearMinimaxVal`, `Papers.arxiv_2302_02279.linearMinimaxVal_def`,
  `Papers.arxiv_2302_02279.systemMinimaxVal_linearConstraintMap`,
  `Papers.arxiv_2302_02279.rightDirDeriv_linearMaxResidual`,
  `Papers.arxiv_2302_02279.minUnitDirDeriv_linearMaxResidual`,
  `Papers.arxiv_2302_02279.perturbedLinearAStar`,
  `Papers.arxiv_2302_02279.perturbedLinearAStar_def`,
  `Papers.arxiv_2302_02279.perturbedLinearAStar_apply`,
  `Papers.arxiv_2302_02279.continuous_perturbedLinearAStar`,
  `Papers.arxiv_2302_02279.perturbedLinearB`, `Papers.arxiv_2302_02279.perturbedLinearB_def`,
  `Papers.arxiv_2302_02279.perturbedLinearB_apply`,
  `Papers.arxiv_2302_02279.continuous_perturbedLinearB`,
  `Papers.arxiv_2302_02279.linearConstraintMap_perturbed`,
  `Papers.arxiv_2302_02279.linearMaxResidual_perturbed`,
  `Papers.arxiv_2302_02279.linearActiveSet_perturbed`.
* **Interior and boundary of semi-infinite linear systems and zero-constraint counterexamples**:
  `Papers.arxiv_2302_02279.strictLinearSolSet_subset_interior`,
  `Papers.arxiv_2302_02279.interior_linearSolSet_eq`,
  `Papers.arxiv_2302_02279.interior_linearSolSet_eq_of_ne_zero`,
  `Papers.arxiv_2302_02279.mem_frontier_linearSolSet_iff`,
  `Papers.arxiv_2302_02279.mem_frontier_linearSolSet_iff_of_ne_zero`,
  `Papers.arxiv_2302_02279.not_interior_linearSolSet_eq_of_zero_constraint`,
  `Papers.arxiv_2302_02279.not_interior_linearSolSet_eq_Icc`.
* **Three-constraint planar minimax system (`T = Fin 3`, `EuclideanSpace ℝ (Fin 2)`)**:
  `Papers.arxiv_2302_02279.example41AStar`, `Papers.arxiv_2302_02279.example41AStar_def`,
  `Papers.arxiv_2302_02279.example41B`, `Papers.arxiv_2302_02279.example41B_def`,
  `Papers.arxiv_2302_02279.zero_mem_linearSolSet_example41`,
  `Papers.arxiv_2302_02279.example41_isLeast_J1`,
  `Papers.arxiv_2302_02279.example41_linearMinimaxVal_J1`,
  `Papers.arxiv_2302_02279.example41_isLeast_J2`,
  `Papers.arxiv_2302_02279.example41_linearMinimaxVal_J2`,
  `Papers.arxiv_2302_02279.example41_J2_paper_vector_disproof`,
  `Papers.arxiv_2302_02279.example41_isLeast_J3`,
  `Papers.arxiv_2302_02279.example41_linearMinimaxVal_J3`,
  `Papers.arxiv_2302_02279.example41_isLeast_J4`,
  `Papers.arxiv_2302_02279.example41_linearMinimaxVal_J4`,
  `Papers.arxiv_2302_02279.example41_J4_paper_value_disproof`,
  `Papers.arxiv_2302_02279.example41_linearMinimaxVal_singleton_zero`,
  `Papers.arxiv_2302_02279.example41_linearMinimaxVal_singleton_one`,
  `Papers.arxiv_2302_02279.example41_linearMinimaxVal_singleton_two`,
  `Papers.arxiv_2302_02279.example41_abs_linearMinimaxVal_singleton_mem`,
  `Papers.arxiv_2302_02279.example41_abs_linearMinimaxVal_ge`,
  `Papers.arxiv_2302_02279.example41_isLeast_abs_linearMinimaxVal`.
* **Two-constraint planar perturbation system (`T = Fin 2`, `EuclideanSpace ℝ (Fin 2)`)**:
  `Papers.arxiv_2302_02279.example42AStar`, `Papers.arxiv_2302_02279.example42AStar_def`,
  `Papers.arxiv_2302_02279.example42B`, `Papers.arxiv_2302_02279.example42B_def`,
  `Papers.arxiv_2302_02279.linearSolSet_example42`,
  `Papers.arxiv_2302_02279.zero_mem_frontier_linearSolSet_example42`,
  `Papers.arxiv_2302_02279.linearActiveSet_example42_zero`,
  `Papers.arxiv_2302_02279.example42_isLeast_univ`,
  `Papers.arxiv_2302_02279.example42_linearMinimaxVal_univ`,
  `Papers.arxiv_2302_02279.example42UStar`, `Papers.arxiv_2302_02279.example42UStar_def`,
  `Papers.arxiv_2302_02279.norm_example42UStar`,
  `Papers.arxiv_2302_02279.norm_example42UStar_of_nonneg`,
  `Papers.arxiv_2302_02279.example42PerturbedAStar`,
  `Papers.arxiv_2302_02279.example42PerturbedAStar_def`,
  `Papers.arxiv_2302_02279.example42PerturbedAStar_eq_perturbedLinearAStar`,
  `Papers.arxiv_2302_02279.example42Point`, `Papers.arxiv_2302_02279.example42Point_def`,
  `Papers.arxiv_2302_02279.linearMaxResidual_example42Perturbed`,
  `Papers.arxiv_2302_02279.mem_linearSolSet_example42Perturbed_iff`,
  `Papers.arxiv_2302_02279.linearSolSet_example42Perturbed`,
  `Papers.arxiv_2302_02279.example42_linearMaxResidual_point`,
  `Papers.arxiv_2302_02279.example42_infDist_of_le_two`,
  `Papers.arxiv_2302_02279.example42_residual_div_infDist_of_le_two`,
  `Papers.arxiv_2302_02279.example42_infDist_of_two_le`,
  `Papers.arxiv_2302_02279.example42_infDist_ne_sqrt2_mul_at_four`,
  `Papers.arxiv_2302_02279.example42_hoffmanConstant_lt`.

## Source correspondence

Read against `stability_of_error_bound_for_SCC.tex`
(`arXiv:2302.02279v1`):

* Section 4 semi-infinite linear system carriers and Hoffman constant (lines 1174–1205, 1263–1276):
  `\label{4-1a}` (`linearSolSet`), residual and active set lines 1181–1185 (`linearMaxResidual`,
  `linearActiveSet`, `isCompact_linearActiveSet`), `\label{4-2a}` (`HasLinearGlobalErrorBound`),
  `\label{4-3a}` and line 1197 (`hoffmanConstant`, `hoffmanConstant_eq_iInf`,
  `hoffmanConstant_eq_systemGlobalErrorModulus`), line 1204
  (`linearSolSet_eq_interior_union_frontier`), minimax value (`linearMinimaxVal`,
  `systemMinimaxVal_linearConstraintMap`), and `\label{4-7a}` / `\label{4-9a}` perturbations
  (`perturbedLinearAStar`, `perturbedLinearB`, `linearConstraintMap_perturbed`).
* Proposition 4.1 (`\label{pro4.1}`, lines 1209–1248):
  `strictLinearSolSet_subset_interior`, `interior_linearSolSet_eq`,
  `interior_linearSolSet_eq_of_ne_zero`, `mem_frontier_linearSolSet_iff`,
  `mem_frontier_linearSolSet_iff_of_ne_zero`.
* Example 4.1 (`\label{4-10a}`, lines 1315–1342): `example41AStar`, `example41B`,
  `zero_mem_linearSolSet_example41`, `example41_isLeast_J1` through
  `example41_isLeast_abs_linearMinimaxVal`.
* Example 4.2 (`\label{4-12a}`, lines 1347–1372): `example42AStar`, `example42B`,
  `linearSolSet_example42` through `example42_hoffmanConstant_lt`.

## Formalization Notes

Statement discrepancies and example calculation notes in Section 4 of `arXiv:2302.02279v1`:

* **Proposition 4.1 (`\label{pro4.1}`, `\eqref{4-4a}`–`\eqref{4-5a}`, lines 1209–1230)**: The
  forward inclusion proof on line 1226 selects a unit vector $u_t \in \mathbb{X}$ with
  $\langle a^*(t), u_t \rangle > 0$ at an active index satisfying
  $\langle a^*(t), \bar{x} \rangle = b(t)$, which requires $a^*(t) \neq 0$ whenever $b(t) = 0$,
  i.e. $a^*(t) = 0 \implies b(t) \neq 0$. Without excluding identically satisfied zero constraints
  $\langle 0, x \rangle \le 0$, an interior point $\bar{x} \in \mathrm{int}(\mathcal{S}_{a^*,b})$
  satisfies $\langle a^*(t), \bar{x} \rangle = b(t) = 0$ at any index with
  $(a^*(t), b(t)) = (0, 0)$ (`not_interior_linearSolSet_eq_of_zero_constraint` on `T = Fin 2` and
  `not_interior_linearSolSet_eq_Icc` on `T = [0, 1]`). The reverse inclusion holds unconditionally
  (`strictLinearSolSet_subset_interior`), and the full interior and boundary characterizations hold
  under `∀ t, aStar t = 0 → b t ≠ 0` (`interior_linearSolSet_eq`, `mem_frontier_linearSolSet_iff`).
* **Example 4.1 (lines 1332–1334)**: For $J_2 = \{2, 3\}$, the optimal value $\theta_2 =
  -\sqrt{2}/2$ is attained at $h_2 = (\sqrt{2}/2, \sqrt{2}/2)$ (`example41_isLeast_J2`), whereas
  at the printed vector $(-\sqrt{2}/2, -\sqrt{2}/2)$ the maximum over $J_2$ equals $+\sqrt{2}/2$
  (`example41_J2_paper_vector_disproof`). For $J_4 = \{1, 2, 3\}$, the optimal value attained at
  $h_4 = (-\sqrt{2}/2, -\sqrt{2}/2)$ is $\theta_4 = \sqrt{2}/2$ rather than $\sqrt{2}$
  (`example41_isLeast_J4`, `example41_J4_paper_value_disproof`). Because $|\theta_2| = |\theta_4| =
  \sqrt{2}/2$, the minimum modulus across all nonempty subsets $J \subseteq T$ remains
  $\sqrt{2}/2 > 0$ (`example41_abs_linearMinimaxVal_ge`, `example41_isLeast_abs_linearMinimaxVal`).
* **Example 4.2 (lines 1366–1371)**: For $u_\varepsilon = (-\varepsilon, \varepsilon)$, the
  distance formula $\mathbf{d}(u_\varepsilon, \mathcal{S}(a_\varepsilon^*, b_\varepsilon)) =
  \sqrt{2}\varepsilon$ (attained at $(0, 0)$) holds for $0 < \varepsilon \le 2$
  (`example42_infDist_of_le_two`), whereas for $\varepsilon > 2$ the nearest feasible point lies on
  the boundary ray $x_1 + (1 - \varepsilon)x_2 = 0$ ($x_2 < 0$) at distance
  $\varepsilon^2 / \sqrt{\varepsilon^2 - 2\varepsilon + 2} < \sqrt{2}\varepsilon$
  (`example42_infDist_of_two_le`, `example42_infDist_ne_sqrt2_mul_at_four`). Since
  $\varepsilon^2 / \sqrt{\varepsilon^2 - 2\varepsilon + 2} > \varepsilon$ for every
  $\varepsilon > 1$, the bound $\sigma(a_\varepsilon^*, b_\varepsilon) < \varepsilon$ holds for all
  $\varepsilon > 0$ (`example42_hoffmanConstant_lt`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2302_02279

/-! ### Semi-infinite linear inequality systems and constraint-map bridges -/

section LinearCarriers

variable {T X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Solution set `{x : X | ∀ t : T, aStar t x ≤ b t}` of a semi-infinite linear inequality system
indexed by `T` with normal functionals `aStar : T → StrongDual ℝ X` and right-hand sides
`b : T → ℝ`. -/
def linearSolSet (aStar : T → StrongDual ℝ X) (b : T → ℝ) : Set X :=
  {x : X | ∀ t : T, aStar t x ≤ b t}

theorem linearSolSet_def (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    linearSolSet aStar b = {x : X | ∀ t : T, aStar t x ≤ b t} := rfl

@[simp, grind =]
theorem mem_linearSolSet_iff {aStar : T → StrongDual ℝ X} {b : T → ℝ} {x : X} :
    x ∈ linearSolSet aStar b ↔ ∀ t : T, aStar t x ≤ b t := Iff.rfl

/-- The solution set `linearSolSet aStar b` of any family of continuous linear inequalities is
closed in `X`. -/
theorem isClosed_linearSolSet (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    IsClosed (linearSolSet aStar b) := by
  have heq : linearSolSet aStar b = ⋂ t : T, {x : X | aStar t x ≤ b t} := by ext x; simp
  exact heq ▸ isClosed_iInter fun t ↦ isClosed_le (aStar t).continuous continuous_const

/-- The solution set `linearSolSet aStar b` of a semi-infinite linear system is convex in `X`. -/
theorem convex_linearSolSet (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    Convex ℝ (linearSolSet aStar b) := by
  intro x hx y hy α β hα hβ hαβ t
  calc aStar t (α • x + β • y) = α * aStar t x + β * aStar t y := by
        simp [map_add, map_smul, smul_eq_mul]
    _ ≤ α * b t + β * b t :=
        add_le_add (mul_le_mul_of_nonneg_left (hx t) hα) (mul_le_mul_of_nonneg_left (hy t) hβ)
    _ = b t := by linear_combination b t * hαβ

/-- Decomposition of the closed solution set `linearSolSet aStar b` into its interior and
topological frontier. -/
theorem linearSolSet_eq_interior_union_frontier (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    linearSolSet aStar b =
      interior (linearSolSet aStar b) ∪ frontier (linearSolSet aStar b) := by
  simpa [(isClosed_linearSolSet aStar b).closure_eq] using
    (closure_eq_interior_union_frontier (s := linearSolSet aStar b))

/-- Pointwise maximum constraint residual
`Optimization.supEnvelope Set.univ (fun t y ↦ aStar t y - b t) x` of `(aStar, b)` at `x : X`. -/
def linearMaxResidual (aStar : T → StrongDual ℝ X) (b : T → ℝ) (x : X) : ℝ :=
  Optimization.supEnvelope Set.univ (fun t y ↦ aStar t y - b t) x

theorem linearMaxResidual_def (aStar : T → StrongDual ℝ X) (b : T → ℝ) (x : X) :
    linearMaxResidual aStar b x =
      Optimization.supEnvelope Set.univ (fun t y ↦ aStar t y - b t) x := rfl

/-- Pointwise `sSup` representation of `linearMaxResidual aStar b x`. -/
theorem linearMaxResidual_apply_eq_sSup (aStar : T → StrongDual ℝ X) (b : T → ℝ) (x : X) :
    linearMaxResidual aStar b x = sSup ((fun t : T ↦ aStar t x - b t) '' Set.univ) := by
  rw [linearMaxResidual_def, Optimization.supEnvelope_def]

/-- Active index set `Optimization.activeSupSet Set.univ (fun t y ↦ aStar t y - b t) x` attaining
`linearMaxResidual aStar b x`. -/
def linearActiveSet (aStar : T → StrongDual ℝ X) (b : T → ℝ) (x : X) : Set T :=
  Optimization.activeSupSet Set.univ (fun t y ↦ aStar t y - b t) x

theorem linearActiveSet_def (aStar : T → StrongDual ℝ X) (b : T → ℝ) (x : X) :
    linearActiveSet aStar b x =
      Optimization.activeSupSet Set.univ (fun t y ↦ aStar t y - b t) x := rfl

@[simp, grind =]
theorem mem_linearActiveSet_iff {aStar : T → StrongDual ℝ X} {b : T → ℝ} {x : X} {t : T} :
    t ∈ linearActiveSet aStar b x ↔ aStar t x - b t = linearMaxResidual aStar b x := by
  rw [linearActiveSet_def, Optimization.mem_activeSupSet_iff, linearMaxResidual_def]; simp

/-- Global error-bound property for the semi-infinite linear system `(aStar, b)`: there exists
`σ > 0` such that `ENNReal.ofReal σ * Metric.infEDist x (linearSolSet aStar b)` is bounded above by
`ENNReal.ofReal (max (linearMaxResidual aStar b x) 0)` for all `x : X`. -/
def HasLinearGlobalErrorBound (aStar : T → StrongDual ℝ X) (b : T → ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ x : X,
    ENNReal.ofReal σ * Metric.infEDist x (linearSolSet aStar b) ≤
      ENNReal.ofReal (max (linearMaxResidual aStar b x) 0)

theorem hasLinearGlobalErrorBound_def (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    HasLinearGlobalErrorBound aStar b =
      (∃ σ : ℝ, 0 < σ ∧ ∀ x : X,
        ENNReal.ofReal σ * Metric.infEDist x (linearSolSet aStar b) ≤
          ENNReal.ofReal (max (linearMaxResidual aStar b x) 0)) := rfl

@[simp, grind =]
theorem hasLinearGlobalErrorBound_iff {aStar : T → StrongDual ℝ X} {b : T → ℝ} :
    HasLinearGlobalErrorBound aStar b ↔
      ∃ σ : ℝ, 0 < σ ∧ ∀ x : X,
        ENNReal.ofReal σ * Metric.infEDist x (linearSolSet aStar b) ≤
          ENNReal.ofReal (max (linearMaxResidual aStar b x) 0) := Iff.rfl

/-- Hoffman constant of the semi-infinite linear system `(aStar, b)`, defined in `ℝ≥0∞` as the
supremum of `ENNReal.ofReal σ` over all `σ > 0` satisfying the global error bound on `X`. -/
def hoffmanConstant (aStar : T → StrongDual ℝ X) (b : T → ℝ) : ℝ≥0∞ :=
  sSup {c : ℝ≥0∞ | ∃ σ : ℝ, 0 < σ ∧ c = ENNReal.ofReal σ ∧ ∀ x : X,
    ENNReal.ofReal σ * Metric.infEDist x (linearSolSet aStar b) ≤
      ENNReal.ofReal (max (linearMaxResidual aStar b x) 0)}

theorem hoffmanConstant_def (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    hoffmanConstant aStar b =
      sSup {c : ℝ≥0∞ | ∃ σ : ℝ, 0 < σ ∧ c = ENNReal.ofReal σ ∧ ∀ x : X,
        ENNReal.ofReal σ * Metric.infEDist x (linearSolSet aStar b) ≤
          ENNReal.ofReal (max (linearMaxResidual aStar b x) 0)} := rfl

/-- Unit-sphere minimax directional value
`sInf ((fun h ↦ sSup ((fun t ↦ aStar t h) '' J)) '' Metric.sphere 0 1)` of `aStar` over `J`. -/
def linearMinimaxVal (aStar : T → StrongDual ℝ X) (J : Set T) : ℝ :=
  sInf ((fun h : X ↦ sSup ((fun t : T ↦ aStar t h) '' J)) '' Metric.sphere (0 : X) 1)

theorem linearMinimaxVal_def (aStar : T → StrongDual ℝ X) (J : Set T) :
    linearMinimaxVal aStar J =
      sInf ((fun h : X ↦ sSup ((fun t : T ↦ aStar t h) '' J)) '' Metric.sphere (0 : X) 1) := rfl

/-- Uniform rank-one perturbation `t ↦ aStar t + ε • uStar` of `aStar : T → StrongDual ℝ X`. -/
def perturbedLinearAStar (aStar : T → StrongDual ℝ X) (uStar : StrongDual ℝ X) (ε : ℝ) :
    T → StrongDual ℝ X :=
  fun t ↦ aStar t + ε • uStar

theorem perturbedLinearAStar_def (aStar : T → StrongDual ℝ X) (uStar : StrongDual ℝ X) (ε : ℝ) :
    perturbedLinearAStar aStar uStar ε = fun t ↦ aStar t + ε • uStar := rfl

@[simp, grind =]
theorem perturbedLinearAStar_apply (aStar : T → StrongDual ℝ X) (uStar : StrongDual ℝ X) (ε : ℝ)
    (t : T) : perturbedLinearAStar aStar uStar ε t = aStar t + ε • uStar := rfl

/-- Uniform shift `t ↦ b t + ε * uStar x₀` of `b : T → ℝ` anchored at `x₀ : X` along `uStar`. -/
def perturbedLinearB (b : T → ℝ) (uStar : StrongDual ℝ X) (x₀ : X) (ε : ℝ) : T → ℝ :=
  fun t ↦ b t + ε * uStar x₀

theorem perturbedLinearB_def (b : T → ℝ) (uStar : StrongDual ℝ X) (x₀ : X) (ε : ℝ) :
    perturbedLinearB b uStar x₀ ε = fun t ↦ b t + ε * uStar x₀ := rfl

@[simp, grind =]
theorem perturbedLinearB_apply (b : T → ℝ) (uStar : StrongDual ℝ X) (x₀ : X) (ε : ℝ) (t : T) :
    perturbedLinearB b uStar x₀ ε t = b t + ε * uStar x₀ := rfl

end LinearCarriers

section LinearTopologicalBridges

variable {T X : Type*} [TopologicalSpace T] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Bundled continuous constraint map `p ↦ aStar p.1 p.2 - b p.1 : C(T × X, ℝ)` associated with
continuous data `aStar : T → StrongDual ℝ X` and `b : T → ℝ`. -/
def linearConstraintMap {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) : C(T × X, ℝ) :=
  ⟨fun p ↦ aStar p.1 p.2 - b p.1,
    ((ha.comp continuous_fst).clm_apply continuous_snd).sub (hb.comp continuous_fst)⟩

theorem linearConstraintMap_def {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    linearConstraintMap ha hb =
      ⟨fun p ↦ aStar p.1 p.2 - b p.1,
        ((ha.comp continuous_fst).clm_apply continuous_snd).sub (hb.comp continuous_fst)⟩ := rfl

@[simp, grind =]
theorem linearConstraintMap_apply {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (p : T × X) :
    linearConstraintMap ha hb p = aStar p.1 p.2 - b p.1 := rfl

/-- Every parameter slice `constraintSlice (linearConstraintMap ha hb) t` is globally convex. -/
theorem convexOn_constraintSlice_linearConstraintMap {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (t : T) :
    ConvexOn ℝ Set.univ (constraintSlice (linearConstraintMap ha hb) t : X → ℝ) := by
  have heq : (constraintSlice (linearConstraintMap ha hb) t : X → ℝ) =
      (fun x : X ↦ (aStar t).toLinearMap x) + fun _ : X ↦ -b t := by ext x; simp [sub_eq_add_neg]
  exact heq ▸ ((aStar t).toLinearMap.convexOn convex_univ).add (convexOn_const _ convex_univ)

/-- The right directional derivative of `constraintSlice (linearConstraintMap ha hb) t` at `x` in
direction `v` equals `aStar t v`. -/
theorem rightDirDeriv_constraintSlice_linearConstraintMap {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (t : T) (x v : X) :
    TauCeti.rightDirDeriv (constraintSlice (linearConstraintMap ha hb) t) x v = aStar t v := by
  have hset : ((fun s : ℝ ↦ (constraintSlice (linearConstraintMap ha hb) t (x + s • v) -
      constraintSlice (linearConstraintMap ha hb) t x) / s) '' Ioi (0 : ℝ)) = {aStar t v} := by
    ext y
    simp only [constraintSlice_apply, linearConstraintMap_apply, map_add, map_smul, smul_eq_mul,
      mem_image, mem_Ioi, mem_singleton_iff]
    refine ⟨fun ⟨s, hs, hy⟩ ↦ hy.symm.trans (by field_simp [hs.ne']; ring),
      fun hy ↦ ⟨1, zero_lt_one, by rw [hy]; ring⟩⟩
  rw [rightDirDeriv_eq_sInf, hset, csInf_singleton]

@[simp, grind =]
theorem systemSolSet_linearConstraintMap {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    systemSolSet (linearConstraintMap ha hb) = linearSolSet aStar b := by ext x; simp

@[simp, grind =]
theorem maxConstraintFun_linearConstraintMap {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    maxConstraintFun (linearConstraintMap ha hb) = linearMaxResidual aStar b := by
  ext x; rw [maxConstraintFun_def, linearMaxResidual_def]; rfl

@[simp, grind =]
theorem systemActiveSet_linearConstraintMap {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) :
    systemActiveSet (linearConstraintMap ha hb) x = linearActiveSet aStar b x := by
  rw [systemActiveSet_def, linearActiveSet_def]; rfl

/-- Equivalence between `SystemHasGlobalErrorBound (linearConstraintMap ha hb)` and
`HasLinearGlobalErrorBound aStar b`. -/
theorem systemHasGlobalErrorBound_linearConstraintMap {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    SystemHasGlobalErrorBound (linearConstraintMap ha hb) ↔ HasLinearGlobalErrorBound aStar b := by
  rw [systemHasGlobalErrorBound_def, hasLinearGlobalErrorBound_def,
    systemSolSet_linearConstraintMap, maxConstraintFun_linearConstraintMap]

/-- Identification of `systemMinimaxVal (linearConstraintMap ha hb) x` with
`linearMinimaxVal aStar (linearActiveSet aStar b x)`. -/
theorem systemMinimaxVal_linearConstraintMap {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) :
    systemMinimaxVal (linearConstraintMap ha hb) x =
      linearMinimaxVal aStar (linearActiveSet aStar b x) := by
  rw [systemMinimaxVal_def, linearMinimaxVal_def, systemActiveSet_linearConstraintMap]
  congr 1; refine image_congr fun h _ ↦ ?_
  congr 1; exact image_congr fun t _ ↦ rightDirDeriv_constraintSlice_linearConstraintMap ha hb t x h

/-- Continuity of `perturbedLinearAStar aStar uStar ε` when `aStar` is continuous. -/
theorem continuous_perturbedLinearAStar {aStar : T → StrongDual ℝ X} (ha : Continuous aStar)
    (uStar : StrongDual ℝ X) (ε : ℝ) : Continuous (perturbedLinearAStar aStar uStar ε) := by
  rw [perturbedLinearAStar_def]; exact ha.add continuous_const

/-- Continuity of `perturbedLinearB b uStar x₀ ε` when `b` is continuous. -/
theorem continuous_perturbedLinearB {b : T → ℝ} (hb : Continuous b) (uStar : StrongDual ℝ X)
    (x₀ : X) (ε : ℝ) : Continuous (perturbedLinearB b uStar x₀ ε) := by
  rw [perturbedLinearB_def]; exact hb.add continuous_const

/-- Perturbing `(aStar, b)` by `(perturbedLinearAStar aStar uStar ε, perturbedLinearB b uStar x₀ ε)`
yields `systemLinearTilt (linearConstraintMap ha hb) x₀ uStar ε`. -/
theorem linearConstraintMap_perturbed {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) :
    linearConstraintMap (continuous_perturbedLinearAStar ha uStar ε)
        (continuous_perturbedLinearB hb uStar x₀ ε) =
      systemLinearTilt (linearConstraintMap ha hb) x₀ uStar ε := by
  ext ⟨t, x⟩
  simp only [linearConstraintMap_apply, perturbedLinearAStar_apply, perturbedLinearB_apply,
    add_apply, smul_apply, smul_eq_mul, systemLinearTilt_apply, map_sub]
  ring

end LinearTopologicalBridges

section LinearCompactOnly

variable {T X : Type*} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Over a compact index space `T`, `linearActiveSet aStar b x` is compact for every `x : X` when
`aStar` and `b` are continuous. -/
theorem isCompact_linearActiveSet {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) :
    IsCompact (linearActiveSet aStar b x) := by
  rw [← systemActiveSet_linearConstraintMap ha hb]
  exact isCompact_systemActiveSet (linearConstraintMap ha hb) x

/-- Pointwise upper bound `aStar t x - b t ≤ linearMaxResidual aStar b x` over compact `T`. -/
theorem le_linearMaxResidual {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (t : T) (x : X) :
    aStar t x - b t ≤ linearMaxResidual aStar b x := by
  simpa using le_maxConstraintFun (linearConstraintMap ha hb) t x

end LinearCompactOnly

section LinearCompactBridges

variable {T X : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Over a nonempty compact index space `T`, `linearActiveSet aStar b x` is nonempty for every `x`
when `aStar` and `b` are continuous. -/
theorem nonempty_linearActiveSet {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) :
    (linearActiveSet aStar b x).Nonempty := by
  rw [← systemActiveSet_linearConstraintMap ha hb]
  exact nonempty_systemActiveSet (linearConstraintMap ha hb) x

/-- Over a nonempty compact index space `T`, `linearMaxResidual aStar b x ≤ c` holds if and only if
`aStar t x - b t ≤ c` for all `t : T`. -/
theorem linearMaxResidual_le_iff {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) {c : ℝ} :
    linearMaxResidual aStar b x ≤ c ↔ ∀ t : T, aStar t x - b t ≤ c := by
  simpa using maxConstraintFun_le_iff (linearConstraintMap ha hb) x (b := c)

/-- Over a nonempty compact index space `T`, `linearMaxResidual aStar b x` is attained on `T`. -/
theorem exists_apply_eq_linearMaxResidual {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) :
    ∃ t : T, aStar t x - b t = linearMaxResidual aStar b x := by
  simpa using exists_apply_eq_maxConstraintFun (linearConstraintMap ha hb) x

/-- Over a nonempty compact index space `T`, `linearMaxResidual aStar b` is continuous on `X`. -/
theorem continuous_linearMaxResidual {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) : Continuous (linearMaxResidual aStar b) := by
  rw [← maxConstraintFun_linearConstraintMap ha hb]
  exact continuous_maxConstraintFun (linearConstraintMap ha hb)

/-- Over a nonempty compact index space `T`, `linearMaxResidual aStar b` is globally convex. -/
theorem convexOn_linearMaxResidual {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    ConvexOn ℝ Set.univ (linearMaxResidual aStar b) := by
  rw [← maxConstraintFun_linearConstraintMap ha hb, ← coe_maxConstraint]
  exact convexOn_maxConstraint (convexOn_constraintSlice_linearConstraintMap ha hb)

/-- Over a nonempty compact index space `T`, `linearSolSet aStar b` coincides with
`sublevelZero (linearMaxResidual aStar b)`. -/
theorem linearSolSet_eq_sublevelZero {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    linearSolSet aStar b = sublevelZero (linearMaxResidual aStar b) := by
  rw [← systemSolSet_linearConstraintMap ha hb, ← maxConstraintFun_linearConstraintMap ha hb]
  exact systemSolSet_eq_sublevelZero (linearConstraintMap ha hb)

/-- Over a nonempty compact index space `T`, `x ∉ linearSolSet aStar b` holds if and only if
`0 < linearMaxResidual aStar b x`. -/
theorem notMem_linearSolSet_iff_pos {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) {x : X} :
    x ∉ linearSolSet aStar b ↔ 0 < linearMaxResidual aStar b x := by
  rw [← systemSolSet_linearConstraintMap ha hb, ← maxConstraintFun_linearConstraintMap ha hb]
  exact notMem_systemSolSet_iff_pos

/-- Every boundary point `x ∈ frontier (linearSolSet aStar b)` satisfies
`linearMaxResidual aStar b x = 0` when `T` is nonempty and compact. -/
theorem linearMaxResidual_eq_zero_of_mem_frontier {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) {x : X}
    (hx : x ∈ frontier (linearSolSet aStar b)) : linearMaxResidual aStar b x = 0 := by
  rw [← systemSolSet_linearConstraintMap ha hb] at hx
  rw [← maxConstraintFun_linearConstraintMap ha hb]
  exact apply_eq_zero_of_mem_frontier_systemSolSet hx

/-- At any boundary point `x ∈ frontier (linearSolSet aStar b)`, `t ∈ linearActiveSet aStar b x`
holds if and only if `aStar t x = b t`. -/
theorem mem_linearActiveSet_iff_eq_of_mem_frontier {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) {x : X}
    (hx : x ∈ frontier (linearSolSet aStar b)) {t : T} :
    t ∈ linearActiveSet aStar b x ↔ aStar t x = b t := by
  rw [mem_linearActiveSet_iff, linearMaxResidual_eq_zero_of_mem_frontier ha hb hx, sub_eq_zero]

/-- Identification of `hoffmanConstant aStar b` with
`systemGlobalErrorModulus (linearConstraintMap ha hb)` over a nonempty compact index space `T`. -/
theorem hoffmanConstant_eq_systemGlobalErrorModulus {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    hoffmanConstant aStar b = systemGlobalErrorModulus (linearConstraintMap ha hb) := by
  let F := linearConstraintMap ha hb
  let M := systemGlobalErrorModulus F
  have hM_eq : M = globalErrorModulus (linearMaxResidual aStar b) := by
    dsimp only [M, F]
    rw [systemGlobalErrorModulus_eq_globalErrorModulus, maxConstraintFun_linearConstraintMap]
  have hmem (σ : ℝ) (hσ : 0 < σ) :
      (∀ x : X, ENNReal.ofReal σ * Metric.infEDist x (linearSolSet aStar b) ≤
        ENNReal.ofReal (max (linearMaxResidual aStar b x) 0)) ↔ ENNReal.ofReal σ ≤ M := by
    rw [hM_eq, le_globalErrorModulus_iff hσ, linearSolSet_eq_sublevelZero ha hb]
  refine le_antisymm ?_ ?_
  · rw [hoffmanConstant_def]
    refine sSup_le ?_
    rintro c ⟨σ, hσ, rfl, hbound⟩
    exact (hmem σ hσ).1 hbound
  · by_contra hlt; push Not at hlt
    have hsup_ne_top : hoffmanConstant aStar b ≠ ⊤ := (hlt.trans_le le_top).ne
    rcases eq_or_ne M ⊤ with hM_top | hM_ne_top
    · set σ : ℝ := (hoffmanConstant aStar b).toReal + 1
      have hσ_pos : 0 < σ := by positivity
      have hle_sup : ENNReal.ofReal σ ≤ hoffmanConstant aStar b := by
        rw [hoffmanConstant_def]
        exact le_sSup ⟨σ, hσ_pos, rfl, (hmem σ hσ_pos).2 (hM_top ▸ le_top)⟩
      rw [← ENNReal.ofReal_toReal hsup_ne_top] at hle_sup
      linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hle_sup]
    · have hσ_pos : 0 < M.toReal := ENNReal.toReal_pos (pos_of_gt hlt).ne' hM_ne_top
      have hofReal : ENNReal.ofReal M.toReal = M := ENNReal.ofReal_toReal hM_ne_top
      have hle_sup : M ≤ hoffmanConstant aStar b := by
        rw [← hofReal, hoffmanConstant_def]
        exact le_sSup ⟨M.toReal, hσ_pos, rfl, (hmem M.toReal hσ_pos).2 hofReal.le⟩
      exact hlt.not_ge hle_sup

/-- Infimum representation of `hoffmanConstant aStar b` over `x ∉ linearSolSet aStar b` when `T` is
nonempty and compact and `aStar`, `b` are continuous. -/
theorem hoffmanConstant_eq_iInf {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    hoffmanConstant aStar b =
      ⨅ (x : X) (_ : x ∉ linearSolSet aStar b),
        ENNReal.ofReal (linearMaxResidual aStar b x) /
          Metric.infEDist x (linearSolSet aStar b) := by
  rw [hoffmanConstant_eq_systemGlobalErrorModulus ha hb, systemGlobalErrorModulus_def,
    systemSolSet_linearConstraintMap, maxConstraintFun_linearConstraintMap]

/-- For `0 < σ`, `ENNReal.ofReal σ ≤ hoffmanConstant aStar b` holds if and only if `σ` is a global
error-bound constant for `(aStar, b)` over a nonempty compact index space `T`. -/
theorem le_hoffmanConstant_iff {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal σ ≤ hoffmanConstant aStar b ↔
      ∀ x : X, ENNReal.ofReal σ * Metric.infEDist x (linearSolSet aStar b) ≤
        ENNReal.ofReal (max (linearMaxResidual aStar b x) 0) := by
  rw [hoffmanConstant_eq_systemGlobalErrorModulus ha hb,
    systemGlobalErrorModulus_eq_globalErrorModulus, maxConstraintFun_linearConstraintMap,
    le_globalErrorModulus_iff hσ, linearSolSet_eq_sublevelZero ha hb]

/-- Over a nonempty compact index space `T` with continuous `aStar` and `b`,
`HasLinearGlobalErrorBound aStar b` holds if and only if `0 < hoffmanConstant aStar b`. -/
theorem hasLinearGlobalErrorBound_iff_pos_hoffmanConstant {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    HasLinearGlobalErrorBound aStar b ↔ 0 < hoffmanConstant aStar b := by
  rw [← systemHasGlobalErrorBound_linearConstraintMap ha hb, systemHasGlobalErrorBound_iff,
    hasGlobalErrorBound_iff_pos_globalErrorModulus,
    hoffmanConstant_eq_systemGlobalErrorModulus ha hb,
    systemGlobalErrorModulus_eq_globalErrorModulus]

/-- Upper bound on `hoffmanConstant aStar b` at any infeasible point `x ∉ linearSolSet aStar b`. -/
theorem hoffmanConstant_le_of_notMem {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) {x : X} (hx : x ∉ linearSolSet aStar b) :
    hoffmanConstant aStar b ≤
      ENNReal.ofReal (linearMaxResidual aStar b x) / Metric.infEDist x (linearSolSet aStar b) := by
  rw [hoffmanConstant_eq_iInf ha hb]; exact iInf₂_le x hx

/-- Danskin / Ioffe–Tikhomirov formula for `TauCeti.rightDirDeriv (linearMaxResidual aStar b) x v`
over `linearActiveSet aStar b x`. -/
theorem rightDirDeriv_linearMaxResidual {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x v : X) :
    TauCeti.rightDirDeriv (linearMaxResidual aStar b) x v =
      sSup ((fun t : T ↦ aStar t v) '' linearActiveSet aStar b x) := by
  have heq := Optimization.rightDirDeriv_supEnvelope_univ_eq_sSup
    (Φ := fun t y ↦ aStar t y - b t)
    (convexOn_constraintSlice_linearConstraintMap ha hb) (linearConstraintMap ha hb).continuous x v
  have hfun : linearMaxResidual aStar b =
      Optimization.supEnvelope Set.univ (fun t y ↦ aStar t y - b t) :=
    funext fun y ↦ linearMaxResidual_def aStar b y
  rw [hfun, heq, ← linearActiveSet_def]
  congr 1
  exact image_congr fun t _ ↦ rightDirDeriv_constraintSlice_linearConstraintMap ha hb t x v

/-- Steepest unit-sphere directional derivative of `linearMaxResidual aStar b` at `x : X` equals
`linearMinimaxVal aStar (linearActiveSet aStar b x)`. -/
theorem minUnitDirDeriv_linearMaxResidual {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) :
    minUnitDirDeriv (linearMaxResidual aStar b) x =
      linearMinimaxVal aStar (linearActiveSet aStar b x) := by
  rw [minUnitDirDeriv_def, linearMinimaxVal_def]
  congr 1; ext r; simp [rightDirDeriv_linearMaxResidual ha hb]

/-- Pointwise shift formula for `linearMaxResidual` under uniform linear data perturbation. -/
theorem linearMaxResidual_perturbed {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) (x : X) :
    linearMaxResidual (perturbedLinearAStar aStar uStar ε) (perturbedLinearB b uStar x₀ ε) x =
      linearMaxResidual aStar b x + ε * uStar (x - x₀) := by
  have h1 := maxConstraintFun_linearConstraintMap (continuous_perturbedLinearAStar ha uStar ε)
    (continuous_perturbedLinearB hb uStar x₀ ε)
  rw [← h1, linearConstraintMap_perturbed ha hb, maxConstraintFun_systemLinearTilt,
    maxConstraintFun_linearConstraintMap]

@[simp, grind =]
theorem linearActiveSet_perturbed {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) (x : X) :
    linearActiveSet (perturbedLinearAStar aStar uStar ε) (perturbedLinearB b uStar x₀ ε) x =
      linearActiveSet aStar b x := by
  rw [← systemActiveSet_linearConstraintMap (continuous_perturbedLinearAStar ha uStar ε)
    (continuous_perturbedLinearB hb uStar x₀ ε), linearConstraintMap_perturbed ha hb,
    systemActiveSet_systemLinearTilt, systemActiveSet_linearConstraintMap]

end LinearCompactBridges

/-! ### Interior and boundary characterizations and zero-constraint counterexamples -/

section InteriorAndFrontier

variable {T X : Type*} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Unconditional inclusion `{x ∈ linearSolSet aStar b | ∀ t, aStar t x < b t} ⊆
interior (linearSolSet aStar b)` over compact `T` when `aStar` and `b` are continuous. -/
theorem strictLinearSolSet_subset_interior {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    {x ∈ linearSolSet aStar b | ∀ t : T, aStar t x < b t} ⊆
      interior (linearSolSet aStar b) := by
  rcases isEmpty_or_nonempty T with hE | hNE
  · intro x _
    have huniv : linearSolSet aStar b = Set.univ := by ext y; simp [IsEmpty.forall_iff]
    simp [huniv]
  · set F := linearConstraintMap ha hb
    have hopen : IsOpen {x : X | maxConstraintFun F x < 0} :=
      isOpen_lt (continuous_maxConstraintFun F) continuous_const
    have hsub : {x : X | maxConstraintFun F x < 0} ⊆ linearSolSet aStar b := fun x hx t ↦ by
      have hle := le_maxConstraintFun F t x
      simp only [F, linearConstraintMap_apply] at hle
      linarith [show maxConstraintFun F x < 0 from hx]
    intro x ⟨_, hstrict⟩
    refine interior_maximal hsub hopen ?_
    obtain ⟨t₀, ht₀⟩ := exists_apply_eq_maxConstraintFun F x
    change maxConstraintFun F x < 0
    rw [← ht₀]; simpa [F] using hstrict t₀

/-- Exact interior characterization for a semi-infinite linear system over compact `T` when `aStar`
and `b` are continuous and `∀ t, aStar t = 0 → b t ≠ 0`. -/
theorem interior_linearSolSet_eq {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (hnondeg : ∀ t : T, aStar t = 0 → b t ≠ 0) :
    interior (linearSolSet aStar b) =
      {x ∈ linearSolSet aStar b | ∀ t : T, aStar t x < b t} := by
  refine Subset.antisymm ?_ (strictLinearSolSet_subset_interior ha hb)
  intro x hx
  have hx_mem : x ∈ linearSolSet aStar b := interior_subset hx
  refine ⟨hx_mem, fun t ↦ lt_of_le_of_ne (hx_mem t) fun heq ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  rcases eq_or_ne (aStar t) 0 with ht0 | ht_ne
  · exact hnondeg t ht0 (by rw [← heq, ht0, zero_apply])
  · obtain ⟨v, hv⟩ : ∃ v : X, aStar t v ≠ 0 := by
      by_contra hall; push Not at hall
      exact ht_ne (ContinuousLinearMap.ext fun y ↦ by simpa using hall y)
    have hv_ne : v ≠ 0 := fun hv0 ↦ hv (by simp [hv0])
    set w : X := if 0 < aStar t v then v else -v
    have hw_pos : 0 < aStar t w := by
      dsimp only [w]; split_ifs with hpos
      · exact hpos
      · rw [map_neg]; linarith [lt_of_le_of_ne (not_lt.1 hpos) hv]
    have hw_norm : 0 < ‖w‖ := by dsimp only [w]; split_ifs <;> simp [norm_pos_iff, hv_ne]
    set u : X := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hw_norm.ne']
    have hu_pos : 0 < aStar t u := by
      simp only [u, map_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 hw_norm) hw_pos
    set r : ℝ := δ / 2
    have hr_pos : 0 < r := half_pos hδ_pos
    have hmem_ball : x + r • u ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one]
      exact half_lt_self hδ_pos
    have hfeas : aStar t (x + r • u) ≤ b t := hball hmem_ball t
    rw [map_add, map_smul, smul_eq_mul, heq] at hfeas
    linarith [mul_pos hr_pos hu_pos]

/-- Specialization of `interior_linearSolSet_eq` when `∀ t, aStar t ≠ 0`. -/
theorem interior_linearSolSet_eq_of_ne_zero {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (hne : ∀ t : T, aStar t ≠ 0) :
    interior (linearSolSet aStar b) =
      {x ∈ linearSolSet aStar b | ∀ t : T, aStar t x < b t} :=
  interior_linearSolSet_eq ha hb fun t ht ↦ absurd ht (hne t)

/-- Exact boundary characterization for a semi-infinite linear system over compact `T` when `aStar`
and `b` are continuous and `∀ t, aStar t = 0 → b t ≠ 0`: `x ∈ frontier (linearSolSet aStar b)` if
and only if `x ∈ linearSolSet aStar b` and there exists a nonempty compact `J ⊆ T` on which
`aStar t x = b t` and off which `aStar t x < b t`. -/
theorem mem_frontier_linearSolSet_iff {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (hnondeg : ∀ t : T, aStar t = 0 → b t ≠ 0)
    {x : X} :
    x ∈ frontier (linearSolSet aStar b) ↔
      x ∈ linearSolSet aStar b ∧
        ∃ J : Set T, J.Nonempty ∧ IsCompact J ∧
          (∀ t ∈ J, aStar t x = b t) ∧ (∀ t ∈ Set.univ \ J, aStar t x < b t) := by
  have hfr : x ∈ frontier (linearSolSet aStar b) ↔
      x ∈ linearSolSet aStar b ∧ x ∉ interior (linearSolSet aStar b) := by
    rw [frontier, (isClosed_linearSolSet aStar b).closure_eq, Set.mem_sdiff]
  rw [hfr, interior_linearSolSet_eq ha hb hnondeg]
  constructor
  · rintro ⟨hx, hnot_int⟩
    have hnot_all : ¬ ∀ t : T, aStar t x < b t := fun hall ↦ hnot_int ⟨hx, hall⟩
    push Not at hnot_all; obtain ⟨t₀, ht₀⟩ := hnot_all
    set J : Set T := {t : T | aStar t x = b t}
    have hJ_closed : IsClosed J := isClosed_eq (ha.clm_apply continuous_const) hb
    refine ⟨hx, J, ⟨t₀, le_antisymm (hx t₀) ht₀⟩, hJ_closed.isCompact,
      fun _ ht ↦ ht, fun t ht ↦ lt_of_le_of_ne (hx t) ht.2⟩
  · rintro ⟨hx, J, ⟨t₀, ht₀⟩, _, hJ_eq, _⟩
    exact ⟨hx, fun ⟨_, hall⟩ ↦ (hall t₀).ne (hJ_eq t₀ ht₀)⟩

/-- Specialization of `mem_frontier_linearSolSet_iff` when `∀ t, aStar t ≠ 0`. -/
theorem mem_frontier_linearSolSet_iff_of_ne_zero {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (hne : ∀ t : T, aStar t ≠ 0) {x : X} :
    x ∈ frontier (linearSolSet aStar b) ↔
      x ∈ linearSolSet aStar b ∧
        ∃ J : Set T, J.Nonempty ∧ IsCompact J ∧
          (∀ t ∈ J, aStar t x = b t) ∧ (∀ t ∈ Set.univ \ J, aStar t x < b t) :=
  mem_frontier_linearSolSet_iff ha hb fun t ht ↦ absurd ht (hne t)

end InteriorAndFrontier

section ZeroConstraintCounterexamples

/-- Finite-index counterexample on `X = ℝ` and `T = Fin 2` with `aStar = ![id, 0]` and
`b = ![1, 0]`: both `aStar` and `b` are continuous, `0 ∈ interior (linearSolSet aStar b)`, yet
`0 ∉ {x ∈ linearSolSet aStar b | ∀ t, aStar t x < b t}` and `0 ∉ frontier (linearSolSet aStar b)`
despite `J = {1}` being nonempty and compact with `aStar t 0 = b t` on `J` and `aStar t 0 < b t` on
`Set.univ \ J`. -/
theorem not_interior_linearSolSet_eq_of_zero_constraint :
    let aStar : Fin 2 → StrongDual ℝ ℝ := ![ContinuousLinearMap.id ℝ ℝ, 0]
    let b : Fin 2 → ℝ := ![1, 0]
    Continuous aStar ∧ Continuous b ∧
      (0 : ℝ) ∈ interior (linearSolSet aStar b) ∧
      (0 : ℝ) ∉ {x ∈ linearSolSet aStar b | ∀ t : Fin 2, aStar t x < b t} ∧
      interior (linearSolSet aStar b) ≠
        {x ∈ linearSolSet aStar b | ∀ t : Fin 2, aStar t x < b t} ∧
      (0 : ℝ) ∉ frontier (linearSolSet aStar b) ∧
      ((0 : ℝ) ∈ linearSolSet aStar b ∧
        ({(1 : Fin 2)} : Set (Fin 2)).Nonempty ∧ IsCompact ({(1 : Fin 2)} : Set (Fin 2)) ∧
        (∀ t ∈ ({(1 : Fin 2)} : Set (Fin 2)), aStar t 0 = b t) ∧
        (∀ t ∈ Set.univ \ ({(1 : Fin 2)} : Set (Fin 2)), aStar t 0 < b t)) := by
  intro aStar b
  have hsol : linearSolSet aStar b = Set.Iic (1 : ℝ) := by
    ext x; simp [Fin.forall_fin_two, aStar, b]
  have hint : (0 : ℝ) ∈ interior (linearSolSet aStar b) := by rw [hsol, interior_Iic]; norm_num
  have hnot_strict : (0 : ℝ) ∉ {x ∈ linearSolSet aStar b | ∀ t : Fin 2, aStar t x < b t} :=
    fun h ↦ by have h1 := h.2 1; norm_num [aStar, b] at h1
  refine ⟨continuous_of_discreteTopology, continuous_of_discreteTopology, hint, hnot_strict,
    fun heq ↦ hnot_strict (heq ▸ hint), fun hfr ↦ hfr.2 hint, by rw [hsol]; norm_num,
    singleton_nonempty _, isCompact_singleton, ?_, ?_⟩
  · intro t ht; rw [mem_singleton_iff.1 ht]; norm_num [aStar, b]
  · intro t ht; fin_cases t
    · norm_num [aStar, b]
    · exact absurd (mem_singleton _) ht.2

/-- Infinite compact metric-space counterexample on `X = ℝ` and `T = Set.Icc (0 : ℝ) 1` with
`aStar t = (1 - t) • id` and `b t = 1 - t`: `0 ∈ interior (linearSolSet aStar b)` while
`aStar ⟨1, _⟩ 0 = b ⟨1, _⟩ = 0`. -/
theorem not_interior_linearSolSet_eq_Icc :
    let aStar : Set.Icc (0 : ℝ) 1 → StrongDual ℝ ℝ :=
      fun t ↦ (1 - (t : ℝ)) • ContinuousLinearMap.id ℝ ℝ
    let b : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ 1 - (t : ℝ)
    Continuous aStar ∧ Continuous b ∧
      (0 : ℝ) ∈ interior (linearSolSet aStar b) ∧
      (0 : ℝ) ∉ {x ∈ linearSolSet aStar b | ∀ t : Set.Icc (0 : ℝ) 1, aStar t x < b t} := by
  intro aStar b
  have hsol : linearSolSet aStar b = Set.Iic (1 : ℝ) := by
    ext x; rw [mem_linearSolSet_iff, mem_Iic]
    refine ⟨fun hx ↦ by simpa [aStar, b] using hx ⟨0, by norm_num⟩, fun hx ⟨t, _, ht1⟩ ↦ ?_⟩
    simp only [aStar, b, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; nlinarith
  have hint : (0 : ℝ) ∈ interior (linearSolSet aStar b) := by rw [hsol, interior_Iic]; norm_num
  refine ⟨(continuous_const.sub continuous_subtype_val).smul continuous_const,
    continuous_const.sub continuous_subtype_val, hint, fun h ↦ ?_⟩
  have h1 := h.2 ⟨1, by norm_num⟩; simp [aStar, b] at h1

end ZeroConstraintCounterexamples

/-! ### Private Euclidean plane helpers -/

section PlaneHelpers

private lemma toLp_fin2_zero (a c : ℝ) :
    (WithLp.toLp 2 ![a, c] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl

private lemma toLp_fin2_one (a c : ℝ) :
    (WithLp.toLp 2 ![a, c] : EuclideanSpace ℝ (Fin 2)) 1 = c := rfl

private lemma eq_of_sq_eq_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt; push Not at hlt; nlinarith

private lemma lt_of_sq_lt_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hge; push Not at hge; nlinarith [sq_nonneg a]

private lemma mem_sphere_fin2_iff (h : EuclideanSpace ℝ (Fin 2)) :
    h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ h 0 ^ 2 + h 1 ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq, Real.sqrt_one]⟩
  rw [← Real.sq_sqrt (by positivity : 0 ≤ h 0 ^ 2 + h 1 ^ 2), heq, one_pow]

private lemma dist_sq_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (by positivity)

private lemma innerSL_toLp_fin2_apply (a c : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    innerSL ℝ (WithLp.toLp 2 ![a, c]) h = a * h 0 + c * h 1 := by
  rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma linearMinimaxVal_singleton_innerSL (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0)
    {T : Type*} (f : T → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (t : T)
    (ht : f t = innerSL ℝ v) : linearMinimaxVal f {t} = -‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set h₀ : EuclideanSpace ℝ (Fin 2) := -(‖v‖⁻¹ • v)
  have hh₀ : h₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [h₀, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hleast : IsLeast ((fun h : EuclideanSpace ℝ (Fin 2) ↦
      sSup ((fun s : T ↦ f s h) '' ({t} : Set T))) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (-‖v‖) := by
    refine ⟨⟨h₀, hh₀, ?_⟩, ?_⟩
    · simp only [image_singleton, csSup_singleton, ht, h₀, map_neg, map_smul, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, smul_eq_mul]
      field_simp [hv_pos.ne']
    · rintro _ ⟨h, hh, rfl⟩
      have hh_norm : ‖h‖ = 1 := by simpa using hh
      simp only [image_singleton, csSup_singleton, ht, innerSL_apply_apply]
      have hcs : ⟪-v, h⟫ ≤ ‖-v‖ * ‖h‖ := real_inner_le_norm (-v) h
      rw [inner_neg_left, norm_neg, hh_norm, mul_one] at hcs; linarith
  rw [linearMinimaxVal_def]; exact hleast.csInf_eq

private lemma sSup_pair_eq_max {α : Type*} (g : α → ℝ) (a b : α) :
    sSup (g '' ({a, b} : Set α)) = max (g a) (g b) := by rw [image_pair, csSup_pair]

private lemma sSup_univ_fin2_eq_max (g : Fin 2 → ℝ) :
    sSup (g '' (Set.univ : Set (Fin 2))) = max (g 0) (g 1) := by
  have huniv : (Set.univ : Set (Fin 2)) = {0, 1} := by ext i; fin_cases i <;> simp
  rw [huniv, sSup_pair_eq_max]

private lemma sSup_univ_fin3_eq_max (g : Fin 3 → ℝ) :
    sSup (g '' (Set.univ : Set (Fin 3))) = max (g 0) (max (g 1) (g 2)) := by
  have huniv : (Set.univ : Set (Fin 3)) = insert 0 {1, 2} := by ext i; fin_cases i <;> simp
  rw [huniv, image_insert_eq, csSup_insert ((Set.finite_singleton _ |>.insert _).image g).bddAbove
    ((insert_nonempty _ _).image g), sSup_pair_eq_max]

end PlaneHelpers

/-! ### Three-constraint planar minimax system (`T = Fin 3`, `EuclideanSpace ℝ (Fin 2)`) -/

section Example41

/-- Three-element family of planar continuous linear functionals `![(1, 1), (-2, 1), (1, -2)]` on
`EuclideanSpace ℝ (Fin 2)` represented via `innerSL ℝ`. -/
def example41AStar : Fin 3 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ![innerSL ℝ (WithLp.toLp 2 ![1, 1]),
    innerSL ℝ (WithLp.toLp 2 ![-2, 1]),
    innerSL ℝ (WithLp.toLp 2 ![1, -2])]

theorem example41AStar_def :
    example41AStar =
      ![innerSL ℝ (WithLp.toLp 2 ![1, 1]),
        innerSL ℝ (WithLp.toLp 2 ![-2, 1]),
        innerSL ℝ (WithLp.toLp 2 ![1, -2])] := rfl

/-- Right-hand side vector `![1, 2, 2]` on `Fin 3` paired with `example41AStar`. -/
def example41B : Fin 3 → ℝ := ![1, 2, 2]

theorem example41B_def : example41B = ![1, 2, 2] := rfl

private lemma example41AStar_zero (h : EuclideanSpace ℝ (Fin 2)) :
    example41AStar 0 h = h 0 + h 1 := by
  simpa [example41AStar] using innerSL_toLp_fin2_apply 1 1 h

private lemma example41AStar_one (h : EuclideanSpace ℝ (Fin 2)) :
    example41AStar 1 h = -2 * h 0 + h 1 := by
  simpa [example41AStar] using innerSL_toLp_fin2_apply (-2) 1 h

private lemma example41AStar_two (h : EuclideanSpace ℝ (Fin 2)) :
    example41AStar 2 h = h 0 - 2 * h 1 := by
  simpa [example41AStar, sub_eq_add_neg] using innerSL_toLp_fin2_apply 1 (-2) h

/-- Feasibility of the origin `(0 : EuclideanSpace ℝ (Fin 2))` for
`linearSolSet example41AStar example41B`. -/
theorem zero_mem_linearSolSet_example41 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ linearSolSet example41AStar example41B := by
  rw [mem_linearSolSet_iff]; intro t; fin_cases t <;> norm_num [example41AStar, example41B]

/-- Exact unit-sphere minimax attainment on `J₁ = {0, 1}`: minimum `-1` at `(0, -1)`. -/
theorem example41_isLeast_J1 :
    let h₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    h₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      sSup ((fun t : Fin 3 ↦ example41AStar t h₁) '' ({0, 1} : Set (Fin 3))) = -1 ∧
      IsLeast ((fun h : EuclideanSpace ℝ (Fin 2) ↦
        sSup ((fun t : Fin 3 ↦ example41AStar t h) '' ({0, 1} : Set (Fin 3)))) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (-1) := by
  intro h₁
  have hh₁ : h₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_fin2_iff, toLp_fin2_zero, toLp_fin2_one]; norm_num
  have hval : sSup ((fun t : Fin 3 ↦ example41AStar t h₁) '' ({0, 1} : Set (Fin 3))) = -1 := by
    rw [sSup_pair_eq_max, example41AStar_zero, example41AStar_one, toLp_fin2_zero, toLp_fin2_one]
    norm_num
  refine ⟨hh₁, hval, ⟨h₁, hh₁, hval⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩; dsimp only
  have hsq := (mem_sphere_fin2_iff h).1 hh
  rw [sSup_pair_eq_max, example41AStar_zero, example41AStar_one]
  have hh1 : -1 ≤ h 1 := by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1 + 1)]
  linarith [le_max_left (h 0 + h 1) (-2 * h 0 + h 1), le_max_right (h 0 + h 1) (-2 * h 0 + h 1)]

/-- Minimax value `linearMinimaxVal example41AStar {0, 1} = -1`. -/
theorem example41_linearMinimaxVal_J1 :
    linearMinimaxVal example41AStar ({0, 1} : Set (Fin 3)) = -1 := by
  rw [linearMinimaxVal_def]; exact example41_isLeast_J1.2.2.csInf_eq

/-- Exact unit-sphere minimax attainment on `J₂ = {1, 2}`: minimum `-Real.sqrt 2 / 2` at
`(Real.sqrt 2 / 2, Real.sqrt 2 / 2)`. -/
theorem example41_isLeast_J2 :
    let h₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2 / 2, Real.sqrt 2 / 2]
    h₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      sSup ((fun t : Fin 3 ↦ example41AStar t h₂) '' ({1, 2} : Set (Fin 3))) =
        -Real.sqrt 2 / 2 ∧
      IsLeast ((fun h : EuclideanSpace ℝ (Fin 2) ↦
        sSup ((fun t : Fin 3 ↦ example41AStar t h) '' ({1, 2} : Set (Fin 3)))) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (-Real.sqrt 2 / 2) := by
  intro h₂
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hh₂ : h₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_fin2_iff, toLp_fin2_zero, toLp_fin2_one]; nlinarith
  have hval : sSup ((fun t : Fin 3 ↦ example41AStar t h₂) '' ({1, 2} : Set (Fin 3))) =
      -Real.sqrt 2 / 2 := by
    rw [sSup_pair_eq_max, example41AStar_one, example41AStar_two, toLp_fin2_zero, toLp_fin2_one]
    have hl : -2 * (Real.sqrt 2 / 2) + Real.sqrt 2 / 2 = -Real.sqrt 2 / 2 := by ring
    have hr : Real.sqrt 2 / 2 - 2 * (Real.sqrt 2 / 2) = -Real.sqrt 2 / 2 := by ring
    rw [hl, hr, max_self]
  refine ⟨hh₂, hval, ⟨h₂, hh₂, hval⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩; dsimp only
  have hsq := (mem_sphere_fin2_iff h).1 hh
  rw [sSup_pair_eq_max, example41AStar_one, example41AStar_two]
  have hsum_le : h 0 + h 1 ≤ Real.sqrt 2 :=
    le_of_sq_le_sq_of_nonneg (Real.sqrt_nonneg 2) (by nlinarith [sq_nonneg (h 0 - h 1)])
  linarith [le_max_left (-2 * h 0 + h 1) (h 0 - 2 * h 1),
    le_max_right (-2 * h 0 + h 1) (h 0 - 2 * h 1)]

/-- Minimax value `linearMinimaxVal example41AStar {1, 2} = -Real.sqrt 2 / 2`. -/
theorem example41_linearMinimaxVal_J2 :
    linearMinimaxVal example41AStar ({1, 2} : Set (Fin 3)) = -Real.sqrt 2 / 2 := by
  rw [linearMinimaxVal_def]; exact example41_isLeast_J2.2.2.csInf_eq

/-- Evaluation on `J₂ = {1, 2}` at `(-Real.sqrt 2 / 2, -Real.sqrt 2 / 2)` yields
`Real.sqrt 2 / 2 ≠ -Real.sqrt 2 / 2`. -/
theorem example41_J2_paper_vector_disproof :
    let h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sqrt 2 / 2, -Real.sqrt 2 / 2]
    sSup ((fun t : Fin 3 ↦ example41AStar t h) '' ({1, 2} : Set (Fin 3))) = Real.sqrt 2 / 2 ∧
      sSup ((fun t : Fin 3 ↦ example41AStar t h) '' ({1, 2} : Set (Fin 3))) ≠
        -Real.sqrt 2 / 2 := by
  intro h
  have hval : sSup ((fun t : Fin 3 ↦ example41AStar t h) '' ({1, 2} : Set (Fin 3))) =
      Real.sqrt 2 / 2 := by
    rw [sSup_pair_eq_max, example41AStar_one, example41AStar_two, toLp_fin2_zero, toLp_fin2_one]
    have hl : -2 * (-Real.sqrt 2 / 2) + -Real.sqrt 2 / 2 = Real.sqrt 2 / 2 := by ring
    have hr : -Real.sqrt 2 / 2 - 2 * (-Real.sqrt 2 / 2) = Real.sqrt 2 / 2 := by ring
    rw [hl, hr, max_self]
  exact ⟨hval, by rw [hval]; linarith [Real.sqrt_pos.2 zero_lt_two]⟩

/-- Exact unit-sphere minimax attainment on `J₃ = {0, 2}`: minimum `-1` at `(-1, 0)`. -/
theorem example41_isLeast_J3 :
    let h₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    h₃ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      sSup ((fun t : Fin 3 ↦ example41AStar t h₃) '' ({0, 2} : Set (Fin 3))) = -1 ∧
      IsLeast ((fun h : EuclideanSpace ℝ (Fin 2) ↦
        sSup ((fun t : Fin 3 ↦ example41AStar t h) '' ({0, 2} : Set (Fin 3)))) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (-1) := by
  intro h₃
  have hh₃ : h₃ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_fin2_iff, toLp_fin2_zero, toLp_fin2_one]; norm_num
  have hval : sSup ((fun t : Fin 3 ↦ example41AStar t h₃) '' ({0, 2} : Set (Fin 3))) = -1 := by
    rw [sSup_pair_eq_max, example41AStar_zero, example41AStar_two, toLp_fin2_zero, toLp_fin2_one]
    norm_num
  refine ⟨hh₃, hval, ⟨h₃, hh₃, hval⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩; dsimp only
  have hsq := (mem_sphere_fin2_iff h).1 hh
  rw [sSup_pair_eq_max, example41AStar_zero, example41AStar_two]
  have hh0 : -1 ≤ h 0 := by nlinarith [sq_nonneg (h 1), sq_nonneg (h 0 + 1)]
  linarith [le_max_left (h 0 + h 1) (h 0 - 2 * h 1), le_max_right (h 0 + h 1) (h 0 - 2 * h 1)]

/-- Minimax value `linearMinimaxVal example41AStar {0, 2} = -1`. -/
theorem example41_linearMinimaxVal_J3 :
    linearMinimaxVal example41AStar ({0, 2} : Set (Fin 3)) = -1 := by
  rw [linearMinimaxVal_def]; exact example41_isLeast_J3.2.2.csInf_eq

/-- Exact unit-sphere minimax attainment on `J₄ = Set.univ`: minimum `Real.sqrt 2 / 2` at
`(-Real.sqrt 2 / 2, -Real.sqrt 2 / 2)`. -/
theorem example41_isLeast_J4 :
    let h₄ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sqrt 2 / 2, -Real.sqrt 2 / 2]
    h₄ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      sSup ((fun t : Fin 3 ↦ example41AStar t h₄) '' (Set.univ : Set (Fin 3))) =
        Real.sqrt 2 / 2 ∧
      IsLeast ((fun h : EuclideanSpace ℝ (Fin 2) ↦
        sSup ((fun t : Fin 3 ↦ example41AStar t h) '' (Set.univ : Set (Fin 3)))) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (Real.sqrt 2 / 2) := by
  intro h₄
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hh₄ : h₄ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_fin2_iff, toLp_fin2_zero, toLp_fin2_one]; nlinarith
  have hval : sSup ((fun t : Fin 3 ↦ example41AStar t h₄) '' (Set.univ : Set (Fin 3))) =
      Real.sqrt 2 / 2 := by
    rw [sSup_univ_fin3_eq_max, example41AStar_zero, example41AStar_one, example41AStar_two,
      toLp_fin2_zero, toLp_fin2_one]
    have h0 : -Real.sqrt 2 / 2 + -Real.sqrt 2 / 2 = -Real.sqrt 2 := by ring
    have h1 : -2 * (-Real.sqrt 2 / 2) + -Real.sqrt 2 / 2 = Real.sqrt 2 / 2 := by ring
    have h2 : -Real.sqrt 2 / 2 - 2 * (-Real.sqrt 2 / 2) = Real.sqrt 2 / 2 := by ring
    rw [h0, h1, h2, max_self, max_eq_right (by linarith)]
  refine ⟨hh₄, hval, ⟨h₄, hh₄, hval⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩; dsimp only
  have hsq := (mem_sphere_fin2_iff h).1 hh
  rw [sSup_univ_fin3_eq_max, example41AStar_zero, example41AStar_one, example41AStar_two]
  set s : ℝ := h 0 + h 1
  set d : ℝ := h 0 - h 1
  have hsd : s ^ 2 + d ^ 2 = 2 := by dsimp only [s, d]; nlinarith
  by_cases hs_hi : Real.sqrt 2 / 2 ≤ s
  · exact hs_hi.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    by_cases hs_lo : s ≤ -Real.sqrt 2
    · linarith [le_max_left (-2 * h 0 + h 1) (h 0 - 2 * h 1),
        le_max_right (-2 * h 0 + h 1) (h 0 - 2 * h 1)]
    · have hsr_nn : 0 ≤ s + Real.sqrt 2 := by linarith
      have hd_sq : (s + Real.sqrt 2) ^ 2 ≤ (3 * d) ^ 2 := by
        have hid : (3 * d) ^ 2 - (s + Real.sqrt 2) ^ 2 =
            -2 * (s + Real.sqrt 2) * (5 * s - 4 * Real.sqrt 2) := by
          linear_combination 9 * hsd - 9 * hsq2
        have h5s : 5 * s - 4 * Real.sqrt 2 ≤ 0 := by linarith
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hsr_nn h5s]
      by_cases hd : 0 ≤ d
      · have h3d : s + Real.sqrt 2 ≤ 3 * d := le_of_sq_le_sq_of_nonneg (by positivity) hd_sq
        exact (show Real.sqrt 2 / 2 ≤ h 0 - 2 * h 1 by dsimp only [s, d] at h3d; linarith).trans
          (le_max_right _ _)
      · have h3d : s + Real.sqrt 2 ≤ -3 * d :=
          le_of_sq_le_sq_of_nonneg (by linarith) (by simpa using hd_sq)
        exact (show Real.sqrt 2 / 2 ≤ -2 * h 0 + h 1 by dsimp only [s, d] at h3d; linarith).trans
          (le_max_left _ _)

/-- Minimax value `linearMinimaxVal example41AStar Set.univ = Real.sqrt 2 / 2`. -/
theorem example41_linearMinimaxVal_J4 :
    linearMinimaxVal example41AStar (Set.univ : Set (Fin 3)) = Real.sqrt 2 / 2 := by
  rw [linearMinimaxVal_def]; exact example41_isLeast_J4.2.2.csInf_eq

/-- Disproof of the value `Real.sqrt 2` for `linearMinimaxVal example41AStar Set.univ`. -/
theorem example41_J4_paper_value_disproof :
    linearMinimaxVal example41AStar (Set.univ : Set (Fin 3)) ≠ Real.sqrt 2 := by
  rw [example41_linearMinimaxVal_J4]; linarith [Real.sqrt_pos.2 zero_lt_two]

/-- Singleton minimax value `linearMinimaxVal example41AStar {0} = -Real.sqrt 2`. -/
theorem example41_linearMinimaxVal_singleton_zero :
    linearMinimaxVal example41AStar ({0} : Set (Fin 3)) = -Real.sqrt 2 := by
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hnorm : ‖v‖ = Real.sqrt 2 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [v]
  have hv : v ≠ 0 := fun h0 ↦ (Real.sqrt_pos.2 zero_lt_two).ne (by simpa [h0] using hnorm.symm)
  rw [linearMinimaxVal_singleton_innerSL v hv example41AStar 0 rfl, hnorm]

/-- Singleton minimax value `linearMinimaxVal example41AStar {1} = -Real.sqrt 5`. -/
theorem example41_linearMinimaxVal_singleton_one :
    linearMinimaxVal example41AStar ({1} : Set (Fin 3)) = -Real.sqrt 5 := by
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 1]
  have hnorm : ‖v‖ = Real.sqrt 5 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [v]
  have hv : v ≠ 0 := fun h0 ↦
    (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne (by simpa [h0] using hnorm.symm)
  rw [linearMinimaxVal_singleton_innerSL v hv example41AStar 1 rfl, hnorm]

/-- Singleton minimax value `linearMinimaxVal example41AStar {2} = -Real.sqrt 5`. -/
theorem example41_linearMinimaxVal_singleton_two :
    linearMinimaxVal example41AStar ({2} : Set (Fin 3)) = -Real.sqrt 5 := by
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
  have hnorm : ‖v‖ = Real.sqrt 5 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [v]
  have hv : v ≠ 0 := fun h0 ↦
    (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne (by simpa [h0] using hnorm.symm)
  rw [linearMinimaxVal_singleton_innerSL v hv example41AStar 2 rfl, hnorm]

/-- Every singleton subset `{t}` (`t : Fin 3`) has
`|linearMinimaxVal example41AStar {t}| ∈ {Real.sqrt 2, Real.sqrt 5}`. -/
theorem example41_abs_linearMinimaxVal_singleton_mem (t : Fin 3) :
    |linearMinimaxVal example41AStar ({t} : Set (Fin 3))| ∈
      ({Real.sqrt 2, Real.sqrt 5} : Set ℝ) := by
  rcases t with ⟨_ | _ | _ | n, hn⟩
  · change |linearMinimaxVal example41AStar {0}| ∈ _
    rw [example41_linearMinimaxVal_singleton_zero, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact Or.inl rfl
  · change |linearMinimaxVal example41AStar {1}| ∈ _
    rw [example41_linearMinimaxVal_singleton_one, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 5)]
    exact Or.inr rfl
  · change |linearMinimaxVal example41AStar {2}| ∈ _
    rw [example41_linearMinimaxVal_singleton_two, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 5)]
    exact Or.inr rfl
  · omega

/-- Uniform lower bound `Real.sqrt 2 / 2 ≤ |linearMinimaxVal example41AStar J|` across all
nonempty subsets `J : Set (Fin 3)`. -/
theorem example41_abs_linearMinimaxVal_ge {J : Set (Fin 3)} (hJ : J.Nonempty) :
    Real.sqrt 2 / 2 ≤ |linearMinimaxVal example41AStar J| := by
  have hr2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hr2_le_two : Real.sqrt 2 ≤ 2 :=
    le_of_sq_le_sq_of_nonneg zero_le_two (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hr2_le_r5 : Real.sqrt 2 ≤ Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)
  by_cases h0 : (0 : Fin 3) ∈ J <;> by_cases h1 : (1 : Fin 3) ∈ J <;>
    by_cases h2 : (2 : Fin 3) ∈ J
  · rw [show J = Set.univ by ext i; fin_cases i <;> simp [h0, h1, h2],
      example41_linearMinimaxVal_J4, abs_of_nonneg (by positivity)]
  · rw [show J = {0, 1} by ext i; fin_cases i <;> simp [h0, h1, h2], example41_linearMinimaxVal_J1]
    norm_num; linarith
  · rw [show J = {0, 2} by ext i; fin_cases i <;> simp [h0, h1, h2], example41_linearMinimaxVal_J3]
    norm_num; linarith
  · rw [show J = {0} by ext i; fin_cases i <;> simp [h0, h1, h2],
      example41_linearMinimaxVal_singleton_zero, abs_neg, abs_of_nonneg hr2_nn]; linarith
  · rw [show J = {1, 2} by ext i; fin_cases i <;> simp [h0, h1, h2],
      example41_linearMinimaxVal_J2, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  · rw [show J = {1} by ext i; fin_cases i <;> simp [h0, h1, h2],
      example41_linearMinimaxVal_singleton_one, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 5)]
    linarith
  · rw [show J = {2} by ext i; fin_cases i <;> simp [h0, h1, h2],
      example41_linearMinimaxVal_singleton_two, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 5)]
    linarith
  · obtain ⟨i, hi⟩ := hJ; fin_cases i <;> contradiction

/-- Exact attainment of `Real.sqrt 2 / 2` as the least value of
`|linearMinimaxVal example41AStar J|` over all nonempty compact subsets `J : Set (Fin 3)`. -/
theorem example41_isLeast_abs_linearMinimaxVal :
    IsLeast ((fun J : Set (Fin 3) ↦ |linearMinimaxVal example41AStar J|) ''
      {J : Set (Fin 3) | J.Nonempty ∧ IsCompact J}) (Real.sqrt 2 / 2) :=
  ⟨⟨Set.univ, ⟨univ_nonempty, isCompact_univ⟩,
    by dsimp only; rw [example41_linearMinimaxVal_J4, abs_of_nonneg (by positivity)]⟩,
    by rintro _ ⟨J, ⟨hJ_ne, _⟩, rfl⟩; exact example41_abs_linearMinimaxVal_ge hJ_ne⟩

end Example41

/-! ### Two-constraint planar perturbation system (`T = Fin 2`, `EuclideanSpace ℝ (Fin 2)`) -/

section Example42

/-- Two-element family of planar continuous linear functionals `![(1, 1), (-1, -1)]` on
`EuclideanSpace ℝ (Fin 2)` represented via `innerSL ℝ`. -/
def example42AStar : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ![innerSL ℝ (WithLp.toLp 2 ![1, 1]),
    innerSL ℝ (WithLp.toLp 2 ![-1, -1])]

theorem example42AStar_def :
    example42AStar =
      ![innerSL ℝ (WithLp.toLp 2 ![1, 1]),
        innerSL ℝ (WithLp.toLp 2 ![-1, -1])] := rfl

/-- Zero right-hand side `0 : Fin 2 → ℝ` paired with `example42AStar`. -/
def example42B : Fin 2 → ℝ := 0

theorem example42B_def : example42B = 0 := rfl

private lemma example42AStar_zero (h : EuclideanSpace ℝ (Fin 2)) :
    example42AStar 0 h = h 0 + h 1 := by
  simpa [example42AStar] using innerSL_toLp_fin2_apply 1 1 h

private lemma example42AStar_one (h : EuclideanSpace ℝ (Fin 2)) :
    example42AStar 1 h = -(h 0 + h 1) := by
  have h1 := innerSL_toLp_fin2_apply (-1) (-1) h
  change innerSL ℝ (WithLp.toLp 2 ![-1, -1]) h = -(h 0 + h 1)
  linarith

/-- Solution set `linearSolSet example42AStar example42B = {x | x 0 + x 1 = 0}`. -/
theorem linearSolSet_example42 :
    linearSolSet example42AStar example42B =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 0} := by
  ext x
  rw [mem_linearSolSet_iff, Fin.forall_fin_two, example42AStar_zero, example42AStar_one,
    Set.mem_ofPred_eq]
  simp only [example42B_def, Pi.zero_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- The origin `(0 : EuclideanSpace ℝ (Fin 2))` belongs to
`frontier (linearSolSet example42AStar example42B)`. -/
theorem zero_mem_frontier_linearSolSet_example42 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier (linearSolSet example42AStar example42B) := by
  have hne : ∀ t : Fin 2, example42AStar t ≠ 0 := fun t ht ↦ by
    have hev := DFunLike.congr_fun ht (WithLp.toLp 2 ![1, 0])
    rcases t with ⟨_ | _ | n, hn⟩
    · change example42AStar 0 _ = _ at hev
      rw [example42AStar_zero, toLp_fin2_zero, toLp_fin2_one, zero_apply] at hev; norm_num at hev
    · change example42AStar 1 _ = _ at hev
      rw [example42AStar_one, toLp_fin2_zero, toLp_fin2_one, zero_apply] at hev; norm_num at hev
    · omega
  rw [mem_frontier_linearSolSet_iff_of_ne_zero continuous_of_discreteTopology
    continuous_of_discreteTopology hne]
  exact ⟨by rw [linearSolSet_example42]; simp, Set.univ, univ_nonempty, isCompact_univ,
    fun t _ ↦ by simp [example42B], by simp⟩

/-- At the origin, `linearActiveSet example42AStar example42B 0 = Set.univ`. -/
theorem linearActiveSet_example42_zero :
    linearActiveSet example42AStar example42B 0 = Set.univ := by
  ext t
  rw [mem_linearActiveSet_iff_eq_of_mem_frontier continuous_of_discreteTopology
    continuous_of_discreteTopology zero_mem_frontier_linearSolSet_example42]
  simp [example42B]

/-- Exact unit-sphere minimax attainment for `example42AStar` on `Set.univ`: minimum `0` at
`(Real.sqrt 2 / 2, -Real.sqrt 2 / 2)`. -/
theorem example42_isLeast_univ :
    let h₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2 / 2, -Real.sqrt 2 / 2]
    h₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsLeast ((fun h : EuclideanSpace ℝ (Fin 2) ↦
        sSup ((fun t : Fin 2 ↦ example42AStar t h) '' (Set.univ : Set (Fin 2)))) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 := by
  intro h₀
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hh₀ : h₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_fin2_iff, toLp_fin2_zero, toLp_fin2_one]; nlinarith
  refine ⟨hh₀, ⟨h₀, hh₀, ?_⟩, ?_⟩
  · dsimp only
    rw [sSup_univ_fin2_eq_max, example42AStar_zero, example42AStar_one, toLp_fin2_zero,
      toLp_fin2_one]
    have hsum : Real.sqrt 2 / 2 + -Real.sqrt 2 / 2 = 0 := by ring
    rw [hsum, neg_zero, max_self]
  · rintro _ ⟨h, _, rfl⟩; dsimp only
    rw [sSup_univ_fin2_eq_max, example42AStar_zero, example42AStar_one]
    linarith [le_max_left (h 0 + h 1) (-(h 0 + h 1)), le_max_right (h 0 + h 1) (-(h 0 + h 1))]

/-- Vanishing minimax value `linearMinimaxVal example42AStar Set.univ = 0`. -/
theorem example42_linearMinimaxVal_univ :
    linearMinimaxVal example42AStar (Set.univ : Set (Fin 2)) = 0 := by
  rw [linearMinimaxVal_def]; exact example42_isLeast_univ.2.csInf_eq

/-- Perturbation functional `innerSL ℝ (0, ε)` on `EuclideanSpace ℝ (Fin 2)`. -/
def example42UStar (ε : ℝ) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  innerSL ℝ (WithLp.toLp 2 ![0, ε])

theorem example42UStar_def (ε : ℝ) :
    example42UStar ε = innerSL ℝ (WithLp.toLp 2 ![0, ε]) := rfl

private lemma example42UStar_apply (ε : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    example42UStar ε h = ε * h 1 := by
  simpa [example42UStar] using innerSL_toLp_fin2_apply 0 ε h

/-- Dual operator norm `‖example42UStar ε‖ = |ε|`. -/
theorem norm_example42UStar (ε : ℝ) : ‖example42UStar ε‖ = |ε| := by
  rw [example42UStar_def, innerSL_apply_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq_eq_abs]

/-- Dual operator norm `‖example42UStar ε‖ = ε` for `0 ≤ ε`. -/
theorem norm_example42UStar_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) : ‖example42UStar ε‖ = ε := by
  rw [norm_example42UStar, abs_of_nonneg hε]

/-- Perturbed functional family `t ↦ example42AStar t + example42UStar ε` on `Fin 2`. -/
def example42PerturbedAStar (ε : ℝ) : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  fun t ↦ example42AStar t + example42UStar ε

theorem example42PerturbedAStar_def (ε : ℝ) :
    example42PerturbedAStar ε = fun t ↦ example42AStar t + example42UStar ε := rfl

/-- Identification of `(example42PerturbedAStar ε, example42B)` with
`(perturbedLinearAStar example42AStar (example42UStar ε) 1,
  perturbedLinearB example42B (example42UStar ε) 0 1)`. -/
theorem example42PerturbedAStar_eq_perturbedLinearAStar (ε : ℝ) :
    example42PerturbedAStar ε = perturbedLinearAStar example42AStar (example42UStar ε) 1 ∧
      example42B = perturbedLinearB example42B (example42UStar ε) 0 1 :=
  ⟨by ext t x; simp [example42PerturbedAStar], by ext t; simp [example42B]⟩

/-- Test point `(-ε, ε)` in `EuclideanSpace ℝ (Fin 2)` witnessing the Hoffman-constant bound. -/
def example42Point (ε : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-ε, ε]

theorem example42Point_def (ε : ℝ) : example42Point ε = WithLp.toLp 2 ![-ε, ε] := rfl

/-- Explicit max-residual formula for `(example42PerturbedAStar ε, example42B)`. -/
theorem linearMaxResidual_example42Perturbed (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    linearMaxResidual (example42PerturbedAStar ε) example42B x =
      max (x 0 + x 1 + ε * x 1) (-x 0 - x 1 + ε * x 1) := by
  rw [linearMaxResidual_apply_eq_sSup, sSup_univ_fin2_eq_max]
  simp only [example42PerturbedAStar_def, add_apply, example42AStar_zero, example42AStar_one,
    example42UStar_apply, example42B_def, Pi.zero_apply, sub_zero]
  congr 1; ring

/-- Coordinatewise characterization of membership in
`linearSolSet (example42PerturbedAStar ε) example42B`. -/
theorem mem_linearSolSet_example42Perturbed_iff {ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ linearSolSet (example42PerturbedAStar ε) example42B ↔
      x 0 + (1 + ε) * x 1 ≤ 0 ∧ 0 ≤ x 0 + (1 - ε) * x 1 := by
  rw [mem_linearSolSet_iff, Fin.forall_fin_two]
  simp only [example42PerturbedAStar_def, add_apply, example42AStar_zero, example42AStar_one,
    example42UStar_apply, example42B_def, Pi.zero_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Explicit inequality description of `linearSolSet (example42PerturbedAStar ε) example42B`. -/
theorem linearSolSet_example42Perturbed (ε : ℝ) :
    linearSolSet (example42PerturbedAStar ε) example42B =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 + (1 + ε) * x 1 ≤ 0 ∧ 0 ≤ x 0 + (1 - ε) * x 1} := by
  ext x; exact mem_linearSolSet_example42Perturbed_iff

/-- Evaluation `linearMaxResidual (example42PerturbedAStar ε) example42B (example42Point ε) =
ε ^ 2`. -/
theorem example42_linearMaxResidual_point (ε : ℝ) :
    linearMaxResidual (example42PerturbedAStar ε) example42B (example42Point ε) = ε ^ 2 := by
  rw [linearMaxResidual_example42Perturbed, example42Point_def, toLp_fin2_zero, toLp_fin2_one]
  have hl : -ε + ε + ε * ε = ε ^ 2 := by ring
  have hr : -(-ε) - ε + ε * ε = ε ^ 2 := by ring
  rw [hl, hr, max_self]

private lemma zero_mem_linearSolSet_example42Perturbed (ε : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ linearSolSet (example42PerturbedAStar ε) example42B := by
  rw [mem_linearSolSet_example42Perturbed_iff]; simp

/-- For `0 < ε ≤ 2`, `Metric.infDist (example42Point ε)
(linearSolSet (example42PerturbedAStar ε) example42B) = Real.sqrt 2 * ε`. -/
theorem example42_infDist_of_le_two {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 2) :
    Metric.infDist (example42Point ε) (linearSolSet (example42PerturbedAStar ε) example42B) =
      Real.sqrt 2 * ε := by
  have h0S := zero_mem_linearSolSet_example42Perturbed ε
  have hdist0 : dist (example42Point ε) 0 = Real.sqrt 2 * ε := by
    refine eq_of_sq_eq_sq_of_nonneg dist_nonneg (by positivity) ?_
    rw [dist_sq_fin2, example42Point_def, toLp_fin2_zero, toLp_fin2_one, PiLp.zero_apply,
      PiLp.zero_apply, sub_zero, sub_zero, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  refine le_antisymm (hdist0 ▸ Metric.infDist_le_dist_of_mem h0S)
    ((Metric.le_infDist ⟨0, h0S⟩).2 fun w hw ↦ ?_)
  obtain ⟨hw1, hw2⟩ := mem_linearSolSet_example42Perturbed_iff.1 hw
  have hw1_nonpos : w 1 ≤ 0 := by nlinarith
  have hw_diff : 0 ≤ w 0 - w 1 :=
    (mul_nonneg_of_nonpos_of_nonpos (by linarith : ε - 2 ≤ 0) hw1_nonpos).trans (by linarith)
  refine le_of_sq_le_sq_of_nonneg dist_nonneg ?_
  rw [dist_sq_fin2, example42Point_def, toLp_fin2_zero, toLp_fin2_one, mul_pow,
    Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

/-- Quotient identity `linearMaxResidual / Metric.infDist = ε / Real.sqrt 2` at `example42Point ε`
for `0 < ε ≤ 2`. -/
theorem example42_residual_div_infDist_of_le_two {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 2) :
    linearMaxResidual (example42PerturbedAStar ε) example42B (example42Point ε) /
        Metric.infDist (example42Point ε) (linearSolSet (example42PerturbedAStar ε) example42B) =
      ε / Real.sqrt 2 := by
  rw [example42_linearMaxResidual_point, example42_infDist_of_le_two hε_pos hε_le]
  field_simp [hε_pos.ne', (Real.sqrt_pos.2 zero_lt_two).ne']

private lemma infDist_ge_of_example42Perturbed {ε : ℝ} (hε_pos : 0 < ε) :
    ε ^ 2 / Real.sqrt (ε ^ 2 - 2 * ε + 2) ≤
      Metric.infDist (example42Point ε) (linearSolSet (example42PerturbedAStar ε) example42B) := by
  set D : ℝ := ε ^ 2 - 2 * ε + 2
  have hD_eq : D = (ε - 1) ^ 2 + 1 := by dsimp only [D]; ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  refine (Metric.le_infDist ⟨0, zero_mem_linearSolSet_example42Perturbed ε⟩).2 fun w hw ↦ ?_
  obtain ⟨_, hw2⟩ := mem_linearSolSet_example42Perturbed_iff.1 hw
  refine le_of_sq_le_sq_of_nonneg dist_nonneg ?_
  rw [div_pow, Real.sq_sqrt hD_pos.le, div_le_iff₀ hD_pos, dist_sq_fin2, example42Point_def,
    toLp_fin2_zero, toLp_fin2_one, mul_comm]
  set a : ℝ := -ε - w 0
  set c : ℝ := ε - w 1
  have hlin : ε ^ 2 ≤ -a + (ε - 1) * c := by dsimp only [a, c]; linarith
  have hcs : (-a + (ε - 1) * c) ^ 2 ≤ D * (a ^ 2 + c ^ 2) := by
    rw [hD_eq]
    have hid : ((ε - 1) ^ 2 + 1) * (a ^ 2 + c ^ 2) - (-a + (ε - 1) * c) ^ 2 =
        ((ε - 1) * a + c) ^ 2 := by ring
    nlinarith [sq_nonneg ((ε - 1) * a + c)]
  exact (pow_le_pow_left₀ (by positivity) hlin 2).trans hcs

/-- For `2 ≤ ε`, `Metric.infDist (example42Point ε)
(linearSolSet (example42PerturbedAStar ε) example42B)` equals
`ε ^ 2 / Real.sqrt (ε ^ 2 - 2 * ε + 2)`. -/
theorem example42_infDist_of_two_le {ε : ℝ} (hε : 2 ≤ ε) :
    Metric.infDist (example42Point ε) (linearSolSet (example42PerturbedAStar ε) example42B) =
      ε ^ 2 / Real.sqrt (ε ^ 2 - 2 * ε + 2) := by
  have hε_pos : 0 < ε := by linarith
  set D : ℝ := ε ^ 2 - 2 * ε + 2
  have hD_pos : 0 < D := by
    have : D = (ε - 1) ^ 2 + 1 := by dsimp only [D]; ring
    rw [this]; positivity
  set t : ℝ := ε * (ε - 2) / D
  have ht_nn : 0 ≤ t := div_nonneg (mul_nonneg hε_pos.le (by linarith)) hD_pos.le
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-t * (ε - 1), -t]
  have hw0 : w 0 = -t * (ε - 1) := toLp_fin2_zero _ _
  have hw1 : w 1 = -t := toLp_fin2_one _ _
  have hw_mem : w ∈ linearSolSet (example42PerturbedAStar ε) example42B := by
    rw [mem_linearSolSet_example42Perturbed_iff, hw0, hw1]
    exact ⟨by nlinarith, le_of_eq (by ring)⟩
  have hdist_w : dist (example42Point ε) w = ε ^ 2 / Real.sqrt D := by
    refine eq_of_sq_eq_sq_of_nonneg dist_nonneg (by positivity) ?_
    rw [dist_sq_fin2, example42Point_def, toLp_fin2_zero, toLp_fin2_one, hw0, hw1, div_pow,
      Real.sq_sqrt hD_pos.le]
    have h0 : -ε - (-t * (ε - 1)) = -ε ^ 2 / D := by
      dsimp only [t, D]; field_simp [hD_pos.ne']; ring
    have h1 : ε - (-t) = ε ^ 2 * (ε - 1) / D := by
      dsimp only [t, D]; field_simp [hD_pos.ne']; ring
    rw [h0, h1]
    have hD_def : D = ε ^ 2 - 2 * ε + 2 := rfl
    field_simp [hD_pos.ne']
    linear_combination -ε ^ 4 * hD_def
  exact le_antisymm (hdist_w ▸ Metric.infDist_le_dist_of_mem hw_mem)
    (infDist_ge_of_example42Perturbed hε_pos)

/-- At `ε = 4`, the distance from `example42Point 4 = (-4, 4)` to
`linearSolSet (example42PerturbedAStar 4) example42B` is strictly smaller than `Real.sqrt 2 * 4`. -/
theorem example42_infDist_ne_sqrt2_mul_at_four :
    Metric.infDist (example42Point 4) (linearSolSet (example42PerturbedAStar 4) example42B) <
      Real.sqrt 2 * 4 := by
  rw [example42_infDist_of_two_le (by norm_num : (2 : ℝ) ≤ 4)]
  have h10_pos : (0 : ℝ) < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  rw [show (4 : ℝ) ^ 2 - 2 * 4 + 2 = 10 by norm_num, div_lt_iff₀ h10_pos]
  refine lt_of_sq_lt_sq_of_nonneg (by positivity) ?_
  calc ((4 : ℝ) ^ 2) ^ 2 = 256 := by norm_num
    _ < 320 := by norm_num
    _ = Real.sqrt 2 ^ 2 * 16 * Real.sqrt 10 ^ 2 := by
        rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
    _ = (Real.sqrt 2 * 4 * Real.sqrt 10) ^ 2 := by ring

/-- For every `ε > 0` (covering both `0 < ε ≤ 2` and `ε > 2`),
`hoffmanConstant (example42PerturbedAStar ε) example42B < ENNReal.ofReal ε`. -/
theorem example42_hoffmanConstant_lt {ε : ℝ} (hε : 0 < ε) :
    hoffmanConstant (example42PerturbedAStar ε) example42B < ENNReal.ofReal ε := by
  set S := linearSolSet (example42PerturbedAStar ε) example42B
  set u := example42Point ε
  have h0S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := zero_mem_linearSolSet_example42Perturbed ε
  have hres : linearMaxResidual (example42PerturbedAStar ε) example42B u = ε ^ 2 :=
    example42_linearMaxResidual_point ε
  have hu_notMem : u ∉ S :=
    (notMem_linearSolSet_iff_pos continuous_of_discreteTopology continuous_of_discreteTopology).2
      (by rw [hres]; positivity)
  have hdist_gt : ε < Metric.infDist u S := by
    by_cases hle2 : ε ≤ 2
    · rw [example42_infDist_of_le_two hε hle2]
      have h1_lt_r2 : 1 < Real.sqrt 2 := lt_of_sq_lt_sq_of_nonneg (Real.sqrt_nonneg 2)
        (by rw [Real.sq_sqrt zero_le_two]; norm_num)
      nlinarith
    · push Not at hle2
      set D : ℝ := ε ^ 2 - 2 * ε + 2
      have hD_pos : 0 < D := by
        have : D = (ε - 1) ^ 2 + 1 := by dsimp only [D]; ring
        rw [this]; positivity
      have hrD_lt : Real.sqrt D < ε := lt_of_sq_lt_sq_of_nonneg hε.le
        (by rw [Real.sq_sqrt hD_pos.le]; dsimp only [D]; linarith)
      have hquot_gt : ε < ε ^ 2 / Real.sqrt D := by
        rw [lt_div_iff₀ (Real.sqrt_pos.2 hD_pos)]; nlinarith
      exact hquot_gt.trans_le (infDist_ge_of_example42Perturbed hε)
  have hed : Metric.infEDist u S = ENNReal.ofReal (Metric.infDist u S) := by
    rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top ⟨0, h0S⟩)]
  have hle_hoff := hoffmanConstant_le_of_notMem continuous_of_discreteTopology
    continuous_of_discreteTopology hu_notMem
  rw [hres, hed, ← ENNReal.ofReal_div_of_pos (hε.trans hdist_gt)] at hle_hoff
  refine hle_hoff.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)
  rw [div_lt_iff₀ (hε.trans hdist_gt)]; nlinarith

end Example42

end Papers.arxiv_2302_02279

end

end
