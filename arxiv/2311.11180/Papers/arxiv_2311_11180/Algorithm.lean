module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kamiar Asgari, Michael J. Neely,
"Nonsmooth Projection-Free Optimization with Functional Constraints", arXiv:2311.11180,
https://arxiv.org/abs/2311.11180. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Mathlib.Probability.Process.Filtration

/-!
# Nonsmooth Projection-Free Optimization with Functional Constraints: Algorithm 1

This module formalizes the problem formulation, Lagrange multiplier predicates, parameter
selections, and Algorithm 1 (Nonsmooth PF-FC) from Kamiar Asgari and Michael J. Neely,
*Nonsmooth Projection-Free Optimization with Functional Constraints* (`arXiv:2311.11180`), together
with its deterministic sample-path identities and stochastic conditional-expectation bounds.

We use 0-based iteration indexing `t : ℕ` (`0 ≤ t < T`, i.e. `t ∈ Finset.range T`), where
indices `0, ..., T - 1` correspond to `1, ..., T` in the source paper, `x 0, y 0, Q 0, W 0`
correspond to `x_1, y_1, Q_1, W_1`, the loop runs over `0 ≤ t < T - 1`, and
`pffcAvg x T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t` corresponds to `\bar{x}_T` for `T ≥ 1`.

## Main declarations

- **Vectorized constraint helpers**: `vecPosPart`, `vecEval`, `norm_sq_vecPosPart`,
  `norm_sq_vecEval`, `norm_vecPosPart_le`, `norm_vecPosPart_neg_le`, `norm_sq_vecPosPart_add_neg`.
- **Problem formulation & Lagrange multipliers**: `ConstrainedConvexProblem`, `IsFeasible`,
  `IsOptimalSolution`, `IsLagrangeMultiplier`, `IsSeparatedLagrangeMultiplier`,
  `IsLagrangeMultiplier.sum_mul_h_eq_zero_of_isOptimalSolution`.
- **Algorithm 1 primitives & parameter selections**: `constraintLinearization`, `pffcStepDir`,
  `pffcPreProj`, `pffcDualUpdate`, `pffcSubproblemObj`, `pffcAvg`, `PFFCParams`, `parSel1`,
  `parSel2`.
- **Projection subproblem equivalence**: `pffcSubproblemObj_sub_eq`,
  `isMinOn_pffcSubproblemObj_iff_eq_hilbertProjection`, `pffcSubproblemObj_hilbertProjection_le`.
- **Queue identities, dual drift, & constraint-violation bound**: `inner_Q_add_half_norm_sq`,
  `Q_eq_sum_sub`, `Q_eq_card_smul_avg_sub`, `W_nonneg`, `W_add_h_nonneg`,
  `norm_vecPosPart_neg_h_le_W`, `pffc_dual_drift`, `sum_h_le_W_add_sum_norm`,
  `norm_posPart_h_avg_le`.
- **Stochastic expectation bounds**: `integral_inner_stochSubgrad_le`,
  `integral_W_add_h_mul_linearization_le_zero`, `integral_sum_W_add_h_mul_linearization_le_zero`,
  `integral_inner_Q_sub_xNext_le`, `integral_norm_sq_le_of_condExp_le`.
- **Stochastic trajectory & non-degenerate witness**: `PFFCTrajectory`, `PFFCTrajectory.y_mem`,
  `PFFCTrajectory.W_nonneg`, `PFFCTrajectory.W_add_h_nonneg`, `PFFCTrajectory.Q_final_eq_sum_sub`,
  `PFFCTrajectory.Q_final_eq_card_smul_avg_sub`, `PFFCTrajectory.dual_drift`,
  `PFFCTrajectory.norm_posPart_h_avg_le`, `unitBallNonsmoothProblem`, `unitBallTrajectoryWitness`,
  `unitBallTrajectoryWitness_s_norm_le`.

## Source correspondence

Anchored to `sn-article.tex`:
- `\label{eq:problem2}`,
  `\label{eq:sim2}`: `ConstrainedConvexProblem`, `IsFeasible`, `IsOptimalSolution`,
  `IsLagrangeMultiplier`, `IsSeparatedLagrangeMultiplier`,
  `IsLagrangeMultiplier.sum_mul_h_eq_zero_of_isOptimalSolution`.
- `\label{alg:functional}`: `pffcStepDir`, `pffcPreProj`, `pffcDualUpdate`, `pffcAvg`,
  `PFFCParams`, `PFFCTrajectory`.
- `\label{eq:selection1}`, `\label{eq:selection2}`: `parSel1`, `parSel2` and positivity lemmas.
- `\label{eq:lem2_Q_squared}`, `\label{eq:linear-func}`:
  `inner_Q_add_half_norm_sq`, `Q_eq_sum_sub`, `Q_eq_card_smul_avg_sub`,
  `constraintLinearization`.
- `\label{lem:results from Alg}`: `W_nonneg`, `W_add_h_nonneg`,
  `integral_sum_W_add_h_mul_linearization_le_zero`, `pffc_dual_drift`.
- `\label{eq:iterated-gradient}`, `\label{eq:line-6}`:
  `integral_inner_stochSubgrad_le`, `integral_inner_Q_sub_xNext_le`.
- `\label{lem:y-min}`: `pffcSubproblemObj`,
  `isMinOn_pffcSubproblemObj_iff_eq_hilbertProjection`,
  `pffcSubproblemObj_hilbertProjection_le`.
- `\label{lem:[h(Bar x)]+}`: `sum_h_le_W_add_sum_norm`,
  `norm_posPart_h_avg_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11180

open MeasureTheory Optimization
open scoped InnerProductSpace

/-! ### Vectorized constraint helpers -/

section VectorHelpers

variable {V : Type*} {m : ℕ}

/-- Element-wise positive part `[v]_+ = (max 0 (v 0), ..., max 0 (v (m - 1)))` in
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def vecPosPart (v : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ max 0 (v i)

/-- Definitional unfolding of `vecPosPart`. -/
theorem vecPosPart_def (v : Fin m → ℝ) :
    vecPosPart v = WithLp.toLp 2 fun i ↦ max 0 (v i) := rfl

@[simp, grind =] theorem vecPosPart_apply (v : Fin m → ℝ) (i : Fin m) :
    vecPosPart v i = max 0 (v i) := rfl

/-- Constraint evaluation vector `h(x) = (h 0 x, ..., h (m - 1) x)` in
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def vecEval (h : Fin m → V → ℝ) (x : V) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ h i x

/-- Definitional unfolding of `vecEval`. -/
theorem vecEval_def (h : Fin m → V → ℝ) (x : V) :
    vecEval h x = WithLp.toLp 2 fun i ↦ h i x := rfl

@[simp, grind =] theorem vecEval_apply (h : Fin m → V → ℝ) (x : V) (i : Fin m) :
    vecEval h x i = h i x := rfl

private lemma norm_sq_toLp_two (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm of `vecPosPart v` as a sum of squared positive parts. -/
theorem norm_sq_vecPosPart (v : Fin m → ℝ) :
    ‖vecPosPart v‖ ^ 2 = ∑ i : Fin m, (max 0 (v i)) ^ 2 :=
  norm_sq_toLp_two _

/-- Squared Euclidean norm of `vecEval h x` as a sum of squared constraint values. -/
theorem norm_sq_vecEval (h : Fin m → V → ℝ) (x : V) :
    ‖vecEval h x‖ ^ 2 = ∑ i : Fin m, (h i x) ^ 2 :=
  norm_sq_toLp_two _

private lemma norm_toLp_two_le_of_nonneg_le {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    ‖WithLp.toLp 2 a‖ ≤ ‖WithLp.toLp 2 b‖ := by
  have hsq : ‖WithLp.toLp 2 a‖ ^ 2 ≤ ‖WithLp.toLp 2 b‖ ^ 2 := by
    rw [norm_sq_toLp_two, norm_sq_toLp_two]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [ha i, hab i]
  nlinarith [norm_nonneg (WithLp.toLp 2 a), norm_nonneg (WithLp.toLp 2 b)]

/-- The Euclidean norm of `[v]_+` does not exceed the Euclidean norm of `v`. -/
theorem norm_vecPosPart_le (v : Fin m → ℝ) : ‖vecPosPart v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖vecPosPart v‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [norm_sq_vecPosPart, norm_sq_toLp_two]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases le_total 0 (v i) with h | h
    · simp [max_eq_right h]
    · simp [max_eq_left h, sq_nonneg]
  nlinarith [norm_nonneg (vecPosPart v), norm_nonneg (WithLp.toLp 2 v)]

/-- The Euclidean norm of `[-v]_+` does not exceed the Euclidean norm of `v`. -/
theorem norm_vecPosPart_neg_le (v : Fin m → ℝ) :
    ‖vecPosPart (fun i ↦ -v i)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖vecPosPart (fun i ↦ -v i)‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [norm_sq_vecPosPart, norm_sq_toLp_two]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases le_total 0 (-v i) with h | h
    · rw [max_eq_right h]; ring_nf; exact le_rfl
    · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg (v i)
  nlinarith [norm_nonneg (vecPosPart (fun i ↦ -v i)), norm_nonneg (WithLp.toLp 2 v)]

/-- Orthogonal decomposition `‖[v]_+‖ ^ 2 + ‖[-v]_+‖ ^ 2 = ‖v‖ ^ 2`. -/
theorem norm_sq_vecPosPart_add_neg (v : Fin m → ℝ) :
    ‖vecPosPart v‖ ^ 2 + ‖vecPosPart (fun i ↦ -v i)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [norm_sq_vecPosPart, norm_sq_vecPosPart, norm_sq_toLp_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (v i) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

end VectorHelpers

/-! ### Problem formulation, feasibility, optimality, and Lagrange multipliers -/

section ProblemFormulation

/-- A constrained convex optimization problem over `V` with `m` functional inequality constraints
`h i x ≤ 0`, base feasible domain `X`, and projection-friendly superset `Y`. -/
@[ext]
structure ConstrainedConvexProblem (V : Type*) (m : ℕ) where
  /-- Base feasible domain `X ⊆ V`. -/
  X : Set V
  /-- Projection-friendly superset `Y ⊆ V` containing `X`. -/
  Y : Set V
  /-- Objective function `f : V → ℝ`. -/
  f : V → ℝ
  /-- Functional inequality constraints `h_i(x) ≤ 0` (`i : Fin m`). -/
  h : Fin m → V → ℝ

variable {V : Type*} {m : ℕ}

/-- Feasibility predicate: `x ∈ X` and `h i x ≤ 0` for all `i : Fin m`. -/
def IsFeasible (X : Set V) (h : Fin m → V → ℝ) (x : V) : Prop :=
  x ∈ X ∧ ∀ i : Fin m, h i x ≤ 0

/-- Definitional unfolding of `IsFeasible`. -/
theorem isFeasible_def (X : Set V) (h : Fin m → V → ℝ) (x : V) :
    IsFeasible X h x = (x ∈ X ∧ ∀ i : Fin m, h i x ≤ 0) := rfl

@[simp, grind =] theorem isFeasible_iff (X : Set V) (h : Fin m → V → ℝ) (x : V) :
    IsFeasible X h x ↔ x ∈ X ∧ ∀ i : Fin m, h i x ≤ 0 := Iff.rfl

/-- Optimality predicate: `xStar` is feasible and minimizes `f` over all feasible points. -/
def IsOptimalSolution (X : Set V) (f : V → ℝ) (h : Fin m → V → ℝ) (xStar : V) : Prop :=
  IsFeasible X h xStar ∧ ∀ x, IsFeasible X h x → f xStar ≤ f x

/-- Definitional unfolding of `IsOptimalSolution`. -/
theorem isOptimalSolution_def (X : Set V) (f : V → ℝ) (h : Fin m → V → ℝ) (xStar : V) :
    IsOptimalSolution X f h xStar =
      (IsFeasible X h xStar ∧ ∀ x, IsFeasible X h x → f xStar ≤ f x) := rfl

@[simp, grind =] theorem isOptimalSolution_iff (X : Set V) (f : V → ℝ) (h : Fin m → V → ℝ)
    (xStar : V) : IsOptimalSolution X f h xStar ↔
      IsFeasible X h xStar ∧ ∀ x, IsFeasible X h x → f xStar ≤ f x := Iff.rfl

/-- Lagrange multiplier predicate for the original problem: `μ ≥ 0` entrywise and
`fStar ≤ f x + ∑ i, μ i * h i x` for all `x ∈ X`. -/
def IsLagrangeMultiplier (X : Set V) (f : V → ℝ) (h : Fin m → V → ℝ)
    (fStar : ℝ) (μ : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ μ i) ∧ ∀ x ∈ X, fStar ≤ f x + ∑ i : Fin m, μ i * h i x

/-- Definitional unfolding of `IsLagrangeMultiplier`. -/
theorem isLagrangeMultiplier_def (X : Set V) (f : V → ℝ) (h : Fin m → V → ℝ)
    (fStar : ℝ) (μ : Fin m → ℝ) :
    IsLagrangeMultiplier X f h fStar μ =
      ((∀ i : Fin m, 0 ≤ μ i) ∧ ∀ x ∈ X, fStar ≤ f x + ∑ i : Fin m, μ i * h i x) := rfl

@[simp, grind =] theorem isLagrangeMultiplier_iff (X : Set V) (f : V → ℝ) (h : Fin m → V → ℝ)
    (fStar : ℝ) (μ : Fin m → ℝ) : IsLagrangeMultiplier X f h fStar μ ↔
      (∀ i : Fin m, 0 ≤ μ i) ∧ ∀ x ∈ X, fStar ≤ f x + ∑ i : Fin m, μ i * h i x := Iff.rfl

/-- Complementary slackness: if `μ` is a Lagrange multiplier at `f xStar` and `xStar` is optimal,
then `∑ i, μ i * h i xStar = 0`. -/
theorem IsLagrangeMultiplier.sum_mul_h_eq_zero_of_isOptimalSolution
    {X : Set V} {f : V → ℝ} {h : Fin m → V → ℝ} {xStar : V} {μ : Fin m → ℝ}
    (hμ : IsLagrangeMultiplier X f h (f xStar) μ) (hx : IsOptimalSolution X f h xStar) :
    ∑ i : Fin m, μ i * h i xStar = 0 := by
  have hge : 0 ≤ ∑ i : Fin m, μ i * h i xStar := by linarith [hμ.2 xStar hx.1.1]
  have hle : ∑ i : Fin m, μ i * h i xStar ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ.1 i) (hx.1.2 i)
  linarith

/-- Separated Lagrange multiplier predicate for the split problem over `(x, y) ∈ X × Y`:
`μ ≥ 0` entrywise and `fStar ≤ f y + ∑ i, μ i * h i y + ⟪lam, x - y⟫_ℝ` for all
`x ∈ X` and `y ∈ Y`. -/
def IsSeparatedLagrangeMultiplier [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X Y : Set V) (f : V → ℝ) (h : Fin m → V → ℝ)
    (fStar : ℝ) (μ : Fin m → ℝ) (lam : V) : Prop :=
  (∀ i : Fin m, 0 ≤ μ i) ∧
    ∀ x ∈ X, ∀ y ∈ Y, fStar ≤ f y + ∑ i : Fin m, μ i * h i y + ⟪lam, x - y⟫_ℝ

/-- Definitional unfolding of `IsSeparatedLagrangeMultiplier`. -/
theorem isSeparatedLagrangeMultiplier_def [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X Y : Set V) (f : V → ℝ) (h : Fin m → V → ℝ) (fStar : ℝ) (μ : Fin m → ℝ) (lam : V) :
    IsSeparatedLagrangeMultiplier X Y f h fStar μ lam =
      ((∀ i : Fin m, 0 ≤ μ i) ∧
        ∀ x ∈ X, ∀ y ∈ Y, fStar ≤ f y + ∑ i : Fin m, μ i * h i y + ⟪lam, x - y⟫_ℝ) := rfl

@[simp, grind =] theorem isSeparatedLagrangeMultiplier_iff [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (X Y : Set V) (f : V → ℝ) (h : Fin m → V → ℝ)
    (fStar : ℝ) (μ : Fin m → ℝ) (lam : V) :
    IsSeparatedLagrangeMultiplier X Y f h fStar μ lam ↔
      (∀ i : Fin m, 0 ≤ μ i) ∧
        ∀ x ∈ X, ∀ y ∈ Y, fStar ≤ f y + ∑ i : Fin m, μ i * h i y + ⟪lam, x - y⟫_ℝ := Iff.rfl

end ProblemFormulation

/-! ### Algorithm 1 primitives, averages, and parameter selections -/

section AlgorithmPrimitives

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}

/-- Linearization `l_i(x) = h_i(y) + ⟪g_i, x - y⟫_ℝ` of `h i` around `y` using `g i`. -/
def constraintLinearization (h : Fin m → V → ℝ) (y : V) (g : Fin m → V)
    (i : Fin m) (x : V) : ℝ :=
  h i y + ⟪g i, x - y⟫_ℝ

/-- Definitional unfolding of `constraintLinearization`. -/
theorem constraintLinearization_def (h : Fin m → V → ℝ) (y : V) (g : Fin m → V)
    (i : Fin m) (x : V) :
    constraintLinearization h y g i x = h i y + ⟪g i, x - y⟫_ℝ := rfl

@[simp, grind =] theorem constraintLinearization_self (h : Fin m → V → ℝ) (y : V)
    (g : Fin m → V) (i : Fin m) : constraintLinearization h y g i y = h i y := by
  simp [constraintLinearization_def]

/-- Primal-dual step direction `p_t = η • Q + s + β • ∑ i, (W i + h i y) • g i`. -/
def pffcStepDir (h : Fin m → V → ℝ) (η β : ℝ) (Q y s : V)
    (W : Fin m → ℝ) (g : Fin m → V) : V :=
  η • Q + s + β • ∑ i : Fin m, (W i + h i y) • g i

/-- Definitional unfolding of `pffcStepDir`. -/
theorem pffcStepDir_def (h : Fin m → V → ℝ) (η β : ℝ) (Q y s : V)
    (W : Fin m → ℝ) (g : Fin m → V) :
    pffcStepDir h η β Q y s W g = η • Q + s + β • ∑ i : Fin m, (W i + h i y) • g i := rfl

/-- Pre-projection iterate `\tilde{y}_{t+1}` before projecting onto `Y`. -/
noncomputable def pffcPreProj (h : Fin m → V → ℝ) (η α β G : ℝ) (Q xNext y s : V)
    (W : Fin m → ℝ) (g : Fin m → V) : V :=
  (α + 2 * G ^ 2 * β + η)⁻¹ •
    ((α + 2 * G ^ 2 * β) • y + η • xNext - pffcStepDir h η β Q y s W g)

/-- Definitional unfolding of `pffcPreProj`. -/
theorem pffcPreProj_def (h : Fin m → V → ℝ) (η α β G : ℝ) (Q xNext y s : V)
    (W : Fin m → ℝ) (g : Fin m → V) :
    pffcPreProj h η α β G Q xNext y s W g =
      (α + 2 * G ^ 2 * β + η)⁻¹ •
        ((α + 2 * G ^ 2 * β) • y + η • xNext - pffcStepDir h η β Q y s W g) := rfl

/-- Dual virtual-queue update `max (W i + l_i(yNext)) (max 0 (-h i yNext))`. -/
def pffcDualUpdate (h : Fin m → V → ℝ) (y yNext : V) (W : Fin m → ℝ) (g : Fin m → V)
    (i : Fin m) : ℝ :=
  max (W i + constraintLinearization h y g i yNext) (max 0 (-h i yNext))

/-- Definitional unfolding of `pffcDualUpdate`. -/
theorem pffcDualUpdate_def (h : Fin m → V → ℝ) (y yNext : V) (W : Fin m → ℝ) (g : Fin m → V)
    (i : Fin m) : pffcDualUpdate h y yNext W g i =
      max (W i + constraintLinearization h y g i yNext) (max 0 (-h i yNext)) := rfl

/-- The dual update dominates `W i + constraintLinearization h y g i yNext`. -/
theorem le_pffcDualUpdate_left (h : Fin m → V → ℝ) (y yNext : V) (W : Fin m → ℝ)
    (g : Fin m → V) (i : Fin m) :
    W i + constraintLinearization h y g i yNext ≤ pffcDualUpdate h y yNext W g i :=
  le_max_left _ _

/-- The dual update dominates `max 0 (-h i yNext)`. -/
theorem posPart_neg_h_le_pffcDualUpdate (h : Fin m → V → ℝ) (y yNext : V) (W : Fin m → ℝ)
    (g : Fin m → V) (i : Fin m) :
    max 0 (-h i yNext) ≤ pffcDualUpdate h y yNext W g i :=
  le_max_right _ _

/-- The dual update is entrywise nonnegative. -/
theorem zero_le_pffcDualUpdate (h : Fin m → V → ℝ) (y yNext : V) (W : Fin m → ℝ)
    (g : Fin m → V) (i : Fin m) : 0 ≤ pffcDualUpdate h y yNext W g i :=
  le_trans (le_max_left _ _) (posPart_neg_h_le_pffcDualUpdate h y yNext W g i)

/-- The dual update satisfies `0 ≤ pffcDualUpdate ... i + h i yNext`. -/
theorem pffcDualUpdate_add_h_nonneg (h : Fin m → V → ℝ) (y yNext : V) (W : Fin m → ℝ)
    (g : Fin m → V) (i : Fin m) : 0 ≤ pffcDualUpdate h y yNext W g i + h i yNext := by
  have h1 := le_trans (le_max_right 0 (-h i yNext))
    (posPart_neg_h_le_pffcDualUpdate h y yNext W g i)
  linarith

/-- Quadratic subproblem objective minimized over `Y` in the variational form of the `y`-update. -/
noncomputable def pffcSubproblemObj (h : Fin m → V → ℝ) (η α β G : ℝ) (Q xNext y s : V)
    (W : Fin m → ℝ) (g : Fin m → V) (z : V) : ℝ :=
  η * ⟪Q, z - xNext⟫_ℝ + ⟪s, z - y⟫_ℝ +
    β * ∑ i : Fin m, (W i + h i y) * constraintLinearization h y g i z +
    (η / 2) * ‖z - xNext‖ ^ 2 + ((α + 2 * G ^ 2 * β) / 2) * ‖z - y‖ ^ 2

/-- Definitional unfolding of `pffcSubproblemObj`. -/
theorem pffcSubproblemObj_def (h : Fin m → V → ℝ) (η α β G : ℝ) (Q xNext y s : V)
    (W : Fin m → ℝ) (g : Fin m → V) (z : V) :
    pffcSubproblemObj h η α β G Q xNext y s W g z =
      η * ⟪Q, z - xNext⟫_ℝ + ⟪s, z - y⟫_ℝ +
        β * ∑ i : Fin m, (W i + h i y) * constraintLinearization h y g i z +
        (η / 2) * ‖z - xNext‖ ^ 2 + ((α + 2 * G ^ 2 * β) / 2) * ‖z - y‖ ^ 2 := rfl

/-- Uniform Cesàro average `(T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, seq t` of the first `T` iterates. -/
noncomputable def pffcAvg (seq : ℕ → V) (T : ℕ) : V :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, seq t

/-- Definitional unfolding of `pffcAvg`. -/
theorem pffcAvg_def (seq : ℕ → V) (T : ℕ) :
    pffcAvg seq T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, seq t := rfl

@[simp, grind =] theorem pffcAvg_zero (seq : ℕ → V) : pffcAvg seq 0 = 0 := by simp [pffcAvg_def]
@[simp, grind =] theorem pffcAvg_one (seq : ℕ → V) : pffcAvg seq 1 = seq 0 := by simp [pffcAvg_def]

/-- Difference of two Cesàro averages equals the average of pointwise differences. -/
theorem pffcAvg_sub (u v : ℕ → V) (T : ℕ) :
    pffcAvg u T - pffcAvg v T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (u t - v t) := by
  simp only [pffcAvg_def, ← smul_sub, Finset.sum_sub_distrib]

/-- The Cesàro average of points in a convex set `S` stays in `S` for `1 ≤ T`. -/
theorem pffcAvg_mem_convex {S : Set V} (hS : Convex ℝ S) {seq : ℕ → V} {T : ℕ}
    (hT : 1 ≤ T) (hmem : ∀ t < T, seq t ∈ S) : pffcAvg seq T ∈ S := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by simp [mul_inv_cancel₀ hTpos.ne']
  have hc := hS.centerMass_mem (w := fun _ ↦ (T : ℝ)⁻¹) (z := seq) (t := Finset.range T)
    (fun _ _ ↦ inv_nonneg.mpr hTpos.le) (by rw [hsum]; positivity)
    (fun t ht ↦ hmem t (Finset.mem_range.mp ht))
  rw [Finset.centerMass, hsum, inv_one, one_smul, ← Finset.smul_sum] at hc
  simpa [pffcAvg_def] using hc

/-- Finite Jensen inequality for `pffcAvg` and a function convex on `S`. -/
theorem convexOn_pffcAvg_le {S : Set V} {φ : V → ℝ} (hφ : ConvexOn ℝ S φ) {seq : ℕ → V}
    {T : ℕ} (hT : 1 ≤ T) (hmem : ∀ t < T, seq t ∈ S) :
    φ (pffcAvg seq T) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, φ (seq t) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by simp [mul_inv_cancel₀ hTpos.ne']
  have hj := hφ.map_sum_le (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹) (p := seq)
    (fun _ _ ↦ inv_nonneg.mpr hTpos.le) hsum (fun t ht ↦ hmem t (Finset.mem_range.mp ht))
  simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.smul_sum] at hj
  simpa [pffcAvg_def] using hj

end AlgorithmPrimitives

/-! ### Parameter selections -/

section ParameterSelections

/-- Step-size and virtual-queue weight parameters `(η, α, β)` for Algorithm 1. -/
@[ext]
structure PFFCParams where
  /-- Consensus virtual-queue weight `η`. -/
  η : ℝ
  /-- Primal proximal parameter `α`. -/
  α : ℝ
  /-- Functional-constraint virtual-queue weight `β`. -/
  β : ℝ

/-- Parameter Selection 1 (`η = ε`, `α = ε⁻¹`, `β = ε⁻¹`) for accuracy target `ε > 0`. -/
noncomputable def parSel1 (ε : ℝ) : PFFCParams := ⟨ε, ε⁻¹, ε⁻¹⟩

/-- Definitional unfolding of `parSel1`. -/
theorem parSel1_def (ε : ℝ) : parSel1 ε = ⟨ε, ε⁻¹, ε⁻¹⟩ := rfl

@[simp, grind =] theorem parSel1_η (ε : ℝ) : (parSel1 ε).η = ε := rfl
@[simp, grind =] theorem parSel1_α (ε : ℝ) : (parSel1 ε).α = ε⁻¹ := rfl
@[simp, grind =] theorem parSel1_β (ε : ℝ) : (parSel1 ε).β = ε⁻¹ := rfl

/-- Positivity of `(parSel1 ε).η` for `0 < ε`. -/
theorem parSel1_η_pos {ε : ℝ} (hε : 0 < ε) : 0 < (parSel1 ε).η := hε

/-- Positivity of `(parSel1 ε).α` for `0 < ε`. -/
theorem parSel1_α_pos {ε : ℝ} (hε : 0 < ε) : 0 < (parSel1 ε).α := inv_pos.mpr hε

/-- Positivity of `(parSel1 ε).β` for `0 < ε`. -/
theorem parSel1_β_pos {ε : ℝ} (hε : 0 < ε) : 0 < (parSel1 ε).β := inv_pos.mpr hε

/-- Parameter Selection 2: `η = L / √(T * (D ^ 2 + 2 * δ))`, `α = L * √T / D`,
`β = √T / (G * D)`. -/
noncomputable def parSel2 (L G D δ : ℝ) (T : ℕ) : PFFCParams :=
  ⟨L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ)),
   L * Real.sqrt (T : ℝ) / D,
   Real.sqrt (T : ℝ) / (G * D)⟩

/-- Definitional unfolding of `parSel2`. -/
theorem parSel2_def (L G D δ : ℝ) (T : ℕ) :
    parSel2 L G D δ T =
      ⟨L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ)),
       L * Real.sqrt (T : ℝ) / D,
       Real.sqrt (T : ℝ) / (G * D)⟩ := rfl

@[simp, grind =] theorem parSel2_η (L G D δ : ℝ) (T : ℕ) :
    (parSel2 L G D δ T).η = L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ)) := rfl

@[simp, grind =] theorem parSel2_α (L G D δ : ℝ) (T : ℕ) :
    (parSel2 L G D δ T).α = L * Real.sqrt (T : ℝ) / D := rfl

@[simp, grind =] theorem parSel2_β (L G D δ : ℝ) (T : ℕ) :
    (parSel2 L G D δ T).β = Real.sqrt (T : ℝ) / (G * D) := rfl

/-- Positivity of `(parSel2 L G D δ T).η` when `0 < L`, `0 < D`, `0 ≤ δ`, and `1 ≤ T`. -/
theorem parSel2_η_pos {L G D δ : ℝ} {T : ℕ}
    (hL : 0 < L) (hD : 0 < D) (hδ : 0 ≤ δ) (hT : 1 ≤ T) :
    0 < (parSel2 L G D δ T).η := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  exact div_pos hL (Real.sqrt_pos.mpr (mul_pos hTpos (by positivity)))

/-- Positivity of `(parSel2 L G D δ T).α` when `0 < L`, `0 < D`, and `1 ≤ T`. -/
theorem parSel2_α_pos {L G D δ : ℝ} {T : ℕ}
    (hL : 0 < L) (hD : 0 < D) (hT : 1 ≤ T) :
    0 < (parSel2 L G D δ T).α := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  exact div_pos (mul_pos hL (Real.sqrt_pos.mpr hTpos)) hD

/-- Positivity of `(parSel2 L G D δ T).β` when `0 < G`, `0 < D`, and `1 ≤ T`. -/
theorem parSel2_β_pos {L G D δ : ℝ} {T : ℕ}
    (hG : 0 < G) (hD : 0 < D) (hT : 1 ≤ T) :
    0 < (parSel2 L G D δ T).β := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  exact div_pos (Real.sqrt_pos.mpr hTpos) (mul_pos hG hD)

end ParameterSelections

/-! ### Variational equivalence of the projection step -/

section ProjectionEquivalence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}

/-- Exact completing-the-square difference identity relating `pffcSubproblemObj` to the squared
distance from `pffcPreProj`. -/
theorem pffcSubproblemObj_sub_eq (h : Fin m → V → ℝ) {η α β G : ℝ}
    (hω : α + 2 * G ^ 2 * β + η ≠ 0) (Q xNext y s : V) (W : Fin m → ℝ) (g : Fin m → V)
    (z₁ z₂ : V) :
    pffcSubproblemObj h η α β G Q xNext y s W g z₁ -
        pffcSubproblemObj h η α β G Q xNext y s W g z₂ =
      ((α + 2 * G ^ 2 * β + η) / 2) *
        (‖z₁ - pffcPreProj h η α β G Q xNext y s W g‖ ^ 2 -
          ‖z₂ - pffcPreProj h η α β G Q xNext y s W g‖ ^ 2) := by
  set ω := α + 2 * G ^ 2 * β + η
  set c := α + 2 * G ^ 2 * β
  set p := pffcStepDir h η β Q y s W g
  set yTilde := pffcPreProj h η α β G Q xNext y s W g
  have hyTilde : ω • yTilde = c • y + η • xNext - p := by
    simp only [yTilde, pffcPreProj_def, ω, c, p]
    rw [smul_smul, mul_inv_cancel₀ hω, one_smul]
  have hp_inner : ∀ z : V,
      ⟪p, z⟫_ℝ = η * ⟪Q, z⟫_ℝ + ⟪s, z⟫_ℝ + β * ∑ i : Fin m, (W i + h i y) * ⟪g i, z⟫_ℝ := by
    intro z
    simp only [p, pffcStepDir_def, inner_add_left, real_inner_smul_left, sum_inner]
  have hlin_sum : ∀ z : V,
      ∑ i : Fin m, (W i + h i y) * constraintLinearization h y g i z =
        ∑ i : Fin m, (W i + h i y) * h i y +
          (∑ i : Fin m, (W i + h i y) * ⟪g i, z⟫_ℝ -
            ∑ i : Fin m, (W i + h i y) * ⟪g i, y⟫_ℝ) := by
    intro z
    simp only [constraintLinearization_def, inner_sub_right, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hquad : ∀ z : V,
      (ω / 2) * ‖z - yTilde‖ ^ 2 =
        (ω / 2) * ‖z‖ ^ 2 - ⟪c • y + η • xNext - p, z⟫_ℝ + (ω / 2) * ‖yTilde‖ ^ 2 := by
    intro z
    rw [norm_sub_sq_real z yTilde]
    have hsmul : ω * ⟪z, yTilde⟫_ℝ = ⟪c • y + η • xNext - p, z⟫_ℝ := by
      rw [real_inner_comm yTilde z, ← real_inner_smul_left, hyTilde]
    linarith
  have hexp : ∀ z : V,
      pffcSubproblemObj h η α β G Q xNext y s W g z - (ω / 2) * ‖z - yTilde‖ ^ 2 =
        -η * ⟪Q, xNext⟫_ℝ - ⟪s, y⟫_ℝ +
          β * (∑ i : Fin m, (W i + h i y) * h i y - ∑ i : Fin m, (W i + h i y) * ⟪g i, y⟫_ℝ) +
          (η / 2) * ‖xNext‖ ^ 2 + (c / 2) * ‖y‖ ^ 2 - (ω / 2) * ‖yTilde‖ ^ 2 := by
    intro z
    rw [pffcSubproblemObj_def, hlin_sum z, hquad z,
      norm_sub_sq_real z xNext, norm_sub_sq_real z y,
      inner_sub_right Q z xNext, inner_sub_right s z y,
      inner_sub_left (c • y + η • xNext) p z, inner_add_left (c • y) (η • xNext) z,
      real_inner_smul_left, real_inner_smul_left,
      real_inner_comm z xNext, real_inner_comm z y, hp_inner z]
    have hωc : ω = c + η := rfl
    rw [hωc]
    ring
  linarith [hexp z₁, hexp z₂]

/-- Equivalence of the Algorithm 1 projection step and the variational subproblem: when
`0 < α + 2 * G ^ 2 * β + η` and `Y` is nonempty, complete, and convex, `z ∈ Y` minimizes
`pffcSubproblemObj` over `Y` if and only if `z` equals `hilbertProjection Y ... (pffcPreProj ...)`.
-/
theorem isMinOn_pffcSubproblemObj_iff_eq_hilbertProjection
    {Y : Set V} (hY_ne : Y.Nonempty) (hY_comp : IsComplete Y) (hY_conv : Convex ℝ Y)
    {h : Fin m → V → ℝ} {η α β G : ℝ} (hω : 0 < α + 2 * G ^ 2 * β + η)
    (Q xNext y s : V) (W : Fin m → ℝ) (g : Fin m → V) {z : V} :
    (z ∈ Y ∧ IsMinOn (pffcSubproblemObj h η α β G Q xNext y s W g) Y z) ↔
      z = GameTheory.hilbertProjection Y hY_ne hY_comp hY_conv
            (pffcPreProj h η α β G Q xNext y s W g) := by
  set yTilde := pffcPreProj h η α β G Q xNext y s W g
  set p := GameTheory.hilbertProjection Y hY_ne hY_comp hY_conv yTilde
  have hωpos : 0 < (α + 2 * G ^ 2 * β + η) / 2 := half_pos hω
  have hsub_le : ∀ w₁ w₂ : V,
      pffcSubproblemObj h η α β G Q xNext y s W g w₁ ≤
        pffcSubproblemObj h η α β G Q xNext y s W g w₂ ↔
      ‖w₁ - yTilde‖ ^ 2 ≤ ‖w₂ - yTilde‖ ^ 2 := by
    intro w₁ w₂
    have hdiff := pffcSubproblemObj_sub_eq h hω.ne' Q xNext y s W g w₁ w₂
    constructor <;> intro hle <;> nlinarith
  have hproj_min : ∀ w ∈ Y, ‖p - yTilde‖ ^ 2 ≤ ‖w - yTilde‖ ^ 2 := by
    intro w hw
    have hob := GameTheory.inner_hilbertProjection_le_zero hY_ne hY_comp hY_conv yTilde hw
    have hsplit : w - yTilde = (w - p) + (p - yTilde) := by abel
    rw [hsplit, norm_add_sq_real]
    have hcomm : ⟪w - p, p - yTilde⟫_ℝ = -⟪yTilde - p, w - p⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left]; congr 1; abel
    nlinarith [sq_nonneg ‖w - p‖]
  constructor
  · rintro ⟨hzY, hzmin⟩
    have hle : ‖z - yTilde‖ ^ 2 ≤ ‖p - yTilde‖ ^ 2 :=
      (hsub_le z p).mp (hzmin (GameTheory.hilbertProjection_mem Y hY_ne hY_comp hY_conv yTilde))
    have hob := GameTheory.inner_hilbertProjection_le_zero hY_ne hY_comp hY_conv yTilde hzY
    have hsplit : z - yTilde = (z - p) + (p - yTilde) := by abel
    rw [hsplit, norm_add_sq_real] at hle
    have hcomm : ⟪z - p, p - yTilde⟫_ℝ = -⟪yTilde - p, z - p⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left]; congr 1; abel
    have hzp0 : ‖z - p‖ = 0 := by nlinarith [sq_nonneg ‖z - p‖, norm_nonneg (z - p)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzp0)
  · rintro rfl
    exact ⟨GameTheory.hilbertProjection_mem Y hY_ne hY_comp hY_conv yTilde,
      fun w hw ↦ (hsub_le p w).mpr (hproj_min w hw)⟩

/-- Strong-convexity pushback inequality for the Algorithm 1 projection iterate:
for `0 ≤ η`, `0 < α + 2 * G ^ 2 * β + η`, and every `z ∈ Y`, `pffcSubproblemObj ... yNext`
is bounded by `pffcSubproblemObj ... z - ((α + 2 * G ^ 2 * β) / 2) * ‖z - yNext‖ ^ 2`. -/
theorem pffcSubproblemObj_hilbertProjection_le
    {Y : Set V} (hY_ne : Y.Nonempty) (hY_comp : IsComplete Y) (hY_conv : Convex ℝ Y)
    {h : Fin m → V → ℝ} {η α β G : ℝ} (hη : 0 ≤ η) (hω : 0 < α + 2 * G ^ 2 * β + η)
    (Q xNext y s : V) (W : Fin m → ℝ) (g : Fin m → V) {z : V} (hz : z ∈ Y) :
    pffcSubproblemObj h η α β G Q xNext y s W g
        (GameTheory.hilbertProjection Y hY_ne hY_comp hY_conv
          (pffcPreProj h η α β G Q xNext y s W g)) ≤
      pffcSubproblemObj h η α β G Q xNext y s W g z -
        ((α + 2 * G ^ 2 * β) / 2) *
          ‖z - GameTheory.hilbertProjection Y hY_ne hY_comp hY_conv
            (pffcPreProj h η α β G Q xNext y s W g)‖ ^ 2 := by
  set yTilde := pffcPreProj h η α β G Q xNext y s W g
  set p := GameTheory.hilbertProjection Y hY_ne hY_comp hY_conv yTilde
  have hdiff := pffcSubproblemObj_sub_eq h hω.ne' Q xNext y s W g p z
  have hob := GameTheory.inner_hilbertProjection_le_zero hY_ne hY_comp hY_conv yTilde hz
  have hsplit : z - yTilde = (z - p) + (p - yTilde) := by abel
  have hdist : ‖p - yTilde‖ ^ 2 - ‖z - yTilde‖ ^ 2 ≤ -‖z - p‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
    have hcomm : ⟪z - p, p - yTilde⟫_ℝ = -⟪yTilde - p, z - p⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left]; congr 1; abel
    linarith
  have hstep : pffcSubproblemObj h η α β G Q xNext y s W g p -
      pffcSubproblemObj h η α β G Q xNext y s W g z ≤
      -((α + 2 * G ^ 2 * β + η) / 2) * ‖z - p‖ ^ 2 := by
    rw [hdiff]; nlinarith [half_pos hω]
  nlinarith [sq_nonneg ‖z - p‖]

end ProjectionEquivalence

/-! ### Deterministic queue identities, dual drift, and constraint-violation bound -/

section DeterministicAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}

/-- Squared-norm identity for `QNext = Q + yNext - xNext`:
`⟪Q, yNext - xNext⟫_ℝ + (1 / 2) * ‖yNext - xNext‖ ^ 2 = (1 / 2) * ‖QNext‖ ^ 2 - (1 / 2) * ‖Q‖ ^ 2`.
-/
theorem inner_Q_add_half_norm_sq {Q QNext xNext yNext : V} (hQ : QNext = Q + yNext - xNext) :
    ⟪Q, yNext - xNext⟫_ℝ + (1 / 2) * ‖yNext - xNext‖ ^ 2 =
      (1 / 2) * ‖QNext‖ ^ 2 - (1 / 2) * ‖Q‖ ^ 2 := by
  have h : QNext = Q + (yNext - xNext) := by rw [hQ, add_sub_assoc]
  rw [h, norm_add_sq_real]
  ring

end DeterministicAnalysis

section QueueTelescoping

variable {V : Type*} [AddCommGroup V]

/-- Telescoping expression `Q (T - 1) = ∑ t ∈ Finset.range T, (y t - x t)` for `1 ≤ T`. -/
theorem Q_eq_sum_sub {x y Q : ℕ → V} {T : ℕ} (hT : 1 ≤ T) (hQ0 : Q 0 = 0) (hy0 : y 0 = x 0)
    (hQstep : ∀ t < T - 1, Q (t + 1) = Q t + y (t + 1) - x (t + 1)) :
    Q (T - 1) = ∑ t ∈ Finset.range T, (y t - x t) := by
  have haux : ∀ n ≤ T - 1, Q n = ∑ t ∈ Finset.range (n + 1), (y t - x t) := by
    intro n
    induction n with
    | zero => intro _; simp [hQ0, hy0]
    | succ k ih =>
      intro hk
      rw [hQstep k (by omega), ih (by omega), add_sub_assoc]
      exact (Finset.sum_range_succ (fun t ↦ y t - x t) (k + 1)).symm
  have h := haux (T - 1) le_rfl
  rwa [Nat.sub_add_cancel hT] at h

end QueueTelescoping

section DualAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}

/-- Cesàro identity `Q (T - 1) = (T : ℝ) • (pffcAvg y T - pffcAvg x T)` for `1 ≤ T`. -/
theorem Q_eq_card_smul_avg_sub {x y Q : ℕ → V} {T : ℕ} (hT : 1 ≤ T) (hQ0 : Q 0 = 0)
    (hy0 : y 0 = x 0) (hQstep : ∀ t < T - 1, Q (t + 1) = Q t + y (t + 1) - x (t + 1)) :
    Q (T - 1) = (T : ℝ) • (pffcAvg y T - pffcAvg x T) := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Q_eq_sum_sub hT hQ0 hy0 hQstep, pffcAvg_sub, smul_smul, mul_inv_cancel₀ hTne, one_smul]

/-- Lower bound `max 0 (-h i (y t)) ≤ W t i` along the dual queue update. -/
theorem posPart_neg_h_le_W {h : Fin m → V → ℝ} {y : ℕ → V} {W : ℕ → Fin m → ℝ}
    {g : ℕ → Fin m → V} {t : ℕ} {i : Fin m}
    (hW0 : W 0 i = max 0 (-h i (y 0)))
    (hWstep : ∀ k < t, W (k + 1) i = pffcDualUpdate h (y k) (y (k + 1)) (W k) (g k) i) :
    max 0 (-h i (y t)) ≤ W t i := by
  cases t with
  | zero => exact hW0.ge
  | succ k =>
    rw [hWstep k (Nat.lt_succ_self k)]
    exact posPart_neg_h_le_pffcDualUpdate h (y k) (y (k + 1)) (W k) (g k) i

/-- Entrywise nonnegativity `0 ≤ W t i` along the dual queue update. -/
theorem W_nonneg {h : Fin m → V → ℝ} {y : ℕ → V} {W : ℕ → Fin m → ℝ}
    {g : ℕ → Fin m → V} {t : ℕ} {i : Fin m}
    (hW0 : W 0 i = max 0 (-h i (y 0)))
    (hWstep : ∀ k < t, W (k + 1) i = pffcDualUpdate h (y k) (y (k + 1)) (W k) (g k) i) :
    0 ≤ W t i :=
  le_trans (le_max_left _ _) (posPart_neg_h_le_W hW0 hWstep)

/-- Entrywise nonnegativity `0 ≤ W t i + h i (y t)` along the dual queue update. -/
theorem W_add_h_nonneg {h : Fin m → V → ℝ} {y : ℕ → V} {W : ℕ → Fin m → ℝ}
    {g : ℕ → Fin m → V} {t : ℕ} {i : Fin m}
    (hW0 : W 0 i = max 0 (-h i (y 0)))
    (hWstep : ∀ k < t, W (k + 1) i = pffcDualUpdate h (y k) (y (k + 1)) (W k) (g k) i) :
    0 ≤ W t i + h i (y t) := by
  have h1 : -h i (y t) ≤ W t i :=
    le_trans (le_max_right _ _) (posPart_neg_h_le_W hW0 hWstep)
  linarith

/-- Euclidean norm dominance `‖[-h(y_t)]_+‖ ≤ ‖W_t‖` along the dual queue update. -/
theorem norm_vecPosPart_neg_h_le_W {h : Fin m → V → ℝ} {y : ℕ → V} {W : ℕ → Fin m → ℝ}
    {g : ℕ → Fin m → V} {t : ℕ}
    (hW0 : ∀ i, W 0 i = max 0 (-h i (y 0)))
    (hWstep : ∀ k < t, ∀ i, W (k + 1) i = pffcDualUpdate h (y k) (y (k + 1)) (W k) (g k) i) :
    ‖vecPosPart (fun i ↦ -h i (y t))‖ ≤ ‖WithLp.toLp 2 (W t)‖ := by
  rw [vecPosPart_def]
  exact norm_toLp_two_le_of_nonneg_le (fun _ ↦ le_max_left _ _)
    (fun i ↦ posPart_neg_h_le_W (hW0 i) (fun k hk ↦ hWstep k hk i))

/-- One-step quadratic drift inequality for the dual virtual queue `W` under
`∑ i, ‖g i‖ ^ 2 ≤ G ^ 2`. -/
theorem pffc_dual_drift {h : Fin m → V → ℝ} {y yNext : V} {W : Fin m → ℝ}
    {g : Fin m → V} {G : ℝ} (hg : ∑ i : Fin m, ‖g i‖ ^ 2 ≤ G ^ 2) :
    (1 / 2) * ‖WithLp.toLp 2 (pffcDualUpdate h y yNext W g)‖ ^ 2 -
        (1 / 2) * ‖WithLp.toLp 2 W‖ ^ 2 -
        (1 / 2) * ‖vecPosPart (fun i ↦ -h i yNext)‖ ^ 2 +
        (1 / 2) * ‖vecEval h y‖ ^ 2 ≤
      ∑ i : Fin m, (W i + h i y) * constraintLinearization h y g i yNext +
        (G ^ 2 / 2) * ‖yNext - y‖ ^ 2 := by
  have hcoord : ∀ i : Fin m,
      (pffcDualUpdate h y yNext W g i) ^ 2 / 2 ≤
        (W i) ^ 2 / 2 + (W i + h i y) * constraintLinearization h y g i yNext +
          (‖g i‖ ^ 2 / 2) * ‖yNext - y‖ ^ 2 + (max 0 (-h i yNext)) ^ 2 / 2 -
          (h i y) ^ 2 / 2 := by
    intro i
    set l := constraintLinearization h y g i yNext
    have hmax_sq : ∀ a b : ℝ, (max a b) ^ 2 ≤ a ^ 2 + b ^ 2 := fun a b ↦ by
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab]; linarith [sq_nonneg a]
      · rw [max_eq_left hab]; linarith [sq_nonneg b]
    have hstep1 : (pffcDualUpdate h y yNext W g i) ^ 2 ≤
        (W i + l) ^ 2 + (max 0 (-h i yNext)) ^ 2 :=
      hmax_sq (W i + l) (max 0 (-h i yNext))
    have hcs : ⟪g i, yNext - y⟫_ℝ ^ 2 ≤ ‖g i‖ ^ 2 * ‖yNext - y‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (g i) (yNext - y)) 2
      rwa [sq_abs, mul_pow] at h2
    have hsq_id : (W i + l) ^ 2 / 2 = (W i) ^ 2 / 2 + (W i + h i y) * l +
        ⟪g i, yNext - y⟫_ℝ ^ 2 / 2 - (h i y) ^ 2 / 2 := by
      have hl : l = h i y + ⟪g i, yNext - y⟫_ℝ := rfl
      rw [hl]; ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_mul] at hsum
  have hg_mul : (∑ i : Fin m, ‖g i‖ ^ 2) / 2 * ‖yNext - y‖ ^ 2 ≤
      (G ^ 2 / 2) * ‖yNext - y‖ ^ 2 := by
    nlinarith [sq_nonneg ‖yNext - y‖]
  rw [norm_sq_toLp_two, norm_sq_toLp_two, norm_sq_vecPosPart, norm_sq_vecEval]
  linarith

/-- Per-coordinate telescoping bound on cumulative constraint values:
`∑ t < T - 1, h i (y t) ≤ W (T - 1) i + ∑ t < T - 1, ‖g t i‖ * ‖y (t + 1) - y t‖`. -/
theorem sum_h_le_W_add_sum_norm {h : Fin m → V → ℝ} {y : ℕ → V} {W : ℕ → Fin m → ℝ}
    {g : ℕ → Fin m → V} {T : ℕ} {i : Fin m}
    (hW0 : 0 ≤ W 0 i)
    (hWstep : ∀ t < T - 1, W (t + 1) i = pffcDualUpdate h (y t) (y (t + 1)) (W t) (g t) i) :
    ∑ t ∈ Finset.range (T - 1), h i (y t) ≤
      W (T - 1) i + ∑ t ∈ Finset.range (T - 1), ‖g t i‖ * ‖y (t + 1) - y t‖ := by
  have hstep : ∀ t ∈ Finset.range (T - 1),
      h i (y t) ≤ (W (t + 1) i - W t i) + ‖g t i‖ * ‖y (t + 1) - y t‖ := by
    intro t ht
    have hle := le_pffcDualUpdate_left h (y t) (y (t + 1)) (W t) (g t) i
    rw [← hWstep t (Finset.mem_range.mp ht), constraintLinearization_def] at hle
    have hcs : -⟪g t i, y (t + 1) - y t⟫_ℝ ≤ ‖g t i‖ * ‖y (t + 1) - y t‖ :=
      le_trans (neg_le_abs _) (abs_real_inner_le_norm (g t i) (y (t + 1) - y t))
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun t ↦ W t i)] at hsum
  linarith

/-- Sample-path constraint-violation bound for `pffcAvg x T`:
for `1 ≤ T`, `0 ≤ G`, convex `Y` with `X ⊆ Y`, convex constraints `h i` on `Y`, and
`G`-Lipschitz `vecEval h` on `Y`,
`‖[h(pffcAvg x T)]_+‖ ≤ (‖W (T - 1)‖ + ‖[h(y (T - 1))]_+‖) / T
+ (G / T) * ∑ t < T - 1, ‖y (t + 1) - y t‖ + G * ‖pffcAvg y T - pffcAvg x T‖`. -/
theorem norm_posPart_h_avg_le {X Y : Set V} {h : Fin m → V → ℝ} {x y : ℕ → V}
    {W : ℕ → Fin m → ℝ} {g : ℕ → Fin m → V} {G : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hG : 0 ≤ G) (hXY : X ⊆ Y) (hY : Convex ℝ Y)
    (hh_conv : ∀ i : Fin m, ConvexOn ℝ Y (h i))
    (hh_lip : ∀ u ∈ Y, ∀ v ∈ Y, ‖vecEval h u - vecEval h v‖ ≤ G * ‖u - v‖)
    (hx_mem : ∀ t < T, x t ∈ X) (hy_mem : ∀ t < T, y t ∈ Y)
    (hW0 : ∀ i, 0 ≤ W 0 i) (hWT : ∀ i, 0 ≤ W (T - 1) i)
    (hWstep : ∀ t < T - 1, ∀ i, W (t + 1) i = pffcDualUpdate h (y t) (y (t + 1)) (W t) (g t) i)
    (hg : ∀ t < T - 1, ∑ i : Fin m, ‖g t i‖ ^ 2 ≤ G ^ 2) :
    ‖vecPosPart (fun i ↦ h i (pffcAvg x T))‖ ≤
      (‖WithLp.toLp 2 (W (T - 1))‖ + ‖vecPosPart (fun i ↦ h i (y (T - 1)))‖) / (T : ℝ) +
        (G / (T : ℝ)) * ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ +
        G * ‖pffcAvg y T - pffcAvg x T‖ := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hTinv : (0 : ℝ) ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr hTpos.le
  set b₁ : EuclideanSpace ℝ (Fin m) := (T : ℝ)⁻¹ • WithLp.toLp 2 (W (T - 1))
  set b₂ : EuclideanSpace ℝ (Fin m) := (T : ℝ)⁻¹ • vecPosPart (fun i ↦ h i (y (T - 1)))
  set b₃ : EuclideanSpace ℝ (Fin m) :=
    (T : ℝ)⁻¹ • ∑ t ∈ Finset.range (T - 1),
      ‖y (t + 1) - y t‖ • WithLp.toLp 2 (fun i : Fin m ↦ ‖g t i‖)
  set b₄ : EuclideanSpace ℝ (Fin m) :=
    vecPosPart (fun i ↦ h i (pffcAvg x T) - h i (pffcAvg y T))
  have hb_eval : ∀ i : Fin m, (b₁ + b₂ + b₃ + b₄) i =
      (T : ℝ)⁻¹ * W (T - 1) i + (T : ℝ)⁻¹ * max 0 (h i (y (T - 1))) +
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ * ‖g t i‖ +
        max 0 (h i (pffcAvg x T) - h i (pffcAvg y T)) := fun i ↦ by
    simp [b₁, b₂, b₃, b₄, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hcoord : ∀ i : Fin m, max 0 (h i (pffcAvg x T)) ≤ (b₁ + b₂ + b₃ + b₄) i := by
    intro i
    have htele := sum_h_le_W_add_sum_norm (hW0 i) (fun t ht ↦ hWstep t ht i)
    have hsplit : ∑ t ∈ Finset.range T, h i (y t) =
        (∑ t ∈ Finset.range (T - 1), h i (y t)) + h i (y (T - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hT, Finset.sum_range_succ]
    have hjensen := convexOn_pffcAvg_le (hh_conv i) hT hy_mem
    have hval : h i (pffcAvg x T) ≤ (b₁ + b₂ + b₃ + b₄) i := by
      rw [hb_eval i]
      have hcomm : ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ * ‖g t i‖ =
          ∑ t ∈ Finset.range (T - 1), ‖g t i‖ * ‖y (t + 1) - y t‖ :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]
      have hmul : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, h i (y t) ≤
          (T : ℝ)⁻¹ * (W (T - 1) i + max 0 (h i (y (T - 1))) +
            ∑ t ∈ Finset.range (T - 1), ‖g t i‖ * ‖y (t + 1) - y t‖) :=
        mul_le_mul_of_nonneg_left (by linarith [le_max_right 0 (h i (y (T - 1)))]) hTinv
      linarith [le_max_right 0 (h i (pffcAvg x T) - h i (pffcAvg y T))]
    have hnonneg : 0 ≤ (b₁ + b₂ + b₃ + b₄) i := by
      rw [hb_eval i]
      have h1 : 0 ≤ (T : ℝ)⁻¹ * W (T - 1) i := mul_nonneg hTinv (hWT i)
      have h2 : 0 ≤ (T : ℝ)⁻¹ * max 0 (h i (y (T - 1))) := mul_nonneg hTinv (le_max_left _ _)
      have h3 : 0 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ * ‖g t i‖ :=
        mul_nonneg hTinv (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      linarith [le_max_left 0 (h i (pffcAvg x T) - h i (pffcAvg y T))]
    exact max_le hnonneg hval
  have hnorm_le : ‖vecPosPart (fun i ↦ h i (pffcAvg x T))‖ ≤ ‖b₁ + b₂ + b₃ + b₄‖ := by
    have haux := norm_toLp_two_le_of_nonneg_le
      (a := fun i ↦ max 0 (h i (pffcAvg x T))) (b := fun i ↦ (b₁ + b₂ + b₃ + b₄) i)
      (fun _ ↦ le_max_left _ _) hcoord
    have hb_eq : WithLp.toLp 2 (fun i ↦ (b₁ + b₂ + b₃ + b₄) i) = b₁ + b₂ + b₃ + b₄ := by
      ext i; rfl
    rwa [← vecPosPart_def, hb_eq] at haux
  have htri : ‖b₁ + b₂ + b₃ + b₄‖ ≤ ‖b₁‖ + ‖b₂‖ + ‖b₃‖ + ‖b₄‖ := by
    calc ‖b₁ + b₂ + b₃ + b₄‖ ≤ ‖b₁ + b₂ + b₃‖ + ‖b₄‖ := norm_add_le _ _
      _ ≤ ‖b₁ + b₂‖ + ‖b₃‖ + ‖b₄‖ := by linarith [norm_add_le (b₁ + b₂) b₃]
      _ ≤ ‖b₁‖ + ‖b₂‖ + ‖b₃‖ + ‖b₄‖ := by linarith [norm_add_le b₁ b₂]
  have hb₁ : ‖b₁‖ = ‖WithLp.toLp 2 (W (T - 1))‖ / (T : ℝ) := by
    simp only [b₁, norm_smul, Real.norm_eq_abs, abs_of_nonneg hTinv, div_eq_inv_mul]
  have hb₂ : ‖b₂‖ = ‖vecPosPart (fun i ↦ h i (y (T - 1)))‖ / (T : ℝ) := by
    simp only [b₂, norm_smul, Real.norm_eq_abs, abs_of_nonneg hTinv, div_eq_inv_mul]
  have hb₃ : ‖b₃‖ ≤ (G / (T : ℝ)) * ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ := by
    rw [show ‖b₃‖ = (T : ℝ)⁻¹ * ‖∑ t ∈ Finset.range (T - 1),
        ‖y (t + 1) - y t‖ • WithLp.toLp 2 (fun i : Fin m ↦ ‖g t i‖)‖ by
      simp only [b₃, norm_smul, Real.norm_eq_abs, abs_of_nonneg hTinv]]
    have hsum_norm : ‖∑ t ∈ Finset.range (T - 1),
        ‖y (t + 1) - y t‖ • WithLp.toLp 2 (fun i : Fin m ↦ ‖g t i‖)‖ ≤
        G * ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ := by
      calc ‖∑ t ∈ Finset.range (T - 1),
              ‖y (t + 1) - y t‖ • WithLp.toLp 2 (fun i : Fin m ↦ ‖g t i‖)‖
          ≤ ∑ t ∈ Finset.range (T - 1),
              ‖‖y (t + 1) - y t‖ • WithLp.toLp 2 (fun i : Fin m ↦ ‖g t i‖)‖ := norm_sum_le _ _
        _ ≤ ∑ t ∈ Finset.range (T - 1), G * ‖y (t + 1) - y t‖ := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have hgn : ‖WithLp.toLp 2 (fun i : Fin m ↦ ‖g t i‖)‖ ≤ G := by
            have hsq : ‖WithLp.toLp 2 (fun i : Fin m ↦ ‖g t i‖)‖ ^ 2 ≤ G ^ 2 := by
              rw [norm_sq_toLp_two]; exact hg t (Finset.mem_range.mp ht)
            nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin m ↦ ‖g t i‖))]
          rw [mul_comm G]
          exact mul_le_mul_of_nonneg_left hgn (norm_nonneg _)
        _ = G * ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ := (Finset.mul_sum _ _ _).symm
    calc (T : ℝ)⁻¹ * ‖∑ t ∈ Finset.range (T - 1),
            ‖y (t + 1) - y t‖ • WithLp.toLp 2 (fun i : Fin m ↦ ‖g t i‖)‖
        ≤ (T : ℝ)⁻¹ * (G * ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖) :=
          mul_le_mul_of_nonneg_left hsum_norm hTinv
      _ = (G / (T : ℝ)) * ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ := by ring
  have hb₄ : ‖b₄‖ ≤ G * ‖pffcAvg y T - pffcAvg x T‖ := by
    have hpos : ‖b₄‖ ≤ ‖vecEval h (pffcAvg x T) - vecEval h (pffcAvg y T)‖ := by
      have h1 := norm_vecPosPart_le (fun i ↦ h i (pffcAvg x T) - h i (pffcAvg y T))
      have heq : WithLp.toLp 2 (fun i ↦ h i (pffcAvg x T) - h i (pffcAvg y T)) =
          vecEval h (pffcAvg x T) - vecEval h (pffcAvg y T) := by ext i; simp [vecEval_apply]
      rwa [heq] at h1
    have hlip := hh_lip (pffcAvg x T) (pffcAvg_mem_convex hY hT (fun t ht ↦ hXY (hx_mem t ht)))
      (pffcAvg y T) (pffcAvg_mem_convex hY hT hy_mem)
    rw [norm_sub_rev (pffcAvg x T) (pffcAvg y T)] at hlip
    exact le_trans hpos hlip
  have hadd_div : ‖WithLp.toLp 2 (W (T - 1))‖ / (T : ℝ) +
      ‖vecPosPart (fun i ↦ h i (y (T - 1)))‖ / (T : ℝ) =
      (‖WithLp.toLp 2 (W (T - 1))‖ + ‖vecPosPart (fun i ↦ h i (y (T - 1)))‖) / (T : ℝ) := by ring
  linarith

end DualAnalysis

/-! ### Stochastic conditional-expectation bounds -/

section StochasticHelpers

variable {Ω V : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma integrable_inner_of_memLp_two {X Z : Ω → V}
    (hX : MemLp X 2 P) (hZ : MemLp Z 2 P) :
    Integrable (fun ω ↦ ⟪X ω, Z ω⟫_ℝ) P := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hX.toLp X) (hZ.toLp Z)).congr ?_
  filter_upwards [hX.coeFn_toLp, hZ.coeFn_toLp] with ω hXω hZω
  rw [hXω, hZω]

end StochasticHelpers

section StochasticAnalysis

variable {Ω V : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Iterated-expectation subgradient bound: if `s, y ∈ L²(P)`, `y` is `m`-a.e.-strongly measurable,
`P[s | m] ω ∈ hilbertSubdiff f (y ω)` a.e., and `f ∘ y` is integrable on a probability space, then
`∫ ω, ⟪s ω, xStar - y ω⟫_ℝ ∂P ≤ f xStar - ∫ ω, f (y ω) ∂P`. -/
theorem integral_inner_stochSubgrad_le [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {f : V → ℝ} {s y : Ω → V} {xStar : V}
    (hs : MemLp s 2 P) (hym : AEStronglyMeasurable[m] y P) (hy : MemLp y 2 P)
    (hsub : ∀ᵐ ω ∂P, P[s | m] ω ∈ hilbertSubdiff f (y ω))
    (hfy : Integrable (fun ω ↦ f (y ω)) P) :
    ∫ ω, ⟪s ω, xStar - y ω⟫_ℝ ∂P ≤ f xStar - ∫ ω, f (y ω) ∂P := by
  have hZm : AEStronglyMeasurable[m] (fun ω ↦ xStar - y ω) P :=
    aestronglyMeasurable_const.sub hym
  have hZ : MemLp (fun ω ↦ xStar - y ω) 2 P := (memLp_const xStar).sub hy
  rw [ProbabilityTheory.integral_inner_eq_integral_inner_condExp hm hs hZm hZ]
  have hint_lhs : Integrable (fun ω ↦ ⟪P[s | m] ω, xStar - y ω⟫_ℝ) P :=
    integrable_inner_of_memLp_two (hs.condExp one_le_two) hZ
  have hint_rhs : Integrable (fun ω ↦ f xStar - f (y ω)) P := (integrable_const _).sub hfy
  have hae : (fun ω ↦ ⟪P[s | m] ω, xStar - y ω⟫_ℝ) ≤ᵐ[P] fun ω ↦ f xStar - f (y ω) := by
    filter_upwards [hsub] with ω hω
    linarith [(mem_hilbertSubdiff_iff.mp hω) xStar]
  calc ∫ ω, ⟪P[s | m] ω, xStar - y ω⟫_ℝ ∂P
      ≤ ∫ ω, (f xStar - f (y ω)) ∂P := integral_mono_ae hint_lhs hint_rhs hae
    _ = (∫ _ω, f xStar ∂P) - ∫ ω, f (y ω) ∂P := integral_sub (integrable_const _) hfy
    _ = f xStar - ∫ ω, f (y ω) ∂P := by simp

/-- Single-constraint expected linearized-violation bound at `xStar` with `h i xStar ≤ 0`. -/
theorem integral_W_add_h_mul_linearization_le_zero [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {k : ℕ} {h : Fin k → V → ℝ} {y : Ω → V} {W : Fin k → Ω → ℝ} {g : Fin k → Ω → V}
    {xStar : V} (i : Fin k) (hxStar : h i xStar ≤ 0)
    (hW_nonneg : ∀ᵐ ω ∂P, 0 ≤ W i ω + h i (y ω))
    (hg : MemLp (g i) 2 P)
    (hg_sub : ∀ᵐ ω ∂P, P[g i | m] ω ∈ hilbertSubdiff (h i) (y ω))
    (hZ_meas : AEStronglyMeasurable[m] (fun ω ↦ (W i ω + h i (y ω)) • (xStar - y ω)) P)
    (hZ_lp : MemLp (fun ω ↦ (W i ω + h i (y ω)) • (xStar - y ω)) 2 P)
    (hWh_int : Integrable (fun ω ↦ (W i ω + h i (y ω)) * h i (y ω)) P) :
    ∫ ω, (W i ω + h i (y ω)) *
        constraintLinearization h (y ω) (fun j ↦ g j ω) i xStar ∂P ≤ 0 := by
  have hcond : MemLp (P[g i | m]) 2 P := hg.condExp one_le_two
  have hrewrite : (fun ω ↦ (W i ω + h i (y ω)) *
        constraintLinearization h (y ω) (fun j ↦ g j ω) i xStar) =
      fun ω ↦ (W i ω + h i (y ω)) * h i (y ω) +
        ⟪g i ω, (W i ω + h i (y ω)) • (xStar - y ω)⟫_ℝ := by
    ext ω; simp only [constraintLinearization_def, mul_add, real_inner_smul_right]
  rw [hrewrite, integral_add hWh_int (integrable_inner_of_memLp_two hg hZ_lp),
    ProbabilityTheory.integral_inner_eq_integral_inner_condExp hm hg hZ_meas hZ_lp,
    ← integral_add hWh_int (integrable_inner_of_memLp_two hcond hZ_lp)]
  refine integral_nonpos_of_ae ?_
  filter_upwards [hW_nonneg, hg_sub] with ω hWω hsubω
  have hlin : h i (y ω) + ⟪P[g i | m] ω, xStar - y ω⟫_ℝ ≤ 0 :=
    le_trans ((mem_hilbertSubdiff_iff.mp hsubω) xStar) hxStar
  have heq : (W i ω + h i (y ω)) * h i (y ω) +
      ⟪P[g i | m] ω, (W i ω + h i (y ω)) • (xStar - y ω)⟫_ℝ =
      (W i ω + h i (y ω)) * (h i (y ω) + ⟪P[g i | m] ω, xStar - y ω⟫_ℝ) := by
    rw [real_inner_smul_right]; ring
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos hWω hlin

/-- Summed expected linearized-violation bound at a feasible point `xStar`. -/
theorem integral_sum_W_add_h_mul_linearization_le_zero [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {k : ℕ} {h : Fin k → V → ℝ} {y : Ω → V} {W : Fin k → Ω → ℝ} {g : Fin k → Ω → V}
    {xStar : V} (hxStar : ∀ i, h i xStar ≤ 0)
    (hW_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ W i ω + h i (y ω))
    (hg : ∀ i, MemLp (g i) 2 P)
    (hg_sub : ∀ i, ∀ᵐ ω ∂P, P[g i | m] ω ∈ hilbertSubdiff (h i) (y ω))
    (hZ_meas : ∀ i, AEStronglyMeasurable[m] (fun ω ↦ (W i ω + h i (y ω)) • (xStar - y ω)) P)
    (hZ_lp : ∀ i, MemLp (fun ω ↦ (W i ω + h i (y ω)) • (xStar - y ω)) 2 P)
    (hWh_int : ∀ i, Integrable (fun ω ↦ (W i ω + h i (y ω)) * h i (y ω)) P) :
    ∫ ω, ∑ i : Fin k, (W i ω + h i (y ω)) *
        constraintLinearization h (y ω) (fun j ↦ g j ω) i xStar ∂P ≤ 0 := by
  have hint : ∀ i : Fin k, Integrable (fun ω ↦ (W i ω + h i (y ω)) *
      constraintLinearization h (y ω) (fun j ↦ g j ω) i xStar) P := by
    intro i
    have heq : (fun ω ↦ (W i ω + h i (y ω)) *
          constraintLinearization h (y ω) (fun j ↦ g j ω) i xStar) =
        fun ω ↦ (W i ω + h i (y ω)) * h i (y ω) +
          ⟪g i ω, (W i ω + h i (y ω)) • (xStar - y ω)⟫_ℝ := by
      ext ω; simp only [constraintLinearization_def, mul_add, real_inner_smul_right]
    rw [heq]
    exact (hWh_int i).add (integrable_inner_of_memLp_two (hg i) (hZ_lp i))
  have hsum_int : ∀ (s : Finset (Fin k)),
      Integrable (fun ω ↦ ∑ i ∈ s, (W i ω + h i (y ω)) *
        constraintLinearization h (y ω) (fun j ↦ g j ω) i xStar) P ∧
      ∫ ω, ∑ i ∈ s, (W i ω + h i (y ω)) *
        constraintLinearization h (y ω) (fun j ↦ g j ω) i xStar ∂P =
      ∑ i ∈ s, ∫ ω, (W i ω + h i (y ω)) *
        constraintLinearization h (y ω) (fun j ↦ g j ω) i xStar ∂P := by
    intro s
    classical
    refine Finset.induction_on s ⟨integrable_zero _ _ _, by simp⟩ fun a s ha ih ↦ ?_
    simp only [Finset.sum_insert ha]
    exact ⟨(hint a).add ih.1, by rw [integral_add (hint a) ih.1, ih.2]⟩
  rw [(hsum_int Finset.univ).2]
  exact Finset.sum_nonpos fun i _ ↦
    integral_W_add_h_mul_linearization_le_zero hm i (hxStar i) (hW_nonneg i) (hg i)
      (hg_sub i) (hZ_meas i) (hZ_lp i) (hWh_int i)

end StochasticAnalysis

section StochasticLMO

variable {Ω V : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Expected In-LMO inequality: if `Q, xNext ∈ L²(P)` and
`P[fun ω ↦ ⟪xNext ω, -Q ω⟫_ℝ | m] ≤ᵐ[P] fun ω ↦ ⟪xStar, -Q ω⟫_ℝ + δ`, then
`∫ ω, ⟪Q ω, xStar - xNext ω⟫_ℝ ∂P ≤ δ`. -/
theorem integral_inner_Q_sub_xNext_le [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {Q xNext : Ω → V} {xStar : V} {δ : ℝ}
    (hQ : MemLp Q 2 P) (hxNext : MemLp xNext 2 P)
    (hlmo : P[fun ω ↦ ⟪xNext ω, -Q ω⟫_ℝ | m] ≤ᵐ[P] fun ω ↦ ⟪xStar, -Q ω⟫_ℝ + δ) :
    ∫ ω, ⟪Q ω, xStar - xNext ω⟫_ℝ ∂P ≤ δ := by
  have hint_x : Integrable (fun ω ↦ ⟪xNext ω, -Q ω⟫_ℝ) P :=
    integrable_inner_of_memLp_two hxNext hQ.neg
  have hint_s : Integrable (fun ω ↦ ⟪xStar, -Q ω⟫_ℝ) P :=
    integrable_inner_of_memLp_two (memLp_const xStar) hQ.neg
  have hle : ∫ ω, P[fun ω ↦ ⟪xNext ω, -Q ω⟫_ℝ | m] ω ∂P ≤
      ∫ ω, (⟪xStar, -Q ω⟫_ℝ + δ) ∂P :=
    integral_mono_ae integrable_condExp (hint_s.add (integrable_const δ)) hlmo
  rw [integral_condExp hm, integral_add hint_s (integrable_const δ),
    integral_const, probReal_univ, one_smul] at hle
  have hrewrite : (fun ω ↦ ⟪Q ω, xStar - xNext ω⟫_ℝ) =
      fun ω ↦ ⟪xNext ω, -Q ω⟫_ℝ - ⟪xStar, -Q ω⟫_ℝ := by
    ext ω
    rw [inner_sub_right, inner_neg_right, inner_neg_right,
      real_inner_comm (Q ω) xStar, real_inner_comm (Q ω) (xNext ω)]
    ring
  rw [hrewrite, integral_sub hint_x hint_s]
  linarith

end StochasticLMO

section StochasticSecondMoment

variable {Ω V : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [NormedAddCommGroup V]

/-- Law of iterated expectation for the conditional second-moment bound: if
`P[fun ω ↦ ‖s ω‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ L ^ 2`, then `∫ ω, ‖s ω‖ ^ 2 ∂P ≤ L ^ 2`. -/
theorem integral_norm_sq_le_of_condExp_le [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {s : Ω → V} {L : ℝ}
    (hcond : P[fun ω ↦ ‖s ω‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ L ^ 2) :
    ∫ ω, ‖s ω‖ ^ 2 ∂P ≤ L ^ 2 := by
  have hle : ∫ ω, P[fun ω ↦ ‖s ω‖ ^ 2 | m] ω ∂P ≤ ∫ _ω, L ^ 2 ∂P :=
    integral_mono_ae integrable_condExp (integrable_const (L ^ 2)) hcond
  rw [integral_condExp hm, integral_const, probReal_univ, one_smul] at hle
  exact hle

end StochasticSecondMoment

/-! ### Stochastic trajectory of Algorithm 1 and non-degenerate witness -/

section Trajectory

variable {V : Type*} {k : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- A stochastic trajectory of Algorithm 1 (Nonsmooth PF-FC) on a filtered probability space
`(Ω, m₀, P, ℱ)` for `prob` with parameters `params`, constraint subgradient norm bound `G`,
In-LMO tolerance `δ`, and horizon `T` (0-based indexing). -/
structure PFFCTrajectory (prob : ConstrainedConvexProblem V k) (P : Measure[m₀] Ω)
    (ℱ : MeasureTheory.Filtration ℕ m₀) (params : PFFCParams) (G δ : ℝ) (T : ℕ) where
  /-- Primal LMO iterate sequence `x_t : Ω → V`. -/
  x : ℕ → Ω → V
  /-- Primal projection iterate sequence `y_t : Ω → V`. -/
  y : ℕ → Ω → V
  /-- Consensus virtual queue `Q_t : Ω → V`. -/
  Q : ℕ → Ω → V
  /-- Functional-constraint virtual queue `W_t : Ω → Fin k → ℝ`. -/
  W : ℕ → Ω → Fin k → ℝ
  /-- Objective stochastic subgradient sequence `s_t : Ω → V`. -/
  s : ℕ → Ω → V
  /-- Constraint stochastic subgradient sequence `g_t : Ω → Fin k → V`. -/
  g : ℕ → Ω → Fin k → V
  /-- Nonemptiness of the projection domain `prob.Y`. -/
  Y_nonempty : prob.Y.Nonempty
  /-- Completeness of the projection domain `prob.Y`. -/
  Y_complete : IsComplete prob.Y
  /-- Convexity of the projection domain `prob.Y`. -/
  Y_convex : Convex ℝ prob.Y
  /-- Every iterate `x t ω` for `t < T` lies in `prob.X`. -/
  x_mem : ∀ t < T, ∀ ω, x t ω ∈ prob.X
  /-- Initialization `y_0 = x_0`. -/
  y_zero : ∀ ω, y 0 ω = x 0 ω
  /-- Initialization `Q_0 = 0`. -/
  Q_zero : ∀ ω, Q 0 ω = 0
  /-- Initialization `W_{i,0} = max 0 (-h_i(y_0))`. -/
  W_zero : ∀ ω i, W 0 ω i = max 0 (-prob.h i (y 0 ω))
  /-- Projection update `y_{t+1} = hilbertProjection Y ... (pffcPreProj ...)`. -/
  y_succ : ∀ t < T - 1, ∀ ω,
    y (t + 1) ω = GameTheory.hilbertProjection prob.Y Y_nonempty Y_complete Y_convex
      (pffcPreProj prob.h params.η params.α params.β G (Q t ω) (x (t + 1) ω) (y t ω)
        (s t ω) (W t ω) (g t ω))
  /-- Consensus queue update `Q_{t+1} = Q_t + y_{t+1} - x_{t+1}`. -/
  Q_succ : ∀ t < T - 1, ∀ ω, Q (t + 1) ω = Q t ω + y (t + 1) ω - x (t + 1) ω
  /-- Dual queue update `W_{i,t+1} = pffcDualUpdate ...`. -/
  W_succ : ∀ t < T - 1, ∀ ω i,
    W (t + 1) ω i = pffcDualUpdate prob.h (y t ω) (y (t + 1) ω) (W t ω) (g t ω) i
  /-- Inexact LMO condition for `x_{t+1}` against `-Q_t`. -/
  x_lmo : ∀ t < T - 1, ∀ z ∈ prob.X,
    P[fun ω ↦ ⟪x (t + 1) ω, -Q t ω⟫_ℝ | ℱ t] ≤ᵐ[P] fun ω ↦ ⟪z, -Q t ω⟫_ℝ + δ
  /-- Unbiasedness of the objective stochastic subgradients `s_t`. -/
  s_subgrad : ∀ t < T, ∀ᵐ ω ∂P, P[s t | ℱ t] ω ∈ hilbertSubdiff prob.f (y t ω)
  /-- Unbiasedness of the constraint stochastic subgradients `g_{i,t}`. -/
  g_subgrad : ∀ t < T, ∀ i, ∀ᵐ ω ∂P,
    P[fun ω ↦ g t ω i | ℱ t] ω ∈ hilbertSubdiff (prob.h i) (y t ω)
  /-- Deterministic norm-squared bound `∑ i, ‖g_{i,t}‖ ^ 2 ≤ G ^ 2`. -/
  g_norm_sq_le : ∀ t < T, ∀ ω, ∑ i : Fin k, ‖g t ω i‖ ^ 2 ≤ G ^ 2

namespace PFFCTrajectory

variable {prob : ConstrainedConvexProblem V k} {P : Measure[m₀] Ω}
variable {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ : ℝ} {T : ℕ}

/-- Every projection iterate `traj.y t ω` (`t < T`) lies in `prob.Y` when `prob.X ⊆ prob.Y`. -/
theorem y_mem (traj : PFFCTrajectory prob P ℱ params G δ T) (hXY : prob.X ⊆ prob.Y)
    {t : ℕ} (ht : t < T) (ω : Ω) : traj.y t ω ∈ prob.Y := by
  cases t with
  | zero => rw [traj.y_zero ω]; exact hXY (traj.x_mem 0 ht ω)
  | succ r =>
    rw [traj.y_succ r (by omega) ω]
    exact GameTheory.hilbertProjection_mem prob.Y traj.Y_nonempty traj.Y_complete traj.Y_convex _

/-- Sample-path entrywise nonnegativity `0 ≤ traj.W t ω i` for `t < T`. -/
theorem W_nonneg (traj : PFFCTrajectory prob P ℱ params G δ T)
    {t : ℕ} (ht : t < T) (ω : Ω) (i : Fin k) : 0 ≤ traj.W t ω i :=
  Papers.arxiv_2311_11180.W_nonneg (y := fun r ↦ traj.y r ω) (W := fun r ↦ traj.W r ω)
    (g := fun r ↦ traj.g r ω) (traj.W_zero ω i)
    (fun r hr ↦ traj.W_succ r (by omega) ω i)

/-- Sample-path nonnegativity `0 ≤ traj.W t ω i + prob.h i (traj.y t ω)` for `t < T`. -/
theorem W_add_h_nonneg (traj : PFFCTrajectory prob P ℱ params G δ T)
    {t : ℕ} (ht : t < T) (ω : Ω) (i : Fin k) :
    0 ≤ traj.W t ω i + prob.h i (traj.y t ω) :=
  Papers.arxiv_2311_11180.W_add_h_nonneg (y := fun r ↦ traj.y r ω) (W := fun r ↦ traj.W r ω)
    (g := fun r ↦ traj.g r ω) (traj.W_zero ω i)
    (fun r hr ↦ traj.W_succ r (by omega) ω i)

/-- Sample-path consensus queue sum identity `traj.Q (T - 1) ω = ∑ t < T, (y t ω - x t ω)`. -/
theorem Q_final_eq_sum_sub (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hT : 1 ≤ T) (ω : Ω) :
    traj.Q (T - 1) ω = ∑ t ∈ Finset.range T, (traj.y t ω - traj.x t ω) :=
  Q_eq_sum_sub (x := fun r ↦ traj.x r ω) (y := fun r ↦ traj.y r ω) (Q := fun r ↦ traj.Q r ω)
    hT (traj.Q_zero ω) (traj.y_zero ω) (fun t ht ↦ traj.Q_succ t ht ω)

/-- Sample-path consensus queue Cesàro identity. -/
theorem Q_final_eq_card_smul_avg_sub (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hT : 1 ≤ T) (ω : Ω) :
    traj.Q (T - 1) ω =
      (T : ℝ) • (pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T) :=
  Q_eq_card_smul_avg_sub (x := fun r ↦ traj.x r ω) (y := fun r ↦ traj.y r ω)
    (Q := fun r ↦ traj.Q r ω) hT (traj.Q_zero ω) (traj.y_zero ω) (fun t ht ↦ traj.Q_succ t ht ω)

/-- Sample-path one-step dual drift inequality along `traj` for `t < T - 1`. -/
theorem dual_drift (traj : PFFCTrajectory prob P ℱ params G δ T)
    {t : ℕ} (ht : t < T - 1) (ω : Ω) :
    (1 / 2) * ‖WithLp.toLp 2 (traj.W (t + 1) ω)‖ ^ 2 -
        (1 / 2) * ‖WithLp.toLp 2 (traj.W t ω)‖ ^ 2 -
        (1 / 2) * ‖vecPosPart (fun i ↦ -prob.h i (traj.y (t + 1) ω))‖ ^ 2 +
        (1 / 2) * ‖vecEval prob.h (traj.y t ω)‖ ^ 2 ≤
      ∑ i : Fin k, (traj.W t ω i + prob.h i (traj.y t ω)) *
          constraintLinearization prob.h (traj.y t ω) (traj.g t ω) i (traj.y (t + 1) ω) +
        (G ^ 2 / 2) * ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 := by
  have hW : traj.W (t + 1) ω =
      pffcDualUpdate prob.h (traj.y t ω) (traj.y (t + 1) ω) (traj.W t ω) (traj.g t ω) := by
    ext i; exact traj.W_succ t ht ω i
  rw [hW]
  exact pffc_dual_drift (traj.g_norm_sq_le t (by omega) ω)

/-- Sample-path constraint-violation bound for the Cesàro average along `traj`. -/
theorem norm_posPart_h_avg_le (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hT : 1 ≤ T) (hG : 0 ≤ G) (hXY : prob.X ⊆ prob.Y)
    (hh_conv : ∀ i : Fin k, ConvexOn ℝ prob.Y (prob.h i))
    (hh_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y,
      ‖vecEval prob.h u - vecEval prob.h v‖ ≤ G * ‖u - v‖)
    (ω : Ω) :
    ‖vecPosPart (fun i ↦ prob.h i (pffcAvg (fun t ↦ traj.x t ω) T))‖ ≤
      (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
        ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) / (T : ℝ) +
      (G / (T : ℝ)) * ∑ t ∈ Finset.range (T - 1), ‖traj.y (t + 1) ω - traj.y t ω‖ +
      G * ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ :=
  Papers.arxiv_2311_11180.norm_posPart_h_avg_le (x := fun r ↦ traj.x r ω)
    (y := fun r ↦ traj.y r ω) (W := fun r ↦ traj.W r ω) (g := fun r ↦ traj.g r ω)
    hT hG hXY traj.Y_convex hh_conv hh_lip
    (fun t ht ↦ traj.x_mem t ht ω) (fun t ht ↦ traj.y_mem hXY ht ω)
    (fun i ↦ traj.W_nonneg (by omega) ω i) (fun i ↦ traj.W_nonneg (by omega) ω i)
    (fun t ht i ↦ traj.W_succ t ht ω i)
    (fun t ht ↦ traj.g_norm_sq_le t (by omega) ω)

end PFFCTrajectory

/-- Concrete non-degenerate 2D nonsmooth problem with `X = closedBall 0 1 ⊊ Y = closedBall 0 2`,
nonsmooth objective `f(x) = ‖x‖`, and linear functional constraint `h_0(x) = x_0 - 1 / 2`. -/
noncomputable def unitBallNonsmoothProblem :
    ConstrainedConvexProblem (EuclideanSpace ℝ (Fin 2)) 1 where
  X := Metric.closedBall 0 1
  Y := Metric.closedBall 0 2
  f := fun x ↦ ‖x‖
  h := fun _ x ↦ x 0 - 1 / 2

@[simp, grind =] theorem unitBallNonsmoothProblem_X :
    unitBallNonsmoothProblem.X = Metric.closedBall 0 1 := rfl

@[simp, grind =] theorem unitBallNonsmoothProblem_Y :
    unitBallNonsmoothProblem.Y = Metric.closedBall 0 2 := rfl

@[simp, grind =] theorem unitBallNonsmoothProblem_f (x : EuclideanSpace ℝ (Fin 2)) :
    unitBallNonsmoothProblem.f x = ‖x‖ := rfl

@[simp, grind =] theorem unitBallNonsmoothProblem_h (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    unitBallNonsmoothProblem.h i x = x 0 - 1 / 2 := rfl

/-- Non-degenerate two-step (`T = 2`) Algorithm 1 trajectory on `unitBallNonsmoothProblem`
starting at the infeasible unit vector `e_0 = (1, 0) ∈ X` under Parameter Selection 1 (`ε = 1`),
witnessing inhabitation of `ConstrainedConvexProblem`, `PFFCParams`, and `PFFCTrajectory`. -/
noncomputable def unitBallTrajectoryWitness :
    PFFCTrajectory unitBallNonsmoothProblem (Measure.dirac PUnit.unit)
      (MeasureTheory.Filtration.const (ι := ℕ) (m := (⊤ : MeasurableSpace PUnit))
        (⊤ : MeasurableSpace PUnit) le_rfl)
      (parSel1 1) 1 0 2 :=
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let hY_ne : unitBallNonsmoothProblem.Y.Nonempty := ⟨0, by simp [unitBallNonsmoothProblem_Y]⟩
  let hY_comp : IsComplete unitBallNonsmoothProblem.Y :=
    Metric.isClosed_closedBall.isComplete
  let hY_conv : Convex ℝ unitBallNonsmoothProblem.Y := convex_closedBall 0 2
  let y1 : EuclideanSpace ℝ (Fin 2) :=
    GameTheory.hilbertProjection unitBallNonsmoothProblem.Y hY_ne hY_comp hY_conv
      (pffcPreProj unitBallNonsmoothProblem.h 1 1 1 1 0 e0 e0 e0 (fun _ ↦ 0) (fun _ ↦ e0))
  let s1 : EuclideanSpace ℝ (Fin 2) := if y1 = 0 then 0 else ‖y1‖⁻¹ • y1
  let W1 : Fin 1 → ℝ :=
    pffcDualUpdate unitBallNonsmoothProblem.h e0 y1 (fun _ ↦ 0) (fun _ ↦ e0)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_zero : e0 0 = 1 := by simp [e0]
  have hsub_norm : ∀ u : EuclideanSpace ℝ (Fin 2),
      (if u = 0 then (0 : EuclideanSpace ℝ (Fin 2)) else ‖u‖⁻¹ • u) ∈
        hilbertSubdiff (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) u := by
    intro u; rw [mem_hilbertSubdiff_iff]; intro v
    split_ifs with hu
    · simp [hu]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
      have h2 : ‖u‖⁻¹ * ⟪u, v⟫_ℝ ≤ ‖u‖⁻¹ * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm u v) (inv_nonneg.mpr hpos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h2
      have hsq : ‖u‖⁻¹ * ‖u‖ ^ 2 = ‖u‖ := by field_simp
      rw [mul_sub, hsq]
      linarith
  have hsub_h : ∀ u : EuclideanSpace ℝ (Fin 2),
      e0 ∈ hilbertSubdiff (unitBallNonsmoothProblem.h 0) u := by
    intro u; rw [mem_hilbertSubdiff_iff]; intro v
    have hinner : ⟪e0, v - u⟫_ℝ = v 0 - u 0 := by simp [e0, EuclideanSpace.inner_single_left]
    simp only [unitBallNonsmoothProblem_h, hinner]; linarith
  have hcond_const_real : ∀ (c : ℝ),
      (Measure.dirac PUnit.unit)[fun _ : PUnit ↦ c | (⊤ : MeasurableSpace PUnit)] =
        fun _ ↦ c := fun c ↦ condExp_const (m := ⊤) (m₀ := ⊤) le_rfl c
  have hcond_const_vec : ∀ (v : EuclideanSpace ℝ (Fin 2)),
      (Measure.dirac PUnit.unit)[fun _ : PUnit ↦ v | (⊤ : MeasurableSpace PUnit)] =
        fun _ ↦ v := fun v ↦ condExp_const (m := ⊤) (m₀ := ⊤) le_rfl v
  { x := fun _ _ ↦ e0
    y := fun t _ ↦ if t = 0 then e0 else y1
    Q := fun t _ ↦ if t = 0 then 0 else y1 - e0
    W := fun t _ ↦ if t = 0 then (fun _ ↦ 0) else W1
    s := fun t _ ↦ if t = 0 then e0 else s1
    g := fun _ _ _ ↦ e0
    Y_nonempty := hY_ne
    Y_complete := hY_comp
    Y_convex := hY_conv
    x_mem := fun _ _ _ ↦ by simp [unitBallNonsmoothProblem_X, he0_norm]
    y_zero := fun _ ↦ rfl
    Q_zero := fun _ ↦ rfl
    W_zero := fun _ i ↦ by fin_cases i; simp [unitBallNonsmoothProblem_h, he0_zero]; norm_num
    y_succ := fun t ht _ ↦ by
      have ht0 : t = 0 := by omega
      subst ht0; simp [y1, parSel1_η, parSel1_α, parSel1_β]
    Q_succ := fun t ht _ ↦ by
      have ht0 : t = 0 := by omega
      subst ht0; simp
    W_succ := fun t ht _ i ↦ by
      have ht0 : t = 0 := by omega
      subst ht0; simp [W1]
    x_lmo := fun t ht z _ ↦ by
      have ht0 : t = 0 := by omega
      subst ht0
      simp only [MeasureTheory.Filtration.const_apply, ite_true, neg_zero, inner_zero_right,
        add_zero]
      rw [hcond_const_real 0]
    s_subgrad := fun t ht ↦ by
      have hcases : t = 0 ∨ t = 1 := by omega
      rcases hcases with rfl | rfl
      · simp only [MeasureTheory.Filtration.const_apply, ite_true]
        rw [hcond_const_vec e0]
        refine Filter.Eventually.of_forall fun _ ↦ ?_
        have he0_ne : e0 ≠ 0 := by
          intro h0; rw [h0, norm_zero] at he0_norm; norm_num at he0_norm
        have hsub0 := hsub_norm e0
        simp only [he0_ne, ↓reduceIte, he0_norm, inv_one, one_smul] at hsub0
        exact hsub0
      · simp only [MeasureTheory.Filtration.const_apply, Nat.one_ne_zero, ite_false]
        rw [hcond_const_vec s1]
        exact Filter.Eventually.of_forall fun _ ↦ hsub_norm y1
    g_subgrad := fun t _ i ↦ by
      fin_cases i
      simp only [MeasureTheory.Filtration.const_apply]
      rw [hcond_const_vec e0]
      exact Filter.Eventually.of_forall fun _ ↦ hsub_h (if t = 0 then e0 else y1)
    g_norm_sq_le := fun _ _ _ ↦ by simp [he0_norm] }

/-- Every objective subgradient along `unitBallTrajectoryWitness` has norm at most `1`. -/
theorem unitBallTrajectoryWitness_s_norm_le (t : ℕ) (ω : PUnit) :
    ‖unitBallTrajectoryWitness.s t ω‖ ≤ 1 := by
  dsimp only [unitBallTrajectoryWitness]
  split_ifs with ht0 hy
  · simp
  · simp
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

end Trajectory

end Papers.arxiv_2311_11180
