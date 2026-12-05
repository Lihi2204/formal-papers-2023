module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeni Nurminski, Roman Tarasov, "Linear
   Optimization by Conical Projection", arXiv:2309.03361, https://arxiv.org/abs/2309.03361v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ConicalProjection.PolyhedralConical
public import PaperLib.Optimization.Conic.ConicalProjection.SupportAsymptotics
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Preliminaries on Linear Programming Duality, Projections, and Support Functions

This module formalizes the mathematical preliminaries and introductory results of
Evgeni Nurminski and Roman Tarasov, *Linear Optimization by Conical Projection*
(`arXiv:2309.03361`), under standard Lean axioms:

1. **Euclidean cones, simplex, and row subspace**: the nonnegative orthant `nonnegOrthant`,
   the unit vector `onesVec`, the standard simplex `standardSimplex` bridged both to
   `nonnegOrthant` and to `Convexity.StdSimplex`, and the row subspace `rowSubspace` together with
   transpose inner-product identities.
2. **Standard-form linear programming duality**: primal feasibility `IsLPPrimalFeasible`
   ($A x \le b$), dual feasibility `IsLPDualFeasible` ($A^\top u = c,\; u \le 0$), primal and dual
   optimality (`IsLPPrimalOptimal`, `IsLPDualOptimal`), the primal–dual inequality system
   `IsPrimalDualSystemSol` ($c x \le b u,\; A x \le b,\; A^\top u = c,\; u \le 0$), weak duality
   (`lp_weak_duality`), equivalence between solving the primal–dual system and joint optimality
   (`isPrimalDualSystemSol_iff_optimal`), strong duality under joint feasibility
   (`lp_strong_duality_of_feasible`, `lp_strong_duality_sInf_eq_sSup`), and a counterexample showing
   that the reversed inequality $c x \ge b u$ is redundant by weak duality
   (`primalDualSystem_ge_sign_counterexample`).
3. **Metric and orthogonal projections**: metric projection `setProj` onto nonempty closed convex
   sets, set-image projection `setImageProj`, distance-infimum attainment
   (`norm_sub_setProj_eq_iInf`), non-expansiveness (`lipschitzWith_one_setProj`), idempotence
   (`setProj_idem`), and linearity and orthogonal decomposition for projections onto closed linear
   subspaces (`subspaceProj`, `subspaceProj_smul`, `subspaceProj_add`,
   `eq_subspaceProj_add_orthogonalProj`).
4. **Support functions and epigraphic reduction**: the lower support function `supportFun`,
   representation of standard-form linear programs as support functions (`lp_eq_supportFun`),
   unbounded and upper-bounded epigraph sets (`nonlinearEpigraph`, `boundedNonlinearEpigraph`), and
   reduction of nonlinear minimization to support-function evaluation
   (`nonlinearOpt_eq_supportFun_epigraph`, `nonlinearOpt_eq_supportFun_boundedEpigraph`,
   `nonlinearOpt_eq_supportFun_boundedEpigraph_at`).
5. **Asymptotic support-function convergence**: convergence of inner products along ray projections
   $x^0 - \tau c$ as $\tau \to \infty$ for nearest-point selectors
   (`theorem1_asymptotic_supportFun`), convex metric projections
   (`theorem1_asymptotic_supportFun_convex`,
   `theorem1_asymptotic_supportFun_closed_bounded_convex`), asymptotic epigraphic minimization
   (`epigraph_asymptotic_opt`), quantitative $O(1/\tau)$ convergence rates
   (`theorem1_asymptotic_supportFun_rate`), and an explicit one-dimensional counterexample
   (`theorem1_plus_sign_counterexample`) showing that projecting along $x^0 + \tau c$ converges to
   the upper support function rather than the lower support function.

## Main declarations

- `Papers.arxiv_2309_03361.nonnegOrthant`, `Papers.arxiv_2309_03361.onesVec`,
  `Papers.arxiv_2309_03361.standardSimplex`, `Papers.arxiv_2309_03361.rowSubspace`,
  `Papers.arxiv_2309_03361.rowVec`,
  `Papers.arxiv_2309_03361.dotProduct_mulVec_eq_transpose_mulVec_dotProduct`,
  `Papers.arxiv_2309_03361.inner_mulVec_eq_inner_transpose_mulVec`.
- `Papers.arxiv_2309_03361.IsLPPrimalFeasible`, `Papers.arxiv_2309_03361.IsLPDualFeasible`,
  `Papers.arxiv_2309_03361.IsLPPrimalOptimal`, `Papers.arxiv_2309_03361.IsLPDualOptimal`,
  `Papers.arxiv_2309_03361.IsPrimalDualSystemSol`,
  `Papers.arxiv_2309_03361.lp_weak_duality`,
  `Papers.arxiv_2309_03361.isPrimalDualSystemSol_iff_optimal`,
  `Papers.arxiv_2309_03361.lp_strong_duality_of_feasible`,
  `Papers.arxiv_2309_03361.lp_strong_duality_sInf_eq_sSup`,
  `Papers.arxiv_2309_03361.primalDualSystem_ge_sign_counterexample`.
- `Papers.arxiv_2309_03361.setProj`, `Papers.arxiv_2309_03361.setImageProj`,
  `Papers.arxiv_2309_03361.norm_sub_setProj_eq_iInf`,
  `Papers.arxiv_2309_03361.lipschitzWith_one_setProj`,
  `Papers.arxiv_2309_03361.setProj_idem`,
  `Papers.arxiv_2309_03361.subspaceProj`,
  `Papers.arxiv_2309_03361.subspaceProj_smul`,
  `Papers.arxiv_2309_03361.subspaceProj_add`,
  `Papers.arxiv_2309_03361.eq_subspaceProj_add_orthogonalProj`.
- `Papers.arxiv_2309_03361.supportFun`, `Papers.arxiv_2309_03361.lpFeasiblePolyhedron`,
  `Papers.arxiv_2309_03361.lp_eq_supportFun`,
  `Papers.arxiv_2309_03361.nonlinearEpigraph`,
  `Papers.arxiv_2309_03361.boundedNonlinearEpigraph`,
  `Papers.arxiv_2309_03361.nonlinearOpt_eq_supportFun_epigraph`,
  `Papers.arxiv_2309_03361.nonlinearOpt_eq_supportFun_boundedEpigraph`,
  `Papers.arxiv_2309_03361.nonlinearOpt_eq_supportFun_boundedEpigraph_at`.
- `Papers.arxiv_2309_03361.theorem1_asymptotic_supportFun`,
  `Papers.arxiv_2309_03361.theorem1_asymptotic_supportFun_convex`,
  `Papers.arxiv_2309_03361.theorem1_asymptotic_supportFun_closed_bounded_convex`,
  `Papers.arxiv_2309_03361.epigraph_asymptotic_opt`,
  `Papers.arxiv_2309_03361.theorem1_asymptotic_supportFun_rate`,
  `Papers.arxiv_2309_03361.theorem1_plus_sign_counterexample`.

## Source correspondence

Anchored to `main.tex` (Introduction and Sections 1.1–1.2):

- `\label{stanlp}`, `\label{prim-dual-system}`: standard-form linear program, dual problem,
  primal–dual inequality system, weak duality, optimality equivalence, and strong duality
  (`IsLPPrimalFeasible`, `IsLPDualFeasible`, `IsLPPrimalOptimal`, `IsLPDualOptimal`,
  `IsPrimalDualSystemSol`, `lp_weak_duality`, `isPrimalDualSystemSol_iff_optimal`,
  `lp_strong_duality_of_feasible`, `lp_strong_duality_sInf_eq_sSup`,
  `primalDualSystem_ge_sign_counterexample`).
- `\label{prenot}`: Euclidean nonnegative orthant, unit vector, standard simplex, row subspace,
  transpose inner-product identities, metric projection onto closed convex sets, set-image
  projection, subspace projection linearity, and orthogonal decomposition (`nonnegOrthant`,
  `onesVec`, `standardSimplex`, `rowSubspace`, `setProj`, `setImageProj`, `subspaceProj`,
  `subspaceProj_smul`, `subspaceProj_add`, `eq_subspaceProj_add_orthogonalProj`).
- `\label{supf}`, `\label{nlopt}`: lower support function, linear program as
  support function, epigraph and bounded epigraph reductions (`supportFun`, `lp_eq_supportFun`,
  `nonlinearEpigraph`, `boundedNonlinearEpigraph`, `nonlinearOpt_eq_supportFun_epigraph`,
  `nonlinearOpt_eq_supportFun_boundedEpigraph`,
  `nonlinearOpt_eq_supportFun_boundedEpigraph_at`).
- `\label{thm1}`, `\label{supfun}`: asymptotic support-function convergence along ray projections
  (`theorem1_asymptotic_supportFun`, `theorem1_asymptotic_supportFun_convex`,
  `theorem1_asymptotic_supportFun_closed_bounded_convex`, `epigraph_asymptotic_opt`,
  `theorem1_asymptotic_supportFun_rate`) and counterexample to the literal `+ τ c` sign
  (`theorem1_plus_sign_counterexample`).

## Formalization Notes

- In `arXiv:2309.03361`, Introduction, equation `\label{prim-dual-system}`, the primal–dual
  inequality system for solving `\label{stanlp}` is written as $c x \ge b u,\; A x \le b,\;
  u A = c,\; u \le 0$. By weak duality (`lp_weak_duality`), every primal-feasible $x$ and
  dual-feasible $u$ already satisfies $b u \le c x$, so $c x \ge b u$ is redundant and does not
  imply optimality (see `primalDualSystem_ge_sign_counterexample` for a $2 \times 2$
  counterexample).
  Reversing the objective inequality to $c x \le b u$ yields zero duality gap $c x = b u$
  together with weak duality and characterizes joint primal–dual optimality
  (`isPrimalDualSystemSol_iff_optimal`).
- In `arXiv:2309.03361`, Section 1.2, Theorem 1 (`\label{thm1}`, equation `\label{supfun}`), the
  asymptotic formula for the lower support function $(X)_c = \min_{x \in X} x c$ is printed with
  a plus sign as $\lim_{\tau \to \infty} c (\prc{(x^0 + \tau c)}{X})$. Projecting along
  $x^0 + \tau c$ converges instead to the upper support function $\max_{x \in X} c x$, whereas the
  lower support function $(X)_c$ is recovered along $x^0 - \tau c$ (consistent with equation
  `\label{prl}` later in Section 1.2). See `theorem1_plus_sign_counterexample` for a concrete
  one-dimensional verification on $X = [0, 1] \subset \mathbb{R}$ with $x^0 = 0$ and $c = 1$.
-/

@[expose] public section

open Filter Set PaperLib
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2309_03361

/-! ### 1. Euclidean orthant, standard simplex, and row subspace -/

section EuclideanPreliminaries

/-- The nonnegative orthant in `EuclideanSpace ℝ (Fin n)`. -/
def nonnegOrthant (n : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) :=
  ProperCone.nonnegOrthant (Fin n)

/-- Definitional carrier equality for `nonnegOrthant`. -/
lemma nonnegOrthant_def (n : ℕ) :
    (nonnegOrthant n : Set (EuclideanSpace ℝ (Fin n))) = {x | ∀ i, 0 ≤ x.ofLp i} :=
  rfl

/-- Membership in `nonnegOrthant n` means every coordinate of `x` is nonnegative. -/
@[simp, grind =]
lemma mem_nonnegOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ x.ofLp i :=
  Iff.rfl

/-- The all-ones vector `(1, 1, ..., 1)` in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `onesVec`. -/
lemma onesVec_def (n : ℕ) :
    onesVec n = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) :=
  rfl

/-- Coordinate evaluation of `onesVec`. -/
@[simp]
lemma onesVec_apply (n : ℕ) (i : Fin n) : (onesVec n).ofLp i = 1 :=
  rfl

/-- Inner product on the left with `onesVec n` equals the coordinate sum. -/
lemma inner_onesVec_left {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (onesVec n) x = ∑ i, x.ofLp i := by
  rw [PiLp.inner_apply]
  simp

/-- Inner product on the right with `onesVec n` equals the coordinate sum. -/
lemma inner_onesVec_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (onesVec n) = ∑ i, x.ofLp i := by
  rw [real_inner_comm, inner_onesVec_left]

/-- The standard probability simplex
`{x : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}` in `n`-dimensional Euclidean
space. -/
def standardSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Definitional unfolding of `standardSimplex`. -/
lemma standardSimplex_def (n : ℕ) :
    standardSimplex n = {x : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} :=
  rfl

/-- Membership characterization for `standardSimplex`. -/
@[simp, grind =]
lemma mem_standardSimplex_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ standardSimplex n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 :=
  Iff.rfl

/-- Representation of `standardSimplex n` as the intersection of `nonnegOrthant n` with the
unit-sum hyperplane `{x | inner ℝ (onesVec n) x = 1}`. -/
theorem standardSimplex_eq_nonnegOrthant_inter (n : ℕ) :
    standardSimplex n =
      (nonnegOrthant n : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | inner ℝ (onesVec n) x = 1} := by
  ext x
  simp [inner_onesVec_left]

/-- Membership in `standardSimplex n` holds if and only if the coordinate vector of `x` arises
from a point of `Convexity.StdSimplex ℝ (Fin n)`. -/
theorem mem_standardSimplex_iff_exists_stdSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ standardSimplex n ↔
      ∃ w : Convexity.StdSimplex ℝ (Fin n), (w.weights : Fin n → ℝ) = x.ofLp := by
  have hmem :
      x.ofLp ∈ (⋂ (i : Fin n), {s : Fin n → ℝ | 0 ≤ s i}) ∩ {s : Fin n → ℝ | ∑ i, s i = 1} ↔
        x ∈ standardSimplex n := by
    simp [mem_standardSimplex_iff]
  rw [← hmem, ← Convexity.StdSimplex.range_toFun_comp_weights]
  rfl

/-- Exact range bridge identifying `standardSimplex n` with the image of
`Convexity.StdSimplex ℝ (Fin n)` inside `EuclideanSpace ℝ (Fin n)`. -/
theorem standardSimplex_eq_range_stdSimplex (n : ℕ) :
    standardSimplex n =
      Set.range
        (fun w : Convexity.StdSimplex ℝ (Fin n) ↦ WithLp.toLp 2 (w.weights : Fin n → ℝ)) := by
  ext x
  rw [mem_standardSimplex_iff_exists_stdSimplex, Set.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩
  · rw [hw, WithLp.toLp_ofLp]
  · rw [← hw, WithLp.ofLp_toLp]

/-- `standardSimplex n` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_standardSimplex (n : ℕ) : Convex ℝ (standardSimplex n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_standardSimplex_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2]
  linarith

/-- `standardSimplex n` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_standardSimplex (n : ℕ) : IsCompact (standardSimplex n) := by
  rw [standardSimplex_eq_range_stdSimplex]
  have hcont :
      Continuous
        (fun w : Convexity.StdSimplex ℝ (Fin n) ↦ WithLp.toLp 2 (w.weights : Fin n → ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous
  exact isCompact_range hcont

/-- The linear subspace spanned by a finite or indexed family of row vectors `a : ι → E`. -/
def rowSubspace {E ι : Type*} [AddCommGroup E] [Module ℝ E] (a : ι → E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range a)

/-- Definitional unfolding of `rowSubspace`. -/
lemma rowSubspace_def {E ι : Type*} [AddCommGroup E] [Module ℝ E] (a : ι → E) :
    rowSubspace a = Submodule.span ℝ (Set.range a) :=
  rfl

/-- Membership in `rowSubspace a` holds if and only if `x` is a linear combination
`∑ i, z i • a i`. -/
@[simp, grind =]
lemma mem_rowSubspace_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {a : ι → E} {x : E} :
    x ∈ rowSubspace a ↔ ∃ z : ι → ℝ, ∑ i, z i • a i = x :=
  Submodule.mem_span_range_iff_exists_fun ℝ

/-- Adjoint identity pairing coordinates `(inner ℝ (a i) x)` against coefficients `z : ι → ℝ`. -/
theorem sum_mul_inner_eq_inner_sum_smul {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (a : ι → E) (z : ι → ℝ) (x : E) :
    (∑ i, z i * inner ℝ (a i) x) = inner ℝ (∑ i, z i • a i) x := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]

/-- The `i`-th row of an `m × n` real matrix viewed as a vector in `EuclideanSpace ℝ (Fin n)`. -/
def rowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A i)

/-- Definitional unfolding of `rowVec`. -/
lemma rowVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec A i = WithLp.toLp 2 (A i) :=
  rfl

/-- Coordinate evaluation of `rowVec A i`. -/
@[simp]
lemma rowVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (rowVec A i).ofLp j = A i j :=
  rfl

/-- Inner product with `rowVec A i` computes the `i`-th coordinate of `A *ᵥ x.ofLp`. -/
theorem inner_rowVec_eq_mulVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (rowVec A i) x = (A *ᵥ x.ofLp) i := by
  rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Matrix-vector multiplication by `Aᵀ` equals the linear combination of the rows `rowVec A i`. -/
theorem transpose_mulVec_eq_sum_smul_rowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin m → ℝ) :
    WithLp.toLp 2 (Aᵀ *ᵥ z) = ∑ i, z i • rowVec A i := by
  ext j
  rw [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, rowVec_apply, mul_comm]

/-- Membership in `rowSubspace (rowVec A)` holds if and only if `x` lies in the range of `Aᵀ`. -/
theorem mem_rowSubspace_rowVec_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ rowSubspace (rowVec A) ↔ ∃ z : Fin m → ℝ, WithLp.toLp 2 (Aᵀ *ᵥ z) = x := by
  rw [mem_rowSubspace_iff]
  refine exists_congr fun z ↦ ?_
  rw [transpose_mulVec_eq_sum_smul_rowVec]

/-- Transpose dot-product identity `z ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ z) ⬝ᵥ x` over any commutative ring. -/
theorem dotProduct_mulVec_eq_transpose_mulVec_dotProduct {m n R : Type*} [Fintype m] [Fintype n]
    [CommRing R] (A : Matrix m n R) (x : n → R) (z : m → R) :
    z ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ z) ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Transpose inner-product identity in Euclidean spaces:
`inner ℝ z (WithLp.toLp 2 (A *ᵥ x.ofLp)) = inner ℝ (WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)) x`. -/
theorem inner_mulVec_eq_inner_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    inner ℝ z (WithLp.toLp 2 (A *ᵥ x.ofLp)) = inner ℝ (WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)) x := by
  have h1 : inner ℝ z (WithLp.toLp 2 (A *ᵥ x.ofLp)) = (A *ᵥ x.ofLp) ⬝ᵥ z.ofLp := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  have h2 : inner ℝ (WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)) x = x.ofLp ⬝ᵥ (Aᵀ *ᵥ z.ofLp) := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  rw [h1, h2, dotProduct_comm, dotProduct_mulVec_eq_transpose_mulVec_dotProduct, dotProduct_comm]

end EuclideanPreliminaries

/-! ### 2. Standard-form linear programming duality -/

section StandardLPDuality

section Defs
variable {m n R : Type*}

/-- Primal feasibility for the standard-form linear program `min {c ⬝ᵥ x | A *ᵥ x ≤ b}`. -/
def IsLPPrimalFeasible [Fintype n] [NonUnitalNonAssocSemiring R] [LE R]
    (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  ∀ i, (A *ᵥ x) i ≤ b i

/-- Definitional unfolding of `IsLPPrimalFeasible`. -/
lemma isLPPrimalFeasible_def [Fintype n] [NonUnitalNonAssocSemiring R] [LE R]
    (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsLPPrimalFeasible A b x = ∀ i, (A *ᵥ x) i ≤ b i :=
  rfl

/-- Characterization of `IsLPPrimalFeasible`. -/
@[simp, grind =]
lemma isLPPrimalFeasible_iff [Fintype n] [NonUnitalNonAssocSemiring R] [LE R]
    {A : Matrix m n R} {b : m → R} {x : n → R} :
    IsLPPrimalFeasible A b x ↔ ∀ i, (A *ᵥ x) i ≤ b i :=
  Iff.rfl

/-- Dual feasibility for the standard-form linear program: `Aᵀ *ᵥ u = c` and `u ≤ 0`. -/
def IsLPDualFeasible [Fintype m] [NonUnitalNonAssocSemiring R] [Zero R] [LE R]
    (A : Matrix m n R) (c : n → R) (u : m → R) : Prop :=
  Aᵀ *ᵥ u = c ∧ ∀ i, u i ≤ 0

/-- Definitional unfolding of `IsLPDualFeasible`. -/
lemma isLPDualFeasible_def [Fintype m] [NonUnitalNonAssocSemiring R] [Zero R] [LE R]
    (A : Matrix m n R) (c : n → R) (u : m → R) :
    IsLPDualFeasible A c u = (Aᵀ *ᵥ u = c ∧ ∀ i, u i ≤ 0) :=
  rfl

/-- Characterization of `IsLPDualFeasible`. -/
@[simp, grind =]
lemma isLPDualFeasible_iff [Fintype m] [NonUnitalNonAssocSemiring R] [Zero R] [LE R]
    {A : Matrix m n R} {c : n → R} {u : m → R} :
    IsLPDualFeasible A c u ↔ Aᵀ *ᵥ u = c ∧ ∀ i, u i ≤ 0 :=
  Iff.rfl

/-- Primal optimality for `min {c ⬝ᵥ x | A *ᵥ x ≤ b}`. -/
def IsLPPrimalOptimal [Fintype n] [NonUnitalNonAssocSemiring R] [LE R]
    (A : Matrix m n R) (b : m → R) (c x : n → R) : Prop :=
  IsLPPrimalFeasible A b x ∧ ∀ x', IsLPPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

/-- Definitional unfolding of `IsLPPrimalOptimal`. -/
lemma isLPPrimalOptimal_def [Fintype n] [NonUnitalNonAssocSemiring R] [LE R]
    (A : Matrix m n R) (b : m → R) (c x : n → R) :
    IsLPPrimalOptimal A b c x =
      (IsLPPrimalFeasible A b x ∧ ∀ x', IsLPPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x') :=
  rfl

/-- Characterization of `IsLPPrimalOptimal`. -/
@[simp, grind =]
lemma isLPPrimalOptimal_iff [Fintype n] [NonUnitalNonAssocSemiring R] [LE R]
    {A : Matrix m n R} {b : m → R} {c x : n → R} :
    IsLPPrimalOptimal A b c x ↔
      IsLPPrimalFeasible A b x ∧ ∀ x', IsLPPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' :=
  Iff.rfl

/-- Dual optimality for `max {b ⬝ᵥ u | Aᵀ *ᵥ u = c, u ≤ 0}`. -/
def IsLPDualOptimal [Fintype m] [CommSemiring R] [LE R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (u : m → R) : Prop :=
  IsLPDualFeasible A c u ∧ ∀ u', IsLPDualFeasible A c u' → b ⬝ᵥ u' ≤ b ⬝ᵥ u

/-- Definitional unfolding of `IsLPDualOptimal`. -/
lemma isLPDualOptimal_def [Fintype m] [CommSemiring R] [LE R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (u : m → R) :
    IsLPDualOptimal A b c u =
      (IsLPDualFeasible A c u ∧ ∀ u', IsLPDualFeasible A c u' → b ⬝ᵥ u' ≤ b ⬝ᵥ u) :=
  rfl

/-- Characterization of `IsLPDualOptimal`. -/
@[simp, grind =]
lemma isLPDualOptimal_iff [Fintype m] [CommSemiring R] [LE R]
    {A : Matrix m n R} {b : m → R} {c : n → R} {u : m → R} :
    IsLPDualOptimal A b c u ↔
      IsLPDualFeasible A c u ∧ ∀ u', IsLPDualFeasible A c u' → b ⬝ᵥ u' ≤ b ⬝ᵥ u :=
  Iff.rfl

/-- Joint primal–dual inequality system `c ⬝ᵥ x ≤ b ⬝ᵥ u`, `A *ᵥ x ≤ b`, `Aᵀ *ᵥ u = c`, `u ≤ 0`
characterizing primal–dual optimality together with weak duality. -/
def IsPrimalDualSystemSol [Fintype m] [Fintype n] [CommSemiring R] [LE R]
    (A : Matrix m n R) (b : m → R) (c x : n → R) (u : m → R) : Prop :=
  c ⬝ᵥ x ≤ b ⬝ᵥ u ∧ IsLPPrimalFeasible A b x ∧ IsLPDualFeasible A c u

/-- Definitional unfolding of `IsPrimalDualSystemSol`. -/
lemma isPrimalDualSystemSol_def [Fintype m] [Fintype n] [CommSemiring R] [LE R]
    (A : Matrix m n R) (b : m → R) (c x : n → R) (u : m → R) :
    IsPrimalDualSystemSol A b c x u =
      (c ⬝ᵥ x ≤ b ⬝ᵥ u ∧ IsLPPrimalFeasible A b x ∧ IsLPDualFeasible A c u) :=
  rfl

/-- Characterization of `IsPrimalDualSystemSol`. -/
@[simp, grind =]
lemma isPrimalDualSystemSol_iff [Fintype m] [Fintype n] [CommSemiring R] [LE R]
    {A : Matrix m n R} {b : m → R} {c x : n → R} {u : m → R} :
    IsPrimalDualSystemSol A b c x u ↔
      c ⬝ᵥ x ≤ b ⬝ᵥ u ∧ IsLPPrimalFeasible A b x ∧ IsLPDualFeasible A c u :=
  Iff.rfl

end Defs

section BridgeAndWeakDuality

private lemma isLPPrimalFeasible_iff_unrestrictedIneq {m n R : Type*} [Fintype n]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A : Matrix m n R} {b : m → R} {x : n → R} :
    IsLPPrimalFeasible A b x ↔
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-b) x := by
  simp only [isLPPrimalFeasible_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
    Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]

private lemma isLPDualFeasible_iff_unrestrictedIneq {m n R : Type*} [Fintype m]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A : Matrix m n R} {c : n → R} {u : m → R} :
    IsLPDualFeasible A c u ↔
      LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c (-u) := by
  simp only [isLPDualFeasible_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff,
    Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, Pi.neg_apply,
    neg_nonneg]

private lemma isLPPrimalOptimal_iff_unrestrictedIneq {m n R : Type*} [Fintype n]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A : Matrix m n R} {b : m → R} {c x : n → R} :
    IsLPPrimalOptimal A b c x ↔
      LinearProgramming.IsUnrestrictedIneqPrimalOptimal (-A) (-b) c x := by
  simp only [isLPPrimalOptimal_iff, LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff,
    isLPPrimalFeasible_iff_unrestrictedIneq]

private lemma isLPDualOptimal_iff_unrestrictedIneq {m n R : Type*} [Fintype m]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A : Matrix m n R} {b : m → R} {c : n → R} {u : m → R} :
    IsLPDualOptimal A b c u ↔
      LinearProgramming.IsUnrestrictedIneqDualOptimal (-A) (-b) c (-u) := by
  rw [isLPDualOptimal_iff, LinearProgramming.isUnrestrictedIneqDualOptimal_iff,
    isLPDualFeasible_iff_unrestrictedIneq]
  refine and_congr_right' ⟨fun h u' hu' ↦ ?_, fun h u' hu' ↦ ?_⟩
  · have hu'' : IsLPDualFeasible A c (-u') := by
      rw [isLPDualFeasible_iff_unrestrictedIneq, neg_neg]
      exact hu'
    have hle := h (-u') hu''
    simpa only [dotProduct_neg, neg_dotProduct, neg_neg] using hle
  · have hu'' : LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c (-u') :=
      isLPDualFeasible_iff_unrestrictedIneq.mp hu'
    have hle := h (-u') hu''
    simpa only [dotProduct_neg, neg_dotProduct, neg_neg] using hle

/-- **Weak LP duality**: for any primal feasible `x` and dual feasible `u`, `b ⬝ᵥ u ≤ c ⬝ᵥ x`. -/
theorem lp_weak_duality {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {A : Matrix m n R} {b : m → R} {c x : n → R}
    {u : m → R} (hx : IsLPPrimalFeasible A b x) (hu : IsLPDualFeasible A c u) :
    b ⬝ᵥ u ≤ c ⬝ᵥ x := by
  have hx' := isLPPrimalFeasible_iff_unrestrictedIneq.mp hx
  have hu' := isLPDualFeasible_iff_unrestrictedIneq.mp hu
  have hweak := LinearProgramming.unrestrictedIneq_weak_duality hx' hu'
  simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using hweak

end BridgeAndWeakDuality

section StrongDuality
variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Strong LP duality from joint feasibility**: over any linearly ordered field `K`, if both
primal and dual problems are feasible, there exist primal optimal `x` and dual optimal `u`
attaining `c ⬝ᵥ x = b ⬝ᵥ u`. -/
theorem lp_strong_duality_of_feasible {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP : ∃ x, IsLPPrimalFeasible A b x) (hD : ∃ u, IsLPDualFeasible A c u) :
    ∃ x u, IsLPPrimalOptimal A b c x ∧ IsLPDualOptimal A b c u ∧ c ⬝ᵥ x = b ⬝ᵥ u := by
  obtain ⟨x₀, hx₀⟩ := hP
  obtain ⟨u₀, hu₀⟩ := hD
  have hP' : ∃ x, LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-b) x :=
    ⟨x₀, isLPPrimalFeasible_iff_unrestrictedIneq.mp hx₀⟩
  have hD' : ∃ y, LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c y :=
    ⟨-u₀, isLPDualFeasible_iff_unrestrictedIneq.mp hu₀⟩
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible hP' hD'
  refine ⟨x, -y, isLPPrimalOptimal_iff_unrestrictedIneq.mpr hx,
    isLPDualOptimal_iff_unrestrictedIneq.mpr (by simpa using hy), ?_⟩
  simpa only [dotProduct_neg, neg_dotProduct, neg_neg] using hEq

/-- **Primal–dual inequality system equivalence**: over any linearly ordered field `K`, `(x, u)`
solves the primal–dual inequality system `IsPrimalDualSystemSol A b c x u` if and only if `x` is
primal optimal and `u` is dual optimal. -/
theorem isPrimalDualSystemSol_iff_optimal {A : Matrix m n K} {b : m → K} {c x : n → K}
    {u : m → K} :
    IsPrimalDualSystemSol A b c x u ↔ IsLPPrimalOptimal A b c x ∧ IsLPDualOptimal A b c u := by
  refine ⟨fun ⟨hle, hx, hu⟩ ↦ ?_, fun ⟨hx, hu⟩ ↦ ?_⟩
  · have hEq : c ⬝ᵥ x = b ⬝ᵥ u := le_antisymm hle (lp_weak_duality (A := A) hx hu)
    refine ⟨⟨hx, fun x' hx' ↦ hEq ▸ lp_weak_duality hx' hu⟩,
      ⟨hu, fun u' hu' ↦ (lp_weak_duality hx hu').trans_eq hEq⟩⟩
  · obtain ⟨xStar, uStar, hxStar, huStar, hEq⟩ :=
      lp_strong_duality_of_feasible ⟨x, hx.1⟩ ⟨u, hu.1⟩
    have hxEq : c ⬝ᵥ x = c ⬝ᵥ xStar := le_antisymm (hx.2 xStar hxStar.1) (hxStar.2 x hx.1)
    have huEq : b ⬝ᵥ u = b ⬝ᵥ uStar := le_antisymm (huStar.2 u hu.1) (hu.2 uStar huStar.1)
    exact ⟨by rw [hxEq, huEq, hEq], hx.1, hu.1⟩

end StrongDuality

/-- **Strong LP duality in value form**: over any conditionally complete linearly ordered field `K`,
if both primal and dual problems are feasible, the primal infimum
`sInf ((fun x ↦ c ⬝ᵥ x) '' {x | ...})` equals the dual supremum
`sSup ((fun u ↦ b ⬝ᵥ u) '' {u | ...})`. -/
theorem lp_strong_duality_sInf_eq_sSup {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    [ConditionallyCompleteLinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP : ∃ x, IsLPPrimalFeasible A b x) (hD : ∃ u, IsLPDualFeasible A c u) :
    sInf ((fun x : n → K ↦ c ⬝ᵥ x) '' {x | IsLPPrimalFeasible A b x}) =
      sSup ((fun u : m → K ↦ b ⬝ᵥ u) '' {u | IsLPDualFeasible A c u}) := by
  obtain ⟨x, u, hx, hu, hEq⟩ := lp_strong_duality_of_feasible hP hD
  have hP_least :
      IsLeast ((fun x' : n → K ↦ c ⬝ᵥ x') '' {x' | IsLPPrimalFeasible A b x'}) (c ⬝ᵥ x) :=
    ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨x', hx', rfl⟩; exact hx.2 x' hx'⟩
  have hD_great :
      IsGreatest ((fun u' : m → K ↦ b ⬝ᵥ u') '' {u' | IsLPDualFeasible A c u'}) (b ⬝ᵥ u) :=
    ⟨⟨u, hu.1, rfl⟩, by rintro _ ⟨u', hu', rfl⟩; exact hu.2 u' hu'⟩
  rw [hP_least.csInf_eq, hD_great.csSup_eq, hEq]

/-- Explicit nontrivial `2 × 2` witness over `ℝ` instantiating `IsLPPrimalOptimal`,
`IsLPDualOptimal`, and `IsPrimalDualSystemSol`. -/
theorem exists_lpStrongDuality_witness_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c x u : Fin 2 → ℝ),
      IsLPPrimalOptimal A b c x ∧ IsLPDualOptimal A b c u ∧ IsPrimalDualSystemSol A b c x u := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -2 else -1
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -3
  let c : Fin 2 → ℝ := fun _ ↦ 3
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 2
  let u : Fin 2 → ℝ := fun _ ↦ -1
  have hx : IsLPPrimalFeasible A b x := fun i ↦ by
    fin_cases i <;> norm_num [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hu : IsLPDualFeasible A c u :=
    ⟨funext fun j ↦ by
        fin_cases j <;> norm_num [A, c, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun _ ↦ by norm_num [u]⟩
  have hle : c ⬝ᵥ x ≤ b ⬝ᵥ u := by
    norm_num [b, c, x, u, dotProduct, Fin.sum_univ_two]
  have hsys : IsPrimalDualSystemSol A b c x u := ⟨hle, hx, hu⟩
  obtain ⟨hxOpt, huOpt⟩ := isPrimalDualSystemSol_iff_optimal.mp hsys
  exact ⟨A, b, c, x, u, hxOpt, huOpt, hsys⟩

/-- Counterexample showing that reversing the objective inequality to `b ⬝ᵥ u ≤ c ⬝ᵥ x`
(i.e. `c x ≥ b u`) fails to characterize optimality because weak duality already enforces
`b ⬝ᵥ u ≤ c ⬝ᵥ x` for every feasible primal–dual pair `(x, u)`. -/
theorem primalDualSystem_ge_sign_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c x u : Fin 2 → ℝ),
      (b ⬝ᵥ u ≤ c ⬝ᵥ x ∧ IsLPPrimalFeasible A b x ∧ IsLPDualFeasible A c u) ∧
      ¬ IsLPPrimalOptimal A b c x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let c : Fin 2 → ℝ := fun _ ↦ -1
  let x : Fin 2 → ℝ := fun _ ↦ 0
  let u : Fin 2 → ℝ := fun _ ↦ -1
  have hx : IsLPPrimalFeasible A b x := fun i ↦ by
    fin_cases i <;> norm_num [A, b, x]
  have hu : IsLPDualFeasible A c u :=
    ⟨funext fun j ↦ by fin_cases j <;> norm_num [A, c, u], fun _ ↦ by norm_num [u]⟩
  have hge : b ⬝ᵥ u ≤ c ⬝ᵥ x := by
    norm_num [b, c, x, u, dotProduct, Fin.sum_univ_two]
  refine ⟨A, b, c, x, u, ⟨hge, hx, hu⟩, fun hopt ↦ ?_⟩
  have hx' : IsLPPrimalFeasible A b (fun _ ↦ 1) := fun i ↦ by
    fin_cases i <;> norm_num [A, b]
  have hle := hopt.2 (fun _ ↦ 1) hx'
  norm_num [c, x, dotProduct, Fin.sum_univ_two] at hle

end StandardLPDuality

/-! ### 3. Metric projections onto closed convex sets and linear subspaces -/

section Projections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Metric projection of `p : E` onto a nonempty closed convex subset `X : Set E`. -/
noncomputable def setProj (X : Set E) (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (p : E) : E :=
  GameTheory.hilbertProjection X hne hclosed.isComplete hconv p

/-- Definitional unfolding of `setProj`. -/
lemma setProj_def (X : Set E) (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (p : E) :
    setProj X hne hclosed hconv p =
      GameTheory.hilbertProjection X hne hclosed.isComplete hconv p :=
  rfl

/-- The metric projection `setProj X hne hclosed hconv p` belongs to `X`. -/
theorem setProj_mem (X : Set E) (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (p : E) :
    setProj X hne hclosed hconv p ∈ X :=
  GameTheory.hilbertProjection_mem X hne hclosed.isComplete hconv p

/-- The metric projection `setProj X hne hclosed hconv p` attains the distance infimum
`⨅ x : ↥X, ‖p - x.1‖`. -/
theorem norm_sub_setProj_eq_iInf (X : Set E) (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (p : E) :
    ‖p - setProj X hne hclosed hconv p‖ = ⨅ x : ↥X, ‖p - x.1‖ :=
  GameTheory.norm_sub_hilbertProjection_eq_iInf X hne hclosed.isComplete hconv p

/-- Obtuse-angle variational inequality characterizing `setProj`. -/
theorem inner_setProj_le_zero {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (p : E) {y : E} (hy : y ∈ X) :
    inner ℝ (p - setProj X hne hclosed hconv p) (y - setProj X hne hclosed hconv p) ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv p hy

/-- Unique variational characterization of `setProj`. -/
theorem eq_setProj_iff {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {p q : E} :
    q = setProj X hne hclosed hconv p ↔ q ∈ X ∧ ∀ y ∈ X, inner ℝ (p - q) (y - q) ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff hne hclosed.isComplete hconv

/-- Points already in `X` are fixed by `setProj`. -/
@[simp]
theorem setProj_eq_self {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {p : E} (hp : p ∈ X) :
    setProj X hne hclosed hconv p = p :=
  GameTheory.hilbertProjection_eq_self hne hclosed.isComplete hconv hp

/-- Idempotence of the metric projection `setProj`. -/
@[simp]
theorem setProj_idem (X : Set E) (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (p : E) :
    setProj X hne hclosed hconv (setProj X hne hclosed hconv p) = setProj X hne hclosed hconv p :=
  GameTheory.hilbertProjection_idem X hne hclosed.isComplete hconv p

/-- Non-expansiveness (`1`-Lipschitz continuity) of `setProj`. -/
theorem lipschitzWith_one_setProj (X : Set E) (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) :
    LipschitzWith 1 (setProj X hne hclosed hconv) :=
  GameTheory.lipschitzWith_one_hilbertProjection X hne hclosed.isComplete hconv

/-- Continuity of `setProj`. -/
theorem continuous_setProj (X : Set E) (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) :
    Continuous (setProj X hne hclosed hconv) :=
  (lipschitzWith_one_setProj X hne hclosed hconv).continuous

/-- Point-to-set generalization `setImageProj A ... X = setProj A ... '' X` projecting every point
of `X` onto a nonempty closed convex target set `A`. -/
noncomputable def setImageProj (A : Set E) (hne : A.Nonempty) (hclosed : IsClosed A)
    (hconv : Convex ℝ A) (X : Set E) : Set E :=
  setProj A hne hclosed hconv '' X

/-- Definitional unfolding of `setImageProj`. -/
lemma setImageProj_def (A : Set E) (hne : A.Nonempty) (hclosed : IsClosed A)
    (hconv : Convex ℝ A) (X : Set E) :
    setImageProj A hne hclosed hconv X = setProj A hne hclosed hconv '' X :=
  rfl

/-- Membership characterization for `setImageProj`. -/
@[simp, grind =]
lemma mem_setImageProj_iff {A : Set E} (hne : A.Nonempty) (hclosed : IsClosed A)
    (hconv : Convex ℝ A) {X : Set E} {z : E} :
    z ∈ setImageProj A hne hclosed hconv X ↔ ∃ x ∈ X, setProj A hne hclosed hconv x = z :=
  Iff.rfl

/-- Every point of `setImageProj A hne hclosed hconv X` lies in `A`. -/
theorem setImageProj_subset (A : Set E) (hne : A.Nonempty) (hclosed : IsClosed A)
    (hconv : Convex ℝ A) (X : Set E) :
    setImageProj A hne hclosed hconv X ⊆ A := by
  rintro _ ⟨x, _, rfl⟩
  exact setProj_mem A hne hclosed hconv x

/-- Idempotence of set-image projection `setImageProj`. -/
@[simp]
theorem setImageProj_idem (A : Set E) (hne : A.Nonempty) (hclosed : IsClosed A)
    (hconv : Convex ℝ A) (X : Set E) :
    setImageProj A hne hclosed hconv (setImageProj A hne hclosed hconv X) =
      setImageProj A hne hclosed hconv X := by
  ext z
  simp only [mem_setImageProj_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (setProj_idem A hne hclosed hconv x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨setProj A hne hclosed hconv x, ⟨x, hx, rfl⟩, setProj_idem A hne hclosed hconv x⟩

/-- Metric projection onto a closed linear subspace `L : Submodule ℝ E`. -/
noncomputable def subspaceProj (L : Submodule ℝ E) (hL : IsClosed (L : Set E)) (p : E) : E :=
  setProj (L : Set E) L.nonempty hL L.convex p

/-- Definitional unfolding of `subspaceProj`. -/
lemma subspaceProj_def (L : Submodule ℝ E) (hL : IsClosed (L : Set E)) (p : E) :
    subspaceProj L hL p = setProj (L : Set E) L.nonempty hL L.convex p :=
  rfl

private noncomputable def closedSubmoduleStarProj (L : Submodule ℝ E) (hL : IsClosed (L : Set E)) :
    E →L[ℝ] E :=
  (⟨L, hL⟩ : ClosedSubmodule ℝ E).starProjection

private lemma subspaceProj_eq_closedSubmoduleStarProj (L : Submodule ℝ E)
    (hL : IsClosed (L : Set E)) (p : E) :
    subspaceProj L hL p = closedSubmoduleStarProj L hL p := by
  let K : ClosedSubmodule ℝ E := ⟨L, hL⟩
  symm
  refine (eq_setProj_iff L.nonempty hL L.convex).mpr ⟨K.starProjection_apply_mem p, fun y hy ↦ ?_⟩
  have hsub : y - K.starProjection p ∈ K := K.sub_mem hy (K.starProjection_apply_mem p)
  exact (K.starProjection_inner_eq_zero p (y - K.starProjection p) hsub).le

/-- Coincidence between `subspaceProj L hL` and `Submodule.starProjection` whenever
`L.HasOrthogonalProjection` is available. -/
theorem subspaceProj_eq_starProjection (L : Submodule ℝ E) [L.HasOrthogonalProjection]
    (hL : IsClosed (L : Set E)) (p : E) :
    subspaceProj L hL p = L.starProjection p := by
  symm
  refine (eq_setProj_iff L.nonempty hL L.convex).mpr ⟨L.starProjection_apply_mem p, fun y hy ↦ ?_⟩
  have hsub : y - L.starProjection p ∈ L := L.sub_mem hy (L.starProjection_apply_mem p)
  exact (L.starProjection_inner_eq_zero p (y - L.starProjection p) hsub).le

/-- Scalar homogeneity of projection onto a closed linear subspace:
`subspaceProj L hL (α • p) = α • subspaceProj L hL p`. -/
theorem subspaceProj_smul (L : Submodule ℝ E) (hL : IsClosed (L : Set E)) (α : ℝ) (p : E) :
    subspaceProj L hL (α • p) = α • subspaceProj L hL p := by
  rw [subspaceProj_eq_closedSubmoduleStarProj, subspaceProj_eq_closedSubmoduleStarProj, map_smul]

/-- Additivity of projection onto a closed linear subspace:
`subspaceProj L hL (p + q) = subspaceProj L hL p + subspaceProj L hL q`. -/
theorem subspaceProj_add (L : Submodule ℝ E) (hL : IsClosed (L : Set E)) (p q : E) :
    subspaceProj L hL (p + q) = subspaceProj L hL p + subspaceProj L hL q := by
  rw [subspaceProj_eq_closedSubmoduleStarProj, subspaceProj_eq_closedSubmoduleStarProj,
    subspaceProj_eq_closedSubmoduleStarProj, map_add]

/-- Orthogonal decomposition of any vector `p : E` along a closed linear subspace `L` and its
orthogonal complement `Lᗮ`: `p = subspaceProj L hL p + subspaceProj Lᗮ L.isClosed_orthogonal p`. -/
theorem eq_subspaceProj_add_orthogonalProj (L : Submodule ℝ E) (hL : IsClosed (L : Set E))
    (p : E) :
    p = subspaceProj L hL p + subspaceProj Lᗮ L.isClosed_orthogonal p := by
  let K : ClosedSubmodule ℝ E := ⟨L, hL⟩
  have hK : subspaceProj L hL p = (K : Submodule ℝ E).starProjection p :=
    subspaceProj_eq_closedSubmoduleStarProj L hL p
  have hKorth :
      subspaceProj Lᗮ L.isClosed_orthogonal p = (K : Submodule ℝ E)ᗮ.starProjection p := by
    symm
    refine (eq_setProj_iff Lᗮ.nonempty L.isClosed_orthogonal Lᗮ.convex).mpr
      ⟨(K : Submodule ℝ E)ᗮ.starProjection_apply_mem p, fun y hy ↦ ?_⟩
    have hsub : y - (K : Submodule ℝ E)ᗮ.starProjection p ∈ (K : Submodule ℝ E)ᗮ :=
      (K : Submodule ℝ E)ᗮ.sub_mem hy ((K : Submodule ℝ E)ᗮ.starProjection_apply_mem p)
    exact ((K : Submodule ℝ E)ᗮ.starProjection_inner_eq_zero p
      (y - (K : Submodule ℝ E)ᗮ.starProjection p) hsub).le
  rw [hK, hKorth, (K : Submodule ℝ E).starProjection_orthogonal_val p, add_sub_cancel]

end Projections

/-! ### 4. Support functions and epigraphic reduction -/

section SupportAndEpigraphs

/-- Lower support function `supportFun X z = inf_{x ∈ X} inner ℝ x z` of a set `X : Set E`. -/
noncomputable def supportFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (z : E) : ℝ :=
  Optimization.lowerSupportFun X z

/-- Definitional unfolding of `supportFun`. -/
lemma supportFun_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (z : E) :
    supportFun X z = Optimization.lowerSupportFun X z :=
  rfl

/-- `sInf` formula for `supportFun X z`. -/
lemma supportFun_eq_sInf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (z : E) :
    supportFun X z = sInf ((fun x ↦ inner ℝ x z) '' X) :=
  Optimization.lowerSupportFun_def X z

/-- On any bounded set `X`, `supportFun X z ≤ inner ℝ x z` for every `x ∈ X`. -/
theorem supportFun_le_of_isBounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hb : Bornology.IsBounded X) (z : E) {x : E} (hx : x ∈ X) :
    supportFun X z ≤ inner ℝ x z :=
  Optimization.lowerSupportFun_le_of_isBounded hb z hx

/-- On any nonempty compact set `X`, `supportFun X z` is attained at some `x ∈ X`. -/
theorem exists_mem_inner_eq_supportFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hne : X.Nonempty) (hcomp : IsCompact X) (z : E) :
    ∃ x ∈ X, inner ℝ x z = supportFun X z :=
  Optimization.exists_mem_inner_eq_lowerSupportFun hne hcomp z

/-- Feasible polyhedron `{x : EuclideanSpace ℝ (Fin n) | ∀ i, inner ℝ (rowVec A i) x ≤ b i}`
for the standard-form linear program `min {c ⬝ᵥ x | A *ᵥ x ≤ b}`. -/
noncomputable def lpFeasiblePolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Optimization.innerPolyhedron (rowVec A) b

/-- Definitional unfolding of `lpFeasiblePolyhedron`. -/
lemma lpFeasiblePolyhedron_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    lpFeasiblePolyhedron A b = Optimization.innerPolyhedron (rowVec A) b :=
  rfl

/-- Membership in `lpFeasiblePolyhedron A b` coincides with primal feasibility
`IsLPPrimalFeasible`. -/
@[simp, grind =]
lemma mem_lpFeasiblePolyhedron_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpFeasiblePolyhedron A b ↔ IsLPPrimalFeasible A b x.ofLp := by
  rw [lpFeasiblePolyhedron_def, Optimization.mem_innerPolyhedron_iff, isLPPrimalFeasible_iff]
  refine forall_congr' fun i ↦ ?_
  rw [inner_rowVec_eq_mulVec_apply]

/-- Standard-form linear optimization expressed as evaluation of the lower support function
`supportFun (lpFeasiblePolyhedron A b) (WithLp.toLp 2 c)`. -/
theorem lp_eq_supportFun {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) :
    sInf ((fun x : Fin n → ℝ ↦ c ⬝ᵥ x) '' {x | IsLPPrimalFeasible A b x}) =
      supportFun (lpFeasiblePolyhedron A b) (WithLp.toLp 2 c) := by
  rw [supportFun_eq_sInf]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_lpFeasiblePolyhedron_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨WithLp.toLp 2 x, by simpa using hx, ?_⟩
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.ofLp, hx, ?_⟩
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun i _ ↦ rfl

/-- Any optimal solution `xStar` of `min {c ⬝ᵥ x | A *ᵥ x ≤ b}` achieves objective value equal to
`supportFun (lpFeasiblePolyhedron A b) (WithLp.toLp 2 c)`. -/
theorem IsLPPrimalOptimal.dotProduct_eq_supportFun {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c xStar : Fin n → ℝ} (hx : IsLPPrimalOptimal A b c xStar) :
    c ⬝ᵥ xStar = supportFun (lpFeasiblePolyhedron A b) (WithLp.toLp 2 c) := by
  rw [← lp_eq_supportFun]
  exact (show IsLeast ((fun x : Fin n → ℝ ↦ c ⬝ᵥ x) '' {x | IsLPPrimalFeasible A b x})
    (c ⬝ᵥ xStar) from
      ⟨⟨xStar, hx.1, rfl⟩, by rintro _ ⟨x', hx', rfl⟩; exact hx.2 x' hx'⟩).csInf_eq.symm

/-- Epigraph `{p : WithLp 2 (E × ℝ) | p.fst ∈ X ∧ f p.fst ≤ p.snd}` of `f : E → ℝ` over
`X : Set E`. -/
def nonlinearEpigraph {E : Type*} (X : Set E) (f : E → ℝ) : Set (WithLp 2 (E × ℝ)) :=
  Optimization.restrictedEpigraph X f

/-- Definitional unfolding of `nonlinearEpigraph`. -/
lemma nonlinearEpigraph_def {E : Type*} (X : Set E) (f : E → ℝ) :
    nonlinearEpigraph X f = Optimization.restrictedEpigraph X f :=
  rfl

/-- Membership characterization for `nonlinearEpigraph`. -/
@[simp, grind =]
lemma mem_nonlinearEpigraph_iff {E : Type*} {X : Set E} {f : E → ℝ} {p : WithLp 2 (E × ℝ)} :
    p ∈ nonlinearEpigraph X f ↔ p.fst ∈ X ∧ f p.fst ≤ p.snd :=
  Optimization.mem_restrictedEpigraph_iff

/-- Bounded epigraph truncation
`{p : WithLp 2 (E × ℝ) | p.fst ∈ X ∧ f p.fst ≤ p.snd ∧ p.snd ≤ fBar}` with upper ceiling `fBar`. -/
def boundedNonlinearEpigraph {E : Type*} (X : Set E) (f : E → ℝ) (fBar : ℝ) :
    Set (WithLp 2 (E × ℝ)) :=
  Optimization.boundedEpigraphSet X f fBar

/-- Definitional unfolding of `boundedNonlinearEpigraph`. -/
lemma boundedNonlinearEpigraph_def {E : Type*} (X : Set E) (f : E → ℝ) (fBar : ℝ) :
    boundedNonlinearEpigraph X f fBar = Optimization.boundedEpigraphSet X f fBar :=
  rfl

/-- Membership characterization for `boundedNonlinearEpigraph`. -/
@[simp, grind =]
lemma mem_boundedNonlinearEpigraph_iff {E : Type*} {X : Set E} {f : E → ℝ} {fBar : ℝ}
    {p : WithLp 2 (E × ℝ)} :
    p ∈ boundedNonlinearEpigraph X f fBar ↔ p.fst ∈ X ∧ f p.fst ≤ p.snd ∧ p.snd ≤ fBar :=
  Optimization.mem_boundedEpigraphSet_iff

/-- In a finite-dimensional real normed space, if `X` is compact and `f` is continuous on `X`,
then `boundedNonlinearEpigraph X f fBar` is compact. -/
theorem isCompact_boundedNonlinearEpigraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {f : E → ℝ} (hX : IsCompact X)
    (hf : ContinuousOn f X) (fBar : ℝ) :
    IsCompact (boundedNonlinearEpigraph X f fBar) :=
  Optimization.isCompact_boundedEpigraphSet hX hf fBar

/-- If `f` is convex on a convex set `X`, then `boundedNonlinearEpigraph X f fBar` is convex. -/
theorem convex_boundedNonlinearEpigraph {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {f : E → ℝ} (hf : ConvexOn ℝ X f) (fBar : ℝ) :
    Convex ℝ (boundedNonlinearEpigraph X f fBar) :=
  Optimization.convex_boundedEpigraphSet hf fBar

/-- Epigraphic reduction of nonlinear optimization over `X` to the lower support function of the
epigraph `nonlinearEpigraph X f` along `(0, 1)`. -/
theorem nonlinearOpt_eq_supportFun_epigraph {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) (f : E → ℝ) :
    sInf (f '' X) =
      supportFun (nonlinearEpigraph X f) (WithLp.toLp 2 ((0 : E), (1 : ℝ))) :=
  (Optimization.lowerSupportFun_restrictedEpigraph_eq X f).symm

/-- Epigraphic reduction of nonlinear optimization over `X` to the lower support function of the
bounded epigraph `boundedNonlinearEpigraph X f fBar` along `(0, 1)`, whenever `fBar` majorizes
`f x₀` at some `x₀ ∈ X`. -/
theorem nonlinearOpt_eq_supportFun_boundedEpigraph {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {f : E → ℝ} {fBar : ℝ}
    (hu : ∃ x₀ ∈ X, f x₀ ≤ fBar) :
    sInf (f '' X) =
      supportFun (boundedNonlinearEpigraph X f fBar) (WithLp.toLp 2 ((0 : E), (1 : ℝ))) :=
  (Optimization.lowerSupportFun_boundedEpigraphSet_eq hu).symm

/-- Epigraphic reduction of nonlinear optimization over `X` using the upper bound `f x₀`
provided by any feasible point `x₀ ∈ X`. -/
theorem nonlinearOpt_eq_supportFun_boundedEpigraph_at {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (f : E → ℝ) {x₀ : E} (hx₀ : x₀ ∈ X) :
    sInf (f '' X) =
      supportFun (boundedNonlinearEpigraph X f (f x₀)) (WithLp.toLp 2 ((0 : E), (1 : ℝ))) :=
  nonlinearOpt_eq_supportFun_boundedEpigraph ⟨x₀, hx₀, le_rfl⟩

/-- Epigraphic reduction of nonlinear optimization on a nonempty compact set `X` with continuous
objective `f` whenever `sInf (f '' X) ≤ fBar`. -/
theorem nonlinearOpt_eq_supportFun_boundedEpigraph_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E} {f : E → ℝ} {fBar : ℝ}
    (hne : X.Nonempty) (hcomp : IsCompact X) (hf : ContinuousOn f X)
    (hfBar : sInf (f '' X) ≤ fBar) :
    sInf (f '' X) =
      supportFun (boundedNonlinearEpigraph X f fBar) (WithLp.toLp 2 ((0 : E), (1 : ℝ))) := by
  obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne hf
  have hx₀_le : f x₀ ≤ fBar := by
    have hEq : f x₀ = sInf (f '' X) :=
      (show IsLeast (f '' X) (f x₀) from
        ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩).csInf_eq.symm
    exact hEq.trans_le hfBar
  exact nonlinearOpt_eq_supportFun_boundedEpigraph ⟨x₀, hx₀, hx₀_le⟩

end SupportAndEpigraphs

/-! ### 5. Asymptotic support-function convergence and `+ τ c` counterexample -/

section AsymptoticSupport

/-- **Asymptotic support-function convergence** for nearest-point selectors: for any nonempty
compact set `X : Set E`, direction `c : E`, base point `x0 : E`, and selector `P : ℝ → E`
satisfying `P τ ∈ VariationalAnalysis.nearestPts X (x0 - τ • c)` eventually as `τ → ∞`,
`inner ℝ (P τ) c` converges to `supportFun X c`. -/
theorem theorem1_asymptotic_supportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hne : X.Nonempty) (hcomp : IsCompact X)
    (x0 c : E) (P : ℝ → E)
    (hP : ∀ᶠ τ in Filter.atTop, P τ ∈ VariationalAnalysis.nearestPts X (x0 - τ • c)) :
    Filter.Tendsto (fun τ ↦ inner ℝ (P τ) c) Filter.atTop (nhds (supportFun X c)) :=
  Optimization.tendsto_inner_nearestPts_sub_smul hne hcomp x0 c P hP

/-- Finite-dimensional closed-and-bounded specialization of `theorem1_asymptotic_supportFun`. -/
theorem theorem1_asymptotic_supportFun_of_isClosed_isBounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} (hne : X.Nonempty)
    (hclosed : IsClosed X) (hbdd : Bornology.IsBounded X) (x0 c : E) (P : ℝ → E)
    (hP : ∀ᶠ τ in Filter.atTop, P τ ∈ VariationalAnalysis.nearestPts X (x0 - τ • c)) :
    Filter.Tendsto (fun τ ↦ inner ℝ (P τ) c) Filter.atTop (nhds (supportFun X c)) :=
  theorem1_asymptotic_supportFun hne (Metric.isCompact_of_isClosed_isBounded hclosed hbdd)
    x0 c P hP

/-- **Asymptotic support-function convergence** for the metric projection `setProj` onto a
nonempty compact convex set `X : Set E`. -/
theorem theorem1_asymptotic_supportFun_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} (hne : X.Nonempty)
    (hcomp : IsCompact X) (hconv : Convex ℝ X) (x0 c : E) :
    Filter.Tendsto
      (fun τ : ℝ ↦ inner ℝ (setProj X hne hcomp.isClosed hconv (x0 - τ • c)) c)
      Filter.atTop (nhds (supportFun X c)) :=
  Optimization.tendsto_inner_hilbertProjection_sub_smul hne hcomp hconv x0 c

/-- Finite-dimensional closed-and-bounded specialization of `theorem1_asymptotic_supportFun_convex`
for `setProj`. -/
theorem theorem1_asymptotic_supportFun_closed_bounded_convex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hbdd : Bornology.IsBounded X)
    (hconv : Convex ℝ X) (x0 c : E) :
    Filter.Tendsto
      (fun τ : ℝ ↦ inner ℝ (setProj X hne hclosed hconv (x0 - τ • c)) c)
      Filter.atTop (nhds (supportFun X c)) :=
  theorem1_asymptotic_supportFun_convex hne
    (Metric.isCompact_of_isClosed_isBounded hclosed hbdd) hconv x0 c

/-- Asymptotic epigraphic minimization: for a compact convex set `X`, continuous convex objective
`f : E → ℝ`, and upper bound `f x₀` at any `x₀ ∈ X`, the vertical coordinate of `setProj` onto
`boundedNonlinearEpigraph X f (f x₀)` along `p0 - τ • (0, 1)` converges to `sInf (f '' X)`. -/
theorem epigraph_asymptotic_opt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {f : E → ℝ} (hXcomp : IsCompact X)
    (hfcont : ContinuousOn f X) (hfconv : ConvexOn ℝ X f) {x₀ : E} (hx₀ : x₀ ∈ X)
    (p0 : WithLp 2 (E × ℝ)) :
    let K := boundedNonlinearEpigraph X f (f x₀)
    let hne : K.Nonempty := ⟨WithLp.toLp 2 (x₀, f x₀), ⟨hx₀, le_rfl, le_rfl⟩⟩
    let hclosed : IsClosed K :=
      Optimization.isClosed_boundedEpigraphSet hXcomp.isClosed hfcont (f x₀)
    let hconv : Convex ℝ K := convex_boundedNonlinearEpigraph hfconv (f x₀)
    Filter.Tendsto
      (fun τ : ℝ ↦
        (setProj K hne hclosed hconv (p0 - τ • WithLp.toLp 2 ((0 : E), (1 : ℝ)))).snd)
      Filter.atTop (nhds (sInf (f '' X))) := by
  intro K hne hclosed hconv
  have hlim := Optimization.tendsto_snd_hilbertProjection_boundedEpigraphSet
    hXcomp hfcont hfconv ⟨x₀, hx₀, le_rfl⟩ p0
  simpa only [setProj_def, K, boundedNonlinearEpigraph_def] using hlim

/-- **Quantitative $O(1/\tau)$ convergence rate** for asymptotic support-function projection:
there exists `C ≥ 0` such that for every `τ > 0` and any `y ∈ nearestPts X (x0 - τ • c)`,
`|inner ℝ y c - supportFun X c| ≤ C / τ`. -/
theorem theorem1_asymptotic_supportFun_rate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hne : X.Nonempty) (hcomp : IsCompact X)
    (x0 c : E) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ {y : E},
        y ∈ VariationalAnalysis.nearestPts X (x0 - τ • c) →
          |inner ℝ y c - supportFun X c| ≤ C / τ := by
  obtain ⟨xStar, hxStar, hxStar_eq⟩ := exists_mem_inner_eq_supportFun hne hcomp c
  refine ⟨‖xStar - x0‖ ^ 2 / 2, by positivity, fun {τ} hτ {y} hy ↦ ?_⟩
  have hlo : supportFun X c ≤ inner ℝ y c :=
    supportFun_le_of_isBounded hcomp.isBounded c (VariationalAnalysis.nearestPts_subset X _ hy)
  have hhi : inner ℝ y c ≤ supportFun X c + ‖xStar - x0‖ ^ 2 / (2 * τ) := by
    have h := Optimization.inner_nearestPts_sub_smul_le hxStar hτ hy
    rwa [hxStar_eq] at h
  rw [abs_of_nonneg (sub_nonneg.mpr hlo), sub_le_iff_le_add']
  have hdiv : ‖xStar - x0‖ ^ 2 / (2 * τ) = (‖xStar - x0‖ ^ 2 / 2) / τ := by
    ring
  rwa [← hdiv]

/-- **Quantitative $O(1/\tau)$ convergence rate** specialized to `setProj` on nonempty compact
convex sets. -/
theorem theorem1_asymptotic_supportFun_rate_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} (hne : X.Nonempty)
    (hcomp : IsCompact X) (hconv : Convex ℝ X) (x0 c : E) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {τ : ℝ}, 0 < τ →
        |inner ℝ (setProj X hne hcomp.isClosed hconv (x0 - τ • c)) c - supportFun X c| ≤ C / τ := by
  obtain ⟨C, hC, hrate⟩ := theorem1_asymptotic_supportFun_rate hne hcomp x0 c
  exact ⟨C, hC, fun {τ} hτ ↦ hrate hτ
    (Optimization.hilbertProjection_mem_nearestPts hne hcomp.isComplete hconv (x0 - τ • c))⟩

/-- **Counterexample to the literal `+ τ c` sign**: for `E = ℝ`, `X = Set.Icc 0 1`, `c = 1`, and
`x0 = 0`, we have `supportFun X c = 0`, whereas projecting along `x0 + τ • c` yields
`inner ℝ (setProj X hne hclosed hconv (x0 + τ • c)) c → 1 ≠ 0` as `τ → ∞`. -/
theorem theorem1_plus_sign_counterexample :
    let X : Set ℝ := Set.Icc 0 1
    let hne : X.Nonempty := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let hclosed : IsClosed X := isClosed_Icc
    let hconv : Convex ℝ X := convex_Icc 0 1
    let c : ℝ := 1
    let x0 : ℝ := 0
    supportFun X c = 0 ∧
      Filter.Tendsto
        (fun τ : ℝ ↦ inner ℝ (setProj X hne hclosed hconv (x0 + τ • c)) c)
        Filter.atTop (nhds 1) ∧
      ¬ Filter.Tendsto
        (fun τ : ℝ ↦ inner ℝ (setProj X hne hclosed hconv (x0 + τ • c)) c)
        Filter.atTop (nhds (supportFun X c)) := by
  intro X hne hclosed hconv c x0
  have himg : (fun x : ℝ ↦ inner ℝ x c) '' X = Set.Icc (0 : ℝ) 1 := by
    have hid : (fun x : ℝ ↦ inner ℝ x c) = id := by
      ext x
      simp [c]
    rw [hid, Set.image_id]
  have hsup : supportFun X c = 0 := by
    rw [supportFun_eq_sInf, himg, csInf_Icc zero_le_one]
  have htend1 :
      Filter.Tendsto
        (fun τ : ℝ ↦ inner ℝ (setProj X hne hclosed hconv (x0 + τ • c)) c)
        Filter.atTop (nhds 1) := by
    have hlim := Optimization.tendsto_inner_hilbertProjection_add_smul hne isCompact_Icc hconv x0 c
    rwa [himg, csSup_Icc zero_le_one] at hlim
  refine ⟨hsup, htend1, fun htend0 ↦ ?_⟩
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique htend1 (hsup ▸ htend0)
  exact one_ne_zero h01

end AsymptoticSupport

end Papers.arxiv_2309_03361
