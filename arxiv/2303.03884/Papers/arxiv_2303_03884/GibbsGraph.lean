module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Z. S. Boxonov, "On dynamical systems of quadratic stochastic operators constructed for bisexual
populations", arXiv:2303.03884, https://arxiv.org/abs/2303.03884. Original paper copyright (c)
2023 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.QuadraticStochastic.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Bisexual Quadratic Stochastic Operators and Graph–Gibbs Constructions

This module formalizes Sections 1–2 of Z. S. Boxonov, *On dynamical systems of quadratic
stochastic operators constructed for bisexual populations* (`arXiv:2303.03884`), using genuine
`Convexity.StdSimplex` and `SimpleGraph` carriers:

1. **General bisexual quadratic stochastic operators (`Section 1`)**:
   - `IsBisexualCubic`: nonnegativity and row-sum-one normalization for female and male
     heredity tensors `p^{(f)}_{ik,j}` and `p^{(m)}_{ik,l}`.
   - `bisexualQuadraticMapF`, `bisexualQuadraticMapM`,
     `IsBisexualCubic.bisexualQuadraticSimplexOp`, and `IsBisexualQSO`: the
     evolution operator on `Convexity.StdSimplex R F × Convexity.StdSimplex R M`, together with
     continuity and fixed-point convergence of convergent trajectories over `ℝ`.
2. **Graph–Gibbs QSOBP construction (`Section 2`)**:
   - `recombCellsF`, `recombCellsM`: the sets
     $\Omega^f(G, \sigma_1^f, \sigma_2^m)$ and $\Omega^m(G, \sigma_1^f, \sigma_2^m)$ of female and
     male configurations matching $\sigma_1^f$ or $\sigma_2^m$ on each connected component of $G$.
   - `gibbsCoeffF`, `gibbsCoeffM`, `gibbsQSOBP`: the Gibbs conditional
     heredity coefficients and induced QSOBP acting on `StdSimplex ℝ ↥F × StdSimplex ℝ ↥Fᶜ`.
3. **Identity characterization (`Theorem 1`) and source discrepancies**:
   - `gibbsQSOBP_eq_id_of_preconnected`: if $G$ is connected (or preconnected), then
     $V_\mu = \mathrm{id}$.
   - `gibbsQSOBP_eq_id_iff`: sharp necessary and sufficient criterion for
     $V_\mu = \mathrm{id}$ on a fixed partition $(F, M)$ (every pair $(\sigma_1^f, \sigma_2^m)$
     differs on at most one connected component of $G$).
   - `connected_iff_forall_gibbsQSOBP_eq_id`: universal characterization across all
     nonempty partitions $(F, M)$ when $\Lambda$ is nonempty and $|\Phi| \ge 2$.
   - `sum_singleSimplexGibbsMap_le_half` and
     `exists_disconnected_gibbsQSOBP_eq_id`: formal proofs documenting the single-simplex
     total-mass discrepancy in the literal formula for $V_\mu$ on $S(\Lambda, \Phi)$ and the
     two-vertex parity counterexample to the converse direction of Theorem 1 on $S(F) \times S(M)$.

## Main declarations

- `Papers.«arxiv-2303.03884».IsBisexualCubic`,
  `Papers.«arxiv-2303.03884».bisexualQuadraticMapF`,
  `Papers.«arxiv-2303.03884».bisexualQuadraticMapM`,
  `Papers.«arxiv-2303.03884».IsBisexualCubic.bisexualQuadraticSimplexOp`,
  `Papers.«arxiv-2303.03884».IsBisexualQSO`
- `Papers.«arxiv-2303.03884».recombCellsF`, `Papers.«arxiv-2303.03884».recombCellsM`,
  `Papers.«arxiv-2303.03884».recombWeightF`, `Papers.«arxiv-2303.03884».recombWeightM`,
  `Papers.«arxiv-2303.03884».gibbsCoeffF`, `Papers.«arxiv-2303.03884».gibbsCoeffM`,
  `Papers.«arxiv-2303.03884».gibbsQSOBP`
- `Papers.«arxiv-2303.03884».gibbsQSOBP_eq_id_of_preconnected`,
  `Papers.«arxiv-2303.03884».gibbsQSOBP_eq_id_iff`,
  `Papers.«arxiv-2303.03884».connected_iff_forall_gibbsQSOBP_eq_id`
- `Papers.«arxiv-2303.03884».singleSimplexGibbsMap`,
  `Papers.«arxiv-2303.03884».sum_singleSimplexGibbsMap_le_half`,
  `Papers.«arxiv-2303.03884».exists_connected_singleSimplexGibbsMap_sum_ne_one`,
  `Papers.«arxiv-2303.03884».exists_disconnected_gibbsQSOBP_eq_id`

## Source correspondence

- `main.tex` (`arXiv:2303.03884`):
  - Section 1 (`\ref{pfpm}`, `\ref{ksobp}`): `IsBisexualCubic`,
    `IsBisexualCubic.bisexualQuadraticSimplexOp`, `IsBisexualQSO`.
  - Section 2 (`\ref{hercoef}`, `\ref{m.kso}`, `\label{t1}`, `\ref{herid}`, `\ref{i.kso}`):
    `recombCellsF`, `recombCellsM`, `gibbsCoeffF`, `gibbsCoeffM`, `gibbsQSOBP`,
    `gibbsQSOBP_eq_id_of_preconnected`, `gibbsQSOBP_eq_id_iff`,
    `connected_iff_forall_gibbsQSOBP_eq_id`.

## Formalization notes

1. Section 2 defines $V_\mu$ on the single simplex $S(\Lambda, \Phi)$, on which the total mass
   of the output is bounded by $1/2$ (`sum_singleSimplexGibbsMap_le_half`). Interpreting
   $V_\mu$ on $S(F) \times S(M)$ validates the connected-graph identity proof.
2. Even on $S(F) \times S(M)$, a disconnected graph with a parity partition can still yield
   $V_\mu = \mathrm{id}$ (`exists_disconnected_gibbsQSOBP_eq_id`).
-/

@[expose] public section

namespace Papers.arxiv_2303_03884

open Convexity Dynamics Filter Function Set SimpleGraph
open scoped Topology

/-! ### General Bisexual Quadratic Stochastic Operators -/

section BisexualCubic

variable {F M R : Type*}

/-- A pair of heredity tensors `(pf, pm)` on female types `F` and male types `M` over `R` is
bisexual cubic stochastic if all entries are nonnegative and each parent pair `(i, k) : F × M`
yields unit probability mass on both `F` and `M`. -/
def IsBisexualCubic [Fintype F] [Fintype M] [Semiring R] [PartialOrder R]
    (pf : F → M → F → R) (pm : F → M → M → R) : Prop :=
  ((∀ i k j, 0 ≤ pf i k j) ∧ ∀ i k, ∑ j, pf i k j = 1) ∧
    ((∀ i k l, 0 ≤ pm i k l) ∧ ∀ i k, ∑ l, pm i k l = 1)

/-- Definitional unfolding of `Dynamics.IsBisexualCubic`. -/
theorem isBisexualCubic_def [Fintype F] [Fintype M] [Semiring R] [PartialOrder R]
    (pf : F → M → F → R) (pm : F → M → M → R) :
    IsBisexualCubic pf pm =
      (((∀ i k j, 0 ≤ pf i k j) ∧ ∀ i k, ∑ j, pf i k j = 1) ∧
        ((∀ i k l, 0 ≤ pm i k l) ∧ ∀ i k, ∑ l, pm i k l = 1)) :=
  rfl

/-- Logical characterization of `Dynamics.IsBisexualCubic`. -/
@[simp, grind =]
theorem isBisexualCubic_iff [Fintype F] [Fintype M] [Semiring R] [PartialOrder R]
    {pf : F → M → F → R} {pm : F → M → M → R} :
    IsBisexualCubic pf pm ↔
      ((∀ i k j, 0 ≤ pf i k j) ∧ ∀ i k, ∑ j, pf i k j = 1) ∧
        ((∀ i k l, 0 ≤ pm i k l) ∧ ∀ i k, ∑ l, pm i k l = 1) :=
  Iff.rfl

/-- Every female heredity entry of a bisexual cubic stochastic pair is nonnegative. -/
theorem IsBisexualCubic.nonnegF [Fintype F] [Fintype M] [Semiring R] [PartialOrder R]
    {pf : F → M → F → R} {pm : F → M → M → R} (hP : IsBisexualCubic pf pm)
    (i : F) (k : M) (j : F) : 0 ≤ pf i k j :=
  hP.1.1 i k j

/-- Every male heredity entry of a bisexual cubic stochastic pair is nonnegative. -/
theorem IsBisexualCubic.nonnegM [Fintype F] [Fintype M] [Semiring R] [PartialOrder R]
    {pf : F → M → F → R} {pm : F → M → M → R} (hP : IsBisexualCubic pf pm)
    (i : F) (k : M) (l : M) : 0 ≤ pm i k l :=
  hP.2.1 i k l

/-- Female heredity weights sum to `1` for every parent pair `(i, k) : F × M`. -/
theorem IsBisexualCubic.sumF_eq_one [Fintype F] [Fintype M] [Semiring R] [PartialOrder R]
    {pf : F → M → F → R} {pm : F → M → M → R} (hP : IsBisexualCubic pf pm)
    (i : F) (k : M) : ∑ j, pf i k j = 1 :=
  hP.1.2 i k

/-- Male heredity weights sum to `1` for every parent pair `(i, k) : F × M`. -/
theorem IsBisexualCubic.sumM_eq_one [Fintype F] [Fintype M] [Semiring R] [PartialOrder R]
    {pf : F → M → F → R} {pm : F → M → M → R} (hP : IsBisexualCubic pf pm)
    (i : F) (k : M) : ∑ l, pm i k l = 1 :=
  hP.2.2 i k

/-- The female bilinear offspring map `x'_j = ∑ i, ∑ k, pf i k j * x i * y k`. -/
def bisexualQuadraticMapF [Fintype F] [Fintype M] [Semiring R]
    (pf : F → M → F → R) (x : F → R) (y : M → R) : F → R :=
  fun j ↦ ∑ i, ∑ k, pf i k j * x i * y k

/-- Definitional unfolding of `Dynamics.bisexualQuadraticMapF`. -/
theorem bisexualQuadraticMapF_def [Fintype F] [Fintype M] [Semiring R]
    (pf : F → M → F → R) (x : F → R) (y : M → R) :
    bisexualQuadraticMapF pf x y = fun j ↦ ∑ i, ∑ k, pf i k j * x i * y k :=
  rfl

/-- Coordinatewise evaluation of `Dynamics.bisexualQuadraticMapF`. -/
@[simp, grind =]
theorem bisexualQuadraticMapF_apply [Fintype F] [Fintype M] [Semiring R]
    (pf : F → M → F → R) (x : F → R) (y : M → R) (j : F) :
    bisexualQuadraticMapF pf x y j = ∑ i, ∑ k, pf i k j * x i * y k :=
  rfl

/-- The male bilinear offspring map `y'_l = ∑ i, ∑ k, pm i k l * x i * y k`. -/
def bisexualQuadraticMapM [Fintype F] [Fintype M] [Semiring R]
    (pm : F → M → M → R) (x : F → R) (y : M → R) : M → R :=
  fun l ↦ ∑ i, ∑ k, pm i k l * x i * y k

/-- Definitional unfolding of `Dynamics.bisexualQuadraticMapM`. -/
theorem bisexualQuadraticMapM_def [Fintype F] [Fintype M] [Semiring R]
    (pm : F → M → M → R) (x : F → R) (y : M → R) :
    bisexualQuadraticMapM pm x y = fun l ↦ ∑ i, ∑ k, pm i k l * x i * y k :=
  rfl

/-- Coordinatewise evaluation of `Dynamics.bisexualQuadraticMapM`. -/
@[simp, grind =]
theorem bisexualQuadraticMapM_apply [Fintype F] [Fintype M] [Semiring R]
    (pm : F → M → M → R) (x : F → R) (y : M → R) (l : M) :
    bisexualQuadraticMapM pm x y l = ∑ i, ∑ k, pm i k l * x i * y k :=
  rfl

end BisexualCubic

section BisexualSimplexOperator

variable {F M R : Type*} [Fintype F] [Fintype M] [CommSemiring R] [PartialOrder R]

/-- Total female mass under `bisexualQuadraticMapF` equals `(∑ i, x i) * ∑ k, y k`. -/
theorem IsBisexualCubic.sum_bisexualQuadraticMapF {pf : F → M → F → R} {pm : F → M → M → R}
    (hP : IsBisexualCubic pf pm) (x : F → R) (y : M → R) :
    ∑ j, bisexualQuadraticMapF pf x y j = (∑ i, x i) * ∑ k, y k := by
  calc
    ∑ j, ∑ i, ∑ k, pf i k j * x i * y k
      = ∑ i, ∑ j, ∑ k, pf i k j * x i * y k := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, pf i k j * (x i * y k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = ∑ i, ∑ k, (∑ j, pf i k j) * (x i * y k) := by simp_rw [Finset.sum_mul]
    _ = ∑ i, ∑ k, x i * y k := by simp [hP.sumF_eq_one]
    _ = (∑ i, x i) * ∑ k, y k := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm

/-- Total male mass under `bisexualQuadraticMapM` equals `(∑ i, x i) * ∑ k, y k`. -/
theorem IsBisexualCubic.sum_bisexualQuadraticMapM {pf : F → M → F → R} {pm : F → M → M → R}
    (hP : IsBisexualCubic pf pm) (x : F → R) (y : M → R) :
    ∑ l, bisexualQuadraticMapM pm x y l = (∑ i, x i) * ∑ k, y k := by
  calc
    ∑ l, ∑ i, ∑ k, pm i k l * x i * y k
      = ∑ i, ∑ l, ∑ k, pm i k l * x i * y k := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, pm i k l * (x i * y k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          ring
    _ = ∑ i, ∑ k, (∑ l, pm i k l) * (x i * y k) := by simp_rw [Finset.sum_mul]
    _ = ∑ i, ∑ k, x i * y k := by simp [hP.sumM_eq_one]
    _ = (∑ i, x i) * ∑ k, y k := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm

variable [IsStrictOrderedRing R]

/-- The quadratic stochastic operator of a bisexual population (QSOBP)
`V : StdSimplex R F × StdSimplex R M → StdSimplex R F × StdSimplex R M` induced by a bisexual
cubic stochastic pair `(pf, pm)`. -/
noncomputable def IsBisexualCubic.bisexualQuadraticSimplexOp {pf : F → M → F → R}
    {pm : F → M → M → R} (hP : IsBisexualCubic pf pm)
    (z : StdSimplex R F × StdSimplex R M) : StdSimplex R F × StdSimplex R M where
  fst :=
    { weights := Finsupp.equivFunOnFinite.symm (bisexualQuadraticMapF pf z.1.weights z.2.weights)
      nonneg := fun j ↦ by
        simpa using Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (mul_nonneg (hP.nonnegF i k j) (z.1.weights_nonneg i))
            (z.2.weights_nonneg k)
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        have htot :
            ∑ j : F, (Finsupp.equivFunOnFinite.symm
              (bisexualQuadraticMapF pf z.1.weights z.2.weights)) j =
              ∑ j : F, bisexualQuadraticMapF pf z.1.weights z.2.weights j :=
          Finset.sum_congr rfl fun j _ ↦ by simp
        rw [htot, hP.sum_bisexualQuadraticMapF, z.1.total_of_fintype, z.2.total_of_fintype,
          mul_one] }
  snd :=
    { weights := Finsupp.equivFunOnFinite.symm (bisexualQuadraticMapM pm z.1.weights z.2.weights)
      nonneg := fun l ↦ by
        simpa using Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (mul_nonneg (hP.nonnegM i k l) (z.1.weights_nonneg i))
            (z.2.weights_nonneg k)
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        have htot :
            ∑ l : M, (Finsupp.equivFunOnFinite.symm
              (bisexualQuadraticMapM pm z.1.weights z.2.weights)) l =
              ∑ l : M, bisexualQuadraticMapM pm z.1.weights z.2.weights l :=
          Finset.sum_congr rfl fun l _ ↦ by simp
        rw [htot, hP.sum_bisexualQuadraticMapM, z.1.total_of_fintype, z.2.total_of_fintype,
          mul_one] }

/-- Female coordinate evaluation of `bisexualQuadraticSimplexOp`. -/
@[simp, grind =]
theorem weights_bisexualQuadraticSimplexOp_fst_apply {pf : F → M → F → R} {pm : F → M → M → R}
    (hP : IsBisexualCubic pf pm) (z : StdSimplex R F × StdSimplex R M) (j : F) :
    (hP.bisexualQuadraticSimplexOp z).1.weights j =
      bisexualQuadraticMapF pf z.1.weights z.2.weights j := by
  simp [IsBisexualCubic.bisexualQuadraticSimplexOp]

/-- Male coordinate evaluation of `bisexualQuadraticSimplexOp`. -/
@[simp, grind =]
theorem weights_bisexualQuadraticSimplexOp_snd_apply {pf : F → M → F → R} {pm : F → M → M → R}
    (hP : IsBisexualCubic pf pm) (z : StdSimplex R F × StdSimplex R M) (l : M) :
    (hP.bisexualQuadraticSimplexOp z).2.weights l =
      bisexualQuadraticMapM pm z.1.weights z.2.weights l := by
  simp [IsBisexualCubic.bisexualQuadraticSimplexOp]

/-- Evaluating `bisexualQuadraticSimplexOp` on pure vertex states `(single i, single k)` extracts
the female heredity distribution `pf i k`. -/
theorem weights_bisexualQuadraticSimplexOp_single_fst {pf : F → M → F → R} {pm : F → M → M → R}
    (hP : IsBisexualCubic pf pm) (i : F) (k : M) (j : F) :
    (hP.bisexualQuadraticSimplexOp (StdSimplex.single i, StdSimplex.single k)).1.weights j =
      pf i k j := by
  classical
  rw [weights_bisexualQuadraticSimplexOp_fst_apply, bisexualQuadraticMapF_apply,
    Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [Finsupp.single_eq_of_ne' (Ne.symm hk')]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    simp [Finsupp.single_eq_of_ne' (Ne.symm hi')]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Evaluating `bisexualQuadraticSimplexOp` on pure vertex states `(single i, single k)` extracts
the male heredity distribution `pm i k`. -/
theorem weights_bisexualQuadraticSimplexOp_single_snd {pf : F → M → F → R} {pm : F → M → M → R}
    (hP : IsBisexualCubic pf pm) (i : F) (k : M) (l : M) :
    (hP.bisexualQuadraticSimplexOp (StdSimplex.single i, StdSimplex.single k)).2.weights l =
      pm i k l := by
  classical
  rw [weights_bisexualQuadraticSimplexOp_snd_apply, bisexualQuadraticMapM_apply,
    Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [Finsupp.single_eq_of_ne' (Ne.symm hk')]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    simp [Finsupp.single_eq_of_ne' (Ne.symm hi')]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Predicate asserting that `V` is a quadratic stochastic operator of a bisexual population. -/
def IsBisexualQSO (V : StdSimplex R F × StdSimplex R M → StdSimplex R F × StdSimplex R M) : Prop :=
  ∃ (pf : F → M → F → R) (pm : F → M → M → R) (hP : IsBisexualCubic pf pm),
    V = hP.bisexualQuadraticSimplexOp

/-- Definitional unfolding of `Dynamics.IsBisexualQSO`. -/
theorem isBisexualQSO_def
    (V : StdSimplex R F × StdSimplex R M → StdSimplex R F × StdSimplex R M) :
    IsBisexualQSO V =
      ∃ (pf : F → M → F → R) (pm : F → M → M → R) (hP : IsBisexualCubic pf pm),
        V = hP.bisexualQuadraticSimplexOp :=
  rfl

/-- Logical characterization of `Dynamics.IsBisexualQSO`. -/
@[simp, grind =]
theorem isBisexualQSO_iff
    {V : StdSimplex R F × StdSimplex R M → StdSimplex R F × StdSimplex R M} :
    IsBisexualQSO V ↔
      ∃ (pf : F → M → F → R) (pm : F → M → M → R) (hP : IsBisexualCubic pf pm),
        V = hP.bisexualQuadraticSimplexOp :=
  Iff.rfl

/-- Every operator `hP.bisexualQuadraticSimplexOp` satisfies `Dynamics.IsBisexualQSO`. -/
theorem IsBisexualCubic.isBisexualQSO {pf : F → M → F → R} {pm : F → M → M → R}
    (hP : IsBisexualCubic pf pm) : IsBisexualQSO hP.bisexualQuadraticSimplexOp :=
  ⟨pf, pm, hP, rfl⟩

end BisexualSimplexOperator

section BisexualTopology

variable {F M R : Type*} [Fintype F] [Fintype M] [CommRing R] [PartialOrder R]
  [IsStrictOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Every QSOBP `hP.bisexualQuadraticSimplexOp` over a topological ordered ring is continuous. -/
@[fun_prop]
theorem IsBisexualCubic.continuous_bisexualQuadraticSimplexOp {pf : F → M → F → R}
    {pm : F → M → M → R} (hP : IsBisexualCubic pf pm) :
    Continuous hP.bisexualQuadraticSimplexOp := by
  refine Continuous.prodMk ?_ ?_
  · rw [(StdSimplex.isEmbedding_toFun_comp_weights R F).continuous_iff, continuous_pi_iff]
    intro j
    change Continuous fun z : StdSimplex R F × StdSimplex R M ↦
      ∑ i, ∑ k, pf i k j * z.1.weights i * z.2.weights k
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦ ?_
    exact (continuous_const.mul ((StdSimplex.continuous_weights_apply R i).comp continuous_fst)).mul
      ((StdSimplex.continuous_weights_apply R k).comp continuous_snd)
  · rw [(StdSimplex.isEmbedding_toFun_comp_weights R M).continuous_iff, continuous_pi_iff]
    intro l
    change Continuous fun z : StdSimplex R F × StdSimplex R M ↦
      ∑ i, ∑ k, pm i k l * z.1.weights i * z.2.weights k
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦ ?_
    exact (continuous_const.mul ((StdSimplex.continuous_weights_apply R i).comp continuous_fst)).mul
      ((StdSimplex.continuous_weights_apply R k).comp continuous_snd)

/-- Any convergent trajectory of `hP.bisexualQuadraticSimplexOp` converges to a fixed point. -/
theorem IsBisexualCubic.isFixedPt_of_tendsto_iterate [T2Space R] {pf : F → M → F → R}
    {pm : F → M → M → R} (hP : IsBisexualCubic pf pm)
    {z₀ zStar : StdSimplex R F × StdSimplex R M}
    (hz : Tendsto (fun n ↦ hP.bisexualQuadraticSimplexOp^[n] z₀) atTop (𝓝 zStar)) :
    IsFixedPt hP.bisexualQuadraticSimplexOp zStar :=
  _root_.isFixedPt_of_tendsto_iterate hz hP.continuous_bisexualQuadraticSimplexOp.continuousAt

end BisexualTopology

/-! ### Graph–Gibbs QSOBP Construction on Finite Graphs -/

section GibbsGraphConstruction

variable {Λ Φ : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype Φ] [DecidableEq Φ]

/-- Female recombination cell set `\Omega^f(G, \sigma_1, \sigma_2)`: all female cells `σ ∈ F`
whose restriction to every connected component of `G` agrees with `σ₁` or `σ₂`. -/
noncomputable def recombCellsF (G : SimpleGraph Λ) (F : Finset (Λ → Φ)) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) :
    Finset ↥F := by
  classical
  exact Finset.univ.filter fun σ : ↥F ↦
    ∀ c : G.ConnectedComponent,
      (∀ v, G.connectedComponentMk v = c → σ.1 v = σ₁.1 v) ∨
        (∀ v, G.connectedComponentMk v = c → σ.1 v = σ₂.1 v)

/-- Male recombination cell set `\Omega^m(G, \sigma_1, \sigma_2)`: all male cells `σ ∈ Fᶜ`
whose restriction to every connected component of `G` agrees with `σ₁` or `σ₂`. -/
noncomputable def recombCellsM (G : SimpleGraph Λ) (F : Finset (Λ → Φ)) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) :
    Finset ↥Fᶜ := by
  classical
  exact Finset.univ.filter fun σ : ↥Fᶜ ↦
    ∀ c : G.ConnectedComponent,
      (∀ v, G.connectedComponentMk v = c → σ.1 v = σ₁.1 v) ∨
        (∀ v, G.connectedComponentMk v = c → σ.1 v = σ₂.1 v)

/-- Membership characterization for `Dynamics.recombCellsF`. -/
@[simp, grind =]
theorem mem_recombCellsF (G : SimpleGraph Λ) (F : Finset (Λ → Φ)) (σ₁ σ : ↥F) (σ₂ : ↥Fᶜ) :
    σ ∈ recombCellsF G F σ₁ σ₂ ↔
      ∀ c : G.ConnectedComponent,
        (∀ v, G.connectedComponentMk v = c → σ.1 v = σ₁.1 v) ∨
          (∀ v, G.connectedComponentMk v = c → σ.1 v = σ₂.1 v) := by
  simp [recombCellsF]

/-- Membership characterization for `Dynamics.recombCellsM`. -/
@[simp, grind =]
theorem mem_recombCellsM (G : SimpleGraph Λ) (F : Finset (Λ → Φ)) (σ₁ : ↥F) (σ₂ σ : ↥Fᶜ) :
    σ ∈ recombCellsM G F σ₁ σ₂ ↔
      ∀ c : G.ConnectedComponent,
        (∀ v, G.connectedComponentMk v = c → σ.1 v = σ₁.1 v) ∨
          (∀ v, G.connectedComponentMk v = c → σ.1 v = σ₂.1 v) := by
  simp [recombCellsM]

/-- Every female parent `σ₁` belongs to `recombCellsF G F σ₁ σ₂`. -/
theorem mem_recombCellsF_self (G : SimpleGraph Λ) (F : Finset (Λ → Φ)) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) :
    σ₁ ∈ recombCellsF G F σ₁ σ₂ := by
  simp

/-- Every male parent `σ₂` belongs to `recombCellsM G F σ₁ σ₂`. -/
theorem mem_recombCellsM_self (G : SimpleGraph Λ) (F : Finset (Λ → Φ)) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) :
    σ₂ ∈ recombCellsM G F σ₁ σ₂ := by
  simp

/-- Total female Gibbs measure of `recombCellsF G F σ₁ σ₂`. -/
noncomputable def recombWeightF (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μF : StdSimplex ℝ ↥F) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) : ℝ :=
  ∑ τ ∈ recombCellsF G F σ₁ σ₂, μF.weights τ

/-- Definitional unfolding of `Dynamics.recombWeightF`. -/
theorem recombWeightF_def (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μF : StdSimplex ℝ ↥F) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) :
    recombWeightF G F μF σ₁ σ₂ = ∑ τ ∈ recombCellsF G F σ₁ σ₂, μF.weights τ :=
  rfl

/-- Total male Gibbs measure of `recombCellsM G F σ₁ σ₂`. -/
noncomputable def recombWeightM (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μM : StdSimplex ℝ ↥Fᶜ) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) : ℝ :=
  ∑ τ ∈ recombCellsM G F σ₁ σ₂, μM.weights τ

/-- Definitional unfolding of `Dynamics.recombWeightM`. -/
theorem recombWeightM_def (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μM : StdSimplex ℝ ↥Fᶜ) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) :
    recombWeightM G F μM σ₁ σ₂ = ∑ τ ∈ recombCellsM G F σ₁ σ₂, μM.weights τ :=
  rfl

/-- Strict positivity of `recombWeightF G F μF σ₁ σ₂` for strictly positive `μF`. -/
theorem recombWeightF_pos (G : SimpleGraph Λ) (F : Finset (Λ → Φ)) (μF : StdSimplex ℝ ↥F)
    (hμF : ∀ σ, 0 < μF.weights σ) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) :
    0 < recombWeightF G F μF σ₁ σ₂ := by
  rw [recombWeightF_def]
  exact Finset.sum_pos' (fun τ _ ↦ μF.weights_nonneg τ) ⟨σ₁, mem_recombCellsF_self .., hμF σ₁⟩

/-- Strict positivity of `recombWeightM G F μM σ₁ σ₂` for strictly positive `μM`. -/
theorem recombWeightM_pos (G : SimpleGraph Λ) (F : Finset (Λ → Φ)) (μM : StdSimplex ℝ ↥Fᶜ)
    (hμM : ∀ σ, 0 < μM.weights σ) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) :
    0 < recombWeightM G F μM σ₁ σ₂ := by
  rw [recombWeightM_def]
  exact Finset.sum_pos' (fun τ _ ↦ μM.weights_nonneg τ) ⟨σ₂, mem_recombCellsM_self .., hμM σ₂⟩

/-- Female Gibbs heredity coefficient `p^f_{σ₁ σ₂, σ}`. -/
noncomputable def gibbsCoeffF (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μF : StdSimplex ℝ ↥F) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) (σ : ↥F) : ℝ :=
  by
    classical
    exact if σ ∈ recombCellsF G F σ₁ σ₂ then μF.weights σ / recombWeightF G F μF σ₁ σ₂ else 0

/-- Definitional unfolding of `Dynamics.gibbsCoeffF`. -/
theorem gibbsCoeffF_def (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μF : StdSimplex ℝ ↥F) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) (σ : ↥F) :
    gibbsCoeffF G F μF σ₁ σ₂ σ =
      by classical exact
        if σ ∈ recombCellsF G F σ₁ σ₂ then μF.weights σ / recombWeightF G F μF σ₁ σ₂ else 0 :=
  rfl

/-- Evaluation of `gibbsCoeffF` on `recombCellsF`. -/
@[simp, grind =]
theorem gibbsCoeffF_of_mem {G : SimpleGraph Λ} {F : Finset (Λ → Φ)} {μF : StdSimplex ℝ ↥F}
    {σ₁ σ : ↥F} {σ₂ : ↥Fᶜ} (hσ : σ ∈ recombCellsF G F σ₁ σ₂) :
    gibbsCoeffF G F μF σ₁ σ₂ σ = μF.weights σ / recombWeightF G F μF σ₁ σ₂ := by
  classical simp [gibbsCoeffF, hσ]

/-- Evaluation of `gibbsCoeffF` outside `recombCellsF`. -/
@[simp, grind =]
theorem gibbsCoeffF_of_notMem {G : SimpleGraph Λ} {F : Finset (Λ → Φ)} {μF : StdSimplex ℝ ↥F}
    {σ₁ σ : ↥F} {σ₂ : ↥Fᶜ} (hσ : σ ∉ recombCellsF G F σ₁ σ₂) :
    gibbsCoeffF G F μF σ₁ σ₂ σ = 0 := by
  classical simp [gibbsCoeffF, hσ]

/-- Male Gibbs heredity coefficient `p^m_{σ₁ σ₂, σ}`. -/
noncomputable def gibbsCoeffM (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μM : StdSimplex ℝ ↥Fᶜ) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) (σ : ↥Fᶜ) : ℝ :=
  by
    classical
    exact if σ ∈ recombCellsM G F σ₁ σ₂ then μM.weights σ / recombWeightM G F μM σ₁ σ₂ else 0

/-- Definitional unfolding of `Dynamics.gibbsCoeffM`. -/
theorem gibbsCoeffM_def (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μM : StdSimplex ℝ ↥Fᶜ) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) (σ : ↥Fᶜ) :
    gibbsCoeffM G F μM σ₁ σ₂ σ =
      by classical exact
        if σ ∈ recombCellsM G F σ₁ σ₂ then μM.weights σ / recombWeightM G F μM σ₁ σ₂ else 0 :=
  rfl

/-- Evaluation of `gibbsCoeffM` on `recombCellsM`. -/
@[simp, grind =]
theorem gibbsCoeffM_of_mem {G : SimpleGraph Λ} {F : Finset (Λ → Φ)} {μM : StdSimplex ℝ ↥Fᶜ}
    {σ₁ : ↥F} {σ₂ σ : ↥Fᶜ} (hσ : σ ∈ recombCellsM G F σ₁ σ₂) :
    gibbsCoeffM G F μM σ₁ σ₂ σ = μM.weights σ / recombWeightM G F μM σ₁ σ₂ := by
  classical simp [gibbsCoeffM, hσ]

/-- Evaluation of `gibbsCoeffM` outside `recombCellsM`. -/
@[simp, grind =]
theorem gibbsCoeffM_of_notMem {G : SimpleGraph Λ} {F : Finset (Λ → Φ)} {μM : StdSimplex ℝ ↥Fᶜ}
    {σ₁ : ↥F} {σ₂ σ : ↥Fᶜ} (hσ : σ ∉ recombCellsM G F σ₁ σ₂) :
    gibbsCoeffM G F μM σ₁ σ₂ σ = 0 := by
  classical simp [gibbsCoeffM, hσ]

/-- The Gibbs heredity coefficients `(gibbsCoeffF, gibbsCoeffM)` form a bisexual cubic stochastic
pair whenever `μF` and `μM` are strictly positive on `F` and `Fᶜ`. -/
theorem isBisexualCubic_gibbsCoeff (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μF : StdSimplex ℝ ↥F) (μM : StdSimplex ℝ ↥Fᶜ)
    (hμF : ∀ σ, 0 < μF.weights σ) (hμM : ∀ σ, 0 < μM.weights σ) :
    IsBisexualCubic (gibbsCoeffF G F μF) (gibbsCoeffM G F μM) := by
  classical
  refine ⟨⟨fun σ₁ σ₂ σ ↦ ?_, fun σ₁ σ₂ ↦ ?_⟩, ⟨fun σ₁ σ₂ σ ↦ ?_, fun σ₁ σ₂ ↦ ?_⟩⟩
  · by_cases hσ : σ ∈ recombCellsF G F σ₁ σ₂
    · rw [gibbsCoeffF_of_mem hσ]
      exact div_nonneg (μF.weights_nonneg σ) (recombWeightF_pos G F μF hμF σ₁ σ₂).le
    · rw [gibbsCoeffF_of_notMem hσ]
  · have hpos : recombWeightF G F μF σ₁ σ₂ ≠ 0 :=
      (recombWeightF_pos G F μF hμF σ₁ σ₂).ne'
    calc
      ∑ σ : ↥F, gibbsCoeffF G F μF σ₁ σ₂ σ
        = ∑ σ : ↥F,
            if σ ∈ recombCellsF G F σ₁ σ₂ then μF.weights σ / recombWeightF G F μF σ₁ σ₂ else 0 :=
            Finset.sum_congr rfl fun σ _ ↦ gibbsCoeffF_def ..
      _ = ∑ σ ∈ recombCellsF G F σ₁ σ₂, μF.weights σ / recombWeightF G F μF σ₁ σ₂ := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = (∑ σ ∈ recombCellsF G F σ₁ σ₂, μF.weights σ) / recombWeightF G F μF σ₁ σ₂ :=
            (Finset.sum_div ..).symm
      _ = 1 := by rw [← recombWeightF_def, div_self hpos]
  · by_cases hσ : σ ∈ recombCellsM G F σ₁ σ₂
    · rw [gibbsCoeffM_of_mem hσ]
      exact div_nonneg (μM.weights_nonneg σ) (recombWeightM_pos G F μM hμM σ₁ σ₂).le
    · rw [gibbsCoeffM_of_notMem hσ]
  · have hpos : recombWeightM G F μM σ₁ σ₂ ≠ 0 :=
      (recombWeightM_pos G F μM hμM σ₁ σ₂).ne'
    calc
      ∑ σ : ↥Fᶜ, gibbsCoeffM G F μM σ₁ σ₂ σ
        = ∑ σ : ↥Fᶜ,
            if σ ∈ recombCellsM G F σ₁ σ₂ then μM.weights σ / recombWeightM G F μM σ₁ σ₂ else 0 :=
            Finset.sum_congr rfl fun σ _ ↦ gibbsCoeffM_def ..
      _ = ∑ σ ∈ recombCellsM G F σ₁ σ₂, μM.weights σ / recombWeightM G F μM σ₁ σ₂ := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = (∑ σ ∈ recombCellsM G F σ₁ σ₂, μM.weights σ) / recombWeightM G F μM σ₁ σ₂ :=
            (Finset.sum_div ..).symm
      _ = 1 := by rw [← recombWeightM_def, div_self hpos]

/-- The graph–Gibbs quadratic stochastic operator `V_μ : StdSimplex ℝ ↥F × StdSimplex ℝ ↥Fᶜ →
StdSimplex ℝ ↥F × StdSimplex ℝ ↥Fᶜ`. -/
noncomputable def gibbsQSOBP (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μF : StdSimplex ℝ ↥F) (μM : StdSimplex ℝ ↥Fᶜ)
    (hμF : ∀ σ, 0 < μF.weights σ) (hμM : ∀ σ, 0 < μM.weights σ) :
    StdSimplex ℝ ↥F × StdSimplex ℝ ↥Fᶜ → StdSimplex ℝ ↥F × StdSimplex ℝ ↥Fᶜ :=
  (isBisexualCubic_gibbsCoeff G F μF μM hμF hμM).bisexualQuadraticSimplexOp

/-- Female coordinate weights under `Dynamics.gibbsQSOBP`. -/
@[simp, grind =]
theorem weights_gibbsQSOBP_fst_apply (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μF : StdSimplex ℝ ↥F) (μM : StdSimplex ℝ ↥Fᶜ)
    (hμF : ∀ σ, 0 < μF.weights σ) (hμM : ∀ σ, 0 < μM.weights σ)
    (z : StdSimplex ℝ ↥F × StdSimplex ℝ ↥Fᶜ) (σ : ↥F) :
    (gibbsQSOBP G F μF μM hμF hμM z).1.weights σ =
      bisexualQuadraticMapF (gibbsCoeffF G F μF) z.1.weights z.2.weights σ :=
  weights_bisexualQuadraticSimplexOp_fst_apply _ z σ

/-- Male coordinate weights under `Dynamics.gibbsQSOBP`. -/
@[simp, grind =]
theorem weights_gibbsQSOBP_snd_apply (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μF : StdSimplex ℝ ↥F) (μM : StdSimplex ℝ ↥Fᶜ)
    (hμF : ∀ σ, 0 < μF.weights σ) (hμM : ∀ σ, 0 < μM.weights σ)
    (z : StdSimplex ℝ ↥F × StdSimplex ℝ ↥Fᶜ) (σ : ↥Fᶜ) :
    (gibbsQSOBP G F μF μM hμF hμM z).2.weights σ =
      bisexualQuadraticMapM (gibbsCoeffM G F μM) z.1.weights z.2.weights σ :=
  weights_bisexualQuadraticSimplexOp_snd_apply _ z σ

/-! ### Identity Characterization (Theorem 1) and Source Discrepancies -/

private lemma recombCells_singleton_of_preconnected (G : SimpleGraph Λ) (hG : G.Preconnected)
    (F : Finset (Λ → Φ)) (σ₁ : ↥F) (σ₂ : ↥Fᶜ) :
    recombCellsF G F σ₁ σ₂ = {σ₁} ∧ recombCellsM G F σ₁ σ₂ = {σ₂} := by
  have : Subsingleton G.ConnectedComponent := hG.subsingleton_connectedComponent
  have hsub : ∀ τ : Λ → Φ,
      (∀ c : G.ConnectedComponent,
        (∀ v, G.connectedComponentMk v = c → τ v = σ₁.1 v) ∨
          (∀ v, G.connectedComponentMk v = c → τ v = σ₂.1 v)) →
      τ = σ₁.1 ∨ τ = σ₂.1 := by
    intro τ hτ
    by_cases hΛ : IsEmpty Λ
    · exact Or.inl (funext fun v ↦ (hΛ.false v).elim)
    · rw [not_isEmpty_iff] at hΛ
      obtain ⟨v₀⟩ := hΛ
      rcases hτ (G.connectedComponentMk v₀) with h1 | h2
      · exact Or.inl (funext fun v ↦ h1 v (Subsingleton.elim _ _))
      · exact Or.inr (funext fun v ↦ h2 v (Subsingleton.elim _ _))
  refine ⟨Finset.ext fun σ ↦ ?_, Finset.ext fun σ ↦ ?_⟩
  · rw [mem_recombCellsF, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by simp⟩
    rcases hsub σ.1 h with heq | heq
    · exact Subtype.ext heq
    · exfalso
      have hm2 := σ₂.2
      rw [Finset.mem_compl] at hm2
      exact hm2 (heq ▸ σ.2)
  · rw [mem_recombCellsM, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by simp⟩
    rcases hsub σ.1 h with heq | heq
    · exfalso
      have hm := σ.2
      rw [Finset.mem_compl] at hm
      exact hm (heq ▸ σ₁.2)
    · exact Subtype.ext heq

private lemma gibbsQSOBP_eq_id_of_recombCells_singleton (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μF : StdSimplex ℝ ↥F) (μM : StdSimplex ℝ ↥Fᶜ)
    (hμF : ∀ σ, 0 < μF.weights σ) (hμM : ∀ σ, 0 < μM.weights σ)
    (hcells : ∀ (σ₁ : ↥F) (σ₂ : ↥Fᶜ),
      recombCellsF G F σ₁ σ₂ = {σ₁} ∧ recombCellsM G F σ₁ σ₂ = {σ₂}) :
    gibbsQSOBP G F μF μM hμF hμM = id := by
  classical
  ext z
  · rename_i σ
    rw [weights_gibbsQSOBP_fst_apply, bisexualQuadraticMapF_apply]
    have hcoeff : ∀ (σ₁ : ↥F) (σ₂ : ↥Fᶜ),
        gibbsCoeffF G F μF σ₁ σ₂ σ = if σ = σ₁ then 1 else 0 := fun σ₁ σ₂ ↦ by
      have hrc := (hcells σ₁ σ₂).1
      have hwt : recombWeightF G F μF σ₁ σ₂ = μF.weights σ₁ := by
        rw [recombWeightF_def, hrc, Finset.sum_singleton]
      split_ifs with h
      · subst h
        rw [gibbsCoeffF_of_mem (mem_recombCellsF_self ..), hwt, div_self (hμF σ).ne']
      · rw [gibbsCoeffF_of_notMem (by rw [hrc, Finset.mem_singleton]; exact h)]
    simp_rw [hcoeff]
    have hsum :
        ∑ σ₁ : ↥F, ∑ σ₂ : ↥Fᶜ,
            (if σ = σ₁ then (1 : ℝ) else 0) * z.1.weights σ₁ * z.2.weights σ₂ =
          ∑ σ₁ : ↥F, (if σ = σ₁ then z.1.weights σ₁ else 0) * ∑ σ₂ : ↥Fᶜ, z.2.weights σ₂ := by
      refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
      rw [← Finset.mul_sum]
      split_ifs <;> simp
    rw [hsum, z.2.total_of_fintype]
    simp
  · rename_i σ
    rw [weights_gibbsQSOBP_snd_apply, bisexualQuadraticMapM_apply]
    have hcoeff : ∀ (σ₁ : ↥F) (σ₂ : ↥Fᶜ),
        gibbsCoeffM G F μM σ₁ σ₂ σ = if σ = σ₂ then 1 else 0 := fun σ₁ σ₂ ↦ by
      have hrc := (hcells σ₁ σ₂).2
      have hwt : recombWeightM G F μM σ₁ σ₂ = μM.weights σ₂ := by
        rw [recombWeightM_def, hrc, Finset.sum_singleton]
      split_ifs with h
      · subst h
        rw [gibbsCoeffM_of_mem (mem_recombCellsM_self ..), hwt, div_self (hμM σ).ne']
      · rw [gibbsCoeffM_of_notMem (by rw [hrc, Finset.mem_singleton]; exact h)]
    simp_rw [hcoeff]
    rw [Finset.sum_comm]
    have hsum :
        ∑ σ₂ : ↥Fᶜ, ∑ σ₁ : ↥F,
            (if σ = σ₂ then (1 : ℝ) else 0) * z.1.weights σ₁ * z.2.weights σ₂ =
          ∑ σ₂ : ↥Fᶜ, (∑ σ₁ : ↥F, z.1.weights σ₁) * if σ = σ₂ then z.2.weights σ₂ else 0 := by
      refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
      split_ifs <;> ring
    rw [hsum, z.1.total_of_fintype]
    simp

/-- **Theorem 1 (`\label{t1}`, reverse implication)**: when the interaction graph `G` is
preconnected (in particular connected), the graph–Gibbs QSOBP `gibbsQSOBP G F μF μM hμF hμM`
equals the identity operator on `StdSimplex ℝ ↥F × StdSimplex ℝ ↥Fᶜ`. -/
theorem gibbsQSOBP_eq_id_of_preconnected (G : SimpleGraph Λ) (hG : G.Preconnected)
    (F : Finset (Λ → Φ)) (μF : StdSimplex ℝ ↥F) (μM : StdSimplex ℝ ↥Fᶜ)
    (hμF : ∀ σ, 0 < μF.weights σ) (hμM : ∀ σ, 0 < μM.weights σ) :
    gibbsQSOBP G F μF μM hμF hμM = id :=
  gibbsQSOBP_eq_id_of_recombCells_singleton G F μF μM hμF hμM
    (recombCells_singleton_of_preconnected G hG F)

/-- Sharp characterization of when `gibbsQSOBP G F μF μM hμF hμM = id` for a fixed partition
`(F, Fᶜ)`: it holds if and only if every female cell `σ₁ ∈ F` and male cell `σ₂ ∈ Fᶜ` disagree on
at most one connected component of `G`. -/
theorem gibbsQSOBP_eq_id_iff (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μF : StdSimplex ℝ ↥F) (μM : StdSimplex ℝ ↥Fᶜ)
    (hμF : ∀ σ, 0 < μF.weights σ) (hμM : ∀ σ, 0 < μM.weights σ) :
    gibbsQSOBP G F μF μM hμF hμM = id ↔
      ∀ (σ₁ : ↥F) (σ₂ : ↥Fᶜ), ∃ c₀ : G.ConnectedComponent,
        ∀ c ≠ c₀, ∀ v, G.connectedComponentMk v = c → σ₁.1 v = σ₂.1 v := by
  classical
  constructor
  · intro hid σ₁ σ₂
    by_contra htwo
    have htwo' : ∃ c₁ c₂ : G.ConnectedComponent, c₁ ≠ c₂ ∧
        (∃ v₁, G.connectedComponentMk v₁ = c₁ ∧ σ₁.1 v₁ ≠ σ₂.1 v₁) ∧
        (∃ v₂, G.connectedComponentMk v₂ = c₂ ∧ σ₁.1 v₂ ≠ σ₂.1 v₂) := by
      have hne : ∃ c₁ : G.ConnectedComponent,
          ∃ v₁, G.connectedComponentMk v₁ = c₁ ∧ σ₁.1 v₁ ≠ σ₂.1 v₁ := by
        by_contra h0
        push Not at h0
        apply htwo
        by_cases hne_c : Nonempty G.ConnectedComponent
        · exact ⟨Classical.arbitrary _, fun c _ v hv ↦ h0 c v hv⟩
        · rw [not_nonempty_iff] at hne_c
          have hlam : ¬ Nonempty Λ := fun h ↦ hne_c.false (G.connectedComponentMk h.some)
          have hσ_eq : σ₁.1 = σ₂.1 := funext fun v ↦ False.elim (hlam ⟨v⟩)
          have : σ₁.1 ∈ Fᶜ := hσ_eq ▸ σ₂.2
          exact (Finset.mem_compl.mp this σ₁.2).elim
      · obtain ⟨c₁, v₁, hv₁, hdiff₁⟩ := hne
        push Not at htwo
        obtain ⟨c₂, hc₂_ne, v₂, hv₂, hdiff₂⟩ := htwo c₁
        exact ⟨c₁, c₂, hc₂_ne.symm, ⟨v₁, hv₁, hdiff₁⟩, ⟨v₂, hv₂, hdiff₂⟩⟩
    obtain ⟨c₁, c₂, hc₁₂, ⟨v₁, hv₁, hdiff₁⟩, ⟨v₂, hv₂, hdiff₂⟩⟩ := htwo'
    let τ : Λ → Φ := fun v ↦ if G.connectedComponentMk v = c₁ then σ₂.1 v else σ₁.1 v
    have hτ_recomb : ∀ c : G.ConnectedComponent,
        (∀ v, G.connectedComponentMk v = c → τ v = σ₁.1 v) ∨
          (∀ v, G.connectedComponentMk v = c → τ v = σ₂.1 v) := fun c ↦ by
      by_cases hc : c = c₁
      · right; intro v hv; simp [τ, hc, hv]
      · left; intro v hv; simp [τ, hv, hc]
    have hτ_ne₁ : τ ≠ σ₁.1 := fun heq ↦ hdiff₁ (by
      have hcon := congr_fun heq v₁
      simpa [τ, hv₁] using hcon.symm)
    have hτ_ne₂ : τ ≠ σ₂.1 := fun heq ↦ hdiff₂ (by
      have hcon := congr_fun heq v₂
      simpa [τ, hv₂, hc₁₂.symm] using hcon)
    have hz_id := congr_arg (fun f ↦ f (StdSimplex.single σ₁, StdSimplex.single σ₂)) hid
    have hP := isBisexualCubic_gibbsCoeff G F μF μM hμF hμM
    by_cases hτF : τ ∈ F
    · let τF : ↥F := ⟨τ, hτF⟩
      have hτ_mem : τF ∈ recombCellsF G F σ₁ σ₂ := (mem_recombCellsF ..).mpr hτ_recomb
      have hfst := congr_arg (fun p ↦ p.1.weights τF) hz_id
      rw [weights_gibbsQSOBP_fst_apply] at hfst
      have hsingle :
          bisexualQuadraticMapF (gibbsCoeffF G F μF) (StdSimplex.single σ₁).weights
            (StdSimplex.single σ₂).weights τF = gibbsCoeffF G F μF σ₁ σ₂ τF := by
        simpa using weights_bisexualQuadraticSimplexOp_single_fst hP σ₁ σ₂ τF
      rw [hsingle, gibbsCoeffF_of_mem hτ_mem] at hfst
      have hzero : (StdSimplex.single σ₁ : StdSimplex ℝ ↥F).weights τF = 0 := by
        rw [StdSimplex.weights_single,
          Finsupp.single_eq_of_ne' (fun h ↦ hτ_ne₁ (congr_arg Subtype.val h.symm))]
      dsimp at hfst
      rw [hzero] at hfst
      exact (div_pos (hμF τF) (recombWeightF_pos G F μF hμF σ₁ σ₂)).ne' hfst
    · have hτM_mem : τ ∈ Fᶜ := Finset.mem_compl.mpr hτF
      let τM : ↥Fᶜ := ⟨τ, hτM_mem⟩
      have hτ_mem : τM ∈ recombCellsM G F σ₁ σ₂ := (mem_recombCellsM ..).mpr hτ_recomb
      have hsnd := congr_arg (fun p ↦ p.2.weights τM) hz_id
      rw [weights_gibbsQSOBP_snd_apply] at hsnd
      have hsingle :
          bisexualQuadraticMapM (gibbsCoeffM G F μM) (StdSimplex.single σ₁).weights
            (StdSimplex.single σ₂).weights τM = gibbsCoeffM G F μM σ₁ σ₂ τM := by
        simpa using weights_bisexualQuadraticSimplexOp_single_snd hP σ₁ σ₂ τM
      rw [hsingle, gibbsCoeffM_of_mem hτ_mem] at hsnd
      have hzero : (StdSimplex.single σ₂ : StdSimplex ℝ ↥Fᶜ).weights τM = 0 := by
        rw [StdSimplex.weights_single,
          Finsupp.single_eq_of_ne' (fun h ↦ hτ_ne₂ (congr_arg Subtype.val h.symm))]
      dsimp at hsnd
      rw [hzero] at hsnd
      exact (div_pos (hμM τM) (recombWeightM_pos G F μM hμM σ₁ σ₂)).ne' hsnd
  · intro hcomp
    refine gibbsQSOBP_eq_id_of_recombCells_singleton G F μF μM hμF hμM fun σ₁ σ₂ ↦ ?_
    obtain ⟨c₀, hc₀⟩ := hcomp σ₁ σ₂
    have hsub : ∀ τ : Λ → Φ,
        (∀ c : G.ConnectedComponent,
          (∀ v, G.connectedComponentMk v = c → τ v = σ₁.1 v) ∨
            (∀ v, G.connectedComponentMk v = c → τ v = σ₂.1 v)) →
        τ = σ₁.1 ∨ τ = σ₂.1 := fun τ hτ ↦ by
      rcases hτ c₀ with h1 | h2
      · left; ext v
        by_cases hcv : G.connectedComponentMk v = c₀
        · exact h1 v hcv
        · rcases hτ (G.connectedComponentMk v) with hv1 | hv2
          · exact hv1 v rfl
          · exact (hv2 v rfl).trans (hc₀ _ hcv v rfl).symm
      · right; ext v
        by_cases hcv : G.connectedComponentMk v = c₀
        · exact h2 v hcv
        · rcases hτ (G.connectedComponentMk v) with hv1 | hv2
          · exact (hv1 v rfl).trans (hc₀ _ hcv v rfl)
          · exact hv2 v rfl
    refine ⟨Finset.ext fun σ ↦ ?_, Finset.ext fun σ ↦ ?_⟩
    · rw [mem_recombCellsF, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by simp⟩
      rcases hsub σ.1 h with heq | heq
      · exact Subtype.ext heq
      · exfalso; exact (Finset.mem_compl.mp σ₂.2) (heq ▸ σ.2)
    · rw [mem_recombCellsM, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by simp⟩
      rcases hsub σ.1 h with heq | heq
      · exfalso; exact (Finset.mem_compl.mp σ.2) (heq ▸ σ₁.2)
      · exact Subtype.ext heq

private lemma barycenter_weights_pos {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) :
    0 < (StdSimplex.barycenter : StdSimplex ℝ ι).weights i := by
  rw [StdSimplex.weights_barycenter_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- Universal characterization of connectivity across all nontrivial partitions `(F, Fᶜ)` when
`Λ` is nonempty and `|Φ| ≥ 2`. -/
theorem connected_iff_forall_gibbsQSOBP_eq_id [Nonempty Λ] (hΦ : 2 ≤ Fintype.card Φ)
    (G : SimpleGraph Λ) :
    G.Connected ↔
      ∀ (F : Finset (Λ → Φ)) (_ : F.Nonempty) (_ : Fᶜ.Nonempty)
        (μF : StdSimplex ℝ ↥F) (μM : StdSimplex ℝ ↥Fᶜ)
        (hμF : ∀ σ, 0 < μF.weights σ) (hμM : ∀ σ, 0 < μM.weights σ),
        gibbsQSOBP G F μF μM hμF hμM = id := by
  classical
  constructor
  · intro hG F _ _ μF μM hμF hμM
    exact gibbsQSOBP_eq_id_of_preconnected G hG.preconnected F μF μM hμF hμM
  · intro hall
    by_contra hnot
    have hnot_pre : ¬ G.Preconnected := fun hp ↦ hnot ⟨hp⟩
    simp only [SimpleGraph.Preconnected, not_forall] at hnot_pre
    obtain ⟨u, v, huv⟩ := hnot_pre
    have hcomp_ne : G.connectedComponentMk u ≠ G.connectedComponentMk v := fun h ↦
      huv (SimpleGraph.ConnectedComponent.exact h)
    have : Nontrivial Φ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne Φ
    let σ₁ : Λ → Φ := fun _ ↦ a
    let σ₂ : Λ → Φ := fun w ↦ if w = u ∨ w = v then b else a
    let F : Finset (Λ → Φ) := {σ₁}
    have hF_ne : F.Nonempty := ⟨σ₁, Finset.mem_singleton_self σ₁⟩
    have hσ₂_mem : σ₂ ∈ Fᶜ := by
      rw [Finset.mem_compl, Finset.mem_singleton]
      intro h
      have hu := congr_fun h u
      simp [σ₁, σ₂, hab.symm] at hu
    have hM_ne : Fᶜ.Nonempty := ⟨σ₂, hσ₂_mem⟩
    let : Nonempty ↥F := ⟨⟨σ₁, Finset.mem_singleton_self σ₁⟩⟩
    let : Nonempty ↥Fᶜ := ⟨⟨σ₂, hσ₂_mem⟩⟩
    let μF : StdSimplex ℝ ↥F := StdSimplex.barycenter
    let μM : StdSimplex ℝ ↥Fᶜ := StdSimplex.barycenter
    have hid := hall F hF_ne hM_ne μF μM barycenter_weights_pos barycenter_weights_pos
    rw [gibbsQSOBP_eq_id_iff] at hid
    obtain ⟨c₀, hc₀⟩ := hid ⟨σ₁, Finset.mem_singleton_self σ₁⟩ ⟨σ₂, hσ₂_mem⟩
    by_cases huc₀ : G.connectedComponentMk u = c₀
    · have hvc₀ : G.connectedComponentMk v ≠ c₀ := fun hv ↦ hcomp_ne (huc₀.trans hv.symm)
      have hv_eq := hc₀ _ hvc₀ v rfl
      simp [σ₁, σ₂, hab] at hv_eq
    · have hu_eq := hc₀ _ huc₀ u rfl
      simp [σ₁, σ₂, hab] at hu_eq

/-- Literal single-simplex formula from Section 2 acting on `lam : StdSimplex ℝ (Λ → Φ)`
(where female and male cells together sum to `1`). -/
noncomputable def singleSimplexGibbsMap (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μF : StdSimplex ℝ ↥F) (μM : StdSimplex ℝ ↥Fᶜ)
    (lam : StdSimplex ℝ (Λ → Φ)) (σ : Λ → Φ) : ℝ :=
  by
    classical
    exact if hσ : σ ∈ F then
      ∑ σ₁ : ↥F, ∑ σ₂ : ↥Fᶜ,
        gibbsCoeffF G F μF σ₁ σ₂ ⟨σ, hσ⟩ * lam.weights σ₁.1 * lam.weights σ₂.1
    else
      ∑ σ₁ : ↥F, ∑ σ₂ : ↥Fᶜ,
        gibbsCoeffM G F μM σ₁ σ₂ ⟨σ, Finset.mem_compl.mpr hσ⟩ * lam.weights σ₁.1 * lam.weights σ₂.1

/-- **Erratum 1(a)**: For any finite graph `G` and partition `(F, Fᶜ)`, the total mass of the
literal single-simplex operator `singleSimplexGibbsMap` on `lam : StdSimplex ℝ (Λ → Φ)` equals
`2 * (∑ σ₁ ∈ F, lam σ₁) * (∑ σ₂ ∈ Fᶜ, lam σ₂) ≤ 1 / 2`, so it never lies in `StdSimplex ℝ (Λ → Φ)`
and cannot equal `id`, even when `G` is connected. -/
theorem sum_singleSimplexGibbsMap_le_half (G : SimpleGraph Λ) (F : Finset (Λ → Φ))
    (μF : StdSimplex ℝ ↥F) (μM : StdSimplex ℝ ↥Fᶜ)
    (hμF : ∀ σ, 0 < μF.weights σ) (hμM : ∀ σ, 0 < μM.weights σ)
    (lam : StdSimplex ℝ (Λ → Φ)) :
    ∑ σ : Λ → Φ, singleSimplexGibbsMap G F μF μM lam σ ≤ 1 / 2 := by
  classical
  have hP := isBisexualCubic_gibbsCoeff G F μF μM hμF hμM
  let sF : ℝ := ∑ σ₁ : ↥F, lam.weights σ₁.1
  let sM : ℝ := ∑ σ₂ : ↥Fᶜ, lam.weights σ₂.1
  have hsum_F : ∑ σ : ↥F, singleSimplexGibbsMap G F μF μM lam σ.1 = sF * sM := by
    have heq : ∀ σ : ↥F, singleSimplexGibbsMap G F μF μM lam σ.1 =
        bisexualQuadraticMapF (gibbsCoeffF G F μF) (fun σ₁ : ↥F ↦ lam.weights σ₁.1)
          (fun σ₂ : ↥Fᶜ ↦ lam.weights σ₂.1) σ := fun σ ↦ by
      simp [singleSimplexGibbsMap, σ.2, bisexualQuadraticMapF]
    simp_rw [heq]
    exact hP.sum_bisexualQuadraticMapF (fun σ₁ : ↥F ↦ lam.weights σ₁.1)
      (fun σ₂ : ↥Fᶜ ↦ lam.weights σ₂.1)
  have hsum_M : ∑ σ : ↥Fᶜ, singleSimplexGibbsMap G F μF μM lam σ.1 = sF * sM := by
    have heq : ∀ σ : ↥Fᶜ, singleSimplexGibbsMap G F μF μM lam σ.1 =
        bisexualQuadraticMapM (gibbsCoeffM G F μM) (fun σ₁ : ↥F ↦ lam.weights σ₁.1)
          (fun σ₂ : ↥Fᶜ ↦ lam.weights σ₂.1) σ := fun σ ↦ by
      have hnot : σ.1 ∉ F := Finset.mem_compl.mp σ.2
      simp [singleSimplexGibbsMap, hnot, bisexualQuadraticMapM]
    simp_rw [heq]
    exact hP.sum_bisexualQuadraticMapM (fun σ₁ : ↥F ↦ lam.weights σ₁.1)
      (fun σ₂ : ↥Fᶜ ↦ lam.weights σ₂.1)
  have hsplit : ∑ σ : Λ → Φ, singleSimplexGibbsMap G F μF μM lam σ =
      (∑ σ : ↥F, singleSimplexGibbsMap G F μF μM lam σ.1) +
        ∑ σ : ↥Fᶜ, singleSimplexGibbsMap G F μF μM lam σ.1 := by
    rw [← Finset.sum_add_sum_compl F]
    congr 1
    · exact (Finset.sum_attach F fun σ ↦ singleSimplexGibbsMap G F μF μM lam σ).symm
    · exact (Finset.sum_attach Fᶜ fun σ ↦ singleSimplexGibbsMap G F μF μM lam σ).symm
  have hs_add : sF + sM = 1 := by
    change (∑ σ₁ ∈ F.attach, lam.weights σ₁.1) + ∑ σ₂ ∈ Fᶜ.attach, lam.weights σ₂.1 = 1
    rw [Finset.sum_attach F fun σ ↦ lam.weights σ,
      Finset.sum_attach Fᶜ fun σ ↦ lam.weights σ,
      Finset.sum_add_sum_compl, lam.total_of_fintype]
  have hineq : 2 * (sF * sM) ≤ 1 / 2 := by
    nlinarith [sq_nonneg (sF - sM)]
  linarith [hsplit, hsum_F, hsum_M, hineq]

/-- **Erratum 1(a) witness**: on the connected two-vertex graph `⊤ : SimpleGraph (Fin 2)` with
alleles `Fin 2`, `singleSimplexGibbsMap` has total mass strictly less than `1` for every
`lam : StdSimplex ℝ (Fin 2 → Fin 2)`. -/
theorem exists_connected_singleSimplexGibbsMap_sum_ne_one :
    ∃ (G : SimpleGraph (Fin 2)) (F : Finset (Fin 2 → Fin 2))
      (μF : StdSimplex ℝ ↥F) (μM : StdSimplex ℝ ↥Fᶜ),
      G.Connected ∧ (∀ σ, 0 < μF.weights σ) ∧ (∀ σ, 0 < μM.weights σ) ∧
        ∀ lam : StdSimplex ℝ (Fin 2 → Fin 2),
          ∑ σ : Fin 2 → Fin 2, singleSimplexGibbsMap G F μF μM lam σ ≠ 1 := by
  let G : SimpleGraph (Fin 2) := ⊤
  let σ₀ : Fin 2 → Fin 2 := ![0, 0]
  let F : Finset (Fin 2 → Fin 2) := {σ₀}
  have hσ₁_mem : ![1, 1] ∈ Fᶜ := by
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro h
    have h0 := congr_fun h 0
    simp [σ₀] at h0
  let : Nonempty ↥F := ⟨⟨σ₀, Finset.mem_singleton_self σ₀⟩⟩
  let : Nonempty ↥Fᶜ := ⟨⟨![1, 1], hσ₁_mem⟩⟩
  let μF : StdSimplex ℝ ↥F := StdSimplex.barycenter
  let μM : StdSimplex ℝ ↥Fᶜ := StdSimplex.barycenter
  refine ⟨G, F, μF, μM, SimpleGraph.connected_top, barycenter_weights_pos, barycenter_weights_pos,
    fun lam ↦ ?_⟩
  linarith [sum_singleSimplexGibbsMap_le_half G F μF μM
    barycenter_weights_pos barycenter_weights_pos lam]

/-- **Erratum 1(b) counterexample**: on the disconnected two-vertex edgeless graph
`⊥ : SimpleGraph (Fin 2)` with `Φ = Fin 2` and the parity partition
`F = {![0, 0], ![1, 1]}`, `M = {![0, 1], ![1, 0]}`, every pair `(σ₁, σ₂) ∈ F × M` differs on
only one connected component, so `gibbsQSOBP = id` despite `G` being disconnected. -/
theorem exists_disconnected_gibbsQSOBP_eq_id :
    ∃ (G : SimpleGraph (Fin 2)) (F : Finset (Fin 2 → Fin 2))
      (μF : StdSimplex ℝ ↥F) (μM : StdSimplex ℝ ↥Fᶜ)
      (hμF : ∀ σ, 0 < μF.weights σ) (hμM : ∀ σ, 0 < μM.weights σ),
      ¬ G.Connected ∧ F.Nonempty ∧ Fᶜ.Nonempty ∧
        gibbsQSOBP G F μF μM hμF hμM = id := by
  let G : SimpleGraph (Fin 2) := ⊥
  let F : Finset (Fin 2 → Fin 2) := Finset.univ.filter fun σ ↦ σ 0 = σ 1
  have hF_ne : F.Nonempty := ⟨![0, 0], by simp [F]⟩
  have hM_ne : Fᶜ.Nonempty := ⟨![0, 1], by simp [F]⟩
  let : Nonempty ↥F := ⟨⟨![0, 0], by simp [F]⟩⟩
  let : Nonempty ↥Fᶜ := ⟨⟨![0, 1], by simp [F]⟩⟩
  let μF : StdSimplex ℝ ↥F := StdSimplex.barycenter
  let μM : StdSimplex ℝ ↥Fᶜ := StdSimplex.barycenter
  refine ⟨G, F, μF, μM, barycenter_weights_pos, barycenter_weights_pos,
    SimpleGraph.not_connected_bot, hF_ne, hM_ne, ?_⟩
  rw [gibbsQSOBP_eq_id_iff]
  intro σ₁ σ₂
  have h1 : σ₁.1 0 = σ₁.1 1 := (Finset.mem_filter.mp σ₁.2).2
  have h2 : σ₂.1 0 ≠ σ₂.1 1 := by
    have hm := Finset.mem_compl.mp σ₂.2
    simpa [F] using hm
  by_cases h0 : σ₁.1 0 = σ₂.1 0
  · refine ⟨G.connectedComponentMk 1, fun c hc v hv ↦ ?_⟩
    have hv_ne1 : v ≠ 1 := fun hv1 ↦ hc (hv1 ▸ hv.symm)
    have hv0 : v = 0 := by fin_cases v <;> first | rfl | exact (hv_ne1 rfl).elim
    simpa [hv0] using h0
  · have h1_eq : σ₁.1 1 = σ₂.1 1 := by
      have hv1 : (σ₁.1 0).val = (σ₁.1 1).val := congr_arg Fin.val h1
      have hv2 : (σ₂.1 0).val ≠ (σ₂.1 1).val := fun hv ↦ h2 (Fin.ext hv)
      have hv0 : (σ₁.1 0).val ≠ (σ₂.1 0).val := fun hv ↦ h0 (Fin.ext hv)
      exact Fin.ext (by omega)
    refine ⟨G.connectedComponentMk 0, fun c hc v hv ↦ ?_⟩
    have hv_ne0 : v ≠ 0 := fun hv0 ↦ hc (hv0 ▸ hv.symm)
    have hv1 : v = 1 := by fin_cases v <;> first | exact (hv_ne0 rfl).elim | rfl
    simpa [hv1] using h1_eq

end GibbsGraphConstruction

end Papers.arxiv_2303_03884
