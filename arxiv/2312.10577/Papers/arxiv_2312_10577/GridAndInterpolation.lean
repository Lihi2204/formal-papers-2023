module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Kong, Hongfei Fu, "A fast fractional
   block-centered finite difference method for two-sided space-fractional diffusion equations on
   general nonuniform grids", arXiv:2312.10577, https://arxiv.org/abs/2312.10577. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn

/-!
# Nonuniform Staggered Grids, Finite-Difference Operators, and Piecewise Linear Interpolation

Formalizes nonuniform spatial partitions, staggered cell-centered grids, discrete difference
operators, two-point boundary extrapolations, piecewise linear interpolation $\mathcal{L}_h[v]$,
and second-order Peano remainder and global interpolation error bounds from Section 2 of Meijie
Kong and Hongfei Fu, "A fast fractional block-centered finite difference method for two-sided
space-fractional diffusion equations on general nonuniform grids" (`arXiv:2312.10577`).

## Main declarations

* `NonuniformGrid`, `cellSize`, `maxCellSize`, `staggeredNode`, `staggeredStepLeft`,
  `staggeredStepInterior`, `staggeredStepRight`, `staggeredPartition`: nonuniform spatial partition
  $a = x_{1/2} < \dots < x_{M+1/2} = b$ ($M \ge 2$) and staggered dual grid.
* `NonuniformGrid.primalDiff`, `NonuniformGrid.fluxDiff`,
  `NonuniformGrid.sum_cellSize_mul_fluxDiff_eq`, `NonuniformGrid.sum_cellSize_mul_fluxDiff_mul_eq`:
  primal and flux finite differences, discrete telescoping conservation, and summation by parts.
* `NonuniformGrid.extrapLeft`, `NonuniformGrid.extrapRight`, `NonuniformGrid.piecewiseLinearInterp`,
  `NonuniformGrid.continuous_piecewiseLinearInterp`, `NonuniformGrid.piecewiseLinearInterp_linear`,
  `NonuniformGrid.piecewiseLinearInterp_const`: two-point boundary extrapolations and globally
  continuous, linear-exact piecewise linear interpolant $\mathcal{L}_h[v]$.
* `NonuniformGrid.abs_extrapLeft_sub_le`, `NonuniformGrid.abs_extrapRight_sub_le`,
  `NonuniformGrid.abs_piecewiseLinearInterp_sub_le`: sharp $\frac{3}{8} K_2 h^2$ second-order
  boundary extrapolation and global interpolation error bounds on $[a, b]$.

## Source correspondence

* `Fast_BCFD.Revision.tex`:
  - Section 2 (grids & difference operators): `NonuniformGrid`, `cellSize`, `maxCellSize`,
    `staggeredNode`, `staggeredStepLeft`, `staggeredStepInterior`, `staggeredStepRight`,
    `staggeredPartition`, `primalDiff`, `fluxDiff`, `sum_cellSize_mul_fluxDiff_eq`,
    `sum_cellSize_mul_fluxDiff_mul_eq`.
  - Section 2, `\eqref{equ:interpolation}` (extrapolation & $\mathcal{L}_h[v]$): `extrapLeft`,
    `extrapRight`, `piecewiseLinearInterp`, `piecewiseLinearInterp_eq_left`,
    `piecewiseLinearInterp_eq_interior`, `piecewiseLinearInterp_eq_right`,
    `piecewiseLinearInterp_a`, `piecewiseLinearInterp_b`, `piecewiseLinearInterp_staggeredNode`,
    `continuous_piecewiseLinearInterp`, `piecewiseLinearInterp_linear`,
    `piecewiseLinearInterp_const`, `abs_extrapLeft_sub_le`, `abs_extrapRight_sub_le`,
    `abs_piecewiseLinearInterp_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2312_10577

private theorem sum_fin_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f ⟨n, Nat.lt_succ_self n⟩ - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, show ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) from rfl,
      ih (fun i ↦ f i.castSucc)]
    change f (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc - f 0 +
      (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ -
        f (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc) = _
    ring

/-! ### 1. Nonuniform Spatial Partition and Staggered Cell-Centered Grid -/

/-- A nonuniform spatial partition $a = x_{1/2} < x_{3/2} < \dots < x_{M+1/2} = b$ of $[a, b]$
into $M \ge 2$ subintervals. -/
@[ext]
structure NonuniformGrid (M : ℕ) where
  /-- Left endpoint $a$ of the spatial domain $[a, b]$. -/
  a : ℝ
  /-- Right endpoint $b$ of the spatial domain $[a, b]$. -/
  b : ℝ
  /-- Domain non-degeneracy $a < b$. -/
  hab : a < b
  /-- Minimum cell count $M \ge 2$ required for two-point boundary extrapolation. -/
  hM : 2 ≤ M
  /-- Strictly increasing primary interface nodes $x_{i+1/2}$ indexed by `Fin (M + 1)`. -/
  xHalf : Fin (M + 1) → ℝ
  /-- Strict monotonicity of the interface nodes $x_{i+1/2}$. -/
  strictMono_xHalf : StrictMono xHalf
  /-- Left boundary condition $x_{1/2} = a$. -/
  xHalf_zero : xHalf 0 = a
  /-- Right boundary condition $x_{M+1/2} = b$. -/
  xHalf_last : xHalf ⟨M, Nat.lt_succ_self M⟩ = b

namespace NonuniformGrid

variable {M : ℕ}

/-- Primal cell width $h_i = x_{i+1/2} - x_{i-1/2}$ for $i \in \mathrm{Fin}\ M$. -/
def cellSize (G : NonuniformGrid M) (i : Fin M) : ℝ := G.xHalf i.succ - G.xHalf i.castSucc

/-- Definitional formula for `NonuniformGrid.cellSize`. -/
lemma cellSize_def (G : NonuniformGrid M) :
    G.cellSize = fun i ↦ G.xHalf i.succ - G.xHalf i.castSucc := rfl

/-- Evaluation of `NonuniformGrid.cellSize` at a cell index. -/
@[simp, grind =] lemma cellSize_apply (G : NonuniformGrid M) (i : Fin M) :
    G.cellSize i = G.xHalf i.succ - G.xHalf i.castSucc := rfl

/-- Every primal cell width $h_i$ is strictly positive. -/
theorem cellSize_pos (G : NonuniformGrid M) (i : Fin M) : 0 < G.cellSize i :=
  sub_pos.mpr (G.strictMono_xHalf Fin.castSucc_lt_succ)

/-- The primal cell widths sum to the domain length $b - a$. -/
theorem sum_cellSize_eq (G : NonuniformGrid M) :
    ∑ i : Fin M, G.cellSize i = G.b - G.a := by
  simp only [cellSize_apply]; rw [sum_fin_sub G.xHalf, G.xHalf_last, G.xHalf_zero]

/-- Maximum primal cell width $h = \max_{1 \le i \le M} h_i$. -/
def maxCellSize (G : NonuniformGrid M) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by have := G.hM; omega⟩, Finset.mem_univ _⟩ G.cellSize

/-- Definitional formula for `NonuniformGrid.maxCellSize`. -/
lemma maxCellSize_def (G : NonuniformGrid M) : G.maxCellSize =
    Finset.univ.sup' ⟨⟨0, by have := G.hM; omega⟩, Finset.mem_univ _⟩ G.cellSize := rfl

/-- Every primal cell width $h_i$ is bounded above by $h = \max_j h_j$. -/
theorem cellSize_le_maxCellSize (G : NonuniformGrid M) (i : Fin M) :
    G.cellSize i ≤ G.maxCellSize := Finset.le_sup' G.cellSize (Finset.mem_univ i)

/-- The maximum cell width $h$ is strictly positive. -/
theorem maxCellSize_pos (G : NonuniformGrid M) : 0 < G.maxCellSize :=
  (G.cellSize_pos ⟨0, by have := G.hM; omega⟩).trans_le
    (G.cellSize_le_maxCellSize ⟨0, by have := G.hM; omega⟩)

/-- Staggered cell-centered node $x_i = (x_{i+1/2} + x_{i-1/2}) / 2$ for $i \in \mathrm{Fin}\ M$. -/
def staggeredNode (G : NonuniformGrid M) (i : Fin M) : ℝ :=
  (G.xHalf i.succ + G.xHalf i.castSucc) / 2

/-- Definitional formula for `NonuniformGrid.staggeredNode`. -/
lemma staggeredNode_def (G : NonuniformGrid M) :
    G.staggeredNode = fun i ↦ (G.xHalf i.succ + G.xHalf i.castSucc) / 2 := rfl

/-- Evaluation of `NonuniformGrid.staggeredNode` at a cell index. -/
@[simp, grind =] lemma staggeredNode_apply (G : NonuniformGrid M) (i : Fin M) :
    G.staggeredNode i = (G.xHalf i.succ + G.xHalf i.castSucc) / 2 := rfl

/-- The staggered cell-centered nodes $x_i$ are strictly increasing. -/
theorem strictMono_staggeredNode (G : NonuniformGrid M) : StrictMono G.staggeredNode :=
  fun i j hij ↦ by
    simp only [staggeredNode_apply]
    linarith [G.strictMono_xHalf (Fin.succ_lt_succ_iff.mpr hij),
      G.strictMono_xHalf (Fin.castSucc_lt_castSucc_iff.mpr hij)]

/-- The first staggered node $x_1$ lies strictly to the right of $a$. -/
theorem a_lt_staggeredNode_zero (G : NonuniformGrid M) :
    G.a < G.staggeredNode ⟨0, by have := G.hM; omega⟩ := by
  have hM := G.hM
  have hlt : G.xHalf 0 < G.xHalf ⟨1, by omega⟩ :=
    G.strictMono_xHalf (show (0 : Fin (M + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one)
  rw [G.xHalf_zero] at hlt
  rw [staggeredNode_apply, show (⟨0, by omega⟩ : Fin M).succ = ⟨1, by omega⟩ from rfl,
    show (⟨0, by omega⟩ : Fin M).castSucc = 0 from rfl, G.xHalf_zero]
  linarith

/-- The last staggered node $x_M$ lies strictly to the left of $b$. -/
theorem staggeredNode_last_lt_b (G : NonuniformGrid M) :
    G.staggeredNode ⟨M - 1, by have := G.hM; omega⟩ < G.b := by
  have hM := G.hM
  have hlt : G.xHalf ⟨M - 1, by omega⟩ < G.xHalf ⟨M, Nat.lt_succ_self M⟩ :=
    G.strictMono_xHalf (Fin.mk_lt_mk.mpr (by omega))
  rw [G.xHalf_last] at hlt
  rw [staggeredNode_apply,
    show (⟨M - 1, by omega⟩ : Fin M).succ = ⟨M, Nat.lt_succ_self M⟩ from by ext; simp; omega,
    show (⟨M - 1, by omega⟩ : Fin M).castSucc = ⟨M - 1, by omega⟩ from rfl, G.xHalf_last]
  linarith

/-- Every staggered cell-centered node $x_i$ lies in the open interval $(a, b)$. -/
theorem staggeredNode_mem_Ioo (G : NonuniformGrid M) (i : Fin M) :
    G.staggeredNode i ∈ Ioo G.a G.b := by
  have hM := G.hM
  exact ⟨G.a_lt_staggeredNode_zero.trans_le
      (G.strictMono_staggeredNode.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))),
    (G.strictMono_staggeredNode.monotone (Nat.le_sub_one_of_lt i.isLt)).trans_lt
      G.staggeredNode_last_lt_b⟩

/-- Left boundary staggered step $h_{1/2} = x_1 - a$. -/
def staggeredStepLeft (G : NonuniformGrid M) : ℝ :=
  G.staggeredNode ⟨0, by have := G.hM; omega⟩ - G.a

/-- Definitional formula for `NonuniformGrid.staggeredStepLeft`. -/
lemma staggeredStepLeft_def (G : NonuniformGrid M) :
    G.staggeredStepLeft = G.staggeredNode ⟨0, by have := G.hM; omega⟩ - G.a := rfl

/-- The left boundary staggered step equals $h_1 / 2$. -/
theorem staggeredStepLeft_eq_half (G : NonuniformGrid M) :
    G.staggeredStepLeft = G.cellSize ⟨0, by have := G.hM; omega⟩ / 2 := by
  have hM := G.hM
  rw [staggeredStepLeft_def, staggeredNode_apply, cellSize_apply,
    show (⟨0, by omega⟩ : Fin M).succ = ⟨1, by omega⟩ from rfl,
    show (⟨0, by omega⟩ : Fin M).castSucc = 0 from rfl, G.xHalf_zero]; ring

/-- The left boundary staggered step $h_{1/2}$ is strictly positive. -/
theorem staggeredStepLeft_pos (G : NonuniformGrid M) :
    0 < G.staggeredStepLeft := sub_pos.mpr G.a_lt_staggeredNode_zero

/-- Interior staggered step $h_{i+1/2} = x_{i+1} - x_i$ for $i \in \mathrm{Fin}\ (M - 1)$. -/
def staggeredStepInterior (G : NonuniformGrid M) (i : Fin (M - 1)) : ℝ :=
  G.staggeredNode ⟨i.1 + 1, by omega⟩ - G.staggeredNode ⟨i.1, by omega⟩

/-- Definitional formula for `NonuniformGrid.staggeredStepInterior`. -/
lemma staggeredStepInterior_def (G : NonuniformGrid M) : G.staggeredStepInterior =
    fun i ↦ G.staggeredNode ⟨i.1 + 1, by omega⟩ - G.staggeredNode ⟨i.1, by omega⟩ := rfl

/-- Evaluation of `NonuniformGrid.staggeredStepInterior` at an interior index. -/
@[simp, grind =] lemma staggeredStepInterior_apply (G : NonuniformGrid M) (i : Fin (M - 1)) :
    G.staggeredStepInterior i =
      G.staggeredNode ⟨i.1 + 1, by omega⟩ - G.staggeredNode ⟨i.1, by omega⟩ := rfl

/-- Each interior staggered step equals the arithmetic mean $(h_{i+1} + h_i) / 2$. -/
theorem staggeredStepInterior_eq_avg (G : NonuniformGrid M) (i : Fin (M - 1)) :
    G.staggeredStepInterior i =
      (G.cellSize ⟨i.1 + 1, by omega⟩ + G.cellSize ⟨i.1, by omega⟩) / 2 := by
  simp only [staggeredStepInterior_apply, staggeredNode_apply, cellSize_apply]
  rw [show (⟨i.1 + 1, by omega⟩ : Fin M).castSucc = (⟨i.1, by omega⟩ : Fin M).succ from rfl]; ring

/-- Every interior staggered step $h_{i+1/2}$ is strictly positive. -/
theorem staggeredStepInterior_pos (G : NonuniformGrid M) (i : Fin (M - 1)) :
    0 < G.staggeredStepInterior i :=
  sub_pos.mpr (G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))

/-- Right boundary staggered step $h_{M+1/2} = b - x_M$. -/
def staggeredStepRight (G : NonuniformGrid M) : ℝ :=
  G.b - G.staggeredNode ⟨M - 1, by have := G.hM; omega⟩

/-- Definitional formula for `NonuniformGrid.staggeredStepRight`. -/
lemma staggeredStepRight_def (G : NonuniformGrid M) :
    G.staggeredStepRight = G.b - G.staggeredNode ⟨M - 1, by have := G.hM; omega⟩ := rfl

/-- The right boundary staggered step equals $h_M / 2$. -/
theorem staggeredStepRight_eq_half (G : NonuniformGrid M) :
    G.staggeredStepRight = G.cellSize ⟨M - 1, by have := G.hM; omega⟩ / 2 := by
  have hM := G.hM
  rw [staggeredStepRight_def, staggeredNode_apply, cellSize_apply,
    show (⟨M - 1, by omega⟩ : Fin M).succ = ⟨M, Nat.lt_succ_self M⟩ from by ext; simp; omega,
    show (⟨M - 1, by omega⟩ : Fin M).castSucc = ⟨M - 1, by omega⟩ from rfl, G.xHalf_last]; ring

/-- The right boundary staggered step $h_{M+1/2}$ is strictly positive. -/
theorem staggeredStepRight_pos (G : NonuniformGrid M) :
    0 < G.staggeredStepRight := sub_pos.mpr G.staggeredNode_last_lt_b

/-- Unified staggered partition $a < x_1 < \dots < x_M < b$ indexed by `Fin (M + 2)`. -/
def staggeredPartition (G : NonuniformGrid M) : Fin (M + 2) → ℝ
  | ⟨0, _⟩ => G.a
  | ⟨k + 1, _⟩ => if h : k < M then G.staggeredNode ⟨k, h⟩ else G.b

/-- Left endpoint of `NonuniformGrid.staggeredPartition`. -/
@[simp, grind =] theorem staggeredPartition_zero (G : NonuniformGrid M) :
    G.staggeredPartition 0 = G.a := rfl

/-- Interior nodes of `NonuniformGrid.staggeredPartition`. -/
@[simp, grind =] theorem staggeredPartition_succ (G : NonuniformGrid M) (i : Fin M) :
    G.staggeredPartition ⟨i.1 + 1, by omega⟩ = G.staggeredNode i := by
  simp [staggeredPartition, i.isLt]

/-- Right endpoint of `NonuniformGrid.staggeredPartition`. -/
@[simp, grind =] theorem staggeredPartition_last (G : NonuniformGrid M) :
    G.staggeredPartition ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ = G.b := by simp [staggeredPartition]

/-- The unified staggered partition $a < x_1 < \dots < x_M < b$ is strictly increasing. -/
theorem strictMono_staggeredPartition (G : NonuniformGrid M) :
    StrictMono G.staggeredPartition := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  change i < j at hij
  rcases i with _ | i
  · rcases j with _ | j
    · omega
    · by_cases hjM : j < M
      · rw [show (⟨0, hi⟩ : Fin (M + 2)) = 0 from rfl, staggeredPartition_zero,
          show (⟨j + 1, hj⟩ : Fin (M + 2)) = ⟨(⟨j, hjM⟩ : Fin M).1 + 1, by omega⟩ from rfl,
          staggeredPartition_succ]
        exact (G.staggeredNode_mem_Ioo ⟨j, hjM⟩).1
      · obtain rfl : M = j := by omega
        rw [show (⟨0, hi⟩ : Fin (M + 2)) = 0 from rfl, staggeredPartition_zero,
          staggeredPartition_last]; exact G.hab
  · have hiM : i < M := by omega
    rw [show (⟨i + 1, hi⟩ : Fin (M + 2)) = ⟨(⟨i, hiM⟩ : Fin M).1 + 1, by omega⟩ from rfl,
      staggeredPartition_succ]
    rcases j with _ | j
    · omega
    · by_cases hjM : j < M
      · rw [show (⟨j + 1, hj⟩ : Fin (M + 2)) = ⟨(⟨j, hjM⟩ : Fin M).1 + 1, by omega⟩ from rfl,
          staggeredPartition_succ]
        exact G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (by omega))
      · obtain rfl : M = j := by omega
        rw [staggeredPartition_last]; exact (G.staggeredNode_mem_Ioo ⟨i, hiM⟩).2

/-- Step size of the unified staggered partition on subinterval $k \in \mathrm{Fin}\ (M + 1)$. -/
def staggeredStep (G : NonuniformGrid M) (k : Fin (M + 1)) : ℝ :=
  G.staggeredPartition k.succ - G.staggeredPartition k.castSucc

/-- Left boundary step identity for `NonuniformGrid.staggeredPartition`. -/
theorem staggeredStep_zero_eq (G : NonuniformGrid M) :
    G.staggeredStep 0 = G.staggeredStepLeft := by
  have hM := G.hM
  simp only [staggeredStep, staggeredStepLeft_def]
  rw [show (0 : Fin (M + 1)).castSucc = 0 from rfl, staggeredPartition_zero,
    show (0 : Fin (M + 1)).succ = ⟨(⟨0, by omega⟩ : Fin M).1 + 1, by omega⟩ from rfl,
    staggeredPartition_succ]

/-- Interior step identity for `NonuniformGrid.staggeredPartition`. -/
theorem staggeredStep_interior_eq (G : NonuniformGrid M) (i : Fin (M - 1)) :
    G.staggeredStep ⟨i.1 + 1, by omega⟩ = G.staggeredStepInterior i := by
  simp only [staggeredStep, staggeredStepInterior_apply]
  rw [show (⟨i.1 + 1, by omega⟩ : Fin (M + 1)).succ =
      ⟨(⟨i.1 + 1, by omega⟩ : Fin M).1 + 1, by omega⟩ from rfl, staggeredPartition_succ,
    show (⟨i.1 + 1, by omega⟩ : Fin (M + 1)).castSucc =
      ⟨(⟨i.1, by omega⟩ : Fin M).1 + 1, by omega⟩ from rfl, staggeredPartition_succ]

/-- Right boundary step identity for `NonuniformGrid.staggeredPartition`. -/
theorem staggeredStep_last_eq (G : NonuniformGrid M) :
    G.staggeredStep ⟨M, Nat.lt_succ_self M⟩ = G.staggeredStepRight := by
  have hM := G.hM
  simp only [staggeredStep, staggeredStepRight_def]
  rw [show (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)).succ =
      ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ from rfl, staggeredPartition_last,
    show (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)).castSucc =
      ⟨(⟨M - 1, by omega⟩ : Fin M).1 + 1, by omega⟩ from by ext; simp; omega,
    staggeredPartition_succ]

/-- Every unified staggered step is bounded above by `G.maxCellSize`. -/
theorem staggeredStep_le_maxCellSize (G : NonuniformGrid M) (k : Fin (M + 1)) :
    G.staggeredStep k ≤ G.maxCellSize := by
  have hM := G.hM
  rcases k with ⟨k, hk⟩
  rcases k with _ | k
  · rw [show (⟨0, hk⟩ : Fin (M + 1)) = 0 from rfl, G.staggeredStep_zero_eq,
      G.staggeredStepLeft_eq_half]
    linarith [G.cellSize_le_maxCellSize ⟨0, by omega⟩, G.cellSize_pos ⟨0, by omega⟩]
  · by_cases hkM : k < M - 1
    · rw [show (⟨k + 1, hk⟩ : Fin (M + 1)) = ⟨(⟨k, hkM⟩ : Fin (M - 1)).1 + 1, by omega⟩ from rfl,
        G.staggeredStep_interior_eq, G.staggeredStepInterior_eq_avg]
      linarith [G.cellSize_le_maxCellSize ⟨k + 1, by omega⟩,
        G.cellSize_le_maxCellSize ⟨k, by omega⟩]
    · rw [show (⟨k + 1, hk⟩ : Fin (M + 1)) = ⟨M, Nat.lt_succ_self M⟩ from by
          ext; change k + 1 = M; omega,
        G.staggeredStep_last_eq, G.staggeredStepRight_eq_half]
      linarith [G.cellSize_le_maxCellSize ⟨M - 1, by omega⟩, G.cellSize_pos ⟨M - 1, by omega⟩]

/-! ### 2. Staggered Finite-Difference Operators and Summation by Parts -/

/-- Primal finite-difference operator $d_x \psi_{i+1/2} = (\psi_{i+1} - \psi_i) / h_{i+1/2}$
for $i \in \mathrm{Fin}\ (M - 1)$. -/
def primalDiff (G : NonuniformGrid M) (psi : Fin M → ℝ) (i : Fin (M - 1)) : ℝ :=
  (psi ⟨i.1 + 1, by omega⟩ - psi ⟨i.1, by omega⟩) / G.staggeredStepInterior i

/-- Definitional formula for `NonuniformGrid.primalDiff`. -/
lemma primalDiff_def (G : NonuniformGrid M) (psi : Fin M → ℝ) :
    G.primalDiff psi = fun i ↦
      (psi ⟨i.1 + 1, by omega⟩ - psi ⟨i.1, by omega⟩) / G.staggeredStepInterior i := rfl

/-- Evaluation of `NonuniformGrid.primalDiff` at an interior staggered index. -/
@[simp, grind =]
lemma primalDiff_apply (G : NonuniformGrid M) (psi : Fin M → ℝ) (i : Fin (M - 1)) :
    G.primalDiff psi i =
      (psi ⟨i.1 + 1, by omega⟩ - psi ⟨i.1, by omega⟩) / G.staggeredStepInterior i := rfl

/-- Flux finite-difference operator $D_x \psi_i = (\psi_{i+1/2} - \psi_{i-1/2}) / h_i$
for $i \in \mathrm{Fin}\ M$. -/
def fluxDiff (G : NonuniformGrid M) (psiHalf : Fin (M + 1) → ℝ) (i : Fin M) : ℝ :=
  (psiHalf i.succ - psiHalf i.castSucc) / G.cellSize i

/-- Definitional formula for `NonuniformGrid.fluxDiff`. -/
lemma fluxDiff_def (G : NonuniformGrid M) (psiHalf : Fin (M + 1) → ℝ) :
    G.fluxDiff psiHalf = fun i ↦ (psiHalf i.succ - psiHalf i.castSucc) / G.cellSize i := rfl

/-- Evaluation of `NonuniformGrid.fluxDiff` at a cell index. -/
@[simp, grind =] lemma fluxDiff_apply (G : NonuniformGrid M)
    (psiHalf : Fin (M + 1) → ℝ) (i : Fin M) :
    G.fluxDiff psiHalf i = (psiHalf i.succ - psiHalf i.castSucc) / G.cellSize i := rfl

/-- Discrete telescoping conservation law:
$\sum_{i=1}^M h_i D_x \psi_i = \psi_{M+1/2} - \psi_{1/2}$. -/
theorem sum_cellSize_mul_fluxDiff_eq (G : NonuniformGrid M) (psiHalf : Fin (M + 1) → ℝ) :
    ∑ i : Fin M, G.cellSize i * G.fluxDiff psiHalf i =
      psiHalf ⟨M, Nat.lt_succ_self M⟩ - psiHalf 0 := by
  have h : ∀ i : Fin M, G.cellSize i * G.fluxDiff psiHalf i =
      psiHalf i.succ - psiHalf i.castSucc :=
    fun i ↦ by rw [fluxDiff_apply, mul_div_cancel₀ _ (G.cellSize_pos i).ne']
  simp_rw [h]
  exact sum_fin_sub psiHalf

/-- Discrete summation by parts relating the flux difference $D_x$ and primal difference $d_x$:
$\sum_{i=1}^M h_i (D_x \psi_i) \phi_i = \psi_{M+1/2}\phi_M - \psi_{1/2}\phi_1
- \sum_{i=1}^{M-1} h_{i+1/2} \psi_{i+1/2} d_x\phi_{i+1/2}$. -/
theorem sum_cellSize_mul_fluxDiff_mul_eq (G : NonuniformGrid M)
    (psiHalf : Fin (M + 1) → ℝ) (phi : Fin M → ℝ) :
    ∑ i : Fin M, G.cellSize i * G.fluxDiff psiHalf i * phi i =
      psiHalf ⟨M, Nat.lt_succ_self M⟩ * phi ⟨M - 1, by have := G.hM; omega⟩ -
      psiHalf 0 * phi ⟨0, by have := G.hM; omega⟩ -
      ∑ i : Fin (M - 1),
        G.staggeredStepInterior i * psiHalf ⟨i.1 + 1, by omega⟩ * G.primalDiff phi i := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 2 := ⟨M - 2, by have := G.hM; omega⟩
  have hL : ∀ i : Fin (K + 2), G.cellSize i * G.fluxDiff psiHalf i * phi i =
      psiHalf i.succ * phi i - psiHalf i.castSucc * phi i := fun i ↦ by
    rw [fluxDiff_apply, mul_div_cancel₀ _ (G.cellSize_pos i).ne', sub_mul]
  have hR : ∀ i : Fin (K + 1),
      G.staggeredStepInterior i * psiHalf ⟨i.1 + 1, by omega⟩ * G.primalDiff phi i =
        psiHalf ⟨i.1 + 1, by omega⟩ * phi ⟨i.1 + 1, by omega⟩ -
        psiHalf ⟨i.1 + 1, by omega⟩ * phi ⟨i.1, by omega⟩ := fun i ↦ by
    rw [primalDiff_apply, mul_comm (G.staggeredStepInterior i), mul_assoc,
      mul_div_cancel₀ _ (G.staggeredStepInterior_pos i).ne', mul_sub]
  simp_rw [hL, hR, Finset.sum_sub_distrib]
  set S1 := ∑ i : Fin (K + 1), psiHalf ⟨i.1 + 1, by omega⟩ * phi ⟨i.1, by omega⟩
  set S2 := ∑ i : Fin (K + 1), psiHalf ⟨i.1 + 1, by omega⟩ * phi ⟨i.1 + 1, by omega⟩
  have hS1 : ∑ i : Fin (K + 2), psiHalf i.succ * phi i =
      S1 + psiHalf ⟨K + 2, Nat.lt_succ_self (K + 2)⟩ * phi ⟨K + 1, by omega⟩ :=
    Fin.sum_univ_castSucc _
  have hS2 : ∑ i : Fin (K + 2), psiHalf i.castSucc * phi i =
      psiHalf 0 * phi ⟨0, by omega⟩ + S2 := Fin.sum_univ_succ _
  rw [hS1, hS2, show (⟨K + 2 - 1, by omega⟩ : Fin (K + 2)) = ⟨K + 1, by omega⟩ from by ext; simp]
  change S1 + psiHalf ⟨K + 2, Nat.lt_succ_self (K + 2)⟩ * phi ⟨K + 1, by omega⟩ -
      (psiHalf 0 * phi ⟨0, by omega⟩ + S2) =
    psiHalf ⟨K + 2, Nat.lt_succ_self (K + 2)⟩ * phi ⟨K + 1, by omega⟩ -
      psiHalf 0 * phi ⟨0, by omega⟩ - (S2 - S1)
  ring

/-! ### 3. Two-Point Boundary Extrapolation and Piecewise Linear Interpolation -/

/-- Two-point linear boundary extrapolation $\bar{v}(a)$ at the left endpoint $a$. -/
def extrapLeft (G : NonuniformGrid M) (v : Fin M → ℝ) : ℝ :=
  ((2 * G.cellSize ⟨0, by have := G.hM; omega⟩ +
      G.cellSize ⟨1, by have := G.hM; omega⟩) * v ⟨0, by have := G.hM; omega⟩ -
    G.cellSize ⟨0, by have := G.hM; omega⟩ * v ⟨1, by have := G.hM; omega⟩) /
  (G.cellSize ⟨0, by have := G.hM; omega⟩ + G.cellSize ⟨1, by have := G.hM; omega⟩)

/-- Definitional formula for `NonuniformGrid.extrapLeft`. -/
lemma extrapLeft_def (G : NonuniformGrid M) (v : Fin M → ℝ) :
    G.extrapLeft v =
      ((2 * G.cellSize ⟨0, by have := G.hM; omega⟩ +
          G.cellSize ⟨1, by have := G.hM; omega⟩) * v ⟨0, by have := G.hM; omega⟩ -
        G.cellSize ⟨0, by have := G.hM; omega⟩ * v ⟨1, by have := G.hM; omega⟩) /
      (G.cellSize ⟨0, by have := G.hM; omega⟩ + G.cellSize ⟨1, by have := G.hM; omega⟩) := rfl

/-- Two-point linear boundary extrapolation $\bar{v}(b)$ at the right endpoint $b$. -/
def extrapRight (G : NonuniformGrid M) (v : Fin M → ℝ) : ℝ :=
  ((2 * G.cellSize ⟨M - 1, by have := G.hM; omega⟩ +
      G.cellSize ⟨M - 2, by have := G.hM; omega⟩) * v ⟨M - 1, by have := G.hM; omega⟩ -
    G.cellSize ⟨M - 1, by have := G.hM; omega⟩ * v ⟨M - 2, by have := G.hM; omega⟩) /
  (G.cellSize ⟨M - 2, by have := G.hM; omega⟩ + G.cellSize ⟨M - 1, by have := G.hM; omega⟩)

/-- Definitional formula for `NonuniformGrid.extrapRight`. -/
lemma extrapRight_def (G : NonuniformGrid M) (v : Fin M → ℝ) :
    G.extrapRight v =
      ((2 * G.cellSize ⟨M - 1, by have := G.hM; omega⟩ +
          G.cellSize ⟨M - 2, by have := G.hM; omega⟩) * v ⟨M - 1, by have := G.hM; omega⟩ -
        G.cellSize ⟨M - 1, by have := G.hM; omega⟩ * v ⟨M - 2, by have := G.hM; omega⟩) /
      (G.cellSize ⟨M - 2, by have := G.hM; omega⟩ +
        G.cellSize ⟨M - 1, by have := G.hM; omega⟩) := rfl

/-- Left boundary extrapolation reproduces affine functions $x \mapsto c x + d$ at $a$. -/
theorem extrapLeft_linear (G : NonuniformGrid M) (c d : ℝ) :
    G.extrapLeft (fun i ↦ c * G.staggeredNode i + d) = c * G.a + d := by
  have hM := G.hM
  set i0 : Fin M := ⟨0, by omega⟩
  set i1 : Fin M := ⟨1, by omega⟩
  have hden : G.cellSize i0 + G.cellSize i1 ≠ 0 :=
    (add_pos (G.cellSize_pos i0) (G.cellSize_pos i1)).ne'
  rw [G.cellSize_apply i0, G.cellSize_apply i1, show i0.succ = ⟨1, by omega⟩ from rfl,
    show i0.castSucc = 0 from rfl, show i1.succ = ⟨2, by omega⟩ from rfl,
    show i1.castSucc = ⟨1, by omega⟩ from rfl, G.xHalf_zero] at hden
  rw [extrapLeft_def]
  change ((2 * G.cellSize i0 + G.cellSize i1) * (c * G.staggeredNode i0 + d) -
      G.cellSize i0 * (c * G.staggeredNode i1 + d)) / (G.cellSize i0 + G.cellSize i1) =
    c * G.a + d
  rw [G.staggeredNode_apply i0, G.staggeredNode_apply i1, G.cellSize_apply i0, G.cellSize_apply i1,
    show i0.succ = ⟨1, by omega⟩ from rfl, show i0.castSucc = 0 from rfl,
    show i1.succ = ⟨2, by omega⟩ from rfl, show i1.castSucc = ⟨1, by omega⟩ from rfl,
    G.xHalf_zero]; field [hden]

/-- Right boundary extrapolation reproduces affine functions $x \mapsto c x + d$ at $b$. -/
theorem extrapRight_linear (G : NonuniformGrid M) (c d : ℝ) :
    G.extrapRight (fun i ↦ c * G.staggeredNode i + d) = c * G.b + d := by
  have hM := G.hM
  set iL : Fin M := ⟨M - 1, by omega⟩
  set iP : Fin M := ⟨M - 2, by omega⟩
  have hden : G.cellSize iP + G.cellSize iL ≠ 0 :=
    (add_pos (G.cellSize_pos iP) (G.cellSize_pos iL)).ne'
  rw [G.cellSize_apply iL, G.cellSize_apply iP,
    show iL.succ = ⟨M, Nat.lt_succ_self M⟩ from by ext; simp [iL]; omega,
    show iL.castSucc = ⟨M - 1, by omega⟩ from rfl,
    show iP.succ = ⟨M - 1, by omega⟩ from by ext; simp [iP]; omega,
    show iP.castSucc = ⟨M - 2, by omega⟩ from rfl, G.xHalf_last] at hden
  rw [extrapRight_def]
  change ((2 * G.cellSize iL + G.cellSize iP) * (c * G.staggeredNode iL + d) -
      G.cellSize iL * (c * G.staggeredNode iP + d)) / (G.cellSize iP + G.cellSize iL) =
    c * G.b + d
  rw [G.staggeredNode_apply iL, G.staggeredNode_apply iP, G.cellSize_apply iL, G.cellSize_apply iP,
    show iL.succ = ⟨M, Nat.lt_succ_self M⟩ from by ext; simp [iL]; omega,
    show iL.castSucc = ⟨M - 1, by omega⟩ from rfl,
    show iP.succ = ⟨M - 1, by omega⟩ from by ext; simp [iP]; omega,
    show iP.castSucc = ⟨M - 2, by omega⟩ from rfl, G.xHalf_last]; field [hden]

/-- Extended nodal values $(\bar{v}(a), v_1, \dots, v_M, \bar{v}(b))$ on `staggeredPartition`. -/
def staggeredVal (G : NonuniformGrid M) (v : Fin M → ℝ) : Fin (M + 2) → ℝ
  | ⟨0, _⟩ => G.extrapLeft v
  | ⟨k + 1, _⟩ => if h : k < M then v ⟨k, h⟩ else G.extrapRight v

@[simp] private lemma staggeredVal_zero (G : NonuniformGrid M) (v : Fin M → ℝ) :
    G.staggeredVal v 0 = G.extrapLeft v := rfl

@[simp] private lemma staggeredVal_succ (G : NonuniformGrid M) (v : Fin M → ℝ) (i : Fin M) :
    G.staggeredVal v ⟨i.1 + 1, by omega⟩ = v i := by simp [staggeredVal, i.isLt]

@[simp] private lemma staggeredVal_last (G : NonuniformGrid M) (v : Fin M → ℝ) :
    G.staggeredVal v ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ = G.extrapRight v := by
  simp [staggeredVal]

private lemma staggeredVal_linear (G : NonuniformGrid M) (c d : ℝ) (j : Fin (M + 2)) :
    G.staggeredVal (fun i ↦ c * G.staggeredNode i + d) j =
      c * G.staggeredPartition j + d := by
  rcases j with ⟨j, hj⟩
  rcases j with _ | j
  · exact G.extrapLeft_linear c d
  · by_cases hjM : j < M
    · rw [show (⟨j + 1, hj⟩ : Fin (M + 2)) = ⟨(⟨j, hjM⟩ : Fin M).1 + 1, by omega⟩ from rfl,
        staggeredVal_succ, staggeredPartition_succ]
    · obtain rfl : M = j := by omega
      rw [staggeredVal_last, staggeredPartition_last]; exact G.extrapRight_linear c d

/-- Affine interpolant on subinterval $k \in \mathrm{Fin}\ (M + 1)$ of `staggeredPartition`. -/
def interpSeg (G : NonuniformGrid M) (v : Fin M → ℝ) (k : Fin (M + 1)) (x : ℝ) : ℝ :=
  ((G.staggeredPartition k.succ - x) * G.staggeredVal v k.castSucc +
    (x - G.staggeredPartition k.castSucc) * G.staggeredVal v k.succ) /
  G.staggeredStep k

private lemma interpSeg_continuous (G : NonuniformGrid M) (v : Fin M → ℝ) (k : Fin (M + 1)) :
    Continuous (G.interpSeg v k) := by unfold interpSeg; fun_prop

private lemma interpSeg_join (G : NonuniformGrid M) (v : Fin M → ℝ) (i : Fin M) :
    G.interpSeg v i.castSucc (G.staggeredNode i) =
      G.interpSeg v i.succ (G.staggeredNode i) := by
  have h1 : (i.castSucc : Fin (M + 1)).succ = ⟨i.1 + 1, by omega⟩ := rfl
  have h2 : (i.succ : Fin (M + 1)).castSucc = ⟨i.1 + 1, by omega⟩ := rfl
  have hp1 : G.staggeredPartition i.castSucc.succ = G.staggeredNode i := by
    rw [h1, G.staggeredPartition_succ]
  have hp2 : G.staggeredPartition i.succ.castSucc = G.staggeredNode i := by
    rw [h2, G.staggeredPartition_succ]
  have hs1 : G.staggeredStep i.castSucc ≠ 0 :=
    (sub_pos.mpr (G.strictMono_staggeredPartition Fin.castSucc_lt_succ)).ne'
  have hs2 : G.staggeredStep i.succ ≠ 0 :=
    (sub_pos.mpr (G.strictMono_staggeredPartition Fin.castSucc_lt_succ)).ne'
  simp only [interpSeg, hp1, hp2, sub_self, zero_mul, add_zero, zero_add]
  rw [staggeredStep, hp1] at hs1 ⊢
  rw [staggeredStep, hp2] at hs2 ⊢
  rw [mul_div_cancel_left₀ _ hs1, mul_div_cancel_left₀ _ hs2, h1, h2]

private lemma interpSeg_linear (G : NonuniformGrid M) (c d : ℝ) (k : Fin (M + 1)) (x : ℝ) :
    G.interpSeg (fun i ↦ c * G.staggeredNode i + d) k x = c * x + d := by
  have hs : G.staggeredStep k ≠ 0 :=
    (sub_pos.mpr (G.strictMono_staggeredPartition Fin.castSucc_lt_succ)).ne'
  simp only [interpSeg, staggeredVal_linear, staggeredStep] at hs ⊢; field

/-- Recursive piecewise splicing along strictly increasing knots. -/
def glueSegments : ∀ {n : ℕ}, (Fin n → ℝ) → (Fin (n + 1) → ℝ → ℝ) → ℝ → ℝ
  | 0, _, segs, x => segs 0 x
  | _ + 1, knots, segs, x =>
    if x ≤ knots 0 then segs 0 x
    else glueSegments (fun i ↦ knots i.succ) (fun i ↦ segs i.succ) x

private lemma glueSegments_eq_of_forall_le :
    ∀ {n : ℕ} (knots : Fin n → ℝ) (segs : Fin (n + 1) → ℝ → ℝ) {x : ℝ},
      (∀ i, x ≤ knots i) → glueSegments knots segs x = segs 0 x
  | 0, _, _, _, _ => rfl
  | _ + 1, knots, segs, _, hx => by rw [glueSegments, ite_eq_left (hx 0)]

private lemma glueSegments_continuous :
    ∀ {n : ℕ} (knots : Fin n → ℝ) (segs : Fin (n + 1) → ℝ → ℝ),
      StrictMono knots → (∀ k, Continuous (segs k)) →
      (∀ i : Fin n, segs i.castSucc (knots i) = segs i.succ (knots i)) →
      Continuous (glueSegments knots segs)
  | 0, _, segs, _, hcont, _ => hcont 0
  | n + 1, knots, segs, hmono, hcont, hjoin => by
    refine Continuous.if (fun x hx ↦ ?_) (hcont 0)
      (glueSegments_continuous (fun i ↦ knots i.succ) (fun i ↦ segs i.succ)
        (fun i j hij ↦ hmono (Fin.succ_lt_succ_iff.mpr hij))
        (fun k ↦ hcont k.succ) (fun i ↦ hjoin i.succ))
    change x ∈ frontier (Iic (knots 0)) at hx
    rw [frontier_Iic] at hx; rcases hx with rfl
    rw [glueSegments_eq_of_forall_le (fun i ↦ knots i.succ) (fun i ↦ segs i.succ)
      (fun i ↦ (hmono (show (0 : Fin (n + 1)) < i.succ from Nat.zero_lt_succ i.1)).le)]
    exact hjoin 0

private lemma glueSegments_eq_zero {n : ℕ} (hn : 0 < n) (knots : Fin n → ℝ)
    (segs : Fin (n + 1) → ℝ → ℝ) {x : ℝ} (hx : x ≤ knots ⟨0, hn⟩) :
    glueSegments knots segs x = segs 0 x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact ite_eq_left hx

private lemma glueSegments_eq_interior :
    ∀ {n : ℕ} (knots : Fin n → ℝ) (segs : Fin (n + 1) → ℝ → ℝ),
      StrictMono knots →
      (∀ i : Fin n, segs i.castSucc (knots i) = segs i.succ (knots i)) →
      ∀ (i : Fin (n - 1)) {x : ℝ},
        knots ⟨i.1, by omega⟩ ≤ x → x ≤ knots ⟨i.1 + 1, by omega⟩ →
        glueSegments knots segs x = segs ⟨i.1 + 1, by omega⟩ x
  | 0, _, _, _, _, i, _, _, _ => Fin.elim0 i
  | 1, _, _, _, _, i, _, _, _ => Fin.elim0 i
  | m + 2, knots, segs, hmono, hjoin, ⟨i, hi⟩, x, hx1, hx2 => by
    rcases i with _ | i
    · change knots 0 ≤ x at hx1
      rcases eq_or_lt_of_le hx1 with heq | hlt
      · rw [← heq, glueSegments, ite_eq_left le_rfl]; simpa [heq] using hjoin 0
      · rw [glueSegments, ite_eq_right (not_le.mpr hlt)]
        exact glueSegments_eq_zero (Nat.zero_lt_succ m) (fun j ↦ knots j.succ)
          (fun j ↦ segs j.succ) (hx2 : x ≤ knots ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩)
    · rw [glueSegments, ite_eq_right (not_le.mpr
        ((hmono (show (0 : Fin (m + 2)) < ⟨i + 1, by omega⟩ from Nat.zero_lt_succ _)).trans_le
          hx1))]
      exact glueSegments_eq_interior (fun j ↦ knots j.succ) (fun j ↦ segs j.succ)
        (fun j k hjk ↦ hmono (Fin.succ_lt_succ_iff.mpr hjk)) (fun j ↦ hjoin j.succ)
        ⟨i, by omega⟩ hx1 hx2

private lemma glueSegments_eq_last :
    ∀ {n : ℕ} (hn : 0 < n) (knots : Fin n → ℝ) (segs : Fin (n + 1) → ℝ → ℝ),
      StrictMono knots →
      (∀ i : Fin n, segs i.castSucc (knots i) = segs i.succ (knots i)) →
      ∀ {x : ℝ}, knots ⟨n - 1, by omega⟩ ≤ x →
        glueSegments knots segs x = segs ⟨n, Nat.lt_succ_self n⟩ x
  | 0, hn, _, _, _, _, _, _ => absurd hn (lt_irrefl 0)
  | 1, _, knots, segs, _, hjoin, x, hx => by
    change knots 0 ≤ x at hx
    rcases eq_or_lt_of_le hx with heq | hlt
    · rw [← heq, glueSegments, ite_eq_left le_rfl]; simpa [heq] using hjoin 0
    · rw [glueSegments, ite_eq_right (not_le.mpr hlt), glueSegments]; rfl
  | m + 2, _, knots, segs, hmono, hjoin, x, hx => by
    rw [glueSegments, ite_eq_right (not_le.mpr
      ((hmono (show (0 : Fin (m + 2)) < ⟨m + 1, by omega⟩ from Nat.zero_lt_succ _)).trans_le hx))]
    exact glueSegments_eq_last (Nat.zero_lt_succ m) (fun j ↦ knots j.succ) (fun j ↦ segs j.succ)
      (fun j k hjk ↦ hmono (Fin.succ_lt_succ_iff.mpr hjk)) (fun j ↦ hjoin j.succ) hx

private lemma glueSegments_linear :
    ∀ {n : ℕ} (knots : Fin n → ℝ) (segs : Fin (n + 1) → ℝ → ℝ) (c d : ℝ),
      (∀ k x, segs k x = c * x + d) → ∀ x, glueSegments knots segs x = c * x + d
  | 0, _, segs, c, d, hlin, x => hlin 0 x
  | _ + 1, knots, segs, c, d, hlin, x => by
    rw [glueSegments]; split_ifs
    · exact hlin 0 x
    · exact glueSegments_linear (fun i ↦ knots i.succ) (fun i ↦ segs i.succ) c d
        (fun k ↦ hlin k.succ) x

/-- Piecewise linear interpolation operator $\mathcal{L}_h[v]$ on the staggered grid
with two-point boundary extrapolations $\bar{v}(a)$ and $\bar{v}(b)$. -/
def piecewiseLinearInterp (G : NonuniformGrid M) (v : Fin M → ℝ) (x : ℝ) : ℝ :=
  glueSegments G.staggeredNode (G.interpSeg v) x

/-- Definitional formula for `NonuniformGrid.piecewiseLinearInterp`. -/
lemma piecewiseLinearInterp_def (G : NonuniformGrid M) (v : Fin M → ℝ) :
    G.piecewiseLinearInterp v = glueSegments G.staggeredNode (G.interpSeg v) := rfl

/-- Left boundary piece formula for $\mathcal{L}_h[v](x)$ on $(-\infty, x_1]$. -/
theorem piecewiseLinearInterp_eq_left (G : NonuniformGrid M) (v : Fin M → ℝ)
    {x : ℝ} (hx2 : x ≤ G.staggeredNode ⟨0, by have := G.hM; omega⟩) :
    G.piecewiseLinearInterp v x =
      ((G.staggeredNode ⟨0, by have := G.hM; omega⟩ - x) * G.extrapLeft v +
        (x - G.a) * v ⟨0, by have := G.hM; omega⟩) / G.staggeredStepLeft := by
  have hM := G.hM
  rw [piecewiseLinearInterp_def,
    glueSegments_eq_zero (by omega) G.staggeredNode (G.interpSeg v) hx2]
  simp only [interpSeg, G.staggeredStep_zero_eq]
  rw [show (0 : Fin (M + 1)).castSucc = 0 from rfl, G.staggeredPartition_zero, G.staggeredVal_zero,
    show (0 : Fin (M + 1)).succ = ⟨(⟨0, by omega⟩ : Fin M).1 + 1, by omega⟩ from rfl,
    G.staggeredPartition_succ, G.staggeredVal_succ]

/-- Interior piece formula for $\mathcal{L}_h[v](x)$ on $[x_i, x_{i+1}]$. -/
theorem piecewiseLinearInterp_eq_interior (G : NonuniformGrid M) (v : Fin M → ℝ)
    (i : Fin (M - 1)) {x : ℝ}
    (hx1 : G.staggeredNode ⟨i.1, by omega⟩ ≤ x)
    (hx2 : x ≤ G.staggeredNode ⟨i.1 + 1, by omega⟩) :
    G.piecewiseLinearInterp v x =
      ((G.staggeredNode ⟨i.1 + 1, by omega⟩ - x) * v ⟨i.1, by omega⟩ +
        (x - G.staggeredNode ⟨i.1, by omega⟩) * v ⟨i.1 + 1, by omega⟩) /
      G.staggeredStepInterior i := by
  rw [piecewiseLinearInterp_def,
    glueSegments_eq_interior G.staggeredNode (G.interpSeg v) G.strictMono_staggeredNode
      (G.interpSeg_join v) i hx1 hx2]
  simp only [interpSeg, G.staggeredStep_interior_eq]
  rw [show (⟨i.1 + 1, by omega⟩ : Fin (M + 1)).succ =
      ⟨(⟨i.1 + 1, by omega⟩ : Fin M).1 + 1, by omega⟩ from rfl,
    G.staggeredPartition_succ, G.staggeredVal_succ,
    show (⟨i.1 + 1, by omega⟩ : Fin (M + 1)).castSucc =
      ⟨(⟨i.1, by omega⟩ : Fin M).1 + 1, by omega⟩ from rfl,
    G.staggeredPartition_succ, G.staggeredVal_succ]

/-- Right boundary piece formula for $\mathcal{L}_h[v](x)$ on $[x_M, \infty)$. -/
theorem piecewiseLinearInterp_eq_right (G : NonuniformGrid M) (v : Fin M → ℝ)
    {x : ℝ} (hx1 : G.staggeredNode ⟨M - 1, by have := G.hM; omega⟩ ≤ x) :
    G.piecewiseLinearInterp v x =
      ((G.b - x) * v ⟨M - 1, by have := G.hM; omega⟩ +
        (x - G.staggeredNode ⟨M - 1, by have := G.hM; omega⟩) * G.extrapRight v) /
      G.staggeredStepRight := by
  have hM := G.hM
  rw [piecewiseLinearInterp_def,
    glueSegments_eq_last (by omega) G.staggeredNode (G.interpSeg v) G.strictMono_staggeredNode
      (G.interpSeg_join v) hx1]
  simp only [interpSeg, G.staggeredStep_last_eq]
  rw [show (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)).succ =
      ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ from rfl,
    G.staggeredPartition_last, G.staggeredVal_last,
    show (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)).castSucc =
      ⟨(⟨M - 1, by omega⟩ : Fin M).1 + 1, by omega⟩ from by ext; simp; omega,
    G.staggeredPartition_succ, G.staggeredVal_succ]

/-- Value of $\mathcal{L}_h[v]$ at the left endpoint $a$ equals $\bar{v}(a)$. -/
@[simp, grind =] theorem piecewiseLinearInterp_a (G : NonuniformGrid M) (v : Fin M → ℝ) :
    G.piecewiseLinearInterp v G.a = G.extrapLeft v := by
  rw [G.piecewiseLinearInterp_eq_left v G.a_lt_staggeredNode_zero.le, sub_self, zero_mul,
    add_zero, ← G.staggeredStepLeft_def, mul_div_cancel_left₀ _ G.staggeredStepLeft_pos.ne']

/-- Value of $\mathcal{L}_h[v]$ at the right endpoint $b$ equals $\bar{v}(b)$. -/
@[simp, grind =] theorem piecewiseLinearInterp_b (G : NonuniformGrid M) (v : Fin M → ℝ) :
    G.piecewiseLinearInterp v G.b = G.extrapRight v := by
  rw [G.piecewiseLinearInterp_eq_right v G.staggeredNode_last_lt_b.le, sub_self, zero_mul,
    zero_add, ← G.staggeredStepRight_def, mul_div_cancel_left₀ _ G.staggeredStepRight_pos.ne']

/-- Nodal interpolation property $\mathcal{L}_h[v](x_i) = v_i$ at every staggered node. -/
@[grind =]
theorem piecewiseLinearInterp_staggeredNode (G : NonuniformGrid M) (v : Fin M → ℝ) (i : Fin M) :
    G.piecewiseLinearInterp v (G.staggeredNode i) = v i := by
  have hM := G.hM
  rcases i with ⟨i, hi⟩
  rcases i with _ | i
  · rw [G.piecewiseLinearInterp_eq_left v le_rfl, sub_self, zero_mul,
      zero_add, ← G.staggeredStepLeft_def, mul_div_cancel_left₀ _ G.staggeredStepLeft_pos.ne']
  · have hi' : i < M - 1 := by omega
    rw [G.piecewiseLinearInterp_eq_interior v ⟨i, hi'⟩
      (G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))).le le_rfl,
      sub_self, zero_mul, zero_add,
      show G.staggeredNode ⟨i + 1, hi⟩ - G.staggeredNode ⟨i, by omega⟩ =
        G.staggeredStepInterior ⟨i, hi'⟩ from rfl,
      mul_div_cancel_left₀ _ (G.staggeredStepInterior_pos ⟨i, hi'⟩).ne']

/-- Global continuity of $\mathcal{L}_h[v]$ on $\mathbb{R}$. -/
theorem continuous_piecewiseLinearInterp (G : NonuniformGrid M) (v : Fin M → ℝ) :
    Continuous (G.piecewiseLinearInterp v) :=
  glueSegments_continuous G.staggeredNode (G.interpSeg v)
    G.strictMono_staggeredNode (G.interpSeg_continuous v) (G.interpSeg_join v)

/-- Linear exactness: $\mathcal{L}_h$ reproduces every affine function $x \mapsto c x + d$. -/
theorem piecewiseLinearInterp_linear (G : NonuniformGrid M) (c d x : ℝ) :
    G.piecewiseLinearInterp (fun i ↦ c * G.staggeredNode i + d) x = c * x + d :=
  glueSegments_linear G.staggeredNode (G.interpSeg (fun i ↦ c * G.staggeredNode i + d))
    c d (G.interpSeg_linear c d) x

/-- Constant exactness: $\mathcal{L}_h$ reproduces every constant function $x \mapsto d$. -/
theorem piecewiseLinearInterp_const (G : NonuniformGrid M) (d x : ℝ) :
    G.piecewiseLinearInterp (fun _ ↦ d) x = d := by
  simpa using G.piecewiseLinearInterp_linear 0 d x

private lemma integral_congr_Ioo_eq {g h : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hgh : ∀ t ∈ Ioo u v, g t = h t) : ∫ t in u..v, g t = ∫ t in u..v, h t :=
  intervalIntegral.integral_congr_ae <| by
    rw [uIoc_of_le huv]
    exact (MeasureTheory.volume.ae_ne v).mono fun t htv ht ↦ hgh t ⟨ht.1, lt_of_le_of_ne ht.2 htv⟩

private lemma iteratedDerivWithin_Icc_eq {f : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (ht : t ∈ Ioo a b) :
    iteratedDerivWithin 2 f (Icc a b) t = iteratedDeriv 2 f t :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (hf.contDiffAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self))
    (Ioo_subset_Icc_self ht)

private lemma taylor_forward_peano {f : ℝ → ℝ} {a b x : ℝ} (hax : a < x) (hxb : x ≤ b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    f x - (f a + (x - a) * derivWithin f (Icc a b) a) =
      ∫ t in a..x, (x - t) * iteratedDeriv 2 f t := by
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hxb
  have hrem := taylor_integral_remainder (n := 1) (x₀ := a) (x := x)
    (by rw [uIcc_of_le hax.le]; exact hf.mono hsub)
  rw [uIcc_of_le hax.le] at hrem
  have hpoly : taylorWithinEval f 1 (Icc a x) a x = f a + (x - a) * derivWithin f (Icc a x) a := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp [iteratedDerivWithin_zero, iteratedDerivWithin_one]
  have hd : derivWithin f (Icc a x) a = derivWithin f (Icc a b) a :=
    derivWithin_of_mem_nhdsWithin (Filter.mem_of_superset self_mem_nhdsWithin hsub)
      (uniqueDiffOn_Icc hax a ⟨le_rfl, hax.le⟩)
      (hf.differentiableOn (by norm_num) a ⟨le_rfl, hax.le.trans hxb⟩)
  rw [hpoly, hd] at hrem; rw [hrem]
  refine integral_congr_Ioo_eq hax.le fun t ht ↦ ?_
  rw [show (1 + 1 : ℕ) = 2 from rfl, iteratedDerivWithin_Icc_eq hax (hf.mono hsub) ht]; simp

private lemma intervalIntegrable_linear_mul_iteratedDeriv_two {f : ℝ → ℝ} {a b u v : ℝ}
    (hab : a < b) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (c d : ℝ) :
    IntervalIntegrable (fun t ↦ (c * t + d) * iteratedDeriv 2 f t) MeasureTheory.volume u v := by
  refine (((by fun_prop : Continuous (fun t : ℝ ↦ c * t + d)).continuousOn.mul
    ((hf.continuousOn_iteratedDerivWithin (m := 2) (by decide) (uniqueDiffOn_Icc hab)).mono
      (Icc_subset_Icc hau hvb))).intervalIntegrable_of_Icc huv).congr_ae ?_
  change ∀ᵐ t ∂MeasureTheory.volume.restrict (uIoc u v),
    (c * t + d) * iteratedDerivWithin 2 f (Icc a b) t = (c * t + d) * iteratedDeriv 2 f t
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, uIoc_of_le huv]
  filter_upwards [MeasureTheory.volume.ae_ne a, MeasureTheory.volume.ae_ne b] with t hta htb ht
  rw [iteratedDerivWithin_Icc_eq hab hf
    ⟨lt_of_le_of_ne (hau.trans ht.1.le) (Ne.symm hta), lt_of_le_of_ne (ht.2.trans hvb) htb⟩]

private lemma intervalIntegrable_sub_mul_iteratedDeriv_two {f : ℝ → ℝ} {a b u v c : ℝ}
    (hab : a < b) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    IntervalIntegrable (fun t ↦ (c - t) * iteratedDeriv 2 f t) MeasureTheory.volume u v ∧
    IntervalIntegrable (fun t ↦ (t - c) * iteratedDeriv 2 f t) MeasureTheory.volume u v :=
  ⟨by simpa [sub_eq_neg_add, add_comm] using
      intervalIntegrable_linear_mul_iteratedDeriv_two hab hau huv hvb hf (-1) c,
   by simpa [sub_eq_add_neg] using
      intervalIntegrable_linear_mul_iteratedDeriv_two hab hau huv hvb hf 1 (-c)⟩

private lemma integral_sub_left_sq {u v : ℝ} : ∫ t in u..v, (t - u) = (v - u) ^ 2 / 2 := by
  have hd : ∀ t ∈ uIcc u v, HasDerivAt (fun s ↦ (s - u) * (s - u) / 2) (t - u) t :=
    fun t _ ↦
      ((((hasDerivAt_id' t).sub_const u).mul
        ((hasDerivAt_id' t).sub_const u)).div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by fun_prop : Continuous fun t : ℝ ↦ t - u).continuousOn.intervalIntegrable]; ring

private lemma integral_sub_right_sq {u v : ℝ} : ∫ t in u..v, (v - t) = (v - u) ^ 2 / 2 := by
  have hd : ∀ t ∈ uIcc u v, HasDerivAt (fun s ↦ -((v - s) * (v - s) / 2)) (v - t) t :=
    fun t _ ↦
      (((((hasDerivAt_id' t).const_sub v).mul
        ((hasDerivAt_id' t).const_sub v)).div_const 2).neg).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by fun_prop : Continuous fun t : ℝ ↦ v - t).continuousOn.intervalIntegrable]; ring

private lemma abs_integral_mul_iteratedDeriv_two_le {f : ℝ → ℝ} (w W : ℝ → ℝ) {a b u v K2 : ℝ}
    (hab : a < b) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hK2 : ∀ t ∈ Icc a b, |iteratedDeriv 2 f t| ≤ K2)
    (hw_cont : ContinuousOn w (Icc u v))
    (hW_int : IntervalIntegrable W MeasureTheory.volume u v)
    (hw_bound : ∀ t ∈ Icc u v, |w t| ≤ W t) :
    |∫ t in u..v, w t * iteratedDeriv 2 f t| ≤ (∫ t in u..v, W t) * K2 := by
  have hint_abs : IntervalIntegrable (fun t ↦ |w t * iteratedDeriv 2 f t|)
      MeasureTheory.volume u v := by
    refine ((hw_cont.mul ((hf.continuousOn_iteratedDerivWithin (m := 2) (by decide)
      (uniqueDiffOn_Icc hab)).mono (Icc_subset_Icc hau hvb))).norm.intervalIntegrable_of_Icc
      huv).congr_ae ?_
    change ∀ᵐ t ∂MeasureTheory.volume.restrict (uIoc u v),
      |w t * iteratedDerivWithin 2 f (Icc a b) t| = |w t * iteratedDeriv 2 f t|
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, uIoc_of_le huv]
    filter_upwards [MeasureTheory.volume.ae_ne a, MeasureTheory.volume.ae_ne b] with t hta htb ht
    rw [iteratedDerivWithin_Icc_eq hab hf
      ⟨lt_of_le_of_ne (hau.trans ht.1.le) (Ne.symm hta), lt_of_le_of_ne (ht.2.trans hvb) htb⟩]
  have hmono : ∫ t in u..v, |w t * iteratedDeriv 2 f t| ≤ ∫ t in u..v, W t * K2 := by
    refine intervalIntegral.integral_mono_on huv hint_abs (hW_int.mul_const K2) fun t ht ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (hw_bound t ht) (hK2 t ⟨hau.trans ht.1, ht.2.trans hvb⟩)
      (abs_nonneg _) ((abs_nonneg _).trans (hw_bound t ht))
  rw [intervalIntegral.integral_mul_const] at hmono
  exact (intervalIntegral.abs_integral_le_integral_abs huv).trans hmono

/-- Second-order error bound for left two-point boundary extrapolation $\bar{f}(a)$ via Peano
integral remainder on $[a, x_2]$. -/
theorem abs_extrapLeft_sub_le (G : NonuniformGrid M) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc G.a G.b)) {K2 : ℝ}
    (hK2 : ∀ x ∈ Icc G.a G.b, |iteratedDeriv 2 f x| ≤ K2) :
    |G.extrapLeft (fun i ↦ f (G.staggeredNode i)) - f G.a| ≤
      (3 / 8) * K2 * G.maxCellSize ^ 2 := by
  have hM := G.hM
  set i0 : Fin M := ⟨0, by omega⟩
  set i1 : Fin M := ⟨1, by omega⟩
  set x1 := G.staggeredNode i0
  set x2 := G.staggeredNode i1
  set h1 := G.cellSize i0
  set h2 := G.cellSize i1
  have hx1_mem := G.staggeredNode_mem_Ioo i0
  have hx2_mem := G.staggeredNode_mem_Ioo i1
  have hx12 : x1 < x2 := G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  have hh1_pos := G.cellSize_pos i0
  have hh2_pos := (G.cellSize_pos i1).le
  have hden_pos : 0 < h1 + h2 := add_pos hh1_pos (G.cellSize_pos i1)
  have hx1_eq : x1 - G.a = h1 / 2 := G.staggeredStepLeft_eq_half
  have hx21_eq : x2 - x1 = (h1 + h2) / 2 := by
    have havg := G.staggeredStepInterior_eq_avg ⟨0, by omega⟩
    rw [staggeredStepInterior_apply] at havg
    rw [show (⟨(⟨0, by omega⟩ : Fin (M - 1)).1, by omega⟩ : Fin M) = i0 from rfl,
      show (⟨(⟨0, by omega⟩ : Fin (M - 1)).1 + 1, by simp; omega⟩ : Fin M) = i1 from rfl] at havg
    linarith [havg]
  have h1_eq : x1 = G.a + h1 / 2 := by linarith
  have h2_eq : x2 = G.a + h1 + h2 / 2 := by linarith
  set d0 := derivWithin f (Icc G.a G.b) G.a
  have hp1 := taylor_forward_peano hx1_mem.1 hx1_mem.2.le hf
  have hp2 := taylor_forward_peano hx2_mem.1 hx2_mem.2.le hf
  set c1 := (2 * h1 + h2) / (h1 + h2)
  set c2 := h1 / (h1 + h2)
  have hint1 := (intervalIntegrable_sub_mul_iteratedDeriv_two G.hab le_rfl hx1_mem.1.le
    (hx12.le.trans hx2_mem.2.le) hf (c := x2)).1
  have hint2 := (intervalIntegrable_sub_mul_iteratedDeriv_two G.hab hx1_mem.1.le hx12.le
    hx2_mem.2.le hf (c := x2)).1
  have hint1a := (intervalIntegrable_sub_mul_iteratedDeriv_two G.hab le_rfl hx1_mem.1.le
    (hx12.le.trans hx2_mem.2.le) hf (c := x1)).1
  have hsplit : ∫ t in G.a..x2, (x2 - t) * iteratedDeriv 2 f t =
      (∫ t in G.a..x1, (x2 - t) * iteratedDeriv 2 f t) +
        (∫ t in x1..x2, (x2 - t) * iteratedDeriv 2 f t) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hcomb1 : c1 * (∫ t in G.a..x1, (x1 - t) * iteratedDeriv 2 f t) -
      c2 * (∫ t in G.a..x1, (x2 - t) * iteratedDeriv 2 f t) =
      ∫ t in G.a..x1, (-(t - G.a)) * iteratedDeriv 2 f t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint1a.const_mul c1) (hint1.const_mul c2)]
    refine integral_congr_Ioo_eq hx1_mem.1.le fun t _ ↦ ?_
    have hlin : c1 * (x1 - t) - c2 * (x2 - t) = -(t - G.a) := by
      simp only [c1, c2, h1_eq, h2_eq]; field [hden_pos.ne']
    linear_combination hlin * iteratedDeriv 2 f t
  have hcomb2 : c2 * (∫ t in x1..x2, (x2 - t) * iteratedDeriv 2 f t) =
      ∫ t in x1..x2, (c2 * (x2 - t)) * iteratedDeriv 2 f t := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr_Ioo_eq hx12.le fun t _ ↦ by ring
  have hexpr : G.extrapLeft (fun i ↦ f (G.staggeredNode i)) - f G.a =
      (∫ t in G.a..x1, (-(t - G.a)) * iteratedDeriv 2 f t) -
        (∫ t in x1..x2, (c2 * (x2 - t)) * iteratedDeriv 2 f t) := by
    have hsplit_ext : G.extrapLeft (fun i ↦ f (G.staggeredNode i)) - f G.a =
        (c1 * f x1 - c2 * f x2) - f G.a := by
      rw [extrapLeft_def]
      change ((2 * h1 + h2) * f x1 - h1 * f x2) / (h1 + h2) - f G.a = _
      simp only [c1, c2]; ring
    have hvanish : (c1 * (f G.a + (x1 - G.a) * d0) - c2 * (f G.a + (x2 - G.a) * d0)) - f G.a =
        0 := by simp only [c1, c2, h1_eq, h2_eq]; field [hden_pos.ne']
    rw [hsplit_ext, show f x1 = f G.a + (x1 - G.a) * d0 + ∫ t in G.a..x1,
        (x1 - t) * iteratedDeriv 2 f t by linarith [hp1],
      show f x2 = f G.a + (x2 - G.a) * d0 + ∫ t in G.a..x2,
        (x2 - t) * iteratedDeriv 2 f t by linarith [hp2], hsplit]
    linear_combination hvanish + hcomb1 - hcomb2
  have hb1 : |∫ t in G.a..x1, (-(t - G.a)) * iteratedDeriv 2 f t| ≤ (h1 ^ 2 / 8) * K2 := by
    have hb := abs_integral_mul_iteratedDeriv_two_le (fun t ↦ -(t - G.a)) (fun t ↦ t - G.a)
      G.hab le_rfl hx1_mem.1.le hx1_mem.2.le hf hK2
      (continuous_id.sub continuous_const).neg.continuousOn
      (continuous_id.sub continuous_const).continuousOn.intervalIntegrable
      fun t ht ↦ by rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    rwa [show ∫ t in G.a..x1, (t - G.a) = h1 ^ 2 / 8 by
      rw [integral_sub_left_sq, hx1_eq]; ring] at hb
  have hb2 : |∫ t in x1..x2, (c2 * (x2 - t)) * iteratedDeriv 2 f t| ≤
      (h1 * (h1 + h2) / 8) * K2 := by
    have hc2 : 0 ≤ c2 := div_nonneg hh1_pos.le hden_pos.le
    have hb := abs_integral_mul_iteratedDeriv_two_le (fun t ↦ c2 * (x2 - t))
      (fun t ↦ c2 * (x2 - t)) G.hab hx1_mem.1.le hx12.le hx2_mem.2.le hf hK2
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.intervalIntegrable
      fun t ht ↦ by rw [abs_of_nonneg (mul_nonneg hc2 (sub_nonneg.mpr ht.2))]
    rwa [show ∫ t in x1..x2, c2 * (x2 - t) = h1 * (h1 + h2) / 8 by
      rw [intervalIntegral.integral_const_mul, integral_sub_right_sq, hx21_eq]
      simp only [c2]; field [hden_pos.ne']] at hb
  have hK2_nonneg : 0 ≤ K2 := (abs_nonneg _).trans (hK2 G.a ⟨le_rfl, G.hab.le⟩)
  have hh1_le := G.cellSize_le_maxCellSize i0
  have hh2_le := G.cellSize_le_maxCellSize i1
  have hmax_pos := G.maxCellSize_pos.le
  calc |G.extrapLeft (fun i ↦ f (G.staggeredNode i)) - f G.a|
      ≤ |∫ t in G.a..x1, (-(t - G.a)) * iteratedDeriv 2 f t| +
          |∫ t in x1..x2, (c2 * (x2 - t)) * iteratedDeriv 2 f t| := by rw [hexpr]; exact abs_sub _ _
    _ ≤ (h1 ^ 2 / 8) * K2 + (h1 * (h1 + h2) / 8) * K2 := add_le_add hb1 hb2
    _ ≤ ((2 * G.maxCellSize ^ 2 + G.maxCellSize * G.maxCellSize) / 8) * K2 := by
        rw [show (h1 ^ 2 / 8) * K2 + (h1 * (h1 + h2) / 8) * K2 =
          ((2 * h1 ^ 2 + h1 * h2) / 8) * K2 by ring]; gcongr
    _ = (3 / 8) * K2 * G.maxCellSize ^ 2 := by ring

/-- Spatial reflection of a nonuniform grid on $[a, b]$ to $[-b, -a]$. -/
def reflect (G : NonuniformGrid M) : NonuniformGrid M where
  a := -G.b; b := -G.a; hab := neg_lt_neg G.hab; hM := G.hM
  xHalf i := -G.xHalf ⟨M - i.1, by omega⟩
  strictMono_xHalf := fun i j hij ↦ neg_lt_neg (G.strictMono_xHalf (Fin.mk_lt_mk.mpr (by omega)))
  xHalf_zero := by simp [G.xHalf_last]
  xHalf_last := by
    rw [show (⟨M - M, by omega⟩ : Fin (M + 1)) = 0 from by ext; simp, G.xHalf_zero]

private lemma cellSize_reflect (G : NonuniformGrid M) (i : Fin M) :
    G.reflect.cellSize i = G.cellSize ⟨M - 1 - i.1, by omega⟩ := by
  simp only [cellSize_apply, reflect]
  rw [show (⟨M - i.succ.1, by omega⟩ : Fin (M + 1)) =
      (⟨M - 1 - i.1, by omega⟩ : Fin M).castSucc from by ext; simp; omega,
    show (⟨M - i.castSucc.1, by omega⟩ : Fin (M + 1)) =
      (⟨M - 1 - i.1, by omega⟩ : Fin M).succ from by ext; simp; omega]; ring

private lemma maxCellSize_reflect (G : NonuniformGrid M) :
    G.reflect.maxCellSize = G.maxCellSize := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, by have := G.hM; omega⟩, Finset.mem_univ _⟩
  refine le_antisymm
    (Finset.sup'_le hne _ fun i _ ↦ by rw [G.cellSize_reflect i]; exact G.cellSize_le_maxCellSize _)
    (Finset.sup'_le hne _ fun i _ ↦ by
      rw [show i = ⟨M - 1 - (M - 1 - i.1), by omega⟩ from by ext; simp; omega,
        ← G.cellSize_reflect ⟨M - 1 - i.1, by omega⟩]
      exact G.reflect.cellSize_le_maxCellSize _)

private lemma staggeredNode_reflect (G : NonuniformGrid M) (i : Fin M) :
    G.reflect.staggeredNode i = -G.staggeredNode ⟨M - 1 - i.1, by omega⟩ := by
  simp only [staggeredNode_apply, reflect]
  rw [show (⟨M - i.succ.1, by omega⟩ : Fin (M + 1)) =
      (⟨M - 1 - i.1, by omega⟩ : Fin M).castSucc from by ext; simp; omega,
    show (⟨M - i.castSucc.1, by omega⟩ : Fin (M + 1)) =
      (⟨M - 1 - i.1, by omega⟩ : Fin M).succ from by ext; simp; omega]; ring

private lemma deriv_comp_neg_eq (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ f (-y)) x = -deriv f (-x) := by
  by_cases hf : DifferentiableAt ℝ f (-x)
  · change deriv (f ∘ Neg.neg) x = -deriv f (-x)
    rw [(HasDerivAt.comp x hf.hasDerivAt (hasDerivAt_neg x)).deriv]; ring
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ f (-y)) x := fun h ↦ by
      rw [← neg_neg x] at h
      have h1 : DifferentiableAt ℝ ((fun y ↦ f (-y)) ∘ Neg.neg) (-x) :=
        DifferentiableAt.comp (-x) h (hasDerivAt_neg (-x)).differentiableAt
      rw [show ((fun y ↦ f (-y)) ∘ Neg.neg) = f by ext z; simp] at h1; exact hf h1
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot, neg_zero]

private lemma iteratedDeriv_two_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ f (-y)) x = iteratedDeriv 2 f (-x) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun y ↦ f (-y)) = -fun y ↦ deriv f (-y) by ext y; exact deriv_comp_neg_eq f y,
    deriv.neg, deriv_comp_neg_eq (deriv f) x, neg_neg]

/-- Second-order error bound for right two-point boundary extrapolation $\bar{f}(b)$ via Peano
integral remainder on $[x_{M-1}, b]$. -/
theorem abs_extrapRight_sub_le (G : NonuniformGrid M) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc G.a G.b)) {K2 : ℝ}
    (hK2 : ∀ x ∈ Icc G.a G.b, |iteratedDeriv 2 f x| ≤ K2) :
    |G.extrapRight (fun i ↦ f (G.staggeredNode i)) - f G.b| ≤
      (3 / 8) * K2 * G.maxCellSize ^ 2 := by
  have hM := G.hM
  have ha : G.reflect.a = -G.b := rfl
  have hb : G.reflect.b = -G.a := rfl
  have hleft := G.reflect.abs_extrapLeft_sub_le
    (hf.comp contDiff_neg.contDiffOn fun y hy ↦ by
      rw [ha, hb] at hy; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    (fun y hy ↦ by
      rw [ha, hb] at hy
      change |iteratedDeriv 2 (fun z ↦ f (-z)) y| ≤ K2
      rw [iteratedDeriv_two_comp_neg]
      exact hK2 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have heq : G.reflect.extrapLeft (fun i ↦ (f ∘ fun p ↦ -p) (G.reflect.staggeredNode i)) -
      (f ∘ fun p ↦ -p) G.reflect.a =
      G.extrapRight (fun i ↦ f (G.staggeredNode i)) - f G.b := by
    rw [G.reflect.extrapLeft_def, G.extrapRight_def, G.cellSize_reflect, G.cellSize_reflect,
      G.staggeredNode_reflect, G.staggeredNode_reflect]
    simp only [Function.comp_apply]
    rw [show (⟨M - 1 - (⟨0, by omega⟩ : Fin M).1, by omega⟩ : Fin M) =
        ⟨M - 1, by omega⟩ from by ext; simp,
      show (⟨M - 1 - (⟨1, by omega⟩ : Fin M).1, by omega⟩ : Fin M) =
        ⟨M - 2, by omega⟩ from by ext; simp; omega, ha]; simp only [neg_neg]; ring
  rwa [heq, G.maxCellSize_reflect] at hleft

private lemma rolle_three_points {f : ℝ → ℝ} {z1 z2 z3 : ℝ} (h12 : z1 < z2) (h23 : z2 < z3)
    (hfc : ContinuousOn f (Icc z1 z3))
    (hfd1 : ∀ t ∈ Ioo z1 z3, DifferentiableAt ℝ f t)
    (hfd2 : ∀ t ∈ Ioo z1 z3, DifferentiableAt ℝ (deriv f) t)
    (hz1 : f z1 = 0) (hz2 : f z2 = 0) (hz3 : f z3 = 0) :
    ∃ η ∈ Ioo z1 z3, iteratedDeriv 2 f η = 0 := by
  obtain ⟨ξ1, hξ1, hξ1_eq⟩ := exists_hasDerivAt_eq_zero h12
    (hfc.mono (Icc_subset_Icc_right h23.le)) (hz1.trans hz2.symm)
    (fun t ht ↦ (hfd1 t ⟨ht.1, ht.2.trans h23⟩).hasDerivAt)
  obtain ⟨ξ2, hξ2, hξ2_eq⟩ := exists_hasDerivAt_eq_zero h23
    (hfc.mono (Icc_subset_Icc_left h12.le)) (hz2.trans hz3.symm)
    (fun t ht ↦ (hfd1 t ⟨h12.trans ht.1, ht.2⟩).hasDerivAt)
  have hsub : Icc ξ1 ξ2 ⊆ Ioo z1 z3 := fun t ht ↦ ⟨hξ1.1.trans_le ht.1, ht.2.trans_lt hξ2.2⟩
  obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_zero (hξ1.2.trans hξ2.1)
    (fun t ht ↦ (hfd2 t (hsub ht)).continuousAt.continuousWithinAt)
    (hξ1_eq.trans hξ2_eq.symm) (fun t ht ↦ (hfd2 t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt)
  refine ⟨η, hsub ⟨hη.1.le, hη.2.le⟩, ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]; exact hη_eq

private lemma abs_sub_secantLine_le {f : ℝ → ℝ} {a b u w K2 : ℝ} (hab : a < b)
    (hu : u ∈ Ioo a b) (hw : w ∈ Ioo a b) (huw : u < w)
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hK2 : ∀ t ∈ Icc a b, |iteratedDeriv 2 f t| ≤ K2)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |((w - x) * f u + (x - u) * f w) / (w - u) - f x| ≤ (K2 / 2) * |x - u| * |w - x| := by
  have hK2_nonneg : 0 ≤ K2 := (abs_nonneg _).trans (hK2 a ⟨le_rfl, hab.le⟩)
  have hwu : w - u ≠ 0 := (sub_pos.mpr huw).ne'
  set L : ℝ → ℝ := fun t ↦ ((w - t) * f u + (t - u) * f w) / (w - u)
  change |L x - f x| ≤ (K2 / 2) * |x - u| * |w - x|
  by_cases hxu : x = u
  · rw [show L x = f x by rw [hxu]; simp only [L]; field, sub_self, abs_zero]; positivity
  by_cases hxw : x = w
  · rw [show L x = f x by rw [hxw]; simp only [L]; field, sub_self, abs_zero]; positivity
  set p : ℝ → ℝ := fun t ↦ (t - u) * (t - w)
  have hpx : p x ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hxu) (sub_ne_zero.mpr hxw)
  set C := (f x - L x) / p x
  set g : ℝ → ℝ := fun t ↦ f t - L t - C * p t
  have hgu : g u = 0 := by
    have hLu : L u = f u := by simp only [L]; field
    simp [g, p, hLu]
  have hgw : g w = 0 := by
    have hLw : L w = f w := by simp only [L]; field
    simp [g, p, hLw]
  have hgx : g x = 0 := by simp only [g, C, div_mul_cancel₀ _ hpx, sub_self]
  have hfc : ContinuousOn g (Icc a b) :=
    (hf.continuousOn.sub (by simp only [L]; fun_prop : Continuous L).continuousOn).sub
      (continuousOn_const.mul (by simp only [p]; fun_prop : Continuous p).continuousOn)
  have hf_ioo : ContDiffOn ℝ 2 f (Ioo a b) := hf.mono Ioo_subset_Icc_self
  have hfd1 : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t := fun t ht ↦
    (hf_ioo.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have hfd2 : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (deriv f) t := fun t ht ↦
    ((hf_ioo.differentiableOn_iteratedDerivWithin (m := 1) (by decide)
      isOpen_Ioo.uniqueDiffOn).congr (fun s hs ↦ by
        rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hs, iteratedDeriv_one])
      t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have hL_hasDeriv : ∀ t, HasDerivAt L ((f w - f u) / (w - u)) t := fun t ↦ by
    rw [show L = fun s ↦ f u + ((f w - f u) / (w - u)) * (s - u) by
      ext s; simp only [L]; field]
    simpa using ((hasDerivAt_id t).sub_const u |>.const_mul ((f w - f u) / (w - u))).const_add (f u)
  have hp_hasDeriv : ∀ t, HasDerivAt p (2 * t - (u + w)) t := fun t ↦
    (((hasDerivAt_id t).sub_const u).fun_mul ((hasDerivAt_id t).sub_const w)).congr_deriv
      (by simp; ring)
  have hg_deriv : ∀ t ∈ Ioo a b, deriv g t = deriv f t - (f w - f u) / (w - u) -
      C * (2 * t - (u + w)) := fun t ht ↦
    (((hfd1 t ht).hasDerivAt.sub (hL_hasDeriv t)).sub ((hp_hasDeriv t).const_mul C)).deriv
  have hgd1 : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t := fun t ht ↦
    ((hfd1 t ht).sub (hL_hasDeriv t).differentiableAt).sub
      ((hp_hasDeriv t).differentiableAt.const_mul C)
  have hgd2 : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (deriv g) t := fun t ht ↦
    (((hfd2 t ht).sub_const ((f w - f u) / (w - u))).sub
      (by fun_prop : DifferentiableAt ℝ (fun s ↦ C * (2 * s - (u + w))) t)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hg_deriv)
  have hex_eta : ∃ η ∈ Ioo a b, iteratedDeriv 2 g η = 0 := by
    rcases lt_or_gt_of_ne hxu with hlt_u | hgt_u
    · obtain ⟨η, hη, hη_eq⟩ := rolle_three_points hlt_u huw
        (hfc.mono (Icc_subset_Icc hx.1 hw.2.le))
        (fun t ht ↦ hgd1 t ⟨hx.1.trans_lt ht.1, lt_trans ht.2 hw.2⟩)
        (fun t ht ↦ hgd2 t ⟨hx.1.trans_lt ht.1, lt_trans ht.2 hw.2⟩) hgx hgu hgw
      exact ⟨η, ⟨hx.1.trans_lt hη.1, lt_trans hη.2 hw.2⟩, hη_eq⟩
    · rcases lt_or_gt_of_ne hxw with hlt_w | hgt_w
      · obtain ⟨η, hη, hη_eq⟩ := rolle_three_points hgt_u hlt_w
          (hfc.mono (Icc_subset_Icc hu.1.le hw.2.le))
          (fun t ht ↦ hgd1 t ⟨lt_trans hu.1 ht.1, lt_trans ht.2 hw.2⟩)
          (fun t ht ↦ hgd2 t ⟨lt_trans hu.1 ht.1, lt_trans ht.2 hw.2⟩) hgu hgx hgw
        exact ⟨η, ⟨lt_trans hu.1 hη.1, lt_trans hη.2 hw.2⟩, hη_eq⟩
      · obtain ⟨η, hη, hη_eq⟩ := rolle_three_points huw hgt_w
          (hfc.mono (Icc_subset_Icc hu.1.le hx.2))
          (fun t ht ↦ hgd1 t ⟨lt_trans hu.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
          (fun t ht ↦ hgd2 t ⟨lt_trans hu.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩) hgu hgw hgx
        exact ⟨η, ⟨lt_trans hu.1 hη.1, lt_of_lt_of_le hη.2 hx.2⟩, hη_eq⟩
  obtain ⟨η, hη_ioo, hη_eq⟩ := hex_eta
  have hg2_eq : iteratedDeriv 2 g η = iteratedDeriv 2 f η - 2 * C := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one,
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hη_ioo) hg_deriv).deriv_eq]
    have hlin : HasDerivAt (fun s : ℝ ↦ C * (2 * s - (u + w))) (2 * C) η :=
      (((hasDerivAt_id η).const_mul 2).sub_const (u + w)).const_mul C |>.congr_deriv (by ring)
    exact (((hfd2 η hη_ioo).hasDerivAt.sub_const ((f w - f u) / (w - u))).sub hlin).deriv
  have hC_abs : |C| ≤ K2 / 2 := by
    rw [show C = iteratedDeriv 2 f η / 2 by linarith, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hK2 η ⟨hη_ioo.1.le, hη_ioo.2.le⟩) two_pos.le
  calc |L x - f x| = |C| * (|x - u| * |w - x|) := by
        rw [show L x - f x = -(C * p x) by simp only [C, div_mul_cancel₀ _ hpx]; ring,
          abs_neg, abs_mul]; congr 1; simp only [p, abs_mul, abs_sub_comm w x]
    _ ≤ (K2 / 2) * |x - u| * |w - x| := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hC_abs (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma exists_staggered_interval (G : NonuniformGrid M) (x : ℝ) :
    (x ≤ G.staggeredNode ⟨0, by have := G.hM; omega⟩) ∨
    (G.staggeredNode ⟨M - 1, by have := G.hM; omega⟩ ≤ x) ∨
    (∃ i : Fin (M - 1),
      G.staggeredNode ⟨i.1, by omega⟩ ≤ x ∧ x ≤ G.staggeredNode ⟨i.1 + 1, by omega⟩) := by
  have hM := G.hM
  by_cases hL : x ≤ G.staggeredNode ⟨0, by omega⟩; · exact Or.inl hL
  right
  by_cases hR : G.staggeredNode ⟨M - 1, by omega⟩ ≤ x; · exact Or.inl hR
  right; classical
  set S : Finset (Fin M) := Finset.univ.filter (fun i ↦ G.staggeredNode i ≤ x)
  have hS_ne : S.Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp hL).le⟩⟩
  set i0 : Fin M := S.max' hS_ne
  have hi0_le : G.staggeredNode i0 ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hi0_lt : i0.1 < M - 1 := by
    by_contra hge
    have hi0_eq : i0 = ⟨M - 1, by omega⟩ := Fin.ext (show i0.1 = M - 1 by have := i0.isLt; omega)
    rw [hi0_eq] at hi0_le
    exact hR hi0_le
  refine ⟨⟨i0.1, hi0_lt⟩, hi0_le, ?_⟩
  by_contra hgt
  have hm := Finset.le_max' S ⟨i0.1 + 1, by omega⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp hgt).le⟩)
  exact absurd hm (Nat.not_succ_le_self i0.1)

private lemma abs_piecewiseLinearInterp_sub_le_left (G : NonuniformGrid M) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc G.a G.b)) {K2 : ℝ}
    (hK2 : ∀ x ∈ Icc G.a G.b, |iteratedDeriv 2 f x| ≤ K2)
    {x : ℝ} (hx : x ∈ Icc G.a G.b)
    (hL : x ≤ G.staggeredNode ⟨0, by have := G.hM; omega⟩) :
    |G.piecewiseLinearInterp (fun i ↦ f (G.staggeredNode i)) x - f x| ≤
      (3 / 8) * K2 * G.maxCellSize ^ 2 := by
  have hM := G.hM
  have hK2_nonneg : 0 ≤ K2 := (abs_nonneg _).trans (hK2 G.a ⟨le_rfl, G.hab.le⟩)
  have hmax_nonneg := G.maxCellSize_pos.le
  set i0 : Fin M := ⟨0, by omega⟩
  set i1 : Fin M := ⟨1, by omega⟩
  set x1 := G.staggeredNode i0
  set x2 := G.staggeredNode i1
  have hx12 : x1 < x2 := G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  have hsL : G.staggeredStepLeft = G.cellSize i0 / 2 := G.staggeredStepLeft_eq_half
  have hx1_eq : x1 - G.a = G.cellSize i0 / 2 := G.staggeredStepLeft_eq_half
  have hsI : x2 - x1 = (G.cellSize i0 + G.cellSize i1) / 2 := by
    have havg := G.staggeredStepInterior_eq_avg ⟨0, by omega⟩
    rw [staggeredStepInterior_apply] at havg
    rw [show (⟨(⟨0, by omega⟩ : Fin (M - 1)).1, by omega⟩ : Fin M) = i0 from rfl,
      show (⟨(⟨0, by omega⟩ : Fin (M - 1)).1 + 1, by simp; omega⟩ : Fin M) = i1 from rfl]
      at havg
    linarith [havg]
  have hsec : G.piecewiseLinearInterp (fun i ↦ f (G.staggeredNode i)) x =
      ((x2 - x) * f x1 + (x - x1) * f x2) / (x2 - x1) := by
    rw [G.piecewiseLinearInterp_eq_left _ hL, G.extrapLeft_def]
    change ((x1 - x) * (((2 * G.cellSize i0 + G.cellSize i1) * f x1 -
        G.cellSize i0 * f x2) / (G.cellSize i0 + G.cellSize i1)) +
        (x - G.a) * f x1) / G.staggeredStepLeft =
      ((x2 - x) * f x1 + (x - x1) * f x2) / (x2 - x1)
    rw [hsL, show x - G.a = (x - x1) + G.cellSize i0 / 2 by linarith,
      show x2 - x = (G.cellSize i0 + G.cellSize i1) / 2 - (x - x1) by linarith, hsI]
    set h0 := G.cellSize i0
    set h1 := G.cellSize i1
    have hh0_ne : h0 ≠ 0 := (G.cellSize_pos i0).ne'
    have hh01_ne : h0 + h1 ≠ 0 := (add_pos (G.cellSize_pos i0) (G.cellSize_pos i1)).ne'
    rw [show ((x1 - x) * (((2 * h0 + h1) * f x1 - h0 * f x2) / (h0 + h1)) +
        ((x - x1) + h0 / 2) * f x1) / (h0 / 2) =
      (((x1 - x) * ((2 * h0 + h1) * f x1 - h0 * f x2) +
        ((x - x1) + h0 / 2) * f x1 * (h0 + h1)) / (h0 + h1)) / (h0 / 2) by
      congr 1; rw [add_div, mul_div_cancel_right₀ _ hh01_ne, mul_div_assoc]]
    rw [div_div, div_eq_div_iff (mul_ne_zero hh01_ne (div_ne_zero hh0_ne two_ne_zero))
      (div_ne_zero hh01_ne two_ne_zero)]
    ring
  rw [hsec]
  have h1 : |x - x1| ≤ G.cellSize i0 / 2 := by
    rw [abs_sub_comm x x1, abs_of_nonneg (sub_nonneg.mpr hL)]; linarith [hx.1]
  have h2 : |x2 - x| ≤ G.cellSize i0 + G.cellSize i1 / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hL.trans hx12.le))]; linarith [hx.1]
  have hh0 := G.cellSize_le_maxCellSize i0
  have hh1 := G.cellSize_le_maxCellSize i1
  have hh0_pos := (G.cellSize_pos i0).le
  have hh1_pos := (G.cellSize_pos i1).le
  calc |((x2 - x) * f x1 + (x - x1) * f x2) / (x2 - x1) - f x|
      ≤ (K2 / 2) * |x - x1| * |x2 - x| :=
        abs_sub_secantLine_le G.hab (G.staggeredNode_mem_Ioo i0)
          (G.staggeredNode_mem_Ioo i1) hx12 hf hK2 hx
    _ ≤ (K2 / 2) * (G.cellSize i0 / 2) * (G.cellSize i0 + G.cellSize i1 / 2) := by gcongr
    _ ≤ (K2 / 2) * (G.maxCellSize / 2) * (G.maxCellSize + G.maxCellSize / 2) := by gcongr
    _ = (3 / 8) * K2 * G.maxCellSize ^ 2 := by ring

/-- Global second-order error bound for the piecewise linear interpolant $\mathcal{L}_h[f]$ on
$[a, b]$: $|\mathcal{L}_h[f](x) - f(x)| \le \frac{3}{8} K_2 h^2$ for all $x \in [a, b]$. -/
theorem abs_piecewiseLinearInterp_sub_le (G : NonuniformGrid M) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc G.a G.b)) {K2 : ℝ}
    (hK2 : ∀ x ∈ Icc G.a G.b, |iteratedDeriv 2 f x| ≤ K2)
    {x : ℝ} (hx : x ∈ Icc G.a G.b) :
    |G.piecewiseLinearInterp (fun i ↦ f (G.staggeredNode i)) x - f x| ≤
      (3 / 8) * K2 * G.maxCellSize ^ 2 := by
  have hM := G.hM
  have hK2_nonneg : 0 ≤ K2 := (abs_nonneg _).trans (hK2 G.a ⟨le_rfl, G.hab.le⟩)
  have hmax_nonneg := G.maxCellSize_pos.le
  rcases G.exists_staggered_interval x with hL | hR | ⟨i, hi1, hi2⟩
  · exact G.abs_piecewiseLinearInterp_sub_le_left hf hK2 hx hL
  · have ha : G.reflect.a = -G.b := rfl
    have hb : G.reflect.b = -G.a := rfl
    have hnx : -x ∈ Icc G.reflect.a G.reflect.b :=
      ⟨by rw [ha]; linarith [hx.2], by rw [hb]; linarith [hx.1]⟩
    have hnxL : -x ≤ G.reflect.staggeredNode ⟨0, by omega⟩ := by
      rw [G.staggeredNode_reflect, show (⟨M - 1 - (⟨0, by omega⟩ : Fin M).1, by omega⟩ : Fin M) =
        ⟨M - 1, by omega⟩ from by ext; simp]; linarith [hR]
    have hleft := G.reflect.abs_piecewiseLinearInterp_sub_le_left
      (hf.comp contDiff_neg.contDiffOn fun y hy ↦ by
        rw [ha, hb] at hy; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (fun y hy ↦ by
        rw [ha, hb] at hy
        change |iteratedDeriv 2 (fun z ↦ f (-z)) y| ≤ K2
        rw [iteratedDeriv_two_comp_neg]
        exact hK2 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩) hnx hnxL
    have heq : G.reflect.piecewiseLinearInterp
        (fun i ↦ (f ∘ fun p ↦ -p) (G.reflect.staggeredNode i)) (-x) -
        (f ∘ fun p ↦ -p) (-x) =
        G.piecewiseLinearInterp (fun i ↦ f (G.staggeredNode i)) x - f x := by
      rw [G.reflect.piecewiseLinearInterp_eq_left _ hnxL,
        G.piecewiseLinearInterp_eq_right _ hR, G.reflect.staggeredStepLeft_eq_half,
        G.staggeredStepRight_eq_half, G.reflect.extrapLeft_def, G.extrapRight_def,
        G.cellSize_reflect, G.cellSize_reflect, G.staggeredNode_reflect, G.staggeredNode_reflect]
      simp only [Function.comp_apply]
      rw [show (⟨M - 1 - (⟨0, by omega⟩ : Fin M).1, by omega⟩ : Fin M) =
          ⟨M - 1, by omega⟩ from by ext; simp,
        show (⟨M - 1 - (⟨1, by omega⟩ : Fin M).1, by omega⟩ : Fin M) =
          ⟨M - 2, by omega⟩ from by ext; simp; omega, ha]; simp only [neg_neg]; ring
    rwa [heq, G.maxCellSize_reflect] at hleft
  · set i0 : Fin M := ⟨i.1, by omega⟩
    set i1 : Fin M := ⟨i.1 + 1, by omega⟩
    set x0 := G.staggeredNode i0
    set x1 := G.staggeredNode i1
    have hx01 : x0 < x1 := G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    rw [G.piecewiseLinearInterp_eq_interior _ i hi1 hi2]
    change |((x1 - x) * f x0 + (x - x0) * f x1) / (x1 - x0) - f x| ≤
      (3 / 8) * K2 * G.maxCellSize ^ 2
    have hprod : |x - x0| * |x1 - x| ≤ (x1 - x0) ^ 2 / 4 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hi1), abs_of_nonneg (sub_nonneg.mpr hi2)]
      nlinarith [sq_nonneg ((x - x0) - (x1 - x))]
    have hstep_le : x1 - x0 ≤ G.maxCellSize := by
      change G.staggeredStepInterior i ≤ G.maxCellSize
      rw [G.staggeredStepInterior_eq_avg]
      linarith [G.cellSize_le_maxCellSize i1, G.cellSize_le_maxCellSize i0]
    calc |((x1 - x) * f x0 + (x - x0) * f x1) / (x1 - x0) - f x|
        ≤ (K2 / 2) * (|x - x0| * |x1 - x|) := by
          rw [← mul_assoc]; exact abs_sub_secantLine_le G.hab (G.staggeredNode_mem_Ioo i0)
            (G.staggeredNode_mem_Ioo i1) hx01 hf hK2 hx
      _ ≤ (K2 / 2) * ((x1 - x0) ^ 2 / 4) := by gcongr
      _ ≤ (K2 / 2) * (G.maxCellSize ^ 2 / 4) := by gcongr
      _ ≤ (3 / 8) * K2 * G.maxCellSize ^ 2 := by
          linarith [mul_nonneg hK2_nonneg (sq_nonneg G.maxCellSize)]

end NonuniformGrid

end Papers.arxiv_2312_10577
