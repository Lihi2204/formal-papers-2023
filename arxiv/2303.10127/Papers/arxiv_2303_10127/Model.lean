module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Delabays, Francesco Bullo,
   "Semicontraction and Synchronization of Kuramoto-Sakaguchi Oscillator Networks",
   arXiv:2303.10127 (v2), https://arxiv.org/abs/2303.10127, DOI:
   https://doi.org/10.1109/LCSYS.2023.3275169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Data.Int.Order.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Kuramoto–Sakaguchi Oscillator Networks, Winding Cells, and Cohesive Sets

Formalizes Section II (`\label{sec:ks-all}`) of Delabays and Bullo
(`arXiv:2303.10127v2`):

1. **Weighted undirected graphs and Laplacians** (`\label{sec:ks-all}`): weighted degree
   `weightedDeg`, maximal weighted degree `maxWeightedDeg`, weighted Laplacian matrix
   `weightedLaplacian`, oriented incidence factorization `L = B * A * Bᵀ`, positive
   semidefiniteness, zero smallest eigenvalue, and strict positivity of the algebraic
   connectivity `algebraicConnectivity = λ₂(L)` on connected graphs with at least two vertices.
2. **Kuramoto–Sakaguchi dynamics** (`\label{sec:ks}`): vector field `ksField` (`\label{eq:ks}`),
   odd/even coupling decomposition `ksOddField` and `ksEvenField` (`\label{eq:ks_dec}`),
   translational invariance along `span(1)`, and frequency synchronous states
   `IsSynchronousState` (`\label{eq:sync}`) with linear-in-time trajectories (`\label{eq:sync-t}`).
3. **Counterclockwise differences, winding cells, and cohesive sets** (`\label{sec:winding}`):
   principal angle difference `dcc` in `[-π, π)` (`\label{eq:dcc}`), graph cycles `GraphCycle`,
   winding numbers `windingNumber` (`\label{eq:wn}`), winding vectors `windingVector`
   (`\label{eq:wv}`), winding cells `windingCell` (`\label{eq:wc}`), `γ`-cohesive sets
   `cohesiveSet`, and `γ`-cohesive `u`-winding cells `cohesiveWindingCell` (`\label{eq:cohes-wc}`).

## Main declarations

- `IsPositiveGraphWeight`, `weightedDeg`, `maxWeightedDeg`, `weightedLaplacian`,
  `isHermitian_weightedLaplacian`, `posSemidef_weightedLaplacian`, `algebraicConnectivity`,
  `algebraicConnectivity_pos`.
- `ksField`, `ksOddField`, `ksEvenField`, `ksField_eq_add_odd_even`,
  `ksField_add_smul_one`, `IsSynchronousState`, `hasDerivAt_synchronousTrajectory`.
- `dcc`, `dcc_mem_Ico`, `exists_int_dcc`, `sin_dcc`, `cos_dcc`, `GraphCycle`,
  `windingNumber`, `windingVector`, `windingCell`, `cohesiveSet`, `cohesiveWindingCell`.

## Source correspondence

- `\label{sec:ks-all}`: `IsPositiveGraphWeight`, `weightedDeg`, `maxWeightedDeg`,
  `weightedLaplacian`, `weightedLaplacian_eq_orientedInc_mul`, `algebraicConnectivity`,
  `algebraicConnectivity_pos`.
- `\label{eq:ks}`: `ksField`.
- `\label{eq:ks_dec}`: `ksOddField`, `ksEvenField`, `ksField_eq_add_odd_even`.
- `\label{eq:sync}`, `\label{eq:sync-t}`: `IsSynchronousState`,
  `hasDerivAt_synchronousTrajectory`.
- `\label{eq:dcc}`: `dcc`, `dcc_mem_Ico`, `exists_int_dcc`, `dcc_eq_sub_of_abs_lt`.
- `\label{eq:wn}`, `\label{eq:wv}`, `\label{eq:wc}`, `\label{eq:cohes-wc}`:
  `GraphCycle`, `windingNumber`, `windingVector`, `windingCell`, `cohesiveSet`,
  `cohesiveWindingCell`.

## Formalization notes

None.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2303_10127

/-! ### 1. Weighted Undirected Graphs and Laplacian Spectrum -/

section WeightedGraph

variable {V : Type*}

/-- Symmetric nonnegative edge weights supported on the edges of `G : SimpleGraph V`,
strictly positive on every adjacent pair. -/
structure IsPositiveGraphWeight (G : SimpleGraph V) (w : V → V → ℝ) : Prop where
  /-- Symmetry of edge weights: `w i j = w j i`. -/
  symm : ∀ i j, w i j = w j i
  /-- Strict positivity of weights on adjacent vertices. -/
  pos_of_adj : ∀ {i j}, G.Adj i j → 0 < w i j
  /-- Vanishing of weights on non-adjacent vertex pairs. -/
  zero_of_not_adj : ∀ {i j}, ¬ G.Adj i j → w i j = 0

/-- Nonnegativity of all edge weights in `IsPositiveGraphWeight G w`. -/
theorem IsPositiveGraphWeight.nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (i j : V) : 0 ≤ w i j := by
  by_cases hadj : G.Adj i j
  · exact (hw.pos_of_adj hadj).le
  · simp [hw.zero_of_not_adj hadj]

/-- Vanishing of diagonal weights `w i i = 0`. -/
theorem IsPositiveGraphWeight.diag_zero {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (i : V) : w i i = 0 :=
  hw.zero_of_not_adj (G.loopless.irrefl i)

/-- Weighted degree `deg_i = ∑ j, w i j` of vertex `i`. -/
def weightedDeg [Fintype V] (w : V → V → ℝ) (i : V) : ℝ :=
  ∑ j : V, w i j

/-- Definitional unfolding of `weightedDeg`. -/
theorem weightedDeg_def [Fintype V] (w : V → V → ℝ) (i : V) :
    weightedDeg w i = ∑ j : V, w i j := rfl

/-- Entrywise evaluation of `weightedDeg`. -/
@[simp]
theorem weightedDeg_apply [Fintype V] (w : V → V → ℝ) (i : V) :
    weightedDeg w i = ∑ j : V, w i j := rfl

/-- Nonnegativity of `weightedDeg` for nonnegative weights. -/
theorem IsPositiveGraphWeight.weightedDeg_nonneg [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (i : V) : 0 ≤ weightedDeg w i :=
  Finset.sum_nonneg fun j _ ↦ hw.nonneg i j

/-- Strict positivity of `weightedDeg` on a connected graph with at least two vertices. -/
theorem IsPositiveGraphWeight.weightedDeg_pos [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (i : V) : 0 < weightedDeg w i := by
  have h1lt : 1 < Fintype.card V := by omega
  obtain ⟨j, hij⟩ := Fintype.exists_ne_of_one_lt_card h1lt i
  obtain ⟨p⟩ := hconn i j
  cases p with
  | nil => exact absurd rfl hij
  | @cons _ u _ hadj _ =>
    refine Finset.sum_pos' (fun k _ ↦ hw.nonneg i k) ⟨u, Finset.mem_univ u, hw.pos_of_adj hadj⟩

/-- Maximal weighted degree `d_max = max_i deg_i` of a weighted graph on a nonempty vertex set. -/
def maxWeightedDeg [Fintype V] [Nonempty V] (w : V → V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (weightedDeg w)

/-- Definitional unfolding of `maxWeightedDeg`. -/
theorem maxWeightedDeg_def [Fintype V] [Nonempty V] (w : V → V → ℝ) :
    maxWeightedDeg w = Finset.univ.sup' Finset.univ_nonempty (weightedDeg w) := rfl

/-- Every vertex degree is bounded above by `maxWeightedDeg`. -/
theorem weightedDeg_le_maxWeightedDeg [Fintype V] [Nonempty V] (w : V → V → ℝ) (i : V) :
    weightedDeg w i ≤ maxWeightedDeg w :=
  Finset.le_sup' (weightedDeg w) (Finset.mem_univ i)

/-- Strict positivity of `maxWeightedDeg` on a connected graph with at least two vertices. -/
theorem IsPositiveGraphWeight.maxWeightedDeg_pos [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : 0 < maxWeightedDeg w := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact (hw.weightedDeg_pos hconn hcard i₀).trans_le (weightedDeg_le_maxWeightedDeg w i₀)

/-- The weighted graph Laplacian matrix `L_G` with entries `L_{ii} = ∑_k w_{ik}` and
`L_{ij} = -w_{ij}` for `i ≠ j`. -/
def weightedLaplacian [Fintype V] [DecidableEq V] (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then weightedDeg w i else -w i j

/-- Entrywise evaluation of `weightedLaplacian`. -/
@[simp, grind =]
theorem weightedLaplacian_apply [Fintype V] [DecidableEq V] (w : V → V → ℝ) (i j : V) :
    weightedLaplacian w i j = if i = j then weightedDeg w i else -w i j := rfl

/-- Action of `weightedLaplacian w` on a vector `x : V → ℝ`. -/
theorem weightedLaplacian_mulVec_apply [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (x : V → ℝ) (i : V) :
    (weightedLaplacian w *ᵥ x) i = ∑ j : V, w i j * (x i - x j) := by
  simp only [mulVec, dotProduct, weightedLaplacian_apply]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ (if i = j then weightedDeg w i else -w i j) * x j) (Finset.mem_univ i)]
  simp only [↓reduceIte, weightedDeg_def, Finset.sum_mul]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w i j * (x i - x j)) (Finset.mem_univ i)]
  simp only [sub_self, mul_zero, zero_add]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w i j * x i) (Finset.mem_univ i)]
  rw [hw.diag_zero i, zero_mul, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simp [hij]
  ring

/-- Every row of `weightedLaplacian w` sums to zero: `L_G *ᵥ 1 = 0`. -/
theorem weightedLaplacian_mulVec_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) :
    weightedLaplacian w *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simp [weightedLaplacian_mulVec_apply hw]

/-- Symmetry (`IsHermitian`) of `weightedLaplacian w`. -/
theorem isHermitian_weightedLaplacian [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) :
    (weightedLaplacian w).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, weightedLaplacian_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, hw.symm i j]

/-- Quadratic form identity `x ⬝ᵥ (L_G *ᵥ x) = (∑ i, ∑ j, w i j * (x i - x j) ^ 2) / 2`. -/
theorem dotProduct_weightedLaplacian_mulVec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (x : V → ℝ) :
    x ⬝ᵥ (weightedLaplacian w *ᵥ x) =
      (∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2) / 2 := by
  have h1 : x ⬝ᵥ (weightedLaplacian w *ᵥ x) = ∑ i : V, ∑ j : V, w i j * x i * (x i - x j) := by
    simp only [dotProduct, weightedLaplacian_mulVec_apply hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : x ⬝ᵥ (weightedLaplacian w *ᵥ x) = ∑ i : V, ∑ j : V, w i j * x j * (x j - x i) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hw.symm j i]
  have hsum : 2 * (x ⬝ᵥ (weightedLaplacian w *ᵥ x)) =
      ∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2 := by
    calc 2 * (x ⬝ᵥ (weightedLaplacian w *ᵥ x))
      _ = (∑ i : V, ∑ j : V, w i j * x i * (x i - x j)) +
            (∑ i : V, ∑ j : V, w i j * x j * (x j - x i)) := by linarith [h1, h2]
      _ = ∑ i : V, ∑ j : V, (w i j * x i * (x i - x j) + w i j * x j * (x j - x i)) := by
            simp_rw [← Finset.sum_add_distrib]
      _ = ∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Positive semidefiniteness of `weightedLaplacian w`. -/
theorem posSemidef_weightedLaplacian [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) :
    (weightedLaplacian w).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_weightedLaplacian hw) fun x ↦ ?_
  rw [star_trivial, dotProduct_weightedLaplacian_mulVec hw]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) (by norm_num)
  exact mul_nonneg (hw.nonneg i j) (sq_nonneg _)

/-- Nullspace characterization of `weightedLaplacian w` on a connected graph:
`L_G *ᵥ x = 0` iff `x` is constant. -/
theorem weightedLaplacian_mulVec_eq_zero_iff_const [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w)
    (hconn : G.Connected) (x : V → ℝ) :
    weightedLaplacian w *ᵥ x = 0 ↔ ∀ i j : V, x i = x j := by
  rw [← (posSemidef_weightedLaplacian hw).toLinearMap₂'_zero_iff, star_trivial,
    Matrix.toLinearMap₂'_apply', dotProduct_weightedLaplacian_mulVec hw]
  constructor
  · intro h0 i j
    have hsum0 : ∑ a : V, ∑ b : V, w a b * (x a - x b) ^ 2 = 0 := by linarith
    have hadj_eq : ∀ a b : V, G.Adj a b → x a = x b := fun a b hab ↦ by
      have hterm0 : w a b * (x a - x b) ^ 2 = 0 := by
        have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
          mul_nonneg (hw.nonneg u v) (sq_nonneg _)).mp hsum0 a (Finset.mem_univ a)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
          mul_nonneg (hw.nonneg a v) (sq_nonneg _)).mp ha0 b (Finset.mem_univ b)
      rcases mul_eq_zero.mp hterm0 with hw0 | hsq0
      · exact absurd hw0 (hw.pos_of_adj hab).ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    obtain ⟨p⟩ := hconn i j
    induction p with
    | nil => rfl
    | cons hab _ ih => exact (hadj_eq _ _ hab).trans ih
  · intro hconst
    have hzero : ∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hconst i j]
    rw [hzero, zero_div]

/-- Oriented incidence matrix `B : Matrix V E ℝ` associated with an edge orientation
`src dst : E → V`. -/
def orientedIncMatrix {E : Type*} [DecidableEq V] (src dst : E → V) : Matrix V E ℝ :=
  Matrix.of fun i e ↦ (if i = src e then 1 else 0) - (if i = dst e then 1 else 0)

/-- Entrywise evaluation of `orientedIncMatrix`. -/
@[simp]
theorem orientedIncMatrix_apply {E : Type*} [DecidableEq V] (src dst : E → V) (i : V) (e : E) :
    orientedIncMatrix src dst i e =
      (if i = src e then 1 else 0) - (if i = dst e then 1 else 0) := rfl

/-- Factorization `L_G = B * A * Bᵀ` of the weighted Laplacian into the oriented incidence
matrix `B` and diagonal edge-weight matrix `A`. -/
theorem weightedLaplacian_eq_orientedInc_mul [Fintype V] [DecidableEq V]
    {E : Type*} [Fintype E] [DecidableEq E] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (src dst : E → V) (hnoloop : ∀ e : E, src e ≠ dst e)
    (a : E → ℝ)
    (heq : ∀ i j : V, i ≠ j →
      w i j = ∑ e : E, a e *
        ((if i = src e ∧ j = dst e then 1 else 0) +
         (if i = dst e ∧ j = src e then 1 else 0))) :
    weightedLaplacian w =
      orientedIncMatrix src dst * Matrix.diagonal a * (orientedIncMatrix src dst)ᵀ := by
  ext i j
  simp only [weightedLaplacian_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, orientedIncMatrix, Matrix.of_apply]
  have hentry : ∀ e : E,
      (∑ k : E, ((if i = src k then (1 : ℝ) else 0) - (if i = dst k then 1 else 0)) *
        (if k = e then a k else 0)) *
        ((if j = src e then 1 else 0) - (if j = dst e then 1 else 0)) =
      a e * (((if i = src e then 1 else 0) - (if i = dst e then 1 else 0)) *
        ((if j = src e then 1 else 0) - (if j = dst e then 1 else 0))) := fun e ↦ by
    rw [Finset.sum_eq_single e]
    · simp only [↓reduceIte]; ring
    · intro k _ hke; simp only [hke, ↓reduceIte, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ e) hmem
  rw [Finset.sum_congr rfl fun e _ ↦ hentry e]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, weightedDeg_def]
    have hdiag : ∀ e : E,
        a e * (((if i = src e then (1 : ℝ) else 0) - (if i = dst e then 1 else 0)) *
          ((if i = src e then 1 else 0) - (if i = dst e then 1 else 0))) =
        ∑ k : V, a e *
          ((if i = src e ∧ k = dst e then 1 else 0) +
           (if i = dst e ∧ k = src e then 1 else 0)) := fun e ↦ by
      have hsd := hnoloop e
      by_cases his : i = src e
      · rw [Finset.sum_eq_single (dst e)]
        · simp [his, hsd]
        · intro k _ hkd; simp [his, hsd, hkd]
        · intro hmem; exact absurd (Finset.mem_univ (dst e)) hmem
      · by_cases hid : i = dst e
        · rw [Finset.sum_eq_single (src e)]
          · simp [hid, Ne.symm hsd]
          · intro k _ hks; simp [hid, Ne.symm hsd, hks]
          · intro hmem; exact absurd (Finset.mem_univ (src e)) hmem
        · simp [his, hid]
    simp_rw [hdiag]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : i = k
    · rw [← hik, hw.diag_zero i, Finset.sum_eq_zero]
      intro e _
      have hsd := hnoloop e
      by_cases his : i = src e
      · simp [his, hsd]
      · simp [his]
    · exact heq i k hik
  · simp only [hij, ↓reduceIte, heq i j hij, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases his : i = src e <;> by_cases hid : i = dst e <;>
      by_cases hjs : j = src e <;> by_cases hjd : j = dst e <;>
      simp_all

/-- The algebraic connectivity `λ₂(L_G)` of a weighted graph on at least two vertices, defined as
index `1` in the ascending eigenvalue enumeration `eigenvaluesInc` of `weightedLaplacian w`. -/
noncomputable def algebraicConnectivity [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (hcard : 2 ≤ Fintype.card V) : ℝ :=
  (isHermitian_weightedLaplacian hw).eigenvaluesInc ⟨1, by omega⟩

/-- Smallest ascending eigenvalue of `weightedLaplacian w` is `0`. -/
theorem eigenvaluesInc_weightedLaplacian_zero [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (hpos : 0 < Fintype.card V) :
    (isHermitian_weightedLaplacian hw).eigenvaluesInc ⟨0, hpos⟩ = 0 := by
  have hL := isHermitian_weightedLaplacian hw
  have hpsd := posSemidef_weightedLaplacian hw
  refine le_antisymm ?_ (hpsd.eigenvaluesInc_nonneg ⟨0, hpos⟩)
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
  have : Nonempty V := ⟨v₀⟩
  let oneVec : V → ℝ := 1
  have hone_ne : oneVec ≠ 0 := fun h ↦ one_ne_zero (congrFun h v₀)
  have hray := hL.eigenvaluesInc_zero_le_rayleighQuotient (x := oneVec) hone_ne
  have hnum : oneVec ⬝ᵥ (weightedLaplacian w *ᵥ oneVec) = 0 := by
    simp [oneVec, weightedLaplacian_mulVec_one hw]
  rw [Matrix.rayleighQuotient_def, hnum, zero_div] at hray
  exact hray

/-- Strict positivity `0 < λ₂(L_G)` of the algebraic connectivity of a connected positively
weighted graph on at least two vertices. -/
theorem algebraicConnectivity_pos [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    0 < algebraicConnectivity hw hcard := by
  have hL := isHermitian_weightedLaplacian hw
  have hpsd := posSemidef_weightedLaplacian hw
  have hnonneg : 0 ≤ algebraicConnectivity hw hcard :=
    hpsd.eigenvaluesInc_nonneg ⟨1, by omega⟩
  refine lt_of_le_of_ne hnonneg (Ne.symm fun hzero ↦ ?_)
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let i₁ : Fin (Fintype.card V) := ⟨1, by omega⟩
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let r₀ : V := e i₁.rev
  let r₁ : V := e i₀.rev
  have hr_ne : r₀ ≠ r₁ := by
    intro heq
    have hidx : i₁.rev = i₀.rev := e.injective heq
    have hval := congrArg Fin.val hidx
    simp only [Fin.val_rev, i₁, i₀] at hval
    omega
  have heig₀ : hL.eigenvalues r₀ = 0 := by
    rw [show r₀ = e i₁.rev from rfl, hL.eigenvalues_apply_equivOfCardEq,
      ← hL.eigenvaluesInc_rev_eq_eigenvalues₀, Fin.rev_rev,
      show hL.eigenvaluesInc i₁ = algebraicConnectivity hw hcard from rfl, hzero]
  have heig₁ : hL.eigenvalues r₁ = 0 := by
    rw [show r₁ = e i₀.rev from rfl, hL.eigenvalues_apply_equivOfCardEq,
      ← hL.eigenvaluesInc_rev_eq_eigenvalues₀, Fin.rev_rev,
      eigenvaluesInc_weightedLaplacian_zero hw (by omega)]
  let u₀ : V → ℝ := ⇑(hL.eigenvectorBasis r₀)
  let u₁ : V → ℝ := ⇑(hL.eigenvectorBasis r₁)
  have hu₀_ker : weightedLaplacian w *ᵥ u₀ = 0 := by
    simpa [u₀, heig₀] using hL.mulVec_eigenvectorBasis r₀
  have hu₁_ker : weightedLaplacian w *ᵥ u₁ = 0 := by
    simpa [u₁, heig₁] using hL.mulVec_eigenvectorBasis r₁
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hu₀_const : ∀ i : V, u₀ i = u₀ v₀ := fun i ↦
    (weightedLaplacian_mulVec_eq_zero_iff_const hw hconn u₀).mp hu₀_ker i v₀
  have hu₁_const : ∀ i : V, u₁ i = u₁ v₀ := fun i ↦
    (weightedLaplacian_mulVec_eq_zero_iff_const hw hconn u₁).mp hu₁_ker i v₀
  have horth : (hL.eigenvectorBasis r₀ : EuclideanSpace ℝ V) ⬝ᵥ
      (hL.eigenvectorBasis r₁ : EuclideanSpace ℝ V) = 0 := by
    have hin : inner ℝ (hL.eigenvectorBasis r₀) (hL.eigenvectorBasis r₁) = 0 :=
      hL.eigenvectorBasis.orthonormal.2 hr_ne
    rw [PiLp.inner_apply] at hin
    simpa [dotProduct, mul_comm] using hin
  have hnorm₀ : (hL.eigenvectorBasis r₀ : EuclideanSpace ℝ V) ⬝ᵥ
      (hL.eigenvectorBasis r₀ : EuclideanSpace ℝ V) = 1 := by
    have hin : inner ℝ (hL.eigenvectorBasis r₀) (hL.eigenvectorBasis r₀) = 1 := by
      rw [real_inner_self_eq_norm_sq, hL.eigenvectorBasis.orthonormal.1 r₀, one_pow]
    rw [PiLp.inner_apply] at hin
    simpa [dotProduct, sq] using hin
  have hnorm₁ : (hL.eigenvectorBasis r₁ : EuclideanSpace ℝ V) ⬝ᵥ
      (hL.eigenvectorBasis r₁ : EuclideanSpace ℝ V) = 1 := by
    have hin : inner ℝ (hL.eigenvectorBasis r₁) (hL.eigenvectorBasis r₁) = 1 := by
      rw [real_inner_self_eq_norm_sq, hL.eigenvectorBasis.orthonormal.1 r₁, one_pow]
    rw [PiLp.inner_apply] at hin
    simpa [dotProduct, sq] using hin
  have hdot0 : ∑ i : V, u₀ i * u₁ i = 0 := horth
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hu₀_const i, hu₁_const i]] at hdot0
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hdot0
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hdot0).resolve_left hcard_ne) with h0 | h1
  · have hsum0 : ∑ i : V, u₀ i * u₀ i = 0 := by
      simp [hu₀_const, h0]
    exact zero_ne_one (hsum0.symm.trans hnorm₀)
  · have hsum1 : ∑ i : V, u₁ i * u₁ i = 0 := by
      simp [hu₁_const, h1]
    exact zero_ne_one (hsum1.symm.trans hnorm₁)

end WeightedGraph

/-! ### 2. Kuramoto–Sakaguchi Vector Field and Synchronous States -/

section KuramotoSakaguchi

variable {V : Type*} [Fintype V]

/-- The Kuramoto–Sakaguchi vector field (`\label{eq:ks}`):
`f_i(x) = ω_i - ∑_j w_{ij} (sin(x_i - x_j - φ) + sin φ)`. -/
noncomputable def ksField (w : V → V → ℝ) (ω : V → ℝ) (φ : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  ω i - ∑ j : V, w i j * (Real.sin (x i - x j - φ) + Real.sin φ)

/-- Coordinate evaluation of `ksField`. -/
@[simp]
theorem ksField_apply (w : V → V → ℝ) (ω : V → ℝ) (φ : ℝ) (x : V → ℝ) (i : V) :
    ksField w ω φ x i = ω i - ∑ j : V, w i j * (Real.sin (x i - x j - φ) + Real.sin φ) := rfl

/-- Odd coupling part `f^o_i(x) = -∑_j (w_{ij} cos φ) sin(x_i - x_j)` (`\label{eq:ks_dec}`). -/
noncomputable def ksOddField (w : V → V → ℝ) (φ : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  -∑ j : V, (w i j * Real.cos φ) * Real.sin (x i - x j)

/-- Coordinate evaluation of `ksOddField`. -/
@[simp]
theorem ksOddField_apply (w : V → V → ℝ) (φ : ℝ) (x : V → ℝ) (i : V) :
    ksOddField w φ x i = -∑ j : V, (w i j * Real.cos φ) * Real.sin (x i - x j) := rfl

/-- Even coupling part `f^e_i(x) = -∑_j (w_{ij} sin φ) (1 - cos(x_i - x_j))`
(`\label{eq:ks_dec}`). -/
noncomputable def ksEvenField (w : V → V → ℝ) (φ : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  -∑ j : V, (w i j * Real.sin φ) * (1 - Real.cos (x i - x j))

/-- Coordinate evaluation of `ksEvenField`. -/
@[simp]
theorem ksEvenField_apply (w : V → V → ℝ) (φ : ℝ) (x : V → ℝ) (i : V) :
    ksEvenField w φ x i = -∑ j : V, (w i j * Real.sin φ) * (1 - Real.cos (x i - x j)) := rfl

/-- Decomposition `f_i(x) = ω_i + f^o_i(x) + f^e_i(x)` (`\label{eq:ks_dec}`). -/
theorem ksField_eq_add_odd_even (w : V → V → ℝ) (ω : V → ℝ) (φ : ℝ) (x : V → ℝ) (i : V) :
    ksField w ω φ x i = ω i + ksOddField w φ x i + ksEvenField w φ x i := by
  simp only [ksField, ksOddField, ksEvenField, sub_eq_add_neg, add_assoc]
  congr 1
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show x i + (-x j + -φ) = (x i + -x j) - φ by ring, Real.sin_sub]
  ring

/-- Rotational / consensus shift invariance `f(x + c • 1) = f(x)`. -/
theorem ksField_add_smul_one (w : V → V → ℝ) (ω : V → ℝ) (φ c : ℝ) (x : V → ℝ) :
    ksField w ω φ (x + c • (1 : V → ℝ)) = ksField w ω φ x := by
  ext i
  simp [ksField]

/-- Frequency synchronous state (`\label{eq:sync}`): `f_i(x^s) = ω^s` for all `i`. -/
def IsSynchronousState (w : V → V → ℝ) (ω : V → ℝ) (φ : ℝ) (xs : V → ℝ) (ωs : ℝ) : Prop :=
  ∀ i : V, ksField w ω φ xs i = ωs

/-- A synchronous state evolves linearly along `x(t) = x^s + (t - t₀) ω^s 1` (`\label{eq:sync-t}`).
-/
theorem hasDerivAt_synchronousTrajectory {w : V → V → ℝ} {ω xs : V → ℝ} {φ ωs : ℝ}
    (hsync : IsSynchronousState w ω φ xs ωs) (t₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ xs + (s - t₀) • (ωs • (1 : V → ℝ)))
      (ksField w ω φ (xs + (t - t₀) • (ωs • (1 : V → ℝ)))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ xs + (s - t₀) • (ωs • (1 : V → ℝ)))
      (ωs • (1 : V → ℝ)) t := by
    have hpi := hasFDerivAt_pi.mpr fun i : V ↦ show HasFDerivAt
        (fun s : ℝ ↦ xs i + (s - t₀) * ωs)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ωs) t by
      have hid : HasDerivAt (fun s : ℝ ↦ (s - t₀) * ωs) ωs t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).mul_const ωs
      have hcomp : HasDerivAt (fun s : ℝ ↦ xs i + (s - t₀) * ωs) ωs t :=
        hid.const_add (xs i)
      exact hcomp.hasFDerivAt
    have hderiv : HasDerivAt (fun s : ℝ ↦ fun i : V ↦ xs i + (s - t₀) * ωs)
        ((ContinuousLinearMap.pi fun _ : V ↦
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ωs) 1) t := hpi.hasDerivAt
    have hf_eq : (fun s : ℝ ↦ xs + (s - t₀) • (ωs • (1 : V → ℝ))) =
        (fun s : ℝ ↦ fun i : V ↦ xs i + (s - t₀) * ωs) :=
      funext fun s ↦ funext fun i ↦ by simp
    rw [hf_eq]
    exact hderiv.congr_deriv (funext fun i ↦ by simp)
  have h2 : ksField w ω φ (xs + (t - t₀) • (ωs • (1 : V → ℝ))) = ωs • (1 : V → ℝ) := by
    have hshift : (t - t₀) • (ωs • (1 : V → ℝ)) = ((t - t₀) * ωs) • (1 : V → ℝ) := by
      rw [smul_smul]
    rw [hshift, ksField_add_smul_one]
    ext i
    simpa using hsync i
  rwa [h2]

/-- A synchronous trajectory `x(t) = x^s + (t - t₀) ω^s 1` remains a frequency synchronous state
with synchronous frequency `ω^s` for all `t : ℝ` (`\label{eq:sync-t}`). -/
theorem isSynchronousState_synchronousTrajectory {w : V → V → ℝ} {ω xs : V → ℝ} {φ ωs : ℝ}
    (hsync : IsSynchronousState w ω φ xs ωs) (t₀ t : ℝ) :
    IsSynchronousState w ω φ (xs + (t - t₀) • (ωs • (1 : V → ℝ))) ωs := by
  intro i
  have hshift : (t - t₀) • (ωs • (1 : V → ℝ)) = ((t - t₀) * ωs) • (1 : V → ℝ) := by
    rw [smul_smul]
  rw [hshift, ksField_add_smul_one]
  exact hsync i

end KuramotoSakaguchi

/-! ### 3. Counterclockwise Difference, Winding Cells, and Cohesive Sets -/

section WindingAndCohesive

/-- Counterclockwise difference `d_cc(x₁, x₂) = x₁ - x₂ + 2π k ∈ [-π, π)` (`\label{eq:dcc}`). -/
noncomputable def dcc (x₁ x₂ : ℝ) : ℝ :=
  x₁ - x₂ - 2 * Real.pi * ↑⌊(x₁ - x₂ + Real.pi) / (2 * Real.pi)⌋

/-- `dcc x₁ x₂` always lies in `[-π, π)`. -/
theorem dcc_mem_Ico (x₁ x₂ : ℝ) : dcc x₁ x₂ ∈ Set.Ico (-Real.pi) Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set θ := x₁ - x₂
  set m := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have hm_le : (m : ℝ) ≤ (θ + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hlt_m : (θ + Real.pi) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (m : ℝ) * (2 * Real.pi) ≤ θ + Real.pi := (le_div_iff₀ h2pi).mp hm_le
  have h2 : θ + Real.pi < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt_m
  refine ⟨?_, ?_⟩ <;> dsimp [dcc, θ, m] <;> linarith

/-- Existence of the integer shift `k : ℤ` such that `dcc x₁ x₂ = x₁ - x₂ + 2π k`. -/
theorem exists_int_dcc (x₁ x₂ : ℝ) :
    ∃ k : ℤ, dcc x₁ x₂ = x₁ - x₂ + 2 * Real.pi * (k : ℝ) :=
  ⟨-⌊(x₁ - x₂ + Real.pi) / (2 * Real.pi)⌋, by simp [dcc, sub_eq_add_neg]⟩

/-- Uniqueness of the integer shift placing `x₁ - x₂ + 2π k` in `[-π, π)`. -/
theorem eq_dcc_of_mem_Ico {x₁ x₂ y : ℝ} {k : ℤ}
    (hy : y = x₁ - x₂ + 2 * Real.pi * (k : ℝ)) (hy_mem : y ∈ Set.Ico (-Real.pi) Real.pi) :
    y = dcc x₁ x₂ := by
  obtain ⟨k₀, hk₀⟩ := exists_int_dcc x₁ x₂
  have hmem₀ := dcc_mem_Ico x₁ x₂
  have hdiff : 2 * Real.pi * ((k - k₀ : ℤ) : ℝ) = y - dcc x₁ x₂ := by
    push_cast
    linarith [hy, hk₀]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_lt : ((k - k₀ : ℤ) : ℝ) < 1 := by
    nlinarith [hy_mem.2, hmem₀.1]
  have hk_gt : (-1 : ℝ) < ((k - k₀ : ℤ) : ℝ) := by
    nlinarith [hy_mem.1, hmem₀.2]
  have hk_int_lt : k - k₀ < 1 := by exact_mod_cast hk_lt
  have hk_int_gt : -1 < k - k₀ := by exact_mod_cast hk_gt
  have hkeq : k = k₀ := by omega
  subst hkeq
  linarith [hy, hk₀]

/-- When `|x₁ - x₂| < π`, `dcc x₁ x₂ = x₁ - x₂`. -/
theorem dcc_eq_sub_of_abs_lt {x₁ x₂ : ℝ} (h : |x₁ - x₂| < Real.pi) :
    dcc x₁ x₂ = x₁ - x₂ := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  exact (eq_dcc_of_mem_Ico (k := 0) (by simp) ⟨hlo.le, hhi⟩).symm

/-- `sin (dcc x₁ x₂) = sin (x₁ - x₂)`. -/
@[simp]
theorem sin_dcc (x₁ x₂ : ℝ) : Real.sin (dcc x₁ x₂) = Real.sin (x₁ - x₂) := by
  obtain ⟨k, hk⟩ := exists_int_dcc x₁ x₂
  have harg : dcc x₁ x₂ = (x₁ - x₂) + (k : ℝ) * (2 * Real.pi) := by linarith [hk]
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- `cos (dcc x₁ x₂) = cos (x₁ - x₂)`. -/
@[simp]
theorem cos_dcc (x₁ x₂ : ℝ) : Real.cos (dcc x₁ x₂) = Real.cos (x₁ - x₂) := by
  obtain ⟨k, hk⟩ := exists_int_dcc x₁ x₂
  have harg : dcc x₁ x₂ = (x₁ - x₂) + (k : ℝ) * (2 * Real.pi) := by linarith [hk]
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- `dcc` is invariant under adding integer multiples of `2π` to either argument. -/
theorem dcc_add_two_pi_mul_int (x₁ x₂ : ℝ) (m₁ m₂ : ℤ) :
    dcc (x₁ + 2 * Real.pi * m₁) (x₂ + 2 * Real.pi * m₂) = dcc x₁ x₂ := by
  obtain ⟨k, hk⟩ := exists_int_dcc x₁ x₂
  refine (eq_dcc_of_mem_Ico (k := k - (m₁ - m₂)) ?_ (hk ▸ dcc_mem_Ico x₁ x₂)).symm
  push_cast
  linarith [hk]

/-- `dcc` is invariant under uniform translations `x ↦ x + c`. -/
@[simp]
theorem dcc_add_right (x₁ x₂ c : ℝ) : dcc (x₁ + c) (x₂ + c) = dcc x₁ x₂ := by
  simp [dcc]

/-- Replacing `x i - x j` by `dcc (x i) (x j)` leaves `ksField` invariant. -/
theorem ksField_eq_dcc {V : Type*} [Fintype V] (w : V → V → ℝ) (ω : V → ℝ) (φ : ℝ)
    (x : V → ℝ) (i : V) :
    ksField w ω φ x i = ω i - ∑ j : V, w i j * (Real.sin (dcc (x i) (x j) - φ) + Real.sin φ) := by
  simp only [ksField]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  obtain ⟨k, hk⟩ := exists_int_dcc (x i) (x j)
  have hshift : dcc (x i) (x j) - φ = (x i - x j - φ) + (k : ℝ) * (2 * Real.pi) := by
    linarith [hk]
  rw [hshift, Real.sin_add_int_mul_two_pi]

/-- A closed walk (cycle) `σ = (v_0, v_1, ..., v_ℓ = v_0)` of length `ℓ` in `G`. -/
structure GraphCycle {V : Type*} (G : SimpleGraph V) where
  /-- Number of edges in the cycle. -/
  len : ℕ
  /-- Closed sequence of vertices `Fin (len + 1) → V`. -/
  verts : Fin (len + 1) → V
  /-- Closure condition `v_ℓ = v_0`. -/
  closed : verts (Fin.last len) = verts 0
  /-- Each consecutive step `(v_j, v_{j+1})` is an edge of `G`. -/
  adj_step : ∀ j : Fin len, G.Adj (verts j.castSucc) (verts j.succ)

private lemma sum_fin_sub_eq (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (f j.castSucc - f j.succ) = f 0 - f (Fin.last n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hsub := ih (fun k : Fin (m + 1) ↦ f k.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hsub
    rw [hsub, sub_add_sub_cancel, Fin.succ_last]

/-- Integer winding number `q_σ(x) = (1 / 2π) ∑_{j=1}^ℓ d_cc(x_{i_{j-1}}, x_{i_j}) ∈ ℤ`
(`\label{eq:wn}`). -/
noncomputable def windingNumber {V : Type*} {G : SimpleGraph V} (σ : GraphCycle G)
    (x : V → ℝ) : ℤ :=
  ∑ j : Fin σ.len,
    (-⌊(x (σ.verts j.castSucc) - x (σ.verts j.succ) + Real.pi) / (2 * Real.pi)⌋)

/-- Definitional unfolding of `windingNumber`. -/
theorem windingNumber_def {V : Type*} {G : SimpleGraph V} (σ : GraphCycle G)
    (x : V → ℝ) :
    windingNumber σ x = ∑ j : Fin σ.len,
      (-⌊(x (σ.verts j.castSucc) - x (σ.verts j.succ) + Real.pi) / (2 * Real.pi)⌋) := rfl

/-- Exact identity `2π * q_σ(x) = ∑_{j=1}^ℓ d_cc(x_{i_{j-1}}, x_{i_j})` (`\label{eq:wn}`). -/
theorem two_pi_mul_windingNumber {V : Type*} {G : SimpleGraph V} (σ : GraphCycle G)
    (x : V → ℝ) :
    2 * Real.pi * (windingNumber σ x : ℝ) =
      ∑ j : Fin σ.len, dcc (x (σ.verts j.castSucc)) (x (σ.verts j.succ)) := by
  have htel : ∑ j : Fin σ.len, (x (σ.verts j.castSucc) - x (σ.verts j.succ)) = 0 := by
    rw [sum_fin_sub_eq σ.len (fun k ↦ x (σ.verts k)), σ.closed, sub_self]
  simp only [windingNumber, Int.cast_sum, Int.cast_neg, dcc, Finset.sum_sub_distrib, htel,
    zero_sub, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Winding vector `q_Σ(x) ∈ ι_c → ℤ` associated with a family of cycles `cycFam`
(`\label{eq:wv}`). -/
noncomputable def windingVector {V ι_c : Type*} {G : SimpleGraph V}
    (cycFam : ι_c → GraphCycle G) (x : V → ℝ) (r : ι_c) : ℤ :=
  windingNumber (cycFam r) x

/-- Coordinate evaluation of `windingVector`. -/
@[simp]
theorem windingVector_apply {V ι_c : Type*} {G : SimpleGraph V}
    (cycFam : ι_c → GraphCycle G) (x : V → ℝ) (r : ι_c) :
    windingVector cycFam x r = windingNumber (cycFam r) x := rfl

/-- Winding cell `Ω_Σ(u) = {x ∈ ℝ^V | q_Σ(x) = u}` (`\label{eq:wc}`). -/
def windingCell {V ι_c : Type*} {G : SimpleGraph V}
    (cycFam : ι_c → GraphCycle G) (u : ι_c → ℤ) : Set (V → ℝ) :=
  {x : V → ℝ | windingVector cycFam x = u}

/-- `γ`-cohesive set `Δ_G(γ) = {x ∈ ℝ^V | ∀ i ~ j, |d_cc(x_i, x_j)| ≤ γ}` (`\label{eq:cohes-wc}`).
-/
def cohesiveSet {V : Type*} (G : SimpleGraph V) (γ : ℝ) : Set (V → ℝ) :=
  {x : V → ℝ | ∀ i j : V, G.Adj i j → |dcc (x i) (x j)| ≤ γ}

/-- `γ`-cohesive `u`-winding cell `Γ(u, γ) = Ω_Σ(u) ∩ Δ_G(γ)` (`\label{eq:cohes-wc}`). -/
def cohesiveWindingCell {V ι_c : Type*} {G : SimpleGraph V}
    (cycFam : ι_c → GraphCycle G) (u : ι_c → ℤ) (γ : ℝ) : Set (V → ℝ) :=
  windingCell cycFam u ∩ cohesiveSet G γ

/-- Membership in `cohesiveSet G γ` implies `cos γ ≤ cos (x i - x j)` on every edge
when `γ ≤ π / 2`. -/
theorem cos_le_cos_sub_of_mem_cohesiveSet {V : Type*} {G : SimpleGraph V} {γ : ℝ}
    (hγpi : γ ≤ Real.pi / 2) {x : V → ℝ} (hx : x ∈ cohesiveSet G γ)
    {i j : V} (hadj : G.Adj i j) :
    Real.cos γ ≤ Real.cos (x i - x j) := by
  have hdcc := hx i j hadj
  rw [← cos_dcc, ← Real.cos_abs (dcc (x i) (x j))]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (hγpi.trans (by linarith [Real.pi_pos]))
    hdcc

/-- Membership in `cohesiveSet G γ` implies `|sin (x i - x j)| ≤ sin γ` on every edge
when `γ ≤ π / 2`. -/
theorem abs_sin_sub_le_of_mem_cohesiveSet {V : Type*} {G : SimpleGraph V} {γ : ℝ}
    (hγpi : γ ≤ Real.pi / 2) {x : V → ℝ} (hx : x ∈ cohesiveSet G γ)
    {i j : V} (hadj : G.Adj i j) :
    |Real.sin (x i - x j)| ≤ Real.sin γ := by
  have hdcc := hx i j hadj
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdcc
  rw [← sin_dcc, abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ -γ)
      (hhi.trans hγpi) hlo
    simpa [Real.sin_neg] using h1
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two
      ((by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ -γ).trans hlo) hγpi hhi

end WindingAndCohesive

end Papers.arxiv_2303_10127
