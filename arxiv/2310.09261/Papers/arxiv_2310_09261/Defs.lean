module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Global
   Positioning: the Uniqueness Question and a New Solution Method", arXiv:2310.09261 (v1),
   https://arxiv.org/abs/2310.09261v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.MetricSpace.Infsep
public import PaperLib.Topology.Dimension.GeneralPosition

/-!
# Core Definitions for the Global Positioning Problem and Quadrics with a Focus

This module formalizes the foundational definitions, matrices, solution sets, focus-directrix
quadrics, and degree-at-most-two monomial evaluation matrices from Mireille Boutin and Gregor
Kemper, *Global Positioning: the Uniqueness Question and a New Solution Method*
(`arXiv:2310.09261v1`).

## Main declarations

* `Papers.arxiv_2310_09261.IsBasicSolution`, `IsAbsoluteSolution`, `IsArrivalBound`,
  `IsLinearizedEquiv`: fundamental pseudorange equations `(1.1)`–`(1.4)`.
* `Papers.arxiv_2310_09261.matrixA`, `matrixB`, `leftPseudoinverse`, `fullRankSolution`,
  `vecU`, `scalarAlpha`, `vecV`, `scalarBeta`, `IsQuadraticSolution`, `gpsProcedureOutput`:
  algebraic matrices and solution procedure from Section 1 (`(1.5)`–`(1.12)`, `pGPS`, `Setup`).
* `Papers.arxiv_2310_09261.FocusQuadric`: quadrics in `ℝ^n` satisfying the focus-directrix
  property with non-collinear locus, sheets, eccentricity, semilatus rectum, and the five
  geometric classes from Section 2 (`(2.1)`–`(2.3)`, `taQuadrics`).
* `Papers.arxiv_2310_09261.InLinearGeneralPosition`: linear general position in `ℝ^n` from
  Section 3.
* `Papers.arxiv_2310_09261.signedDistMatrix`, `DegLeTwoMonomial`, `monomialMatrix`,
  `posMonomialMatrix`: signed-distance matrix `(5.1)` and degree-`≤ 2` monomial evaluation
  matrices from Sections 5 and 6.

## Source correspondence

* `unknown_emission.tex`, Section 1 (`sSolution`): , ,
  , , , , ,
  , , , , ,
  , , , .
* `unknown_emission.tex`, Section 2 (`sQuadric`): , ,
  , , .
* `unknown_emission.tex`, Section 3 (`sGeometry`): linear general position before .
* `unknown_emission.tex`, Sections 5–6 (`sAlmost`, `sAllX`): , ,
  , .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_09261

open scoped RealInnerProductSpace Matrix
open Matrix Finset

noncomputable section

/-! ### Section 1: Pseudorange equations, matrices, and solution procedure -/

/-- Exact reception times `t_i = ‖a_i - x‖ + t` for satellite positions `a`, user position `x`,
and emission time (or clock bias) `t`. -/
def setupTimes {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Fin m → ℝ :=
  fun i ↦ ‖a i - x‖ + t

theorem setupTimes_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    setupTimes a x t = fun i ↦ ‖a i - x‖ + t := rfl

@[simp]
theorem setupTimes_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin m) :
    setupTimes a x t i = ‖a i - x‖ + t := rfl

/-- Fundamental global positioning equations `‖a_i - x'‖ = t_i - t'` for all `i`. A candidate
solution is represented as `(t', x')`. -/
def IsBasicSolution {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (sol : ℝ × EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin m, ‖a i - sol.2‖ = tObs i - sol.1

@[simp]
theorem isBasicSolution_iff {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (sol : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsBasicSolution a tObs sol ↔ ∀ i : Fin m, ‖a i - sol.2‖ = tObs i - sol.1 := Iff.rfl

/-- Squared/absolute-value pseudorange equations `‖a_i - x'‖ = |t_i - t'|` for all `i`. -/
def IsAbsoluteSolution {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (sol : ℝ × EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin m, ‖a i - sol.2‖ = |tObs i - sol.1|

@[simp]
theorem isAbsoluteSolution_iff {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (sol : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsAbsoluteSolution a tObs sol ↔ ∀ i : Fin m, ‖a i - sol.2‖ = |tObs i - sol.1| := Iff.rfl

/-- Arrival-time inequalities `t' ≤ t_i` for all `i`. -/
def IsArrivalBound {m : ℕ} (tObs : Fin m → ℝ) (t' : ℝ) : Prop :=
  ∀ i : Fin m, t' ≤ tObs i

@[simp]
theorem isArrivalBound_iff {m : ℕ} (tObs : Fin m → ℝ) (t' : ℝ) :
    IsArrivalBound tObs t' ↔ ∀ i : Fin m, t' ≤ tObs i := Iff.rfl

/-- The `(n + 1) × (n + 1)` Lorentz signature matrix `diag(-1, 1, ..., 1)` used to expand
`‖a_i - x‖^2 - (t_i - t)^2`. -/
def lorentzMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (Fin.cons (-1 : ℝ) (fun _ : Fin n ↦ (1 : ℝ)))

@[simp]
theorem lorentzMatrix_zero_zero (n : ℕ) : lorentzMatrix n 0 0 = -1 := by
  simp [lorentzMatrix]

@[simp]
theorem lorentzMatrix_succ_succ (n : ℕ) (j : Fin n) : lorentzMatrix n j.succ j.succ = 1 := by
  simp [lorentzMatrix]

theorem lorentzMatrix_offDiag {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    lorentzMatrix n i j = 0 := by
  simp [lorentzMatrix, hij]

/-- Spacetime lift `(t', x') ∈ ℝ^{n+1}` placing time in coordinate `0` and spatial coordinates in
`1, ..., n`. -/
def spacetimeVec {n : ℕ} (t' : ℝ) (x' : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.cons t' (fun j : Fin n ↦ x' j)

@[simp]
theorem spacetimeVec_zero {n : ℕ} (t' : ℝ) (x' : EuclideanSpace ℝ (Fin n)) :
    spacetimeVec t' x' 0 = t' := by
  simp [spacetimeVec]

@[simp]
theorem spacetimeVec_succ {n : ℕ} (t' : ℝ) (x' : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    spacetimeVec t' x' j.succ = x' j := by
  simp [spacetimeVec]

/-- Expanded equations `-2 t_i t' + 2 ⟪a_i, x'⟫ - ‖x'‖^2 + (t')^2 = ‖a_i‖^2 - t_i^2`. -/
def IsLinearizedEquiv {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (sol : ℝ × EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin m,
    -2 * tObs i * sol.1 + 2 * ⟪a i, sol.2⟫ - ‖sol.2‖ ^ 2 + sol.1 ^ 2 =
      ‖a i‖ ^ 2 - tObs i ^ 2

@[simp]
theorem isLinearizedEquiv_iff {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (sol : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsLinearizedEquiv a tObs sol ↔
      ∀ i : Fin m,
        -2 * tObs i * sol.1 + 2 * ⟪a i, sol.2⟫ - ‖sol.2‖ ^ 2 + sol.1 ^ 2 =
          ‖a i‖ ^ 2 - tObs i ^ 2 := Iff.rfl

/-- Spatial-geometry matrix `B ∈ ℝ^{m × (n+1)}` with rows `(2 a_i^T, -1)`. -/
def matrixB {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun i : Fin m ↦ Fin.snoc (fun j : Fin n ↦ 2 * a i j) (-1 : ℝ)

theorem matrixB_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    matrixB a = Matrix.of fun i : Fin m ↦ Fin.snoc (fun j : Fin n ↦ 2 * a i j) (-1 : ℝ) := by
  rw [matrixB]

@[simp]
theorem matrixB_apply_castSucc {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin m) (j : Fin n) :
    matrixB a i j.castSucc = 2 * a i j := by
  simp [matrixB]

@[simp]
theorem matrixB_apply_last {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    matrixB a i (Fin.last n) = -1 := by
  simp [matrixB]

/-- Known-data matrix `A ∈ ℝ^{m × (n+2)}` with rows `(-2 t_i, 2 a_i^T, -1)`. -/
def matrixA {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ) :
    Matrix (Fin m) (Fin (n + 2)) ℝ :=
  Matrix.of fun i : Fin m ↦ Fin.cons (-2 * tObs i) (fun k : Fin (n + 1) ↦ matrixB a i k)

theorem matrixA_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ) :
    matrixA a tObs =
      Matrix.of fun i : Fin m ↦ Fin.cons (-2 * tObs i) (fun k : Fin (n + 1) ↦ matrixB a i k) := by
  rw [matrixA]

@[simp]
theorem matrixA_apply_zero {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (i : Fin m) :
    matrixA a tObs i 0 = -2 * tObs i := by
  simp [matrixA]

@[simp]
theorem matrixA_apply_succ {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (i : Fin m) (k : Fin (n + 1)) :
    matrixA a tObs i k.succ = matrixB a i k := by
  simp [matrixA]

@[simp]
theorem matrixA_apply_last {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (i : Fin m) :
    matrixA a tObs i (Fin.last (n + 1)) = -1 := by
  rw [← Fin.succ_last, matrixA_apply_succ, matrixB_apply_last]

/-- Right-hand side vector `(‖a_1‖^2 - t_1^2, ..., ‖a_m‖^2 - t_m^2)^T ∈ ℝ^m` in `(1.6)`. -/
def rhsVec {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ ‖a i‖ ^ 2 - tObs i ^ 2

theorem rhsVec_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ) :
    rhsVec a tObs = fun i ↦ ‖a i‖ ^ 2 - tObs i ^ 2 := rfl

@[simp]
theorem rhsVec_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (i : Fin m) :
    rhsVec a tObs i = ‖a i‖ ^ 2 - tObs i ^ 2 := rfl

/-- Lifted unknown vector `(t', x', ‖x'‖^2 - (t')^2)^T ∈ ℝ^{n+2}` in . -/
def liftedUnknownVec {n : ℕ} (t' : ℝ) (x' : EuclideanSpace ℝ (Fin n)) : Fin (n + 2) → ℝ :=
  Fin.cons t' (Fin.snoc (fun j : Fin n ↦ x' j) (‖x'‖ ^ 2 - t' ^ 2))

@[simp]
theorem liftedUnknownVec_zero {n : ℕ} (t' : ℝ) (x' : EuclideanSpace ℝ (Fin n)) :
    liftedUnknownVec t' x' 0 = t' := by
  simp [liftedUnknownVec]

theorem liftedUnknownVec_succ_castSucc {n : ℕ} (t' : ℝ) (x' : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    liftedUnknownVec t' x' j.castSucc.succ = x' j := by
  simp [liftedUnknownVec]

@[simp]
theorem liftedUnknownVec_last {n : ℕ} (t' : ℝ) (x' : EuclideanSpace ℝ (Fin n)) :
    liftedUnknownVec t' x' (Fin.last (n + 1)) = ‖x'‖ ^ 2 - t' ^ 2 := by
  rw [← Fin.succ_last]
  simp [liftedUnknownVec]

/-- Reduced unknown vector `(x', ‖x'‖^2 - (t')^2)^T ∈ ℝ^{n+1}` in  and
. -/
def reducedUnknownVec {n : ℕ} (t' : ℝ) (x' : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun j : Fin n ↦ x' j) (‖x'‖ ^ 2 - t' ^ 2)

@[simp]
theorem reducedUnknownVec_castSucc {n : ℕ} (t' : ℝ) (x' : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    reducedUnknownVec t' x' j.castSucc = x' j := by
  simp [reducedUnknownVec]

@[simp]
theorem reducedUnknownVec_last {n : ℕ} (t' : ℝ) (x' : EuclideanSpace ℝ (Fin n)) :
    reducedUnknownVec t' x' (Fin.last n) = ‖x'‖ ^ 2 - t' ^ 2 := by
  simp [reducedUnknownVec]

@[simp]
theorem liftedUnknownVec_succ {n : ℕ} (t' : ℝ) (x' : EuclideanSpace ℝ (Fin n))
    (k : Fin (n + 1)) :
    liftedUnknownVec t' x' k.succ = reducedUnknownVec t' x' k := by
  simp [liftedUnknownVec, reducedUnknownVec]

/-- Left Moore–Penrose pseudoinverse `(M^T M)^{-1} M^T` for full-column-rank real matrices, used
for `A^+` and `B^+` in `(1.7)` and `(1.11)`. -/
def leftPseudoinverse {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) : Matrix c r ℝ :=
  (Mᵀ * M)⁻¹ * Mᵀ

theorem leftPseudoinverse_def {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) :
    leftPseudoinverse M = (Mᵀ * M)⁻¹ * Mᵀ := rfl

/-- Projection matrix `[I_{n+1} | 0] ∈ ℝ^{(n+1) × (n+2)}` deleting the last coordinate in
. -/
def deleteLastMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ :=
  Matrix.of fun (i : Fin (n + 1)) (j : Fin (n + 2)) ↦ if i.castSucc = j then 1 else 0

@[simp]
theorem deleteLastMatrix_mulVec {n : ℕ} (w : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    (deleteLastMatrix n).mulVec w i = w i.castSucc := by
  simp [deleteLastMatrix, Matrix.mulVec, dotProduct]

/-- Direct linear solution vector `[I_{n+1} | 0] · A^+ · rhs ∈ ℝ^{n+1}` in . -/
def fullRankSolutionVec {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) : Fin (n + 1) → ℝ :=
  (deleteLastMatrix n * leftPseudoinverse (matrixA a tObs)).mulVec (rhsVec a tObs)

theorem fullRankSolutionVec_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) :
    fullRankSolutionVec a tObs =
      (deleteLastMatrix n * leftPseudoinverse (matrixA a tObs)).mulVec (rhsVec a tObs) := rfl

/-- Direct linear solution `(t, x)` extracted from  when `rank(A) = n + 2`. -/
def fullRankSolution {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (fullRankSolutionVec a tObs 0,
    WithLp.toLp 2 (fun j : Fin n ↦ fullRankSolutionVec a tObs j.succ))

@[simp]
theorem fullRankSolution_fst {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) :
    (fullRankSolution a tObs).1 = fullRankSolutionVec a tObs 0 := rfl

@[simp]
theorem fullRankSolution_snd_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (j : Fin n) :
    (fullRankSolution a tObs).2 j = fullRankSolutionVec a tObs j.succ := rfl

/-- Combined vector `2 B^+ t ∈ ℝ^{n+1}` whose upper `n` entries form `u` and whose last entry is
`2 α`. -/
def uvCombinedVec {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) : Fin (n + 1) → ℝ :=
  (2 : ℝ) • (leftPseudoinverse (matrixB a)).mulVec tObs

theorem uvCombinedVec_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) :
    uvCombinedVec a tObs = (2 : ℝ) • (leftPseudoinverse (matrixB a)).mulVec tObs := rfl

/-- Combined vector `B^+ rhs ∈ ℝ^{n+1}` whose upper `n` entries form `v` and whose last entry is
`β`. -/
def vBetaCombinedVec {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) : Fin (n + 1) → ℝ :=
  (leftPseudoinverse (matrixB a)).mulVec (rhsVec a tObs)

theorem vBetaCombinedVec_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) :
    vBetaCombinedVec a tObs = (leftPseudoinverse (matrixB a)).mulVec (rhsVec a tObs) := rfl

/-- Direction vector `u ∈ ℝ^n` from . -/
def vecU {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ uvCombinedVec a tObs j.castSucc)

@[simp]
theorem vecU_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (j : Fin n) :
    vecU a tObs j = uvCombinedVec a tObs j.castSucc := rfl

/-- Scalar `α ∈ ℝ` from  satisfying `(u, 2 α)^T = 2 B^+ t`. -/
def scalarAlpha {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) : ℝ :=
  uvCombinedVec a tObs (Fin.last n) / 2

theorem two_mul_scalarAlpha {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) :
    2 * scalarAlpha a tObs = uvCombinedVec a tObs (Fin.last n) := by
  simp [scalarAlpha]
  ring

theorem finSnoc_vecU_two_scalarAlpha {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) :
    Fin.snoc (fun j : Fin n ↦ vecU a tObs j) (2 * scalarAlpha a tObs) = uvCombinedVec a tObs := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp [two_mul_scalarAlpha]
  · intro j
    simp

/-- Base vector `v ∈ ℝ^n` from . -/
def vecV {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ vBetaCombinedVec a tObs j.castSucc)

@[simp]
theorem vecV_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (j : Fin n) :
    vecV a tObs j = vBetaCombinedVec a tObs j.castSucc := rfl

/-- Scalar `β ∈ ℝ` from  satisfying `(v, β)^T = B^+ rhs`. -/
def scalarBeta {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) : ℝ :=
  vBetaCombinedVec a tObs (Fin.last n)

theorem scalarBeta_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ) :
    scalarBeta a tObs = vBetaCombinedVec a tObs (Fin.last n) := rfl

theorem finSnoc_vecV_scalarBeta {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) :
    Fin.snoc (fun j : Fin n ↦ vecV a tObs j) (scalarBeta a tObs) = vBetaCombinedVec a tObs := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp [scalarBeta]
  · intro j
    simp

/-- Leading `t^2`-coefficient `‖u‖^2 - 1` of the quadratic equation in . -/
def quadLeadCoeff {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ) : ℝ :=
  ‖vecU a tObs‖ ^ 2 - 1

theorem quadLeadCoeff_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ) :
    quadLeadCoeff a tObs = ‖vecU a tObs‖ ^ 2 - 1 := rfl

/-- Half-linear coefficient `⟪u, v⟫ - α` (so `2 * quadHalfLinearCoeff` multiplies `t`) in
. -/
def quadHalfLinearCoeff {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) : ℝ :=
  ⟪vecU a tObs, vecV a tObs⟫ - scalarAlpha a tObs

theorem quadHalfLinearCoeff_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) :
    quadHalfLinearCoeff a tObs = ⟪vecU a tObs, vecV a tObs⟫ - scalarAlpha a tObs := rfl

/-- Constant term `‖v‖^2 - β` of the quadratic equation in . -/
def quadConstCoeff {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ) : ℝ :=
  ‖vecV a tObs‖ ^ 2 - scalarBeta a tObs

theorem quadConstCoeff_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ) :
    quadConstCoeff a tObs = ‖vecV a tObs‖ ^ 2 - scalarBeta a tObs := rfl

/-- Discriminant `(2(⟪u, v⟫ - α))^2 - 4(‖u‖^2 - 1)(‖v‖^2 - β)` of the quadratic equation in
. -/
def quadDiscriminant {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ) : ℝ :=
  (2 * quadHalfLinearCoeff a tObs) ^ 2 - 4 * quadLeadCoeff a tObs * quadConstCoeff a tObs

theorem quadDiscriminant_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) :
    quadDiscriminant a tObs =
      (2 * quadHalfLinearCoeff a tObs) ^ 2 -
        4 * quadLeadCoeff a tObs * quadConstCoeff a tObs := rfl

/-- Reduced linear-quadratic system `(‖u‖^2 - 1)(t')^2 + 2(⟪u, v⟫ - α)t' + ‖v‖^2 - β = 0` and
`x' = t' u + v`. -/
def IsQuadraticSolution {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (sol : ℝ × EuclideanSpace ℝ (Fin n)) : Prop :=
  quadLeadCoeff a tObs * sol.1 ^ 2 + 2 * quadHalfLinearCoeff a tObs * sol.1 +
      quadConstCoeff a tObs = 0 ∧
    sol.2 = sol.1 • vecU a tObs + vecV a tObs

@[simp]
theorem isQuadraticSolution_iff {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (sol : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsQuadraticSolution a tObs sol ↔
      quadLeadCoeff a tObs * sol.1 ^ 2 + 2 * quadHalfLinearCoeff a tObs * sol.1 +
          quadConstCoeff a tObs = 0 ∧
        sol.2 = sol.1 • vecU a tObs + vecV a tObs := Iff.rfl

/-- Solution set output by the algebraic global positioning procedure. -/
def gpsProcedureOutput {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  if (matrixA a tObs).rank = n + 2 then
    {fullRankSolution a tObs}
  else
    {sol | IsQuadraticSolution a tObs sol ∧ IsArrivalBound tObs sol.1}

theorem gpsProcedureOutput_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) :
    gpsProcedureOutput a tObs =
      if (matrixA a tObs).rank = n + 2 then
        {fullRankSolution a tObs}
      else
        {sol | IsQuadraticSolution a tObs sol ∧ IsArrivalBound tObs sol.1} := rfl

/-- Bancroft's `(n + 1)`-column matrix with rows `(a_i^T, t_i)`. -/
def bancroftMatrix {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) : Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun i : Fin m ↦ Fin.snoc (fun j : Fin n ↦ a i j) (tObs i)

@[simp]
theorem bancroftMatrix_apply_castSucc {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (i : Fin m) (j : Fin n) :
    bancroftMatrix a tObs i j.castSucc = a i j := by
  simp [bancroftMatrix]

@[simp]
theorem bancroftMatrix_apply_last {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (i : Fin m) :
    bancroftMatrix a tObs i (Fin.last n) = tObs i := by
  simp [bancroftMatrix]

/-! ### Affine hyperplanes and linear general position -/

/-- An affine hyperplane in `ℝ^n` is a nonempty affine subspace of dimension `n - 1`
(i.e. `finrank H.direction + 1 = n`). -/
def IsAffineHyperplane {n : ℕ} (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  (H : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧ Module.finrank ℝ H.direction + 1 = n

@[simp]
theorem isAffineHyperplane_iff {n : ℕ} (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
    IsAffineHyperplane H ↔
      (H : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧ Module.finrank ℝ H.direction + 1 = n :=
  Iff.rfl

/-- Points `(p_i)_{i ∈ ι}` in `ℝ^n` are in linear general position if for every `1 ≤ k ≤ n`,
every `(k - 1)`-dimensional affine subspace of `ℝ^n` contains at most `k` of the points
(Section 3, before ). -/
def InLinearGeneralPosition {ι : Type*} {n : ℕ}
    (p : ι → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n →
    ∀ U : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
      (U : Set (EuclideanSpace ℝ (Fin n))).Nonempty →
      Module.finrank ℝ U.direction = k - 1 →
      ∀ S : Finset ι, (∀ i ∈ S, p i ∈ U) → S.card ≤ k

theorem inLinearGeneralPosition_def {ι : Type*} {n : ℕ}
    (p : ι → EuclideanSpace ℝ (Fin n)) :
    InLinearGeneralPosition p ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ U : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
          (U : Set (EuclideanSpace ℝ (Fin n))).Nonempty →
          Module.finrank ℝ U.direction = k - 1 →
          ∀ S : Finset ι, (∀ i ∈ S, p i ∈ U) → S.card ≤ k := Iff.rfl

/-- Equivalence between `InLinearGeneralPosition` and the canonical `PaperLib` carrier
`EuclideanSpace.InGeneralPosition`. -/
theorem inLinearGeneralPosition_iff_inGeneralPosition {ι : Type*} {n : ℕ}
    (p : ι → EuclideanSpace ℝ (Fin n)) :
    InLinearGeneralPosition p ↔ EuclideanSpace.InGeneralPosition p := by
  classical
  rw [inLinearGeneralPosition_def, EuclideanSpace.inGeneralPosition_iff]
  constructor
  · intro hp s hs
    by_cases hs1 : s.card ≤ 1
    · have : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hs1)
      exact affineIndependent_of_subsingleton ℝ (fun i : s ↦ p i.1)
    · have hs2 : 2 ≤ s.card := by omega
      let m := s.card - 1
      have hm1 : 1 ≤ m := by omega
      have hmn : m ≤ n := by omega
      have hcard : Fintype.card s = m + 1 := by
        rw [Fintype.card_coe]
        omega
      by_contra hdep
      have hneq :=
        (affineIndependent_iff_finrank_vectorSpan_eq ℝ (fun i : s ↦ p i.1) hcard).not.mp hdep
      have hle := finrank_vectorSpan_range_le ℝ (fun i : s ↦ p i.1) hcard
      have hlt : Module.finrank ℝ (vectorSpan ℝ (Set.range fun i : s ↦ p i.1)) < m :=
        lt_of_le_of_ne hle hneq
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      let U : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
        affineSpan ℝ (Set.range fun i : s ↦ p i.1)
      have hUne : (U : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
        ⟨p i₀, subset_affineSpan ℝ _ ⟨⟨i₀, hi₀⟩, rfl⟩⟩
      have hUdir : U.direction = vectorSpan ℝ (Set.range fun i : s ↦ p i.1) :=
        direction_affineSpan ℝ _
      let k := Module.finrank ℝ U.direction + 1
      have hk1 : 1 ≤ k := by omega
      have hkn : k ≤ n := by
        dsimp only [k]
        rw [hUdir]
        omega
      have hmem : ∀ i ∈ s, p i ∈ U := fun i hi ↦ subset_affineSpan ℝ _ ⟨⟨i, hi⟩, rfl⟩
      have hle_k := hp k hk1 hkn U hUne (by simp [k]) s hmem
      dsimp only [k] at hle_k
      rw [hUdir] at hle_k
      omega
  · intro hp k hk1 hkn U _ hUdir S hSU
    by_contra hgt
    have hge : k + 1 ≤ S.card := by omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
    have hind : AffineIndependent ℝ (fun i : T ↦ p i.1) := hp T (by omega)
    have hcardT : Fintype.card T = k + 1 := by simpa using hTcard
    have hfinT := hind.finrank_vectorSpan hcardT
    have hle_aff : affineSpan ℝ (Set.range fun i : T ↦ p i.1) ≤ U := by
      refine affineSpan_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hSU i.1 (hTS i.2)
    have hle_dir : vectorSpan ℝ (Set.range fun i : T ↦ p i.1) ≤ U.direction := by
      rw [← direction_affineSpan ℝ (Set.range fun i : T ↦ p i.1)]
      exact AffineSubspace.direction_le hle_aff
    have hle_fin := Submodule.finrank_mono hle_dir
    rw [hfinT, hUdir] at hle_fin
    omega

/-- Combined family `(x, a_1, ..., a_m) : Fin (m + 1) → ℝ^n` placing user position `x` at index `0`
and satellite positions `a_i` at `i.succ`. -/
def tupleWithUser {m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n)) : Fin (m + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.cons x a

@[simp]
theorem tupleWithUser_zero {m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    tupleWithUser x a 0 = x := rfl

@[simp]
theorem tupleWithUser_succ {m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    tupleWithUser x a i.succ = a i := rfl

/-! ### Section 2: Quadrics with a focus -/

/-- Point locus `{P ∈ ℝ^n | ‖P - F‖ = |⟪u, P⟫ - α|}` from . -/
def focusQuadricSet {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {P | ‖P - F‖ = |⟪u, P⟫ - α|}

@[simp]
theorem mem_focusQuadricSet {n : ℕ} {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    P ∈ focusQuadricSet F u α ↔ ‖P - F‖ = |⟪u, P⟫ - α| := Iff.rfl

@[simp]
theorem focusQuadricSet_neg {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    focusQuadricSet F (-u) (-α) = focusQuadricSet F u α := by
  ext P
  simp only [mem_focusQuadricSet, inner_neg_left]
  rw [show -⟪u, P⟫ - -α = -(⟪u, P⟫ - α) by ring, abs_neg]

/-- Positive half-space subset `Q_+ = {P ∈ ℝ^n | ‖P - F‖ = ⟪u, P⟫ - α}`. -/
def posSheet {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {P | ‖P - F‖ = ⟪u, P⟫ - α}

@[simp]
theorem mem_posSheet {n : ℕ} {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    P ∈ posSheet F u α ↔ ‖P - F‖ = ⟪u, P⟫ - α := Iff.rfl

/-- Negative half-space subset `Q_- = {P ∈ ℝ^n | ‖P - F‖ = -(⟪u, P⟫ - α)}`. -/
def negSheet {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {P | ‖P - F‖ = -(⟪u, P⟫ - α)}

@[simp]
theorem mem_negSheet {n : ℕ} {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    P ∈ negSheet F u α ↔ ‖P - F‖ = -(⟪u, P⟫ - α) := Iff.rfl

@[simp]
theorem posSheet_neg {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    posSheet F (-u) (-α) = negSheet F u α := by
  ext P
  simp only [mem_posSheet, mem_negSheet, inner_neg_left]
  constructor <;> intro h <;> linarith

@[simp]
theorem negSheet_neg {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    negSheet F (-u) (-α) = posSheet F u α := by
  ext P
  simp only [mem_posSheet, mem_negSheet, inner_neg_left]
  constructor <;> intro h <;> linarith

theorem focusQuadricSet_eq_union_sheets {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    focusQuadricSet F u α = posSheet F u α ∪ negSheet F u α := by
  ext P
  simp only [mem_focusQuadricSet, Set.mem_union, mem_posSheet, mem_negSheet]
  constructor
  · intro h
    rcases le_or_gt 0 (⟪u, P⟫ - α) with hle | hlt
    · left
      rwa [abs_of_nonneg hle] at h
    · right
      rwa [abs_of_neg hlt] at h
  · rintro (h | h)
    · rw [h, abs_of_nonneg (by linarith [norm_nonneg (P - F)])]
    · have hle : ⟪u, P⟫ - α ≤ 0 := by linarith [norm_nonneg (P - F)]
      rw [h, abs_of_nonpos hle]

/-- Raw focus-directrix triple `(F, u, α)` whose locus contains non-collinear points
(Section 2, ). -/
structure FocusQuadricRep (n : ℕ) where
  /-- Focus `F ∈ ℝ^n`. -/
  focus : EuclideanSpace ℝ (Fin n)
  /-- Normal vector `u ∈ ℝ^n` whose norm `‖u‖` equals the eccentricity `e`. -/
  vec : EuclideanSpace ℝ (Fin n)
  /-- Offset scalar `α ∈ ℝ`. -/
  offset : ℝ
  /-- Non-collinearity requirement from Section 2. -/
  not_collinear : ¬ Collinear ℝ (focusQuadricSet focus vec offset)

/-- Equivalence of raw focus-directrix triples up to simultaneous sign reversal
`(u, α) ↔ (-u, -α)`, which swaps `Q_+` and `Q_-` while preserving the focus, directrix hyperplane,
eccentricity, semilatus rectum, and quadric locus (Section 2). -/
def focusQuadricSetoid (n : ℕ) : Setoid (FocusQuadricRep n) where
  r p q :=
    p.focus = q.focus ∧
      ((p.vec = q.vec ∧ p.offset = q.offset) ∨ (p.vec = -q.vec ∧ p.offset = -q.offset))
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rintro p q ⟨hf, ⟨hv, ho⟩ | ⟨hv, ho⟩⟩
      · exact ⟨hf.symm, Or.inl ⟨hv.symm, ho.symm⟩⟩
      · exact ⟨hf.symm, Or.inr ⟨by simp [hv], by linarith⟩⟩
    · rintro p q r ⟨hf1, ⟨hv1, ho1⟩ | ⟨hv1, ho1⟩⟩ ⟨hf2, ⟨hv2, ho2⟩ | ⟨hv2, ho2⟩⟩
      · exact ⟨hf1.trans hf2, Or.inl ⟨hv1.trans hv2, ho1.trans ho2⟩⟩
      · exact ⟨hf1.trans hf2, Or.inr ⟨hv1.trans hv2, ho1.trans ho2⟩⟩
      · exact ⟨hf1.trans hf2, Or.inr ⟨by simp [hv1, hv2], by linarith⟩⟩
      · exact ⟨hf1.trans hf2, Or.inl ⟨by simp [hv1, hv2], by linarith⟩⟩

/-- A quadric with a focus in `ℝ^n` (Section 2): a focus-directrix quadric modulo the trivial
sheet-orientation sign `(u, α) ↔ (-u, -α)`. -/
def FocusQuadric (n : ℕ) : Type :=
  Quotient (focusQuadricSetoid n)

/-- Construct a `FocusQuadric n` from `F`, `u`, `α`, and proof of non-collinearity. -/
def FocusQuadric.mk {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) : FocusQuadric n :=
  Quotient.mk (focusQuadricSetoid n) ⟨F, u, α, hnc⟩

@[simp]
theorem FocusQuadric.mk_neg {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) :
    FocusQuadric.mk F (-u) (-α) (by simpa using hnc) = FocusQuadric.mk F u α hnc := by
  apply Quotient.sound
  exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem FocusQuadric.mk_eq_mk_iff {n : ℕ} {F₁ u₁ : EuclideanSpace ℝ (Fin n)} {α₁ : ℝ}
    {h₁ : ¬ Collinear ℝ (focusQuadricSet F₁ u₁ α₁)}
    {F₂ u₂ : EuclideanSpace ℝ (Fin n)} {α₂ : ℝ}
    {h₂ : ¬ Collinear ℝ (focusQuadricSet F₂ u₂ α₂)} :
    FocusQuadric.mk F₁ u₁ α₁ h₁ = FocusQuadric.mk F₂ u₂ α₂ h₂ ↔
      F₁ = F₂ ∧ ((u₁ = u₂ ∧ α₁ = α₂) ∨ (u₁ = -u₂ ∧ α₁ = -α₂)) :=
  Quotient.eq

/-- Designated focus `F ∈ ℝ^n` of a `FocusQuadric`. -/
def FocusQuadric.focus {n : ℕ} (Q : FocusQuadric n) : EuclideanSpace ℝ (Fin n) :=
  Quotient.liftOn Q (fun p ↦ p.focus) (fun _ _ h ↦ h.1)

@[simp]
theorem FocusQuadric.focus_mk {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) :
    (FocusQuadric.mk F u α hnc).focus = F := rfl

/-- Underlying point set `Q ⊆ ℝ^n` of a `FocusQuadric`. -/
def FocusQuadric.pointSet {n : ℕ} (Q : FocusQuadric n) : Set (EuclideanSpace ℝ (Fin n)) :=
  Quotient.liftOn Q (fun p ↦ focusQuadricSet p.focus p.vec p.offset) <| by
    rintro p q ⟨hf, ⟨hv, ho⟩ | ⟨hv, ho⟩⟩
    · simp [hf, hv, ho]
    · simp [hf, hv, ho]

@[simp]
theorem FocusQuadric.pointSet_mk {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) :
    (FocusQuadric.mk F u α hnc).pointSet = focusQuadricSet F u α := rfl

theorem FocusQuadric.not_collinear {n : ℕ} (Q : FocusQuadric n) :
    ¬ Collinear ℝ Q.pointSet :=
  Quotient.inductionOn Q fun p ↦ p.not_collinear

/-- Eccentricity `e = ‖u‖ ≥ 0` of a `FocusQuadric` (Section 2). -/
def FocusQuadric.eccentricity {n : ℕ} (Q : FocusQuadric n) : ℝ :=
  Quotient.liftOn Q (fun p ↦ ‖p.vec‖) <| by
    rintro p q ⟨_, ⟨hv, _⟩ | ⟨hv, _⟩⟩ <;> simp [hv]

@[simp]
theorem FocusQuadric.eccentricity_mk {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) :
    (FocusQuadric.mk F u α hnc).eccentricity = ‖u‖ := rfl

theorem FocusQuadric.eccentricity_nonneg {n : ℕ} (Q : FocusQuadric n) :
    0 ≤ Q.eccentricity :=
  Quotient.inductionOn Q fun p ↦ norm_nonneg p.vec

/-- Semilatus rectum `|l| = |⟪u, F⟫ - α|` of a `FocusQuadric`. -/
def FocusQuadric.semilatusRectum {n : ℕ} (Q : FocusQuadric n) : ℝ :=
  Quotient.liftOn Q (fun p ↦ |⟪p.vec, p.focus⟫ - p.offset|) <| by
    rintro p q ⟨hf, ⟨hv, ho⟩ | ⟨hv, ho⟩⟩
    · simp [hf, hv, ho]
    · simp only [hf, hv, ho, inner_neg_left]
      rw [show -⟪q.vec, q.focus⟫ - -q.offset = -(⟪q.vec, q.focus⟫ - q.offset) by ring, abs_neg]

@[simp]
theorem FocusQuadric.semilatusRectum_mk {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) :
    (FocusQuadric.mk F u α hnc).semilatusRectum = |⟪u, F⟫ - α| := rfl

theorem FocusQuadric.semilatusRectum_nonneg {n : ℕ} (Q : FocusQuadric n) :
    0 ≤ Q.semilatusRectum :=
  Quotient.inductionOn Q fun _ ↦ abs_nonneg _

/-- A nonempty subset `S ⊆ ℝ^n` is a sheet of `Q` if `S = Q_+` or `S = Q_-`. -/
def FocusQuadric.IsSheet {n : ℕ} (Q : FocusQuadric n)
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Quotient.liftOn Q
    (fun p ↦ S.Nonempty ∧ (S = posSheet p.focus p.vec p.offset ∨
      S = negSheet p.focus p.vec p.offset)) <| by
    rintro p q ⟨hf, ⟨hv, ho⟩ | ⟨hv, ho⟩⟩
    · simp [hf, hv, ho]
    · simp [hf, hv, ho, Or.comm]

@[simp]
theorem FocusQuadric.isSheet_mk {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) (S : Set (EuclideanSpace ℝ (Fin n))) :
    (FocusQuadric.mk F u α hnc).IsSheet S ↔
      S.Nonempty ∧ (S = posSheet F u α ∨ S = negSheet F u α) := Iff.rfl

/-- Sphere (`e = 0, |l| > 0`, Case 1 of ). -/
def FocusQuadric.IsSphere {n : ℕ} (Q : FocusQuadric n) : Prop :=
  Q.eccentricity = 0 ∧ 0 < Q.semilatusRectum

@[simp]
theorem FocusQuadric.isSphere_iff {n : ℕ} (Q : FocusQuadric n) :
    Q.IsSphere ↔ Q.eccentricity = 0 ∧ 0 < Q.semilatusRectum := Iff.rfl

/-- Prolate spheroid (`0 < e < 1, |l| > 0`, Case 1 of ). -/
def FocusQuadric.IsProlateSpheroid {n : ℕ} (Q : FocusQuadric n) : Prop :=
  0 < Q.eccentricity ∧ Q.eccentricity < 1 ∧ 0 < Q.semilatusRectum

@[simp]
theorem FocusQuadric.isProlateSpheroid_iff {n : ℕ} (Q : FocusQuadric n) :
    Q.IsProlateSpheroid ↔ 0 < Q.eccentricity ∧ Q.eccentricity < 1 ∧ 0 < Q.semilatusRectum :=
  Iff.rfl

/-- Hyperboloid of revolution of two sheets (`e > 1, |l| > 0`, Case 2 of ). -/
def FocusQuadric.IsHyperboloidOfRevolution {n : ℕ} (Q : FocusQuadric n) : Prop :=
  1 < Q.eccentricity ∧ 0 < Q.semilatusRectum

@[simp]
theorem FocusQuadric.isHyperboloidOfRevolution_iff {n : ℕ} (Q : FocusQuadric n) :
    Q.IsHyperboloidOfRevolution ↔ 1 < Q.eccentricity ∧ 0 < Q.semilatusRectum := Iff.rfl

/-- Cone of revolution (`e > 1, |l| = 0`, Case 3 of ). -/
def FocusQuadric.IsConeOfRevolution {n : ℕ} (Q : FocusQuadric n) : Prop :=
  1 < Q.eccentricity ∧ Q.semilatusRectum = 0

@[simp]
theorem FocusQuadric.isConeOfRevolution_iff {n : ℕ} (Q : FocusQuadric n) :
    Q.IsConeOfRevolution ↔ 1 < Q.eccentricity ∧ Q.semilatusRectum = 0 := Iff.rfl

/-- Paraboloid of revolution (`e = 1, |l| > 0`, Case 4 of ). -/
def FocusQuadric.IsParaboloidOfRevolution {n : ℕ} (Q : FocusQuadric n) : Prop :=
  Q.eccentricity = 1 ∧ 0 < Q.semilatusRectum

@[simp]
theorem FocusQuadric.isParaboloidOfRevolution_iff {n : ℕ} (Q : FocusQuadric n) :
    Q.IsParaboloidOfRevolution ↔ Q.eccentricity = 1 ∧ 0 < Q.semilatusRectum := Iff.rfl

/-- Point `F' ∈ ℝ^n` is a focus of the point set `Qset` if `Qset` arises from a focus-directrix
quadric with focus `F'`. -/
def IsFocusOfQuadricSet {n : ℕ} (Qset : Set (EuclideanSpace ℝ (Fin n)))
    (F' : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ Q' : FocusQuadric n, Q'.pointSet = Qset ∧ Q'.focus = F'

@[simp]
theorem isFocusOfQuadricSet_iff {n : ℕ} (Qset : Set (EuclideanSpace ℝ (Fin n)))
    (F' : EuclideanSpace ℝ (Fin n)) :
    IsFocusOfQuadricSet Qset F' ↔ ∃ Q' : FocusQuadric n, Q'.pointSet = Qset ∧ Q'.focus = F' :=
  Iff.rfl

/-- Euclidean distance `inf {dist p q | p ∈ S₁, q ∈ S₂}` between two nonempty point sets in
`ℝ^n` (used for the distance between the two sheets of a hyperboloid in ). -/
def setDistance {n : ℕ} (S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf (Set.image2 dist S₁ S₂)

theorem setDistance_def {n : ℕ} (S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))) :
    setDistance S₁ S₂ = sInf (Set.image2 dist S₁ S₂) := rfl

/-! ### Sections 5 and 6: Polynomial evaluation, signed distances, and monomial matrices -/

/-- Evaluate a multivariate polynomial `f ∈ ℝ[X_0, ..., X_{n-1}]` at `x ∈ ℝ^n`. -/
def evalPoint {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (f : MvPolynomial (Fin n) ℝ) : ℝ :=
  MvPolynomial.eval (fun j : Fin n ↦ x j) f

theorem evalPoint_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (f : MvPolynomial (Fin n) ℝ) :
    evalPoint x f = MvPolynomial.eval (fun j : Fin n ↦ x j) f := rfl

@[simp]
theorem evalPoint_X {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    evalPoint x (MvPolynomial.X j) = x j := by
  simp [evalPoint]

@[simp]
theorem evalPoint_C {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    evalPoint x (MvPolynomial.C c) = c := by
  simp [evalPoint]

/-- Evaluate a configuration polynomial `f ∈ ℝ[A_{i,j}]` in `m n` variables at satellite positions
`a : Fin m → ℝ^n`. -/
def evalConfig {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (f : MvPolynomial (Fin m × Fin n) ℝ) : ℝ :=
  MvPolynomial.eval (fun p : Fin m × Fin n ↦ a p.1 p.2) f

theorem evalConfig_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (f : MvPolynomial (Fin m × Fin n) ℝ) :
    evalConfig a f = MvPolynomial.eval (fun p : Fin m × Fin n ↦ a p.1 p.2) f := rfl

@[simp]
theorem evalConfig_X {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (p : Fin m × Fin n) :
    evalConfig a (MvPolynomial.X p) = a p.1 p.2 := by
  simp [evalConfig]

@[simp]
theorem evalConfig_C {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    evalConfig a (MvPolynomial.C c) = c := by
  simp [evalConfig]

/-- `(n + 2) × (n + 2)` signed-distance matrix with rows `(ε_i ‖a_i - x‖, a_i^T, 1)` from
Proposition 5.2. -/
def signedDistMatrix {n : ℕ} (a : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (ε : Fin (n + 2) → ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i : Fin (n + 2) ↦
    Fin.cons (ε i * ‖a i - x‖) (Fin.snoc (fun j : Fin n ↦ a i j) (1 : ℝ))

@[simp]
theorem signedDistMatrix_apply_zero {n : ℕ} (a : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (ε : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    signedDistMatrix a x ε i 0 = ε i * ‖a i - x‖ := by
  simp [signedDistMatrix]

@[simp]
theorem signedDistMatrix_apply_succ_castSucc {n : ℕ}
    (a : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (ε : Fin (n + 2) → ℝ) (i : Fin (n + 2)) (j : Fin n) :
    signedDistMatrix a x ε i j.castSucc.succ = a i j := by
  simp [signedDistMatrix]

@[simp]
theorem signedDistMatrix_apply_last {n : ℕ} (a : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (ε : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    signedDistMatrix a x ε i (Fin.last (n + 1)) = 1 := by
  rw [← Fin.succ_last]
  simp [signedDistMatrix]

/-- Exponent tuples `(e_0, ..., e_{n-1}) ∈ {0, 1, 2}^n` with total degree `∑_j e_j ≤ 2`,
indexing all monomials of degree `≤ 2` in `n` variables. -/
abbrev DegLeTwoMonomial (n : ℕ) : Type :=
  {e : Fin n → Fin 3 // (∑ j : Fin n, (e j : ℕ)) ≤ 2}

/-- Exponent tuples with `1 ≤ ∑_j e_j ≤ 2`, indexing all monomials of degree `1` or `2` in `n`
variables (`M^+` in the proof of ). -/
abbrev PosDegLeTwoMonomial (n : ℕ) : Type :=
  {e : Fin n → Fin 3 // 1 ≤ (∑ j : Fin n, (e j : ℕ)) ∧ (∑ j : Fin n, (e j : ℕ)) ≤ 2}

/-- Evaluate the degree-`≤ 2` monomial `∏_j x_j^{e_j}` at `x ∈ ℝ^n`. -/
def evalDegLeTwoMonomial {n : ℕ} (e : DegLeTwoMonomial n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ j : Fin n, (x j) ^ (e.1 j : ℕ)

theorem evalDegLeTwoMonomial_def {n : ℕ} (e : DegLeTwoMonomial n)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalDegLeTwoMonomial e x = ∏ j : Fin n, (x j) ^ (e.1 j : ℕ) := rfl

/-- Monomial evaluation matrix `M(a_1, ..., a_m)` evaluating all monomials of degree `≤ 2` in `n`
variables at `a_1, ..., a_m`. -/
def monomialEvalMatrix {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (DegLeTwoMonomial n) ℝ :=
  Matrix.of fun (i : Fin m) (e : DegLeTwoMonomial n) ↦ evalDegLeTwoMonomial e (a i)

@[simp]
theorem monomialEvalMatrix_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin m) (e : DegLeTwoMonomial n) :
    monomialEvalMatrix a i e = evalDegLeTwoMonomial e (a i) := rfl

/-- Positive-degree monomial evaluation matrix `M^+(b_1, ..., b_m)` evaluating all monomials of
degree `1` or `2` in `n` variables at `b_1, ..., b_m` (Claim in ). -/
def posMonomialEvalMatrix {m n : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (PosDegLeTwoMonomial n) ℝ :=
  Matrix.of fun (i : Fin m) (e : PosDegLeTwoMonomial n) ↦
    ∏ j : Fin n, (b i j) ^ (e.1 j : ℕ)

@[simp]
theorem posMonomialEvalMatrix_apply {m n : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin m) (e : PosDegLeTwoMonomial n) :
    posMonomialEvalMatrix b i e = ∏ j : Fin n, (b i j) ^ (e.1 j : ℕ) := rfl

/-- General algebraic quadric in `ℝ^n`: the zero locus `{y ∈ ℝ^n | evalPoint y q = 0}` of a
polynomial `q ∈ ℝ[y_1, ..., y_n]` of total degree `2` (used in ). -/
def IsAlgebraicQuadric {n : ℕ} (Qset : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree = 2 ∧ Qset = {y | evalPoint y q = 0}

@[simp]
theorem isAlgebraicQuadric_iff {n : ℕ} (Qset : Set (EuclideanSpace ℝ (Fin n))) :
    IsAlgebraicQuadric Qset ↔
      ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree = 2 ∧ Qset = {y | evalPoint y q = 0} :=
  Iff.rfl

/-- Point set `Qset ⊆ ℝ^n` is a hyperboloid of revolution with a focus (used in ). -/
def IsHyperboloidWithFocusSet {n : ℕ} (Qset : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ Q : FocusQuadric n, Q.IsHyperboloidOfRevolution ∧ Q.pointSet = Qset

@[simp]
theorem isHyperboloidWithFocusSet_iff {n : ℕ} (Qset : Set (EuclideanSpace ℝ (Fin n))) :
    IsHyperboloidWithFocusSet Qset ↔
      ∃ Q : FocusQuadric n, Q.IsHyperboloidOfRevolution ∧ Q.pointSet = Qset := Iff.rfl

end

end Papers.arxiv_2310_09261
