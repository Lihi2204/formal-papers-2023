module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Randal E. Bryant, "Proof
   Generation for CDCL Solvers Using Gauss-Jordan Elimination", arXiv:2304.04292,
   https://arxiv.org/abs/2304.04292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.GaussJordan
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2304_04292.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Basic

/-!
# Shadow Matrix Origin Tracking and Gauss–Jordan Elimination over `𝔽₂`

This module formalizes the binary parity matrix, shadow matrix origin tracking, Gauss–Jordan
elimination completeness, and worked 3×3 example from Sections 1 and 2.3 of Mate Soos and
Randal E. Bryant, *Proof Generation for CDCL Solvers Using Gauss-Jordan Elimination*
(`arXiv:2304.04292`, `main.tex`, lines 178–181 and 497–565).

## Main definitions

- `Papers.arxiv_2304_04292.parityEquationOfRow` and
  `Papers.arxiv_2304_04292.rowOfParityEquation`: equivalence between rows of an augmented binary
  parity matrix over `ZMod 2` and `Cslib.Logic.PL.ParityEquation (Fin n)`.
- `Papers.arxiv_2304_04292.ShadowedMatrix`: paired augmented parity matrix `parity` and
  `n × n` binary shadow matrix `shadow`.
- `Papers.arxiv_2304_04292.RowOp`, `Papers.arxiv_2304_04292.applyRowOp`,
  `Papers.arxiv_2304_04292.applyRowOps`: mirrored row swap and row sum operations.
- `Papers.arxiv_2304_04292.originSet`: subset of initial constraint indices recorded by a row of
  the shadow matrix.
- `Papers.arxiv_2304_04292.shadowedReduceVars`: Gauss–Jordan elimination on the variable columns
  mirroring `Matrix.GaussJordan.reduceUpTo` from `CslibFrontier`.
- `Papers.arxiv_2304_04292.exampleM0`, `exampleS0`, `exampleM1`, `exampleS1`: the Section 2.3
  worked example (`main.tex:518-564`).

## Main results

- `Papers.arxiv_2304_04292.shadow_invariant_applyRowOps`: after any sequence of mirrored row
  swaps and row sums from `(M₀, I)`, `parity = shadow * M₀`.
- `Papers.arxiv_2304_04292.parityEquation_row_eq_subsetParitySum`: every row of `parity` equals
  the subset parity sum `Σ(originSet shadow i)` of the initial parity constraints.
- `Papers.arxiv_2304_04292.matrixSatisfiedBy_applyRowOps_iff`: valid mirrored row operations
  preserve the solution set of the parity system.
- `Papers.arxiv_2304_04292.unsat_iff_exists_infeasible_row_reduceVars`: an augmented parity
  matrix over `ZMod 2` is unsatisfiable if and only if Gauss–Jordan elimination yields an
  infeasible row `0 = 1`, whose shadow row explicitly certifies `Σ(S) = (0 = 1)`.
- `Papers.arxiv_2304_04292.example_applyRowOps_eq`, `example_row1_reconstruct`,
  `example_row2_reconstruct`, and `example_row0_ne_sum12`: verification of the Section 2.3 example.
-/

public section

namespace Papers.arxiv_2304_04292

open Finset
open Cslib (parityOn)
open Cslib.Logic.PL (ParityEquation)

/-! ### Conversion Between `Bool` and `ZMod 2` -/

section BoolZMod2

/-- Embed a Boolean into `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Project `ZMod 2` to `Bool` (`1 ↦ true`, `0 ↦ false`). -/
def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl
@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl
@[simp] theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by decide
@[simp] theorem zmod2ToBool_one : zmod2ToBool 1 = true := by decide

@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

@[simp] theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> rfl

theorem zmod2ToBool_add (x y : ZMod 2) :
    zmod2ToBool (x + y) = (zmod2ToBool x ^^ zmod2ToBool y) := by
  fin_cases x <;> fin_cases y <;> rfl

theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

/-- `boolToZMod2` carries `Cslib.parityOn` to a finite sum in `ZMod 2`. -/
theorem boolToZMod2_parityOn {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    boolToZMod2 (parityOn s f) = ∑ i ∈ s, boolToZMod2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Cslib.parityOn_empty]
  | @insert a s ha ih =>
    rw [Cslib.parityOn_insert ha, boolToZMod2_xor, ih, Finset.sum_insert ha]

/-- `zmod2ToBool` carries a finite sum in `ZMod 2` to `Cslib.parityOn`. -/
theorem zmod2ToBool_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmod2ToBool (∑ i ∈ s, f i) = parityOn s fun i => zmod2ToBool (f i) := by
  have h : boolToZMod2 (parityOn s fun i => zmod2ToBool (f i)) = ∑ i ∈ s, f i := by
    rw [boolToZMod2_parityOn]
    exact Finset.sum_congr rfl fun i _ => boolToZMod2_zmod2ToBool (f i)
  rw [← h, zmod2ToBool_boolToZMod2]

end BoolZMod2

/-! ### Augmented Binary Parity Matrices -/

section AugmentedMatrix

/-- Interpret a row `r : Fin (n + 1) → ZMod 2` (coefficients on `Fin n` plus phase column
`Fin.last n`) as a `ParityEquation (Fin n)` (`main.tex:518-528`). -/
def parityEquationOfRow {n : ℕ} (r : Fin (n + 1) → ZMod 2) : ParityEquation (Fin n) :=
  ⟨univ.filter fun j : Fin n => r j.castSucc = 1, zmod2ToBool (r (Fin.last n))⟩

/-- Encode a `ParityEquation (Fin n)` as a row `Fin (n + 1) → ZMod 2`. -/
def rowOfParityEquation {n : ℕ} (P : ParityEquation (Fin n)) : Fin (n + 1) → ZMod 2 :=
  Fin.lastCases (boolToZMod2 P.rhs) fun j => if j ∈ P.vars then 1 else 0

theorem mem_parityEquationOfRow_vars_iff {n : ℕ} (r : Fin (n + 1) → ZMod 2) (j : Fin n) :
    j ∈ (parityEquationOfRow r).vars ↔ r j.castSucc = 1 := by
  simp [parityEquationOfRow]

@[simp] theorem parityEquationOfRow_rhs {n : ℕ} (r : Fin (n + 1) → ZMod 2) :
    (parityEquationOfRow r).rhs = zmod2ToBool (r (Fin.last n)) := by
  rfl

@[simp] theorem parityEquationOfRow_rowOfParityEquation {n : ℕ} (P : ParityEquation (Fin n)) :
    parityEquationOfRow (rowOfParityEquation P) = P := by
  refine parityEquation_ext ?_ ?_
  · ext j
    simp [parityEquationOfRow, rowOfParityEquation]
  · simp [parityEquationOfRow, rowOfParityEquation]

@[simp] theorem rowOfParityEquation_parityEquationOfRow {n : ℕ} (r : Fin (n + 1) → ZMod 2) :
    rowOfParityEquation (parityEquationOfRow r) = r := by
  funext l
  induction l using Fin.lastCases with
  | last =>
    simp [rowOfParityEquation, parityEquationOfRow]
  | cast j =>
    simp only [rowOfParityEquation, Fin.lastCases_castSucc, parityEquationOfRow, mem_filter,
      mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (r j.castSucc) with h0 | h1
    · simp [h0]
    · simp [h1]

/-- The zero row represents the trivial parity constraint `0 = 0`. -/
@[simp] theorem parityEquationOfRow_zero (n : ℕ) :
    parityEquationOfRow (0 : Fin (n + 1) → ZMod 2) = emptyParity (Fin n) := by
  refine parityEquation_ext ?_ ?_
  · ext j
    simp [parityEquationOfRow]
  · simp [parityEquationOfRow]

/-- Row addition over `ZMod 2` corresponds exactly to `paritySum` (`main.tex:508-510`). -/
theorem parityEquationOfRow_add {n : ℕ} (r₁ r₂ : Fin (n + 1) → ZMod 2) :
    parityEquationOfRow (r₁ + r₂) =
      paritySum (parityEquationOfRow r₁) (parityEquationOfRow r₂) := by
  refine parityEquation_ext ?_ ?_
  · ext j
    simp only [mem_parityEquationOfRow_vars_iff, paritySum_vars, Finset.mem_symmDiff, Pi.add_apply]
    rcases zmod2_eq_zero_or_one (r₁ j.castSucc) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (r₂ j.castSucc) with h2 | h2 <;>
      simp [h1, h2]
  · simp [parityEquationOfRow_rhs, zmod2ToBool_add]

/-- A finite sum of rows over `S` represents the subset parity sum `Σ(S)`. -/
theorem parityEquationOfRow_sum {ι : Type*} {n : ℕ} (S : Finset ι)
    (f : ι → Fin (n + 1) → ZMod 2) :
    parityEquationOfRow (∑ i ∈ S, f i) =
      subsetParitySum (fun i => parityEquationOfRow (f i)) S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, parityEquationOfRow_add, ih, subsetParitySum_insert _ ha]

/-- The subset of initial constraint indices marked with `1` in row `i` of shadow matrix `S`
(`main.tex:510-514`). -/
def originSet {m : Type*} [Fintype m] (S : Matrix m m (ZMod 2)) (i : m) : Finset m :=
  univ.filter fun j => S i j = 1

theorem mem_originSet_iff {m : Type*} [Fintype m] (S : Matrix m m (ZMod 2)) (i j : m) :
    j ∈ originSet S i ↔ S i j = 1 := by
  simp [originSet]

/-- Row `i` of `S * M₀` represents the subset parity sum `Σ(originSet S i)` of the rows of
`M₀`. -/
theorem parityEquationOfRow_mul {m : Type*} [Fintype m] {n : ℕ}
    (S : Matrix m m (ZMod 2)) (M₀ : Matrix m (Fin (n + 1)) (ZMod 2)) (i : m) :
    parityEquationOfRow (fun l => (S * M₀) i l) =
      subsetParitySum (fun j => parityEquationOfRow (fun l => M₀ j l)) (originSet S i) := by
  have hrow : (fun l => (S * M₀) i l) = ∑ j ∈ originSet S i, (fun l => M₀ j l) := by
    funext l
    rw [Matrix.mul_apply, Finset.sum_apply, originSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases zmod2_eq_zero_or_one (S i j) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hrow, parityEquationOfRow_sum]

/-- Semantic satisfaction of a row as a linear equation over `ZMod 2` (`main.tex:178-181`). -/
theorem satisfiesParity_parityEquationOfRow_iff {n : ℕ} (r : Fin (n + 1) → ZMod 2)
    (σ : Fin n → Bool) :
    satisfiesParity (parityEquationOfRow r) σ ↔
      ∑ j : Fin n, r j.castSucc * boolToZMod2 (σ j) = r (Fin.last n) := by
  rw [satisfiesParity_iff, parityEquationOfRow_rhs]
  have hsum :
      boolToZMod2 (parityOn (parityEquationOfRow r).vars σ) =
        ∑ j : Fin n, r j.castSucc * boolToZMod2 (σ j) := by
    rw [boolToZMod2_parityOn, parityEquationOfRow, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases zmod2_eq_zero_or_one (r j.castSucc) with h0 | h1
    · simp [h0]
    · simp [h1]
  constructor
  · intro h
    rw [← hsum, h, boolToZMod2_zmod2ToBool]
  · intro h
    rw [← h, ← hsum, zmod2ToBool_boolToZMod2]

/-- An assignment `σ : Fin n → Bool` satisfies an augmented parity matrix `M` when it satisfies
every row of `M`. -/
def MatrixSatisfiedBy {m : Type*} {n : ℕ} (M : Matrix m (Fin (n + 1)) (ZMod 2))
    (σ : Fin n → Bool) : Prop :=
  ∀ i : m, satisfiesParity (parityEquationOfRow (M i)) σ

theorem matrixSatisfiedBy_iff {m : Type*} {n : ℕ} (M : Matrix m (Fin (n + 1)) (ZMod 2))
    (σ : Fin n → Bool) :
    MatrixSatisfiedBy M σ ↔
      ∀ i : m, ∑ j : Fin n, M i j.castSucc * boolToZMod2 (σ j) = M i (Fin.last n) := by
  simp only [MatrixSatisfiedBy, satisfiesParity_parityEquationOfRow_iff]

/-- Left multiplication by any matrix `S` preserves satisfaction of a parity matrix. -/
theorem matrixSatisfiedBy_mul {m : Type*} [Fintype m] {n : ℕ}
    (S : Matrix m m (ZMod 2)) (M : Matrix m (Fin (n + 1)) (ZMod 2)) {σ : Fin n → Bool}
    (hσ : MatrixSatisfiedBy M σ) : MatrixSatisfiedBy (S * M) σ := by
  intro i
  rw [parityEquationOfRow_mul]
  exact satisfiesParity_subsetParitySum fun j _ => hσ j

/-- Left multiplication by an invertible matrix over `ZMod 2` preserves the exact solution set. -/
theorem matrixSatisfiedBy_mul_iff_of_left_inv {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    {S T : Matrix m m (ZMod 2)} (hTS : T * S = 1) (M : Matrix m (Fin (n + 1)) (ZMod 2))
    (σ : Fin n → Bool) : MatrixSatisfiedBy (S * M) σ ↔ MatrixSatisfiedBy M σ := by
  constructor
  · intro h
    have h' := matrixSatisfiedBy_mul T (S * M) h
    rwa [← Matrix.mul_assoc, hTS, Matrix.one_mul] at h'
  · exact matrixSatisfiedBy_mul S M

end AugmentedMatrix

/-! ### Shadow Matrix State and Mirrored Elementary Row Operations -/

section ShadowMatrixOps

/-- A paired parity matrix and binary shadow matrix (`main.tex:502-516`). -/
@[ext]
structure ShadowedMatrix (m : Type*) (n : ℕ) where
  /-- The current augmented parity matrix over `ZMod 2`. -/
  parity : Matrix m (Fin (n + 1)) (ZMod 2)
  /-- The `m × m` binary shadow matrix tracking initial constraint origins. -/
  shadow : Matrix m m (ZMod 2)

/-- Initialize the shadowed parity matrix with `parity = M₀` and `shadow = I` (`main.tex:504-505`).
-/
def ShadowedMatrix.init {m : Type*} [DecidableEq m] {n : ℕ}
    (M₀ : Matrix m (Fin (n + 1)) (ZMod 2)) : ShadowedMatrix m n :=
  ⟨M₀, 1⟩

@[simp] theorem ShadowedMatrix.init_parity {m : Type*} [DecidableEq m] {n : ℕ}
    (M₀ : Matrix m (Fin (n + 1)) (ZMod 2)) : (ShadowedMatrix.init M₀).parity = M₀ := by rfl

@[simp] theorem ShadowedMatrix.init_shadow {m : Type*} [DecidableEq m] {n : ℕ}
    (M₀ : Matrix m (Fin (n + 1)) (ZMod 2)) : (ShadowedMatrix.init M₀).shadow = 1 := by rfl

/-- Elementary row operations mirrored on both the parity matrix and the shadow matrix
(`main.tex:507-510`). -/
inductive RowOp (m : Type*) where
  /-- Swap rows `i` and `j`. -/
  | swap (i j : m)
  /-- Replace row `dst` with the mod-2 sum of row `dst` and row `src`. -/
  | addRow (dst src : m)

/-- A row operation is valid (invertible) when a row sum uses two distinct rows (`dst ≠ src`). -/
def RowOp.IsValid {m : Type*} : RowOp m → Prop
  | .swap _ _ => True
  | .addRow dst src => dst ≠ src

/-- Elementary matrix over `ZMod 2` corresponding to a row operation. -/
def RowOp.toMatrix {m : Type*} [DecidableEq m] : RowOp m → Matrix m m (ZMod 2)
  | .swap i j => Matrix.of fun r c => if Equiv.swap i j r = c then 1 else 0
  | .addRow dst src => Matrix.of fun r c =>
      (if r = c then 1 else 0) + (if r = dst ∧ c = src then 1 else 0)

/-- Apply a row operation to a matrix `A` directly on rows. -/
def applyRowOpMatrix {m α : Type*} [DecidableEq m] :
    RowOp m → Matrix m α (ZMod 2) → Matrix m α (ZMod 2)
  | .swap i j, A => Matrix.of fun r c => A (Equiv.swap i j r) c
  | .addRow dst src, A => Matrix.of fun r c => if r = dst then A dst c + A src c else A r c

/-- Mirror a row operation on both `parity` and `shadow` (`main.tex:506-510`). -/
def applyRowOp {m : Type*} [DecidableEq m] {n : ℕ}
    (op : RowOp m) (sm : ShadowedMatrix m n) : ShadowedMatrix m n :=
  ⟨applyRowOpMatrix op sm.parity, applyRowOpMatrix op sm.shadow⟩

/-- Apply a sequence of mirrored row operations in order (left to right). -/
def applyRowOps {m : Type*} [DecidableEq m] {n : ℕ}
    (ops : List (RowOp m)) (sm : ShadowedMatrix m n) : ShadowedMatrix m n :=
  ops.foldl (fun s op => applyRowOp op s) sm

theorem applyRowOps_nil {m : Type*} [DecidableEq m] {n : ℕ} (sm : ShadowedMatrix m n) :
    applyRowOps [] sm = sm := by rfl

theorem applyRowOps_cons {m : Type*} [DecidableEq m] {n : ℕ} (op : RowOp m)
    (ops : List (RowOp m)) (sm : ShadowedMatrix m n) :
    applyRowOps (op :: ops) sm = applyRowOps ops (applyRowOp op sm) := by rfl

/-- Applying `op` to a matrix is left multiplication by `op.toMatrix`. -/
theorem applyRowOpMatrix_eq_mul {m α : Type*} [Fintype m] [DecidableEq m]
    (op : RowOp m) (A : Matrix m α (ZMod 2)) :
    applyRowOpMatrix op A = op.toMatrix * A := by
  cases op with
  | swap i j =>
    ext r c
    simp only [applyRowOpMatrix, RowOp.toMatrix, Matrix.of_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (Equiv.swap i j r)]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h
      exact (h (mem_univ _)).elim
  | addRow dst src =>
    ext r c
    simp only [applyRowOpMatrix, RowOp.toMatrix, Matrix.of_apply, Matrix.mul_apply]
    simp only [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ k : m, (if r = k then (1 : ZMod 2) else 0) * A k c) = A r c := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · intro h
        exact (h (mem_univ _)).elim
    have h2 :
        (∑ k : m, (if r = dst ∧ k = src then (1 : ZMod 2) else 0) * A k c) =
          if r = dst then A src c else 0 := by
      by_cases hrd : r = dst
      · subst hrd
        rw [Finset.sum_eq_single src]
        · simp
        · intro k _ hk
          simp [hk]
        · intro h
          exact (h (mem_univ _)).elim
      · simp [hrd]
    rw [h1, h2]
    by_cases hrd : r = dst
    · subst hrd
      simp
    · simp [hrd]

/-- Every valid row operation over `ZMod 2` is self-inverse (`op.toMatrix * op.toMatrix = 1`). -/
theorem RowOp.toMatrix_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    {op : RowOp m} (hop : op.IsValid) :
    op.toMatrix * op.toMatrix = 1 := by
  cases op with
  | swap i j =>
    ext r c
    simp only [RowOp.toMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap i j r)]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h
      exact (h (mem_univ _)).elim
  | addRow dst src =>
    have hne : dst ≠ src := hop
    ext r c
    have hmul :
        (RowOp.addRow dst src).toMatrix * (RowOp.addRow dst src).toMatrix =
          applyRowOpMatrix (.addRow dst src) (RowOp.addRow dst src).toMatrix :=
      (applyRowOpMatrix_eq_mul (.addRow dst src) _).symm
    have hev := congrFun (congrFun hmul r) c
    rw [hev]
    simp only [applyRowOpMatrix, RowOp.toMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases hrd : r = dst
    · subst hrd
      by_cases hdc : r = c
      · subst hdc
        simp [hne, Ne.symm hne]
      · by_cases hcs : c = src
        · subst hcs
          simp [hne, Ne.symm hne, zmod2_add_self]
        · simp [hdc, hcs, Ne.symm hcs]
    · simp [hrd]

/-- Applying one mirrored row operation preserves `parity = shadow * M₀`. -/
theorem shadow_invariant_applyRowOp {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    {M₀ : Matrix m (Fin (n + 1)) (ZMod 2)} {sm : ShadowedMatrix m n}
    (hinv : sm.parity = sm.shadow * M₀) (op : RowOp m) :
    (applyRowOp op sm).parity = (applyRowOp op sm).shadow * M₀ := by
  have hp : (applyRowOp op sm).parity = op.toMatrix * sm.parity :=
    applyRowOpMatrix_eq_mul op sm.parity
  have hs : (applyRowOp op sm).shadow = op.toMatrix * sm.shadow :=
    applyRowOpMatrix_eq_mul op sm.shadow
  rw [hp, hs, hinv, Matrix.mul_assoc]

/-- **Shadow Matrix Invariant** (`main.tex:510-514, 561-564`): after any sequence of mirrored row
swaps and row sums starting from `(M₀, I)`, the current parity matrix equals `shadow * M₀`. -/
theorem shadow_invariant_applyRowOps {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (M₀ : Matrix m (Fin (n + 1)) (ZMod 2)) (ops : List (RowOp m)) :
    (applyRowOps ops (ShadowedMatrix.init M₀)).parity =
      (applyRowOps ops (ShadowedMatrix.init M₀)).shadow * M₀ := by
  suffices ∀ (sm : ShadowedMatrix m n), sm.parity = sm.shadow * M₀ →
      (applyRowOps ops sm).parity = (applyRowOps ops sm).shadow * M₀ by
    exact this (ShadowedMatrix.init M₀) (by simp)
  induction ops with
  | nil => intro sm h; exact h
  | cons op ops ih =>
    intro sm h
    exact ih (applyRowOp op sm) (shadow_invariant_applyRowOp h op)

/-- **Origin Reconstruction Theorem** (`main.tex:510-514, 561-564`): at all times, row `i` of the
parity matrix equals the subset parity sum `Σ(S)` of the initial constraints indexed by the `1`
entries in row `i` of the shadow matrix. -/
theorem parityEquation_row_eq_subsetParitySum {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (M₀ : Matrix m (Fin (n + 1)) (ZMod 2)) (ops : List (RowOp m)) (i : m) :
    parityEquationOfRow ((applyRowOps ops (ShadowedMatrix.init M₀)).parity i) =
      subsetParitySum (fun j => parityEquationOfRow (M₀ j))
        (originSet (applyRowOps ops (ShadowedMatrix.init M₀)).shadow i) := by
  rw [shadow_invariant_applyRowOps M₀ ops]
  exact parityEquationOfRow_mul _ M₀ i

/-- Valid mirrored row operations maintain a two-sided inverse for the shadow matrix. -/
theorem exists_inv_shadow_applyRowOps {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (M₀ : Matrix m (Fin (n + 1)) (ZMod 2)) {ops : List (RowOp m)}
    (hvalid : ∀ op ∈ ops, op.IsValid) :
    ∃ T : Matrix m m (ZMod 2),
      T * (applyRowOps ops (ShadowedMatrix.init M₀)).shadow = 1 ∧
      (applyRowOps ops (ShadowedMatrix.init M₀)).shadow * T = 1 := by
  suffices ∀ (sm : ShadowedMatrix m n),
      (∃ T : Matrix m m (ZMod 2), T * sm.shadow = 1 ∧ sm.shadow * T = 1) →
      ∃ T : Matrix m m (ZMod 2),
        T * (applyRowOps ops sm).shadow = 1 ∧ (applyRowOps ops sm).shadow * T = 1 by
    exact this (ShadowedMatrix.init M₀) ⟨1, by simp, by simp⟩
  induction ops with
  | nil => intro sm h; exact h
  | cons op ops ih =>
    intro sm ⟨T, hTS, hST⟩
    have hop : op.IsValid := hvalid op (List.mem_cons_self)
    have hrest : ∀ op' ∈ ops, op'.IsValid := fun op' h => hvalid op' (List.mem_cons_of_mem op h)
    refine ih hrest (applyRowOp op sm) ⟨T * op.toMatrix, ?_, ?_⟩
    · have hs : (applyRowOp op sm).shadow = op.toMatrix * sm.shadow :=
        applyRowOpMatrix_eq_mul op sm.shadow
      rw [hs, Matrix.mul_assoc, ← Matrix.mul_assoc op.toMatrix op.toMatrix,
        RowOp.toMatrix_mul_self hop, Matrix.one_mul, hTS]
    · have hs : (applyRowOp op sm).shadow = op.toMatrix * sm.shadow :=
        applyRowOpMatrix_eq_mul op sm.shadow
      rw [hs, Matrix.mul_assoc, ← Matrix.mul_assoc sm.shadow T, hST, Matrix.one_mul,
        RowOp.toMatrix_mul_self hop]

/-- Valid mirrored row operations preserve the exact set of satisfying assignments. -/
theorem matrixSatisfiedBy_applyRowOps_iff {m : Type*} [Finite m] [DecidableEq m] {n : ℕ}
    (M₀ : Matrix m (Fin (n + 1)) (ZMod 2)) {ops : List (RowOp m)}
    (hvalid : ∀ op ∈ ops, op.IsValid) (σ : Fin n → Bool) :
    MatrixSatisfiedBy (applyRowOps ops (ShadowedMatrix.init M₀)).parity σ ↔
      MatrixSatisfiedBy M₀ σ := by
  have := Fintype.ofFinite m
  obtain ⟨T, hTS, _⟩ := exists_inv_shadow_applyRowOps M₀ hvalid
  rw [shadow_invariant_applyRowOps M₀ ops]
  exact matrixSatisfiedBy_mul_iff_of_left_inv hTS M₀ σ

end ShadowMatrixOps

/-! ### Shadowed Gauss–Jordan Elimination and Completeness over `𝔽₂` -/

section ShadowedGaussJordan

variable {m : Type*} [Fintype m] [LinearOrder m]

/-- Mirror one elimination step (clearing column `j` with pivot row `p`) on a `ShadowedMatrix`
over `ZMod 2`, adding pivot row `p` to every row `i ≠ p` whose `(i, j)` entry is `1`. -/
def shadowedEliminate {n : ℕ} (sm : ShadowedMatrix m n) (j : Fin (n + 1)) (p : m) :
    ShadowedMatrix m n :=
  ⟨Matrix.GaussJordan.eliminate sm.parity j p,
   Matrix.of fun i k =>
     if i = p then sm.shadow i k else sm.shadow i k + sm.parity i j * sm.shadow p k⟩

/-- Mirror one stage of `Matrix.GaussJordan.stage` on a `ShadowedMatrix`. -/
def shadowedStage {n : ℕ} (sm : ShadowedMatrix m n) (j : Fin (n + 1)) : ShadowedMatrix m n :=
  (Matrix.GaussJordan.pivotRow sm.parity j).elim sm (shadowedEliminate sm j)

/-- Mirror `Matrix.GaussJordan.reduceUpTo` for columns `0, …, k - 1`. -/
def shadowedReduceUpTo {n : ℕ} (sm : ShadowedMatrix m n) : ℕ → ShadowedMatrix m n
  | 0 => sm
  | k + 1 =>
    if h : k < n + 1 then shadowedStage (shadowedReduceUpTo sm k) ⟨k, h⟩
    else shadowedReduceUpTo sm k

/-- Run shadowed Gauss–Jordan elimination across all `n` variable columns of `M₀`. -/
def shadowedReduceVars {n : ℕ} (M₀ : Matrix m (Fin (n + 1)) (ZMod 2)) : ShadowedMatrix m n :=
  shadowedReduceUpTo (ShadowedMatrix.init M₀) n

/-- The parity matrix of `shadowedReduceUpTo (init M₀) k` matches
`Matrix.GaussJordan.reduceUpTo M₀ k` from `CslibFrontier` identically. -/
theorem shadowedReduceUpTo_parity {n : ℕ} (M₀ : Matrix m (Fin (n + 1)) (ZMod 2)) (k : ℕ) :
    (shadowedReduceUpTo (ShadowedMatrix.init M₀) k).parity =
      Matrix.GaussJordan.reduceUpTo M₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [shadowedReduceUpTo, Matrix.GaussJordan.reduceUpTo]
    split_ifs with h
    · simp only [shadowedStage, Matrix.GaussJordan.stage, ih]
      cases Matrix.GaussJordan.pivotRow (Matrix.GaussJordan.reduceUpTo M₀ k) ⟨k, h⟩ with
      | none => exact ih
      | some p => simp [shadowedEliminate, ih]
    · exact ih

/-- The elementary matrix for clearing column `j` with pivot row `p` over `ZMod 2` (when
`A p j = 1`). -/
private def elimMatrix {n : ℕ} (A : Matrix m (Fin (n + 1)) (ZMod 2)) (j : Fin (n + 1)) (p : m) :
    Matrix m m (ZMod 2) :=
  Matrix.of fun i q => (if i = q then 1 else 0) + (if q = p ∧ i ≠ p then A i j else 0)

private theorem elimMatrix_mul_self {n : ℕ} (A : Matrix m (Fin (n + 1)) (ZMod 2))
    (j : Fin (n + 1)) (p : m) : elimMatrix A j p * elimMatrix A j p = 1 := by
  ext i k
  simp only [elimMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hterm (q : m) :
      ((if i = q then (1 : ZMod 2) else 0) + (if q = p ∧ i ≠ p then A i j else 0)) *
        ((if q = k then (1 : ZMod 2) else 0) + (if k = p ∧ q ≠ p then A q j else 0)) =
      (if i = q ∧ q = k then 1 else 0) +
      (if i = q ∧ k = p ∧ q ≠ p then A q j else 0) +
      (if q = p ∧ i ≠ p ∧ q = k then A i j else 0) := by
    by_cases h1 : i = q <;> by_cases h2 : q = p <;> by_cases h3 : q = k <;>
      by_cases h4 : k = p <;> by_cases h5 : i = p <;> simp [h1, h2, h3, h4, h5]
  simp only [hterm, Finset.sum_add_distrib]
  have s1 : (∑ q : m, if i = q ∧ q = k then (1 : ZMod 2) else 0) = if i = k then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · intro h
      exact (h (mem_univ _)).elim
  have s2 :
      (∑ q : m, if i = q ∧ k = p ∧ q ≠ p then A q j else 0) =
        if k = p ∧ i ≠ p then A i j else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · intro h
      exact (h (mem_univ _)).elim
  have s3 :
      (∑ q : m, if q = p ∧ i ≠ p ∧ q = k then A i j else 0) =
        if k = p ∧ i ≠ p then A i j else 0 := by
    rw [Finset.sum_eq_single p]
    · by_cases hkp : k = p
      · subst hkp
        simp
      · simp [hkp, Ne.symm hkp]
    · intro q _ hq
      simp [hq]
    · intro h
      exact (h (mem_univ _)).elim
  rw [s1, s2, s3, add_assoc, zmod2_add_self, add_zero]

private theorem elimMatrix_mul_apply {α : Type*} {n : ℕ}
    (A : Matrix m (Fin (n + 1)) (ZMod 2)) (j : Fin (n + 1)) (p : m)
    (B : Matrix m α (ZMod 2)) (i : m) (l : α) :
    (elimMatrix A j p * B) i l =
      if i = p then B i l else B i l + A i j * B p l := by
  simp only [elimMatrix, Matrix.mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ q : m, (if i = q then (1 : ZMod 2) else 0) * B q l) = B i l := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · intro h
      exact (h (mem_univ _)).elim
  have h2 :
      (∑ q : m, (if q = p ∧ i ≠ p then A i j else 0) * B q l) =
        if i = p then 0 else A i j * B p l := by
    rw [Finset.sum_eq_single p]
    · by_cases hip : i = p <;> simp [hip]
    · intro q _ hq
      simp [hq]
    · intro h
      exact (h (mem_univ _)).elim
  rw [h1, h2]
  by_cases hip : i = p <;> simp [hip]

private theorem shadowedEliminate_eq_mul {n : ℕ} (sm : ShadowedMatrix m n) (j : Fin (n + 1))
    (p : m) (hp : sm.parity p j = 1) :
    (shadowedEliminate sm j p).parity = elimMatrix sm.parity j p * sm.parity ∧
    (shadowedEliminate sm j p).shadow = elimMatrix sm.parity j p * sm.shadow := by
  constructor
  · ext i l
    rw [elimMatrix_mul_apply]
    simp only [shadowedEliminate, Matrix.GaussJordan.eliminate, Matrix.of_apply]
    by_cases hip : i = p
    · simp [hip]
    · simp only [hip, ↓reduceIte, hp, div_one, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  · ext i l
    rw [elimMatrix_mul_apply]
    simp [shadowedEliminate]

/-- `shadowedReduceUpTo` preserves both the shadow invariant `parity = shadow * M₀` and
invertibility of the shadow matrix. -/
theorem shadowedReduceUpTo_invariant_and_inv {n : ℕ} (M₀ : Matrix m (Fin (n + 1)) (ZMod 2))
    (k : ℕ) :
    (shadowedReduceUpTo (ShadowedMatrix.init M₀) k).parity =
      (shadowedReduceUpTo (ShadowedMatrix.init M₀) k).shadow * M₀ ∧
    ∃ T : Matrix m m (ZMod 2),
      T * (shadowedReduceUpTo (ShadowedMatrix.init M₀) k).shadow = 1 ∧
      (shadowedReduceUpTo (ShadowedMatrix.init M₀) k).shadow * T = 1 := by
  induction k with
  | zero =>
    exact ⟨by simp [shadowedReduceUpTo], ⟨1, by simp [shadowedReduceUpTo],
      by simp [shadowedReduceUpTo]⟩⟩
  | succ k ih =>
    obtain ⟨hinv, T, hTS, hST⟩ := ih
    simp only [shadowedReduceUpTo]
    split_ifs with hk
    · simp only [shadowedStage]
      rcases hp : Matrix.GaussJordan.pivotRow
          (shadowedReduceUpTo (ShadowedMatrix.init M₀) k).parity ⟨k, hk⟩ with _ | p
      · exact ⟨hinv, T, hTS, hST⟩
      · have hpne : (shadowedReduceUpTo (ShadowedMatrix.init M₀) k).parity p ⟨k, hk⟩ ≠ 0 :=
          (Matrix.GaussJordan.pivotRow_eq_some_iff.mp hp).2.1
        have hp1 : (shadowedReduceUpTo (ShadowedMatrix.init M₀) k).parity p ⟨k, hk⟩ = 1 := by
          rcases zmod2_eq_zero_or_one
            ((shadowedReduceUpTo (ShadowedMatrix.init M₀) k).parity p ⟨k, hk⟩) with h0 | h1
          · exact (hpne h0).elim
          · exact h1
        have ⟨heqP, heqS⟩ := shadowedEliminate_eq_mul _ ⟨k, hk⟩ p hp1
        let E := elimMatrix (shadowedReduceUpTo (ShadowedMatrix.init M₀) k).parity ⟨k, hk⟩ p
        have hEE : E * E = 1 := elimMatrix_mul_self _ ⟨k, hk⟩ p
        refine ⟨?_, T * E, ?_, ?_⟩
        · simp only [Option.elim_some]
          rw [heqP, heqS, hinv, Matrix.mul_assoc]
        · simp only [Option.elim_some]
          rw [heqS, Matrix.mul_assoc, ← Matrix.mul_assoc E E, hEE, Matrix.one_mul, hTS]
        · simp only [Option.elim_some]
          rw [heqS, Matrix.mul_assoc, ← Matrix.mul_assoc _ T, hST, Matrix.one_mul, hEE]
    · exact ⟨hinv, T, hTS, hST⟩

/-- Every row of `shadowedReduceVars M₀` equals `Σ(originSet shadow i)` of the initial parity
constraints. -/
theorem shadowedReduceVars_row_eq_subsetParitySum {n : ℕ}
    (M₀ : Matrix m (Fin (n + 1)) (ZMod 2)) (i : m) :
    parityEquationOfRow ((shadowedReduceVars M₀).parity i) =
      subsetParitySum (fun j => parityEquationOfRow (M₀ j))
        (originSet (shadowedReduceVars M₀).shadow i) := by
  have hinv := (shadowedReduceUpTo_invariant_and_inv M₀ n).1
  rw [shadowedReduceVars, hinv]
  exact parityEquationOfRow_mul _ M₀ i

/-- **Completeness of Gauss–Jordan Elimination with Shadow Origin Extraction**
(`main.tex:178-181`): an augmented binary parity matrix `M₀` is unsatisfiable if and only if
Gauss–Jordan elimination on its variable columns produces an infeasible row `0 = 1`. When such a
row `i` exists, the shadow row `originSet (shadowedReduceVars M₀).shadow i` gives an explicit
subset `S` of the initial constraints with `Σ(S) = (0 = 1)`. -/
theorem unsat_iff_exists_infeasible_row_reduceVars {n : ℕ}
    (M₀ : Matrix m (Fin (n + 1)) (ZMod 2)) :
    (∀ σ : Fin n → Bool, ¬ MatrixSatisfiedBy M₀ σ) ↔
      ∃ i : m, parityEquationOfRow (Matrix.GaussJordan.reduceUpTo M₀ n i) =
        infeasibleParity (Fin n) := by
  have hpar : (shadowedReduceVars M₀).parity = Matrix.GaussJordan.reduceUpTo M₀ n :=
    shadowedReduceUpTo_parity M₀ n
  obtain ⟨hinv, T, hTS, _⟩ := shadowedReduceUpTo_invariant_and_inv M₀ n
  have hsat_iff : ∀ σ : Fin n → Bool,
      MatrixSatisfiedBy (Matrix.GaussJordan.reduceUpTo M₀ n) σ ↔ MatrixSatisfiedBy M₀ σ := by
    intro σ
    rw [← hpar, shadowedReduceVars, hinv]
    exact matrixSatisfiedBy_mul_iff_of_left_inv hTS M₀ σ
  constructor
  · intro hunsat
    by_contra hno
    push Not at hno
    -- Construct a satisfying assignment directly from the reduced matrix `B`.
    let B : Matrix m (Fin (n + 1)) (ZMod 2) := Matrix.GaussJordan.reduceUpTo M₀ n
    -- Check the column-`n` reduction property via `Matrix.GaussJordan.reduce` on the `n`-column
    -- submatrix (variable columns only).
    let A₀ : Matrix m (Fin n) (ZMod 2) := Matrix.of fun i j => M₀ i j.castSucc
    have hsub : ∀ k ≤ n, ∀ i (j : Fin n),
        Matrix.GaussJordan.reduceUpTo M₀ k i j.castSucc =
          Matrix.GaussJordan.reduceUpTo A₀ k i j := by
      intro k hk
      induction k with
      | zero =>
        intro i j
        rfl
      | succ k ih =>
        have hklt : k < n := Nat.lt_of_succ_le hk
        have hkn1 : k < n + 1 := Nat.lt_succ_of_lt hklt
        have ihk := ih (Nat.le_of_succ_le hk)
        have hfree : ∀ i,
            Matrix.GaussJordan.IsFreeBefore (Matrix.GaussJordan.reduceUpTo M₀ k) k i ↔
            Matrix.GaussJordan.IsFreeBefore (Matrix.GaussJordan.reduceUpTo A₀ k) k i := by
          intro i
          constructor
          · intro h l hl
            rw [← ihk i l]
            exact h l.castSucc hl
          · intro h l hl
            have hln : l.1 < n := lt_trans hl hklt
            have heq : l = (⟨l.1, hln⟩ : Fin n).castSucc := Fin.ext rfl
            rw [heq, ihk i ⟨l.1, hln⟩]
            exact h ⟨l.1, hln⟩ hl
        have hpiv :
            Matrix.GaussJordan.pivotRow (Matrix.GaussJordan.reduceUpTo M₀ k) ⟨k, hkn1⟩ =
            Matrix.GaussJordan.pivotRow (Matrix.GaussJordan.reduceUpTo A₀ k) ⟨k, hklt⟩ := by
          have hcands :
              Matrix.GaussJordan.pivotCandidates (Matrix.GaussJordan.reduceUpTo M₀ k) ⟨k, hkn1⟩ =
              Matrix.GaussJordan.pivotCandidates
                (Matrix.GaussJordan.reduceUpTo A₀ k) ⟨k, hklt⟩ := by
            ext i
            simp only [Matrix.GaussJordan.mem_pivotCandidates, hfree i]
            have hcast : (⟨k, hkn1⟩ : Fin (n + 1)) = (⟨k, hklt⟩ : Fin n).castSucc :=
              Fin.ext rfl
            rw [hcast, ihk i ⟨k, hklt⟩]
          simp only [Matrix.GaussJordan.pivotRow, hcands]
        intro i j
        rw [Matrix.GaussJordan.reduceUpTo_succ_of_lt M₀ hkn1,
          Matrix.GaussJordan.reduceUpTo_succ_of_lt A₀ hklt]
        rcases hp : Matrix.GaussJordan.pivotRow (Matrix.GaussJordan.reduceUpTo A₀ k) ⟨k, hklt⟩ with
          _ | p
        · rw [Matrix.GaussJordan.stage_of_pivotRow_eq_none (hpiv.trans hp),
            Matrix.GaussJordan.stage_of_pivotRow_eq_none hp, ihk]
        · rw [Matrix.GaussJordan.stage_of_pivotRow_eq_some (hpiv.trans hp),
            Matrix.GaussJordan.stage_of_pivotRow_eq_some hp]
          by_cases hip : i = p
          · subst hip
            rw [Matrix.GaussJordan.eliminate_apply_self, Matrix.GaussJordan.eliminate_apply_self,
              ihk]
          · rw [Matrix.GaussJordan.eliminate_apply_of_ne hip,
              Matrix.GaussJordan.eliminate_apply_of_ne hip]
            have hcast : (⟨k, hkn1⟩ : Fin (n + 1)) = (⟨k, hklt⟩ : Fin n).castSucc :=
              Fin.ext rfl
            rw [hcast, ihk i j, ihk i ⟨k, hklt⟩, ihk p ⟨k, hklt⟩, ihk p j]
    -- Every row of `B` with nonzero variable part owns a unique pivot column in `Fin n`.
    let A := Matrix.GaussJordan.reduce A₀
    have hBA : ∀ i (j : Fin n), B i j.castSucc = A i j := fun i j => hsub n le_rfl i j
    have hpivot : ∀ i : m, A.row i ≠ 0 →
        ∃ l : Fin n, A i l = 1 ∧ ∀ i', i' ≠ i → A i' l = 0 := by
      intro i hi
      obtain ⟨l, hne, hcol⟩ := Matrix.GaussJordan.exists_pivot_of_reduce_ne_zero A₀ hi
      rcases zmod2_eq_zero_or_one (A i l) with h0 | h1
      · exact (hne h0).elim
      · exact ⟨l, h1, hcol⟩
    classical
    -- Pick one owned pivot column per nonzero row of `A`.
    let owned (i : m) (hi : A.row i ≠ 0) : Fin n := (hpivot i hi).choose
    have howned_one (i : m) (hi : A.row i ≠ 0) : A i (owned i hi) = 1 :=
      (hpivot i hi).choose_spec.1
    have howned_zero (i : m) (hi : A.row i ≠ 0) {i' : m} (hne : i' ≠ i) :
        A i' (owned i hi) = 0 :=
      (hpivot i hi).choose_spec.2 i' hne
    -- Define assignment `σ`: set each owned column `owned i hi` to `B i (Fin.last n)`, else `0`.
    let σ : Fin n → Bool := fun j =>
      if h : ∃ (i : m) (hi : A.row i ≠ 0), owned i hi = j then
        zmod2ToBool (B h.choose (Fin.last n))
      else false
    have hσ_owned (i : m) (hi : A.row i ≠ 0) :
        boolToZMod2 (σ (owned i hi)) = B i (Fin.last n) := by
      have hex : ∃ (i' : m) (hi' : A.row i' ≠ 0), owned i' hi' = owned i hi := ⟨i, hi, rfl⟩
      simp only [σ, hex, ↓reduceDIte, boolToZMod2_zmod2ToBool]
      have huniq : hex.choose = i := by
        by_contra hne
        have h0 := howned_zero i hi hne
        have h1 := howned_one hex.choose hex.choose_spec.choose
        rw [hex.choose_spec.choose_spec] at h1
        rw [h0] at h1
        exact zero_ne_one h1
      rw [huniq]
    have hσ_nonowned (j : Fin n) (h : ¬ ∃ (i : m) (hi : A.row i ≠ 0), owned i hi = j) :
        boolToZMod2 (σ j) = 0 := by
      simp [σ, h]
    -- Show `σ` satisfies every row of `B`, contradicting `hunsat`.
    have hsatB : MatrixSatisfiedBy B σ := by
      rw [matrixSatisfiedBy_iff]
      intro i
      by_cases hrow : A.row i = 0
      · have hzero : ∀ j : Fin n, B i j.castSucc = 0 := fun j => by
          rw [hBA i j]
          exact congrFun hrow j
        have hlast : B i (Fin.last n) = 0 := by
          rcases zmod2_eq_zero_or_one (B i (Fin.last n)) with h0 | h1
          · exact h0
          · exfalso
            apply hno i
            refine parityEquation_ext ?_ ?_
            · ext j
              have hz : Matrix.GaussJordan.reduceUpTo M₀ n i j.castSucc = 0 := hzero j
              simp [parityEquationOfRow, hz]
            · have hl : Matrix.GaussJordan.reduceUpTo M₀ n i (Fin.last n) = 1 := h1
              simp [parityEquationOfRow, hl]
        simp [hzero, hlast]
      · rw [Finset.sum_eq_single (owned i hrow)]
        · rw [hBA i (owned i hrow), howned_one i hrow, one_mul, hσ_owned i hrow]
        · intro j _ hjne
          by_cases hex : ∃ (i' : m) (hi' : A.row i' ≠ 0), owned i' hi' = j
          · obtain ⟨i', hi', rfl⟩ := hex
            have hii' : i ≠ i' := fun h => by
              subst h
              exact hjne rfl
            rw [hBA i (owned i' hi'), howned_zero i' hi' hii', zero_mul]
          · rw [hσ_nonowned j hex, mul_zero]
        · intro h
          exact (h (mem_univ _)).elim
    exact hunsat σ ((hsat_iff σ).mp hsatB)
  · rintro ⟨i, hi⟩ σ hσ
    have hsatB := (hsat_iff σ).mpr hσ i
    rw [hi] at hsatB
    exact not_satisfiesParity_infeasible σ hsatB

/-- Explicit shadow-certificate corollary: whenever Gauss–Jordan elimination produces an infeasible
row `i` (`0 = 1`), the shadow matrix row `i` identifies a subset `S` of the initial constraints
whose parity sum `Σ(S)` is `0 = 1`. -/
theorem infeasible_origin_certificate {n : ℕ} (M₀ : Matrix m (Fin (n + 1)) (ZMod 2))
    {i : m}
    (hi : parityEquationOfRow (Matrix.GaussJordan.reduceUpTo M₀ n i) = infeasibleParity (Fin n)) :
    subsetParitySum (fun j => parityEquationOfRow (M₀ j))
        (originSet (shadowedReduceVars M₀).shadow i) = infeasibleParity (Fin n) := by
  rw [← shadowedReduceVars_row_eq_subsetParitySum M₀ i, shadowedReduceVars,
    shadowedReduceUpTo_parity, hi]

end ShadowedGaussJordan

/-! ### Section 2.3 Worked Example (`main.tex:518-564`) -/

section WorkedExample

/-- Initial parity constraint `P₁ := x₁ ⊕ x₂ = 1` (`main.tex:518`). -/
def exampleP1 : ParityEquation (Fin 3) := ⟨{0, 1}, true⟩

/-- Initial parity constraint `P₂ := x₁ ⊕ x₃ = 0` (`main.tex:518`). -/
def exampleP2 : ParityEquation (Fin 3) := ⟨{0, 2}, false⟩

/-- Initial parity constraint `P₃ := x₁ ⊕ x₂ ⊕ x₃ = 1` (`main.tex:518`). -/
def exampleP3 : ParityEquation (Fin 3) := ⟨{0, 1, 2}, true⟩

/-- Indexed family `P₁, P₂, P₃` of the Section 2.3 example (`main.tex:518`). -/
def exampleFamily : Fin 3 → ParityEquation (Fin 3)
  | 0 => exampleP1
  | 1 => exampleP2
  | 2 => exampleP3

/-- Initial augmented parity matrix `M₀` from Section 2.3 (`main.tex:520-528`). -/
def exampleM0 : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of fun i => rowOfParityEquation (exampleFamily i)

/-- Initial shadow matrix `S₀ = I₃` from Section 2.3 (`main.tex:530-536`). -/
def exampleS0 : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1

/-- Resulting augmented parity matrix `M₁` after eliminating column 1 (`main.tex:540-548`). -/
def exampleM1 : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0

/-- Resulting shadow matrix `S₁` after eliminating column 1 (`main.tex:550-556`). -/
def exampleS1 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1

/-- Eliminating column 1 of `(M₀, S₀)` by summing row 1 into rows 2 and 3 produces `(M₁, S₁)`
(`main.tex:538-557`). -/
theorem example_applyRowOps_eq :
    applyRowOps [RowOp.addRow 1 0, RowOp.addRow 2 0] (ShadowedMatrix.init exampleM0) =
      ⟨exampleM1, exampleS1⟩ := by
  ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- Row 2 (0-indexed `1`) of `M₁` is reconstructed as `P₁ ⊕ P₂` (`x₂ ⊕ x₃ = 1`), matching row 2 of
`S₁` (`1 1 0`) (`main.tex:558-559`). -/
theorem example_row1_reconstruct :
    parityEquationOfRow (exampleM1 1) = paritySum exampleP1 exampleP2 := by
  refine parityEquation_ext ?_ ?_
  · ext j
    rw [mem_parityEquationOfRow_vars_iff, paritySum_vars, Finset.mem_symmDiff]
    fin_cases j <;> decide
  · rw [parityEquationOfRow_rhs, paritySum_rhs]
    rfl

/-- Row 3 (0-indexed `2`) of `M₁` is reconstructed as `P₁ ⊕ P₃` (`x₃ = 0`), matching row 3 of `S₁`
(`1 0 1`) (`main.tex:559-561`). -/
theorem example_row2_reconstruct :
    parityEquationOfRow (exampleM1 2) = paritySum exampleP1 exampleP3 := by
  refine parityEquation_ext ?_ ?_
  · ext j
    rw [mem_parityEquationOfRow_vars_iff, paritySum_vars, Finset.mem_symmDiff]
    fin_cases j <;> decide
  · rw [parityEquationOfRow_rhs, paritySum_rhs]
    rfl

/-- Witness for the minor prose index typo at `main.tex:558`: row 1 (0-indexed `0`) of `M₁` equals
`P₁` (`x₁ ⊕ x₂ = 1`), not `P₁ ⊕ P₂` (`x₂ ⊕ x₃ = 1`). -/
theorem example_row0_ne_sum12 :
    parityEquationOfRow (exampleM1 0) ≠ paritySum exampleP1 exampleP2 := by
  intro h
  have hv : (0 : Fin 3) ∈ (parityEquationOfRow (exampleM1 0)).vars := by
    rw [mem_parityEquationOfRow_vars_iff]
    rfl
  rw [h, paritySum_vars, Finset.mem_symmDiff] at hv
  exact (by decide : ¬ ((0 : Fin 3) ∈ exampleP1.vars ∧ (0 : Fin 3) ∉ exampleP2.vars ∨
    (0 : Fin 3) ∈ exampleP2.vars ∧ (0 : Fin 3) ∉ exampleP1.vars)) hv

end WorkedExample

end Papers.arxiv_2304_04292
