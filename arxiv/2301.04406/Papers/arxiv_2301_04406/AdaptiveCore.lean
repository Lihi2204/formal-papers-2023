module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Note on Property
   Testing of the Binary Rank", arXiv:2301.04406, https://arxiv.org/abs/2301.04406. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04406.Defs

import Cslib.Probability.PMF
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2301_04406.BinaryRankBounds

/-!
# Section 4.1 Core: `Adaptive-Test-Rank`, Query Bound, `StateInv`, and Zero-Rank Tester

Defines the adaptive tester `Adaptive-Test-Rank` (`adaptiveTestRankCore`, Figure 1 of
`arXiv:2301.04406`, `main.tex:267-335`), the non-adaptive `d = 0` tester (`zeroMatrixTester`), the
repaired worst-case query bound (`isQueryBounded_adaptiveTestRankCore`:
`3 * \binom{d}{\le s} * 2 ^ d * t + 1`), and the loop invariant `StateInv` (**Distinctness Claim**,
`main.tex:398-405`).
-/

public section

namespace Papers.arxiv_2301_04406

open Cslib
open scoped ENNReal

/-! ### Tester state and cached submatrix operations -/

/-- State maintained by `Adaptive-Test-Rank`: the active row list `rows`, column list `cols`, and
cached entry values `entries` populated exclusively from oracle responses on `rows × cols`. -/
@[ext]
structure SubmatrixState (n m : ℕ) where
  /-- Currently selected distinct rows `X`. -/
  rows : List (Fin n)
  /-- Currently selected distinct columns `Y`. -/
  cols : List (Fin m)
  /-- Cached bit values populated only from observed oracle queries. -/
  entries : Fin n → Fin m → Bool

/-- Update a cached entry table on row `x` at the columns `Y` with the queried bits `bits`. -/
def updateRowEntries {n m : ℕ} (entries : Fin n → Fin m → Bool) (x : Fin n) :
    List (Fin m) → List Bool → (Fin n → Fin m → Bool)
  | [], _ => entries
  | _, [] => entries
  | y :: ys, b :: bs =>
      let entries' := updateRowEntries entries x ys bs
      fun i j ↦ if i = x ∧ j = y then b else entries' i j

/-- Update a cached entry table on column `y` at the rows `X` with the queried bits `bits`. -/
def updateColEntries {n m : ℕ} (entries : Fin n → Fin m → Bool) (y : Fin m) :
    List (Fin n) → List Bool → (Fin n → Fin m → Bool)
  | [], _ => entries
  | _, [] => entries
  | x :: xs, b :: bs =>
      let entries' := updateColEntries entries y xs bs
      fun i j ↦ if i = x ∧ j = y then b else entries' i j

/-- Update a single entry `(x, y)` in a cached entry table. -/
def updateSingleEntry {n m : ℕ} (entries : Fin n → Fin m → Bool) (x : Fin n) (y : Fin m)
    (b : Bool) : Fin n → Fin m → Bool :=
  fun i j ↦ if i = x ∧ j = y then b else entries i j

/-- Initial `1 × 1` submatrix state from a single queried entry `(x₀, y₀)` with bit `b₀`. -/
def SubmatrixState.init {n m : ℕ} (x₀ : Fin n) (y₀ : Fin m) (b₀ : Bool) : SubmatrixState n m where
  rows := [x₀]
  cols := [y₀]
  entries := fun i j ↦ if i = x₀ ∧ j = y₀ then b₀ else false

/-- Extend a submatrix state by one row `x` with queried bits `rbits` along `st.cols`. -/
def SubmatrixState.addRow {n m : ℕ} (st : SubmatrixState n m) (x : Fin n) (rbits : List Bool) :
    SubmatrixState n m where
  rows := x :: st.rows
  cols := st.cols
  entries := updateRowEntries st.entries x st.cols rbits

/-- Extend a submatrix state by one column `y` with queried bits `cbits` along `st.rows`. -/
def SubmatrixState.addCol {n m : ℕ} (st : SubmatrixState n m) (y : Fin m) (cbits : List Bool) :
    SubmatrixState n m where
  rows := st.rows
  cols := y :: st.cols
  entries := updateColEntries st.entries y st.rows cbits

/-- Extend a submatrix state simultaneously by row `x` and column `y` using their cached projections
`rbits`, `cbits` and the newly queried corner entry `v`. -/
def SubmatrixState.addBoth {n m : ℕ} (st : SubmatrixState n m) (x : Fin n) (rbits : List Bool)
    (y : Fin m) (cbits : List Bool) (v : Bool) : SubmatrixState n m where
  rows := x :: st.rows
  cols := y :: st.cols
  entries := updateSingleEntry
    (updateColEntries (updateRowEntries st.entries x st.cols rbits) y st.rows cbits) x y v

/-- The `(0, 1)`-matrix reconstructed solely from the cached entries of `st` on
`st.rows × st.cols`. -/
def stateMatrix {n m : ℕ} (st : SubmatrixState n m) :
    Matrix (Fin st.rows.length) (Fin st.cols.length) ℕ :=
  Matrix.of fun i j ↦ if st.entries (st.rows.get i) (st.cols.get j) then 1 else 0

/-- Decision predicate checking whether the cached submatrix `stateMatrix st` has `s`-binary rank at
most `d` (computed purely from `st`, with zero oracle queries). -/
noncomputable def hasSmallRank {n m : ℕ} (st : SubmatrixState n m) (s d : ℕ) : Bool :=
  @decide (HasSBinaryRankLe (stateMatrix st) s d) (Classical.propDecidable _)

/-- Test whether a queried row vector `rbits` differs from every cached row of `st`. -/
def isNewRowBits {n m : ℕ} (st : SubmatrixState n m) (rbits : List Bool) : Bool :=
  decide (∀ x' ∈ st.rows, rbits ≠ st.cols.map (st.entries x'))

/-- Test whether a queried column vector `cbits` differs from every cached column of `st`. -/
def isNewColBits {n m : ℕ} (st : SubmatrixState n m) (cbits : List Bool) : Bool :=
  decide (∀ y' ∈ st.cols, cbits ≠ st.rows.map (fun x' ↦ st.entries x' y'))

/-- Test whether the extended row `(rbits, v)` is a new row to `(st, cbits)` in step 23 of
`Adaptive-Test-Rank`. -/
def isNewPairBits {n m : ℕ} (st : SubmatrixState n m) (rbits cbits : List Bool) (v : Bool) : Bool :=
  decide (∀ p ∈ st.rows.zip cbits, rbits ≠ st.cols.map (st.entries p.1) ∨ v ≠ p.2)

/-- Cached row bit vector of `M` at row `x` along columns `Y`. -/
def rowBitsOf {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (Y : List (Fin m)) (x : Fin n) :
    List Bool :=
  Y.map fun y ↦ decide (M x y = 1)

/-- Cached column bit vector of `M` at column `y` along rows `X`. -/
def colBitsOf {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (X : List (Fin n)) (y : Fin m) :
    List Bool :=
  X.map fun x ↦ decide (M x y = 1)

/-- `SubmatrixState.init` projections. -/
@[simp]
theorem SubmatrixState.init_rows {n m : ℕ} (x₀ : Fin n) (y₀ : Fin m) (b₀ : Bool) :
    (SubmatrixState.init x₀ y₀ b₀).rows = [x₀] := by rfl

/-- `SubmatrixState.init` column list. -/
@[simp]
theorem SubmatrixState.init_cols {n m : ℕ} (x₀ : Fin n) (y₀ : Fin m) (b₀ : Bool) :
    (SubmatrixState.init x₀ y₀ b₀).cols = [y₀] := by rfl

/-- `SubmatrixState.addRow` row list. -/
@[simp]
theorem SubmatrixState.addRow_rows {n m : ℕ} (st : SubmatrixState n m) (x : Fin n)
    (rbits : List Bool) : (st.addRow x rbits).rows = x :: st.rows := by rfl

/-- `SubmatrixState.addRow` column list. -/
@[simp]
theorem SubmatrixState.addRow_cols {n m : ℕ} (st : SubmatrixState n m) (x : Fin n)
    (rbits : List Bool) : (st.addRow x rbits).cols = st.cols := by rfl

/-- `SubmatrixState.addCol` row list. -/
@[simp]
theorem SubmatrixState.addCol_rows {n m : ℕ} (st : SubmatrixState n m) (y : Fin m)
    (cbits : List Bool) : (st.addCol y cbits).rows = st.rows := by rfl

/-- `SubmatrixState.addCol` column list. -/
@[simp]
theorem SubmatrixState.addCol_cols {n m : ℕ} (st : SubmatrixState n m) (y : Fin m)
    (cbits : List Bool) : (st.addCol y cbits).cols = y :: st.cols := by rfl

/-- `SubmatrixState.addBoth` row list. -/
@[simp]
theorem SubmatrixState.addBoth_rows {n m : ℕ} (st : SubmatrixState n m) (x : Fin n)
    (rbits : List Bool) (y : Fin m) (cbits : List Bool) (v : Bool) :
    (st.addBoth x rbits y cbits v).rows = x :: st.rows := by rfl

/-- `SubmatrixState.addBoth` column list. -/
@[simp]
theorem SubmatrixState.addBoth_cols {n m : ℕ} (st : SubmatrixState n m) (x : Fin n)
    (rbits : List Bool) (y : Fin m) (cbits : List Bool) (v : Bool) :
    (st.addBoth x rbits y cbits v).cols = y :: st.cols := by rfl

/-- `rowBitsOf` equals `Y.map fun y ↦ decide (M x y = 1)`. -/
theorem rowBitsOf_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (Y : List (Fin m)) (x : Fin n) :
    rowBitsOf M Y x = Y.map fun y ↦ decide (M x y = 1) := by rfl

/-- `colBitsOf` equals `X.map fun x ↦ decide (M x y = 1)`. -/
theorem colBitsOf_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (X : List (Fin n)) (y : Fin m) :
    colBitsOf M X y = X.map fun x ↦ decide (M x y = 1) := by rfl

/-! ### Oracle sub-routines and `Adaptive-Test-Rank` (`ProbOracleComp`) -/

/-- Query the entries `M[x, y]` for every `y` in `Y`, making `Y.length` oracle queries. -/
def queryRow {n m : ℕ} (x : Fin n) : List (Fin m) → ProbOracleComp (entrySpec n m) (List Bool)
  | [] => pure []
  | y :: ys => do
      let b ← ProbOracleComp.query (x, y)
      let bs ← queryRow x ys
      pure (b :: bs)

/-- Equation lemma for `queryRow` on the empty list. -/
@[simp]
theorem queryRow_nil {n m : ℕ} (x : Fin n) : queryRow (m := m) x [] = pure [] := by rfl

/-- Equation lemma for `queryRow` on `y :: ys`. -/
theorem queryRow_cons {n m : ℕ} (x : Fin n) (y : Fin m) (ys : List (Fin m)) :
    queryRow x (y :: ys) = (do
      let b ← ProbOracleComp.query (x, y)
      let bs ← queryRow x ys
      pure (b :: bs)) := by rfl

/-- Query the entries `M[x, y]` for every `x` in `X`, making `X.length` oracle queries. -/
def queryCol {n m : ℕ} : List (Fin n) → Fin m → ProbOracleComp (entrySpec n m) (List Bool)
  | [], _ => pure []
  | x :: xs, y => do
      let b ← ProbOracleComp.query (x, y)
      let bs ← queryCol xs y
      pure (b :: bs)

/-- Equation lemma for `queryCol` on the empty list. -/
@[simp]
theorem queryCol_nil {n m : ℕ} (y : Fin m) : queryCol (n := n) [] y = pure [] := by rfl

/-- Equation lemma for `queryCol` on `x :: xs`. -/
theorem queryCol_cons {n m : ℕ} (x : Fin n) (xs : List (Fin n)) (y : Fin m) :
    queryCol (x :: xs) y = (do
      let b ← ProbOracleComp.query (x, y)
      let bs ← queryCol xs y
      pure (b :: bs)) := by rfl

/-- Sub-loop searching up to `k` uniformly random rows for a new row to `st`. -/
def searchRow (n' m : ℕ) (st : SubmatrixState (n' + 1) m) :
    ℕ → ProbOracleComp (entrySpec (n' + 1) m)
      (Sum (Fin (n' + 1) × List Bool) (List (Fin (n' + 1) × List Bool)))
  | 0 => pure (Sum.inr [])
  | k + 1 => do
      let x ← ProbOracleComp.sample (ProbComp.unifFin n')
      let rbits ← queryRow x st.cols
      if isNewRowBits st rbits then
        pure (Sum.inl (x, rbits))
      else do
        match ← searchRow n' m st k with
        | Sum.inl found => pure (Sum.inl found)
        | Sum.inr rest => pure (Sum.inr ((x, rbits) :: rest))

/-- Equation lemma for `searchRow` at `0`. -/
@[simp]
theorem searchRow_zero (n' m : ℕ) (st : SubmatrixState (n' + 1) m) :
    searchRow n' m st 0 = pure (Sum.inr []) := by rfl

/-- Equation lemma for `searchRow` at `k + 1`. -/
theorem searchRow_succ (n' m : ℕ) (st : SubmatrixState (n' + 1) m) (k : ℕ) :
    searchRow n' m st (k + 1) = (do
      let x ← ProbOracleComp.sample (ProbComp.unifFin n')
      let rbits ← queryRow x st.cols
      if isNewRowBits st rbits then
        pure (Sum.inl (x, rbits))
      else do
        match ← searchRow n' m st k with
        | Sum.inl found => pure (Sum.inl found)
        | Sum.inr rest => pure (Sum.inr ((x, rbits) :: rest))) := by rfl

/-- Sub-loop searching up to `k` uniformly random columns for a new column to `st`. -/
def searchCol (n m' : ℕ) (st : SubmatrixState n (m' + 1)) :
    ℕ → ProbOracleComp (entrySpec n (m' + 1))
      (Sum (Fin (m' + 1) × List Bool) (List (Fin (m' + 1) × List Bool)))
  | 0 => pure (Sum.inr [])
  | k + 1 => do
      let y ← ProbOracleComp.sample (ProbComp.unifFin m')
      let cbits ← queryCol st.rows y
      if isNewColBits st cbits then
        pure (Sum.inl (y, cbits))
      else do
        match ← searchCol n m' st k with
        | Sum.inl found => pure (Sum.inl found)
        | Sum.inr rest => pure (Sum.inr ((y, cbits) :: rest))

/-- Equation lemma for `searchCol` at `0`. -/
@[simp]
theorem searchCol_zero (n m' : ℕ) (st : SubmatrixState n (m' + 1)) :
    searchCol n m' st 0 = pure (Sum.inr []) := by rfl

/-- Equation lemma for `searchCol` at `k + 1`. -/
theorem searchCol_succ (n m' : ℕ) (st : SubmatrixState n (m' + 1)) (k : ℕ) :
    searchCol n m' st (k + 1) = (do
      let y ← ProbOracleComp.sample (ProbComp.unifFin m')
      let cbits ← queryCol st.rows y
      if isNewColBits st cbits then
        pure (Sum.inl (y, cbits))
      else do
        match ← searchCol n m' st k with
        | Sum.inl found => pure (Sum.inl found)
        | Sum.inr rest => pure (Sum.inr ((y, cbits) :: rest))) := by rfl

/-- Sub-loop (steps 21–23 of Figure 1) testing paired failed draws `(x, rbits)` and `(y, cbits)` by
querying the single corner entry `(x, y)` per pair. -/
def searchPair {n m : ℕ} (st : SubmatrixState n m) :
    List (Fin n × List Bool) → List (Fin m × List Bool) →
      ProbOracleComp (entrySpec n m) (Option (Fin n × List Bool × Fin m × List Bool × Bool))
  | [], _ => pure none
  | _, [] => pure none
  | (x, rbits) :: xs, (y, cbits) :: ys => do
      let v ← ProbOracleComp.query (x, y)
      if isNewPairBits st rbits cbits v then
        pure (some (x, rbits, y, cbits, v))
      else
        searchPair st xs ys

/-- Equation lemma for `searchPair` on empty first list. -/
@[simp]
theorem searchPair_nil_left {n m : ℕ} (st : SubmatrixState n m)
    (ys : List (Fin m × List Bool)) : searchPair st [] ys = pure none := by rfl

/-- Equation lemma for `searchPair` on empty second list. -/
@[simp]
theorem searchPair_nil_right {n m : ℕ} (st : SubmatrixState n m)
    (xs : List (Fin n × List Bool)) : searchPair st xs [] = pure none := by
  cases xs <;> rfl

/-- Equation lemma for `searchPair` on nonempty lists. -/
theorem searchPair_cons {n m : ℕ} (st : SubmatrixState n m)
    (x : Fin n) (rbits : List Bool) (xs : List (Fin n × List Bool))
    (y : Fin m) (cbits : List Bool) (ys : List (Fin m × List Bool)) :
    searchPair st ((x, rbits) :: xs) ((y, cbits) :: ys) = (do
      let v ← ProbOracleComp.query (x, y)
      if isNewPairBits st rbits cbits v then
        pure (some (x, rbits, y, cbits, v))
      else
        searchPair st xs ys) := by rfl

/-- Main `While`-loop of `Adaptive-Test-Rank` (Figure 1, steps 2–25) with iteration fuel `fuel`. -/
noncomputable def adaptiveLoop (n' m' d s t : ℕ) :
    ℕ → SubmatrixState (n' + 1) (m' + 1) → MatrixTester (n' + 1) (m' + 1)
  | fuel, st =>
      if st.rows.length * st.cols.length > binomLe d s * 2 ^ d then
        pure false
      else if !hasSmallRank st s d then
        pure false
      else
        match fuel with
        | 0 => pure false
        | fuel' + 1 =>
            if st.rows.length ≥ st.cols.length then do
              match ← searchRow n' (m' + 1) st t with
              | Sum.inl (x, rbits) => adaptiveLoop n' m' d s t fuel' (st.addRow x rbits)
              | Sum.inr xs =>
                  match ← searchCol (n' + 1) m' st t with
                  | Sum.inl (y, cbits) => adaptiveLoop n' m' d s t fuel' (st.addCol y cbits)
                  | Sum.inr ys =>
                      match ← searchPair st xs ys with
                      | some (x, rbits, y, cbits, v) =>
                          adaptiveLoop n' m' d s t fuel' (st.addBoth x rbits y cbits v)
                      | none => pure true
            else do
              match ← searchCol (n' + 1) m' st t with
              | Sum.inl (y, cbits) => adaptiveLoop n' m' d s t fuel' (st.addCol y cbits)
              | Sum.inr ys =>
                  match ← searchRow n' (m' + 1) st t with
                  | Sum.inl (x, rbits) => adaptiveLoop n' m' d s t fuel' (st.addRow x rbits)
                  | Sum.inr xs =>
                      match ← searchPair st xs ys with
                      | some (x, rbits, y, cbits, v) =>
                          adaptiveLoop n' m' d s t fuel' (st.addBoth x rbits y cbits v)
                      | none => pure true

/-- Equation lemma for `adaptiveLoop` at fuel `0`. -/
theorem adaptiveLoop_zero (n' m' d s t : ℕ) (st : SubmatrixState (n' + 1) (m' + 1)) :
    adaptiveLoop n' m' d s t 0 st = pure false := by
  unfold adaptiveLoop
  split_ifs <;> rfl

/-- Equation lemma for `adaptiveLoop` at fuel `fuel' + 1`. -/
theorem adaptiveLoop_succ (n' m' d s t fuel' : ℕ) (st : SubmatrixState (n' + 1) (m' + 1)) :
    adaptiveLoop n' m' d s t (fuel' + 1) st =
      (if st.rows.length * st.cols.length > binomLe d s * 2 ^ d then
        pure false
      else if !hasSmallRank st s d then
        pure false
      else if st.rows.length ≥ st.cols.length then do
        match ← searchRow n' (m' + 1) st t with
        | Sum.inl (x, rbits) => adaptiveLoop n' m' d s t fuel' (st.addRow x rbits)
        | Sum.inr xs =>
            match ← searchCol (n' + 1) m' st t with
            | Sum.inl (y, cbits) => adaptiveLoop n' m' d s t fuel' (st.addCol y cbits)
            | Sum.inr ys =>
                match ← searchPair st xs ys with
                | some (x, rbits, y, cbits, v) =>
                    adaptiveLoop n' m' d s t fuel' (st.addBoth x rbits y cbits v)
                | none => pure true
      else do
        match ← searchCol (n' + 1) m' st t with
        | Sum.inl (y, cbits) => adaptiveLoop n' m' d s t fuel' (st.addCol y cbits)
        | Sum.inr ys =>
            match ← searchRow n' (m' + 1) st t with
            | Sum.inl (x, rbits) => adaptiveLoop n' m' d s t fuel' (st.addRow x rbits)
            | Sum.inr xs =>
                match ← searchPair st xs ys with
                | some (x, rbits, y, cbits, v) =>
                    adaptiveLoop n' m' d s t fuel' (st.addBoth x rbits y cbits v)
                | none => pure true) := by rfl

/-- Core `Adaptive-Test-Rank` algorithm (Figure 1, `main.tex:267-335`) on an `(n' + 1) × (m' + 1)`
matrix with trial parameter `t`. -/
noncomputable def adaptiveTestRankCore (n' m' d s t : ℕ) : MatrixTester (n' + 1) (m' + 1) := do
  let x₀ ← ProbOracleComp.sample (ProbComp.unifFin n')
  let y₀ ← ProbOracleComp.sample (ProbComp.unifFin m')
  let b₀ ← ProbOracleComp.query (x₀, y₀)
  adaptiveLoop n' m' d s t (binomLe d s * 2 ^ d) (SubmatrixState.init x₀ y₀ b₀)

/-- Equation lemma for `adaptiveTestRankCore`. -/
theorem adaptiveTestRankCore_eq (n' m' d s t : ℕ) :
    adaptiveTestRankCore n' m' d s t = (do
      let x₀ ← ProbOracleComp.sample (ProbComp.unifFin n')
      let y₀ ← ProbOracleComp.sample (ProbComp.unifFin m')
      let b₀ ← ProbOracleComp.query (x₀, y₀)
      adaptiveLoop n' m' d s t (binomLe d s * 2 ^ d) (SubmatrixState.init x₀ y₀ b₀)) := by rfl

/-! ### Non-adaptive `d = 0` tester (shared with `NonAdaptiveTester`) -/

/-- Non-adaptive tester for the zero-matrix property (`s`-binary rank `0`): samples `k` uniform
entry pairs independently, queries all `k` entries, and accepts iff every queried entry is `0`. -/
def zeroMatrixTester (n' m' k : ℕ) : MatrixTester (n' + 1) (m' + 1) :=
  Code.nonadaptive
    (OracleComp.replicateFin k (do
      let x ← ProbComp.unifFin n'
      let y ← ProbComp.unifFin m'
      pure (x, y)))
    (fun pairs i ↦ pairs i)
    (fun _ answers ↦ decide (∀ i : Fin k, answers i = false))

/-- `zeroMatrixTester` is a `k`-query non-adaptive matrix tester. -/
theorem isNonAdaptive_zeroMatrixTester (n' m' k : ℕ) :
    IsNonAdaptiveMatrixTester (zeroMatrixTester n' m' k) k :=
  isNonAdaptiveMatrixTester_iff.mpr
    ⟨Fin k → Fin (n' + 1) × Fin (m' + 1), _, _, _, rfl⟩

/-- `zeroMatrixTester` asks at most `k` queries on every run. -/
theorem isQueryBounded_zeroMatrixTester (n' m' k : ℕ) :
    (zeroMatrixTester n' m' k).IsQueryBounded k :=
  (isNonAdaptive_zeroMatrixTester n' m' k).isQueryBounded

/-- Evaluating `Code.nonadaptive` against `entryOracle M`. -/
theorem evalWith_nonadaptive {n m q : ℕ} {R : Type} (coins : ProbComp R)
    (Q : R → Fin q → Fin n × Fin m) (output : R → (Fin q → Bool) → Bool)
    (M : Matrix (Fin n) (Fin m) ℕ) :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (entryOracle M))
        (Code.nonadaptive coins Q output) =
      (ProbComp.eval coins).map
        (fun r ↦ output r (fun i ↦ decide (M (Q r i).1 (Q r i).2 = 1))) := by
  have hword : OracleComp.sumHandler ProbComp.unifOracle (entryOracle M) =
      Code.wordOracle (fun p : Fin n × Fin m ↦ decide (M p.1 p.2 = 1)) := by
    funext q
    cases q with
    | inl k => rfl
    | inr p => exact entryOracle_apply M p
  rw [hword, ← Code.decodeLaw_eq, Code.decodeLaw_nonadaptive]
  rfl

/-- Completeness of `zeroMatrixTester`: any zero matrix is accepted with probability `1`. -/
theorem acceptProb_zeroMatrixTester_eq_one {n' m' k : ℕ}
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ} (hM : M = 0) :
    acceptProb (zeroMatrixTester n' m' k) M = 1 := by
  subst hM
  rw [acceptProb_eq, zeroMatrixTester, evalWith_nonadaptive]
  have heq : (fun r : Fin k → Fin (n' + 1) × Fin (m' + 1) ↦ decide (∀ i : Fin k,
      decide ((0 : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) (r i).1 (r i).2 = 1) = false)) =
      Function.const _ true := by
    ext r; simp
  rw [heq, PMF.map_const, PMF.pure_apply_self, ENNReal.toReal_one]

/-- Soundness of `zeroMatrixTester`: any `(0, 1)`-matrix `ε`-far from `sBinaryRank M s ≤ 0` is
accepted with probability at most `(1 - ε) ^ k`. -/
theorem acceptProb_zeroMatrixTester_le {n' m' k s : ℕ} {ε : ℝ}
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ} (hM : IsZeroOne M)
    (hfar : IsFar M (fun H ↦ sBinaryRank H s ≤ 0) ε) :
    acceptProb (zeroMatrixTester n' m' k) M ≤ (1 - ε) ^ k := by
  classical
  have hzero_rank : sBinaryRank (0 : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) s ≤ 0 := by simp
  have hdist_gt : ε * ((n' + 1) * (m' + 1) : ℕ) < (matrixDist M 0 : ℝ) :=
    (isFar_iff M (fun H ↦ sBinaryRank H s ≤ 0) ε).mp hfar 0 isZeroOne_zero hzero_rank
  let S0 : Finset (Fin (n' + 1) × Fin (m' + 1)) :=
    Finset.univ.filter fun p ↦ decide (M p.1 p.2 = 1) = false
  let S1 : Finset (Fin (n' + 1) × Fin (m' + 1)) :=
    Finset.univ.filter fun p ↦ M p.1 p.2 ≠ 0
  have hdist_S1 : matrixDist M 0 = S1.card := by
    rw [matrixDist_eq_ncard, ← Set.ncard_coe_finset S1]
    congr 1; ext p; simp [S1]
  have hS0_compl : S0.card + matrixDist M 0 = (n' + 1) * (m' + 1) := by
    rw [hdist_S1]
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_false_iff_not] at hp0 hp1
      rcases hM.apply p.1 p.2 with h0 | h1
      · exact hp1 h0
      · exact hp0 h1
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, S0, S1, Finset.mem_filter, true_and,
        decide_eq_false_iff_not]
      rcases hM.apply p.1 p.2 with h0 | h1
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard.symm
  have hsingle : ProbComp.eval (do
      let x ← ProbComp.unifFin n'
      let y ← ProbComp.unifFin m'
      pure (x, y)) = Probability.PMF.uniformOfFintype (Fin (n' + 1) × Fin (m' + 1)) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure]
    change ((Probability.PMF.uniformOfFintype (Fin (n' + 1))).bind fun x ↦
      (Probability.PMF.uniformOfFintype (Fin (m' + 1))).map fun y ↦ (x, y)) = _
    exact Probability.PMF.uniformOfFintype_prod _ _
  have hcoins : ProbComp.eval (OracleComp.replicateFin k (do
      let x ← ProbComp.unifFin n'
      let y ← ProbComp.unifFin m'
      pure (x, y))) =
      Probability.PMF.uniformOfFintype (Fin k → Fin (n' + 1) × Fin (m' + 1)) := by
    rw [ProbComp.eval_replicateFin, hsingle]
    exact Probability.PMF.pi_uniformOfFintype
  rw [acceptProb_eq, zeroMatrixTester, evalWith_nonadaptive, hcoins, PMF.map_apply]
  have hsum_enn : (∑' r : Fin k → Fin (n' + 1) × Fin (m' + 1),
      if (∀ i : Fin k, decide (M (r i).1 (r i).2 = 1) = false) then
        Probability.PMF.uniformOfFintype (Fin k → Fin (n' + 1) × Fin (m' + 1)) r
      else 0) =
      (((S0.card : ℕ) : ℝ≥0∞) ^ k) * ((((n' + 1) * (m' + 1) : ℕ) : ℝ≥0∞) ^ k)⁻¹ := by
    rw [tsum_fintype]
    have hcard_fn : (Finset.univ.filter fun r : Fin k → Fin (n' + 1) × Fin (m' + 1) ↦
        ∀ i : Fin k, r i ∈ S0).card = S0.card ^ k := by
      have heq : (Finset.univ.filter fun r : Fin k → Fin (n' + 1) × Fin (m' + 1) ↦
          ∀ i : Fin k, r i ∈ S0) = Fintype.piFinset (fun _ : Fin k ↦ S0) := by
        ext r; simp
      rw [heq, Fintype.card_piFinset]
      simp
    have hterm : ∀ r : Fin k → Fin (n' + 1) × Fin (m' + 1),
        (if (∀ i : Fin k, decide (M (r i).1 (r i).2 = 1) = false) then
          Probability.PMF.uniformOfFintype (Fin k → Fin (n' + 1) × Fin (m' + 1)) r else 0) =
        if (∀ i : Fin k, r i ∈ S0) then ((((n' + 1) * (m' + 1) : ℕ) : ℝ≥0∞) ^ k)⁻¹ else 0 := by
      intro r
      rw [Probability.PMF.uniformOfFintype_apply]
      have hcard_pi : Fintype.card (Fin k → Fin (n' + 1) × Fin (m' + 1)) =
          ((n' + 1) * (m' + 1)) ^ k := by
        simp
      rw [hcard_pi, Nat.cast_pow]
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, hcard_fn, nsmul_eq_mul, Nat.cast_pow]
  have hgoal_le : (∑' a : Fin k → Fin (n' + 1) × Fin (m' + 1),
      if (∀ i : Fin k, decide (M (a i).1 (a i).2 = 1) = false) then
        Probability.PMF.uniformOfFintype (Fin k → Fin (n' + 1) × Fin (m' + 1)) a
      else 0).toReal ≤ (1 - ε) ^ k := by
    rw [hsum_enn, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← inv_pow, ← mul_pow, ← div_eq_mul_inv]
    have hnm_pos : (0 : ℝ) < ((n' + 1) * (m' + 1) : ℕ) := by positivity
    have hfrac_le : (S0.card : ℝ) / ((n' + 1) * (m' + 1) : ℕ) ≤ 1 - ε := by
      rw [div_le_iff₀ hnm_pos]
      have hS0_real : (S0.card : ℝ) + (matrixDist M 0 : ℝ) = ((n' + 1) * (m' + 1) : ℕ) := by
        exact_mod_cast hS0_compl
      linarith
    exact pow_le_pow_left₀ (by positivity) hfrac_le k
  refine le_trans (le_of_eq (congrArg ENNReal.toReal ?_)) hgoal_le
  congr 1; ext a
  simp only [eq_comm (a := true), decide_eq_true_eq]

/-- `zeroMatrixTester` with `k = ⌈2 / ε⌉` is a one-sided non-adaptive tester for
`sBinaryRank M s ≤ 0`. -/
theorem isOneSidedMatrixTester_zeroMatrixTester (n' m' s : ℕ) (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    IsOneSidedMatrixTester (zeroMatrixTester n' m' (Nat.ceil (2 / ε)))
      (fun M ↦ sBinaryRank M s ≤ 0) ε (Nat.ceil (2 / ε)) where
  queryBounded := isQueryBounded_zeroMatrixTester n' m' (Nat.ceil (2 / ε))
  accept M hM hrank := by
    have h0 : M = 0 := (hM.sBinaryRank_eq_zero_iff hs).mp (Nat.le_zero.mp hrank)
    exact acceptProb_zeroMatrixTester_eq_one h0
  reject M hM hfar := by
    have hle := acceptProb_zeroMatrixTester_le (k := Nat.ceil (2 / ε)) hM hfar
    have hε1 : ε < 1 := by
      have hdist := (isFar_iff M (fun H ↦ sBinaryRank H s ≤ 0) ε).mp hfar 0 isZeroOne_zero
        (by simp)
      have hle_nm : (matrixDist M 0 : ℝ) ≤ ((n' + 1) * (m' + 1) : ℕ) := by
        exact_mod_cast matrixDist_le_mul M 0
      have hpos : (0 : ℝ) < ((n' + 1) * (m' + 1) : ℕ) := by positivity
      nlinarith
    have hk : 2 ≤ ε * (Nat.ceil (2 / ε) : ℝ) := by
      have hceil : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil (2 / ε)
      have hmul := mul_le_mul_of_nonneg_left hceil hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at hmul
    exact hle.trans (Real.pow_le_one_third (by linarith) le_rfl hk)

/-! ### Query complexity of `Adaptive-Test-Rank`: repaired upper bound -/

/-- `queryRow x Y` makes at most `Y.length` oracle queries. -/
theorem isQueryBounded_queryRow {n m : ℕ} (x : Fin n) (Y : List (Fin m)) :
    (queryRow x Y).IsQueryBounded Y.length := by
  induction Y with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons y ys ih =>
      exact ((ProbOracleComp.IsQueryBounded.query (x, y)).bind fun _ ↦
        ih.bind fun _ ↦ OracleComp.IsCostBounded.pure _ 0).mono (by simp; omega)

/-- `queryCol X y` makes at most `X.length` oracle queries. -/
theorem isQueryBounded_queryCol {n m : ℕ} (X : List (Fin n)) (y : Fin m) :
    (queryCol X y).IsQueryBounded X.length := by
  induction X with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons x xs ih =>
      exact ((ProbOracleComp.IsQueryBounded.query (x, y)).bind fun _ ↦
        ih.bind fun _ ↦ OracleComp.IsCostBounded.pure _ 0).mono (by simp; omega)

/-- `searchRow st k` makes at most `k * st.cols.length` oracle queries. -/
theorem isQueryBounded_searchRow (n' m : ℕ) (st : SubmatrixState (n' + 1) m) (k : ℕ) :
    (searchRow n' m st k).IsQueryBounded (k * st.cols.length) := by
  induction k with
  | zero => simpa using (OracleComp.IsCostBounded.pure (Sum.inr []) 0 :
      (searchRow n' m st 0).IsQueryBounded 0)
  | succ k ih =>
      have hstep : 0 + (st.cols.length + k * st.cols.length) ≤ (k + 1) * st.cols.length := by
        rw [Nat.succ_mul]; omega
      refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun x ↦
        (isQueryBounded_queryRow x st.cols).bind fun rbits ↦ ?_).mono hstep
      split_ifs
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      · exact (ih.bind fun res ↦ by cases res <;> exact OracleComp.IsCostBounded.pure _ 0).mono
          (by omega)

/-- `searchCol st k` makes at most `k * st.rows.length` oracle queries. -/
theorem isQueryBounded_searchCol (n m' : ℕ) (st : SubmatrixState n (m' + 1)) (k : ℕ) :
    (searchCol n m' st k).IsQueryBounded (k * st.rows.length) := by
  induction k with
  | zero => simpa using (OracleComp.IsCostBounded.pure (Sum.inr []) 0 :
      (searchCol n m' st 0).IsQueryBounded 0)
  | succ k ih =>
      have hstep : 0 + (st.rows.length + k * st.rows.length) ≤ (k + 1) * st.rows.length := by
        rw [Nat.succ_mul]; omega
      refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun y ↦
        (isQueryBounded_queryCol st.rows y).bind fun cbits ↦ ?_).mono hstep
      split_ifs
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      · exact (ih.bind fun res ↦ by cases res <;> exact OracleComp.IsCostBounded.pure _ 0).mono
          (by omega)

/-- `searchPair st xs ys` makes at most `xs.length` oracle queries. -/
theorem isQueryBounded_searchPair {n m : ℕ} (st : SubmatrixState n m)
    (xs : List (Fin n × List Bool)) (ys : List (Fin m × List Bool)) :
    (searchPair st xs ys).IsQueryBounded xs.length := by
  induction xs generalizing ys with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons p xs ih =>
      cases ys with
      | nil => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      | cons q ys =>
          have hcont : ∀ v : Bool, (if isNewPairBits st p.2 q.2 v then
              (pure (some (p.1, p.2, q.1, q.2, v)) : ProbOracleComp (entrySpec n m) _)
            else searchPair st xs ys).IsQueryBounded xs.length := fun v ↦ by
            split_ifs
            · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
            · exact ih ys
          exact ((ProbOracleComp.IsQueryBounded.query (p.1, q.1)).bind hcont).mono
            (by simp; omega)

/-- Every `Sum.inr xs` output reachable from `searchRow st k` has length `k`. -/
private theorem searchRow_inr_length {n' m : ℕ} {st : SubmatrixState (n' + 1) m} {k : ℕ} :
    ∀ {xs}, Sum.inr xs ∈ (searchRow n' m st k).support → xs.length = k := by
  induction k with
  | zero =>
      intro xs h
      have heq := OracleComp.eq_of_mem_supportWith_pure h
      cases heq
      rfl
  | succ k ih =>
      intro xs h
      rw [searchRow_succ, OracleComp.support, OracleComp.supportWith_bind] at h
      simp only [Set.mem_iUnion, exists_prop] at h
      obtain ⟨x, _, h⟩ := h
      rw [OracleComp.supportWith_bind] at h
      simp only [Set.mem_iUnion, exists_prop] at h
      obtain ⟨rbits, _, hif⟩ := h
      split_ifs at hif with hnew
      · exact absurd (OracleComp.eq_of_mem_supportWith_pure hif) (by simp)
      · rw [OracleComp.supportWith_bind] at hif
        simp only [Set.mem_iUnion, exists_prop] at hif
        obtain ⟨res, hres, hlast⟩ := hif
        cases res with
        | inl found => exact absurd (OracleComp.eq_of_mem_supportWith_pure hlast) (by simp)
        | inr rest =>
            have heq := OracleComp.eq_of_mem_supportWith_pure hlast
            cases heq
            simp [ih hres]

/-- Budget helper for the inductive query bound of `adaptiveLoop`. -/
private def loopQueryBudget (B t a b : ℕ) : ℕ :=
  if a * b ≤ B then (3 * B + 2 - 2 * (a * b)) * t else 0

/-- Strengthening `IsQueryBounded` using the support of the first sub-computation. -/
private theorem isQueryBounded_bind_of_support {Query : Type} {spec : Query → Type} {α β : Type}
    {prog : ProbOracleComp spec α} {next : α → ProbOracleComp spec β} {q₁ q₂ : ℕ}
    (h₁ : prog.IsQueryBounded q₁) (h₂ : ∀ a ∈ prog.support, (next a).IsQueryBounded q₂) :
    (prog >>= next).IsQueryBounded (q₁ + q₂) := by
  induction h₁ with
  | pure a n =>
      exact (h₂ a rfl).mono (by omega)
  | liftBind q cont n _ ih =>
      rw [bind_assoc]
      have hcomm : n + Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) q + q₂ =
          (n + q₂) + Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) q := by omega
      rw [hcomm]
      refine .liftBind q (fun r ↦ cont r >>= next) (n + q₂) fun r ↦ ?_
      refine ih r fun a ha ↦ h₂ a ?_
      rw [OracleComp.support, OracleComp.supportWith_bind]
      exact Set.mem_iUnion₂.mpr ⟨r, by simp, ha⟩

private theorem mul_sub_le_mul {N k t : ℕ} (hk : k ≤ N) : t * k + (N - k) * t ≤ N * t := by
  calc t * k + (N - k) * t = (k + (N - k)) * t := by ring
    _ ≤ N * t := Nat.mul_le_mul_right t (by omega)

private theorem budget_ge_steps {B a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ B)
    (hge : b ≤ a) :
    b ≤ 3 * B + 2 - 2 * (a * b) ∧
      a ≤ 3 * B + 2 - 2 * (a * b) - b ∧
      1 ≤ 3 * B + 2 - 2 * (a * b) - b - a ∧
      ((a + 1) * b ≤ B →
        3 * B + 2 - 2 * ((a + 1) * b) ≤ 3 * B + 2 - 2 * (a * b) - b) ∧
      (a * (b + 1) ≤ B →
        3 * B + 2 - 2 * (a * (b + 1)) ≤ 3 * B + 2 - 2 * (a * b) - b - a) ∧
      ((a + 1) * (b + 1) ≤ B →
        3 * B + 2 - 2 * ((a + 1) * (b + 1)) ≤ 3 * B + 2 - 2 * (a * b) - b - a - 1) := by
  have hsum : a + b ≤ B + 1 := by nlinarith
  have h1 : (a + 1) * b = a * b + b := by ring
  have h2 : a * (b + 1) = a * b + a := by ring
  have h3 : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
  refine ⟨by omega, by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩

private theorem budget_lt_steps {B a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ B)
    (hlt : a < b) :
    a ≤ 3 * B + 2 - 2 * (a * b) ∧
      b ≤ 3 * B + 2 - 2 * (a * b) - a ∧
      1 ≤ 3 * B + 2 - 2 * (a * b) - a - b ∧
      (a * (b + 1) ≤ B →
        3 * B + 2 - 2 * (a * (b + 1)) ≤ 3 * B + 2 - 2 * (a * b) - a) ∧
      ((a + 1) * b ≤ B →
        3 * B + 2 - 2 * ((a + 1) * b) ≤ 3 * B + 2 - 2 * (a * b) - a - b) ∧
      ((a + 1) * (b + 1) ≤ B →
        3 * B + 2 - 2 * ((a + 1) * (b + 1)) ≤ 3 * B + 2 - 2 * (a * b) - a - b - 1) := by
  have hsum : a + b ≤ B + 1 := by nlinarith
  have h1 : (a + 1) * b = a * b + b := by ring
  have h2 : a * (b + 1) = a * b + a := by ring
  have h3 : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
  refine ⟨by omega, by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩

/-- Inductive worst-case query bound on `adaptiveLoop`. -/
private theorem isQueryBounded_adaptiveLoop (n' m' d s t : ℕ) (fuel : ℕ)
    (st : SubmatrixState (n' + 1) (m' + 1)) (ha : 1 ≤ st.rows.length) (hb : 1 ≤ st.cols.length) :
    (adaptiveLoop n' m' d s t fuel st).IsQueryBounded
      (loopQueryBudget (binomLe d s * 2 ^ d) t st.rows.length st.cols.length) := by
  set B := binomLe d s * 2 ^ d
  induction fuel generalizing st with
  | zero =>
      rw [adaptiveLoop_zero]
      exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  | succ fuel' ih =>
      rw [adaptiveLoop_succ]
      split_ifs with hgt hrank hge
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      · set a := st.rows.length
        set b := st.cols.length
        have hab : a * b ≤ B := Nat.le_of_not_lt hgt
        rw [show loopQueryBudget B t a b = (3 * B + 2 - 2 * (a * b)) * t by
          simp [loopQueryBudget, hab]]
        obtain ⟨hb_le, ha_le, h1_le, hrow_next, hcol_next, hboth_next⟩ :=
          budget_ge_steps ha hb hab hge
        refine (isQueryBounded_bind_of_support (q₂ := (3 * B + 2 - 2 * (a * b) - b) * t)
          (isQueryBounded_searchRow n' (m' + 1) st t) fun res hres ↦ ?_).mono
            (mul_sub_le_mul hb_le)
        cases res with
        | inl found =>
            refine (ih (st.addRow found.1 found.2) (by simp) (by simpa)).mono ?_
            simp only [SubmatrixState.addRow_rows, SubmatrixState.addRow_cols, loopQueryBudget,
              List.length_cons]
            split_ifs with hnext
            · exact Nat.mul_le_mul_right t (hrow_next hnext)
            · exact Nat.zero_le _
        | inr xs =>
            have hxs_len : xs.length = t := searchRow_inr_length hres
            refine (isQueryBounded_bind_of_support (q₂ := (3 * B + 2 - 2 * (a * b) - b - a) * t)
              (isQueryBounded_searchCol (n' + 1) m' st t) fun res₂ _ ↦ ?_).mono
                (mul_sub_le_mul ha_le)
            cases res₂ with
            | inl found =>
                refine (ih (st.addCol found.1 found.2) (by simpa) (by simp)).mono ?_
                simp only [SubmatrixState.addCol_rows, SubmatrixState.addCol_cols, loopQueryBudget,
                  List.length_cons]
                split_ifs with hnext
                · exact Nat.mul_le_mul_right t (hcol_next hnext)
                · exact Nat.zero_le _
            | inr ys =>
                refine (isQueryBounded_bind_of_support
                  (q₂ := (3 * B + 2 - 2 * (a * b) - b - a - 1) * t)
                  (isQueryBounded_searchPair st xs ys) fun res₃ _ ↦ ?_).mono
                    (by rw [hxs_len]; simpa [Nat.mul_one] using mul_sub_le_mul (t := t) h1_le)
                cases res₃ with
                | some p =>
                    refine (ih (st.addBoth p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
                      (by simp) (by simp)).mono ?_
                    simp only [SubmatrixState.addBoth_rows, SubmatrixState.addBoth_cols,
                      loopQueryBudget, List.length_cons]
                    split_ifs with hnext
                    · exact Nat.mul_le_mul_right t (hboth_next hnext)
                    · exact Nat.zero_le _
                | none => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      · set a := st.rows.length
        set b := st.cols.length
        have hab : a * b ≤ B := Nat.le_of_not_lt hgt
        have hlt : a < b := Nat.lt_of_not_ge hge
        rw [show loopQueryBudget B t a b = (3 * B + 2 - 2 * (a * b)) * t by
          simp [loopQueryBudget, hab]]
        obtain ⟨ha_le, hb_le, h1_le, hcol_next, hrow_next, hboth_next⟩ :=
          budget_lt_steps ha hb hab hlt
        refine (isQueryBounded_bind_of_support (q₂ := (3 * B + 2 - 2 * (a * b) - a) * t)
          (isQueryBounded_searchCol (n' + 1) m' st t) fun res _ ↦ ?_).mono
            (mul_sub_le_mul ha_le)
        cases res with
        | inl found =>
            refine (ih (st.addCol found.1 found.2) (by simpa) (by simp)).mono ?_
            simp only [SubmatrixState.addCol_rows, SubmatrixState.addCol_cols, loopQueryBudget,
              List.length_cons]
            split_ifs with hnext
            · exact Nat.mul_le_mul_right t (hcol_next hnext)
            · exact Nat.zero_le _
        | inr ys =>
            refine (isQueryBounded_bind_of_support (q₂ := (3 * B + 2 - 2 * (a * b) - a - b) * t)
              (isQueryBounded_searchRow n' (m' + 1) st t) fun res₂ hres₂ ↦ ?_).mono
                (mul_sub_le_mul hb_le)
            cases res₂ with
            | inl found =>
                refine (ih (st.addRow found.1 found.2) (by simp) (by simpa)).mono ?_
                simp only [SubmatrixState.addRow_rows, SubmatrixState.addRow_cols, loopQueryBudget,
                  List.length_cons]
                split_ifs with hnext
                · exact Nat.mul_le_mul_right t (hrow_next hnext)
                · exact Nat.zero_le _
            | inr xs =>
                have hxs_len : xs.length = t := searchRow_inr_length hres₂
                refine (isQueryBounded_bind_of_support
                  (q₂ := (3 * B + 2 - 2 * (a * b) - a - b - 1) * t)
                  (isQueryBounded_searchPair st xs ys) fun res₃ _ ↦ ?_).mono
                    (by rw [hxs_len]; simpa [Nat.mul_one] using mul_sub_le_mul (t := t) h1_le)
                cases res₃ with
                | some p =>
                    refine (ih (st.addBoth p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
                      (by simp) (by simp)).mono ?_
                    simp only [SubmatrixState.addBoth_rows, SubmatrixState.addBoth_cols,
                      loopQueryBudget, List.length_cons]
                    split_ifs with hnext
                    · exact Nat.mul_le_mul_right t (hboth_next hnext)
                    · exact Nat.zero_le _
                | none => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

/-- **Repaired Query Complexity Lemma (`main.tex:346-383`)**: `Adaptive-Test-Rank` with trial
parameter `t` makes at most `3 * \binom{d}{\le s} * 2 ^ d * t + 1` matrix-entry queries on every
execution path. -/
theorem isQueryBounded_adaptiveTestRankCore (n' m' d s t : ℕ) :
    (adaptiveTestRankCore n' m' d s t).IsQueryBounded
      (3 * (binomLe d s * 2 ^ d) * t + 1) := by
  have hB : 1 ≤ binomLe d s * 2 ^ d := binomLe_mul_two_pow_pos d s
  have hloop : ∀ x₀ y₀ b₀,
      (adaptiveLoop n' m' d s t (binomLe d s * 2 ^ d)
        (SubmatrixState.init x₀ y₀ b₀)).IsQueryBounded (3 * (binomLe d s * 2 ^ d) * t) := by
    intro x₀ y₀ b₀
    refine (isQueryBounded_adaptiveLoop n' m' d s t (binomLe d s * 2 ^ d)
      (SubmatrixState.init x₀ y₀ b₀) (by simp) (by simp)).mono ?_
    simp only [SubmatrixState.init_rows, SubmatrixState.init_cols, List.length_singleton,
      loopQueryBudget, Nat.mul_one, hB, ite_true]
    have hsub : 3 * (binomLe d s * 2 ^ d) + 2 - 2 * 1 = 3 * (binomLe d s * 2 ^ d) := by omega
    rw [hsub]
  have hcore : (adaptiveTestRankCore n' m' d s t).IsQueryBounded
      (0 + (0 + (1 + 3 * (binomLe d s * 2 ^ d) * t))) :=
    (ProbOracleComp.IsQueryBounded.sample _).bind fun x₀ ↦
      (ProbOracleComp.IsQueryBounded.sample _).bind fun y₀ ↦
        (ProbOracleComp.IsQueryBounded.query (x₀, y₀)).bind fun b₀ ↦
          hloop x₀ y₀ b₀
  exact hcore.mono (by omega)

/-! ### State invariant `StateInv` (**Distinctness Claim**, `main.tex:398-405`) -/

private theorem updateRowEntries_map {n m : ℕ} (entries : Fin n → Fin m → Bool) (x : Fin n)
    (Y : List (Fin m)) (f : Fin m → Bool) (i : Fin n) (j : Fin m) :
    updateRowEntries entries x Y (Y.map f) i j =
      if i = x ∧ j ∈ Y then f j else entries i j := by
  induction Y with
  | nil => simp [updateRowEntries]
  | cons y ys ih =>
      simp only [List.map_cons, updateRowEntries, ih, List.mem_cons]
      by_cases hix : i = x
      · by_cases hjy : j = y
        · subst hjy; simp [hix]
        · simp [hix, hjy]
      · simp [hix]

private theorem updateColEntries_map {n m : ℕ} (entries : Fin n → Fin m → Bool) (y : Fin m)
    (X : List (Fin n)) (f : Fin n → Bool) (i : Fin n) (j : Fin m) :
    updateColEntries entries y X (X.map f) i j =
      if i ∈ X ∧ j = y then f i else entries i j := by
  induction X with
  | nil => simp [updateColEntries]
  | cons x xs ih =>
      simp only [List.map_cons, updateColEntries, ih, List.mem_cons]
      by_cases hjy : j = y
      · by_cases hix : i = x
        · subst hix; simp [hjy]
        · simp [hix, hjy]
      · simp [hjy]

/-- Loop invariant for `Adaptive-Test-Rank` (**Distinctness Claim**, `main.tex:398-405`): `st.rows`
and `st.cols` are nonempty duplicate-free lists whose submatrix `M[X, Y]` has distinct rows and
distinct columns, and `st.entries` agrees with `M` on `X × Y`. -/
structure StateInv {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (st : SubmatrixState n m) : Prop where
  /-- No duplicate row indices in `st.rows`. -/
  rows_nodup : st.rows.Nodup
  /-- No duplicate column indices in `st.cols`. -/
  cols_nodup : st.cols.Nodup
  /-- At least one row selected. -/
  rows_pos : 1 ≤ st.rows.length
  /-- At least one column selected. -/
  cols_pos : 1 ≤ st.cols.length
  /-- Distinct rows on `M[X, Y]`. -/
  distinct_rows : HasDistinctRowsOn M st.rows.toFinset st.cols.toFinset
  /-- Distinct columns on `M[X, Y]`. -/
  distinct_cols : HasDistinctColsOn M st.rows.toFinset st.cols.toFinset
  /-- Cached entries match `M` on `X × Y`. -/
  agrees : ∀ x ∈ st.rows, ∀ y ∈ st.cols, st.entries x y = decide (M x y = 1)

/-- Initial `1 × 1` state satisfies `StateInv`. -/
theorem StateInv.init {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (x₀ : Fin n) (y₀ : Fin m) :
    StateInv M (SubmatrixState.init x₀ y₀ (decide (M x₀ y₀ = 1))) where
  rows_nodup := by simp [SubmatrixState.init]
  cols_nodup := by simp [SubmatrixState.init]
  rows_pos := by simp [SubmatrixState.init]
  cols_pos := by simp [SubmatrixState.init]
  distinct_rows := (hasDistinctRowsOn_iff _ _ _).mpr fun x₁ hx₁ x₂ hx₂ _ ↦ by
    simp only [SubmatrixState.init_rows, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      Finset.mem_singleton] at hx₁ hx₂
    rw [hx₁, hx₂]
  distinct_cols := (hasDistinctColsOn_iff _ _ _).mpr fun y₁ hy₁ y₂ hy₂ _ ↦ by
    simp only [SubmatrixState.init_cols, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      Finset.mem_singleton] at hy₁ hy₂
    rw [hy₁, hy₂]
  agrees := fun x hx y hy ↦ by
    simp only [SubmatrixState.init_rows, SubmatrixState.init_cols, List.mem_singleton] at hx hy
    rw [hx, hy]
    simp [SubmatrixState.init]

private theorem decide_eq_one_iff_eq {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ} (hM : IsZeroOne M)
    (x₁ x₂ : Fin n) (y₁ y₂ : Fin m) :
    decide (M x₁ y₁ = 1) = decide (M x₂ y₂ = 1) ↔ M x₁ y₁ = M x₂ y₂ := by
  rcases hM.apply x₁ y₁ with h1 | h1 <;> rcases hM.apply x₂ y₂ with h2 | h2 <;> simp [h1, h2]

/-- `isNewRowBits` faithfully decides `IsNewRow` under `StateInv`. -/
theorem isNewRowBits_iff {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ} (hM : IsZeroOne M)
    {st : SubmatrixState n m} (hinv : StateInv M st) (x : Fin n) :
    isNewRowBits st (rowBitsOf M st.cols x) = true ↔
      IsNewRow M st.rows.toFinset st.cols.toFinset x := by
  rw [isNewRowBits, decide_eq_true_eq, isNewRow_iff]
  constructor
  · intro h x' hx'
    have hx'L : x' ∈ st.rows := List.mem_toFinset.mp hx'
    have hne := h x' hx'L
    by_contra hall
    push Not at hall
    apply hne
    refine List.map_congr_left fun y hy ↦ ?_
    rw [hinv.agrees x' hx'L y hy, decide_eq_one_iff_eq hM]
    exact hall y (List.mem_toFinset.mpr hy)
  · intro h x' hx' heq
    obtain ⟨y, hy, hne⟩ := h x' (List.mem_toFinset.mpr hx')
    have hyL : y ∈ st.cols := List.mem_toFinset.mp hy
    obtain ⟨idx, hidx⟩ := List.get_of_mem hyL
    have hget := congrArg (fun l : List Bool ↦ l[idx.1]?) heq
    simp only [rowBitsOf, List.getElem?_map, List.getElem?_eq_getElem idx.isLt, Option.map_some,
      Option.some.injEq] at hget
    change decide (M x (st.cols.get idx) = 1) = st.entries x' (st.cols.get idx) at hget
    rw [hidx, hinv.agrees x' hx' y hyL, decide_eq_one_iff_eq hM] at hget
    exact hne hget

/-- `isNewColBits` faithfully decides `IsNewCol` under `StateInv`. -/
theorem isNewColBits_iff {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ} (hM : IsZeroOne M)
    {st : SubmatrixState n m} (hinv : StateInv M st) (y : Fin m) :
    isNewColBits st (colBitsOf M st.rows y) = true ↔
      IsNewCol M st.rows.toFinset st.cols.toFinset y := by
  rw [isNewColBits, decide_eq_true_eq, isNewCol_iff]
  constructor
  · intro h y' hy'
    have hy'L : y' ∈ st.cols := List.mem_toFinset.mp hy'
    have hne := h y' hy'L
    by_contra hall
    push Not at hall
    apply hne
    refine List.map_congr_left fun x hx ↦ ?_
    rw [hinv.agrees x hx y' hy'L, decide_eq_one_iff_eq hM]
    exact hall x (List.mem_toFinset.mpr hx)
  · intro h y' hy' heq
    obtain ⟨x, hx, hne⟩ := h y' (List.mem_toFinset.mpr hy')
    have hxL : x ∈ st.rows := List.mem_toFinset.mp hx
    obtain ⟨idx, hidx⟩ := List.get_of_mem hxL
    have hget := congrArg (fun l : List Bool ↦ l[idx.1]?) heq
    simp only [colBitsOf, List.getElem?_map, List.getElem?_eq_getElem idx.isLt, Option.map_some,
      Option.some.injEq] at hget
    change decide (M (st.rows.get idx) y = 1) = st.entries (st.rows.get idx) y' at hget
    rw [hidx, hinv.agrees x hxL y' hy', decide_eq_one_iff_eq hM] at hget
    exact hne hget

/-- `isNewPairBits` faithfully decides `IsNewRow M X (insert y Y) x` under `StateInv`. -/
theorem isNewPairBits_iff {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ} (hM : IsZeroOne M)
    {st : SubmatrixState n m} (hinv : StateInv M st) (x : Fin n) (y : Fin m) :
    isNewPairBits st (rowBitsOf M st.cols x) (colBitsOf M st.rows y) (decide (M x y = 1)) = true ↔
      IsNewRow M st.rows.toFinset (insert y st.cols.toFinset) x := by
  have hzip : st.rows.zip (colBitsOf M st.rows y) =
      st.rows.map fun x' ↦ (x', decide (M x' y = 1)) := by
    unfold colBitsOf
    induction st.rows with
    | nil => rfl
    | cons a as ih => simp [ih]
  rw [isNewPairBits, decide_eq_true_eq, hzip, isNewRow_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h x' hx'
    have hx'L : x' ∈ st.rows := List.mem_toFinset.mp hx'
    rcases h x' hx'L with hrow | hval
    · by_contra hall
      push Not at hall
      apply hrow
      refine List.map_congr_left fun y' hy' ↦ ?_
      rw [hinv.agrees x' hx'L y' hy', decide_eq_one_iff_eq hM]
      exact hall y' (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hy'))
    · refine ⟨y, Finset.mem_insert_self y _, fun heq ↦ hval ?_⟩
      exact (decide_eq_one_iff_eq hM x x' y y).mpr heq
  · intro h x' hx'
    obtain ⟨y', hy', hne⟩ := h x' (List.mem_toFinset.mpr hx')
    rcases Finset.mem_insert.mp hy' with rfl | hy'L
    · exact Or.inr fun heq ↦ hne ((decide_eq_one_iff_eq hM x x' y' y').mp heq)
    · left
      intro heq
      have hy'M : y' ∈ st.cols := List.mem_toFinset.mp hy'L
      obtain ⟨idx, hidx⟩ := List.get_of_mem hy'M
      have hget := congrArg (fun l : List Bool ↦ l[idx.1]?) heq
      simp only [rowBitsOf, List.getElem?_map, List.getElem?_eq_getElem idx.isLt, Option.map_some,
        Option.some.injEq] at hget
      change decide (M x (st.cols.get idx) = 1) = st.entries x' (st.cols.get idx) at hget
      rw [hidx, hinv.agrees x' hx' y' hy'M, decide_eq_one_iff_eq hM] at hget
      exact hne hget

/-- **Distinctness Claim (`main.tex:398-405`)**, row extension step: adding a new row preserves
`StateInv`. -/
theorem StateInv.addRow {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ}
    {st : SubmatrixState n m} (hinv : StateInv M st) {x : Fin n}
    (hnew : IsNewRow M st.rows.toFinset st.cols.toFinset x) :
    StateInv M (st.addRow x (rowBitsOf M st.cols x)) where
  rows_nodup := List.nodup_cons.mpr ⟨fun hx ↦ not_isNewRow_of_mem M st.cols.toFinset
    (List.mem_toFinset.mpr hx) hnew, hinv.rows_nodup⟩
  cols_nodup := hinv.cols_nodup
  rows_pos := by simp
  cols_pos := hinv.cols_pos
  distinct_rows := (hasDistinctRowsOn_iff _ _ _).mpr fun x₁ hx₁ x₂ hx₂ hall ↦ by
    simp only [SubmatrixState.addRow_rows, List.toFinset_cons, Finset.mem_insert] at hx₁ hx₂
    simp only [SubmatrixState.addRow_cols] at hall
    rcases hx₁ with rfl | hx₁ <;> rcases hx₂ with rfl | hx₂
    · rfl
    · obtain ⟨y, hy, hne⟩ := (isNewRow_iff _ _ _ _).mp hnew x₂ hx₂
      exact False.elim (hne (hall y hy))
    · obtain ⟨y, hy, hne⟩ := (isNewRow_iff _ _ _ _).mp hnew x₁ hx₁
      exact False.elim (hne (hall y hy).symm)
    · exact (hasDistinctRowsOn_iff _ _ _).mp hinv.distinct_rows x₁ hx₁ x₂ hx₂ hall
  distinct_cols := (hasDistinctColsOn_iff _ _ _).mpr fun y₁ hy₁ y₂ hy₂ hall ↦ by
    simp only [SubmatrixState.addRow_rows, SubmatrixState.addRow_cols,
      List.toFinset_cons] at hy₁ hy₂ hall
    exact (hasDistinctColsOn_iff _ _ _).mp hinv.distinct_cols y₁ hy₁ y₂ hy₂ fun x' hx' ↦
      hall x' (Finset.mem_insert_of_mem hx')
  agrees := fun i hi j hj ↦ by
    simp only [SubmatrixState.addRow_rows, SubmatrixState.addRow_cols, List.mem_cons] at hi hj
    simp only [SubmatrixState.addRow, rowBitsOf, updateRowEntries_map]
    rcases hi with rfl | hi'
    · simp [hj]
    · by_cases hix : i = x
      · subst hix; simp [hj]
      · simp [hix, hinv.agrees i hi' j hj]

/-- **Distinctness Claim (`main.tex:398-405`)**, column extension step: adding a new column
preserves `StateInv`. -/
theorem StateInv.addCol {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ}
    {st : SubmatrixState n m} (hinv : StateInv M st) {y : Fin m}
    (hnew : IsNewCol M st.rows.toFinset st.cols.toFinset y) :
    StateInv M (st.addCol y (colBitsOf M st.rows y)) where
  rows_nodup := hinv.rows_nodup
  cols_nodup := List.nodup_cons.mpr ⟨fun hy ↦ not_isNewCol_of_mem M st.rows.toFinset
    (List.mem_toFinset.mpr hy) hnew, hinv.cols_nodup⟩
  rows_pos := hinv.rows_pos
  cols_pos := by simp
  distinct_rows := (hasDistinctRowsOn_iff _ _ _).mpr fun x₁ hx₁ x₂ hx₂ hall ↦ by
    simp only [SubmatrixState.addCol_rows, SubmatrixState.addCol_cols,
      List.toFinset_cons] at hx₁ hx₂ hall
    exact (hasDistinctRowsOn_iff _ _ _).mp hinv.distinct_rows x₁ hx₁ x₂ hx₂ fun y' hy' ↦
      hall y' (Finset.mem_insert_of_mem hy')
  distinct_cols := (hasDistinctColsOn_iff _ _ _).mpr fun y₁ hy₁ y₂ hy₂ hall ↦ by
    simp only [SubmatrixState.addCol_cols, List.toFinset_cons, Finset.mem_insert] at hy₁ hy₂
    simp only [SubmatrixState.addCol_rows] at hall
    rcases hy₁ with rfl | hy₁ <;> rcases hy₂ with rfl | hy₂
    · rfl
    · obtain ⟨x, hx, hne⟩ := (isNewCol_iff _ _ _ _).mp hnew y₂ hy₂
      exact False.elim (hne (hall x hx))
    · obtain ⟨x, hx, hne⟩ := (isNewCol_iff _ _ _ _).mp hnew y₁ hy₁
      exact False.elim (hne (hall x hx).symm)
    · exact (hasDistinctColsOn_iff _ _ _).mp hinv.distinct_cols y₁ hy₁ y₂ hy₂ hall
  agrees := fun i hi j hj ↦ by
    simp only [SubmatrixState.addCol_rows, SubmatrixState.addCol_cols, List.mem_cons] at hi hj
    simp only [SubmatrixState.addCol, colBitsOf, updateColEntries_map]
    rcases hj with rfl | hj'
    · simp [hi]
    · by_cases hjy : j = y
      · subst hjy; simp [hi]
      · simp [hjy, hinv.agrees i hi j hj']

/-- **Distinctness Claim (`main.tex:398-405`)**, joint row+column extension step (step 23 of
Figure 1, using Lemma `\ref{ngivesn}`): adding a discrepant pair preserves `StateInv`. -/
theorem StateInv.addBoth {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ}
    {st : SubmatrixState n m} (hinv : StateInv M st) {x : Fin n} {y : Fin m}
    (hnx : ¬ IsNewRow M st.rows.toFinset st.cols.toFinset x)
    (hny : ¬ IsNewCol M st.rows.toFinset st.cols.toFinset y)
    (hnewRow : IsNewRow M st.rows.toFinset (insert y st.cols.toFinset) x) :
    StateInv M (st.addBoth x (rowBitsOf M st.cols x) y (colBitsOf M st.rows y)
      (decide (M x y = 1))) := by
  have hnewCol : IsNewCol M (insert x st.rows.toFinset) st.cols.toFinset y := by
    by_contra hnot
    exact (not_isNewRow_insert_iff_not_isNewCol_insert M st.rows.toFinset st.cols.toFinset x y
      hnx hny).mpr hnot hnewRow
  exact
    { rows_nodup := List.nodup_cons.mpr ⟨fun hx ↦ not_isNewRow_of_mem M (insert y st.cols.toFinset)
        (List.mem_toFinset.mpr hx) hnewRow, hinv.rows_nodup⟩
      cols_nodup := List.nodup_cons.mpr ⟨fun hy ↦ not_isNewCol_of_mem M (insert x st.rows.toFinset)
        (List.mem_toFinset.mpr hy) hnewCol, hinv.cols_nodup⟩
      rows_pos := by simp
      cols_pos := by simp
      distinct_rows := (hasDistinctRowsOn_iff _ _ _).mpr fun x₁ hx₁ x₂ hx₂ hall ↦ by
        simp only [SubmatrixState.addBoth_rows, SubmatrixState.addBoth_cols,
          List.toFinset_cons] at hx₁ hx₂ hall
        rcases Finset.mem_insert.mp hx₁ with rfl | hx₁'
        · rcases Finset.mem_insert.mp hx₂ with rfl | hx₂'
          · rfl
          · obtain ⟨y', hy', hne⟩ := (isNewRow_iff _ _ _ _).mp hnewRow x₂ hx₂'
            exact False.elim (hne (hall y' hy'))
        · rcases Finset.mem_insert.mp hx₂ with rfl | hx₂'
          · obtain ⟨y', hy', hne⟩ := (isNewRow_iff _ _ _ _).mp hnewRow x₁ hx₁'
            exact False.elim (hne (hall y' hy').symm)
          · exact (hasDistinctRowsOn_iff _ _ _).mp hinv.distinct_rows x₁ hx₁' x₂ hx₂' fun y' hy' ↦
              hall y' (Finset.mem_insert_of_mem hy')
      distinct_cols := (hasDistinctColsOn_iff _ _ _).mpr fun y₁ hy₁ y₂ hy₂ hall ↦ by
        simp only [SubmatrixState.addBoth_rows, SubmatrixState.addBoth_cols,
          List.toFinset_cons] at hy₁ hy₂ hall
        rcases Finset.mem_insert.mp hy₁ with rfl | hy₁'
        · rcases Finset.mem_insert.mp hy₂ with rfl | hy₂'
          · rfl
          · obtain ⟨x', hx', hne⟩ := (isNewCol_iff _ _ _ _).mp hnewCol y₂ hy₂'
            exact False.elim (hne (hall x' hx'))
        · rcases Finset.mem_insert.mp hy₂ with rfl | hy₂'
          · obtain ⟨x', hx', hne⟩ := (isNewCol_iff _ _ _ _).mp hnewCol y₁ hy₁'
            exact False.elim (hne (hall x' hx').symm)
          · exact (hasDistinctColsOn_iff _ _ _).mp hinv.distinct_cols y₁ hy₁' y₂ hy₂' fun x' hx' ↦
              hall x' (Finset.mem_insert_of_mem hx')
      agrees := fun i hi j hj ↦ by
        simp only [SubmatrixState.addBoth_rows, SubmatrixState.addBoth_cols, List.mem_cons] at hi hj
        simp only [SubmatrixState.addBoth, updateSingleEntry, updateColEntries_map,
          updateRowEntries_map, rowBitsOf, colBitsOf]
        rcases hi with rfl | hi' <;> rcases hj with rfl | hj'
        · simp
        · by_cases hjy : j = y
          · subst hjy; simp
          · simp [hjy, hj']
        · by_cases hix : i = x
          · subst hix; simp
          · simp [hix, hi']
        · by_cases hix : i = x <;> by_cases hjy : j = y
          · subst hix; subst hjy; simp
          · subst hix; simp [hjy, hj']
          · subst hjy; simp [hix, hi']
          · simp [hix, hjy, hinv.agrees i hi' j hj'] }

/-- Under `StateInv M st`, `stateMatrix st` is reindexing-equivalent to `M[X, Y]`, so
`hasSmallRank st s d` faithfully decides `sBinaryRank M[X, Y] s ≤ d`. -/
theorem hasSmallRank_eq_true_iff {n m s d : ℕ} {M : Matrix (Fin n) (Fin m) ℕ}
    (hM : IsZeroOne M) (hs : 1 ≤ s) {st : SubmatrixState n m} (hinv : StateInv M st) :
    hasSmallRank st s d = true ↔
      sBinaryRank (M.submatrix (Subtype.val : st.rows.toFinset → Fin n)
        (Subtype.val : st.cols.toFinset → Fin m)) s ≤ d := by
  have heRow : ∃ eR : Fin st.rows.length ≃ st.rows.toFinset,
      ∀ i : Fin st.rows.length, (eR i).1 = st.rows.get i := by
    let f : Fin st.rows.length → st.rows.toFinset :=
      fun i ↦ ⟨st.rows.get i, List.mem_toFinset.mpr (List.get_mem st.rows i)⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have hval : st.rows.get i₁ = st.rows.get i₂ := congrArg Subtype.val h
      exact (List.nodup_iff_injective_get.mp hinv.rows_nodup) hval
    have hcard : Fintype.card (Fin st.rows.length) = Fintype.card st.rows.toFinset := by
      rw [Fintype.card_fin, Fintype.card_coe, List.toFinset_card_of_nodup hinv.rows_nodup]
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩),
      fun _ ↦ rfl⟩
  have heCol : ∃ eC : Fin st.cols.length ≃ st.cols.toFinset,
      ∀ j : Fin st.cols.length, (eC j).1 = st.cols.get j := by
    let g : Fin st.cols.length → st.cols.toFinset :=
      fun j ↦ ⟨st.cols.get j, List.mem_toFinset.mpr (List.get_mem st.cols j)⟩
    have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ by
      have hval : st.cols.get j₁ = st.cols.get j₂ := congrArg Subtype.val h
      exact (List.nodup_iff_injective_get.mp hinv.cols_nodup) hval
    have hcard : Fintype.card (Fin st.cols.length) = Fintype.card st.cols.toFinset := by
      rw [Fintype.card_fin, Fintype.card_coe, List.toFinset_card_of_nodup hinv.cols_nodup]
    exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩),
      fun _ ↦ rfl⟩
  obtain ⟨eR, heR⟩ := heRow
  obtain ⟨eC, heC⟩ := heCol
  have hmat : stateMatrix st =
      (M.submatrix (Subtype.val : st.rows.toFinset → Fin n)
        (Subtype.val : st.cols.toFinset → Fin m)).submatrix eR eC := by
    ext i j
    simp only [stateMatrix, Matrix.of_apply, Matrix.submatrix_apply, heR, heC]
    rw [hinv.agrees _ (List.get_mem _ _) _ (List.get_mem _ _)]
    have hval := hM.apply (st.rows.get i) (st.cols.get j)
    simp only [List.get_eq_getElem] at hval ⊢
    rcases hval with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hasSmallRank, @decide_eq_true_eq _ (Classical.propDecidable _), ← sBinaryRank_le_iff _ hs d,
    hmat, sBinaryRank_submatrix_equiv]

end Papers.arxiv_2301_04406
