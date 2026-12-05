module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Münch, Fritz Schinkel, Sebastian
   Zielinski, Stefan Walter, "Transformation-Dependent Performance-Enhancement of Digital
   Annealer for 3-SAT", arXiv:2312.11645, https://arxiv.org/abs/2312.11645. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for 3-SAT, QUBO, and Ising Formulations

This module formalizes Section 2.1 ("The 3-SAT Problem and its Relation to QUBO", Eqs. (1)–(2))
of Münch, Schinkel, Zielinski, and Walter, *Transformation-Dependent Performance-Enhancement of
Digital Annealer for 3-SAT* (`arXiv:2312.11645`).

## Main definitions

* `Papers.arxiv_2312_11645.bitVal`, `Papers.arxiv_2312_11645.spinVal`: binary `{0, 1}` and
  spin `{-1, 1}` real encodings of Boolean variables with `sᵢ = 2 xᵢ - 1`.
* `Papers.arxiv_2312_11645.ThreeClause`, `Papers.arxiv_2312_11645.ThreeFormula`: fixed-width
  3-SAT clauses and formulas over `Fin n`, mapped into `Cslib.Logic.PL.CNF (Fin n)`.
* `Papers.arxiv_2312_11645.IsUpperTriangular`, `Papers.arxiv_2312_11645.quboEnergy`,
  `Papers.arxiv_2312_11645.embedUpperTriangular`: upper-triangular QUBO matrices and Eq. (2).
* `Papers.arxiv_2312_11645.isingEnergy`, `Papers.arxiv_2312_11645.quboToIsingField`,
  `Papers.arxiv_2312_11645.quboToIsingCoupling`, `Papers.arxiv_2312_11645.isingToQuboMatrix`:
  Ising spin-glass Hamiltonian and bidirectional QUBO–Ising conversions.
* `Papers.arxiv_2312_11645.examplePhi0`: the paper's 3-SAT example `Φ₀` (Eq. (1)).

## Main results

* `Papers.arxiv_2312_11645.quboEnergy_eq_quadForm_of_upperTriangular`: agreement between
  Eq. (2) and the quadratic form `xᵀ Q x` for upper-triangular `Q`.
* `Papers.arxiv_2312_11645.quboEnergy_embedUpperTriangular`: exact energy preservation when
  embedding a sub-QUBO into a larger upper-triangular QUBO matrix (including repeated variables).
* `Papers.arxiv_2312_11645.quboEnergy_eq_isingEnergy_add_offset`,
  `Papers.arxiv_2312_11645.isingEnergy_eq_quboEnergy_add_offset`,
  `Papers.arxiv_2312_11645.isQuboGroundState_iff_isIsingGroundState`: exact equivalence between
  QUBO minimization and Ising ground-state search.
* `Papers.arxiv_2312_11645.examplePhi0_eval_eq_true`: verification of the satisfying assignment
  for Eq. (1).
-/

public section

namespace Papers.arxiv_2312_11645

open Cslib.Logic.PL
open scoped Matrix

/-! ### Binary and Spin Encodings -/

/-- Real `{0, 1}` value of a Boolean variable `b`. -/
def bitVal (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem bitVal_false : bitVal false = 0 := by rfl

@[simp] theorem bitVal_true : bitVal true = 1 := by rfl

/-- Binary variables are idempotent: `xᵢ² = xᵢ`. -/
theorem bitVal_mul_self (b : Bool) : bitVal b * bitVal b = bitVal b := by
  cases b <;> norm_num

/-- Every binary variable value is nonnegative. -/
theorem bitVal_nonneg (b : Bool) : 0 ≤ bitVal b := by
  cases b <;> norm_num

/-- Every binary variable value is at most `1`. -/
theorem bitVal_le_one (b : Bool) : bitVal b ≤ 1 := by
  cases b <;> norm_num

/-- Negation flips `x` to `1 - x`. -/
theorem bitVal_not (b : Bool) : bitVal (!b) = 1 - bitVal b := by
  cases b <;> norm_num

/-- Conjunction corresponds to multiplication in `{0, 1}`. -/
theorem bitVal_and (a b : Bool) : bitVal (a && b) = bitVal a * bitVal b := by
  cases a <;> cases b <;> norm_num

/-- `bitVal` is injective on `Bool`. -/
theorem bitVal_injective : Function.Injective bitVal := by
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Real `{-1, 1}` spin value of a Boolean variable `b`, via `s = 2x - 1`. -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem spinVal_false : spinVal false = -1 := by rfl

@[simp] theorem spinVal_true : spinVal true = 1 := by rfl

/-- Spin encoding `sᵢ = 2xᵢ - 1` (Section 2.2, line 112). -/
theorem spinVal_eq_two_mul_bitVal_sub_one (b : Bool) : spinVal b = 2 * bitVal b - 1 := by
  cases b <;> norm_num

/-- Inverse binary encoding `xᵢ = (sᵢ + 1) / 2` (Section 2.1, line 96). -/
theorem bitVal_eq_spinVal_add_one_div_two (b : Bool) : bitVal b = (spinVal b + 1) / 2 := by
  cases b <;> norm_num

/-- Spin variables satisfy `sᵢ² = 1`. -/
theorem spinVal_mul_self (b : Bool) : spinVal b * spinVal b = 1 := by
  cases b <;> norm_num

/-- Negation flips spin sign `s ↦ -s`. -/
theorem spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by
  cases b <;> norm_num

/-- Spin values lie in `{-1, 1}`. -/
theorem spinVal_mem_pair (b : Bool) : spinVal b = 1 ∨ spinVal b = -1 := by
  cases b <;> simp

/-- `spinVal` is injective on `Bool`. -/
theorem spinVal_injective : Function.Injective spinVal := by
  intro a b h
  cases a <;> cases b <;> simp only [spinVal_false, spinVal_true] at h <;> first | rfl | linarith

/-! ### Fixed-Width 3-SAT Formulas via `Cslib.Logic.PL.CNF` -/

/-- A 3-SAT clause over `Fin n`, consisting of three propositional literals from
`Cslib.Logic.PL.Literal (Fin n)`. -/
@[ext]
structure ThreeClause (n : ℕ) where
  /-- First literal in the clause. -/
  l₁ : Literal (Fin n)
  /-- Second literal in the clause. -/
  l₂ : Literal (Fin n)
  /-- Third literal in the clause. -/
  l₃ : Literal (Fin n)
  deriving DecidableEq

/-- View a `ThreeClause` as a `Cslib.Logic.PL.Clause` of length `3`. -/
def ThreeClause.toClause {n : ℕ} (c : ThreeClause n) : Clause (Fin n) :=
  [c.l₁, c.l₂, c.l₃]

/-- Every `ThreeClause` has length `3` as a `Cslib.Logic.PL.Clause`. -/
@[simp] theorem ThreeClause.length_toClause {n : ℕ} (c : ThreeClause n) :
    c.toClause.length = 3 := by rfl

/-- Disjunctive semantics of `ThreeClause.toClause`. -/
theorem ThreeClause.eval_toClause {n : ℕ} (c : ThreeClause n) (σ : Fin n → Bool) :
    c.toClause.eval σ = (Literal.eval σ c.l₁ || Literal.eval σ c.l₂ || Literal.eval σ c.l₃) := by
  simp [ThreeClause.toClause, Bool.or_assoc]

/-- A 3-SAT formula over `Fin n` is a list of `ThreeClause n` clauses. -/
abbrev ThreeFormula (n : ℕ) : Type := List (ThreeClause n)

/-- Convert a `ThreeFormula n` to a `Cslib.Logic.PL.CNF (Fin n)`. -/
def ThreeFormula.toCNF {n : ℕ} (φ : ThreeFormula n) : CNF (Fin n) :=
  φ.map ThreeClause.toClause

/-- `toCNF` of the empty 3-SAT formula is `[]`. -/
@[simp] theorem ThreeFormula.toCNF_nil {n : ℕ} :
    ThreeFormula.toCNF ([] : ThreeFormula n) = [] := by rfl

/-- `toCNF` distributes over `cons`. -/
@[simp] theorem ThreeFormula.toCNF_cons {n : ℕ} (c : ThreeClause n) (φ : ThreeFormula n) :
    ThreeFormula.toCNF (c :: φ) = c.toClause :: φ.toCNF := by rfl

/-- The number of clauses in `φ.toCNF` equals `φ.length`. -/
@[simp] theorem ThreeFormula.length_toCNF {n : ℕ} (φ : ThreeFormula n) :
    φ.toCNF.length = φ.length :=
  List.length_map _

/-- Every clause of `φ.toCNF` has length `3`. -/
theorem ThreeFormula.toCNF_all_length_three {n : ℕ} (φ : ThreeFormula n) :
    ∀ c ∈ φ.toCNF, c.length = 3 := by
  intro c hc
  obtain ⟨cl, -, rfl⟩ := List.mem_map.1 hc
  rfl

/-- `φ.toCNF` is satisfied by `σ` iff every clause of `φ` evaluates to `true`. -/
theorem ThreeFormula.eval_toCNF_eq_true_iff {n : ℕ} (φ : ThreeFormula n) (σ : Fin n → Bool) :
    φ.toCNF.eval σ = true ↔ ∀ cl ∈ φ, cl.toClause.eval σ = true := by
  simp [ThreeFormula.toCNF, CNF.eval_map_eq_true_iff]

/-- Real cast of `CNF.countUnsat` as the sum of clause-violation indicators. -/
theorem ThreeFormula.countUnsat_toCNF_eq_sum {n : ℕ} (φ : ThreeFormula n) (σ : Fin n → Bool) :
    (φ.toCNF.countUnsat σ : ℝ) =
      (φ.map fun cl ↦ if cl.toClause.eval σ then (0 : ℝ) else 1).sum := by
  induction φ with
  | nil => simp [ThreeFormula.toCNF, CNF.countUnsat]
  | cons cl tl ih =>
    simp only [ThreeFormula.toCNF, List.map_cons, CNF.countUnsat, List.countP_cons,
      List.sum_cons] at ih ⊢
    cases h : cl.toClause.eval σ
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.cast_add, Nat.cast_one]
      rw [← ih]
      ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih

/-- Real cast of `CNF.countUnsat` indexed over `Fin φ.length`. -/
theorem ThreeFormula.countUnsat_toCNF_eq_fin_sum {n : ℕ} (φ : ThreeFormula n) (σ : Fin n → Bool) :
    (φ.toCNF.countUnsat σ : ℝ) =
      ∑ k : Fin φ.length, if (φ[k]).toClause.eval σ then (0 : ℝ) else 1 := by
  induction φ with
  | nil => simp [ThreeFormula.toCNF, CNF.countUnsat]
  | cons cl tl ih =>
    have hsum :
        (∑ k : Fin (cl :: tl).length, if (cl :: tl)[k].toClause.eval σ then (0 : ℝ) else 1) =
          (if cl.toClause.eval σ then (0 : ℝ) else 1) +
            ∑ k : Fin tl.length, if tl[k].toClause.eval σ then (0 : ℝ) else 1 := by
      have h := Fin.sum_univ_succ (n := tl.length)
        (fun k : Fin (tl.length + 1) ↦ if (cl :: tl)[k.val].toClause.eval σ then (0 : ℝ) else 1)
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ] at h
      exact h
    rw [hsum]
    simp only [ThreeFormula.toCNF_cons, CNF.countUnsat, List.countP_cons] at ih ⊢
    cases h : cl.toClause.eval σ
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.cast_add, Nat.cast_one]
      rw [ih]
      ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih

/-! ### Variable Splitting for Auxiliary Variables -/

/-- Restrict a joint assignment on `Fin (n + k)` to the original `n` problem variables. -/
def restrictVar {n k : ℕ} (z : Fin (n + k) → Bool) : Fin n → Bool :=
  fun i ↦ z (Fin.castAdd k i)

/-- Restrict a joint assignment on `Fin (n + k)` to the `k` auxiliary variables. -/
def restrictAux {n k : ℕ} (z : Fin (n + k) → Bool) : Fin k → Bool :=
  fun j ↦ z (Fin.natAdd n j)

/-- Pointwise evaluation of `restrictVar`. -/
theorem restrictVar_apply {n k : ℕ} (z : Fin (n + k) → Bool) (i : Fin n) :
    restrictVar z i = z (Fin.castAdd k i) := by rfl

/-- Pointwise evaluation of `restrictAux`. -/
theorem restrictAux_apply {n k : ℕ} (z : Fin (n + k) → Bool) (j : Fin k) :
    restrictAux z j = z (Fin.natAdd n j) := by rfl

/-- Combine an assignment on `n` problem variables with an assignment on `k` auxiliary
variables. -/
def combineVar {n k : ℕ} (x : Fin n → Bool) (a : Fin k → Bool) : Fin (n + k) → Bool :=
  Fin.addCases x a

@[simp] theorem restrictVar_combineVar {n k : ℕ} (x : Fin n → Bool) (a : Fin k → Bool) :
    restrictVar (combineVar x a) = x := by
  funext i
  simp [restrictVar, combineVar]

@[simp] theorem restrictAux_combineVar {n k : ℕ} (x : Fin n → Bool) (a : Fin k → Bool) :
    restrictAux (combineVar x a) = a := by
  funext j
  simp [restrictAux, combineVar]

@[simp] theorem combineVar_restrictVar_restrictAux {n k : ℕ} (z : Fin (n + k) → Bool) :
    combineVar (restrictVar z) (restrictAux z) = z := by
  funext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp [combineVar, restrictVar]
  · simp [combineVar, restrictAux]

/-- Equivalence between joint assignments on `Fin (n + k)` and pairs of problem and auxiliary
assignments. -/
def splitVarEquiv (n k : ℕ) :
    (Fin (n + k) → Bool) ≃ (Fin n → Bool) × (Fin k → Bool) where
  toFun z := (restrictVar z, restrictAux z)
  invFun p := combineVar p.1 p.2
  left_inv := combineVar_restrictVar_restrictAux
  right_inv p := by simp

/-! ### QUBO Matrices and Objective Function (Eq. (2)) -/

/-- A real `n × n` matrix `Q` is upper triangular if `Q i j = 0` whenever `j < i`. -/
def IsUpperTriangular {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, j < i → Q i j = 0

/-- Characterization of `IsUpperTriangular`. -/
theorem isUpperTriangular_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    IsUpperTriangular Q ↔ ∀ i j : Fin n, j < i → Q i j = 0 :=
  Iff.rfl

/-- The zero matrix is upper triangular. -/
theorem isUpperTriangular_zero {n : ℕ} : IsUpperTriangular (0 : Matrix (Fin n) (Fin n) ℝ) :=
  fun _ _ _ ↦ rfl

/-- The sum of two upper-triangular matrices is upper triangular. -/
theorem isUpperTriangular_add {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUpperTriangular A) (hB : IsUpperTriangular B) : IsUpperTriangular (A + B) := by
  intro i j hij
  simp [hA i j hij, hB i j hij]

/-- A scalar multiple of an upper-triangular matrix is upper triangular. -/
theorem isUpperTriangular_smul {n : ℕ} (c : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUpperTriangular A) : IsUpperTriangular (c • A) := by
  intro i j hij
  simp [hA i j hij]

/-- A finite sum of upper-triangular matrices is upper triangular. -/
theorem isUpperTriangular_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ) (hf : ∀ a ∈ s, IsUpperTriangular (f a)) :
    IsUpperTriangular (∑ a ∈ s, f a) := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun a ha ↦ hf a ha i j hij

/-- A list sum of upper-triangular matrices is upper triangular. -/
theorem isUpperTriangular_list_sum {n : ℕ} (l : List (Matrix (Fin n) (Fin n) ℝ))
    (hl : ∀ M ∈ l, IsUpperTriangular M) : IsUpperTriangular l.sum := by
  induction l with
  | nil => exact isUpperTriangular_zero
  | cons M tl ih =>
    rw [List.sum_cons]
    exact isUpperTriangular_add (hl M List.mem_cons_self)
      (ih fun N hN ↦ hl N (List.mem_cons_of_mem _ hN))

/-- QUBO objective function `H(x) = ∑ᵢ Qᵢᵢ xᵢ + ∑ᵢ < ⱼ Qᵢⱼ xᵢ xⱼ` (Eq. (2), line 91). -/
def quboEnergy {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, Q i i * bitVal (x i) +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x i) * bitVal (x j)

/-- A configuration `x` is a QUBO ground state of `Q` if it minimizes `quboEnergy Q`. -/
def IsQuboGroundState {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : Prop :=
  ∀ y : Fin n → Bool, quboEnergy Q x ≤ quboEnergy Q y

/-- Characterization of `IsQuboGroundState`. -/
theorem isQuboGroundState_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → Bool} :
    IsQuboGroundState Q x ↔ ∀ y : Fin n → Bool, quboEnergy Q x ≤ quboEnergy Q y :=
  Iff.rfl

/-- Explicit sum representation of `quboEnergy` (Eq. (2)). -/
theorem quboEnergy_eq_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboEnergy Q x =
      ∑ i : Fin n, Q i i * bitVal (x i) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x i) * bitVal (x j) := by
  rfl

/-- Explicit expansion of `quboEnergy` on `4 × 4` QUBO matrices (`Fin 4`). -/
theorem quboEnergy_fin4 (P : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → Bool) :
    quboEnergy P x =
      P 0 0 * bitVal (x 0) + P 1 1 * bitVal (x 1) + P 2 2 * bitVal (x 2) +
        P 3 3 * bitVal (x 3) +
        P 0 1 * bitVal (x 0) * bitVal (x 1) + P 0 2 * bitVal (x 0) * bitVal (x 2) +
        P 0 3 * bitVal (x 0) * bitVal (x 3) + P 1 2 * bitVal (x 1) * bitVal (x 2) +
        P 1 3 * bitVal (x 1) * bitVal (x 3) + P 2 3 * bitVal (x 2) * bitVal (x 3) := by
  have hf0 : Finset.univ.filter ((0 : Fin 4) < ·) = {1, 2, 3} := by decide
  have hf1 : Finset.univ.filter ((1 : Fin 4) < ·) = {2, 3} := by decide
  have hf2 : Finset.univ.filter ((2 : Fin 4) < ·) = {3} := by decide
  have hf3 : Finset.univ.filter ((3 : Fin 4) < ·) = ∅ := by decide
  have hsum4 : ∀ f : Fin 4 → ℝ, ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 :=
    fun f ↦ Fin.sum_univ_four f
  rw [quboEnergy, hsum4, hsum4, hf0, hf1, hf2, hf3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Finset.sum_empty, Fin.reduceEq, or_self, not_false_eq_true]
  ring

/-- The QUBO energy of the zero matrix is `0`. -/
@[simp] theorem quboEnergy_zero {n : ℕ} (x : Fin n → Bool) :
    quboEnergy (0 : Matrix (Fin n) (Fin n) ℝ) x = 0 := by
  simp [quboEnergy]

/-- `quboEnergy` is additive in the QUBO matrix `Q`. -/
theorem quboEnergy_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboEnergy (A + B) x = quboEnergy A x + quboEnergy B x := by
  simp only [quboEnergy, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- `quboEnergy` is homogeneous in the QUBO matrix `Q`. -/
theorem quboEnergy_smul {n : ℕ} (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboEnergy (c • Q) x = c * quboEnergy Q x := by
  simp only [quboEnergy, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_add]

/-- `quboEnergy` distributes over finite sums of matrices. -/
theorem quboEnergy_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboEnergy (∑ a ∈ s, f a) x = ∑ a ∈ s, quboEnergy (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, quboEnergy_add, ih, Finset.sum_insert ha]

/-- `quboEnergy` distributes over list sums of matrices. -/
theorem quboEnergy_list_sum {n : ℕ} (l : List (Matrix (Fin n) (Fin n) ℝ)) (x : Fin n → Bool) :
    quboEnergy l.sum x = (l.map (quboEnergy · x)).sum := by
  induction l with
  | nil => simp
  | cons M tl ih => rw [List.sum_cons, List.map_cons, List.sum_cons, quboEnergy_add, ih]

/-- For an upper-triangular QUBO matrix `Q`, `quboEnergy Q x` equals the matrix quadratic form
`xᵀ Q x` evaluated on the binary vector `fun i ↦ bitVal (x i)`. -/
theorem quboEnergy_eq_quadForm_of_upperTriangular {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsUpperTriangular Q) (x : Fin n → Bool) :
    quboEnergy Q x = (fun i ↦ bitVal (x i)) ⬝ᵥ (Q *ᵥ (fun i ↦ bitVal (x i))) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, quboEnergy]
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, bitVal (x i) * (Q i j * bitVal (x j)) =
        Q i i * bitVal (x i) +
          ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x i) * bitVal (x j) := by
    intro i
    have hsplit : (Finset.univ : Finset (Fin n)) =
        ({i} ∪ Finset.univ.filter (i < ·)) ∪ Finset.univ.filter (· < i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · exact Or.inr hlt
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hgt)
    have hdisj1 : Disjoint ({i} : Finset (Fin n)) (Finset.univ.filter (i < ·)) := by
      simp [Finset.disjoint_singleton_left]
    have hdisj2 :
        Disjoint ({i} ∪ Finset.univ.filter (i < ·))
          (Finset.univ.filter (fun j ↦ j < i)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and] at hj1 hj2
      rcases hj1 with rfl | hgt
      · exact lt_irrefl _ hj2
      · exact lt_asymm hgt hj2
    have hsplit' : (Finset.univ : Finset (Fin n)) =
        ({i} ∪ Finset.univ.filter (i < ·)) ∪ Finset.univ.filter (fun j ↦ j < i) := hsplit
    conv_lhs => rw [hsplit']
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    have hlower :
        ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), bitVal (x i) * (Q i j * bitVal (x j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hQ i j hj]
      ring
    rw [hlower, add_zero]
    congr 1
    · calc
        bitVal (x i) * (Q i i * bitVal (x i)) = Q i i * (bitVal (x i) * bitVal (x i)) := by ring
        _ = Q i i * bitVal (x i) := by rw [bitVal_mul_self]
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    ∑ i : Fin n, Q i i * bitVal (x i) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x i) * bitVal (x j)
      = ∑ i : Fin n, (Q i i * bitVal (x i) +
          ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x i) * bitVal (x j)) := by
        rw [Finset.sum_add_distrib]
    _ = ∑ i : Fin n, ∑ j : Fin n, bitVal (x i) * (Q i j * bitVal (x j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ (hrow i).symm

/-! ### Elementary QUBO Terms and Sub-QUBO Embedding -/

/-- Upper-triangular QUBO matrix contributing a single linear term `w * xᵢ`. -/
def quboLinearTerm (n : ℕ) (i : Fin n) (w : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦ if r = i ∧ c = i then w else 0

/-- `quboLinearTerm` is upper triangular. -/
theorem isUpperTriangular_quboLinearTerm (n : ℕ) (i : Fin n) (w : ℝ) :
    IsUpperTriangular (quboLinearTerm n i w) := by
  intro r c hcr
  simp only [quboLinearTerm, Matrix.of_apply, ite_eq_right_iff, and_imp]
  rintro rfl rfl
  exact absurd hcr (lt_irrefl _)

/-- Energy of a single linear term `quboLinearTerm n i w`. -/
@[simp] theorem quboEnergy_quboLinearTerm (n : ℕ) (i : Fin n) (w : ℝ) (x : Fin n → Bool) :
    quboEnergy (quboLinearTerm n i w) x = w * bitVal (x i) := by
  have hquad :
      ∑ r : Fin n, ∑ c ∈ Finset.univ.filter (r < ·),
        quboLinearTerm n i w r c * bitVal (x r) * bitVal (x c) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hne : ¬(r = i ∧ c = i) := by
      rintro ⟨rfl, rfl⟩
      exact lt_irrefl _ hc
    simp [quboLinearTerm, hne]
  rw [quboEnergy, hquad, add_zero]
  simp only [quboLinearTerm, Matrix.of_apply, and_self, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Upper-triangular QUBO matrix contributing a single quadratic term `w * xᵢ * xⱼ`
(automatically collapsing to the diagonal if `i = j` and ordering `min i j < max i j`). -/
def quboQuadTerm (n : ℕ) (i j : Fin n) (w : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if r = min i j ∧ c = max i j then w else 0

/-- `quboQuadTerm` is upper triangular. -/
theorem isUpperTriangular_quboQuadTerm (n : ℕ) (i j : Fin n) (w : ℝ) :
    IsUpperTriangular (quboQuadTerm n i j w) := by
  intro r c hcr
  simp only [quboQuadTerm, Matrix.of_apply, ite_eq_right_iff, and_imp]
  rintro rfl rfl
  exact absurd hcr (not_lt.mpr min_le_max)

/-- Energy of a single quadratic term `quboQuadTerm n i j w` equals `w * xᵢ * xⱼ`. -/
@[simp] theorem quboEnergy_quboQuadTerm (n : ℕ) (i j : Fin n) (w : ℝ) (x : Fin n → Bool) :
    quboEnergy (quboQuadTerm n i j w) x = w * bitVal (x i) * bitVal (x j) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hmin : min i j = i := min_eq_left hlt.le
    have hmax : max i j = j := max_eq_right hlt.le
    have hdiag : ∑ r : Fin n, quboQuadTerm n i j w r r * bitVal (x r) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : ¬(r = i ∧ r = j) := by
        rintro ⟨rfl, rfl⟩
        exact lt_irrefl _ hlt
      simp [quboQuadTerm, hmin, hmax, hne]
    rw [quboEnergy, hdiag, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [quboQuadTerm, hmin, hmax]
      · intro c _ hcj
        simp [quboQuadTerm, hmin, hmax, hcj]
      · intro hj
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) hj
    · intro r _ hri
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [quboQuadTerm, hmin, hmax, hri]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · have hquad :
        ∑ r : Fin n, ∑ c ∈ Finset.univ.filter (r < ·),
          quboQuadTerm n i i w r c * bitVal (x r) * bitVal (x c) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c hc ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hne : ¬(r = i ∧ c = i) := by
        rintro ⟨rfl, rfl⟩
        exact lt_irrefl _ hc
      simp [quboQuadTerm, hne]
    rw [quboEnergy, hquad, add_zero]
    simp only [quboQuadTerm, Matrix.of_apply, min_self, max_self, and_self, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc
      w * bitVal (x i) = w * (bitVal (x i) * bitVal (x i)) := by rw [bitVal_mul_self]
      _ = w * bitVal (x i) * bitVal (x i) := by ring
  · have hmin : min i j = j := min_eq_right hgt.le
    have hmax : max i j = i := max_eq_left hgt.le
    have hdiag : ∑ r : Fin n, quboQuadTerm n i j w r r * bitVal (x r) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : ¬(r = j ∧ r = i) := by
        rintro ⟨rfl, rfl⟩
        exact lt_irrefl _ hgt
      simp [quboQuadTerm, hmin, hmax, hne]
    rw [quboEnergy, hdiag, zero_add]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [quboQuadTerm, Matrix.of_apply, hmin, hmax, and_self, ↓reduceIte]
        ring
      · intro c _ hci
        simp [quboQuadTerm, hmin, hmax, hci]
      · intro hi
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩) hi
    · intro r _ hrj
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [quboQuadTerm, hmin, hmax, hrj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-- Embed a `k × k` QUBO matrix `P` into an `N × N` upper-triangular QUBO matrix along an
index map `idx : Fin k → Fin N` (folding any colliding indices onto the diagonal via `x² = x`). -/
def embedUpperTriangular {k N : ℕ} (idx : Fin k → Fin N)
    (P : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ p : Fin k, quboLinearTerm N (idx p) (P p p) +
    ∑ p : Fin k, ∑ q ∈ Finset.univ.filter (p < ·), quboQuadTerm N (idx p) (idx q) (P p q)

/-- Embedding any `k × k` QUBO matrix yields an upper-triangular `N × N` matrix. -/
theorem isUpperTriangular_embedUpperTriangular {k N : ℕ} (idx : Fin k → Fin N)
    (P : Matrix (Fin k) (Fin k) ℝ) : IsUpperTriangular (embedUpperTriangular idx P) := by
  refine isUpperTriangular_add ?_ ?_
  · exact isUpperTriangular_finset_sum _ _ fun p _ ↦ isUpperTriangular_quboLinearTerm _ _ _
  · exact isUpperTriangular_finset_sum _ _ fun p _ ↦
      isUpperTriangular_finset_sum _ _ fun q _ ↦ isUpperTriangular_quboQuadTerm _ _ _ _

/-- Embedding preserves QUBO energy exactly for arbitrary `idx : Fin k → Fin N`. -/
theorem quboEnergy_embedUpperTriangular {k N : ℕ} (idx : Fin k → Fin N)
    (P : Matrix (Fin k) (Fin k) ℝ) (x : Fin N → Bool) :
    quboEnergy (embedUpperTriangular idx P) x = quboEnergy P (x ∘ idx) := by
  rw [embedUpperTriangular, quboEnergy_add, quboEnergy_finset_sum, quboEnergy_finset_sum]
  simp only [quboEnergy_finset_sum, quboEnergy_quboLinearTerm, quboEnergy_quboQuadTerm]
  rfl

/-! ### Ising Spin-Glass Hamiltonian and QUBO–Ising Equivalence (Section 2.1, line 96) -/

/-- Ising spin-glass Hamiltonian `H̃(s) = ∑ᵢ hᵢ sᵢ + ∑ᵢ < ⱼ Jᵢⱼ sᵢ sⱼ` evaluated at spin
variables `sᵢ = spinVal (xᵢ) ∈ {-1, 1}` (Section 2.1, line 96). -/
def isingEnergy {n : ℕ} (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, h i * spinVal (x i) +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), J i j * spinVal (x i) * spinVal (x j)

/-- A configuration `x` is an Ising ground state of `(h, J)` if it minimizes `isingEnergy h J`. -/
def IsIsingGroundState {n : ℕ} (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) : Prop :=
  ∀ y : Fin n → Bool, isingEnergy h J x ≤ isingEnergy h J y

/-- Characterization of `IsIsingGroundState`. -/
theorem isIsingGroundState_iff {n : ℕ} {h : Fin n → ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → Bool} :
    IsIsingGroundState h J x ↔ ∀ y : Fin n → Bool, isingEnergy h J x ≤ isingEnergy h J y :=
  Iff.rfl

/-- Explicit expansion of `isingEnergy` on `4`-spin Ising Hamiltonians (`Fin 4`). -/
theorem isingEnergy_fin4 (h : Fin 4 → ℝ) (J : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → Bool) :
    isingEnergy h J x =
      h 0 * spinVal (x 0) + h 1 * spinVal (x 1) + h 2 * spinVal (x 2) + h 3 * spinVal (x 3) +
        J 0 1 * spinVal (x 0) * spinVal (x 1) + J 0 2 * spinVal (x 0) * spinVal (x 2) +
        J 0 3 * spinVal (x 0) * spinVal (x 3) + J 1 2 * spinVal (x 1) * spinVal (x 2) +
        J 1 3 * spinVal (x 1) * spinVal (x 3) + J 2 3 * spinVal (x 2) * spinVal (x 3) := by
  have hf0 : Finset.univ.filter ((0 : Fin 4) < ·) = {1, 2, 3} := by decide
  have hf1 : Finset.univ.filter ((1 : Fin 4) < ·) = {2, 3} := by decide
  have hf2 : Finset.univ.filter ((2 : Fin 4) < ·) = {3} := by decide
  have hf3 : Finset.univ.filter ((3 : Fin 4) < ·) = ∅ := by decide
  have hsum4 : ∀ f : Fin 4 → ℝ, ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 :=
    fun f ↦ Fin.sum_univ_four f
  rw [isingEnergy, hsum4, hsum4, hf0, hf1, hf2, hf3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Finset.sum_empty, Fin.reduceEq, or_self, not_false_eq_true]
  ring

/-- Local Ising fields induced by substituting `xᵢ = (sᵢ + 1) / 2` into QUBO matrix `Q`. -/
noncomputable def quboToIsingField {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  Q i i / 2 +
    (∑ j ∈ Finset.univ.filter (i < ·), Q i j) / 4 +
    (∑ k ∈ Finset.univ.filter (· < i), Q k i) / 4

/-- Ising couplings `Jᵢⱼ = Qᵢⱼ / 4` induced by substituting `xᵢ = (sᵢ + 1) / 2` into `Q`. -/
noncomputable def quboToIsingCoupling {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i < j then Q i j / 4 else 0

/-- Constant energy offset between QUBO `H(x)` and Ising `H̃(s)` under `xᵢ = (sᵢ + 1) / 2`. -/
noncomputable def quboToIsingOffset {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin n, Q i i) / 2 +
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Q i j) / 4

private theorem sum_upper_swap {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j) =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j), f i j := by
  have h1 : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (i < ·), f i j) = ∑ j : Fin n, if i < j then f i j else 0 := by
    intro i
    rw [Finset.sum_filter]
  have h2 : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter (· < j), f i j) = ∑ i : Fin n, if i < j then f i j else 0 := by
    intro j
    rw [Finset.sum_filter]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- Exact QUBO-to-Ising identity under `xᵢ = (sᵢ + 1) / 2` (Section 2.1, line 96). -/
theorem quboEnergy_eq_isingEnergy_add_offset {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) :
    quboEnergy Q x =
      isingEnergy (quboToIsingField Q) (quboToIsingCoupling Q) x + quboToIsingOffset Q := by
  have hlin :
      ∑ i : Fin n, Q i i * bitVal (x i) =
        ∑ i : Fin n, (Q i i / 2) * spinVal (x i) + (∑ i : Fin n, Q i i) / 2 := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bitVal_eq_spinVal_add_one_div_two]
    ring
  have hquad :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x i) * bitVal (x j) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (Q i j / 4) * spinVal (x i)) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (Q i j / 4) * spinVal (x j)) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            (Q i j / 4) * spinVal (x i) * spinVal (x j)) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Q i j) / 4 := by
    have hinner : ∀ i : Fin n,
        ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x i) * bitVal (x j) =
          (∑ j ∈ Finset.univ.filter (i < ·), (Q i j / 4) * spinVal (x i)) +
            (∑ j ∈ Finset.univ.filter (i < ·), (Q i j / 4) * spinVal (x j)) +
            (∑ j ∈ Finset.univ.filter (i < ·),
              (Q i j / 4) * spinVal (x i) * spinVal (x j)) +
            (∑ j ∈ Finset.univ.filter (i < ·), Q i j) / 4 := by
      intro i
      rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [bitVal_eq_spinVal_add_one_div_two, bitVal_eq_spinVal_add_one_div_two]
      ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
  have hswap :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (Q i j / 4) * spinVal (x j)) =
        ∑ j : Fin n, ((∑ k ∈ Finset.univ.filter (· < j), Q k j) / 4) * spinVal (x j) := by
    rw [sum_upper_swap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_div, Finset.sum_mul]
  have hfirst :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (Q i j / 4) * spinVal (x i)) =
        ∑ i : Fin n, ((∑ j ∈ Finset.univ.filter (i < ·), Q i j) / 4) * spinVal (x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div, Finset.sum_mul]
  have hcoup :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        quboToIsingCoupling Q i j * spinVal (x i) * spinVal (x j)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (Q i j / 4) * spinVal (x i) * spinVal (x j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [quboToIsingCoupling, hj]
  have hfield :
      ∑ i : Fin n, quboToIsingField Q i * spinVal (x i) =
        (∑ i : Fin n, (Q i i / 2) * spinVal (x i)) +
          (∑ i : Fin n, ((∑ j ∈ Finset.univ.filter (i < ·), Q i j) / 4) * spinVal (x i)) +
          (∑ i : Fin n, ((∑ k ∈ Finset.univ.filter (· < i), Q k i) / 4) * spinVal (x i)) := by
    simp only [quboToIsingField, add_mul, Finset.sum_add_distrib]
  rw [quboEnergy, hlin, hquad, hfirst, hswap, isingEnergy, hfield, hcoup, quboToIsingOffset]
  ring

/-- Upper-triangular QUBO matrix induced by substituting `sᵢ = 2xᵢ - 1` into Ising `(h, J)`. -/
def isingToQuboMatrix {n : ℕ} (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j < i then 0
    else if i = j then
      2 * h i - 2 * (∑ k ∈ Finset.univ.filter (i < ·), J i k) -
        2 * (∑ k ∈ Finset.univ.filter (· < i), J k i)
    else 4 * J i j

/-- `isingToQuboMatrix` is upper triangular. -/
theorem isUpperTriangular_isingToQuboMatrix {n : ℕ} (h : Fin n → ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) : IsUpperTriangular (isingToQuboMatrix h J) := by
  intro i j hij
  simp [isingToQuboMatrix, hij]

/-- Constant energy offset between Ising `H̃(s)` and QUBO `H(x)` under `sᵢ = 2xᵢ - 1`. -/
def isingToQuboOffset {n : ℕ} (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(∑ i : Fin n, h i) + ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), J i j

/-- Exact Ising-to-QUBO identity under `sᵢ = 2xᵢ - 1` (Section 2.1, line 96). -/
theorem isingEnergy_eq_quboEnergy_add_offset {n : ℕ} (h : Fin n → ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    isingEnergy h J x =
      quboEnergy (isingToQuboMatrix h J) x + isingToQuboOffset h J := by
  have hlin :
      ∑ i : Fin n, h i * spinVal (x i) =
        ∑ i : Fin n, (2 * h i) * bitVal (x i) - ∑ i : Fin n, h i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spinVal_eq_two_mul_bitVal_sub_one]
    ring
  have hquad :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), J i j * spinVal (x i) * spinVal (x j) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), 4 * J i j * bitVal (x i) * bitVal (x j)) -
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), 2 * J i j * bitVal (x i)) -
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), 2 * J i j * bitVal (x j)) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), J i j := by
    have hinner : ∀ i : Fin n,
        ∑ j ∈ Finset.univ.filter (i < ·), J i j * spinVal (x i) * spinVal (x j) =
          (∑ j ∈ Finset.univ.filter (i < ·), 4 * J i j * bitVal (x i) * bitVal (x j)) -
            (∑ j ∈ Finset.univ.filter (i < ·), 2 * J i j * bitVal (x i)) -
            (∑ j ∈ Finset.univ.filter (i < ·), 2 * J i j * bitVal (x j)) +
            ∑ j ∈ Finset.univ.filter (i < ·), J i j := by
      intro i
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [spinVal_eq_two_mul_bitVal_sub_one, spinVal_eq_two_mul_bitVal_sub_one]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hfirst :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), 2 * J i j * bitVal (x i)) =
        ∑ i : Fin n, (2 * ∑ j ∈ Finset.univ.filter (i < ·), J i j) * bitVal (x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hswap :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), 2 * J i j * bitVal (x j)) =
        ∑ j : Fin n, (2 * ∑ k ∈ Finset.univ.filter (· < j), J k j) * bitVal (x j) := by
    rw [sum_upper_swap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hqdiag :
      ∑ i : Fin n, isingToQuboMatrix h J i i * bitVal (x i) =
        (∑ i : Fin n, (2 * h i) * bitVal (x i)) -
          (∑ i : Fin n, (2 * ∑ k ∈ Finset.univ.filter (i < ·), J i k) * bitVal (x i)) -
          (∑ i : Fin n, (2 * ∑ k ∈ Finset.univ.filter (· < i), J k i) * bitVal (x i)) := by
    simp only [isingToQuboMatrix, Matrix.of_apply, lt_irrefl, ↓reduceIte, sub_mul,
      Finset.sum_sub_distrib]
  have hqquad :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        isingToQuboMatrix h J i j * bitVal (x i) * bitVal (x j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        4 * J i j * bitVal (x i) * bitVal (x j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h1 : ¬j < i := not_lt.mpr hj.le
    have h2 : i ≠ j := ne_of_lt hj
    simp [isingToQuboMatrix, h1, h2]
  rw [isingEnergy, hlin, hquad, hfirst, hswap, quboEnergy, hqdiag, hqquad, isingToQuboOffset]
  ring

/-- Finding a QUBO ground state of `Q` is equivalent to finding an Ising ground state of
`(quboToIsingField Q, quboToIsingCoupling Q)` (Section 2.1, line 96). -/
theorem isQuboGroundState_iff_isIsingGroundState {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) :
    IsQuboGroundState Q x ↔
      IsIsingGroundState (quboToIsingField Q) (quboToIsingCoupling Q) x := by
  constructor <;> intro hx y
  · have h := hx y
    rw [quboEnergy_eq_isingEnergy_add_offset, quboEnergy_eq_isingEnergy_add_offset] at h
    linarith
  · rw [quboEnergy_eq_isingEnergy_add_offset, quboEnergy_eq_isingEnergy_add_offset]
    linarith [hx y]

/-- Conversely, finding an Ising ground state of `(h, J)` is equivalent to finding a QUBO ground
state of `isingToQuboMatrix h J`. -/
theorem isIsingGroundState_iff_isQuboGroundState {n : ℕ} (h : Fin n → ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    IsIsingGroundState h J x ↔ IsQuboGroundState (isingToQuboMatrix h J) x := by
  constructor <;> intro hx y
  · have hxy := hx y
    rw [isingEnergy_eq_quboEnergy_add_offset, isingEnergy_eq_quboEnergy_add_offset] at hxy
    linarith
  · rw [isingEnergy_eq_quboEnergy_add_offset, isingEnergy_eq_quboEnergy_add_offset]
    linarith [hx y]

/-! ### Example 3-SAT Formula `Φ₀` (Eq. (1), lines 76–83) -/

/-- The paper's example 3-SAT formula `Φ₀` from Eq. (1) (`main.tex:76–81`), using `0`-based
indices `0..4` for `x₁..x₅`:
`(x₁ ∨ x₂ ∨ ¬x₃) ∧ (¬x₁ ∨ x₂ ∨ x₃) ∧ (¬x₁ ∨ x₂ ∨ x₃) ∧ (x₁ ∨ ¬x₄ ∨ x₅)`. -/
@[expose] def examplePhi0 : ThreeFormula 5 :=
  [ ⟨(0, true), (1, true), (2, false)⟩,
    ⟨(0, false), (1, true), (2, true)⟩,
    ⟨(0, false), (1, true), (2, true)⟩,
    ⟨(0, true), (3, false), (4, true)⟩ ]

/-- The satisfying assignment `x₁ = 0, x₂ = 1, x₃ = 1, x₄ = 1, x₅ = 1` from `main.tex:83`. -/
def examplePhi0Assign : Fin 5 → Bool :=
  fun i ↦ decide (i ≠ 0)

/-- The displayed formula `Φ₀` in Eq. (1) contains `4` clauses (while the preceding prose at
`main.tex:74` writes `m = 3` clauses and `n = 3` variables). -/
theorem examplePhi0_length : examplePhi0.length = 4 := by rfl

/-- The assignment `examplePhi0Assign` satisfies `examplePhi0` (`main.tex:83`). -/
theorem examplePhi0_eval_eq_true : examplePhi0.toCNF.eval examplePhi0Assign = true := by
  decide

/-- The example 3-SAT formula `Φ₀` is satisfiable. -/
theorem examplePhi0_satisfiable : examplePhi0.toCNF.Satisfiable :=
  ⟨examplePhi0Assign, examplePhi0_eval_eq_true⟩

end Papers.arxiv_2312_11645
