module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Shi, Hao Chen, Ruibang Liu,
   Guoqiang Li, "Data-Flow-Based Normalization Generation Algorithm of R1CS for Zero-Knowledge
   Proof", arXiv:2309.04274, https://arxiv.org/abs/2309.04274. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Pebbling
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Data-Flow-Based R1CS Normalization (`arXiv:2309.04274`)

This module formalizes the foundational definitions from Section 2 of Shi, Chen, Liu, and Li,
*Data-Flow-Based Normalization Generation Algorithm of R1CS for Zero-Knowledge Proof*
(`arXiv:2309.04274`, `main.tex`):

* Definition 2.1 (`def:finite_field`, `main.tex:110-114`): Prime finite fields `ZMod p` for odd
  primes `p > 2`.
* Definition 2.2 (`def:circuit_def`, `main.tex:116-123`): General circuits `(M, L, G)` reused
  directly from `Cslib.Circuits.Circuit` and `Cslib.Circuits.Program.dag`.
* Definition 2.3 (`def:arithmetic_circuit_def`, `main.tex:125-133`): Arithmetic circuits over a
  field with `{+, -, ×}` internal gates and polynomial evaluation via `MvPolynomial`, bridged to
  `Cslib.Circuits.arithSignature`.
* Definition 2.4 (`def: r1cs_def`, `main.tex:150-155`): Rank-1 Constraint Systems (R1CS) over a
  commutative semiring/ring `F` represented by tripartite matrices `A, B, C`, satisfiability,
  semantic equivalences, and invariance under row/variable permutations and `A ↔ B` swaps.
* Definition 2.5 (`def:r1cs_paradigm`, `main.tex:177-184`): The three structural and ordering
  requirements of an R1CS paradigm.
* Definition 2.6 (`def:data_flow_graph_def`, `main.tex:207-222`): Bipartite directed data flow
  graphs on `A ⊕ L` built directly on `Digraph` and `Digraph.completeBipartiteGraph`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2309_04274

/-! ### Section 2.2: Prime Finite Fields and Circuits -/

/-- Prime finite field `ℤ / pℤ` (Definition 2.1, `main.tex:110-114`).
When `[Fact (Nat.Prime p)]` and `2 < p`, `PrimeField p` is a finite field with `p` elements
represented by `{0, ..., p - 1}` via `ZMod.val`. -/
abbrev PrimeField (p : ℕ) : Type := ZMod p

/-- The cardinality of `PrimeField p` equals `p` for every nonzero modulus. -/
theorem primeField_card (p : ℕ) [NeZero p] : Fintype.card (PrimeField p) = p :=
  ZMod.card p

/-- Every element of `PrimeField p` has canonical representative in `{0, ..., p - 1}`. -/
theorem primeField_val_lt {p : ℕ} [NeZero p] (a : PrimeField p) : a.val < p :=
  ZMod.val_lt a

/-- Addition in `PrimeField p` is addition modulo `p` (`main.tex:113`). -/
theorem primeField_val_add {p : ℕ} [NeZero p] (a b : PrimeField p) :
    (a + b).val = (a.val + b.val) % p :=
  ZMod.val_add a b

/-- Multiplication in `PrimeField p` is multiplication modulo `p` (`main.tex:113`). -/
theorem primeField_val_mul {p : ℕ} (a b : PrimeField p) :
    (a * b).val = (a.val * b.val) % p :=
  ZMod.val_mul a b

/-- An odd prime field (`p > 2` prime) has more than two elements. -/
theorem primeField_odd_prime_card_gt_two {p : ℕ} [Fact (Nat.Prime p)] (hp : 2 < p) :
    2 < Fintype.card (PrimeField p) := by
  rw [ZMod.card]
  exact hp

/-- A general circuit `(M, L, G)` over a signature `σ` of gate labels with `inputCount` inputs
and `outputCount` outputs (Definition 2.2, `main.tex:116-123`), directly reusing
`Cslib.Circuits.Circuit`. -/
abbrev GeneralCircuit := Cslib.Circuits.Circuit

/-- The underlying directed acyclic graph of a general circuit (Definition 2.2,
`main.tex:121`), directly reusing `Cslib.Circuits.Program.dag`. -/
abbrev GeneralCircuit.dag {σ : Cslib.Circuits.Signature} {n m : ℕ}
    (c : GeneralCircuit σ n m) : Digraph (Cslib.Circuits.Wire n c.size) :=
  c.program.dag

/-- Every general circuit's underlying wire graph is well-founded (acyclic). -/
theorem GeneralCircuit.wellFounded_dag {σ : Cslib.Circuits.Signature} {n m : ℕ}
    (c : GeneralCircuit σ n m) : WellFounded c.dag.Adj :=
  c.program.wellFounded_dag

/-- Gate operations for arithmetic circuits with `{+, -, ×}` internal gates and the constant `1`
(Definition 2.3, `main.tex:125-133`). -/
inductive ArithSubOp : Type
  /-- Binary addition gate `+`. -/
  | add
  /-- Binary subtraction gate `-`. -/
  | sub
  /-- Binary multiplication gate `×`. -/
  | mul
  /-- Nullary unit constant `1`. -/
  | one
  deriving DecidableEq

/-- Arity of each arithmetic gate in `ArithSubOp`. -/
abbrev ArithSubOp.arity : ArithSubOp → ℕ
  | .add => 2
  | .sub => 2
  | .mul => 2
  | .one => 0

/-- Signature of arithmetic circuits with `+`, `-`, `×`, and constant `1` (Definition 2.3,
`main.tex:129`). -/
abbrev arithSubSignature : Cslib.Circuits.Signature where
  Op := ArithSubOp
  Arity := ArithSubOp.arity

/-- Interpretation of `arithSubSignature` in any ring `R`. -/
@[expose]
def arithSubInterpretation (R : Type*) [Ring R] :
    Cslib.Circuits.Interpretation arithSubSignature R
  | .add, x => x 0 + x 1
  | .sub, x => x 0 - x 1
  | .mul, x => x 0 * x 1
  | .one, _ => 1

/-- An `n`-input single-output arithmetic circuit over `{+, -, ×, 1}` (Definition 2.3,
`main.tex:125-133`), built directly on `Cslib.Circuits.Circuit`. -/
abbrev ArithmeticCircuit (n : ℕ) : Type :=
  Cslib.Circuits.Circuit arithSubSignature n 1

/-- Evaluation of an `ArithmeticCircuit` on an input vector `x : Fin n → R`. -/
@[expose]
def ArithmeticCircuit.eval {R : Type*} [Ring R] {n : ℕ} (c : ArithmeticCircuit n)
    (x : Fin n → R) : R :=
  Cslib.Circuits.Circuit.eval c (arithSubInterpretation R) x 0

/-- The formal `n`-variable polynomial computed by an `ArithmeticCircuit`
(Definition 2.3 item 2, `main.tex:130`). -/
@[expose]
noncomputable def ArithmeticCircuit.toPoly (R : Type*) [CommRing R] {n : ℕ}
    (c : ArithmeticCircuit n) : MvPolynomial (Fin n) R :=
  Cslib.Circuits.Circuit.eval c (arithSubInterpretation (MvPolynomial (Fin n) R))
    MvPolynomial.X 0

/-- Evaluating the formal polynomial `c.toPoly R` at `x` agrees with evaluating the arithmetic
circuit `c` at `x` (Definition 2.3 item 2, `main.tex:130`). -/
theorem ArithmeticCircuit.eval_toPoly {R : Type*} [CommRing R] {n : ℕ}
    (c : ArithmeticCircuit n) (x : Fin n → R) :
    MvPolynomial.eval x (c.toPoly R) = c.eval x := by
  let h : Cslib.Circuits.Homomorphism
      (arithSubInterpretation (MvPolynomial (Fin n) R)) (arithSubInterpretation R) :=
    ⟨MvPolynomial.eval x, fun op args => by
      cases op <;> simp [arithSubInterpretation]⟩
  simpa [ArithmeticCircuit.toPoly, ArithmeticCircuit.eval, h, Function.comp_def] using
    congrFun (Cslib.Circuits.Circuit.map_eval c h MvPolynomial.X) 0

/-- Every arithmetic circuit over `{+, -, ×, 1}` has fan-in at most `2`. -/
theorem ArithmeticCircuit.fanInAtMost_two {n : ℕ} (c : ArithmeticCircuit n) :
    c.FanInAtMost 2 :=
  Cslib.Circuits.Program.fanInAtMost_iff.mpr fun k => by
    rcases (c.program.lines k).op with _ | _ | _ | _ <;> simp [ArithSubOp.arity]

/-- Direct bridge to `CslibFrontier`'s polynomial evaluation theorem for `arithSignature F`. -/
theorem eval_cslib_arithCircuit_mvPolynomial {F R : Type*} [CommSemiring R] {n m : ℕ}
    (c : Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature F) n m)
    (constant : F → R) (x : Fin n → R) (j : Fin m) :
    MvPolynomial.eval x
        (c.eval (Cslib.Circuits.arithInterpretationWith F (MvPolynomial.C ∘ constant))
          MvPolynomial.X j) =
      c.eval (Cslib.Circuits.arithInterpretationWith F constant) x j :=
  Cslib.Circuits.Circuit.eval_arithInterpretationWith_mvPolynomial c constant x j

/-! ### Section 2.3: Rank-1 Constraint Systems (R1CS) -/

/-- Lift a variable permutation `σ : Equiv.Perm (Fin n)` to a pseudo-variable permutation on
`Fin (n + 1)` fixing index `0` (the constant pseudo-variable `1`). -/
@[expose]
def liftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
  left_inv i := by
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp
  right_inv i := by
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp

@[simp]
theorem liftPerm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : liftPerm σ 0 = 0 := rfl

@[simp]
theorem liftPerm_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    liftPerm σ j.succ = (σ j).succ := rfl

@[simp]
theorem liftPerm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (liftPerm σ).symm = liftPerm σ.symm := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

@[simp]
theorem liftPerm_refl {n : ℕ} : liftPerm (Equiv.refl (Fin n)) = Equiv.refl (Fin (n + 1)) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

theorem liftPerm_trans {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    liftPerm (σ₁.trans σ₂) = (liftPerm σ₁).trans (liftPerm σ₂) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

/-- A Rank-1 Constraint System (R1CS) with `m` constraints and `n` variables over a scalar type
`F` (Definition 2.4, `main.tex:150-155`). Column `0` corresponds to the constant pseudo-variable
`1`, and columns `1, ..., n` (`Fin.succ j`) correspond to the `n` variables. -/
@[ext]
structure R1CS (F : Type*) (m n : ℕ) where
  /-- Left multiplicand coefficient matrix `A`. -/
  A : Matrix (Fin m) (Fin (n + 1)) F
  /-- Right multiplicand coefficient matrix `B`. -/
  B : Matrix (Fin m) (Fin (n + 1)) F
  /-- Output (right-hand side) coefficient matrix `C`. -/
  C : Matrix (Fin m) (Fin (n + 1)) F

namespace R1CS

section Structural

variable {F : Type*} {m n : ℕ}

/-- Reorder the constraint rows of an R1CS by a permutation `τ : Equiv.Perm (Fin m)`. -/
@[expose]
def permuteRows (R : R1CS F m n) (τ : Equiv.Perm (Fin m)) : R1CS F m n where
  A := R.A.submatrix τ id
  B := R.B.submatrix τ id
  C := R.C.submatrix τ id

/-- Permute the variables of an R1CS by `σ : Equiv.Perm (Fin n)` (fixing column `0`).
Column `j` of `R.permuteVars σ` is column `liftPerm σ j` of `R`. -/
@[expose]
def permuteVars (R : R1CS F m n) (σ : Equiv.Perm (Fin n)) : R1CS F m n where
  A := R.A.submatrix id (liftPerm σ)
  B := R.B.submatrix id (liftPerm σ)
  C := R.C.submatrix id (liftPerm σ)

/-- Swap the `A` and `B` rows at every constraint index `i` where `s i = true`. -/
@[expose]
def swapRowAB (R : R1CS F m n) (s : Fin m → Bool) : R1CS F m n where
  A := Matrix.of fun i j ↦ if s i then R.B i j else R.A i j
  B := Matrix.of fun i j ↦ if s i then R.A i j else R.B i j
  C := R.C

@[simp]
theorem permuteRows_A_row (R : R1CS F m n) (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    (R.permuteRows τ).A i = R.A (τ i) := rfl

@[simp]
theorem permuteRows_B_row (R : R1CS F m n) (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    (R.permuteRows τ).B i = R.B (τ i) := rfl

@[simp]
theorem permuteRows_C_row (R : R1CS F m n) (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    (R.permuteRows τ).C i = R.C (τ i) := rfl

@[simp]
theorem permuteVars_A_row (R : R1CS F m n) (σ : Equiv.Perm (Fin n)) (i : Fin m) :
    (R.permuteVars σ).A i = R.A i ∘ liftPerm σ := rfl

@[simp]
theorem permuteVars_B_row (R : R1CS F m n) (σ : Equiv.Perm (Fin n)) (i : Fin m) :
    (R.permuteVars σ).B i = R.B i ∘ liftPerm σ := rfl

@[simp]
theorem permuteVars_C_row (R : R1CS F m n) (σ : Equiv.Perm (Fin n)) (i : Fin m) :
    (R.permuteVars σ).C i = R.C i ∘ liftPerm σ := rfl

@[simp]
theorem swapRowAB_A_row (R : R1CS F m n) (s : Fin m → Bool) (i : Fin m) :
    (R.swapRowAB s).A i = if s i then R.B i else R.A i := by
  funext j
  cases h : s i <;> simp [swapRowAB, h]

@[simp]
theorem swapRowAB_B_row (R : R1CS F m n) (s : Fin m → Bool) (i : Fin m) :
    (R.swapRowAB s).B i = if s i then R.A i else R.B i := by
  funext j
  cases h : s i <;> simp [swapRowAB, h]

@[simp]
theorem swapRowAB_C_row (R : R1CS F m n) (s : Fin m → Bool) (i : Fin m) :
    (R.swapRowAB s).C i = R.C i := rfl

/-- `permuteVars` respects composition of permutations. -/
theorem permuteVars_permuteVars (R : R1CS F m n) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    (R.permuteVars σ₁).permuteVars σ₂ = R.permuteVars (σ₂.trans σ₁) := by
  ext i j <;> simp [permuteVars, liftPerm_trans]

/-- `permuteRows` respects composition of permutations. -/
theorem permuteRows_permuteRows (R : R1CS F m n) (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    (R.permuteRows τ₁).permuteRows τ₂ = R.permuteRows (τ₂.trans τ₁) := by
  ext i j <;> rfl

/-- `permuteRows` and `permuteVars` commute. -/
theorem permuteRows_permuteVars_comm (R : R1CS F m n) (τ : Equiv.Perm (Fin m))
    (σ : Equiv.Perm (Fin n)) :
    (R.permuteRows τ).permuteVars σ = (R.permuteVars σ).permuteRows τ := by
  ext i j <;> rfl

/-- `swapRowAB` commutes with `permuteVars`. -/
theorem swapRowAB_permuteVars_comm (R : R1CS F m n) (s : Fin m → Bool)
    (σ : Equiv.Perm (Fin n)) :
    (R.swapRowAB s).permuteVars σ = (R.permuteVars σ).swapRowAB s := by
  ext i j <;> cases h : s i <;> simp [swapRowAB, permuteVars, h]

/-- `swapRowAB` commutes with `permuteRows` up to pulling back `s`. -/
theorem swapRowAB_permuteRows (R : R1CS F m n) (s : Fin m → Bool) (τ : Equiv.Perm (Fin m)) :
    (R.swapRowAB s).permuteRows τ = (R.permuteRows τ).swapRowAB (s ∘ τ) := by
  ext i j <;> cases h : s (τ i) <;> simp [swapRowAB, permuteRows, h]

end Structural

section Semantics

variable {F : Type*} [CommSemiring F] {m m₁ m₂ m₃ n n₁ n₂ n₃ : ℕ}

/-- Assignment `x : Fin (n + 1) → F` satisfies the `i`-th R1CS constraint
`(A_i · x) * (B_i · x) = C_i · x` (Definition 2.4, `main.tex:150-155`). -/
def SatisfiesRow (R : R1CS F m n) (i : Fin m) (x : Fin (n + 1) → F) : Prop :=
  (R.A i ⬝ᵥ x) * (R.B i ⬝ᵥ x) = R.C i ⬝ᵥ x

/-- Characterization of `SatisfiesRow`. -/
theorem satisfiesRow_iff {R : R1CS F m n} {i : Fin m} {x : Fin (n + 1) → F} :
    R.SatisfiesRow i x ↔ (R.A i ⬝ᵥ x) * (R.B i ⬝ᵥ x) = R.C i ⬝ᵥ x :=
  Iff.rfl

/-- Assignment `x` satisfies the R1CS `R` when `x 0 = 1` and every constraint row holds
(Definition 2.4, `main.tex:150-155`). -/
def Satisfies (R : R1CS F m n) (x : Fin (n + 1) → F) : Prop :=
  x 0 = 1 ∧ ∀ i : Fin m, R.SatisfiesRow i x

/-- Characterization of `Satisfies`. -/
theorem satisfies_iff {R : R1CS F m n} {x : Fin (n + 1) → F} :
    R.Satisfies x ↔ x 0 = 1 ∧ ∀ i : Fin m, R.SatisfiesRow i x :=
  Iff.rfl

/-- Literal equation printed at `main.tex:153`, `(A_i · x) * (B_i · x) = B_i · x`, which carries
a typographical `b` on the right-hand side instead of `c` (see `main.tex:154`). -/
def LiteralTypoSatisfiesRow (R : R1CS F m n) (i : Fin m) (x : Fin (n + 1) → F) : Prop :=
  (R.A i ⬝ᵥ x) * (R.B i ⬝ᵥ x) = R.B i ⬝ᵥ x

/-- Strict semantic equivalence of two R1CS systems on the same variable vector. -/
def Equivalent (R₁ : R1CS F m₁ n) (R₂ : R1CS F m₂ n) : Prop :=
  ∀ x : Fin (n + 1) → F, R₁.Satisfies x ↔ R₂.Satisfies x

/-- Characterization of `Equivalent`. -/
theorem equivalent_iff {R₁ : R1CS F m₁ n} {R₂ : R1CS F m₂ n} :
    R₁.Equivalent R₂ ↔ ∀ x : Fin (n + 1) → F, R₁.Satisfies x ↔ R₂.Satisfies x :=
  Iff.rfl

/-- Equivalence of two R1CS systems up to a variable permutation `σ : Equiv.Perm (Fin n)`. -/
def VarPermEquiv (R₁ : R1CS F m₁ n) (R₂ : R1CS F m₂ n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x : Fin (n + 1) → F, R₁.Satisfies x ↔ R₂.Satisfies (x ∘ liftPerm σ)

/-- Characterization of `VarPermEquiv`. -/
theorem varPermEquiv_iff {R₁ : R1CS F m₁ n} {R₂ : R1CS F m₂ n} {σ : Equiv.Perm (Fin n)} :
    R₁.VarPermEquiv R₂ σ ↔
      ∀ x : Fin (n + 1) → F, R₁.Satisfies x ↔ R₂.Satisfies (x ∘ liftPerm σ) :=
  Iff.rfl

/-- Semantic equivalence of two R1CS systems on `k` designated interface variables selected by
embeddings `ι₁ : Fin k ↪ Fin n₁` and `ι₂ : Fin k ↪ Fin n₂` (projecting out intermediate
variables). -/
def SemanticallyEquivOn {k : ℕ} (R₁ : R1CS F m₁ n₁) (R₂ : R1CS F m₂ n₂)
    (ι₁ : Fin k ↪ Fin n₁) (ι₂ : Fin k ↪ Fin n₂) : Prop :=
  ∀ y : Fin k → F,
    (∃ x : Fin (n₁ + 1) → F, R₁.Satisfies x ∧ ∀ j : Fin k, x (ι₁ j).succ = y j) ↔
    (∃ x : Fin (n₂ + 1) → F, R₂.Satisfies x ∧ ∀ j : Fin k, x (ι₂ j).succ = y j)

/-- Characterization of `SemanticallyEquivOn`. -/
theorem semanticallyEquivOn_iff {k : ℕ} {R₁ : R1CS F m₁ n₁} {R₂ : R1CS F m₂ n₂}
    {ι₁ : Fin k ↪ Fin n₁} {ι₂ : Fin k ↪ Fin n₂} :
    R₁.SemanticallyEquivOn R₂ ι₁ ι₂ ↔
      ∀ y : Fin k → F,
        (∃ x : Fin (n₁ + 1) → F, R₁.Satisfies x ∧ ∀ j : Fin k, x (ι₁ j).succ = y j) ↔
        (∃ x : Fin (n₂ + 1) → F, R₂.Satisfies x ∧ ∀ j : Fin k, x (ι₂ j).succ = y j) :=
  Iff.rfl

/-- Reflexivity of `SemanticallyEquivOn`. -/
theorem semanticallyEquivOn_refl {k : ℕ} (R : R1CS F m n) (ι : Fin k ↪ Fin n) :
    R.SemanticallyEquivOn R ι ι :=
  fun _ ↦ Iff.rfl

/-- Symmetry of `SemanticallyEquivOn`. -/
theorem SemanticallyEquivOn.symm {k : ℕ} {R₁ : R1CS F m₁ n₁} {R₂ : R1CS F m₂ n₂}
    {ι₁ : Fin k ↪ Fin n₁} {ι₂ : Fin k ↪ Fin n₂} (h : R₁.SemanticallyEquivOn R₂ ι₁ ι₂) :
    R₂.SemanticallyEquivOn R₁ ι₂ ι₁ :=
  fun y ↦ (h y).symm

/-- Transitivity of `SemanticallyEquivOn`. -/
theorem SemanticallyEquivOn.trans {k : ℕ} {R₁ : R1CS F m₁ n₁} {R₂ : R1CS F m₂ n₂}
    {R₃ : R1CS F m₃ n₃} {ι₁ : Fin k ↪ Fin n₁} {ι₂ : Fin k ↪ Fin n₂} {ι₃ : Fin k ↪ Fin n₃}
    (h₁₂ : R₁.SemanticallyEquivOn R₂ ι₁ ι₂) (h₂₃ : R₂.SemanticallyEquivOn R₃ ι₂ ι₃) :
    R₁.SemanticallyEquivOn R₃ ι₁ ι₃ :=
  fun y ↦ (h₁₂ y).trans (h₂₃ y)

/-- Reordering constraints preserves R1CS satisfiability identically. -/
theorem permuteRows_satisfies_iff (R : R1CS F m n) (τ : Equiv.Perm (Fin m))
    (x : Fin (n + 1) → F) :
    (R.permuteRows τ).Satisfies x ↔ R.Satisfies x := by
  have hrow : ∀ i : Fin m, (R.permuteRows τ).SatisfiesRow i x ↔ R.SatisfiesRow (τ i) x := by
    intro i
    simp [SatisfiesRow, permuteRows, Matrix.submatrix_apply, dotProduct]
  constructor
  · rintro ⟨hx0, hrows⟩
    refine ⟨hx0, fun i ↦ ?_⟩
    have hi := (hrow (τ.symm i)).mp (hrows (τ.symm i))
    simpa using hi
  · rintro ⟨hx0, hrows⟩
    exact ⟨hx0, fun i ↦ (hrow i).mpr (hrows (τ i))⟩

/-- Reordering constraints yields a strictly equivalent R1CS. -/
theorem permuteRows_equivalent (R : R1CS F m n) (τ : Equiv.Perm (Fin m)) :
    (R.permuteRows τ).Equivalent R :=
  permuteRows_satisfies_iff R τ

/-- Swapping `A` and `B` in any subset of constraints preserves satisfiability identically
(commutativity of multiplication, `main.tex:543`). -/
theorem swapRowAB_satisfies_iff (R : R1CS F m n) (s : Fin m → Bool) (x : Fin (n + 1) → F) :
    (R.swapRowAB s).Satisfies x ↔ R.Satisfies x := by
  have hrow : ∀ i : Fin m, (R.swapRowAB s).SatisfiesRow i x ↔ R.SatisfiesRow i x := by
    intro i
    cases hs : s i
    · simp [SatisfiesRow, swapRowAB, hs, dotProduct]
    · simp [SatisfiesRow, swapRowAB, hs, dotProduct, mul_comm]
  simp only [Satisfies, hrow]

/-- Swapping `A` and `B` rows yields a strictly equivalent R1CS. -/
theorem swapRowAB_equivalent (R : R1CS F m n) (s : Fin m → Bool) :
    (R.swapRowAB s).Equivalent R :=
  swapRowAB_satisfies_iff R s

private theorem dotProduct_comp_perm {α : Type*} [Fintype α]
    (v x : α → F) (e : Equiv.Perm α) :
    (v ∘ e) ⬝ᵥ x = v ⬝ᵥ (x ∘ e.symm) := by
  simp only [dotProduct, Function.comp_apply]
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  simp

/-- Permuting variables satisfies `R.permuteVars σ` at `x` iff `R` is satisfied at
`x ∘ (liftPerm σ).symm`. -/
theorem permuteVars_satisfies_iff (R : R1CS F m n) (σ : Equiv.Perm (Fin n))
    (x : Fin (n + 1) → F) :
    (R.permuteVars σ).Satisfies x ↔ R.Satisfies (x ∘ (liftPerm σ).symm) := by
  have hrow : ∀ i : Fin m,
      (R.permuteVars σ).SatisfiesRow i x ↔ R.SatisfiesRow i (x ∘ (liftPerm σ).symm) := by
    intro i
    change ((R.A i ∘ liftPerm σ) ⬝ᵥ x) * ((R.B i ∘ liftPerm σ) ⬝ᵥ x) =
        (R.C i ∘ liftPerm σ) ⬝ᵥ x ↔ _
    rw [dotProduct_comp_perm, dotProduct_comp_perm, dotProduct_comp_perm]
    rfl
  simp only [Satisfies, Function.comp_apply, liftPerm_symm, liftPerm_zero, hrow]

/-- Permuting variables produces a `VarPermEquiv` R1CS. -/
theorem permuteVars_varPermEquiv (R : R1CS F m n) (σ : Equiv.Perm (Fin n)) :
    R.VarPermEquiv (R.permuteVars σ) σ := by
  intro x
  rw [permuteVars_satisfies_iff]
  have hcomp : (x ∘ liftPerm σ) ∘ (liftPerm σ).symm = x := by
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [hcomp]

/-- Counterexample witnessing the typographical RHS in `main.tex:153`: over `PrimeField 7`, the
single multiplication constraint `x₁ * x₂ = x₃` is satisfied by `(1, 2, 3, 6)` under the intended
R1CS definition `(A · x) * (B · x) = C · x`, whereas the literal printed equation
`(A · x) * (B · x) = B · x` fails at the same assignment. -/
theorem literalTypo_ne_standard_r1cs :
    ∃ (R : R1CS (PrimeField 7) 1 3) (x : Fin 4 → PrimeField 7),
      R.Satisfies x ∧ ¬ R.LiteralTypoSatisfiesRow 0 x := by
  let R : R1CS (PrimeField 7) 1 3 :=
    { A := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
      B := Matrix.of fun _ j ↦ if j = 2 then 1 else 0
      C := Matrix.of fun _ j ↦ if j = 3 then 1 else 0 }
  let x : Fin 4 → PrimeField 7 := ![1, 2, 3, 6]
  refine ⟨R, x, ?_, ?_⟩
  · refine ⟨rfl, fun i ↦ ?_⟩
    fin_cases i
    change ((R.A 0 ⬝ᵥ x) * (R.B 0 ⬝ᵥ x) = R.C 0 ⬝ᵥ x)
    decide
  · change ¬ ((R.A 0 ⬝ᵥ x) * (R.B 0 ⬝ᵥ x) = R.B 0 ⬝ᵥ x)
    decide

end Semantics

/-! ### Definition 2.5: R1CS Paradigm -/

section Paradigm

variable {F : Type*} {m n : ℕ}

/-- A coefficient row vector is purely constant when every variable entry `j.succ` is `0`. -/
def IsConstVec [Zero F] (v : Fin (n + 1) → F) : Prop :=
  ∀ j : Fin n, v j.succ = 0

/-- Characterization of `IsConstVec`. -/
theorem isConstVec_iff [Zero F] {v : Fin (n + 1) → F} :
    IsConstVec v ↔ ∀ j : Fin n, v j.succ = 0 :=
  Iff.rfl

/-- Row `i` of `R` is a linear constraint (contains no multiplication between two variables):
at least one of `A i` or `B i` has zero coefficient on every variable. -/
def IsLinearRow [Zero F] (R : R1CS F m n) (i : Fin m) : Prop :=
  IsConstVec (R.A i) ∨ IsConstVec (R.B i)

/-- Characterization of `IsLinearRow`. -/
theorem isLinearRow_iff [Zero F] {R : R1CS F m n} {i : Fin m} :
    R.IsLinearRow i ↔ IsConstVec (R.A i) ∨ IsConstVec (R.B i) :=
  Iff.rfl

/-- Row `i` of `R` is a pure variable multiplication constraint `x_a * x_b = x_c` with no other
operators (Definition 2.5 item 1, `main.tex:180`, and Section 4.5, `main.tex:543`). -/
def IsPureQuadraticRow [Zero F] [One F] (R : R1CS F m n) (i : Fin m) : Prop :=
  ∃ a b c : Fin n,
    R.A i = Pi.single a.succ 1 ∧
    R.B i = Pi.single b.succ 1 ∧
    R.C i = Pi.single c.succ 1

/-- Characterization of `IsPureQuadraticRow`. -/
theorem isPureQuadraticRow_iff [Zero F] [One F] {R : R1CS F m n} {i : Fin m} :
    R.IsPureQuadraticRow i ↔
      ∃ a b c : Fin n,
        R.A i = Pi.single a.succ 1 ∧
        R.B i = Pi.single b.succ 1 ∧
        R.C i = Pi.single c.succ 1 :=
  Iff.rfl

/-- Over a scalar type with `1 ≠ 0`, a pure quadratic row is never a linear row. -/
theorem IsPureQuadraticRow.not_isLinearRow [Zero F] [One F] [NeZero (1 : F)]
    {R : R1CS F m n} {i : Fin m} (hq : R.IsPureQuadraticRow i) : ¬ R.IsLinearRow i := by
  rcases hq with ⟨a, b, _, hA, hB, _⟩
  rintro (hlinA | hlinB)
  · have h1 := hlinA a
    rw [hA, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  · have h1 := hlinB b
    rw [hB, Pi.single_eq_same] at h1
    exact one_ne_zero h1

/-- Requirement 1 of the R1CS paradigm (Definition 2.5 item 1, `main.tex:180`): every constraint
containing multiplication between variables is a pure multiplication constraint with no other
operators. -/
def SatisfiesReq1 [Zero F] [One F] (R : R1CS F m n) : Prop :=
  ∀ i : Fin m, R.IsPureQuadraticRow i ∨ R.IsLinearRow i

/-- Characterization of `SatisfiesReq1`. -/
theorem satisfiesReq1_iff [Zero F] [One F] {R : R1CS F m n} :
    R.SatisfiesReq1 ↔ ∀ i : Fin m, R.IsPureQuadraticRow i ∨ R.IsLinearRow i :=
  Iff.rfl

/-- Variable `v` occurs with a nonzero coefficient in row `i` of `R`. -/
def VarInRow [Zero F] (R : R1CS F m n) (i : Fin m) (v : Fin n) : Prop :=
  R.A i v.succ ≠ 0 ∨ R.B i v.succ ≠ 0 ∨ R.C i v.succ ≠ 0

/-- Characterization of `VarInRow`. -/
theorem varInRow_iff [Zero F] {R : R1CS F m n} {i : Fin m} {v : Fin n} :
    R.VarInRow i v ↔ R.A i v.succ ≠ 0 ∨ R.B i v.succ ≠ 0 ∨ R.C i v.succ ≠ 0 :=
  Iff.rfl

/-- Variable `v` occurs in at least one non-linear (quadratic) constraint of `R`. -/
def VarInQuadRow [Zero F] (R : R1CS F m n) (v : Fin n) : Prop :=
  ∃ i : Fin m, ¬ R.IsLinearRow i ∧ R.VarInRow i v

/-- Characterization of `VarInQuadRow`. -/
theorem varInQuadRow_iff [Zero F] {R : R1CS F m n} {v : Fin n} :
    R.VarInQuadRow v ↔ ∃ i : Fin m, ¬ R.IsLinearRow i ∧ R.VarInRow i v :=
  Iff.rfl

/-- Constant term `A_{i,0} B_{i,0} - C_{i,0}` of a linear row `i`. -/
def linearRowConst [CommRing F] (R : R1CS F m n) (i : Fin m) : F :=
  R.A i 0 * R.B i 0 - R.C i 0

/-- Equation for `linearRowConst`. -/
theorem linearRowConst_eq [CommRing F] (R : R1CS F m n) (i : Fin m) :
    R.linearRowConst i = R.A i 0 * R.B i 0 - R.C i 0 := by
  rw [linearRowConst]

/-- Coefficient of variable `v` in a linear row `i`:
`A_{i,v+1} B_{i,0} + A_{i,0} B_{i,v+1} - C_{i,v+1}`. -/
def linearRowVarCoeff [CommRing F] (R : R1CS F m n) (i : Fin m) (v : Fin n) : F :=
  R.A i v.succ * R.B i 0 + R.A i 0 * R.B i v.succ - R.C i v.succ

/-- Equation for `linearRowVarCoeff`. -/
theorem linearRowVarCoeff_eq [CommRing F] (R : R1CS F m n) (i : Fin m) (v : Fin n) :
    R.linearRowVarCoeff i v = R.A i v.succ * R.B i 0 + R.A i 0 * R.B i v.succ - R.C i v.succ := by
  rw [linearRowVarCoeff]

/-- Exact affine characterization of a linear R1CS row when `x 0 = 1`. -/
theorem satisfiesRow_iff_linear [CommRing F] {R : R1CS F m n} {i : Fin m}
    (hlin : R.IsLinearRow i) {x : Fin (n + 1) → F} (hx0 : x 0 = 1) :
    R.SatisfiesRow i x ↔
      R.linearRowConst i + ∑ v : Fin n, R.linearRowVarCoeff i v * x v.succ = 0 := by
  have hdot : ∀ u : Fin (n + 1) → F, u ⬝ᵥ x = u 0 + ∑ v : Fin n, u v.succ * x v.succ := by
    intro u
    rw [dotProduct, Fin.sum_univ_succ, hx0, mul_one]
  rw [satisfiesRow_iff, ← sub_eq_zero, hdot (R.A i), hdot (R.B i), hdot (R.C i)]
  rcases hlin with hA | hB
  · have hsumA : ∑ v : Fin n, R.A i v.succ * x v.succ = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hA v, zero_mul]
    rw [hsumA, add_zero]
    have hcoeff : ∑ v : Fin n, R.linearRowVarCoeff i v * x v.succ =
        R.A i 0 * (∑ v : Fin n, R.B i v.succ * x v.succ) -
          ∑ v : Fin n, R.C i v.succ * x v.succ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [linearRowVarCoeff, hA v, zero_mul, zero_add]
      ring
    rw [hcoeff, linearRowConst]
    have heq : R.A i 0 * (R.B i 0 + ∑ v : Fin n, R.B i v.succ * x v.succ) -
          (R.C i 0 + ∑ v : Fin n, R.C i v.succ * x v.succ) =
        R.A i 0 * R.B i 0 - R.C i 0 +
          (R.A i 0 * ∑ v : Fin n, R.B i v.succ * x v.succ -
            ∑ v : Fin n, R.C i v.succ * x v.succ) := by ring
    rw [heq]
  · have hsumB : ∑ v : Fin n, R.B i v.succ * x v.succ = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hB v, zero_mul]
    rw [hsumB, add_zero]
    have hcoeff : ∑ v : Fin n, R.linearRowVarCoeff i v * x v.succ =
        (∑ v : Fin n, R.A i v.succ * x v.succ) * R.B i 0 -
          ∑ v : Fin n, R.C i v.succ * x v.succ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [linearRowVarCoeff, hB v, mul_zero, add_zero]
      ring
    rw [hcoeff, linearRowConst]
    have heq : (R.A i 0 + ∑ v : Fin n, R.A i v.succ * x v.succ) * R.B i 0 -
          (R.C i 0 + ∑ v : Fin n, R.C i v.succ * x v.succ) =
        R.A i 0 * R.B i 0 - R.C i 0 +
          ((∑ v : Fin n, R.A i v.succ * x v.succ) * R.B i 0 -
            ∑ v : Fin n, R.C i v.succ * x v.succ) := by ring
    rw [heq]

/-- Row `i` linearly defines intermediate variable `v` when `i` is linear, `v` does not appear
in any quadratic constraint, and `v` has a unit coefficient in row `i`. -/
def IsLinearDefinerOf [CommRing F] (R : R1CS F m n) (i : Fin m) (v : Fin n) : Prop :=
  R.IsLinearRow i ∧ ¬ R.VarInQuadRow v ∧ IsUnit (R.linearRowVarCoeff i v)

/-- Characterization of `IsLinearDefinerOf`. -/
theorem isLinearDefinerOf_iff [CommRing F] {R : R1CS F m n} {i : Fin m} {v : Fin n} :
    R.IsLinearDefinerOf i v ↔
      R.IsLinearRow i ∧ ¬ R.VarInQuadRow v ∧ IsUnit (R.linearRowVarCoeff i v) :=
  Iff.rfl

/-- Requirement 2 of the R1CS paradigm (Definition 2.5 item 2, `main.tex:181`): no linear
constraint references an intermediate (non-external) variable linearly defined by another linear
constraint. -/
def SatisfiesReq2 [CommRing F] (R : R1CS F m n) (extVars : Set (Fin n)) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ v : Fin n, v ∉ extVars →
    R.IsLinearDefinerOf i v → R.IsLinearRow j → R.linearRowVarCoeff j v = 0

/-- Characterization of `SatisfiesReq2`. -/
theorem satisfiesReq2_iff [CommRing F] {R : R1CS F m n} {extVars : Set (Fin n)} :
    R.SatisfiesReq2 extVars ↔
      ∀ i j : Fin m, i ≠ j → ∀ v : Fin n, v ∉ extVars →
        R.IsLinearDefinerOf i v → R.IsLinearRow j → R.linearRowVarCoeff j v = 0 :=
  Iff.rfl

/-- Requirement 3 of the R1CS paradigm (Definition 2.5 item 3, `main.tex:182`, and Sections
4.5–4.6, `main.tex:540-608`): quadratic constraints precede linear constraints (`×` in front of
`+`), rows within each class are sorted in descending `rowWeight`, pure quadratic rows orient
their `A`/`B` factors with the higher-key variable in `A`, and variables are sorted in
descending `varKey`. -/
def SatisfiesReq3 [Zero F] [One F] {κ : Type*} [LinearOrder κ] (R : R1CS F m n)
    (rowWeight : Fin m → ℝ) (varKey : Fin n → κ) : Prop :=
  (∀ i j : Fin m, R.IsPureQuadraticRow i → R.IsLinearRow j → i < j) ∧
  (∀ i j : Fin m, i ≤ j →
    ((R.IsPureQuadraticRow i ∧ R.IsPureQuadraticRow j) ∨
      (R.IsLinearRow i ∧ R.IsLinearRow j)) →
    rowWeight j ≤ rowWeight i) ∧
  (∀ (i : Fin m) (a b c : Fin n),
    R.A i = Pi.single a.succ 1 →
    R.B i = Pi.single b.succ 1 →
    R.C i = Pi.single c.succ 1 →
    varKey b ≤ varKey a) ∧
  (∀ u v : Fin n, u ≤ v → varKey v ≤ varKey u)

/-- Characterization of `SatisfiesReq3`. -/
theorem satisfiesReq3_iff [Zero F] [One F] {κ : Type*} [LinearOrder κ] {R : R1CS F m n}
    {rowWeight : Fin m → ℝ} {varKey : Fin n → κ} :
    R.SatisfiesReq3 rowWeight varKey ↔
      (∀ i j : Fin m, R.IsPureQuadraticRow i → R.IsLinearRow j → i < j) ∧
      (∀ i j : Fin m, i ≤ j →
        ((R.IsPureQuadraticRow i ∧ R.IsPureQuadraticRow j) ∨
          (R.IsLinearRow i ∧ R.IsLinearRow j)) →
        rowWeight j ≤ rowWeight i) ∧
      (∀ (i : Fin m) (a b c : Fin n),
        R.A i = Pi.single a.succ 1 →
        R.B i = Pi.single b.succ 1 →
        R.C i = Pi.single c.succ 1 →
        varKey b ≤ varKey a) ∧
      (∀ u v : Fin n, u ≤ v → varKey v ≤ varKey u) :=
  Iff.rfl

/-- An R1CS is in the R1CS paradigm (Definition 2.5, `main.tex:177-184`) when it satisfies
Requirements 1, 2, and 3. -/
def IsParadigm [CommRing F] {κ : Type*} [LinearOrder κ] (R : R1CS F m n)
    (extVars : Set (Fin n)) (rowWeight : Fin m → ℝ) (varKey : Fin n → κ) : Prop :=
  R.SatisfiesReq1 ∧ R.SatisfiesReq2 extVars ∧ R.SatisfiesReq3 rowWeight varKey

/-- Characterization of `IsParadigm`. -/
theorem isParadigm_iff [CommRing F] {κ : Type*} [LinearOrder κ] {R : R1CS F m n}
    {extVars : Set (Fin n)} {rowWeight : Fin m → ℝ} {varKey : Fin n → κ} :
    R.IsParadigm extVars rowWeight varKey ↔
      R.SatisfiesReq1 ∧ R.SatisfiesReq2 extVars ∧ R.SatisfiesReq3 rowWeight varKey :=
  Iff.rfl

end Paradigm

end R1CS

/-! ### Section 2.4: Data Flow Graphs -/

/-- A bipartite directed data flow graph `G = ⟨A ∪ L, E⟩` with actors `A`, links `L`, and
directed edges `E ⊆ (A × L) ∪ (L × A)` (Definition 2.6, `main.tex:207-222`), built directly on
Mathlib's `Digraph` and `Digraph.completeBipartiteGraph`. -/
@[ext]
structure DataFlowGraph (A L : Type*) where
  /-- Underlying directed graph on the disjoint union `A ⊕ L` of actors and links. -/
  graph : Digraph (A ⊕ L)
  /-- Bipartiteness invariant: all edges connect actors to links or links to actors. -/
  isBipartite : graph ≤ Digraph.completeBipartiteGraph A L

namespace DataFlowGraph

variable {A L : Type*}

/-- Construct a `DataFlowGraph` from explicit actor-to-link and link-to-actor relations. -/
@[expose]
def ofRelations (actToLink : A → L → Prop) (linkToAct : L → A → Prop) : DataFlowGraph A L where
  graph :=
    { Adj := fun u v ↦
        match u, v with
        | .inl a, .inr l => actToLink a l
        | .inr l, .inl a => linkToAct l a
        | _, _ => False }
  isBipartite u v huv := by
    cases u <;> cases v <;> simp_all [Digraph.completeBipartiteGraph]

@[simp]
theorem ofRelations_adj_inl_inr (actToLink : A → L → Prop) (linkToAct : L → A → Prop)
    (a : A) (l : L) :
    (ofRelations actToLink linkToAct).graph.Adj (.inl a) (.inr l) ↔ actToLink a l :=
  Iff.rfl

@[simp]
theorem ofRelations_adj_inr_inl (actToLink : A → L → Prop) (linkToAct : L → A → Prop)
    (l : L) (a : A) :
    (ofRelations actToLink linkToAct).graph.Adj (.inr l) (.inl a) ↔ linkToAct l a :=
  Iff.rfl

/-- No edge in a data flow graph connects two actors (`main.tex:219`). -/
theorem not_adj_actor_actor (G : DataFlowGraph A L) (a₁ a₂ : A) :
    ¬ G.graph.Adj (.inl a₁) (.inl a₂) := by
  intro h
  have hb := G.isBipartite h
  simp [Digraph.completeBipartiteGraph] at hb

/-- No edge in a data flow graph connects two links (`main.tex:219`). -/
theorem not_adj_link_link (G : DataFlowGraph A L) (l₁ l₂ : L) :
    ¬ G.graph.Adj (.inr l₁) (.inr l₂) := by
  intro h
  have hb := G.isBipartite h
  simp [Digraph.completeBipartiteGraph] at hb

/-- Every edge of a data flow graph goes either from an actor to a link or from a link to an
actor. -/
theorem adj_cases (G : DataFlowGraph A L) {u v : A ⊕ L} (h : G.graph.Adj u v) :
    (∃ a l, u = .inl a ∧ v = .inr l) ∨ (∃ l a, u = .inr l ∧ v = .inl a) := by
  cases u with
  | inl a =>
    cases v with
    | inl a' => exact absurd h (G.not_adj_actor_actor a a')
    | inr l => exact Or.inl ⟨a, l, rfl, rfl⟩
  | inr l =>
    cases v with
    | inl a => exact Or.inr ⟨l, a, rfl, rfl⟩
    | inr l' => exact absurd h (G.not_adj_link_link l l')

end DataFlowGraph

end Papers.arxiv_2309_04274
