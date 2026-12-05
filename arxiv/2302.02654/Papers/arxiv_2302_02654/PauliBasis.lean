module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Mocherla, Lingling Lao, Dan E.
   Browne, "Extending Matchgate Simulation Methods to Universal Quantum Circuits",
   arXiv:2302.02654v1, https://arxiv.org/abs/2302.02654v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pauli Basis, Pauli Transfer Matrix, and Pauli Rank (Section 1.3)

This module defines single-qubit Pauli operators (`pauliI`, `pauliX`, `pauliY`, `pauliZ`, reusing
`Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`), $n$-qubit Pauli strings `pauliString`, the
orthogonal Pauli basis `pauliBasis`, Pauli-basis state/observable vectors (`pauliStateVec`,
`pauliObsVec`), the normalized Pauli transfer matrix (`pauliTransferMatrix`), **Equation (6)**
(`pauliBasis_expectation`), and **Definition 1** (`pauliRank`, `main.tex:245-247`).
-/

public section

namespace Papers.arxiv_2302_02654

open scoped Matrix ComplexConjugate

/-- An $n$-qubit operator represented as a $2^n \times 2^n$ complex matrix indexed by
computational-basis bitstrings `Fin n → Bool`. -/
abbrev QubitMat (n : ℕ) : Type :=
  Matrix (Fin n → Bool) (Fin n → Bool) ℂ

/-! ### Single-qubit Pauli operators -/

/-- Labels for the four single-qubit Pauli operators $\{I, X, Y, Z\}$. -/
inductive PauliLabel : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr, Inhabited

/-- Enumeration of the four single-qubit Pauli labels. -/
def pauliLabelEquivFin : PauliLabel ≃ Fin 4 where
  toFun
    | .I => 0
    | .X => 1
    | .Y => 2
    | .Z => 3
  invFun
    | ⟨0, _⟩ => .I
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .Y
    | ⟨3, _⟩ => .Z
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance instFintypePauliLabel : Fintype PauliLabel :=
  Fintype.ofEquiv (Fin 4) pauliLabelEquivFin.symm

/-- There are exactly 4 single-qubit Pauli labels. -/
theorem card_pauliLabel : Fintype.card PauliLabel = 4 := by
  simpa using Fintype.card_congr pauliLabelEquivFin

/-- Single-qubit identity matrix $I$. -/
def pauliI : Matrix Bool Bool ℂ := 1

/-- Single-qubit Pauli-$X$ matrix, imported from `Cslib.Quantum.pauliX`. -/
noncomputable abbrev pauliX : Matrix Bool Bool ℂ := Cslib.Quantum.pauliX

/-- Single-qubit Pauli-$Y$ matrix $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ if b = !c then (if b then Complex.I else -Complex.I) else 0

/-- Single-qubit Pauli-$Z$ matrix, imported from `Cslib.Quantum.pauliZ`. -/
noncomputable abbrev pauliZ : Matrix Bool Bool ℂ := Cslib.Quantum.pauliZ

/-- Entry formula for `pauliY`. -/
@[simp]
theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  rfl

/-- Single-qubit Pauli matrix indexed by `PauliLabel`. -/
noncomputable def singlePauli : PauliLabel → Matrix Bool Bool ℂ
  | .I => pauliI
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

@[simp] theorem singlePauli_I : singlePauli .I = pauliI := by rfl
@[simp] theorem singlePauli_X : singlePauli .X = pauliX := by rfl
@[simp] theorem singlePauli_Y : singlePauli .Y = pauliY := by rfl
@[simp] theorem singlePauli_Z : singlePauli .Z = pauliZ := by rfl

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply]

/-- `pauliY` squares to the identity. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `pauliY` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup Bool ℂ :=
  pauliY_isHermitian.mem_unitaryGroup_of_mul_self pauliY_mul_self

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem singlePauli_isHermitian (a : PauliLabel) : (singlePauli a).IsHermitian := by
  cases a with
  | I => exact Matrix.isHermitian_one
  | X => exact Cslib.Quantum.pauliX_isHermitian
  | Y => exact pauliY_isHermitian
  | Z => exact Cslib.Quantum.pauliZ_isHermitian

/-- Every single-qubit Pauli matrix squares to the identity. -/
theorem singlePauli_mul_self (a : PauliLabel) : singlePauli a * singlePauli a = 1 := by
  cases a with
  | I => simp [pauliI]
  | X => exact Cslib.Quantum.pauliX_mul_self
  | Y => exact pauliY_mul_self
  | Z => exact Cslib.Quantum.pauliZ_mul_self

/-- Every single-qubit Pauli matrix is unitary. -/
theorem singlePauli_mem_unitaryGroup (a : PauliLabel) :
    singlePauli a ∈ Matrix.unitaryGroup Bool ℂ :=
  (singlePauli_isHermitian a).mem_unitaryGroup_of_mul_self (singlePauli_mul_self a)

/-- Product relation $X Y = i Z$. -/
theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- Product relation $Y X = -i Z$. -/
theorem pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- Product relation $Y Z = i X$. -/
theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- Product relation $Z Y = -i X$. -/
theorem pauliZ_mul_pauliY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- Product relation $Z X = i Y$. -/
theorem pauliZ_mul_pauliX_eq : pauliZ * pauliX = Complex.I • pauliY := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- Product relation $X Z = -i Y$. -/
theorem pauliX_mul_pauliZ_eq : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- Trace of a single-qubit Pauli matrix: $2$ for $I$ and $0$ for $X, Y, Z$. -/
theorem trace_singlePauli (a : PauliLabel) :
    (singlePauli a).trace = if a = .I then 2 else 0 := by
  cases a <;>
    simp [Matrix.trace, Matrix.diag, pauliI, Cslib.Quantum.pauliX_apply,
      Cslib.Quantum.pauliZ_apply]

/-- Hilbert–Schmidt orthogonality of single-qubit Pauli matrices:
$\mathrm{Tr}(\sigma_a \sigma_b) = 2 \delta_{a, b}$. -/
theorem trace_singlePauli_mul (a b : PauliLabel) :
    (singlePauli a * singlePauli b).trace = if a = b then 2 else 0 := by
  cases a <;> cases b <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliI,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply] <;>
    ring

/-- The product of two single-qubit Pauli labels in the Pauli group modulo phase. -/
@[expose]
def pauliLabelMul : PauliLabel → PauliLabel → PauliLabel
  | .I, b => b
  | a, .I => a
  | .X, .X => .I
  | .Y, .Y => .I
  | .Z, .Z => .I
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .Y, .Z => .X
  | .Z, .Y => .X
  | .Z, .X => .Y
  | .X, .Z => .Y

/-- The complex phase factor in $\sigma_a \sigma_b = \phi(a, b) \sigma_{a \cdot b}$. -/
@[expose]
def pauliLabelPhase : PauliLabel → PauliLabel → ℂ
  | .X, .Y => Complex.I
  | .Y, .Z => Complex.I
  | .Z, .X => Complex.I
  | .Y, .X => -Complex.I
  | .Z, .Y => -Complex.I
  | .X, .Z => -Complex.I
  | _, _ => 1

/-- Every product of two single-qubit Paulis is a unit phase times a single-qubit Pauli. -/
theorem singlePauli_mul_eq (a b : PauliLabel) :
    singlePauli a * singlePauli b =
      pauliLabelPhase a b • singlePauli (pauliLabelMul a b) := by
  cases a <;> cases b <;>
    simp [pauliLabelPhase, pauliLabelMul, pauliI, pauliX_mul_pauliY, pauliY_mul_pauliX,
      pauliY_mul_pauliZ, pauliZ_mul_pauliY, pauliZ_mul_pauliX_eq, pauliX_mul_pauliZ_eq,
      Cslib.Quantum.pauliX_mul_self, pauliY_mul_self, Cslib.Quantum.pauliZ_mul_self]

/-- Every single-qubit Pauli product phase is nonzero. -/
theorem pauliLabelPhase_ne_zero (a b : PauliLabel) : pauliLabelPhase a b ≠ 0 := by
  cases a <;> cases b <;> simp [pauliLabelPhase]

/-- Left identity for `pauliLabelMul`. -/
@[simp]
theorem pauliLabelMul_I_left (a : PauliLabel) : pauliLabelMul .I a = a := by
  cases a <;> rfl

/-- Right identity for `pauliLabelMul`. -/
@[simp]
theorem pauliLabelMul_I_right (a : PauliLabel) : pauliLabelMul a .I = a := by
  cases a <;> rfl

/-- Self-cancellation for `pauliLabelMul`. -/
@[simp]
theorem pauliLabelMul_self (a : PauliLabel) : pauliLabelMul a a = .I := by
  cases a <;> rfl

/-- Cyclic Pauli label product `X * Y = Z`. -/
@[simp]
theorem pauliLabelMul_X_Y : pauliLabelMul .X .Y = .Z := rfl

/-- Anticyclic Pauli label product `Y * X = Z`. -/
@[simp]
theorem pauliLabelMul_Y_X : pauliLabelMul .Y .X = .Z := rfl

/-- Cyclic Pauli label product `Y * Z = X`. -/
@[simp]
theorem pauliLabelMul_Y_Z : pauliLabelMul .Y .Z = .X := rfl

/-- Anticyclic Pauli label product `Z * Y = X`. -/
@[simp]
theorem pauliLabelMul_Z_Y : pauliLabelMul .Z .Y = .X := rfl

/-- Cyclic Pauli label product `Z * X = Y`. -/
@[simp]
theorem pauliLabelMul_Z_X : pauliLabelMul .Z .X = .Y := rfl

/-- Anticyclic Pauli label product `X * Z = Y`. -/
@[simp]
theorem pauliLabelMul_X_Z : pauliLabelMul .X .Z = .Y := rfl

/-- Left identity phase for `pauliLabelPhase`. -/
@[simp]
theorem pauliLabelPhase_I_left (a : PauliLabel) : pauliLabelPhase .I a = 1 := by
  cases a <;> rfl

/-- Right identity phase for `pauliLabelPhase`. -/
@[simp]
theorem pauliLabelPhase_I_right (a : PauliLabel) : pauliLabelPhase a .I = 1 := by
  cases a <;> rfl

/-- Self-product phase for `pauliLabelPhase`. -/
@[simp]
theorem pauliLabelPhase_self (a : PauliLabel) : pauliLabelPhase a a = 1 := by
  cases a <;> rfl

/-- Cyclic Pauli phase `phi(X, Y) = i`. -/
@[simp]
theorem pauliLabelPhase_X_Y : pauliLabelPhase .X .Y = Complex.I := rfl

/-- Anticyclic Pauli phase `phi(Y, X) = -i`. -/
@[simp]
theorem pauliLabelPhase_Y_X : pauliLabelPhase .Y .X = -Complex.I := rfl

/-- Cyclic Pauli phase `phi(Y, Z) = i`. -/
@[simp]
theorem pauliLabelPhase_Y_Z : pauliLabelPhase .Y .Z = Complex.I := rfl

/-- Anticyclic Pauli phase `phi(Z, Y) = -i`. -/
@[simp]
theorem pauliLabelPhase_Z_Y : pauliLabelPhase .Z .Y = -Complex.I := rfl

/-- Cyclic Pauli phase `phi(Z, X) = i`. -/
@[simp]
theorem pauliLabelPhase_Z_X : pauliLabelPhase .Z .X = Complex.I := rfl

/-- Anticyclic Pauli phase `phi(X, Z) = -i`. -/
@[simp]
theorem pauliLabelPhase_X_Z : pauliLabelPhase .X .Z = -Complex.I := rfl

/-- Commutation sign ratio for single-qubit Pauli product phases. -/
theorem pauliLabelPhase_comm_ratio (a b : PauliLabel) :
    pauliLabelPhase a b =
      (if a ≠ .I ∧ b ≠ .I ∧ a ≠ b then (-1 : ℂ) else 1) * pauliLabelPhase b a := by
  cases a <;> cases b <;> simp

/-- Entry formula for the Pauli-$Z$ matrix `pauliZ`. -/
theorem pauliZ_apply (a b : Bool) :
    pauliZ a b = if a = b then (if a then -1 else 1) else 0 :=
  Cslib.Quantum.pauliZ_apply a b

/-! ### $n$-qubit Pauli strings and Pauli basis -/

/-- The $n$-qubit Pauli string $\bigotimes_{i=0}^{n-1} \sigma_{p(i)}$ acting on bitstrings
`Fin n → Bool`. -/
noncomputable def pauliString (n : ℕ) (p : Fin n → PauliLabel) : QubitMat n :=
  Matrix.of fun x y ↦ ∏ i : Fin n, singlePauli (p i) (x i) (y i)

/-- Entry formula for `pauliString`. -/
@[simp]
theorem pauliString_apply (n : ℕ) (p : Fin n → PauliLabel) (x y : Fin n → Bool) :
    pauliString n p x y = ∏ i : Fin n, singlePauli (p i) (x i) (y i) := by
  rfl

/-- The all-identity Pauli string is the identity matrix. -/
theorem pauliString_const_I (n : ℕ) :
    pauliString n (fun _ ↦ .I) = 1 := by
  ext x y
  simp only [pauliString_apply, singlePauli_I, pauliI, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Multiplication of two $n$-qubit Pauli strings factors coordinatewise. -/
theorem pauliString_mul_apply (n : ℕ) (p q : Fin n → PauliLabel) (x z : Fin n → Bool) :
    (pauliString n p * pauliString n q) x z =
      ∏ i : Fin n, (singlePauli (p i) * singlePauli (q i)) (x i) (z i) := by
  calc
    (pauliString n p * pauliString n q) x z
      = ∑ y : Fin n → Bool,
          (∏ i : Fin n, singlePauli (p i) (x i) (y i)) *
            (∏ i : Fin n, singlePauli (q i) (y i) (z i)) := by
        simp [Matrix.mul_apply]
    _ = ∑ y : Fin n → Bool,
          ∏ i : Fin n, singlePauli (p i) (x i) (y i) * singlePauli (q i) (y i) (z i) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ b : Bool, singlePauli (p i) (x i) b * singlePauli (q i) b (z i) :=
        (Fintype.prod_sum fun i b ↦ singlePauli (p i) (x i) b * singlePauli (q i) b (z i)).symm
    _ = ∏ i : Fin n, (singlePauli (p i) * singlePauli (q i)) (x i) (z i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rfl

/-- Product of two $n$-qubit Pauli strings as a phase times a Pauli string. -/
theorem pauliString_mul (n : ℕ) (p q : Fin n → PauliLabel) :
    pauliString n p * pauliString n q =
      (∏ i : Fin n, pauliLabelPhase (p i) (q i)) •
        pauliString n (fun i ↦ pauliLabelMul (p i) (q i)) := by
  ext x z
  rw [pauliString_mul_apply, Matrix.smul_apply, smul_eq_mul, pauliString_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [singlePauli_mul_eq]
  rfl

/-- Every $n$-qubit Pauli string is Hermitian. -/
theorem pauliString_isHermitian (n : ℕ) (p : Fin n → PauliLabel) :
    (pauliString n p).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliString_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h := congr_fun (congr_fun (singlePauli_isHermitian (p i)) (x i)) (y i)
  simpa [Matrix.conjTranspose_apply] using h

/-- Every $n$-qubit Pauli string squares to the identity. -/
theorem pauliString_mul_self (n : ℕ) (p : Fin n → PauliLabel) :
    pauliString n p * pauliString n p = 1 := by
  ext x z
  rw [pauliString_mul_apply]
  have h1 : ∀ i : Fin n, singlePauli (p i) * singlePauli (p i) = 1 := fun i ↦
    singlePauli_mul_self (p i)
  simp only [h1, Matrix.one_apply]
  by_cases h : x = z
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Every $n$-qubit Pauli string is unitary. -/
theorem pauliString_mem_unitaryGroup (n : ℕ) (p : Fin n → PauliLabel) :
    pauliString n p ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (pauliString_isHermitian n p).mem_unitaryGroup_of_mul_self (pauliString_mul_self n p)

/-- Trace of a single $n$-qubit Pauli string. -/
theorem trace_pauliString (n : ℕ) (p : Fin n → PauliLabel) :
    (pauliString n p).trace = if p = fun _ ↦ .I then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag, pauliString_apply]
  have hprod :
      ∏ i : Fin n, ∑ b : Bool, singlePauli (p i) b b =
        ∑ x : Fin n → Bool, ∏ i : Fin n, singlePauli (p i) (x i) (x i) :=
    Fintype.prod_sum fun i b ↦ singlePauli (p i) b b
  rw [← hprod]
  have htr : ∀ i : Fin n, ∑ b : Bool, singlePauli (p i) b b = if p i = .I then 2 else 0 :=
    fun i ↦ trace_singlePauli (p i)
  simp only [htr]
  by_cases h : p = fun _ ↦ .I
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ .I := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Hilbert–Schmidt orthogonality of $n$-qubit Pauli strings:
$\mathrm{Tr}(P_p P_q) = 2^n \delta_{p, q}$. -/
theorem trace_pauliString_mul (n : ℕ) (p q : Fin n → PauliLabel) :
    (pauliString n p * pauliString n q).trace = if p = q then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag, pauliString_mul_apply]
  have hprod :
      ∏ i : Fin n, ∑ b : Bool, (singlePauli (p i) * singlePauli (q i)) b b =
        ∑ x : Fin n → Bool, ∏ i : Fin n, (singlePauli (p i) * singlePauli (q i)) (x i) (x i) :=
    Fintype.prod_sum fun i b ↦ (singlePauli (p i) * singlePauli (q i)) b b
  rw [← hprod]
  have htr : ∀ i : Fin n,
      ∑ b : Bool, (singlePauli (p i) * singlePauli (q i)) b b = if p i = q i then 2 else 0 :=
    fun i ↦ trace_singlePauli_mul (p i) (q i)
  simp only [htr]
  by_cases h : p = q
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The $n$-qubit Pauli strings are linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_pauliString (n : ℕ) :
    LinearIndependent ℂ (pauliString n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have htr : ((pauliString n p) * ∑ q, c q • pauliString n q).trace = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.mul_sum, Matrix.trace_sum] at htr
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliString_mul, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at htr
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  exact (mul_eq_zero.mp htr).resolve_right h2

/-- The $n$-qubit Pauli strings form a $\mathbb{C}$-basis of `QubitMat n`. -/
noncomputable def pauliBasis (n : ℕ) :
    Module.Basis (Fin n → PauliLabel) ℂ (QubitMat n) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliString n) (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, card_pauliLabel]
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_mul, ← pow_add, two_mul])

/-- Applying `pauliBasis n` gives `pauliString n`. -/
@[simp]
theorem pauliBasis_apply (n : ℕ) (p : Fin n → PauliLabel) :
    pauliBasis n p = pauliString n p := by
  simp [pauliBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Coordinates of a matrix in `pauliBasis n` are $2^{-n} \mathrm{Tr}(P_p M)$. -/
theorem pauliBasis_repr (n : ℕ) (M : QubitMat n) (p : Fin n → PauliLabel) :
    (pauliBasis n).repr M p = ((2 : ℂ) ^ n)⁻¹ * (pauliString n p * M).trace := by
  have hdecomp : M = ∑ q, (pauliBasis n).repr M q • pauliString n q := by
    simpa [pauliBasis_apply] using ((pauliBasis n).sum_repr M).symm
  have htr : (pauliString n p * M).trace = (pauliBasis n).repr M p * (2 : ℂ) ^ n := by
    conv_lhs => rw [hdecomp]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliString_mul, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [htr]
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2]

/-- Pauli-basis expansion of any $n$-qubit matrix:
$M = \sum_{\sigma \in P_n} 2^{-n} \mathrm{Tr}(\sigma M)\, \sigma$. -/
theorem eq_sum_pauliString (n : ℕ) (M : QubitMat n) :
    M = ∑ p : Fin n → PauliLabel,
      (((2 : ℂ) ^ n)⁻¹ * (pauliString n p * M).trace) • pauliString n p := by
  conv_lhs => rw [← (pauliBasis n).sum_repr M]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pauliBasis_repr, pauliBasis_apply]

/-! ### Pauli-basis vectors, transfer matrix, and Pauli rank (Definition 1) -/

/-- Pauli-basis column vector $|\rho\rangle\rangle$ with entries
$\rho_\sigma = \mathrm{Tr}(\sigma \rho)$ (Section 1.3, `main.tex:218-227`). -/
noncomputable def pauliStateVec (n : ℕ) (ρ : QubitMat n) (p : Fin n → PauliLabel) : ℂ :=
  (pauliString n p * ρ).trace

/-- Pauli-basis row vector $\langle\langle M|$ with entries
$M_\sigma = 2^{-n} \mathrm{Tr}(\sigma M)$ (Section 1.3, `main.tex:229-238`). -/
noncomputable def pauliObsVec (n : ℕ) (M : QubitMat n) (p : Fin n → PauliLabel) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * (pauliString n p * M).trace

/-- Normalized Pauli transfer matrix $R(U)_{p, q} = 2^{-n} \mathrm{Tr}(U^\dagger P_p U P_q)$
representing Heisenberg conjugation $M \mapsto U^\dagger M U$ in the Pauli basis
(Section 1.3, `main.tex:240`, with the $2^{-n}$ normalization restored). -/
noncomputable def pauliTransferMatrix (n : ℕ) (U : QubitMat n) :
    Matrix (Fin n → PauliLabel) (Fin n → PauliLabel) ℂ :=
  Matrix.of fun p q ↦ ((2 : ℂ) ^ n)⁻¹ * (Uᴴ * pauliString n p * U * pauliString n q).trace

/-- Real-valued Pauli transfer matrix for a unitary operator. -/
noncomputable def pauliTransferMatrixReal (n : ℕ) (U : QubitMat n) :
    Matrix (Fin n → PauliLabel) (Fin n → PauliLabel) ℝ :=
  Matrix.of fun p q ↦ (pauliTransferMatrix n U p q).re

/-- **Definition 1** (`definition: Pauli rank`, `main.tex:245-247`): the **Pauli rank**
$\chi(\rho)$ is the number of non-zero coefficients in the Pauli-basis decomposition of $\rho$. -/
noncomputable def pauliRank (n : ℕ) (ρ : QubitMat n) : ℕ :=
  (@Finset.filter _ (fun p : Fin n → PauliLabel ↦ pauliStateVec n ρ p ≠ 0)
    (Classical.decPred _) Finset.univ).card

/-- The Pauli rank of an observable $M$ equals the number of non-zero entries in
$\langle\langle M|$. -/
theorem pauliRank_eq_card_obs_ne_zero (n : ℕ) (M : QubitMat n) :
    pauliRank n M =
      (@Finset.filter _ (fun p : Fin n → PauliLabel ↦ pauliObsVec n M p ≠ 0)
        (Classical.decPred _) Finset.univ).card := by
  have h2 : ((2 : ℂ) ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n (by norm_num))
  unfold pauliRank
  refine Finset.card_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact mul_ne_zero h2 hp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨p, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mul_ne_zero_iff.mp hp).2

/-- The entries of $|\rho\rangle\rangle$ are real whenever $\rho$ is Hermitian. -/
theorem pauliStateVec_conj_eq (n : ℕ) {ρ : QubitMat n} (hρ : ρ.IsHermitian)
    (p : Fin n → PauliLabel) :
    star (pauliStateVec n ρ p) = pauliStateVec n ρ p := by
  unfold pauliStateVec
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq,
    (pauliString_isHermitian n p).eq, Matrix.trace_mul_comm]

/-- The entries of $R(U)$ are real for any matrix $U$. -/
theorem pauliTransferMatrix_conj_eq (n : ℕ) (U : QubitMat n) (p q : Fin n → PauliLabel) :
    star (pauliTransferMatrix n U p q) = pauliTransferMatrix n U p q := by
  unfold pauliTransferMatrix
  simp only [Matrix.of_apply, star_mul', star_inv₀, star_pow, Complex.star_def, map_ofNat]
  congr 1
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (pauliString_isHermitian n p).eq, (pauliString_isHermitian n q).eq,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The real Pauli transfer matrix embeds entrywise into `pauliTransferMatrix`. -/
theorem pauliTransferMatrixReal_map_ofReal (n : ℕ) (U : QubitMat n) :
    (pauliTransferMatrixReal n U).map Complex.ofReal = pauliTransferMatrix n U := by
  ext p q
  simp only [Matrix.map_apply, pauliTransferMatrixReal, Matrix.of_apply]
  exact Complex.conj_eq_iff_re.mp (pauliTransferMatrix_conj_eq n U p q)

/-- Heisenberg evolution in the Pauli basis:
$\langle\langle U^\dagger M U| = \langle\langle M| R(U)$. -/
theorem pauliObsVec_conj (n : ℕ) (U M : QubitMat n) (q : Fin n → PauliLabel) :
    pauliObsVec n (Uᴴ * M * U) q =
      ∑ p : Fin n → PauliLabel, pauliObsVec n M p * pauliTransferMatrix n U p q := by
  unfold pauliObsVec pauliTransferMatrix
  simp only [Matrix.of_apply]
  conv_lhs => rw [eq_sum_pauliString n M]
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm (pauliString n q)]
  ring

/-- **Equation (6)** (`Equation: Pauli-basis computation`, `main.tex:241-243`):
$\langle\langle M | R(U) | \rho_0 \rangle\rangle = \mathrm{Tr}(U^\dagger M U \rho_0)$. -/
theorem pauliBasis_expectation (n : ℕ) (U M ρ : QubitMat n) :
    ∑ p : Fin n → PauliLabel, ∑ q : Fin n → PauliLabel,
      pauliObsVec n M p * pauliTransferMatrix n U p q * pauliStateVec n ρ q =
      (Uᴴ * M * U * ρ).trace := by
  calc
    ∑ p, ∑ q, pauliObsVec n M p * pauliTransferMatrix n U p q * pauliStateVec n ρ q
      = ∑ q, (∑ p, pauliObsVec n M p * pauliTransferMatrix n U p q) * pauliStateVec n ρ q := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ q, pauliObsVec n (Uᴴ * M * U) q * pauliStateVec n ρ q := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [pauliObsVec_conj]
    _ = ((∑ q, pauliObsVec n (Uᴴ * M * U) q • pauliString n q) * ρ).trace := by
        rw [Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp [pauliStateVec, Matrix.trace_smul, smul_eq_mul]
    _ = (Uᴴ * M * U * ρ).trace := by
        have h := (eq_sum_pauliString n (Uᴴ * M * U)).symm
        change ((∑ q, (((2 : ℂ) ^ n)⁻¹ * (pauliString n q * (Uᴴ * M * U)).trace) •
          pauliString n q) * ρ).trace = (Uᴴ * M * U * ρ).trace
        rw [h]

/-- If $M$ lies in the linear span of a set $S$ of Pauli strings, its Pauli rank is at most
$|S|$. -/
theorem pauliRank_le_card_of_mem_span (n : ℕ) (S : Finset (Fin n → PauliLabel)) {M : QubitMat n}
    (hM : M ∈ Submodule.span ℂ ((pauliString n) '' (S : Set (Fin n → PauliLabel)))) :
    pauliRank n M ≤ S.card := by
  classical
  rw [pauliRank_eq_card_obs_ne_zero]
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  by_contra hpS
  have hzero : pauliObsVec n M p = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨q, hqS, rfl⟩
      have hpq : p ≠ q := fun h ↦ hpS (h ▸ hqS)
      simp [pauliObsVec, trace_pauliString_mul, hpq]
    · simp [pauliObsVec]
    · intro x y _ _ hx hy
      simp only [pauliObsVec, Matrix.trace_add, mul_add] at hx hy ⊢
      rw [hx, hy, add_zero]
    · intro c x _ hx
      simp only [pauliObsVec, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hx ⊢
      calc
        ((2 : ℂ) ^ n)⁻¹ * (c * (pauliString n p * x).trace)
          = c * (((2 : ℂ) ^ n)⁻¹ * (pauliString n p * x).trace) := by ring
        _ = c * 0 := by rw [hx]
        _ = 0 := mul_zero c
  exact hp hzero


/-! ### Semantic interface lemmas -/

/-- Evaluation formula for `pauliStateVec`. -/
theorem pauliStateVec_apply (n : ℕ) (ρ : QubitMat n) (p : Fin n → PauliLabel) :
    pauliStateVec n ρ p = (pauliString n p * ρ).trace := by
  rfl

/-- Evaluation formula for `pauliObsVec`. -/
theorem pauliObsVec_apply (n : ℕ) (M : QubitMat n) (p : Fin n → PauliLabel) :
    pauliObsVec n M p = ((2 : ℂ) ^ n)⁻¹ * (pauliString n p * M).trace := by
  rfl

/-- Entry formula for `pauliTransferMatrix`. -/
theorem pauliTransferMatrix_apply (n : ℕ) (U : QubitMat n) (p q : Fin n → PauliLabel) :
    pauliTransferMatrix n U p q =
      ((2 : ℂ) ^ n)⁻¹ * (Uᴴ * pauliString n p * U * pauliString n q).trace := by
  rfl

/-- Entry formula for `pauliTransferMatrixReal`. -/
theorem pauliTransferMatrixReal_apply (n : ℕ) (U : QubitMat n) (p q : Fin n → PauliLabel) :
    pauliTransferMatrixReal n U p q = (pauliTransferMatrix n U p q).re := by
  rfl


end Papers.arxiv_2302_02654
