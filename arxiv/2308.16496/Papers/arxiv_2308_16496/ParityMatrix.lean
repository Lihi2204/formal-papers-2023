module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewan Murphy, Aleks Kissinger, "Global
   Synthesis of CNOT Circuits with Holes", arXiv:2308.16496, https://arxiv.org/abs/2308.16496,
   DOI: https://doi.org/10.4204/EPTCS.384.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# CNOT Circuits and Parity Matrices over `ℤ/2ℤ`

Formalizes Section 2.1 (`sec:paritymatrix`) of Ewan Murphy and Aleks Kissinger,
*Global Synthesis of CNOT Circuits with Holes* (`arXiv:2308.16496`, DOI `10.4204/EPTCS.384.5`).

A CNOT circuit on `n` qubits acts on computational basis states `|x⟩` (`x : Fin n → Bool`)
by an invertible `𝔽₂`-linear transformation represented by its parity matrix in `GL_n(𝔽₂)`.
Each gate `CNOT(c, t)` corresponds to the elementary row operation `R(c, t)` adding row `c`
to row `t` modulo 2 (`Matrix.transvection t c 1`).

## Main definitions

* `Papers.arxiv_2308_16496.CnotGate`: a CNOT gate with distinct control and target wires.
* `Papers.arxiv_2308_16496.CnotCircuit`: a list of CNOT gates on `n` qubits.
* `Papers.arxiv_2308_16496.boolEquivZMod2`, `Papers.arxiv_2308_16496.bitVecEquiv`:
  identification of computational-basis bitstrings `Fin n → Bool` with `Fin n → ZMod 2`.
* `Papers.arxiv_2308_16496.rowOp`: elementary row addition `R(c, t)` over `ZMod 2`.
* `Papers.arxiv_2308_16496.CnotCircuit.parityMatrix`: the `n × n` parity matrix of a CNOT
  circuit.
* `Papers.arxiv_2308_16496.CnotCircuit.RespectsTopology`: topological connectivity constraint
  for a CNOT circuit on a `SimpleGraph (Fin n)`.

## Main results

* `Papers.arxiv_2308_16496.CnotCircuit.isUnit_parityMatrix`: every CNOT parity matrix is
  invertible over `ZMod 2`.
* `Papers.arxiv_2308_16496.CnotCircuit.eval_ket`: a CNOT circuit maps computational basis
  state `|x⟩` to `|P x⟩`, where `P` is its parity matrix.
* `Papers.arxiv_2308_16496.CnotCircuit.matrix_eq_iff_parityMatrix_eq`: two CNOT circuits
  have the same quantum unitary on `Cslib.Quantum.Qubits n` iff their parity matrices coincide.
* `Papers.arxiv_2308_16496.CnotCircuit.parityMatrix_reverse_of_mul_eq_one`: reducing `P` to
  the identity by a sequence of row operations synthesizes a CNOT circuit with parity matrix `P`.
* Worked examples from Figure 1 (`fig:cnotparitymatrix`) and Figure 2 (`fig:paritymatrixexample`).
-/

public section

namespace Papers.arxiv_2308_16496

open Cslib.Quantum Matrix

/-! ### Bitstrings and vectors over `ZMod 2` -/

/-- Conversion between `Bool` and `ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by fin_cases z <;> rfl

@[simp] theorem boolEquivZMod2_false : boolEquivZMod2 false = 0 := by rfl

@[simp] theorem boolEquivZMod2_true : boolEquivZMod2 true = 1 := by rfl

@[simp] theorem boolEquivZMod2_symm_zero : boolEquivZMod2.symm 0 = false := by decide

@[simp] theorem boolEquivZMod2_symm_one : boolEquivZMod2.symm 1 = true := by decide

/-- `boolEquivZMod2` sends Boolean XOR to addition in `ZMod 2`. -/
@[simp] theorem boolEquivZMod2_xor (a b : Bool) :
    boolEquivZMod2 (a ^^ b) = boolEquivZMod2 a + boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

/-- `boolEquivZMod2.symm` sends addition in `ZMod 2` to Boolean XOR. -/
@[simp] theorem boolEquivZMod2_symm_add (a b : ZMod 2) :
    boolEquivZMod2.symm (a + b) = (boolEquivZMod2.symm a ^^ boolEquivZMod2.symm b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Equivalence between `n`-bit computational basis strings `Fin n → Bool` and `Fin n → ZMod 2`. -/
def bitVecEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) boolEquivZMod2

@[simp] theorem bitVecEquiv_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bitVecEquiv n x i = boolEquivZMod2 (x i) := by
  rfl

@[simp] theorem bitVecEquiv_symm_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    (bitVecEquiv n).symm v i = boolEquivZMod2.symm (v i) := by
  rfl

/-- Elementary helper: in `ZMod 2`, any element added to itself is zero. -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- Elementary helper: in `ZMod 2`, every nonzero element equals `1`. -/
theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

/-! ### Elementary row operations `R(c, t)` over `ZMod 2` -/

/-- The elementary row operation `R(c, t)` over `ZMod 2`, which adds row `c` to row `t` modulo 2.
Implemented as `Matrix.transvection t c 1`. -/
def rowOp {n : ℕ} (c t : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.transvection t c (1 : ZMod 2)

/-- Left-multiplying `M` by `rowOp c t` adds row `c` to row `t`. -/
theorem rowOp_mul_apply_same {n m : ℕ} (c t : Fin n) (M : Matrix (Fin n) (Fin m) (ZMod 2))
    (j : Fin m) : (rowOp c t * M) t j = M t j + M c j := by
  simp [rowOp, Matrix.transvection_mul_apply_same]

/-- Left-multiplying `M` by `rowOp c t` leaves every row `i ≠ t` unchanged. -/
theorem rowOp_mul_apply_of_ne {n m : ℕ} (c t : Fin n) (M : Matrix (Fin n) (Fin m) (ZMod 2))
    {i : Fin n} (hi : i ≠ t) (j : Fin m) : (rowOp c t * M) i j = M i j := by
  exact Matrix.transvection_mul_apply_of_ne t c i j hi (1 : ZMod 2) M

/-- Combined entry formula for `rowOp c t * M`. -/
theorem rowOp_mul_apply {n m : ℕ} (c t : Fin n) (M : Matrix (Fin n) (Fin m) (ZMod 2))
    (i : Fin n) (j : Fin m) :
    (rowOp c t * M) i j = if i = t then M t j + M c j else M i j := by
  split_ifs with h
  · subst h; exact rowOp_mul_apply_same c i M j
  · exact rowOp_mul_apply_of_ne c t M h j

/-- Action of `rowOp c t` on a column vector `v : Fin n → ZMod 2`. -/
theorem rowOp_mulVec {n : ℕ} (c t : Fin n) (v : Fin n → ZMod 2) (i : Fin n) :
    (rowOp c t *ᵥ v) i = if i = t then v t + v c else v i := by
  have h := rowOp_mul_apply c t (Matrix.of (fun r (_ : Fin 1) => v r)) i 0
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- Over `ZMod 2`, every distinct-wire elementary row operation `R(c, t)` is an involution. -/
theorem rowOp_mul_self {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    rowOp c t * rowOp c t = 1 := by
  rw [rowOp, Matrix.transvection_mul_transvection_same t c h.symm (1 : ZMod 2) (1 : ZMod 2)]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h2, Matrix.transvection_zero]

/-- Every distinct-wire elementary row operation has determinant `1`. -/
theorem det_rowOp {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    (rowOp c t).det = 1 :=
  Matrix.det_transvection_of_ne t c h.symm (1 : ZMod 2)

/-- Every distinct-wire elementary row operation is invertible in `Matrix (Fin n) (Fin n) (ZMod 2)`.
-/
theorem isUnit_rowOp {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    IsUnit (rowOp c t) :=
  ⟨⟨rowOp c t, rowOp c t, rowOp_mul_self h, rowOp_mul_self h⟩, rfl⟩

/-! ### CNOT gates and CNOT circuits -/

/-- A single CNOT gate acting on control qubit `ctrl` and target qubit `target` of an `n`-qubit
register, with `ctrl ≠ target`. -/
@[ext]
structure CnotGate (n : ℕ) where
  /-- Control qubit index. -/
  ctrl : Fin n
  /-- Target qubit index. -/
  target : Fin n
  /-- Control and target must be distinct qubits. -/
  ne : ctrl ≠ target

deriving instance DecidableEq for CnotGate

namespace CnotGate

/-- The wire embedding `Fin 2 ↪ Fin n` sending wire `0` to `ctrl` and wire `1` to `target`. -/
def wires {n : ℕ} (g : CnotGate n) : Fin 2 ↪ Fin n where
  toFun i := if i = 0 then g.ctrl else g.target
  inj' i j h := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      Fin.one_eq_zero_iff] at h ⊢
    · exact absurd h g.ne
    · exact absurd h.symm g.ne

@[simp] theorem wires_zero {n : ℕ} (g : CnotGate n) : g.wires 0 = g.ctrl := by rfl

@[simp] theorem wires_one {n : ℕ} (g : CnotGate n) : g.wires 1 = g.target := by rfl

/-- Embed a `CnotGate n` as a `Cslib.Quantum.PlacedGate n` using `Cslib.Quantum.Gate.cnot`. -/
noncomputable def toPlacedGate {n : ℕ} (g : CnotGate n) : PlacedGate n :=
  ⟨2, Gate.cnot, g.wires⟩

theorem toPlacedGate_eq {n : ℕ} (g : CnotGate n) :
    g.toPlacedGate = ⟨2, Gate.cnot, g.wires⟩ := by rfl

/-- Elementary row operation `R(g.ctrl, g.target)` associated to `g`. -/
def toRowOp {n : ℕ} (g : CnotGate n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  rowOp g.ctrl g.target

theorem toRowOp_eq {n : ℕ} (g : CnotGate n) : g.toRowOp = rowOp g.ctrl g.target := by rfl

theorem toRowOp_mul_apply_same {n m : ℕ} (g : CnotGate n)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) (j : Fin m) :
    (g.toRowOp * M) g.target j = M g.target j + M g.ctrl j :=
  rowOp_mul_apply_same g.ctrl g.target M j

theorem toRowOp_mul_apply_of_ne {n m : ℕ} (g : CnotGate n)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) {i : Fin n} (hi : i ≠ g.target) (j : Fin m) :
    (g.toRowOp * M) i j = M i j :=
  rowOp_mul_apply_of_ne g.ctrl g.target M hi j

theorem toRowOp_mul_apply {n m : ℕ} (g : CnotGate n)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) (i : Fin n) (j : Fin m) :
    (g.toRowOp * M) i j = if i = g.target then M g.target j + M g.ctrl j else M i j :=
  rowOp_mul_apply g.ctrl g.target M i j

theorem toRowOp_mul_self {n : ℕ} (g : CnotGate n) : g.toRowOp * g.toRowOp = 1 :=
  rowOp_mul_self g.ne

theorem isUnit_toRowOp {n : ℕ} (g : CnotGate n) : IsUnit g.toRowOp :=
  isUnit_rowOp g.ne

/-- Action of a placed CNOT gate on a computational basis state `|x⟩`:
`CNOT(c, t) |x⟩ = |Function.update x t (x t ^^ x c)⟩`. -/
theorem eval_ket_update {n : ℕ} (g : CnotGate n) (x : Fin n → Bool) :
    g.toPlacedGate.eval (ket x) = ket (Function.update x g.target (x g.target ^^ x g.ctrl)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  change (if ∀ j, (¬∃ i : Fin 2, g.wires i = j) → y j = x j then
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ g.wires) (x ∘ g.wires) else 0) =
    if y = Function.update x g.target (x g.target ^^ x g.ctrl) then 1 else 0
  rw [Gate.cnot_apply]
  have hiff : ((∀ j, (¬∃ i : Fin 2, g.wires i = j) → y j = x j) ∧
      y ∘ g.wires = Function.update (x ∘ g.wires) 1 ((x ∘ g.wires) 1 ^^ (x ∘ g.wires) 0)) ↔
      y = Function.update x g.target (x g.target ^^ x g.ctrl) := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj0 : j = g.ctrl
      · subst hj0
        have h0 := congrFun hon 0
        simpa [Function.update_apply, g.ne] using h0
      · by_cases hj1 : j = g.target
        · subst hj1
          have h1 := congrFun hon 1
          simpa [Function.update_apply] using h1
        · have hnot : ¬∃ i : Fin 2, g.wires i = j := by
            rintro ⟨i, rfl⟩
            fin_cases i
            · exact hj0 (wires_zero g).symm
            · exact hj1 (wires_one g).symm
          simpa [Function.update_apply, hj1] using hoff j hnot
    · rintro rfl
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj1 : j ≠ g.target := fun h => hj ⟨1, h.symm⟩
        simp [hj1]
      · funext i
        fin_cases i <;> simp [g.ne]
  rw [← ite_and]
  exact if_congr hiff rfl rfl

/-- Action of a placed CNOT gate on `|x⟩` via its elementary row-operation matrix `toRowOp`. -/
theorem eval_ket {n : ℕ} (g : CnotGate n) (x : Fin n → Bool) :
    g.toPlacedGate.eval (ket x) = ket ((bitVecEquiv n).symm (g.toRowOp *ᵥ bitVecEquiv n x)) := by
  rw [eval_ket_update]
  congr 1
  funext i
  rw [bitVecEquiv_symm_apply, toRowOp, rowOp_mulVec, Function.update_apply]
  split_ifs with h
  · subst h
    simp [boolEquivZMod2_symm_add]
  · simp

end CnotGate

/-- A CNOT circuit on `n` qubits: a sequence of CNOT gates applied first to last. -/
abbrev CnotCircuit (n : ℕ) := List (CnotGate n)

namespace CnotCircuit

/-- Embed a CNOT circuit into `Cslib.Quantum.Circuit n`. -/
noncomputable def toQuantumCircuit {n : ℕ} (C : CnotCircuit n) : Circuit n :=
  C.map CnotGate.toPlacedGate

theorem toQuantumCircuit_eq {n : ℕ} (C : CnotCircuit n) :
    C.toQuantumCircuit = C.map CnotGate.toPlacedGate := by rfl

@[simp] theorem toQuantumCircuit_nil {n : ℕ} :
    toQuantumCircuit ([] : CnotCircuit n) = [] := by rfl

@[simp] theorem toQuantumCircuit_cons {n : ℕ} (g : CnotGate n) (C : CnotCircuit n) :
    toQuantumCircuit (g :: C) = g.toPlacedGate :: toQuantumCircuit C := by rfl

@[simp] theorem toQuantumCircuit_append {n : ℕ} (C D : CnotCircuit n) :
    toQuantumCircuit (C ++ D) = toQuantumCircuit C ++ toQuantumCircuit D :=
  List.map_append

/-- The parity matrix `P ∈ GL_n(𝔽₂)` of a CNOT circuit, constructed by traversing the circuit
from first gate to last and left-multiplying by `R(c, t)` for each `CNOT(c, t)`. -/
def parityMatrix {n : ℕ} : CnotCircuit n → Matrix (Fin n) (Fin n) (ZMod 2)
  | [] => 1
  | g :: C => parityMatrix C * g.toRowOp

@[simp] theorem parityMatrix_nil {n : ℕ} :
    parityMatrix ([] : CnotCircuit n) = 1 := by rfl

@[simp] theorem parityMatrix_cons {n : ℕ} (g : CnotGate n) (C : CnotCircuit n) :
    parityMatrix (g :: C) = parityMatrix C * g.toRowOp := by rfl

/-- Concatenating circuits multiplies their parity matrices in composition order (`D` after `C`).
-/
@[simp] theorem parityMatrix_append {n : ℕ} (C D : CnotCircuit n) :
    parityMatrix (C ++ D) = parityMatrix D * parityMatrix C := by
  induction C with
  | nil => simp
  | cons g C ih => simp [ih, mul_assoc]

/-- Left-fold traversal equivalence (Section 2.1): traversing `C` starting from `P` and applying
each row operation `R(c, t)` yields `parityMatrix C * P`. -/
theorem foldl_rowOp_eq {n : ℕ} (C : CnotCircuit n) (P : Matrix (Fin n) (Fin n) (ZMod 2)) :
    C.foldl (fun M g => g.toRowOp * M) P = parityMatrix C * P := by
  induction C generalizing P with
  | nil => simp
  | cons g C ih => simp [ih, mul_assoc]

/-- Reversing a CNOT circuit inverts its parity matrix: `P(C.reverse) * P(C) = 1`. -/
theorem parityMatrix_reverse_mul {n : ℕ} (C : CnotCircuit n) :
    parityMatrix C.reverse * parityMatrix C = 1 := by
  induction C with
  | nil => simp
  | cons g C ih =>
    rw [List.reverse_cons, parityMatrix_append, parityMatrix_cons, parityMatrix_cons,
      parityMatrix_nil, one_mul]
    calc g.toRowOp * parityMatrix C.reverse * (parityMatrix C * g.toRowOp)
        = g.toRowOp * (parityMatrix C.reverse * parityMatrix C) * g.toRowOp := by
          simp only [mul_assoc]
      _ = g.toRowOp * 1 * g.toRowOp := by rw [ih]
      _ = g.toRowOp * g.toRowOp := by rw [mul_one]
      _ = 1 := g.toRowOp_mul_self

/-- `P(C) * P(C.reverse) = 1`. -/
theorem parityMatrix_mul_reverse {n : ℕ} (C : CnotCircuit n) :
    parityMatrix C * parityMatrix C.reverse = 1 := by
  simpa using parityMatrix_reverse_mul C.reverse

/-- Every CNOT circuit has an invertible parity matrix in `Matrix (Fin n) (Fin n) (ZMod 2)`. -/
theorem isUnit_parityMatrix {n : ℕ} (C : CnotCircuit n) : IsUnit (parityMatrix C) :=
  ⟨⟨parityMatrix C, parityMatrix C.reverse,
    parityMatrix_mul_reverse C, parityMatrix_reverse_mul C⟩, rfl⟩

/-- Every CNOT circuit parity matrix has determinant `1`. -/
theorem det_parityMatrix {n : ℕ} (C : CnotCircuit n) : (parityMatrix C).det = 1 := by
  induction C with
  | nil => simp
  | cons g C ih => simp [Matrix.det_mul, ih, CnotGate.toRowOp, det_rowOp g.ne]

/-- **Synthesis by reduction to identity** (Sections 2.1–2.2): if a sequence of row operations
`ops` reduces `P` to the identity (`ops.parityMatrix * P = 1`), then the reversed CNOT circuit
`ops.reverse` has parity matrix `P`. -/
theorem parityMatrix_reverse_of_mul_eq_one {n : ℕ} (ops : CnotCircuit n)
    {P : Matrix (Fin n) (Fin n) (ZMod 2)} (h : parityMatrix ops * P = 1) :
    parityMatrix ops.reverse = P := by
  calc parityMatrix ops.reverse
      = parityMatrix ops.reverse * 1 := (mul_one _).symm
    _ = parityMatrix ops.reverse * (parityMatrix ops * P) := by rw [h]
    _ = (parityMatrix ops.reverse * parityMatrix ops) * P := (mul_assoc _ _ _).symm
    _ = 1 * P := by rw [parityMatrix_reverse_mul]
    _ = P := one_mul P

/-- **Quantum basis-state action of a CNOT circuit** (Section 2.1): `C` maps `|x⟩` to `|P x⟩`,
where `P = C.parityMatrix`. -/
theorem eval_ket {n : ℕ} (C : CnotCircuit n) (x : Fin n → Bool) :
    C.toQuantumCircuit.eval (ket x) =
      ket ((bitVecEquiv n).symm (C.parityMatrix *ᵥ bitVecEquiv n x)) := by
  induction C generalizing x with
  | nil => simp
  | cons g C ih =>
    rw [toQuantumCircuit_cons, Circuit.eval_cons, g.eval_ket, ih, parityMatrix_cons]
    simp [Matrix.mulVec_mulVec]

/-- Explicit matrix entries of a CNOT circuit's quantum unitary in terms of its parity matrix. -/
theorem matrix_apply {n : ℕ} (C : CnotCircuit n) (y x : Fin n → Bool) :
    (C.toQuantumCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = (bitVecEquiv n).symm (C.parityMatrix *ᵥ bitVecEquiv n x) then 1 else 0 := by
  have h1 : (C.toQuantumCircuit.eval (ket x)).ofLp y =
      (C.toQuantumCircuit.matrix : Matrix _ _ ℂ) y x := by
    simp [Circuit.eval, Matrix.mulVec, dotProduct]
  rw [← h1, eval_ket, ket_apply]

/-- **Faithfulness of the parity matrix representation** (Section 2.1): two CNOT circuits on `n`
qubits realize the same quantum unitary if and only if they have the same parity matrix. -/
theorem matrix_eq_iff_parityMatrix_eq {n : ℕ} (C₁ C₂ : CnotCircuit n) :
    C₁.toQuantumCircuit.matrix = C₂.toQuantumCircuit.matrix ↔
      C₁.parityMatrix = C₂.parityMatrix := by
  constructor
  · intro h
    ext i j
    have hvec : ∀ v : Fin n → ZMod 2, C₁.parityMatrix *ᵥ v = C₂.parityMatrix *ᵥ v := by
      intro v
      let x := (bitVecEquiv n).symm v
      have hket : C₁.toQuantumCircuit.eval (ket x) = C₂.toQuantumCircuit.eval (ket x) := by
        simp [Circuit.eval, h]
      rw [eval_ket, eval_ket] at hket
      have harg : (bitVecEquiv n).symm (C₁.parityMatrix *ᵥ bitVecEquiv n x) =
          (bitVecEquiv n).symm (C₂.parityMatrix *ᵥ bitVecEquiv n x) := by
        by_contra hne
        have h0 := congrArg (fun ψ : Qubits n =>
          ψ.ofLp ((bitVecEquiv n).symm (C₁.parityMatrix *ᵥ bitVecEquiv n x))) hket
        simp [ket_apply, hne] at h0
      have h1 := (bitVecEquiv n).symm.injective harg
      simpa [x] using h1
    have hcol := congrFun (hvec (Pi.single j (1 : ZMod 2))) i
    simpa [Matrix.mulVec_single] using hcol
  · intro h
    apply Subtype.ext
    ext y x
    rw [matrix_apply, matrix_apply, h]

/-- A CNOT circuit `C` respects the connectivity topology `G` if every CNOT gate acts along an
edge of `G`. -/
def RespectsTopology {n : ℕ} (G : SimpleGraph (Fin n)) (C : CnotCircuit n) : Prop :=
  ∀ g ∈ C, G.Adj g.ctrl g.target

theorem respectsTopology_iff {n : ℕ} {G : SimpleGraph (Fin n)} {C : CnotCircuit n} :
    RespectsTopology G C ↔ ∀ g ∈ C, G.Adj g.ctrl g.target :=
  Iff.rfl

theorem RespectsTopology.adj {n : ℕ} {G : SimpleGraph (Fin n)} {C : CnotCircuit n}
    (hC : RespectsTopology G C) {g : CnotGate n} (hg : g ∈ C) : G.Adj g.ctrl g.target :=
  hC g hg

theorem RespectsTopology.nil {n : ℕ} {G : SimpleGraph (Fin n)} :
    RespectsTopology G [] := fun _ h => absurd h (List.not_mem_nil)

theorem RespectsTopology.cons {n : ℕ} {G : SimpleGraph (Fin n)} {g : CnotGate n}
    {C : CnotCircuit n} (hg : G.Adj g.ctrl g.target) (hC : RespectsTopology G C) :
    RespectsTopology G (g :: C) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hg
  · exact hC x hx

theorem RespectsTopology.append {n : ℕ} {G : SimpleGraph (Fin n)} {C D : CnotCircuit n}
    (hC : RespectsTopology G C) (hD : RespectsTopology G D) :
    RespectsTopology G (C ++ D) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hC g h
  · exact hD g h

theorem RespectsTopology.reverse {n : ℕ} {G : SimpleGraph (Fin n)} {C : CnotCircuit n}
    (hC : RespectsTopology G C) : RespectsTopology G C.reverse := by
  intro g hg
  exact hC g (List.mem_reverse.mp hg)

end CnotCircuit

/-! ### Worked Examples from Sections 2.1 and 2.2 -/

/-- The 2-qubit parity matrix of `CNOT(0, 1)` from Figure 1 (`fig:cnotparitymatrix`). -/
theorem fig1_cnot_parityMatrix :
    CnotCircuit.parityMatrix [⟨0, 1, by decide⟩] =
      Matrix.of (fun (i j : Fin 2) =>
        match i.1, j.1 with
        | 0, 0 => (1 : ZMod 2)
        | 0, 1 => 0
        | 1, 0 => 1
        | _, _ => 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CnotCircuit.parityMatrix, CnotGate.toRowOp, rowOp, Matrix.transvection, Matrix.single]

/-- The 4-qubit parity matrix `P` from Figure 2 (`fig:paritymatrixexample`). -/
def fig2ParityMatrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1
    | _, 0 => 0 | _, 1 => 0 | _, 2 => 0 | _, _ => 1

/-- The RowCol elimination sequence `[R(0,1), R(3,0), R(2,1), R(3,1), R(3,2)]` from Section 2.2
(line 530) reducing `fig2ParityMatrix` to the identity. -/
def fig2RowColOps : CnotCircuit 4 :=
  [⟨0, 1, by decide⟩, ⟨3, 0, by decide⟩, ⟨2, 1, by decide⟩,
   ⟨3, 1, by decide⟩, ⟨3, 2, by decide⟩]

/-- Verification of the step-by-step RowCol reduction in Section 2.2 (`fig:paritymatrixexample`
and `fig:rowcolgeneratedcircuit`): the 5 row operations reduce `fig2ParityMatrix` to `1`, so
their reversed circuit synthesizes `fig2ParityMatrix`. -/
theorem fig2_rowCol_reduction :
    CnotCircuit.parityMatrix fig2RowColOps * fig2ParityMatrix = 1 ∧
      CnotCircuit.parityMatrix fig2RowColOps.reverse = fig2ParityMatrix := by
  have hred : CnotCircuit.parityMatrix fig2RowColOps * fig2ParityMatrix = 1 := by
    rw [← CnotCircuit.foldl_rowOp_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fig2RowColOps, fig2ParityMatrix, CnotGate.toRowOp, rowOp_mul_apply, zmod2_add_self]
  exact ⟨hred, CnotCircuit.parityMatrix_reverse_of_mul_eq_one fig2RowColOps hred⟩

end Papers.arxiv_2308_16496
