module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Edwards, "Quantum Honest Byzantine
   Agreement as a Distributed Quantum Algorithm", arXiv:2301.02944,
   https://arxiv.org/abs/2301.02944. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import PaperLib.LinearAlgebra.Matrix.Permutative.Grover
public import PaperLib.LinearAlgebra.Matrix.WalshHadamard

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quantum Gates, IBM Q Physical Realizations, and Circuit Decompositions

This module formalizes the quantum gate algebra and circuit decompositions in
`arXiv:2301.02944` (*Quantum Honest Byzantine Agreement as a Distributed Quantum Algorithm*,
Marcus Edwards, `main.tex:112-155, 241-300`), built on `CslibFrontier`'s canonical quantum
circuit and unitary-gate carriers (`Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`,
`Cslib.Quantum.Circuit`) and `PaperLib`'s `Matrix.groverMatrix` and `Matrix.bitsEquiv`.

## Main definitions

* `u1Matrix`, `u1Gate`, `u2Matrix`, `u2Gate`: IBM Q physical single-qubit gate families
  $u_1(\lambda)$ and $u_2(\phi, \lambda)$ (`main.tex:257-268`).
* `tGate`, `tDagGate`, `pauliZGate`: the $T$, $T^\dagger$, and Pauli-$Z$ single-qubit gates.
* `mczGate`, `czGate`, `cczGate`: multiply-controlled $Z$, $\mathrm{CZ}$, and $\mathrm{CCZ}$
  gates (`main.tex:125-155, 241-253`).
* `czCircuit`, `cczCircuit`, `toffoliCircuit`: exact IBM Q circuit decompositions for
  $\mathrm{CZ}$ (1 CX, 2 H), $\mathrm{CCZ}$ (6 CX, 4 $T$, 3 $T^\dagger$; Shende–Markov),
  and Toffoli (`main.tex:241-249`).
* `groverDiffusionGate`, `groverDiffusion2Circuit`, `simplifiedDiffusion2Circuit`: the
  $n$-qubit Grover diffusion operator $D_n$ and its simplified 2-qubit realizations using
  one CX gate and six single-qubit gates (`main.tex:112-121, 241, 253, 312`).

## Main results

* `tGate_eq_u1`, `tDagGate_eq_u1`, `hadamard_eq_u2`: exact IBM Q physical gate identities
  $T = u_1(\pi/4)$, $T^\dagger = u_1(-\pi/4)$, and $H = u_2(2\pi, 3\pi)$ (`main.tex:274-298`).
* `czCircuit_matrix_eq_czGate`, `cczCircuit_matrix_eq_cczGate`,
  `toffoliCircuit_matrix_eq_toffoli`: exact unitary correctness of the $\mathrm{CZ}$,
  $\mathrm{CCZ}$, and Toffoli decompositions (`main.tex:241-249`).
* `groverDiffusionMatrix_eq_submatrix_groverMatrix`: identification of the $n$-qubit Grover
  diffusion operator with `Matrix.groverMatrix (2 ^ n) ℂ`.
* `groverDiffusion2Circuit_matrix`, `simplifiedDiffusion2Circuit_matrix`: exact
  realizations of $-D_2$ (including the 6-single-qubit + 1-CX circuit of `main.tex:253`).
* `grover_two_qubit_single_step_exact`: a single 2-qubit Grover step maps $|++\rangle$ to
  the marked basis state $|w\rangle$ with measurement probability $1$.
-/

public section

namespace Papers.arxiv_2301_02944

open Matrix Finset Complex Cslib.Quantum
open scoped ComplexConjugate

/-! ### 1. Wire Embeddings and Helper Equivalence -/

/-- Canonical equivalence between `Fin n → Bool` and `Fin (2 ^ n)` obtained by identifying
`Bool` with `Fin 2` (`false ↦ 0`, `true ↦ 1`) and applying `Matrix.bitsEquiv n`. -/
noncomputable def boolVecEquivFinPow (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n))
    { toFun := fun (b : Bool) ↦ if b then (1 : Fin 2) else 0
      invFun := fun (i : Fin 2) ↦ decide (i = 1)
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }).trans (Matrix.bitsEquiv n)

/-- Embedding a single wire `i : Fin n` as `Fin 1 ↪ Fin n`. -/
def wire1 {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n where
  toFun _ := i
  inj' a b _ := Subsingleton.elim a b

/-- Evaluation of the single-wire embedding `wire1 i`. -/
@[simp] theorem wire1_apply {n : ℕ} (i : Fin n) (a : Fin 1) : wire1 i a = i := by
  rfl

/-- Embedding two distinct wires `(i, j)` in `Fin n` as `Fin 2 ↪ Fin n`. -/
def wire2 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Fin 2 ↪ Fin n where
  toFun k := if k = 0 then i else j
  inj' a b h := by
    fin_cases a <;> fin_cases b <;> simp_all

/-- Place a 1-qubit gate `G` on wire `i` of an `n`-qubit register. -/
noncomputable def place1 {n : ℕ} (G : Gate 1) (i : Fin n) : PlacedGate n :=
  ⟨1, G, wire1 i⟩

/-- Place a 2-qubit gate `G` on distinct wires `(i, j)` of an `n`-qubit register. -/
noncomputable def place2 {n : ℕ} (G : Gate 2) (i j : Fin n) (hij : i ≠ j) : PlacedGate n :=
  ⟨2, G, wire2 i j hij⟩

/-- Lift a single-qubit `Bool`-indexed unitary matrix to `Cslib.Quantum.Gate 1`. -/
noncomputable def gate1OfBoolMatrix (U : Matrix Bool Bool ℂ) (hU : U ∈ unitaryGroup Bool ℂ) :
    Gate 1 :=
  ⟨U.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr hU⟩

/-- Entrywise evaluation of `gate1OfBoolMatrix`. -/
theorem gate1OfBoolMatrix_apply (U : Matrix Bool Bool ℂ) (hU : U ∈ unitaryGroup Bool ℂ)
    (y x : Fin 1 → Bool) :
    (gate1OfBoolMatrix U hU : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = U (y 0) (x 0) := by
  rfl

private theorem conj_exp_I_mul (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj]
  simp [Complex.conj_ofReal]

private theorem exp_I_mul_conj_self (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [conj_exp_I_mul, ← Complex.exp_add]
  simp

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem inv_sqrt_two_sq : (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ = 1 / 2 := by
  rw [sq, mul_inv, inv_sqrt_two_mul_self]

/-! ### 2. IBM Q Single-Qubit Physical Gate Families (`u1` and `u2`) -/

/-- The IBM Q physical frame-change gate matrix
$u_1(\lambda) = \mathrm{diag}(1, e^{i\lambda})$ (`main.tex:257-262`). -/
noncomputable def u1Matrix (lam : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => 1
    | true, true => Complex.exp ((lam : ℂ) * Complex.I)
    | _, _ => 0

/-- `u1Matrix lam` is unitary for every real angle `lam`. -/
theorem u1Matrix_mem_unitaryGroup (lam : ℝ) : u1Matrix lam ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp [u1Matrix, Matrix.mul_apply, star_eq_conjTranspose, exp_I_mul_conj_self]

/-- The IBM Q single-qubit gate $u_1(\lambda)$ as an element of `Cslib.Quantum.Gate 1`. -/
noncomputable def u1Gate (lam : ℝ) : Gate 1 :=
  gate1OfBoolMatrix (u1Matrix lam) (u1Matrix_mem_unitaryGroup lam)

/-- Evaluation of `u1Gate lam` on basis bitstrings. -/
theorem u1Gate_apply (lam : ℝ) (y x : Fin 1 → Bool) :
    (u1Gate lam : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then (if x 0 then Complex.exp ((lam : ℂ) * Complex.I) else 1) else 0 := by
  by_cases h : y = x
  · subst h
    cases hx : y 0 <;> simp [u1Gate, gate1OfBoolMatrix, u1Matrix, hx]
  · have h0 : y 0 ≠ x 0 := fun h0 ↦ h (funext fun i ↦ by fin_cases i; exact h0)
    cases hy : y 0 <;> cases hx : x 0 <;> simp_all [u1Gate, gate1OfBoolMatrix, u1Matrix]

/-- Frame-change composition: $u_1(\lambda_1) u_1(\lambda_2) = u_1(\lambda_1 + \lambda_2)$. -/
theorem u1Gate_mul (lam₁ lam₂ : ℝ) : u1Gate lam₁ * u1Gate lam₂ = u1Gate (lam₁ + lam₂) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, u1Gate_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : y = x
    · subst h
      cases y 0 <;> simp [← Complex.exp_add, add_mul]
    · simp [h]
  · intro z _ hzx
    simp [hzx]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

/-- Zero-angle frame change is the identity: $u_1(0) = I$. -/
@[simp] theorem u1Gate_zero : u1Gate 0 = 1 := by
  apply Subtype.ext
  ext y x
  by_cases h : y = x
  · subst h; cases y 0 <;> simp [u1Gate_apply]
  · simp [u1Gate_apply, h]

/-- Inverse of $u_1(\lambda)$ is $u_1(-\lambda)$. -/
theorem u1Gate_inv (lam : ℝ) : (u1Gate lam)⁻¹ = u1Gate (-lam) := by
  apply inv_eq_of_mul_eq_one_right
  rw [u1Gate_mul, add_neg_cancel, u1Gate_zero]

/-- The IBM Q physical Gaussian-derivative pulse gate matrix
$u_2(\phi, \lambda) = \frac{1}{\sqrt{2}} \begin{bmatrix} 1 & -e^{i\lambda} \\
e^{i\phi} & e^{i(\phi+\lambda)} \end{bmatrix}$ (`main.tex:263-268`). -/
noncomputable def u2Matrix (phi lam : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
      match b, c with
      | false, false => 1
      | false, true => -Complex.exp ((lam : ℂ) * Complex.I)
      | true, false => Complex.exp ((phi : ℂ) * Complex.I)
      | true, true => Complex.exp (((phi : ℂ) + (lam : ℂ)) * Complex.I)

/-- `u2Matrix phi lam` is unitary for all real angles `phi` and `lam`. -/
theorem u2Matrix_mem_unitaryGroup (phi lam : ℝ) : u2Matrix phi lam ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  have h1 : Complex.exp ((lam : ℂ) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp (((phi : ℂ) + (lam : ℂ)) * Complex.I)) =
      Complex.exp (-(phi : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp [Complex.conj_ofReal]
    ring
  have h2 : Complex.exp (((phi : ℂ) + (lam : ℂ)) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp ((lam : ℂ) * Complex.I)) =
      Complex.exp ((phi : ℂ) * Complex.I) := by
    rw [conj_exp_I_mul, ← Complex.exp_add]
    congr 1
    ring
  have h3 : Complex.exp (((phi : ℂ) + (lam : ℂ)) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp (((phi : ℂ) + (lam : ℂ)) * Complex.I)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hzero : ((phi : ℂ) + (lam : ℂ)) * Complex.I +
        (starRingEnd ℂ) (((phi : ℂ) + (lam : ℂ)) * Complex.I) = 0 := by
      simp [Complex.conj_ofReal]
    rw [hzero, Complex.exp_zero]
  have hconj_inv : (starRingEnd ℂ) (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    rw [map_inv₀, Complex.conj_ofReal]
  ext b c
  cases b <;> cases c <;>
    simp only [u2Matrix, Matrix.mul_apply, Matrix.of_apply, star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Complex.star_def, Fintype.sum_bool, Matrix.one_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, map_mul, map_neg, map_one, hconj_inv]
  · linear_combination
      (1 + Complex.exp ((lam : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((lam : ℂ) * Complex.I))) * inv_sqrt_two_mul_self +
      (1 / 2 : ℂ) * exp_I_mul_conj_self lam
  · have hstep :
        (starRingEnd ℂ) (Complex.exp ((phi : ℂ) * Complex.I)) -
          Complex.exp ((lam : ℂ) * Complex.I) *
            (starRingEnd ℂ) (Complex.exp (((phi : ℂ) + (lam : ℂ)) * Complex.I)) = 0 := by
      rw [conj_exp_I_mul, h1, sub_self]
    linear_combination ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * hstep
  · have hstep :
        Complex.exp ((phi : ℂ) * Complex.I) -
          Complex.exp (((phi : ℂ) + (lam : ℂ)) * Complex.I) *
            (starRingEnd ℂ) (Complex.exp ((lam : ℂ) * Complex.I)) = 0 := by
      rw [h2, sub_self]
    linear_combination ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * hstep
  · linear_combination
      (Complex.exp ((phi : ℂ) * Complex.I) *
          (starRingEnd ℂ) (Complex.exp ((phi : ℂ) * Complex.I)) +
        Complex.exp (((phi : ℂ) + (lam : ℂ)) * Complex.I) *
          (starRingEnd ℂ) (Complex.exp (((phi : ℂ) + (lam : ℂ)) * Complex.I))) *
        inv_sqrt_two_mul_self +
      (1 / 2 : ℂ) * exp_I_mul_conj_self phi + (1 / 2 : ℂ) * h3

/-- The IBM Q single-qubit gate $u_2(\phi, \lambda)$ as an element of `Cslib.Quantum.Gate 1`. -/
noncomputable def u2Gate (phi lam : ℝ) : Gate 1 :=
  gate1OfBoolMatrix (u2Matrix phi lam) (u2Matrix_mem_unitaryGroup phi lam)

/-! ### 3. Standard Single-Qubit Gates and Exact IBM Q Realizations (`main.tex:272-298`) -/

/-- The single-qubit $T$ gate matrix $\mathrm{diag}(1, e^{i\pi/4})$ (`main.tex:275-280`). -/
noncomputable def tMatrix : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => 1
    | true, true => Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)
    | _, _ => 0

/-- The single-qubit $T^\dagger$ gate matrix $\mathrm{diag}(1, e^{-i\pi/4})$
(`main.tex:283-288`). -/
noncomputable def tDagMatrix : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => 1
    | true, true => Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I)
    | _, _ => 0

/-- Exact matrix identity $T = u_1(\pi/4)$ (`main.tex:275-280`). -/
theorem tMatrix_eq_u1Matrix : tMatrix = u1Matrix (Real.pi / 4) := by
  ext b c
  cases b <;> cases c <;> simp [tMatrix, u1Matrix]

/-- Exact matrix identity $T^\dagger = u_1(-\pi/4)$ (`main.tex:283-288`). -/
theorem tDagMatrix_eq_u1Matrix : tDagMatrix = u1Matrix (-(Real.pi / 4)) := by
  ext b c
  cases b <;> cases c <;> simp [tDagMatrix, u1Matrix]

/-- `tDagMatrix` is the conjugate transpose of `tMatrix`. -/
theorem tDagMatrix_eq_conjTranspose_tMatrix : tDagMatrix = tMatrixᴴ := by
  ext b c
  cases b <;> cases c <;> simp only [tDagMatrix, tMatrix, Matrix.conjTranspose_apply,
    Matrix.of_apply, Complex.star_def, map_zero, map_one]
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

/-- The single-qubit $T$ gate as `Cslib.Quantum.Gate 1`. -/
noncomputable def tGate : Gate 1 :=
  gate1OfBoolMatrix tMatrix (tMatrix_eq_u1Matrix ▸ u1Matrix_mem_unitaryGroup (Real.pi / 4))

/-- The single-qubit $T^\dagger$ gate as `Cslib.Quantum.Gate 1`. -/
noncomputable def tDagGate : Gate 1 :=
  gate1OfBoolMatrix tDagMatrix
    (tDagMatrix_eq_u1Matrix ▸ u1Matrix_mem_unitaryGroup (-(Real.pi / 4)))

/-- The single-qubit Pauli-$Z$ gate lifted from `Cslib.Quantum.pauliZ` to `Gate 1`. -/
noncomputable def pauliZGate : Gate 1 :=
  gate1OfBoolMatrix pauliZ pauliZ_mem_unitaryGroup

/-- Exact gate identity $T = u_1(\pi/4)$ (`main.tex:275-280`). -/
theorem tGate_eq_u1 : tGate = u1Gate (Real.pi / 4) := by
  apply Subtype.ext
  ext y x
  simp only [tGate, u1Gate, gate1OfBoolMatrix_apply, tMatrix_eq_u1Matrix]

/-- Exact gate identity $T^\dagger = u_1(-\pi/4)$ (`main.tex:283-288`). -/
theorem tDagGate_eq_u1 : tDagGate = u1Gate (-(Real.pi / 4)) := by
  apply Subtype.ext
  ext y x
  simp only [tDagGate, u1Gate, gate1OfBoolMatrix_apply, tDagMatrix_eq_u1Matrix]

/-- $T^\dagger = T^{-1}$. -/
theorem tDagGate_eq_inv : tDagGate = tGate⁻¹ := by
  rw [tGate_eq_u1, tDagGate_eq_u1, u1Gate_inv]

/-- Pauli-$Z$ as a frame change: $Z = u_1(\pi)$. -/
theorem pauliZGate_eq_u1_pi : pauliZGate = u1Gate Real.pi := by
  apply Subtype.ext
  ext y x
  have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  simp only [pauliZGate, u1Gate, gate1OfBoolMatrix_apply]
  cases y 0 <;> cases x 0 <;> simp [pauliZ_apply, u1Matrix, hpi]

/-- Exact IBM Q matrix identity $H = u_2(2\pi, 3\pi)$ (`main.tex:293-298`). -/
theorem hadamardMatrix_eq_u2Matrix :
    Gate.hadamardMatrix = u2Matrix (2 * Real.pi) (3 * Real.pi) := by
  have h2pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
  have h3pi : Complex.exp (3 * (Real.pi : ℂ) * Complex.I) = -1 := by
    have hsplit : 3 * (Real.pi : ℂ) * Complex.I =
        2 * (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  have h5pi : Complex.exp ((2 * (Real.pi : ℂ) + 3 * (Real.pi : ℂ)) * Complex.I) = -1 := by
    have hsplit : (2 * (Real.pi : ℂ) + 3 * (Real.pi : ℂ)) * Complex.I =
        2 * (Real.pi : ℂ) * Complex.I +
          (2 * (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I) := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_two_pi_mul_I,
      Complex.exp_pi_mul_I, one_mul, one_mul]
  ext b c
  cases b <;> cases c <;>
    simp only [Gate.hadamardMatrix, u2Matrix, Matrix.of_apply, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_inv, h2pi, h3pi, h5pi] <;>
    ring

/-- Exact IBM Q gate identity $H = u_2(2\pi, 3\pi)$ on `Cslib.Quantum.Gate.hadamard`
(`main.tex:293-298`). -/
theorem hadamard_eq_u2 : Gate.hadamard = u2Gate (2 * Real.pi) (3 * Real.pi) := by
  apply Subtype.ext
  ext y x
  change Gate.hadamardMatrix (y 0) (x 0) = u2Matrix (2 * Real.pi) (3 * Real.pi) (y 0) (x 0)
  rw [hadamardMatrix_eq_u2Matrix]

/-- Conjugation identity $H X H = Z$ on single-qubit gates. -/
theorem hadamard_mul_not_mul_hadamard :
    Gate.hadamard * Gate.not * Gate.hadamard = pauliZGate := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, pauliZGate, gate1OfBoolMatrix_apply,
    pauliZ_apply]
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      (∑ z : Fin 1 → Bool, f z) = f (fun _ ↦ false) + f (fun _ ↦ true) := fun f ↦ by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b))
      (fun z ↦ congrArg f (funext fun i ↦ by fin_cases i; rfl))]
    simp [add_comm]
  rw [hsum]
  simp only [hsum, Gate.hadamard_apply, Gate.not_apply]
  have hf : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    have := congrFun h 0; simp at this
  have hft : (fun _ : Fin 1 ↦ !false) = (fun _ : Fin 1 ↦ true) := rfl
  have htf : (fun _ : Fin 1 ↦ !true) = (fun _ : Fin 1 ↦ false) := rfl
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [hft, htf, hf, hf.symm, ↓reduceIte, Bool.and_false, Bool.and_true] <;>
    ring_nf <;>
    simp [inv_sqrt_two_sq]

/-! ### 4. Multiply-Controlled Z, CZ, CCZ, and Exact Circuit Decompositions (`main.tex:241-253`) -/

/-- The `k`-qubit multiply-controlled $Z$ gate (`MCZ`), applying a `-1` phase flip to the
all-ones computational basis state `fun _ ↦ true` and leaving all other basis states fixed. -/
noncomputable def mczGate (k : ℕ) : Gate k :=
  ⟨diagonal fun x : Fin k → Bool ↦ if ∀ i, x i = true then (-1 : ℂ) else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1 with x : 1
    by_cases h : ∀ i, x i = true <;> simp [h]⟩

/-- Entrywise characterization of `mczGate k`. -/
theorem mczGate_apply (k : ℕ) (y x : Fin k → Bool) :
    (mczGate k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x =
      if y = x then (if ∀ i, x i = true then (-1 : ℂ) else 1) else 0 := by
  by_cases h : y = x
  · subst h; simp [mczGate]
  · simp [mczGate, h]

/-- `mczGate k` is an involution: $\mathrm{MCZ}_k^2 = I$. -/
theorem mczGate_mul_self (k : ℕ) : mczGate k * mczGate k = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, mczGate, diagonal_mul_diagonal, diagonal_apply,
    OneMemClass.coe_one, Matrix.one_apply]
  by_cases h : y = x
  · subst h; by_cases hall : ∀ i, y i = true <;> simp [hall]
  · simp [h]

/-- The 2-qubit controlled-$Z$ gate $\mathrm{CZ} = \mathrm{MCZ}_2$. -/
noncomputable def czGate : Gate 2 := mczGate 2

/-- The 3-qubit doubly-controlled-$Z$ gate $\mathrm{CCZ} = \mathrm{MCZ}_3$. -/
noncomputable def cczGate : Gate 3 := mczGate 3

/-- Helper lemma: evaluation of a diagonal `Gate 1` placed on wire `i` on a basis state `ket x`. -/
private theorem eval_place1_u1_ket {n : ℕ} (lam : ℝ) (i : Fin n) (x : Fin n → Bool) :
    (place1 (u1Gate lam) i).eval (ket x) =
      (if x i then Complex.exp ((lam : ℂ) * Complex.I) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul]
  change (if ∀ j, (¬∃ a : Fin 1, wire1 i a = j) → y j = x j then
      (u1Gate lam : Matrix _ _ ℂ) (y ∘ wire1 i) (x ∘ wire1 i) else 0) = _
  rw [u1Gate_apply]
  by_cases hyx : y = x
  · subst hyx
    simp [wire1_apply]
  · simp only [hyx, ↓reduceIte, mul_zero]
    by_cases h1 : ∀ j, (¬∃ a : Fin 1, wire1 i a = j) → y j = x j
    · by_cases h2 : y ∘ wire1 i = x ∘ wire1 i
      · exfalso
        apply hyx
        funext j
        by_cases hj : j = i
        · subst hj
          exact congrFun h2 0
        · exact h1 j fun ⟨a, ha⟩ ↦ hj (by simpa using ha.symm)
      · simp only [h2, ↓reduceIte, ite_self]
    · simp only [h1, ↓reduceIte]

/-- Helper lemma: evaluation of placed `Gate.cnot` on a basis state `ket x`. -/
private theorem eval_place2_cnot_ket {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x : Fin n → Bool) :
    (place2 Gate.cnot c t hct).eval (ket x) =
      ket (Function.update x t (x t ^^ x c)) := by
  change (PlacedGate.mk 2 (Gate.ofPerm _) (wire2 c t hct)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hjt : j = t
  · subst hjt
    refine (splitEquiv_symm_apply_wire (wire2 c j hct) _ _ 1).trans ?_
    rw [Function.update_self]
    change Function.update (x ∘ wire2 c j hct) 1
      ((x ∘ wire2 c j hct) 1 ^^ (x ∘ wire2 c j hct) 0) 1 = (x j ^^ x c)
    rw [Function.update_self]
    rfl
  · by_cases hjc : j = c
    · subst hjc
      refine (splitEquiv_symm_apply_wire (wire2 j t hct) _ _ 0).trans ?_
      rw [Function.update_of_ne hjt]
      change Function.update (x ∘ wire2 j t hct) 1
        ((x ∘ wire2 j t hct) 1 ^^ (x ∘ wire2 j t hct) 0) 0 = x j
      rw [Function.update_of_ne (by decide)]
      rfl
    · have hnot : ¬∃ a : Fin 2, wire2 c t hct a = j := by
        rintro ⟨a, ha⟩
        fin_cases a
        · exact hjc ha.symm
        · exact hjt ha.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, Function.update_of_ne hjt]
      rfl

/-- Helper lemma: evaluation of placed `Gate.not` on a basis state `ket x`. -/
private theorem eval_place1_not_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (place1 Gate.not i).eval (ket x) = ket (Function.update x i (!x i)) := by
  change (PlacedGate.mk 1 (Gate.ofPerm _) (wire1 i)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hji : j = i
  · subst hji
    refine (splitEquiv_symm_apply_wire (wire1 j) _ _ 0).trans ?_
    rw [Function.update_self]
    rfl
  · have hnot : ¬∃ a : Fin 1, wire1 i a = j := by
      rintro ⟨a, ha⟩
      exact hji ha.symm
    rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, Function.update_of_ne hji]
    rfl

/-- Action of a placed Hadamard gate `place1 Gate.hadamard i` on a computational basis state
`ket x`. -/
theorem eval_place1_hadamard_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (place1 Gate.hadamard i).eval (ket x) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) •
        (ket (Function.update x i false) +
          (if x i then (-1 : ℂ) else 1) • ket (Function.update x i true)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ a : Fin 1, wire1 i a = j) → y j = x j then
      (Gate.hadamard : Matrix _ _ ℂ) (y ∘ wire1 i) (x ∘ wire1 i) else 0) = _
  have hiff : (∀ j, (¬∃ a : Fin 1, wire1 i a = j) → y j = x j) ↔ ∀ j, j ≠ i → y j = x j := by
    constructor
    · intro h j hji; exact h j fun ⟨_, ha⟩ ↦ hji (by simpa [wire1_apply] using ha.symm)
    · intro h j hj; exact h j fun hji ↦ hj ⟨0, by simp [wire1_apply, hji]⟩
  simp only [hiff]
  simp only [Gate.hadamard_apply, Function.comp_apply, wire1_apply,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply, smul_eq_mul]
  by_cases hoff : ∀ j, j ≠ i → y j = x j
  · simp only [eq_true hoff, ↓reduceIte]
    have hfalse : y = Function.update x i false ↔ y i = false := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro hy; funext j; by_cases hji : j = i
        · subst hji; simp [hy]
        · rw [Function.update_of_ne hji, hoff j hji]
    have htrue : y = Function.update x i true ↔ y i = true := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro hy; funext j; by_cases hji : j = i
        · subst hji; simp [hy]
        · rw [Function.update_of_ne hji, hoff j hji]
    cases hyi : y i <;> cases x i <;>
      simp [hfalse, htrue, hyi, mul_comm]
  · have hneF : y ≠ Function.update x i false := by
      intro h; exact hoff fun j hji ↦ by rw [h, Function.update_of_ne hji]
    have hneT : y ≠ Function.update x i true := by
      intro h; exact hoff fun j hji ↦ by rw [h, Function.update_of_ne hji]
    simp only [eq_false hoff, ↓reduceIte, hneF, hneT, mul_zero, add_zero]

/-- Two unitaries in `unitaryGroup (Fin n → Bool) ℂ` are equal iff they agree on all
computational basis states `ket x`. -/
theorem unitary_eq_of_eval_ket {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ}
    (h : ∀ x : Fin n → Bool, unitaryEquiv U (ket x) = unitaryEquiv V (ket x)) : U = V := by
  apply Subtype.ext
  ext y x
  have hx := congrArg (fun ψ : Qubits n ↦ ψ.ofLp y) (h x)
  simpa [unitaryEquiv_apply, mulVec, dotProduct] using hx

/-- The IBM Q realization of `CZ` using one `CX` and two single-qubit Hadamard gates
(`main.tex:241`): $(I \otimes H)\,\mathrm{CX}\,(I \otimes H)$. -/
noncomputable def czCircuit : Circuit 2 :=
  [place1 Gate.hadamard 1, place2 Gate.cnot 0 1 (by decide), place1 Gate.hadamard 1]

/-- Exact unitary equality: `czCircuit` realizes `czGate` (`main.tex:241`). -/
theorem czCircuit_matrix_eq_czGate : czCircuit.matrix = czGate := by
  apply unitary_eq_of_eval_ket
  intro x
  change czCircuit.eval (ket x) = unitaryEquiv czGate (ket x)
  simp only [czCircuit, Circuit.eval_cons, Circuit.eval_nil, eval_place1_hadamard_ket,
    eval_place2_cnot_ket, map_smul, map_add]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  ext y
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply,
    smul_eq_mul, Function.update_self, Function.update_of_ne h01, Function.update_idem,
    unitaryEquiv_apply, mulVec, dotProduct, czGate, mczGate_apply, Bool.false_xor, Bool.true_xor]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one]
    have hfin2 : (∀ i : Fin 2, x i = true) ↔ x 0 = true ∧ x 1 = true := by
      constructor
      · intro h; exact ⟨h 0, h 1⟩
      · intro ⟨h0, h1⟩ i; fin_cases i <;> assumption
    have hsplit : ∀ b : Bool, y = Function.update x 1 b ↔ y 0 = x 0 ∧ y 1 = b := fun b ↦ by
      constructor
      · intro h; rw [h]; simp
      · intro ⟨h0, h1⟩; funext i; fin_cases i
        · simp [h0]
        · simp [h1]
    have hyx : y = x ↔ y 0 = x 0 ∧ y 1 = x 1 := by
      constructor
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
      · intro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
    simp only [hfin2, hsplit false, hsplit true, hyx]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_true,
        and_false, ↓reduceIte, Bool.not_false, Bool.not_true] <;>
      ring_nf <;>
      simp [inv_sqrt_two_sq]
  · intro z _ hzx
    simp [hzx]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

/-- Exact gate count of `czCircuit`: 3 gates (1 `CX` and 2 `H`). -/
theorem czCircuit_length : czCircuit.length = 3 := by
  rfl

/-- The optimal 6-CNOT, 4-$T$, 3-$T^\dagger$ decomposition of the 3-qubit `CCZ` gate
(`main.tex:241-249`, Shende–Markov [10]). -/
noncomputable def cczCircuit : Circuit 3 :=
  [ place1 tGate 0,
    place1 tGate 1,
    place1 tGate 2,
    place2 Gate.cnot 0 1 (by decide),
    place1 tDagGate 1,
    place2 Gate.cnot 2 1 (by decide),
    place1 tGate 1,
    place2 Gate.cnot 0 1 (by decide),
    place1 tDagGate 1,
    place2 Gate.cnot 2 1 (by decide),
    place2 Gate.cnot 0 2 (by decide),
    place1 tDagGate 2,
    place2 Gate.cnot 0 2 (by decide) ]

/-- Exact unitary equality: the 6-CNOT circuit `cczCircuit` realizes `cczGate`
(`main.tex:241-249`). -/
theorem cczCircuit_matrix_eq_cczGate : cczCircuit.matrix = cczGate := by
  apply unitary_eq_of_eval_ket
  intro x
  change cczCircuit.eval (ket x) = unitaryEquiv cczGate (ket x)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hstep : cczCircuit.eval (ket x) =
      (Complex.exp
        ((((if x 0 then (1 : ℝ) else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0) -
          (if x 1 ^^ x 0 then 1 else 0) + (if (x 1 ^^ x 0) ^^ x 2 then 1 else 0) -
          (if ((x 1 ^^ x 0) ^^ x 2) ^^ x 0 then 1 else 0) -
          (if x 2 ^^ x 0 then 1 else 0)) * (Real.pi / 4) : ℝ) * Complex.I)) • ket x := by
    simp only [cczCircuit, Circuit.eval_cons, Circuit.eval_nil, tGate_eq_u1, tDagGate_eq_u1,
      eval_place1_u1_ket, eval_place2_cnot_ket, map_smul, Function.update_self,
      Function.update_of_ne h01, Function.update_of_ne h02,
      Function.update_of_ne h21, Function.update_idem]
    have hrestore :
        Function.update
          (Function.update x 1 ((((x 1 ^^ x 0) ^^ x 2) ^^ x 0) ^^ x 2)) 2
          ((x 2 ^^ x 0) ^^ x 0) = x := by
      funext i
      fin_cases i
      · simp [h02, h01]
      · change Function.update
            (Function.update x 1 ((((x 1 ^^ x 0) ^^ x 2) ^^ x 0) ^^ x 2)) 2
            ((x 2 ^^ x 0) ^^ x 0) 1 = x 1
        simp only [Function.update_of_ne h12, Function.update_self]
        cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
      · change Function.update
            (Function.update x 1 ((((x 1 ^^ x 0) ^^ x 2) ^^ x 0) ^^ x 2)) 2
            ((x 2 ^^ x 0) ^^ x 0) 2 = x 2
        simp only [Function.update_self]
        cases x 0 <;> cases x 2 <;> rfl
    rw [hrestore]
    simp only [smul_smul]
    congr 1
    cases x 0 <;> cases x 1 <;> cases x 2 <;>
      simp [← Complex.exp_add]
    congr 1
    ring
  rw [hstep]
  ext y
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul,
    unitaryEquiv_apply, mulVec, dotProduct, cczGate, mczGate_apply]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one]
    have hfin3 : (∀ i : Fin 3, x i = true) ↔ x 0 = true ∧ x 1 = true ∧ x 2 = true := by
      constructor
      · intro h; exact ⟨h 0, h 1, h 2⟩
      · intro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, mul_one, hfin3]
      have hphase :
          (((if y 0 then (1 : ℝ) else 0) + (if y 1 then 1 else 0) + (if y 2 then 1 else 0) -
            (if y 1 ^^ y 0 then 1 else 0) + (if (y 1 ^^ y 0) ^^ y 2 then 1 else 0) -
            (if ((y 1 ^^ y 0) ^^ y 2) ^^ y 0 then 1 else 0) -
            (if y 2 ^^ y 0 then 1 else 0)) * (Real.pi / 4) : ℝ) =
            if y 0 = true ∧ y 1 = true ∧ y 2 = true then Real.pi else 0 := by
        cases y 0 <;> cases y 1 <;> cases y 2 <;> simp
        ring
      rw [hphase]
      by_cases hall : y 0 = true ∧ y 1 = true ∧ y 2 = true
      · simp [hall, Complex.exp_pi_mul_I]
      · simp [hall]
    · simp [hyx]
  · intro z _ hzx; simp [hzx]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- Exact gate counts of `cczCircuit`: 13 gates total (6 `CX`, 4 `T`, 3 `T†`; `main.tex:241`). -/
theorem cczCircuit_gate_counts :
    cczCircuit.length = 13 ∧
      (cczCircuit.filter fun g ↦ g.arity = 2).length = 6 ∧
      (cczCircuit.filter fun g ↦ g.arity = 1).length = 7 := by
  decide

/-- The IBM Q Toffoli decomposition (`[H₂] ++ cczCircuit ++ [H₂]`, matching `decomposed_toffoli.png`
in `main.tex:241-249`): 6 `CX`, 7 `T`/`T†`, and 2 `H` gates. -/
noncomputable def toffoliCircuit : Circuit 3 :=
  [place1 Gate.hadamard 2] ++ cczCircuit ++ [place1 Gate.hadamard 2]

/-- Exact unitary equality: `toffoliCircuit` realizes `Cslib.Quantum.Gate.toffoli`
(`main.tex:241-249`). -/
theorem toffoliCircuit_matrix_eq_toffoli : toffoliCircuit.matrix = Gate.toffoli := by
  apply unitary_eq_of_eval_ket
  intro x
  change toffoliCircuit.eval (ket x) = unitaryEquiv Gate.toffoli (ket x)
  have hccz : ∀ z : Fin 3 → Bool,
      cczCircuit.eval (ket z) = (if z 0 && z 1 && z 2 then (-1 : ℂ) else 1) • ket z := by
    intro z
    rw [Circuit.eval, cczCircuit_matrix_eq_cczGate]
    ext y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, cczGate, mczGate_apply,
      WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
    rw [Finset.sum_eq_single z]
    · simp only [↓reduceIte, mul_one]
      have hfin3 : (∀ i : Fin 3, z i = true) ↔ (z 0 && z 1 && z 2) = true := by
        constructor
        · intro h; simp [h 0, h 1, h 2]
        · intro h i
          simp only [Bool.and_eq_true] at h
          fin_cases i
          · exact h.1.1
          · exact h.1.2
          · exact h.2
      by_cases hyz : y = z
      · subst hyz; simp [hfin3]
      · simp [hyz]
    · intro w _ hwz; simp [hwz]
    · intro hz; exact (hz (Finset.mem_univ z)).elim
  simp only [toffoliCircuit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    eval_place1_hadamard_ket, hccz, map_smul, map_add]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have htof : unitaryEquiv Gate.toffoli (ket x) =
      ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
    ext y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, Gate.toffoli, Gate.ofInvolutive,
      Gate.ofPerm_apply, ket_apply]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, mul_one]; rfl
    · intro z _ hzx; simp [hzx]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  rw [htof]
  ext y
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply,
    smul_eq_mul, Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12,
    Function.update_idem]
  have hsplit : ∀ b : Bool, y = Function.update x 2 b ↔ y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = b := by
    intro b
    constructor
    · intro h; rw [h]; simp
    · intro ⟨h0, h1, h2⟩
      funext i
      fin_cases i
      · simp [h0]
      · simp [h1]
      · simp [h2]
  simp only [hsplit false, hsplit true, hsplit (x 2 ^^ (x 0 && x 1))]
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    cases y 0 <;> cases y 1 <;> cases y 2 <;>
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true,
      Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, and_false,
      ↓reduceIte] <;>
    ring_nf <;>
    simp [inv_sqrt_two_sq]

/-! ### 5. Grover Diffusion Operator and Simplified 2-Qubit Realizations (`main.tex:112-121,
  253`) -/

/-- The `n`-qubit Grover diffusion matrix $D_n = 2|s_n\rangle\langle s_n| - I$ on
`Fin n → Bool`, with entries $(D_n)_{y,x} = 2 / 2^n - \delta_{y,x}$. -/
noncomputable def groverDiffusionMatrix (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ (2 : ℂ) / ((2 ^ n : ℕ) : ℂ) - if y = x then 1 else 0

/-- Identification of `groverDiffusionMatrix n` with `PaperLib`'s `Matrix.groverMatrix (2 ^ n) ℂ`
via `boolVecEquivFinPow n`. -/
theorem groverDiffusionMatrix_eq_submatrix_groverMatrix (n : ℕ) :
    groverDiffusionMatrix n =
      (Matrix.groverMatrix (2 ^ n) ℂ).submatrix
        (boolVecEquivFinPow n) (boolVecEquivFinPow n) := by
  ext y x
  simp [groverDiffusionMatrix, Matrix.groverMatrix_apply, (boolVecEquivFinPow n).apply_eq_iff_eq]

/-- `groverDiffusionMatrix n` is unitary (in fact Hermitian and involutive). -/
theorem groverDiffusionMatrix_mem_unitaryGroup (n : ℕ) :
    groverDiffusionMatrix n ∈ unitaryGroup (Fin n → Bool) ℂ := by
  have hne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero)
  have hmul : Matrix.groverMatrix (2 ^ n) ℂ * Matrix.groverMatrix (2 ^ n) ℂ = 1 :=
    Matrix.groverMatrix_mul_self hne
  have hstar : (Matrix.groverMatrix (2 ^ n) ℂ)ᴴ = Matrix.groverMatrix (2 ^ n) ℂ := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.groverMatrix_apply, eq_comm]
    by_cases h : j = i <;> simp [h]
  rw [groverDiffusionMatrix_eq_submatrix_groverMatrix, submatrix_equiv_mem_unitary,
    mem_unitaryGroup_iff, star_eq_conjTranspose, hstar, hmul]

/-- The `n`-qubit Grover diffusion gate `D_n : Cslib.Quantum.Gate n`. -/
noncomputable def groverDiffusionGate (n : ℕ) : Gate n :=
  ⟨groverDiffusionMatrix n, groverDiffusionMatrix_mem_unitaryGroup n⟩

/-- `groverDiffusionGate n` is an involution: $D_n^2 = I$. -/
theorem groverDiffusionGate_mul_self (n : ℕ) :
    groverDiffusionGate n * groverDiffusionGate n = 1 := by
  have hne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero)
  apply Subtype.ext
  change groverDiffusionMatrix n * groverDiffusionMatrix n = 1
  rw [groverDiffusionMatrix_eq_submatrix_groverMatrix, submatrix_mul_equiv,
    Matrix.groverMatrix_mul_self hne, submatrix_one_equiv]

/-- Unsimplified 2-qubit Grover diffusion circuit
$H^{\otimes 2} X^{\otimes 2}\,\mathrm{CZ}\,X^{\otimes 2} H^{\otimes 2}$ (`main.tex:241, 253`). -/
noncomputable def groverDiffusion2Circuit : Circuit 2 :=
  [ place1 Gate.hadamard 0, place1 Gate.hadamard 1,
    place1 Gate.not 0, place1 Gate.not 1 ] ++
  czCircuit ++
  [ place1 Gate.not 0, place1 Gate.not 1,
    place1 Gate.hadamard 0, place1 Gate.hadamard 1 ]

/-- Simplified 2-qubit Grover diffusion circuit (`main.tex:253`) using **six single-qubit gates
and one CX gate**: applying $H X H = Z$ on wire 1 eliminates the redundant Hadamard/X pairs,
leaving `[H₀, X₀, Z₁, CX(0,1), Z₁, X₀, H₀]`. -/
noncomputable def simplifiedDiffusion2Circuit : Circuit 2 :=
  [ place1 Gate.hadamard 0,
    place1 Gate.not 0,
    place1 pauliZGate 1,
    place2 Gate.cnot 0 1 (by decide),
    place1 pauliZGate 1,
    place1 Gate.not 0,
    place1 Gate.hadamard 0 ]

/-- Exact gate counts of `simplifiedDiffusion2Circuit`: 6 single-qubit gates and 1 `CX` gate
(`main.tex:253`). -/
theorem simplifiedDiffusion2Circuit_gate_counts :
    simplifiedDiffusion2Circuit.length = 7 ∧
      (simplifiedDiffusion2Circuit.filter fun g ↦ g.arity = 1).length = 6 ∧
      (simplifiedDiffusion2Circuit.filter fun g ↦ g.arity = 2).length = 1 := by
  decide

/-- The simplified 6-single-qubit + 1-CX diffusion circuit realizes `-D_2` (equal to the
2-qubit Grover diffusion operator up to global phase `-1`; `main.tex:253`). -/
theorem simplifiedDiffusion2Circuit_matrix :
    (simplifiedDiffusion2Circuit.matrix :
      Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) = -(groverDiffusionMatrix 2) := by
  have hket : ∀ x : Fin 2 → Bool,
      simplifiedDiffusion2Circuit.eval (ket x) =
        -(unitaryEquiv (groverDiffusionGate 2) (ket x)) := by
    intro x
    simp only [simplifiedDiffusion2Circuit, Circuit.eval_cons, Circuit.eval_nil,
      pauliZGate_eq_u1_pi, eval_place1_hadamard_ket, eval_place1_not_ket, eval_place1_u1_ket,
      eval_place2_cnot_ket, map_smul, map_add]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
    ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_neg, Pi.smul_apply, Pi.add_apply,
      Pi.neg_apply, ket_apply, smul_eq_mul, Function.update_self, Function.update_of_ne h01,
      Function.update_of_ne h10, Function.update_idem, hpi,
      unitaryEquiv_apply, mulVec, dotProduct, groverDiffusionGate, groverDiffusionMatrix,
      Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, mul_one]
      have hpair : ∀ (a b c : Bool),
          y = Function.update (Function.update (Function.update x 0 a) 1 b) 0 c ↔
            y 0 = c ∧ y 1 = b := by
        intro a b c
        constructor
        · intro h; rw [h]; simp
        · intro ⟨h0, h1⟩; funext i; fin_cases i
          · simp [h0]
          · simp [h1]
      have hyx : y = x ↔ y 0 = x 0 ∧ y 1 = x 1 := by
        constructor
        · intro h; rw [h]; exact ⟨rfl, rfl⟩
        · intro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
      simp only [hpair, hyx]
      cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;>
        simp only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
          Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, ↓reduceIte] <;>
        ring_nf <;>
        simp [inv_sqrt_two_sq] <;>
        norm_num
    · intro z _ hzx; simp [hzx]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  ext y x
  have hx := congrArg (fun ψ : Qubits 2 ↦ ψ.ofLp y) (hket x)
  simpa [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct, groverDiffusionGate] using hx

/-- The unsimplified 2-qubit diffusion circuit `groverDiffusion2Circuit` has the exact same
unitary matrix as `simplifiedDiffusion2Circuit` (namely `-D_2`). -/
theorem groverDiffusion2Circuit_matrix :
    (groverDiffusion2Circuit.matrix :
      Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) = -(groverDiffusionMatrix 2) := by
  have hplace_mul : ∀ (G₁ G₂ : Gate 1) (i : Fin 2),
      (place1 G₁ i).matrix * (place1 G₂ i).matrix = (place1 (G₁ * G₂) i).matrix := by
    intro G₁ G₂ i
    exact (place (wire1 i)).map_mul G₁ G₂ |>.symm
  have hcomm : ∀ (G₀ G₁ : Gate 1),
      (place1 G₀ (0 : Fin 2)).matrix * (place1 G₁ (1 : Fin 2)).matrix =
        (place1 G₁ (1 : Fin 2)).matrix * (place1 G₀ (0 : Fin 2)).matrix := by
    intro G₀ G₁
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hmat1 : ∀ (G : Gate 1) (i : Fin 2) (u v : Fin 2 → Bool),
        ((place1 G i).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) u v =
          if ∀ j : Fin 2, j ≠ i → u j = v j then
            (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ u i) (fun _ ↦ v i)
          else 0 := by
      intro G i u v
      rw [PlacedGate.matrix_apply]
      change (if ∀ j, (¬∃ a : Fin 1, wire1 i a = j) → u j = v j then
        (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (u ∘ wire1 i) (v ∘ wire1 i) else 0) = _
      have hiff : (∀ j, (¬∃ a : Fin 1, wire1 i a = j) → u j = v j) ↔
          ∀ j, j ≠ i → u j = v j := by
        constructor
        · intro h j hji; exact h j fun ⟨_, ha⟩ ↦ hji (by simpa [wire1_apply] using ha.symm)
        · intro h j hj; exact h j fun hji ↦ hj ⟨0, by simp [wire1_apply, hji]⟩
      simp only [hiff]
      rfl
    apply Subtype.ext
    ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, hmat1]
    rw [Finset.sum_eq_single (Function.update x 1 (y 1)),
      Finset.sum_eq_single (Function.update x 0 (y 0))]
    · have hcond0 : ∀ j : Fin 2, j ≠ 0 → y j = Function.update x 1 (y 1) j := by
        intro j hj; fin_cases j
        · exact (hj rfl).elim
        · simp
      have hcond1 : ∀ j : Fin 2, j ≠ 1 → Function.update x 1 (y 1) j = x j := by
        intro j hj; fin_cases j
        · simp
        · exact (hj rfl).elim
      have hcond1' : ∀ j : Fin 2, j ≠ 1 → y j = Function.update x 0 (y 0) j := by
        intro j hj; fin_cases j
        · simp
        · exact (hj rfl).elim
      have hcond0' : ∀ j : Fin 2, j ≠ 0 → Function.update x 0 (y 0) j = x j := by
        intro j hj; fin_cases j
        · exact (hj rfl).elim
        · simp
      simp only [eq_true hcond0, eq_true hcond1, eq_true hcond1', eq_true hcond0', ↓reduceIte,
        Function.update_self, Function.update_of_ne h01, Function.update_of_ne h10]
      ring
    · intro z _ hz
      by_cases h1 : ∀ j : Fin 2, j ≠ 1 → y j = z j
      · by_cases h0 : ∀ j : Fin 2, j ≠ 0 → z j = x j
        · exfalso; apply hz; funext j; fin_cases j
          · exact (h1 0 h01).symm
          · exact h0 1 h10
        · simp [h0]
      · simp [h1]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz
      by_cases h0 : ∀ j : Fin 2, j ≠ 0 → y j = z j
      · by_cases h1 : ∀ j : Fin 2, j ≠ 1 → z j = x j
        · exfalso; apply hz; funext j; fin_cases j
          · exact h1 0 h01
          · exact (h0 1 h10).symm
        · simp [h1]
      · simp [h0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmat : groverDiffusion2Circuit.matrix = simplifiedDiffusion2Circuit.matrix := by
    simp only [groverDiffusion2Circuit, czCircuit, simplifiedDiffusion2Circuit,
      Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
    set H0 := (place1 Gate.hadamard (0 : Fin 2)).matrix
    set H1 := (place1 Gate.hadamard (1 : Fin 2)).matrix
    set X0 := (place1 Gate.not (0 : Fin 2)).matrix
    set X1 := (place1 Gate.not (1 : Fin 2)).matrix
    set Z1 := (place1 pauliZGate (1 : Fin 2)).matrix
    set CX := (place2 Gate.cnot (0 : Fin 2) (1 : Fin 2) (by decide)).matrix
    have hZ : H1 * X1 * H1 = Z1 := by
      simp only [H1, X1, Z1, hplace_mul, hadamard_mul_not_mul_hadamard]
    have hH0H1 : H0 * H1 = H1 * H0 := hcomm Gate.hadamard Gate.hadamard
    have hX0H1 : X0 * H1 = H1 * X0 := hcomm Gate.not Gate.hadamard
    have hX0X1 : X0 * X1 = X1 * X0 := hcomm Gate.not Gate.not
    have hL : H1 * H0 * X1 * X0 * H1 = H0 * X0 * Z1 := by
      calc
        H1 * H0 * X1 * X0 * H1
            = H0 * H1 * X1 * X0 * H1 := by rw [← hH0H1]
        _ = H0 * (H1 * (X1 * X0)) * H1 := by simp only [mul_assoc]
        _ = H0 * (H1 * (X0 * X1)) * H1 := by rw [hX0X1]
        _ = H0 * ((H1 * X0) * X1) * H1 := by simp only [mul_assoc]
        _ = H0 * ((X0 * H1) * X1) * H1 := by rw [← hX0H1]
        _ = H0 * X0 * (H1 * X1 * H1) := by simp only [mul_assoc]
        _ = H0 * X0 * Z1 := by rw [hZ]
    have hR : H1 * X1 * X0 * H1 * H0 = Z1 * X0 * H0 := by
      calc
        H1 * X1 * X0 * H1 * H0
            = H1 * X1 * (X0 * H1) * H0 := by simp only [mul_assoc]
        _ = H1 * X1 * (H1 * X0) * H0 := by rw [hX0H1]
        _ = (H1 * X1 * H1) * X0 * H0 := by simp only [mul_assoc]
        _ = Z1 * X0 * H0 := by rw [hZ]
    calc
      H1 * H0 * X1 * X0 * (H1 * CX * H1 * (X1 * X0 * H1 * H0))
          = (H1 * H0 * X1 * X0 * H1) * CX * (H1 * X1 * X0 * H1 * H0) := by simp only [mul_assoc]
      _ = (H0 * X0 * Z1) * CX * (Z1 * X0 * H0) := by rw [hL, hR]
      _ = H0 * X0 * Z1 * CX * Z1 * X0 * H0 := by simp only [mul_assoc]
  rw [hmat, simplifiedDiffusion2Circuit_matrix]

/-- The uniform 2-qubit superposition $|++\rangle = \frac{1}{2}\sum_{x \in \{0,1\}^2} |x\rangle$. -/
noncomputable def uniformTwoQubitState : Qubits 2 :=
  WithLp.toLp 2 fun _ ↦ (1 / 2 : ℂ)

/-- Phase-flip oracle $O_w$ marking a single `n`-qubit basis state `w : Fin n → Bool`. -/
noncomputable def markedOracleGate {n : ℕ} (w : Fin n → Bool) : Gate n :=
  ⟨diagonal fun x ↦ if x = w then (-1 : ℂ) else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1 with x : 1
    by_cases h : x = w <;> simp [h]⟩

/-- One 2-qubit Grover iteration $D_2 O_w$ maps the uniform superposition $|++\rangle$
exactly to the marked state $|w\rangle$, giving measurement probability $1$ (`main.tex:169,
  253`). -/
theorem grover_two_qubit_single_step_exact (w : Fin 2 → Bool) :
    unitaryEquiv (groverDiffusionGate 2 * markedOracleGate w) uniformTwoQubitState = ket w ∧
      measureProb (unitaryEquiv (groverDiffusionGate 2 * markedOracleGate w) uniformTwoQubitState)
        {w} = 1 := by
  have hstate :
      unitaryEquiv (groverDiffusionGate 2 * markedOracleGate w) uniformTwoQubitState = ket w := by
    rw [unitaryEquiv_mul]
    have horacle : unitaryEquiv (markedOracleGate w) uniformTwoQubitState =
        WithLp.toLp 2 fun z ↦ (if z = w then (-1 : ℂ) else 1) * (1 / 2 : ℂ) := by
      ext z
      simp only [unitaryEquiv_apply, mulVec, dotProduct, uniformTwoQubitState,
        markedOracleGate, diagonal_apply]
      rw [Finset.sum_eq_single z]
      · simp
      · intro x _ hxz; simp [hxz.symm]
      · intro hz; exact (hz (Finset.mem_univ z)).elim
    rw [horacle]
    ext y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, groverDiffusionGate, groverDiffusionMatrix,
      Matrix.of_apply, ket_apply]
    have hsum4 : ∀ f : (Fin 2 → Bool) → ℂ,
        (∑ z : Fin 2 → Bool, f z) =
          f (fun i ↦ if i = 0 then false else false) +
          f (fun i ↦ if i = 0 then false else true) +
          f (fun i ↦ if i = 0 then true else false) +
          f (fun i ↦ if i = 0 then true else true) := by
      intro f
      let e : (Fin 2 → Bool) ≃ Bool × Bool := finTwoArrowEquiv Bool
      rw [Fintype.sum_equiv e f (fun p ↦ f (e.symm p)) (fun z ↦ by simp)]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      have hff : e.symm (false, false) = (fun i ↦ if i = 0 then false else false) := by
        funext i; fin_cases i <;> rfl
      have hft : e.symm (false, true) = (fun i ↦ if i = 0 then false else true) := by
        funext i; fin_cases i <;> rfl
      have htf : e.symm (true, false) = (fun i ↦ if i = 0 then true else false) := by
        funext i; fin_cases i <;> rfl
      have htt : e.symm (true, true) = (fun i ↦ if i = 0 then true else true) := by
        funext i; fin_cases i <;> rfl
      rw [hff, hft, htf, htt]
      ring
    rw [hsum4]
    have hw_eq : w = (fun i ↦ if i = 0 then w 0 else w 1) := by
      funext i; fin_cases i <;> rfl
    have hy_eq : y = (fun i ↦ if i = 0 then y 0 else y 1) := by
      funext i; fin_cases i <;> rfl
    rw [hw_eq, hy_eq]
    have hfun_eq : ∀ a b c d : Bool,
        ((fun i : Fin 2 ↦ if i = 0 then a else b) = (fun i : Fin 2 ↦ if i = 0 then c else d)) ↔
          a = c ∧ b = d := by
      intro a b c d
      constructor
      · intro h; exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
      · intro ⟨h1, h2⟩; subst h1; subst h2; rfl
    simp only [hfun_eq]
    cases w 0 <;> cases w 1 <;> cases y 0 <;> cases y 1 <;> norm_num
  exact ⟨hstate, by rw [hstate, measureProb_ket]; simp⟩

end Papers.arxiv_2301_02944

end
