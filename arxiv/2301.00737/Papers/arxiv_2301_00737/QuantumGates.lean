module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Govindankutty, Sudarshan K.
   Srinivasan, Nimish Mathure, "Rotational Abstractions for Verification of Quantum Fourier
   Transform Circuits", arXiv:2301.00737, https://arxiv.org/abs/2301.00737, DOI:
   https://doi.org/10.1049/qtc2.12055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Fourier
import CslibFrontier.Foundations.Data.ZMod.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Quantum Gates and QFT Unitary Operator (`arXiv:2301.00737`, §2–§3)

This module defines the concrete Hilbert-space quantum gate primitives and Quantum Fourier
Transform (QFT) unitary operator used in Sections 2 and 3 of Govindankutty, Srinivasan, and
Mathure, *Rotational Abstractions for Verification of Quantum Fourier Transform Circuits*
(`arXiv:2301.00737`, `main.tex:139-310`), built directly on
`Cslib.Quantum` (`CslibFrontier.Computability.Circuit.Quantum.Basic`,
`CslibFrontier.Computability.Circuit.Quantum.PhaseGates`, and
`CslibFrontier.Foundations.Quantum.Fourier`).

## Main definitions

* `Papers.arxiv_2301_00737.phaseR`: single-qubit rotation gate
  `R_n = diag(1, exp (2πi / 2^n))` (`main.tex:228-232`).
* `Papers.arxiv_2301_00737.controlledRGate`: two-qubit controlled-`R_n` gate via
  `Cslib.Quantum.Gate.controlled`.
* `Papers.arxiv_2301_00737.QFTGate`, `Papers.arxiv_2301_00737.QFTCircuit`:
  syntax and compilation of `{H, CR_n}` quantum circuits to `Cslib.Quantum.Circuit`.
* `Papers.arxiv_2301_00737.bigEndianEquivZMod`, `Papers.arxiv_2301_00737.qftUnitary`,
  `Papers.arxiv_2301_00737.qftUnitaryRev`: transport of `Cslib.Quantum.qft (2 ^ m)` to
  `Cslib.Quantum.Qubits m` in standard and bit-reversed output wire orderings.

## Main results

* `Papers.arxiv_2301_00737.phaseR_succ_mul_self`: `R_{n+1} * R_{n+1} = R_n`, together with the
  counterexample `Papers.arxiv_2301_00737.phaseR_one_sq_ne_phaseR_two` for the `R_{n-1}` index
  slip in the proof of Lemma 4 (`main.tex:632`).
* `Papers.arxiv_2301_00737.qftUnitaryRev_ket_apply`: exact amplitude formula of the bit-reversed
  QFT on computational basis states (`main.tex:189-203`).
* `Papers.arxiv_2301_00737.eval_eq_of_eq_on_ket`: basis-vector verification sufficiency by
  linearity (`main.tex:306-309`).
-/

public section

namespace Papers.arxiv_2301_00737

open Cslib.Quantum Matrix Finset
open scoped Real

/-- The single-qubit phase rotation gate `R_n = diag(1, exp (2πi / 2^n))` (`main.tex:228-232`). -/
noncomputable def phaseR (n : ℕ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then
        if x 0 then Complex.exp (2 * π * Complex.I / (2 ^ n : ℂ)) else 1
      else 0, by
    have hnorm : Complex.exp (2 * π * Complex.I / (2 ^ n : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (2 * π * Complex.I / (2 ^ n : ℂ))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : 2 * (π : ℂ) * Complex.I / (2 ^ n : ℂ) +
          (starRingEnd ℂ) (2 * (π : ℂ) * Complex.I / (2 ^ n : ℂ)) = 0 := by
        simp only [map_div₀, map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then
          if z 0 then Complex.exp (2 * π * Complex.I / (2 ^ n : ℂ)) else 1 else 0) *
        star (if x 0 = z 0 then
          if z 0 then Complex.exp (2 * π * Complex.I / (2 ^ n : ℂ)) else 1 else 0)) =
        ∑ b : Bool,
          (if y 0 = b then
            if b then Complex.exp (2 * π * Complex.I / (2 ^ n : ℂ)) else 1 else 0) *
          star (if x 0 = b then
            if b then Complex.exp (2 * π * Complex.I / (2 ^ n : ℂ)) else 1 else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0
    · simp
    · simp
    · simp
    · simp [hnorm]⟩

/-- Matrix entry evaluation of the single-qubit rotation gate `phaseR n`. -/
@[simp]
theorem phaseR_apply (n : ℕ) (y x : Fin 1 → Bool) :
    (phaseR n : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then Complex.exp (2 * π * Complex.I / (2 ^ n : ℂ)) else 1
      else 0 := by
  rfl

/-- `R_1 = diag(1, e^{πi}) = diag(1, -1)` coincides with the Pauli-`Z` gate. -/
theorem phaseR_one_eq_pauliZ : phaseR 1 = Gate.pauliZ := by
  apply Subtype.ext
  ext y x
  simp only [phaseR_apply, Gate.pauliZ_apply, pow_one]
  cases y 0 <;> cases x 0
  · simp
  · simp
  · simp
  · simp only [↓reduceIte]
    have hpi : 2 * (π : ℂ) * Complex.I / 2 = (π : ℂ) * Complex.I := by ring
    rw [hpi, Complex.exp_pi_mul_I]

/-- Applying `R_{n+1}` twice equals `R_n` (`main.tex:633`: replacing `R_2` by two `R_3` gates). -/
theorem phaseR_succ_mul_self (n : ℕ) : phaseR (n + 1) * phaseR (n + 1) = phaseR n := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, phaseR_apply]
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have hsum : (∑ z : Fin 1 → Bool,
      (if y 0 = z 0 then
        if z 0 then Complex.exp (2 * π * Complex.I / (2 ^ (n + 1) : ℂ)) else 1 else 0) *
      (if z 0 = x 0 then
        if x 0 then Complex.exp (2 * π * Complex.I / (2 ^ (n + 1) : ℂ)) else 1 else 0)) =
      ∑ b : Bool,
        (if y 0 = b then
          if b then Complex.exp (2 * π * Complex.I / (2 ^ (n + 1) : ℂ)) else 1 else 0) *
        (if b = x 0 then
          if x 0 then Complex.exp (2 * π * Complex.I / (2 ^ (n + 1) : ℂ)) else 1 else 0) :=
    Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_bool]
  cases y 0 <;> cases x 0
  · simp
  · simp
  · simp
  · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, add_zero, ← Complex.exp_add]
    congr 1
    rw [pow_succ]
    have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [h2]
    ring

/-- Counterexample to the index slip in the proof of Lemma 4 (`main.tex:632`), which writes
two `R_{n-1}` gates instead of two `R_{n+1}` gates: `(R_1)^2 = I ≠ R_2`. -/
theorem phaseR_one_sq_ne_phaseR_two : phaseR 1 * phaseR 1 ≠ phaseR 2 := by
  intro h
  have h11 := congrFun (congrFun (congrArg Subtype.val h) (fun _ ↦ true)) (fun _ ↦ true)
  have hsq : phaseR 1 * phaseR 1 = 1 := by
    apply Subtype.ext
    ext y x
    rw [phaseR_one_eq_pauliZ]
    simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply,
      Gate.pauliZ_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then if y 0 then (-1 : ℂ) else 1 else 0) *
        (if z 0 = x 0 then if z 0 then (-1 : ℂ) else 1 else 0)) =
        ∑ b : Bool,
          (if y 0 = b then if y 0 then (-1 : ℂ) else 1 else 0) *
          (if b = x 0 then if b then (-1 : ℂ) else 1 else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp
  rw [hsq] at h11
  simp only [Submonoid.coe_one, Matrix.one_apply_eq, phaseR_apply, ↓reduceIte] at h11
  have harg : 2 * (π : ℂ) * Complex.I / ((2 : ℂ) ^ 2) = ((π / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h11
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul] at h11
  have him := congrArg Complex.im h11
  simp at him

/-- The two-qubit controlled-`R_n` gate (`|0, b⟩ ↦ |0, b⟩`, `|1, b⟩ ↦ |1⟩ ⊗ R_n |b⟩`). -/
noncomputable def controlledRGate (n : ℕ) : Gate 2 :=
  Gate.controlled (phaseR n)

/-- Matrix entry evaluation of the controlled-`R_n` gate: diagonal with phase `e^{2πi/2^n}` on
`|1, 1⟩` and `1` on the other computational basis states. -/
@[simp]
theorem controlledRGate_apply (n : ℕ) (y x : Fin 2 → Bool) :
    (controlledRGate n : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then
        if x 0 && x 1 then Complex.exp (2 * π * Complex.I / (2 ^ n : ℂ)) else 1
      else 0 := by
  have hyx : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
  simp only [controlledRGate, Gate.controlled_apply, phaseR_apply, hyx]
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp

/-- Wire embedding placing a single-qubit gate on qubit `t : Fin m`. -/
def singleWireEmb {m : ℕ} (t : Fin m) : Fin 1 ↪ Fin m where
  toFun _ := t
  inj' a b _ := by fin_cases a; fin_cases b; rfl

/-- Evaluating `singleWireEmb t` at `0` returns `t`. -/
@[simp]
theorem singleWireEmb_apply {m : ℕ} (t : Fin m) (i : Fin 1) : singleWireEmb t i = t := by
  rfl

/-- Wire embedding placing a two-qubit gate on distinct qubits `(c, t)` (`c ≠ t`). -/
def pairWireEmb {m : ℕ} (c t : Fin m) (hne : c ≠ t) : Fin 2 ↪ Fin m where
  toFun i := if i = 0 then c else t
  inj' a b hab := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl

/-- Evaluating `pairWireEmb c t hne` at wire `0` returns the control qubit `c`. -/
@[simp]
theorem pairWireEmb_zero {m : ℕ} (c t : Fin m) (hne : c ≠ t) : pairWireEmb c t hne 0 = c := by
  rfl

/-- Evaluating `pairWireEmb c t hne` at wire `1` returns the target qubit `t`. -/
@[simp]
theorem pairWireEmb_one {m : ℕ} (c t : Fin m) (hne : c ≠ t) : pairWireEmb c t hne 1 = t := by
  rfl

/-- Concrete gates appearing in QFT-class circuits (`main.tex:204-245`): single-qubit Hadamard
gates and two-qubit controlled-`R_n` phase rotation gates on distinct qubits. -/
inductive QFTGate (m : ℕ) where
  /-- Single-qubit Hadamard gate acting on wire `target`. -/
  | hadamard (target : Fin m)
  /-- Two-qubit controlled-`R_{order}` gate with control `ctrl` and distinct target `target`. -/
  | controlledR (order : ℕ) (ctrl target : Fin m) (hne : ctrl ≠ target)
  deriving DecidableEq

/-- A QFT-class quantum circuit on `m` qubits is a sequence of `H` and controlled-`R_n` gates. -/
abbrev QFTCircuit (m : ℕ) := List (QFTGate m)

/-- Compile a `QFTGate m` into a `Cslib.Quantum.PlacedGate m`. -/
noncomputable def QFTGate.toPlacedGate {m : ℕ} : QFTGate m → PlacedGate m
  | .hadamard t => ⟨1, Gate.hadamard, singleWireEmb t⟩
  | .controlledR n c t hne => ⟨2, controlledRGate n, pairWireEmb c t hne⟩

/-- Compiling a Hadamard gate yields `Gate.hadamard` placed on wire `t`. -/
@[simp]
theorem QFTGate.toPlacedGate_hadamard {m : ℕ} (t : Fin m) :
    (QFTGate.hadamard t).toPlacedGate = ⟨1, Gate.hadamard, singleWireEmb t⟩ := by
  rfl

/-- Compiling a controlled-`R_n` gate yields `controlledRGate n` placed on wires `(c, t)`. -/
@[simp]
theorem QFTGate.toPlacedGate_controlledR {m : ℕ} (n : ℕ) (c t : Fin m) (hne : c ≠ t) :
    (QFTGate.controlledR n c t hne).toPlacedGate =
      ⟨2, controlledRGate n, pairWireEmb c t hne⟩ := by
  rfl

/-- Compile a `QFTCircuit m` into a `Cslib.Quantum.Circuit m`. -/
noncomputable def QFTCircuit.toCircuit {m : ℕ} (C : QFTCircuit m) : Circuit m :=
  C.map QFTGate.toPlacedGate

/-- Compiling the empty `QFTCircuit` yields the empty `Cslib.Quantum.Circuit`. -/
@[simp]
theorem QFTCircuit.toCircuit_nil {m : ℕ} :
    QFTCircuit.toCircuit ([] : QFTCircuit m) = [] := by
  rfl

/-- Compiling a cons `QFTCircuit` prepends the compiled `PlacedGate`. -/
@[simp]
theorem QFTCircuit.toCircuit_cons {m : ℕ} (g : QFTGate m) (C : QFTCircuit m) :
    QFTCircuit.toCircuit (g :: C) = g.toPlacedGate :: QFTCircuit.toCircuit C := by
  rfl

/-- Compiling concatenated `QFTCircuit`s concatenates their compiled `Cslib.Quantum.Circuit`s. -/
@[simp]
theorem QFTCircuit.toCircuit_append {m : ℕ} (C D : QFTCircuit m) :
    QFTCircuit.toCircuit (C ++ D) = QFTCircuit.toCircuit C ++ QFTCircuit.toCircuit D := by
  exact List.map_append

/-- Bit-reversal of an `m`-bit string: wire `i` is mapped to wire `m - 1 - i`. -/
def bitReverse {m : ℕ} (b : Fin m → Bool) : Fin m → Bool :=
  fun i ↦ b i.rev

/-- `bitReverse` is an involution. -/
@[simp]
theorem bitReverse_bitReverse {m : ℕ} (b : Fin m → Bool) :
    bitReverse (bitReverse b) = b := by
  funext i
  simp [bitReverse]

/-- Bit-reversal as a permutation of `Fin m → Bool`. -/
def bitRevPerm (m : ℕ) : Equiv.Perm (Fin m → Bool) where
  toFun := bitReverse
  invFun := bitReverse
  left_inv := bitReverse_bitReverse
  right_inv := bitReverse_bitReverse

/-- Applying `bitRevPerm m` reverses the bit string. -/
@[simp]
theorem bitRevPerm_apply {m : ℕ} (b : Fin m → Bool) : bitRevPerm m b = bitReverse b := by
  rfl

/-- The inverse of `bitRevPerm m` is `bitRevPerm m` itself. -/
@[simp]
theorem bitRevPerm_symm {m : ℕ} : (bitRevPerm m).symm = bitRevPerm m := by
  rfl

/-- Big-endian unsigned integer value of an `m`-bit string:
`∑ r : Fin m, (b r).toNat * 2 ^ (m - 1 - r)`. -/
def bitsToBigEndian {m : ℕ} (b : Fin m → Bool) : ℕ :=
  ∑ r : Fin m, (b r).toNat * 2 ^ (m - 1 - r.val)

/-- Sum expansion of `bitsToBigEndian`. -/
theorem bitsToBigEndian_eq_sum {m : ℕ} (b : Fin m → Bool) :
    bitsToBigEndian b = ∑ r : Fin m, (b r).toNat * 2 ^ (m - 1 - r.val) := by
  rfl

/-- Big-endian bijection `(Fin m → Bool) ≃ ZMod (2 ^ m)` obtained by composing bit-reversal with
`Cslib.BitString.equivFin m` and `ZMod.finEquiv (2 ^ m)`. -/
def bigEndianEquivZMod (m : ℕ) : (Fin m → Bool) ≃ ZMod (2 ^ m) :=
  (bitRevPerm m).trans ((Cslib.BitString.equivFin m).trans (ZMod.finEquiv (2 ^ m)).toEquiv)

/-- The canonical `ZMod (2 ^ m)` representative of `bigEndianEquivZMod m b` equals
`bitsToBigEndian b`. -/
theorem bigEndianEquivZMod_val {m : ℕ} (b : Fin m → Bool) :
    (bigEndianEquivZMod m b).val = bitsToBigEndian b := by
  have h1 : (bigEndianEquivZMod m b).val = (Cslib.BitString.equivFin m (bitReverse b) : ℕ) := by
    simp only [bigEndianEquivZMod, Equiv.trans_apply, bitRevPerm_apply, RingEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe, ZMod.val_finEquiv]
  rw [h1, Cslib.BitString.val_equivFin_eq_sum, bitsToBigEndian]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  rw [bitReverse]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 2
  omega

/-- The canonical `ZMod (2 ^ m)` representative of `bigEndianEquivZMod m (bitReverse y)` is the
little-endian value `∑ i : Fin m, (y i).toNat * 2 ^ i.val`. -/
theorem bigEndianEquivZMod_bitReverse_val {m : ℕ} (y : Fin m → Bool) :
    (bigEndianEquivZMod m (bitReverse y)).val = ∑ i : Fin m, (y i).toNat * 2 ^ i.val := by
  have h1 : (bigEndianEquivZMod m (bitReverse y)).val = (Cslib.BitString.equivFin m y : ℕ) := by
    simp only [bigEndianEquivZMod, Equiv.trans_apply, bitRevPerm_apply, bitReverse_bitReverse,
      RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ZMod.val_finEquiv]
  rw [h1, Cslib.BitString.val_equivFin_eq_sum]

/-- The `m`-qubit Quantum Fourier Transform unitary matrix on `Fin m → Bool`, transported from
`Cslib.Quantum.qft (2 ^ m)` along `bigEndianEquivZMod m`. -/
noncomputable def qftUnitaryMatrix (m : ℕ) : unitaryGroup (Fin m → Bool) ℂ :=
  ⟨(qft (2 ^ m) : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℂ).submatrix
      (bigEndianEquivZMod m) (bigEndianEquivZMod m),
    Matrix.submatrix_equiv_mem_unitary.mpr (qft (2 ^ m)).2⟩

/-- The `m`-qubit Quantum Fourier Transform unitary operator on `Qubits m`
(`main.tex:189-200`). -/
noncomputable def qftUnitary (m : ℕ) : Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  unitaryEquiv (qftUnitaryMatrix m)

/-- The bit-reversed `m`-qubit QFT unitary matrix (corresponding to the standard QFT circuit
without final SWAP gates, `main.tex:238-245` and `main.tex:405-424`). -/
noncomputable def qftUnitaryRevMatrix (m : ℕ) : unitaryGroup (Fin m → Bool) ℂ :=
  ⟨(qft (2 ^ m) : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℂ).submatrix
      (fun y ↦ bigEndianEquivZMod m (bitReverse y)) (bigEndianEquivZMod m), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    have hqft := Matrix.mem_unitaryGroup_iff.mp (qft (2 ^ m)).2
    have h := congrFun (congrFun hqft (bigEndianEquivZMod m (bitReverse y)))
      (bigEndianEquivZMod m (bitReverse x))
    rw [Matrix.mul_apply, Matrix.one_apply] at h ⊢
    simp only [Matrix.star_apply] at h
    simp only [Matrix.star_apply, Matrix.submatrix_apply]
    have hsum : (∑ z : Fin m → Bool,
        (qft (2 ^ m) : Matrix _ _ ℂ) (bigEndianEquivZMod m (bitReverse y))
          (bigEndianEquivZMod m z) *
        star ((qft (2 ^ m) : Matrix _ _ ℂ) (bigEndianEquivZMod m (bitReverse x))
          (bigEndianEquivZMod m z))) =
        ∑ w : ZMod (2 ^ m),
          (qft (2 ^ m) : Matrix _ _ ℂ) (bigEndianEquivZMod m (bitReverse y)) w *
          star ((qft (2 ^ m) : Matrix _ _ ℂ) (bigEndianEquivZMod m (bitReverse x)) w) :=
      Fintype.sum_equiv (bigEndianEquivZMod m) _ _ fun _ ↦ rfl
    rw [hsum, h]
    have hinj : (bigEndianEquivZMod m (bitReverse y) = bigEndianEquivZMod m (bitReverse x)) ↔
        y = x := by
      rw [Equiv.apply_eq_iff_eq]
      exact ⟨fun hxy ↦ by rw [← bitReverse_bitReverse y, ← bitReverse_bitReverse x, hxy],
        fun hxy ↦ congrArg bitReverse hxy⟩
    exact if_congr hinj rfl rfl⟩

/-- The bit-reversed `m`-qubit Quantum Fourier Transform unitary operator on `Qubits m`
(`main.tex:238-245`, `main.tex:405-424`). -/
noncomputable def qftUnitaryRev (m : ℕ) : Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  unitaryEquiv (qftUnitaryRevMatrix m)

/-- Bit-reversal linear isometry on `Qubits m` (`|y⟩ ↦ |bitReverse y⟩`). -/
noncomputable def bitRevEquiv (m : ℕ) : Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  unitaryEquiv (Gate.ofPerm (bitRevPerm m))

/-- `qftUnitaryRev m` equals `bitRevEquiv m` composed after `qftUnitary m`, i.e., `qftUnitary m`
up to final output wire reversal. -/
theorem qftUnitaryRev_eq_bitRev_comp_qftUnitary (m : ℕ) (ψ : Qubits m) :
    qftUnitaryRev m ψ = bitRevEquiv m (qftUnitary m ψ) := by
  ext y
  simp only [qftUnitaryRev, bitRevEquiv, qftUnitary, unitaryEquiv_apply, mulVec, dotProduct]
  have hrow : ∀ z : Fin m → Bool,
      (Gate.ofPerm (bitRevPerm m) : Matrix _ _ ℂ) y z =
        if z = bitReverse y then 1 else 0 := by
    intro z
    rw [Gate.ofPerm_apply, bitRevPerm_apply]
    exact if_congr ⟨fun h ↦ by rw [h, bitReverse_bitReverse],
      fun h ↦ by rw [h, bitReverse_bitReverse]⟩ rfl rfl
  simp only [hrow, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  rfl

/-- Exact amplitude formula of `qftUnitaryRev m` on a computational basis state `|b⟩`:
`⟨y | QFT_rev | b⟩ = exp (2πi · bigEndian(b) · littleEndian(y) / 2^m) / √(2^m)`. -/
theorem qftUnitaryRev_ket_apply (m : ℕ) (b y : Fin m → Bool) :
    (qftUnitaryRev m (ket b)).ofLp y =
      Complex.exp (2 * π * Complex.I *
        ((bitsToBigEndian b : ℕ) : ℂ) *
        ((∑ i : Fin m, (y i).toNat * 2 ^ i.val : ℕ) : ℂ) / (2 ^ m : ℂ)) /
        (Real.sqrt (2 ^ m) : ℂ) := by
  have h1 : (qftUnitaryRev m (ket b)).ofLp y =
      (qft (2 ^ m) : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℂ)
        (bigEndianEquivZMod m (bitReverse y)) (bigEndianEquivZMod m b) := by
    simp [qftUnitaryRev, qftUnitaryRevMatrix, mulVec, dotProduct, ket_apply]
  rw [h1, qft_apply_eq_exp, bigEndianEquivZMod_bitReverse_val, bigEndianEquivZMod_val]
  push_cast
  congr 2
  ring

/-- **Basis-vector verification sufficiency (`main.tex:306-309`, First Key Idea)**:
if two linear isometries on `Qubits m` agree on all computational basis states `ket b`, then they
agree on every quantum state `ψ : Qubits m`. -/
theorem eval_eq_of_eq_on_ket {m : ℕ} (U V : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (h : ∀ b : Fin m → Bool, U (ket b) = V (ket b)) :
    U = V := by
  apply LinearIsometryEquiv.ext
  intro ψ
  rw [← sum_smul_ket ψ, map_sum, map_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, map_smul, h b]

end Papers.arxiv_2301_00737
