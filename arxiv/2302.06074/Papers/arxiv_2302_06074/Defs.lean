module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Wu Lvzhou Li, "Asymptotically optimal
   synthesis of reversible circuits", arXiv:2302.06074v3, https://arxiv.org/abs/2302.06074, DOI:
   https://doi.org/10.1016/j.ic.2024.105235. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Elementary Gate Libraries, and Basic Lemmas (`arXiv:2302.06074v3`)

This module formalizes the foundational definitions and Section 2 preliminaries of
Xian Wu and Lvzhou Li, *Asymptotically Optimal Synthesis of Reversible Circuits*
(`arXiv:2302.06074v3`), building directly on the quantum circuit infrastructure in
`CslibFrontier.Computability.Circuit.Quantum.Basic` and `PhaseGates`.

## Main definitions

* `Papers.arxiv_2302_06074.gatePhase`, `gateS`, `gateV`, `gateRx`, `gateRy`, `gateRz`:
  single-qubit phase, `2^i`-th root of NOT (`(gateV i) ^ (2^i) = Gate.not`), and Pauli
  rotation gates.
* `Papers.arxiv_2302_06074.mainGateLibrary`: the `O(n)`-size elementary gate library from
  Remark 1.
* `Papers.arxiv_2302_06074.sec4GateLibrary`: the comparison gate library from Section 4
  (`NOT`, `CNOT`, `H`, `controlled-V`, and `R_a(θ)` for `θ ∈ [0, 2π]`).
* `Papers.arxiv_2302_06074.ComputesPerm`, `ComputesPermUpToPhase`: exact and global-phase
  realization of an `n`-bit reversible function by an `n`-wire circuit without ancillas.
* `Papers.arxiv_2302_06074.changedSet`: the support `S_P = {i | P |i⟩ ≠ |i⟩}`
  (Definition 1).
* `Papers.arxiv_2302_06074.IsLinearReversible`, `bitVecEquiv`: linear reversible functions
  (Definition 2) and their correspondence with invertible matrices over `ZMod 2`.
* `Papers.arxiv_2302_06074.mcnotPerm`, `generalMcnotPerm`: `C^m NOT` and general `C^m NOT`
  (MCT) permutations (Definitions 3 and 4).
* `Papers.arxiv_2302_06074.invCircuit`: circuit inversion by gate reversal and conjugation.

## Main results

* `Papers.arxiv_2302_06074.gateV_pow_two_pow`: `(gateV i) ^ (2 ^ i) = Gate.not`.
* `Papers.arxiv_2302_06074.isLinearReversible_iff_exists_gl`: equivalence between linear
  reversible functions and invertible matrices over `ZMod 2`.
* `Papers.arxiv_2302_06074.fix_zero_with_not_gates`: Lemma 2, mapping
  `P |0⟩` back to `|0⟩` using at most `n` `NOT` gates.
-/

public section

namespace Papers.arxiv_2302_06074

open Cslib.Quantum Matrix

/-! ### Single-qubit gates (`gatePhase`, `S`, `V_i`, `R_x`, `R_y`, `R_z`) -/

private lemma fin1_eq_iff (y x : Fin 1 → Bool) : y = x ↔ y 0 = x 0 :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩

private lemma sum_fin1_bool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ true) + f (fun _ ↦ false) := by
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Fintype.sum_equiv e (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]

private lemma exp_I_mul_conj_self (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h0 : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h0, Complex.exp_zero]

private lemma exp_I_mul_div_two_conj_self (θ : ℝ) :
    Complex.exp (Complex.I * ((θ : ℂ) / 2)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((θ : ℂ) / 2))) = 1 := by
  simpa [Complex.ofReal_div] using exp_I_mul_conj_self (θ / 2)

private lemma exp_neg_I_mul_div_two_conj_self (θ : ℝ) :
    Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) *
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))) = 1 := by
  have h := exp_I_mul_conj_self (-(θ / 2))
  have heq : Complex.I * ((-(θ / 2) : ℝ) : ℂ) = -(Complex.I * ((θ : ℂ) / 2)) := by
    push_cast; ring
  rwa [heq] at h

/-- The single-qubit diagonal phase gate `diag(1, e^{i θ})`. -/
@[nolint defsWithUnderscore]
noncomputable def gatePhase (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool, if_congr (fin1_eq_iff y x) rfl rfl]
    simp only [Matrix.star_apply, Matrix.of_apply, Complex.star_def]
    cases y 0 <;> cases x 0 <;> simp [exp_I_mul_conj_self]⟩

/-- Entrywise evaluation of `gatePhase θ`. -/
theorem gatePhase_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gatePhase θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0 := by
  rfl

/-- `gatePhase 0` is the identity gate. -/
theorem gatePhase_zero : gatePhase 0 = 1 := by
  apply Subtype.ext
  ext y x
  rw [gatePhase_apply, Submonoid.coe_one, Matrix.one_apply, if_congr (fin1_eq_iff y x) rfl rfl]
  cases x 0 <;> simp

/-- Composition of diagonal phase gates adds their angles. -/
theorem gatePhase_mul (θ φ : ℝ) : gatePhase θ * gatePhase φ = gatePhase (θ + φ) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool]
  simp only [gatePhase_apply]
  cases y 0 <;> cases x 0 <;> simp [← Complex.exp_add, mul_add]

/-- Integer powers of `gatePhase θ`. -/
theorem gatePhase_pow (θ : ℝ) (k : ℕ) : gatePhase θ ^ k = gatePhase (k * θ) := by
  induction k with
  | zero => simp [gatePhase_zero]
  | succ k ih =>
    rw [pow_succ, ih, gatePhase_mul]
    congr 1
    push_cast
    ring

/-- The inverse of `gatePhase θ` is `gatePhase (-θ)`. -/
theorem gatePhase_inv (θ : ℝ) : (gatePhase θ)⁻¹ = gatePhase (-θ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [gatePhase_mul, add_neg_cancel, gatePhase_zero]

/-- `gatePhase π` is the Pauli-`Z` gate `Gate.pauliZ`. -/
theorem gatePhase_pi : gatePhase Real.pi = Gate.pauliZ := by
  apply Subtype.ext
  ext y x
  rw [gatePhase_apply, Gate.pauliZ_apply]
  by_cases h : y 0 = x 0
  · simp only [h, ↓reduceIte]
    cases x 0
    · simp
    · simp [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  · simp [h]

/-- `gatePhase (π / 4)` coincides with `Gate.phaseT`. -/
theorem gatePhase_pi_div_four : gatePhase (Real.pi / 4) = Gate.phaseT := by
  apply Subtype.ext
  ext y x
  rw [gatePhase_apply, Gate.phaseT_apply]
  simp

/-- The single-qubit `S` (`π / 2` phase) gate `diag(1, i)`. -/
@[nolint defsWithUnderscore]
noncomputable def gateS : Gate 1 :=
  gatePhase (Real.pi / 2)

/-- `gateS` equals `gatePhase (π / 2)`. -/
theorem gateS_eq_gatePhase : gateS = gatePhase (Real.pi / 2) := by
  rfl

/-- Conjugating `Gate.pauliZ` by `Gate.hadamard` produces `Gate.not`. -/
theorem hadamard_mul_pauliZ_mul_hadamard :
    Gate.hadamard * Gate.pauliZ * Gate.hadamard = Gate.not := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, Gate.hadamard_apply,
    Gate.pauliZ_apply, Gate.not_apply]
  rw [if_congr (fin1_eq_iff y (fun _ ↦ !x 0)) rfl rfl]
  cases y 0 <;> cases x 0
  · simp
  · simp only [Bool.and_true, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_inv, one_mul,
      mul_neg, mul_one, Bool.and_self, mul_zero, add_zero, neg_mul, neg_neg, Bool.true_eq_false,
      zero_add, Bool.not_true]
    calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        = 1 / 2 + 1 / 2 := by rw [h2]
      _ = 1 := by norm_num
  · simp only [Bool.and_self, ↓reduceIte, Complex.ofReal_inv, neg_mul, one_mul, mul_neg, mul_one,
      neg_neg, Bool.and_false, Bool.false_eq_true, mul_zero, add_zero, Bool.true_eq_false,
      zero_add, Bool.not_false]
    calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        = 1 / 2 + 1 / 2 := by rw [h2]
      _ = 1 := by norm_num
  · simp

/-- The `2^i`-th root of NOT gate `V_i = H · diag(1, e^{i π / 2^i}) · H`, satisfying
`(gateV i) ^ (2 ^ i) = Gate.not` (Remark 1, `main.tex:95`). -/
@[nolint defsWithUnderscore]
noncomputable def gateV (i : ℕ) : Gate 1 :=
  Gate.hadamard * gatePhase (Real.pi / (2 : ℝ) ^ i) * Gate.hadamard

/-- Explicit factorization of `gateV i`. -/
theorem gateV_eq (i : ℕ) :
    gateV i = Gate.hadamard * gatePhase (Real.pi / (2 : ℝ) ^ i) * Gate.hadamard := by
  rfl

/-- `gateV 0` is the `NOT` gate. -/
theorem gateV_zero : gateV 0 = Gate.not := by
  simp only [gateV, pow_zero, div_one, gatePhase_pi, hadamard_mul_pauliZ_mul_hadamard]

/-- Squaring `gateV (i + 1)` yields `gateV i`. -/
theorem gateV_succ_sq (i : ℕ) : gateV (i + 1) * gateV (i + 1) = gateV i := by
  have hmul :
      gateV (i + 1) * gateV (i + 1) =
        Gate.hadamard *
          (gatePhase (Real.pi / (2 : ℝ) ^ (i + 1)) * gatePhase (Real.pi / (2 : ℝ) ^ (i + 1))) *
          Gate.hadamard := by
    simp only [gateV, mul_assoc]
    have hH : Gate.hadamard * (Gate.hadamard *
        (gatePhase (Real.pi / (2 : ℝ) ^ (i + 1)) * Gate.hadamard)) =
        gatePhase (Real.pi / (2 : ℝ) ^ (i + 1)) * Gate.hadamard := by
      rw [← mul_assoc, Gate.hadamard_mul_self, one_mul]
    rw [hH]
  rw [hmul, gatePhase_mul]
  have hang : Real.pi / (2 : ℝ) ^ (i + 1) + Real.pi / (2 : ℝ) ^ (i + 1) =
      Real.pi / (2 : ℝ) ^ i := by
    rw [pow_succ]
    have hne : (2 : ℝ) ^ i ≠ 0 := by positivity
    field_simp
    ring
  rw [hang, gateV]

/-- `gateV i` raised to the `2 ^ i`-th power equals `Gate.not` (Remark 1, `main.tex:95`). -/
theorem gateV_pow_two_pow (i : ℕ) : gateV i ^ (2 ^ i) = Gate.not := by
  induction i with
  | zero => simp [gateV_zero]
  | succ i ih =>
    rw [pow_succ, mul_comm, pow_mul, pow_two, gateV_succ_sq, ih]

/-- Powers of `gateV i` via Hadamard conjugation. -/
theorem gateV_pow (i k : ℕ) :
    gateV i ^ k = Gate.hadamard * gatePhase (k * (Real.pi / (2 : ℝ) ^ i)) * Gate.hadamard := by
  induction k with
  | zero =>
    simp [gatePhase_zero, Gate.hadamard_mul_self]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [gateV, mul_assoc]
    have hH : Gate.hadamard * (Gate.hadamard *
        (gatePhase (Real.pi / (2 : ℝ) ^ i) * Gate.hadamard)) =
        gatePhase (Real.pi / (2 : ℝ) ^ i) * Gate.hadamard := by
      rw [← mul_assoc, Gate.hadamard_mul_self, one_mul]
    rw [hH, ← mul_assoc (gatePhase _), gatePhase_mul]
    have hang : (k : ℝ) * (Real.pi / (2 : ℝ) ^ i) + Real.pi / (2 : ℝ) ^ i =
        ((k + 1 : ℕ) : ℝ) * (Real.pi / (2 : ℝ) ^ i) := by
      push_cast
      ring
    rw [hang]

/-- The inverse of `gateV i` is `H · diag(1, e^{-i π / 2^i}) · H`. -/
theorem gateV_inv (i : ℕ) :
    (gateV i)⁻¹ = Gate.hadamard * gatePhase (-(Real.pi / (2 : ℝ) ^ i)) * Gate.hadamard := by
  apply inv_eq_of_mul_eq_one_right
  simp only [gateV, mul_assoc]
  have hH : Gate.hadamard * (Gate.hadamard *
      (gatePhase (-(Real.pi / (2 : ℝ) ^ i)) * Gate.hadamard)) =
      gatePhase (-(Real.pi / (2 : ℝ) ^ i)) * Gate.hadamard := by
    rw [← mul_assoc, Gate.hadamard_mul_self, one_mul]
  rw [hH, ← mul_assoc (gatePhase _), gatePhase_mul, add_neg_cancel, gatePhase_zero, one_mul,
    Gate.hadamard_mul_self]

/-- Multiplying two classical permutation gates multiplies their permutations. -/
theorem ofPerm_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k → Bool)) :
    Gate.ofPerm σ * Gate.ofPerm τ = Gate.ofPerm (σ * τ) := by
  apply Subtype.ext
  change σ⁻¹.permMatrix ℂ * τ⁻¹.permMatrix ℂ = (σ * τ)⁻¹.permMatrix ℂ
  rw [← permMatrix_mul, _root_.mul_inv_rev]

/-- `Gate.ofPerm 1 = 1`. -/
theorem ofPerm_one (k : ℕ) : Gate.ofPerm (1 : Equiv.Perm (Fin k → Bool)) = 1 := by
  apply Subtype.ext
  change (1 : Equiv.Perm (Fin k → Bool))⁻¹.permMatrix ℂ = 1
  simp

/-- Any gate built from an involution is self-inverse. -/
theorem ofInvolutive_mul_self {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) :
    Gate.ofInvolutive f hf * Gate.ofInvolutive f hf = 1 := by
  rw [Gate.ofInvolutive, ofPerm_mul]
  have hsq : hf.toPerm f * hf.toPerm f = 1 := by
    ext x i
    exact congrFun (hf x) i
  rw [hsq, ofPerm_one]

/-- `Gate.not` is self-inverse (`Gate.not * Gate.not = 1`). -/
theorem not_mul_self : Gate.not * Gate.not = 1 :=
  ofInvolutive_mul_self _ _

/-- `(Gate.not)⁻¹ = Gate.not`. -/
theorem not_inv : Gate.not⁻¹ = Gate.not :=
  inv_eq_of_mul_eq_one_right not_mul_self

/-- `Gate.cnot` is self-inverse (`Gate.cnot * Gate.cnot = 1`). -/
theorem cnot_mul_self : Gate.cnot * Gate.cnot = 1 :=
  ofInvolutive_mul_self _ _

/-- `(Gate.cnot)⁻¹ = Gate.cnot`. -/
theorem cnot_inv : Gate.cnot⁻¹ = Gate.cnot :=
  inv_eq_of_mul_eq_one_right cnot_mul_self

/-- For `i = 1`, `(gateV 1) ^ 3 = (gateV 1)⁻¹` since `(gateV 1) ^ 4 = 1`. -/
theorem gateV_one_pow_three : gateV 1 ^ 3 = (gateV 1)⁻¹ := by
  have h4 : gateV 1 ^ 4 = 1 := by
    have h2 : gateV 1 ^ 2 = Gate.not := gateV_pow_two_pow 1
    calc gateV 1 ^ 4 = gateV 1 ^ (2 + 2) := rfl
      _ = gateV 1 ^ 2 * gateV 1 ^ 2 := pow_add (gateV 1) 2 2
      _ = Gate.not * Gate.not := by rw [h2]
      _ = 1 := not_mul_self
  apply eq_inv_of_mul_eq_one_left
  calc gateV 1 ^ 3 * gateV 1 = gateV 1 ^ 4 := (pow_succ (gateV 1) 3).symm
    _ = 1 := h4

/-- Explicit matrix entries of `gateV 1`: `((i + 1) / 2) * [[1, -i], [-i, 1]]`
(Section 4, `main.tex:656-659`). -/
theorem gateV_one_apply (y x : Fin 1 → Bool) :
    (gateV 1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      ((Complex.I + 1) / 2) * (if y 0 = x 0 then 1 else -Complex.I) := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hexp : Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ 1 : ℝ) : ℂ)) = Complex.I := by
    have harg : Complex.I * ((Real.pi / (2 : ℝ) ^ 1 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  simp only [gateV, Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, Gate.hadamard_apply,
    gatePhase_apply, hexp]
  cases hy : y 0 <;> cases hx : x 0
  · simp only [Bool.and_true, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_inv, one_mul,
      Bool.and_self, mul_zero, add_zero, Bool.and_false, Bool.true_eq_false, mul_one, zero_add]
    calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * Complex.I * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * (Complex.I + 1) := by ring
      _ = (1 / 2) * (Complex.I + 1) := by rw [h2]
      _ = (Complex.I + 1) / 2 := by ring
  · simp only [Bool.and_true, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_inv, one_mul,
      Bool.and_self, mul_zero, add_zero, neg_mul, mul_neg, Bool.true_eq_false, mul_one, zero_add]
    calc -((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * Complex.I * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) +
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * (1 - Complex.I) := by ring
      _ = (1 / 2) * (1 - Complex.I) := by rw [h2]
      _ = -((Complex.I + 1) / 2 * Complex.I) := by
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (1 / 2 : ℂ) * hI
  · simp only [Bool.and_self, ↓reduceIte, Complex.ofReal_inv, neg_mul, one_mul, Bool.and_false,
      Bool.false_eq_true, mul_zero, add_zero, Bool.true_eq_false, mul_one, zero_add, mul_neg]
    calc -((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * Complex.I * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) +
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * (1 - Complex.I) := by ring
      _ = (1 / 2) * (1 - Complex.I) := by rw [h2]
      _ = -((Complex.I + 1) / 2 * Complex.I) := by
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (1 / 2 : ℂ) * hI
  · simp only [Bool.and_self, ↓reduceIte, Complex.ofReal_inv, neg_mul, one_mul, Bool.and_false,
      Bool.false_eq_true, mul_zero, add_zero, mul_neg, neg_neg, Bool.true_eq_false, mul_one,
      zero_add, Bool.and_true]
    calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * Complex.I * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * (Complex.I + 1) := by ring
      _ = (1 / 2) * (Complex.I + 1) := by rw [h2]
      _ = (Complex.I + 1) / 2 := by ring

/-- Single-qubit Pauli-`Z` rotation `R_z(θ) = diag(e^{-i θ / 2}, e^{i θ / 2})`. -/
@[nolint defsWithUnderscore]
noncomputable def gateRz (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * ((θ : ℂ) / 2))
        else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool, if_congr (fin1_eq_iff y x) rfl rfl]
    simp only [Matrix.star_apply, Matrix.of_apply, Complex.star_def]
    cases y 0 <;> cases x 0
    · simp [exp_neg_I_mul_div_two_conj_self]
    · simp
    · simp
    · simp [exp_I_mul_div_two_conj_self]⟩

/-- Entrywise evaluation of `gateRz θ`. -/
theorem gateRz_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRz θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * ((θ : ℂ) / 2))
        else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
      else 0 := by
  rfl

/-- `gateRz (2π - θ)` equals `-gateRz (-θ)` (global phase `-1`). -/
theorem gateRz_two_pi_sub (θ : ℝ) :
    (gateRz (2 * Real.pi - θ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (-1 : ℂ) • (gateRz (-θ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  simp only [gateRz_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : y 0 = x 0
  · simp only [h, ↓reduceIte]
    cases x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have harg : -(Complex.I * (((2 * Real.pi - θ : ℝ) : ℂ) / 2)) =
          -((Real.pi : ℂ) * Complex.I) + -(Complex.I * (((-θ : ℝ) : ℂ) / 2)) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    · simp only [↓reduceIte]
      have harg : Complex.I * (((2 * Real.pi - θ : ℝ) : ℂ) / 2) =
          (Real.pi : ℂ) * Complex.I + Complex.I * (((-θ : ℝ) : ℂ) / 2) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
  · simp [h]

/-- Single-qubit Pauli-`X` rotation `R_x(θ) = H · R_z(θ) · H`. -/
@[nolint defsWithUnderscore]
noncomputable def gateRx (θ : ℝ) : Gate 1 :=
  Gate.hadamard * gateRz θ * Gate.hadamard

/-- Explicit factorization of `gateRx θ`. -/
theorem gateRx_eq (θ : ℝ) : gateRx θ = Gate.hadamard * gateRz θ * Gate.hadamard := by
  rfl

/-- Single-qubit Pauli-`Y` rotation `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
@[nolint defsWithUnderscore]
noncomputable def gateRy (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then ((Real.cos (θ / 2) : ℝ) : ℂ)
      else if y 0 then ((Real.sin (θ / 2) : ℝ) : ℂ) else -((Real.sin (θ / 2) : ℝ) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool, if_congr (fin1_eq_iff y x) rfl rfl]
    simp only [Matrix.star_apply, Matrix.of_apply, Complex.star_def]
    have hcs : (((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    have hcc : (starRingEnd ℂ) ((Real.cos (θ / 2) : ℝ) : ℂ) = ((Real.cos (θ / 2) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have hss : (starRingEnd ℂ) ((Real.sin (θ / 2) : ℝ) : ℂ) = ((Real.sin (θ / 2) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    cases y 0 <;> cases x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, map_neg, hcc, hss]
      linear_combination hcs
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, hcc, hss]
      ring
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, map_neg, hcc, hss]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte, hcc, hss]
      linear_combination hcs⟩

/-- Entrywise evaluation of `gateRy θ`. -/
theorem gateRy_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRy θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then ((Real.cos (θ / 2) : ℝ) : ℂ)
      else if y 0 then ((Real.sin (θ / 2) : ℝ) : ℂ) else -((Real.sin (θ / 2) : ℝ) : ℂ) := by
  rfl

/-! ### Elementary gate libraries (Remark 1 and Section 4) -/

/-- The angle set `{π} ∪ {± π / 2^k | 1 ≤ k ≤ n - 3}` for `controlled-R_x(θ)` in Remark 1
(`main.tex:95`). -/
@[nolint defsWithUnderscore]
noncomputable def mainRxAngles (n : ℕ) : Set ℝ :=
  {Real.pi} ∪ {θ | ∃ k, 1 ≤ k ∧ k ≤ n - 3 ∧ (θ = Real.pi / (2 : ℝ) ^ k ∨
    θ = -(Real.pi / (2 : ℝ) ^ k))}

/-- The elementary gate library of Remark 1 (`main.tex:94-99`):
`{NOT, S, T, H, CNOT, controlled-R_x(θ), controlled-V_i, controlled-V_i†}` with
`i ∈ {1, ..., n - 2}` and `θ ∈ mainRxAngles n`. -/
@[nolint defsWithUnderscore]
noncomputable def mainGateLibrary (n : ℕ) : Set (Σ k, Gate k) :=
  {⟨1, Gate.not⟩, ⟨1, gateS⟩, ⟨1, Gate.phaseT⟩, ⟨1, Gate.hadamard⟩, ⟨2, Gate.cnot⟩} ∪
  {g | ∃ θ ∈ mainRxAngles n, g = ⟨2, Gate.controlled (gateRx θ)⟩} ∪
  {g | ∃ i, 1 ≤ i ∧ i ≤ n - 2 ∧
    (g = ⟨2, Gate.controlled (gateV i)⟩ ∨ g = ⟨2, Gate.controlled (gateV i)⁻¹⟩)}

/-- The comparison gate library of Section 4 (`main.tex:656-659`):
`{NOT, CNOT, H, controlled-V_1}` together with single-qubit rotations `R_a(θ)` for
`a ∈ {x, y, z}` and `θ ∈ [0, 2π]`. -/
@[nolint defsWithUnderscore]
noncomputable def sec4GateLibrary : Set (Σ k, Gate k) :=
  {⟨1, Gate.not⟩, ⟨1, Gate.hadamard⟩, ⟨2, Gate.cnot⟩, ⟨2, Gate.controlled (gateV 1)⟩} ∪
  {g | ∃ θ, 0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧
    (g = ⟨1, gateRx θ⟩ ∨ g = ⟨1, gateRy θ⟩ ∨ g = ⟨1, gateRz θ⟩)}

/-- Membership characterization for `mainGateLibrary n`. -/
theorem mem_mainGateLibrary_iff (n : ℕ) (g : Σ k, Gate k) :
    g ∈ mainGateLibrary n ↔
      g = ⟨1, Gate.not⟩ ∨ g = ⟨1, gateS⟩ ∨ g = ⟨1, Gate.phaseT⟩ ∨ g = ⟨1, Gate.hadamard⟩ ∨
      g = ⟨2, Gate.cnot⟩ ∨
      g = ⟨2, Gate.controlled (gateRx Real.pi)⟩ ∨
      (∃ k, 1 ≤ k ∧ k ≤ n - 3 ∧
        (g = ⟨2, Gate.controlled (gateRx (Real.pi / (2 : ℝ) ^ k))⟩ ∨
         g = ⟨2, Gate.controlled (gateRx (-(Real.pi / (2 : ℝ) ^ k)))⟩)) ∨
      (∃ i, 1 ≤ i ∧ i ≤ n - 2 ∧
        (g = ⟨2, Gate.controlled (gateV i)⟩ ∨ g = ⟨2, Gate.controlled (gateV i)⁻¹⟩)) := by
  simp only [mainGateLibrary, mainRxAngles, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (((rfl | rfl | rfl | rfl | rfl) | ⟨θ, rfl | ⟨k, hk1, hk2, rfl | rfl⟩, rfl⟩) |
        ⟨i, hi1, hi2, h⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk1, hk2, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk1, hk2, Or.inr rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi1, hi2, h⟩))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | ⟨k, hk1, hk2, rfl | rfl⟩ | ⟨i, hi1, hi2, h⟩)
    · left; left; left; rfl
    · left; left; right; left; rfl
    · left; left; right; right; left; rfl
    · left; left; right; right; right; left; rfl
    · left; left; right; right; right; right; rfl
    · left; right; exact ⟨Real.pi, Or.inl rfl, rfl⟩
    · left; right; exact ⟨Real.pi / (2 : ℝ) ^ k, Or.inr ⟨k, hk1, hk2, Or.inl rfl⟩, rfl⟩
    · left; right; exact ⟨-(Real.pi / (2 : ℝ) ^ k), Or.inr ⟨k, hk1, hk2, Or.inr rfl⟩, rfl⟩
    · right; exact ⟨i, hi1, hi2, h⟩

/-- Membership characterization for `sec4GateLibrary`. -/
theorem mem_sec4GateLibrary_iff (g : Σ k, Gate k) :
    g ∈ sec4GateLibrary ↔
      g = ⟨1, Gate.not⟩ ∨ g = ⟨1, Gate.hadamard⟩ ∨ g = ⟨2, Gate.cnot⟩ ∨
      g = ⟨2, Gate.controlled (gateV 1)⟩ ∨
      (∃ θ, 0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧
        (g = ⟨1, gateRx θ⟩ ∨ g = ⟨1, gateRy θ⟩ ∨ g = ⟨1, gateRz θ⟩)) := by
  simp only [sec4GateLibrary, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, or_assoc]

/-- `Gate.not` belongs to `mainGateLibrary n`. -/
theorem not_mem_mainGateLibrary (n : ℕ) :
    (⟨1, Gate.not⟩ : Σ k, Gate k) ∈ mainGateLibrary n := by
  left; left; simp

/-- `Gate.cnot` belongs to `mainGateLibrary n`. -/
theorem cnot_mem_mainGateLibrary (n : ℕ) :
    (⟨2, Gate.cnot⟩ : Σ k, Gate k) ∈ mainGateLibrary n := by
  left; left; simp

/-- `Gate.controlled (gateV i)` belongs to `mainGateLibrary n` for `1 ≤ i ≤ n - 2`. -/
theorem controlled_gateV_mem_mainGateLibrary {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n - 2) :
    (⟨2, Gate.controlled (gateV i)⟩ : Σ k, Gate k) ∈ mainGateLibrary n :=
  Or.inr ⟨i, hi1, hi2, Or.inl rfl⟩

/-- `Gate.controlled (gateV i)⁻¹` belongs to `mainGateLibrary n` for `1 ≤ i ≤ n - 2`. -/
theorem controlled_gateV_inv_mem_mainGateLibrary {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n - 2) :
    (⟨2, Gate.controlled (gateV i)⁻¹⟩ : Σ k, Gate k) ∈ mainGateLibrary n :=
  Or.inr ⟨i, hi1, hi2, Or.inr rfl⟩

/-- `Gate.not` belongs to `sec4GateLibrary`. -/
theorem not_mem_sec4GateLibrary : (⟨1, Gate.not⟩ : Σ k, Gate k) ∈ sec4GateLibrary := by
  left; simp

/-- `Gate.hadamard` belongs to `sec4GateLibrary`. -/
theorem hadamard_mem_sec4GateLibrary : (⟨1, Gate.hadamard⟩ : Σ k, Gate k) ∈ sec4GateLibrary := by
  left; simp

/-- `Gate.cnot` belongs to `sec4GateLibrary`. -/
theorem cnot_mem_sec4GateLibrary : (⟨2, Gate.cnot⟩ : Σ k, Gate k) ∈ sec4GateLibrary := by
  left; simp

/-- `Gate.controlled (gateV 1)` belongs to `sec4GateLibrary`. -/
theorem controlled_gateV_one_mem_sec4GateLibrary :
    (⟨2, Gate.controlled (gateV 1)⟩ : Σ k, Gate k) ∈ sec4GateLibrary := by
  left; simp

/-- `gateRz θ` belongs to `sec4GateLibrary` for `0 ≤ θ ≤ 2π`. -/
theorem gateRz_mem_sec4GateLibrary {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi) :
    (⟨1, gateRz θ⟩ : Σ k, Gate k) ∈ sec4GateLibrary :=
  Or.inr ⟨θ, h0, h1, Or.inr (Or.inr rfl)⟩

/-! ### Circuit inversion and permutation semantics -/

/-- Invert a single placed gate by replacing its unitary with its inverse. -/
@[nolint defsWithUnderscore]
noncomputable def invPlacedGate {n : ℕ} (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

/-- The matrix of `invPlacedGate g` is the inverse of `g.matrix`. -/
theorem invPlacedGate_matrix {n : ℕ} (g : PlacedGate n) :
    (invPlacedGate g).matrix = g.matrix⁻¹ := by
  exact map_inv (place g.wires) g.gate

/-- Invert a circuit by reversing gate order and inverting each gate. -/
@[nolint defsWithUnderscore]
noncomputable def invCircuit {n : ℕ} (C : Circuit n) : Circuit n :=
  C.reverse.map invPlacedGate

/-- Inverting a circuit preserves its gate count. -/
theorem invCircuit_length {n : ℕ} (C : Circuit n) : (invCircuit C).length = C.length := by
  simp [invCircuit]

/-- The matrix of `invCircuit C` is `(C.matrix)⁻¹`. -/
theorem invCircuit_matrix {n : ℕ} (C : Circuit n) :
    (invCircuit C).matrix = C.matrix⁻¹ := by
  induction C with
  | nil => simp [invCircuit]
  | cons g C ih =>
    simp only [invCircuit, List.reverse_cons, List.map_append, List.map_singleton,
      Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      invPlacedGate_matrix, _root_.mul_inv_rev]
    rw [← invCircuit, ih]

/-- `Circuit.IsOver` is closed under appending circuits. -/
theorem isOver_append {n : ℕ} {B : Set (Σ k, Gate k)} {C D : Circuit n}
    (hC : C.IsOver B) (hD : D.IsOver B) : (C ++ D).IsOver B := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact hC g hg
  · exact hD g hg

/-- `Circuit.IsOver` is monotonic in the gate library. -/
theorem isOver_mono {n : ℕ} {B₁ B₂ : Set (Σ k, Gate k)} {C : Circuit n}
    (hsub : B₁ ⊆ B₂) (hC : C.IsOver B₁) : C.IsOver B₂ :=
  fun g hg ↦ hsub (hC g hg)

/-- `Circuit.IsOver` for `invCircuit C` when every gate in `C` has its inverse in `B`. -/
theorem invCircuit_isOver {n : ℕ} {B : Set (Σ k, Gate k)} {C : Circuit n}
    (h : ∀ g ∈ C, (⟨g.arity, g.gate⁻¹⟩ : Σ k, Gate k) ∈ B) :
    (invCircuit C).IsOver B := by
  intro g hg
  simp only [invCircuit, List.mem_map, List.mem_reverse] at hg
  rcases hg with ⟨g', hg', rfl⟩
  exact h g' hg'

/-- A circuit `C` on `n` qubits (with zero ancillary bits) exactly computes an `n`-bit reversible
function `f : Equiv.Perm (Fin n → Bool)`. -/
@[nolint defsWithUnderscore]
def ComputesPerm {n : ℕ} (C : Circuit n) (f : Equiv.Perm (Fin n → Bool)) : Prop :=
  ∀ x : Fin n → Bool, C.eval (ket x) = ket (f x)

/-- Characterization of `ComputesPerm` by action on basis kets. -/
theorem computesPerm_iff {n : ℕ} (C : Circuit n) (f : Equiv.Perm (Fin n → Bool)) :
    ComputesPerm C f ↔ ∀ x : Fin n → Bool, C.eval (ket x) = ket (f x) :=
  Iff.rfl

/-- Applying a circuit satisfying `ComputesPerm C f` to `ket x` yields `ket (f x)`. -/
theorem ComputesPerm.eval_ket {n : ℕ} {C : Circuit n} {f : Equiv.Perm (Fin n → Bool)}
    (h : ComputesPerm C f) (x : Fin n → Bool) : C.eval (ket x) = ket (f x) :=
  h x

/-- A single-gate circuit `[g]` computes `f` if `g.eval (ket x) = ket (f x)` for all `x`. -/
theorem computesPerm_singleton {n : ℕ} {g : PlacedGate n} {f : Equiv.Perm (Fin n → Bool)}
    (h : ∀ x : Fin n → Bool, g.eval (ket x) = ket (f x)) : ComputesPerm [g] f :=
  fun x ↦ by simp [h x]

/-- A circuit `C` on `n` qubits computes `f` up to a global phase `e^{i φ}`. -/
@[nolint defsWithUnderscore]
def ComputesPermUpToPhase {n : ℕ} (C : Circuit n) (f : Equiv.Perm (Fin n → Bool)) : Prop :=
  ∃ φ : ℝ, ∀ x : Fin n → Bool, C.eval (ket x) = Complex.exp (Complex.I * φ) • ket (f x)

/-- Characterization of `ComputesPermUpToPhase` by action on basis kets. -/
theorem computesPermUpToPhase_iff {n : ℕ} (C : Circuit n) (f : Equiv.Perm (Fin n → Bool)) :
    ComputesPermUpToPhase C f ↔
      ∃ φ : ℝ, ∀ x : Fin n → Bool, C.eval (ket x) = Complex.exp (Complex.I * φ) • ket (f x) :=
  Iff.rfl

/-- Exact computation implies computation up to global phase (`φ = 0`). -/
theorem ComputesPerm.toUpToPhase {n : ℕ} {C : Circuit n} {f : Equiv.Perm (Fin n → Bool)}
    (h : ComputesPerm C f) : ComputesPermUpToPhase C f :=
  ⟨0, fun x ↦ by simp [h x]⟩

/-- The empty circuit computes the identity permutation. -/
theorem computesPerm_nil (n : ℕ) : ComputesPerm ([] : Circuit n) (1 : Equiv.Perm (Fin n → Bool)) :=
  fun x ↦ by simp

/-- Sequential composition of circuits composes their permutations (`D` applied after `C`). -/
theorem ComputesPerm.append {n : ℕ} {C D : Circuit n} {f g : Equiv.Perm (Fin n → Bool)}
    (hC : ComputesPerm C f) (hD : ComputesPerm D g) :
    ComputesPerm (C ++ D) (g * f) := by
  intro x
  rw [Circuit.eval_append, hC x, hD (f x)]
  rfl

/-- Sequential composition up to global phase adds the global phase angles. -/
theorem ComputesPermUpToPhase.append {n : ℕ} {C D : Circuit n} {f g : Equiv.Perm (Fin n → Bool)}
    (hC : ComputesPermUpToPhase C f) (hD : ComputesPermUpToPhase D g) :
    ComputesPermUpToPhase (C ++ D) (g * f) := by
  rcases hC with ⟨φ, hφ⟩
  rcases hD with ⟨ψ, hψ⟩
  refine ⟨φ + ψ, fun x ↦ ?_⟩
  rw [Circuit.eval_append, hφ x, map_smul, hψ (f x), smul_smul]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `ComputesPerm C f` is equivalent to `C.matrix = Gate.ofPerm f`. -/
theorem computesPerm_iff_matrix_eq {n : ℕ} (C : Circuit n) (f : Equiv.Perm (Fin n → Bool)) :
    ComputesPerm C f ↔ C.matrix = Gate.ofPerm f := by
  constructor
  · intro h
    apply Subtype.ext
    ext y x
    have hx := congrArg (fun v : Qubits n ↦ v.ofLp y) (h x)
    have hlhs : (C.eval (ket x)).ofLp y = (C.matrix : Matrix _ _ ℂ) y x := by
      simp [Circuit.eval, mulVec, dotProduct]
    rw [hlhs, ket_apply] at hx
    rw [hx, Gate.ofPerm_apply]
  · intro h x
    ext y
    have hlhs : (C.eval (ket x)).ofLp y = (C.matrix : Matrix _ _ ℂ) y x := by
      simp [Circuit.eval, mulVec, dotProduct]
    rw [hlhs, h, Gate.ofPerm_apply, ket_apply]

/-- `invCircuit C` computes `f⁻¹` whenever `C` computes `f`. -/
theorem ComputesPerm.inv {n : ℕ} {C : Circuit n} {f : Equiv.Perm (Fin n → Bool)}
    (h : ComputesPerm C f) : ComputesPerm (invCircuit C) f⁻¹ := by
  intro x
  have h1 : (invCircuit C).eval (C.eval (ket (f⁻¹ x))) = ket (f⁻¹ x) := by
    rw [Circuit.eval, Circuit.eval, ← unitaryEquiv_mul, invCircuit_matrix, inv_mul_cancel,
      unitaryEquiv_one]
  rw [h (f⁻¹ x), Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
  exact h1

/-- `invCircuit C` computes `f⁻¹` up to global phase whenever `C` computes `f` up to global
phase. -/
theorem ComputesPermUpToPhase.inv {n : ℕ} {C : Circuit n} {f : Equiv.Perm (Fin n → Bool)}
    (h : ComputesPermUpToPhase C f) : ComputesPermUpToPhase (invCircuit C) f⁻¹ := by
  rcases h with ⟨φ, hφ⟩
  refine ⟨-φ, fun x ↦ ?_⟩
  have h1 : (invCircuit C).eval (C.eval (ket (f⁻¹ x))) = ket (f⁻¹ x) := by
    rw [Circuit.eval, Circuit.eval, ← unitaryEquiv_mul, invCircuit_matrix, inv_mul_cancel,
      unitaryEquiv_one]
  rw [hφ (f⁻¹ x), Equiv.Perm.inv_def, Equiv.apply_symm_apply, map_smul] at h1
  have h2 := congrArg (fun v : Qubits n ↦ Complex.exp (Complex.I * (-φ : ℝ)) • v) h1
  simp only [smul_smul] at h2
  have hexp : Complex.exp (Complex.I * (-φ : ℝ)) * Complex.exp (Complex.I * (φ : ℝ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : Complex.I * ((-φ : ℝ) : ℂ) + Complex.I * (φ : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  rw [hexp, one_smul] at h2
  exact h2

/-- A circuit computing `f` up to global phase produces deterministic measurement outcome `f x`. -/
theorem ComputesPermUpToPhase.measure_eq_pure {n : ℕ} {C : Circuit n}
    {f : Equiv.Perm (Fin n → Bool)} (h : ComputesPermUpToPhase C f) (x : Fin n → Bool) :
    C.measure x = PMF.pure (f x) := by
  rcases h with ⟨φ, hφ⟩
  ext y
  rw [Circuit.measure_apply, Circuit.run, hφ x, PMF.pure_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, mul_comm Complex.I (φ : ℂ),
    Complex.norm_exp_ofReal_mul_I, one_mul, ket_apply]
  by_cases hy : y = f x
  · simp [hy]
  · simp [hy]

/-- The permutation realized by a circuit computing `f` up to global phase is uniquely determined
by the circuit. -/
theorem ComputesPermUpToPhase.unique {n : ℕ} {C : Circuit n} {f g : Equiv.Perm (Fin n → Bool)}
    (hf : ComputesPermUpToPhase C f) (hg : ComputesPermUpToPhase C g) : f = g := by
  ext x
  have hm : PMF.pure (f x) = PMF.pure (g x) := by
    rw [← hf.measure_eq_pure x, hg.measure_eq_pure x]
  have h1 := congrArg (fun p : PMF (Fin n → Bool) ↦ p (f x)) hm
  simp only [PMF.pure_apply, ↓reduceIte] at h1
  have hfx : f x = g x := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h1
    exact one_ne_zero h1
  exact congrFun hfx _

/-! ### Changed set `S_P`, binary/ZMod-2 vectors, and linear reversible functions -/

/-- Definition 1 (`main.tex:145-147`): the set `S_P = {i | P |i⟩ ≠ |i⟩}` of bit
strings changed by the reversible function `f`, coinciding with `Equiv.Perm.support f`. -/
@[nolint defsWithUnderscore]
def changedSet {n : ℕ} (f : Equiv.Perm (Fin n → Bool)) : Finset (Fin n → Bool) :=
  f.support

/-- Membership in `changedSet f` is equivalent to `f x ≠ x`. -/
theorem mem_changedSet_iff {n : ℕ} (f : Equiv.Perm (Fin n → Bool)) (x : Fin n → Bool) :
    x ∈ changedSet f ↔ f x ≠ x :=
  Equiv.Perm.mem_support

/-- Membership in `changedSet f` is equivalent to `P |x⟩ ≠ |x⟩` for `P = Gate.ofPerm f`. -/
theorem mem_changedSet_iff_eval_ne {n : ℕ} (f : Equiv.Perm (Fin n → Bool)) (x : Fin n → Bool) :
    x ∈ changedSet f ↔ unitaryEquiv (Gate.ofPerm f) (ket x) ≠ ket x := by
  have hket : unitaryEquiv (Gate.ofPerm f) (ket x) = ket (f x) := by
    ext y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, Gate.ofPerm_apply, ket_apply]
    simp [Finset.sum_ite_eq']
  rw [mem_changedSet_iff, hket]
  constructor
  · intro hne heq
    have h0 := congrArg (fun v : Qubits n ↦ v.ofLp (f x)) heq
    simp [ket_apply, hne] at h0
  · intro hne heq
    exact hne (congrArg ket heq)

/-- If `i ∈ S_P`, then `f i ∈ S_P` (`main.tex:149`). -/
theorem apply_mem_changedSet {n : ℕ} {f : Equiv.Perm (Fin n → Bool)} {x : Fin n → Bool}
    (hx : x ∈ changedSet f) : f x ∈ changedSet f :=
  Equiv.Perm.apply_mem_support.mpr hx

/-- Canonical equivalence between `Bool` and `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[nolint defsWithUnderscore]
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by
    rcases z with ⟨v, hv⟩
    interval_cases v
    · rfl
    · rfl

/-- `boolEquivZMod2` turns Boolean `xor` into addition in `ZMod 2`. -/
theorem boolEquivZMod2_xor (a b : Bool) :
    boolEquivZMod2 (xor a b) = boolEquivZMod2 a + boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

/-- Canonical equivalence between `n`-bit strings and column vectors in `(Fin n → ZMod 2)`. -/
@[nolint defsWithUnderscore]
def bitVecEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) boolEquivZMod2

/-- Coordinatewise action of `bitVecEquiv`. -/
theorem bitVecEquiv_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bitVecEquiv n x i = boolEquivZMod2 (x i) := by
  rfl

/-- Coordinatewise action of `(bitVecEquiv n).symm`. -/
theorem bitVecEquiv_symm_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    (bitVecEquiv n).symm v i = boolEquivZMod2.symm (v i) := by
  rfl

/-- `boolEquivZMod2 false = 0` and `boolEquivZMod2 true = 1`. -/
theorem boolEquivZMod2_false : boolEquivZMod2 false = 0 := by rfl

/-- `boolEquivZMod2 true = 1`. -/
theorem boolEquivZMod2_true : boolEquivZMod2 true = 1 := by rfl

/-- `bitVecEquiv` turns bitwise XOR into vector addition over `ZMod 2`. -/
theorem bitVecEquiv_xor {n : ℕ} (x y : Fin n → Bool) :
    bitVecEquiv n (fun i ↦ xor (x i) (y i)) = bitVecEquiv n x + bitVecEquiv n y := by
  ext i
  exact boolEquivZMod2_xor (x i) (y i)

/-- `bitVecEquiv` maps the all-zero bit string to `0`. -/
theorem bitVecEquiv_zero {n : ℕ} : bitVecEquiv n (fun _ ↦ false) = 0 := by
  ext i
  rfl

/-- Standard basis bit string `e_t` having `true` only at position `t` (`main.tex:122-127`). -/
@[nolint defsWithUnderscore]
def stdBasisBitVec {n : ℕ} (t : Fin n) : Fin n → Bool :=
  fun i ↦ decide (i = t)

/-- `bitVecEquiv` maps `stdBasisBitVec t` to `Pi.single t 1`. -/
theorem bitVecEquiv_stdBasisBitVec {n : ℕ} (t : Fin n) :
    bitVecEquiv n (stdBasisBitVec t) = Pi.single t (1 : ZMod 2) := by
  ext i
  by_cases h : i = t
  · subst h; simp [bitVecEquiv, stdBasisBitVec, boolEquivZMod2]
  · simp [bitVecEquiv, stdBasisBitVec, boolEquivZMod2, h]

/-- Definition 2 (`main.tex:180-182`): a reversible function `f : {0, 1}^n → {0, 1}^n` is linear
if `f (x ⊕ y) = f x ⊕ f y` for all `x, y`. -/
@[nolint defsWithUnderscore]
def IsLinearReversible {n : ℕ} (f : Equiv.Perm (Fin n → Bool)) : Prop :=
  ∀ x y : Fin n → Bool,
    f (fun i ↦ xor (x i) (y i)) = fun i ↦ xor (f x i) (f y i)

/-- Every invertible `n × n` matrix `R` over `ZMod 2` induces a linear reversible permutation
`f(x) = R x`. -/
@[nolint defsWithUnderscore]
noncomputable def permOfGL {n : ℕ} (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    Equiv.Perm (Fin n → Bool) :=
  let glEquiv : Equiv.Perm (Fin n → ZMod 2) :=
    { toFun := fun v ↦ (R : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v
      invFun := fun v ↦ ((R⁻¹ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
        Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v
      left_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        change ((R.inv : Matrix (Fin n) (Fin n) (ZMod 2)) * R.val) *ᵥ v = v
        rw [R.inv_val, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        change (R.val * (R.inv : Matrix (Fin n) (Fin n) (ZMod 2))) *ᵥ v = v
        rw [R.val_inv, Matrix.one_mulVec] }
  ((bitVecEquiv n).trans glEquiv).trans (bitVecEquiv n).symm

/-- Action of `permOfGL R` in `ZMod 2` coordinates. -/
theorem bitVecEquiv_permOfGL {n : ℕ} (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (x : Fin n → Bool) :
    bitVecEquiv n (permOfGL R x) = (R : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ bitVecEquiv n x := by
  simp [permOfGL]

/-- `permOfGL` preserves multiplication (`permOfGL (R₁ * R₂) = permOfGL R₁ * permOfGL R₂`). -/
theorem permOfGL_mul {n : ℕ} (R₁ R₂ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    permOfGL (R₁ * R₂) = permOfGL R₁ * permOfGL R₂ := by
  ext x i
  have h : permOfGL (R₁ * R₂) x = (permOfGL R₁ * permOfGL R₂) x := by
    apply (bitVecEquiv n).injective
    simp [bitVecEquiv_permOfGL, Matrix.mulVec_mulVec]
  exact congrFun h i

/-- `permOfGL 1` is the identity permutation. -/
theorem permOfGL_one (n : ℕ) :
    permOfGL (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) = 1 := by
  ext x i
  have h : permOfGL (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) x = x := by
    apply (bitVecEquiv n).injective
    simp [bitVecEquiv_permOfGL]
  exact congrFun h i

/-- An `n`-bit reversible function is linear if and only if it is represented by an invertible
`n × n` matrix over `ZMod 2` (`main.tex:184`). -/
theorem isLinearReversible_iff_exists_gl {n : ℕ} (f : Equiv.Perm (Fin n → Bool)) :
    IsLinearReversible f ↔ ∃ R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2), f = permOfGL R := by
  constructor
  · intro hf
    let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun v ↦ bitVecEquiv n (f ((bitVecEquiv n).symm v))
        invFun := fun v ↦ bitVecEquiv n (f.symm ((bitVecEquiv n).symm v))
        left_inv := fun v ↦ by simp
        right_inv := fun v ↦ by simp
        map_add' := fun u v ↦ by
          have hxor : (bitVecEquiv n).symm (u + v) =
              fun i ↦ xor ((bitVecEquiv n).symm u i) ((bitVecEquiv n).symm v i) := by
            apply (bitVecEquiv n).injective
            rw [Equiv.apply_symm_apply, bitVecEquiv_xor, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply]
          rw [hxor, hf, bitVecEquiv_xor]
        map_smul' := fun c u ↦ by
          have hc : c = 0 ∨ c = 1 := by
            rcases c with ⟨v, hv⟩
            interval_cases v
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hc with rfl | rfl
          · simp only [zero_smul, RingHom.id_apply]
            have h0 : f (fun _ ↦ false) = fun _ ↦ false := by
              have hxx := hf (fun _ ↦ false) (fun _ ↦ false)
              simp only [Bool.xor_self] at hxx
              ext i
              have hi := congrFun hxx i
              cases hfi : f (fun _ ↦ false) i <;> simp_all
            have hsym0 : (bitVecEquiv n).symm 0 = fun _ ↦ false := by
              apply (bitVecEquiv n).injective
              rw [Equiv.apply_symm_apply, bitVecEquiv_zero]
            rw [hsym0, h0, bitVecEquiv_zero]
          · simp }
    let M : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' e.toLinearMap
    let N : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
    have hMN : M * N = 1 := by
      rw [← LinearMap.toMatrix'_mul]
      change LinearMap.toMatrix' (e.toLinearMap.comp e.symm.toLinearMap) = 1
      have hc : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [hc, LinearMap.toMatrix'_id]
    have hNM : N * M = 1 := by
      rw [← LinearMap.toMatrix'_mul]
      change LinearMap.toMatrix' (e.symm.toLinearMap.comp e.toLinearMap) = 1
      have hc : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [hc, LinearMap.toMatrix'_id]
    refine ⟨⟨M, N, hMN, hNM⟩, ?_⟩
    ext x i
    have hx : bitVecEquiv n (f x) = M *ᵥ bitVecEquiv n x := by
      rw [LinearMap.toMatrix'_mulVec]
      simp [e]
    have h2 : bitVecEquiv n (permOfGL ⟨M, N, hMN, hNM⟩ x) = M *ᵥ bitVecEquiv n x :=
      bitVecEquiv_permOfGL ⟨M, N, hMN, hNM⟩ x
    exact congrFun ((bitVecEquiv n).injective (hx.trans h2.symm)) i
  · rintro ⟨R, rfl⟩ x y
    apply (bitVecEquiv n).injective
    rw [bitVecEquiv_permOfGL, bitVecEquiv_xor, Matrix.mulVec_add, bitVecEquiv_xor,
      bitVecEquiv_permOfGL, bitVecEquiv_permOfGL]

/-! ### Placed elementary gates and `C^m NOT` permutations -/

/-- Helper embedding of 1 wire into `Fin n`. -/
@[nolint defsWithUnderscore]
def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ t, fun i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]⟩

/-- Helper embedding of 2 distinct wires into `Fin n`. -/
@[nolint defsWithUnderscore]
def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then c else t, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Helper embedding of 3 pairwise distinct wires into `Fin n`. -/
@[nolint defsWithUnderscore]
def wire3 {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    Fin 3 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then c₁ else if i = 1 then c₂ else t, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Place a single-qubit gate `U` on wire `t`. -/
@[nolint defsWithUnderscore]
noncomputable def placeSingle {n : ℕ} (U : Gate 1) (t : Fin n) : PlacedGate n :=
  ⟨1, U, wire1 t⟩

/-- Place a `NOT` gate on wire `t`. -/
@[nolint defsWithUnderscore]
noncomputable def placeNot {n : ℕ} (t : Fin n) : PlacedGate n :=
  placeSingle Gate.not t

/-- Place a `CNOT` gate with control `c` and target `t` (`c ≠ t`). -/
@[nolint defsWithUnderscore]
noncomputable def placeCnot {n : ℕ} (c t : Fin n) (h : c ≠ t) : PlacedGate n :=
  ⟨2, Gate.cnot, wire2 c t h⟩

/-- Place a `Toffoli` gate with controls `c₁, c₂` and target `t`. -/
@[nolint defsWithUnderscore]
noncomputable def placeToffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : PlacedGate n :=
  ⟨3, Gate.toffoli, wire3 c₁ c₂ t h₁₂ h₁t h₂t⟩

/-- Place a two-qubit `controlled-U` gate with control `c` and target `t` (`c ≠ t`). -/
@[nolint defsWithUnderscore]
noncomputable def placeControlled {n : ℕ} (U : Gate 1) (c t : Fin n) (h : c ≠ t) : PlacedGate n :=
  ⟨2, Gate.controlled U, wire2 c t h⟩

/-- Gate signature of `placeSingle U t`. -/
theorem placeSingle_sig {n : ℕ} (U : Gate 1) (t : Fin n) :
    (⟨(placeSingle U t).arity, (placeSingle U t).gate⟩ : Σ k, Gate k) = ⟨1, U⟩ := by
  rfl

/-- Gate signature of `placeNot t`. -/
theorem placeNot_sig {n : ℕ} (t : Fin n) :
    (⟨(placeNot t).arity, (placeNot t).gate⟩ : Σ k, Gate k) = ⟨1, Gate.not⟩ := by
  rfl

/-- Gate signature of `placeCnot c t h`. -/
theorem placeCnot_sig {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (⟨(placeCnot c t h).arity, (placeCnot c t h).gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩ := by
  rfl

/-- Gate signature of `placeToffoli`. -/
theorem placeToffoli_sig {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (⟨(placeToffoli c₁ c₂ t h₁₂ h₁t h₂t).arity, (placeToffoli c₁ c₂ t h₁₂ h₁t h₂t).gate⟩ :
      Σ k, Gate k) = ⟨3, Gate.toffoli⟩ := by
  rfl

/-- Gate signature of `placeControlled U c t h`. -/
theorem placeControlled_sig {n : ℕ} (U : Gate 1) (c t : Fin n) (h : c ≠ t) :
    (⟨(placeControlled U c t h).arity, (placeControlled U c t h).gate⟩ : Σ k, Gate k) =
      ⟨2, Gate.controlled U⟩ := by
  rfl

/-- `placeNot t` coincides with `placeSingle Gate.not t`. -/
theorem placeNot_eq_placeSingle {n : ℕ} (t : Fin n) : placeNot t = placeSingle Gate.not t := by
  rfl

/-- Classical permutation for a single `NOT` gate on wire `t`. -/
@[nolint defsWithUnderscore]
def notPerm {n : ℕ} (t : Fin n) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun x ↦ Function.update x t (!x t)) fun x ↦ by
    ext i
    by_cases hi : i = t
    · subst hi; simp
    · simp [hi]

/-- Classical permutation for a `CNOT` gate with control `c` and target `t` (`c ≠ t`). -/
@[nolint defsWithUnderscore]
def cnotPerm {n : ℕ} (c t : Fin n) (h : c ≠ t) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun x ↦ Function.update x t (xor (x t) (x c))) fun x ↦ by
    ext i
    by_cases hi : i = t
    · subst hi; simp [h]
    · simp [hi]

/-- Classical permutation for a `Toffoli` gate with controls `c₁, c₂` and target `t`. -/
@[nolint defsWithUnderscore]
def toffoliPerm {n : ℕ} (c₁ c₂ t : Fin n) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun x ↦ Function.update x t (xor (x t) (x c₁ && x c₂))) fun x ↦ by
    ext i
    by_cases hi : i = t
    · subst hi; simp [h₁t, h₂t]
    · simp [hi]

/-- Action of `notPerm t` on a bit string. -/
theorem notPerm_apply {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    notPerm t x = Function.update x t (!x t) := by
  rfl

/-- Action of `cnotPerm c t h` on a bit string. -/
theorem cnotPerm_apply {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    cnotPerm c t h x = Function.update x t (xor (x t) (x c)) := by
  rfl

/-- Action of `toffoliPerm c₁ c₂ t` on a bit string. -/
theorem toffoliPerm_apply {n : ℕ} (c₁ c₂ t : Fin n) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (x : Fin n → Bool) :
    toffoliPerm c₁ c₂ t h₁t h₂t x = Function.update x t (xor (x t) (x c₁ && x c₂)) := by
  rfl

/-- Definitions 3 and 4 (`main.tex:193-195, 216-218`): general `C^m NOT`
(MCT) permutation on target `t` with `m` control wires `cs` and polarities `pol`
(`pol j = true` means active on `1`, `pol j = false` means active on `0`). -/
@[nolint defsWithUnderscore]
def generalMcnotPerm {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool) (t : Fin n)
    (ht : t ∉ Set.range cs) : Equiv.Perm (Fin n → Bool) :=
  let cond : (Fin n → Bool) → Bool := fun x ↦ decide (∀ j : Fin m, x (cs j) = pol j)
  Function.Involutive.toPerm (fun x ↦ Function.update x t (xor (x t) (cond x))) fun x ↦ by
    have hcond : ∀ y, cond (Function.update y t (xor (y t) (cond y))) = cond y := by
      intro y
      simp only [cond]
      congr 1
      apply propext
      refine forall_congr' fun j ↦ ?_
      have hne : cs j ≠ t := fun h ↦ ht ⟨j, h⟩
      simp [hne]
    ext i
    by_cases hi : i = t
    · subst hi
      simp [hcond]
    · simp [hi]

/-- Definition 3 (`main.tex:193-195`): positive `C^m NOT` permutation flipping
target `t` iff all `m` control bits `cs` equal `1`. -/
@[nolint defsWithUnderscore]
def mcnotPerm {n m : ℕ} (cs : Fin m ↪ Fin n) (t : Fin n) (ht : t ∉ Set.range cs) :
    Equiv.Perm (Fin n → Bool) :=
  generalMcnotPerm cs (fun _ ↦ true) t ht

/-- Action of `generalMcnotPerm` on a bit string. -/
theorem generalMcnotPerm_apply {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool) (t : Fin n)
    (ht : t ∉ Set.range cs) (x : Fin n → Bool) :
    generalMcnotPerm cs pol t ht x =
      Function.update x t (xor (x t) (decide (∀ j : Fin m, x (cs j) = pol j))) := by
  rfl

/-- Action of `mcnotPerm` on a bit string. -/
theorem mcnotPerm_apply {n m : ℕ} (cs : Fin m ↪ Fin n) (t : Fin n) (ht : t ∉ Set.range cs)
    (x : Fin n → Bool) :
    mcnotPerm cs t ht x =
      Function.update x t (xor (x t) (decide (∀ j : Fin m, x (cs j) = true))) := by
  rfl

/-- `generalMcnotPerm` is an involution. -/
theorem generalMcnotPerm_sq {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool) (t : Fin n)
    (ht : t ∉ Set.range cs) :
    generalMcnotPerm cs pol t ht * generalMcnotPerm cs pol t ht = 1 := by
  ext x i
  change generalMcnotPerm cs pol t ht (generalMcnotPerm cs pol t ht x) i = x i
  rw [generalMcnotPerm_apply, generalMcnotPerm_apply]
  have hcond : (∀ j : Fin m, Function.update x t
      (xor (x t) (decide (∀ j : Fin m, x (cs j) = pol j))) (cs j) = pol j) ↔
      ∀ j : Fin m, x (cs j) = pol j := by
    refine forall_congr' fun j ↦ ?_
    have hne : cs j ≠ t := fun h ↦ ht ⟨j, h⟩
    simp [hne]
  by_cases hi : i = t
  · subst hi
    simp [hcond]
  · simp [hi]

/-- `mcnotPerm` is an involution. -/
theorem mcnotPerm_sq {n m : ℕ} (cs : Fin m ↪ Fin n) (t : Fin n) (ht : t ∉ Set.range cs) :
    mcnotPerm cs t ht * mcnotPerm cs t ht = 1 :=
  generalMcnotPerm_sq cs (fun _ ↦ true) t ht

/-- Action of `placeNot t` on computational basis states. -/
theorem eval_placeNot_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (placeNot t).eval (ket x) = ket (notPerm t x) := by
  have h := PlacedGate.eval_ofPerm_ket_of_update
    (Function.Involutive.toPerm (fun z : Fin 1 → Bool ↦ fun _ ↦ !z 0)
      fun z ↦ by funext i; fin_cases i; simp)
    (wire1 t) 0 (fun z ↦ !z 0)
    (fun z ↦ by
      funext i
      rw [Fin.eq_zero i, Function.update_self]
      rfl) x
  exact h

/-- Action of `placeCnot c t h` on computational basis states. -/
theorem eval_placeCnot_ket {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    (placeCnot c t h).eval (ket x) = ket (cnotPerm c t h x) := by
  have h0 := PlacedGate.eval_ofPerm_ket_of_update
    (Function.Involutive.toPerm (fun z : Fin 2 → Bool ↦ Function.update z 1 (xor (z 1) (z 0)))
      fun z ↦ by funext i; fin_cases i <;> simp [Function.update])
    (wire2 c t h) 1 (fun z ↦ xor (z 1) (z 0)) (fun _ ↦ rfl) x
  exact h0

/-- Action of `placeToffoli` on computational basis states. -/
theorem eval_placeToffoli_ket {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (x : Fin n → Bool) :
    (placeToffoli c₁ c₂ t h₁₂ h₁t h₂t).eval (ket x) = ket (toffoliPerm c₁ c₂ t h₁t h₂t x) := by
  have h0 := PlacedGate.eval_ofPerm_ket_of_update
    (Function.Involutive.toPerm
      (fun z : Fin 3 → Bool ↦ Function.update z 2 (xor (z 2) (z 0 && z 1)))
      fun z ↦ by funext i; fin_cases i <;> simp [Function.update])
    (wire3 c₁ c₂ t h₁₂ h₁t h₂t) 2 (fun z ↦ xor (z 2) (z 0 && z 1)) (fun _ ↦ rfl) x
  exact h0

/-- Placing `Gate.controlled U` respects multiplication of `U` on the same wires. -/
theorem controlled_mul (U V : Gate 1) :
    Gate.controlled (U * V) = Gate.controlled U * Gate.controlled V := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Gate.controlled_apply]
  let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun z ↦ (z 0, z 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  rw [Fintype.sum_equiv eqv _
    (fun p ↦ (Gate.controlled U : Matrix _ _ ℂ) y (eqv.symm p) *
      (Gate.controlled V : Matrix _ _ ℂ) (eqv.symm p) x)
    (fun z ↦ by simp [eqv]), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Gate.controlled_apply, eqv, Equiv.coe_fn_symm_mk,
    ↓reduceIte, h10]
  cases hy0 : y 0 <;> cases hx0 : x 0
  · cases y 1 <;> cases x 1 <;> simp
  · simp
  · simp
  · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, add_zero]
    rw [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool]

/-- `Gate.controlled 1 = 1`. -/
theorem controlled_one : Gate.controlled (1 : Gate 1) = 1 := by
  apply Subtype.ext
  ext y x
  change (Gate.controlled (1 : Gate 1) : Matrix _ _ ℂ) y x = (1 : Matrix _ _ ℂ) y x
  rw [Gate.controlled_apply, Matrix.one_apply]
  have hiff : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
  rw [if_congr hiff rfl rfl]
  cases y 0 <;> cases x 0 <;> simp [Matrix.one_apply, fin1_eq_iff]

/-- `Gate.controlled Gate.not = Gate.cnot`. -/
theorem controlled_not : Gate.controlled Gate.not = Gate.cnot := by
  apply Subtype.ext
  ext y x
  rw [Gate.controlled_apply, Gate.cnot_apply, Gate.not_apply]
  have hiff : (y = Function.update x 1 (xor (x 1) (x 0))) ↔
      (y 0 = x 0 ∧ y 1 = xor (x 1) (x 0)) := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue, Function.update_apply]
    simp
  rw [if_congr hiff rfl rfl, if_congr (fin1_eq_iff (fun _ ↦ y 1) (fun _ ↦ !x 1)) rfl rfl]
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp

/-- `placeCnot c t h` coincides with `placeControlled Gate.not c t h`. -/
theorem placeCnot_eq_placeControlled {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    placeCnot c t h = placeControlled Gate.not c t h := by
  simp only [placeCnot, placeControlled, controlled_not]

/-- `(Gate.controlled U)⁻¹ = Gate.controlled U⁻¹`. -/
theorem controlled_inv (U : Gate 1) : (Gate.controlled U)⁻¹ = Gate.controlled U⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← controlled_mul, mul_inv_cancel, controlled_one]

/-- Powers of `Gate.controlled U` equal `Gate.controlled (U ^ k)`. -/
theorem controlled_pow (U : Gate 1) (k : ℕ) :
    Gate.controlled U ^ k = Gate.controlled (U ^ k) := by
  induction k with
  | zero => simp [controlled_one]
  | succ k ih => rw [pow_succ, pow_succ, ih, ← controlled_mul]

/-- Entrywise action of `placeControlled U c t h` on basis states when wire `c` is `false`. -/
theorem eval_placeControlled_ket_false {n : ℕ} (U : Gate 1) (c t : Fin n) (h : c ≠ t)
    (x : Fin n → Bool) (hxc : x c = false) :
    (placeControlled U c t h).eval (ket x) = ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  change (if ∀ j, (¬∃ i : Fin 2, wire2 c t h i = j) → y j = x j then
      (Gate.controlled U : Matrix _ _ ℂ) (y ∘ wire2 c t h) (x ∘ wire2 c t h)
    else 0) = if y = x then 1 else 0
  rw [Gate.controlled_apply]
  have hw0 : wire2 c t h 0 = c := rfl
  have hw1 : wire2 c t h 1 = t := rfl
  simp only [Function.comp_apply, hw0, hw1, hxc, Bool.false_eq_true, ↓reduceIte]
  have heq : (y = x) ↔
      (∀ j, (¬∃ i : Fin 2, wire2 c t h i = j) → y j = x j) ∧ y c = false ∧ y t = x t := by
    constructor
    · rintro rfl
      exact ⟨fun _ _ ↦ rfl, hxc, rfl⟩
    · rintro ⟨hoff, hyc, hyt⟩
      ext j
      by_cases hjc : j = c
      · subst hjc; rw [hyc, hxc]
      · by_cases hjt : j = t
        · subst hjt; exact hyt
        · exact hoff j (by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hjc hi.symm
            · exact hjt hi.symm)
  rw [if_congr heq rfl rfl]
  split_ifs <;> simp_all

/-- Matrix multiplication of two `placeControlled` gates on the same wires. -/
theorem placeControlled_matrix_mul {n : ℕ} (U V : Gate 1) (c t : Fin n) (h : c ≠ t) :
    (placeControlled U c t h).matrix * (placeControlled V c t h).matrix =
      (placeControlled (U * V) c t h).matrix := by
  change place (wire2 c t h) (Gate.controlled U) * place (wire2 c t h) (Gate.controlled V) =
    place (wire2 c t h) (Gate.controlled (U * V))
  rw [← map_mul, ← controlled_mul]

/-- `placeControlled U c t h` acts as `placeSingle U t` on `ket x` when `x c = true`. -/
theorem eval_placeControlled_ket_true {n : ℕ} (U : Gate 1) (c t : Fin n) (h : c ≠ t)
    (x : Fin n → Bool) (hxc : x c = true) :
    (placeControlled U c t h).eval (ket x) = (placeSingle U t).eval (ket x) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply,
    PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 2, wire2 c t h i = j) → y j = x j then
      (Gate.controlled U : Matrix _ _ ℂ) (y ∘ wire2 c t h) (x ∘ wire2 c t h) else 0) =
    if ∀ j, (¬∃ i : Fin 1, wire1 t i = j) → y j = x j then
      (U : Matrix _ _ ℂ) (y ∘ wire1 t) (x ∘ wire1 t) else 0
  rw [Gate.controlled_apply]
  have hw0 : wire2 c t h 0 = c := rfl
  have hy1 : (fun _ : Fin 1 ↦ (y ∘ wire2 c t h) 1) = y ∘ wire1 t := rfl
  have hx1 : (fun _ : Fin 1 ↦ (x ∘ wire2 c t h) 1) = x ∘ wire1 t := rfl
  simp only [Function.comp_apply, hw0, hxc, ↓reduceIte]
  have hiff : ((∀ j, (¬∃ i : Fin 2, wire2 c t h i = j) → y j = x j) ∧ y c = true) ↔
      (∀ j, (¬∃ i : Fin 1, wire1 t i = j) → y j = x j) := by
    constructor
    · rintro ⟨hoff, hyc⟩ j hj
      by_cases hjc : j = c
      · subst hjc; rw [hyc, hxc]
      · exact hoff j (by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hjc hi.symm
          · exact hj ⟨0, hi⟩)
    · intro hoff
      refine ⟨fun j hj ↦ hoff j ?_, ?_⟩
      · rintro ⟨i, hi⟩
        exact hj ⟨1, hi⟩
      · rw [← hxc]
        exact hoff c (by rintro ⟨i, hi⟩; exact h hi.symm)
  split_ifs
  all_goals first | rfl | (exfalso; grind)

/-- A `placeSingle U t` gate applied to `ket x` preserves all bits other than `t`. -/
theorem eval_placeSingle_ket_eq_sum {n : ℕ} (U : Gate 1) (t : Fin n) (x : Fin n → Bool) :
    (placeSingle U t).eval (ket x) =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x t) •
        ket (Function.update x t false) +
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x t) •
        ket (Function.update x t true) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  change (if ∀ j, (¬∃ i : Fin 1, wire1 t i = j) → y j = x j then
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ wire1 t) (x ∘ wire1 t) else 0) = _
  have hfalse : (y = Function.update x t false) ↔
      (∀ j, (¬∃ i : Fin 1, wire1 t i = j) → y j = x j) ∧ y t = false := by
    constructor
    · rintro rfl
      refine ⟨fun j hj ↦ ?_, by simp⟩
      have hne : j ≠ t := fun h ↦ hj ⟨0, h.symm⟩
      simp [hne]
    · rintro ⟨hoff, hyt⟩
      ext j
      by_cases hjt : j = t
      · subst hjt; simp [hyt]
      · simp [hjt, hoff j (by rintro ⟨i, hi⟩; exact hjt hi.symm)]
  have htrue : (y = Function.update x t true) ↔
      (∀ j, (¬∃ i : Fin 1, wire1 t i = j) → y j = x j) ∧ y t = true := by
    constructor
    · rintro rfl
      refine ⟨fun j hj ↦ ?_, by simp⟩
      have hne : j ≠ t := fun h ↦ hj ⟨0, h.symm⟩
      simp [hne]
    · rintro ⟨hoff, hyt⟩
      ext j
      by_cases hjt : j = t
      · subst hjt; simp [hyt]
      · simp [hjt, hoff j (by rintro ⟨i, hi⟩; exact hjt hi.symm)]
  rw [if_congr hfalse rfl rfl, if_congr htrue rfl rfl]
  cases hyt : y t
  · simp only [Bool.false_eq_true, and_true, and_false, ↓reduceIte, mul_zero, add_zero]
    split_ifs
    · have hy : y ∘ wire1 t = fun _ ↦ false := funext fun _ ↦ hyt
      rw [hy, mul_one]; rfl
    · simp
  · simp only [Bool.true_eq_false, and_true, and_false, ↓reduceIte, mul_zero, zero_add]
    split_ifs
    · have hy : y ∘ wire1 t = fun _ ↦ true := funext fun _ ↦ hyt
      rw [hy, mul_one]; rfl
    · simp

/-- `placeSingle (U * V) t` equals the product of `placeSingle U t` and `placeSingle V t`. -/
theorem placeSingle_matrix_mul {n : ℕ} (U V : Gate 1) (t : Fin n) :
    (placeSingle U t).matrix * (placeSingle V t).matrix = (placeSingle (U * V) t).matrix := by
  change place (wire1 t) U * place (wire1 t) V = place (wire1 t) (U * V)
  rw [← map_mul]

/-- `placeSingle 1 t` has matrix `1`. -/
theorem placeSingle_matrix_one {n : ℕ} (t : Fin n) :
    (placeSingle (1 : Gate 1) t).matrix = 1 := by
  change place (wire1 t) 1 = 1
  exact map_one (place (wire1 t))

/-! ### Lemma 2 (`main.tex:153-159`) -/

/-- A circuit applying a `NOT` gate on every wire where `a i = true` computes bitwise XOR by `a`. -/
@[nolint defsWithUnderscore]
noncomputable def xorMaskCircuit {n : ℕ} (a : Fin n → Bool) : Circuit n :=
  ((List.finRange n).filter (fun i ↦ a i)).map placeNot

/-- `xorMaskCircuit a` uses only `Gate.not`. -/
theorem xorMaskCircuit_isOver {n : ℕ} (a : Fin n → Bool) :
    (xorMaskCircuit a).IsOver {⟨1, Gate.not⟩} := by
  intro g hg
  simp only [xorMaskCircuit, List.mem_map, List.mem_filter] at hg
  rcases hg with ⟨i, _, rfl⟩
  simp [placeNot, placeSingle]

/-- `xorMaskCircuit a` uses at most `n` `NOT` gates. -/
theorem xorMaskCircuit_length_le {n : ℕ} (a : Fin n → Bool) :
    (xorMaskCircuit a).length ≤ n := by
  calc (xorMaskCircuit a).length
      = ((List.finRange n).filter (fun i ↦ a i)).length := List.length_map _
    _ ≤ (List.finRange n).length := List.length_filter_le _ _
    _ = n := List.length_finRange

/-- `xorMaskCircuit a` flips bit `j` iff `a j = true`. -/
theorem eval_xorMaskCircuit_ket {n : ℕ} (a x : Fin n → Bool) :
    (xorMaskCircuit a).eval (ket x) = ket (fun j ↦ xor (x j) (a j)) := by
  have haux : ∀ (l : List (Fin n)), l.Nodup → ∀ y : Fin n → Bool,
      Circuit.eval (l.map placeNot) (ket y) = ket (fun j ↦ xor (y j) (decide (j ∈ l))) := by
    intro l
    induction l with
    | nil =>
      intro _ y
      simp
    | cons i l ih =>
      intro hnd y
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, Circuit.eval_cons, eval_placeNot_ket, ih hnd.2]
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj
        simp [notPerm_apply, hnd.1]
      · simp [notPerm_apply, hj]
  have hnd : ((List.finRange n).filter (fun i ↦ a i)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [xorMaskCircuit, haux _ hnd x]
  congr 1
  ext j
  simp [List.mem_finRange]

/-- **Lemma 2 (`main.tex:153-159`)**: for any `n`-bit permutation `f`, there
exists a circuit `T` consisting of at most `n` `NOT` gates implementing a permutation `t` such
that `(t * f) 0 = 0` (equivalently `T` maps `|f 0⟩` to `|0⟩`). -/
theorem fix_zero_with_not_gates {n : ℕ} (f : Equiv.Perm (Fin n → Bool)) :
    ∃ (T : Circuit n) (t : Equiv.Perm (Fin n → Bool)),
      T.IsOver {⟨1, Gate.not⟩} ∧ T.length ≤ n ∧ ComputesPerm T t ∧
      (t * f) (fun _ ↦ false) = fun _ ↦ false := by
  let a : Fin n → Bool := f (fun _ ↦ false)
  let t : Equiv.Perm (Fin n → Bool) :=
    Function.Involutive.toPerm (fun x j ↦ xor (x j) (a j)) fun x ↦ by
      ext j; simp
  refine ⟨xorMaskCircuit a, t, xorMaskCircuit_isOver a, xorMaskCircuit_length_le a, ?_, ?_⟩
  · intro x
    exact eval_xorMaskCircuit_ket a x
  · ext j
    change xor (a j) (a j) = false
    simp

end Papers.arxiv_2302_06074
