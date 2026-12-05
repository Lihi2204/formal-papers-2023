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

public import Papers.arxiv_2301_00737.RotationalAbstraction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert-Space Soundness, Completeness, and Canonical QFT Circuit (`arXiv:2301.00737`, §2–§4)

This module proves the exact semantic bridge between the bit-vector rotational abstraction of
Section 3 and the concrete Hilbert-space unitary semantics in `Cslib.Quantum.Qubits m` for
Govindankutty, Srinivasan, and Mathure, *Rotational Abstractions for Verification of Quantum
Fourier Transform Circuits* (`arXiv:2301.00737`,
`main.tex:123, 238-245, 306-433, 661-678`).

## Main definitions

* `Papers.arxiv_2301_00737.concretizeWire`, `Papers.arxiv_2301_00737.concretizeState`,
  `Papers.arxiv_2301_00737.concretizeData`: concretization map `γ` embedding abstract wire
  states (`ctrl` basis states and `data` fractional bit-vectors) into product states in
  `Cslib.Quantum.Qubits m`.
* `Papers.arxiv_2301_00737.qftWireStage`, `Papers.arxiv_2301_00737.qftCircuit`: the canonical
  `m`-qubit QFT circuit with `m (m + 1) / 2` gates (`main.tex:238-245`, Table 1).

## Main results

* `Papers.arxiv_2301_00737.eval_ket_eq_concretizeData`: exact abstract-to-concrete simulation on
  computational basis inputs for every well-typed `QFTCircuit m`.
* `Papers.arxiv_2301_00737.concretizeData_qftTarget_eq_qftUnitaryRev`: product-state
  factorization equating `concretizeData (qftTarget m · b)` with `qftUnitaryRev m (ket b)`.
* `Papers.arxiv_2301_00737.soundness_of_passesVerification`: **Theorem 1 (Soundness)** —
  if a `QFTCircuit m` passes rotational-abstraction verification, its Hilbert-space unitary equals
  `qftUnitaryRev m` on all quantum states (`main.tex:123, 431`).
* `Papers.arxiv_2301_00737.theorem1_functional_error_detected`: contrapositive form matching
  **Theorem 1** (`main.tex:662-666`): any functional error produces either a type error or a
  violation of Property 1.
* `Papers.arxiv_2301_00737.passesVerification_iff_eval_eq_of_wellTyped`: completeness of
  Property 1 on well-typed circuits.
* `Papers.arxiv_2301_00737.qftCircuit_passesVerification`,
  `Papers.arxiv_2301_00737.qftCircuit_eval_eq_qftUnitaryRev`,
  `Papers.arxiv_2301_00737.qftCircuit_length`: full verification and gate count of the
  canonical `m`-qubit QFT circuit.
-/

public section

namespace Papers.arxiv_2301_00737

open Cslib.Quantum Finset
open scoped Real

/-- Single-qubit concretization amplitude of an `AbstractWire m` evaluated on basis bit `y`.
A `ctrl b` wire denotes `|b⟩`; a `data v` wire denotes
`(|0⟩ + exp (2πi · v.toNat / 2^m) |1⟩) / √2`. -/
noncomputable def concretizeWire {m : ℕ} (w : AbstractWire m) (y : Bool) : ℂ :=
  match w with
  | .ctrl b => if y = b then 1 else 0
  | .data v =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      if y then Complex.exp (2 * π * Complex.I * (v.toNat : ℂ) / (2 ^ m : ℂ)) else 1

/-- Concretization `γ` of an `m`-wire abstract state to a product state in `Qubits m`. -/
noncomputable def concretizeState {m : ℕ} (s : Fin m → AbstractWire m) : Qubits m :=
  WithLp.toLp 2 fun y : Fin m → Bool ↦ ∏ i : Fin m, concretizeWire (s i) (y i)

/-- Concretization of an all-`data` vector of `m`-bit fractional phases to `Qubits m`. -/
noncomputable def concretizeData {m : ℕ} (v : Fin m → BitVec m) : Qubits m :=
  concretizeState fun i ↦ .data (v i)

private theorem exp_phase_mod (m a : ℕ) :
    Complex.exp (2 * π * Complex.I * ((a % 2 ^ m : ℕ) : ℂ) / (2 ^ m : ℂ)) =
      Complex.exp (2 * π * Complex.I * (a : ℂ) / (2 ^ m : ℂ)) := by
  have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hdiv : (a : ℂ) = (2 ^ m : ℂ) * ((a / 2 ^ m : ℕ) : ℂ) + ((a % 2 ^ m : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod a (2 ^ m)).symm
  have harg : 2 * (π : ℂ) * Complex.I * (a : ℂ) / (2 ^ m : ℂ) =
      2 * (π : ℂ) * Complex.I * ((a % 2 ^ m : ℕ) : ℂ) / (2 ^ m : ℂ) +
        ((a / 2 ^ m : ℕ) : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    rw [hdiv]
    field_simp [h2m]
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Concretizing the initial all-control state recovers the computational basis state `ket b`. -/
theorem concretizeState_init {m : ℕ} (b : Fin m → Bool) :
    concretizeState (fun i ↦ AbstractWire.ctrl (b i)) = ket b := by
  ext y
  change (∏ i : Fin m, if y i = b i then (1 : ℂ) else 0) = (ket b).ofLp y
  rw [ket_apply]
  by_cases hyb : y = b
  · subst hyb
    simp
  · simp only [hyb, ↓reduceIte]
    have hex : ∃ i : Fin m, y i ≠ b i := by
      by_contra hall
      push Not at hall
      exact hyb (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

/-- Exact Hilbert-space simulation of a Hadamard gate on a `ctrl` wire (`main.tex:358-364`). -/
theorem eval_hadamard_concretize {m : ℕ} (s : Fin m → AbstractWire m) (t : Fin m) (qc : Bool)
    (ht : s t = .ctrl qc) :
    (QFTGate.hadamard t).toPlacedGate.eval (concretizeState s) =
      concretizeState (Function.update s t (.data (absH m qc))) := by
  have hm : 0 < m := Fin.pos t
  ext y
  simp only [QFTGate.toPlacedGate_hadamard, PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec,
    dotProduct]
  change (∑ x : Fin m → Bool,
      ((PlacedGate.mk 1 Gate.hadamard (singleWireEmb t)).matrix : Matrix _ _ ℂ) y x *
        (∏ j : Fin m, concretizeWire (s j) (x j))) =
    ∏ j : Fin m, concretizeWire (Function.update s t (.data (absH m qc)) j) (y j)
  rw [Finset.sum_eq_single (Function.update y t qc)]
  · rw [PlacedGate.matrix_apply]
    have hoff : ∀ j : Fin m, (¬∃ i : Fin 1, singleWireEmb t i = j) →
        y j = Function.update y t qc j := by
      intro j hj
      have hjt : j ≠ t := fun h ↦ hj ⟨0, by rw [singleWireEmb_apply, h]⟩
      simp [hjt]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hoff h]
    simp only [Gate.hadamard_apply, Function.comp_apply, singleWireEmb_apply, Function.update_self]
    rw [← Finset.mul_prod_erase univ (fun j ↦ concretizeWire (s j) (Function.update y t qc j))
      (mem_univ t)]
    rw [← Finset.mul_prod_erase univ
      (fun j ↦ concretizeWire (Function.update s t (.data (absH m qc)) j) (y j)) (mem_univ t)]
    have hrest : (∏ j ∈ univ.erase t, concretizeWire (s j) (Function.update y t qc j)) =
        ∏ j ∈ univ.erase t, concretizeWire (Function.update s t (.data (absH m qc)) j) (y j) := by
      refine prod_congr rfl fun j hj ↦ ?_
      have hjt : j ≠ t := (mem_erase.mp hj).1
      simp [hjt]
    rw [hrest, ht, Function.update_self, Function.update_self]
    simp only [concretizeWire, ↓reduceIte, one_mul]
    congr 1
    cases hyt : y t <;> cases qc
    · simp
    · simp
    · simp [absH_false]
    · simp only [Bool.and_self, ↓reduceIte, toNat_absH_true hm]
      have harg : 2 * (π : ℂ) * Complex.I * ((2 ^ (m - 1) : ℕ) : ℂ) / (2 ^ m : ℂ) =
          (π : ℂ) * Complex.I := by
        have hm' : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm']
        rw [pow_succ]
        push_cast
        have h2 : (2 : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) (by norm_num)
        field_simp [h2]
      rw [harg, Complex.exp_pi_mul_I]
      ring
  · intro x _ hne
    by_cases hxt : x t = qc
    · have hex : ∃ j : Fin m, j ≠ t ∧ y j ≠ x j := by
        by_contra hall
        push Not at hall
        apply hne
        funext j
        by_cases hjt : j = t
        · subst hjt; simp [hxt]
        · simp [hjt, (hall j hjt).symm]
      rcases hex with ⟨j, hjt, hjne⟩
      rw [PlacedGate.matrix_apply]
      have hcond : ¬∀ k : Fin m, (¬∃ i : Fin 1, singleWireEmb t i = k) → y k = x k := by
        intro h
        exact hjne (h j (fun ⟨i, hi⟩ ↦ by rw [singleWireEmb_apply] at hi; exact hjt hi.symm))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, zero_mul]
    · have hzero : concretizeWire (s t) (x t) = 0 := by
        rw [ht]
        simp [concretizeWire, hxt]
      have hprod : (∏ j : Fin m, concretizeWire (s j) (x j)) = 0 :=
        Finset.prod_eq_zero (mem_univ t) hzero
      rw [hprod, mul_zero]
  · intro hmem
    exact absurd (mem_univ _) hmem

/-- Exact Hilbert-space simulation of a controlled-`R_n` gate (`1 ≤ n ≤ m`) with a `ctrl` control
wire and a `data` target wire (`main.tex:374-385`). -/
theorem eval_controlledR_concretize {m n : ℕ} (s : Fin m → AbstractWire m)
    (c t : Fin m) (hne : c ≠ t) (qc : Bool) (qd : BitVec m)
    (hn1 : 1 ≤ n) (hnm : n ≤ m) (hc : s c = .ctrl qc) (ht : s t = .data qd) :
    (QFTGate.controlledR n c t hne).toPlacedGate.eval (concretizeState s) =
      concretizeState (Function.update s t (.data (absR m n qc qd))) := by
  ext y
  simp only [QFTGate.toPlacedGate_controlledR, PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec,
    dotProduct]
  change (∑ x : Fin m → Bool,
      ((PlacedGate.mk 2 (controlledRGate n) (pairWireEmb c t hne)).matrix : Matrix _ _ ℂ) y x *
        (∏ j : Fin m, concretizeWire (s j) (x j))) =
    ∏ j : Fin m, concretizeWire (Function.update s t (.data (absR m n qc qd)) j) (y j)
  rw [Finset.sum_eq_single y]
  · rw [PlacedGate.matrix_apply]
    simp only [implies_true, ↓reduceIte, controlledRGate_apply, Function.comp_apply,
      pairWireEmb_zero, pairWireEmb_one]
    by_cases hyc : y c = qc
    · rw [← Finset.mul_prod_erase univ (fun j ↦ concretizeWire (s j) (y j)) (mem_univ t)]
      rw [← Finset.mul_prod_erase univ
        (fun j ↦ concretizeWire (Function.update s t (.data (absR m n qc qd)) j) (y j))
        (mem_univ t)]
      have hrest : (∏ j ∈ univ.erase t, concretizeWire (s j) (y j)) =
          ∏ j ∈ univ.erase t,
            concretizeWire (Function.update s t (.data (absR m n qc qd)) j) (y j) := by
        refine prod_congr rfl fun j hj ↦ ?_
        have hjt : j ≠ t := (mem_erase.mp hj).1
        simp [hjt]
      rw [hrest, ht, Function.update_self, ← mul_assoc]
      congr 1
      rw [hyc]
      cases qc with
      | false => simp [absR_false]
      | true =>
        cases hyt : y t with
        | false => simp [concretizeWire]
        | true =>
          simp only [Bool.and_self, ↓reduceIte, concretizeWire, absR_true]
          rw [mul_left_comm, ← Complex.exp_add]
          congr 1
          rw [BitVec.toNat_add, toNat_rotMask hn1 hnm, exp_phase_mod]
          congr 1
          have hpow : (2 : ℂ) ^ m = (2 : ℂ) ^ n * (2 : ℂ) ^ (m - n) := by
            rw [← pow_add, Nat.add_sub_of_le hnm]
          have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
          have h2mn : (2 : ℂ) ^ (m - n) ≠ 0 := pow_ne_zero (m - n) (by norm_num)
          push_cast
          rw [hpow]
          field_simp [h2n, h2mn]
          ring
    · have hzero1 : concretizeWire (s c) (y c) = 0 := by
        rw [hc]
        simp [concretizeWire, hyc]
      have hzero2 : concretizeWire (Function.update s t (.data (absR m n qc qd)) c) (y c) = 0 := by
        rw [Function.update_of_ne hne, hc]
        simp [concretizeWire, hyc]
      rw [Finset.prod_eq_zero (mem_univ c) hzero1, Finset.prod_eq_zero (mem_univ c) hzero2,
        mul_zero]
  · intro x _ hxy
    rw [PlacedGate.matrix_apply]
    split_ifs with hoff
    · rw [controlledRGate_apply]
      have hne' : (y ∘ pairWireEmb c t hne) ≠ (x ∘ pairWireEmb c t hne) := by
        intro heq
        apply hxy
        funext j
        by_cases hjc : j = c
        · subst hjc
          have h0 := congrFun heq 0
          simp only [Function.comp_apply, pairWireEmb_zero] at h0
          exact h0.symm
        · by_cases hjt : j = t
          · subst hjt
            have h1 := congrFun heq 1
            simp only [Function.comp_apply, pairWireEmb_one] at h1
            exact h1.symm
          · refine (hoff j ?_).symm
            rintro ⟨i, hi⟩
            fin_cases i
            · simp only [Fin.zero_eta, pairWireEmb_zero] at hi
              exact hjc hi.symm
            · simp only [Fin.mk_one, pairWireEmb_one] at hi
              exact hjt hi.symm
      simp [hne']
    · simp
  · intro hmem
    exact absurd (mem_univ _) hmem

/-- Multi-gate Hilbert-space simulation of `runAbstractGates`. -/
theorem eval_runAbstractGates_concretize {m : ℕ} (C : QFTCircuit m)
    (s s' : Fin m → AbstractWire m) (hrun : runAbstractGates s C = some s') :
    C.toCircuit.eval (concretizeState s) = concretizeState s' := by
  induction C generalizing s with
  | nil =>
    simp only [runAbstractGates_nil, Option.some.injEq] at hrun
    subst hrun
    simp
  | cons g gs ih =>
    rw [runAbstractGates_cons] at hrun
    cases hstep : stepAbstractGate s g with
    | none => simp [hstep] at hrun
    | some s₁ =>
      rw [hstep, Option.bind_some] at hrun
      simp only [QFTCircuit.toCircuit_cons, Circuit.eval_cons]
      have hgate : g.toPlacedGate.eval (concretizeState s) = concretizeState s₁ := by
        cases g with
        | hadamard t =>
          rcases (stepAbstractGate_hadamard_eq_some_iff s s₁ t).mp hstep with ⟨qc, hst, rfl⟩
          exact eval_hadamard_concretize s t qc hst
        | controlledR n c t hne =>
          rcases (stepAbstractGate_controlledR_eq_some_iff s s₁ c t hne).mp hstep with
            ⟨hnm, qc, qd, hsc, hst, rfl⟩
          exact eval_controlledR_concretize s c t hne qc qd hnm.1 hnm.2 hsc hst
      rw [hgate]
      exact ih s₁ hrun

/-- Exact abstract-to-concrete simulation on computational basis inputs: whenever
`execAbstractCircuit C b = some out`, running the concrete quantum circuit `C.toCircuit` on
`ket b` yields `concretizeData out`. -/
theorem eval_ket_eq_concretizeData {m : ℕ} (C : QFTCircuit m) (b : Fin m → Bool)
    (out : Fin m → BitVec m) (hexec : execAbstractCircuit C b = some out) :
    C.toCircuit.run b = concretizeData out := by
  have hrun := (execAbstractCircuit_eq_some_iff C b out).mp hexec
  rw [Circuit.run, ← concretizeState_init b, eval_runAbstractGates_concretize C _ _ hrun]
  rfl

private theorem sqrt_two_pow (m : ℕ) : (Real.sqrt 2) ^ m = Real.sqrt (2 ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, Real.sqrt_mul (by positivity)]

/-- Product-state factorization of the Quantum Fourier Transform (`main.tex:202, 405-424`):
concretizing the Property 1 target fractional bit-vectors `qftTarget m · b` yields the exact
bit-reversed QFT image `qftUnitaryRev m (ket b)`. -/
theorem concretizeData_qftTarget_eq_qftUnitaryRev (m : ℕ) (b : Fin m → Bool) :
    concretizeData (fun i ↦ qftTarget m i b) = qftUnitaryRev m (ket b) := by
  ext y
  rw [qftUnitaryRev_ket_apply]
  change (∏ i : Fin m, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if y i then Complex.exp (2 * π * Complex.I * ((qftTarget m i b).toNat : ℂ) / (2 ^ m : ℂ))
        else 1)) = _
  rw [Finset.prod_mul_distrib]
  have hnorm : (∏ _i : Fin m, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = ((Real.sqrt (2 ^ m) : ℂ))⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Complex.ofReal_pow, inv_pow, sqrt_two_pow, Complex.ofReal_inv]
  have hexp_term : ∀ i : Fin m,
      (if y i then Complex.exp (2 * π * Complex.I * ((qftTarget m i b).toNat : ℂ) / (2 ^ m : ℂ))
        else 1) =
      Complex.exp (2 * π * Complex.I *
        (((y i).toNat * (qftTarget m i b).toNat : ℕ) : ℂ) / (2 ^ m : ℂ)) := by
    intro i
    cases y i <;> simp
  rw [hnorm, prod_congr rfl (fun i _ ↦ hexp_term i), ← Complex.exp_sum]
  have hsum_arg : (∑ i : Fin m, 2 * (π : ℂ) * Complex.I *
      (((y i).toNat * (qftTarget m i b).toNat : ℕ) : ℂ) / (2 ^ m : ℂ)) =
      2 * (π : ℂ) * Complex.I *
        (((∑ i : Fin m, (y i).toNat * (qftTarget m i b).toNat : ℕ) : ℂ)) / (2 ^ m : ℂ) := by
    simp only [Nat.cast_sum, mul_sum, sum_div]
  rw [hsum_arg]
  conv_rhs => rw [div_eq_inv_mul]
  congr 1
  have hmod : (∑ i : Fin m, (y i).toNat * (qftTarget m i b).toNat) % 2 ^ m =
      (bitsToBigEndian b * (∑ i : Fin m, (y i).toNat * 2 ^ i.val)) % 2 ^ m := by
    have hprod_eq : bitsToBigEndian b * (∑ i : Fin m, (y i).toNat * 2 ^ i.val) =
        (∑ i : Fin m, (y i).toNat * (qftTarget m i b).toNat) +
          2 ^ m * (∑ i : Fin m, ∑ j : Fin m,
            if j.val < i.val then
              (y i).toNat * (b j).toNat * 2 ^ (i.val - j.val - 1)
            else 0) := by
      have hlhs : bitsToBigEndian b * (∑ i : Fin m, (y i).toNat * 2 ^ i.val) =
          ∑ i : Fin m, ∑ j : Fin m,
            (y i).toNat * (b j).toNat * 2 ^ (m - 1 - j.val + i.val) := by
        rw [bitsToBigEndian_eq_sum, Finset.sum_mul_sum, Finset.sum_comm]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]
        ring
      have hrhs1 : (∑ i : Fin m, (y i).toNat * (qftTarget m i b).toNat) =
          ∑ i : Fin m, ∑ j : Fin m,
            if i.val ≤ j.val then
              (y i).toNat * (b j).toNat * 2 ^ (m - 1 - (j.val - i.val))
            else 0 := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [toNat_qftTarget, Finset.mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · ring
        · ring
      rw [hlhs, hrhs1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i.val ≤ j.val
      · have hnotlt : ¬ j.val < i.val := by omega
        have hexp : m - 1 - j.val + i.val = m - 1 - (j.val - i.val) := by omega
        simp [hij, hnotlt, hexp]
      · have hlt : j.val < i.val := by omega
        have hexp : m - 1 - j.val + i.val = m + (i.val - j.val - 1) := by omega
        simp only [hij, ↓reduceIte, hlt, zero_add, hexp, pow_add]
        ring
    rw [hprod_eq, Nat.add_mul_mod_self_left]
  rw [← exp_phase_mod, hmod, exp_phase_mod]
  congr 1
  push_cast
  ring

/-- Concretization on all-`data` phase vectors is injective: equal Hilbert-space product states
force identical fractional bit-vectors on every qubit. -/
theorem concretizeData_injective {m : ℕ} : Function.Injective (@concretizeData m) := by
  intro v₁ v₂ h
  funext i
  let y : Fin m → Bool := fun j ↦ decide (j = i)
  have hy := congrFun (congrArg WithLp.ofLp h) y
  change (∏ j : Fin m, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if y j then Complex.exp (2 * π * Complex.I * ((v₁ j).toNat : ℂ) / (2 ^ m : ℂ)) else 1)) =
    ∏ j : Fin m, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if y j then Complex.exp (2 * π * Complex.I * ((v₂ j).toNat : ℂ) / (2 ^ m : ℂ)) else 1)
    at hy
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hy
  have hnorm_ne : (∏ _j : Fin m, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
    exact pow_ne_zero m hsq
  have hprod_eq := mul_left_cancel₀ hnorm_ne hy
  have hsingle (v : Fin m → BitVec m) :
      (∏ j : Fin m,
        if y j then Complex.exp (2 * π * Complex.I * ((v j).toNat : ℂ) / (2 ^ m : ℂ)) else 1) =
      Complex.exp (2 * π * Complex.I * ((v i).toNat : ℂ) / (2 ^ m : ℂ)) := by
    rw [Finset.prod_eq_single i]
    · simp [y]
    · intro j _ hji
      simp [y, hji]
    · intro hmem
      exact absurd (mem_univ i) hmem
  rw [hsingle v₁, hsingle v₂, Complex.exp_eq_exp_iff_exists_int] at hprod_eq
  rcases hprod_eq with ⟨k, hk⟩
  have h2piI : (2 : ℂ) * (π : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hdiff : ((v₁ i).toNat : ℂ) = ((v₂ i).toNat : ℂ) + (k : ℂ) * (2 ^ m : ℂ) := by
    have hk' : (2 * (π : ℂ) * Complex.I) * (((v₁ i).toNat : ℂ) / (2 ^ m : ℂ)) =
        (2 * (π : ℂ) * Complex.I) * (((v₂ i).toNat : ℂ) / (2 ^ m : ℂ) + (k : ℂ)) := by
      calc (2 * (π : ℂ) * Complex.I) * (((v₁ i).toNat : ℂ) / (2 ^ m : ℂ))
          = 2 * (π : ℂ) * Complex.I * ((v₁ i).toNat : ℂ) / (2 ^ m : ℂ) := by ring
        _ = 2 * (π : ℂ) * Complex.I * ((v₂ i).toNat : ℂ) / (2 ^ m : ℂ) +
              (k : ℂ) * (2 * (π : ℂ) * Complex.I) := hk
        _ = (2 * (π : ℂ) * Complex.I) * (((v₂ i).toNat : ℂ) / (2 ^ m : ℂ) + (k : ℂ)) := by ring
    have hdiv := mul_left_cancel₀ h2piI hk'
    have hmul := congrArg (fun z : ℂ ↦ z * (2 ^ m : ℂ)) hdiv
    rw [div_mul_cancel₀ _ h2m, add_mul, div_mul_cancel₀ _ h2m] at hmul
    exact hmul
  have hint : ((v₁ i).toNat : ℤ) = ((v₂ i).toNat : ℤ) + k * ((2 ^ m : ℕ) : ℤ) := by
    exact_mod_cast hdiff
  have hlt1 : ((v₁ i).toNat : ℤ) < ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast (v₁ i).isLt
  have hlt2 : ((v₂ i).toNat : ℤ) < ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast (v₂ i).isLt
  have hpos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
  have hk0 : k = 0 := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with hneg | hgt
    · have : k ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
  have hnat : (v₁ i).toNat = (v₂ i).toNat := by
    rw [hk0, zero_mul, add_zero] at hint
    exact_mod_cast hint
  exact BitVec.eq_of_toNat_eq hnat

/-- **Theorem 1 (Soundness of Rotational Abstractions, `main.tex:123, 431, 662-666`)**:
if a `QFTCircuit m` passes rotational-abstraction verification (no type error and satisfies
Property 1), then its Hilbert-space unitary operator equals `qftUnitaryRev m` on all quantum
states in `Qubits m`. -/
theorem soundness_of_passesVerification {m : ℕ} {C : QFTCircuit m}
    (hpass : PassesVerification C) :
    C.toCircuit.eval = qftUnitaryRev m := by
  rw [passesVerification_iff] at hpass
  refine eval_eq_of_eq_on_ket C.toCircuit.eval (qftUnitaryRev m) fun b ↦ ?_
  have hrun := eval_ket_eq_concretizeData C b (fun i ↦ qftTarget m i b) (hpass b)
  rw [Circuit.run] at hrun
  rw [hrun, concretizeData_qftTarget_eq_qftUnitaryRev]

/-- **Theorem 1 (QFT-Rotational Abstraction Correctness, contrapositive form,
`main.tex:662-666`)**: if a QFT circuit `C` has a functional error (`C.toCircuit.eval ≠
qftUnitaryRev m`), then verification of the abstracted circuit either generates a type error
(`¬ WellTypedCircuit C`) or does not satisfy Property 1. -/
theorem theorem1_functional_error_detected {m : ℕ} {C : QFTCircuit m}
    (herr : C.toCircuit.eval ≠ qftUnitaryRev m) :
    ¬ WellTypedCircuit C ∨
      ∃ out : Fin m → (Fin m → Bool) → BitVec m,
        (∀ b, execAbstractCircuit C b = some fun i ↦ out i b) ∧ ¬ SatisfiesProperty1 out := by
  by_cases hwt : WellTypedCircuit C
  · right
    have hsome : ∀ b : Fin m → Bool, (execAbstractCircuit C b).isSome :=
      fun b ↦ (execAbstractCircuit_isSome_iff_wellTyped C b).mpr hwt
    let out : Fin m → (Fin m → Bool) → BitVec m :=
      fun i b ↦ (execAbstractCircuit C b).get (hsome b) i
    refine ⟨out, fun b ↦ (Option.some_get (hsome b)).symm, fun hprop ↦ herr ?_⟩
    apply soundness_of_passesVerification
    rw [passesVerification_iff]
    intro b
    rw [(Option.some_get (hsome b)).symm]
    congr 1
    funext i
    exact (satisfiesProperty1_iff out).mp hprop b i
  · exact Or.inl hwt

/-- **Completeness on well-typed circuits (`main.tex:634-637`)**:
a statically well-typed `QFTCircuit m` passes rotational-abstraction verification iff its
Hilbert-space unitary operator equals `qftUnitaryRev m`. -/
theorem passesVerification_iff_eval_eq_of_wellTyped {m : ℕ} {C : QFTCircuit m}
    (hwt : WellTypedCircuit C) :
    PassesVerification C ↔ C.toCircuit.eval = qftUnitaryRev m := by
  constructor
  · exact soundness_of_passesVerification
  · intro heval
    rw [passesVerification_iff]
    intro b
    have hsome : (execAbstractCircuit C b).isSome :=
      (execAbstractCircuit_isSome_iff_wellTyped C b).mpr hwt
    let out := (execAbstractCircuit C b).get hsome
    have hout : execAbstractCircuit C b = some out := (Option.some_get hsome).symm
    have hrun := eval_ket_eq_concretizeData C b out hout
    rw [Circuit.run, heval, ← concretizeData_qftTarget_eq_qftUnitaryRev] at hrun
    have heq : out = fun i ↦ qftTarget m i b := concretizeData_injective hrun.symm
    rw [hout, heq]

/-- Stage `i` of the canonical `m`-qubit QFT circuit (`main.tex:238-245`):
Hadamard on qubit `i`, followed by controlled-`R_{j - i + 1}` gates controlled by qubits
`j = i + 1, …, m - 1` acting on qubit `i`. -/
def qftWireStage (m : ℕ) (i : Fin m) : QFTCircuit m :=
  .hadamard i :: (List.finRange m).filterMap fun j ↦
    if h : i.val < j.val then
      some (.controlledR (j.val - i.val + 1) j i (by intro heq; subst heq; omega))
    else
      none

/-- The canonical `m`-qubit QFT circuit (`main.tex:238-245`, Table 1): concatenating
`qftWireStage m i` for `i = 0, …, m - 1`. -/
def qftCircuit (m : ℕ) : QFTCircuit m :=
  (List.finRange m).flatMap (qftWireStage m)

private theorem length_filterMap_gt (m k : ℕ) :
    ((List.finRange m).filterMap fun j : Fin m ↦
      if k < j.val then some j else none).length = m - (k + 1) := by
  have h1 : ∀ l : List (Fin m),
      (l.filterMap fun j : Fin m ↦ if k < j.val then some j else none) =
        l.filter (fun j : Fin m ↦ decide (k < j.val)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      by_cases ha : k < a.val
      · simp [ha, ih]
      · simp [ha, ih]
  rw [h1]
  have hcard : ((List.finRange m).filter (fun j : Fin m ↦ decide (k < j.val))).length =
      (univ.filter (fun j : Fin m ↦ k < j.val)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1
    ext j
    simp
  rw [hcard]
  have hbij : (univ.filter (fun j : Fin m ↦ k < j.val)).card = (Finset.Ico (k + 1) m).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      simp only [mem_Ico]
      exact ⟨hj, j.isLt⟩
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro n hn
      simp only [mem_Ico] at hn
      refine ⟨⟨n, hn.2⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      omega
  rw [hbij, Nat.card_Ico]

/-- Stage `i` of `qftCircuit m` has `m - i` gates (one Hadamard and `m - 1 - i` controlled
rotations). -/
theorem qftWireStage_length (m : ℕ) (i : Fin m) :
    (qftWireStage m i).length = m - i.val := by
  have hlen : ∀ l : List (Fin m),
      (l.filterMap fun j : Fin m ↦
        if h : i.val < j.val then
          some (QFTGate.controlledR (j.val - i.val + 1) j i (by intro heq; subst heq; omega))
        else none).length =
      (l.filterMap fun j : Fin m ↦
        if i.val < j.val then some j else none).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filterMap_cons]
      by_cases ha : i.val < a.val
      · simp only [ha, ↓reduceDIte, ↓reduceIte, List.length_cons, ih]
      · simp only [ha, ↓reduceDIte, ↓reduceIte, ih]
  rw [qftWireStage, List.length_cons, hlen, length_filterMap_gt]
  omega

private theorem two_mul_sum_succ (m : ℕ) :
    2 * (∑ i : Fin m, (i.val + 1)) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, mul_add]
    have hcast : (∑ x : Fin k, ((x.castSucc : Fin (k + 1)).val + 1)) =
        ∑ x : Fin k, (x.val + 1) :=
      sum_congr rfl fun _ _ ↦ rfl
    rw [hcast, ih]
    ring

/-- Gate count of `qftCircuit m` (`main.tex` Table 1): `m * (m + 1) / 2` gates
(e.g. `136` for `m = 16`, `528` for `m = 32`, `50,005,000` for `m = 10,000`). -/
theorem qftCircuit_length (m : ℕ) : (qftCircuit m).length = m * (m + 1) / 2 := by
  rw [qftCircuit, List.length_flatMap]
  have hsum : ((List.finRange m).map (fun i ↦ (qftWireStage m i).length)).sum =
      ∑ i : Fin m, (m - i.val) := by
    rw [← Fin.sum_univ_def]
    refine sum_congr rfl fun i _ ↦ qftWireStage_length m i
  rw [hsum]
  have hrev : (∑ i : Fin m, (m - i.val)) = ∑ i : Fin m, (i.val + 1) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [hrev]
  have h2 := two_mul_sum_succ m
  omega

private def stageAbstractState (m : ℕ) (b : Fin m → Bool) (k : ℕ) : Fin m → AbstractWire m :=
  fun j ↦ if j.val < k then .data (qftTarget m j b) else .ctrl (b j)

private theorem runAbstractGates_qftRots (m : ℕ) (i : Fin m) (b : Fin m → Bool)
    (l : List (Fin m)) (s : Fin m → AbstractWire m) (qd : BitVec m)
    (hs_t : s i = .data qd)
    (hs_ctrl : ∀ j ∈ l, i.val < j.val → s j = .ctrl (b j)) :
    runAbstractGates s (l.filterMap fun j ↦
      if h : i.val < j.val then
        some (.controlledR (j.val - i.val + 1) j i (by intro heq; subst heq; omega))
      else none) =
      some (Function.update s i (.data (qd +
        BitVec.ofNat m (l.map fun j ↦
          if i.val < j.val then (b j).toNat * 2 ^ (m - 1 - (j.val - i.val)) else 0).sum))) := by
  induction l generalizing s qd with
  | nil =>
    simp only [List.filterMap_nil, runAbstractGates_nil, List.map_nil, List.sum_nil,
      Option.some.injEq]
    have hzero : qd + BitVec.ofNat m 0 = qd := BitVec.add_zero qd
    rw [hzero]
    funext j
    by_cases hji : j = i
    · subst hji; simp [hs_t]
    · simp [hji]
  | cons a tl ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    split_ifs with ha
    · have hsa : s a = .ctrl (b a) := hs_ctrl a (by simp) ha
      have hnm : 1 ≤ a.val - i.val + 1 ∧ a.val - i.val + 1 ≤ m := by omega
      have hstep := stepAbstractGate_controlledR_ctrl_data s a i
        (by intro heq; subst heq; omega) (b a) qd hnm.1 hnm.2 hsa hs_t
      rw [runAbstractGates_cons, hstep, Option.bind_some]
      have hih := ih (Function.update s i (.data (absR m (a.val - i.val + 1) (b a) qd)))
        (absR m (a.val - i.val + 1) (b a) qd) (by simp)
        (fun j hj hlt ↦ by
          have hji : j ≠ i := by intro heq; subst heq; omega
          rw [Function.update_of_ne hji]
          exact hs_ctrl j (by simp [hj]) hlt)
      rw [hih, Option.some.injEq]
      funext j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, AbstractWire.data.injEq]
        apply BitVec.eq_of_toNat_eq
        have hsub : m - (a.val - j.val + 1) = m - 1 - (a.val - j.val) := by omega
        cases hba : b a
        · simp [absR_false, BitVec.toNat_add, BitVec.toNat_ofNat]
        · simp only [absR_true, Bool.toNat_true, one_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
            toNat_rotMask hnm.1 hnm.2, hsub, Nat.add_mod_mod, Nat.mod_add_mod,
            Nat.add_assoc]
      · simp [hji]
    · simp only [zero_add]
      exact ih s qd hs_t (fun j hj hlt ↦ hs_ctrl j (by simp [hj]) hlt)

private theorem runAbstractGates_qftWireStage (m : ℕ) (b : Fin m → Bool) (i : Fin m) :
    runAbstractGates (stageAbstractState m b i.val) (qftWireStage m i) =
      some (stageAbstractState m b (i.val + 1)) := by
  have hm : 0 < m := Fin.pos i
  rw [qftWireStage, runAbstractGates_cons]
  have hsi : stageAbstractState m b i.val i = .ctrl (b i) := by
    simp [stageAbstractState]
  have hstep := stepAbstractGate_hadamard_ctrl (stageAbstractState m b i.val) i (b i) hsi
  rw [hstep, Option.bind_some]
  have hrots := runAbstractGates_qftRots m i b (List.finRange m)
    (Function.update (stageAbstractState m b i.val) i (.data (absH m (b i)))) (absH m (b i))
    (by simp)
    (fun j _ hlt ↦ by
      have hji : j ≠ i := by intro heq; subst heq; omega
      have hnotlt : ¬ j.val < i.val := by omega
      simp [Function.update_of_ne hji, stageAbstractState, hnotlt])
  rw [hrots, Option.some.injEq]
  funext j
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, stageAbstractState, Nat.lt_add_one, ↓reduceIte,
      AbstractWire.data.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, toNat_absH hm, toNat_qftTarget]
    have hsum_list : ((List.finRange m).map fun k : Fin m ↦
        if j.val < k.val then (b k).toNat * 2 ^ (m - 1 - (k.val - j.val)) else 0).sum =
        ∑ k : Fin m, if j.val < k.val then (b k).toNat * 2 ^ (m - 1 - (k.val - j.val)) else 0 :=
      (Fin.sum_univ_def _).symm
    rw [hsum_list]
    have hsplit : (∑ k : Fin m,
        if j.val ≤ k.val then (b k).toNat * 2 ^ (m - 1 - (k.val - j.val)) else 0) =
        (if b j then 2 ^ (m - 1) else 0) +
          ∑ k : Fin m,
            if j.val < k.val then (b k).toNat * 2 ^ (m - 1 - (k.val - j.val)) else 0 := by
      rw [← Finset.add_sum_erase univ _ (mem_univ j)]
      have hdiag : (if j.val ≤ j.val then (b j).toNat * 2 ^ (m - 1 - (j.val - j.val)) else 0) =
          if b j then 2 ^ (m - 1) else 0 := by
        cases b j <;> simp
      rw [hdiag]
      congr 1
      rw [← Finset.add_sum_erase univ
        (fun k : Fin m ↦ if j.val < k.val then (b k).toNat * 2 ^ (m - 1 - (k.val - j.val)) else 0)
        (mem_univ j)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hiff : j.val ≤ k.val ↔ j.val < k.val := by
        constructor
        · intro hle
          have hne : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
          omega
        · omega
      exact if_congr hiff rfl rfl
    have hlt : (if b j then 2 ^ (m - 1) else 0) +
        (∑ k : Fin m, if j.val < k.val then (b k).toNat * 2 ^ (m - 1 - (k.val - j.val)) else 0) <
        2 ^ m := by
      rw [← hsplit, ← toNat_qftTarget]
      exact (qftTarget m j b).isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_eq_of_lt hlt, hsplit]
  · simp only [Function.update_of_ne hji, stageAbstractState]
    have hiff : j.val < i.val ↔ j.val < i.val + 1 := by
      have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
      omega
    exact if_congr hiff rfl rfl

private theorem runAbstractGates_qftCircuit_prefix (m : ℕ) (b : Fin m → Bool) :
    ∀ k (_ : k ≤ m),
      runAbstractGates (stageAbstractState m b 0)
        (((List.finRange m).take k).flatMap (qftWireStage m)) =
      some (stageAbstractState m b k)
  | 0, _ => by simp
  | k + 1, hk => by
    have htake : (List.finRange m).take (k + 1) =
        (List.finRange m).take k ++ [⟨k, hk⟩] := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hk, Nat.min_eq_left (Nat.le_of_succ_le hk)]
      · intro n h1 h2
        by_cases hnk : n < k
        · have hlen : n < ((List.finRange m).take k).length := by
            simp [Nat.min_eq_left (Nat.le_of_succ_le hk), hnk]
          rw [List.getElem_append_left hlen]
          simp
        · have hne : n = k := by
            simp only [List.length_take, List.length_finRange, Nat.min_eq_left hk] at h1
            omega
          subst hne
          simp [List.getElem_append_right, Nat.min_eq_left (Nat.le_of_succ_le hk)]
    rw [htake, List.flatMap_append, List.flatMap_singleton, runAbstractGates_append,
      runAbstractGates_qftCircuit_prefix m b k (Nat.le_of_succ_le hk), Option.bind_some]
    exact runAbstractGates_qftWireStage m b ⟨k, hk⟩

/-- The canonical `m`-qubit QFT circuit executes without type errors and satisfies Property 1
for every `m : ℕ` (`main.tex:238-245, 405-424`). -/
theorem qftCircuit_passesVerification (m : ℕ) : PassesVerification (qftCircuit m) := by
  rw [passesVerification_iff]
  intro b
  rw [execAbstractCircuit_eq_some_iff]
  have h0 : (fun i : Fin m ↦ AbstractWire.ctrl (b i)) = stageAbstractState m b 0 := by
    funext i; simp [stageAbstractState]
  have hm : stageAbstractState m b m = fun i ↦ AbstractWire.data (qftTarget m i b) := by
    funext i; simp [stageAbstractState, i.isLt]
  have htake : (List.finRange m).take m = List.finRange m := by simp
  have hpref := runAbstractGates_qftCircuit_prefix m b m le_rfl
  rw [htake, ← h0, hm] at hpref
  exact hpref

/-- The canonical `m`-qubit QFT circuit is statically well-typed. -/
theorem qftCircuit_wellTyped (m : ℕ) : WellTypedCircuit (qftCircuit m) :=
  (qftCircuit_passesVerification m).wellTyped

/-- The canonical `m`-qubit QFT circuit implements the exact bit-reversed Quantum Fourier Transform
unitary operator `qftUnitaryRev m` on `Qubits m` (`main.tex:238-245`). -/
theorem qftCircuit_eval_eq_qftUnitaryRev (m : ℕ) :
    (qftCircuit m).toCircuit.eval = qftUnitaryRev m :=
  soundness_of_passesVerification (qftCircuit_passesVerification m)

/-- Joint non-vacuity witness on the paper's running 3-qubit benchmark (`main.tex:209-214,
389-424`): `qftCircuit 3` has `6` gates, is well-typed, passes Property 1, and computes
`qftUnitaryRev 3`. -/
theorem qftCircuit_three_witness :
    (qftCircuit 3).length = 6 ∧
    WellTypedCircuit (qftCircuit 3) ∧
    PassesVerification (qftCircuit 3) ∧
    (qftCircuit 3).toCircuit.eval = qftUnitaryRev 3 :=
  ⟨by rw [qftCircuit_length], qftCircuit_wellTyped 3, qftCircuit_passesVerification 3,
    qftCircuit_eval_eq_qftUnitaryRev 3⟩

end Papers.arxiv_2301_00737
