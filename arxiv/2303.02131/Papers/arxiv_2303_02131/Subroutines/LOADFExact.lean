module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.GateDecomps
public import Papers.arxiv_2303_02131.Subroutines.CopySwap
public import Papers.arxiv_2303_02131.Subroutines.Parallel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A.3 & A.6: Exact Controlled-`LOADF` over `{U(2), CNOT}` (Figs. 7, 10)

This module formalizes:
1. Index-packing helpers `pairP`, `pairK`, `pairIdx` between `Fin (2^m) × Fin (2^r)` and
   `Fin (2^(m + r))`.
2. Controlled complex single-qubit state-preparation circuit `circuitCComplexRot` and its exact
   unitary inverse `circuitCComplexRotInv` over `{U(2), CNOT}` (length `9`).
3. Exact controlled-`LOADF` (`cloadfExactCore`, `cloadfExactCircuit`, `cloadfExactCircuitInv`) over
   `{U(2), CNOT}` with depth `56 * m + 2 * r + 11`, spacetime allocation
   `≤ 8 * m * 2^r + 378 * 2^(m + r)`, exact unitary inverse, and full dirty-qubit preservation
   on `B_1`.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Matrix Real
open scoped Finset

/-! ### 1. Index-Packing Helpers for `Fin (2^(m + r))` -/

/-- Row index `p ∈ Fin (2^m)` of a packed pair index `idx ∈ Fin (2^(m + r))`. -/
@[expose] def pairP (m r : ℕ) (idx : Fin (2 ^ (m + r))) : Fin (2 ^ m) :=
  ⟨idx.val / 2 ^ r, Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.isLt (by rw [Nat.pow_add, mul_comm]))⟩

theorem pairP_val (m r : ℕ) (idx : Fin (2 ^ (m + r))) :
    (pairP m r idx).val = idx.val / 2 ^ r := rfl

/-- Column index `k ∈ Fin (2^r)` of a packed pair index `idx ∈ Fin (2^(m + r))`. -/
@[expose] def pairK (m r : ℕ) (idx : Fin (2 ^ (m + r))) : Fin (2 ^ r) :=
  ⟨idx.val % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩

theorem pairK_val (m r : ℕ) (idx : Fin (2 ^ (m + r))) :
    (pairK m r idx).val = idx.val % 2 ^ r := rfl

/-- Packed index `p * 2^r + k ∈ Fin (2^(m + r))`. -/
@[expose] def pairIdx (m r : ℕ) (p : Fin (2 ^ m)) (k : Fin (2 ^ r)) : Fin (2 ^ (m + r)) :=
  ⟨p.val * 2 ^ r + k.val, by
    have hp : p.val + 1 ≤ 2 ^ m := p.isLt
    have h1 : (p.val + 1) * 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.mul_le_mul_right _ hp
    rw [Nat.add_mul, one_mul, ← Nat.pow_add] at h1
    have := k.isLt; omega⟩

theorem pairP_pairIdx (m r : ℕ) (p : Fin (2 ^ m)) (k : Fin (2 ^ r)) :
    pairP m r (pairIdx m r p k) = p :=
  Fin.ext (Nat.div_eq_of_lt_le (by dsimp [pairIdx]; omega)
    (by dsimp [pairIdx]; rw [Nat.add_mul, one_mul]; have := k.isLt; omega))

theorem pairK_pairIdx (m r : ℕ) (p : Fin (2 ^ m)) (k : Fin (2 ^ r)) :
    pairK m r (pairIdx m r p k) = k := Fin.ext (by
  dsimp [pairK, pairIdx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt])

theorem pairIdx_pairP_pairK (m r : ℕ) (idx : Fin (2 ^ (m + r))) :
    pairIdx m r (pairP m r idx) (pairK m r idx) = idx := Fin.ext (by
  dsimp [pairIdx, pairP, pairK]; rw [mul_comm]; exact Nat.div_add_mod idx.val (2 ^ r))

/-! ### 2. Exact Controlled Complex Rotation over `{U(2), CNOT}` (Length 9) -/

/-- Single-qubit phase gate `P(α) = diag(1, e^{iα})`. -/
noncomputable def gatePhase1 (α : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * (α : ℂ)) else 1
      else 0, by
    have hmul : Complex.exp (Complex.I * (α : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (α : ℂ))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (α : ℂ) + (starRingEnd ℂ) (Complex.I * (α : ℂ)) = 0 := by
        simp [Complex.conj_ofReal]
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let e1 : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun v => v 0, invFun := fun b _ => b,
        left_inv := fun v => funext fun i => by rw [Fin.eq_zero i], right_inv := fun _ => rfl }
    rw [← Fintype.sum_equiv e1.symm _ _ (fun _ => rfl), Fintype.sum_bool]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr heq rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [e1, hmul]⟩

@[simp]
theorem gatePhase1_apply (α : ℝ) (y x : Fin 1 → Bool) :
    (gatePhase1 α : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * (α : ℂ)) else 1
      else 0 := by
  unfold gatePhase1; rfl

/-- Controlled-`R_z(α)` circuit over `{U(2), CNOT}` (length 4). -/
@[expose] noncomputable def circuitCRz {n : ℕ} (α : ℝ) (a b : Fin n) (hab : a ≠ b) : Circuit n :=
  [place2 Gate.cnot a b hab, place1 (gateRz (-α / 2)) b,
   place2 Gate.cnot a b hab, place1 (gateRz (α / 2)) b]

theorem circuitCRz_isOver_U2CNOT {n : ℕ} (α : ℝ) (a b : Fin n) (hab : a ≠ b) :
    Circuit.IsOver gateSetU2CNOT (circuitCRz α a b hab) := by
  intro g hg
  simp only [circuitCRz, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact cnot_mem_gateSetU2CNOT
  · exact mem_gateSetU2CNOT_single _
  · exact cnot_mem_gateSetU2CNOT
  · exact mem_gateSetU2CNOT_single _

theorem circuitCRz_eval_ket {n : ℕ} (α : ℝ) (a b : Fin n) (hab : a ≠ b) (x : Fin n → Bool) :
    Circuit.eval (circuitCRz α a b hab) (ket x) =
      (if x a then
        if x b then Complex.exp (Complex.I * (α / 2 : ℝ))
        else Complex.exp (-Complex.I * (α / 2 : ℝ))
      else 1) • ket x := by
  have hRz (γ : ℝ) (z : Fin n → Bool) :
      (place1 (gateRz γ) b).eval (ket z) =
        (if z b then Complex.exp (Complex.I * (γ / 2 : ℝ))
         else Complex.exp (-Complex.I * (γ / 2 : ℝ))) • ket z :=
    place1_diag_eval_ket (gateRz γ)
      (fun c => if c then Complex.exp (Complex.I * (γ / 2 : ℝ))
        else Complex.exp (-Complex.I * (γ / 2 : ℝ)))
      (fun y w => gateRz_apply γ y w) b z
  simp only [circuitCRz, Circuit.eval_cons, Circuit.eval_nil, place2_cnot_eval_ket, hRz,
    map_smul, smul_smul, Function.update_self, Function.update_of_ne hab, Function.update_idem]
  have hx : (x b ^^ x a ^^ x a) = x b := by cases x a <;> cases x b <;> rfl
  rw [hx, Function.update_eq_self]
  congr 1
  cases x a <;> cases x b <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add]
  · rw [← Complex.exp_zero]; congr 1; push_cast; ring
  · rw [← Complex.exp_zero]; congr 1; push_cast; ring
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Controlled complex single-qubit rotation `|1⟩|0⟩ ↦ |1⟩(e^{iφ₀}cos(θ/2)|0⟩ +
e^{iφ₁}sin(θ/2)|1⟩)` over `{U(2), CNOT}` (length `9`). Leaves `|0, b⟩` completely fixed. -/
@[expose] noncomputable def circuitCComplexRot {n : ℕ} (θ φ₀ φ₁ : ℝ) (a b : Fin n) (hab : a ≠ b) :
    Circuit n :=
  circuitCRy θ a b hab ++ circuitCRz (φ₁ - φ₀) a b hab ++
    [place1 (gatePhase1 ((φ₀ + φ₁) / 2)) a]

/-- Exact unitary inverse of `circuitCComplexRot θ φ₀ φ₁ a b hab` over `{U(2), CNOT}`
(length `9`). -/
@[expose] noncomputable def circuitCComplexRotInv {n : ℕ} (θ φ₀ φ₁ : ℝ) (a b : Fin n)
    (hab : a ≠ b) : Circuit n :=
  [place1 (gatePhase1 (-((φ₀ + φ₁) / 2))) a] ++ circuitCRz (-(φ₁ - φ₀)) a b hab ++
    circuitCRy (-θ) a b hab

theorem circuitCComplexRot_length {n : ℕ} (θ φ₀ φ₁ : ℝ) (a b : Fin n) (hab : a ≠ b) :
    (circuitCComplexRot θ φ₀ φ₁ a b hab).length = 9 := rfl

theorem circuitCComplexRotInv_length {n : ℕ} (θ φ₀ φ₁ : ℝ) (a b : Fin n) (hab : a ≠ b) :
    (circuitCComplexRotInv θ φ₀ φ₁ a b hab).length = 9 := rfl

theorem circuitCComplexRot_isOver_U2CNOT {n : ℕ} (θ φ₀ φ₁ : ℝ) (a b : Fin n) (hab : a ≠ b) :
    Circuit.IsOver gateSetU2CNOT (circuitCComplexRot θ φ₀ φ₁ a b hab) := by
  intro g hg
  simp only [circuitCComplexRot, List.mem_append, List.mem_singleton] at hg
  rcases hg with (h | h) | rfl
  · exact circuitCRy_isOver_U2CNOT θ a b hab g h
  · exact circuitCRz_isOver_U2CNOT (φ₁ - φ₀) a b hab g h
  · exact mem_gateSetU2CNOT_single _

theorem circuitCComplexRotInv_isOver_U2CNOT {n : ℕ} (θ φ₀ φ₁ : ℝ) (a b : Fin n) (hab : a ≠ b) :
    Circuit.IsOver gateSetU2CNOT (circuitCComplexRotInv θ φ₀ φ₁ a b hab) := by
  intro g hg
  simp only [circuitCComplexRotInv, List.mem_append, List.mem_singleton] at hg
  rcases hg with (rfl | h) | h
  · exact mem_gateSetU2CNOT_single _
  · exact circuitCRz_isOver_U2CNOT (-(φ₁ - φ₀)) a b hab g h
  · exact circuitCRy_isOver_U2CNOT (-θ) a b hab g h

theorem circuitCComplexRot_eval_ket {n : ℕ} (θ φ₀ φ₁ : ℝ) (a b : Fin n) (hab : a ≠ b)
    (x : Fin n → Bool) :
    Circuit.eval (circuitCComplexRot θ φ₀ φ₁ a b hab) (ket x) =
      if x a then
        if x b then
          (-Complex.exp (Complex.I * (φ₀ : ℂ)) * (Real.sin (θ / 2) : ℂ)) •
            ket (Function.update x b false) +
          (Complex.exp (Complex.I * (φ₁ : ℂ)) * (Real.cos (θ / 2) : ℂ)) •
            ket (Function.update x b true)
        else
          (Complex.exp (Complex.I * (φ₀ : ℂ)) * (Real.cos (θ / 2) : ℂ)) •
            ket (Function.update x b false) +
          (Complex.exp (Complex.I * (φ₁ : ℂ)) * (Real.sin (θ / 2) : ℂ)) •
            ket (Function.update x b true)
      else ket x := by
  have hP (γ : ℝ) (z : Fin n → Bool) :
      (place1 (gatePhase1 γ) a).eval (ket z) =
        (if z a then Complex.exp (Complex.I * (γ : ℂ)) else 1) • ket z :=
    place1_diag_eval_ket (gatePhase1 γ)
      (fun c => if c then Complex.exp (Complex.I * (γ : ℂ)) else 1)
      (fun y w => gatePhase1_apply γ y w) a z
  have hCRy (z : Fin n → Bool) :
      Circuit.eval (circuitCRy θ a b hab) (ket z) =
        if z a then (place1 (gateRy θ) b).eval (ket z) else ket z := by
    have hm : Circuit.eval (circuitCRy θ a b hab) (ket z) =
        (place2 (gateCRy θ) a b hab).eval (ket z) := by
      simp [Circuit.eval, PlacedGate.eval, circuitCRy_matrix]
    rw [hm, place2_gateCRy_eval_ket]
  have h0 : Complex.exp (-Complex.I * (((φ₁ - φ₀) / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((φ₀ + φ₁) / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φ₀ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : Complex.exp (Complex.I * (((φ₁ - φ₀) / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((φ₀ + φ₁) / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φ₁ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [circuitCComplexRot, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, hCRy]
  cases hxa : x a
  · simp only [Bool.false_eq_true, ↓reduceIte, circuitCRz_eval_ket, hxa, one_smul, hP]
  · simp only [↓reduceIte, place1_gateRy_eval_ket]
    cases hxb : x b <;>
      simp only [map_add, map_smul, circuitCRz_eval_ket, hP, Function.update_of_ne hab,
        Function.update_self, hxa, ↓reduceIte, Bool.false_eq_true, smul_smul]
    · congr 1
      · congr 1; rw [mul_assoc, h0, mul_comm]
      · congr 1; rw [mul_assoc, h1, mul_comm]
    · congr 1
      · congr 1; rw [mul_assoc, h0]; ring
      · congr 1; rw [mul_assoc, h1, mul_comm]

theorem circuitCComplexRotInv_cancel {n : ℕ} (θ φ₀ φ₁ : ℝ) (a b : Fin n) (hab : a ≠ b)
    (ψ : Qubits n) :
    Circuit.eval (circuitCComplexRotInv θ φ₀ φ₁ a b hab)
      (Circuit.eval (circuitCComplexRot θ φ₀ φ₁ a b hab) ψ) = ψ := by
  have hP_inv (γ : ℝ) (φ : Qubits n) :
      Circuit.eval [place1 (gatePhase1 (-γ)) a]
        (Circuit.eval [place1 (gatePhase1 γ) a] φ) = φ := by
    refine Circuit.eval_inv_of_ket _ _ (fun x => ?_) φ
    have hP (α : ℝ) : (place1 (gatePhase1 α) a).eval (ket x) =
        (if x a then Complex.exp (Complex.I * (α : ℂ)) else 1) • ket x :=
      place1_diag_eval_ket (gatePhase1 α)
        (fun c => if c then Complex.exp (Complex.I * (α : ℂ)) else 1)
        (fun y w => gatePhase1_apply α y w) a x
    simp only [Circuit.eval_cons, Circuit.eval_nil, hP, map_smul, smul_smul]
    cases x a <;> simp [← Complex.exp_add]
  have hRz_inv (α : ℝ) (φ : Qubits n) :
      Circuit.eval (circuitCRz (-α) a b hab) (Circuit.eval (circuitCRz α a b hab) φ) = φ := by
    refine Circuit.eval_inv_of_ket _ _ (fun x => ?_) φ
    simp only [circuitCRz_eval_ket, map_smul, smul_smul]
    cases x a <;> cases x b <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, one_smul,
      ← Complex.exp_add]
    · rw [show (-Complex.I * ((α / 2 : ℝ) : ℂ) +
        -Complex.I * (((-α) / 2 : ℝ) : ℂ)) = 0 by push_cast; ring, Complex.exp_zero, one_smul]
    · rw [show (Complex.I * ((α / 2 : ℝ) : ℂ) +
        Complex.I * (((-α) / 2 : ℝ) : ℂ)) = 0 by push_cast; ring, Complex.exp_zero, one_smul]
  have hRy_inv (φ : Qubits n) :
      Circuit.eval (circuitCRy (-θ) a b hab) (Circuit.eval (circuitCRy θ a b hab) φ) = φ := by
    refine Circuit.eval_inv_of_ket _ _ (fun x => ?_) φ
    have hCRy (γ : ℝ) (z : Fin n → Bool) :
        Circuit.eval (circuitCRy γ a b hab) (ket z) =
          if z a then (place1 (gateRy γ) b).eval (ket z) else ket z := by
      have hm : Circuit.eval (circuitCRy γ a b hab) (ket z) =
          (place2 (gateCRy γ) a b hab).eval (ket z) := by
        simp [Circuit.eval, PlacedGate.eval, circuitCRy_matrix]
      rw [hm, place2_gateCRy_eval_ket]
    rw [hCRy θ x]
    cases hxa : x a
    · simp [hCRy, hxa]
    · simp only [↓reduceIte, place1_gateRy_eval_ket]
      have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
      have hcn : Real.cos (-θ / 2) = Real.cos (θ / 2) := by
        rw [show -θ / 2 = -(θ / 2) by ring, Real.cos_neg]
      have hsn : Real.sin (-θ / 2) = -Real.sin (θ / 2) := by
        rw [show -θ / 2 = -(θ / 2) by ring, Real.sin_neg]
      cases hxb : x b <;>
        simp only [map_add, map_smul, hCRy, Function.update_of_ne hab, hxa, ↓reduceIte,
          place1_gateRy_eval_ket, Function.update_self, Function.update_idem, hcn, hsn,
          Bool.false_eq_true]
      · ext y
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          ket_apply, Complex.ofReal_neg]
        have hupd : Function.update x b false = x := by
          rw [← hxb, Function.update_eq_self]
        rw [hupd]
        by_cases hyx : y = x
        · rw [hyx]; simp only [↓reduceIte, mul_one]
          have hyf : x ≠ Function.update x b true := fun h => by
            have := congrFun h b; simp [hxb] at this
          simp only [hyf, ↓reduceIte, mul_zero]; linear_combination hcs
        · simp only [hyx, ↓reduceIte, mul_zero]; ring
      · ext y
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          ket_apply, Complex.ofReal_neg]
        have hupd : Function.update x b true = x := by
          rw [← hxb, Function.update_eq_self]
        rw [hupd]
        by_cases hyx : y = x
        · rw [hyx]; simp only [↓reduceIte, mul_one]
          have hyf : x ≠ Function.update x b false := fun h => by
            have := congrFun h b; simp [hxb] at this
          simp only [hyf, ↓reduceIte, mul_zero]; linear_combination hcs
        · simp only [hyx, ↓reduceIte, mul_zero]; ring
  simp only [circuitCComplexRotInv, circuitCComplexRot, Circuit.eval_append]
  rw [hP_inv, hRz_inv, hRy_inv]

private noncomputable def c2ToSC (C : Circuit 2) (hC : C.IsOver gateSetU2CNOT) :
    SpacetimeCircuit 2 :=
  SpacetimeCircuit.ofCircuit C fun g hg => arity_pos_of_mem_gateSetU2CNOT (hC g hg)

/-! ### 3. Exact Controlled-`LOADF` over `{U(2), CNOT}` -/

/-- Total qubits of exact controlled-`LOADF` (`m` address bits, `2^r` output targets):
`2 * 2^r` `CopySwap` blocks (`2^r` flag blocks `F` + `2^r` target/dirty blocks `B`). -/
@[expose] def loadfExactQubits (m r : ℕ) : ℕ := 2 * 2 ^ r * copySwapQubits m

theorem loadfExactQubits_le (m r : ℕ) : loadfExactQubits m r ≤ 4 * 2 ^ (m + r) := by
  have h1 : copySwapQubits m ≤ 2 * 2 ^ m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  calc loadfExactQubits m r ≤ 2 * 2 ^ r * (2 * 2 ^ m) := Nat.mul_le_mul_left _ h1
    _ = 4 * 2 ^ (m + r) := by rw [Nat.pow_add]; ring

/-- Block embedding of `CopySwap` block `b : Fin (2 * 2^r)` into `loadfExactQubits m r`:
`b < 2^r` is flag block `F_k` (`k = b`); `b ≥ 2^r` is target block `B_k` (`k = b - 2^r`). -/
@[expose] def leBlockEmb (m r : ℕ) (b : Fin (2 * 2 ^ r)) :
    Fin (copySwapQubits m) ↪ Fin (loadfExactQubits m r) where
  toFun w := ⟨b.val * copySwapQubits m + w.val, by
    have hb : b.val + 1 ≤ 2 * 2 ^ r := b.isLt
    have hmul : (b.val + 1) * copySwapQubits m ≤ 2 * 2 ^ r * copySwapQubits m :=
      Nat.mul_le_mul_right _ hb
    simp only [loadfExactQubits]
    rw [Nat.add_mul, one_mul] at hmul; have := w.isLt; omega⟩
  inj' w₁ w₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

theorem leBlockEmb_disjoint (m r : ℕ) (b₁ b₂ : Fin (2 * 2 ^ r)) (hne : b₁ ≠ b₂) :
    Disjoint (Finset.univ.map (leBlockEmb m r b₁)) (Finset.univ.map (leBlockEmb m r b₂)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_map.mp h1 with ⟨w₁, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨w₂, _, hEq⟩
  have hv : b₁.val * copySwapQubits m + w₁.val = b₂.val * copySwapQubits m + w₂.val :=
    (congrArg Fin.val hEq).symm
  have hw1 : w₁.val < copySwapQubits m := w₁.isLt
  have hw2 : w₂.val < copySwapQubits m := w₂.isLt
  have h1' : (b₁.val * copySwapQubits m + w₁.val) / copySwapQubits m = b₁.val :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
  have h2' : (b₂.val * copySwapQubits m + w₂.val) / copySwapQubits m = b₂.val :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
  rw [hv] at h1'
  exact hne (Fin.ext (by omega))

/-- Input address wire `u : Fin m` of exact controlled-`LOADF` (sits at `F`-block `0`). -/
@[expose] def leDWire (m r : ℕ) (u : Fin m) : Fin (loadfExactQubits m r) :=
  leBlockEmb m r ⟨0, by have := Nat.two_pow_pos r; omega⟩
    (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)

/-- Flag wire `(k, p)` of exact controlled-`LOADF`. -/
@[expose] def leFTarg (m r : ℕ) (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
    Fin (loadfExactQubits m r) :=
  leBlockEmb m r ⟨k.val, by have := k.isLt; omega⟩ (csTargWire m p)

/-- Target / dirty wire `(k, p)` of exact controlled-`LOADF` (`p = 0` is clean output `B_0(k)`;
`p > 0` are dirty qubits `B_1(k, p)`). -/
@[expose] def leBTarg (m r : ℕ) (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
    Fin (loadfExactQubits m r) :=
  leBlockEmb m r ⟨2 ^ r + k.val, by have := k.isLt; omega⟩ (csTargWire m p)

private def leCopyEmb (m r : ℕ) (u : Fin m) :
    Fin (2 ^ (r + 1)) ↪ Fin (loadfExactQubits m r) where
  toFun j := leBlockEmb m r ⟨j.val, lt_of_lt_of_le j.isLt (by rw [Nat.pow_succ, mul_comm])⟩
    (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
  inj' j₁ j₂ h := Fin.ext (by
    have hv : j₁.val * copySwapQubits m + (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩).val =
        j₂.val * copySwapQubits m + (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩).val :=
      congrArg Fin.val h
    have hpos : 0 < copySwapQubits m := by
      simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
    exact Nat.eq_of_mul_eq_mul_right hpos (by omega))

private theorem leCopyEmb_disjoint (m r : ℕ) (u₁ u₂ : Fin m) (hne : u₁ ≠ u₂) :
    Disjoint (Finset.univ.map (leCopyEmb m r u₁)) (Finset.univ.map (leCopyEmb m r u₂)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_map.mp h1 with ⟨j₁, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨j₂, _, hEq⟩
  let b₁ : Fin (2 * 2 ^ r) := ⟨j₁.val, lt_of_lt_of_le j₁.isLt (by rw [Nat.pow_succ, mul_comm])⟩
  let b₂ : Fin (2 * 2 ^ r) := ⟨j₂.val, lt_of_lt_of_le j₂.isLt (by rw [Nat.pow_succ, mul_comm])⟩
  have hbj : b₁ = b₂ := by
    by_contra hne_b
    exact Finset.disjoint_left.mp (leBlockEmb_disjoint m r b₁ b₂ hne_b)
      (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hEq⟩)
  have hblk_inj {a b : Fin (2 * 2 ^ r)} {x y : Fin (copySwapQubits m)}
      (hab : a = b) (he : leBlockEmb m r a x = leBlockEmb m r b y) : x = y := by
    subst hab; exact (leBlockEmb m r a).injective he
  have hw := hblk_inj hbj.symm hEq
  exact hne (csAddrWire_inj m hw).1.symm

private def lePairEmb (m r : ℕ) (idx : Fin (2 ^ (m + r))) :
    Fin 2 ↪ Fin (loadfExactQubits m r) where
  toFun j := if j.val = 0 then leFTarg m r (pairK m r idx) (pairP m r idx)
    else leBTarg m r (pairK m r idx) (pairP m r idx)
  inj' j₁ j₂ h := by
    have hne : (⟨(pairK m r idx).val, by have := (pairK m r idx).isLt; omega⟩ : Fin (2 * 2 ^ r)) ≠
      ⟨2 ^ r + (pairK m r idx).val, by have := (pairK m r idx).isLt; omega⟩ := by
      intro hc; have := congrArg Fin.val hc; dsimp at this; omega
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exfalso; dsimp only at h
      exact Finset.disjoint_left.mp (leBlockEmb_disjoint m r _ _ hne)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
    · exfalso; dsimp only at h
      exact Finset.disjoint_left.mp (leBlockEmb_disjoint m r _ _ hne)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, h⟩)
    · rfl

private theorem lePairEmb_disjoint (m r : ℕ) (i₁ i₂ : Fin (2 ^ (m + r))) (hne : i₁ ≠ i₂) :
    Disjoint (Finset.univ.map (lePairEmb m r i₁)) (Finset.univ.map (lePairEmb m r i₂)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_map.mp h1 with ⟨j₁, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨j₂, _, hEq⟩
  have hblock (b₁ b₂ : Fin (2 * 2 ^ r)) (p₁ p₂ : Fin (2 ^ m))
      (he : leBlockEmb m r b₁ (csTargWire m p₁) = leBlockEmb m r b₂ (csTargWire m p₂)) :
      b₁.val = b₂.val ∧ p₁.val = p₂.val := by
    have hb : b₁ = b₂ := by
      by_contra hne_b
      exact Finset.disjoint_left.mp (leBlockEmb_disjoint m r b₁ b₂ hne_b)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, he.symm⟩)
    subst hb
    have hp := (leBlockEmb m r b₁).injective he
    have hpv := congrArg Fin.val hp
    simp only [csTargWire_val] at hpv
    exact ⟨rfl, by omega⟩
  have hmod1 := Nat.mod_lt i₁.val (Nat.two_pow_pos r)
  have hmod2 := Nat.mod_lt i₂.val (Nat.two_pow_pos r)
  fin_cases j₁ <;> fin_cases j₂
  · have ⟨hk, hp⟩ := hblock _ _ _ _ hEq.symm
    have h1 := Nat.div_add_mod i₁.val (2 ^ r)
    have h2 := Nat.div_add_mod i₂.val (2 ^ r)
    simp only [pairP, pairK] at hk hp
    exact hne (Fin.ext (by rw [← h1, ← h2, hp, hk]))
  · have ⟨hk, _⟩ := hblock _ _ _ _ hEq.symm; dsimp only [pairK] at hk; omega
  · have ⟨hk, _⟩ := hblock _ _ _ _ hEq.symm; dsimp only [pairK] at hk; omega
  · have ⟨hk, hp⟩ := hblock _ _ _ _ hEq.symm
    have h1 := Nat.div_add_mod i₁.val (2 ^ r)
    have h2 := Nat.div_add_mod i₂.val (2 ^ r)
    simp only [pairP, pairK] at hk hp
    have hmod_eq : i₁.val % 2 ^ r = i₂.val % 2 ^ r := by omega
    exact hne (Fin.ext (by rw [← h1, ← h2, hp, hmod_eq]))

private noncomputable def leStage1 (m r : ℕ) : SpacetimeCircuit (loadfExactQubits m r) :=
  parallelSpacetimeTight (r + 1)
    (fun u => (copyCircuit (r + 1)).mapWires (leCopyEmb m r u))
    (fun u => Finset.univ.map (leCopyEmb m r u))
    (fun u => wires_mapWires_mem (leCopyEmb m r u) (copyCircuit (r + 1)))
    (leCopyEmb_disjoint m r)

private noncomputable def leStage5 (m r : ℕ) : SpacetimeCircuit (loadfExactQubits m r) :=
  parallelSpacetimeTight (r + 1)
    (fun u => (copyCircuitInv (r + 1)).mapWires (leCopyEmb m r u))
    (fun u => Finset.univ.map (leCopyEmb m r u))
    (fun u => wires_mapWires_mem (leCopyEmb m r u) (copyCircuitInv (r + 1)))
    (leCopyEmb_disjoint m r)

private noncomputable def leStage2 (m r : ℕ) : SpacetimeCircuit (loadfExactQubits m r) :=
  parallelSpacetimeTight (28 * m)
    (fun b => (copySwapCircuit m).mapWires (leBlockEmb m r b))
    (fun b => Finset.univ.map (leBlockEmb m r b))
    (fun b => wires_mapWires_mem (leBlockEmb m r b) (copySwapCircuit m))
    (leBlockEmb_disjoint m r)

private noncomputable def leStage4 (m r : ℕ) : SpacetimeCircuit (loadfExactQubits m r) :=
  parallelSpacetimeTight (28 * m)
    (fun b => (copySwapCircuitInv m).mapWires (leBlockEmb m r b))
    (fun b => Finset.univ.map (leBlockEmb m r b))
    (fun b => wires_mapWires_mem (leBlockEmb m r b) (copySwapCircuitInv m))
    (leBlockEmb_disjoint m r)

private noncomputable def leRot2 (inv : Bool) (par : ℝ × ℝ × ℝ) : SpacetimeCircuit 2 :=
  if inv then
    c2ToSC (circuitCComplexRotInv par.1 par.2.1 par.2.2 0 1 (by decide))
      (circuitCComplexRotInv_isOver_U2CNOT _ _ _ _ _ _)
  else
    c2ToSC (circuitCComplexRot par.1 par.2.1 par.2.2 0 1 (by decide))
      (circuitCComplexRot_isOver_U2CNOT _ _ _ _ _ _)

private noncomputable def leStage3 (m r : ℕ) (inv : Bool)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    SpacetimeCircuit (loadfExactQubits m r) :=
  parallelSpacetimeTight 9
    (fun idx => (leRot2 inv (params (pairP m r idx) (pairK m r idx))).mapWires (lePairEmb m r idx))
    (fun idx => Finset.univ.map (lePairEmb m r idx))
    (fun idx => wires_mapWires_mem (lePairEmb m r idx) _)
    (lePairEmb_disjoint m r)

/-- Exact controlled-`LOADF` core circuit over `{U(2), CNOT}` (`inv = false` is forward `CLOADF`,
`inv = true` is exact unitary inverse `CLOADF†`). -/
noncomputable def cloadfExactCore (m r : ℕ) (inv : Bool)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    SpacetimeCircuit (loadfExactQubits m r) :=
  ((((leStage1 m r).append (leStage2 m r)).append (leStage3 m r inv params)).append
    (leStage4 m r)).append (leStage5 m r)

/-- Exact controlled-`LOADF` (`CLOADF`) over `{U(2), CNOT}` (Appendix A.3 / A.6). -/
@[expose] noncomputable def cloadfExactCircuit (m r : ℕ)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    SpacetimeCircuit (loadfExactQubits m r) :=
  cloadfExactCore m r false params

theorem cloadfExactCircuit_eq (m r : ℕ)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    cloadfExactCircuit m r params = cloadfExactCore m r false params := rfl

/-- Exact unitary inverse `CLOADF†` over `{U(2), CNOT}`. -/
@[expose] noncomputable def cloadfExactCircuitInv (m r : ℕ)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    SpacetimeCircuit (loadfExactQubits m r) :=
  cloadfExactCore m r true params

theorem cloadfExactCircuitInv_eq (m r : ℕ)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    cloadfExactCircuitInv m r params = cloadfExactCore m r true params := rfl

theorem depth_cloadfExactCore (m r : ℕ) (inv : Bool)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    (cloadfExactCore m r inv params).depth = 56 * m + 2 * r + 11 := by
  simp only [cloadfExactCore, SpacetimeCircuit.depth_append, leStage1, leStage2, leStage3,
    leStage4, leStage5, depth_parallelSpacetimeTight]
  ring

theorem isOver_cloadfExactCore_U2CNOT (m r : ℕ) (inv : Bool)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    (cloadfExactCore m r inv params).IsOver gateSetU2CNOT := by
  have h1 : (leStage1 m r).IsOver gateSetU2CNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ =>
      SpacetimeCircuit.isOver_mapWires _ (fun g hg =>
        gateSetHSTCNOT_subset_U2CNOT (isOver_copyCircuit_HSTCNOT _ g hg))
  have h2 : (leStage2 m r).IsOver gateSetU2CNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ =>
      SpacetimeCircuit.isOver_mapWires _ (fun g hg =>
        gateSetHSTCNOT_subset_U2CNOT (isOver_copySwapCircuit_HSTCNOT _ g hg))
  have h3 : (leStage3 m r inv params).IsOver gateSetU2CNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ =>
      SpacetimeCircuit.isOver_mapWires _ (by
        unfold leRot2 c2ToSC; split_ifs
        · exact SpacetimeCircuit.isOver_ofCircuit _ _
            (circuitCComplexRotInv_isOver_U2CNOT _ _ _ _ _ _)
        · exact SpacetimeCircuit.isOver_ofCircuit _ _
            (circuitCComplexRot_isOver_U2CNOT _ _ _ _ _ _))
  have h4 : (leStage4 m r).IsOver gateSetU2CNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ =>
      SpacetimeCircuit.isOver_mapWires _ (fun g hg =>
        gateSetHSTCNOT_subset_U2CNOT (isOver_copySwapCircuitInv_HSTCNOT _ g hg))
  have h5 : (leStage5 m r).IsOver gateSetU2CNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ =>
      SpacetimeCircuit.isOver_mapWires _ (fun g hg =>
        gateSetHSTCNOT_subset_U2CNOT (isOver_copyCircuitInv_HSTCNOT _ g hg))
  exact SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append
    (SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append h1 h2) h3) h4) h5

theorem spacetimeAlloc_cloadfExactCore_le (m r : ℕ) (inv : Bool)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    (cloadfExactCore m r inv params).spacetimeAlloc ≤
      8 * m * 2 ^ r + 378 * 2 ^ (m + r) := by
  have h1 : (leStage1 m r).spacetimeAlloc ≤ 4 * m * 2 ^ r := by
    calc (leStage1 m r).spacetimeAlloc
        ≤ ∑ u : Fin m, ((copyCircuit (r + 1)).mapWires (leCopyEmb m r u)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _u : Fin m, 2 * 2 ^ (r + 1) := Finset.sum_le_sum fun u _ =>
          (SpacetimeCircuit.spacetimeAlloc_mapWires_le _ _).trans
            (by rw [spacetimeAlloc_copyCircuit]; omega)
      _ = 4 * m * 2 ^ r := by simp [Nat.pow_succ]; ring
  have h5 : (leStage5 m r).spacetimeAlloc ≤ 4 * m * 2 ^ r := by
    calc (leStage5 m r).spacetimeAlloc
        ≤ ∑ u : Fin m, ((copyCircuitInv (r + 1)).mapWires (leCopyEmb m r u)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _u : Fin m, 2 * 2 ^ (r + 1) := Finset.sum_le_sum fun u _ =>
          (SpacetimeCircuit.spacetimeAlloc_mapWires_le _ _).trans
            (spacetimeAlloc_copyCircuitInv_le _)
      _ = 4 * m * 2 ^ r := by simp [Nat.pow_succ]; ring
  have h2 : (leStage2 m r).spacetimeAlloc ≤ 180 * 2 ^ (m + r) := by
    calc (leStage2 m r).spacetimeAlloc
        ≤ ∑ b : Fin (2 * 2 ^ r),
            ((copySwapCircuit m).mapWires (leBlockEmb m r b)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _b : Fin (2 * 2 ^ r), 90 * 2 ^ m := Finset.sum_le_sum fun b _ =>
          (SpacetimeCircuit.spacetimeAlloc_mapWires_le _ _).trans
            (spacetimeAlloc_copySwapCircuit_le m)
      _ = 180 * 2 ^ (m + r) := by simp [Nat.pow_add]; ring
  have h4 : (leStage4 m r).spacetimeAlloc ≤ 180 * 2 ^ (m + r) := by
    calc (leStage4 m r).spacetimeAlloc
        ≤ ∑ b : Fin (2 * 2 ^ r),
            ((copySwapCircuitInv m).mapWires (leBlockEmb m r b)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _b : Fin (2 * 2 ^ r), 90 * 2 ^ m := Finset.sum_le_sum fun b _ =>
          (SpacetimeCircuit.spacetimeAlloc_mapWires_le _ _).trans
            (spacetimeAlloc_copySwapCircuitInv_le m)
      _ = 180 * 2 ^ (m + r) := by simp [Nat.pow_add]; ring
  have h3 : (leStage3 m r inv params).spacetimeAlloc ≤ 18 * 2 ^ (m + r) := by
    calc (leStage3 m r inv params).spacetimeAlloc
        ≤ ∑ idx : Fin (2 ^ (m + r)),
            ((leRot2 inv (params (pairP m r idx) (pairK m r idx))).mapWires
              (lePairEmb m r idx)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _idx : Fin (2 ^ (m + r)), 18 := Finset.sum_le_sum fun idx _ =>
          (SpacetimeCircuit.spacetimeAlloc_mapWires_le _ _).trans (by
            set par := params (pairP m r idx) (pairK m r idx)
            have hle := SpacetimeCircuit.spacetimeAlloc_le_depth_mul_qubits (leRot2 inv par)
            have hd : (leRot2 inv par).depth = 9 := by
              unfold leRot2 c2ToSC; split_ifs <;>
                simp [SpacetimeCircuit.depth_ofCircuit, circuitCComplexRot_length,
                  circuitCComplexRotInv_length]
            rw [hd] at hle; exact hle)
      _ = 18 * 2 ^ (m + r) := by simp; ring
  simp only [cloadfExactCore, SpacetimeCircuit.spacetimeAlloc_append]
  have hsum : 8 * m * 2 ^ r + 378 * 2 ^ (m + r) =
      4 * m * 2 ^ r + 180 * 2 ^ (m + r) + 18 * 2 ^ (m + r) +
      180 * 2 ^ (m + r) + 4 * m * 2 ^ r := by ring
  omega

/-- Exact unitary inverse property of `cloadfExactCircuit` and `cloadfExactCircuitInv` on every
quantum state `ψ`. -/
theorem eval_cloadfExactCircuitInv_cloadfExactCircuit (m r : ℕ)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ)
    (ψ : Qubits (loadfExactQubits m r)) :
    (cloadfExactCircuitInv m r params).eval ((cloadfExactCircuit m r params).eval ψ) = ψ := by
  have h15 : ∀ φ, (leStage5 m r).eval ((leStage1 m r).eval φ) = φ := fun φ =>
    eval_parallelSpacetimeTight_inv _ _ _ _ _ _ _ _
      (fun _ => by rw [SpacetimeCircuit.depth_mapWires, depth_copyCircuit])
      (fun _ => by rw [SpacetimeCircuit.depth_mapWires, depth_copyCircuitInv])
      (fun u ξ => by
        refine SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) ξ
        have hk : ket x = embedKet (leCopyEmb m r u) x (ket (x ∘ leCopyEmb m r u)) := by
          rw [embedKet_ket, embedState_self]
        conv_lhs => rw [hk]
        rw [SpacetimeCircuit.eval_mapWires_embedKet, SpacetimeCircuit.eval_mapWires_embedKet,
          eval_copyCircuitInv_copyCircuit, ← hk]) φ
  have h51 : ∀ φ, (leStage1 m r).eval ((leStage5 m r).eval φ) = φ := fun φ =>
    (leStage5 m r).eval.injective (h15 _)
  have h24 : ∀ φ, (leStage4 m r).eval ((leStage2 m r).eval φ) = φ := fun φ =>
    eval_parallelSpacetimeTight_inv _ _ _ _ _ _ _ _
      (fun _ => by rw [SpacetimeCircuit.depth_mapWires, depth_copySwapCircuit, fredkinDepth_eq])
      (fun _ => by rw [SpacetimeCircuit.depth_mapWires, depth_copySwapCircuitInv])
      (fun b ξ => by
        refine SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) ξ
        have hk : ket x = embedKet (leBlockEmb m r b) x (ket (x ∘ leBlockEmb m r b)) := by
          rw [embedKet_ket, embedState_self]
        conv_lhs => rw [hk]
        rw [SpacetimeCircuit.eval_mapWires_embedKet, SpacetimeCircuit.eval_mapWires_embedKet,
          eval_copySwapCircuitInv_copySwapCircuit, ← hk]) φ
  have h42 : ∀ φ, (leStage2 m r).eval ((leStage4 m r).eval φ) = φ := fun φ =>
    (leStage4 m r).eval.injective (h24 _)
  have h3inv : ∀ φ, (leStage3 m r true params).eval ((leStage3 m r false params).eval φ) = φ :=
    fun φ => eval_parallelSpacetimeTight_inv 9 9 _ _ _ _ _ _
      (fun _ => by
        rw [SpacetimeCircuit.depth_mapWires]; unfold leRot2 c2ToSC
        simp [SpacetimeCircuit.depth_ofCircuit, circuitCComplexRot_length])
      (fun _ => by
        rw [SpacetimeCircuit.depth_mapWires]; unfold leRot2 c2ToSC
        simp [SpacetimeCircuit.depth_ofCircuit, circuitCComplexRotInv_length])
      (fun idx ξ => by
        refine SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) ξ
        have hk : ket x = embedKet (lePairEmb m r idx) x (ket (x ∘ lePairEmb m r idx)) := by
          rw [embedKet_ket, embedState_self]
        conv_lhs => rw [hk]
        rw [SpacetimeCircuit.eval_mapWires_embedKet, SpacetimeCircuit.eval_mapWires_embedKet]
        set par := params (pairP m r idx) (pairK m r idx)
        have hc : (leRot2 true par).eval ((leRot2 false par).eval (ket (x ∘ lePairEmb m r idx))) =
            ket (x ∘ lePairEmb m r idx) := by
          simp only [leRot2, c2ToSC, Bool.false_eq_true, ↓reduceIte, SpacetimeCircuit.eval_eq,
            SpacetimeCircuit.toCircuit_ofCircuit]
          exact circuitCComplexRotInv_cancel par.1 par.2.1 par.2.2 0 1 (by decide) _
        rw [hc, ← hk]) φ
  simp only [cloadfExactCircuit, cloadfExactCircuitInv, cloadfExactCore,
    SpacetimeCircuit.eval_append]
  rw [h51, h42, h3inv, h24, h15]

theorem copySwapQubits_pos_le (m : ℕ) : 0 < copySwapQubits m := by
  rw [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega

theorem loadfExact_sub_lt {m r : ℕ} (w : Fin (loadfExactQubits m r))
    (h : ¬ w.val / copySwapQubits m < 2 ^ r) :
    w.val / copySwapQubits m - 2 ^ r < 2 ^ r := by
  have hw : w.val < 2 * 2 ^ r * copySwapQubits m := w.isLt
  have hblt : w.val / copySwapQubits m < 2 * 2 ^ r :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hw)
  omega

/-- Computational basis state for exact controlled-`LOADF`:
- `d : Fin m → Bool` on address register `D` (`leDWire m r u`),
- `f : Fin (2^r) → Bool` on flag inputs `leFTarg m r k 0`,
- `b0 : Fin (2^r) → Bool` on target outputs `leBTarg m r k 0`,
- `dirty : Fin (2^r) → Fin (2^m) → Bool` on dirty target slots `leBTarg m r k p` (`p > 0`),
- all other ancillas initialized to `|0⟩`. -/
@[expose] noncomputable def mkLoadfExactState (m r : ℕ) (d : Fin m → Bool)
    (f b0 : Fin (2 ^ r) → Bool) (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    Fin (loadfExactQubits m r) → Bool := fun w =>
  let q := copySwapQubits m
  let b := w.val / q
  let off : Fin q := ⟨w.val % q, Nat.mod_lt _ (copySwapQubits_pos_le m)⟩
  if hb : b < 2 ^ r then
    let k : Fin (2 ^ r) := ⟨b, hb⟩
    mkCopySwapState m
      (fun u i => if b = 0 ∧ i.val = 0 then d u else false)
      (fun p => if p.val = 0 then f k else false) off
  else
    let k : Fin (2 ^ r) := ⟨b - 2 ^ r, loadfExact_sub_lt w hb⟩
    mkCopySwapState m (fun _ _ => false)
      (fun p => if p.val = 0 then b0 k else dirty k p) off

theorem mkLoadfExactState_apply (m r : ℕ) (d : Fin m → Bool)
    (f b0 : Fin (2 ^ r) → Bool) (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool)
    (w : Fin (loadfExactQubits m r)) :
    mkLoadfExactState m r d f b0 dirty w =
      let q := copySwapQubits m
      let b := w.val / q
      let off : Fin q := ⟨w.val % q, Nat.mod_lt _ (copySwapQubits_pos_le m)⟩
      if hb : b < 2 ^ r then
        let k : Fin (2 ^ r) := ⟨b, hb⟩
        mkCopySwapState m
          (fun u i => if b = 0 ∧ i.val = 0 then d u else false)
          (fun p => if p.val = 0 then f k else false) off
      else
        let k : Fin (2 ^ r) := ⟨b - 2 ^ r, loadfExact_sub_lt w hb⟩
        mkCopySwapState m (fun _ _ => false)
          (fun p => if p.val = 0 then b0 k else dirty k p) off := rfl

/-- **Exact Action of `cloadfExactCircuit` (Appendix A.3 / A.6)**:
On `|d⟩_D |f⟩_{F_0} |0^{2^r}⟩_{B_0} |dirty⟩_{B_1} |0^{anc}⟩`, applies `gateComplexRot (params d k)`
to `B_0(k)` for every `k` with `f k = true` (and leaves `B_0(k) = |0⟩` when `f k = false`), while
preserving `d`, `f`, **all dirty qubits `B_1` identically**, and returning all ancillas to `|0⟩`. -/
theorem eval_cloadfExactCircuit_ket (m r : ℕ)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ)
    (d : Fin m → Bool) (f : Fin (2 ^ r) → Bool)
    (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    (cloadfExactCircuit m r params).eval
      (ket (mkLoadfExactState m r d f (fun _ => false) dirty)) =
    ∑ y : Fin (2 ^ r) → Bool,
      (∏ k : Fin (2 ^ r),
        if f k then
          let par := params ⟨bitsToNatLE d, bitsToNatLE_lt d⟩ k
          if y k then Complex.exp (Complex.I * (par.2.2 : ℂ)) * (Real.sin (par.1 / 2) : ℂ)
          else Complex.exp (Complex.I * (par.2.1 : ℂ)) * (Real.cos (par.1 / 2) : ℂ)
        else if y k = false then 1 else 0) •
      ket (mkLoadfExactState m r d f y dirty) := by
  have hq : 0 < copySwapQubits m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  have hblock_mk (b : Fin (2 * 2 ^ r)) (w : Fin (copySwapQubits m)) :
      (leBlockEmb m r b w).val / copySwapQubits m = b.val ∧
      (leBlockEmb m r b w).val % copySwapQubits m = w.val := by
    have hdiv : (b.val * copySwapQubits m + w.val) / copySwapQubits m = b.val :=
      Nat.div_eq_of_lt_le (by omega)
        (by rw [Nat.add_mul, one_mul]; have := w.isLt; omega)
    have hmod : (b.val * copySwapQubits m + w.val) % copySwapQubits m = w.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt w.isLt]
    exact ⟨hdiv, hmod⟩
  let midState (b0 : Fin (2 ^ r) → Bool) : Fin (loadfExactQubits m r) → Bool := fun w =>
    let b := w.val / copySwapQubits m
    let off : Fin (copySwapQubits m) := ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
    if hb : b < 2 ^ r then
      let k : Fin (2 ^ r) := ⟨b, hb⟩
      mkCopySwapState m (fun u _ => d u)
        (fun p => if (copySwapTargInv m d p).val = 0 then f k else false) off
    else
      let k : Fin (2 ^ r) := ⟨b - 2 ^ r, by
        have hblt : b < 2 * 2 ^ r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact w.isLt)
        omega⟩
      mkCopySwapState m (fun u _ => d u)
        (fun p =>
          let q0 := copySwapTargInv m d p
          if q0.val = 0 then b0 k else dirty k q0) off
  have h12 : ∀ b0 : Fin (2 ^ r) → Bool,
      (leStage2 m r).eval ((leStage1 m r).eval (ket (mkLoadfExactState m r d f b0 dirty))) =
        ket (midState b0) := by
    intro b0
    let after1 : Fin (loadfExactQubits m r) → Bool := fun w =>
      let b := w.val / copySwapQubits m
      let off : Fin (copySwapQubits m) := ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
      if hb : b < 2 ^ r then
        let k : Fin (2 ^ r) := ⟨b, hb⟩
        mkCopySwapState m (fun u i => if i.val = 0 then d u else false)
          (fun p => if p.val = 0 then f k else false) off
      else
        let k : Fin (2 ^ r) := ⟨b - 2 ^ r, by
          have hblt : b < 2 * 2 ^ r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact w.isLt)
          omega⟩
        mkCopySwapState m (fun u i => if i.val = 0 then d u else false)
          (fun p => if p.val = 0 then b0 k else dirty k p) off
    have hs1 : (leStage1 m r).eval (ket (mkLoadfExactState m r d f b0 dirty)) = ket after1 := by
      have hev := eval_parallelSpacetimeTight_mapWires_ket (r + 1)
        (fun _ : Fin m => copyCircuit (r + 1)) (leCopyEmb m r) (leCopyEmb_disjoint m r)
        (fun _ => by rw [depth_copyCircuit]) (mkLoadfExactState m r d f b0 dirty)
        (fun u _ => d u) (fun u => by
          have hcomp : mkLoadfExactState m r d f b0 dirty ∘ leCopyEmb m r u =
              fun j : Fin (2 ^ (r + 1)) => if j.val = 0 then d u else false := by
            funext j
            let jb : Fin (2 * 2 ^ r) :=
              ⟨j.val, lt_of_lt_of_le j.isLt (by rw [Nat.pow_succ, mul_comm])⟩
            change mkLoadfExactState m r d f b0 dirty
              (leBlockEmb m r jb (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)) = _
            have ⟨hd, hm⟩ := hblock_mk jb (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
            have hoff : (⟨(leBlockEmb m r jb (csAddrWire m u ⟨0, _⟩)).val %
                copySwapQubits m, Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) =
                csAddrWire m u ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hm
            simp only [mkLoadfExactState, hd, hoff]
            by_cases hj : j.val < 2 ^ r
            · rw [dite_eq_left hj, mkCopySwapState_addr]; simp [jb]
            · rw [dite_eq_right hj, mkCopySwapState_addr]
              have hne0 : j.val ≠ 0 := by have := Nat.two_pow_pos r; omega
              simp [hne0]
          rw [hcomp]; exact eval_copyCircuit_ket (r + 1) (d u))
      rw [leStage1, hev]
      congr 1; funext w
      let b := w.val / copySwapQubits m
      let off : Fin (copySwapQubits m) := ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
      have hw_eq : leBlockEmb m r ⟨b, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact w.isLt)⟩ off =
          w := Fin.ext (by
        change b * copySwapQubits m + w.val % copySwapQubits m = w.val
        rw [mul_comm]; exact Nat.div_add_mod w.val (copySwapQubits m))
      by_cases hhit : ∃ u : Fin m, ∃ j : Fin (2 ^ (r + 1)), leCopyEmb m r u j = w
      · rw [dite_eq_left hhit]
        have ⟨u, j, hj⟩ := hhit
        have hEq_u : hhit.choose = u := by
          by_contra hne
          exact Finset.disjoint_left.mp (leCopyEmb_disjoint m r _ _ hne)
            (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hhit.choose_spec.choose_spec⟩)
            (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
        rw [hEq_u]
        let jb : Fin (2 * 2 ^ r) :=
          ⟨j.val, lt_of_lt_of_le j.isLt (by rw [Nat.pow_succ, mul_comm])⟩
        have ⟨_, hm⟩ := hblock_mk jb (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩)
        have hoff : (⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) =
            csAddrWire m u ⟨0, Nat.two_pow_pos _⟩ := by
          apply Fin.ext; rw [← hj]; exact hm
        simp only [after1]
        change d u = if hb : b < 2 ^ r then _ else _
        split_ifs with hb <;> rw [hoff, mkCopySwapState_addr] <;> simp
      · rw [dite_eq_right hhit]
        simp only [mkLoadfExactState, after1]
        have hnot0 : ∀ u : Fin m, off ≠ csAddrWire m u ⟨0, Nat.two_pow_pos _⟩ := by
          intro u hu; apply hhit
          have hblt : b < 2 * 2 ^ r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact w.isLt)
          refine ⟨u, ⟨b, by rw [Nat.pow_succ]; omega⟩, ?_⟩
          simp only [leCopyEmb, Function.Embedding.coeFn_mk, ← hu]
          exact hw_eq
        split_ifs with hb
        · by_cases hlt : w.val % copySwapQubits m < 2 ^ m - 1
          · simp only [mkCopySwapState_apply, hlt, ↓reduceDIte]
            by_cases hex : ∃ u : Fin m, ∃ i : Fin (2 ^ u.val),
                csAddrWire m u i = ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
            · rw [dite_eq_left hex, dite_eq_left hex]
              have hi0 : hex.choose_spec.choose.val ≠ 0 := by
                intro h0; apply hnot0 hex.choose
                exact hex.choose_spec.choose_spec.symm.trans
                  (congrArg (csAddrWire m hex.choose) (Fin.ext h0))
              simp [hi0]
            · rw [dite_eq_right hex, dite_eq_right hex]
          · simp only [mkCopySwapState_apply, hlt, ↓reduceDIte]
        · by_cases hlt : w.val % copySwapQubits m < 2 ^ m - 1
          · simp only [mkCopySwapState_apply, hlt, ↓reduceDIte]
            by_cases hex : ∃ u : Fin m, ∃ i : Fin (2 ^ u.val),
                csAddrWire m u i = ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
            · rw [dite_eq_left hex, dite_eq_left hex]
              have hi0 : hex.choose_spec.choose.val ≠ 0 := by
                intro h0; apply hnot0 hex.choose
                exact hex.choose_spec.choose_spec.symm.trans
                  (congrArg (csAddrWire m hex.choose) (Fin.ext h0))
              simp [hi0]
            · rw [dite_eq_right hex, dite_eq_right hex]
          · simp only [mkCopySwapState_apply, hlt, ↓reduceDIte]
    rw [hs1]
    have hs2 := eval_parallelSpacetimeTight_mapWires_ket (28 * m)
      (fun _ : Fin (2 * 2 ^ r) => copySwapCircuit m) (leBlockEmb m r) (leBlockEmb_disjoint m r)
      (fun _ => by rw [depth_copySwapCircuit, fredkinDepth_eq]) after1
      (fun b =>
        if hb : b.val < 2 ^ r then
          mkCopySwapState m (fun u _ => d u)
            (fun p => if (copySwapTargInv m d p).val = 0 then f ⟨b.val, hb⟩ else false)
        else
          mkCopySwapState m (fun u _ => d u)
            (fun p =>
              let q0 := copySwapTargInv m d p
              if q0.val = 0 then b0 ⟨b.val - 2 ^ r, by omega⟩
              else dirty ⟨b.val - 2 ^ r, by omega⟩ q0))
      (fun b => by
        have hcomp : after1 ∘ leBlockEmb m r b =
            if hb : b.val < 2 ^ r then
              mkCopySwapState m (fun u i => if i.val = 0 then d u else false)
                (fun p => if p.val = 0 then f ⟨b.val, hb⟩ else false)
            else
              mkCopySwapState m (fun u i => if i.val = 0 then d u else false)
                (fun p => if p.val = 0 then b0 ⟨b.val - 2 ^ r, by omega⟩
                  else dirty ⟨b.val - 2 ^ r, by omega⟩ p) := by
          funext off
          simp only [Function.comp_apply, after1]
          have ⟨hd, hm⟩ := hblock_mk b off
          have hoff : (⟨(leBlockEmb m r b off).val % copySwapQubits m,
              Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = off := Fin.ext hm
          simp only [hd, hoff]
          split_ifs <;> rfl
        rw [hcomp]
        split_ifs with hb <;> exact eval_copySwapCircuit_ket m d _)
    rw [leStage2, hs2]
    congr 1; funext w
    let b : Fin (2 * 2 ^ r) := ⟨w.val / copySwapQubits m,
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact w.isLt)⟩
    let off : Fin (copySwapQubits m) := ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
    have hw_eq : leBlockEmb m r b off = w := Fin.ext (by
      change b.val * copySwapQubits m + w.val % copySwapQubits m = w.val
      dsimp only [b]; rw [mul_comm]; exact Nat.div_add_mod w.val (copySwapQubits m))
    have hex : ∃ b' : Fin (2 * 2 ^ r), ∃ j : Fin (copySwapQubits m), leBlockEmb m r b' j = w :=
      ⟨b, off, hw_eq⟩
    rw [dite_eq_left hex]
    have hEq_b : hex.choose = b := by
      by_contra hne
      exact Finset.disjoint_left.mp (leBlockEmb_disjoint m r _ _ hne)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hex.choose_spec.choose_spec⟩)
        (Finset.mem_map.mpr ⟨off, Finset.mem_univ _, hw_eq⟩)
    have hblk_inj {a₁ a₂ : Fin (2 * 2 ^ r)} {x₁ x₂ : Fin (copySwapQubits m)}
        (hab : a₁ = a₂) (he : leBlockEmb m r a₁ x₁ = leBlockEmb m r a₂ x₂) : x₁ = x₂ := by
      subst hab; exact (leBlockEmb m r a₁).injective he
    have hEq_off : hex.choose_spec.choose = off :=
      hblk_inj hEq_b (hex.choose_spec.choose_spec.trans hw_eq.symm)
    have hres := congrArg₂ (fun (b' : Fin (2 * 2 ^ r)) (off' : Fin (copySwapQubits m)) =>
      (if hb : b'.val < 2 ^ r then
        mkCopySwapState m (fun u _ => d u)
          (fun p => if (copySwapTargInv m d p).val = 0 then f ⟨b'.val, hb⟩ else false)
      else
        mkCopySwapState m (fun u _ => d u)
          (fun p =>
            let q0 := copySwapTargInv m d p
            if q0.val = 0 then b0 ⟨b'.val - 2 ^ r, by omega⟩
            else dirty ⟨b'.val - 2 ^ r, by omega⟩ q0)) off') hEq_b hEq_off
    exact hres.trans (by simp only [midState, b, off]; split_ifs <;> rfl)
  -- Trace Stage 3 on `midState (fun _ => false)` using the tensor-product lemma!
  let p0 : Fin (2 ^ m) := ⟨bitsToNatLE d, bitsToNatLE_lt d⟩
  have hp0_inv : copySwapTargInv m d p0 = ⟨0, Nat.two_pow_pos m⟩ := by
    have h1 : p0 = copySwapTargMap m d ⟨0, Nat.two_pow_pos m⟩ :=
      Fin.ext (copySwapTargMap_zero m d).symm
    rw [h1, copySwapTargInv_apply_map]
  have hp_ne_inv : ∀ p : Fin (2 ^ m), p ≠ p0 → (copySwapTargInv m d p).val ≠ 0 := by
    intro p hp h0; apply hp
    have h1 := copySwapTargMap_apply_inv m d p
    rw [show copySwapTargInv m d p = ⟨0, Nat.two_pow_pos m⟩ from Fin.ext h0] at h1
    exact Fin.ext (by rw [← h1, copySwapTargMap_zero])
  have hmidF (b0 : Fin (2 ^ r) → Bool) (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
      midState b0 (leFTarg m r k p) = if p = p0 then f k else false := by
    simp only [midState, leFTarg]
    have ⟨hd, hm⟩ := hblock_mk ⟨k.val, by have := k.isLt; omega⟩ (csTargWire m p)
    have hoff : (⟨(leBlockEmb m r ⟨k.val, _⟩ (csTargWire m p)).val % copySwapQubits m,
        Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = csTargWire m p := Fin.ext hm
    simp only [hd, hoff, k.isLt, ↓reduceDIte, mkCopySwapState_targ]
    by_cases hp : p = p0
    · subst hp; simp [hp0_inv]
    · simp [hp, hp_ne_inv p hp]
  have hmidB (b0 : Fin (2 ^ r) → Bool) (k : Fin (2 ^ r)) (p : Fin (2 ^ m)) :
      midState b0 (leBTarg m r k p) =
        if p = p0 then b0 k else dirty k (copySwapTargInv m d p) := by
    simp only [midState, leBTarg]
    have ⟨hd, hm⟩ := hblock_mk ⟨2 ^ r + k.val, by have := k.isLt; omega⟩ (csTargWire m p)
    have hoff : (⟨(leBlockEmb m r ⟨2 ^ r + k.val, _⟩ (csTargWire m p)).val % copySwapQubits m,
        Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = csTargWire m p := Fin.ext hm
    have hnot : ¬(2 ^ r + k.val < 2 ^ r) := by omega
    simp only [hd, hoff, hnot, ↓reduceDIte, mkCopySwapState_targ]
    have hk_eq : (⟨2 ^ r + k.val - 2 ^ r, by
      have hblt : 2 ^ r + k.val < 2 * 2 ^ r := by have := k.isLt; omega
      omega⟩ : Fin (2 ^ r)) = k := Fin.ext (by dsimp; omega)
    rw [hk_eq]
    by_cases hp : p = p0
    · subst hp; simp [hp0_inv]
    · simp [hp, hp_ne_inv p hp]
  let amp : Fin (2 ^ (m + r)) → Bool → ℂ := fun idx y =>
    if pairP m r idx = p0 then
      if f (pairK m r idx) then
        let par := params p0 (pairK m r idx)
        if y then Complex.exp (Complex.I * (par.2.2 : ℂ)) * (Real.sin (par.1 / 2) : ℂ)
        else Complex.exp (Complex.I * (par.2.1 : ℂ)) * (Real.cos (par.1 / 2) : ℂ)
      else if y = false then 1 else 0
    else if y = midState (fun _ => false) (leBTarg m r (pairK m r idx) (pairP m r idx))
      then 1 else 0
  let out2 : Fin (2 ^ (m + r)) → Bool → (Fin 2 → Bool) := fun idx y j =>
    if j.val = 0 then (if pairP m r idx = p0 then f (pairK m r idx) else false) else y
  have hs3 : (leStage3 m r false params).eval (ket (midState (fun _ => false))) =
      ∑ y : Fin (2 ^ r) → Bool,
        (∏ k : Fin (2 ^ r),
          if f k then
            let par := params p0 k
            if y k then Complex.exp (Complex.I * (par.2.2 : ℂ)) * (Real.sin (par.1 / 2) : ℂ)
            else Complex.exp (Complex.I * (par.2.1 : ℂ)) * (Real.cos (par.1 / 2) : ℂ)
          else if y k = false then 1 else 0) •
        ket (midState y) := by
    have ht := eval_parallelSpacetimeTight_mapWires_tensor (α := Bool) 9
      (fun idx => leRot2 false (params (pairP m r idx) (pairK m r idx)))
      (lePairEmb m r) (lePairEmb_disjoint m r)
      (fun _ => by
        unfold leRot2 c2ToSC
        simp [SpacetimeCircuit.depth_ofCircuit, circuitCComplexRot_length])
      (midState (fun _ => false)) amp out2 (fun idx => by
        simp only [leRot2, c2ToSC, Bool.false_eq_true, ↓reduceIte, SpacetimeCircuit.eval_eq,
          SpacetimeCircuit.toCircuit_ofCircuit, circuitCComplexRot_eval_ket, Fintype.sum_bool]
        have h0' : midState (fun _ => false) (lePairEmb m r idx 0) =
            if pairP m r idx = p0 then f (pairK m r idx) else false :=
          hmidF (fun _ => false) (pairK m r idx) (pairP m r idx)
        have h1' : midState (fun _ => false) (lePairEmb m r idx 1) =
            midState (fun _ => false) (leBTarg m r (pairK m r idx) (pairP m r idx)) := rfl
        have h0 : (midState (fun _ => false) ∘ lePairEmb m r idx) 0 =
            if pairP m r idx = p0 then f (pairK m r idx) else false := h0'
        rw [h0]
        by_cases hp : pairP m r idx = p0
        · have hb1 : midState (fun _ => false) (lePairEmb m r idx 1) = false := by
            rw [h1', hmidB (fun _ => false) (pairK m r idx) (pairP m r idx), ite_eq_left hp]
          have hb0 : (midState (fun _ => false) ∘ lePairEmb m r idx) 1 = false := hb1
          simp only [hp, ↓reduceIte, hb0, Bool.false_eq_true]
          cases hfk : f (pairK m r idx)
          · simp only [amp, out2, hp, hfk, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
              zero_smul, one_smul, zero_add]
            congr 1; funext j; fin_cases j <;> simp [h0', hp, hfk, hb1]
          · simp only [amp, out2, hp, hfk, ↓reduceIte, Bool.false_eq_true]
            rw [add_comm]
            congr 1
            · congr 1; congr 1; funext j; fin_cases j <;> simp [h0', hp, hfk]
            · congr 1; congr 1; funext j; fin_cases j <;> simp [h0', hp, hfk]
        · simp only [amp, out2, hp, ↓reduceIte, Bool.false_eq_true]
          cases hmb : midState (fun _ => false) (leBTarg m r (pairK m r idx) (pairP m r idx))
          · simp only [Bool.true_eq_false, ↓reduceIte, zero_smul, one_smul, zero_add]
            congr 1; funext j; fin_cases j
            · simp [h0', hp]
            · simp [h1', hmb]
          · simp only [↓reduceIte, Bool.false_eq_true, zero_smul, one_smul, add_zero]
            congr 1; funext j; fin_cases j
            · simp [h0', hp]
            · simp [h1', hmb])
    rw [leStage3, ht]
    let S : Finset (Fin (2 ^ (m + r)) → Bool) := Finset.univ.filter fun as =>
      ∀ idx : Fin (2 ^ (m + r)), pairP m r idx ≠ p0 →
        as idx = midState (fun _ => false) (leBTarg m r (pairK m r idx) (pairP m r idx))
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · let emb (y : Fin (2 ^ r) → Bool) : Fin (2 ^ (m + r)) → Bool := fun idx =>
        if pairP m r idx = p0 then y (pairK m r idx)
        else midState (fun _ => false) (leBTarg m r (pairK m r idx) (pairP m r idx))
      let proj (as : Fin (2 ^ (m + r)) → Bool) : Fin (2 ^ r) → Bool := fun k =>
        as (pairIdx m r p0 k)
      refine Finset.sum_nbij' proj emb ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y _
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro idx hne; simp [emb, hne]
      · intro as has
        have hS := (Finset.mem_filter.mp has).2
        funext idx
        by_cases hp : pairP m r idx = p0
        · simp only [emb, hp, ↓reduceIte, proj]
          rw [← hp, pairIdx_pairP_pairK]
        · simp only [emb, hp, ↓reduceIte]; exact (hS idx hp).symm
      · intro y _
        funext k; simp [proj, emb, pairP_pairIdx, pairK_pairIdx]
      · intro as has
        have hS := (Finset.mem_filter.mp has).2
        congr 1
        · let T : Finset (Fin (2 ^ (m + r))) := Finset.univ.filter fun idx => pairP m r idx = p0
          rw [← Finset.prod_subset (Finset.subset_univ T)]
          · refine Finset.prod_nbij' (pairK m r) (pairIdx m r p0) ?_ ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k _; simp [T, pairP_pairIdx]
            · intro idx hidx
              have hp := (Finset.mem_filter.mp hidx).2
              rw [← hp, pairIdx_pairP_pairK]
            · intro k _; exact pairK_pairIdx m r p0 k
            · intro idx hidx
              have hp := (Finset.mem_filter.mp hidx).2
              have hidx_eq : pairIdx m r p0 (pairK m r idx) = idx := by
                rw [← hp, pairIdx_pairP_pairK]
              simp only [amp, hp, ↓reduceIte, proj, hidx_eq]
          · intro idx _ hnot
            have hne : pairP m r idx ≠ p0 := by simpa [T] using hnot
            simp only [amp, hne, ↓reduceIte, hS idx hne]
        · congr 1; funext w
          by_cases hhit : ∃ idx : Fin (2 ^ (m + r)), ∃ j : Fin 2, lePairEmb m r idx j = w
          · rw [dite_eq_left hhit]
            set idx := hhit.choose
            set j := hhit.choose_spec.choose
            have hjw : lePairEmb m r idx j = w := hhit.choose_spec.choose_spec
            have hmw : midState (proj as) w = midState (proj as) (lePairEmb m r idx j) := by
              rw [hjw]
            rw [hmw]
            have hj01 : j = 0 ∨ j = 1 := by
              match j with
              | ⟨0, _⟩ => left; rfl
              | ⟨1, _⟩ => right; rfl
            rcases hj01 with hj0 | hj1
            · rw [hj0]
              exact (hmidF (proj as) (pairK m r idx) (pairP m r idx)).symm
            · rw [hj1]
              change as idx = midState (proj as) (leBTarg m r (pairK m r idx) (pairP m r idx))
              rw [hmidB]
              by_cases hp : pairP m r idx = p0
              · rw [ite_eq_left hp]
                have hidx_eq : pairIdx m r p0 (pairK m r idx) = idx := by
                  rw [← hp, pairIdx_pairP_pairK]
                simp only [proj, hidx_eq]
              · rw [ite_eq_right hp, hS idx hp]
                exact (hmidB (fun _ => false) (pairK m r idx) (pairP m r idx)).trans
                  (ite_eq_right hp)
          · rw [dite_eq_right hhit]
            have hlt_off : w.val % copySwapQubits m < 2 ^ m - 1 := by
              by_contra hge; push Not at hge
              let b := w.val / copySwapQubits m
              let p_val := w.val % copySwapQubits m - (2 ^ m - 1)
              have hmod : w.val % copySwapQubits m < 2 ^ m - 1 + 2 ^ m := Nat.mod_lt w.val hq
              have hp_lt : p_val < 2 ^ m := by dsimp only [p_val]; omega
              have hblt : b < 2 * 2 ^ r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact w.isLt)
              let k_val := if b < 2 ^ r then b else b - 2 ^ r
              have hk_lt : k_val < 2 ^ r := by dsimp only [k_val]; split_ifs <;> omega
              let idx := pairIdx m r ⟨p_val, hp_lt⟩ ⟨k_val, hk_lt⟩
              have hdm : b * copySwapQubits m + w.val % copySwapQubits m = w.val := by
                dsimp only [b]; rw [mul_comm]; exact Nat.div_add_mod w.val (copySwapQubits m)
              apply hhit
              refine ⟨idx, if b < 2 ^ r then 0 else 1, Fin.ext ?_⟩
              split_ifs with hb
              · change (pairK m r idx).val * copySwapQubits m +
                  (2 ^ m - 1 + (pairP m r idx).val) = w.val
                simp only [idx, pairP_pairIdx, pairK_pairIdx, k_val, hb, ↓reduceIte, p_val]
                omega
              · change (2 ^ r + (pairK m r idx).val) * copySwapQubits m +
                  (2 ^ m - 1 + (pairP m r idx).val) = w.val
                simp only [idx, pairP_pairIdx, pairK_pairIdx, k_val, hb, ↓reduceIte, p_val]
                have hsub : 2 ^ r + (b - 2 ^ r) = b := by omega
                rw [hsub]; omega
            simp only [midState]
            split_ifs with hb <;> simp [mkCopySwapState_apply, hlt_off]
    · intro as _ hnot
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
      rcases hnot with ⟨idx, hne, hne_val⟩
      have h0 : ∏ i : Fin (2 ^ (m + r)), amp i (as i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ idx) (by simp [amp, hne, hne_val])
      rw [h0, zero_smul]
  have h45 : ∀ b0 : Fin (2 ^ r) → Bool,
      (leStage5 m r).eval ((leStage4 m r).eval (ket (midState b0))) =
        ket (mkLoadfExactState m r d f b0 dirty) := by
    intro b0
    rw [← h12 b0]
    have h24 : (leStage4 m r).eval ((leStage2 m r).eval
        ((leStage1 m r).eval (ket (mkLoadfExactState m r d f b0 dirty)))) =
        (leStage1 m r).eval (ket (mkLoadfExactState m r d f b0 dirty)) :=
      eval_parallelSpacetimeTight_inv _ _ _ _ _ _ _ _
        (fun _ => by rw [SpacetimeCircuit.depth_mapWires, depth_copySwapCircuit, fredkinDepth_eq])
        (fun _ => by rw [SpacetimeCircuit.depth_mapWires, depth_copySwapCircuitInv])
        (fun b ξ => by
          refine SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) ξ
          have hk : ket x = embedKet (leBlockEmb m r b) x (ket (x ∘ leBlockEmb m r b)) := by
            rw [embedKet_ket, embedState_self]
          conv_lhs => rw [hk]
          rw [SpacetimeCircuit.eval_mapWires_embedKet, SpacetimeCircuit.eval_mapWires_embedKet,
            eval_copySwapCircuitInv_copySwapCircuit, ← hk]) _
    have h15 : (leStage5 m r).eval ((leStage1 m r).eval
        (ket (mkLoadfExactState m r d f b0 dirty))) =
        ket (mkLoadfExactState m r d f b0 dirty) :=
      eval_parallelSpacetimeTight_inv _ _ _ _ _ _ _ _
        (fun _ => by rw [SpacetimeCircuit.depth_mapWires, depth_copyCircuit])
        (fun _ => by rw [SpacetimeCircuit.depth_mapWires, depth_copyCircuitInv])
        (fun u ξ => by
          refine SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) ξ
          have hk : ket x = embedKet (leCopyEmb m r u) x (ket (x ∘ leCopyEmb m r u)) := by
            rw [embedKet_ket, embedState_self]
          conv_lhs => rw [hk]
          rw [SpacetimeCircuit.eval_mapWires_embedKet, SpacetimeCircuit.eval_mapWires_embedKet,
            eval_copyCircuitInv_copyCircuit, ← hk]) _
    rw [h24, h15]
  simp only [cloadfExactCircuit, cloadfExactCore, SpacetimeCircuit.eval_append]
  rw [h12 (fun _ => false), hs3, map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, map_smul, h45 y]

end Papers.arxiv_2303_02131
