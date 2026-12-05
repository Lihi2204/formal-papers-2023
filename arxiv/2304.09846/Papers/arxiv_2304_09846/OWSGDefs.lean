module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Dakshita Khurana, Giulio
   Malavolta, Alexander Poremba, Michael Walter, "Weakening Assumptions for Publicly-Verifiable
   Deletion", arXiv:2304.09846, https://arxiv.org/abs/2304.09846. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09846.CryptoGadgets
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Way State Generators, Tensor-Power Gadgets, and OWSG Hybrids

This module formalizes the core definitions and Theorem `thm:main-OWSG` (together with its
`t(λ)`-copy generalization from Remark `main.tex:1143`) of Section 5
(`main.tex`, lines 1069–1125) of
Bartusek–Khurana–Malavolta–Poremba–Walter (`arXiv:2304.09846`):

1. Auxiliary QPT gadgets: the 2-gate classical `(¬b₀) ∧ b₁` gate `QCircuit.notAndGate`, iterated
   tensor powers `tensorPower` / `QCircuit.prepTensorPower` / `QPTFamily.prepTensorPower`, and
   two-copy verification routing permutations `routeTwoVerLeft` / `routeTwoVerRight`.
2. **Definition (`def:owsg`, `main.tex:1075-1092`)**: `OneWayStateGenerator n m` with QPT
   `stateGen`, QPT `ver`, correctness `Pr[Ver(k, φ_k) = ⊤] ≥ 1 - negl(λ)`, and `t`-copy security
   for every polynomially bounded `t(λ)`.
3. **Theorem (`thm:main-OWSG`, `main.tex:1107-1124`)** and its multi-copy generalization
   (`main_theorem_owsg_multi`, `main_theorem_owsg`): full proof via a two-tag probabilistic
   decomposition `pAccept = p₀ + (1 - p₀) * p₁`, purified gentle measurement, semantic security,
   and `t`-copy OWSG security.

## Main definitions

* `Papers.arxiv_2304_09846.tensorPower`: `t`-fold tensor power `ρ^{⊗ t}` on `m * t` qubits.
* `Papers.arxiv_2304_09846.OneWayStateGenerator`: post-quantum OWSG (`def:owsg`).
* `Papers.arxiv_2304_09846.OWSGQuantumOp`: four-argument quantum operation `Z_λ(z, φ₀, φ₁, ψ)`.
* `Papers.arxiv_2304_09846.SemanticSecureOWSGOp`: semantic security in the first input
  (`main.tex:1109`).
* `Papers.arxiv_2304_09846.owsgHyb0`, `owsgSingleHyb0`: certified-deletion experiment output
  distributions (`main.tex:1113-1116`).

## Main results

* `Papers.arxiv_2304_09846.QCircuit.acceptProb_notAndGate_tensor`: exact `(1 - p₀) * p₁` law.
* `Papers.arxiv_2304_09846.QCircuit.evalChannel_prepTensorPower`: exact `t`-copy state
  preparation.
* `Papers.arxiv_2304_09846.main_theorem_owsg_multi`: `t(λ)`-copy OWSG deletion theorem.
* `Papers.arxiv_2304_09846.main_theorem_owsg`: Theorem `thm:main-OWSG` (`main.tex:1107-1120`).
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Crypto Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal

/-! ### Classical `(¬b₀) ∧ b₁` gate (2 gates on 3 qubits) -/

namespace QCircuit

/-- 2-gate classical `(¬b₀) ∧ b₁` circuit on 3 qubits: flips wire `0`, then applies
`Toffoli(0, 1, 2)` into a `|0⟩` ancilla wire `2` and measures wire `2`. -/
def notAndGate : QCircuit (1 + 1) 1 0 where
  width := 3
  gates := [(false, 0, [])] ++ [(false, 2, [0, 1])]
  inWires := Fin.castAddEmb 1
  outCWires := ⟨fun _ ↦ (2 : Fin 3), fun i j _ ↦ Subsingleton.elim i j⟩
  outQWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  out_disjoint _ j := Fin.elim0 j
  wellFormed := by
    intro g hg
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> decide

theorem notAndGate_width : notAndGate.width = 3 := by rfl

theorem notAndGate_gates_length : notAndGate.gates.length = 2 := by rfl

/-- Exact acceptance probability of `notAndGate` on computational basis input `|b₀⟩ ⊗ |b₁⟩`. -/
theorem acceptProb_notAndGate (b₀ b₁ : Bool) :
    notAndGate.acceptProb
        (tensorBits (pureState (ket (fun _ : Fin 1 ↦ b₀)))
          (pureState (ket (fun _ : Fin 1 ↦ b₁)))) =
      if (!b₀ && b₁) = true then 1 else 0 := by
  classical
  rw [tensorBits_pureState_ket]
  set xIn : Fin (1 + 1) → Bool := (splitBits 1 1).symm (fun _ ↦ b₀, fun _ ↦ b₁)
  set w0 : Fin 3 → Bool := ![b₀, b₁, false]
  set w1 : Fin 3 → Bool := ![!b₀, b₁, false]
  set w2 : Fin 3 → Bool := ![!b₀, b₁, (!b₀) && b₁]
  let w2' : Fin notAndGate.width → Bool := w2
  have hglue : glue notAndGate.inWires xIn (bitZero notAndGate.width) = w0 := by
    funext i
    change glue (Fin.castAddEmb 1) xIn (bitZero 3) i = w0 i
    fin_cases i
    · have h := glue_apply_emb (Fin.castAddEmb 1) xIn (bitZero 3) 0
      exact h.trans (by simp [xIn, w0]; rfl)
    · have h := glue_apply_emb (Fin.castAddEmb 1) xIn (bitZero 3) 1
      exact h.trans (by simp [xIn, w0]; rfl)
    · have h := glue_of_not (Fin.castAddEmb 1) xIn (bitZero 3) (j := 2) (fun k hk ↦ by
        have hval := congrArg Fin.val hk
        change k.val = 2 at hval
        omega)
      exact h.trans (by simp [w0]; rfl)
  have hiso0 (u : Fin 3 → Bool) :
      (Circuit.matrix (Circuit.ofCodes 3
          ([(false, 0, [])] ++ [(false, 2, [0, 1])]))).1 u w0 =
        if u = w2 then 1 else 0 := by
    simp only [Circuit.ofCodes_append, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    have hg2 (a b : Fin 3 → Bool) :
        (Circuit.matrix (Circuit.ofCodes 3 [(false, 2, [0, 1])])).1 a b =
          if b = (fun j ↦ if j = 2 then xor (a 2) (a 0 && a 1) else a j) then 1 else 0 :=
      matrix_single_toffoli (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) (by decide) (by decide)
        (by decide) a b
    have hg1 (a b : Fin 3 → Bool) :
        (Circuit.matrix (Circuit.ofCodes 3 [(false, 0, [])])).1 a b =
          if b = (fun j ↦ if j = 0 then !a 0 else a j) then 1 else 0 :=
      matrix_single_not (0 : Fin 3) a b
    simp_rw [hg2, hg1]
    have step1 (a : Fin 3 → Bool) :
        (if w0 = (fun j : Fin 3 ↦ if j = 0 then !a 0 else a j) then (1 : ℂ) else 0) =
          if a = w1 then 1 else 0 := by
      have hiff : w0 = (fun j : Fin 3 ↦ if j = 0 then !a 0 else a j) ↔ a = w1 := by
        simp only [w0, w1, funext_iff, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
          and_true]
        cases b₀ <;> cases b₁ <;> cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
          simp [h1, h2]
      by_cases ha : a = w1
      · rw [ite_eq_left ha, ite_eq_left (hiff.mpr ha)]
      · rw [ite_eq_right ha, ite_eq_right (mt hiff.mp ha)]
    have step2 (a : Fin 3 → Bool) :
        (if w1 = (fun j : Fin 3 ↦ if j = 2 then xor (a 2) (a 0 && a 1) else a j)
          then (1 : ℂ) else 0) = if a = w2 then 1 else 0 := by
      have hiff :
          w1 = (fun j : Fin 3 ↦ if j = 2 then xor (a 2) (a 0 && a 1) else a j) ↔ a = w2 := by
        simp only [w1, w2, funext_iff, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
          and_true]
        cases b₀ <;> cases b₁ <;> cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
          simp [h1, h2]
      by_cases ha : a = w2
      · rw [ite_eq_left ha, ite_eq_left (hiff.mpr ha)]
      · rw [ite_eq_right ha, ite_eq_right (mt hiff.mp ha)]
    simp_rw [step1]
    rw [Fintype.sum_eq_single w1 (fun y hy ↦ by simp [hy]), ite_eq_left rfl, mul_one]
    exact step2 u
  have hiso (u : Fin notAndGate.width → Bool) :
      notAndGate.isometry u xIn = if u = w2' then 1 else 0 := by
    rw [isometry_apply, unitary_eq_matrix, hglue]
    exact hiso0 u
  rw [acceptProb_eq_outcomeProb, outcomeProb_eq_re_trace, evalBranch_eq_sum, Matrix.trace_sum]
  have hterm (g : notAndGate.Garbage → Bool) :
      (notAndGate.krausOp (fun _ ↦ true) g * pureState (ket xIn) *
          (notAndGate.krausOp (fun _ ↦ true) g)ᴴ).trace =
        if notAndGate.outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), g) = w2' then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      pureState_apply, ket_apply, krausOp_apply]
    have h0 : ∀ q : Fin 0 → Bool, q = Fin.elim0 := fun q ↦ funext fun i ↦ Fin.elim0 i
    rw [Fintype.sum_eq_single Fin.elim0 (fun q hq ↦ (hq (h0 q)).elim),
      Fintype.sum_eq_single xIn (fun b hb ↦ by simp [hb]),
      Fintype.sum_eq_single xIn (fun a ha ↦ by simp [ha])]
    simp only [↓reduceIte, star_one, mul_one]
    rw [hiso]
    split_ifs <;> simp
  simp_rw [hterm]
  let gOut : notAndGate.Garbage → Bool := fun j ↦ w2' j.1
  have hw2_cw : w2' (notAndGate.outCWires 0) = (!b₀ && b₁) := rfl
  by_cases hna : (!b₀ && b₁) = true
  · have hEq : notAndGate.outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), gOut) = w2' := by
      funext w
      by_cases h2 : w = notAndGate.outCWires 0
      · subst h2
        have hL := notAndGate.outSplitEquiv_symm_outC (fun _ ↦ true) Fin.elim0 gOut 0
        exact hL.trans (hw2_cw.trans hna).symm
      · have hw : ¬∃ s, notAndGate.outWires s = w := by
          rintro ⟨s, hs⟩
          cases s with
          | inl i =>
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi; exact h2 hs.symm
          | inr i => exact Fin.elim0 i
        exact notAndGate.outSplitEquiv_symm_garbage (fun _ ↦ true) Fin.elim0 gOut ⟨w, hw⟩
    rw [Fintype.sum_eq_single gOut]
    · rw [hEq, ite_eq_left rfl, ite_eq_left hna]; exact Complex.one_re
    · intro g hg
      have hne : notAndGate.outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), g) ≠ w2' := fun h ↦
        hg (congrArg Prod.snd (notAndGate.outSplitEquiv.symm.injective (h.trans hEq.symm)))
      simp [hne]
  · have hzero : ∀ g : notAndGate.Garbage → Bool,
        notAndGate.outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), g) ≠ w2' := by
      intro g heq
      have h2 := congrFun heq (notAndGate.outCWires 0)
      have hL := notAndGate.outSplitEquiv_symm_outC (fun _ ↦ true) Fin.elim0 g 0
      rw [hL, hw2_cw] at h2
      exact hna h2.symm
    simp [hzero, hna]

/-- **Exact `(¬b₀) ∧ b₁` composition law**: running independent classical-output verifiers
`C₀, C₁` in parallel and combining their decision bits via `notAndGate` accepts with exact
probability `(1 - p₀) * p₁`. -/
theorem acceptProb_notAndGate_tensor {a b : ℕ} (C₀ : QCircuit a 1 0) (C₁ : QCircuit b 1 0)
    {ρ₀ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hρ₀ : IsDensityMatrix ρ₀)
    {ρ₁ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ} (hρ₁ : IsDensityMatrix ρ₁) :
    ((C₀.decohClassical.tensor C₁.decohClassical).comp notAndGate).acceptProb (tensorBits ρ₀ ρ₁) =
      (1 - C₀.acceptProb ρ₀) * C₁.acceptProb ρ₁ := by
  rw [acceptProb_comp, evalChannel_tensor_tensorBits,
    evalChannel_decohClassical C₀ hρ₀.posSemidef, evalChannel_decohClassical C₁ hρ₁.posSemidef]
  have hsum_one {c : ℕ} (C : QCircuit c 1 0) {ρ : Matrix (Fin c → Bool) (Fin c → Bool) ℂ}
      (hρ : IsDensityMatrix ρ) :
      C.outcomeProb ρ (fun _ ↦ false) + C.outcomeProb ρ (fun _ ↦ true) = 1 := by
    have htot := C.sum_outcomeProb hρ
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ ↦ b
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
    have hbij : (∑ x : Fin 1 → Bool, C.outcomeProb ρ x) =
        C.outcomeProb ρ (fun _ ↦ false) + C.outcomeProb ρ (fun _ ↦ true) := by
      rw [← Equiv.sum_comp e, Fintype.sum_bool]
      change C.outcomeProb ρ (fun _ ↦ true) + C.outcomeProb ρ (fun _ ↦ false) = _
      ring
    linarith
  have hdec {c : ℕ} (C : QCircuit c 1 0) {ρ : Matrix (Fin c → Bool) (Fin c → Bool) ℂ}
      (hρ : IsDensityMatrix ρ) :
      (∑ x : Fin 1 → Bool, (C.outcomeProb ρ x : ℂ) • pureState (ket x)) =
        ((1 - C.acceptProb ρ : ℝ) : ℂ) • pureState (ket (fun _ ↦ false)) +
        (C.acceptProb ρ : ℂ) • pureState (ket (fun _ ↦ true)) := by
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ ↦ b
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_bool]
    have hf : C.outcomeProb ρ (fun _ ↦ false) = 1 - C.acceptProb ρ := by
      have := hsum_one C hρ; rw [acceptProb_eq_outcomeProb]; linarith
    change (C.outcomeProb ρ (fun _ ↦ true) : ℂ) • pureState (ket (fun _ ↦ true)) +
        (C.outcomeProb ρ (fun _ ↦ false) : ℂ) • pureState (ket (fun _ ↦ false)) = _
    rw [hf, ← acceptProb_eq_outcomeProb, add_comm]
  rw [hdec C₀ hρ₀, hdec C₁ hρ₁]
  simp_rw [tensorBits_add_left, tensorBits_add_right, tensorBits_smul_left, tensorBits_smul_right]
  have hlin (c₀ c₁ c₂ c₃ : ℝ) (M₀ M₁ M₂ M₃ : Matrix (Fin (1 + 1) → Bool) (Fin (1 + 1) → Bool) ℂ) :
      notAndGate.acceptProb ((c₀ : ℂ) • M₀ + (c₁ : ℂ) • M₁ + ((c₂ : ℂ) • M₂ + (c₃ : ℂ) • M₃)) =
        c₀ * notAndGate.acceptProb M₀ + c₁ * notAndGate.acceptProb M₁ +
        (c₂ * notAndGate.acceptProb M₂ + c₃ * notAndGate.acceptProb M₃) := by
    simp only [acceptProb_eq_outcomeProb, outcomeProb_eq_re_trace, evalBranch_add, evalBranch_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsc (a b : ℝ) (M : Matrix (Fin (1 + 1) → Bool) (Fin (1 + 1) → Bool) ℂ) :
      (a : ℂ) • ((b : ℂ) • M) = ((a * b : ℝ) : ℂ) • M := by
    rw [smul_smul, Complex.ofReal_mul]
  simp_rw [hsc]
  rw [hlin, acceptProb_notAndGate false false, acceptProb_notAndGate false true,
    acceptProb_notAndGate true false, acceptProb_notAndGate true true]
  norm_num

end QCircuit

namespace QPTFamily

/-- Family of 2-gate classical `(¬b₀) ∧ b₁` circuits. -/
def notAndGate : QPTFamily (fun _ ↦ 1 + 1) (fun _ ↦ 1) (fun _ ↦ 0) where
  circuit _ := QCircuit.notAndGate
  poly_width := by
    have h : (fun _ : ℕ ↦ QCircuit.notAndGate.width) = fun _ ↦ 3 :=
      funext fun _ ↦ QCircuit.notAndGate_width
    rw [h]; exact PolynomiallyBounded.const 3
  poly_gates := by
    have h : (fun _ : ℕ ↦ QCircuit.notAndGate.gates.length) = fun _ ↦ 2 :=
      funext fun _ ↦ QCircuit.notAndGate_gates_length
    rw [h]; exact PolynomiallyBounded.const 2

theorem notAndGate_circuit (k : ℕ) : notAndGate.circuit k = QCircuit.notAndGate := by rfl

end QPTFamily

/-! ### Iterated Tensor Powers `ρ^{⊗ t}` and QPT State Preparation -/

/-- `t`-fold tensor power `ρ^{⊗ t}` indexed on `Fin (m * t) → Bool` (so `m * 0 = 0` and
`m * (t + 1) = m * t + m` hold definitionally). -/
@[expose]
noncomputable def tensorPower {m : ℕ} : (t : ℕ) →
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ →
    Matrix (Fin (m * t) → Bool) (Fin (m * t) → Bool) ℂ
  | 0, _ => (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)
  | t + 1, ρ => tensorBits (tensorPower t ρ) ρ

theorem tensorPower_succ {m : ℕ} (t : ℕ) (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    tensorPower (t + 1) ρ = tensorBits (tensorPower t ρ) ρ := rfl

/-- Tensor powers preserve density matrices. -/
theorem isDensityMatrix_tensorPower {m : ℕ} (t : ℕ)
    {ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (tensorPower t ρ) := by
  induction t with
  | zero => exact ⟨Matrix.PosSemidef.one, by simp [tensorPower, Matrix.trace]⟩
  | succ t ih => exact isDensityMatrix_tensorBits ih hρ

/-- Identifying `tensorPower 1 ρ` on `Fin (m * 1) → Bool` with `ρ` on `Fin m → Bool`. -/
theorem tensorPower_one {m : ℕ} (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    Matrix.of (fun u v ↦
        tensorPower 1 ρ (u ∘ finCongr (Nat.zero_add m))
          (v ∘ finCongr (Nat.zero_add m))) = ρ := by
  ext u v
  simp only [Matrix.of_apply, tensorPower]
  have h := congrFun (congrFun (tensorBits_one_left ρ) (u ∘ finCongr (Nat.zero_add m)))
    (v ∘ finCongr (Nat.zero_add m))
  rw [h]
  simp only [Matrix.of_apply]
  have hcomp (w : Fin m → Bool) :
      (w ∘ finCongr (Nat.zero_add m)) ∘ finCongr (Nat.zero_add m).symm = w :=
    funext fun i ↦ congrArg w (Fin.ext (by simp [finCongr]))
  rw [hcomp u, hcomp v]

/-- Inverse direction of `tensorPower_one`: lifting `ρ` to `tensorPower 1 ρ`. -/
theorem matrix_of_tensorPower_one {m : ℕ} (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    Matrix.of (fun u v ↦
        ρ (u ∘ finCongr (Nat.zero_add m).symm) (v ∘ finCongr (Nat.zero_add m).symm)) =
      tensorPower 1 ρ :=
  (tensorBits_one_left ρ).symm

namespace QCircuit

/-- Iterated parallel state-preparation circuit running `C` independently `t` times on `0` input
qubits to produce `(C.evalChannel 1)^{⊗ t}` on `m * t` qubits. -/
def prepTensorPower {m : ℕ} : (t : ℕ) → QCircuit 0 0 m → QCircuit 0 0 (m * t)
  | 0, _ => QCircuit.id 0
  | t + 1, C => (prepTensorPower t C).tensor C

theorem prepTensorPower_width {m : ℕ} (t : ℕ) (C : QCircuit 0 0 m) :
    (prepTensorPower t C).width = C.width * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((prepTensorPower t C).tensor C).width = C.width * (t + 1)
    rw [tensor_width, ih, Nat.mul_succ]

theorem prepTensorPower_gates_length {m : ℕ} (t : ℕ) (C : QCircuit 0 0 m) :
    (prepTensorPower t C).gates.length = C.gates.length * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((prepTensorPower t C).tensor C).gates.length = C.gates.length * (t + 1)
    rw [tensor_gates_length, ih, Nat.mul_succ]

/-- Exact output state of `prepTensorPower t C`: `tensorPower t (C.evalChannel 1)`. -/
theorem evalChannel_prepTensorPower {m : ℕ} (t : ℕ) (C : QCircuit 0 0 m) :
    (prepTensorPower t C).evalChannel (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) =
      tensorPower t (C.evalChannel 1) := by
  induction t with
  | zero =>
    simpa [prepTensorPower, tensorPower] using evalChannel_id 0 (1 : Matrix (Fin 0 → Bool) _ ℂ)
  | succ t ih =>
    have h11 : (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) =
        tensorBits (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)
          (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) := by
      ext u v
      have hu : u = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      have hv : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      subst hu; subst hv
      simp [tensorBits_apply]
    change ((prepTensorPower t C).tensor C).evalChannel 1 =
      tensorBits (tensorPower t (C.evalChannel 1)) (C.evalChannel 1)
    rw [h11, evalChannel_tensor_tensorBits, ← h11, ih]

end QCircuit

namespace QPTFamily

/-- Family lifting `prepTensorPower` to any polynomially bounded copy count `t(λ)`. -/
def prepTensorPower {t m : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (F : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) m) :
    QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ m k * t k) where
  circuit k := QCircuit.prepTensorPower (t k) (F.circuit k)
  poly_width := by
    have h : (fun k ↦ (QCircuit.prepTensorPower (t k) (F.circuit k)).width) =
        fun k ↦ (F.circuit k).width * t k :=
      funext fun k ↦ QCircuit.prepTensorPower_width (t k) (F.circuit k)
    rw [h]
    exact F.poly_width.mul ht
  poly_gates := by
    have h : (fun k ↦ (QCircuit.prepTensorPower (t k) (F.circuit k)).gates.length) =
        fun k ↦ (F.circuit k).gates.length * t k :=
      funext fun k ↦ QCircuit.prepTensorPower_gates_length (t k) (F.circuit k)
    rw [h]
    exact F.poly_gates.mul ht

theorem prepTensorPower_circuit {t m : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (F : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) m) (k : ℕ) :
    (prepTensorPower ht F).circuit k = QCircuit.prepTensorPower (t k) (F.circuit k) := by rfl

end QPTFamily

/-! ### Two-Verifier Routing Permutations -/

/-- Wire permutation sending `((a₀, a₁), (b₀, b₁))` on `(n + n) + (m + m)` qubits to
`((a₀, b₀), (a₁, b₁))` on `(n + m) + (n + m)` qubits. -/
def routeTwoVerLeft (n m : ℕ) :
    Fin ((n + n) + (m + m)) ≃ Fin ((n + m) + (n + m)) where
  toFun i :=
    if h1 : i.val < n then ⟨i.val, by omega⟩
    else if h2 : i.val < n + n then ⟨(n + m) + (i.val - n), by omega⟩
    else if h3 : i.val < (n + n) + m then ⟨n + (i.val - (n + n)), by omega⟩
    else ⟨((n + m) + n) + (i.val - ((n + n) + m)), by omega⟩
  invFun j :=
    if h1 : j.val < n then ⟨j.val, by omega⟩
    else if h2 : j.val < n + m then ⟨(n + n) + (j.val - n), by omega⟩
    else if h3 : j.val < (n + m) + n then ⟨n + (j.val - (n + m)), by omega⟩
    else ⟨((n + n) + m) + (j.val - ((n + m) + n)), by omega⟩
  left_inv i := by
    ext
    by_cases h1 : i.val < n
    · simp [h1]
    · by_cases h2 : i.val < n + n
      · have a1 : ¬((n + m) + (i.val - n) < n) := by omega
        have a2 : ¬((n + m) + (i.val - n) < n + m) := by omega
        have a3 : (n + m) + (i.val - n) < (n + m) + n := by omega
        simp [h1, h2, a1, a2, a3]; omega
      · by_cases h3 : i.val < (n + n) + m
        · have a1 : ¬(n + (i.val - (n + n)) < n) := by omega
          have a2 : n + (i.val - (n + n)) < n + m := by omega
          simp [h1, h2, h3, a1, a2]; omega
        · have a1 : ¬(((n + m) + n) + (i.val - ((n + n) + m)) < n) := by omega
          have a2 : ¬(((n + m) + n) + (i.val - ((n + n) + m)) < n + m) := by omega
          have a3 : ¬(((n + m) + n) + (i.val - ((n + n) + m)) < (n + m) + n) := by omega
          simp [h1, h2, h3, a1, a2, a3]; omega
  right_inv j := by
    ext
    by_cases h1 : j.val < n
    · simp [h1]
    · by_cases h2 : j.val < n + m
      · have a1 : ¬((n + n) + (j.val - n) < n) := by omega
        have a2 : ¬((n + n) + (j.val - n) < n + n) := by omega
        have a3 : (n + n) + (j.val - n) < (n + n) + m := by omega
        simp [h1, h2, a1, a2, a3]; omega
      · by_cases h3 : j.val < (n + m) + n
        · have a1 : ¬(n + (j.val - (n + m)) < n) := by omega
          have a2 : n + (j.val - (n + m)) < n + n := by omega
          simp [h1, h2, h3, a1, a2]; omega
        · have a1 : ¬(((n + n) + m) + (j.val - ((n + m) + n)) < n) := by omega
          have a2 : ¬(((n + n) + m) + (j.val - ((n + m) + n)) < n + n) := by omega
          have a3 : ¬(((n + n) + m) + (j.val - ((n + m) + n)) < (n + n) + m) := by omega
          simp [h1, h2, h3, a1, a2, a3]; omega

/-- Effect of `routeTwoVerLeft n m` on a four-block tensor product. -/
theorem matrix_of_routeTwoVerLeft {n m : ℕ}
    (ρa0 ρa1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ρb0 ρb1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    Matrix.of (fun u v ↦
        tensorBits (tensorBits ρa0 ρa1) (tensorBits ρb0 ρb1)
          (u ∘ routeTwoVerLeft n m) (v ∘ routeTwoVerLeft n m)) =
      tensorBits (tensorBits ρa0 ρb0) (tensorBits ρa1 ρb1) := by
  ext u v
  simp only [Matrix.of_apply, tensorBits_apply]
  have hblocks (w : Fin ((n + m) + (n + m)) → Bool) :
      (splitBits n n (splitBits (n + n) (m + m) (w ∘ routeTwoVerLeft n m)).1).1 =
        (splitBits n m (splitBits (n + m) (n + m) w).1).1 ∧
      (splitBits n n (splitBits (n + n) (m + m) (w ∘ routeTwoVerLeft n m)).1).2 =
        (splitBits n m (splitBits (n + m) (n + m) w).2).1 ∧
      (splitBits m m (splitBits (n + n) (m + m) (w ∘ routeTwoVerLeft n m)).2).1 =
        (splitBits n m (splitBits (n + m) (n + m) w).1).2 ∧
      (splitBits m m (splitBits (n + n) (m + m) (w ∘ routeTwoVerLeft n m)).2).2 =
        (splitBits n m (splitBits (n + m) (n + m) w).2).2 := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simp only [splitBits_fst_apply, Function.comp_apply, routeTwoVerLeft, Equiv.coe_fn_mk,
        i.isLt, ↓reduceDIte]
    · have a1 : ¬(n + i.val < n) := by omega
      have a2 : n + i.val < n + n := by omega
      simp only [splitBits_fst_apply, splitBits_snd_apply, Function.comp_apply, routeTwoVerLeft,
        Equiv.coe_fn_mk, a1, a2, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · have a1 : ¬((n + n) + i.val < n) := by omega
      have a2 : ¬((n + n) + i.val < n + n) := by omega
      have a3 : (n + n) + i.val < (n + n) + m := by omega
      simp only [splitBits_fst_apply, splitBits_snd_apply, Function.comp_apply, routeTwoVerLeft,
        Equiv.coe_fn_mk, a1, a2, a3, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · have a1 : ¬((n + n) + (m + i.val) < n) := by omega
      have a2 : ¬((n + n) + (m + i.val) < n + n) := by omega
      have a3 : ¬((n + n) + (m + i.val) < (n + n) + m) := by omega
      simp only [splitBits_snd_apply, Function.comp_apply, routeTwoVerLeft,
        Equiv.coe_fn_mk, a1, a2, a3, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
  rcases hblocks u with ⟨hu1, hu2, hu3, hu4⟩
  rcases hblocks v with ⟨hv1, hv2, hv3, hv4⟩
  rw [hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4]
  ring

/-- Wire permutation sending `((b₀, b₁), (a₀, a₁))` on `(m + m) + (n + n)` qubits to
`((a₀, b₀), (a₁, b₁))` on `(n + m) + (n + m)` qubits (used by `PV.Vrfy` of `const:PVD-OWSG`). -/
def routeTwoVerRight (m n : ℕ) :
    Fin ((m + m) + (n + n)) ≃ Fin ((n + m) + (n + m)) where
  toFun i :=
    if h1 : i.val < m then ⟨n + i.val, by omega⟩
    else if h2 : i.val < m + m then ⟨((n + m) + n) + (i.val - m), by omega⟩
    else if h3 : i.val < (m + m) + n then ⟨i.val - (m + m), by omega⟩
    else ⟨(n + m) + (i.val - ((m + m) + n)), by omega⟩
  invFun j :=
    if h1 : j.val < n then ⟨(m + m) + j.val, by omega⟩
    else if h2 : j.val < n + m then ⟨j.val - n, by omega⟩
    else if h3 : j.val < (n + m) + n then ⟨((m + m) + n) + (j.val - (n + m)), by omega⟩
    else ⟨m + (j.val - ((n + m) + n)), by omega⟩
  left_inv i := by
    ext
    by_cases h1 : i.val < m
    · have a1 : ¬(n + i.val < n) := by omega
      have a2 : n + i.val < n + m := by omega
      simp [h1, a1, a2]
    · by_cases h2 : i.val < m + m
      · have a1 : ¬(((n + m) + n) + (i.val - m) < n) := by omega
        have a2 : ¬(((n + m) + n) + (i.val - m) < n + m) := by omega
        have a3 : ¬(((n + m) + n) + (i.val - m) < (n + m) + n) := by omega
        simp [h1, h2, a1, a2, a3]; omega
      · by_cases h3 : i.val < (m + m) + n
        · have a1 : i.val - (m + m) < n := by omega
          simp [h1, h2, h3, a1]; omega
        · have a1 : ¬((n + m) + (i.val - ((m + m) + n)) < n) := by omega
          have a2 : ¬((n + m) + (i.val - ((m + m) + n)) < n + m) := by omega
          have a3 : (n + m) + (i.val - ((m + m) + n)) < (n + m) + n := by omega
          simp [h1, h2, h3, a1, a2, a3]; omega
  right_inv j := by
    ext
    by_cases h1 : j.val < n
    · have a1 : ¬((m + m) + j.val < m) := by omega
      have a2 : ¬((m + m) + j.val < m + m) := by omega
      have a3 : (m + m) + j.val < (m + m) + n := by omega
      simp [h1, a1, a2, a3]
    · by_cases h2 : j.val < n + m
      · have a1 : j.val - n < m := by omega
        simp [h1, h2, a1]; omega
      · by_cases h3 : j.val < (n + m) + n
        · have a1 : ¬(((m + m) + n) + (j.val - (n + m)) < m) := by omega
          have a2 : ¬(((m + m) + n) + (j.val - (n + m)) < m + m) := by omega
          have a3 : ¬(((m + m) + n) + (j.val - (n + m)) < (m + m) + n) := by omega
          simp [h1, h2, h3, a1, a2, a3]; omega
        · have a1 : ¬(m + (j.val - ((n + m) + n)) < m) := by omega
          have a2 : m + (j.val - ((n + m) + n)) < m + m := by omega
          simp [h1, h2, h3, a1, a2]; omega

/-- Effect of `routeTwoVerRight m n` on a four-block tensor product. -/
theorem matrix_of_routeTwoVerRight {m n : ℕ}
    (ρb0 ρb1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (ρa0 ρa1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix.of (fun u v ↦
        tensorBits (tensorBits ρb0 ρb1) (tensorBits ρa0 ρa1)
          (u ∘ routeTwoVerRight m n) (v ∘ routeTwoVerRight m n)) =
      tensorBits (tensorBits ρa0 ρb0) (tensorBits ρa1 ρb1) := by
  ext u v
  simp only [Matrix.of_apply, tensorBits_apply]
  have hblocks (w : Fin ((n + m) + (n + m)) → Bool) :
      (splitBits m m (splitBits (m + m) (n + n) (w ∘ routeTwoVerRight m n)).1).1 =
        (splitBits n m (splitBits (n + m) (n + m) w).1).2 ∧
      (splitBits m m (splitBits (m + m) (n + n) (w ∘ routeTwoVerRight m n)).1).2 =
        (splitBits n m (splitBits (n + m) (n + m) w).2).2 ∧
      (splitBits n n (splitBits (m + m) (n + n) (w ∘ routeTwoVerRight m n)).2).1 =
        (splitBits n m (splitBits (n + m) (n + m) w).1).1 ∧
      (splitBits n n (splitBits (m + m) (n + n) (w ∘ routeTwoVerRight m n)).2).2 =
        (splitBits n m (splitBits (n + m) (n + m) w).2).1 := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simp only [splitBits_fst_apply, splitBits_snd_apply, Function.comp_apply, routeTwoVerRight,
        Equiv.coe_fn_mk, i.isLt, ↓reduceDIte]
    · have a1 : ¬(m + i.val < m) := by omega
      have a2 : m + i.val < m + m := by omega
      simp only [splitBits_fst_apply, splitBits_snd_apply, Function.comp_apply, routeTwoVerRight,
        Equiv.coe_fn_mk, a1, a2, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · have a1 : ¬((m + m) + i.val < m) := by omega
      have a2 : ¬((m + m) + i.val < m + m) := by omega
      have a3 : (m + m) + i.val < (m + m) + n := by omega
      simp only [splitBits_fst_apply, splitBits_snd_apply, Function.comp_apply, routeTwoVerRight,
        Equiv.coe_fn_mk, a1, a2, a3, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · have a1 : ¬((m + m) + (n + i.val) < m) := by omega
      have a2 : ¬((m + m) + (n + i.val) < m + m) := by omega
      have a3 : ¬((m + m) + (n + i.val) < (m + m) + n) := by omega
      simp only [splitBits_fst_apply, splitBits_snd_apply, Function.comp_apply, routeTwoVerRight,
        Equiv.coe_fn_mk, a1, a2, a3, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
  rcases hblocks u with ⟨hu1, hu2, hu3, hu4⟩
  rcases hblocks v with ⟨hv1, hv2, hv3, hv4⟩
  rw [hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4]
  ring

/-! ### One-Way State Generator (`def:owsg`, `main.tex:1075-1092`) -/

/-- **Definition (`def:owsg`, `main.tex:1075-1092`)**: A post-quantum **One-Way State Generator**
`(KeyGen, StateGen, Ver)` from `n(λ)`-bit keys to `m(λ)`-qubit quantum states, where `KeyGen(1^λ)`
samples a uniformly random `k ∈ {0,1}^{n(λ)}`, `StateGen(k) → φ_k` prepares an `m(λ)`-qubit state,
and `Ver(k', φ_k) → {⊤, ⊥}` verifies a candidate key `k'` against a fresh copy of `φ_k`. -/
structure OneWayStateGenerator (n m : ℕ → ℕ) where
  /-- Polynomial bound on key length `n(λ)`. -/
  poly_n : PolynomiallyBounded n
  /-- Polynomial bound on output state qubit count `m(λ)`. -/
  poly_m : PolynomiallyBounded m
  /-- Non-trivial key length `n(λ) ≥ 1`. -/
  n_pos : ∀ k, 0 < n k
  /-- QPT state-generation algorithm `StateGen(k) → φ_k`. -/
  stateGen : QPTFamily n (fun _ ↦ 0) m
  /-- QPT verification algorithm `Ver(k', φ_k) → {⊤, ⊥}`. -/
  ver : QPTFamily (fun k ↦ n k + m k) (fun _ ↦ 1) (fun _ ↦ 0)
  /-- **Correctness** (`main.tex:1082-1085`): `Pr[Ver(k, φ_k) = ⊤] ≥ 1 - negl(λ)`. -/
  correctness : Negligible fun k ↦ Real.toNNReal
    (1 - (1 / (2 : ℝ) ^ n k) *
      ∑ x : Fin (n k) → Bool,
        (ver.circuit k).acceptProb
          (tensorBits (pureState (ket x)) ((stateGen.circuit k).evalChannel (pureState (ket x)))))
  /-- **`t`-copy Security** (`main.tex:1088-1092`): for every polynomial `t(λ)` and every QPT
  adversary `A` given `φ_k^{⊗ t(λ)}`, `Pr[Ver(k', φ_k) = ⊤ : k' ← A(φ_k^{⊗ t(λ)})] ≤ negl(λ)`. -/
  security : ∀ (t : ℕ → ℕ), PolynomiallyBounded t →
    ∀ (A : QPTFamily (fun k ↦ m k * t k) n (fun _ ↦ 0)),
      Negligible fun k ↦ Real.toNNReal
        ((1 / (2 : ℝ) ^ n k) *
          ∑ x : Fin (n k) → Bool,
            ∑ x' : Fin (n k) → Bool,
              (A.circuit k).outcomeProb
                  (tensorPower (t k) ((stateGen.circuit k).evalChannel (pureState (ket x)))) x' *
                (ver.circuit k).acceptProb
                  (tensorBits (pureState (ket x'))
                    ((stateGen.circuit k).evalChannel (pureState (ket x)))))

namespace OneWayStateGenerator

/-- Output density matrix `φ_x = StateGen(x)` on `m(k)` qubits. -/
@[expose]
noncomputable def state {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x : Fin (n k) → Bool) : Matrix (Fin (m k) → Bool) (Fin (m k) → Bool) ℂ :=
  (G.stateGen.circuit k).evalChannel (pureState (ket x))

theorem isDensityMatrix_state {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x : Fin (n k) → Bool) : IsDensityMatrix (G.state k x) :=
  QCircuit.isDensityMatrix_evalChannel _ (isDensityMatrix_pureState (norm_ket x))

/-- Verification acceptance probability `Pr[Ver(x', φ_x) = ⊤]`. -/
@[expose]
noncomputable def verProb {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x' x : Fin (n k) → Bool) : ℝ :=
  (G.ver.circuit k).acceptProb (tensorBits (pureState (ket x')) (G.state k x))

theorem verProb_nonneg {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x' x : Fin (n k) → Bool) : 0 ≤ G.verProb k x' x :=
  (G.ver.circuit k).acceptProb_nonneg
    (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket x'))
      (G.isDensityMatrix_state k x)).posSemidef

theorem verProb_le_one {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x' x : Fin (n k) → Bool) : G.verProb k x' x ≤ 1 :=
  (G.ver.circuit k).acceptProb_le_one
    (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket x'))
      (G.isDensityMatrix_state k x))

/-- Combined OR acceptance probability `Pr[Ver(x', φ_{x₀}) = ⊤ ∨ Ver(x', φ_{x₁}) = ⊤]` on two
independent fresh copies `(φ_{x₀}, φ_{x₁})`. -/
@[expose]
noncomputable def pAccept {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x₁ x' : Fin (n k) → Bool) : ℝ :=
  G.verProb k x' x₀ + G.verProb k x' x₁ - G.verProb k x' x₀ * G.verProb k x' x₁

/-- First branch weight `w₀ = Pr[Ver(x', φ_{x₀}) = ⊤]`. -/
@[expose]
noncomputable def w0 {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x' : Fin (n k) → Bool) : ℝ :=
  G.verProb k x' x₀

/-- Second disjoint branch weight `w₁ = Pr[Ver(x', φ_{x₀}) = ⊥ ∧ Ver(x', φ_{x₁}) = ⊤]`. -/
@[expose]
noncomputable def w1 {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x₁ x' : Fin (n k) → Bool) : ℝ :=
  (1 - G.verProb k x' x₀) * G.verProb k x' x₁

theorem w0_add_w1 {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x₁ x' : Fin (n k) → Bool) :
    G.w0 k x₀ x' + G.w1 k x₀ x₁ x' = G.pAccept k x₀ x₁ x' := by
  unfold w0 w1 pAccept; ring

theorem w0_nonneg {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x' : Fin (n k) → Bool) : 0 ≤ G.w0 k x₀ x' := G.verProb_nonneg k x' x₀

theorem w1_nonneg {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x₁ x' : Fin (n k) → Bool) : 0 ≤ G.w1 k x₀ x₁ x' :=
  mul_nonneg (sub_nonneg.mpr (G.verProb_le_one k x' x₀)) (G.verProb_nonneg k x' x₁)

theorem w1_le_verProb {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x₁ x' : Fin (n k) → Bool) : G.w1 k x₀ x₁ x' ≤ G.verProb k x' x₁ := by
  unfold w1
  nlinarith [G.verProb_nonneg k x' x₀, G.verProb_nonneg k x' x₁]

theorem pAccept_nonneg {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x₁ x' : Fin (n k) → Bool) : 0 ≤ G.pAccept k x₀ x₁ x' := by
  rw [← G.w0_add_w1]
  exact add_nonneg (G.w0_nonneg k x₀ x') (G.w1_nonneg k x₀ x₁ x')

theorem pAccept_le_one {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x₁ x' : Fin (n k) → Bool) : G.pAccept k x₀ x₁ x' ≤ 1 := by
  unfold pAccept
  nlinarith [G.verProb_nonneg k x' x₀, G.verProb_le_one k x' x₀,
    G.verProb_nonneg k x' x₁, G.verProb_le_one k x' x₁]

theorem state_eq_evalChannel {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x : Fin (n k) → Bool) :
    G.state k x = (G.stateGen.circuit k).evalChannel (pureState (ket x)) := rfl

theorem verProb_eq_acceptProb {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x' x : Fin (n k) → Bool) :
    G.verProb k x' x =
      (G.ver.circuit k).acceptProb (tensorBits (pureState (ket x')) (G.state k x)) := rfl

theorem pAccept_eq_verProb {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x₁ x' : Fin (n k) → Bool) :
    G.pAccept k x₀ x₁ x' =
      G.verProb k x' x₀ + G.verProb k x' x₁ - G.verProb k x' x₀ * G.verProb k x' x₁ := rfl

theorem w0_eq_verProb {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x' : Fin (n k) → Bool) :
    G.w0 k x₀ x' = G.verProb k x' x₀ := rfl

theorem w1_eq_mul {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x₁ x' : Fin (n k) → Bool) :
    G.w1 k x₀ x₁ x' = (1 - G.verProb k x' x₀) * G.verProb k x' x₁ := rfl

end OneWayStateGenerator

/-! ### Four-Argument Quantum Operations for `thm:main-OWSG` -/

/-- Four-register input density matrix `|z⟩⟨z| ⊗ φ₀ ⊗ φ₁ ⊗ ρ` on `((n + vkW) + vkW) + n` qubits. -/
@[expose]
noncomputable def owsgInput {n vkW : ℕ} (z : Fin n → Bool)
    (φ₀ φ₁ : Matrix (Fin vkW → Bool) (Fin vkW → Bool) ℂ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin (((n + vkW) + vkW) + n) → Bool) (Fin (((n + vkW) + vkW) + n) → Bool) ℂ :=
  tensorBits (tensorBits (tensorBits (pureState (ket z)) φ₀) φ₁) ρ

theorem owsgInput_eq_tensorBits {n vkW : ℕ} (z : Fin n → Bool)
    (φ₀ φ₁ : Matrix (Fin vkW → Bool) (Fin vkW → Bool) ℂ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    owsgInput z φ₀ φ₁ ρ =
      tensorBits (tensorBits (tensorBits (pureState (ket z)) φ₀) φ₁) ρ := rfl

theorem isDensityMatrix_owsgInput {n vkW : ℕ} (z : Fin n → Bool)
    {φ₀ φ₁ : Matrix (Fin vkW → Bool) (Fin vkW → Bool) ℂ}
    (hφ₀ : IsDensityMatrix φ₀) (hφ₁ : IsDensityMatrix φ₁)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (owsgInput z φ₀ φ₁ ρ) :=
  isDensityMatrix_tensorBits
    (isDensityMatrix_tensorBits
      (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket z)) hφ₀) hφ₁) hρ

/-- A four-argument QPT quantum operation `Z_λ(z, φ₀, φ₁, ψ)` (`main.tex:1108`). -/
abbrev OWSGQuantumOp (n vkW outW : ℕ → ℕ) :=
  QPTFamily (fun k ↦ ((n k + vkW k) + vkW k) + n k) (fun _ ↦ 0) outW

/-- **Semantic security of `Z_λ` with respect to its first input** (`main.tex:1109`):
for every QPT distinguisher `B`, string `z`, density matrices `φ₀, φ₁`, and pure state `|ψ⟩`,
`|Pr[B(Z(z, φ₀, φ₁, |ψ⟩)) = 1] - Pr[B(Z(0^{n(λ)}, φ₀, φ₁, |ψ⟩)) = 1]| = negl(λ)`. -/
@[expose]
def SemanticSecureOWSGOp {n vkW outW : ℕ → ℕ} (Z : OWSGQuantumOp n vkW outW) : Prop :=
  ∀ (B : QPTFamily outW (fun _ ↦ 1) (fun _ ↦ 0))
    (z : ∀ k, Fin (n k) → Bool)
    (φ₀ φ₁ : ∀ k, Matrix (Fin (vkW k) → Bool) (Fin (vkW k) → Bool) ℂ),
    (∀ k, IsDensityMatrix (φ₀ k)) → (∀ k, IsDensityMatrix (φ₁ k)) →
    ∀ (ψ : ∀ k, Qubits (n k)), (∀ k, ‖ψ k‖ = 1) →
      Negligible fun k ↦ Real.toNNReal
        |(B.circuit k).acceptProb ((Z.circuit k).evalChannel
            (owsgInput (z k) (φ₀ k) (φ₁ k) (pureState (ψ k)))) -
         (B.circuit k).acceptProb ((Z.circuit k).evalChannel
            (owsgInput (bitZero (n k)) (φ₀ k) (φ₁ k) (pureState (ψ k))))|

/-- Specialization of `SemanticSecureOWSGOp` to OWSG tensor-power states
`φ_{x₀}^{⊗ t}, φ_{x₁}^{⊗ t}` and computational basis states `|x⟩` (implied by
`SemanticSecureOWSGOp` and also directly implied by standard classical-advice IND-CPA of PKE). -/
@[expose]
def SemanticSecureOWSGOpOnStateGen {n m t outW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW) : Prop :=
  ∀ (B : QPTFamily outW (fun _ ↦ 1) (fun _ ↦ 0))
    (z x₀ x₁ x : ∀ k, Fin (n k) → Bool),
    Negligible fun k ↦ Real.toNNReal
      |(B.circuit k).acceptProb ((Z.circuit k).evalChannel
          (owsgInput (z k) (tensorPower (t k) (G.state k (x₀ k)))
            (tensorPower (t k) (G.state k (x₁ k))) (pureState (ket (x k))))) -
       (B.circuit k).acceptProb ((Z.circuit k).evalChannel
          (owsgInput (bitZero (n k)) (tensorPower (t k) (G.state k (x₀ k)))
            (tensorPower (t k) (G.state k (x₁ k))) (pureState (ket (x k)))))|

theorem SemanticSecureOWSGOp.toOnStateGen {n m t outW : ℕ → ℕ}
    {G : OneWayStateGenerator n m} {Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW}
    (hZ : SemanticSecureOWSGOp Z) : SemanticSecureOWSGOpOnStateGen G Z :=
  fun B z x₀ x₁ x ↦
    hZ B z (fun k ↦ tensorPower (t k) (G.state k (x₀ k)))
      (fun k ↦ tensorPower (t k) (G.state k (x₁ k)))
      (fun k ↦ isDensityMatrix_tensorPower (t k) (G.isDensityMatrix_state k (x₀ k)))
      (fun k ↦ isDensityMatrix_tensorPower (t k) (G.isDensityMatrix_state k (x₁ k)))
      (fun k ↦ ket (x k)) (fun k ↦ norm_ket (x k))

/-! ### Slot-Injection Circuits and Hybrids for Multi-Copy `thm:main-OWSG` -/

/-- Circuit injecting `ρ` into the 4th (`ψ`) slot of `Z_k`, preparing `|z⟩`, `φ_{x₀}^{⊗ t}`,
`φ_{x₁}^{⊗ t}` in slots 1–3. -/
noncomputable abbrev owsgSlotPsi {n m : ℕ} (sg : QCircuit n 0 m) (t : ℕ)
    (z x₀ x₁ : Fin n → Bool) : QCircuit n 0 (((n + m * t) + m * t) + n) :=
  ((((QCircuit.constPrep z).tensor
        (QCircuit.prepTensorPower t ((QCircuit.constPrep x₀).comp sg))).tensor
      (QCircuit.prepTensorPower t ((QCircuit.constPrep x₁).comp sg))).tensor
      (QCircuit.id n)).relabelIn
    (finCongr (show n = ((0 + 0) + 0) + n by omega))

theorem evalChannel_owsgSlotPsi {n m : ℕ} (sg : QCircuit n 0 m) (t : ℕ)
    (z x₀ x₁ : Fin n → Bool) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (owsgSlotPsi sg t z x₀ x₁).evalChannel ρ =
      owsgInput z (tensorPower t (sg.evalChannel (pureState (ket x₀))))
        (tensorPower t (sg.evalChannel (pureState (ket x₁)))) ρ := by
  rw [owsgSlotPsi, evalChannel_relabelIn]
  have hpad :
      Matrix.of (fun u v ↦
        ρ (u ∘ finCongr (show n = ((0 + 0) + 0) + n by omega))
          (v ∘ finCongr (show n = ((0 + 0) + 0) + n by omega))) =
      tensorBits (tensorBits (tensorBits (1 : Matrix (Fin 0 → Bool) _ ℂ)
        (1 : Matrix (Fin 0 → Bool) _ ℂ)) (1 : Matrix (Fin 0 → Bool) _ ℂ)) ρ := by
    ext u v
    have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
    simp only [Matrix.of_apply, tensorBits_apply, Matrix.one_apply]
    rw [ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), one_mul, one_mul, one_mul]
    have hu : u ∘ finCongr (show n = ((0 + 0) + 0) + n by omega) =
        (splitBits ((0 + 0) + 0) n u).2 :=
      funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
    have hv : v ∘ finCongr (show n = ((0 + 0) + 0) + n by omega) =
        (splitBits ((0 + 0) + 0) n v).2 :=
      funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
    rw [hu, hv]
  rw [hpad, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
    QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_constPrep,
    QCircuit.evalChannel_prepTensorPower, QCircuit.evalChannel_prepTensorPower,
    QCircuit.evalChannel_comp, QCircuit.evalChannel_constPrep,
    QCircuit.evalChannel_comp, QCircuit.evalChannel_constPrep, QCircuit.evalChannel_id]
  rfl

/-- Composite circuit running `owsgSlotPsi`, then `Z`, then `A`. -/
noncomputable abbrev owsgRunOp {n m outW resW : ℕ} (sg : QCircuit n 0 m) (t : ℕ)
    (Z : QCircuit (((n + m * t) + m * t) + n) 0 outW) (A : QCircuit outW n resW)
    (z x₀ x₁ : Fin n → Bool) : QCircuit n n resW :=
  (owsgSlotPsi sg t z x₀ x₁).comp (Z.comp A)

/-- Non-aborting subnormalized block of **`Hyb_0(b)`** for `t(λ)` copies of the OWSG state. -/
@[expose]
noncomputable def owsgHyb0Main {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ :=
  (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) •
    ∑ p ∈ distinctPairs (n k),
      ∑ x' : Fin (n k) → Bool,
        (G.pAccept k p.1 p.2 x' : ℂ) •
          (owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k)
            (bitXor p.1 p.2) p.1 p.2).evalBranch (pureState (deletionState p.1 p.2 b)) x'

/-- **Hybrid 0** (`\widetilde{\mathcal{Z}}_\lambda^{\mathcal{A}_\lambda}(b)` for `t(λ)` copies). -/
@[expose]
noncomputable def owsgHyb0 {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    Matrix (Option (Fin (resW k) → Bool)) (Option (Fin (resW k) → Bool)) ℂ :=
  optionBlock (owsgHyb0Main G Z A k b) ((1 - (owsgHyb0Main G Z A k b).trace.re : ℝ) : ℂ)

/-- Purified joint branch state on `Bool × (Fin (resW k) → Bool)` after running `A ∘ Z` on
register `A` of `purifiedDeletionState p.1 p.2` with classical output `x'`. -/
@[expose]
noncomputable def owsgPurifiedBranch {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool))
    (x' : Fin (n k) → Bool) :
    Matrix (Bool × (Fin (resW k) → Bool)) (Bool × (Fin (resW k) → Bool)) ℂ :=
  (owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k)
    (bitXor p.1 p.2) p.1 p.2).evalBranchWithRef (pureState (purifiedDeletionState p.1 p.2)) x'

/-- Non-aborting subnormalized block of **`Hyb_1(b)`**. -/
@[expose]
noncomputable def owsgHyb1Main {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ :=
  (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) •
    ∑ p ∈ distinctPairs (n k),
      ∑ x' : Fin (n k) → Bool,
        (G.pAccept k p.1 p.2 x' : ℂ) •
          sliceLeft b (owsgPurifiedBranch G Z A k p x')

/-- **Hybrid 1** (purified experiment before projecting register `C` onto `|+⟩`/`|-⟩`). -/
@[expose]
noncomputable def owsgHyb1 {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    Matrix (Option (Fin (resW k) → Bool)) (Option (Fin (resW k) → Bool)) ℂ :=
  optionBlock (owsgHyb1Main G Z A k b) ((1 - (owsgHyb1Main G Z A k b).trace.re : ℝ) : ℂ)

/-- Non-aborting subnormalized block of **`Hyb_2(b)`**: decomposes `pAccept = w₀ + w₁` and
projects the `w₀` branch onto `|+⟩` (`hadamardProj false`) and the `w₁` branch onto `|-⟩`
(`hadamardProj true`). -/
@[expose]
noncomputable def owsgHyb2Main {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ :=
  (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) •
    ∑ p ∈ distinctPairs (n k),
      ∑ x' : Fin (n k) → Bool,
        ((G.w0 k p.1 x' : ℂ) •
          sliceLeft b ((hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
            owsgPurifiedBranch G Z A k p x' *
            (hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ))) +
        (G.w1 k p.1 p.2 x' : ℂ) •
          sliceLeft b ((hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
            owsgPurifiedBranch G Z A k p x' *
            (hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ))))

/-- **Hybrid 2** (projected onto `|+⟩` on `w₀` and `|-⟩` on `w₁`, completely independent of `b`). -/
@[expose]
noncomputable def owsgHyb2 {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    Matrix (Option (Fin (resW k) → Bool)) (Option (Fin (resW k) → Bool)) ℂ :=
  optionBlock (owsgHyb2Main G Z A k b) ((1 - (owsgHyb2Main G Z A k b).trace.re : ℝ) : ℂ)

theorem evalBranch_owsgRunOp {n m outW resW : ℕ} (sg : QCircuit n 0 m) (t : ℕ)
    (Z : QCircuit (((n + m * t) + m * t) + n) 0 outW) (A : QCircuit outW n resW)
    (z x₀ x₁ : Fin n → Bool)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x' : Fin n → Bool) :
    (owsgRunOp sg t Z A z x₀ x₁).evalBranch ρ x' =
      A.evalBranch (Z.evalChannel (owsgInput z
        (tensorPower t (sg.evalChannel (pureState (ket x₀))))
        (tensorPower t (sg.evalChannel (pureState (ket x₁)))) ρ)) x' := by
  dsimp only [owsgRunOp]
  rw [QCircuit.evalBranch_comp, evalChannel_owsgSlotPsi, QCircuit.evalBranch_comp]

theorem evalBranchWithRef_owsgRunOp {n m outW resW : ℕ} (sg : QCircuit n 0 m) (t : ℕ)
    (Z : QCircuit (((n + m * t) + m * t) + n) 0 outW) (A : QCircuit outW n resW)
    (z x₀ x₁ : Fin n → Bool)
    (ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) (x' : Fin n → Bool) :
    (owsgRunOp sg t Z A z x₀ x₁).evalBranchWithRef ρ x' =
      (Z.comp A).evalBranchWithRef ((owsgSlotPsi sg t z x₀ x₁).evalChannelWithRef ρ) x' := by
  dsimp only [owsgRunOp]
  rw [QCircuit.evalBranchWithRef_comp]

theorem owsgRunOp_eq_comp {n m outW resW : ℕ} (sg : QCircuit n 0 m) (t : ℕ)
    (Z : QCircuit (((n + m * t) + m * t) + n) 0 outW) (A : QCircuit outW n resW)
    (z x₀ x₁ : Fin n → Bool) :
    owsgRunOp sg t Z A z x₀ x₁ = (owsgSlotPsi sg t z x₀ x₁).comp (Z.comp A) := rfl

theorem owsgHyb0Main_eq_sum {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    owsgHyb0Main G Z A k b =
      (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) •
        ∑ p ∈ distinctPairs (n k),
          ∑ x' : Fin (n k) → Bool,
            (G.pAccept k p.1 p.2 x' : ℂ) •
              (owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k)
                (bitXor p.1 p.2) p.1 p.2).evalBranch
                (pureState (deletionState p.1 p.2 b)) x' := rfl

theorem owsgHyb0_eq_optionBlock {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    owsgHyb0 G Z A k b =
      optionBlock (owsgHyb0Main G Z A k b)
        ((1 - (owsgHyb0Main G Z A k b).trace.re : ℝ) : ℂ) := rfl

theorem owsgPurifiedBranch_eq {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool))
    (x' : Fin (n k) → Bool) :
    owsgPurifiedBranch G Z A k p x' =
      (owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k)
        (bitXor p.1 p.2) p.1 p.2).evalBranchWithRef
        (pureState (purifiedDeletionState p.1 p.2)) x' := rfl

theorem owsgHyb1Main_eq_sum {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    owsgHyb1Main G Z A k b =
      (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) •
        ∑ p ∈ distinctPairs (n k),
          ∑ x' : Fin (n k) → Bool,
            (G.pAccept k p.1 p.2 x' : ℂ) •
              sliceLeft b (owsgPurifiedBranch G Z A k p x') := rfl

theorem owsgHyb1_eq_optionBlock {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    owsgHyb1 G Z A k b =
      optionBlock (owsgHyb1Main G Z A k b)
        ((1 - (owsgHyb1Main G Z A k b).trace.re : ℝ) : ℂ) := rfl

theorem owsgHyb2Main_eq_sum {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    owsgHyb2Main G Z A k b =
      (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) •
        ∑ p ∈ distinctPairs (n k),
          ∑ x' : Fin (n k) → Bool,
            ((G.w0 k p.1 x' : ℂ) •
              sliceLeft b ((hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                owsgPurifiedBranch G Z A k p x' *
                (hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ))) +
            (G.w1 k p.1 p.2 x' : ℂ) •
              sliceLeft b ((hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                owsgPurifiedBranch G Z A k p x' *
                (hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)))) := rfl

theorem owsgHyb2_eq_optionBlock {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    owsgHyb2 G Z A k b =
      optionBlock (owsgHyb2Main G Z A k b)
        ((1 - (owsgHyb2Main G Z A k b).trace.re : ℝ) : ℂ) := rfl

/-- Exact independence of `owsgHyb2` from `b`: `Hyb_2(0) = Hyb_2(1)`. -/
theorem claim_owsg_hyb2 {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) :
    owsgHyb2 G Z A k false = owsgHyb2 G Z A k true := by
  have hmain : owsgHyb2Main G Z A k false = owsgHyb2Main G Z A k true := by
    unfold owsgHyb2Main
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [sliceLeft_hadamardProj_indep, sliceLeft_hadamardProj_indep]
  unfold owsgHyb2
  rw [hmain]

/-- Exact density-matrix property of `owsgHyb0`. -/
theorem owsgHyb0_isDensityMatrix {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    IsDensityMatrix (owsgHyb0 G Z A k b) := by
  have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
    Nat.cast_pos.mpr (card_distinctPairs (G.n_pos k)).1
  have hw_cast : (((distinctPairs (n k)).card : ℝ) : ℂ)⁻¹ =
      ((((distinctPairs (n k)).card : ℝ)⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv]
  have hpsd : (owsgHyb0Main G Z A k b).PosSemidef := by
    unfold owsgHyb0Main
    have hsm : ∀ (r : ℝ) (M : Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ),
        (r : ℂ) • M = r • M := fun r M ↦ by ext i j; simp [Complex.real_smul]
    rw [hw_cast, hsm]
    refine Matrix.PosSemidef.smul ?_ (by positivity)
    refine posSemidef_sum fun p hp ↦ posSemidef_sum fun x' _ ↦ ?_
    rw [hsm]
    exact Matrix.PosSemidef.smul
      (QCircuit.evalBranch_posSemidef _
        (isDensityMatrix_pureState (norm_deletionState (mem_distinctPairs.mp hp) b)).posSemidef x')
      (G.pAccept_nonneg k p.1 p.2 x')
  have htr : (owsgHyb0Main G Z A k b).trace.re ≤ 1 := by
    unfold owsgHyb0Main
    rw [hw_cast]
    simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
      ← QCircuit.outcomeProb_eq_re_trace]
    calc
      ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k),
            ∑ x' : Fin (n k) → Bool,
              G.pAccept k p.1 p.2 x' *
                (owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k)
                  (bitXor p.1 p.2) p.1 p.2).outcomeProb
                  (pureState (deletionState p.1 p.2 b)) x'
        ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k),
              ∑ x' : Fin (n k) → Bool,
                1 * (owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k)
                  (bitXor p.1 p.2) p.1 p.2).outcomeProb
                  (pureState (deletionState p.1 p.2 b)) x' := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦
            Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_right (G.pAccept_le_one k p.1 p.2 x')
              (QCircuit.outcomeProb_nonneg _
                (isDensityMatrix_pureState
                  (norm_deletionState (mem_distinctPairs.mp hp) b)).posSemidef x'))
            (by positivity)
      _ = ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ _p ∈ distinctPairs (n k), (1 : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp only [one_mul]
          exact QCircuit.sum_outcomeProb _
            (isDensityMatrix_pureState (norm_deletionState (mem_distinctPairs.mp hp) b))
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (ne_of_gt hcard_pos)]
  have him : (owsgHyb0Main G Z A k b).trace.im = 0 :=
    (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
  refine isDensityMatrix_optionBlock hpsd (sub_nonneg.mpr htr) ?_
  rw [Complex.ext_iff]
  simp [him]

/-- Exact rescaling identity `owsgHyb0Main = 2 • owsgHyb1Main` (`main.tex:953`). -/
theorem claim_owsg_hyb0_eq_two_mul_hyb1 {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    owsgHyb0Main G Z A k b = (2 : ℂ) • owsgHyb1Main G Z A k b := by
  unfold owsgHyb0Main owsgHyb1Main
  rw [smul_comm (2 : ℂ) (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ)]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [smul_comm (2 : ℂ) (G.pAccept k p.1 p.2 x' : ℂ)]
  congr 1
  have hPc : (pureState (ket b))ᴴ = pureState (ket b) := by
    ext i j; simp [pureState_apply, ket_apply]; split_ifs <;> simp
  have hslice := congrArg (sliceLeft b)
    (QCircuit.evalBranchWithRef_comm_ref
      (owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k) (bitXor p.1 p.2) p.1 p.2)
      (pureState (ket b)) (pureState (purifiedDeletionState p.1 p.2)) x')
  rw [hPc, projComp_purifiedDeletionState p.1 p.2 b,
    QCircuit.evalBranchWithRef_smul, QCircuit.evalBranchWithRef_kronecker] at hslice
  have h1 :
      sliceLeft b ((pureState (ket b) ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
        (owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k)
          (bitXor p.1 p.2) p.1 p.2).evalBranchWithRef
          (pureState (purifiedDeletionState p.1 p.2)) x' *
        (pureState (ket b) ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ))) =
      sliceLeft b (owsgPurifiedBranch G Z A k p x') := by
    ext i j
    simp only [sliceLeft_apply, Matrix.mul_apply,
      kroneckerMap_apply, pureState_apply, ket_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single b (fun b₂ hb₂ ↦ by simp [hb₂]),
      Fintype.sum_eq_single j (fun q₂ hq₂ ↦ by simp [hq₂]),
      Fintype.sum_eq_single b (fun b₁ hb₁ ↦ by simp [hb₁]),
      Fintype.sum_eq_single i (fun q₁ hq₁ ↦ by simp [Ne.symm hq₁])]
    simp [owsgPurifiedBranch]
  have h2 :
      sliceLeft b ((((1 / 2 : ℝ) : ℂ) • (pureState (ket b) ⊗ₖ
        (owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k)
          (bitXor p.1 p.2) p.1 p.2).evalBranch (pureState (deletionState p.1 p.2 b)) x'))) =
      ((1 / 2 : ℝ) : ℂ) • (owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k)
        (bitXor p.1 p.2) p.1 p.2).evalBranch (pureState (deletionState p.1 p.2 b)) x' := by
    ext i j
    simp [sliceLeft_apply, pureState_apply, ket_apply]
  rw [h1, h2] at hslice
  calc
    (owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k)
        (bitXor p.1 p.2) p.1 p.2).evalBranch (pureState (deletionState p.1 p.2 b)) x'
      = (2 : ℂ) • (((1 / 2 : ℝ) : ℂ) •
          (owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k)
            (bitXor p.1 p.2) p.1 p.2).evalBranch (pureState (deletionState p.1 p.2 b)) x') := by
        rw [smul_smul]; norm_num
    _ = (2 : ℂ) • sliceLeft b (owsgPurifiedBranch G Z A k p x') := by rw [← hslice]

end Papers.arxiv_2304_09846
