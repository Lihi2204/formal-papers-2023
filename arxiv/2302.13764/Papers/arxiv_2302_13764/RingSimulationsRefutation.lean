module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.RingSimulationsDefs

import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.ConstDepth
import CslibFrontier.Computability.Circuit.Boolean.ModGates
import CslibFrontier.Computability.Circuit.Boolean.Smolensky
import CslibFrontier.Computability.Circuit.Boolean.Unbounded
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Refutation of Theorem 5.3(1): `AC^0_{𝔽_3} ≠_sim AC^0_{𝔽_2}`

This module formally refutes item (1) of Theorem 5.3 (`\label{theorem:ac-sim}`,
`arxiv_ringcircs.tex:1766`) of Timon Barlag, Florian Chudigiewitsch, and Sabrina Alexandra Gaube,
*"Logical Characterization of Algebraic Circuit Classes over Integral Domains"*
(`arXiv:2302.13764`), which claims `AC^i_{𝔽_p} =_sim AC^i_{𝔽_q}` for all prime powers `p, q`
and `i ∈ ℕ`:

* `sumNeZeroZMod3_mem_ac0`: the `MOD_3` nonzero-sum language over `𝔽_3 = ZMod 3` lies in
  `AC^0_{ZMod 3}` (for any order relation `<` on `ZMod 3`), computed in depth 2 by `(∑ x_j)^2`.
* `not_ac0_simSub_zmod3_zmod2`, `not_ac0_simEq_zmod3_zmod2`: any `AC^0`-simulation map from
  `ZMod 3` to `ZMod 2` compiles wire-for-wire into `AC^0[2]`, placing `MOD_3` in `AC^0[2]` and
  contradicting Smolensky's lower bound (`Boolean.Smolensky.modGate_notMem_AC0Mod`).
* `theorem53_item1_refutation_witness`: non-vacuity witness exhibiting canonical linear orders on
  `ZMod 3` and `ZMod 2` satisfying all standing hypotheses of Theorem 5.3(1).
-/

namespace Papers.arxiv_2302_13764

open PaperLib PaperLib.OrderedRingCircuit Cslib Cslib.Circuits

public section

/-! ## Refutation of Theorem 5.3(1): `AC^0_{𝔽_3} ⊈_sim AC^0_{𝔽_2}` -/

section Theorem53Item1Refutation

/-- The `MOD_3` nonzero-sum language over `𝔽_3 = ZMod 3`. -/
def sumNeZeroZMod3 : Language (ZMod 3) :=
  { w : List (ZMod 3) | w.sum ≠ 0 }

/-- `sumNeZeroZMod3` lies in `AC^0_{ZMod 3}` for every order relation `lt3 : LT (ZMod 3)`:
computing `(∑_j x_j)^2` via one unbounded addition gate and one multiplication gate yields `0`
when `∑ x_j = 0` and `1` when `∑ x_j ∈ {1, 2}`. -/
theorem sumNeZeroZMod3_mem_ac0 (lt3 : LT (ZMod 3)) :
    sumNeZeroZMod3 ∈ @ACRing (ZMod 3) _ lt3 0 := by
  let _ : LT (ZMod 3) := lt3
  rw [ACRing_eq_AC, mem_AC_iff]
  refine ⟨4, fun n => 3 * ((n + 2) * 7 + 1), by fun_prop, fun n => ?_⟩
  let sCirc : AlgebraicCircuit (ZMod 3) n 1 :=
    bigSumCirc (fun j : Fin n => inputCirc (ZMod 3) n j)
  let C₀ : AlgebraicCircuit (ZMod 3) n 1 := mulCirc sCirc sCirc
  have hsSize : sCirc.size ≤ 1 := by
    simpa using size_bigSumCirc_le (S := 0) (fun j : Fin n => inputCirc (ZMod 3) n j)
      (fun j => by rw [size_inputCirc])
  have hC0Size : C₀.size ≤ 3 := by
    rw [size_mulCirc]
    omega
  have hC0Depth : C₀.depth ≤ 2 :=
    depth_mulCirc_le sCirc sCirc
      (depth_bigSumCirc_le (D := 0) _ (fun j => by rw [depth_inputCirc]))
      (depth_bigSumCirc_le (D := 0) _ (fun j => by rw [depth_inputCirc]))
  have hC0Fan : C₀.FanInAtMost (n + 2) :=
    fanIn_mulCirc sCirc sCirc
      (fanIn_bigSumCirc _ (fun j => fanIn_inputCirc _ _ _ _) (by simp))
      (fanIn_bigSumCirc _ (fun j => fanIn_inputCirc _ _ _ _) (by simp))
      (by omega)
  have hC0Dec : DecidesSlice C₀ (sumNeZeroZMod3.slice n) := by
    rw [decidesSlice_iff]
    intro x
    simp only [C₀, sCirc, eval_mulCirc, eval_bigSumCirc, eval_inputCirc]
    have hsq : ∀ a : ZMod 3, a * a = if a ≠ 0 then 1 else 0 := by decide
    rw [hsq]
    by_cases hsum : (∑ j : Fin n, x j) ≠ 0
    · have ht : sumNeZeroZMod3.slice n x = true := by
        rw [Language.slice_eq_true_iff]
        change (List.ofFn x).sum ≠ 0
        rwa [List.sum_ofFn]
      simp [hsum, ht]
    · have hf : sumNeZeroZMod3.slice n x = false := by
        cases h : sumNeZeroZMod3.slice n x with
        | false => rfl
        | true =>
          rw [Language.slice_eq_true_iff] at h
          change (List.ofFn x).sum ≠ 0 at h
          rw [List.sum_ofFn] at h
          exact absurd h hsum
      simp [hsum, hf]
  obtain ⟨C', hsimp', -, -, heval', hd', hsz', -⟩ := exists_simple_balanced_circuit C₀ hC0Fan
  refine ⟨C', hsimp', ?_, ?_, ?_⟩
  · rw [decidesSlice_iff]
    intro x
    rw [congrFun (congrFun heval' x) 0, decidesSlice_iff.mp hC0Dec x]
  · simp only [pow_zero, mul_one]
    exact hd'.trans (by omega)
  · have hpdepth : C₀.program.depth ≤ C₀.size := by
      have haux : ∀ {g : ℕ} (p : Program (algSignature (ZMod 3)) n g), p.depth ≤ g := by
        intro g p
        induction p with
        | empty => simp
        | gate p' line ih =>
          rw [Program.depth_gate]
          refine max_le (ih.trans (Nat.le_succ _)) ?_
          exact (Line.depth_le_add_one_iff line p'.wireDepths).mpr fun a =>
            (p'.wireDepths_le_depth (line.wires a)).trans ih
      exact haux C₀.program
    have h1 : (n + 2) * (2 * C₀.program.depth + 1) + 1 ≤ (n + 2) * 7 + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (n + 2) (by omega)) 1
    exact hsz'.trans (Nat.mul_le_mul hC0Size h1)

private def z2b (z : ZMod 2) : Bool := decide (z = 1)
private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem z2b_b2z (b : Bool) : z2b (b2z b) = b := by
  cases b <;> decide

private theorem b2z_z2b (z : ZMod 2) : b2z (z2b z) = z := by
  revert z
  decide

private theorem z2b_sum_b2z {m : ℕ} (x : Fin m → Bool) :
    z2b (∑ j : Fin m, b2z (x j)) = Boolean.modGate 2 m x := by
  have hsum : (∑ j : Fin m, b2z (x j)) =
      ((Finset.univ.filter (fun j : Fin m => x j = true)).card : ZMod 2) := by
    simp [b2z, Finset.sum_boole]
  rw [hsum, Boolean.modGate]
  set k : ℕ := (Finset.univ.filter (fun j : Fin m => x j = true)).card
  have hmod : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod k 2).symm
  rw [z2b, hmod]
  have hlt : k % 2 < 2 := Nat.mod_lt k (by omega)
  match k % 2, hlt with
  | 0, _ => decide
  | 1, _ => decide

private theorem z2b_prod_b2z {m : ℕ} (x : Fin m → Bool) :
    z2b (∏ j : Fin m, b2z (x j)) = decide (∀ j : Fin m, x j = true) := by
  by_cases hall : ∀ j : Fin m, x j = true
  · have hp : (∏ j : Fin m, b2z (x j)) = 1 :=
      Finset.prod_eq_one fun j _ => by simp [b2z, hall j]
    rw [hp]
    symm
    change decide (∀ j : Fin m, x j = true) = true
    exact decide_eq_true hall
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hfalse : x j₀ = false := by cases hx : x j₀ <;> simp_all
    have hp : (∏ j : Fin m, b2z (x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [b2z, hfalse])
    have hnot : ¬ (∀ j : Fin m, x j = true) := fun h => by
      have := h j₀; rw [hfalse] at this; exact Bool.false_ne_true this
    rw [hp]
    symm
    change decide (∀ j : Fin m, x j = true) = false
    exact decide_eq_false hnot

private def zmod2Lit (C : Circuit Boolean.Unbounded.extSignature 2 1) (val : Bool) :
    Circuit Boolean.Unbounded.extSignature 2 1 :=
  if val then C else Boolean.Unbounded.notCircuit Boolean.Unbounded.toExt C

private theorem zmod2Lit_depth_le (C : Circuit Boolean.Unbounded.extSignature 2 1) (val : Bool)
    (hC : C.depth = 0) : (zmod2Lit C val).depth ≤ 1 := by
  cases val
  · exact (Boolean.Unbounded.depth_notCircuit_le C).trans (by omega)
  · simp [zmod2Lit, hC]

private theorem zmod2Lit_size_le (C : Circuit Boolean.Unbounded.extSignature 2 1) (val : Bool)
    (hC : C.size = 0) : (zmod2Lit C val).size ≤ 1 := by
  cases val
  · simp [zmod2Lit, Boolean.Unbounded.size_notCircuit, hC]
  · simp [zmod2Lit, hC]

private theorem zmod2Lit_eval (C : Circuit Boolean.Unbounded.extSignature 2 1) (val : Bool)
    (v : Fin 2 → Bool) :
    (zmod2Lit C val).eval (Boolean.Unbounded.extInterpretation (Boolean.modGate 2)) v 0 =
      (C.eval (Boolean.Unbounded.extInterpretation (Boolean.modGate 2)) v 0 == val) := by
  cases val <;>
    simp [zmod2Lit, Boolean.Unbounded.eval_notCircuit]

private noncomputable def zmod2Term (lt2 : LT (ZMod 2)) (a b : Bool) :
    Circuit Boolean.Unbounded.extSignature 2 1 :=
  if @decide (@LT.lt (ZMod 2) lt2 (b2z a) (b2z b)) (Classical.propDecidable _) then
    Boolean.Unbounded.binCircuit Boolean.Unbounded.toExt (.and 2) rfl
      (zmod2Lit (Circuit.wiring Boolean.Unbounded.extSignature (fun _ => (0 : Fin 2))) a)
      (zmod2Lit (Circuit.wiring Boolean.Unbounded.extSignature (fun _ => (1 : Fin 2))) b)
  else Boolean.Unbounded.constCircuit Boolean.Unbounded.toExt false

private theorem zmod2Term_depth_le (lt2 : LT (ZMod 2)) (a b : Bool) :
    (zmod2Term lt2 a b).depth ≤ 2 := by
  unfold zmod2Term
  split_ifs
  · refine (Boolean.Unbounded.depth_binCircuit_le (.and 2) rfl _ _).trans ?_
    have h1 := zmod2Lit_depth_le
      (Circuit.wiring Boolean.Unbounded.extSignature (fun _ => (0 : Fin 2))) a
      (Circuit.depth_wiring _)
    have h2 := zmod2Lit_depth_le
      (Circuit.wiring Boolean.Unbounded.extSignature (fun _ => (1 : Fin 2))) b
      (Circuit.depth_wiring _)
    omega
  · exact (Boolean.Unbounded.depth_constCircuit_le _).trans (by omega)

private theorem zmod2Term_size_le (lt2 : LT (ZMod 2)) (a b : Bool) :
    (zmod2Term lt2 a b).size ≤ 3 := by
  unfold zmod2Term
  split_ifs
  · rw [Boolean.Unbounded.size_binCircuit]
    have h1 := zmod2Lit_size_le
      (Circuit.wiring Boolean.Unbounded.extSignature (fun _ => (0 : Fin 2))) a
      (Circuit.size_wiring _)
    have h2 := zmod2Lit_size_le
      (Circuit.wiring Boolean.Unbounded.extSignature (fun _ => (1 : Fin 2))) b
      (Circuit.size_wiring _)
    omega
  · simp [Boolean.Unbounded.size_constCircuit]

private theorem zmod2Term_eval (lt2 : LT (ZMod 2)) (a b : Bool) (v : Fin 2 → Bool) :
    (zmod2Term lt2 a b).eval (Boolean.Unbounded.extInterpretation (Boolean.modGate 2)) v 0 =
      (@decide (@LT.lt (ZMod 2) lt2 (b2z a) (b2z b)) (Classical.propDecidable _) &&
        (v 0 == a) && (v 1 == b)) := by
  unfold zmod2Term
  split_ifs with h
  · rw [Boolean.Unbounded.eval_binCircuit_and, zmod2Lit_eval, zmod2Lit_eval,
      Circuit.eval_wiring, Circuit.eval_wiring, h]
    simp
  · have hfalse : @decide (@LT.lt (ZMod 2) lt2 (b2z a) (b2z b)) (Classical.propDecidable _) =
        false := by
      cases hd : @decide (@LT.lt (ZMod 2) lt2 (b2z a) (b2z b)) (Classical.propDecidable _)
      · rfl
      · exact absurd hd h
    rw [Boolean.Unbounded.eval_constCircuit, hfalse]
    rfl

private noncomputable def zmod2OpGadget (lt2 : LT (ZMod 2)) (op : AlgOp (ZMod 2)) :
    Circuit Boolean.Unbounded.extSignature op.arity 1 :=
  match op with
  | .const c => Boolean.Unbounded.constCircuit Boolean.Unbounded.toExt (z2b c)
  | .add m => Circuit.oneGate (σ := Boolean.Unbounded.extSignature) (.gate (m + 1)) id
  | .mul m => Circuit.oneGate (σ := Boolean.Unbounded.extSignature) (.ac (.and (m + 1))) id
  | .lt =>
    Boolean.Unbounded.binCircuit Boolean.Unbounded.toExt (.or 2) rfl
      (Boolean.Unbounded.binCircuit Boolean.Unbounded.toExt (.or 2) rfl
        (zmod2Term lt2 false false) (zmod2Term lt2 false true))
      (Boolean.Unbounded.binCircuit Boolean.Unbounded.toExt (.or 2) rfl
        (zmod2Term lt2 true false) (zmod2Term lt2 true true))

private theorem zmod2OpGadget_depth_le (lt2 : LT (ZMod 2)) (op : AlgOp (ZMod 2)) :
    (zmod2OpGadget lt2 op).depth ≤ 4 := by
  cases op with
  | const c => exact (Boolean.Unbounded.depth_constCircuit_le _).trans (by omega)
  | add m => rw [zmod2OpGadget, Circuit.depth_oneGate]; omega
  | mul m => rw [zmod2OpGadget, Circuit.depth_oneGate]; omega
  | lt =>
    dsimp only [zmod2OpGadget]
    refine (Boolean.Unbounded.depth_binCircuit_le (.or 2) rfl _ _).trans ?_
    have hL := (Boolean.Unbounded.depth_binCircuit_le (φ := Boolean.Unbounded.toExt) (.or 2) rfl
      (zmod2Term lt2 false false) (zmod2Term lt2 false true)).trans
      (Nat.add_le_add_right (max_le (zmod2Term_depth_le lt2 false false)
        (zmod2Term_depth_le lt2 false true)) 1)
    have hR := (Boolean.Unbounded.depth_binCircuit_le (φ := Boolean.Unbounded.toExt) (.or 2) rfl
      (zmod2Term lt2 true false) (zmod2Term lt2 true true)).trans
      (Nat.add_le_add_right (max_le (zmod2Term_depth_le lt2 true false)
        (zmod2Term_depth_le lt2 true true)) 1)
    omega

private theorem zmod2OpGadget_size_le (lt2 : LT (ZMod 2)) (op : AlgOp (ZMod 2)) :
    (zmod2OpGadget lt2 op).size ≤ 15 := by
  cases op with
  | const c => simp [zmod2OpGadget, Boolean.Unbounded.size_constCircuit]
  | add m => simp [zmod2OpGadget, Circuit.size_oneGate]
  | mul m => simp [zmod2OpGadget, Circuit.size_oneGate]
  | lt =>
    dsimp only [zmod2OpGadget]
    simp only [Boolean.Unbounded.size_binCircuit]
    have h00 := zmod2Term_size_le lt2 false false
    have h01 := zmod2Term_size_le lt2 false true
    have h10 := zmod2Term_size_le lt2 true false
    have h11 := zmod2Term_size_le lt2 true true
    omega

private theorem zmod2OpGadget_eval (lt2 : LT (ZMod 2)) (op : AlgOp (ZMod 2))
    (v : Fin op.arity → Bool) :
    (zmod2OpGadget lt2 op).eval (Boolean.Unbounded.extInterpretation (Boolean.modGate 2)) v 0 =
      z2b (@algInterpretation (ZMod 2) _ lt2 op (fun a => b2z (v a))) := by
  let _ : LT (ZMod 2) := lt2
  cases op with
  | const c =>
    simp [zmod2OpGadget, Boolean.Unbounded.eval_constCircuit]
  | add m =>
    simp only [zmod2OpGadget, Circuit.eval_oneGate, Boolean.Unbounded.extInterpretation_gate,
      algInterpretation_add, id_eq]
    exact (z2b_sum_b2z v).symm
  | mul m =>
    simp only [zmod2OpGadget, Circuit.eval_oneGate, Boolean.Unbounded.extInterpretation_ac,
      Boolean.Unbounded.interpretation_and, algInterpretation_mul, id_eq]
    exact (z2b_prod_b2z v).symm
  | lt =>
    simp only [zmod2OpGadget, Boolean.Unbounded.eval_binCircuit_or, algInterpretation_lt]
    rw [zmod2Term_eval, zmod2Term_eval, zmod2Term_eval, zmod2Term_eval]
    have hz : z2b (@ite (ZMod 2) (@LT.lt (ZMod 2) lt2 (b2z (v 0)) (b2z (v 1)))
        (Classical.propDecidable _) 1 0) =
        @decide (@LT.lt (ZMod 2) lt2 (b2z (v 0)) (b2z (v 1))) (Classical.propDecidable _) := by
      by_cases h : @LT.lt (ZMod 2) lt2 (b2z (v 0)) (b2z (v 1)) <;> simp [z2b, h]
    rw [hz]
    cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp

private structure CompiledBoolProg (N g : ℕ) where
  size : ℕ
  prog : Program Boolean.Unbounded.extSignature N size
  mapWire : Wire N g → Wire N size

private noncomputable def compileZMod2Prog (lt2 : LT (ZMod 2)) {N : ℕ} :
    {g : ℕ} → Program (algSignature (ZMod 2)) N g → CompiledBoolProg N g
  | 0, .empty =>
    { size := 0
      prog := .empty
      mapWire := id }
  | _ + 1, .gate p line =>
    let prev := compileZMod2Prog lt2 p
    let G := zmod2OpGadget lt2 line.op
    let feed : Fin line.op.arity → Wire N prev.size := fun a => prev.mapWire (line.wires a)
    { size := prev.size + G.size
      prog := prev.prog.append feed G.program
      mapWire := fun w =>
        match w with
        | .input i => (prev.mapWire (.input i)).castAdd G.size
        | .gate k =>
          Fin.lastCases (Program.appendedWire feed (G.outputs 0))
            (fun k' => (prev.mapWire (.gate k')).castAdd G.size) k }

private theorem compileZMod2Prog_trace (lt2 : LT (ZMod 2)) {N : ℕ} :
    ∀ {g : ℕ} (p : Program (algSignature (ZMod 2)) N g) (x : Fin N → Bool) (w : Wire N g),
      (compileZMod2Prog lt2 p).prog.trace
        (Boolean.Unbounded.extInterpretation (Boolean.modGate 2)) x
        ((compileZMod2Prog lt2 p).mapWire w) =
      z2b (p.trace (@algInterpretation (ZMod 2) _ lt2) (fun i => b2z (x i)) w)
  | 0, .empty, x, w => by
    cases w with
    | input i => exact (z2b_b2z (x i)).symm
    | gate k => exact Fin.elim0 k
  | g + 1, .gate p line, x, w => by
    have ih := compileZMod2Prog_trace lt2 p x
    let prev := compileZMod2Prog lt2 p
    let G := zmod2OpGadget lt2 line.op
    let feed : Fin line.op.arity → Wire N prev.size := fun a => prev.mapWire (line.wires a)
    cases w with
    | input i =>
      change (prev.prog.append feed G.program).trace _ x
          ((prev.mapWire (.input i)).castAdd G.size) = _
      rw [Program.trace_append_castAdd]
      exact (ih (.input i)).trans
        (Program.trace_gate_castSucc p line (@algInterpretation (ZMod 2) _ lt2)
          (fun j => b2z (x j)) (.input i) ▸ rfl)
    | gate k =>
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · change (prev.prog.append feed G.program).trace _ x
            (Fin.lastCases (Program.appendedWire feed (G.outputs 0))
              (fun k' => (prev.mapWire (.gate k')).castAdd G.size) (Fin.last g)) = _
        rw [Fin.lastCases_last, Program.trace_append_appendedWire, Program.trace_gate_last]
        have hG := zmod2OpGadget_eval lt2 line.op
          (fun a => prev.prog.trace (Boolean.Unbounded.extInterpretation (Boolean.modGate 2)) x
            (feed a))
        change G.eval (Boolean.Unbounded.extInterpretation (Boolean.modGate 2))
          (fun a => prev.prog.trace _ x (feed a)) 0 = _
        rw [hG]
        congr 1
        congr 1
        funext a
        rw [ih (line.wires a), b2z_z2b]
      · change (prev.prog.append feed G.program).trace _ x
            (Fin.lastCases (Program.appendedWire feed (G.outputs 0))
              (fun k'' => (prev.mapWire (.gate k'')).castAdd G.size) k'.castSucc) = _
        rw [Fin.lastCases_castSucc, Program.trace_append_castAdd]
        exact (ih (.gate k')).trans
          (congrArg z2b (Program.trace_gate_castSucc p line (@algInterpretation (ZMod 2) _ lt2)
            (fun j => b2z (x j)) (.gate k')).symm)

private theorem compileZMod2Prog_depth_le (lt2 : LT (ZMod 2)) {N : ℕ} :
    ∀ {g : ℕ} (p : Program (algSignature (ZMod 2)) N g) (w : Wire N g),
      (compileZMod2Prog lt2 p).prog.wireDepths ((compileZMod2Prog lt2 p).mapWire w) ≤
        4 * p.wireDepths w
  | 0, .empty, w => by
    cases w with
    | input _ => simp [compileZMod2Prog]
    | gate k => exact Fin.elim0 k
  | g + 1, .gate p line, w => by
    have ih := compileZMod2Prog_depth_le lt2 p
    let prev := compileZMod2Prog lt2 p
    let G := zmod2OpGadget lt2 line.op
    let feed : Fin line.op.arity → Wire N prev.size := fun a => prev.mapWire (line.wires a)
    cases w with
    | input i =>
      change (prev.prog.append feed G.program).wireDepths
          ((prev.mapWire (.input i)).castAdd G.size) ≤ _
      rw [Program.wireDepths_append_castAdd]
      exact ih (.input i)
    | gate k =>
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · change (prev.prog.append feed G.program).wireDepths
            (Fin.lastCases (Program.appendedWire feed (G.outputs 0))
              (fun k' => (prev.mapWire (.gate k')).castAdd G.size) (Fin.last g)) ≤ _
        rw [Fin.lastCases_last]
        have hpos := Line.depth_pos line p.wireDepths
        have hfeed : ∀ a, prev.prog.wireDepths (feed a) ≤ 4 * (line.depth p.wireDepths - 1) := by
          intro a
          have h1 := ih (line.wires a)
          have h2 := (Line.depth_le_add_one_iff line p.wireDepths
            (d := line.depth p.wireDepths - 1)).mp (by omega) a
          exact h1.trans (Nat.mul_le_mul_left 4 h2)
        have happ := Program.wireDepths_append_appendedWire_le prev.prog feed hfeed
          G.program (G.outputs 0)
        have hG : G.program.wireDepths (G.outputs 0) ≤ 4 :=
          (G.outputDepths_le_depth 0).trans (zmod2OpGadget_depth_le lt2 line.op)
        have hgateDepth :
            (p.gate line).wireDepths (.gate (Fin.last g)) = line.depth p.wireDepths := by
          rw [Program.wireDepths_gateWire, Program.depths_gate_last]
        rw [hgateDepth]
        omega
      · change (prev.prog.append feed G.program).wireDepths
            (Fin.lastCases (Program.appendedWire feed (G.outputs 0))
              (fun k'' => (prev.mapWire (.gate k'')).castAdd G.size) k'.castSucc) ≤ _
        rw [Fin.lastCases_castSucc, Program.wireDepths_append_castAdd]
        have hgate : (p.gate line).wireDepths (.gate k'.castSucc) = p.wireDepths (.gate k') :=
          Program.wireDepths_gate_castSucc p line (.gate k')
        rw [hgate]
        exact ih (.gate k')

private theorem compileZMod2Prog_size_le (lt2 : LT (ZMod 2)) {N : ℕ} :
    ∀ {g : ℕ} (p : Program (algSignature (ZMod 2)) N g),
      (compileZMod2Prog lt2 p).size ≤ 15 * g
  | 0, .empty => Nat.zero_le _
  | g + 1, .gate p line => by
    have ih := compileZMod2Prog_size_le lt2 p
    have hG := zmod2OpGadget_size_le lt2 line.op
    change (compileZMod2Prog lt2 p).size + (zmod2OpGadget lt2 line.op).size ≤ 15 * (g + 1)
    omega

private noncomputable def compileZMod2Circuit (lt2 : LT (ZMod 2)) {N : ℕ}
    (C : AlgebraicCircuit (ZMod 2) N 1) : Circuit Boolean.Unbounded.extSignature N 1 :=
  let comp := compileZMod2Prog lt2 C.program
  { size := comp.size
    program := comp.prog
    outputs := fun j => comp.mapWire (C.outputs j) }

private theorem compileZMod2Circuit_spec (lt2 : LT (ZMod 2)) {N : ℕ}
    (C : AlgebraicCircuit (ZMod 2) N 1) :
    (∀ x : Fin N → Bool,
      (compileZMod2Circuit lt2 C).eval
        (Boolean.Unbounded.extInterpretation (Boolean.modGate 2)) x 0 =
        z2b (C.eval (@algInterpretation (ZMod 2) _ lt2) (fun i => b2z (x i)) 0)) ∧
    (compileZMod2Circuit lt2 C).depth ≤ 4 * C.depth ∧
    (compileZMod2Circuit lt2 C).size ≤ 15 * C.size := by
  refine ⟨fun x => compileZMod2Prog_trace lt2 C.program x (C.outputs 0), ?_,
    compileZMod2Prog_size_le lt2 C.program⟩
  rw [Circuit.depth_le_iff]
  intro j
  exact (compileZMod2Prog_depth_le lt2 C.program (C.outputs j)).trans
    (Nat.mul_le_mul_left 4 (C.outputDepths_le_depth j))

/-- **Refutation of Theorem 5.3(1)** (`arxiv_ringcircs.tex:1766`):
`AC^0_{𝔽_3} ⊈_sim AC^0_{𝔽_2}` for ANY choice of order relations `lt3 : LT (ZMod 3)` and
`lt2 : LT (ZMod 2)`. Any `AC^0`-simulation map from `ZMod 3` to `ZMod 2` would place `MOD_3` inside
`AC^0[2]`, contradicting Smolensky's lower bound (`Boolean.Smolensky.modGate_notMem_AC0Mod`). -/
theorem not_ac0_simSub_zmod3_zmod2 (lt3 : LT (ZMod 3)) (lt2 : LT (ZMod 2)) :
    ¬ SimSub (@ACRing (ZMod 3) _ lt3 0) (@ACRing (ZMod 2) _ lt2 0) := by
  let _ : LT (ZMod 3) := lt3
  let _ : LT (ZMod 2) := lt2
  rw [simSub_iff]
  rintro ⟨f, hf⟩
  let A : BlockLang (ZMod 3) 1 := { xs | (xs.map fun x => x 0).sum ≠ 0 }
  have hFlatA : flattenBlockLang A = sumNeZeroZMod3 := by
    have hflatMap1 : ∀ ys : List (Fin 1 → ZMod 3),
        ys.flatMap List.ofFn = ys.map (fun x => x 0) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons x xs' ih => simp [List.ofFn_succ, ih]
    have hmapFlat1 : ∀ ws : List (ZMod 3),
        ws = (ws.map fun a (_ : Fin 1) => a).flatMap List.ofFn := by
      intro ws
      induction ws with
      | nil => rfl
      | cons a as ih => simp [List.ofFn_succ, ← ih]
    ext w
    rw [mem_flattenBlockLang_iff]
    change (∃ xs ∈ A, w = xs.flatMap List.ofFn) ↔ w.sum ≠ 0
    constructor
    · rintro ⟨xs, hxs, rfl⟩
      rw [hflatMap1]
      exact hxs
    · intro hw
      refine ⟨w.map (fun a _ => a), ?_, hmapFlat1 w⟩
      change ((w.map fun a (_ : Fin 1) => a).map fun x => x 0).sum ≠ 0
      simpa [List.map_map, Function.comp_def] using hw
  have hMemA : MemBlockClass (@ACRing (ZMod 3) _ lt3 0) 1 A := by
    rw [memBlockClass_iff, hFlatA]
    exact sumNeZeroZMod3_mem_ac0 lt3
  obtain ⟨ℓ, hℓpos, B, hℓ, hMemB, -, hiff⟩ := (isSimMap_iff.mp hf).2 1 Nat.one_pos A hMemA
  rw [memBlockClass_iff, ACRing_eq_AC, mem_AC_iff] at hMemB
  obtain ⟨c_depth, s, hs, hCirc⟩ := hMemB
  have hMod3 : Language.ofSlices (Boolean.modGate 3) ∈ Boolean.AC0Mod 2 := by
    rw [Boolean.AC0Mod, Boolean.ConstDepth.mem_iff]
    let e0 : Fin ℓ → Bool := fun r =>
      z2b ((f (List.ofFn fun _ : Fin 1 => (0 : ZMod 3))).get (r.cast (hℓ _).symm))
    let e1 : Fin ℓ → Bool := fun r =>
      z2b ((f (List.ofFn fun _ : Fin 1 => (1 : ZMod 3))).get (r.cast (hℓ _).symm))
    refine ⟨4 * c_depth + 1, fun n => 15 * s (n * ℓ) + n * ℓ, ?_, fun n => ?_⟩
    · have hmul : PolynomiallyBounded (fun n => n * ℓ) := by fun_prop
      have hcomp : PolynomiallyBounded (fun n => s (n * ℓ)) := hs.comp hmul
      fun_prop
    · obtain ⟨C, -, hDecC, hDepthC, hSizeC⟩ := hCirc (n * ℓ)
      let Cbool := compileZMod2Circuit lt2 C
      obtain ⟨hEvalB, hDepthB, hSizeB⟩ := compileZMod2Circuit_spec lt2 C
      let bitCirc (q : Fin (n * ℓ)) : Circuit Boolean.Unbounded.extSignature n 1 :=
        let j : Fin n := (finProdFinEquiv.symm q).1
        let r : Fin ℓ := (finProdFinEquiv.symm q).2
        match e0 r, e1 r with
        | false, false => Boolean.Unbounded.constCircuit Boolean.Unbounded.toExt false
        | true, true => Boolean.Unbounded.constCircuit Boolean.Unbounded.toExt true
        | false, true => Circuit.wiring Boolean.Unbounded.extSignature (fun _ => j)
        | true, false =>
          Boolean.Unbounded.notCircuit Boolean.Unbounded.toExt
            (Circuit.wiring Boolean.Unbounded.extSignature (fun _ => j))
      have hBitEval : ∀ (w : Fin n → Bool) (q : Fin (n * ℓ)),
          (bitCirc q).eval (Boolean.Unbounded.extInterpretation (Boolean.modGate 2)) w 0 =
            if w (finProdFinEquiv.symm q).1 then e1 (finProdFinEquiv.symm q).2
            else e0 (finProdFinEquiv.symm q).2 := by
        intro w q
        dsimp only [bitCirc]
        cases h0 : e0 (finProdFinEquiv.symm q).2 <;>
          cases h1 : e1 (finProdFinEquiv.symm q).2
        · simp [Boolean.Unbounded.eval_constCircuit]
        · rw [Circuit.eval_wiring]
          dsimp only [Function.comp_def]
          cases w (finProdFinEquiv.symm q).1 <;> rfl
        · rw [Boolean.Unbounded.eval_notCircuit, Circuit.eval_wiring]
          dsimp only [Function.comp_def]
          cases w (finProdFinEquiv.symm q).1 <;> rfl
        · simp [Boolean.Unbounded.eval_constCircuit]
      have hBitDepth : ∀ q : Fin (n * ℓ), (bitCirc q).depth ≤ 1 := by
        intro q
        dsimp only [bitCirc]
        cases e0 (finProdFinEquiv.symm q).2 <;> cases e1 (finProdFinEquiv.symm q).2
        · exact Boolean.Unbounded.depth_constCircuit_le _
        · rw [Circuit.depth_wiring]; omega
        · exact (Boolean.Unbounded.depth_notCircuit_le _).trans (by rw [Circuit.depth_wiring])
        · exact Boolean.Unbounded.depth_constCircuit_le _
      have hBitSize : ∀ q : Fin (n * ℓ), (bitCirc q).size ≤ 1 := by
        intro q
        dsimp only [bitCirc]
        cases e0 (finProdFinEquiv.symm q).2 <;> cases e1 (finProdFinEquiv.symm q).2
        · simp [Boolean.Unbounded.size_constCircuit]
        · rw [Circuit.size_wiring]; omega
        · simp [Boolean.Unbounded.size_notCircuit, Circuit.size_wiring]
        · simp [Boolean.Unbounded.size_constCircuit]
      let D : Circuit Boolean.Unbounded.extSignature n 1 := Cbool.comp (Circuit.pi bitCirc)
      refine ⟨D, fun w => ?_, ?_, ?_⟩
      · funext outIdx
        have hout0 : outIdx = 0 := Subsingleton.elim outIdx 0
        subst hout0
        rw [single_apply, Language.slice_ofSlices]
        simp only [D, Cbool, Circuit.eval_comp, Circuit.eval_pi, hEvalB]
        let xs : List (Fin 1 → ZMod 3) :=
          List.ofFn fun j : Fin n => (fun _ : Fin 1 => if w j then (1 : ZMod 3) else 0)
        let y : Fin (n * ℓ) → ZMod 2 := fun q =>
          b2z ((bitCirc q).eval (Boolean.Unbounded.extInterpretation (Boolean.modGate 2)) w 0)
        have hyEq : List.ofFn y = (mapBlocks f hℓ xs).flatMap List.ofFn := by
          have hlenR : ((mapBlocks f hℓ xs).flatMap List.ofFn).length = n * ℓ := by
            rw [mapBlocks_eq]
            simp [xs, List.length_flatMap, List.map_ofFn, Function.comp_def]
          refine List.ext_get (by rw [List.length_ofFn, hlenR]) fun idx h₁ h₂ => ?_
          rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn]
          have hq : idx < n * ℓ := by simpa [List.length_ofFn] using h₁
          let q : Fin (n * ℓ) := ⟨idx, hq⟩
          let j : Fin n := (finProdFinEquiv.symm q).1
          let r : Fin ℓ := (finProdFinEquiv.symm q).2
          have hidxEq : j.1 * ℓ + r.1 = idx := by
            have hdm := Nat.div_add_mod idx ℓ
            change (idx / ℓ) * ℓ + idx % ℓ = idx
            linarith
          have hchunk : ∀ (M : ℕ) (g : Fin M → Fin ℓ → ZMod 2) (a : ℕ) (ha : a < M)
              (b : ℕ) (hb : b < ℓ)
              (hab : a * ℓ + b < ((List.ofFn g).flatMap List.ofFn).length),
              ((List.ofFn g).flatMap List.ofFn)[a * ℓ + b]'hab = g ⟨a, ha⟩ ⟨b, hb⟩ := by
            intro M
            induction M with
            | zero => intro _ _ ha; omega
            | succ M ih =>
              intro g a ha b hb hab
              simp only [List.ofFn_succ, List.flatMap_cons]
              cases a with
              | zero =>
                simp only [Nat.zero_mul, zero_add]
                rw [List.getElem_append_left (by simp [hb]), List.getElem_ofFn]
                rfl
              | succ a' =>
                have hlen0 : (List.ofFn (g 0)).length = ℓ := by simp
                have hge : ℓ ≤ (a' + 1) * ℓ + b := by nlinarith
                rw [List.getElem_append_right (by omega)]
                have hsub : (a' + 1) * ℓ + b - (List.ofFn (g 0)).length = a' * ℓ + b := by
                  rw [hlen0, add_mul, one_mul]; omega
                simp only [hsub]
                exact ih (fun t => g t.succ) a' (by omega) b hb _
          have hmapOfFn : mapBlocks f hℓ xs =
              List.ofFn (fun j' : Fin n => fun r' : Fin ℓ =>
                (f (List.ofFn fun _ : Fin 1 => if w j' then (1 : ZMod 3) else 0)).get
                  (r'.cast (hℓ _).symm)) := by
            rw [mapBlocks_eq]
            simp [xs, List.map_ofFn, Function.comp_def]
          have hrhs : ((mapBlocks f hℓ xs).flatMap List.ofFn)[idx]'h₂ =
              (f (List.ofFn fun _ : Fin 1 => if w j then (1 : ZMod 3) else 0)).get
                (r.cast (hℓ _).symm) := by
            have hidx : ((mapBlocks f hℓ xs).flatMap List.ofFn)[idx]'h₂ =
                ((List.ofFn (fun j' : Fin n => fun r' : Fin ℓ =>
                  (f (List.ofFn fun _ : Fin 1 => if w j' then (1 : ZMod 3) else 0)).get
                    (r'.cast (hℓ _).symm))).flatMap List.ofFn)[j.1 * ℓ + r.1]'(by
                  rw [hidxEq, ← hmapOfFn]; exact h₂) := by
              simp only [hmapOfFn, hidxEq]
            rw [hidx, hchunk]
          rw [hrhs]
          change b2z ((bitCirc q).eval _ w 0) = _
          rw [hBitEval w q]
          change b2z (if w j then e1 r else e0 r) = _
          by_cases hw : w j = true
          · simp only [hw, ↓reduceIte]
            dsimp only [e1]
            rw [b2z_z2b, List.get_eq_getElem, List.get_eq_getElem]
            simp only [Fin.val_cast]
            have hfn : (fun _ : Fin 1 => if w j = true then (1 : ZMod 3) else 0) = fun _ => 1 := by
              funext _; simp [hw]
            simp only [hfn]
          · have hwf : w j = false := Bool.eq_false_iff.mpr hw
            simp only [hwf, Bool.false_eq_true, ↓reduceIte]
            dsimp only [e0]
            rw [b2z_z2b, List.get_eq_getElem, List.get_eq_getElem]
            simp only [Fin.val_cast]
            have hfn : (fun _ : Fin 1 => if w j = true then (1 : ZMod 3) else 0) = fun _ => 0 := by
              funext _; simp [hw]
            simp only [hfn]
        rw [decidesSlice_iff.mp hDecC y]
        have hsliceIff : (flattenBlockLang B).slice (n * ℓ) y = true ↔
            Boolean.modGate 3 n w = true := by
          rw [Language.slice_eq_true_iff, hyEq]
          have hflatIff : (mapBlocks f hℓ xs).flatMap List.ofFn ∈ flattenBlockLang B ↔
              mapBlocks f hℓ xs ∈ B := by
            rw [mem_flattenBlockLang_iff]
            constructor
            · rintro ⟨ys, hys, heq⟩
              rw [list_flatMap_ofFn_injective hℓpos heq]
              exact hys
            · intro h
              exact ⟨mapBlocks f hℓ xs, h, rfl⟩
          rw [hflatIff, ← hiff xs]
          change (xs.map fun x => x 0).sum ≠ 0 ↔ Boolean.modGate 3 n w = true
          simp only [xs, List.map_ofFn, List.sum_ofFn, Function.comp_def,
            Boolean.modGate, decide_eq_true_eq]
          have hsum : (∑ j : Fin n, if w j then (1 : ZMod 3) else 0) =
              ((Finset.univ.filter fun j : Fin n => w j = true).card : ZMod 3) := by
            simp [Finset.sum_boole]
          rw [hsum]
          set c : ℕ := (Finset.univ.filter fun j : Fin n => w j = true).card
          rw [← ZMod.natCast_mod c 3]
          have hlt : c % 3 < 3 := Nat.mod_lt c (by omega)
          match c % 3, hlt with
          | 0, _ => decide
          | 1, _ => decide
          | 2, _ => decide
        cases hmg : Boolean.modGate 3 n w with
        | true =>
          have hs' : (flattenBlockLang B).slice (n * ℓ) y = true := hsliceIff.mpr hmg
          simp [hs', z2b]
        | false =>
          have hs' : (flattenBlockLang B).slice (n * ℓ) y = false := by
            cases h : (flattenBlockLang B).slice (n * ℓ) y with
            | false => rfl
            | true => rw [hsliceIff.mp h] at hmg; exact absurd hmg (by decide)
          simp [hs', z2b]
      · calc D.depth
            ≤ Cbool.depth + (Circuit.pi bitCirc).depth := Circuit.depth_comp_le _ _
          _ ≤ 4 * C.depth + 1 :=
              Nat.add_le_add hDepthB (Circuit.depth_pi_le bitCirc hBitDepth)
          _ ≤ 4 * c_depth + 1 := by
              simp only [pow_zero, mul_one] at hDepthC
              omega
      · simp only [D, Circuit.size_comp, Circuit.size_pi]
        have hsum : ∑ q : Fin (n * ℓ), (bitCirc q).size ≤ n * ℓ := by
          calc ∑ q : Fin (n * ℓ), (bitCirc q).size
              ≤ ∑ _ : Fin (n * ℓ), 1 := Finset.sum_le_sum fun q _ => hBitSize q
            _ = n * ℓ := by simp
        rw [add_comm]
        exact Nat.add_le_add (hSizeB.trans (Nat.mul_le_mul_left 15 hSizeC)) hsum
  exact Boolean.Smolensky.modGate_notMem_AC0Mod (p := 3) (q := 2) (by decide) hMod3

/-- **Refutation of Theorem 5.3(1)** (`arxiv_ringcircs.tex:1766`):
`AC^0_{𝔽_3} ≠_sim AC^0_{𝔽_2}` for every choice of order relations `lt3 : LT (ZMod 3)` and
`lt2 : LT (ZMod 2)`. -/
theorem not_ac0_simEq_zmod3_zmod2 (lt3 : LT (ZMod 3)) (lt2 : LT (ZMod 2)) :
    ¬ SimEq (@ACRing (ZMod 3) _ lt3 0) (@ACRing (ZMod 2) _ lt2 0) :=
  fun h => not_ac0_simSub_zmod3_zmod2 lt3 lt2 (simEq_iff.mp h).1

/-- Non-vacuity witness for the refutation of Theorem 5.3(1): `ZMod 3` and `ZMod 2` satisfy all
standing hypotheses (finite fields of prime orders `3` and `2`, each equipped with a canonical
linear order), yet `¬ SimEq (ACRing (ZMod 3) 0) (ACRing (ZMod 2) 0)`. -/
theorem theorem53_item1_refutation_witness :
    ∃ (lt3 : LinearOrder (ZMod 3)) (lt2 : LinearOrder (ZMod 2)),
      Fintype.card (ZMod 3) = 3 ∧ Fintype.card (ZMod 2) = 2 ∧
      ¬ @SimEq (ZMod 3) (ZMod 2)
          (@ACRing (ZMod 3) _ lt3.toLT 0) (@ACRing (ZMod 2) _ lt2.toLT 0) := by
  let lt3 : LinearOrder (ZMod 3) := LinearOrder.lift' ZMod.val (ZMod.val_injective 3)
  let lt2 : LinearOrder (ZMod 2) := LinearOrder.lift' ZMod.val (ZMod.val_injective 2)
  exact ⟨lt3, lt2, ZMod.card 3, ZMod.card 2, not_ac0_simEq_zmod3_zmod2 lt3.toLT lt2.toLT⟩

end Theorem53Item1Refutation

end

end Papers.arxiv_2302_13764
