module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Aharoni, Nir Drucker, Eyal Kushnir,
   Ramy Masalha, Hayim Shaul, "Generating One-Hot Maps under Encryption", arXiv:2306.06739,
   https://arxiv.org/abs/2306.06739, DOI: https://doi.org/10.1007/978-3-031-34671-2_8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06739.Defs
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Simulation
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Depth
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# Arithmetic Circuit Primitives, Multiplication Counts, and Multiplicative Depth

This module provides arithmetic-circuit combinators built on `Cslib.Circuits.Circuit` and
`CslibFrontier`'s `arithSignature`, `ArithOp.mulCost`, and `Circuit.depthWith`, used across the
conversion and comparison modules of `Papers.arxiv_2306_06739`:

* `mulCount` and `mulDepth` with composition, parallel append, input-mapping, and exact depth
  evaluation (`mulDepth_eq_sup_eval`) lemmas.
* Primitive arithmetic gates (`mulTwoCircuit`, `addTwoCircuit`, `constCircuit`,
  `shiftConstCircuit`, `scaleConstCircuit`).
* Balanced binary product trees (`prodTreeCircuit`, `k - 1` multiplications, depth `≤ clog 2 k`),
  summation trees (`sumTreeCircuit`, `0` multiplications, depth `0`), pointwise multiplication
  (`pointwiseMulCircuit`), and dot-product circuits (`dotProductCircuit`, `n` multiplications,
  depth `≤ 1`).
-/

public section

namespace Papers.arxiv_2306_06739

open Cslib.Circuits

/-- Total number of multiplication gates in an arithmetic circuit, using `Cslib`'s
`Program.cost` and `CslibFrontier`'s `ArithOp.mulCost`. -/
def mulCount {F : Type*} {n m : ℕ} (c : Circuit (arithSignature F) n m) : ℕ :=
  c.program.cost (ArithOp.mulCost (F := F))

/-- Multiplicative depth of an arithmetic circuit, using `CslibFrontier`'s
`Circuit.depthWith` and `ArithOp.mulCost`. -/
def mulDepth {F : Type*} {n m : ℕ} (c : Circuit (arithSignature F) n m) : ℕ :=
  c.depthWith (ArithOp.mulCost (F := F))

/-- A constant gate line in an arithmetic program. -/
def arithConstLine {F : Type*} {n g : ℕ} (c : F) : Line (arithSignature F) n g :=
  ⟨.const c, Fin.elim0⟩

/-- An addition gate line in an arithmetic program. -/
def arithAddLine {F : Type*} {n g : ℕ} (w₁ w₂ : Wire n g) : Line (arithSignature F) n g :=
  ⟨.add, ![w₁, w₂]⟩

/-- A multiplication gate line in an arithmetic program. -/
def arithMulLine {F : Type*} {n g : ℕ} (w₁ w₂ : Wire n g) : Line (arithSignature F) n g :=
  ⟨.mul, ![w₁, w₂]⟩

/-- Evaluating `arithConstLine c` yields `c`. -/
@[simp] theorem eval_arithConstLine {F : Type*} [Semiring F] {n g : ℕ} (c : F)
    (x : Fin n → F) (gates : Fin g → F) :
    (arithConstLine c).eval (arithInterpretation F) x gates = c := by
  rfl

/-- Evaluating `arithAddLine w₁ w₂` yields the sum of its two wire values. -/
@[simp] theorem eval_arithAddLine {F : Type*} [Semiring F] {n g : ℕ} (w₁ w₂ : Wire n g)
    (x : Fin n → F) (gates : Fin g → F) :
    (arithAddLine (F := F) w₁ w₂).eval (arithInterpretation F) x gates =
      Wire.elim x gates w₁ + Wire.elim x gates w₂ := by
  rfl

/-- Evaluating `arithMulLine w₁ w₂` yields the product of its two wire values. -/
@[simp] theorem eval_arithMulLine {F : Type*} [Semiring F] {n g : ℕ} (w₁ w₂ : Wire n g)
    (x : Fin n → F) (gates : Fin g → F) :
    (arithMulLine (F := F) w₁ w₂).eval (arithInterpretation F) x gates =
      Wire.elim x gates w₁ * Wire.elim x gates w₂ := by
  rfl

/-- Multiplicative depth of `arithConstLine c` is `0`. -/
@[simp] theorem depthWith_arithConstLine {F : Type*} {n g : ℕ} (c : F)
    (depths : Wire n g → ℕ) :
    (arithConstLine c).depthWith (ArithOp.mulCost (F := F)) depths = 0 := by
  rw [Line.depthWith_eq_sup]
  simp only [arithConstLine, ArithOp.mulCost, add_zero]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun a _ => Fin.elim0 a)

/-- Multiplicative depth of `arithAddLine w₁ w₂` is `max (depths w₁) (depths w₂)`. -/
@[simp] theorem depthWith_arithAddLine {F : Type*} {n g : ℕ} (w₁ w₂ : Wire n g)
    (depths : Wire n g → ℕ) :
    (arithAddLine (F := F) w₁ w₂).depthWith (ArithOp.mulCost (F := F)) depths =
      max (depths w₁) (depths w₂) := by
  rw [Line.depthWith_eq_sup]
  simp only [arithAddLine, ArithOp.mulCost, add_zero]
  refine le_antisymm (Finset.sup_le fun a _ => ?_) ?_
  · fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (Finset.le_sup (f := fun a : Fin 2 => depths (![w₁, w₂] a)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun a : Fin 2 => depths (![w₁, w₂] a)) (Finset.mem_univ 1))

/-- Multiplicative depth of `arithMulLine w₁ w₂` is `max (depths w₁) (depths w₂) + 1`. -/
@[simp] theorem depthWith_arithMulLine {F : Type*} {n g : ℕ} (w₁ w₂ : Wire n g)
    (depths : Wire n g → ℕ) :
    (arithMulLine (F := F) w₁ w₂).depthWith (ArithOp.mulCost (F := F)) depths =
      max (depths w₁) (depths w₂) + 1 := by
  rw [Line.depthWith_eq_sup]
  simp only [arithMulLine, ArithOp.mulCost]
  congr 1
  refine le_antisymm (Finset.sup_le fun a _ => ?_) ?_
  · fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (Finset.le_sup (f := fun a : Fin 2 => depths (![w₁, w₂] a)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun a : Fin 2 => depths (![w₁, w₂] a)) (Finset.mem_univ 1))

private theorem wire_castAdd_zero {n g : ℕ} (w : Wire n g) : w.castAdd 0 = w := by
  cases w with
  | input i => rfl
  | gate j => simp only [Wire.castAdd, Fin.castAdd_zero, Fin.cast_refl, id_eq]

private theorem wire_castAdd_succ {n g k : ℕ} (w : Wire n g) :
    w.castAdd (k + 1) = (w.castAdd k).castSucc := by
  cases w with
  | input i => rfl
  | gate j =>
    simp only [Wire.castAdd, Wire.castSucc]
    congr 1

private theorem program_append_empty {σ : Signature} {n k g₁ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) :
    p.append feed .empty = p := rfl

private theorem program_append_gate {σ : Signature} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (line : Line σ k g₂) :
    p.append feed (.gate q line) =
      .gate (p.append feed q) (line.mapWires (Program.appendedWire feed)) :=
  rfl

/-- Appending programs sums their gate costs. -/
theorem program_cost_append {σ : Signature} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (cost : σ.Op → ℕ) :
    (p.append feed q).cost cost = p.cost cost + q.cost cost := by
  induction q with
  | empty =>
    rw [program_append_empty, Program.cost_empty]
    exact (Nat.add_zero _).symm
  | gate q line ih =>
    rw [program_append_gate, Program.cost_gate, Program.cost_gate, Line.mapWires_op, ih, add_assoc]

/-- Appending programs preserves the weighted depth of every wire from the prefix program `p`. -/
theorem program_wireDepthsWith_append_castAdd {σ : Signature} {n k g₁ g₂ : ℕ}
    (cost : σ.Op → ℕ) (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂)
    (w : Wire n g₁) :
    (p.append feed q).wireDepthsWith cost (w.castAdd g₂) = p.wireDepthsWith cost w := by
  induction q with
  | empty => rw [program_append_empty, wire_castAdd_zero]
  | gate q line ih =>
    rw [program_append_gate, wire_castAdd_succ, Program.wireDepthsWith_gate_castSucc, ih]

/-- Weighted depth bound for wires coming from an appended program `q`: if every wire in `feed`
has depth at most `D`, then every wire `w` of `q` has depth at most `q.wireDepthsWith cost w + D`
in `p.append feed q`. -/
theorem program_wireDepthsWith_append_le {σ : Signature} {n k g₁ g₂ : ℕ}
    (cost : σ.Op → ℕ) (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂)
    {D : ℕ} (hfeed : ∀ i : Fin k, p.wireDepthsWith cost (feed i) ≤ D) (w : Wire k g₂) :
    (p.append feed q).wireDepthsWith cost (Program.appendedWire feed w) ≤
      q.wireDepthsWith cost w + D := by
  induction q with
  | empty =>
    cases w with
    | input i =>
      rw [program_append_empty, Program.appendedWire_input, wire_castAdd_zero,
        Program.wireDepthsWith_input, zero_add]
      exact hfeed i
    | gate j => exact Fin.elim0 j
  | gate q line ih =>
    cases w with
    | input i =>
      rw [program_append_gate, Program.appendedWire_input, wire_castAdd_succ,
        Program.wireDepthsWith_gate_castSucc, Program.wireDepthsWith_input, zero_add]
      rw [program_wireDepthsWith_append_castAdd]
      exact hfeed i
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [program_append_gate, Program.appendedWire_gate, Fin.natAdd_last,
          Program.wireDepthsWith_gateWire, Program.wireDepthsWith_gateWire]
        have hlhs := Program.depthsWith_gate_last cost (p.append feed q)
          (line.mapWires (Program.appendedWire feed))
        rw [hlhs, Program.depthsWith_gate_last, Line.depthWith_eq_sup, Line.depthWith_eq_sup]
        simp only [Line.mapWires, Function.comp_apply]
        have hsup :
            (Finset.univ.sup fun a =>
                (p.append feed q).wireDepthsWith cost (Program.appendedWire feed (line.wires a))) ≤
              (Finset.univ.sup fun a => q.wireDepthsWith cost (line.wires a)) + D := by
          refine Finset.sup_le fun a _ => ?_
          exact (ih (line.wires a)).trans
            (Nat.add_le_add_right (Finset.le_sup (f := fun a =>
              q.wireDepthsWith cost (line.wires a)) (Finset.mem_univ a)) D)
        calc
          (Finset.univ.sup fun a =>
              (p.append feed q).wireDepthsWith cost (Program.appendedWire feed (line.wires a))) +
              cost line.op ≤
            ((Finset.univ.sup fun a => q.wireDepthsWith cost (line.wires a)) + D) + cost line.op :=
            Nat.add_le_add_right hsup (cost line.op)
          _ = ((Finset.univ.sup fun a => q.wireDepthsWith cost (line.wires a)) +
              cost line.op) + D := by
            omega
      · rw [program_append_gate, Program.appendedWire_gate, Fin.natAdd_castSucc,
          Program.wireDepthsWith_gateWire, Program.wireDepthsWith_gateWire,
          Program.depthsWith_gate_castSucc, Program.depthsWith_gate_castSucc]
        exact ih (.gate j')

/-- `mulCount` of circuit composition `d.comp c` equals `mulCount c + mulCount d`. -/
theorem mulCount_comp {F : Type*} {n m p : ℕ}
    (d : Circuit (arithSignature F) m p) (c : Circuit (arithSignature F) n m) :
    mulCount (d.comp c) = mulCount c + mulCount d :=
  program_cost_append c.program c.outputs d.program (ArithOp.mulCost (F := F))

/-- `mulDepth` of circuit composition `d.comp c` is at most `mulDepth c + mulDepth d`. -/
theorem mulDepth_comp_le {F : Type*} {n m p : ℕ}
    (d : Circuit (arithSignature F) m p) (c : Circuit (arithSignature F) n m) :
    mulDepth (d.comp c) ≤ mulDepth c + mulDepth d := by
  rw [mulDepth, Circuit.depthWith_le_iff]
  intro j
  simp only [Circuit.program_comp, Circuit.outputs_comp, Function.comp_apply]
  have hfeed : ∀ i : Fin m,
      c.program.wireDepthsWith (ArithOp.mulCost (F := F)) (c.outputs i) ≤ mulDepth c :=
    fun i => c.wireDepthsWith_outputs_le_depthWith (ArithOp.mulCost (F := F)) i
  have h1 := program_wireDepthsWith_append_le (ArithOp.mulCost (F := F))
    c.program c.outputs d.program hfeed (d.outputs j)
  have h2 : d.program.wireDepthsWith (ArithOp.mulCost (F := F)) (d.outputs j) ≤ mulDepth d :=
    d.wireDepthsWith_outputs_le_depthWith (ArithOp.mulCost (F := F)) j
  calc
    (c.program.append c.outputs d.program).wireDepthsWith (ArithOp.mulCost (F := F))
        (Program.appendedWire c.outputs (d.outputs j)) ≤
      d.program.wireDepthsWith (ArithOp.mulCost (F := F)) (d.outputs j) + mulDepth c := h1
    _ ≤ mulDepth d + mulDepth c := Nat.add_le_add_right h2 (mulDepth c)
    _ = mulDepth c + mulDepth d := Nat.add_comm _ _

/-- `mulCount` of parallel concatenation `c.append d` equals `mulCount c + mulCount d`. -/
theorem mulCount_append {F : Type*} {n m p : ℕ}
    (c : Circuit (arithSignature F) n m) (d : Circuit (arithSignature F) n p) :
    mulCount (c.append d) = mulCount c + mulCount d :=
  program_cost_append c.program Wire.input d.program (ArithOp.mulCost (F := F))

/-- `mulDepth` equals the supremum of output evaluations under `depthInterpretation mulCost`. -/
theorem mulDepth_eq_sup_eval {F : Type*} {n m : ℕ} (c : Circuit (arithSignature F) n m) :
    mulDepth c =
      Finset.univ.sup fun j : Fin m =>
        c.eval (depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F)))
          (fun _ => 0) j := by
  rw [mulDepth, Circuit.depthWith_eq_sup]
  rfl

/-- `mulDepth` of parallel concatenation `c.append d` is at most `max (mulDepth c) (mulDepth d)`. -/
theorem mulDepth_append_le {F : Type*} {n m p : ℕ}
    (c : Circuit (arithSignature F) n m) (d : Circuit (arithSignature F) n p) :
    mulDepth (c.append d) ≤ max (mulDepth c) (mulDepth d) := by
  rw [mulDepth_eq_sup_eval, mulDepth_eq_sup_eval, mulDepth_eq_sup_eval]
  refine Finset.sup_le fun j _ => ?_
  rw [Circuit.eval_append]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    exact (Finset.le_sup (f := fun k : Fin m =>
      c.eval (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0) k)
      (Finset.mem_univ i)).trans (le_max_left _ _)
  · rw [Fin.append_right]
    exact (Finset.le_sup (f := fun k : Fin p =>
      d.eval (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0) k)
      (Finset.mem_univ i)).trans (le_max_right _ _)

private theorem program_cost_mapInputs {σ : Signature} {n n' g : ℕ}
    (cost : σ.Op → ℕ) (f : Fin n → Fin n') (p : Program σ n g) :
    (p.mapInputs f).cost cost = p.cost cost := by
  induction p with
  | empty => rfl
  | gate p line ih => simp only [Program.mapInputs_gate, Program.cost_gate, Line.mapInputs_op, ih]

/-- `mulCount` of `Circuit.mapInputs f c` equals `mulCount c`. -/
@[simp] theorem mulCount_mapInputs {F : Type*} {n n' m : ℕ}
    (f : Fin n → Fin n') (c : Circuit (arithSignature F) n m) :
    mulCount (c.mapInputs f) = mulCount c := by
  rw [mulCount, mulCount]
  exact program_cost_mapInputs (ArithOp.mulCost (F := F)) f c.program

/-- Mapping inputs preserves weighted wire depths. -/
theorem program_wireDepthsWith_mapInputs {σ : Signature} {n n' g : ℕ}
    (cost : σ.Op → ℕ) (f : Fin n → Fin n') (p : Program σ n g) (w : Wire n g) :
    (p.mapInputs f).wireDepthsWith cost (w.mapInputs f) = p.wireDepthsWith cost w := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate j => exact Fin.elim0 j
  | gate p line ih =>
    cases w with
    | input i => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Program.mapInputs_gate, Wire.mapInputs, Program.wireDepthsWith_gateWire,
          Program.depthsWith_gate_last, Line.depthWith_eq_sup, Line.mapInputs_op,
          Line.mapInputs_wires, Function.comp_apply]
        congr 1
        refine Finset.sup_congr rfl fun a _ => ih (line.wires a)
      · simp only [Program.mapInputs_gate, Wire.mapInputs, Program.wireDepthsWith_gateWire,
          Program.depthsWith_gate_castSucc]
        exact ih (.gate j')

/-- `mulDepth` of `Circuit.mapInputs f c` equals `mulDepth c`. -/
@[simp] theorem mulDepth_mapInputs {F : Type*} {n n' m : ℕ}
    (f : Fin n → Fin n') (c : Circuit (arithSignature F) n m) :
    mulDepth (c.mapInputs f) = mulDepth c := by
  rw [mulDepth, mulDepth, Circuit.depthWith_eq_sup, Circuit.depthWith_eq_sup]
  refine Finset.sup_congr rfl fun j _ => ?_
  exact program_wireDepthsWith_mapInputs (ArithOp.mulCost (F := F)) f c.program (c.outputs j)

/-- `mulCount` of a pure wiring circuit is `0`. -/
@[simp] theorem mulCount_wiring {F : Type*} {n m : ℕ} (select : Fin m → Fin n) :
    mulCount (Circuit.wiring (arithSignature F) select) = 0 := by
  rw [mulCount, Circuit.program_wiring]
  exact Program.cost_empty _

/-- `mulDepth` of a pure wiring circuit is `0`. -/
@[simp] theorem mulDepth_wiring {F : Type*} {n m : ℕ} (select : Fin m → Fin n) :
    mulDepth (Circuit.wiring (arithSignature F) select) = 0 := by
  rw [mulDepth, Circuit.depthWith_wiring]

/-- Depth interpretation of addition under `ArithOp.mulCost`: `max (x 0) (x 1)`. -/
theorem depthInterp_add {F : Type*} (x : Fin 2 → ℕ) :
    depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F)) ArithOp.add x =
      max (x 0) (x 1) := by
  change (Fin.foldl 2 (fun acc k => max acc (x k)) 0) + 0 = max (x 0) (x 1)
  rw [add_zero, Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero, Nat.zero_max]
  rfl

/-- Depth interpretation of multiplication under `ArithOp.mulCost`: `max (x 0) (x 1) + 1`. -/
theorem depthInterp_mul {F : Type*} (x : Fin 2 → ℕ) :
    depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F)) ArithOp.mul x =
      max (x 0) (x 1) + 1 := by
  change (Fin.foldl 2 (fun acc k => max acc (x k)) 0) + 1 = max (x 0) (x 1) + 1
  rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero, Nat.zero_max]
  rfl

/-- Depth interpretation of a constant under `ArithOp.mulCost`: `0`. -/
theorem depthInterp_const {F : Type*} (c : F) (x : Fin 0 → ℕ) :
    depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F)) (ArithOp.const c) x =
      0 := by
  change (Fin.foldl 0 (fun acc k => max acc (x k)) 0) + 0 = 0
  rfl

/-- A single-gate binary multiplication circuit on `2` inputs: `mulCount = 1`, `mulDepth = 1`. -/
def mulTwoCircuit (F : Type*) : Circuit (arithSignature F) 2 1 where
  size := 1
  program := Program.empty.gate (arithMulLine (.input 0) (.input 1))
  outputs := fun _ => .gate 0

/-- Evaluation of `mulTwoCircuit`. -/
@[simp] theorem mulTwoCircuit_eval {F : Type*} [Semiring F] (x : Fin 2 → F) (j : Fin 1) :
    (mulTwoCircuit F).eval (arithInterpretation F) x j = x 0 * x 1 := by
  rfl

/-- `mulCount` of `mulTwoCircuit` is `1`. -/
@[simp] theorem mulCount_mulTwoCircuit (F : Type*) : mulCount (mulTwoCircuit F) = 1 := by
  rfl

/-- `mulDepth` of `mulTwoCircuit` is `1`. -/
@[simp] theorem mulDepth_mulTwoCircuit (F : Type*) : mulDepth (mulTwoCircuit F) = 1 := by
  rw [mulDepth, Circuit.depthWith_eq_sup]
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  refine le_antisymm (Finset.sup_le fun j _ => ?_) ?_
  · simp only [mulTwoCircuit, h0, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
      depthWith_arithMulLine, Program.wireDepthsWith_input, max_self, zero_add, le_rfl]
  · have hle := Finset.le_sup
      (f := fun j : Fin 1 =>
        (mulTwoCircuit F).program.wireDepthsWith (ArithOp.mulCost (F := F))
          ((mulTwoCircuit F).outputs j))
      (Finset.mem_univ (0 : Fin 1))
    simp only [mulTwoCircuit, h0, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
      depthWith_arithMulLine, Program.wireDepthsWith_input, max_self, zero_add] at hle
    exact hle

/-- Output multiplicative depth of `mulTwoCircuit F` is `max (d 0) (d 1) + 1`. -/
@[simp] theorem mulTwoCircuit_depth {F : Type*} (d : Fin 2 → ℕ) (j : Fin 1) :
    (mulTwoCircuit F).eval
        (depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F))) d j =
      max (d 0) (d 1) + 1 := by
  change depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F)) ArithOp.mul
    ![d 0, d 1] = max (d 0) (d 1) + 1
  rw [depthInterp_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- A single-gate binary addition circuit on `2` inputs: `mulCount = 0`, `mulDepth = 0`. -/
def addTwoCircuit (F : Type*) : Circuit (arithSignature F) 2 1 where
  size := 1
  program := Program.empty.gate (arithAddLine (.input 0) (.input 1))
  outputs := fun _ => .gate 0

/-- Evaluation of `addTwoCircuit`. -/
@[simp] theorem addTwoCircuit_eval {F : Type*} [Semiring F] (x : Fin 2 → F) (j : Fin 1) :
    (addTwoCircuit F).eval (arithInterpretation F) x j = x 0 + x 1 := by
  rfl

/-- `mulCount` of `addTwoCircuit` is `0`. -/
@[simp] theorem mulCount_addTwoCircuit (F : Type*) : mulCount (addTwoCircuit F) = 0 := by
  rfl

/-- `mulDepth` of `addTwoCircuit` is `0`. -/
@[simp] theorem mulDepth_addTwoCircuit (F : Type*) : mulDepth (addTwoCircuit F) = 0 := by
  rw [mulDepth, Circuit.depthWith_eq_sup]
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  exact Nat.eq_zero_of_le_zero <| Finset.sup_le fun j _ => by
    simp only [addTwoCircuit, h0, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
      depthWith_arithAddLine, Program.wireDepthsWith_input, max_self, le_rfl]

/-- Constant-output circuit on `n` inputs producing `c : F`: `mulCount = 0`, `mulDepth = 0`. -/
def constCircuit {F : Type*} (n : ℕ) (c : F) : Circuit (arithSignature F) n 1 where
  size := 1
  program := Program.empty.gate (arithConstLine c)
  outputs := fun _ => .gate 0

/-- Evaluation of `constCircuit`. -/
@[simp] theorem constCircuit_eval {F : Type*} [Semiring F] (n : ℕ) (c : F)
    (x : Fin n → F) (j : Fin 1) :
    (constCircuit n c).eval (arithInterpretation F) x j = c := by
  rfl

/-- `mulCount` of `constCircuit` is `0`. -/
@[simp] theorem mulCount_constCircuit {F : Type*} (n : ℕ) (c : F) :
    mulCount (constCircuit n c) = 0 := by
  rfl

/-- `mulDepth` of `constCircuit` is `0`. -/
@[simp] theorem mulDepth_constCircuit {F : Type*} (n : ℕ) (c : F) :
    mulDepth (constCircuit n c) = 0 := by
  rw [mulDepth, Circuit.depthWith_eq_sup]
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  exact Nat.eq_zero_of_le_zero <| Finset.sup_le fun j _ => by
    simp only [constCircuit, h0, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
      depthWith_arithConstLine, le_rfl]

/-- Output multiplicative depth of `constCircuit n c` is `0`. -/
@[simp] theorem constCircuit_depth {F : Type*} (n : ℕ) (c : F) (d : Fin n → ℕ) (j : Fin 1) :
    (constCircuit n c).eval
        (depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F))) d j = 0 := by
  exact depthInterp_const c Fin.elim0

/-- Single-input shift circuit `x ↦ x - c`: uses `0` multiplications and preserves depth. -/
def shiftConstCircuit {F : Type*} [Ring F] (c : F) : Circuit (arithSignature F) 1 1 where
  size := 2
  program := (Program.empty.gate (arithConstLine (-c))).gate
    (arithAddLine (.input 0) (.gate 0))
  outputs := fun _ => .gate 1

/-- Evaluation of `shiftConstCircuit c`: `x 0 - c`. -/
@[simp] theorem shiftConstCircuit_eval {F : Type*} [Ring F] (c : F)
    (x : Fin 1 → F) (j : Fin 1) :
    (shiftConstCircuit c).eval (arithInterpretation F) x j = x 0 - c := by
  change x 0 + (-c) = x 0 - c
  rw [sub_eq_add_neg]

/-- Output multiplicative depth of `shiftConstCircuit c` is `d 0`. -/
@[simp] theorem shiftConstCircuit_depth {F : Type*} [Ring F] (c : F)
    (d : Fin 1 → ℕ) (j : Fin 1) :
    (shiftConstCircuit c).eval
        (depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F))) d j = d 0 := by
  change depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F)) ArithOp.add
    ![d 0, depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F))
      (ArithOp.const (-c)) Fin.elim0] = d 0
  rw [depthInterp_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    depthInterp_const, Nat.max_zero]

/-- `shiftConstCircuit c` uses `0` multiplications. -/
@[simp] theorem mulCount_shiftConstCircuit {F : Type*} [Ring F] (c : F) :
    mulCount (shiftConstCircuit c) = 0 := by
  rfl

/-- Single-input scalar multiplication circuit `x ↦ s * x`: `1` multiplication, depth `d + 1`. -/
def scaleConstCircuit {F : Type*} (s : F) : Circuit (arithSignature F) 1 1 where
  size := 2
  program := (Program.empty.gate (arithConstLine s)).gate
    (arithMulLine (.gate 0) (.input 0))
  outputs := fun _ => .gate 1

/-- Evaluation of `scaleConstCircuit s`: `s * x 0`. -/
@[simp] theorem scaleConstCircuit_eval {F : Type*} [Semiring F] (s : F)
    (x : Fin 1 → F) (j : Fin 1) :
    (scaleConstCircuit s).eval (arithInterpretation F) x j = s * x 0 := by
  rfl

/-- Output multiplicative depth of `scaleConstCircuit s` is `d 0 + 1`. -/
@[simp] theorem scaleConstCircuit_depth {F : Type*} (s : F) (d : Fin 1 → ℕ) (j : Fin 1) :
    (scaleConstCircuit s).eval
        (depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F))) d j =
      d 0 + 1 := by
  change depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F)) ArithOp.mul
    ![depthInterpretation (σ := arithSignature F) (ArithOp.mulCost (F := F))
      (ArithOp.const s) Fin.elim0, d 0] = d 0 + 1
  rw [depthInterp_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    depthInterp_const, Nat.zero_max]

/-- `scaleConstCircuit s` uses `1` multiplication. -/
@[simp] theorem mulCount_scaleConstCircuit {F : Type*} (s : F) :
    mulCount (scaleConstCircuit s) = 1 := by
  rfl

/-- Balanced binary product-tree arithmetic circuit on `k` inputs: computes `∏ i : Fin k, x i`
with `k - 1` multiplications and multiplicative depth `≤ Nat.clog 2 k`. -/
def prodTreeCircuit (F : Type*) [One F] : (k : ℕ) → Circuit (arithSignature F) k 1
  | 0 => constCircuit 0 1
  | 1 => Circuit.wiring (arithSignature F) (fun _ => 0)
  | k + 2 =>
    let m₁ := (k + 2) / 2
    let m₂ := (k + 2) - m₁
    have hm₁ : m₁ < k + 2 := Nat.div_lt_self (by omega) (by omega)
    have hm₂ : m₂ < k + 2 := by omega
    let left := (prodTreeCircuit F m₁).mapInputs fun i : Fin m₁ => ⟨i.val, by omega⟩
    let right := (prodTreeCircuit F m₂).mapInputs fun i : Fin m₂ => ⟨m₁ + i.val, by omega⟩
    (mulTwoCircuit F).comp (left.append right)

/-- `prodTreeCircuit F k` computes the product `∏ i : Fin k, x i` over any `CommSemiring F`. -/
theorem prodTreeCircuit_eval {F : Type*} [CommSemiring F] :
    ∀ (k : ℕ) (x : Fin k → F) (j : Fin 1),
      (prodTreeCircuit F k).eval (arithInterpretation F) x j = ∏ i : Fin k, x i
  | 0, x, j => by
    rw [prodTreeCircuit]
    simp only [constCircuit_eval, Finset.univ_eq_empty, Finset.prod_empty]
  | 1, x, j => by
    rw [prodTreeCircuit]
    simp only [Circuit.eval_wiring, Function.comp_apply, Fin.prod_univ_succ, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]
  | k + 2, x, j => by
    let m₁ := (k + 2) / 2
    let m₂ := (k + 2) - m₁
    have hm₁ : m₁ < k + 2 := Nat.div_lt_self (by omega) (by omega)
    have hm₂ : m₂ < k + 2 := by omega
    have hsum : m₁ + m₂ = k + 2 := by omega
    have ih₁ := prodTreeCircuit_eval m₁ (x ∘ fun i : Fin m₁ => ⟨i.val, by omega⟩) 0
    have ih₂ := prodTreeCircuit_eval m₂ (x ∘ fun i : Fin m₂ => ⟨m₁ + i.val, by omega⟩) 0
    rw [prodTreeCircuit]
    simp only [Circuit.eval_comp, mulTwoCircuit_eval, Circuit.eval_append,
      Circuit.eval_mapInputs]
    change Fin.append _ _ (Fin.castAdd 1 0) * Fin.append _ _ (Fin.natAdd 1 0) = _
    rw [Fin.append_left, Fin.append_right, ih₁, ih₂]
    have hcast :
        (∏ i : Fin (m₁ + m₂), x (Fin.cast hsum i)) =
          (∏ i : Fin m₁, x ⟨i.val, by omega⟩) * (∏ i : Fin m₂, x ⟨m₁ + i.val, by omega⟩) := by
      rw [Fin.prod_univ_add]
      rfl
    simp only [Function.comp_apply]
    rw [← hcast]
    exact Fintype.prod_equiv (finCongr hsum) _ _ fun _ => rfl

/-- Exact multiplication count of `prodTreeCircuit F k`: `k - 1`. -/
theorem mulCount_prodTreeCircuit (F : Type*) [One F] :
    ∀ k : ℕ, mulCount (prodTreeCircuit F k) = k - 1
  | 0 => by rw [prodTreeCircuit, mulCount_constCircuit]
  | 1 => by
    rw [prodTreeCircuit, mulCount_wiring]
  | k + 2 => by
    let m₁ := (k + 2) / 2
    let m₂ := (k + 2) - m₁
    have hm₁ : m₁ < k + 2 := Nat.div_lt_self (by omega) (by omega)
    have hm₂ : m₂ < k + 2 := by omega
    have ih₁ := mulCount_prodTreeCircuit F m₁
    have ih₂ := mulCount_prodTreeCircuit F m₂
    rw [prodTreeCircuit, mulCount_comp, mulCount_append, mulCount_mapInputs, mulCount_mapInputs,
      mulCount_mulTwoCircuit]
    change mulCount (prodTreeCircuit F m₁) + mulCount (prodTreeCircuit F m₂) + 1 = k + 2 - 1
    rw [ih₁, ih₂]
    omega

/-- Multiplicative depth of `prodTreeCircuit F k` is at most `Nat.clog 2 k`. -/
theorem mulDepth_prodTreeCircuit_le (F : Type*) [One F] :
    ∀ k : ℕ, mulDepth (prodTreeCircuit F k) ≤ Nat.clog 2 k
  | 0 => by rw [prodTreeCircuit, mulDepth_constCircuit]; exact Nat.zero_le _
  | 1 => by
    rw [prodTreeCircuit, mulDepth_wiring]
    exact Nat.zero_le _
  | k + 2 => by
    let m₁ := (k + 2) / 2
    let m₂ := (k + 2) - m₁
    have hm₁ : m₁ < k + 2 := Nat.div_lt_self (by omega) (by omega)
    have hm₂ : m₂ < k + 2 := by omega
    have ih₁ := mulDepth_prodTreeCircuit_le F m₁
    have ih₂ := mulDepth_prodTreeCircuit_le F m₂
    have hstep :
        mulDepth (prodTreeCircuit F (k + 2)) ≤
          max (mulDepth (prodTreeCircuit F m₁)) (mulDepth (prodTreeCircuit F m₂)) + 1 := by
      rw [prodTreeCircuit]
      have h1 := mulDepth_comp_le (mulTwoCircuit F)
        (((prodTreeCircuit F m₁).mapInputs fun i : Fin m₁ =>
            (⟨i.val, by omega⟩ : Fin (k + 2))).append
          ((prodTreeCircuit F m₂).mapInputs fun i : Fin m₂ =>
            (⟨m₁ + i.val, by omega⟩ : Fin (k + 2))))
      have h2 := mulDepth_append_le
        ((prodTreeCircuit F m₁).mapInputs fun i : Fin m₁ => (⟨i.val, by omega⟩ : Fin (k + 2)))
        ((prodTreeCircuit F m₂).mapInputs fun i : Fin m₂ =>
          (⟨m₁ + i.val, by omega⟩ : Fin (k + 2)))
      simp only [mulDepth_mulTwoCircuit, mulDepth_mapInputs] at h1 h2
      exact h1.trans (Nat.add_le_add_right h2 1)
    have hm_le : m₁ ≤ m₂ := by omega
    have hclog_mono : Nat.clog 2 m₁ ≤ Nat.clog 2 m₂ := Nat.clog_mono_right 2 hm_le
    have hclog_eq : Nat.clog 2 (k + 2) = Nat.clog 2 m₂ + 1 := by
      rw [Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < k + 2)]
      have hdiv : (k + 2 + 2 - 1) / 2 = m₂ := by omega
      rw [hdiv]
    omega

/-- Summation-tree arithmetic circuit on `k` inputs: computes `∑ i : Fin k, x i` with `0`
multiplications and multiplicative depth `0`. -/
def sumTreeCircuit (F : Type*) [Zero F] : (k : ℕ) → Circuit (arithSignature F) k 1
  | 0 => constCircuit 0 0
  | 1 => Circuit.wiring (arithSignature F) (fun _ => 0)
  | k + 2 =>
    let m₁ := (k + 2) / 2
    let m₂ := (k + 2) - m₁
    have hm₁ : m₁ < k + 2 := Nat.div_lt_self (by omega) (by omega)
    have hm₂ : m₂ < k + 2 := by omega
    let left := (sumTreeCircuit F m₁).mapInputs fun i : Fin m₁ => ⟨i.val, by omega⟩
    let right := (sumTreeCircuit F m₂).mapInputs fun i : Fin m₂ => ⟨m₁ + i.val, by omega⟩
    (addTwoCircuit F).comp (left.append right)

/-- `sumTreeCircuit F k` computes the sum `∑ i : Fin k, x i` over any `CommSemiring F`. -/
theorem sumTreeCircuit_eval {F : Type*} [CommSemiring F] :
    ∀ (k : ℕ) (x : Fin k → F) (j : Fin 1),
      (sumTreeCircuit F k).eval (arithInterpretation F) x j = ∑ i : Fin k, x i
  | 0, x, j => by
    rw [sumTreeCircuit]
    simp only [constCircuit_eval, Finset.univ_eq_empty, Finset.sum_empty]
  | 1, x, j => by
    rw [sumTreeCircuit]
    simp only [Circuit.eval_wiring, Function.comp_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
  | k + 2, x, j => by
    let m₁ := (k + 2) / 2
    let m₂ := (k + 2) - m₁
    have hm₁ : m₁ < k + 2 := Nat.div_lt_self (by omega) (by omega)
    have hm₂ : m₂ < k + 2 := by omega
    have hsum : m₁ + m₂ = k + 2 := by omega
    have ih₁ := sumTreeCircuit_eval m₁ (x ∘ fun i : Fin m₁ => ⟨i.val, by omega⟩) 0
    have ih₂ := sumTreeCircuit_eval m₂ (x ∘ fun i : Fin m₂ => ⟨m₁ + i.val, by omega⟩) 0
    rw [sumTreeCircuit]
    simp only [Circuit.eval_comp, addTwoCircuit_eval, Circuit.eval_append,
      Circuit.eval_mapInputs]
    change Fin.append _ _ (Fin.castAdd 1 0) + Fin.append _ _ (Fin.natAdd 1 0) = _
    rw [Fin.append_left, Fin.append_right, ih₁, ih₂]
    have hcast :
        (∑ i : Fin (m₁ + m₂), x (Fin.cast hsum i)) =
          (∑ i : Fin m₁, x ⟨i.val, by omega⟩) + (∑ i : Fin m₂, x ⟨m₁ + i.val, by omega⟩) := by
      rw [Fin.sum_univ_add]
      rfl
    simp only [Function.comp_apply]
    rw [← hcast]
    exact Fintype.sum_equiv (finCongr hsum) _ _ fun _ => rfl

/-- `sumTreeCircuit F k` uses `0` multiplications. -/
theorem mulCount_sumTreeCircuit (F : Type*) [Zero F] :
    ∀ k : ℕ, mulCount (sumTreeCircuit F k) = 0
  | 0 => by rw [sumTreeCircuit, mulCount_constCircuit]
  | 1 => by rw [sumTreeCircuit, mulCount_wiring]
  | k + 2 => by
    let m₁ := (k + 2) / 2
    let m₂ := (k + 2) - m₁
    have hm₁ : m₁ < k + 2 := Nat.div_lt_self (by omega) (by omega)
    have hm₂ : m₂ < k + 2 := by omega
    have ih₁ := mulCount_sumTreeCircuit F m₁
    have ih₂ := mulCount_sumTreeCircuit F m₂
    rw [sumTreeCircuit, mulCount_comp, mulCount_append, mulCount_mapInputs, mulCount_mapInputs,
      mulCount_addTwoCircuit]
    change mulCount (sumTreeCircuit F m₁) + mulCount (sumTreeCircuit F m₂) + 0 = 0
    rw [ih₁, ih₂]

/-- `sumTreeCircuit F k` has multiplicative depth `0`. -/
theorem mulDepth_sumTreeCircuit (F : Type*) [Zero F] :
    ∀ k : ℕ, mulDepth (sumTreeCircuit F k) = 0
  | 0 => by rw [sumTreeCircuit, mulDepth_constCircuit]
  | 1 => by rw [sumTreeCircuit, mulDepth_wiring]
  | k + 2 => by
    let m₁ := (k + 2) / 2
    let m₂ := (k + 2) - m₁
    have hm₁ : m₁ < k + 2 := Nat.div_lt_self (by omega) (by omega)
    have hm₂ : m₂ < k + 2 := by omega
    have ih₁ := mulDepth_sumTreeCircuit F m₁
    have ih₂ := mulDepth_sumTreeCircuit F m₂
    rw [sumTreeCircuit]
    have h1 := mulDepth_comp_le (addTwoCircuit F)
      (((sumTreeCircuit F m₁).mapInputs fun i : Fin m₁ => (⟨i.val, by omega⟩ : Fin (k + 2))).append
        ((sumTreeCircuit F m₂).mapInputs fun i : Fin m₂ =>
          (⟨m₁ + i.val, by omega⟩ : Fin (k + 2))))
    have h2 := mulDepth_append_le
      ((sumTreeCircuit F m₁).mapInputs fun i : Fin m₁ => (⟨i.val, by omega⟩ : Fin (k + 2)))
      ((sumTreeCircuit F m₂).mapInputs fun i : Fin m₂ =>
        (⟨m₁ + i.val, by omega⟩ : Fin (k + 2)))
    simp only [mulDepth_addTwoCircuit, mulDepth_mapInputs, ih₁, ih₂, max_self, add_zero] at h1 h2
    exact Nat.eq_zero_of_le_zero (h1.trans h2)

/-- Parallel `n`-slot pointwise multiplication circuit taking two `n`-entry vectors (packed into
`2 * n` inputs: first `n` for `v`, next `n` for `w`) and outputting `v i * w i`, with `n`
multiplications and multiplicative depth `≤ 1` (`= 1` when `n ≥ 1`). -/
def pointwiseMulCircuit (F : Type*) (n : ℕ) : Circuit (arithSignature F) (n + n) n :=
  let rec go : (m : ℕ) → m ≤ n → Circuit (arithSignature F) (n + n) m
    | 0, _ => Circuit.wiring (arithSignature F) Fin.elim0
    | m + 1, hm =>
      let prev := go m (Nat.le_of_succ_le hm)
      let one := (mulTwoCircuit F).mapInputs fun b : Fin 2 =>
        if b.val = 0 then Fin.castAdd n ⟨m, hm⟩ else Fin.natAdd n ⟨m, hm⟩
      prev.append one
  go n le_rfl

/-- Evaluation of `pointwiseMulCircuit`. -/
theorem pointwiseMulCircuit_eval {F : Type*} [Semiring F] (n : ℕ)
    (v w : Fin n → F) (i : Fin n) :
    (pointwiseMulCircuit F n).eval (arithInterpretation F) (Fin.append v w) i = v i * w i := by
  suffices ∀ (m : ℕ) (hm : m ≤ n) (i : Fin m),
      (pointwiseMulCircuit.go F n m hm).eval (arithInterpretation F) (Fin.append v w) i =
        v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ * w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ from
    this n le_rfl i
  intro m
  induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro hm i
    simp only [pointwiseMulCircuit.go, Circuit.eval_append, Circuit.eval_mapInputs]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last m : Fin (m + 1)) = Fin.natAdd m (0 : Fin 1) := by ext; simp
      rw [h1, Fin.append_right, mulTwoCircuit_eval]
      simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
        Fin.append_left, Fin.append_right, Fin.val_natAdd, add_zero]
    · have h2 : j.castSucc = Fin.castAdd 1 j := rfl
      rw [h2, Fin.append_left]
      exact ih (Nat.le_of_succ_le hm) j

/-- `pointwiseMulCircuit F n` uses exactly `n` multiplications. -/
theorem mulCount_pointwiseMulCircuit (F : Type*) (n : ℕ) :
    mulCount (pointwiseMulCircuit F n) = n := by
  suffices ∀ (m : ℕ) (hm : m ≤ n), mulCount (pointwiseMulCircuit.go F n m hm) = m from
    this n le_rfl
  intro m
  induction m with
  | zero => intro _; rw [pointwiseMulCircuit.go, mulCount_wiring]
  | succ m ih =>
    intro hm
    simp only [pointwiseMulCircuit.go, mulCount_append, mulCount_mapInputs, mulCount_mulTwoCircuit,
      ih (Nat.le_of_succ_le hm)]

/-- `pointwiseMulCircuit F n` has multiplicative depth at most `1`. -/
theorem mulDepth_pointwiseMulCircuit_le (F : Type*) (n : ℕ) :
    mulDepth (pointwiseMulCircuit F n) ≤ 1 := by
  suffices ∀ (m : ℕ) (hm : m ≤ n), mulDepth (pointwiseMulCircuit.go F n m hm) ≤ 1 from
    this n le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    simp only [pointwiseMulCircuit.go, mulDepth_wiring, Nat.zero_le]
  | succ m ih =>
    intro hm
    simp only [pointwiseMulCircuit.go]
    have h1 := mulDepth_append_le (pointwiseMulCircuit.go F n m (Nat.le_of_succ_le hm))
      ((mulTwoCircuit F).mapInputs fun b : Fin 2 =>
        if b.val = 0 then Fin.castAdd n ⟨m, hm⟩ else Fin.natAdd n ⟨m, hm⟩)
    have h2 := ih (Nat.le_of_succ_le hm)
    simp only [mulDepth_mapInputs, mulDepth_mulTwoCircuit] at h1
    omega

/-- Dot-product arithmetic circuit on two `n`-entry vectors (`2 * n` inputs, `1` output):
computes `dotProduct v w` with `n` multiplications and multiplicative depth `≤ 1`. -/
def dotProductCircuit (F : Type*) [Zero F] (n : ℕ) : Circuit (arithSignature F) (n + n) 1 :=
  (sumTreeCircuit F n).comp (pointwiseMulCircuit F n)

/-- `dotProductCircuit F n` evaluates to `dotProduct v w`. -/
theorem dotProductCircuit_eval {F : Type*} [CommSemiring F] (n : ℕ)
    (v w : Fin n → F) (j : Fin 1) :
    (dotProductCircuit F n).eval (arithInterpretation F) (Fin.append v w) j = dotProduct v w := by
  simp only [dotProductCircuit, Circuit.eval_comp, sumTreeCircuit_eval, dotProduct_eq_sum]
  refine Finset.sum_congr rfl fun i _ => pointwiseMulCircuit_eval n v w i

/-- `dotProductCircuit F n` uses exactly `n` multiplications. -/
theorem mulCount_dotProductCircuit (F : Type*) [Zero F] (n : ℕ) :
    mulCount (dotProductCircuit F n) = n := by
  simp only [dotProductCircuit, mulCount_comp, mulCount_pointwiseMulCircuit,
    mulCount_sumTreeCircuit, add_zero]

/-- `dotProductCircuit F n` has multiplicative depth at most `1`. -/
theorem mulDepth_dotProductCircuit_le (F : Type*) [Zero F] (n : ℕ) :
    mulDepth (dotProductCircuit F n) ≤ 1 := by
  have h := mulDepth_comp_le (sumTreeCircuit F n) (pointwiseMulCircuit F n)
  rw [mulDepth_sumTreeCircuit, add_zero] at h
  exact h.trans (mulDepth_pointwiseMulCircuit_le F n)

end Papers.arxiv_2306_06739
