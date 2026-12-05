module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Slote, "Parity vs. AC0 with simple
   quantum preprocessing", arXiv:2311.13679, https://arxiv.org/abs/2311.13679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2311_13679.NonlocalGames
import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part C): Blockwise Approximate Degree and Amplification Proposition

Formalizes the blockwise amplification proposition (`main.tex:640`) and Section 2 non-vacuity
witness of `arXiv:2311.13679`:

- Unbounded-fan-in `AC0` circuit gadgets: restriction (`restrictUnboundedCircuit`), negation,
  parallel fan-out, and depth-2 threshold DNF.
- Interleaved `R`-copy product distributions preserving blockwise `(m - 1)`-wise
  indistinguishability (`blockKIndistinguishable_interleavedProd`) and Chebyshev concentration
  (`chebyshev_prodPMF_count`).
- **Proposition (`main.tex:640`)**: `BlockwiseQuestion` implies `MainConjectureWithAdvice` and
  `MainConjecture` (`blockwiseQuestion_implies_mainConjectureWithAdvice`,
  `blockwiseQuestion_implies_mainConjecture`).
- Unconditional non-degenerate 4-qubit CNOT witness (`section2_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2311_13679

open Finset Cslib Cslib.BitString Cslib.Quantum Cslib.QueryComplexity
open Cslib.Circuits Cslib.Circuits.Boolean.Unbounded
open scoped BigOperators NNReal

/-! ### `AC0` circuit gadgets, product distributions, and Proposition (`main.tex:640`) -/

private theorem depth_mapInputs_le {σ : Signature} {n n' m : ℕ} (c : Circuit σ n m)
    (f : Fin n → Fin n') : (c.mapInputs f).depth = c.depth := by
  have hprog : ∀ {g : ℕ} (p : Program σ n g), (p.mapInputs f).depths = p.depths := by
    intro g p
    induction p with
    | empty => rfl
    | gate p line ih =>
      funext k
      cases k using Fin.lastCases with
      | last =>
        simp only [Program.mapInputs_gate, Program.depths_gate_last, Line.depth, Line.mapInputs_op,
          Line.mapInputs_wires, Function.comp_apply]
        congr 1; congr 1
        funext acc j
        congr 1
        cases line.wires j <;> simp [Program.wireDepths, ih]
      | cast j => simp [Program.mapInputs_gate, ih]
  have hout : ∀ j, (c.mapInputs f).program.wireDepths ((c.mapInputs f).outputs j) =
      c.program.wireDepths (c.outputs j) := fun j => by
    rw [Circuit.mapInputs_program, Circuit.mapInputs_outputs]
    cases h : c.outputs j <;> simp [h, Program.wireDepths, hprog]
  exact le_antisymm
    ((Circuit.depth_le_iff _).mpr fun j => (hout j).le.trans (c.outputDepths_le_depth j))
    ((Circuit.depth_le_iff _).mpr fun j =>
      (hout j).symm.le.trans ((c.mapInputs f).outputDepths_le_depth j))

private theorem wireDepths_append_castAdd {σ : Signature} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (w : Wire n g₁) :
    (p.append feed q).wireDepths (w.castAdd g₂) = p.wireDepths w := by
  induction q with
  | empty => cases w <;> rfl
  | @gate g' q line ih =>
    cases w with
    | input i => rfl
    | gate j =>
      have hcast : Fin.castAdd (g' + 1) j = (Fin.castAdd g' j).castSucc := Fin.ext rfl
      change ((p.append feed q).gate (line.mapWires (Program.appendedWire feed))).depths
          (Fin.castAdd (g' + 1) j) = p.depths j
      rw [hcast, Program.depths_gate_castSucc]
      exact ih

private theorem wireDepths_append_appendedWire_le {σ : Signature} {n k g₁ g₂ d₁ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (hfeed : ∀ i, p.wireDepths (feed i) ≤ d₁)
    (q : Program σ k g₂) (w : Wire k g₂) :
    (p.append feed q).wireDepths (Program.appendedWire feed w) ≤ d₁ + q.wireDepths w := by
  induction q with
  | empty =>
    cases w with
    | input i =>
      simp only [Program.appendedWire_input, Program.wireDepths_input, add_zero]
      exact (wireDepths_append_castAdd p feed .empty (feed i)).trans_le (hfeed i)
    | gate j => exact j.elim0
  | @gate g' q line ih =>
    cases w with
    | input i =>
      simp only [Program.appendedWire_input, Program.wireDepths_input, add_zero]
      exact (wireDepths_append_castAdd p feed (q.gate line) (feed i)).trans_le (hfeed i)
    | gate j =>
      cases j using Fin.lastCases with
      | last =>
        change ((p.append feed q).gate (line.mapWires (Program.appendedWire feed))).depths
            (Fin.natAdd g₁ (Fin.last g')) ≤ d₁ + (q.gate line).depths (Fin.last g')
        rw [Program.depths_gate_last]
        have hlast : Fin.natAdd g₁ (Fin.last g') = Fin.last (g₁ + g') := Fin.ext rfl
        have hgl := Program.depths_gate_last (p.append feed q)
          (line.mapWires (Program.appendedWire feed))
        rw [hlast, hgl]
        have hpos := Line.depth_pos line q.wireDepths
        have hline := (Line.depth_le_add_one_iff (line.mapWires (Program.appendedWire feed))
          (p.append feed q).wireDepths (d := d₁ + line.depth q.wireDepths - 1)).mpr fun a => by
          have ha := ih (line.wires a)
          have hle : q.wireDepths (line.wires a) + 1 ≤ line.depth q.wireDepths := by
            have := (Line.depth_le_add_one_iff line q.wireDepths (d :=
              line.depth q.wireDepths - 1)).mp (by omega) a
            omega
          change (p.append feed q).wireDepths (Program.appendedWire feed (line.wires a)) ≤ _
          omega
        omega
      | cast j =>
        have hcast : Fin.natAdd g₁ j.castSucc = (Fin.natAdd g₁ j).castSucc := Fin.ext rfl
        change ((p.append feed q).gate (line.mapWires (Program.appendedWire feed))).depths
            (Fin.natAdd g₁ j.castSucc) ≤ d₁ + (q.gate line).depths j.castSucc
        rw [hcast, Program.depths_gate_castSucc, Program.depths_gate_castSucc]
        exact ih (.gate j)

private theorem depth_comp_le {σ : Signature} {n m p : ℕ} (d : Circuit σ m p) (c : Circuit σ n m) :
    (d.comp c).depth ≤ c.depth + d.depth := by
  rw [Circuit.depth_le_iff]
  intro j
  exact (wireDepths_append_appendedWire_le c.program c.outputs c.outputDepths_le_depth
    d.program (d.outputs j)).trans (Nat.add_le_add_left (d.outputDepths_le_depth j) _)

private theorem depth_append_le {σ : Signature} {n m p : ℕ}
    (c : Circuit σ n m) (d : Circuit σ n p) :
    (c.append d).depth ≤ max c.depth d.depth := by
  rw [Circuit.depth_le_iff]
  intro j
  induction j using Fin.addCases with
  | left i =>
    change (c.program.append Wire.input d.program).wireDepths
        (Fin.append (Wire.castAdd d.size ∘ c.outputs)
          (Program.appendedWire Wire.input ∘ d.outputs) (Fin.castAdd p i)) ≤ _
    rw [Fin.append_left, Function.comp_apply, wireDepths_append_castAdd]
    exact (c.outputDepths_le_depth i).trans (le_max_left _ _)
  | right i =>
    change (c.program.append Wire.input d.program).wireDepths
        (Fin.append (Wire.castAdd d.size ∘ c.outputs)
          (Program.appendedWire Wire.input ∘ d.outputs) (Fin.natAdd m i)) ≤ _
    rw [Fin.append_right, Function.comp_apply]
    have h := wireDepths_append_appendedWire_le c.program Wire.input
      (d₁ := 0) (fun _ => le_rfl) d.program (d.outputs i)
    rw [zero_add] at h
    exact h.trans ((d.outputDepths_le_depth i).trans (le_max_right _ _))

/-- Restrict an `Unbounded` circuit along `e : Fin n ↪ Fin N` and fixed bits `a : Fin N → Bool`,
increasing size by `2` and depth by at most `1`. -/
@[expose] def restrictUnboundedCircuit {N n : ℕ} (C : Circuit signature N 1)
    (e : Fin n ↪ Fin N) (a : Fin N → Bool) : Circuit signature n 1 :=
  let pConst : Program signature n 2 :=
    (Program.empty.gate ⟨Op.or 0, Fin.elim0⟩).gate ⟨Op.and 0, Fin.elim0⟩
  let feed : Fin N → Wire n 2 := fun j =>
    match (List.finRange n).find? (fun i : Fin n => e i == j) with
    | some i => Wire.input i
    | none => if a j then Wire.gate 1 else Wire.gate 0
  ⟨pConst.append feed C.program, Program.appendedWire feed ∘ C.outputs⟩

theorem restrictUnboundedCircuit_spec {N n : ℕ} (C : Circuit signature N 1)
    {f : BooleanFunction N} (hC : C.Computes interpretation (single f))
    (e : Fin n ↪ Fin N) (a : Fin N → Bool) :
    (restrictUnboundedCircuit C e a).Computes interpretation (single (restrictFun f e a)) ∧
      (restrictUnboundedCircuit C e a).size = C.size + 2 ∧
      (restrictUnboundedCircuit C e a).depth ≤ C.depth + 1 := by
  let pConst : Program signature n 2 :=
    (Program.empty.gate ⟨Op.or 0, Fin.elim0⟩).gate ⟨Op.and 0, Fin.elim0⟩
  let feed : Fin N → Wire n 2 := fun j =>
    match (List.finRange n).find? (fun i : Fin n => e i == j) with
    | some i => Wire.input i
    | none => if a j then Wire.gate 1 else Wire.gate 0
  refine ⟨fun x => ?_, by simp [restrictUnboundedCircuit, add_comm], ?_⟩
  · funext o; fin_cases o
    change (pConst.append feed C.program).trace interpretation x
        (Program.appendedWire feed (C.outputs 0)) = restrictFun f e a x
    rw [Program.trace_append_appendedWire]
    have hin : (fun j => pConst.trace interpretation x (feed j)) = fun j =>
        match (List.finRange n).find? (fun i : Fin n => e i == j) with
        | some i => x i
        | none => a j := by
      funext j; dsimp only [feed]
      cases (List.finRange n).find? (fun i : Fin n => e i == j) with
      | some i => rfl
      | none =>
        cases h : a j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change pConst.eval interpretation x 0 = false
          rfl
        · simp only [↓reduceIte]
          change pConst.eval interpretation x 1 = true
          rfl
    rw [hin]
    exact congrFun (hC _) 0
  · rw [Circuit.depth_le_iff]; intro o
    have hfeed (j : Fin N) : pConst.wireDepths (feed j) ≤ 1 := by
      dsimp only [feed]
      cases (List.finRange n).find? (fun i : Fin n => e i == j) with
      | some _ => simp
      | none =>
        cases a j
        · simp only [Bool.false_eq_true, ↓reduceIte, Program.wireDepths_gateWire]
          change pConst.depths (Fin.last 0).castSucc ≤ 1
          rw [Program.depths_gate_castSucc, Program.depths_gate_last, Line.depth_le_add_one_iff]
          intro a; exact a.elim0
        · simp only [↓reduceIte, Program.wireDepths_gateWire]
          change pConst.depths (Fin.last 1) ≤ 1
          rw [Program.depths_gate_last, Line.depth_le_add_one_iff]
          intro a; exact a.elim0
    have h := wireDepths_append_appendedWire_le pConst feed hfeed C.program (C.outputs o)
    have ho : C.program.wireDepths (C.outputs o) ≤ C.depth := C.outputDepths_le_depth o
    exact h.trans (by omega)

/-- Restricting an unbounded-fan-in Boolean circuit adds only `0`-arity constant gates, so its
`wireSize` is unchanged. -/
theorem wireSize_restrictUnboundedCircuit {N n : ℕ} (C : Circuit signature N 1)
    (e : Fin n ↪ Fin N) (a : Fin N → Bool) :
    wireSize (restrictUnboundedCircuit C e a) = wireSize C := by
  have happ : ∀ {n₁ n₂ g₁ g₂ : ℕ} (p : Program signature n₁ g₁)
      (feed : Fin n₂ → Wire n₁ g₁) (q : Program signature n₂ g₂),
      (∑ k : Fin (g₁ + g₂), ((p.append feed q).lines k).op.arity) =
        (∑ k : Fin g₁, (p.lines k).op.arity) + (∑ k : Fin g₂, (q.lines k).op.arity) := by
    intro n₁ n₂ g₁ g₂ p feed q
    induction q with
    | empty =>
      change (∑ k : Fin g₁, (p.lines k).op.arity) =
        (∑ k : Fin g₁, (p.lines k).op.arity) +
          ∑ k : Fin 0, (((Program.empty (σ := signature)).lines k).op.arity)
      simp
    | @gate g' q line ih =>
      change (∑ k : Fin ((g₁ + g') + 1),
          (((p.append feed q).gate (line.mapWires (Program.appendedWire feed))).lines k).op.arity) =
        (∑ k : Fin g₁, (p.lines k).op.arity) + ∑ k : Fin (g' + 1), ((q.gate line).lines k).op.arity
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op, ih,
        add_assoc]
  rw [wireSize_eq_sum, wireSize_eq_sum, restrictUnboundedCircuit]
  change (∑ k : Fin (2 + C.size),
      ((((Program.empty.gate ⟨Op.or 0, Fin.elim0⟩).gate ⟨Op.and 0, Fin.elim0⟩).append _
        C.program).lines k).op.arity) = _
  rw [happ]
  have hconst : (∑ k : Fin 2,
      (((Program.empty (σ := signature) (inputCount := n)).gate ⟨Op.or 0, Fin.elim0⟩).gate
        ⟨Op.and 0, Fin.elim0⟩ |>.lines k).op.arity) = 0 := by
    rw [Fin.sum_univ_two]; rfl
  rw [hconst, zero_add]

/-- Negate a single-output `Unbounded` circuit, adding `1` gate and at most `1` depth. -/
private def negateUnboundedCircuit {n : ℕ} (C : Circuit signature n 1) : Circuit signature n 1 :=
  (⟨Program.empty.gate ⟨Op.not, fun _ => Wire.input 0⟩, fun _ => Wire.gate 0⟩ :
    Circuit signature 1 1).comp C

private theorem negateUnboundedCircuit_spec {n : ℕ} (C : Circuit signature n 1)
    {f : BooleanFunction n} (hC : C.Computes interpretation (single f)) :
    (negateUnboundedCircuit C).Computes interpretation (single (fun x => !f x)) ∧
      (negateUnboundedCircuit C).size = C.size + 1 ∧
      (negateUnboundedCircuit C).depth ≤ C.depth + 1 := by
  let notC : Circuit signature 1 1 :=
    ⟨Program.empty.gate ⟨Op.not, fun _ => Wire.input 0⟩, fun _ => Wire.gate 0⟩
  have hnot : notC.Computes interpretation (single fun b : Fin 1 → Bool => !b 0) := by
    intro b; funext o; fin_cases o
    change (Program.empty.gate ⟨Op.not, fun _ => Wire.input 0⟩).eval interpretation b (Fin.last 0) =
      _
    rw [Program.eval_gate_last]; rfl
  have hnot_d : notC.depth = 1 := by decide
  refine ⟨fun x => ?_, rfl, (depth_comp_le notC C).trans (by rw [hnot_d])⟩
  rw [negateUnboundedCircuit, Circuit.eval_comp, hC x, hnot]
  funext o; rfl

/-- Parallel fan-out circuit evaluating `R` copies of `C` on projections
`proj r : Fin n → Fin M`. -/
private def parallelCopiesCircuit {n M : ℕ} (C : Circuit signature n 1) :
    ∀ (R : ℕ), (Fin R → Fin n → Fin M) → Circuit signature M R
  | 0, _ => Circuit.wiring signature Fin.elim0
  | R + 1, proj =>
    (parallelCopiesCircuit C R (fun r => proj r.castSucc)).append (C.mapInputs (proj (Fin.last R)))

private theorem parallelCopiesCircuit_spec {n M : ℕ} (C : Circuit signature n 1)
    {f : BooleanFunction n} (hC : C.Computes interpretation (single f)) :
    ∀ (R : ℕ) (proj : Fin R → Fin n → Fin M),
      (parallelCopiesCircuit C R proj).Computes interpretation (fun x r => f (x ∘ proj r)) ∧
      (parallelCopiesCircuit C R proj).size = R * C.size ∧
      (parallelCopiesCircuit C R proj).depth ≤ C.depth := by
  intro R
  induction R with
  | zero =>
    intro proj
    refine ⟨fun x => funext fun r => r.elim0, by simp [parallelCopiesCircuit],
      by simp [parallelCopiesCircuit]⟩
  | succ R ih =>
    intro proj
    obtain ⟨hcomp, hsz, hd⟩ := ih (fun r => proj r.castSucc)
    refine ⟨fun x => ?_, ?_, ?_⟩
    · simp only [parallelCopiesCircuit, Cslib.Circuits.Circuit.eval_append, hcomp x,
        Circuit.eval_mapInputs]
      funext r
      cases r using Fin.lastCases with
      | last =>
        have : Fin.last R = Fin.natAdd R (0 : Fin 1) := Fin.ext rfl
        rw [this, Fin.append_right]
        exact congrFun (hC _) 0
      | cast r =>
        have : r.castSucc = Fin.castAdd 1 r := Fin.ext rfl
        rw [this, Fin.append_left]; rfl
    · simp only [parallelCopiesCircuit, Circuit.size_append, Circuit.mapInputs_size, hsz]
      ring
    · exact (depth_append_le _ _).trans (max_le hd (by rw [depth_mapInputs_le]))

/-- Depth-2 DNF circuit computing `threshold R τ` (`decide (τ ≤ #{r | x r = true})`) of size at most
`2 ^ R + 1`. -/
private noncomputable def thresholdDNFCircuit (R τ : ℕ) : Circuit signature R 1 :=
  let sets : List (Finset (Fin R)) :=
    (Finset.univ.filter fun S : Finset (Fin R) => τ ≤ S.card).toList
  let rec buildAnds : ∀ (ls : List (Finset (Fin R))), Program signature R ls.length
    | [] => Program.empty
    | S :: ls =>
      let elems := S.toList
      let line : Line signature R ls.length :=
        ⟨Op.and elems.length, fun j => Wire.input (elems[j.1]'j.2)⟩
      (buildAnds ls).gate line
  let progAnds := buildAnds sets
  let topLine : Line signature R sets.length :=
    ⟨Op.or sets.length, fun j => Wire.gate j⟩
  ⟨progAnds.gate topLine, fun _ => Wire.gate (Fin.last sets.length)⟩

private theorem thresholdDNFCircuit_spec (R τ : ℕ) :
    (thresholdDNFCircuit R τ).Computes interpretation
        (single fun x : Fin R →
          Bool => decide (τ ≤ (Finset.univ.filter fun r => x r = true).card)) ∧
      (thresholdDNFCircuit R τ).size ≤ 2 ^ R + 1 ∧
      (thresholdDNFCircuit R τ).depth ≤ 2 := by
  let sets : List (Finset (Fin R)) :=
    (Finset.univ.filter fun S : Finset (Fin R) => τ ≤ S.card).toList
  have hbuild_eval (ls : List (Finset (Fin R))) (x : Fin R → Bool) :
      (∃ j : Fin ls.length, (thresholdDNFCircuit.buildAnds R ls).eval interpretation x j = true) ↔
        ∃ S ∈ ls, ∀ r ∈ S, x r = true := by
    induction ls with
    | nil => simp [thresholdDNFCircuit.buildAnds]
    | cons S ls ih =>
      simp only [List.length_cons, List.mem_cons]
      constructor
      · rintro ⟨j, hj⟩
        cases j using Fin.lastCases with
        | last =>
          rw [thresholdDNFCircuit.buildAnds, Program.eval_gate_last, Line.eval, interpretation_and,
            decide_eq_true_iff] at hj
          simp only [Function.comp_apply, Wire.elim] at hj
          refine ⟨S, Or.inl rfl, fun r hr => ?_⟩
          have hr' : r ∈ S.toList := Finset.mem_toList.mpr hr
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr'
          exact hj ⟨idx, hidx⟩
        | cast j =>
          rw [thresholdDNFCircuit.buildAnds, Program.eval_gate_castSucc] at hj
          obtain ⟨S', hS', hval⟩ := ih.mp ⟨j, hj⟩
          exact ⟨S', Or.inr hS', hval⟩
      · rintro ⟨S', rfl | hS', hval⟩
        · refine ⟨Fin.last ls.length, ?_⟩
          rw [thresholdDNFCircuit.buildAnds, Program.eval_gate_last, Line.eval, interpretation_and,
            decide_eq_true_iff]
          intro j
          exact hval _ (Finset.mem_toList.mp (List.getElem_mem j.2))
        · obtain ⟨j, hj⟩ := ih.mpr ⟨S', hS', hval⟩
          refine ⟨j.castSucc, ?_⟩
          rw [thresholdDNFCircuit.buildAnds, Program.eval_gate_castSucc]
          exact hj
  have hbuild_depth (ls : List (Finset (Fin R))) :
      ∀ j : Fin ls.length, (thresholdDNFCircuit.buildAnds R ls).depths j ≤ 1 := by
    induction ls with
    | nil => intro j; exact j.elim0
    | cons S ls ih =>
      intro j
      cases j using Fin.lastCases with
      | last =>
        rw [thresholdDNFCircuit.buildAnds, Program.depths_gate_last, Line.depth_le_add_one_iff]
        intro a; simp
      | cast j =>
        rw [thresholdDNFCircuit.buildAnds, Program.depths_gate_castSucc]
        exact ih j
  refine ⟨fun x => ?_, ?_, ?_⟩
  · funext o; fin_cases o
    change ((thresholdDNFCircuit.buildAnds R sets).gate _).eval interpretation x
        (Fin.last sets.length) = decide (τ ≤ (Finset.univ.filter fun r => x r = true).card)
    rw [Program.eval_gate_last]
    change decide (∃ j : Fin sets.length,
        (thresholdDNFCircuit.buildAnds R sets).eval interpretation x j = true) =
      decide (τ ≤ (Finset.univ.filter fun r => x r = true).card)
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hbuild_eval]
    constructor
    · rintro ⟨S, hS, hval⟩
      have hS' : τ ≤ S.card := (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2
      exact hS'.trans (Finset.card_le_card fun r hr =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval r hr⟩)
    · intro hle
      let S := Finset.univ.filter fun r : Fin R => x r = true
      exact ⟨S, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩),
        fun r hr => (Finset.mem_filter.mp hr).2⟩
  · change sets.length + 1 ≤ 2 ^ R + 1
    have hlen : sets.length ≤ (Finset.univ : Finset (Finset (Fin R))).card := by
      dsimp only [sets]; rw [Finset.length_toList]; exact Finset.card_filter_le _ _
    simpa [Fintype.card_finset] using Nat.add_le_add_right hlen 1
  · rw [Circuit.depth_le_iff]; intro o
    change ((thresholdDNFCircuit.buildAnds R sets).gate _).depths (Fin.last sets.length) ≤ 2
    rw [Program.depths_gate_last, Line.depth_le_add_one_iff]
    intro j; exact hbuild_depth sets j

/-- `R`-fold product distribution on `Fin R → α`. -/
private noncomputable def prodPMF {α : Type*} [Fintype α] (R : ℕ) (μ : PMF α) :
    PMF (Fin R → α) :=
  PMF.ofFintype (fun xs => ∏ r : Fin R, μ (xs r)) <| by
    rw [← Fintype.prod_sum (f := fun (_ : Fin R) (a : α) => μ a)]
    have h1 : ∑ a : α, μ a = 1 := by simpa [tsum_fintype] using μ.tsum_coe
    simp [h1]

/-- Interleaving equivalence packing `R` copies of `m * k` bits into `m` blocks of `R * k` bits. -/
private def interleaveEquiv (m k R : ℕ) (hk : 0 < k) (hR : 0 < R) :
    (Fin R → Fin (m * k) → Bool) ≃ (Fin (m * (R * k)) → Bool) :=
  let idxEquiv : (Fin R × Fin (m * k)) ≃ Fin (m * (R * k)) :=
    { toFun := fun ⟨r, j⟩ =>
        let b := j.1 / k
        let off := j.1 % k
        ⟨b * (R * k) + r.1 * k + off, by
          have hb : b < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ j.2)
          have hoff : off < k := Nat.mod_lt j.1 hk
          have hr : r.1 < R := r.2
          have h1 : b * (R * k) + (R * k) ≤ m * (R * k) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
          have h2 : r.1 * k + k ≤ R * k := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
          omega⟩
      invFun := fun idx =>
        let b := idx.1 / (R * k)
        let rem := idx.1 % (R * k)
        let r := rem / k
        let off := rem % k
        (⟨r, Nat.div_lt_of_lt_mul (Nat.mul_comm R k ▸ Nat.mod_lt idx.1 (Nat.mul_pos hR hk))⟩,
          ⟨b * k + off, by
            have hb : b < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m (R * k) ▸ idx.2)
            have hoff : off < k := Nat.mod_lt rem hk
            have h1 : b * k + k ≤ m * k := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
            omega⟩)
      left_inv := fun ⟨r, j⟩ => by
        have hoff : j.1 % k < k := Nat.mod_lt j.1 hk
        have hr : r.1 < R := r.2
        have hrem_lt : r.1 * k + j.1 % k < R * k := by
          have : r.1 * k + k ≤ R * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
          omega
        have hdiv : (j.1 / k * (R * k) + r.1 * k + j.1 % k) / (R * k) = j.1 / k := by
          rw [add_assoc, mul_comm (j.1 / k), Nat.mul_add_div (Nat.mul_pos hR hk),
            Nat.div_eq_of_lt hrem_lt, add_zero]
        have hmod : (j.1 / k * (R * k) + r.1 * k + j.1 % k) % (R * k) = r.1 * k + j.1 % k := by
          rw [add_assoc, mul_comm (j.1 / k), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
        ext
        · dsimp only
          rw [hmod, mul_comm r.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt hoff, add_zero]
        · dsimp only
          rw [hdiv, hmod, mul_comm r.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff, mul_comm,
            Nat.div_add_mod]
      right_inv := fun idx => by
        ext; dsimp only
        have h1 : (idx.1 % (R * k) / k) * k + idx.1 % (R * k) % k = idx.1 % (R * k) := by
          rw [mul_comm]; exact Nat.div_add_mod _ k
        have h2 : (idx.1 / (R * k)) * (R * k) + idx.1 % (R * k) = idx.1 := by
          rw [mul_comm]; exact Nat.div_add_mod _ (R * k)
        have hdiv : (idx.1 / (R * k) * k + idx.1 % (R * k) % k) / k = idx.1 / (R * k) := by
          rw [mul_comm (idx.1 / (R * k)) k, Nat.mul_add_div hk,
            Nat.div_eq_of_lt (Nat.mod_lt _ hk), add_zero]
        have hmod : (idx.1 / (R * k) * k + idx.1 % (R * k) % k) % k = idx.1 % (R * k) % k := by
          rw [mul_comm (idx.1 / (R * k)) k, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hk)]
        rw [hdiv, hmod]; omega }
  (Equiv.curry (Fin R) (Fin (m * k)) Bool).symm.trans (Equiv.arrowCongr idxEquiv (Equiv.refl Bool))

/-- `R`-copy interleaved products preserve blockwise `(m - 1)`-wise indistinguishability. -/
private theorem blockKIndistinguishable_interleavedProd {m k R : ℕ} (hk : 0 < k) (hR : 0 < R)
    {μ ν : PMF (Fin (m * k) → Bool)}
    (hind : BlockKIndistinguishable (blockIndex (m := m) (k := k)) (m - 1) μ ν) :
    BlockKIndistinguishable (blockIndex (m := m) (k := R * k)) (m - 1)
      ((prodPMF R μ).map (interleaveEquiv m k R hk hR))
      ((prodPMF R ν).map (interleaveEquiv m k R hk hR)) := by
  rw [blockKIndistinguishable_iff_expect_chi] at hind ⊢
  intro S hS
  let e := interleaveEquiv m k R hk hR
  -- Decompose `S` into its slice `S_r ⊆ Fin (m * k)` for each copy `r : Fin R`.
  let proj (r : Fin R) (j : Fin (m * k)) : Fin (m * (R * k)) :=
    ⟨(j.1 / k) * (R * k) + r.1 * k + j.1 % k, by
      have hb : j.1 / k < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ j.2)
      have hoff : j.1 % k < k := Nat.mod_lt j.1 hk
      have h1 : j.1 / k * (R * k) + (R * k) ≤ m * (R * k) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
      have h2 : r.1 * k + k ≤ R * k := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ r.2
      omega⟩
  let slice (r : Fin R) : Finset (Fin (m * k)) := Finset.univ.filter fun j => proj r j ∈ S
  have hblock (r : Fin R) (j : Fin (m * k)) :
      blockIndex (m := m) (k := R * k) (proj r j) = blockIndex (m := m) (k := k) j := by
    ext; rw [blockIndex_val, blockIndex_val]; dsimp only [proj]
    have hoff : j.1 % k < k := Nat.mod_lt j.1 hk
    have hrem_lt : r.1 * k + j.1 % k < R * k := by
      have : r.1 * k + k ≤ R * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ r.2
      omega
    rw [add_assoc, mul_comm (j.1 / k), Nat.mul_add_div (Nat.mul_pos hR hk),
      Nat.div_eq_of_lt hrem_lt, add_zero]
  have hslice_card (r : Fin R) : blockCard (blockIndex (m := m) (k := k)) (slice r) ≤ m - 1 := by
    refine le_trans (Finset.card_le_card ?_) hS
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨proj r j, (Finset.mem_filter.mp hj).2, hblock r j⟩
  have hchi_factor (xs : Fin R → Fin (m * k) → Bool) :
      chi ℝ S (e xs) = ∏ r : Fin R, chi ℝ (slice r) (xs r) := by
    simp only [chi]
    let pairSet : Finset (Fin R × Fin (m * k)) :=
      Finset.univ.filter fun p => proj p.1 p.2 ∈ S
    have hprod1 : ∏ idx ∈ S, (-1 : ℝ) ^ (e xs idx).toNat =
        ∏ p ∈ pairSet, (-1 : ℝ) ^ (xs p.1 p.2).toNat := by
      refine Finset.prod_nbij' (fun idx =>
          let b := idx.1 / (R * k)
          let rem := idx.1 % (R * k)
          (⟨rem / k, Nat.div_lt_of_lt_mul
            (Nat.mul_comm R k ▸ Nat.mod_lt idx.1 (Nat.mul_pos hR hk))⟩,
            ⟨b * k + rem % k, by
              have hb : b < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m (R * k) ▸ idx.2)
              have hoff : rem % k < k := Nat.mod_lt rem hk
              have h1 : b * k + k ≤ m * k := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
              omega⟩))
        (fun p => proj p.1 p.2)
        (fun idx hidx => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hback : proj
              ⟨idx.1 % (R * k) / k, Nat.div_lt_of_lt_mul
                (Nat.mul_comm R k ▸ Nat.mod_lt idx.1 (Nat.mul_pos hR hk))⟩
              ⟨idx.1 / (R * k) * k + idx.1 % (R * k) % k, by
                have hb : idx.1 / (R * k) < m :=
                  Nat.div_lt_of_lt_mul (Nat.mul_comm m (R * k) ▸ idx.2)
                have hoff : idx.1 % (R * k) % k < k := Nat.mod_lt _ hk
                have h1 : idx.1 / (R * k) * k + k ≤ m * k := by
                  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
                omega⟩ = idx := by
            ext; dsimp only [proj]
            have hdiv : (idx.1 / (R * k) * k + idx.1 % (R * k) % k) / k = idx.1 / (R * k) := by
              rw [mul_comm (idx.1 / (R * k)) k, Nat.mul_add_div hk,
                Nat.div_eq_of_lt (Nat.mod_lt _ hk), add_zero]
            have hmod : (idx.1 / (R * k) * k + idx.1 % (R * k) % k) % k = idx.1 % (R * k) % k := by
              rw [mul_comm (idx.1 / (R * k)) k, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (Nat.mod_lt _ hk)]
            have h1 : (idx.1 % (R * k) / k) * k + idx.1 % (R * k) % k = idx.1 % (R * k) := by
              rw [mul_comm]; exact Nat.div_add_mod _ k
            have h2 : (idx.1 / (R * k)) * (R * k) + idx.1 % (R * k) = idx.1 := by
              rw [mul_comm]; exact Nat.div_add_mod _ (R * k)
            rw [hdiv, hmod]; omega
          simpa only [hback] using hidx)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun idx _ => by
          ext; dsimp only [proj]
          have hdiv : (idx.1 / (R * k) * k + idx.1 % (R * k) % k) / k = idx.1 / (R * k) := by
            rw [mul_comm (idx.1 / (R * k)) k, Nat.mul_add_div hk,
              Nat.div_eq_of_lt (Nat.mod_lt _ hk), add_zero]
          have hmod : (idx.1 / (R * k) * k + idx.1 % (R * k) % k) % k = idx.1 % (R * k) % k := by
            rw [mul_comm (idx.1 / (R * k)) k, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hk)]
          have h1 : (idx.1 % (R * k) / k) * k + idx.1 % (R * k) % k = idx.1 % (R * k) := by
            rw [mul_comm]; exact Nat.div_add_mod _ k
          have h2 : (idx.1 / (R * k)) * (R * k) + idx.1 % (R * k) = idx.1 := by
            rw [mul_comm]; exact Nat.div_add_mod _ (R * k)
          rw [hdiv, hmod]; omega)
        (fun ⟨r, j⟩ _ => by
          have hoff : j.1 % k < k := Nat.mod_lt j.1 hk
          have hrem_lt : r.1 * k + j.1 % k < R * k := by
            have : r.1 * k + k ≤ R * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ r.2
            omega
          have hdiv : (j.1 / k * (R * k) + r.1 * k + j.1 % k) / (R * k) = j.1 / k := by
            rw [add_assoc, mul_comm (j.1 / k), Nat.mul_add_div (Nat.mul_pos hR hk),
              Nat.div_eq_of_lt hrem_lt, add_zero]
          have hmod : (j.1 / k * (R * k) + r.1 * k + j.1 % k) % (R * k) = r.1 * k + j.1 % k := by
            rw [add_assoc, mul_comm (j.1 / k), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          ext
          · dsimp only [proj]
            rw [hmod, mul_comm r.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt hoff, add_zero]
          · dsimp only [proj]
            rw [hdiv, hmod, mul_comm r.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff, mul_comm,
              Nat.div_add_mod])
        (fun idx _ => rfl)
    rw [hprod1, Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Finset.prod_filter]
  have hexp (ρ : PMF (Fin (m * k) → Bool)) :
      pmfExpect ((prodPMF R ρ).map e) (chi ℝ S) =
        ∏ r : Fin R, pmfExpect ρ (chi ℝ (slice r)) := by
    have hmap : pmfExpect ((prodPMF R ρ).map e) (chi ℝ S) =
        pmfExpect (prodPMF R ρ) (fun xs => chi ℝ S (e xs)) := by
      classical
      rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
      have hstep (y : Fin (m * (R * k)) → Bool) :
          ((prodPMF R ρ).map e y).toReal * chi ℝ S y =
            ∑ xs : Fin R → Fin (m * k) → Bool,
              (if y = e xs then (prodPMF R ρ xs).toReal else 0) * chi ℝ S y := by
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]), Finset.sum_mul]
        refine Finset.sum_congr rfl fun xs _ => by split_ifs <;> simp
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xs _ => ?_
      rw [Finset.sum_eq_single (e xs)]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmap, pmfExpect_eq_sum]
    simp_rw [hchi_factor, prodPMF, PMF.ofFintype_apply, ENNReal.toReal_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (f := fun (r : Fin R) (x : Fin (m * k) → Bool) =>
      (ρ x).toReal * chi ℝ (slice r) x)]
    rfl
  rw [hexp μ, hexp ν]
  exact Finset.prod_congr rfl fun r _ => hind (slice r) (hslice_card r)

/-- Chebyshev concentration for `R` independent Bernoulli(`p`) trials under `prodPMF R ρ`. -/
private theorem chebyshev_prodPMF_count {α : Type*} [Fintype α] {R : ℕ} (ρ : PMF α)
    (g : α → Bool) {δ : ℝ} (hδ : 0 < δ) :
    let p : ℝ := (ρ.map g true).toReal
    ((prodPMF R ρ).map (fun xs => decide (δ ≤ |((Finset.univ.filter fun r : Fin R =>
      g (xs r) = true).card : ℝ) - (R : ℝ) * p|)) true).toReal ≤ (R : ℝ) / (4 * δ ^ 2) := by
  intro p
  have hp_eq : pmfExpect ρ (fun a => bitVal ℝ (g a)) = p := pmfExpect_bitVal ρ g
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    rw [← sum_pmf_toReal (ρ.map g), Fintype.sum_bool]
    linarith [ENNReal.toReal_nonneg (a := (ρ.map g) false)]
  have hmean0 (r : Fin R) :
      pmfExpect ρ (fun a => bitVal ℝ (g a) - p) = 0 := by
    have : pmfExpect ρ (fun a => bitVal ℝ (g a) - p) =
        pmfExpect ρ (fun a => bitVal ℝ (g a)) - pmfExpect ρ (fun _ => p) := by
      simp only [pmfExpect_eq_sum, mul_sub, Finset.sum_sub_distrib]
    rw [this, hp_eq, pmfExpect_const, sub_self]
  have hvar_single : pmfExpect ρ (fun a => (bitVal ℝ (g a) - p) ^ 2) = p * (1 - p) := by
    have hpt (a : α) : (bitVal ℝ (g a) - p) ^ 2 = (1 - 2 * p) * bitVal ℝ (g a) + p ^ 2 := by
      cases g a <;> simp [bitVal]; ring
    simp_rw [hpt]
    rw [pmfExpect_add, pmfExpect_smul, pmfExpect_const, hp_eq]
    ring
  have hvar : pmfExpect (prodPMF R ρ) (fun xs =>
      (((Finset.univ.filter fun r : Fin R => g (xs r) = true).card : ℝ) - (R : ℝ) * p) ^ 2) =
      (R : ℝ) * (p * (1 - p)) := by
    have hdiff (xs : Fin R → α) :
        ((Finset.univ.filter fun r : Fin R => g (xs r) = true).card : ℝ) - (R : ℝ) * p =
          ∑ r : Fin R, (bitVal ℝ (g (xs r)) - p) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      congr 1
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => by cases g (xs r) <;> simp [bitVal]
    simp_rw [hdiff, sq, Finset.sum_mul_sum, pmfExpect_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (r₁ : Fin R) :
        ∑ xs : Fin R → α, ∑ r₂ : Fin R,
          ((prodPMF R ρ xs).toReal * ((bitVal ℝ (g (xs r₁)) - p) * (bitVal ℝ (g (xs r₂)) - p))) =
        p * (1 - p) := by
      rw [Finset.sum_comm, Finset.sum_eq_single r₁]
      · -- Diagonal `r₂ = r₁`.
        have hfac (xs : Fin R → α) :
            (prodPMF R ρ xs).toReal * ((bitVal ℝ (g (xs r₁)) - p) * (bitVal ℝ (g (xs r₁)) - p)) =
            ∏ r : Fin R, (ρ (xs r)).toReal *
              (if r = r₁ then (bitVal ℝ (g (xs r)) - p) ^ 2 else 1) := by
          simp only [prodPMF, PMF.ofFintype_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib,
            Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
        simp_rw [hfac, ← Fintype.prod_sum (f := fun (r : Fin R) (a : α) =>
          (ρ a).toReal * (if r = r₁ then (bitVal ℝ (g a) - p) ^ 2 else 1))]
        rw [Finset.prod_eq_single r₁]
        · simpa [pmfExpect_eq_sum] using hvar_single
        · intro r _ hr; simp [hr, sum_pmf_toReal]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r₂ _ hr
        have hfac (xs : Fin R → α) :
            (prodPMF R ρ xs).toReal * ((bitVal ℝ (g (xs r₁)) - p) * (bitVal ℝ (g (xs r₂)) - p)) =
            ∏ r : Fin R, (ρ (xs r)).toReal *
              (if r = r₁ then bitVal ℝ (g (xs r)) - p
               else if r = r₂ then bitVal ℝ (g (xs r)) - p else 1) := by
          simp only [prodPMF, PMF.ofFintype_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
            ← Finset.mul_prod_erase (Finset.univ.erase r₁) _
              (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r₂⟩)]
          simp only [↓reduceIte, hr]
          have h1 : ∏ r ∈ (Finset.univ.erase r₁).erase r₂,
              (if r = r₁ then bitVal ℝ (g (xs r)) - p
               else if r = r₂ then bitVal ℝ (g (xs r)) - p else 1) = 1 :=
            Finset.prod_eq_one fun r hrm => by
              have h2 := (Finset.mem_erase.mp hrm).1
              have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hrm).2).1
              simp [h1, h2]
          rw [h1, mul_one]
        simp_rw [hfac, ← Fintype.prod_sum (f := fun (r : Fin R) (a : α) =>
          (ρ a).toReal * (if r = r₁ then bitVal ℝ (g a) - p
            else if r = r₂ then bitVal ℝ (g a) - p else 1))]
        exact Finset.prod_eq_zero (Finset.mem_univ r₁) (by simpa [pmfExpect_eq_sum] using hmean0 r₁)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun r₁ _ => hinner r₁, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  -- Apply Markov/Chebyshev inequality.
  have hmarkov : δ ^ 2 * ((prodPMF R ρ).map (fun xs => decide (δ ≤
    |((Finset.univ.filter fun r : Fin R =>
      g (xs r) = true).card : ℝ) - (R : ℝ) * p|)) true).toReal ≤ (R : ℝ) * (p * (1 - p)) := by
    rw [← pmfExpect_bitVal, ← hvar, pmfExpect_eq_sum, pmfExpect_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun xs _ => ?_
    rw [← mul_assoc, mul_comm (δ ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hbad : δ ≤ |((Finset.univ.filter fun r : Fin R => g (xs r) = true).card : ℝ) -
        (R : ℝ) * p|
    · rw [decide_eq_true_iff.mpr hbad, bitVal_true, mul_one]
      have := pow_le_pow_left₀ hδ.le hbad 2
      rwa [sq_abs] at this
    · rw [decide_eq_false_iff_not.mpr hbad, bitVal_false, mul_zero]
      exact sq_nonneg _
  have hquarter : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hδ2 : 0 < 4 * δ ^ 2 := by positivity
  rw [le_div_iff₀ hδ2]
  nlinarith [hmarkov, hquarter]

/-- **Proposition (`main.tex:640`)**: a positive resolution of `BlockwiseQuestion` (`q:blockwise`)
implies `MainConjectureWithAdvice` (arbitrary quantum advice in `QNC0`, hence also Conjecture 1
`MainConjecture`). -/
theorem blockwiseQuestion_implies_mainConjectureWithAdvice (hBQ : BlockwiseQuestion) :
    MainConjectureWithAdvice := by
  intro d p hp m C f A hm hCd hA hAd hAs
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  by_contra hnot
  push Not at hnot
  -- Extract a constant repetition count `R` sufficient to amplify gap `ε₀` above `2 / 3`.
  let ε : ℝ := min ε₀ 1
  have hεpos : 0 < ε := lt_min hε₀ zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεle : ε ≤ ε₀ := min_le_left _ _
  let R : ℕ := ⌈25 / ε ^ 2⌉₊ + 1
  have hRpos : 0 < R := Nat.succ_pos _
  have hRge : 25 / ε ^ 2 ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hRε2 : 25 ≤ (R : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hεpos)).mp hRge
  have hRε : 25 ≤ (R : ℝ) * ε := by nlinarith [hRε2, hε1, hεpos]
  let kBlock : ℕ := R * 2 ^ d
  have hkBlock : 0 < kBlock := Nat.mul_pos hRpos (Nat.two_pow_pos d)
  -- Build a polynomial bound `P` for the amplified `AC0` circuit size as a function of `m' *
  -- kBlock`.
  let D : ℕ := 2 ^ d * (2 ^ d - 1) + 1
  obtain ⟨C₀, degp, hpoly⟩ := polynomiallyBounded_iff_le.mp hp
  let P : ℕ → ℕ := fun u => R * (C₀ * (D * u + 1) ^ degp + 3) + (2 ^ R + 1)
  have hPpoly : PolynomiallyBounded P := by
    rw [polynomiallyBounded_iff_le]
    refine ⟨R * C₀ * (D + 1) ^ degp + 3 * R + 2 ^ R + 1, degp, fun u => ?_⟩
    have hdu : D * u + 1 ≤ (D + 1) * (u + 1) := by nlinarith
    have h1 : R * (C₀ * (D * u + 1) ^ degp) ≤ R * C₀ * (D + 1) ^ degp * (u + 1) ^ degp := by
      calc
        R * (C₀ * (D * u + 1) ^ degp)
          ≤ R * (C₀ * ((D + 1) * (u + 1)) ^ degp) :=
            Nat.mul_le_mul_left R (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left hdu _))
        _ = R * C₀ * (D + 1) ^ degp * (u + 1) ^ degp := by rw [mul_pow]; ring
    have h2 : 3 * R + (2 ^ R + 1) ≤ (3 * R + 2 ^ R + 1) * (u + 1) ^ degp :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by positivity))
    have hsum : P u = R * (C₀ * (D * u + 1) ^ degp) + (3 * R + (2 ^ R + 1)) := by
      dsimp only [P]; ring
    rw [hsum]
    have hdist : (R * C₀ * (D + 1) ^ degp + 3 * R + 2 ^ R + 1) * (u + 1) ^ degp =
        R * C₀ * (D + 1) ^ degp * (u + 1) ^ degp + (3 * R + 2 ^ R + 1) * (u + 1) ^ degp := by ring
    rw [hdist]
    exact Nat.add_le_add h1 h2
  obtain ⟨M₀, hM₀⟩ := hBQ kBlock hkBlock (d + 4) P hPpoly
  -- Pick a large `n` violating the correlation bound.
  obtain ⟨n, hn, hbad⟩ := hnot (max (max 1 (2 ^ d)) (D * M₀))
  rw [Real.dist_eq, sub_zero] at hbad
  have hn1 : 1 ≤ n := (le_max_left 1 (2 ^ d)).trans ((le_max_left _ _).trans hn)
  have hfit : 2 ^ d ≤ n + m n :=
    ((le_max_right 1 (2 ^ d)).trans ((le_max_left _ _).trans hn)).trans (Nat.le_add_right n _)
  have hcorr_ge : ε ≤ |channelParityCorr (f n) (C n).channel| := hεle.trans hbad
  -- Reduce to a referee-free fixed-block nonlocal channel `E` and `AC0` circuit `B`.
  obtain ⟨m', hnm, N, π, hm'1, hm'bound, hwin⟩ :=
    lemma3_to_nonlocal_game hn1 hfit (C n) (hCd n) (f n) hcorr_ge
  have hm'geM₀ : M₀ ≤ m' := by
    have hDM : D * M₀ ≤ n := (le_max_right _ _).trans hn
    have : D * M₀ ≤ D * m' := hDM.trans (by simpa [mul_comm] using hm'bound)
    exact Nat.le_of_mul_le_mul_left this (by dsimp [D]; omega)
  have hNcorr : ε ≤ |channelParityCorr (fun z => f n (z ∘ π.symm)) N.toBoolChannel| := by
    have hneg := channelParityCorr_not (fun z => f n (z ∘ π.symm)) N.toBoolChannel
    rcases hwin with hw | hw
    · rw [parityGameWinProb_eq_expect, parityGameWinProb_eq_of_channel] at hw
      exact (by linarith : ε ≤ channelParityCorr (fun z => f n (z ∘ π.symm)) N.toBoolChannel).trans
        (le_abs_self _)
    · rw [parityGameWinProb_eq_expect, parityGameWinProb_eq_of_channel, hneg] at hw
      exact (by linarith : ε ≤ -channelParityCorr (fun z => f n (z ∘ π.symm)) N.toBoolChannel).trans
        (neg_le_abs _)
  obtain ⟨r, hr, hrcorr⟩ := exists_ref_outcome_abs_corr_ge N (fun z => f n (z ∘ π.symm))
  let E : NonlocalChannel m' (2 ^ d) 0 := N.conditionRef r hr
  let eEmb : Fin (m' * 2 ^ d) ↪ Fin (n + m n) :=
    ⟨fun i => π (Fin.castAdd (n + m n - m' * 2 ^ d) i), fun i j hij =>
      Fin.castAdd_injective _ _ (π.injective hij)⟩
  let aFix : Fin (n + m n) → Bool := fun q => Fin.addCases (fun _ => false) r (π.symm q)
  have hgeq : (fun y : Fin (m' * 2 ^ d) → Bool => f n (Fin.append y r ∘ π.symm)) =
      restrictFun (f n) eEmb aFix := by
    funext y; rw [restrictFun_apply]
    congr 1; funext q; simp only [Function.comp_apply]
    cases hfind : (List.finRange (m' * 2 ^ d)).find? (fun i => eEmb i == q) with
    | some i =>
      have hi : eEmb i = q := by simpa using List.find?_some hfind
      have hi' : π (Fin.castAdd (n + m n - m' * 2 ^ d) i) = q := hi
      rw [← hi', π.symm_apply_apply, Fin.append_left]
    | none =>
      have hnone : ∀ i : Fin (m' * 2 ^ d), eEmb i ≠ q := fun i hi => by
        have := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp [hi] at this
      have hsplit : ∃ j : Fin (n + m n - m' * 2 ^ d),
          π.symm q = Fin.natAdd (m' * 2 ^ d) j := by
        refine Fin.addCases
          (motive := fun w => w = π.symm q → ∃ j : Fin (n + m n - m' * 2 ^ d),
            π.symm q = Fin.natAdd (m' * 2 ^ d) j)
          (fun i hw => absurd (by
            change π (Fin.castAdd (n + m n - m' * 2 ^ d) i) = q
            rw [hw, π.apply_symm_apply]) (hnone i))
          (fun j hw => ⟨j, hw.symm⟩)
          (π.symm q) rfl
      obtain ⟨j, hj⟩ := hsplit
      simp [aFix, hj, Fin.append_right]
  let g₀ : BooleanFunction (m' * 2 ^ d) := restrictFun (f n) eEmb aFix
  let B₀ : Circuit signature (m' * 2 ^ d) 1 := restrictUnboundedCircuit (A n) eEmb aFix
  obtain ⟨hB₀_comp, hB₀_sz, hB₀_d⟩ := restrictUnboundedCircuit_spec (A n) (hA n) eEmb aFix
  let μ : PMF (Fin (m' * 2 ^ d) → Bool) := (uniformEven m' hm'1).bind E.toBoolChannel
  let ν : PMF (Fin (m' * 2 ^ d) → Bool) := (uniformOdd m' hm'1).bind E.toBoolChannel
  have hgap0 : ε ≤ |(μ.map g₀ true).toReal - (ν.map g₀ true).toReal| := by
    have h1 : ε ≤ |channelParityCorr g₀ E.toBoolChannel| := by
      dsimp only [g₀]; rw [← hgeq]; exact hNcorr.trans hrcorr
    have h2 := channelParityCorr_eq_distinguishing_gap hm'1 g₀ E.toBoolChannel
    rw [h2, abs_neg] at h1
    exact h1
  -- Possibly negate `g₀` (adding at most 1 gate and 1 depth) so that `Pr[g(μ)=1] - Pr[g(ν)=1] ≥ ε`.
  have horiented : ∃ (g : BooleanFunction (m' * 2 ^ d)) (B : Circuit signature (m' * 2 ^ d) 1),
      B.Computes interpretation (single g) ∧ B.size ≤ (A n).size + 3 ∧ B.depth ≤ (A n).depth + 2 ∧
      ε ≤ (μ.map g true).toReal - (ν.map g true).toReal := by
    by_cases hsign : (ν.map g₀ true).toReal ≤ (μ.map g₀ true).toReal
    · refine ⟨g₀, B₀, hB₀_comp, by dsimp only [B₀]; omega, by dsimp only [B₀]; omega, ?_⟩
      rwa [abs_of_nonneg (by linarith)] at hgap0
    · obtain ⟨hBc, hBs, hBd⟩ := negateUnboundedCircuit_spec B₀ hB₀_comp
      refine ⟨fun x => !g₀ x, negateUnboundedCircuit B₀, hBc,
        by dsimp only [B₀] at hBs ⊢; omega, by dsimp only [B₀] at hBd ⊢; omega, ?_⟩
      have hneg_prob (ρ : PMF (Fin (m' * 2 ^ d) → Bool)) :
          (ρ.map (fun x => !g₀ x) true).toReal = 1 - (ρ.map g₀ true).toReal := by
        have htot := sum_pmf_toReal (ρ.map g₀)
        rw [Fintype.sum_bool] at htot
        have heq : ρ.map (fun x => !g₀ x) true = ρ.map g₀ false := by
          simp only [PMF.map_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun x _ => by cases g₀ x <;> simp
        rw [heq]; linarith
      rw [hneg_prob μ, hneg_prob ν]
      rw [abs_of_neg (by linarith)] at hgap0
      linarith
  obtain ⟨g, B, hBcomp, hBsz, hBd, hdiff⟩ := horiented
  -- Amplify from `ε` to `> 2 / 3` using `R` interleaved independent copies and a threshold DNF.
  let p₁ : ℝ := (μ.map g true).toReal
  let p₂ : ℝ := (ν.map g true).toReal
  let τ : ℕ := ⌈((p₁ + p₂) / 2) * (R : ℝ)⌉₊
  let eInter := interleaveEquiv m' (2 ^ d) R (Nat.two_pow_pos d) hRpos
  let proj (r : Fin R) (j : Fin (m' * 2 ^ d)) : Fin (m' * kBlock) :=
    ⟨(j.1 / 2 ^ d) * kBlock + r.1 * 2 ^ d + j.1 % 2 ^ d, by
      have hk := Nat.two_pow_pos d
      have hb : j.1 / 2 ^ d < m' := Nat.div_lt_of_lt_mul (Nat.mul_comm m' (2 ^ d) ▸ j.2)
      have hoff : j.1 % 2 ^ d < 2 ^ d := Nat.mod_lt j.1 hk
      have h1 : j.1 / 2 ^ d * kBlock + kBlock ≤ m' * kBlock := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
      have h2 : r.1 * 2 ^ d + 2 ^ d ≤ kBlock := by
        dsimp only [kBlock]; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ r.2
      omega⟩
  let G : BooleanFunction (m' * kBlock) :=
    fun x => decide (τ ≤ (Finset.univ.filter fun r : Fin R => g (x ∘ proj r) = true).card)
  let Gcirc : Circuit signature (m' * kBlock) 1 :=
    (thresholdDNFCircuit R τ).comp (parallelCopiesCircuit B R proj)
  obtain ⟨hPcomp, hPsz, hPd⟩ := parallelCopiesCircuit_spec B hBcomp R proj
  obtain ⟨hTcomp, hTsz, hTd⟩ := thresholdDNFCircuit_spec R τ
  have hGcomp : Gcirc.Computes interpretation (single G) := by
    intro x; rw [Circuit.eval_comp, hPcomp x, hTcomp]; funext o; rfl
  have hGd : Gcirc.depth ≤ d + 4 := by
    have := depth_comp_le (thresholdDNFCircuit R τ) (parallelCopiesCircuit B R proj)
    have hAdn := hAd n
    dsimp only [Gcirc]
    omega
  have hGsz : Gcirc.size ≤ P (m' * kBlock) := by
    have hsz_eq : Gcirc.size = R * B.size + (thresholdDNFCircuit R τ).size := by
      simp [Gcirc, hPsz]
    have hAn : (A n).size ≤ C₀ * (n + 1) ^ degp := (hAs n).trans (hpoly n)
    have hn_le : n ≤ D * (m' * kBlock) := by
      have : 1 ≤ kBlock := hkBlock
      calc
        n ≤ m' * D := hm'bound
        _ = D * m' := mul_comm m' D
        _ ≤ D * (m' * kBlock) := Nat.mul_le_mul_left D (Nat.le_mul_of_pos_right m' hkBlock)
    have hB_le : B.size ≤ C₀ * (D * (m' * kBlock) + 1) ^ degp + 3 :=
      hBsz.trans (Nat.add_le_add_right
        (hAn.trans (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (Nat.add_le_add_right hn_le 1) _)))
        3)
    rw [hsz_eq]
    dsimp only [P]
    exact Nat.add_le_add (Nat.mul_le_mul_left R hB_le) hTsz
  -- Apply `BlockwiseQuestion` to `G`!
  have hBQ_G : approxBlockDegree (blockIndex (m := m') (k := kBlock)) (1 / 3 : ℝ≥0) G ≤ m' - 1 :=
    hM₀ m' hm'geM₀ G Gcirc hGcomp hGd hGsz
  have hfooled : FooledByBlockKIndist (blockIndex (m := m') (k :=
    kBlock)) (m' - 1) (2 / 3 : ℝ) G := by
    have hiff := blockwise_bogdanov_approx_degree_iff
      (blockIndex (m := m') (k := kBlock)) G (m' - 1) (2 / 3 : ℝ≥0)
    have hhalf : (2 / 3 : ℝ≥0) / 2 = (1 / 3 : ℝ≥0) := by ext; norm_num
    rw [hhalf] at hiff
    have := hiff.mpr hBQ_G
    simpa [NNReal.coe_div, NNReal.coe_ofNat] using this
  -- Compare with the Chebyshev-amplified gap between `μᴿ` and `νᴿ`!
  have hB_base : BlockKIndistinguishable (blockIndex (m := m') (k := 2 ^ d)) (m' - 1) μ ν :=
    nonlocal_pushforward_blockKIndistinguishable hm'1 (Nat.two_pow_pos d) E
  let μR := (prodPMF R μ).map eInter
  let νR := (prodPMF R ν).map eInter
  have hindR : BlockKIndistinguishable (blockIndex (m := m') (k := kBlock)) (m' - 1) μR νR :=
    blockKIndistinguishable_interleavedProd (Nat.two_pow_pos d) hRpos hB_base
  have hgap_le : |(μR.map G true).toReal - (νR.map G true).toReal| ≤ 2 / 3 := hfooled μR νR hindR
  -- Show `(μR.map G true).toReal - (νR.map G true).toReal > 2 / 3` via Chebyshev.
  have hcomp_proj (xs : Fin R → Fin (m' * 2 ^ d) → Bool) (r : Fin R) :
      eInter xs ∘ proj r = xs r := by
    funext j
    simp only [Function.comp_apply, eInter, interleaveEquiv, Equiv.trans_apply,
      Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.curry_symm_apply]
    have hoff : j.1 % 2 ^ d < 2 ^ d := Nat.mod_lt j.1 (Nat.two_pow_pos d)
    have hrem_lt : r.1 * 2 ^ d + j.1 % 2 ^ d < kBlock := by
      dsimp only [kBlock]; have : r.1 * 2 ^ d + 2 ^ d ≤ R * 2 ^ d := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ r.2
      omega
    have hdiv : (j.1 / 2 ^ d * kBlock + r.1 * 2 ^ d + j.1 % 2 ^ d) / kBlock = j.1 / 2 ^ d := by
      rw [add_assoc, mul_comm (j.1 / 2 ^ d), Nat.mul_add_div hkBlock,
        Nat.div_eq_of_lt hrem_lt, add_zero]
    have hmod : (j.1 / 2 ^ d * kBlock + r.1 * 2 ^ d + j.1 % 2 ^ d) % kBlock =
        r.1 * 2 ^ d + j.1 % 2 ^ d := by
      rw [add_assoc, mul_comm (j.1 / 2 ^ d), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    refine congr_arg₂ xs ?_ ?_
    · ext
      change ((j.1 / 2 ^ d * kBlock + r.1 * 2 ^ d + j.1 % 2 ^ d) % kBlock) / 2 ^ d = r.1
      rw [hmod, mul_comm r.1 (2 ^ d), Nat.mul_add_div (Nat.two_pow_pos d),
        Nat.div_eq_of_lt hoff, add_zero]
    · ext
      change ((j.1 / 2 ^ d * kBlock + r.1 * 2 ^ d + j.1 % 2 ^ d) / kBlock) * 2 ^ d +
          ((j.1 / 2 ^ d * kBlock + r.1 * 2 ^ d + j.1 % 2 ^ d) % kBlock) % 2 ^ d = j.1
      rw [hdiv, hmod, mul_comm r.1 (2 ^ d), Nat.mul_add_mod, Nat.mod_eq_of_lt hoff, mul_comm,
        Nat.div_add_mod]
  let δ : ℝ := (R : ℝ) * ε / 4
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hcheb_le : (R : ℝ) / (4 * δ ^ 2) ≤ 4 / 25 := by
    have h1 : (R : ℝ) / (4 * δ ^ 2) = 4 / ((R : ℝ) * ε ^ 2) := by
      dsimp only [δ]; field_simp [hεpos.ne', (by positivity : (R : ℝ) ≠ 0)]
    rw [h1]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hRε2
  have hp1_nn : 0 ≤ p₁ := ENNReal.toReal_nonneg
  have hp2_nn : 0 ≤ p₂ := ENNReal.toReal_nonneg
  have hτ_lo : ((p₁ + p₂) / 2) * (R : ℝ) ≤ (τ : ℝ) := Nat.le_ceil _
  have hτ_hi : (τ : ℝ) < ((p₁ + p₂) / 2) * (R : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hRdiff : (R : ℝ) * ε ≤ (R : ℝ) * (p₁ - p₂) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg R)
  have hμ_fail : 1 - (μR.map G true).toReal ≤ 4 / 25 := by
    have hcompl : 1 - (μR.map G true).toReal = (μR.map (fun x => !G x) true).toReal := by
      have htot := sum_pmf_toReal (μR.map G)
      rw [Fintype.sum_bool] at htot
      have heq : μR.map (fun x => !G x) true = μR.map G false := by
        simp only [PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun x _ => by cases G x <;> simp
      rw [heq]; linarith
    rw [hcompl]
    have hmono : (μR.map (fun x => !G x) true).toReal ≤
        ((prodPMF R μ).map (fun xs => decide (δ ≤ |((Finset.univ.filter fun r : Fin R =>
          g (xs r) = true).card : ℝ) - (R : ℝ) * p₁|)) true).toReal := by
      rw [show μR.map (fun x => !G x) = (prodPMF R μ).map (fun xs => !G (eInter xs)) by
        simp [μR, PMF.map_comp, Function.comp_def]]
      rw [← pmfExpect_bitVal, ← pmfExpect_bitVal, pmfExpect_eq_sum, pmfExpect_eq_sum]
      refine Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hfail : (!G (eInter xs)) = true
      · rw [hfail, bitVal_true]
        have hlt : (Finset.univ.filter fun r : Fin R => g (xs r) = true).card < τ := by
          have : G (eInter xs) = false := by cases hG : G (eInter xs) <;> simp_all
          simp only [G, hcomp_proj, decide_eq_false_iff_not, not_le] at this
          exact this
        have hltR : ((Finset.univ.filter fun r : Fin R => g (xs r) = true).card : ℝ) < (τ : ℝ) := by
          exact_mod_cast hlt
        have hdev : δ ≤ |((Finset.univ.filter fun r : Fin R => g (xs r) = true).card : ℝ) -
            (R : ℝ) * p₁| := by
          have hsub : δ ≤ (R : ℝ) * p₁ -
              ((Finset.univ.filter fun r : Fin R => g (xs r) = true).card : ℝ) := by
            dsimp only [δ]; linarith
          exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
        simp [hdev, bitVal]
      · have hf : (!G (eInter xs)) = false := by cases h : !G (eInter xs) <;> simp_all
        rw [hf, bitVal_false]
        have hnn (b : Bool) : (0 : ℝ) ≤ bitVal ℝ b := by cases b <;> norm_num [bitVal]
        exact hnn _
    exact hmono.trans ((chebyshev_prodPMF_count μ g hδpos).trans hcheb_le)
  have hν_fail : (νR.map G true).toReal ≤ 4 / 25 := by
    have hmono : (νR.map G true).toReal ≤
        ((prodPMF R ν).map (fun xs => decide (δ ≤ |((Finset.univ.filter fun r : Fin R =>
          g (xs r) = true).card : ℝ) - (R : ℝ) * p₂|)) true).toReal := by
      rw [show νR.map G = (prodPMF R ν).map (fun xs => G (eInter xs)) by
        simp [νR, PMF.map_comp, Function.comp_def]]
      rw [← pmfExpect_bitVal, ← pmfExpect_bitVal, pmfExpect_eq_sum, pmfExpect_eq_sum]
      refine Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hsucc : G (eInter xs) = true
      · rw [hsucc, bitVal_true]
        have hge : τ ≤ (Finset.univ.filter fun r : Fin R => g (xs r) = true).card := by
          simpa [G, hcomp_proj] using hsucc
        have hgeR : (τ : ℝ) ≤ ((Finset.univ.filter fun r : Fin R => g (xs r) = true).card : ℝ) := by
          exact_mod_cast hge
        have hdev : δ ≤ |((Finset.univ.filter fun r : Fin R => g (xs r) = true).card : ℝ) -
            (R : ℝ) * p₂| := by
          have hsub : δ ≤ ((Finset.univ.filter fun r : Fin R => g (xs r) = true).card : ℝ) -
              (R : ℝ) * p₂ := by dsimp only [δ]; linarith
          exact hsub.trans (le_abs_self _)
        simp [hdev, bitVal]
      · have hf : G (eInter xs) = false := by cases h : G (eInter xs) <;> simp_all
        rw [hf, bitVal_false]
        have hnn (b : Bool) : (0 : ℝ) ≤ bitVal ℝ b := by cases b <;> norm_num [bitVal]
        exact hnn _
    exact hmono.trans ((chebyshev_prodPMF_count ν g hδpos).trans hcheb_le)
  have hgt : 2 / 3 < (μR.map G true).toReal - (νR.map G true).toReal := by linarith
  linarith [le_abs_self ((μR.map G true).toReal - (νR.map G true).toReal)]

/-- Corollary: `BlockwiseQuestion` also implies Conjecture 1 (`MainConjecture`) without advice. -/
theorem blockwiseQuestion_implies_mainConjecture (hBQ : BlockwiseQuestion) : MainConjecture := by
  intro d p hp m C f A hm _ hCd hA hAd hAs
  exact blockwiseQuestion_implies_mainConjectureWithAdvice hBQ d p hp m C f A hm hCd hA hAd hAs

/-! ### Unconditional non-degenerate joint-hypothesis witness for Section 2 -/

/-- Unconditional non-degenerate witness inhabiting Lemma 3 and Theorem 4 on a depth-1 4-qubit
`QNC0` circuit containing a CNOT gate (`n = 4, m = 0, d = 1`) and `f = parity 4` (which attains
correlation `1` when precomposed with the identity, and correlation `0` here). -/
theorem section2_nonvacuity_witness :
    ∃ (C : QNC0Circuit 4 0) (f : BooleanFunction (4 + 0)),
      C.depth = 1 ∧ 1 ≤ (4 : ℕ) ∧ 2 ^ 1 ≤ 4 + 0 ∧
      ∃ (m' : ℕ) (e : Fin (m' * 2 ^ 1) ↪ Fin (4 + 0)) (a : Fin (4 + 0) → Bool),
        1 ≤ m' ∧ 4 ≤ m' * (2 ^ 1 * (2 ^ 1 - 1) + 1) ∧ m' * 2 ^ 1 ≤ 4 + 0 ∧
        m' ≤ approxDegree (1 / 4 : ℝ≥0) (restrictFun f e a) := by
  let g : PlacedGate (4 + 0) :=
    ⟨2, Gate.cnot, ⟨fun i => if i = 0 then (0 : Fin 4) else (1 : Fin 4), by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩⟩
  let L : QuantumLayer (4 + 0) :=
    { gates := [g]
      arity_le_two := fun g' hg' => by simp only [List.mem_singleton] at hg'; subst hg'; rfl
      pairwise_disjoint := List.pairwise_singleton _ _ }
  let C : QNC0Circuit 4 0 :=
    { circuit := [L]
      advice := ket (fun _ : Fin 0 => false)
      norm_advice := norm_ket _ }
  -- Use `f(x) = x_0 ⊕ x_2 ⊕ x_3`, which `CNOT(0 → 1)` maps from `x_0 ⊕ x_2 ⊕ x_3`? Better:
  -- `CNOT(0 → 1)` maps `|x_0, x_1, x_2, x_3⟩ ↦ |x_0, x_0 ⊕ x_1, x_2, x_3⟩`, so
  -- `f(y) = y_1 ⊕ y_2 ⊕ y_3` computes `x_0 ⊕ x_1 ⊕ x_2 ⊕ x_3 = parity 4 x` with correlation `1`!
  let f : BooleanFunction (4 + 0) := fun y => y 1 ^^ (y 2 ^^ y 3)
  have hcorr : (1 : ℝ) ≤ |channelParityCorr f C.channel| := by
    have hval : channelParityCorr f C.channel = 1 := by
      rw [channelParityCorr_eq_expect]
      have hpt (x : Fin 4 → Bool) :
          pmfSignExpect (channelComp f C.channel x) * signVal (parity 4 x) = 1 := by
        let outx : Fin 4 → Bool := fun i => if i = 1 then x 0 ^^ x 1 else x i
        have hout : C.outputState x = ket outx := by
          ext y
          have hinit : QNC0Circuit.initState x C.advice = ket x := by
            ext z; simp [QNC0Circuit.initState_ofLp, C, ket_apply, funext_iff]
          have hstep : C.outputState x = g.eval (ket x) := by
            simp [QNC0Circuit.outputState_eq, LayeredQCircuit.eval_eq,
              LayeredQCircuit.toCircuit_cons, LayeredQCircuit.toCircuit_nil, C, L, hinit]
          rw [hstep]
          have heval : (g.eval (ket x)).ofLp y = (ket outx).ofLp y := by
            rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
            have hiff : (∀ j : Fin 4, (¬ ∃ i : Fin 2, g.wires i = j) → y j = x j) ↔
                y 2 = x 2 ∧ y 3 = x 3 := by
              constructor
              · intro h
                refine ⟨h 2 (by intro ⟨i, hi⟩; fin_cases i <;> exact absurd hi (by decide)),
                  h 3 (by intro ⟨i, hi⟩; fin_cases i <;> exact absurd hi (by decide))⟩
              · rintro ⟨h2, h3⟩ j hj
                fin_cases j
                · exfalso; exact hj ⟨0, rfl⟩
                · exfalso; exact hj ⟨1, rfl⟩
                · exact h2
                · exact h3
            by_cases h23 : y 2 = x 2 ∧ y 3 = x 3
            · rw [ite_eq_left (hiff.mpr h23)]
              have hcnot : (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ g.wires)
                  (x ∘ g.wires) = if y 0 = x 0 ∧ y 1 = (x 0 ^^ x 1) then 1 else 0 := by
                rw [Gate.cnot_apply]
                refine if_congr ?_ rfl rfl
                constructor
                · intro h
                  have h0 : y 0 = x 0 := congrFun h 0
                  have h1 : y 1 = (x 1 ^^ x 0) := congrFun h 1
                  exact ⟨h0, by rw [h1, Bool.xor_comm]⟩
                · rintro ⟨h0, h1⟩
                  funext i; fin_cases i
                  · exact h0
                  · change y 1 = (x 1 ^^ x 0); rw [h1, Bool.xor_comm]
              rw [hcnot]
              refine if_congr ?_ rfl rfl
              constructor
              · rintro ⟨h0, h1⟩; funext j; fin_cases j <;> simp [outx, h0, h1, h23.1, h23.2]
              · intro hy; refine ⟨by simpa [outx] using congrFun hy 0,
                  by simpa [outx] using congrFun hy 1⟩
            · rw [ite_eq_right (mt hiff.mp h23)]
              have hne : y ≠ outx := fun h => h23 ⟨by simpa [outx] using congrFun h 2,
                by simpa [outx] using congrFun h 3⟩
              rw [ite_eq_right hne]
          exact heval
        have hch : C.channel x = PMF.pure outx := by
          ext y
          rw [QNC0Circuit.channel_eq_measure, Cslib.Quantum.measure_apply, hout, ket_apply,
            PMF.pure_apply]
          by_cases h : y = outx <;> simp [h]
        have hfout : f outx = parity 4 x := by
          have hcard : (Finset.univ.filter fun i : Fin 4 => x i = true).card =
              (if x 0 then 1 else 0) + (if x 1 then 1 else 0) +
              (if x 2 then 1 else 0) + (if x 3 then 1 else 0) := by
            rw [Finset.card_filter, Fin.sum_univ_four]
          rw [parity, parityOn, hcard]
          dsimp only [f, outx]
          cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide
        have hmap_pure : (PMF.pure outx).map f = PMF.pure (f outx) := by
          ext b; simp [PMF.pure_apply]
        rw [channelComp_eq_map, hch, hmap_pure, hfout, pmfSignExpect_eq_expect, pmfExpect_eq_sum,
          Fintype.sum_bool]
        cases parity 4 x <;> simp [PMF.pure_apply, signVal]
      simp_rw [hpt]
      simp
    rw [hval, abs_one]
  obtain ⟨m', e, a, hm'1, hm'b, hnm, hdeg, _⟩ :=
    thm_approx_deg (d := 1) (by decide) (by decide) C le_rfl f hcorr (δ := (1 / 4 : ℝ≥0))
      (by norm_num)
  exact ⟨C, f, rfl, by decide, by decide, m', e, a, hm'1, hm'b, hnm, hdeg⟩

end Papers.arxiv_2311_13679
