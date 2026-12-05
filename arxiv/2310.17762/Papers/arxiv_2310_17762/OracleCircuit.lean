module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import Papers.arxiv_2310_17762.Defs
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Tactic.EncLen

/-!
# Polynomial-Time Oracle Evaluation of Oracle Circuits

Establishes polynomial-time serialization projections for `CircuitInst` and
`OracleCircuitInst`, and proves that evaluating an arbitrary `A`-oracle circuit code
(`evalOracleOutputs A`) is computable in polynomial time with oracle `A`
(`computableInPolyTimeWithOracle_evalOracleOutputs`). This enables all GGM-tree,
`Histree`, selector, and stretch-increase constructions to work uniformly across every
relativized world `A`.

## Main definitions

* `evalOracleOutputs`: evaluates all listed output wires of an `OracleCircuitCode` under
  `oracleInterpretation A`.
* `evalOracleInst`: evaluates an `OracleCircuitInst` on a padded/truncated input bit list.

## Main results

* `computableInPolyTime_listRange`: `List.range` in unary is polynomial-time.
* `evalOracleOutputs_code`, `evalOracleOutputs_mapOp_toOracle`, `evalOracleInst_ofFn`:
  semantic agreement with typed circuit evaluation.
* `computableInPolyTime_toOracleInst`: embedding a plain circuit into the oracle basis is
  polynomial-time.
* `computableInPolyTimeWithOracle_evalOracleOutputs`,
  `computableInPolyTimeWithOracle_evalOracleInst`: evaluating runtime oracle circuit codes
  and instances runs in polynomial time relative to `A`.
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM

/-! ### Reusable `List.range` PolyTime Helper -/

/-- `List.range` on a unary natural number is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_listRange :
    ComputableInPolyTime List.range encUnary (encList encUnary) := by
  have hrep : ComputableInPolyTime (fun q : ℕ => List.replicate q false)
      encUnary (encList encBool) :=
    ComputableInPolyTime.replicate ComputableInPolyTime.id'
      (ComputableInPolyTime.const false)
  have hzip : ComputableInPolyTime (fun q : ℕ => (List.replicate q false).zipIdx)
      encUnary (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp hrep
  have hmap : ComputableInPolyTime
      (fun q : ℕ => ((List.replicate q false).zipIdx).map Prod.snd)
      encUnary (encList encUnary) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.snd encBool encUnary)).comp hzip
  have heq : (fun q : ℕ => ((List.replicate q false).zipIdx).map Prod.snd) = List.range := by
    funext q
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp
  rwa [heq] at hmap

/-! ### Sum View of `OracleOp` and Projections on Circuit Instances -/

/-- Convert `OracleOp` to `Op ⊕ ℕ` matching `encOracleOp`. -/
@[expose] def oracleOpToSum : OracleOp → Op ⊕ ℕ
  | .base op => .inl op
  | .query q => .inr q

/-- Inverse conversion `Op ⊕ ℕ → OracleOp`. -/
@[expose] def sumToOracleOp : Op ⊕ ℕ → OracleOp
  | .inl op => .base op
  | .inr q => .query q

/-- Converting `OracleOp` to `Op ⊕ ℕ` preserves the encoded word. -/
theorem computableInPolyTime_oracleOpToSum :
    ComputableInPolyTime oracleOpToSum encOracleOp (encSum encOp encUnary) :=
  ComputableInPolyTime.of_eq fun op => by cases op <;> rfl

/-- Converting `Op ⊕ ℕ` to `OracleOp` preserves the encoded word. -/
theorem computableInPolyTime_sumToOracleOp :
    ComputableInPolyTime sumToOracleOp (encSum encOp encUnary) encOracleOp :=
  ComputableInPolyTime.of_eq fun s => by cases s <;> rfl

/-- Projecting a plain `CircuitInst` to its `(arityPair, code)` preserves the encoded word. -/
theorem computableInPolyTime_circuitInst_parts :
    ComputableInPolyTime (fun c : CircuitInst => (c.1, c.2.code))
      encCircuitInst (encPair (encPair encUnary encUnary) encCode) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Projecting an `OracleCircuitInst` to its `(arityPair, code)` preserves the encoded
word. -/
theorem computableInPolyTime_oracleCircuitInst_parts :
    ComputableInPolyTime (fun c : OracleCircuitInst => (c.1, c.2.code))
      encOracleCircuitInst (encPair (encPair encUnary encUnary) encOracleCode) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Translating a raw De Morgan circuit code to an oracle circuit code by tagging each
gate with `OracleOp.base`. -/
@[expose] def codeToOracleCode (code : CircuitCode) : OracleCircuitCode :=
  (code.1.map fun g => (.base g.1, g.2), code.2)

private theorem program_code_mapOp_toOracle {n g : ℕ} (p : Program signature n g) :
    (p.mapOp toOracle).code = p.code.map fun l => (.base l.1, l.2) := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    rw [Program.mapOp_gate, Program.code_gate, Program.code_gate, List.map_append,
      List.map_singleton, ih]
    rfl

/-- `codeToOracleCode` agrees with `Circuit.mapOp toOracle` on typed circuits. -/
theorem code_mapOp_toOracle {n m : ℕ} (c : Circuit signature n m) :
    (c.mapOp toOracle).code = codeToOracleCode c.code := by
  refine Prod.ext ?_ rfl
  simpa [Circuit.code, codeToOracleCode] using program_code_mapOp_toOracle c.program

/-- `codeToOracleCode` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_codeToOracleCode :
    ComputableInPolyTime codeToOracleCode encCode encOracleCode := by
  have hgate : ComputableInPolyTime
      (fun g : Op × List ℕ => ((OracleOp.base g.1 : OracleOp), g.2))
      encGate encOracleGate := by
    have hop : ComputableInPolyTime (fun g : Op × List ℕ => OracleOp.base g.1)
        encGate encOracleOp := by
      have h1 :=
        (ComputableInPolyTime.sumInl encOp encUnary).comp
          (ComputableInPolyTime.fst encOp (encList encNat))
      simpa only [Function.comp_def, sumToOracleOp] using
        computableInPolyTime_sumToOracleOp.comp h1
    exact hop.prod (ComputableInPolyTime.snd encOp (encList encNat))
  exact (ComputableInPolyTime.map hgate).comp
      (ComputableInPolyTime.fst (encList encGate) (encList encNat))
    |>.prod (ComputableInPolyTime.snd (encList encGate) (encList encNat))

/-- Embedding a plain `CircuitInst` into `OracleCircuitInst` is computable in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_toOracleInst :
    ComputableInPolyTime CircuitInst.toOracleInst encCircuitInst encOracleCircuitInst := by
  have hbuild : ComputableInPolyTime
      (fun c : CircuitInst => (c.1, codeToOracleCode c.2.code))
      encCircuitInst (encPair (encPair encUnary encUnary) encOracleCode) := by
    have hparts := computableInPolyTime_circuitInst_parts
    exact hparts.fst'.prod (computableInPolyTime_codeToOracleCode.comp hparts.snd')
  have hwrap : ComputableInPolyTime
      (fun c : CircuitInst => encOracleCircuitInst c.toOracleInst)
      encCircuitInst encBits := by
    have heq : (fun c : CircuitInst => encOracleCircuitInst c.toOracleInst) =
        fun c => encPair (encPair encUnary encUnary) encOracleCode
          (c.1, codeToOracleCode c.2.code) := by
      funext c
      rw [encOracleCircuitInst_toOracleInst, code_mapOp_toOracle]
    rw [heq]
    exact hbuild.encoding_comp
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hwrap
  exact ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩

/-! ### Oracle Circuit Evaluation -/

/-- Evaluate all output wires listed in `code.2` after running the oracle gate list
`code.1` on input bit list `u` against oracle `A`. -/
noncomputable def evalOracleOutputs (A : Language Bool) (code : OracleCircuitCode)
    (u : List Bool) : List Bool :=
  evalOutputs (oracleInterpretation A) false code u

/-- On the code of a typed oracle circuit, `evalOracleOutputs A` produces the list of
output bits. -/
theorem evalOracleOutputs_code (A : Language Bool) {n m : ℕ}
    (c : Circuit oracleSignature n m) (x : Fin n → Bool) :
    evalOracleOutputs A c.code (List.ofFn x) = List.ofFn (c.eval (oracleInterpretation A) x) :=
  c.evalOutputs_code (oracleInterpretation A) false x

/-- The output length of `evalOracleOutputs A code u` is `code.2.length`. -/
@[simp] theorem length_evalOracleOutputs (A : Language Bool) (code : OracleCircuitCode)
    (u : List Bool) : (evalOracleOutputs A code u).length = code.2.length := by
  simp [evalOracleOutputs, evalOutputs]

/-- Evaluating a translated plain De Morgan code via `evalOracleOutputs A` agrees with
`evalCircuitOutputs` for every oracle `A`. -/
theorem evalOracleOutputs_codeToOracleCode (A : Language Bool) (code : CircuitCode)
    (u : List Bool) :
    evalOracleOutputs A (codeToOracleCode code) u = evalCircuitOutputs code u := by
  have hcode : evalCode (oracleInterpretation A) false u
      (code.1.map fun g => (.base g.1, g.2)) = evalCode interpretation false u code.1 := by
    induction code.1 using List.reverseRecOn with
    | nil => rfl
    | append_singleton gs g ih =>
      rw [List.map_append, List.map_singleton, evalCode_append_singleton,
        evalCode_append_singleton, ih]
      rfl
  simp only [evalOracleOutputs, evalCircuitOutputs, evalOutputs, codeToOracleCode, hcode]

/-- Evaluating an embedded De Morgan circuit via `evalOracleOutputs A` agrees with
`evalCircuitOutputs`. -/
theorem evalOracleOutputs_mapOp_toOracle (A : Language Bool) {n m : ℕ}
    (c : Circuit signature n m) (u : List Bool) :
    evalOracleOutputs A (c.mapOp toOracle).code u = evalCircuitOutputs c.code u := by
  rw [code_mapOp_toOracle, evalOracleOutputs_codeToOracleCode]

/-- Evaluate an `OracleCircuitInst` on an arbitrary bit list `x` by padding with `false`
or truncating to `c.1.1` bits. -/
noncomputable def evalOracleInst (A : Language Bool) (c : OracleCircuitInst)
    (x : List Bool) : List Bool :=
  evalOracleOutputs A c.2.code ((x ++ List.replicate c.1.1 false).take c.1.1)

/-- On an input `List.ofFn x` of the declared arity, `evalOracleInst` computes the typed
circuit evaluation. -/
theorem evalOracleInst_ofFn (A : Language Bool) (c : OracleCircuitInst)
    (x : Fin c.1.1 → Bool) :
    evalOracleInst A c (List.ofFn x) = List.ofFn (c.2.eval (oracleInterpretation A) x) := by
  rw [evalOracleInst, List.take_left' (by simp), evalOracleOutputs_code]

/-- The output length of `evalOracleInst A c x` equals `c.1.2`. -/
@[simp] theorem length_evalOracleInst (A : Language Bool) (c : OracleCircuitInst)
    (x : List Bool) : (evalOracleInst A c x).length = c.1.2 := by
  simp [evalOracleInst, Circuit.code]

/-! ### Polynomial-Time Oracle Program for `evalOracleOutputs` -/

/-- One-gate oracle program: evaluates a base De Morgan gate locally or queries the oracle
on the `q` wire values for a `.query q` gate. -/
private def evalOracleGateProg (vals : List Bool) (g : OracleOp × List ℕ) :
    WordQueryComp Unit Bool :=
  match g.1 with
  | .base op => pure (interpretation op fun a => g.2[a.val]?.elim false (vals.getD · false))
  | .query q =>
    queryBit ((List.range q).map fun i => g.2[i]?.elim false (vals.getD · false))

/-- Evaluating `evalOracleGateProg` against `languageOracle A` agrees with
`oracleInterpretation A`. -/
private theorem interpret_evalOracleGateProg (A : Language Bool) (vals : List Bool)
    (g : OracleOp × List ℕ) :
    OracleComp.interpret (m := Id) (languageOracle A) (evalOracleGateProg vals g) =
      oracleInterpretation A g.1 (fun a => g.2[a.val]?.elim false (vals.getD · false)) := by
  rcases g with ⟨op, args⟩
  cases op with
  | base b => rfl
  | query q =>
    dsimp only [evalOracleGateProg]
    rw [interpret_queryBit (A : Set (List Bool))]
    simp only [oracleInterpretation_query]
    have hlist :
        ((List.range q).map fun i => args[i]?.elim false (vals.getD · false)) =
          List.ofFn (fun a : Fin q => args[a.val]?.elim false (vals.getD · false)) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp
    rw [hlist]
    rfl

/-- One step of evaluating a list of oracle gates: evaluate gate `st.1` and append its
output bit to `st.2`. -/
private def evalOracleCodeStepProg (gates : List (OracleOp × List ℕ))
    (st : ℕ × List Bool) : WordQueryComp Unit (ℕ × List Bool) :=
  match gates[st.1]? with
  | none => pure st
  | some g => (fun b => (st.1 + 1, st.2 ++ [b])) <$> evalOracleGateProg st.2 g

/-- Full gate-list oracle evaluation program. -/
private def evalOracleCodeProg (u : List Bool) (gates : List (OracleOp × List ℕ)) :
    WordQueryComp Unit (List Bool) :=
  Prod.snd <$> OracleComp.iterate gates.length (evalOracleCodeStepProg gates) (0, u)

/-- Correctness of `OracleComp.iterate` for `evalOracleCodeStepProg` on prefixes. -/
private theorem interpret_iterate_evalOracleCodeStepProg (A : Language Bool)
    (u : List Bool) (gates : List (OracleOp × List ℕ)) :
    ∀ k ≤ gates.length,
      OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate k (evalOracleCodeStepProg gates) (0, u)) =
        (k, evalCode (oracleInterpretation A) false u (gates.take k)) := by
  intro k hk
  induction k with
  | zero =>
    rw [OracleComp.iterate_zero, OracleComp.interpret_pure]
    rfl
  | succ k ih =>
    rw [OracleComp.iterate_succ, OracleComp.interpret_bind, ih (Nat.le_of_succ_le hk)]
    change OracleComp.interpret (m := Id) (languageOracle A)
      (evalOracleCodeStepProg gates
        (k, evalCode (oracleInterpretation A) false u (gates.take k))) = _
    simp only [evalOracleCodeStepProg, List.getElem?_eq_getElem hk, OracleComp.interpret_map,
      interpret_evalOracleGateProg]
    rw [List.take_succ_eq_append_getElem hk, evalCode_append_singleton]
    rfl

/-- `evalOracleCodeProg` computes `evalCode (oracleInterpretation A) false u gates`. -/
private theorem interpret_evalOracleCodeProg (A : Language Bool) (u : List Bool)
    (gates : List (OracleOp × List ℕ)) :
    OracleComp.interpret (m := Id) (languageOracle A) (evalOracleCodeProg u gates) =
      evalCode (oracleInterpretation A) false u gates := by
  rw [evalOracleCodeProg, OracleComp.interpret_map,
    interpret_iterate_evalOracleCodeStepProg A u gates gates.length le_rfl, List.take_length]
  rfl

/-- Strict oracle PPT certificate for a single oracle gate evaluation. -/
private theorem isOraclePPTOn_evalOracleGateProg :
    IsOraclePPTOn (encPair (encList encBool) encOracleGate) encBool
      (fun p => OracleComp.interpret ProbOracleComp.query (evalOracleGateProg p.1 p.2)) := by
  let encP := encPair (encList encBool) encOracleGate
  have hsum : ComputableInPolyTime (fun p : List Bool × (OracleOp × List ℕ) =>
      oracleOpToSum p.2.1) encP (encSum encOp encUnary) :=
    computableInPolyTime_oracleOpToSum.comp
      (ComputableInPolyTime.snd (encList encBool) encOracleGate).fst'
  have hisLeft : ComputableInPolyTime (fun p : List Bool × (OracleOp × List ℕ) =>
      (oracleOpToSum p.2.1).isLeft) encP encBool := by
    have hopt := ComputableInPolyTime.optionIsSome (ComputableInPolyTime.sumGetLeft? hsum)
    refine hopt.of_enc_eq fun p => ?_
    cases p.2.1 <;> rfl
  -- Local De Morgan gate branch
  have hbaseFn : ComputableInPolyTime (fun p : List Bool × (OracleOp × List ℕ) =>
      let op := (oracleOpToSum p.2.1).getLeft?.getD (Op.const false)
      interpretation op fun a => p.2.2[a.val]?.elim false (p.1.getD · false)) encP encBool := by
    have hop : ComputableInPolyTime
        (fun p : List Bool × (OracleOp × List ℕ) =>
          (oracleOpToSum p.2.1).getLeft?.getD (Op.const false)) encP encOp :=
      ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.sumGetLeft? hsum)
        (ComputableInPolyTime.const (Op.const false))
    have harg (i : ℕ) : ComputableInPolyTime (fun p : List Bool × (OracleOp × List ℕ) =>
        p.2.2[i]?.elim false (p.1.getD · false)) encP encBool :=
      ComputableInPolyTime.optionElimWithInput
        (ComputableInPolyTime.getElem? (ComputableInPolyTime.snd _ _).snd'
          (ComputableInPolyTime.const i))
        (ComputableInPolyTime.const false)
        (ComputableInPolyTime.listGetD_binary false (ComputableInPolyTime.fst _ _).fst'
          (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.finite_cases (tagEncoding := encOp)
      (branch := fun op (p : List Bool × (OracleOp × List ℕ)) =>
        interpretation op fun a => p.2.2[a.val]?.elim false (p.1.getD · false))
      hop fun op => (ComputableInPolyTime.of_finite (encIn := encPi encBool)
        (encOut := encBool) (interpretation op)).comp
        (ComputableInPolyTime.pi fun a => harg a.val)
  -- Oracle query branch
  have hq : ComputableInPolyTime (fun p : List Bool × (OracleOp × List ℕ) =>
      (oracleOpToSum p.2.1).getRight?.getD 0) encP encUnary :=
    ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.sumGetRight? hsum)
      (ComputableInPolyTime.const 0)
  have hreq : ComputableInPolyTime (fun p : List Bool × (OracleOp × List ℕ) =>
      (List.range ((oracleOpToSum p.2.1).getRight?.getD 0)).map
        fun i => p.2.2[i]?.elim false (p.1.getD · false)) encP encBits := by
    have hlist : ComputableInPolyTime (fun p : List Bool × (OracleOp × List ℕ) =>
        (List.range ((oracleOpToSum p.2.1).getRight?.getD 0)).map
          fun i => p.2.2[i]?.elim false (p.1.getD · false)) encP (encList encBool) := by
      have hbody : ComputableInPolyTime
          (fun pi : (List Bool × (OracleOp × List ℕ)) × ℕ =>
            pi.1.2.2[pi.2]?.elim false (pi.1.1.getD · false))
          (encPair encP encUnary) encBool :=
        ComputableInPolyTime.optionElimWithInput
          (ComputableInPolyTime.getElem? (ComputableInPolyTime.fst encP encUnary).snd'.snd'
            (ComputableInPolyTime.snd encP encUnary))
          (ComputableInPolyTime.const false)
          (ComputableInPolyTime.listGetD_binary false (ComputableInPolyTime.fst _ _).fst'.fst'
            (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.mapWithInput (computableInPolyTime_listRange.comp hq) hbody
    exact ComputableInPolyTime.listToBits.comp hlist
  have hcond := IsOraclePPTOn.cond hisLeft
    (hbaseFn.isOraclePPTOn (Operation := Unit))
    (isOraclePPTOn_queryBit hreq)
  refine Eq.mp ?_ hcond
  congr 1
  funext ⟨vals, op, args⟩
  cases op <;> simp [evalOracleGateProg, oracleOpToSum]

/-- Strict oracle PPT certificate for one step of `evalOracleCodeStepProg`. -/
private theorem isOraclePPTOn_evalOracleCodeStepProg :
    IsOraclePPTOn
      (encPair (encList encOracleGate) (encPair encUnary (encList encBool)))
      (encPair encUnary (encList encBool))
      (fun p => OracleComp.interpret ProbOracleComp.query
        (evalOracleCodeStepProg p.1 p.2)) := by
  let encSt := encPair encUnary (encList encBool)
  let encIn := encPair (encList encOracleGate) encSt
  have hget : ComputableInPolyTime
      (fun p : List (OracleOp × List ℕ) × (ℕ × List Bool) => p.1[p.2.1]?)
      encIn (encOption encOracleGate) :=
    ComputableInPolyTime.getElem? (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _).fst'
  have hisSome : ComputableInPolyTime
      (fun p : List (OracleOp × List ℕ) × (ℕ × List Bool) => (p.1[p.2.1]?).isSome)
      encIn encBool :=
    ComputableInPolyTime.optionIsSome hget
  let defaultGate : OracleOp × List ℕ := (.base (.const false), [])
  have hgate : ComputableInPolyTime
      (fun p : List (OracleOp × List ℕ) × (ℕ × List Bool) => p.1[p.2.1]?.getD defaultGate)
      encIn encOracleGate :=
    ComputableInPolyTime.optionGetDWithInput hget (ComputableInPolyTime.const defaultGate)
  have hstepYes : IsOraclePPTOn encIn encSt
      (fun p => OracleComp.interpret ProbOracleComp.query
        ((fun b => (p.2.1 + 1, p.2.2 ++ [b])) <$>
          evalOracleGateProg p.2.2 (p.1[p.2.1]?.getD defaultGate))) := by
    have heval := isOraclePPTOn_evalOracleGateProg.preprocess
      ((ComputableInPolyTime.snd _ _).snd'.prod hgate)
    have hpost : ComputableInPolyTime
        (fun pb : (List (OracleOp × List ℕ) × (ℕ × List Bool)) × Bool =>
          (pb.1.2.1 + 1, pb.1.2.2 ++ [pb.2]))
        (encPair encIn encBool) encSt := by
      have hi : ComputableInPolyTime
          (fun pb : (List (OracleOp × List ℕ) × (ℕ × List Bool)) × Bool => pb.1.2.1 + 1)
          (encPair encIn encBool) encUnary := by
        have h1 := (ComputableInPolyTime.fst encIn encBool).snd'.fst'
        fun_prop
      have hvs : ComputableInPolyTime
          (fun pb : (List (OracleOp × List ℕ) × (ℕ × List Bool)) × Bool =>
            pb.1.2.2 ++ [pb.2])
          (encPair encIn encBool) (encList encBool) :=
        ComputableInPolyTime.listAppend' (ComputableInPolyTime.fst encIn encBool).snd'.snd'
          (ComputableInPolyTime.cons' (ComputableInPolyTime.snd encIn encBool)
            (ComputableInPolyTime.const []))
      exact hi.prod hvs
    simpa only [OracleComp.interpret_map] using
      heval.map_with (f := fun p b => (p.2.1 + 1, p.2.2 ++ [b])) hpost
  have hstepNo : IsOraclePPTOn encIn encSt
      (fun p => OracleComp.interpret ProbOracleComp.query (pure p.2)) :=
    (ComputableInPolyTime.snd (encList encOracleGate) encSt).isOraclePPTOn (Operation := Unit)
  have hcond := IsOraclePPTOn.cond hisSome hstepYes hstepNo
  refine Eq.mp ?_ hcond
  congr 1
  funext ⟨gates, i, vals⟩
  cases h : gates[i]? <;> simp [evalOracleCodeStepProg, h]

/-- Strict oracle PPT certificate for `evalOracleCodeProg`. -/
private theorem isOraclePPTOn_evalOracleCodeProg :
    IsOraclePPTOn (encPair encBits (encList encOracleGate)) (encList encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (evalOracleCodeProg p.1 p.2)) := by
  let encIn := encPair encBits (encList encOracleGate)
  let encSt := encPair encUnary (encList encBool)
  have hcount : ComputableInPolyTime
      (fun p : List Bool × List (OracleOp × List ℕ) => p.2.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encOracleGate).comp
      (ComputableInPolyTime.snd encBits (encList encOracleGate))
  have hinit : ComputableInPolyTime
      (fun p : List Bool × List (OracleOp × List ℕ) => (0, p.1)) encIn encSt :=
    (ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.bitsToList.comp
        (ComputableInPolyTime.fst encBits (encList encOracleGate)))
  let stepFn : (List Bool × List (OracleOp × List ℕ)) → (ℕ × List Bool) →
      WordOracleComp Unit (ℕ × List Bool) :=
    fun a st => OracleComp.interpret ProbOracleComp.query (evalOracleCodeStepProg a.2 st)
  have hstep : IsOraclePPTOn (encPair encIn encSt) encSt (fun pair => stepFn pair.1 pair.2) :=
    isOraclePPTOn_evalOracleCodeStepProg.preprocess
      ((ComputableInPolyTime.fst encIn encSt).snd'.prod (ComputableInPolyTime.snd encIn encSt))
  have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth (step := stepFn) hcount hinit hstep
    (growth := fun _ => 5) (.const 5) (fun a st next hnext => by
      dsimp only [stepFn, evalOracleCodeStepProg] at hnext
      cases h : a.2[st.1]? with
      | none =>
        rw [h, OracleComp.interpret_pure] at hnext
        have heq := OracleComp.eq_of_mem_supportWith_pure hnext
        subst heq
        omega
      | some g =>
        rw [h, OracleComp.interpret_map] at hnext
        obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        enc_len [encSt, encList_append, encList_cons, encList_nil])
  have hres := hiter.map (ComputableInPolyTime.snd encUnary (encList encBool))
  refine Eq.mp ?_ hres
  congr 1
  funext ⟨u, gates⟩
  simp only [evalOracleCodeProg, stepFn, OracleComp.interpret_map, OracleComp.interpret_iterate]

/-- Evaluating all listed outputs of a runtime `OracleCircuitCode` is computable in
polynomial time relative to the oracle `A`. -/
theorem computableInPolyTimeWithOracle_evalOracleOutputs (A : Language Bool) {α : Type}
    {encIn : α ↪ List Bool} {code : α → OracleCircuitCode} {u : α → List Bool}
    (hcode : ComputableInPolyTime code encIn encOracleCode)
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTimeWithOracle A (fun a => evalOracleOutputs A (code a) (u a))
      encIn encBits := by
  have htrace : ComputableInPolyTimeWithOracle A
      (fun a => evalCode (oracleInterpretation A) false (u a) (code a).1)
      encIn (encList encBool) := by
    refine ⟨fun a => evalOracleCodeProg (u a) (code a).1,
      isOraclePPTOn_evalOracleCodeProg.preprocess (hu.prod hcode.fst'),
      fun a => interpret_evalOracleCodeProg A (u a) (code a).1⟩
  have hpost : ComputableInPolyTime
      (fun p : α × List Bool => (code p.1).2.map fun o => p.2.getD o false)
      (encPair encIn (encList encBool)) encBits := by
    have houts : ComputableInPolyTime (fun p : α × List Bool => (code p.1).2)
        (encPair encIn (encList encBool)) (encList encNat) :=
      hcode.snd'.comp (ComputableInPolyTime.fst encIn (encList encBool))
    have hmap : ComputableInPolyTime
        (fun p : α × List Bool => (code p.1).2.map fun o => p.2.getD o false)
        (encPair encIn (encList encBool)) (encList encBool) :=
      ComputableInPolyTime.mapWithInput houts
        (ComputableInPolyTime.listGetD_binary false
          (ComputableInPolyTime.fst _ _).snd' (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.listToBits.comp hmap
  simpa only [evalOracleOutputs, evalOutputs] using
    htrace.map_with (g := fun a vals => (code a).2.map fun o => vals.getD o false) hpost

/-- Compositional version of `computableInPolyTimeWithOracle_evalOracleOutputs` when the
code and input are themselves computed by `A`-oracle polynomial-time algorithms. -/
theorem computableInPolyTimeWithOracle_evalOracleOutputs' (A : Language Bool) {α : Type}
    {encIn : α ↪ List Bool} {code : α → OracleCircuitCode} {u : α → List Bool}
    (hcode : ComputableInPolyTimeWithOracle A code encIn encOracleCode)
    (hu : ComputableInPolyTimeWithOracle A u encIn encBits) :
    ComputableInPolyTimeWithOracle A (fun a => evalOracleOutputs A (code a) (u a))
      encIn encBits := by
  have hbase := computableInPolyTimeWithOracle_evalOracleOutputs A
    (encIn := encPair encOracleCode encBits)
    (code := Prod.fst) (u := Prod.snd)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  exact hbase.comp (hcode.prod hu)

/-- Evaluating an `OracleCircuitInst` on a bit list computed in polynomial time with
oracle `A` is computable in polynomial time with oracle `A`. -/
theorem computableInPolyTimeWithOracle_evalOracleInst (A : Language Bool) {α : Type}
    {encIn : α ↪ List Bool} {c : α → OracleCircuitInst} {x : α → List Bool}
    (hc : ComputableInPolyTimeWithOracle A c encIn encOracleCircuitInst)
    (hx : ComputableInPolyTimeWithOracle A x encIn encBits) :
    ComputableInPolyTimeWithOracle A (fun a => evalOracleInst A (c a) (x a))
      encIn encBits := by
  have hparts := hc.map computableInPolyTime_oracleCircuitInst_parts
  have hn := hparts.map ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcode := hparts.map (ComputableInPolyTime.snd _ _)
  have hpad : ComputableInPolyTimeWithOracle A
      (fun a => ((x a ++ List.replicate (c a).1.1 false).take (c a).1.1))
      encIn encBits := by
    have hp := hx.prod hn
    exact hp.map (ComputableInPolyTime.bitsTakeWithInput
      ((ComputableInPolyTime.fst encBits encUnary).bitsAppend
        ((ComputableInPolyTime.bitsReplicate false).comp
          (ComputableInPolyTime.snd encBits encUnary)))
      (ComputableInPolyTime.snd encBits encUnary))
  exact computableInPolyTimeWithOracle_evalOracleOutputs' A hcode hpad

end Papers.arxiv_2310_17762
