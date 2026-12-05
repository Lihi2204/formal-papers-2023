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

public import Papers.arxiv_2310_17762.PostProcess
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Korten Stretch Increase and General Single-Valued `FS_2P` Algorithm for `Avoid`

Formalizes `Lemma lem:stretch_increase` (`[Korten, Lemma 3]`, `ECCC_4_4_2024.tex:684-690`),
`Corollary cor:main` (`ECCC_4_4_2024.tex:704-706`), and `Theorem 1`
(`ECCC_4_4_2024.tex:77-79`) of Zeyong Li, *Symmetric Exponential Time Requires
Near-Maximum Circuit Size: Simplified, Truly Uniform* (`arXiv:2310.17762`), both
unrelativized and relative to any oracle `A`, under standard Lean axioms.

## Main definitions

* `stretchStepCircuit`, `stretchIterCircuit`, `stretchEval`: Korten's sequential stretch
  iteration taking `C : {0,1}^n → {0,1}^{n+1}` to `D : {0,1}^n → {0,1}^{2n}`.
* `stretchCircuitOracle`: polynomial-time circuit-stretching algorithm.
* `avoidPrefixLang`: the `NP^A` prefix-preimage language on `(OracleCircuitInst, target, pref)`.
* `kortenInvert`: the `FP^{NP^A}` backward-inversion algorithm from `y ∉ Im(D)` to
  `z ∉ Im(C)`.
* `truncateToSuccOracle`: polynomial-time truncation of an expanding circuit `n → m`
  (`n < m`) to `n → n + 1`.

## Main results

* `korten_stretch_increase_oracle`, `korten_stretch_increase`: `Lemma lem:stretch_increase`
  (`[Korten, Lemma 3]`).
* `singleValuedFS2POracle_avoid`, `singleValuedFS2P_avoid`,
  `singleValuedFS2POracle_avoid_succ`, `singleValuedFS2P_avoid_succ`: `Corollary cor:main`
  and `Theorem 1` (single-valued `FS_2P^A` and `FS_2P` algorithms for general `Avoid` for
  all input sizes `n`).
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM

/-! ### Korten Stretch Increase (`Lemma lem:stretch_increase`, `[Korten, Lemma 3]`) -/

/-- One stretch step: applies `C : {0,1}^n → {0,1}^{n+1}` to the first `n` wires and passes
the remaining `t` wires through unchanged, mapping `n + t` wires to `n + (t + 1)` wires. -/
def stretchStepCircuit {σ : Signature} {n : ℕ} (C : Circuit σ n (n + 1)) (t : ℕ) :
    Circuit σ (n + t) (n + (t + 1)) :=
  (Circuit.wiring σ (Fin.cast (by omega : n + (t + 1) = (n + 1) + t))).comp
    ((C.comp (Circuit.wiring σ (Fin.castAdd t))).append (Circuit.wiring σ (Fin.natAdd n)))

/-- `t`-fold sequential iteration of `stretchStepCircuit`, mapping `n` wires to `n + t`. -/
def stretchIterCircuit {σ : Signature} {n : ℕ} (C : Circuit σ n (n + 1)) :
    ∀ t : ℕ, Circuit σ n (n + t)
  | 0 => Circuit.id σ n
  | t + 1 => (stretchStepCircuit C t).comp (stretchIterCircuit C t)

/-- Semantic function computed by `stretchIterCircuit` on bit lists. -/
def stretchEval (f : List Bool → List Bool) (n : ℕ) : ℕ → List Bool → List Bool
  | 0, x => x
  | t + 1, x =>
    let cur := stretchEval f n t x
    f (cur.take n) ++ cur.drop n

/-- The gate count of `stretchStepCircuit C t` equals `C.size`. -/
@[simp] theorem size_stretchStepCircuit {σ : Signature} {n : ℕ} (C : Circuit σ n (n + 1))
    (t : ℕ) : (stretchStepCircuit C t).size = C.size := by
  simp [stretchStepCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring]

/-- The gate count of `stretchIterCircuit C t` equals `t * C.size`. -/
@[simp] theorem size_stretchIterCircuit {σ : Signature} {n : ℕ} (C : Circuit σ n (n + 1))
    (t : ℕ) : (stretchIterCircuit C t).size = t * C.size := by
  induction t with
  | zero => simp [stretchIterCircuit, Circuit.id, Circuit.size_wiring]
  | succ t ih =>
    simp [stretchIterCircuit, Circuit.size_comp, ih, Nat.succ_mul]

/-- Semantic evaluation of `stretchStepCircuit` on any interpretation `I`. -/
theorem eval_stretchStepCircuit {σ : Signature} {n : ℕ} (I : Interpretation σ Bool)
    (C : Circuit σ n (n + 1)) (t : ℕ) (x : Fin (n + t) → Bool) :
    List.ofFn ((stretchStepCircuit C t).eval I x) =
      List.ofFn (C.eval I (fun i : Fin n => x (Fin.castAdd t i))) ++
        List.ofFn (fun j : Fin t => x (Fin.natAdd n j)) := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
  simp only [List.getElem_ofFn, stretchStepCircuit, Circuit.eval_comp, Circuit.eval_wiring,
    Circuit.eval_append]
  change (Fin.append (C.eval I (fun i : Fin n => x (Fin.castAdd t i)))
      (fun j : Fin t => x (Fin.natAdd n j)) ⟨k, by simp at hk₁; omega⟩) = _
  by_cases hkn : k < n + 1
  · rw [List.getElem_append_left (by simp [hkn])]
    simp only [List.getElem_ofFn]
    have heq : (⟨k, by simp at hk₁; omega⟩ : Fin ((n + 1) + t)) =
        Fin.castAdd t ⟨k, hkn⟩ := Fin.ext rfl
    rw [heq, Fin.append_left]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn]
    have hlt : k - (n + 1) < t := by simp at hk₁; omega
    have heq : (⟨k, by simp at hk₁; omega⟩ : Fin ((n + 1) + t)) =
        Fin.natAdd (n + 1) ⟨k - (n + 1), hlt⟩ := Fin.ext (by dsimp; omega)
    rw [heq, Fin.append_right]

/-- Semantic evaluation of `stretchIterCircuit` on an `A`-oracle circuit agrees with
`stretchEval (evalOracleInst A ⟨(n, n + 1), C⟩)`. -/
theorem eval_stretchIterCircuit (A : Language Bool) {n : ℕ}
    (C : Circuit oracleSignature n (n + 1)) (t : ℕ) (x : Fin n → Bool) :
    List.ofFn ((stretchIterCircuit C t).eval (oracleInterpretation A) x) =
      stretchEval (evalOracleInst A ⟨(n, n + 1), C⟩) n t (List.ofFn x) := by
  induction t with
  | zero =>
    simp [stretchIterCircuit, stretchEval, Circuit.id, Circuit.eval_wiring]
  | succ t ih =>
    simp only [stretchIterCircuit, stretchEval, Circuit.eval_comp]
    set y := (stretchIterCircuit C t).eval (oracleInterpretation A) x
    rw [eval_stretchStepCircuit, ← ih]
    have htake : (List.ofFn y).take n = List.ofFn (fun i : Fin n => y (Fin.castAdd t i)) := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
      simp [List.getElem_take]
    have hdrop : (List.ofFn y).drop n = List.ofFn (fun j : Fin t => y (Fin.natAdd n j)) := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
      simp [List.getElem_drop, Fin.natAdd]
    rw [htake, hdrop, evalOracleInst_ofFn]

/-- Raw code combinator matching `stretchStepCircuit`. -/
private def stretchStepCode {Op : Type*} (n t : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    List (Op × List ℕ) × List ℕ :=
  Circuit.compCode (n + t) ([], List.range (n + (t + 1)))
    (Circuit.appendCode (n + t)
      (Circuit.compCode (n + t) code ([], List.range n))
      ([], (List.range t).map (n + ·)))

private theorem code_stretchStepCircuit {σ : Signature} {n : ℕ} (C : Circuit σ n (n + 1)) (t : ℕ) :
    (stretchStepCircuit C t).code = stretchStepCode n t C.code := by
  unfold stretchStepCircuit stretchStepCode
  rw [Circuit.code_comp, Circuit.code_append, Circuit.code_comp,
    Circuit.code_wiring_eq_map (σ := σ) (f := Fin.cast (by omega : n + (t + 1) = (n + 1) + t))
      (g := _root_.id) (fun _ => rfl),
    Circuit.code_wiring_eq_map (σ := σ) (f := Fin.castAdd t) (g := _root_.id) (fun _ => rfl),
    Circuit.code_wiring_eq_map (σ := σ) (f := Fin.natAdd n) (g := (n + ·)) (fun _ => rfl)]
  simp only [List.map_id]

/-- Raw code iteration step matching `stretchIterCircuit`. -/
private def stretchIterCodeStep {Op : Type*} (n : ℕ) (code : List (Op × List ℕ) × List ℕ)
    (st : ℕ × (List (Op × List ℕ) × List ℕ)) : ℕ × (List (Op × List ℕ) × List ℕ) :=
  (st.1 + 1, Circuit.compCode n (stretchStepCode n st.1 code) st.2)

private theorem stretchIterCodeStep_iterate {σ : Signature} {n : ℕ} (C : Circuit σ n (n + 1))
    (t : ℕ) :
    (stretchIterCodeStep n C.code)^[t] (0, ([], List.range n)) =
      (t, (stretchIterCircuit C t).code) := by
  induction t with
  | zero =>
    simp [stretchIterCircuit, Circuit.id]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [stretchIterCodeStep, stretchIterCircuit, Circuit.code_comp, code_stretchStepCircuit]

/-- Polynomial-time oracle-circuit stretching map `A(C)` from `Lemma lem:stretch_increase`:
maps `C : {0,1}^n → {0,1}^{n+1}` to `D : {0,1}^n → {0,1}^{2n}` (and returns the `0 → 0`
identity circuit on malformed arities). -/
def stretchCircuitOracle (c : OracleCircuitInst) : OracleCircuitInst :=
  if h : c.1.2 = c.1.1 + 1 then
    let C' : Circuit oracleSignature c.1.1 (c.1.1 + 1) :=
      (Circuit.wiring oracleSignature (Fin.cast h.symm)).comp c.2
    let D : Circuit oracleSignature c.1.1 (2 * c.1.1) :=
      (Circuit.wiring oracleSignature (Fin.cast (by omega : 2 * c.1.1 = c.1.1 + c.1.1))).comp
        (stretchIterCircuit C' c.1.1)
    ⟨(c.1.1, 2 * c.1.1), D⟩
  else ⟨(0, 0), Circuit.id oracleSignature 0⟩

/-- On an `n → n + 1` oracle circuit, `stretchCircuitOracle c` has arity `n → 2n` and
computes `stretchEval (evalOracleInst A c) n n`. -/
theorem stretchCircuitOracle_spec (A : Language Bool) (c : OracleCircuitInst)
    (h : c.1.2 = c.1.1 + 1) :
    (stretchCircuitOracle c).1 = (c.1.1, 2 * c.1.1) ∧
    ∀ x : Fin c.1.1 → Bool,
      evalOracleInst A (stretchCircuitOracle c) (List.ofFn x) =
        stretchEval (evalOracleInst A c) c.1.1 c.1.1 (List.ofFn x) := by
  have hdef : stretchCircuitOracle c =
      ⟨(c.1.1, 2 * c.1.1),
        (Circuit.wiring oracleSignature (Fin.cast (by omega : 2 * c.1.1 = c.1.1 + c.1.1))).comp
          (stretchIterCircuit
            ((Circuit.wiring oracleSignature (Fin.cast h.symm)).comp c.2) c.1.1)⟩ := by
    simp only [stretchCircuitOracle, h, ↓reduceDIte]
  refine ⟨by rw [hdef], fun x => ?_⟩
  let C' : Circuit oracleSignature c.1.1 (c.1.1 + 1) :=
    (Circuit.wiring oracleSignature (Fin.cast h.symm)).comp c.2
  have hEqOnN : ∀ v : List Bool, v.length = c.1.1 →
      evalOracleInst A ⟨(c.1.1, c.1.1 + 1), C'⟩ v = evalOracleInst A c v := by
    intro v hv
    let x' : Fin c.1.1 → Bool := fun i => v[i.val]'(by omega)
    have hvEq : v = List.ofFn x' := by
      refine List.ext_getElem (by simp [hv]) fun i hi₁ hi₂ => ?_
      simp [x']
    rw [hvEq, evalOracleInst_ofFn, evalOracleInst_ofFn]
    refine List.ext_getElem (by simp [h]) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_ofFn, C', Circuit.eval_comp, Circuit.eval_wiring]
    rfl
  have hStretchCongr : ∀ t,
      stretchEval (evalOracleInst A ⟨(c.1.1, c.1.1 + 1), C'⟩) c.1.1 t (List.ofFn x) =
        stretchEval (evalOracleInst A c) c.1.1 t (List.ofFn x) ∧
      (stretchEval (evalOracleInst A c) c.1.1 t (List.ofFn x)).length = c.1.1 + t := by
    intro t
    induction t with
    | zero => simp [stretchEval]
    | succ t ih =>
      obtain ⟨heq, hlen⟩ := ih
      simp only [stretchEval, heq]
      have htakeLen : ((stretchEval (evalOracleInst A c) c.1.1 t (List.ofFn x)).take c.1.1).length
          = c.1.1 := by rw [List.length_take, hlen]; omega
      refine ⟨congrArg (· ++ _) (hEqOnN _ htakeLen), ?_⟩
      simp only [List.length_append, length_evalOracleInst, List.length_drop, hlen, h]
      omega
  have hD : evalOracleInst A (stretchCircuitOracle c) (List.ofFn x) =
      List.ofFn ((stretchIterCircuit C' c.1.1).eval (oracleInterpretation A) x) := by
    rw [hdef, evalOracleInst_ofFn]
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_ofFn, Circuit.eval_comp, Circuit.eval_wiring]
    rfl
  rw [hD, eval_stretchIterCircuit A C' c.1.1 x, (hStretchCongr c.1.1).1]

private theorem code_wiring_cast_comp {σ : Signature} {n m m' : ℕ} (h : m' = m)
    (c : Circuit σ n m) :
    ((Circuit.wiring σ (Fin.cast h)).comp c).code = c.code := by
  rcases h with rfl
  rw [Circuit.code_comp, Circuit.code_wiring_eq_map (σ := σ) (f := Fin.cast rfl)
    (g := _root_.id) (fun _ => rfl)]
  simp only [List.map_id, Circuit.compCode, List.map_nil, List.append_nil]
  have houtLen : c.code.2.length = m' := by simp [Circuit.code]
  refine Prod.ext rfl ?_
  refine List.ext_getElem (by simp [houtLen]) fun i hi₁ hi₂ => ?_
  have hiLt : i < m' := houtLen ▸ hi₂
  simp only [List.getElem_map, List.getElem_range, Circuit.compCodeWire, houtLen, hiLt, ↓reduceIte,
    List.getD_eq_getElem _ _ hi₂]

private theorem mem_ops_stretchIterCircuit {n : ℕ} (C : Circuit oracleSignature n (n + 1)) (t : ℕ) :
    ∀ g ∈ (stretchIterCircuit C t).code.1,
      ∃ g₀ ∈ C.code.1, g.1 = g₀.1 ∧ g.2.length = g₀.2.length := by
  induction t with
  | zero =>
    intro g hg
    simp [stretchIterCircuit, Circuit.id, Circuit.code_wiring] at hg
  | succ t ih =>
    intro g hg
    rw [stretchIterCircuit, Circuit.code_comp, code_stretchStepCircuit] at hg
    simp only [Circuit.compCode, stretchStepCode, Circuit.appendCode, List.map_nil,
      List.append_nil, List.nil_append, List.mem_append, List.mem_map] at hg
    rcases hg with hprev | ⟨g1, ⟨g2, hg2, rfl⟩, rfl⟩
    · exact ih g hprev
    · exact ⟨g2, hg2, rfl, by simp⟩

private theorem program_code_wires_lt {σ : Signature} {n g : ℕ} (p : Program σ n g) :
    ∀ gate ∈ p.code, ∀ w ∈ gate.2, w < n + g := by
  induction p with
  | empty => intro gate hg; simp [Program.code] at hg
  | @gate g p line ih =>
    intro gate hg w hw
    rw [Program.code_gate, List.mem_append, List.mem_singleton] at hg
    rcases hg with hprev | rfl
    · exact Nat.lt_succ_of_lt (ih gate hprev w hw)
    · simp only [Line.code, List.mem_ofFn] at hw
      obtain ⟨a, rfl⟩ := hw
      cases line.wires a with
      | input i => simp [Wire.toNat]; omega
      | gate j => simp [Wire.toNat]

private theorem length_encOracleCode_circuit_le {n m : ℕ} (D : Circuit oracleSignature n m)
    {Eop : ℕ} (hop : ∀ g ∈ D.code.1, (encOracleOp g.1).length ≤ Eop ∧ g.2.length ≤ Eop) :
    (encOracleCode D.code).length ≤
      2 * (D.size * (2 * (2 * Eop + 1 + Eop * (2 * (n + D.size) + 1)) + 1)) + 1 +
        m * (2 * (n + D.size) + 1) := by
  have hwireLt : ∀ w : Wire n D.size, w.toNat < n + D.size := fun w => by
    cases w with
    | input i => simp [Wire.toNat]; omega
    | gate j => simp [Wire.toNat]
  have hgateWireLe : ∀ g ∈ D.code.1, ∀ w ∈ g.2, (encNat w).length ≤ n + D.size := fun g hg w hw =>
    (length_bits_le_self w).trans (le_of_lt (program_code_wires_lt D.program g hg w hw))
  have houtWireLe : ∀ w ∈ D.code.2, (encNat w).length ≤ n + D.size := by
    intro w hw
    simp only [Circuit.code, List.mem_ofFn] at hw
    obtain ⟨j, rfl⟩ := hw
    exact (length_bits_le_self _).trans (le_of_lt (hwireLt _))
  have hgates : (encList encOracleGate D.code.1).length ≤
      D.size * (2 * (2 * Eop + 1 + Eop * (2 * (n + D.size) + 1)) + 1) := by
    have h1 := length_encList_le encOracleGate D.code.1
      (b := 2 * Eop + 1 + Eop * (2 * (n + D.size) + 1)) fun g hg => by
        obtain ⟨hE, hA⟩ := hop g hg
        change (encPair encOracleOp (encList encNat) g).length ≤ _
        rw [length_encPair]
        have hws := length_encList_le encNat g.2 (b := n + D.size) (hgateWireLe g hg)
        have hws' : g.2.length * (2 * (n + D.size) + 1) ≤ Eop * (2 * (n + D.size) + 1) :=
          Nat.mul_le_mul_right _ hA
        omega
    have hlen : D.code.1.length = D.size := Program.length_code D.program
    rwa [hlen] at h1
  have houts : (encList encNat D.code.2).length ≤ m * (2 * (n + D.size) + 1) := by
    have h1 := length_encList_le encNat D.code.2 (b := n + D.size) houtWireLe
    have hlen : D.code.2.length = m := by simp [Circuit.code]
    rwa [hlen] at h1
  change (encPair (encList encOracleGate) (encList encNat) D.code).length ≤ _
  rw [length_encPair]
  omega

private theorem computableInPolyTime_stretchIterCodeStep :
    ComputableInPolyTime
      (fun p : (ℕ × OracleCircuitCode) × (ℕ × OracleCircuitCode) =>
        stretchIterCodeStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encOracleCode) (encPair encUnary encOracleCode))
      (encPair encUnary encOracleCode) := by
  let encP := encPair (encPair encUnary encOracleCode) (encPair encUnary encOracleCode)
  have hpar := ComputableInPolyTime.fst (encPair encUnary encOracleCode)
    (encPair encUnary encOracleCode)
  have hst := ComputableInPolyTime.snd (encPair encUnary encOracleCode)
    (encPair encUnary encOracleCode)
  have hnU := hpar.fst'
  have hcodeP := hpar.snd'
  have htU := hst.fst'
  have hcur := hst.snd'
  have hnB := ComputableInPolyTime.unary_to_binary.comp hnU
  have hntU := ComputableInPolyTime.unary_add' hnU htU
  have hntB := ComputableInPolyTime.unary_to_binary.comp hntU
  have hnt1U := ComputableInPolyTime.unary_add' hntU (ComputableInPolyTime.const 1)
  have hrangeN : ComputableInPolyTime
      (fun p : (ℕ × OracleCircuitCode) × (ℕ × OracleCircuitCode) => List.range p.1.1)
      encP (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (computableInPolyTime_listRange.comp hnU)).of_enc_eq fun p =>
        congrArg (encList encNat) (by simp)
  have hrangeNT1 : ComputableInPolyTime
      (fun p : (ℕ × OracleCircuitCode) × (ℕ × OracleCircuitCode) =>
        List.range (p.1.1 + (p.2.1 + 1))) encP (encList encNat) := by
    have h1 := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (computableInPolyTime_listRange.comp hnt1U)
    refine h1.of_enc_eq fun p => congrArg (encList encNat) ?_
    simp [Nat.add_assoc]
  have hrangeShift : ComputableInPolyTime
      (fun p : (ℕ × OracleCircuitCode) × (ℕ × OracleCircuitCode) =>
        (List.range p.2.1).map (p.1.1 + ·)) encP (encList encNat) := by
    have hadd : ComputableInPolyTime
        (fun q : ((ℕ × OracleCircuitCode) × (ℕ × OracleCircuitCode)) × ℕ => q.1.1.1 + q.2)
        (encPair encP encUnary) encNat :=
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (hnU.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.mapWithInput (computableInPolyTime_listRange.comp htU) hadd
  have hstepCode : ComputableInPolyTime
      (fun p : (ℕ × OracleCircuitCode) × (ℕ × OracleCircuitCode) =>
        stretchStepCode p.1.1 p.2.1 p.1.2) encP encOracleCode :=
    Circuit.computableInPolyTime_compCode hntB
      ((ComputableInPolyTime.const []).prod hrangeNT1)
      (Circuit.computableInPolyTime_appendCode hntB
        (Circuit.computableInPolyTime_compCode hntB hcodeP
          ((ComputableInPolyTime.const []).prod hrangeN))
        ((ComputableInPolyTime.const []).prod hrangeShift))
  have hnextCode := Circuit.computableInPolyTime_compCode hnB hstepCode hcur
  have hnextT := ComputableInPolyTime.unary_add' htU (ComputableInPolyTime.const 1)
  exact hnextT.prod hnextCode

private def stretchIterLenBound (L : ℕ) : ℕ :=
  20 * (L + 1) * (L + 1) * (L + 1) * (L + 1) * (L + 1)

private theorem stretchIterLenBound_ge (L : ℕ) :
    2 * L + 1 +
      (2 * (L * L * (2 * (2 * L + 1 + L * (2 * (L + L * L) + 1)) + 1)) + 1 +
        2 * L * (2 * (L + L * L) + 1)) ≤ stretchIterLenBound L := by
  have h1 : 2 * (L + L * L) + 1 ≤ 2 * ((L + 1) * (L + 1)) := by nlinarith
  have h2 : 2 * L + 1 + L * (2 * (L + L * L) + 1) ≤
      2 * ((L + 1) * (L + 1) * (L + 1)) := by
    have hL : L * (2 * (L + L * L) + 1) ≤ L * (2 * ((L + 1) * (L + 1))) :=
      Nat.mul_le_mul_left L h1
    nlinarith
  have h3 : 2 * (2 * L + 1 + L * (2 * (L + L * L) + 1)) + 1 ≤
      5 * ((L + 1) * (L + 1) * (L + 1)) := by nlinarith
  have h4 : L * L * (2 * (2 * L + 1 + L * (2 * (L + L * L) + 1)) + 1) ≤
      (L + 1) * (L + 1) * (5 * ((L + 1) * (L + 1) * (L + 1))) :=
    Nat.mul_le_mul (by nlinarith) h3
  have h5 : 2 * L * (2 * (L + L * L) + 1) ≤ 2 * (L + 1) * (2 * ((L + 1) * (L + 1))) :=
    Nat.mul_le_mul (by omega) h1
  have h6 : 1 ≤ (L + 1) * (L + 1) := by nlinarith
  have h7 : (L + 1) * (L + 1) * (L + 1) ≤
      (L + 1) * (L + 1) * (L + 1) * (L + 1) * (L + 1) := by
    have : 1 ≤ (L + 1) * (L + 1) := h6
    nlinarith
  unfold stretchIterLenBound
  nlinarith

private theorem stretchIter_length_le (c : OracleCircuitInst) (i : ℕ)
    (hi : i ≤ if (c.1.2 == c.1.1 + 1) = true then c.1.1 else 0) :
    (encPair encUnary encOracleCode
      ((stretchIterCodeStep c.1.1 c.2.code)^[i]
        (if (c.1.2 == c.1.1 + 1) =
          true then (0, ([], List.range c.1.1)) else (0, ([], []))))).length
      ≤ stretchIterLenBound (encOracleCircuitInst c).length := by
  by_cases hvalid : c.1.2 = c.1.1 + 1
  · have hbeq : (c.1.2 == c.1.1 + 1) = true := beq_iff_eq.mpr hvalid
    simp only [hbeq, ↓reduceIte] at hi ⊢
    let C' : Circuit oracleSignature c.1.1 (c.1.1 + 1) :=
      (Circuit.wiring oracleSignature (Fin.cast hvalid.symm)).comp c.2
    have hC'code : C'.code = c.2.code := code_wiring_cast_comp hvalid.symm c.2
    have hC'size : C'.size = c.2.size := by
      simp [C', Circuit.size_comp, Circuit.size_wiring]
    have hstepEq : (stretchIterCodeStep c.1.1 c.2.code)^[i] (0, ([], List.range c.1.1)) =
        (i, (stretchIterCircuit C' i).code) := by
      rw [← hC'code, stretchIterCodeStep_iterate C' i]
    rw [hstepEq]
    have hL : (encOracleCircuitInst c).length =
        2 * (2 * c.1.1 + 1 + c.1.2) + 1 + (encOracleCode c.2.code).length := by
      change (encPair (encPair encUnary encUnary) encOracleCode (c.1, c.2.code)).length = _
      rw [length_encPair, length_encPair]
      have hu1 : (encUnary c.1.1).length = c.1.1 := List.length_replicate
      have hu2 : (encUnary c.1.2).length = c.1.2 := List.length_replicate
      rw [hu1, hu2]
    set L := (encOracleCircuitInst c).length
    have hnLe : c.1.1 ≤ L := by omega
    have hcodeLe : (encOracleCode c.2.code).length ≤ L := by omega
    have hsizeLe : C'.size ≤ L := by
      have h1 : c.2.code.1.length ≤ (encList encOracleGate c.2.code.1).length :=
        length_le_length_encList encOracleGate c.2.code.1
      have h2 : (encList encOracleGate c.2.code.1).length ≤
        (encOracleCode c.2.code).length := by
        change _ ≤ (encPair (encList encOracleGate) (encList encNat) c.2.code).length
        rw [length_encPair]; omega
      have h3 : c.2.code.1.length = c.2.size := Program.length_code c.2.program
      omega
    have hopBound : ∀ g ∈ (stretchIterCircuit C' i).code.1,
        (encOracleOp g.1).length ≤ L ∧ g.2.length ≤ L := by
      intro g hg
      obtain ⟨g₀, hg₀, h1, h2⟩ := mem_ops_stretchIterCircuit C' i g hg
      rw [hC'code] at hg₀
      have hgateLen : (encOracleGate g₀).length ≤ (encOracleCode c.2.code).length := by
        have hmem : (encOracleGate g₀).length ≤
            (c.2.code.1.map fun a => (encOracleGate a).length).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hg₀)
        have hsum := sum_length_le_length_encList encOracleGate c.2.code.1
        have hp : (encList encOracleGate c.2.code.1).length ≤
            (encOracleCode c.2.code).length := by
          change _ ≤ (encPair (encList encOracleGate) (encList encNat) c.2.code).length
          rw [length_encPair]; omega
        exact hmem.trans (hsum.trans hp)
      have hdecomp : (encOracleGate g₀).length =
          2 * (encOracleOp g₀.1).length + 1 + (encList encNat g₀.2).length :=
        length_encPair g₀
      have hwsLen := length_le_length_encList encNat g₀.2
      rw [h1, h2]
      omega
    have hDcode := length_encOracleCode_circuit_le (stretchIterCircuit C' i) hopBound
    rw [size_stretchIterCircuit] at hDcode
    have hiL : i ≤ L := hi.trans hnLe
    have hszL : i * C'.size ≤ L * L := Nat.mul_le_mul hiL hsizeLe
    have hmL : c.1.1 + i ≤ 2 * L := by omega
    rw [length_encPair]
    dsimp only
    have hencI : (encUnary i).length = i := List.length_replicate
    rw [hencI]
    have hstep1 : 2 * (c.1.1 + i * C'.size) + 1 ≤ 2 * (L + L * L) + 1 := by omega
    have hstep2 : 2 * L + 1 + L * (2 * (c.1.1 + i * C'.size) + 1) ≤
        2 * L + 1 + L * (2 * (L + L * L) + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left L hstep1) _
    have hstep3 : i * C'.size * (2 * (2 * L + 1 + L * (2 * (c.1.1 + i * C'.size) + 1)) + 1) ≤
        L * L * (2 * (2 * L + 1 + L * (2 * (L + L * L) + 1)) + 1) :=
      Nat.mul_le_mul hszL (by omega)
    have hstep4 : (c.1.1 + i) * (2 * (c.1.1 + i * C'.size) + 1) ≤
        2 * L * (2 * (L + L * L) + 1) :=
      Nat.mul_le_mul hmL hstep1
    have hge := stretchIterLenBound_ge L
    omega
  · have hbeq : (c.1.2 == c.1.1 + 1) = false := beq_false_of_ne hvalid
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp only [Function.iterate_zero, id_eq]
    rw [length_encPair]
    dsimp only
    have h0u : (encUnary 0).length = 0 := rfl
    have h0c : (encOracleCode ([], [])).length = 1 := rfl
    have hL1 : 1 ≤ (encOracleCircuitInst c).length + 1 := Nat.succ_pos _
    have hge : 2 ≤ stretchIterLenBound (encOracleCircuitInst c).length := by
      unfold stretchIterLenBound
      calc 2 ≤ 20 * 1 * 1 * 1 * 1 * 1 := by decide
        _ ≤ 20 * ((encOracleCircuitInst c).length + 1) * ((encOracleCircuitInst c).length + 1) *
            ((encOracleCircuitInst c).length + 1) * ((encOracleCircuitInst c).length + 1) *
            ((encOracleCircuitInst c).length + 1) := by gcongr
    omega

private theorem computableInPolyTime_stretchIter :
    ComputableInPolyTime
      (fun c : OracleCircuitInst =>
        (stretchIterCodeStep c.1.1 c.2.code)^[if (c.1.2 == c.1.1 + 1) = true then c.1.1 else 0]
          (if (c.1.2 == c.1.1 + 1) = true then (0, ([], List.range c.1.1)) else (0, ([], []))))
      encOracleCircuitInst (encPair encUnary encOracleCode) := by
  have hparts := computableInPolyTime_oracleCircuitInst_parts
  have hn := hparts.fst'.fst'
  have hm := hparts.fst'.snd'
  have hcode := hparts.snd'
  have hcond := ComputableInPolyTime.unary_beq hm
    (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))
  have hcount : ComputableInPolyTime
      (fun c : OracleCircuitInst => if (c.1.2 == c.1.1 + 1) = true then c.1.1 else 0)
      encOracleCircuitInst encUnary :=
    ComputableInPolyTime.ite' hcond hn (ComputableInPolyTime.const 0)
  have hrange0 : ComputableInPolyTime (fun c : OracleCircuitInst => List.range c.1.1)
      encOracleCircuitInst (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (computableInPolyTime_listRange.comp hn)).of_enc_eq fun c =>
        congrArg (encList encNat) (by simp)
  have hinit : ComputableInPolyTime
      (fun c : OracleCircuitInst =>
        if (c.1.2 == c.1.1 + 1) = true then (0, ([], List.range c.1.1)) else (0, ([], [])))
      encOracleCircuitInst (encPair encUnary encOracleCode) :=
    ComputableInPolyTime.ite' hcond
      ((ComputableInPolyTime.const 0).prod ((ComputableInPolyTime.const []).prod hrange0))
      (ComputableInPolyTime.const (0, ([], [])))
  have hboundPoly : PolyBounded (fun c => (encOracleCircuitInst c).length)
      (fun c => stretchIterLenBound (encOracleCircuitInst c).length) := by
    have h1 : PolyBounded (fun c : OracleCircuitInst => (encOracleCircuitInst c).length)
        (fun c => (encOracleCircuitInst c).length + 1) := PolyBounded.self.add (.const 1)
    exact (((((PolyBounded.const 20).mul h1).mul h1).mul h1).mul h1).mul h1
  have hpar : ComputableInPolyTime (fun c : OracleCircuitInst => (c.1.1, c.2.code))
      encOracleCircuitInst (encPair encUnary encOracleCode) := hn.prod hcode
  exact ComputableInPolyTime.iterateWith
    (step := fun par : ℕ × OracleCircuitCode => stretchIterCodeStep par.1 par.2)
    hpar hcount hinit computableInPolyTime_stretchIterCodeStep hboundPoly
    stretchIter_length_le

/-- `stretchCircuitOracle` is computable in polynomial time. -/
theorem computableInPolyTime_stretchCircuitOracle :
    ComputableInPolyTime stretchCircuitOracle encOracleCircuitInst encOracleCircuitInst := by
  have hparts := computableInPolyTime_oracleCircuitInst_parts
  have hn := hparts.fst'.fst'
  have hm := hparts.fst'.snd'
  have hcond := ComputableInPolyTime.unary_beq hm
    (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))
  have hbuild := ComputableInPolyTime.ite' hcond
    ((hn.prod (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)).prod
      ((ComputableInPolyTime.snd encUnary encOracleCode).comp computableInPolyTime_stretchIter))
    (ComputableInPolyTime.const (encOut := encPair (encPair encUnary encUnary) encOracleCode)
      ((0, 0), ([], [])))
  refine hbuild.of_enc_eq fun c => ?_
  change encPair (encPair encUnary encUnary) encOracleCode
      ((stretchCircuitOracle c).1, (stretchCircuitOracle c).2.code) = _
  refine congrArg (encPair (encPair encUnary encUnary) encOracleCode) ?_
  dsimp only [Function.comp_apply]
  by_cases hvalid : c.1.2 = c.1.1 + 1
  · have hbeq : (c.1.2 == c.1.1 + 1) = true := beq_iff_eq.mpr hvalid
    let C' : Circuit oracleSignature c.1.1 (c.1.1 + 1) :=
      (Circuit.wiring oracleSignature (Fin.cast hvalid.symm)).comp c.2
    have hst : stretchCircuitOracle c =
        ⟨(c.1.1, 2 * c.1.1),
          (Circuit.wiring oracleSignature (Fin.cast (by omega : 2 * c.1.1 = c.1.1 + c.1.1))).comp
            (stretchIterCircuit C' c.1.1)⟩ := dite_eq_left hvalid
    rw [hst]
    simp only [hbeq, ↓reduceIte]
    have hC'code : C'.code = c.2.code := code_wiring_cast_comp hvalid.symm c.2
    refine Prod.ext rfl ?_
    rw [code_wiring_cast_comp, ← hC'code, stretchIterCodeStep_iterate C' c.1.1]
  · have hbeq : (c.1.2 == c.1.1 + 1) = false := beq_false_of_ne hvalid
    have hst : stretchCircuitOracle c = ⟨(0, 0), Circuit.id oracleSignature 0⟩ :=
      dite_eq_right hvalid
    rw [hst]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext rfl ?_
    simp [Circuit.id]

/-- The `NP^A` prefix-preimage language: `(c, (target, pref))` is in `avoidPrefixLang A` iff
there exists a suffix `rem` completing `pref` to length `c.1.1` with
`evalOracleInst A c (pref ++ rem) = target`. -/
def avoidPrefixLang (A : Language Bool) : Set (OracleCircuitInst × (List Bool × List Bool)) :=
  {q | ∃ rem : List Bool, rem.length = q.1.1.1 - q.2.2.length ∧
    evalOracleInst A q.1 (q.2.2 ++ rem) = q.2.1}

/-- `avoidPrefixLang A` belongs to `NPWithOracle A`. -/
theorem avoidPrefixLang_mem_NPWithOracle (A : Language Bool) :
    avoidPrefixLang A ∈
      NPWithOracle (A : Set (List Bool))
        (encPair encOracleCircuitInst (encPair encBits encBits)) := by
  let encQ := encPair encOracleCircuitInst (encPair encBits encBits)
  let V : (OracleCircuitInst × (List Bool × List Bool)) × List Bool → Bool := fun qw =>
    let c := qw.1.1
    let target := qw.1.2.1
    let pref := qw.1.2.2
    let rem := qw.2.take (c.1.1 - pref.length)
    evalOracleInst A c (pref ++ rem) == target
  have hV : ComputableInPolyTimeWithOracle (A : Set (List Bool)) V (encPair encQ encBits)
      encBool := by
    have hq := ComputableInPolyTime.fst encQ encBits
    have hw := ComputableInPolyTime.snd encQ encBits
    have hc := hq.fst'
    have htarget := hq.snd'.fst'
    have hpref := hq.snd'.snd'
    have hn := (computableInPolyTime_oracleCircuitInst_parts.comp hc).fst'.fst'
    have hremLen := ComputableInPolyTime.unary_sub' hn
      (ComputableInPolyTime.length_bits_comp hpref)
    have hrem := ComputableInPolyTime.bitsTakeWithInput hw hremLen
    have hev := computableInPolyTimeWithOracle_evalOracleInst A
      (hc.computableInPolyTimeWithOracle A)
        ((hpref.bitsAppend hrem).computableInPolyTimeWithOracle A)
    exact (hev.prod (htarget.computableInPolyTimeWithOracle A)).map
      (computableInPolyTime_beq (ComputableInPolyTime.fst encBits encBits)
        (ComputableInPolyTime.snd encBits encBits))
  refine ⟨Polynomial.X, V, hV, fun q => ?_⟩
  have hle : q.1.1.1 - q.2.2.length ≤ (encQ q).length := by
    have hcLe : q.1.1.1 ≤ (encOracleCircuitInst q.1).length := by
      change q.1.1.1 ≤
        (encPair (encPair encUnary encUnary) encOracleCode (q.1.1, q.1.2.code)).length
      enc_len
    have hqLe : (encOracleCircuitInst q.1).length ≤ (encQ q).length := by
      change _ ≤ (encPair encOracleCircuitInst (encPair encBits encBits) q).length
      rw [length_encPair]; omega
    omega
  constructor
  · rintro ⟨rem, hremLen, hev⟩
    refine ⟨rem ++ List.replicate ((encQ q).length - (q.1.1.1 - q.2.2.length)) false, ?_, ?_⟩
    · change (rem ++ List.replicate ((encQ q).length - (q.1.1.1 - q.2.2.length)) false).length =
        Polynomial.eval (encQ q).length Polynomial.X
      simp only [Polynomial.eval_X, List.length_append, List.length_replicate, hremLen]
      omega
    · simp only [V, List.take_left' hremLen, hev, beq_self_eq_true]
  · rintro ⟨w, hwLen, hv⟩
    simp only [Polynomial.eval_X] at hwLen
    refine ⟨w.take (q.1.1.1 - q.2.2.length),
      by rw [List.length_take, hwLen, Nat.min_eq_left hle], ?_⟩
    simpa only [V, beq_iff_eq] using hv

/-- Find the lexicographically smallest `n`-bit preimage of `target` under `c` using `n`
adaptive queries to an oracle `O` extending `avoidPrefixLang A`. -/
private noncomputable def lexPreimageOracle (O : Set (List Bool)) (c : OracleCircuitInst)
    (target : List Bool) : List Bool :=
  let encQ := encPair encOracleCircuitInst (encPair encBits encBits)
  let step : List Bool → List Bool := fun pref =>
    if @decide (encQ (c, (target, pref ++ [false])) ∈ O) (Classical.propDecidable _) then
      pref ++ [false]
    else pref ++ [true]
  step^[c.1.1] []

private theorem lexPreimageOracle_spec (A : Language Bool) {O : Set (List Bool)}
    (hO : ∀ q, encPair encOracleCircuitInst (encPair encBits encBits) q ∈ O ↔
      q ∈ avoidPrefixLang A)
    (c : OracleCircuitInst) (target : List Bool)
    (hex : ∃ x : List Bool, x.length = c.1.1 ∧ evalOracleInst A c x = target) :
    (lexPreimageOracle O c target).length = c.1.1 ∧
      evalOracleInst A c (lexPreimageOracle O c target) = target := by
  classical
  let encQ := encPair encOracleCircuitInst (encPair encBits encBits)
  let step : List Bool → List Bool := fun pref =>
    if decide (encQ (c, (target, pref ++ [false])) ∈ O) then pref ++ [false] else pref ++ [true]
  have hinv : ∀ t ≤ c.1.1,
      (step^[t] []).length = t ∧
      ∃ rem : List Bool, rem.length = c.1.1 - t ∧
        evalOracleInst A c (step^[t] [] ++ rem) = target := by
    intro t ht
    induction t with
    | zero =>
      obtain ⟨x, hxLen, hxEq⟩ := hex
      exact ⟨rfl, x, by omega, by simpa using hxEq⟩
    | succ t ih =>
      obtain ⟨hprefLen, rem, hremLen, hremEq⟩ := ih (Nat.le_of_succ_le ht)
      rw [Function.iterate_succ_apply']
      set pref := step^[t] []
      have hremNe : rem ≠ [] := fun h0 => by simp [h0] at hremLen; omega
      cases hrem : rem with
      | nil => exact absurd hrem hremNe
      | cons b bs =>
        have hbsLen : bs.length = c.1.1 - (t + 1) := by
          rw [hrem, List.length_cons] at hremLen; omega
        by_cases h0 : encQ (c, (target, pref ++ [false])) ∈ O
        · have hstepEq : step pref = pref ++ [false] := by simp [step, h0]
          rw [hstepEq]
          obtain ⟨rem0, hrem0Len, hrem0Eq⟩ := (hO (c, (target, pref ++ [false]))).mp h0
          refine ⟨by simp [hprefLen], rem0, ?_, hrem0Eq⟩
          simpa [hprefLen] using hrem0Len
        · have hstepEq : step pref = pref ++ [true] := by simp [step, h0]
          rw [hstepEq]
          have hbTrue : b = true := by
            cases hb : b with
            | true => rfl
            | false =>
              exfalso
              apply h0
              rw [hO]
              refine ⟨bs, by simp [hprefLen]; omega, ?_⟩
              rw [hrem, hb] at hremEq
              simpa [List.append_assoc] using hremEq
          refine ⟨by simp [hprefLen], bs, hbsLen, ?_⟩
          rw [hrem, hbTrue] at hremEq
          simpa [List.append_assoc] using hremEq
  obtain ⟨hlen, rem, hremLen, hremEq⟩ := hinv c.1.1 le_rfl
  have hremNil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hremNil, List.append_nil] at hremEq
  exact ⟨hlen, hremEq⟩

private theorem computableInPolyTimeWithOracle_lexPreimageOracle (O : Set (List Bool)) :
    ComputableInPolyTimeWithOracle O
      (fun p : OracleCircuitInst × List Bool => lexPreimageOracle O p.1 p.2)
      (encPair encOracleCircuitInst encBits) encBits := by
  classical
  let encIn := encPair encOracleCircuitInst encBits
  let encQ := encPair encOracleCircuitInst (encPair encBits encBits)
  have hc := ComputableInPolyTime.fst encOracleCircuitInst encBits
  have htarget := ComputableInPolyTime.snd encOracleCircuitInst encBits
  have hn := (computableInPolyTime_oracleCircuitInst_parts.comp hc).fst'.fst'
  have hinit : ComputableInPolyTime (fun _ : OracleCircuitInst × List Bool => ([] : List Bool))
      encIn encBits := ComputableInPolyTime.const []
  have hobs : ComputableInPolyTimeWithOracle O
      (fun q : (OracleCircuitInst × List Bool) × List Bool =>
        decide (encQ (q.1.1, (q.1.2, q.2 ++ [false])) ∈ O))
      (encPair encIn encBits) encBool := by
    have hq1 := ComputableInPolyTime.fst encIn encBits
    have hpref := ComputableInPolyTime.snd encIn encBits
    have hreq : ComputableInPolyTime
        (fun q : (OracleCircuitInst × List Bool) × List Bool =>
          encQ (q.1.1, (q.1.2, q.2 ++ [false])))
        (encPair encIn encBits) encBits :=
      ((hc.comp hq1).prod ((htarget.comp hq1).prod
        (hpref.bitsAppend (ComputableInPolyTime.const [false])))).encoding_comp
    exact (computableInPolyTimeWithOracle_mem O).preprocess hreq
  let transFn : ((OracleCircuitInst × List Bool) × List Bool) × Bool → List Bool :=
    fun qr => if qr.2 then qr.1.2 ++ [false] else qr.1.2 ++ [true]
  have htrans : ComputableInPolyTime transFn (encPair (encPair encIn encBits) encBool) encBits :=
    ComputableInPolyTime.ite' (ComputableInPolyTime.snd _ _)
      (((ComputableInPolyTime.snd encIn encBits).comp (ComputableInPolyTime.fst _ _)).bitsAppend
        (ComputableInPolyTime.const [false]))
      (((ComputableInPolyTime.snd encIn encBits).comp (ComputableInPolyTime.fst _ _)).bitsAppend
        (ComputableInPolyTime.const [true]))
  have hiter := computableInPolyTimeWithOracle_iterate_map (A := O) hn hinit hobs htrans
    (growth := fun _ => 1) (.const 1) (fun _ st r => by
      cases r <;> simp [transFn, encBits_apply])
  refine Eq.mp ?_ hiter
  congr 1

/-- One backward-inversion step of Korten's `FP^{NP^A}` algorithm `B(C, y)`. -/
private noncomputable def kortenInvertStep (O : Set (List Bool)) (c : OracleCircuitInst)
    (st : Option (List Bool) ⊕ List Bool) : Option (List Bool) ⊕ List Bool :=
  let encQ := encPair encOracleCircuitInst (encPair encBits encBits)
  match st with
  | .inl ans => .inl ans
  | .inr cur =>
    let n := c.1.1
    let pref := cur.take (n + 1)
    let suf := cur.drop (n + 1)
    if @decide (encQ (c, (pref, [])) ∈ O) (Classical.propDecidable _) then
      .inr (lexPreimageOracle O c pref ++ suf)
    else .inl (some pref)

/-- Korten's `FP^{NP^A}` backward-inversion algorithm `B(C, y)` from
`Lemma lem:stretch_increase` (`[Korten, Lemma 3]`). -/
noncomputable def kortenInvert (O : Set (List Bool)) (c : OracleCircuitInst) (y : List Bool) :
    List Bool :=
  match (kortenInvertStep O c)^[c.1.1] (.inr (y.take (2 * c.1.1))) with
  | .inl (some z) => z
  | _ => []

/-- `kortenInvert O` is computable in polynomial time with oracle `O`. -/
theorem computableInPolyTimeWithOracle_kortenInvert (O : Set (List Bool)) :
    ComputableInPolyTimeWithOracle O
      (fun p : OracleCircuitInst × List Bool => kortenInvert O p.1 p.2)
      (encPair encOracleCircuitInst encBits) encBits := by
  classical
  let encIn := encPair encOracleCircuitInst encBits
  let encSt := encSum (encOption encBits) encBits
  let encQ := encPair encOracleCircuitInst (encPair encBits encBits)
  have hc := ComputableInPolyTime.fst encOracleCircuitInst encBits
  have hy := ComputableInPolyTime.snd encOracleCircuitInst encBits
  have hn := (computableInPolyTime_oracleCircuitInst_parts.comp hc).fst'.fst'
  have h2n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
  have hinit : ComputableInPolyTime
      (fun p : OracleCircuitInst × List Bool =>
        (Sum.inr (p.2.take (2 * p.1.1.1)) : Option (List Bool) ⊕ List Bool))
      encIn encSt :=
    (ComputableInPolyTime.sumInr (encOption encBits) encBits).comp
      (ComputableInPolyTime.bitsTakeWithInput hy h2n)
  have hobs : ComputableInPolyTimeWithOracle O
      (fun q : (OracleCircuitInst × List Bool) × (Option (List Bool) ⊕ List Bool) =>
        let cur := q.2.getRight?.getD []
        let pref := cur.take (q.1.1.1.1 + 1)
        (decide (encQ (q.1.1, (pref, [])) ∈ O), lexPreimageOracle O q.1.1 pref))
      (encPair encIn encSt) (encPair encBool encBits) := by
    have hq1 := ComputableInPolyTime.fst encIn encSt
    have hst := ComputableInPolyTime.snd encIn encSt
    have hcur := ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.sumGetRight? hst)
      (ComputableInPolyTime.const [])
    have hn1 := ComputableInPolyTime.unary_add' (hn.comp hq1) (ComputableInPolyTime.const 1)
    have hpref := ComputableInPolyTime.bitsTakeWithInput hcur hn1
    have hreq : ComputableInPolyTime
        (fun q : (OracleCircuitInst × List Bool) × (Option (List Bool) ⊕ List Bool) =>
          encQ (q.1.1, ((q.2.getRight?.getD []).take (q.1.1.1.1 + 1), [])))
        (encPair encIn encSt) encBits :=
      ((hc.comp hq1).prod (hpref.prod (ComputableInPolyTime.const []))).encoding_comp
    have hmem := (computableInPolyTimeWithOracle_mem O).preprocess hreq
    have hlex := (computableInPolyTimeWithOracle_lexPreimageOracle O).preprocess
      ((hc.comp hq1).prod hpref)
    exact hmem.prod hlex
  let transFn :
      ((OracleCircuitInst × List Bool) × (Option (List Bool) ⊕ List Bool)) × (Bool × List Bool) →
        Option (List Bool) ⊕ List Bool := fun qr =>
    match qr.1.2 with
    | .inl ans => .inl ans
    | .inr cur =>
      let n := qr.1.1.1.1.1
      let pref := cur.take (n + 1)
      let suf := cur.drop (n + 1)
      if qr.2.1 then .inr (qr.2.2.take n ++ suf) else .inl (some pref)
  have htrans : ComputableInPolyTime transFn
      (encPair (encPair encIn encSt) (encPair encBool encBits)) encSt := by
    let encQ' := encPair (encPair encIn encSt) (encPair encBool encBits)
    have hq1 := ComputableInPolyTime.fst (encPair encIn encSt) (encPair encBool encBits)
    have ho := ComputableInPolyTime.snd (encPair encIn encSt) (encPair encBool encBits)
    have hst := hq1.snd'
    have hinl := ComputableInPolyTime.sumInl (encOption encBits) encBits
    have hinr := ComputableInPolyTime.sumInr (encOption encBits) encBits
    let leftFn :
        (((OracleCircuitInst × List Bool) × (Option (List Bool) ⊕ List Bool)) ×
          (Bool × List Bool)) → Option (List Bool) → Option (List Bool) ⊕ List Bool :=
      fun _ ans => .inl ans
    have hleft : ComputableInPolyTime (fun x => leftFn x.1 x.2)
        (encPair encQ' (encOption encBits)) encSt :=
      hinl.comp (ComputableInPolyTime.snd _ _)
    let rightFn :
        (((OracleCircuitInst × List Bool) × (Option (List Bool) ⊕ List Bool)) ×
          (Bool × List Bool)) → List Bool → Option (List Bool) ⊕ List Bool :=
      fun q cur =>
        let n := q.1.1.1.1.1
        let pref := cur.take (n + 1)
        let suf := cur.drop (n + 1)
        if q.2.1 then .inr (q.2.2.take n ++ suf) else .inl (some pref)
    have hright : ComputableInPolyTime (fun x => rightFn x.1 x.2)
        (encPair encQ' encBits) encSt := by
      have hx1 := ComputableInPolyTime.fst encQ' encBits
      have hcur := ComputableInPolyTime.snd encQ' encBits
      have hn' := hn.comp (hq1.fst'.comp hx1)
      have hn1' := ComputableInPolyTime.unary_add' hn' (ComputableInPolyTime.const 1)
      have hpref := ComputableInPolyTime.bitsTakeWithInput hcur hn1'
      have hsuf := ComputableInPolyTime.bitsDropWithInput hcur hn1'
      have hpreImg := ComputableInPolyTime.bitsTakeWithInput (ho.snd'.comp hx1) hn'
      exact ComputableInPolyTime.ite' (ho.fst'.comp hx1)
        (hinr.comp (hpreImg.bitsAppend hsuf))
        (hinl.comp ((ComputableInPolyTime.optionSome encBits).comp hpref))
    have helim := ComputableInPolyTime.sumElimWithInput (left := leftFn) (right := rightFn)
      hst hleft hright
    refine helim.of_enc_eq fun qr => ?_
    congr 1
    rcases qr with ⟨⟨p, st⟩, o⟩
    cases st <;> rfl
  have hgrowth : PolyBounded (fun p : OracleCircuitInst × List Bool => (encIn p).length)
      (fun p => p.1.1.1 + 4) := by
    have hhn := hn.polyBounded_length
    exact (hhn.add (.const 4)).mono fun p => by
      change p.1.1.1 + 4 ≤ (List.replicate p.1.1.1 true).length + 4
      rw [List.length_replicate]
  have hiter := computableInPolyTimeWithOracle_iterate_map (A := O) hn hinit hobs htrans hgrowth
    (fun p st r => by
      cases st with
      | inl ans =>
        dsimp only [transFn]; omega
      | inr cur =>
        dsimp only [transFn]
        split_ifs
        · have htake : (r.2.take p.1.1.1).length ≤ p.1.1.1 := List.length_take_le _ _
          have hdrop : (cur.drop (p.1.1.1 + 1)).length ≤ cur.length := by
            simp only [List.length_drop]; omega
          have hlen : (r.2.take p.1.1.1 ++ cur.drop (p.1.1.1 + 1)).length ≤
              cur.length + p.1.1.1 := by simp; omega
          enc_len [encSt]
        · have hpref : (cur.take (p.1.1.1 + 1)).length ≤ cur.length := by
            rw [List.length_take]; exact Nat.min_le_right _ _
          enc_len [encSt])
  let extractFn : Option (List Bool) ⊕ List Bool → List Bool := fun st =>
    match st with
    | .inl (some z) => z
    | _ => []
  have hextract : ComputableInPolyTime extractFn encSt encBits := by
    let leftFn : (Option (List Bool) ⊕ List Bool) → Option (List Bool) → List Bool :=
      fun _ o => o.getD []
    have hleft : ComputableInPolyTime (fun x => leftFn x.1 x.2)
        (encPair encSt (encOption encBits)) encBits :=
      ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const [])
    let rightFn : (Option (List Bool) ⊕ List Bool) → List Bool → List Bool := fun _ _ => []
    have hright : ComputableInPolyTime (fun x => rightFn x.1 x.2)
        (encPair encSt encBits) encBits := ComputableInPolyTime.const []
    have helim := ComputableInPolyTime.sumElimWithInput (left := leftFn) (right := rightFn)
      ComputableInPolyTime.id' hleft hright
    refine helim.of_enc_eq fun st => ?_
    congr 1
    cases st with
    | inr _ => rfl
    | inl o => cases o <;> rfl
  have hres := hiter.map hextract
  refine Eq.mp ?_ hres
  congr 1
  funext ⟨c, y⟩
  unfold kortenInvert extractFn
  have hstepEq :
      (fun st => transFn (((c, y), st),
        (decide (encQ (c, ((st.getRight?.getD []).take (c.1.1 + 1), [])) ∈ O),
          lexPreimageOracle O c ((st.getRight?.getD []).take (c.1.1 + 1))))) =
      kortenInvertStep O c := by
    funext st
    cases st with
    | inl ans => rfl
    | inr cur =>
      dsimp only [transFn, kortenInvertStep]
      have hlenLex : (lexPreimageOracle O c (cur.take (c.1.1 + 1))).length = c.1.1 := by
        unfold lexPreimageOracle
        have hstepLen : ∀ (f : List Bool → Bool) (m : ℕ) (l : List Bool),
            ((fun pref => if f pref then pref ++ [false] else pref ++ [true])^[m] l).length =
              l.length + m := by
          intro f m
          induction m with
          | zero => intro l; simp
          | succ m ih =>
            intro l
            rw [Function.iterate_succ_apply']
            split_ifs <;> (simp only [List.length_append, List.length_singleton, ih]; omega)
        simpa only [List.length_nil, Nat.zero_add] using hstepLen _ c.1.1 []
      simp only [Sum.getRight?_inr, Option.getD_some, List.take_of_length_le hlenLex.le]
      simp [encQ]
  dsimp only [Function.comp_apply]
  rw [hstepEq]

/-- Correctness of Korten's backward inversion (`Lemma lem:stretch_increase`): if
`c : {0,1}^n → {0,1}^{n+1}` and `y ∈ {0,1}^{2n} \ Im(stretchCircuitOracle c)`, then
`kortenInvert O c y ∈ {0,1}^{n+1} \ Im(c)`. -/
theorem kortenInvert_isNonImage (A : Language Bool) {O : Set (List Bool)}
    (hO : ∀ q, encPair encOracleCircuitInst (encPair encBits encBits) q ∈ O ↔
      q ∈ avoidPrefixLang A)
    (c : OracleCircuitInst) (hc : c.1.2 = c.1.1 + 1) {y : List Bool}
    (hy : IsOracleNonImage A (stretchCircuitOracle c).2 y) :
    IsOracleNonImage A c.2 (kortenInvert O c y) := by
  classical
  obtain ⟨hDarity, hDeval⟩ := stretchCircuitOracle_spec A c hc
  have hyLen : y.length = 2 * c.1.1 := by
    have h1 := hy.1
    rw [hDarity] at h1
    exact h1
  have hinv : ∀ s ≤ c.1.1,
      match (kortenInvertStep O c)^[s] (.inr y) with
      | .inl (some z) => IsOracleNonImage A c.2 z
      | .inl none => False
      | .inr cur =>
        cur.length = c.1.1 + (c.1.1 - s) ∧
        stretchEval (evalOracleInst A c) c.1.1 s cur = y := by
    intro s hs
    induction s with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.sub_zero, stretchEval]
      exact ⟨by omega, trivial⟩
    | succ s ih =>
      have hprev := ih (Nat.le_of_succ_le hs)
      rw [Function.iterate_succ_apply']
      cases hst : (kortenInvertStep O c)^[s] (.inr y) with
      | inl ans =>
        rw [hst] at hprev
        cases ans with
        | none => exact hprev.elim
        | some z => simpa [kortenInvertStep] using hprev
      | inr cur =>
        rw [hst] at hprev
        obtain ⟨hcurLen, hcurEval⟩ := hprev
        dsimp only [kortenInvertStep]
        by_cases hmem : encPair encOracleCircuitInst (encPair encBits encBits)
            (c, (cur.take (c.1.1 + 1), [])) ∈ O
        · simp only [decide_eq_true_eq, hmem, ↓reduceIte]
          obtain ⟨rem, hremLen, hremEq⟩ := (hO (c, (cur.take (c.1.1 + 1), []))).mp hmem
          have hex : ∃ x : List Bool, x.length = c.1.1 ∧
              evalOracleInst A c x = cur.take (c.1.1 + 1) :=
            ⟨rem, by simpa using hremLen, by simpa using hremEq⟩
          obtain ⟨hxLen, hxEq⟩ := lexPreimageOracle_spec A hO c (cur.take (c.1.1 + 1)) hex
          set x := lexPreimageOracle O c (cur.take (c.1.1 + 1))
          have hstepLen : (x ++ cur.drop (c.1.1 + 1)).length = c.1.1 + (c.1.1 - (s + 1)) := by
            simp only [List.length_append, List.length_drop, hxLen, hcurLen]
            omega
          refine ⟨hstepLen, ?_⟩
          have hstep1 : ∀ m u, stretchEval (evalOracleInst A c) c.1.1 (m + 1) u =
              stretchEval (evalOracleInst A c) c.1.1 m
                (evalOracleInst A c (u.take c.1.1) ++ u.drop c.1.1) := by
            intro m
            induction m with
            | zero => intro u; rfl
            | succ m ihm =>
              intro u
              change evalOracleInst A c
                  ((stretchEval (evalOracleInst A c) c.1.1 (m + 1) u).take c.1.1) ++
                (stretchEval (evalOracleInst A c) c.1.1 (m + 1) u).drop c.1.1 = _
              rw [ihm u]
              rfl
          rw [hstep1 s (x ++ cur.drop (c.1.1 + 1)), List.take_left' hxLen, List.drop_left' hxLen,
            hxEq, List.take_append_drop]
          exact hcurEval
        · simp only [decide_eq_true_eq, hmem, ↓reduceIte]
          have hprefLen : (cur.take (c.1.1 + 1)).length = c.1.2 := by
            rw [List.length_take, hcurLen, hc]; omega
          refine ⟨hprefLen, fun x hx => ?_⟩
          apply hmem
          rw [hO]
          refine ⟨List.ofFn x, by simp, ?_⟩
          rw [List.nil_append, evalOracleInst_ofFn]
          exact hx
  have hfinal := hinv c.1.1 le_rfl
  unfold kortenInvert
  rw [List.take_of_length_le hyLen.le]
  cases hst : (kortenInvertStep O c)^[c.1.1] (.inr y) with
  | inl ans =>
    rw [hst] at hfinal
    cases ans with
    | none => exact hfinal.elim
    | some z => exact hfinal
  | inr cur =>
    rw [hst] at hfinal
    obtain ⟨hcurLen, hcurEval⟩ := hfinal
    exfalso
    have hcurLen' : cur.length = c.1.1 := by omega
    let x : Fin c.1.1 → Bool := fun i => cur[i.val]'(by omega)
    have hxOfFn : List.ofFn x = cur := by
      refine List.ext_getElem (by simp [hcurLen']) fun i hi₁ hi₂ => ?_
      simp [x]
    have hhit := hDeval x
    rw [hxOfFn, hcurEval] at hhit
    have hD1 : (stretchCircuitOracle c).1.1 = c.1.1 := by
      simpa using congrArg Prod.fst hDarity
    let x' : Fin (stretchCircuitOracle c).1.1 → Bool := fun i => x (Fin.cast hD1 i)
    have hcast : List.ofFn x' = List.ofFn x := by
      refine List.ext_getElem (by simp [hD1]) fun i hi₁ hi₂ => ?_
      simp [x']
    have hof := evalOracleInst_ofFn A (stretchCircuitOracle c) x'
    rw [hcast, hxOfFn, hhit] at hof
    exact hy.2 x' hof.symm

/-- **Lemma `lem:stretch_increase` (`[Korten, Lemma 3]`, relativized)**
(`ECCC_4_4_2024.tex:684-690`): there exist a polynomial-time algorithm `A` stretching any
`C : {0,1}^n → {0,1}^{n+1}` to `D : {0,1}^n → {0,1}^{2n}` and an `FP^{NP^A}` algorithm `B`
converting any non-image of `D` into a non-image of `C`. -/
theorem korten_stretch_increase_oracle (A : Language Bool) :
    ∃ (O : Set (List Bool)), O ∈ NPWithOracle (A : Set (List Bool)) encBits ∧
    ∃ (stretch : OracleCircuitInst → OracleCircuitInst)
      (invert : OracleCircuitInst × List Bool → List Bool),
      ComputableInPolyTime stretch encOracleCircuitInst encOracleCircuitInst ∧
      ComputableInPolyTimeWithOracle O invert (encPair encOracleCircuitInst encBits) encBits ∧
      (∀ c : OracleCircuitInst, c.1.2 = c.1.1 + 1 → (stretch c).1 = (c.1.1, 2 * c.1.1)) ∧
      (∀ c : OracleCircuitInst, c.1.2 = c.1.1 + 1 → ∀ y : List Bool,
        IsOracleNonImage A (stretch c).2 y → IsOracleNonImage A c.2 (invert (c, y))) := by
  obtain ⟨O, hOmem, hOiff⟩ :=
    exists_NPWithOracle_bits_extension (avoidPrefixLang_mem_NPWithOracle A)
  refine ⟨O, hOmem, stretchCircuitOracle, fun p => kortenInvert O p.1 p.2,
    computableInPolyTime_stretchCircuitOracle, computableInPolyTimeWithOracle_kortenInvert O,
    fun c hc => (stretchCircuitOracle_spec A c hc).1,
    fun c hc y hy => kortenInvert_isNonImage A hOiff c hc hy⟩

/-- **Lemma `lem:stretch_increase` (`[Korten, Lemma 3]`, unrelativized)**
(`ECCC_4_4_2024.tex:684-690`). -/
theorem korten_stretch_increase :
    ∃ (O : Set (List Bool)), O ∈ NP encBits ∧
    ∃ (stretch : CircuitInst → OracleCircuitInst)
      (invert : CircuitInst × List Bool → List Bool),
      ComputableInPolyTime stretch encCircuitInst encOracleCircuitInst ∧
      ComputableInPolyTimeWithOracle O invert (encPair encCircuitInst encBits) encBits ∧
      (∀ c : CircuitInst, c.1.2 = c.1.1 + 1 → (stretch c).1 = (c.1.1, 2 * c.1.1)) ∧
      (∀ c : CircuitInst, c.1.2 = c.1.1 + 1 → ∀ y : List Bool,
        IsOracleNonImage (0 : Language Bool) (stretch c).2 y →
          IsNonImage c.2 (invert (c, y))) := by
  obtain ⟨O, hOmem, stretch, invert, hstretch, hinvert, harity, hni⟩ :=
    korten_stretch_increase_oracle (0 : Language Bool)
  have hO' : O ∈ NP encBits := by
    rw [← NPWithOracle_eq_NP empty_mem_P]; exact hOmem
  refine ⟨O, hO', fun c => stretch c.toOracleInst, fun p => invert (p.1.toOracleInst, p.2),
    hstretch.comp computableInPolyTime_toOracleInst,
    hinvert.preprocess ((computableInPolyTime_toOracleInst.comp
      (ComputableInPolyTime.fst encCircuitInst encBits)).prod
      (ComputableInPolyTime.snd encCircuitInst encBits)),
    fun c hc => harity c.toOracleInst hc,
    fun c hc y hy => (isOracleNonImage_mapOp_toOracle (0 : Language Bool) c.2 _).mp
      (hni c.toOracleInst hc y hy)⟩

/-! ### General Single-Valued `FS_2P` Algorithm for `Avoid` (`Corollary cor:main` & `Theorem 1`) -/

/-- Truncate an expanding oracle circuit `C : {0,1}^n → {0,1}^m` (`n < m`) to its first
`n + 1` outputs `C' : {0,1}^n → {0,1}^{n+1}`. -/
def truncateToSuccOracle (c : OracleCircuitInst) : OracleCircuitInst :=
  if h : c.1.1 < c.1.2 then
    ⟨(c.1.1, c.1.1 + 1),
      (Circuit.wiring oracleSignature (Fin.castLE (Nat.succ_le_of_lt h))).comp c.2⟩
  else ⟨(0, 0), Circuit.id oracleSignature 0⟩

/-- `truncateToSuccOracle` is computable in polynomial time. -/
theorem computableInPolyTime_truncateToSuccOracle :
    ComputableInPolyTime truncateToSuccOracle encOracleCircuitInst encOracleCircuitInst := by
  have hparts := computableInPolyTime_oracleCircuitInst_parts
  have hn := hparts.fst'.fst'
  have hm := hparts.fst'.snd'
  have hcode := hparts.snd'
  have hlt := ComputableInPolyTime.unary_lt.comp (hn.prod hm)
  have hn1 := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have htakeOuts : ComputableInPolyTime
      (fun c : OracleCircuitInst => c.2.code.2.take (c.1.1 + 1))
      encOracleCircuitInst (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput hcode.snd' hn1
  have hbuild := ComputableInPolyTime.ite' hlt
    ((hn.prod hn1).prod (hcode.fst'.prod htakeOuts))
    (ComputableInPolyTime.const (encOut := encPair (encPair encUnary encUnary) encOracleCode)
      ((0, 0), ([], [])))
  refine hbuild.of_enc_eq fun c => ?_
  change encPair (encPair encUnary encUnary) encOracleCode
      ((truncateToSuccOracle c).1, (truncateToSuccOracle c).2.code) = _
  refine congrArg (encPair (encPair encUnary encUnary) encOracleCode) ?_
  dsimp only [Function.comp_apply]
  by_cases h : c.1.1 < c.1.2
  · have htr : truncateToSuccOracle c =
        ⟨(c.1.1, c.1.1 + 1),
          (Circuit.wiring oracleSignature (Fin.castLE (Nat.succ_le_of_lt h))).comp c.2⟩ :=
      dite_eq_left h
    rw [htr]
    simp only [decide_eq_true_eq, h, ↓reduceIte]
    refine Prod.ext rfl ?_
    rw [Circuit.code_comp,
      Circuit.code_wiring_eq_map (σ := oracleSignature)
        (f := Fin.castLE (Nat.succ_le_of_lt h)) (g := _root_.id) (fun _ => rfl)]
    simp only [List.map_id, Circuit.compCode, List.map_nil, List.append_nil, Prod.mk.injEq,
      true_and]
    refine List.ext_getElem (by simp [Circuit.code]; omega) fun i hi₁ hi₂ => ?_
    have hiLt : i < c.1.1 + 1 := by simp [Circuit.code] at hi₁; omega
    have hlen2 : c.2.code.2.length = c.1.2 := by simp [Circuit.code]
    simp only [List.getElem_take, List.getElem_map, List.getElem_range, Circuit.compCodeWire,
      hlen2, show i < c.1.2 by omega, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  · have htr : truncateToSuccOracle c = ⟨(0, 0), Circuit.id oracleSignature 0⟩ :=
      dite_eq_right h
    rw [htr]
    simp only [decide_eq_true_eq, h, ↓reduceIte]
    refine Prod.ext rfl ?_
    simp [Circuit.id]

/-- **Corollary `cor:main` / Theorem 1 (relativized, general `n < m`)**
(`ECCC_4_4_2024.tex:77-79, 704-706`): there is a single-valued `FS_2P^A` algorithm solving
`Avoid^A` for all expanding `A`-oracle circuits `C : {0,1}^n → {0,1}^m` (`n < m`). -/
theorem singleValuedFS2POracle_avoid (A : Language Bool) :
    SingleValuedFS2POracle (A : Set (List Bool)) encOracleCircuitInst (avoidOracleSearch A) := by
  obtain ⟨O, hOmem, stretch, invert, hstretch, hinvert, harity, hni⟩ :=
    korten_stretch_increase_oracle A
  obtain ⟨ℓ2n, V2n, hV2n, hspec2n⟩ := singleValuedFS2POracle_avoid2n A
  let prep : OracleCircuitInst → OracleCircuitInst := fun c => stretch (truncateToSuccOracle c)
  have hprep : ComputableInPolyTime prep encOracleCircuitInst encOracleCircuitInst :=
    hstretch.comp computableInPolyTime_truncateToSuccOracle
  obtain ⟨ℓprep, hℓprep⟩ := exists_polynomial_eval_length_le_of_pt hprep ℓ2n
  let V2nPrep : OracleCircuitInst × (List Bool × List Bool) → List Bool := fun q =>
    V2n (prep q.1, (q.2.1.take (ℓ2n.eval (encOracleCircuitInst (prep q.1)).length),
      q.2.2.take (ℓ2n.eval (encOracleCircuitInst (prep q.1)).length)))
  have hV2nPrep : ComputableInPolyTimeWithOracle (A : Set (List Bool)) V2nPrep
      (encPair encOracleCircuitInst (encPair encBits encBits)) encBits := by
    have hc := ComputableInPolyTime.fst encOracleCircuitInst (encPair encBits encBits)
    have hP1 := (ComputableInPolyTime.snd encOracleCircuitInst (encPair encBits encBits)).fst'
    have hP2 := (ComputableInPolyTime.snd encOracleCircuitInst (encPair encBits encBits)).snd'
    have hpc := hprep.comp hc
    have hlen := (ComputableInPolyTime.unary_eval ℓ2n).comp
      (ComputableInPolyTime.length_bits_comp hpc.encoding_comp)
    exact hV2n.preprocess
      (hpc.prod ((ComputableInPolyTime.bitsTakeWithInput hP1 hlen).prod
        (ComputableInPolyTime.bitsTakeWithInput hP2 hlen)))
  have hRprep : SingleValuedFS2POracle (A : Set (List Bool)) encOracleCircuitInst
      (fun c y => 1 ≤ c.1.1 → c.1.1 < c.1.2 → IsOracleNonImage A (prep c).2 y) := by
    refine ⟨ℓprep, V2nPrep, hV2nPrep, fun c => ?_⟩
    obtain ⟨y, ⟨⟨π₁, hπ₁, hall₁⟩, ⟨π₂, hπ₂, hall₂⟩⟩, hySpec⟩ := hspec2n (prep c)
    have hle := hℓprep c
    refine ⟨y, ⟨?_, ?_⟩, fun hn1 hnm => ?_⟩
    · refine ⟨π₁ ++ List.replicate (ℓprep.eval (encOracleCircuitInst c).length - π₁.length) false,
        by simp; omega, fun q₂ hq₂ => ?_⟩
      have ht1 : (π₁ ++ List.replicate
          (ℓprep.eval (encOracleCircuitInst c).length - π₁.length) false).take
          (ℓ2n.eval (encOracleCircuitInst (prep c)).length) = π₁ := by
        rw [← hπ₁]; exact List.take_left' rfl
      have ht2 : (q₂.take (ℓ2n.eval (encOracleCircuitInst (prep c)).length)).length =
          ℓ2n.eval (encOracleCircuitInst (prep c)).length := by
        rw [List.length_take, hq₂]; exact Nat.min_eq_left hle
      simpa only [V2nPrep, ht1] using hall₁ _ ht2
    · refine ⟨π₂ ++ List.replicate (ℓprep.eval (encOracleCircuitInst c).length - π₂.length) false,
        by simp; omega, fun q₁ hq₁ => ?_⟩
      have ht2 : (π₂ ++ List.replicate
          (ℓprep.eval (encOracleCircuitInst c).length - π₂.length) false).take
          (ℓ2n.eval (encOracleCircuitInst (prep c)).length) = π₂ := by
        rw [← hπ₂]; exact List.take_left' rfl
      have ht1 : (q₁.take (ℓ2n.eval (encOracleCircuitInst (prep c)).length)).length =
          ℓ2n.eval (encOracleCircuitInst (prep c)).length := by
        rw [List.length_take, hq₁]; exact Nat.min_eq_left hle
      simpa only [V2nPrep, ht2] using hall₂ _ ht1
    · have htr : (truncateToSuccOracle c).1 = (c.1.1, c.1.1 + 1) := by
        simp [truncateToSuccOracle, hnm]
      have hst : (prep c).1 = (c.1.1, 2 * c.1.1) := by
        have h := harity (truncateToSuccOracle c) (by rw [htr])
        simpa [prep, htr] using h
      exact hySpec (by rw [hst]; exact hn1) (by rw [hst])
  let B : OracleCircuitInst × List Bool → List Bool := fun p =>
    let c := p.1
    if c.1.1 < c.1.2 then
      if c.1.1 = 0 then
        let v := evalOracleInst A c []
        (!v.headD false) :: v.tail
      else
        invert (truncateToSuccOracle c, p.2) ++ List.replicate (c.1.2 - (c.1.1 + 1)) false
    else []
  let OA : Set (List Bool) := {w | match w with
    | [] => False
    | false :: u => u ∈ O
    | true :: u => u ∈ (A : Set (List Bool))}
  have hOA_NP : OA ∈ NPWithOracle (A : Set (List Bool)) encBits := by
    classical
    obtain ⟨pO, VO, hVO, hOver⟩ := hOmem
    let VOA : List Bool × List Bool → Bool := fun qw =>
      match qw.1 with
      | [] => false
      | false :: u => VO (u, qw.2.take (pO.eval u.length))
      | true :: u => decide (u ∈ (A : Set (List Bool)))
    have hVOA : ComputableInPolyTimeWithOracle (A : Set (List Bool)) VOA
        (encPair encBits encBits) encBool := by
      have hw := ComputableInPolyTime.fst encBits encBits
      have hcit := ComputableInPolyTime.snd encBits encBits
      have hnonempty := ComputableInPolyTime.bne hw (ComputableInPolyTime.const [])
      have hhead := ComputableInPolyTime.bitsGetDWithInput hw (ComputableInPolyTime.const 0) false
      have htail := ComputableInPolyTime.bitsDropWithInput hw (ComputableInPolyTime.const 1)
      have hlen := (ComputableInPolyTime.unary_eval pO).comp
        (ComputableInPolyTime.length_bits_comp htail)
      have hvo := hVO.preprocess (htail.prod (ComputableInPolyTime.bitsTakeWithInput hcit hlen))
      have ha := (computableInPolyTimeWithOracle_mem (A : Set (List Bool))).preprocess htail
      have hcomb := ((hnonempty.prod hhead).computableInPolyTimeWithOracle A).prod (hvo.prod ha)
      have hpost : ComputableInPolyTime
          (fun x : (Bool × Bool) × (Bool × Bool) =>
            if x.1.1 then (if x.1.2 then x.2.2 else x.2.1) else false)
          (encPair (encPair encBool encBool) (encPair encBool encBool)) encBool := by
        have hx1 := ComputableInPolyTime.fst (encPair encBool encBool) (encPair encBool encBool)
        have hx2 := ComputableInPolyTime.snd (encPair encBool encBool) (encPair encBool encBool)
        exact ComputableInPolyTime.ite' hx1.fst'
          (ComputableInPolyTime.ite' hx1.snd' hx2.snd' hx2.fst')
          (ComputableInPolyTime.const false)
      have hres := hcomb.map hpost
      refine Eq.mp ?_ hres
      congr 1
      funext ⟨q, w⟩
      cases q with
      | nil => rfl
      | cons b u =>
        cases b
        · simp [VOA]
        · simp only [VOA, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
            List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
          congr 1
    refine ⟨pO, VOA, hVOA, fun w => ?_⟩
    cases w with
    | nil =>
      change False ↔ _
      simp [VOA]
    | cons b u =>
      cases b with
      | false =>
        have hle : pO.eval u.length ≤ pO.eval (u.length + 1) := poly_eval_mono pO (Nat.le_succ _)
        change u ∈ O ↔ ∃ w : List Bool, w.length = pO.eval (u.length + 1) ∧
          VO (u, w.take (pO.eval u.length)) = true
        rw [hOver u]
        constructor
        · rintro ⟨z, hzLen, hzOk⟩
          refine ⟨z ++ List.replicate (pO.eval (u.length + 1) - pO.eval u.length) false,
            by simp [hzLen, encBits_apply]; omega, ?_⟩
          have hzLen' : z.length = pO.eval u.length := by simpa [encBits_apply] using hzLen
          rw [List.take_left' hzLen']
          exact hzOk
        · rintro ⟨z, hzLen, hzOk⟩
          refine ⟨z.take (pO.eval u.length), ?_, hzOk⟩
          rw [List.length_take, hzLen, Nat.min_eq_left hle, encBits_apply]
      | true =>
        change u ∈ (A : Set (List Bool)) ↔ ∃ w : List Bool, w.length = pO.eval (u.length + 1) ∧
          decide (u ∈ (A : Set (List Bool))) = true
        simp only [decide_eq_true_eq]
        exact ⟨fun hu => ⟨List.replicate (pO.eval (u.length + 1)) false, List.length_replicate, hu⟩,
          fun ⟨_, _, hu⟩ => hu⟩
  have hO_to_OA : PolyTimeReducible encBits encBits O OA :=
    ⟨fun w => false :: w,
      (ComputableInPolyTime.const [false]).bitsAppend ComputableInPolyTime.id',
      fun _ => Iff.rfl⟩
  have hA_to_OA : PolyTimeReducible encBits encBits (A : Set (List Bool)) OA :=
    ⟨fun w => true :: w,
      (ComputableInPolyTime.const [true]).bitsAppend ComputableInPolyTime.id',
      fun _ => Iff.rfl⟩
  have hB : ComputableInPolyTimeWithOracle OA B (encPair encOracleCircuitInst encBits) encBits := by
    have hinvertOA : ComputableInPolyTimeWithOracle OA invert
        (encPair encOracleCircuitInst encBits) encBits :=
      computableInPolyTimeWithOracle_of_polyTimeReducible hO_to_OA hinvert
    have hevA_OA : ComputableInPolyTimeWithOracle OA
        (fun p : OracleCircuitInst × List Bool => evalOracleInst A p.1 [])
        (encPair encOracleCircuitInst encBits) encBits :=
      computableInPolyTimeWithOracle_of_polyTimeReducible hA_to_OA
        ((computableInPolyTimeWithOracle_evalOracleInst A
          (ComputableInPolyTime.id'.computableInPolyTimeWithOracle A)
          ((ComputableInPolyTime.const []).computableInPolyTimeWithOracle A)).preprocess
          (ComputableInPolyTime.fst encOracleCircuitInst encBits))
    have hinvTr := hinvertOA.preprocess
      ((computableInPolyTime_truncateToSuccOracle.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
    have hcomb := (ComputableInPolyTime.id'.computableInPolyTimeWithOracle OA).prod
      (hevA_OA.prod hinvTr)
    have hpost : ComputableInPolyTime
        (fun x : (OracleCircuitInst × List Bool) × (List Bool × List Bool) =>
          let c := x.1.1
          if c.1.1 < c.1.2 then
            if c.1.1 = 0 then (!x.2.1.headD false) :: x.2.1.tail
            else x.2.2 ++ List.replicate (c.1.2 - (c.1.1 + 1)) false
          else [])
        (encPair (encPair encOracleCircuitInst encBits) (encPair encBits encBits)) encBits := by
      let encX := encPair (encPair encOracleCircuitInst encBits) (encPair encBits encBits)
      have hx1 := ComputableInPolyTime.fst (encPair encOracleCircuitInst encBits)
        (encPair encBits encBits)
      have hx2 := ComputableInPolyTime.snd (encPair encOracleCircuitInst encBits)
        (encPair encBits encBits)
      have hc := hx1.fst'
      have hn := (computableInPolyTime_oracleCircuitInst_parts.comp hc).fst'.fst'
      have hm := (computableInPolyTime_oracleCircuitInst_parts.comp hc).fst'.snd'
      have hlt := ComputableInPolyTime.unary_lt.comp (hn.prod hm)
      have hn0 := ComputableInPolyTime.unary_beq hn (ComputableInPolyTime.const 0)
      have hflipHead : ComputableInPolyTime
          (fun x : (OracleCircuitInst × List Bool) × (List Bool × List Bool) =>
            [!x.2.1.headD false]) encX encBits := by
        have hhd := ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.bitsGetDWithInput hx2.fst' (ComputableInPolyTime.const 0) false)
        have h1 := ComputableInPolyTime.ite' hhd
          (ComputableInPolyTime.const (encOut := encBits) [true])
          (ComputableInPolyTime.const (encOut := encBits) [false])
        refine h1.of_enc_eq fun x => congrArg encBits ?_
        rcases x with ⟨x1, x21, x22⟩
        cases x21 with
        | nil => rfl
        | cons b bs => cases b <;> rfl
      have htail : ComputableInPolyTime
          (fun x : (OracleCircuitInst × List Bool) × (List Bool × List Bool) => x.2.1.tail)
          encX encBits := by
        have hd := ComputableInPolyTime.bitsDropWithInput hx2.fst' (ComputableInPolyTime.const 1)
        refine hd.of_enc_eq fun x => congrArg encBits ?_
        cases x.2.1 <;> rfl
      have hcase0 := hflipHead.bitsAppend htail
      have hpadLen := ComputableInPolyTime.unary_sub' hm
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))
      have hcase1 := hx2.snd'.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hpadLen)
      have hall := ComputableInPolyTime.ite' hlt
        (ComputableInPolyTime.ite' hn0 hcase0 hcase1) (ComputableInPolyTime.const [])
      refine hall.of_enc_eq fun x => congrArg encBits ?_
      dsimp only [Function.comp_apply]
      by_cases h1 : x.1.1.1.1 < x.1.1.1.2
      · by_cases h0 : x.1.1.1.1 = 0 <;> simp [h1, h0]
      · simp [h1]
    exact hcomb.map hpost
  refine hRprep.postProcess hOA_NP hB fun c y hy hnm => ?_
  dsimp only [B]
  simp only [hnm, ↓reduceIte]
  by_cases h0 : c.1.1 = 0
  · simp only [h0, ↓reduceIte]
    have hvLen : (evalOracleInst A c []).length = c.1.2 := length_evalOracleInst A c []
    have hpos : 0 < c.1.2 := by omega
    cases hv : evalOracleInst A c [] with
    | nil => rw [hv, List.length_nil] at hvLen; omega
    | cons b bs =>
      refine ⟨by rw [hv] at hvLen; simpa only [List.headD_cons, List.tail_cons, List.length_cons]
          using hvLen, fun x hx => ?_⟩
      have hof : List.ofFn x = [] := List.eq_nil_of_length_eq_zero (by simp [h0])
      have hev := evalOracleInst_ofFn A c x
      rw [hof, hv] at hev
      rw [← hev] at hx
      simp only [List.headD_cons, List.tail_cons, List.cons.injEq] at hx
      cases b <;> simp at hx
  · simp only [h0, ↓reduceIte]
    have hn1 : 1 ≤ c.1.1 := Nat.pos_of_ne_zero h0
    have htrArity : (truncateToSuccOracle c).1 = (c.1.1, c.1.1 + 1) := by
      simp [truncateToSuccOracle, hnm]
    have hniY : IsOracleNonImage A (stretch (truncateToSuccOracle c)).2 y := hy hn1 hnm
    have hniZ := hni (truncateToSuccOracle c) (by rw [htrArity]) y hniY
    obtain ⟨hzLen, hzMiss⟩ := hniZ
    have hzLen' : (invert (truncateToSuccOracle c, y)).length = c.1.1 + 1 := by
      rw [htrArity] at hzLen; exact hzLen
    refine ⟨by simp [hzLen']; omega, fun x hx => ?_⟩
    have htake : (List.ofFn (c.2.eval (oracleInterpretation A) x)).take (c.1.1 + 1) =
        invert (truncateToSuccOracle c, y) := by
      rw [hx, List.take_left' hzLen']
    have htr1 : (truncateToSuccOracle c).1.1 = c.1.1 := by
      simpa using congrArg Prod.fst htrArity
    let x' : Fin (truncateToSuccOracle c).1.1 → Bool := fun i => x (Fin.cast htr1 i)
    have htrEval : List.ofFn ((truncateToSuccOracle c).2.eval (oracleInterpretation A) x') =
        (List.ofFn (c.2.eval (oracleInterpretation A) x)).take (c.1.1 + 1) := by
      have htrDef : truncateToSuccOracle c =
          ⟨(c.1.1, c.1.1 + 1),
            (Circuit.wiring oracleSignature (Fin.castLE (Nat.succ_le_of_lt hnm))).comp c.2⟩ := by
        simp only [truncateToSuccOracle, hnm, ↓reduceDIte]
      have hcastX : List.ofFn x' = List.ofFn x := by
        refine List.ext_getElem (by simp [htr1]) fun i hi₁ hi₂ => ?_
        simp [x']
      have hof := evalOracleInst_ofFn A (truncateToSuccOracle c) x'
      rw [hcastX] at hof
      rw [← hof, htrDef, evalOracleInst_ofFn]
      refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
      simp only [List.getElem_ofFn, Circuit.eval_comp, Circuit.eval_wiring, List.getElem_take]
      rfl
    exact hzMiss x' (htrEval.trans htake)

/-- **Corollary `cor:main` / Theorem 1 (unrelativized, general `n < m`)**
(`ECCC_4_4_2024.tex:77-79, 704-706`): there is a single-valued `FS_2P` algorithm solving
`Avoid` for all expanding De Morgan circuits `C : {0,1}^n → {0,1}^m` (`n < m`). -/
theorem singleValuedFS2P_avoid :
    SingleValuedFS2P encCircuitInst avoidSearch := by
  obtain ⟨ℓ, V, hV, hspec⟩ := singleValuedFS2POracle_avoid (0 : Language Bool)
  obtain ⟨ℓ', hℓ'⟩ := exists_polynomial_eval_length_le_of_pt computableInPolyTime_toOracleInst ℓ
  let V' : CircuitInst × (List Bool × List Bool) → List Bool := fun q =>
    V (q.1.toOracleInst, (q.2.1.take (ℓ.eval (encOracleCircuitInst q.1.toOracleInst).length),
      q.2.2.take (ℓ.eval (encOracleCircuitInst q.1.toOracleInst).length)))
  have hV' :
      ComputableInPolyTime V' (encPair encCircuitInst (encPair encBits encBits)) encBits := by
    have hc := computableInPolyTime_toOracleInst.comp
      (ComputableInPolyTime.fst encCircuitInst (encPair encBits encBits))
    have hP1 := (ComputableInPolyTime.snd encCircuitInst (encPair encBits encBits)).fst'
    have hP2 := (ComputableInPolyTime.snd encCircuitInst (encPair encBits encBits)).snd'
    have hlen := (ComputableInPolyTime.unary_eval ℓ).comp
      (ComputableInPolyTime.length_bits_comp hc.encoding_comp)
    have hVplain := hV.computableInPolyTime
      (by change (∅ : Set (List Bool)) ∈ P encBits; exact empty_mem_P)
    exact hVplain.comp
      (hc.prod ((ComputableInPolyTime.bitsTakeWithInput hP1 hlen).prod
        (ComputableInPolyTime.bitsTakeWithInput hP2 hlen)))
  refine ⟨ℓ', V', hV', fun c => ?_⟩
  obtain ⟨y, ⟨⟨π₁, hπ₁, hall₁⟩, ⟨π₂, hπ₂, hall₂⟩⟩, hR⟩ := hspec c.toOracleInst
  have hle := hℓ' c
  refine ⟨y, ⟨?_, ?_⟩, fun hnm =>
    (isOracleNonImage_mapOp_toOracle (0 : Language Bool) c.2 y).mp (hR hnm)⟩
  · refine ⟨π₁ ++ List.replicate (ℓ'.eval (encCircuitInst c).length - π₁.length) false,
      by simp; omega, fun q₂ hq₂ => ?_⟩
    have ht1 : (π₁ ++ List.replicate
        (ℓ'.eval (encCircuitInst c).length - π₁.length) false).take
        (ℓ.eval (encOracleCircuitInst c.toOracleInst).length) = π₁ := by
      rw [← hπ₁]; exact List.take_left' rfl
    have ht2 : (q₂.take (ℓ.eval (encOracleCircuitInst c.toOracleInst).length)).length =
        ℓ.eval (encOracleCircuitInst c.toOracleInst).length := by
      rw [List.length_take, hq₂]; exact Nat.min_eq_left hle
    simpa only [V', ht1] using hall₁ _ ht2
  · refine ⟨π₂ ++ List.replicate (ℓ'.eval (encCircuitInst c).length - π₂.length) false,
      by simp; omega, fun q₁ hq₁ => ?_⟩
    have ht2 : (π₂ ++ List.replicate
        (ℓ'.eval (encCircuitInst c).length - π₂.length) false).take
        (ℓ.eval (encOracleCircuitInst c.toOracleInst).length) = π₂ := by
      rw [← hπ₂]; exact List.take_left' rfl
    have ht1 : (q₁.take (ℓ.eval (encOracleCircuitInst c.toOracleInst).length)).length =
        ℓ.eval (encOracleCircuitInst c.toOracleInst).length := by
      rw [List.length_take, hq₁]; exact Nat.min_eq_left hle
    simpa only [V', ht2] using hall₂ _ ht1

/-- **Theorem 1 / Corollary `cor:main` (relativized, `n → n + 1` specialization)**
(`ECCC_4_4_2024.tex:77-79, 704-706`). -/
theorem singleValuedFS2POracle_avoid_succ (A : Language Bool) :
    SingleValuedFS2POracle (A : Set (List Bool)) encOracleCircuitInst
      (fun c y => c.1.2 = c.1.1 + 1 → IsOracleNonImage A c.2 y) := by
  obtain ⟨ℓ, V, hV, hspec⟩ := singleValuedFS2POracle_avoid A
  exact ⟨ℓ, V, hV, fun c =>
    let ⟨y, hout, hni⟩ := hspec c
    ⟨y, hout, fun h => hni (by omega)⟩⟩

/-- **Theorem 1 / Corollary `cor:main` (unrelativized, `n → n + 1` specialization)**
(`ECCC_4_4_2024.tex:77-79, 704-706`). -/
theorem singleValuedFS2P_avoid_succ :
    SingleValuedFS2P encCircuitInst
      (fun c y => c.1.2 = c.1.1 + 1 → IsNonImage c.2 y) := by
  obtain ⟨ℓ, V, hV, hspec⟩ := singleValuedFS2P_avoid
  exact ⟨ℓ, V, hV, fun c =>
    let ⟨y, hout, hni⟩ := hspec c
    ⟨y, hout, fun h => hni (by omega)⟩⟩

end Papers.arxiv_2310_17762
