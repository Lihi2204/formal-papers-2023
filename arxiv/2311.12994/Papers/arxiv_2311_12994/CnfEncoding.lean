module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Kilian Risse, "Sum-of-Squares
   Lower Bounds for the Minimum Circuit Size Problem", arXiv:2311.12994,
   https://arxiv.org/abs/2311.12994. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12994.CircuitEncoding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Razborov's 4-CNF Encoding of the Minimum Circuit Size Formula

This module formalizes the constant-width 4-CNF encoding `Circuit_s^CNF(f)` (clauses (24)–(35) of
Appendix A, `cnf-encoding.tex:1-103`) of Per Austrin and Kilian Risse, *"Sum-of-Squares Lower
Bounds for the Minimum Circuit Size Problem"* (arXiv:2311.12994), proving that every clause has
width at most `4` and that `{0, 1}`-satisfiability of `Circuit_s^CNF(f)` coincides with existence
of a size-`s` Boolean circuit computing `f`.

## Main definitions

* `Papers.«arxiv-2311.12994».CnfCircuitVar`: base and prefix-extension variables `IsInput^≤`,
  `IsGate^≤` (Appendix A).
* `Papers.«arxiv-2311.12994».cnfClausePoly`, `Papers.«arxiv-2311.12994».circuitCnfClauses`,
  `Papers.«arxiv-2311.12994».circuitCnfFormula`: width-`≤ 4` CNF clauses and polynomial system
  `Circuit_s^CNF(f)` (Appendix A).

## Main results

* `Papers.«arxiv-2311.12994».circuitCnfClauses_width_le_four`: every clause has length `≤ 4`.
* `Papers.«arxiv-2311.12994».isTwinSatisfiable_circuitCnfFormula_iff`: exact `{0, 1}`-satisfiability
  equivalence with size-`s` Boolean circuits.

## References

* P. Austrin and K. Risse, *Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem*,
  arXiv:2311.12994, 2023, Appendix A.
* A. A. Razborov, *Lower bounds for the polynomial calculus*, Comput. Complex. **7** (1998),
  291–324.
-/

public section

namespace Papers.arxiv_2311_12994

open Cslib Cslib.Circuits MvPolynomial PaperLib PaperLib.ProofComplexity

/-! ### Appendix A: Razborov's 4-CNF Encoding `Circuit_s^CNF(f)` and Proposition A.1 -/

/-- Propositional variables of Razborov's 4-CNF encoding `Circuit_s^CNF(f)`
(`cnf-encoding.tex:8-13`): the base variables `CircuitVar n s` together with prefix extension
variables `IsInput^≤(v, a, i)` and `IsGate^≤(v, a, u)`. -/
inductive CnfCircuitVar (n s : ℕ) : Type
  /-- Original variable from `CircuitVar n s`. -/
  | base (w : CircuitVar n s)
  /-- Extension variable `IsInput^≤(v, a, i)` indicating connection to one of `x_0, …, x_i`. -/
  | isInputLE (v : Fin s) (a : Bool) (i : Fin n)
  /-- Extension variable `IsGate^≤(v, a, u)` indicating connection to one of `0, …, u < v`. -/
  | isGateLE (v : Fin s) (a : Bool) (u : Fin v.val)
  deriving DecidableEq, Fintype

/-- Polynomial translation `∏_{l ∈ cl} (1 - X l)` of a disjunctive clause `∨_{l ∈ cl} l`
(`cnf-encoding.tex:133-136`). -/
@[expose]
noncomputable def cnfClausePoly {V : Type*} (cl : List (Lit V)) : MvPolynomial (Lit V) ℝ :=
  (cl.map fun l ↦ (1 - X l : MvPolynomial (Lit V) ℝ)).prod

theorem cnfClausePoly_nil {V : Type*} : (cnfClausePoly [] : MvPolynomial (Lit V) ℝ) = 1 := rfl

theorem cnfClausePoly_cons {V : Type*} (l : Lit V) (cl : List (Lit V)) :
    cnfClausePoly (l :: cl) = (1 - X l) * cnfClausePoly cl := rfl

theorem cnfClausePoly_eq_prod {V : Type*} (cl : List (Lit V)) :
    cnfClausePoly cl = (cl.map fun l ↦ (1 - X l : MvPolynomial (Lit V) ℝ)).prod := rfl

/-- Positive base-variable literal in `Circuit_s^CNF(f)`. -/
@[expose]
def posB {n s : ℕ} (w : CircuitVar n s) : Lit (CnfCircuitVar n s) := Lit.pos (.base w)

theorem posB_eq_pos {n s : ℕ} (w : CircuitVar n s) : posB w = Lit.pos (.base w) := rfl

/-- Negated base-variable literal in `Circuit_s^CNF(f)`. -/
@[expose]
def negB {n s : ℕ} (w : CircuitVar n s) : Lit (CnfCircuitVar n s) := Lit.neg (.base w)

theorem negB_eq_neg {n s : ℕ} (w : CircuitVar n s) : negB w = Lit.neg (.base w) := rfl

/-- Width-`≤ 4` CNF clauses encoding axioms (24)–(35) of `Circuit_s^CNF(f)`
(`cnf-encoding.tex:18-96`), including the boundary unit clauses forbidding `IsFromGate` at gate `0`,
forbidding `IsFromInput` when `n = 0`, and emitting the empty clause `[]` when `s = 0`. -/
@[expose]
noncomputable def circuitCnfClauses {n : ℕ} (s : ℕ) (f : BitString n → Bool) :
    List (List (Lit (CnfCircuitVar n s))) :=
  let gates : List (Fin s) := List.finRange s
  let wires : List Bool := [false, true]
  let inputs : List (Fin n) := List.finRange n
  let alphas : List (BitString n) := Finset.univ.toList
  -- (24) Exactly one wire source kind (+ boundary `v = 0`, `n = 0`)
  (gates.flatMap fun v ↦ wires.flatMap fun a ↦
    [[posB (.isFromConst v a), posB (.isFromInput v a), posB (.isFromGate v a)],
     [negB (.isFromConst v a), negB (.isFromInput v a)],
     [negB (.isFromInput v a), negB (.isFromGate v a)],
     [negB (.isFromConst v a), negB (.isFromGate v a)]]) ++
  (gates.flatMap fun v ↦ if v.val = 0 then wires.map fun a ↦ [negB (.isFromGate v a)] else []) ++
  (if n = 0 then gates.flatMap fun v ↦ wires.map fun a ↦ [negB (.isFromInput v a)] else []) ++
  -- (25) Exactly one gate operation
  (gates.flatMap fun v ↦
    [[posB (.isNeg v), posB (.isOr v), posB (.isAnd v)],
     [negB (.isNeg v), negB (.isOr v)],
     [negB (.isOr v), negB (.isAnd v)],
     [negB (.isNeg v), negB (.isAnd v)]]) ++
  -- (26) `ax:input-cnf`: `IsInput^≤(v, a, n - 1)`, pairwise `¬(IsInput i ∧ IsInput j)`, and ladder
  (if hn : 0 < n then
    gates.flatMap fun v ↦ wires.map fun a ↦
      [Lit.pos (.isInputLE v a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)]
   else []) ++
  (gates.flatMap fun v ↦ wires.flatMap fun a ↦ inputs.flatMap fun i ↦ inputs.flatMap fun j ↦
    if i < j then [[negB (.isInput v a i), negB (.isInput v a j)]] else []) ++
  (gates.flatMap fun v ↦ wires.flatMap fun a ↦ inputs.flatMap fun i ↦
    if hi : 0 < i.val then
      let prev : Fin n := ⟨i.val - 1, (Nat.sub_lt hi Nat.one_pos).trans i.isLt⟩
      [[Lit.neg (.isInputLE v a i), Lit.pos (.isInputLE v a prev), posB (.isInput v a i)],
       [Lit.pos (.isInputLE v a i), Lit.neg (.isInputLE v a prev)],
       [Lit.pos (.isInputLE v a i), negB (.isInput v a i)]]
    else
      [[Lit.neg (.isInputLE v a i), posB (.isInput v a i)],
       [Lit.pos (.isInputLE v a i), negB (.isInput v a i)]]) ++
  -- (27) `ax:gate-cnf`: `IsGate^≤(v, a, v - 1)`, pairwise `¬(IsGate u ∧ IsGate u')`, and ladder
  (gates.flatMap fun v ↦ if hv : 0 < v.val then
    wires.map fun a ↦ [Lit.pos (.isGateLE v a ⟨v.val - 1, Nat.sub_lt hv Nat.one_pos⟩)]
   else []) ++
  (gates.flatMap fun v ↦ wires.flatMap fun a ↦
    (List.finRange v.val).flatMap fun u ↦ (List.finRange v.val).flatMap fun u' ↦
      if u < u' then [[negB (.isGate v a u), negB (.isGate v a u')]] else []) ++
  (gates.flatMap fun (v : Fin s) ↦ wires.flatMap fun a ↦
    (List.finRange v.val).flatMap fun (u : Fin v.val) ↦
    if hu : 0 < u.val then
      let prev : Fin v.val := ⟨u.val - 1, (Nat.sub_lt hu Nat.one_pos).trans u.isLt⟩
      [[Lit.neg (.isGateLE v a u), Lit.pos (.isGateLE v a prev), posB (.isGate v a u)],
       [Lit.pos (.isGateLE v a u), Lit.neg (.isGateLE v a prev)],
       [Lit.pos (.isGateLE v a u), negB (.isGate v a u)]]
    else
      [[Lit.neg (.isGateLE v a u), posB (.isGate v a u)],
       [Lit.pos (.isGateLE v a u), negB (.isGate v a u)]]) ++
  -- (28) `IsFromConst(v, a) → (In_α(v, a) ≡ ConstantValue(v, a))`
  (alphas.flatMap fun α ↦ gates.flatMap fun v ↦ wires.flatMap fun a ↦
    [[negB (.isFromConst v a), negB (.inWire α v a), posB (.constVal v a)],
     [negB (.isFromConst v a), posB (.inWire α v a), negB (.constVal v a)]]) ++
  -- (29) `IsFromInput(v, a) ∧ IsInput(v, a, i) → (In_α(v, a) ≡ α_i)`
  (alphas.flatMap fun α ↦ gates.flatMap fun v ↦ wires.flatMap fun a ↦ inputs.map fun i ↦
    [negB (.isFromInput v a), negB (.isInput v a i),
     if α i then posB (.inWire α v a) else negB (.inWire α v a)]) ++
  -- (30) `IsFromGate(v, a) ∧ IsGate(v, a, u) → (In_α(v, a) ≡ Out_α(u))` (width 4)
  (alphas.flatMap fun α ↦ gates.flatMap fun v ↦ wires.flatMap fun a ↦
    (List.finRange v.val).flatMap fun u ↦
      let u' : Fin s := ⟨u.val, u.isLt.trans v.isLt⟩
      [[negB (.isFromGate v a), negB (.isGate v a u), negB (.inWire α v a), posB (.outWire α u')],
       [negB (.isFromGate v a), negB (.isGate v a u), posB (.inWire α v a), negB (.outWire α u')]])
  ++
  -- (31) `IsNeg(v) → (Out_α(v) ≡ ¬In_α(v, 1))`
  (alphas.flatMap fun α ↦ gates.flatMap fun v ↦
    [[negB (.isNeg v), negB (.outWire α v), negB (.inWire α v false)],
     [negB (.isNeg v), posB (.outWire α v), posB (.inWire α v false)]]) ++
  -- (32) `IsOr(v) → (Out_α(v) ≡ In_α(v, 1) ∨ In_α(v, 2))` (width ≤ 4)
  (alphas.flatMap fun α ↦ gates.flatMap fun v ↦
    [[negB (.isOr v), negB (.outWire α v), posB (.inWire α v false), posB (.inWire α v true)],
     [negB (.isOr v), posB (.outWire α v), negB (.inWire α v false)],
     [negB (.isOr v), posB (.outWire α v), negB (.inWire α v true)]]) ++
  -- (33) `IsAnd(v) → (Out_α(v) ≡ In_α(v, 1) ∧ In_α(v, 2))` (width ≤ 4)
  (alphas.flatMap fun α ↦ gates.flatMap fun v ↦
    [[negB (.isAnd v), posB (.outWire α v), negB (.inWire α v false), negB (.inWire α v true)],
     [negB (.isAnd v), negB (.outWire α v), posB (.inWire α v false)],
     [negB (.isAnd v), negB (.outWire α v), posB (.inWire α v true)]]) ++
  -- (34) `Out_α(s) ≡ f(α)` (or `[]` when `s = 0`)
  (if hs : 0 < s then
    alphas.map fun α ↦
      let out := CircuitVar.outWire α ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
      [if f α then posB out else negB out]
   else [[]])

/-- Polynomial system encoding Razborov's 4-CNF formula `Circuit_s^CNF(f)` (`cnf-encoding.tex:95-96,
133-136`), including all twin Boolean and complementation axioms over `CnfCircuitVar n s`. -/
@[expose]
noncomputable def circuitCnfFormula {n : ℕ} (s : ℕ) (f : BitString n → Bool) :
    List (MvPolynomial (Lit (CnfCircuitVar n s)) ℝ) :=
  (circuitCnfClauses s f).map cnfClausePoly ++ twinBoolAxioms (CnfCircuitVar n s)

theorem circuitCnfFormula_eq_append {n : ℕ} (s : ℕ) (f : BitString n → Bool) :
    circuitCnfFormula s f =
      (circuitCnfClauses s f).map cnfClausePoly ++ twinBoolAxioms (CnfCircuitVar n s) := rfl

theorem circuitCnfClauses_eq_append {n : ℕ} (s : ℕ) (f : BitString n → Bool) :
    circuitCnfClauses s f =
      let gates : List (Fin s) := List.finRange s
      let wires : List Bool := [false, true]
      let inputs : List (Fin n) := List.finRange n
      let alphas : List (BitString n) := Finset.univ.toList
      (gates.flatMap fun v ↦ wires.flatMap fun a ↦
        [[posB (.isFromConst v a), posB (.isFromInput v a), posB (.isFromGate v a)],
         [negB (.isFromConst v a), negB (.isFromInput v a)],
         [negB (.isFromInput v a), negB (.isFromGate v a)],
         [negB (.isFromConst v a), negB (.isFromGate v a)]]) ++
      (gates.flatMap fun v ↦ if v.val = 0 then wires.map fun a ↦ [negB (.isFromGate v a)] else [])
      ++ (if n = 0 then gates.flatMap fun v ↦ wires.map fun a ↦ [negB (.isFromInput v a)] else [])
      ++ (gates.flatMap fun v ↦
        [[posB (.isNeg v), posB (.isOr v), posB (.isAnd v)],
         [negB (.isNeg v), negB (.isOr v)],
         [negB (.isOr v), negB (.isAnd v)],
         [negB (.isNeg v), negB (.isAnd v)]]) ++
      (if hn : 0 < n then
        gates.flatMap fun v ↦ wires.map fun a ↦
          [Lit.pos (.isInputLE v a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)]
       else []) ++
      (gates.flatMap fun v ↦ wires.flatMap fun a ↦ inputs.flatMap fun i ↦ inputs.flatMap fun j ↦
        if i < j then [[negB (.isInput v a i), negB (.isInput v a j)]] else []) ++
      (gates.flatMap fun v ↦ wires.flatMap fun a ↦ inputs.flatMap fun i ↦
        if hi : 0 < i.val then
          let prev : Fin n := ⟨i.val - 1, (Nat.sub_lt hi Nat.one_pos).trans i.isLt⟩
          [[Lit.neg (.isInputLE v a i), Lit.pos (.isInputLE v a prev), posB (.isInput v a i)],
           [Lit.pos (.isInputLE v a i), Lit.neg (.isInputLE v a prev)],
           [Lit.pos (.isInputLE v a i), negB (.isInput v a i)]]
        else
          [[Lit.neg (.isInputLE v a i), posB (.isInput v a i)],
           [Lit.pos (.isInputLE v a i), negB (.isInput v a i)]]) ++
      (gates.flatMap fun v ↦ if hv : 0 < v.val then
        wires.map fun a ↦ [Lit.pos (.isGateLE v a ⟨v.val - 1, Nat.sub_lt hv Nat.one_pos⟩)]
       else []) ++
      (gates.flatMap fun v ↦ wires.flatMap fun a ↦
        (List.finRange v.val).flatMap fun u ↦ (List.finRange v.val).flatMap fun u' ↦
          if u < u' then [[negB (.isGate v a u), negB (.isGate v a u')]] else []) ++
      (gates.flatMap fun (v : Fin s) ↦ wires.flatMap fun a ↦
        (List.finRange v.val).flatMap fun (u : Fin v.val) ↦
        if hu : 0 < u.val then
          let prev : Fin v.val := ⟨u.val - 1, (Nat.sub_lt hu Nat.one_pos).trans u.isLt⟩
          [[Lit.neg (.isGateLE v a u), Lit.pos (.isGateLE v a prev), posB (.isGate v a u)],
           [Lit.pos (.isGateLE v a u), Lit.neg (.isGateLE v a prev)],
           [Lit.pos (.isGateLE v a u), negB (.isGate v a u)]]
        else
          [[Lit.neg (.isGateLE v a u), posB (.isGate v a u)],
           [Lit.pos (.isGateLE v a u), negB (.isGate v a u)]]) ++
      (alphas.flatMap fun α ↦ gates.flatMap fun v ↦ wires.flatMap fun a ↦
        [[negB (.isFromConst v a), negB (.inWire α v a), posB (.constVal v a)],
         [negB (.isFromConst v a), posB (.inWire α v a), negB (.constVal v a)]]) ++
      (alphas.flatMap fun α ↦ gates.flatMap fun v ↦ wires.flatMap fun a ↦ inputs.map fun i ↦
        [negB (.isFromInput v a), negB (.isInput v a i),
         if α i then posB (.inWire α v a) else negB (.inWire α v a)]) ++
      (alphas.flatMap fun α ↦ gates.flatMap fun v ↦ wires.flatMap fun a ↦
        (List.finRange v.val).flatMap fun u ↦
          let u' : Fin s := ⟨u.val, u.isLt.trans v.isLt⟩
          [[negB (.isFromGate v a), negB (.isGate v a u), negB (.inWire α v a),
            posB (.outWire α u')],
           [negB (.isFromGate v a), negB (.isGate v a u), posB (.inWire α v a),
            negB (.outWire α u')]]) ++
      (alphas.flatMap fun α ↦ gates.flatMap fun v ↦
        [[negB (.isNeg v), negB (.outWire α v), negB (.inWire α v false)],
         [negB (.isNeg v), posB (.outWire α v), posB (.inWire α v false)]]) ++
      (alphas.flatMap fun α ↦ gates.flatMap fun v ↦
        [[negB (.isOr v), negB (.outWire α v), posB (.inWire α v false), posB (.inWire α v true)],
         [negB (.isOr v), posB (.outWire α v), negB (.inWire α v false)],
         [negB (.isOr v), posB (.outWire α v), negB (.inWire α v true)]]) ++
      (alphas.flatMap fun α ↦ gates.flatMap fun v ↦
        [[negB (.isAnd v), posB (.outWire α v), negB (.inWire α v false), negB (.inWire α v true)],
         [negB (.isAnd v), negB (.outWire α v), posB (.inWire α v false)],
         [negB (.isAnd v), negB (.outWire α v), posB (.inWire α v true)]]) ++
      (if hs : 0 < s then
        alphas.map fun α ↦
          let out := CircuitVar.outWire α ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
          [if f α then posB out else negB out]
       else [[]]) := rfl

/-- Every clause of `Circuit_s^CNF(f)` has width at most `4` (`cnf-encoding.tex:95-102`). -/
theorem circuitCnfClauses_width_le_four {n : ℕ} (s : ℕ) (f : BitString n → Bool) :
    ∀ cl ∈ circuitCnfClauses s f, cl.length ≤ 4 := by
  intro cl hcl
  simp only [circuitCnfClauses, List.mem_append] at hcl
  rcases hcl with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    | h) | h) | h) | h
  all_goals
    repeat' (first
      | (rw [List.mem_flatMap] at h; rcases h with ⟨_, _, h⟩)
      | (rw [List.mem_map] at h; rcases h with ⟨_, _, h⟩)
      | split_ifs at h
      | (rw [List.mem_cons] at h; rcases h with h | h)
      | (subst h; simp)
      | exact (List.not_mem_nil h).elim)

private theorem eval_cnfClausePoly_eq_zero_iff {V : Type*} (σ : V → Bool) (cl : List (Lit V)) :
    eval (boolPoint ℝ (Lit.evalBool σ)) (cnfClausePoly cl) = 0 ↔
      ∃ l ∈ cl, Lit.evalBool σ l = true := by
  induction cl with
  | nil => simp [cnfClausePoly]
  | cons l ls ih =>
    change eval (boolPoint ℝ (Lit.evalBool σ)) ((1 - X l) * cnfClausePoly ls) = 0 ↔ _
    rw [map_mul, mul_eq_zero, List.exists_mem_cons_iff, ih]
    refine or_congr ?_ Iff.rfl
    cases hl : Lit.evalBool σ l <;> simp [hl]

private theorem eval_circuitEvalAxioms {n : ℕ} (s : ℕ) (f : BitString n →
    Bool) (σ : CnfCircuitVar n s → Bool)
    (hcl : ∀ cl ∈ circuitCnfClauses s f, ∃ l ∈ cl, Lit.evalBool σ l = true)
    {p : MvPolynomial (Lit (CircuitVar n s)) ℝ} (hE : p ∈ circuitEvalAxioms n s) :
    eval (boolPoint ℝ (Lit.evalBool (fun w ↦ σ (.base w)))) p = 0 := by
  let τ : CircuitVar n s → Bool := fun w ↦ σ (.base w)
  have h1 : ∀ w, Lit.evalBool σ (posB w) = τ w := fun _ ↦ rfl
  have h0 : ∀ w, Lit.evalBool σ (negB w) = !(τ w) := fun _ ↦ rfl
  change eval (boolPoint ℝ (Lit.evalBool τ)) p = 0
  simp only [circuitEvalAxioms_eq_append, List.mem_append] at hE
  rcases hE with ((((h | h) | h) | h) | h) | h
  · obtain ⟨α, hα, hm1⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, hm2⟩ := List.mem_flatMap.mp hm1
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm2
    have c1 := hcl [negB (.isFromConst v a), negB (.inWire α v a), posB (.constVal v a)] (by
      simp only [circuitCnfClauses, List.mem_append]; left; left; left; left; left; left; right
      exact List.mem_flatMap.mpr ⟨α, hα, List.mem_flatMap.mpr ⟨v, hv,
        List.mem_flatMap.mpr ⟨a, ha, by simp⟩⟩⟩)
    have c2 := hcl [negB (.isFromConst v a), posB (.inWire α v a), negB (.constVal v a)] (by
      simp only [circuitCnfClauses, List.mem_append]; left; left; left; left; left; left; right
      exact List.mem_flatMap.mpr ⟨α, hα, List.mem_flatMap.mpr ⟨v, hv,
        List.mem_flatMap.mpr ⟨a, ha, by simp⟩⟩⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      h0, h1, map_mul, map_sub, eval_cvar] at c1 c2 ⊢
    cases b1 : τ (.isFromConst v a) <;> cases b2 : τ (.inWire α v a) <;>
      cases b3 : τ (.constVal v a) <;> simp [b1, b2, b3, bReal_eq_ite] at c1 c2 ⊢
  · obtain ⟨α, hα, hm1⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, hm2⟩ := List.mem_flatMap.mp hm1
    obtain ⟨a, ha, hm3⟩ := List.mem_flatMap.mp hm2
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm3
    have c := hcl [negB (.isFromInput v a), negB (.isInput v a i),
        if α i then posB (.inWire α v a) else negB (.inWire α v a)] (by
      simp only [circuitCnfClauses, List.mem_append]; left; left; left; left; left; right
      exact List.mem_flatMap.mpr ⟨α, hα, List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr
        ⟨a, ha, List.mem_map_of_mem hi⟩⟩⟩)
    cases b4 : α i
    · simp only [b4, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false, exists_eq_or_imp, exists_eq_left, h0, map_mul, map_sub, eval_cvar,
        eval_boolConst] at c ⊢
      cases b1 : τ (.isFromInput v a) <;> cases b2 : τ (.isInput v a i) <;>
        cases b3 : τ (.inWire α v a) <;> simp [b1, b2, b3, bReal_eq_ite] at c ⊢
    · simp only [b4, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, h0, h1, map_mul, map_sub, eval_cvar, eval_boolConst] at c ⊢
      cases b1 : τ (.isFromInput v a) <;> cases b2 : τ (.isInput v a i) <;>
        cases b3 : τ (.inWire α v a) <;> simp [b1, b2, b3, bReal_eq_ite] at c ⊢
  · obtain ⟨α, hα, hm1⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, hm2⟩ := List.mem_flatMap.mp hm1
    obtain ⟨a, ha, hm3⟩ := List.mem_flatMap.mp hm2
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm3
    set u' : Fin s := ⟨u.val, u.isLt.trans v.isLt⟩
    have c1 := hcl [negB (.isFromGate v a), negB (.isGate v a u), negB (.inWire α v a),
        posB (.outWire α u')] (by
      simp only [circuitCnfClauses, List.mem_append]; left; left; left; left; right
      exact List.mem_flatMap.mpr ⟨α, hα, List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr
        ⟨a, ha, List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_self⟩⟩⟩⟩)
    have c2 := hcl [negB (.isFromGate v a), negB (.isGate v a u), posB (.inWire α v a),
        negB (.outWire α u')] (by
      simp only [circuitCnfClauses, List.mem_append]; left; left; left; left; right
      exact List.mem_flatMap.mpr ⟨α, hα, List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr
        ⟨a, ha, List.mem_flatMap.mpr ⟨u, hu,
          List.mem_cons_of_mem _ List.mem_cons_self⟩⟩⟩⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      h0, h1, map_mul, map_sub, eval_cvar] at c1 c2 ⊢
    cases b1 : τ (.isFromGate v a) <;> cases b2 : τ (.isGate v a u) <;>
      cases b3 : τ (.inWire α v a) <;> cases b4 : τ (.outWire α u') <;>
      simp [b1, b2, b3, b4, bReal_eq_ite] at c1 c2 ⊢
  · obtain ⟨α, hα, hm1⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm1
    have c1 := hcl [negB (.isNeg v), negB (.outWire α v), negB (.inWire α v false)] (by
      simp only [circuitCnfClauses, List.mem_append]; left; left; left; right
      exact List.mem_flatMap.mpr ⟨α, hα, List.mem_flatMap.mpr ⟨v, hv, by simp⟩⟩)
    have c2 := hcl [negB (.isNeg v), posB (.outWire α v), posB (.inWire α v false)] (by
      simp only [circuitCnfClauses, List.mem_append]; left; left; left; right
      exact List.mem_flatMap.mpr ⟨α, hα, List.mem_flatMap.mpr ⟨v, hv, by simp⟩⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      h0, h1, map_mul, map_sub, eval_cvar, eval_cbar] at c1 c2 ⊢
    cases b1 : τ (.isNeg v) <;> cases b2 : τ (.outWire α v) <;>
      cases b3 : τ (.inWire α v false) <;> simp [b1, b2, b3, bReal_eq_ite] at c1 c2 ⊢
  · obtain ⟨α, hα, hm1⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm1
    have m32 : ∀ cl ∈ ([[negB (.isOr v), negB (.outWire α v), posB (.inWire α v false),
        posB (.inWire α v true)], [negB (.isOr v), posB (.outWire α v),
        negB (.inWire α v false)], [negB (.isOr v), posB (.outWire α v),
        negB (.inWire α v true)]] : List _), ∃ l ∈ cl, Lit.evalBool σ l = true :=
      fun cl hm ↦ hcl cl (by
        simp only [circuitCnfClauses, List.mem_append]; left; left; right
        exact List.mem_flatMap.mpr ⟨α, hα, List.mem_flatMap.mpr ⟨v, hv, hm⟩⟩)
    have c1 := m32 [negB (.isOr v), negB (.outWire α v), posB (.inWire α v false),
      posB (.inWire α v true)] (by simp)
    have c2 := m32 [negB (.isOr v), posB (.outWire α v), negB (.inWire α v false)] (by simp)
    have c3 := m32 [negB (.isOr v), posB (.outWire α v), negB (.inWire α v true)] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      h0, h1, map_mul, map_sub, map_one, eval_cvar, eval_cbar] at c1 c2 c3 ⊢
    cases b1 : τ (.isOr v) <;> cases b2 : τ (.outWire α v) <;>
      cases b3 : τ (.inWire α v false) <;> cases b4 : τ (.inWire α v true) <;>
      simp [b1, b2, b3, b4, bReal_eq_ite] at c1 c2 c3 ⊢
  · obtain ⟨α, hα, hm1⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm1
    have m33 : ∀ cl ∈ ([[negB (.isAnd v), posB (.outWire α v), negB (.inWire α v false),
        negB (.inWire α v true)], [negB (.isAnd v), negB (.outWire α v),
        posB (.inWire α v false)], [negB (.isAnd v), negB (.outWire α v),
        posB (.inWire α v true)]] : List _), ∃ l ∈ cl, Lit.evalBool σ l = true :=
      fun cl hm ↦ hcl cl (by
        simp only [circuitCnfClauses, List.mem_append]; left; right
        exact List.mem_flatMap.mpr ⟨α, hα, List.mem_flatMap.mpr ⟨v, hv, hm⟩⟩)
    have c1 := m33 [negB (.isAnd v), posB (.outWire α v), negB (.inWire α v false),
      negB (.inWire α v true)] (by simp)
    have c2 := m33 [negB (.isAnd v), negB (.outWire α v), posB (.inWire α v false)] (by simp)
    have c3 := m33 [negB (.isAnd v), negB (.outWire α v), posB (.inWire α v true)] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      h0, h1, map_mul, map_sub, eval_cvar] at c1 c2 c3 ⊢
    cases b1 : τ (.isAnd v) <;> cases b2 : τ (.outWire α v) <;>
      cases b3 : τ (.inWire α v false) <;> cases b4 : τ (.inWire α v true) <;>
      simp [b1, b2, b3, b4, bReal_eq_ite] at c1 c2 c3 ⊢

private theorem isTwinSatisfiable_circuitCnfFormula_of_encodedCircuit {n s : ℕ} (hs : 1 ≤ s)
    (C : EncodedCircuit n s) : IsTwinSatisfiable (circuitCnfFormula s C.eval) := by
  let σ : CnfCircuitVar n s → Bool
    | .base w => C.toAssign w
    | .isInputLE v a i => decide (∃ j : Fin n, j ≤ i ∧ C.toAssign (.isInput v a j) = true)
    | .isGateLE v a u => decide (∃ w : Fin v.val, w ≤ u ∧ C.toAssign (.isGate v a w) = true)
  refine ⟨σ, fun p hp ↦ ?_⟩
  simp only [circuitCnfFormula, List.mem_append] at hp
  rcases hp with hcl_mem | hbool
  · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hcl_mem
    rw [eval_cnfClausePoly_eq_zero_iff]
    have hin_uniq : ∀ (v : Fin s) (a : Bool) (hn : 0 < n),
        ∃ i₀ : Fin n, ∀ j : Fin n, C.toAssign (.isInput v a j) = decide (j = i₀) :=
      fun v a hn ↦ by
        cases hw : C.wire v a with
        | input i₀ => exact ⟨i₀, fun j ↦ by simp [EncodedCircuit.toAssign_eq_match, hw]⟩
        | _ => exact ⟨⟨0, hn⟩, fun j ↦ by simp [EncodedCircuit.toAssign_eq_match, hw, Fin.ext_iff]⟩
    have hgt_uniq : ∀ (v : Fin s) (a : Bool) (hv : 0 < v.val),
        ∃ u₀ : Fin v.val, ∀ w : Fin v.val, C.toAssign (.isGate v a w) = decide (w = u₀) :=
      fun v a hv ↦ by
        cases hw : C.wire v a with
        | gate u₀ => exact ⟨u₀, fun w ↦ by simp [EncodedCircuit.toAssign_eq_match, hw]⟩
        | _ => exact ⟨⟨0, hv⟩, fun w ↦ by simp [EncodedCircuit.toAssign_eq_match, hw, Fin.ext_iff]⟩
    have hex_le : ∀ {α : Type} [LE α] (x y : α), (∃ z ≤ y, z = x) ↔ x ≤ y :=
      fun x y ↦ ⟨fun ⟨_, hz, h⟩ ↦ h ▸ hz, fun h ↦ ⟨x, h, rfl⟩⟩
    simp only [circuitCnfClauses, List.mem_append] at hcl
    rcases hcl with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      | h) | h) | h) | h) | h
    · obtain ⟨v, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp hm1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hw : C.wire v a <;>
        rcases hm with rfl | rfl | rfl | rfl <;>
        simp [posB, negB, σ, EncodedCircuit.toAssign_eq_match, hw]
    · obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
      split_ifs at hm with hv0; swap; · nomatch hm
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
      cases hw : C.wire v a with
      | const _ => simp [negB, σ, EncodedCircuit.toAssign_eq_match, hw]
      | input _ => simp [negB, σ, EncodedCircuit.toAssign_eq_match, hw]
      | gate u => exact absurd u.isLt (by omega)
    · split_ifs at h with hn0; swap; · nomatch h
      obtain ⟨v, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm1
      cases hw : C.wire v a with
      | const _ => simp [negB, σ, EncodedCircuit.toAssign_eq_match, hw]
      | input i => exact absurd i.isLt (by omega)
      | gate _ => simp [negB, σ, EncodedCircuit.toAssign_eq_match, hw]
    · obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hop : C.op v <;>
        rcases hm with rfl | rfl | rfl | rfl <;>
        simp [posB, negB, σ, EncodedCircuit.toAssign_eq_match, hop]
    · split_ifs at h with hn; swap; · nomatch h
      obtain ⟨v, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm1
      obtain ⟨i₀, hi₀⟩ := hin_uniq v a hn
      simp only [List.mem_singleton, exists_eq_left, Lit.evalBool_pos, σ, hi₀, decide_eq_true_eq]
      exact ⟨i₀, Fin.le_def.mpr (show i₀.val ≤ n - 1 by have := i₀.isLt; omega), rfl⟩
    · obtain ⟨v, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨i, _, hm3⟩ := List.mem_flatMap.mp hm2
      obtain ⟨j, _, hm⟩ := List.mem_flatMap.mp hm3
      split_ifs at hm with hij; swap; · nomatch hm
      obtain rfl := List.mem_singleton.mp hm
      obtain ⟨i₀, hi₀⟩ := hin_uniq v a (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        negB, Lit.evalBool_neg, σ, hi₀]
      by_cases h1 : i = i₀
      · right; simp [show j ≠ i₀ by rw [← h1]; exact hij.ne']
      · left; simp [h1]
    · obtain ⟨v, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hm2
      obtain ⟨i₀, hi₀⟩ := hin_uniq v a (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
      have hle_iff : ∀ k : Fin n, σ (.isInputLE v a k) = decide (i₀ ≤ k) := fun k ↦ by
        simp [σ, hi₀]
      have hl1 : ∀ (x y : Fin n) (hy : 0 < y.val),
          (¬ x ≤ y ∨ x ≤ ⟨y.val - 1, (Nat.sub_lt hy Nat.one_pos).trans y.isLt⟩ ∨ y = x) ∧
          (x ≤ y ∨ ¬ x ≤ ⟨y.val - 1, (Nat.sub_lt hy Nat.one_pos).trans y.isLt⟩) ∧
          (x ≤ y ∨ ¬ y = x) := fun x y hy ↦
        ⟨by rw [Fin.le_def, Fin.le_def, Fin.ext_iff]; change ¬ x.val ≤ y.val ∨
            x.val ≤ y.val - 1 ∨ y.val = x.val; omega,
         by rw [Fin.le_def, Fin.le_def]; change x.val ≤ y.val ∨ ¬ x.val ≤ y.val - 1; omega,
         by rw [Fin.le_def, Fin.ext_iff]; omega⟩
      have hl0 : ∀ (x y : Fin n), ¬ 0 < y.val → (¬ x ≤ y ∨ y = x) ∧ (x ≤ y ∨ ¬ y = x) :=
        fun x y hy ↦ ⟨by rw [Fin.le_def, Fin.ext_iff]; omega,
          by rw [Fin.le_def, Fin.ext_iff]; omega⟩
      split_ifs at hm with hi
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        obtain ⟨t1, t2, t3⟩ := hl1 i₀ i hi
        rcases hm with rfl | rfl | rfl
        · simpa only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left, posB, negB, Lit.evalBool_pos, Lit.evalBool_neg, Bool.not_eq_true',
            hle_iff, decide_eq_true_eq, decide_eq_false_iff_not, σ, hi₀,
            hex_le] using t1
        · simpa only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left, Lit.evalBool_pos, Lit.evalBool_neg, Bool.not_eq_true', hle_iff,
            decide_eq_true_eq, decide_eq_false_iff_not] using t2
        · simpa only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left, negB, Lit.evalBool_pos, Lit.evalBool_neg, Bool.not_eq_true', hle_iff,
            σ, hi₀, decide_eq_true_eq, decide_eq_false_iff_not, hex_le] using t3
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        obtain ⟨t1, t2⟩ := hl0 i₀ i hi
        rcases hm with rfl | rfl
        · simpa only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left, posB, negB, Lit.evalBool_pos, Lit.evalBool_neg, Bool.not_eq_true',
            hle_iff, σ, hi₀, decide_eq_true_eq, decide_eq_false_iff_not,
            hex_le] using t1
        · simpa only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left, posB, negB, Lit.evalBool_pos, Lit.evalBool_neg, Bool.not_eq_true',
            hle_iff, σ, hi₀, decide_eq_true_eq, decide_eq_false_iff_not,
            hex_le] using t2
    · obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
      split_ifs at hm with hv; swap; · nomatch hm
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
      obtain ⟨u₀, hu₀⟩ := hgt_uniq v a hv
      simp only [List.mem_singleton, exists_eq_left, Lit.evalBool_pos, σ, hu₀, decide_eq_true_eq]
      exact ⟨u₀, Fin.le_def.mpr (show u₀.val ≤ v.val - 1 by have := u₀.isLt; omega), rfl⟩
    · obtain ⟨v, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨u, _, hm3⟩ := List.mem_flatMap.mp hm2
      obtain ⟨u', _, hm⟩ := List.mem_flatMap.mp hm3
      split_ifs at hm with hu; swap; · nomatch hm
      obtain rfl := List.mem_singleton.mp hm
      obtain ⟨u₀, hu₀⟩ := hgt_uniq v a (lt_of_le_of_lt (Nat.zero_le _) u'.isLt)
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        negB, Lit.evalBool_neg, σ, hu₀]
      by_cases h1 : u = u₀
      · right; simp [show u' ≠ u₀ by rw [← h1]; exact hu.ne']
      · left; simp [h1]
    · obtain ⟨v, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨u, _, hm⟩ := List.mem_flatMap.mp hm2
      obtain ⟨u₀, hu₀⟩ := hgt_uniq v a (lt_of_le_of_lt (Nat.zero_le _) u.isLt)
      have hle_iff : ∀ k : Fin v.val, σ (.isGateLE v a k) = decide (u₀ ≤ k) := fun k ↦ by
        simp [σ, hu₀]
      have hl1 : ∀ (x y : Fin v.val) (hy : 0 < y.val),
          (¬ x ≤ y ∨ x ≤ ⟨y.val - 1, (Nat.sub_lt hy Nat.one_pos).trans y.isLt⟩ ∨ y = x) ∧
          (x ≤ y ∨ ¬ x ≤ ⟨y.val - 1, (Nat.sub_lt hy Nat.one_pos).trans y.isLt⟩) ∧
          (x ≤ y ∨ ¬ y = x) := fun x y hy ↦
        ⟨by rw [Fin.le_def, Fin.le_def, Fin.ext_iff]; change ¬ x.val ≤ y.val ∨
            x.val ≤ y.val - 1 ∨ y.val = x.val; omega,
         by rw [Fin.le_def, Fin.le_def]; change x.val ≤ y.val ∨ ¬ x.val ≤ y.val - 1; omega,
         by rw [Fin.le_def, Fin.ext_iff]; omega⟩
      have hl0 : ∀ (x y : Fin v.val), ¬ 0 < y.val → (¬ x ≤ y ∨ y = x) ∧ (x ≤ y ∨ ¬ y = x) :=
        fun x y hy ↦ ⟨by rw [Fin.le_def, Fin.ext_iff]; omega,
          by rw [Fin.le_def, Fin.ext_iff]; omega⟩
      split_ifs at hm with hu
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        obtain ⟨t1, t2, t3⟩ := hl1 u₀ u hu
        rcases hm with rfl | rfl | rfl
        · simpa only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left, posB, negB, Lit.evalBool_pos, Lit.evalBool_neg, Bool.not_eq_true',
            hle_iff, decide_eq_true_eq, decide_eq_false_iff_not, σ, hu₀,
            hex_le] using t1
        · simpa only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left, Lit.evalBool_pos, Lit.evalBool_neg, Bool.not_eq_true', hle_iff,
            decide_eq_true_eq, decide_eq_false_iff_not] using t2
        · simpa only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left, negB, Lit.evalBool_pos, Lit.evalBool_neg, Bool.not_eq_true', hle_iff,
            σ, hu₀, decide_eq_true_eq, decide_eq_false_iff_not, hex_le] using t3
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        obtain ⟨t1, t2⟩ := hl0 u₀ u hu
        rcases hm with rfl | rfl
        · simpa only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left, posB, negB, Lit.evalBool_pos, Lit.evalBool_neg, Bool.not_eq_true',
            hle_iff, σ, hu₀, decide_eq_true_eq, decide_eq_false_iff_not,
            hex_le] using t1
        · simpa only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left, posB, negB, Lit.evalBool_pos, Lit.evalBool_neg, Bool.not_eq_true',
            hle_iff, σ, hu₀, decide_eq_true_eq, decide_eq_false_iff_not,
            hex_le] using t2
    · obtain ⟨α, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp hm2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> (
        cases hw : C.wire v a with
        | const b => cases b <;> simp [posB, negB, σ, EncodedCircuit.toAssign_eq_match,
            EncodedCircuit.evalWire_eq_match, hw]
        | input _ => simp [posB, negB, σ, EncodedCircuit.toAssign_eq_match, hw]
        | gate _ => simp [posB, negB, σ, EncodedCircuit.toAssign_eq_match, hw])
    · obtain ⟨α, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨a, _, hm3⟩ := List.mem_flatMap.mp hm2
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm3
      cases hw : C.wire v a with
      | const _ => simp [negB, σ, EncodedCircuit.toAssign_eq_match, hw]
      | input j =>
        by_cases hij : i = j
        · subst hij; cases hα : α i <;>
            simp [posB, negB, σ, EncodedCircuit.toAssign_eq_match,
              EncodedCircuit.evalWire_eq_match, hw, hα]
        · simp [negB, σ, EncodedCircuit.toAssign_eq_match, hw, hij]
      | gate _ => simp [negB, σ, EncodedCircuit.toAssign_eq_match, hw]
    · obtain ⟨α, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨a, _, hm3⟩ := List.mem_flatMap.mp hm2
      obtain ⟨u, _, hm⟩ := List.mem_flatMap.mp hm3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> (
        cases hw : C.wire v a with
        | const _ => simp [negB, σ, EncodedCircuit.toAssign_eq_match, hw]
        | input _ => simp [negB, σ, EncodedCircuit.toAssign_eq_match, hw]
        | gate u₀ =>
          by_cases hu : u = u₀
          · subst hu
            cases hev : C.evalGate α ⟨u.val, u.isLt.trans v.isLt⟩ <;>
              simp [posB, negB, σ, EncodedCircuit.toAssign_eq_match,
                EncodedCircuit.evalWire_eq_match, hw, hev]
          · simp [negB, σ, EncodedCircuit.toAssign_eq_match, hw, hu])
    · obtain ⟨α, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp hm1
      have hgv := C.evalGate_eq α v
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      by_cases hop : C.op v = .neg
      · rcases hm with rfl | rfl <;> (
          simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
            posB, negB, Lit.evalBool_pos, Lit.evalBool_neg, σ, EncodedCircuit.toAssign_eq_match,
              hgv, hop,
            EncGateOp.eval_eq_match]
          cases C.evalWire α v false <;> decide)
      · rcases hm with rfl | rfl <;>
          exact ⟨_, List.mem_cons_self, by simp [negB, σ, EncodedCircuit.toAssign_eq_match, hop]⟩
    · obtain ⟨α, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp hm1
      have hgv := C.evalGate_eq α v
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      by_cases hop : C.op v = .or
      · rcases hm with rfl | rfl | rfl <;> (
          simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
            posB, negB, Lit.evalBool_pos, Lit.evalBool_neg, σ, EncodedCircuit.toAssign_eq_match,
              hgv, hop,
            EncGateOp.eval_eq_match]
          cases C.evalWire α v false <;> cases C.evalWire α v true <;> decide)
      · rcases hm with rfl | rfl | rfl <;>
          exact ⟨_, List.mem_cons_self, by simp [negB, σ, EncodedCircuit.toAssign_eq_match, hop]⟩
    · obtain ⟨α, _, hm1⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp hm1
      have hgv := C.evalGate_eq α v
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      by_cases hop : C.op v = .and
      · rcases hm with rfl | rfl | rfl <;> (
          simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
            posB, negB, Lit.evalBool_pos, Lit.evalBool_neg, σ, EncodedCircuit.toAssign_eq_match,
              hgv, hop,
            EncGateOp.eval_eq_match]
          cases C.evalWire α v false <;> cases C.evalWire α v true <;> decide)
      · rcases hm with rfl | rfl | rfl <;>
          exact ⟨_, List.mem_cons_self, by simp [negB, σ, EncodedCircuit.toAssign_eq_match, hop]⟩
    · have hspos : 0 < s := by omega
      simp only [hspos, ↓reduceDIte] at h
      obtain ⟨α, _, rfl⟩ := List.mem_map.mp h
      simp only [List.mem_singleton, exists_eq_left, EncodedCircuit.eval_eq_dite, hspos,
        ↓reduceDIte]
      cases hc : C.evalGate α ⟨s - 1, Nat.sub_lt hspos Nat.one_pos⟩ <;>
        simp [posB, negB, σ, EncodedCircuit.toAssign_eq_match, hc]
  · exact eval_twinBoolAxioms_eq_zero σ hbool


/-- Exact `{0, 1}`-satisfiability equivalence for `Circuit_s^CNF(f)`: for `1 ≤ s`,
`Circuit_s^CNF(f)` is `{0, 1}`-satisfiable iff `f` is computed by an `EncodedCircuit n s`
(equivalently, iff `Circuit_s(f)` is `{0, 1}`-satisfiable). -/
theorem isTwinSatisfiable_circuitCnfFormula_iff {n s : ℕ} (hs : 1 ≤ s)
    (f : BitString n → Bool) :
    IsTwinSatisfiable (circuitCnfFormula s f) ↔ ∃ C : EncodedCircuit n s, C.eval = f := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hcl : ∀ cl ∈ circuitCnfClauses s f, ∃ l ∈ cl, Lit.evalBool σ l = true := fun cl h ↦
      (eval_cnfClausePoly_eq_zero_iff σ cl).mp
        (hσ (cnfClausePoly cl) (List.mem_append_left _ (List.mem_map_of_mem h)))
    let τ : CircuitVar n s → Bool := fun w ↦ σ (.base w)
    have h1 : ∀ w, Lit.evalBool σ (posB w) = τ w := fun _ ↦ rfl
    have h0 : ∀ w, Lit.evalBool σ (negB w) = !(τ w) := fun _ ↦ rfl
    -- Verify `SatisfiesTwin (circuitFormula s f) τ`
    refine ((isTwinSatisfiable_circuitFormula_iff f).mp ⟨τ, fun p hp ↦ ?_⟩).2
    have hsum1 : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (g : ι → Bool),
        (∃ i, g i = true) → (∀ i j, i < j → !(g i && g j) = true) →
        (∑ i : ι, bReal (g i)) - 1 = 0 := fun g ⟨i₀, hi₀⟩ hpair ↦ by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro j _ hne
        cases hj : g j
        · simp
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hpair j i₀ hlt; simp [hi₀, hj] at this
          · have := hpair i₀ j hgt; simp [hi₀, hj] at this
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    have hin_ex : 0 < n → ∀ (v : Fin s) (a : Bool), ∃ i : Fin n, τ (.isInput v a i) = true :=
      fun hn v a ↦ by
        have hstep : ∀ (k : ℕ) (hk : k < n),
            σ (.isInputLE v a ⟨k, hk⟩) = true → ∃ i : Fin n, τ (.isInput v a i) = true := by
          intro k; induction k with
          | zero =>
            intro hk htrue
            have h := hcl [Lit.neg (.isInputLE v a ⟨0, hk⟩), posB (.isInput v a ⟨0, hk⟩)] <| by
              simp only [circuitCnfClauses, List.mem_append]
              left; left; left; left; left; left; left; left; left; left; right
              exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
                ⟨a, by cases a <;> simp, List.mem_flatMap.mpr
                  ⟨⟨0, hk⟩, List.mem_finRange _, by simp⟩⟩⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
              Lit.evalBool_neg, htrue, Bool.not_true, Bool.false_eq_true, false_or, h1] at h
            exact ⟨⟨0, hk⟩, h⟩
          | succ k ih =>
            intro hk htrue
            have h := hcl [Lit.neg (.isInputLE v a ⟨k + 1, hk⟩),
                Lit.pos (.isInputLE v a ⟨k, by omega⟩), posB (.isInput v a ⟨k + 1, hk⟩)] <| by
              simp only [circuitCnfClauses, List.mem_append]
              left; left; left; left; left; left; left; left; left; left; right
              exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
                ⟨a, by cases a <;> simp, List.mem_flatMap.mpr
                  ⟨⟨k + 1, hk⟩, List.mem_finRange _, by simp⟩⟩⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
              Lit.evalBool_neg, Lit.evalBool_pos, htrue, Bool.not_true, Bool.false_eq_true,
              false_or, h1] at h
            rcases h with hprev | hcur
            · exact ih (by omega) hprev
            · exact ⟨⟨k + 1, hk⟩, hcur⟩
        have htop := hcl [Lit.pos (.isInputLE v a ⟨n - 1, by omega⟩)] <| by
          simp only [circuitCnfClauses, List.mem_append, hn, ↓reduceDIte]
          left; left; left; left; left; left; left; left; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
            List.mem_map_of_mem (by cases a <;> simp)⟩
        exact hstep (n - 1) (by omega)
          (by simpa only [List.mem_singleton, exists_eq_left, Lit.evalBool_pos] using htop)
    have hgt_ex : ∀ (v : Fin s), 0 < v.val → ∀ a : Bool,
        ∃ u : Fin v.val, τ (.isGate v a u) = true := fun v hv a ↦ by
      have hstep : ∀ (k : ℕ) (hk : k < v.val),
          σ (.isGateLE v a ⟨k, hk⟩) = true → ∃ u : Fin v.val, τ (.isGate v a u) = true := by
        intro k; induction k with
        | zero =>
          intro hk htrue
          have h := hcl [Lit.neg (.isGateLE v a ⟨0, hk⟩), posB (.isGate v a ⟨0, hk⟩)] <| by
            simp only [circuitCnfClauses, List.mem_append]
            left; left; left; left; left; left; left; right
            exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
              ⟨a, by cases a <;> simp, List.mem_flatMap.mpr ⟨⟨0, hk⟩, List.mem_finRange _,
                by simp⟩⟩⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
            Lit.evalBool_neg, htrue, Bool.not_true, Bool.false_eq_true, false_or, h1] at h
          exact ⟨⟨0, hk⟩, h⟩
        | succ k ih =>
          intro hk htrue
          have h := hcl [Lit.neg (.isGateLE v a ⟨k + 1, hk⟩),
              Lit.pos (.isGateLE v a ⟨k, by omega⟩), posB (.isGate v a ⟨k + 1, hk⟩)] <| by
            simp only [circuitCnfClauses, List.mem_append]
            left; left; left; left; left; left; left; right
            exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
              ⟨a, by cases a <;> simp, List.mem_flatMap.mpr ⟨⟨k + 1, hk⟩, List.mem_finRange _,
                by simp⟩⟩⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
            Lit.evalBool_neg, Lit.evalBool_pos, htrue, Bool.not_true, Bool.false_eq_true,
            false_or, h1] at h
          rcases h with hprev | hcur
          · exact ih (by omega) hprev
          · exact ⟨⟨k + 1, hk⟩, hcur⟩
      have htop := hcl [Lit.pos (.isGateLE v a ⟨v.val - 1, by omega⟩)] <| by
        simp only [circuitCnfClauses, List.mem_append]
        left; left; left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
          by simp only [hv, ↓reduceDIte]; exact List.mem_map_of_mem (by cases a <;> simp)⟩
      exact hstep (v.val - 1) (by omega)
        (by simpa only [List.mem_singleton, exists_eq_left, Lit.evalBool_pos] using htop)
    simp only [circuitFormula_eq_append, List.mem_append] at hp
    rcases hp with ((hS | hE) | hO) | hB
    · simp only [circuitStructAxioms_eq_append, List.mem_append] at hS
      rcases hS with ((((((h | h) | h) | h) | h) | h) | h) | h
      · obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
        obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm
        have c1 := hcl [posB (.isFromConst v a), posB (.isFromInput v a), posB (.isFromGate v a)]
          (by simp only [circuitCnfClauses, List.mem_append]; left; left; left; left; left; left
              left; left; left; left; left; left; left; left; left; left
              exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
                List.mem_flatMap.mpr ⟨a, ha', by simp⟩⟩)
        have c2 := hcl [negB (.isFromConst v a), negB (.isFromInput v a)]
          (by simp only [circuitCnfClauses, List.mem_append]; left; left; left; left; left; left
              left; left; left; left; left; left; left; left; left; left
              exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
                List.mem_flatMap.mpr ⟨a, ha', by simp⟩⟩)
        have c3 := hcl [negB (.isFromInput v a), negB (.isFromGate v a)]
          (by simp only [circuitCnfClauses, List.mem_append]; left; left; left; left; left; left
              left; left; left; left; left; left; left; left; left; left
              exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
                List.mem_flatMap.mpr ⟨a, ha', by simp⟩⟩)
        have c4 := hcl [negB (.isFromConst v a), negB (.isFromGate v a)]
          (by simp only [circuitCnfClauses, List.mem_append]; left; left; left; left; left; left
              left; left; left; left; left; left; left; left; left; left
              exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
                List.mem_flatMap.mpr ⟨a, ha', by simp⟩⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          h1, h0, map_sub, map_add, map_one, eval_cvar] at c1 c2 c3 c4 ⊢
        cases b1 : τ (.isFromConst v a) <;> cases b2 : τ (.isFromInput v a) <;>
          cases b3 : τ (.isFromGate v a) <;> simp [b1, b2, b3, bReal_eq_ite] at c1 c2 c3 c4 ⊢
      · obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
        split_ifs at hm with hv0; swap; · nomatch hm
        obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm
        have c := hcl [negB (.isFromGate v a)] (by
          simp only [circuitCnfClauses, List.mem_append]
          left; left; left; left; left; left; left; left; left; left; left; left; left; left; left
          right
          exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
            by simp only [hv0, ↓reduceIte]; exact List.mem_map_of_mem ha'⟩)
        simp only [List.mem_singleton, exists_eq_left, h0, Bool.not_eq_true'] at c
        simp [eval_cvar, c, bReal_eq_ite]
      · split_ifs at h with hn0; swap; · nomatch h
        obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
        obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm
        have c := hcl [negB (.isFromInput v a)] (by
          simp only [circuitCnfClauses, List.mem_append, hn0, ↓reduceIte]
          left; left; left; left; left; left; left; left; left; left; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_map_of_mem ha'⟩)
        simp only [List.mem_singleton, exists_eq_left, h0, Bool.not_eq_true'] at c
        simp [eval_cvar, c, bReal_eq_ite]
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
        have mem25 : ∀ cl ∈ ([[posB (.isNeg v), posB (.isOr v), posB (.isAnd v)],
            [negB (.isNeg v), negB (.isOr v)], [negB (.isOr v), negB (.isAnd v)],
            [negB (.isNeg v), negB (.isAnd v)]] : List _), ∃ l ∈ cl, Lit.evalBool σ l = true :=
          fun cl hmem ↦ hcl cl (by
            simp only [circuitCnfClauses, List.mem_append]
            left; left; left; left; left; left; left; left; left; left; left; left; left; right
            exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hmem⟩)
        have c1 := mem25 [posB (.isNeg v), posB (.isOr v), posB (.isAnd v)] (by simp)
        have c2 := mem25 [negB (.isNeg v), negB (.isOr v)] (by simp)
        have c3 := mem25 [negB (.isOr v), negB (.isAnd v)] (by simp)
        have c4 := mem25 [negB (.isNeg v), negB (.isAnd v)] (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          h1, h0, map_sub, map_add, map_one, eval_cvar] at c1 c2 c3 c4 ⊢
        cases b1 : τ (.isNeg v) <;> cases b2 : τ (.isOr v) <;> cases b3 : τ (.isAnd v) <;>
          simp [b1, b2, b3, bReal_eq_ite] at c1 c2 c3 c4 ⊢
      · split_ifs at h with hn; swap; · nomatch h
        obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
        obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm
        simp only [map_sub, map_sum, map_one, eval_cvar]
        refine hsum1 (fun i ↦ τ (.isInput v a i)) (hin_ex hn v a) fun i j hij ↦ ?_
        have c := hcl [negB (.isInput v a i), negB (.isInput v a j)] (by
          simp only [circuitCnfClauses, List.mem_append]
          left; left; left; left; left; left; left; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
            ⟨a, ha', List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
              List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [hij]⟩⟩⟩⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          h0] at c
        cases b1 : τ (.isInput v a i) <;> cases b2 : τ (.isInput v a j) <;> simp [b1, b2] at c ⊢
      · obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
        split_ifs at hm with hv; swap; · nomatch hm
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
        simp only [map_sub, map_sum, map_one, eval_cvar]
        refine hsum1 (fun u ↦ τ (.isGate v a u)) (hgt_ex v hv a) fun u u' hu ↦ ?_
        have c := hcl [negB (.isGate v a u), negB (.isGate v a u')] (by
          simp only [circuitCnfClauses, List.mem_append]
          left; left; left; left; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
            ⟨a, by cases a <;> simp, List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
              List.mem_flatMap.mpr ⟨u', List.mem_finRange u', by simp [hu]⟩⟩⟩⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          h0] at c
        cases b1 : τ (.isGate v a u) <;> cases b2 : τ (.isGate v a u') <;> simp [b1, b2] at c ⊢
      · obtain ⟨v, _, hm1⟩ := List.mem_flatMap.mp h
        obtain ⟨a, _, hm2⟩ := List.mem_flatMap.mp hm1
        obtain ⟨i, _, hm3⟩ := List.mem_flatMap.mp hm2
        obtain ⟨j, _, hm4⟩ := List.mem_flatMap.mp hm3
        split_ifs at hm4 with hij; swap; · nomatch hm4
        obtain rfl := List.mem_singleton.mp hm4
        have c := hcl [negB (.isInput v a i), negB (.isInput v a j)] (by
          simp only [circuitCnfClauses, List.mem_append]
          left; left; left; left; left; left; left; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
            ⟨a, by cases a <;> simp, List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
              List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [hij]⟩⟩⟩⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          h0, map_mul, eval_cvar] at c ⊢
        cases b1 : τ (.isInput v a i) <;> cases b2 : τ (.isInput v a j) <;>
          simp [b1, b2, bReal_eq_ite] at c ⊢
      · obtain ⟨v, _, hm1⟩ := List.mem_flatMap.mp h
        obtain ⟨a, _, hm2⟩ := List.mem_flatMap.mp hm1
        obtain ⟨u, _, hm3⟩ := List.mem_flatMap.mp hm2
        obtain ⟨u', _, hm4⟩ := List.mem_flatMap.mp hm3
        split_ifs at hm4 with hu; swap; · nomatch hm4
        obtain rfl := List.mem_singleton.mp hm4
        have c := hcl [negB (.isGate v a u), negB (.isGate v a u')] (by
          simp only [circuitCnfClauses, List.mem_append]
          left; left; left; left; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
            ⟨a, by cases a <;> simp, List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
              List.mem_flatMap.mpr ⟨u', List.mem_finRange u', by simp [hu]⟩⟩⟩⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          h0, map_mul, eval_cvar] at c ⊢
        cases b1 : τ (.isGate v a u) <;> cases b2 : τ (.isGate v a u') <;>
          simp [b1, b2, bReal_eq_ite] at c ⊢
    · exact eval_circuitEvalAxioms s f σ hcl hE
    · have hspos : 0 < s := by omega
      simp only [circuitOutputAxioms_eq_dite, hspos, ↓reduceDIte] at hO
      obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hO
      set out := CircuitVar.outWire α ⟨s - 1, Nat.sub_lt hspos Nat.one_pos⟩
      have c := hcl [if f α then posB out else negB out] (by
        simp only [circuitCnfClauses, List.mem_append, hspos, ↓reduceDIte]; right
        exact List.mem_map_of_mem hα)
      simp only [List.mem_singleton, exists_eq_left, map_sub, eval_cvar, eval_boolConst] at c ⊢
      cases b2 : f α <;> (cases b1 : τ out <;> simp [b1, b2, h0, h1, bReal_eq_ite] at c ⊢)
    · exact eval_twinBoolAxioms_eq_zero τ hB
  · rintro ⟨C, rfl⟩
    exact isTwinSatisfiable_circuitCnfFormula_of_encodedCircuit hs C

end Papers.arxiv_2311_12994
