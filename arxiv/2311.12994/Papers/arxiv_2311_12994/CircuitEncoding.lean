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

public import Papers.arxiv_2311_12994.Defs
public import CslibFrontier.Computability.MCSP.Basic
import Cslib.Computability.Circuit.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polynomial Encodings of the Circuit Size Formula

This module formalizes Section 2.3 (*The Circuit Size Formula*) of Per Austrin and Kilian Risse,
*"Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem"* (arXiv:2311.12994): the
polynomial equation system `Circuit_s(f)` (Axioms (1)–(13) together with twin Boolean and
complementation axioms), its monotone restriction `Circuit_s^mon(f) = Circuit_s(f)|_{IsNeg = 0}`,
the exact correspondence between satisfying Boolean assignments and topologically ordered size-`s`
circuits (`EncodedCircuit n s`), universal Shannon truth-table circuits (general and monotone), and
translations to and from `Cslib.Circuits` and `Cslib.MCSP`.

## Main definitions

* `Papers.«arxiv-2311.12994».CircuitVar`, `Papers.«arxiv-2311.12994».CircuitVar.isStructure`:
  structure and evaluation variables of `Circuit_s(f)`.
* `Papers.«arxiv-2311.12994».circuitStructAxioms`, `Papers.«arxiv-2311.12994».circuitEvalAxioms`,
  `Papers.«arxiv-2311.12994».circuitOutputAxioms`, `Papers.«arxiv-2311.12994».circuitFormula`:
  the polynomial system `Circuit_s(f)` (Axioms (1)–(13)).
* `Papers.«arxiv-2311.12994».monotoneSubst`, `Papers.«arxiv-2311.12994».monotoneCircuitFormula`:
  the monotone circuit size formula `Circuit_s^mon(f)`.
* `Papers.«arxiv-2311.12994».EncGateOp`, `Papers.«arxiv-2311.12994».EncWire`,
  `Papers.«arxiv-2311.12994».EncodedCircuit`: topologically ordered size-`s` circuits on `n` bits.
* `Papers.«arxiv-2311.12994».SatisfiesTwin`, `Papers.«arxiv-2311.12994».IsTwinSatisfiable`:
  Boolean `{0, 1}`-satisfaction of twin-variable polynomial systems.

## Main results

* `Papers.«arxiv-2311.12994».totalDegree_le_three_of_mem_circuitFormula`: every axiom of
  `Circuit_s(f)` has total degree at most `3`.
* `Papers.«arxiv-2311.12994».isTwinSatisfiable_circuitFormula_iff`,
  `Papers.«arxiv-2311.12994».isTwinSatisfiable_monotoneCircuitFormula_iff`: exact soundness and
  completeness of `Circuit_s(f)` and `Circuit_s^mon(f)`.
* `Papers.«arxiv-2311.12994».mcsp_bridge_circuitFormula`: equivalence bridge to `Cslib.MCSP`.
* `Papers.«arxiv-2311.12994».isTwinSatisfiable_circuitFormula_of_trivial`,
  `Papers.«arxiv-2311.12994».isTwinSatisfiable_monotoneCircuitFormula_of_trivial`: universal
  satisfiability for `n ≤ 1` (`s ≥ 1`) and `s ≥ 5 * 2 ^ n`.

## References

* P. Austrin and K. Risse, *Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem*,
  arXiv:2311.12994, 2023, Section 2.3.
-/

public section

namespace Papers.arxiv_2311_12994

open Cslib Cslib.Circuits MvPolynomial PaperLib PaperLib.ProofComplexity

/-! ### Variables and Axioms (1)–(13) of `Circuit_s(f)` and `Circuit_s^mon(f)` -/

/-- Base Boolean variables of the polynomial circuit size formula `Circuit_s(f)` over `n` input
bits and `s` topologically ordered gates (§2.3). Wire index `a : Bool` represents wire `1`
(`false`) and wire `2` (`true`). Every base variable `w` is paired with its positive literal
`Lit.pos w` (`w`) and negated literal `Lit.neg w` (`w̄`). -/
inductive CircuitVar (n s : ℕ) : Type
  /-- Gate `v` computes logical negation of wire `1` (`IsNeg(v)`). -/
  | isNeg (v : Fin s)
  /-- Gate `v` computes binary disjunction (`IsOr(v)`). -/
  | isOr (v : Fin s)
  /-- Gate `v` computes binary conjunction (`IsAnd(v)`). -/
  | isAnd (v : Fin s)
  /-- Wire `a` of gate `v` reads a constant (`IsFromConst(v, a)`). -/
  | isFromConst (v : Fin s) (a : Bool)
  /-- Wire `a` of gate `v` reads an input variable (`IsFromInput(v, a)`). -/
  | isFromInput (v : Fin s) (a : Bool)
  /-- Wire `a` of gate `v` reads an earlier gate (`IsFromGate(v, a)`). -/
  | isFromGate (v : Fin s) (a : Bool)
  /-- Constant bit carried when wire `a` of gate `v` is constant (`ConstantValue(v, a)`). -/
  | constVal (v : Fin s) (a : Bool)
  /-- Wire `a` of gate `v` connects to input `i` (`IsInput(v, a, i)`). -/
  | isInput (v : Fin s) (a : Bool) (i : Fin n)
  /-- Wire `a` of gate `v` connects to earlier gate `u < v` (`IsGate(v, a, u)`). -/
  | isGate (v : Fin s) (a : Bool) (u : Fin v.val)
  /-- Output bit computed at gate `v` on input `α` (`Out_α(v)`). -/
  | outWire (α : BitString n) (v : Fin s)
  /-- Bit carried by wire `a` into gate `v` on input `α` (`In_α(v, a)`). -/
  | inWire (α : BitString n) (v : Fin s) (a : Bool)
  deriving DecidableEq, Fintype

/-- Distinguishes the structure variables (`true`) from the evaluation variables (`false`) of
`Circuit_s(f)` (§2.3, §3). -/
@[expose]
def CircuitVar.isStructure {n s : ℕ} : CircuitVar n s → Bool
  | .outWire _ _ => false
  | .inWire _ _ _ => false
  | _ => true

theorem CircuitVar.isStructure_outWire {n s : ℕ} (α : BitString n) (v : Fin s) :
    (CircuitVar.outWire α v).isStructure = false := rfl
theorem CircuitVar.isStructure_inWire {n s : ℕ} (α : BitString n) (v : Fin s) (a : Bool) :
    (CircuitVar.inWire α v a).isStructure = false := rfl
theorem CircuitVar.isStructure_eq_match {n s : ℕ} (w : CircuitVar n s) :
    w.isStructure = match w with | .outWire _ _ => false | .inWire _ _ _ => false | _ => true := rfl

/-- Positive variable polynomial `X (Lit.pos w)`. -/
@[expose]
noncomputable def cvar {n s : ℕ} (w : CircuitVar n s) : MvPolynomial (Lit (CircuitVar n s)) ℝ :=
  X (Lit.pos w)

theorem cvar_eq_X {n s : ℕ} (w : CircuitVar n s) : cvar w = X (Lit.pos w) := rfl

/-- Negated ("bar") variable polynomial `X (Lit.neg w)`. -/
@[expose]
noncomputable def cbar {n s : ℕ} (w : CircuitVar n s) : MvPolynomial (Lit (CircuitVar n s)) ℝ :=
  X (Lit.neg w)

theorem cbar_eq_X {n s : ℕ} (w : CircuitVar n s) : cbar w = X (Lit.neg w) := rfl

/-- Constant polynomial `1` if `b = true`, `0` if `b = false`. -/
@[expose]
noncomputable def boolConst {σ : Type*} (b : Bool) : MvPolynomial σ ℝ :=
  if b then 1 else 0

theorem boolConst_true {σ : Type*} : (boolConst true : MvPolynomial σ ℝ) = 1 := rfl
theorem boolConst_false {σ : Type*} : (boolConst false : MvPolynomial σ ℝ) = 0 := rfl
theorem boolConst_eq_ite {σ : Type*} (b : Bool) :
    (boolConst b : MvPolynomial σ ℝ) = if b then 1 else 0 := rfl

/-- Structure axioms (1)–(6) of `Circuit_s(f)` (`preliminaries.tex:375-407`), including the
boundary conditions that gate `0` cannot read an earlier gate (`preliminaries.tex:390`) and that no
wire reads an input variable when `n = 0`. -/
@[expose]
noncomputable def circuitStructAxioms (n s : ℕ) : List (MvPolynomial (Lit (CircuitVar n s)) ℝ) :=
  let gates := List.finRange s
  let wires : List Bool := [false, true]
  let inputs := List.finRange n
  (gates.flatMap fun v ↦ wires.map fun a ↦
    cvar (.isFromConst v a) + cvar (.isFromInput v a) + cvar (.isFromGate v a) - 1) ++
  (gates.flatMap fun v ↦ if v.val = 0 then wires.map fun a ↦ cvar (.isFromGate v a) else []) ++
  (if n = 0 then gates.flatMap fun v ↦ wires.map fun a ↦ cvar (.isFromInput v a) else []) ++
  (gates.map fun v ↦ cvar (.isNeg v) + cvar (.isOr v) + cvar (.isAnd v) - 1) ++
  (if 0 < n then gates.flatMap fun v ↦ wires.map fun a ↦
    (∑ i : Fin n, cvar (.isInput v a i)) - 1 else []) ++
  (gates.flatMap fun v ↦ if 0 < v.val then wires.map fun a ↦
    (∑ u : Fin v.val, cvar (.isGate v a u)) - 1 else []) ++
  (gates.flatMap fun v ↦ wires.flatMap fun a ↦ inputs.flatMap fun i ↦ inputs.flatMap fun j ↦
    if i < j then [cvar (.isInput v a i) * cvar (.isInput v a j)] else []) ++
  (gates.flatMap fun v ↦ wires.flatMap fun a ↦
    (List.finRange v.val).flatMap fun u ↦ (List.finRange v.val).flatMap fun u' ↦
      if u < u' then [cvar (.isGate v a u) * cvar (.isGate v a u')] else [])

/-- Evaluation axioms (7)–(12) of `Circuit_s(f)` (`preliminaries.tex:420-461`). -/
@[expose]
noncomputable def circuitEvalAxioms (n s : ℕ) : List (MvPolynomial (Lit (CircuitVar n s)) ℝ) :=
  let alphas : List (BitString n) := Finset.univ.toList
  let gates := List.finRange s
  let wires : List Bool := [false, true]
  let inputs := List.finRange n
  (alphas.flatMap fun α ↦ gates.flatMap fun v ↦ wires.map fun a ↦
    cvar (.isFromConst v a) * (cvar (.inWire α v a) - cvar (.constVal v a))) ++
  (alphas.flatMap fun α ↦ gates.flatMap fun v ↦ wires.flatMap fun a ↦ inputs.map fun i ↦
    cvar (.isFromInput v a) * cvar (.isInput v a i) *
      (cvar (.inWire α v a) - boolConst (α i))) ++
  (alphas.flatMap fun α ↦ gates.flatMap fun v ↦ wires.flatMap fun a ↦
    (List.finRange v.val).map fun u ↦
      cvar (.isFromGate v a) * cvar (.isGate v a u) *
        (cvar (.inWire α v a) - cvar (.outWire α ⟨u.val, u.isLt.trans v.isLt⟩))) ++
  (alphas.flatMap fun α ↦ gates.map fun v ↦
    cvar (.isNeg v) * (cvar (.outWire α v) - cbar (.inWire α v false))) ++
  (alphas.flatMap fun α ↦ gates.map fun v ↦
    cvar (.isOr v) *
      (cvar (.outWire α v) - (1 - cbar (.inWire α v false) * cbar (.inWire α v true)))) ++
  (alphas.flatMap fun α ↦ gates.map fun v ↦
    cvar (.isAnd v) *
      (cvar (.outWire α v) - cvar (.inWire α v false) * cvar (.inWire α v true)))

/-- Output correctness axioms (13) `Out_α(s) - f(α) = 0` (`preliminaries.tex:466-468`), emitting
`[1]` for the empty circuit size `s = 0`. -/
@[expose]
noncomputable def circuitOutputAxioms {n : ℕ} (s : ℕ) (f : BitString n → Bool) :
    List (MvPolynomial (Lit (CircuitVar n s)) ℝ) :=
  if hs : 0 < s then
    (Finset.univ : Finset (BitString n)).toList.map fun α ↦
      cvar (.outWire α ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) - boolConst (f α)
  else [1]

/-- The polynomial system `Circuit_s(f)` encoding that `f : {0, 1}^n → {0, 1}` is computed by a
Boolean circuit of size `s` (`preliminaries.tex:298-468`), including all twin Boolean and
complementation axioms. -/
@[expose]
noncomputable def circuitFormula {n : ℕ} (s : ℕ) (f : BitString n → Bool) :
    List (MvPolynomial (Lit (CircuitVar n s)) ℝ) :=
  circuitStructAxioms n s ++ circuitEvalAxioms n s ++ circuitOutputAxioms s f ++
    twinBoolAxioms (CircuitVar n s)

/-- Variable substitution setting `IsNeg(v) = 0` for all `v ∈ [s]` and keeping every other variable
fixed (`preliminaries.tex:316-320`, `monotone-lb.tex:80-83`). -/
@[expose]
def monotoneSubst (n s : ℕ) : VarSubst (CircuitVar n s)
  | .isNeg _ => .inl false
  | w => .inr (Lit.pos w)

/-- The monotone circuit size formula `Circuit_s^mon(f) = Circuit_s(f)|_{IsNeg = 0}` encoding that
`f` has a monotone circuit of size `s` (`preliminaries.tex:316-320`). -/
@[expose]
noncomputable def monotoneCircuitFormula {n : ℕ} (s : ℕ) (f : BitString n → Bool) :
    List (MvPolynomial (Lit (CircuitVar n s)) ℝ) :=
  (monotoneSubst n s).restrict (circuitFormula s f)

theorem circuitStructAxioms_eq_append (n s : ℕ) : circuitStructAxioms n s =
    let g := List.finRange s; let w : List Bool := [false, true]; let inp := List.finRange n
    (g.flatMap fun v ↦ w.map fun a ↦
      cvar (.isFromConst v a) + cvar (.isFromInput v a) + cvar (.isFromGate v a) - 1) ++
    (g.flatMap fun v ↦ if v.val = 0 then w.map fun a ↦ cvar (.isFromGate v a) else []) ++
    (if n = 0 then g.flatMap fun v ↦ w.map fun a ↦ cvar (.isFromInput v a) else []) ++
    (g.map fun v ↦ cvar (.isNeg v) + cvar (.isOr v) + cvar (.isAnd v) - 1) ++
    (if 0 < n then g.flatMap fun v ↦ w.map fun a ↦ (∑ i : Fin n, cvar (.isInput v a i)) - 1
      else []) ++
    (g.flatMap fun v ↦ if 0 < v.val then w.map fun a ↦ (∑ u : Fin v.val, cvar (.isGate v a u)) - 1
      else []) ++
    (g.flatMap fun v ↦ w.flatMap fun a ↦ inp.flatMap fun i ↦ inp.flatMap fun j ↦
      if i < j then [cvar (.isInput v a i) * cvar (.isInput v a j)] else []) ++
    (g.flatMap fun v ↦ w.flatMap fun a ↦
      (List.finRange v.val).flatMap fun u ↦ (List.finRange v.val).flatMap fun u' ↦
        if u < u' then [cvar (.isGate v a u) * cvar (.isGate v a u')] else []) := rfl

theorem circuitEvalAxioms_eq_append (n s : ℕ) : circuitEvalAxioms n s =
    let al : List (BitString n) := Finset.univ.toList; let g := List.finRange s
    let w : List Bool := [false, true]; let inp := List.finRange n
    (al.flatMap fun α ↦ g.flatMap fun v ↦ w.map fun a ↦
      cvar (.isFromConst v a) * (cvar (.inWire α v a) - cvar (.constVal v a))) ++
    (al.flatMap fun α ↦ g.flatMap fun v ↦ w.flatMap fun a ↦ inp.map fun i ↦
      cvar (.isFromInput v a) * cvar (.isInput v a i) *
        (cvar (.inWire α v a) - boolConst (α i))) ++
    (al.flatMap fun α ↦ g.flatMap fun v ↦ w.flatMap fun a ↦ (List.finRange v.val).map fun u ↦
      cvar (.isFromGate v a) * cvar (.isGate v a u) *
        (cvar (.inWire α v a) - cvar (.outWire α ⟨u.val, u.isLt.trans v.isLt⟩))) ++
    (al.flatMap fun α ↦ g.map fun v ↦
      cvar (.isNeg v) * (cvar (.outWire α v) - cbar (.inWire α v false))) ++
    (al.flatMap fun α ↦ g.map fun v ↦ cvar (.isOr v) *
      (cvar (.outWire α v) - (1 - cbar (.inWire α v false) * cbar (.inWire α v true)))) ++
    (al.flatMap fun α ↦ g.map fun v ↦ cvar (.isAnd v) *
      (cvar (.outWire α v) - cvar (.inWire α v false) * cvar (.inWire α v true))) := rfl

theorem circuitOutputAxioms_eq_dite {n : ℕ} (s : ℕ) (f : BitString n → Bool) :
    circuitOutputAxioms s f = if hs : 0 < s then (Finset.univ : Finset (BitString n)).toList.map
      fun α ↦ cvar (.outWire α ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) - boolConst (f α) else [1] := rfl

theorem circuitFormula_eq_append {n : ℕ} (s : ℕ) (f : BitString n → Bool) : circuitFormula s f =
    circuitStructAxioms n s ++ circuitEvalAxioms n s ++ circuitOutputAxioms s f ++
      twinBoolAxioms (CircuitVar n s) := rfl

theorem monotoneSubst_isNeg {n s : ℕ} (v : Fin s) :
    monotoneSubst n s (.isNeg v) = .inl false := rfl
theorem monotoneSubst_eq_match {n s : ℕ} (w : CircuitVar n s) :
    monotoneSubst n s w = match w with | .isNeg _ => .inl false | w => .inr (Lit.pos w) := rfl

theorem monotoneCircuitFormula_eq_restrict {n : ℕ} (s : ℕ) (f : BitString n → Bool) :
    monotoneCircuitFormula s f = (monotoneSubst n s).restrict (circuitFormula s f) := rfl

private theorem td_boolConst_eq {σ : Type*} (b : Bool) :
    (boolConst b : MvPolynomial σ ℝ).totalDegree = 0 := by
  cases b <;> simp [boolConst]

private theorem td_sub_le {σ : Type*} (a b : MvPolynomial σ ℝ) {k : ℕ}
    (ha : a.totalDegree ≤ k) (hb : b.totalDegree ≤ k) : (a - b).totalDegree ≤ k :=
  (totalDegree_sub a b).trans (max_le ha hb)

private theorem td_add_le {σ : Type*} (a b : MvPolynomial σ ℝ) {k : ℕ}
    (ha : a.totalDegree ≤ k) (hb : b.totalDegree ≤ k) : (a + b).totalDegree ≤ k :=
  (totalDegree_add a b).trans (max_le ha hb)

private theorem td_mul_le {σ : Type*} (a b : MvPolynomial σ ℝ) {j k : ℕ}
    (ha : a.totalDegree ≤ j) (hb : b.totalDegree ≤ k) : (a * b).totalDegree ≤ j + k :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

private theorem td_sum_le {σ ι : Type*} (s : Finset ι) (g : ι → MvPolynomial σ ℝ) {k : ℕ}
    (hg : ∀ i ∈ s, (g i).totalDegree ≤ k) : (∑ i ∈ s, g i).totalDegree ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact td_add_le _ _ (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem td_prod_le {σ ι : Type*} (s : Finset ι) (g : ι → MvPolynomial σ ℝ) (b : ι → ℕ)
    (hg : ∀ i ∈ s, (g i).totalDegree ≤ b i) : (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact td_mul_le _ _ (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Every axiom in `circuitFormula s f` has total degree at most `3`. -/
theorem totalDegree_le_three_of_mem_circuitFormula {n s : ℕ} {f : BitString n → Bool}
    {p : MvPolynomial (Lit (CircuitVar n s)) ℝ} (hp : p ∈ circuitFormula s f) :
    p.totalDegree ≤ 3 := by
  have hv : ∀ w : CircuitVar n s, (cvar w).totalDegree ≤ 1 := fun _ ↦ totalDegree_var_le _
  have hb : ∀ w : CircuitVar n s, (cbar w).totalDegree ≤ 1 := fun _ ↦ totalDegree_var_le _
  have h1 : (1 : MvPolynomial (Lit (CircuitVar n s)) ℝ).totalDegree ≤ 1 := by simp
  simp only [circuitFormula, List.mem_append] at hp
  rcases hp with ((hs | he) | ho) | ht
  · simp only [circuitStructAxioms, List.mem_append] at hs
    rcases hs with ((((((h | h) | h) | h) | h) | h) | h) | h
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨v, _, a, _, rfl⟩ := h
      exact (td_sub_le _ _ (td_add_le _ _ (td_add_le _ _ (hv _) (hv _)) (hv _)) h1).trans
        (by omega)
    · simp only [List.mem_flatMap] at h; obtain ⟨v, _, hm⟩ := h; split_ifs at hm
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm; exact (hv _).trans (by omega)
      · simp at hm
    · split_ifs at h
      · simp only [List.mem_flatMap, List.mem_map] at h
        obtain ⟨v, _, a, _, rfl⟩ := h; exact (hv _).trans (by omega)
      · simp at h
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      exact (td_sub_le _ _ (td_add_le _ _ (td_add_le _ _ (hv _) (hv _)) (hv _)) h1).trans
        (by omega)
    · split_ifs at h
      · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨v, _, a, _, rfl⟩ := h
        exact (td_sub_le _ _ (td_sum_le _ _ fun _ _ ↦ hv _) h1).trans (by omega)
      · simp at h
    · simp only [List.mem_flatMap] at h; obtain ⟨v, _, hm⟩ := h; split_ifs at hm
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
        exact (td_sub_le _ _ (td_sum_le _ _ fun _ _ ↦ hv _) h1).trans (by omega)
      · simp at hm
    · simp only [List.mem_flatMap] at h; obtain ⟨v, _, a, _, i, _, j, _, hm⟩ := h
      split_ifs at hm
      · simp only [List.mem_singleton] at hm; subst hm
        exact (td_mul_le _ _ (hv _) (hv _)).trans (by omega)
      · simp at hm
    · simp only [List.mem_flatMap] at h; obtain ⟨v, _, a, _, u, _, u', _, hm⟩ := h
      split_ifs at hm
      · simp only [List.mem_singleton] at hm; subst hm
        exact (td_mul_le _ _ (hv _) (hv _)).trans (by omega)
      · simp at hm
  · simp only [circuitEvalAxioms, List.mem_append] at he
    rcases he with ((((h | h) | h) | h) | h) | h
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨α, _, v, _, a, _, rfl⟩ := h
      exact (td_mul_le _ _ (hv _) (td_sub_le _ _ (hv _) (hv _))).trans (by omega)
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨α, _, v, _, a, _, i, _, rfl⟩ := h
      exact td_mul_le _ _ (td_mul_le _ _ (hv _) (hv _))
        (td_sub_le _ _ (hv _) (by simp [td_boolConst_eq]))
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨α, _, v, _, a, _, u, _, rfl⟩ := h
      exact td_mul_le _ _ (td_mul_le _ _ (hv _) (hv _)) (td_sub_le _ _ (hv _) (hv _))
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨α, _, v, _, rfl⟩ := h
      exact (td_mul_le _ _ (hv _) (td_sub_le _ _ (hv _) (hb _))).trans (by omega)
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨α, _, v, _, rfl⟩ := h
      exact td_mul_le _ _ (hv _)
        (td_sub_le _ _ ((hv _).trans (by omega))
          (td_sub_le _ _ (by simp) (td_mul_le _ _ (hb _) (hb _))))
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨α, _, v, _, rfl⟩ := h
      exact td_mul_le _ _ (hv _)
        (td_sub_le _ _ ((hv _).trans (by omega)) (td_mul_le _ _ (hv _) (hv _)))
  · simp only [circuitOutputAxioms] at ho; split_ifs at ho
    · obtain ⟨α, _, rfl⟩ := List.mem_map.mp ho
      exact (td_sub_le _ _ (hv _) (by simp [td_boolConst_eq])).trans (by omega)
    · simp only [List.mem_singleton] at ho; subst ho; simp
  · exact (totalDegree_le_two_of_mem_twinBoolAxioms ht).trans (by omega)

/-- Restricting a polynomial by a twin variable substitution never increases total degree. -/
theorem totalDegree_restrict_le {V : Type*} (ρ : VarSubst V)
    {F : List (MvPolynomial (Lit V) ℝ)} {k : ℕ} (hFk : ∀ f ∈ F, f.totalDegree ≤ k)
    {p : MvPolynomial (Lit V) ℝ} (hp : p ∈ ρ.restrict F) : p.totalDegree ≤ k := by
  classical
  simp only [TwinVarSubst.restrict_eq_restrictSystem, AtomSubst.restrictSystem_eq_filter,
    List.mem_filter, List.mem_map,
    decide_eq_true_eq] at hp
  obtain ⟨⟨q, hq, rfl⟩, -⟩ := hp
  have hatom : ∀ l : Lit V, (ρ.toAtomSubst.toPoly l).totalDegree ≤ 1 := fun l ↦ by
    rcases h : ρ.toAtomSubst l with (_ | _) | l' <;> simp [h]
  have htd : (ρ.toAtomSubst.evalHom q).totalDegree ≤ q.totalDegree := by
    conv_lhs => rw [q.as_sum, map_sum]
    refine td_sum_le _ _ fun r hr ↦ ?_
    simp only [AtomSubst.evalHom_eq_aeval, aeval_monomial, algebraMap_eq]
    refine (totalDegree_mul _ _).trans ?_
    simp only [totalDegree_C, zero_add]
    rw [Finsupp.prod]
    refine (td_prod_le r.support _ (fun l ↦ r l) fun l _ ↦ ?_).trans ?_
    · simpa using (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hatom l))
    · rw [totalDegree]
      exact Finset.le_sup (f := fun s : Lit V →₀ ℕ ↦ s.sum fun _ e ↦ e) hr
  exact htd.trans (hFk q hq)

/-! ### Encoded Size-`s` Circuits, Soundness, Completeness, and `Cslib.MCSP` Bridge -/

/-- Gate operation in a topologically ordered size-`s` circuit (§2.3). -/
inductive EncGateOp : Type
  /-- Unary negation of wire `1` (`IsNeg`). -/
  | neg
  /-- Binary disjunction of wires `1` and `2` (`IsOr`). -/
  | or
  /-- Binary conjunction of wires `1` and `2` (`IsAnd`). -/
  | and
  deriving DecidableEq

/-- Finite enumeration of the three gate operations `EncGateOp`. -/
instance instFintypeEncGateOp : Fintype EncGateOp :=
  ⟨{.neg, .or, .and}, fun x ↦ by cases x <;> simp⟩

/-- Source of an input wire to gate `v : Fin s` in an encoded size-`s` circuit (§2.3). -/
inductive EncWire (n deg : ℕ) : Type
  /-- Constant Boolean value `b`. -/
  | const (b : Bool)
  /-- Input variable `x_i` (`i : Fin n`). -/
  | input (i : Fin n)
  /-- Earlier gate `u < v` (`u : Fin deg`). -/
  | gate (u : Fin deg)
  deriving DecidableEq, Fintype

/-- Concrete topologically ordered Boolean circuit of size `s` on `n` input bits matching the
structure axioms (1)–(6) of `Circuit_s(f)` (§2.3). -/
@[ext]
structure EncodedCircuit (n s : ℕ) : Type where
  /-- Operation computed at each gate `v : Fin s`. -/
  op : Fin s → EncGateOp
  /-- Source of each wire `a : Bool` (`false` = wire 1, `true` = wire 2) of gate `v : Fin s`. -/
  wire : (v : Fin s) → Bool → EncWire n v.val
  deriving DecidableEq

/-- Finite enumeration of `EncodedCircuit n s` via its product of gate operations and wire maps. -/
noncomputable instance instFintypeEncodedCircuit (n s : ℕ) : Fintype (EncodedCircuit n s) :=
  Fintype.ofEquiv ((Fin s → EncGateOp) × ((v : Fin s) → Bool → EncWire n v.val))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun C ↦ ⟨C.op, C.wire⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- An encoded circuit is monotone if none of its gates is a negation gate (§2.3). -/
@[expose]
def EncodedCircuit.IsMonotone {n s : ℕ} (C : EncodedCircuit n s) : Prop :=
  ∀ v : Fin s, C.op v ≠ .neg

theorem EncodedCircuit.isMonotone_iff {n s : ℕ} (C : EncodedCircuit n s) :
    C.IsMonotone ↔ ∀ v : Fin s, C.op v ≠ .neg := Iff.rfl

/-- Evaluate `EncGateOp` on two Boolean wire values. -/
@[expose]
def EncGateOp.eval : EncGateOp → Bool → Bool → Bool
  | .neg, b₁, _ => !b₁
  | .or, b₁, b₂ => b₁ || b₂
  | .and, b₁, b₂ => b₁ && b₂

theorem EncGateOp.eval_neg (b₁ b₂ : Bool) : EncGateOp.neg.eval b₁ b₂ = !b₁ := rfl
theorem EncGateOp.eval_or (b₁ b₂ : Bool) : EncGateOp.or.eval b₁ b₂ = (b₁ || b₂) := rfl
theorem EncGateOp.eval_and (b₁ b₂ : Bool) : EncGateOp.and.eval b₁ b₂ = (b₁ && b₂) := rfl
theorem EncGateOp.eval_eq_match (op : EncGateOp) (b₁ b₂ : Bool) :
    op.eval b₁ b₂ = match op with | .neg => !b₁ | .or => b₁ || b₂ | .and => b₁ && b₂ := by
  cases op <;> rfl

/-- Evaluate gate `v : Fin s` of `C : EncodedCircuit n s` on input `α : BitString n`. -/
def EncodedCircuit.evalGate {n s : ℕ} (C : EncodedCircuit n s) (α : BitString n)
    (v : Fin s) : Bool :=
  let w1 : Bool := match C.wire v false with
    | .const b => b
    | .input i => α i
    | .gate u => C.evalGate α ⟨u.val, u.isLt.trans v.isLt⟩
  let w2 : Bool := match C.wire v true with
    | .const b => b
    | .input i => α i
    | .gate u => C.evalGate α ⟨u.val, u.isLt.trans v.isLt⟩
  (C.op v).eval w1 w2
termination_by v.val
decreasing_by all_goals exact u.isLt

/-- Evaluate wire `a` of gate `v` of `C` on input `α`. -/
@[expose]
def EncodedCircuit.evalWire {n s : ℕ} (C : EncodedCircuit n s) (α : BitString n)
    (v : Fin s) (a : Bool) : Bool :=
  match C.wire v a with
  | .const b => b
  | .input i => α i
  | .gate u => C.evalGate α ⟨u.val, u.isLt.trans v.isLt⟩

theorem EncodedCircuit.evalWire_eq_match {n s : ℕ} (C : EncodedCircuit n s) (α : BitString n)
    (v : Fin s) (a : Bool) : C.evalWire α v a = match C.wire v a with
      | .const b => b | .input i => α i | .gate u => C.evalGate α ⟨u.val, u.isLt.trans v.isLt⟩ :=
  rfl

/-- Express `C.evalGate α v` in terms of `C.evalWire`. -/
theorem EncodedCircuit.evalGate_eq {n s : ℕ} (C : EncodedCircuit n s) (α : BitString n)
    (v : Fin s) :
    C.evalGate α v = (C.op v).eval (C.evalWire α v false) (C.evalWire α v true) := by
  rw [evalGate]; rfl

/-- Boolean function computed at the output gate `s - 1` of `C : EncodedCircuit n s` (for `s ≥ 1`;
defaults to `false` when `s = 0`). -/
@[expose]
def EncodedCircuit.eval {n s : ℕ} (C : EncodedCircuit n s) (α : BitString n) : Bool :=
  if hs : 0 < s then C.evalGate α ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ else false

theorem EncodedCircuit.eval_eq_dite {n s : ℕ} (C : EncodedCircuit n s) (α : BitString n) :
    C.eval α = if hs : 0 < s then C.evalGate α ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ else false := rfl

/-- Canonical Boolean assignment to `CircuitVar n s` representing `C : EncodedCircuit n s`. -/
@[expose]
def EncodedCircuit.toAssign {n s : ℕ} (C : EncodedCircuit n s) : CircuitVar n s → Bool
  | .isNeg v => decide (C.op v = .neg)
  | .isOr v => decide (C.op v = .or)
  | .isAnd v => decide (C.op v = .and)
  | .isFromConst v a => match C.wire v a with | .const _ => true | _ => false
  | .isFromInput v a => match C.wire v a with | .input _ => true | _ => false
  | .isFromGate v a => match C.wire v a with | .gate _ => true | _ => false
  | .constVal v a => match C.wire v a with | .const b => b | _ => false
  | .isInput v a i => match C.wire v a with | .input j => decide (i = j) | _ => decide (i.val = 0)
  | .isGate v a u => match C.wire v a with | .gate u' => decide (u = u') | _ => decide (u.val = 0)
  | .outWire α v => C.evalGate α v
  | .inWire α v a => C.evalWire α v a

theorem EncodedCircuit.toAssign_eq_match {n s : ℕ} (C : EncodedCircuit n s) (w : CircuitVar n s) :
    C.toAssign w = match w with
      | .isNeg v => decide (C.op v = .neg) | .isOr v => decide (C.op v = .or)
      | .isAnd v => decide (C.op v = .and)
      | .isFromConst v a => match C.wire v a with | .const _ => true | _ => false
      | .isFromInput v a => match C.wire v a with | .input _ => true | _ => false
      | .isFromGate v a => match C.wire v a with | .gate _ => true | _ => false
      | .constVal v a => match C.wire v a with | .const b => b | _ => false
      | .isInput v a i => match C.wire v a with
          | .input j => decide (i = j) | _ => decide (i.val = 0)
      | .isGate v a u => match C.wire v a with
          | .gate u' => decide (u = u') | _ => decide (u.val = 0)
      | .outWire α v => C.evalGate α v | .inWire α v a => C.evalWire α v a := rfl

/-- A Boolean assignment `σ : V → Bool` satisfies a twin-variable polynomial system `F` if every
`p ∈ F` vanishes at `boolPoint ℝ (Lit.evalBool σ)`. -/
@[expose]
def SatisfiesTwin {V : Type*} (F : List (MvPolynomial (Lit V) ℝ)) (σ : V → Bool) : Prop :=
  ∀ p ∈ F, eval (boolPoint ℝ (Lit.evalBool σ)) p = 0

/-- A twin-variable polynomial system `F` is `{0, 1}`-satisfiable if some `σ : V → Bool` satisfies
all axioms in `F`. -/
@[expose]
def IsTwinSatisfiable {V : Type*} (F : List (MvPolynomial (Lit V) ℝ)) : Prop :=
  ∃ σ : V → Bool, SatisfiesTwin F σ

/-- Satisfaction under a twin variable substitution `ρ`: `σ` satisfies `ρ.restrict F` iff
`ρ.evalBool σ` satisfies `F`. -/
theorem satisfiesTwin_restrict_iff {V : Type*} (ρ : VarSubst V)
    (F : List (MvPolynomial (Lit V) ℝ)) (σ : V → Bool) :
    SatisfiesTwin (ρ.restrict F) σ ↔ SatisfiesTwin F (ρ.evalBool σ) := by
  classical
  simp only [SatisfiesTwin, TwinVarSubst.restrict_eq_restrictSystem,
    AtomSubst.restrictSystem_eq_filter, List.mem_filter,
    List.mem_map, decide_eq_true_eq]
  constructor
  · intro h p hp
    rw [← TwinVarSubst.eval_evalHom]
    by_cases h0 : ρ.toAtomSubst.evalHom p = 0
    · simp [h0]
    · exact h _ ⟨⟨p, hp, rfl⟩, h0⟩
  · rintro h _ ⟨⟨p, hp, rfl⟩, _⟩
    rw [TwinVarSubst.eval_evalHom]
    exact h p hp

/-- Any `{0, 1}`-satisfiable twin-variable system has no SoS refutation in any degree. -/
theorem not_sosRefutableInDegree_of_isTwinSatisfiable {V : Type*}
    {F : List (MvPolynomial (Lit V) ℝ)} (hsat : IsTwinSatisfiable F) (d : ℕ) :
    ¬ SosRefutableInDegree F d := by
  obtain ⟨σ, hσ⟩ := hsat
  exact not_sosRefutableInDegree_of_eval_eq_zero (boolPoint ℝ (Lit.evalBool σ)) hσ d

/-- Boolean value of `x = true` cast to `ℝ`: `1` if `x = true`, `0` if `x = false`. -/
@[expose]
def bReal (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem bReal_true : bReal true = 1 := rfl
@[simp] theorem bReal_false : bReal false = 0 := rfl
theorem bReal_eq_ite (b : Bool) : bReal b = if b then 1 else 0 := rfl

private theorem sum_bReal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    (∑ i : ι, bReal (decide (i = j))) = 1 := by
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
  simp

theorem eval_cvar {n s : ℕ} (σ : CircuitVar n s → Bool) (w : CircuitVar n s) :
    eval (boolPoint ℝ (Lit.evalBool σ)) (cvar w) = bReal (σ w) := by
  cases h : σ w <;> simp [cvar, bReal, h]

theorem eval_cbar {n s : ℕ} (σ : CircuitVar n s → Bool) (w : CircuitVar n s) :
    eval (boolPoint ℝ (Lit.evalBool σ)) (cbar w) = bReal (!σ w) := by
  cases h : σ w <;> simp [cbar, bReal, h]

theorem eval_boolConst {σ : Type*} (x : σ → ℝ) (b : Bool) :
    eval x (boolConst b) = bReal b := by
  cases b <;> simp [boolConst, bReal]

/-- Every `C : EncodedCircuit n s` satisfies all structure, evaluation, and twin Boolean axioms of
`Circuit_s(f)`. -/
theorem satisfiesTwin_circuitNonOutput_toAssign {n s : ℕ} (C : EncodedCircuit n s) :
    SatisfiesTwin
      (circuitStructAxioms n s ++ circuitEvalAxioms n s ++ twinBoolAxioms (CircuitVar n s))
      C.toAssign := by
  intro p hp
  simp only [List.mem_append] at hp
  rcases hp with (hS | hE) | hT
  · simp only [circuitStructAxioms, List.mem_append] at hS
    rcases hS with ((((((h | h) | h) | h) | h) | h) | h) | h
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨v, _, a, _, rfl⟩ := h
      simp only [map_sub, map_add, map_one, eval_cvar, EncodedCircuit.toAssign]
      cases C.wire v a <;> simp
    · simp only [List.mem_flatMap] at h; obtain ⟨v, _, hm⟩ := h; split_ifs at hm with hv0
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
        simp only [eval_cvar, EncodedCircuit.toAssign]
        cases C.wire v a with
        | const _ => simp | input _ => simp
        | gate u => exact (Nat.not_lt_zero u.val (hv0 ▸ u.isLt)).elim
      · simp at hm
    · split_ifs at h with hn0
      · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨v, _, a, _, rfl⟩ := h
        simp only [eval_cvar, EncodedCircuit.toAssign]
        cases C.wire v a with
        | const _ => simp | gate _ => simp
        | input i => exact (Nat.not_lt_zero i.val (hn0 ▸ i.isLt)).elim
      · simp at h
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      simp only [map_sub, map_add, map_one, eval_cvar, EncodedCircuit.toAssign]
      cases C.op v <;> simp
    · split_ifs at h with hn
      · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨v, _, a, _, rfl⟩ := h
        simp only [map_sub, map_sum, map_one, eval_cvar, EncodedCircuit.toAssign]
        have h0 : ∀ i : Fin n, decide (i.val = 0) = decide (i = ⟨0, hn⟩) := fun i ↦
          decide_eq_decide.mpr ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
        cases C.wire v a <;> simp [h0, sum_bReal_eq]
      · simp at h
    · simp only [List.mem_flatMap] at h; obtain ⟨v, _, hm⟩ := h; split_ifs at hm with hv
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
        simp only [map_sub, map_sum, map_one, eval_cvar, EncodedCircuit.toAssign]
        have h0 : ∀ u : Fin v.val, decide (u.val = 0) = decide (u = ⟨0, hv⟩) := fun u ↦
          decide_eq_decide.mpr ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
        cases C.wire v a <;> simp [h0, sum_bReal_eq]
      · simp at hm
    · simp only [List.mem_flatMap] at h; obtain ⟨v, _, a, _, i, _, j, _, hm⟩ := h
      split_ifs at hm with hij
      · simp only [List.mem_singleton] at hm; subst hm
        have hne : i ≠ j := hij.ne; have hval : i.val < j.val := hij
        simp only [map_mul, eval_cvar, EncodedCircuit.toAssign]
        cases C.wire v a with
        | const _ =>
          by_cases hi0 : i.val = 0
          · have hj0 : j.val ≠ 0 := (by omega); simp [hi0, hj0]
          · simp [hi0]
        | input k => by_cases hik : i = k <;> [subst hik; skip] <;> simp_all [hne.symm]
        | gate _ =>
          by_cases hi0 : i.val = 0
          · have hj0 : j.val ≠ 0 := (by omega); simp [hi0, hj0]
          · simp [hi0]
      · simp at hm
    · simp only [List.mem_flatMap] at h; obtain ⟨v, _, a, _, u, _, u', _, hm⟩ := h
      split_ifs at hm with huu
      · simp only [List.mem_singleton] at hm; subst hm
        have hne : u ≠ u' := huu.ne; have hval : u.val < u'.val := huu
        simp only [map_mul, eval_cvar, EncodedCircuit.toAssign]
        cases C.wire v a with
        | const _ =>
          by_cases hu0 : u.val = 0
          · have hu'0 : u'.val ≠ 0 := (by omega); simp [hu0, hu'0]
          · simp [hu0]
        | input _ =>
          by_cases hu0 : u.val = 0
          · have hu'0 : u'.val ≠ 0 := (by omega); simp [hu0, hu'0]
          · simp [hu0]
        | gate w => by_cases huw : u = w <;> [subst huw; skip] <;> simp_all [hne.symm]
      · simp at hm
  · simp only [circuitEvalAxioms, List.mem_append] at hE
    rcases hE with ((((h | h) | h) | h) | h) | h
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨α, _, v, _, a, _, rfl⟩ := h
      simp only [map_mul, map_sub, eval_cvar]
      dsimp only [EncodedCircuit.toAssign, EncodedCircuit.evalWire]; cases C.wire v a <;> simp
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨α, _, v, _, a, _, i, _, rfl⟩ := h
      simp only [map_mul, map_sub, eval_cvar, eval_boolConst]
      dsimp only [EncodedCircuit.toAssign, EncodedCircuit.evalWire]
      cases C.wire v a with
      | const _ => simp | gate _ => simp
      | input j => by_cases hij : i = j <;> simp [hij]
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨α, _, v, _, a, _, u, _, rfl⟩ := h
      simp only [map_mul, map_sub, eval_cvar]
      dsimp only [EncodedCircuit.toAssign, EncodedCircuit.evalWire]
      cases C.wire v a with
      | const _ => simp | input _ => simp
      | gate u' => by_cases huu : u = u' <;> simp [huu]
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨α, _, v, _, rfl⟩ := h
      simp only [map_mul, map_sub, eval_cvar, eval_cbar, EncodedCircuit.toAssign,
        EncodedCircuit.evalGate_eq]
      generalize C.op v = op; generalize C.evalWire α v false = b1
      cases op <;> cases b1 <;> simp [EncGateOp.eval]
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨α, _, v, _, rfl⟩ := h
      simp only [map_mul, map_sub, map_one, eval_cvar, eval_cbar, EncodedCircuit.toAssign,
        EncodedCircuit.evalGate_eq]
      generalize C.op v = op; generalize C.evalWire α v false = b1
      generalize C.evalWire α v true = b2
      cases op <;> cases b1 <;> cases b2 <;> simp [EncGateOp.eval]
    · simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨α, _, v, _, rfl⟩ := h
      simp only [map_mul, map_sub, eval_cvar, EncodedCircuit.toAssign,
        EncodedCircuit.evalGate_eq]
      generalize C.op v = op; generalize C.evalWire α v false = b1
      generalize C.evalWire α v true = b2
      cases op <;> cases b1 <;> cases b2 <;> simp [EncGateOp.eval]
  · exact eval_twinBoolAxioms_eq_zero C.toAssign hT

/-- Every size-`s` circuit `C` (`s ≥ 1`) computing `f` satisfies `circuitFormula s f`. -/
theorem satisfiesTwin_circuitFormula_toAssign {n s : ℕ} (hs : 1 ≤ s) (C : EncodedCircuit n s)
    {f : BitString n → Bool} (hf : C.eval = f) :
    SatisfiesTwin (circuitFormula s f) C.toAssign := by
  have hbase := satisfiesTwin_circuitNonOutput_toAssign C
  intro p hp
  simp only [circuitFormula, List.mem_append] at hp
  rcases hp with ((hS | hE) | hO) | hT
  · exact hbase p (by simp [hS])
  · exact hbase p (by simp [hE])
  · simp only [circuitOutputAxioms, show 0 < s by omega, ↓reduceDIte, List.mem_map] at hO
    obtain ⟨α, _, rfl⟩ := hO
    have hα : C.evalGate α ⟨s - 1, by omega⟩ = f α := by
      simpa [EncodedCircuit.eval, show 0 < s by omega] using congrFun hf α
    simp [map_sub, eval_cvar, eval_boolConst, EncodedCircuit.toAssign, hα]
  · exact hbase p (by simp [hT])

private theorem exists_of_bool_sum_eq_one {ι : Type*} [Fintype ι] (g : ι → Bool)
    (hsum : (∑ i : ι, bReal (g i)) = 1) : ∃ i : ι, g i = true := by
  by_contra hall
  push Not at hall
  have hf : ∀ i, g i = false := fun i ↦ Bool.eq_false_iff.mpr (hall i)
  simp [hf] at hsum

private theorem three_bool_sum_eq_one {a b c : Bool}
    (h : bReal a + bReal b + bReal c = 1) :
    (a = true ∧ b = false ∧ c = false) ∨
    (a = false ∧ b = true ∧ c = false) ∨
    (a = false ∧ b = false ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> simp at h <;> simp

/-- Every Boolean assignment `σ` satisfying `circuitFormula s f` decodes to a concrete
`C : EncodedCircuit n s` (`1 ≤ s`) computing `f` whose gate and wire evaluations equal
`σ (outWire α v)` and `σ (inWire α v a)` on every input `α`. -/
theorem encodedCircuit_of_satisfiesTwin {n s : ℕ} {f : BitString n → Bool}
    {σ : CircuitVar n s → Bool} (hσ : SatisfiesTwin (circuitFormula s f) σ) :
    1 ≤ s ∧ ∃ C : EncodedCircuit n s,
      C.eval = f ∧
      (∀ v, C.op v = .neg ↔ σ (.isNeg v) = true) ∧
      (∀ α v, σ (.outWire α v) = C.evalGate α v) ∧
      (∀ α v a, σ (.inWire α v a) = C.evalWire α v a) := by
  have hmemS : ∀ p ∈ circuitStructAxioms n s, eval (boolPoint ℝ (Lit.evalBool σ)) p = 0 :=
    fun p hp ↦ hσ p (by simp [circuitFormula, hp])
  have hmemE : ∀ p ∈ circuitEvalAxioms n s, eval (boolPoint ℝ (Lit.evalBool σ)) p = 0 :=
    fun p hp ↦ hσ p (by simp [circuitFormula, hp])
  have hmemO : ∀ p ∈ circuitOutputAxioms s f, eval (boolPoint ℝ (Lit.evalBool σ)) p = 0 :=
    fun p hp ↦ hσ p (by simp [circuitFormula, hp])
  have hs : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    have := hmemO 1 (by simp [circuitOutputAxioms, hs0])
    norm_num at this
  have hfn : ∀ v : Fin s,
      (σ (.isNeg v) = true ∧ σ (.isOr v) = false ∧ σ (.isAnd v) = false) ∨
      (σ (.isNeg v) = false ∧ σ (.isOr v) = true ∧ σ (.isAnd v) = false) ∨
      (σ (.isNeg v) = false ∧ σ (.isOr v) = false ∧ σ (.isAnd v) = true) := fun v ↦ by
    have h := hmemS (cvar (.isNeg v) + cvar (.isOr v) + cvar (.isAnd v) - 1) <| by
      simp only [circuitStructAxioms, List.mem_append]
      left; left; left; left; right
      exact List.mem_map_of_mem (List.mem_finRange v)
    simp only [map_sub, map_add, map_one, eval_cvar] at h
    exact three_bool_sum_eq_one (sub_eq_zero.mp h)
  have hfrom : ∀ (v : Fin s) (a : Bool),
      (σ (.isFromConst v a) = true ∧ σ (.isFromInput v a) = false ∧
        σ (.isFromGate v a) = false) ∨
      (σ (.isFromConst v a) = false ∧ σ (.isFromInput v a) = true ∧
        σ (.isFromGate v a) = false) ∨
      (σ (.isFromConst v a) = false ∧ σ (.isFromInput v a) = false ∧
        σ (.isFromGate v a) = true) := fun v a ↦ by
    have h := hmemS (cvar (.isFromConst v a) + cvar (.isFromInput v a) +
        cvar (.isFromGate v a) - 1) <| by
      simp only [circuitStructAxioms, List.mem_append]
      left; left; left; left; left; left; left
      exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
        List.mem_map_of_mem (by cases a <;> simp)⟩
    simp only [map_sub, map_add, map_one, eval_cvar] at h
    exact three_bool_sum_eq_one (sub_eq_zero.mp h)
  have hno_in0 : n = 0 → ∀ v a, σ (.isFromInput v a) = false := fun hn0 v a ↦ by
    have h := hmemS (cvar (.isFromInput v a)) <| by
      simp only [circuitStructAxioms, List.mem_append]
      left; left; left; left; left; right; simp only [hn0, ↓reduceIte]
      exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
        List.mem_map_of_mem (by cases a <;> simp)⟩
    simp only [eval_cvar] at h
    cases hx : σ (.isFromInput v a) <;> simp [hx] at h; rfl
  have hno_gate0 : ∀ (v : Fin s) (a : Bool), v.val = 0 → σ (.isFromGate v a) = false :=
    fun v a hv0 ↦ by
      have h := hmemS (cvar (.isFromGate v a)) <| by
        simp only [circuitStructAxioms, List.mem_append]
        left; left; left; left; left; left; right
        refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
        simp only [hv0, ↓reduceIte]
        exact List.mem_map_of_mem (by cases a <;> simp)
      simp only [eval_cvar] at h
      cases hx : σ (.isFromGate v a) <;> simp [hx] at h; rfl
  have hex_in : ∀ (hn : 0 < n) (v : Fin s) (a : Bool), ∃ i : Fin n, σ (.isInput v a i) = true :=
    fun hn v a ↦ by
      have h := hmemS ((∑ i : Fin n, cvar (.isInput v a i)) - 1) <| by
        simp only [circuitStructAxioms, List.mem_append]
        left; left; left; right; simp only [hn, ↓reduceIte]
        exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
          List.mem_map_of_mem (by cases a <;> simp)⟩
      simp only [map_sub, map_sum, map_one, eval_cvar] at h
      exact exists_of_bool_sum_eq_one _ (sub_eq_zero.mp h)
  have hex_gate : ∀ (v : Fin s) (hv : 0 < v.val) (a : Bool),
      ∃ u : Fin v.val, σ (.isGate v a u) = true := fun v hv a ↦ by
    have h := hmemS ((∑ u : Fin v.val, cvar (.isGate v a u)) - 1) <| by
      simp only [circuitStructAxioms, List.mem_append]
      left; left; right
      refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
      simp only [hv, ↓reduceIte]
      exact List.mem_map_of_mem (by cases a <;> simp)
    simp only [map_sub, map_sum, map_one, eval_cvar] at h
    exact exists_of_bool_sum_eq_one _ (sub_eq_zero.mp h)
  let mkOp (v : Fin s) : EncGateOp :=
    if σ (.isNeg v) then .neg else if σ (.isOr v) then .or else .and
  let mkWire (v : Fin s) (a : Bool) : EncWire n v.val :=
    if hfc : σ (.isFromConst v a) = true then .const (σ (.constVal v a))
    else if hfi : σ (.isFromInput v a) = true then
      have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hno_in0 hn0 v a] at hfi
      .input (Classical.choose (hex_in hn v a))
    else
      have hfg : σ (.isFromGate v a) = true := by
        rcases hfrom v a with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
        · exact (hfc h1).elim
        · exact (hfi h2).elim
        · exact h3
      have hv : 0 < v.val := Nat.pos_of_ne_zero fun hv0 ↦ by simp [hno_gate0 v a hv0] at hfg
      .gate (Classical.choose (hex_gate v hv a))
  let C : EncodedCircuit n s := ⟨mkOp, mkWire⟩
  have hwire_step : ∀ (α : BitString n) (v : Fin s) (a : Bool),
      (∀ u : Fin v.val, σ (.outWire α ⟨u.val, u.isLt.trans v.isLt⟩) =
        C.evalGate α ⟨u.val, u.isLt.trans v.isLt⟩) →
      σ (.inWire α v a) = C.evalWire α v a := by
    intro α v a ih
    dsimp only [EncodedCircuit.evalWire, C, mkWire]
    by_cases hfc : σ (.isFromConst v a) = true
    · simp only [hfc, ↓reduceDIte]
      have h := hmemE (cvar (.isFromConst v a) *
          (cvar (.inWire α v a) - cvar (.constVal v a))) <| by
        simp only [circuitEvalAxioms, List.mem_append]; left; left; left; left; left
        exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
          List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
            List.mem_map_of_mem (by cases a <;> simp)⟩⟩
      simp only [map_mul, map_sub, eval_cvar, hfc, bReal_true, one_mul] at h
      cases h1 : σ (.inWire α v a) <;> cases h2 : σ (.constVal v a) <;> simp_all
    · have hcw : C.wire v a =
          (if hfi : σ (.isFromInput v a) = true then
            .input (Classical.choose (hex_in (Nat.pos_of_ne_zero
              fun hn0 ↦ by simp [hno_in0 hn0 v a] at hfi) v a))
           else
            .gate (Classical.choose (hex_gate v (Nat.pos_of_ne_zero fun hv0 ↦ by
              have hfg : σ (.isFromGate v a) = true := by
                rcases hfrom v a with h | h | h <;> simp_all
              simp [hno_gate0 v a hv0] at hfg) a))) := by
        simp [C, mkWire, hfc]
      change _ = match C.wire v a with
        | .const b => b | .input i => α i | .gate u => C.evalGate α ⟨u.val, _⟩
      rw [hcw]
      by_cases hfi : σ (.isFromInput v a) = true
      · have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hno_in0 hn0 v a] at hfi
        let i := Classical.choose (hex_in hn v a)
        have hi : σ (.isInput v a i) = true := Classical.choose_spec (hex_in hn v a)
        simp only [hfi, ↓reduceDIte]
        have h := hmemE (cvar (.isFromInput v a) * cvar (.isInput v a i) *
            (cvar (.inWire α v a) - boolConst (α i))) <| by
          simp only [circuitEvalAxioms, List.mem_append]; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
            List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
              List.mem_flatMap.mpr ⟨a, by cases a <;> simp,
                List.mem_map_of_mem (List.mem_finRange i)⟩⟩⟩
        simp only [map_mul, map_sub, eval_cvar, eval_boolConst, hfi, hi, bReal_true, one_mul] at h
        cases h1 : σ (.inWire α v a) <;> cases h2 : α i <;> simp_all
      · have hfg : σ (.isFromGate v a) = true := by rcases hfrom v a with h | h | h <;> simp_all
        have hv : 0 < v.val := Nat.pos_of_ne_zero fun hv0 ↦ by simp [hno_gate0 v a hv0] at hfg
        let u := Classical.choose (hex_gate v hv a)
        have hu : σ (.isGate v a u) = true := Classical.choose_spec (hex_gate v hv a)
        have hfi_f : σ (.isFromInput v a) = false := Bool.eq_false_iff.mpr hfi
        simp only [hfi_f, Bool.false_eq_true, ↓reduceDIte]
        have h := hmemE (cvar (.isFromGate v a) * cvar (.isGate v a u) *
            (cvar (.inWire α v a) - cvar (.outWire α ⟨u.val, u.isLt.trans v.isLt⟩))) <| by
          simp only [circuitEvalAxioms, List.mem_append]; left; left; left; right
          exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
            List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
              List.mem_flatMap.mpr ⟨a, by cases a <;> simp,
                List.mem_map_of_mem (List.mem_finRange u)⟩⟩⟩
        simp only [map_mul, map_sub, eval_cvar, hfg, hu, bReal_true, one_mul] at h
        rw [← ih u]
        cases h1 : σ (.inWire α v a) <;>
          cases h2 : σ (.outWire α ⟨u.val, u.isLt.trans v.isLt⟩) <;> simp_all
  have hout : ∀ (α : BitString n) (k : ℕ) (hk : k < s),
      σ (.outWire α ⟨k, hk⟩) = C.evalGate α ⟨k, hk⟩ := by
    intro α k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      set v : Fin s := ⟨k, hk⟩
      have hw : ∀ a, σ (.inWire α v a) = C.evalWire α v a :=
        fun a ↦ hwire_step α v a fun u ↦ ih u.val u.isLt (u.isLt.trans hk)
      rw [EncodedCircuit.evalGate_eq, ← hw false, ← hw true]
      rcases hfn v with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hop : C.op v = .neg := by simp [C, mkOp, h1]
        rw [hop, EncGateOp.eval]
        have h := hmemE (cvar (.isNeg v) * (cvar (.outWire α v) - cbar (.inWire α v false))) <| by
          simp only [circuitEvalAxioms, List.mem_append]; left; left; right
          exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
            List.mem_map_of_mem (List.mem_finRange v)⟩
        simp only [map_mul, map_sub, eval_cvar, eval_cbar, h1, bReal_true, one_mul] at h
        cases ha : σ (.outWire α v) <;> cases hb : σ (.inWire α v false) <;> simp_all
      · have hop : C.op v = .or := by simp [C, mkOp, h1, h2]
        rw [hop, EncGateOp.eval]
        have h := hmemE (cvar (.isOr v) * (cvar (.outWire α v) -
            (1 - cbar (.inWire α v false) * cbar (.inWire α v true)))) <| by
          simp only [circuitEvalAxioms, List.mem_append]; left; right
          exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
            List.mem_map_of_mem (List.mem_finRange v)⟩
        simp only [map_mul, map_sub, map_one, eval_cvar, eval_cbar, h2, bReal_true, one_mul] at h
        cases ha : σ (.outWire α v) <;> cases hb : σ (.inWire α v false) <;>
          cases hc : σ (.inWire α v true) <;> simp_all
      · have hop : C.op v = .and := by simp [C, mkOp, h1, h2]
        rw [hop, EncGateOp.eval]
        have h := hmemE (cvar (.isAnd v) * (cvar (.outWire α v) -
            cvar (.inWire α v false) * cvar (.inWire α v true))) <| by
          simp only [circuitEvalAxioms, List.mem_append]; right
          exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
            List.mem_map_of_mem (List.mem_finRange v)⟩
        simp only [map_mul, map_sub, eval_cvar, h3, bReal_true, one_mul] at h
        cases ha : σ (.outWire α v) <;> cases hb : σ (.inWire α v false) <;>
          cases hc : σ (.inWire α v true) <;> simp_all
  have hout' : ∀ α (v : Fin s), σ (.outWire α v) = C.evalGate α v := fun α v ↦ hout α v.val v.isLt
  have hin' : ∀ α v a, σ (.inWire α v a) = C.evalWire α v a :=
    fun α v a ↦ hwire_step α v a fun _ ↦ hout' α _
  refine ⟨hs, C, funext fun α ↦ ?_, fun v ↦ ?_, hout', hin'⟩
  · simp only [EncodedCircuit.eval, show 0 < s by omega, ↓reduceDIte, ← hout']
    have h := hmemO (cvar (.outWire α ⟨s - 1, by omega⟩) - boolConst (f α)) <| by
      simp only [circuitOutputAxioms, show 0 < s by omega, ↓reduceDIte]
      exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ α))
    simp only [map_sub, eval_cvar, eval_boolConst] at h
    cases h1 : σ (.outWire α ⟨s - 1, by omega⟩) <;> cases h2 : f α <;> simp_all
  · dsimp only [C, mkOp]
    cases σ (.isNeg v) <;> cases σ (.isOr v) <;> simp

/-- Exact `{0, 1}`-satisfiability characterization of `Circuit_s(f)` (§2.3). -/
theorem isTwinSatisfiable_circuitFormula_iff {n s : ℕ} (f : BitString n → Bool) :
    IsTwinSatisfiable (circuitFormula s f) ↔ 1 ≤ s ∧ ∃ C : EncodedCircuit n s, C.eval = f := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨hs, C, hf⟩ ↦
    ⟨C.toAssign, satisfiesTwin_circuitFormula_toAssign hs C hf⟩⟩
  obtain ⟨hs, C, hf, -⟩ := encodedCircuit_of_satisfiesTwin hσ
  exact ⟨hs, C, hf⟩

/-- Exact `{0, 1}`-satisfiability characterization of `Circuit_s^mon(f)` (§2.3). -/
theorem isTwinSatisfiable_monotoneCircuitFormula_iff {n s : ℕ} (f : BitString n → Bool) :
    IsTwinSatisfiable (monotoneCircuitFormula s f) ↔
      1 ≤ s ∧ ∃ C : EncodedCircuit n s, C.IsMonotone ∧ C.eval = f := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [monotoneCircuitFormula, satisfiesTwin_restrict_iff] at hσ
    obtain ⟨hs, C, hf, hneg, -⟩ := encodedCircuit_of_satisfiesTwin hσ
    refine ⟨hs, C, fun v hv ↦ ?_, hf⟩
    have := (hneg v).mp hv
    simp [monotoneSubst] at this
  · rintro ⟨hs, C, hmon, hf⟩
    refine ⟨C.toAssign, (satisfiesTwin_restrict_iff _ _ _).mpr ?_⟩
    have heq : (monotoneSubst n s).evalBool C.toAssign = C.toAssign := by
      funext w
      cases w with
      | isNeg v => simp [monotoneSubst, EncodedCircuit.toAssign, hmon v]
      | _ => rfl
    rw [heq]
    exact satisfiesTwin_circuitFormula_toAssign hs C hf

/-! ### Translation Between `Cslib.Circuits` and `EncodedCircuit`, and `Cslib.MCSP` Bridge -/

/-- Translate a `Cslib.Circuits.Wire` to an `EncWire`. -/
@[expose]
def encWireOfCslib {n g : ℕ} : Wire n g → EncWire n g
  | .input i => .input i
  | .gate u => .gate u

/-- Translate a `Cslib` De Morgan straight-line `Program Boolean.signature n g` into an
`EncodedCircuit n g` with identical gate count `g`. -/
@[expose]
def encodedCircuitOfProgram {n : ℕ} :
    ∀ {g : ℕ}, Program Boolean.signature n g → EncodedCircuit n g
  | 0, .empty => ⟨Fin.elim0, fun v ↦ v.elim0⟩
  | g + 1, .gate p line =>
    let Cp := encodedCircuitOfProgram p
    let lastOp : EncGateOp := match line.op with
      | .const _ => .or
      | .not => .neg
      | .and => .and
      | .or => .or
    let lastWire (a : Bool) : EncWire n g := match line.op, line.wires with
      | .const b, _ => .const b
      | .not, ws => if a then .const false else encWireOfCslib (ws 0)
      | .and, ws => encWireOfCslib (ws (if a then 1 else 0))
      | .or, ws => encWireOfCslib (ws (if a then 1 else 0))
    { op := fun v ↦ if hv : v.val < g then Cp.op ⟨v.val, hv⟩ else lastOp
      wire := fun v a ↦
        if hv : v.val < g then
          match Cp.wire ⟨v.val, hv⟩ a with
          | .const b => .const b
          | .input i => .input i
          | .gate u => .gate ⟨u.val, u.isLt⟩
        else
          match lastWire a with
          | .const b => .const b
          | .input i => .input i
          | .gate u => .gate ⟨u.val, by omega⟩ }

@[simp] theorem encodedCircuitOfProgram_op_castSucc {n g : ℕ} (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) (u : Fin g) :
    (encodedCircuitOfProgram (Program.gate p line)).op u.castSucc =
      (encodedCircuitOfProgram p).op u := by simp [encodedCircuitOfProgram, u.isLt]
@[simp] theorem encodedCircuitOfProgram_op_last {n g : ℕ} (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) :
    (encodedCircuitOfProgram (Program.gate p line)).op (Fin.last g) =
      match line.op with | .const _ => .or | .not => .neg | .and => .and | .or => .or := by
  simp [encodedCircuitOfProgram]

/-- Evaluating gate `v` of `encodedCircuitOfProgram p` matches `p.eval Boolean.interpretation`. -/
theorem encodedCircuitOfProgram_evalGate {n g : ℕ} (p : Program Boolean.signature n g)
    (α : BitString n) (v : Fin g) :
    (encodedCircuitOfProgram p).evalGate α v = p.eval Boolean.interpretation α v := by
  induction p with
  | empty => exact v.elim0
  | @gate g p line ih =>
    have hprefix : ∀ (k : ℕ) (hk : k < g),
        (encodedCircuitOfProgram (Program.gate p line)).evalGate α ⟨k, by omega⟩ =
          (encodedCircuitOfProgram p).evalGate α ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro hk
        rw [EncodedCircuit.evalGate_eq, EncodedCircuit.evalGate_eq]
        have hw : ∀ a : Bool,
            (encodedCircuitOfProgram (Program.gate p line)).evalWire α ⟨k, by omega⟩ a =
              (encodedCircuitOfProgram p).evalWire α ⟨k, hk⟩ a := fun a ↦ by
          simp only [EncodedCircuit.evalWire, encodedCircuitOfProgram, hk, ↓reduceDIte]
          cases (encodedCircuitOfProgram p).wire ⟨k, hk⟩ a with
          | const _ => rfl
          | input _ => rfl
          | gate u => exact ihk u.val u.isLt (u.isLt.trans hk)
        rw [hw false, hw true]
        have hop : (encodedCircuitOfProgram (Program.gate p line)).op ⟨k, by omega⟩ =
            (encodedCircuitOfProgram p).op ⟨k, hk⟩ := by
          simp [encodedCircuitOfProgram, hk]
        rw [hop]
    by_cases hv : v.val < g
    · have h3 : (Program.gate p line).eval Boolean.interpretation α v =
          p.eval Boolean.interpretation α ⟨v.val, hv⟩ :=
        Program.eval_gate_castSucc p line Boolean.interpretation α ⟨v.val, hv⟩
      exact (hprefix v.val hv).trans ((ih ⟨v.val, hv⟩).trans h3.symm)
    · have hveq : v = Fin.last g := Fin.ext (by have := v.isLt; simp [Fin.last]; omega)
      subst hveq
      rw [EncodedCircuit.evalGate_eq, Program.eval_gate_last]
      have hw_eval : ∀ (a : Bool) (w : Wire n g),
          (encodedCircuitOfProgram (Program.gate p line)).wire (Fin.last g) a =
            (match w with | .input i => .input i | .gate u => .gate ⟨u.val, by simp [u.isLt]⟩) →
          (encodedCircuitOfProgram (Program.gate p line)).evalWire α (Fin.last g) a =
            p.trace Boolean.interpretation α w := fun a w hweq ↦ by
        rw [EncodedCircuit.evalWire, hweq]
        cases w with
        | input _ => rfl
        | gate u => exact (hprefix u.val u.isLt).trans (ih u)
      rcases line with ⟨op, ws⟩
      cases op with
      | const b =>
        simp [encodedCircuitOfProgram, EncodedCircuit.evalWire, EncGateOp.eval, Line.eval,
          Boolean.interpretation]
      | not =>
        have hop : (encodedCircuitOfProgram (Program.gate p ⟨.not, ws⟩)).op (Fin.last g) = .neg :=
          by simp [encodedCircuitOfProgram]
        rw [hop, EncGateOp.eval, hw_eval false (ws 0)
          (by cases h : ws 0 <;> simp [encodedCircuitOfProgram, encWireOfCslib, h])]
        rfl
      | and =>
        have hop : (encodedCircuitOfProgram (Program.gate p ⟨.and, ws⟩)).op (Fin.last g) = .and :=
          by simp [encodedCircuitOfProgram]
        rw [hop, EncGateOp.eval,
          hw_eval false (ws 0)
            (by cases h : ws 0 <;> simp [encodedCircuitOfProgram, encWireOfCslib, h]),
          hw_eval true (ws 1)
            (by cases h : ws 1 <;> simp [encodedCircuitOfProgram, encWireOfCslib, h])]
        rfl
      | or =>
        have hop : (encodedCircuitOfProgram (Program.gate p ⟨.or, ws⟩)).op (Fin.last g) = .or :=
          by simp [encodedCircuitOfProgram]
        rw [hop, EncGateOp.eval,
          hw_eval false (ws 0)
            (by cases h : ws 0 <;> simp [encodedCircuitOfProgram, encWireOfCslib, h]),
          hw_eval true (ws 1)
            (by cases h : ws 1 <;> simp [encodedCircuitOfProgram, encWireOfCslib, h])]
        rfl

/-- `encodedCircuitOfProgram` produces a monotone `EncodedCircuit` on any monotone program mapped to
the De Morgan basis. -/
theorem encodedCircuitOfProgram_mapOp_monotone {n g : ℕ}
    (p : Program Monotone.signature n g) :
    (encodedCircuitOfProgram (p.mapOp Monotone.toDeMorgan)).IsMonotone := by
  induction p with
  | empty => intro v; exact v.elim0
  | @gate g p line ih =>
    intro v
    by_cases hv : v.val < g
    · have hop : (encodedCircuitOfProgram ((Program.gate p line).mapOp Monotone.toDeMorgan)).op v =
          (encodedCircuitOfProgram (p.mapOp Monotone.toDeMorgan)).op ⟨v.val, hv⟩ := by
        simp [Program.mapOp, encodedCircuitOfProgram, hv]
      rw [hop]; exact ih ⟨v.val, hv⟩
    · rcases line with ⟨op, ws⟩
      have hgate : (Program.gate p ⟨op, ws⟩).mapOp Monotone.toDeMorgan =
          (p.mapOp Monotone.toDeMorgan).gate (Line.mapOp Monotone.toDeMorgan ⟨op, ws⟩) := rfl
      rw [hgate]
      rcases op with b | _ | _ <;>
        simp [encodedCircuitOfProgram, hv, Line.mapOp, Monotone.toDeMorgan]

/-- Pad `C : EncodedCircuit n s₀` (`1 ≤ s₀`) to any size `s ≥ s₀` with monotone repeater gates. -/
def EncodedCircuit.pad {n s₀ : ℕ} (C : EncodedCircuit n s₀) (hs₀ : 1 ≤ s₀) (s : ℕ) :
    EncodedCircuit n s where
  op v := if hv : v.val < s₀ then C.op ⟨v.val, hv⟩ else .or
  wire v a :=
    if hv : v.val < s₀ then
      match C.wire ⟨v.val, hv⟩ a with
      | .const b => .const b
      | .input i => .input i
      | .gate u => .gate ⟨u.val, u.isLt⟩
    else if a then .const false else .gate ⟨s₀ - 1, by omega⟩

/-- Padding preserves circuit evaluation and monotonicity. -/
theorem EncodedCircuit.pad_spec {n s₀ : ℕ} (C : EncodedCircuit n s₀) (hs₀ : 1 ≤ s₀)
    {s : ℕ} (hs : s₀ ≤ s) :
    (C.pad hs₀ s).eval = C.eval ∧ (C.IsMonotone → (C.pad hs₀ s).IsMonotone) := by
  have hpre : ∀ α (k : ℕ) (hk : k < s₀),
      (C.pad hs₀ s).evalGate α ⟨k, by omega⟩ = C.evalGate α ⟨k, hk⟩ := by
    intro α k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [evalGate_eq, evalGate_eq]
      have hw : ∀ a, (C.pad hs₀ s).evalWire α ⟨k, by omega⟩ a = C.evalWire α ⟨k, hk⟩ a := by
        intro a; simp only [evalWire, pad, hk, ↓reduceDIte]
        cases C.wire ⟨k, hk⟩ a with
        | const _ => rfl
        | input _ => rfl
        | gate u => exact ih u.val u.isLt (u.isLt.trans hk)
      rw [hw false, hw true]
      have hop : (C.pad hs₀ s).op ⟨k, by omega⟩ = C.op ⟨k, hk⟩ := by simp [pad, hk]
      rw [hop]
  refine ⟨funext fun α ↦ ?_, fun hmon v ↦ ?_⟩
  · simp only [eval, show 0 < s by omega, show 0 < s₀ by omega, ↓reduceDIte]
    by_cases hlt : s - 1 < s₀
    · have heq : s - 1 = s₀ - 1 := by omega
      simpa [heq] using hpre α (s - 1) hlt
    · rw [evalGate_eq]
      simp only [pad, hlt, ↓reduceDIte, EncGateOp.eval, evalWire, Bool.false_eq_true, ↓reduceIte,
        Bool.or_false]
      exact hpre α (s₀ - 1) (by omega)
  · simp only [pad]; split_ifs with hv
    · exact hmon ⟨v.val, hv⟩
    · decide

/-- Convert any `c : Circuit Boolean.signature n 1` to `C : EncodedCircuit n s` (`s ≥ c.size + 1`),
preserving monotonicity. -/
theorem encodedCircuit_of_booleanCircuit {n s : ℕ} (c : Circuit Boolean.signature n 1)
    (hs : c.size + 1 ≤ s) :
    ∃ C : EncodedCircuit n s,
      (∀ α, C.eval α = c.eval Boolean.interpretation α 0) ∧
      ((encodedCircuitOfProgram c.program).IsMonotone → C.IsMonotone) := by
  let Cp := encodedCircuitOfProgram c.program
  let C1 : EncodedCircuit n (c.size + 1) :=
    { op := fun v ↦ if hv : v.val < c.size then Cp.op ⟨v.val, hv⟩ else .or
      wire := fun v a ↦
        if hv : v.val < c.size then
          match Cp.wire ⟨v.val, hv⟩ a with
          | .const b => .const b
          | .input i => .input i
          | .gate u => .gate ⟨u.val, u.isLt⟩
        else if a then .const false else
          match c.outputs 0 with
          | .input i => .input i
          | .gate u => .gate ⟨u.val, by omega⟩ }
  have hpre : ∀ α (k : ℕ) (hk : k < c.size),
      C1.evalGate α ⟨k, by omega⟩ = Cp.evalGate α ⟨k, hk⟩ := by
    intro α k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [EncodedCircuit.evalGate_eq, EncodedCircuit.evalGate_eq]
      have hw : ∀ a, C1.evalWire α ⟨k, by omega⟩ a = Cp.evalWire α ⟨k, hk⟩ a := fun a ↦ by
        simp only [EncodedCircuit.evalWire, C1, hk, ↓reduceDIte]
        cases Cp.wire ⟨k, hk⟩ a with
        | const _ => rfl
        | input _ => rfl
        | gate u => exact ih u.val u.isLt (u.isLt.trans hk)
      rw [hw false, hw true]
      have hop : C1.op ⟨k, by omega⟩ = Cp.op ⟨k, hk⟩ := by simp [C1, hk]
      rw [hop]
  have hC1 : ∀ α, C1.eval α = c.eval Boolean.interpretation α 0 := fun α ↦ by
    simp only [EncodedCircuit.eval, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    rw [EncodedCircuit.evalGate_eq]
    have hop : C1.op ⟨c.size, by omega⟩ = .or := by simp [C1]
    have hw2 : C1.evalWire α ⟨c.size, by omega⟩ true = false := by
      simp [EncodedCircuit.evalWire, C1]
    have hw1 : C1.wire ⟨c.size, by omega⟩ false =
        (match c.outputs 0 with | .input i => .input i | .gate u => .gate u) := by
      simp [C1]
    rw [hop, hw2, EncGateOp.eval, Bool.or_false, Circuit.eval, Function.comp_apply,
      EncodedCircuit.evalWire, hw1]
    cases c.outputs 0 with
    | input _ => rfl
    | gate u =>
      exact (hpre α u.val u.isLt).trans (encodedCircuitOfProgram_evalGate c.program α u)
  have hpad := C1.pad_spec (by omega) hs
  refine ⟨C1.pad (by omega) s, fun α ↦ (congrFun hpad.1 α).trans (hC1 α), fun hno ↦ hpad.2 ?_⟩
  intro v; simp only [C1]; split_ifs with hv
  · exact hno ⟨v.val, hv⟩
  · decide

/-- Convert any `c : Circuit Monotone.signature n 1` to a monotone `C : EncodedCircuit n s`
(`s ≥ c.size + 1`). -/
theorem encodedCircuit_of_monotoneCircuit {n s : ℕ} (c : Circuit Monotone.signature n 1)
    (hs : c.size + 1 ≤ s) :
    ∃ C : EncodedCircuit n s,
      C.IsMonotone ∧ ∀ α, C.eval α = c.eval Monotone.interpretation α 0 := by
  let cB : Circuit Boolean.signature n 1 := c.mapOp Monotone.toDeMorgan
  obtain ⟨C, hev, hmon⟩ := encodedCircuit_of_booleanCircuit cB (by simpa [cB] using hs)
  exact ⟨C, hmon (encodedCircuitOfProgram_mapOp_monotone c.program),
    fun α ↦ (hev α).trans (by
      simpa [cB, Circuit.eval, Program.trace] using
        congrArg (fun ev ↦ Wire.elim α ev (c.outputs 0))
          (Program.eval_mapOp (φ := Monotone.toDeMorgan)
            (I := Monotone.interpretation) (J := Boolean.interpretation) c.program α))⟩

private def trEncWire {n k : ℕ} : EncWire n k → Wire n (2 + k)
  | .const false => .gate ⟨0, by omega⟩
  | .const true => .gate ⟨1, by omega⟩
  | .input i => .input i
  | .gate u => .gate ⟨2 + u.val, by omega⟩

private def buildCslibProg {n s : ℕ} (C : EncodedCircuit n s) :
    ∀ (k : ℕ), k ≤ s → Program Boolean.signature n (2 + k)
  | 0, _ =>
    (Program.empty.gate ⟨Boolean.Op.const false, Fin.elim0⟩).gate
      ⟨Boolean.Op.const true, Fin.elim0⟩
  | k + 1, hk =>
    let v : Fin s := ⟨k, hk⟩
    let ln : Line Boolean.signature n (2 + k) := match C.op v with
      | .neg => ⟨.not, fun _ ↦ trEncWire (C.wire v false)⟩
      | .or => ⟨.or, ![trEncWire (C.wire v false), trEncWire (C.wire v true)]⟩
      | .and => ⟨.and, ![trEncWire (C.wire v false), trEncWire (C.wire v true)]⟩
    (buildCslibProg C k (by omega)).gate ln

/-- Convert any `C : EncodedCircuit n s` (`1 ≤ s`) to a `Cslib` De Morgan circuit of size at most
`s + 2` (sharing two global constant gates). -/
theorem booleanCircuit_of_encodedCircuit {n s : ℕ} (hs : 1 ≤ s) (C : EncodedCircuit n s) :
    ∃ c : Circuit Boolean.signature n 1,
      c.Computes Boolean.interpretation (single C.eval) ∧ c.size ≤ s + 2 := by
  have hbuild : ∀ (k : ℕ) (hk : k ≤ s) (α : BitString n),
      (buildCslibProg C k hk).eval Boolean.interpretation α ⟨0, by omega⟩ = false ∧
      (buildCslibProg C k hk).eval Boolean.interpretation α ⟨1, by omega⟩ = true ∧
      ∀ (j : ℕ) (hj : j < k),
        (buildCslibProg C k hk).eval Boolean.interpretation α ⟨2 + j, by omega⟩ =
          C.evalGate α ⟨j, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk α
      refine ⟨?_, ?_, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
      · exact (Program.eval_gate_castSucc
          (Program.empty.gate ⟨Boolean.Op.const false, Fin.elim0⟩)
          ⟨Boolean.Op.const true, Fin.elim0⟩ Boolean.interpretation α ⟨0, by omega⟩).trans
          (Program.eval_gate_last Program.empty ⟨Boolean.Op.const false, Fin.elim0⟩
            Boolean.interpretation α)
      · exact Program.eval_gate_last _ _ Boolean.interpretation α
    | succ k ih =>
      intro hk α
      obtain ⟨hf0, ht0, hj0⟩ := ih (by omega) α
      have hcast : ∀ (m : ℕ) (hm : m < 2 + k),
          (buildCslibProg C (k + 1) hk).eval Boolean.interpretation α ⟨m, by omega⟩ =
            (buildCslibProg C k (by omega)).eval Boolean.interpretation α ⟨m, hm⟩ := fun m hm ↦ by
        simpa [buildCslibProg] using
          Program.eval_gate_castSucc (buildCslibProg C k (by omega)) _ Boolean.interpretation α
            ⟨m, hm⟩
      refine ⟨(hcast 0 (by omega)).trans hf0, (hcast 1 (by omega)).trans ht0, fun j hj ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | hjeq
      · exact (hcast (2 + j) (by omega)).trans (hj0 j hlt)
      · subst hjeq
        change (buildCslibProg C (j + 1) hk).eval Boolean.interpretation α
            (Fin.last (2 + j)) = _
        rw [EncodedCircuit.evalGate_eq]
        dsimp only [buildCslibProg]
        rw [Program.eval_gate_last]
        have htw : ∀ a : Bool,
            Wire.elim α ((buildCslibProg C j (by omega)).eval Boolean.interpretation α)
              (trEncWire (C.wire ⟨j, hk⟩ a)) = C.evalWire α ⟨j, hk⟩ a := fun a ↦ by
          dsimp only [EncodedCircuit.evalWire]
          rcases C.wire ⟨j, hk⟩ a with (_ | _) | _ | u
          · exact hf0
          · exact ht0
          · rfl
          · exact hj0 u.val u.isLt
        cases C.op ⟨j, hk⟩ <;>
          simp [Line.eval, Boolean.interpretation, EncGateOp.eval, htw false, htw true]
  let c : Circuit Boolean.signature n 1 := ⟨buildCslibProg C s le_rfl,
    fun _ ↦ .gate ⟨2 + (s - 1), by omega⟩⟩
  refine ⟨c, fun α ↦ funext fun i ↦ ?_, show 2 + s ≤ s + 2 by omega⟩
  cases Fin.eq_zero i
  simp only [c, Circuit.eval, Function.comp_apply, Program.trace, Wire.elim, single,
    EncodedCircuit.eval, show 0 < s by omega, ↓reduceDIte]
  exact (hbuild s le_rfl α).2.2 (s - 1) (by omega)

/-- **Bridge to `Cslib.MCSP`**: yes-instances of `Cslib.MCSP` correspond directly to
`{0, 1}`-satisfiability of `circuitFormula`. -/
theorem mcsp_bridge_circuitFormula {n s : ℕ} (f : BitString n → Bool) :
    (⟨n, MCSP.truthTable n f, s⟩ ∈ MCSP → IsTwinSatisfiable (circuitFormula (s + 1) f)) ∧
    (IsTwinSatisfiable (circuitFormula s f) → ⟨n, MCSP.truthTable n f, s + 2⟩ ∈ MCSP) := by
  constructor
  · intro hmem
    obtain ⟨c, hc, hsz⟩ := MCSP.mem_iff_exists_circuit.mp hmem
    obtain ⟨C, hev, -⟩ := encodedCircuit_of_booleanCircuit c (Nat.succ_le_succ hsz)
    refine (isTwinSatisfiable_circuitFormula_iff f).mpr ⟨by omega, C, funext fun α ↦ ?_⟩
    have hcα := congrFun (hc α) 0
    simpa [MCSP.Instance.function, single] using (hev α).trans hcα
  · intro hsat
    obtain ⟨hs, C, rfl⟩ := (isTwinSatisfiable_circuitFormula_iff f).mp hsat
    obtain ⟨c, hc, hsz⟩ := booleanCircuit_of_encodedCircuit hs C
    exact MCSP.mem_iff_exists_circuit.mpr ⟨c, by simpa [MCSP.Instance.function] using hc, hsz⟩

/-! ### Universal Shannon Truth-Table Circuits (General and Monotone) -/

private def shannonBooleanCircuit : ∀ {n : ℕ}, (BitString n → Bool) → Circuit Boolean.signature n 1
  | 0, f => gateCircuit Boolean.signature (.const (f Fin.elim0))
  | n + 1, f =>
    let x0 : Circuit Boolean.signature (n + 1) 1 := Circuit.wiring Boolean.signature (fun _ ↦ 0)
    let nx0 := (gateCircuit Boolean.signature .not).comp x0
    let c0 := (shannonBooleanCircuit (fun y ↦ f (Fin.cons false y))).mapInputs Fin.succ
    let c1 := (shannonBooleanCircuit (fun y ↦ f (Fin.cons true y))).mapInputs Fin.succ
    let t1 := (gateCircuit Boolean.signature .and).comp (Circuit.pi ![x0, c1])
    let t0 := (gateCircuit Boolean.signature .and).comp (Circuit.pi ![nx0, c0])
    (gateCircuit Boolean.signature .or).comp (Circuit.pi ![t1, t0])

private theorem shannonBooleanCircuit_spec {n : ℕ} (f : BitString n → Bool) :
    (shannonBooleanCircuit f).size + 4 ≤ 5 * 2 ^ n ∧
    ∀ α, (shannonBooleanCircuit f).eval Boolean.interpretation α 0 = f α := by
  induction n with
  | zero =>
    refine ⟨by simp [shannonBooleanCircuit], fun α ↦ ?_⟩
    have : α = Fin.elim0 := funext fun i ↦ i.elim0
    subst this; simp [shannonBooleanCircuit, Boolean.interpretation]
  | succ n ih =>
    obtain ⟨hsz0, hev0⟩ := ih (fun y ↦ f (Fin.cons false y))
    obtain ⟨hsz1, hev1⟩ := ih (fun y ↦ f (Fin.cons true y))
    refine ⟨?_, fun α ↦ ?_⟩
    · simp only [shannonBooleanCircuit, Circuit.size_comp, gateCircuit_size, Circuit.size_pi,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.size_wiring,
        Circuit.mapInputs_size, pow_succ]
      omega
    · simp only [shannonBooleanCircuit, Circuit.eval_comp, gateCircuit_eval,
        Boolean.interpretation, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one,
        Circuit.eval_wiring, Function.comp_apply, Circuit.eval_mapInputs, hev0, hev1]
      have hcons : ∀ b, α 0 = b → Fin.cons b (α ∘ Fin.succ) = α := fun b hb ↦
        funext fun i ↦ Fin.cases hb.symm (fun _ ↦ rfl) i
      cases h0 : α 0 <;> simp [hcons _ h0]

private def shannonMonotoneCircuit :
    ∀ {n : ℕ}, (BitString n → Bool) → Circuit Monotone.signature n 1
  | 0, f => gateCircuit Monotone.signature (.const (f Fin.elim0))
  | n + 1, f =>
    let x0 : Circuit Monotone.signature (n + 1) 1 := Circuit.wiring Monotone.signature (fun _ ↦ 0)
    let c0 := (shannonMonotoneCircuit (fun y ↦ f (Fin.cons false y))).mapInputs Fin.succ
    let c1 := (shannonMonotoneCircuit (fun y ↦ f (Fin.cons true y))).mapInputs Fin.succ
    let t1 := (gateCircuit Monotone.signature .and).comp (Circuit.pi ![x0, c1])
    (gateCircuit Monotone.signature .or).comp (Circuit.pi ![t1, c0])

private theorem shannonMonotoneCircuit_spec {n : ℕ} {f : BitString n → Bool} (hf : Monotone f) :
    (shannonMonotoneCircuit f).size + 2 ≤ 3 * 2 ^ n ∧
    ∀ α, (shannonMonotoneCircuit f).eval Monotone.interpretation α 0 = f α := by
  induction n with
  | zero =>
    refine ⟨by simp [shannonMonotoneCircuit], fun α ↦ ?_⟩
    have : α = Fin.elim0 := funext fun i ↦ i.elim0
    subst this; simp [shannonMonotoneCircuit, Monotone.interpretation]
  | succ n ih =>
    have hf0 : Monotone (fun y : BitString n ↦ f (Fin.cons false y)) := fun y₁ y₂ hy ↦
      hf fun i ↦ Fin.cases le_rfl (fun j ↦ hy j) i
    have hf1 : Monotone (fun y : BitString n ↦ f (Fin.cons true y)) := fun y₁ y₂ hy ↦
      hf fun i ↦ Fin.cases le_rfl (fun j ↦ hy j) i
    obtain ⟨hsz0, hev0⟩ := ih hf0
    obtain ⟨hsz1, hev1⟩ := ih hf1
    refine ⟨?_, fun α ↦ ?_⟩
    · simp only [shannonMonotoneCircuit, Circuit.size_comp, gateCircuit_size, Circuit.size_pi,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.size_wiring,
        Circuit.mapInputs_size, pow_succ]
      omega
    · simp only [shannonMonotoneCircuit, Circuit.eval_comp, gateCircuit_eval,
        Monotone.interpretation, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one,
        Circuit.eval_wiring, Function.comp_apply, Circuit.eval_mapInputs, hev0, hev1]
      have hcons : ∀ b, α 0 = b → Fin.cons b (α ∘ Fin.succ) = α := fun b hb ↦
        funext fun i ↦ Fin.cases hb.symm (fun _ ↦ rfl) i
      have hle : f (Fin.cons false (α ∘ Fin.succ)) ≤ f (Fin.cons true (α ∘ Fin.succ)) :=
        hf fun i ↦ by refine Fin.cases ?_ (fun _ ↦ le_rfl) i; exact Bool.false_le _
      cases h0 : α 0
      · simp [hcons false h0]
      · simp only [Bool.true_and, hcons true h0]
        cases hfv : f (Fin.cons false (α ∘ Fin.succ)) <;> cases htv : f α <;>
          first | rfl | (rw [hcons true h0, hfv, htv] at hle; exact absurd hle (by decide))

/-- Universal satisfiability of `circuitFormula s f` for `n ≤ 1` (`s ≥ 1`) or `s ≥ 5 * 2 ^ n`. -/
theorem isTwinSatisfiable_circuitFormula_of_trivial {n s : ℕ} (f : BitString n → Bool)
    (h : (n ≤ 1 ∧ 1 ≤ s) ∨ 5 * 2 ^ n ≤ s) : IsTwinSatisfiable (circuitFormula s f) := by
  refine (isTwinSatisfiable_circuitFormula_iff f).mpr ?_
  rcases h with ⟨hn, hs⟩ | hbig
  · refine ⟨hs, ?_⟩
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · let C1 : EncodedCircuit 0 1 := ⟨fun _ ↦ .or, fun _ _ ↦ .const (f Fin.elim0)⟩
      refine ⟨C1.pad le_rfl s, (C1.pad_spec le_rfl hs).1.trans (funext fun α ↦ ?_)⟩
      have : α = Fin.elim0 := funext fun i ↦ i.elim0
      subst this
      simp [EncodedCircuit.eval, EncodedCircuit.evalGate_eq, EncodedCircuit.evalWire, C1,
        EncGateOp.eval]
    · let a0 := f (fun _ ↦ false)
      let a1 := f (fun _ ↦ true)
      let C1 : EncodedCircuit 1 1 :=
        if a0 = a1 then ⟨fun _ ↦ .or, fun _ _ ↦ .const a0⟩
        else if a1 then ⟨fun _ ↦ .or, fun _ a ↦ if a then .const false else .input 0⟩
        else ⟨fun _ ↦ .neg, fun _ _ ↦ .input 0⟩
      refine ⟨C1.pad le_rfl s, (C1.pad_spec le_rfl hs).1.trans (funext fun α ↦ ?_)⟩
      have hα : α = fun _ ↦ α 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      conv_rhs => rw [hα]
      cases h0 : α 0 <;> cases ha0 : a0 <;> cases ha1 : a1 <;>
        simp [C1, a0, a1, ha0, ha1, h0, EncodedCircuit.eval, EncodedCircuit.evalGate_eq,
          EncodedCircuit.evalWire, EncGateOp.eval]
  · have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    obtain ⟨hsz, hev⟩ := shannonBooleanCircuit_spec f
    have hle : (shannonBooleanCircuit f).size + 1 ≤ s := by omega
    obtain ⟨C, hC, -⟩ := encodedCircuit_of_booleanCircuit (shannonBooleanCircuit f) hle
    exact ⟨by omega, C, funext fun α ↦ (hC α).trans (hev α)⟩

/-- Universal satisfiability of `monotoneCircuitFormula s f` for every monotone `f` when `n ≤ 1`
(`s ≥ 1`) or `s ≥ 5 * 2 ^ n`. -/
theorem isTwinSatisfiable_monotoneCircuitFormula_of_trivial {n s : ℕ} {f : BitString n → Bool}
    (hf : Monotone f) (h : (n ≤ 1 ∧ 1 ≤ s) ∨ 5 * 2 ^ n ≤ s) :
    IsTwinSatisfiable (monotoneCircuitFormula s f) := by
  refine (isTwinSatisfiable_monotoneCircuitFormula_iff f).mpr ?_
  rcases h with ⟨hn, hs⟩ | hbig
  · refine ⟨hs, ?_⟩
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · let C1 : EncodedCircuit 0 1 := ⟨fun _ ↦ .or, fun _ _ ↦ .const (f Fin.elim0)⟩
      have hpad := C1.pad_spec le_rfl hs
      refine ⟨C1.pad le_rfl s, hpad.2 (fun _ ↦ by dsimp [C1]; decide),
        hpad.1.trans (funext fun α ↦ ?_)⟩
      have : α = Fin.elim0 := funext fun i ↦ i.elim0
      subst this
      simp [EncodedCircuit.eval, EncodedCircuit.evalGate_eq, EncodedCircuit.evalWire, C1,
        EncGateOp.eval]
    · let a0 := f (fun _ ↦ false)
      let a1 := f (fun _ ↦ true)
      have hle : a0 ≤ a1 := hf fun _ ↦ Bool.false_le _
      let C1 : EncodedCircuit 1 1 :=
        if a0 = a1 then ⟨fun _ ↦ .or, fun _ _ ↦ .const a0⟩
        else ⟨fun _ ↦ .or, fun _ a ↦ if a then .const false else .input 0⟩
      have hpad := C1.pad_spec le_rfl hs
      refine ⟨C1.pad le_rfl s, hpad.2 (fun _ ↦ by dsimp [C1]; split_ifs <;> decide),
        hpad.1.trans (funext fun α ↦ ?_)⟩
      have hα : α = fun _ ↦ α 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      conv_rhs => rw [hα]
      cases h0 : α 0 <;> cases ha0 : a0 <;> cases ha1 : a1
      all_goals
        first
        | (exfalso; rw [ha0, ha1] at hle; exact absurd hle (by decide))
        | simp_all [C1, a0, a1, EncodedCircuit.eval, EncodedCircuit.evalGate_eq,
            EncodedCircuit.evalWire, EncGateOp.eval]
  · have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    obtain ⟨hsz, hev⟩ := shannonMonotoneCircuit_spec hf
    have hle : (shannonMonotoneCircuit f).size + 1 ≤ s := by omega
    obtain ⟨C, hmon, hC⟩ := encodedCircuit_of_monotoneCircuit (shannonMonotoneCircuit f) hle
    exact ⟨by omega, C, hmon, funext fun α ↦ (hC α).trans (hev α)⟩

end Papers.arxiv_2311_12994
