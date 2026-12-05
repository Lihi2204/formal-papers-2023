module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.Logics
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Foundations.Syntax.PrefixParser
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Encodings and Exact Model-Checking Algorithm for `rPCTL` (Section 3.2)

This module defines the multi-tape binary encodings (`encCompOp`, `encTruthVal`, `encRatDTMC`,
`encRPCTLFormula`, `encRPCTLMCInstance`), the `rPCTL` model-checking decision problem
`rPCTLModelChecking`, and the exact bottom-up model-checking algorithm `evalRPCTL` /
`decideRPCTLMC`, together with its full semantic soundness proof (`evalRPCTL_spec`,
`decideRPCTLMC_eq_true_iff`).

Polynomial-time computability (`Cslib.Complexity.P`) is proved in
`Papers.arxiv_2306_05806.RPCTLModelChecking`.
-/

public section

namespace Papers.arxiv_2306_05806

open Turing.MultiTapeTM Cslib.LinearAlgebra
open scoped Matrix

/-! ### List Helper Lemmas -/

private theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

private theorem sum_map_range (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-! ### Semantics Bridge for `ℕ`-Indexed Atomic Propositions -/

/-- Convert a valid `RatDTMC` into a semantic `DTMC (Fin M.numStates) ℕ` whose labeling matches
`M.labelAt` on indices `< M.numAP`. -/
@[expose, simps] def RatDTMC.toNatDTMC (M : RatDTMC) (hM : M.Valid) : DTMC (Fin M.numStates) ℕ where
  init := ⟨M.init, hM.2.1⟩
  trans i j := (M.transEntry i.1 j.1 : ℝ)
  trans_nonneg i j := Rat.cast_nonneg.mpr (hM.2.2.2.2.1 i.1 i.2 j.1 j.2)
  trans_sum_one i := by
    have hsum := hM.2.2.2.2.2.1 i.1 i.2
    exact_mod_cast hsum
  label i := {p : ℕ | p < M.numAP ∧ M.labelAt i.1 p = true}

/-- Whether all atomic propositions occurring in `φ` lie below `numAP`. -/
@[expose] def PCTLFormula.ValidAP (numAP : ℕ) : PCTLFormula ℕ → Prop
  | .atom p => p < numAP
  | .neg φ => φ.ValidAP numAP
  | .and φ₁ φ₂ => φ₁.ValidAP numAP ∧ φ₂.ValidAP numAP
  | .or φ₁ φ₂ => φ₁.ValidAP numAP ∧ φ₂.ValidAP numAP
  | .imp φ₁ φ₂ => φ₁.ValidAP numAP ∧ φ₂.ValidAP numAP
  | .probNext _ _ φ => φ.ValidAP numAP
  | .probEventually _ _ φ => φ.ValidAP numAP
  | .probAlways _ _ φ => φ.ValidAP numAP

@[simp] theorem PCTLFormula.validAP_atom (numAP p : ℕ) :
    (PCTLFormula.atom p).ValidAP numAP ↔ p < numAP := Iff.rfl
@[simp] theorem PCTLFormula.validAP_neg (numAP : ℕ) (φ : PCTLFormula ℕ) :
    (PCTLFormula.neg φ).ValidAP numAP ↔ φ.ValidAP numAP := Iff.rfl
theorem PCTLFormula.validAP_and (numAP : ℕ) (φ₁ φ₂ : PCTLFormula ℕ) :
    (PCTLFormula.and φ₁ φ₂).ValidAP numAP ↔ φ₁.ValidAP numAP ∧ φ₂.ValidAP numAP := Iff.rfl
theorem PCTLFormula.validAP_or (numAP : ℕ) (φ₁ φ₂ : PCTLFormula ℕ) :
    (PCTLFormula.or φ₁ φ₂).ValidAP numAP ↔ φ₁.ValidAP numAP ∧ φ₂.ValidAP numAP := Iff.rfl
theorem PCTLFormula.validAP_imp (numAP : ℕ) (φ₁ φ₂ : PCTLFormula ℕ) :
    (PCTLFormula.imp φ₁ φ₂).ValidAP numAP ↔ φ₁.ValidAP numAP ∧ φ₂.ValidAP numAP := Iff.rfl
@[simp] theorem PCTLFormula.validAP_probNext (numAP : ℕ) (op : CompOp) (lam : ℚ)
    (φ : PCTLFormula ℕ) : (PCTLFormula.probNext op lam φ).ValidAP numAP ↔ φ.ValidAP numAP :=
  Iff.rfl
@[simp] theorem PCTLFormula.validAP_probEventually (numAP : ℕ) (op : CompOp) (lam : ℚ)
    (φ : PCTLFormula ℕ) :
    (PCTLFormula.probEventually op lam φ).ValidAP numAP ↔ φ.ValidAP numAP := Iff.rfl
@[simp] theorem PCTLFormula.validAP_probAlways (numAP : ℕ) (op : CompOp) (lam : ℚ)
    (φ : PCTLFormula ℕ) : (PCTLFormula.probAlways op lam φ).ValidAP numAP ↔ φ.ValidAP numAP :=
  Iff.rfl

/-! ### Multi-Tape Binary Encodings -/

instance instFinEnumCompOp : FinEnum CompOp :=
  FinEnum.ofList [.lt, .le, .eq, .ge, .gt] fun x => by cases x <;> simp

instance instFinEnumTruthVal : FinEnum TruthVal :=
  FinEnum.ofList [.v0000, .v0001, .v0011, .v0111, .v1111] fun x => by cases x <;> simp

/-- Unary-rank binary encoding of `CompOp`. -/
abbrev encCompOp : CompOp ↪ List Bool := encFinEnum CompOp

/-- Unary-rank binary encoding of `TruthVal`. -/
abbrev encTruthVal : TruthVal ↪ List Bool := encFinEnum TruthVal

/-- Structured binary encoding of a `RatDTMC` with unary state/AP dimensions and framed binary
rational transition entries. -/
enc_structure encRatDTMC : RatDTMC where
  numStates : encUnary,
  init : encUnary,
  trans : (encList (encList encRat)),
  numAP : encUnary,
  label : (encList (encList encBool))

/-- Operator tags for prefix-serialized `rPCTL` formulas. -/
inductive RPCTLTokenKind : Type
  | atom
  | neg
  | and
  | or
  | imp
  | probNext
  | probEventually
  | probAlways
  deriving DecidableEq, Repr

instance instFinEnumRPCTLTokenKind : FinEnum RPCTLTokenKind :=
  FinEnum.ofList
    [.atom, .neg, .and, .or, .imp, .probNext, .probEventually, .probAlways]
    fun x => by cases x <;> simp

/-- Unary-rank binary encoding of `RPCTLTokenKind`. -/
abbrev encRPCTLTokenKind : RPCTLTokenKind ↪ List Bool := encFinEnum RPCTLTokenKind

/-- A single token in the prefix serialization of an `rPCTL` formula. -/
@[ext]
structure RPCTLToken where
  /-- Operator tag. -/
  kind : RPCTLTokenKind
  /-- Atomic proposition index (used when `kind = .atom`, else `0`). -/
  atom : ℕ
  /-- Comparator (used on probabilistic operators, else `.ge`). -/
  op : CompOp
  /-- Rational threshold (used on probabilistic operators, else `0`). -/
  lam : ℚ
  deriving DecidableEq, Repr

/-- Structured binary encoding of an `RPCTLToken`. -/
enc_structure encRPCTLToken : RPCTLToken where
  kind : encRPCTLTokenKind,
  atom : encUnary,
  op : encCompOp,
  lam : encRat

/-- Prefix token list of an `rPCTL` / `PCTL(◇,□)` formula over `ℕ`. -/
@[expose] def PCTLFormula.tokens : PCTLFormula ℕ → List RPCTLToken
  | .atom p => [⟨.atom, p, .ge, 0⟩]
  | .neg φ => ⟨.neg, 0, .ge, 0⟩ :: φ.tokens
  | .and φ₁ φ₂ => ⟨.and, 0, .ge, 0⟩ :: (φ₁.tokens ++ φ₂.tokens)
  | .or φ₁ φ₂ => ⟨.or, 0, .ge, 0⟩ :: (φ₁.tokens ++ φ₂.tokens)
  | .imp φ₁ φ₂ => ⟨.imp, 0, .ge, 0⟩ :: (φ₁.tokens ++ φ₂.tokens)
  | .probNext op lam φ => ⟨.probNext, 0, op, lam⟩ :: φ.tokens
  | .probEventually op lam φ => ⟨.probEventually, 0, op, lam⟩ :: φ.tokens
  | .probAlways op lam φ => ⟨.probAlways, 0, op, lam⟩ :: φ.tokens

private def readRPCTLToken (tok : RPCTLToken) : Option (Cslib.PrefixParser.Step (PCTLFormula ℕ)) :=
  match tok.kind with
  | .atom => some (.atom (.atom tok.atom))
  | .neg => some (.unary .neg)
  | .and => some (.binary .and)
  | .or => some (.binary .or)
  | .imp => some (.binary .imp)
  | .probNext => some (.unary (.probNext tok.op tok.lam))
  | .probEventually => some (.unary (.probEventually tok.op tok.lam))
  | .probAlways => some (.unary (.probAlways tok.op tok.lam))

private theorem parseFuel_rpctl_tokens (φ : PCTLFormula ℕ) (rest : List RPCTLToken) :
    ∀ fuel, φ.tokens.length ≤ fuel →
      Cslib.PrefixParser.parseFuel readRPCTLToken fuel (φ.tokens ++ rest) = some (φ, rest) := by
  induction φ generalizing rest with
  | atom p =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [PCTLFormula.tokens] at hfuel
    | succ fuel => simp [PCTLFormula.tokens, Cslib.PrefixParser.parseFuel, readRPCTLToken]
  | neg ψ ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [PCTLFormula.tokens] at hfuel
    | succ fuel =>
      simp only [PCTLFormula.tokens, List.length_cons] at hfuel
      simp only [PCTLFormula.tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readRPCTLToken]
      rw [ih rest fuel (by omega)]
      rfl
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [PCTLFormula.tokens] at hfuel
    | succ fuel =>
      simp only [PCTLFormula.tokens, List.length_cons, List.length_append] at hfuel
      simp only [PCTLFormula.tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readRPCTLToken]
      rw [ih₁ (ψ₂.tokens ++ rest) fuel (by omega)]
      dsimp only [bind, Option.bind]
      rw [ih₂ rest fuel (by omega)]
      rfl
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [PCTLFormula.tokens] at hfuel
    | succ fuel =>
      simp only [PCTLFormula.tokens, List.length_cons, List.length_append] at hfuel
      simp only [PCTLFormula.tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readRPCTLToken]
      rw [ih₁ (ψ₂.tokens ++ rest) fuel (by omega)]
      dsimp only [bind, Option.bind]
      rw [ih₂ rest fuel (by omega)]
      rfl
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [PCTLFormula.tokens] at hfuel
    | succ fuel =>
      simp only [PCTLFormula.tokens, List.length_cons, List.length_append] at hfuel
      simp only [PCTLFormula.tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readRPCTLToken]
      rw [ih₁ (ψ₂.tokens ++ rest) fuel (by omega)]
      dsimp only [bind, Option.bind]
      rw [ih₂ rest fuel (by omega)]
      rfl
  | probNext op lam ψ ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [PCTLFormula.tokens] at hfuel
    | succ fuel =>
      simp only [PCTLFormula.tokens, List.length_cons] at hfuel
      simp only [PCTLFormula.tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readRPCTLToken]
      rw [ih rest fuel (by omega)]
      rfl
  | probEventually op lam ψ ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [PCTLFormula.tokens] at hfuel
    | succ fuel =>
      simp only [PCTLFormula.tokens, List.length_cons] at hfuel
      simp only [PCTLFormula.tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readRPCTLToken]
      rw [ih rest fuel (by omega)]
      rfl
  | probAlways op lam ψ ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [PCTLFormula.tokens] at hfuel
    | succ fuel =>
      simp only [PCTLFormula.tokens, List.length_cons] at hfuel
      simp only [PCTLFormula.tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readRPCTLToken]
      rw [ih rest fuel (by omega)]
      rfl

theorem PCTLFormula.tokens_injective : Function.Injective PCTLFormula.tokens := by
  intro φ₁ φ₂ h
  have h1 := Cslib.PrefixParser.decode_tokens parseFuel_rpctl_tokens φ₁
  have h2 := Cslib.PrefixParser.decode_tokens parseFuel_rpctl_tokens φ₂
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- Prefix-serialized binary encoding of `RPCTLFormula ℕ`. -/
@[expose] def encRPCTLFormula : RPCTLFormula ℕ ↪ List Bool where
  toFun φ := encList encRPCTLToken φ.tokens
  inj' _ _ h := PCTLFormula.tokens_injective ((encList encRPCTLToken).injective h)

/-- An instance `(M, φ, t)` of the `rPCTL` model-checking problem (Section 3.2, `main.tex:441`). -/
@[ext]
structure RPCTLMCInstance where
  /-- Rational finite-state DTMC `M`. -/
  dtmc : RatDTMC
  /-- `rPCTL` formula `φ`. -/
  formula : RPCTLFormula ℕ
  /-- Target robustness threshold `t ∈ 𝔹₄`. -/
  threshold : TruthVal
  deriving DecidableEq, Repr

/-- Structured binary encoding of an `RPCTLMCInstance`. -/
enc_structure encRPCTLMCInstance : RPCTLMCInstance where
  dtmc : encRatDTMC,
  formula : encRPCTLFormula,
  threshold : encTruthVal

/-- The `rPCTL` model-checking decision problem (`main.tex:441`):
`(M, φ, t)` is a yes-instance iff `M` is a valid rational DTMC, `φ` has valid thresholds in `[0, 1]`
and atoms below `M.numAP`, and `t ≤ V_M(M.init, φ)`. -/
@[expose] def rPCTLModelChecking : Set RPCTLMCInstance :=
  {inst | ∃ hM : inst.dtmc.Valid,
    inst.formula.ValidThresholds ∧
    inst.formula.ValidAP inst.dtmc.numAP ∧
    inst.threshold ≤ inst.formula.rEval (inst.dtmc.toNatDTMC hM) ⟨inst.dtmc.init, hM.2.1⟩}

/-! ### Exact Rational List Summation and Input Validation -/

/-- Exact sum of a list of rationals via left fold. -/
@[expose] def ratListSum (l : List ℚ) : ℚ :=
  l.foldl (· + ·) 0

private theorem ratListSum_eq_sum (l : List ℚ) : ratListSum l = l.sum := by
  have hgen : ∀ (xs : List ℚ) (acc : ℚ), xs.foldl (· + ·) acc = acc + xs.sum := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.sum_cons, ih, add_assoc]
  simpa [ratListSum] using hgen l 0

private theorem ratListSum_map_range_eq_fin_sum (n : ℕ) (f : ℕ → ℚ) :
    ratListSum ((List.range n).map f) = ∑ j : Fin n, f j.1 := by
  rw [ratListSum_eq_sum, sum_map_range, Fin.sum_univ_eq_sum_range]

/-- Decidable well-formedness check for `RatDTMC`. -/
@[expose] def checkValidDTMC (M : RatDTMC) : Bool :=
  decide (0 < M.numStates) &&
  decide (M.init < M.numStates) &&
  decide (M.trans.length = M.numStates) &&
  M.trans.all (fun r => decide (r.length = M.numStates)) &&
  (List.range M.numStates).all (fun i =>
    (List.range M.numStates).all (fun j => decide ((0 : ℚ) ≤ M.transEntry i j))) &&
  (List.range M.numStates).all (fun i =>
    decide (ratListSum ((List.range M.numStates).map (fun j => M.transEntry i j)) = 1)) &&
  decide (M.label.length = M.numStates) &&
  M.label.all (fun r => decide (r.length = M.numAP))

theorem checkValidDTMC_eq_true_iff (M : RatDTMC) :
    checkValidDTMC M = true ↔ M.Valid := by
  simp only [checkValidDTMC, RatDTMC.valid_iff, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, ratListSum_map_range_eq_fin_sum, and_assoc]

/-- Check validity of a single `rPCTL` token against `numAP`. -/
@[expose] def checkValidToken (numAP : ℕ) (tok : RPCTLToken) : Bool :=
  match tok.kind with
  | .atom => decide (tok.atom < numAP)
  | .probNext | .probEventually | .probAlways =>
      decide ((0 : ℚ) ≤ tok.lam) && decide (tok.lam ≤ 1)
  | _ => true

/-- Check threshold and atom validity of an `rPCTL` formula via its prefix token list. -/
@[expose] def checkValidFormula (numAP : ℕ) (φ : RPCTLFormula ℕ) : Bool :=
  φ.tokens.all (checkValidToken numAP)

theorem checkValidFormula_eq_true_iff (numAP : ℕ) (φ : RPCTLFormula ℕ) :
    checkValidFormula numAP φ = true ↔ φ.ValidThresholds ∧ φ.ValidAP numAP := by
  induction φ with
  | atom p =>
    simp [checkValidFormula, PCTLFormula.tokens, checkValidToken]
  | neg ψ ih =>
    simpa [checkValidFormula, PCTLFormula.tokens, checkValidToken] using ih
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [checkValidFormula, PCTLFormula.tokens, List.all_cons, List.all_append,
      checkValidToken, Bool.true_and, Bool.and_eq_true, PCTLFormula.validThresholds_and,
      PCTLFormula.validAP_and] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]; tauto
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [checkValidFormula, PCTLFormula.tokens, List.all_cons, List.all_append,
      checkValidToken, Bool.true_and, Bool.and_eq_true, PCTLFormula.validThresholds_or,
      PCTLFormula.validAP_or] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]; tauto
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [checkValidFormula, PCTLFormula.tokens, List.all_cons, List.all_append,
      checkValidToken, Bool.true_and, Bool.and_eq_true, PCTLFormula.validThresholds_imp,
      PCTLFormula.validAP_imp] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]; tauto
  | probNext op lam ψ ih =>
    simp only [checkValidFormula, PCTLFormula.tokens, List.all_cons, checkValidToken,
      Bool.and_eq_true, decide_eq_true_eq, PCTLFormula.validThresholds_probNext,
      PCTLFormula.validAP_probNext] at ih ⊢
    rw [ih]; tauto
  | probEventually op lam ψ ih =>
    simp only [checkValidFormula, PCTLFormula.tokens, List.all_cons, checkValidToken,
      Bool.and_eq_true, decide_eq_true_eq, PCTLFormula.validThresholds_probEventually,
      PCTLFormula.validAP_probEventually] at ih ⊢
    rw [ih]; tauto
  | probAlways op lam ψ ih =>
    simp only [checkValidFormula, PCTLFormula.tokens, List.all_cons, checkValidToken,
      Bool.and_eq_true, decide_eq_true_eq, PCTLFormula.validThresholds_probAlways,
      PCTLFormula.validAP_probAlways] at ih ⊢
    rw [ih]; tauto

/-! ### Graph Reachability and BSCC Masks -/

/-- Boolean entry lookup in a `List (List Bool)` matrix. -/
@[expose] def boolMatGet (R : List (List Bool)) (i j : ℕ) : Bool :=
  (R.getD i []).getD j false

/-- Identity Boolean matrix of size `n × n`. -/
@[expose] def initReachMatrix (n : ℕ) : List (List Bool) :=
  (List.range n).map fun i => (List.range n).map fun j => decide (i = j)

theorem initReachMatrix_shape (n : ℕ) :
    (initReachMatrix n).length = n ∧ ∀ r ∈ initReachMatrix n, r.length = n := by
  refine ⟨by simp [initReachMatrix], fun r hr => ?_⟩
  simp only [initReachMatrix, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp

/-- One step of Boolean graph reachability expansion:
`R_{k+1}(i, j) = R_k(i, j) ∨ ∃ u, R_k(i, u) ∧ δ(u, j) > 0`. -/
@[expose] def reachStep (M : RatDTMC) (R : List (List Bool)) : List (List Bool) :=
  (List.range M.numStates).map fun i =>
    (List.range M.numStates).map fun j =>
      boolMatGet R i j ||
      (List.range M.numStates).any fun u =>
        boolMatGet R i u && decide ((0 : ℚ) < M.transEntry u j)

/-- All-pairs graph reachability matrix computed in `M.numStates` steps. -/
@[expose] def reachMatrix (M : RatDTMC) : List (List Bool) :=
  (List.range M.numStates).foldl (fun R _ => reachStep M R) (initReachMatrix M.numStates)

private theorem boolMatGet_initReachMatrix {n i j : ℕ} (hi : i < n) (hj : j < n) :
    boolMatGet (initReachMatrix n) i j = decide (i = j) := by
  rw [boolMatGet, initReachMatrix, getD_map_range _ _ hi, getD_map_range _ _ hj]

private theorem boolMatGet_reachStep (M : RatDTMC) (R : List (List Bool)) {i j : ℕ}
    (hi : i < M.numStates) (hj : j < M.numStates) :
    boolMatGet (reachStep M R) i j =
      (boolMatGet R i j ||
        (List.range M.numStates).any fun u =>
          boolMatGet R i u && decide ((0 : ℚ) < M.transEntry u j)) := by
  rw [boolMatGet, reachStep, getD_map_range _ _ hi, getD_map_range _ _ hj]

private theorem reachWithin_mono_step {n : ℕ} (M : DTMC (Fin n) ℕ) :
    ∀ (k : ℕ) (a b : Fin n), M.GraphReachWithin k a b → M.GraphReachWithin (k + 1) a b
  | 0, _, _, hab => Or.inl hab
  | _ + 1, _, _, Or.inl hab => Or.inl hab
  | k + 1, _, _, Or.inr ⟨w, haw, hwb⟩ => Or.inr ⟨w, haw, reachWithin_mono_step M k w _ hwb⟩

private theorem reachWithin_append_step {n : ℕ} (M : DTMC (Fin n) ℕ) :
    ∀ (k : ℕ) (a b c : Fin n),
      M.GraphReachWithin k a b → M.StepRel b c → M.GraphReachWithin (k + 1) a c
  | 0, _, _, _, hab, hbc => by subst hab; exact Or.inr ⟨_, hbc, rfl⟩
  | k + 1, _, _, _, Or.inl hab, hbc => by
      subst hab
      exact Or.inr ⟨_, hbc, by cases k <;> exact Or.inl rfl⟩
  | k + 1, _, _, _, Or.inr ⟨w, haw, hwb⟩, hbc =>
      Or.inr ⟨w, haw, reachWithin_append_step M k w _ _ hwb hbc⟩

private theorem reachWithin_split_last {n : ℕ} (M : DTMC (Fin n) ℕ) :
    ∀ (k : ℕ) (a c : Fin n),
      M.GraphReachWithin (k + 1) a c →
      M.GraphReachWithin k a c ∨
        ∃ u : Fin n, M.GraphReachWithin k a u ∧ M.StepRel u c
  | 0, _, _, Or.inl rfl => Or.inl rfl
  | 0, a, _, Or.inr ⟨w, haw, hwc⟩ => by subst hwc; exact Or.inr ⟨a, rfl, haw⟩
  | k + 1, _, _, Or.inl rfl => Or.inl (Or.inl rfl)
  | k + 1, _, c, Or.inr ⟨w, haw, hwc⟩ =>
      match reachWithin_split_last M k w c hwc with
      | Or.inl hwc' => Or.inl (Or.inr ⟨w, haw, hwc'⟩)
      | Or.inr ⟨u, hwu, huc⟩ => Or.inr ⟨u, Or.inr ⟨w, haw, hwu⟩, huc⟩

private theorem reachStep_spec_iter (M : RatDTMC) (hM : M.Valid) :
    ∀ (k : ℕ) (i j : Fin M.numStates),
      boolMatGet ((List.range k).foldl (fun R _ => reachStep M R) (initReachMatrix M.numStates))
        i.1 j.1 = true ↔
      (M.toNatDTMC hM).GraphReachWithin k i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [List.range_zero, List.foldl_nil, boolMatGet_initReachMatrix i.2 j.2,
      decide_eq_true_eq, DTMC.graphReachWithin_zero, Fin.ext_iff]
  | succ k ih =>
    intro i j
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      boolMatGet_reachStep M _ i.2 j.2]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (h | ⟨u, hu, hiu, huj⟩)
      · exact reachWithin_mono_step (M.toNatDTMC hM) k i j ((ih i j).mp h)
      · have hstep : (M.toNatDTMC hM).StepRel ⟨u, hu⟩ j := by
          exact Rat.cast_pos (K := ℝ).mpr huj
        exact reachWithin_append_step (M.toNatDTMC hM) k i ⟨u, hu⟩ j
          ((ih i ⟨u, hu⟩).mp hiu) hstep
    · intro h
      rcases reachWithin_split_last (M.toNatDTMC hM) k i j h with hprev | ⟨u, hiu, huj⟩
      · exact Or.inl ((ih i j).mpr hprev)
      · right
        exact ⟨u.1, u.2, (ih i u).mpr hiu, Rat.cast_pos (K := ℝ).mp huj⟩

theorem reachMatrix_spec (M : RatDTMC) (hM : M.Valid) (i j : Fin M.numStates) :
    boolMatGet (reachMatrix M) i.1 j.1 = true ↔ (M.toNatDTMC hM).GraphReach i j := by
  rw [reachMatrix, reachStep_spec_iter M hM M.numStates i j]
  simpa [Fintype.card_fin] using (DTMC.graphReach_iff_within_card (M.toNatDTMC hM) i j).symm

theorem reachStep_shape (M : RatDTMC) (R : List (List Bool)) :
    (reachStep M R).length = M.numStates ∧ ∀ r ∈ reachStep M R, r.length = M.numStates := by
  refine ⟨by simp [reachStep], fun r hr => ?_⟩
  simp only [reachStep, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp

/-- Boolean mask of states belonging to some BSCC. -/
@[expose] def inBSCCMask (M : RatDTMC) (R : List (List Bool)) : List Bool :=
  (List.range M.numStates).map fun s =>
    (List.range M.numStates).all fun t => !boolMatGet R s t || boolMatGet R t s

/-- Boolean mask of `DTMC.BSCCSub A`. -/
@[expose] def bsccSubMask (M : RatDTMC) (R : List (List Bool)) (A : List Bool) : List Bool :=
  let bscc := inBSCCMask M R
  (List.range M.numStates).map fun s =>
    bscc.getD s false &&
    (List.range M.numStates).all fun t => !boolMatGet R s t || A.getD t false

/-- Boolean mask of `DTMC.BSCCInter A`. -/
@[expose] def bsccInterMask (M : RatDTMC) (R : List (List Bool)) (A : List Bool) : List Bool :=
  let bscc := inBSCCMask M R
  (List.range M.numStates).map fun s =>
    bscc.getD s false &&
    (List.range M.numStates).any fun t => boolMatGet R s t && A.getD t false

/-- Boolean mask of states that can reach at least one state in `T`. -/
@[expose] def canReachMask (M : RatDTMC) (R : List (List Bool)) (T : List Bool) : List Bool :=
  (List.range M.numStates).map fun s =>
    (List.range M.numStates).any fun t => boolMatGet R s t && T.getD t false

private theorem inBSCCMask_spec (M : RatDTMC) (hM : M.Valid) (s : Fin M.numStates) :
    (inBSCCMask M (reachMatrix M)).getD s.1 false = true ↔ (M.toNatDTMC hM).InBSCC s := by
  rw [inBSCCMask, getD_map_range _ _ s.2]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, DTMC.inBSCC_iff]
  constructor
  · intro h t hst
    rcases h t.1 t.2 with hno | hyes
    · exact False.elim (hno ((reachMatrix_spec M hM s t).mpr hst))
    · exact (reachMatrix_spec M hM t s).mp hyes
  · intro h t ht
    by_cases hst : boolMatGet (reachMatrix M) s.1 t = true
    · exact Or.inr ((reachMatrix_spec M hM ⟨t, ht⟩ s).mpr
        (h ⟨t, ht⟩ ((reachMatrix_spec M hM s ⟨t, ht⟩).mp hst)))
    · exact Or.inl hst

private theorem bsccSubMask_spec (M : RatDTMC) (hM : M.Valid) (A : List Bool)
    (s : Fin M.numStates) :
    (bsccSubMask M (reachMatrix M) A).getD s.1 false = true ↔
      s ∈ (M.toNatDTMC hM).BSCCSub {u : Fin M.numStates | A.getD u.1 false = true} := by
  rw [bsccSubMask, getD_map_range _ _ s.2]
  simp only [Bool.and_eq_true, inBSCCMask_spec M hM s, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, DTMC.mem_bsccSub_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h t hst => ?_, fun h t ht => ?_⟩
  · rcases h t.1 t.2 with hno | hyes
    · exact False.elim (hno ((reachMatrix_spec M hM s t).mpr hst))
    · exact hyes
  · by_cases hst : boolMatGet (reachMatrix M) s.1 t = true
    · exact Or.inr (h ⟨t, ht⟩ ((reachMatrix_spec M hM s ⟨t, ht⟩).mp hst))
    · exact Or.inl hst

private theorem bsccInterMask_spec (M : RatDTMC) (hM : M.Valid) (A : List Bool)
    (s : Fin M.numStates) :
    (bsccInterMask M (reachMatrix M) A).getD s.1 false = true ↔
      s ∈ (M.toNatDTMC hM).BSCCInter {u : Fin M.numStates | A.getD u.1 false = true} := by
  rw [bsccInterMask, getD_map_range _ _ s.2]
  simp only [Bool.and_eq_true, inBSCCMask_spec M hM s, List.any_eq_true, List.mem_range,
    DTMC.mem_bsccInter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun ⟨t, ht, hst, hA⟩ => ?_, fun ⟨t, hst, hA⟩ => ?_⟩
  · exact ⟨⟨t, ht⟩, (reachMatrix_spec M hM s ⟨t, ht⟩).mp hst, hA⟩
  · exact ⟨t.1, t.2, (reachMatrix_spec M hM s t).mpr hst, hA⟩

private theorem canReachMask_spec (M : RatDTMC) (hM : M.Valid) (T : List Bool)
    (s : Fin M.numStates) :
    (canReachMask M (reachMatrix M) T).getD s.1 false = true ↔
      ∃ t : Fin M.numStates, T.getD t.1 false = true ∧ (M.toNatDTMC hM).GraphReach s t := by
  rw [canReachMask, getD_map_range _ _ s.2]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨t, ht, hst, hT⟩
    exact ⟨⟨t, ht⟩, hT, (reachMatrix_spec M hM s ⟨t, ht⟩).mp hst⟩
  · rintro ⟨t, hT, hst⟩
    exact ⟨t.1, t.2, (reachMatrix_spec M hM s t).mpr hst, hT⟩

/-! ### Reachability Linear System via `Cslib.LinearAlgebra.ratSolve` -/

/-- Build the `n × n` rational linear system `A x = b` whose unique solution is the reachability
probability vector `s ↦ μ_s(ReachEvent T)`. -/
@[expose] def buildReachSystem (M : RatDTMC) (R : List (List Bool)) (T : List Bool) :
    LinearSystemInput :=
  let canR := canReachMask M R T
  let rows : List (List ℚ) := (List.range M.numStates).map fun i =>
    if T.getD i false || !canR.getD i false then
      (List.range M.numStates).map fun j => if i = j then (1 : ℚ) else 0
    else
      (List.range M.numStates).map fun j =>
        (if i = j then (1 : ℚ) else 0) - M.transEntry i j
  let rhs : List ℚ := (List.range M.numStates).map fun i =>
    if T.getD i false then (1 : ℚ) else 0
  ⟨⟨M.numStates, M.numStates, rows⟩, rhs⟩

/-- Solve for the exact rational reachability probability vector via Bareiss elimination. -/
@[expose] def computeReachProbs (M : RatDTMC) (R : List (List Bool)) (T : List Bool) : List ℚ :=
  ((ratSolve (buildReachSystem M R T)).solution).getD (List.replicate M.numStates 0)

theorem computeReachProbs_spec (M : RatDTMC) (hM : M.Valid) (T : List Bool) :
    (computeReachProbs M (reachMatrix M) T).length = M.numStates ∧
    ∀ i : Fin M.numStates,
      ((computeReachProbs M (reachMatrix M) T).getD i.1 0 : ℝ) =
        (M.toNatDTMC hM).prob i
          (DTMC.ReachEvent {s : Fin M.numStates | T.getD s.1 false = true}) := by
  classical
  set sys := buildReachSystem M (reachMatrix M) T
  set A : Matrix (Fin M.numStates) (Fin M.numStates) ℚ := sys.matrix.toMatrix
  set b : Fin M.numStates → ℚ := fun i => sys.rhs.getD i.1 0
  set Tset : Set (Fin M.numStates) := {s | T.getD s.1 false = true}
  have hrow_eq : ∀ (i j : Fin M.numStates),
      A i j =
        if T.getD i.1 false || !(canReachMask M (reachMatrix M) T).getD i.1 false then
          (if i = j then 1 else 0)
        else
          (if i = j then 1 else 0) - M.transEntry i.1 j.1 := by
    intro i j
    simp only [A, sys, buildReachSystem, Cslib.RowTable.toMatrix_apply, Cslib.RowTable.entry]
    rw [getD_map_range _ _ i.2]
    by_cases hcond : (T.getD i.1 false || !(canReachMask M (reachMatrix M) T).getD i.1 false) = true
    · simp only [hcond, ↓reduceIte]
      rw [getD_map_range _ _ j.2]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hij, hij']
    · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
      rw [getD_map_range _ _ j.2]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hij, hij']
  have hb_eq : ∀ i : Fin M.numStates, b i = if T.getD i.1 false then 1 else 0 := by
    intro i
    simp only [b, sys, buildReachSystem]
    rw [getD_map_range _ _ i.2]
  have hmul_real : ∀ (y : Fin M.numStates → ℚ) (i : Fin M.numStates),
      ((A *ᵥ y) i : ℝ) =
        if i ∈ Tset ∨ ¬ ∃ t ∈ Tset, (M.toNatDTMC hM).GraphReach i t then
          (y i : ℝ)
        else
          (y i : ℝ) - ∑ j : Fin M.numStates, (M.toNatDTMC hM).trans i j * (y j : ℝ) := by
    intro y i
    have hcond :
        (T.getD i.1 false || !(canReachMask M (reachMatrix M) T).getD i.1 false) = true ↔
        i ∈ Tset ∨ ¬ ∃ t ∈ Tset, (M.toNatDTMC hM).GraphReach i t := by
      rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne, canReachMask_spec M hM T i]
      rfl
    have hsum : (A *ᵥ y) i = ∑ j : Fin M.numStates, A i j * y j := rfl
    rw [hsum, Rat.cast_sum]
    by_cases hc : i ∈ Tset ∨ ¬ ∃ t ∈ Tset, (M.toNatDTMC hM).GraphReach i t
    · rw [ite_eq_left_iff.mpr fun h => False.elim (h hc)]
      have hcb : (T.getD i.1 false || !(canReachMask M (reachMatrix M) T).getD i.1 false) = true :=
        hcond.mpr hc
      have hent : ∀ j : Fin M.numStates,
          ((A i j * y j : ℚ) : ℝ) = if i = j then (y j : ℝ) else 0 := by
        intro j
        rw [hrow_eq i j]
        simp only [hcb, ↓reduceIte]
        split_ifs <;> simp
      simp [hent]
    · rw [ite_eq_right_iff.mpr fun h => False.elim (hc h)]
      have hcb : (T.getD i.1 false || !(canReachMask M (reachMatrix M) T).getD i.1 false) = false :=
        Bool.eq_false_iff.mpr fun h => hc (hcond.mp h)
      have hent : ∀ j : Fin M.numStates,
          ((A i j * y j : ℚ) : ℝ) =
            (if i = j then (y j : ℝ) else 0) - (M.toNatDTMC hM).trans i j * (y j : ℝ) := by
        intro j
        rw [hrow_eq i j]
        simp only [hcb, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hij
        · simp [RatDTMC.toNatDTMC, sub_mul]
        · simp [RatDTMC.toNatDTMC]
      simp [hent, Finset.sum_sub_distrib]
  -- Homogeneous uniqueness: `A *ᵥ y = 0 → y = 0`, via `DTMC.reachProb_unique`!
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
    let x₁ : Fin M.numStates → ℝ := fun s =>
      (M.toNatDTMC hM).prob s (DTMC.ReachEvent Tset) + (y s : ℝ)
    have huniq := (M.toNatDTMC hM).reachProb_unique Tset x₁
      (fun s hs => by
        have h0 := congrArg (fun v => (v s : ℝ)) hy
        rw [Pi.zero_apply, Rat.cast_zero, hmul_real y s,
          ite_eq_left_iff.mpr fun h => False.elim (h (Or.inl hs))] at h0
        simp [x₁, h0, (M.toNatDTMC hM).prob_reachEvent_eq_one_of_mem hs])
      (fun s hno => by
        have hno' : ¬ ∃ t ∈ Tset, (M.toNatDTMC hM).GraphReach s t :=
          fun ⟨t, ht, hr⟩ => hno t ht hr
        have h0 := congrArg (fun v => (v s : ℝ)) hy
        rw [Pi.zero_apply, Rat.cast_zero, hmul_real y s,
          ite_eq_left_iff.mpr fun h => False.elim (h (Or.inr hno'))] at h0
        simp [x₁, h0, (M.toNatDTMC hM).prob_reachEvent_eq_zero_of_not_reach hno])
      (fun s hs hreach => by
        have h0 := congrArg (fun v => (v s : ℝ)) hy
        have hnot : ¬ (s ∈ Tset ∨ ¬ ∃ t ∈ Tset, (M.toNatDTMC hM).GraphReach s t) :=
          not_or.mpr ⟨hs, not_not.mpr hreach⟩
        rw [Pi.zero_apply, Rat.cast_zero, hmul_real y s,
          ite_eq_right_iff.mpr fun h => False.elim (hnot h)] at h0
        have hy_eq : (y s : ℝ) =
            ∑ s' : Fin M.numStates, (M.toNatDTMC hM).trans s s' * (y s' : ℝ) := by linarith
        simp only [x₁, mul_add, Finset.sum_add_distrib, ← hy_eq,
          ← (M.toNatDTMC hM).prob_reachEvent_eq_sum_of_notMem hs])
    funext s
    have hs_eq := huniq s
    have hy0 : (y s : ℝ) = 0 := by linarith [show x₁ s = _ from hs_eq]
    exact Rat.cast_eq_zero.mp hy0
  have hsurj : Function.Surjective A.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨x_ex, hx_ex⟩ := hsurj b
  have hspec := ratSolve_spec sys
  rcases hsol : (ratSolve sys).solution with _ | x_list
  · exact False.elim ((hspec.2.mp hsol) ⟨x_ex, hx_ex⟩)
  · obtain ⟨hlen, hAx⟩ := hspec.1 x_list hsol
    have hcomp : computeReachProbs M (reachMatrix M) T = x_list := by
      simp [computeReachProbs, sys, hsol]
    rw [hcomp]
    refine ⟨hlen, fun i => ?_⟩
    let x_vec : Fin M.numStates → ℚ := fun j => x_list.getD j.1 0
    have hAx' : A *ᵥ x_vec = b := hAx
    have huniq := (M.toNatDTMC hM).reachProb_unique Tset (fun s => (x_vec s : ℝ))
      (fun s hs => by
        have h0 := congrArg (fun v => (v s : ℝ)) hAx'
        rw [hmul_real x_vec s, ite_eq_left_iff.mpr fun h => False.elim (h (Or.inl hs)),
          hb_eq s] at h0
        have hTs : T.getD s.1 false = true := hs
        rw [hTs] at h0
        simpa using h0)
      (fun s hno => by
        have hno' : ¬ ∃ t ∈ Tset, (M.toNatDTMC hM).GraphReach s t :=
          fun ⟨t, ht, hr⟩ => hno t ht hr
        have h0 := congrArg (fun v => (v s : ℝ)) hAx'
        rw [hmul_real x_vec s, ite_eq_left_iff.mpr fun h => False.elim (h (Or.inr hno')),
          hb_eq s] at h0
        have hTs : T.getD s.1 false = false := Bool.eq_false_iff.mpr fun hs =>
          hno s hs Relation.ReflTransGen.refl
        rw [hTs] at h0
        simpa using h0)
      (fun s hs hreach => by
        have h0 := congrArg (fun v => (v s : ℝ)) hAx'
        have hnot : ¬ (s ∈ Tset ∨ ¬ ∃ t ∈ Tset, (M.toNatDTMC hM).GraphReach s t) :=
          not_or.mpr ⟨hs, not_not.mpr hreach⟩
        rw [hmul_real x_vec s, ite_eq_right_iff.mpr fun h => False.elim (hnot h), hb_eq s] at h0
        have hTs : T.getD s.1 false = false := Bool.eq_false_iff.mpr hs
        simp only [hTs, Bool.false_eq_true, ite_false, Rat.cast_zero] at h0
        linarith)
    exact huniq i

/-! ### Bottom-Up `rPCTL` Evaluation Algorithm -/

/-- Compute one-step transition probabilities into a Boolean state mask `T`. -/
@[expose] def computeNextProbs (M : RatDTMC) (T : List Bool) : List ℚ :=
  (List.range M.numStates).map fun i =>
    ratListSum ((List.range M.numStates).map fun j =>
      if T.getD j false then M.transEntry i j else 0)

/-- Compute safety probabilities `1 - μ_s(ReachEvent (¬A))`. -/
@[expose] def computeSafeProbs (M : RatDTMC) (R : List (List Bool)) (A : List Bool) : List ℚ :=
  let compA := (List.range M.numStates).map fun s => !(A.getD s false)
  let rProbs := computeReachProbs M R compA
  (List.range M.numStates).map fun s => (1 : ℚ) - rProbs.getD s 0

/-- Extract the `k`-th bit mask from a state-indexed `List TruthVal`. -/
@[expose] def bitMask (n : ℕ) (vals : List TruthVal) (k : Fin 4) : List Bool :=
  (List.range n).map fun s => (vals.getD s TruthVal.v0000).bit k

/-- Assemble a state-indexed `List TruthVal` from four probability vectors and `(op, lam)`. -/
@[expose] def assembleProbVals (n : ℕ) (op : CompOp) (lam : ℚ)
    (p0 p1 p2 p3 : List ℚ) : List TruthVal :=
  (List.range n).map fun s =>
    TruthVal.ofBits fun k =>
      match k with
      | ⟨0, _⟩ => op.evalRat (p0.getD s 0) lam
      | ⟨1, _⟩ => op.evalRat (p1.getD s 0) lam
      | ⟨2, _⟩ => op.evalRat (p2.getD s 0) lam
      | ⟨3, _⟩ => op.evalRat (p3.getD s 0) lam

/-- Single postfix stack step for bottom-up `rPCTL` evaluation. -/
@[expose] def evalTokenStep (M : RatDTMC) (R : List (List Bool))
    (stk : List (List TruthVal)) (tok : RPCTLToken) : List (List TruthVal) :=
  let n := M.numStates
  match tok.kind with
  | .atom =>
      ((List.range n).map fun s =>
        if M.labelAt s tok.atom then TruthVal.v1111 else TruthVal.v0000) :: stk
  | .neg =>
      let v := stk.headD []
      ((List.range n).map fun s => TruthVal.rNeg (v.getD s TruthVal.v0000)) :: stk.tail
  | .and =>
      let v1 := stk.headD []
      let v2 := stk.tail.headD []
      ((List.range n).map fun s =>
        TruthVal.rAnd (v1.getD s TruthVal.v0000) (v2.getD s TruthVal.v0000)) :: stk.tail.tail
  | .or =>
      let v1 := stk.headD []
      let v2 := stk.tail.headD []
      ((List.range n).map fun s =>
        TruthVal.rOr (v1.getD s TruthVal.v0000) (v2.getD s TruthVal.v0000)) :: stk.tail.tail
  | .imp =>
      let v1 := stk.headD []
      let v2 := stk.tail.headD []
      ((List.range n).map fun s =>
        TruthVal.rImp (v1.getD s TruthVal.v0000) (v2.getD s TruthVal.v0000)) :: stk.tail.tail
  | .probNext =>
      let v := stk.headD []
      let p0 := computeNextProbs M (bitMask n v 0)
      let p1 := computeNextProbs M (bitMask n v 1)
      let p2 := computeNextProbs M (bitMask n v 2)
      let p3 := computeNextProbs M (bitMask n v 3)
      assembleProbVals n tok.op tok.lam p0 p1 p2 p3 :: stk.tail
  | .probEventually =>
      let v := stk.headD []
      let p0 := computeReachProbs M R (bitMask n v 0)
      let p1 := computeReachProbs M R (bitMask n v 1)
      let p2 := computeReachProbs M R (bitMask n v 2)
      let p3 := computeReachProbs M R (bitMask n v 3)
      assembleProbVals n tok.op tok.lam p0 p1 p2 p3 :: stk.tail
  | .probAlways =>
      let v := stk.headD []
      let p0 := computeSafeProbs M R (bitMask n v 0)
      let p1 := computeReachProbs M R (bsccSubMask M R (bitMask n v 1))
      let p2 := computeReachProbs M R (bsccInterMask M R (bitMask n v 2))
      let p3 := computeReachProbs M R (bitMask n v 3)
      assembleProbVals n tok.op tok.lam p0 p1 p2 p3 :: stk.tail

theorem evalTokenStep_shape (M : RatDTMC) (R : List (List Bool))
    (stk : List (List TruthVal)) (tok : RPCTLToken) :
    ∃ v stk', evalTokenStep M R stk tok = v :: stk' ∧
      v.length = M.numStates ∧
      (stk' = stk ∨ stk' = stk.tail ∨ stk' = stk.tail.tail) := by
  cases hk : tok.kind <;> simp only [evalTokenStep, hk]
  all_goals refine ⟨_, _, rfl, ?_, by simp⟩
  all_goals simp [assembleProbVals]

/-- Bottom-up `rPCTL` evaluator returning the list `[V_M(0, φ), ..., V_M(n-1, φ)]`. -/
@[expose] def evalRPCTL (M : RatDTMC) (φ : RPCTLFormula ℕ) : List TruthVal :=
  (φ.tokens.reverse.foldl (evalTokenStep M (reachMatrix M)) []).headD []

/-- Complete polynomial-time decider for `rPCTLModelChecking`. -/
@[expose] def decideRPCTLMC (inst : RPCTLMCInstance) : Bool :=
  if checkValidDTMC inst.dtmc && checkValidFormula inst.dtmc.numAP inst.formula then
    let vals := evalRPCTL inst.dtmc inst.formula
    decide (inst.threshold ≤ vals.getD inst.dtmc.init TruthVal.v0000)
  else
    false

private theorem computeNextProbs_spec (M : RatDTMC) (hM : M.Valid) (T : List Bool)
    (i : Fin M.numStates) :
    ((computeNextProbs M T).getD i.1 0 : ℝ) =
      (M.toNatDTMC hM).prob i {π | T.getD (π 1).1 false = true} := by
  have h1 := (M.toNatDTMC hM).prob_step_one i {s : Fin M.numStates | T.getD s.1 false = true}
  change _ = (M.toNatDTMC hM).prob i {π | π 1 ∈ {s : Fin M.numStates | T.getD s.1 false = true}}
  rw [h1]
  simp only [computeNextProbs, getD_map_range _ _ i.2, ratListSum_map_range_eq_fin_sum,
    Rat.cast_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> simp [RatDTMC.toNatDTMC]

private theorem computeSafeProbs_spec (M : RatDTMC) (hM : M.Valid) (A : List Bool)
    (i : Fin M.numStates) :
    ((computeSafeProbs M (reachMatrix M) A).getD i.1 0 : ℝ) =
      (M.toNatDTMC hM).prob i
        (DTMC.SafeEvent {s : Fin M.numStates | A.getD s.1 false = true}) := by
  simp only [computeSafeProbs, getD_map_range _ _ i.2, Rat.cast_sub, Rat.cast_one]
  rw [(computeReachProbs_spec M hM _).2 i, (M.toNatDTMC hM).prob_safeEvent_eq_one_sub_reach i]
  have hset :
      {s : Fin M.numStates | ((List.range M.numStates).map fun u => !(A.getD u false)).getD s.1
        false = true} =
      {s : Fin M.numStates | A.getD s.1 false = true}ᶜ := by
    ext s
    rw [Set.mem_ofPred_eq, getD_map_range _ _ s.2]
    simp
  rw [hset]

private theorem evalRPCTL_foldl_spec (M : RatDTMC) (hM : M.Valid) :
    ∀ (φ : RPCTLFormula ℕ), φ.ValidAP M.numAP →
      ∀ (stk : List (List TruthVal)),
        φ.tokens.reverse.foldl (evalTokenStep M (reachMatrix M)) stk =
          ((List.range M.numStates).map fun s =>
            if hs : s < M.numStates then φ.rEval (M.toNatDTMC hM) ⟨s, hs⟩
            else TruthVal.v0000) :: stk := by
  intro φ
  induction φ with
  | atom p =>
    intro hvalid stk
    simp only [PCTLFormula.tokens, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.foldl_cons, List.foldl_nil, evalTokenStep]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have hlt : s < M.numStates := List.mem_range.mp hs
    have hp : p < M.numAP := hvalid
    by_cases hl : M.labelAt s p = true
    · have hmem : p ∈ (M.toNatDTMC hM).label ⟨s, hlt⟩ := ⟨hp, hl⟩
      simp [hlt, hl, PCTLFormula.rEval_atom_of_mem _ _ _ hmem]
    · have hmem : p ∉ (M.toNatDTMC hM).label ⟨s, hlt⟩ := fun h => hl h.2
      simp [hlt, hl, PCTLFormula.rEval_atom_of_not_mem _ _ _ hmem]
  | neg ψ ih =>
    intro hvalid stk
    simp only [PCTLFormula.tokens, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih hvalid stk, evalTokenStep, List.headD_cons, List.tail_cons]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have hlt : s < M.numStates := List.mem_range.mp hs
    simp [hlt]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro hvalid stk
    simp only [PCTLFormula.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih₂ hvalid.2 stk, ih₁ hvalid.1, evalTokenStep,
      List.headD_cons, List.tail_cons]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have hlt : s < M.numStates := List.mem_range.mp hs
    simp [hlt]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro hvalid stk
    simp only [PCTLFormula.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih₂ hvalid.2 stk, ih₁ hvalid.1, evalTokenStep,
      List.headD_cons, List.tail_cons]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have hlt : s < M.numStates := List.mem_range.mp hs
    simp [hlt]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro hvalid stk
    simp only [PCTLFormula.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih₂ hvalid.2 stk, ih₁ hvalid.1, evalTokenStep,
      List.headD_cons, List.tail_cons]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have hlt : s < M.numStates := List.mem_range.mp hs
    simp [hlt]
  | probNext op lam ψ ih =>
    intro hvalid stk
    classical
    simp only [PCTLFormula.tokens, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih hvalid stk, evalTokenStep, List.headD_cons, List.tail_cons,
      assembleProbVals]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have hlt : s < M.numStates := List.mem_range.mp hs
    simp only [hlt, ↓reduceDIte, PCTLFormula.rEval_probNext]
    congr 1
    funext k
    have hprob_eq : ∀ (k' : Fin 4),
        op.evalRat
          ((computeNextProbs M (bitMask M.numStates
            ((List.range M.numStates).map fun u =>
              if hu : u < M.numStates then ψ.rEval (M.toNatDTMC hM) ⟨u, hu⟩ else TruthVal.v0000)
            k')).getD s 0) lam =
        decide (op.eval ((M.toNatDTMC hM).prob ⟨s, hlt⟩
          {π | (ψ.rEval (M.toNatDTMC hM) (π 1)).bit k' = true}) (lam : ℝ)) := by
      intro k'
      rw [Bool.eq_iff_iff, CompOp.evalRat_eq_true_iff, decide_eq_true_eq,
        computeNextProbs_spec M hM _ ⟨s, hlt⟩]
      have hset :
          {π : ℕ → Fin M.numStates |
            (bitMask M.numStates
              ((List.range M.numStates).map fun u =>
                if hu : u < M.numStates then ψ.rEval (M.toNatDTMC hM) ⟨u, hu⟩ else TruthVal.v0000)
              k').getD (π 1).1 false = true} =
          {π | (ψ.rEval (M.toNatDTMC hM) (π 1)).bit k' = true} := by
        ext π
        simp [bitMask]
      rw [hset]
    fin_cases k <;> exact hprob_eq _
  | probEventually op lam ψ ih =>
    intro hvalid stk
    classical
    simp only [PCTLFormula.tokens, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih hvalid stk, evalTokenStep, List.headD_cons, List.tail_cons,
      assembleProbVals]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have hlt : s < M.numStates := List.mem_range.mp hs
    simp only [hlt, ↓reduceDIte, PCTLFormula.rEval_probEventually]
    congr 1
    funext k
    have hprob_eq : ∀ (k' : Fin 4),
        op.evalRat
          ((computeReachProbs M (reachMatrix M) (bitMask M.numStates
            ((List.range M.numStates).map fun u =>
              if hu : u < M.numStates then ψ.rEval (M.toNatDTMC hM) ⟨u, hu⟩ else TruthVal.v0000)
            k')).getD s 0) lam =
        decide (op.eval ((M.toNatDTMC hM).prob ⟨s, hlt⟩
          (DTMC.ReachEvent {s' | (ψ.rEval (M.toNatDTMC hM) s').bit k' = true})) (lam : ℝ)) := by
      intro k'
      rw [Bool.eq_iff_iff, CompOp.evalRat_eq_true_iff, decide_eq_true_eq,
        (computeReachProbs_spec M hM _).2 ⟨s, hlt⟩]
      have hset :
          {s' : Fin M.numStates |
            (bitMask M.numStates
              ((List.range M.numStates).map fun u =>
                if hu : u < M.numStates then ψ.rEval (M.toNatDTMC hM) ⟨u, hu⟩ else TruthVal.v0000)
              k').getD s'.1 false = true} =
          {s' | (ψ.rEval (M.toNatDTMC hM) s').bit k' = true} := by
        ext s'
        simp [bitMask]
      rw [hset]
    fin_cases k <;> exact hprob_eq _
  | probAlways op lam ψ ih =>
    intro hvalid stk
    classical
    simp only [PCTLFormula.tokens, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih hvalid stk, evalTokenStep, List.headD_cons, List.tail_cons,
      assembleProbVals]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have hlt : s < M.numStates := List.mem_range.mp hs
    simp only [hlt, ↓reduceDIte, PCTLFormula.rEval_probAlways]
    congr 1
    funext k
    have hmask : ∀ (k' : Fin 4),
        {s' : Fin M.numStates |
          (bitMask M.numStates
            ((List.range M.numStates).map fun u =>
              if hu : u < M.numStates then ψ.rEval (M.toNatDTMC hM) ⟨u, hu⟩ else TruthVal.v0000)
            k').getD s'.1 false = true} =
        {s' : Fin M.numStates | (ψ.rEval (M.toNatDTMC hM) s').bit k' = true} := by
      intro k'; ext s'; simp [bitMask]
    fin_cases k
    · change op.evalRat ((computeSafeProbs M (reachMatrix M) _).getD s 0) lam = _
      rw [Bool.eq_iff_iff, CompOp.evalRat_eq_true_iff, decide_eq_true_eq,
        computeSafeProbs_spec M hM _ ⟨s, hlt⟩, hmask 0]
    · change op.evalRat ((computeReachProbs M (reachMatrix M) (bsccSubMask M _ _)).getD s 0) lam = _
      rw [Bool.eq_iff_iff, CompOp.evalRat_eq_true_iff, decide_eq_true_eq,
        (computeReachProbs_spec M hM _).2 ⟨s, hlt⟩, (M.toNatDTMC hM).prob_coBuchiEvent_eq_reach]
      have hset :
          {s' : Fin M.numStates |
            (bsccSubMask M (reachMatrix M) (bitMask M.numStates
              ((List.range M.numStates).map fun u =>
                if hu : u < M.numStates then ψ.rEval (M.toNatDTMC hM) ⟨u, hu⟩ else TruthVal.v0000)
              1)).getD s'.1 false = true} =
          (M.toNatDTMC hM).BSCCSub {s' | (ψ.rEval (M.toNatDTMC hM) s').bit 1 = true} := by
        ext s'
        rw [Set.mem_ofPred_eq, bsccSubMask_spec M hM _ s', hmask 1]
      rw [hset]
    · change op.evalRat
        ((computeReachProbs M (reachMatrix M) (bsccInterMask M _ _)).getD s 0) lam = _
      rw [Bool.eq_iff_iff, CompOp.evalRat_eq_true_iff, decide_eq_true_eq,
        (computeReachProbs_spec M hM _).2 ⟨s, hlt⟩, (M.toNatDTMC hM).prob_buchiEvent_eq_reach]
      have hset :
          {s' : Fin M.numStates |
            (bsccInterMask M (reachMatrix M) (bitMask M.numStates
              ((List.range M.numStates).map fun u =>
                if hu : u < M.numStates then ψ.rEval (M.toNatDTMC hM) ⟨u, hu⟩ else TruthVal.v0000)
              2)).getD s'.1 false = true} =
          (M.toNatDTMC hM).BSCCInter {s' | (ψ.rEval (M.toNatDTMC hM) s').bit 2 = true} := by
        ext s'
        rw [Set.mem_ofPred_eq, bsccInterMask_spec M hM _ s', hmask 2]
      rw [hset]
    · change op.evalRat ((computeReachProbs M (reachMatrix M) _).getD s 0) lam = _
      rw [Bool.eq_iff_iff, CompOp.evalRat_eq_true_iff, decide_eq_true_eq,
        (computeReachProbs_spec M hM _).2 ⟨s, hlt⟩, hmask 3]

/-- Exact semantic correctness of `evalRPCTL` for every valid `RatDTMC` and valid formula. -/
theorem evalRPCTL_spec (M : RatDTMC) (hM : M.Valid) (φ : RPCTLFormula ℕ)
    (hvalid : φ.ValidAP M.numAP) (s : Fin M.numStates) :
    (evalRPCTL M φ).getD s.1 TruthVal.v0000 = φ.rEval (M.toNatDTMC hM) s := by
  rw [evalRPCTL, evalRPCTL_foldl_spec M hM φ hvalid [], List.headD_cons,
    getD_map_range _ _ s.2]
  simp [s.2]

/-- Exact semantic correctness of the decision procedure `decideRPCTLMC`. -/
theorem decideRPCTLMC_eq_true_iff (inst : RPCTLMCInstance) :
    decideRPCTLMC inst = true ↔ inst ∈ rPCTLModelChecking := by
  unfold decideRPCTLMC rPCTLModelChecking
  by_cases hM : inst.dtmc.Valid
  · have hM' : checkValidDTMC inst.dtmc = true := (checkValidDTMC_eq_true_iff _).mpr hM
    by_cases hφ : inst.formula.ValidThresholds ∧ inst.formula.ValidAP inst.dtmc.numAP
    · have hφ' : checkValidFormula inst.dtmc.numAP inst.formula = true :=
        (checkValidFormula_eq_true_iff _ _).mpr hφ
      simp only [hM', hφ', Bool.and_self, ↓reduceIte, decide_eq_true_eq, Set.mem_ofPred_eq]
      rw [evalRPCTL_spec inst.dtmc hM inst.formula hφ.2 ⟨inst.dtmc.init, hM.2.1⟩]
      exact ⟨fun hle => ⟨hM, hφ.1, hφ.2, hle⟩, fun ⟨_, _, _, hle⟩ => hle⟩
    · have hφ' : checkValidFormula inst.dtmc.numAP inst.formula = false :=
        Bool.eq_false_iff.mpr fun h => hφ ((checkValidFormula_eq_true_iff _ _).mp h)
      simp only [hM', hφ', Bool.and_false, Bool.false_eq_true, ↓reduceIte, false_iff,
        Set.mem_ofPred_eq]
      rintro ⟨_, ht, ha, _⟩
      exact hφ ⟨ht, ha⟩
  · have hM' : checkValidDTMC inst.dtmc = false :=
      Bool.eq_false_iff.mpr fun h => hM ((checkValidDTMC_eq_true_iff _).mp h)
    simp only [hM', Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_iff, Set.mem_ofPred_eq]
    rintro ⟨hvalid, _⟩
    exact hM hvalid

end Papers.arxiv_2306_05806
