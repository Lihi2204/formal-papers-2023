module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Balagopal Komarath, and
   Nitin Saurabh, "Karchmer-Wigderson Games for Hazard-Free Computation", lipics-itcs-2023-74,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.74. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_74.MuxBasic
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Alternation-Depth-Two Formulas and Theorem 31 Lower Bound (Section 7)

This module defines negation normal form `pushNot`, alternation-depth-2 De Morgan formulas
(`IsPureAnd`, `IsPureOr`, `IsDNF`, `IsCNF`, `IsAltDepthTwo`), and `hazardFreeAltDepthTwoDepth`,
and establishes:
* Self-duality reduction of hazard-free CNF formulas for `MUX_n` to DNF formulas.
* Counting identities for unstable bits and `muxPrimeImp` stable counts.
* **Theorem 31 (Lower bound)**: `2 * n + 2 ≤ hazardFreeAltDepthTwoDepth (mux n)` for `n ≥ 2`.
-/

public section

namespace Papers.lipics_itcs_2023_74

open Cslib Cslib.Circuits

/-! ### Auxiliary Kleene and De Morgan Depth Lemmas -/

private theorem kleeneNot_kleeneNot (x : Option Bool) : kleeneNot (kleeneNot x) = x := by
  rcases x with _ | (_ | _) <;> rfl

private theorem kleeneNot_kleeneAnd (x y : Option Bool) :
    kleeneNot (kleeneAnd x y) = kleeneOr (kleeneNot x) (kleeneNot y) := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl

private theorem kleeneNot_kleeneOr (x y : Option Bool) :
    kleeneNot (kleeneOr x y) = kleeneAnd (kleeneNot x) (kleeneNot y) := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl

/-! ### Negation Normal Form and Alternation Depth Two -/

/-- Push negations down to inputs and constants (De Morgan's laws). -/
@[expose] public def pushNot {m : ℕ} :
    Formula Boolean.signature m → Bool → Formula Boolean.signature m
  | .input i, false => Formula.input i
  | .input i, true => (Formula.input i).not
  | .gate op args, b =>
    match op with
    | .const c => Formula.const (xor c b)
    | .not => pushNot (args 0) (!b)
    | .and => if b then (pushNot (args 0) true).or (pushNot (args 1) true)
              else (pushNot (args 0) false).and (pushNot (args 1) false)
    | .or => if b then (pushNot (args 0) true).and (pushNot (args 1) true)
             else (pushNot (args 0) false).or (pushNot (args 1) false)

@[simp] public theorem pushNot_input_false {m : ℕ} (i : Fin m) :
    pushNot (Formula.input i) false = Formula.input i := rfl

@[simp] public theorem pushNot_input_true {m : ℕ} (i : Fin m) :
    pushNot (Formula.input i) true = (Formula.input i).not := rfl

@[simp] public theorem pushNot_const {m : ℕ} (c b : Bool) :
    pushNot (Formula.const c : Formula Boolean.signature m) b = Formula.const (xor c b) := rfl

@[simp] public theorem pushNot_not {m : ℕ} (F : Formula Boolean.signature m) (b : Bool) :
    pushNot F.not b = pushNot F (!b) := rfl

@[simp] public theorem pushNot_and_false {m : ℕ} (F G : Formula Boolean.signature m) :
    pushNot (F.and G) false = (pushNot F false).and (pushNot G false) := rfl

@[simp] public theorem pushNot_and_true {m : ℕ} (F G : Formula Boolean.signature m) :
    pushNot (F.and G) true = (pushNot F true).or (pushNot G true) := rfl

@[simp] public theorem pushNot_or_false {m : ℕ} (F G : Formula Boolean.signature m) :
    pushNot (F.or G) false = (pushNot F false).or (pushNot G false) := rfl

@[simp] public theorem pushNot_or_true {m : ℕ} (F G : Formula Boolean.signature m) :
    pushNot (F.or G) true = (pushNot F true).and (pushNot G true) := rfl

public theorem pushNot_gate_const {m : ℕ} (c : Bool)
    (args : Fin (Boolean.signature.Arity (.const c)) → Formula Boolean.signature m) (b : Bool) :
    pushNot (.gate (.const c) args) b = Formula.const (xor c b) := rfl

public theorem pushNot_gate_not {m : ℕ}
    (args : Fin (Boolean.signature.Arity .not) → Formula Boolean.signature m) (b : Bool) :
    pushNot (.gate .not args) b = pushNot (args 0) (!b) := rfl

public theorem pushNot_gate_and_false {m : ℕ}
    (args : Fin (Boolean.signature.Arity .and) → Formula Boolean.signature m) :
    pushNot (.gate .and args) false =
      (pushNot (args 0) false).and (pushNot (args 1) false) := rfl

public theorem pushNot_gate_and_true {m : ℕ}
    (args : Fin (Boolean.signature.Arity .and) → Formula Boolean.signature m) :
    pushNot (.gate .and args) true =
      (pushNot (args 0) true).or (pushNot (args 1) true) := rfl

public theorem pushNot_gate_or_false {m : ℕ}
    (args : Fin (Boolean.signature.Arity .or) → Formula Boolean.signature m) :
    pushNot (.gate .or args) false =
      (pushNot (args 0) false).or (pushNot (args 1) false) := rfl

public theorem pushNot_gate_or_true {m : ℕ}
    (args : Fin (Boolean.signature.Arity .or) → Formula Boolean.signature m) :
    pushNot (.gate .or args) true =
      (pushNot (args 0) true).and (pushNot (args 1) true) := rfl

private theorem eval_kleene_pushNot {m : ℕ} (F : Formula Boolean.signature m) (b : Bool)
    (α : TernaryString m) :
    (pushNot F b).eval kleeneInterpretation α =
      if b then kleeneNot (F.eval kleeneInterpretation α)
      else F.eval kleeneInterpretation α := by
  induction F generalizing b with
  | input i =>
    cases b <;> simp [pushNot, Formula.eval_input]
  | gate op args ih =>
    cases op with
    | const c =>
      rw [pushNot_gate_const, eval_kleene_gate_const]
      cases c <;> cases b <;> simp [kleeneNot_some]
    | not =>
      rw [pushNot_gate_not, eval_kleene_gate_not, ih 0 (!b)]
      cases b
      · simp
      · simp [kleeneNot_kleeneNot]
    | and =>
      have h0 := ih 0 b
      have h1 := ih 1 b
      rw [eval_kleene_gate_and]
      cases b
      · rw [pushNot_gate_and_false, eval_kleene_and]
        simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1 ⊢
        rw [h0, h1]
      · rw [pushNot_gate_and_true, eval_kleene_or]
        simp only [↓reduceIte] at h0 h1 ⊢
        rw [h0, h1, kleeneNot_kleeneAnd]
    | or =>
      have h0 := ih 0 b
      have h1 := ih 1 b
      rw [eval_kleene_gate_or]
      cases b
      · rw [pushNot_gate_or_false, eval_kleene_or]
        simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1 ⊢
        rw [h0, h1]
      · rw [pushNot_gate_or_true, eval_kleene_and]
        simp only [↓reduceIte] at h0 h1 ⊢
        rw [h0, h1, kleeneNot_kleeneOr]

private theorem deMorganDepth_pushNot {m : ℕ} (F : Formula Boolean.signature m) (b : Bool) :
    deMorganDepth (pushNot F b) = deMorganDepth F := by
  induction F generalizing b with
  | input i =>
    cases b <;> simp [pushNot]
  | gate op args ih =>
    cases op with
    | const c =>
      simp [pushNot]
    | not =>
      simp only [pushNot, ih 0 (!b)]
      change _ = deMorganDepth (args 0).not
      simp
    | and =>
      have h0 := ih 0 b
      have h1 := ih 1 b
      have heq : deMorganDepth (.gate .and args) =
          max (deMorganDepth (args 0)) (deMorganDepth (args 1)) + 1 := by
        change deMorganDepth ((args 0).and (args 1)) = _
        exact deMorganDepth_and (args 0) (args 1)
      cases b <;> simp [pushNot, h0, h1, heq]
    | or =>
      have h0 := ih 0 b
      have h1 := ih 1 b
      have heq : deMorganDepth (.gate .or args) =
          max (deMorganDepth (args 0)) (deMorganDepth (args 1)) + 1 := by
        change deMorganDepth ((args 0).or (args 1)) = _
        exact deMorganDepth_or (args 0) (args 1)
      cases b <;> simp [pushNot, h0, h1, heq]

/-- A pure conjunction of literals and constants (no `∨` gates, negations only on atoms). -/
public inductive IsPureAnd {m : ℕ} : Formula Boolean.signature m → Prop
  | input (i : Fin m) : IsPureAnd (Formula.input i)
  | notInput (i : Fin m) : IsPureAnd (Formula.input i).not
  | const (c : Bool) : IsPureAnd (Formula.const c)
  | and {F G : Formula Boolean.signature m} : IsPureAnd F → IsPureAnd G →
      IsPureAnd (F.and G)

/-- A pure disjunction of literals and constants (no `∧` gates, negations only on atoms). -/
public inductive IsPureOr {m : ℕ} : Formula Boolean.signature m → Prop
  | input (i : Fin m) : IsPureOr (Formula.input i)
  | notInput (i : Fin m) : IsPureOr (Formula.input i).not
  | const (c : Bool) : IsPureOr (Formula.const c)
  | or {F G : Formula Boolean.signature m} : IsPureOr F → IsPureOr G →
      IsPureOr (F.or G)

/-- Disjunctive Normal Form: an `∨`-tree whose leaves are pure conjunctions. -/
public inductive IsDNF {m : ℕ} : Formula Boolean.signature m → Prop
  | ofAnd {F : Formula Boolean.signature m} : IsPureAnd F → IsDNF F
  | or {F G : Formula Boolean.signature m} : IsDNF F → IsDNF G → IsDNF (F.or G)

/-- Conjunctive Normal Form: an `∧`-tree whose leaves are pure disjunctions. -/
public inductive IsCNF {m : ℕ} : Formula Boolean.signature m → Prop
  | ofOr {F : Formula Boolean.signature m} : IsPureOr F → IsCNF F
  | and {F G : Formula Boolean.signature m} : IsCNF F → IsCNF G → IsCNF (F.and G)

/-- Alternation depth at most 2: after pushing negations to the inputs via De Morgan's laws,
the formula is either a DNF or a CNF. -/
@[expose] public def IsAltDepthTwo {m : ℕ} (F : Formula Boolean.signature m) : Prop :=
  IsDNF (pushNot F false) ∨ IsCNF (pushNot F false)

/-- Minimum hazard-free De Morgan depth over alternation-depth-2 formulas (`depth_2^u(f)`). -/
@[expose] public noncomputable def hazardFreeAltDepthTwoDepth {m : ℕ}
    (f : BooleanFunction m) : ℕ∞ :=
  ⨅ (F : {F : Formula Boolean.signature m // IsHazardFree F f ∧ IsAltDepthTwo F}),
    (deMorganDepth F.1 : ℕ∞)

public theorem hazardFreeAltDepthTwoDepth_le {m : ℕ} {f : BooleanFunction m}
    {F : Formula Boolean.signature m} (hF : IsHazardFree F f) (hA : IsAltDepthTwo F) :
    hazardFreeAltDepthTwoDepth f ≤ deMorganDepth F :=
  ENat.iInf_subtype_natCast_le ⟨hF, hA⟩

public theorem le_hazardFreeAltDepthTwoDepth_iff {m : ℕ} {f : BooleanFunction m} {k : ℕ∞} :
    k ≤ hazardFreeAltDepthTwoDepth f ↔
      ∀ F : Formula Boolean.signature m, IsHazardFree F f → IsAltDepthTwo F →
        k ≤ deMorganDepth F := by
  rw [hazardFreeAltDepthTwoDepth, ENat.le_iInf_subtype_natCast_iff]
  simp only [and_imp]

/-! ### Self-Duality of `MUX_n`: Reducing CNF to DNF -/

private def flipDataTernary {n : ℕ} (α : TernaryString (n + 2 ^ n)) :
    TernaryString (n + 2 ^ n) :=
  fun k => if k.1 < n then α k else kleeneNot (α k)

private theorem isResolution_flipData {n : ℕ} (α : TernaryString (n + 2 ^ n))
    (v : BitString (n + 2 ^ n)) :
    IsResolution (flipDataTernary α) v ↔
      IsResolution α (fun k => if k.1 < n then v k else !(v k)) := by
  constructor <;> intro h k b hk
  · by_cases hkn : k.1 < n
    · have := h k b (by simp [flipDataTernary, hkn, hk])
      simpa [hkn] using this
    · have hk' : flipDataTernary α k = some (!b) := by
        simp [flipDataTernary, hkn, hk, kleeneNot_some]
      have := h k (!b) hk'
      simp [hkn, this]
  · by_cases hkn : k.1 < n
    · simp only [flipDataTernary, hkn, ↓reduceIte] at hk
      simpa [hkn] using h k b hk
    · simp only [flipDataTernary, hkn, ↓reduceIte] at hk
      cases hα : α k with
      | none => rw [hα] at hk; cases hk
      | some c =>
        rw [hα] at hk
        simp only [kleeneNot_some, Option.some.injEq] at hk
        have := h k c hα
        simp only [hkn, ↓reduceIte] at this
        cases b <;> cases c <;> simp_all

private theorem hazardFreeExt_mux_flipData {n : ℕ} (α : TernaryString (n + 2 ^ n)) :
    hazardFreeExt (mux n) (flipDataTernary α) = kleeneNot (hazardFreeExt (mux n) α) := by
  have hdual : ∀ v : BitString (n + 2 ^ n),
      mux n (fun k => if k.1 < n then v k else !(v k)) = !(mux n v) := by
    intro v
    have hsel : selPart (fun k => if k.1 < n then v k else !(v k)) = selPart v := by
      ext i
      have hi : (selIdx n i).1 < n := by rw [selIdx_val]; exact i.isLt
      simp [selPart_apply, hi]
    have hdata : dataPart (fun k => if k.1 < n then v k else !(v k)) =
        fun j => !(dataPart v j) := by
      ext j
      have hn : ¬(dataIdx n j).1 < n := by rw [dataIdx_val]; omega
      simp [dataPart_apply, hn]
    simp only [mux_apply, hsel, hdata]
  have heq : ∀ b : Bool,
      hazardFreeExt (mux n) (flipDataTernary α) = some b ↔
        hazardFreeExt (mux n) α = some (!b) := by
    intro b
    rw [hazardFreeExt_eq_some_iff, hazardFreeExt_eq_some_iff]
    constructor
    · intro h v hv
      let w : BitString (n + 2 ^ n) := fun k => if k.1 < n then v k else !(v k)
      have hw : IsResolution (flipDataTernary α) w := by
        rw [isResolution_flipData]
        intro k c hc
        by_cases hkn : k.1 < n <;> simp [w, hkn, hv k c hc]
      have hm := h w hw
      rw [hdual v] at hm
      cases b <;> cases hmv : mux n v <;> simp_all
    · intro h v hv
      rw [isResolution_flipData] at hv
      have hm := h _ hv
      rw [hdual v] at hm
      cases b <;> cases hmv : mux n v <;> simp_all
  cases h1 : hazardFreeExt (mux n) (flipDataTernary α) with
  | some b =>
    have h2 := (heq b).mp h1
    rw [h2]
    cases b <;> rfl
  | none =>
    cases h2 : hazardFreeExt (mux n) α with
    | none => rfl
    | some c =>
      have := (heq (!c)).mpr (by simpa using h2)
      rw [h1] at this
      cases this

private def dualPure {n : ℕ} :
    Formula Boolean.signature (n + 2 ^ n) → Formula Boolean.signature (n + 2 ^ n)
  | .input k => if k.1 < n then (Formula.input k).not else Formula.input k
  | .gate (.const c) _ => Formula.const (!c)
  | .gate .not args =>
    match args 0 with
    | .input k => if k.1 < n then Formula.input k else (Formula.input k).not
    | _ => (dualPure (args 0)).not
  | .gate .and args => (dualPure (args 0)).or (dualPure (args 1))
  | .gate .or args => (dualPure (args 0)).and (dualPure (args 1))

private theorem dualPure_input {n : ℕ} (k : Fin (n + 2 ^ n)) :
    dualPure (Formula.input k : Formula Boolean.signature (n + 2 ^ n)) =
      if k.1 < n then (Formula.input k).not else Formula.input k := rfl

private theorem dualPure_not_input {n : ℕ} (k : Fin (n + 2 ^ n)) :
    dualPure (Formula.input k).not =
      if k.1 < n then Formula.input k else (Formula.input k).not := by
  simp [dualPure, Formula.not]

private theorem dualPure_const {n : ℕ} (c : Bool) :
    dualPure (Formula.const c : Formula Boolean.signature (n + 2 ^ n)) =
      Formula.const (!c) := by
  simp [dualPure, Formula.const]

private theorem dualPure_and {n : ℕ} (F G : Formula Boolean.signature (n + 2 ^ n)) :
    dualPure (F.and G) = (dualPure F).or (dualPure G) := by
  simp [dualPure, Formula.and]

private theorem dualPure_or {n : ℕ} (F G : Formula Boolean.signature (n + 2 ^ n)) :
    dualPure (F.or G) = (dualPure F).and (dualPure G) := by
  simp [dualPure, Formula.or]

private theorem isPureAnd_dualPure_of_isPureOr {n : ℕ}
    {F : Formula Boolean.signature (n + 2 ^ n)} (hF : IsPureOr F) :
    IsPureAnd (dualPure F) := by
  induction hF with
  | input k =>
    rw [dualPure_input]
    split_ifs
    · exact IsPureAnd.notInput k
    · exact IsPureAnd.input k
  | notInput k =>
    rw [dualPure_not_input]
    split_ifs
    · exact IsPureAnd.input k
    · exact IsPureAnd.notInput k
  | const c =>
    rw [dualPure_const]
    exact IsPureAnd.const (!c)
  | or _ _ ih1 ih2 =>
    rw [dualPure_or]
    exact IsPureAnd.and ih1 ih2

private theorem isDNF_dualPure_of_isCNF {n : ℕ}
    {F : Formula Boolean.signature (n + 2 ^ n)} (hF : IsCNF F) :
    IsDNF (dualPure F) := by
  induction hF with
  | ofOr h => exact IsDNF.ofAnd (isPureAnd_dualPure_of_isPureOr h)
  | and _ _ ih1 ih2 => rw [dualPure_and]; exact IsDNF.or ih1 ih2

private theorem deMorganDepth_dualPure_of_isCNF {n : ℕ}
    {F : Formula Boolean.signature (n + 2 ^ n)} (hF : IsCNF F) :
    deMorganDepth (dualPure F) = deMorganDepth F := by
  have hpure : ∀ G : Formula Boolean.signature (n + 2 ^ n),
      IsPureOr G → deMorganDepth (dualPure G) = deMorganDepth G := by
    intro G hG
    induction hG with
    | input k =>
      rw [dualPure_input]
      split_ifs <;> simp
    | notInput k =>
      rw [dualPure_not_input]
      split_ifs <;> simp
    | const c => simp [dualPure_const]
    | or _ _ ih1 ih2 => simp [dualPure_or, ih1, ih2]
  induction hF with
  | ofOr h => exact hpure _ h
  | and _ _ ih1 ih2 => simp [dualPure_and, ih1, ih2]

private theorem eval_kleene_dualPure_of_isCNF {n : ℕ}
    {F : Formula Boolean.signature (n + 2 ^ n)} (hF : IsCNF F)
    (α : TernaryString (n + 2 ^ n)) :
    (dualPure F).eval kleeneInterpretation α =
      kleeneNot (F.eval kleeneInterpretation (flipDataTernary α)) := by
  have hpure : ∀ G : Formula Boolean.signature (n + 2 ^ n), IsPureOr G →
      (dualPure G).eval kleeneInterpretation α =
        kleeneNot (G.eval kleeneInterpretation (flipDataTernary α)) := by
    intro G hG
    induction hG with
    | input k =>
      rw [dualPure_input]
      by_cases hk : k.1 < n
      · simp [hk, Formula.eval_input, flipDataTernary]
      · simp [hk, Formula.eval_input, flipDataTernary, kleeneNot_kleeneNot]
    | notInput k =>
      rw [dualPure_not_input]
      by_cases hk : k.1 < n
      · simp [hk, Formula.eval_input, flipDataTernary, kleeneNot_kleeneNot]
      · simp [hk, Formula.eval_input, flipDataTernary, kleeneNot_kleeneNot]
    | const c =>
      cases c <;> simp [dualPure_const, kleeneNot_some]
    | or _ _ ih1 ih2 =>
      simp [dualPure_or, ih1, ih2, kleeneNot_kleeneOr]
  induction hF with
  | ofOr h => exact hpure _ h
  | and _ _ ih1 ih2 =>
    simp [dualPure_and, ih1, ih2, kleeneNot_kleeneAnd]

private theorem exists_hazardFree_dnf_of_altDepthTwo {n : ℕ}
    {F : Formula Boolean.signature (n + 2 ^ n)}
    (hF : IsHazardFree F (mux n)) (hA : IsAltDepthTwo F) :
    ∃ G : Formula Boolean.signature (n + 2 ^ n),
      IsHazardFree G (mux n) ∧ IsDNF G ∧ deMorganDepth G = deMorganDepth F := by
  rcases hA with hd | hc
  · refine ⟨pushNot F false, fun α => ?_, hd, deMorganDepth_pushNot F false⟩
    rw [eval_kleene_pushNot]
    simp [hF α]
  · refine ⟨dualPure (pushNot F false), fun α => ?_, isDNF_dualPure_of_isCNF hc,
      (deMorganDepth_dualPure_of_isCNF hc).trans (deMorganDepth_pushNot F false)⟩
    rw [eval_kleene_dualPure_of_isCNF hc, eval_kleene_pushNot]
    simp [hF (flipDataTernary α), hazardFreeExt_mux_flipData, kleeneNot_kleeneNot]

/-! ### Prime Implicant Coverage, Variable Counting, and Lower Bound -/

/-- Set of coordinates appearing as literals in a formula. -/
private def supportVars {m : ℕ} : Formula Boolean.signature m → Finset (Fin m)
  | .input i => {i}
  | .gate _ args => Finset.univ.biUnion fun a => supportVars (args a)

private theorem supportVars_and {m : ℕ} (F G : Formula Boolean.signature m) :
    supportVars (F.and G) = supportVars F ∪ supportVars G := by
  ext x
  simp only [supportVars, Formula.and, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j <;> [exact Or.inl hj; exact Or.inr hj]
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem eval_kleene_eq_of_update_not_mem {m : ℕ}
    (F : Formula Boolean.signature m) (α : TernaryString m) (k : Fin m)
    (hk : k ∉ supportVars F) (v : Option Bool) :
    F.eval kleeneInterpretation (Function.update α k v) =
      F.eval kleeneInterpretation α := by
  induction F with
  | input i =>
    have hki : i ≠ k := fun h => hk (by simp [supportVars, h])
    simp [Formula.eval_input, Function.update_of_ne hki]
  | gate op args ih =>
    have hsub : ∀ a, k ∉ supportVars (args a) := fun a ha =>
      hk (by simp only [supportVars, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨a, ha⟩)
    cases op with
    | const _ => rfl
    | not => rw [eval_kleene_gate_not, eval_kleene_gate_not, ih 0 (hsub 0)]
    | and => rw [eval_kleene_gate_and, eval_kleene_gate_and, ih 0 (hsub 0), ih 1 (hsub 1)]
    | or => rw [eval_kleene_gate_or, eval_kleene_gate_or, ih 0 (hsub 0), ih 1 (hsub 1)]

private theorem supportVars_card_le_two_pow_depth_pureAnd {m : ℕ}
    {C : Formula Boolean.signature m} (hC : IsPureAnd C) :
    (supportVars C).card ≤ 2 ^ deMorganDepth C := by
  induction hC with
  | input i => simp [supportVars]
  | notInput i =>
    have : supportVars (Formula.input i).not = {i} := by
      simp [supportVars, Formula.not]
    simp [this]
  | const c =>
    have : supportVars (Formula.const c : Formula Boolean.signature m) = ∅ := by
      simp [supportVars, Formula.const]
    simp [this]
  | and _ _ ih1 ih2 =>
    rw [supportVars_and, deMorganDepth_and]
    calc
      (supportVars _ ∪ supportVars _).card ≤ (supportVars _).card + (supportVars _).card :=
        Finset.card_union_le _ _
      _ ≤ 2 ^ deMorganDepth _ + 2 ^ deMorganDepth _ := Nat.add_le_add ih1 ih2
      _ ≤ 2 ^ max (deMorganDepth _) (deMorganDepth _) +
            2 ^ max (deMorganDepth _) (deMorganDepth _) :=
        Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
          (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      _ = 2 ^ (max (deMorganDepth _) (deMorganDepth _) + 1) := by
        rw [pow_succ']; ring

private theorem pureAnd_eval_agree {m : ℕ} {C : Formula Boolean.signature m}
    (hC : IsPureAnd C) {α β : TernaryString m}
    (ha : C.eval kleeneInterpretation α = some true)
    (hb : C.eval kleeneInterpretation β = some true) :
    ∀ k ∈ supportVars C, α k = β k := by
  induction hC with
  | input i =>
    simp only [Formula.eval_input] at ha hb
    intro k hk
    simp only [supportVars, Finset.mem_singleton] at hk
    subst hk
    exact ha.trans hb.symm
  | notInput i =>
    simp only [eval_kleene_not, Formula.eval_input, kleeneNot_eq_some_iff] at ha hb
    intro k hk
    have : supportVars (Formula.input i).not = {i} := by
      simp [supportVars, Formula.not]
    rw [this, Finset.mem_singleton] at hk
    subst hk
    exact ha.trans hb.symm
  | const c =>
    intro k hk
    have : supportVars (Formula.const c : Formula Boolean.signature m) = ∅ := by
      simp [supportVars, Formula.const]
    simp [this] at hk
  | and _ _ ih1 ih2 =>
    simp only [eval_kleene_and, kleeneAnd_eq_true_iff] at ha hb
    intro k hk
    rw [supportVars_and, Finset.mem_union] at hk
    rcases hk with hk | hk
    · exact ih1 ha.1 hb.1 k hk
    · exact ih2 ha.2 hb.2 k hk

/-- List of `(depthFromRoot, leafConjunct)` pairs in the top `∨`-tree of a DNF formula. -/
private def dnfLeaves {m : ℕ} :
    Formula Boolean.signature m → List (ℕ × Formula Boolean.signature m)
  | .gate .or args =>
    (dnfLeaves (args 0)).map (fun p => (p.1 + 1, p.2)) ++
    (dnfLeaves (args 1)).map (fun p => (p.1 + 1, p.2))
  | F => [(0, F)]

private theorem dnfLeaves_isPureAnd_iff {m : ℕ} {C : Formula Boolean.signature m}
    (hC : IsPureAnd C) : dnfLeaves C = [(0, C)] := by
  cases hC <;> rfl

private theorem dnfLeaves_or {m : ℕ} (F G : Formula Boolean.signature m) :
    dnfLeaves (F.or G) =
      (dnfLeaves F).map (fun p => (p.1 + 1, p.2)) ++
      (dnfLeaves G).map (fun p => (p.1 + 1, p.2)) := rfl

private theorem list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    have heq : (∑ i : Fin (x :: xs).length, f (x :: xs)[i]) =
        ∑ i : Fin (xs.length + 1), f (x :: xs)[i.1] :=
      Fintype.sum_equiv (Fin.castOrderIso (List.length_cons)).toEquiv _ _ fun _ => rfl
    rw [heq, Fin.sum_univ_succ, ih]
    rfl

private theorem dnfLeaves_spec {m : ℕ} {G : Formula Boolean.signature m} (hG : IsDNF G) :
    (∀ p ∈ dnfLeaves G, IsPureAnd p.2 ∧ p.1 + deMorganDepth p.2 ≤ deMorganDepth G) ∧
    (((dnfLeaves G).map fun p => 2 ^ (deMorganDepth G - p.1)).sum = 2 ^ deMorganDepth G) ∧
    (∀ α, G.eval kleeneInterpretation α = some true →
      ∃ p ∈ dnfLeaves G, p.2.eval kleeneInterpretation α = some true) ∧
    (∀ p ∈ dnfLeaves G, ∀ β, p.2.eval kleeneInterpretation β = some true →
      G.eval kleeneInterpretation β = some true) := by
  induction hG with
  | ofAnd hC =>
    rw [dnfLeaves_isPureAnd_iff hC]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨hC, (Nat.zero_add _).le⟩
    · simp
    · intro α hα
      exact ⟨(0, _), by simp, hα⟩
    · intro p hp β hβ
      simp only [List.mem_singleton] at hp
      subst hp
      exact hβ
  | @or F₁ F₂ hF₁ hF₂ ihF ihG =>
    rw [dnfLeaves_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · rcases List.mem_map.mp hp with ⟨⟨d, C⟩, hmem, rfl⟩
        obtain ⟨hpure, hd⟩ := ihF.1 (d, C) hmem
        refine ⟨hpure, ?_⟩
        rw [deMorganDepth_or]
        have hmx := le_max_left (deMorganDepth F₁) (deMorganDepth F₂)
        dsimp only at hd ⊢
        omega
      · rcases List.mem_map.mp hp with ⟨⟨d, C⟩, hmem, rfl⟩
        obtain ⟨hpure, hd⟩ := ihG.1 (d, C) hmem
        refine ⟨hpure, ?_⟩
        rw [deMorganDepth_or]
        have hmx := le_max_right (deMorganDepth F₁) (deMorganDepth F₂)
        dsimp only at hd ⊢
        omega
    · rw [deMorganDepth_or, List.map_append, List.sum_append, List.map_map, List.map_map]
      set D := max (deMorganDepth F₁) (deMorganDepth F₂) + 1
      have hsub : ∀ {H : Formula Boolean.signature m},
          deMorganDepth H ≤ D - 1 →
          (∀ p ∈ dnfLeaves H, p.1 ≤ deMorganDepth H) →
          ((dnfLeaves H).map fun p => 2 ^ (deMorganDepth H - p.1)).sum = 2 ^ deMorganDepth H →
          ((dnfLeaves H).map (fun p => 2 ^ (D - (p.1 + 1)))).sum = 2 ^ (D - 1) := by
        intro H hH hple hsum
        have hmap : (dnfLeaves H).map (fun p => 2 ^ (D - (p.1 + 1))) =
            (dnfLeaves H).map (fun p => 2 ^ (D - 1 - deMorganDepth H) *
              2 ^ (deMorganDepth H - p.1)) := by
          refine List.map_congr_left fun p hp => ?_
          have h1 := hple p hp
          rw [← pow_add]
          congr 1
          omega
        rw [hmap]
        have hmul : ∀ (l : List (ℕ × Formula Boolean.signature m)) (c : ℕ)
            (g : ℕ × Formula Boolean.signature m → ℕ),
            (l.map fun p => c * g p).sum = c * (l.map g).sum := by
          intro l c g
          induction l with
          | nil => simp
          | cons a as ihl => simp [ihl, Nat.mul_add]
        rw [hmul, hsum, ← pow_add]
        congr 1
        omega
      have hs1 : (List.map ((fun p => 2 ^ (D - p.1)) ∘ fun p => (p.1 + 1, p.2))
          (dnfLeaves F₁)).sum = 2 ^ (D - 1) :=
        hsub (le_max_left _ _) (fun p hp => by have := (ihF.1 p hp).2; omega) ihF.2.1
      have hs2 : (List.map ((fun p => 2 ^ (D - p.1)) ∘ fun p => (p.1 + 1, p.2))
          (dnfLeaves F₂)).sum = 2 ^ (D - 1) :=
        hsub (le_max_right _ _) (fun p hp => by have := (ihG.1 p hp).2; omega) ihG.2.1
      rw [hs1, hs2, ← two_mul, ← pow_succ']
      congr 1
    · intro α hα
      rw [eval_kleene_or, kleeneOr_eq_true_iff] at hα
      rcases hα with hα | hα
      · obtain ⟨p, hp, hpev⟩ := ihF.2.2.1 α hα
        exact ⟨(p.1 + 1, p.2), List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩), hpev⟩
      · obtain ⟨p, hp, hpev⟩ := ihG.2.2.1 α hα
        exact ⟨(p.1 + 1, p.2), List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩), hpev⟩
    · intro p hp β hβ
      rw [List.mem_append] at hp
      rw [eval_kleene_or, kleeneOr_eq_true_iff]
      rcases hp with hp | hp
      · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact Or.inl (ihF.2.2.2 q hq β hβ)
      · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact Or.inr (ihG.2.2.2 q hq β hβ)

private theorem dnf_primeImplicant_capacity {n : ℕ} {G : Formula Boolean.signature (n + 2 ^ n)}
    (hG : IsHazardFree G (mux n)) (hDNF : IsDNF G) :
    ∑ σ : TernaryString n, 2 ^ Nat.clog 2 (stableCount (muxPrimeImp σ)) ≤ 2 ^ deMorganDepth G := by
  have hspec := dnfLeaves_spec hDNF
  have hleaf : ∀ σ : TernaryString n, ∃ i : Fin (dnfLeaves G).length,
      ((dnfLeaves G)[i]).2.eval kleeneInterpretation (muxPrimeImp σ) = some true := by
    intro σ
    have hev : G.eval kleeneInterpretation (muxPrimeImp σ) = some true :=
      (hG (muxPrimeImp σ)).trans (isImplicant_muxPrimeImp σ)
    obtain ⟨p, hp, hpev⟩ := hspec.2.2.1 (muxPrimeImp σ) hev
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨⟨i, hi⟩, hpev⟩
  let idx : TernaryString n → Fin (dnfLeaves G).length := fun σ => (hleaf σ).choose
  have hidx_eval : ∀ σ : TernaryString n,
      ((dnfLeaves G)[idx σ]).2.eval kleeneInterpretation (muxPrimeImp σ) = some true :=
    fun σ => (hleaf σ).choose_spec
  have hsupport : ∀ σ : TernaryString n, ∀ k : Fin (n + 2 ^ n),
      (muxPrimeImp σ k).isSome → k ∈ supportVars ((dnfLeaves G)[idx σ]).2 := by
    intro σ k hk
    by_contra hnot
    let C := ((dnfLeaves G)[idx σ]).2
    let α' : TernaryString (n + 2 ^ n) := Function.update (muxPrimeImp σ) k none
    have hevC : C.eval kleeneInterpretation α' = some true :=
      (eval_kleene_eq_of_update_not_mem C (muxPrimeImp σ) k hnot none).trans (hidx_eval σ)
    have hevG : G.eval kleeneInterpretation α' = some true :=
      hspec.2.2.2 _ (List.getElem_mem (idx σ).isLt) α' hevC
    have himp : IsImplicant (mux n) α' := (hG α').symm.trans hevG
    have hle : InstabLe α' (muxPrimeImp σ) := by
      intro j b hj
      by_cases hjk : j = k
      · subst hjk; simp [α'] at hj
      · simpa [α', hjk] using hj
    have heq := (isPrimeImplicant_muxPrimeImp σ).2 α' himp hle
    have hk' := congrFun heq k
    simp only [α', Function.update_self] at hk'
    cases hk0 : muxPrimeImp σ k <;> rw [hk0] at hk hk'
    · simp at hk
    · cases hk'
  have hinj : Function.Injective idx := by
    intro σ₁ σ₂ h
    have h12 : InstabLe (muxPrimeImp σ₁) (muxPrimeImp σ₂) := by
      intro k b hk
      have hmem : k ∈ supportVars ((dnfLeaves G)[idx σ₁]).2 :=
        hsupport σ₁ k (by simp [hk])
      have hev₁ := hidx_eval σ₁
      have hev₂ : ((dnfLeaves G)[idx σ₁]).2.eval kleeneInterpretation (muxPrimeImp σ₂) =
          some true := by
        have hidx_eq : ((dnfLeaves G)[idx σ₁]).2 = ((dnfLeaves G)[idx σ₂]).2 :=
          congrArg (fun j : Fin (dnfLeaves G).length => ((dnfLeaves G)[j]).2) h
        rw [hidx_eq]
        exact hidx_eval σ₂
      have hpure := (hspec.1 _ (List.getElem_mem (idx σ₁).isLt)).1
      have hagree := pureAnd_eval_agree hpure hev₁ hev₂ k hmem
      rw [← hagree, hk]
    exact muxPrimeImp_injective
      ((isPrimeImplicant_muxPrimeImp σ₂).2 _ (isImplicant_muxPrimeImp σ₁) h12)
  have hle_sum : ∀ σ : TernaryString n,
      2 ^ Nat.clog 2 (stableCount (muxPrimeImp σ)) ≤
        2 ^ deMorganDepth ((dnfLeaves G)[idx σ]).2 := by
    intro σ
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hcard : stableCount (muxPrimeImp σ) ≤ (supportVars ((dnfLeaves G)[idx σ]).2).card :=
      Finset.card_le_card fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hsupport σ k hk
    exact hcard.trans (supportVars_card_le_two_pow_depth_pureAnd
      (hspec.1 _ (List.getElem_mem (idx σ).isLt)).1)
  calc
    ∑ σ : TernaryString n, 2 ^ Nat.clog 2 (stableCount (muxPrimeImp σ))
        ≤ ∑ σ : TernaryString n, 2 ^ deMorganDepth ((dnfLeaves G)[idx σ]).2 :=
      Finset.sum_le_sum fun σ _ => hle_sum σ
    _ ≤ ∑ i : Fin (dnfLeaves G).length, 2 ^ deMorganDepth ((dnfLeaves G)[i]).2 :=
      Finset.sum_le_sum_of_injOn idx (fun σ _ τ _ h => hinj h) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ i : Fin (dnfLeaves G).length, 2 ^ (deMorganDepth G - ((dnfLeaves G)[i]).1) := by
      refine Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) ?_
      have hi := (hspec.1 _ (List.getElem_mem i.isLt)).2
      change ((dnfLeaves G)[i]).1 + deMorganDepth ((dnfLeaves G)[i]).2 ≤ deMorganDepth G at hi
      omega
    _ = ((dnfLeaves G).map fun p => 2 ^ (deMorganDepth G - p.1)).sum :=
      (list_map_sum_eq_fin_sum (dnfLeaves G) fun p => 2 ^ (deMorganDepth G - p.1)).symm
    _ = 2 ^ deMorganDepth G := hspec.2.1

/-! ### Counting Unstable Bits and Stable Coordinates of `muxPrimeImp σ` -/

/-- Number of unstable (`none` / `u`) coordinates of a ternary string. -/
@[expose] public def uCount {n : ℕ} (σ : TernaryString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => σ i = none).card

public theorem uCount_eq_card {n : ℕ} (σ : TernaryString n) :
    uCount σ = (Finset.univ.filter fun i : Fin n => σ i = none).card := rfl

@[simp] public theorem uCount_zero (σ : TernaryString 0) : uCount σ = 0 := by
  simp [uCount]

@[simp] public theorem uCount_ofBitString {n : ℕ} (a : BitString n) :
    uCount (ofBitString a) = 0 := by
  simp [uCount, ofBitString_apply]

public theorem stableCount_add_uCount {n : ℕ} (σ : TernaryString n) :
    stableCount σ + uCount σ = n := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => (σ i).isSome)
      (Finset.univ.filter fun i : Fin n => σ i = none) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h2] at h1
  have hunion : (Finset.univ.filter fun i : Fin n => (σ i).isSome) ∪
      (Finset.univ.filter fun i : Fin n => σ i = none) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : σ i <;> simp
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
  exact hc.symm

private theorem isResolution_cons_iff {n : ℕ} (σ₀ : Option Bool) (σ' : TernaryString n)
    (b : Bool) (s' : BitString n) :
    IsResolution (Fin.cons σ₀ σ' : TernaryString (n + 1)) (Fin.cons b s') ↔
      BitInstabLe σ₀ (some b) ∧ IsResolution σ' s' := by
  constructor
  · intro h
    refine ⟨fun c hc => ?_, fun i c hc => ?_⟩
    · simpa using h 0 c hc
    · simpa using h i.succ c hc
  · rintro ⟨h0, h'⟩ k c hc
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero] at hc ⊢
      exact Option.some.inj (h0 c hc)
    | succ i =>
      simp only [Fin.cons_succ] at hc ⊢
      exact h' i c hc

private theorem card_isResolution_bitString (n : ℕ) (σ : TernaryString n) :
    (@Finset.filter (BitString n) (fun s : BitString n => IsResolution σ s)
      (fun _ => Classical.propDecidable _) Finset.univ).card = 2 ^ uCount σ := by
  classical
  induction n with
  | zero =>
    have hun : uCount σ = 0 := by simp [uCount]
    rw [hun, pow_zero]
    have hsub : (Finset.univ.filter fun s : BitString 0 => IsResolution σ s) = Finset.univ := by
      ext s
      simp [isResolution_zero]
    rw [hsub, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_zero]
  | succ n ih =>
    let tailσ : TernaryString n := Fin.tail σ
    have hu_eq : uCount σ = (if σ 0 = none then 1 else 0) + uCount tailσ := by
      have hs0 : uCount σ = ∑ i : Fin (n + 1), if σ i = none then 1 else 0 := by
        rw [uCount, Finset.card_filter]
      have hst : uCount tailσ = ∑ i : Fin n, if tailσ i = none then 1 else 0 := by
        rw [uCount, Finset.card_filter]
      rw [hs0, Fin.sum_univ_succ, hst]
      rfl
    let eqv : BitString (n + 1) ≃ Bool × BitString n :=
      { toFun := fun s => (s 0, Fin.tail s)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun s => Fin.cons_self_tail s
        right_inv := fun ⟨b, s'⟩ => by ext <;> simp }
    have hcard_eq : (Finset.univ.filter fun s : BitString (n + 1) => IsResolution σ s).card =
        (Finset.univ.filter fun p : Bool × BitString n =>
          BitInstabLe (σ 0) (some p.1) ∧ IsResolution tailσ p.2).card := by
      rw [← Finset.card_map eqv.toEmbedding]
      congr 1
      ext ⟨b, s'⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨s, hs, hsq⟩
        have heq : s = Fin.cons b s' := by simpa [eqv] using congrArg eqv.symm hsq
        subst heq
        have hs' : IsResolution (Fin.cons (σ 0) tailσ) (Fin.cons b s') := by
          simpa [tailσ, Fin.cons_self_tail] using hs
        exact (isResolution_cons_iff _ _ _ _).mp hs'
      · rintro ⟨h0, h'⟩
        refine ⟨Fin.cons b s', ?_, by simp [eqv]⟩
        rw [← Fin.cons_self_tail σ]
        exact (isResolution_cons_iff _ _ _ _).mpr ⟨h0, h'⟩
    rw [hcard_eq, hu_eq]
    cases h0 : σ 0 with
    | none =>
      have hfilt : (Finset.univ.filter fun p : Bool × BitString n =>
          BitInstabLe none (some p.1) ∧ IsResolution tailσ p.2) =
          (Finset.univ : Finset Bool) ×ˢ
            (Finset.univ.filter fun s' : BitString n => IsResolution tailσ s') := by
        ext ⟨b, s'⟩
        simp [bitInstabLe_none]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_bool, ih tailσ]
      simp [pow_add]
    | some c =>
      have hfilt : (Finset.univ.filter fun p : Bool × BitString n =>
          BitInstabLe (some c) (some p.1) ∧ IsResolution tailσ p.2) =
          ({c} : Finset Bool) ×ˢ
            (Finset.univ.filter fun s' : BitString n => IsResolution tailσ s') := by
        ext ⟨b, s'⟩
        simp [bitInstabLe_some_iff, eq_comm, and_comm]
      rw [hfilt, Finset.card_product, Finset.card_singleton, one_mul, ih tailσ]
      simp

public theorem card_isResolution_fin {n : ℕ} (σ : TernaryString n)
    [DecidablePred fun j : Fin (2 ^ n) => IsResolution σ (bitsOfFin n j)] :
    (Finset.univ.filter fun j : Fin (2 ^ n) => IsResolution σ (bitsOfFin n j)).card =
      2 ^ uCount σ := by
  classical
  convert (card_isResolution_bitString n σ) using 1
  refine Finset.card_nbij' (fun j => bitsOfFin n j) (fun s => bin s) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rwa [bitsOfFin_bin]
  · intro j _; exact bin_bitsOfFin n j
  · intro s _; exact bitsOfFin_bin n s

public theorem stableCount_muxPrimeImp {n : ℕ} (σ : TernaryString n) :
    stableCount (muxPrimeImp σ) = stableCount σ + 2 ^ uCount σ := by
  classical
  have hcard : stableCount (muxPrimeImp σ) =
      (Finset.univ.filter fun i : Fin n => (σ i).isSome).card +
      (Finset.univ.filter fun j : Fin (2 ^ n) => IsResolution σ (bitsOfFin n j)).card := by
    have h1 := Finset.card_filter (fun k => (muxPrimeImp σ k).isSome)
      (Finset.univ : Finset (Fin (n + 2 ^ n)))
    have hsplit : (∑ k : Fin (n + 2 ^ n), if (muxPrimeImp σ k).isSome then 1 else 0) =
        (∑ i : Fin n, if (muxPrimeImp σ (selIdx n i)).isSome then 1 else 0) +
        (∑ j : Fin (2 ^ n), if (muxPrimeImp σ (dataIdx n j)).isSome then 1 else 0) := by
      rw [Fin.sum_univ_add]
      rfl
    rw [stableCount_eq_card, h1, hsplit]
    have hs1 : (∑ i : Fin n, if (muxPrimeImp σ (selIdx n i)).isSome then 1 else 0) =
        stableCount σ := by
      rw [stableCount_eq_card, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [muxPrimeImp_selIdx]
    have hs2 : (∑ j : Fin (2 ^ n), if (muxPrimeImp σ (dataIdx n j)).isSome then 1 else 0) =
        (Finset.univ.filter fun j : Fin (2 ^ n) => IsResolution σ (bitsOfFin n j)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [muxPrimeImp_dataIdx]
      by_cases hres : IsResolution σ (bitsOfFin n j) <;> simp [hres]
    rw [hs1, hs2]
    rfl
  rw [hcard, card_isResolution_fin]
  rfl

public theorem sum_two_pow_uCount (n : ℕ) :
    ∑ σ : TernaryString n, 2 ^ uCount σ = 4 ^ n := by
  induction n with
  | zero =>
    have huniq : (Finset.univ : Finset (TernaryString 0)) = {Fin.elim0} := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i => i.elim0
    have h0 : uCount (Fin.elim0 : TernaryString 0) = 0 := by simp [uCount]
    rw [huniq, Finset.sum_singleton, h0, pow_zero, pow_zero]
  | succ n ih =>
    let eqv : TernaryString (n + 1) ≃ Option Bool × TernaryString n :=
      { toFun := fun σ => (σ 0, Fin.tail σ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun σ => Fin.cons_self_tail σ
        right_inv := fun ⟨x, σ'⟩ => by ext <;> simp }
    have hsum : ∑ σ : TernaryString (n + 1), 2 ^ uCount σ =
        ∑ p : Option Bool × TernaryString n,
          2 ^ ((if p.1 = none then 1 else 0) + uCount p.2) := by
      refine Fintype.sum_equiv eqv _ _ fun σ => ?_
      dsimp [eqv]
      have hu : uCount σ = (if σ 0 = none then 1 else 0) + uCount (Fin.tail σ) := by
        rw [uCount, Finset.card_filter, Fin.sum_univ_succ]
        congr 1
        rw [uCount, Finset.card_filter]
        rfl
      rw [hu]
    rw [hsum, Fintype.sum_prod_type]
    simp only [Fintype.sum_option, Fintype.sum_bool, ↓reduceIte]
    have hcomm :
        (∑ x : TernaryString n, 2 ^ (1 + uCount x)) +
        ((∑ x : TernaryString n,
            2 ^ ((if (some true : Option Bool) = none then 1 else 0) + uCount x)) +
         (∑ x : TernaryString n,
            2 ^ ((if (some false : Option Bool) = none then 1 else 0) + uCount x))) =
        ∑ x : TernaryString n,
          (2 ^ (1 + uCount x) +
           (2 ^ ((if (some true : Option Bool) = none then 1 else 0) + uCount x) +
            2 ^ ((if (some false : Option Bool) = none then 1 else 0) + uCount x))) := by
      simp only [Finset.sum_add_distrib]
    have hterm : ∑ x : TernaryString n,
        (2 ^ (1 + uCount x) +
         (2 ^ ((if (some true : Option Bool) = none then 1 else 0) + uCount x) +
          2 ^ ((if (some false : Option Bool) = none then 1 else 0) + uCount x))) =
        ∑ x : TernaryString n, 4 * 2 ^ uCount x := by
      refine Finset.sum_congr rfl fun x _ => by
        simp [pow_add]
        ring
    rw [hcomm, hterm, ← Finset.mul_sum, ih, pow_succ']

public theorem sum_stableCount : ∀ (n : ℕ),
    ∑ σ : TernaryString n, stableCount σ = if n = 0 then 0 else 2 * n * 3 ^ (n - 1)
  | 0 => by
    have huniq : (Finset.univ : Finset (TernaryString 0)) = {Fin.elim0} := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i => i.elim0
    have h0 : stableCount (Fin.elim0 : TernaryString 0) = 0 := stableCount_zero _
    rw [huniq, Finset.sum_singleton, h0]
    simp
  | n + 1 => by
    have ih := sum_stableCount n
    let eqv : TernaryString (n + 1) ≃ Option Bool × TernaryString n :=
      { toFun := fun σ => (σ 0, Fin.tail σ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun σ => Fin.cons_self_tail σ
        right_inv := fun ⟨x, σ'⟩ => by ext <;> simp }
    have hsum : ∑ σ : TernaryString (n + 1), stableCount σ =
        ∑ p : Option Bool × TernaryString n,
          ((if p.1.isSome then 1 else 0) + stableCount p.2) := by
      refine Fintype.sum_equiv eqv _ _ fun σ => ?_
      dsimp [eqv]
      have hs : stableCount σ =
          (if (σ 0).isSome then 1 else 0) + stableCount (Fin.tail σ) := by
        rw [stableCount_eq_card, Finset.card_filter, Fin.sum_univ_succ]
        congr 1
        rw [stableCount_eq_card, Finset.card_filter]
        rfl
      rw [hs]
    rw [hsum, Fintype.sum_prod_type]
    simp only [Fintype.sum_option, Option.isSome_none, Option.isSome_some, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte, zero_add]
    have hcomm :
        (∑ x : TernaryString n, stableCount x) +
        ((∑ x : TernaryString n, (1 + stableCount x)) +
         (∑ x : TernaryString n, (1 + stableCount x))) =
        ∑ x : TernaryString n,
          (stableCount x + ((1 + stableCount x) + (1 + stableCount x))) := by
      simp only [Finset.sum_add_distrib]
    rw [hcomm]
    have hterm : ∑ x : TernaryString n,
        (stableCount x + ((1 + stableCount x) + (1 + stableCount x))) =
        ∑ x : TernaryString n, (3 * stableCount x + 2) := by
      refine Finset.sum_congr rfl fun x _ => by omega
    rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    have h2 : ∑ _ : TernaryString n, 2 = 2 * 3 ^ n := by
      simp [Fintype.card_option, Fintype.card_bool, mul_comm]
    rw [h2]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [pow_succ' 3 m]
      ring

/-! ### Theorem 31 Lower Bound -/

public theorem thm31_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (2 * n + 2 : ℕ∞) ≤ hazardFreeAltDepthTwoDepth (mux n) := by
  refine le_hazardFreeAltDepthTwoDepth_iff.mpr fun F hF hA => ?_
  obtain ⟨G, hG, hDNF, hdep⟩ := exists_hazardFree_dnf_of_altDepthTwo hF hA
  rw [← hdep]
  have hcap := dnf_primeImplicant_capacity hG hDNF
  let allNone : TernaryString n := fun _ => none
  have hterm : ∀ σ : TernaryString n,
      2 * 2 ^ uCount σ + (if uCount σ = 0 then 2 else 0) ≤
        2 ^ Nat.clog 2 (stableCount (muxPrimeImp σ)) +
        (if σ = allNone then 2 ^ n else 0) := by
    intro σ
    rw [stableCount_muxPrimeImp]
    have hu_le : uCount σ ≤ n := by
      have := stableCount_add_uCount σ
      omega
    have hclog := Nat.le_pow_clog (by decide : 1 < 2) (stableCount σ + 2 ^ uCount σ)
    by_cases hnone : σ = allNone
    · subst hnone
      have hu : uCount allNone = n := by simp [uCount, allNone]
      have hs : stableCount allNone = 0 := by
        have := stableCount_add_uCount allNone
        omega
      rw [hu, hs]
      have hne0 : n ≠ 0 := by omega
      simp only [↓reduceIte, hne0, zero_add]
      rw [Nat.clog_pow 2 n (by decide)]
      omega
    · simp only [hnone, ↓reduceIte]
      have hlt_u : uCount σ < n := by
        refine lt_of_le_of_ne hu_le fun heq => hnone ?_
        funext i
        by_contra hne
        have hsub : (Finset.univ.filter fun j : Fin n => σ j = none) ⊂ Finset.univ := by
          rw [Finset.ssubset_univ_iff]
          intro hall
          have hi : i ∈ Finset.univ.filter fun j : Fin n => σ j = none := by
            rw [hall]
            exact Finset.mem_univ i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hne hi
        have hcard := Finset.card_lt_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        exact absurd heq
          (by change (Finset.univ.filter fun j : Fin n => σ j = none).card ≠ n; omega)
      have hs_pos : 0 < stableCount σ := by
        have := stableCount_add_uCount σ
        omega
      by_cases hu0 : uCount σ = 0
      · simp only [hu0, ↓reduceIte, pow_zero]
        have hsn : stableCount σ = n := by
          have := stableCount_add_uCount σ
          omega
        rw [hsn]
        have hclog2 : 2 ≤ Nat.clog 2 (n + 1) := by
          have hlt : 1 < Nat.clog 2 (n + 1) := by
            rw [Nat.lt_clog_iff_pow_lt (by decide)]
            norm_num
            omega
          exact hlt
        have hpow : 4 ≤ 2 ^ Nat.clog 2 (n + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.pow_le_pow_right (by decide) hclog2
        omega
      · simp only [hu0, ↓reduceIte]
        have hgt : 2 ^ uCount σ < stableCount σ + 2 ^ uCount σ := by omega
        have hlt_pow : 2 ^ uCount σ < 2 ^ Nat.clog 2 (stableCount σ + 2 ^ uCount σ) :=
          lt_of_lt_of_le hgt hclog
        have hlt_exp : uCount σ < Nat.clog 2 (stableCount σ + 2 ^ uCount σ) :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
        calc
          2 * 2 ^ uCount σ + 0 = 2 ^ (uCount σ + 1) := by rw [add_zero, pow_succ']
          _ ≤ 2 ^ Nat.clog 2 (stableCount σ + 2 ^ uCount σ) :=
            Nat.pow_le_pow_right (by decide) hlt_exp
          _ ≤ _ := Nat.le_add_right _ _
  have hsum_le := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hterm σ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
  have hsum_none : ∑ σ : TernaryString n, (if σ = allNone then 2 ^ n else 0) = 2 ^ n := by
    simp
  have hsum_2u : ∑ σ : TernaryString n, 2 * 2 ^ uCount σ = 2 * 4 ^ n := by
    rw [← Finset.mul_sum, sum_two_pow_uCount]
  have hsum_u0 : ∑ σ : TernaryString n, (if uCount σ = 0 then 2 else 0) = 2 * 2 ^ n := by
    have hbij : (Finset.univ.filter fun σ : TernaryString n => uCount σ = 0).card = 2 ^ n := by
      have hcard_b : (Finset.univ : Finset (BitString n)).card = 2 ^ n := by
        simp [Fintype.card_bool]
      rw [← hcard_b]
      refine Finset.card_nbij' defaultResolution ofBitString ?_ ?_ ?_ ?_
      · intro σ _; simp
      · intro a _
        simp
      · intro σ hσ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, uCount,
          Finset.card_eq_zero] at hσ
        ext i
        cases hσi : σ i with
        | none =>
          have hi : i ∈ Finset.univ.filter (fun j : Fin n => σ j = none) := by simp [hσi]
          rw [hσ] at hi
          cases hi
        | some b => simp [ofBitString_apply, defaultResolution_apply, hσi]
      · intro a _
        ext i; simp [defaultResolution_apply, ofBitString_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hbij]
    ring
  rw [hsum_none, hsum_2u, hsum_u0] at hsum_le
  have h4 : 2 * 4 ^ n = 2 ^ (2 * n + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ']
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hgt : 2 ^ (2 * n + 1) < ∑ σ : TernaryString n,
      2 ^ Nat.clog 2 (stableCount (muxPrimeImp σ)) := by
    omega
  have hlt_pow : 2 ^ (2 * n + 1) < 2 ^ deMorganDepth G := lt_of_lt_of_le hgt hcap
  have hlt_nat : 2 * n + 1 < deMorganDepth G :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
  exact_mod_cast hlt_nat

end Papers.lipics_itcs_2023_74

end
