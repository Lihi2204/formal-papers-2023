module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2311_06582.CombinatoryArray
public import Papers.arxiv_2311_06582.GenPowerCard
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Reduction from Combinatory Array Logic to Generalised Powers (`main.tex:165-167`)

This module proves polynomial-time computability of `calToGenPowerCard` (defined in
`CombinatoryArray.lean`), establishing the first Theorem of Section 3 (`main.tex:165-167`) in
Rodrigo Raya, *Combinatory Array Logic with Sums* (`arXiv:2311.06582`), together with the NP
membership corollary for quantifier-free Combinatory Array Logic over LIA and a non-degenerate
satisfiable witness.

## Main results

* `computableInPolyTime_calToGenPowerCard`: polynomial-time computability of `calToGenPowerCard`.
* `calToGenPowerCard_polyTime_reduction`: **Theorem (`main.tex:165-167`)** — polynomial-time
  many-one reduction from `CALSat` to `GenPowerCardSat`.
* `calQF_mem_NP`: quantifier-free Combinatory Array Logic over LIA is in `NP`.
* `calSat_nondegenerate_witness`: unconditional non-degenerate satisfiable witness.
-/

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

namespace Papers.arxiv_2311_06582

public section

/-! ### 6. Polynomial-time computability of `calToGenPowerCard` -/

private theorem polyOfEq {α β : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ a, f a = g a) :
    ComputableInPolyTime g encA encB :=
  hf.of_enc_eq fun a => congrArg encB (h a).symm

private lemma shiftQFLIA_toRPN (n m : ℕ) (φ : QFLIAFormula) :
    (shiftQFLIA n m φ).toRPN = φ.toRPN.map fun tok =>
      match tok with
      | .atom a => .atom (shiftLinearIneq n m a)
      | t => t := by
  induction φ with
  | tt | ff | atom _ => rfl
  | not ψ ih => simp [shiftQFLIA_not, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [shiftQFLIA_and, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [shiftQFLIA_or, ih₁, ih₂]

private lemma conjAtoms_toRPN (l : List LinearIneq) :
    (conjAtoms l).toRPN =
      .tt :: l.reverse.flatMap fun a => [.atom a, .and] := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [conjAtoms_cons, QFLIAFormula.toRPN_and, QFLIAFormula.toRPN_atom, ih]
    simp [List.append_assoc]

/-- Token-level translation matching `translateCALFormula`. -/
private def translateCALToken (incBase paramOff : ℕ) (p : CALToken × ℕ) : QFLIAToken :=
  match p.1 with
  | .tt => .tt
  | .ff => .ff
  | .not => .not
  | .and => .and
  | .or => .or
  | .atom (.elemIneq ineq) => .atom ⟨List.replicate paramOff 0 ++ ineq.coeffs, ineq.rhs⟩
  | .atom _ => .atom ⟨unitCoeffs (incBase + p.2) (-1), -1⟩

private lemma translateCALFormula_toRPN (incBase paramOff : ℕ) (φ : CALFormula) (pos : ℕ) :
    (translateCALFormula incBase paramOff φ pos).toRPN =
      (φ.toRPN.zipIdx pos).map (translateCALToken incBase paramOff) := by
  induction φ generalizing pos with
  | tt => rfl
  | ff => rfl
  | atom a => cases a <;> rfl
  | not ψ ih =>
    rw [translateCALFormula_not, QFLIAFormula.toRPN_not, CALFormula.toRPN_not, List.zipIdx_append,
      List.map_append, ih pos]; rfl
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [translateCALFormula_and, QFLIAFormula.toRPN_and, CALFormula.toRPN_and, List.zipIdx_append,
      List.zipIdx_append, List.map_append, List.map_append, ih₂ pos,
      ih₁ (pos + ψ₂.toRPN.length)]; rfl
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    rw [translateCALFormula_or, QFLIAFormula.toRPN_or, CALFormula.toRPN_or, List.zipIdx_append,
      List.zipIdx_append, List.map_append, List.map_append, ih₂ pos,
      ih₁ (pos + ψ₂.toRPN.length)]; rfl

private theorem computableInPolyTime_unitCoeffs (c : ℤ) :
    ComputableInPolyTime (fun i : ℕ => unitCoeffs i c) encUnary (encList encIntBin) := by
  have h1 : ComputableInPolyTime (fun i : ℕ => List.replicate i (0 : ℤ))
      encUnary (encList encIntBin) :=
    replicate id' (const (0 : ℤ))
  exact (listAppend encIntBin).comp (h1.prod (const [c]))

private theorem computableInPolyTime_twoVarCoeffs (ci cj : ℤ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => twoVarCoeffs p.1 p.2 ci cj)
      (encPair encUnary encUnary) (encList encIntBin) := by
  have hmax : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2 + 1)
      (encPair encUnary encUnary) encUnary := by
    have hle : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
        (encPair encUnary encUnary) encBool := by fun_prop
    have hm : ComputableInPolyTime (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.2 else p.1)
        (encPair encUnary encUnary) encUnary := hle.ite (snd _ _) (fst _ _)
    exact polyOfEq (unary_add.comp (hm.prod (const 1))) fun p => by
      dsimp only [Function.comp_def]
      by_cases h : p.1 ≤ p.2 <;> simp [h]
      omega
  have hrng : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (max p.1 p.2 + 1))
      (encPair encUnary encUnary) (encList encUnary) := range.comp hmax
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        (if q.2 == q.1.1 then ci else 0) + (if q.2 == q.1.2 then cj else 0))
      (encPair (encPair encUnary encUnary) encUnary) encIntBin := by
    have heq1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2 == q.1.1)
        (encPair (encPair encUnary encUnary) encUnary) encBool :=
      polyOfEq (unary_eq' (snd _ _) ((fst _ _).comp (fst _ _))) fun q => by
        by_cases h : q.2 = q.1.1 <;> simp [h]
    have heq2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2 == q.1.2)
        (encPair (encPair encUnary encUnary) encUnary) encBool :=
      polyOfEq (unary_eq' (snd _ _) ((snd _ _).comp (fst _ _))) fun q => by
        by_cases h : q.2 = q.1.2 <;> simp [h]
    exact intBin_add.comp ((heq1.ite (const ci) (const 0)).prod (heq2.ite (const cj) (const 0)))
  exact mapWithInput hrng hbody

private theorem computableInPolyTime_varEqConstQFLIA (c : ℤ) :
    ComputableInPolyTime (fun i : ℕ => varEqConstQFLIA i c) encUnary encQFLIA := by
  have h1 : ComputableInPolyTime (fun i : ℕ => QFLIAToken.atom ⟨unitCoeffs i (-1), -c⟩)
      encUnary encQFLIAToken :=
    ((const 5).prod ((computableInPolyTime_unitCoeffs (-1)).prod (const (-c)))).of_enc_eq fun _ =>
      rfl
  have h2 : ComputableInPolyTime (fun i : ℕ => QFLIAToken.atom ⟨unitCoeffs i 1, c⟩)
      encUnary encQFLIAToken :=
    ((const 5).prod ((computableInPolyTime_unitCoeffs 1).prod (const c))).of_enc_eq fun _ => rfl
  let hl := (cons encQFLIAToken).comp (h1.prod ((cons encQFLIAToken).comp (h2.prod (const [.and]))))
  exact (polyOfEq hl fun i => (varEqConstQFLIA_toRPN i c).symm).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_eqVarsQFLIA :
    ComputableInPolyTime (fun p : ℕ × ℕ => eqVarsQFLIA p.1 p.2)
      (encPair encUnary encUnary) encQFLIA := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ =>
      QFLIAToken.atom ⟨twoVarCoeffs p.1 p.2 (-1) 1, 0⟩)
      (encPair encUnary encUnary) encQFLIAToken :=
    ((const 5).prod ((computableInPolyTime_twoVarCoeffs (-1) 1).prod (const 0))).of_enc_eq
      fun _ => rfl
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ =>
      QFLIAToken.atom ⟨twoVarCoeffs p.1 p.2 1 (-1), 0⟩)
      (encPair encUnary encUnary) encQFLIAToken :=
    ((const 5).prod ((computableInPolyTime_twoVarCoeffs 1 (-1)).prod (const 0))).of_enc_eq
      fun _ => rfl
  let hl := (cons encQFLIAToken).comp (h1.prod ((cons encQFLIAToken).comp (h2.prod (const [.and]))))
  exact (polyOfEq hl fun p => (eqVarsQFLIA_toRPN p.1 p.2).symm).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_unpackLinearIneq :
    ComputableInPolyTime (fun a : LinearIneq => (a.coeffs, a.rhs))
      encLinearIneq (encPair (encList encIntBin) encIntBin) := of_eq fun _ => rfl

private theorem computableInPolyTime_unpackQFLIAToken :
    ComputableInPolyTime (fun t : QFLIAToken =>
        (match t with | .tt => 0 | .ff => 1 | .not => 2 | .and => 3 | .or => 4 | .atom _ => 5,
         match t with | .atom a => a | _ => ⟨[], 0⟩))
      encQFLIAToken (encPair encUnary encLinearIneq) := of_eq fun t => by cases t <;> rfl

private theorem computableInPolyTime_unpackCAL :
    ComputableInPolyTime (fun I : CALInstance =>
        (((I.numArrays, I.numIndices), I.numElems), (I.arrDefs, I.formula.toRPN)))
      encCAL (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encList encCALArrDef) (encList encCALToken))) := of_eq fun _ => rfl

private theorem computableInPolyTime_unpackCALArrDef :
    ComputableInPolyTime (fun d : CALArrDef =>
        (match d with | .constArr _ _ => 0 | .writeArr _ _ _ _ => 1 | .mapPointwise _ => 2,
         match d with
         | .constArr res val => (((res, val), (0, 0)), QFLIAFormula.tt)
         | .writeArr res src idx val => (((res, src), (idx, val)), QFLIAFormula.tt)
         | .mapPointwise spec => (((0, 0), (0, 0)), spec)))
      encCALArrDef (encPair encUnary
        (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encQFLIA)) :=
  of_eq fun d => by cases d <;> rfl

private theorem computableInPolyTime_unpackCALToken :
    ComputableInPolyTime (fun t : CALToken =>
        (match t with | .tt => 0 | .ff => 1 | .not => 2 | .and => 3 | .or => 4 | .atom _ => 5,
         match t with | .atom a => a | _ => .arrEq 0 0))
      encCALToken (encPair encUnary encCALAtom) := of_eq fun t => by cases t <;> rfl

private theorem computableInPolyTime_unpackCALAtom :
    ComputableInPolyTime (fun a : CALAtom =>
        (match a with | .arrEq _ _ => 0 | .idxEq _ _ => 1 | .readEq _ _ _ => 2 | .elemIneq _ => 3,
         match a with
         | .arrEq a₁ a₂ => (((a₁, a₂), 0), LinearIneq.mk [] 0)
         | .idxEq p₁ p₂ => (((p₁, p₂), 0), LinearIneq.mk [] 0)
         | .readEq a i v => (((a, i), v), LinearIneq.mk [] 0)
         | .elemIneq ineq => (((0, 0), 0), ineq)))
      encCALAtom (encPair encUnary
        (encPair (encPair (encPair encUnary encUnary) encUnary) encLinearIneq)) :=
  of_eq fun a => by cases a <;> rfl

private theorem computableInPolyTime_shiftLinearIneq :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × LinearIneq => shiftLinearIneq p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encLinearIneq) encLinearIneq := by
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × LinearIneq => p.1.1)
      (encPair (encPair encUnary encUnary) encLinearIneq) encUnary :=
    (fst _ _).comp (fst _ _)
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × LinearIneq => p.1.2)
      (encPair (encPair encUnary encUnary) encLinearIneq) encUnary :=
    (snd _ _).comp (fst _ _)
  have hup := computableInPolyTime_unpackLinearIneq.comp (snd (encPair encUnary encUnary) _)
  have hcs : ComputableInPolyTime (fun p : (ℕ × ℕ) × LinearIneq => p.2.coeffs)
      (encPair (encPair encUnary encUnary) encLinearIneq) (encList encIntBin) := (fst _ _).comp hup
  have hrhs : ComputableInPolyTime (fun p : (ℕ × ℕ) × LinearIneq => p.2.rhs)
      (encPair (encPair encUnary encUnary) encLinearIneq) encIntBin := (snd _ _).comp hup
  have hcond : ComputableInPolyTime (fun p : (ℕ × ℕ) × LinearIneq =>
      decide (p.2.coeffs.length ≤ p.1.1))
      (encPair (encPair encUnary encUnary) encLinearIneq) encBool := by fun_prop
  have hshifted : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × LinearIneq =>
        p.2.coeffs.take p.1.1 ++ List.replicate p.1.2 (0 : ℤ) ++ p.2.coeffs.drop p.1.1)
      (encPair (encPair encUnary encUnary) encLinearIneq) (encList encIntBin) := by
    have htake : ComputableInPolyTime (fun p : (ℕ × ℕ) × LinearIneq => p.2.coeffs.take p.1.1)
        (encPair (encPair encUnary encUnary) encLinearIneq) (encList encIntBin) :=
      listTakeWithInput hcs hn
    have hrep : ComputableInPolyTime (fun p : (ℕ × ℕ) × LinearIneq => List.replicate p.1.2 (0 : ℤ))
        (encPair (encPair encUnary encUnary) encLinearIneq) (encList encIntBin) :=
      replicate hm (const (0 : ℤ))
    have hdrop : ComputableInPolyTime (fun p : (ℕ × ℕ) × LinearIneq => p.2.coeffs.drop p.1.1)
        (encPair (encPair encUnary encUnary) encLinearIneq) (encList encIntBin) :=
      listDropWithInput hcs hn
    exact (listAppend encIntBin).comp
      (((listAppend encIntBin).comp (htake.prod hrep)).prod hdrop)
  have hnewcs : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × LinearIneq => (shiftLinearIneq p.1.1 p.1.2 p.2).coeffs)
      (encPair (encPair encUnary encUnary) encLinearIneq) (encList encIntBin) :=
    polyOfEq (hcond.ite hcs hshifted) fun p => by
      rw [shiftLinearIneq_eq]; by_cases h : p.2.coeffs.length ≤ p.1.1 <;> simp [h]
  exact (hnewcs.prod hrhs).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_shiftQFLIA :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × QFLIAFormula => shiftQFLIA p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encQFLIA) encQFLIA := by
  have hrpn : ComputableInPolyTime (fun p : (ℕ × ℕ) × QFLIAFormula => p.2.toRPN)
      (encPair (encPair encUnary encUnary) encQFLIA) (encList encQFLIAToken) :=
    (of_eq (f := QFLIAFormula.toRPN) fun _ => rfl).comp (snd _ _)
  let fTok : ((ℕ × ℕ) × QFLIAFormula) → QFLIAToken → QFLIAToken := fun x tok =>
    match tok with | .atom a => .atom (shiftLinearIneq x.1.1 x.1.2 a) | t => t
  have htok : ComputableInPolyTime (fun q : ((ℕ × ℕ) × QFLIAFormula) × QFLIAToken => fTok q.1 q.2)
      (encPair (encPair (encPair encUnary encUnary) encQFLIA) encQFLIAToken) encQFLIAToken := by
    have hup := computableInPolyTime_unpackQFLIAToken.comp
      (snd (encPair (encPair encUnary encUnary) encQFLIA) _)
    have htag := (fst _ _).comp hup
    have hineq := (snd _ _).comp hup
    have his5 := unary_eq' htag (const 5)
    have hnm : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × QFLIAFormula) × QFLIAToken => q.1.1)
        (encPair (encPair (encPair encUnary encUnary) encQFLIA) encQFLIAToken)
        (encPair encUnary encUnary) :=
      (fst _ _).comp (fst _ _)
    have hshiftedAtom : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × QFLIAFormula) × QFLIAToken =>
          QFLIAToken.atom (shiftLinearIneq q.1.1.1 q.1.1.2
            (match q.2 with | .atom a => a | _ => ⟨[], 0⟩)))
        (encPair (encPair (encPair encUnary encUnary) encQFLIA) encQFLIAToken) encQFLIAToken :=
      ((const 5).prod (computableInPolyTime_shiftLinearIneq.comp (hnm.prod hineq))).of_enc_eq
        fun _ => rfl
    exact polyOfEq (his5.ite hshiftedAtom (snd _ _)) fun ⟨_, t⟩ => by
      cases t <;> simp [fTok]
  exact (mapWithInput (f := fTok) hrpn htok).of_enc_eq fun p =>
    congrArg (encList encQFLIAToken) (shiftQFLIA_toRPN p.1.1 p.1.2 p.2)

private theorem computableInPolyTime_setExprVar :
    ComputableInPolyTime SetExpr.var encUnary encSetExpr := by
  have htok : ComputableInPolyTime SetExprToken.var encUnary encSetExprToken :=
    ((const 5).prod id').of_enc_eq fun _ => rfl
  exact ((cons encSetExprToken).comp (htok.prod (const []))).of_enc_eq fun r => by
    simp [encSetExpr_apply]

private theorem computableInPolyTime_setExprComplVar :
    ComputableInPolyTime (fun r : ℕ => SetExpr.compl (.var r)) encUnary encSetExpr := by
  have htok : ComputableInPolyTime SetExprToken.var encUnary encSetExprToken :=
    ((const 5).prod id').of_enc_eq fun _ => rfl
  exact ((cons encSetExprToken).comp (htok.prod (const [.compl]))).of_enc_eq fun r => by
    simp [encSetExpr_apply]

private def calTokenFields (t : CALToken) : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) :=
  let a := match t with | .atom a => a | _ => .arrEq 0 0
  ((match t with | .tt => 0 | .ff => 1 | .not => 2 | .and => 3 | .or => 4 | .atom _ => 5,
    match a with | .arrEq _ _ => 0 | .idxEq _ _ => 1 | .readEq _ _ _ => 2 | .elemIneq _ => 3),
   match a with
   | .arrEq a₁ a₂ => ((a₁, a₂), 0)
   | .idxEq p₁ p₂ => ((p₁, p₂), 0)
   | .readEq arr idx val => ((arr, idx), val)
   | .elemIneq _ => ((0, 0), 0))

private theorem computableInPolyTime_calTokenFields :
    ComputableInPolyTime calTokenFields encCALToken
      (encPair (encPair encUnary encUnary) (encPair (encPair encUnary encUnary) encUnary)) := by
  have hupT := computableInPolyTime_unpackCALToken
  have httag := (fst _ _).comp hupT
  have hupA := computableInPolyTime_unpackCALAtom.comp ((snd _ _).comp hupT)
  have hatag := (fst _ _).comp hupA
  have habody := (snd _ _).comp hupA
  have hvs := (fst _ _).comp habody
  exact polyOfEq ((httag.prod hatag).prod hvs) fun t => by
    cases t with
    | atom a => cases a <;> rfl
    | _ => rfl

private theorem computableInPolyTime_wellFormed :
    ComputableInPolyTime CALInstance.wellFormed encCAL encBool := by
  have hU := computableInPolyTime_unpackCAL
  have hn : ComputableInPolyTime CALInstance.numArrays encCAL encUnary :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp hU))
  have hm : ComputableInPolyTime CALInstance.numIndices encCAL encUnary :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp hU))
  have he : ComputableInPolyTime CALInstance.numElems encCAL encUnary :=
    (snd _ _).comp ((fst _ _).comp hU)
  have hdefs : ComputableInPolyTime CALInstance.arrDefs encCAL (encList encCALArrDef) :=
    (fst _ _).comp ((snd _ _).comp hU)
  have hrpn : ComputableInPolyTime (fun I : CALInstance => I.formula.toRPN)
      encCAL (encList encCALToken) :=
    (snd _ _).comp ((snd _ _).comp hU)
  let fDefWF : CALInstance → CALArrDef → Bool :=
    fun I d => d.wellFormed I.numArrays I.numIndices I.numElems
  have hdefWF : ComputableInPolyTime (fun p : CALInstance × CALArrDef => fDefWF p.1 p.2)
      (encPair encCAL encCALArrDef) encBool := by
    have hup := computableInPolyTime_unpackCALArrDef.comp (snd encCAL _)
    have htag := (fst _ _).comp hup
    have hbody := (snd _ _).comp hup
    have hu1 := (fst _ _).comp ((fst _ _).comp ((fst _ _).comp hbody))
    have hu2 := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp hbody))
    have hu3 := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp hbody))
    have hu4 := (snd _ _).comp ((snd _ _).comp ((fst _ _).comp hbody))
    have hn' := hn.comp (fst encCAL encCALArrDef)
    have hm' := hm.comp (fst encCAL encCALArrDef)
    have he' := he.comp (fst encCAL encCALArrDef)
    have his0 := unary_eq' htag (const 0)
    have his1 := unary_eq' htag (const 1)
    have hc0 := bool_and' (unary_lt' hu1 hn') (unary_lt' hu2 he')
    have hc1 := bool_and' (bool_and' (bool_and' (unary_lt' hu1 hn') (unary_lt' hu2 hn'))
      (unary_lt' hu3 hm')) (unary_lt' hu4 he')
    exact polyOfEq (his0.ite hc0 (his1.ite hc1 (const true))) fun ⟨_, d⟩ => by
      cases d <;> rfl
  let fTokWF : CALInstance → CALToken → Bool :=
    fun I t => t.wellFormed I.numArrays I.numIndices I.numElems
  have htokWF : ComputableInPolyTime (fun p : CALInstance × CALToken => fTokWF p.1 p.2)
      (encPair encCAL encCALToken) encBool := by
    have hf := computableInPolyTime_calTokenFields.comp (snd encCAL _)
    have httag := (fst _ _).comp ((fst _ _).comp hf)
    have hatag := (snd _ _).comp ((fst _ _).comp hf)
    have hv1 := (fst _ _).comp ((fst _ _).comp ((snd _ _).comp hf))
    have hv2 := (snd _ _).comp ((fst _ _).comp ((snd _ _).comp hf))
    have hv3 := (snd _ _).comp ((snd _ _).comp hf)
    have hn' := hn.comp (fst encCAL encCALToken)
    have hm' := hm.comp (fst encCAL encCALToken)
    have he' := he.comp (fst encCAL encCALToken)
    have hisAtom := unary_eq' httag (const 5)
    have hisA0 := unary_eq' hatag (const 0)
    have hisA1 := unary_eq' hatag (const 1)
    have hisA2 := unary_eq' hatag (const 2)
    have hcA0 := bool_and' (unary_lt' hv1 hn') (unary_lt' hv2 hn')
    have hcA1 := bool_and' (unary_lt' hv1 hm') (unary_lt' hv2 hm')
    have hcA2 := bool_and' (bool_and' (unary_lt' hv1 hn') (unary_lt' hv2 hm')) (unary_lt' hv3 he')
    exact polyOfEq (hisAtom.ite (hisA0.ite hcA0 (hisA1.ite hcA1 (hisA2.ite hcA2 (const true))))
      (const true)) fun ⟨_, t⟩ => by
      cases t with
      | atom a => cases a <;> rfl
      | _ => rfl
  have ha1 := allWithInput (test := fDefWF) hdefs hdefWF
  have ha2 := allWithInput (test := fTokWF) hrpn htokWF
  exact bool_and.comp (ha1.prod ha2)

private theorem computableInPolyTime_calNumArrays :
    ComputableInPolyTime CALInstance.numArrays encCAL encUnary :=
  (fst _ _).comp ((fst _ _).comp ((fst _ _).comp computableInPolyTime_unpackCAL))

private theorem computableInPolyTime_calNumIndices :
    ComputableInPolyTime CALInstance.numIndices encCAL encUnary :=
  (snd _ _).comp ((fst _ _).comp ((fst _ _).comp computableInPolyTime_unpackCAL))

private theorem computableInPolyTime_calNumElems :
    ComputableInPolyTime CALInstance.numElems encCAL encUnary :=
  (snd _ _).comp ((fst _ _).comp computableInPolyTime_unpackCAL)

private theorem computableInPolyTime_calArrDefs :
    ComputableInPolyTime CALInstance.arrDefs encCAL (encList encCALArrDef) :=
  (fst _ _).comp ((snd _ _).comp computableInPolyTime_unpackCAL)

private theorem computableInPolyTime_calFormulaRPN :
    ComputableInPolyTime (fun I : CALInstance => I.formula.toRPN) encCAL (encList encCALToken) :=
  (snd _ _).comp ((snd _ _).comp computableInPolyTime_unpackCAL)

private theorem computableInPolyTime_calDefSetInterps :
    ComputableInPolyTime
      (fun I : CALInstance => I.arrDefs.flatMap (arrDefSetInterps I.numArrays I.numIndices))
      encCAL (encList encQFLIA) := by
  have hn := computableInPolyTime_calNumArrays
  have hm := computableInPolyTime_calNumIndices
  have hnm := unary_add.comp (hn.prod hm)
  refine flatMapWithInput computableInPolyTime_calArrDefs ?_
  have hup := computableInPolyTime_unpackCALArrDef.comp (snd encCAL _)
  have htag := (fst _ _).comp hup
  have hbody := (snd _ _).comp hup
  have hu1 := (fst _ _).comp ((fst _ _).comp ((fst _ _).comp hbody))
  have hu2 := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp hbody))
  have hu4 := (snd _ _).comp ((snd _ _).comp ((fst _ _).comp hbody))
  have hspec := (snd _ _).comp hbody
  have hnm' := hnm.comp (fst encCAL encCALArrDef)
  have hn' := hn.comp (fst encCAL encCALArrDef)
  have hm' := hm.comp (fst encCAL encCALArrDef)
  have his0 := unary_eq' htag (const 0)
  have his1 := unary_eq' htag (const 1)
  let hc0 := (cons encQFLIA).comp
    ((computableInPolyTime_eqVarsQFLIA.comp (hu1.prod (unary_add.comp (hnm'.prod hu2)))).prod
      (const [.tt]))
  let hc1 := (cons encQFLIA).comp
    ((computableInPolyTime_eqVarsQFLIA.comp (hu1.prod (unary_add.comp (hnm'.prod hu4)))).prod
      ((cons encQFLIA).comp
        ((computableInPolyTime_eqVarsQFLIA.comp (hu1.prod hu2)).prod (const []))))
  let hc2 := (cons encQFLIA).comp
    ((computableInPolyTime_shiftQFLIA.comp ((hn'.prod hm').prod hspec)).prod (const [.tt]))
  exact polyOfEq (his0.ite hc0 (his1.ite hc1 hc2)) fun ⟨_, d⟩ => by
    cases d <;> rfl

private theorem computableInPolyTime_calFormSetInterps :
    ComputableInPolyTime
      (fun I : CALInstance => I.formula.toRPN.map (calTokenSetInterp I.numArrays I.numIndices))
      encCAL (encList encQFLIA) := by
  have hnm := unary_add.comp (computableInPolyTime_calNumArrays.prod
    computableInPolyTime_calNumIndices)
  refine mapWithInput computableInPolyTime_calFormulaRPN ?_
  have hf := computableInPolyTime_calTokenFields.comp (snd encCAL _)
  have httag := (fst _ _).comp ((fst _ _).comp hf)
  have hatag := (snd _ _).comp ((fst _ _).comp hf)
  have hv1 := (fst _ _).comp ((fst _ _).comp ((snd _ _).comp hf))
  have hv2 := (snd _ _).comp ((fst _ _).comp ((snd _ _).comp hf))
  have hv3 := (snd _ _).comp ((snd _ _).comp hf)
  have hnm' := hnm.comp (fst encCAL encCALToken)
  have hisAtom := unary_eq' httag (const 5)
  have hisA0 := unary_eq' hatag (const 0)
  have hisA2 := unary_eq' hatag (const 2)
  let hcA0 := computableInPolyTime_eqVarsQFLIA.comp (hv1.prod hv2)
  let hcA2 := computableInPolyTime_eqVarsQFLIA.comp (hv1.prod (unary_add.comp (hnm'.prod hv3)))
  exact polyOfEq (hisAtom.ite (hisA0.ite hcA0 (hisA2.ite hcA2 (const .tt))) (const .tt))
    fun ⟨_, t⟩ => by
      cases t with
      | atom a => cases a <;> rfl
      | _ => rfl

private theorem computableInPolyTime_calDefInclusions :
    ComputableInPolyTime
      (fun I : CALInstance => I.arrDefs.zipIdx.flatMap (arrDefInclusions I.numIndices))
      encCAL (encList (encPair encSetExpr encSetExpr)) := by
  have hm := computableInPolyTime_calNumIndices
  refine flatMapWithInput ((zipIdx encCALArrDef).comp computableInPolyTime_calArrDefs) ?_
  let encIn := encPair encCAL (encPair encCALArrDef encUnary)
  have hup := computableInPolyTime_unpackCALArrDef.comp
    ((fst encCALArrDef encUnary).comp (snd encCAL (encPair encCALArrDef encUnary)))
  have htag := (fst _ _).comp hup
  have hbody := (snd _ _).comp hup
  have hidx := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp hbody))
  have hp2 : ComputableInPolyTime (fun q : CALInstance × (CALArrDef × ℕ) => q.2.2)
      encIn encUnary := (snd _ _).comp (snd _ _)
  have hm' := hm.comp (fst encCAL (encPair encCALArrDef encUnary))
  have hpos0 : ComputableInPolyTime
      (fun q : CALInstance × (CALArrDef × ℕ) => q.1.numIndices + 2 * q.2.2) encIn encUnary :=
    polyOfEq (unary_add.comp (hm'.prod (unary_add.comp (hp2.prod hp2)))) fun q => by
      dsimp only [Function.comp_def]; omega
  have hpos1 : ComputableInPolyTime
      (fun q : CALInstance × (CALArrDef × ℕ) => q.1.numIndices + 2 * q.2.2 + 1) encIn encUnary :=
    unary_add.comp (hpos0.prod (const 1))
  have his1 := unary_eq' htag (const 1)
  let hcOther := (cons (encPair encSetExpr encSetExpr)).comp
    (((const (SetExpr.compl .empty)).prod
      (computableInPolyTime_setExprVar.comp hpos0)).prod (const [(.empty, .empty)]))
  let hcWrite := (cons (encPair encSetExpr encSetExpr)).comp
    ((((computableInPolyTime_setExprVar.comp hidx).prod
        (computableInPolyTime_setExprVar.comp hpos0))).prod
      ((cons (encPair encSetExpr encSetExpr)).comp
        ((((computableInPolyTime_setExprComplVar.comp hidx).prod
            (computableInPolyTime_setExprVar.comp hpos1))).prod (const []))))
  exact polyOfEq (his1.ite hcWrite hcOther) fun ⟨_, d, _⟩ => by
    cases d <;> rfl

private theorem computableInPolyTime_calFormInclusions :
    ComputableInPolyTime
      (fun I : CALInstance =>
        I.formula.toRPN.zipIdx.map (calTokenInclusion (I.numIndices + 2 * I.arrDefs.length)))
      encCAL (encList (encPair encSetExpr encSetExpr)) := by
  have hm := computableInPolyTime_calNumIndices
  have hD := (length_list encCALArrDef).comp computableInPolyTime_calArrDefs
  have h2D : ComputableInPolyTime (fun I : CALInstance => 2 * I.arrDefs.length) encCAL encUnary :=
    polyOfEq (unary_add.comp (hD.prod hD)) fun _ => by dsimp only [Function.comp_def]; omega
  have hincBase : ComputableInPolyTime (fun I : CALInstance => I.numIndices + 2 * I.arrDefs.length)
      encCAL encUnary := unary_add.comp (hm.prod h2D)
  refine mapWithInput ((zipIdx encCALToken).comp computableInPolyTime_calFormulaRPN) ?_
  let encIn := encPair encCAL (encPair encCALToken encUnary)
  have hf := computableInPolyTime_calTokenFields.comp
    ((fst encCALToken encUnary).comp (snd encCAL (encPair encCALToken encUnary)))
  have httag := (fst _ _).comp ((fst _ _).comp hf)
  have hatag := (snd _ _).comp ((fst _ _).comp hf)
  have hv1 := (fst _ _).comp ((fst _ _).comp ((snd _ _).comp hf))
  have hv2 := (snd _ _).comp ((fst _ _).comp ((snd _ _).comp hf))
  have hpos : ComputableInPolyTime
      (fun q : CALInstance × (CALToken × ℕ) =>
        q.1.numIndices + 2 * q.1.arrDefs.length + q.2.2) encIn encUnary :=
    unary_add.comp ((hincBase.comp (fst _ _)).prod ((snd _ _).comp (snd _ _)))
  have hisAtom := unary_eq' httag (const 5)
  have hisA0 := unary_eq' hatag (const 0)
  have hisA1 := unary_eq' hatag (const 1)
  have hisA2 := unary_eq' hatag (const 2)
  let hcA0 := (const (encIn := encIn) (encOut := encSetExpr) (SetExpr.compl .empty)).prod
    (computableInPolyTime_setExprVar.comp hpos)
  let hcA1 := (computableInPolyTime_setExprVar.comp hv1).prod
    (computableInPolyTime_setExprVar.comp hv2)
  let hcA2 := (computableInPolyTime_setExprVar.comp hv2).prod
    (computableInPolyTime_setExprVar.comp hpos)
  exact polyOfEq (hisAtom.ite (hisA0.ite hcA0 (hisA1.ite hcA1 (hisA2.ite hcA2
      (const (.empty, .empty)))))
    (const (.empty, .empty))) fun ⟨_, t, _⟩ => by
    cases t with
    | atom a => cases a <;> rfl
    | _ => rfl

private theorem computableInPolyTime_calTransRPN :
    ComputableInPolyTime (fun I : CALInstance =>
        (translateCALFormula (I.numIndices + 2 * I.arrDefs.length)
          (I.numIndices + 2 * I.arrDefs.length + I.formula.toRPN.length) I.formula 0).toRPN)
      encCAL (encList encQFLIAToken) := by
  have hm := computableInPolyTime_calNumIndices
  have hD := (length_list encCALArrDef).comp computableInPolyTime_calArrDefs
  have hR := (length_list encCALToken).comp computableInPolyTime_calFormulaRPN
  have h2D : ComputableInPolyTime (fun I : CALInstance => 2 * I.arrDefs.length) encCAL encUnary :=
    polyOfEq (unary_add.comp (hD.prod hD)) fun _ => by dsimp only [Function.comp_def]; omega
  have hincBase : ComputableInPolyTime (fun I : CALInstance => I.numIndices + 2 * I.arrDefs.length)
      encCAL encUnary := unary_add.comp (hm.prod h2D)
  have hparamOff : ComputableInPolyTime
      (fun I : CALInstance => I.numIndices + 2 * I.arrDefs.length + I.formula.toRPN.length)
      encCAL encUnary := unary_add.comp (hincBase.prod hR)
  have hmap : ComputableInPolyTime (fun I : CALInstance =>
      I.formula.toRPN.zipIdx.map
        (translateCALToken (I.numIndices + 2 * I.arrDefs.length)
          (I.numIndices + 2 * I.arrDefs.length + I.formula.toRPN.length)))
      encCAL (encList encQFLIAToken) := by
    refine mapWithInput ((zipIdx encCALToken).comp computableInPolyTime_calFormulaRPN) ?_
    let encIn := encPair encCAL (encPair encCALToken encUnary)
    have hupT := computableInPolyTime_unpackCALToken.comp
      ((fst encCALToken encUnary).comp (snd encCAL (encPair encCALToken encUnary)))
    have httag := (fst _ _).comp hupT
    have hupA := computableInPolyTime_unpackCALAtom.comp ((snd _ _).comp hupT)
    have hatag := (fst _ _).comp hupA
    have hineq := (snd _ _).comp ((snd _ _).comp hupA)
    have hupI := computableInPolyTime_unpackLinearIneq.comp hineq
    have hics := (fst _ _).comp hupI
    have hirhs := (snd _ _).comp hupI
    have hpos : ComputableInPolyTime (fun q : CALInstance × (CALToken × ℕ) =>
        q.1.numIndices + 2 * q.1.arrDefs.length + q.2.2) encIn encUnary :=
      unary_add.comp ((hincBase.comp (fst _ _)).prod ((snd _ _).comp (snd _ _)))
    have hpoff := hparamOff.comp (fst encCAL (encPair encCALToken encUnary))
    have hincTok : ComputableInPolyTime (fun q : CALInstance × (CALToken × ℕ) =>
        QFLIAToken.atom ⟨unitCoeffs (q.1.numIndices + 2 * q.1.arrDefs.length + q.2.2) (-1), -1⟩)
        encIn encQFLIAToken :=
      ((const 5).prod (((computableInPolyTime_unitCoeffs (-1)).comp hpos).prod
        (const (-1)))).of_enc_eq fun _ => rfl
    have helemTok : ComputableInPolyTime (fun q : CALInstance × (CALToken × ℕ) =>
        QFLIAToken.atom ⟨List.replicate (q.1.numIndices + 2 * q.1.arrDefs.length +
          q.1.formula.toRPN.length) 0 ++
          (match (match q.2.1 with | .atom a => a | _ => .arrEq 0 0) with
            | .elemIneq ineq => ineq | _ => ⟨[], 0⟩).coeffs,
          (match (match q.2.1 with | .atom a => a | _ => .arrEq 0 0) with
            | .elemIneq ineq => ineq | _ => ⟨[], 0⟩).rhs⟩)
        encIn encQFLIAToken :=
      ((const (encOut := encUnary) 5).prod (((listAppend encIntBin).comp
        ((replicate hpoff (const (0 : ℤ))).prod hics)).prod hirhs)).of_enc_eq fun ⟨_, t, _⟩ => by
        cases t with
        | atom a => cases a <;> rfl
        | _ => rfl
    have his0 := unary_eq' httag (const 0)
    have his1 := unary_eq' httag (const 1)
    have his2 := unary_eq' httag (const 2)
    have his3 := unary_eq' httag (const 3)
    have his4 := unary_eq' httag (const 4)
    have hisA3 := unary_eq' hatag (const 3)
    exact polyOfEq (his0.ite (const .tt) (his1.ite (const .ff) (his2.ite (const .not)
      (his3.ite (const .and) (his4.ite (const .or) (hisA3.ite helemTok hincTok))))))
      fun ⟨_, t, _⟩ => by
        cases t with
        | atom a => cases a <;> simp [Function.comp_def, translateCALToken]
        | _ => simp [Function.comp_def, translateCALToken]
  exact polyOfEq hmap fun I => (translateCALFormula_toRPN _ _ I.formula 0).symm

/-- **Polynomial-time computability of `calToGenPowerCard` (`main.tex:165-167`)**. -/
theorem computableInPolyTime_calToGenPowerCard :
    ComputableInPolyTime calToGenPowerCard encCAL encGenPowerCard := by
  have hn := computableInPolyTime_calNumArrays
  have hm := computableInPolyTime_calNumIndices
  have he := computableInPolyTime_calNumElems
  have hD := (length_list encCALArrDef).comp computableInPolyTime_calArrDefs
  have hnm : ComputableInPolyTime (fun I : CALInstance => I.numArrays + I.numIndices)
      encCAL encUnary := unary_add.comp (hn.prod hm)
  have h2D : ComputableInPolyTime (fun I : CALInstance => 2 * I.arrDefs.length)
      encCAL encUnary := polyOfEq (unary_add.comp (hD.prod hD)) fun _ => by
        dsimp only [Function.comp_def]; omega
  have hindSet : ComputableInPolyTime
      (fun I : CALInstance =>
        (List.range I.numIndices).map fun r => varEqConstQFLIA (I.numArrays + r) 1)
      encCAL (encList encQFLIA) :=
    mapWithInput (range.comp hm) ((computableInPolyTime_varEqConstQFLIA 1).comp
      (unary_add.comp ((hn.comp (fst _ _)).prod (snd _ _))))
  have hallSets := (listAppend encQFLIA).comp
    (((listAppend encQFLIA).comp (hindSet.prod computableInPolyTime_calDefSetInterps)).prod
      computableInPolyTime_calFormSetInterps)
  have hcardExprs : ComputableInPolyTime
      (fun I : CALInstance => (List.range I.numIndices).map SetExpr.var)
      encCAL (encList encSetExpr) :=
    mapWithInput (range.comp hm) (computableInPolyTime_setExprVar.comp (snd _ _))
  have hallIncs := (listAppend (encPair encSetExpr encSetExpr)).comp
    (computableInPolyTime_calDefInclusions.prod computableInPolyTime_calFormInclusions)
  have hba : ComputableInPolyTime (fun I : CALInstance =>
      QFLIAFormula.and
        (conjAtoms
          (((List.range I.numIndices).flatMap fun r =>
              [⟨unitCoeffs r 1, 1⟩, ⟨unitCoeffs r (-1), -1⟩]) ++
           ((List.range (2 * I.arrDefs.length)).map fun k =>
              ⟨unitCoeffs (I.numIndices + k) (-1), -1⟩)))
        (translateCALFormula (I.numIndices + 2 * I.arrDefs.length)
          (I.numIndices + 2 * I.arrDefs.length + I.formula.toRPN.length) I.formula 0))
      encCAL encQFLIA := by
    have hcardAtoms : ComputableInPolyTime (fun I : CALInstance =>
        (List.range I.numIndices).flatMap fun r =>
          [LinearIneq.mk (unitCoeffs r 1) 1, LinearIneq.mk (unitCoeffs r (-1)) (-1)])
        encCAL (encList encLinearIneq) := by
      refine flatMapWithInput (range.comp hm) ?_
      have h1 : ComputableInPolyTime (fun p : CALInstance × ℕ => LinearIneq.mk (unitCoeffs p.2 1) 1)
          (encPair encCAL encUnary) encLinearIneq :=
        (((computableInPolyTime_unitCoeffs 1).comp (snd _ _)).prod (const 1)).of_enc_eq fun _ => rfl
      have h2 : ComputableInPolyTime
          (fun p : CALInstance × ℕ => LinearIneq.mk (unitCoeffs p.2 (-1)) (-1))
          (encPair encCAL encUnary) encLinearIneq :=
        (((computableInPolyTime_unitCoeffs (-1)).comp (snd _ _)).prod (const (-1))).of_enc_eq
          fun _ => rfl
      let hl := (cons encLinearIneq).comp (h1.prod ((cons encLinearIneq).comp (h2.prod (const []))))
      exact polyOfEq hl fun _ => rfl
    have hdefAtoms : ComputableInPolyTime (fun I : CALInstance =>
        (List.range (2 * I.arrDefs.length)).map fun k =>
          LinearIneq.mk (unitCoeffs (I.numIndices + k) (-1)) (-1))
        encCAL (encList encLinearIneq) := by
      refine mapWithInput (range.comp h2D) ?_
      have hidx := unary_add.comp ((hm.comp (fst encCAL encUnary)).prod (snd _ _))
      exact (((computableInPolyTime_unitCoeffs (-1)).comp hidx).prod (const (-1))).of_enc_eq
        fun _ => rfl
    have hconjRPN : ComputableInPolyTime (fun I : CALInstance =>
        (conjAtoms
          (((List.range I.numIndices).flatMap fun r =>
              [⟨unitCoeffs r 1, 1⟩, ⟨unitCoeffs r (-1), -1⟩]) ++
           ((List.range (2 * I.arrDefs.length)).map fun k =>
              ⟨unitCoeffs (I.numIndices + k) (-1), -1⟩))).toRPN)
        encCAL (encList encQFLIAToken) := by
      have hall := (listAppend encLinearIneq).comp (hcardAtoms.prod hdefAtoms)
      have hrev := (listReverse encLinearIneq).comp hall
      have hflat : ComputableInPolyTime (fun l : List LinearIneq =>
          l.flatMap fun a => [QFLIAToken.atom a, QFLIAToken.and])
          (encList encLinearIneq) (encList encQFLIAToken) := by
        refine flatMapWithInput id' ?_
        have ha : ComputableInPolyTime (fun p : List LinearIneq × LinearIneq =>
            QFLIAToken.atom p.2) (encPair (encList encLinearIneq) encLinearIneq) encQFLIAToken :=
          ((const 5).prod (snd _ _)).of_enc_eq fun _ => rfl
        exact polyOfEq ((cons encQFLIAToken).comp (ha.prod (const [.and]))) fun _ => rfl
      exact polyOfEq ((cons encQFLIAToken).comp ((const QFLIAToken.tt).prod (hflat.comp hrev)))
        fun _ => (conjAtoms_toRPN _).symm
    have hfullRPN : ComputableInPolyTime (fun I : CALInstance =>
        (QFLIAFormula.and
          (conjAtoms
            (((List.range I.numIndices).flatMap fun r =>
                [⟨unitCoeffs r 1, 1⟩, ⟨unitCoeffs r (-1), -1⟩]) ++
             ((List.range (2 * I.arrDefs.length)).map fun k =>
                ⟨unitCoeffs (I.numIndices + k) (-1), -1⟩)))
          (translateCALFormula (I.numIndices + 2 * I.arrDefs.length)
            (I.numIndices + 2 * I.arrDefs.length + I.formula.toRPN.length) I.formula 0)).toRPN)
        encCAL (encList encQFLIAToken) :=
      polyOfEq ((listAppend encQFLIAToken).comp
        (((listAppend encQFLIAToken).comp (computableInPolyTime_calTransRPN.prod hconjRPN)).prod
          (const [QFLIAToken.and]))) fun I => by
        simp [List.append_assoc]
    exact hfullRPN.of_enc_eq fun _ => rfl
  have hmain : ComputableInPolyTime (fun I : CALInstance =>
      ({ numArrays := I.numArrays + I.numIndices
         numParams := I.numElems
         extraVars := 0
         setInterps := ((List.range I.numIndices).map fun r => varEqConstQFLIA (I.numArrays +
           r) 1) ++
           (I.arrDefs.flatMap (arrDefSetInterps I.numArrays I.numIndices)) ++
           (I.formula.toRPN.map (calTokenSetInterp I.numArrays I.numIndices))
         cardExprs := (List.range I.numIndices).map SetExpr.var
         inclusions := (I.arrDefs.zipIdx.flatMap (arrDefInclusions I.numIndices)) ++
           (I.formula.toRPN.zipIdx.map (calTokenInclusion (I.numIndices + 2 * I.arrDefs.length)))
         baFormula := QFLIAFormula.and
           (conjAtoms
             (((List.range I.numIndices).flatMap fun r =>
                 [⟨unitCoeffs r 1, 1⟩, ⟨unitCoeffs r (-1), -1⟩]) ++
              ((List.range (2 * I.arrDefs.length)).map fun k =>
                 ⟨unitCoeffs (I.numIndices + k) (-1), -1⟩)))
           (translateCALFormula (I.numIndices + 2 * I.arrDefs.length)
             (I.numIndices + 2 * I.arrDefs.length + I.formula.toRPN.length) I.formula 0) } :
        GenPowerCardInstance)) encCAL encGenPowerCard :=
    ((((hnm.prod he).prod ((const 0).prod hallSets)).prod
      ((hcardExprs.prod hallIncs).prod hba))).of_enc_eq fun _ => rfl
  exact polyOfEq ((bool_not.comp computableInPolyTime_wellFormed).ite (const unsatGenPowerCard)
    hmain) fun _ => rfl

/-- **Theorem (`main.tex:165-167`)**: Quantifier-free Combinatory Array Logic reduces in polynomial
time (preserving satisfiability) to the existential theory of the generalised power structure
`P((ℕ, LIA), ℕ)` with cardinalities (`GenPowerCardSat`). -/
theorem calToGenPowerCard_polyTime_reduction :
    PolyTimeReducible encCAL encGenPowerCard CALSat GenPowerCardSat :=
  ⟨calToGenPowerCard, computableInPolyTime_calToGenPowerCard, calToGenPowerCard_sat_iff⟩

/-- Corollary: satisfiability of quantifier-free Combinatory Array Logic over LIA is in `NP`. -/
theorem calQF_mem_NP : CALSat ∈ NP encCAL :=
  calToGenPowerCard_polyTime_reduction.mem_NP genPowerCard_mem_NP

/-- Non-degenerate intended-domain witness for `CALSat`: `a₀ = const(v₀)`,
`a₁ = write(a₀, p₀, v₁)`, `a₂[i] = a₁[i] + 1`, with `p₀ ≠ p₁`, `a₁[p₀] = v₁`, `a₂[p₁] = v₂`,
`a₀ ≠ a₁`, and `v₀ = 2, v₁ = 5, v₂ = 3`. -/
theorem calSat_nondegenerate_witness :
    ({ numArrays := 3
       numIndices := 2
       numElems := 3
       arrDefs :=
         [.constArr 0 0,
          .writeArr 1 0 0 1,
          .mapPointwise (.and (.atom ⟨[0, 1, -1], -1⟩) (.atom ⟨[0, -1, 1], 1⟩))]
       formula :=
         .and (.not (.atom (.idxEq 0 1)))
           (.and (.not (.atom (.arrEq 0 1)))
             (.and (.atom (.readEq 1 0 1))
               (.and (.atom (.readEq 2 1 2))
                 (.and (.atom (.elemIneq ⟨[1, 0, 0], 2⟩))
                   (.and (.atom (.elemIneq ⟨[-1, 0, 0], -2⟩))
                     (.and (.atom (.elemIneq ⟨[0, 1, 0], 5⟩))
                       (.and (.atom (.elemIneq ⟨[0, -1, 0], -5⟩))
                         (.and (.atom (.elemIneq ⟨[0, 0, 1], 3⟩))
                           (.atom (.elemIneq ⟨[0, 0, -1], -3⟩)))))))))) } :
      CALInstance) ∈ CALSat := by
  refine ⟨by decide,
    fun j i => match j.1 with
      | 0 => 2
      | 1 => if i = 0 then 5 else 2
      | _ => if i = 0 then 6 else 3,
    fun k => k.1,
    fun l => match l.1 with | 0 => 2 | 1 => 5 | _ => 3, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨by decide, by decide, fun _ => rfl⟩
    · exact ⟨by decide, by decide, by decide, by decide, fun i => by simp⟩
    · intro i
      dsimp only
      simp only [QFLIAFormula.holds_and, QFLIAFormula.holds_atom, LinearIneq.holds_iff_sum_le,
        Fin.sum_univ_add, Fin.sum_univ_three, appendFin_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Fin.val_natAdd, Fin.val_castAdd, List.getD_cons_zero,
        List.getD_cons_succ, List.getD_nil]
      split_ifs <;> omega
  · refine ⟨?_, ?_, ⟨by decide, by decide, by decide, by simp⟩,
      ⟨by decide, by decide, by decide, by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨_, _, h⟩; simp at h
    · rintro ⟨_, _, h⟩; have := h 0; simp at this
    all_goals
      dsimp only
      simp only [CALFormula.holds_atom, CALAtom.holds_elemIneq, LinearIneq.holds_iff_sum_le,
        Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        List.getD_cons_zero, List.getD_cons_succ]
      omega

end

end Papers.arxiv_2311_06582
