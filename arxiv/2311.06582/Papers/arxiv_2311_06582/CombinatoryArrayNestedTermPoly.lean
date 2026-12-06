module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06582.CombinatoryArrayNested
import Papers.arxiv_2311_06582.CombinatoryArrayPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Nested Combinatory Array Logic: Term Flattening Polynomial-Time Subroutines

Supporting polynomial-time computability and size bounds for well-formedness checking, QFLIA
combinator formulas, and reverse-Polish term flattening (`flattenTermStep`) used in
`CombinatoryArrayNestedPolyTime.lean`.
-/

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

namespace Papers.arxiv_2311_06582

public section

theorem nestedPolyOfEq {α β : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ a, f a = g a) :
    ComputableInPolyTime g encA encB :=
  hf.of_enc_eq fun a => congrArg encB (h a).symm

private lemma list_sum_take_le (l : List ℕ) (i : ℕ) : (l.take i).sum ≤ l.sum := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ k => simp [Nat.add_le_add_left (ih k)]

private lemma foldl_add_eq_sum (l : List ℕ) (acc : ℕ) : l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.sum_cons, ih]; omega

private theorem computableInPolyTime_sumListUnary :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hfold : ComputableInPolyTime (fun l : List ℕ => l.foldl (· + ·) 0)
      (encList encUnary) encUnary := by
    refine foldl' id' (const 0) unary_add (B := fun l => (encList encUnary l).length)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp) ?_
    intro l i _
    rw [encUnary_apply, List.length_replicate, foldl_add_eq_sum, Nat.zero_add]
    have hsum : l.sum = (l.map fun a => (encUnary a).length).sum := by
      congr 1; induction l with | nil => rfl | cons a t _ => simp [encUnary_apply]
    exact (list_sum_take_le l i).trans (hsum ▸ sum_length_le_length_encList encUnary l)
  exact nestedPolyOfEq hfold fun l => by simp [foldl_add_eq_sum]

theorem computableInPolyTime_unpackCALNested :
    ComputableInPolyTime (fun I : CALNestedInstance =>
        (((I.numArrays, I.numIndices), I.numElems), (I.mapDefs, I.formula.toRPN)))
      encCALNested (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encList encQFLIA) (encList encCALNestedToken))) :=
  of_eq fun I => by rw [encCALNested_apply]; simp only [encPair_apply, encCALNestedFormula_apply]

private theorem computableInPolyTime_unpackCALTermToken :
    ComputableInPolyTime (fun tok : CALTermToken =>
        (match tok with
         | .var _ => 0 | .const _ => 1 | .write _ _ => 2
         | .add => 3 | .sub => 4 | .smul _ => 5 | .ite _ => 6,
         match tok with
         | .var idx => ((idx, 0), QFLIAFormula.tt)
         | .const val => ((val, 0), QFLIAFormula.tt)
         | .write idx val => ((idx, val), QFLIAFormula.tt)
         | .add => ((0, 0), QFLIAFormula.tt)
         | .sub => ((0, 0), QFLIAFormula.tt)
         | .smul c => ((c, 0), QFLIAFormula.tt)
         | .ite cond => ((0, 0), cond)))
      encCALTermToken (encPair encUnary (encPair (encPair encUnary encUnary) encQFLIA)) :=
  of_eq fun t => by rw [encCALTermToken_apply]; cases t <;> rfl

theorem computableInPolyTime_unpackCALNestedAtom :
    ComputableInPolyTime (fun a : CALNestedAtom =>
        (match a with | .arrEq _ _ => 0 | .idxEq _ _ => 1 | .readEq _ _ _ => 2 | .elemIneq _ => 3,
         match a with
         | .arrEq t₁ t₂ => ((t₁.toRPN, t₂.toRPN), ((0, 0), LinearIneq.mk [] 0))
         | .idxEq p₁ p₂ => (([CALTermToken.var 0], [CALTermToken.var 0]),
             ((p₁, p₂), LinearIneq.mk [] 0))
         | .readEq t idx val =>
             ((t.toRPN, [CALTermToken.var 0]), ((idx, val), LinearIneq.mk [] 0))
         | .elemIneq ineq => (([CALTermToken.var 0], [CALTermToken.var 0]), ((0, 0), ineq))))
      encCALNestedAtom
      (encPair encUnary
        (encPair (encPair (encList encCALTermToken) (encList encCALTermToken))
          (encPair (encPair encUnary encUnary) encLinearIneq))) :=
  of_eq fun a => by rw [encCALNestedAtom_apply]; cases a <;> simp [encCALArrayTerm_apply]

theorem computableInPolyTime_unpackCALNestedToken :
    ComputableInPolyTime (fun t : CALNestedToken =>
        (match t with | .tt => 0 | .ff => 1 | .not => 2 | .and => 3 | .or => 4 | .atom _ => 5,
         match t with | .atom a => a | _ => .idxEq 0 0))
      encCALNestedToken (encPair encUnary encCALNestedAtom) :=
  of_eq fun t => by rw [encCALNestedToken_apply]; cases t <;> rfl

/-- Number of fresh auxiliary array indices allocated by a single `CALTermToken`. -/
@[expose] def calTermTokenDelta : CALTermToken → ℕ
  | .var _ => 0
  | _ => 1

theorem calTermTokenDelta_var (idx : ℕ) : calTermTokenDelta (.var idx) = 0 := rfl
theorem calTermTokenDelta_const (val : ℕ) : calTermTokenDelta (.const val) = 1 := rfl
theorem calTermTokenDelta_write (idx val : ℕ) : calTermTokenDelta (.write idx val) = 1 := rfl
theorem calTermTokenDelta_add : calTermTokenDelta .add = 1 := rfl
theorem calTermTokenDelta_sub : calTermTokenDelta .sub = 1 := rfl
theorem calTermTokenDelta_smul (c : ℕ) : calTermTokenDelta (.smul c) = 1 := rfl
theorem calTermTokenDelta_ite (cond : QFLIAFormula) : calTermTokenDelta (.ite cond) = 1 := rfl

lemma calArrayTerm_newCount_eq_rpn (t : CALArrayTerm) :
    t.newCount = (t.toRPN.map calTermTokenDelta).sum := by
  induction t with
  | var _ => simp [CALArrayTerm.newCount_var, calTermTokenDelta]
  | const _ => simp [CALArrayTerm.newCount_const, calTermTokenDelta]
  | write arr _ _ ih => simp [CALArrayTerm.newCount_write, calTermTokenDelta, ih]
  | smul _ t ih => simp [CALArrayTerm.newCount_smul, calTermTokenDelta, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [CALArrayTerm.newCount_add, calTermTokenDelta, ih₁, ih₂]; omega
  | sub t₁ t₂ ih₁ ih₂ => simp [CALArrayTerm.newCount_sub, calTermTokenDelta, ih₁, ih₂]; omega
  | ite _ t₁ t₂ ih₁ ih₂ => simp [CALArrayTerm.newCount_ite, calTermTokenDelta, ih₁, ih₂]; omega

private theorem computableInPolyTime_rpnNewCount :
    ComputableInPolyTime (fun toks : List CALTermToken => (toks.map calTermTokenDelta).sum)
      (encList encCALTermToken) encUnary := by
  have hmap : ComputableInPolyTime (fun toks : List CALTermToken => toks.map calTermTokenDelta)
      (encList encCALTermToken) (encList encUnary) := by
    refine mapWithInput (id' (encIn := encList encCALTermToken)) ?_
    have hup := computableInPolyTime_unpackCALTermToken.comp
      (snd (encList encCALTermToken) encCALTermToken)
    have his0 := unary_eq' ((fst _ _).comp hup) (const 0)
    exact nestedPolyOfEq (his0.ite (const 0) (const 1)) fun ⟨_, tok⟩ => by cases tok <;> rfl
  exact computableInPolyTime_sumListUnary.comp hmap

theorem computableInPolyTime_calNestedFormulaNewCount :
    ComputableInPolyTime (fun φ : CALNestedFormula => φ.newCount) encCALNestedFormula encUnary := by
  have hmap : ComputableInPolyTime (fun φ : CALNestedFormula => φ.toRPN.map CALNestedToken.newCount)
      encCALNestedFormula (encList encUnary) := by
    refine mapWithInput (of_eq (f := fun φ : CALNestedFormula => φ.toRPN)
      fun φ => (encCALNestedFormula_apply φ).symm) ?_
    have hup := computableInPolyTime_unpackCALNestedToken.comp
      (snd encCALNestedFormula encCALNestedToken)
    have httag := (fst _ _).comp hup
    have hupA := computableInPolyTime_unpackCALNestedAtom.comp ((snd _ _).comp hup)
    have hatag := (fst _ _).comp hupA
    have ht1 : ComputableInPolyTime (fun q : CALNestedFormula × CALNestedToken =>
        (match (match q.2 with | .atom a => a | _ => .idxEq 0 0) with
         | .arrEq t₁ _ => t₁.toRPN
         | .readEq t _ _ => t.toRPN
         | _ => [CALTermToken.var 0]))
        (encPair encCALNestedFormula encCALNestedToken) (encList encCALTermToken) :=
      ((fst _ _).comp ((fst _ _).comp ((snd _ _).comp hupA))).of_enc_eq fun ⟨_, tok⟩ => by
        cases tok with
        | atom a => cases a <;> rfl
        | _ => rfl
    have ht2 : ComputableInPolyTime (fun q : CALNestedFormula × CALNestedToken =>
        (match (match q.2 with | .atom a => a | _ => .idxEq 0 0) with
         | .arrEq _ t₂ => t₂.toRPN
         | _ => [CALTermToken.var 0]))
        (encPair encCALNestedFormula encCALNestedToken) (encList encCALTermToken) :=
      ((snd _ _).comp ((fst _ _).comp ((snd _ _).comp hupA))).of_enc_eq fun ⟨_, tok⟩ => by
        cases tok with
        | atom a => cases a <;> rfl
        | _ => rfl
    have hn1 := computableInPolyTime_rpnNewCount.comp ht1
    have hn2 := computableInPolyTime_rpnNewCount.comp ht2
    have hsum := unary_add.comp (hn2.prod hn1)
    have his5 := unary_eq' httag (const 5)
    have hisA0 := unary_eq' hatag (const 0)
    have hisA2 := unary_eq' hatag (const 2)
    exact nestedPolyOfEq (his5.ite (hisA0.ite hsum (hisA2.ite hn1 (const 0))) (const 0))
      fun ⟨_, tok⟩ => by
        cases tok with
        | atom a =>
          cases a with
          | arrEq t₁ t₂ =>
            rw [CALNestedToken.newCount_atom, CALNestedAtom.newCount_arrEq,
              calArrayTerm_newCount_eq_rpn, calArrayTerm_newCount_eq_rpn]
            rfl
          | readEq t idx val =>
            rw [CALNestedToken.newCount_atom, CALNestedAtom.newCount_readEq,
              calArrayTerm_newCount_eq_rpn]
            rfl
          | idxEq _ _ =>
            rw [CALNestedToken.newCount_atom, CALNestedAtom.newCount_idxEq]; rfl
          | elemIneq _ =>
            rw [CALNestedToken.newCount_atom, CALNestedAtom.newCount_elemIneq]; rfl
        | tt => rw [CALNestedToken.newCount_tt]; rfl
        | ff => rw [CALNestedToken.newCount_ff]; rfl
        | not => rw [CALNestedToken.newCount_not]; rfl
        | and => rw [CALNestedToken.newCount_and]; rfl
        | or => rw [CALNestedToken.newCount_or]; rfl
  exact nestedPolyOfEq (computableInPolyTime_sumListUnary.comp hmap) fun φ =>
    (calNestedFormula_newCount_eq_rpn φ).symm

theorem computableInPolyTime_nestedWellFormed :
    ComputableInPolyTime CALNestedInstance.wellFormed encCALNested encBool := by
  have hU := computableInPolyTime_unpackCALNested
  have hn : ComputableInPolyTime CALNestedInstance.numArrays encCALNested encUnary :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp hU))
  have hm : ComputableInPolyTime CALNestedInstance.numIndices encCALNested encUnary :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp hU))
  have he : ComputableInPolyTime CALNestedInstance.numElems encCALNested encUnary :=
    (snd _ _).comp ((fst _ _).comp hU)
  have hrpn : ComputableInPolyTime (fun I : CALNestedInstance => I.formula.toRPN)
      encCALNested (encList encCALNestedToken) :=
    (snd _ _).comp ((snd _ _).comp hU)
  let encParam := encPair (encPair encUnary encUnary) encUnary
  have htermWF : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ × List CALTermToken =>
      p.2.2.all (CALTermToken.wellFormed p.1.1 p.1.2 p.2.1))
      (encPair (encPair encUnary encUnary) (encPair encUnary (encList encCALTermToken)))
      encBool := by
    refine (allWith (encP := encParam) (encA := encCALTermToken)
      (test := fun q : ((ℕ × ℕ) × ℕ) × CALTermToken =>
        CALTermToken.wellFormed q.1.1.1 q.1.1.2 q.1.2 q.2)
      (par := fun p : (ℕ × ℕ) × ℕ × List CALTermToken => (p.1, p.2.1))
      (list := fun p => p.2.2) ?_ ?_ ?_).of_enc_eq fun _ => rfl
    · have hup := computableInPolyTime_unpackCALTermToken.comp
        (snd (encPair (encPair encUnary encUnary) encUnary) encCALTermToken)
      have htag := (fst _ _).comp hup
      have hp1 := (fst _ _).comp ((fst _ _).comp ((snd _ _).comp hup))
      have hp2 := (snd _ _).comp ((fst _ _).comp ((snd _ _).comp hup))
      have hn' := (fst _ _).comp ((fst _ _).comp (fst encParam encCALTermToken))
      have hm' := (snd _ _).comp ((fst _ _).comp (fst encParam encCALTermToken))
      have he' := (snd _ _).comp (fst encParam encCALTermToken)
      have his0 := unary_eq' htag (const 0)
      have his1 := unary_eq' htag (const 1)
      have his2 := unary_eq' htag (const 2)
      exact nestedPolyOfEq (his0.ite (unary_lt' hp1 hn')
        (his1.ite (unary_lt' hp1 he')
          (his2.ite (bool_and' (unary_lt' hp1 hm') (unary_lt' hp2 he')) (const true))))
        fun ⟨_, tok⟩ => by cases tok <;> rfl
    · exact ((fst _ _).prod ((fst _ _).comp (snd _ _)))
    · exact (snd _ _).comp (snd _ _)
  let fTokWF : CALNestedInstance → CALNestedToken → Bool :=
    fun I tok => tok.wellFormed I.numArrays I.numIndices I.numElems
  have htokWF : ComputableInPolyTime (fun p : CALNestedInstance × CALNestedToken => fTokWF p.1 p.2)
      (encPair encCALNested encCALNestedToken) encBool := by
    have hup := computableInPolyTime_unpackCALNestedToken.comp (snd encCALNested encCALNestedToken)
    have httag := (fst _ _).comp hup
    have hupA := computableInPolyTime_unpackCALNestedAtom.comp ((snd _ _).comp hup)
    have hatag := (fst _ _).comp hupA
    have hts := (fst _ _).comp ((snd _ _).comp hupA)
    have ht1 := (fst _ _).comp hts
    have ht2 := (snd _ _).comp hts
    have hidxp := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hupA))
    have hp1 := (fst _ _).comp hidxp
    have hp2 := (snd _ _).comp hidxp
    have hn' := hn.comp (fst encCALNested encCALNestedToken)
    have hm' := hm.comp (fst encCALNested encCALNestedToken)
    have he' := he.comp (fst encCALNested encCALNestedToken)
    have hw1 : ComputableInPolyTime (fun q : CALNestedInstance × CALNestedToken =>
        ((q.1.numArrays, q.1.numIndices), (q.1.numElems,
          (match (match q.2 with | .atom a => a | _ => .idxEq 0 0) with
           | .arrEq t₁ _ => t₁.toRPN | .readEq t _ _ => t.toRPN | _ => [CALTermToken.var 0]))))
        (encPair encCALNested encCALNestedToken)
        (encPair (encPair encUnary encUnary) (encPair encUnary (encList encCALTermToken))) :=
      (hn'.prod hm').prod (he'.prod (ht1.of_enc_eq fun ⟨_, tok⟩ => by
        cases tok with | atom a => cases a <;> rfl | _ => rfl))
    have hw2 : ComputableInPolyTime (fun q : CALNestedInstance × CALNestedToken =>
        ((q.1.numArrays, q.1.numIndices), (q.1.numElems,
          (match (match q.2 with | .atom a => a | _ => .idxEq 0 0) with
           | .arrEq _ t₂ => t₂.toRPN | _ => [CALTermToken.var 0]))))
        (encPair encCALNested encCALNestedToken)
        (encPair (encPair encUnary encUnary) (encPair encUnary (encList encCALTermToken))) :=
      (hn'.prod hm').prod (he'.prod (ht2.of_enc_eq fun ⟨_, tok⟩ => by
        cases tok with | atom a => cases a <;> rfl | _ => rfl))
    have hwf1 := htermWF.comp hw1
    have hwf2 := htermWF.comp hw2
    have his5 := unary_eq' httag (const 5)
    have hisA0 := unary_eq' hatag (const 0)
    have hisA1 := unary_eq' hatag (const 1)
    have hisA2 := unary_eq' hatag (const 2)
    have hcA0 := bool_and' hwf1 hwf2
    have hcA1 := bool_and' (unary_lt' hp1 hm') (unary_lt' hp2 hm')
    have hcA2 := bool_and' (bool_and' hwf1 (unary_lt' hp1 hm')) (unary_lt' hp2 he')
    exact nestedPolyOfEq (his5.ite (hisA0.ite hcA0 (hisA1.ite hcA1 (hisA2.ite hcA2 (const true))))
      (const true)) fun ⟨I, tok⟩ => by
      cases tok with
      | atom a =>
        cases a with
        | arrEq t₁ t₂ =>
          change (t₁.toRPN.all (CALTermToken.wellFormed I.numArrays I.numIndices I.numElems) &&
              t₂.toRPN.all (CALTermToken.wellFormed I.numArrays I.numIndices I.numElems)) =
            (t₁.wellFormed I.numArrays I.numIndices I.numElems &&
              t₂.wellFormed I.numArrays I.numIndices I.numElems)
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, calArrayTerm_wellFormed_iff_rpn]
        | idxEq p₁ p₂ => rfl
        | readEq t idx val =>
          change ((t.toRPN.all (CALTermToken.wellFormed I.numArrays I.numIndices I.numElems) &&
              decide (idx < I.numIndices)) && decide (val < I.numElems)) =
            ((t.wellFormed I.numArrays I.numIndices I.numElems &&
              decide (idx < I.numIndices)) && decide (val < I.numElems))
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, calArrayTerm_wellFormed_iff_rpn]
        | elemIneq _ => rfl
      | _ => rfl
  exact allWithInput (test := fTokWF) hrpn htokWF

private theorem computableInPolyTime_nestedThreeVarCoeffs (ci cj ck : ℤ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => nestedThreeVarCoeffs p.1.1 p.1.2 p.2 ci cj ck)
      (encPair (encPair encUnary encUnary) encUnary) (encList encIntBin) := by
  let encT := encPair (encPair encUnary encUnary) encUnary
  have hm12 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ =>
      if decide (p.1.1 ≤ p.1.2) then p.1.2 else p.1.1) encT encUnary :=
    (unary_le' ((fst _ _).comp (fst _ _)) ((snd _ _).comp (fst _ _))).ite
      ((snd _ _).comp (fst _ _)) ((fst _ _).comp (fst _ _))
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => max (max p.1.1 p.1.2) p.2 + 1)
      encT encUnary := by
    have hle : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ =>
        decide ((if decide (p.1.1 ≤ p.1.2) then p.1.2 else p.1.1) ≤ p.2)) encT encBool :=
      unary_le' hm12 (snd _ _)
    have hm3 := hle.ite (snd _ _) hm12
    exact nestedPolyOfEq (unary_add.comp (hm3.prod (const 1))) fun p => by
      dsimp only [Function.comp_def]
      split_ifs <;> simp_all <;> omega
  have hrng : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ =>
      List.range (max (max p.1.1 p.1.2) p.2 + 1)) encT (encList encUnary) := range.comp hm
  have hbody : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      (if q.2 == q.1.1.1 then ci else 0) + (if q.2 == q.1.1.2 then cj else 0) +
        (if q.2 == q.1.2 then ck else 0)) (encPair encT encUnary) encIntBin := by
    have heq1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 == q.1.1.1)
        (encPair encT encUnary) encBool :=
      nestedPolyOfEq (unary_eq' (snd _ _) ((fst _ _).comp ((fst _ _).comp (fst _ _)))) fun q => by
        by_cases h : q.2 = q.1.1.1 <;> simp [h]
    have heq2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 == q.1.1.2)
        (encPair encT encUnary) encBool :=
      nestedPolyOfEq (unary_eq' (snd _ _) ((snd _ _).comp ((fst _ _).comp (fst _ _)))) fun q => by
        by_cases h : q.2 = q.1.1.2 <;> simp [h]
    have heq3 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 == q.1.2)
        (encPair encT encUnary) encBool :=
      nestedPolyOfEq (unary_eq' (snd _ _) ((snd _ _).comp (fst _ _))) fun q => by
        by_cases h : q.2 = q.1.2 <;> simp [h]
    have hs1 := heq1.ite (const (encOut := encIntBin) ci) (const 0)
    have hs2 := heq2.ite (const (encOut := encIntBin) cj) (const 0)
    have hs3 := heq3.ite (const (encOut := encIntBin) ck) (const 0)
    exact intBin_add.comp ((intBin_add.comp (hs1.prod hs2)).prod hs3)
  exact mapWithInput hrng hbody

private theorem computableInPolyTime_qfliaToRPN :
    ComputableInPolyTime QFLIAFormula.toRPN encQFLIA (encList encQFLIAToken) :=
  of_eq fun φ => (encQFLIA_apply φ).symm

private theorem computableInPolyTime_mkLinearIneq :
    ComputableInPolyTime (fun p : List ℤ × ℤ => LinearIneq.mk p.1 p.2)
      (encPair (encList encIntBin) encIntBin) encLinearIneq :=
  of_eq fun p => (encLinearIneq_apply ⟨p.1, p.2⟩).symm

private theorem computableInPolyTime_qfliaAnd :
    ComputableInPolyTime (fun p : QFLIAFormula × QFLIAFormula => QFLIAFormula.and p.1 p.2)
      (encPair encQFLIA encQFLIA) encQFLIA := by
  let hr := (listAppend encQFLIAToken).comp (((listAppend encQFLIAToken).comp
    ((computableInPolyTime_qfliaToRPN.comp (snd encQFLIA encQFLIA)).prod
      (computableInPolyTime_qfliaToRPN.comp (fst encQFLIA encQFLIA)))).prod
    (const ([QFLIAToken.and])))
  exact (nestedPolyOfEq hr fun p => (QFLIAFormula.toRPN_and p.1 p.2).symm).of_enc_eq
    fun p => (encQFLIA_apply (.and p.1 p.2)).symm

private theorem computableInPolyTime_qfliaOr :
    ComputableInPolyTime (fun p : QFLIAFormula × QFLIAFormula => QFLIAFormula.or p.1 p.2)
      (encPair encQFLIA encQFLIA) encQFLIA := by
  let hr := (listAppend encQFLIAToken).comp (((listAppend encQFLIAToken).comp
    ((computableInPolyTime_qfliaToRPN.comp (snd encQFLIA encQFLIA)).prod
      (computableInPolyTime_qfliaToRPN.comp (fst encQFLIA encQFLIA)))).prod
    (const ([QFLIAToken.or])))
  exact (nestedPolyOfEq hr fun p => (QFLIAFormula.toRPN_or p.1 p.2).symm).of_enc_eq
    fun p => (encQFLIA_apply (.or p.1 p.2)).symm

private theorem computableInPolyTime_qfliaNot :
    ComputableInPolyTime QFLIAFormula.not encQFLIA encQFLIA := by
  let hr := (listAppend encQFLIAToken).comp
    (computableInPolyTime_qfliaToRPN.prod (const ([QFLIAToken.not])))
  exact (nestedPolyOfEq hr fun φ => (QFLIAFormula.toRPN_not φ).symm).of_enc_eq
    fun φ => (encQFLIA_apply (.not φ)).symm

private theorem computableInPolyTime_qfliaAtom :
    ComputableInPolyTime QFLIAFormula.atom encLinearIneq encQFLIA := by
  have ht : ComputableInPolyTime QFLIAToken.atom encLinearIneq encQFLIAToken :=
    ((const 5).prod id').of_enc_eq fun a => by rw [encQFLIAToken_apply, tokenToPair_atom]
  exact ((cons encQFLIAToken).comp (ht.prod (const []))).of_enc_eq fun a => by
    rw [encQFLIA_apply, QFLIAFormula.toRPN_atom]; dsimp only [Function.comp_def]

private theorem computableInPolyTime_nestedAddVarsEqQFLIA :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => nestedAddVarsEqQFLIA p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encQFLIA := by
  let ha1 := computableInPolyTime_qfliaAtom.comp (computableInPolyTime_mkLinearIneq.comp
    ((computableInPolyTime_nestedThreeVarCoeffs 1 1 (-1)).prod (const 0)))
  let ha2 := computableInPolyTime_qfliaAtom.comp (computableInPolyTime_mkLinearIneq.comp
    ((computableInPolyTime_nestedThreeVarCoeffs (-1) (-1) 1).prod (const 0)))
  exact nestedPolyOfEq (computableInPolyTime_qfliaAnd.comp (ha1.prod ha2)) fun _ => rfl

private theorem computableInPolyTime_nestedSubQFLIA :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => nestedSubQFLIA p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encQFLIA := by
  let encT := encPair (encPair encUnary encUnary) encUnary
  have hres : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encT encUnary :=
    (fst _ _).comp (fst _ _)
  have hr1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encT encUnary :=
    (snd _ _).comp (fst _ _)
  have hr2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encT encUnary := snd _ _
  let hc1 := computableInPolyTime_qfliaAtom.comp (computableInPolyTime_mkLinearIneq.comp
    (((computableInPolyTime_twoVarCoeffs 1 (-1)).comp (hr2.prod hr1)).prod (const 0)))
  let ha1 := computableInPolyTime_nestedAddVarsEqQFLIA.comp ((hres.prod hr2).prod hr1)
  let hb1 := computableInPolyTime_qfliaAnd.comp (hc1.prod ha1)
  let hc2 := computableInPolyTime_qfliaAtom.comp (computableInPolyTime_mkLinearIneq.comp
    (((computableInPolyTime_twoVarCoeffs 1 (-1)).comp (hr1.prod hr2)).prod (const (-1))))
  let ha2 := (computableInPolyTime_varEqConstQFLIA 0).comp hres
  let hb2 := computableInPolyTime_qfliaAnd.comp (hc2.prod ha2)
  exact nestedPolyOfEq (computableInPolyTime_qfliaOr.comp (hb1.prod hb2)) fun _ => rfl

private theorem computableInPolyTime_nestedSmulQFLIA :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => nestedSmulQFLIA p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encQFLIA := by
  let encT := encPair (encPair encUnary encUnary) encUnary
  have hres : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encT encUnary :=
    (fst _ _).comp (fst _ _)
  have hc : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encT encUnary :=
    (snd _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encT encUnary := snd _ _
  have hciZ : ComputableInPolyTime (fun n : ℕ => (n : ℤ)) encUnary encIntBin :=
    intBin_natCast_unary
  have hmciZ : ComputableInPolyTime (fun n : ℕ => -(n : ℤ)) encUnary encIntBin :=
    intBin_neg.comp hciZ
  have hmax : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => max p.2 p.1.1 + 1) encT encUnary := by
    have hle : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decide (p.2 ≤ p.1.1)) encT encBool :=
      unary_le' hr hres
    have hm := hle.ite hres hr
    exact nestedPolyOfEq (unary_add.comp (hm.prod (const 1))) fun p => by
      dsimp only [Function.comp_def]
      by_cases h : p.2 ≤ p.1.1 <;> simp [h]
      omega
  have buildCoeffs : ∀ (sgn : Bool), ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ =>
      twoVarCoeffs p.2 p.1.1 (if sgn then (p.1.2 : ℤ) else -(p.1.2 : ℤ)) (if sgn then -1 else 1))
      encT (encList encIntBin) := by
    intro sgn
    refine mapWithInput (range.comp hmax) ?_
    have heq1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 == q.1.2)
        (encPair encT encUnary) encBool :=
      nestedPolyOfEq (unary_eq' (snd _ _) (hr.comp (fst _ _))) fun q => by
        by_cases h : q.2 = q.1.2 <;> simp [h]
    have heq2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 == q.1.1.1)
        (encPair encT encUnary) encBool :=
      nestedPolyOfEq (unary_eq' (snd _ _) (hres.comp (fst _ _))) fun q => by
        by_cases h : q.2 = q.1.1.1 <;> simp [h]
    have hval1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        if sgn then (q.1.1.2 : ℤ) else -(q.1.1.2 : ℤ)) (encPair encT encUnary) encIntBin := by
      cases sgn
      · exact hmciZ.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
      · exact hciZ.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
    exact intBin_add.comp ((heq1.ite hval1 (const 0)).prod
      (heq2.ite (const (if sgn then (-1 : ℤ) else 1)) (const 0)))
  let ha1 := computableInPolyTime_qfliaAtom.comp
    (computableInPolyTime_mkLinearIneq.comp ((buildCoeffs true).prod (const 0)))
  let ha2 := computableInPolyTime_qfliaAtom.comp
    (computableInPolyTime_mkLinearIneq.comp ((buildCoeffs false).prod (const 0)))
  exact nestedPolyOfEq (computableInPolyTime_qfliaAnd.comp (ha1.prod ha2)) fun _ => rfl

private theorem computableInPolyTime_nestedIteQFLIA :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (QFLIAFormula × (ℕ × ℕ)) =>
        nestedIteQFLIA p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair encQFLIA (encPair encUnary encUnary))) encQFLIA := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encPair encQFLIA (encPair encUnary encUnary))
  have hnnt : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (QFLIAFormula × (ℕ × ℕ)) =>
      p.1.1) encP (encPair encUnary encUnary) := (fst _ _).comp (fst _ _)
  have hres : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (QFLIAFormula × (ℕ × ℕ)) =>
      p.1.2) encP encUnary := (snd _ _).comp (fst _ _)
  have hcond : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (QFLIAFormula × (ℕ × ℕ)) =>
      p.2.1) encP encQFLIA := (fst _ _).comp (snd _ _)
  have hr1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (QFLIAFormula × (ℕ × ℕ)) =>
      p.2.2.1) encP encUnary := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hr2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (QFLIAFormula × (ℕ × ℕ)) =>
      p.2.2.2) encP encUnary := (snd _ _).comp ((snd _ _).comp (snd _ _))
  let hsh := computableInPolyTime_shiftQFLIA.comp (hnnt.prod hcond)
  let heq1 := computableInPolyTime_eqVarsQFLIA.comp (hres.prod hr1)
  let heq2 := computableInPolyTime_eqVarsQFLIA.comp (hres.prod hr2)
  let hb1 := computableInPolyTime_qfliaAnd.comp (hsh.prod heq1)
  let hb2 := computableInPolyTime_qfliaAnd.comp
    ((computableInPolyTime_qfliaNot.comp hsh).prod heq2)
  exact nestedPolyOfEq (computableInPolyTime_qfliaOr.comp (hb1.prod hb2)) fun _ => rfl

/-- Canonical binary encoding of the RPN term-flattening state `(nextIdx, defsRev, resStack)`. -/
abbrev encTermState : (ℕ × List CALArrDef × List ℕ) ↪ List Bool :=
  encPair encUnary (encPair (encList encCALArrDef) (encList encUnary))

private theorem computableInPolyTime_flattenTermStep :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List ℕ)) × CALTermToken =>
        flattenTermStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encTermState) encCALTermToken)
      encTermState := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encTermState) encCALTermToken
  have hnnt : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List ℕ)) ×
      CALTermToken => p.1.1) encIn (encPair encUnary encUnary) := (fst _ _).comp (fst _ _)
  have hst : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List ℕ)) ×
      CALTermToken => p.1.2) encIn encTermState := (snd _ _).comp (fst _ _)
  have hnext : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List ℕ)) ×
      CALTermToken => p.1.2.1) encIn encUnary := (fst _ _).comp hst
  have hnext1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List ℕ)) ×
      CALTermToken => p.1.2.1 + 1) encIn encUnary := unary_add.comp (hnext.prod (const 1))
  have hdefs : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List ℕ)) ×
      CALTermToken => p.1.2.2.1) encIn (encList encCALArrDef) := (fst _ _).comp ((snd _ _).comp hst)
  have hstk : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List ℕ)) ×
      CALTermToken => p.1.2.2.2) encIn (encList encUnary) := (snd _ _).comp ((snd _ _).comp hst)
  have hr1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List ℕ)) ×
      CALTermToken => p.1.2.2.2.headD 0) encIn encUnary :=
    (headD (encA := encUnary) (encL := encList encUnary) 0).comp hstk
  have htail := (listTail encUnary).comp hstk
  have hr2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List ℕ)) ×
      CALTermToken => p.1.2.2.2.tail.headD 0) encIn encUnary :=
    (headD (encA := encUnary) (encL := encList encUnary) 0).comp htail
  have htail2 := (listTail encUnary).comp htail
  have hup := computableInPolyTime_unpackCALTermToken.comp
    (snd (encPair (encPair encUnary encUnary) encTermState) encCALTermToken)
  have htag := (fst _ _).comp hup
  have hf1 := (fst _ _).comp ((fst _ _).comp ((snd _ _).comp hup))
  have hf2 := (snd _ _).comp ((fst _ _).comp ((snd _ _).comp hup))
  have hcond := (snd _ _).comp ((snd _ _).comp hup)
  have mkConst : ComputableInPolyTime (fun p : ℕ × ℕ => CALArrDef.constArr p.1 p.2)
      (encPair encUnary encUnary) encCALArrDef :=
    ((const 0).prod (((id'.prod (const (0, 0))).prod (const QFLIAFormula.tt)))).of_enc_eq
      fun p => (encCALArrDef_apply (.constArr p.1 p.2)).symm
  have mkWrite : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      CALArrDef.writeArr p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encCALArrDef :=
    ((const 1).prod (id'.prod (const QFLIAFormula.tt))).of_enc_eq
      fun p => (encCALArrDef_apply (.writeArr p.1.1 p.1.2 p.2.1 p.2.2)).symm
  have mkMap : ComputableInPolyTime CALArrDef.mapPointwise encQFLIA encCALArrDef :=
    ((const 2).prod ((const ((0, 0), (0, 0))).prod id')).of_enc_eq
      fun spec => (encCALArrDef_apply (.mapPointwise spec)).symm
  have bVar := hnext.prod (hdefs.prod ((cons encUnary).comp (hf1.prod hstk)))
  have bConst := hnext1.prod (((cons encCALArrDef).comp
    ((mkConst.comp (hnext.prod hf1)).prod hdefs)).prod ((cons encUnary).comp (hnext.prod hstk)))
  have bWrite := hnext1.prod (((cons encCALArrDef).comp
    ((mkWrite.comp ((hnext.prod hr1).prod (hf1.prod hf2))).prod hdefs)).prod
    ((cons encUnary).comp (hnext.prod htail)))
  have bAdd := hnext1.prod (((cons encCALArrDef).comp
    ((mkMap.comp (computableInPolyTime_nestedAddVarsEqQFLIA.comp
      ((hr1.prod hr2).prod hnext))).prod hdefs)).prod ((cons encUnary).comp (hnext.prod htail2)))
  have bSub := hnext1.prod (((cons encCALArrDef).comp
    ((mkMap.comp (computableInPolyTime_nestedSubQFLIA.comp
      ((hnext.prod hr1).prod hr2))).prod hdefs)).prod ((cons encUnary).comp (hnext.prod htail2)))
  have bSmul := hnext1.prod (((cons encCALArrDef).comp
    ((mkMap.comp (computableInPolyTime_nestedSmulQFLIA.comp
      ((hnext.prod hf1).prod hr1))).prod hdefs)).prod ((cons encUnary).comp (hnext.prod htail)))
  have bIte := hnext1.prod (((cons encCALArrDef).comp
    ((mkMap.comp (computableInPolyTime_nestedIteQFLIA.comp
      (((hnnt.prod hnext).prod (hcond.prod (hr1.prod hr2)))))).prod hdefs)).prod
    ((cons encUnary).comp (hnext.prod htail2)))
  have his0 := unary_eq' htag (const 0)
  have his1 := unary_eq' htag (const 1)
  have his2 := unary_eq' htag (const 2)
  have his3 := unary_eq' htag (const 3)
  have his4 := unary_eq' htag (const 4)
  have his5 := unary_eq' htag (const 5)
  exact nestedPolyOfEq (his0.ite bVar (his1.ite bConst (his2.ite bWrite
    (his3.ite bAdd (his4.ite bSub (his5.ite bSmul bIte)))))) fun ⟨⟨⟨_, _⟩, _⟩, tok⟩ => by
    cases tok <;> rfl

private lemma length_encIntBin_le_natAbs_add_one (z : ℤ) :
    (encIntBin z).length ≤ z.natAbs + 1 := by
  rw [length_encIntBin]
  exact Nat.add_le_add_right (Nat.size_le_self z.natAbs) 1

lemma length_encList_le_const {α : Type} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (hB : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hB a List.mem_cons_self
    have ht := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    nlinarith

private lemma length_encQFLIA_atom_le (a : LinearIneq) :
    (encQFLIA (.atom a)).length ≤ 2 * (encLinearIneq a).length + 25 := by
  rw [encQFLIA_apply, QFLIAFormula.toRPN_atom, length_encList]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have h1 : (encQFLIAToken (.atom a)).length = 11 + (encLinearIneq a).length := by
    rw [encQFLIAToken_apply, tokenToPair_atom, length_encPair, encUnary_apply,
      List.length_replicate]; dsimp only
  omega

private lemma length_encCALArrDef_le (d : CALArrDef) (idxMax qLen : ℕ)
    (hconst : ∀ res val, d = .constArr res val → res ≤ idxMax ∧ val ≤ idxMax)
    (hwrite : ∀ res src idx val, d = .writeArr res src idx val →
      res ≤ idxMax ∧ src ≤ idxMax ∧ idx ≤ idxMax ∧ val ≤ idxMax)
    (hmap : ∀ spec, d = .mapPointwise spec → (encQFLIA spec).length ≤ qLen) :
    (encCALArrDef d).length ≤ 32 * idxMax + qLen + 60 := by
  have htt : (encQFLIA .tt).length ≤ 20 := by decide
  rw [encCALArrDef_apply]
  cases d with
  | constArr res val =>
    obtain ⟨hr, hv⟩ := hconst res val rfl
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  | writeArr res src idx val =>
    obtain ⟨hr, hs, hi, hv⟩ := hwrite res src idx val rfl
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  | mapPointwise spec =>
    have hq := hmap spec rfl
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega

lemma length_encCALTermToken_le_bounds (tok : CALTermToken) :
    (match tok with
     | .var idx => idx ≤ (encCALTermToken tok).length
     | .const val => val ≤ (encCALTermToken tok).length
     | .write idx val => idx ≤ (encCALTermToken tok).length ∧ val ≤ (encCALTermToken tok).length
     | .smul c => c ≤ (encCALTermToken tok).length
     | .ite cond => (encQFLIA cond).length ≤ (encCALTermToken tok).length
     | _ => True) := by
  cases tok with
  | var idx =>
    rw [encCALTermToken_apply]; simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  | const val =>
    rw [encCALTermToken_apply]; simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  | write idx val =>
    rw [encCALTermToken_apply]; simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  | smul c =>
    rw [encCALTermToken_apply]; simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  | ite cond =>
    rw [encCALTermToken_apply]; simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  | add | sub => trivial

private lemma length_encQFLIA_and_le (a b : QFLIAFormula) :
    (encQFLIA (.and a b)).length ≤ 2 * (encQFLIA a).length + 2 * (encQFLIA b).length + 35 := by
  rw [encQFLIA_apply, QFLIAFormula.toRPN_and, length_encList, List.map_append, List.map_append,
    List.sum_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have ha : (encList encQFLIAToken a.toRPN).length = (encQFLIA a).length :=
    congrArg List.length (encQFLIA_apply a).symm
  have hb : (encList encQFLIAToken b.toRPN).length = (encQFLIA b).length :=
    congrArg List.length (encQFLIA_apply b).symm
  rw [length_encList] at ha hb
  have hand : (encQFLIAToken .and).length ≤ 15 := by decide
  omega

private lemma length_encQFLIA_or_le (a b : QFLIAFormula) :
    (encQFLIA (.or a b)).length ≤ 2 * (encQFLIA a).length + 2 * (encQFLIA b).length + 35 := by
  rw [encQFLIA_apply, QFLIAFormula.toRPN_or, length_encList, List.map_append, List.map_append,
    List.sum_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have ha : (encList encQFLIAToken a.toRPN).length = (encQFLIA a).length :=
    congrArg List.length (encQFLIA_apply a).symm
  have hb : (encList encQFLIAToken b.toRPN).length = (encQFLIA b).length :=
    congrArg List.length (encQFLIA_apply b).symm
  rw [length_encList] at ha hb
  have hor : (encQFLIAToken .or).length ≤ 15 := by decide
  omega

private lemma length_encQFLIA_not_le (a : QFLIAFormula) :
    (encQFLIA (.not a)).length ≤ (encQFLIA a).length + 35 := by
  rw [encQFLIA_apply, QFLIAFormula.toRPN_not, length_encList, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have ha : (encList encQFLIAToken a.toRPN).length = (encQFLIA a).length :=
    congrArg List.length (encQFLIA_apply a).symm
  rw [length_encList] at ha
  have hnot : (encQFLIAToken .not).length ≤ 15 := by decide
  omega

private lemma length_encTwoVar_le {M : ℕ} (i j : ℕ) (ci cj rhs : ℤ)
    (hi : i ≤ M) (hj : j ≤ M) (hci : ci.natAbs ≤ M + 1) (hcj : cj.natAbs ≤ 1)
    (hr : rhs.natAbs ≤ 1) :
    (encLinearIneq ⟨twoVarCoeffs i j ci cj, rhs⟩).length ≤ 10 * (M + 2) ^ 2 + 30 := by
  rw [encLinearIneq_apply, length_encPair]
  dsimp only
  have hlenL : (twoVarCoeffs i j ci cj).length ≤ M + 1 := by
    rw [twoVarCoeffs_eq]; simp; omega
  have hmemL : ∀ z ∈ twoVarCoeffs i j ci cj, (encIntBin z).length ≤ M + 3 := by
    intro z hz
    rw [twoVarCoeffs_eq] at hz
    simp only [List.mem_map, List.mem_range] at hz
    rcases hz with ⟨_, _, rfl⟩
    refine (length_encIntBin_le_natAbs_add_one _).trans ?_
    split_ifs <;> omega
  have hl := (length_encList_le_const encIntBin _ (M + 3) hmemL).trans
    (Nat.mul_le_mul_right _ hlenL)
  have hrhs : (encIntBin rhs).length ≤ 2 :=
    (length_encIntBin_le_natAbs_add_one rhs).trans (by omega)
  nlinarith

private lemma length_encThreeVar_le {M : ℕ} (i j k : ℕ) (ci cj ck : ℤ)
    (hi : i ≤ M) (hj : j ≤ M) (hk : k ≤ M)
    (hci : ci.natAbs ≤ 1) (hcj : cj.natAbs ≤ 1) (hck : ck.natAbs ≤ 1) :
    (encLinearIneq ⟨nestedThreeVarCoeffs i j k ci cj ck, 0⟩).length ≤ 20 * (M + 2) + 20 := by
  rw [encLinearIneq_apply, length_encPair]
  dsimp only
  have hlenL : (nestedThreeVarCoeffs i j k ci cj ck).length ≤ M + 1 := by
    rw [nestedThreeVarCoeffs_eq]; simp; omega
  have hmemL : ∀ z ∈ nestedThreeVarCoeffs i j k ci cj ck, (encIntBin z).length ≤ 4 := by
    intro z hz
    rw [nestedThreeVarCoeffs_eq] at hz
    simp only [List.mem_map, List.mem_range] at hz
    rcases hz with ⟨idx, _, rfl⟩
    refine (length_encIntBin_le_natAbs_add_one _).trans ?_
    have hnat : ((if idx == i then ci else 0) + (if idx == j then cj else 0) +
        (if idx == k then ck else 0)).natAbs ≤ 3 := by split_ifs <;> omega
    omega
  have hl := (length_encList_le_const encIntBin _ 4 hmemL).trans (Nat.mul_le_mul_right _ hlenL)
  have h0 : (encIntBin 0).length ≤ 2 := by decide
  omega

private lemma length_encQFLIA_nestedAddVarsEq_le {M : ℕ} (i j k : ℕ)
    (hi : i ≤ M) (hj : j ≤ M) (hk : k ≤ M) :
    (encQFLIA (nestedAddVarsEqQFLIA i j k)).length ≤ 140 * (M + 2) + 220 := by
  have hb1 := length_encThreeVar_le i j k 1 1 (-1) hi hj hk (by omega) (by omega) (by omega)
  have hb2 := length_encThreeVar_le i j k (-1) (-1) 1 hi hj hk (by omega) (by omega) (by omega)
  rw [encQFLIA_apply, nestedAddVarsEqQFLIA_toRPN, length_encList]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hq1 : (encQFLIAToken (.atom ⟨nestedThreeVarCoeffs i j k (-1) (-1) 1, 0⟩)).length =
      11 + (encLinearIneq ⟨nestedThreeVarCoeffs i j k (-1) (-1) 1, 0⟩).length := by
    rw [encQFLIAToken_apply, tokenToPair_atom, length_encPair, encUnary_apply,
      List.length_replicate]; dsimp only
  have hq2 : (encQFLIAToken (.atom ⟨nestedThreeVarCoeffs i j k 1 1 (-1), 0⟩)).length =
      11 + (encLinearIneq ⟨nestedThreeVarCoeffs i j k 1 1 (-1), 0⟩).length := by
    rw [encQFLIAToken_apply, tokenToPair_atom, length_encPair, encUnary_apply,
      List.length_replicate]; dsimp only
  have hand : (encQFLIAToken .and).length ≤ 15 := by decide
  omega

private lemma length_encQFLIA_eqVars_le {M : ℕ} (i j : ℕ) (hi : i ≤ M) (hj : j ≤ M) :
    (encQFLIA (eqVarsQFLIA i j)).length ≤ 40 * (M + 2) ^ 2 + 210 := by
  have h1 := length_encTwoVar_le i j 1 (-1) 0 hi hj (by omega) (by omega) (by omega)
  have h2 := length_encTwoVar_le i j (-1) 1 0 hi hj (by omega) (by omega) (by omega)
  rw [encQFLIA_apply, eqVarsQFLIA_toRPN, length_encList]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hq1 : (encQFLIAToken (.atom ⟨twoVarCoeffs i j (-1) 1, 0⟩)).length =
      11 + (encLinearIneq ⟨twoVarCoeffs i j (-1) 1, 0⟩).length := by
    rw [encQFLIAToken_apply, tokenToPair_atom, length_encPair, encUnary_apply,
      List.length_replicate]; dsimp only
  have hq2 : (encQFLIAToken (.atom ⟨twoVarCoeffs i j 1 (-1), 0⟩)).length =
      11 + (encLinearIneq ⟨twoVarCoeffs i j 1 (-1), 0⟩).length := by
    rw [encQFLIAToken_apply, tokenToPair_atom, length_encPair, encUnary_apply,
      List.length_replicate]; dsimp only
  have hand : (encQFLIAToken .and).length ≤ 15 := by decide
  omega

private lemma length_encQFLIA_varEqConst0_le {M : ℕ} (i : ℕ) (hi : i ≤ M) :
    (encQFLIA (varEqConstQFLIA i 0)).length ≤ 40 * (M + 2) + 120 := by
  rw [encQFLIA_apply, varEqConstQFLIA_toRPN, length_encList]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hu : ∀ c : ℤ, c.natAbs ≤ 1 →
      (encQFLIAToken (.atom ⟨unitCoeffs i c, 0⟩)).length ≤ 10 * (M + 2) + 20 := by
    intro c hc
    rw [encQFLIAToken_apply, tokenToPair_atom, length_encPair, encUnary_apply,
      List.length_replicate, encLinearIneq_apply, length_encPair]
    dsimp only
    have hlu : (unitCoeffs i c).length ≤ M + 1 := by rw [unitCoeffs_eq]; simp; omega
    have hmu : ∀ z ∈ unitCoeffs i c, (encIntBin z).length ≤ 2 := by
      intro z hz
      rw [unitCoeffs_eq] at hz
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hz
      rcases hz with ⟨_, rfl⟩ | rfl
      · decide
      · refine (length_encIntBin_le_natAbs_add_one _).trans ?_; omega
    have hl := (length_encList_le_const encIntBin _ 2 hmu).trans (Nat.mul_le_mul_right _ hlu)
    have h0 : (encIntBin 0).length ≤ 2 := by decide
    omega
  have h1u := hu (-1) (by omega)
  have h2u := hu 1 (by omega)
  have hand : (encQFLIAToken .and).length ≤ 15 := by decide
  simp only [neg_zero]
  omega

private lemma length_encQFLIA_nestedSmul_le {M : ℕ} (res c r : ℕ)
    (hres : res ≤ M) (hc : c ≤ M) (hr : r ≤ M) :
    (encQFLIA (nestedSmulQFLIA res c r)).length ≤ 160 * (M + 2) ^ 2 + 400 := by
  have ha1 := length_encTwoVar_le r res (c : ℤ) (-1) 0 hr hres (by simp; omega) (by omega)
    (by omega)
  have ha2 := length_encTwoVar_le r res (-(c : ℤ)) 1 0 hr hres (by simp; omega) (by omega)
    (by omega)
  rw [nestedSmulQFLIA_eq]
  have hq1 := length_encQFLIA_atom_le ⟨twoVarCoeffs r res (c : ℤ) (-1), 0⟩
  have hq2 := length_encQFLIA_atom_le ⟨twoVarCoeffs r res (-(c : ℤ)) 1, 0⟩
  have hAnd := length_encQFLIA_and_le
    (.atom ⟨twoVarCoeffs r res (c : ℤ) (-1), 0⟩)
    (.atom ⟨twoVarCoeffs r res (-(c : ℤ)) 1, 0⟩)
  omega

private lemma length_encQFLIA_nestedSub_le {M : ℕ} (res r₁ r₂ : ℕ)
    (hres : res ≤ M) (hr₁ : r₁ ≤ M) (hr₂ : r₂ ≤ M) :
    (encQFLIA (nestedSubQFLIA res r₁ r₂)).length ≤ 900 * (M + 2) ^ 2 + 2300 := by
  rw [nestedSubQFLIA_eq]
  have h1 := length_encTwoVar_le r₂ r₁ 1 (-1) 0 hr₂ hr₁ (by omega) (by omega) (by omega)
  have h2 := length_encTwoVar_le r₁ r₂ 1 (-1) (-1) hr₁ hr₂ (by omega) (by omega) (by omega)
  have ha1 := length_encQFLIA_atom_le ⟨twoVarCoeffs r₂ r₁ 1 (-1), 0⟩
  have ha2 := length_encQFLIA_nestedAddVarsEq_le res r₂ r₁ hres hr₂ hr₁
  have ha3 := length_encQFLIA_atom_le ⟨twoVarCoeffs r₁ r₂ 1 (-1), -1⟩
  have hvc := length_encQFLIA_varEqConst0_le res hres
  have hAnd1 := length_encQFLIA_and_le
    (.atom ⟨twoVarCoeffs r₂ r₁ 1 (-1), 0⟩) (nestedAddVarsEqQFLIA res r₂ r₁)
  have hAnd2 := length_encQFLIA_and_le
    (.atom ⟨twoVarCoeffs r₁ r₂ 1 (-1), -1⟩) (varEqConstQFLIA res 0)
  have ho := length_encQFLIA_or_le
    (.and (.atom ⟨twoVarCoeffs r₂ r₁ 1 (-1), 0⟩) (nestedAddVarsEqQFLIA res r₂ r₁))
    (.and (.atom ⟨twoVarCoeffs r₁ r₂ 1 (-1), -1⟩) (varEqConstQFLIA res 0))
  have hM : M + 2 ≤ (M + 2) ^ 2 := Nat.le_self_pow (by decide) _
  omega

private lemma length_encQFLIA_nestedIte_le {M shiftBound : ℕ}
    (n newTotal res r₁ r₂ : ℕ) (cond : QFLIAFormula)
    (hres : res ≤ M) (hr₁ : r₁ ≤ M) (hr₂ : r₂ ≤ M)
    (hsh : (encQFLIA (shiftQFLIA n newTotal cond)).length ≤ shiftBound) :
    (encQFLIA (nestedIteQFLIA n newTotal res cond r₁ r₂)).length ≤
      350 * (M + 2) ^ 2 + 8 * shiftBound + 2000 := by
  rw [nestedIteQFLIA_eq]
  have he1 := length_encQFLIA_eqVars_le res r₁ hres hr₁
  have he2 := length_encQFLIA_eqVars_le res r₂ hres hr₂
  have hNot := length_encQFLIA_not_le (shiftQFLIA n newTotal cond)
  have hAnd1 := length_encQFLIA_and_le (shiftQFLIA n newTotal cond) (eqVarsQFLIA res r₁)
  have hAnd2 := length_encQFLIA_and_le (.not (shiftQFLIA n newTotal cond)) (eqVarsQFLIA res r₂)
  have ho := length_encQFLIA_or_le
    (.and (shiftQFLIA n newTotal cond) (eqVarsQFLIA res r₁))
    (.and (.not (shiftQFLIA n newTotal cond)) (eqVarsQFLIA res r₂))
  omega

lemma flattenTermStep_bounds (n newTotal base : ℕ) (toks : List CALTermToken)
    (shiftBound : ℕ)
    (hshift : ∀ cond, (.ite cond : CALTermToken) ∈ toks →
      (encQFLIA (shiftQFLIA n newTotal cond)).length ≤ shiftBound)
    (p : List CALTermToken) (hp : ∀ t ∈ p, t ∈ toks) :
    let st := p.foldl (flattenTermStep n newTotal) (base, [], [])
    let Ltoks := (encList encCALTermToken toks).length
    let M := base + p.length + Ltoks
    st.1 ≤ base + p.length ∧
    st.2.1.length ≤ p.length ∧
    st.2.2.length ≤ p.length ∧
    (∀ k ∈ st.2.2, k ≤ M) ∧
    (∀ d ∈ st.2.1, (encCALArrDef d).length ≤
      1000 * (M + 2) ^ 2 + 10 * shiftBound + 2500) := by
  induction p using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero, List.not_mem_nil, false_implies,
      forall_const, le_refl, true_and]
    exact fun _ => trivial
  | append_singleton pref tok ih =>
    have hpref : ∀ t ∈ pref, t ∈ toks := fun t ht => hp t (by simp [ht])
    obtain ⟨hn, hdlen, hslen, hstk, hdefs⟩ := ih hpref
    have htokMem : tok ∈ toks := hp tok (by simp)
    have htokLen : (encCALTermToken tok).length ≤ (encList encCALTermToken toks).length :=
      length_le_encList_of_mem encCALTermToken htokMem
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    set st := pref.foldl (flattenTermStep n newTotal) (base, [], [])
    set Ltoks := (encList encCALTermToken toks).length
    set Mpref := base + pref.length + Ltoks
    set M := base + (pref.length + 1) + Ltoks
    have hM : Mpref ≤ M := by omega
    have hst1 : st.1 ≤ M := by omega
    have hr1 : st.2.2.headD 0 ≤ M := by
      cases h : st.2.2 with
      | nil => simp
      | cons a t => exact le_trans (hstk a (by simp [h])) hM
    have hr2 : st.2.2.tail.headD 0 ≤ M := by
      cases h : st.2.2 with
      | nil => simp
      | cons _ t =>
        cases ht : t with
        | nil => simp
        | cons b _ => exact le_trans (hstk b (by simp [h, ht])) hM
    have hdefMono : ∀ d ∈ st.2.1, (encCALArrDef d).length ≤
        1000 * (M + 2) ^ 2 + 10 * shiftBound + 2500 := fun d hd => by
      have h0 := hdefs d hd
      have hsq : (Mpref + 2) ^ 2 ≤ (M + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    have hstkMono : ∀ k ∈ st.2.2, k ≤ M := fun k hk => le_trans (hstk k hk) hM
    have hstkTailMono : ∀ k ∈ st.2.2.tail, k ≤ M :=
      fun k hk => hstkMono k (List.mem_of_mem_tail hk)
    have hstkTail2Mono : ∀ k ∈ st.2.2.tail.tail, k ≤ M :=
      fun k hk => hstkTailMono k (List.mem_of_mem_tail hk)
    cases tok with
    | var idx =>
      have hidx : idx ≤ Ltoks := le_trans (length_encCALTermToken_le_bounds (.var idx)) htokLen
      refine ⟨by rw [flattenTermStep_var]; omega,
        by simp only [flattenTermStep_var]; omega,
        by simp only [flattenTermStep_var, List.length_cons]; omega, ?_, ?_⟩
      · intro k hk
        rw [flattenTermStep_var] at hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · omega
        · exact hstkMono k hk
      · rw [flattenTermStep_var]; exact hdefMono
    | const val =>
      have hval : val ≤ Ltoks := le_trans (length_encCALTermToken_le_bounds (.const val)) htokLen
      refine ⟨by rw [flattenTermStep_const]; omega,
        by simp only [flattenTermStep_const, List.length_cons]; omega,
        by simp only [flattenTermStep_const, List.length_cons]; omega, ?_, ?_⟩
      · intro k hk
        rw [flattenTermStep_const] at hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · omega
        · exact hstkMono k hk
      · intro d hd
        rw [flattenTermStep_const] at hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · refine (length_encCALArrDef_le _ M 0 (fun _ _ h => by
              cases h; exact ⟨hst1, by omega⟩) (fun _ _ _ _ h => by cases h)
              (fun _ h => by cases h)).trans ?_
          nlinarith
        · exact hdefMono d hd
    | write idx val =>
      have hb := length_encCALTermToken_le_bounds (.write idx val)
      refine ⟨by rw [flattenTermStep_write]; omega,
        by simp only [flattenTermStep_write, List.length_cons]; omega,
        by simp only [flattenTermStep_write, List.length_cons, List.length_tail]; omega, ?_, ?_⟩
      · intro k hk
        rw [flattenTermStep_write] at hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · omega
        · exact hstkTailMono k hk
      · intro d hd
        rw [flattenTermStep_write] at hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · refine (length_encCALArrDef_le _ M 0 (fun _ _ h => by cases h)
              (fun _ _ _ _ h => by cases h; exact ⟨hst1, hr1, by omega, by omega⟩)
              (fun _ h => by cases h)).trans ?_
          nlinarith
        · exact hdefMono d hd
    | smul c =>
      have hc : c ≤ Ltoks := le_trans (length_encCALTermToken_le_bounds (.smul c)) htokLen
      refine ⟨by rw [flattenTermStep_smul]; omega,
        by simp only [flattenTermStep_smul, List.length_cons]; omega,
        by simp only [flattenTermStep_smul, List.length_cons, List.length_tail]; omega, ?_, ?_⟩
      · intro k hk
        rw [flattenTermStep_smul] at hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · omega
        · exact hstkTailMono k hk
      · intro d hd
        rw [flattenTermStep_smul] at hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · refine (length_encCALArrDef_le _ M (160 * (M + 2) ^ 2 + 400)
              (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) ?_).trans ?_
          · intro spec hspec; cases hspec
            exact length_encQFLIA_nestedSmul_le st.1 c (st.2.2.headD 0) hst1 (by omega) hr1
          · have hM2 : M ≤ (M + 2) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by decide) _)
            omega
        · exact hdefMono d hd
    | add =>
      refine ⟨by rw [flattenTermStep_add]; omega,
        by simp only [flattenTermStep_add, List.length_cons]; omega,
        by simp only [flattenTermStep_add, List.length_cons, List.length_tail]; omega, ?_, ?_⟩
      · intro k hk
        rw [flattenTermStep_add] at hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · omega
        · exact hstkTail2Mono k hk
      · intro d hd
        rw [flattenTermStep_add] at hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · refine (length_encCALArrDef_le _ M (140 * (M + 2) + 220)
              (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) ?_).trans ?_
          · intro spec hspec; cases hspec
            exact length_encQFLIA_nestedAddVarsEq_le (st.2.2.headD 0) (st.2.2.tail.headD 0) st.1
              hr1 hr2 hst1
          · have hM2 : M + 2 ≤ (M + 2) ^ 2 := Nat.le_self_pow (by decide) _
            omega
        · exact hdefMono d hd
    | sub =>
      refine ⟨by rw [flattenTermStep_sub]; omega,
        by simp only [flattenTermStep_sub, List.length_cons]; omega,
        by simp only [flattenTermStep_sub, List.length_cons, List.length_tail]; omega, ?_, ?_⟩
      · intro k hk
        rw [flattenTermStep_sub] at hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · omega
        · exact hstkTail2Mono k hk
      · intro d hd
        rw [flattenTermStep_sub] at hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · refine (length_encCALArrDef_le _ M (900 * (M + 2) ^ 2 + 2300)
              (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) ?_).trans ?_
          · intro spec hspec; cases hspec
            exact length_encQFLIA_nestedSub_le st.1 (st.2.2.headD 0) (st.2.2.tail.headD 0)
              hst1 hr1 hr2
          · have hM2 : M ≤ (M + 2) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by decide) _)
            omega
        · exact hdefMono d hd
    | ite cond =>
      have hsh : (encQFLIA (shiftQFLIA n newTotal cond)).length ≤ shiftBound :=
        hshift cond htokMem
      refine ⟨by rw [flattenTermStep_ite]; omega,
        by simp only [flattenTermStep_ite, List.length_cons]; omega,
        by simp only [flattenTermStep_ite, List.length_cons, List.length_tail]; omega, ?_, ?_⟩
      · intro k hk
        rw [flattenTermStep_ite] at hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · omega
        · exact hstkTail2Mono k hk
      · intro d hd
        rw [flattenTermStep_ite] at hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · refine (length_encCALArrDef_le _ M (350 * (M + 2) ^ 2 + 8 * shiftBound + 2000)
              (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) ?_).trans ?_
          · intro spec hspec; cases hspec
            exact length_encQFLIA_nestedIte_le n newTotal st.1
              (st.2.2.headD 0) (st.2.2.tail.headD 0) cond hst1 hr1 hr2 hsh
          · have hM2 : M ≤ (M + 2) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by decide) _)
            omega
        · exact hdefMono d hd

theorem computableInPolyTime_flattenTermFold :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List CALTermToken =>
        p.2.foldl (flattenTermStep p.1.1.1 p.1.1.2) (p.1.2, [], []))
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList encCALTermToken))
      encTermState := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary) (encList encCALTermToken)
  obtain ⟨C₀, d₀, hC₀⟩ := (computableInPolyTime_shiftQFLIA.polyBounded_length).exists_le
  have hshiftBound : ∀ (n newTotal : ℕ) (toks : List CALTermToken) (cond : QFLIAFormula),
      (.ite cond : CALTermToken) ∈ toks →
      (encQFLIA (shiftQFLIA n newTotal cond)).length ≤
        C₀ * (2 * (2 * n + 1 + newTotal) + 1 + (encList encCALTermToken toks).length + 1) ^
          d₀ := by
    intro n newTotal toks cond hmem
    have hmemLen : (encQFLIA cond).length ≤ (encList encCALTermToken toks).length :=
      le_trans (length_encCALTermToken_le_bounds (.ite cond))
        (length_le_encList_of_mem encCALTermToken hmem)
    have hpairLen : (encPair (encPair encUnary encUnary) encQFLIA ((n, newTotal), cond)).length ≤
        2 * (2 * n + 1 + newTotal) + 1 + (encList encCALTermToken toks).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    exact (hC₀ ((n, newTotal), cond)).trans (Nat.mul_le_mul_left C₀
      (Nat.pow_le_pow_left (by omega) d₀))
  refine foldlWith (par := fun p : ((ℕ × ℕ) × ℕ) × List CALTermToken => p.1.1)
    (list := fun p => p.2) (init := fun p => (p.1.2, [], []))
    (step := fun par st tok => flattenTermStep par.1 par.2 st tok)
    ((fst _ _).comp (fst _ _)) (snd _ _)
    (((snd _ _).comp (fst _ _)).prod (const ([], [])))
    computableInPolyTime_flattenTermStep
    (B := fun x =>
      let L := (encIn x).length + 1
      let shB := C₀ * (4 * L + 6) ^ d₀
      10 * L + 2 * (L * (2 * (1000 * (4 * L + 2) ^ 2 + 10 * shB + 2500) + 1)) +
        L * (2 * (4 * L) + 1) + 20)
    ?_ ?_
  · let Lf : (((ℕ × ℕ) × ℕ) × List CALTermToken) → ℕ := fun x => (encIn x).length + 1
    have hL : PolyBounded (fun x => (encIn x).length) Lf :=
      PolyBounded.self.add (PolyBounded.const 1)
    have hsh : PolyBounded (fun x => (encIn x).length) (fun x => C₀ * (4 * Lf x + 6) ^ d₀) :=
      (PolyBounded.const C₀).mul (((PolyBounded.const 4).mul hL).add (.const 6) |>.pow d₀)
    have hsq : PolyBounded (fun x => (encIn x).length)
        (fun x => 1000 * (4 * Lf x + 2) ^ 2 + 10 * (C₀ * (4 * Lf x + 6) ^ d₀) + 2500) :=
      ((PolyBounded.const 1000).mul
        (((PolyBounded.const 4).mul hL).add (.const 2) |>.pow 2)).add
        ((PolyBounded.const 10).mul hsh) |>.add (.const 2500)
    have h1 := ((PolyBounded.const 10).mul hL).add
      ((PolyBounded.const 2).mul (hL.mul (((PolyBounded.const 2).mul hsq).add (.const 1))))
    have h2 := h1.add (hL.mul
      (((PolyBounded.const 2).mul ((PolyBounded.const 4).mul hL)).add (.const 1)))
    exact h2.add (.const 20)
  · intro x i hi
    have htakeSub : ∀ t ∈ x.2.take i, t ∈ x.2 := fun t ht => List.mem_of_mem_take ht
    have hEncIn : (encIn x).length = 8 * x.1.1.1 + 4 * x.1.1.2 + 2 * x.1.2 +
        (encList encCALTermToken x.2).length + 7 := by
      change (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encList encCALTermToken) x).length = _
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega
    have hlenT : x.2.length ≤ (encList encCALTermToken x.2).length :=
      length_le_length_encList encCALTermToken x.2
    have htk : (x.2.take i).length ≤ (encIn x).length := by
      rw [List.length_take]
      exact le_trans (Nat.min_le_right _ _) (le_trans hlenT (by omega))
    let shB := C₀ * (4 * ((encIn x).length + 1) + 6) ^ d₀
    have hsb := flattenTermStep_bounds x.1.1.1 x.1.1.2 x.1.2 x.2 shB
      (fun cond hc => (hshiftBound x.1.1.1 x.1.1.2 x.2 cond hc).trans
        (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (by omega) d₀)))
      (x.2.take i) htakeSub
    set st := (x.2.take i).foldl (flattenTermStep x.1.1.1 x.1.1.2) (x.1.2, [], [])
    have hM : x.1.2 + (x.2.take i).length + (encList encCALTermToken x.2).length ≤
        4 * ((encIn x).length + 1) := by omega
    have hst1 : (encUnary st.1).length ≤ 2 * ((encIn x).length + 1) := by
      simp only [encUnary_apply, List.length_replicate]; omega
    let dB := 1000 * (4 * ((encIn x).length + 1) + 2) ^ 2 + 10 * shB + 2500
    have hdefs : (encList encCALArrDef st.2.1).length ≤
        ((encIn x).length + 1) * (2 * dB + 1) := by
      refine (length_encList_le_const encCALArrDef st.2.1 dB fun d hd => ?_).trans
        (Nat.mul_le_mul_right _ (by omega))
      exact (hsb.2.2.2.2 d hd).trans (by
        have hpow : (x.1.2 + (x.2.take i).length + (encList encCALTermToken x.2).length + 2) ^ 2 ≤
            (4 * ((encIn x).length + 1) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        dsimp only [dB]
        nlinarith)
    have hstk : (encList encUnary st.2.2).length ≤
        ((encIn x).length + 1) * (2 * (4 * ((encIn x).length + 1)) + 1) := by
      refine (length_encList_le_const encUnary st.2.2 (4 * ((encIn x).length + 1))
          fun k hk => ?_).trans (Nat.mul_le_mul_right _ (by omega))
      simp only [encUnary_apply, List.length_replicate]
      exact (hsb.2.2.2.1 k hk).trans hM
    dsimp only [encTermState]
    simp only [length_encPair]
    dsimp only [dB, shB] at hdefs ⊢
    omega

end

end Papers.arxiv_2311_06582
