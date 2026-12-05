module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.Encodings
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Polynomial-Time Formula Transformations

This module extends `Encodings.lean` with `ComputableInPolyTime` certificates for the key
structural transformations on `BoolFormula`:

* `computableInPolyTime_boolFormula_atoms`: extracting the atom list in preorder.
* `computableInPolyTime_boolFormula_conjList` and `disjList`: building conjunctions and
  disjunctions of lists of formulas in polynomial time.
* `computableInPolyTime_boolFormula_toNNF`: pushing negations to atoms in polynomial time.
* `computableInPolyTime_boolFormula_mapAtomsIdx`: indexed atom replacement in polynomial time.
-/

public section

namespace Papers.arxiv_2311_04031

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### `atoms`, `conjList`, and `disjList` in Polynomial Time -/

private theorem atoms_eq_flatMap_tokens {α : Type} (φ : BoolFormula α) :
    φ.atoms = φ.tokens.flatMap (Sum.elim (fun a => [a]) (fun _ => [])) := by
  induction φ with
  | atom a => rfl
  | tt => rfl
  | ff => rfl
  | not φ ih => simp [ih]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Extracting `BoolFormula.atoms` is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_atoms {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (BoolFormula.atoms (α := α)) (encBoolFormula e) (encList e) := by
  have heq : (BoolFormula.atoms (α := α)) =
      fun φ => φ.tokens.flatMap (Sum.elim (fun a => [a]) (fun _ => [])) := by
    funext φ; exact atoms_eq_flatMap_tokens φ
  rw [heq]
  have hsingle : ComputableInPolyTime (fun a : α => [a]) e (encList e) :=
    (ComputableInPolyTime.cons e).comp'
      (ComputableInPolyTime.prod ComputableInPolyTime.id' (ComputableInPolyTime.const []))
  have helim : ComputableInPolyTime (Sum.elim (fun a : α => [a]) (fun _ : Fin 5 => []))
      (encBoolTok e) (encList e) :=
    ComputableInPolyTime.sumElim hsingle (ComputableInPolyTime.const [])
  exact ComputableInPolyTime.flatMapWithInput (computableInPolyTime_boolFormula_tokens e)
    (helim.comp' (ComputableInPolyTime.snd _ _))

private theorem headD_append_of_ne_nil {α : Type} {l₁ l₂ : List α} (h : l₁ ≠ []) (d : α) :
    (l₁ ++ l₂).headD d = l₁.headD d := by
  cases l₁ with
  | nil => exact False.elim (h rfl)
  | cons _ _ => rfl

private theorem tokens_conjList_cons {α : Type} (φ : BoolFormula α) (rest : List (BoolFormula α)) :
    (BoolFormula.conjList (φ :: rest)).tokens =
      (((φ :: rest).take rest.length).flatMap (fun ψ => .inr 3 :: ψ.tokens)) ++
      ((φ :: rest).reverse.headD .tt).tokens := by
  induction rest generalizing φ with
  | nil => simp
  | cons ψ rest' ih =>
    simp only [      BoolFormula.conjList_cons_cons,         BoolFormula.tokens_and,
          List.length_cons, List.take_succ_cons,
      List.flatMap_cons, List.cons_append, List.append_assoc]
    congr 1
    rw [ih ψ]
    congr 2
    rw [List.reverse_cons (a := φ), headD_append_of_ne_nil (by simp)]

private theorem tokens_disjList_cons {α : Type} (φ : BoolFormula α) (rest : List (BoolFormula α)) :
    (BoolFormula.disjList (φ :: rest)).tokens =
      (((φ :: rest).take rest.length).flatMap (fun ψ => .inr 4 :: ψ.tokens)) ++
      ((φ :: rest).reverse.headD .ff).tokens := by
  induction rest generalizing φ with
  | nil => simp
  | cons ψ rest' ih =>
    simp only [      BoolFormula.disjList_cons_cons,           BoolFormula.tokens_or,
      List.length_cons, List.take_succ_cons,
      List.flatMap_cons, List.cons_append, List.append_assoc]
    congr 1
    rw [ih ψ]
    congr 2
    rw [List.reverse_cons (a := φ), headD_append_of_ne_nil (by simp)]

/-- `BoolFormula.conjList` is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_conjList {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (BoolFormula.conjList (α := α))
      (encList (encBoolFormula e)) (encBoolFormula e) := by
  apply computableInPolyTime_boolFormula_of_tokens
  have heq : (fun l : List (BoolFormula α) => (BoolFormula.conjList l).tokens) =
      fun l =>
        if l.isEmpty then [.inr 0]
        else ((l.take (l.length - 1)).flatMap (fun ψ => .inr 3 :: ψ.tokens)) ++
          (l.reverse.headD .tt).tokens := by
    funext l
    cases l with
    | nil => rfl
    | cons φ rest =>
      simpa using tokens_conjList_cons φ rest
  rw [heq]
  have hlen : ComputableInPolyTime (fun l : List (BoolFormula α) => l.length)
      (encList (encBoolFormula e)) encUnary :=
    ComputableInPolyTime.length_list (encBoolFormula e)
  have hlenSub : ComputableInPolyTime (fun l : List (BoolFormula α) => l.length - 1)
      (encList (encBoolFormula e)) encUnary :=
    ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 1)
  have htake : ComputableInPolyTime (fun l : List (BoolFormula α) => l.take (l.length - 1))
      (encList (encBoolFormula e)) (encList (encBoolFormula e)) :=
    ComputableInPolyTime.listTakeWithInput ComputableInPolyTime.id' hlenSub
  have hfmStep : ComputableInPolyTime
      (fun ψ : BoolFormula α => (.inr 3 :: ψ.tokens : List (BoolTok α)))
      (encBoolFormula e) (encList (encBoolTok e)) :=
    (ComputableInPolyTime.cons (encBoolTok e)).comp'
      (ComputableInPolyTime.prod (ComputableInPolyTime.const (.inr 3))
        (computableInPolyTime_boolFormula_tokens e))
  have hfm : ComputableInPolyTime
      (fun l : List (BoolFormula α) =>
        (l.take (l.length - 1)).flatMap (fun ψ => .inr 3 :: ψ.tokens))
      (encList (encBoolFormula e)) (encList (encBoolTok e)) :=
    ComputableInPolyTime.flatMapWithInput htake (hfmStep.comp' (ComputableInPolyTime.snd _ _))
  have hlast : ComputableInPolyTime
      (fun l : List (BoolFormula α) => (l.reverse.headD .tt).tokens)
      (encList (encBoolFormula e)) (encList (encBoolTok e)) :=
    (computableInPolyTime_boolFormula_tokens e).comp'
      ((ComputableInPolyTime.headD (encA := encBoolFormula e)
        (encL := encList (encBoolFormula e)) .tt).comp'
        (ComputableInPolyTime.listReverse (encBoolFormula e)))
  have happ := (ComputableInPolyTime.listAppend (encBoolTok e)).comp'
    (ComputableInPolyTime.prod hfm hlast)
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.listIsEmpty' (encBoolFormula e))
    (ComputableInPolyTime.const ([.inr 0] : List (BoolTok α))) happ

/-- `BoolFormula.disjList` is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_disjList {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (BoolFormula.disjList (α := α))
      (encList (encBoolFormula e)) (encBoolFormula e) := by
  apply computableInPolyTime_boolFormula_of_tokens
  have heq : (fun l : List (BoolFormula α) => (BoolFormula.disjList l).tokens) =
      fun l =>
        if l.isEmpty then [.inr 1]
        else ((l.take (l.length - 1)).flatMap (fun ψ => .inr 4 :: ψ.tokens)) ++
          (l.reverse.headD .ff).tokens := by
    funext l
    cases l with
    | nil => rfl
    | cons φ rest =>
      simpa using tokens_disjList_cons φ rest
  rw [heq]
  have hlen : ComputableInPolyTime (fun l : List (BoolFormula α) => l.length)
      (encList (encBoolFormula e)) encUnary :=
    ComputableInPolyTime.length_list (encBoolFormula e)
  have hlenSub : ComputableInPolyTime (fun l : List (BoolFormula α) => l.length - 1)
      (encList (encBoolFormula e)) encUnary :=
    ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 1)
  have htake : ComputableInPolyTime (fun l : List (BoolFormula α) => l.take (l.length - 1))
      (encList (encBoolFormula e)) (encList (encBoolFormula e)) :=
    ComputableInPolyTime.listTakeWithInput ComputableInPolyTime.id' hlenSub
  have hfmStep : ComputableInPolyTime
      (fun ψ : BoolFormula α => (.inr 4 :: ψ.tokens : List (BoolTok α)))
      (encBoolFormula e) (encList (encBoolTok e)) :=
    (ComputableInPolyTime.cons (encBoolTok e)).comp'
      (ComputableInPolyTime.prod (ComputableInPolyTime.const (.inr 4))
        (computableInPolyTime_boolFormula_tokens e))
  have hfm : ComputableInPolyTime
      (fun l : List (BoolFormula α) =>
        (l.take (l.length - 1)).flatMap (fun ψ => .inr 4 :: ψ.tokens))
      (encList (encBoolFormula e)) (encList (encBoolTok e)) :=
    ComputableInPolyTime.flatMapWithInput htake (hfmStep.comp' (ComputableInPolyTime.snd _ _))
  have hlast : ComputableInPolyTime
      (fun l : List (BoolFormula α) => (l.reverse.headD .ff).tokens)
      (encList (encBoolFormula e)) (encList (encBoolTok e)) :=
    (computableInPolyTime_boolFormula_tokens e).comp'
      ((ComputableInPolyTime.headD (encA := encBoolFormula e)
        (encL := encList (encBoolFormula e)) .ff).comp'
        (ComputableInPolyTime.listReverse (encBoolFormula e)))
  have happ := (ComputableInPolyTime.listAppend (encBoolTok e)).comp'
    (ComputableInPolyTime.prod hfm hlast)
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.listIsEmpty' (encBoolFormula e))
    (ComputableInPolyTime.const ([.inr 1] : List (BoolTok α))) happ

/-! ### `toNNF` in Polynomial Time -/

private def toNNFStep {α : Type} (st : List Bool × List (BoolTok (Bool × α))) :
    BoolTok α → List Bool × List (BoolTok (Bool × α))
  | .inl a => (st.1.tail, .inl (st.1.headD true, a) :: st.2)
  | .inr 0 => (st.1.tail, (if st.1.headD true then .inr 0 else .inr 1) :: st.2)
  | .inr 1 => (st.1.tail, (if st.1.headD true then .inr 1 else .inr 0) :: st.2)
  | .inr 2 => ((!st.1.headD true) :: st.1.tail, st.2)
  | .inr 3 =>
    let p := st.1.headD true
    (p :: p :: st.1.tail, (if p then .inr 3 else .inr 4) :: st.2)
  | .inr 4 =>
    let p := st.1.headD true
    (p :: p :: st.1.tail, (if p then .inr 4 else .inr 3) :: st.2)

private theorem foldl_toNNFStep {α : Type} (φ : BoolFormula α) (p : Bool)
    (stk : List Bool) (outRev : List (BoolTok (Bool × α))) :
    φ.tokens.foldl toNNFStep (p :: stk, outRev) =
      (stk, (φ.toNNF p).tokens.reverse ++ outRev) := by
  induction φ generalizing p stk outRev with
  | atom a =>
    simp [toNNFStep]
  | tt =>
    cases p <;> simp [toNNFStep]
  | ff =>
    cases p <;> simp [toNNFStep]
  | not φ ih =>
    simp only [      BoolFormula.tokens_not, List.foldl_cons,
        toNNFStep, List.headD_cons, List.tail_cons,
      BoolFormula.toNNF_not
        ]
    exact ih (!p) stk outRev
  | and φ ψ ih₁ ih₂ =>
    cases p <;>
      simp only [        BoolFormula.tokens_and, BoolFormula.tokens_or, List.foldl_cons,
          toNNFStep, List.headD_cons, List.tail_cons,
        Bool.false_eq_true, ↓reduceIte, List.foldl_append, ih₁, ih₂,
          BoolFormula.toNNF_and,
        List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append]
  | or φ ψ ih₁ ih₂ =>
    cases p <;>
      simp only [        BoolFormula.tokens_and, BoolFormula.tokens_or, List.foldl_cons,
          toNNFStep, List.headD_cons, List.tail_cons,
        Bool.false_eq_true, ↓reduceIte, List.foldl_append, ih₁, ih₂,
          BoolFormula.toNNF_or,
        List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append]

private theorem length_encList_cons_eq {α : Type} (e : α ↪ List Bool) (a : α) (l : List α) :
    (encList e (a :: l)).length = 2 * (e a).length + 1 + (encList e l).length := by
  simp [length_encList]

private theorem encLength_toNNFStep_le {α : Type} (e : α ↪ List Bool)
    (st : List Bool × List (BoolTok (Bool × α))) (t : BoolTok α) :
    (encList encBool (toNNFStep st t).1).length ≤ (encList encBool st.1).length + 6 ∧
    (encList (encBoolTok (encPair encBool e)) (toNNFStep st t).2).length ≤
      (encList (encBoolTok (encPair encBool e)) st.2).length +
        2 * (encBoolTok e t).length + 11 := by
  have hlen_bool : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> decide
  have htail_le : (encList encBool st.1.tail).length ≤ (encList encBool st.1).length := by
    cases h : st.1 with
    | nil => simp
    | cons b bs => rw [List.tail_cons, length_encList_cons_eq]; omega
  have hfin5 : ∀ k : Fin 5, (encFinEnum (Fin 5) k).length ≤ 4 := fun k => by
    have := length_encFinEnum_lt k
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  rcases t with a | tag
  · refine ⟨by simp only [toNNFStep]; omega, ?_⟩
    simp only [toNNFStep, length_encList_cons_eq, encBoolTok_inl, length_encSum,
      Sum.elim_inl,
      length_encPair, hlen_bool]
    omega
  · fin_cases tag
    · refine ⟨by simp only [toNNFStep]; omega, ?_⟩
      simp only [toNNFStep, length_encList_cons_eq, encBoolTok_inr, length_encSum]
      split_ifs <;> simp only [encBoolTok_inr, length_encSum, Sum.elim_inr] <;>
        have := hfin5 0 <;> have := hfin5 1 <;> omega
    · refine ⟨by simp only [toNNFStep]; omega, ?_⟩
      simp only [toNNFStep, length_encList_cons_eq, encBoolTok_inr, length_encSum]
      split_ifs <;> simp only [encBoolTok_inr, length_encSum, Sum.elim_inr] <;>
        have := hfin5 0 <;> have := hfin5 1 <;> omega
    · refine ⟨?_, by simp only [toNNFStep]; omega⟩
      simp only [toNNFStep, length_encList_cons_eq, hlen_bool]
      omega
    · refine ⟨?_, ?_⟩
      · simp only [toNNFStep, length_encList_cons_eq, hlen_bool]
        omega
      · simp only [toNNFStep, length_encList_cons_eq, encBoolTok_inr, length_encSum]
        split_ifs <;> simp only [encBoolTok_inr, length_encSum, Sum.elim_inr] <;>
          have := hfin5 3 <;> have := hfin5 4 <;> omega
    · refine ⟨?_, ?_⟩
      · simp only [toNNFStep, length_encList_cons_eq, hlen_bool]
        omega
      · simp only [toNNFStep, length_encList_cons_eq, encBoolTok_inr, length_encSum]
        split_ifs <;> simp only [encBoolTok_inr, length_encSum, Sum.elim_inr] <;>
          have := hfin5 3 <;> have := hfin5 4 <;> omega

private theorem encLength_foldl_toNNFStep_le {α : Type} (e : α ↪ List Bool)
    (l : List (BoolTok α)) (st : List Bool × List (BoolTok (Bool × α))) :
    (encList encBool (l.foldl toNNFStep st).1).length ≤
      (encList encBool st.1).length + 6 * l.length ∧
    (encList (encBoolTok (encPair encBool e)) (l.foldl toNNFStep st).2).length ≤
      (encList (encBoolTok (encPair encBool e)) st.2).length +
        11 * (encList (encBoolTok e) l).length := by
  induction l generalizing st with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, List.length_cons, length_encList_cons_eq]
    obtain ⟨h1, h2⟩ := ih (toNNFStep st t)
    obtain ⟨hs1, hs2⟩ := encLength_toNNFStep_le e st t
    exact ⟨by omega, by omega⟩

/-- `BoolFormula.toNNF true` is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_toNNF {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (BoolFormula.toNNF (α := α) true)
      (encBoolFormula e) (encBoolFormula (encPair encBool e)) := by
  apply computableInPolyTime_boolFormula_of_tokens
  have heq : (fun φ : BoolFormula α => (φ.toNNF true).tokens) =
      fun φ => (φ.tokens.foldl toNNFStep ([true], [])).2.reverse := by
    funext φ
    rw [foldl_toNNFStep, List.append_nil, List.reverse_reverse]
  rw [heq]
  set encOut := encList (encBoolTok (encPair encBool e))
  set encSt := encPair (encList encBool) encOut
  have hstep : ComputableInPolyTime
      (fun q : (List Bool × List (BoolTok (Bool × α))) × BoolTok α => toNNFStep q.1 q.2)
      (encPair encSt (encBoolTok e)) encSt := by
    have hleft : ComputableInPolyTime
        (fun q : (List Bool × List (BoolTok (Bool × α))) × α => toNNFStep q.1 (.inl q.2))
        (encPair encSt e) encSt := by
      have hstk : ComputableInPolyTime
          (fun q : (List Bool × List (BoolTok (Bool × α))) × α => q.1.1)
          (encPair encSt e) (encList encBool) :=
        (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
      have hout : ComputableInPolyTime
          (fun q : (List Bool × List (BoolTok (Bool × α))) × α => q.1.2)
          (encPair encSt e) encOut :=
        (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
      have hhd := (ComputableInPolyTime.headD (encA := encBool) (encL := encList encBool)
        true).comp' hstk
      have htl := (ComputableInPolyTime.listTail encBool).comp' hstk
      have htok := (ComputableInPolyTime.sumInl (encPair encBool e) (encFinEnum (Fin 5))).comp'
        (ComputableInPolyTime.prod hhd (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.prod htl
        ((ComputableInPolyTime.cons _).comp' (ComputableInPolyTime.prod htok hout))
    have hright : ComputableInPolyTime
        (fun q : (List Bool × List (BoolTok (Bool × α))) × Fin 5 => toNNFStep q.1 (.inr q.2))
        (encPair encSt (encFinEnum (Fin 5))) encSt := by
      have hstk : ComputableInPolyTime
          (fun q : (List Bool × List (BoolTok (Bool × α))) × Fin 5 => q.1.1)
          (encPair encSt (encFinEnum (Fin 5))) (encList encBool) :=
        (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
      have hout : ComputableInPolyTime
          (fun q : (List Bool × List (BoolTok (Bool × α))) × Fin 5 => q.1.2)
          (encPair encSt (encFinEnum (Fin 5))) encOut :=
        (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
      have hhd := (ComputableInPolyTime.headD (encA := encBool) (encL := encList encBool)
        true).comp' hstk
      have htl := (ComputableInPolyTime.listTail encBool).comp' hstk
      refine ComputableInPolyTime.finite_cases (Tag := Fin 5)
        (branch := fun tag (q : (List Bool × List (BoolTok (Bool × α))) × Fin 5) =>
          toNNFStep q.1 (.inr tag))
        (ComputableInPolyTime.snd _ _) fun tag => ?_
      fin_cases tag
      · have htok : ComputableInPolyTime _ (encPair encSt (encFinEnum (Fin 5)))
            (encBoolTok (encPair encBool e)) :=
          ComputableInPolyTime.ite hhd
            (ComputableInPolyTime.const (.inr 0 : BoolTok (Bool × α)))
            (ComputableInPolyTime.const (.inr 1 : BoolTok (Bool × α)))
        exact ComputableInPolyTime.prod htl
          ((ComputableInPolyTime.cons _).comp' (ComputableInPolyTime.prod htok hout))
      · have htok : ComputableInPolyTime _ (encPair encSt (encFinEnum (Fin 5)))
            (encBoolTok (encPair encBool e)) :=
          ComputableInPolyTime.ite hhd
            (ComputableInPolyTime.const (.inr 1 : BoolTok (Bool × α)))
            (ComputableInPolyTime.const (.inr 0 : BoolTok (Bool × α)))
        exact ComputableInPolyTime.prod htl
          ((ComputableInPolyTime.cons _).comp' (ComputableInPolyTime.prod htok hout))
      · exact ComputableInPolyTime.prod
          ((ComputableInPolyTime.cons encBool).comp'
            (ComputableInPolyTime.prod (ComputableInPolyTime.bool_not.comp' hhd) htl))
          hout
      · have hstk' := (ComputableInPolyTime.cons encBool).comp'
          (ComputableInPolyTime.prod hhd
            ((ComputableInPolyTime.cons encBool).comp' (ComputableInPolyTime.prod hhd htl)))
        have htok : ComputableInPolyTime _ (encPair encSt (encFinEnum (Fin 5)))
            (encBoolTok (encPair encBool e)) :=
          ComputableInPolyTime.ite hhd
            (ComputableInPolyTime.const (.inr 3 : BoolTok (Bool × α)))
            (ComputableInPolyTime.const (.inr 4 : BoolTok (Bool × α)))
        exact ComputableInPolyTime.prod hstk'
          ((ComputableInPolyTime.cons _).comp' (ComputableInPolyTime.prod htok hout))
      · have hstk' := (ComputableInPolyTime.cons encBool).comp'
          (ComputableInPolyTime.prod hhd
            ((ComputableInPolyTime.cons encBool).comp' (ComputableInPolyTime.prod hhd htl)))
        have htok : ComputableInPolyTime _ (encPair encSt (encFinEnum (Fin 5)))
            (encBoolTok (encPair encBool e)) :=
          ComputableInPolyTime.ite hhd
            (ComputableInPolyTime.const (.inr 4 : BoolTok (Bool × α)))
            (ComputableInPolyTime.const (.inr 3 : BoolTok (Bool × α)))
        exact ComputableInPolyTime.prod hstk'
          ((ComputableInPolyTime.cons _).comp' (ComputableInPolyTime.prod htok hout))
    have hsum := ComputableInPolyTime.sumElimSnd
      (ea := e) (eb := encFinEnum (Fin 5)) (eg := encSt) (ed := encSt)
      (left := fun st a => toNNFStep st (.inl a))
      (right := fun st tag => toNNFStep st (.inr tag))
      hleft hright
    refine hsum.of_enc_eq fun q => ?_
    cases q.2 <;> rfl
  have hbound : PolyBounded (fun φ : BoolFormula α => (encBoolFormula e φ).length)
      (fun φ => 25 * (encBoolFormula e φ).length + 20) :=
    ((PolyBounded.const 25).mul PolyBounded.self).add (PolyBounded.const 20)
  have hfold : ComputableInPolyTime
      (fun φ : BoolFormula α => φ.tokens.foldl toNNFStep ([true], []))
      (encBoolFormula e) encSt := by
    refine ComputableInPolyTime.foldl'
      (computableInPolyTime_boolFormula_tokens e)
      (ComputableInPolyTime.const ([true], [])) hstep hbound fun φ i hi => ?_
    obtain ⟨h1, h2⟩ := encLength_foldl_toNNFStep_le e (φ.tokens.take i) ([true], [])
    have htake_len : (φ.tokens.take i).length ≤ (encBoolFormula e φ).length :=
      (by simp only [List.length_take]; omega : (φ.tokens.take i).length ≤ φ.tokens.length).trans
        (length_tokens_le_encBoolFormula e φ)
    have htake_enc : (encList (encBoolTok e) (φ.tokens.take i)).length ≤
        (encBoolFormula e φ).length :=
      length_encList_take_le (encBoolTok e) φ.tokens i
    have hinit1 : (encList encBool [true]).length = 3 := by decide
    have hinit2 : (encList (encBoolTok (encPair encBool e)) []).length = 0 := rfl
    change (encPair (encList encBool) encOut _).length ≤ _
    rw [length_encPair]
    dsimp only [encOut] at h1 h2 ⊢
    omega
  exact (ComputableInPolyTime.listReverse _).comp'
    ((ComputableInPolyTime.snd _ _).comp' hfold)

/-! ### `mapAtomsIdx` in Polynomial Time -/

private def mapAtomsIdxStep {α β : Type} (f : ℕ → α → β)
    (st : ℕ × List (BoolTok β)) : BoolTok α → ℕ × List (BoolTok β)
  | .inl a => (st.1 + 1, .inl (f st.1 a) :: st.2)
  | .inr tag => (st.1, .inr tag :: st.2)

private theorem foldl_mapAtomsIdxStep {α β : Type} (f : ℕ → α → β) (φ : BoolFormula α)
    (idx : ℕ) (outRev : List (BoolTok β)) :
    φ.tokens.foldl (mapAtomsIdxStep f) (idx, outRev) =
      ((BoolFormula.mapAtomsIdxAux f idx φ).1,
        (BoolFormula.mapAtomsIdxAux f idx φ).2.tokens.reverse ++ outRev) := by
  induction φ generalizing idx outRev with
  | atom a =>
    simp [mapAtomsIdxStep]
  | tt =>
    simp [mapAtomsIdxStep]
  | ff =>
    simp [mapAtomsIdxStep]
  | not φ ih =>
    simp only [      BoolFormula.tokens_not, List.foldl_cons,
        mapAtomsIdxStep,
        BoolFormula.mapAtomsIdxAux_not,           ih, List.reverse_cons, List.append_assoc,
            List.singleton_append]
  | and φ ψ ih₁ ih₂ =>
    simp only [      BoolFormula.tokens_and, List.foldl_cons,
        mapAtomsIdxStep, List.foldl_append,
        BoolFormula.mapAtomsIdxAux_and,
          ih₁, ih₂, List.reverse_cons, List.reverse_append,
      List.append_assoc, List.singleton_append]
  | or φ ψ ih₁ ih₂ =>
    simp only [      BoolFormula.tokens_or, List.foldl_cons,
        mapAtomsIdxStep, List.foldl_append,
          BoolFormula.mapAtomsIdxAux_or, ih₁, ih₂, List.reverse_cons, List.reverse_append,
      List.append_assoc, List.singleton_append]

/-- `BoolFormula.mapAtomsIdx` with a parameter and unary index is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_mapAtomsIdx {γ π α β : Type}
    {encIn : γ ↪ List Bool} {encP : π ↪ List Bool} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f : π → ℕ → α → β} {par : γ → π} {φ : γ → BoolFormula α}
    (hf : ComputableInPolyTime (fun q : (π × ℕ) × α => f q.1.1 q.1.2 q.2)
      (encPair (encPair encP encUnary) eA) eB)
    (hpar : ComputableInPolyTime par encIn encP)
    (hφ : ComputableInPolyTime φ encIn (encBoolFormula eA)) :
    ComputableInPolyTime (fun x => (φ x).mapAtomsIdx (f (par x)))
      encIn (encBoolFormula eB) := by
  apply computableInPolyTime_boolFormula_of_tokens
  have heq : (fun x => ((φ x).mapAtomsIdx (f (par x))).tokens) =
      fun x => ((φ x).tokens.foldl (mapAtomsIdxStep (f (par x))) (0, [])).2.reverse := by
    funext x
    rw [foldl_mapAtomsIdxStep, List.append_nil, List.reverse_reverse]
    rfl
  rw [heq]
  set encOut := encList (encBoolTok eB)
  set encSt := encPair encUnary encOut
  have hstep : ComputableInPolyTime
      (fun q : (π × (ℕ × List (BoolTok β))) × BoolTok α =>
        mapAtomsIdxStep (f q.1.1) q.1.2 q.2)
      (encPair (encPair encP encSt) (encBoolTok eA)) encSt := by
    have hleft : ComputableInPolyTime
        (fun q : (π × (ℕ × List (BoolTok β))) × α =>
          (q.1.2.1 + 1, (.inl (f q.1.1 q.1.2.1 q.2) : BoolTok β) :: q.1.2.2))
        (encPair (encPair encP encSt) eA) encSt := by
      have hp : ComputableInPolyTime (fun q : (π × (ℕ × List (BoolTok β))) × α => q.1.1)
          (encPair (encPair encP encSt) eA) encP :=
        (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
      have hidx : ComputableInPolyTime (fun q : (π × (ℕ × List (BoolTok β))) × α => q.1.2.1)
          (encPair (encPair encP encSt) eA) encUnary :=
        (ComputableInPolyTime.fst _ _).comp'
          ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
      have hout : ComputableInPolyTime (fun q : (π × (ℕ × List (BoolTok β))) × α => q.1.2.2)
          (encPair (encPair encP encSt) eA) encOut :=
        (ComputableInPolyTime.snd _ _).comp'
          ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
      have hidx1 := ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1)
      have hfval := hf.comp'
        (ComputableInPolyTime.prod (ComputableInPolyTime.prod hp hidx)
          (ComputableInPolyTime.snd _ _))
      have htok := (ComputableInPolyTime.sumInl eB (encFinEnum (Fin 5))).comp' hfval
      exact ComputableInPolyTime.prod hidx1
        ((ComputableInPolyTime.cons _).comp' (ComputableInPolyTime.prod htok hout))
    have hright : ComputableInPolyTime
        (fun q : (π × (ℕ × List (BoolTok β))) × Fin 5 =>
          (q.1.2.1, (.inr q.2 : BoolTok β) :: q.1.2.2))
        (encPair (encPair encP encSt) (encFinEnum (Fin 5))) encSt := by
      have hidx : ComputableInPolyTime
          (fun q : (π × (ℕ × List (BoolTok β))) × Fin 5 => q.1.2.1)
          (encPair (encPair encP encSt) (encFinEnum (Fin 5))) encUnary :=
        (ComputableInPolyTime.fst _ _).comp'
          ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
      have hout : ComputableInPolyTime
          (fun q : (π × (ℕ × List (BoolTok β))) × Fin 5 => q.1.2.2)
          (encPair (encPair encP encSt) (encFinEnum (Fin 5))) encOut :=
        (ComputableInPolyTime.snd _ _).comp'
          ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
      have htok := (ComputableInPolyTime.sumInr eB (encFinEnum (Fin 5))).comp'
        (ComputableInPolyTime.snd (encPair encP encSt) (encFinEnum (Fin 5)))
      exact ComputableInPolyTime.prod hidx
        ((ComputableInPolyTime.cons _).comp' (ComputableInPolyTime.prod htok hout))
    have hsum := ComputableInPolyTime.sumElimSnd
      (ea := eA) (eb := encFinEnum (Fin 5)) (eg := encPair encP encSt) (ed := encSt)
      (left := fun p a => (p.2.1 + 1, (.inl (f p.1 p.2.1 a) : BoolTok β) :: p.2.2))
      (right := fun p tag => (p.2.1, (.inr tag : BoolTok β) :: p.2.2))
      hleft hright
    refine hsum.of_enc_eq fun q => ?_
    cases q.2 <;> rfl
  obtain ⟨cf, df, hcf⟩ := hf.polyBounded_length.exists_le
  obtain ⟨cp, dp, hcp⟩ := hpar.polyBounded_length.exists_le
  obtain ⟨cφ, dφ, hcφ⟩ := hφ.polyBounded_length.exists_le
  let M : γ → ℕ := fun x =>
    2 * (2 * (encP (par x)).length + 1 + (encBoolFormula eA (φ x)).length) + 1 +
      (encBoolFormula eA (φ x)).length
  have hM : PolyBounded (fun x => (encIn x).length) M := by
    dsimp only [M]
    have hp := hpar.polyBounded_length
    have hph := hφ.polyBounded_length
    exact ((((PolyBounded.const 2).mul
      (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1) |>.add hph)).add
      (PolyBounded.const 1)).add hph)
  let B : γ → ℕ := fun x =>
    2 * (encBoolFormula eA (φ x)).length + 1 +
      (encBoolFormula eA (φ x)).length * (2 * (cf * (M x + 1) ^ df + 6) + 1)
  have hB : PolyBounded (fun x => (encIn x).length) B := by
    dsimp only [B]
    have hph := hφ.polyBounded_length
    have hpow : PolyBounded (fun x => (encIn x).length) (fun x => cf * (M x + 1) ^ df + 6) :=
      ((PolyBounded.const cf).mul ((hM.add (PolyBounded.const 1)).pow df)).add
        (PolyBounded.const 6)
    exact (((PolyBounded.const 2).mul hph).add (PolyBounded.const 1)).add
      (hph.mul (((PolyBounded.const 2).mul hpow).add (PolyBounded.const 1)))
  have hfold : ComputableInPolyTime
      (fun x => (φ x).tokens.foldl (mapAtomsIdxStep (f (par x))) (0, [])) encIn encSt := by
    refine ComputableInPolyTime.foldlWith (encP := encP)
      (par := par) (step := fun p st tok => mapAtomsIdxStep (f p) st tok)
      hpar ((computableInPolyTime_boolFormula_tokens eA).comp' hφ)
      (ComputableInPolyTime.const (0, [])) hstep hB fun x i hi => ?_
    have hinv : ∀ (l : List (BoolTok α)),
        (∀ t ∈ l, t.elim (fun a => (eA a).length ≤ (encBoolFormula eA (φ x)).length)
          (fun _ => True)) →
        l.length ≤ (encBoolFormula eA (φ x)).length →
        let st := l.foldl (mapAtomsIdxStep (f (par x))) (0, [])
        st.1 ≤ l.length ∧
        st.2.length = l.length ∧
        ∀ tok ∈ st.2, (encBoolTok eB tok).length ≤ cf * (M x + 1) ^ df + 6 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _ _; simp
      | append_singleton l t ih =>
        intro hl hlen
        have hlen' : l.length ≤ (encBoolFormula eA (φ x)).length := by
          simp only [List.length_append, List.length_singleton] at hlen; omega
        obtain ⟨hi1, hi2, hi3⟩ := ih (fun u hu => hl u (List.mem_append_left _ hu)) hlen'
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
          List.length_singleton]
        rcases t with a | tag
        · simp only [mapAtomsIdxStep, List.length_cons, List.mem_cons, forall_eq_or_imp]
          refine ⟨by omega, by omega, ?_, hi3⟩
          have ha_len : (eA a).length ≤ (encBoolFormula eA (φ x)).length :=
            hl (.inl a) (List.mem_append_right _ (by simp))
          set st := l.foldl (mapAtomsIdxStep (f (par x))) (0, [])
          have harg_len :
              (encPair (encPair encP encUnary) eA ((par x, st.1), a)).length ≤ M x := by
            simp only [length_encPair, encUnary_apply, List.length_replicate, M]
            omega
          have hfb := hcf ((par x, st.1), a)
          dsimp only at hfb
          have hmono :
              cf * ((encPair (encPair encP encUnary) eA ((par x, st.1), a)).length + 1) ^ df ≤
              cf * (M x + 1) ^ df :=
            Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (by omega) df)
          simp only [encBoolTok_inl, length_encSum, Sum.elim_inl]
          omega
        · simp only [mapAtomsIdxStep, List.length_cons, List.mem_cons, forall_eq_or_imp]
          refine ⟨by omega, by omega, ?_, hi3⟩
          have htag := length_encFinEnum_lt tag
          simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at htag
          simp only [encBoolTok_inr, length_encSum, Sum.elim_inr]
          omega
    have htake_mem : ∀ t ∈ (φ x).tokens.take i,
        t.elim (fun a => (eA a).length ≤ (encBoolFormula eA (φ x)).length) (fun _ => True) := by
      intro t ht
      have ht' := List.mem_of_mem_take ht
      rcases t with a | tag
      · exact length_encAtom_le_of_mem_atoms eA (by
          rw [BoolFormula.atoms_eq_filterMap_tokens, List.mem_filterMap]
          exact ⟨.inl a, ht', rfl⟩)
      · trivial
    have htake_len : ((φ x).tokens.take i).length ≤ (encBoolFormula eA (φ x)).length :=
      (by simp only [List.length_take]; omega :
        ((φ x).tokens.take i).length ≤ (φ x).tokens.length).trans
        (length_tokens_le_encBoolFormula eA (φ x))
    obtain ⟨hst1, hst2, hst3⟩ := hinv ((φ x).tokens.take i) htake_mem htake_len
    set st := ((φ x).tokens.take i).foldl (mapAtomsIdxStep (f (par x))) (0, [])
    have henc2 := length_encList_le (encBoolTok eB) st.2 hst3
    change (encPair encUnary encOut st).length ≤ B x
    simp only [length_encPair, encUnary_apply, List.length_replicate, B, encOut]
    have hmul : st.2.length * (2 * (cf * (M x + 1) ^ df + 6) + 1) ≤
        (encBoolFormula eA (φ x)).length * (2 * (cf * (M x + 1) ^ df + 6) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  exact (ComputableInPolyTime.listReverse _).comp'
    ((ComputableInPolyTime.snd _ _).comp' hfold)

end Papers.arxiv_2311_04031
