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
public import Papers.arxiv_2311_06582.CombinatoryArrayNested
public import Papers.arxiv_2311_06582.GenPowerCard
import Papers.arxiv_2311_06582.CombinatoryArrayNestedSat
import Papers.arxiv_2311_06582.CombinatoryArrayNestedTermPoly
import Papers.arxiv_2311_06582.CombinatoryArrayPolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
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
# Nested Combinatory Array Logic: Polynomial-Time Reduction (`main.tex:165-167`)

This module completes the instantiation of Section 3 Theorem 3 (`main.tex:165-167`) to
arbitrary nested combinatory array terms (`CALArrayTerm`) over `(ℕ, QFLIA)`, proving:

* `computableInPolyTime_flattenCAL`: polynomial-time computability of `flattenCAL`.
* `calNestedToGenPowerCard_polyTime_reduction`: polynomial-time many-one reduction from
  `CALNestedSat` to `GenPowerCardSat`.
* `calNestedQF_mem_NP`: `CALNestedSat ∈ NP encCALNested`.
* `calNestedSat_nondegenerate_witness`: unconditional non-degenerate witness exercising all 7
  `CALArrayTerm` constructors (`var`, `const`, `write`, `add`, `sub`, `smul`, `ite`) together with
  `arrEq`, `readEq`, `idxEq`, and `elemIneq`.
-/

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

namespace Papers.arxiv_2311_06582

public section

/-! ### 5. Polynomial-time computability of `flattenCAL` -/

private theorem computableInPolyTime_flattenFormStep :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List CALToken)) ×
        CALNestedToken => flattenFormStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary)
        (encPair encUnary (encPair (encList encCALArrDef) (encList encCALToken))))
        encCALNestedToken)
      (encPair encUnary (encPair (encList encCALArrDef) (encList encCALToken))) := by
  let encSt := encPair encUnary (encPair (encList encCALArrDef) (encList encCALToken))
  let encIn := encPair (encPair (encPair encUnary encUnary) encSt) encCALNestedToken
  have hnnt : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List CALToken)) ×
      CALNestedToken => p.1.1) encIn (encPair encUnary encUnary) := (fst _ _).comp (fst _ _)
  have hst : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List CALToken)) ×
      CALNestedToken => p.1.2) encIn encSt := (snd _ _).comp (fst _ _)
  have hnext : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List CALToken)) ×
      CALNestedToken => p.1.2.1) encIn encUnary := (fst _ _).comp hst
  have hdefs : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List CALToken)) ×
      CALNestedToken => p.1.2.2.1) encIn (encList encCALArrDef) :=
    (fst _ _).comp ((snd _ _).comp hst)
  have htoks : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List CALArrDef × List CALToken)) ×
      CALNestedToken => p.1.2.2.2) encIn (encList encCALToken) :=
    (snd _ _).comp ((snd _ _).comp hst)
  have hup := computableInPolyTime_unpackCALNestedToken.comp
    (snd (encPair (encPair encUnary encUnary) encSt) encCALNestedToken)
  have httag := (fst _ _).comp hup
  have hupA := computableInPolyTime_unpackCALNestedAtom.comp ((snd _ _).comp hup)
  have hatag := (fst _ _).comp hupA
  have hts := (fst _ _).comp ((snd _ _).comp hupA)
  have ht1 := (fst _ _).comp hts
  have ht2 := (snd _ _).comp hts
  have hp12 := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hupA))
  have hp1 := (fst _ _).comp hp12
  have hp2 := (snd _ _).comp hp12
  have hineq := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hupA))
  have mkAtom : ComputableInPolyTime CALToken.atom encCALAtom encCALToken :=
    ((const 5).prod id').of_enc_eq fun a => (encCALToken_apply (.atom a)).symm
  have mkIdxEq : ComputableInPolyTime (fun p : ℕ × ℕ => CALAtom.idxEq p.1 p.2)
      (encPair encUnary encUnary) encCALAtom :=
    ((const 1).prod (((id'.prod (const 0))).prod (const (LinearIneq.mk [] 0)))).of_enc_eq
      fun p => (encCALAtom_apply (.idxEq p.1 p.2)).symm
  have mkElemIneq : ComputableInPolyTime CALAtom.elemIneq encLinearIneq encCALAtom :=
    ((const 3).prod ((const ((0, 0), 0)).prod id')).of_enc_eq fun a =>
      (encCALAtom_apply (.elemIneq a)).symm
  have mkReadEq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => CALAtom.readEq p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encCALAtom :=
    ((const 2).prod (id'.prod (const (LinearIneq.mk [] 0)))).of_enc_eq fun p =>
      (encCALAtom_apply (.readEq p.1.1 p.1.2 p.2)).symm
  have mkArrEq : ComputableInPolyTime (fun p : ℕ × ℕ => CALAtom.arrEq p.1 p.2)
      (encPair encUnary encUnary) encCALAtom :=
    ((const 0).prod (((id'.prod (const 0))).prod (const (LinearIneq.mk [] 0)))).of_enc_eq
      fun p => (encCALAtom_apply (.arrEq p.1 p.2)).symm
  have foldT1 := computableInPolyTime_flattenTermFold.comp ((hnnt.prod hnext).prod ht1)
  have foldT2 := computableInPolyTime_flattenTermFold.comp ((hnnt.prod hnext).prod ht2)
  have foldT1After2 := computableInPolyTime_flattenTermFold.comp
    ((hnnt.prod ((fst _ _).comp foldT2)).prod ht1)
  have hheadT1 := (headD (encA := encUnary) (encL := encList encUnary) 0).comp
    ((snd _ _).comp ((snd _ _).comp foldT1))
  have hheadT2 := (headD (encA := encUnary) (encL := encList encUnary) 0).comp
    ((snd _ _).comp ((snd _ _).comp foldT2))
  have hheadT1After2 := (headD (encA := encUnary) (encL := encList encUnary) 0).comp
    ((snd _ _).comp ((snd _ _).comp foldT1After2))
  have bConst := fun c : CALToken => hnext.prod (hdefs.prod ((cons encCALToken).comp
    ((const c).prod htoks)))
  have bIdx := hnext.prod (hdefs.prod ((cons encCALToken).comp
    ((mkAtom.comp (mkIdxEq.comp (hp1.prod hp2))).prod htoks)))
  have bElem := hnext.prod (hdefs.prod ((cons encCALToken).comp
    ((mkAtom.comp (mkElemIneq.comp hineq)).prod htoks)))
  have bRead := ((fst _ _).comp foldT1).prod
    (((listAppend encCALArrDef).comp
      (((fst _ _).comp ((snd _ _).comp foldT1)).prod hdefs)).prod
      ((cons encCALToken).comp
        ((mkAtom.comp (mkReadEq.comp ((hheadT1.prod hp1).prod hp2))).prod htoks)))
  have bArr := ((fst _ _).comp foldT1After2).prod
    (((listAppend encCALArrDef).comp
      (((listAppend encCALArrDef).comp
        (((fst _ _).comp ((snd _ _).comp foldT1After2)).prod
          ((fst _ _).comp ((snd _ _).comp foldT2)))).prod hdefs)).prod
      ((cons encCALToken).comp
        ((mkAtom.comp (mkArrEq.comp (hheadT1After2.prod hheadT2))).prod htoks)))
  have his0 := unary_eq' httag (const 0)
  have his1 := unary_eq' httag (const 1)
  have his2 := unary_eq' httag (const 2)
  have his3 := unary_eq' httag (const 3)
  have his4 := unary_eq' httag (const 4)
  have hisA0 := unary_eq' hatag (const 0)
  have hisA1 := unary_eq' hatag (const 1)
  have hisA2 := unary_eq' hatag (const 2)
  exact nestedPolyOfEq (his0.ite (bConst .tt) (his1.ite (bConst .ff) (his2.ite (bConst .not)
    (his3.ite (bConst .and) (his4.ite (bConst .or)
      (hisA0.ite bArr (hisA1.ite bIdx (hisA2.ite bRead bElem))))))))
    fun ⟨⟨⟨_, _⟩, _⟩, tok⟩ => by
      cases tok with
      | atom a =>
        cases a with
        | arrEq t₁ t₂ => simp [Function.comp_def, flattenFormStep_arrEq]
        | idxEq p₁ p₂ => simp [Function.comp_def, flattenFormStep_idxEq]
        | readEq t idx val => simp [Function.comp_def, flattenFormStep_readEq]
        | elemIneq ineq => simp [Function.comp_def, flattenFormStep_elemIneq]
      | tt => simp [Function.comp_def, flattenFormStep_tt]
      | ff => simp [Function.comp_def, flattenFormStep_ff]
      | not => simp [Function.comp_def, flattenFormStep_not]
      | and => simp [Function.comp_def, flattenFormStep_and]
      | or => simp [Function.comp_def, flattenFormStep_or]

private lemma calTermTokenDelta_sum_le_length (l : List CALTermToken) :
    (l.map calTermTokenDelta).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases a <;>
      simp [calTermTokenDelta_var, calTermTokenDelta_const, calTermTokenDelta_write,
        calTermTokenDelta_add, calTermTokenDelta_sub, calTermTokenDelta_smul,
        calTermTokenDelta_ite] at ih ⊢ <;> omega

private lemma calArrayTerm_newCount_le_enc (t : CALArrayTerm) :
    t.newCount ≤ (encCALArrayTerm t).length := by
  rw [calArrayTerm_newCount_eq_rpn]
  exact (calTermTokenDelta_sum_le_length t.toRPN).trans
    (length_le_length_encList encCALTermToken t.toRPN)

private lemma length_encCALTermToken_ite_mem {t : CALArrayTerm} {cond : QFLIAFormula}
    (h : (.ite cond : CALTermToken) ∈ t.toRPN) :
    (encQFLIA cond).length ≤ (encCALArrayTerm t).length :=
  le_trans (length_encCALTermToken_le_bounds (.ite cond))
    (length_le_encList_of_mem encCALTermToken h)

private lemma calNestedToken_bounds (tok : CALNestedToken) :
    tok.newCount ≤ (encCALNestedToken tok).length ∧
    (match tok with
     | .atom (.arrEq t₁ t₂) =>
         (encCALArrayTerm t₁).length ≤ (encCALNestedToken tok).length ∧
         (encCALArrayTerm t₂).length ≤ (encCALNestedToken tok).length
     | .atom (.readEq t idx val) =>
         (encCALArrayTerm t).length ≤ (encCALNestedToken tok).length ∧
         idx ≤ (encCALNestedToken tok).length ∧ val ≤ (encCALNestedToken tok).length
     | .atom (.idxEq p₁ p₂) =>
         p₁ ≤ (encCALNestedToken tok).length ∧ p₂ ≤ (encCALNestedToken tok).length
     | .atom (.elemIneq ineq) =>
         (encLinearIneq ineq).length ≤ (encCALNestedToken tok).length
      | _ => True) := by
  have hli : (encLinearIneq ⟨[], 0⟩).length ≤ 6 := by decide
  have ht0 : (encCALArrayTerm (.var 0)).length ≤ 30 := by decide
  cases tok with
  | tt => simp [CALNestedToken.newCount_tt]
  | ff => simp [CALNestedToken.newCount_ff]
  | not => simp [CALNestedToken.newCount_not]
  | and => simp [CALNestedToken.newCount_and]
  | or => simp [CALNestedToken.newCount_or]
  | atom a =>
    cases a with
    | arrEq t₁ t₂ =>
      have h1 := calArrayTerm_newCount_le_enc t₁
      have h2 := calArrayTerm_newCount_le_enc t₂
      simp only [CALNestedToken.newCount_atom, CALNestedAtom.newCount_arrEq,
        encCALNestedToken_apply, encCALNestedAtom_apply, length_encPair]
      omega
    | idxEq p₁ p₂ =>
      simp only [CALNestedToken.newCount_atom, CALNestedAtom.newCount_idxEq,
        encCALNestedToken_apply, encCALNestedAtom_apply, length_encPair, encUnary_apply,
        List.length_replicate]
      omega
    | readEq t idx val =>
      have h1 := calArrayTerm_newCount_le_enc t
      simp only [CALNestedToken.newCount_atom, CALNestedAtom.newCount_readEq,
        encCALNestedToken_apply, encCALNestedAtom_apply, length_encPair, encUnary_apply,
        List.length_replicate]
      omega
    | elemIneq ineq =>
      simp only [CALNestedToken.newCount_atom, CALNestedAtom.newCount_elemIneq,
        encCALNestedToken_apply, encCALNestedAtom_apply, length_encPair]
      omega

private lemma flattenTermRec_defs_length (n newTotal base : ℕ) (t : CALArrayTerm) :
    (flattenTermRec n newTotal base t).2.length = t.newCount := by
  induction t generalizing base with
  | var _ => rfl
  | const _ => rfl
  | write arr _ _ ih => rw [flattenTermRec_write, CALArrayTerm.newCount_write]; simp [ih]
  | smul _ t ih => rw [flattenTermRec_smul, CALArrayTerm.newCount_smul]; simp [ih]
  | add t₁ t₂ ih₁ ih₂ => rw [flattenTermRec_add, CALArrayTerm.newCount_add]; simp [ih₁, ih₂]; omega
  | sub t₁ t₂ ih₁ ih₂ => rw [flattenTermRec_sub, CALArrayTerm.newCount_sub]; simp [ih₁, ih₂]; omega
  | ite _ t₁ t₂ ih₁ ih₂ =>
    rw [flattenTermRec_ite, CALArrayTerm.newCount_ite]; simp [ih₁, ih₂]; omega

private lemma length_encCALToken_le_bounds (tok : CALToken) (M Ltok : ℕ)
    (harr : ∀ a₁ a₂, tok = .atom (.arrEq a₁ a₂) → a₁ ≤ M ∧ a₂ ≤ M)
    (hidx : ∀ p₁ p₂, tok = .atom (.idxEq p₁ p₂) → p₁ ≤ Ltok ∧ p₂ ≤ Ltok)
    (hread : ∀ a idx val, tok = .atom (.readEq a idx val) → a ≤ M ∧ idx ≤ Ltok ∧ val ≤ Ltok)
    (helem : ∀ ineq, tok = .atom (.elemIneq ineq) → (encLinearIneq ineq).length ≤ Ltok)
    (hLM : Ltok ≤ M) :
    (encCALToken tok).length ≤ 20 * M + 60 := by
  have hli : (encLinearIneq ⟨[], 0⟩).length ≤ 6 := by decide
  cases tok with
  | tt =>
    have h0 : (encCALToken .tt).length ≤ 60 := by decide
    omega
  | ff =>
    have h0 : (encCALToken .ff).length ≤ 60 := by decide
    omega
  | not =>
    have h0 : (encCALToken .not).length ≤ 60 := by decide
    omega
  | and =>
    have h0 : (encCALToken .and).length ≤ 60 := by decide
    omega
  | or =>
    have h0 : (encCALToken .or).length ≤ 60 := by decide
    omega
  | atom a =>
    cases a with
    | arrEq a₁ a₂ =>
      obtain ⟨h1, h2⟩ := harr a₁ a₂ rfl
      simp only [encCALToken_apply, encCALAtom_apply, length_encPair, encUnary_apply,
        List.length_replicate]
      omega
    | idxEq p₁ p₂ =>
      obtain ⟨h1, h2⟩ := hidx p₁ p₂ rfl
      simp only [encCALToken_apply, encCALAtom_apply, length_encPair, encUnary_apply,
        List.length_replicate]
      omega
    | readEq a idx val =>
      obtain ⟨h1, h2, h3⟩ := hread a idx val rfl
      simp only [encCALToken_apply, encCALAtom_apply, length_encPair, encUnary_apply,
        List.length_replicate]
      omega
    | elemIneq ineq =>
      have h1 := helem ineq rfl
      simp only [encCALToken_apply, encCALAtom_apply, length_encPair, encUnary_apply,
        List.length_replicate]
      omega

private lemma flattenFormStep_bounds (n newTotal shiftBound newMax : ℕ)
    (toks : List CALNestedToken)
    (hshift : ∀ cond : QFLIAFormula,
      (encQFLIA cond).length ≤ (encList encCALNestedToken toks).length →
      (encQFLIA (shiftQFLIA n newTotal cond)).length ≤ shiftBound)
    (p : List CALNestedToken) (hnewMax : (p.map CALNestedToken.newCount).sum ≤ newMax)
    (hp : ∀ tok ∈ p, tok ∈ toks) :
    let st := p.foldl (flattenFormStep n newTotal) (n, [], [])
    let Ltoks := (encList encCALNestedToken toks).length
    let M := n + newMax + 2 * Ltoks
    st.1 = n + (p.map CALNestedToken.newCount).sum ∧
    st.2.1.length = (p.map CALNestedToken.newCount).sum ∧
    st.2.2.length = p.length ∧
    (∀ d ∈ st.2.1, (encCALArrDef d).length ≤
      1000 * (M + 2) ^ 2 + 10 * shiftBound + 2500) ∧
    (∀ tok' ∈ st.2.2, (encCALToken tok').length ≤ 20 * M + 60) := by
  induction p using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero, List.length_nil,
      List.not_mem_nil, false_implies, implies_true, and_self]
  | append_singleton pref tok ih =>
    have hnewPref : (pref.map CALNestedToken.newCount).sum ≤ newMax := by
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        at hnewMax
      omega
    have hprefMem : ∀ t ∈ pref, t ∈ toks := fun t ht => hp t (by simp [ht])
    obtain ⟨hn, hdlen, htoklen, hdefs, htoks⟩ := ih hnewPref hprefMem
    have htokMem : tok ∈ toks := hp tok (by simp)
    have htokEncLen : (encCALNestedToken tok).length ≤ (encList encCALNestedToken toks).length :=
      length_le_encList_of_mem encCALNestedToken htokMem
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton, List.length_append,
      List.length_singleton]
    set st := pref.foldl (flattenFormStep n newTotal) (n, [], [])
    set Ltoks := (encList encCALNestedToken toks).length
    set M := n + newMax + 2 * Ltoks
    have hLM : Ltoks ≤ M := by omega
    have hbTerm : ∀ (base : ℕ) (t : CALArrayTerm),
        base + t.newCount ≤ n + newMax →
        (encCALArrayTerm t).length ≤ Ltoks →
        let stT := t.toRPN.foldl (flattenTermStep n newTotal) (base, [], [])
        stT.1 = base + t.newCount ∧
        stT.2.1.length = t.newCount ∧
        stT.2.2.headD 0 ≤ M ∧
        (∀ d ∈ stT.2.1, (encCALArrDef d).length ≤
          1000 * (M + 2) ^ 2 + 10 * shiftBound + 2500) := by
      intro base t hbase htl
      have hfold : t.toRPN.foldl (flattenTermStep n newTotal) (base, [], []) =
          let res := flattenTermRec n newTotal base t
          (base + t.newCount, res.2 ++ [], [res.1]) := flattenTermRec_foldl n newTotal base t [] []
      have hshT : ∀ cond, (.ite cond : CALTermToken) ∈ t.toRPN →
          (encQFLIA (shiftQFLIA n newTotal cond)).length ≤ shiftBound := fun cond hc =>
        hshift cond (le_trans (length_encCALTermToken_ite_mem hc) htl)
      have htb := flattenTermStep_bounds n newTotal base t.toRPN shiftBound hshT t.toRPN
        (fun _ h => h)
      have htrpn : t.toRPN.length ≤ (encCALArrayTerm t).length :=
        length_le_length_encList encCALTermToken t.toRPN
      have hMterm : base + t.toRPN.length + (encList encCALTermToken t.toRPN).length ≤ M := by
        rw [← encCALArrayTerm_apply]
        omega
      refine ⟨by rw [hfold], ?_, ?_, ?_⟩
      · rw [hfold]
        dsimp only
        rw [List.append_nil, flattenTermRec_defs_length]
      · cases hstk : (t.toRPN.foldl (flattenTermStep n newTotal) (base, [], [])).2.2 with
        | nil => simp
        | cons a _ =>
          have ha := htb.2.2.2.1 a (by simp [hstk])
          exact le_trans ha hMterm
      · intro d hd
        refine (htb.2.2.2.2 d hd).trans ?_
        have hpow : (base + t.toRPN.length +
            (encList encCALTermToken t.toRPN).length + 2) ^ 2 ≤ (M + 2) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        nlinarith
    have hnull : ∀ (outTok : CALToken) (_ : (encCALToken outTok).length ≤ 60),
        (st.1 = n + ((pref.map CALNestedToken.newCount).sum + 0) ∧
          st.2.1.length = (pref.map CALNestedToken.newCount).sum + 0 ∧
          (outTok :: st.2.2).length = pref.length + 1 ∧
          (∀ d ∈ st.2.1, (encCALArrDef d).length ≤
            1000 * (M + 2) ^ 2 + 10 * shiftBound + 2500) ∧
          (∀ tok' ∈ outTok :: st.2.2, (encCALToken tok').length ≤ 20 * M + 60)) := by
      intro outTok h0
      refine ⟨by rw [Nat.add_zero]; exact hn, by rw [Nat.add_zero]; exact hdlen,
        by simp [htoklen], hdefs, ?_⟩
      intro tok' htok'
      simp only [List.mem_cons] at htok'
      rcases htok' with rfl | htok'
      · omega
      · exact htoks tok' htok'
    cases tok with
    | tt =>
      rw [flattenFormStep_tt, CALNestedToken.newCount_tt]
      exact hnull .tt (by decide)
    | ff =>
      rw [flattenFormStep_ff, CALNestedToken.newCount_ff]
      exact hnull .ff (by decide)
    | not =>
      rw [flattenFormStep_not, CALNestedToken.newCount_not]
      exact hnull .not (by decide)
    | and =>
      rw [flattenFormStep_and, CALNestedToken.newCount_and]
      exact hnull .and (by decide)
    | or =>
      rw [flattenFormStep_or, CALNestedToken.newCount_or]
      exact hnull .or (by decide)
    | atom a =>
      have htb := (calNestedToken_bounds (.atom a)).2
      cases a with
      | idxEq p₁ p₂ =>
        rw [flattenFormStep_idxEq, CALNestedToken.newCount_atom, CALNestedAtom.newCount_idxEq,
          Nat.add_zero]
        refine ⟨hn, hdlen, by simp [htoklen], hdefs, ?_⟩
        intro tok' htok'
        simp only [List.mem_cons] at htok'
        rcases htok' with rfl | htok'
        · exact length_encCALToken_le_bounds (.atom (.idxEq p₁ p₂)) M Ltoks
            (fun _ _ h => by cases h)
            (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩)
            (fun _ _ _ h => by cases h) (fun _ h => by cases h) hLM
        · exact htoks tok' htok'
      | elemIneq ineq =>
        rw [flattenFormStep_elemIneq, CALNestedToken.newCount_atom,
          CALNestedAtom.newCount_elemIneq, Nat.add_zero]
        refine ⟨hn, hdlen, by simp [htoklen], hdefs, ?_⟩
        intro tok' htok'
        simp only [List.mem_cons] at htok'
        rcases htok' with rfl | htok'
        · exact length_encCALToken_le_bounds (.atom (.elemIneq ineq)) M Ltoks
            (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun _ _ _ h => by cases h)
            (fun _ h => by cases h; exact le_trans htb htokEncLen) hLM
        · exact htoks tok' htok'
      | readEq t idx val =>
        rw [flattenFormStep_readEq, CALNestedToken.newCount_atom, CALNestedAtom.newCount_readEq]
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          CALNestedToken.newCount_atom, CALNestedAtom.newCount_readEq] at hnewMax
        obtain ⟨ht1, htl, hhead, htdefs⟩ := hbTerm st.1 t (by omega) (le_trans htb.1 htokEncLen)
        refine ⟨by dsimp only; rw [ht1, hn]; omega,
          by dsimp only; simp [htl, hdlen]; omega, by simp; omega, ?_, ?_⟩
        · intro d hd
          dsimp only at hd
          simp only [List.mem_append] at hd
          rcases hd with hd | hd
          · exact htdefs d hd
          · exact hdefs d hd
        · intro tok' htok'
          dsimp only at htok'
          simp only [List.mem_cons] at htok'
          rcases htok' with rfl | htok'
          · exact length_encCALToken_le_bounds _ M Ltoks
              (fun _ _ h => by cases h) (fun _ _ h => by cases h)
              (fun _ _ _ h => by
                cases h
                exact ⟨hhead, le_trans htb.2.1 htokEncLen, le_trans htb.2.2 htokEncLen⟩)
              (fun _ h => by cases h) hLM
          · exact htoks tok' htok'
      | arrEq t₁ t₂ =>
        rw [flattenFormStep_arrEq, CALNestedToken.newCount_atom, CALNestedAtom.newCount_arrEq]
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          CALNestedToken.newCount_atom, CALNestedAtom.newCount_arrEq] at hnewMax
        obtain ⟨ht₂1, ht₂l, hhead₂, ht₂defs⟩ :=
          hbTerm st.1 t₂ (by omega) (le_trans htb.2 htokEncLen)
        set st₂ := t₂.toRPN.foldl (flattenTermStep n newTotal) (st.1, [], [])
        obtain ⟨ht₁1, ht₁l, hhead₁, ht₁defs⟩ :=
          hbTerm st₂.1 t₁ (by omega) (le_trans htb.1 htokEncLen)
        refine ⟨by dsimp only; rw [ht₁1, ht₂1, hn]; omega,
          by dsimp only; simp [ht₁l, ht₂l, hdlen]; omega, by simp; omega, ?_, ?_⟩
        · intro d hd
          dsimp only at hd
          simp only [List.mem_append] at hd
          rcases hd with (hd | hd) | hd
          · exact ht₁defs d hd
          · exact ht₂defs d hd
          · exact hdefs d hd
        · intro tok' htok'
          dsimp only at htok'
          simp only [List.mem_cons] at htok'
          rcases htok' with rfl | htok'
          · exact length_encCALToken_le_bounds _ M Ltoks
              (fun _ _ h => by cases h; exact ⟨hhead₁, hhead₂⟩)
              (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
              (fun _ h => by cases h) hLM
          · exact htoks tok' htok'

/-- **Polynomial-time computability of `flattenCAL` (`main.tex:165-167`)**. -/
theorem computableInPolyTime_flattenCAL :
    ComputableInPolyTime flattenCAL encCALNested encCAL := by
  have hU := computableInPolyTime_unpackCALNested
  have hn : ComputableInPolyTime CALNestedInstance.numArrays encCALNested encUnary :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp hU))
  have hm : ComputableInPolyTime CALNestedInstance.numIndices encCALNested encUnary :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp hU))
  have he : ComputableInPolyTime CALNestedInstance.numElems encCALNested encUnary :=
    (snd _ _).comp ((fst _ _).comp hU)
  have hmaps : ComputableInPolyTime CALNestedInstance.mapDefs encCALNested (encList encQFLIA) :=
    (fst _ _).comp ((snd _ _).comp hU)
  have hrpn : ComputableInPolyTime (fun I : CALNestedInstance => I.formula.toRPN)
      encCALNested (encList encCALNestedToken) :=
    (snd _ _).comp ((snd _ _).comp hU)
  have hnewTotal : ComputableInPolyTime (fun I : CALNestedInstance => I.formula.newCount)
      encCALNested encUnary :=
    computableInPolyTime_calNestedFormulaNewCount.comp
      (hrpn.of_enc_eq fun I => (encCALNestedFormula_apply I.formula).symm)
  let encFormSt := encPair encUnary (encPair (encList encCALArrDef) (encList encCALToken))
  obtain ⟨C₀, d₀, hC₀⟩ := (computableInPolyTime_shiftQFLIA.polyBounded_length).exists_le
  have hfoldForm : ComputableInPolyTime (fun I : CALNestedInstance =>
      I.formula.toRPN.foldl (flattenFormStep I.numArrays I.formula.newCount)
        (I.numArrays, [], [])) encCALNested encFormSt := by
    refine foldlWith (par := fun I : CALNestedInstance => (I.numArrays, I.formula.newCount))
      (list := fun I => I.formula.toRPN) (init := fun I => (I.numArrays, [], []))
      (step := fun par st tok => flattenFormStep par.1 par.2 st tok)
      (hn.prod hnewTotal) hrpn (hn.prod (const ([], []))) computableInPolyTime_flattenFormStep
      (B := fun I =>
        let L := (encCALNested I).length + 1
        let shB := C₀ * (7 * L + 12) ^ d₀
        let dBound := 1000 * (4 * L + 2) ^ 2 + 10 * shB + 2500
        10 * L + 2 * (2 * L * (2 * dBound + 1) + L * (2 * (80 * L + 60) + 1)) + 30)
      ?_ ?_
    · let Lf : CALNestedInstance → ℕ := fun I => (encCALNested I).length + 1
      have hL : PolyBounded (fun I => (encCALNested I).length) Lf :=
        PolyBounded.self.add (.const 1)
      have hsh : PolyBounded (fun I => (encCALNested I).length)
          (fun I => C₀ * (7 * Lf I + 12) ^ d₀) :=
        (PolyBounded.const C₀).mul
          ((((PolyBounded.const 7).mul hL).add (.const 12)).pow d₀)
      have hdB := ((PolyBounded.const 1000).mul
        ((((PolyBounded.const 4).mul hL).add (.const 2)).pow 2)).add
        ((PolyBounded.const 10).mul hsh) |>.add (.const 2500)
      have hb1 := ((PolyBounded.const 2).mul hL).mul
        (((PolyBounded.const 2).mul hdB).add (.const 1))
      have hb2 := hL.mul (((PolyBounded.const 2).mul
        (((PolyBounded.const 80).mul hL).add (.const 60))).add (.const 1))
      exact PolyBounded.add (((PolyBounded.const 10).mul hL).add
        ((PolyBounded.const 2).mul (hb1.add hb2))) (.const 30)
    · intro I i hi
      let L := (encCALNested I).length + 1
      have hI_n : I.numArrays ≤ (encCALNested I).length := by
        have h1l := length_le_encPair_left (encPair (encPair encUnary encUnary) encUnary)
          (encPair (encList encQFLIA) encCALNestedFormula)
          (((I.numArrays, I.numIndices), I.numElems), (I.mapDefs, I.formula))
        have h2 := length_le_encPair_left (encPair encUnary encUnary) encUnary
          ((I.numArrays, I.numIndices), I.numElems)
        have h3 := length_le_encPair_left encUnary encUnary (I.numArrays, I.numIndices)
        dsimp only at h1l h2 h3
        simp only [encUnary_apply, List.length_replicate] at h3
        rw [← encCALNested_apply] at h1l
        omega
      have hRPN_len :
          (encList encCALNestedToken I.formula.toRPN).length ≤ (encCALNested I).length := by
        have h1r := length_le_encPair_right (encPair (encPair encUnary encUnary) encUnary)
          (encPair (encList encQFLIA) encCALNestedFormula)
          (((I.numArrays, I.numIndices), I.numElems), (I.mapDefs, I.formula))
        have h2r := length_le_encPair_right (encList encQFLIA) encCALNestedFormula
          (I.mapDefs, I.formula)
        dsimp only at h1r h2r
        rw [← encCALNested_apply] at h1r
        rw [encCALNestedFormula_apply] at h2r
        exact le_trans h2r h1r
      have htokCount : I.formula.toRPN.length ≤ (encCALNested I).length :=
        le_trans (length_le_length_encList encCALNestedToken I.formula.toRPN) hRPN_len
      have hnewTotal_le : I.formula.newCount ≤ (encCALNested I).length := by
        rw [calNestedFormula_newCount_eq_rpn]
        have hsum : (I.formula.toRPN.map CALNestedToken.newCount).sum ≤
            (I.formula.toRPN.map fun tok => (encCALNestedToken tok).length).sum := by
          refine List.sum_le_sum fun tok _ => (calNestedToken_bounds tok).1
        exact hsum.trans
          ((sum_length_le_length_encList encCALNestedToken I.formula.toRPN).trans hRPN_len)
      have htakeNew : ((I.formula.toRPN.take i).map CALNestedToken.newCount).sum ≤
          I.formula.newCount := by
        rw [calNestedFormula_newCount_eq_rpn, List.map_take]
        calc ((I.formula.toRPN.map CALNestedToken.newCount).take i).sum
            ≤ ((I.formula.toRPN.map CALNestedToken.newCount).take i).sum +
              ((I.formula.toRPN.map CALNestedToken.newCount).drop i).sum := Nat.le_add_right _ _
          _ = (I.formula.toRPN.map CALNestedToken.newCount).sum := by
            rw [← List.sum_append, List.take_append_drop]
      let shB := C₀ * (7 * L + 12) ^ d₀
      have hshift : ∀ cond : QFLIAFormula,
          (encQFLIA cond).length ≤ (encList encCALNestedToken I.formula.toRPN).length →
          (encQFLIA (shiftQFLIA I.numArrays I.formula.newCount cond)).length ≤ shB := by
        intro cond hclen
        have hp : (encPair (encPair encUnary encUnary) encQFLIA
            ((I.numArrays, I.formula.newCount), cond)).length + 1 ≤ 7 * L + 12 := by
          simp only [length_encPair, encUnary_apply, List.length_replicate]
          dsimp only [L]
          omega
        exact (hC₀ ((I.numArrays, I.formula.newCount), cond)).trans
          (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left hp d₀))
      have hb := flattenFormStep_bounds I.numArrays I.formula.newCount shB I.formula.newCount
        I.formula.toRPN hshift (I.formula.toRPN.take i) htakeNew fun _ h => List.mem_of_mem_take h
      set st := (I.formula.toRPN.take i).foldl
        (flattenFormStep I.numArrays I.formula.newCount) (I.numArrays, [], [])
      have hM_le : I.numArrays + I.formula.newCount +
          2 * (encList encCALNestedToken I.formula.toRPN).length ≤ 4 * L := by
        dsimp only [L]; omega
      have hst1 : (encUnary st.1).length ≤ 2 * L + 1 := by
        simp only [encUnary_apply, List.length_replicate]
        dsimp only [L]
        omega
      let dBound := 1000 * (4 * L + 2) ^ 2 + 10 * shB + 2500
      have hdefs : (encList encCALArrDef st.2.1).length ≤ 2 * L * (2 * dBound + 1) := by
        refine (length_encList_le_const encCALArrDef st.2.1 dBound fun d hd => ?_).trans
          (Nat.mul_le_mul_right _ (by omega))
        exact (hb.2.2.2.1 d hd).trans (by
          have hpow : (I.numArrays + I.formula.newCount +
              2 * (encList encCALNestedToken I.formula.toRPN).length + 2) ^ 2 ≤
              (4 * L + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          dsimp only [dBound]
          nlinarith)
      have htoks : (encList encCALToken st.2.2).length ≤ L * (2 * (80 * L + 60) + 1) := by
        refine (length_encList_le_const encCALToken st.2.2 (80 * L + 60)
          fun tok' htok' => ?_).trans (Nat.mul_le_mul_right _ ?_)
        · exact (hb.2.2.2.2 tok' htok').trans (by omega)
        · rw [hb.2.2.1, List.length_take]
          dsimp only [L]
          omega
      dsimp only [encFormSt]
      simp only [length_encPair]
      dsimp only [dBound, shB, L] at hdefs htoks ⊢
      omega
  have mkMap : ComputableInPolyTime CALArrDef.mapPointwise encQFLIA encCALArrDef :=
    ((const 2).prod ((const ((0, 0), (0, 0))).prod id')).of_enc_eq fun spec =>
      (encCALArrDef_apply (.mapPointwise spec)).symm
  have hmapDefsFlat : ComputableInPolyTime (fun I : CALNestedInstance =>
      I.mapDefs.map fun spec =>
        CALArrDef.mapPointwise (shiftQFLIA I.numArrays I.formula.newCount spec))
      encCALNested (encList encCALArrDef) :=
    mapWithInput hmaps
      (mkMap.comp (computableInPolyTime_shiftQFLIA.comp
        (((hn.prod hnewTotal).comp (fst _ _)).prod (snd _ _))))
  have hflatDefsRev : ComputableInPolyTime (fun I : CALNestedInstance =>
      (flattenFormulaRec I.numArrays I.formula.newCount I.numArrays I.formula).2.reverse)
      encCALNested (encList encCALArrDef) :=
    nestedPolyOfEq ((listReverse encCALArrDef).comp ((fst _ _).comp ((snd _ _).comp hfoldForm)))
      fun I => by
        simp [flattenFormulaRec_foldl I.numArrays I.formula.newCount I.numArrays I.formula [] []]
  have hallDefs := (listAppend encCALArrDef).comp (hmapDefsFlat.prod hflatDefsRev)
  have hflatRPN : ComputableInPolyTime (fun I : CALNestedInstance =>
      (flattenFormulaRec I.numArrays I.formula.newCount I.numArrays I.formula).1.toRPN)
      encCALNested (encList encCALToken) :=
    nestedPolyOfEq ((listReverse encCALToken).comp ((snd _ _).comp ((snd _ _).comp hfoldForm)))
      fun I => by
        dsimp only [Function.comp_def]
        rw [flattenFormulaRec_foldl I.numArrays I.formula.newCount I.numArrays I.formula [] []]
        simp
  have hflatForm : ComputableInPolyTime (fun I : CALNestedInstance =>
      (flattenFormulaRec I.numArrays I.formula.newCount I.numArrays I.formula).1)
      encCALNested encCALFormula :=
    hflatRPN.of_enc_eq fun _ => (encCALFormula_apply _).symm
  have hmain : ComputableInPolyTime (fun I : CALNestedInstance =>
      ({ numArrays := I.numArrays + I.formula.newCount
         numIndices := I.numIndices
         numElems := I.numElems
         arrDefs :=
           (I.mapDefs.map fun spec =>
             CALArrDef.mapPointwise (shiftQFLIA I.numArrays I.formula.newCount spec)) ++
           (flattenFormulaRec I.numArrays I.formula.newCount I.numArrays I.formula).2.reverse
         formula := (flattenFormulaRec I.numArrays I.formula.newCount I.numArrays I.formula).1 } :
        CALInstance)) encCALNested encCAL :=
    (((((unary_add.comp (hn.prod hnewTotal)).prod hm).prod he).prod
      (hallDefs.prod hflatForm))).of_enc_eq fun _ => (encCAL_apply _).symm
  exact nestedPolyOfEq
    ((bool_not.comp computableInPolyTime_nestedWellFormed).ite (const unsatCAL) hmain)
    fun I => by rw [flattenCAL_eq]; dsimp only [Function.comp_def]

/-! ### 6. Section 3 Theorems 3–4 instantiated for nested CAL over `(ℕ, QFLIA)`
(`main.tex:165-171`) -/

/-- Direct polynomial-time flattening + translation of nested Combinatory Array Logic into
generalised powers with cardinalities `P((ℕ, LIA), ℕ)` (`main.tex:165-167`). -/
@[expose] def calNestedToGenPowerCard (I : CALNestedInstance) : GenPowerCardInstance :=
  calToGenPowerCard (flattenCAL I)

/-- **Section 3 Theorem 3 (`main.tex:165-167`, nested terms)**: Arbitrary quantifier-free
Combinatory Array Logic with nested `var`, `const`, `write`, `add`, `sub`, `smul`, and `ite`
terms reduces in polynomial time (preserving satisfiability) to `GenPowerCardSat` over
`P((ℕ, LIA), ℕ)`. -/
theorem calNestedToGenPowerCard_polyTime_reduction :
    PolyTimeReducible encCALNested encGenPowerCard CALNestedSat GenPowerCardSat :=
  ⟨calNestedToGenPowerCard,
   computableInPolyTime_calToGenPowerCard.comp computableInPolyTime_flattenCAL,
   fun I => (flattenCAL_sat_iff I).trans (calToGenPowerCard_sat_iff (flattenCAL I))⟩

/-- **Section 3 Theorems 3–4 (`main.tex:165-171`, nested terms)**: Satisfiability of
quantifier-free Combinatory Array Logic over `(ℕ, QFLIA)` with arbitrary nested combinators is
in `NP`. -/
theorem calNestedQF_mem_NP : CALNestedSat ∈ NP encCALNested :=
  calNestedToGenPowerCard_polyTime_reduction.mem_NP genPowerCard_mem_NP

/-- Non-degenerate intended-domain witness for `CALNestedSat` exercising all 7 `CALArrayTerm`
constructors (`var`, `const`, `write`, `add`, `sub`, `smul`, `ite`) together with `mapDefs`,
`arrEq`, `readEq`, `idxEq`, and `elemIneq`. -/
theorem calNestedSat_nondegenerate_witness :
    let t : CALArrayTerm :=
      .ite (.atom ⟨[1], 1⟩) (.const 0)
        (.sub (.add (.write (.const 0) 0 1) (.smul 2 (.var 0))) (.const 0))
    ({ numArrays := 2
       numIndices := 2
       numElems := 3
       mapDefs := [varEqConstQFLIA 0 3]
       formula :=
         .and (.not (.atom (.idxEq 0 1)))
           (.and (.atom (.arrEq t (.var 1)))
             (.and (.atom (.readEq t 0 2))
               (.and (.atom (.elemIneq ⟨[1, 0, 0], 2⟩))
                 (.and (.atom (.elemIneq ⟨[-1, 0, 0], -2⟩))
                   (.and (.atom (.elemIneq ⟨[0, 1, 0], 5⟩))
                     (.and (.atom (.elemIneq ⟨[0, -1, 0], -5⟩))
                       (.and (.atom (.elemIneq ⟨[0, 0, 1], 9⟩))
                         (.atom (.elemIneq ⟨[0, 0, -1], -9⟩))))))))) } :
      CALNestedInstance) ∈ CALNestedSat := by
  dsimp only
  refine ⟨by decide,
    fun j i => match j.1 with | 0 => 3 | _ => if i = 0 then 9 else 6,
    fun k => k.1,
    fun l => match l.1 with | 0 => 2 | 1 => 5 | _ => 9, ?_, ?_⟩
  · intro spec hspec i
    simp only [List.mem_singleton] at hspec
    subst hspec
    exact (varEqConstQFLIA_holds 0 (by decide) 3 _).mpr rfl
  · have hcond_gen : ∀ g : ℕ, QFLIAFormula.eval (QFLIAFormula.atom ⟨[1], 1⟩)
        (List.ofFn (appendFin (fun j : Fin 2 => (match j.1 with | 0 => 3 | _ => g : ℕ))
          (fun l : Fin 3 => match l.1 with | 0 => 2 | 1 => 5 | _ => 9))) = false := by
      intro g
      rw [← Bool.not_eq_true, QFLIAFormula.eval_ofFn_iff]
      simp only [QFLIAFormula.holds_atom, LinearIneq.holds_iff_sum_le]
      rw [Fin.sum_univ_succ]
      have htail : (∑ x : Fin 4, ([1] : List ℤ).getD x.succ 0 *
          ((appendFin (fun j : Fin 2 => (match j.1 with | 0 => 3 | _ => g : ℕ))
            (fun l : Fin 3 => match l.1 with | 0 => 2 | 1 => 5 | _ => 9) x.succ : ℕ) : ℤ)) =
          0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hzero : ([1] : List ℤ).getD x.succ 0 = 0 :=
          List.getD_eq_default _ _ (by simp)
        rw [hzero, zero_mul]
      rw [htail, add_zero]
      simp only [Fin.val_zero, List.getD_cons_zero, appendFin_apply,
        show (0 : ℕ) < 2 by decide, ↓reduceDIte, one_mul, not_le]
      omega
    refine ⟨?_, ?_, ⟨by decide, by decide, by decide, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨_, _, h⟩; simp at h
    · refine ⟨by decide, by decide, fun i => ?_⟩
      simp only [CALArrayTerm.eval_ite, CALArrayTerm.eval_sub, CALArrayTerm.eval_add,
        CALArrayTerm.eval_write, CALArrayTerm.eval_smul, CALArrayTerm.eval_var,
        CALArrayTerm.eval_const, hcond_gen (if i = 0 then 9 else 6), Bool.false_eq_true, ↓reduceIte,
        show (0 : ℕ) < 2 by decide, show (0 : ℕ) < 3 by decide,
        show (1 : ℕ) < 2 by decide, show (1 : ℕ) < 3 by decide, ↓reduceDIte]
      split_ifs <;> rfl
    · simp only [CALArrayTerm.eval_ite, CALArrayTerm.eval_sub, CALArrayTerm.eval_add,
        CALArrayTerm.eval_write, CALArrayTerm.eval_smul, CALArrayTerm.eval_var,
        CALArrayTerm.eval_const, show (0 : ℕ) < 2 by decide, show (0 : ℕ) < 3 by decide,
        show (1 : ℕ) < 3 by decide, ↓reduceDIte, reduceIte]
      rw [hcond_gen 9]
      decide
    all_goals
      dsimp only
      simp only [CALNestedFormula.holds_atom, CALNestedAtom.holds_elemIneq,
        LinearIneq.holds_iff_sum_le, Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two, List.getD_cons_zero, List.getD_cons_succ]
      omega

end

end Papers.arxiv_2311_06582
