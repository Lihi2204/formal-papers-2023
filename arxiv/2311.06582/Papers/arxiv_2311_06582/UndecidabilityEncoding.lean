module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
public import Mathlib.Computability.Halting
public import Papers.arxiv_2311_06582.SumsDecision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Encoding and Primcodable Infrastructure for Shared-Variable Generalised Powers (`main.tex:198`)

This module defines the shared-variable extension `GenPowerSumsFreeInstance` /
`GenPowerSumsFreeSat` of generalised powers with sums (Eq. 2, `main.tex:197-199` of Rodrigo Raya,
*Combinatory Array Logic with Sums*, `arXiv:2311.06582`), together with its canonical binary
encoding `encGenPowerSumsFree`, `Primcodable` instances for `LinearIneq`, `QFLIAFormula`,
`SetExpr`, and `GenPowerSumsFreeInstance`, and computability of `encGenPowerSumsFree`.

## Main definitions

* `GenPowerSumsFreeInstance`, `encGenPowerSumsFree`, `GenPowerSumsFreeSat`: generalised powers
  with sums extended by shared free variables `\overline{f}` (Eq. 2, `main.tex:198`).
* `intEquivSum`, `LinearIneq.equivTuple`, `QFLIAFormula.equivValidRPN`, `SetExpr.equivValidRPN`,
  `GenPowerSumsFreeInstance.equivTuple`: `Primcodable` equivalences for syntax trees and instances.

## Main results

* `computable_encGenPowerSumsFree`: computability of `encGenPowerSumsFree`.
* `primrec_qflia_of_toRPN`, `primrec_setExpr_of_toRPN`: RPN primitive-recursiveness constructors.
-/

open Finset Turing.MultiTapeTM

namespace Papers.arxiv_2311_06582

public section

/-! ### 1. Generalised powers with sums and shared free variables (Eq. 2, `main.tex:198`) -/

/-- An instance of the theory of generalised powers with sums allowing shared free variables
`\overline{f}` across the Boolean algebra formula, set interpretations, and summation filter
(Eq. 2, `main.tex:197-199`). -/
@[ext]
structure GenPowerSumsFreeInstance where
  /-- Number of natural-number arrays `c_0, …, c_{numArrays - 1} : ℕ → ℕ`. -/
  numArrays : ℕ
  /-- Number of shared free variables `f_0, …, f_{numFree - 1} : ℕ`. -/
  numFree : ℕ
  /-- Number of extra existential natural-number variables in `baFormula`. -/
  extraVars : ℕ
  /-- Set interpretations `φ_0, …, φ_{k-1}` on `(c(i), f)` (`numArrays + numFree` vars). -/
  setInterps : List QFLIAFormula
  /-- Multiset summation filter `φ_sum` on `(c(i), f)` (`numArrays + numFree` vars). -/
  sumFilter : QFLIAFormula
  /-- Set expressions `T_0, …, T_{q-1}` constrained to be finite with cardinality `|T_j|`. -/
  cardExprs : List SetExpr
  /-- Set inclusion predicates `E_j ⊆ F_j` (encoded as `0`/`1` indicators). -/
  inclusions : List (SetExpr × SetExpr)
  /-- Quantifier-free Presburger formula on `(cardVals ++ incVals ++ sumVec ++ f ++ extra)`. -/
  baFormula : QFLIAFormula
  deriving DecidableEq, Repr

/-- Canonical binary encoding of `GenPowerSumsFreeInstance`. -/
@[expose] def encGenPowerSumsFree : GenPowerSumsFreeInstance ↪ List Bool :=
  ⟨fun P =>
    encPair
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encList encQFLIA) encQFLIA))
      (encPair (encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr))) encQFLIA)
      ((((P.numArrays, (P.numFree, P.extraVars)), (P.setInterps, P.sumFilter)),
        ((P.cardExprs, P.inclusions), P.baFormula))),
    fun P₁ P₂ h => by
      have hp := (encPair _ _).injective h
      rcases P₁ with ⟨a1, b1, c1, d1, e1, f1, g1, h1⟩
      rcases P₂ with ⟨a2, b2, c2, d2, e2, f2, g2, h2⟩
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      rfl⟩

/-- Satisfiability of a `GenPowerSumsFreeInstance` (Eq. 2, `main.tex:197-199`). -/
@[expose] def GenPowerSumsFreeSat : Set GenPowerSumsFreeInstance :=
  {P | ∃ (c : ℕ → Fin P.numArrays → ℕ) (f : Fin P.numFree → ℕ)
      (σ : Fin P.numArrays → ℕ) (extra : Fin P.extraVars → ℕ),
    let S : ℕ → Set ℕ := fun r =>
      if hr : r < P.setInterps.length then
        {i : ℕ | (P.setInterps[r]).Holds (appendFin (c i) f)}
      else ∅
    (∀ T ∈ P.cardExprs, (T.evalSet S).Finite) ∧
    FinArraySum c (fun v => P.sumFilter.Holds (appendFin v f)) σ ∧
    let cardVals : List ℕ := P.cardExprs.map fun T => (T.evalSet S).ncard
    let incVals : List ℕ := P.inclusions.map fun ef =>
      by classical exact if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0
    P.baFormula.eval
      (cardVals ++ incVals ++ List.ofFn σ ++ List.ofFn f ++ List.ofFn extra) = true}

/-! ### 2. `Primcodable` instances and computability of `encGenPowerSumsFree` -/

/-- Signed-integer equivalence `ℤ ≃ ℕ ⊕ ℕ` (avoiding orphan `Primcodable ℤ`). -/
@[expose] def intEquivSum : ℤ ≃ ℕ ⊕ ℕ where
  toFun
    | .ofNat n => .inl n
    | .negSucc n => .inr n
  invFun
    | .inl n => .ofNat n
    | .inr n => .negSucc n
  left_inv z := by cases z <;> rfl
  right_inv s := by cases s <;> rfl

@[simp] theorem intEquivSum_ofNat (n : ℕ) : intEquivSum (n : ℤ) = .inl n := rfl
@[simp] theorem intEquivSum_negSucc (n : ℕ) : intEquivSum (Int.negSucc n) = .inr n := rfl
@[simp] theorem intEquivSum_symm_inl (n : ℕ) : intEquivSum.symm (.inl n) = (n : ℤ) := rfl
@[simp] theorem intEquivSum_symm_inr (n : ℕ) : intEquivSum.symm (.inr n) = Int.negSucc n := rfl

/-- Exact equivalence `LinearIneq ≃ List (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ)`. -/
@[expose] def LinearIneq.equivTuple : LinearIneq ≃ List (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ) where
  toFun a := (a.coeffs.map intEquivSum, intEquivSum a.rhs)
  invFun p := ⟨p.1.map intEquivSum.symm, intEquivSum.symm p.2⟩
  left_inv a := by
    cases a with | mk cs r =>
      simp [List.map_map]
  right_inv p := by
    cases p with | mk cs r =>
      simp [List.map_map]

@[simp] theorem LinearIneq.equivTuple_apply (a : LinearIneq) :
    LinearIneq.equivTuple a = (a.coeffs.map intEquivSum, intEquivSum a.rhs) := rfl

@[simp] theorem LinearIneq.equivTuple_symm_apply (p : List (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ)) :
    LinearIneq.equivTuple.symm p = ⟨p.1.map intEquivSum.symm, intEquivSum.symm p.2⟩ := rfl

/-- Scoped `Primcodable` instance for `LinearIneq` via `LinearIneq.equivTuple`. -/
scoped instance instPrimcodableLinearIneq : Primcodable LinearIneq :=
  Primcodable.ofEquiv _ LinearIneq.equivTuple

/-- Exact equivalence `QFLIAToken ≃ Fin 5 ⊕ LinearIneq`. -/
def QFLIAToken.equivSum : QFLIAToken ≃ Fin 5 ⊕ LinearIneq where
  toFun
    | .tt => .inl 0
    | .ff => .inl 1
    | .not => .inl 2
    | .and => .inl 3
    | .or => .inl 4
    | .atom a => .inr a
  invFun
    | .inl ⟨0, _⟩ => .tt
    | .inl ⟨1, _⟩ => .ff
    | .inl ⟨2, _⟩ => .not
    | .inl ⟨3, _⟩ => .and
    | .inl ⟨4, _⟩ => .or
    | .inr a => .atom a
  left_inv t := by cases t <;> rfl
  right_inv x := by
    rcases x with ⟨k, hk⟩ | a
    · interval_cases k <;> rfl
    · rfl

/-- Scoped `Primcodable` instance for `QFLIAToken` via `QFLIAToken.equivSum`. -/
scoped instance instPrimcodableQFLIAToken : Primcodable QFLIAToken :=
  Primcodable.ofEquiv _ QFLIAToken.equivSum

private def qfliaDepthStep (d : Option ℕ) (t : QFLIAToken) : Option ℕ :=
  match d, t with
  | none, _ => none
  | some n, .tt => some (n + 1)
  | some n, .ff => some (n + 1)
  | some n, .atom _ => some (n + 1)
  | some (n + 1), .not => some (n + 1)
  | some (n + 2), .and => some (n + 1)
  | some (n + 2), .or => some (n + 1)
  | _, _ => none

/-- Stack-depth validity predicate for reverse Polish notation `QFLIAFormula` token streams. -/
def isValidQFLIARPN (toks : List QFLIAToken) : Bool :=
  toks.foldl qfliaDepthStep (some 0) == some 1

private def qfliaParseStep (stk : Option (List QFLIAFormula)) (t : QFLIAToken) :
    Option (List QFLIAFormula) :=
  match stk, t with
  | none, _ => none
  | some s, .tt => some (.tt :: s)
  | some s, .ff => some (.ff :: s)
  | some s, .atom a => some (.atom a :: s)
  | some (ψ :: s), .not => some (.not ψ :: s)
  | some (ψ₁ :: ψ₂ :: s), .and => some (.and ψ₁ ψ₂ :: s)
  | some (ψ₁ :: ψ₂ :: s), .or => some (.or ψ₁ ψ₂ :: s)
  | _, _ => none

private lemma qfliaParseStep_length (stk : Option (List QFLIAFormula)) (t : QFLIAToken) :
    (qfliaParseStep stk t).map List.length = qfliaDepthStep (stk.map List.length) t := by
  cases stk with
  | none => rfl
  | some s =>
    cases t with
    | tt | ff | atom _ => rfl
    | not => cases s <;> rfl
    | and | or =>
      cases s with
      | nil => rfl
      | cons a s' => cases s' <;> rfl

private lemma qfliaParse_foldl_length (toks : List QFLIAToken) (stk : Option (List QFLIAFormula)) :
    (toks.foldl qfliaParseStep stk).map List.length =
      toks.foldl qfliaDepthStep (stk.map List.length) := by
  induction toks generalizing stk with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.foldl_cons, ih, qfliaParseStep_length]

private lemma qfliaParse_toRPN (φ : QFLIAFormula) (s : List QFLIAFormula) :
    φ.toRPN.foldl qfliaParseStep (some s) = some (φ :: s) := by
  induction φ generalizing s with
  | tt => rfl
  | ff => rfl
  | atom a => rfl
  | not ψ ih =>
    simp only [QFLIAFormula.toRPN_not, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih s]; rfl
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [QFLIAFormula.toRPN_and, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih₂ s, ih₁ (ψ₂ :: s)]; rfl
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [QFLIAFormula.toRPN_or, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih₂ s, ih₁ (ψ₂ :: s)]; rfl

private lemma qfliaParse_roundtrip (toks : List QFLIAToken) (s s' : List QFLIAFormula)
    (h : toks.foldl qfliaParseStep (some s) = some s') :
    s'.reverse.flatMap QFLIAFormula.toRPN = s.reverse.flatMap QFLIAFormula.toRPN ++ toks := by
  induction toks generalizing s with
  | nil => simp only [List.foldl_nil, Option.some.injEq] at h; subst h; simp
  | cons t rest ih =>
    simp only [List.foldl_cons] at h
    cases hst : qfliaParseStep (some s) t with
    | none =>
      rw [hst] at h
      have hnone : ∀ l : List QFLIAToken, l.foldl qfliaParseStep none = none := by
        intro l; induction l with | nil => rfl | cons _ _ ihl => exact ihl
      rw [hnone] at h; cases h
    | some s₁ =>
      rw [hst] at h
      rw [ih s₁ h]
      suffices hs₁ : s₁.reverse.flatMap QFLIAFormula.toRPN =
          s.reverse.flatMap QFLIAFormula.toRPN ++ [t] by
        rw [hs₁, List.append_assoc]; rfl
      cases t with
      | tt | ff | atom _ =>
        simp only [qfliaParseStep, Option.some.injEq] at hst
        subst hst
        simp
      | not =>
        cases s with
        | nil => simp [qfliaParseStep] at hst
        | cons ψ r =>
          simp only [qfliaParseStep, Option.some.injEq] at hst
          subst hst
          simp [List.append_assoc]
      | and =>
        cases s with
        | nil => simp [qfliaParseStep] at hst
        | cons ψ₁ r =>
          cases r with
          | nil => simp [qfliaParseStep] at hst
          | cons ψ₂ r' =>
            simp only [qfliaParseStep, Option.some.injEq] at hst
            subst hst
            simp [List.append_assoc]
      | or =>
        cases s with
        | nil => simp [qfliaParseStep] at hst
        | cons ψ₁ r =>
          cases r with
          | nil => simp [qfliaParseStep] at hst
          | cons ψ₂ r' =>
            simp only [qfliaParseStep, Option.some.injEq] at hst
            subst hst
            simp [List.append_assoc]

private lemma isValidQFLIARPN_toRPN (φ : QFLIAFormula) : isValidQFLIARPN φ.toRPN = true := by
  simp only [isValidQFLIARPN, beq_iff_eq]
  have h := qfliaParse_foldl_length φ.toRPN (some [])
  rw [qfliaParse_toRPN φ []] at h
  simpa using h.symm

/-- Primitive-recursiveness of the RPN validity predicate `isValidQFLIARPN`. -/
theorem primrec_isValidQFLIARPN : Primrec isValidQFLIARPN := by
  have hstep : Primrec₂ qfliaDepthStep := by
    have htag : Primrec (fun t : QFLIAToken =>
        match QFLIAToken.equivSum t with
        | .inl k => k.1
        | .inr _ => 5) :=
      (Primrec.sumCasesOn (Primrec.of_equiv (e := QFLIAToken.equivSum))
        (Primrec₂.mk (Primrec.fin_val.comp Primrec.snd))
        (Primrec₂.mk (Primrec.const 5))).of_eq fun t => by
        cases QFLIAToken.equivSum t <;> rfl
    have hopt : Primrec₂ (fun (d : Option ℕ) (tag : ℕ) =>
        match d with
        | none => none
        | some n =>
          if tag = 0 || tag = 1 || tag = 5 then some (n + 1)
          else if tag = 2 then (if n = 0 then none else some n)
          else if n < 2 then none else some (n - 1)) := by
      have hbody : Primrec₂ (fun (p : Option ℕ × ℕ) (n : ℕ) =>
          if p.2 = 0 || p.2 = 1 || p.2 = 5 then some (n + 1)
          else if p.2 = 2 then (if n = 0 then none else some n)
          else if n < 2 then none else some (n - 1)) := by
        refine Primrec₂.mk ?_
        have hn : Primrec (fun p : (Option ℕ × ℕ) × ℕ => p.2) := Primrec.snd
        have ht : Primrec (fun p : (Option ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
        have hc1 : Primrec (fun p : (Option ℕ × ℕ) × ℕ =>
            p.1.2 == 0 || p.1.2 == 1 || p.1.2 == 5) :=
          Primrec.or.comp
            (Primrec.or.comp
              ((Primrec.eq.comp ht (Primrec.const 0)).decide)
              ((Primrec.eq.comp ht (Primrec.const 1)).decide))
            ((Primrec.eq.comp ht (Primrec.const 5)).decide)
        have hc2 : Primrec (fun p : (Option ℕ × ℕ) × ℕ => p.1.2 == 2) :=
          (Primrec.eq.comp ht (Primrec.const 2)).decide
        have hn0 : Primrec (fun p : (Option ℕ × ℕ) × ℕ => p.2 == 0) :=
          (Primrec.eq.comp hn (Primrec.const 0)).decide
        have hn2 : Primrec (fun p : (Option ℕ × ℕ) × ℕ => decide (p.2 < 2)) :=
          (Primrec.nat_lt.comp hn (Primrec.const 2)).decide
        exact (Primrec.cond hc1
          (Primrec.option_some.comp (Primrec.succ.comp hn))
          (Primrec.cond hc2
            (Primrec.cond hn0 (Primrec.const none) (Primrec.option_some.comp hn))
            (Primrec.cond hn2 (Primrec.const none)
              (Primrec.option_some.comp (Primrec.nat_sub.comp hn (Primrec.const 1)))))).of_eq
          fun ⟨⟨_, t⟩, n⟩ => by
            simp only [Bool.cond_eq_ite, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact Primrec₂.mk ((Primrec.option_casesOn Primrec.fst (Primrec.const none) hbody).of_eq
        fun ⟨d, _⟩ => by cases d <;> rfl)
    exact (hopt.comp Primrec.fst (htag.comp Primrec.snd)).of_eq fun ⟨d, t⟩ => by
      cases d with
      | none => rfl
      | some n =>
        cases t with
        | tt | ff | atom _ => rfl
        | not => cases n <;> rfl
        | and | or =>
          cases n with
          | zero => rfl
          | succ m => cases m <;> rfl
  have hfold : Primrec (fun toks : List QFLIAToken => toks.foldl qfliaDepthStep (some 0)) :=
    Primrec.list_foldl Primrec.id (Primrec.const (some 0))
      (hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact ((Primrec.eq.comp hfold (Primrec.const (some 1))).decide).of_eq fun toks => by
    simp only [isValidQFLIARPN]
    cases toks.foldl qfliaDepthStep (some 0) with
    | none => rfl
    | some m => by_cases hm : m = 1 <;> simp [hm]

/-- Exact equivalence between `QFLIAFormula` and valid RPN token lists. -/
def QFLIAFormula.equivValidRPN :
    QFLIAFormula ≃ { toks : List QFLIAToken // isValidQFLIARPN toks = true } where
  toFun φ := ⟨φ.toRPN, isValidQFLIARPN_toRPN φ⟩
  invFun s :=
    match s.1.foldl qfliaParseStep (some []) with
    | some [φ] => φ
    | _ => .tt
  left_inv φ := by simp [qfliaParse_toRPN]
  right_inv s := by
    ext1
    have hv : s.1.foldl qfliaDepthStep (some 0) = some 1 := by
      simpa [isValidQFLIARPN] using s.2
    have hlen := qfliaParse_foldl_length s.1 (some [])
    simp only [Option.map_some, List.length_nil, hv] at hlen
    cases hp : s.1.foldl qfliaParseStep (some []) with
    | none => simp [hp] at hlen
    | some stk =>
      rw [hp] at hlen
      simp only [Option.map_some, Option.some.injEq] at hlen
      cases stk with
      | nil => simp at hlen
      | cons φ rest =>
        cases rest with
        | nil =>
          have hrt := qfliaParse_roundtrip s.1 [] [φ] hp
          dsimp only
          rw [hp]
          simpa using hrt
        | cons _ _ => simp at hlen

/-- Local `Primcodable` instance on valid `QFLIAFormula` RPN token lists. -/
local instance instPrimcodableValidQFLIARPN :
    Primcodable { toks : List QFLIAToken // isValidQFLIARPN toks = true } :=
  Primcodable.subtype (PrimrecPred.of_eq
    (Primrec.eq.comp primrec_isValidQFLIARPN (Primrec.const true)) fun _ => Iff.rfl)

/-- Scoped `Primcodable` instance for `QFLIAFormula` via `QFLIAFormula.equivValidRPN`. -/
scoped instance instPrimcodableQFLIAFormula : Primcodable QFLIAFormula :=
  Primcodable.ofEquiv _ QFLIAFormula.equivValidRPN

theorem primrec_qflia_toRPN : Primrec QFLIAFormula.toRPN :=
  (Primrec.subtype_val.comp (Primrec.of_equiv (e := QFLIAFormula.equivValidRPN))).of_eq fun _ => rfl

/-- Exact equivalence `SetExprToken ≃ Fin 5 ⊕ ℕ`. -/
@[expose] def SetExprToken.equivSum : SetExprToken ≃ Fin 5 ⊕ ℕ where
  toFun
    | .empty => .inl 0
    | .univ => .inl 1
    | .compl => .inl 2
    | .union => .inl 3
    | .inter => .inl 4
    | .var j => .inr j
  invFun
    | .inl ⟨0, _⟩ => .empty
    | .inl ⟨1, _⟩ => .univ
    | .inl ⟨2, _⟩ => .compl
    | .inl ⟨3, _⟩ => .union
    | .inl ⟨4, _⟩ => .inter
    | .inr j => .var j
  left_inv t := by cases t <;> rfl
  right_inv x := by
    rcases x with ⟨k, hk⟩ | j
    · interval_cases k <;> rfl
    · rfl

/-- Scoped `Primcodable` instance for `SetExprToken` via `SetExprToken.equivSum`. -/
scoped instance instPrimcodableSetExprToken : Primcodable SetExprToken :=
  Primcodable.ofEquiv _ SetExprToken.equivSum

private def setDepthStep (d : Option ℕ) (t : SetExprToken) : Option ℕ :=
  match d, t with
  | none, _ => none
  | some n, .empty => some (n + 1)
  | some n, .univ => some (n + 1)
  | some n, .var _ => some (n + 1)
  | some (n + 1), .compl => some (n + 1)
  | some (n + 2), .union => some (n + 1)
  | some (n + 2), .inter => some (n + 1)
  | _, _ => none

/-- Stack-depth validity predicate for reverse Polish notation `SetExpr` token streams. -/
def isValidSetRPN (toks : List SetExprToken) : Bool :=
  toks.foldl setDepthStep (some 0) == some 1

private def setParseStep (stk : Option (List SetExpr)) (t : SetExprToken) :
    Option (List SetExpr) :=
  match stk, t with
  | none, _ => none
  | some s, .empty => some (.empty :: s)
  | some s, .univ => some (.univ :: s)
  | some s, .var j => some (.var j :: s)
  | some (e :: s), .compl => some (.compl e :: s)
  | some (e₁ :: e₂ :: s), .union => some (.union e₁ e₂ :: s)
  | some (e₁ :: e₂ :: s), .inter => some (.inter e₁ e₂ :: s)
  | _, _ => none

private lemma setParseStep_length (stk : Option (List SetExpr)) (t : SetExprToken) :
    (setParseStep stk t).map List.length = setDepthStep (stk.map List.length) t := by
  cases stk with
  | none => rfl
  | some s =>
    cases t with
    | empty | univ | var _ => rfl
    | compl => cases s <;> rfl
    | union | inter =>
      cases s with
      | nil => rfl
      | cons a s' => cases s' <;> rfl

private lemma setParse_foldl_length (toks : List SetExprToken) (stk : Option (List SetExpr)) :
    (toks.foldl setParseStep stk).map List.length =
      toks.foldl setDepthStep (stk.map List.length) := by
  induction toks generalizing stk with
  | nil => rfl
  | cons t rest ih => simp only [List.foldl_cons, ih, setParseStep_length]

private lemma setParse_toRPN (e : SetExpr) (s : List SetExpr) :
    e.toRPN.foldl setParseStep (some s) = some (e :: s) := by
  induction e generalizing s with
  | empty => rfl
  | univ => rfl
  | var j => rfl
  | compl e₁ ih =>
    simp only [SetExpr.toRPN_compl, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih s]; rfl
  | union e₁ e₂ ih₁ ih₂ =>
    simp only [SetExpr.toRPN_union, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih₂ s, ih₁ (e₂ :: s)]; rfl
  | inter e₁ e₂ ih₁ ih₂ =>
    simp only [SetExpr.toRPN_inter, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih₂ s, ih₁ (e₂ :: s)]; rfl

private lemma setParse_roundtrip (toks : List SetExprToken) (s s' : List SetExpr)
    (h : toks.foldl setParseStep (some s) = some s') :
    s'.reverse.flatMap SetExpr.toRPN = s.reverse.flatMap SetExpr.toRPN ++ toks := by
  induction toks generalizing s with
  | nil => simp only [List.foldl_nil, Option.some.injEq] at h; subst h; simp
  | cons t rest ih =>
    simp only [List.foldl_cons] at h
    cases hst : setParseStep (some s) t with
    | none =>
      rw [hst] at h
      have hnone : ∀ l : List SetExprToken, l.foldl setParseStep none = none := by
        intro l; induction l with | nil => rfl | cons _ _ ihl => exact ihl
      rw [hnone] at h; cases h
    | some s₁ =>
      rw [hst] at h
      rw [ih s₁ h]
      suffices hs₁ : s₁.reverse.flatMap SetExpr.toRPN =
          s.reverse.flatMap SetExpr.toRPN ++ [t] by
        rw [hs₁, List.append_assoc]; rfl
      cases t with
      | empty | univ | var _ =>
        simp only [setParseStep, Option.some.injEq] at hst
        subst hst
        simp
      | compl =>
        cases s with
        | nil => simp [setParseStep] at hst
        | cons e r =>
          simp only [setParseStep, Option.some.injEq] at hst
          subst hst
          simp [List.append_assoc]
      | union =>
        cases s with
        | nil => simp [setParseStep] at hst
        | cons e₁ r =>
          cases r with
          | nil => simp [setParseStep] at hst
          | cons e₂ r' =>
            simp only [setParseStep, Option.some.injEq] at hst
            subst hst
            simp [List.append_assoc]
      | inter =>
        cases s with
        | nil => simp [setParseStep] at hst
        | cons e₁ r =>
          cases r with
          | nil => simp [setParseStep] at hst
          | cons e₂ r' =>
            simp only [setParseStep, Option.some.injEq] at hst
            subst hst
            simp [List.append_assoc]

private lemma isValidSetRPN_toRPN (e : SetExpr) : isValidSetRPN e.toRPN = true := by
  simp only [isValidSetRPN, beq_iff_eq]
  have h := setParse_foldl_length e.toRPN (some [])
  rw [setParse_toRPN e []] at h
  simpa using h.symm

/-- Primitive-recursiveness of the RPN validity predicate `isValidSetRPN`. -/
theorem primrec_isValidSetRPN : Primrec isValidSetRPN := by
  have hstep : Primrec₂ setDepthStep := by
    have htag : Primrec (fun t : SetExprToken =>
        match SetExprToken.equivSum t with
        | .inl k => k.1
        | .inr _ => 5) :=
      (Primrec.sumCasesOn (Primrec.of_equiv (e := SetExprToken.equivSum))
        (Primrec₂.mk (Primrec.fin_val.comp Primrec.snd))
        (Primrec₂.mk (Primrec.const 5))).of_eq fun t => by
        cases SetExprToken.equivSum t <;> rfl
    have hopt : Primrec₂ (fun (d : Option ℕ) (tag : ℕ) =>
        match d with
        | none => none
        | some n =>
          if tag = 0 || tag = 1 || tag = 5 then some (n + 1)
          else if tag = 2 then (if n = 0 then none else some n)
          else if n < 2 then none else some (n - 1)) := by
      have hbody : Primrec₂ (fun (p : Option ℕ × ℕ) (n : ℕ) =>
          if p.2 = 0 || p.2 = 1 || p.2 = 5 then some (n + 1)
          else if p.2 = 2 then (if n = 0 then none else some n)
          else if n < 2 then none else some (n - 1)) := by
        refine Primrec₂.mk ?_
        have hn : Primrec (fun p : (Option ℕ × ℕ) × ℕ => p.2) := Primrec.snd
        have ht : Primrec (fun p : (Option ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
        have hc1 : Primrec (fun p : (Option ℕ × ℕ) × ℕ =>
            p.1.2 == 0 || p.1.2 == 1 || p.1.2 == 5) :=
          Primrec.or.comp
            (Primrec.or.comp
              ((Primrec.eq.comp ht (Primrec.const 0)).decide)
              ((Primrec.eq.comp ht (Primrec.const 1)).decide))
            ((Primrec.eq.comp ht (Primrec.const 5)).decide)
        have hc2 : Primrec (fun p : (Option ℕ × ℕ) × ℕ => p.1.2 == 2) :=
          (Primrec.eq.comp ht (Primrec.const 2)).decide
        have hn0 : Primrec (fun p : (Option ℕ × ℕ) × ℕ => p.2 == 0) :=
          (Primrec.eq.comp hn (Primrec.const 0)).decide
        have hn2 : Primrec (fun p : (Option ℕ × ℕ) × ℕ => decide (p.2 < 2)) :=
          (Primrec.nat_lt.comp hn (Primrec.const 2)).decide
        exact (Primrec.cond hc1
          (Primrec.option_some.comp (Primrec.succ.comp hn))
          (Primrec.cond hc2
            (Primrec.cond hn0 (Primrec.const none) (Primrec.option_some.comp hn))
            (Primrec.cond hn2 (Primrec.const none)
              (Primrec.option_some.comp (Primrec.nat_sub.comp hn (Primrec.const 1)))))).of_eq
          fun ⟨⟨_, t⟩, n⟩ => by
            simp only [Bool.cond_eq_ite, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact Primrec₂.mk ((Primrec.option_casesOn Primrec.fst (Primrec.const none) hbody).of_eq
        fun ⟨d, _⟩ => by cases d <;> rfl)
    exact (hopt.comp Primrec.fst (htag.comp Primrec.snd)).of_eq fun ⟨d, t⟩ => by
      cases d with
      | none => rfl
      | some n =>
        cases t with
        | empty | univ | var _ => rfl
        | compl => cases n <;> rfl
        | union | inter =>
          cases n with
          | zero => rfl
          | succ m => cases m <;> rfl
  have hfold : Primrec (fun toks : List SetExprToken => toks.foldl setDepthStep (some 0)) :=
    Primrec.list_foldl Primrec.id (Primrec.const (some 0))
      (hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact ((Primrec.eq.comp hfold (Primrec.const (some 1))).decide).of_eq fun toks => by
    simp only [isValidSetRPN]
    cases toks.foldl setDepthStep (some 0) with
    | none => rfl
    | some m => by_cases hm : m = 1 <;> simp [hm]

/-- Exact equivalence between `SetExpr` and valid RPN token lists. -/
def SetExpr.equivValidRPN :
    SetExpr ≃ { toks : List SetExprToken // isValidSetRPN toks = true } where
  toFun e := ⟨e.toRPN, isValidSetRPN_toRPN e⟩
  invFun s :=
    match s.1.foldl setParseStep (some []) with
    | some [e] => e
    | _ => .empty
  left_inv e := by simp [setParse_toRPN]
  right_inv s := by
    ext1
    have hv : s.1.foldl setDepthStep (some 0) = some 1 := by
      simpa [isValidSetRPN] using s.2
    have hlen := setParse_foldl_length s.1 (some [])
    simp only [Option.map_some, List.length_nil, hv] at hlen
    cases hp : s.1.foldl setParseStep (some []) with
    | none => simp [hp] at hlen
    | some stk =>
      rw [hp] at hlen
      simp only [Option.map_some, Option.some.injEq] at hlen
      cases stk with
      | nil => simp at hlen
      | cons e rest =>
        cases rest with
        | nil =>
          have hrt := setParse_roundtrip s.1 [] [e] hp
          dsimp only
          rw [hp]
          simpa using hrt
        | cons _ _ => simp at hlen

/-- Local `Primcodable` instance on valid `SetExpr` RPN token lists. -/
local instance instPrimcodableValidSetRPN :
    Primcodable { toks : List SetExprToken // isValidSetRPN toks = true } :=
  Primcodable.subtype (PrimrecPred.of_eq
    (Primrec.eq.comp primrec_isValidSetRPN (Primrec.const true)) fun _ => Iff.rfl)

/-- Scoped `Primcodable` instance for `SetExpr` via `SetExpr.equivValidRPN`. -/
scoped instance instPrimcodableSetExpr : Primcodable SetExpr :=
  Primcodable.ofEquiv _ SetExpr.equivValidRPN

theorem primrec_setExpr_toRPN : Primrec SetExpr.toRPN :=
  (Primrec.subtype_val.comp (Primrec.of_equiv (e := SetExpr.equivValidRPN))).of_eq fun _ => rfl

/-- Exact tuple equivalence for `GenPowerSumsFreeInstance`. -/
@[expose] def GenPowerSumsFreeInstance.equivTuple :
    GenPowerSumsFreeInstance ≃
      ((ℕ × ℕ × ℕ) × (List QFLIAFormula × QFLIAFormula)) ×
      ((List SetExpr × List (SetExpr × SetExpr)) × QFLIAFormula) where
  toFun P :=
    (((P.numArrays, P.numFree, P.extraVars), (P.setInterps, P.sumFilter)),
      ((P.cardExprs, P.inclusions), P.baFormula))
  invFun p :=
    ⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2, p.1.2.1, p.1.2.2, p.2.1.1, p.2.1.2, p.2.2⟩
  left_inv P := by cases P; rfl
  right_inv _ := rfl

/-- Scoped `Primcodable` instance for `GenPowerSumsFreeInstance` via
`GenPowerSumsFreeInstance.equivTuple`. -/
scoped instance instPrimcodableGenPowerSumsFreeInstance : Primcodable GenPowerSumsFreeInstance :=
  Primcodable.ofEquiv _ GenPowerSumsFreeInstance.equivTuple

private lemma nat_bits_step_inv (m : ℕ) :
    ∀ (k : ℕ) (acc : List Bool), m ≤ k →
      ((fun p : ℕ × List Bool =>
          if p.1 = 0 then p else (p.1 / 2, decide (p.1 % 2 = 1) :: p.2))^[k] (m, acc)).2.reverse =
        acc.reverse ++ m.bits := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k acc hmk
    rcases eq_or_ne m 0 with rfl | hm0
    · have hfix : ∀ t : ℕ,
          (fun p : ℕ × List Bool =>
            if p.1 = 0 then p else (p.1 / 2, decide (p.1 % 2 = 1) :: p.2))^[t] (0, acc) =
            (0, acc) := by
        intro t; induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply', iht]; simp
      rw [hfix k]; simp
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      simp only [hm0, ↓reduceIte]
      have hdiv_lt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by omega)
      have hdiv_le : m / 2 ≤ k' := by omega
      rw [ih (m / 2) hdiv_lt k' (decide (m % 2 = 1) :: acc) hdiv_le]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      have hbits : m.bits = decide (m % 2 = 1) :: (m / 2).bits := by
        rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
        · have hq : m / 2 ≠ 0 := by omega
          have hmeq : m = 2 * (m / 2) := by omega
          conv_lhs => rw [hmeq]
          rw [Nat.bit0_bits _ hq]; simp [hm2]
        · have hmeq : m = 2 * (m / 2) + 1 := by omega
          conv_lhs => rw [hmeq]
          rw [Nat.bit1_bits]; simp [hm2]
      rw [hbits]

private theorem primrec_nat_bits : Primrec Nat.bits := by
  let step : ℕ × List Bool → ℕ × List Bool := fun p =>
    if p.1 = 0 then p else (p.1 / 2, decide (p.1 % 2 = 1) :: p.2)
  have hstep : Primrec step :=
    (Primrec.cond ((Primrec.eq.comp Primrec.fst (Primrec.const 0)).decide)
      Primrec.id
      (Primrec.pair
        (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))
        (Primrec.list_cons.comp
          ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
            (Primrec.const 1)).decide)
          Primrec.snd))).of_eq fun p => by
      by_cases hp : p.1 = 0 <;> simp [step, hp]
  have hiter : Primrec (fun n : ℕ => (step^[n] (n, [])).2.reverse) :=
    Primrec.list_reverse.comp (Primrec.snd.comp
      (Primrec.nat_iterate Primrec.id (Primrec.pair Primrec.id (Primrec.const []))
        (hstep.comp Primrec.snd).to₂))
  exact hiter.of_eq fun n => by
    simpa [step] using nat_bits_step_inv n n [] le_rfl

private theorem primrec_frame : Primrec frame := by
  have hpair : Primrec (fun b : Bool => [true, b]) :=
    Primrec.list_cons.comp (Primrec.const true)
      (Primrec.list_cons.comp Primrec.id (Primrec.const []))
  exact (Primrec.list_append.comp
    (Primrec.list_flatMap Primrec.id (hpair.comp Primrec.snd).to₂)
    (Primrec.const [false])).of_eq fun _ => rfl

private theorem primrec_encPair {α β : Type} [Primcodable α] [Primcodable β]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (hA : Primrec encA) (hB : Primrec encB) : Primrec (encPair encA encB) :=
  (Primrec.list_append.comp (primrec_frame.comp (hA.comp Primrec.fst))
    (hB.comp Primrec.snd)).of_eq fun ⟨_, _⟩ => rfl

private theorem primrec_encList {α : Type} [Primcodable α] {enc : α ↪ List Bool}
    (henc : Primrec enc) : Primrec (encList enc) :=
  (Primrec.list_flatMap Primrec.id
    ((primrec_frame.comp henc).comp Primrec.snd).to₂).of_eq fun _ => rfl

private theorem primrec_encLinearIneq : Primrec encLinearIneq := by
  have hint : Primrec (fun s : ℕ ⊕ ℕ => encIntBin (intEquivSum.symm s)) := by
    have hinl : Primrec₂ (fun (_ : ℕ ⊕ ℕ) (n : ℕ) => false :: n.bits) :=
      Primrec₂.mk (Primrec.list_cons.comp (Primrec.const false) (primrec_nat_bits.comp Primrec.snd))
    have hinr : Primrec₂ (fun (_ : ℕ ⊕ ℕ) (n : ℕ) => true :: (n + 1).bits) :=
      Primrec₂.mk (Primrec.list_cons.comp (Primrec.const true)
        (primrec_nat_bits.comp (Primrec.succ.comp Primrec.snd)))
    exact (Primrec.sumCasesOn Primrec.id hinl hinr).of_eq fun s => by
      cases s with
      | inl n => simp [intEquivSum]
      | inr n => simp [intEquivSum]
  have hpair : Primrec (fun p : List (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ) =>
      encPair (encList ⟨fun s => encIntBin (intEquivSum.symm s),
        fun _ _ h => intEquivSum.symm.injective (encIntBin.injective h)⟩)
        ⟨fun s => encIntBin (intEquivSum.symm s),
        fun _ _ h => intEquivSum.symm.injective (encIntBin.injective h)⟩ p) :=
    primrec_encPair (primrec_encList hint) hint
  exact (hpair.comp (Primrec.of_equiv (e := LinearIneq.equivTuple))).of_eq fun a => by
    change encPair _ _ (a.coeffs.map intEquivSum, intEquivSum a.rhs) =
      encPair (encList encIntBin) encIntBin (a.coeffs, a.rhs)
    simp only [encPair_apply, encList, Function.Embedding.coeFn_mk, Function.comp_def,
      List.flatMap_map]
    simp

private theorem primrec_encQFLIA : Primrec encQFLIA := by
  have htok : Primrec encQFLIAToken := by
    have hpair_fn : Primrec (fun t : QFLIAToken =>
        match t with
        | .tt => (0, (⟨[], 0⟩ : LinearIneq))
        | .ff => (1, ⟨[], 0⟩)
        | .not => (2, ⟨[], 0⟩)
        | .and => (3, ⟨[], 0⟩)
        | .or => (4, ⟨[], 0⟩)
        | .atom a => (5, a)) := by
      have hinl : Primrec₂ (fun (_ : QFLIAToken) (k : Fin 5) =>
          (k.1, (⟨[], 0⟩ : LinearIneq))) :=
        Primrec₂.mk (Primrec.pair (Primrec.fin_val.comp Primrec.snd)
          (Primrec.const (⟨[], 0⟩ : LinearIneq)))
      have hinr : Primrec₂ (fun (_ : QFLIAToken) (a : LinearIneq) => (5, a)) :=
        Primrec₂.mk (Primrec.pair (Primrec.const 5) Primrec.snd)
      exact (Primrec.sumCasesOn (Primrec.of_equiv (e := QFLIAToken.equivSum)) hinl hinr).of_eq
        fun t => by cases t <;> rfl
    exact ((primrec_encPair primrec_encUnary primrec_encLinearIneq).comp hpair_fn).of_eq fun t => by
      cases t <;> rfl
  exact ((primrec_encList htok).comp primrec_qflia_toRPN).of_eq fun _ => rfl

private theorem primrec_encSetExpr : Primrec encSetExpr := by
  have htok : Primrec encSetExprToken := by
    have hpair_fn : Primrec setTokToPair := by
      have hinl : Primrec₂ (fun (_ : SetExprToken) (k : Fin 5) => (k.1, 0)) :=
        Primrec₂.mk (Primrec.pair (Primrec.fin_val.comp Primrec.snd) (Primrec.const 0))
      have hinr : Primrec₂ (fun (_ : SetExprToken) (j : ℕ) => (5, j)) :=
        Primrec₂.mk (Primrec.pair (Primrec.const 5) Primrec.snd)
      exact (Primrec.sumCasesOn (Primrec.of_equiv (e := SetExprToken.equivSum)) hinl hinr).of_eq
        fun t => by cases t <;> rfl
    exact ((primrec_encPair primrec_encUnary primrec_encUnary).comp hpair_fn).of_eq fun _ => rfl
  exact ((primrec_encList htok).comp primrec_setExpr_toRPN).of_eq fun _ => rfl

/-- The canonical binary encoding `encGenPowerSumsFree` is computable. -/
theorem computable_encGenPowerSumsFree : Computable encGenPowerSumsFree := by
  have htuple : Primrec
      (encPair
        (encPair (encPair encUnary (encPair encUnary encUnary))
          (encPair (encList encQFLIA) encQFLIA))
        (encPair (encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr)))
          encQFLIA)) :=
    primrec_encPair
      (primrec_encPair
        (primrec_encPair primrec_encUnary
          (primrec_encPair primrec_encUnary primrec_encUnary))
        (primrec_encPair (primrec_encList primrec_encQFLIA) primrec_encQFLIA))
      (primrec_encPair
        (primrec_encPair (primrec_encList primrec_encSetExpr)
          (primrec_encList (primrec_encPair primrec_encSetExpr primrec_encSetExpr)))
        primrec_encQFLIA)
  exact ((htuple.comp (Primrec.of_equiv (e := GenPowerSumsFreeInstance.equivTuple))).of_eq
    fun _ => rfl).to_comp


theorem primrec_qflia_of_toRPN {α : Type} [Primcodable α] {f : α → QFLIAFormula}
    (h : Primrec fun a => (f a).toRPN) : Primrec f := by
  have hsub : Primrec (fun a => (⟨(f a).toRPN, isValidQFLIARPN_toRPN (f a)⟩ :
      { toks : List QFLIAToken // isValidQFLIARPN toks = true })) :=
    Primrec.subtype_mk h
  exact ((Primrec.of_equiv_symm (e := QFLIAFormula.equivValidRPN)).comp hsub).of_eq fun a => by
    exact QFLIAFormula.equivValidRPN.left_inv (f a)

theorem primrec_setExpr_of_toRPN {α : Type} [Primcodable α] {f : α → SetExpr}
    (h : Primrec fun a => (f a).toRPN) : Primrec f := by
  have hsub : Primrec (fun a => (⟨(f a).toRPN, isValidSetRPN_toRPN (f a)⟩ :
      { toks : List SetExprToken // isValidSetRPN toks = true })) :=
    Primrec.subtype_mk h
  exact ((Primrec.of_equiv_symm (e := SetExpr.equivValidRPN)).comp hsub).of_eq fun a => by
    exact SetExpr.equivValidRPN.left_inv (f a)

theorem primrec_linearIneq_mk_sum :
    Primrec₂ (fun (cs : List (ℕ ⊕ ℕ)) (r : ℕ ⊕ ℕ) => LinearIneq.equivTuple.symm (cs, r)) :=
  Primrec.of_equiv_symm.comp (Primrec.pair Primrec.fst Primrec.snd)

theorem primrec_qfliaToken_atom : Primrec QFLIAToken.atom :=
  (Primrec.of_equiv_symm (e := QFLIAToken.equivSum)).comp Primrec.sumInr


end

end Papers.arxiv_2311_06582
