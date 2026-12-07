module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Wils, Bart Jacobs, "Certifying C
   program correctness with respect to CH2O with VeriFast", arXiv:2308.15567,
   https://arxiv.org/abs/2308.15567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2308_15567.CoreCMem

/-!
# CH2O Core C Syntax, Typing, Expression Small-Step (`EStep`), and `RCStep`

This module formalizes the CH2O Core C syntax, static typing, expression small-step semantics
(`EStep`) with sequence-point locksets, and `ρ`-extended statement small-step semantics (`RCStep`)
targeted by Stefan Wils and Bart Jacobs, *"Certifying C program correctness with respect to CH2O
with VeriFast"* (`arXiv:2308.15567`), building on Robbert Krebbers's CH2O formalization of C11.

## Main definitions

- `CExpr`, `CStmt`, `CStmt.hasLabel`, `CStmt.hasCase`, `FunEnv`, `FunEnv.Valid`: Core C expressions,
  statements, and function environments `δ` with de Bruijn indexed local variables.
- `CExprTyped`, `CStmtTyped`: static typing predicates for Core C expressions and statements.
- `EStep`, `Lockset`: nondeterministic small-step expression semantics with sequence-point
  locksets.
- `ExprHole`, `StmtExprSlot`, `StmtCtxFrame`, `Focus`, `CState`, `RCStep`, `RCStepStar`,
  `rcStepLTS`: `ρ`-extended small-step operational semantics `Γ \ δ \ ρ ⊢_s S1 ⇒ S2` including
  `kIfL`/`kIfR` cross-branch `goto` frames, `switch`/`case` dispatch, and `eCall0`/`eCall1`
  function calls inspecting `Γ` and `δ`.
- `ch2oRsExecFuncCorrect`, `ch2oRsExecProgCorrect`: CH2O small-step function and program
  correctness predicates (`def:ch2o_rs.exec_func_correct`, `def:ch2o_rs.exec_prog_correct`).
-/

public section

namespace Papers.arxiv_2308_15567

/-! ### Core C Expressions, Statements, and Static Typing -/

/-- CH2O Core C expressions `expr K` (Krebbers Def 6.1.4; `main.tex:610`).
Local variables are referenced by de Bruijn index `eVar n` (evaluating to their address);
reading a local variable uses `eLoad (eVar n)`. -/
inductive CExpr : Type where
  | eVar : ℕ → CExpr
  | eVal : Val → CExpr
  | eLoad : CExpr → CExpr
  | eAssign : CExpr → CExpr → CExpr
  | eUnOp : CUnOp → CExpr → CExpr
  | eBinOp : CBinOp → CExpr → CExpr → CExpr
  | eCall0 : String → CExpr
  | eCall1 : String → CExpr → CExpr
  | eIf : CExpr → CExpr → CExpr → CExpr
  | eComma : CExpr → CExpr → CExpr
  | eCast : CType → CExpr → CExpr
  | eAbort : CExpr
  deriving DecidableEq, Repr

/-- CH2O Core C statements `stmt K` (Krebbers Def 6.2.2; `main.tex:610`). -/
inductive CStmt : Type where
  | sSkip : CStmt
  | sDo : CExpr → CStmt
  | sGoto : String → CStmt
  | sThrow : ℕ → CStmt
  | sReturn : Option CExpr → CStmt
  | sCase : Option ℤ → CStmt
  | sComp : CStmt → CStmt → CStmt
  | sLoop : CStmt → CStmt
  | sIf : CExpr → CStmt → CStmt → CStmt
  | sSwitch : CExpr → CStmt → CStmt
  | sCatch : CStmt → CStmt
  | sLabel : String → CStmt → CStmt
  | sLocal : CType → CStmt → CStmt
  deriving DecidableEq, Repr

/-- Check whether statement `s` contains a label definition `sLabel l _`. -/
@[simp] def CStmt.hasLabel (l : String) : CStmt → Bool
  | .sLabel l' s => (l == l') || s.hasLabel l
  | .sComp s1 s2 => s1.hasLabel l || s2.hasLabel l
  | .sLoop s => s.hasLabel l
  | .sIf _ s1 s2 => s1.hasLabel l || s2.hasLabel l
  | .sSwitch _ s => s.hasLabel l
  | .sCatch s => s.hasLabel l
  | .sLocal _ s => s.hasLabel l
  | _ => false

@[simp] theorem CStmt.hasLabel_sSkip (l : String) : CStmt.sSkip.hasLabel l = false := by rfl
@[simp] theorem CStmt.hasLabel_sDo (l : String) (e : CExpr) :
    (CStmt.sDo e).hasLabel l = false := by rfl
@[simp] theorem CStmt.hasLabel_sGoto (l l' : String) :
    (CStmt.sGoto l').hasLabel l = false := by rfl
@[simp] theorem CStmt.hasLabel_sThrow (l : String) (d : ℕ) :
    (CStmt.sThrow d).hasLabel l = false := by rfl
@[simp] theorem CStmt.hasLabel_sReturn (l : String) (e : Option CExpr) :
    (CStmt.sReturn e).hasLabel l = false := by rfl
@[simp] theorem CStmt.hasLabel_sCase (l : String) (c : Option ℤ) :
    (CStmt.sCase c).hasLabel l = false := by rfl
@[simp] theorem CStmt.hasLabel_sComp (l : String) (s1 s2 : CStmt) :
    (CStmt.sComp s1 s2).hasLabel l = (s1.hasLabel l || s2.hasLabel l) := by rfl
@[simp] theorem CStmt.hasLabel_sLoop (l : String) (s : CStmt) :
    (CStmt.sLoop s).hasLabel l = s.hasLabel l := by rfl
@[simp] theorem CStmt.hasLabel_sIf (l : String) (e : CExpr) (s1 s2 : CStmt) :
    (CStmt.sIf e s1 s2).hasLabel l = (s1.hasLabel l || s2.hasLabel l) := by rfl
@[simp] theorem CStmt.hasLabel_sSwitch (l : String) (e : CExpr) (s : CStmt) :
    (CStmt.sSwitch e s).hasLabel l = s.hasLabel l := by rfl
@[simp] theorem CStmt.hasLabel_sCatch (l : String) (s : CStmt) :
    (CStmt.sCatch s).hasLabel l = s.hasLabel l := by rfl
@[simp] theorem CStmt.hasLabel_sLabel (l l' : String) (s : CStmt) :
    (CStmt.sLabel l' s).hasLabel l = ((l == l') || s.hasLabel l) := by rfl
@[simp] theorem CStmt.hasLabel_sLocal (l : String) (τ : CType) (s : CStmt) :
    (CStmt.sLocal τ s).hasLabel l = s.hasLabel l := by rfl

/-- Check whether statement `s` directly contains a `sCase c` target (stopping at nested
`sSwitch` boundaries). -/
@[simp] def CStmt.hasCase (c : Option ℤ) : CStmt → Bool
  | .sCase c' => decide (c = c')
  | .sComp s1 s2 => s1.hasCase c || s2.hasCase c
  | .sLoop s => s.hasCase c
  | .sIf _ s1 s2 => s1.hasCase c || s2.hasCase c
  | .sCatch s => s.hasCase c
  | .sLabel _ s => s.hasCase c
  | .sLocal _ s => s.hasCase c
  | _ => false

/-- Shift all de Bruijn indices in a Core C expression `e` at or above cutoff `c` by `1`. -/
def CExpr.shift (c : ℕ) : CExpr → CExpr
  | .eVar n => .eVar (if c ≤ n then n + 1 else n)
  | .eVal v => .eVal v
  | .eLoad e => .eLoad (e.shift c)
  | .eAssign e1 e2 => .eAssign (e1.shift c) (e2.shift c)
  | .eUnOp op e => .eUnOp op (e.shift c)
  | .eBinOp op e1 e2 => .eBinOp op (e1.shift c) (e2.shift c)
  | .eCall0 f => .eCall0 f
  | .eCall1 f arg => .eCall1 f (arg.shift c)
  | .eIf e0 e1 e2 => .eIf (e0.shift c) (e1.shift c) (e2.shift c)
  | .eComma e1 e2 => .eComma (e1.shift c) (e2.shift c)
  | .eCast τ e => .eCast τ (e.shift c)
  | .eAbort => .eAbort

@[simp] theorem CExpr.shift_eVar (c n : ℕ) :
    (CExpr.eVar n).shift c = .eVar (if c ≤ n then n + 1 else n) := by rfl

@[simp] theorem CExpr.shift_eVal (c : ℕ) (v : Val) :
    (CExpr.eVal v).shift c = .eVal v := by rfl

@[simp] theorem CExpr.shift_eLoad (c : ℕ) (e : CExpr) :
    (CExpr.eLoad e).shift c = .eLoad (e.shift c) := by rfl

@[simp] theorem CExpr.shift_eUnOp (c : ℕ) (op : CUnOp) (e : CExpr) :
    (CExpr.eUnOp op e).shift c = .eUnOp op (e.shift c) := by rfl

@[simp] theorem CExpr.shift_eBinOp (c : ℕ) (op : CBinOp) (e1 e2 : CExpr) :
    (CExpr.eBinOp op e1 e2).shift c = .eBinOp op (e1.shift c) (e2.shift c) := by rfl

/-- Core C function environment `δ` mapping function names to bodies
(Krebbers Def 6.2.5; `main.tex:766`). -/
abbrev FunEnv : Type := String → Option CStmt

/-- Static typing predicate for Core C expressions in a context of `n` `int` locals. -/
inductive CExprTyped (K : Arch) : ℕ → CExpr → Prop where
  | val {n : ℕ} {z : ℤ} : K.inRange z → CExprTyped K n (.eVal (.vInt z))
  | loadVar {n idx : ℕ} : idx < n → CExprTyped K n (.eLoad (.eVar idx))
  | assignVar {n idx : ℕ} {e : CExpr} :
      idx < n → CExprTyped K n e → CExprTyped K n (.eAssign (.eVar idx) e)
  | unOp {n : ℕ} {op : CUnOp} {e : CExpr} :
      CExprTyped K n e → CExprTyped K n (.eUnOp op e)
  | binOp {n : ℕ} {op : CBinOp} {e1 e2 : CExpr} :
      CExprTyped K n e1 → CExprTyped K n e2 → CExprTyped K n (.eBinOp op e1 e2)
  | ifExpr {n : ℕ} {e0 e1 e2 : CExpr} :
      CExprTyped K n e0 → CExprTyped K n e1 → CExprTyped K n e2 →
      CExprTyped K n (.eIf e0 e1 e2)
  | comma {n : ℕ} {e1 e2 : CExpr} :
      CExprTyped K n e1 → CExprTyped K n e2 → CExprTyped K n (.eComma e1 e2)
  | castInt {n : ℕ} {e : CExpr} :
      CExprTyped K n e → CExprTyped K n (.eCast .int e)

/-- Static typing predicate for Core C statements returning `int` (or diverging) in a context of
`n` `int` locals (corresponding to Krebbers Def 6.2.7; `main.tex:780`). -/
inductive CStmtTyped (K : Arch) : ℕ → CStmt → Prop where
  | skip {n : ℕ} : CStmtTyped K n .sSkip
  | doExpr {n : ℕ} {e : CExpr} : CExprTyped K n e → CStmtTyped K n (.sDo e)
  | goto {n : ℕ} {l : String} : CStmtTyped K n (.sGoto l)
  | throw {n d : ℕ} : CStmtTyped K n (.sThrow d)
  | ret {n : ℕ} {e : CExpr} : CExprTyped K n e → CStmtTyped K n (.sReturn (some e))
  | caseStmt {n : ℕ} {c : Option ℤ} : CStmtTyped K n (.sCase c)
  | comp {n : ℕ} {s1 s2 : CStmt} :
      CStmtTyped K n s1 → CStmtTyped K n s2 → CStmtTyped K n (.sComp s1 s2)
  | loop {n : ℕ} {s : CStmt} : CStmtTyped K n s → CStmtTyped K n (.sLoop s)
  | ifStmt {n : ℕ} {e : CExpr} {s1 s2 : CStmt} :
      CExprTyped K n e → CStmtTyped K n s1 → CStmtTyped K n s2 → CStmtTyped K n (.sIf e s1 s2)
  | switchStmt {n : ℕ} {e : CExpr} {s : CStmt} :
      CExprTyped K n e → CStmtTyped K n s → CStmtTyped K n (.sSwitch e s)
  | catchStmt {n : ℕ} {s : CStmt} : CStmtTyped K n s → CStmtTyped K n (.sCatch s)
  | labelStmt {n : ℕ} {l : String} {s : CStmt} :
      CStmtTyped K n s → CStmtTyped K n (.sLabel l s)
  | localInt {n : ℕ} {s : CStmt} : CStmtTyped K (n + 1) s → CStmtTyped K n (.sLocal .int s)

/-- Validity predicate `Γ ⊢ δ` on a Core C function environment `δ`
(Krebbers Def 6.2.9; `main.tex:780`). -/
def FunEnv.Valid (K : Arch) (Γ : TypeEnv) (δ : FunEnv) : Prop :=
  ∀ f s, δ f = some s → ∃ sig, Γ.funs f = some sig ∧ CStmtTyped K sig.params.length s

/-- Construct `FunEnv.Valid` pointwise. -/
theorem FunEnv.Valid.of_forall {K : Arch} {Γ : TypeEnv} {δ : FunEnv}
    (h : ∀ f s, δ f = some s → ∃ sig, Γ.funs f = some sig ∧ CStmtTyped K sig.params.length s) :
    FunEnv.Valid K Γ δ :=
  h

/-- Empty function environment. -/
def FunEnv.empty : FunEnv := fun _ => none

/-- The empty function environment is valid under any `Γ`. -/
theorem FunEnv.valid_empty (K : Arch) (Γ : TypeEnv) : FunEnv.Valid K Γ FunEnv.empty := by
  cases K
  intro f s h
  simp [FunEnv.empty] at h

/-! ### Core C Small-Step Expression Evaluation (`EStep`), Locksets, and `RCStep` -/

/-- Local variable stack `ρ` mapping de Bruijn indices to allocated heap addresses
(Krebbers Def 6.1.10; `main.tex:767`). -/
abbrev Stack : Type := List ℕ

/-- Sequence-point lockset: finite set of heap addresses written since the previous
sequence point (Krebbers Ch. 6). -/
abbrev Lockset : Type := Finset ℕ

/-- Small-step operational semantics `Γ \ ρ ⊢_e (e, m, Ω) ⇒ (e', m', Ω')` for Core C
expressions with nondeterministic subexpression evaluation order and sequence-point locksets
(Krebbers Def 6.1.12). -/
inductive EStep (K : Arch) (ρ : Stack) :
    CExpr × Mem × Lockset → CExpr × Mem × Lockset → Prop where
  | var {n a : ℕ} {m : Mem} {Ω : Lockset} :
      ρ[n]? = some a → EStep K ρ (.eVar n, m, Ω) (.eVal (.vPtr a), m, Ω)
  | loadCongr {e e' : CExpr} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K ρ (e, m, Ω) (e', m', Ω') → EStep K ρ (.eLoad e, m, Ω) (.eLoad e', m', Ω')
  | loadVal {a : ℕ} {v : Val} {m : Mem} {Ω : Lockset} :
      a ∉ Ω → m.cells a = some v → v.Defined K →
      EStep K ρ (.eLoad (.eVal (.vPtr a)), m, Ω) (.eVal v, m, Ω)
  | assignL {e1 e1' e2 : CExpr} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K ρ (e1, m, Ω) (e1', m', Ω') →
      EStep K ρ (.eAssign e1 e2, m, Ω) (.eAssign e1' e2, m', Ω')
  | assignR {e1 e2 e2' : CExpr} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K ρ (e2, m, Ω) (e2', m', Ω') →
      EStep K ρ (.eAssign e1 e2, m, Ω) (.eAssign e1 e2', m', Ω')
  | assignVal {a : ℕ} {v : Val} {m : Mem} {Ω : Lockset} :
      a ∉ Ω → m.cells a ≠ none → v.Defined K →
      EStep K ρ (.eAssign (.eVal (.vPtr a)) (.eVal v), m, Ω) (.eVal v, m.insert a v, insert a Ω)
  | unOpCongr {op : CUnOp} {e e' : CExpr} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K ρ (e, m, Ω) (e', m', Ω') → EStep K ρ (.eUnOp op e, m, Ω) (.eUnOp op e', m', Ω')
  | unOpVal {op : CUnOp} {z r : ℤ} {m : Mem} {Ω : Lockset} :
      evalCUnOp K op z = some r →
      EStep K ρ (.eUnOp op (.eVal (.vInt z)), m, Ω) (.eVal (.vInt r), m, Ω)
  | binOpCongrL {op : CBinOp} {e1 e1' e2 : CExpr} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K ρ (e1, m, Ω) (e1', m', Ω') →
      EStep K ρ (.eBinOp op e1 e2, m, Ω) (.eBinOp op e1' e2, m', Ω')
  | binOpCongrR {op : CBinOp} {e1 e2 e2' : CExpr} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K ρ (e2, m, Ω) (e2', m', Ω') →
      EStep K ρ (.eBinOp op e1 e2, m, Ω) (.eBinOp op e1 e2', m', Ω')
  | binOpVal {op : CBinOp} {z1 z2 r : ℤ} {m : Mem} {Ω : Lockset} :
      evalCBinOp K op z1 z2 = some r →
      EStep K ρ (.eBinOp op (.eVal (.vInt z1)) (.eVal (.vInt z2)), m, Ω) (.eVal (.vInt r), m, Ω)
  | call1Congr {f : String} {e e' : CExpr} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K ρ (e, m, Ω) (e', m', Ω') →
      EStep K ρ (.eCall1 f e, m, Ω) (.eCall1 f e', m', Ω')
  | ifCongr {e0 e0' e1 e2 : CExpr} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K ρ (e0, m, Ω) (e0', m', Ω') →
      EStep K ρ (.eIf e0 e1 e2, m, Ω) (.eIf e0' e1 e2, m', Ω')
  | ifTrue {z : ℤ} {e1 e2 : CExpr} {m : Mem} {Ω : Lockset} :
      K.inRange z → z ≠ 0 → EStep K ρ (.eIf (.eVal (.vInt z)) e1 e2, m, Ω) (e1, m, ∅)
  | ifFalse {e1 e2 : CExpr} {m : Mem} {Ω : Lockset} :
      EStep K ρ (.eIf (.eVal (.vInt 0)) e1 e2, m, Ω) (e2, m, ∅)
  | commaCongr {e1 e1' e2 : CExpr} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K ρ (e1, m, Ω) (e1', m', Ω') →
      EStep K ρ (.eComma e1 e2, m, Ω) (.eComma e1' e2, m', Ω')
  | commaVal {v : Val} {e2 : CExpr} {m : Mem} {Ω : Lockset} :
      EStep K ρ (.eComma (.eVal v) e2, m, Ω) (e2, m, ∅)
  | castCongr {τ : CType} {e e' : CExpr} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K ρ (e, m, Ω) (e', m', Ω') → EStep K ρ (.eCast τ e, m, Ω) (.eCast τ e', m', Ω')
  | castInt {z : ℤ} {m : Mem} {Ω : Lockset} :
      K.inRange z → EStep K ρ (.eCast .int (.eVal (.vInt z)), m, Ω) (.eVal (.vInt z), m, Ω)

/-- Values cannot take any expression step. -/
theorem not_eStep_eVal (K : Arch) (ρ : Stack) (v : Val) (m m' : Mem) (Ω Ω' : Lockset)
    (e' : CExpr) : ¬ EStep K ρ (.eVal v, m, Ω) (e', m', Ω') := by
  cases K
  intro h
  cases h

/-- Pure integer rvalue specification evaluator for side-effect-free Core C expressions in
`(K, ρ, m)`. Used as a reasoning bridge to `EStep` and `CH2OEval`. -/
def evalRVal (K : Arch) (ρ : Stack) (m : Mem) : CExpr → Option ℤ
  | .eVal (.vInt z) => if K.inRange z then some z else none
  | .eLoad (.eVar n) =>
    match ρ[n]? with
    | some a =>
      match m.cells a with
      | some (.vInt z) => if K.inRange z then some z else none
      | _ => none
    | none => none
  | .eLoad (.eVal (.vPtr a)) =>
    match m.cells a with
    | some (.vInt z) => if K.inRange z then some z else none
    | _ => none
  | .eUnOp op e =>
    match evalRVal K ρ m e with
    | some z => evalCUnOp K op z
    | none => none
  | .eBinOp op e1 e2 =>
    match evalRVal K ρ m e1, evalRVal K ρ m e2 with
    | some z1, some z2 => evalCBinOp K op z1 z2
    | _, _ => none
  | _ => none

/-- Every successful rvalue evaluation yields an in-range integer. -/
theorem evalRVal_inRange {K : Arch} {ρ : Stack} {m : Mem} {e : CExpr} {z : ℤ}
    (h : evalRVal K ρ m e = some z) : K.inRange z := by
  induction e generalizing z with
  | eVal v =>
    cases v with
    | vInt w =>
      simp only [evalRVal] at h
      split_ifs at h with hw
      cases h
      exact hw
    | vPtr _ | vIndet => simp [evalRVal] at h
  | eLoad e0 _ =>
    cases e0 with
    | eVar n =>
      simp only [evalRVal] at h
      cases hρ : ρ[n]? with
      | none => simp [hρ] at h
      | some a =>
        simp only [hρ] at h
        cases hm : m.cells a with
        | none => simp [hm] at h
        | some v =>
          cases v with
          | vInt w =>
            simp only [hm] at h
            split_ifs at h with hw
            cases h
            exact hw
          | vPtr _ | vIndet => simp [hm] at h
    | eVal v =>
      cases v with
      | vPtr a =>
        simp only [evalRVal] at h
        cases hm : m.cells a with
        | none => simp [hm] at h
        | some u =>
          cases u with
          | vInt w =>
            simp only [hm] at h
            split_ifs at h with hw
            cases h
            exact hw
          | vPtr _ | vIndet => simp [hm] at h
      | _ => simp [evalRVal] at h
    | _ => simp [evalRVal] at h
  | eUnOp op e0 _ =>
    simp only [evalRVal] at h
    cases he0 : evalRVal K ρ m e0 with
    | none => simp [he0] at h
    | some z0 =>
      simp only [he0] at h
      exact evalCUnOp_inRange h
  | eBinOp op e1 e2 _ _ =>
    simp only [evalRVal] at h
    cases he1 : evalRVal K ρ m e1 with
    | none => simp [he1] at h
    | some z1 =>
      cases he2 : evalRVal K ρ m e2 with
      | none => simp [he1, he2] at h
      | some z2 =>
        simp only [he1, he2] at h
        exact evalCBinOp_inRange h
  | _ => simp [evalRVal] at h

/-- Framing property of rvalue evaluation: extending memory with a disjoint frame preserves
successful evaluation. -/
theorem evalRVal_union_left {K : Arch} {ρ : Stack} {m1 m2 : Mem} {e : CExpr} {z : ℤ}
    (h : evalRVal K ρ m1 e = some z) : evalRVal K ρ (Mem.union m1 m2) e = some z := by
  induction e generalizing z with
  | eVal v =>
    cases v with
    | vInt _ => exact h
    | vPtr _ | vIndet => simp [evalRVal] at h
  | eLoad e0 _ =>
    cases e0 with
    | eVar n =>
      simp only [evalRVal] at h ⊢
      cases hρ : ρ[n]? with
      | none => simp [hρ] at h
      | some a =>
        simp only [hρ] at h ⊢
        cases hm : m1.cells a with
        | none => simp [hm] at h
        | some v =>
          rw [Mem.cells_union_of_left hm]
          simpa [hm] using h
    | eVal v =>
      cases v with
      | vPtr a =>
        simp only [evalRVal] at h ⊢
        cases hm : m1.cells a with
        | none => simp [hm] at h
        | some u =>
          rw [Mem.cells_union_of_left hm]
          simpa [hm] using h
      | _ => simp [evalRVal] at h
    | _ => simp [evalRVal] at h
  | eUnOp op e0 ih =>
    simp only [evalRVal] at h ⊢
    cases he0 : evalRVal K ρ m1 e0 with
    | none => simp [he0] at h
    | some z0 =>
      simp only [he0] at h
      rw [ih he0]
      exact h
  | eBinOp op e1 e2 ih1 ih2 =>
    simp only [evalRVal] at h ⊢
    cases he1 : evalRVal K ρ m1 e1 with
    | none => simp [he1] at h
    | some z1 =>
      cases he2 : evalRVal K ρ m1 e2 with
      | none => simp [he1, he2] at h
      | some z2 =>
        simp only [he1, he2] at h
        rw [ih1 he1, ih2 he2]
        exact h
  | _ => simp [evalRVal] at h

@[simp] theorem evalRVal_eVal_vInt (K : Arch) (ρ : Stack) (m : Mem) (z : ℤ) :
    evalRVal K ρ m (.eVal (.vInt z)) = if K.inRange z then some z else none := by rfl

theorem evalRVal_eVal_vInt_of_inRange {K : Arch} {ρ : Stack} {m : Mem} {z : ℤ} (hz : K.inRange z) :
    evalRVal K ρ m (.eVal (.vInt z)) = some z := by
  simp [evalRVal_eVal_vInt, hz]

@[simp] theorem evalRVal_eVal_vPtr (K : Arch) (ρ : Stack) (m : Mem) (a : ℕ) :
    evalRVal K ρ m (.eVal (.vPtr a)) = none := by rfl

@[simp] theorem evalRVal_eVal_vIndet (K : Arch) (ρ : Stack) (m : Mem) :
    evalRVal K ρ m (.eVal .vIndet) = none := by rfl

@[simp] theorem evalRVal_eLoad_eVar (K : Arch) (ρ : Stack) (m : Mem) (n : ℕ) :
    evalRVal K ρ m (.eLoad (.eVar n)) =
      match ρ[n]? with
      | some a =>
        match m.cells a with
        | some (.vInt z) => if K.inRange z then some z else none
        | _ => none
      | none => none := by rfl

@[simp] theorem evalRVal_eLoad_eVal_vPtr (K : Arch) (ρ : Stack) (m : Mem) (a : ℕ) :
    evalRVal K ρ m (.eLoad (.eVal (.vPtr a))) =
      match m.cells a with
      | some (.vInt z) => if K.inRange z then some z else none
      | _ => none := by rfl

@[simp] theorem evalRVal_eUnOp (K : Arch) (ρ : Stack) (m : Mem) (op : CUnOp) (e : CExpr) :
    evalRVal K ρ m (.eUnOp op e) =
      match evalRVal K ρ m e with
      | some z => evalCUnOp K op z
      | none => none := by rfl

@[simp] theorem evalRVal_eBinOp (K : Arch) (ρ : Stack) (m : Mem) (op : CBinOp) (e1 e2 : CExpr) :
    evalRVal K ρ m (.eBinOp op e1 e2) =
      match evalRVal K ρ m e1, evalRVal K ρ m e2 with
      | some z1, some z2 => evalCBinOp K op z1 z2
      | _, _ => none := by rfl

/-- Single-step specification evaluator for a statement-level expression `sDo e` under stack `ρ`:
handles local variable assignment `eAssign (eVar n) rhs` (allowing initialization of
`Val.vIndet` cells) as well as pure rvalue expressions. -/
def evalDo (K : Arch) (ρ : Stack) (m : Mem) : CExpr → Option Mem
  | .eAssign (.eVar n) rhs =>
    match ρ[n]?, evalRVal K ρ m rhs with
    | some a, some z =>
      match m.cells a with
      | some _ => some (m.insert a (.vInt z))
      | none => none
    | _, _ => none
  | e =>
    match evalRVal K ρ m e with
    | some _ => some m
    | none => none

@[simp] theorem evalDo_eAssign_eVar (K : Arch) (ρ : Stack) (m : Mem) (n : ℕ) (rhs : CExpr) :
    evalDo K ρ m (.eAssign (.eVar n) rhs) =
      match ρ[n]?, evalRVal K ρ m rhs with
      | some a, some z =>
        match m.cells a with
        | some _ => some (m.insert a (.vInt z))
        | none => none
      | _, _ => none := by rfl

/-- Evaluating an assignment on a disjointly extended heap preserves the frame memory. -/
theorem evalDo_assign_union {K : Arch} {ρ : Stack} {m1 m2 : Mem} {n a : ℕ} {rhs : CExpr}
    {v : Val} {z : ℤ} (hd : Mem.Disjoint m1 m2) (hρ : ρ[n]? = some a)
    (hc : m1.cells a = some v) (hr : evalRVal K ρ m1 rhs = some z) :
    evalDo K ρ (Mem.union m1 m2) (.eAssign (.eVar n) rhs) =
      some (Mem.union (m1.insert a (.vInt z)) m2) := by
  have hm2 : m2.trees a = none := hd.trees_eq_none_of_some (Mem.trees_eq_of_cells_eq_some hc)
  rw [evalDo_eAssign_eVar, hρ, evalRVal_union_left hr]
  dsimp only
  rw [Mem.cells_union_of_left hc]
  simp only [Mem.insert_union_left hm2]

/-- Small-step expression reduction preserves pure rvalue evaluation and never mutates memory
or the lockset when starting from `∅`. -/
theorem evalRVal_preserves_eStep {K : Arch} {ρ : Stack} {m1 m2 m' : Mem} {e e' : CExpr}
    {Ω' : Lockset} {z : ℤ}
    (hr : evalRVal K ρ m1 e = some z)
    (hstep : EStep K ρ (e, Mem.union m1 m2, ∅) (e', m', Ω')) :
    m' = Mem.union m1 m2 ∧ Ω' = ∅ ∧ evalRVal K ρ m1 e' = some z := by
  induction e generalizing e' z with
  | eVal v => cases hstep
  | eLoad e0 _ =>
    cases e0 with
    | eVar n =>
      cases hstep with
      | loadCongr hsub =>
        cases hsub with
        | var ha =>
          simp only [evalRVal_eLoad_eVar, ha] at hr
          simpa [evalRVal_eLoad_eVal_vPtr] using hr
    | eVal v =>
      cases v with
      | vPtr a =>
        cases hstep with
        | loadCongr hsub => cases hsub
        | loadVal _ hm _ =>
          simp only [evalRVal_eLoad_eVal_vPtr] at hr
          cases hm1 : m1.cells a with
          | none => simp [hm1] at hr
          | some u =>
            cases u with
            | vInt w =>
              simp only [hm1] at hr
              split_ifs at hr with hw
              cases hr
              rw [Mem.cells_union_of_left hm1] at hm
              cases hm
              exact ⟨rfl, rfl, by simp [hw]⟩
            | vPtr _ | vIndet => simp [hm1] at hr
      | _ => simp [evalRVal] at hr
    | _ => simp [evalRVal] at hr
  | eUnOp op e0 ih =>
    simp only [evalRVal_eUnOp] at hr
    cases he0 : evalRVal K ρ m1 e0 with
    | none => simp [he0] at hr
    | some w =>
      simp only [he0] at hr
      cases hstep with
      | unOpCongr hsub =>
        obtain ⟨hm', hΩ', he0'⟩ := ih he0 hsub
        exact ⟨hm', hΩ', by simp [he0', hr]⟩
      | unOpVal hcu =>
        simp only [evalRVal_eVal_vInt] at he0
        split_ifs at he0; cases he0
        rw [hr] at hcu; cases hcu
        exact ⟨rfl, rfl, by simp [evalCUnOp_inRange hr]⟩
  | eBinOp op e1 e2 ih1 ih2 =>
    simp only [evalRVal_eBinOp] at hr
    cases he1 : evalRVal K ρ m1 e1 with
    | none => simp [he1] at hr
    | some w1 =>
      cases he2 : evalRVal K ρ m1 e2 with
      | none => simp [he1, he2] at hr
      | some w2 =>
        simp only [he1, he2] at hr
        cases hstep with
        | binOpCongrL hsub =>
          obtain ⟨hm', hΩ', he1'⟩ := ih1 he1 hsub
          exact ⟨hm', hΩ', by simp [he1', he2, hr]⟩
        | binOpCongrR hsub =>
          obtain ⟨hm', hΩ', he2'⟩ := ih2 he2 hsub
          exact ⟨hm', hΩ', by simp [he1, he2', hr]⟩
        | binOpVal hcb =>
          simp only [evalRVal_eVal_vInt] at he1 he2
          split_ifs at he1; split_ifs at he2; cases he1; cases he2
          rw [hr] at hcb; cases hcb
          exact ⟨rfl, rfl, by simp [evalCBinOp_inRange hr]⟩
  | _ => simp [evalRVal] at hr

/-- Any non-value expression that succeeds under `evalRVal` can take an `EStep` progress step. -/
theorem evalRVal_progress_of_not_val {K : Arch} {ρ : Stack} {m1 m2 : Mem} {e : CExpr} {z : ℤ}
    (hr : evalRVal K ρ m1 e = some z) (hnval : ∀ v, e ≠ .eVal v) :
    ∃ e', EStep K ρ (e, Mem.union m1 m2, ∅) (e', Mem.union m1 m2, ∅) := by
  induction e generalizing z with
  | eVal v => exact False.elim (hnval v rfl)
  | eLoad e0 _ =>
    cases e0 with
    | eVar n =>
      simp only [evalRVal_eLoad_eVar] at hr
      cases ha : ρ[n]? with
      | none => simp [ha] at hr
      | some a => exact ⟨.eLoad (.eVal (.vPtr a)), .loadCongr (.var ha)⟩
    | eVal v =>
      cases v with
      | vPtr a =>
        simp only [evalRVal_eLoad_eVal_vPtr] at hr
        cases hm1 : m1.cells a with
        | none => simp [hm1] at hr
        | some u =>
          cases u with
          | vInt w =>
            simp only [hm1] at hr
            split_ifs at hr with hw
            cases hr
            exact ⟨.eVal (.vInt z),
              .loadVal (by simp) (Mem.cells_union_of_left hm1) (Val.defined_vInt.mpr hw)⟩
          | vPtr _ | vIndet => simp [hm1] at hr
      | _ => simp [evalRVal] at hr
    | _ => simp [evalRVal] at hr
  | eUnOp op e0 ih =>
    simp only [evalRVal_eUnOp] at hr
    cases he0 : evalRVal K ρ m1 e0 with
    | none => simp [he0] at hr
    | some w =>
      simp only [he0] at hr
      by_cases hval : ∃ v, e0 = .eVal v
      · rcases hval with ⟨v, rfl⟩
        cases v with
        | vInt w' =>
          simp only [evalRVal_eVal_vInt] at he0; split_ifs at he0; cases he0
          exact ⟨.eVal (.vInt z), .unOpVal hr⟩
        | vPtr _ | vIndet => simp [evalRVal] at he0
      · obtain ⟨e0', hstep⟩ := ih he0 (fun v h => hval ⟨v, h⟩)
        exact ⟨.eUnOp op e0', .unOpCongr hstep⟩
  | eBinOp op e1 e2 ih1 ih2 =>
    simp only [evalRVal_eBinOp] at hr
    cases he1 : evalRVal K ρ m1 e1 with
    | none => simp [he1] at hr
    | some w1 =>
      cases he2 : evalRVal K ρ m1 e2 with
      | none => simp [he1, he2] at hr
      | some w2 =>
        simp only [he1, he2] at hr
        by_cases hval1 : ∃ v1, e1 = .eVal v1
        · rcases hval1 with ⟨v1, rfl⟩
          cases v1 with
          | vInt w1' =>
            simp only [evalRVal_eVal_vInt] at he1; split_ifs at he1; cases he1
            by_cases hval2 : ∃ v2, e2 = .eVal v2
            · rcases hval2 with ⟨v2, rfl⟩
              cases v2 with
              | vInt w2' =>
                simp only [evalRVal_eVal_vInt] at he2; split_ifs at he2; cases he2
                exact ⟨.eVal (.vInt z), .binOpVal hr⟩
              | vPtr _ | vIndet => simp [evalRVal] at he2
            · obtain ⟨e2', hstep⟩ := ih2 he2 (fun v h => hval2 ⟨v, h⟩)
              exact ⟨.eBinOp op (.eVal (.vInt w1)) e2', .binOpCongrR hstep⟩
          | vPtr _ | vIndet => simp [evalRVal] at he1
        · obtain ⟨e1', hstep⟩ := ih1 he1 (fun v h => hval1 ⟨v, h⟩)
          exact ⟨.eBinOp op e1' e2, .binOpCongrL hstep⟩
  | _ => simp [evalRVal] at hr

/-! ### Expression Call Contexts (`ExprHole`, `StmtExprSlot`) and `RCStep` -/

/-- One-hole expression evaluation context for dispatching `eCall0` / `eCall1` inside
statements (`RCStep`). -/
inductive ExprHole : Type where
  | top : ExprHole
  | load : ExprHole → ExprHole
  | assignL : ExprHole → CExpr → ExprHole
  | assignR : CExpr → ExprHole → ExprHole
  | unOp : CUnOp → ExprHole → ExprHole
  | binOpL : CBinOp → ExprHole → CExpr → ExprHole
  | binOpR : CBinOp → CExpr → ExprHole → ExprHole
  | call1 : String → ExprHole → ExprHole
  | if0 : ExprHole → CExpr → CExpr → ExprHole
  | comma1 : ExprHole → CExpr → ExprHole
  | cast : CType → ExprHole → ExprHole
  deriving DecidableEq, Repr

/-- Plug expression `e` into expression context `hole`. -/
def ExprHole.fill : ExprHole → CExpr → CExpr
  | .top, e => e
  | .load h, e => .eLoad (h.fill e)
  | .assignL h e2, e => .eAssign (h.fill e) e2
  | .assignR e1 h, e => .eAssign e1 (h.fill e)
  | .unOp op h, e => .eUnOp op (h.fill e)
  | .binOpL op h e2, e => .eBinOp op (h.fill e) e2
  | .binOpR op e1 h, e => .eBinOp op e1 (h.fill e)
  | .call1 f h, e => .eCall1 f (h.fill e)
  | .if0 h e1 e2, e => .eIf (h.fill e) e1 e2
  | .comma1 h e2, e => .eComma (h.fill e) e2
  | .cast τ h, e => .eCast τ (h.fill e)

/-- Statement-level expression position enclosing an `ExprHole`. -/
inductive StmtExprSlot : Type where
  | sDo : ExprHole → StmtExprSlot
  | sReturn : ExprHole → StmtExprSlot
  | sIf : ExprHole → CStmt → CStmt → StmtExprSlot
  | sSwitch : ExprHole → CStmt → StmtExprSlot
  deriving DecidableEq, Repr

/-- Plug expression `e` into statement expression slot `slot`. -/
def StmtExprSlot.fill : StmtExprSlot → CExpr → CStmt
  | .sDo h, e => .sDo (h.fill e)
  | .sReturn h, e => .sReturn (some (h.fill e))
  | .sIf h s1 s2, e => .sIf (h.fill e) s1 s2
  | .sSwitch h s, e => .sSwitch (h.fill e) s

theorem StmtExprSlot.fill_ne_sSkip (slot : StmtExprSlot) (e : CExpr) :
    slot.fill e ≠ .sSkip := by
  cases slot <;> simp [StmtExprSlot.fill]

theorem StmtExprSlot.fill_ne_sThrow (slot : StmtExprSlot) (e : CExpr) (d : ℕ) :
    slot.fill e ≠ .sThrow d := by
  cases slot <;> simp [StmtExprSlot.fill]

theorem StmtExprSlot.fill_ne_sComp (slot : StmtExprSlot) (e : CExpr) (s1 s2 : CStmt) :
    slot.fill e ≠ .sComp s1 s2 := by
  cases slot <;> simp [StmtExprSlot.fill]

theorem StmtExprSlot.fill_ne_sCatch (slot : StmtExprSlot) (e : CExpr) (s : CStmt) :
    slot.fill e ≠ .sCatch s := by
  cases slot <;> simp [StmtExprSlot.fill]

theorem StmtExprSlot.fill_ne_sLocal (slot : StmtExprSlot) (e : CExpr) (τ : CType) (s : CStmt) :
    slot.fill e ≠ .sLocal τ s := by
  cases slot <;> simp [StmtExprSlot.fill]

theorem StmtExprSlot.fill_ne_sLoop (slot : StmtExprSlot) (e : CExpr) (s : CStmt) :
    slot.fill e ≠ .sLoop s := by
  cases slot <;> simp [StmtExprSlot.fill]

theorem ExprHole.fill_call0_ne_eVar (h : ExprHole) (f : String) (n : ℕ) :
    h.fill (.eCall0 f) ≠ .eVar n := by
  cases h <;> simp [ExprHole.fill]

theorem ExprHole.fill_call0_ne_eVal (h : ExprHole) (f : String) (v : Val) :
    h.fill (.eCall0 f) ≠ .eVal v := by
  cases h <;> simp [ExprHole.fill]

theorem ExprHole.fill_call1_ne_eVar (h : ExprHole) (f : String) (arg : CExpr) (n : ℕ) :
    h.fill (.eCall1 f arg) ≠ .eVar n := by
  cases h <;> simp [ExprHole.fill]

theorem ExprHole.fill_call1_ne_eVal (h : ExprHole) (f : String) (arg : CExpr) (v : Val) :
    h.fill (.eCall1 f arg) ≠ .eVal v := by
  cases h <;> simp [ExprHole.fill]

theorem StmtExprSlot.fill_call0_ne_sDo_eVal (slot : StmtExprSlot) (f : String) (v : Val) :
    slot.fill (.eCall0 f) ≠ .sDo (.eVal v) := by
  cases slot with
  | sDo h =>
    simp only [StmtExprSlot.fill, ne_eq, CStmt.sDo.injEq]
    exact ExprHole.fill_call0_ne_eVal h f v
  | _ => simp [StmtExprSlot.fill]

theorem StmtExprSlot.fill_call1_ne_sDo_eVal (slot : StmtExprSlot) (f : String) (arg : CExpr)
    (v : Val) : slot.fill (.eCall1 f arg) ≠ .sDo (.eVal v) := by
  cases slot with
  | sDo h =>
    simp only [StmtExprSlot.fill, ne_eq, CStmt.sDo.injEq]
    exact ExprHole.fill_call1_ne_eVal h f arg v
  | _ => simp [StmtExprSlot.fill]

theorem evalRVal_hole_eCall0_eq_none (K : Arch) (ρ : Stack) (m : Mem) (h : ExprHole)
    (f : String) : evalRVal K ρ m (h.fill (.eCall0 f)) = none := by
  cases K; cases m
  induction h with
  | top => rfl
  | load h' =>
    simp only [ExprHole.fill]
    cases h0 : h'.fill (.eCall0 f) with
    | eVar n => exact False.elim (ExprHole.fill_call0_ne_eVar h' f n h0)
    | eVal v => exact False.elim (ExprHole.fill_call0_ne_eVal h' f v h0)
    | _ => rfl
  | assignL | assignR | call1 | if0 | comma1 | cast => simp [ExprHole.fill, evalRVal]
  | unOp op h' ih => simp [ExprHole.fill, ih]
  | binOpL op h' e2 ih => simp [ExprHole.fill, ih]
  | binOpR op e1 h' ih => simp [ExprHole.fill, ih]

theorem evalRVal_hole_eCall1_eq_none (K : Arch) (ρ : Stack) (m : Mem) (h : ExprHole)
    (f : String) (arg : CExpr) : evalRVal K ρ m (h.fill (.eCall1 f arg)) = none := by
  cases K; cases m
  induction h with
  | top => rfl
  | load h' =>
    simp only [ExprHole.fill]
    cases h0 : h'.fill (.eCall1 f arg) with
    | eVar n => exact False.elim (ExprHole.fill_call1_ne_eVar h' f arg n h0)
    | eVal v => exact False.elim (ExprHole.fill_call1_ne_eVal h' f arg v h0)
    | _ => rfl
  | assignL | assignR | call1 | if0 | comma1 | cast => simp [ExprHole.fill, evalRVal]
  | unOp op h' ih => simp [ExprHole.fill, ih]
  | binOpL op h' e2 ih => simp [ExprHole.fill, ih]
  | binOpR op e1 h' ih => simp [ExprHole.fill, ih]

theorem evalRVal_assign_ptr_ne_slot_call0 {K : Arch} {ρ : Stack} {m : Mem} {a : ℕ}
    {rhs : CExpr} {z : ℤ} {slot : StmtExprSlot} {f : String}
    (hr : evalRVal K ρ m rhs = some z)
    (heq : slot.fill (.eCall0 f) = .sDo (.eAssign (.eVal (.vPtr a)) rhs)) : False := by
  cases slot with
  | sDo h =>
    simp only [StmtExprSlot.fill, CStmt.sDo.injEq] at heq
    cases h with
    | assignL h' _ =>
      simp only [ExprHole.fill, CExpr.eAssign.injEq] at heq
      exact ExprHole.fill_call0_ne_eVal h' f (.vPtr a) heq.1
    | assignR _ h' =>
      simp only [ExprHole.fill, CExpr.eAssign.injEq] at heq
      rw [← heq.2, evalRVal_hole_eCall0_eq_none] at hr
      cases hr
    | _ => simp [ExprHole.fill] at heq
  | _ => simp [StmtExprSlot.fill] at heq

theorem evalRVal_assign_ptr_ne_slot_call1 {K : Arch} {ρ : Stack} {m : Mem} {a : ℕ}
    {rhs : CExpr} {z : ℤ} {slot : StmtExprSlot} {f : String} {arg : CExpr}
    (hr : evalRVal K ρ m rhs = some z)
    (heq : slot.fill (.eCall1 f arg) = .sDo (.eAssign (.eVal (.vPtr a)) rhs)) : False := by
  cases slot with
  | sDo h =>
    simp only [StmtExprSlot.fill, CStmt.sDo.injEq] at heq
    cases h with
    | assignL h' _ =>
      simp only [ExprHole.fill, CExpr.eAssign.injEq] at heq
      exact ExprHole.fill_call1_ne_eVal h' f arg (.vPtr a) heq.1
    | assignR _ h' =>
      simp only [ExprHole.fill, CExpr.eAssign.injEq] at heq
      rw [← heq.2, evalRVal_hole_eCall1_eq_none] at hr
      cases hr
    | _ => simp [ExprHole.fill] at heq
  | _ => simp [StmtExprSlot.fill] at heq

theorem evalRVal_assign_var_ne_slot_call0 {K : Arch} {ρ : Stack} {m : Mem} {idx : ℕ}
    {rhs : CExpr} {z : ℤ} {slot : StmtExprSlot} {f : String}
    (hr : evalRVal K ρ m rhs = some z)
    (heq : slot.fill (.eCall0 f) = .sDo (.eAssign (.eVar idx) rhs)) : False := by
  cases slot with
  | sDo h =>
    simp only [StmtExprSlot.fill, CStmt.sDo.injEq] at heq
    cases h with
    | assignL h' _ =>
      simp only [ExprHole.fill, CExpr.eAssign.injEq] at heq
      exact ExprHole.fill_call0_ne_eVar h' f idx heq.1
    | assignR _ h' =>
      simp only [ExprHole.fill, CExpr.eAssign.injEq] at heq
      rw [← heq.2, evalRVal_hole_eCall0_eq_none] at hr
      cases hr
    | _ => simp [ExprHole.fill] at heq
  | _ => simp [StmtExprSlot.fill] at heq

theorem evalRVal_assign_var_ne_slot_call1 {K : Arch} {ρ : Stack} {m : Mem} {idx : ℕ}
    {rhs : CExpr} {z : ℤ} {slot : StmtExprSlot} {f : String} {arg : CExpr}
    (hr : evalRVal K ρ m rhs = some z)
    (heq : slot.fill (.eCall1 f arg) = .sDo (.eAssign (.eVar idx) rhs)) : False := by
  cases slot with
  | sDo h =>
    simp only [StmtExprSlot.fill, CStmt.sDo.injEq] at heq
    cases h with
    | assignL h' _ =>
      simp only [ExprHole.fill, CExpr.eAssign.injEq] at heq
      exact ExprHole.fill_call1_ne_eVar h' f arg idx heq.1
    | assignR _ h' =>
      simp only [ExprHole.fill, CExpr.eAssign.injEq] at heq
      rw [← heq.2, evalRVal_hole_eCall1_eq_none] at hr
      cases hr
    | _ => simp [ExprHole.fill] at heq
  | _ => simp [StmtExprSlot.fill] at heq

theorem evalRVal_ret_ne_slot_call0 {K : Arch} {ρ : Stack} {m : Mem} {e : CExpr} {z : ℤ}
    {slot : StmtExprSlot} {f : String}
    (hr : evalRVal K ρ m e = some z)
    (heq : slot.fill (.eCall0 f) = .sReturn (some e)) : False := by
  cases slot with
  | sReturn h =>
    simp only [StmtExprSlot.fill, CStmt.sReturn.injEq, Option.some.injEq] at heq
    rw [← heq, evalRVal_hole_eCall0_eq_none] at hr
    cases hr
  | _ => simp [StmtExprSlot.fill] at heq

theorem evalRVal_ret_ne_slot_call1 {K : Arch} {ρ : Stack} {m : Mem} {e : CExpr} {z : ℤ}
    {slot : StmtExprSlot} {f : String} {arg : CExpr}
    (hr : evalRVal K ρ m e = some z)
    (heq : slot.fill (.eCall1 f arg) = .sReturn (some e)) : False := by
  cases slot with
  | sReturn h =>
    simp only [StmtExprSlot.fill, CStmt.sReturn.injEq, Option.some.injEq] at heq
    rw [← heq, evalRVal_hole_eCall1_eq_none] at hr
    cases hr
  | _ => simp [StmtExprSlot.fill] at heq

theorem evalRVal_if_ne_slot_call0 {K : Arch} {ρ : Stack} {m : Mem} {e : CExpr} {s1 s2 : CStmt}
    {z : ℤ} {slot : StmtExprSlot} {f : String}
    (hr : evalRVal K ρ m e = some z)
    (heq : slot.fill (.eCall0 f) = .sIf e s1 s2) : False := by
  cases slot with
  | sIf h _ _ =>
    simp only [StmtExprSlot.fill, CStmt.sIf.injEq] at heq
    rw [← heq.1, evalRVal_hole_eCall0_eq_none] at hr
    cases hr
  | _ => simp [StmtExprSlot.fill] at heq

theorem evalRVal_if_ne_slot_call1 {K : Arch} {ρ : Stack} {m : Mem} {e : CExpr} {s1 s2 : CStmt}
    {z : ℤ} {slot : StmtExprSlot} {f : String} {arg : CExpr}
    (hr : evalRVal K ρ m e = some z)
    (heq : slot.fill (.eCall1 f arg) = .sIf e s1 s2) : False := by
  cases slot with
  | sIf h _ _ =>
    simp only [StmtExprSlot.fill, CStmt.sIf.injEq] at heq
    rw [← heq.1, evalRVal_hole_eCall1_eq_none] at hr
    cases hr
  | _ => simp [StmtExprSlot.fill] at heq

/-- Single context frame in a Core C statement execution context. -/
inductive StmtCtxFrame : Type where
  | kCompL : CStmt → CStmt → StmtCtxFrame
  | kCompR : CStmt → CStmt → StmtCtxFrame
  | kIfL : CExpr → CStmt → CStmt → StmtCtxFrame
  | kIfR : CExpr → CStmt → CStmt → StmtCtxFrame
  | kSwitch : CStmt → StmtCtxFrame
  | kLoop : CStmt → StmtCtxFrame
  | kCatch : StmtCtxFrame
  | kLabel : String → CStmt → StmtCtxFrame
  | kLocal : ℕ → CType → StmtCtxFrame
  | kCall : StmtExprSlot → List ℕ → StmtCtxFrame
  deriving DecidableEq, Repr

/-- Legacy sequential composition frame `.kComp s`, realized as `.kCompL .sSkip s`. -/
def StmtCtxFrame.kComp (s : CStmt) : StmtCtxFrame := .kCompL .sSkip s

/-- Local statement execution context (innermost frame at the head). -/
abbrev StmtCtx : Type := List StmtCtxFrame

/-- Effective de Bruijn stack inside execution context `k` extending outer stack `ρ`. -/
@[simp] def effStack : StmtCtx → Stack → Stack
  | [], ρ => ρ
  | .kLocal a _ :: k, ρ => a :: effStack k ρ
  | .kCall _ params :: _, _ => params
  | _ :: k, ρ => effStack k ρ

@[simp] theorem effStack_nil (ρ : Stack) : effStack [] ρ = ρ := by rfl

@[simp] theorem effStack_kLocal (a : ℕ) (τ : CType) (k : StmtCtx) (ρ : Stack) :
    effStack (.kLocal a τ :: k) ρ = a :: effStack k ρ := by rfl
@[simp] theorem effStack_kCall (slot : StmtExprSlot) (params : List ℕ)
    (k : StmtCtx) (ρ : Stack) :
    effStack (.kCall slot params :: k) ρ = params := by rfl
@[simp] theorem effStack_kComp (s : CStmt) (k : StmtCtx) (ρ : Stack) :
    effStack (.kComp s :: k) ρ = effStack k ρ := by rfl
@[simp] theorem effStack_kCompL (s1 s2 : CStmt) (k : StmtCtx) (ρ : Stack) :
    effStack (.kCompL s1 s2 :: k) ρ = effStack k ρ := by rfl
@[simp] theorem effStack_kCompR (s1 s2 : CStmt) (k : StmtCtx) (ρ : Stack) :
    effStack (.kCompR s1 s2 :: k) ρ = effStack k ρ := by rfl
@[simp] theorem effStack_kIfL (e : CExpr) (s1 s2 : CStmt) (k : StmtCtx) (ρ : Stack) :
    effStack (.kIfL e s1 s2 :: k) ρ = effStack k ρ := by rfl
@[simp] theorem effStack_kIfR (e : CExpr) (s1 s2 : CStmt) (k : StmtCtx) (ρ : Stack) :
    effStack (.kIfR e s1 s2 :: k) ρ = effStack k ρ := by rfl
@[simp] theorem effStack_kSwitch (s : CStmt) (k : StmtCtx) (ρ : Stack) :
    effStack (.kSwitch s :: k) ρ = effStack k ρ := by rfl
@[simp] theorem effStack_kLoop (s : CStmt) (k : StmtCtx) (ρ : Stack) :
    effStack (.kLoop s :: k) ρ = effStack k ρ := by rfl
@[simp] theorem effStack_kCatch (k : StmtCtx) (ρ : Stack) :
    effStack (.kCatch :: k) ρ = effStack k ρ := by rfl
@[simp] theorem effStack_kLabel (l : String) (s : CStmt) (k : StmtCtx) (ρ : Stack) :
    effStack (.kLabel l s :: k) ρ = effStack k ρ := by rfl

/-- Focus / direction of a CH2O Core C small-step machine state (Krebbers Ch. 6). -/
inductive Focus : Type where
  | down : CStmt → Focus
  | up : Focus
  | ret : Val → Focus
  | throw : ℕ → Focus
  | goto : String → Focus
  | findLabel : String → CStmt → Focus
  | switch : Option ℤ → Focus
  | findCase : Option ℤ → CStmt → Focus
  deriving DecidableEq, Repr

/-- Execution state of CH2O Core C small-step semantics: statement context, focus, heap,
and active sequence-point lockset. -/
@[ext]
structure CState : Type where
  /-- Local execution context surrounding the focus. -/
  ctx : StmtCtx
  /-- Current control focus / direction. -/
  focus : Focus
  /-- Heap memory. -/
  mem : Mem
  /-- Sequence-point lockset of heap addresses written since the last sequence point. -/
  lockset : Lockset

/-- Initial state entering statement `s` with memory `m`. -/
def CState.init (s : CStmt) (m : Mem) : CState := ⟨[], .down s, m, ∅⟩

@[simp] theorem CState.init_eq (s : CStmt) (m : Mem) :
    CState.init s m = ⟨[], .down s, m, ∅⟩ := by rfl

/-- Terminal return state with integer value `z` and memory `m`. -/
def CState.retVal (z : ℤ) (m : Mem) : CState := ⟨[], .ret (.vInt z), m, ∅⟩

@[simp] theorem CState.retVal_eq (z : ℤ) (m : Mem) :
    CState.retVal z m = ⟨[], .ret (.vInt z), m, ∅⟩ := by rfl

/-- CH2O `ρ`-extended small-step operational semantics `Γ \ δ \ ρ ⊢_s S1 ⇒ S2`
(Krebbers Def 8.6.3; `main.tex:763-769`).
Expressions reduce step-by-step via `EStep` with sequence-point lockset tracking (`lockset`),
function calls (`eCall0`, `eCall1`) inspect `Γ` and `δ` via `kCall`, local variables declared
via `sLocal` are heap-allocated at fresh addresses with initial indeterminate value `Val.vIndet`
and deallocated on scope exit, `sIf` tracks `kIfL`/`kIfR` frames for cross-branch `goto`,
`sSwitch`/`sCase` dispatch via `findCase`, and `goto` checks label membership (`hasLabel`)
before propagating out of enclosing scopes. -/
inductive RCStep (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack) :
    CState → CState → Prop where
  | skip {k : StmtCtx} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨k, .down .sSkip, m, Ω⟩ ⟨k, .up, m, ∅⟩
  | doExpr {k : StmtCtx} {e e' : CExpr} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K (effStack k ρ) (e, m, Ω) (e', m', Ω') →
      RCStep K Γ δ ρ ⟨k, .down (.sDo e), m, Ω⟩ ⟨k, .down (.sDo e'), m', Ω'⟩
  | doVal {k : StmtCtx} {v : Val} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨k, .down (.sDo (.eVal v)), m, Ω⟩ ⟨k, .up, m, ∅⟩
  | gotoDown {k : StmtCtx} {l : String} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨k, .down (.sGoto l), m, Ω⟩ ⟨k, .goto l, m, ∅⟩
  | throwDown {k : StmtCtx} {d : ℕ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨k, .down (.sThrow d), m, Ω⟩ ⟨k, .throw d, m, ∅⟩
  | retExpr {k : StmtCtx} {e e' : CExpr} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K (effStack k ρ) (e, m, Ω) (e', m', Ω') →
      RCStep K Γ δ ρ ⟨k, .down (.sReturn (some e)), m, Ω⟩ ⟨k, .down (.sReturn (some e')), m', Ω'⟩
  | retVal {k : StmtCtx} {z : ℤ} {m : Mem} {Ω : Lockset} : K.inRange z →
      RCStep K Γ δ ρ ⟨k, .down (.sReturn (some (.eVal (.vInt z)))), m, Ω⟩ ⟨k, .ret (.vInt z), m, ∅⟩
  | caseDown {k : StmtCtx} {c : Option ℤ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨k, .down (.sCase c), m, Ω⟩ ⟨k, .up, m, ∅⟩
  | call0 {k : StmtCtx} {s : CStmt} {slot : StmtExprSlot} {f : String} {sig : FunSig}
      {body : CStmt} {m : Mem} {Ω : Lockset} :
      s = slot.fill (.eCall0 f) →
      Γ.funs f = some sig → sig.params = [] → δ f = some body →
      RCStep K Γ δ ρ ⟨k, .down s, m, Ω⟩
        ⟨.kCall slot [] :: k, .down body, m, ∅⟩
  | call1 {k : StmtCtx} {s : CStmt} {slot : StmtExprSlot} {f : String} {sig : FunSig} {τ : CType}
      {body : CStmt} {v : Val} {m : Mem} {a : ℕ} {Ω : Lockset} :
      s = slot.fill (.eCall1 f (.eVal v)) →
      Γ.funs f = some sig → sig.params = [τ] → δ f = some body → v.Defined K →
      m.trees a = none →
      RCStep K Γ δ ρ ⟨k, .down s, m, Ω⟩
        ⟨.kCall slot [a] :: k, .down body, m.insert a v, ∅⟩
  | callRet {k : StmtCtx} {slot : StmtExprSlot} {params : List ℕ} {v : Val}
      {m : Mem} {Ω : Lockset} :
      (∀ a ∈ params, m.trees a ≠ none) →
      RCStep K Γ δ ρ ⟨.kCall slot params :: k, .ret v, m, Ω⟩
        ⟨k, .down (slot.fill (.eVal v)), m.freeList params, ∅⟩
  | compDown {k : StmtCtx} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨k, .down (.sComp s1 s2), m, Ω⟩ ⟨.kCompL s1 s2 :: k, .down s1, m, Ω⟩
  | compLUp {k : StmtCtx} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCompL s1 s2 :: k, .up, m, Ω⟩ ⟨.kCompR s1 s2 :: k, .down s2, m, Ω⟩
  | compLRet {k : StmtCtx} {s1 s2 : CStmt} {v : Val} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCompL s1 s2 :: k, .ret v, m, Ω⟩ ⟨k, .ret v, m, Ω⟩
  | compLThrow {k : StmtCtx} {s1 s2 : CStmt} {d : ℕ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCompL s1 s2 :: k, .throw d, m, Ω⟩ ⟨k, .throw d, m, Ω⟩
  | compLGotoOut {k : StmtCtx} {s1 s2 : CStmt} {l : String} {m : Mem} {Ω : Lockset} :
      s2.hasLabel l = false → RCStep K Γ δ ρ ⟨.kCompL s1 s2 :: k, .goto l, m, Ω⟩ ⟨k, .goto l, m, Ω⟩
  | compLGotoIn {k : StmtCtx} {s1 s2 : CStmt} {l : String} {m : Mem} {Ω : Lockset} :
      s2.hasLabel l = true →
      RCStep K Γ δ ρ ⟨.kCompL s1 s2 :: k, .goto l, m, Ω⟩ ⟨.kCompR s1 s2 :: k, .findLabel l s2, m, Ω⟩
  | compLSwitch {k : StmtCtx} {s1 s2 : CStmt} {c : Option ℤ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCompL s1 s2 :: k, .switch c, m, Ω⟩ ⟨k, .switch c, m, Ω⟩
  | compRUp {k : StmtCtx} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCompR s1 s2 :: k, .up, m, Ω⟩ ⟨k, .up, m, Ω⟩
  | compRRet {k : StmtCtx} {s1 s2 : CStmt} {v : Val} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCompR s1 s2 :: k, .ret v, m, Ω⟩ ⟨k, .ret v, m, Ω⟩
  | compRThrow {k : StmtCtx} {s1 s2 : CStmt} {d : ℕ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCompR s1 s2 :: k, .throw d, m, Ω⟩ ⟨k, .throw d, m, Ω⟩
  | compRGotoOut {k : StmtCtx} {s1 s2 : CStmt} {l : String} {m : Mem} {Ω : Lockset} :
      s1.hasLabel l = false → RCStep K Γ δ ρ ⟨.kCompR s1 s2 :: k, .goto l, m, Ω⟩ ⟨k, .goto l, m, Ω⟩
  | compRGotoIn {k : StmtCtx} {s1 s2 : CStmt} {l : String} {m : Mem} {Ω : Lockset} :
      s1.hasLabel l = true →
      RCStep K Γ δ ρ ⟨.kCompR s1 s2 :: k, .goto l, m, Ω⟩ ⟨.kCompL s1 s2 :: k, .findLabel l s1, m, Ω⟩
  | compRSwitch {k : StmtCtx} {s1 s2 : CStmt} {c : Option ℤ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCompR s1 s2 :: k, .switch c, m, Ω⟩ ⟨k, .switch c, m, Ω⟩
  | loopDown {k : StmtCtx} {s : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨k, .down (.sLoop s), m, Ω⟩ ⟨.kLoop s :: k, .down s, m, Ω⟩
  | loopUp {k : StmtCtx} {s : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kLoop s :: k, .up, m, Ω⟩ ⟨k, .down (.sLoop s), m, Ω⟩
  | loopRet {k : StmtCtx} {s : CStmt} {v : Val} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kLoop s :: k, .ret v, m, Ω⟩ ⟨k, .ret v, m, Ω⟩
  | loopThrow {k : StmtCtx} {s : CStmt} {d : ℕ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kLoop s :: k, .throw d, m, Ω⟩ ⟨k, .throw d, m, Ω⟩
  | loopGotoOut {k : StmtCtx} {s : CStmt} {l : String} {m : Mem} {Ω : Lockset} :
      s.hasLabel l = false → RCStep K Γ δ ρ ⟨.kLoop s :: k, .goto l, m, Ω⟩ ⟨k, .goto l, m, Ω⟩
  | loopGotoIn {k : StmtCtx} {s : CStmt} {l : String} {m : Mem} {Ω : Lockset} :
      s.hasLabel l = true →
      RCStep K Γ δ ρ ⟨.kLoop s :: k, .goto l, m, Ω⟩ ⟨.kLoop s :: k, .findLabel l s, m, Ω⟩
  | loopSwitch {k : StmtCtx} {s : CStmt} {c : Option ℤ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kLoop s :: k, .switch c, m, Ω⟩ ⟨k, .switch c, m, Ω⟩
  | ifExpr {k : StmtCtx} {e e' : CExpr} {s1 s2 : CStmt} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K (effStack k ρ) (e, m, Ω) (e', m', Ω') →
      RCStep K Γ δ ρ ⟨k, .down (.sIf e s1 s2), m, Ω⟩ ⟨k, .down (.sIf e' s1 s2), m', Ω'⟩
  | ifTrue {k : StmtCtx} {z : ℤ} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} : K.inRange z → z ≠ 0 →
      RCStep K Γ δ ρ ⟨k, .down (.sIf (.eVal (.vInt z)) s1 s2), m, Ω⟩
        ⟨.kIfL (.eVal (.vInt z)) s1 s2 :: k, .down s1, m, ∅⟩
  | ifFalse {k : StmtCtx} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨k, .down (.sIf (.eVal (.vInt 0)) s1 s2), m, Ω⟩
        ⟨.kIfR (.eVal (.vInt 0)) s1 s2 :: k, .down s2, m, ∅⟩
  | ifLUp {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kIfL e s1 s2 :: k, .up, m, Ω⟩ ⟨k, .up, m, Ω⟩
  | ifLRet {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {v : Val} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kIfL e s1 s2 :: k, .ret v, m, Ω⟩ ⟨k, .ret v, m, Ω⟩
  | ifLThrow {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {d : ℕ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kIfL e s1 s2 :: k, .throw d, m, Ω⟩ ⟨k, .throw d, m, Ω⟩
  | ifLGotoOut {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {l : String} {m : Mem} {Ω : Lockset} :
      s2.hasLabel l = false →
      RCStep K Γ δ ρ ⟨.kIfL e s1 s2 :: k, .goto l, m, Ω⟩ ⟨k, .goto l, m, Ω⟩
  | ifLGotoIn {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {l : String} {m : Mem} {Ω : Lockset} :
      s2.hasLabel l = true →
      RCStep K Γ δ ρ ⟨.kIfL e s1 s2 :: k, .goto l, m, Ω⟩
        ⟨.kIfR e s1 s2 :: k, .findLabel l s2, m, Ω⟩
  | ifLSwitch {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {c : Option ℤ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kIfL e s1 s2 :: k, .switch c, m, Ω⟩ ⟨k, .switch c, m, Ω⟩
  | ifRUp {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kIfR e s1 s2 :: k, .up, m, Ω⟩ ⟨k, .up, m, Ω⟩
  | ifRRet {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {v : Val} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kIfR e s1 s2 :: k, .ret v, m, Ω⟩ ⟨k, .ret v, m, Ω⟩
  | ifRThrow {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {d : ℕ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kIfR e s1 s2 :: k, .throw d, m, Ω⟩ ⟨k, .throw d, m, Ω⟩
  | ifRGotoOut {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {l : String} {m : Mem} {Ω : Lockset} :
      s1.hasLabel l = false →
      RCStep K Γ δ ρ ⟨.kIfR e s1 s2 :: k, .goto l, m, Ω⟩ ⟨k, .goto l, m, Ω⟩
  | ifRGotoIn {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {l : String} {m : Mem} {Ω : Lockset} :
      s1.hasLabel l = true →
      RCStep K Γ δ ρ ⟨.kIfR e s1 s2 :: k, .goto l, m, Ω⟩
        ⟨.kIfL e s1 s2 :: k, .findLabel l s1, m, Ω⟩
  | ifRSwitch {k : StmtCtx} {e : CExpr} {s1 s2 : CStmt} {c : Option ℤ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kIfR e s1 s2 :: k, .switch c, m, Ω⟩ ⟨k, .switch c, m, Ω⟩
  | switchExpr {k : StmtCtx} {e e' : CExpr} {s : CStmt} {m m' : Mem} {Ω Ω' : Lockset} :
      EStep K (effStack k ρ) (e, m, Ω) (e', m', Ω') →
      RCStep K Γ δ ρ ⟨k, .down (.sSwitch e s), m, Ω⟩ ⟨k, .down (.sSwitch e' s), m', Ω'⟩
  | switchValMatch {k : StmtCtx} {z : ℤ} {s : CStmt} {m : Mem} {Ω : Lockset} :
      K.inRange z → s.hasCase (some z) = true →
      RCStep K Γ δ ρ ⟨k, .down (.sSwitch (.eVal (.vInt z)) s), m, Ω⟩
        ⟨.kSwitch s :: k, .findCase (some z) s, m, ∅⟩
  | switchValDefault {k : StmtCtx} {z : ℤ} {s : CStmt} {m : Mem} {Ω : Lockset} :
      K.inRange z → s.hasCase (some z) = false → s.hasCase none = true →
      RCStep K Γ δ ρ ⟨k, .down (.sSwitch (.eVal (.vInt z)) s), m, Ω⟩
        ⟨.kSwitch s :: k, .findCase none s, m, ∅⟩
  | switchValSkip {k : StmtCtx} {z : ℤ} {s : CStmt} {m : Mem} {Ω : Lockset} :
      K.inRange z → s.hasCase (some z) = false → s.hasCase none = false →
      RCStep K Γ δ ρ ⟨k, .down (.sSwitch (.eVal (.vInt z)) s), m, Ω⟩ ⟨k, .up, m, ∅⟩
  | switchUp {k : StmtCtx} {s : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kSwitch s :: k, .up, m, Ω⟩ ⟨k, .up, m, Ω⟩
  | switchRet {k : StmtCtx} {s : CStmt} {v : Val} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kSwitch s :: k, .ret v, m, Ω⟩ ⟨k, .ret v, m, Ω⟩
  | switchThrow {k : StmtCtx} {s : CStmt} {d : ℕ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kSwitch s :: k, .throw d, m, Ω⟩ ⟨k, .throw d, m, Ω⟩
  | switchGotoOut {k : StmtCtx} {s : CStmt} {l : String} {m : Mem} {Ω : Lockset} :
      s.hasLabel l = false → RCStep K Γ δ ρ ⟨.kSwitch s :: k, .goto l, m, Ω⟩ ⟨k, .goto l, m, Ω⟩
  | switchGotoIn {k : StmtCtx} {s : CStmt} {l : String} {m : Mem} {Ω : Lockset} :
      s.hasLabel l = true →
      RCStep K Γ δ ρ ⟨.kSwitch s :: k, .goto l, m, Ω⟩ ⟨.kSwitch s :: k, .findLabel l s, m, Ω⟩
  | switchSwitchIn {k : StmtCtx} {s : CStmt} {c : Option ℤ} {m : Mem} {Ω : Lockset} :
      s.hasCase c = true →
      RCStep K Γ δ ρ ⟨.kSwitch s :: k, .switch c, m, Ω⟩ ⟨.kSwitch s :: k, .findCase c s, m, Ω⟩
  | switchSwitchOut {k : StmtCtx} {s : CStmt} {c : Option ℤ} {m : Mem} {Ω : Lockset} :
      s.hasCase c = false →
      RCStep K Γ δ ρ ⟨.kSwitch s :: k, .switch c, m, Ω⟩ ⟨k, .switch c, m, Ω⟩
  | findCaseEq {k : StmtCtx} {c : Option ℤ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨k, .findCase c (.sCase c), m, Ω⟩ ⟨k, .up, m, ∅⟩
  | findCaseCompL {k : StmtCtx} {c : Option ℤ} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      s1.hasCase c = true →
      RCStep K Γ δ ρ ⟨k, .findCase c (.sComp s1 s2), m, Ω⟩
        ⟨.kCompL s1 s2 :: k, .findCase c s1, m, Ω⟩
  | findCaseCompR {k : StmtCtx} {c : Option ℤ} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      s2.hasCase c = true →
      RCStep K Γ δ ρ ⟨k, .findCase c (.sComp s1 s2), m, Ω⟩
        ⟨.kCompR s1 s2 :: k, .findCase c s2, m, Ω⟩
  | findCaseLoop {k : StmtCtx} {c : Option ℤ} {s : CStmt} {m : Mem} {Ω : Lockset} :
      s.hasCase c = true →
      RCStep K Γ δ ρ ⟨k, .findCase c (.sLoop s), m, Ω⟩ ⟨.kLoop s :: k, .findCase c s, m, Ω⟩
  | findCaseIfL {k : StmtCtx} {c : Option ℤ} {e : CExpr} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      s1.hasCase c = true →
      RCStep K Γ δ ρ ⟨k, .findCase c (.sIf e s1 s2), m, Ω⟩
        ⟨.kIfL e s1 s2 :: k, .findCase c s1, m, Ω⟩
  | findCaseIfR {k : StmtCtx} {c : Option ℤ} {e : CExpr} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      s2.hasCase c = true →
      RCStep K Γ δ ρ ⟨k, .findCase c (.sIf e s1 s2), m, Ω⟩
        ⟨.kIfR e s1 s2 :: k, .findCase c s2, m, Ω⟩
  | findCaseCatch {k : StmtCtx} {c : Option ℤ} {s : CStmt} {m : Mem} {Ω : Lockset} :
      s.hasCase c = true →
      RCStep K Γ δ ρ ⟨k, .findCase c (.sCatch s), m, Ω⟩ ⟨.kCatch :: k, .findCase c s, m, Ω⟩
  | findCaseLabel {k : StmtCtx} {c : Option ℤ} {l : String} {s : CStmt} {m : Mem} {Ω : Lockset} :
      s.hasCase c = true →
      RCStep K Γ δ ρ ⟨k, .findCase c (.sLabel l s), m, Ω⟩ ⟨.kLabel l s :: k, .findCase c s, m, Ω⟩
  | findCaseLocal {k : StmtCtx} {c : Option ℤ} {τ : CType} {s : CStmt} {m : Mem} {a : ℕ}
      {Ω : Lockset} : s.hasCase c = true → m.trees a = none →
      RCStep K Γ δ ρ ⟨k, .findCase c (.sLocal τ s), m, Ω⟩
        ⟨.kLocal a τ :: k, .findCase c s, m.insert a .vIndet, Ω⟩
  | catchDown {k : StmtCtx} {s : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨k, .down (.sCatch s), m, Ω⟩ ⟨.kCatch :: k, .down s, m, Ω⟩
  | catchUp {k : StmtCtx} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCatch :: k, .up, m, Ω⟩ ⟨k, .up, m, Ω⟩
  | catchThrowZero {k : StmtCtx} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCatch :: k, .throw 0, m, Ω⟩ ⟨k, .up, m, Ω⟩
  | catchThrowSucc {k : StmtCtx} {d : ℕ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCatch :: k, .throw (d + 1), m, Ω⟩ ⟨k, .throw d, m, Ω⟩
  | catchRet {k : StmtCtx} {v : Val} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCatch :: k, .ret v, m, Ω⟩ ⟨k, .ret v, m, Ω⟩
  | catchGoto {k : StmtCtx} {l : String} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCatch :: k, .goto l, m, Ω⟩ ⟨k, .goto l, m, Ω⟩
  | catchSwitch {k : StmtCtx} {c : Option ℤ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kCatch :: k, .switch c, m, Ω⟩ ⟨k, .switch c, m, Ω⟩
  | labelDown {k : StmtCtx} {l : String} {s : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨k, .down (.sLabel l s), m, Ω⟩ ⟨.kLabel l s :: k, .down s, m, Ω⟩
  | labelUp {k : StmtCtx} {l : String} {s : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kLabel l s :: k, .up, m, Ω⟩ ⟨k, .up, m, Ω⟩
  | labelRet {k : StmtCtx} {l : String} {s : CStmt} {v : Val} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kLabel l s :: k, .ret v, m, Ω⟩ ⟨k, .ret v, m, Ω⟩
  | labelThrow {k : StmtCtx} {l : String} {s : CStmt} {d : ℕ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kLabel l s :: k, .throw d, m, Ω⟩ ⟨k, .throw d, m, Ω⟩
  | labelGotoNe {k : StmtCtx} {l l' : String} {s : CStmt} {m : Mem} {Ω : Lockset} :
      l' ≠ l → s.hasLabel l' = false →
      RCStep K Γ δ ρ ⟨.kLabel l s :: k, .goto l', m, Ω⟩ ⟨k, .goto l', m, Ω⟩
  | labelGotoIn {k : StmtCtx} {l l' : String} {s : CStmt} {m : Mem} {Ω : Lockset} :
      l' ≠ l → s.hasLabel l' = true →
      RCStep K Γ δ ρ ⟨.kLabel l s :: k, .goto l', m, Ω⟩ ⟨.kLabel l s :: k, .findLabel l' s, m, Ω⟩
  | labelGotoEq {k : StmtCtx} {l : String} {s : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kLabel l s :: k, .goto l, m, Ω⟩ ⟨.kLabel l s :: k, .down s, m, ∅⟩
  | labelSwitch {k : StmtCtx} {l : String} {s : CStmt} {c : Option ℤ} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨.kLabel l s :: k, .switch c, m, Ω⟩ ⟨k, .switch c, m, Ω⟩
  | findLabelEq {k : StmtCtx} {l : String} {s : CStmt} {m : Mem} {Ω : Lockset} :
      RCStep K Γ δ ρ ⟨k, .findLabel l (.sLabel l s), m, Ω⟩ ⟨.kLabel l s :: k, .down s, m, ∅⟩
  | findLabelNe {k : StmtCtx} {l l' : String} {s : CStmt} {m : Mem} {Ω : Lockset} :
      l ≠ l' → s.hasLabel l = true →
      RCStep K Γ δ ρ ⟨k, .findLabel l (.sLabel l' s), m, Ω⟩
        ⟨.kLabel l' s :: k, .findLabel l s, m, Ω⟩
  | findLabelCompL {k : StmtCtx} {l : String} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      s1.hasLabel l = true →
      RCStep K Γ δ ρ ⟨k, .findLabel l (.sComp s1 s2), m, Ω⟩
        ⟨.kCompL s1 s2 :: k, .findLabel l s1, m, Ω⟩
  | findLabelCompR {k : StmtCtx} {l : String} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      s2.hasLabel l = true →
      RCStep K Γ δ ρ ⟨k, .findLabel l (.sComp s1 s2), m, Ω⟩
        ⟨.kCompR s1 s2 :: k, .findLabel l s2, m, Ω⟩
  | findLabelLoop {k : StmtCtx} {l : String} {s : CStmt} {m : Mem} {Ω : Lockset} :
      s.hasLabel l = true →
      RCStep K Γ δ ρ ⟨k, .findLabel l (.sLoop s), m, Ω⟩ ⟨.kLoop s :: k, .findLabel l s, m, Ω⟩
  | findLabelIfL {k : StmtCtx} {l : String} {e : CExpr} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      s1.hasLabel l = true →
      RCStep K Γ δ ρ ⟨k, .findLabel l (.sIf e s1 s2), m, Ω⟩
        ⟨.kIfL e s1 s2 :: k, .findLabel l s1, m, Ω⟩
  | findLabelIfR {k : StmtCtx} {l : String} {e : CExpr} {s1 s2 : CStmt} {m : Mem} {Ω : Lockset} :
      s2.hasLabel l = true →
      RCStep K Γ δ ρ ⟨k, .findLabel l (.sIf e s1 s2), m, Ω⟩
        ⟨.kIfR e s1 s2 :: k, .findLabel l s2, m, Ω⟩
  | findLabelCatch {k : StmtCtx} {l : String} {s : CStmt} {m : Mem} {Ω : Lockset} :
      s.hasLabel l = true →
      RCStep K Γ δ ρ ⟨k, .findLabel l (.sCatch s), m, Ω⟩ ⟨.kCatch :: k, .findLabel l s, m, Ω⟩
  | findLabelSwitch {k : StmtCtx} {l : String} {e : CExpr} {s : CStmt} {m : Mem} {Ω : Lockset} :
      s.hasLabel l = true →
      RCStep K Γ δ ρ ⟨k, .findLabel l (.sSwitch e s), m, Ω⟩ ⟨.kSwitch s :: k, .findLabel l s, m, Ω⟩
  | findLabelLocal {k : StmtCtx} {l : String} {τ : CType} {s : CStmt} {m : Mem} {a : ℕ}
      {Ω : Lockset} : s.hasLabel l = true → m.trees a = none →
      RCStep K Γ δ ρ ⟨k, .findLabel l (.sLocal τ s), m, Ω⟩
        ⟨.kLocal a τ :: k, .findLabel l s, m.insert a .vIndet, Ω⟩
  | localDown {k : StmtCtx} {τ : CType} {s : CStmt} {m : Mem} {a : ℕ} {Ω : Lockset} :
      m.trees a = none →
      RCStep K Γ δ ρ ⟨k, .down (.sLocal τ s), m, Ω⟩
        ⟨.kLocal a τ :: k, .down s, m.insert a .vIndet, Ω⟩
  | localUp {k : StmtCtx} {a : ℕ} {τ : CType} {m : Mem} {Ω : Lockset} :
      m.trees a ≠ none → RCStep K Γ δ ρ ⟨.kLocal a τ :: k, .up, m, Ω⟩ ⟨k, .up, m.free a, Ω⟩
  | localRet {k : StmtCtx} {a : ℕ} {τ : CType} {v : Val} {m : Mem} {Ω : Lockset} :
      m.trees a ≠ none → RCStep K Γ δ ρ ⟨.kLocal a τ :: k, .ret v, m, Ω⟩ ⟨k, .ret v, m.free a, Ω⟩
  | localThrow {k : StmtCtx} {a : ℕ} {τ : CType} {d : ℕ} {m : Mem} {Ω : Lockset} :
      m.trees a ≠ none →
      RCStep K Γ δ ρ ⟨.kLocal a τ :: k, .throw d, m, Ω⟩ ⟨k, .throw d, m.free a, Ω⟩
  | localGoto {k : StmtCtx} {a : ℕ} {τ : CType} {l : String} {m : Mem} {Ω : Lockset} :
      m.trees a ≠ none →
      RCStep K Γ δ ρ ⟨.kLocal a τ :: k, .goto l, m, Ω⟩ ⟨k, .goto l, m.free a, Ω⟩
  | localSwitch {k : StmtCtx} {a : ℕ} {τ : CType} {c : Option ℤ} {m : Mem} {Ω : Lockset} :
      m.trees a ≠ none →
      RCStep K Γ δ ρ ⟨.kLocal a τ :: k, .switch c, m, Ω⟩ ⟨k, .switch c, m.free a, Ω⟩

/-- Reflexive-transitive closure `Γ \ δ \ ρ ⊢_s S1 ⇒* S2` of `RCStep` (`main.tex:769`). -/
abbrev RCStepStar (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack) : CState → CState → Prop :=
  Relation.ReflTransGen (RCStep K Γ δ ρ)

/-- `RCStep` packaged as an unlabelled `Cslib.LTS` transition system. -/
def rcStepLTS (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack) : Cslib.LTS CState Unit where
  Tr S _ S' := RCStep K Γ δ ρ S S'

/-- Multi-step reachability in `rcStepLTS` coincides with `RCStepStar`. -/
theorem rcStepLTS_canReach_iff (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack)
    (S1 S2 : CState) : (rcStepLTS K Γ δ ρ).CanReach S1 S2 ↔ RCStepStar K Γ δ ρ S1 S2 := by
  constructor
  · rintro ⟨μs, hmtr⟩
    induction hmtr with
    | refl => exact Relation.ReflTransGen.refl
    | stepL htr _ ih => exact Relation.ReflTransGen.head htr ih
  · intro hstar
    induction hstar with
    | refl => exact ⟨[], .refl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨μs, hmtr⟩
      exact ⟨μs ++ [()], Cslib.LTS.MTr.stepR (lts := rcStepLTS K Γ δ ρ) hmtr hstep⟩

/-- A terminal return state `CState.retVal z m` cannot take any `RCStep` transition. -/
theorem not_rcStep_retVal (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack)
    (z : ℤ) (m : Mem) (S' : CState) : ¬ RCStep K Γ δ ρ (CState.retVal z m) S' := by
  cases K; cases m; cases S'
  intro h
  cases h

/-! ### CH2O Small-Step Correctness Predicates -/

/-- Well-typed heap stack initialization: `ρ` has `n` pairwise distinct allocated addresses in
`m`, each holding an in-range integer. -/
def HeapStackInit (K : Arch) (n : ℕ) (ρ : Stack) (m : Mem) : Prop :=
  ρ.length = n ∧ ρ.Nodup ∧
  ∀ a ∈ ρ, ∃ z, m.cells a = some (.vInt z) ∧ K.inRange z

/-- Unpack the components of `HeapStackInit`. -/
theorem HeapStackInit.unpack {K : Arch} {n : ℕ} {ρ : Stack} {m : Mem}
    (h : HeapStackInit K n ρ m) :
    ρ.length = n ∧ ρ.Nodup ∧ ∀ a ∈ ρ, ∃ z, m.cells a = some (.vInt z) ∧ K.inRange z :=
  h

/-- Construct `HeapStackInit` from its three components. -/
theorem HeapStackInit.of_parts {K : Arch} {n : ℕ} {ρ : Stack} {m : Mem}
    (hlen : ρ.length = n) (hnd : ρ.Nodup)
    (hall : ∀ a ∈ ρ, ∃ z, m.cells a = some (.vInt z) ∧ K.inRange z) :
    HeapStackInit K n ρ m :=
  ⟨hlen, hnd, hall⟩

/-- Correctness of a Core C function body `s` with `n` `int` parameters in CH2O small-step
semantics (`def:ch2o_rs.exec_func_correct`, `main.tex:771-785`). -/
def ch2oRsExecFuncCorrect (K : Arch) (n : ℕ) (s : CStmt) : Prop :=
  ∀ (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack) (m₀ : Mem),
    Γ.Valid → δ.Valid K Γ → CStmtTyped K n s → HeapStackInit K n ρ m₀ →
    ∀ S, RCStepStar K Γ δ ρ (CState.init s m₀) S →
      (∃ S', RCStep K Γ δ ρ S S') ∨ (∃ z m, K.inRange z ∧ S = CState.retVal z m)

/-- Construct `ch2oRsExecFuncCorrect` from its defining safety property. -/
theorem ch2oRsExecFuncCorrect.of_forall {K : Arch} {n : ℕ} {s : CStmt}
    (h : ∀ (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack) (m₀ : Mem),
      Γ.Valid → δ.Valid K Γ → CStmtTyped K n s → HeapStackInit K n ρ m₀ →
      ∀ S, RCStepStar K Γ δ ρ (CState.init s m₀) S →
        (∃ S', RCStep K Γ δ ρ S S') ∨ (∃ z m, K.inRange z ∧ S = CState.retVal z m)) :
    ch2oRsExecFuncCorrect K n s :=
  h

/-- Correctness of a Core C program (`main` taking no parameters) in CH2O small-step semantics
(`def:ch2o_rs.exec_prog_correct`, `main.tex:786-795`). -/
def ch2oRsExecProgCorrect (K : Arch) (s : CStmt) : Prop :=
  ch2oRsExecFuncCorrect K 0 s

/-- Equivalence between `ch2oRsExecProgCorrect` and 0-parameter `ch2oRsExecFuncCorrect`. -/
theorem ch2oRsExecProgCorrect_eq_func (K : Arch) (s : CStmt) :
    ch2oRsExecProgCorrect K s ↔ ch2oRsExecFuncCorrect K 0 s := by rfl

/-- Characterization of `ch2oRsExecProgCorrect`: entering `s` with empty stack `[]` and any
initial memory `m₀` never gets stuck before returning an `int`. -/
theorem ch2oRsExecProgCorrect_iff (K : Arch) (s : CStmt) :
    ch2oRsExecProgCorrect K s ↔
      ∀ (Γ : TypeEnv) (δ : FunEnv) (m₀ : Mem),
        Γ.Valid → δ.Valid K Γ → CStmtTyped K 0 s →
        ∀ S, RCStepStar K Γ δ [] (CState.init s m₀) S →
          (∃ S', RCStep K Γ δ [] S S') ∨ (∃ z m, K.inRange z ∧ S = CState.retVal z m) := by
  constructor
  · intro h Γ δ m₀ hΓ hδ ht S hstar
    exact h Γ δ [] m₀ hΓ hδ ht ⟨rfl, List.nodup_nil, fun _ ha => by simp at ha⟩ S hstar
  · intro h Γ δ ρ m₀ hΓ hδ ht hinit S hstar
    have hρ : ρ = [] := List.eq_nil_of_length_eq_zero hinit.1
    subst hρ
    exact h Γ δ m₀ hΓ hδ ht S hstar

end Papers.arxiv_2308_15567
