module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liye Guo, Cynthia Kop, "Higher-Order LCTRSs
   and Their Termination", arXiv:2307.13519, https://arxiv.org/abs/2307.13519. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13519.Termination


/-!
# CPS Factorial Example (`main.tex:305-340, 496-505`)

This module formalizes the continuation-passing style (CPS) factorial LCSTRS from Sections 2 and 3
of *Higher-Order LCTRSs and Their Termination* (`arXiv:2307.13519`, lines 305–340 and 496–505),
proves its concrete rewrite sequence and termination via HORPO, and records the Rule 1 `[⊤]` vs.
`[n = n]` formalization note.

## Main definitions

- `ExampleSort`, `ExampleFun`, `ExampleVar`, `exampleSig`, `exampleInterp`: signature and standard
  integer/Boolean interpretation for the CPS factorial LCSTRS.
- `exampleRule1`–`exampleRule4`, `exampleRules`: the four rules of `main.tex:307-310`.
- `exampleRule1Eq`, `exampleRulesEq`: equivalent variant with `[n = n]` on Rule 1.
- `exampleHorpoParams`: concrete HORPO parameter tuple satisfying `main.tex:501-504`.

## Main results

- `example_rewrite_sequence`: formalization of the rewrite sequence in `main.tex:334-340`
  (continued to the normal form `exit 1`).
- `exampleRule1_not_horpo_top`: under the literal definition of clause (U6) (`main.tex:456`),
  `init ≻_⊤ fact n exit` fails for every `HorpoParams` because `n ∉ Var(⊤) = ∅`.
- `exampleRule1_oriented_by_top`: `≻_⊤` nevertheless directly orients Rule 1 (`Orients`) for any
  `P` with `init ▶ fact` and `init ▶ exit`.
- `exampleRule1_respects_iff_eq` and `exampleRule1Eq_horpo`: replacing `[⊤]` with `[n = n]`
  preserves respecting substitutions identically and satisfies symbolic `HorpoStrict`.
- `exampleRules_terminating_of_params` and `exampleRules_terminating`: termination of the CPS
  factorial LCSTRS (`main.tex:496-505`).
-/

public section

namespace Papers.arxiv_2307_13519

/-! ### CPS Factorial Signature and Standard Interpretation (`main.tex:305-329`) -/

/-- Base sorts of the CPS factorial LCSTRS: Booleans, integers, and result sort. -/
inductive ExampleSort : Type
  /-- Boolean theory sort `𝔹`. -/
  | bool : ExampleSort
  /-- Integer theory sort `ℤ`. -/
  | int : ExampleSort
  /-- Non-theory result sort. -/
  | res : ExampleSort
  deriving DecidableEq

/-- Function symbols of the CPS factorial LCSTRS (`main.tex:307-320, 501-504`). -/
inductive ExampleFun : Type
  /-- Boolean value `⊥`. -/
  | bot : ExampleFun
  /-- Boolean value `⊤`. -/
  | top : ExampleFun
  /-- Integer literal value `z : ℤ`. -/
  | intVal : ℤ → ExampleFun
  /-- Integer subtraction `-`. -/
  | sub : ExampleFun
  /-- Integer multiplication `*`. -/
  | mul : ExampleFun
  /-- Integer comparison `≤`. -/
  | le : ExampleFun
  /-- Integer comparison `>`. -/
  | gt : ExampleFun
  /-- Integer equality `=`. -/
  | eqInt : ExampleFun
  /-- Well-founded theory order `⊐_𝔹` (empty relation on `Bool`). -/
  | gtBool : ExampleFun
  /-- Reflexive closure `⊒_𝔹` (equality on `Bool`). -/
  | geBool : ExampleFun
  /-- Well-founded theory order `⊐_ℤ` (`λ x y. x > 0 ∧ x > y`). -/
  | gtInt : ExampleFun
  /-- Reflexive closure `⊒_ℤ`. -/
  | geInt : ExampleFun
  /-- Program start symbol `init`. -/
  | init : ExampleFun
  /-- Program exit continuation `exit`. -/
  | exit : ExampleFun
  /-- Continuation-passing factorial `fact`. -/
  | fact : ExampleFun
  /-- Continuation composition `comp`. -/
  | comp : ExampleFun
  deriving DecidableEq

/-- Variables of the CPS factorial LCSTRS (`main.tex:307-310`). -/
inductive ExampleVar : Type
  /-- Integer variable `n`. -/
  | n : ExampleVar
  /-- Integer variable `x`. -/
  | x : ExampleVar
  /-- Integer function variable `f : ℤ → ℤ`. -/
  | f : ExampleVar
  /-- Continuation variable `k : ℤ → res`. -/
  | k : ExampleVar
  /-- Continuation variable `g : ℤ → res`. -/
  | g : ExampleVar
  deriving DecidableEq

/-- Predicate identifying the theory sorts `bool` and `int`. -/
abbrev exampleIsTheorySort : ExampleSort → Prop
  | .bool => True
  | .int => True
  | .res => False

/-- Predicate identifying theory function symbols in `ExampleFun`. -/
abbrev exampleIsTheoryFun : ExampleFun → Prop
  | .init | .exit | .fact | .comp => False
  | _ => True

/-- Types of function symbols in the CPS factorial signature. -/
abbrev exampleFunTy : ExampleFun → Ty ExampleSort
  | .bot | .top => .sort .bool
  | .intVal _ => .sort .int
  | .sub | .mul => .arr (.sort .int) (.arr (.sort .int) (.sort .int))
  | .le | .gt | .eqInt | .gtInt | .geInt =>
    .arr (.sort .int) (.arr (.sort .int) (.sort .bool))
  | .gtBool | .geBool => .arr (.sort .bool) (.arr (.sort .bool) (.sort .bool))
  | .init => .sort .res
  | .exit => .arr (.sort .int) (.sort .res)
  | .fact => .arr (.sort .int) (.arr (.arr (.sort .int) (.sort .res)) (.sort .res))
  | .comp =>
    .arr (.arr (.sort .int) (.sort .res))
      (.arr (.arr (.sort .int) (.sort .int)) (.arr (.sort .int) (.sort .res)))

/-- Types of variables in the CPS factorial signature. -/
abbrev exampleVarTy : ExampleVar → Ty ExampleSort
  | .n | .x => .sort .int
  | .f => .arr (.sort .int) (.sort .int)
  | .k | .g => .arr (.sort .int) (.sort .res)

/-- Signature of the CPS factorial LCSTRS. -/
abbrev exampleSig : Signature.{0} where
  BaseSort := ExampleSort
  isTheorySort := exampleIsTheorySort
  FunSym := ExampleFun
  isTheoryFun := exampleIsTheoryFun
  Var := ExampleVar
  funTy := exampleFunTy
  varTy := exampleVarTy
  boolSort := .bool
  boolSort_theory := trivial
  botSym := .bot
  topSym := .top
  botSym_theory := trivial
  topSym_theory := trivial
  botSym_ty := rfl
  topSym_ty := rfl
  theoryFun_isTheoryTy f hf := by
    cases f <;> first | exact hf.elim | exact .sort trivial |
      exact .arr trivial (.arr trivial (.sort trivial))

/-- The integer theory sort of `exampleSig`. -/
abbrev exampleIntSort : exampleSig.TheorySort := ⟨.int, trivial⟩

/-- Carrier sets for theory sorts of `exampleSig`. -/
abbrev exampleCarrier : exampleSig.TheorySort → Type
  | ⟨.bool, _⟩ => Bool
  | ⟨.int, _⟩ => ℤ
  | ⟨.res, h⟩ => False.elim h

/-- Standard interpretation of theory function symbols in `exampleSig`. -/
abbrev exampleFunInterp :
    ∀ (f : ExampleFun) (hf : exampleIsTheoryFun f),
      ((exampleFunTy f).toTheoryTy (exampleSig.theoryFun_isTheoryTy f hf)).interp exampleCarrier
  | .bot, _ => false
  | .top, _ => true
  | .intVal z, _ => z
  | .sub, _ => fun (a b : ℤ) ↦ a - b
  | .mul, _ => fun (a b : ℤ) ↦ a * b
  | .le, _ => fun (a b : ℤ) ↦ decide (a ≤ b)
  | .gt, _ => fun (a b : ℤ) ↦ decide (a > b)
  | .eqInt, _ => fun (a b : ℤ) ↦ decide (a = b)
  | .gtBool, _ => fun (_ _ : Bool) ↦ false
  | .geBool, _ => fun (a b : Bool) ↦ decide (a = b)
  | .gtInt, _ => fun (a b : ℤ) ↦ decide (a > 0 ∧ a > b)
  | .geInt, _ => fun (a b : ℤ) ↦ decide (a = b ∨ (a > 0 ∧ a > b))
  | .init, hf | .exit, hf | .fact, hf | .comp, hf => False.elim hf

/-- Standard interpretation of the CPS factorial LCSTRS (`main.tex:319-320`). -/
abbrev exampleInterp : Interpretation.{0, 0} exampleSig where
  Carrier := exampleCarrier
  funInterp := exampleFunInterp
  value_bijective s := by
    rcases s with ⟨srt, hsrt⟩
    cases srt with
    | res => exact hsrt.elim
    | bool =>
      constructor
      · rintro ⟨f₁, hf₁, hty₁⟩ ⟨f₂, hf₂, hty₂⟩ heq
        apply Subtype.ext
        change exampleFunTy f₁ = .sort .bool at hty₁
        change exampleFunTy f₂ = .sort .bool at hty₂
        cases f₁ <;> cases hty₁
        all_goals (cases f₂ <;> cases hty₂)
        · rfl
        · have hne : false = true := heq; cases hne
        · have hne : true = false := heq; cases hne
        · rfl
      · intro b
        cases b with
        | false => exact ⟨⟨.bot, trivial, rfl⟩, rfl⟩
        | true => exact ⟨⟨.top, trivial, rfl⟩, rfl⟩
    | int =>
      constructor
      · rintro ⟨f₁, hf₁, hty₁⟩ ⟨f₂, hf₂, hty₂⟩ heq
        apply Subtype.ext
        change exampleFunTy f₁ = .sort .int at hty₁
        change exampleFunTy f₂ = .sort .int at hty₂
        cases f₁ <;> cases hty₁
        cases f₂ <;> cases hty₂
        rename_i z₁ z₂
        change z₁ = z₂ at heq
        exact congrArg ExampleFun.intVal heq
      · intro z
        exact ⟨⟨.intVal z, trivial, rfl⟩, rfl⟩
  boolEquiv := Equiv.refl Bool
  bot_interp := rfl
  top_interp := rfl

/-! ### Term Builders and CPS Factorial Rules (`main.tex:307-311`) -/

/-- Helper constructor for integer value terms. -/
def exInt (z : ℤ) : Term exampleSig := Term.funSym exampleSig (.intVal z)

/-- Helper constructor for `init`. -/
def exInit : Term exampleSig := Term.funSym exampleSig .init

/-- Helper constructor for `exit`. -/
def exExit : Term exampleSig := Term.funSym exampleSig .exit

/-- Helper constructor for `exit t`. -/
def exExitApp (t : Term exampleSig) (ht : t.ty = .sort .int) : Term exampleSig :=
  (Term.funSym exampleSig .exit).app t (by rw [Term.ty_funSym, ht])

/-- Helper constructor for `fact a k`. -/
def exFact (a k : Term exampleSig) (ha : a.ty = .sort .int)
    (hk : k.ty = .arr (.sort .int) (.sort .res)) : Term exampleSig :=
  ((Term.funSym exampleSig .fact).app a (by rw [Term.ty_funSym, ha])).app k
    (by rw [Term.ty_app, hk])

/-- Helper constructor for partial application `comp g f`. -/
def exComp2 (g f : Term exampleSig) (hg : g.ty = .arr (.sort .int) (.sort .res))
    (hf : f.ty = .arr (.sort .int) (.sort .int)) : Term exampleSig :=
  ((Term.funSym exampleSig .comp).app g (by rw [Term.ty_funSym, hg])).app f
    (by rw [Term.ty_app, hf])

/-- Helper constructor for full application `comp g f x`. -/
def exComp3 (g f x : Term exampleSig) (hg : g.ty = .arr (.sort .int) (.sort .res))
    (hf : f.ty = .arr (.sort .int) (.sort .int)) (hx : x.ty = .sort .int) : Term exampleSig :=
  (((Term.funSym exampleSig .comp).app g (by rw [Term.ty_funSym, hg])).app f
    (by rw [Term.ty_app, hf])).app x (by rw [Term.ty_app, hx])

/-- Helper constructor for subtraction `a - b`. -/
def exSub (a b : Term exampleSig) (ha : a.ty = .sort .int) (hb : b.ty = .sort .int) :
    Term exampleSig :=
  ((Term.funSym exampleSig .sub).app a (by rw [Term.ty_funSym, ha])).app b
    (by rw [Term.ty_app, hb])

/-- Helper constructor for partially applied multiplication `(* a)`. -/
def exMul1 (a : Term exampleSig) (ha : a.ty = .sort .int) : Term exampleSig :=
  (Term.funSym exampleSig .mul).app a (by rw [Term.ty_funSym, ha])

/-- Helper constructor for full multiplication `a * b`. -/
def exMul (a b : Term exampleSig) (ha : a.ty = .sort .int) (hb : b.ty = .sort .int) :
    Term exampleSig :=
  ((Term.funSym exampleSig .mul).app a (by rw [Term.ty_funSym, ha])).app b
    (by rw [Term.ty_app, hb])

/-- Helper constructor for binary integer predicate applications (`≤`, `>`, `=`). -/
def exIntPred (sym : ExampleFun)
    (hsym : exampleSig.funTy sym = .arr (.sort .int) (.arr (.sort .int) (.sort .bool)))
    (a b : Term exampleSig) (ha : a.ty = .sort .int) (hb : b.ty = .sort .int) : Term exampleSig :=
  ((Term.funSym exampleSig sym).app a (by rw [Term.ty_funSym, hsym, ha])).app b
    (by rw [Term.ty_app, hb])

/-- Type of an integer literal term. -/
theorem ty_exInt (z : ℤ) : (exInt z).ty = .sort .int := Term.ty_funSym _

/-- Type of `init`. -/
theorem ty_exInit : exInit.ty = .sort .res := Term.ty_funSym _

/-- Type of `exit`. -/
theorem ty_exExit : exExit.ty = .arr (.sort .int) (.sort .res) := Term.ty_funSym _

/-- Type of `exit t`. -/
theorem ty_exExitApp (t : Term exampleSig) (ht : t.ty = .sort .int) :
    (exExitApp t ht).ty = .sort .res := by
  unfold exExitApp; exact Term.ty_app _ _ _

/-- Type of `fact a k`. -/
theorem ty_exFact (a k : Term exampleSig) (ha : a.ty = .sort .int)
    (hk : k.ty = .arr (.sort .int) (.sort .res)) : (exFact a k ha hk).ty = .sort .res := by
  unfold exFact; exact Term.ty_app _ _ _

/-- Type of `comp g f`. -/
theorem ty_exComp2 (g f : Term exampleSig) (hg : g.ty = .arr (.sort .int) (.sort .res))
    (hf : f.ty = .arr (.sort .int) (.sort .int)) :
    (exComp2 g f hg hf).ty = .arr (.sort .int) (.sort .res) := by
  unfold exComp2; exact Term.ty_app _ _ _

/-- Type of `comp g f x`. -/
theorem ty_exComp3 (g f x : Term exampleSig) (hg : g.ty = .arr (.sort .int) (.sort .res))
    (hf : f.ty = .arr (.sort .int) (.sort .int)) (hx : x.ty = .sort .int) :
    (exComp3 g f x hg hf hx).ty = .sort .res := by
  unfold exComp3; exact Term.ty_app _ _ _

/-- Type of `a - b`. -/
theorem ty_exSub (a b : Term exampleSig) (ha : a.ty = .sort .int) (hb : b.ty = .sort .int) :
    (exSub a b ha hb).ty = .sort .int := by
  unfold exSub; exact Term.ty_app _ _ _

/-- Type of `(* a)`. -/
theorem ty_exMul1 (a : Term exampleSig) (ha : a.ty = .sort .int) :
    (exMul1 a ha).ty = .arr (.sort .int) (.sort .int) := by
  unfold exMul1; exact Term.ty_app _ _ _

/-- Type of `a * b`. -/
theorem ty_exMul (a b : Term exampleSig) (ha : a.ty = .sort .int) (hb : b.ty = .sort .int) :
    (exMul a b ha hb).ty = .sort .int := by
  unfold exMul; exact Term.ty_app _ _ _

/-- Type of a binary integer predicate application. -/
theorem ty_exIntPred (sym : ExampleFun)
    (hsym : exampleSig.funTy sym = .arr (.sort .int) (.arr (.sort .int) (.sort .bool)))
    (a b : Term exampleSig) (ha : a.ty = .sort .int) (hb : b.ty = .sort .int) :
    (exIntPred sym hsym a b ha hb).ty = .sort .bool := by
  unfold exIntPred; exact Term.ty_app _ _ _

/-- Variable term `n`. -/
def exVarN : Term exampleSig := Term.var exampleSig .n
/-- Variable term `x`. -/
def exVarX : Term exampleSig := Term.var exampleSig .x
/-- Variable term `f`. -/
def exVarF : Term exampleSig := Term.var exampleSig .f
/-- Variable term `k`. -/
def exVarK : Term exampleSig := Term.var exampleSig .k
/-- Variable term `g`. -/
def exVarG : Term exampleSig := Term.var exampleSig .g

private theorem ty_exVarN : exVarN.ty = .sort .int := Term.ty_var (sig := exampleSig) .n
private theorem ty_exVarX : exVarX.ty = .sort .int := Term.ty_var (sig := exampleSig) .x
private theorem ty_exVarF : exVarF.ty = .arr (.sort .int) (.sort .int) :=
  Term.ty_var (sig := exampleSig) .f
private theorem ty_exVarK : exVarK.ty = .arr (.sort .int) (.sort .res) :=
  Term.ty_var (sig := exampleSig) .k
private theorem ty_exVarG : exVarG.ty = .arr (.sort .int) (.sort .res) :=
  Term.ty_var (sig := exampleSig) .g

private theorem pre_exInt (z : ℤ) : (exInt z).pre = .funSym (.intVal z) := by
  unfold exInt; exact Term.pre_funSym _
private theorem pre_exInit : exInit.pre = .funSym .init := by
  unfold exInit; exact Term.pre_funSym _
private theorem pre_exExit : exExit.pre = .funSym .exit := by
  unfold exExit; exact Term.pre_funSym _
private theorem pre_exExitApp (t : Term exampleSig) (ht : t.ty = .sort .int) :
    (exExitApp t ht).pre = .app (.funSym .exit) t.pre := by
  unfold exExitApp; rw [Term.pre_app, Term.pre_funSym]
private theorem pre_exFact (a k : Term exampleSig) (ha : a.ty = .sort .int)
    (hk : k.ty = .arr (.sort .int) (.sort .res)) :
    (exFact a k ha hk).pre = .app (.app (.funSym .fact) a.pre) k.pre := by
  unfold exFact; rw [Term.pre_app, Term.pre_app, Term.pre_funSym]
private theorem pre_exComp2 (g f : Term exampleSig) (hg : g.ty = .arr (.sort .int) (.sort .res))
    (hf : f.ty = .arr (.sort .int) (.sort .int)) :
    (exComp2 g f hg hf).pre = .app (.app (.funSym .comp) g.pre) f.pre := by
  unfold exComp2; rw [Term.pre_app, Term.pre_app, Term.pre_funSym]
private theorem pre_exComp3 (g f x : Term exampleSig) (hg : g.ty = .arr (.sort .int) (.sort .res))
    (hf : f.ty = .arr (.sort .int) (.sort .int)) (hx : x.ty = .sort .int) :
    (exComp3 g f x hg hf hx).pre = .app (.app (.app (.funSym .comp) g.pre) f.pre) x.pre := by
  unfold exComp3; rw [Term.pre_app, Term.pre_app, Term.pre_app, Term.pre_funSym]
private theorem pre_exSub (a b : Term exampleSig) (ha : a.ty = .sort .int)
    (hb : b.ty = .sort .int) :
    (exSub a b ha hb).pre = .app (.app (.funSym .sub) a.pre) b.pre := by
  unfold exSub; rw [Term.pre_app, Term.pre_app, Term.pre_funSym]
private theorem pre_exMul1 (a : Term exampleSig) (ha : a.ty = .sort .int) :
    (exMul1 a ha).pre = .app (.funSym .mul) a.pre := by
  unfold exMul1; rw [Term.pre_app, Term.pre_funSym]
private theorem pre_exMul (a b : Term exampleSig) (ha : a.ty = .sort .int)
    (hb : b.ty = .sort .int) :
    (exMul a b ha hb).pre = .app (.app (.funSym .mul) a.pre) b.pre := by
  unfold exMul; rw [Term.pre_app, Term.pre_app, Term.pre_funSym]
private theorem pre_exIntPred (sym : ExampleFun)
    (hsym : exampleSig.funTy sym = .arr (.sort .int) (.arr (.sort .int) (.sort .bool)))
    (a b : Term exampleSig) (ha : a.ty = .sort .int) (hb : b.ty = .sort .int) :
    (exIntPred sym hsym a b ha hb).pre = .app (.app (.funSym sym) a.pre) b.pre := by
  unfold exIntPred; rw [Term.pre_app, Term.pre_app, Term.pre_funSym]
private theorem pre_exVarN : exVarN.pre = .var .n := by unfold exVarN; exact Term.pre_var _
private theorem pre_exVarX : exVarX.pre = .var .x := by unfold exVarX; exact Term.pre_var _
private theorem pre_exVarF : exVarF.pre = .var .f := by unfold exVarF; exact Term.pre_var _
private theorem pre_exVarK : exVarK.pre = .var .k := by unfold exVarK; exact Term.pre_var _
private theorem pre_exVarG : exVarG.pre = .var .g := by unfold exVarG; exact Term.pre_var _

private theorem isValue_exInt (z : ℤ) : (exInt z).IsValue :=
  (Term.isValue_iff _).mpr ⟨.intVal z, rfl, ⟨trivial, trivial⟩⟩

/-- Constraint `[n ≤ 0]`. -/
def exampleConstraintLe : LogicalConstraint exampleSig where
  term := exIntPred .le rfl exVarN (exInt 0) ty_exVarN (ty_exInt 0)
  is_theory := by
    unfold exIntPred exVarN exInt
    rw [Term.isTheory_app_iff, Term.isTheory_app_iff, Term.isTheory_funSym, Term.isTheory_funSym]
    exact ⟨⟨trivial, Term.isTheory_var (sig := exampleSig) .n⟩, trivial⟩
  ty_eq := ty_exIntPred .le rfl exVarN (exInt 0) ty_exVarN (ty_exInt 0)
  vars_theory_sort v hv := by
    unfold exIntPred exVarN exInt at hv
    simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
      Set.mem_singleton_iff] at hv
    subst hv
    trivial

/-- Constraint `[n > 0]`. -/
def exampleConstraintGt : LogicalConstraint exampleSig where
  term := exIntPred .gt rfl exVarN (exInt 0) ty_exVarN (ty_exInt 0)
  is_theory := by
    unfold exIntPred exVarN exInt
    rw [Term.isTheory_app_iff, Term.isTheory_app_iff, Term.isTheory_funSym, Term.isTheory_funSym]
    exact ⟨⟨trivial, Term.isTheory_var (sig := exampleSig) .n⟩, trivial⟩
  ty_eq := ty_exIntPred .gt rfl exVarN (exInt 0) ty_exVarN (ty_exInt 0)
  vars_theory_sort v hv := by
    unfold exIntPred exVarN exInt at hv
    simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
      Set.mem_singleton_iff] at hv
    subst hv
    trivial

/-- Semantically equivalent tautological constraint `[n = n]` with `Var(n = n) = {n}`. -/
def exampleConstraintEq : LogicalConstraint exampleSig where
  term := exIntPred .eqInt rfl exVarN exVarN ty_exVarN ty_exVarN
  is_theory := by
    unfold exIntPred exVarN
    rw [Term.isTheory_app_iff, Term.isTheory_app_iff, Term.isTheory_funSym]
    exact ⟨⟨trivial, Term.isTheory_var (sig := exampleSig) .n⟩,
      Term.isTheory_var (sig := exampleSig) .n⟩
  ty_eq := ty_exIntPred .eqInt rfl exVarN exVarN ty_exVarN ty_exVarN
  vars_theory_sort v hv := by
    unfold exIntPred exVarN at hv
    simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_self,
      Set.mem_singleton_iff] at hv
    subst hv
    trivial

/-- Rule 1 (`main.tex:307`): `init → fact n exit [⊤]`. -/
def exampleRule1 : RewriteRule exampleSig where
  lhs := exInit
  rhs := exFact exVarN exExit ty_exVarN ty_exExit
  constraint := .top exampleSig
  ty_eq := (ty_exInit).trans (ty_exFact ..).symm
  lhs_not_theory := by
    unfold exInit
    rw [Term.isTheory_funSym]
    exact id
  fresh_vars_theory_sort v hv := by
    have hv' := hv.1
    unfold exFact exVarN exExit at hv'
    simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
      Set.mem_singleton_iff] at hv'
    subst hv'
    trivial

/-- Semantically equivalent variant of Rule 1 with constraint `[n = n]`:
`init → fact n exit [n = n]`. -/
def exampleRule1Eq : RewriteRule exampleSig where
  lhs := exInit
  rhs := exFact exVarN exExit ty_exVarN ty_exExit
  constraint := exampleConstraintEq
  ty_eq := exampleRule1.ty_eq
  lhs_not_theory := exampleRule1.lhs_not_theory
  fresh_vars_theory_sort := exampleRule1.fresh_vars_theory_sort

/-- Rule 2 (`main.tex:308`): `fact n k → k 1 [n ≤ 0]`. -/
def exampleRule2 : RewriteRule exampleSig where
  lhs := exFact exVarN exVarK ty_exVarN ty_exVarK
  rhs := exVarK.app (exInt 1) (by rw [ty_exVarK, ty_exInt])
  constraint := exampleConstraintLe
  ty_eq := (ty_exFact ..).trans (Term.ty_app ..).symm
  lhs_not_theory := by
    unfold exFact
    rw [Term.isTheory_app_iff, Term.isTheory_app_iff, Term.isTheory_funSym]
    rintro ⟨⟨h, _⟩, _⟩
    exact h
  fresh_vars_theory_sort v hv := by
    exfalso
    rcases hv with ⟨hr, hl⟩
    apply hl
    unfold exVarK exInt at hr
    simp only [Term.vars_app, Term.vars_var, Term.vars_funSym, Set.union_empty,
      Set.mem_singleton_iff] at hr
    subst hr
    unfold exFact exVarN exVarK
    simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.mem_union,
      Set.mem_singleton_iff, or_true]

/-- Rule 3 (`main.tex:309`): `comp g f x → g (f x) [⊤]`. -/
def exampleRule3 : RewriteRule exampleSig where
  lhs := exComp3 exVarG exVarF exVarX ty_exVarG ty_exVarF ty_exVarX
  rhs := exVarG.app (exVarF.app exVarX (by rw [ty_exVarF, ty_exVarX]))
    (by rw [ty_exVarG, Term.ty_app])
  constraint := .top exampleSig
  ty_eq := (ty_exComp3 ..).trans (Term.ty_app ..).symm
  lhs_not_theory := by
    unfold exComp3
    rw [Term.isTheory_app_iff, Term.isTheory_app_iff, Term.isTheory_app_iff, Term.isTheory_funSym]
    rintro ⟨⟨⟨h, _⟩, _⟩, _⟩
    exact h
  fresh_vars_theory_sort v hv := by
    exfalso
    rcases hv with ⟨hr, hl⟩
    apply hl
    unfold exVarG exVarF exVarX at hr
    simp only [Term.vars_app, Term.vars_var, Set.mem_union, Set.mem_singleton_iff] at hr
    unfold exComp3 exVarG exVarF exVarX
    simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.mem_union,
      Set.mem_singleton_iff]
    rcases hr with rfl | rfl | rfl <;> tauto

/-- Rule 4 (`main.tex:310`): `fact n k → fact (n - 1) (comp k (* n)) [n > 0]`. -/
def exampleRule4 : RewriteRule exampleSig where
  lhs := exFact exVarN exVarK ty_exVarN ty_exVarK
  rhs := exFact (exSub exVarN (exInt 1) ty_exVarN (ty_exInt 1))
    (exComp2 exVarK (exMul1 exVarN ty_exVarN) ty_exVarK (ty_exMul1 ..))
    (ty_exSub ..) (ty_exComp2 ..)
  constraint := exampleConstraintGt
  ty_eq := (ty_exFact ..).trans (ty_exFact ..).symm
  lhs_not_theory := exampleRule2.lhs_not_theory
  fresh_vars_theory_sort v hv := by
    exfalso
    rcases hv with ⟨hr, hl⟩
    apply hl
    unfold exFact exSub exComp2 exMul1 exVarN exVarK exInt at hr
    simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
      Set.mem_union, Set.mem_singleton_iff] at hr
    unfold exFact exVarN exVarK
    simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.mem_union,
      Set.mem_singleton_iff]
    rcases hr with rfl | rfl | rfl <;> tauto

/-- The set `R` of four CPS factorial rewrite rules (`main.tex:307-310`). -/
def exampleRules : Set (RewriteRule exampleSig) :=
  {exampleRule1, exampleRule2, exampleRule3, exampleRule4}

/-- Equivalent rule set with `[n = n]` in place of `[⊤]` on Rule 1. -/
def exampleRulesEq : Set (RewriteRule exampleSig) :=
  {exampleRule1Eq, exampleRule2, exampleRule3, exampleRule4}

/-! ### Evaluation Helpers for `exampleInterp` -/

/-- Every value of sort `int` in `exampleSig` is `exInt z` for a unique integer `z`. -/
private theorem value_int_eq_exInt {v : Term exampleSig} (hv : v.IsValue)
    (hty : v.ty = .sort .int) : ∃ z : ℤ, v = exInt z := by
  rcases (Term.isValue_iff v).mp hv with ⟨f, rfl, hf_th, _⟩
  rw [Term.ty_funSym] at hty
  cases f with
  | intVal z => exact ⟨z, rfl⟩
  | bot | top | sub | mul | le | gt | eqInt | gtBool | geBool | gtInt | geInt |
    init | exit | fact | comp => cases hty

private theorem evalSort_exInt (z : ℤ) (hgt : (exInt z).IsGroundTheory) :
    exampleInterp.evalSort (exInt z) hgt exampleIntSort (ty_exInt z) = z := by
  have h := exampleInterp.evalSort_funSym (.intVal z) trivial exampleIntSort rfl hgt
  exact h

private theorem evalSort_exSub (a b : Term exampleSig) (ha : a.ty = .sort .int)
    (hb : b.ty = .sort .int) (hgt : (exSub a b ha hb).IsGroundTheory)
    (hgta : a.IsGroundTheory) (hgtb : b.IsGroundTheory) :
    (exampleInterp.evalSort (exSub a b ha hb) hgt exampleIntSort (ty_exSub a b ha hb) : ℤ) =
      (exampleInterp.evalSort a hgta exampleIntSort ha : ℤ) -
        (exampleInterp.evalSort b hgtb exampleIntSort hb : ℤ) := by
  unfold exSub
  exact exampleInterp.evalSort_app₂ (f := .sub) (s₁ := exampleIntSort) (s₂ := exampleIntSort)
    (r := exampleIntSort) trivial rfl ha hb _ _ hgt hgta hgtb

private theorem isGroundTheory_exIntPred (sym : ExampleFun) (hsym_th : exampleSig.isTheoryFun sym)
    (hsym_ty : exampleSig.funTy sym = .arr (.sort .int) (.arr (.sort .int) (.sort .bool)))
    {a b : Term exampleSig} (ha : a.ty = .sort .int) (hb : b.ty = .sort .int)
    (hgta : a.IsGroundTheory) (hgtb : b.IsGroundTheory) :
    (exIntPred sym hsym_ty a b ha hb).IsGroundTheory := by
  unfold exIntPred
  exact Term.IsGroundTheory.app _
    (Term.IsGroundTheory.app _ (Term.IsGroundTheory.funSym hsym_th) hgta) hgtb

private theorem evalSort_exIntPred (sym : ExampleFun) (hsym_th : exampleSig.isTheoryFun sym)
    (hsym_ty : exampleSig.funTy sym = .arr (.sort .int) (.arr (.sort .int) (.sort .bool)))
    {a b : Term exampleSig} (ha : a.ty = .sort .int) (hb : b.ty = .sort .int)
    (hgt : (exIntPred sym hsym_ty a b ha hb).IsGroundTheory)
    (hgta : a.IsGroundTheory) (hgtb : b.IsGroundTheory) :
    exampleInterp.evalSort (exIntPred sym hsym_ty a b ha hb) hgt exampleSig.boolTheorySort
      (ty_exIntPred sym hsym_ty a b ha hb) =
      (castTyInterp (Carrier := exampleCarrier) hsym_ty (exampleFunInterp sym hsym_th) :
        ℤ → ℤ → Bool)
        (exampleInterp.evalSort a hgta exampleIntSort ha)
        (exampleInterp.evalSort b hgtb exampleIntSort hb) := by
  unfold exIntPred
  exact exampleInterp.evalSort_app₂ (f := sym) (s₁ := exampleIntSort) (s₂ := exampleIntSort)
    (r := exampleSig.boolTheorySort) hsym_th hsym_ty ha hb _ _ hgt hgta hgtb

private theorem isGroundTheory_exSub {a b : Term exampleSig} (ha : a.ty = .sort .int)
    (hb : b.ty = .sort .int) (hgta : a.IsGroundTheory) (hgtb : b.IsGroundTheory) :
    (exSub a b ha hb).IsGroundTheory := by
  unfold exSub
  exact Term.IsGroundTheory.app _
    (Term.IsGroundTheory.app _
      (Term.IsGroundTheory.funSym (sig := exampleSig) (f := ExampleFun.sub) trivial) hgta) hgtb

private theorem evalSort_exMul (a b : Term exampleSig) (ha : a.ty = .sort .int)
    (hb : b.ty = .sort .int) (hgt : (exMul a b ha hb).IsGroundTheory)
    (hgta : a.IsGroundTheory) (hgtb : b.IsGroundTheory) :
    (exampleInterp.evalSort (exMul a b ha hb) hgt exampleIntSort (ty_exMul a b ha hb) : ℤ) =
      (exampleInterp.evalSort a hgta exampleIntSort ha : ℤ) *
        (exampleInterp.evalSort b hgtb exampleIntSort hb : ℤ) := by
  unfold exMul
  exact exampleInterp.evalSort_app₂ (f := .mul) (s₁ := exampleIntSort) (s₂ := exampleIntSort)
    (r := exampleIntSort) trivial rfl ha hb _ _ hgt hgta hgtb

/-! ### Concrete Rewrite Sequence (`main.tex:334-340`) -/

private def exTerm0 : Term exampleSig := exFact (exInt 1) exExit (ty_exInt 1) ty_exExit
private def exTerm1 : Term exampleSig :=
  exFact (exSub (exInt 1) (exInt 1) (ty_exInt 1) (ty_exInt 1))
    (exComp2 exExit (exMul1 (exInt 1) (ty_exInt 1)) ty_exExit (ty_exMul1 ..))
    (ty_exSub ..) (ty_exComp2 ..)
private def exTerm2 : Term exampleSig :=
  exFact (exInt 0)
    (exComp2 exExit (exMul1 (exInt 1) (ty_exInt 1)) ty_exExit (ty_exMul1 ..))
    (ty_exInt 0) (ty_exComp2 ..)
private def exTerm3 : Term exampleSig :=
  exComp3 exExit (exMul1 (exInt 1) (ty_exInt 1)) (exInt 1)
    ty_exExit (ty_exMul1 ..) (ty_exInt 1)
private def exTerm4 : Term exampleSig :=
  exExitApp (exMul (exInt 1) (exInt 1) (ty_exInt 1) (ty_exInt 1)) (ty_exMul ..)
private def exTerm5 : Term exampleSig :=
  exExitApp (exInt 1) (ty_exInt 1)

private theorem calcRoot_exSub (a b : ℤ) :
    IsCalcRoot exampleInterp
      (exSub (exInt a) (exInt b) (ty_exInt a) (ty_exInt b)) (exInt (a - b)) := by
  refine IsCalcRoot.intro .sub exampleIntSort ?_ trivial ?_ ?_ (ty_exSub ..) (ty_exInt _)
    (isValue_exInt _) fun hgt ↦ ?_
  · unfold exSub; simp only [Term.spineHead_app, Term.spineHead_funSym]
  · intro hv; exact hv.ty_is_theory_sort
  · intro v hv
    unfold exSub at hv
    simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append, List.mem_append,
      List.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact isValue_exInt _
  · rw [evalSort_exSub _ _ _ _ hgt (isValue_exInt a).isGroundTheory
      (isValue_exInt b).isGroundTheory, evalSort_exInt, evalSort_exInt, evalSort_exInt]

private theorem calcRoot_exMul (a b : ℤ) :
    IsCalcRoot exampleInterp
      (exMul (exInt a) (exInt b) (ty_exInt a) (ty_exInt b)) (exInt (a * b)) := by
  refine IsCalcRoot.intro .mul exampleIntSort ?_ trivial ?_ ?_ (ty_exMul ..) (ty_exInt _)
    (isValue_exInt _) fun hgt ↦ ?_
  · unfold exMul; simp only [Term.spineHead_app, Term.spineHead_funSym]
  · intro hv; exact hv.ty_is_theory_sort
  · intro v hv
    unfold exMul at hv
    simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append, List.mem_append,
      List.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact isValue_exInt _
  · rw [evalSort_exMul _ _ _ _ hgt (isValue_exInt a).isGroundTheory
      (isValue_exInt b).isGroundTheory, evalSort_exInt, evalSort_exInt, evalSort_exInt]

/-- Step 1 of `main.tex:335-336`: `fact 1 exit →_R fact (1 - 1) (comp exit (* 1))`. -/
theorem example_rewrite_step1 :
    RewriteStep exampleInterp exampleRules
      (exFact (exInt 1) exExit (ty_exInt 1) ty_exExit)
      (exFact (exSub (exInt 1) (exInt 1) (ty_exInt 1) (ty_exInt 1))
        (exComp2 exExit (exMul1 (exInt 1) (ty_exInt 1)) ty_exExit (ty_exMul1 ..))
        (ty_exSub ..) (ty_exComp2 ..)) := by
  let σ : Subst exampleSig :=
    { toFun := fun v ↦ match v with
        | .n => exInt 1
        | .k => exExit
        | v => Term.var exampleSig v
      ty_eq := fun v ↦ by
        cases v <;> first | exact ty_exInt 1 | exact ty_exExit | exact Term.ty_var _ }
  have hσ : Respects exampleInterp exampleRule4 σ := by
    refine ⟨?_, ?_⟩
    · intro v hv
      rcases hv with hv | hv
      · dsimp only [exampleRule4, exampleConstraintGt, exIntPred, exVarN, exInt] at hv
        simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
          Set.mem_singleton_iff] at hv
        subst hv
        exact isValue_exInt 1
      · exfalso
        rcases hv with ⟨hr, hl⟩
        apply hl
        dsimp only [exampleRule4, exFact, exSub, exComp2, exMul1, exVarN, exVarK, exInt] at hr ⊢
        simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
          Set.mem_union, Set.mem_singleton_iff] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> tauto
    · rw [exampleInterp.evalConstraint_eq]
      have happ : σ.apply exampleRule4.constraint.term =
          exIntPred .gt rfl (exInt 1) (exInt 0) (ty_exInt 1) (ty_exInt 0) := by
        apply Term.ext
        dsimp only [exampleRule4, exampleConstraintGt]
        simp only [Subst.pre_apply, pre_exIntPred, pre_exVarN, pre_exInt,
          PreTerm.subst_app, PreTerm.subst_funSym, PreTerm.subst_var, σ]
      have hgt_r := isGroundTheory_exIntPred .gt trivial rfl (ty_exInt 1) (ty_exInt 0)
        (isValue_exInt 1).isGroundTheory (isValue_exInt 0).isGroundTheory
      rw [exampleInterp.evalSort_congr happ exampleSig.boolTheorySort _ hgt_r _ (ty_exIntPred ..),
        evalSort_exIntPred .gt trivial rfl (ty_exInt 1) (ty_exInt 0) hgt_r
          (isValue_exInt 1).isGroundTheory (isValue_exInt 0).isGroundTheory,
        evalSort_exInt, evalSort_exInt]
      rfl
  have hl : σ.apply exampleRule4.lhs = exTerm0 := by
    apply Term.ext
    dsimp only [exampleRule4, exTerm0]
    simp only [Subst.pre_apply, pre_exFact, pre_exVarN, pre_exVarK, pre_exInt, pre_exExit,
      PreTerm.subst_app, PreTerm.subst_funSym, PreTerm.subst_var, σ]
  have hr : σ.apply exampleRule4.rhs = exTerm1 := by
    apply Term.ext
    dsimp only [exampleRule4, exTerm1]
    simp only [Subst.pre_apply, pre_exFact, pre_exSub, pre_exComp2, pre_exMul1, pre_exVarN,
      pre_exVarK, pre_exInt, pre_exExit, PreTerm.subst_app, PreTerm.subst_funSym,
      PreTerm.subst_var, σ]
  change RewriteStep exampleInterp exampleRules exTerm0 exTerm1
  rw [← hl, ← hr]
  exact .rule (by simp only [exampleRules, Set.mem_insert_iff, Set.mem_singleton_iff, or_true]) hσ

/-- Step 2 of `main.tex:336-337`: calculation step
`fact (1 - 1) (comp exit (* 1)) →_∅ fact 0 (comp exit (* 1))`. -/
theorem example_rewrite_step2_calc :
    CalcStep exampleInterp
      (exFact (exSub (exInt 1) (exInt 1) (ty_exInt 1) (ty_exInt 1))
        (exComp2 exExit (exMul1 (exInt 1) (ty_exInt 1)) ty_exExit (ty_exMul1 ..))
        (ty_exSub ..) (ty_exComp2 ..))
      (exFact (exInt 0)
        (exComp2 exExit (exMul1 (exInt 1) (ty_exInt 1)) ty_exExit (ty_exMul1 ..))
        (ty_exInt 0) (ty_exComp2 ..)) := by
  unfold exFact
  exact .appLeft _ _ (.appRight _ _ (.calcRoot (calcRoot_exSub 1 1)))

/-- Step 3 of `main.tex:337-338`: `fact 0 (comp exit (* 1)) →_R comp exit (* 1) 1`. -/
theorem example_rewrite_step3 :
    RewriteStep exampleInterp exampleRules
      (exFact (exInt 0)
        (exComp2 exExit (exMul1 (exInt 1) (ty_exInt 1)) ty_exExit (ty_exMul1 ..))
        (ty_exInt 0) (ty_exComp2 ..))
      (exComp3 exExit (exMul1 (exInt 1) (ty_exInt 1)) (exInt 1)
        ty_exExit (ty_exMul1 ..) (ty_exInt 1)) := by
  let kont := exComp2 exExit (exMul1 (exInt 1) (ty_exInt 1)) ty_exExit (ty_exMul1 ..)
  let σ : Subst exampleSig :=
    { toFun := fun v ↦ match v with
        | .n => exInt 0
        | .k => kont
        | v => Term.var exampleSig v
      ty_eq := fun v ↦ by
        cases v <;> first | exact ty_exInt 0 | exact ty_exComp2 .. | exact Term.ty_var _ }
  have hσ : Respects exampleInterp exampleRule2 σ := by
    refine ⟨?_, ?_⟩
    · intro v hv
      rcases hv with hv | hv
      · dsimp only [exampleRule2, exampleConstraintLe, exIntPred, exVarN, exInt] at hv
        simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
          Set.mem_singleton_iff] at hv
        subst hv
        exact isValue_exInt 0
      · exfalso
        rcases hv with ⟨hr, hl⟩
        apply hl
        dsimp only [exampleRule2] at hr ⊢
        rw [Term.vars_app] at hr
        dsimp only [exVarK, exInt] at hr
        simp only [Term.vars_var, Term.vars_funSym, Set.union_empty] at hr
        dsimp only [exFact, exVarN, exVarK]
        simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.mem_union]
        exact Or.inr hr
    · rw [exampleInterp.evalConstraint_eq]
      have happ : σ.apply exampleRule2.constraint.term =
          exIntPred .le rfl (exInt 0) (exInt 0) (ty_exInt 0) (ty_exInt 0) := by
        apply Term.ext
        dsimp only [exampleRule2, exampleConstraintLe]
        simp only [Subst.pre_apply, pre_exIntPred, pre_exVarN, pre_exInt,
          PreTerm.subst_app, PreTerm.subst_funSym, PreTerm.subst_var, σ]
      have hgt_r := isGroundTheory_exIntPred .le trivial rfl (ty_exInt 0) (ty_exInt 0)
        (isValue_exInt 0).isGroundTheory (isValue_exInt 0).isGroundTheory
      rw [exampleInterp.evalSort_congr happ exampleSig.boolTheorySort _ hgt_r _ (ty_exIntPred ..),
        evalSort_exIntPred .le trivial rfl (ty_exInt 0) (ty_exInt 0) hgt_r
          (isValue_exInt 0).isGroundTheory (isValue_exInt 0).isGroundTheory,
        evalSort_exInt]
      rfl
  have hl : σ.apply exampleRule2.lhs = exTerm2 := by
    apply Term.ext
    dsimp only [exampleRule2, exTerm2]
    simp only [Subst.pre_apply, pre_exFact, pre_exVarN, pre_exVarK, pre_exInt,
      PreTerm.subst_app, PreTerm.subst_funSym, PreTerm.subst_var, σ, kont]
  have hr : σ.apply exampleRule2.rhs = exTerm3 := by
    apply Term.ext
    dsimp only [exampleRule2, exTerm3]
    simp only [Subst.pre_apply, Term.pre_app, pre_exComp3, pre_exComp2, pre_exVarK, pre_exInt,
      PreTerm.subst_app, PreTerm.subst_var, PreTerm.subst_funSym, σ, kont]
  change RewriteStep exampleInterp exampleRules exTerm2 exTerm3
  rw [← hl, ← hr]
  exact .rule (by simp only [exampleRules, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
    or_true]) hσ

/-- Step 4 (continuing `main.tex:338-339`): `comp exit (* 1) 1 →_R exit (* 1 1)`. -/
theorem example_rewrite_step4 :
    RewriteStep exampleInterp exampleRules
      (exComp3 exExit (exMul1 (exInt 1) (ty_exInt 1)) (exInt 1)
        ty_exExit (ty_exMul1 ..) (ty_exInt 1))
      (exExitApp (exMul (exInt 1) (exInt 1) (ty_exInt 1) (ty_exInt 1)) (ty_exMul ..)) := by
  let σ : Subst exampleSig :=
    { toFun := fun v ↦ match v with
        | .g => exExit
        | .f => exMul1 (exInt 1) (ty_exInt 1)
        | .x => exInt 1
        | v => Term.var exampleSig v
      ty_eq := fun v ↦ by
        cases v <;> first | exact ty_exExit | exact ty_exMul1 .. | exact ty_exInt 1 |
          exact Term.ty_var _ }
  have hσ : Respects exampleInterp exampleRule3 σ := by
    refine ⟨?_, exampleInterp.evalConstraint_top σ _⟩
    intro v hv
    rcases hv with hv | hv
    · rw [exampleRule3, LogicalConstraint.vars_top] at hv; exact hv.elim
    · exfalso
      rcases hv with ⟨hr, hl⟩
      apply hl
      dsimp only [exampleRule3] at hr ⊢
      rw [Term.vars_app, Term.vars_app] at hr
      dsimp only [exVarG, exVarF, exVarX] at hr
      simp only [Term.vars_var, Set.mem_union, Set.mem_singleton_iff] at hr
      dsimp only [exComp3, exVarG, exVarF, exVarX]
      simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.mem_union,
        Set.mem_singleton_iff]
      rcases hr with rfl | rfl | rfl <;> tauto
  have hl : σ.apply exampleRule3.lhs = exTerm3 := by
    apply Term.ext
    dsimp only [exampleRule3, exTerm3]
    simp only [Subst.pre_apply, pre_exComp3, pre_exVarG, pre_exVarF, pre_exVarX,
      PreTerm.subst_app, PreTerm.subst_funSym, PreTerm.subst_var, σ]
  have hr : σ.apply exampleRule3.rhs = exTerm4 := by
    apply Term.ext
    dsimp only [exampleRule3, exTerm4]
    simp only [Subst.pre_apply, Term.pre_app, pre_exExitApp, pre_exMul, pre_exMul1, pre_exExit,
      pre_exInt, pre_exVarG, pre_exVarF, pre_exVarX,
      PreTerm.subst_app, PreTerm.subst_var, σ]
  change RewriteStep exampleInterp exampleRules exTerm3 exTerm4
  rw [← hl, ← hr]
  exact .rule (by simp only [exampleRules, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
    or_true]) hσ

/-- Step 5 (continuing `main.tex:339`): calculation step `exit (* 1 1) →_∅ exit 1`. -/
theorem example_rewrite_step5_calc :
    CalcStep exampleInterp
      (exExitApp (exMul (exInt 1) (exInt 1) (ty_exInt 1) (ty_exInt 1)) (ty_exMul ..))
      (exExitApp (exInt 1) (ty_exInt 1)) := by
  unfold exExitApp
  exact .appRight _ _ (.calcRoot (calcRoot_exMul 1 1))

/-- Full multi-step rewrite sequence from `fact 1 exit` to `exit 1` (`main.tex:334-340`). -/
theorem example_rewrite_sequence :
    Relation.ReflTransGen (RewriteStep exampleInterp exampleRules)
      (exFact (exInt 1) exExit (ty_exInt 1) ty_exExit)
      (exExitApp (exInt 1) (ty_exInt 1)) :=
  ((((Relation.ReflTransGen.single example_rewrite_step1).tail
    (rewriteStep_mono (Set.empty_subset _) example_rewrite_step2_calc)).tail
    example_rewrite_step3).tail example_rewrite_step4).tail
    (rewriteStep_mono (Set.empty_subset _) example_rewrite_step5_calc)

/-! ### Rule 1 Formalization Note: `[⊤]` vs. `[n = n]` (`main.tex:307, 456, 496-505`) -/

/-- Every term `t` satisfying `init ▷_⊤ t` is ground (`t.vars = ∅`). -/
private theorem vars_empty_of_horpoUntyped_top_init (P : HorpoParams exampleInterp) :
    ∀ {s t : Term exampleSig}, s = exInit → HorpoUntyped P (.top exampleSig) s t →
      t.vars = ∅ := by
  intro s t hs hu
  change HorpoRel P (.top exampleSig) .untyped s t at hu
  generalize hk : HorpoKind.untyped = kind at hu
  induction hu with
  | weakTheory _ _ _ _ _ _ _ => cases hk
  | weakOfStrict _ _ => cases hk
  | weakCalcJoin _ => cases hk
  | weakApp _ _ _ _ _ _ _ => cases hk
  | strictTheory _ _ _ _ _ _ _ => cases hk
  | strictOfUntyped _ _ _ => cases hk
  | strictFunArgs _ _ _ _ _ _ _ _ _ _ => cases hk
  | strictVarArgs _ _ _ _ _ _ _ _ _ _ => cases hk
  | @untypedArg s₀ _ _ _ _ i _ =>
    subst hs
    have hlen0 : exInit.spineArgs.length = 0 := by
      unfold exInit; rw [Term.spineArgs_funSym]; rfl
    have := i.2
    omega
  | @untypedApp s₀ t₀ t₁ _ _ _ _ ht _ _ ih0 ih1 =>
    rw [Term.vars_app, ih0 hs rfl, ih1 hs rfl, Set.union_empty]
  | @untypedPrec s₀ t₀ _ g _ _ hht _ _ iha =>
    rw [Term.vars_eq_pre_vars, t₀.pre_eq_appList_spine, hht, PreTerm.vars_appList,
      PreTerm.ofHead_inl, PreTerm.vars_funSym, Set.empty_union]
    ext v
    simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
    intro p hp hv
    rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hve := iha ⟨j, hj⟩ hs rfl
    rw [Term.vars_eq_pre_vars] at hve
    rw [hve] at hv
    exact hv
  | @untypedLex s₀ t₀ _ _ _ hht _ _ _ _ _ _ _ _ iha =>
    rw [Term.vars_eq_pre_vars, t₀.pre_eq_appList_spine, hht, PreTerm.vars_appList,
      PreTerm.ofHead_inl, PreTerm.vars_funSym, Set.empty_union]
    ext v
    simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
    intro p hp hv
    rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hve := iha ⟨j, hj⟩ hs rfl
    rw [Term.vars_eq_pre_vars] at hve
    rw [hve] at hv
    exact hv
  | @untypedMul s₀ t₀ _ _ _ _ _ hht _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha =>
    rw [Term.vars_eq_pre_vars, t₀.pre_eq_appList_spine, hht, PreTerm.vars_appList,
      PreTerm.ofHead_inl, PreTerm.vars_funSym, Set.empty_union]
    ext v
    simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
    intro p hp hv
    rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hve := iha ⟨j, hj⟩ hs rfl
    rw [Term.vars_eq_pre_vars] at hve
    rw [hve] at hv
    exact hv
  | untypedVal _ _ _ hv => exact (Term.isGround_iff _).mp hv.isGroundTheory.is_ground
  | untypedVar _ _ _ _ hx => rw [LogicalConstraint.vars_top] at hx; exact hx.elim

/-- Formalization Note witness (`main.tex:307, 456`): under the literal definition of clause (U6)
requiring `t ∈ Var(φ)`, Rule 1 `init → fact n exit [⊤]` does **not** satisfy
`HorpoStrict P (.top exampleSig) exampleRule1.lhs exampleRule1.rhs` for **any**
`P : HorpoParams exampleInterp`, because `n ∉ Var(⊤) = ∅`. -/
theorem exampleRule1_not_horpo_top (P : HorpoParams exampleInterp) :
    ¬ HorpoStrict P (.top exampleSig) exampleRule1.lhs exampleRule1.rhs := by
  intro h
  cases h with
  | strictTheory _ hth _ _ _ _ _ => exact exampleRule1.lhs_not_theory hth
  | strictOfUntyped _ hu =>
    have hve := vars_empty_of_horpoUntyped_top_init P rfl hu
    have hn : ExampleVar.n ∈ exampleRule1.rhs.vars := by
      dsimp only [exampleRule1, exFact, exVarN, exExit]
      simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
        Set.mem_singleton_iff]
    rw [hve] at hn
    exact hn
  | strictFunArgs f _ hhs hht _ _ _ _ =>
    dsimp only [exampleRule1, exInit, exFact] at hhs hht
    simp only [Term.spineHead_funSym, Term.spineHead_app] at hhs hht
    have : ExampleFun.init = ExampleFun.fact := by
      have := hhs.trans hht.symm; injection this
    cases this
  | strictVarArgs v _ hhs _ _ _ _ _ =>
    dsimp only [exampleRule1, exInit] at hhs
    rw [Term.spineHead_funSym] at hhs
    cases hhs

/-- Replacing `[⊤]` with `[n = n]` in Rule 1 preserves respecting substitutions identically. -/
theorem exampleRule1_respects_iff_eq (σ : Subst exampleSig) :
    Respects exampleInterp exampleRule1 σ ↔ Respects exampleInterp exampleRule1Eq σ := by
  have hvars_eq : exampleRule1Eq.constraint.term.vars = {ExampleVar.n} := by
    dsimp only [exampleRule1Eq, exampleConstraintEq, exIntPred, exVarN]
    simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_self]
  have hvars_diff : exampleRule1.rhs.vars \ exampleRule1.lhs.vars = {ExampleVar.n} := by
    dsimp only [exampleRule1, exInit, exFact, exVarN, exExit]
    simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
      Set.sdiff_empty]
  constructor
  · intro hσ
    have hval : ∀ v ∈ exampleRule1Eq.constraint.term.vars ∪
        (exampleRule1Eq.rhs.vars \ exampleRule1Eq.lhs.vars), (σ.toFun v).IsValue := by
      intro v hv
      apply hσ.val_on
      change v ∈ (LogicalConstraint.top exampleSig).term.vars ∪
        (exampleRule1.rhs.vars \ exampleRule1.lhs.vars)
      change v ∈ exampleRule1Eq.constraint.term.vars ∪
        (exampleRule1.rhs.vars \ exampleRule1.lhs.vars) at hv
      rw [hvars_eq, hvars_diff] at hv
      rw [hvars_diff]
      rcases hv with h | h <;> exact Or.inr h
    refine ⟨hval, ?_⟩
    rw [exampleInterp.evalConstraint_eq]
    have hvn : (σ.toFun .n).IsValue :=
      hval .n (Or.inl (by rw [hvars_eq]; exact Set.mem_singleton _))
    obtain ⟨z, hz⟩ := value_int_eq_exInt hvn (σ.ty_eq .n)
    have happ : σ.apply exampleRule1Eq.constraint.term =
        exIntPred .eqInt rfl (exInt z) (exInt z) (ty_exInt z) (ty_exInt z) := by
      apply Term.ext
      dsimp only [exampleRule1Eq, exampleConstraintEq]
      simp only [Subst.pre_apply, pre_exIntPred, pre_exVarN,
        PreTerm.subst_app, PreTerm.subst_funSym, PreTerm.subst_var, hz]
    have hgt_r := isGroundTheory_exIntPred .eqInt trivial rfl (ty_exInt z) (ty_exInt z)
      (isValue_exInt z).isGroundTheory (isValue_exInt z).isGroundTheory
    rw [exampleInterp.evalSort_congr happ exampleSig.boolTheorySort _ hgt_r _ (ty_exIntPred ..),
      evalSort_exIntPred .eqInt trivial rfl (ty_exInt z) (ty_exInt z) hgt_r
        (isValue_exInt z).isGroundTheory (isValue_exInt z).isGroundTheory,
      evalSort_exInt]
    exact decide_eq_true rfl
  · intro hσ
    refine ⟨?_, exampleInterp.evalConstraint_top σ _⟩
    intro v hv
    apply hσ.val_on
    rcases hv with hv | hv
    · rw [exampleRule1, LogicalConstraint.vars_top] at hv; exact hv.elim
    · exact Or.inr hv

/-! ### HORPO Orientation of the CPS Factorial Rules (`main.tex:496-505`) -/

/-- `≻_⊤` directly orients literal Rule 1 (`init → fact n exit [⊤]`) for any `P` with
`init ▶ fact` and `init ▶ exit`. -/
theorem exampleRule1_oriented_by_top (P : HorpoParams exampleInterp)
    (h_if : P.prec .init .fact) (h_ie : P.prec .init .exit) :
    Orients exampleInterp (HorpoStrict P (.top exampleSig)) exampleRule1 := by
  rw [orients_iff]
  intro σ hσ
  have hvn : (σ.toFun .n).IsValue := by
    apply hσ.val_on
    right
    dsimp only [exampleRule1, exInit, exFact, exVarN, exExit]
    simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
      Set.sdiff_empty, Set.mem_singleton_iff]
  have hl : σ.apply exampleRule1.lhs = exInit := Subst.apply_funSym σ .init
  have hhd_l : (σ.apply exampleRule1.lhs).spineHead = .inl .init := by
    rw [hl]; unfold exInit; exact Term.spineHead_funSym _
  have hhd_r_raw : exampleRule1.rhs.spineHead = .inl .fact := by
    dsimp only [exampleRule1, exFact]; simp only [Term.spineHead_app, Term.spineHead_funSym]
  have hhd_r : (σ.apply exampleRule1.rhs).spineHead = .inl .fact :=
    σ.spineHead_apply_of_funSym hhd_r_raw
  have hnt : ¬ (σ.apply exampleRule1.lhs).IsTheory :=
    σ.not_isTheory_apply exampleRule1.lhs_not_theory
  have hargs_r : (σ.apply exampleRule1.rhs).spineArgs = [σ.toFun .n, exExit] := by
    rw [σ.spineArgs_apply_of_funSym hhd_r_raw]
    dsimp only [exampleRule1, exFact, exVarN, exExit]
    simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append,
      List.map_cons, List.map_nil, Subst.apply_var, Subst.apply_funSym, List.cons_append]
  have hlen_r : (σ.apply exampleRule1.rhs).spineArgs.length = 2 := by
    simp only [hargs_r, List.length_cons, List.length_nil]
  refine .strictOfUntyped (by rw [Subst.ty_apply, Subst.ty_apply, exampleRule1.ty_eq])
    (.untypedPrec .init .fact hnt hhd_l hhd_r h_if fun j ↦ ?_)
  rcases j with ⟨_ | _ | m, hj_lt⟩
  · have heq : (σ.apply exampleRule1.rhs).spineArgs[0] = σ.toFun .n := by
      simp only [hargs_r, List.getElem_cons_zero]
    rw [heq]
    exact .untypedVal .init hnt hhd_l hvn
  · have heq : (σ.apply exampleRule1.rhs).spineArgs[1] = exExit := by
      simp only [hargs_r, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [heq]
    refine .untypedPrec .init .exit hnt hhd_l (by unfold exExit; exact Term.spineHead_funSym _)
      h_ie fun k ↦ ?_
    have hlen0 : exExit.spineArgs.length = 0 := by
      unfold exExit; rw [Term.spineArgs_funSym]; rfl
    have := k.2
    omega
  · omega

/-- Equivalent Rule 1 with `[n = n]` satisfies symbolic `HorpoStrict` literally. -/
theorem exampleRule1Eq_horpo (P : HorpoParams exampleInterp)
    (h_if : P.prec .init .fact) (h_ie : P.prec .init .exit) :
    HorpoStrict P exampleRule1Eq.constraint exampleRule1Eq.lhs exampleRule1Eq.rhs := by
  have hhd_l : exampleRule1Eq.lhs.spineHead = .inl .init :=
    Term.spineHead_funSym (sig := exampleSig) .init
  have hhd_r : exampleRule1Eq.rhs.spineHead = .inl .fact := by
    dsimp only [exampleRule1Eq, exFact]; simp only [Term.spineHead_app, Term.spineHead_funSym]
  have hargs_r : exampleRule1Eq.rhs.spineArgs = [exVarN, exExit] := by
    dsimp only [exampleRule1Eq, exFact]
    simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append, List.cons_append]
  have hlen_r : exampleRule1Eq.rhs.spineArgs.length = 2 := by
    simp only [hargs_r, List.length_cons, List.length_nil]
  refine .strictOfUntyped exampleRule1Eq.ty_eq
    (.untypedPrec .init .fact exampleRule1Eq.lhs_not_theory hhd_l hhd_r h_if fun j ↦ ?_)
  rcases j with ⟨_ | _ | m, hj_lt⟩
  · have heq : exampleRule1Eq.rhs.spineArgs[0] = Term.var exampleSig .n := by
      simp only [hargs_r, List.getElem_cons_zero, exVarN]
    rw [heq]
    refine .untypedVar ExampleFun.init ExampleVar.n exampleRule1Eq.lhs_not_theory hhd_l ?_
    dsimp only [exampleRule1Eq, exampleConstraintEq, exIntPred, exVarN]
    simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_self,
      Set.mem_singleton_iff]
  · have heq : exampleRule1Eq.rhs.spineArgs[1] = exExit := by
      simp only [hargs_r, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [heq]
    refine .untypedPrec .init .exit exampleRule1Eq.lhs_not_theory hhd_l
      (by unfold exExit; exact Term.spineHead_funSym _) h_ie fun k ↦ ?_
    have hlen0 : exExit.spineArgs.length = 0 := by
      unfold exExit; rw [Term.spineArgs_funSym]; rfl
    have := k.2
    omega
  · omega

/-- Rule 2 (`fact n k → k 1 [n ≤ 0]`) satisfies symbolic `HorpoStrict` for every `P`. -/
theorem exampleRule2_horpo (P : HorpoParams exampleInterp) :
    HorpoStrict P exampleRule2.constraint exampleRule2.lhs exampleRule2.rhs := by
  have hhd_l : exampleRule2.lhs.spineHead = .inl .fact := by
    dsimp only [exampleRule2, exFact]; simp only [Term.spineHead_app, Term.spineHead_funSym]
  have hargs_l : exampleRule2.lhs.spineArgs = [exVarN, exVarK] := by
    dsimp only [exampleRule2, exFact]
    simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append, List.cons_append]
  refine .strictOfUntyped exampleRule2.ty_eq
    (.untypedApp ExampleFun.fact exampleRule2.lhs_not_theory hhd_l _ ?_ ?_)
  · refine .untypedArg .fact exampleRule2.lhs_not_theory hhd_l
      ⟨1, by simp only [hargs_l, List.length_cons, List.length_nil]; omega⟩ ?_
    have heq : exampleRule2.lhs.spineArgs[1]'(by
        simp only [hargs_l, List.length_cons, List.length_nil]; omega) = exVarK := by
      simp only [hargs_l, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [heq]
    exact horpoWeak_refl P _ _
  · exact .untypedVal .fact exampleRule2.lhs_not_theory hhd_l (isValue_exInt 1)

/-- Rule 3 (`comp g f x → g (f x) [⊤]`) satisfies symbolic `HorpoStrict` for every `P`. -/
theorem exampleRule3_horpo (P : HorpoParams exampleInterp) :
    HorpoStrict P exampleRule3.constraint exampleRule3.lhs exampleRule3.rhs := by
  have hhd_l : exampleRule3.lhs.spineHead = .inl .comp := by
    dsimp only [exampleRule3, exComp3]
    simp only [Term.spineHead_app, Term.spineHead_funSym]
  have hargs_l : exampleRule3.lhs.spineArgs = [exVarG, exVarF, exVarX] := by
    dsimp only [exampleRule3, exComp3]
    simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append, List.cons_append]
  have hlen_l : exampleRule3.lhs.spineArgs.length = 3 := by
    simp only [hargs_l, List.length_cons, List.length_nil]
  refine .strictOfUntyped exampleRule3.ty_eq
    (.untypedApp ExampleFun.comp exampleRule3.lhs_not_theory hhd_l _ ?_
      (.untypedApp ExampleFun.comp exampleRule3.lhs_not_theory hhd_l _ ?_ ?_))
  · refine .untypedArg .comp exampleRule3.lhs_not_theory hhd_l ⟨0, by omega⟩ ?_
    have heq : exampleRule3.lhs.spineArgs[0]'(by omega) = exVarG := by
      simp only [hargs_l, List.getElem_cons_zero]
    rw [heq]
    exact horpoWeak_refl P _ _
  · refine .untypedArg .comp exampleRule3.lhs_not_theory hhd_l ⟨1, by omega⟩ ?_
    have heq : exampleRule3.lhs.spineArgs[1]'(by omega) = exVarF := by
      simp only [hargs_l, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [heq]
    exact horpoWeak_refl P _ _
  · refine .untypedArg .comp exampleRule3.lhs_not_theory hhd_l ⟨2, by omega⟩ ?_
    have heq : exampleRule3.lhs.spineArgs[2]'(by omega) = exVarX := by
      simp only [hargs_l, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [heq]
    exact horpoWeak_refl P _ _

/-- Rule 4 (`fact n k → fact (n - 1) (comp k (* n)) [n > 0]`) satisfies symbolic `HorpoStrict` for
any `P` satisfying `main.tex:501-504`. -/
theorem exampleRule4_horpo (P : HorpoParams exampleInterp)
    (hgt : ∀ x y : ℤ, P.gtRel exampleIntSort x y ↔ x > 0 ∧ x > y)
    (h_fc : P.prec .fact .comp) (h_stat : P.stat .fact = .lex) :
    HorpoStrict P exampleRule4.constraint exampleRule4.lhs exampleRule4.rhs := by
  have hhd_l : exampleRule4.lhs.spineHead = .inl .fact := by
    dsimp only [exampleRule4, exFact]; simp only [Term.spineHead_app, Term.spineHead_funSym]
  have hhd_r : exampleRule4.rhs.spineHead = .inl .fact := by
    dsimp only [exampleRule4, exFact]; simp only [Term.spineHead_app, Term.spineHead_funSym]
  have hargs_l : exampleRule4.lhs.spineArgs = [exVarN, exVarK] := by
    dsimp only [exampleRule4, exFact]
    simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append, List.cons_append]
  have hargs_r : exampleRule4.rhs.spineArgs =
      [exSub exVarN (exInt 1) ty_exVarN (ty_exInt 1),
       exComp2 exVarK (exMul1 exVarN ty_exVarN) ty_exVarK (ty_exMul1 ..)] := by
    dsimp only [exampleRule4, exFact]
    simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append, List.cons_append]
  have hlen_l : exampleRule4.lhs.spineArgs.length = 2 := by
    simp only [hargs_l, List.length_cons, List.length_nil]
  have hlen_r : exampleRule4.rhs.spineArgs.length = 2 := by
    simp only [hargs_r, List.length_cons, List.length_nil]
  have hu_n : HorpoUntyped P exampleRule4.constraint exampleRule4.lhs exVarN := by
    refine .untypedArg .fact exampleRule4.lhs_not_theory hhd_l ⟨0, by omega⟩ ?_
    have heq : exampleRule4.lhs.spineArgs[0]'(by omega) = exVarN := by
      simp only [hargs_l, List.getElem_cons_zero]
    rw [heq]
    exact horpoWeak_refl P _ _
  have hu_k : HorpoUntyped P exampleRule4.constraint exampleRule4.lhs exVarK := by
    refine .untypedArg .fact exampleRule4.lhs_not_theory hhd_l ⟨1, by omega⟩ ?_
    have heq : exampleRule4.lhs.spineArgs[1]'(by omega) = exVarK := by
      simp only [hargs_l, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [heq]
    exact horpoWeak_refl P _ _
  refine .strictOfUntyped exampleRule4.ty_eq
    (.untypedLex .fact exampleRule4.lhs_not_theory hhd_l hhd_r h_stat 0 (by omega) ?_
      (fun j ↦ j.elim0) ?_)
  · have hl0 : exampleRule4.lhs.spineArgs[0]'(by omega) = exVarN := by
      simp only [hargs_l, List.getElem_cons_zero]
    have hr0 : exampleRule4.rhs.spineArgs[0]'(by omega) =
        exSub exVarN (exInt 1) ty_exVarN (ty_exInt 1) := by
      simp only [hargs_r, List.getElem_cons_zero]
    rw [hl0, hr0]
    have hs_th : exVarN.IsTheory := by
      unfold exVarN; exact Term.isTheory_var (sig := exampleSig) .n
    have ht_th : (exSub exVarN (exInt 1) ty_exVarN (ty_exInt 1)).IsTheory := by
      unfold exSub exVarN exInt
      rw [Term.isTheory_app_iff, Term.isTheory_app_iff, Term.isTheory_funSym, Term.isTheory_funSym]
      exact ⟨⟨trivial, Term.isTheory_var (sig := exampleSig) .n⟩, trivial⟩
    have hvars : exVarN.vars ∪ (exSub exVarN (exInt 1) ty_exVarN (ty_exInt 1)).vars ⊆
        exampleRule4.constraint.term.vars := by
      intro v hv
      dsimp only [exampleRule4, exampleConstraintGt, exIntPred, exSub, exVarN, exInt] at hv ⊢
      simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
        Set.mem_union, Set.mem_singleton_iff] at hv ⊢
      rcases hv with rfl | rfl <;> rfl
    refine .strictTheory exampleIntSort hs_th ht_th ty_exVarN (ty_exSub ..) hvars ⟨?_, ?_⟩
    · rw [HorpoParams.vars_mkGtConstraint]
      exact hvars
    · intro σ hval hsat
      have hvn : (σ.toFun .n).IsValue := hval .n (by
        dsimp only [exampleRule4, exampleConstraintGt, exIntPred, exVarN, exInt]
        simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
          Set.mem_singleton_iff])
      obtain ⟨z, hz⟩ := value_int_eq_exInt hvn (σ.ty_eq .n)
      have hpos : z > 0 := by
        rw [exampleInterp.evalConstraint_eq] at hsat
        have happ : σ.apply exampleRule4.constraint.term =
            exIntPred .gt rfl (exInt z) (exInt 0) (ty_exInt z) (ty_exInt 0) := by
          apply Term.ext
          dsimp only [exampleRule4, exampleConstraintGt]
          simp only [Subst.pre_apply, pre_exIntPred, pre_exVarN, pre_exInt,
            PreTerm.subst_app, PreTerm.subst_funSym, PreTerm.subst_var, hz]
        have hgt_r := isGroundTheory_exIntPred .gt trivial rfl (ty_exInt z) (ty_exInt 0)
          (isValue_exInt z).isGroundTheory (isValue_exInt 0).isGroundTheory
        rw [exampleInterp.evalSort_congr happ exampleSig.boolTheorySort _ hgt_r _
            (ty_exIntPred ..),
          evalSort_exIntPred .gt trivial rfl (ty_exInt z) (ty_exInt 0) hgt_r
            (isValue_exInt z).isGroundTheory (isValue_exInt 0).isGroundTheory,
          evalSort_exInt, evalSort_exInt] at hsat
        exact of_decide_eq_true hsat
      refine (P.evalConstraint_mkGtConstraint _ _ _ _ _ _ _ _ _ σ
        (fun v hv ↦ hval v (hvars hv))).mpr ?_
      rw [hgt]
      have hsn : σ.apply exVarN = exInt z := by rw [exVarN, Subst.apply_var, hz]
      have hsub : σ.apply (exSub exVarN (exInt 1) ty_exVarN (ty_exInt 1)) =
          exSub (exInt z) (exInt 1) (ty_exInt z) (ty_exInt 1) := by
        apply Term.ext
        simp only [Subst.pre_apply, pre_exSub, pre_exVarN, pre_exInt,
          PreTerm.subst_app, PreTerm.subst_funSym, PreTerm.subst_var, hz]
      have hgt_sub := isGroundTheory_exSub (ty_exInt z) (ty_exInt 1)
        (isValue_exInt z).isGroundTheory (isValue_exInt 1).isGroundTheory
      rw [exampleInterp.evalSort_congr hsn exampleIntSort _ (isValue_exInt z).isGroundTheory _
            (ty_exInt z),
          exampleInterp.evalSort_congr hsub exampleIntSort _ hgt_sub _ (ty_exSub ..),
          evalSort_exInt,
          evalSort_exSub _ _ _ _ hgt_sub (isValue_exInt z).isGroundTheory
            (isValue_exInt 1).isGroundTheory,
          evalSort_exInt, evalSort_exInt]
      omega
  · intro j
    rcases j with ⟨_ | _ | m, hj_lt⟩
    · have hr0 : exampleRule4.rhs.spineArgs[0] =
          exSub exVarN (exInt 1) ty_exVarN (ty_exInt 1) := by
        simp only [hargs_r, List.getElem_cons_zero]
      rw [hr0]
      have hsp_sub : (exSub exVarN (exInt 1) ty_exVarN (ty_exInt 1)).spineArgs =
          [exVarN, exInt 1] := by
        unfold exSub
        simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append, List.cons_append]
      have hlen_sub : (exSub exVarN (exInt 1) ty_exVarN (ty_exInt 1)).spineArgs.length = 2 := by
        simp only [hsp_sub, List.length_cons, List.length_nil]
      refine .untypedPrec .fact .sub exampleRule4.lhs_not_theory hhd_l
        (by unfold exSub; simp only [Term.spineHead_app, Term.spineHead_funSym])
        (P.prec_non_theory_theory .fact .sub id trivial) fun k ↦ ?_
      rcases k with ⟨_ | _ | r, hk_lt⟩
      · have hk0 : (exSub exVarN (exInt 1) ty_exVarN (ty_exInt 1)).spineArgs[0] = exVarN := by
          simp only [hsp_sub, List.getElem_cons_zero]
        rw [hk0]; exact hu_n
      · have hk1 : (exSub exVarN (exInt 1) ty_exVarN (ty_exInt 1)).spineArgs[1] = exInt 1 := by
          simp only [hsp_sub, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hk1]; exact .untypedVal .fact exampleRule4.lhs_not_theory hhd_l (isValue_exInt 1)
      · omega
    · have hr1 : exampleRule4.rhs.spineArgs[1] =
          exComp2 exVarK (exMul1 exVarN ty_exVarN) ty_exVarK (ty_exMul1 ..) := by
        simp only [hargs_r, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hr1]
      have hsp_c : (exComp2 exVarK (exMul1 exVarN ty_exVarN) ty_exVarK
          (ty_exMul1 ..)).spineArgs = [exVarK, exMul1 exVarN ty_exVarN] := by
        unfold exComp2
        simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append, List.cons_append]
      have hlen_c : (exComp2 exVarK (exMul1 exVarN ty_exVarN) ty_exVarK
          (ty_exMul1 ..)).spineArgs.length = 2 := by
        simp only [hsp_c, List.length_cons, List.length_nil]
      refine .untypedPrec .fact .comp exampleRule4.lhs_not_theory hhd_l
        (by unfold exComp2; simp only [Term.spineHead_app, Term.spineHead_funSym]) h_fc fun k ↦ ?_
      rcases k with ⟨_ | _ | r, hk_lt⟩
      · have hk0 : (exComp2 exVarK (exMul1 exVarN ty_exVarN) ty_exVarK
            (ty_exMul1 ..)).spineArgs[0] = exVarK := by
          simp only [hsp_c, List.getElem_cons_zero]
        rw [hk0]; exact hu_k
      · have hk1 : (exComp2 exVarK (exMul1 exVarN ty_exVarN) ty_exVarK
            (ty_exMul1 ..)).spineArgs[1] = exMul1 exVarN ty_exVarN := by
          simp only [hsp_c, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hk1]
        have hsp_m : (exMul1 exVarN ty_exVarN).spineArgs = [exVarN] := by
          unfold exMul1
          simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append]
        have hlen_m : (exMul1 exVarN ty_exVarN).spineArgs.length = 1 := by
          simp only [hsp_m, List.length_cons, List.length_nil]
        refine .untypedPrec .fact .mul exampleRule4.lhs_not_theory hhd_l
          (by unfold exMul1; simp only [Term.spineHead_app, Term.spineHead_funSym])
          (P.prec_non_theory_theory .fact .mul id trivial) fun r ↦ ?_
        rcases r with ⟨_ | r', hr'_lt⟩
        · have hr0' : (exMul1 exVarN ty_exVarN).spineArgs[0] = exVarN := by
            simp only [hsp_m, List.getElem_cons_zero]
          rw [hr0']; exact hu_n
        · omega
      · omega
    · omega

/-- Any `HorpoParams` satisfying the four conditions in `main.tex:501-504` witnesses termination of
the CPS factorial LCSTRS `exampleRules`. -/
theorem exampleRules_terminating_of_params (P : HorpoParams exampleInterp)
    (hgt : ∀ x y : ℤ, P.gtRel exampleIntSort x y ↔ x > 0 ∧ x > y)
    (h_if : P.prec .init .fact) (h_fc : P.prec .fact .comp)
    (h_ie : P.prec .init .exit) (h_stat : P.stat .fact = .lex) :
    Relation.Terminating (RewriteStep exampleInterp exampleRules) := by
  refine terminating_of_horpo_orients P fun ρ hρ ↦ ?_
  simp only [exampleRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
  rcases hρ with rfl | rfl | rfl | rfl
  · exact exampleRule1_oriented_by_top P h_if h_ie
  · exact horpoStrict_top_orients (exampleRule2_horpo P)
  · exact horpoStrict_top_orients (exampleRule3_horpo P)
  · exact horpoStrict_top_orients (exampleRule4_horpo P hgt h_fc h_stat)

/-- Any `HorpoParams` satisfying `main.tex:501-504` witnesses termination of the `[n = n]`-variant
`exampleRulesEq` directly via symbolic `terminating_of_horpo`. -/
theorem exampleRulesEq_terminating_of_params (P : HorpoParams exampleInterp)
    (hgt : ∀ x y : ℤ, P.gtRel exampleIntSort x y ↔ x > 0 ∧ x > y)
    (h_if : P.prec .init .fact) (h_fc : P.prec .fact .comp)
    (h_ie : P.prec .init .exit) (h_stat : P.stat .fact = .lex) :
    Relation.Terminating (RewriteStep exampleInterp exampleRulesEq) := by
  refine terminating_of_horpo P fun ρ hρ ↦ ?_
  simp only [exampleRulesEq, Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
  rcases hρ with rfl | rfl | rfl | rfl
  · exact exampleRule1Eq_horpo P h_if h_ie
  · exact exampleRule2_horpo P
  · exact exampleRule3_horpo P
  · exact exampleRule4_horpo P hgt h_fc h_stat

/-- Precedence rank witnessing `init ▶ fact ▶ comp`, `init ▶ exit`, and non-theory ▶ theory. -/
private def examplePrecRank : ExampleFun → ℕ
  | .init => 3
  | .fact => 2
  | .comp | .exit => 1
  | _ => 0

/-- Concrete `HorpoParams` witnessing termination of the CPS factorial LCSTRS
(`main.tex:498-504`). -/
def exampleHorpoParams : HorpoParams exampleInterp where
  gtSym := fun s ↦ match s with
    | ⟨.bool, _⟩ => .gtBool
    | ⟨.int, _⟩ => .gtInt
    | ⟨.res, h⟩ => False.elim h
  geSym := fun s ↦ match s with
    | ⟨.bool, _⟩ => .geBool
    | ⟨.int, _⟩ => .geInt
    | ⟨.res, h⟩ => False.elim h
  gtSym_theory := fun s ↦ by rcases s with ⟨srt, h⟩; cases srt <;> [trivial; trivial; exact h.elim]
  geSym_theory := fun s ↦ by rcases s with ⟨srt, h⟩; cases srt <;> [trivial; trivial; exact h.elim]
  gtSym_ty := fun s ↦ by rcases s with ⟨srt, h⟩; cases srt <;> [rfl; rfl; exact h.elim]
  geSym_ty := fun s ↦ by rcases s with ⟨srt, h⟩; cases srt <;> [rfl; rfl; exact h.elim]
  gt_wf := fun s ↦ by
    rcases s with ⟨srt, h⟩
    cases srt with
    | res => exact h.elim
    | bool =>
      refine WellFounded.intro fun b ↦ Acc.intro b fun _ hrel ↦ ?_
      rw [relOfTheorySym_iff] at hrel
      cases hrel
    | int =>
      refine Subrelation.wf (r := InvImage (· < ·) Int.toNat) (fun {x y} hrel ↦ ?_)
        (InvImage.wf Int.toNat wellFounded_lt)
      rw [relOfTheorySym_iff] at hrel
      have hxy : y > 0 ∧ y > x := of_decide_eq_true hrel
      change x.toNat < y.toNat
      omega
  ge_refl_closure := fun s x y ↦ by
    rcases s with ⟨srt, h⟩
    cases srt with
    | res => exact h.elim
    | bool =>
      rw [relOfTheorySym_iff, relOfTheorySym_iff]
      change (decide (x = y) = true) ↔ x = y ∨ (false = true)
      simp only [decide_eq_true_eq, Bool.false_eq_true, or_false]
    | int =>
      rw [relOfTheorySym_iff, relOfTheorySym_iff]
      change (decide (x = y ∨ (x > 0 ∧ x > y)) = true) ↔
        x = y ∨ (decide (x > 0 ∧ x > y) = true)
      simp only [decide_eq_true_eq]
  prec f g := examplePrecRank g < examplePrecRank f
  prec_wf := InvImage.wf examplePrecRank wellFounded_lt
  prec_non_theory_theory f g hnt hth := by
    cases f <;> first
      | exact (hnt trivial).elim
      | (cases g <;> first | exact hth.elim | (simp only [examplePrecRank]; omega))
  stat _ := .lex

/-- Unconditional termination of the CPS factorial LCSTRS (`main.tex:496-505`). -/
theorem exampleRules_terminating :
    Relation.Terminating (RewriteStep exampleInterp exampleRules) :=
  exampleRules_terminating_of_params exampleHorpoParams
    (fun x y ↦ by
      rw [HorpoParams.gtRel_iff, relOfTheorySym_iff]
      change (decide (x > 0 ∧ x > y) = true) ↔ _
      simp only [decide_eq_true_eq])
    (show 2 < 3 by omega) (show 1 < 2 by omega) (show 1 < 3 by omega) rfl

/-- Unconditional termination of the `[n = n]`-variant CPS factorial LCSTRS directly via
`terminating_of_horpo`. -/
theorem exampleRulesEq_terminating :
    Relation.Terminating (RewriteStep exampleInterp exampleRulesEq) :=
  exampleRulesEq_terminating_of_params exampleHorpoParams
    (fun x y ↦ by
      rw [HorpoParams.gtRel_iff, relOfTheorySym_iff]
      change (decide (x > 0 ∧ x > y) = true) ↔ _
      simp only [decide_eq_true_eq])
    (show 2 < 3 by omega) (show 1 < 2 by omega) (show 1 < 3 by omega) rfl

end Papers.arxiv_2307_13519
