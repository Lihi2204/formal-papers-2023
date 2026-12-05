module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Strauss, Stefan Mitsch, "Slow Down,
   Move Over: A Case Study in Formal Verification, Refinement, and Testing of the
   Responsibility-Sensitive Safety Model for Self-Driving Cars", arXiv:2305.08812,
   https://arxiv.org/abs/2305.08812. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2305_08812.DynamicLogic

import Cslib.Foundations.Semantics.LTS.Relation
import Mathlib.Tactic.Linarith

/-!
# Verified Compilation of Deterministic Hybrid Programs (`det-HP`) to Python

This module formalizes the deterministic intermediate language `det-HP`, the restricted
Python expression/statement syntax and small-step operational semantics (packaged as a
`Cslib.LTS`), the `Py(·)` compilation rules (Fig. 2 and Fig. 5), and the complete soundness
proofs from Megan Strauss and Stefan Mitsch (`arXiv:2305.08812`, Section 4 and Appendix A):

- Lemma 1 (`lem:terms`): term compilation is correct (`term_compilation_correct`).
- Lemma 2 (`lem:formulas`): formula compilation is correct (`formula_compilation_correct`).
- Theorem 6 (`thm:compilationcorrectness`): compilation of `det-HP` to Python is correct
  (`detHP_compilation_correct`).
- End-to-end safety preservation and counterexample transfer (Fig. 1 and Section 4).

## Main definitions

- `Papers.arxiv_2305_08812.ArithTerm`, `Papers.arxiv_2305_08812.QFArithFormula`,
  `Papers.arxiv_2305_08812.DetHP`: syntax of `det-HP` and embeddings into `dL`.
- `Papers.arxiv_2305_08812.PyExpr`, `Papers.arxiv_2305_08812.PyProg`: syntax of the
  restricted Python target language.
- `Papers.arxiv_2305_08812.PyEval`, `Papers.arxiv_2305_08812.PyBoolEval`,
  `Papers.arxiv_2305_08812.PyStep`, `Papers.arxiv_2305_08812.pyLTS`,
  `Papers.arxiv_2305_08812.PySteps`: Python expression and small-step operational semantics.
- `Papers.arxiv_2305_08812.pyCompileTerm`, `Papers.arxiv_2305_08812.pyCompileFormula`,
  `Papers.arxiv_2305_08812.pyCompileProg`: compilation rules `Py(·)` (Fig. 2).

## Main results

- `Papers.arxiv_2305_08812.term_compilation_correct`: Lemma 1 (`lem:terms`).
- `Papers.arxiv_2305_08812.formula_compilation_correct`: Lemma 2 (`lem:formulas`).
- `Papers.arxiv_2305_08812.detHP_compilation_correct`: Theorem 6 (`thm:compilationcorrectness`).
- `Papers.arxiv_2305_08812.safety_preservation_dL_to_python` and
  `Papers.arxiv_2305_08812.counterexample_transfer_python_to_dL`: Fig. 1 end-to-end theorems.
-/

public section

namespace Papers.arxiv_2305_08812

universe u

section DetHPSyntax

/-- Arithmetic terms of `det-HP` (`main.tex:479`, Fig. 2 lines 542--549, and Lemma 1 proof). -/
inductive ArithTerm (V : Type u) : Type u where
  /-- Real number literal (identifying `Float` with `ℝ` per Lemma 1). -/
  | lit : ℝ → ArithTerm V
  /-- Variable lookup. -/
  | var : V → ArithTerm V
  /-- Unary negation. -/
  | neg : ArithTerm V → ArithTerm V
  /-- Addition (`+`). -/
  | add : ArithTerm V → ArithTerm V → ArithTerm V
  /-- Subtraction (`-`). -/
  | sub : ArithTerm V → ArithTerm V → ArithTerm V
  /-- Multiplication (`*`). -/
  | mul : ArithTerm V → ArithTerm V → ArithTerm V
  /-- Division (`/`). -/
  | div : ArithTerm V → ArithTerm V → ArithTerm V
  /-- Exponentiation (`^`). -/
  | pow : ArithTerm V → ArithTerm V → ArithTerm V

/-- Semantic embedding of a `det-HP` arithmetic term into `dL` `Term`. -/
def ArithTerm.toTerm {V : Type u} : ArithTerm V → Term V
  | .lit r => .lit r
  | .var x => .var x
  | .neg e => .neg e.toTerm
  | .add e₁ e₂ => .add e₁.toTerm e₂.toTerm
  | .sub e₁ e₂ => .sub e₁.toTerm e₂.toTerm
  | .mul e₁ e₂ => .mul e₁.toTerm e₂.toTerm
  | .div e₁ e₂ => .div e₁.toTerm e₂.toTerm
  | .pow e₁ e₂ => .pow e₁.toTerm e₂.toTerm

/-- Quantifier-free real arithmetic formulas of `det-HP` (`main.tex:479`, Fig. 2 lines
550--556). -/
inductive QFArithFormula (V : Type u) : Type u where
  /-- Logical truth (`⊤`). -/
  | top : QFArithFormula V
  /-- Logical falsity (`⊥`). -/
  | bot : QFArithFormula V
  /-- Atomic comparison `θ ∼ η`. -/
  | cmp : CmpOp → ArithTerm V → ArithTerm V → QFArithFormula V
  /-- Logical negation (`¬P`). -/
  | not : QFArithFormula V → QFArithFormula V
  /-- Logical conjunction (`P ∧ Q`). -/
  | and : QFArithFormula V → QFArithFormula V → QFArithFormula V
  /-- Logical disjunction (`P ∨ Q`). -/
  | or : QFArithFormula V → QFArithFormula V → QFArithFormula V

/-- Semantic embedding of a quantifier-free `det-HP` formula into `dL` `Formula`. -/
def QFArithFormula.toFormula {V : Type u} : QFArithFormula V → Formula V
  | .top => .top
  | .bot => .bot
  | .cmp op e₁ e₂ => .cmp op e₁.toTerm e₂.toTerm
  | .not p => .not p.toFormula
  | .and p q => .and p.toFormula q.toFormula
  | .or p q => .or p.toFormula q.toFormula

/-- Deterministic hybrid programs `det-HP` (`main.tex:480`): assignments, sequential composition,
deterministic `if-else`, and deterministic `while` loops. -/
inductive DetHP (V : Type u) : Type u where
  /-- Deterministic assignment `x := θ`. -/
  | assign : V → ArithTerm V → DetHP V
  /-- Sequential composition `α ; β`. -/
  | seq : DetHP V → DetHP V → DetHP V
  /-- Deterministic conditional `if P α else β`, defined as `(?P; α) ∪ (?¬P; β)`. -/
  | ite : QFArithFormula V → DetHP V → DetHP V → DetHP V
  /-- Deterministic while loop `while P α`, defined as `(?P; α)*; ?¬P`. -/
  | while_ : QFArithFormula V → DetHP V → DetHP V

/-- Semantic embedding of `det-HP` into `dL` hybrid programs (`main.tex:480`). -/
def DetHP.toHP {V : Type u} : DetHP V → HP V
  | .assign x e => .assign x e.toTerm
  | .seq α β => .seq α.toHP β.toHP
  | .ite p α β =>
    .choice (.seq (.test p.toFormula) α.toHP) (.seq (.test (.not p.toFormula)) β.toHP)
  | .while_ p α =>
    .seq (.star (.seq (.test p.toFormula) α.toHP)) (.test (.not p.toFormula))

@[simp]
theorem ArithTerm.toTerm_lit {V : Type u} (r : ℝ) :
    (ArithTerm.lit (V := V) r).toTerm = .lit r := by rfl

@[simp]
theorem ArithTerm.toTerm_var {V : Type u} (x : V) :
    (ArithTerm.var x).toTerm = .var x := by rfl

@[simp]
theorem ArithTerm.toTerm_neg {V : Type u} (e : ArithTerm V) :
    e.neg.toTerm = .neg e.toTerm := by rfl

@[simp]
theorem ArithTerm.toTerm_add {V : Type u} (e₁ e₂ : ArithTerm V) :
    (e₁.add e₂).toTerm = .add e₁.toTerm e₂.toTerm := by rfl

@[simp]
theorem ArithTerm.toTerm_sub {V : Type u} (e₁ e₂ : ArithTerm V) :
    (e₁.sub e₂).toTerm = .sub e₁.toTerm e₂.toTerm := by rfl

@[simp]
theorem ArithTerm.toTerm_mul {V : Type u} (e₁ e₂ : ArithTerm V) :
    (e₁.mul e₂).toTerm = .mul e₁.toTerm e₂.toTerm := by rfl

@[simp]
theorem ArithTerm.toTerm_div {V : Type u} (e₁ e₂ : ArithTerm V) :
    (e₁.div e₂).toTerm = .div e₁.toTerm e₂.toTerm := by rfl

@[simp]
theorem ArithTerm.toTerm_pow {V : Type u} (e₁ e₂ : ArithTerm V) :
    (e₁.pow e₂).toTerm = .pow e₁.toTerm e₂.toTerm := by rfl

@[simp]
theorem QFArithFormula.toFormula_top {V : Type u} :
    (QFArithFormula.top (V := V)).toFormula = .top := by rfl

@[simp]
theorem QFArithFormula.toFormula_bot {V : Type u} :
    (QFArithFormula.bot (V := V)).toFormula = .bot := by rfl

@[simp]
theorem QFArithFormula.toFormula_cmp {V : Type u} (op : CmpOp) (e₁ e₂ : ArithTerm V) :
    (QFArithFormula.cmp op e₁ e₂).toFormula = .cmp op e₁.toTerm e₂.toTerm := by rfl

@[simp]
theorem QFArithFormula.toFormula_not {V : Type u} (p : QFArithFormula V) :
    p.not.toFormula = .not p.toFormula := by rfl

@[simp]
theorem QFArithFormula.toFormula_and {V : Type u} (p q : QFArithFormula V) :
    (p.and q).toFormula = .and p.toFormula q.toFormula := by rfl

@[simp]
theorem QFArithFormula.toFormula_or {V : Type u} (p q : QFArithFormula V) :
    (p.or q).toFormula = .or p.toFormula q.toFormula := by rfl

@[simp]
theorem DetHP.toHP_assign {V : Type u} (x : V) (e : ArithTerm V) :
    (DetHP.assign x e).toHP = .assign x e.toTerm := by rfl

@[simp]
theorem DetHP.toHP_seq {V : Type u} (α β : DetHP V) :
    (DetHP.seq α β).toHP = .seq α.toHP β.toHP := by rfl

@[simp]
theorem DetHP.toHP_ite {V : Type u} (p : QFArithFormula V) (α β : DetHP V) :
    (DetHP.ite p α β).toHP =
      .choice (.seq (.test p.toFormula) α.toHP) (.seq (.test (.not p.toFormula)) β.toHP) := by
  rfl

@[simp]
theorem DetHP.toHP_while {V : Type u} (p : QFArithFormula V) (α : DetHP V) :
    (DetHP.while_ p α).toHP =
      .seq (.star (.seq (.test p.toFormula) α.toHP)) (.test (.not p.toFormula)) := by
  rfl

end DetHPSyntax

section PythonSyntaxAndSemantics

/-- Binary arithmetic operators `∘ ∈ {+, -, *, /, **}` of the restricted Python subset
(`main.tex:533`). -/
inductive PyArithOp where
  /-- Addition (`+`). -/
  | add : PyArithOp
  /-- Subtraction (`-`). -/
  | sub : PyArithOp
  /-- Multiplication (`*`). -/
  | mul : PyArithOp
  /-- Division (`/`). -/
  | div : PyArithOp
  /-- Exponentiation (`**`). -/
  | pow : PyArithOp
  deriving DecidableEq, Repr

/-- Real-valued semantics of a Python arithmetic operator under the `Float = ℝ` abstraction
(`main.tex:523, 567`). -/
noncomputable def PyArithOp.eval : PyArithOp → ℝ → ℝ → ℝ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .pow, a, b => Real.rpow a b

@[simp]
theorem PyArithOp.eval_add (a b : ℝ) : PyArithOp.add.eval a b = a + b := by rfl

@[simp]
theorem PyArithOp.eval_sub (a b : ℝ) : PyArithOp.sub.eval a b = a - b := by rfl

@[simp]
theorem PyArithOp.eval_mul (a b : ℝ) : PyArithOp.mul.eval a b = a * b := by rfl

@[simp]
theorem PyArithOp.eval_div (a b : ℝ) : PyArithOp.div.eval a b = a / b := by rfl

@[simp]
theorem PyArithOp.eval_pow (a b : ℝ) : PyArithOp.pow.eval a b = Real.rpow a b := by rfl

/-- Restricted Python expression syntax `pexpr` (`main.tex:527--529`, Fig. 2). -/
inductive PyExpr (V : Type u) : Type u where
  /-- Boolean literal `True`. -/
  | trueLit : PyExpr V
  /-- Boolean literal `False`. -/
  | falseLit : PyExpr V
  /-- Integer literal `z ∈ ℤ`. -/
  | intLit : ℤ → PyExpr V
  /-- Floating-point literal `r ∈ Float = ℝ`. -/
  | floatLit : ℝ → PyExpr V
  /-- Stack variable lookup `x`. -/
  | var : V → PyExpr V
  /-- Unary arithmetic negation `-e`. -/
  | neg : PyExpr V → PyExpr V
  /-- Binary arithmetic operation `e₁ ∘ e₂`. -/
  | binArith : PyArithOp → PyExpr V → PyExpr V → PyExpr V
  /-- Binary comparison `e₁ • e₂`. -/
  | binCmp : CmpOp → PyExpr V → PyExpr V → PyExpr V
  /-- Boolean negation `not e`. -/
  | not : PyExpr V → PyExpr V
  /-- Boolean conjunction `e₁ and e₂`. -/
  | and : PyExpr V → PyExpr V → PyExpr V
  /-- Boolean disjunction `e₁ or e₂`. -/
  | or : PyExpr V → PyExpr V → PyExpr V

/-- Restricted Python statement syntax `pprg` (`main.tex:530`, Fig. 2, and Fig. 5). -/
inductive PyProg (V : Type u) : Type u where
  /-- Terminated program `⊥`. -/
  | done : PyProg V
  /-- No-op statement `pass`. -/
  | pass : PyProg V
  /-- Variable assignment `x = e`. -/
  | assign : V → PyExpr V → PyProg V
  /-- Conditional `if e: a else: b`. -/
  | ite : PyExpr V → PyProg V → PyProg V → PyProg V
  /-- Loop `while e: body else: els`. -/
  | while_ : PyExpr V → PyProg V → PyProg V → PyProg V
  /-- Sequential composition `s₁ ; s₂`. -/
  | seq : PyProg V → PyProg V → PyProg V

/-- Arithmetic evaluation relation `eval(e)_ν → u` for Python expressions under `Float = ℝ`
(`main.tex:564, 576--579`). -/
inductive PyEval {V : Type u} : PyExpr V → State V → ℝ → Prop where
  /-- Integer literal evaluates to its real value. -/
  | intLit (z : ℤ) (ν : State V) : PyEval (.intLit z) ν (z : ℝ)
  /-- Real/float literal evaluates to itself. -/
  | floatLit (r : ℝ) (ν : State V) : PyEval (.floatLit r) ν r
  /-- Stack variable evaluates to `ν x`. -/
  | var (x : V) (ν : State V) : PyEval (.var x) ν (ν x)
  /-- Unary negation evaluates to `-c`. -/
  | neg {e : PyExpr V} {ν : State V} {c : ℝ} (h : PyEval e ν c) :
      PyEval (.neg e) ν (-c)
  /-- Binary arithmetic operator evaluates to `op.eval c d`. -/
  | binArith (op : PyArithOp) {e₁ e₂ : PyExpr V} {ν : State V} {c d : ℝ}
      (h₁ : PyEval e₁ ν c) (h₂ : PyEval e₂ ν d) :
      PyEval (.binArith op e₁ e₂) ν (op.eval c d)

/-- Boolean evaluation relation `ν(bool e) → b` for Python expressions
(`main.tex:564, 584, 593--594`). -/
inductive PyBoolEval {V : Type u} : State V → PyExpr V → Bool → Prop where
  /-- `True` evaluates to `true`. -/
  | trueLit (ν : State V) : PyBoolEval ν .trueLit true
  /-- `False` evaluates to `false`. -/
  | falseLit (ν : State V) : PyBoolEval ν .falseLit false
  /-- Comparison evaluates to `true` iff `op.eval c d` holds. -/
  | binCmp (op : CmpOp) {e₁ e₂ : PyExpr V} {ν : State V} {c d : ℝ} {b : Bool}
      (h₁ : PyEval e₁ ν c) (h₂ : PyEval e₂ ν d) (hb : b = true ↔ op.eval c d) :
      PyBoolEval ν (.binCmp op e₁ e₂) b
  /-- `not e` negates the Boolean result of `e`. -/
  | not {e : PyExpr V} {ν : State V} {b : Bool} (h : PyBoolEval ν e b) :
      PyBoolEval ν (.not e) (!b)
  /-- `e₁ and e₂` takes the conjunction of the Boolean results. -/
  | and {e₁ e₂ : PyExpr V} {ν : State V} {b₁ b₂ : Bool}
      (h₁ : PyBoolEval ν e₁ b₁) (h₂ : PyBoolEval ν e₂ b₂) :
      PyBoolEval ν (.and e₁ e₂) (b₁ && b₂)
  /-- `e₁ or e₂` takes the disjunction of the Boolean results. -/
  | or {e₁ e₂ : PyExpr V} {ν : State V} {b₁ b₂ : Bool}
      (h₁ : PyBoolEval ν e₁ b₁) (h₂ : PyBoolEval ν e₂ b₂) :
      PyBoolEval ν (.or e₁ e₂) (b₁ || b₂)

/-- Small-step operational semantics of the restricted Python subset (Fig. 5, `main.tex:760--770`,
and `pass` rule on `main.tex:643, 658`). -/
inductive PyStep {V : Type u} : PyProg V × State V → PyProg V × State V → Prop where
  /-- `assign-exec`: `(x = e, ν) → (⊥, ν[x ↦ u])` for `eval(e)_ν → u`. -/
  | assignExec {x : V} {e : PyExpr V} {ν ω : State V} {u : ℝ}
      (he : PyEval e ν u) (hupd : ω x = u ∧ ∀ y, y ≠ x → ω y = ν y) :
      PyStep (.assign x e, ν) (.done, ω)
  /-- `pass`: `(pass, ν) → (⊥, ν)`. -/
  | passStep (ν : State V) :
      PyStep (.pass, ν) (.done, ν)
  /-- `if-true`: `(if e: a else: b, ν) → (a, ν)` when `ν(bool e) → true`. -/
  | ifTrue {e : PyExpr V} {a b : PyProg V} {ν : State V}
      (h : PyBoolEval ν e true) :
      PyStep (.ite e a b, ν) (a, ν)
  /-- `if-false`: `(if e: a else: b, ν) → (b, ν)` when `ν(bool e) → false`. -/
  | ifFalse {e : PyExpr V} {a b : PyProg V} {ν : State V}
      (h : PyBoolEval ν e false) :
      PyStep (.ite e a b, ν) (b, ν)
  /-- `while-true`: `(while e: a else: b, ν) → (a ; while e: a else: b, ν)` when
  `ν(bool e) → true`. -/
  | whileTrue {e : PyExpr V} {a b : PyProg V} {ν : State V}
      (h : PyBoolEval ν e true) :
      PyStep (.while_ e a b, ν) (.seq a (.while_ e a b), ν)
  /-- `while-false`: `(while e: a else: b, ν) → (b, ν)` when `ν(bool e) → false`. -/
  | whileFalse {e : PyExpr V} {a b : PyProg V} {ν : State V}
      (h : PyBoolEval ν e false) :
      PyStep (.while_ e a b, ν) (b, ν)
  /-- `sequence-first`: `(s ; s', ν) → (t ; s', ω)` when `(s, ν) → (t, ω)`. -/
  | seqFirst {s t s' : PyProg V} {ν ω : State V}
      (h : PyStep (s, ν) (t, ω)) :
      PyStep (.seq s s', ν) (.seq t s', ω)
  /-- `sequence-elim`: `(⊥ ; s, ν) → (s, ν)`. -/
  | seqElim (s : PyProg V) (ν : State V) :
      PyStep (.seq .done s, ν) (s, ν)

/-- `Cslib.LTS` packaging of the Python small-step operational semantics. -/
def pyLTS (V : Type u) : Cslib.LTS (PyProg V × State V) Unit where
  Tr c _ c' := PyStep c c'

/-- Multi-step execution relation `(p, ν) →* (p', ω)` defined via `Cslib.LTS.CanReach`. -/
def PySteps {V : Type u} (c₁ c₂ : PyProg V × State V) : Prop :=
  (pyLTS V).CanReach c₁ c₂

/-- Equivalence between `PySteps` and reflexive-transitive closure of `PyStep`. -/
theorem pySteps_iff_reflTransGen {V : Type u} (c₁ c₂ : PyProg V × State V) :
    PySteps c₁ c₂ ↔ Relation.ReflTransGen PyStep c₁ c₂ := by
  rw [PySteps, ← Cslib.LTS.reflTransGen_unlabelledTr_iff]
  have hunlab : (pyLTS V).UnlabelledTr = PyStep := by
    funext a b
    exact propext ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩
  rw [hunlab]

/-- Single small step implies multi-step execution. -/
theorem pySteps_single {V : Type u} {c₁ c₂ : PyProg V × State V} (h : PyStep c₁ c₂) :
    PySteps c₁ c₂ := by
  rw [pySteps_iff_reflTransGen]
  exact Relation.ReflTransGen.single h

/-- Multi-step execution is reflexive. -/
theorem pySteps_refl {V : Type u} (c : PyProg V × State V) : PySteps c c := by
  rw [pySteps_iff_reflTransGen]

/-- Multi-step execution is transitive. -/
theorem pySteps_trans {V : Type u} {c₁ c₂ c₃ : PyProg V × State V}
    (h₁ : PySteps c₁ c₂) (h₂ : PySteps c₂ c₃) : PySteps c₁ c₃ := by
  rw [pySteps_iff_reflTransGen] at h₁ h₂ ⊢
  exact Relation.ReflTransGen.trans h₁ h₂

end PythonSyntaxAndSemantics

section CompilationRules

/-- Compilation `Py(θ)` of `det-HP` arithmetic terms to Python expressions (Fig. 2,
`main.tex:542--549`, plus unary negation per Lemma 1 proof). -/
def pyCompileTerm {V : Type u} : ArithTerm V → PyExpr V
  | .lit r => .floatLit r
  | .var x => .var x
  | .neg e => .neg (pyCompileTerm e)
  | .add e₁ e₂ => .binArith .add (pyCompileTerm e₁) (pyCompileTerm e₂)
  | .sub e₁ e₂ => .binArith .sub (pyCompileTerm e₁) (pyCompileTerm e₂)
  | .mul e₁ e₂ => .binArith .mul (pyCompileTerm e₁) (pyCompileTerm e₂)
  | .div e₁ e₂ => .binArith .div (pyCompileTerm e₁) (pyCompileTerm e₂)
  | .pow e₁ e₂ => .binArith .pow (pyCompileTerm e₁) (pyCompileTerm e₂)

/-- Compilation `Py(P)` of `det-HP` quantifier-free formulas to Python Boolean expressions
(Fig. 2, `main.tex:550--556`). -/
def pyCompileFormula {V : Type u} : QFArithFormula V → PyExpr V
  | .top => .trueLit
  | .bot => .falseLit
  | .cmp op e₁ e₂ => .binCmp op (pyCompileTerm e₁) (pyCompileTerm e₂)
  | .not p => .not (pyCompileFormula p)
  | .and p q => .and (pyCompileFormula p) (pyCompileFormula q)
  | .or p q => .or (pyCompileFormula p) (pyCompileFormula q)

/-- Compilation `Py(α)` of `det-HP` programs to restricted Python programs (Fig. 2,
`main.tex:538--541`, and sequential composition `main.tex:629`). -/
def pyCompileProg {V : Type u} : DetHP V → PyProg V
  | .assign x e => .assign x (pyCompileTerm e)
  | .seq α β => .seq (pyCompileProg α) (pyCompileProg β)
  | .ite p α β => .ite (pyCompileFormula p) (pyCompileProg α) (pyCompileProg β)
  | .while_ p α => .while_ (pyCompileFormula p) (pyCompileProg α) .pass

@[simp]
theorem pyCompileTerm_lit {V : Type u} (r : ℝ) :
    pyCompileTerm (ArithTerm.lit (V := V) r) = .floatLit r := by rfl

@[simp]
theorem pyCompileTerm_var {V : Type u} (x : V) :
    pyCompileTerm (ArithTerm.var x) = .var x := by rfl

@[simp]
theorem pyCompileTerm_neg {V : Type u} (e : ArithTerm V) :
    pyCompileTerm e.neg = .neg (pyCompileTerm e) := by rfl

@[simp]
theorem pyCompileTerm_add {V : Type u} (e₁ e₂ : ArithTerm V) :
    pyCompileTerm (e₁.add e₂) = .binArith .add (pyCompileTerm e₁) (pyCompileTerm e₂) := by rfl

@[simp]
theorem pyCompileTerm_sub {V : Type u} (e₁ e₂ : ArithTerm V) :
    pyCompileTerm (e₁.sub e₂) = .binArith .sub (pyCompileTerm e₁) (pyCompileTerm e₂) := by rfl

@[simp]
theorem pyCompileTerm_mul {V : Type u} (e₁ e₂ : ArithTerm V) :
    pyCompileTerm (e₁.mul e₂) = .binArith .mul (pyCompileTerm e₁) (pyCompileTerm e₂) := by rfl

@[simp]
theorem pyCompileTerm_div {V : Type u} (e₁ e₂ : ArithTerm V) :
    pyCompileTerm (e₁.div e₂) = .binArith .div (pyCompileTerm e₁) (pyCompileTerm e₂) := by rfl

@[simp]
theorem pyCompileTerm_pow {V : Type u} (e₁ e₂ : ArithTerm V) :
    pyCompileTerm (e₁.pow e₂) = .binArith .pow (pyCompileTerm e₁) (pyCompileTerm e₂) := by rfl

@[simp]
theorem pyCompileFormula_top {V : Type u} :
    pyCompileFormula (QFArithFormula.top (V := V)) = .trueLit := by rfl

@[simp]
theorem pyCompileFormula_bot {V : Type u} :
    pyCompileFormula (QFArithFormula.bot (V := V)) = .falseLit := by rfl

@[simp]
theorem pyCompileFormula_cmp {V : Type u} (op : CmpOp) (e₁ e₂ : ArithTerm V) :
    pyCompileFormula (QFArithFormula.cmp op e₁ e₂) =
      .binCmp op (pyCompileTerm e₁) (pyCompileTerm e₂) := by rfl

@[simp]
theorem pyCompileFormula_not {V : Type u} (p : QFArithFormula V) :
    pyCompileFormula p.not = .not (pyCompileFormula p) := by rfl

@[simp]
theorem pyCompileFormula_and {V : Type u} (p q : QFArithFormula V) :
    pyCompileFormula (p.and q) = .and (pyCompileFormula p) (pyCompileFormula q) := by rfl

@[simp]
theorem pyCompileFormula_or {V : Type u} (p q : QFArithFormula V) :
    pyCompileFormula (p.or q) = .or (pyCompileFormula p) (pyCompileFormula q) := by rfl

@[simp]
theorem pyCompileProg_assign {V : Type u} (x : V) (e : ArithTerm V) :
    pyCompileProg (DetHP.assign x e) = .assign x (pyCompileTerm e) := by rfl

@[simp]
theorem pyCompileProg_seq {V : Type u} (α β : DetHP V) :
    pyCompileProg (DetHP.seq α β) = .seq (pyCompileProg α) (pyCompileProg β) := by rfl

@[simp]
theorem pyCompileProg_ite {V : Type u} (p : QFArithFormula V) (α β : DetHP V) :
    pyCompileProg (DetHP.ite p α β) =
      .ite (pyCompileFormula p) (pyCompileProg α) (pyCompileProg β) := by rfl

@[simp]
theorem pyCompileProg_while {V : Type u} (p : QFArithFormula V) (α : DetHP V) :
    pyCompileProg (DetHP.while_ p α) =
      .while_ (pyCompileFormula p) (pyCompileProg α) .pass := by rfl

end CompilationRules

section CompilationCorrectness

variable {V : Type u}

/-- Bidirectional characterization of Python evaluation on compiled arithmetic terms. -/
theorem pyEval_compileTerm_iff (θ : ArithTerm V) (ν : State V) (u : ℝ) :
    PyEval (pyCompileTerm θ) ν u ↔ evalTerm ν θ.toTerm = u := by
  induction θ generalizing u with
  | lit r =>
    constructor
    · intro h; cases h; simp
    · rintro rfl; simpa [pyCompileTerm] using PyEval.floatLit r ν
  | var x =>
    constructor
    · intro h; cases h; simp
    · rintro rfl; simpa [pyCompileTerm] using PyEval.var x ν
  | neg e ih =>
    constructor
    · intro h
      cases h with
      | neg he => simp [(ih _).mp he]
    · rintro rfl
      simpa [pyCompileTerm] using PyEval.neg ((ih _).mpr rfl)
  | add e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      cases h with
      | binArith _ h₁ h₂ => simp [(ih₁ _).mp h₁, (ih₂ _).mp h₂]
    · rintro rfl
      simpa [pyCompileTerm] using PyEval.binArith .add ((ih₁ _).mpr rfl) ((ih₂ _).mpr rfl)
  | sub e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      cases h with
      | binArith _ h₁ h₂ => simp [(ih₁ _).mp h₁, (ih₂ _).mp h₂]
    · rintro rfl
      simpa [pyCompileTerm] using PyEval.binArith .sub ((ih₁ _).mpr rfl) ((ih₂ _).mpr rfl)
  | mul e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      cases h with
      | binArith _ h₁ h₂ => simp [(ih₁ _).mp h₁, (ih₂ _).mp h₂]
    · rintro rfl
      simpa [pyCompileTerm] using PyEval.binArith .mul ((ih₁ _).mpr rfl) ((ih₂ _).mpr rfl)
  | div e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      cases h with
      | binArith _ h₁ h₂ => simp [(ih₁ _).mp h₁, (ih₂ _).mp h₂]
    · rintro rfl
      simpa [pyCompileTerm] using PyEval.binArith .div ((ih₁ _).mpr rfl) ((ih₂ _).mpr rfl)
  | pow e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      cases h with
      | binArith _ h₁ h₂ => simp [(ih₁ _).mp h₁, (ih₂ _).mp h₂]
    · rintro rfl
      simpa [pyCompileTerm] using PyEval.binArith .pow ((ih₁ _).mpr rfl) ((ih₂ _).mpr rfl)

/-- **Lemma 1 (Term compilation is correct)** (`lem:terms`, `main.tex:566--581`): assuming
`Float = ℝ`, if `eval(Py(θ))_ν → u`, then `ν⟦θ⟧ = u`. -/
theorem term_compilation_correct (θ : ArithTerm V) (ν : State V) (u : ℝ)
    (heval : PyEval (pyCompileTerm θ) ν u) :
    evalTerm ν θ.toTerm = u :=
  (pyEval_compileTerm_iff θ ν u).mp heval

/-- Bidirectional Boolean characterization of Python evaluation on compiled formulas. -/
theorem pyBoolEval_compileFormula_iff (φ : QFArithFormula V) (ν : State V) (b : Bool) :
    PyBoolEval ν (pyCompileFormula φ) b ↔ (b = true ↔ evalFormula φ.toFormula ν) := by
  induction φ generalizing b with
  | top =>
    constructor
    · intro h; cases h; simp
    · intro hb
      cases b with
      | true => exact .trueLit ν
      | false => exfalso; exact Bool.false_ne_true (hb.mpr (by simp))
  | bot =>
    constructor
    · intro h; cases h; simp
    · intro hb
      cases b with
      | true => exfalso; exact (evalFormula_bot ν).mp (hb.mp rfl)
      | false => exact .falseLit ν
  | cmp op e₁ e₂ =>
    constructor
    · intro h
      cases h with
      | binCmp _ h₁ h₂ hb =>
        rw [pyEval_compileTerm_iff] at h₁ h₂
        simpa [h₁, h₂] using hb
    · intro hb
      refine .binCmp op ((pyEval_compileTerm_iff e₁ ν _).mpr rfl)
        ((pyEval_compileTerm_iff e₂ ν _).mpr rfl) ?_
      simpa using hb
  | not p ih =>
    constructor
    · intro h
      cases h with
      | not hp =>
        have hp' := (ih _).mp hp
        cases ‹Bool› <;> simp_all
    · intro hb
      classical
      have hneg : (!b) = true ↔ evalFormula p.toFormula ν := by
        cases b <;> simp_all
      have hsub := (ih (!b)).mpr hneg
      have hnot : PyBoolEval ν (.not (pyCompileFormula p)) (!!b) := PyBoolEval.not hsub
      simpa [pyCompileFormula] using hnot
  | and p q ihp ihq =>
    constructor
    · intro h
      cases h with
      | and hp hq =>
        have hp' := (ihp _).mp hp
        have hq' := (ihq _).mp hq
        rw [QFArithFormula.toFormula_and, evalFormula_and]
        cases ‹Bool› <;> cases ‹Bool› <;> simp_all
    · intro hb
      classical
      let b₁ : Bool := decide (evalFormula p.toFormula ν)
      let b₂ : Bool := decide (evalFormula q.toFormula ν)
      have hp : PyBoolEval ν (pyCompileFormula p) b₁ :=
        (ihp b₁).mpr (by simp [b₁])
      have hq : PyBoolEval ν (pyCompileFormula q) b₂ :=
        (ihq b₂).mpr (by simp [b₂])
      have hband : b = (b₁ && b₂) := by
        cases b <;> simp [b₁, b₂, evalFormula_and] at hb ⊢ <;> tauto
      rw [hband]
      exact .and hp hq
  | or p q ihp ihq =>
    constructor
    · intro h
      cases h with
      | or hp hq =>
        have hp' := (ihp _).mp hp
        have hq' := (ihq _).mp hq
        rw [QFArithFormula.toFormula_or, evalFormula_or]
        cases ‹Bool› <;> cases ‹Bool› <;> simp_all
    · intro hb
      classical
      let b₁ : Bool := decide (evalFormula p.toFormula ν)
      let b₂ : Bool := decide (evalFormula q.toFormula ν)
      have hp : PyBoolEval ν (pyCompileFormula p) b₁ :=
        (ihp b₁).mpr (by simp [b₁])
      have hq : PyBoolEval ν (pyCompileFormula q) b₂ :=
        (ihq b₂).mpr (by simp [b₂])
      have hbor : b = (b₁ || b₂) := by
        cases b <;> simp [b₁, b₂, evalFormula_or] at hb ⊢ <;> tauto
      rw [hbor]
      exact .or hp hq

/-- **Lemma 2 (Formula compilation is correct)** (`lem:formulas`, `main.tex:583--596`):
`ν ⊨ φ` iff `ν(bool Py(φ)) → true`. -/
theorem formula_compilation_correct (φ : QFArithFormula V) (ν : State V) :
    evalFormula φ.toFormula ν ↔ PyBoolEval ν (pyCompileFormula φ) true := by
  rw [pyBoolEval_compileFormula_iff]
  simp

private theorem pyMTr_done_eq {ν ω : State V} {μs : List Unit}
    (h : (pyLTS V).MTr (.done, ν) μs (.done, ω)) : ν = ω := by
  cases h with
  | refl => rfl
  | stepL hstep _ => cases hstep

private theorem pyMTr_pass_eq {ν ω : State V} {μs : List Unit}
    (h : (pyLTS V).MTr (.pass, ν) μs (.done, ω)) : ν = ω := by
  cases h with
  | stepL hstep hrest =>
    cases hstep
    exact pyMTr_done_eq hrest

private theorem pyMTr_seq_done {s₁ s₂ : PyProg V} {ν ω : State V} {μs : List Unit}
    (h : (pyLTS V).MTr (.seq s₁ s₂, ν) μs (.done, ω)) :
    ∃ (μ : State V) (μs₁ μs₂ : List Unit),
      (pyLTS V).MTr (s₁, ν) μs₁ (.done, μ) ∧
      (pyLTS V).MTr (s₂, μ) μs₂ (.done, ω) ∧
      μs₁.length + μs₂.length < μs.length := by
  generalize hc : (PyProg.seq s₁ s₂, ν) = c₁ at h
  generalize hd : (PyProg.done, ω) = c₂ at h
  induction h generalizing s₁ s₂ ν with
  | refl =>
    rw [← hc] at hd
    cases hd
  | @stepL c₁ μ c₃ μs' c₂ hstep hrest ih =>
    subst hc
    cases hstep with
    | seqFirst hsub =>
      obtain ⟨μmid, μs₁, μs₂, hm₁, hm₂, hlen⟩ := ih rfl hd
      refine ⟨μmid, () :: μs₁, μs₂, .stepL hsub hm₁, hm₂, ?_⟩
      simp only [List.length_cons] at hlen ⊢
      omega
    | seqElim =>
      subst hd
      refine ⟨ν, [], μs', .refl, hrest, ?_⟩
      simp

private theorem pyMTr_compileProg_correct (α : DetHP V) :
    ∀ {ν ω : State V} {μs : List Unit},
      (pyLTS V).MTr (pyCompileProg α, ν) μs (.done, ω) → evalHP α.toHP ν ω := by
  induction α with
  | assign x e =>
    intro ν ω μs h
    cases h with
    | stepL hstep hrest =>
      cases hstep with
      | assignExec he hupd =>
        have hdone := pyMTr_done_eq hrest
        subst hdone
        rw [DetHP.toHP_assign, evalHP_assign]
        exact ⟨by rw [hupd.1, term_compilation_correct e ν _ he], hupd.2⟩
  | seq α β ihα ihβ =>
    intro ν ω μs h
    obtain ⟨μ, μs₁, μs₂, h₁, h₂, _⟩ := pyMTr_seq_done h
    rw [DetHP.toHP_seq, evalHP_seq]
    exact ⟨μ, ihα h₁, ihβ h₂⟩
  | ite p α β ihα ihβ =>
    intro ν ω μs h
    cases h with
    | stepL hstep hrest =>
      rw [DetHP.toHP_ite, evalHP_choice]
      cases hstep with
      | ifTrue htrue =>
        left
        rw [evalHP_seq]
        refine ⟨ν, ?_, ihα hrest⟩
        rw [evalHP_test]
        exact ⟨rfl, (formula_compilation_correct p ν).mpr htrue⟩
      | ifFalse hfalse =>
        right
        rw [evalHP_seq]
        refine ⟨ν, ?_, ihβ hrest⟩
        rw [evalHP_test, evalFormula_not]
        have hf := (pyBoolEval_compileFormula_iff p ν false).mp hfalse
        exact ⟨rfl, fun hp ↦ Bool.false_ne_true (hf.mpr hp)⟩
  | while_ p α ihα =>
    intro ν ω μs h
    suffices haux : ∀ n : ℕ, ∀ {ν ω : State V} {μs : List Unit}, μs.length ≤ n →
        (pyLTS V).MTr (pyCompileProg (.while_ p α), ν) μs (.done, ω) →
        evalHP (DetHP.while_ p α).toHP ν ω from
      haux μs.length le_rfl h
    intro n
    induction n with
    | zero =>
      intro ν ω μs hlen hrun
      cases μs with
      | nil => cases hrun
      | cons _ _ => simp at hlen
    | succ k ihk =>
      intro ν ω μs hlen hrun
      cases hrun with
      | stepL hstep hrest =>
        cases hstep with
        | whileTrue htrue =>
          obtain ⟨μ, μs₁, μs₂, hbody, hloop, hlt⟩ := pyMTr_seq_done hrest
          have hα : evalHP α.toHP ν μ := ihα hbody
          have hp : evalFormula p.toFormula ν := (formula_compilation_correct p ν).mpr htrue
          have hlen₂ : μs₂.length ≤ k := by
            simp only [List.length_cons] at hlen
            omega
          have htail : evalHP (DetHP.while_ p α).toHP μ ω := ihk hlen₂ hloop
          rw [DetHP.toHP_while, evalHP_seq] at htail ⊢
          rcases htail with ⟨ξ, hstar, hnot⟩
          refine ⟨ξ, evalHP_star_head ?_ hstar, hnot⟩
          rw [evalHP_seq]
          exact ⟨ν, by rw [evalHP_test]; exact ⟨rfl, hp⟩, hα⟩
        | whileFalse hfalse =>
          have heq := pyMTr_pass_eq hrest
          subst heq
          rw [DetHP.toHP_while, evalHP_seq]
          refine ⟨ν, evalHP_star_refl _ ν, ?_⟩
          rw [evalHP_test, evalFormula_not]
          have hf := (pyBoolEval_compileFormula_iff p ν false).mp hfalse
          exact ⟨rfl, fun hp ↦ Bool.false_ne_true (hf.mpr hp)⟩

/-- **Theorem 6 (Compilation of `det-HP` to Python is correct)** (`thm:compilationcorrectness`,
`main.tex:598--662`): every state reachable by executing the compiled Python program `Py(α)` is
also reachable by the source deterministic hybrid program `α`. -/
theorem detHP_compilation_correct (α : DetHP V) (ν ω : State V)
    (hrun : PySteps (pyCompileProg α, ν) (.done, ω)) :
    evalHP α.toHP ν ω := by
  rcases hrun with ⟨μs, hm⟩
  exact pyMTr_compileProg_correct α hm

/-- **Safety Preservation (`dL` → `dRL` → Python)** (Fig. 1 and Section 4, `main.tex:142--172,
664--665`): if `ν ⊨ Γ`, `ν ⊨ [α]P`, `Γ ⊢ D ≤ α`, and `(Py(D), ν) →* (⊥, ω)`, then `ω ⊨ P`. -/
theorem safety_preservation_dL_to_python {Γ P : Formula V} {α : HP V} {d : DetHP V}
    {ν ω : State V}
    (hΓ : evalFormula Γ ν)
    (hsafe : evalFormula (.box α P) ν)
    (href : HP.RefinesUnder Γ d.toHP α)
    (hrun : PySteps (pyCompileProg d, ν) (.done, ω)) :
    evalFormula P ω := by
  have hd : evalHP d.toHP ν ω := detHP_compilation_correct d ν ω hrun
  have hα : evalHP α ν ω := href.eval hΓ hd
  rw [evalFormula_box] at hsafe
  exact hsafe ω hα

/-- **Counterexample Transfer (Python → `dRL` → `dL`)** (Fig. 1 and Section 4,
`main.tex:142--172, 664--665`): any unsafe execution `(Py(D), ν) →* (⊥, ω)` with `ω ⊭ P` of a
refinement `Γ ⊢ D ≤ α` transfers back to a counterexample `ν ⊭ [α]P` of the formal `dL` model. -/
theorem counterexample_transfer_python_to_dL {Γ P : Formula V} {α : HP V} {d : DetHP V}
    {ν ω : State V}
    (hΓ : evalFormula Γ ν)
    (href : HP.RefinesUnder Γ d.toHP α)
    (hrun : PySteps (pyCompileProg d, ν) (.done, ω))
    (hunsafe : ¬ evalFormula P ω) :
    ¬ evalFormula (.box α P) ν :=
  fun hsafe ↦ hunsafe (safety_preservation_dL_to_python hΓ hsafe href hrun)

end CompilationCorrectness

end Papers.arxiv_2305_08812
