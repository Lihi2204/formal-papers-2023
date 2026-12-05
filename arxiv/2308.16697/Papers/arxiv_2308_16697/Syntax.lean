module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Game semantics for the
   constructive $\mu$-calculus", arXiv:2308.16697v1, https://arxiv.org/abs/2308.16697v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic

import Mathlib.Data.List.Nodup

/-!
# Syntax, Polarity, Well-Namedness, and Substitution for the Constructive $\mu$-Calculus

Formalization of the syntactic preliminaries of the constructive modal $\mu$-calculus over
arbitrary proposition-symbol carriers `P : Type u` and variable-symbol carriers `V : Type v`.

## Main declarations

- `FixOp`, `FixOp.dual`, `ModOp`: fixed-point operators ($\mu, \nu$) and modal operators
  ($\Box, \Diamond$).
- `Formula`, `Formula.fixOp`, `Formula.modOp`, `Formula.biimp`, `Formula.size`: constructive
  $\mu$-calculus formulas, operator wrappers, syntactic bi-implication, and structural size.
- `Formula.IsModal`, `Formula.IsPosModal`, `Formula.IsPosModalOnly`: modal formulas without
  fixed-point operators and negation- and implication-free fragments.
- `OccursPos`, `OccursNeg`, `OccursPos.of_not_free`: mutual syntactic polarity classification and
  non-free variable invariance.
- `Formula.IsWf`, `Formula.freeVars`, `Formula.boundVars`, `Formula.IsClosed`,
  `Formula.subformulas`, `Formula.IsGuardedIn`, `Formula.IsGuarded`: well-formedness, free and
  bound variables, closedness, subformula closures, and syntactic guardedness.
- `Formula.bindersList`, `Formula.UniqueBinders`, `Formula.varOccCount`,
  `Formula.HasSingleBoundOcc`, `Formula.IsWellNamed`: binder-uniqueness, literal single-bound
  occurrence, and well-namedness.
- `Formula.freeOccCount`, `Formula.SingleVarOcc`, `Formula.VarPosNonNegCtx`,
  `Formula.DiaPathPos`, `Formula.modCountToVar`, `Formula.NoFreeInNegImpFix`,
  `Formula.ModBudgetPos`, `Formula.OneModPathPos`: path and occurrence predicates used in
  positive-polarity and modal-depth collapse conditions.
- `Formula.subst`, `Formula.mapProp`: capture-avoiding substitution for shadowed binders and
  functorial proposition-symbol renaming.

## Source correspondence

- `mu-game-semantics.tex` (`\label{sec::preliminaries}`,
  L146–187):
  - Constructive $\mu$-formulas grammar, modal formulas, and fixed-point positivity side condition
    (L150–157): `Formula`, `Formula.IsModal`, `Formula.IsWf`.
  - Polarity classification (`\begin{definition}`, L158–169): `OccursPos`, `OccursNeg`.
  - Subformulas, operators $\eta, \triangle$, bound/free variables, closedness, guardedness,
    well-boundedness, and well-namedness (L175–187): `Formula.subformulas`, `FixOp`, `ModOp`,
    `Formula.boundVars`, `Formula.freeVars`, `Formula.IsClosed`, `Formula.IsGuardedIn`,
    `Formula.IsGuarded`, `Formula.HasSingleBoundOcc`, `Formula.UniqueBinders`,
    `Formula.IsWellNamed`.
- `mu-game-semantics.tex`
  (`\label{lem::intuitionistic-eta_x-varphi_equiv_varphi2}`, L812–819, and
  `\label{lem::provable_collapse}`, L974–977): `Formula.subst`, `Formula.SingleVarOcc`,
  `Formula.VarPosNonNegCtx`, `Formula.DiaPathPos`, `Formula.OneModPathPos`.

## Formalization Notes

- Definition of polarity (L158–169) omits explicit clauses for $\top$ (included in the grammar on
  L153) and for $\eta Y.\varphi$ when $Y \neq X$; `OccursPos` and `OccursNeg` include both clauses
  consistently with the monotonicity argument and bound-variable inertness.
- Well-boundedness (L183) combines unique binder names with a single-occurrence condition on
  bound variables; `Formula.UniqueBinders` isolates the binder-uniqueness invariant needed for
  subformula regeneration and well-namedness, while `Formula.HasSingleBoundOcc` captures the
  literal single-occurrence clause and implies `Formula.UniqueBinders`.
-/

@[expose] public section

namespace Papers.arxiv_2308_16697

universe u v w

/-! ### Fixed-Point and Modal Operators -/

/-- Fixed-point operator tag: least (`mu`) or greatest (`nu`). -/
inductive FixOp : Type
  /-- Least fixed-point operator $\mu$. -/ | mu : FixOp
  /-- Greatest fixed-point operator $\nu$. -/ | nu : FixOp
  deriving DecidableEq, Repr

namespace FixOp

/-- Dual fixed-point operator, swapping $\mu$ and $\nu$. -/
@[grind =] def dual : FixOp → FixOp | .mu => .nu | .nu => .mu
@[simp, grind =] lemma dual_mu : dual .mu = .nu := rfl
@[simp, grind =] lemma dual_nu : dual .nu = .mu := rfl

/-- Fixed-point operator dualization is involutive. -/
@[simp, grind =] lemma dual_dual (op : FixOp) : op.dual.dual = op := by cases op <;> rfl

/-- Fixed-point operator dualization is injective. -/
lemma dual_injective : Function.Injective dual := fun a b h ↦ by
  cases a <;> cases b <;> cases h <;> rfl

/-- `FixOp` is inhabited by `.mu`. -/
instance instInhabited : Inhabited FixOp := ⟨.mu⟩
/-- `FixOp` is nontrivial (`.mu ≠ .nu`). -/
instance instNontrivial : Nontrivial FixOp := ⟨⟨.mu, .nu, by rintro ⟨⟩⟩⟩

end FixOp

/-- Modal operator tag: necessity (`box`) or possibility (`dia`). -/
inductive ModOp : Type
  /-- Necessity modality $\Box$. -/ | box : ModOp
  /-- Possibility modality $\Diamond$. -/ | dia : ModOp
  deriving DecidableEq, Repr

namespace ModOp
/-- `ModOp` is inhabited by `.box`. -/
instance instInhabited : Inhabited ModOp := ⟨.box⟩
/-- `ModOp` is nontrivial (`.box ≠ .dia`). -/
instance instNontrivial : Nontrivial ModOp := ⟨⟨.box, .dia, by rintro ⟨⟩⟩⟩
end ModOp

/-! ### Constructive $\mu$-Calculus Formula Syntax -/

/-- Constructive modal $\mu$-calculus formulas over proposition symbols `P` and variables `V`. -/
inductive Formula (P : Type u) (V : Type v) : Type (max u v)
  /-- Atomic proposition symbol $P$. -/ | prop (p : P) : Formula P V
  /-- Propositional / fixed-point variable symbol $X$. -/ | var (x : V) : Formula P V
  /-- Falsum $\bot$. -/ | bot : Formula P V
  /-- Verum $\top$. -/ | top : Formula P V
  /-- Intuitionistic negation $\neg \varphi$. -/ | neg (φ : Formula P V) : Formula P V
  /-- Conjunction $\varphi \land \psi$. -/ | and (φ ψ : Formula P V) : Formula P V
  /-- Disjunction $\varphi \lor \psi$. -/ | or (φ ψ : Formula P V) : Formula P V
  /-- Intuitionistic implication $\varphi \to \psi$. -/ | imp (φ ψ : Formula P V) : Formula P V
  /-- Necessity modality $\Box \varphi$. -/ | box (φ : Formula P V) : Formula P V
  /-- Possibility modality $\Diamond \varphi$. -/ | dia (φ : Formula P V) : Formula P V
  /-- Least fixed-point formula $\mu X.\varphi$. -/ | mu (x : V) (φ : Formula P V) : Formula P V
  /-- Greatest fixed-point formula $\nu X.\varphi$. -/ | nu (x : V) (φ : Formula P V) : Formula P V
  deriving DecidableEq, Repr

namespace Formula

variable {P : Type u} {V : Type v} {Q : Type w}

/-- `Formula P V` is inhabited by falsum `.bot`. -/
instance instInhabited : Inhabited (Formula P V) := ⟨.bot⟩
/-- `Formula P V` is nontrivial (`.bot ≠ .top`). -/
instance instNontrivial : Nontrivial (Formula P V) := ⟨⟨.bot, .top, by rintro ⟨⟩⟩⟩

/-- Form a fixed-point formula $\eta X.\varphi$ from `op : FixOp`. -/
@[grind =]
def fixOp : FixOp → V → Formula P V → Formula P V | .mu, x, φ => .mu x φ | .nu, x, φ => .nu x φ
@[simp, grind =] lemma fixOp_mu (x : V) (φ : Formula P V) : fixOp .mu x φ = .mu x φ := rfl
@[simp, grind =] lemma fixOp_nu (x : V) (φ : Formula P V) : fixOp .nu x φ = .nu x φ := rfl

/-- `fixOp` is injective in all three arguments. -/
@[simp, grind =]
lemma fixOp_inj {op₁ op₂ : FixOp} {x₁ x₂ : V} {φ₁ φ₂ : Formula P V} :
    fixOp op₁ x₁ φ₁ = fixOp op₂ x₂ φ₂ ↔ op₁ = op₂ ∧ x₁ = x₂ ∧ φ₁ = φ₂ := by
  cases op₁ <;> cases op₂ <;> simp

/-- Form a modal formula $\triangle \varphi$ from `op : ModOp`. -/
@[grind =] def modOp : ModOp → Formula P V → Formula P V | .box, φ => .box φ | .dia, φ => .dia φ
@[simp, grind =] lemma modOp_box (φ : Formula P V) : modOp .box φ = .box φ := rfl
@[simp, grind =] lemma modOp_dia (φ : Formula P V) : modOp .dia φ = .dia φ := rfl

/-- `modOp` is injective in both arguments. -/
@[simp, grind =]
lemma modOp_inj {op₁ op₂ : ModOp} {φ₁ φ₂ : Formula P V} :
    modOp op₁ φ₁ = modOp op₂ φ₂ ↔ op₁ = op₂ ∧ φ₁ = φ₂ := by
  cases op₁ <;> cases op₂ <;> simp

/-- Syntactic bi-implication $(\varphi \to \psi) \land (\psi \to \varphi)$. -/
def biimp (φ ψ : Formula P V) : Formula P V := (φ.imp ψ).and (ψ.imp φ)

/-- Definitional unfolding of `Formula.biimp`. -/
@[grind =] lemma biimp_def (φ ψ : Formula P V) : φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Structural AST size of a formula (strictly positive on every formula). -/
@[simp, grind =]
def size : Formula P V → ℕ
  | .prop _ | .var _ | .bot | .top => 1
  | .neg φ | .box φ | .dia φ | .mu _ φ | .nu _ φ => φ.size + 1
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.size + ψ.size + 1

@[simp, grind =] lemma size_fixOp (op : FixOp) (x : V) (φ : Formula P V) :
    (fixOp op x φ).size = φ.size + 1 := by cases op <;> simp
@[simp, grind =] lemma size_modOp (op : ModOp) (φ : Formula P V) :
    (modOp op φ).size = φ.size + 1 := by cases op <;> simp
/-- Every formula has strictly positive structural size. -/
lemma size_pos (φ : Formula P V) : 0 < φ.size := by cases φ <;> simp

/-! ### Modal and Positive Fragments -/

/-- A formula is modal iff it contains no fixed-point operators `mu` or `nu`. -/
@[simp, grind =]
def IsModal : Formula P V → Prop
  | .prop _ | .var _ | .bot | .top => True
  | .neg φ | .box φ | .dia φ => φ.IsModal
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsModal ∧ ψ.IsModal
  | .mu _ _ | .nu _ _ => False

@[simp] lemma not_isModal_fixOp (op : FixOp) (x : V) (φ : Formula P V) :
    ¬ (fixOp op x φ).IsModal := by cases op <;> simp
@[simp, grind =] lemma isModal_modOp (op : ModOp) (φ : Formula P V) :
    (modOp op φ).IsModal ↔ φ.IsModal := by cases op <;> simp
@[simp, grind =] lemma isModal_biimp (φ ψ : Formula P V) :
    (φ.biimp ψ).IsModal ↔ φ.IsModal ∧ ψ.IsModal := by simp only [biimp, IsModal]; tauto

/-- A formula is positive-syntax (`IsPosModal`) iff it contains no `neg` or `imp`. -/
@[simp, grind =]
def IsPosModal : Formula P V → Prop
  | .prop _ | .var _ | .bot | .top => True
  | .neg _ | .imp _ _ => False
  | .box φ | .dia φ | .mu _ φ | .nu _ φ => φ.IsPosModal
  | .and φ ψ | .or φ ψ => φ.IsPosModal ∧ ψ.IsPosModal

@[simp, grind =] lemma isPosModal_fixOp (op : FixOp) (x : V) (φ : Formula P V) :
    (fixOp op x φ).IsPosModal ↔ φ.IsPosModal := by cases op <;> simp
@[simp, grind =] lemma isPosModal_modOp (op : ModOp) (φ : Formula P V) :
    (modOp op φ).IsPosModal ↔ φ.IsPosModal := by cases op <;> simp

/-- A formula is strictly positive modal (`IsPosModalOnly`) iff it is both `IsModal` and
`IsPosModal` (free of `mu`, `nu`, `neg`, and `imp`). -/
def IsPosModalOnly (φ : Formula P V) : Prop := φ.IsModal ∧ φ.IsPosModal

/-- Unfolding of `Formula.IsPosModalOnly`. -/
@[simp, grind =] lemma isPosModalOnly_iff (φ : Formula P V) :
    φ.IsPosModalOnly ↔ φ.IsModal ∧ φ.IsPosModal := Iff.rfl

end Formula

/-! ### Syntactic Polarity (`OccursPos`, `OccursNeg`) -/

mutual
  /-- Syntactic positivity: every free occurrence of `x` in `φ` is in a positive position. -/
  def OccursPos {P : Type u} {V : Type v} [DecidableEq V] (x : V) : Formula P V → Prop
    | .prop _ | .bot | .top | .var _ => True
    | .neg φ => OccursNeg x φ
    | .and φ ψ | .or φ ψ => OccursPos x φ ∧ OccursPos x ψ
    | .imp φ ψ => OccursNeg x φ ∧ OccursPos x ψ
    | .box φ | .dia φ => OccursPos x φ
    | .mu y φ | .nu y φ => if y = x then True else OccursPos x φ

  /-- Syntactic negativity: every free occurrence of `x` in `φ` is in a negative position. -/
  def OccursNeg {P : Type u} {V : Type v} [DecidableEq V] (x : V) : Formula P V → Prop
    | .prop _ | .bot | .top => True
    | .var y => y ≠ x
    | .neg φ => OccursPos x φ
    | .and φ ψ | .or φ ψ => OccursNeg x φ ∧ OccursNeg x ψ
    | .imp φ ψ => OccursPos x φ ∧ OccursNeg x ψ
    | .box φ | .dia φ => OccursNeg x φ
    | .mu y φ | .nu y φ => if y = x then True else OccursNeg x φ
end

section PolarityLemmas

variable {P : Type u} {V : Type v} [DecidableEq V]

@[simp] lemma occursPos_prop (x : V) (p : P) : OccursPos x (.prop p : Formula P V) := by
  simp [OccursPos]
@[simp] lemma occursNeg_prop (x : V) (p : P) : OccursNeg x (.prop p : Formula P V) := by
  simp [OccursNeg]
@[simp] lemma occursPos_bot (x : V) : OccursPos x (.bot : Formula P V) := by simp [OccursPos]
@[simp] lemma occursNeg_bot (x : V) : OccursNeg x (.bot : Formula P V) := by simp [OccursNeg]
@[simp] lemma occursPos_top (x : V) : OccursPos x (.top : Formula P V) := by simp [OccursPos]
@[simp] lemma occursNeg_top (x : V) : OccursNeg x (.top : Formula P V) := by simp [OccursNeg]
@[simp] lemma occursPos_var (x y : V) : OccursPos x (.var y : Formula P V) := by
  simp [OccursPos]
@[simp, grind =] lemma occursNeg_var (x y : V) : OccursNeg x (.var y : Formula P V) ↔ y ≠ x := by
  simp [OccursNeg]
@[simp, grind =] lemma occursPos_neg (x : V) (φ : Formula P V) :
    OccursPos x φ.neg ↔ OccursNeg x φ := by simp [OccursPos]
@[simp, grind =] lemma occursNeg_neg (x : V) (φ : Formula P V) :
    OccursNeg x φ.neg ↔ OccursPos x φ := by simp [OccursNeg]
@[simp, grind =] lemma occursPos_and (x : V) (φ ψ : Formula P V) :
    OccursPos x (φ.and ψ) ↔ OccursPos x φ ∧ OccursPos x ψ := by simp [OccursPos]
@[simp, grind =] lemma occursNeg_and (x : V) (φ ψ : Formula P V) :
    OccursNeg x (φ.and ψ) ↔ OccursNeg x φ ∧ OccursNeg x ψ := by simp [OccursNeg]
@[simp, grind =] lemma occursPos_or (x : V) (φ ψ : Formula P V) :
    OccursPos x (φ.or ψ) ↔ OccursPos x φ ∧ OccursPos x ψ := by simp [OccursPos]
@[simp, grind =] lemma occursNeg_or (x : V) (φ ψ : Formula P V) :
    OccursNeg x (φ.or ψ) ↔ OccursNeg x φ ∧ OccursNeg x ψ := by simp [OccursNeg]
@[simp, grind =] lemma occursPos_imp (x : V) (φ ψ : Formula P V) :
    OccursPos x (φ.imp ψ) ↔ OccursNeg x φ ∧ OccursPos x ψ := by simp [OccursPos]
@[simp, grind =] lemma occursNeg_imp (x : V) (φ ψ : Formula P V) :
    OccursNeg x (φ.imp ψ) ↔ OccursPos x φ ∧ OccursNeg x ψ := by simp [OccursNeg]
@[simp, grind =] lemma occursPos_box (x : V) (φ : Formula P V) :
    OccursPos x φ.box ↔ OccursPos x φ := by simp [OccursPos]
@[simp, grind =] lemma occursNeg_box (x : V) (φ : Formula P V) :
    OccursNeg x φ.box ↔ OccursNeg x φ := by simp [OccursNeg]
@[simp, grind =] lemma occursPos_dia (x : V) (φ : Formula P V) :
    OccursPos x φ.dia ↔ OccursPos x φ := by simp [OccursPos]
@[simp, grind =] lemma occursNeg_dia (x : V) (φ : Formula P V) :
    OccursNeg x φ.dia ↔ OccursNeg x φ := by simp [OccursNeg]
@[simp, grind =] lemma occursPos_mu (x y : V) (φ : Formula P V) :
    OccursPos x (.mu y φ) ↔ y = x ∨ OccursPos x φ := by
  simp only [OccursPos]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma occursNeg_mu (x y : V) (φ : Formula P V) :
    OccursNeg x (.mu y φ) ↔ y = x ∨ OccursNeg x φ := by
  simp only [OccursNeg]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma occursPos_nu (x y : V) (φ : Formula P V) :
    OccursPos x (.nu y φ) ↔ y = x ∨ OccursPos x φ := by
  simp only [OccursPos]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma occursNeg_nu (x y : V) (φ : Formula P V) :
    OccursNeg x (.nu y φ) ↔ y = x ∨ OccursNeg x φ := by
  simp only [OccursNeg]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma occursPos_fixOp (x : V) (op : FixOp) (y : V) (φ : Formula P V) :
    OccursPos x (Formula.fixOp op y φ) ↔ y = x ∨ OccursPos x φ := by cases op <;> simp
@[simp, grind =] lemma occursNeg_fixOp (x : V) (op : FixOp) (y : V) (φ : Formula P V) :
    OccursNeg x (Formula.fixOp op y φ) ↔ y = x ∨ OccursNeg x φ := by cases op <;> simp
@[simp, grind =] lemma occursPos_modOp (x : V) (op : ModOp) (φ : Formula P V) :
    OccursPos x (Formula.modOp op φ) ↔ OccursPos x φ := by cases op <;> simp
@[simp, grind =] lemma occursNeg_modOp (x : V) (op : ModOp) (φ : Formula P V) :
    OccursNeg x (Formula.modOp op φ) ↔ OccursNeg x φ := by cases op <;> simp
@[simp, grind =] lemma occursPos_biimp (x : V) (φ ψ : Formula P V) :
    OccursPos x (φ.biimp ψ) ↔
      (OccursNeg x φ ∧ OccursPos x ψ) ∧ (OccursNeg x ψ ∧ OccursPos x φ) := by simp [Formula.biimp]
@[simp, grind =] lemma occursNeg_biimp (x : V) (φ ψ : Formula P V) :
    OccursNeg x (φ.biimp ψ) ↔
      (OccursPos x φ ∧ OccursNeg x ψ) ∧ (OccursPos x ψ ∧ OccursNeg x φ) := by simp [Formula.biimp]

end PolarityLemmas

/-! ### Well-Formedness, Variables, Subformulas, and Guardedness -/

namespace Formula

variable {P : Type u} {V : Type v} {Q : Type w}

/-- Well-formedness: every fixed-point subformula $\eta X.\psi$ has `OccursPos X ψ`. -/
@[simp, grind =]
def IsWf [DecidableEq V] : Formula P V → Prop
  | .prop _ | .var _ | .bot | .top => True
  | .neg φ | .box φ | .dia φ => φ.IsWf
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsWf ∧ ψ.IsWf
  | .mu x φ | .nu x φ => OccursPos x φ ∧ φ.IsWf

section IsWfLemmas
variable [DecidableEq V]
@[simp, grind =] lemma isWf_fixOp (op : FixOp) (x : V) (φ : Formula P V) :
    (fixOp op x φ).IsWf ↔ OccursPos x φ ∧ φ.IsWf := by cases op <;> simp
@[simp, grind =] lemma isWf_modOp (op : ModOp) (φ : Formula P V) :
    (modOp op φ).IsWf ↔ φ.IsWf := by cases op <;> simp
@[simp, grind =] lemma isWf_biimp (φ ψ : Formula P V) :
    (φ.biimp ψ).IsWf ↔ φ.IsWf ∧ ψ.IsWf := by simp only [biimp, IsWf]; tauto
/-- Every modal formula (having no fixed-point operators) is well-formed. -/
lemma IsModal.isWf {φ : Formula P V} (h : φ.IsModal) : φ.IsWf := by induction φ <;> simp_all
end IsWfLemmas

/-- Finite set of free variables occurring in a formula. -/
@[simp, grind =]
def freeVars [DecidableEq V] : Formula P V → Finset V
  | .prop _ | .bot | .top => ∅
  | .var x => {x}
  | .neg φ | .box φ | .dia φ => φ.freeVars
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .mu x φ | .nu x φ => φ.freeVars.erase x

section FreeVarsLemmas
variable [DecidableEq V]
@[simp, grind =] lemma freeVars_fixOp (op : FixOp) (x : V) (φ : Formula P V) :
    (fixOp op x φ).freeVars = φ.freeVars.erase x := by cases op <;> simp
@[simp, grind =] lemma freeVars_modOp (op : ModOp) (φ : Formula P V) :
    (modOp op φ).freeVars = φ.freeVars := by cases op <;> simp
@[simp, grind =] lemma freeVars_biimp (φ ψ : Formula P V) :
    (φ.biimp ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by simp [biimp, Finset.union_comm]
end FreeVarsLemmas

/-- Finite set of variable names bound by fixed-point operators in a formula. -/
@[simp, grind =]
def boundVars [DecidableEq V] : Formula P V → Finset V
  | .prop _ | .var _ | .bot | .top => ∅
  | .neg φ | .box φ | .dia φ => φ.boundVars
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.boundVars ∪ ψ.boundVars
  | .mu x φ | .nu x φ => insert x φ.boundVars

section BoundVarsLemmas
variable [DecidableEq V]
@[simp, grind =] lemma boundVars_fixOp (op : FixOp) (x : V) (φ : Formula P V) :
    (fixOp op x φ).boundVars = insert x φ.boundVars := by cases op <;> simp
@[simp, grind =] lemma boundVars_modOp (op : ModOp) (φ : Formula P V) :
    (modOp op φ).boundVars = φ.boundVars := by cases op <;> simp
@[simp, grind =] lemma boundVars_biimp (φ ψ : Formula P V) :
    (φ.biimp ψ).boundVars = φ.boundVars ∪ ψ.boundVars := by simp [biimp, Finset.union_comm]
/-- A modal formula has no bound variables. -/
lemma IsModal.boundVars_eq_empty {φ : Formula P V} (h : φ.IsModal) : φ.boundVars = ∅ := by
  induction φ <;> simp_all
end BoundVarsLemmas

/-- A formula is closed iff it has no free variables. -/
def IsClosed [DecidableEq V] (φ : Formula P V) : Prop := φ.freeVars = ∅

/-- Characterization of closedness in terms of `freeVars`. -/
@[simp, grind =]
lemma isClosed_iff [DecidableEq V] (φ : Formula P V) : φ.IsClosed ↔ φ.freeVars = ∅ := Iff.rfl

/-- Characterization of closedness by universal non-membership in `freeVars`. -/
lemma isClosed_iff_forall_not_mem [DecidableEq V] (φ : Formula P V) :
    φ.IsClosed ↔ ∀ x : V, x ∉ φ.freeVars := by
  simp [IsClosed, Finset.eq_empty_iff_forall_notMem]

/-- Finite set of syntactic subformulas of a formula. -/
@[simp, grind =]
def subformulas [DecidableEq P] [DecidableEq V] : Formula P V → Finset (Formula P V)
  | φ@(.prop _) | φ@(.var _) | φ@.bot | φ@.top => {φ}
  | φ@(.neg ψ) | φ@(.box ψ) | φ@(.dia ψ) | φ@(.mu _ ψ) | φ@(.nu _ ψ) =>
      insert φ ψ.subformulas
  | φ@(.and ψ θ) | φ@(.or ψ θ) | φ@(.imp ψ θ) =>
      insert φ (ψ.subformulas ∪ θ.subformulas)

section SubformulasLemmas

variable [DecidableEq P] [DecidableEq V]

@[simp, grind =] lemma subformulas_fixOp (op : FixOp) (x : V) (φ : Formula P V) :
    (fixOp op x φ).subformulas = insert (fixOp op x φ) φ.subformulas := by cases op <;> simp
@[simp, grind =] lemma subformulas_modOp (op : ModOp) (φ : Formula P V) :
    (modOp op φ).subformulas = insert (modOp op φ) φ.subformulas := by cases op <;> simp
/-- Every formula belongs to its own subformula set. -/
@[simp] lemma self_mem_subformulas (φ : Formula P V) : φ ∈ φ.subformulas := by cases φ <;> simp

private lemma mem_subformulas_ind {R : Formula P V → Prop}
    (hstep : ∀ ψ, R ψ → match ψ with
      | .neg α | .box α | .dia α | .mu _ α | .nu _ α => R α
      | .and α β | .or α β | .imp α β => R α ∧ R β
      | _ => True)
    {φ ψ : Formula P V} (hR : R φ) (hmem : ψ ∈ φ.subformulas) : R ψ := by
  induction φ with
  | prop _ | var _ | bot | top =>
      simp only [subformulas, Finset.mem_singleton] at hmem; subst hmem; exact hR
  | neg _ ih | box _ ih | dia _ ih | mu _ _ ih | nu _ _ ih =>
      simp only [subformulas, Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem; exacts [hR, ih (hstep _ hR) hmem]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [subformulas, Finset.mem_insert, Finset.mem_union] at hmem
      have ⟨h₁, h₂⟩ := hstep _ hR
      rcases hmem with rfl | h₁' | h₂'; exacts [hR, ih₁ h₁ h₁', ih₂ h₂ h₂']

/-- Every subformula has structural size at most that of the ambient formula. -/
lemma size_le_of_mem_subformulas {φ ψ : Formula P V} (h : ψ ∈ φ.subformulas) :
    ψ.size ≤ φ.size := by
  refine mem_subformulas_ind (R := fun ξ ↦ ξ.size ≤ φ.size) (fun ξ hξ ↦ ?_) le_rfl h
  cases ξ with
  | prop _ | var _ | bot | top => trivial
  | neg _ | box _ | dia _ | mu _ _ | nu _ _ => simp only [size] at hξ; omega
  | and _ _ | or _ _ | imp _ _ => simp only [size] at hξ; exact ⟨by omega, by omega⟩

/-- Any proper subformula has strictly smaller structural size. -/
lemma size_lt_of_mem_subformulas_ne {φ ψ : Formula P V}
    (h : ψ ∈ φ.subformulas) (hne : ψ ≠ φ) : ψ.size < φ.size := by
  cases φ with
  | prop _ | var _ | bot | top =>
      simp only [subformulas, Finset.mem_singleton] at h; exact absurd h hne
  | neg φ | box φ | dia φ | mu _ φ | nu _ φ =>
      simp only [subformulas, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact absurd rfl hne
      · have := size_le_of_mem_subformulas h; simp only [size]; omega
  | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
      simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h₁ | h₂
      · exact absurd rfl hne
      · have := size_le_of_mem_subformulas h₁; simp only [size]; omega
      · have := size_le_of_mem_subformulas h₂; simp only [size]; omega

/-- Subformula inclusion is transitive (`subformulas` is downward closed). -/
lemma subformulas_subset_of_mem {φ ψ : Formula P V} (h : ψ ∈ φ.subformulas) :
    ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | prop _ | var _ | bot | top =>
      simp only [subformulas, Finset.mem_singleton] at h; subst h; exact Finset.Subset.refl _
  | neg _ ih | box _ ih | dia _ ih | mu _ _ ih | nu _ _ ih =>
      simp only [subformulas, Finset.mem_insert] at h
      rcases h with rfl | h; exacts [Finset.Subset.refl _, Finset.Subset.trans (ih h) (by simp)]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h₁ | h₂
      · exact Finset.Subset.refl _
      · exact Finset.Subset.trans (ih₁ h₁)
          (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))
      · exact Finset.Subset.trans (ih₂ h₂)
          (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))

/-- Subformula membership is transitive. -/
lemma mem_subformulas_trans {φ ψ χ : Formula P V}
    (h₁ : χ ∈ ψ.subformulas) (h₂ : ψ ∈ φ.subformulas) : χ ∈ φ.subformulas :=
  subformulas_subset_of_mem h₂ h₁

/-- Mutual subformula membership implies syntactic equality. -/
lemma eq_of_mem_subformulas_of_mem_subformulas {φ ψ : Formula P V}
    (h₁ : ψ ∈ φ.subformulas) (h₂ : φ ∈ ψ.subformulas) : ψ = φ := by
  by_contra hne
  have hs₁ := size_lt_of_mem_subformulas_ne h₁ hne
  have hs₂ := size_le_of_mem_subformulas h₂; omega

/-- Every bound variable of a subformula is bound in the ambient formula. -/
lemma boundVars_subset_of_mem_subformulas {φ ψ : Formula P V} (h : ψ ∈ φ.subformulas) :
    ψ.boundVars ⊆ φ.boundVars := by
  refine mem_subformulas_ind (R := fun ξ ↦ ξ.boundVars ⊆ φ.boundVars) (fun ξ hξ ↦ ?_)
    (Finset.Subset.refl _) h
  cases ξ with
  | prop _ | var _ | bot | top => trivial
  | neg _ | box _ | dia _ => exact hξ
  | mu _ _ | nu _ _ => exact Finset.Subset.trans (Finset.subset_insert _ _) hξ
  | and _ _ | or _ _ | imp _ _ =>
      exact ⟨Finset.Subset.trans Finset.subset_union_left hξ,
        Finset.Subset.trans Finset.subset_union_right hξ⟩

/-- Every free variable of a subformula is either free or bound in the ambient formula. -/
lemma freeVars_subset_of_mem_subformulas {φ ψ : Formula P V} (h : ψ ∈ φ.subformulas) :
    ψ.freeVars ⊆ φ.freeVars ∪ φ.boundVars := by
  induction φ with
  | prop _ | var _ | bot | top =>
      simp only [subformulas, Finset.mem_singleton] at h; subst h; exact Finset.subset_union_left
  | neg _ ih | box _ ih | dia _ ih =>
      simp only [subformulas, Finset.mem_insert] at h
      rcases h with rfl | h; exacts [Finset.subset_union_left, ih h]
  | mu x _ ih | nu x _ ih =>
      simp only [subformulas, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact Finset.subset_union_left
      · intro z hz; have hz' := ih h hz
        simp only [Finset.mem_union, freeVars, boundVars, Finset.mem_erase, Finset.mem_insert]
          at hz' ⊢
        by_cases hzx : z = x
        · exact Or.inr (Or.inl hzx)
        · rcases hz' with hf | hb; exacts [Or.inl ⟨hzx, hf⟩, Or.inr (Or.inr hb)]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h₁ | h₂
      · exact Finset.subset_union_left
      · intro z hz; have := ih₁ h₁ hz; simp only [Finset.mem_union, freeVars, boundVars] at *; tauto
      · intro z hz; have := ih₂ h₂ hz; simp only [Finset.mem_union, freeVars, boundVars] at *; tauto

/-- Every subformula of a well-formed formula is well-formed. -/
lemma IsWf.subformula {φ ψ : Formula P V} (hwf : φ.IsWf) (h : ψ ∈ φ.subformulas) : ψ.IsWf :=
  mem_subformulas_ind (fun ξ hξ ↦ by cases ξ <;> simp_all) hwf h

/-- Every subformula of a modal formula is modal. -/
lemma IsModal.subformula {φ ψ : Formula P V} (hm : φ.IsModal) (h : ψ ∈ φ.subformulas) :
    ψ.IsModal :=
  mem_subformulas_ind (fun ξ hξ ↦ by cases ξ <;> simp_all) hm h

end SubformulasLemmas

private lemma not_free_ind [DecidableEq V] {x : V} {Q : Formula P V → Prop}
    (hatom : (∀ p, Q (.prop p)) ∧ Q .bot ∧ Q .top ∧ ∀ y, y ≠ x → Q (.var y))
    (hun : ∀ φ, x ∉ φ.freeVars → Q φ → Q φ.neg ∧ Q φ.box ∧ Q φ.dia)
    (hbin : ∀ φ ψ, x ∉ φ.freeVars → x ∉ ψ.freeVars → Q φ → Q ψ →
      Q (φ.and ψ) ∧ Q (φ.or ψ) ∧ Q (φ.imp ψ))
    (hfix : ∀ y φ, (y = x ∨ x ∉ φ.freeVars) → (y ≠ x → Q φ) → Q (.mu y φ) ∧ Q (.nu y φ))
    {φ : Formula P V} (h : x ∉ φ.freeVars) : Q φ := by
  induction φ with
  | prop _ => exact hatom.1 _
  | bot => exact hatom.2.1
  | top => exact hatom.2.2.1
  | var y => simp only [freeVars, Finset.mem_singleton] at h; exact hatom.2.2.2 y (Ne.symm h)
  | neg _ ih => simp only [freeVars] at h; exact (hun _ h (ih h)).1
  | box _ ih => simp only [freeVars] at h; exact (hun _ h (ih h)).2.1
  | dia _ ih => simp only [freeVars] at h; exact (hun _ h (ih h)).2.2
  | and _ _ ih₁ ih₂ =>
      simp only [freeVars, Finset.mem_union, not_or] at h
      exact (hbin _ _ h.1 h.2 (ih₁ h.1) (ih₂ h.2)).1
  | or _ _ ih₁ ih₂ =>
      simp only [freeVars, Finset.mem_union, not_or] at h
      exact (hbin _ _ h.1 h.2 (ih₁ h.1) (ih₂ h.2)).2.1
  | imp _ _ ih₁ ih₂ =>
      simp only [freeVars, Finset.mem_union, not_or] at h
      exact (hbin _ _ h.1 h.2 (ih₁ h.1) (ih₂ h.2)).2.2
  | mu y _ ih =>
      simp only [freeVars, Finset.mem_erase, not_and] at h
      exact (hfix y _ (by by_cases hy : y = x; exacts [Or.inl hy, Or.inr (h (Ne.symm hy))])
        (fun hy ↦ ih (h (Ne.symm hy)))).1
  | nu y _ ih =>
      simp only [freeVars, Finset.mem_erase, not_and] at h
      exact (hfix y _ (by by_cases hy : y = x; exacts [Or.inl hy, Or.inr (h (Ne.symm hy))])
        (fun hy ↦ ih (h (Ne.symm hy)))).2

end Formula

/-- Any variable not occurring free in `φ` is both positive and negative in `φ`. -/
theorem OccursPos.of_not_free {P : Type u} {V : Type v} [DecidableEq V]
    {x : V} {φ : Formula P V} (h : x ∉ φ.freeVars) :
    OccursPos x φ ∧ OccursNeg x φ :=
  Formula.not_free_ind (x := x) (Q := fun ψ ↦ OccursPos x ψ ∧ OccursNeg x ψ)
    ⟨fun _ ↦ by simp, by simp, by simp, fun y hy ↦ by simp [hy]⟩
    (fun _ _ ih ↦ ⟨⟨ih.2, ih.1⟩, ih, ih⟩)
    (fun _ _ _ _ ih₁ ih₂ ↦ ⟨⟨⟨ih₁.1, ih₂.1⟩, ⟨ih₁.2, ih₂.2⟩⟩,
      ⟨⟨ih₁.1, ih₂.1⟩, ⟨ih₁.2, ih₂.2⟩⟩, ⟨⟨ih₁.2, ih₂.1⟩, ⟨ih₁.1, ih₂.2⟩⟩⟩)
    (fun y _ _ ih ↦ by by_cases heq : y = x <;> simp_all) h

namespace Formula
variable {P : Type u} {V : Type v} {Q : Type w}

/-- A variable `x` is guarded in `φ` iff every free occurrence of `x` in `φ` is under `box` or
`dia`. -/
def IsGuardedIn [DecidableEq V] (x : V) : Formula P V → Prop
  | .prop _ | .bot | .top | .box _ | .dia _ => True
  | .var y => y ≠ x
  | .neg φ => φ.IsGuardedIn x
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsGuardedIn x ∧ ψ.IsGuardedIn x
  | .mu y φ | .nu y φ => if y = x then True else φ.IsGuardedIn x

section IsGuardedInLemmas
variable [DecidableEq V]
@[simp] lemma isGuardedIn_prop (x : V) (p : P) : (prop p : Formula P V).IsGuardedIn x := trivial
@[simp] lemma isGuardedIn_bot (x : V) : (bot : Formula P V).IsGuardedIn x := trivial
@[simp] lemma isGuardedIn_top (x : V) : (top : Formula P V).IsGuardedIn x := trivial
@[simp, grind =] lemma isGuardedIn_var (x y : V) :
    (var y : Formula P V).IsGuardedIn x ↔ y ≠ x := Iff.rfl
@[simp, grind =] lemma isGuardedIn_neg (x : V) (φ : Formula P V) :
    φ.neg.IsGuardedIn x ↔ φ.IsGuardedIn x := Iff.rfl
@[simp, grind =] lemma isGuardedIn_and (x : V) (φ ψ : Formula P V) :
    (φ.and ψ).IsGuardedIn x ↔ φ.IsGuardedIn x ∧ ψ.IsGuardedIn x := Iff.rfl
@[simp, grind =] lemma isGuardedIn_or (x : V) (φ ψ : Formula P V) :
    (φ.or ψ).IsGuardedIn x ↔ φ.IsGuardedIn x ∧ ψ.IsGuardedIn x := Iff.rfl
@[simp, grind =] lemma isGuardedIn_imp (x : V) (φ ψ : Formula P V) :
    (φ.imp ψ).IsGuardedIn x ↔ φ.IsGuardedIn x ∧ ψ.IsGuardedIn x := Iff.rfl
@[simp] lemma isGuardedIn_box (x : V) (φ : Formula P V) : φ.box.IsGuardedIn x := trivial
@[simp] lemma isGuardedIn_dia (x : V) (φ : Formula P V) : φ.dia.IsGuardedIn x := trivial
@[simp, grind =] lemma isGuardedIn_mu (x y : V) (φ : Formula P V) :
    (mu y φ).IsGuardedIn x ↔ y = x ∨ φ.IsGuardedIn x := by
  simp only [IsGuardedIn]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma isGuardedIn_nu (x y : V) (φ : Formula P V) :
    (nu y φ).IsGuardedIn x ↔ y = x ∨ φ.IsGuardedIn x := by
  simp only [IsGuardedIn]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma isGuardedIn_fixOp (x : V) (op : FixOp) (y : V) (φ : Formula P V) :
    (fixOp op y φ).IsGuardedIn x ↔ y = x ∨ φ.IsGuardedIn x := by cases op <;> simp
@[simp] lemma isGuardedIn_modOp (x : V) (op : ModOp) (φ : Formula P V) :
    (modOp op φ).IsGuardedIn x := by cases op <;> simp

/-- If `x` is not free in `φ`, then `x` is trivially guarded in `φ`. -/
lemma IsGuardedIn.of_not_free {x : V} {φ : Formula P V} (h : x ∉ φ.freeVars) :
    φ.IsGuardedIn x :=
  not_free_ind (x := x) (Q := fun ψ ↦ ψ.IsGuardedIn x)
    ⟨fun _ ↦ trivial, trivial, trivial, fun _ hy ↦ hy⟩
    (fun _ _ ih ↦ ⟨ih, trivial, trivial⟩)
    (fun _ _ _ _ h₁ h₂ ↦ ⟨⟨h₁, h₂⟩, ⟨h₁, h₂⟩, ⟨h₁, h₂⟩⟩)
    (fun y _ _ ih ↦ by by_cases heq : y = x <;> simp_all) h
end IsGuardedInLemmas

/-- A formula is guarded iff every fixed-point subformula $\eta X.\psi$ guards $X$ in $\psi$. -/
@[simp, grind =]
def IsGuarded [DecidableEq V] : Formula P V → Prop
  | .prop _ | .var _ | .bot | .top => True
  | .neg φ | .box φ | .dia φ => φ.IsGuarded
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsGuarded ∧ ψ.IsGuarded
  | .mu x φ | .nu x φ => φ.IsGuardedIn x ∧ φ.IsGuarded

section IsGuardedLemmas
variable [DecidableEq V]
@[simp, grind =] lemma isGuarded_fixOp (op : FixOp) (x : V) (φ : Formula P V) :
    (fixOp op x φ).IsGuarded ↔ φ.IsGuardedIn x ∧ φ.IsGuarded := by cases op <;> simp
@[simp, grind =] lemma isGuarded_modOp (op : ModOp) (φ : Formula P V) :
    (modOp op φ).IsGuarded ↔ φ.IsGuarded := by cases op <;> simp
/-- Every modal formula is guarded. -/
lemma IsModal.isGuarded {φ : Formula P V} (h : φ.IsModal) : φ.IsGuarded := by
  induction φ <;> simp_all
/-- Every subformula of a guarded formula is guarded. -/
lemma IsGuarded.subformula [DecidableEq P] {φ ψ : Formula P V}
    (hg : φ.IsGuarded) (h : ψ ∈ φ.subformulas) : ψ.IsGuarded :=
  mem_subformulas_ind (fun ξ hξ ↦ by cases ξ <;> simp_all) hg h
/-- In a guarded formula, every fixed-point subformula $\eta x.\psi$ satisfies `ψ.IsGuardedIn x`.
-/
lemma IsGuarded.isGuardedIn_of_fixOp_mem_subformulas [DecidableEq P]
    {φ ψ : Formula P V} {op : FixOp} {x : V}
    (hg : φ.IsGuarded) (h : fixOp op x ψ ∈ φ.subformulas) : ψ.IsGuardedIn x := by
  have hg' := hg.subformula h; simp only [isGuarded_fixOp] at hg'; exact hg'.1
end IsGuardedLemmas

/-! ### Unique Binders, Literal Single Bound Occurrence, and Well-Namedness -/

/-- Preorder list of fixed-point binder variables in a formula (with multiplicity). -/
@[simp, grind =]
def bindersList : Formula P V → List V
  | .prop _ | .var _ | .bot | .top => []
  | .neg φ | .box φ | .dia φ => φ.bindersList
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.bindersList ++ ψ.bindersList
  | .mu x φ | .nu x φ => x :: φ.bindersList

section BindersListLemmas

@[simp, grind =] lemma bindersList_fixOp (op : FixOp) (x : V) (φ : Formula P V) :
    (fixOp op x φ).bindersList = x :: φ.bindersList := by cases op <;> simp
@[simp, grind =] lemma bindersList_modOp (op : ModOp) (φ : Formula P V) :
    (modOp op φ).bindersList = φ.bindersList := by cases op <;> simp

/-- Membership in `bindersList` coincides with membership in `boundVars`. -/
@[simp, grind =]
lemma mem_bindersList_iff_mem_boundVars [DecidableEq V] (φ : Formula P V) (x : V) :
    x ∈ φ.bindersList ↔ x ∈ φ.boundVars := by induction φ <;> simp_all

/-- Membership in `boundVars` is equivalent to having a binding subformula `fixOp op x body`. -/
lemma mem_boundVars_iff_exists_fixOp [DecidableEq P] [DecidableEq V]
    (φ : Formula P V) (x : V) :
    x ∈ φ.boundVars ↔ ∃ op body, fixOp op x body ∈ φ.subformulas := by
  induction φ with
  | prop _ | var _ | bot | top =>
      simp only [boundVars, Finset.notMem_empty, subformulas, Finset.mem_singleton, false_iff,
        not_exists]
      intro op body h; cases op <;> cases h
  | neg _ ih | box _ ih | dia _ ih =>
      simp only [boundVars, subformulas, Finset.mem_insert, ih]
      refine ⟨fun ⟨op, body, h⟩ ↦ ⟨op, body, Or.inr h⟩, fun ⟨op, body, h⟩ ↦ ?_⟩
      rcases h with h | h
      · cases op <;> cases h
      · exact ⟨op, body, h⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [boundVars, Finset.mem_union, subformulas, Finset.mem_insert, ih₁, ih₂]
      constructor
      · rintro (⟨op, body, h⟩ | ⟨op, body, h⟩)
        exacts [⟨op, body, Or.inr (Or.inl h)⟩, ⟨op, body, Or.inr (Or.inr h)⟩]
      · rintro ⟨op, body, h | h | h⟩
        · cases op <;> cases h
        · exact Or.inl ⟨op, body, h⟩
        · exact Or.inr ⟨op, body, h⟩
  | mu y φ ih | nu y φ ih =>
      simp only [boundVars, Finset.mem_insert, subformulas, ih]
      constructor
      · rintro (rfl | ⟨op, body, h⟩)
        · first | exact ⟨.mu, φ, Or.inl rfl⟩ | exact ⟨.nu, φ, Or.inl rfl⟩
        · exact ⟨op, body, Or.inr h⟩
      · rintro ⟨op, body, h | h⟩
        · cases op <;> cases h; exact Or.inl rfl
        · exact Or.inr ⟨op, body, h⟩

end BindersListLemmas

/-- Every variable is bound at most once across all subformulas and no bound variable occurs free.
-/
def UniqueBinders [DecidableEq V] (φ : Formula P V) : Prop :=
  φ.bindersList.Nodup ∧ Disjoint φ.boundVars φ.freeVars

section UniqueBindersLemmas

variable [DecidableEq V]

/-- Unfolding of `Formula.UniqueBinders`. -/
@[grind =] lemma uniqueBinders_iff (φ : Formula P V) :
    φ.UniqueBinders ↔ φ.bindersList.Nodup ∧ Disjoint φ.boundVars φ.freeVars := Iff.rfl
/-- `UniqueBinders` implies duplicate-free `bindersList`. -/
lemma UniqueBinders.nodup {φ : Formula P V} (h : φ.UniqueBinders) : φ.bindersList.Nodup := h.1
/-- `UniqueBinders` implies disjointness of `boundVars` and `freeVars`. -/
lemma UniqueBinders.disjoint {φ : Formula P V} (h : φ.UniqueBinders) :
    Disjoint φ.boundVars φ.freeVars := h.2

/-- Every modal formula trivially has `UniqueBinders`. -/
lemma IsModal.uniqueBinders {φ : Formula P V} (h : φ.IsModal) : φ.UniqueBinders := by
  have hb := h.boundVars_eq_empty
  refine ⟨?_, by simp [hb]⟩
  induction φ with
  | prop _ | var _ | bot | top => simp
  | neg _ ih | box _ ih | dia _ ih => exact ih h hb
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      have hb₁ : _ = ∅ := h.1.boundVars_eq_empty
      simp only [bindersList, List.nodup_append]
      refine ⟨ih₁ h.1 hb₁, ih₂ h.2 h.2.boundVars_eq_empty, fun x hx₁ _ _ ↦ ?_⟩
      rw [mem_bindersList_iff_mem_boundVars, hb₁] at hx₁
      exact (Finset.notMem_empty x hx₁).elim
  | mu _ _ | nu _ _ => cases h

/-- `UniqueBinders` is inherited by every immediate and transitive subformula. -/
lemma UniqueBinders.subformula [DecidableEq P] {φ ψ : Formula P V}
    (hu : φ.UniqueBinders) (h : ψ ∈ φ.subformulas) : ψ.UniqueBinders := by
  refine mem_subformulas_ind (R := UniqueBinders) (fun ξ hξ ↦ ?_) hu h
  cases ξ with
  | prop _ | var _ | bot | top => trivial
  | neg _ | box _ | dia _ => exact hξ
  | and _ _ | or _ _ | imp _ _ =>
      obtain ⟨hnodup, hdisj⟩ := hξ
      simp only [bindersList, List.nodup_append] at hnodup
      simp only [boundVars, freeVars, Finset.disjoint_union_left,
        Finset.disjoint_union_right] at hdisj
      exact ⟨⟨hnodup.1, hdisj.1.1⟩, ⟨hnodup.2.1, hdisj.2.2⟩⟩
  | mu x _ | nu x _ =>
      obtain ⟨hnodup, hdisj⟩ := hξ
      simp only [bindersList, List.nodup_cons, mem_bindersList_iff_mem_boundVars] at hnodup
      refine ⟨hnodup.2, Finset.disjoint_left.mpr fun z hzb hzf ↦ ?_⟩
      have hzx : z ≠ x := fun hzx ↦ hnodup.1 (hzx ▸ hzb)
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_insert.mpr (Or.inr hzb)) (Finset.mem_erase.mpr ⟨hzx, hzf⟩)

/-- In a formula with `UniqueBinders`, at most one `(op, body)` pair binds a given variable `x`.
-/
lemma UniqueBinders.eq_of_fixOp_mem_subformulas [DecidableEq P]
    {φ ψ₁ ψ₂ : Formula P V} {op₁ op₂ : FixOp} {x : V}
    (hu : φ.UniqueBinders)
    (h₁ : fixOp op₁ x ψ₁ ∈ φ.subformulas) (h₂ : fixOp op₂ x ψ₂ ∈ φ.subformulas) :
    op₁ = op₂ ∧ ψ₁ = ψ₂ := by
  induction φ with
  | prop _ | var _ | bot | top =>
      simp only [subformulas, Finset.mem_singleton] at h₁; cases op₁ <;> cases h₁
  | neg _ ih | box _ ih | dia _ ih =>
      simp only [subformulas, Finset.mem_insert] at h₁ h₂
      rcases h₁ with h₁ | h₁
      · cases op₁ <;> cases h₁
      · rcases h₂ with h₂ | h₂
        · cases op₂ <;> cases h₂
        · exact ih hu h₁ h₂
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h₁ h₂
      have hnodup := hu.nodup
      simp only [bindersList, List.nodup_append] at hnodup
      have hdisj := fun (ha : ∃ o b, fixOp o x b ∈ φ₁.subformulas)
          (hb : ∃ o b, fixOp o x b ∈ φ₂.subformulas) ↦
        hnodup.2.2 x ((mem_bindersList_iff_mem_boundVars φ₁ x).2
          ((mem_boundVars_iff_exists_fixOp φ₁ x).2 ha))
          x ((mem_bindersList_iff_mem_boundVars φ₂ x).2
          ((mem_boundVars_iff_exists_fixOp φ₂ x).2 hb)) rfl
      rcases h₁ with h₁ | h₁ | h₁
      · cases op₁ <;> cases h₁
      · rcases h₂ with h₂ | h₂ | h₂
        · cases op₂ <;> cases h₂
        · exact ih₁ (hu.subformula (by simp)) h₁ h₂
        · exact absurd ⟨op₂, ψ₂, h₂⟩ (hdisj ⟨op₁, ψ₁, h₁⟩)
      · rcases h₂ with h₂ | h₂ | h₂
        · cases op₂ <;> cases h₂
        · exact absurd ⟨op₁, ψ₁, h₁⟩ (hdisj ⟨op₂, ψ₂, h₂⟩)
        · exact ih₂ (hu.subformula (by simp)) h₁ h₂
  | mu y φ ih | nu y φ ih =>
      simp only [subformulas, Finset.mem_insert] at h₁ h₂
      have hnodup := hu.nodup
      simp only [bindersList, List.nodup_cons, mem_bindersList_iff_mem_boundVars] at hnodup
      rcases h₁ with h₁ | h₁
      · rcases h₂ with h₂ | h₂
        · exact (fixOp_inj.mp (h₁.trans h₂.symm)).imp_right And.right
        · have hyx : y = x := by cases op₁ <;> cases h₁; rfl
          subst hyx; exact absurd ((mem_boundVars_iff_exists_fixOp φ y).2 ⟨op₂, ψ₂, h₂⟩) hnodup.1
      · rcases h₂ with h₂ | h₂
        · have hyx : y = x := by cases op₂ <;> cases h₂; rfl
          subst hyx; exact absurd ((mem_boundVars_iff_exists_fixOp φ y).2 ⟨op₁, ψ₁, h₁⟩) hnodup.1
        · exact ih (hu.subformula (by simp)) h₁ h₂

/-- In a formula with `UniqueBinders`, every bound variable `x ∈ φ.boundVars` has a unique
binding subformula `(op, body)` in `φ.subformulas`. -/
theorem UniqueBinders.existsUnique_fixOp_mem_subformulas [DecidableEq P]
    {φ : Formula P V} (hu : φ.UniqueBinders) {x : V} (hx : x ∈ φ.boundVars) :
    ∃! p : FixOp × Formula P V, fixOp p.1 x p.2 ∈ φ.subformulas := by
  obtain ⟨op, body, hmem⟩ := (mem_boundVars_iff_exists_fixOp φ x).1 hx
  refine ⟨(op, body), hmem, fun ⟨op', body'⟩ hmem' ↦ ?_⟩
  have ⟨hop, hbody⟩ := hu.eq_of_fixOp_mem_subformulas hmem' hmem
  exact Prod.ext hop hbody

end UniqueBindersLemmas

/-- Total number of syntactic `.var x` occurrences in a formula (ignoring binders). -/
@[simp, grind =]
def varOccCount [DecidableEq V] (x : V) : Formula P V → ℕ
  | .prop _ | .bot | .top => 0
  | .var y => if y = x then 1 else 0
  | .neg φ | .box φ | .dia φ | .mu _ φ | .nu _ φ => φ.varOccCount x
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.varOccCount x + ψ.varOccCount x

section VarOccCountLemmas
variable [DecidableEq V]
@[simp, grind =] lemma varOccCount_fixOp (x : V) (op : FixOp) (y : V) (φ : Formula P V) :
    (fixOp op y φ).varOccCount x = φ.varOccCount x := by cases op <;> simp
@[simp, grind =] lemma varOccCount_modOp (x : V) (op : ModOp) (φ : Formula P V) :
    (modOp op φ).varOccCount x = φ.varOccCount x := by cases op <;> simp
/-- Total occurrences of `x` in any subformula are bounded by those in the ambient formula. -/
lemma varOccCount_le_of_mem_subformulas [DecidableEq P]
    {φ ψ : Formula P V} (x : V) (h : ψ ∈ φ.subformulas) :
    ψ.varOccCount x ≤ φ.varOccCount x := by
  refine mem_subformulas_ind (R := fun ξ ↦ ξ.varOccCount x ≤ φ.varOccCount x)
    (fun ξ hξ ↦ ?_) le_rfl h
  cases ξ with
  | prop _ | var _ | bot | top => trivial
  | neg _ | box _ | dia _ | mu _ _ | nu _ _ => exact hξ
  | and _ _ | or _ _ | imp _ _ => simp only [varOccCount] at hξ; exact ⟨by omega, by omega⟩
end VarOccCountLemmas

/-- Literal single-occurrence bound condition: `UniqueBinders` together with at most one
syntactic occurrence of every bound variable. -/
def HasSingleBoundOcc [DecidableEq V] (φ : Formula P V) : Prop :=
  φ.UniqueBinders ∧ ∀ x ∈ φ.boundVars, φ.varOccCount x ≤ 1

/-- Unfolding of `Formula.HasSingleBoundOcc`. -/
@[grind =] lemma hasSingleBoundOcc_iff [DecidableEq V] (φ : Formula P V) :
    φ.HasSingleBoundOcc ↔ φ.UniqueBinders ∧ ∀ x ∈ φ.boundVars, φ.varOccCount x ≤ 1 := Iff.rfl
/-- Every formula satisfying literal `HasSingleBoundOcc` has `UniqueBinders`. -/
lemma HasSingleBoundOcc.uniqueBinders [DecidableEq V] {φ : Formula P V}
    (h : φ.HasSingleBoundOcc) : φ.UniqueBinders := h.1

/-- Well-namedness: well-formed, guarded, and having unique bound-variable binders. -/
def IsWellNamed [DecidableEq V] (φ : Formula P V) : Prop :=
  φ.IsWf ∧ φ.IsGuarded ∧ φ.UniqueBinders

section IsWellNamedLemmas
variable [DecidableEq V]
/-- Unfolding of `Formula.IsWellNamed`. -/
@[grind =] lemma isWellNamed_iff (φ : Formula P V) :
    φ.IsWellNamed ↔ φ.IsWf ∧ φ.IsGuarded ∧ φ.UniqueBinders := Iff.rfl
lemma IsWellNamed.isWf {φ : Formula P V} (h : φ.IsWellNamed) : φ.IsWf := h.1
lemma IsWellNamed.isGuarded {φ : Formula P V} (h : φ.IsWellNamed) : φ.IsGuarded := h.2.1
lemma IsWellNamed.uniqueBinders {φ : Formula P V} (h : φ.IsWellNamed) : φ.UniqueBinders := h.2.2
/-- Every modal formula is well-named. -/
lemma IsModal.isWellNamed {φ : Formula P V} (h : φ.IsModal) : φ.IsWellNamed :=
  ⟨h.isWf, h.isGuarded, h.uniqueBinders⟩
/-- Every subformula of a well-named formula is well-named. -/
lemma IsWellNamed.subformula [DecidableEq P] {φ ψ : Formula P V}
    (hw : φ.IsWellNamed) (h : ψ ∈ φ.subformulas) : ψ.IsWellNamed :=
  ⟨hw.isWf.subformula h, hw.isGuarded.subformula h, hw.uniqueBinders.subformula h⟩
end IsWellNamedLemmas

/-! ### Path, Context, and Occurrence-Count Predicates -/

/-- Number of free occurrences of `x` in `φ`. -/
@[simp, grind =]
def freeOccCount [DecidableEq V] (x : V) : Formula P V → ℕ
  | .prop _ | .bot | .top => 0
  | .var y => if y = x then 1 else 0
  | .neg φ | .box φ | .dia φ => φ.freeOccCount x
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.freeOccCount x + ψ.freeOccCount x
  | .mu y φ | .nu y φ => if y = x then 0 else φ.freeOccCount x

section FreeOccCountLemmas
variable [DecidableEq V]
@[simp, grind =] lemma freeOccCount_fixOp (x : V) (op : FixOp) (y : V) (φ : Formula P V) :
    (fixOp op y φ).freeOccCount x = if y = x then 0 else φ.freeOccCount x := by cases op <;> simp
@[simp, grind =] lemma freeOccCount_modOp (x : V) (op : ModOp) (φ : Formula P V) :
    (modOp op φ).freeOccCount x = φ.freeOccCount x := by cases op <;> simp

/-- Free occurrences of `x` vanish iff `x` is not in `freeVars`. -/
@[simp, grind =]
lemma freeOccCount_eq_zero_iff (x : V) (φ : Formula P V) :
    φ.freeOccCount x = 0 ↔ x ∉ φ.freeVars := by
  induction φ with
  | prop _ | bot | top => simp
  | var y => simp [eq_comm]
  | neg _ ih | box _ ih | dia _ ih => exact ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂, not_or]
  | mu y _ ih | nu y _ ih =>
      by_cases hy : y = x
      · simp [hy]
      · simp [hy, Ne.symm hy, ih]

/-- Free occurrence count is always at most total occurrence count. -/
lemma freeOccCount_le_varOccCount (x : V) (φ : Formula P V) :
    φ.freeOccCount x ≤ φ.varOccCount x := by
  induction φ with
  | prop _ | var _ | bot | top => simp
  | neg _ ih | box _ ih | dia _ ih => exact ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [freeOccCount, varOccCount]; omega
  | mu _ _ ih | nu _ _ ih => simp only [freeOccCount, varOccCount]; split_ifs <;> omega

/-- If `x` is not bound in `φ`, free occurrence count equals total occurrence count. -/
lemma varOccCount_eq_freeOccCount_of_not_mem_boundVars {x : V} {φ : Formula P V}
    (h : x ∉ φ.boundVars) : φ.varOccCount x = φ.freeOccCount x := by
  induction φ with
  | prop _ | var _ | bot | top => simp
  | neg _ ih | box _ ih | dia _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [boundVars, Finset.mem_union, not_or] at h; simp [ih₁ h.1, ih₂ h.2]
  | mu _ _ ih | nu _ _ ih =>
      simp only [boundVars, Finset.mem_insert, not_or] at h; simp [Ne.symm h.1, ih h.2]
end FreeOccCountLemmas

/-- A variable `x` occurs at most once free in `φ`. -/
def SingleVarOcc [DecidableEq V] (x : V) (φ : Formula P V) : Prop := φ.freeOccCount x ≤ 1

/-- Unfolding of `Formula.SingleVarOcc`. -/
@[simp, grind =] lemma singleVarOcc_iff [DecidableEq V] (x : V) (φ : Formula P V) :
    φ.SingleVarOcc x ↔ φ.freeOccCount x ≤ 1 := Iff.rfl

/-- If `x` is not free in `φ`, then `φ.SingleVarOcc x` holds trivially. -/
lemma SingleVarOcc.of_not_free [DecidableEq V] {x : V} {φ : Formula P V}
    (h : x ∉ φ.freeVars) : φ.SingleVarOcc x := by
  rw [singleVarOcc_iff, (freeOccCount_eq_zero_iff x φ).2 h]; omega

/-- Under `HasSingleBoundOcc`, the body `body` of any fixed-point subformula `fixOp op x body`
satisfies `body.SingleVarOcc x`. -/
lemma HasSingleBoundOcc.singleVarOcc_body [DecidableEq P] [DecidableEq V]
    {φ body : Formula P V} {op : FixOp} {x : V}
    (hs : φ.HasSingleBoundOcc) (hmem : fixOp op x body ∈ φ.subformulas) :
    body.SingleVarOcc x := by
  have hx : x ∈ φ.boundVars := (mem_boundVars_iff_exists_fixOp φ x).2 ⟨op, body, hmem⟩
  have hsub : body ∈ (fixOp op x body).subformulas := by cases op <;> simp
  have hle₁ := body.freeOccCount_le_varOccCount x
  have hle₂ := varOccCount_le_of_mem_subformulas (φ := φ) x (mem_subformulas_trans hsub hmem)
  have hle₃ := hs.2 x hx; rw [singleVarOcc_iff]; omega

/-- `x` never occurs free inside `neg _` or the antecedent of `imp _ _` in `φ`. -/
@[simp, grind =]
def VarPosNonNegCtx [DecidableEq V] (x : V) : Formula P V → Prop
  | .prop _ | .var _ | .bot | .top => True
  | .neg φ => x ∉ φ.freeVars
  | .and φ ψ | .or φ ψ => φ.VarPosNonNegCtx x ∧ ψ.VarPosNonNegCtx x
  | .imp φ ψ => x ∉ φ.freeVars ∧ ψ.VarPosNonNegCtx x
  | .box φ | .dia φ => φ.VarPosNonNegCtx x
  | .mu y φ | .nu y φ => y = x ∨ φ.VarPosNonNegCtx x

/-- `x` never occurs free inside `neg _`, `imp _ _`, or `box _` in `φ`. -/
@[simp, grind =]
def DiaPathPos [DecidableEq V] (x : V) : Formula P V → Prop
  | .prop _ | .var _ | .bot | .top => True
  | .neg φ | .box φ => x ∉ φ.freeVars
  | .and φ ψ | .or φ ψ => φ.DiaPathPos x ∧ ψ.DiaPathPos x
  | .imp φ ψ => x ∉ φ.freeVars ∧ x ∉ ψ.freeVars
  | .dia φ => φ.DiaPathPos x
  | .mu y φ | .nu y φ => y = x ∨ φ.DiaPathPos x

/-- Maximum modality nesting depth above free occurrences of `x` in `φ` (`0` if `x ∉ φ.freeVars`).
-/
@[simp, grind =]
def modCountToVar [DecidableEq V] (x : V) : Formula P V → ℕ
  | .prop _ | .var _ | .bot | .top => 0
  | .neg φ => φ.modCountToVar x
  | .and φ ψ | .or φ ψ | .imp φ ψ => max (φ.modCountToVar x) (ψ.modCountToVar x)
  | .box φ | .dia φ => if x ∈ φ.freeVars then φ.modCountToVar x + 1 else 0
  | .mu y φ | .nu y φ => if y = x then 0 else φ.modCountToVar x

/-- `x` never occurs free inside `neg _`, `imp _ _`, `mu _ _`, or `nu _ _`. -/
@[simp, grind =]
def NoFreeInNegImpFix [DecidableEq V] (x : V) : Formula P V → Prop
  | .prop _ | .var _ | .bot | .top => True
  | .neg φ => x ∉ φ.freeVars
  | .and φ ψ | .or φ ψ => φ.NoFreeInNegImpFix x ∧ ψ.NoFreeInNegImpFix x
  | .imp φ ψ => x ∉ φ.freeVars ∧ x ∉ ψ.freeVars
  | .box φ | .dia φ => φ.NoFreeInNegImpFix x
  | .mu y φ | .nu y φ => y = x ∨ x ∉ φ.freeVars

/-- Bounded-modality path predicate: `x` avoids `neg`, `imp`, `mu`, `nu` and lies under at most
`k` modal operators `box`/`dia`. -/
@[simp, grind =]
def ModBudgetPos [DecidableEq V] (x : V) : ℕ → Formula P V → Prop
  | _, .prop _ | _, .var _ | _, .bot | _, .top => True
  | _, .neg φ => x ∉ φ.freeVars
  | k, .and φ ψ | k, .or φ ψ => φ.ModBudgetPos x k ∧ ψ.ModBudgetPos x k
  | _, .imp φ ψ => x ∉ φ.freeVars ∧ x ∉ ψ.freeVars
  | 0, .box φ | 0, .dia φ => x ∉ φ.freeVars
  | k + 1, .box φ | k + 1, .dia φ => φ.ModBudgetPos x k
  | _, .mu y φ | _, .nu y φ => y = x ∨ x ∉ φ.freeVars

/-- `x` never occurs free inside `neg`, `imp`, `mu`, or `nu`, and occurs under at most one
modality (`box`/`dia`). -/
@[simp, grind =]
def OneModPathPos [DecidableEq V] (x : V) (φ : Formula P V) : Prop := φ.ModBudgetPos x 1

section PathPredicateLemmas

variable [DecidableEq V]

/-- If `x` is not free in `φ`, then `φ.NoFreeInNegImpFix x` holds. -/
lemma NoFreeInNegImpFix.of_not_free {x : V} {φ : Formula P V} (h : x ∉ φ.freeVars) :
    φ.NoFreeInNegImpFix x :=
  not_free_ind (x := x) (Q := fun ψ ↦ ψ.NoFreeInNegImpFix x)
    ⟨fun _ ↦ trivial, trivial, trivial, fun _ _ ↦ trivial⟩
    (fun _ hnf ih ↦ ⟨hnf, ih, ih⟩)
    (fun _ _ hf hg ihf ihg ↦ ⟨⟨ihf, ihg⟩, ⟨ihf, ihg⟩, ⟨hf, hg⟩⟩)
    (fun _ _ hy _ ↦ ⟨hy, hy⟩) h

/-- `NoFreeInNegImpFix x φ` implies `VarPosNonNegCtx x φ`. -/
lemma NoFreeInNegImpFix.varPosNonNegCtx {x : V} {φ : Formula P V}
    (h : φ.NoFreeInNegImpFix x) : φ.VarPosNonNegCtx x := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg _ | box _ | dia _ => simp_all
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | imp _ _ _ ih₂ => exact ⟨h.1, ih₂ (NoFreeInNegImpFix.of_not_free h.2)⟩
  | mu _ _ ih | nu _ _ ih =>
      simp only [NoFreeInNegImpFix] at h; simp only [VarPosNonNegCtx]
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (ih (NoFreeInNegImpFix.of_not_free h))

/-- If `x` is not free in `φ`, then `φ.VarPosNonNegCtx x` holds. -/
lemma VarPosNonNegCtx.of_not_free {x : V} {φ : Formula P V} (h : x ∉ φ.freeVars) :
    φ.VarPosNonNegCtx x := (NoFreeInNegImpFix.of_not_free h).varPosNonNegCtx

/-- `VarPosNonNegCtx x φ` implies syntactic positivity `OccursPos x φ`. -/
lemma VarPosNonNegCtx.occursPos {x : V} {φ : Formula P V} (h : φ.VarPosNonNegCtx x) :
    OccursPos x φ := by
  induction φ with
  | prop _ | var _ | bot | top => simp
  | neg _ => exact (OccursPos.of_not_free h).2
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | imp _ _ _ ih₂ => exact ⟨(OccursPos.of_not_free h.1).2, ih₂ h.2⟩
  | box _ ih | dia _ ih => exact ih h
  | mu _ _ ih | nu _ _ ih =>
      simp only [VarPosNonNegCtx, occursPos_mu, occursPos_nu] at h ⊢; exact h.imp_right ih

/-- If `x` is not free in `φ`, then `φ.DiaPathPos x` holds. -/
lemma DiaPathPos.of_not_free {x : V} {φ : Formula P V} (h : x ∉ φ.freeVars) :
    φ.DiaPathPos x :=
  not_free_ind (x := x) (Q := fun ψ ↦ ψ.DiaPathPos x)
    ⟨fun _ ↦ trivial, trivial, trivial, fun _ _ ↦ trivial⟩
    (fun _ hnf ih ↦ ⟨hnf, hnf, ih⟩)
    (fun _ _ hf hg ihf ihg ↦ ⟨⟨ihf, ihg⟩, ⟨ihf, ihg⟩, ⟨hf, hg⟩⟩)
    (fun y _ _ ih ↦ by by_cases heq : y = x <;> simp_all) h

/-- `DiaPathPos x φ` implies `VarPosNonNegCtx x φ`. -/
lemma DiaPathPos.varPosNonNegCtx {x : V} {φ : Formula P V} (h : φ.DiaPathPos x) :
    φ.VarPosNonNegCtx x := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg _ => exact h
  | box _ => exact VarPosNonNegCtx.of_not_free h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | imp _ _ => exact ⟨h.1, VarPosNonNegCtx.of_not_free h.2⟩
  | dia _ ih => exact ih h
  | mu _ _ ih | nu _ _ ih =>
      simp only [DiaPathPos, VarPosNonNegCtx] at h ⊢; exact h.imp_right ih

/-- `DiaPathPos x φ` implies syntactic positivity `OccursPos x φ`. -/
lemma DiaPathPos.occursPos {x : V} {φ : Formula P V} (h : φ.DiaPathPos x) :
    OccursPos x φ := h.varPosNonNegCtx.occursPos

/-- If `x` is not free in `φ`, then `φ.modCountToVar x = 0`. -/
lemma modCountToVar_eq_zero_of_not_mem_freeVars {x : V} {φ : Formula P V}
    (h : x ∉ φ.freeVars) : φ.modCountToVar x = 0 :=
  not_free_ind (x := x) (Q := fun ψ ↦ ψ.modCountToVar x = 0)
    ⟨fun _ ↦ rfl, rfl, rfl, fun _ _ ↦ rfl⟩
    (fun _ hnf ih ↦ ⟨ih, by simp [hnf], by simp [hnf]⟩)
    (fun _ _ _ _ ih₁ ih₂ ↦ ⟨by simp [ih₁, ih₂], by simp [ih₁, ih₂], by simp [ih₁, ih₂]⟩)
    (fun y _ _ ih ↦ by by_cases heq : y = x <;> simp_all) h

/-- Exact characterization of `ModBudgetPos x k` as `NoFreeInNegImpFix x` together with modal
depth bound `modCountToVar x ≤ k`. -/
theorem modBudgetPos_iff (x : V) (k : ℕ) (φ : Formula P V) :
    φ.ModBudgetPos x k ↔ φ.NoFreeInNegImpFix x ∧ φ.modCountToVar x ≤ k := by
  induction φ generalizing k with
  | prop _ | var _ | bot | top => simp
  | neg _ => exact ⟨fun h ↦ ⟨h, by simp [modCountToVar_eq_zero_of_not_mem_freeVars h]⟩, (·.1)⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
      simp only [ModBudgetPos, ih₁, ih₂, NoFreeInNegImpFix, modCountToVar, max_le_iff]; tauto
  | imp _ _ =>
      exact ⟨fun h ↦ ⟨h, by simp [modCountToVar_eq_zero_of_not_mem_freeVars h.1,
        modCountToVar_eq_zero_of_not_mem_freeVars h.2]⟩, (·.1)⟩
  | box φ ih | dia φ ih =>
      cases k with
      | zero =>
          constructor
          · intro h; simp only [ModBudgetPos] at h
            exact ⟨NoFreeInNegImpFix.of_not_free h, by simp [h]⟩
          · intro h; simp only [ModBudgetPos]; by_contra hx
            have hlt := h.2; simp only [modCountToVar, hx, ↓reduceIte] at hlt; omega
      | succ m =>
          simp only [ModBudgetPos, NoFreeInNegImpFix, modCountToVar, ih m]
          constructor
          · rintro ⟨hnf, hle⟩; refine ⟨hnf, ?_⟩; split_ifs <;> omega
          · rintro ⟨hnf, hle⟩; refine ⟨hnf, ?_⟩
            by_cases hx : x ∈ φ.freeVars
            · simp [hx] at hle; omega
            · rw [modCountToVar_eq_zero_of_not_mem_freeVars hx]; omega
  | mu _ _ _ | nu _ _ _ =>
      simp only [ModBudgetPos, NoFreeInNegImpFix, modCountToVar]
      refine ⟨fun h ↦ ⟨h, ?_⟩, (·.1)⟩
      rcases h with rfl | h
      · simp
      · split_ifs <;> simp [modCountToVar_eq_zero_of_not_mem_freeVars h]

/-- Exact characterization of `OneModPathPos`. -/
theorem oneModPathPos_iff (x : V) (φ : Formula P V) :
    φ.OneModPathPos x ↔ φ.NoFreeInNegImpFix x ∧ φ.modCountToVar x ≤ 1 :=
  modBudgetPos_iff x 1 φ

/-- If `x` is not free in `φ`, then `φ.OneModPathPos x` holds. -/
lemma OneModPathPos.of_not_free {x : V} {φ : Formula P V} (h : x ∉ φ.freeVars) :
    φ.OneModPathPos x :=
  (oneModPathPos_iff x φ).2 ⟨NoFreeInNegImpFix.of_not_free h, by
    rw [modCountToVar_eq_zero_of_not_mem_freeVars h]; omega⟩

/-- `OneModPathPos x φ` implies `VarPosNonNegCtx x φ`. -/
lemma OneModPathPos.varPosNonNegCtx {x : V} {φ : Formula P V} (h : φ.OneModPathPos x) :
    φ.VarPosNonNegCtx x := ((oneModPathPos_iff x φ).1 h).1.varPosNonNegCtx

/-- `OneModPathPos x φ` implies syntactic positivity `OccursPos x φ`. -/
lemma OneModPathPos.occursPos {x : V} {φ : Formula P V} (h : φ.OneModPathPos x) :
    OccursPos x φ := h.varPosNonNegCtx.occursPos

end PathPredicateLemmas

/-! ### Capture-Avoiding Substitution and Proposition Renaming -/

/-- Substitution `subst x θ φ` replacing free occurrences of `x` in `φ` by `θ`, respecting
shadowed binders `y = x`. -/
def subst [DecidableEq V] (x : V) (θ : Formula P V) : Formula P V → Formula P V
  | .prop p => .prop p
  | .var y => if y = x then θ else .var y
  | .bot => .bot
  | .top => .top
  | .neg φ => .neg (subst x θ φ)
  | .and φ ψ => .and (subst x θ φ) (subst x θ ψ)
  | .or φ ψ => .or (subst x θ φ) (subst x θ ψ)
  | .imp φ ψ => .imp (subst x θ φ) (subst x θ ψ)
  | .box φ => .box (subst x θ φ)
  | .dia φ => .dia (subst x θ φ)
  | .mu y φ => if y = x then .mu y φ else .mu y (subst x θ φ)
  | .nu y φ => if y = x then .nu y φ else .nu y (subst x θ φ)

section SubstLemmas

variable [DecidableEq V]

@[simp, grind =] lemma subst_prop (x : V) (θ : Formula P V) (p : P) :
    subst x θ (.prop p) = .prop p := rfl
@[simp, grind =] lemma subst_var_self (x : V) (θ : Formula P V) :
    subst x θ (.var x) = θ := by simp [subst]
@[simp, grind =] lemma subst_var_ne {x y : V} (h : y ≠ x) (θ : Formula P V) :
    subst x θ (.var y) = .var y := by simp [subst, h]
@[simp, grind =] lemma subst_bot (x : V) (θ : Formula P V) : subst x θ .bot = .bot := rfl
@[simp, grind =] lemma subst_top (x : V) (θ : Formula P V) : subst x θ .top = .top := rfl
@[simp, grind =] lemma subst_neg (x : V) (θ φ : Formula P V) :
    subst x θ φ.neg = (subst x θ φ).neg := rfl
@[simp, grind =] lemma subst_and (x : V) (θ φ ψ : Formula P V) :
    subst x θ (φ.and ψ) = (subst x θ φ).and (subst x θ ψ) := rfl
@[simp, grind =] lemma subst_or (x : V) (θ φ ψ : Formula P V) :
    subst x θ (φ.or ψ) = (subst x θ φ).or (subst x θ ψ) := rfl
@[simp, grind =] lemma subst_imp (x : V) (θ φ ψ : Formula P V) :
    subst x θ (φ.imp ψ) = (subst x θ φ).imp (subst x θ ψ) := rfl
@[simp, grind =] lemma subst_box (x : V) (θ φ : Formula P V) :
    subst x θ φ.box = (subst x θ φ).box := rfl
@[simp, grind =] lemma subst_dia (x : V) (θ φ : Formula P V) :
    subst x θ φ.dia = (subst x θ φ).dia := rfl
@[simp, grind =] lemma subst_mu_self (x : V) (θ φ : Formula P V) :
    subst x θ (.mu x φ) = .mu x φ := by simp [subst]
@[simp, grind =] lemma subst_mu_ne {x y : V} (h : y ≠ x) (θ φ : Formula P V) :
    subst x θ (.mu y φ) = .mu y (subst x θ φ) := by simp [subst, h]
@[simp, grind =] lemma subst_nu_self (x : V) (θ φ : Formula P V) :
    subst x θ (.nu x φ) = .nu x φ := by simp [subst]
@[simp, grind =] lemma subst_nu_ne {x y : V} (h : y ≠ x) (θ φ : Formula P V) :
    subst x θ (.nu y φ) = .nu y (subst x θ φ) := by simp [subst, h]
@[simp, grind =] lemma subst_biimp (x : V) (θ φ ψ : Formula P V) :
    subst x θ (φ.biimp ψ) = (subst x θ φ).biimp (subst x θ ψ) := rfl
@[simp, grind =] lemma subst_modOp (x : V) (θ : Formula P V) (op : ModOp) (φ : Formula P V) :
    subst x θ (modOp op φ) = modOp op (subst x θ φ) := by cases op <;> rfl

/-- Substituting `.var x` for `x` leaves every formula unchanged. -/
@[simp, grind =] lemma subst_var_eq_self (x : V) (φ : Formula P V) :
    subst x (.var x) φ = φ := by
  induction φ with
  | prop _ | bot | top => rfl
  | var y => by_cases hy : y = x <;> simp [hy]
  | neg _ ih | box _ ih | dia _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mu y _ ih | nu y _ ih => by_cases hy : y = x <;> simp [hy, ih]

/-- Substituting for a variable not occurring free in `φ` leaves `φ` unchanged. -/
lemma subst_of_not_mem_freeVars {x : V} {θ φ : Formula P V} (h : x ∉ φ.freeVars) :
    subst x θ φ = φ := by
  induction φ with
  | prop _ | bot | top => rfl
  | var y => simp only [freeVars, Finset.mem_singleton] at h; simp [Ne.symm h]
  | neg _ ih | box _ ih | dia _ ih => simp [ih h]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [freeVars, Finset.mem_union, not_or] at h; simp [ih₁ h.1, ih₂ h.2]
  | mu y _ ih | nu y _ ih =>
      simp only [freeVars, Finset.mem_erase, not_and] at h
      exact if hy : y = x then by subst hy; simp else by simp [hy, ih (h (Ne.symm hy))]

/-- Substituting modal formulas into a modal formula yields a modal formula. -/
lemma IsModal.subst {x : V} {φ θ : Formula P V} (hφ : φ.IsModal) (hθ : θ.IsModal) :
    (subst x θ φ).IsModal := by
  induction φ with
  | prop _ | bot | top => simp
  | var y => by_cases hy : y = x <;> simp [hy, hθ]
  | neg _ ih | box _ ih | dia _ ih => exact ih hφ
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [subst_and, subst_or, subst_imp, IsModal] at hφ ⊢; exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | mu _ _ | nu _ _ => cases hφ

/-- Substituting positive-syntax formulas into a positive-syntax formula preserves `IsPosModal`.
-/
lemma IsPosModal.subst {x : V} {φ θ : Formula P V} (hφ : φ.IsPosModal) (hθ : θ.IsPosModal) :
    (subst x θ φ).IsPosModal := by
  induction φ with
  | prop _ | bot | top => simp
  | var y => by_cases hy : y = x <;> simp [hy, hθ]
  | neg _ | imp _ _ => cases hφ
  | box _ ih | dia _ ih => exact ih hφ
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
      simp only [subst_and, subst_or, IsPosModal] at hφ ⊢; exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | mu y _ ih | nu y _ ih =>
      exact if hy : y = x then by subst hy; simpa else by simp [hy, ih hφ]

/-- Bound variables after substitution are contained in `φ.boundVars ∪ θ.boundVars`. -/
lemma boundVars_subst_subset (x : V) (θ φ : Formula P V) :
    (subst x θ φ).boundVars ⊆ φ.boundVars ∪ θ.boundVars := by
  induction φ with
  | prop _ | bot | top => simp
  | var y => by_cases hy : y = x <;> simp [hy]
  | neg _ ih | box _ ih | dia _ ih => exact ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      intro z hz; simp only [subst_and, subst_or, subst_imp, boundVars, Finset.mem_union] at hz ⊢
      rcases hz with hz | hz
      · have := ih₁ hz; simp only [Finset.mem_union] at this; tauto
      · have := ih₂ hz; simp only [Finset.mem_union] at this; tauto
  | mu y _ ih | nu y _ ih =>
      by_cases hy : y = x
      · subst hy; simp
      · simp only [subst_mu_ne hy, subst_nu_ne hy, boundVars]; intro z hz
        simp only [Finset.mem_insert, Finset.mem_union] at hz ⊢
        rcases hz with rfl | hz; exacts [Or.inl (Or.inl rfl),
          by have := ih hz; simp only [Finset.mem_union] at this; tauto]

/-- Free variables after substitution are contained in `(φ.freeVars.erase x) ∪ θ.freeVars`. -/
lemma freeVars_subst_subset (x : V) (θ φ : Formula P V) :
    (subst x θ φ).freeVars ⊆ φ.freeVars.erase x ∪ θ.freeVars := by
  induction φ with
  | prop _ | bot | top => simp
  | var y => by_cases hy : y = x <;> simp [hy]
  | neg _ ih | box _ ih | dia _ ih => exact ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      intro z hz; simp only [subst_and, subst_or, subst_imp, freeVars, Finset.mem_union] at hz ⊢
      rcases hz with hz | hz
      · have := ih₁ hz; simp only [Finset.mem_union, Finset.mem_erase] at this ⊢; tauto
      · have := ih₂ hz; simp only [Finset.mem_union, Finset.mem_erase] at this ⊢; tauto
  | mu y _ ih | nu y _ ih =>
      by_cases hy : y = x
      · subst hy; simp
      · intro z hz; simp only [subst_mu_ne hy, subst_nu_ne hy, freeVars, Finset.mem_erase,
          Finset.mem_union] at hz ⊢
        have := ih hz.2; simp only [Finset.mem_union, Finset.mem_erase] at this
        rcases this with ⟨hzx, hzf⟩ | hθ; exacts [Or.inl ⟨hzx, hz.1, hzf⟩, Or.inr hθ]

/-- If `x` is not free in `θ`, then `x` is not free in `subst x θ φ`. -/
lemma not_mem_freeVars_subst_of_not_mem_freeVars {x : V} {θ φ : Formula P V}
    (h : x ∉ θ.freeVars) : x ∉ (subst x θ φ).freeVars := by
  intro hx; have hx' := freeVars_subst_subset x θ φ hx; simp [h] at hx'

private lemma subst_polarity_gen (guardX : Prop) (x z : V) (θ φ : Formula P V)
    (hp : OccursPos z θ) (hn : ¬guardX → OccursNeg z θ) :
    (((guardX → OccursPos x φ) ∧ OccursPos z φ) → OccursPos z (subst x θ φ)) ∧
      (((guardX → OccursNeg x φ) ∧ OccursNeg z φ) → OccursNeg z (subst x θ φ)) := by
  induction φ with
  | prop _ | bot | top => simp
  | var y =>
      by_cases hy : y = x
      · subst hy; simp only [subst_var_self]
        refine ⟨fun _ ↦ hp, fun ⟨hxg, _⟩ ↦ ?_⟩
        exact (Classical.em guardX).elim (fun hg ↦ absurd (hxg hg) (by simp)) hn
      · simp [hy]
  | neg _ ih => simp only [subst_neg, occursPos_neg, occursNeg_neg]; exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
      simp only [subst_and, subst_or, occursPos_and, occursNeg_and, occursPos_or, occursNeg_or]
      exact ⟨fun ⟨hx, hz⟩ ↦ ⟨ih₁.1 ⟨fun h ↦ (hx h).1, hz.1⟩, ih₂.1 ⟨fun h ↦ (hx h).2, hz.2⟩⟩,
        fun ⟨hx, hz⟩ ↦ ⟨ih₁.2 ⟨fun h ↦ (hx h).1, hz.1⟩, ih₂.2 ⟨fun h ↦ (hx h).2, hz.2⟩⟩⟩
  | imp _ _ ih₁ ih₂ =>
      simp only [subst_imp, occursPos_imp, occursNeg_imp]
      exact ⟨fun ⟨hx, hz⟩ ↦ ⟨ih₁.2 ⟨fun h ↦ (hx h).1, hz.1⟩, ih₂.1 ⟨fun h ↦ (hx h).2, hz.2⟩⟩,
        fun ⟨hx, hz⟩ ↦ ⟨ih₁.1 ⟨fun h ↦ (hx h).1, hz.1⟩, ih₂.2 ⟨fun h ↦ (hx h).2, hz.2⟩⟩⟩
  | box _ ih | dia _ ih => exact ih
  | mu y _ ih | nu y _ ih =>
      by_cases hy : y = x
      · subst hy; simp
      · by_cases hyz : y = z
        · subst hyz; simp [hy]
        · simp only [subst_mu_ne hy, subst_nu_ne hy, occursPos_mu, occursNeg_mu,
            occursPos_nu, occursNeg_nu, hy, hyz, false_or]
          exact ⟨fun ⟨hx, hz⟩ ↦ ih.1 ⟨hx, hz⟩, fun ⟨hx, hz⟩ ↦ ih.2 ⟨hx, hz⟩⟩

/-- Substitution of a formula `θ` with bound variables disjoint from `φ` (or closed) preserves
well-formedness `IsWf`. -/
lemma IsWf.subst_of_disjoint {x : V} {φ θ : Formula P V}
    (hφ : φ.IsWf) (hθ : θ.IsWf) (hdisj : Disjoint φ.boundVars θ.freeVars) :
    (subst x θ φ).IsWf := by
  induction φ with
  | prop _ | bot | top => simp
  | var y => by_cases hy : y = x <;> simp [hy, hθ]
  | neg _ ih | box _ ih | dia _ ih => exact ih hφ hdisj
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [boundVars, Finset.disjoint_union_left] at hdisj
      simp only [subst_and, subst_or, subst_imp, IsWf] at hφ ⊢
      exact ⟨ih₁ hφ.1 hdisj.1, ih₂ hφ.2 hdisj.2⟩
  | mu y ψ ih | nu y ψ ih =>
      simp only [boundVars, Finset.disjoint_insert_left] at hdisj
      by_cases hy : y = x
      · subst hy; simpa using hφ
      · have hb : OccursPos y θ ∧ OccursNeg y θ := OccursPos.of_not_free hdisj.1
        have hpos : OccursPos y (subst x θ ψ) :=
          (subst_polarity_gen False x y θ ψ hb.1 (fun _ ↦ hb.2)).1 ⟨fun h ↦ h.elim, hφ.1⟩
        simp [hy, hpos, ih hφ.2 hdisj.2]

/-- Substituting a closed well-formed formula preserves well-formedness `IsWf`. -/
lemma IsWf.subst_of_isClosed {x : V} {φ θ : Formula P V}
    (hφ : φ.IsWf) (hθ : θ.IsWf) (hc : θ.IsClosed) : (subst x θ φ).IsWf :=
  hφ.subst_of_disjoint hθ (by rw [(isClosed_iff θ).mp hc]; simp)

end SubstLemmas

/-- Functorial renaming of proposition symbols along `f : P → Q`. -/
@[simp, grind =]
def mapProp (f : P → Q) : Formula P V → Formula Q V
  | .prop p => .prop (f p) | .var x => .var x | .bot => .bot | .top => .top
  | .neg φ => .neg (φ.mapProp f)
  | .and φ ψ => .and (φ.mapProp f) (ψ.mapProp f)
  | .or φ ψ => .or (φ.mapProp f) (ψ.mapProp f)
  | .imp φ ψ => .imp (φ.mapProp f) (ψ.mapProp f)
  | .box φ => .box (φ.mapProp f) | .dia φ => .dia (φ.mapProp f)
  | .mu x φ => .mu x (φ.mapProp f) | .nu x φ => .nu x (φ.mapProp f)

section MapPropLemmas

@[simp, grind =] lemma mapProp_fixOp (f : P → Q) (op : FixOp) (x : V) (φ : Formula P V) :
    (fixOp op x φ).mapProp f = fixOp op x (φ.mapProp f) := by cases op <;> simp
@[simp, grind =] lemma mapProp_modOp (f : P → Q) (op : ModOp) (φ : Formula P V) :
    (modOp op φ).mapProp f = modOp op (φ.mapProp f) := by cases op <;> simp
@[simp, grind =] lemma mapProp_id (φ : Formula P V) : φ.mapProp id = φ := by
  induction φ <;> simp [*]
@[simp, grind =] lemma mapProp_comp {R : Type*} (f : P → Q) (g : Q → R) (φ : Formula P V) :
    (φ.mapProp f).mapProp g = φ.mapProp (g ∘ f) := by induction φ <;> simp [*]
@[simp, grind =] lemma size_mapProp (f : P → Q) (φ : Formula P V) :
    (φ.mapProp f).size = φ.size := by induction φ <;> simp [*]
@[simp, grind =] lemma freeVars_mapProp [DecidableEq V] (f : P → Q) (φ : Formula P V) :
    (φ.mapProp f).freeVars = φ.freeVars := by induction φ <;> simp [*]
@[simp, grind =] lemma boundVars_mapProp [DecidableEq V] (f : P → Q) (φ : Formula P V) :
    (φ.mapProp f).boundVars = φ.boundVars := by induction φ <;> simp [*]
@[simp, grind =] lemma isModal_mapProp (f : P → Q) (φ : Formula P V) :
    (φ.mapProp f).IsModal ↔ φ.IsModal := by induction φ <;> simp [*]
@[simp, grind =] lemma isPosModal_mapProp (f : P → Q) (φ : Formula P V) :
    (φ.mapProp f).IsPosModal ↔ φ.IsPosModal := by induction φ <;> simp [*]

/-- `mapProp` commutes with variable substitution. -/
lemma mapProp_subst [DecidableEq V] (f : P → Q) (x : V) (θ φ : Formula P V) :
    (subst x θ φ).mapProp f = subst x (θ.mapProp f) (φ.mapProp f) := by
  induction φ with
  | prop _ | bot | top => simp
  | var y => by_cases hy : y = x <;> simp [hy]
  | neg _ ih | box _ ih | dia _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mu y _ ih | nu y _ ih => by_cases hy : y = x <;> simp [hy, ih]

private lemma mapProp_polarity_iff (f : P → Q) [DecidableEq V] (x : V) (φ : Formula P V) :
    (OccursPos x (φ.mapProp f) ↔ OccursPos x φ) ∧
      (OccursNeg x (φ.mapProp f) ↔ OccursNeg x φ) := by
  induction φ with
  | prop _ | var _ | bot | top => simp
  | neg _ ih => simp [ih.1, ih.2]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁.1, ih₁.2, ih₂.1, ih₂.2]
  | box _ ih | dia _ ih => exact ih
  | mu _ _ ih | nu _ _ ih => simp [ih.1, ih.2]

@[simp, grind =] lemma occursPos_mapProp [DecidableEq V] (f : P → Q) (x : V) (φ : Formula P V) :
    OccursPos x (φ.mapProp f) ↔ OccursPos x φ := (mapProp_polarity_iff f x φ).1
@[simp, grind =] lemma occursNeg_mapProp [DecidableEq V] (f : P → Q) (x : V) (φ : Formula P V) :
    OccursNeg x (φ.mapProp f) ↔ OccursNeg x φ := (mapProp_polarity_iff f x φ).2
@[simp, grind =] lemma isWf_mapProp [DecidableEq V] (f : P → Q) (φ : Formula P V) :
    (φ.mapProp f).IsWf ↔ φ.IsWf := by induction φ <;> simp [*]
@[simp, grind =] lemma isGuardedIn_mapProp [DecidableEq V] (f : P → Q) (x : V) (φ : Formula P V) :
    (φ.mapProp f).IsGuardedIn x ↔ φ.IsGuardedIn x := by induction φ <;> simp [*]
@[simp, grind =] lemma isGuarded_mapProp [DecidableEq V] (f : P → Q) (φ : Formula P V) :
    (φ.mapProp f).IsGuarded ↔ φ.IsGuarded := by induction φ <;> simp [*]
@[simp, grind =] lemma bindersList_mapProp (f : P → Q) (φ : Formula P V) :
    (φ.mapProp f).bindersList = φ.bindersList := by induction φ <;> simp [*]
@[simp, grind =] lemma uniqueBinders_mapProp [DecidableEq V] (f : P → Q) (φ : Formula P V) :
    (φ.mapProp f).UniqueBinders ↔ φ.UniqueBinders := by simp [UniqueBinders]
@[simp, grind =] lemma isWellNamed_mapProp [DecidableEq V] (f : P → Q) (φ : Formula P V) :
    (φ.mapProp f).IsWellNamed ↔ φ.IsWellNamed := by simp [IsWellNamed]

end MapPropLemmas

/-! ### Benchmark Witnesses and Boundary Separations -/

/-- A concrete closed well-named $\mu$-formula with two distinct bound occurrences (`box` and
`dia`) fails `HasSingleBoundOcc`, separating `UniqueBinders` from `HasSingleBoundOcc`. -/
theorem exists_isWellNamed_not_hasSingleBoundOcc :
    ∃ φ : Formula ℕ ℕ, φ.IsClosed ∧ φ.IsWellNamed ∧ ¬ φ.HasSingleBoundOcc :=
  ⟨.mu 0 ((Formula.box (.var 0)).and (Formula.dia (.var 0))), by simp [IsClosed],
    by simp [IsWellNamed, UniqueBinders], fun h ↦ by have hle := h.2 0 (by simp); simp at hle⟩

/-- Separation of `VarPosNonNegCtx`, `DiaPathPos`, and `OneModPathPos` on modal templates. -/
theorem exists_path_predicate_separations :
    ((Formula.dia ((Formula.prop 0).and (Formula.var 0)) : Formula ℕ ℕ).DiaPathPos 0) ∧
    (¬ (Formula.box (Formula.box (Formula.var 0)) : Formula ℕ ℕ).OneModPathPos 0) ∧
    (¬ (Formula.dia ((Formula.prop 0).imp (Formula.var 0)) : Formula ℕ ℕ).OneModPathPos 0) ∧
    ((Formula.dia ((Formula.prop 0).imp (Formula.var 0)) : Formula ℕ ℕ).VarPosNonNegCtx 0) := by
  simp

end Formula

/-- If `x` and `z` are positive in `φ` and `z` is positive in `θ`, then `z` is positive in
`Formula.subst x θ φ`. -/
theorem OccursPos.subst_mono {P : Type u} {V : Type v} [DecidableEq V] {x z : V}
    {φ θ : Formula P V} (hx : OccursPos x φ) (hz : OccursPos z φ) (hθ : OccursPos z θ) :
    OccursPos z (Formula.subst x θ φ) :=
  (Formula.subst_polarity_gen True x z θ φ hθ (fun h ↦ absurd trivial h)).1 ⟨fun _ ↦ hx, hz⟩

/-- Substituting `θ` (with `OccursPos x θ`) for positive `x` preserves `OccursPos x`. -/
theorem OccursPos.subst_self {P : Type u} {V : Type v} [DecidableEq V] {x : V} {φ θ : Formula P V}
    (hφ : OccursPos x φ) (hθ : OccursPos x θ) : OccursPos x (Formula.subst x θ φ) :=
  OccursPos.subst_mono hφ hφ hθ

/-- Substituting `θ` (with `OccursPos x θ`) for negative `x` preserves `OccursNeg x`. -/
theorem OccursNeg.subst_self {P : Type u} {V : Type v} [DecidableEq V] {x : V} {φ θ : Formula P V}
    (hφ : OccursNeg x φ) (hθ : OccursPos x θ) : OccursNeg x (Formula.subst x θ φ) :=
  (Formula.subst_polarity_gen True x x θ φ hθ (fun h ↦ absurd trivial h)).2 ⟨fun _ ↦ hφ, hφ⟩

end Papers.arxiv_2308_16697
