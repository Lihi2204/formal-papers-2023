module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ian Shillito, Iris van der Giessen,
Rajeev Goré, Rosalie Iemhoff, "A new calculus for intuitionistic Strong Löb logic:
strong termination and cut-elimination, formalised", arXiv:2309.00486 (v1),
https://arxiv.org/abs/2309.00486v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Insert
import Mathlib.Data.Fintype.Card

/-!
# Syntax, Hilbert Calculus, and Kripke Semantics for Intuitionistic Strong Löb Logic

This module formalizes Sections 2.1, 2.2, and 2.3 of Shillito, van der Giessen, Goré, and
Iemhoff, *A new calculus for intuitionistic Strong Löb logic: strong termination and
cut-elimination, formalised* (`arXiv:2309.00486v1`):

1. **Modal syntax and Dyckhoff weight (Section 2.1)**:
   The inductive type `ISLFormula α` of intuitionistic modal formulas over a variable type `α`
   (with `MPropF := ISLFormula ℕ`), boxing/unboxing operations on formulas and context lists
   (`ISLFormula.IsBoxed`, `ISLFormula.unbox`, `ISLFormula.boxContext`,
   `ISLFormula.unboxContext`), and the modal extension `ISLFormula.weight` of Dyckhoff's weight
   function satisfying $w(\varphi \to (\psi \to \chi)) < w((\varphi \land \psi) \to \chi)$.
2. **Generalised Hilbert calculus $\mathsf{iSLH}$ (Section 2.2, Figure 1)**:
   The axiom predicate `ISLFormula.IsAxiom` ($A_1$–$A_{11}$, including the Strong Löb axiom
   $(\Box\varphi \to \varphi) \to \varphi$), the consequence relation `ISLFormula.ISLHProves`,
   the deduction theorem (`ISLFormula.ISLHProves.insert_iff`), the completeness/coreflection
   principle $\varphi \to \Box\varphi$ (`ISLFormula.ISLHProves.imp_box`), the Gödel–Löb axiom
   $\Box(\Box\varphi \to \varphi) \to \Box\varphi$ (`ISLFormula.ISLHProves.lob`), and equivalence
   with the calculus featuring unrestricted necessitation
   (`ISLFormula.islhProves_iff_islhProvesUnrestrictedNec`).
3. **Kripke semantics for $\mathsf{iSL}$ (Section 2.3)**:
   Birelational Kripke models `ISLKripkeModel α W` with reflexive-transitive intuitionistic order
   $\leq$ and transitive converse well-founded modal relation $R$ satisfying
   $(\leq \circ R) \subseteq R$ and $R \subseteq {\leq}$, the forcing relation
   `ISLKripkeModel.Forces`, persistence (`ISLKripkeModel.Forces.mono`), soundness of
   $\mathsf{iSLH}$ with respect to local consequence (`ISLFormula.ISLHProves.localConseq`), the
   characterization of converse well-foundedness by irreflexivity on finite transitive frames
   (`ISLKripkeModel.converseWellFounded_iff_irrefl_of_finite`), and a concrete two-world model
   (`ISLKripkeModel.twoWorldModel`) witnessing consistency and non-triviality of the modal
   operator.

## Main declarations

* `ISLFormula`: modal formulas built from variables, $\bot$, $\land$, $\lor$, $\to$, and $\Box$.
* `MPropF`: modal formulas with natural-number propositional variables (`ISLFormula ℕ`).
* `ISLFormula.IsBoxed`, `ISLFormula.unbox`, `ISLFormula.boxContext`, `ISLFormula.unboxContext`:
  boxing and unboxing predicates and operations on formulas and context lists.
* `ISLFormula.weight`: Dyckhoff weight of a modal formula.
* `ISLFormula.weight_imp_imp_lt_weight_and_imp`: strict weight decrease from
  $(\varphi \land \psi) \to \chi$ to $\varphi \to (\psi \to \chi)$.
* `ISLFormula.IsAxiom`: axioms $A_1$–$A_{11}$ of $\mathsf{iSLH}$.
* `ISLFormula.ISLHProves`: generalised Hilbert derivability $\Gamma \vdash_{\mathsf{iSLH}} \varphi$.
* `ISLFormula.ISLHProves.insert_iff`: deduction theorem for $\mathsf{iSLH}$.
* `ISLFormula.ISLHProves.imp_box`: derivability of the completeness axiom $\varphi \to \Box\varphi$.
* `ISLFormula.ISLHProves.lob`: derivability of the Gödel–Löb axiom
  $\Box(\Box\varphi \to \varphi) \to \Box\varphi$.
* `ISLFormula.ISLHProvesUnrestrictedNec`,
  `ISLFormula.islhProves_iff_islhProvesUnrestrictedNec`: equivalence between $\mathsf{iSLH}$ and
  its variant with unrestricted necessitation.
* `ISLKripkeModel`: Kripke models $(W, \leq, R, I)$ for $\mathsf{iSL}$.
* `ISLKripkeModel.Forces`, `ISLKripkeModel.ForcesSet`, `ISLKripkeModel.ForcesList`: forcing at a
  world for single formulas, sets of formulas, and lists of formulas.
* `ISLFormula.LocalConseq`, `ISLFormula.ListLocalConseq`: semantic local consequence
  $\Gamma \models \varphi$.
* `ISLKripkeModel.Forces.mono`: persistence of forcing along $\leq$.
* `ISLFormula.ISLHProves.forces`, `ISLFormula.ISLHProves.localConseq`: soundness of
  $\mathsf{iSLH}$ with respect to Kripke semantics.
* `ISLKripkeModel.converseWellFounded_iff_irrefl_of_finite`, `ISLKripkeModel.ofFinite`:
  equivalence of converse well-foundedness and irreflexivity for finite transitive modal frames.
* `ISLKripkeModel.twoWorldModel`: concrete non-degenerate two-world Kripke model on `Bool`.

## Source correspondence

* Section 2.1, BNF grammar & `MPropF` (lines 215–227) $\leftrightarrow$ `ISLFormula`, `MPropF`,
  `ISLFormula.IsBoxed`, `ISLFormula.unbox`, `ISLFormula.boxContext`, `ISLFormula.unboxContext`.
* Section 2.1, Definition 1 (lines 233–249) $\leftrightarrow$ `ISLFormula.weight`,
  `ISLFormula.weight_imp_imp_lt_weight_and_imp`.
* Section 2.2, Figure 1 `\label{fig:Hilbert}` (lines 253–318) $\leftrightarrow$
  `ISLFormula.IsAxiom`, `ISLFormula.ISLHProves`, `ISLFormula.ISLHProves.insert_iff`,
  `ISLFormula.ISLHProves.imp_box`, `ISLFormula.ISLHProves.lob`,
  `ISLFormula.islhProves_iff_islhProvesUnrestrictedNec`.
* Section 2.3, Definition 2 `\label{model}` (lines 327–335) $\leftrightarrow$ `ISLKripkeModel`.
* Section 2.3, Definition 3 `\label{DefForcMod}` (lines 339–357) $\leftrightarrow$
  `ISLKripkeModel.Forces`, `ISLKripkeModel.ForcesSet`, `ISLFormula.LocalConseq`.
* Section 2.3, Lemma 1 `\label{lem:pers}` (lines 359–361) $\leftrightarrow$
  `ISLKripkeModel.Forces.mono`.
* Section 2.3, finite-frame remark (line 363) $\leftrightarrow$
  `ISLKripkeModel.converseWellFounded_iff_irrefl_of_finite`, `ISLKripkeModel.ofFinite`.

## Formalization Notes

None.
-/

@[expose] public section

universe u w

namespace Papers.arxiv_2309_00486

/-! ### Section 2.1: Modal Syntax, Boxing/Unboxing, and Dyckhoff Weight -/

/-- Modal formulas of intuitionistic Strong Löb logic $\mathsf{iSL}$ over a propositional
variable type `α`:
$$\varphi ::= p \in \alpha \mid \bot \mid \varphi \land \varphi \mid \varphi \lor \varphi
  \mid \varphi \to \varphi \mid \Box \varphi.$$ -/
inductive ISLFormula (α : Type u) : Type u where
  /-- Propositional variable $p \in \alpha$. -/
  | var (p : α) : ISLFormula α
  /-- Falsity constant $\bot$. -/
  | bot : ISLFormula α
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : ISLFormula α) : ISLFormula α
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : ISLFormula α) : ISLFormula α
  /-- Implication $\varphi \to \psi$. -/
  | imp (φ ψ : ISLFormula α) : ISLFormula α
  /-- Modal box operator $\Box \varphi$. -/
  | box (φ : ISLFormula α) : ISLFormula α
  deriving DecidableEq

/-- Modal formulas over any variable type are inhabited by $\bot$. -/
instance instInhabitedISLFormula {α : Type u} : Inhabited (ISLFormula α) := ⟨.bot⟩

/-- Modal formulas with natural numbers as propositional variables. -/
abbrev MPropF : Type := ISLFormula ℕ

namespace ISLFormula

variable {α : Type u}

/-- A modal formula is *boxed* if $\Box$ is its main connective. -/
def IsBoxed : ISLFormula α → Prop
  | .box _ => True
  | _ => False

theorem isBoxed_def (φ : ISLFormula α) :
    φ.IsBoxed = match φ with | .box _ => True | _ => False := rfl

/-- Decidability of `ISLFormula.IsBoxed`. -/
instance instDecidablePredIsBoxed : DecidablePred (@IsBoxed α)
  | .box _ => isTrue trivial
  | .var _ => isFalse not_false
  | .bot => isFalse not_false
  | .and _ _ => isFalse not_false
  | .or _ _ => isFalse not_false
  | .imp _ _ => isFalse not_false

@[simp]
theorem isBoxed_box (φ : ISLFormula α) : (box φ).IsBoxed := trivial

@[simp]
theorem not_isBoxed_var (p : α) : ¬ (var p).IsBoxed := not_false

@[simp]
theorem not_isBoxed_bot : ¬ (bot : ISLFormula α).IsBoxed := not_false

@[simp]
theorem not_isBoxed_and (φ ψ : ISLFormula α) : ¬ (and φ ψ).IsBoxed := not_false

@[simp]
theorem not_isBoxed_or (φ ψ : ISLFormula α) : ¬ (or φ ψ).IsBoxed := not_false

@[simp]
theorem not_isBoxed_imp (φ ψ : ISLFormula α) : ¬ (imp φ ψ).IsBoxed := not_false

/-- A formula is boxed if and only if it has the form $\Box\psi$ for some $\psi$. -/
theorem isBoxed_iff {φ : ISLFormula α} : φ.IsBoxed ↔ ∃ ψ, φ = .box ψ := by
  cases φ <;> simp

/-- Strips the outer $\Box$ connective from a boxed formula and leaves non-boxed formulas
unchanged. -/
def unbox : ISLFormula α → ISLFormula α
  | .box φ => φ
  | φ => φ

theorem unbox_def (φ : ISLFormula α) :
    φ.unbox = match φ with | .box ψ => ψ | ψ => ψ := rfl

@[simp, grind =]
theorem unbox_box (φ : ISLFormula α) : (box φ).unbox = φ := rfl

@[simp, grind =]
theorem unbox_var (p : α) : (var p).unbox = var p := rfl

@[simp, grind =]
theorem unbox_bot : (bot : ISLFormula α).unbox = bot := rfl

@[simp, grind =]
theorem unbox_and (φ ψ : ISLFormula α) : (and φ ψ).unbox = and φ ψ := rfl

@[simp, grind =]
theorem unbox_or (φ ψ : ISLFormula α) : (or φ ψ).unbox = or φ ψ := rfl

@[simp, grind =]
theorem unbox_imp (φ ψ : ISLFormula α) : (imp φ ψ).unbox = imp φ ψ := rfl

/-- Unboxing a non-boxed formula returns the formula itself. -/
theorem unbox_of_not_isBoxed {φ : ISLFormula α} (h : ¬ φ.IsBoxed) : φ.unbox = φ := by
  cases φ <;> simp_all

/-- Re-boxing the unboxed content of a boxed formula recovers the original formula. -/
theorem box_unbox_of_isBoxed {φ : ISLFormula α} (h : φ.IsBoxed) : .box φ.unbox = φ := by
  rcases isBoxed_iff.mp h with ⟨ψ, rfl⟩
  rfl

/-- Prefixes every formula in a list context $\Gamma$ with $\Box$, producing
$\Box\Gamma = [\Box\varphi \mid \varphi \in \Gamma]$. -/
def boxContext (Γ : List (ISLFormula α)) : List (ISLFormula α) :=
  Γ.map .box

theorem boxContext_def (Γ : List (ISLFormula α)) : boxContext Γ = Γ.map .box := rfl

@[simp, grind =]
theorem boxContext_nil : boxContext ([] : List (ISLFormula α)) = [] := rfl

@[simp, grind =]
theorem boxContext_cons (φ : ISLFormula α) (Γ : List (ISLFormula α)) :
    boxContext (φ :: Γ) = .box φ :: boxContext Γ := rfl

@[simp, grind =]
theorem boxContext_append (Γ Δ : List (ISLFormula α)) :
    boxContext (Γ ++ Δ) = boxContext Γ ++ boxContext Δ :=
  List.map_append

@[simp, grind =]
theorem length_boxContext (Γ : List (ISLFormula α)) :
    (boxContext Γ).length = Γ.length :=
  List.length_map _

@[simp, grind =]
theorem mem_boxContext_iff {φ : ISLFormula α} {Γ : List (ISLFormula α)} :
    φ ∈ boxContext Γ ↔ ∃ ψ ∈ Γ, .box ψ = φ :=
  List.mem_map

/-- Unboxes every formula in a list context $\Gamma$ by applying `ISLFormula.unbox` pointwise. -/
def unboxContext (Γ : List (ISLFormula α)) : List (ISLFormula α) :=
  Γ.map unbox

theorem unboxContext_def (Γ : List (ISLFormula α)) : unboxContext Γ = Γ.map unbox := rfl

@[simp, grind =]
theorem unboxContext_nil : unboxContext ([] : List (ISLFormula α)) = [] := rfl

@[simp, grind =]
theorem unboxContext_cons (φ : ISLFormula α) (Γ : List (ISLFormula α)) :
    unboxContext (φ :: Γ) = φ.unbox :: unboxContext Γ := rfl

@[simp, grind =]
theorem unboxContext_append (Γ Δ : List (ISLFormula α)) :
    unboxContext (Γ ++ Δ) = unboxContext Γ ++ unboxContext Δ :=
  List.map_append

@[simp, grind =]
theorem length_unboxContext (Γ : List (ISLFormula α)) :
    (unboxContext Γ).length = Γ.length :=
  List.length_map _

/-- Unboxing a boxed context $\Box\Gamma$ recovers $\Gamma$. -/
@[simp, grind =]
theorem unboxContext_boxContext (Γ : List (ISLFormula α)) :
    unboxContext (boxContext Γ) = Γ := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih => simp [ih]

/-- Unboxing a context containing no boxed formulas leaves it unchanged. -/
@[simp]
theorem unboxContext_eq_self_of_forall_not_isBoxed {Φ : List (ISLFormula α)}
    (hΦ : ∀ φ ∈ Φ, ¬ φ.IsBoxed) : unboxContext Φ = Φ := by
  induction Φ with
  | nil => rfl
  | cons φ Φ ih =>
    have hφ : ¬ φ.IsBoxed := hΦ φ List.mem_cons_self
    have hrest : ∀ ψ ∈ Φ, ¬ ψ.IsBoxed := fun ψ hψ ↦ hΦ ψ (List.mem_cons_of_mem φ hψ)
    simp [unbox_of_not_isBoxed hφ, ih hrest]

/-- Unboxing a context of the shape $\Phi, \Box\Gamma$ (where $\Phi$ contains no boxed formulas)
yields $\Phi, \Gamma$. -/
theorem unboxContext_append_boxContext {Φ Γ : List (ISLFormula α)}
    (hΦ : ∀ φ ∈ Φ, ¬ φ.IsBoxed) :
    unboxContext (Φ ++ boxContext Γ) = Φ ++ Γ := by
  simp [unboxContext_eq_self_of_forall_not_isBoxed hΦ]

/-- Dyckhoff weight $w(\varphi)$ of a modal formula:
$$w(\bot) = w(p) = 1, \quad w(\psi \lor \chi) = w(\psi \to \chi) = w(\psi) + w(\chi) + 1,$$
$$w(\psi \land \chi) = w(\psi) + w(\chi) + 2, \quad w(\Box\psi) = w(\psi) + 1.$$ -/
def weight : ISLFormula α → ℕ
  | .bot => 1
  | .var _ => 1
  | .or ψ χ => ψ.weight + χ.weight + 1
  | .imp ψ χ => ψ.weight + χ.weight + 1
  | .and ψ χ => ψ.weight + χ.weight + 2
  | .box ψ => ψ.weight + 1

theorem weight_def (φ : ISLFormula α) :
    φ.weight = match φ with
      | .bot => 1
      | .var _ => 1
      | .or ψ χ => ψ.weight + χ.weight + 1
      | .imp ψ χ => ψ.weight + χ.weight + 1
      | .and ψ χ => ψ.weight + χ.weight + 2
      | .box ψ => ψ.weight + 1 := by
  cases φ <;> rfl

@[simp, grind =]
theorem weight_bot : (bot : ISLFormula α).weight = 1 := rfl

@[simp, grind =]
theorem weight_var (p : α) : (var p).weight = 1 := rfl

@[simp, grind =]
theorem weight_or (ψ χ : ISLFormula α) :
    (or ψ χ).weight = ψ.weight + χ.weight + 1 := rfl

@[simp, grind =]
theorem weight_imp (ψ χ : ISLFormula α) :
    (imp ψ χ).weight = ψ.weight + χ.weight + 1 := rfl

@[simp, grind =]
theorem weight_and (ψ χ : ISLFormula α) :
    (and ψ χ).weight = ψ.weight + χ.weight + 2 := rfl

@[simp, grind =]
theorem weight_box (ψ : ISLFormula α) :
    (box ψ).weight = ψ.weight + 1 := rfl

/-- Every modal formula has Dyckhoff weight at least $1$. -/
theorem one_le_weight (φ : ISLFormula α) : 1 ≤ φ.weight := by
  cases φ <;> simp

/-- Every modal formula has strictly positive Dyckhoff weight. -/
theorem weight_pos (φ : ISLFormula α) : 0 < φ.weight :=
  one_le_weight φ

/-- The Dyckhoff weight of a modal formula is never zero. -/
theorem weight_ne_zero (φ : ISLFormula α) : φ.weight ≠ 0 :=
  Nat.ne_of_gt (weight_pos φ)

/-- Unboxing a formula does not increase its Dyckhoff weight. -/
theorem weight_unbox_le (φ : ISLFormula α) : φ.unbox.weight ≤ φ.weight := by
  cases φ <;> simp

/-- Unboxing a boxed formula strictly decreases its Dyckhoff weight. -/
theorem weight_unbox_lt_of_isBoxed {φ : ISLFormula α} (h : φ.IsBoxed) :
    φ.unbox.weight < φ.weight := by
  rcases isBoxed_iff.mp h with ⟨ψ, rfl⟩
  simp

/-- Currying a conjunction in the antecedent of an implication strictly decreases Dyckhoff weight:
$$w(\varphi \to (\psi \to \chi)) < w((\varphi \land \psi) \to \chi).$$ -/
theorem weight_imp_imp_lt_weight_and_imp (φ ψ χ : ISLFormula α) :
    (imp φ (.imp ψ χ)).weight < (imp (.and φ ψ) χ).weight := by
  simp
  omega

/-! ### Section 2.2: Generalised Hilbert Calculus $\mathsf{iSLH}$ -/

/-- Axiom instances $A_1$–$A_{11}$ of the generalised Hilbert calculus $\mathsf{iSLH}$ for
intuitionistic Strong Löb logic $\mathsf{iSL}$. -/
inductive IsAxiom : ISLFormula α → Prop where
  /-- Axiom $A_1$: $\varphi \to (\psi \to \varphi)$. -/
  | a1 (φ ψ : ISLFormula α) : IsAxiom (.imp φ (.imp ψ φ))
  /-- Axiom $A_2$:
  $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$. -/
  | a2 (φ ψ χ : ISLFormula α) :
      IsAxiom (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  /-- Axiom $A_3$: $\varphi \to (\varphi \lor \psi)$. -/
  | a3 (φ ψ : ISLFormula α) : IsAxiom (.imp φ (.or φ ψ))
  /-- Axiom $A_4$: $\psi \to (\varphi \lor \psi)$. -/
  | a4 (φ ψ : ISLFormula α) : IsAxiom (.imp ψ (.or φ ψ))
  /-- Axiom $A_5$: $(\varphi \to \chi) \to ((\psi \to \chi) \to ((\varphi \lor \psi) \to \chi))$. -/
  | a5 (φ ψ χ : ISLFormula α) :
      IsAxiom (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  /-- Axiom $A_6$: $(\varphi \land \psi) \to \varphi$. -/
  | a6 (φ ψ : ISLFormula α) : IsAxiom (.imp (.and φ ψ) φ)
  /-- Axiom $A_7$: $(\varphi \land \psi) \to \psi$. -/
  | a7 (φ ψ : ISLFormula α) : IsAxiom (.imp (.and φ ψ) ψ)
  /-- Axiom $A_8$:
  $(\varphi \to \psi) \to ((\varphi \to \chi) \to (\varphi \to (\psi \land \chi)))$. -/
  | a8 (φ ψ χ : ISLFormula α) :
      IsAxiom (.imp (.imp φ ψ) (.imp (.imp φ χ) (.imp φ (.and ψ χ))))
  /-- Axiom $A_9$: $\bot \to \varphi$. -/
  | a9 (φ : ISLFormula α) : IsAxiom (.imp .bot φ)
  /-- Axiom $A_{10}$ (normality / $K$): $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$. -/
  | a10 (φ ψ : ISLFormula α) :
      IsAxiom (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  /-- Axiom $A_{11}$ (Strong Löb): $(\Box\varphi \to \varphi) \to \varphi$. -/
  | a11 (φ : ISLFormula α) : IsAxiom (.imp (.imp (.box φ) φ) φ)

/-- Generalised Hilbert consequence relation $\Gamma \vdash_{\mathsf{iSLH}} \varphi$ for
intuitionistic Strong Löb logic $\mathsf{iSL}$. -/
inductive ISLHProves : Set (ISLFormula α) → ISLFormula α → Prop where
  /-- Rule $(\mathrm{Ax})$: any instance of an axiom $A_1$–$A_{11}$ is derivable from $\Gamma$. -/
  | ax {Γ : Set (ISLFormula α)} {φ : ISLFormula α} :
      IsAxiom φ → ISLHProves Γ φ
  /-- Rule $(\mathrm{El})$: any element $\varphi \in \Gamma$ is derivable from $\Gamma$. -/
  | el {Γ : Set (ISLFormula α)} {φ : ISLFormula α} :
      φ ∈ Γ → ISLHProves Γ φ
  /-- Rule $(\mathrm{Nec})$: if $\emptyset \vdash_{\mathsf{iSLH}} \varphi$, then
  $\Gamma \vdash_{\mathsf{iSLH}} \Box\varphi$. -/
  | nec {Γ : Set (ISLFormula α)} {φ : ISLFormula α} :
      ISLHProves ∅ φ → ISLHProves Γ (.box φ)
  /-- Rule $(\mathrm{MP})$: modus ponens from $\Gamma \vdash_{\mathsf{iSLH}} \varphi$ and
  $\Gamma \vdash_{\mathsf{iSLH}} \varphi \to \psi$ to $\Gamma \vdash_{\mathsf{iSLH}} \psi$. -/
  | mp {Γ : Set (ISLFormula α)} {φ ψ : ISLFormula α} :
      ISLHProves Γ φ → ISLHProves Γ (.imp φ ψ) → ISLHProves Γ ψ

namespace ISLHProves

/-- Monotonicity (weakening) of $\mathsf{iSLH}$ derivability with respect to the assumption set. -/
theorem mono {Γ Δ : Set (ISLFormula α)} {φ : ISLFormula α}
    (hsub : Γ ⊆ Δ) (h : ISLHProves Γ φ) : ISLHProves Δ φ := by
  induction h generalizing Δ with
  | ax hax => exact .ax hax
  | el hel => exact .el (hsub hel)
  | nec h0 => exact .nec h0
  | mp h1 h2 ih1 ih2 => exact .mp (ih1 hsub) (ih2 hsub)

/-- Identity implication $\Gamma \vdash_{\mathsf{iSLH}} \varphi \to \varphi$. -/
theorem imp_self (Γ : Set (ISLFormula α)) (φ : ISLFormula α) :
    ISLHProves Γ (.imp φ φ) :=
  .mp (.ax (.a1 φ φ))
    (.mp (.ax (.a1 φ (.imp φ φ)))
      (.ax (.a2 φ (.imp φ φ) φ)))

/-- Conjunction introduction in $\mathsf{iSLH}$: from $\Gamma \vdash_{\mathsf{iSLH}} \varphi$ and
$\Gamma \vdash_{\mathsf{iSLH}} \psi$, derive $\Gamma \vdash_{\mathsf{iSLH}} \varphi \land \psi$. -/
theorem and_intro {Γ : Set (ISLFormula α)} {φ ψ : ISLFormula α}
    (hφ : ISLHProves Γ φ) (hψ : ISLHProves Γ ψ) :
    ISLHProves Γ (.and φ ψ) := by
  have h1 : ISLHProves Γ (.imp φ φ) := imp_self Γ φ
  have h2 : ISLHProves Γ (.imp φ ψ) := .mp hψ (.ax (.a1 ψ φ))
  have h3 : ISLHProves Γ (.imp φ (.and φ ψ)) :=
    .mp h2 (.mp h1 (.ax (.a8 φ φ ψ)))
  exact .mp hφ h3

private theorem deduction_aux {Γ : Set (ISLFormula α)} {φ : ISLFormula α}
    {Δ : Set (ISLFormula α)} {ψ : ISLFormula α}
    (h : ISLHProves Δ ψ) (hsub : Δ ⊆ insert φ Γ) :
    ISLHProves Γ (.imp φ ψ) := by
  induction h with
  | ax hax =>
    exact .mp (.ax hax) (.ax (.a1 _ φ))
  | el hel =>
    rcases Set.mem_insert_iff.mp (hsub hel) with hEq | hmem
    · rw [hEq]
      exact imp_self Γ φ
    · exact .mp (.el hmem) (.ax (.a1 _ φ))
  | nec h0 =>
    exact .mp (.nec h0) (.ax (.a1 _ φ))
  | mp _ _ ih1 ih2 =>
    exact .mp (ih1 hsub) (.mp (ih2 hsub) (.ax (.a2 φ _ _)))

/-- The deduction theorem for the generalised Hilbert calculus $\mathsf{iSLH}$:
$$\Gamma \cup \{\varphi\} \vdash_{\mathsf{iSLH}} \psi \iff
  \Gamma \vdash_{\mathsf{iSLH}} \varphi \to \psi.$$ -/
theorem insert_iff {Γ : Set (ISLFormula α)} {φ ψ : ISLFormula α} :
    ISLHProves (insert φ Γ) ψ ↔ ISLHProves Γ (.imp φ ψ) := by
  constructor
  · intro h
    exact deduction_aux h Set.Subset.rfl
  · intro h
    exact .mp (.el (Set.mem_insert φ Γ)) (h.mono (Set.subset_insert φ Γ))

/-- The completeness (coreflection) principle
$\Gamma \vdash_{\mathsf{iSLH}} \varphi \to \Box\varphi$ is derivable in $\mathsf{iSLH}$ from the
Strong Löb axiom $A_{11}$ and the modal normality axiom $A_{10}$. -/
theorem imp_box (Γ : Set (ISLFormula α)) (φ : ISLFormula α) :
    ISLHProves Γ (.imp φ (.box φ)) := by
  let ψ : ISLFormula α := .and φ (.box φ)
  have h_proj_nec : ISLHProves (insert (.box ψ) (insert φ Γ)) (.box (.imp ψ φ)) :=
    .nec (.ax (.a6 φ (.box φ)))
  have h_box_imp : ISLHProves (insert (.box ψ) (insert φ Γ)) (.imp (.box ψ) (.box φ)) :=
    .mp h_proj_nec (.ax (.a10 ψ φ))
  have h_box_psi : ISLHProves (insert (.box ψ) (insert φ Γ)) (.box ψ) :=
    .el (Set.mem_insert (.box ψ) (insert φ Γ))
  have h_box_phi : ISLHProves (insert (.box ψ) (insert φ Γ)) (.box φ) :=
    .mp h_box_psi h_box_imp
  have h_phi : ISLHProves (insert (.box ψ) (insert φ Γ)) φ :=
    .el (Set.mem_insert_of_mem (.box ψ) (Set.mem_insert φ Γ))
  have h_psi : ISLHProves (insert (.box ψ) (insert φ Γ)) ψ :=
    and_intro h_phi h_box_phi
  have h_imp_psi : ISLHProves (insert φ Γ) (.imp (.box ψ) ψ) :=
    insert_iff.mp h_psi
  have h_psi_from_phi : ISLHProves (insert φ Γ) ψ :=
    .mp h_imp_psi (.ax (.a11 ψ))
  have h_box_from_phi : ISLHProves (insert φ Γ) (.box φ) :=
    .mp h_psi_from_phi (.ax (.a7 φ (.box φ)))
  exact insert_iff.mp h_box_from_phi

/-- The Gödel–Löb axiom
$\Gamma \vdash_{\mathsf{iSLH}} \Box(\Box\varphi \to \varphi) \to \Box\varphi$ is derivable in
$\mathsf{iSLH}$. -/
theorem lob (Γ : Set (ISLFormula α)) (φ : ISLFormula α) :
    ISLHProves Γ (.imp (.box (.imp (.box φ) φ)) (.box φ)) :=
  .mp (.nec (.ax (.a11 φ))) (.ax (.a10 (.imp (.box φ) φ) φ))

/-- Admissibility of unrestricted necessitation in $\mathsf{iSLH}$: if
$\Gamma \vdash_{\mathsf{iSLH}} \varphi$, then $\Gamma \vdash_{\mathsf{iSLH}} \Box\varphi$. -/
theorem box {Γ : Set (ISLFormula α)} {φ : ISLFormula α}
    (h : ISLHProves Γ φ) : ISLHProves Γ (.box φ) :=
  .mp h (imp_box Γ φ)

end ISLHProves

/-- Variant of the generalised Hilbert calculus $\mathsf{iSLH}$ in which the rule $(\mathrm{Nec})$
applies under an arbitrary assumption set $\Gamma \vdash \varphi$ rather than
$\emptyset \vdash \varphi$. -/
inductive ISLHProvesUnrestrictedNec : Set (ISLFormula α) → ISLFormula α → Prop where
  /-- Rule $(\mathrm{Ax})$: any instance of an axiom $A_1$–$A_{11}$ is derivable from $\Gamma$. -/
  | ax {Γ : Set (ISLFormula α)} {φ : ISLFormula α} :
      IsAxiom φ → ISLHProvesUnrestrictedNec Γ φ
  /-- Rule $(\mathrm{El})$: any element $\varphi \in \Gamma$ is derivable from $\Gamma$. -/
  | el {Γ : Set (ISLFormula α)} {φ : ISLFormula α} :
      φ ∈ Γ → ISLHProvesUnrestrictedNec Γ φ
  /-- Unrestricted necessitation: if $\Gamma \vdash \varphi$, then $\Gamma \vdash \Box\varphi$. -/
  | nec {Γ : Set (ISLFormula α)} {φ : ISLFormula α} :
      ISLHProvesUnrestrictedNec Γ φ → ISLHProvesUnrestrictedNec Γ (.box φ)
  /-- Rule $(\mathrm{MP})$: modus ponens. -/
  | mp {Γ : Set (ISLFormula α)} {φ ψ : ISLFormula α} :
      ISLHProvesUnrestrictedNec Γ φ →
      ISLHProvesUnrestrictedNec Γ (.imp φ ψ) →
      ISLHProvesUnrestrictedNec Γ ψ

/-- Monotonicity of `ISLHProvesUnrestrictedNec` with respect to the assumption set. -/
theorem ISLHProvesUnrestrictedNec.mono {Γ Δ : Set (ISLFormula α)} {φ : ISLFormula α}
    (hsub : Γ ⊆ Δ) (h : ISLHProvesUnrestrictedNec Γ φ) :
    ISLHProvesUnrestrictedNec Δ φ := by
  induction h generalizing Δ with
  | ax hax => exact .ax hax
  | el hel => exact .el (hsub hel)
  | nec _ ih => exact .nec (ih hsub)
  | mp _ _ ih1 ih2 => exact .mp (ih1 hsub) (ih2 hsub)

/-- Equivalence of $\mathsf{iSLH}$ with its variant replacing the premise $\emptyset \vdash \varphi$
of $(\mathrm{Nec})$ by $\Gamma \vdash \varphi$. -/
theorem islhProves_iff_islhProvesUnrestrictedNec
    {Γ : Set (ISLFormula α)} {φ : ISLFormula α} :
    ISLHProves Γ φ ↔ ISLHProvesUnrestrictedNec Γ φ := by
  constructor
  · intro h
    induction h with
    | ax hax => exact .ax hax
    | el hel => exact .el hel
    | nec _ ih => exact .nec (ih.mono (Set.empty_subset _))
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  · intro h
    induction h with
    | ax hax => exact .ax hax
    | el hel => exact .el hel
    | nec _ ih => exact ih.box
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2

end ISLFormula

/-! ### Section 2.3: Kripke Semantics for $\mathsf{iSL}$ -/

/-- A Kripke model $\mathcal{M} = (W, \leq, R, I)$ for intuitionistic Strong Löb logic
$\mathsf{iSL}$ over propositional variables `α` and a non-empty world type `W`:
* $\leq$ is reflexive and transitive;
* $R$ is transitive and converse well-founded;
* $(\leq \circ R) \subseteq R$;
* $R \subseteq {\leq}$;
* valuation $I : \alpha \to \mathcal{P}(W)$ is persistent along $\leq$. -/
structure ISLKripkeModel (α : Type u) (W : Type w) [Nonempty W] where
  /-- Intuitionistic accessibility relation $\leq$ on worlds. -/
  le : W → W → Prop
  /-- Modal accessibility relation $R$ on worlds. -/
  rel : W → W → Prop
  /-- Valuation $I : \alpha \to \mathcal{P}(W)$ of propositional variables. -/
  val : α → Set W
  /-- Reflexivity of the intuitionistic relation $\leq$. -/
  le_refl : ∀ w, le w w
  /-- Transitivity of the intuitionistic relation $\leq$. -/
  le_trans : ∀ {w u v}, le w u → le u v → le w v
  /-- Transitivity of the modal relation $R$. -/
  rel_trans : ∀ {w u v}, rel w u → rel u v → rel w v
  /-- Converse well-foundedness of the modal relation $R$ (no infinite $R$-ascending chains
  $w_0 R w_1 R w_2 \cdots$). -/
  rel_converseWellFounded : WellFounded (fun v w ↦ rel w v)
  /-- Inclusion $(\leq \circ R) \subseteq R$: if $w \leq u$ and $u R v$, then $w R v$. -/
  le_comp_rel_sub : ∀ {w u v}, le w u → rel u v → rel w v
  /-- Inclusion $R \subseteq {\leq}$: if $w R v$, then $w \leq v$. -/
  rel_sub_le : ∀ {w v}, rel w v → le w v
  /-- Persistence of the valuation $I$ along $\leq$. -/
  val_persist : ∀ p {w v}, le w v → w ∈ val p → v ∈ val p

namespace ISLKripkeModel

variable {α : Type u} {W : Type w} [Nonempty W]

/-- Forcing relation $\mathcal{M}, w \Vdash \varphi$ for a Kripke model $\mathcal{M}$ of
$\mathsf{iSL}$ at world $w \in W$. -/
def Forces (M : ISLKripkeModel α W) (w : W) : ISLFormula α → Prop
  | .var p => w ∈ M.val p
  | .bot => False
  | .and φ ψ => M.Forces w φ ∧ M.Forces w ψ
  | .or φ ψ => M.Forces w φ ∨ M.Forces w ψ
  | .imp φ ψ => ∀ v, M.le w v → M.Forces v φ → M.Forces v ψ
  | .box φ => ∀ v, M.rel w v → M.Forces v φ

theorem forces_def (M : ISLKripkeModel α W) (w : W) (φ : ISLFormula α) :
    M.Forces w φ = match φ with
      | .var p => w ∈ M.val p
      | .bot => False
      | .and ψ χ => M.Forces w ψ ∧ M.Forces w χ
      | .or ψ χ => M.Forces w ψ ∨ M.Forces w χ
      | .imp ψ χ => ∀ v, M.le w v → M.Forces v ψ → M.Forces v χ
      | .box ψ => ∀ v, M.rel w v → M.Forces v ψ := by
  cases φ <;> rfl

@[simp, grind =]
theorem forces_var (M : ISLKripkeModel α W) (w : W) (p : α) :
    M.Forces w (.var p) ↔ w ∈ M.val p := Iff.rfl

@[simp, grind =]
theorem forces_bot (M : ISLKripkeModel α W) (w : W) :
    M.Forces w .bot ↔ False := Iff.rfl

@[simp, grind =]
theorem forces_and (M : ISLKripkeModel α W) (w : W) (φ ψ : ISLFormula α) :
    M.Forces w (.and φ ψ) ↔ M.Forces w φ ∧ M.Forces w ψ := Iff.rfl

@[simp, grind =]
theorem forces_or (M : ISLKripkeModel α W) (w : W) (φ ψ : ISLFormula α) :
    M.Forces w (.or φ ψ) ↔ M.Forces w φ ∨ M.Forces w ψ := Iff.rfl

@[simp, grind =]
theorem forces_imp (M : ISLKripkeModel α W) (w : W) (φ ψ : ISLFormula α) :
    M.Forces w (.imp φ ψ) ↔ ∀ v, M.le w v → M.Forces v φ → M.Forces v ψ := Iff.rfl

@[simp, grind =]
theorem forces_box (M : ISLKripkeModel α W) (w : W) (φ : ISLFormula α) :
    M.Forces w (.box φ) ↔ ∀ v, M.rel w v → M.Forces v φ := Iff.rfl

/-- Forcing of a set of formulas $\Gamma$: $\mathcal{M}, w \Vdash \Gamma$ holds iff
$\mathcal{M}, w \Vdash \varphi$ for every $\varphi \in \Gamma$. -/
def ForcesSet (M : ISLKripkeModel α W) (w : W) (Γ : Set (ISLFormula α)) : Prop :=
  ∀ φ ∈ Γ, M.Forces w φ

theorem forcesSet_def (M : ISLKripkeModel α W) (w : W) (Γ : Set (ISLFormula α)) :
    M.ForcesSet w Γ ↔ ∀ φ ∈ Γ, M.Forces w φ := Iff.rfl

@[simp]
theorem forcesSet_empty (M : ISLKripkeModel α W) (w : W) :
    M.ForcesSet w ∅ :=
  fun _ h ↦ False.elim h

@[simp, grind =]
theorem forcesSet_insert (M : ISLKripkeModel α W) (w : W)
    (φ : ISLFormula α) (Γ : Set (ISLFormula α)) :
    M.ForcesSet w (insert φ Γ) ↔ M.Forces w φ ∧ M.ForcesSet w Γ := by
  simp [ForcesSet]

@[simp, grind =]
theorem forcesSet_singleton (M : ISLKripkeModel α W) (w : W) (φ : ISLFormula α) :
    M.ForcesSet w {φ} ↔ M.Forces w φ :=
  forall_eq

@[simp, grind =]
theorem forcesSet_union (M : ISLKripkeModel α W) (w : W) (Γ Δ : Set (ISLFormula α)) :
    M.ForcesSet w (Γ ∪ Δ) ↔ M.ForcesSet w Γ ∧ M.ForcesSet w Δ := by
  simp only [ForcesSet, Set.mem_union, or_imp, forall_and]

/-- Forcing of a list context $\Gamma$: $\mathcal{M}, w \Vdash \Gamma$ holds iff
$\mathcal{M}, w \Vdash \varphi$ for every $\varphi \in \Gamma$. -/
def ForcesList (M : ISLKripkeModel α W) (w : W) (Γ : List (ISLFormula α)) : Prop :=
  ∀ φ ∈ Γ, M.Forces w φ

theorem forcesList_def (M : ISLKripkeModel α W) (w : W) (Γ : List (ISLFormula α)) :
    M.ForcesList w Γ ↔ ∀ φ ∈ Γ, M.Forces w φ := Iff.rfl

@[simp]
theorem forcesList_nil (M : ISLKripkeModel α W) (w : W) :
    M.ForcesList w [] := by
  intro _ h
  cases h

@[simp, grind =]
theorem forcesList_cons (M : ISLKripkeModel α W) (w : W)
    (φ : ISLFormula α) (Γ : List (ISLFormula α)) :
    M.ForcesList w (φ :: Γ) ↔ M.Forces w φ ∧ M.ForcesList w Γ :=
  List.forall_mem_cons

@[simp, grind =]
theorem forcesList_append (M : ISLKripkeModel α W) (w : W)
    (Γ Δ : List (ISLFormula α)) :
    M.ForcesList w (Γ ++ Δ) ↔ M.ForcesList w Γ ∧ M.ForcesList w Δ :=
  List.forall_mem_append

@[simp]
theorem forcesList_boxContext (M : ISLKripkeModel α W) (w : W)
    (Γ : List (ISLFormula α)) :
    M.ForcesList w (ISLFormula.boxContext Γ) ↔
      ∀ φ ∈ Γ, ∀ v, M.rel w v → M.Forces v φ := by
  simp [ForcesList, ISLFormula.boxContext]

@[simp]
theorem forcesSet_setOf_mem_iff_forcesList (M : ISLKripkeModel α W) (w : W)
    (Γ : List (ISLFormula α)) :
    M.ForcesSet w {ψ | ψ ∈ Γ} ↔ M.ForcesList w Γ := Iff.rfl

/-- Persistence of forcing along the intuitionistic accessibility relation $\leq$:
for any model $\mathcal{M}$, formula $\varphi$, and worlds $w, v \in W$, if $w \leq v$ and
$\mathcal{M}, w \Vdash \varphi$, then $\mathcal{M}, v \Vdash \varphi$. -/
theorem Forces.mono (M : ISLKripkeModel α W) {φ : ISLFormula α} {w v : W}
    (hle : M.le w v) (h : M.Forces w φ) : M.Forces v φ := by
  induction φ generalizing w v with
  | var p => exact M.val_persist p hle h
  | bot => exact False.elim h
  | and ψ χ ihψ ihχ => exact ⟨ihψ hle h.1, ihχ hle h.2⟩
  | or ψ χ ihψ ihχ =>
    rcases h with hψ | hχ
    · exact Or.inl (ihψ hle hψ)
    · exact Or.inr (ihχ hle hχ)
  | imp ψ χ _ _ =>
    intro u hvu hψ
    exact h u (M.le_trans hle hvu) hψ
  | box ψ _ =>
    intro u hru
    exact h u (M.le_comp_rel_sub hle hru)

/-- Persistence of set forcing along $\leq$. -/
theorem ForcesSet.mono (M : ISLKripkeModel α W) {Γ : Set (ISLFormula α)} {w v : W}
    (hle : M.le w v) (h : M.ForcesSet w Γ) : M.ForcesSet v Γ :=
  fun φ hφ ↦ (h φ hφ).mono M hle

/-- Persistence of list-context forcing along $\leq$. -/
theorem ForcesList.mono (M : ISLKripkeModel α W) {Γ : List (ISLFormula α)} {w v : W}
    (hle : M.le w v) (h : M.ForcesList w Γ) : M.ForcesList v Γ :=
  fun φ hφ ↦ (h φ hφ).mono M hle

/-- Every world $w$ of an $\mathsf{iSL}$ Kripke model satisfies the Strong Löb principle:
if $\mathcal{M}, w \Vdash \Box\varphi \to \varphi$, then $\mathcal{M}, w \Vdash \varphi$. -/
theorem forces_of_forces_imp_box (M : ISLKripkeModel α W) (φ : ISLFormula α) :
    ∀ w : W, M.Forces w (.imp (.box φ) φ) → M.Forces w φ := by
  intro w
  refine M.rel_converseWellFounded.induction
    (C := fun u ↦ M.Forces u (.imp (.box φ) φ) → M.Forces u φ) w ?_
  intro u ih hu
  apply hu u (M.le_refl u)
  intro z hrz
  exact ih z hrz (hu.mono M (M.rel_sub_le hrz))

end ISLKripkeModel

namespace ISLFormula

variable {α : Type u}

/-- Local semantic consequence $\Gamma \models \varphi$: for every non-empty world type $W$, every
$\mathsf{iSL}$ Kripke model $\mathcal{M}$ on $W$, and every world $w \in W$, if
$\mathcal{M}, w \Vdash \Gamma$ then $\mathcal{M}, w \Vdash \varphi$. -/
def LocalConseq (Γ : Set (ISLFormula α)) (φ : ISLFormula α) : Prop :=
  ∀ (W : Type u) [Nonempty W] (M : ISLKripkeModel α W) (w : W),
    M.ForcesSet w Γ → M.Forces w φ

theorem localConseq_def (Γ : Set (ISLFormula α)) (φ : ISLFormula α) :
    LocalConseq Γ φ ↔
      ∀ (W : Type u) [Nonempty W] (M : ISLKripkeModel α W) (w : W),
        M.ForcesSet w Γ → M.Forces w φ := Iff.rfl

/-- Local semantic consequence $\Gamma \models \varphi$ for a list context $\Gamma$. -/
def ListLocalConseq (Γ : List (ISLFormula α)) (φ : ISLFormula α) : Prop :=
  LocalConseq {ψ | ψ ∈ Γ} φ

theorem listLocalConseq_def (Γ : List (ISLFormula α)) (φ : ISLFormula α) :
    ListLocalConseq Γ φ = LocalConseq {ψ | ψ ∈ Γ} φ := rfl

@[simp]
theorem listLocalConseq_iff (Γ : List (ISLFormula α)) (φ : ISLFormula α) :
    ListLocalConseq Γ φ ↔
      ∀ (W : Type u) [Nonempty W] (M : ISLKripkeModel α W) (w : W),
        M.ForcesList w Γ → M.Forces w φ := Iff.rfl

/-- Every axiom instance $A_1$–$A_{11}$ of $\mathsf{iSLH}$ is forced at every world of every
$\mathsf{iSL}$ Kripke model. -/
theorem IsAxiom.forces {W : Type w} [Nonempty W] (M : ISLKripkeModel α W) (w : W)
    {φ : ISLFormula α} (h : φ.IsAxiom) : M.Forces w φ := by
  cases h with
  | a1 ψ χ =>
    intro v _ hψ u hvu _
    exact hψ.mono M hvu
  | a2 ψ χ δ =>
    intro v _ h1 u hvu h2 z huz hψ
    exact h1 z (M.le_trans hvu huz) hψ z (M.le_refl z) (h2 z huz hψ)
  | a3 ψ χ =>
    intro v _ hψ
    exact Or.inl hψ
  | a4 ψ χ =>
    intro v _ hχ
    exact Or.inr hχ
  | a5 ψ χ δ =>
    intro v _ h1 u hvu h2 z huz h3
    rcases h3 with hψ | hχ
    · exact h1 z (M.le_trans hvu huz) hψ
    · exact h2 z huz hχ
  | a6 ψ χ =>
    intro v _ h
    exact h.1
  | a7 ψ χ =>
    intro v _ h
    exact h.2
  | a8 ψ χ δ =>
    intro v _ h1 u hvu h2 z huz hψ
    exact ⟨h1 z (M.le_trans hvu huz) hψ, h2 z huz hψ⟩
  | a9 ψ =>
    intro _ _ hbot
    exact False.elim hbot
  | a10 ψ χ =>
    intro v _ h1 u hvu h2 z hrz
    exact h1 z (M.le_comp_rel_sub hvu hrz) z (M.le_refl z) (h2 z hrz)
  | a11 ψ =>
    intro v _ hv
    exact M.forces_of_forces_imp_box ψ v hv

/-- Soundness of the generalised Hilbert calculus $\mathsf{iSLH}$ on any $\mathsf{iSL}$ Kripke
model $\mathcal{M}$: if $\Gamma \vdash_{\mathsf{iSLH}} \varphi$ and $\mathcal{M}, w \Vdash \Gamma$,
then $\mathcal{M}, w \Vdash \varphi$. -/
theorem ISLHProves.forces {W : Type w} [Nonempty W] (M : ISLKripkeModel α W)
    {Γ : Set (ISLFormula α)} {φ : ISLFormula α}
    (h : ISLHProves Γ φ) {w : W} (hΓ : M.ForcesSet w Γ) : M.Forces w φ := by
  induction h generalizing w with
  | ax hax => exact hax.forces M w
  | el hel => exact hΓ _ hel
  | nec _ ih =>
    intro v _
    exact ih (M.forcesSet_empty v)
  | mp _ _ ih1 ih2 =>
    exact ih2 hΓ w (M.le_refl w) (ih1 hΓ)

/-- Soundness of $\mathsf{iSLH}$ with respect to local semantic consequence:
if $\Gamma \vdash_{\mathsf{iSLH}} \varphi$, then $\Gamma \models \varphi$. -/
theorem ISLHProves.localConseq {Γ : Set (ISLFormula α)} {φ : ISLFormula α}
    (h : ISLHProves Γ φ) : LocalConseq Γ φ :=
  fun _ _ M _ hΓ ↦ h.forces M hΓ

end ISLFormula

/-! ### Finite Frames and Concrete Non-Degenerate Two-World Model -/

namespace ISLKripkeModel

variable {α : Type u} {W : Type w}

/-- On a finite world type `W`, a transitive modal relation `R : W → W → Prop` is converse
well-founded if and only if it is irreflexive. -/
theorem converseWellFounded_iff_irrefl_of_finite [Finite W]
    {R : W → W → Prop} (htrans : ∀ {w u v}, R w u → R u v → R w v) :
    WellFounded (fun v w ↦ R w v) ↔ ∀ w, ¬ R w w := by
  constructor
  · intro hwf w hr
    exact Acc.recOn (hwf.apply w) (fun x _ ih hxx ↦ ih x hxx hxx) hr
  · intro hirr
    have hTrans : IsTrans W (fun v w ↦ R w v) := ⟨fun _ _ _ h1 h2 ↦ htrans h2 h1⟩
    have hIrrefl : Std.Irrefl (fun v w ↦ R w v) := ⟨hirr⟩
    exact Finite.wellFounded_of_trans_of_irrefl (fun v w ↦ R w v)

/-- Constructs an $\mathsf{iSL}$ Kripke model on a finite world type `W` from a transitive and
irreflexive modal relation `rel`, deriving converse well-foundedness automatically. -/
def ofFinite [Nonempty W] [Finite W]
    (le : W → W → Prop) (rel : W → W → Prop) (val : α → Set W)
    (le_refl : ∀ w, le w w)
    (le_trans : ∀ {w u v}, le w u → le u v → le w v)
    (rel_trans : ∀ {w u v}, rel w u → rel u v → rel w v)
    (rel_irrefl : ∀ w, ¬ rel w w)
    (le_comp_rel_sub : ∀ {w u v}, le w u → rel u v → rel w v)
    (rel_sub_le : ∀ {w v}, rel w v → le w v)
    (val_persist : ∀ p {w v}, le w v → w ∈ val p → v ∈ val p) :
    ISLKripkeModel α W where
  le := le
  rel := rel
  val := val
  le_refl := le_refl
  le_trans := le_trans
  rel_trans := rel_trans
  rel_converseWellFounded :=
    (converseWellFounded_iff_irrefl_of_finite @rel_trans).mpr rel_irrefl
  le_comp_rel_sub := le_comp_rel_sub
  rel_sub_le := rel_sub_le
  val_persist := val_persist

/-- Concrete non-degenerate two-world $\mathsf{iSL}$ Kripke model on `Bool` with worlds
`false < true`, intuitionistic order `b₁ ≤ b₂`, strict modal transition `b₁ < b₂`
(so `false` accesses `true` modally, whereas `true` is a modal dead end), and every propositional
variable true solely at `true`. -/
def twoWorldModel (α : Type u) : ISLKripkeModel α Bool :=
  ofFinite
    (le := fun b₁ b₂ ↦ b₁ ≤ b₂)
    (rel := fun b₁ b₂ ↦ b₁ < b₂)
    (val := fun _ ↦ {true})
    (le_refl := Bool.le_refl)
    (le_trans := fun h1 h2 ↦ Bool.le_trans h1 h2)
    (rel_trans := fun h1 h2 ↦ lt_trans h1 h2)
    (rel_irrefl := lt_irrefl)
    (le_comp_rel_sub := fun h1 h2 ↦ lt_of_le_of_lt h1 h2)
    (rel_sub_le := fun h ↦ le_of_lt h)
    (val_persist := by
      intro _ w v hle hw
      rw [Set.mem_singleton_iff] at hw ⊢
      subst hw
      exact top_unique hle)

/-- In `twoWorldModel α`, world `false` forces $\Box p$ but does not force $p$. -/
theorem twoWorldModel_forces_box_var_and_not_var (p : α) :
    (twoWorldModel α).Forces false (.box (.var p)) ∧
      ¬ (twoWorldModel α).Forces false (.var p) := by
  constructor
  · intro v hv
    cases v with
    | false => exact False.elim (lt_irrefl false hv)
    | true => simp [twoWorldModel, ofFinite]
  · simp [twoWorldModel, ofFinite]

end ISLKripkeModel

namespace ISLFormula

variable {α : Type u}

/-- Consistency of the generalised Hilbert calculus $\mathsf{iSLH}$: $\bot$ is not derivable from
the empty set of assumptions. -/
theorem not_islhProves_bot : ¬ ISLHProves (∅ : Set (ISLFormula α)) .bot := by
  intro h
  exact h.forces (ISLKripkeModel.twoWorldModel α)
    ((ISLKripkeModel.twoWorldModel α).forcesSet_empty false)

/-- The converse reflexion schema $\Box p \to p$ is not derivable in $\mathsf{iSLH}$, showing that
the modal operator $\Box$ is non-trivial in $\mathsf{iSL}$ despite the completeness axiom
$p \to \Box p$. -/
theorem not_islhProves_box_var_imp_var (p : α) :
    ¬ ISLHProves (∅ : Set (ISLFormula α)) (.imp (.box (.var p)) (.var p)) := by
  intro h
  have hforces := h.forces (ISLKripkeModel.twoWorldModel α)
    ((ISLKripkeModel.twoWorldModel α).forcesSet_empty false)
  have ⟨hbox, hnot⟩ := ISLKripkeModel.twoWorldModel_forces_box_var_and_not_var p
  exact hnot (hforces false ((ISLKripkeModel.twoWorldModel α).le_refl false) hbox)

end ISLFormula

end Papers.arxiv_2309_00486

end
