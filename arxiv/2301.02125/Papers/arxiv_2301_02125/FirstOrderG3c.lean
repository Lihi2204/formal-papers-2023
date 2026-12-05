module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v1,
   https://arxiv.org/abs/2301.02125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Finset.Dedup

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.List
import Mathlib.ModelTheory.Encoding

/-!
# First-Order Classical Logic and Sequent Calculus $\mathrm{G3c}$

Locally-nameless first-order formulas over Mathlib's `FirstOrder.Language`, Tarskian semantics
with a direct bridge to `FirstOrder.Language.BoundedFormula`, the structural-free sequent
calculus $\mathrm{G3c}$, soundness, completeness via a Schütte–Hintikka Herbrand construction,
admissible structural/cut rules, invertibility, and concrete separation witnesses from Section 3.1
of Gheorghiu and Pym, *Defining Logical Systems via Algebraic Constraints on Proofs*
(`arXiv:2301.02125v1`).

## Main declarations

- `BoundedMetaFormula`, `MetaFormula`, `FirstOrderSequent`, `BoundedMetaFormula.size`,
  `BoundedMetaFormula.freeVars`, `BoundedMetaFormula.freeVarsFinset`,
  `BoundedMetaFormula.IsSentence`.
- `BoundedMetaFormula.openTerm`, `BoundedMetaFormula.openZero`,
  `BoundedMetaFormula.closeVar`, `MetaFormula.allVar`, `MetaFormula.univClosure`,
  `BoundedMetaFormula.subst`, `BoundedMetaFormula.relabel`, `BoundedMetaFormula.toMathlib`.
- `BoundedMetaFormula.Realize`, `BoundedMetaFormula.realize_iff_toMathlib`,
  `BoundedMetaFormula.realize_congr_freeVars`, `MetaConsequence`.
- `sequentFreeVars`, `sequentFreeVarsFinset`, `G3cProves`, `G3cProves.sound_at`,
  `G3cProves.sound`, `G3cProves.of_metaConsequence`, `g3cProves_iff_metaConsequence`.
- Admissible rules: `G3cProves.weakL`, `G3cProves.weakR`, `G3cProves.weakL_add`,
  `G3cProves.weakR_add`, `G3cProves.weak_subset`, `G3cProves.contrL`, `G3cProves.contrR`,
  `G3cProves.cut`, `G3cProves.cutSame`, and invertibility lemmas (`G3cProves.inv_andL`,
  `G3cProves.inv_andR`, `G3cProves.inv_orL`, `G3cProves.inv_orR`, `G3cProves.inv_impL`,
  `G3cProves.inv_impR`, `G3cProves.inv_allR`, `G3cProves.inv_exL`).
- Non-vacuity and separation witnesses over `sampleLang`.

## Source correspondence

- `main.tex`:
  `BoundedMetaFormula`, `MetaFormula`, `BoundedMetaFormula.freeVars`,
  `BoundedMetaFormula.openTerm`, `BoundedMetaFormula.openZero`, `BoundedMetaFormula.subst`.
- `main.tex`: `FirstOrderSequent`.
- `main.tex`: `G3cProves`,
  `sequentFreeVars`.
- `main.tex`:
  `g3cProves_iff_metaConsequence`.
- `main.tex`:
  `BoundedMetaFormula.Realize`, `MetaConsequence`, `G3cProves.sound`,
  `G3cProves.of_metaConsequence`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2301_02125
universe u v w
open FirstOrder Language Structure

/-! ### Locally-Nameless First-Order Syntax -/

/-- Locally-nameless first-order meta-formulas over `L` with free variables in `V` and `k`
in-scope bound variables indexed by `Fin k` (`Fin.last` is the innermost quantifier). -/
inductive BoundedMetaFormula (L : Language.{u, v}) (V : Type w) : ℕ → Type (max u v w)
  /-- Atomic relational formula $R(t_1, \dots, t_n)$. -/
  | atom {k n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term (V ⊕ Fin k)) : BoundedMetaFormula L V k
  /-- Falsum $\bot$. -/
  | bot {k : ℕ} : BoundedMetaFormula L V k
  /-- Conjunction $\varphi \wedge \psi$. -/
  | and {k : ℕ} (φ ψ : BoundedMetaFormula L V k) : BoundedMetaFormula L V k
  /-- Disjunction $\varphi \vee \psi$. -/
  | or {k : ℕ} (φ ψ : BoundedMetaFormula L V k) : BoundedMetaFormula L V k
  /-- Implication $\varphi \Rightarrow \psi$. -/
  | imp {k : ℕ} (φ ψ : BoundedMetaFormula L V k) : BoundedMetaFormula L V k
  /-- Universal quantification $\forall x\, \varphi$. -/
  | all {k : ℕ} (φ : BoundedMetaFormula L V (k + 1)) : BoundedMetaFormula L V k
  /-- Existential quantification $\exists x\, \varphi$. -/
  | ex {k : ℕ} (φ : BoundedMetaFormula L V (k + 1)) : BoundedMetaFormula L V k

/-- First-order meta-formulas over `L` and free-variable type `V` with no dangling bound vars. -/
abbrev MetaFormula (L : Language.{u, v}) (V : Type w) : Type (max u v w) := BoundedMetaFormula L V 0
/-- A first-order sequent $\Gamma \triangleright \Delta$ of multisets of meta-formulas. -/
abbrev FirstOrderSequent (L : Language.{u, v}) (V : Type w) : Type (max u v w) :=
  Multiset (MetaFormula L V) × Multiset (MetaFormula L V)
section Syntax
variable {L : Language.{u, v}} {V : Type w} {W : Type*}

/-- `BoundedMetaFormula L V k` is inhabited by falsum. -/
instance BoundedMetaFormula.instInhabited {k : ℕ} : Inhabited (BoundedMetaFormula L V k) := ⟨.bot⟩

/-- Set of all variables occurring in a term `t : L.Term α`. -/
@[simp] def termVars {α : Type*} : L.Term α → Set α
  | .var a => {a}
  | .func _ ts => ⋃ i, termVars (ts i)
@[simp] theorem coe_varFinset_eq_termVars {α : Type*} [DecidableEq α] (t : L.Term α) :
    (t.varFinset : Set α) = termVars t := by
  induction t with | var _ => simp | func _ _ ih => ext x; simp [ih]

/-- Set of left-summand (free) variables occurring in a term `t : L.Term (α ⊕ β)`. -/
@[simp] def termFreeVars {α β : Type*} : L.Term (α ⊕ β) → Set α
  | .var (Sum.inl a) => {a}
  | .var (Sum.inr _) => ∅
  | .func _ ts => ⋃ i, termFreeVars (ts i)
@[simp] theorem termFreeVars_relabel_inl {α β : Type*} (t : L.Term α) :
    termFreeVars (t.relabel (Sum.inl : α → α ⊕ β)) = termVars t := by
  induction t with | var _ => simp | func _ _ ih => ext x; simp [ih]
@[simp] theorem coe_varFinsetLeft_eq_termFreeVars {α β : Type*} [DecidableEq α]
    (t : L.Term (α ⊕ β)) : (t.varFinsetLeft : Set α) = termFreeVars t := by
  induction t with | var x => cases x <;> simp | func _ _ ih => ext a; simp [ih]
namespace BoundedMetaFormula
/-- Syntactic size (number of formula constructors) of a bounded meta-formula. -/
@[simp] def size : ∀ {k : ℕ}, BoundedMetaFormula L V k → ℕ
  | _, .atom _ _ | _, .bot => 1
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => φ.size + ψ.size + 1
  | _, .all φ | _, .ex φ => φ.size + 1
/-- Every bounded meta-formula has strictly positive syntactic size. -/
theorem size_pos {k : ℕ} (φ : BoundedMetaFormula L V k) : 0 < φ.size := by cases φ <;> simp

/-- Set of free variables in `V` occurring in a bounded meta-formula. -/
def freeVars : ∀ {k : ℕ}, BoundedMetaFormula L V k → Set V
  | _, .atom _ ts => ⋃ i, termFreeVars (ts i)
  | _, .bot => ∅
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | _, .all φ | _, .ex φ => φ.freeVars
@[simp, grind =] theorem freeVars_atom {k n : ℕ} (R : L.Relations n)
    (ts : Fin n → L.Term (V ⊕ Fin k)) : (atom R ts).freeVars = ⋃ i, termFreeVars (ts i) := rfl
@[simp, grind =] theorem freeVars_bot {k : ℕ} : (bot : BoundedMetaFormula L V k).freeVars = ∅ := rfl
@[simp, grind =] theorem freeVars_and {k : ℕ} (φ ψ : BoundedMetaFormula L V k) :
    (and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] theorem freeVars_or {k : ℕ} (φ ψ : BoundedMetaFormula L V k) :
    (or φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] theorem freeVars_imp {k : ℕ} (φ ψ : BoundedMetaFormula L V k) :
    (imp φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] theorem freeVars_all {k : ℕ} (φ : BoundedMetaFormula L V (k + 1)) :
    (all φ).freeVars = φ.freeVars := rfl
@[simp, grind =] theorem freeVars_ex {k : ℕ} (φ : BoundedMetaFormula L V (k + 1)) :
    (ex φ).freeVars = φ.freeVars := rfl

/-- `Finset` of free variables in `V` occurring in a bounded meta-formula. -/
@[simp] def freeVarsFinset [DecidableEq V] : ∀ {k : ℕ}, BoundedMetaFormula L V k → Finset V
  | _, .atom _ ts => Finset.univ.biUnion fun i => (ts i).varFinsetLeft
  | _, .bot => ∅
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => φ.freeVarsFinset ∪ ψ.freeVarsFinset
  | _, .all φ | _, .ex φ => φ.freeVarsFinset
@[simp] theorem coe_freeVarsFinset [DecidableEq V] {k : ℕ} (φ : BoundedMetaFormula L V k) :
    (φ.freeVarsFinset : Set V) = φ.freeVars := by
  induction φ with
  | atom => ext x; simp | bot => simp
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => simp [ih1, ih2]
  | all _ ih | ex _ ih => simp [ih]

/-- A meta-formula is a sentence when it has no free variables. -/
def IsSentence (φ : BoundedMetaFormula L V 0) : Prop := φ.freeVars = ∅
/-- Characterization of `BoundedMetaFormula.IsSentence`. -/
theorem isSentence_iff (φ : BoundedMetaFormula L V 0) : φ.IsSentence ↔ φ.freeVars = ∅ := Iff.rfl

/-- Lifts a simultaneous free/bound variable substitution across a quantifier binder. -/
def liftSubstMap {k k' : ℕ} (ρ : V ⊕ Fin k → L.Term (W ⊕ Fin k')) :
    V ⊕ Fin (k + 1) → L.Term (W ⊕ Fin (k' + 1))
  | Sum.inl y => (ρ (Sum.inl y)).relabel (Sum.map id Fin.castSucc)
  | Sum.inr j => Fin.lastCases (.var (Sum.inr (Fin.last k')))
      (fun i => (ρ (Sum.inr i)).relabel (Sum.map id Fin.castSucc)) j
@[simp] theorem liftSubstMap_inl {k k' : ℕ} (ρ : V ⊕ Fin k → L.Term (W ⊕ Fin k')) (y : V) :
    liftSubstMap ρ (Sum.inl y) = (ρ (Sum.inl y)).relabel (Sum.map id Fin.castSucc) := rfl
@[simp] theorem liftSubstMap_inr_last {k k' : ℕ} (ρ : V ⊕ Fin k → L.Term (W ⊕ Fin k')) :
    liftSubstMap ρ (Sum.inr (Fin.last k)) = .var (Sum.inr (Fin.last k')) := by simp [liftSubstMap]
@[simp] theorem liftSubstMap_inr_castSucc {k k' : ℕ}
    (ρ : V ⊕ Fin k → L.Term (W ⊕ Fin k')) (i : Fin k) :
    liftSubstMap ρ (Sum.inr i.castSucc) = (ρ (Sum.inr i)).relabel (Sum.map id Fin.castSucc) := by
  simp [liftSubstMap]

/-- Simultaneous substitution of both free and bound variables in a bounded meta-formula. -/
def substAll : ∀ {k k' : ℕ}, (V ⊕ Fin k → L.Term (W ⊕ Fin k')) →
    BoundedMetaFormula L V k → BoundedMetaFormula L W k'
  | _, _, ρ, .atom R ts => .atom R (fun i => (ts i).subst ρ)
  | _, _, _, .bot => .bot
  | _, _, ρ, .and φ ψ => .and (substAll ρ φ) (substAll ρ ψ)
  | _, _, ρ, .or φ ψ => .or (substAll ρ φ) (substAll ρ ψ)
  | _, _, ρ, .imp φ ψ => .imp (substAll ρ φ) (substAll ρ ψ)
  | _, _, ρ, .all φ => .all (substAll (liftSubstMap ρ) φ)
  | _, _, ρ, .ex φ => .ex (substAll (liftSubstMap ρ) φ)
theorem substAll_atom {k k' n : ℕ} (ρ : V ⊕ Fin k → L.Term (W ⊕ Fin k')) (R : L.Relations n)
    (ts : Fin n → L.Term (V ⊕ Fin k)) :
    substAll ρ (.atom R ts) = .atom R (fun i => (ts i).subst ρ) := rfl
theorem substAll_and {k k' : ℕ} (ρ : V ⊕ Fin k → L.Term (W ⊕ Fin k'))
    (φ ψ : BoundedMetaFormula L V k) : substAll ρ (.and φ ψ) = .and (substAll ρ φ) (substAll ρ ψ) :=
  rfl
theorem substAll_imp {k k' : ℕ} (ρ : V ⊕ Fin k → L.Term (W ⊕ Fin k'))
    (φ ψ : BoundedMetaFormula L V k) : substAll ρ (.imp φ ψ) = .imp (substAll ρ φ) (substAll ρ ψ) :=
  rfl
theorem substAll_all {k k' : ℕ} (ρ : V ⊕ Fin k → L.Term (W ⊕ Fin k'))
    (φ : BoundedMetaFormula L V (k + 1)) :
    substAll ρ (.all φ) = .all (substAll (liftSubstMap ρ) φ) := rfl
private theorem term_subst_relabel {α β γ : Type*} (t : L.Term α) (f : α → β) (g : β → L.Term γ) :
    (t.relabel f).subst g = t.subst (g ∘ f) := by
  induction t with | var _ => rfl | func _ _ ih => simp [ih]
private theorem term_relabel_subst {α β γ : Type*} (t : L.Term α) (g : α → L.Term β) (f : β → γ) :
    (t.subst g).relabel f = t.subst (Term.relabel f ∘ g) := by
  induction t with | var _ => rfl | func _ _ ih => simp [ih]
private theorem term_subst_var {α : Type*} (t : L.Term α) : t.subst Term.var = t := by
  induction t with | var _ => rfl | func _ _ ih => simp [ih]
private theorem term_subst_subst {α β γ : Type*} (t : L.Term α) (f : α → L.Term β)
    (g : β → L.Term γ) : (t.subst f).subst g = t.subst (fun a => (f a).subst g) := by
  induction t with | var _ => rfl | func _ _ ih => simp [ih]
private theorem liftSubstMap_var {k : ℕ} :
    liftSubstMap (Term.var : V ⊕ Fin k → L.Term (V ⊕ Fin k)) = Term.var := by
  ext x; rcases x with y | j; · simp
  cases j using Fin.lastCases <;> simp
private theorem liftSubstMap_comp {X : Type*} {k k' k'' : ℕ}
    (ρ₁ : V ⊕ Fin k → L.Term (W ⊕ Fin k')) (ρ₂ : W ⊕ Fin k' → L.Term (X ⊕ Fin k'')) :
    (fun z => (liftSubstMap ρ₁ z).subst (liftSubstMap ρ₂)) =
      liftSubstMap (fun z => (ρ₁ z).subst ρ₂) := by
  ext z; rcases z with y | j
  · simp only [liftSubstMap_inl, term_subst_relabel, term_relabel_subst]
    congr 1; ext w; rcases w with u | i <;> simp
  · cases j using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [liftSubstMap_inr_castSucc, term_subst_relabel, term_relabel_subst]
      congr 1; ext w; rcases w with u | i' <;> simp
private theorem substAll_var {k : ℕ} (φ : BoundedMetaFormula L V k) : substAll Term.var φ = φ := by
  induction φ with
  | atom => simp [substAll, term_subst_var] | bot => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => simp [substAll, ih1, ih2]
  | all _ ih | ex _ ih => simp [substAll, liftSubstMap_var, ih]
private theorem substAll_substAll {X : Type*} {k k' k'' : ℕ} (φ : BoundedMetaFormula L V k)
    (ρ₁ : V ⊕ Fin k → L.Term (W ⊕ Fin k')) (ρ₂ : W ⊕ Fin k' → L.Term (X ⊕ Fin k'')) :
    substAll ρ₂ (substAll ρ₁ φ) = substAll (fun z => (ρ₁ z).subst ρ₂) φ := by
  induction φ generalizing k' k'' with
  | atom => simp [substAll, term_subst_subst] | bot => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => simp [substAll, ih1, ih2]
  | all _ ih | ex _ ih => simp [substAll, ih, liftSubstMap_comp]
private theorem size_substAll {k k' : ℕ} (ρ : V ⊕ Fin k → L.Term (W ⊕ Fin k'))
    (φ : BoundedMetaFormula L V k) : (substAll ρ φ).size = φ.size := by
  induction φ generalizing k' with
  | atom | bot => simp [substAll] | all _ ih | ex _ ih => simp [substAll, ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => simp [substAll, ih1, ih2]
private theorem termFreeVars_subst_subset {α β γ δ : Type*} (t : L.Term (α ⊕ β))
    (ρ : α ⊕ β → L.Term (γ ⊕ δ)) : termFreeVars (t.subst ρ) ⊆
      (⋃ a ∈ termFreeVars t, termFreeVars (ρ (Sum.inl a))) ∪
        (⋃ b, termFreeVars (ρ (Sum.inr b))) := by
  induction t with
  | var x => rcases x with a | b
             · intro u hu; left; simpa using hu
             · intro u hu; right; exact Set.mem_iUnion.mpr ⟨b, hu⟩
  | func _ ts ih =>
    intro u hu; simp only [Term.subst, termFreeVars, Set.mem_iUnion] at hu
    rcases hu with ⟨i, hi⟩; rcases ih i hi with h | h
    · left; simp only [Set.mem_iUnion, termFreeVars, exists_prop] at h ⊢
      rcases h with ⟨a, ha, hau⟩; exact ⟨a, ⟨i, ha⟩, hau⟩
    · right; exact h
private theorem termFreeVars_relabel_map_castSucc {α : Type*} {k : ℕ} (t : L.Term (α ⊕ Fin k)) :
    termFreeVars (t.relabel (Sum.map id (Fin.castSucc : Fin k → Fin (k + 1)))) =
      termFreeVars t := by
  induction t with | var x => rcases x with a | i <;> simp | func _ _ ih => ext a; simp [ih]
private theorem freeVars_substAll_subset {k k' : ℕ} (ρ : V ⊕ Fin k → L.Term (W ⊕ Fin k'))
    (φ : BoundedMetaFormula L V k) : (substAll ρ φ).freeVars ⊆
      (⋃ x ∈ φ.freeVars, termFreeVars (ρ (Sum.inl x))) ∪
        (⋃ i, termFreeVars (ρ (Sum.inr i))) := by
  induction φ generalizing k' with
  | atom _ ts =>
    intro y hy; simp only [substAll, freeVars_atom, Set.mem_iUnion] at hy
    rcases hy with ⟨j, hj⟩; rcases termFreeVars_subst_subset (ts j) ρ hj with h | h
    · left; simp only [freeVars_atom, Set.mem_iUnion, exists_prop] at h ⊢
      rcases h with ⟨x, hx, hxy⟩; exact ⟨x, ⟨j, hx⟩, hxy⟩
    · right; exact h
  | bot => simp [substAll]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    intro y hy; rcases (Set.mem_union _ _ _).mp hy with h | h
    · rcases ih1 ρ h with h' | h'
      · left; simp only [Set.mem_iUnion, exists_prop] at h' ⊢
        rcases h' with ⟨x, hx, hxy⟩; exact ⟨x, Or.inl hx, hxy⟩
      · exact Or.inr h'
    · rcases ih2 ρ h with h' | h'
      · left; simp only [Set.mem_iUnion, exists_prop] at h' ⊢
        rcases h' with ⟨x, hx, hxy⟩; exact ⟨x, Or.inr hx, hxy⟩
      · exact Or.inr h'
  | all _ ih | ex _ ih =>
    intro y hy; rcases ih (liftSubstMap ρ) hy with h | h
    · left; simpa [termFreeVars_relabel_map_castSucc] using h
    · right; simp only [Set.mem_iUnion] at h ⊢; rcases h with ⟨j, hj⟩
      cases j using Fin.lastCases with
      | last => simp at hj
      | cast i => simp only [liftSubstMap_inr_castSucc, termFreeVars_relabel_map_castSucc] at hj
                  exact ⟨i, hj⟩

/-- Opens the innermost bound variable `Fin.last k` of `φ` with the term `t`. -/
def openTerm {k : ℕ} (φ : BoundedMetaFormula L V (k + 1)) (t : L.Term (V ⊕ Fin k)) :
    BoundedMetaFormula L V k :=
  substAll (Sum.elim (.var ∘ Sum.inl) (Fin.snoc (.var ∘ Sum.inr) t)) φ
theorem openTerm_def {k : ℕ} (φ : BoundedMetaFormula L V (k + 1)) (t : L.Term (V ⊕ Fin k)) :
    φ.openTerm t = substAll (Sum.elim (.var ∘ Sum.inl) (Fin.snoc (.var ∘ Sum.inr) t)) φ := rfl
@[simp] theorem size_openTerm {k : ℕ} (φ : BoundedMetaFormula L V (k + 1))
    (t : L.Term (V ⊕ Fin k)) : (φ.openTerm t).size = φ.size := size_substAll _ φ
/-- Free variables of `φ.openTerm t` are contained in those of `φ` and `t`. -/
theorem freeVars_openTerm_subset {k : ℕ} (φ : BoundedMetaFormula L V (k + 1))
    (t : L.Term (V ⊕ Fin k)) : (φ.openTerm t).freeVars ⊆ φ.freeVars ∪ termFreeVars t := by
  intro x hx; rcases freeVars_substAll_subset _ φ hx with h | h
  · left; simp only [Sum.elim_inl, Function.comp_apply, termFreeVars, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop] at h
    rcases h with ⟨i, hi, rfl⟩; exact hi
  · right; simp only [Sum.elim_inr, Set.mem_iUnion] at h; rcases h with ⟨j, hj⟩
    cases j using Fin.lastCases with | last => simpa using hj | cast _ => simp at hj

/-- Opens the single bound variable of `φ : BoundedMetaFormula L V 1` with `t : L.Term V`. -/
def openZero (φ : BoundedMetaFormula L V 1) (t : L.Term V) : BoundedMetaFormula L V 0 :=
  φ.openTerm (t.relabel Sum.inl)
theorem openZero_def (φ : BoundedMetaFormula L V 1) (t : L.Term V) :
    φ.openZero t = φ.openTerm (t.relabel Sum.inl) := rfl
@[simp] theorem size_openZero (φ : BoundedMetaFormula L V 1) (t : L.Term V) :
    (φ.openZero t).size = φ.size := size_openTerm φ (t.relabel Sum.inl)
/-- Free variables of `φ.openZero t` are contained in those of `φ` and `t`. -/
theorem freeVars_openZero_subset (φ : BoundedMetaFormula L V 1) (t : L.Term V) :
    (φ.openZero t).freeVars ⊆ φ.freeVars ∪ termVars t := by
  simpa [openZero] using freeVars_openTerm_subset φ (t.relabel Sum.inl)

/-- Closes all occurrences of free variable `x` by binding them to `Fin.last k`. -/
def closeVar [DecidableEq V] {k : ℕ} (x : V) (φ : BoundedMetaFormula L V k) :
    BoundedMetaFormula L V (k + 1) :=
  substAll (Sum.elim
    (fun y => if y = x then .var (Sum.inr (Fin.last k)) else .var (Sum.inl y))
    (.var ∘ Sum.inr ∘ Fin.castSucc)) φ
theorem closeVar_def [DecidableEq V] {k : ℕ} (x : V) (φ : BoundedMetaFormula L V k) :
    φ.closeVar x = substAll (Sum.elim
      (fun y => if y = x then .var (Sum.inr (Fin.last k)) else .var (Sum.inl y))
      (.var ∘ Sum.inr ∘ Fin.castSucc)) φ := rfl
@[simp] theorem size_closeVar [DecidableEq V] {k : ℕ} (x : V) (φ : BoundedMetaFormula L V k) :
    (φ.closeVar x).size = φ.size := size_substAll _ φ
/-- Free variables of `φ.closeVar x` are contained in `φ.freeVars \ {x}`. -/
theorem freeVars_closeVar_subset [DecidableEq V] {k : ℕ} (x : V) (φ : BoundedMetaFormula L V k) :
    (φ.closeVar x).freeVars ⊆ φ.freeVars \ {x} := by
  intro y hy; rcases freeVars_substAll_subset _ φ hy with h | h
  · simp only [Sum.elim_inl, Set.mem_iUnion, exists_prop] at h
    rcases h with ⟨z, hz, hyz⟩; by_cases hzx : z = x
    · simp [hzx] at hyz
    · simp only [hzx, ↓reduceIte, termFreeVars, Set.mem_singleton_iff] at hyz
      subst hyz; exact ⟨hz, hzx⟩
  · simp at h
private theorem substAll_closeVar_openZero [DecidableEq V] (x : V)
    (φ : BoundedMetaFormula L V 0) (t : L.Term V) :
    (φ.closeVar x).openZero t =
      substAll (Sum.elim (fun y => if y = x then t.relabel Sum.inl else .var (Sum.inl y))
        (Fin.elim0 ·)) φ := by
  rw [openZero, openTerm, closeVar, substAll_substAll]; congr 1; ext z; rcases z with y | i
  · by_cases hy : y = x
    · simp only [hy, ↓reduceIte, Sum.elim_inl, Term.subst, Sum.elim_inr, Fin.snoc_last]
    · simp [hy]
  · exact Fin.elim0 i

/-- Free-variable substitution `σ : V → L.Term V` in a bounded meta-formula. -/
def subst {k : ℕ} (σ : V → L.Term V) (φ : BoundedMetaFormula L V k) : BoundedMetaFormula L V k :=
  substAll (Sum.elim (Term.relabel Sum.inl ∘ σ) (.var ∘ Sum.inr)) φ
theorem subst_def {k : ℕ} (σ : V → L.Term V) (φ : BoundedMetaFormula L V k) :
    φ.subst σ = substAll (Sum.elim (Term.relabel Sum.inl ∘ σ) (.var ∘ Sum.inr)) φ := rfl
private theorem liftSubstMap_subst {k : ℕ} (σ : V → L.Term V) :
    liftSubstMap (Sum.elim (Term.relabel Sum.inl ∘ σ)
      (.var ∘ Sum.inr : Fin k → L.Term (V ⊕ Fin k))) =
      Sum.elim (Term.relabel Sum.inl ∘ σ) (.var ∘ Sum.inr) := by
  ext z; rcases z with y | j
  · simp only [liftSubstMap_inl, Sum.elim_inl, Function.comp_apply, Term.relabel_relabel]; rfl
  · cases j using Fin.lastCases <;> simp
@[simp] theorem subst_atom {k n : ℕ} (σ : V → L.Term V) (R : L.Relations n)
    (ts : Fin n → L.Term (V ⊕ Fin k)) : (atom R ts).subst σ =
      .atom R (fun i => (ts i).subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (.var ∘ Sum.inr))) := rfl
@[simp] theorem subst_bot {k : ℕ} (σ : V → L.Term V) :
    (bot : BoundedMetaFormula L V k).subst σ = .bot := rfl
@[simp] theorem subst_and {k : ℕ} (σ : V → L.Term V) (φ ψ : BoundedMetaFormula L V k) :
    (and φ ψ).subst σ = .and (φ.subst σ) (ψ.subst σ) := rfl
@[simp] theorem subst_or {k : ℕ} (σ : V → L.Term V) (φ ψ : BoundedMetaFormula L V k) :
    (or φ ψ).subst σ = .or (φ.subst σ) (ψ.subst σ) := rfl
@[simp] theorem subst_imp {k : ℕ} (σ : V → L.Term V) (φ ψ : BoundedMetaFormula L V k) :
    (imp φ ψ).subst σ = .imp (φ.subst σ) (ψ.subst σ) := rfl
@[simp] theorem subst_all {k : ℕ} (σ : V → L.Term V) (φ : BoundedMetaFormula L V (k + 1)) :
    (all φ).subst σ = .all (φ.subst σ) := by simp only [subst, substAll, liftSubstMap_subst]
@[simp] theorem subst_ex {k : ℕ} (σ : V → L.Term V) (φ : BoundedMetaFormula L V (k + 1)) :
    (ex φ).subst σ = .ex (φ.subst σ) := by simp only [subst, substAll, liftSubstMap_subst]
@[simp] theorem size_subst {k : ℕ} (σ : V → L.Term V) (φ : BoundedMetaFormula L V k) :
    (φ.subst σ).size = φ.size := size_substAll _ φ

/-- Opening the variable closed by `closeVar` performs single-variable substitution. -/
theorem openZero_closeVar [DecidableEq V] (x : V) (φ : BoundedMetaFormula L V 0) (t : L.Term V) :
    (φ.closeVar x).openZero t = φ.subst (fun y => if y = x then t else .var y) := by
  rw [substAll_closeVar_openZero, subst]; congr 1; ext z; rcases z with y | i
  · by_cases hy : y = x <;> simp [hy]
  · exact Fin.elim0 i
/-- Opening a closed variable with itself recovers the original formula. -/
theorem openZero_closeVar_var [DecidableEq V] (x : V) (φ : BoundedMetaFormula L V 0) :
    (φ.closeVar x).openZero (.var x) = φ := by
  rw [substAll_closeVar_openZero]
  have hmap :
      (Sum.elim (fun y => if y = x then (.var x : L.Term V).relabel Sum.inl else .var (Sum.inl y))
        (Fin.elim0 ·) : V ⊕ Fin 0 → L.Term (V ⊕ Fin 0)) = Term.var := by
    ext z; rcases z with y | i
    · by_cases hy : y = x <;> simp [hy]
    · exact Fin.elim0 i
  rw [hmap, substAll_var]

/-- Renaming of free variables `f : V → W` in a bounded meta-formula. -/
def relabel (f : V → W) : ∀ {k : ℕ}, BoundedMetaFormula L V k → BoundedMetaFormula L W k
  | _, φ => substAll (Sum.elim (.var ∘ Sum.inl ∘ f) (.var ∘ Sum.inr)) φ
theorem relabel_def (f : V → W) {k : ℕ} (φ : BoundedMetaFormula L V k) :
    φ.relabel f = substAll (Sum.elim (.var ∘ Sum.inl ∘ f) (.var ∘ Sum.inr)) φ := rfl
private theorem liftSubstMap_relabel (f : V → W) {k : ℕ} :
    liftSubstMap (Sum.elim (.var ∘ Sum.inl ∘ f)
      (.var ∘ Sum.inr : Fin k → L.Term (W ⊕ Fin k))) =
      Sum.elim (.var ∘ Sum.inl ∘ f) (.var ∘ Sum.inr) := by
  ext z; rcases z with y | j
  · simp
  · cases j using Fin.lastCases <;> simp
@[simp] theorem relabel_atom (f : V → W) {k n : ℕ} (R : L.Relations n)
    (ts : Fin n → L.Term (V ⊕ Fin k)) :
    (atom R ts).relabel f = .atom R (fun i => (ts i).relabel (Sum.map f id)) := by
  simp only [relabel, substAll]; congr 1; ext i
  induction ts i with | var x => rcases x with y | j <;> simp | func _ _ ih => simp [ih]
@[simp] theorem relabel_bot (f : V → W) {k : ℕ} :
    (bot : BoundedMetaFormula L V k).relabel f = .bot := rfl
@[simp] theorem relabel_and (f : V → W) {k : ℕ} (φ ψ : BoundedMetaFormula L V k) :
    (and φ ψ).relabel f = .and (φ.relabel f) (ψ.relabel f) := rfl
@[simp] theorem relabel_or (f : V → W) {k : ℕ} (φ ψ : BoundedMetaFormula L V k) :
    (or φ ψ).relabel f = .or (φ.relabel f) (ψ.relabel f) := rfl
@[simp] theorem relabel_imp (f : V → W) {k : ℕ} (φ ψ : BoundedMetaFormula L V k) :
    (imp φ ψ).relabel f = .imp (φ.relabel f) (ψ.relabel f) := rfl
@[simp] theorem relabel_all (f : V → W) {k : ℕ} (φ : BoundedMetaFormula L V (k + 1)) :
    (all φ).relabel f = .all (φ.relabel f) := by simp only [relabel, substAll, liftSubstMap_relabel]
@[simp] theorem relabel_ex (f : V → W) {k : ℕ} (φ : BoundedMetaFormula L V (k + 1)) :
    (ex φ).relabel f = .ex (φ.relabel f) := by simp only [relabel, substAll, liftSubstMap_relabel]
@[simp] theorem size_relabel (f : V → W) {k : ℕ} (φ : BoundedMetaFormula L V k) :
    (φ.relabel f).size = φ.size := size_substAll _ φ
@[simp] theorem relabel_id {k : ℕ} (φ : BoundedMetaFormula L V k) : φ.relabel id = φ := by
  have h : (Sum.elim (.var ∘ Sum.inl ∘ (id : V → V))
      (.var ∘ Sum.inr : Fin k → L.Term (V ⊕ Fin k))) = Term.var := by
    ext x; rcases x with y | j <;> rfl
  rw [relabel, h, substAll_var]

/-- Translates a bounded meta-formula into Mathlib's `FirstOrder.Language.BoundedFormula`. -/
def toMathlib : ∀ {k : ℕ}, BoundedMetaFormula L V k → L.BoundedFormula V k
  | _, .atom R ts => .rel R ts
  | _, .bot => .falsum
  | _, .and φ ψ => φ.toMathlib ⊓ ψ.toMathlib
  | _, .or φ ψ => φ.toMathlib ⊔ ψ.toMathlib
  | _, .imp φ ψ => φ.toMathlib.imp ψ.toMathlib
  | _, .all φ => φ.toMathlib.all
  | _, .ex φ => φ.toMathlib.ex
private noncomputable def encodeBounded [Countable (Σ n, L.Functions n)]
    [Countable (Σ n, L.Relations n)] [Countable V] : ∀ {k : ℕ}, BoundedMetaFormula L V k → ℕ
  | k, .atom R ts =>
      let eR := Classical.choose (Countable.exists_injective_nat (Σ n, L.Relations n))
      let eT := Classical.choose (Countable.exists_injective_nat (L.Term (V ⊕ Fin k)))
      let eL := Classical.choose (Countable.exists_injective_nat (List ℕ))
      Nat.pair 0 (Nat.pair (eR ⟨_, R⟩) (eL (List.ofFn (fun i => eT (ts i)))))
  | _, .bot => Nat.pair 1 0
  | _, .and φ ψ => Nat.pair 2 (Nat.pair (encodeBounded φ) (encodeBounded ψ))
  | _, .or φ ψ => Nat.pair 3 (Nat.pair (encodeBounded φ) (encodeBounded ψ))
  | _, .imp φ ψ => Nat.pair 4 (Nat.pair (encodeBounded φ) (encodeBounded ψ))
  | _, .all φ => Nat.pair 5 (encodeBounded φ)
  | _, .ex φ => Nat.pair 6 (encodeBounded φ)
private theorem encodeBounded_injective [Countable (Σ n, L.Functions n)]
    [Countable (Σ n, L.Relations n)] [Countable V] :
    ∀ {k : ℕ}, Function.Injective (encodeBounded (L := L) (V := V) (k := k)) := by
  intro k φ₁; induction φ₁ with
  | @atom k n₁ R₁ ts₁ =>
    intro φ₂ h; cases φ₂ with
    | @atom _ n₂ R₂ ts₂ =>
      simp only [encodeBounded, Nat.pair_eq_pair, true_and] at h
      have heR := Classical.choose_spec (Countable.exists_injective_nat (Σ n, L.Relations n))
      have heT := Classical.choose_spec (Countable.exists_injective_nat (L.Term (V ⊕ Fin k)))
      have heL := Classical.choose_spec (Countable.exists_injective_nat (List ℕ))
      rcases heR h.1 with ⟨rfl, rfl⟩
      have hts : ts₁ = ts₂ := funext fun i => heT (congrFun (List.ofFn_inj.mp (heL h.2)) i)
      subst hts; rfl
    | _ => simp [encodeBounded] at h
  | bot => intro φ₂ h; cases φ₂ <;> simp [encodeBounded] at h ⊢
  | and _ _ ih1 ih2 => intro φ₂ h; cases φ₂ with
    | and => simp only [encodeBounded, Nat.pair_eq_pair, true_and] at h; rw [ih1 h.1, ih2 h.2]
    | _ => simp [encodeBounded] at h
  | or _ _ ih1 ih2 => intro φ₂ h; cases φ₂ with
    | or => simp only [encodeBounded, Nat.pair_eq_pair, true_and] at h; rw [ih1 h.1, ih2 h.2]
    | _ => simp [encodeBounded] at h
  | imp _ _ ih1 ih2 => intro φ₂ h; cases φ₂ with
    | imp => simp only [encodeBounded, Nat.pair_eq_pair, true_and] at h; rw [ih1 h.1, ih2 h.2]
    | _ => simp [encodeBounded] at h
  | all _ ih => intro φ₂ h; cases φ₂ with
    | all => simp only [encodeBounded, Nat.pair_eq_pair, true_and] at h; rw [ih h]
    | _ => simp [encodeBounded] at h
  | ex _ ih => intro φ₂ h; cases φ₂ with
    | ex => simp only [encodeBounded, Nat.pair_eq_pair, true_and] at h; rw [ih h]
    | _ => simp [encodeBounded] at h

/-- `BoundedMetaFormula L V k` is countable whenever `L` and `V` are countable. -/
instance instCountable [Countable (Σ n, L.Functions n)]
    [Countable (Σ n, L.Relations n)] [Countable V] {k : ℕ} :
    Countable (BoundedMetaFormula L V k) := encodeBounded_injective.countable
end BoundedMetaFormula
namespace MetaFormula
/-- Binds a free variable `x` universally on a meta-formula. -/
def allVar [DecidableEq V] (x : V) (φ : MetaFormula L V) : MetaFormula L V := .all (φ.closeVar x)
theorem allVar_def [DecidableEq V] (x : V) (φ : MetaFormula L V) :
    allVar x φ = .all (φ.closeVar x) := rfl

/-- Universal closure of a meta-formula over a list of free variables. -/
def univClosure [DecidableEq V] : List V → MetaFormula L V → MetaFormula L V
  | [], φ => φ
  | x :: xs, φ => allVar x (univClosure xs φ)
@[simp] theorem univClosure_nil [DecidableEq V] (φ : MetaFormula L V) :
    univClosure [] φ = φ := rfl
@[simp] theorem univClosure_cons [DecidableEq V] (x : V) (xs : List V) (φ : MetaFormula L V) :
    univClosure (x :: xs) φ = allVar x (univClosure xs φ) := rfl

/-- Free variables of `univClosure xs φ` are contained in `φ.freeVars \ {x | x ∈ xs}`. -/
theorem freeVars_univClosure_subset [DecidableEq V] (xs : List V) (φ : MetaFormula L V) :
    (univClosure xs φ).freeVars ⊆ φ.freeVars \ { x | x ∈ xs } := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy; simp only [univClosure_cons, allVar, BoundedMetaFormula.freeVars_all] at hy
    have hy' := BoundedMetaFormula.freeVars_closeVar_subset x (univClosure xs φ) hy
    have ih' := ih hy'.1; refine ⟨ih'.1, fun hmem => ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hxs
    · exact hy'.2 rfl
    · exact ih'.2 hxs
end MetaFormula
end Syntax

/-! ### Tarskian Semantics and Mathlib Bridge -/
section Semantics
variable {L : Language.{u, v}} {V : Type w} {W : Type*}
namespace BoundedMetaFormula
/-- Tarskian satisfaction of a bounded meta-formula in an `L`-structure `M`. -/
def Realize {M : Type*} [L.Structure M] (v : V → M) :
    ∀ {k : ℕ}, (Fin k → M) → BoundedMetaFormula L V k → Prop
  | _, xs, .atom R ts => RelMap R (fun i => (ts i).realize (Sum.elim v xs))
  | _, _, .bot => False
  | _, xs, .and φ ψ => φ.Realize v xs ∧ ψ.Realize v xs
  | _, xs, .or φ ψ => φ.Realize v xs ∨ ψ.Realize v xs
  | _, xs, .imp φ ψ => φ.Realize v xs → ψ.Realize v xs
  | _, xs, .all φ => ∀ a : M, φ.Realize v (Fin.snoc xs a)
  | _, xs, .ex φ => ∃ a : M, φ.Realize v (Fin.snoc xs a)
variable {M : Type*} [L.Structure M]

@[simp, grind =] theorem realize_atom (v : V → M) {k n : ℕ} (xs : Fin k → M)
    (R : L.Relations n) (ts : Fin n → L.Term (V ⊕ Fin k)) :
    (atom R ts).Realize v xs ↔ RelMap R (fun i => (ts i).realize (Sum.elim v xs)) := Iff.rfl
@[simp, grind =] theorem realize_bot (v : V → M) {k : ℕ} (xs : Fin k → M) :
    (bot : BoundedMetaFormula L V k).Realize v xs ↔ False := Iff.rfl
@[simp, grind =] theorem realize_and (v : V → M) {k : ℕ} (xs : Fin k → M)
    (φ ψ : BoundedMetaFormula L V k) :
    (and φ ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := Iff.rfl
@[simp, grind =] theorem realize_or (v : V → M) {k : ℕ} (xs : Fin k → M)
    (φ ψ : BoundedMetaFormula L V k) :
    (or φ ψ).Realize v xs ↔ φ.Realize v xs ∨ ψ.Realize v xs := Iff.rfl
@[simp, grind =] theorem realize_imp (v : V → M) {k : ℕ} (xs : Fin k → M)
    (φ ψ : BoundedMetaFormula L V k) :
    (imp φ ψ).Realize v xs ↔ (φ.Realize v xs → ψ.Realize v xs) := Iff.rfl
@[simp, grind =] theorem realize_all (v : V → M) {k : ℕ} (xs : Fin k → M)
    (φ : BoundedMetaFormula L V (k + 1)) :
    (all φ).Realize v xs ↔ ∀ a : M, φ.Realize v (Fin.snoc xs a) := Iff.rfl
@[simp, grind =] theorem realize_ex (v : V → M) {k : ℕ} (xs : Fin k → M)
    (φ : BoundedMetaFormula L V (k + 1)) :
    (ex φ).Realize v xs ↔ ∃ a : M, φ.Realize v (Fin.snoc xs a) := Iff.rfl

/-- `BoundedMetaFormula.Realize` agrees with Mathlib's `FirstOrder.Language.BoundedFormula.Realize`
under `toMathlib`. -/
theorem realize_iff_toMathlib {k : ℕ} (φ : BoundedMetaFormula L V k) (v : V → M)
    (xs : Fin k → M) : φ.Realize v xs ↔ φ.toMathlib.Realize v xs := by
  induction φ with
  | atom | bot => simp [toMathlib, BoundedFormula.Realize]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => simp [toMathlib, ih1, ih2]
  | all _ ih | ex _ ih => simp [toMathlib, ih]
private theorem realize_substAll {V' : Type*} {k k' : ℕ} (φ : BoundedMetaFormula L V' k)
    (ρ : V' ⊕ Fin k → L.Term (W ⊕ Fin k')) (w : W → M) (xs : Fin k' → M) :
    (substAll ρ φ).Realize w xs ↔
      φ.Realize (fun y => (ρ (Sum.inl y)).realize (Sum.elim w xs))
        (fun i => (ρ (Sum.inr i)).realize (Sum.elim w xs)) := by
  induction φ generalizing k' with
  | atom R ts =>
    simp only [substAll, realize_atom, Term.realize_subst]
    refine iff_of_eq (congrArg (RelMap R) (funext fun i => congrArg (Term.realize · (ts i)) ?_))
    ext z; rcases z with y | j <;> simp
  | bot => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => simp [substAll, ih1, ih2]
  | all φ ih =>
    simp only [substAll, realize_all]; refine forall_congr' fun a => ?_; rw [ih]
    refine iff_of_eq (congrArg₂ (fun v' xs' => Realize v' xs' φ) ?_ ?_)
    · ext y; simp [Sum.elim_comp_map]
    · ext j; cases j using Fin.lastCases <;> simp [Sum.elim_comp_map]
  | ex φ ih =>
    simp only [substAll, realize_ex]; refine exists_congr fun a => ?_; rw [ih]
    refine iff_of_eq (congrArg₂ (fun v' xs' => Realize v' xs' φ) ?_ ?_)
    · ext y; simp [Sum.elim_comp_map]
    · ext j; cases j using Fin.lastCases <;> simp [Sum.elim_comp_map]

/-- Satisfaction of `φ.openTerm t` evaluates `φ` with innermost bound variable set to `t`. -/
@[simp] theorem realize_openTerm {k : ℕ} (φ : BoundedMetaFormula L V (k + 1))
    (t : L.Term (V ⊕ Fin k)) (v : V → M) (xs : Fin k → M) :
    (φ.openTerm t).Realize v xs ↔ φ.Realize v (Fin.snoc xs (t.realize (Sum.elim v xs))) := by
  rw [openTerm, realize_substAll]
  refine iff_of_eq (congrArg₂ (fun v' xs' => Realize v' xs' φ) rfl ?_)
  ext j; cases j using Fin.lastCases <;> simp
/-- Satisfaction of `φ.openZero t` evaluates `φ` at the singleton tuple `![t.realize v]`. -/
@[simp] theorem realize_openZero (φ : BoundedMetaFormula L V 1) (t : L.Term V) (v : V → M) :
    (φ.openZero t).Realize v Fin.elim0 ↔ φ.Realize v (Fin.snoc Fin.elim0 (t.realize v)) := by
  simp [openZero, Term.realize_relabel]
/-- Satisfaction of `φ.closeVar x` replaces `v x` with the innermost bound value. -/
theorem realize_closeVar [DecidableEq V] {k : ℕ} (x : V) (φ : BoundedMetaFormula L V k)
    (v : V → M) (xs : Fin k → M) (a : M) :
    (φ.closeVar x).Realize v (Fin.snoc xs a) ↔ φ.Realize (Function.update v x a) xs := by
  rw [closeVar, realize_substAll]
  refine iff_of_eq (congrArg₂ (fun v' xs' => Realize v' xs' φ) ?_ ?_)
  · ext y; by_cases hy : y = x <;> simp [hy]
  · ext i; simp
/-- Semantics of free-variable substitution. -/
@[simp] theorem realize_subst {k : ℕ} (σ : V → L.Term V) (φ : BoundedMetaFormula L V k)
    (v : V → M) (xs : Fin k → M) :
    (φ.subst σ).Realize v xs ↔ φ.Realize (fun y => (σ y).realize v) xs := by
  rw [subst, realize_substAll]
  refine iff_of_eq (congrArg₂ (fun v' xs' => Realize v' xs' φ) ?_ rfl)
  ext y; simp [Term.realize_relabel]
/-- Semantics of free-variable renaming. -/
@[simp] theorem realize_relabel (f : V → W) {k : ℕ} (φ : BoundedMetaFormula L V k)
    (v : W → M) (xs : Fin k → M) :
    (φ.relabel f).Realize v xs ↔ φ.Realize (v ∘ f) xs := by rw [relabel, realize_substAll]; rfl
private theorem term_realize_congr_freeVars {α β : Type*} (t : L.Term (α ⊕ β))
    {v₁ v₂ : α → M} (hv : ∀ x ∈ termFreeVars t, v₁ x = v₂ x) (xs : β → M) :
    t.realize (Sum.elim v₁ xs) = t.realize (Sum.elim v₂ xs) := by
  induction t with
  | var z => rcases z with a | b; · exact hv a (by simp)
             rfl
  | func f ts ih =>
    simp only [Term.realize_func]; congr 1; ext i
    exact ih i (fun x hx => hv x (by simp only [termFreeVars, Set.mem_iUnion]; exact ⟨i, hx⟩))

/-- Coincidence lemma: satisfaction depends only on the assignment of free variables. -/
theorem realize_congr_freeVars {k : ℕ} (φ : BoundedMetaFormula L V k) {v₁ v₂ : V → M}
    (hv : ∀ x ∈ φ.freeVars, v₁ x = v₂ x) (xs : Fin k → M) :
    φ.Realize v₁ xs ↔ φ.Realize v₂ xs := by
  induction φ with
  | atom R ts =>
    simp only [realize_atom]; refine iff_of_eq (congrArg (RelMap R) (funext fun i => ?_))
    exact term_realize_congr_freeVars (ts i)
      (fun x hx => hv x (by simp only [freeVars_atom, Set.mem_iUnion]; exact ⟨i, hx⟩)) xs
  | bot => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    simp only [realize_and, realize_or, realize_imp]
    rw [ih1 (fun x hx => hv x (Or.inl hx)), ih2 (fun x hx => hv x (Or.inr hx))]
  | all _ ih => exact forall_congr' fun a => ih hv (Fin.snoc xs a)
  | ex _ ih => exact exists_congr fun a => ih hv (Fin.snoc xs a)
end BoundedMetaFormula
namespace MetaFormula
variable {M : Type*} [L.Structure M]

/-- Satisfaction of `MetaFormula.allVar x φ` quantifies universally over values of `x`. -/
@[simp] theorem realize_allVar [DecidableEq V] (x : V) (φ : MetaFormula L V) (v : V → M) :
    (allVar x φ).Realize v Fin.elim0 ↔ ∀ a : M, φ.Realize (Function.update v x a) Fin.elim0 := by
  simp [allVar, BoundedMetaFormula.realize_closeVar]
/-- Satisfaction of `univClosure xs φ` quantifies over all valuations agreeing off `xs`. -/
theorem realize_univClosure [DecidableEq V] (xs : List V) (φ : MetaFormula L V) (v : V → M) :
    (univClosure xs φ).Realize v Fin.elim0 ↔
      ∀ ρ : V → M, (∀ y ∉ xs, ρ y = v y) → φ.Realize ρ Fin.elim0 := by
  induction xs generalizing v with
  | nil =>
    simp only [univClosure_nil, List.not_mem_nil, not_false_eq_true, forall_const]
    exact ⟨fun h ρ hρ => (funext hρ) ▸ h, fun h => h v (fun _ => rfl)⟩
  | cons x xs ih =>
    simp only [univClosure_cons, realize_allVar, ih]
    constructor
    · intro h ρ hρ; refine h (ρ x) ρ (fun y hy => ?_)
      by_cases hyx : y = x <;> simp [hyx, hρ, hy]
    · intro h a ρ hρ; refine h ρ (fun y hy => ?_)
      simp only [List.mem_cons, not_or] at hy; rw [hρ y hy.2]; simp [hy.1]
/-- Satisfaction of `univClosure xs φ` when all free variables of `φ` belong to `xs`. -/
theorem realize_univClosure_of_subset [DecidableEq V] (xs : List V) (φ : MetaFormula L V)
    (hsub : φ.freeVars ⊆ { x | x ∈ xs }) (v : V → M) :
    (univClosure xs φ).Realize v Fin.elim0 ↔ ∀ ρ : V → M, φ.Realize ρ Fin.elim0 := by
  rw [realize_univClosure]
  refine ⟨fun h ρ => ?_, fun h ρ _ => h ρ⟩
  have hagree : ∀ y ∈ φ.freeVars, (fun z => if z ∈ xs then ρ z else v z) y = ρ y :=
    fun y hy => by have hyx : y ∈ xs := hsub hy; simp [hyx]
  rw [← BoundedMetaFormula.realize_congr_freeVars φ hagree]
  exact h _ (fun y hy => by simp [hy])
end MetaFormula

/-- First-order classical semantic consequence $\Gamma \Vdash \Delta$: every nonempty structure
and assignment satisfying all formulas in $\Gamma$ satisfies at least one formula in $\Delta$. -/
def MetaConsequence (Γ Δ : Multiset (MetaFormula L V)) : Prop :=
  ∀ (M : Type (max u v w)) [Nonempty M] [L.Structure M] (v : V → M),
    (∀ φ ∈ Γ, φ.Realize v Fin.elim0) → ∃ ψ ∈ Δ, ψ.Realize v Fin.elim0
/-- Definitional expansion of `MetaConsequence`. -/
theorem metaConsequence_def (Γ Δ : Multiset (MetaFormula L V)) :
    MetaConsequence Γ Δ ↔
      ∀ (M : Type (max u v w)) [Nonempty M] [L.Structure M] (v : V → M),
        (∀ φ ∈ Γ, φ.Realize v Fin.elim0) → ∃ ψ ∈ Δ, ψ.Realize v Fin.elim0 := Iff.rfl
end Semantics

/-! ### Sequent Calculus $\mathrm{G3c}$ -/
section Calculus
variable {L : Language.{u, v}} {V : Type w}

/-- Set of free variables occurring anywhere in the sequent `Γ ▷ Δ`. -/
def sequentFreeVars (Γ Δ : Multiset (MetaFormula L V)) : Set V :=
  { x | (∃ φ ∈ Γ, x ∈ φ.freeVars) ∨ (∃ ψ ∈ Δ, x ∈ ψ.freeVars) }
/-- Definitional expansion of `sequentFreeVars`. -/
theorem sequentFreeVars_def (Γ Δ : Multiset (MetaFormula L V)) :
    sequentFreeVars Γ Δ = { x | (∃ φ ∈ Γ, x ∈ φ.freeVars) ∨ (∃ ψ ∈ Δ, x ∈ ψ.freeVars) } := rfl
@[simp, grind =] theorem mem_sequentFreeVars_iff {Γ Δ : Multiset (MetaFormula L V)} {x : V} :
    x ∈ sequentFreeVars Γ Δ ↔ (∃ φ ∈ Γ, x ∈ φ.freeVars) ∨ (∃ ψ ∈ Δ, x ∈ ψ.freeVars) := Iff.rfl
@[simp] theorem sequentFreeVars_cons_left (φ : MetaFormula L V) (Γ Δ : Multiset (MetaFormula L V)) :
    sequentFreeVars (φ ::ₘ Γ) Δ = φ.freeVars ∪ sequentFreeVars Γ Δ := by
  ext x; simp only [mem_sequentFreeVars_iff, Multiset.mem_cons, exists_eq_or_imp, Set.mem_union,
    or_assoc]
@[simp] theorem sequentFreeVars_cons_right (Γ : Multiset (MetaFormula L V)) (ψ : MetaFormula L V)
    (Δ : Multiset (MetaFormula L V)) :
    sequentFreeVars Γ (ψ ::ₘ Δ) = ψ.freeVars ∪ sequentFreeVars Γ Δ := by
  ext x; simp only [mem_sequentFreeVars_iff, Multiset.mem_cons, exists_eq_or_imp, Set.mem_union]
  exact or_left_comm

/-- `Finset` of free variables occurring anywhere in the sequent `Γ ▷ Δ`. -/
def sequentFreeVarsFinset [DecidableEq V] (Γ Δ : Multiset (MetaFormula L V)) : Finset V :=
  (Γ.bind fun φ => φ.freeVarsFinset.val).toFinset ∪ (Δ.bind fun ψ => ψ.freeVarsFinset.val).toFinset
@[simp] theorem coe_sequentFreeVarsFinset [DecidableEq V] (Γ Δ : Multiset (MetaFormula L V)) :
    (sequentFreeVarsFinset Γ Δ : Set V) = sequentFreeVars Γ Δ := by
  ext x; simp only [sequentFreeVarsFinset, Finset.coe_union, Set.mem_union, Finset.mem_coe,
    Multiset.mem_toFinset, Multiset.mem_bind, Finset.mem_val, mem_sequentFreeVars_iff]
  simp only [← Finset.mem_coe, BoundedMetaFormula.coe_freeVarsFinset]

/-- Derivability $\Gamma \vdash_{\mathrm{G3c}} \Delta$ in the structural-free classical
first-order sequent calculus $\mathrm{G3c}$. -/
inductive G3cProves : Multiset (MetaFormula L V) → Multiset (MetaFormula L V) → Prop
  /-- Axiom rule $\Phi, \Gamma \triangleright \Delta, \Phi$. -/
  | ax (φ : MetaFormula L V) (Γ Δ : Multiset (MetaFormula L V)) : G3cProves (φ ::ₘ Γ) (φ ::ₘ Δ)
  /-- Falsum-left rule $\bot, \Gamma \triangleright \Delta$. -/
  | botL (Γ Δ : Multiset (MetaFormula L V)) : G3cProves (.bot ::ₘ Γ) Δ
  /-- Conjunction-left rule. -/
  | andL {φ ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)} :
      G3cProves (φ ::ₘ ψ ::ₘ Γ) Δ → G3cProves (.and φ ψ ::ₘ Γ) Δ
  /-- Conjunction-right rule. -/
  | andR {φ ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)} :
      G3cProves Γ (φ ::ₘ Δ) → G3cProves Γ (ψ ::ₘ Δ) → G3cProves Γ (.and φ ψ ::ₘ Δ)
  /-- Disjunction-left rule. -/
  | orL {φ ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)} :
      G3cProves (φ ::ₘ Γ) Δ → G3cProves (ψ ::ₘ Γ) Δ → G3cProves (.or φ ψ ::ₘ Γ) Δ
  /-- Disjunction-right rule. -/
  | orR {φ ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)} :
      G3cProves Γ (φ ::ₘ ψ ::ₘ Δ) → G3cProves Γ (.or φ ψ ::ₘ Δ)
  /-- Implication-left rule. -/
  | impL {φ ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)} :
      G3cProves Γ (φ ::ₘ Δ) → G3cProves (ψ ::ₘ Γ) Δ → G3cProves (.imp φ ψ ::ₘ Γ) Δ
  /-- Implication-right rule. -/
  | impR {φ ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)} :
      G3cProves (φ ::ₘ Γ) (ψ ::ₘ Δ) → G3cProves Γ (.imp φ ψ ::ₘ Δ)
  /-- Universal-left rule (retains principal formula $\forall x\, \varphi$). -/
  | allL (φ : BoundedMetaFormula L V 1) (t : L.Term V) (Γ Δ : Multiset (MetaFormula L V)) :
      G3cProves (.all φ ::ₘ φ.openZero t ::ₘ Γ) Δ → G3cProves (.all φ ::ₘ Γ) Δ
  /-- Universal-right rule with eigenvariable condition on `y`. -/
  | allR (φ : BoundedMetaFormula L V 1) (y : V) (Γ Δ : Multiset (MetaFormula L V)) :
      y ∉ sequentFreeVars Γ (.all φ ::ₘ Δ) →
      G3cProves Γ (φ.openZero (.var y) ::ₘ Δ) → G3cProves Γ (.all φ ::ₘ Δ)
  /-- Existential-left rule with eigenvariable condition on `y`. -/
  | exL (φ : BoundedMetaFormula L V 1) (y : V) (Γ Δ : Multiset (MetaFormula L V)) :
      y ∉ sequentFreeVars (.ex φ ::ₘ Γ) Δ →
      G3cProves (φ.openZero (.var y) ::ₘ Γ) Δ → G3cProves (.ex φ ::ₘ Γ) Δ
  /-- Existential-right rule (retains principal formula $\exists x\, \varphi$). -/
  | exR (φ : BoundedMetaFormula L V 1) (t : L.Term V) (Γ Δ : Multiset (MetaFormula L V)) :
      G3cProves Γ (.ex φ ::ₘ φ.openZero t ::ₘ Δ) → G3cProves Γ (.ex φ ::ₘ Δ)

/-- Identity axiom rule whenever `φ` appears in both `Γ` and `Δ`. -/
theorem G3cProves.ax_of_mem {φ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)}
    (hL : φ ∈ Γ) (hR : φ ∈ Δ) : G3cProves Γ Δ := by
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hL
  obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem hR; exact .ax φ Γ' Δ'
/-- Falsum-left rule whenever `.bot` appears in `Γ`. -/
theorem G3cProves.botL_of_mem {Γ Δ : Multiset (MetaFormula L V)} (h : .bot ∈ Γ) :
    G3cProves Γ Δ := by obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem h; exact .botL Γ' Δ
end Calculus

/-! ### Soundness of $\mathrm{G3c}$ -/
section Soundness
variable {L : Language.{u, v}} {V : Type w}
private theorem realize_update_of_notMem [DecidableEq V] {M : Type*} [L.Structure M] {k : ℕ}
    (φ : BoundedMetaFormula L V k) (v : V → M) (y : V) (a : M) (hy : y ∉ φ.freeVars)
    (xs : Fin k → M) : φ.Realize (Function.update v y a) xs ↔ φ.Realize v xs :=
  BoundedMetaFormula.realize_congr_freeVars φ
    (fun z hz => Function.update_of_ne (fun (h : z = y) => hy (by rw [← h]; exact hz)) a v) xs

/-- Soundness of `G3cProves` with respect to any `L`-structure `M` in any universe. -/
theorem G3cProves.sound_at (M : Type*) [L.Structure M] :
    ∀ {Γ Δ : Multiset (MetaFormula L V)}, G3cProves Γ Δ →
      ∀ (v : V → M), (∀ φ ∈ Γ, φ.Realize v Fin.elim0) → ∃ ψ ∈ Δ, ψ.Realize v Fin.elim0 := by
  intro Γ Δ h; induction h with
  | ax φ _ _ => intro v hv; exact ⟨φ, Multiset.mem_cons_self _ _, hv φ (Multiset.mem_cons_self _ _)⟩
  | botL _ _ => intro v hv; exact False.elim (hv .bot (Multiset.mem_cons_self _ _))
  | @andL φ ψ _ _ _ ih =>
    intro v hv; have hc := hv (.and φ ψ) (Multiset.mem_cons_self _ _)
    refine ih v fun χ hχ => (Multiset.mem_cons.mp hχ).elim (fun h => h ▸ hc.1)
      fun h => (Multiset.mem_cons.mp h).elim (fun h => h ▸ hc.2)
        (fun h => hv χ (Multiset.mem_cons_of_mem h))
  | @andR φ ψ _ _ _ _ ih1 ih2 =>
    intro v hv; rcases ih1 v hv with ⟨χ, hχ, hχ_sat⟩
    rcases Multiset.mem_cons.mp hχ with h1 | hχ
    · rw [h1] at hχ_sat; rcases ih2 v hv with ⟨η, hη, hη_sat⟩
      rcases Multiset.mem_cons.mp hη with h2 | hη
      · rw [h2] at hη_sat; exact ⟨.and φ ψ, Multiset.mem_cons_self _ _, ⟨hχ_sat, hη_sat⟩⟩
      · exact ⟨η, Multiset.mem_cons_of_mem hη, hη_sat⟩
    · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hχ_sat⟩
  | @orL φ ψ _ _ _ _ ih1 ih2 =>
    intro v hv; rcases hv (.or φ ψ) (Multiset.mem_cons_self _ _) with hφ | hψ
    · exact ih1 v fun χ hχ => (Multiset.mem_cons.mp hχ).elim (fun h => h ▸ hφ)
        (fun h => hv χ (Multiset.mem_cons_of_mem h))
    · exact ih2 v fun χ hχ => (Multiset.mem_cons.mp hχ).elim (fun h => h ▸ hψ)
        (fun h => hv χ (Multiset.mem_cons_of_mem h))
  | @orR φ ψ _ _ _ ih =>
    intro v hv; rcases ih v hv with ⟨χ, hχ, hχ_sat⟩
    rcases Multiset.mem_cons.mp hχ with h1 | hχ
    · rw [h1] at hχ_sat; exact ⟨.or φ ψ, Multiset.mem_cons_self _ _, Or.inl hχ_sat⟩
    · rcases Multiset.mem_cons.mp hχ with h2 | hχ
      · rw [h2] at hχ_sat; exact ⟨.or φ ψ, Multiset.mem_cons_self _ _, Or.inr hχ_sat⟩
      · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hχ_sat⟩
  | @impL φ ψ Γ _ _ _ ih1 ih2 =>
    intro v hv; have himp := hv (.imp φ ψ) (Multiset.mem_cons_self _ _)
    have hv' : ∀ χ ∈ Γ, χ.Realize v Fin.elim0 := fun χ hχ => hv χ (Multiset.mem_cons_of_mem hχ)
    rcases ih1 v hv' with ⟨χ, hχ, hχ_sat⟩
    rcases Multiset.mem_cons.mp hχ with rfl | hχ
    · exact ih2 v fun η hη => (Multiset.mem_cons.mp hη).elim (fun h => h ▸ himp hχ_sat) (hv' η ·)
    · exact ⟨χ, hχ, hχ_sat⟩
  | @impR φ ψ Γ _ _ ih =>
    intro v hv; by_cases hφ : φ.Realize v Fin.elim0
    · rcases ih v (fun χ hχ => (Multiset.mem_cons.mp hχ).elim (fun h => h ▸ hφ) (hv χ ·)) with
        ⟨η, hη, hη_sat⟩
      rcases Multiset.mem_cons.mp hη with hEq | hη
      · rw [hEq] at hη_sat; exact ⟨.imp φ ψ, Multiset.mem_cons_self _ _, fun _ => hη_sat⟩
      · exact ⟨η, Multiset.mem_cons_of_mem hη, hη_sat⟩
    · exact ⟨.imp φ ψ, Multiset.mem_cons_self _ _, fun h => False.elim (hφ h)⟩
  | allL φ t _ _ _ ih =>
    intro v hv; have hall := hv (.all φ) (Multiset.mem_cons_self _ _)
    refine ih v fun χ hχ => (Multiset.mem_cons.mp hχ).elim (fun h => h ▸ hall)
      fun h => (Multiset.mem_cons.mp h).elim
        (fun h => h ▸ (BoundedMetaFormula.realize_openZero φ t v).mpr (hall (t.realize v)))
        (fun h => hv χ (Multiset.mem_cons_of_mem h))
  | allR φ y Γ Δ hy _ ih =>
    intro v hv; by_cases hΔ : ∃ ψ ∈ Δ, ψ.Realize v Fin.elim0
    · rcases hΔ with ⟨ψ, hψ, hψ_sat⟩; exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hψ_sat⟩
    · push Not at hΔ; refine ⟨.all φ, Multiset.mem_cons_self _ _, fun a => ?_⟩; classical
      have hv' : ∀ χ ∈ Γ, χ.Realize (Function.update v y a) Fin.elim0 := fun χ hχ =>
        (realize_update_of_notMem χ v y a (fun hz => hy (Or.inl ⟨χ, hχ, hz⟩)) _).mpr (hv χ hχ)
      rcases ih (Function.update v y a) hv' with ⟨ψ, hψ, hψ_sat⟩
      rcases Multiset.mem_cons.mp hψ with rfl | hψ
      · have hopen := (BoundedMetaFormula.realize_openZero φ (.var y) _).mp hψ_sat
        simp only [Term.realize_var, Function.update_self] at hopen
        exact (realize_update_of_notMem φ v y a
          (fun hz => hy (Or.inr ⟨.all φ, Multiset.mem_cons_self _ _, hz⟩)) _).mp hopen
      · exact False.elim (hΔ ψ hψ ((realize_update_of_notMem ψ v y a
          (fun hz => hy (Or.inr ⟨ψ, Multiset.mem_cons_of_mem hψ, hz⟩)) _).mp hψ_sat))
  | exL φ y Γ Δ hy _ ih =>
    intro v hv; rcases hv (.ex φ) (Multiset.mem_cons_self _ _) with ⟨a, ha⟩; classical
    have hv' : ∀ χ ∈ φ.openZero (.var y) ::ₘ Γ, χ.Realize (Function.update v y a) Fin.elim0 :=
      fun χ hχ => by
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · refine (BoundedMetaFormula.realize_openZero φ (.var y) _).mpr ?_
          simp only [Term.realize_var, Function.update_self]
          exact (realize_update_of_notMem φ v y a
            (fun hz => hy (Or.inl ⟨.ex φ, Multiset.mem_cons_self _ _, hz⟩)) _).mpr ha
        · exact (realize_update_of_notMem χ v y a
            (fun hz => hy (Or.inl ⟨χ, Multiset.mem_cons_of_mem hχ, hz⟩)) _).mpr
            (hv χ (Multiset.mem_cons_of_mem hχ))
    rcases ih (Function.update v y a) hv' with ⟨ψ, hψ, hψ_sat⟩
    exact ⟨ψ, hψ,
      (realize_update_of_notMem ψ v y a (fun hz => hy (Or.inr ⟨ψ, hψ, hz⟩)) _).mp hψ_sat⟩
  | exR φ t _ _ _ ih =>
    intro v hv; rcases ih v hv with ⟨ψ, hψ, hψ_sat⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hψ
    · exact ⟨.ex φ, Multiset.mem_cons_self _ _, hψ_sat⟩
    · rcases Multiset.mem_cons.mp hψ with rfl | hψ
      · exact ⟨.ex φ, Multiset.mem_cons_self _ _,
          ⟨t.realize v, (BoundedMetaFormula.realize_openZero φ t v).mp hψ_sat⟩⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hψ_sat⟩

/-- Unconditional soundness of $\mathrm{G3c}$ (`G3cProves Γ Δ → MetaConsequence Γ Δ`). -/
theorem G3cProves.sound {Γ Δ : Multiset (MetaFormula L V)} (h : G3cProves Γ Δ) :
    MetaConsequence Γ Δ := fun M _ _ v hv => h.sound_at M v hv
end Soundness

/-! ### Completeness of $\mathrm{G3c}$ via Schütte–Hintikka Herbrand Construction -/
section Completeness
private theorem right_le_pair (a b : ℕ) : b ≤ Nat.pair a b := by
  dsimp [Nat.pair]; split_ifs with h
  · have hb : 1 ≤ b := by omega
    calc b = b * 1 := (Nat.mul_one b).symm
      _ ≤ b * b := Nat.mul_le_mul_left b hb
      _ ≤ b * b + a := Nat.le_add_right _ _
  · exact Nat.le_add_left b _
@[simp] private def isLeftKeep {L : Language.{u, v}} {V : Type w} : MetaFormula L V → Prop
  | .atom _ _ | .bot | .all _ => True | _ => False
@[simp] private def isRightKeep {L : Language.{u, v}} {V : Type w} : MetaFormula L V → Prop
  | .atom _ _ | .bot | .ex _ => True | _ => False
private def StepSpec {L : Language.{u, v}} {V : Type w}
    (task : Bool × MetaFormula L V × L.Term V) (Γ Δ Γ' Δ' : Multiset (MetaFormula L V)) : Prop :=
  (∀ χ ∈ Γ, task.1 = true → task.2.1 = χ →
    match χ with
    | .atom _ _ | .bot => χ ∈ Γ' | .and ψ₁ ψ₂ => ψ₁ ∈ Γ' ∧ ψ₂ ∈ Γ'
    | .or ψ₁ ψ₂ => ψ₁ ∈ Γ' ∨ ψ₂ ∈ Γ' | .imp ψ₁ ψ₂ => ψ₁ ∈ Δ' ∨ ψ₂ ∈ Γ'
    | .all ψ => ψ.openZero task.2.2 ∈ Γ' ∧ χ ∈ Γ' | .ex ψ => ∃ y : V, ψ.openZero (.var y) ∈ Γ') ∧
  (∀ χ ∈ Δ, task.1 = false → task.2.1 = χ →
    match χ with
    | .atom _ _ | .bot => χ ∈ Δ' | .and ψ₁ ψ₂ => ψ₁ ∈ Δ' ∨ ψ₂ ∈ Δ'
    | .or ψ₁ ψ₂ => ψ₁ ∈ Δ' ∧ ψ₂ ∈ Δ' | .imp ψ₁ ψ₂ => ψ₁ ∈ Γ' ∧ ψ₂ ∈ Δ'
    | .all ψ => ∃ y : V, ψ.openZero (.var y) ∈ Δ' | .ex ψ => ψ.openZero task.2.2 ∈ Δ' ∧ χ ∈ Δ') ∧
  (∀ χ ∈ Γ, (task.1 = true → χ ≠ task.2.1) → χ ∈ Γ') ∧
  (∀ χ ∈ Δ, (task.1 = false → χ ≠ task.2.1) → χ ∈ Δ')
private theorem stepSpec_of_left {L : Language.{u, v}} {V : Type w}
    {φ : MetaFormula L V} {t : L.Term V} {Γ₀ Δ Γ' Δ' : Multiset (MetaFormula L V)}
    (hL : match φ with
      | .atom _ _ | .bot => φ ∈ Γ' | .and ψ₁ ψ₂ => ψ₁ ∈ Γ' ∧ ψ₂ ∈ Γ'
      | .or ψ₁ ψ₂ => ψ₁ ∈ Γ' ∨ ψ₂ ∈ Γ' | .imp ψ₁ ψ₂ => ψ₁ ∈ Δ' ∨ ψ₂ ∈ Γ'
      | .all ψ => ψ.openZero t ∈ Γ' ∧ φ ∈ Γ' | .ex ψ => ∃ y : V, ψ.openZero (.var y) ∈ Γ')
    (hkeepL : ∀ χ ∈ Γ₀, χ ∈ Γ') (hkeepR : ∀ χ ∈ Δ, χ ∈ Δ') :
    StepSpec (true, φ, t) (φ ::ₘ Γ₀) Δ Γ' Δ' := by
  refine ⟨fun χ _ _ hφ => ?_, fun _ _ hf _ => by simp at hf,
    fun χ hχ hne => hkeepL χ ((Multiset.mem_cons.mp hχ).resolve_left (hne rfl)),
    fun χ hχ _ => hkeepR χ hχ⟩
  dsimp at hφ; subst hφ; exact hL
private theorem stepSpec_of_right {L : Language.{u, v}} {V : Type w}
    {φ : MetaFormula L V} {t : L.Term V} {Γ Δ₀ Γ' Δ' : Multiset (MetaFormula L V)}
    (hR : match φ with
      | .atom _ _ | .bot => φ ∈ Δ' | .and ψ₁ ψ₂ => ψ₁ ∈ Δ' ∨ ψ₂ ∈ Δ'
      | .or ψ₁ ψ₂ => ψ₁ ∈ Δ' ∧ ψ₂ ∈ Δ' | .imp ψ₁ ψ₂ => ψ₁ ∈ Γ' ∧ ψ₂ ∈ Δ'
      | .all ψ => ∃ y : V, ψ.openZero (.var y) ∈ Δ' | .ex ψ => ψ.openZero t ∈ Δ' ∧ φ ∈ Δ')
    (hkeepL : ∀ χ ∈ Γ, χ ∈ Γ') (hkeepR : ∀ χ ∈ Δ₀, χ ∈ Δ') :
    StepSpec (false, φ, t) Γ (φ ::ₘ Δ₀) Γ' Δ' := by
  refine ⟨fun _ _ ht _ => by simp at ht, fun χ _ _ hφ => ?_, fun χ hχ _ => hkeepL χ hχ,
    fun χ hχ hne => hkeepR χ ((Multiset.mem_cons.mp hχ).resolve_left (hne rfl))⟩
  dsimp at hφ; subst hφ; exact hR
private theorem stepSpec_refl {L : Language.{u, v}} {V : Type w}
    {task : Bool × MetaFormula L V × L.Term V} {Γ Δ : Multiset (MetaFormula L V)}
    (hmiss : if task.1 then task.2.1 ∉ Γ else task.2.1 ∉ Δ) : StepSpec task Γ Δ Γ Δ := by
  refine ⟨fun χ hχ h1 h2 => ?_, fun χ hχ h1 h2 => ?_, fun _ h _ => h, fun _ h _ => h⟩
  · simp only [h1, ↓reduceIte] at hmiss; exact False.elim (hmiss (h2 ▸ hχ))
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hmiss; exact False.elim (hmiss (h2 ▸ hχ))
private theorem step_exists {L : Language.{u, v}} {V : Type w} [Infinite V]
    (task : Bool × MetaFormula L V × L.Term V) (Γ Δ : Multiset (MetaFormula L V))
    (h : ¬ G3cProves Γ Δ) : ∃ Γ' Δ', ¬ G3cProves Γ' Δ' ∧ StepSpec task Γ Δ Γ' Δ' := by
  classical
  rcases task with ⟨side, φ, t⟩; cases side
  · by_cases hmem : φ ∈ Δ
    · obtain ⟨Δ₀, rfl⟩ := Multiset.exists_cons_of_mem hmem; cases φ with
      | atom R ts => exact ⟨Γ, .atom R ts ::ₘ Δ₀, h, stepSpec_of_right
          (Multiset.mem_cons_self _ _) (fun _ hx => hx) (fun _ => Multiset.mem_cons_of_mem)⟩
      | bot => exact ⟨Γ, .bot ::ₘ Δ₀, h, stepSpec_of_right
          (Multiset.mem_cons_self _ _) (fun _ hx => hx) (fun _ => Multiset.mem_cons_of_mem)⟩
      | and ψ₁ ψ₂ =>
        by_cases h1 : G3cProves Γ (ψ₁ ::ₘ Δ₀)
        · exact ⟨Γ, ψ₂ ::ₘ Δ₀, fun h2 => h (.andR h1 h2), stepSpec_of_right
            (Or.inr (Multiset.mem_cons_self _ _)) (fun _ hx => hx)
            (fun _ => Multiset.mem_cons_of_mem)⟩
        · exact ⟨Γ, ψ₁ ::ₘ Δ₀, h1, stepSpec_of_right
            (Or.inl (Multiset.mem_cons_self _ _)) (fun _ hx => hx)
            (fun _ => Multiset.mem_cons_of_mem)⟩
      | or ψ₁ ψ₂ => exact ⟨Γ, ψ₁ ::ₘ ψ₂ ::ₘ Δ₀, fun h' => h (.orR h'), stepSpec_of_right
          ⟨Multiset.mem_cons_self _ _, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
          (fun _ hx => hx) (fun _ hx => Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))⟩
      | imp ψ₁ ψ₂ => exact ⟨ψ₁ ::ₘ Γ, ψ₂ ::ₘ Δ₀, fun h' => h (.impR h'), stepSpec_of_right
          ⟨Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩
          (fun _ => Multiset.mem_cons_of_mem) (fun _ => Multiset.mem_cons_of_mem)⟩
      | all ψ =>
        obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (sequentFreeVarsFinset Γ (.all ψ ::ₘ Δ₀))
        have hy' : y ∉ sequentFreeVars Γ (.all ψ ::ₘ Δ₀) := by
          rw [← coe_sequentFreeVarsFinset]; exact hy
        exact ⟨Γ, ψ.openZero (.var y) ::ₘ Δ₀, fun h' => h (.allR ψ y Γ Δ₀ hy' h'),
          stepSpec_of_right ⟨y, Multiset.mem_cons_self _ _⟩ (fun _ hx => hx)
            (fun _ => Multiset.mem_cons_of_mem)⟩
      | ex ψ => exact ⟨Γ, .ex ψ ::ₘ ψ.openZero t ::ₘ Δ₀, fun h' => h (.exR ψ t Γ Δ₀ h'),
          stepSpec_of_right ⟨Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
            Multiset.mem_cons_self _ _⟩ (fun _ hx => hx)
            (fun _ hx => Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))⟩
    · exact ⟨Γ, Δ, h, stepSpec_refl (by simpa using hmem)⟩
  · by_cases hmem : φ ∈ Γ
    · obtain ⟨Γ₀, rfl⟩ := Multiset.exists_cons_of_mem hmem; cases φ with
      | atom R ts => exact ⟨.atom R ts ::ₘ Γ₀, Δ, h, stepSpec_of_left
          (Multiset.mem_cons_self _ _) (fun _ => Multiset.mem_cons_of_mem) (fun _ hx => hx)⟩
      | bot => exact ⟨.bot ::ₘ Γ₀, Δ, h, stepSpec_of_left
          (Multiset.mem_cons_self _ _) (fun _ => Multiset.mem_cons_of_mem) (fun _ hx => hx)⟩
      | and ψ₁ ψ₂ => exact ⟨ψ₁ ::ₘ ψ₂ ::ₘ Γ₀, Δ, fun h' => h (.andL h'), stepSpec_of_left
          ⟨Multiset.mem_cons_self _ _, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
          (fun _ hx => Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)) (fun _ hx => hx)⟩
      | or ψ₁ ψ₂ =>
        by_cases h1 : G3cProves (ψ₁ ::ₘ Γ₀) Δ
        · exact ⟨ψ₂ ::ₘ Γ₀, Δ, fun h2 => h (.orL h1 h2), stepSpec_of_left
            (Or.inr (Multiset.mem_cons_self _ _)) (fun _ => Multiset.mem_cons_of_mem)
            (fun _ hx => hx)⟩
        · exact ⟨ψ₁ ::ₘ Γ₀, Δ, h1, stepSpec_of_left
            (Or.inl (Multiset.mem_cons_self _ _)) (fun _ => Multiset.mem_cons_of_mem)
            (fun _ hx => hx)⟩
      | imp ψ₁ ψ₂ =>
        by_cases h1 : G3cProves Γ₀ (ψ₁ ::ₘ Δ)
        · exact ⟨ψ₂ ::ₘ Γ₀, Δ, fun h2 => h (.impL h1 h2), stepSpec_of_left
            (Or.inr (Multiset.mem_cons_self _ _)) (fun _ => Multiset.mem_cons_of_mem)
            (fun _ hx => hx)⟩
        · exact ⟨Γ₀, ψ₁ ::ₘ Δ, h1, stepSpec_of_left
            (Or.inl (Multiset.mem_cons_self _ _)) (fun _ hx => hx)
            (fun _ => Multiset.mem_cons_of_mem)⟩
      | all ψ => exact ⟨.all ψ ::ₘ ψ.openZero t ::ₘ Γ₀, Δ, fun h' => h (.allL ψ t Γ₀ Δ h'),
          stepSpec_of_left ⟨Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
            Multiset.mem_cons_self _ _⟩
            (fun _ hx => Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)) (fun _ hx => hx)⟩
      | ex ψ =>
        obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (sequentFreeVarsFinset (.ex ψ ::ₘ Γ₀) Δ)
        have hy' : y ∉ sequentFreeVars (.ex ψ ::ₘ Γ₀) Δ := by
          rw [← coe_sequentFreeVarsFinset]; exact hy
        exact ⟨ψ.openZero (.var y) ::ₘ Γ₀, Δ, fun h' => h (.exL ψ y Γ₀ Δ hy' h'),
          stepSpec_of_left ⟨y, Multiset.mem_cons_self _ _⟩ (fun _ => Multiset.mem_cons_of_mem)
            (fun _ hx => hx)⟩
    · exact ⟨Γ, Δ, h, stepSpec_refl (by simpa using hmem)⟩
private theorem stepSpec_persist_left {L : Language.{u, v}} {V : Type w}
    {task : Bool × MetaFormula L V × L.Term V} {Γ Δ Γ' Δ' : Multiset (MetaFormula L V)}
    (hs : StepSpec task Γ Δ Γ' Δ') {χ : MetaFormula L V} (hχ : χ ∈ Γ) (hk : isLeftKeep χ) :
    χ ∈ Γ' := by
  by_cases hhit : task.1 = true ∧ χ = task.2.1
  · have hm := hs.1 χ hχ hhit.1 hhit.2.symm
    cases χ with | atom | bot => exact hm | all => exact hm.2 | _ => exact False.elim hk
  · exact hs.2.2.1 χ hχ (fun h1 h2 => hhit ⟨h1, h2⟩)
private theorem stepSpec_persist_right {L : Language.{u, v}} {V : Type w}
    {task : Bool × MetaFormula L V × L.Term V} {Γ Δ Γ' Δ' : Multiset (MetaFormula L V)}
    (hs : StepSpec task Γ Δ Γ' Δ') {χ : MetaFormula L V} (hχ : χ ∈ Δ) (hk : isRightKeep χ) :
    χ ∈ Δ' := by
  by_cases hhit : task.1 = false ∧ χ = task.2.1
  · have hm := hs.2.1 χ hχ hhit.1 hhit.2.symm
    cases χ with | atom | bot => exact hm | ex => exact hm.2 | _ => exact False.elim hk
  · exact hs.2.2.2 χ hχ (fun h1 h2 => hhit ⟨h1, h2⟩)
private noncomputable def buildChain {L : Language.{u, v}} {V : Type w} [Infinite V]
    (task : ℕ → Bool × MetaFormula L V × L.Term V) (Γ₀ Δ₀ : Multiset (MetaFormula L V))
    (h₀ : ¬ G3cProves Γ₀ Δ₀) :
    ℕ → { p : Multiset (MetaFormula L V) × Multiset (MetaFormula L V) // ¬ G3cProves p.1 p.2 }
  | 0 => ⟨(Γ₀, Δ₀), h₀⟩
  | n + 1 =>
    let cur := buildChain task Γ₀ Δ₀ h₀ n
    let hex := step_exists (task n) cur.1.1 cur.1.2 cur.2
    ⟨(hex.choose, hex.choose_spec.choose), hex.choose_spec.choose_spec.1⟩
private theorem buildChain_stepSpec {L : Language.{u, v}} {V : Type w} [Infinite V]
    (task : ℕ → Bool × MetaFormula L V × L.Term V) (Γ₀ Δ₀ : Multiset (MetaFormula L V))
    (h₀ : ¬ G3cProves Γ₀ Δ₀) (n : ℕ) :
    StepSpec (task n) (buildChain task Γ₀ Δ₀ h₀ n).1.1 (buildChain task Γ₀ Δ₀ h₀ n).1.2
      (buildChain task Γ₀ Δ₀ h₀ (n + 1)).1.1 (buildChain task Γ₀ Δ₀ h₀ (n + 1)).1.2 :=
  (step_exists (task n) (buildChain task Γ₀ Δ₀ h₀ n).1.1
    (buildChain task Γ₀ Δ₀ h₀ n).1.2 (buildChain task Γ₀ Δ₀ h₀ n).2).choose_spec.choose_spec.2

@[instance_reducible]
private def herbrandStructure {L : Language.{u, v}} {V : Type w}
    (Γ : Set (MetaFormula L V)) : L.Structure (ULift.{v} (L.Term V)) where
  funMap f ts := ULift.up (.func f fun i => (ts i).down)
  RelMap R ts := BoundedMetaFormula.atom R (fun i => ((ts i).down).relabel Sum.inl) ∈ Γ
private theorem herbrand_realize_term {L : Language.{u, v}} {V : Type w}
    (Γ : Set (MetaFormula L V)) (t : L.Term V) :
    @Term.realize L (ULift.{v} (L.Term V)) (herbrandStructure Γ) V
      (fun x => ULift.up (.var x)) t = ULift.up t := by
  induction t with | var _ => rfl | func f ts ih => simp only [Term.realize_func, ih]; rfl
private theorem chain_mono_left {L : Language.{u, v}} {V : Type w} [Infinite V]
    (task : ℕ → Bool × MetaFormula L V × L.Term V) (Γ₀ Δ₀ : Multiset (MetaFormula L V))
    (h₀ : ¬ G3cProves Γ₀ Δ₀) {χ : MetaFormula L V} (hk : isLeftKeep χ)
    {n m : ℕ} (hnm : n ≤ m) (hmem : χ ∈ (buildChain task Γ₀ Δ₀ h₀ n).1.1) :
    χ ∈ (buildChain task Γ₀ Δ₀ h₀ m).1.1 := by
  induction m with
  | zero => obtain rfl : n = 0 := Nat.le_zero.mp hnm; exact hmem
  | succ m ih => rcases Nat.le_succ_iff.mp hnm with hle | rfl
                 · exact stepSpec_persist_left (buildChain_stepSpec task Γ₀ Δ₀ h₀ m) (ih hle) hk
                 · exact hmem
private theorem chain_mono_right {L : Language.{u, v}} {V : Type w} [Infinite V]
    (task : ℕ → Bool × MetaFormula L V × L.Term V) (Γ₀ Δ₀ : Multiset (MetaFormula L V))
    (h₀ : ¬ G3cProves Γ₀ Δ₀) {χ : MetaFormula L V} (hk : isRightKeep χ)
    {n m : ℕ} (hnm : n ≤ m) (hmem : χ ∈ (buildChain task Γ₀ Δ₀ h₀ n).1.2) :
    χ ∈ (buildChain task Γ₀ Δ₀ h₀ m).1.2 := by
  induction m with
  | zero => obtain rfl : n = 0 := Nat.le_zero.mp hnm; exact hmem
  | succ m ih => rcases Nat.le_succ_iff.mp hnm with hle | rfl
                 · exact stepSpec_persist_right (buildChain_stepSpec task Γ₀ Δ₀ h₀ m) (ih hle) hk
                 · exact hmem
private theorem decomp_eventually {L : Language.{u, v}} {V : Type w} [Infinite V]
    (side : Bool) (task : ℕ → Bool × MetaFormula L V × L.Term V)
    (htask : ∀ (b : Bool) (φ : MetaFormula L V) (t : L.Term V) (N : ℕ), ∃ n ≥ N, task n = (b, φ, t))
    (Γ₀ Δ₀ : Multiset (MetaFormula L V)) (h₀ : ¬ G3cProves Γ₀ Δ₀)
    {φ : MetaFormula L V} {P : Prop}
    (hstep : ∀ n, (task n).1 = side → (task n).2.1 = φ →
      φ ∈ (if side then (buildChain task Γ₀ Δ₀ h₀ n).1.1
           else (buildChain task Γ₀ Δ₀ h₀ n).1.2) → P)
    (hn : ∃ n, φ ∈ (if side then (buildChain task Γ₀ Δ₀ h₀ n).1.1
                    else (buildChain task Γ₀ Δ₀ h₀ n).1.2)) : P := by
  rcases hn with ⟨n₀, hn₀⟩
  obtain ⟨k, hnk, hk⟩ := htask side φ (.var (Classical.arbitrary V)) n₀
  have hmem_or : ∀ m ≥ n₀, φ ∈ (if side then (buildChain task Γ₀ Δ₀ h₀ m).1.1
      else (buildChain task Γ₀ Δ₀ h₀ m).1.2) ∨ P := by
    intro m hm; induction m with
    | zero => obtain rfl : n₀ = 0 := Nat.le_zero.mp hm; exact Or.inl hn₀
    | succ m ih =>
      rcases Nat.le_succ_iff.mp hm with hle | rfl
      · rcases ih hle with hmem | hp
        · by_cases hmem' : φ ∈ (if side then (buildChain task Γ₀ Δ₀ h₀ (m + 1)).1.1
                                else (buildChain task Γ₀ Δ₀ h₀ (m + 1)).1.2)
          · exact Or.inl hmem'
          · refine Or.inr ?_; by_contra hcon; apply hmem'
            cases side
            · exact (buildChain_stepSpec task Γ₀ Δ₀ h₀ m).2.2.2 φ hmem
                (fun h1 h2 => hcon (hstep m h1 h2.symm hmem))
            · exact (buildChain_stepSpec task Γ₀ Δ₀ h₀ m).2.2.1 φ hmem
                (fun h1 h2 => hcon (hstep m h1 h2.symm hmem))
        · exact Or.inr hp
      · exact Or.inl hn₀
  rcases hmem_or k hnk with hmem | hp
  · exact hstep k (by simp [hk]) (by simp [hk]) hmem
  · exact hp
private theorem chain_not_both_atoms {L : Language.{u, v}} {V : Type w} [Infinite V]
    (task : ℕ → Bool × MetaFormula L V × L.Term V) (Γ₀ Δ₀ : Multiset (MetaFormula L V))
    (h₀ : ¬ G3cProves Γ₀ Δ₀) {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term (V ⊕ Fin 0))
    (hL : ∃ m, BoundedMetaFormula.atom R ts ∈ (buildChain task Γ₀ Δ₀ h₀ m).1.1)
    (hR : ∃ m, BoundedMetaFormula.atom R ts ∈ (buildChain task Γ₀ Δ₀ h₀ m).1.2) : False := by
  rcases hL with ⟨m₁, hm₁⟩; rcases hR with ⟨m₂, hm₂⟩
  exact (buildChain task Γ₀ Δ₀ h₀ (max m₁ m₂)).2 (G3cProves.ax_of_mem
    (chain_mono_left task Γ₀ Δ₀ h₀ (by simp) (Nat.le_max_left m₁ m₂) hm₁)
    (chain_mono_right task Γ₀ Δ₀ h₀ (by simp) (Nat.le_max_right m₁ m₂) hm₂))

/-- Completeness of `G3cProves` for countable languages and countably infinite variables. -/
theorem G3cProves.of_metaConsequence {L : Language.{u, v}} {V : Type w}
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    [Countable V] [Infinite V]
    {Γ Δ : Multiset (MetaFormula L V)} (h : MetaConsequence Γ Δ) : G3cProves Γ Δ := by
  classical
  by_contra hnot
  let _ : Nonempty (Bool × MetaFormula L V × L.Term V) :=
    ⟨(true, .bot, .var (Classical.arbitrary V))⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Bool × MetaFormula L V × L.Term V)
  let task : ℕ → Bool × MetaFormula L V × L.Term V := fun n => enum (Nat.unpair n).1
  have htask : ∀ (b : Bool) (φ : MetaFormula L V) (t : L.Term V) (N : ℕ),
      ∃ n ≥ N, task n = (b, φ, t) := fun b φ t N => by
    obtain ⟨m, hm⟩ := henum (b, φ, t)
    exact ⟨Nat.pair m N, right_le_pair m N, by simp [task, Nat.unpair_pair, hm]⟩
  let chain := buildChain task Γ Δ hnot
  let LSet : Set (MetaFormula L V) := { φ | ∃ n, φ ∈ (chain n).1.1 }
  let RSet : Set (MetaFormula L V) := { ψ | ∃ n, ψ ∈ (chain n).1.2 }
  let M := ULift.{v} (L.Term V)
  let _ : Nonempty M := ⟨ULift.up (.var (Classical.arbitrary V))⟩
  let _ : L.Structure M := herbrandStructure LSet
  let val : V → M := fun x => ULift.up (.var x)
  have htruth : ∀ k : ℕ, ∀ φ : MetaFormula L V, φ.size ≤ k →
      (φ ∈ LSet → φ.Realize val Fin.elim0) ∧ (φ ∈ RSet → ¬ φ.Realize val Fin.elim0) := by
    intro k; induction k with
    | zero => intro φ hsz; exfalso; have hp := φ.size_pos; omega
    | succ k ih =>
      intro φ hsz; cases φ with
      | @atom _ n R ts =>
        have hts : ∀ i, ts i = ((ts i).relabel (Sum.elim id Fin.elim0)).relabel Sum.inl := by
          intro i; induction ts i with
          | var z => rcases z with x | j <;> [rfl; exact Fin.elim0 j]
          | func _ _ ihu => simp only [Term.relabel, Term.func.injEq, heq_eq_eq, true_and]
                            exact funext ihu
        have hreal : (BoundedMetaFormula.atom R ts).Realize val Fin.elim0 ↔
            BoundedMetaFormula.atom R ts ∈ LSet := by
          change BoundedMetaFormula.atom R
            (fun i => (((ts i).realize (Sum.elim val Fin.elim0)).down).relabel Sum.inl) ∈ LSet ↔ _
          have harg : (fun i : Fin n =>
              (((ts i).realize (Sum.elim val Fin.elim0)).down).relabel Sum.inl) = ts := by
            ext i; have hterm : (ts i).realize (Sum.elim val Fin.elim0) =
                Term.realize val ((ts i).relabel (Sum.elim id Fin.elim0)) := by
              rw [Term.realize_relabel]; congr 1; ext z
              rcases z with x | j <;> [rfl; exact Fin.elim0 j]
            rw [hterm, herbrand_realize_term]; exact (hts i).symm
          rw [harg]
        exact ⟨fun hmem => hreal.mpr hmem, fun hmem hsat =>
          chain_not_both_atoms task Γ Δ hnot R ts (hreal.mp hsat) hmem⟩
      | bot => exact ⟨fun ⟨n, hn⟩ => False.elim ((chain n).2 (G3cProves.botL_of_mem hn)),
          fun _ hsat => hsat⟩
      | and ψ₁ ψ₂ =>
        have h1 := ih ψ₁ (by simp at hsz; omega); have h2 := ih ψ₂ (by simp at hsz; omega)
        refine ⟨fun hmem => ?_, fun hmem hsat => ?_⟩
        · obtain ⟨hL1, hL2⟩ : ψ₁ ∈ LSet ∧ ψ₂ ∈ LSet := decomp_eventually true task htask Γ Δ hnot
            (fun n h1 h2 hmn => by
              have hs := (buildChain_stepSpec task Γ Δ hnot n).1 (.and ψ₁ ψ₂) hmn h1 h2
              exact ⟨⟨n + 1, hs.1⟩, ⟨n + 1, hs.2⟩⟩) hmem
          exact ⟨h1.1 hL1, h2.1 hL2⟩
        · exact (decomp_eventually false task htask Γ Δ hnot
            (fun n h1 h2 hmn => ((buildChain_stepSpec task Γ Δ hnot n).2.1
              (.and ψ₁ ψ₂) hmn h1 h2).imp (fun h => ⟨n + 1, h⟩) (fun h => ⟨n + 1, h⟩)) hmem).elim
            (h1.2 · hsat.1) (h2.2 · hsat.2)
      | or ψ₁ ψ₂ =>
        have h1 := ih ψ₁ (by simp at hsz; omega); have h2 := ih ψ₂ (by simp at hsz; omega)
        refine ⟨fun hmem => ?_, fun hmem hsat => ?_⟩
        · exact (decomp_eventually true task htask Γ Δ hnot
            (fun n h1 h2 hmn => ((buildChain_stepSpec task Γ Δ hnot n).1
              (.or ψ₁ ψ₂) hmn h1 h2).imp (fun h => ⟨n + 1, h⟩) (fun h => ⟨n + 1, h⟩)) hmem).imp
            h1.1 h2.1
        · obtain ⟨hR1, hR2⟩ : ψ₁ ∈ RSet ∧ ψ₂ ∈ RSet := decomp_eventually false task htask Γ Δ hnot
            (fun n h1 h2 hmn => by
              have hs := (buildChain_stepSpec task Γ Δ hnot n).2.1 (.or ψ₁ ψ₂) hmn h1 h2
              exact ⟨⟨n + 1, hs.1⟩, ⟨n + 1, hs.2⟩⟩) hmem
          exact hsat.elim (h1.2 hR1) (h2.2 hR2)
      | imp ψ₁ ψ₂ =>
        have h1 := ih ψ₁ (by simp at hsz; omega); have h2 := ih ψ₂ (by simp at hsz; omega)
        refine ⟨fun hmem hsat1 => ?_, fun hmem hsat => ?_⟩
        · exact (decomp_eventually true task htask Γ Δ hnot
            (fun n h1 h2 hmn => ((buildChain_stepSpec task Γ Δ hnot n).1
              (.imp ψ₁ ψ₂) hmn h1 h2).imp (fun h => ⟨n + 1, h⟩) (fun h => ⟨n + 1, h⟩)) hmem).elim
            (fun hr => False.elim (h1.2 hr hsat1)) h2.1
        · obtain ⟨hL1, hR2⟩ : ψ₁ ∈ LSet ∧ ψ₂ ∈ RSet := decomp_eventually false task htask Γ Δ hnot
            (fun n h1 h2 hmn => by
              have hs := (buildChain_stepSpec task Γ Δ hnot n).2.1 (.imp ψ₁ ψ₂) hmn h1 h2
              exact ⟨⟨n + 1, hs.1⟩, ⟨n + 1, hs.2⟩⟩) hmem
          exact h2.2 hR2 (hsat (h1.1 hL1))
      | all ψ =>
        refine ⟨fun ⟨n₀, hn₀⟩ a => ?_, fun hmem hsat => ?_⟩
        · obtain ⟨m, hm_ge, hm_eq⟩ := htask true (.all ψ) a.down n₀
          have hs := (buildChain_stepSpec task Γ Δ hnot m).1 (.all ψ)
            (chain_mono_left task Γ Δ hnot (by simp) hm_ge hn₀) (by simp [hm_eq]) (by simp [hm_eq])
          rw [hm_eq] at hs
          have hopen := (BoundedMetaFormula.realize_openZero ψ a.down val).mp
            ((ih (ψ.openZero a.down) (by simp at hsz ⊢; omega)).1 ⟨m + 1, hs.1⟩)
          rwa [herbrand_realize_term] at hopen
        · obtain ⟨y, hy⟩ : ∃ y : V, ψ.openZero (.var y) ∈ RSet :=
            decomp_eventually false task htask Γ Δ hnot (fun n h1 h2 hmn => by
              rcases (buildChain_stepSpec task Γ Δ hnot n).2.1 (.all ψ) hmn h1 h2 with ⟨y, hy⟩
              exact ⟨y, ⟨n + 1, hy⟩⟩) hmem
          exact (ih (ψ.openZero (.var y)) (by simp at hsz ⊢; omega)).2 hy
            ((BoundedMetaFormula.realize_openZero ψ (.var y) val).mpr (hsat (val y)))
      | ex ψ =>
        refine ⟨fun hmem => ?_, fun ⟨n₀, hn₀⟩ ⟨a, ha⟩ => ?_⟩
        · obtain ⟨y, hy⟩ : ∃ y : V, ψ.openZero (.var y) ∈ LSet :=
            decomp_eventually true task htask Γ Δ hnot (fun n h1 h2 hmn => by
              rcases (buildChain_stepSpec task Γ Δ hnot n).1 (.ex ψ) hmn h1 h2 with ⟨y, hy⟩
              exact ⟨y, ⟨n + 1, hy⟩⟩) hmem
          exact ⟨val y, (BoundedMetaFormula.realize_openZero ψ (.var y) val).mp
            ((ih (ψ.openZero (.var y)) (by simp at hsz ⊢; omega)).1 hy)⟩
        · obtain ⟨m, hm_ge, hm_eq⟩ := htask false (.ex ψ) a.down n₀
          have hs := (buildChain_stepSpec task Γ Δ hnot m).2.1 (.ex ψ)
            (chain_mono_right task Γ Δ hnot (by simp) hm_ge hn₀) (by simp [hm_eq]) (by simp [hm_eq])
          rw [hm_eq] at hs
          refine (ih (ψ.openZero a.down) (by simp at hsz ⊢; omega)).2 ⟨m + 1, hs.1⟩ ?_
          exact (BoundedMetaFormula.realize_openZero ψ a.down val).mpr
            (by rwa [herbrand_realize_term])
  have hΓ : ∀ φ ∈ Γ, φ.Realize val Fin.elim0 := fun φ hφ => (htruth φ.size φ le_rfl).1 ⟨0, hφ⟩
  rcases h M val hΓ with ⟨ψ, hψ, hψ_sat⟩
  exact (htruth ψ.size ψ le_rfl).2 ⟨0, hψ⟩ hψ_sat

/-- Soundness and completeness of $\mathrm{G3c}$: `G3cProves Γ Δ ↔ MetaConsequence Γ Δ`. -/
theorem g3cProves_iff_metaConsequence {L : Language.{u, v}} {V : Type w}
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    [Countable V] [Infinite V] (Γ Δ : Multiset (MetaFormula L V)) :
    G3cProves Γ Δ ↔ MetaConsequence Γ Δ := ⟨G3cProves.sound, G3cProves.of_metaConsequence⟩
end Completeness

/-! ### Admissible Rules and Invertibility in $\mathrm{G3c}$ -/
section Admissible
variable {L : Language.{u, v}} {V : Type w}
variable [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
variable [Countable V] [Infinite V]

/-- Admissible monotonicity of `G3cProves` under multiset inclusion. -/
theorem G3cProves.weak_subset {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (MetaFormula L V)}
    (hΓ : Γ₁ ⊆ Γ₂) (hΔ : Δ₁ ⊆ Δ₂) (h : G3cProves Γ₁ Δ₁) : G3cProves Γ₂ Δ₂ :=
  G3cProves.of_metaConsequence fun M _ _ v hv =>
    let ⟨χ, hχ, hsat⟩ := h.sound_at M v fun χ hχ => hv χ (hΓ hχ); ⟨χ, hΔ hχ, hsat⟩
/-- Admissible left weakening in `G3cProves`. -/
theorem G3cProves.weakL {φ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)}
    (h : G3cProves Γ Δ) : G3cProves (φ ::ₘ Γ) Δ :=
  h.weak_subset (Multiset.subset_cons _ _) (fun _ hx => hx)
/-- Admissible right weakening in `G3cProves`. -/
theorem G3cProves.weakR {ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)}
    (h : G3cProves Γ Δ) : G3cProves Γ (ψ ::ₘ Δ) :=
  h.weak_subset (fun _ hx => hx) (Multiset.subset_cons _ _)
/-- Admissible multiset left weakening in `G3cProves`. -/
theorem G3cProves.weakL_add (Γ' : Multiset (MetaFormula L V))
    {Γ Δ : Multiset (MetaFormula L V)} (h : G3cProves Γ Δ) : G3cProves (Γ' + Γ) Δ :=
  h.weak_subset Multiset.subset_add_right (fun _ hx => hx)
/-- Admissible multiset right weakening in `G3cProves`. -/
theorem G3cProves.weakR_add (Δ' : Multiset (MetaFormula L V))
    {Γ Δ : Multiset (MetaFormula L V)} (h : G3cProves Γ Δ) : G3cProves Γ (Δ' + Δ) :=
  h.weak_subset (fun _ hx => hx) Multiset.subset_add_right
/-- Admissible left contraction in `G3cProves`. -/
theorem G3cProves.contrL {φ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)}
    (h : G3cProves (φ ::ₘ φ ::ₘ Γ) Δ) : G3cProves (φ ::ₘ Γ) Δ :=
  G3cProves.of_metaConsequence fun M _ _ v hv => h.sound_at M v fun χ hχ =>
    (Multiset.mem_cons.mp hχ).elim (fun h => h ▸ hv _ (Multiset.mem_cons_self _ _)) (hv χ ·)
/-- Admissible right contraction in `G3cProves`. -/
theorem G3cProves.contrR {ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)}
    (h : G3cProves Γ (ψ ::ₘ ψ ::ₘ Δ)) : G3cProves Γ (ψ ::ₘ Δ) :=
  G3cProves.of_metaConsequence fun M _ _ v hv =>
    let ⟨χ, hχ, hsat⟩ := h.sound_at M v hv
    (Multiset.mem_cons.mp hχ).elim (fun h => ⟨_, Multiset.mem_cons_self _ _, h ▸ hsat⟩)
      (⟨χ, ·, hsat⟩)
/-- Admissible multiset cut rule in `G3cProves`. -/
theorem G3cProves.cut (φ : MetaFormula L V) {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (MetaFormula L V)}
    (h1 : G3cProves Γ₁ (φ ::ₘ Δ₁)) (h2 : G3cProves (φ ::ₘ Γ₂) Δ₂) :
    G3cProves (Γ₁ + Γ₂) (Δ₁ + Δ₂) := by
  refine G3cProves.of_metaConsequence fun M _ _ v hv => ?_
  have hv1 : ∀ χ ∈ Γ₁, χ.Realize v Fin.elim0 := fun χ hχ => hv χ (Multiset.mem_add.mpr (Or.inl hχ))
  have hv2 : ∀ χ ∈ Γ₂, χ.Realize v Fin.elim0 := fun χ hχ => hv χ (Multiset.mem_add.mpr (Or.inr hχ))
  rcases h1.sound_at M v hv1 with ⟨χ, hχ, hsat⟩
  rcases Multiset.mem_cons.mp hχ with hEq | hχ
  · rw [hEq] at hsat
    rcases h2.sound_at M v (fun η hη => (Multiset.mem_cons.mp hη).elim (fun h => h ▸ hsat)
      (hv2 η ·)) with ⟨η, hη, hη_sat⟩
    exact ⟨η, Multiset.mem_add.mpr (Or.inr hη), hη_sat⟩
  · exact ⟨χ, Multiset.mem_add.mpr (Or.inl hχ), hsat⟩
/-- Admissible shared-context cut rule in `G3cProves`. -/
theorem G3cProves.cutSame (φ : MetaFormula L V) {Γ Δ : Multiset (MetaFormula L V)}
    (h1 : G3cProves Γ (φ ::ₘ Δ)) (h2 : G3cProves (φ ::ₘ Γ) Δ) : G3cProves Γ Δ :=
  G3cProves.of_metaConsequence fun M _ _ v hv =>
    let ⟨χ, hχ, hsat⟩ := h1.sound_at M v hv
    (Multiset.mem_cons.mp hχ).elim
      (fun h => h2.sound_at M v fun η hη => (Multiset.mem_cons.mp hη).elim
        (fun h' => h' ▸ h ▸ hsat) (hv η ·)) (⟨χ, ·, hsat⟩)
/-- Invertibility of `andL`. -/
theorem G3cProves.inv_andL {φ ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)}
    (h : G3cProves (.and φ ψ ::ₘ Γ) Δ) : G3cProves (φ ::ₘ ψ ::ₘ Γ) Δ :=
  G3cProves.of_metaConsequence fun M _ _ v hv => h.sound_at M v fun χ hχ =>
    (Multiset.mem_cons.mp hχ).elim
      (fun h => h ▸ ⟨hv φ (Multiset.mem_cons_self _ _),
        hv ψ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))⟩)
      (fun h => hv χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
/-- Invertibility of `andR`. -/
theorem G3cProves.inv_andR {φ ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)}
    (h : G3cProves Γ (.and φ ψ ::ₘ Δ)) : G3cProves Γ (φ ::ₘ Δ) ∧ G3cProves Γ (ψ ::ₘ Δ) := by
  refine ⟨G3cProves.of_metaConsequence fun M _ _ v hv => ?_,
      G3cProves.of_metaConsequence fun M _ _ v hv => ?_⟩ <;>
    rcases h.sound_at M v hv with ⟨χ, hχ, hsat⟩ <;> rcases Multiset.mem_cons.mp hχ with rfl | hχ
  · exact ⟨φ, Multiset.mem_cons_self _ _, hsat.1⟩
  · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hsat⟩
  · exact ⟨ψ, Multiset.mem_cons_self _ _, hsat.2⟩
  · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hsat⟩
/-- Invertibility of `orL`. -/
theorem G3cProves.inv_orL {φ ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)}
    (h : G3cProves (.or φ ψ ::ₘ Γ) Δ) : G3cProves (φ ::ₘ Γ) Δ ∧ G3cProves (ψ ::ₘ Γ) Δ :=
  ⟨G3cProves.of_metaConsequence fun M _ _ v hv => h.sound_at M v fun χ hχ =>
      (Multiset.mem_cons.mp hχ).elim (fun h => h ▸ Or.inl (hv φ (Multiset.mem_cons_self _ _)))
        (fun h => hv χ (Multiset.mem_cons_of_mem h)),
   G3cProves.of_metaConsequence fun M _ _ v hv => h.sound_at M v fun χ hχ =>
      (Multiset.mem_cons.mp hχ).elim (fun h => h ▸ Or.inr (hv ψ (Multiset.mem_cons_self _ _)))
        (fun h => hv χ (Multiset.mem_cons_of_mem h))⟩
/-- Invertibility of `orR`. -/
theorem G3cProves.inv_orR {φ ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)}
    (h : G3cProves Γ (.or φ ψ ::ₘ Δ)) : G3cProves Γ (φ ::ₘ ψ ::ₘ Δ) := by
  refine G3cProves.of_metaConsequence fun M _ _ v hv => ?_
  rcases h.sound_at M v hv with ⟨χ, hχ, hsat⟩
  rcases Multiset.mem_cons.mp hχ with rfl | hχ
  · exact hsat.elim (fun hφ => ⟨φ, Multiset.mem_cons_self _ _, hφ⟩)
      (fun hψ => ⟨ψ, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), hψ⟩)
  · exact ⟨χ, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ), hsat⟩
/-- Invertibility of `impL`. -/
theorem G3cProves.inv_impL {φ ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)}
    (h : G3cProves (.imp φ ψ ::ₘ Γ) Δ) : G3cProves Γ (φ ::ₘ Δ) ∧ G3cProves (ψ ::ₘ Γ) Δ := by
  refine ⟨G3cProves.of_metaConsequence fun M _ _ v hv => ?_,
      G3cProves.of_metaConsequence fun M _ _ v hv => h.sound_at M v fun χ hχ =>
        (Multiset.mem_cons.mp hχ).elim
          (fun hEq => by subst hEq; exact fun _ => hv ψ (Multiset.mem_cons_self _ _))
          (fun hmem => hv χ (Multiset.mem_cons_of_mem hmem))⟩
  by_cases hφ : φ.Realize v Fin.elim0
  · exact ⟨φ, Multiset.mem_cons_self _ _, hφ⟩
  · rcases h.sound_at M v (fun χ hχ => (Multiset.mem_cons.mp hχ).elim
        (fun hEq => by subst hEq; exact fun h1 => False.elim (hφ h1))
        (hv χ ·)) with ⟨η, hη, hsat⟩
    exact ⟨η, Multiset.mem_cons_of_mem hη, hsat⟩
/-- Invertibility of `impR`. -/
theorem G3cProves.inv_impR {φ ψ : MetaFormula L V} {Γ Δ : Multiset (MetaFormula L V)}
    (h : G3cProves Γ (.imp φ ψ ::ₘ Δ)) : G3cProves (φ ::ₘ Γ) (ψ ::ₘ Δ) := by
  refine G3cProves.of_metaConsequence fun M _ _ v hv => ?_
  rcases h.sound_at M v (fun χ hχ => hv χ (Multiset.mem_cons_of_mem hχ)) with ⟨χ, hχ, hsat⟩
  rcases Multiset.mem_cons.mp hχ with rfl | hχ
  · exact ⟨ψ, Multiset.mem_cons_self _ _, hsat (hv φ (Multiset.mem_cons_self _ _))⟩
  · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hsat⟩
/-- Invertibility of `allR` for any witness term `t`. -/
theorem G3cProves.inv_allR_term {φ : BoundedMetaFormula L V 1} (t : L.Term V)
    {Γ Δ : Multiset (MetaFormula L V)} (h : G3cProves Γ (.all φ ::ₘ Δ)) :
    G3cProves Γ (φ.openZero t ::ₘ Δ) := by
  refine G3cProves.of_metaConsequence fun M _ _ v hv => ?_
  rcases h.sound_at M v hv with ⟨χ, hχ, hsat⟩
  rcases Multiset.mem_cons.mp hχ with rfl | hχ
  · exact ⟨φ.openZero t, Multiset.mem_cons_self _ _,
      (BoundedMetaFormula.realize_openZero φ t v).mpr (hsat (t.realize v))⟩
  · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hsat⟩
/-- Invertibility of `allR` at a variable `y`. -/
theorem G3cProves.inv_allR {φ : BoundedMetaFormula L V 1} (y : V)
    {Γ Δ : Multiset (MetaFormula L V)} (h : G3cProves Γ (.all φ ::ₘ Δ)) :
    G3cProves Γ (φ.openZero (.var y) ::ₘ Δ) := h.inv_allR_term (.var y)
/-- Invertibility of `exL` for any witness term `t`. -/
theorem G3cProves.inv_exL_term {φ : BoundedMetaFormula L V 1} (t : L.Term V)
    {Γ Δ : Multiset (MetaFormula L V)} (h : G3cProves (.ex φ ::ₘ Γ) Δ) :
    G3cProves (φ.openZero t ::ₘ Γ) Δ :=
  G3cProves.of_metaConsequence fun M _ _ v hv => h.sound_at M v fun χ hχ =>
    (Multiset.mem_cons.mp hχ).elim
      (fun h => h ▸ ⟨t.realize v,
        (BoundedMetaFormula.realize_openZero φ t v).mp (hv _ (Multiset.mem_cons_self _ _))⟩)
      (fun h => hv χ (Multiset.mem_cons_of_mem h))
/-- Invertibility of `exL` at a variable `y`. -/
theorem G3cProves.inv_exL {φ : BoundedMetaFormula L V 1} (y : V)
    {Γ Δ : Multiset (MetaFormula L V)} (h : G3cProves (.ex φ ::ₘ Γ) Δ) :
    G3cProves (φ.openZero (.var y) ::ₘ Γ) Δ := h.inv_exL_term (.var y)
end Admissible

/-! ### Non-Vacuity and Separation Witnesses -/
section Witnesses
/-- Arity-indexed function symbols for `sampleLang` (one constant symbol `const`). -/
inductive SampleFunc : ℕ → Type
  /-- Constant symbol $c$ of arity $0$. -/
  | const : SampleFunc 0

/-- Arity-indexed relation symbols for `sampleLang` (one unary predicate `pred`). -/
inductive SampleRel : ℕ → Type
  /-- Unary predicate symbol $P$ of arity $1$. -/
  | pred : SampleRel 1

/-- Sample countable first-order language with one constant symbol and one unary relation. -/
def sampleLang : Language.{0, 0} where Functions := SampleFunc; Relations := SampleRel
/-- The constant term `c` in `sampleLang`. -/
def sampleConst : sampleLang.Term ℕ := .func SampleFunc.const Fin.elim0
/-- The open unary formula $P(x_0)$ in `sampleLang` with one bound variable. -/
def sampleUnaryFormula : BoundedMetaFormula sampleLang ℕ 1 :=
  .atom (L := sampleLang) (SampleRel.pred : sampleLang.Relations 1) ![.var (.inr 0)]
private theorem freeVars_sampleUnary : sampleUnaryFormula.freeVars = ∅ := by
  ext x
  dsimp only [sampleUnaryFormula, BoundedMetaFormula.freeVars]
  simp only [Set.mem_iUnion, Fin.exists_fin_one, Matrix.cons_val_zero, termFreeVars,
    Set.mem_empty_iff_false]

/-- Concrete universal instantiation witness: $\forall x\, P(x) \vdash_{\mathrm{G3c}} P(c)$. -/
theorem sample_all_to_const :
    G3cProves {.all sampleUnaryFormula} {sampleUnaryFormula.openZero sampleConst} := by
  refine G3cProves.allL sampleUnaryFormula sampleConst 0
    {sampleUnaryFormula.openZero sampleConst} ?_
  rw [Multiset.cons_swap]
  exact G3cProves.ax (sampleUnaryFormula.openZero sampleConst) {.all sampleUnaryFormula} 0

/-- Concrete eigenvariable witness: $\forall x\, P(x) \vdash_{\mathrm{G3c}} \forall y\, P(y)$. -/
theorem sample_all_self : G3cProves {.all sampleUnaryFormula} {.all sampleUnaryFormula} := by
  refine G3cProves.allR sampleUnaryFormula 0 {.all sampleUnaryFormula} 0 ?_ ?_
  · rw [mem_sequentFreeVars_iff]; rintro (⟨φ, hφ, h0⟩ | ⟨ψ, hψ, h0⟩)
    · obtain rfl : φ = .all sampleUnaryFormula := by simpa using hφ
      rw [BoundedMetaFormula.freeVars_all, freeVars_sampleUnary] at h0; exact h0
    · obtain rfl : ψ = .all sampleUnaryFormula := by simpa using hψ
      rw [BoundedMetaFormula.freeVars_all, freeVars_sampleUnary] at h0; exact h0
  · refine G3cProves.allL sampleUnaryFormula (.var 0) 0 {sampleUnaryFormula.openZero (.var 0)} ?_
    rw [Multiset.cons_swap]
    exact G3cProves.ax (sampleUnaryFormula.openZero (.var 0)) {.all sampleUnaryFormula} 0

/-- Concrete existential witness: $\exists x\, P(x) \vdash_{\mathrm{G3c}} \exists y\, P(y)$. -/
theorem sample_ex_self : G3cProves {.ex sampleUnaryFormula} {.ex sampleUnaryFormula} := by
  refine G3cProves.exL sampleUnaryFormula 0 0 {.ex sampleUnaryFormula} ?_ ?_
  · rw [mem_sequentFreeVars_iff]; rintro (⟨φ, hφ, h0⟩ | ⟨ψ, hψ, h0⟩)
    · obtain rfl : φ = .ex sampleUnaryFormula := by simpa using hφ
      rw [BoundedMetaFormula.freeVars_ex, freeVars_sampleUnary] at h0; exact h0
    · obtain rfl : ψ = .ex sampleUnaryFormula := by simpa using hψ
      rw [BoundedMetaFormula.freeVars_ex, freeVars_sampleUnary] at h0; exact h0
  · refine G3cProves.exR sampleUnaryFormula (.var 0) {sampleUnaryFormula.openZero (.var 0)} 0 ?_
    rw [Multiset.cons_swap]
    exact G3cProves.ax (sampleUnaryFormula.openZero (.var 0)) 0 {.ex sampleUnaryFormula}

@[instance_reducible]
private def sampleNatStructure : sampleLang.Structure ℕ where
  funMap _ _ := 0
  RelMap | SampleRel.pred, ts => ts 0 = 0

/-- Separation witness: $P(x_0) \not\vdash_{\mathrm{G3c}} \forall y\, P(y)$. -/
theorem sample_open_not_all :
    ¬ G3cProves {sampleUnaryFormula.openZero (.var 0)} {.all sampleUnaryFormula} := by
  intro hprov
  let _ : sampleLang.Structure ℕ := sampleNatStructure
  have hsound := G3cProves.sound_at ℕ hprov id
  have hsat : ∀ φ ∈ ({sampleUnaryFormula.openZero (.var 0)} : Multiset (MetaFormula sampleLang ℕ)),
      φ.Realize id Fin.elim0 := by
    intro φ hφ; rw [Multiset.mem_singleton] at hφ; subst hφ
    rw [BoundedMetaFormula.realize_openZero, sampleUnaryFormula]; change (0 : ℕ) = 0; rfl
  rcases hsound hsat with ⟨ψ, hψ, hψ_sat⟩
  rw [Multiset.mem_singleton] at hψ; subst hψ
  have h1 := (BoundedMetaFormula.realize_all (M := ℕ) id Fin.elim0 sampleUnaryFormula).mp hψ_sat 1
  rw [sampleUnaryFormula] at h1; change (1 : ℕ) = 0 at h1; cases h1
end Witnesses
end Papers.arxiv_2301_02125
