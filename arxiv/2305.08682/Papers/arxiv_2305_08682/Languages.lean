module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Hetzl, Jannik Vierling,
   "Quantifier-free induction for lists", arXiv:2305.08682, https://arxiv.org/abs/2305.08682,
   DOI: https://doi.org/10.1007/s00153-024-00923-8. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.MultiSorted.HilbertProof

/-!
# List Languages, Canonical Terms, Bound-Variable Utilities, and Formula Fragments

Formalizes the multi-sorted list signatures $\mathcal{L}_0$, $\mathcal{L}_A$, and $\mathcal{L}_1$,
their canonical language inclusions, list constructor and concatenation terms and realizations,
bound-variable closing and replicate context utilities, and the formula families
$\mathrm{Open}(L)$, $\forall_1(L)$, and $\forall_1\mathrm{Clause}(L)$ from Stefan Hetzl and
Jannik Vierling, *Quantifier-free induction for lists* (`arXiv:2305.08682`, Sections 2–4).

## Main declarations

- **Sorts, languages, inclusions** (`Papers.arxiv_2305_08682`): `ListSort`, `ListBaseFunc`,
  `listBaseLang`, `ListPredRel`, `listPredLang`, `ListAppendFunc`, `listAppendLang`,
  `lhomBasePred`, `lhomBaseAppend`, `isInjective_lhomBasePred`, `isInjective_lhomBaseAppend`.
- **Terms & semantics**: `nilTerm`, `consTerm`, `consMultTerm`, `consMultTerm_cons`, `predAAtom`,
  `appendTerm`, `listNilVal`, `listConsVal`, `consMultVal`, `predASet`, `listAppendVal`, and
  `realize_*` lemmas.
- **Context utilities & formula families**: `closeAlls`, `finToBVarReplicate`, `replicateBVarEnv`,
  `sumFin`, `finSigmaToFin`, `finToFinSigma`, `FormulaFamily`, `openFormulas`, `forallOneFormulas`,
  `IsLiteral`, `IsClause`, `IsForallOneClause`, `forallOneClauses`.

## Source correspondence (`paper.tex`, `arXiv:2305.08682`)

- Section 2.1: `FormulaFamily`, `openFormulas`,
  `forallOneFormulas`.
- `\label{def:1}`: `ListSort`, `ListBaseFunc`, `listBaseLang`.
- Section 3 (`cons(t_1, ..., t_n; T)`): `consMultTerm`, `consMultTerm_zero`, `consMultTerm_succ`,
  `consMultTerm_cons`.
- `\label{def:language_list_base_with_unary_predicate}`: `ListPredRel`, `listPredLang`,
  `predAAtom`.
- Section 3 clause conjecture: `IsLiteral`, `IsClause`, `IsForallOneClause`, `forallOneClauses`.
- `\label{def:theory_list_append}` (language part): `ListAppendFunc`, `listAppendLang`,
  `appendTerm`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v u' v' w₁ z₁

namespace Papers.arxiv_2305_08682

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage

/-! ### 1. Sorts, Languages, and Canonical Embeddings -/

/-- Sorts of the many-sorted list language: element sort `.elem` ($\mathsf{i}$) and list sort
`.list` ($\mathsf{list}$). -/
inductive ListSort : Type
  /-- Element sort ($\mathsf{i}$). -/ | elem : ListSort
  /-- List sort ($\mathsf{list}$). -/ | list : ListSort
  deriving DecidableEq, Inhabited

/-- Finite type instance on `ListSort`. -/
instance instFintypeListSort : Fintype ListSort := ⟨{.elem, .list}, fun x ↦ by cases x <;> simp⟩

/-- Function symbols of $\mathcal{L}_0$: `nil : list` and `cons : elem × list → list`. -/
inductive ListBaseFunc : (n : ℕ) → (Fin n → ListSort) → ListSort → Type
  /-- Constant `nil : list`. -/ | nil : ListBaseFunc 0 Fin.elim0 .list
  /-- Constructor `cons : elem × list → list`. -/ | cons : ListBaseFunc 2 ![.elem, .list] .list

/-- Base list language $\mathcal{L}_0$ with `nil` and `cons` and no relation symbols. -/
def listBaseLang : FirstOrder.MSLanguage.{0, 0, 0} ListSort := ⟨ListBaseFunc, fun _ _ ↦ PEmpty⟩

/-- Definitional unfolding of `listBaseLang`. -/
lemma listBaseLang_def : listBaseLang = ⟨ListBaseFunc, fun _ _ ↦ PEmpty⟩ := rfl

/-- Relation symbols of $\mathcal{L}_A$: unary predicate `predA` on `.list`. -/
inductive ListPredRel : (n : ℕ) → (Fin n → ListSort) → Type
  /-- Unary predicate symbol `A` on `.list`. -/ | predA : ListPredRel 1 ![.list]

/-- Expansion $\mathcal{L}_A$ of $\mathcal{L}_0$ by unary predicate `predA` on `.list`. -/
def listPredLang : FirstOrder.MSLanguage.{0, 0, 0} ListSort := ⟨ListBaseFunc, ListPredRel⟩

/-- Definitional unfolding of `listPredLang`. -/
lemma listPredLang_def : listPredLang = ⟨ListBaseFunc, ListPredRel⟩ := rfl

/-- Function symbols of $\mathcal{L}_1$: `nil`, `cons`, and `append : list × list → list`. -/
inductive ListAppendFunc : (n : ℕ) → (Fin n → ListSort) → ListSort → Type
  /-- Constant `nil : list`. -/ | nil : ListAppendFunc 0 Fin.elim0 .list
  /-- Constructor `cons : elem × list → list`. -/ | cons : ListAppendFunc 2 ![.elem, .list] .list
  /-- Concatenation `append`. -/ | append : ListAppendFunc 2 ![.list, .list] .list

/-- Expansion $\mathcal{L}_1$ of $\mathcal{L}_0$ by binary concatenation `append`. -/
def listAppendLang : FirstOrder.MSLanguage.{0, 0, 0} ListSort :=
  ⟨ListAppendFunc, fun _ _ ↦ PEmpty⟩

/-- Definitional unfolding of `listAppendLang`. -/
lemma listAppendLang_def : listAppendLang = ⟨ListAppendFunc, fun _ _ ↦ PEmpty⟩ := rfl

/-- Canonical inclusion $\mathcal{L}_0 \to^{\mathcal{L}} \mathcal{L}_A$. -/
def lhomBasePred : listBaseLang →ᴸ listPredLang where
  onFunction := id
  onRelation r := r.elim

@[simp, grind =] lemma lhomBasePred_onFunction {n : ℕ} {σ : Fin n → ListSort} {s : ListSort}
    (f : listBaseLang.Functions n σ s) : lhomBasePred.onFunction f = f := rfl

/-- Canonical inclusion $\mathcal{L}_0 \to^{\mathcal{L}} \mathcal{L}_1$. -/
def lhomBaseAppend : listBaseLang →ᴸ listAppendLang where
  onFunction | .nil => .nil | .cons => .cons
  onRelation r := r.elim

@[simp, grind =] lemma lhomBaseAppend_onFunction_nil :
    lhomBaseAppend.onFunction ListBaseFunc.nil = ListAppendFunc.nil := rfl
@[simp, grind =] lemma lhomBaseAppend_onFunction_cons :
    lhomBaseAppend.onFunction ListBaseFunc.cons = ListAppendFunc.cons := rfl

/-- The inclusion `lhomBasePred : listBaseLang →ᴸ listPredLang` is injective. -/
theorem isInjective_lhomBasePred : lhomBasePred.IsInjective :=
  ⟨fun {_ _ _} _ _ h ↦ h, fun {_ _} r ↦ r.elim⟩

/-- The inclusion `lhomBaseAppend : listBaseLang →ᴸ listAppendLang` is injective. -/
theorem isInjective_lhomBaseAppend : lhomBaseAppend.IsInjective := by
  refine ⟨fun {n σ s} f₁ f₂ h ↦ ?_, fun {_ _} r ↦ r.elim⟩; cases f₁ <;> cases f₂ <;> rfl

/-! ### 2. Canonical Terms and Semantic Realizations -/

section TermsAndSemantics

variable {L : MSLanguage.{u, v, 0} ListSort} {L' : MSLanguage.{u', v', 0} ListSort}
  {α : ListSort → Type z₁}

/-- Term for `nil` in any language receiving `ϕ : listBaseLang →ᴸ L`. -/
def nilTerm (ϕ : listBaseLang →ᴸ L) {α : ListSort → Type z₁} : L.MSTerm α .list :=
  .func (ϕ.onFunction (ListBaseFunc.nil : listBaseLang.Functions 0 Fin.elim0 .list))
    (fun i ↦ i.elim0)

/-- Definitional unfolding of `nilTerm`. -/
lemma nilTerm_def (ϕ : listBaseLang →ᴸ L) {α : ListSort → Type z₁} : nilTerm (α := α) ϕ =
    .func (ϕ.onFunction (ListBaseFunc.nil : listBaseLang.Functions 0 Fin.elim0 .list))
      (fun i ↦ i.elim0) := rfl

/-- Term for `cons(x, t)` in any language receiving `ϕ : listBaseLang →ᴸ L`. -/
def consTerm (ϕ : listBaseLang →ᴸ L) {α : ListSort → Type z₁}
    (x : L.MSTerm α .elem) (t : L.MSTerm α .list) : L.MSTerm α .list :=
  .func (ϕ.onFunction (ListBaseFunc.cons : listBaseLang.Functions 2 ![.elem, .list] .list))
    (fun | ⟨0, _⟩ => x | ⟨1, _⟩ => t)

/-- Definitional unfolding of `consTerm`. -/
lemma consTerm_def (ϕ : listBaseLang →ᴸ L) {α : ListSort → Type z₁}
    (x : L.MSTerm α .elem) (t : L.MSTerm α .list) : consTerm ϕ x t =
    .func (ϕ.onFunction (ListBaseFunc.cons : listBaseLang.Functions 2 ![.elem, .list] .list))
      (fun | ⟨0, _⟩ => x | ⟨1, _⟩ => t) := rfl

/-- Iterated right-to-left `cons` term $\mathit{cons}(x_0, \dots, x_{k-1}; t)$. -/
def consMultTerm (ϕ : listBaseLang →ᴸ L) {α : ListSort → Type z₁} :
    ∀ {k : ℕ}, (Fin k → L.MSTerm α .elem) → L.MSTerm α .list → L.MSTerm α .list
  | 0, _, t => t
  | n + 1, xs, t => consMultTerm ϕ (Fin.init xs) (consTerm ϕ (xs (Fin.last n)) t)

@[simp, grind =] lemma consMultTerm_zero (ϕ : listBaseLang →ᴸ L)
    (xs : Fin 0 → L.MSTerm α .elem) (t : L.MSTerm α .list) : consMultTerm ϕ xs t = t := rfl
@[simp] lemma consMultTerm_succ (ϕ : listBaseLang →ᴸ L) {n : ℕ}
    (xs : Fin (n + 1) → L.MSTerm α .elem) (t : L.MSTerm α .list) :
    consMultTerm ϕ xs t = consMultTerm ϕ (Fin.init xs) (consTerm ϕ (xs (Fin.last n)) t) := rfl

/-- Equivalence between right-to-left `consMultTerm` and left-to-right prepending. -/
lemma consMultTerm_cons (ϕ : listBaseLang →ᴸ L) :
    ∀ {k : ℕ} (xs : Fin (k + 1) → L.MSTerm α .elem) (t : L.MSTerm α .list),
      consMultTerm ϕ xs t = consTerm ϕ (xs 0) (consMultTerm ϕ (Fin.tail xs) t)
  | 0, _, _ => rfl
  | _ + 1, xs, t => by
    rw [consMultTerm_succ,
      consMultTerm_cons ϕ (Fin.init xs) (consTerm ϕ (xs (Fin.last _)) t)]; rfl

/-- Atomic predicate formula $A(t)$ in $\mathcal{L}_A$. -/
def predAAtom {α : ListSort → Type z₁} {Γ : List ListSort}
    (t : listPredLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .list) : listPredLang.MSBoundedFormula α Γ :=
  .rel (ListPredRel.predA : listPredLang.Relations 1 ![.list]) (fun | ⟨0, _⟩ => t)

/-- Definitional unfolding of `predAAtom`. -/
lemma predAAtom_def {α : ListSort → Type z₁} {Γ : List ListSort}
    (t : listPredLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .list) : predAAtom t =
    .rel (ListPredRel.predA : listPredLang.Relations 1 ![.list]) (fun | ⟨0, _⟩ => t) := rfl

/-- Concatenation term $t_1 \frown t_2$ in $\mathcal{L}_1$. -/
def appendTerm {α : ListSort → Type z₁}
    (t₁ t₂ : listAppendLang.MSTerm α .list) : listAppendLang.MSTerm α .list :=
  .func (ListAppendFunc.append : listAppendLang.Functions 2 ![.list, .list] .list)
    (fun | ⟨0, _⟩ => t₁ | ⟨1, _⟩ => t₂)

/-- Definitional unfolding of `appendTerm`. -/
lemma appendTerm_def {α : ListSort → Type z₁} (t₁ t₂ : listAppendLang.MSTerm α .list) :
    appendTerm t₁ t₂ =
      .func (ListAppendFunc.append : listAppendLang.Functions 2 ![.list, .list] .list)
        (fun | ⟨0, _⟩ => t₁ | ⟨1, _⟩ => t₂) := rfl

@[simp] lemma relabel_nilTerm (ϕ : listBaseLang →ᴸ L) {β : ListSort → Type*}
    (g : ∀ ⦃s⦄, α s → β s) : (nilTerm (α := α) ϕ).relabel g = nilTerm ϕ :=
  congrArg (MSTerm.func _) (funext fun i ↦ i.elim0)
@[simp] lemma relabel_consTerm (ϕ : listBaseLang →ᴸ L) {β : ListSort → Type*}
    (g : ∀ ⦃s⦄, α s → β s) (x : L.MSTerm α .elem) (t : L.MSTerm α .list) :
    (consTerm ϕ x t).relabel g = consTerm ϕ (x.relabel g) (t.relabel g) :=
  congrArg (MSTerm.func _) (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
@[simp] lemma relabel_consMultTerm (ϕ : listBaseLang →ᴸ L) {β : ListSort → Type*}
    (g : ∀ ⦃s⦄, α s → β s) : ∀ {k : ℕ} (xs : Fin k → L.MSTerm α .elem) (t : L.MSTerm α .list),
      (consMultTerm ϕ xs t).relabel g = consMultTerm ϕ (fun i ↦ (xs i).relabel g) (t.relabel g)
  | 0, _, _ => rfl
  | _ + 1, xs, t => by
    rw [consMultTerm_succ, relabel_consMultTerm ϕ g, relabel_consTerm, consMultTerm_succ]; rfl
@[simp] lemma onTerm_nilTerm (ψ : L →ᴸ L') (ϕ : listBaseLang →ᴸ L) :
    ψ.onTerm (nilTerm (α := α) ϕ) = nilTerm (ψ.comp ϕ) :=
  congrArg (MSTerm.func _) (funext fun i ↦ i.elim0)
@[simp] lemma onTerm_consTerm (ψ : L →ᴸ L') (ϕ : listBaseLang →ᴸ L)
    (x : L.MSTerm α .elem) (t : L.MSTerm α .list) :
    ψ.onTerm (consTerm ϕ x t) = consTerm (ψ.comp ϕ) (ψ.onTerm x) (ψ.onTerm t) :=
  congrArg (MSTerm.func _) (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
@[simp] lemma onTerm_consMultTerm (ψ : L →ᴸ L') (ϕ : listBaseLang →ᴸ L) :
    ∀ {k : ℕ} (xs : Fin k → L.MSTerm α .elem) (t : L.MSTerm α .list),
      ψ.onTerm (consMultTerm ϕ xs t) =
        consMultTerm (ψ.comp ϕ) (fun i ↦ ψ.onTerm (xs i)) (ψ.onTerm t)
  | 0, _, _ => rfl
  | _ + 1, xs, t => by
    rw [consMultTerm_succ, onTerm_consMultTerm ψ ϕ, onTerm_consTerm, consMultTerm_succ]; rfl

/-- Semantic interpretation of `nil` in `M` along `ϕ : listBaseLang →ᴸ L`. -/
def listNilVal (ϕ : listBaseLang →ᴸ L) (M : ListSort → Type w₁) [L.MSStructure M] : M .list :=
  MSStructure.funMap (ϕ.onFunction (ListBaseFunc.nil : listBaseLang.Functions 0 Fin.elim0 .list))
    (fun i ↦ i.elim0)

/-- Definitional unfolding of `listNilVal`. -/
lemma listNilVal_def (ϕ : listBaseLang →ᴸ L) (M : ListSort → Type w₁) [L.MSStructure M] :
    listNilVal ϕ M = MSStructure.funMap
      (ϕ.onFunction (ListBaseFunc.nil : listBaseLang.Functions 0 Fin.elim0 .list))
      (fun i ↦ i.elim0) := rfl

/-- Semantic interpretation of `cons` in `M` along `ϕ : listBaseLang →ᴸ L`. -/
def listConsVal (ϕ : listBaseLang →ᴸ L) (M : ListSort → Type w₁) [L.MSStructure M]
    (a : M .elem) (l : M .list) : M .list :=
  MSStructure.funMap (ϕ.onFunction
    (ListBaseFunc.cons : listBaseLang.Functions 2 ![.elem, .list] .list))
    (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => l)

/-- Definitional unfolding of `listConsVal`. -/
lemma listConsVal_def (ϕ : listBaseLang →ᴸ L) (M : ListSort → Type w₁) [L.MSStructure M]
    (a : M .elem) (l : M .list) : listConsVal ϕ M a l = MSStructure.funMap
    (ϕ.onFunction (ListBaseFunc.cons : listBaseLang.Functions 2 ![.elem, .list] .list))
    (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => l) := rfl

@[simp, grind =] lemma listNilVal_comp (ψ : L →ᴸ L') (ϕ : listBaseLang →ᴸ L)
    (M : ListSort → Type w₁) [MSStructure L M] [MSStructure L' M] [ψ.IsExpansionOn M] :
    listNilVal (ψ.comp ϕ) M = listNilVal ϕ M :=
  ψ.map_onFunction (ϕ.onFunction (ListBaseFunc.nil : listBaseLang.Functions 0 Fin.elim0 .list))
    (fun i ↦ i.elim0)
@[simp, grind =] lemma listConsVal_comp (ψ : L →ᴸ L') (ϕ : listBaseLang →ᴸ L)
    (M : ListSort → Type w₁) [MSStructure L M] [MSStructure L' M] [ψ.IsExpansionOn M] :
    listConsVal (ψ.comp ϕ) M = listConsVal ϕ M :=
  funext fun a ↦ funext fun l ↦ ψ.map_onFunction
    (ϕ.onFunction (ListBaseFunc.cons : listBaseLang.Functions 2 ![.elem, .list] .list))
    (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => l)

/-- Semantic iterated `cons` operation corresponding to `consMultTerm`. -/
def consMultVal {M : ListSort → Type w₁} (consVal : M .elem → M .list → M .list) :
    ∀ {k : ℕ}, (Fin k → M .elem) → M .list → M .list
  | 0, _, l => l
  | n + 1, xs, l => consMultVal consVal (Fin.init xs) (consVal (xs (Fin.last n)) l)

@[simp, grind =] lemma consMultVal_zero {M : ListSort → Type w₁}
    (consVal : M .elem → M .list → M .list) (xs : Fin 0 → M .elem) (l : M .list) :
    consMultVal consVal xs l = l := rfl
@[simp] lemma consMultVal_succ {M : ListSort → Type w₁}
    (consVal : M .elem → M .list → M .list) {n : ℕ}
    (xs : Fin (n + 1) → M .elem) (l : M .list) :
    consMultVal consVal xs l =
      consMultVal consVal (Fin.init xs) (consVal (xs (Fin.last n)) l) := rfl

/-- Left-to-right characterization of `consMultVal`. -/
lemma consMultVal_cons {M : ListSort → Type w₁} (consVal : M .elem → M .list → M .list) :
    ∀ {k : ℕ} (xs : Fin (k + 1) → M .elem) (l : M .list),
      consMultVal consVal xs l = consVal (xs 0) (consMultVal consVal (Fin.tail xs) l)
  | 0, _, _ => rfl
  | _ + 1, xs, l => by
    rw [consMultVal_succ,
      consMultVal_cons consVal (Fin.init xs) (consVal (xs (Fin.last _)) l)]; rfl

/-- Semantic subset interpreting `predA` in a `listPredLang`-structure `M`. -/
def predASet (M : ListSort → Type w₁) [listPredLang.MSStructure M] : Set (M .list) :=
  { l | (fun | ⟨0, _⟩ => l) ∈ MSStructure.relMap (L := listPredLang)
      (ListPredRel.predA : listPredLang.Relations 1 ![.list]) }

/-- Definitional unfolding of `predASet`. -/
lemma predASet_def (M : ListSort → Type w₁) [listPredLang.MSStructure M] :
    predASet M = { l | (fun | ⟨0, _⟩ => l) ∈ MSStructure.relMap (L := listPredLang)
      (ListPredRel.predA : listPredLang.Relations 1 ![.list]) } := rfl

/-- Semantic interpretation of `append` in a `listAppendLang`-structure `M`. -/
def listAppendVal (M : ListSort → Type w₁) [listAppendLang.MSStructure M]
    (l₁ l₂ : M .list) : M .list :=
  MSStructure.funMap (L := listAppendLang)
    (ListAppendFunc.append : listAppendLang.Functions 2 ![.list, .list] .list)
    (fun | ⟨0, _⟩ => l₁ | ⟨1, _⟩ => l₂)

/-- Definitional unfolding of `listAppendVal`. -/
lemma listAppendVal_def (M : ListSort → Type w₁) [listAppendLang.MSStructure M]
    (l₁ l₂ : M .list) : listAppendVal M l₁ l₂ = MSStructure.funMap (L := listAppendLang)
      (ListAppendFunc.append : listAppendLang.Functions 2 ![.list, .list] .list)
      (fun | ⟨0, _⟩ => l₁ | ⟨1, _⟩ => l₂) := rfl

@[simp, grind =] lemma realize_nilTerm (ϕ : listBaseLang →ᴸ L) {M : ListSort → Type w₁}
    [L.MSStructure M] (v : ∀ s, α s → M s) : (nilTerm ϕ).realize v = listNilVal ϕ M :=
  congrArg (MSStructure.funMap _) (funext fun i ↦ i.elim0)
@[simp, grind =] lemma realize_consTerm (ϕ : listBaseLang →ᴸ L) {M : ListSort → Type w₁}
    [L.MSStructure M] (v : ∀ s, α s → M s) (x : L.MSTerm α .elem) (t : L.MSTerm α .list) :
    (consTerm ϕ x t).realize v = listConsVal ϕ M (x.realize v) (t.realize v) :=
  congrArg (MSStructure.funMap _) (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
@[simp, grind =] lemma realize_consMultTerm (ϕ : listBaseLang →ᴸ L) {M : ListSort → Type w₁}
    [L.MSStructure M] (v : ∀ s, α s → M s) :
    ∀ {k : ℕ} (xs : Fin k → L.MSTerm α .elem) (t : L.MSTerm α .list),
      (consMultTerm ϕ xs t).realize v =
        consMultVal (listConsVal ϕ M) (fun i ↦ (xs i).realize v) (t.realize v)
  | 0, _, _ => rfl
  | _ + 1, xs, t => by
    rw [consMultTerm_succ, realize_consMultTerm ϕ v, realize_consTerm, consMultVal_succ]; rfl
@[simp, grind =] lemma realize_predAAtom {M : ListSort → Type w₁} [listPredLang.MSStructure M]
    {Γ : List ListSort} (t : listPredLang.MSTerm (fun s ↦ α s ⊕ BVar Γ s) .list)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (predAAtom t).Realize v xs ↔ t.realize (fun s ↦ Sum.elim (v s) (@xs s)) ∈ predASet M := by
  refine iff_of_eq (congrArg (· ∈ MSStructure.relMap (L := listPredLang) ListPredRel.predA) ?_)
  funext i; match i with | ⟨0, _⟩ => rfl
@[simp, grind =] lemma realize_appendTerm {M : ListSort → Type w₁} [listAppendLang.MSStructure M]
    (v : ∀ s, α s → M s) (t₁ t₂ : listAppendLang.MSTerm α .list) :
    (appendTerm t₁ t₂).realize v = listAppendVal M (t₁.realize v) (t₂.realize v) :=
  congrArg (MSStructure.funMap _) (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

end TermsAndSemantics

/-! ### 3. Bound-Variable Closing and Replicate Context Utilities -/

section ContextHelpers

variable {L : MSLanguage.{u, v, 0} ListSort} {L' : MSLanguage.{u', v', 0} ListSort}
  {α : ListSort → Type z₁} {M : ListSort → Type w₁}

/-- Universal closure of a bounded formula in context `Δ` to a formula in empty bound context. -/
def closeAlls : ∀ {Δ : List ListSort}, L.MSBoundedFormula α Δ → L.MSFormula α
  | [], φ => φ | s :: _, φ => closeAlls (φ.all s)

@[simp, grind =] lemma closeAlls_nil (φ : L.MSBoundedFormula α []) : closeAlls φ = φ := rfl
@[simp, grind =] lemma closeAlls_cons (s : ListSort) {Δ : List ListSort}
    (φ : L.MSBoundedFormula α (s :: Δ)) : closeAlls φ = closeAlls (φ.all s) := rfl

private lemma bvar_eq_cons_local {N : ListSort → Sort*} {s₀ : ListSort} {Δ : List ListSort}
    (ys : ∀ ⦃s⦄, BVar (s₀ :: Δ) s → N s) :
    ys = BVar.cons (ys .zero) (fun ⦃_⦄ w ↦ ys w.succ) := by funext _; funext u; cases u <;> rfl

/-- Semantic characterization of `closeAlls`. -/
@[simp, grind =] theorem realize_closeAlls_iff [L.MSStructure M] :
    ∀ {Δ : List ListSort} (φ : L.MSBoundedFormula α Δ) (v : ∀ s, α s → M s),
      MSBoundedFormula.Realize (closeAlls φ) v BVar.elimNil ↔
        ∀ xs : (∀ ⦃s⦄, BVar Δ s → M s), φ.Realize v xs
  | [], φ, v => ⟨fun h xs ↦ by rw [BVar.eq_elimNil xs]; exact h, fun h ↦ h BVar.elimNil⟩
  | s :: Δ, φ, v => by
    rw [closeAlls_cons, realize_closeAlls_iff (φ.all s) v]
    refine ⟨fun h xs ↦ ?_, fun h xs a ↦ h (BVar.cons a xs)⟩
    rw [bvar_eq_cons_local xs]; exact (MSBoundedFormula.realize_all.mp (h _)) (xs .zero)

/-- A closed-free bounded formula `φ` is Hilbert-provable iff `closeAlls φ` is. -/
theorem hilbertProves_closeAlls_iff {T : L.MSTheory} :
    ∀ {Δ : List ListSort} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Δ),
      T.HilbertProves φ ↔ T.HilbertProves (closeAlls φ)
  | [], _ => Iff.rfl
  | s :: _, φ => ⟨fun h ↦ (hilbertProves_closeAlls_iff (φ.all s)).mp (.gen s h),
      fun h ↦ MSTheory.HilbertProves.all_self ((hilbertProves_closeAlls_iff (φ.all s)).mpr h)⟩

@[simp, grind =] lemma onBoundedFormula_closeAlls (ψ : L →ᴸ L') :
    ∀ {Δ : List ListSort} (φ : L.MSBoundedFormula α Δ),
      ψ.onBoundedFormula (closeAlls φ) = closeAlls (ψ.onBoundedFormula φ)
  | [], _ => rfl
  | s :: _, φ => by rw [closeAlls_cons, onBoundedFormula_closeAlls ψ (φ.all s)]; rfl

/-- Embeds `Fin k` into the replicated bound-variable context `List.replicate k s`. -/
def finToBVarReplicate : ∀ {k : ℕ} (s : ListSort), Fin k → BVar (List.replicate k s) s
  | 0, _, i => i.elim0
  | _ + 1, _, ⟨0, _⟩ => .zero
  | _ + 1, s, ⟨n + 1, h⟩ => (finToBVarReplicate s ⟨n, Nat.lt_of_succ_lt_succ h⟩).succ

/-- Converts a `Fin k → N s₀` tuple into a bound-variable assignment on `List.replicate k s₀`. -/
def replicateBVarEnv {N : ListSort → Sort*} {s₀ : ListSort} :
    ∀ {k : ℕ}, (Fin k → N s₀) → ∀ ⦃s⦄, BVar (List.replicate k s₀) s → N s
  | 0, _, _, u => nomatch u
  | _ + 1, as, _, .zero => as 0
  | _ + 1, as, _, .succ u => replicateBVarEnv (fun i ↦ as i.succ) u

@[simp, grind =] lemma replicateBVarEnv_zero {N : ListSort → Sort*} {s₀ : ListSort}
    {k : ℕ} (as : Fin (k + 1) → N s₀) : replicateBVarEnv as BVar.zero = as 0 := rfl
@[simp, grind =] lemma replicateBVarEnv_succ {N : ListSort → Sort*} {s₀ : ListSort}
    {k : ℕ} (as : Fin (k + 1) → N s₀) {s : ListSort} (u : BVar (List.replicate k s₀) s) :
    replicateBVarEnv as u.succ = replicateBVarEnv (fun i ↦ as i.succ) u := rfl
@[simp, grind =] lemma replicateBVarEnv_finToBVarReplicate {N : ListSort → Sort*} {s₀ : ListSort} :
    ∀ {k : ℕ} (as : Fin k → N s₀) (i : Fin k),
      replicateBVarEnv as (finToBVarReplicate s₀ i) = as i
  | 0, _, i => i.elim0 | _ + 1, _, ⟨0, _⟩ => rfl
  | _ + 1, as, ⟨n + 1, h⟩ =>
    replicateBVarEnv_finToBVarReplicate (fun j ↦ as j.succ) ⟨n, Nat.lt_of_succ_lt_succ h⟩

/-- Reconstructing a bound-variable assignment on `List.replicate k s₀` from its `Fin k` samples. -/
lemma replicateBVarEnv_finToBVarReplicate_eq {N : ListSort → Sort*} {s₀ : ListSort} :
    ∀ {k : ℕ} (ys : ∀ ⦃s⦄, BVar (List.replicate k s₀) s → N s),
      replicateBVarEnv (fun i ↦ ys (finToBVarReplicate s₀ i)) = ys
  | 0, _ => funext fun _ ↦ funext fun u ↦ nomatch u
  | _ + 1, ys => funext fun s ↦ funext fun u ↦ by
    cases u with
    | zero => rfl
    | succ w =>
      exact congrFun (congrFun (replicateBVarEnv_finToBVarReplicate_eq
        (fun ⦃_⦄ z ↦ ys z.succ)) s) w

/-- Universal quantification over `∀ ⦃s⦄, BVar (List.replicate k s₀) s → N s` reduces to
`Fin k → N s₀`. -/
lemma forall_replicateBVarEnv_iff {N : ListSort → Sort*} {s₀ : ListSort} {k : ℕ}
    (P : (Fin k → N s₀) → Prop) :
    (∀ ys : (∀ ⦃s⦄, BVar (List.replicate k s₀) s → N s),
        P (fun i ↦ ys (finToBVarReplicate s₀ i))) ↔ ∀ as : Fin k → N s₀, P as :=
  ⟨fun h as ↦ by simpa only [replicateBVarEnv_finToBVarReplicate] using h (replicateBVarEnv as),
   fun h ys ↦ h _⟩

/-- Realization of `BVar.appendEnv (replicateBVarEnv ts) tail`. -/
lemma realize_appendEnv_replicateBVarEnv [L.MSStructure M] {s₀ : ListSort}
    {Δ Γ : List ListSort} :
    ∀ {k : ℕ} (ts : Fin k → L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s₀)
      (tail : ∀ ⦃s⦄, BVar Δ s → L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s)
      (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s),
      (fun ⦃_⦄ u ↦ (BVar.appendEnv (replicateBVarEnv ts) tail u).realize
          (fun r ↦ Sum.elim (v r) (@xs r))) =
        BVar.appendEnv
          (replicateBVarEnv fun i ↦ (ts i).realize (fun r ↦ Sum.elim (v r) (@xs r)))
          (fun ⦃_⦄ w ↦ (tail w).realize (fun r ↦ Sum.elim (v r) (@xs r)))
  | 0, _, _, _, _ => rfl
  | _ + 1, ts, tail, v, xs => by
    funext s; funext u; cases u with
    | zero => rfl
    | succ w => exact congrFun (congrFun (realize_appendEnv_replicateBVarEnv
        (fun i ↦ ts i.succ) tail v xs) s) w

/-- Sum of a finite tuple of natural numbers `p : Fin m → ℕ`. -/
def sumFin : ∀ {m : ℕ}, (Fin m → ℕ) → ℕ
  | 0, _ => 0 | _ + 1, p => p 0 + sumFin (fun i ↦ p i.succ)

/-- Embeds `(i, j)` with `i : Fin m` and `j : Fin (p i)` into `Fin (sumFin p)`. -/
def finSigmaToFin : ∀ {m : ℕ} {p : Fin m → ℕ} (i : Fin m), Fin (p i) → Fin (sumFin p)
  | 0, _, i, _ => i.elim0
  | _ + 1, p, ⟨0, _⟩, j => Fin.castAdd (sumFin fun r ↦ p r.succ) j
  | _ + 1, p, ⟨k + 1, h⟩, j =>
      Fin.natAdd (p 0) (finSigmaToFin (p := fun r ↦ p r.succ) ⟨k, Nat.lt_of_succ_lt_succ h⟩ j)

/-- Inverse decomposition from `Fin (sumFin p)` into `(i : Fin m) × Fin (p i)`. -/
def finToFinSigma : ∀ {m : ℕ} (p : Fin m → ℕ), Fin (sumFin p) → Σ i : Fin m, Fin (p i)
  | 0, _, k => k.elim0
  | _ + 1, p, k => if h : k.val < p 0 then ⟨0, ⟨k.val, h⟩⟩ else
      let r := finToFinSigma (fun i ↦ p i.succ) ⟨k.val - p 0, by
        have hk := k.isLt; simp only [sumFin] at hk; omega⟩
      ⟨r.1.succ, r.2⟩

private lemma finToFinSigma_finSigmaToFin :
    ∀ {m : ℕ} (p : Fin m → ℕ) (i : Fin m) (j : Fin (p i)),
      finToFinSigma p (finSigmaToFin i j) = ⟨i, j⟩
  | 0, _, i, _ => i.elim0
  | _ + 1, p, ⟨0, _⟩, j => by
    dsimp only [finSigmaToFin, finToFinSigma]; split_ifs with h
    · exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))
    · exact absurd j.isLt h
  | _ + 1, p, ⟨k + 1, hk⟩, j => by
    dsimp only [finSigmaToFin, finToFinSigma]; split_ifs with h
    · simp only [Fin.val_natAdd] at h; omega
    · have ih := finToFinSigma_finSigmaToFin (fun r ↦ p r.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ j
      have hmk : (⟨(Fin.natAdd (p 0) (finSigmaToFin (p := fun r ↦ p r.succ)
          ⟨k, Nat.lt_of_succ_lt_succ hk⟩ j)).val - p 0, by simp⟩ :
          Fin (sumFin fun r ↦ p r.succ)) =
          finSigmaToFin (p := fun r ↦ p r.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ j :=
        Fin.ext (by simp)
      rw [hmk, ih]; rfl

/-- Universal quantification over `Fin (sumFin p) → β` reduces to dependent `∀ i, Fin (p i) → β`. -/
lemma forall_finSigma_iff {β : Type*} {m : ℕ} {p : Fin m → ℕ}
    (P : (∀ i : Fin m, Fin (p i) → β) → Prop) :
    (∀ f : Fin (sumFin p) → β, P (fun i j ↦ f (finSigmaToFin i j))) ↔
      ∀ g : (∀ i : Fin m, Fin (p i) → β), P g := by
  refine ⟨fun h g ↦ ?_, fun h f ↦ h _⟩
  have h1 := h (fun k ↦ let r := finToFinSigma p k; g r.1 r.2)
  have heq : (fun i j ↦ let r := finToFinSigma p (finSigmaToFin i j); g r.1 r.2) = g := by
    funext i j; rw [finToFinSigma_finSigmaToFin]
  rwa [heq] at h1

end ContextHelpers

/-! ### 4. Formula Fragments -/

section FormulaFragments

/-- Dependent family of bounded formulas over `ListSort`. -/
abbrev FormulaFamily (L : MSLanguage.{u, v, 0} ListSort) : Type (max u v) :=
  ∀ Δ : List ListSort, Set (L.MSBoundedFormula (fun _ ↦ Empty) Δ)

/-- Quantifier-free formulas $\mathrm{Open}(L)$. -/
def openFormulas (L : MSLanguage.{u, v, 0} ListSort) : FormulaFamily L := fun _ ↦ { φ | φ.IsQF }

@[simp, grind =] lemma mem_openFormulas_iff {L : MSLanguage.{u, v, 0} ListSort}
    {Δ : List ListSort} {φ : L.MSBoundedFormula (fun _ ↦ Empty) Δ} :
    φ ∈ openFormulas L Δ ↔ φ.IsQF := Iff.rfl

/-- Strict prenex universal formulas $\forall_1(L)$. -/
def forallOneFormulas (L : MSLanguage.{u, v, 0} ListSort) : FormulaFamily L :=
  fun _ ↦ { φ | φ.IsPrenexUniversal }

@[simp, grind =] lemma mem_forallOneFormulas_iff {L : MSLanguage.{u, v, 0} ListSort}
    {Δ : List ListSort} {φ : L.MSBoundedFormula (fun _ ↦ Empty) Δ} :
    φ ∈ forallOneFormulas L Δ ↔ φ.IsPrenexUniversal := Iff.rfl

/-- A bounded formula is a literal if it is atomic or the negation of an atomic formula. -/
def IsLiteral {S : Type*} {L : MSLanguage S} {α : S → Type*} {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) : Prop :=
  φ.IsAtomic ∨ ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsAtomic ∧ φ = ∼ψ

/-- Unfolding characterization of `IsLiteral`. -/
@[grind =] lemma isLiteral_iff {S : Type*} {L : MSLanguage S} {α : S → Type*} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} :
    IsLiteral φ ↔ φ.IsAtomic ∨ ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsAtomic ∧ φ = ∼ψ := Iff.rfl

/-- Every literal is quantifier-free. -/
lemma IsLiteral.isQF {S : Type*} {L : MSLanguage S} {α : S → Type*} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (h : IsLiteral φ) : φ.IsQF := by
  rcases h with ha | ⟨ψ, ha, rfl⟩
  · exact ha.isQF
  · exact ha.isQF.not

/-- Clauses: finite disjunctions of literals (including the empty clause `⊥`). -/
inductive IsClause {S : Type*} {L : MSLanguage S} {α : S → Type*} {Γ : List S} :
    L.MSBoundedFormula α Γ → Prop
  /-- Empty clause `⊥`. -/ | bot : IsClause (⊥ : L.MSBoundedFormula α Γ)
  /-- Single literal. -/ | of_isLiteral {φ : L.MSBoundedFormula α Γ} (h : IsLiteral φ) : IsClause φ
  /-- Binary disjunction. -/ | sup {φ₁ φ₂ : L.MSBoundedFormula α Γ} (h₁ : IsClause φ₁)
      (h₂ : IsClause φ₂) : IsClause (φ₁ ⊔ φ₂)

/-- Every clause is quantifier-free. -/
lemma IsClause.isQF {S : Type*} {L : MSLanguage S} {α : S → Type*} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (h : IsClause φ) : φ.IsQF := by
  induction h with
  | bot => rfl
  | of_isLiteral hl => exact hl.isQF
  | sup _ _ ih₁ ih₂ =>
    simp only [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_sup, Bool.and_eq_true]
    exact ⟨ih₁, ih₂⟩

/-- Finite list disjunctions of clauses are clauses. -/
lemma IsClause.listSup {S : Type*} {L : MSLanguage S} {α : S → Type*} {Γ : List S}
    {l : List (L.MSBoundedFormula α Γ)} (hl : ∀ φ ∈ l, IsClause φ) :
    IsClause (MSBoundedFormula.listSup l) := by
  induction l with
  | nil => exact .bot
  | cons φ l ih => exact .sup (hl φ (.head _)) (ih fun ψ hψ ↦ hl ψ (.tail _ hψ))

/-- Universally quantified clauses $\forall_1 \mathrm{Clause}(L)$. -/
inductive IsForallOneClause {L : MSLanguage.{u, v, 0} ListSort} {α : ListSort → Type z₁} :
    ∀ {Γ : List ListSort}, L.MSBoundedFormula α Γ → Prop
  /-- Unquantified clause. -/ | of_isClause {Γ : List ListSort}
      {φ : L.MSBoundedFormula α Γ} (h : IsClause φ) : IsForallOneClause φ
  /-- Universal quantifier prefix. -/ | all {Γ : List ListSort} (s : ListSort)
      {φ : L.MSBoundedFormula α (s :: Γ)} (h : IsForallOneClause φ) : IsForallOneClause (φ.all s)

/-- Every formula in $\forall_1 \mathrm{Clause}(L)$ is strict prenex universal. -/
theorem IsForallOneClause.isPrenexUniversal {L : MSLanguage.{u, v, 0} ListSort}
    {α : ListSort → Type z₁} {Γ : List ListSort} {φ : L.MSBoundedFormula α Γ}
    (h : IsForallOneClause φ) : φ.IsPrenexUniversal := by
  induction h with | of_isClause hc => exact .of_isQF hc.isQF | all s _ ih => exact .all s ih

/-- Formula family $\forall_1 \mathrm{Clause}(L)$ of universally quantified clauses. -/
def forallOneClauses (L : MSLanguage.{u, v, 0} ListSort) : FormulaFamily L :=
  fun _ ↦ { φ | IsForallOneClause φ }

@[simp, grind =] lemma mem_forallOneClauses_iff {L : MSLanguage.{u, v, 0} ListSort}
    {Δ : List ListSort} {φ : L.MSBoundedFormula (fun _ ↦ Empty) Δ} :
    φ ∈ forallOneClauses L Δ ↔ IsForallOneClause φ := Iff.rfl

end FormulaFragments

end Papers.arxiv_2305_08682
