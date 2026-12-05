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

public import Papers.arxiv_2305_08682.InductionSchemas

/-!
# List Theories, Target Sentences, and Standard `List ℕ` Model (`arXiv:2305.08682`)

Formalizes the base list theory $T_0$, the list-with-append theory $T_1$, the target sentences
studied in Sections 2–4 (case analysis $\mathrm{CA}$, acyclicity, $m$-step induction on $A(X)$,
right identity and associativity of append, single-element and general right cancellation,
left-identity right cancellation, and right decomposition), and the standard `List ℕ` model
establishing non-vacuity of all schemas, from Stefan Hetzl and Jannik Vierling,
*Quantifier-free induction for lists* (`arXiv:2305.08682`, Sections 2–4).

## Main declarations

- **Theories** (`Papers.arxiv_2305_08682`): `listBaseAx1`, `listBaseAx2`, `theoryListBase`,
  `models_theoryListBase_iff`, `listAppendAx1`, `listAppendAx2`, `theoryListAppend`,
  `models_theoryListAppend_iff`.
- **Target sentences**: `caseAnalysisSentence`, `acyclicitySentence`, `bigStepPredASentence`,
  `appendNilRightSentence`, `appendAssocSentence`, `singleElemRightCancelSentence`,
  `rightCancelSentence`, `leftIdRightCancelSentence`, `rightDecompSentence`, and `realize_*_iff`.
- **Standard `List ℕ` model & non-vacuity**: `natListCarrier`, `instMSStructureNatList`,
  `natListCarrier_models_theoryListAppend`, `natListCarrier_models_listInductionSchema`,
  `natListCarrier_models_listBigStepInductionSchema`,
  `natListCarrier_models_listDoubleInductionSchema`,
  `natListCarrier_models_listMultivarBigStepSchema`.

## Source correspondence (`paper.tex`, `arXiv:2305.08682`)

- `\label{def:theory_list_base}` (`\eqref{ax:thlistbase:1}`, `\eqref{ax:thlistbase:2}`):
  `listBaseAx1`, `listBaseAx2`, `theoryListBase`, `models_theoryListBase_iff`.
- `\label{lem:11}`: `acyclicitySentence`, `caseAnalysisSentence`.
- `\label{pro:two_step:main_claim}`: `bigStepPredASentence`.
- `\label{def:theory_list_append}` (`\eqref{ax:thlistappend:1}`, `\eqref{ax:thlistappend:2}`):
  `listAppendAx1`, `listAppendAx2`, `theoryListAppend`, `models_theoryListAppend_iff`.
- `\label{lem:8}`: `appendNilRightSentence`, `appendAssocSentence`.
- `\label{lem:9}`: `singleElemRightCancelSentence`.
- Section 4 ($\mathrm{CA}$) & `\label{lem:6}`: `caseAnalysisSentence`, `rightCancelSentence`.
- `\label{thm:open_ind_not_proves_right_cancellation}`: `leftIdRightCancelSentence`.
- `\label{cor:1}`: `rightDecompSentence`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v u' v' w₁

namespace Papers.arxiv_2305_08682

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage

section TheoriesAndSentences

variable {L : MSLanguage.{u, v, 0} ListSort}

/-! ### 1. Base Theory $T_0$ and Append Theory $T_1$ -/

/-- Axiom (L0.1): $\Nil \neq \Cons{x}{X}$. -/
def listBaseAx1 : listBaseLang.MSSentence :=
  ((∼(MSBoundedFormula.equal (nilTerm (LHom.id listBaseLang)) (consTerm (LHom.id listBaseLang)
    (.var (.inr .zero)) (.var (.inr (.succ .zero)))))).all .elem).all .list

/-- Axiom (L0.2): $\Cons{x}{X} = \Cons{y}{Y} \to x = y \wedge X = Y$. -/
def listBaseAx2 : listBaseLang.MSSentence :=
  let v {s} (u : BVar [.elem, .list, .elem, .list] s) :
      listBaseLang.MSTerm (fun r ↦ Empty ⊕ BVar [.elem, .list, .elem, .list] r) s := .var (.inr u)
  ((MSBoundedFormula.equal (consTerm (LHom.id listBaseLang) (v .zero) (v (.succ .zero)))
    (consTerm (LHom.id listBaseLang) (v (.succ (.succ .zero))) (v (.succ (.succ (.succ .zero))))) ⟹
    (MSBoundedFormula.equal (v .zero) (v (.succ (.succ .zero))) ⊓
     MSBoundedFormula.equal (v (.succ .zero)) (v (.succ (.succ (.succ .zero)))))).all .elem |>.all
    .list |>.all .elem).all .list

/-- Base theory $T_0$ of list constructors $\Nil$ and $\ConsSymbol$. -/
def theoryListBase : listBaseLang.MSTheory := {listBaseAx1, listBaseAx2}

/-- Semantic characterization of models of $T_0$. -/
theorem models_theoryListBase_iff (M : ListSort → Type w₁) [listBaseLang.MSStructure M] :
    M ⊨ theoryListBase ↔
      (∀ (a : M .elem) (l : M .list),
        listNilVal (LHom.id listBaseLang) M ≠ listConsVal (LHom.id listBaseLang) M a l) ∧
      (∀ (a₁ a₂ : M .elem) (l₁ l₂ : M .list),
        listConsVal (LHom.id listBaseLang) M a₁ l₁ = listConsVal (LHom.id listBaseLang) M a₂ l₂ →
        a₁ = a₂ ∧ l₁ = l₂) := by
  simp only [theoryListBase, MSTheory.models_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, MSSentence.realize_iff, listBaseAx1, listBaseAx2,
    MSBoundedFormula.realize_all, MSBoundedFormula.realize_not, MSBoundedFormula.realize_imp,
    MSBoundedFormula.realize_inf, MSBoundedFormula.realize_equal, realize_nilTerm,
    realize_consTerm, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero, BVar.cons_succ]
  exact and_congr ⟨fun h a l ↦ h l a, fun h l a ↦ h a l⟩
    ⟨fun h a₁ a₂ l₁ l₂ ↦ h l₂ a₂ l₁ a₁, fun h l₂ a₂ l₁ a₁ ↦ h a₁ a₂ l₁ l₂⟩

/-- Axiom (L1.1): $\Nil \frown Y = Y$. -/
def listAppendAx1 : listAppendLang.MSSentence :=
  (MSBoundedFormula.equal (appendTerm (nilTerm lhomBaseAppend) (.var (.inr .zero)))
    (.var (.inr .zero))).all .list

/-- Axiom (L1.2): $\Cons{x}{X} \frown Y = \Cons{x}{X \frown Y}$. -/
def listAppendAx2 : listAppendLang.MSSentence :=
  let v {s} (u : BVar [.elem, .list, .list] s) :
      listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [.elem, .list, .list] r) s := .var (.inr u)
  ((MSBoundedFormula.equal (appendTerm (consTerm lhomBaseAppend (v .zero) (v (.succ .zero)))
    (v (.succ (.succ .zero)))) (consTerm lhomBaseAppend (v .zero) (appendTerm (v (.succ .zero))
    (v (.succ (.succ .zero)))))).all .elem |>.all .list).all .list

/-- Theory $T_1$ of lists with concatenation. -/
def theoryListAppend : listAppendLang.MSTheory :=
  lhomBaseAppend.onTheory theoryListBase ∪ {listAppendAx1, listAppendAx2}

/-- Semantic characterization of models of $T_1$. -/
theorem models_theoryListAppend_iff (M : ListSort → Type w₁) [listAppendLang.MSStructure M] :
    M ⊨ theoryListAppend ↔
      (∀ (a : M .elem) (l : M .list),
        listNilVal lhomBaseAppend M ≠ listConsVal lhomBaseAppend M a l) ∧
      (∀ (a₁ a₂ : M .elem) (l₁ l₂ : M .list),
        listConsVal lhomBaseAppend M a₁ l₁ = listConsVal lhomBaseAppend M a₂ l₂ →
        a₁ = a₂ ∧ l₁ = l₂) ∧
      (∀ l : M .list, listAppendVal M (listNilVal lhomBaseAppend M) l = l) ∧
      (∀ (a : M .elem) (l₁ l₂ : M .list),
        listAppendVal M (listConsVal lhomBaseAppend M a l₁) l₂ =
          listConsVal lhomBaseAppend M a (listAppendVal M l₁ l₂)) := by
  let _ := lhomBaseAppend.reduct M
  have _ : lhomBaseAppend.IsExpansionOn M := lhomBaseAppend.isExpansionOn_reduct M
  have hnil : listNilVal (LHom.id listBaseLang) M = listNilVal lhomBaseAppend M :=
    (listNilVal_comp lhomBaseAppend (LHom.id listBaseLang) M).symm
  have hcons : listConsVal (LHom.id listBaseLang) M = listConsVal lhomBaseAppend M :=
    (listConsVal_comp lhomBaseAppend (LHom.id listBaseLang) M).symm
  rw [theoryListAppend, MSTheory.models_union, LHom.models_onTheory, models_theoryListBase_iff]
  simp only [hnil, hcons, MSTheory.models_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, MSSentence.realize_iff, listAppendAx1, listAppendAx2,
    MSBoundedFormula.realize_all, MSBoundedFormula.realize_equal, realize_appendTerm,
    realize_nilTerm, realize_consTerm, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
    BVar.cons_succ, and_assoc]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h a l₁ l₂ ↦ h l₂ l₁ a, fun h l₂ l₁ a ↦ h a l₁ l₂⟩))

/-! ### 2. Target Sentences and Semantic Characterizations -/

/-- Case-analysis sentence $\mathrm{CA}$:
$\forall X\, (X = \Nil \vee \exists X'\, \exists x'\, X = \Cons{x'}{X'})$. -/
def caseAnalysisSentence (ϕ : listBaseLang →ᴸ L) : L.MSSentence :=
  (MSBoundedFormula.equal (.var (.inr .zero)) (nilTerm ϕ) ⊔
    (MSBoundedFormula.equal (.var (.inr (.succ (.succ .zero))))
      (consTerm ϕ (.var (.inr .zero)) (.var (.inr (.succ .zero)))) |>.ex .elem).ex .list).all
    .list

/-- Definitional unfolding of `caseAnalysisSentence`. -/
lemma caseAnalysisSentence_def (ϕ : listBaseLang →ᴸ L) :
    caseAnalysisSentence ϕ =
      (MSBoundedFormula.equal (.var (.inr .zero)) (nilTerm ϕ) ⊔
        (MSBoundedFormula.equal (.var (.inr (.succ (.succ .zero))))
          (consTerm ϕ (.var (.inr .zero)) (.var (.inr (.succ .zero)))) |>.ex .elem).ex .list).all
        .list := rfl

/-- Semantic characterization of `caseAnalysisSentence ϕ`. -/
@[simp, grind =] theorem realize_caseAnalysisSentence_iff (ϕ : listBaseLang →ᴸ L)
    (M : ListSort → Type w₁) [L.MSStructure M] :
    M ⊨ caseAnalysisSentence ϕ ↔ ∀ l : M .list, l = listNilVal ϕ M ∨
      ∃ (a : M .elem) (l' : M .list), l = listConsVal ϕ M a l' := by
  simp only [caseAnalysisSentence, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_sup, MSBoundedFormula.realize_equal, MSBoundedFormula.realize_ex,
    realize_nilTerm, realize_consTerm, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
    BVar.cons_succ]
  exact forall_congr' fun _ ↦ or_congr Iff.rfl
    ⟨fun ⟨l', a, h⟩ ↦ ⟨a, l', h⟩, fun ⟨a, l', h⟩ ↦ ⟨l', a, h⟩⟩

/-- Acyclicity sentence:
$\forall X\, \forall x_1 \dots x_n\, (X \neq \ConsMult{x_1,\dots,x_n}{X})$. -/
def acyclicitySentence (ϕ : listBaseLang →ᴸ L) (n : ℕ) : L.MSSentence :=
  let Γ := List.replicate n ListSort.elem ++ [.list]
  let xs : Fin n → L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .elem :=
    fun i ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem i)))
  let X : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list :=
    .var (.inr (BVar.inrAppend (List.replicate n ListSort.elem) .zero))
  ((∼(MSBoundedFormula.equal X (consMultTerm ϕ xs X))).alls (List.replicate n .elem)).all .list

/-- Definitional unfolding of `acyclicitySentence`. -/
lemma acyclicitySentence_def (ϕ : listBaseLang →ᴸ L) (n : ℕ) :
    acyclicitySentence ϕ n =
      let Γ := List.replicate n ListSort.elem ++ [.list]
      let xs : Fin n → L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .elem :=
        fun i ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem i)))
      let X : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list :=
        .var (.inr (BVar.inrAppend (List.replicate n ListSort.elem) .zero))
      ((∼(MSBoundedFormula.equal X (consMultTerm ϕ xs X))).alls (List.replicate n .elem)).all
        .list := rfl

/-- Semantic characterization of `acyclicitySentence ϕ n`. -/
@[simp, grind =] theorem realize_acyclicitySentence_iff (ϕ : listBaseLang →ᴸ L) (n : ℕ)
    (M : ListSort → Type w₁) [L.MSStructure M] : M ⊨ acyclicitySentence ϕ n ↔
      ∀ (l : M .list) (as : Fin n → M .elem), l ≠ consMultVal (listConsVal ϕ M) as l := by
  simp only [acyclicitySentence, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_alls_iff, MSBoundedFormula.realize_not, MSBoundedFormula.realize_equal,
    realize_consMultTerm, MSTerm.realize_var, Sum.elim_inr, BVar.appendEnv_inlAppend,
    BVar.appendEnv_inrAppend, BVar.cons_zero]
  exact forall_congr' fun l ↦
    forall_replicateBVarEnv_iff (P := fun as ↦ l ≠ consMultVal (listConsVal ϕ M) as l)

private lemma onBForm_sup_t {L' : MSLanguage.{u', v', 0} ListSort} (ψ : L →ᴸ L')
    {α : ListSort → Type*} {Γ : List ListSort} (φ₁ φ₂ : L.MSBoundedFormula α Γ) :
    ψ.onBoundedFormula (φ₁ ⊔ φ₂) = ψ.onBoundedFormula φ₁ ⊔ ψ.onBoundedFormula φ₂ := rfl
private lemma onBForm_not_t {L' : MSLanguage.{u', v', 0} ListSort} (ψ : L →ᴸ L')
    {α : ListSort → Type*} {Γ : List ListSort} (φ : L.MSBoundedFormula α Γ) :
    ψ.onBoundedFormula (∼φ) = ∼(ψ.onBoundedFormula φ) := rfl
private lemma onBForm_eq_t {L' : MSLanguage.{u', v', 0} ListSort} (ψ : L →ᴸ L')
    {α : ListSort → Type*} {Γ : List ListSort} {s : ListSort}
    (t₁ t₂ : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    ψ.onBoundedFormula (MSBoundedFormula.equal t₁ t₂) =
      MSBoundedFormula.equal (ψ.onTerm t₁) (ψ.onTerm t₂) := rfl
private lemma onBForm_all_t {L' : MSLanguage.{u', v', 0} ListSort} (ψ : L →ᴸ L')
    {α : ListSort → Type*} {Γ : List ListSort} (s : ListSort)
    (φ : L.MSBoundedFormula α (s :: Γ)) :
    ψ.onBoundedFormula (φ.all s) = (ψ.onBoundedFormula φ).all s := rfl
private lemma onBForm_ex_t {L' : MSLanguage.{u', v', 0} ListSort} (ψ : L →ᴸ L')
    {α : ListSort → Type*} {Γ : List ListSort} (s : ListSort)
    (φ : L.MSBoundedFormula α (s :: Γ)) :
    ψ.onBoundedFormula (φ.ex s) = (ψ.onBoundedFormula φ).ex s := rfl
private lemma onBForm_alls_t {L' : MSLanguage.{u', v', 0} ListSort} (ψ : L →ᴸ L')
    {α : ListSort → Type*} : ∀ (Δ : List ListSort) {Γ}
    (χ : L.MSBoundedFormula α (Δ ++ Γ)),
    ψ.onBoundedFormula (χ.alls Δ) = (ψ.onBoundedFormula χ).alls Δ
  | [], _, _ => rfl
  | _ :: Δ, _, _ => by
    rw [MSBoundedFormula.alls, MSBoundedFormula.alls, onBForm_alls_t ψ Δ, onBForm_all_t]

@[simp, grind =] lemma onSentence_caseAnalysisSentence {L' : MSLanguage.{u', v', 0} ListSort}
    (ψ : L →ᴸ L') (ϕ : listBaseLang →ᴸ L) :
    ψ.onSentence (caseAnalysisSentence ϕ) = caseAnalysisSentence (ψ.comp ϕ) := by
  change ψ.onBoundedFormula (caseAnalysisSentence ϕ) = _; dsimp only [caseAnalysisSentence]
  rw [onBForm_all_t, onBForm_sup_t, onBForm_ex_t, onBForm_ex_t, onBForm_eq_t, onBForm_eq_t,
    onTerm_nilTerm, onTerm_consTerm]; rfl

@[simp, grind =] lemma onSentence_acyclicitySentence {L' : MSLanguage.{u', v', 0} ListSort}
    (ψ : L →ᴸ L') (ϕ : listBaseLang →ᴸ L) (n : ℕ) :
    ψ.onSentence (acyclicitySentence ϕ n) = acyclicitySentence (ψ.comp ϕ) n := by
  change ψ.onBoundedFormula (acyclicitySentence ϕ n) = _; dsimp only [acyclicitySentence]
  rw [onBForm_all_t, onBForm_alls_t, onBForm_not_t, onBForm_eq_t, onTerm_consMultTerm]; rfl

/-- The $m$-step induction axiom $I_{X \curvearrowright m} A(X)$ for the unary predicate $A$. -/
def bigStepPredASentence (m : ℕ) : listPredLang.MSSentence :=
  listBigStepInductionAxiom lhomBasePred m (predAAtom (.var (.inr .zero)))

/-- Definitional unfolding of `bigStepPredASentence`. -/
lemma bigStepPredASentence_def (m : ℕ) :
    bigStepPredASentence m =
      listBigStepInductionAxiom lhomBasePred m (predAAtom (.var (.inr .zero))) := rfl

/-- Semantic characterization of `bigStepPredASentence m`. -/
@[simp, grind =] theorem realize_bigStepPredASentence_iff (m : ℕ)
    (M : ListSort → Type w₁) [listPredLang.MSStructure M] : M ⊨ bigStepPredASentence m ↔
      (((∀ (k : Fin m) (as : Fin k.val → M .elem),
          consMultVal (listConsVal lhomBasePred M) as (listNilVal lhomBasePred M) ∈ predASet M) ∧
        (∀ (l : M .list) (as : Fin m → M .elem),
          l ∈ predASet M → consMultVal (listConsVal lhomBasePred M) as l ∈ predASet M)) →
        ∀ l : M .list, l ∈ predASet M) := by
  rw [bigStepPredASentence, MSSentence.realize_iff, realize_listBigStepInductionAxiom_iff]
  simp only [realize_predAAtom, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero]

/-- Right-identity sentence: $\forall X\, (X \frown \Nil = X)$. -/
def appendNilRightSentence : listAppendLang.MSSentence :=
  (MSBoundedFormula.equal (appendTerm (.var (.inr .zero)) (nilTerm lhomBaseAppend))
    (.var (.inr .zero))).all .list

/-- Definitional unfolding of `appendNilRightSentence`. -/
lemma appendNilRightSentence_def :
    appendNilRightSentence =
      (MSBoundedFormula.equal (appendTerm (.var (.inr .zero)) (nilTerm lhomBaseAppend))
        (.var (.inr .zero))).all .list := rfl

/-- Semantic characterization of `appendNilRightSentence`. -/
@[simp, grind =] theorem realize_appendNilRightSentence_iff
    (M : ListSort → Type w₁) [listAppendLang.MSStructure M] : M ⊨ appendNilRightSentence ↔
      ∀ l : M .list, listAppendVal M l (listNilVal lhomBaseAppend M) = l := by
  simp [appendNilRightSentence, MSSentence.realize_iff]

/-- Associativity sentence:
$\forall X\, \forall Y\, \forall Z\, (X \frown (Y \frown Z) = (X \frown Y) \frown Z)$. -/
def appendAssocSentence : listAppendLang.MSSentence :=
  let v (u : BVar [ListSort.list, .list, .list] .list) :
      listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [ListSort.list, .list, .list] r) .list :=
    .var (.inr u)
  ((MSBoundedFormula.equal (appendTerm (v .zero) (appendTerm (v (.succ .zero))
    (v (.succ (.succ .zero))))) (appendTerm (appendTerm (v .zero) (v (.succ .zero)))
    (v (.succ (.succ .zero))))).all .list |>.all .list).all .list

/-- Definitional unfolding of `appendAssocSentence`. -/
lemma appendAssocSentence_def :
    appendAssocSentence =
      let v (u : BVar [ListSort.list, .list, .list] .list) :
          listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [ListSort.list, .list, .list] r) .list :=
        .var (.inr u)
      ((MSBoundedFormula.equal (appendTerm (v .zero) (appendTerm (v (.succ .zero))
        (v (.succ (.succ .zero))))) (appendTerm (appendTerm (v .zero) (v (.succ .zero)))
        (v (.succ (.succ .zero))))).all .list |>.all .list).all .list := rfl

/-- Semantic characterization of `appendAssocSentence`. -/
@[simp, grind =] theorem realize_appendAssocSentence_iff
    (M : ListSort → Type w₁) [listAppendLang.MSStructure M] : M ⊨ appendAssocSentence ↔
      ∀ l₁ l₂ l₃ : M .list, listAppendVal M l₁ (listAppendVal M l₂ l₃) =
        listAppendVal M (listAppendVal M l₁ l₂) l₃ := by
  simp only [appendAssocSentence, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_equal, realize_appendTerm, MSTerm.realize_var, Sum.elim_inr,
    BVar.cons_zero, BVar.cons_succ]
  exact ⟨fun h l₁ l₂ l₃ ↦ h l₃ l₂ l₁, fun h l₃ l₂ l₁ ↦ h l₁ l₂ l₃⟩

/-- Single-element right-cancellation sentence:
$\forall x\, \forall Y\, \forall Z\, (Y \frown \Cons{x}{\Nil} = Z \frown \Cons{x}{\Nil}
\to Y = Z)$. -/
def singleElemRightCancelSentence : listAppendLang.MSSentence :=
  let v {s} (u : BVar [.elem, .list, .list] s) :
      listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [.elem, .list, .list] r) s := .var (.inr u)
  let sng := consTerm lhomBaseAppend (v .zero) (nilTerm lhomBaseAppend)
  ((MSBoundedFormula.equal (appendTerm (v (.succ .zero)) sng)
    (appendTerm (v (.succ (.succ .zero))) sng) ⟹
    MSBoundedFormula.equal (v (.succ .zero)) (v (.succ (.succ .zero)))).all .elem |>.all .list).all
    .list

/-- Definitional unfolding of `singleElemRightCancelSentence`. -/
lemma singleElemRightCancelSentence_def :
    singleElemRightCancelSentence =
      let v {s} (u : BVar [.elem, .list, .list] s) :
          listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [.elem, .list, .list] r) s := .var (.inr u)
      let sng := consTerm lhomBaseAppend (v .zero) (nilTerm lhomBaseAppend)
      ((MSBoundedFormula.equal (appendTerm (v (.succ .zero)) sng)
        (appendTerm (v (.succ (.succ .zero))) sng) ⟹
        MSBoundedFormula.equal (v (.succ .zero)) (v (.succ (.succ .zero)))).all .elem |>.all
        .list).all .list := rfl

/-- Semantic characterization of `singleElemRightCancelSentence`. -/
@[simp, grind =] theorem realize_singleElemRightCancelSentence_iff
    (M : ListSort → Type w₁) [listAppendLang.MSStructure M] :
    M ⊨ singleElemRightCancelSentence ↔ ∀ (a : M .elem) (l₁ l₂ : M .list),
      listAppendVal M l₁ (listConsVal lhomBaseAppend M a (listNilVal lhomBaseAppend M)) =
        listAppendVal M l₂ (listConsVal lhomBaseAppend M a (listNilVal lhomBaseAppend M)) →
      l₁ = l₂ := by
  simp only [singleElemRightCancelSentence, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_imp, MSBoundedFormula.realize_equal, realize_appendTerm,
    realize_consTerm, realize_nilTerm, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
    BVar.cons_succ]
  exact ⟨fun h a l₁ l₂ ↦ h l₂ l₁ a, fun h l₂ l₁ a ↦ h a l₁ l₂⟩

/-- General right-cancellation sentence:
$\forall X\, \forall Y\, \forall Z\, (Y \frown X = Z \frown X \to Y = Z)$. -/
def rightCancelSentence : listAppendLang.MSSentence :=
  let v (u : BVar [ListSort.list, .list, .list] .list) :
      listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [ListSort.list, .list, .list] r) .list :=
    .var (.inr u)
  ((MSBoundedFormula.equal (appendTerm (v (.succ .zero)) (v .zero))
    (appendTerm (v (.succ (.succ .zero))) (v .zero)) ⟹
    MSBoundedFormula.equal (v (.succ .zero)) (v (.succ (.succ .zero)))).all .list |>.all .list).all
    .list

/-- Definitional unfolding of `rightCancelSentence`. -/
lemma rightCancelSentence_def :
    rightCancelSentence =
      let v (u : BVar [ListSort.list, .list, .list] .list) :
          listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [ListSort.list, .list, .list] r) .list :=
        .var (.inr u)
      ((MSBoundedFormula.equal (appendTerm (v (.succ .zero)) (v .zero))
        (appendTerm (v (.succ (.succ .zero))) (v .zero)) ⟹
        MSBoundedFormula.equal (v (.succ .zero)) (v (.succ (.succ .zero)))).all .list |>.all
        .list).all .list := rfl

/-- Semantic characterization of `rightCancelSentence`. -/
@[simp, grind =] theorem realize_rightCancelSentence_iff
    (M : ListSort → Type w₁) [listAppendLang.MSStructure M] : M ⊨ rightCancelSentence ↔
      ∀ l₁ l₂ l₃ : M .list, listAppendVal M l₂ l₁ = listAppendVal M l₃ l₁ → l₂ = l₃ := by
  simp only [rightCancelSentence, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_imp, MSBoundedFormula.realize_equal, realize_appendTerm,
    MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero, BVar.cons_succ]
  exact ⟨fun h l₁ l₂ l₃ ↦ h l₃ l₂ l₁, fun h l₃ l₂ l₁ ↦ h l₁ l₂ l₃⟩

/-- Left-identity right-cancellation sentence:
$\forall X\, \forall Y\, (Y \frown X = X \to Y = \Nil)$. -/
def leftIdRightCancelSentence : listAppendLang.MSSentence :=
  let X : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [.list, .list] r) .list := .var (.inr .zero)
  let Y : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [.list, .list] r) .list :=
    .var (.inr (.succ .zero))
  ((MSBoundedFormula.equal (appendTerm Y X) X ⟹
    MSBoundedFormula.equal Y (nilTerm lhomBaseAppend)).all .list).all .list

/-- Semantic characterization of `leftIdRightCancelSentence`. -/
@[simp, grind =] theorem realize_leftIdRightCancelSentence_iff
    (M : ListSort → Type w₁) [listAppendLang.MSStructure M] : M ⊨ leftIdRightCancelSentence ↔
      ∀ l₁ l₂ : M .list, listAppendVal M l₂ l₁ = l₁ → l₂ = listNilVal lhomBaseAppend M := by
  simp only [leftIdRightCancelSentence, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_imp, MSBoundedFormula.realize_equal, realize_appendTerm,
    realize_nilTerm, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero, BVar.cons_succ]
  exact ⟨fun h l₁ l₂ ↦ h l₂ l₁, fun h l₂ l₁ ↦ h l₁ l₂⟩

/-- Right-decomposition sentence:
$\forall X\, (X = \Nil \vee \exists x'\, \exists X'\, X = X' \frown \Cons{x'}{\Nil})$. -/
def rightDecompSentence : listAppendLang.MSSentence :=
  let rhs := appendTerm (.var (.inr .zero))
    (consTerm lhomBaseAppend (.var (.inr (.succ .zero))) (nilTerm lhomBaseAppend))
  (MSBoundedFormula.equal (.var (.inr .zero)) (nilTerm lhomBaseAppend) ⊔
    (MSBoundedFormula.equal (.var (.inr (.succ (.succ .zero)))) rhs |>.ex .list).ex .elem).all
    .list

/-- Semantic characterization of `rightDecompSentence`. -/
@[simp, grind =] theorem realize_rightDecompSentence_iff
    (M : ListSort → Type w₁) [listAppendLang.MSStructure M] :
    M ⊨ rightDecompSentence ↔ ∀ l : M .list, l = listNilVal lhomBaseAppend M ∨
      ∃ (a : M .elem) (l' : M .list),
        l = listAppendVal M l' (listConsVal lhomBaseAppend M a (listNilVal lhomBaseAppend M)) := by
  simp [rightDecompSentence, MSSentence.realize_iff]

/-! ### 3. Standard `List ℕ` Model and Non-Vacuity Witnesses -/

/-- Standard carrier interpreting elements as `ℕ` and lists as `List ℕ`. -/
abbrev natListCarrier : ListSort → Type | .elem => ℕ | .list => List ℕ

/-- Function symbol interpretation on `natListCarrier`. -/
def natListFunMap : ∀ {n : ℕ} {σ : Fin n → ListSort} {s : ListSort},
    ListAppendFunc n σ s → (∀ i, natListCarrier (σ i)) → natListCarrier s
  | _, _, _, .nil, _ => []
  | _, _, _, .cons, x => x 0 :: x 1
  | _, _, _, .append, x => List.append (x 0) (x 1)

/-- Standard `listAppendLang`-structure on `List ℕ`. -/
instance instMSStructureNatList : listAppendLang.MSStructure natListCarrier where
  funMap := natListFunMap; relMap r := r.elim

@[simp] lemma listNilVal_natListCarrier : listNilVal lhomBaseAppend natListCarrier = [] := rfl
@[simp] lemma listConsVal_natListCarrier :
    listConsVal lhomBaseAppend natListCarrier = fun (a : ℕ) (l : List ℕ) ↦ a :: l := rfl
@[simp] lemma listAppendVal_natListCarrier (l₁ l₂ : List ℕ) :
    listAppendVal natListCarrier l₁ l₂ = l₁ ++ l₂ := rfl
@[simp] lemma consMultVal_natListCarrier : ∀ {k : ℕ} (as : Fin k → ℕ) (l : List ℕ),
      consMultVal (M := natListCarrier) (fun a l ↦ a :: l) as l = List.ofFn as ++ l
  | 0, _, _ => rfl
  | _ + 1, as, l => by
    rw [consMultVal_cons, consMultVal_natListCarrier (Fin.tail as), List.ofFn_succ]; rfl

private lemma list_eq_ofFn_append_drop : ∀ (m : ℕ) (l : List ℕ) (hm : m ≤ l.length),
      List.ofFn (fun i : Fin m ↦ l[i.val]'(lt_of_lt_of_le i.isLt hm)) ++ l.drop m = l
  | 0, _, _ => rfl | _ + 1, [], hm => absurd hm (by simp)
  | m + 1, a :: l, hm => by
    simp only [List.ofFn_succ, List.getElem_cons_zero, Fin.val_zero, List.getElem_cons_succ,
      Fin.val_succ, List.cons_append, List.drop_succ_cons]
    exact congrArg (a :: ·) (list_eq_ofFn_append_drop m l (Nat.le_of_succ_le_succ hm))

private lemma list_eq_ofFn (l : List ℕ) : List.ofFn (fun i : Fin l.length ↦ l[i.val]) = l := by
  have h := list_eq_ofFn_append_drop l.length l le_rfl; rwa [List.drop_length, List.append_nil] at h

private def sumListLen : ∀ {m : ℕ}, (Fin m → List ℕ) → ℕ
  | 0, _ => 0 | _ + 1, ls => (ls 0).length + sumListLen (fun i ↦ ls i.succ)

private lemma sumListLen_le_of_le : ∀ {m : ℕ} (ls₁ ls₂ : Fin m → List ℕ),
    (∀ i, (ls₁ i).length ≤ (ls₂ i).length) → sumListLen ls₁ ≤ sumListLen ls₂
  | 0, _, _, _ => le_rfl
  | _ + 1, ls₁, ls₂, h => Nat.add_le_add (h 0)
      (sumListLen_le_of_le (fun i ↦ ls₁ i.succ) (fun i ↦ ls₂ i.succ) (fun i ↦ h i.succ))

private lemma sumListLen_lt_of_le_lt : ∀ {m : ℕ} (ls₁ ls₂ : Fin m → List ℕ),
    (∀ i, (ls₁ i).length ≤ (ls₂ i).length) → (∃ i, (ls₁ i).length < (ls₂ i).length) →
      sumListLen ls₁ < sumListLen ls₂
  | 0, _, _, _, ⟨i, _⟩ => i.elim0
  | _ + 1, ls₁, ls₂, hle, ⟨⟨0, _⟩, hlt⟩ => Nat.add_lt_add_of_lt_of_le hlt
      (sumListLen_le_of_le (fun i ↦ ls₁ i.succ) (fun i ↦ ls₂ i.succ) (fun i ↦ hle i.succ))
  | _ + 1, ls₁, ls₂, hle, ⟨⟨k + 1, hk⟩, hlt⟩ => Nat.add_lt_add_of_le_of_lt (hle 0)
      (sumListLen_lt_of_le_lt (fun i ↦ ls₁ i.succ) (fun i ↦ ls₂ i.succ)
        (fun i ↦ hle i.succ) ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, hlt⟩)

/-- Non-vacuity: the standard `List ℕ` structure models `theoryListAppend`. -/
theorem natListCarrier_models_theoryListAppend : natListCarrier ⊨ theoryListAppend := by
  rw [models_theoryListAppend_iff]
  simp only [listNilVal_natListCarrier, listConsVal_natListCarrier, listAppendVal_natListCarrier]
  refine ⟨fun _ _ h ↦ (by cases h), fun _ _ _ _ h ↦ (by cases h; exact ⟨rfl, rfl⟩),
    fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Non-vacuity: `List ℕ` models `listInductionSchema` for every formula family. -/
theorem natListCarrier_models_listInductionSchema (Φ : FormulaFamily listAppendLang) :
    natListCarrier ⊨ listInductionSchema lhomBaseAppend Φ := by
  rw [models_listInductionSchema_iff]; intro Δ φ _ xs ⟨hbase, hstep⟩ l
  induction l with | nil => exact hbase | cons a l ih => exact hstep l a ih

/-- Non-vacuity: for `0 < m`, `List ℕ` models `listBigStepInductionSchema` for every family. -/
theorem natListCarrier_models_listBigStepInductionSchema {m : ℕ} (hm : 0 < m)
    (Φ : FormulaFamily listAppendLang) :
    natListCarrier ⊨ listBigStepInductionSchema lhomBaseAppend m Φ := by
  rw [models_listBigStepInductionSchema_iff]; intro Δ φ _ xs ⟨hbase, hstep⟩ l
  suffices h : ∀ N (l : List ℕ), l.length = N →
      φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l xs) from h l.length l rfl
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro l hl; subst hl; by_cases hlt : l.length < m
    · simpa [list_eq_ofFn] using hbase ⟨l.length, hlt⟩ (fun i ↦ l[i.val])
    · have hmle : m ≤ l.length := le_of_not_gt hlt
      let as : Fin m → ℕ := fun i ↦ l[i.val]'(lt_of_lt_of_le i.isLt hmle)
      have hlt' : (l.drop m).length < l.length := by rw [List.length_drop]; omega
      have hid : List.ofFn as ++ l.drop m = l := list_eq_ofFn_append_drop m l hmle
      simpa [hid] using hstep (l.drop m) as (ih (l.drop m).length hlt' (l.drop m) rfl)

/-- Non-vacuity: `List ℕ` models `listDoubleInductionSchema` for every formula family. -/
theorem natListCarrier_models_listDoubleInductionSchema (Φ : FormulaFamily listAppendLang) :
    natListCarrier ⊨ listDoubleInductionSchema lhomBaseAppend Φ := by
  rw [models_listDoubleInductionSchema_iff]; intro Δ φ _ xs ⟨hb1, hb2, hstep⟩ l₁ l₂
  induction l₁ generalizing l₂ with
  | nil => exact hb2 l₂
  | cons a₁ l₁ ih =>
    cases l₂ with | nil => exact hb1 (a₁ :: l₁) | cons a₂ l₂ => exact hstep l₁ l₂ a₁ a₂ (ih l₂)

/-- Non-vacuity: `List ℕ` models `listMultivarBigStepSchema` for every formula family. -/
theorem natListCarrier_models_listMultivarBigStepSchema (Φ : FormulaFamily listAppendLang) :
    natListCarrier ⊨ listMultivarBigStepSchema lhomBaseAppend Φ := by
  rw [models_listMultivarBigStepSchema_iff]; intro m hm p hp Δ φ _ xs ⟨hbase, hstep⟩ ls
  suffices h : ∀ N (ls : Fin m → List ℕ), sumListLen ls = N →
      φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv ls) xs) from
    h (sumListLen ls) ls rfl
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro ls hN; subst hN; by_cases hex : ∃ i : Fin m, (ls i).length < p i
    · obtain ⟨i, hlt⟩ := hex
      have hup : Function.update ls i (List.ofFn (fun j : Fin (ls i).length ↦ (ls i)[j.val])) =
          ls := by rw [list_eq_ofFn, Function.update_eq_self]
      simpa [hup] using hbase i ⟨(ls i).length, hlt⟩ ls (fun j ↦ (ls i)[j.val])
    · push Not at hex
      let ls' : Fin m → List ℕ := fun i ↦ (ls i).drop (p i)
      let as : ∀ i : Fin m, Fin (p i) → ℕ :=
        fun i j ↦ (ls i)[j.val]'(lt_of_lt_of_le j.isLt (hex i))
      have hid : (fun i ↦ List.ofFn (as i) ++ ls' i) = ls :=
        funext fun i ↦ list_eq_ofFn_append_drop (p i) (ls i) (hex i)
      have hlt : sumListLen ls' < sumListLen ls := sumListLen_lt_of_le_lt ls' ls
        (fun i ↦ by simp [ls', List.length_drop])
        ⟨⟨0, hm⟩, by
          have h0 := hex ⟨0, hm⟩; have hp0 := hp ⟨0, hm⟩
          simp [ls', List.length_drop]; omega⟩
      simpa [hid] using hstep ls' as (ih (sumListLen ls') hlt ls' rfl)

end TheoriesAndSentences

end Papers.arxiv_2305_08682
