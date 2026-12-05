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

public import PaperLib.ModelTheory.MultiSorted.WithConstants
public import Papers.arxiv_2305_08682.Languages

/-!
# List Induction Schemas and Semantic Characterizations (`arXiv:2305.08682`)

Formalizes the one-step, big-step ($m$-step), double (simultaneous), and multivariate
heterogeneous big-step list induction axioms and schemas, together with their semantic
realization characterizations, constant-expansion reductions, and language-homomorphism
translation lemmas, from Stefan Hetzl and Jannik Vierling, *Quantifier-free induction for lists*
(`arXiv:2305.08682`, Sections 2–4).

## Main declarations

- **One-step induction** (`Papers.arxiv_2305_08682`): `listInductionAxiom`,
  `listInductionSchema`, `realize_listInductionAxiom_iff`, `models_listInductionSchema_iff`.
- **Big-step ($m$-step) induction**: `listBigStepInductionAxiom`, `listBigStepInductionSchema`,
  `realize_listBigStepInductionAxiom_iff`, `models_listBigStepInductionSchema_iff`,
  `models_listBigStepInductionSchema_open_iff_constants`.
- **Double (simultaneous) induction**: `listDoubleInductionAxiom`, `listDoubleInductionSchema`,
  `realize_listDoubleInductionAxiom_iff`, `models_listDoubleInductionSchema_iff`.
- **Multivariate heterogeneous big-step induction**: `multivarBaseCase`,
  `listMultivarBigStepAxiom`, `listMultivarBigStepSchema`, `realize_listMultivarBigStepAxiom_iff`,
  `models_listMultivarBigStepSchema_iff`.

## Source correspondence (`paper.tex`, `arXiv:2305.08682`)

- `\label{def:induction_schema_list}`: `listInductionAxiom`, `listInductionSchema`,
  `realize_listInductionAxiom_iff`, `models_listInductionSchema_iff`.
- `\label{def:big_step_list_induction}`: `listBigStepInductionAxiom`, `listBigStepInductionSchema`,
  `realize_listBigStepInductionAxiom_iff`, `models_listBigStepInductionSchema_iff`.
- `\label{def:double_induction}`: `listDoubleInductionAxiom`, `listDoubleInductionSchema`,
  `realize_listDoubleInductionAxiom_iff`, `models_listDoubleInductionSchema_iff`.
- `\label{def:list_diagonal_big_step_heterogeneous_induction}`: `multivarBaseCase`,
  `listMultivarBigStepAxiom`, `listMultivarBigStepSchema`, `realize_listMultivarBigStepAxiom_iff`,
  `models_listMultivarBigStepSchema_iff`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v u' v' w₁ z₁

namespace Papers.arxiv_2305_08682

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage

section InductionSchemas

variable {L : MSLanguage.{u, v, 0} ListSort}

/-- Semantic characterization helper for parameterized axiom schemas closed by `closeAlls`. -/
theorem models_schema_iff (M : ListSort → Type w₁) [L.MSStructure M]
    {A : Type*} {B : A → Type*} {P : ∀ a, B a → Prop} {Δ : ∀ a, B a → List ListSort}
    (ax : ∀ a (b : B a), L.MSBoundedFormula (fun _ ↦ Empty) (Δ a b))
    {Q : ∀ a (b : B a), (∀ ⦃s⦄, BVar (Δ a b) s → M s) → Prop}
    (hax : ∀ a b xs, (ax a b).Realize (fun _ ↦ Empty.elim) xs ↔ Q a b xs) :
    M ⊨ ({ σ | ∃ a b, P a b ∧ σ = closeAlls (ax a b) } : L.MSTheory) ↔
      ∀ a b, P a b → ∀ xs, Q a b xs := by
  simp only [MSTheory.models_iff, Set.mem_ofPred_eq]
  refine ⟨fun h a b hab xs ↦ ?_, fun h σ ⟨a, b, hab, hσ⟩ ↦ ?_⟩
  · have hm := h (closeAlls (ax a b)) ⟨a, b, hab, rfl⟩
    rw [MSSentence.realize_iff, realize_closeAlls_iff] at hm; exact (hax a b xs).mp (hm xs)
  · subst hσ; rw [MSSentence.realize_iff, realize_closeAlls_iff]
    exact fun xs ↦ (hax a b xs).mpr (h a b hab xs)

/-! ### 1. One-Step List Induction -/

/-- One-step list induction axiom $I_X \varphi$ for `φ` in context `.list :: Δ`. -/
def listInductionAxiom (ϕ : listBaseLang →ᴸ L) {Δ : List ListSort}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)) :
    L.MSBoundedFormula (fun _ ↦ Empty) Δ :=
  let stepBody : L.MSBoundedFormula (fun _ ↦ Empty) (.elem :: .list :: Δ) :=
    φ.weakenHead .elem ⟹ φ.substBound (BVar.cons (M := L.MSTerm _)
      (consTerm ϕ (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
      fun ⦃_⦄ v ↦ .var (.inr v.succ.succ))
  (φ.substHead (nilTerm ϕ) ⊓ (stepBody.all .elem).all .list) ⟹ φ.all .list

/-- Definitional unfolding of `listInductionAxiom`. -/
lemma listInductionAxiom_def (ϕ : listBaseLang →ᴸ L) {Δ : List ListSort}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)) :
    listInductionAxiom ϕ φ =
      let stepBody : L.MSBoundedFormula (fun _ ↦ Empty) (.elem :: .list :: Δ) :=
        φ.weakenHead .elem ⟹ φ.substBound (BVar.cons (M := L.MSTerm _)
          (consTerm ϕ (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
          fun ⦃_⦄ v ↦ .var (.inr v.succ.succ))
      (φ.substHead (nilTerm ϕ) ⊓ (stepBody.all .elem).all .list) ⟹ φ.all .list := rfl

/-- One-step list induction schema $\Phi\text{-}\mathrm{IND}$ over formula family `Φ`. -/
def listInductionSchema (ϕ : listBaseLang →ᴸ L) (Φ : FormulaFamily L) : L.MSTheory :=
  { σ | ∃ (Δ : List ListSort) (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)),
      φ ∈ Φ (.list :: Δ) ∧ σ = closeAlls (listInductionAxiom ϕ φ) }

@[simp, grind =] lemma mem_listInductionSchema_iff (ϕ : listBaseLang →ᴸ L)
    (Φ : FormulaFamily L) {σ : L.MSSentence} : σ ∈ listInductionSchema ϕ Φ ↔
      ∃ (Δ : List ListSort) (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)),
        φ ∈ Φ (.list :: Δ) ∧ σ = closeAlls (listInductionAxiom ϕ φ) := Iff.rfl

/-- Semantic characterization of `listInductionAxiom ϕ φ`. -/
@[simp, grind =] theorem realize_listInductionAxiom_iff (ϕ : listBaseLang →ᴸ L)
    {Δ : List ListSort} (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ))
    (M : ListSort → Type w₁) [L.MSStructure M] (xs : ∀ ⦃s⦄, BVar Δ s → M s) :
    (listInductionAxiom ϕ φ).Realize (fun _ ↦ Empty.elim) xs ↔
      ((φ.Realize (fun _ ↦ Empty.elim) (BVar.cons (listNilVal ϕ M) xs) ∧
        ∀ (l : M .list) (a : M .elem), φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l xs) →
          φ.Realize (fun _ ↦ Empty.elim) (BVar.cons (listConsVal ϕ M a l) xs)) →
        ∀ l : M .list, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l xs)) := by
  simp only [listInductionAxiom, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf,
    MSBoundedFormula.realize_substHead, realize_nilTerm, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_weakenHead, MSBoundedFormula.realize_substBound]
  refine imp_congr (and_congr Iff.rfl (forall₂_congr fun l a ↦ imp_congr Iff.rfl ?_)) Iff.rfl
  refine iff_of_eq (congrArg (φ.Realize (fun _ ↦ Empty.elim)) ?_)
  funext _; funext u; cases u with | zero => simp | succ _ => rfl

/-- Model characterization of `listInductionSchema ϕ Φ`. -/
theorem models_listInductionSchema_iff (ϕ : listBaseLang →ᴸ L) (Φ : FormulaFamily L)
    (M : ListSort → Type w₁) [L.MSStructure M] :
    M ⊨ listInductionSchema ϕ Φ ↔
      ∀ (Δ : List ListSort) (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)),
        φ ∈ Φ (.list :: Δ) → ∀ xs : (∀ ⦃s⦄, BVar Δ s → M s),
        (φ.Realize (fun _ ↦ Empty.elim) (BVar.cons (listNilVal ϕ M) xs) ∧
          ∀ (l : M .list) (a : M .elem), φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l xs) →
            φ.Realize (fun _ ↦ Empty.elim) (BVar.cons (listConsVal ϕ M a l) xs)) →
        ∀ l : M .list, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l xs) :=
  models_schema_iff (L := L) M (B := fun Δ ↦ L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ))
    (P := fun Δ φ ↦ φ ∈ Φ (.list :: Δ)) (fun _ φ ↦ listInductionAxiom ϕ φ)
    (fun _ φ xs ↦ realize_listInductionAxiom_iff ϕ φ M xs)

/-! ### 2. Big-Step ($m$-Step) List Induction -/

/-- Big-step ($m$-step) list induction axiom $I_{X \curvearrowright m} \varphi$. -/
def listBigStepInductionAxiom (ϕ : listBaseLang →ᴸ L) (m : ℕ) {Δ : List ListSort}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)) :
    L.MSBoundedFormula (fun _ ↦ Empty) Δ :=
  let baseCase (k : Fin m) : L.MSBoundedFormula (fun _ ↦ Empty) Δ :=
    let tBase : L.MSTerm (fun r ↦ Empty ⊕ BVar (List.replicate k.val .elem ++ Δ) r) .list :=
      consMultTerm ϕ (fun i ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem i)))) (nilTerm ϕ)
    (φ.substBound (BVar.cons (M := L.MSTerm _) tBase (fun ⦃_⦄ v ↦ .var (.inr
      (BVar.inrAppend (List.replicate k.val .elem) v))))).alls (List.replicate k.val .elem)
  let tStep : L.MSTerm (fun r ↦ Empty ⊕ BVar (List.replicate m .elem ++ (.list :: Δ)) r) .list :=
    consMultTerm ϕ (fun i ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem i))))
      (.var (.inr (BVar.inrAppend (List.replicate m ListSort.elem) .zero)))
  let stepBody : L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate m .elem ++ (.list :: Δ)) :=
    φ.weakenAppend (List.replicate m .elem) ⟹ φ.substBound (BVar.cons (M := L.MSTerm _) tStep
      (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend (List.replicate m .elem) v.succ))))
  (MSBoundedFormula.listInf (List.ofFn baseCase) ⊓
    (stepBody.alls (List.replicate m .elem)).all .list) ⟹ φ.all .list

/-- Definitional unfolding of `listBigStepInductionAxiom`. -/
lemma listBigStepInductionAxiom_def (ϕ : listBaseLang →ᴸ L) (m : ℕ) {Δ : List ListSort}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)) :
    listBigStepInductionAxiom ϕ m φ =
      let baseCase (k : Fin m) : L.MSBoundedFormula (fun _ ↦ Empty) Δ :=
        let tBase : L.MSTerm (fun r ↦ Empty ⊕ BVar (List.replicate k.val .elem ++ Δ) r) .list :=
          consMultTerm ϕ (fun i ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem i))))
            (nilTerm ϕ)
        (φ.substBound (BVar.cons (M := L.MSTerm _) tBase (fun ⦃_⦄ v ↦ .var (.inr
          (BVar.inrAppend (List.replicate k.val .elem) v))))).alls (List.replicate k.val .elem)
      let tStep : L.MSTerm
          (fun r ↦ Empty ⊕ BVar (List.replicate m .elem ++ (.list :: Δ)) r) .list :=
        consMultTerm ϕ (fun i ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem i))))
          (.var (.inr (BVar.inrAppend (List.replicate m ListSort.elem) .zero)))
      let stepBody : L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate m .elem ++ (.list :: Δ)) :=
        φ.weakenAppend (List.replicate m .elem) ⟹ φ.substBound (BVar.cons (M := L.MSTerm _) tStep
          (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend (List.replicate m .elem) v.succ))))
      (MSBoundedFormula.listInf (List.ofFn baseCase) ⊓
        (stepBody.alls (List.replicate m .elem)).all .list) ⟹ φ.all .list := rfl

/-- Big-step ($m$-step) list induction schema $\Phi\text{-}\mathrm{IND}_{\curvearrowright m}$. -/
def listBigStepInductionSchema (ϕ : listBaseLang →ᴸ L) (m : ℕ) (Φ : FormulaFamily L) :
    L.MSTheory :=
  { σ | ∃ (Δ : List ListSort) (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)),
      φ ∈ Φ (.list :: Δ) ∧ σ = closeAlls (listBigStepInductionAxiom ϕ m φ) }

@[simp, grind =] lemma mem_listBigStepInductionSchema_iff (ϕ : listBaseLang →ᴸ L) (m : ℕ)
    (Φ : FormulaFamily L) {σ : L.MSSentence} : σ ∈ listBigStepInductionSchema ϕ m Φ ↔
      ∃ (Δ : List ListSort) (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)),
        φ ∈ Φ (.list :: Δ) ∧ σ = closeAlls (listBigStepInductionAxiom ϕ m φ) := Iff.rfl

/-- Semantic characterization of `listBigStepInductionAxiom ϕ m φ`. -/
@[simp, grind =] theorem realize_listBigStepInductionAxiom_iff (ϕ : listBaseLang →ᴸ L) (m : ℕ)
    {Δ : List ListSort} (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ))
    (M : ListSort → Type w₁) [L.MSStructure M] (xs : ∀ ⦃s⦄, BVar Δ s → M s) :
    (listBigStepInductionAxiom ϕ m φ).Realize (fun _ ↦ Empty.elim) xs ↔
      (((∀ (k : Fin m) (as : Fin k.val → M .elem), φ.Realize (fun _ ↦ Empty.elim)
          (BVar.cons (consMultVal (listConsVal ϕ M) as (listNilVal ϕ M)) xs)) ∧
        (∀ (l : M .list) (as : Fin m → M .elem),
          φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l xs) →
          φ.Realize (fun _ ↦ Empty.elim) (BVar.cons (consMultVal (listConsVal ϕ M) as l) xs))) →
        ∀ l : M .list, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l xs)) := by
  simp only [listBigStepInductionAxiom, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf,
    MSBoundedFormula.realize_listInf, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, MSBoundedFormula.realize_alls_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_substBound, MSBoundedFormula.realize_weakenAppend]
  refine imp_congr (and_congr (forall_congr' fun k ↦ ?_) (forall_congr' fun l ↦ ?_)) Iff.rfl
  · rw [← forall_replicateBVarEnv_iff]
    refine forall_congr' fun ys ↦ iff_of_eq (congrArg (φ.Realize (fun _ ↦ Empty.elim)) ?_)
    funext _; funext u; cases u with
    | zero => simp [BVar.appendEnv_inlAppend] | succ _ => simp [BVar.appendEnv_inrAppend]
  · rw [← forall_replicateBVarEnv_iff]
    refine forall_congr' fun ys ↦ imp_congr Iff.rfl
      (iff_of_eq (congrArg (φ.Realize (fun _ ↦ Empty.elim)) ?_))
    funext _; funext u; cases u with
    | zero => simp [BVar.appendEnv_inlAppend, BVar.appendEnv_inrAppend]
    | succ _ => simp [BVar.appendEnv_inrAppend]

/-- Model characterization of `listBigStepInductionSchema ϕ m Φ`. -/
theorem models_listBigStepInductionSchema_iff (ϕ : listBaseLang →ᴸ L) (m : ℕ)
    (Φ : FormulaFamily L) (M : ListSort → Type w₁) [L.MSStructure M] :
    M ⊨ listBigStepInductionSchema ϕ m Φ ↔
      ∀ (Δ : List ListSort) (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)),
        φ ∈ Φ (.list :: Δ) → ∀ xs : (∀ ⦃s⦄, BVar Δ s → M s),
        ((∀ (k : Fin m) (as : Fin k.val → M .elem), φ.Realize (fun _ ↦ Empty.elim)
            (BVar.cons (consMultVal (listConsVal ϕ M) as (listNilVal ϕ M)) xs)) ∧
          (∀ (l : M .list) (as : Fin m → M .elem),
            φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l xs) →
            φ.Realize (fun _ ↦ Empty.elim) (BVar.cons (consMultVal (listConsVal ϕ M) as l) xs))) →
        ∀ l : M .list, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l xs) :=
  models_schema_iff (L := L) M (B := fun Δ ↦ L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ))
    (P := fun Δ φ ↦ φ ∈ Φ (.list :: Δ)) (fun _ φ ↦ listBigStepInductionAxiom ϕ m φ)
    (fun _ φ xs ↦ realize_listBigStepInductionAxiom_iff ϕ m φ M xs)

private lemma isQFBool_substBound {α : ListSort → Type z₁} :
    ∀ {Γ Δ : List ListSort} (φ : L.MSBoundedFormula α Γ)
      (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s),
      (φ.substBound σ).isQFBool = φ.isQFBool
  | _, _, .falsum, _ | _, _, .equal _ _, _ | _, _, .rel _ _, _ | _, _, .all _ _, _ => rfl
  | _, _, .imp φ₁ φ₂, σ => by
    rw [MSBoundedFormula.substBound_imp, MSBoundedFormula.isQFBool_imp,
      MSBoundedFormula.isQFBool_imp, isQFBool_substBound φ₁ σ, isQFBool_substBound φ₂ σ]

private lemma isQFBool_relabelFree {α β : ListSort → Type*} (g : ∀ ⦃s⦄, α s → β s) :
    ∀ {Γ : List ListSort} (φ : L.MSBoundedFormula α Γ), (φ.relabelFree g).isQFBool = φ.isQFBool
  | _, .falsum | _, .equal _ _ | _, .rel _ _ | _, .all _ _ => rfl
  | _, .imp φ₁ φ₂ => by
    rw [MSBoundedFormula.relabelFree_imp, MSBoundedFormula.isQFBool_imp,
      MSBoundedFormula.isQFBool_imp, isQFBool_relabelFree g φ₁, isQFBool_relabelFree g φ₂]

private lemma isQFBool_constantsToVars {α β : ListSort → Type*} :
    ∀ {Γ : List ListSort} (φ : L[[α]].MSBoundedFormula β Γ),
      (MSBoundedFormula.constantsToVars φ).isQFBool = φ.isQFBool
  | _, .falsum | _, .equal _ _ | _, .rel (.inl _) _ | _, .all _ _ => rfl
  | _, .rel (.inr e) _ => e.elim
  | _, .imp φ₁ φ₂ => by
    rw [MSBoundedFormula.constantsToVars_imp, MSBoundedFormula.isQFBool_imp,
      MSBoundedFormula.isQFBool_imp, isQFBool_constantsToVars φ₁, isQFBool_constantsToVars φ₂]

/-- Universal closures of quantifier-free `L`-induction schemas hold in `M` iff parameter-free
quantifier-free induction holds over the constant expansion `L[[fun s ↦ M s]]`. -/
theorem models_listBigStepInductionSchema_open_iff_constants (ϕ : listBaseLang →ᴸ L) (m : ℕ)
    (M : ListSort → Type w₁) [L.MSStructure M] :
    M ⊨ listBigStepInductionSchema ϕ m (openFormulas L) ↔
      ∀ (ψ : (L[[fun s ↦ M s]]).MSBoundedFormula (fun _ ↦ Empty) [.list]), ψ.IsQF →
        @MSSentence.Realize _ (L[[fun s ↦ M s]]) M
          (MSStructure.withConstants (L := L) (fun s (x : M s) ↦ x))
          (listBigStepInductionAxiom ((L.lhomWithConstants (fun s ↦ M s)).comp ϕ) m ψ) := by
  let _ : (L[[fun s ↦ M s]]).MSStructure M :=
    MSStructure.withConstants (L := L) (fun s (x : M s) ↦ x)
  have _ : (L.lhomWithConstants (fun s ↦ M s)).IsExpansionOn M :=
    LHom.isExpansionOn_withConstants (L := L) (fun s (x : M s) ↦ x)
  rw [models_listBigStepInductionSchema_iff]
  constructor
  · intro h ψ hψ
    let χ : L.MSBoundedFormula M [.list] :=
      (MSBoundedFormula.constantsVarsEquiv ψ).relabelFree (fun _ x ↦ x.elim id Empty.elim)
    obtain ⟨Δ, g, χ₀, hχ⟩ := MSBoundedFormula.exists_bvar_relabelFree χ
    let φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ) :=
      χ₀.mapVars fun ⦃_⦄ x ↦ match x with | .inl u => .inr u.succ | .inr .zero => .inr .zero
    have hφQF : φ ∈ openFormulas L (.list :: Δ) := by
      rw [mem_openFormulas_iff, MSBoundedFormula.isQF_mapVars_iff, MSBoundedFormula.isQF_iff]
      have h1 : χ₀.isQFBool = χ.isQFBool := by rw [hχ, isQFBool_relabelFree]
      have h2 : χ.isQFBool = ψ.isQFBool := by
        simpa only [χ, isQFBool_relabelFree, MSBoundedFormula.constantsVarsEquiv_apply]
          using isQFBool_constantsToVars ψ
      rw [h1, h2, ← MSBoundedFormula.isQF_iff]; exact hψ
    have heq : ∀ l : M .list, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l g) ↔
        ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons l BVar.elimNil) := fun l ↦ by
      have h1 : φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l g) ↔
          χ₀.Realize g (BVar.cons l BVar.elimNil) := by
        simp only [φ, MSBoundedFormula.realize_mapVars]
        refine iff_of_eq (congrArg₂ (χ₀.Realize (M := M)) rfl ?_)
        funext _; funext u; cases u with | zero => rfl | succ w => exact nomatch w
      have h2 : χ.Realize (fun _ ↦ id) (BVar.cons l BVar.elimNil) ↔
          χ₀.Realize g (BVar.cons l BVar.elimNil) := by
        rw [hχ, MSBoundedFormula.realize_relabelFree]; rfl
      have h3 : (MSBoundedFormula.constantsVarsEquiv ψ).Realize (fun _ ↦ Sum.elim id Empty.elim)
          (BVar.cons l BVar.elimNil) ↔ χ.Realize (fun _ ↦ id) (BVar.cons l BVar.elimNil) := by
        simp only [χ, MSBoundedFormula.realize_relabelFree]; rfl
      exact h1.trans (h2.symm.trans (h3.symm.trans (MSBoundedFormula.realize_constantsVarsEquiv
        (L := L) (M := M) (fun s (x : M s) ↦ x) ψ (fun _ ↦ Empty.elim)
        (BVar.cons l BVar.elimNil))))
    rw [MSSentence.realize_iff, realize_listBigStepInductionAxiom_iff]
    simpa only [listNilVal_comp, listConsVal_comp, ← heq] using h Δ φ hφQF g
  · intro hconst Δ φ hφ xs
    let σ : ∀ ⦃s⦄, BVar (.list :: Δ) s →
        (L[[fun s ↦ M s]]).MSTerm (fun r ↦ Empty ⊕ BVar [.list] r) s :=
      fun ⦃_⦄ u ↦ match u with | .zero => .var (.inr .zero) | .succ v => conTerm (xs v)
    let ψ := ((L.lhomWithConstants (fun s ↦ M s)).onBoundedFormula φ).substBound σ
    have hψQF : ψ.IsQF := by
      rw [MSBoundedFormula.isQF_iff, isQFBool_substBound, ← MSBoundedFormula.isQF_iff,
        LHom.isQF_onBoundedFormula_iff]; exact hφ
    have heq : ∀ l : M .list, ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons l BVar.elimNil) ↔
        φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l xs) := fun l ↦ by
      have hsub := MSBoundedFormula.realize_substBound (M := M)
        ((L.lhomWithConstants (fun s ↦ M s)).onBoundedFormula φ) σ
        (fun _ ↦ Empty.elim) (BVar.cons l BVar.elimNil)
      have henv : (fun ⦃_⦄ u ↦ (σ u).realize (M := M)
          (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ M _ _ l BVar.elimNil r))) =
          BVar.cons l xs := by
        funext _; funext u; cases u with
        | zero => rfl
        | succ v =>
          change (conTerm (xs v)).realize (M := M) _ = xs v
          rw [realize_conTerm, constantMap_withConstants_con (L := L) (fun s (x : M s) ↦ x)]
      refine hsub.trans ?_; rw [henv]
      exact LHom.realize_onBoundedFormula (L := L) (L' := L[[fun s ↦ M s]]) (M := M)
        (L.lhomWithConstants (fun s ↦ M s)) φ (fun _ ↦ Empty.elim) (BVar.cons l xs)
    have hm := hconst ψ hψQF
    rw [MSSentence.realize_iff, realize_listBigStepInductionAxiom_iff] at hm
    simpa only [listNilVal_comp, listConsVal_comp, heq] using hm

/-! ### 3. Double (Simultaneous) List Induction -/

/-- Double (simultaneous) list induction axiom $I_{X,Y}\varphi$ for `φ` in `.list :: .list :: Δ`. -/
def listDoubleInductionAxiom (ϕ : listBaseLang →ᴸ L) {Δ : List ListSort}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: .list :: Δ)) :
    L.MSBoundedFormula (fun _ ↦ Empty) Δ :=
  let tail1 : ∀ ⦃s⦄, BVar Δ s → L.MSTerm (fun r ↦ Empty ⊕ BVar (.list :: Δ) r) s :=
    fun ⦃_⦄ v ↦ .var (.inr v.succ)
  let base1Body := φ.substBound (BVar.cons (M := L.MSTerm _) (.var (.inr .zero))
    (BVar.cons (M := L.MSTerm _) (nilTerm ϕ) tail1))
  let base2Body := φ.substBound (BVar.cons (M := L.MSTerm _) (nilTerm ϕ)
    (BVar.cons (M := L.MSTerm _) (.var (.inr .zero)) tail1))
  let tail2 : ∀ ⦃s⦄, BVar Δ s →
      L.MSTerm (fun r ↦ Empty ⊕ BVar (.elem :: .elem :: .list :: .list :: Δ) r) s :=
    fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ)
  let stepBody := (φ.weakenHead .elem).weakenHead .elem ⟹ φ.substBound (BVar.cons (M := L.MSTerm _)
    (consTerm ϕ (.var (.inr (.succ .zero))) (.var (.inr (.succ (.succ .zero)))))
    (BVar.cons (M := L.MSTerm _)
      (consTerm ϕ (.var (.inr .zero)) (.var (.inr (.succ (.succ (.succ .zero)))))) tail2))
  (base1Body.all .list ⊓ base2Body.all .list ⊓
    (((stepBody.all .elem).all .elem).all .list).all .list) ⟹ (φ.all .list).all .list

/-- Definitional unfolding of `listDoubleInductionAxiom`. -/
lemma listDoubleInductionAxiom_def (ϕ : listBaseLang →ᴸ L) {Δ : List ListSort}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: .list :: Δ)) :
    listDoubleInductionAxiom ϕ φ =
      let tail1 : ∀ ⦃s⦄, BVar Δ s → L.MSTerm (fun r ↦ Empty ⊕ BVar (.list :: Δ) r) s :=
        fun ⦃_⦄ v ↦ .var (.inr v.succ)
      let base1Body := φ.substBound (BVar.cons (M := L.MSTerm _) (.var (.inr .zero))
        (BVar.cons (M := L.MSTerm _) (nilTerm ϕ) tail1))
      let base2Body := φ.substBound (BVar.cons (M := L.MSTerm _) (nilTerm ϕ)
        (BVar.cons (M := L.MSTerm _) (.var (.inr .zero)) tail1))
      let tail2 : ∀ ⦃s⦄, BVar Δ s →
          L.MSTerm (fun r ↦ Empty ⊕ BVar (.elem :: .elem :: .list :: .list :: Δ) r) s :=
        fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ)
      let stepBody := (φ.weakenHead .elem).weakenHead .elem ⟹ φ.substBound
        (BVar.cons (M := L.MSTerm _)
          (consTerm ϕ (.var (.inr (.succ .zero))) (.var (.inr (.succ (.succ .zero)))))
          (BVar.cons (M := L.MSTerm _)
            (consTerm ϕ (.var (.inr .zero)) (.var (.inr (.succ (.succ (.succ .zero)))))) tail2))
      (base1Body.all .list ⊓ base2Body.all .list ⊓
        (((stepBody.all .elem).all .elem).all .list).all .list) ⟹ (φ.all .list).all .list := rfl

/-- Double list induction schema $\Phi\text{-}\mathrm{DIND}$ over formula family `Φ`. -/
def listDoubleInductionSchema (ϕ : listBaseLang →ᴸ L) (Φ : FormulaFamily L) : L.MSTheory :=
  { σ | ∃ (Δ : List ListSort) (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: .list :: Δ)),
      φ ∈ Φ (.list :: .list :: Δ) ∧ σ = closeAlls (listDoubleInductionAxiom ϕ φ) }

@[simp, grind =] lemma mem_listDoubleInductionSchema_iff (ϕ : listBaseLang →ᴸ L)
    (Φ : FormulaFamily L) {σ : L.MSSentence} : σ ∈ listDoubleInductionSchema ϕ Φ ↔
      ∃ (Δ : List ListSort) (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: .list :: Δ)),
        φ ∈ Φ (.list :: .list :: Δ) ∧ σ = closeAlls (listDoubleInductionAxiom ϕ φ) := Iff.rfl

/-- Semantic characterization of `listDoubleInductionAxiom ϕ φ`. -/
@[simp, grind =] theorem realize_listDoubleInductionAxiom_iff (ϕ : listBaseLang →ᴸ L)
    {Δ : List ListSort} (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: .list :: Δ))
    (M : ListSort → Type w₁) [L.MSStructure M] (xs : ∀ ⦃s⦄, BVar Δ s → M s) :
    (listDoubleInductionAxiom ϕ φ).Realize (fun _ ↦ Empty.elim) xs ↔
      (((∀ l₁ : M .list,
          φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l₁ (BVar.cons (listNilVal ϕ M) xs))) ∧
        (∀ l₂ : M .list,
          φ.Realize (fun _ ↦ Empty.elim) (BVar.cons (listNilVal ϕ M) (BVar.cons l₂ xs))) ∧
        (∀ (l₁ l₂ : M .list) (a₁ a₂ : M .elem),
          φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l₁ (BVar.cons l₂ xs)) →
          φ.Realize (fun _ ↦ Empty.elim)
            (BVar.cons (listConsVal ϕ M a₁ l₁) (BVar.cons (listConsVal ϕ M a₂ l₂) xs)))) →
        ∀ l₁ l₂ : M .list, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l₁ (BVar.cons l₂ xs))) := by
  simp only [listDoubleInductionAxiom, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf,
    MSBoundedFormula.realize_all, MSBoundedFormula.realize_substBound,
    MSBoundedFormula.realize_weakenHead, and_assoc]
  refine imp_congr (and_congr (forall_congr' fun l₁ ↦ ?_) (and_congr (forall_congr' fun l₂ ↦ ?_)
    ⟨fun h l₁ l₂ a₁ a₂ hφ ↦ ?_, fun h l₂ l₁ a₁ a₂ hφ ↦ ?_⟩))
    ⟨fun h l₁ l₂ ↦ h l₂ l₁, fun h l₂ l₁ ↦ h l₁ l₂⟩
  · refine iff_of_eq (congrArg (φ.Realize (fun _ ↦ Empty.elim)) ?_)
    funext _; funext u; rcases u with _ | (_ | _) <;> simp
  · refine iff_of_eq (congrArg (φ.Realize (fun _ ↦ Empty.elim)) ?_)
    funext _; funext u; rcases u with _ | (_ | _) <;> simp
  · refine Eq.mp (congrArg (φ.Realize (fun _ ↦ Empty.elim)) ?_) (h l₂ l₁ a₁ a₂ hφ)
    funext _; funext u; rcases u with _ | (_ | _) <;> simp
  · refine Eq.mp (congrArg (φ.Realize (fun _ ↦ Empty.elim)) ?_) (h l₁ l₂ a₁ a₂ hφ)
    funext _; funext u; rcases u with _ | (_ | _) <;> simp

/-- Model characterization of `listDoubleInductionSchema ϕ Φ`. -/
theorem models_listDoubleInductionSchema_iff (ϕ : listBaseLang →ᴸ L) (Φ : FormulaFamily L)
    (M : ListSort → Type w₁) [L.MSStructure M] :
    M ⊨ listDoubleInductionSchema ϕ Φ ↔
      ∀ (Δ : List ListSort) (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: .list :: Δ)),
        φ ∈ Φ (.list :: .list :: Δ) → ∀ xs : (∀ ⦃s⦄, BVar Δ s → M s),
        ((∀ l₁ : M .list,
            φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l₁ (BVar.cons (listNilVal ϕ M) xs))) ∧
          (∀ l₂ : M .list,
            φ.Realize (fun _ ↦ Empty.elim) (BVar.cons (listNilVal ϕ M) (BVar.cons l₂ xs))) ∧
          (∀ (l₁ l₂ : M .list) (a₁ a₂ : M .elem),
            φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l₁ (BVar.cons l₂ xs)) →
            φ.Realize (fun _ ↦ Empty.elim)
              (BVar.cons (listConsVal ϕ M a₁ l₁) (BVar.cons (listConsVal ϕ M a₂ l₂) xs)))) →
        ∀ l₁ l₂ : M .list, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons l₁ (BVar.cons l₂ xs)) :=
  models_schema_iff (L := L) M
    (B := fun Δ ↦ L.MSBoundedFormula (fun _ ↦ Empty) (.list :: .list :: Δ))
    (P := fun Δ φ ↦ φ ∈ Φ (.list :: .list :: Δ)) (fun _ φ ↦ listDoubleInductionAxiom ϕ φ)
    (fun _ φ xs ↦ realize_listDoubleInductionAxiom_iff ϕ φ M xs)

/-! ### 4. Multivariate Heterogeneous Big-Step Induction -/

/-- Base case `k < p i` in the multivariate big-step induction axiom on `m = n + 1` variables. -/
def multivarBaseCase (ϕ : listBaseLang →ᴸ L) {n : ℕ} (p : Fin (n + 1) → ℕ) {Δ : List ListSort}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate (n + 1) .list ++ Δ))
    (i : Fin (n + 1)) (k : Fin (p i)) : L.MSBoundedFormula (fun _ ↦ Empty) Δ :=
  let Γ := List.replicate k.val .elem ++ (List.replicate n .list ++ Δ)
  let xsVar : Fin k.val → L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .elem :=
    fun r ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem r)))
  let lsVar : Fin n → L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list :=
    fun r ↦ .var (.inr (BVar.inrAppend (List.replicate k.val .elem)
      (BVar.inlAppend (finToBVarReplicate .list r))))
  let terms := Fin.insertNth (α := fun _ ↦ L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list)
    i (consMultTerm ϕ xsVar (nilTerm ϕ)) lsVar
  let tail : ∀ ⦃s⦄, BVar Δ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s := fun ⦃_⦄ v ↦
    .var (.inr (BVar.inrAppend (List.replicate k.val .elem)
      (BVar.inrAppend (List.replicate n .list) v)))
  ((φ.substBound (BVar.appendEnv (M := L.MSTerm _) (replicateBVarEnv terms) tail)).alls
    (List.replicate k.val .elem)).alls (List.replicate n .list)

/-- Multivariate heterogeneous big-step list induction axiom
$I_{\vec{X} \curvearrowright \vec{p}}^{\mathsf{list}} \varphi$. -/
def listMultivarBigStepAxiom (ϕ : listBaseLang →ᴸ L) :
    ∀ {m : ℕ} (_ : Fin m → ℕ) {Δ : List ListSort},
      L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate m .list ++ Δ) →
      L.MSBoundedFormula (fun _ ↦ Empty) Δ
  | 0, _, _, φ => (⊤ ⊓ (φ ⟹ φ)) ⟹ φ
  | n + 1, p, Δ, φ =>
      let bases := MSBoundedFormula.listInf (List.ofFn fun i : Fin (n + 1) ↦
        MSBoundedFormula.listInf (List.ofFn fun k : Fin (p i) ↦ multivarBaseCase ϕ p φ i k))
      let total := sumFin p
      let Γ := List.replicate total .elem ++ (List.replicate (n + 1) .list ++ Δ)
      let xVar (i : Fin (n + 1)) (j : Fin (p i)) : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .elem :=
        .var (.inr (BVar.inlAppend (finToBVarReplicate .elem (finSigmaToFin i j))))
      let lVar (i : Fin (n + 1)) : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list :=
        .var (.inr (BVar.inrAppend (List.replicate total .elem)
          (BVar.inlAppend (finToBVarReplicate .list i))))
      let stepBody : L.MSBoundedFormula (fun _ ↦ Empty) Γ :=
        φ.weakenAppend (List.replicate total .elem) ⟹ φ.substBound (BVar.appendEnv (M := L.MSTerm _)
          (replicateBVarEnv fun i ↦ consMultTerm ϕ (xVar i) (lVar i)) fun ⦃_⦄ v ↦
            .var (.inr (BVar.inrAppend (List.replicate total .elem)
              (BVar.inrAppend (List.replicate (n + 1) .list) v))))
      (bases ⊓ (stepBody.alls (List.replicate total .elem)).alls (List.replicate (n + 1) .list)) ⟹
        φ.alls (List.replicate (n + 1) .list)

/-- Multivariate heterogeneous big-step list induction schema over `m > 0` and `∀ i, 0 < p i`. -/
def listMultivarBigStepSchema (ϕ : listBaseLang →ᴸ L) (Φ : FormulaFamily L) : L.MSTheory :=
  { σ | ∃ (m : ℕ) (_ : 0 < m) (p : Fin m → ℕ) (_ : ∀ i, 0 < p i) (Δ : List ListSort)
      (φ : L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate m .list ++ Δ)),
      φ ∈ Φ (List.replicate m .list ++ Δ) ∧ σ = closeAlls (listMultivarBigStepAxiom ϕ p φ) }

@[simp, grind =] lemma mem_listMultivarBigStepSchema_iff (ϕ : listBaseLang →ᴸ L)
    (Φ : FormulaFamily L) {σ : L.MSSentence} : σ ∈ listMultivarBigStepSchema ϕ Φ ↔
      ∃ (m : ℕ) (_ : 0 < m) (p : Fin m → ℕ) (_ : ∀ i, 0 < p i) (Δ : List ListSort)
        (φ : L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate m .list ++ Δ)),
        φ ∈ Φ (List.replicate m .list ++ Δ) ∧
          σ = closeAlls (listMultivarBigStepAxiom ϕ p φ) := Iff.rfl

private lemma forall_insertNth_iff_update {β : Type*} {n : ℕ} (i : Fin (n + 1)) (v : β)
    (P : (Fin (n + 1) → β) → Prop) :
    (∀ ls : Fin n → β, P (Fin.insertNth (α := fun _ ↦ β) i v ls)) ↔
      ∀ ls : Fin (n + 1) → β, P (Function.update ls i v) := by
  refine ⟨fun h ls ↦ ?_, fun h ls ↦ ?_⟩
  · have hu : Function.update ls i v =
        Fin.insertNth (α := fun _ ↦ β) i v (fun j ↦ ls (i.succAbove j)) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.succAbove_ne]
    rw [hu]; exact h _
  · have hi : Fin.insertNth (α := fun _ ↦ β) i v ls =
        Function.update (Fin.insertNth (α := fun _ ↦ β) i v ls) i v := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hi]; exact h _

private lemma realize_multivarBaseCase_iff (ϕ : listBaseLang →ᴸ L) {n : ℕ} (p : Fin (n + 1) → ℕ)
    {Δ : List ListSort}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate (n + 1) .list ++ Δ))
    (i : Fin (n + 1)) (k : Fin (p i))
    (M : ListSort → Type w₁) [L.MSStructure M] (xs : ∀ ⦃s⦄, BVar Δ s → M s) :
    (multivarBaseCase ϕ p φ i k).Realize (fun _ ↦ Empty.elim) xs ↔
      ∀ (ls : Fin (n + 1) → M .list) (as : Fin k.val → M .elem),
        φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv (Function.update ls i
          (consMultVal (listConsVal ϕ M) as (listNilVal ϕ M)))) xs) := by
  let Q (ls' : Fin n → M .list) (as : Fin k.val → M .elem) : Prop :=
    φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv
      (Fin.insertNth (α := fun _ ↦ M .list) i
        (consMultVal (listConsVal ϕ M) as (listNilVal ϕ M)) ls')) xs)
  simp only [multivarBaseCase, MSBoundedFormula.realize_alls_iff,
    MSBoundedFormula.realize_substBound]
  refine (forall_congr' fun ysL ↦ (forall_congr' fun ysE ↦ iff_of_eq
    (congrArg (φ.Realize (fun _ ↦ Empty.elim)) ?_)).trans (forall_replicateBVarEnv_iff fun as ↦
      Q (fun r ↦ ysL (finToBVarReplicate .list r)) as)).trans ?_
  · rw [realize_appendEnv_replicateBVarEnv]; congr 2
    · funext j; by_cases hj : j = i
      · subst hj; simp [Fin.insertNth_apply_same, BVar.appendEnv_inlAppend]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.insertNth_apply_succAbove, BVar.appendEnv_inlAppend, BVar.appendEnv_inrAppend]
    · funext _; funext w; simp [BVar.appendEnv_inrAppend]
  · exact (forall_replicateBVarEnv_iff fun ls' ↦ ∀ as, Q ls' as).trans (forall_comm.trans
      ((forall_congr' fun as ↦ forall_insertNth_iff_update i
        (consMultVal (listConsVal ϕ M) as (listNilVal ϕ M))
        (fun t ↦ φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv t) xs))).trans
        forall_comm))

/-- Semantic characterization of `listMultivarBigStepAxiom ϕ p φ`. -/
@[simp, grind =] theorem realize_listMultivarBigStepAxiom_iff (ϕ : listBaseLang →ᴸ L) :
    ∀ {m : ℕ} (p : Fin m → ℕ) {Δ : List ListSort}
      (φ : L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate m .list ++ Δ))
      (M : ListSort → Type w₁) [L.MSStructure M] (xs : ∀ ⦃s⦄, BVar Δ s → M s),
      (listMultivarBigStepAxiom ϕ p φ).Realize (fun _ ↦ Empty.elim) xs ↔
        (((∀ (i : Fin m) (k : Fin (p i)) (ls : Fin m → M .list) (as : Fin k.val → M .elem),
            φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv
              (Function.update ls i (consMultVal (listConsVal ϕ M) as (listNilVal ϕ M)))) xs)) ∧
          (∀ (ls : Fin m → M .list) (as : ∀ i : Fin m, Fin (p i) → M .elem),
            φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv ls) xs) →
            φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv
              (fun i ↦ consMultVal (listConsVal ϕ M) (as i) (ls i))) xs))) →
          ∀ ls : Fin m → M .list,
            φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv ls) xs))
  | 0, _, _, φ, M, _, xs => by
    simp only [listMultivarBigStepAxiom, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf,
      MSBoundedFormula.realize_top]
    exact ⟨fun h _ _ ↦ h ⟨trivial, id⟩, fun h _ ↦ h ⟨fun i ↦ i.elim0, fun _ _ hφ ↦ hφ⟩ finZeroElim⟩
  | n + 1, p, Δ, φ, M, _, xs => by
    let SGoal (ls : Fin (n + 1) → M .list) (as : ∀ i : Fin (n + 1), Fin (p i) → M .elem) : Prop :=
      φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv ls) xs) →
        φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv
          fun i ↦ consMultVal (listConsVal ϕ M) (as i) (ls i)) xs)
    simp only [listMultivarBigStepAxiom, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf,
      MSBoundedFormula.realize_listInf, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, MSBoundedFormula.realize_alls_iff,
      MSBoundedFormula.realize_weakenAppend, MSBoundedFormula.realize_substBound]
    refine imp_congr (and_congr (forall_congr' fun i ↦ forall_congr' fun k ↦
        realize_multivarBaseCase_iff ϕ p φ i k M xs) ?_) ?_
    · refine (forall_congr' fun ysL ↦ ?_).trans
        (forall_replicateBVarEnv_iff fun ls ↦ ∀ as, SGoal ls as)
      refine (forall_congr' fun ysE ↦ ?_).trans ((forall_replicateBVarEnv_iff fun f ↦
        SGoal (fun i ↦ ysL (finToBVarReplicate .list i)) (fun i j ↦ f (finSigmaToFin i j))).trans
        (forall_finSigma_iff fun as ↦ SGoal (fun i ↦ ysL (finToBVarReplicate .list i)) as))
      refine imp_congr (iff_of_eq (congrArg (φ.Realize (fun _ ↦ Empty.elim)) ?_))
        (iff_of_eq (congrArg (φ.Realize (fun _ ↦ Empty.elim)) ?_))
      · conv_lhs => rw [← replicateBVarEnv_finToBVarReplicate_eq ysL]
      · rw [realize_appendEnv_replicateBVarEnv]; congr 2
        · funext i; simp [BVar.appendEnv_inlAppend, BVar.appendEnv_inrAppend]
        · funext _; funext w; simp [BVar.appendEnv_inrAppend]
    · refine (forall_congr' fun ysL ↦ iff_of_eq
        (congrArg (φ.Realize (fun _ ↦ Empty.elim)) ?_)).trans
        (forall_replicateBVarEnv_iff fun ls ↦
          φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv ls) xs))
      conv_lhs => rw [← replicateBVarEnv_finToBVarReplicate_eq ysL]

/-- Model characterization of `listMultivarBigStepSchema ϕ Φ`. -/
theorem models_listMultivarBigStepSchema_iff (ϕ : listBaseLang →ᴸ L) (Φ : FormulaFamily L)
    (M : ListSort → Type w₁) [L.MSStructure M] :
    M ⊨ listMultivarBigStepSchema ϕ Φ ↔
      ∀ (m : ℕ), 0 < m → ∀ (p : Fin m → ℕ), (∀ i, 0 < p i) → ∀ (Δ : List ListSort)
        (φ : L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate m .list ++ Δ)),
        φ ∈ Φ (List.replicate m .list ++ Δ) → ∀ xs : (∀ ⦃s⦄, BVar Δ s → M s),
        ((∀ (i : Fin m) (k : Fin (p i)) (ls : Fin m → M .list) (as : Fin k.val → M .elem),
            φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv
              (Function.update ls i (consMultVal (listConsVal ϕ M) as (listNilVal ϕ M)))) xs)) ∧
          (∀ (ls : Fin m → M .list) (as : ∀ i : Fin m, Fin (p i) → M .elem),
            φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv ls) xs) →
            φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv
              (fun i ↦ consMultVal (listConsVal ϕ M) (as i) (ls i))) xs))) →
        ∀ ls : Fin m → M .list,
          φ.Realize (fun _ ↦ Empty.elim) (BVar.appendEnv (replicateBVarEnv ls) xs) := by
  simp only [MSTheory.models_iff, listMultivarBigStepSchema, Set.mem_ofPred_eq]
  refine ⟨fun h m hm p hp Δ φ hφ xs ↦ ?_, fun h σ ⟨m, hm, p, hp, Δ, φ, hφ, hσ⟩ ↦ ?_⟩
  · have hσ := h (closeAlls (listMultivarBigStepAxiom ϕ p φ)) ⟨m, hm, p, hp, Δ, φ, hφ, rfl⟩
    rw [MSSentence.realize_iff, realize_closeAlls_iff] at hσ
    exact (realize_listMultivarBigStepAxiom_iff ϕ p φ M xs).mp (hσ xs)
  · subst hσ; rw [MSSentence.realize_iff, realize_closeAlls_iff]
    exact fun xs ↦ (realize_listMultivarBigStepAxiom_iff ϕ p φ M xs).mpr (h m hm p hp Δ φ hφ xs)

private lemma onBForm_imp {L' : MSLanguage.{u', v', 0} ListSort} (ψ : L →ᴸ L')
    {α : ListSort → Type z₁} {Γ : List ListSort} (φ₁ φ₂ : L.MSBoundedFormula α Γ) :
    ψ.onBoundedFormula (φ₁ ⟹ φ₂) = ψ.onBoundedFormula φ₁ ⟹ ψ.onBoundedFormula φ₂ := rfl
private lemma onBForm_inf {L' : MSLanguage.{u', v', 0} ListSort} (ψ : L →ᴸ L')
    {α : ListSort → Type z₁} {Γ : List ListSort} (φ₁ φ₂ : L.MSBoundedFormula α Γ) :
    ψ.onBoundedFormula (φ₁ ⊓ φ₂) = ψ.onBoundedFormula φ₁ ⊓ ψ.onBoundedFormula φ₂ := rfl
private lemma onBForm_all {L' : MSLanguage.{u', v', 0} ListSort} (ψ : L →ᴸ L')
    {α : ListSort → Type z₁} {Γ : List ListSort} (s : ListSort)
    (φ : L.MSBoundedFormula α (s :: Γ)) :
    ψ.onBoundedFormula (φ.all s) = (ψ.onBoundedFormula φ).all s := rfl

@[simp, grind =] lemma onBoundedFormula_listInductionAxiom {L' : MSLanguage.{u', v', 0} ListSort}
    (ψ : L →ᴸ L') (ϕ : listBaseLang →ᴸ L) {Δ : List ListSort}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)) :
    ψ.onBoundedFormula (listInductionAxiom ϕ φ) =
      listInductionAxiom (ψ.comp ϕ) (ψ.onBoundedFormula φ) := by
  dsimp only [listInductionAxiom]
  rw [onBForm_imp, onBForm_inf, onBForm_all, LHom.onBoundedFormula_substHead, onTerm_nilTerm,
    onBForm_all, onBForm_all, onBForm_imp, LHom.onBoundedFormula_weakenHead,
    LHom.onBoundedFormula_substBound]
  refine congrArg (· ⟹ _) (congrArg (_ ⊓ ·) (congrArg (MSBoundedFormula.all _)
    (congrArg (MSBoundedFormula.all _) (congrArg (_ ⟹ ·)
      (congrArg ((ψ.onBoundedFormula φ).substBound) ?_)))))
  funext _; funext u; cases u with | zero => simp | succ _ => rfl

lemma onTheory_listInductionSchema_open_subset {L' : MSLanguage.{u', v', 0} ListSort}
    (ψ : L →ᴸ L') (ϕ : listBaseLang →ᴸ L) :
    ψ.onTheory (listInductionSchema ϕ (openFormulas L)) ⊆
      listInductionSchema (ψ.comp ϕ) (openFormulas L') := by
  rintro _ ⟨_, ⟨Δ, φ, hφ, rfl⟩, rfl⟩
  refine ⟨Δ, ψ.onBoundedFormula φ, (ψ.isQF_onBoundedFormula_iff φ).mpr hφ, ?_⟩
  change ψ.onBoundedFormula (closeAlls (listInductionAxiom ϕ φ)) = _
  rw [onBoundedFormula_closeAlls, onBoundedFormula_listInductionAxiom]

end InductionSchemas

end Papers.arxiv_2305_08682
