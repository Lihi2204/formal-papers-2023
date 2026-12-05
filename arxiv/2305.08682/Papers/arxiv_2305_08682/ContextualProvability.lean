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

public import Papers.arxiv_2305_08682.Theories

/-!
# Contextual Hilbert Combinators and Substitution Algebra (`arXiv:2305.08682`)

Internal substitution lemmas, contextual propositional and quantifier combinators, and list-term
equality/axiom instantiation helpers driving the constructive multi-sorted Hilbert-calculus proofs
in Stefan Hetzl and Jannik Vierling, *Quantifier-free induction for lists* (`arXiv:2305.08682`,
Sections 3 and 4).

## Main declarations

- **Substitution and weakening infrastructure** (`Papers.arxiv_2305_08682`): `liftBSubst`,
  `liftBSubst_def`, `liftSubstAppend`, `liftSubstAppend_def`, `term_subst_var`,
  `term_relabel_subst`, `term_subst_shift2`, `weakenHead2_eq_substBound`,
  `weakenAppend_eq_substBound`, `weakenAppend_inf`, `substBound_listInf`, `substBound_alls`, plus
  scoped simplification rules in `Papers.arxiv_2305_08682.HilbertCtx`.
- **Contextual Hilbert combinators**: `cast_proves`, `cast_concl`, `ctx_const`, `ctx_mp`,
  `ctx_efq`, `and_fst`, `and_snd`, `ctx_and_intro`, `curry`, `hilbertProves_top`,
  `ctx_listInf_ofFn`, `listInf_ofFn_proj`, `ctx_or_inl`, `ctx_or_inr`, `ctx_or_elim`,
  `hilbertProves_of_forall_mem`, `hilbertProves_substBound`, `hilbertProves_substBound_imp`,
  `ctx_all_intro`, `ctx_alls_intro`, `alls_subst_inst_imp`, `all_weakenHead_self_imp`,
  `imp_ex_weakenHead`, `ctx_ex_elim`, `ctx_eq_refl`, `ctx_eq_symm`, `ctx_eq_trans`,
  `substBound_congr_imp`.
- **List-signature combinators**: `ctx_consTerm_congr`, `ctx_appendTerm_congr`, `isQF_substBound`,
  `hilbertProves_nil_ne_cons`, `hilbertProves_cons_inj`, `hilbertProves_append_nil_left`,
  `hilbertProves_append_cons_left`, `hilbertProves_caseAnalysis_inst`, `consMultTerm_cast`.

## Source correspondence (`paper.tex`, `arXiv:2305.08682`)

- Shared proof-calculus infrastructure supporting `\label{lem:11}`, and `\label{lem:6}`.

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2305_08682

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage

/-! ### 1. Bound-Variable Substitution and Weakening Algebra -/

section GeneralSorted

variable {S : Type w} {L : MSLanguage.{u, v, w} S} {T T' : L.MSTheory}

/-- Extends a bound-variable term substitution `σ` to `Empty ⊕ BVar Γ s` by preserving empty free
variables. -/
@[expose] def liftBSubst {Γ Δ : List S}
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) :
    ∀ ⦃s⦄, Empty ⊕ BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s :=
  fun ⦃s⦄ x ↦ Sum.elim (fun a ↦ .var (.inl a)) (@σ s) x

/-- Definitional unfolding of `liftBSubst`. -/
lemma liftBSubst_def {Γ Δ : List S}
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) :
    liftBSubst σ = fun ⦃s⦄ x ↦ Sum.elim (fun a ↦ .var (.inl a)) (@σ s) x := rfl

/-- Identity substitution leaves every term unchanged. -/
theorem term_subst_var {β : S → Type*} {s : S} (t : L.MSTerm β s) :
    t.subst (fun ⦃_⦄ a ↦ .var a) = t := by
  induction t with | var => simp | func _ _ ih => simp [ih]

private lemma term_relabel_relabel {β γ δ : S → Type*} {s : S} (t : L.MSTerm β s)
    (f : ∀ ⦃r⦄, β r → γ r) (g : ∀ ⦃r⦄, γ r → δ r) :
    (t.relabel f).relabel g = t.relabel (fun ⦃_⦄ a ↦ g (f a)) := by
  induction t with | var => simp | func _ _ ih => simp [ih]

private lemma term_subst_subst {β γ δ : S → Type*} {s : S} (t : L.MSTerm β s)
    (σ : ∀ ⦃r⦄, β r → L.MSTerm γ r) (τ : ∀ ⦃r⦄, γ r → L.MSTerm δ r) :
    (t.subst σ).subst τ = t.subst (fun ⦃_⦄ x ↦ (σ x).subst τ) := by
  induction t with | var => simp | func _ _ ih => simp [ih]

private lemma term_relabel_eq_subst {β γ : S → Type*} {s : S} (t : L.MSTerm β s)
    (g : ∀ ⦃r⦄, β r → γ r) : t.relabel g = t.subst (fun ⦃_⦄ a ↦ .var (g a)) := by
  induction t with | var => simp | func _ _ ih => simp [ih]

/-- Composing a term relabeling with a subsequent substitution. -/
theorem term_relabel_subst {β γ δ : S → Type*} {s : S} (t : L.MSTerm β s)
    (g : ∀ ⦃r⦄, β r → γ r) (σ : ∀ ⦃r⦄, γ r → L.MSTerm δ r) :
    (t.relabel g).subst σ = t.subst (fun ⦃_⦄ a ↦ σ (g a)) := by
  rw [term_relabel_eq_subst, term_subst_subst]; rfl

/-- Shifting bound variables by two positions via `subst` equals `relabel`. -/
theorem term_subst_shift2 {Γ : List S} {s₁ s₂ s : S}
    (t : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s) :
    t.subst (liftBSubst (Δ := s₂ :: s₁ :: Γ) fun ⦃_⦄ v ↦ .var (.inr v.succ.succ)) =
      t.relabel (fun ⦃_⦄ ↦ Sum.map id fun (v : BVar Γ _) ↦
        (v.succ.succ : BVar (s₂ :: s₁ :: Γ) _)) := by
  rw [term_relabel_eq_subst]; congr 1; funext r a; cases a <;> rfl

private lemma bvar_append_cases {Γ : List S} :
    ∀ {Ξ : List S} {s : S} (z : BVar (Ξ ++ Γ) s),
      (∃ u : BVar Ξ s, z = BVar.inlAppend u) ∨ (∃ v : BVar Γ s, z = BVar.inrAppend Ξ v)
  | [], _, z => .inr ⟨z, rfl⟩
  | _ :: _, _, .zero => .inl ⟨.zero, rfl⟩
  | _ :: _, _, .succ w =>
    match bvar_append_cases w with
    | .inl ⟨u, hu⟩ => .inl ⟨u.succ, hu ▸ (BVar.inlAppend_succ u).symm⟩
    | .inr ⟨v, hv⟩ => .inr ⟨v, hv ▸ (BVar.inrAppend_cons _ _ v).symm⟩

private lemma apply_appendEnv {M N : S → Sort*} (h : ∀ ⦃s⦄, M s → N s) :
    ∀ {Ξ Γ : List S} (g₁ : ∀ ⦃s⦄, BVar Ξ s → M s) (g₂ : ∀ ⦃s⦄, BVar Γ s → M s)
      {s : S} (w : BVar (Ξ ++ Γ) s), h (BVar.appendEnv g₁ g₂ w) =
        BVar.appendEnv (fun ⦃_⦄ u ↦ h (g₁ u)) (fun ⦃_⦄ v ↦ h (g₂ v)) w
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, _, _, _, .zero => rfl
  | _ :: _, _, g₁, g₂, _, .succ w => apply_appendEnv h (fun ⦃_⦄ u ↦ g₁ u.succ) g₂ w

private lemma renameBound_eq_mapVars {Γ Δ : List S} (ρ : ∀ ⦃s⦄, BVar Γ s → BVar Δ s)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    φ.renameBound ρ = φ.mapVars (fun _ ↦ Sum.map id fun v ↦ ρ v) := rfl

private lemma renameBound_eq_substBound {Γ Δ : List S} (ρ : ∀ ⦃s⦄, BVar Γ s → BVar Δ s)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    φ.renameBound ρ = φ.substBound (fun ⦃_⦄ v ↦ .var (.inr (ρ v))) := by
  induction φ generalizing Δ with
  | falsum => simp [renameBound_eq_mapVars]
  | equal t₁ t₂ =>
    rw [renameBound_eq_mapVars, MSBoundedFormula.substBound_equal]
    refine congrArg₂ MSBoundedFormula.equal ?_ ?_ <;>
      · rw [term_relabel_eq_subst]; congr 1; funext r x; cases x <;> rfl
  | rel R ts =>
    rw [renameBound_eq_mapVars, MSBoundedFormula.substBound_rel]
    refine congrArg (MSBoundedFormula.rel R) (funext fun i ↦ ?_)
    rw [term_relabel_eq_subst]; congr 1; funext r x; cases x <;> rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [renameBound_eq_mapVars, MSBoundedFormula.mapVars_imp, MSBoundedFormula.substBound_imp,
      ← renameBound_eq_mapVars, ← renameBound_eq_mapVars, ih₁, ih₂]
  | @all Γ₀ s₀ θ ih =>
    rw [renameBound_eq_mapVars, MSBoundedFormula.substBound_all]
    change (θ.mapVars (BVar.liftVarMap _)).all s₀ = _
    have hlift : BVar.liftVarMap (α := fun _ ↦ Empty) (β := fun _ ↦ Empty) (s₀ := s₀)
        (Γ := Γ₀) (Δ := Δ) (fun _ ↦ Sum.map id fun v ↦ ρ v) =
        fun _ ↦ Sum.map id fun (v : BVar (s₀ :: Γ₀) _) ↦
          BVar.cons (M := fun q ↦ BVar (s₀ :: Δ) q) BVar.zero (fun ⦃_⦄ w ↦ (ρ w).succ) v := by
      funext r x; rcases x with _ | (_ | _) <;> rfl
    rw [hlift, ← renameBound_eq_mapVars, ih]; congr 2; funext _ u; cases u <;> rfl

/-- Double head weakening coincides with shifting bound variables by two positions. -/
theorem weakenHead2_eq_substBound {Γ : List S} (s₁ s₂ : S)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    (φ.weakenHead s₁).weakenHead s₂ =
      φ.substBound (fun ⦃_⦄ v ↦ .var (.inr v.succ.succ)) := by
  rw [MSBoundedFormula.weakenHead_eq_substBound, MSBoundedFormula.weakenHead_eq_substBound,
    MSBoundedFormula.substBound_substBound]; rfl

/-- Context-append weakening coincides with `substBound` along `BVar.inrAppend`. -/
theorem weakenAppend_eq_substBound {Γ : List S} (Ξ : List S)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    φ.weakenAppend Ξ = φ.substBound (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξ v))) := by
  rw [MSBoundedFormula.weakenAppend_def]; exact renameBound_eq_substBound _ φ

private lemma weakenAppend_nil {Γ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    φ.weakenAppend [] = φ := by
  rw [weakenAppend_eq_substBound]; simpa only [BVar.inrAppend_nil] using φ.substBound_id

private lemma weakenHead_weakenAppend {Γ : List S} (s : S) (Ξ : List S)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    (φ.weakenAppend Ξ).weakenHead s = φ.weakenAppend (s :: Ξ) := by
  rw [MSBoundedFormula.weakenHead_eq_substBound, weakenAppend_eq_substBound,
    weakenAppend_eq_substBound, MSBoundedFormula.substBound_substBound]; rfl

/-- `weakenAppend` distributes over conjunction. -/
theorem weakenAppend_inf {Γ : List S} (Ξ : List S)
    (φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    (φ ⊓ ψ).weakenAppend Ξ = φ.weakenAppend Ξ ⊓ ψ.weakenAppend Ξ := by
  simp only [weakenAppend_eq_substBound]
  rfl

/-- `substBound` distributes over `MSBoundedFormula.listInf`. -/
theorem substBound_listInf {Γ Δ : List S}
    (l : List (L.MSBoundedFormula (fun _ ↦ Empty) Γ))
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) :
    (MSBoundedFormula.listInf l).substBound σ =
      MSBoundedFormula.listInf (l.map fun φ ↦ φ.substBound σ) := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg (_ ⊓ ·) ih

/-- Lifts a bound-variable substitution `σ` across an outer quantifier prefix `Ξ`. -/
@[expose] def liftSubstAppend {Γ Δ : List S} (Ξ : List S)
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) :
    ∀ ⦃s⦄, BVar (Ξ ++ Γ) s → L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξ ++ Δ) r) s :=
  BVar.appendEnv (fun ⦃_⦄ u ↦ .var (.inr (BVar.inlAppend u)))
    (fun ⦃_⦄ v ↦ (σ v).relabel (fun ⦃_⦄ ↦ Sum.map id (BVar.inrAppend Ξ)))

/-- Definitional unfolding of `liftSubstAppend`. -/
lemma liftSubstAppend_def {Γ Δ : List S} (Ξ : List S)
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) :
    liftSubstAppend Ξ σ = BVar.appendEnv (fun ⦃_⦄ u ↦ .var (.inr (BVar.inlAppend u)))
      (fun ⦃_⦄ v ↦ (σ v).relabel (fun ⦃_⦄ ↦ Sum.map id (BVar.inrAppend Ξ))) := rfl

/-- `substBound` commutes with iterated universal quantification `MSBoundedFormula.alls`. -/
theorem substBound_alls {Γ Δ : List S} :
    ∀ (Ξ : List S) (χ : L.MSBoundedFormula (fun _ ↦ Empty) (Ξ ++ Γ))
      (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s),
      (χ.alls Ξ).substBound σ = (χ.substBound (liftSubstAppend Ξ σ)).alls Ξ
  | [], χ, σ => by
    change χ.substBound σ = χ.substBound (liftSubstAppend [] σ); congr 1; funext s v
    have hid : (fun ⦃r⦄ (x : Empty ⊕ BVar Δ r) ↦ Sum.map id (BVar.inrAppend []) x) =
        fun ⦃_⦄ x ↦ x := by funext r x; cases x <;> rfl
    exact (congrArg (MSTerm.relabel · (σ v)) hid |>.trans (MSTerm.relabel_id (σ v))).symm
  | s₀ :: Ξ, χ, σ => by
    change ((χ.all s₀).alls Ξ).substBound σ =
      ((χ.substBound (liftSubstAppend (s₀ :: Ξ) σ)).all s₀).alls Ξ
    rw [substBound_alls Ξ (χ.all s₀) σ, MSBoundedFormula.substBound_all]
    refine congrArg (MSBoundedFormula.alls Ξ) (congrArg (MSBoundedFormula.all s₀)
      (congrArg χ.substBound (funext fun _ ↦ funext fun z ↦ ?_)))
    cases z with
    | zero => rfl
    | succ w =>
      change MSTerm.relabel (fun ⦃_⦄ ↦ Sum.map id BVar.succ) (liftSubstAppend Ξ σ w) =
        liftSubstAppend (s₀ :: Ξ) σ w.succ
      dsimp only [liftSubstAppend]
      rw [apply_appendEnv (fun ⦃r⦄ (t : L.MSTerm (fun q ↦ Empty ⊕ BVar (Ξ ++ Δ) q) r) ↦
        t.relabel (fun ⦃_⦄ ↦ Sum.map id (BVar.succ (s' := s₀))))]
      rcases bvar_append_cases w with ⟨u, rfl⟩ | ⟨v, rfl⟩
      · rw [BVar.appendEnv_inlAppend, ← BVar.inlAppend_succ u, BVar.appendEnv_inlAppend]; rfl
      · rw [BVar.appendEnv_inrAppend, ← BVar.inrAppend_cons s₀ Ξ v, BVar.appendEnv_inrAppend,
          term_relabel_relabel]; congr 1; funext r a; cases a with
        | inl e => exact e.elim
        | inr y => rfl

/- Scoped simplification lemmas for bound-variable substitution, weakening, and list terms used
   inside the Hilbert-calculus derivation modules. -/
namespace HilbertCtx

@[scoped simp] lemma liftBSubst_inr {Γ Δ : List S}
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) {s : S} (v : BVar Γ s) :
    liftBSubst σ (.inr v) = σ v := rfl

@[scoped simp] lemma liftSubstAppend_inlAppend {Γ Δ : List S} (Ξ : List S)
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) {s : S} (u : BVar Ξ s) :
    liftSubstAppend Ξ σ (BVar.inlAppend u) = .var (.inr (BVar.inlAppend u)) := by
  rw [liftSubstAppend_def, BVar.appendEnv_inlAppend]

@[scoped simp] lemma liftSubstAppend_inrAppend {Γ Δ : List S} (Ξ : List S)
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) {s : S} (v : BVar Γ s) :
    liftSubstAppend Ξ σ (BVar.inrAppend Ξ v) =
      (σ v).relabel (fun ⦃_⦄ ↦ Sum.map id (BVar.inrAppend Ξ)) := by
  rw [liftSubstAppend_def, BVar.appendEnv_inrAppend]

@[scoped simp] lemma term_subst_var_eq {β γ : S → Type*} (f : ∀ ⦃s⦄, β s → L.MSTerm γ s)
    {s : S} (x : β s) : (MSTerm.var x).subst f = f x := rfl

@[scoped simp] lemma term_relabel_var_eq {β γ : S → Type*} (g : ∀ ⦃s⦄, β s → γ s)
    {s : S} (x : β s) : (MSTerm.var x : L.MSTerm β s).relabel g = .var (g x) := rfl

@[scoped simp] lemma substBound_bdEqual {Γ Δ : List S} {s : S}
    (t₁ t₂ : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s)
    (σ : ∀ ⦃r⦄, BVar Γ r → L.MSTerm (fun q ↦ Empty ⊕ BVar Δ q) r) :
    (t₁ =' t₂).substBound σ = (t₁.subst (liftBSubst σ) =' t₂.subst (liftBSubst σ)) := rfl

@[scoped simp] lemma substBound_inf {Γ Δ : List S}
    (φ₁ φ₂ : L.MSBoundedFormula (fun _ ↦ Empty) Γ)
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) :
    (φ₁ ⊓ φ₂).substBound σ = φ₁.substBound σ ⊓ φ₂.substBound σ := rfl

@[scoped simp] lemma substBound_sup {Γ Δ : List S}
    (φ₁ φ₂ : L.MSBoundedFormula (fun _ ↦ Empty) Γ)
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) :
    (φ₁ ⊔ φ₂).substBound σ = φ₁.substBound σ ⊔ φ₂.substBound σ := rfl

@[scoped simp] lemma substBound_ex {Γ Δ : List S} {s₀ : S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ))
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) :
    (φ.ex s₀).substBound σ = (φ.substBound (BVar.cons (.var (.inr .zero))
      (fun ⦃_⦄ v ↦ (σ v).relabel (fun ⦃_⦄ ↦ Sum.map id BVar.succ)))).ex s₀ := by
  change (∼((∼φ).all s₀)).substBound σ = _
  rw [MSBoundedFormula.substBound_not, MSBoundedFormula.substBound_all,
    MSBoundedFormula.substBound_not]; rfl

@[scoped simp] lemma weakenHead_imp {Γ : List S} (s : S)
    (φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    (φ ⟹ ψ).weakenHead s = φ.weakenHead s ⟹ ψ.weakenHead s := by
  simp only [MSBoundedFormula.weakenHead_eq_substBound, MSBoundedFormula.substBound_imp]

@[scoped simp] lemma weakenHead_not {Γ : List S} (s : S)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) : (∼φ).weakenHead s = ∼(φ.weakenHead s) := by
  simp only [MSBoundedFormula.weakenHead_eq_substBound, MSBoundedFormula.substBound_not]

@[scoped simp] lemma weakenHead_inf {Γ : List S} (s : S)
    (φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    (φ ⊓ ψ).weakenHead s = φ.weakenHead s ⊓ ψ.weakenHead s := by
  simp only [MSBoundedFormula.weakenHead_eq_substBound, substBound_inf]

@[scoped simp] lemma weakenHead_sup {Γ : List S} (s : S)
    (φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    (φ ⊔ ψ).weakenHead s = φ.weakenHead s ⊔ ψ.weakenHead s := by
  simp only [MSBoundedFormula.weakenHead_eq_substBound, substBound_sup]

@[scoped simp] lemma appendEnv_zero_apply {M : S → Sort*} {s₀ : S} {Δ Γ : List S}
    (ys : ∀ ⦃s⦄, BVar (s₀ :: Δ) s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    BVar.appendEnv ys xs .zero = ys .zero := rfl

@[scoped simp] lemma appendEnv_succ_apply {M : S → Sort*} {s₀ s : S} {Δ Γ : List S}
    (ys : ∀ ⦃r⦄, BVar (s₀ :: Δ) r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r) (v : BVar (Δ ++ Γ) s) :
    BVar.appendEnv ys xs v.succ = BVar.appendEnv (fun ⦃_⦄ w ↦ ys w.succ) xs v := rfl

end HilbertCtx

open HilbertCtx

/-! ### 2. Contextual Propositional and Quantifier Combinators -/

/-- Rewrites the formula proved by `T.HilbertProves` along an equality. -/
theorem cast_proves {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : T.HilbertProves φ₁) (heq : φ₁ = φ₂) : T.HilbertProves φ₂ := heq ▸ h

/-- Rewrites the consequent of a contextual implication along an equality. -/
theorem cast_concl {Γ : List S} {ctx ψ₁ ψ₂ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : T.HilbertProves (ctx ⟹ ψ₁)) (heq : ψ₁ = ψ₂) : T.HilbertProves (ctx ⟹ ψ₂) := heq ▸ h

/-- Weakens an unconditionally provable formula by prepending an arbitrary context premise `ctx`. -/
theorem ctx_const {Γ : List S} {ctx φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : T.HilbertProves φ) : T.HilbertProves (ctx ⟹ φ) := .mp (.logicAx (.propK φ ctx)) h

/-- Contextual modus ponens under hypothesis `ctx`. -/
theorem ctx_mp {Γ : List S} {ctx φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h₁ : T.HilbertProves (ctx ⟹ φ ⟹ ψ)) (h₂ : T.HilbertProves (ctx ⟹ φ)) :
    T.HilbertProves (ctx ⟹ ψ) := .mp (.mp (.logicAx (.propS ctx φ ψ)) h₁) h₂

private lemma ctx2_mp {Γ : List S} {α β φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h₁ : T.HilbertProves (α ⟹ β ⟹ φ ⟹ ψ)) (h₂ : T.HilbertProves (α ⟹ β ⟹ φ)) :
    T.HilbertProves (α ⟹ β ⟹ ψ) := ctx_mp (h₁.imp_trans (.logicAx (.propS β φ ψ))) h₂

private lemma imp_swap_thm {Γ : List S} {φ ψ χ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : T.HilbertProves (φ ⟹ ψ ⟹ χ)) : T.HilbertProves (ψ ⟹ φ ⟹ χ) :=
  ctx2_mp (ctx2_mp (ctx_const (ctx_const h)) (ctx_const (.id φ))) (.logicAx (.propK ψ φ))

private lemma ctx_by_contra {Γ : List S} {ctx φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : T.HilbertProves (ctx ⟹ ∼φ ⟹ ⊥)) : T.HilbertProves (ctx ⟹ φ) :=
  h.imp_trans (.logicAx (.propDN φ))

/-- Contextual ex falso quodlibet under hypothesis `ctx`. -/
theorem ctx_efq {Γ : List S} {ctx φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : T.HilbertProves (ctx ⟹ ⊥)) : T.HilbertProves (ctx ⟹ φ) := h.imp_trans (.efq φ)

private lemma syllogism_ax {Γ : List S} (φ ψ χ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    T.HilbertProves ((ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ φ ⟹ χ) :=
  (MSTheory.HilbertProves.logicAx (.propK (ψ ⟹ χ) φ)).imp_trans (.logicAx (.propS φ ψ χ))

private lemma imp_swap_ax {Γ : List S} (φ ψ χ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    T.HilbertProves ((φ ⟹ ψ ⟹ χ) ⟹ ψ ⟹ φ ⟹ χ) :=
  ctx_mp ((MSTheory.HilbertProves.logicAx (.propS φ ψ χ)).imp_trans
    (syllogism_ax ψ (φ ⟹ ψ) (φ ⟹ χ))) (ctx_const (.logicAx (.propK ψ φ)))

/-- Left projection `(φ ⊓ ψ) ⟹ φ` in the Hilbert calculus. -/
theorem and_fst {Γ : List S} (φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    T.HilbertProves ((φ ⊓ ψ) ⟹ φ) :=
  ctx_by_contra (ctx2_mp (.logicAx (.propK (φ ⊓ ψ) (∼φ)))
    (ctx_const (.mp (syllogism_ax φ ⊥ (∼ψ)) (.efq (∼ψ)))))

/-- Right projection `(φ ⊓ ψ) ⟹ ψ` in the Hilbert calculus. -/
theorem and_snd {Γ : List S} (φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    T.HilbertProves ((φ ⊓ ψ) ⟹ ψ) :=
  ctx_by_contra (ctx2_mp (.logicAx (.propK (φ ⊓ ψ) (∼ψ)))
    (ctx_const (.logicAx (.propK (∼ψ) φ))))

/-- Contextual conjunction introduction under `ctx`. -/
theorem ctx_and_intro {Γ : List S} {ctx φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (hφ : T.HilbertProves (ctx ⟹ φ)) (hψ : T.HilbertProves (ctx ⟹ ψ)) :
    T.HilbertProves (ctx ⟹ (φ ⊓ ψ)) := by
  change T.HilbertProves (ctx ⟹ (φ ⟹ ψ ⟹ ⊥) ⟹ ⊥)
  exact ctx2_mp (ctx2_mp (ctx_const (.id (φ ⟹ ψ ⟹ ⊥)))
    (ctx_mp (ctx_const (.logicAx (.propK φ (φ ⟹ ψ ⟹ ⊥)))) hφ))
    (ctx_mp (ctx_const (.logicAx (.propK ψ (φ ⟹ ψ ⟹ ⊥)))) hψ)

private lemma and_intro_ax {Γ : List S} (φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    T.HilbertProves (φ ⟹ ψ ⟹ (φ ⊓ ψ)) :=
  (imp_swap_thm (.id (φ ⟹ ψ ⟹ ⊥))).imp_trans (imp_swap_ax (φ ⟹ ψ ⟹ ⊥) ψ ⊥)

/-- Currying: from `(φ ⊓ ψ) ⟹ χ`, derive `φ ⟹ ψ ⟹ χ`. -/
theorem curry {Γ : List S} {φ ψ χ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : T.HilbertProves ((φ ⊓ ψ) ⟹ χ)) : T.HilbertProves (φ ⟹ ψ ⟹ χ) :=
  (and_intro_ax φ ψ).imp_trans (.mp (syllogism_ax ψ (φ ⊓ ψ) χ) h)

/-- Truth `⊤` is provable from any theory in any context. -/
theorem hilbertProves_top {Γ : List S} :
    T.HilbertProves (⊤ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) := .id ⊥

/-- Contextual finite-conjunction introduction across `List.ofFn fs`. -/
theorem ctx_listInf_ofFn {Γ : List S} {ctx : L.MSBoundedFormula (fun _ ↦ Empty) Γ} :
    ∀ {m : ℕ} {fs : Fin m → L.MSBoundedFormula (fun _ ↦ Empty) Γ},
      (∀ i, T.HilbertProves (ctx ⟹ fs i)) →
      T.HilbertProves (ctx ⟹ MSBoundedFormula.listInf (List.ofFn fs))
  | 0, _, _ => ctx_const hilbertProves_top
  | _ + 1, fs, h => by
    rw [List.ofFn_succ, MSBoundedFormula.listInf]
    exact ctx_and_intro (h 0) (ctx_listInf_ofFn fun i ↦ h i.succ)

/-- Projection out of a finite conjunction `MSBoundedFormula.listInf (List.ofFn fs)`. -/
theorem listInf_ofFn_proj {Γ : List S} :
    ∀ {m : ℕ} (fs : Fin m → L.MSBoundedFormula (fun _ ↦ Empty) Γ) (i : Fin m),
      T.HilbertProves (MSBoundedFormula.listInf (List.ofFn fs) ⟹ fs i)
  | 0, _, i => i.elim0
  | _ + 1, _, ⟨0, _⟩ => by rw [List.ofFn_succ, MSBoundedFormula.listInf]; exact and_fst _ _
  | _ + 1, fs, ⟨i + 1, hi⟩ => by
    rw [List.ofFn_succ, MSBoundedFormula.listInf]
    exact (and_snd _ _).imp_trans (listInf_ofFn_proj (fun j ↦ fs j.succ) ⟨i, by omega⟩)

/-- Contextual left disjunction introduction under `ctx`. -/
theorem ctx_or_inl {Γ : List S} {ctx φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : T.HilbertProves (ctx ⟹ φ)) : T.HilbertProves (ctx ⟹ (φ ⊔ ψ)) :=
  ctx2_mp (ctx_const (ctx_const (.efq ψ)))
    (ctx2_mp (ctx_const (.id (∼φ))) (ctx_mp (ctx_const (.logicAx (.propK φ (∼φ)))) h))

/-- Contextual right disjunction introduction under `ctx`. -/
theorem ctx_or_inr {Γ : List S} {ctx φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : T.HilbertProves (ctx ⟹ ψ)) : T.HilbertProves (ctx ⟹ (φ ⊔ ψ)) :=
  h.imp_trans (.logicAx (.propK ψ (∼φ)))

/-- Contextual disjunction elimination under `ctx`. -/
theorem ctx_or_elim {Γ : List S} {ctx φ ψ χ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (hor : T.HilbertProves (ctx ⟹ (φ ⊔ ψ))) (hφ : T.HilbertProves ((ctx ⊓ φ) ⟹ χ))
    (hψ : T.HilbertProves ((ctx ⊓ ψ) ⟹ χ)) : T.HilbertProves (ctx ⟹ χ) := by
  refine ctx_by_contra ?_
  have hnφ := (curry hφ).imp_trans (imp_swap_thm (syllogism_ax φ χ ⊥))
  have hψ' := ctx2_mp (hor.imp_trans (.logicAx (.propK (∼φ ⟹ ψ) (∼χ)))) hnφ
  exact ctx2_mp (ctx_const (.id (∼χ)))
    (ctx2_mp ((curry hψ).imp_trans (.logicAx (.propK (ψ ⟹ χ) (∼χ)))) hψ')

/-- Theory interpretability: if `T'` proves every axiom of `T`, it proves every consequence of `T`.
-/
theorem hilbertProves_of_forall_mem {Γ : List S}
    {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (hT : ∀ σ ∈ T, T'.HilbertProves σ) (h : T.HilbertProves φ) : T'.HilbertProves φ := by
  induction h with
  | ax hσ => exact hT _ hσ | logicAx hlog => exact .logicAx hlog
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂ | gen s₀ _ ih => exact .gen s₀ ih
  | weaken s₀ _ ih => exact .weaken s₀ ih

private lemma hilbertProves_substBound_nil :
    ∀ {Δ : List S} {φ : L.MSSentence}
      (σ : ∀ ⦃s⦄, BVar [] s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s),
      T.HilbertProves φ → T.HilbertProves (φ.substBound σ)
  | [], φ, σ, h => by
    have hσ : σ = fun ⦃_⦄ v ↦ .var (.inr v) := funext fun _ ↦ funext fun v ↦ nomatch v
    rw [hσ, MSBoundedFormula.substBound_id]; exact h
  | s :: Δ, φ, _, h => by
    let eNil : ∀ ⦃q⦄, BVar [] q → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) q := BVar.elimNil
    have hw := MSTheory.HilbertProves.weaken s (hilbertProves_substBound_nil eNil h)
    rw [MSBoundedFormula.weakenHead_eq_substBound, MSBoundedFormula.substBound_substBound] at hw
    exact cast_proves hw (congrArg φ.substBound (funext fun _ ↦ funext fun v ↦ nomatch v))

/-- Simultaneous bound-variable substitution preserves Hilbert provability. -/
theorem hilbertProves_substBound :
    ∀ {Γ Δ : List S} {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
      (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s),
      T.HilbertProves φ → T.HilbertProves (φ.substBound σ)
  | [], _, _, σ, h => hilbertProves_substBound_nil σ h
  | s₀ :: _, _, φ, σ, h => by
    have hsub := hilbertProves_substBound (fun ⦃_⦄ v ↦ σ v.succ) (.gen s₀ h)
    rw [MSBoundedFormula.substBound_all] at hsub
    have hinst := MSTheory.HilbertProves.all_inst (σ .zero) hsub
    rw [MSBoundedFormula.substHead_def, MSBoundedFormula.substBound_substBound] at hinst
    refine cast_proves hinst (congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ ?_))
    cases u with
    | zero => simp
    | succ w =>
      simp only [BVar.cons_succ, term_relabel_subst]
      exact congrArg (MSTerm.subst · (σ w.succ))
        (by funext r a; cases a <;> simp) |>.trans (term_subst_var _)

/-- Simultaneous bound-variable substitution distributes across provable implications. -/
theorem hilbertProves_substBound_imp {Γ Δ : List S}
    {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s)
    (h : T.HilbertProves (φ ⟹ ψ)) : T.HilbertProves (φ.substBound σ ⟹ ψ.substBound σ) := by
  simpa only [MSBoundedFormula.substBound_imp] using hilbertProves_substBound σ h

/-- Contextual universal introduction under weakened `ctx`. -/
theorem ctx_all_intro {Γ : List S} {s₀ : S} {ctx : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    {φ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ)}
    (h : T.HilbertProves (ctx.weakenHead s₀ ⟹ φ)) : T.HilbertProves (ctx ⟹ φ.all s₀) :=
  (MSTheory.HilbertProves.logicAx (.allVac ctx)).imp_trans
    (.mp (.logicAx (.allDist _ _)) (.gen s₀ h))

/-- Contextual iterated universal introduction over a quantifier prefix `Ξ`. -/
theorem ctx_alls_intro {Γ : List S} {ctx : L.MSBoundedFormula (fun _ ↦ Empty) Γ} :
    ∀ (Ξ : List S) {φ : L.MSBoundedFormula (fun _ ↦ Empty) (Ξ ++ Γ)},
      T.HilbertProves (ctx.weakenAppend Ξ ⟹ φ) → T.HilbertProves (ctx ⟹ φ.alls Ξ)
  | [], _, h => by rwa [weakenAppend_nil] at h
  | s₀ :: Ξ, _, h => by
    rw [← weakenHead_weakenAppend] at h; exact ctx_alls_intro Ξ (ctx_all_intro h)

private lemma alls_inst_imp {Γ : List S} :
    ∀ (Ξ : List S) (χ : L.MSBoundedFormula (fun _ ↦ Empty) (Ξ ++ Γ))
      (ts : ∀ ⦃s⦄, BVar Ξ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s),
      T.HilbertProves (χ.alls Ξ ⟹
        χ.substBound (BVar.appendEnv ts (fun ⦃_⦄ v ↦ .var (.inr v))))
  | [], χ, ts => by
    change T.HilbertProves (χ ⟹ χ.substBound _)
    have hnil : BVar.appendEnv ts (fun ⦃_⦄ (v : BVar Γ _) ↦ (.var (.inr v) : L.MSTerm _ _)) =
        fun ⦃_⦄ v ↦ .var (.inr v) := funext fun _ ↦ funext fun v ↦ by simp [BVar.appendEnv_nil]
    rw [hnil, MSBoundedFormula.substBound_id]; exact .id χ
  | s₀ :: Ξ, χ, ts => by
    have ih := alls_inst_imp Ξ (χ.all s₀) (fun ⦃_⦄ u ↦ ts u.succ)
    rw [MSBoundedFormula.substBound_all] at ih
    have hinst := ih.imp_trans (.logicAx (.allInst _ (ts .zero)))
    rw [MSBoundedFormula.substHead_def, MSBoundedFormula.substBound_substBound] at hinst
    refine cast_concl hinst (congrArg χ.substBound (funext fun _ ↦ funext fun z ↦ ?_))
    cases z with
    | zero => simp
    | succ w =>
      simp only [BVar.cons_succ, appendEnv_succ_apply, term_relabel_subst]
      exact congrArg (MSTerm.subst · _)
        (by funext r a; cases a <;> simp) |>.trans (term_subst_var _)

/-- Simultaneous substitution and multi-variable instantiation for `MSBoundedFormula.alls`. -/
theorem alls_subst_inst_imp {Γ Δ : List S} (Ξ : List S)
    (χ : L.MSBoundedFormula (fun _ ↦ Empty) (Ξ ++ Γ))
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s)
    (ts : ∀ ⦃s⦄, BVar Ξ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) :
    T.HilbertProves ((χ.alls Ξ).substBound σ ⟹ χ.substBound (BVar.appendEnv ts σ)) := by
  have h1 : T.HilbertProves ((χ.alls Ξ).substBound σ ⟹
      (χ.substBound (liftSubstAppend Ξ σ)).substBound
        (BVar.appendEnv ts (fun ⦃_⦄ v ↦ .var (.inr v)))) := by
    rw [substBound_alls]; exact alls_inst_imp Ξ _ ts
  rw [MSBoundedFormula.substBound_substBound] at h1
  refine cast_concl h1 (congrArg χ.substBound (funext fun _ ↦ funext fun z ↦ ?_))
  rcases bvar_append_cases z with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · dsimp only [liftSubstAppend]; rw [BVar.appendEnv_inlAppend]
    simp only [term_subst_var_eq, Sum.elim_inr, BVar.appendEnv_inlAppend]
  · dsimp only [liftSubstAppend]; rw [BVar.appendEnv_inrAppend, term_relabel_subst]
    have hid2 : (fun ⦃r⦄ (a : Empty ⊕ BVar Δ r) ↦
        Sum.elim (fun a ↦ MSTerm.var (.inl a))
          (fun w ↦ BVar.appendEnv ts (fun ⦃_⦄ v ↦ .var (.inr v)) w)
          (Sum.map id (BVar.inrAppend Ξ) a)) = fun ⦃_⦄ a ↦ .var a := by
      funext r a; cases a with
      | inl e => exact e.elim
      | inr w => simp only [Sum.map_inr, Sum.elim_inr, BVar.appendEnv_inrAppend]
    exact (congrArg (MSTerm.subst · (σ v)) hid2 |>.trans (term_subst_var _)).trans
      (BVar.appendEnv_inrAppend ts σ v).symm

/-- Eliminating a universal quantifier into its own head bound variable via weakening. -/
theorem all_weakenHead_self_imp {Γ : List S} {s₀ : S}
    (θ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ)) :
    T.HilbertProves ((θ.all s₀).weakenHead s₀ ⟹ θ) := by
  let τ : ∀ ⦃s⦄, BVar (s₀ :: Γ) s → L.MSTerm (fun r ↦ Empty ⊕ BVar (s₀ :: s₀ :: Γ) r) s :=
    BVar.cons (.var (.inr .zero)) fun ⦃_⦄ v ↦
      (.var (.inr v.succ) : L.MSTerm _ _).relabel (fun ⦃_⦄ ↦ Sum.map id BVar.succ)
  have h1 : (θ.all s₀).weakenHead s₀ = (θ.substBound τ).all s₀ := by
    rw [MSBoundedFormula.weakenHead_eq_substBound, MSBoundedFormula.substBound_all]
  have hax : T.HilbertProves ((θ.all s₀).weakenHead s₀ ⟹
      (θ.substBound τ).substHead (.var (.inr .zero))) := by
    rw [h1]; exact .logicAx (.allInst (θ.substBound τ) (.var (.inr .zero)))
  rw [MSBoundedFormula.substHead_def, MSBoundedFormula.substBound_substBound] at hax
  refine cast_concl hax ?_; conv_rhs => rw [← MSBoundedFormula.substBound_id θ]
  exact congrArg θ.substBound (funext fun _ ↦ funext fun u ↦ by cases u <;> simp [τ])

/-- Weakened existential introduction `θ ⟹ (θ.ex s₀).weakenHead s₀`. -/
theorem imp_ex_weakenHead {Γ : List S} {s₀ : S}
    (θ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ)) :
    T.HilbertProves (θ ⟹ (θ.ex s₀).weakenHead s₀) :=
  (imp_swap_thm (MSTheory.HilbertProves.id (T := T) (∼θ))).imp_trans
    (all_weakenHead_self_imp (T := T) (∼θ)).contrapose

/-- Contextual existential elimination under hypothesis `ctx`. -/
theorem ctx_ex_elim {Γ : List S} {s₀ : S} {ctx ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    {φ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ)}
    (hex : T.HilbertProves (ctx ⟹ φ.ex s₀))
    (hbody : T.HilbertProves ((ctx.weakenHead s₀ ⊓ φ) ⟹ ψ.weakenHead s₀)) :
    T.HilbertProves (ctx ⟹ ψ) := by
  refine ctx_by_contra (curry ?_)
  have hall : T.HilbertProves ((ctx ⊓ ∼ψ) ⟹ (∼φ).all s₀) := by
    refine ctx_all_intro ?_; simp only [weakenHead_inf, weakenHead_not]; refine curry ?_
    exact ctx_mp ((and_fst _ _).imp_trans (and_snd _ _))
      ((ctx_and_intro ((and_fst _ _).imp_trans (and_fst _ _)) (and_snd _ _)).imp_trans hbody)
  exact ctx_mp ((and_fst ctx (∼ψ)).imp_trans hex) hall

/-- Contextual equality reflexivity under `ctx`. -/
theorem ctx_eq_refl {Γ : List S} {ctx : L.MSBoundedFormula (fun _ ↦ Empty) Γ} {s : S}
    (t : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s) : T.HilbertProves (ctx ⟹ t =' t) :=
  ctx_const (.logicAx (.eqRefl t))

/-- Contextual equality symmetry under `ctx`. -/
theorem ctx_eq_symm {Γ : List S} {ctx : L.MSBoundedFormula (fun _ ↦ Empty) Γ} {s : S}
    {t₁ t₂ : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s}
    (h : T.HilbertProves (ctx ⟹ t₁ =' t₂)) : T.HilbertProves (ctx ⟹ t₂ =' t₁) :=
  h.imp_trans (.logicAx (.eqSymm t₁ t₂))

/-- Contextual equality transitivity under `ctx`. -/
theorem ctx_eq_trans {Γ : List S} {ctx : L.MSBoundedFormula (fun _ ↦ Empty) Γ} {s : S}
    {t₁ t₂ t₃ : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s}
    (h₁ : T.HilbertProves (ctx ⟹ t₁ =' t₂)) (h₂ : T.HilbertProves (ctx ⟹ t₂ =' t₃)) :
    T.HilbertProves (ctx ⟹ t₁ =' t₃) :=
  ctx_mp (h₁.imp_trans (.logicAx (.eqTrans t₁ t₂ t₃))) h₂

private lemma ctx_mp_impOfFin {Γ : List S} {ctx : L.MSBoundedFormula (fun _ ↦ Empty) Γ} :
    ∀ {k : ℕ} {φs : Fin k → L.MSBoundedFormula (fun _ ↦ Empty) Γ}
      {ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ},
      T.HilbertProves (ctx ⟹ MSBoundedFormula.impOfFin φs ψ) →
      (∀ i, T.HilbertProves (ctx ⟹ φs i)) → T.HilbertProves (ctx ⟹ ψ)
  | 0, _, _, h, _ => h
  | _ + 1, _, _, h, hs => ctx_mp_impOfFin (ctx_mp h (hs 0)) (fun i ↦ hs i.succ)

private lemma term_subst_congr {Γ Δ : List S} {ctx : L.MSBoundedFormula (fun _ ↦ Empty) Δ}
    {σ₁ σ₂ : ∀ ⦃r⦄, BVar Γ r → L.MSTerm (fun q ↦ Empty ⊕ BVar Δ q) r}
    (hσ : ∀ ⦃r⦄ (v : BVar Γ r), T.HilbertProves (ctx ⟹ σ₁ v =' σ₂ v)) :
    ∀ {s : S} (t : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s),
      T.HilbertProves (ctx ⟹ t.subst (liftBSubst σ₁) =' t.subst (liftBSubst σ₂))
  | _, .var (.inl e) => e.elim
  | _, .var (.inr v) => by simpa only [term_subst_var_eq, liftBSubst_inr] using hσ v
  | _, .func f ts =>
    ctx_mp_impOfFin (ctx_const (.logicAx (.eqFunc f
      (fun i ↦ (ts i).subst (liftBSubst σ₁)) (fun i ↦ (ts i).subst (liftBSubst σ₂)))))
      (fun i ↦ term_subst_congr hσ (ts i))

/-- Congruence of `substBound` under provably equal bound-variable substitutions. -/
theorem substBound_congr_imp {Γ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    ∀ {Δ : List S} {ctx : L.MSBoundedFormula (fun _ ↦ Empty) Δ}
      {σ₁ σ₂ : ∀ ⦃r⦄, BVar Γ r → L.MSTerm (fun q ↦ Empty ⊕ BVar Δ q) r},
      (∀ ⦃r⦄ (v : BVar Γ r), T.HilbertProves (ctx ⟹ σ₁ v =' σ₂ v)) →
      T.HilbertProves (ctx ⟹ φ.substBound σ₁ ⟹ φ.substBound σ₂) := by
  induction φ with
  | falsum => intro _ _ _ _ _; exact ctx_const (.id ⊥)
  | equal t₁ t₂ =>
    intro _ _ _ _ hσ
    exact curry (ctx_eq_trans (ctx_eq_symm ((and_fst _ _).imp_trans (term_subst_congr hσ t₁)))
      (ctx_eq_trans (and_snd _ _) ((and_fst _ _).imp_trans (term_subst_congr hσ t₂))))
  | rel R ts =>
    intro _ _ σ₁ σ₂ hσ
    exact ctx_mp_impOfFin (ctx_const (.logicAx (.eqRel R
      (fun i ↦ (ts i).subst (liftBSubst σ₁)) (fun i ↦ (ts i).subst (liftBSubst σ₂)))))
      (fun i ↦ term_subst_congr hσ (ts i))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro _ _ _ _ hσ
    have h₁ := ih₁ fun ⦃_⦄ v ↦ ctx_eq_symm (hσ v); have h₂ := ih₂ hσ; refine curry (curry ?_)
    exact ctx_mp ((and_fst _ _).imp_trans ((and_fst _ _).imp_trans h₂))
      (ctx_mp ((and_fst _ _).imp_trans (and_snd _ _))
        (ctx_mp ((and_fst _ _).imp_trans ((and_fst _ _).imp_trans h₁)) (and_snd _ _)))
  | @all _ s₀ _ ih =>
    intro _ _ _ _ hσ; rw [MSBoundedFormula.substBound_all, MSBoundedFormula.substBound_all]
    refine (ctx_all_intro (ih fun ⦃_⦄ u ↦ ?_)).imp_trans (.logicAx (.allDist _ _))
    cases u with
    | zero => simpa using ctx_eq_refl (.var (.inr .zero))
    | succ v => simpa only [BVar.cons_succ, ← term_relabel_eq_subst] using .weaken s₀ (hσ v)

end GeneralSorted

/-! ### 3. List-Signature Congruence and Axiom Instantiation Helpers -/

section ListHelpers

variable {L : MSLanguage.{u, v, 0} ListSort} {T : L.MSTheory}

namespace HilbertCtx

@[scoped simp] lemma subst_nilTerm (ϕ : listBaseLang →ᴸ L) {β γ : ListSort → Type*}
    (f : ∀ ⦃s⦄, β s → L.MSTerm γ s) : (nilTerm ϕ).subst f = nilTerm ϕ :=
  congrArg (MSTerm.func _) (funext fun i ↦ i.elim0)

@[scoped simp] lemma subst_consTerm (ϕ : listBaseLang →ᴸ L) {β γ : ListSort → Type*}
    (f : ∀ ⦃s⦄, β s → L.MSTerm γ s) (x : L.MSTerm β .elem) (t : L.MSTerm β .list) :
    (consTerm ϕ x t).subst f = consTerm ϕ (x.subst f) (t.subst f) :=
  congrArg (MSTerm.func _) (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

@[scoped simp] lemma subst_consMultTerm (ϕ : listBaseLang →ᴸ L) {β γ : ListSort → Type*}
    (f : ∀ ⦃s⦄, β s → L.MSTerm γ s) :
    ∀ {k : ℕ} (xs : Fin k → L.MSTerm β .elem) (t : L.MSTerm β .list),
      (consMultTerm ϕ xs t).subst f = consMultTerm ϕ (fun i ↦ (xs i).subst f) (t.subst f)
  | 0, _, _ => rfl
  | _ + 1, xs, t => by
    rw [consMultTerm_succ, subst_consMultTerm ϕ f, subst_consTerm, consMultTerm_succ]; rfl

@[scoped simp] lemma subst_appendTerm {β γ : ListSort → Type*}
    (f : ∀ ⦃s⦄, β s → listAppendLang.MSTerm γ s) (t₁ t₂ : listAppendLang.MSTerm β .list) :
    (appendTerm t₁ t₂).subst f = appendTerm (t₁.subst f) (t₂.subst f) :=
  congrArg (MSTerm.func _) (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

end HilbertCtx

open HilbertCtx

/-- Congruence of `consTerm` under `ctx` in the Hilbert calculus. -/
theorem ctx_consTerm_congr (ϕ : listBaseLang →ᴸ L) {Γ : List ListSort}
    {ctx : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    {x₁ x₂ : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .elem}
    {t₁ t₂ : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list}
    (hx : T.HilbertProves (ctx ⟹ x₁ =' x₂)) (ht : T.HilbertProves (ctx ⟹ t₁ =' t₂)) :
    T.HilbertProves (ctx ⟹ consTerm ϕ x₁ t₁ =' consTerm ϕ x₂ t₂) := by
  let g₁ : ∀ i : Fin 2, L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) (![.elem, .list] i) :=
    fun | ⟨0, _⟩ => x₁ | ⟨1, _⟩ => t₁
  let g₂ : ∀ i : Fin 2, L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) (![.elem, .list] i) :=
    fun | ⟨0, _⟩ => x₂ | ⟨1, _⟩ => t₂
  exact ctx_mp_impOfFin (φs := fun i : Fin 2 ↦ g₁ i =' g₂ i) (ctx_const (.logicAx (.eqFunc
    (ϕ.onFunction (ListBaseFunc.cons : listBaseLang.Functions 2 ![.elem, .list] .list)) g₁ g₂)))
    (fun | ⟨0, _⟩ => hx | ⟨1, _⟩ => ht)

/-- Congruence of `appendTerm` under `ctx` in the Hilbert calculus. -/
theorem ctx_appendTerm_congr {T₁ : listAppendLang.MSTheory} {Γ : List ListSort}
    {ctx : listAppendLang.MSBoundedFormula (fun _ ↦ Empty) Γ}
    {t₁ t₂ u₁ u₂ : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list}
    (h₁ : T₁.HilbertProves (ctx ⟹ t₁ =' t₂)) (h₂ : T₁.HilbertProves (ctx ⟹ u₁ =' u₂)) :
    T₁.HilbertProves (ctx ⟹ appendTerm t₁ u₁ =' appendTerm t₂ u₂) := by
  let g₁ : ∀ i : Fin 2, listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) (![.list, .list] i) :=
    fun | ⟨0, _⟩ => t₁ | ⟨1, _⟩ => u₁
  let g₂ : ∀ i : Fin 2, listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) (![.list, .list] i) :=
    fun | ⟨0, _⟩ => t₂ | ⟨1, _⟩ => u₂
  exact cast_concl (ctx_mp_impOfFin (φs := fun i : Fin 2 ↦ g₁ i =' g₂ i) (ctx_const (.logicAx
    (.eqFunc (ListAppendFunc.append : listAppendLang.Functions 2 ![.list, .list] .list) g₁ g₂)))
    (fun | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₂)) rfl

/-- Simultaneous bound-variable substitution preserves quantifier-freeness. -/
theorem isQF_substBound {Γ Δ : List ListSort}
    {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (hφ : φ.IsQF)
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) : (φ.substBound σ).IsQF := by
  have hb : ∀ {Ξ : List ListSort} (θ : L.MSBoundedFormula (fun _ ↦ Empty) Ξ)
      (τ : ∀ ⦃s⦄, BVar Ξ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s),
      (θ.substBound τ).isQFBool = θ.isQFBool := by
    intro _ θ; induction θ with
    | falsum | equal _ _ | rel _ _ | all _ _ => intro _; rfl
    | imp _ _ ih₁ ih₂ => intro _; simp [ih₁, ih₂]
  rw [MSBoundedFormula.isQF_iff, hb]; exact MSBoundedFormula.isQF_iff.mp hφ

/-- Derives `nil ≠ cons(x, t)` in arbitrary bound context from `listBaseAx1`. -/
theorem hilbertProves_nil_ne_cons (ϕ : listBaseLang →ᴸ L)
    (hax : ϕ.onSentence listBaseAx1 ∈ T) {Γ : List ListSort}
    (x : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .elem)
    (t : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list) :
    T.HilbertProves (∼(nilTerm ϕ =' consTerm ϕ x t)) := by
  have h1 := (MSTheory.HilbertProves.all_self (.all_self (.ax (T := ({listBaseAx1} :
      listBaseLang.MSTheory)) (Set.mem_singleton _))) |>.onLHom ϕ).mono (by
    rintro _ ⟨_, hmem, rfl⟩; rw [Set.mem_singleton_iff.mp hmem]; exact hax)
  change T.HilbertProves (∼(ϕ.onTerm _ =' ϕ.onTerm _)) at h1
  rw [onTerm_nilTerm, onTerm_consTerm, LHom.comp_id] at h1
  change T.HilbertProves (∼(nilTerm ϕ ='
    consTerm ϕ (.var (.inr .zero)) (.var (.inr (.succ .zero))))) at h1
  simpa only [MSBoundedFormula.substBound_not, substBound_bdEqual, subst_nilTerm, subst_consTerm,
    term_subst_var_eq, liftBSubst_inr, BVar.cons_zero, BVar.cons_succ] using
    hilbertProves_substBound
      (BVar.cons (M := L.MSTerm _) x (BVar.cons (M := L.MSTerm _) t BVar.elimNil)) h1

/-- Derives `cons(x₁, t₁) = cons(x₂, t₂) ⟹ x₁ = x₂ ⊓ t₁ = t₂` from `listBaseAx2`. -/
theorem hilbertProves_cons_inj (ϕ : listBaseLang →ᴸ L)
    (hax : ϕ.onSentence listBaseAx2 ∈ T) {Γ : List ListSort}
    (x₁ : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .elem)
    (t₁ : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list)
    (x₂ : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .elem)
    (t₂ : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list) :
    T.HilbertProves (consTerm ϕ x₁ t₁ =' consTerm ϕ x₂ t₂ ⟹ (x₁ =' x₂ ⊓ t₁ =' t₂)) := by
  have h1 := (MSTheory.HilbertProves.all_self (.all_self (.all_self (.all_self
      (.ax (T := ({listBaseAx2} : listBaseLang.MSTheory)) (Set.mem_singleton _)))))
    |>.onLHom ϕ).mono (by rintro _ ⟨_, hmem, rfl⟩; rw [Set.mem_singleton_iff.mp hmem]; exact hax)
  change T.HilbertProves ((ϕ.onTerm _ =' ϕ.onTerm _) ⟹
    ((ϕ.onTerm _ =' ϕ.onTerm _) ⊓ (ϕ.onTerm _ =' ϕ.onTerm _))) at h1
  rw [onTerm_consTerm, onTerm_consTerm, LHom.comp_id] at h1
  change T.HilbertProves ((consTerm ϕ (.var (.inr .zero)) (.var (.inr (.succ .zero))) ='
      consTerm ϕ (.var (.inr (.succ (.succ .zero))))
        (.var (.inr (.succ (.succ (.succ .zero)))))) ⟹
    (((.var (.inr .zero) : L.MSTerm _ .elem) =' .var (.inr (.succ (.succ .zero)))) ⊓
     ((.var (.inr (.succ .zero)) : L.MSTerm _ .list) ='
       .var (.inr (.succ (.succ (.succ .zero))))))) at h1
  simpa only [MSBoundedFormula.substBound_imp, substBound_inf, substBound_bdEqual, subst_consTerm,
    term_subst_var_eq, liftBSubst_inr, BVar.cons_zero, BVar.cons_succ] using
    hilbertProves_substBound (BVar.cons (M := L.MSTerm _) x₁ (BVar.cons (M := L.MSTerm _) t₁
      (BVar.cons (M := L.MSTerm _) x₂ (BVar.cons (M := L.MSTerm _) t₂ BVar.elimNil)))) h1

/-- Instantiates `(L1.1)` (`nil ⌢ t = t`) in arbitrary bound context. -/
theorem hilbertProves_append_nil_left {T₁ : listAppendLang.MSTheory}
    (hax : listAppendAx1 ∈ T₁) {Γ : List ListSort}
    (t : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list) :
    T₁.HilbertProves (appendTerm (nilTerm lhomBaseAppend) t =' t) := by
  have h0 : T₁.HilbertProves (appendTerm (nilTerm lhomBaseAppend) (.var (.inr .zero)) ='
      .var (.inr .zero)) := .all_self (.ax hax)
  simpa only [substBound_bdEqual, subst_appendTerm, subst_nilTerm, term_subst_var_eq,
    liftBSubst_inr, BVar.cons_zero] using
    hilbertProves_substBound (BVar.cons (M := listAppendLang.MSTerm _) t BVar.elimNil) h0

/-- Instantiates `(L1.2)` (`cons(x, t₁) ⌢ t₂ = cons(x, t₁ ⌢ t₂)`) in arbitrary bound context. -/
theorem hilbertProves_append_cons_left {T₁ : listAppendLang.MSTheory}
    (hax : listAppendAx2 ∈ T₁) {Γ : List ListSort}
    (x : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .elem)
    (t₁ t₂ : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list) :
    T₁.HilbertProves (appendTerm (consTerm lhomBaseAppend x t₁) t₂ ='
      consTerm lhomBaseAppend x (appendTerm t₁ t₂)) := by
  have h0 : T₁.HilbertProves (appendTerm
      (consTerm lhomBaseAppend (.var (.inr .zero)) (.var (.inr (.succ .zero))))
      (.var (.inr (.succ (.succ .zero)))) ='
      consTerm lhomBaseAppend (.var (.inr .zero))
        (appendTerm (.var (.inr (.succ .zero))) (.var (.inr (.succ (.succ .zero)))))) :=
    .all_self (.all_self (.all_self (.ax hax)))
  simpa only [substBound_bdEqual, subst_appendTerm, subst_consTerm, term_subst_var_eq,
    liftBSubst_inr, BVar.cons_zero, BVar.cons_succ] using
    hilbertProves_substBound (BVar.cons (M := listAppendLang.MSTerm _) x
      (BVar.cons (M := listAppendLang.MSTerm _) t₁
        (BVar.cons (M := listAppendLang.MSTerm _) t₂ BVar.elimNil))) h0

/-- Instantiates the case-analysis sentence `caseAnalysisSentence ϕ` at an arbitrary list term `t`.
-/
theorem hilbertProves_caseAnalysis_inst (ϕ : listBaseLang →ᴸ L)
    (hca : T.HilbertProves (caseAnalysisSentence ϕ)) {Γ : List ListSort}
    (t : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list) :
    T.HilbertProves (t =' nilTerm ϕ ⊔
      (((t.relabel (fun ⦃_⦄ ↦ Sum.map id fun v ↦ v.succ.succ) ='
        consTerm ϕ (.var (.inr .zero)) (.var (.inr (.succ .zero)))).ex .elem).ex .list)) := by
  have h0 : T.HilbertProves (((.var (.inr .zero) : L.MSTerm _ .list) =' nilTerm ϕ) ⊔
      ((((.var (.inr (.succ (.succ .zero))) : L.MSTerm _ .list) ='
        consTerm ϕ (.var (.inr .zero)) (.var (.inr (.succ .zero)))).ex .elem).ex .list)) :=
    .all_self hca
  have h1 := hilbertProves_substBound (BVar.cons (M := L.MSTerm _) t BVar.elimNil) h0
  rw [substBound_sup, substBound_ex, substBound_ex, substBound_bdEqual, substBound_bdEqual] at h1
  refine cast_proves h1 ?_
  simp only [subst_nilTerm, subst_consTerm, term_subst_var_eq, liftBSubst_inr, BVar.cons_zero,
    BVar.cons_succ, term_relabel_relabel, term_relabel_var_eq, Sum.map_inr]
  have hmap : (fun ⦃r⦄ (a : Empty ⊕ BVar Γ r) ↦
      Sum.map id (BVar.succ (s' := ListSort.elem))
        (Sum.map id (BVar.succ (s' := ListSort.list)) a)) =
      fun ⦃_⦄ ↦ Sum.map id fun v ↦ v.succ.succ := by funext r a; cases a <;> rfl
  rw [hmap]

/-- Reindexes the element-term tuple in `consMultTerm` along a natural-number equality. -/
theorem consMultTerm_cast (ϕ : listBaseLang →ᴸ L) {β : ListSort → Type*} {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) (xs : Fin k₁ → L.MSTerm β .elem) (t : L.MSTerm β .list) :
    consMultTerm ϕ xs t = consMultTerm ϕ (fun i ↦ xs (Fin.cast hk.symm i)) t := by subst hk; rfl

end ListHelpers

end Papers.arxiv_2305_08682
