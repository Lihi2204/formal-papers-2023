module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Reimplementing Mizar in
   Rust", arXiv:2304.08391v1, https://arxiv.org/abs/2304.08391. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08391.PolyAndSchematizerBugs
public import Papers.arxiv_2304_08391.Syntax

/-!
# Full Core-Syntax Schematizer and Exhibit 2 Soundness Analysis

This module extends Section 5.2 of Mario Carneiro, *Reimplementing Mizar in Rust*
(`arXiv:2304.08391v1`, `main.tex:353, 484-501`) from the quantifier-free `SchemeFormula`
fragment in `Papers/arxiv_2304_08391/PolyAndSchematizerBugs.lean` to the **full core `Syntax`
grammar** (`Formula`, `Term`, `MizarType`, `Attr`, including `forall_`, `flexConj`, `fraenkel`,
private predicates `privPred`, private functors `privFunctor`, and nullary scheme functors `F()`):

- `PredTarget`, `FormulaAssign`, `BuggyFormulaAssign`: assignments mapping nullary scheme
  functors `F()` to closed terms and scheme predicates `P` to polarity-tagged regular or
  closed-body private predicates.
- `buggyMatchFormula` and `exhibit2_buggyFormulaSchematizer_unsound`: polarity-ignoring core
  matching derives `False` from `Foo{P[set,set]} : P[1,1] implies P[1,1]`.
- `soundMatchFormula`, `exhibit2_soundFormulaSchematizer_sound`,
  `exhibit2_soundFormulaSchematizer_rejects`, `exhibit2_quantifiedScheme_nonvacuity`:
  polarity-preserving core matching is sound for all `Formula`s in every `CoreModel`, rejects
  Exhibit 2, and unifies quantified scheme formulas with nullary scheme functors.
-/

public section

namespace Papers.arxiv_2304_08391

universe u

/-- Target of a scheme predicate instantiation (`main.tex:353`, `main.tex:500`):
either a regular predicate `R` or a private predicate `S` with its closed expanded body. -/
public inductive PredTarget : Type
  | regular (rid : ℕ) : PredTarget
  | priv (pid : ℕ) (body : Formula) : PredTarget

/-- Scheme instantiation assignment on core syntax, mapping nullary scheme functors `F()` to
closed terms (`main.tex:353`) and scheme predicates `P` to polarity-tagged targets
`(pol, target)` (`main.tex:500`). -/
public structure FormulaAssign : Type where
  /-- Instantiation map from nullary scheme functor IDs to closed target terms. -/
  funAssign : ℕ → Option Term
  /-- Instantiation map from scheme predicate IDs to signed predicate targets. -/
  predAssign : ℕ → Option (Bool × PredTarget)

/-- Empty `FormulaAssign`. -/
@[expose]
public def emptyFormulaAssign : FormulaAssign := ⟨fun _ ↦ none, fun _ ↦ none⟩

/-- Buggy core-syntax scheme assignment ignoring polarity (`main.tex:500`). -/
public structure BuggyFormulaAssign : Type where
  /-- Instantiation map from nullary scheme functor IDs to target terms. -/
  funAssign : ℕ → Option Term
  /-- Instantiation map from scheme predicate IDs to unsigned predicate targets. -/
  predAssign : ℕ → Option PredTarget

/-- Empty `BuggyFormulaAssign`. -/
@[expose]
public def emptyBuggyFormulaAssign : BuggyFormulaAssign := ⟨fun _ ↦ none, fun _ ↦ none⟩

mutual
  /-- Check that a core `Term` is closed (no bound variables, no scheme symbols, no opaque
  `choice`). -/
  @[expose] public def isClosedTargetTerm : Term → Bool
    | .var .bound _ | .functor .scheme _ _ | .choice _ => false
    | .var _ _ | .numeral _ => true
    | .functor _ _ args => isClosedTargetTerms args
    | .privFunctor _ args body => isClosedTargetTerms args && isClosedTargetTerm body
    | .fraenkel body binders guard =>
      isClosedTargetTerm body && isClosedTargetTypes binders && isClosedTargetFormula guard
  termination_by t => sizeOf t
  /-- List version of `isClosedTargetTerm`. -/
  @[expose] public def isClosedTargetTerms : List Term → Bool
    | [] => true | t :: ts => isClosedTargetTerm t && isClosedTargetTerms ts
  termination_by ts => sizeOf ts
  /-- Attribute version of `isClosedTargetTerm`. -/
  @[expose] public def isClosedTargetAttr : Attr → Bool
    | .mk _ _ args => isClosedTargetTerms args
  termination_by χ => sizeOf χ
  /-- Attribute-list version of `isClosedTargetTerm`. -/
  @[expose] public def isClosedTargetAttrs : List Attr → Bool
    | [] => true | χ :: χs => isClosedTargetAttr χ && isClosedTargetAttrs χs
  termination_by χs => sizeOf χs
  /-- Type version of `isClosedTargetTerm`. -/
  @[expose] public def isClosedTargetType : MizarType → Bool
    | .mk attrs _ _ args => isClosedTargetAttrs attrs && isClosedTargetTerms args
  termination_by τ => sizeOf τ
  /-- Type-list version of `isClosedTargetTerm`. -/
  @[expose] public def isClosedTargetTypes : List MizarType → Bool
    | [] => true | τ :: τs => isClosedTargetType τ && isClosedTargetTypes τs
  termination_by τs => sizeOf τs
  /-- Check that a core `Formula` has no bound de Bruijn variables and no scheme symbols. -/
  @[expose] public def isClosedTargetFormula : Formula → Bool
    | .top => true
    | .neg φ => isClosedTargetFormula φ
    | .conj cs => isClosedTargetFormulas cs
    | .flexConj l u φ => isClosedTargetTerm l && isClosedTargetTerm u && isClosedTargetFormula φ
    | .forall_ τ φ => isClosedTargetType τ && isClosedTargetFormula φ
    | .pred .scheme _ _ => false
    | .pred .regular _ args => isClosedTargetTerms args
    | .privPred _ args body => isClosedTargetTerms args && isClosedTargetFormula body
    | .isAttr t χ => isClosedTargetTerm t && isClosedTargetAttr χ
    | .qual t τ => isClosedTargetTerm t && isClosedTargetType τ
  termination_by φ => sizeOf φ
  /-- Formula-list version of `isClosedTargetFormula`. -/
  @[expose] public def isClosedTargetFormulas : List Formula → Bool
    | [] => true | φ :: φs => isClosedTargetFormula φ && isClosedTargetFormulas φs
  termination_by φs => sizeOf φs
end

/-- Extract a signed regular or closed-body private predicate `(pol, target, args)` from a core
`Formula` (`main.tex:353`, `main.tex:500`). -/
@[expose] public def asSignedPredTarget : Formula → Option (Bool × PredTarget × List Term)
  | .pred .regular rid args => some (true, .regular rid, args)
  | .neg (.pred .regular rid args) => some (false, .regular rid, args)
  | .privPred pid args body =>
    if isClosedTargetFormula body then some (true, .priv pid body, args) else none
  | .neg (.privPred pid args body) =>
    if isClosedTargetFormula body then some (false, .priv pid body, args) else none
  | _ => none

private noncomputable def bindFunTerm (a : FormulaAssign) (fid : ℕ) (t : Term) :
    Option FormulaAssign := by
  classical
  exact if isClosedTargetTerm t then
    match a.funAssign fid with
    | none => some { a with funAssign := fun j ↦ if j = fid then some t else a.funAssign j }
    | some t' => if t' = t then some a else none
  else none

private noncomputable def bindPredTarget (trackPol : Bool) (a : FormulaAssign) (pid : ℕ)
    (pol : Bool) (tgt : PredTarget) : Option FormulaAssign := by
  classical
  let pol' := if trackPol then pol else true
  exact match a.predAssign pid with
    | none =>
      some { a with predAssign := fun j ↦ if j = pid then some (pol', tgt) else a.predAssign j }
    | some (prevPol, prevTgt) => if prevPol = pol' ∧ prevTgt = tgt then some a else none

mutual
  private noncomputable def unifyTermCore (trackPol : Bool) (a : FormulaAssign) :
      Term → Term → Option FormulaAssign
    | .var sk si, .var tk ti => if sk = tk ∧ si = ti then some a else none
    | .numeral sn, .numeral tn => if sn = tn then some a else none
    | .functor .scheme fid [], t => bindFunTerm a fid t
    | .functor .scheme _ (_ :: _), _ => none
    | .functor sk sid sArgs, .functor tk tid tArgs =>
      if sk = tk ∧ sid = tid then unifyTermsCore trackPol a sArgs tArgs else none
    | .privFunctor sid sArgs sBody, .privFunctor tid tArgs tBody =>
      if sid = tid then match unifyTermsCore trackPol a sArgs tArgs with
        | some a₁ => unifyTermCore trackPol a₁ sBody tBody | none => none
      else none
    | .fraenkel sBody sBinders sGuard, .fraenkel tBody tBinders tGuard =>
      match unifyTypesCore trackPol a sBinders tBinders with
      | some a₁ => match unifyTermCore trackPol a₁ sBody tBody with
        | some a₂ => matchFormulaCore trackPol a₂ sGuard tGuard | none => none
      | none => none
    | _, _ => none
  termination_by s _ => sizeOf s
  private noncomputable def unifyTermsCore (trackPol : Bool) (a : FormulaAssign) :
      List Term → List Term → Option FormulaAssign
    | [], [] => some a
    | s :: ss, t :: ts => match unifyTermCore trackPol a s t with
      | some a₁ => unifyTermsCore trackPol a₁ ss ts | none => none
    | _, _ => none
  termination_by ss _ => sizeOf ss
  private noncomputable def unifyAttrCore (trackPol : Bool) (a : FormulaAssign) :
      Attr → Attr → Option FormulaAssign
    | .mk sp sid sArgs, .mk tp tid tArgs =>
      if sp = tp ∧ sid = tid then unifyTermsCore trackPol a sArgs tArgs else none
  termination_by s _ => sizeOf s
  private noncomputable def unifyAttrsCore (trackPol : Bool) (a : FormulaAssign) :
      List Attr → List Attr → Option FormulaAssign
    | [], [] => some a
    | s :: ss, t :: ts => match unifyAttrCore trackPol a s t with
      | some a₁ => unifyAttrsCore trackPol a₁ ss ts | none => none
    | _, _ => none
  termination_by ss _ => sizeOf ss
  private noncomputable def unifyTypeCore (trackPol : Bool) (a : FormulaAssign) :
      MizarType → MizarType → Option FormulaAssign
    | .mk sAttrs sk sid sArgs, .mk tAttrs tk tid tArgs =>
      if sk = tk ∧ sid = tid then match unifyAttrsCore trackPol a sAttrs tAttrs with
        | some a₁ => unifyTermsCore trackPol a₁ sArgs tArgs | none => none
      else none
  termination_by s _ => sizeOf s
  private noncomputable def unifyTypesCore (trackPol : Bool) (a : FormulaAssign) :
      List MizarType → List MizarType → Option FormulaAssign
    | [], [] => some a
    | s :: ss, t :: ts => match unifyTypeCore trackPol a s t with
      | some a₁ => unifyTypesCore trackPol a₁ ss ts | none => none
    | _, _ => none
  termination_by ss _ => sizeOf ss
  private noncomputable def matchFormulaCore (trackPol : Bool) (a : FormulaAssign) :
      Formula → Formula → Option FormulaAssign
    | .top, .top => some a
    | .pred .scheme pid sArgs, tφ => match asSignedPredTarget tφ with
      | some (tpos, tgt, tArgs) => match unifyTermsCore trackPol a sArgs tArgs with
        | some a₁ => bindPredTarget trackPol a₁ pid tpos tgt | none => none
      | none => none
    | .neg (.pred .scheme pid sArgs), tφ => match asSignedPredTarget tφ with
      | some (tpos, tgt, tArgs) => match unifyTermsCore trackPol a sArgs tArgs with
        | some a₁ => bindPredTarget trackPol a₁ pid (!tpos) tgt | none => none
      | none => none
    | .neg sBody, .neg tBody => matchFormulaCore trackPol a sBody tBody
    | .conj sCs, .conj tCs => matchFormulasCore trackPol a sCs tCs
    | .flexConj sl su sBody, .flexConj tl tu tBody => match unifyTermCore trackPol a sl tl with
      | some a₁ => match unifyTermCore trackPol a₁ su tu with
        | some a₂ => matchFormulaCore trackPol a₂ sBody tBody | none => none
      | none => none
    | .forall_ sDom sBody, .forall_ tDom tBody => match unifyTypeCore trackPol a sDom tDom with
      | some a₁ => matchFormulaCore trackPol a₁ sBody tBody | none => none
    | .pred .regular sid sArgs, .pred .regular tid tArgs =>
      if sid = tid then unifyTermsCore trackPol a sArgs tArgs else none
    | .privPred sid sArgs sBody, .privPred tid tArgs tBody =>
      if sid = tid then match unifyTermsCore trackPol a sArgs tArgs with
        | some a₁ => matchFormulaCore trackPol a₁ sBody tBody | none => none
      else none
    | .isAttr st sAttr, .isAttr tt tAttr => match unifyTermCore trackPol a st tt with
      | some a₁ => unifyAttrCore trackPol a₁ sAttr tAttr | none => none
    | .qual st sTy, .qual tt tTy => match unifyTermCore trackPol a st tt with
      | some a₁ => unifyTypeCore trackPol a₁ sTy tTy | none => none
    | _, _ => none
  termination_by s _ => sizeOf s
  private noncomputable def matchFormulasCore (trackPol : Bool) (a : FormulaAssign) :
      List Formula → List Formula → Option FormulaAssign
    | [], [] => some a
    | s :: ss, t :: ts => match matchFormulaCore trackPol a s t with
      | some a₁ => matchFormulasCore trackPol a₁ ss ts | none => none
    | _, _ => none
  termination_by ss _ => sizeOf ss
end

/-- Buggy core-`Formula` schematizer (`main.tex:353`, `main.tex:500`): unifies nullary scheme
functors with closed terms and handles all core `Formula` constructors, but **ignores polarity
`±` when assigning scheme predicates**. -/
public noncomputable def buggyMatchFormula (a : BuggyFormulaAssign) (s t : Formula) :
    Option BuggyFormulaAssign :=
  let a' : FormulaAssign :=
    { funAssign := a.funAssign
      predAssign := fun pid ↦ (a.predAssign pid).map (fun tgt ↦ (true, tgt)) }
  (matchFormulaCore false a' s t).map fun res ↦
    { funAssign := res.funAssign
      predAssign := fun pid ↦ (res.predAssign pid).map Prod.snd }

/-- Repaired polarity-aware core-`Formula` schematizer (`main.tex:353`, `main.tex:500`):
unifies nullary scheme functors with closed terms, handles all core `Formula` constructors, and
records `(spos == tpos)` on scheme predicate assignments. -/
public noncomputable def soundMatchFormula (a : FormulaAssign) (s t : Formula) :
    Option FormulaAssign :=
  matchFormulaCore true a s t

/-- Scheme `Foo{P[set,set]} : P[1,1] implies P[1,1]` in core `Syntax.Formula` (`main.tex:490`). -/
@[expose]
public def schemeFooFormula : Formula :=
  mkImp (.pred .scheme 0 [.numeral 1, .numeral 1])
    (.pred .scheme 0 [.numeral 1, .numeral 1])

/-- Scheme `Foo` in core `Syntax.Formula` is universally valid (`main.tex:490-491`). -/
public theorem schemeFooFormula_valid {U : Type u} (M : CoreModel U) (ρ : Env U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
    evalFormula (M.withScheme σF σP) ρ schemeFooFormula := by
  rw [schemeFooFormula, evalFormula_mkImp (M.withScheme σF σP)]; exact id

/-- The buggy core-`Formula` schematizer accepts `1 = 1 implies 1 <> 1` as an instance of `Foo`
(`main.tex:495`, `main.tex:500`). -/
public theorem buggyMatchFormula_accepts_exhibit2 :
    (buggyMatchFormula emptyBuggyFormulaAssign schemeFooFormula exhibit2Target).isSome = true := by
  rw [schemeFooFormula, exhibit2Target_eq, mkImp_pred_neg_pred]
  have hscheme : mkImp (.pred .scheme 0 [.numeral 1, .numeral 1])
      (.pred .scheme 0 [.numeral 1, .numeral 1]) =
      .neg (.conj [.pred .scheme 0 [.numeral 1, .numeral 1],
        .neg (.pred .scheme 0 [.numeral 1, .numeral 1])]) := rfl
  rw [hscheme]
  simp [buggyMatchFormula, matchFormulaCore, matchFormulasCore, asSignedPredTarget,
    unifyTermsCore, unifyTermCore, bindPredTarget, emptyBuggyFormulaAssign]

/-- **Exhibit 2 core-`Formula` soundness bug (`main.tex:484-501`)**:
assuming soundness of `buggyMatchFormula` on `zfCoreModel` derives `False`. -/
public theorem exhibit2_buggyFormulaSchematizer_unsound :
    ¬ (∀ (ψ φ : Formula),
        (∀ σF σP, evalFormula (zfCoreModel.withScheme σF σP) zfEmptyEnv ψ) →
        (buggyMatchFormula emptyBuggyFormulaAssign ψ φ).isSome = true →
        evalFormula zfCoreModel zfEmptyEnv φ) := by
  intro hbug
  have himp := hbug schemeFooFormula exhibit2Target (schemeFooFormula_valid zfCoreModel zfEmptyEnv)
    buggyMatchFormula_accepts_exhibit2
  rw [exhibit2Target_eq, evalFormula_mkImp] at himp
  have heq : evalFormula zfCoreModel zfEmptyEnv (.pred .regular 0 [.numeral 1, .numeral 1]) := by
    simp
  exact (evalFormula_neg zfCoreModel zfEmptyEnv _).mp (himp heq) heq

private def FormulaAssign.Extends (a₁ a₂ : FormulaAssign) : Prop :=
  (∀ fid t, a₁.funAssign fid = some t → a₂.funAssign fid = some t) ∧
    (∀ pid v, a₁.predAssign pid = some v → a₂.predAssign pid = some v)

private theorem formulaAssignExtends_refl (a : FormulaAssign) : a.Extends a :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

private theorem formulaAssignExtends_trans {a₁ a₂ a₃ : FormulaAssign}
    (h12 : a₁.Extends a₂) (h23 : a₂.Extends a₃) : a₁.Extends a₃ :=
  ⟨fun fid t h ↦ h23.1 fid t (h12.1 fid t h), fun pid v h ↦ h23.2 pid v (h12.2 pid v h)⟩

private def FormulaAssign.Closed (a : FormulaAssign) : Prop :=
  (∀ fid t, a.funAssign fid = some t → isClosedTargetTerm t = true) ∧
    (∀ pid pol pid' body, a.predAssign pid = some (pol, .priv pid' body) →
      isClosedTargetFormula body = true)

private theorem emptyFormulaAssign_closed : emptyFormulaAssign.Closed :=
  ⟨fun _ _ h ↦ by simp [emptyFormulaAssign] at h,
    fun _ _ _ _ h ↦ by simp [emptyFormulaAssign] at h⟩

private def SameNonBound {U : Type u} (ρ₁ ρ₂ : Env U) : Prop :=
  ρ₁.locus = ρ₂.locus ∧ ρ₁.const = ρ₂.const ∧
    ρ₁.infConst = ρ₂.infConst ∧ ρ₁.equivClass = ρ₂.equivClass

mutual
  private theorem isClosedTargetTerm_eval {U : Type u} (M : CoreModel U)
      (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
      ∀ (t : Term) (ρ₁ ρ₂ : Env U), SameNonBound ρ₁ ρ₂ → isClosedTargetTerm t = true →
        evalTerm (M.withScheme σF σP) ρ₁ t = evalTerm M ρ₂ t
    | .var k _, _, _, hnb, hcl => by
      cases k <;> simp [isClosedTargetTerm] at hcl ⊢ <;>
        simp [hnb.1, hnb.2.1, hnb.2.2.1, hnb.2.2.2]
    | .numeral _, _, _, _, _ => by simp
    | .choice _, _, _, _, hcl => by simp [isClosedTargetTerm] at hcl
    | .functor k _ args, ρ₁, ρ₂, hnb, hcl => by
      cases k
      · simp [isClosedTargetTerm] at hcl
      all_goals
        simp only [isClosedTargetTerm] at hcl; simp only [evalTerm_functor]
        rw [isClosedTargetTerms_eval M σF σP args ρ₁ ρ₂ hnb hcl]; simp
    | .privFunctor _ _ body, ρ₁, ρ₂, hnb, hcl => by
      simp only [isClosedTargetTerm, Bool.and_eq_true] at hcl; simp only [evalTerm_privFunctor]
      exact isClosedTargetTerm_eval M σF σP body ρ₁ ρ₂ hnb hcl.2
    | .fraenkel body binders guard, ρ₁, ρ₂, hnb, hcl => by
      simp only [isClosedTargetTerm, Bool.and_eq_true] at hcl
      simp only [evalTerm_fraenkel, CoreModel.withScheme_fraenkelOp]
      congr 1; funext y
      exact propext (isClosedTargetTypes_fraenkel M σF σP binders ρ₁ ρ₂ hnb hcl.1.2 body guard
        hcl.1.1 hcl.2 y)
  termination_by t => sizeOf t
  private theorem isClosedTargetTerms_eval {U : Type u} (M : CoreModel U)
      (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
      ∀ (ts : List Term) (ρ₁ ρ₂ : Env U), SameNonBound ρ₁ ρ₂ → isClosedTargetTerms ts = true →
        evalTerms (M.withScheme σF σP) ρ₁ ts = evalTerms M ρ₂ ts
    | [], _, _, _, _ => by simp
    | t :: ts, ρ₁, ρ₂, hnb, hcl => by
      simp only [isClosedTargetTerms, Bool.and_eq_true] at hcl; simp only [evalTerms_cons]
      rw [isClosedTargetTerm_eval M σF σP t ρ₁ ρ₂ hnb hcl.1,
        isClosedTargetTerms_eval M σF σP ts ρ₁ ρ₂ hnb hcl.2]
  termination_by ts => sizeOf ts
  private theorem isClosedTargetAttr_eval {U : Type u} (M : CoreModel U)
      (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
      ∀ (χ : Attr) (ρ₁ ρ₂ : Env U), SameNonBound ρ₁ ρ₂ → isClosedTargetAttr χ = true →
        ∀ x : U, evalAttr (M.withScheme σF σP) ρ₁ χ x ↔ evalAttr M ρ₂ χ x
    | .mk b _ args, ρ₁, ρ₂, hnb, hcl, _ => by
      simp only [isClosedTargetAttr] at hcl
      cases b <;> simp only [evalAttr_pos, evalAttr_neg, CoreModel.withScheme_attrInterp] <;>
        rw [isClosedTargetTerms_eval M σF σP args ρ₁ ρ₂ hnb hcl]
  termination_by χ => sizeOf χ
  private theorem isClosedTargetAttrs_eval {U : Type u} (M : CoreModel U)
      (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
      ∀ (χs : List Attr) (ρ₁ ρ₂ : Env U), SameNonBound ρ₁ ρ₂ → isClosedTargetAttrs χs = true →
        ∀ x : U, evalAttrs (M.withScheme σF σP) ρ₁ χs x ↔ evalAttrs M ρ₂ χs x
    | [], _, _, _, _, _ => by simp
    | χ :: χs, ρ₁, ρ₂, hnb, hcl, x => by
      simp only [isClosedTargetAttrs, Bool.and_eq_true] at hcl; simp only [evalAttrs_cons]
      exact and_congr (isClosedTargetAttr_eval M σF σP χ ρ₁ ρ₂ hnb hcl.1 x)
        (isClosedTargetAttrs_eval M σF σP χs ρ₁ ρ₂ hnb hcl.2 x)
  termination_by χs => sizeOf χs
  private theorem isClosedTargetType_eval {U : Type u} (M : CoreModel U)
      (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
      ∀ (τ : MizarType) (ρ₁ ρ₂ : Env U), SameNonBound ρ₁ ρ₂ → isClosedTargetType τ = true →
        ∀ x : U, evalType (M.withScheme σF σP) ρ₁ τ x ↔ evalType M ρ₂ τ x
    | .mk attrs _ _ args, ρ₁, ρ₂, hnb, hcl, x => by
      simp only [isClosedTargetType, Bool.and_eq_true] at hcl
      simp only [evalType_mk, CoreModel.withScheme_baseTypeInterp]
      rw [isClosedTargetTerms_eval M σF σP args ρ₁ ρ₂ hnb hcl.2]
      exact and_congr (isClosedTargetAttrs_eval M σF σP attrs ρ₁ ρ₂ hnb hcl.1 x) Iff.rfl
  termination_by τ => sizeOf τ
  private theorem isClosedTargetTypes_fraenkel {U : Type u} (M : CoreModel U)
      (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
      ∀ (τs : List MizarType) (ρ₁ ρ₂ : Env U), SameNonBound ρ₁ ρ₂ →
        isClosedTargetTypes τs = true → ∀ (body : Term) (guard : Formula),
          isClosedTargetTerm body = true → isClosedTargetFormula guard = true →
          ∀ y : U, evalFraenkelMem (M.withScheme σF σP) ρ₁ body τs guard y ↔
            evalFraenkelMem M ρ₂ body τs guard y
    | [], ρ₁, ρ₂, hnb, _, body, guard, hb, hg, _ => by
      simp only [evalFraenkelMem_nil]; rw [isClosedTargetTerm_eval M σF σP body ρ₁ ρ₂ hnb hb]
      exact and_congr (isClosedTargetFormula_eval M σF σP guard ρ₁ ρ₂ hnb hg) Iff.rfl
    | τ :: τs, ρ₁, ρ₂, hnb, hcl, body, guard, hb, hg, y => by
      simp only [isClosedTargetTypes, Bool.and_eq_true] at hcl; simp only [evalFraenkelMem_cons]
      exact exists_congr fun x ↦ and_congr (isClosedTargetType_eval M σF σP τ ρ₁ ρ₂ hnb hcl.1 x)
        (isClosedTargetTypes_fraenkel M σF σP τs (ρ₁.pushBound x) (ρ₂.pushBound x) hnb hcl.2
          body guard hb hg y)
  termination_by τs _ _ _ _ body guard => sizeOf τs + sizeOf body + sizeOf guard
  private theorem isClosedTargetFormula_eval {U : Type u} (M : CoreModel U)
      (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
      ∀ (φ : Formula) (ρ₁ ρ₂ : Env U), SameNonBound ρ₁ ρ₂ → isClosedTargetFormula φ = true →
        (evalFormula (M.withScheme σF σP) ρ₁ φ ↔ evalFormula M ρ₂ φ)
    | .top, _, _, _, _ => by simp
    | .neg φ, ρ₁, ρ₂, hnb, hcl => by
      simp only [isClosedTargetFormula] at hcl; simp only [evalFormula_neg]
      exact not_congr (isClosedTargetFormula_eval M σF σP φ ρ₁ ρ₂ hnb hcl)
    | .conj cs, ρ₁, ρ₂, hnb, hcl => by
      simp only [isClosedTargetFormula] at hcl; simp only [evalFormula_conj]
      exact isClosedTargetFormulas_eval M σF σP cs ρ₁ ρ₂ hnb hcl
    | .flexConj l u φ, ρ₁, ρ₂, hnb, hcl => by
      simp only [isClosedTargetFormula, Bool.and_eq_true] at hcl
      simp only [evalFormula_flexConj, CoreModel.withScheme_leNat, CoreModel.withScheme_ofNat]
      rw [isClosedTargetTerm_eval M σF σP l ρ₁ ρ₂ hnb hcl.1.1,
        isClosedTargetTerm_eval M σF σP u ρ₁ ρ₂ hnb hcl.1.2]
      exact forall_congr' fun n ↦ imp_congr Iff.rfl
        (isClosedTargetFormula_eval M σF σP φ (ρ₁.pushBound _) (ρ₂.pushBound _) hnb hcl.2)
    | .forall_ τ φ, ρ₁, ρ₂, hnb, hcl => by
      simp only [isClosedTargetFormula, Bool.and_eq_true] at hcl; simp only [evalFormula_forall]
      exact forall_congr' fun x ↦ imp_congr (isClosedTargetType_eval M σF σP τ ρ₁ ρ₂ hnb hcl.1 x)
        (isClosedTargetFormula_eval M σF σP φ (ρ₁.pushBound x) (ρ₂.pushBound x) hnb hcl.2)
    | .pred k _ args, ρ₁, ρ₂, hnb, hcl => by
      cases k
      · simp [isClosedTargetFormula] at hcl
      · simp only [isClosedTargetFormula] at hcl
        simp only [evalFormula_pred, CoreModel.withScheme_predInterp_regular]
        rw [isClosedTargetTerms_eval M σF σP args ρ₁ ρ₂ hnb hcl]
    | .privPred _ _ body, ρ₁, ρ₂, hnb, hcl => by
      simp only [isClosedTargetFormula, Bool.and_eq_true] at hcl; simp only [evalFormula_privPred]
      exact isClosedTargetFormula_eval M σF σP body ρ₁ ρ₂ hnb hcl.2
    | .isAttr t χ, ρ₁, ρ₂, hnb, hcl => by
      simp only [isClosedTargetFormula, Bool.and_eq_true] at hcl; simp only [evalFormula_isAttr]
      rw [isClosedTargetTerm_eval M σF σP t ρ₁ ρ₂ hnb hcl.1]
      exact isClosedTargetAttr_eval M σF σP χ ρ₁ ρ₂ hnb hcl.2 _
    | .qual t τ, ρ₁, ρ₂, hnb, hcl => by
      simp only [isClosedTargetFormula, Bool.and_eq_true] at hcl; simp only [evalFormula_qual]
      rw [isClosedTargetTerm_eval M σF σP t ρ₁ ρ₂ hnb hcl.1]
      exact isClosedTargetType_eval M σF σP τ ρ₁ ρ₂ hnb hcl.2 _
  termination_by φ => sizeOf φ
  private theorem isClosedTargetFormulas_eval {U : Type u} (M : CoreModel U)
      (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
      ∀ (φs : List Formula) (ρ₁ ρ₂ : Env U), SameNonBound ρ₁ ρ₂ →
        isClosedTargetFormulas φs = true →
        (evalFormulas (M.withScheme σF σP) ρ₁ φs ↔ evalFormulas M ρ₂ φs)
    | [], _, _, _, _ => by simp
    | φ :: φs, ρ₁, ρ₂, hnb, hcl => by
      simp only [isClosedTargetFormulas, Bool.and_eq_true] at hcl; simp only [evalFormulas_cons]
      exact and_congr (isClosedTargetFormula_eval M σF σP φ ρ₁ ρ₂ hnb hcl.1)
        (isClosedTargetFormulas_eval M σF σP φs ρ₁ ρ₂ hnb hcl.2)
  termination_by φs => sizeOf φs
end

private theorem evalFormula_eq_of_isClosedTarget {U : Type u} (M : CoreModel U)
    {φ : Formula} (hcl : isClosedTargetFormula φ = true) {ρ₁ ρ₂ : Env U}
    (hnb : SameNonBound ρ₁ ρ₂) : evalFormula M ρ₁ φ ↔ evalFormula M ρ₂ φ := by
  have h := isClosedTargetFormula_eval M (M.funInterp .scheme) (M.predInterp .scheme) φ ρ₁ ρ₂
    hnb hcl
  rwa [CoreModel.withScheme_self] at h

private noncomputable def funInterpOfAssign {U : Type u} (M : CoreModel U) (ρ : Env U)
    (a : FormulaAssign) : ℕ → List U → U := fun fid _ ↦
  match a.funAssign fid with | some t => evalTerm M ρ t | none => M.defaultVal

private noncomputable def predInterpOfAssign {U : Type u} (M : CoreModel U) (ρ : Env U)
    (a : FormulaAssign) : ℕ → Set (List U) := fun pid ↦
  match a.predAssign pid with
  | some (true, .regular rid) => M.predInterp .regular rid
  | some (false, .regular rid) => (M.predInterp .regular rid)ᶜ
  | some (true, .priv _ body) => { _args | evalFormula M ρ body }
  | some (false, .priv _ body) => { _args | ¬ evalFormula M ρ body }
  | none => ∅

private noncomputable def modelOfAssign {U : Type u} (M : CoreModel U) (ρ : Env U)
    (a : FormulaAssign) : CoreModel U :=
  M.withScheme (funInterpOfAssign M ρ a) (predInterpOfAssign M ρ a)

private theorem bindFunTerm_spec {a₀ a₁ : FormulaAssign} {fid : ℕ} {t : Term}
    (hcl0 : a₀.Closed) (hb : bindFunTerm a₀ fid t = some a₁) :
    a₀.Extends a₁ ∧ a₁.Closed ∧ a₁.funAssign fid = some t := by
  unfold bindFunTerm at hb; by_cases hct : isClosedTargetTerm t = true
  · simp only [hct, ↓reduceIte] at hb
    cases hfa : a₀.funAssign fid with
    | none =>
      simp only [hfa, Option.some.injEq] at hb; subst hb
      refine ⟨⟨fun j u hj ↦ ?_, fun _ _ hv ↦ hv⟩, ⟨fun j u hu ↦ ?_, hcl0.2⟩, by simp⟩
      · by_cases hjf : j = fid
        · subst hjf; simp [hfa] at hj
        · simp [hjf, hj]
      · by_cases hjf : j = fid
        · subst hjf; simp only [ite_true, Option.some.injEq] at hu; subst hu; exact hct
        · simp only [hjf, ite_false] at hu; exact hcl0.1 j u hu
    | some t' =>
      simp only [hfa] at hb; by_cases heq : t' = t
      · subst heq; simp only [ite_true, Option.some.injEq] at hb; subst hb
        exact ⟨formulaAssignExtends_refl a₀, hcl0, hfa⟩
      · simp [heq] at hb
  · simp [hct] at hb

private theorem bindPredTarget_spec {a₀ a₁ : FormulaAssign} {pid : ℕ} {pol : Bool}
    {tgt : PredTarget} (hcl0 : a₀.Closed)
    (htgt : ∀ pid' body, tgt = .priv pid' body → isClosedTargetFormula body = true)
    (hb : bindPredTarget true a₀ pid pol tgt = some a₁) :
    a₀.Extends a₁ ∧ a₁.Closed ∧ a₁.predAssign pid = some (pol, tgt) := by
  unfold bindPredTarget at hb; simp only [↓reduceIte] at hb
  cases hpa : a₀.predAssign pid with
  | none =>
    simp only [hpa, Option.some.injEq] at hb; subst hb
    refine ⟨⟨fun _ _ ht ↦ ht, fun j v hj ↦ ?_⟩, ⟨hcl0.1, fun j p' pid' body hu ↦ ?_⟩, by simp⟩
    · by_cases hjp : j = pid
      · subst hjp; simp [hpa] at hj
      · simp [hjp, hj]
    · by_cases hjp : j = pid
      · subst hjp; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hu; exact htgt _ _ hu.2
      · simp only [hjp, ite_false] at hu; exact hcl0.2 j p' pid' body hu
  | some p =>
    rcases p with ⟨prevPol, prevTgt⟩; simp only [hpa] at hb
    by_cases heq : prevPol = pol ∧ prevTgt = tgt
    · rcases heq with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte, Option.some.injEq] at hb
      subst hb; exact ⟨formulaAssignExtends_refl a₀, hcl0, hpa⟩
    · simp [heq] at hb

private theorem asSignedPredTarget_spec {φ : Formula} {tpos : Bool} {tgt : PredTarget}
    {tArgs : List Term} (hs : asSignedPredTarget φ = some (tpos, tgt, tArgs)) :
    (∀ pid' body, tgt = .priv pid' body → isClosedTargetFormula body = true) ∧
      ∀ {U : Type u} (M : CoreModel U) (ρ ρ' : Env U), SameNonBound ρ ρ' →
        (evalFormula M ρ' φ ↔
          match tpos, tgt with
          | true, .regular rid => evalTerms M ρ' tArgs ∈ M.predInterp .regular rid
          | false, .regular rid => evalTerms M ρ' tArgs ∉ M.predInterp .regular rid
          | true, .priv _ body => evalFormula M ρ body
          | false, .priv _ body => ¬ evalFormula M ρ body) := by
  cases φ with
  | pred k _ _ =>
    cases k <;> simp only [asSignedPredTarget, Option.some.injEq, Prod.mk.injEq] at hs
    · exact False.elim (by cases hs)
    · rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨fun _ _ h ↦ PredTarget.noConfusion h, fun _ _ _ _ ↦ by simp⟩
  | neg inner =>
    cases inner with
    | pred k _ _ =>
      cases k <;> simp only [asSignedPredTarget, Option.some.injEq, Prod.mk.injEq] at hs
      · exact False.elim (by cases hs)
      · rcases hs with ⟨rfl, rfl, rfl⟩
        exact ⟨fun _ _ h ↦ PredTarget.noConfusion h, fun _ _ _ _ ↦ by simp⟩
    | privPred _ _ body =>
      simp only [asSignedPredTarget] at hs; by_cases hcl : isClosedTargetFormula body = true
      · simp only [hcl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        exact ⟨fun _ _ h ↦ by cases h; exact hcl, fun M ρ ρ' hnb ↦ by
          simp only [evalFormula_neg, evalFormula_privPred]
          exact not_congr (evalFormula_eq_of_isClosedTarget M hcl
            ⟨hnb.1.symm, hnb.2.1.symm, hnb.2.2.1.symm, hnb.2.2.2.symm⟩)⟩
      · simp [hcl] at hs
    | _ => simp [asSignedPredTarget] at hs
  | privPred _ _ body =>
    simp only [asSignedPredTarget] at hs; by_cases hcl : isClosedTargetFormula body = true
    · simp only [hcl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨fun _ _ h ↦ by cases h; exact hcl, fun M ρ ρ' hnb ↦ by
        simp only [evalFormula_privPred]
        exact evalFormula_eq_of_isClosedTarget M hcl
          ⟨hnb.1.symm, hnb.2.1.symm, hnb.2.2.1.symm, hnb.2.2.2.symm⟩⟩
    · simp [hcl] at hs
  | _ => simp [asSignedPredTarget] at hs

private theorem evalPredScheme_of_assign {U : Type u} (M : CoreModel U) (ρ ρ' : Env U)
    {tφ : Formula} {pid : ℕ} {sArgs tArgs : List Term} {a₂ : FormulaAssign}
    {tpos spos : Bool} {tgt : PredTarget}
    (hs : asSignedPredTarget tφ = some (tpos, tgt, tArgs))
    (hp2 : a₂.predAssign pid = some ((if spos then tpos else !tpos), tgt))
    (hnb : SameNonBound ρ ρ')
    (hts : evalTerms (modelOfAssign M ρ a₂) ρ' sArgs = evalTerms M ρ' tArgs) :
    (if spos then evalFormula (modelOfAssign M ρ a₂) ρ' (.pred .scheme pid sArgs)
      else ¬ evalFormula (modelOfAssign M ρ a₂) ρ' (.pred .scheme pid sArgs)) ↔
      evalFormula M ρ' tφ := by
  have hev := (asSignedPredTarget_spec hs).2 M ρ ρ' hnb
  simp only [evalFormula_pred]; rw [hts]
  simp only [modelOfAssign, CoreModel.withScheme_predInterp_scheme, predInterpOfAssign, hp2]
  cases spos <;> cases tpos <;> cases tgt <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
      Set.mem_compl_iff, Set.mem_ofPred_eq] at * <;> tauto

private abbrev UnifyOK {U : Type u} (ρ : Env U) (a₀ a₁ : FormulaAssign)
    (P : FormulaAssign → Env U → Prop) : Prop :=
  a₀.Extends a₁ ∧ a₁.Closed ∧
    ∀ a₂ ρ', a₁.Extends a₂ → a₂.Closed → SameNonBound ρ ρ' → P a₂ ρ'

private theorem predScheme_match_step {U : Type u} (M : CoreModel U) (ρ : Env U)
    {spos : Bool} {pid : ℕ} {sArgs : List Term} {tφ : Formula} {a₀ a₁ : FormulaAssign}
    (hargs_sound : ∀ {amid}, unifyTermsCore true a₀ sArgs
        (match asSignedPredTarget tφ with | some (_, _, tArgs) => tArgs | none => []) =
          some amid →
      UnifyOK ρ a₀ amid fun a₂ ρ' ↦ evalTerms (modelOfAssign M ρ a₂) ρ' sArgs =
        evalTerms M ρ'
          (match asSignedPredTarget tφ with | some (_, _, tArgs) => tArgs | none => []))
    (hm : (match asSignedPredTarget tφ with
      | some (tpos, tgt, tArgs) => match unifyTermsCore true a₀ sArgs tArgs with
        | some amid => bindPredTarget true amid pid (if spos then tpos else !tpos) tgt
        | none => none
      | none => none) = some a₁) :
    UnifyOK ρ a₀ a₁ fun a₂ ρ' ↦
      (if spos then evalFormula (modelOfAssign M ρ a₂) ρ' (.pred .scheme pid sArgs)
        else ¬ evalFormula (modelOfAssign M ρ a₂) ρ' (.pred .scheme pid sArgs)) ↔
      evalFormula M ρ' tφ := by
  cases hs : asSignedPredTarget tφ with
  | none => simp [hs] at hm
  | some val =>
    rcases val with ⟨tpos, tgt, tArgs⟩; simp only [hs] at hm hargs_sound
    cases h1 : unifyTermsCore true a₀ sArgs tArgs with
    | none => simp [h1] at hm
    | some amid =>
      simp only [h1] at hm; obtain ⟨hext1, hcl1, hargs⟩ := hargs_sound h1
      obtain ⟨hext2, hcl2, hpid⟩ := bindPredTarget_spec hcl1 (asSignedPredTarget_spec.{u} hs).1 hm
      exact ⟨formulaAssignExtends_trans hext1 hext2, hcl2, fun a₂ ρ' hext3 hcl3 hnb ↦
        evalPredScheme_of_assign M ρ ρ' hs (hext3.2 pid _ hpid) hnb
          (hargs a₂ ρ' (formulaAssignExtends_trans hext2 hext3) hcl3 hnb)⟩

mutual
  private theorem unifyTermCore_sound {U : Type u} (M : CoreModel U) (ρ : Env U) :
      ∀ (st tt : Term) (a₀ a₁ : FormulaAssign),
        a₀.Closed → unifyTermCore true a₀ st tt = some a₁ →
        UnifyOK ρ a₀ a₁ fun a₂ ρ' ↦ evalTerm (modelOfAssign M ρ a₂) ρ' st = evalTerm M ρ' tt
    | .var sk si, tt, a₀, a₁, hcl0, hm => by
      cases tt <;> rw [unifyTermCore.eq_def] at hm <;> try (simp at hm; done)
      rename_i tk ti; by_cases h : sk = tk ∧ si = ti
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, Option.some.injEq] at hm; subst hm
        exact ⟨formulaAssignExtends_refl a₀, hcl0,
          fun _ _ _ _ _ ↦ by cases sk <;> simp [modelOfAssign]⟩
      · simp [h] at hm
    | .numeral sn, tt, a₀, a₁, hcl0, hm => by
      cases tt <;> rw [unifyTermCore.eq_def] at hm <;> try (simp at hm; done)
      rename_i tn; by_cases h : sn = tn
      · subst h; simp only [↓reduceIte, Option.some.injEq] at hm; subst hm
        exact ⟨formulaAssignExtends_refl a₀, hcl0,
          fun _ _ _ _ _ ↦ by simp [modelOfAssign]⟩
      · simp [h] at hm
    | .functor .scheme fid [], tt, a₀, a₁, hcl0, hm => by
      rw [unifyTermCore.eq_def] at hm; obtain ⟨hext, hcl1, hfa⟩ := bindFunTerm_spec hcl0 hm
      refine ⟨hext, hcl1, fun a₂ ρ' hext2 hcl2 hnb ↦ ?_⟩
      have hfid : a₂.funAssign fid = some tt := hext2.1 fid tt hfa
      simp only [evalTerm_functor, modelOfAssign, CoreModel.withScheme_funInterp_scheme,
        funInterpOfAssign, hfid]
      have hev := isClosedTargetTerm_eval M (M.funInterp .scheme) (M.predInterp .scheme)
        tt ρ ρ' hnb (hcl2.1 fid tt hfid)
      rwa [CoreModel.withScheme_self] at hev
    | .functor .scheme _ (_ :: _), _, _, _, _, hm => by rw [unifyTermCore.eq_def] at hm; simp at hm
    | .functor .aggregate sid sArgs, tt, a₀, a₁, hcl0, hm
    | .functor .regular sid sArgs, tt, a₀, a₁, hcl0, hm
    | .functor .selector sid sArgs, tt, a₀, a₁, hcl0, hm => by
      cases tt <;> rw [unifyTermCore.eq_def] at hm <;> try (simp at hm; done)
      rename_i tk tid tArgs; cases tk <;> try (simp at hm; done)
      by_cases h : sid = tid
      · subst h; simp only [and_self, ↓reduceIte] at hm
        obtain ⟨hext, hcl1, hargs⟩ := unifyTermsCore_sound M ρ sArgs tArgs a₀ a₁ hcl0 hm
        exact ⟨hext, hcl1, fun a₂ ρ' hext2 hcl2 hnb ↦ by
          simp only [evalTerm_functor]
          rw [hargs a₂ ρ' hext2 hcl2 hnb]
          simp [modelOfAssign]⟩
      · simp [h] at hm
    | .privFunctor sid sArgs sBody, tt, a₀, a₁, hcl0, hm => by
      cases tt <;> rw [unifyTermCore.eq_def] at hm <;> try (simp at hm; done)
      rename_i tid tArgs tBody; by_cases h : sid = tid
      · subst h; simp only [↓reduceIte] at hm
        cases h1 : unifyTermsCore true a₀ sArgs tArgs with
        | none => simp [h1] at hm
        | some amid =>
          simp only [h1] at hm
          obtain ⟨hext1, hcl1, _⟩ := unifyTermsCore_sound M ρ sArgs tArgs a₀ amid hcl0 h1
          obtain ⟨hext2, hcl2, hbody⟩ := unifyTermCore_sound M ρ sBody tBody amid a₁ hcl1 hm
          exact ⟨formulaAssignExtends_trans hext1 hext2, hcl2,
            fun a₂ ρ' hext3 hcl3 hnb ↦ by simpa using hbody a₂ ρ' hext3 hcl3 hnb⟩
      · simp [h] at hm
    | .choice _, _, _, _, _, hm => by rw [unifyTermCore.eq_def] at hm; simp at hm
    | .fraenkel sBody sBinders sGuard, tt, a₀, a₁, hcl0, hm => by
      cases tt <;> rw [unifyTermCore.eq_def] at hm <;> try (simp at hm; done)
      rename_i tBody tBinders tGuard
      cases h1 : unifyTypesCore true a₀ sBinders tBinders with
      | none => simp [h1] at hm
      | some a_b =>
        simp only [h1] at hm; cases h2 : unifyTermCore true a_b sBody tBody with
        | none => simp [h2] at hm
        | some a_t =>
          simp only [h2] at hm
          obtain ⟨hext1, hcl1, hbind⟩ := unifyTypesCore_sound M ρ sBinders tBinders a₀ a_b hcl0 h1
          obtain ⟨hext2, hcl2, hbody⟩ := unifyTermCore_sound M ρ sBody tBody a_b a_t hcl1 h2
          obtain ⟨hext3, hcl3, hguard⟩ := matchFormulaCore_sound M ρ sGuard tGuard a_t a₁ hcl2 hm
          refine ⟨formulaAssignExtends_trans hext1 (formulaAssignExtends_trans hext2 hext3),
            hcl3, fun a₂ ρ' hext4 hcl4 hnb ↦ ?_⟩
          simp only [evalTerm_fraenkel]
          have hf : (fun y ↦ evalFraenkelMem (modelOfAssign M ρ a₂) ρ' sBody sBinders sGuard y) =
              (fun y ↦ evalFraenkelMem M ρ' tBody tBinders tGuard y) :=
            funext fun y ↦ propext (hbind a₂ ρ' (formulaAssignExtends_trans hext2
              (formulaAssignExtends_trans hext3 hext4)) hcl4 hnb y sBody tBody sGuard tGuard
              fun ρ'' hnb'' ↦ ⟨hbody a₂ ρ'' (formulaAssignExtends_trans hext3 hext4) hcl4 hnb'',
                hguard a₂ ρ'' hext4 hcl4 hnb''⟩)
          rw [hf]
          simp [modelOfAssign]
  termination_by st => sizeOf st
  private theorem unifyTermsCore_sound {U : Type u} (M : CoreModel U) (ρ : Env U) :
      ∀ (sts tts : List Term) (a₀ a₁ : FormulaAssign),
        a₀.Closed → unifyTermsCore true a₀ sts tts = some a₁ →
        UnifyOK ρ a₀ a₁ fun a₂ ρ' ↦ evalTerms (modelOfAssign M ρ a₂) ρ' sts = evalTerms M ρ' tts
    | [], [], a₀, a₁, hcl0, hm => by
      rw [unifyTermsCore.eq_def] at hm; simp only [Option.some.injEq] at hm; subst hm
      exact ⟨formulaAssignExtends_refl a₀, hcl0, fun _ _ _ _ _ ↦ by simp⟩
    | s :: ss, t :: ts, a₀, a₁, hcl0, hm => by
      rw [unifyTermsCore.eq_def] at hm
      cases h1 : unifyTermCore true a₀ s t with
      | none => simp [h1] at hm
      | some amid =>
        simp only [h1] at hm
        obtain ⟨hext1, hcl1, hs⟩ := unifyTermCore_sound M ρ s t a₀ amid hcl0 h1
        obtain ⟨hext2, hcl2, hss⟩ := unifyTermsCore_sound M ρ ss ts amid a₁ hcl1 hm
        refine ⟨formulaAssignExtends_trans hext1 hext2, hcl2, fun a₂ ρ' hext3 hcl3 hnb ↦ ?_⟩
        simp only [evalTerms_cons]
        rw [hs a₂ ρ' (formulaAssignExtends_trans hext2 hext3) hcl3 hnb, hss a₂ ρ' hext3 hcl3 hnb]
    | [], _ :: _, _, _, _, hm | _ :: _, [], _, _, _, hm => by
      rw [unifyTermsCore.eq_def] at hm; simp at hm
  termination_by sts => sizeOf sts
  private theorem unifyAttrCore_sound {U : Type u} (M : CoreModel U) (ρ : Env U) :
      ∀ (sχ tχ : Attr) (a₀ a₁ : FormulaAssign),
        a₀.Closed → unifyAttrCore true a₀ sχ tχ = some a₁ →
        UnifyOK ρ a₀ a₁ fun a₂ ρ' ↦
          ∀ x, evalAttr (modelOfAssign M ρ a₂) ρ' sχ x ↔ evalAttr M ρ' tχ x
    | .mk sp sid sArgs, .mk tp tid tArgs, a₀, a₁, hcl0, hm => by
      rw [unifyAttrCore.eq_def] at hm; by_cases h : sp = tp ∧ sid = tid
      · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte] at hm
        obtain ⟨hext, hcl1, hargs⟩ := unifyTermsCore_sound M ρ sArgs tArgs a₀ a₁ hcl0 hm
        exact ⟨hext, hcl1, fun a₂ ρ' hext2 hcl2 hnb _ ↦ by
          cases sp <;> simp only [evalAttr_pos, evalAttr_neg] <;>
            rw [hargs a₂ ρ' hext2 hcl2 hnb] <;> simp [modelOfAssign]⟩
      · simp [h] at hm
  termination_by sχ => sizeOf sχ
  private theorem unifyAttrsCore_sound {U : Type u} (M : CoreModel U) (ρ : Env U) :
      ∀ (sχs tχs : List Attr) (a₀ a₁ : FormulaAssign),
        a₀.Closed → unifyAttrsCore true a₀ sχs tχs = some a₁ →
        UnifyOK ρ a₀ a₁ fun a₂ ρ' ↦
          ∀ x, evalAttrs (modelOfAssign M ρ a₂) ρ' sχs x ↔ evalAttrs M ρ' tχs x
    | [], [], a₀, a₁, hcl0, hm => by
      rw [unifyAttrsCore.eq_def] at hm; simp only [Option.some.injEq] at hm; subst hm
      exact ⟨formulaAssignExtends_refl a₀, hcl0, fun _ _ _ _ _ _ ↦ by simp⟩
    | s :: ss, t :: ts, a₀, a₁, hcl0, hm => by
      rw [unifyAttrsCore.eq_def] at hm
      cases h1 : unifyAttrCore true a₀ s t with
      | none => simp [h1] at hm
      | some amid =>
        simp only [h1] at hm
        obtain ⟨hext1, hcl1, hs⟩ := unifyAttrCore_sound M ρ s t a₀ amid hcl0 h1
        obtain ⟨hext2, hcl2, hss⟩ := unifyAttrsCore_sound M ρ ss ts amid a₁ hcl1 hm
        exact ⟨formulaAssignExtends_trans hext1 hext2, hcl2, fun a₂ ρ' hext3 hcl3 hnb x ↦ by
          simp only [evalAttrs_cons]
          exact and_congr (hs a₂ ρ' (formulaAssignExtends_trans hext2 hext3) hcl3 hnb x)
            (hss a₂ ρ' hext3 hcl3 hnb x)⟩
    | [], _ :: _, _, _, _, hm | _ :: _, [], _, _, _, hm => by
      rw [unifyAttrsCore.eq_def] at hm; simp at hm
  termination_by sχs => sizeOf sχs
  private theorem unifyTypeCore_sound {U : Type u} (M : CoreModel U) (ρ : Env U) :
      ∀ (sτ tτ : MizarType) (a₀ a₁ : FormulaAssign),
        a₀.Closed → unifyTypeCore true a₀ sτ tτ = some a₁ →
        UnifyOK ρ a₀ a₁ fun a₂ ρ' ↦
          ∀ x, evalType (modelOfAssign M ρ a₂) ρ' sτ x ↔ evalType M ρ' tτ x
    | .mk sAttrs sk sid sArgs, .mk tAttrs tk tid tArgs, a₀, a₁, hcl0, hm => by
      rw [unifyTypeCore.eq_def] at hm; by_cases h : sk = tk ∧ sid = tid
      · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte] at hm
        cases h1 : unifyAttrsCore true a₀ sAttrs tAttrs with
        | none => simp [h1] at hm
        | some amid =>
          simp only [h1] at hm
          obtain ⟨hext1, hcl1, ha⟩ := unifyAttrsCore_sound M ρ sAttrs tAttrs a₀ amid hcl0 h1
          obtain ⟨hext2, hcl2, hargs⟩ := unifyTermsCore_sound M ρ sArgs tArgs amid a₁ hcl1 hm
          refine ⟨formulaAssignExtends_trans hext1 hext2, hcl2, fun a₂ ρ' hext3 hcl3 hnb x ↦ ?_⟩
          simp only [evalType_mk]
          rw [hargs a₂ ρ' hext3 hcl3 hnb]
          exact and_congr (ha a₂ ρ' (formulaAssignExtends_trans hext2 hext3) hcl3 hnb x)
            (by simp [modelOfAssign])
      · simp [h] at hm
  termination_by sτ => sizeOf sτ
  private theorem unifyTypesCore_sound {U : Type u} (M : CoreModel U) (ρ : Env U) :
      ∀ (sτs tτs : List MizarType) (a₀ a₁ : FormulaAssign),
        a₀.Closed → unifyTypesCore true a₀ sτs tτs = some a₁ →
        UnifyOK ρ a₀ a₁ fun a₂ ρ' ↦
          ∀ (y : U) (sBody tBody : Term) (sGuard tGuard : Formula),
            (∀ ρ'', SameNonBound ρ ρ'' →
              evalTerm (modelOfAssign M ρ a₂) ρ'' sBody = evalTerm M ρ'' tBody ∧
              (evalFormula (modelOfAssign M ρ a₂) ρ'' sGuard ↔ evalFormula M ρ'' tGuard)) →
            (evalFraenkelMem (modelOfAssign M ρ a₂) ρ' sBody sτs sGuard y ↔
              evalFraenkelMem M ρ' tBody tτs tGuard y)
    | [], [], a₀, a₁, hcl0, hm => by
      rw [unifyTypesCore.eq_def] at hm; simp only [Option.some.injEq] at hm; subst hm
      refine ⟨formulaAssignExtends_refl a₀, hcl0,
        fun a₂ ρ' _ _ hnb _ sBody tBody sGuard tGuard hbg ↦ ?_⟩
      simp only [evalFraenkelMem_nil]; obtain ⟨hb, hg⟩ := hbg ρ' hnb; rw [hb]
      exact and_congr hg Iff.rfl
    | s :: ss, t :: ts, a₀, a₁, hcl0, hm => by
      rw [unifyTypesCore.eq_def] at hm
      cases h1 : unifyTypeCore true a₀ s t with
      | none => simp [h1] at hm
      | some amid =>
        simp only [h1] at hm
        obtain ⟨hext1, hcl1, hs⟩ := unifyTypeCore_sound M ρ s t a₀ amid hcl0 h1
        obtain ⟨hext2, hcl2, hss⟩ := unifyTypesCore_sound M ρ ss ts amid a₁ hcl1 hm
        refine ⟨formulaAssignExtends_trans hext1 hext2, hcl2,
          fun a₂ ρ' hext3 hcl3 hnb y sBody tBody sGuard tGuard hbg ↦ ?_⟩
        simp only [evalFraenkelMem_cons]
        exact exists_congr fun x ↦ and_congr
          (hs a₂ ρ' (formulaAssignExtends_trans hext2 hext3) hcl3 hnb x)
          (hss a₂ (ρ'.pushBound x) hext3 hcl3 hnb y sBody tBody sGuard tGuard hbg)
    | [], _ :: _, _, _, _, hm | _ :: _, [], _, _, _, hm => by
      rw [unifyTypesCore.eq_def] at hm; simp at hm
  termination_by sτs => sizeOf sτs
  private theorem matchFormulaCore_sound {U : Type u} (M : CoreModel U) (ρ : Env U) :
      ∀ (sφ tφ : Formula) (a₀ a₁ : FormulaAssign),
        a₀.Closed → matchFormulaCore true a₀ sφ tφ = some a₁ →
        UnifyOK ρ a₀ a₁ fun a₂ ρ' ↦ evalFormula (modelOfAssign M ρ a₂) ρ' sφ ↔ evalFormula M ρ' tφ
    | .top, tφ, a₀, a₁, hcl0, hm => by
      cases tφ <;> rw [matchFormulaCore.eq_def] at hm <;> try (simp at hm; done)
      simp only [Option.some.injEq] at hm; subst hm
      exact ⟨formulaAssignExtends_refl a₀, hcl0, fun _ _ _ _ _ ↦ by simp⟩
    | .pred .scheme pid sArgs, tφ, a₀, a₁, hcl0, hm => by
      rw [matchFormulaCore.eq_def] at hm
      simpa using predScheme_match_step (spos := true) M ρ
        (fun h1 ↦ unifyTermsCore_sound M ρ sArgs _ a₀ _ hcl0 h1) hm
    | .pred .regular sid sArgs, tφ, a₀, a₁, hcl0, hm => by
      cases tφ with
      | pred tk tid tArgs =>
        rw [matchFormulaCore.eq_def] at hm; cases tk <;> try (simp at hm; done)
        by_cases h : sid = tid
        · subst h; simp only [↓reduceIte] at hm
          obtain ⟨hext, hcl1, hargs⟩ := unifyTermsCore_sound M ρ sArgs tArgs a₀ a₁ hcl0 hm
          exact ⟨hext, hcl1, fun a₂ ρ' hext2 hcl2 hnb ↦ by
            simp only [evalFormula_pred]
            rw [hargs a₂ ρ' hext2 hcl2 hnb]
            simp [modelOfAssign]⟩
        · simp [h] at hm
      | _ => rw [matchFormulaCore.eq_def] at hm; simp at hm
    | .neg (.pred .scheme pid sArgs), tφ, a₀, a₁, hcl0, hm => by
      rw [matchFormulaCore.eq_def] at hm
      simpa [evalFormula_neg] using predScheme_match_step (spos := false) M ρ
        (fun h1 ↦ unifyTermsCore_sound M ρ sArgs _ a₀ _ hcl0 h1) hm
    | .neg (.pred .regular _ _), tφ, a₀, a₁, hcl0, hm
    | .neg .top, tφ, a₀, a₁, hcl0, hm | .neg (.neg _), tφ, a₀, a₁, hcl0, hm
    | .neg (.conj _), tφ, a₀, a₁, hcl0, hm | .neg (.flexConj _ _ _), tφ, a₀, a₁, hcl0, hm
    | .neg (.forall_ _ _), tφ, a₀, a₁, hcl0, hm | .neg (.privPred _ _ _), tφ, a₀, a₁, hcl0, hm
    | .neg (.isAttr _ _), tφ, a₀, a₁, hcl0, hm | .neg (.qual _ _), tφ, a₀, a₁, hcl0, hm => by
      cases tφ <;> rw [matchFormulaCore.eq_def] at hm <;> try (simp at hm; done)
      rename_i tBody; obtain ⟨hext, hcl1, hb⟩ := matchFormulaCore_sound M ρ _ tBody a₀ a₁ hcl0 hm
      exact ⟨hext, hcl1, fun a₂ ρ' hext2 hcl2 hnb ↦
        by simpa using not_congr (hb a₂ ρ' hext2 hcl2 hnb)⟩
    | .conj sCs, tφ, a₀, a₁, hcl0, hm => by
      cases tφ <;> rw [matchFormulaCore.eq_def] at hm <;> try (simp at hm; done)
      rename_i tCs; obtain ⟨hext, hcl1, hcs⟩ := matchFormulasCore_sound M ρ sCs tCs a₀ a₁ hcl0 hm
      exact ⟨hext, hcl1, fun a₂ ρ' hext2 hcl2 hnb ↦ by simpa using hcs a₂ ρ' hext2 hcl2 hnb⟩
    | .flexConj sl su sBody, tφ, a₀, a₁, hcl0, hm => by
      cases tφ <;> rw [matchFormulaCore.eq_def] at hm <;> try (simp at hm; done)
      rename_i tl tu tBody
      cases h1 : unifyTermCore true a₀ sl tl with
      | none => simp [h1] at hm
      | some a_l =>
        simp only [h1] at hm; cases h2 : unifyTermCore true a_l su tu with
        | none => simp [h2] at hm
        | some a_u =>
          simp only [h2] at hm
          obtain ⟨hext1, hcl1, hl⟩ := unifyTermCore_sound M ρ sl tl a₀ a_l hcl0 h1
          obtain ⟨hext2, hcl2, hu⟩ := unifyTermCore_sound M ρ su tu a_l a_u hcl1 h2
          obtain ⟨hext3, hcl3, hb⟩ := matchFormulaCore_sound M ρ sBody tBody a_u a₁ hcl2 hm
          refine ⟨formulaAssignExtends_trans hext1 (formulaAssignExtends_trans hext2 hext3),
            hcl3, fun a₂ ρ' hext4 hcl4 hnb ↦ ?_⟩
          simp only [evalFormula_flexConj]
          rw [hl a₂ ρ' (formulaAssignExtends_trans hext2 (formulaAssignExtends_trans hext3 hext4))
            hcl4 hnb, hu a₂ ρ' (formulaAssignExtends_trans hext3 hext4) hcl4 hnb]
          simp only [modelOfAssign, CoreModel.withScheme_leNat, CoreModel.withScheme_ofNat]
          exact forall_congr' fun n ↦ imp_congr Iff.rfl (hb a₂ (ρ'.pushBound _) hext4 hcl4 hnb)
    | .forall_ sDom sBody, tφ, a₀, a₁, hcl0, hm => by
      cases tφ <;> rw [matchFormulaCore.eq_def] at hm <;> try (simp at hm; done)
      rename_i tDom tBody
      cases h1 : unifyTypeCore true a₀ sDom tDom with
      | none => simp [h1] at hm
      | some amid =>
        simp only [h1] at hm
        obtain ⟨hext1, hcl1, hdom⟩ := unifyTypeCore_sound M ρ sDom tDom a₀ amid hcl0 h1
        obtain ⟨hext2, hcl2, hb⟩ := matchFormulaCore_sound M ρ sBody tBody amid a₁ hcl1 hm
        refine ⟨formulaAssignExtends_trans hext1 hext2, hcl2, fun a₂ ρ' hext3 hcl3 hnb ↦ ?_⟩
        simp only [evalFormula_forall]
        exact forall_congr' fun x ↦ imp_congr
          (hdom a₂ ρ' (formulaAssignExtends_trans hext2 hext3) hcl3 hnb x)
          (hb a₂ (ρ'.pushBound x) hext3 hcl3 hnb)
    | .privPred sid sArgs sBody, tφ, a₀, a₁, hcl0, hm => by
      cases tφ <;> rw [matchFormulaCore.eq_def] at hm <;> try (simp at hm; done)
      rename_i tid tArgs tBody; by_cases h : sid = tid
      · subst h; simp only [↓reduceIte] at hm
        cases h1 : unifyTermsCore true a₀ sArgs tArgs with
        | none => simp [h1] at hm
        | some amid =>
          simp only [h1] at hm
          obtain ⟨hext1, hcl1, _⟩ := unifyTermsCore_sound M ρ sArgs tArgs a₀ amid hcl0 h1
          obtain ⟨hext2, hcl2, hb⟩ := matchFormulaCore_sound M ρ sBody tBody amid a₁ hcl1 hm
          exact ⟨formulaAssignExtends_trans hext1 hext2, hcl2,
            fun a₂ ρ' hext3 hcl3 hnb ↦ by simpa using hb a₂ ρ' hext3 hcl3 hnb⟩
      · simp [h] at hm
    | .isAttr st sAttr, tφ, a₀, a₁, hcl0, hm => by
      cases tφ <;> rw [matchFormulaCore.eq_def] at hm <;> try (simp at hm; done)
      rename_i tt tAttr
      cases h1 : unifyTermCore true a₀ st tt with
      | none => simp [h1] at hm
      | some amid =>
        simp only [h1] at hm
        obtain ⟨hext1, hcl1, ht⟩ := unifyTermCore_sound M ρ st tt a₀ amid hcl0 h1
        obtain ⟨hext2, hcl2, ha⟩ := unifyAttrCore_sound M ρ sAttr tAttr amid a₁ hcl1 hm
        refine ⟨formulaAssignExtends_trans hext1 hext2, hcl2, fun a₂ ρ' hext3 hcl3 hnb ↦ ?_⟩
        simp only [evalFormula_isAttr]
        rw [ht a₂ ρ' (formulaAssignExtends_trans hext2 hext3) hcl3 hnb]
        exact ha a₂ ρ' hext3 hcl3 hnb _
    | .qual st sTy, tφ, a₀, a₁, hcl0, hm => by
      cases tφ <;> rw [matchFormulaCore.eq_def] at hm <;> try (simp at hm; done)
      rename_i tt tTy
      cases h1 : unifyTermCore true a₀ st tt with
      | none => simp [h1] at hm
      | some amid =>
        simp only [h1] at hm
        obtain ⟨hext1, hcl1, ht⟩ := unifyTermCore_sound M ρ st tt a₀ amid hcl0 h1
        obtain ⟨hext2, hcl2, hty⟩ := unifyTypeCore_sound M ρ sTy tTy amid a₁ hcl1 hm
        refine ⟨formulaAssignExtends_trans hext1 hext2, hcl2, fun a₂ ρ' hext3 hcl3 hnb ↦ ?_⟩
        simp only [evalFormula_qual]
        rw [ht a₂ ρ' (formulaAssignExtends_trans hext2 hext3) hcl3 hnb]
        exact hty a₂ ρ' hext3 hcl3 hnb _
  termination_by sφ => sizeOf sφ
  private theorem matchFormulasCore_sound {U : Type u} (M : CoreModel U) (ρ : Env U) :
      ∀ (sφs tφs : List Formula) (a₀ a₁ : FormulaAssign),
        a₀.Closed → matchFormulasCore true a₀ sφs tφs = some a₁ →
        UnifyOK ρ a₀ a₁ fun a₂ ρ' ↦
          evalFormulas (modelOfAssign M ρ a₂) ρ' sφs ↔ evalFormulas M ρ' tφs
    | [], [], a₀, a₁, hcl0, hm => by
      rw [matchFormulasCore.eq_def] at hm; simp only [Option.some.injEq] at hm; subst hm
      exact ⟨formulaAssignExtends_refl a₀, hcl0, fun _ _ _ _ _ ↦ by simp⟩
    | s :: ss, t :: ts, a₀, a₁, hcl0, hm => by
      rw [matchFormulasCore.eq_def] at hm
      cases h1 : matchFormulaCore true a₀ s t with
      | none => simp [h1] at hm
      | some amid =>
        simp only [h1] at hm
        obtain ⟨hext1, hcl1, hs⟩ := matchFormulaCore_sound M ρ s t a₀ amid hcl0 h1
        obtain ⟨hext2, hcl2, hss⟩ := matchFormulasCore_sound M ρ ss ts amid a₁ hcl1 hm
        exact ⟨formulaAssignExtends_trans hext1 hext2, hcl2, fun a₂ ρ' hext3 hcl3 hnb ↦ by
          simp only [evalFormulas_cons]
          exact and_congr (hs a₂ ρ' (formulaAssignExtends_trans hext2 hext3) hcl3 hnb)
            (hss a₂ ρ' hext3 hcl3 hnb)⟩
    | [], _ :: _, _, _, _, hm | _ :: _, [], _, _, _, hm => by
      rw [matchFormulasCore.eq_def] at hm; simp at hm
  termination_by sφs => sizeOf sφs
end

/-- **Soundness of the repaired core-`Formula` schematizer (`main.tex:353`, `main.tex:500`)**:
for ALL `Formula`s `ψ`, `φ`, ANY `CoreModel U`, and ANY `Env U`, if `ψ` holds under every
`M.withScheme σF σP` and `soundMatchFormula emptyFormulaAssign ψ φ = some assign`, then `φ`
holds in `M` under `ρ`. -/
public theorem exhibit2_soundFormulaSchematizer_sound {U : Type u} (M : CoreModel U) (ρ : Env U)
    {ψ φ : Formula} {assign : FormulaAssign}
    (hvalid : ∀ σF σP, evalFormula (M.withScheme σF σP) ρ ψ)
    (hmatch : soundMatchFormula emptyFormulaAssign ψ φ = some assign) :
    evalFormula M ρ φ := by
  have ⟨_, hcl, heq⟩ :=
    matchFormulaCore_sound M ρ ψ φ emptyFormulaAssign assign emptyFormulaAssign_closed hmatch
  have h1 := heq assign ρ (formulaAssignExtends_refl assign) hcl ⟨rfl, rfl, rfl, rfl⟩
  exact h1.mp (hvalid (funInterpOfAssign M ρ assign) (predInterpOfAssign M ρ assign))

/-- The repaired core-`Formula` schematizer rejects Exhibit 2 (`1 = 1 implies 1 <> 1` from `Foo`)
(`main.tex:500`). -/
public theorem exhibit2_soundFormulaSchematizer_rejects :
    soundMatchFormula emptyFormulaAssign schemeFooFormula exhibit2Target = none := by
  rw [schemeFooFormula, exhibit2Target_eq, mkImp_pred_neg_pred]
  have hscheme : mkImp (.pred .scheme 0 [.numeral 1, .numeral 1])
      (.pred .scheme 0 [.numeral 1, .numeral 1]) =
      .neg (.conj [.pred .scheme 0 [.numeral 1, .numeral 1],
        .neg (.pred .scheme 0 [.numeral 1, .numeral 1])]) := rfl
  rw [hscheme]
  simp [soundMatchFormula, matchFormulaCore, matchFormulasCore, asSignedPredTarget,
    unifyTermsCore, unifyTermCore, bindPredTarget, emptyFormulaAssign]

/-- Non-vacuity witness for quantified core-`Formula` schematization (`main.tex:353`,
`main.tex:484-501`): `soundMatchFormula` unifies `∀ x : Nat, P(F(), x)` with
`∀ x : Nat, 1 ≤ x` (using regular predicate `2` for `≤`), binding `F() ↦ 1` and
`P ↦ (true, .regular 2)`, and `M.withScheme` matches the target semantics in every
`CoreModel`. -/
public theorem exhibit2_quantifiedScheme_nonvacuity :
    let natMode : MizarType := .mk [] .mode 1 []
    let schemeQuant : Formula :=
      .forall_ natMode (.pred .scheme 0 [.functor .scheme 0 [], .var .bound 0])
    let targetQuant : Formula :=
      .forall_ natMode (.pred .regular 2 [.numeral 1, .var .bound 0])
    ∃ assign : FormulaAssign,
      soundMatchFormula emptyFormulaAssign schemeQuant targetQuant = some assign ∧
        assign.funAssign 0 = some (.numeral 1) ∧
        assign.predAssign 0 = some (true, .regular 2) ∧
        (∀ (U : Type u) (M : CoreModel U) (ρ : Env U),
          evalFormula
            (M.withScheme (fun _ _ ↦ evalTerm M ρ (.numeral 1))
              (fun _ ↦ M.predInterp .regular 2)) ρ schemeQuant ↔
            evalFormula M ρ targetQuant) := by
  intro natMode schemeQuant targetQuant
  let assign : FormulaAssign :=
    { funAssign := fun j ↦ if j = 0 then some (.numeral 1) else none
      predAssign := fun j ↦ if j = 0 then some (true, .regular 2) else none }
  have hmatch : soundMatchFormula emptyFormulaAssign schemeQuant targetQuant = some assign := by
    simp [soundMatchFormula, schemeQuant, targetQuant, natMode, matchFormulaCore, unifyTypeCore,
      unifyAttrsCore, unifyTermsCore, unifyTermCore, asSignedPredTarget, bindFunTerm,
      isClosedTargetTerm, emptyFormulaAssign, bindPredTarget, assign]
  refine ⟨assign, hmatch, rfl, rfl, fun U M ρ ↦ ?_⟩
  simp [schemeQuant, targetQuant, natMode]

end Papers.arxiv_2304_08391
