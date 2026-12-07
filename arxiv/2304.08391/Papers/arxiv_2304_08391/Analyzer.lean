module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Reimplementing Mizar in
   Rust", arXiv:2304.08391v1, https://arxiv.org/abs/2304.08391. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Papers.arxiv_2304_08391.Syntax

import Mathlib.Tactic.Linarith

/-!
# Mizar Analyzer Natural Deduction Skeleton Rules and Soundness

This module formalizes Section 4 of Mario Carneiro, *Reimplementing Mizar in Rust*
(`arXiv:2304.08391v1`, `main.tex:403-444`), covering:
1. Bound-level scoping (`TermBoundWithin`, `TermNoFreeBound`), bound-level shifting
   (`shiftBoundTerm`), and depth-aware substitution of the outermost de Bruijn level
   (`instBound0TermAt`, `instBound0Formula`) by a term with no free bound variables (possibly
   containing internal binders) or a fresh local constant `c_k`, together with its semantic
   substitution lemma (`evalFormula_instBound0`, `main.tex:325-326`).
2. Local constant freshness invariance (`evalFormula_setConst_of_fresh`), justifying Mizar's
   introduction of fresh constants in `let`, `consider`, `given`, and `reconsider`
   (`main.tex:326`, `main.tex:429-435`).
3. All eight analyzer natural-deduction skeleton steps (`let`, supertyping `let`, `assume`,
   `thus`, `take`, `consider`, `given`, `reconsider` introducing `c_k = t` and `c_k : T`, and
   both `suppose` and `case` forms of `per cases`) packaged as a `Cslib.Logic.InferenceSystem`
   (`main.tex:368`, `main.tex:426-443`).
4. Soundness of the analyzer skeleton (`analyzerDerivation_sound`) relative to any sound checker
   oracle (`main.tex:168`, `main.tex:426-443`), plus worked derivations and non-vacuity witnesses on
   `zfCoreModel` (`or_by_assume_not_derivable`, `analyzer_nonvacuity_zf`,
   `take_fraenkel_nonvacuity`, `reconsider_nonvacuity_zf`, `main.tex:271`, `main.tex:432`,
   `main.tex:435`).

## Main definitions

- `Papers.arxiv_2304_08391.mkDisjList`: iterated desugared disjunction `⋁ᵢ Aᵢ`.
- `Papers.arxiv_2304_08391.TermBoundWithin`, `TermNoFreeBound`, `shiftBoundTerm`: bound-level
  scoping and shifting under internal binders.
- `Papers.arxiv_2304_08391.instBound0TermAt`, `instBound0Formula`: instantiate outermost de Bruijn
  level `b₀` with a term `s` (shifting `s` under internal binders) and shift `b_{i+1} ↦ b_i`.
- `Papers.arxiv_2304_08391.AnalyzerState`, `AnalyzerDerivation`, `AnalyzerTag`: analyzer
  proof states and skeleton derivation trees instantiated as a `Cslib.Logic.InferenceSystem`.

## Main results

- `Papers.arxiv_2304_08391.evalFormula_instBound0`: semantic soundness of outermost de Bruijn
  level instantiation (`main.tex:325`).
- `Papers.arxiv_2304_08391.evalFormula_setConst_of_fresh`: fresh local constant update
  preserves truth of formulas not mentioning that constant (`main.tex:326`).
- `Papers.arxiv_2304_08391.analyzerDerivation_sound`: soundness of all analyzer skeleton rules
  (`main.tex:428-443`).
- `Papers.arxiv_2304_08391.or_by_assume_not_derivable`, `take_fraenkel_nonvacuity`,
  `reconsider_nonvacuity_zf`: worked derivations and non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2304_08391

universe u

/-! ### Disjunction lists, closed terms, and constant freshness -/

/-- Desugared `n`-ary disjunction `⋁ᵢ Aᵢ` built from `mkOr` and `¬⊤`. -/
@[expose]
public def mkDisjList : List Formula → Formula
  | [] => .neg .top
  | [φ] => φ
  | φ :: ψ :: rest => mkOr φ (mkDisjList (ψ :: rest))

/-- Semantics of `mkDisjList`: holds iff some disjunct in the list holds. -/
public theorem evalFormula_mkDisjList {U : Type u} (M : CoreModel U) (ρ : Env U)
    (fs : List Formula) :
    evalFormula M ρ (mkDisjList fs) ↔ ∃ φ ∈ fs, evalFormula M ρ φ := by
  match fs with
  | [] => simp [mkDisjList]
  | [φ] => simp [mkDisjList]
  | φ :: ψ :: rest =>
    rw [mkDisjList, evalFormula_mkOr, evalFormula_mkDisjList M ρ (ψ :: rest)]
    simp only [List.mem_cons, exists_eq_or_imp]

/-- Update a single local constant `c_k` in an environment `ρ` without touching `ρ.bound`. -/
@[expose]
public def Env.setConst {U : Type u} (ρ : Env U) (k : ℕ) (x : U) : Env U :=
  { ρ with const := fun j ↦ if j = k then x else ρ.const j }

/-- Looking up constant `k` after `setConst k x` yields `x`. -/
public theorem Env.lookup_setConst_self {U : Type u} (M : CoreModel U) (ρ : Env U)
    (k : ℕ) (x : U) :
    (ρ.setConst k x).lookup M .const k = x :=
  show (ρ.setConst k x).lookup M .const k = x from by simp [Env.setConst]

/-- Looking up a different constant `j ≠ k` after `setConst k x` is unchanged. -/
public theorem Env.lookup_setConst_ne {U : Type u} (M : CoreModel U) (ρ : Env U)
    {j k : ℕ} (h : j ≠ k) (x : U) :
    (ρ.setConst k x).lookup M .const j = ρ.lookup M .const j :=
  show (ρ.setConst k x).lookup M .const j = ρ.lookup M .const j from by simp [Env.setConst, h]

/-- `setConst` commutes with `pushBound`. -/
public theorem Env.setConst_pushBound {U : Type u} (ρ : Env U) (k : ℕ) (x y : U) :
    (ρ.setConst k x).pushBound y = (ρ.pushBound y).setConst k x := rfl

mutual
  /-- Predicate asserting term `t` contains no bound variables (`VarKind.bound`). -/
  public def TermNoBound : Term → Prop
    | .var .bound _ => False
    | .var _ _ | .numeral _ => True
    | .functor _ _ args => TermsNoBound args
    | .privFunctor _ _ body => TermNoBound body
    | .choice τ => TypeNoBound τ
    | .fraenkel body binders guard => FraenkelNoBound body binders guard
  termination_by t => sizeOf t
  /-- List version of `TermNoBound`. -/
  public def TermsNoBound : List Term → Prop
    | [] => True
    | t :: ts => TermNoBound t ∧ TermsNoBound ts
  termination_by ts => sizeOf ts
  /-- Fraenkel version of `TermNoBound`. -/
  public def FraenkelNoBound (body : Term) : List MizarType → Formula → Prop
    | [], guard => FormulaNoBound guard ∧ TermNoBound body
    | _ :: _, _ => False
  termination_by binders guard => sizeOf body + sizeOf binders + sizeOf guard
  /-- Attribute version of `TermNoBound`. -/
  public def AttrNoBound : Attr → Prop
    | .mk _ _ args => TermsNoBound args
  termination_by χ => sizeOf χ
  /-- Attribute-list version of `TermNoBound`. -/
  public def AttrsNoBound : List Attr → Prop
    | [] => True
    | χ :: χs => AttrNoBound χ ∧ AttrsNoBound χs
  termination_by χs => sizeOf χs
  /-- Type version of `TermNoBound`. -/
  public def TypeNoBound : MizarType → Prop
    | .mk attrs _ _ args => AttrsNoBound attrs ∧ TermsNoBound args
  termination_by τ => sizeOf τ
  /-- Formula version of `TermNoBound`. -/
  public def FormulaNoBound : Formula → Prop
    | .top => True
    | .neg φ => FormulaNoBound φ
    | .conj cs => FormulasNoBound cs
    | .flexConj _ _ _ | .forall_ _ _ => False
    | .pred _ _ args => TermsNoBound args
    | .privPred _ _ body => FormulaNoBound body
    | .isAttr t χ => TermNoBound t ∧ AttrNoBound χ
    | .qual t τ => TermNoBound t ∧ TypeNoBound τ
  termination_by φ => sizeOf φ
  /-- Formula-list version of `FormulaNoBound`. -/
  public def FormulasNoBound : List Formula → Prop
    | [] => True
    | φ :: rest => FormulaNoBound φ ∧ FormulasNoBound rest
  termination_by cs => sizeOf cs
end

mutual
  /-- Predicate asserting every free bound variable in `t` has de Bruijn level `< d`. -/
  public def TermBoundWithin (d : ℕ) : Term → Prop
    | .var .bound j => j < d
    | .var _ _ | .numeral _ => True
    | .functor _ _ args => TermsBoundWithin d args
    | .privFunctor _ _ body => TermBoundWithin d body
    | .choice τ => TypeBoundWithin d τ
    | .fraenkel body binders guard => FraenkelBoundWithin d body binders guard
  termination_by t => sizeOf t
  /-- List version of `TermBoundWithin`. -/
  public def TermsBoundWithin (d : ℕ) : List Term → Prop
    | [] => True
    | t :: ts => TermBoundWithin d t ∧ TermsBoundWithin d ts
  termination_by ts => sizeOf ts
  /-- Fraenkel version of `TermBoundWithin`: each binder introduces one bound level. -/
  public def FraenkelBoundWithin (d : ℕ) (body : Term) : List MizarType → Formula → Prop
    | [], guard => FormulaBoundWithin d guard ∧ TermBoundWithin d body
    | τ :: rest, guard => TypeBoundWithin d τ ∧ FraenkelBoundWithin (d + 1) body rest guard
  termination_by binders guard => sizeOf body + sizeOf binders + sizeOf guard
  /-- Attribute version of `TermBoundWithin`. -/
  public def AttrBoundWithin (d : ℕ) : Attr → Prop
    | .mk _ _ args => TermsBoundWithin d args
  termination_by χ => sizeOf χ
  /-- Attribute-list version of `TermBoundWithin`. -/
  public def AttrsBoundWithin (d : ℕ) : List Attr → Prop
    | [] => True
    | χ :: χs => AttrBoundWithin d χ ∧ AttrsBoundWithin d χs
  termination_by χs => sizeOf χs
  /-- Type version of `TermBoundWithin`. -/
  public def TypeBoundWithin (d : ℕ) : MizarType → Prop
    | .mk attrs _ _ args => AttrsBoundWithin d attrs ∧ TermsBoundWithin d args
  termination_by τ => sizeOf τ
  /-- Formula version of `TermBoundWithin`. -/
  public def FormulaBoundWithin (d : ℕ) : Formula → Prop
    | .top => True
    | .neg φ => FormulaBoundWithin d φ
    | .conj cs => FormulasBoundWithin d cs
    | .flexConj l u φ =>
      TermBoundWithin d l ∧ TermBoundWithin d u ∧ FormulaBoundWithin (d + 1) φ
    | .forall_ τ φ => TypeBoundWithin d τ ∧ FormulaBoundWithin (d + 1) φ
    | .pred _ _ args => TermsBoundWithin d args
    | .privPred _ _ body => FormulaBoundWithin d body
    | .isAttr t χ => TermBoundWithin d t ∧ AttrBoundWithin d χ
    | .qual t τ => TermBoundWithin d t ∧ TypeBoundWithin d τ
  termination_by φ => sizeOf φ
  /-- Formula-list version of `FormulaBoundWithin`. -/
  public def FormulasBoundWithin (d : ℕ) : List Formula → Prop
    | [] => True
    | φ :: rest => FormulaBoundWithin d φ ∧ FormulasBoundWithin d rest
  termination_by cs => sizeOf cs
end

/-- Predicate asserting term `t` has no free bound variables (internal binders are allowed). -/
@[expose]
public def TermNoFreeBound (t : Term) : Prop :=
  TermBoundWithin 0 t

/-- Numerals contain no free bound variables. -/
@[simp]
public theorem termNoFreeBound_numeral (n : ℕ) : TermNoFreeBound (.numeral n) := by
  simp [TermNoFreeBound, TermBoundWithin]

mutual
  private theorem termNoBound_to_boundWithin (d : ℕ) : (t : Term) → TermNoBound t →
      TermBoundWithin d t
    | .var .bound _, h => by simp [TermNoBound] at h
    | .var .locus _, _ | .var .const _, _ | .var .infConst _, _ | .var .equivClass _, _
    | .numeral _, _ => by simp [TermBoundWithin]
    | .functor _ _ args, h => by
      simp only [TermNoBound, TermBoundWithin] at h ⊢; exact termsNoBound_to_boundWithin d args h
    | .privFunctor _ _ body, h => by
      simp only [TermNoBound, TermBoundWithin] at h ⊢; exact termNoBound_to_boundWithin d body h
    | .choice τ, h => by
      simp only [TermNoBound, TermBoundWithin] at h ⊢; exact typeNoBound_to_boundWithin d τ h
    | .fraenkel body binders guard, h => by
      simp only [TermNoBound, TermBoundWithin] at h ⊢
      exact fraenkelNoBound_to_boundWithin d body binders guard h
  termination_by t _ => sizeOf t
  private theorem termsNoBound_to_boundWithin (d : ℕ) : (ts : List Term) → TermsNoBound ts →
      TermsBoundWithin d ts
    | [], _ => by simp [TermsBoundWithin]
    | t :: ts, h => by
      simp only [TermsNoBound, TermsBoundWithin] at h ⊢
      exact ⟨termNoBound_to_boundWithin d t h.1, termsNoBound_to_boundWithin d ts h.2⟩
  termination_by ts _ => sizeOf ts
  private theorem fraenkelNoBound_to_boundWithin (d : ℕ) (body : Term) :
      (binders : List MizarType) → (guard : Formula) →
      FraenkelNoBound body binders guard → FraenkelBoundWithin d body binders guard
    | [], guard, h => by
      simp only [FraenkelNoBound, FraenkelBoundWithin] at h ⊢
      exact ⟨formulaNoBound_to_boundWithin d guard h.1, termNoBound_to_boundWithin d body h.2⟩
    | _ :: _, _, h => by simp [FraenkelNoBound] at h
  termination_by binders guard _ => sizeOf body + sizeOf binders + sizeOf guard
  private theorem attrNoBound_to_boundWithin (d : ℕ) : (χ : Attr) → AttrNoBound χ →
      AttrBoundWithin d χ
    | .mk _ _ args, h => by
      simp only [AttrNoBound, AttrBoundWithin] at h ⊢; exact termsNoBound_to_boundWithin d args h
  termination_by χ _ => sizeOf χ
  private theorem attrsNoBound_to_boundWithin (d : ℕ) : (χs : List Attr) → AttrsNoBound χs →
      AttrsBoundWithin d χs
    | [], _ => by simp [AttrsBoundWithin]
    | χ :: χs, h => by
      simp only [AttrsNoBound, AttrsBoundWithin] at h ⊢
      exact ⟨attrNoBound_to_boundWithin d χ h.1, attrsNoBound_to_boundWithin d χs h.2⟩
  termination_by χs _ => sizeOf χs
  private theorem typeNoBound_to_boundWithin (d : ℕ) : (τ : MizarType) → TypeNoBound τ →
      TypeBoundWithin d τ
    | .mk attrs _ _ args, h => by
      simp only [TypeNoBound, TypeBoundWithin] at h ⊢
      exact ⟨attrsNoBound_to_boundWithin d attrs h.1, termsNoBound_to_boundWithin d args h.2⟩
  termination_by τ _ => sizeOf τ
  private theorem formulaNoBound_to_boundWithin (d : ℕ) : (φ : Formula) → FormulaNoBound φ →
      FormulaBoundWithin d φ
    | .top, _ => by simp [FormulaBoundWithin]
    | .neg φ, h => by
      simp only [FormulaNoBound, FormulaBoundWithin] at h ⊢
      exact formulaNoBound_to_boundWithin d φ h
    | .conj cs, h => by
      simp only [FormulaNoBound, FormulaBoundWithin] at h ⊢
      exact formulasNoBound_to_boundWithin d cs h
    | .flexConj _ _ _, h | .forall_ _ _, h => by simp [FormulaNoBound] at h
    | .pred _ _ args, h => by
      simp only [FormulaNoBound, FormulaBoundWithin] at h ⊢
      exact termsNoBound_to_boundWithin d args h
    | .privPred _ _ body, h => by
      simp only [FormulaNoBound, FormulaBoundWithin] at h ⊢
      exact formulaNoBound_to_boundWithin d body h
    | .isAttr t χ, h => by
      simp only [FormulaNoBound, FormulaBoundWithin] at h ⊢
      exact ⟨termNoBound_to_boundWithin d t h.1, attrNoBound_to_boundWithin d χ h.2⟩
    | .qual t τ, h => by
      simp only [FormulaNoBound, FormulaBoundWithin] at h ⊢
      exact ⟨termNoBound_to_boundWithin d t h.1, typeNoBound_to_boundWithin d τ h.2⟩
  termination_by φ _ => sizeOf φ
  private theorem formulasNoBound_to_boundWithin (d : ℕ) : (cs : List Formula) →
      FormulasNoBound cs → FormulasBoundWithin d cs
    | [], _ => by simp [FormulasBoundWithin]
    | φ :: rest, h => by
      simp only [FormulasNoBound, FormulasBoundWithin] at h ⊢
      exact ⟨formulaNoBound_to_boundWithin d φ h.1, formulasNoBound_to_boundWithin d rest h.2⟩
  termination_by cs _ => sizeOf cs
end

/-- Any term with no bound variables at all also has no free bound variables. -/
public theorem TermNoBound.to_noFreeBound {t : Term} (h : TermNoBound t) : TermNoFreeBound t :=
  termNoBound_to_boundWithin 0 t h

mutual
  /-- Term `t` does not mention local constant `c_k`. -/
  public def TermConstFresh (k : ℕ) : Term → Prop
    | .var .const j => j ≠ k
    | .var _ _ | .numeral _ => True
    | .functor _ _ args => TermsConstFresh k args
    | .privFunctor _ _ body => TermConstFresh k body
    | .choice τ => TypeConstFresh k τ
    | .fraenkel body binders guard => FraenkelConstFresh k body binders guard
  termination_by t => sizeOf t
  /-- List version of `TermConstFresh`. -/
  public def TermsConstFresh (k : ℕ) : List Term → Prop
    | [] => True
    | t :: ts => TermConstFresh k t ∧ TermsConstFresh k ts
  termination_by ts => sizeOf ts
  /-- Fraenkel version of `TermConstFresh`. -/
  public def FraenkelConstFresh (k : ℕ) (body : Term) : List MizarType → Formula → Prop
    | [], guard => FormulaConstFresh k guard ∧ TermConstFresh k body
    | τ :: rest, guard => TypeConstFresh k τ ∧ FraenkelConstFresh k body rest guard
  termination_by binders guard => sizeOf body + sizeOf binders + sizeOf guard
  /-- Attribute version of `TermConstFresh`. -/
  public def AttrConstFresh (k : ℕ) : Attr → Prop
    | .mk _ _ args => TermsConstFresh k args
  termination_by χ => sizeOf χ
  /-- Attribute-list version of `TermConstFresh`. -/
  public def AttrsConstFresh (k : ℕ) : List Attr → Prop
    | [] => True
    | χ :: χs => AttrConstFresh k χ ∧ AttrsConstFresh k χs
  termination_by χs => sizeOf χs
  /-- Type version of `TermConstFresh`. -/
  public def TypeConstFresh (k : ℕ) : MizarType → Prop
    | .mk attrs _ _ args => AttrsConstFresh k attrs ∧ TermsConstFresh k args
  termination_by τ => sizeOf τ
  /-- Formula `φ` does not mention local constant `c_k`. -/
  public def FormulaConstFresh (k : ℕ) : Formula → Prop
    | .top => True
    | .neg φ => FormulaConstFresh k φ
    | .conj cs => FormulasConstFresh k cs
    | .flexConj l u φ => TermConstFresh k l ∧ TermConstFresh k u ∧ FormulaConstFresh k φ
    | .forall_ τ φ => TypeConstFresh k τ ∧ FormulaConstFresh k φ
    | .pred _ _ args => TermsConstFresh k args
    | .privPred _ _ body => FormulaConstFresh k body
    | .isAttr t χ => TermConstFresh k t ∧ AttrConstFresh k χ
    | .qual t τ => TermConstFresh k t ∧ TypeConstFresh k τ
  termination_by φ => sizeOf φ
  /-- Formula-list version of `FormulaConstFresh`. -/
  public def FormulasConstFresh (k : ℕ) : List Formula → Prop
    | [] => True
    | φ :: rest => FormulaConstFresh k φ ∧ FormulasConstFresh k rest
  termination_by cs => sizeOf cs
end

/-! ### Semantic invariance under bound-stack replacement (for `TermNoBound`) -/

mutual
  /-- A term with no bound variables evaluates identically under any bound stack. -/
  public theorem evalTerm_bound_irrel {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs₁ bs₂ : List U) : (t : Term) → TermNoBound t →
      evalTerm M { ρ with bound := bs₁ } t = evalTerm M { ρ with bound := bs₂ } t
    | .var .bound _, h => by simp [TermNoBound] at h
    | .var .locus _, _ | .var .const _, _ | .var .infConst _, _ | .var .equivClass _, _
    | .numeral _, _ => by simp
    | .functor _ _ args, h => by
      simp only [TermNoBound] at h; simp only [evalTerm_functor]
      exact congrArg _ (evalTerms_bound_irrel M ρ bs₁ bs₂ args h)
    | .privFunctor _ _ body, h => by
      simp only [TermNoBound] at h; simp only [evalTerm_privFunctor]
      exact evalTerm_bound_irrel M ρ bs₁ bs₂ body h
    | .choice τ, h => by
      simp only [TermNoBound] at h; simp only [evalTerm_choice]
      exact congrArg _ (funext fun x ↦ propext (evalType_bound_irrel M ρ bs₁ bs₂ τ h x))
    | .fraenkel body [] guard, h => by
      simp only [TermNoBound, FraenkelNoBound] at h; simp only [evalTerm_fraenkel]
      congr 1; funext y; simp only [evalFraenkelMem_nil]
      exact propext (and_congr (evalFormula_bound_irrel M ρ bs₁ bs₂ guard h.1)
        (by rw [evalTerm_bound_irrel M ρ bs₁ bs₂ body h.2]))
    | .fraenkel _ (_ :: _) _, h => by simp [TermNoBound, FraenkelNoBound] at h
  termination_by t _ => sizeOf t
  private theorem evalTerms_bound_irrel {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs₁ bs₂ : List U) : (ts : List Term) → TermsNoBound ts →
      evalTerms M { ρ with bound := bs₁ } ts = evalTerms M { ρ with bound := bs₂ } ts
    | [], _ => by simp
    | t :: ts, h => by
      simp only [TermsNoBound] at h
      simp only [evalTerms_cons, evalTerm_bound_irrel M ρ bs₁ bs₂ t h.1,
        evalTerms_bound_irrel M ρ bs₁ bs₂ ts h.2]
  termination_by ts _ => sizeOf ts
  private theorem evalAttr_bound_irrel {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs₁ bs₂ : List U) : (χ : Attr) → AttrNoBound χ → ∀ x : U,
      evalAttr M { ρ with bound := bs₁ } χ x ↔ evalAttr M { ρ with bound := bs₂ } χ x
    | .mk true _ args, h, _ => by
      simp only [AttrNoBound] at h
      simp only [evalAttr_pos, evalTerms_bound_irrel M ρ bs₁ bs₂ args h]
    | .mk false _ args, h, _ => by
      simp only [AttrNoBound] at h
      simp only [evalAttr_neg, evalTerms_bound_irrel M ρ bs₁ bs₂ args h]
  termination_by χ _ _ => sizeOf χ
  private theorem evalAttrs_bound_irrel {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs₁ bs₂ : List U) : (χs : List Attr) → AttrsNoBound χs → ∀ x : U,
      evalAttrs M { ρ with bound := bs₁ } χs x ↔ evalAttrs M { ρ with bound := bs₂ } χs x
    | [], _, _ => by simp
    | χ :: χs, h, x => by
      simp only [AttrsNoBound] at h; simp only [evalAttrs_cons]
      exact and_congr (evalAttr_bound_irrel M ρ bs₁ bs₂ χ h.1 x)
        (evalAttrs_bound_irrel M ρ bs₁ bs₂ χs h.2 x)
  termination_by χs _ _ => sizeOf χs
  private theorem evalType_bound_irrel {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs₁ bs₂ : List U) : (τ : MizarType) → TypeNoBound τ → ∀ x : U,
      evalType M { ρ with bound := bs₁ } τ x ↔ evalType M { ρ with bound := bs₂ } τ x
    | .mk attrs _ _ args, h, x => by
      simp only [TypeNoBound] at h
      simp only [evalType_mk, evalTerms_bound_irrel M ρ bs₁ bs₂ args h.2]
      exact and_congr (evalAttrs_bound_irrel M ρ bs₁ bs₂ attrs h.1 x) Iff.rfl
  termination_by τ _ _ => sizeOf τ
  private theorem evalFormula_bound_irrel {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs₁ bs₂ : List U) : (φ : Formula) → FormulaNoBound φ →
      (evalFormula M { ρ with bound := bs₁ } φ ↔ evalFormula M { ρ with bound := bs₂ } φ)
    | .top, _ => by simp
    | .neg ψ, h => by
      simp only [FormulaNoBound] at h; simp only [evalFormula_neg]
      exact not_congr (evalFormula_bound_irrel M ρ bs₁ bs₂ ψ h)
    | .conj cs, h => by
      simp only [FormulaNoBound] at h; simp only [evalFormula_conj]
      exact evalFormulas_bound_irrel M ρ bs₁ bs₂ cs h
    | .flexConj _ _ _, h | .forall_ _ _, h => by simp [FormulaNoBound] at h
    | .pred _ _ args, h => by
      simp only [FormulaNoBound] at h
      simp only [evalFormula_pred, evalTerms_bound_irrel M ρ bs₁ bs₂ args h]
    | .privPred _ _ body, h => by
      simp only [FormulaNoBound] at h; simp only [evalFormula_privPred]
      exact evalFormula_bound_irrel M ρ bs₁ bs₂ body h
    | .isAttr t χ, h => by
      simp only [FormulaNoBound] at h
      simp only [evalFormula_isAttr, evalTerm_bound_irrel M ρ bs₁ bs₂ t h.1]
      exact evalAttr_bound_irrel M ρ bs₁ bs₂ χ h.2 _
    | .qual t τ, h => by
      simp only [FormulaNoBound] at h
      simp only [evalFormula_qual, evalTerm_bound_irrel M ρ bs₁ bs₂ t h.1]
      exact evalType_bound_irrel M ρ bs₁ bs₂ τ h.2 _
  termination_by φ _ => sizeOf φ
  private theorem evalFormulas_bound_irrel {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs₁ bs₂ : List U) : (cs : List Formula) → FormulasNoBound cs →
      (evalFormulas M { ρ with bound := bs₁ } cs ↔
        evalFormulas M { ρ with bound := bs₂ } cs)
    | [], _ => by simp
    | φ :: rest, h => by
      simp only [FormulasNoBound] at h; simp only [evalFormulas_cons]
      exact and_congr (evalFormula_bound_irrel M ρ bs₁ bs₂ φ h.1)
        (evalFormulas_bound_irrel M ρ bs₁ bs₂ rest h.2)
  termination_by cs _ => sizeOf cs
end

/-! ### Fresh local constant invariance (`main.tex:326`) -/

mutual
  /-- Updating a fresh local constant `c_k` leaves `evalTerm` unchanged. -/
  public theorem evalTerm_setConst_of_fresh {U : Type u} (M : CoreModel U) (ρ : Env U)
      (k : ℕ) (x : U) (t : Term) (ht : TermConstFresh k t) :
      evalTerm M (ρ.setConst k x) t = evalTerm M ρ t :=
    match t, ht with
    | .var .const j, h => by
      simp only [TermConstFresh] at h; simp only [evalTerm_var, Env.lookup_setConst_ne M ρ h x]
    | .var .locus _, _ | .var .bound _, _ | .var .infConst _, _
    | .var .equivClass _, _ => by simp [Env.setConst]
    | .numeral _, _ => by simp
    | .functor _ _ args, h => by
      simp only [TermConstFresh] at h; simp only [evalTerm_functor]
      exact congrArg _ (evalTerms_setConst_of_fresh M ρ k x args h)
    | .privFunctor _ _ body, h => by
      simp only [TermConstFresh] at h; simp only [evalTerm_privFunctor]
      exact evalTerm_setConst_of_fresh M ρ k x body h
    | .choice τ, h => by
      simp only [TermConstFresh] at h; simp only [evalTerm_choice]
      exact congrArg _ (funext fun y ↦ propext (evalType_setConst_of_fresh M ρ k x τ h y))
    | .fraenkel body binders guard, h => by
      simp only [TermConstFresh] at h; simp only [evalTerm_fraenkel]
      exact congrArg _ (funext fun y ↦
        propext (evalFraenkelMem_setConst_of_fresh M ρ k x body binders guard h y))
  termination_by sizeOf t
  private theorem evalTerms_setConst_of_fresh {U : Type u} (M : CoreModel U) (ρ : Env U)
      (k : ℕ) (x : U) : (ts : List Term) → TermsConstFresh k ts →
      evalTerms M (ρ.setConst k x) ts = evalTerms M ρ ts
    | [], _ => by simp
    | t :: ts, h => by
      simp only [TermsConstFresh] at h; simp only [evalTerms_cons]
      rw [evalTerm_setConst_of_fresh M ρ k x t h.1, evalTerms_setConst_of_fresh M ρ k x ts h.2]
  termination_by ts _ => sizeOf ts
  private theorem evalFraenkelMem_setConst_of_fresh {U : Type u} (M : CoreModel U) (ρ : Env U)
      (k : ℕ) (x : U) (body : Term) : (binders : List MizarType) → (guard : Formula) →
      FraenkelConstFresh k body binders guard → ∀ y : U,
      evalFraenkelMem M (ρ.setConst k x) body binders guard y ↔
        evalFraenkelMem M ρ body binders guard y
    | [], guard, h, y => by
      simp only [FraenkelConstFresh] at h
      simp only [evalFraenkelMem_nil, evalTerm_setConst_of_fresh M ρ k x body h.2]
      exact and_congr (evalFormula_setConst_of_fresh M ρ k x guard h.1) Iff.rfl
    | τ :: rest, guard, h, y => by
      simp only [FraenkelConstFresh] at h; simp only [evalFraenkelMem_cons]
      refine exists_congr fun z ↦ and_congr (evalType_setConst_of_fresh M ρ k x τ h.1 z) ?_
      rw [Env.setConst_pushBound]
      exact evalFraenkelMem_setConst_of_fresh M (ρ.pushBound z) k x body rest guard h.2 y
  termination_by binders guard _ _ => sizeOf body + sizeOf binders + sizeOf guard
  private theorem evalAttr_setConst_of_fresh {U : Type u} (M : CoreModel U) (ρ : Env U)
      (k : ℕ) (x : U) : (χ : Attr) → AttrConstFresh k χ → ∀ y : U,
      evalAttr M (ρ.setConst k x) χ y ↔ evalAttr M ρ χ y
    | .mk true _ args, h, _ => by
      simp only [AttrConstFresh] at h
      simp only [evalAttr_pos, evalTerms_setConst_of_fresh M ρ k x args h]
    | .mk false _ args, h, _ => by
      simp only [AttrConstFresh] at h
      simp only [evalAttr_neg, evalTerms_setConst_of_fresh M ρ k x args h]
  termination_by χ _ _ => sizeOf χ
  private theorem evalAttrs_setConst_of_fresh {U : Type u} (M : CoreModel U) (ρ : Env U)
      (k : ℕ) (x : U) : (χs : List Attr) → AttrsConstFresh k χs → ∀ y : U,
      evalAttrs M (ρ.setConst k x) χs y ↔ evalAttrs M ρ χs y
    | [], _, _ => by simp
    | χ :: χs, h, y => by
      simp only [AttrsConstFresh] at h; simp only [evalAttrs_cons]
      exact and_congr (evalAttr_setConst_of_fresh M ρ k x χ h.1 y)
        (evalAttrs_setConst_of_fresh M ρ k x χs h.2 y)
  termination_by χs _ _ => sizeOf χs
  private theorem evalType_setConst_of_fresh {U : Type u} (M : CoreModel U) (ρ : Env U)
      (k : ℕ) (x : U) : (τ : MizarType) → TypeConstFresh k τ → ∀ y : U,
      evalType M (ρ.setConst k x) τ y ↔ evalType M ρ τ y
    | .mk attrs _ _ args, h, y => by
      simp only [TypeConstFresh] at h
      simp only [evalType_mk, evalTerms_setConst_of_fresh M ρ k x args h.2]
      exact and_congr (evalAttrs_setConst_of_fresh M ρ k x attrs h.1 y) Iff.rfl
  termination_by τ _ _ => sizeOf τ
  /-- Updating a fresh local constant `c_k` leaves `evalFormula` unchanged (`main.tex:326`). -/
  public theorem evalFormula_setConst_of_fresh {U : Type u} (M : CoreModel U) (ρ : Env U)
      (k : ℕ) (x : U) (φ : Formula) (hφ : FormulaConstFresh k φ) :
      evalFormula M (ρ.setConst k x) φ ↔ evalFormula M ρ φ :=
    match φ, hφ with
    | .top, _ => by simp
    | .neg ψ, h => by
      simp only [FormulaConstFresh] at h; simp only [evalFormula_neg]
      exact not_congr (evalFormula_setConst_of_fresh M ρ k x ψ h)
    | .conj cs, h => by
      simp only [FormulaConstFresh] at h; simp only [evalFormula_conj]
      exact evalFormulas_setConst_of_fresh M ρ k x cs h
    | .flexConj l u ψ, h => by
      simp only [FormulaConstFresh] at h
      simp only [evalFormula_flexConj, evalTerm_setConst_of_fresh M ρ k x l h.1,
        evalTerm_setConst_of_fresh M ρ k x u h.2.1]
      refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
      rw [Env.setConst_pushBound]
      exact evalFormula_setConst_of_fresh M (ρ.pushBound (M.ofNat n)) k x ψ h.2.2
    | .forall_ τ ψ, h => by
      simp only [FormulaConstFresh] at h; simp only [evalFormula_forall]
      refine forall_congr' fun z ↦ imp_congr (evalType_setConst_of_fresh M ρ k x τ h.1 z) ?_
      rw [Env.setConst_pushBound]
      exact evalFormula_setConst_of_fresh M (ρ.pushBound z) k x ψ h.2
    | .pred _ _ args, h => by
      simp only [FormulaConstFresh] at h
      simp only [evalFormula_pred, evalTerms_setConst_of_fresh M ρ k x args h]
    | .privPred _ _ body, h => by
      simp only [FormulaConstFresh] at h; simp only [evalFormula_privPred]
      exact evalFormula_setConst_of_fresh M ρ k x body h
    | .isAttr t χ, h => by
      simp only [FormulaConstFresh] at h
      simp only [evalFormula_isAttr, evalTerm_setConst_of_fresh M ρ k x t h.1]
      exact evalAttr_setConst_of_fresh M ρ k x χ h.2 _
    | .qual t τ, h => by
      simp only [FormulaConstFresh] at h
      simp only [evalFormula_qual, evalTerm_setConst_of_fresh M ρ k x t h.1]
      exact evalType_setConst_of_fresh M ρ k x τ h.2 _
  termination_by sizeOf φ
  private theorem evalFormulas_setConst_of_fresh {U : Type u} (M : CoreModel U) (ρ : Env U)
      (k : ℕ) (x : U) : (cs : List Formula) → FormulasConstFresh k cs →
      (evalFormulas M (ρ.setConst k x) cs ↔ evalFormulas M ρ cs)
    | [], _ => by simp
    | φ :: rest, h => by
      simp only [FormulasConstFresh] at h; simp only [evalFormulas_cons]
      exact and_congr (evalFormula_setConst_of_fresh M ρ k x φ h.1)
        (evalFormulas_setConst_of_fresh M ρ k x rest h.2)
  termination_by cs _ => sizeOf cs
end

/-! ### Bound-level shifting `shiftBound` and instantiation `instBound0` (`main.tex:325`) -/

mutual
  /-- Shift every bound variable level `b_j` in term `t` up by `d` (`b_j ↦ b_{j + d}`). -/
  public def shiftBoundTerm (d : ℕ) : Term → Term
    | .var .bound j => .var .bound (j + d)
    | .var k i => .var k i
    | .numeral n => .numeral n
    | .functor k id args => .functor k id (shiftBoundTerms d args)
    | .privFunctor id args body =>
      .privFunctor id (shiftBoundTerms d args) (shiftBoundTerm d body)
    | .choice τ => .choice (shiftBoundType d τ)
    | .fraenkel body binders guard =>
      .fraenkel (shiftBoundTerm d body) (shiftBoundTypes d binders) (shiftBoundFormula d guard)
  termination_by t => sizeOf t
  /-- List version of `shiftBoundTerm`. -/
  public def shiftBoundTerms (d : ℕ) : List Term → List Term
    | [] => []
    | t :: ts => shiftBoundTerm d t :: shiftBoundTerms d ts
  termination_by ts => sizeOf ts
  /-- Type-list version of `shiftBoundType`. -/
  public def shiftBoundTypes (d : ℕ) : List MizarType → List MizarType
    | [] => []
    | τ :: τs => shiftBoundType d τ :: shiftBoundTypes d τs
  termination_by τs => sizeOf τs
  /-- Attribute version of `shiftBoundTerm`. -/
  public def shiftBoundAttr (d : ℕ) : Attr → Attr
    | .mk pos id args => .mk pos id (shiftBoundTerms d args)
  termination_by χ => sizeOf χ
  /-- Attribute-list version of `shiftBoundAttr`. -/
  public def shiftBoundAttrs (d : ℕ) : List Attr → List Attr
    | [] => []
    | χ :: χs => shiftBoundAttr d χ :: shiftBoundAttrs d χs
  termination_by χs => sizeOf χs
  /-- Type version of `shiftBoundTerm`. -/
  public def shiftBoundType (d : ℕ) : MizarType → MizarType
    | .mk attrs k id args => .mk (shiftBoundAttrs d attrs) k id (shiftBoundTerms d args)
  termination_by τ => sizeOf τ
  /-- Formula version of `shiftBoundTerm`. -/
  public def shiftBoundFormula (d : ℕ) : Formula → Formula
    | .top => .top
    | .neg φ => .neg (shiftBoundFormula d φ)
    | .conj cs => .conj (shiftBoundFormulas d cs)
    | .flexConj l u φ =>
      .flexConj (shiftBoundTerm d l) (shiftBoundTerm d u) (shiftBoundFormula d φ)
    | .forall_ τ φ => .forall_ (shiftBoundType d τ) (shiftBoundFormula d φ)
    | .pred k id args => .pred k id (shiftBoundTerms d args)
    | .privPred id args body =>
      .privPred id (shiftBoundTerms d args) (shiftBoundFormula d body)
    | .isAttr t χ => .isAttr (shiftBoundTerm d t) (shiftBoundAttr d χ)
    | .qual t τ => .qual (shiftBoundTerm d t) (shiftBoundType d τ)
  termination_by φ => sizeOf φ
  /-- Formula-list version of `shiftBoundFormula`. -/
  public def shiftBoundFormulas (d : ℕ) : List Formula → List Formula
    | [] => []
    | φ :: rest => shiftBoundFormula d φ :: shiftBoundFormulas d rest
  termination_by cs => sizeOf cs
end

mutual
  /-- Shifting bound levels by `0` leaves term `t` unchanged. -/
  @[simp] public theorem shiftBoundTerm_zero : (t : Term) → shiftBoundTerm 0 t = t
    | .var .bound _ | .var .locus _ | .var .const _ | .var .infConst _ | .var .equivClass _
    | .numeral _ => by simp [shiftBoundTerm]
    | .functor _ _ args => by simp [shiftBoundTerm, shiftBoundTerms_zero args]
    | .privFunctor _ args body => by
      simp [shiftBoundTerm, shiftBoundTerms_zero args, shiftBoundTerm_zero body]
    | .choice τ => by simp [shiftBoundTerm, shiftBoundType_zero τ]
    | .fraenkel body binders guard => by
      simp [shiftBoundTerm, shiftBoundTerm_zero body, shiftBoundTypes_zero binders,
        shiftBoundFormula_zero guard]
  termination_by t => sizeOf t
  /-- Shifting bound levels by `0` leaves term lists unchanged. -/
  @[simp] public theorem shiftBoundTerms_zero : (ts : List Term) → shiftBoundTerms 0 ts = ts
    | [] => by simp [shiftBoundTerms]
    | t :: ts => by simp [shiftBoundTerms, shiftBoundTerm_zero t, shiftBoundTerms_zero ts]
  termination_by ts => sizeOf ts
  /-- Shifting bound levels by `0` leaves type lists unchanged. -/
  @[simp] public theorem shiftBoundTypes_zero :
      (τs : List MizarType) → shiftBoundTypes 0 τs = τs
    | [] => by simp [shiftBoundTypes]
    | τ :: τs => by simp [shiftBoundTypes, shiftBoundType_zero τ, shiftBoundTypes_zero τs]
  termination_by τs => sizeOf τs
  /-- Shifting bound levels by `0` leaves attributes unchanged. -/
  @[simp] public theorem shiftBoundAttr_zero : (χ : Attr) → shiftBoundAttr 0 χ = χ
    | .mk _ _ args => by simp [shiftBoundAttr, shiftBoundTerms_zero args]
  termination_by χ => sizeOf χ
  /-- Shifting bound levels by `0` leaves attribute lists unchanged. -/
  @[simp] public theorem shiftBoundAttrs_zero : (χs : List Attr) → shiftBoundAttrs 0 χs = χs
    | [] => by simp [shiftBoundAttrs]
    | χ :: χs => by simp [shiftBoundAttrs, shiftBoundAttr_zero χ, shiftBoundAttrs_zero χs]
  termination_by χs => sizeOf χs
  /-- Shifting bound levels by `0` leaves types unchanged. -/
  @[simp] public theorem shiftBoundType_zero : (τ : MizarType) → shiftBoundType 0 τ = τ
    | .mk attrs _ _ args => by
      simp [shiftBoundType, shiftBoundAttrs_zero attrs, shiftBoundTerms_zero args]
  termination_by τ => sizeOf τ
  /-- Shifting bound levels by `0` leaves formulas unchanged. -/
  @[simp] public theorem shiftBoundFormula_zero : (φ : Formula) → shiftBoundFormula 0 φ = φ
    | .top => by simp [shiftBoundFormula]
    | .neg φ => by simp [shiftBoundFormula, shiftBoundFormula_zero φ]
    | .conj cs => by simp [shiftBoundFormula, shiftBoundFormulas_zero cs]
    | .flexConj l u φ => by
      simp [shiftBoundFormula, shiftBoundTerm_zero l, shiftBoundTerm_zero u,
        shiftBoundFormula_zero φ]
    | .forall_ τ φ => by
      simp [shiftBoundFormula, shiftBoundType_zero τ, shiftBoundFormula_zero φ]
    | .pred _ _ args => by simp [shiftBoundFormula, shiftBoundTerms_zero args]
    | .privPred _ args body => by
      simp [shiftBoundFormula, shiftBoundTerms_zero args, shiftBoundFormula_zero body]
    | .isAttr t χ => by
      simp [shiftBoundFormula, shiftBoundTerm_zero t, shiftBoundAttr_zero χ]
    | .qual t τ => by
      simp [shiftBoundFormula, shiftBoundTerm_zero t, shiftBoundType_zero τ]
  termination_by φ => sizeOf φ
  /-- Shifting bound levels by `0` leaves formula lists unchanged. -/
  @[simp] public theorem shiftBoundFormulas_zero :
      (cs : List Formula) → shiftBoundFormulas 0 cs = cs
    | [] => by simp [shiftBoundFormulas]
    | φ :: rest => by
      simp [shiftBoundFormulas, shiftBoundFormula_zero φ, shiftBoundFormulas_zero rest]
  termination_by cs => sizeOf cs
end

mutual
  /-- Evaluating `shiftBoundTerm bs.length t` under stack `bs ++ ys` agrees with evaluating `t`
  under stack `ys`. -/
  public theorem evalTerm_shiftBound_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs ys : List U) : (t : Term) →
      evalTerm M { ρ with bound := bs ++ ys } (shiftBoundTerm bs.length t) =
        evalTerm M { ρ with bound := ys } t
    | .var .bound j => by
      simp only [shiftBoundTerm, evalTerm_var, Env.lookup_bound, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show j + bs.length - bs.length = j by omega]
    | .var .locus _ | .var .const _ | .var .infConst _ | .var .equivClass _
    | .numeral _ => by simp [shiftBoundTerm]
    | .functor _ _ args => by
      simp only [shiftBoundTerm, evalTerm_functor]
      exact congrArg _ (evalTerms_shiftBound_aux M ρ bs ys args)
    | .privFunctor _ _ body => by
      simp only [shiftBoundTerm, evalTerm_privFunctor]
      exact evalTerm_shiftBound_aux M ρ bs ys body
    | .choice τ => by
      simp only [shiftBoundTerm, evalTerm_choice]
      exact congrArg _ (funext fun x ↦ propext (evalType_shiftBound_aux M ρ bs ys τ x))
    | .fraenkel body binders guard => by
      simp only [shiftBoundTerm, evalTerm_fraenkel]
      exact congrArg _ (funext fun y ↦
        propext (evalFraenkelMem_shiftBound_aux M ρ bs ys body binders guard y))
  termination_by t => sizeOf t
  private theorem evalTerms_shiftBound_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs ys : List U) : (ts : List Term) →
      evalTerms M { ρ with bound := bs ++ ys } (shiftBoundTerms bs.length ts) =
        evalTerms M { ρ with bound := ys } ts
    | [] => by simp [shiftBoundTerms]
    | t :: ts => by
      simp only [shiftBoundTerms, evalTerms_cons]
      rw [evalTerm_shiftBound_aux M ρ bs ys t, evalTerms_shiftBound_aux M ρ bs ys ts]
  termination_by ts => sizeOf ts
  private theorem evalFraenkelMem_shiftBound_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs ys : List U) (body : Term) :
      (binders : List MizarType) → (guard : Formula) → ∀ y : U,
      evalFraenkelMem M { ρ with bound := bs ++ ys }
        (shiftBoundTerm bs.length body) (shiftBoundTypes bs.length binders)
        (shiftBoundFormula bs.length guard) y ↔
        evalFraenkelMem M { ρ with bound := ys } body binders guard y
    | [], guard, y => by
      simp only [shiftBoundTypes, evalFraenkelMem_nil, evalTerm_shiftBound_aux M ρ bs ys body]
      exact and_congr (evalFormula_shiftBound_aux M ρ bs ys guard) Iff.rfl
    | τ :: rest, guard, y => by
      simp only [shiftBoundTypes, evalFraenkelMem_cons]
      refine exists_congr fun z ↦ and_congr (evalType_shiftBound_aux M ρ bs ys τ z) ?_
      change evalFraenkelMem M { ρ with bound := (bs ++ ys) ++ [z] }
          (shiftBoundTerm bs.length body) (shiftBoundTypes bs.length rest)
          (shiftBoundFormula bs.length guard) y ↔
        evalFraenkelMem M { ρ with bound := ys ++ [z] } body rest guard y
      rw [List.append_assoc]
      exact evalFraenkelMem_shiftBound_aux M ρ bs (ys ++ [z]) body rest guard y
  termination_by binders guard _ => sizeOf body + sizeOf binders + sizeOf guard
  private theorem evalAttr_shiftBound_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs ys : List U) : (χ : Attr) → ∀ x : U,
      evalAttr M { ρ with bound := bs ++ ys } (shiftBoundAttr bs.length χ) x ↔
        evalAttr M { ρ with bound := ys } χ x
    | .mk true _ args, _ => by
      simp only [shiftBoundAttr, evalAttr_pos, evalTerms_shiftBound_aux M ρ bs ys args]
    | .mk false _ args, _ => by
      simp only [shiftBoundAttr, evalAttr_neg, evalTerms_shiftBound_aux M ρ bs ys args]
  termination_by χ _ => sizeOf χ
  private theorem evalAttrs_shiftBound_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs ys : List U) : (χs : List Attr) → ∀ x : U,
      evalAttrs M { ρ with bound := bs ++ ys } (shiftBoundAttrs bs.length χs) x ↔
        evalAttrs M { ρ with bound := ys } χs x
    | [], _ => by simp [shiftBoundAttrs]
    | χ :: χs, x => by
      simp only [shiftBoundAttrs, evalAttrs_cons]
      exact and_congr (evalAttr_shiftBound_aux M ρ bs ys χ x)
        (evalAttrs_shiftBound_aux M ρ bs ys χs x)
  termination_by χs _ => sizeOf χs
  private theorem evalType_shiftBound_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs ys : List U) : (τ : MizarType) → ∀ x : U,
      evalType M { ρ with bound := bs ++ ys } (shiftBoundType bs.length τ) x ↔
        evalType M { ρ with bound := ys } τ x
    | .mk attrs _ _ args, x => by
      simp only [shiftBoundType, evalType_mk, evalTerms_shiftBound_aux M ρ bs ys args]
      exact and_congr (evalAttrs_shiftBound_aux M ρ bs ys attrs x) Iff.rfl
  termination_by τ _ => sizeOf τ
  private theorem evalFormula_shiftBound_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs ys : List U) : (φ : Formula) →
      (evalFormula M { ρ with bound := bs ++ ys } (shiftBoundFormula bs.length φ) ↔
        evalFormula M { ρ with bound := ys } φ)
    | .top => by simp [shiftBoundFormula]
    | .neg ψ => by
      simp only [shiftBoundFormula, evalFormula_neg]
      exact not_congr (evalFormula_shiftBound_aux M ρ bs ys ψ)
    | .conj cs => by
      simp only [shiftBoundFormula, evalFormula_conj]
      exact evalFormulas_shiftBound_aux M ρ bs ys cs
    | .flexConj l u ψ => by
      simp only [shiftBoundFormula, evalFormula_flexConj,
        evalTerm_shiftBound_aux M ρ bs ys l, evalTerm_shiftBound_aux M ρ bs ys u]
      refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
      change evalFormula M { ρ with bound := (bs ++ ys) ++ [M.ofNat n] }
          (shiftBoundFormula bs.length ψ) ↔
        evalFormula M { ρ with bound := ys ++ [M.ofNat n] } ψ
      rw [List.append_assoc]; exact evalFormula_shiftBound_aux M ρ bs (ys ++ [M.ofNat n]) ψ
    | .forall_ τ ψ => by
      simp only [shiftBoundFormula, evalFormula_forall]
      refine forall_congr' fun z ↦ imp_congr (evalType_shiftBound_aux M ρ bs ys τ z) ?_
      change evalFormula M { ρ with bound := (bs ++ ys) ++ [z] }
          (shiftBoundFormula bs.length ψ) ↔
        evalFormula M { ρ with bound := ys ++ [z] } ψ
      rw [List.append_assoc]; exact evalFormula_shiftBound_aux M ρ bs (ys ++ [z]) ψ
    | .pred _ _ args => by
      simp only [shiftBoundFormula, evalFormula_pred, evalTerms_shiftBound_aux M ρ bs ys args]
    | .privPred _ _ body => by
      simp only [shiftBoundFormula, evalFormula_privPred]
      exact evalFormula_shiftBound_aux M ρ bs ys body
    | .isAttr t χ => by
      simp only [shiftBoundFormula, evalFormula_isAttr, evalTerm_shiftBound_aux M ρ bs ys t]
      exact evalAttr_shiftBound_aux M ρ bs ys χ _
    | .qual t τ => by
      simp only [shiftBoundFormula, evalFormula_qual, evalTerm_shiftBound_aux M ρ bs ys t]
      exact evalType_shiftBound_aux M ρ bs ys τ _
  termination_by φ => sizeOf φ
  private theorem evalFormulas_shiftBound_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (bs ys : List U) : (cs : List Formula) →
      (evalFormulas M { ρ with bound := bs ++ ys } (shiftBoundFormulas bs.length cs) ↔
        evalFormulas M { ρ with bound := ys } cs)
    | [] => by simp [shiftBoundFormulas]
    | φ :: rest => by
      simp only [shiftBoundFormulas, evalFormulas_cons]
      exact and_congr (evalFormula_shiftBound_aux M ρ bs ys φ)
        (evalFormulas_shiftBound_aux M ρ bs ys rest)
  termination_by cs => sizeOf cs
end

mutual
  /-- Instantiate outermost de Bruijn level `b₀` with term `s` at binder depth `d`
  (shifting `s` by `d`), and shift outer `b_{i+1} ↦ b_i`. -/
  public def instBound0TermAt (d : ℕ) (s : Term) : Term → Term
    | .var .bound 0 => shiftBoundTerm d s
    | .var .bound (i + 1) => .var .bound i
    | .var k i => .var k i
    | .numeral n => .numeral n
    | .functor k id args => .functor k id (instBound0TermsAt d s args)
    | .privFunctor id args body =>
      .privFunctor id (instBound0TermsAt d s args) (instBound0TermAt d s body)
    | .choice τ => .choice (instBound0TypeAt d s τ)
    | .fraenkel body binders guard =>
      .fraenkel (instBound0TermAt (d + binders.length) s body)
        (instBound0TypesAt d s binders) (instBound0FormulaAt (d + binders.length) s guard)
  termination_by t => sizeOf t
  /-- List version of `instBound0TermAt`. -/
  public def instBound0TermsAt (d : ℕ) (s : Term) : List Term → List Term
    | [] => []
    | t :: ts => instBound0TermAt d s t :: instBound0TermsAt d s ts
  termination_by ts => sizeOf ts
  /-- Binder-list version of `instBound0TypeAt`, incrementing depth `d` per Fraenkel binder. -/
  public def instBound0TypesAt (d : ℕ) (s : Term) : List MizarType → List MizarType
    | [] => []
    | τ :: τs => instBound0TypeAt d s τ :: instBound0TypesAt (d + 1) s τs
  termination_by τs => sizeOf τs
  /-- Attribute version of `instBound0TermAt`. -/
  public def instBound0AttrAt (d : ℕ) (s : Term) : Attr → Attr
    | .mk pos id args => .mk pos id (instBound0TermsAt d s args)
  termination_by χ => sizeOf χ
  /-- Attribute-list version of `instBound0AttrAt`. -/
  public def instBound0AttrsAt (d : ℕ) (s : Term) : List Attr → List Attr
    | [] => []
    | χ :: χs => instBound0AttrAt d s χ :: instBound0AttrsAt d s χs
  termination_by χs => sizeOf χs
  /-- Type version of `instBound0TermAt`. -/
  public def instBound0TypeAt (d : ℕ) (s : Term) : MizarType → MizarType
    | .mk attrs k id args => .mk (instBound0AttrsAt d s attrs) k id (instBound0TermsAt d s args)
  termination_by τ => sizeOf τ
  /-- Formula version of `instBound0TermAt` (`main.tex:325`). -/
  public def instBound0FormulaAt (d : ℕ) (s : Term) : Formula → Formula
    | .top => .top
    | .neg φ => .neg (instBound0FormulaAt d s φ)
    | .conj cs => .conj (instBound0FormulasAt d s cs)
    | .flexConj l u φ =>
      .flexConj (instBound0TermAt d s l) (instBound0TermAt d s u)
        (instBound0FormulaAt (d + 1) s φ)
    | .forall_ τ φ => .forall_ (instBound0TypeAt d s τ) (instBound0FormulaAt (d + 1) s φ)
    | .pred k id args => .pred k id (instBound0TermsAt d s args)
    | .privPred id args body =>
      .privPred id (instBound0TermsAt d s args) (instBound0FormulaAt d s body)
    | .isAttr t χ => .isAttr (instBound0TermAt d s t) (instBound0AttrAt d s χ)
    | .qual t τ => .qual (instBound0TermAt d s t) (instBound0TypeAt d s τ)
  termination_by φ => sizeOf φ
  /-- Formula-list version of `instBound0FormulaAt`. -/
  public def instBound0FormulasAt (d : ℕ) (s : Term) : List Formula → List Formula
    | [] => []
    | φ :: rest => instBound0FormulaAt d s φ :: instBound0FormulasAt d s rest
  termination_by cs => sizeOf cs
end

/-- Instantiate outermost de Bruijn level `b₀` with term `s`, shifting `b_{i+1}` down to `b_i`. -/
@[expose] public def instBound0Term (s t : Term) : Term := instBound0TermAt 0 s t

/-- List version of `instBound0Term`. -/
@[expose] public def instBound0Terms (s : Term) (ts : List Term) : List Term :=
  instBound0TermsAt 0 s ts

/-- Type-list version of `instBound0Type`. -/
@[expose] public def instBound0Types (s : Term) (τs : List MizarType) : List MizarType :=
  instBound0TypesAt 0 s τs

/-- Attribute version of `instBound0Term`. -/
@[expose] public def instBound0Attr (s : Term) (χ : Attr) : Attr := instBound0AttrAt 0 s χ

/-- Attribute-list version of `instBound0Attr`. -/
@[expose] public def instBound0Attrs (s : Term) (χs : List Attr) : List Attr :=
  instBound0AttrsAt 0 s χs

/-- Type version of `instBound0Term`. -/
@[expose] public def instBound0Type (s : Term) (τ : MizarType) : MizarType :=
  instBound0TypeAt 0 s τ

/-- Formula version of `instBound0Term`: instantiates outermost de Bruijn level `b₀` with `s`
and shifts inner de Bruijn levels `b_{i+1} ↦ b_i` (`main.tex:325`). -/
@[expose] public def instBound0Formula (s : Term) (φ : Formula) : Formula :=
  instBound0FormulaAt 0 s φ

/-- Formula-list version of `instBound0Formula`. -/
@[expose] public def instBound0Formulas (s : Term) (cs : List Formula) : List Formula :=
  instBound0FormulasAt 0 s cs

/-- Numerals contain no bound variables. -/
@[simp] public theorem termNoBound_numeral (n : ℕ) : TermNoBound (.numeral n) := by
  simp [TermNoBound]

/-- Instantiating `b₀` replaces `.var .bound 0` with `s`. -/
@[simp] public theorem instBound0Term_bound_zero (s : Term) :
    instBound0Term s (.var .bound 0) = s := by simp [instBound0Term, instBound0TermAt]

/-- Instantiating `b₀` leaves numerals unchanged. -/
@[simp] public theorem instBound0Term_numeral (s : Term) (n : ℕ) :
    instBound0Term s (.numeral n) = .numeral n := by simp [instBound0Term, instBound0TermAt]

/-- Instantiating `b₀` maps across functor arguments. -/
@[simp] public theorem instBound0Term_functor (s : Term) (k : FunctorKind) (id : ℕ)
    (args : List Term) :
    instBound0Term s (.functor k id args) = .functor k id (instBound0Terms s args) := by
  simp [instBound0Term, instBound0TermAt, instBound0Terms]

/-- Instantiating `b₀` on an empty term list returns `[]`. -/
@[simp] public theorem instBound0Terms_nil (s : Term) : instBound0Terms s [] = [] := by
  simp [instBound0Terms, instBound0TermsAt]

/-- Instantiating `b₀` maps across a cons term list. -/
@[simp] public theorem instBound0Terms_cons (s t : Term) (ts : List Term) :
    instBound0Terms s (t :: ts) = instBound0Term s t :: instBound0Terms s ts := by
  simp [instBound0Terms, instBound0TermsAt, instBound0Term]

/-- Instantiating `b₀` distributes over negation. -/
@[simp] public theorem instBound0Formula_neg (s : Term) (φ : Formula) :
    instBound0Formula s (.neg φ) = .neg (instBound0Formula s φ) := by
  simp [instBound0Formula, instBound0FormulaAt]

/-- Instantiating `b₀` maps across predicate arguments. -/
@[simp] public theorem instBound0Formula_pred (s : Term) (k : PredKind) (id : ℕ)
    (args : List Term) :
    instBound0Formula s (.pred k id args) = .pred k id (instBound0Terms s args) := by
  simp [instBound0Formula, instBound0FormulaAt, instBound0Terms]

mutual
  private theorem evalTerm_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (bs : List U) : (t : Term) →
      evalTerm M { ρ with bound := bs } (instBound0TermAt bs.length s t) =
        evalTerm M { ρ with bound := evalTerm M { ρ with bound := [] } s :: bs } t
    | .var .bound 0 => by
      simp only [instBound0TermAt, evalTerm_var, Env.lookup_bound, List.getD_cons_zero]
      have hsh := evalTerm_shiftBound_aux M ρ bs [] s
      rw [List.append_nil] at hsh; exact hsh
    | .var .bound (i + 1) => by simp [instBound0TermAt]
    | .var .locus _ | .var .const _ | .var .infConst _ | .var .equivClass _
    | .numeral _ => by simp [instBound0TermAt]
    | .functor _ _ args => by
      simp only [instBound0TermAt, evalTerm_functor]
      exact congrArg _ (evalTerms_instBound0_aux M ρ s bs args)
    | .privFunctor _ _ body => by
      simp only [instBound0TermAt, evalTerm_privFunctor]
      exact evalTerm_instBound0_aux M ρ s bs body
    | .choice τ => by
      simp only [instBound0TermAt, evalTerm_choice]
      exact congrArg _ (funext fun y ↦ propext (evalType_instBound0_aux M ρ s bs τ y))
    | .fraenkel body binders guard => by
      simp only [instBound0TermAt, evalTerm_fraenkel]
      exact congrArg _ (funext fun y ↦
        propext (evalFraenkelMem_instBound0_aux M ρ s bs body binders guard y))
  termination_by t => sizeOf t
  private theorem evalTerms_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (bs : List U) : (ts : List Term) →
      evalTerms M { ρ with bound := bs } (instBound0TermsAt bs.length s ts) =
        evalTerms M { ρ with bound := evalTerm M { ρ with bound := [] } s :: bs } ts
    | [] => by simp [instBound0TermsAt]
    | t :: ts => by
      simp only [instBound0TermsAt, evalTerms_cons]
      rw [evalTerm_instBound0_aux M ρ s bs t, evalTerms_instBound0_aux M ρ s bs ts]
  termination_by ts => sizeOf ts
  private theorem evalFraenkelMem_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (bs : List U) (body : Term) :
      (binders : List MizarType) → (guard : Formula) → ∀ y : U,
      evalFraenkelMem M { ρ with bound := bs }
        (instBound0TermAt (bs.length + binders.length) s body)
        (instBound0TypesAt bs.length s binders)
        (instBound0FormulaAt (bs.length + binders.length) s guard) y ↔
      evalFraenkelMem M { ρ with bound := evalTerm M { ρ with bound := [] } s :: bs }
        body binders guard y
    | [], guard, y => by
      simp only [List.length_nil, add_zero, instBound0TypesAt, evalFraenkelMem_nil,
        evalTerm_instBound0_aux M ρ s bs body]
      exact and_congr (evalFormula_instBound0_aux M ρ s bs guard) Iff.rfl
    | τ :: rest, guard, y => by
      simp only [instBound0TypesAt, evalFraenkelMem_cons]
      refine exists_congr fun z ↦ and_congr (evalType_instBound0_aux M ρ s bs τ z) ?_
      have hlen : (bs ++ [z]).length + rest.length = bs.length + (τ :: rest).length := by
        simp; omega
      have hlen1 : (bs ++ [z]).length = bs.length + 1 := by simp
      change evalFraenkelMem M { ρ with bound := bs ++ [z] }
          (instBound0TermAt (bs.length + (τ :: rest).length) s body)
          (instBound0TypesAt (bs.length + 1) s rest)
          (instBound0FormulaAt (bs.length + (τ :: rest).length) s guard) y ↔
        evalFraenkelMem M
          { ρ with bound := evalTerm M { ρ with bound := [] } s :: (bs ++ [z]) }
          body rest guard y
      rw [← hlen, ← hlen1]
      exact evalFraenkelMem_instBound0_aux M ρ s (bs ++ [z]) body rest guard y
  termination_by binders guard _ => sizeOf body + sizeOf binders + sizeOf guard
  private theorem evalAttr_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (bs : List U) : (χ : Attr) → ∀ y : U,
      evalAttr M { ρ with bound := bs } (instBound0AttrAt bs.length s χ) y ↔
        evalAttr M { ρ with bound := evalTerm M { ρ with bound := [] } s :: bs } χ y
    | .mk true _ args, _ => by
      simp only [instBound0AttrAt, evalAttr_pos, evalTerms_instBound0_aux M ρ s bs args]
    | .mk false _ args, _ => by
      simp only [instBound0AttrAt, evalAttr_neg, evalTerms_instBound0_aux M ρ s bs args]
  termination_by χ _ => sizeOf χ
  private theorem evalAttrs_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (bs : List U) : (χs : List Attr) → ∀ y : U,
      evalAttrs M { ρ with bound := bs } (instBound0AttrsAt bs.length s χs) y ↔
        evalAttrs M { ρ with bound := evalTerm M { ρ with bound := [] } s :: bs } χs y
    | [], _ => by simp [instBound0AttrsAt]
    | χ :: χs, y => by
      simp only [instBound0AttrsAt, evalAttrs_cons]
      exact and_congr (evalAttr_instBound0_aux M ρ s bs χ y)
        (evalAttrs_instBound0_aux M ρ s bs χs y)
  termination_by χs _ => sizeOf χs
  private theorem evalType_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (bs : List U) : (τ : MizarType) → ∀ y : U,
      evalType M { ρ with bound := bs } (instBound0TypeAt bs.length s τ) y ↔
        evalType M { ρ with bound := evalTerm M { ρ with bound := [] } s :: bs } τ y
    | .mk attrs _ _ args, y => by
      simp only [instBound0TypeAt, evalType_mk, evalTerms_instBound0_aux M ρ s bs args]
      exact and_congr (evalAttrs_instBound0_aux M ρ s bs attrs y) Iff.rfl
  termination_by τ _ => sizeOf τ
  private theorem evalFormula_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (bs : List U) : (φ : Formula) →
      (evalFormula M { ρ with bound := bs } (instBound0FormulaAt bs.length s φ) ↔
        evalFormula M { ρ with bound := evalTerm M { ρ with bound := [] } s :: bs } φ)
    | .top => by simp [instBound0FormulaAt]
    | .neg ψ => by
      simp only [instBound0FormulaAt, evalFormula_neg]
      exact not_congr (evalFormula_instBound0_aux M ρ s bs ψ)
    | .conj cs => by
      simp only [instBound0FormulaAt, evalFormula_conj]
      exact evalFormulas_instBound0_aux M ρ s bs cs
    | .flexConj l u ψ => by
      simp only [instBound0FormulaAt, evalFormula_flexConj,
        evalTerm_instBound0_aux M ρ s bs l, evalTerm_instBound0_aux M ρ s bs u]
      refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
      have hlen : (bs ++ [M.ofNat n]).length = bs.length + 1 := by simp
      change evalFormula M { ρ with bound := bs ++ [M.ofNat n] }
          (instBound0FormulaAt (bs.length + 1) s ψ) ↔
        evalFormula M
          { ρ with bound := evalTerm M { ρ with bound := [] } s :: (bs ++ [M.ofNat n]) } ψ
      rw [← hlen]; exact evalFormula_instBound0_aux M ρ s (bs ++ [M.ofNat n]) ψ
    | .forall_ τ ψ => by
      simp only [instBound0FormulaAt, evalFormula_forall]
      refine forall_congr' fun z ↦ imp_congr (evalType_instBound0_aux M ρ s bs τ z) ?_
      have hlen : (bs ++ [z]).length = bs.length + 1 := by simp
      change evalFormula M { ρ with bound := bs ++ [z] }
          (instBound0FormulaAt (bs.length + 1) s ψ) ↔
        evalFormula M
          { ρ with bound := evalTerm M { ρ with bound := [] } s :: (bs ++ [z]) } ψ
      rw [← hlen]; exact evalFormula_instBound0_aux M ρ s (bs ++ [z]) ψ
    | .pred _ _ args => by
      simp only [instBound0FormulaAt, evalFormula_pred, evalTerms_instBound0_aux M ρ s bs args]
    | .privPred _ _ body => by
      simp only [instBound0FormulaAt, evalFormula_privPred]
      exact evalFormula_instBound0_aux M ρ s bs body
    | .isAttr t χ => by
      simp only [instBound0FormulaAt, evalFormula_isAttr, evalTerm_instBound0_aux M ρ s bs t]
      exact evalAttr_instBound0_aux M ρ s bs χ _
    | .qual t τ => by
      simp only [instBound0FormulaAt, evalFormula_qual, evalTerm_instBound0_aux M ρ s bs t]
      exact evalType_instBound0_aux M ρ s bs τ _
  termination_by φ => sizeOf φ
  private theorem evalFormulas_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (bs : List U) : (cs : List Formula) →
      (evalFormulas M { ρ with bound := bs } (instBound0FormulasAt bs.length s cs) ↔
        evalFormulas M { ρ with bound := evalTerm M { ρ with bound := [] } s :: bs } cs)
    | [] => by simp [instBound0FormulasAt]
    | φ :: rest => by
      simp only [instBound0FormulasAt, evalFormulas_cons]
      exact and_congr (evalFormula_instBound0_aux M ρ s bs φ)
        (evalFormulas_instBound0_aux M ρ s bs rest)
  termination_by cs => sizeOf cs
end

/-- Semantic soundness of instantiating outermost de Bruijn level `b₀` at top level
(`ρ.bound = []`, `main.tex:325`), supporting terms with internal binders (`TermNoFreeBound`). -/
public theorem evalFormula_instBound0 {U : Type u} (M : CoreModel U) (ρ : Env U)
    (hbound : ρ.bound = []) (s : Term) (_hs : TermNoFreeBound s) (φ : Formula) :
    evalFormula M ρ (instBound0Formula s φ) ↔
      evalFormula M (ρ.pushBound (evalTerm M ρ s)) φ := by
  have haux := evalFormula_instBound0_aux M ρ s [] φ
  cases ρ with
  | mk l b c ic ec =>
    simp only at hbound
    subst hbound
    rw [Env.pushBound_nil]
    exact haux

/-! ### Analyzer natural-deduction skeleton (`main.tex:426-443`) -/

/-- A proof state tracked by the Mizar analyzer (`main.tex:426`): current list of in-scope
assumptions `ctx` and current `thesis` formula. -/
@[ext]
public structure AnalyzerState : Type where
  /-- Current context of assumptions available to the checker. -/
  ctx : List Formula
  /-- Current `thesis` remaining to be proved. -/
  thesis : Formula

/-- Semantic validity of an analyzer proof state in model `M`: for every top-level environment
`ρ` (`ρ.bound = []`) satisfying all assumptions in `st.ctx`, `st.thesis` holds. -/
public def AnalyzerState.Valid {U : Type u} (M : CoreModel U) (st : AnalyzerState) : Prop :=
  ∀ ρ : Env U, ρ.bound = [] →
    (∀ A ∈ st.ctx, evalFormula M ρ A) → evalFormula M ρ st.thesis

/-- Semantic validity of a subtyping relation `τ₁ ⊆ τ₂` in model `M` (`main.tex:443`). -/
public def IsSubtypeIn {U : Type u} (M : CoreModel U) (τ₁ τ₂ : MizarType) : Prop :=
  ∀ ρ : Env U, ρ.bound = [] → ∀ x : U, evalType M ρ τ₁ x → evalType M ρ τ₂ x

/-- A checker oracle `checker` assigns to each context `Γ` and goal `φ` a predicate asserting
that the checker accepts `Γ ⊢ φ`. It is sound for `M` if every accepted sequent is semantically
valid in `M` (`main.tex:168`). -/
public def CheckerSound {U : Type u} (M : CoreModel U)
    (checker : List Formula → Formula → Prop) : Prop :=
  ∀ Γ φ, checker Γ φ → AnalyzerState.Valid M ⟨Γ, φ⟩

/-- Analyzer natural-deduction skeleton derivations (`main.tex:428-443`), parameterized by the
`HIDDEN` equality predicate index `eqPred` (`main.tex:368`), a checker acceptance predicate
`checker`, and a subtyping relation `subty` (for supertyping `let`, `main.tex:443`). Includes all
eight skeleton steps (`let`, `assume`, `thus`, `take`, `consider`, `given`, `reconsider`, and both
`suppose` and `case` variants of `per cases`). -/
public inductive AnalyzerDerivation (eqPred : ℕ) (checker : List Formula → Formula → Prop)
    (subty : MizarType → MizarType → Prop) : AnalyzerState → Type
  /-- Atomic checker discharge (`by` / `;`, `main.tex:337`). -/
  | checkerStep {Γ : List Formula} {φ : Formula} :
      checker Γ φ → AnalyzerDerivation eqPred checker subty ⟨Γ, φ⟩
  /-- `let x be T;` (`main.tex:429`) with optional supertyping `T ⊆ T'` (`main.tex:443`):
  transforms `∀ x : T, φ(x)` into `φ(c_k)` introducing fresh constant `c_k : T'`. -/
  | letStep {Γ : List Formula} {τ τ' : MizarType} {φ : Formula} (k : ℕ) :
      subty τ τ' →
      (∀ A ∈ Γ, FormulaConstFresh k A) →
      TypeConstFresh k τ →
      TypeConstFresh k τ' →
      FormulaConstFresh k φ →
      AnalyzerDerivation eqPred checker subty
        ⟨.qual (.var .const k) τ' :: Γ, instBound0Formula (.var .const k) φ⟩ →
      AnalyzerDerivation eqPred checker subty ⟨Γ, .forall_ τ φ⟩
  /-- `assume A;` (`main.tex:430`): transforms `A → B` into `B` pushing `A`. -/
  | assumeStep {Γ : List Formula} {A B : Formula} :
      AnalyzerDerivation eqPred checker subty ⟨A :: Γ, B⟩ →
      AnalyzerDerivation eqPred checker subty ⟨Γ, mkImp A B⟩
  /-- `thus A;` (`main.tex:431`): transforms `A ∧ B` into `B` with checker obligation `A`. -/
  | thusStep {Γ : List Formula} {A B : Formula} :
      checker Γ A →
      AnalyzerDerivation eqPred checker subty ⟨Γ, B⟩ →
      AnalyzerDerivation eqPred checker subty ⟨Γ, mkConj [A, B]⟩
  /-- `take t;` (`main.tex:432`): transforms `∃ x : τ, φ(x)` into `φ(t)` with obligation
  `t : τ`, allowing internal binders in `t` (`TermNoFreeBound t`). -/
  | takeStep {Γ : List Formula} {τ : MizarType} {φ : Formula} (t : Term) :
      TermNoFreeBound t →
      checker Γ (.qual t τ) →
      AnalyzerDerivation eqPred checker subty ⟨Γ, instBound0Formula t φ⟩ →
      AnalyzerDerivation eqPred checker subty ⟨Γ, mkExists τ φ⟩
  /-- `consider x being T such that A;` (`main.tex:433`): discharges `∃ x : T, A(x)` via the
  checker and introduces fresh constant `c_k : T` and `A(c_k)` while preserving thesis `θ`. -/
  | considerStep {Γ : List Formula} {τ : MizarType} {A θ : Formula} (k : ℕ) :
      (∀ C ∈ Γ, FormulaConstFresh k C) →
      TypeConstFresh k τ →
      FormulaConstFresh k A →
      FormulaConstFresh k θ →
      checker Γ (mkExists τ A) →
      AnalyzerDerivation eqPred checker subty
        ⟨instBound0Formula (.var .const k) A :: .qual (.var .const k) τ :: Γ, θ⟩ →
      AnalyzerDerivation eqPred checker subty ⟨Γ, θ⟩
  /-- `given x being T such that A;` (`main.tex:434`): transforms `(∃ x : T, A(x)) → B` into `B`
  introducing fresh constant `c_k : T` and `A(c_k)`. -/
  | givenStep {Γ : List Formula} {τ : MizarType} {A B : Formula} (k : ℕ) :
      (∀ C ∈ Γ, FormulaConstFresh k C) →
      TypeConstFresh k τ →
      FormulaConstFresh k A →
      FormulaConstFresh k B →
      AnalyzerDerivation eqPred checker subty
        ⟨instBound0Formula (.var .const k) A :: .qual (.var .const k) τ :: Γ, B⟩ →
      AnalyzerDerivation eqPred checker subty ⟨Γ, mkImp (mkExists τ A) B⟩
  /-- `reconsider x = t as T;` (`main.tex:435`): discharges `t : T` via the checker and
  introduces fresh local constant `c_k` with `c_k = t` (via `eqPred`) and `c_k : T`, leaving
  thesis `θ` unchanged. -/
  | reconsiderStep {Γ : List Formula} {t : Term} {τ : MizarType} {θ : Formula} (k : ℕ) :
      (∀ C ∈ Γ, FormulaConstFresh k C) →
      TypeConstFresh k τ →
      TermConstFresh k t →
      FormulaConstFresh k θ →
      checker Γ (.qual t τ) →
      AnalyzerDerivation eqPred checker subty
        ⟨.pred .regular eqPred [.var .const k, t] :: .qual (.var .const k) τ :: Γ, θ⟩ →
      AnalyzerDerivation eqPred checker subty ⟨Γ, θ⟩
  /-- `per cases; suppose Aᵢ; ... end;` (`main.tex:438`): discharges `⋁ᵢ Aᵢ` via the checker
  and proves the unchanged thesis `θ` under each `Aᵢ`. -/
  | perCasesSuppose {Γ : List Formula} {cases : List Formula} {θ : Formula} :
      checker Γ (mkDisjList cases) →
      (∀ A ∈ cases, AnalyzerDerivation eqPred checker subty ⟨A :: Γ, θ⟩) →
      AnalyzerDerivation eqPred checker subty ⟨Γ, θ⟩
  /-- `per cases; case Aᵢ; ... end;` (`main.tex:439`): discharges `⋁ᵢ Aᵢ` via the checker
  and reduces thesis `⋁ᵢ (Aᵢ ∧ Bᵢ)` to `Bᵢ` under each `Aᵢ`. -/
  | perCasesCase {Γ : List Formula} {branches : List (Formula × Formula)} :
      checker Γ (mkDisjList (branches.map Prod.fst)) →
      (∀ p ∈ branches, AnalyzerDerivation eqPred checker subty ⟨p.1 :: Γ, p.2⟩) →
      AnalyzerDerivation eqPred checker subty
        ⟨Γ, mkDisjList (branches.map (fun p ↦ mkConj [p.1, p.2]))⟩

/-- Type-level tag packaging `eqPred`, a checker oracle, and a subtyping relation for
`Cslib.Logic.InferenceSystem`. -/
public inductive AnalyzerTag (eqPred : ℕ) (checker : List Formula → Formula → Prop)
    (subty : MizarType → MizarType → Prop) : Type
  | mk

/-- `Cslib.Logic.InferenceSystem` instance for the Mizar analyzer skeleton (`main.tex:428-443`). -/
public instance instInferenceSystemAnalyzer (eqPred : ℕ)
    (checker : List Formula → Formula → Prop) (subty : MizarType → MizarType → Prop) :
    Cslib.Logic.InferenceSystem (AnalyzerTag eqPred checker subty) AnalyzerState where
  derivation st := AnalyzerDerivation eqPred checker subty st

private theorem evalCtx_instBound0_fresh {U : Type u} (M : CoreModel U) (ρ : Env U)
    (hbound : ρ.bound = []) {Γ : List Formula} {τ : MizarType} {A : Formula} {k : ℕ} {x : U}
    (hΓf : ∀ C ∈ Γ, FormulaConstFresh k C) (hτf : TypeConstFresh k τ)
    (hAf : FormulaConstFresh k A) (hΓ : ∀ C ∈ Γ, evalFormula M ρ C)
    (hxτ : evalType M ρ τ x) (hxA : evalFormula M (ρ.pushBound x) A) :
    ∀ C ∈ (instBound0Formula (.var .const k) A :: .qual (.var .const k) τ :: Γ),
      evalFormula M (ρ.setConst k x) C := by
  intro C hC
  rcases List.mem_cons.mp hC with rfl | hC2
  · rw [evalFormula_instBound0 M (ρ.setConst k x) hbound (.var .const k)
      (by simp [TermNoFreeBound, TermBoundWithin]) A]
    simp only [evalTerm_var, Env.lookup_setConst_self, Env.setConst_pushBound]
    exact (evalFormula_setConst_of_fresh M (ρ.pushBound x) k x A hAf).mpr hxA
  · rcases List.mem_cons.mp hC2 with rfl | htail
    · rw [evalFormula_qual, evalTerm_var, Env.lookup_setConst_self]
      exact (evalType_setConst_of_fresh M ρ k x τ hτf x).mpr hxτ
    · exact (evalFormula_setConst_of_fresh M ρ k x C (hΓf C htail)).mpr (hΓ C htail)

/-- **Soundness of the Mizar analyzer skeleton** (`main.tex:168`, `main.tex:428-443`):
if `eqPred` interprets equality in `M`, the checker oracle is sound for `M`, and every accepted
subtyping judgment holds in `M`, then every `AnalyzerDerivation` establishes semantic validity of
its `AnalyzerState`. -/
public theorem analyzerDerivation_sound {U : Type u} (M : CoreModel U)
    {eqPred : ℕ} {checker : List Formula → Formula → Prop}
    {subty : MizarType → MizarType → Prop}
    (heq : ∀ x y : U, [x, y] ∈ M.predInterp .regular eqPred ↔ x = y)
    (hcheck : CheckerSound M checker)
    (hsubty : ∀ τ₁ τ₂, subty τ₁ τ₂ → IsSubtypeIn M τ₁ τ₂)
    {st : AnalyzerState} (d : AnalyzerDerivation eqPred checker subty st) :
    st.Valid M := by
  induction d with
  | checkerStep hc => exact hcheck _ _ hc
  | @letStep Γ τ τ' φ k hsub hΓf _ hτ'f hφf _ ih =>
    intro ρ hbound hΓ; rw [evalFormula_forall]; intro x hx
    have hx' : evalType M ρ τ' x := hsubty τ τ' hsub ρ hbound x hx
    have hctx' : ∀ A ∈ (.qual (.var .const k) τ' :: Γ),
        evalFormula M (ρ.setConst k x) A := by
      intro A hA; rcases List.mem_cons.mp hA with rfl | htail
      · rw [evalFormula_qual, evalTerm_var, Env.lookup_setConst_self]
        exact (evalType_setConst_of_fresh M ρ k x τ' hτ'f x).mpr hx'
      · exact (evalFormula_setConst_of_fresh M ρ k x A (hΓf A htail)).mpr (hΓ A htail)
    have hres := ih (ρ.setConst k x) hbound hctx'
    rw [evalFormula_instBound0 M (ρ.setConst k x) hbound (.var .const k)
      (by simp [TermNoFreeBound, TermBoundWithin]) φ] at hres
    simp only [evalTerm_var, Env.lookup_setConst_self, Env.setConst_pushBound] at hres
    exact (evalFormula_setConst_of_fresh M (ρ.pushBound x) k x φ hφf).mp hres
  | assumeStep _ ih =>
    intro ρ hbound hΓ; rw [evalFormula_mkImp]; intro hA
    refine ih ρ hbound fun C hC ↦ ?_
    rcases List.mem_cons.mp hC with rfl | htail
    · exact hA
    · exact hΓ C htail
  | thusStep hA _ ih =>
    intro ρ hbound hΓ; rw [evalFormula_mkConj]; intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact hcheck _ _ hA ρ hbound hΓ
    · exact ih ρ hbound hΓ
  | takeStep t ht hty _ ih =>
    intro ρ hbound hΓ; rw [evalFormula_mkExists]
    have hval := hcheck _ _ hty ρ hbound hΓ; rw [evalFormula_qual] at hval
    have hbody := ih ρ hbound hΓ; rw [evalFormula_instBound0 M ρ hbound t ht] at hbody
    exact ⟨evalTerm M ρ t, hval, hbody⟩
  | @considerStep Γ τ A θ k hΓf hτf hAf hθf hex _ ih =>
    intro ρ hbound hΓ
    have hexVal := hcheck _ _ hex ρ hbound hΓ; rw [evalFormula_mkExists] at hexVal
    rcases hexVal with ⟨x, hxτ, hxA⟩
    have hθ' := ih (ρ.setConst k x) hbound
      (evalCtx_instBound0_fresh M ρ hbound hΓf hτf hAf hΓ hxτ hxA)
    exact (evalFormula_setConst_of_fresh M ρ k x θ hθf).mp hθ'
  | @givenStep Γ τ A B k hΓf hτf hAf hBf _ ih =>
    intro ρ hbound hΓ; rw [evalFormula_mkImp, evalFormula_mkExists]
    rintro ⟨x, hxτ, hxA⟩
    have hB' := ih (ρ.setConst k x) hbound
      (evalCtx_instBound0_fresh M ρ hbound hΓf hτf hAf hΓ hxτ hxA)
    exact (evalFormula_setConst_of_fresh M ρ k x B hBf).mp hB'
  | @reconsiderStep Γ t τ θ k hΓf hτf htf hθf hty _ ih =>
    intro ρ hbound hΓ
    have hval := hcheck _ _ hty ρ hbound hΓ; rw [evalFormula_qual] at hval
    let x := evalTerm M ρ t; let ρ' := ρ.setConst k x
    have hctx' : ∀ C ∈ (.pred .regular eqPred [.var .const k, t] ::
        .qual (.var .const k) τ :: Γ), evalFormula M ρ' C := by
      intro C hC; rcases List.mem_cons.mp hC with rfl | hC2
      · rw [evalFormula_pred, evalTerms_cons, evalTerms_cons, evalTerms_nil,
          evalTerm_var, Env.lookup_setConst_self, heq]
        exact (evalTerm_setConst_of_fresh M ρ k x t htf).symm
      · rcases List.mem_cons.mp hC2 with rfl | htail
        · rw [evalFormula_qual, evalTerm_var, Env.lookup_setConst_self]
          exact (evalType_setConst_of_fresh M ρ k x τ hτf x).mpr hval
        · exact (evalFormula_setConst_of_fresh M ρ k x C (hΓf C htail)).mpr (hΓ C htail)
    exact (evalFormula_setConst_of_fresh M ρ k x θ hθf).mp (ih ρ' hbound hctx')
  | perCasesSuppose hdisj _ ih =>
    intro ρ hbound hΓ
    have hcases := hcheck _ _ hdisj ρ hbound hΓ; rw [evalFormula_mkDisjList] at hcases
    rcases hcases with ⟨A, hAmem, hA⟩
    refine ih A hAmem ρ hbound fun C hC ↦ ?_
    rcases List.mem_cons.mp hC with rfl | htail
    · exact hA
    · exact hΓ C htail
  | perCasesCase hdisj _ ih =>
    intro ρ hbound hΓ
    have hcases := hcheck _ _ hdisj ρ hbound hΓ; rw [evalFormula_mkDisjList] at hcases
    rcases hcases with ⟨A, hAmem, hA⟩; rw [List.mem_map] at hAmem
    rcases hAmem with ⟨⟨A', B'⟩, hp, rfl⟩
    have hB' : evalFormula M ρ B' := by
      refine ih (A', B') hp ρ hbound fun C hC ↦ ?_
      rcases List.mem_cons.mp hC with rfl | htail
      · exact hA
      · exact hΓ C htail
    rw [evalFormula_mkDisjList]
    refine ⟨mkConj [A', B'], List.mem_map.mpr ⟨(A', B'), hp, rfl⟩, ?_⟩
    rw [evalFormula_mkConj]; intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact hA
    · exact hB'

/-! ### Worked derivations and non-vacuity witnesses (`main.tex:271, 432, 435`) -/

/-- Because Mizar desugars `P ∨ Q` to `¬P → Q` (`mkOr_eq_mkImp_mkNeg`), the analyzer's
`assume ¬P` step directly proves `P ∨ Q` whenever `¬P ⊢ Q` is accepted by the checker
(`main.tex:271`). -/
public theorem or_by_assume_not_derivable (eqPred : ℕ)
    (checker : List Formula → Formula → Prop) (subty : MizarType → MizarType → Prop)
    (Γ : List Formula) (P Q : Formula) (hQ : checker (mkNeg P :: Γ) Q) :
    Cslib.Logic.InferenceSystem.DerivableIn (AnalyzerTag eqPred checker subty)
      (⟨Γ, mkOr P Q⟩ : AnalyzerState) := by
  rw [mkOr_eq_mkImp_mkNeg]
  exact Cslib.Logic.InferenceSystem.DerivableIn.fromDerivation
    (S := AnalyzerTag eqPred checker subty) (.assumeStep (.checkerStep hQ))

/-- Concrete non-vacuity witness on `zfCoreModel`: using equality index `0`, the semantic
validity checker, and semantic subtyping on `zfCoreModel`, `or_by_assume_not_derivable` yields a
valid derivation of `(0 = 1) ∨ (1 = 1)` without assuming `0 = 1` or `1 = 1` in the context. -/
public theorem analyzer_nonvacuity_zf :
    let P := Formula.pred .regular 0 [.numeral 0, .numeral 1]
    let Q := Formula.pred .regular 0 [.numeral 1, .numeral 1]
    let checker : List Formula → Formula → Prop :=
      fun Γ φ ↦ AnalyzerState.Valid zfCoreModel ⟨Γ, φ⟩
    let subty : MizarType → MizarType → Prop := IsSubtypeIn zfCoreModel
    Cslib.Logic.InferenceSystem.DerivableIn (AnalyzerTag 0 checker subty)
        (⟨[], mkOr P Q⟩ : AnalyzerState) ∧
      AnalyzerState.Valid zfCoreModel ⟨[], mkOr P Q⟩ := by
  intro P Q checker subty
  have hQ : checker [mkNeg P] Q := by intro ρ _ _; simp [Q]
  have hder := or_by_assume_not_derivable 0 checker subty [] P Q hQ
  refine ⟨hder, ?_⟩
  rcases hder with ⟨d⟩
  exact analyzerDerivation_sound zfCoreModel
    (zfCoreModel_predInterp_zero .regular) (fun _ _ h ↦ h) (fun _ _ h ↦ h) d

/-- Non-vacuity witness for `takeStep` with an internal binder (`main.tex:432`): the Fraenkel
comprehension `{ b₀ | b₀ : Nat | b₀ = 1 }` violates `TermNoBound` yet satisfies
`TermNoFreeBound` and is accepted as a witness in `takeStep`. -/
public theorem take_fraenkel_nonvacuity :
    let M : CoreModel ℕ :=
      { defaultVal := 0
        ofNat := id
        leNat := { p | p.1 ≤ p.2 }
        funInterp := fun _ _ _ ↦ 0
        predInterp := fun _ id ↦
          { args | match id, args with | 0, [x, y] => x = y | _, _ => False }
        attrInterp := fun _ _ ↦ ∅
        baseTypeInterp := fun _ id _ ↦ { _x | id = 0 ∨ id = 1 }
        fraenkelOp := fun _ ↦ 0 }
    let natMode : MizarType := .mk [] .mode 1 []
    let setMode : MizarType := .mk [] .mode 0 []
    let t : Term :=
      .fraenkel (.var .bound 0) [natMode] (.pred .regular 0 [.var .bound 0, .numeral 1])
    let goal : Formula := mkExists setMode (.pred .regular 0 [.var .bound 0, .var .bound 0])
    let checker : List Formula → Formula → Prop :=
      fun Γ φ ↦ AnalyzerState.Valid M ⟨Γ, φ⟩
    let subty : MizarType → MizarType → Prop := IsSubtypeIn M
    ¬ TermNoBound t ∧ TermNoFreeBound t ∧
      Cslib.Logic.InferenceSystem.DerivableIn (AnalyzerTag 0 checker subty)
        (⟨[], goal⟩ : AnalyzerState) ∧
      AnalyzerState.Valid M ⟨[], goal⟩ := by
  intro M natMode setMode t goal checker subty
  have hnb : ¬ TermNoBound t := by simp [t, TermNoBound, FraenkelNoBound]
  have hfb : TermNoFreeBound t := by
    simp [t, natMode, TermNoFreeBound, TermBoundWithin, FraenkelBoundWithin,
      TypeBoundWithin, AttrsBoundWithin, TermsBoundWithin, FormulaBoundWithin]
  have hqual : checker [] (.qual t setMode) := by intro ρ _ _; simp [setMode, M]
  have hbody : checker []
      (instBound0Formula t (.pred .regular 0 [.var .bound 0, .var .bound 0])) := by
    intro ρ _ _; simp [M]
  have hder : Cslib.Logic.InferenceSystem.DerivableIn (AnalyzerTag 0 checker subty)
      (AnalyzerState.mk [] goal) :=
    .fromDerivation (.takeStep t hfb hqual (.checkerStep hbody))
  refine ⟨hnb, hfb, hder, ?_⟩
  rcases hder with ⟨d⟩
  exact analyzerDerivation_sound M (fun _ _ ↦ Iff.rfl) (fun _ _ h ↦ h) (fun _ _ h ↦ h) d

/-- Non-vacuity witness for `reconsiderStep` on `zfCoreModel` (`main.tex:435`): discharging
`1 : Nat`, `reconsider c₀ = 1 as Nat;` introduces both `c₀ = 1` and `c₀ : Nat`, which then
justify `∃ x : Nat, x = 1` via `takeStep c₀`. -/
public theorem reconsider_nonvacuity_zf :
    let natMode : MizarType := .mk [] .mode 1 []
    let goal : Formula := mkExists natMode (.pred .regular 0 [.var .bound 0, .numeral 1])
    let checker : List Formula → Formula → Prop :=
      fun Γ φ ↦ AnalyzerState.Valid zfCoreModel ⟨Γ, φ⟩
    let subty : MizarType → MizarType → Prop := IsSubtypeIn zfCoreModel
    Cslib.Logic.InferenceSystem.DerivableIn (AnalyzerTag 0 checker subty)
        (⟨[], goal⟩ : AnalyzerState) ∧
      AnalyzerState.Valid zfCoreModel ⟨[], goal⟩ := by
  intro natMode goal checker subty
  have hqual : checker [] (.qual (.numeral 1) natMode) := by
    intro ρ _ _
    have hnv := ((evalFormula_qual_cons_attr zfCoreModel zfEmptyEnv (.numeral 1)
      (.mk false 0 []) natMode).mp zfCoreModel_nonvacuity.1).2
    dsimp only [natMode] at hnv ⊢
    simpa only [evalFormula_qual, evalTerm_numeral, evalType_mk, evalAttrs_nil,
      evalTerms_nil] using hnv
  let ctx : List Formula :=
    [.pred .regular 0 [.var .const 0, .numeral 1], .qual (.var .const 0) natMode]
  have hc0ty : checker ctx (.qual (.var .const 0) natMode) := by
    intro ρ _ hΓ; exact hΓ (.qual (.var .const 0) natMode) (by simp [ctx])
  have hc0eq : checker ctx
      (instBound0Formula (.var .const 0) (.pred .regular 0 [.var .bound 0, .numeral 1])) := by
    intro ρ _ hΓ
    simpa using hΓ (.pred .regular 0 [.var .const 0, .numeral 1]) (by simp [ctx])
  have hsub : AnalyzerDerivation 0 checker subty ⟨ctx, goal⟩ :=
    .takeStep (.var .const 0) (by simp [TermNoFreeBound, TermBoundWithin]) hc0ty
      (.checkerStep hc0eq)
  have hder : Cslib.Logic.InferenceSystem.DerivableIn (AnalyzerTag 0 checker subty)
      (AnalyzerState.mk [] goal) :=
    .fromDerivation (.reconsiderStep 0 (by simp)
      (by simp [natMode, TypeConstFresh, AttrsConstFresh, TermsConstFresh])
      (by simp [TermConstFresh])
      (by
        change FormulaConstFresh 0
          (.neg (.forall_ natMode (.neg (.pred .regular 0 [.var .bound 0, .numeral 1]))))
        simp [natMode, FormulaConstFresh, TypeConstFresh, AttrsConstFresh, TermsConstFresh,
          TermConstFresh])
      hqual hsub)
  refine ⟨hder, ?_⟩
  rcases hder with ⟨d⟩
  exact analyzerDerivation_sound zfCoreModel
    (zfCoreModel_predInterp_zero .regular) (fun _ _ h ↦ h) (fun _ _ h ↦ h) d

end Papers.arxiv_2304_08391
