module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Reimplementing Mizar in
   Rust", arXiv:2304.08391, https://arxiv.org/abs/2304.08391. Original paper copyright (c) 2023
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
(`arXiv:2304.08391`, `main.tex:403-444`), covering:
1. Substitution of the outermost de Bruijn level (`instBound0Formula`) by a closed term or fresh
   local constant `c_k`, together with its semantic substitution lemma (`evalFormula_instBound0`,
   `main.tex:325-326`).
2. Local constant freshness invariance (`evalFormula_setConst_of_fresh`), justifying Mizar's
   introduction of fresh constants in `let`, `consider`, `given`, and `reconsider`
   (`main.tex:326`, `main.tex:429-435`).
3. All eight analyzer natural-deduction skeleton steps (`let`, supertyping `let`, `assume`,
   `thus`, `take`, `consider`, `given`, `reconsider`, and both `suppose` and `case` forms of
   `per cases`) packaged as a `Cslib.Logic.InferenceSystem` (`main.tex:426-443`).
4. Soundness of the analyzer skeleton (`analyzerDerivation_sound`) relative to any sound checker
   oracle (`main.tex:168`, `main.tex:426-443`), plus a concrete worked derivation of `P ∨ Q` via
   `assume not P; thus Q;` (`main.tex:271`).

## Main definitions

- `Papers.arxiv_2304_08391.mkDisjList`: iterated desugared disjunction `⋁ᵢ Aᵢ`.
- `Papers.arxiv_2304_08391.instBound0Formula`: instantiate outermost de Bruijn level `b₀`
  with a closed term `t` and shift inner de Bruijn levels down by `1`.
- `Papers.arxiv_2304_08391.AnalyzerState`, `AnalyzerDerivation`, `AnalyzerTag`: analyzer
  proof states and skeleton derivation trees instantiated as a `Cslib.Logic.InferenceSystem`.

## Main results

- `Papers.arxiv_2304_08391.evalFormula_instBound0`: semantic soundness of outermost de Bruijn
  level instantiation (`main.tex:325`).
- `Papers.arxiv_2304_08391.evalFormula_setConst_of_fresh`: fresh local constant update
  preserves truth of formulas not mentioning that constant (`main.tex:326`).
- `Papers.arxiv_2304_08391.analyzerDerivation_sound`: soundness of all analyzer skeleton rules
  (`main.tex:428-443`).
- `Papers.arxiv_2304_08391.or_by_assume_not_derivable`: concrete worked derivation of `P ∨ Q`
  using `assume ¬P; thus Q;` (`main.tex:271`).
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
    (ρ.setConst k x).lookup M .const k = x := by
  simp [Env.setConst]

/-- Looking up a different constant `j ≠ k` after `setConst k x` is unchanged. -/
public theorem Env.lookup_setConst_ne {U : Type u} (M : CoreModel U) (ρ : Env U)
    {j k : ℕ} (h : j ≠ k) (x : U) :
    (ρ.setConst k x).lookup M .const j = ρ.lookup M .const j := by
  simp [Env.setConst, h]

/-- `setConst` commutes with `pushBound`. -/
public theorem Env.setConst_pushBound {U : Type u} (ρ : Env U) (k : ℕ) (x y : U) :
    (ρ.setConst k x).pushBound y = (ρ.pushBound y).setConst k x := rfl

mutual
  /-- Predicate asserting term `t` contains no bound variables (`VarKind.bound`). -/
  public def TermNoBound : Term → Prop
    | .var .bound _ => False
    | .var _ _ => True
    | .numeral _ => True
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
    | .flexConj _ _ _ => False
    | .forall_ _ _ => False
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
  /-- Term `t` does not mention local constant `c_k`. -/
  public def TermConstFresh (k : ℕ) : Term → Prop
    | .var .const j => j ≠ k
    | .var _ _ => True
    | .numeral _ => True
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
    | .var .locus _, _ => by simp
    | .var .const _, _ => by simp
    | .var .infConst _, _ => by simp
    | .var .equivClass _, _ => by simp
    | .numeral _, _ => by simp
    | .functor _ _ args, h => by
      simp only [TermNoBound] at h
      simp only [evalTerm_functor]
      congr 1
      exact evalTerms_bound_irrel M ρ bs₁ bs₂ args h
    | .privFunctor _ _ body, h => by
      simp only [TermNoBound] at h
      simp only [evalTerm_privFunctor]
      exact evalTerm_bound_irrel M ρ bs₁ bs₂ body h
    | .choice τ, h => by
      simp only [TermNoBound] at h
      simp only [evalTerm_choice]
      congr 1
      funext x
      exact propext (evalType_bound_irrel M ρ bs₁ bs₂ τ h x)
    | .fraenkel body [] guard, h => by
      simp only [TermNoBound, FraenkelNoBound] at h
      simp only [evalTerm_fraenkel]
      congr 1
      funext y
      simp only [evalFraenkelMem_nil]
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
      simp only [evalTerms_cons]
      rw [evalTerm_bound_irrel M ρ bs₁ bs₂ t h.1, evalTerms_bound_irrel M ρ bs₁ bs₂ ts h.2]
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
      simp only [AttrsNoBound] at h
      simp only [evalAttrs_cons]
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
      simp only [FormulaNoBound] at h
      simp only [evalFormula_neg]
      exact not_congr (evalFormula_bound_irrel M ρ bs₁ bs₂ ψ h)
    | .conj cs, h => by
      simp only [FormulaNoBound] at h
      simp only [evalFormula_conj]
      exact evalFormulas_bound_irrel M ρ bs₁ bs₂ cs h
    | .flexConj _ _ _, h => by simp [FormulaNoBound] at h
    | .forall_ _ _, h => by simp [FormulaNoBound] at h
    | .pred _ _ args, h => by
      simp only [FormulaNoBound] at h
      simp only [evalFormula_pred, evalTerms_bound_irrel M ρ bs₁ bs₂ args h]
    | .privPred _ _ body, h => by
      simp only [FormulaNoBound] at h
      simp only [evalFormula_privPred]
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
      (evalFormulas M { ρ with bound := bs₁ } cs ↔ evalFormulas M { ρ with bound := bs₂ } cs)
    | [], _ => by simp
    | φ :: rest, h => by
      simp only [FormulasNoBound] at h
      simp only [evalFormulas_cons]
      exact and_congr (evalFormula_bound_irrel M ρ bs₁ bs₂ φ h.1)
        (evalFormulas_bound_irrel M ρ bs₁ bs₂ rest h.2)
  termination_by cs _ => sizeOf cs
end

/-! ### Fresh local constant invariance (`main.tex:326`) -/

mutual
  /-- Updating a fresh local constant `c_k` leaves `evalTerm` unchanged. -/
  public theorem evalTerm_setConst_of_fresh {U : Type u} (M : CoreModel U) (ρ : Env U)
      (k : ℕ) (x : U) : (t : Term) → TermConstFresh k t →
      evalTerm M (ρ.setConst k x) t = evalTerm M ρ t
    | .var .const j, h => by
      simp only [TermConstFresh] at h
      simp only [evalTerm_var, Env.lookup_setConst_ne M ρ h x]
    | .var .locus _, _ => by simp [Env.setConst]
    | .var .bound _, _ => by simp [Env.setConst]
    | .var .infConst _, _ => by simp [Env.setConst]
    | .var .equivClass _, _ => by simp [Env.setConst]
    | .numeral _, _ => by simp
    | .functor _ _ args, h => by
      simp only [TermConstFresh] at h
      simp only [evalTerm_functor]
      congr 1
      exact evalTerms_setConst_of_fresh M ρ k x args h
    | .privFunctor _ _ body, h => by
      simp only [TermConstFresh] at h
      simp only [evalTerm_privFunctor]
      exact evalTerm_setConst_of_fresh M ρ k x body h
    | .choice τ, h => by
      simp only [TermConstFresh] at h
      simp only [evalTerm_choice]
      congr 1
      funext y
      exact propext (evalType_setConst_of_fresh M ρ k x τ h y)
    | .fraenkel body binders guard, h => by
      simp only [TermConstFresh] at h
      simp only [evalTerm_fraenkel]
      congr 1
      funext y
      exact propext (evalFraenkelMem_setConst_of_fresh M ρ k x body binders guard h y)
  termination_by t _ => sizeOf t

  private theorem evalTerms_setConst_of_fresh {U : Type u} (M : CoreModel U) (ρ : Env U)
      (k : ℕ) (x : U) : (ts : List Term) → TermsConstFresh k ts →
      evalTerms M (ρ.setConst k x) ts = evalTerms M ρ ts
    | [], _ => by simp
    | t :: ts, h => by
      simp only [TermsConstFresh] at h
      simp only [evalTerms_cons]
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
      simp only [FraenkelConstFresh] at h
      simp only [evalFraenkelMem_cons]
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
      simp only [AttrsConstFresh] at h
      simp only [evalAttrs_cons]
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
      (k : ℕ) (x : U) : (φ : Formula) → FormulaConstFresh k φ →
      (evalFormula M (ρ.setConst k x) φ ↔ evalFormula M ρ φ)
    | .top, _ => by simp
    | .neg ψ, h => by
      simp only [FormulaConstFresh] at h
      simp only [evalFormula_neg]
      exact not_congr (evalFormula_setConst_of_fresh M ρ k x ψ h)
    | .conj cs, h => by
      simp only [FormulaConstFresh] at h
      simp only [evalFormula_conj]
      exact evalFormulas_setConst_of_fresh M ρ k x cs h
    | .flexConj l u ψ, h => by
      simp only [FormulaConstFresh] at h
      simp only [evalFormula_flexConj, evalTerm_setConst_of_fresh M ρ k x l h.1,
        evalTerm_setConst_of_fresh M ρ k x u h.2.1]
      refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
      rw [Env.setConst_pushBound]
      exact evalFormula_setConst_of_fresh M (ρ.pushBound (M.ofNat n)) k x ψ h.2.2
    | .forall_ τ ψ, h => by
      simp only [FormulaConstFresh] at h
      simp only [evalFormula_forall]
      refine forall_congr' fun z ↦ imp_congr (evalType_setConst_of_fresh M ρ k x τ h.1 z) ?_
      rw [Env.setConst_pushBound]
      exact evalFormula_setConst_of_fresh M (ρ.pushBound z) k x ψ h.2
    | .pred _ _ args, h => by
      simp only [FormulaConstFresh] at h
      simp only [evalFormula_pred, evalTerms_setConst_of_fresh M ρ k x args h]
    | .privPred _ _ body, h => by
      simp only [FormulaConstFresh] at h
      simp only [evalFormula_privPred]
      exact evalFormula_setConst_of_fresh M ρ k x body h
    | .isAttr t χ, h => by
      simp only [FormulaConstFresh] at h
      simp only [evalFormula_isAttr, evalTerm_setConst_of_fresh M ρ k x t h.1]
      exact evalAttr_setConst_of_fresh M ρ k x χ h.2 _
    | .qual t τ, h => by
      simp only [FormulaConstFresh] at h
      simp only [evalFormula_qual, evalTerm_setConst_of_fresh M ρ k x t h.1]
      exact evalType_setConst_of_fresh M ρ k x τ h.2 _
  termination_by φ _ => sizeOf φ

  private theorem evalFormulas_setConst_of_fresh {U : Type u} (M : CoreModel U) (ρ : Env U)
      (k : ℕ) (x : U) : (cs : List Formula) → FormulasConstFresh k cs →
      (evalFormulas M (ρ.setConst k x) cs ↔ evalFormulas M ρ cs)
    | [], _ => by simp
    | φ :: rest, h => by
      simp only [FormulasConstFresh] at h
      simp only [evalFormulas_cons]
      exact and_congr (evalFormula_setConst_of_fresh M ρ k x φ h.1)
        (evalFormulas_setConst_of_fresh M ρ k x rest h.2)
  termination_by cs _ => sizeOf cs
end

/-! ### Outermost de Bruijn level instantiation `instBound0` (`main.tex:325`) -/

mutual
  /-- Instantiate outermost de Bruijn level `b₀` with term `s`, shifting `b_{i+1}` down to `b_i`. -/
  public def instBound0Term (s : Term) : Term → Term
    | .var .bound 0 => s
    | .var .bound (i + 1) => .var .bound i
    | .var k i => .var k i
    | .numeral n => .numeral n
    | .functor k id args => .functor k id (instBound0Terms s args)
    | .privFunctor id args body =>
      .privFunctor id (instBound0Terms s args) (instBound0Term s body)
    | .choice τ => .choice (instBound0Type s τ)
    | .fraenkel body binders guard =>
      .fraenkel (instBound0Term s body) (instBound0Types s binders) (instBound0Formula s guard)
  termination_by t => sizeOf t

  /-- List version of `instBound0Term`. -/
  public def instBound0Terms (s : Term) : List Term → List Term
    | [] => []
    | t :: ts => instBound0Term s t :: instBound0Terms s ts
  termination_by ts => sizeOf ts

  /-- Type-list version of `instBound0Type`. -/
  public def instBound0Types (s : Term) : List MizarType → List MizarType
    | [] => []
    | τ :: τs => instBound0Type s τ :: instBound0Types s τs
  termination_by τs => sizeOf τs

  /-- Attribute version of `instBound0Term`. -/
  public def instBound0Attr (s : Term) : Attr → Attr
    | .mk pos id args => .mk pos id (instBound0Terms s args)
  termination_by χ => sizeOf χ

  /-- Attribute-list version of `instBound0Attr`. -/
  public def instBound0Attrs (s : Term) : List Attr → List Attr
    | [] => []
    | χ :: χs => instBound0Attr s χ :: instBound0Attrs s χs
  termination_by χs => sizeOf χs

  /-- Type version of `instBound0Term`. -/
  public def instBound0Type (s : Term) : MizarType → MizarType
    | .mk attrs k id args => .mk (instBound0Attrs s attrs) k id (instBound0Terms s args)
  termination_by τ => sizeOf τ

  /-- Formula version of `instBound0Term`: instantiates outermost de Bruijn level `b₀` with `s`
  and shifts inner de Bruijn levels `b_{i+1} ↦ b_i` (`main.tex:325`). -/
  public def instBound0Formula (s : Term) : Formula → Formula
    | .top => .top
    | .neg φ => .neg (instBound0Formula s φ)
    | .conj cs => .conj (instBound0Formulas s cs)
    | .flexConj l u φ =>
      .flexConj (instBound0Term s l) (instBound0Term s u) (instBound0Formula s φ)
    | .forall_ τ φ => .forall_ (instBound0Type s τ) (instBound0Formula s φ)
    | .pred k id args => .pred k id (instBound0Terms s args)
    | .privPred id args body =>
      .privPred id (instBound0Terms s args) (instBound0Formula s body)
    | .isAttr t χ => .isAttr (instBound0Term s t) (instBound0Attr s χ)
    | .qual t τ => .qual (instBound0Term s t) (instBound0Type s τ)
  termination_by φ => sizeOf φ

  /-- Formula-list version of `instBound0Formula`. -/
  public def instBound0Formulas (s : Term) : List Formula → List Formula
    | [] => []
    | φ :: rest => instBound0Formula s φ :: instBound0Formulas s rest
  termination_by cs => sizeOf cs
end

/-- Numerals contain no bound variables. -/
@[simp]
public theorem termNoBound_numeral (n : ℕ) : TermNoBound (.numeral n) := by
  simp [TermNoBound]

/-- Instantiating `b₀` replaces `.var .bound 0` with `s`. -/
@[simp]
public theorem instBound0Term_bound_zero (s : Term) :
    instBound0Term s (.var .bound 0) = s := by
  simp [instBound0Term]

/-- Instantiating `b₀` leaves numerals unchanged. -/
@[simp]
public theorem instBound0Term_numeral (s : Term) (n : ℕ) :
    instBound0Term s (.numeral n) = .numeral n := by
  simp [instBound0Term]

/-- Instantiating `b₀` maps across functor arguments. -/
@[simp]
public theorem instBound0Term_functor (s : Term) (k : FunctorKind) (id : ℕ) (args : List Term) :
    instBound0Term s (.functor k id args) = .functor k id (instBound0Terms s args) := by
  simp [instBound0Term]

/-- Instantiating `b₀` on an empty term list returns `[]`. -/
@[simp]
public theorem instBound0Terms_nil (s : Term) : instBound0Terms s [] = [] := by
  simp [instBound0Terms]

/-- Instantiating `b₀` maps across a cons term list. -/
@[simp]
public theorem instBound0Terms_cons (s t : Term) (ts : List Term) :
    instBound0Terms s (t :: ts) = instBound0Term s t :: instBound0Terms s ts := by
  simp [instBound0Terms]

/-- Instantiating `b₀` distributes over negation. -/
@[simp]
public theorem instBound0Formula_neg (s : Term) (φ : Formula) :
    instBound0Formula s (.neg φ) = .neg (instBound0Formula s φ) := by
  simp [instBound0Formula]

/-- Instantiating `b₀` maps across predicate arguments. -/
@[simp]
public theorem instBound0Formula_pred (s : Term) (k : PredKind) (id : ℕ) (args : List Term) :
    instBound0Formula s (.pred k id args) = .pred k id (instBound0Terms s args) := by
  simp [instBound0Formula]

mutual
  private theorem evalTerm_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (hs : TermNoBound s) (bs : List U) : (t : Term) →
      evalTerm M { ρ with bound := bs } (instBound0Term s t) =
        evalTerm M { ρ with bound := evalTerm M ρ s :: bs } t
    | .var .bound 0 => by
      simp only [instBound0Term, evalTerm_var, Env.lookup_bound, List.getD_cons_zero]
      exact evalTerm_bound_irrel M ρ bs ρ.bound s hs
    | .var .bound (i + 1) => by
      simp [instBound0Term]
    | .var .locus _ => by simp [instBound0Term]
    | .var .const _ => by simp [instBound0Term]
    | .var .infConst _ => by simp [instBound0Term]
    | .var .equivClass _ => by simp [instBound0Term]
    | .numeral _ => by simp
    | .functor _ _ args => by
      simp only [instBound0Term, evalTerm_functor]
      congr 1
      exact evalTerms_instBound0_aux M ρ s hs bs args
    | .privFunctor _ _ body => by
      simp only [instBound0Term, evalTerm_privFunctor]
      exact evalTerm_instBound0_aux M ρ s hs bs body
    | .choice τ => by
      simp only [instBound0Term, evalTerm_choice]
      congr 1
      funext y
      exact propext (evalType_instBound0_aux M ρ s hs bs τ y)
    | .fraenkel body binders guard => by
      simp only [instBound0Term, evalTerm_fraenkel]
      congr 1
      funext y
      exact propext (evalFraenkelMem_instBound0_aux M ρ s hs bs body binders guard y)
  termination_by t => sizeOf t

  private theorem evalTerms_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (hs : TermNoBound s) (bs : List U) : (ts : List Term) →
      evalTerms M { ρ with bound := bs } (instBound0Terms s ts) =
        evalTerms M { ρ with bound := evalTerm M ρ s :: bs } ts
    | [] => by simp
    | t :: ts => by
      simp only [instBound0Terms, evalTerms_cons]
      rw [evalTerm_instBound0_aux M ρ s hs bs t, evalTerms_instBound0_aux M ρ s hs bs ts]
  termination_by ts => sizeOf ts

  private theorem evalFraenkelMem_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (hs : TermNoBound s) (bs : List U) (body : Term) :
      (binders : List MizarType) → (guard : Formula) → ∀ y : U,
      evalFraenkelMem M { ρ with bound := bs }
        (instBound0Term s body) (instBound0Types s binders) (instBound0Formula s guard) y ↔
      evalFraenkelMem M { ρ with bound := evalTerm M ρ s :: bs } body binders guard y
    | [], guard, y => by
      simp only [instBound0Types, evalFraenkelMem_nil,
        evalTerm_instBound0_aux M ρ s hs bs body]
      exact and_congr (evalFormula_instBound0_aux M ρ s hs bs guard) Iff.rfl
    | τ :: rest, guard, y => by
      simp only [instBound0Types, evalFraenkelMem_cons]
      refine exists_congr fun z ↦ and_congr (evalType_instBound0_aux M ρ s hs bs τ z) ?_
      change evalFraenkelMem M { ρ with bound := bs ++ [z] }
          (instBound0Term s body) (instBound0Types s rest) (instBound0Formula s guard) y ↔
        evalFraenkelMem M { ρ with bound := evalTerm M ρ s :: (bs ++ [z]) } body rest guard y
      exact evalFraenkelMem_instBound0_aux M ρ s hs (bs ++ [z]) body rest guard y
  termination_by binders guard _ => sizeOf body + sizeOf binders + sizeOf guard

  private theorem evalAttr_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (hs : TermNoBound s) (bs : List U) : (χ : Attr) → ∀ y : U,
      evalAttr M { ρ with bound := bs } (instBound0Attr s χ) y ↔
        evalAttr M { ρ with bound := evalTerm M ρ s :: bs } χ y
    | .mk true _ args, _ => by
      simp only [instBound0Attr, evalAttr_pos, evalTerms_instBound0_aux M ρ s hs bs args]
    | .mk false _ args, _ => by
      simp only [instBound0Attr, evalAttr_neg, evalTerms_instBound0_aux M ρ s hs bs args]
  termination_by χ _ => sizeOf χ

  private theorem evalAttrs_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (hs : TermNoBound s) (bs : List U) : (χs : List Attr) → ∀ y : U,
      evalAttrs M { ρ with bound := bs } (instBound0Attrs s χs) y ↔
        evalAttrs M { ρ with bound := evalTerm M ρ s :: bs } χs y
    | [], _ => by simp [instBound0Attrs]
    | χ :: χs, y => by
      simp only [instBound0Attrs, evalAttrs_cons]
      exact and_congr (evalAttr_instBound0_aux M ρ s hs bs χ y)
        (evalAttrs_instBound0_aux M ρ s hs bs χs y)
  termination_by χs _ => sizeOf χs

  private theorem evalType_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (hs : TermNoBound s) (bs : List U) : (τ : MizarType) → ∀ y : U,
      evalType M { ρ with bound := bs } (instBound0Type s τ) y ↔
        evalType M { ρ with bound := evalTerm M ρ s :: bs } τ y
    | .mk attrs _ _ args, y => by
      simp only [instBound0Type, evalType_mk, evalTerms_instBound0_aux M ρ s hs bs args]
      exact and_congr (evalAttrs_instBound0_aux M ρ s hs bs attrs y) Iff.rfl
  termination_by τ _ => sizeOf τ

  private theorem evalFormula_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (hs : TermNoBound s) (bs : List U) : (φ : Formula) →
      (evalFormula M { ρ with bound := bs } (instBound0Formula s φ) ↔
        evalFormula M { ρ with bound := evalTerm M ρ s :: bs } φ)
    | .top => by simp [instBound0Formula]
    | .neg ψ => by
      simp only [instBound0Formula, evalFormula_neg]
      exact not_congr (evalFormula_instBound0_aux M ρ s hs bs ψ)
    | .conj cs => by
      simp only [instBound0Formula, evalFormula_conj]
      exact evalFormulas_instBound0_aux M ρ s hs bs cs
    | .flexConj l u ψ => by
      simp only [instBound0Formula, evalFormula_flexConj,
        evalTerm_instBound0_aux M ρ s hs bs l, evalTerm_instBound0_aux M ρ s hs bs u]
      refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
      change evalFormula M { ρ with bound := bs ++ [M.ofNat n] } (instBound0Formula s ψ) ↔
        evalFormula M { ρ with bound := evalTerm M ρ s :: (bs ++ [M.ofNat n]) } ψ
      exact evalFormula_instBound0_aux M ρ s hs (bs ++ [M.ofNat n]) ψ
    | .forall_ τ ψ => by
      simp only [instBound0Formula, evalFormula_forall]
      refine forall_congr' fun z ↦ imp_congr (evalType_instBound0_aux M ρ s hs bs τ z) ?_
      change evalFormula M { ρ with bound := bs ++ [z] } (instBound0Formula s ψ) ↔
        evalFormula M { ρ with bound := evalTerm M ρ s :: (bs ++ [z]) } ψ
      exact evalFormula_instBound0_aux M ρ s hs (bs ++ [z]) ψ
    | .pred _ _ args => by
      simp only [instBound0Formula, evalFormula_pred, evalTerms_instBound0_aux M ρ s hs bs args]
    | .privPred _ _ body => by
      simp only [instBound0Formula, evalFormula_privPred]
      exact evalFormula_instBound0_aux M ρ s hs bs body
    | .isAttr t χ => by
      simp only [instBound0Formula, evalFormula_isAttr, evalTerm_instBound0_aux M ρ s hs bs t]
      exact evalAttr_instBound0_aux M ρ s hs bs χ _
    | .qual t τ => by
      simp only [instBound0Formula, evalFormula_qual, evalTerm_instBound0_aux M ρ s hs bs t]
      exact evalType_instBound0_aux M ρ s hs bs τ _
  termination_by φ => sizeOf φ

  private theorem evalFormulas_instBound0_aux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (s : Term) (hs : TermNoBound s) (bs : List U) : (cs : List Formula) →
      (evalFormulas M { ρ with bound := bs } (instBound0Formulas s cs) ↔
        evalFormulas M { ρ with bound := evalTerm M ρ s :: bs } cs)
    | [] => by simp [instBound0Formulas]
    | φ :: rest => by
      simp only [instBound0Formulas, evalFormulas_cons]
      exact and_congr (evalFormula_instBound0_aux M ρ s hs bs φ)
        (evalFormulas_instBound0_aux M ρ s hs bs rest)
  termination_by cs => sizeOf cs
end

/-- Semantic soundness of instantiating outermost de Bruijn level `b₀` at top level
(`ρ.bound = []`, `main.tex:325`). -/
public theorem evalFormula_instBound0 {U : Type u} (M : CoreModel U) (ρ : Env U)
    (hbound : ρ.bound = []) (s : Term) (hs : TermNoBound s) (φ : Formula) :
    evalFormula M ρ (instBound0Formula s φ) ↔
      evalFormula M (ρ.pushBound (evalTerm M ρ s)) φ := by
  have haux := evalFormula_instBound0_aux M ρ s hs [] φ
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
  ∀ ρ : Env U, ρ.bound = [] → (∀ A ∈ st.ctx, evalFormula M ρ A) → evalFormula M ρ st.thesis

/-- Semantic validity of a subtyping relation `τ₁ ⊆ τ₂` in model `M` (`main.tex:443`). -/
public def IsSubtypeIn {U : Type u} (M : CoreModel U) (τ₁ τ₂ : MizarType) : Prop :=
  ∀ ρ : Env U, ρ.bound = [] → ∀ x : U, evalType M ρ τ₁ x → evalType M ρ τ₂ x

/-- A checker oracle `checker` assigns to each context `Γ` and goal `φ` a predicate asserting
that the checker accepts `Γ ⊢ φ`. It is sound for `M` if every accepted sequent is semantically
valid in `M` (`main.tex:168`). -/
public def CheckerSound {U : Type u} (M : CoreModel U)
    (checker : List Formula → Formula → Prop) : Prop :=
  ∀ Γ φ, checker Γ φ → AnalyzerState.Valid M ⟨Γ, φ⟩

/-- Analyzer natural-deduction skeleton derivations (`main.tex:428-443`), parameterized by a
checker acceptance predicate `checker` and a subtyping relation `subty` (for supertyping `let`,
`main.tex:443`). Includes all eight skeleton steps (`let`, `assume`, `thus`, `take`, `consider`,
`given`, `reconsider`, and both `suppose` and `case` variants of `per cases`). -/
public inductive AnalyzerDerivation (checker : List Formula → Formula → Prop)
    (subty : MizarType → MizarType → Prop) : AnalyzerState → Type
  /-- Atomic checker discharge (`by` / `;`, `main.tex:337`). -/
  | checkerStep {Γ : List Formula} {φ : Formula} :
      checker Γ φ → AnalyzerDerivation checker subty ⟨Γ, φ⟩
  /-- `let x be T;` (`main.tex:429`) with optional supertyping `T ⊆ T'` (`main.tex:443`):
  transforms `∀ x : T, φ(x)` into `φ(c_k)` introducing fresh constant `c_k : T'`. -/
  | letStep {Γ : List Formula} {τ τ' : MizarType} {φ : Formula} (k : ℕ) :
      subty τ τ' →
      (∀ A ∈ Γ, FormulaConstFresh k A) →
      TypeConstFresh k τ →
      TypeConstFresh k τ' →
      FormulaConstFresh k φ →
      AnalyzerDerivation checker subty
        ⟨.qual (.var .const k) τ' :: Γ, instBound0Formula (.var .const k) φ⟩ →
      AnalyzerDerivation checker subty ⟨Γ, .forall_ τ φ⟩
  /-- `assume A;` (`main.tex:430`): transforms `A → B` into `B` pushing `A`. -/
  | assumeStep {Γ : List Formula} {A B : Formula} :
      AnalyzerDerivation checker subty ⟨A :: Γ, B⟩ →
      AnalyzerDerivation checker subty ⟨Γ, mkImp A B⟩
  /-- `thus A;` (`main.tex:431`): transforms `A ∧ B` into `B` with checker obligation `A`. -/
  | thusStep {Γ : List Formula} {A B : Formula} :
      checker Γ A →
      AnalyzerDerivation checker subty ⟨Γ, B⟩ →
      AnalyzerDerivation checker subty ⟨Γ, mkConj [A, B]⟩
  /-- `take t;` (`main.tex:432`): transforms `∃ x : τ, φ(x)` into `φ(t)` with obligation `t : τ`. -/
  | takeStep {Γ : List Formula} {τ : MizarType} {φ : Formula} (t : Term) :
      TermNoBound t →
      checker Γ (.qual t τ) →
      AnalyzerDerivation checker subty ⟨Γ, instBound0Formula t φ⟩ →
      AnalyzerDerivation checker subty ⟨Γ, mkExists τ φ⟩
  /-- `consider x being T such that A;` (`main.tex:433`): discharges `∃ x : T, A(x)` via the
  checker and introduces fresh constant `c_k : T` and `A(c_k)` while preserving thesis `θ`. -/
  | considerStep {Γ : List Formula} {τ : MizarType} {A θ : Formula} (k : ℕ) :
      (∀ C ∈ Γ, FormulaConstFresh k C) →
      TypeConstFresh k τ →
      FormulaConstFresh k A →
      FormulaConstFresh k θ →
      checker Γ (mkExists τ A) →
      AnalyzerDerivation checker subty
        ⟨instBound0Formula (.var .const k) A :: .qual (.var .const k) τ :: Γ, θ⟩ →
      AnalyzerDerivation checker subty ⟨Γ, θ⟩
  /-- `given x being T such that A;` (`main.tex:434`): transforms `(∃ x : T, A(x)) → B` into `B`
  introducing fresh constant `c_k : T` and `A(c_k)`. -/
  | givenStep {Γ : List Formula} {τ : MizarType} {A B : Formula} (k : ℕ) :
      (∀ C ∈ Γ, FormulaConstFresh k C) →
      TypeConstFresh k τ →
      FormulaConstFresh k A →
      FormulaConstFresh k B →
      AnalyzerDerivation checker subty
        ⟨instBound0Formula (.var .const k) A :: .qual (.var .const k) τ :: Γ, B⟩ →
      AnalyzerDerivation checker subty ⟨Γ, mkImp (mkExists τ A) B⟩
  /-- `reconsider x = t as T;` (`main.tex:435`): discharges `t : T` via the checker and adds
  `t : T` to the context (modeling the local constant `x = t : T`). -/
  | reconsiderStep {Γ : List Formula} {t : Term} {τ : MizarType} {θ : Formula} :
      checker Γ (.qual t τ) →
      AnalyzerDerivation checker subty ⟨.qual t τ :: Γ, θ⟩ →
      AnalyzerDerivation checker subty ⟨Γ, θ⟩
  /-- `per cases; suppose Aᵢ; ... end;` (`main.tex:438`): discharges `⋁ᵢ Aᵢ` via the checker and
  proves the unchanged thesis `θ` under each `Aᵢ`. -/
  | perCasesSuppose {Γ : List Formula} {cases : List Formula} {θ : Formula} :
      checker Γ (mkDisjList cases) →
      (∀ A ∈ cases, AnalyzerDerivation checker subty ⟨A :: Γ, θ⟩) →
      AnalyzerDerivation checker subty ⟨Γ, θ⟩
  /-- `per cases; case Aᵢ; ... end;` (`main.tex:439`): discharges `⋁ᵢ Aᵢ` via the checker and
  reduces thesis `⋁ᵢ (Aᵢ ∧ Bᵢ)` to `Bᵢ` under each `Aᵢ`. -/
  | perCasesCase {Γ : List Formula} {branches : List (Formula × Formula)} :
      checker Γ (mkDisjList (branches.map Prod.fst)) →
      (∀ p ∈ branches, AnalyzerDerivation checker subty ⟨p.1 :: Γ, p.2⟩) →
      AnalyzerDerivation checker subty
        ⟨Γ, mkDisjList (branches.map (fun p ↦ mkConj [p.1, p.2]))⟩

/-- Type-level tag packaging a checker oracle and subtyping relation for
`Cslib.Logic.InferenceSystem`. -/
public inductive AnalyzerTag (checker : List Formula → Formula → Prop)
    (subty : MizarType → MizarType → Prop) : Type
  | mk

/-- `Cslib.Logic.InferenceSystem` instance for the Mizar analyzer skeleton (`main.tex:428-443`). -/
public instance instInferenceSystemAnalyzer (checker : List Formula → Formula → Prop)
    (subty : MizarType → MizarType → Prop) :
    Cslib.Logic.InferenceSystem (AnalyzerTag checker subty) AnalyzerState where
  derivation st := AnalyzerDerivation checker subty st

/-- **Soundness of the Mizar analyzer skeleton** (`main.tex:168`, `main.tex:428-443`):
if the checker oracle is sound for model `M` and every accepted subtyping judgment holds in `M`,
then every `AnalyzerDerivation` establishes semantic validity of its `AnalyzerState`. -/
public theorem analyzerDerivation_sound {U : Type u} (M : CoreModel U)
    {checker : List Formula → Formula → Prop} {subty : MizarType → MizarType → Prop}
    (hcheck : CheckerSound M checker)
    (hsubty : ∀ τ₁ τ₂, subty τ₁ τ₂ → IsSubtypeIn M τ₁ τ₂)
    {st : AnalyzerState} (d : AnalyzerDerivation checker subty st) :
    st.Valid M := by
  induction d with
  | checkerStep hc =>
    exact hcheck _ _ hc
  | @letStep Γ τ τ' φ k hsub hΓf _ hτ'f hφf _ ih =>
    intro ρ hbound hΓ
    rw [evalFormula_forall]
    intro x hx
    have hx' : evalType M ρ τ' x := hsubty τ τ' hsub ρ hbound x hx
    let ρ' := ρ.setConst k x
    have hbound' : ρ'.bound = [] := hbound
    have hctx' : ∀ A ∈ (.qual (.var .const k) τ' :: Γ), evalFormula M ρ' A := by
      intro A hA
      rcases List.mem_cons.mp hA with rfl | htail
      · rw [evalFormula_qual, evalTerm_var, Env.lookup_setConst_self]
        exact (evalType_setConst_of_fresh M ρ k x τ' hτ'f x).mpr hx'
      · exact (evalFormula_setConst_of_fresh M ρ k x A (hΓf A htail)).mpr (hΓ A htail)
    have hres := ih ρ' hbound' hctx'
    rw [evalFormula_instBound0 M ρ' hbound' (.var .const k) (by simp [TermNoBound]) φ] at hres
    simp only [evalTerm_var, ρ', Env.lookup_setConst_self] at hres
    rw [Env.setConst_pushBound] at hres
    exact (evalFormula_setConst_of_fresh M (ρ.pushBound x) k x φ hφf).mp hres
  | assumeStep _ ih =>
    intro ρ hbound hΓ
    rw [evalFormula_mkImp]
    intro hA
    refine ih ρ hbound ?_
    intro C hC
    rcases List.mem_cons.mp hC with rfl | htail
    · exact hA
    · exact hΓ C htail
  | thusStep hA _ ih =>
    intro ρ hbound hΓ
    rw [evalFormula_mkConj]
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact hcheck _ _ hA ρ hbound hΓ
    · exact ih ρ hbound hΓ
  | takeStep t ht hty _ ih =>
    intro ρ hbound hΓ
    rw [evalFormula_mkExists]
    have hval := hcheck _ _ hty ρ hbound hΓ
    rw [evalFormula_qual] at hval
    have hbody := ih ρ hbound hΓ
    rw [evalFormula_instBound0 M ρ hbound t ht] at hbody
    exact ⟨evalTerm M ρ t, hval, hbody⟩
  | @considerStep Γ τ A θ k hΓf hτf hAf hθf hex _ ih =>
    intro ρ hbound hΓ
    have hexVal := hcheck _ _ hex ρ hbound hΓ
    rw [evalFormula_mkExists] at hexVal
    rcases hexVal with ⟨x, hxτ, hxA⟩
    let ρ' := ρ.setConst k x
    have hbound' : ρ'.bound = [] := hbound
    have hctx' : ∀ C ∈ (instBound0Formula (.var .const k) A :: .qual (.var .const k) τ :: Γ),
        evalFormula M ρ' C := by
      intro C hC
      rcases List.mem_cons.mp hC with rfl | hC2
      · rw [evalFormula_instBound0 M ρ' hbound' (.var .const k) (by simp [TermNoBound]) A]
        simp only [evalTerm_var, ρ', Env.lookup_setConst_self]
        rw [Env.setConst_pushBound]
        exact (evalFormula_setConst_of_fresh M (ρ.pushBound x) k x A hAf).mpr hxA
      · rcases List.mem_cons.mp hC2 with rfl | htail
        · rw [evalFormula_qual, evalTerm_var, Env.lookup_setConst_self]
          exact (evalType_setConst_of_fresh M ρ k x τ hτf x).mpr hxτ
        · exact (evalFormula_setConst_of_fresh M ρ k x C (hΓf C htail)).mpr (hΓ C htail)
    have hθ' := ih ρ' hbound' hctx'
    exact (evalFormula_setConst_of_fresh M ρ k x θ hθf).mp hθ'
  | @givenStep Γ τ A B k hΓf hτf hAf hBf _ ih =>
    intro ρ hbound hΓ
    rw [evalFormula_mkImp, evalFormula_mkExists]
    rintro ⟨x, hxτ, hxA⟩
    let ρ' := ρ.setConst k x
    have hbound' : ρ'.bound = [] := hbound
    have hctx' : ∀ C ∈ (instBound0Formula (.var .const k) A :: .qual (.var .const k) τ :: Γ),
        evalFormula M ρ' C := by
      intro C hC
      rcases List.mem_cons.mp hC with rfl | hC2
      · rw [evalFormula_instBound0 M ρ' hbound' (.var .const k) (by simp [TermNoBound]) A]
        simp only [evalTerm_var, ρ', Env.lookup_setConst_self]
        rw [Env.setConst_pushBound]
        exact (evalFormula_setConst_of_fresh M (ρ.pushBound x) k x A hAf).mpr hxA
      · rcases List.mem_cons.mp hC2 with rfl | htail
        · rw [evalFormula_qual, evalTerm_var, Env.lookup_setConst_self]
          exact (evalType_setConst_of_fresh M ρ k x τ hτf x).mpr hxτ
        · exact (evalFormula_setConst_of_fresh M ρ k x C (hΓf C htail)).mpr (hΓ C htail)
    have hB' := ih ρ' hbound' hctx'
    exact (evalFormula_setConst_of_fresh M ρ k x B hBf).mp hB'
  | reconsiderStep hty _ ih =>
    intro ρ hbound hΓ
    have hval := hcheck _ _ hty ρ hbound hΓ
    refine ih ρ hbound ?_
    intro C hC
    rcases List.mem_cons.mp hC with rfl | htail
    · exact hval
    · exact hΓ C htail
  | perCasesSuppose hdisj _ ih =>
    intro ρ hbound hΓ
    have hcases := hcheck _ _ hdisj ρ hbound hΓ
    rw [evalFormula_mkDisjList] at hcases
    rcases hcases with ⟨A, hAmem, hA⟩
    refine ih A hAmem ρ hbound ?_
    intro C hC
    rcases List.mem_cons.mp hC with rfl | htail
    · exact hA
    · exact hΓ C htail
  | perCasesCase hdisj _ ih =>
    intro ρ hbound hΓ
    have hcases := hcheck _ _ hdisj ρ hbound hΓ
    rw [evalFormula_mkDisjList] at hcases
    rcases hcases with ⟨A, hAmem, hA⟩
    rw [List.mem_map] at hAmem
    rcases hAmem with ⟨⟨A', B'⟩, hp, rfl⟩
    have hB' : evalFormula M ρ B' := by
      refine ih (A', B') hp ρ hbound ?_
      intro C hC
      rcases List.mem_cons.mp hC with rfl | htail
      · exact hA
      · exact hΓ C htail
    rw [evalFormula_mkDisjList]
    refine ⟨mkConj [A', B'], List.mem_map.mpr ⟨(A', B'), hp, rfl⟩, ?_⟩
    rw [evalFormula_mkConj]
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact hA
    · exact hB'

/-! ### Worked derivation: proving `P ∨ Q` via `assume not P; thus Q;` (`main.tex:271`) -/

/-- Because Mizar desugars `P ∨ Q` to `¬P → Q` (`mkOr_eq_mkImp_mkNeg`), the analyzer's
`assume ¬P` step directly proves `P ∨ Q` whenever `¬P ⊢ Q` is accepted by the checker
(`main.tex:271`). -/
public theorem or_by_assume_not_derivable
    (checker : List Formula → Formula → Prop)
    (subty : MizarType → MizarType → Prop)
    (Γ : List Formula) (P Q : Formula)
    (hQ : checker (mkNeg P :: Γ) Q) :
    Cslib.Logic.InferenceSystem.DerivableIn (AnalyzerTag checker subty)
      (⟨Γ, mkOr P Q⟩ : AnalyzerState) := by
  rw [mkOr_eq_mkImp_mkNeg]
  exact Cslib.Logic.InferenceSystem.DerivableIn.fromDerivation
    (S := AnalyzerTag checker subty) (.assumeStep (.checkerStep hQ))

/-- Concrete non-vacuity witness on `zfCoreModel`: using the semantic validity checker and
semantic subtyping on `zfCoreModel`, `or_by_assume_not_derivable` yields a valid derivation of
`(0 = 1) ∨ (1 = 1)` without assuming `0 = 1` or `1 = 1` in the context. -/
public theorem analyzer_nonvacuity_zf :
    let P := Formula.pred .regular 0 [.numeral 0, .numeral 1]
    let Q := Formula.pred .regular 0 [.numeral 1, .numeral 1]
    let checker : List Formula → Formula → Prop := fun Γ φ ↦ AnalyzerState.Valid zfCoreModel ⟨Γ, φ⟩
    let subty : MizarType → MizarType → Prop := IsSubtypeIn zfCoreModel
    Cslib.Logic.InferenceSystem.DerivableIn (AnalyzerTag checker subty)
        (⟨[], mkOr P Q⟩ : AnalyzerState) ∧
      AnalyzerState.Valid zfCoreModel ⟨[], mkOr P Q⟩ := by
  intro P Q checker subty
  have hQ : checker [mkNeg P] Q := by
    intro ρ _ _
    simp [Q]
  have hder := or_by_assume_not_derivable checker subty [] P Q hQ
  refine ⟨hder, ?_⟩
  rcases hder with ⟨d⟩
  exact analyzerDerivation_sound zfCoreModel (fun _ _ h ↦ h) (fun _ _ h ↦ h) d

end Papers.arxiv_2304_08391
