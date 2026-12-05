module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liye Guo, Cynthia Kop, "Higher-Order LCTRSs
   and Their Termination", arXiv:2307.13519, https://arxiv.org/abs/2307.13519. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2307_13519.Syntax

import Cslib.Foundations.Relation.Confluence
import Cslib.Foundations.Relation.Termination

/-!
# LCSTRS Semantics, Rewriting, Calculation Confluence, and Abstract Termination

This module formalizes the semantics and rewrite relation of LCSTRSs from Section 2 and the
abstract termination notions from Section 3 of *Higher-Order LCTRSs and Their Termination*
(`arXiv:2307.13519`, lines 210–289, 342–383, 464–493).

## Main definitions

- `TheoryTy.interp` and `Interpretation`: theory-sort carrier families, theory-symbol
  interpretations bijective on values, and Boolean interpretation (`⊥ ↦ false`, `⊤ ↦ true`).
- `Interpretation.evalGround`, `Interpretation.evalSort`, `Interpretation.evalBool`:
  interpretation of ground theory terms.
- `LogicalConstraint`, `Interpretation.evalConstraint`, and `Entails` (`φ ⊨ φ'`).
- `RewriteRule`, `Respects`, `IsCalcRoot`, `RewriteStep` (`→_R`), `CalcStep` (`→_∅`), and
  `CalcJoinable` (`↓_∅`).
- `IsTypePreserving`, `Orients`, and `IsRuleMonotonic` (Section 3, `main.tex:369-382`).

## Main results

- `calcStep_terminating`: `→_∅` is terminating because every calculation step strictly decreases
  term size (`main.tex:491-492`).
- `calcStep_confluent` and `calcStep_convergent`: `→_∅` is confluent and convergent, yielding
  unique normal forms `calcNf` with `CalcJoinable I s t ↔ calcNf I s = calcNf I t`.
- `evalGround_calcSteps_value`: every ground theory term of a theory sort reduces via `→_∅*` to
  the unique value with the same interpretation.
- `terminating_of_orienting_relation`: abstract LCSTRS termination criterion showing that a
  type-preserving, rule-monotonic, terminating relation orienting every rule in `R` and absorbing
  `→_∅` on the left implies `Relation.Terminating (RewriteStep I R)`.
-/

public section

namespace Papers.arxiv_2307_13519

universe u v

/-- Interpretation of a theory type as an iterated function space over the sort carriers. -/
@[expose] def TheoryTy.interp {Sϑ : Type u} (Carrier : Sϑ → Type v) : TheoryTy Sϑ → Type v
  | .sort s => Carrier s
  | .arr s B => Carrier s → B.interp Carrier

/-- Theory symbols of a given theory sort `s` (i.e., values of sort `s`). -/
abbrev Signature.ValueOfSort (sig : Signature.{u}) (s : sig.TheorySort) : Type u :=
  { f : sig.FunSym // sig.isTheoryFun f ∧ sig.funTy f = .sort s.1 }

/-- Transport a theory-type interpretation along an equality `A = B`. -/
@[expose] def castTyInterp {sig : Signature.{u}} {Carrier : sig.TheorySort → Type v}
    {A B : Ty sig.BaseSort} {hA : IsTheoryTy sig.isTheorySort A}
    (heq : A = B) (x : (A.toTheoryTy hA).interp Carrier) :
    (B.toTheoryTy (heq ▸ hA)).interp Carrier := by
  subst heq
  exact x

@[simp]
theorem castTyInterp_rfl {sig : Signature.{u}} {Carrier : sig.TheorySort → Type v}
    {A : Ty sig.BaseSort} {hA : IsTheoryTy sig.isTheorySort A}
    (x : (A.toTheoryTy hA).interp Carrier) :
    castTyInterp (Carrier := Carrier) rfl x = x := by rfl

/-- Composing two `castTyInterp` transports. -/
theorem castTyInterp_trans {sig : Signature.{u}} {Carrier : sig.TheorySort → Type v}
    {A B C : Ty sig.BaseSort} {hA : IsTheoryTy sig.isTheorySort A}
    (h1 : A = B) (h2 : B = C) (x : (A.toTheoryTy hA).interp Carrier) :
    castTyInterp (Carrier := Carrier) h2 (castTyInterp (Carrier := Carrier) h1 x) =
      castTyInterp (Carrier := Carrier) (h1.trans h2) x := by
  subst h1
  subst h2
  rfl

/-- Transport a theory-type interpretation along an equality `A = .sort s.1`. -/
@[expose] def castSortInterp {sig : Signature.{u}} {Carrier : sig.TheorySort → Type v}
    {A : Ty sig.BaseSort} {hA : IsTheoryTy sig.isTheorySort A} {s : sig.TheorySort}
    (heq : A = .sort s.1) (x : (A.toTheoryTy hA).interp Carrier) : Carrier s := by
  subst heq
  exact x

@[simp]
theorem castSortInterp_rfl {sig : Signature.{u}} {Carrier : sig.TheorySort → Type v}
    {s : sig.TheorySort} {hA : IsTheoryTy sig.isTheorySort (.sort s.1)}
    (x : ((Ty.sort s.1).toTheoryTy hA).interp Carrier) :
    castSortInterp (Carrier := Carrier) (s := s) rfl x = x := by rfl

/-- `castSortInterp` agrees with `castTyInterp` when the target type is a base theory sort. -/
theorem castSortInterp_eq_castTyInterp {sig : Signature.{u}} {Carrier : sig.TheorySort → Type v}
    {A : Ty sig.BaseSort} {hA : IsTheoryTy sig.isTheorySort A} {s : sig.TheorySort}
    (heq : A = .sort s.1) (x : (A.toTheoryTy hA).interp Carrier) :
    castSortInterp (Carrier := Carrier) (s := s) heq x =
      castTyInterp (Carrier := Carrier) heq x := by
  subst heq
  rfl

/-- Composing `castTyInterp` with `castSortInterp`. -/
theorem castSortInterp_castTyInterp {sig : Signature.{u}} {Carrier : sig.TheorySort → Type v}
    {A B : Ty sig.BaseSort} {hA : IsTheoryTy sig.isTheorySort A} {s : sig.TheorySort}
    (h1 : A = B) (h2 : B = .sort s.1) (x : (A.toTheoryTy hA).interp Carrier) :
    castSortInterp (Carrier := Carrier) (s := s) h2 (castTyInterp (Carrier := Carrier) h1 x) =
      castSortInterp (Carrier := Carrier) (s := s) (h1.trans h2) x := by
  subst h1
  subst h2
  rfl

/-- Semantic interpretation of the theory sorts and theory symbols of a signature `sig`. -/
structure Interpretation (sig : Signature.{u}) : Type (max u (v + 1)) where
  /-- Carrier set `X_A` for each theory sort `A ∈ S_ϑ`. -/
  Carrier : sig.TheorySort → Type v
  /-- Interpretation `⟦f⟧` of each theory function symbol `f ∈ F_ϑ`. -/
  funInterp : ∀ (f : sig.FunSym) (hf : sig.isTheoryFun f),
    ((sig.funTy f).toTheoryTy (sig.theoryFun_isTheoryTy f hf)).interp Carrier
  /-- On each theory sort `s`, `⟦·⟧` is a bijection from values of sort `s` to `Carrier s`. -/
  value_bijective : ∀ s : sig.TheorySort,
    Function.Bijective (fun v : sig.ValueOfSort s ↦
      castSortInterp (Carrier := Carrier) (s := s) v.2.2 (funInterp v.1 v.2.1))
  /-- Identification of `X_𝔹` with `Bool = {0, 1}`. -/
  boolEquiv : Carrier sig.boolTheorySort ≃ Bool
  /-- `⟦⊥⟧ = 0` (`false`). -/
  bot_interp : boolEquiv (castSortInterp (Carrier := Carrier) (s := sig.boolTheorySort)
    sig.botSym_ty (funInterp sig.botSym sig.botSym_theory)) = false
  /-- `⟦⊤⟧ = 1` (`true`). -/
  top_interp : boolEquiv (castSortInterp (Carrier := Carrier) (s := sig.boolTheorySort)
    sig.topSym_ty (funInterp sig.topSym sig.topSym_theory)) = true

namespace Interpretation

variable {sig : Signature.{u}} (I : Interpretation.{u, v} sig)

private theorem isTheoryTy_of_pre_ground_theory {p : PreTerm sig.FunSym sig.Var}
    {A : Ty sig.BaseSort} (hty : sig.HasType p A) (hgt : p.IsTheory sig.isTheoryFun ∧ p.vars = ∅) :
    IsTheoryTy sig.isTheorySort A :=
  Term.isTheoryTy_of_isTheory_of_isGround ⟨p, A, hty⟩
    ((Term.isTheory_iff_pre _).mpr hgt.1)
    ((Term.isGround_iff _).mpr ((Term.vars_eq_pre_vars _).trans hgt.2))

private noncomputable def evalGroundAux (I : Interpretation.{u, v} sig) :
    ∀ {p : PreTerm sig.FunSym sig.Var} {A : Ty sig.BaseSort}
      (_hty : sig.HasType p A) (_hgt : p.IsTheory sig.isTheoryFun ∧ p.vars = ∅)
      (hA : IsTheoryTy sig.isTheorySort A),
      (A.toTheoryTy hA).interp I.Carrier
  | .funSym f, A, hty, hgt, _ =>
    have heq : sig.funTy f = A := by cases hty; rfl
    have hf : sig.isTheoryFun f := (PreTerm.isTheory_funSym sig.isTheoryFun f).mp hgt.1
    castTyInterp (Carrier := I.Carrier) heq (I.funInterp f hf)
  | .var x, _, _, hgt, _ =>
    False.elim (by
      have hx : x ∈ (PreTerm.var (F := sig.FunSym) x).vars := by
        rw [PreTerm.vars_var]
        exact Set.mem_singleton x
      rw [hgt.2] at hx
      exact hx)
  | .app p₀ p₁, B, hty, hgt, hB =>
    have hex : ∃ A, sig.HasType p₀ (.arr A B) ∧ sig.HasType p₁ A := by
      cases hty with | app h0 h1 => exact ⟨_, h0, h1⟩
    let A := Classical.choose hex
    have hspec := Classical.choose_spec hex
    have hth := (PreTerm.isTheory_app_iff sig.isTheoryFun p₀ p₁).mp hgt.1
    have hgr := Set.union_empty_iff.mp (by rw [← PreTerm.vars_app]; exact hgt.2)
    have hgt₀ : p₀.IsTheory sig.isTheoryFun ∧ p₀.vars = ∅ := ⟨hth.1, hgr.1⟩
    have hgt₁ : p₁.IsTheory sig.isTheoryFun ∧ p₁.vars = ∅ := ⟨hth.2, hgr.2⟩
    have hAB : IsTheoryTy sig.isTheorySort (.arr A B) :=
      isTheoryTy_of_pre_ground_theory hspec.1 hgt₀
    match hAeq : A with
    | .sort s =>
      have hs : sig.isTheorySort s := by
        have hAB' : IsTheoryTy sig.isTheorySort (.arr (.sort s) B) := hAeq ▸ hAB
        exact hAB'.dom_isTheorySort
      have hAB' : IsTheoryTy sig.isTheorySort (.arr (.sort s) B) := .arr hs hB
      have hf : I.Carrier ⟨s, hs⟩ → (B.toTheoryTy hB).interp I.Carrier :=
        evalGroundAux I (hAeq ▸ hspec.1) hgt₀ hAB'
      have ha : I.Carrier ⟨s, hs⟩ :=
        evalGroundAux I (hAeq ▸ hspec.2) hgt₁ (.sort hs)
      hf ha
    | .arr C D =>
      False.elim (by
        have hAB' : IsTheoryTy sig.isTheorySort (.arr (.arr C D) B) := hAeq ▸ hAB
        cases hAB')

/-- Interpretation `⟦t⟧` of a ground theory term `t`. -/
noncomputable def evalGround (t : Term sig) (hgt : t.IsGroundTheory) :
    (t.ty.toTheoryTy
      (Term.isTheoryTy_of_isTheory_of_isGround t hgt.is_theory hgt.is_ground)).interp I.Carrier :=
  evalGroundAux I t.has_type
    ⟨(Term.isTheory_iff_pre t).mp hgt.is_theory,
     (Term.vars_eq_pre_vars t).symm.trans ((Term.isGround_iff t).mp hgt.is_ground)⟩
    (Term.isTheoryTy_of_isTheory_of_isGround t hgt.is_theory hgt.is_ground)

/-- Interpretation of a ground theory term of a base theory sort `s`. -/
noncomputable def evalSort (t : Term sig) (hgt : t.IsGroundTheory) (s : sig.TheorySort)
    (hty : t.ty = .sort s.1) : I.Carrier s :=
  castSortInterp (Carrier := I.Carrier) (s := s) hty (I.evalGround t hgt)

/-- Boolean interpretation of a ground theory term of sort `𝔹`. -/
noncomputable def evalBool (t : Term sig) (hgt : t.IsGroundTheory)
    (hty : t.ty = .sort sig.boolSort) : Bool :=
  I.boolEquiv (I.evalSort t hgt sig.boolTheorySort hty)

private theorem evalGround_of_pre_funSym {t : Term sig} {f : sig.FunSym}
    (hpre : t.pre = .funSym f) (hty : t.ty = sig.funTy f) (hgt : t.IsGroundTheory) :
    castTyInterp (Carrier := I.Carrier) hty (I.evalGround t hgt) =
      I.funInterp f (by
        have h1 := (Term.isTheory_iff_pre t).mp hgt.is_theory
        rw [hpre, PreTerm.isTheory_funSym] at h1
        exact h1) := by
  cases t with | mk p A ht =>
  dsimp only at hpre hty
  subst hpre
  subst hty
  rfl

/-- Interpretation of a theory function symbol equals `I.funInterp`. -/
theorem evalGround_funSym (f : sig.FunSym) (hgt : (Term.funSym sig f).IsGroundTheory) :
    castTyInterp (Carrier := I.Carrier) (Term.ty_funSym f)
      (I.evalGround (Term.funSym sig f) hgt) =
      I.funInterp f ((Term.isTheory_funSym f).mp hgt.is_theory) :=
  I.evalGround_of_pre_funSym (Term.pre_funSym f) (Term.ty_funSym f) hgt

private theorem evalGroundAux_app {p₀ p₁ : PreTerm sig.FunSym sig.Var}
    {s : sig.TheorySort} {B : Ty sig.BaseSort}
    (ht₀ : sig.HasType p₀ (.arr (.sort s.1) B)) (ht₁ : sig.HasType p₁ (.sort s.1))
    (hgt : (p₀.app p₁).IsTheory sig.isTheoryFun ∧ (p₀.app p₁).vars = ∅)
    (hgt₀ : p₀.IsTheory sig.isTheoryFun ∧ p₀.vars = ∅)
    (hgt₁ : p₁.IsTheory sig.isTheoryFun ∧ p₁.vars = ∅)
    (hB : IsTheoryTy sig.isTheorySort B) :
    evalGroundAux I (.app ht₀ ht₁) hgt hB =
      (evalGroundAux I ht₀ hgt₀ (.arr s.2 hB)) (evalGroundAux I ht₁ hgt₁ (.sort s.2)) := by
  conv_lhs => unfold evalGroundAux
  dsimp only
  split
  · rename_i s' _ _ hAeq _
    have hs' : s' = s.1 := by
      have hsp := Classical.choose_spec
        (⟨.sort s.1, ht₀, ht₁⟩ : ∃ A, sig.HasType p₀ (.arr A B) ∧ sig.HasType p₁ A)
      have huniq : Classical.choose
          (⟨.sort s.1, ht₀, ht₁⟩ : ∃ A, sig.HasType p₀ (.arr A B) ∧ sig.HasType p₁ A) =
          .sort s.1 := sig.hasType_unique hsp.2 ht₁
      have heq := hAeq.symm.trans huniq
      injection heq
    subst hs'
    rfl
  · rename_i C D _ _ hAeq _
    have hsp := Classical.choose_spec
      (⟨.sort s.1, ht₀, ht₁⟩ : ∃ A, sig.HasType p₀ (.arr A B) ∧ sig.HasType p₁ A)
    have huniq : Classical.choose
        (⟨.sort s.1, ht₀, ht₁⟩ : ∃ A, sig.HasType p₀ (.arr A B) ∧ sig.HasType p₁ A) =
        .sort s.1 := sig.hasType_unique hsp.2 ht₁
    have := hAeq.symm.trans huniq
    cases this

private theorem evalGround_of_pre_app {u t₀ t₁ : Term sig} {s : sig.TheorySort}
    {B : Ty sig.BaseSort} (hpre : u.pre = t₀.pre.app t₁.pre) (hty : u.ty = B)
    (h₀ : t₀.ty = .arr (.sort s.1) B) (h₁ : t₁.ty = .sort s.1)
    (hgt : u.IsGroundTheory) (hgt₀ : t₀.IsGroundTheory) (hgt₁ : t₁.IsGroundTheory) :
    castTyInterp (Carrier := I.Carrier) hty (I.evalGround u hgt) =
      (castTyInterp (Carrier := I.Carrier) h₀ (I.evalGround t₀ hgt₀) :
        I.Carrier s → (B.toTheoryTy
          (hty ▸ Term.isTheoryTy_of_isTheory_of_isGround u hgt.is_theory hgt.is_ground)).interp
            I.Carrier)
      (I.evalSort t₁ hgt₁ s h₁) := by
  cases u with | mk pu Au htu =>
  cases t₀ with | mk p₀ A₀ ht₀ =>
  cases t₁ with | mk p₁ A₁ ht₁ =>
  dsimp only at hpre hty h₀ h₁
  subst hpre
  subst hty
  subst h₀
  subst h₁
  unfold evalGround evalSort
  dsimp only [castTyInterp_rfl, castSortInterp_rfl]
  exact evalGroundAux_app I ht₀ ht₁
    ⟨(Term.isTheory_iff_pre _).mp hgt.is_theory,
     (Term.vars_eq_pre_vars _).symm.trans ((Term.isGround_iff _).mp hgt.is_ground)⟩
    ⟨(Term.isTheory_iff_pre _).mp hgt₀.is_theory,
     (Term.vars_eq_pre_vars _).symm.trans ((Term.isGround_iff _).mp hgt₀.is_ground)⟩
    ⟨(Term.isTheory_iff_pre _).mp hgt₁.is_theory,
     (Term.vars_eq_pre_vars _).symm.trans ((Term.isGround_iff _).mp hgt₁.is_ground)⟩ _

/-- Interpretation of a ground theory application `t₀ t₁` equals `⟦t₀⟧(⟦t₁⟧)`. -/
theorem evalGround_app {t₀ t₁ : Term sig} {s : sig.TheorySort} {B : Ty sig.BaseSort}
    (h₀ : t₀.ty = .arr (.sort s.1) B) (h₁ : t₁.ty = .sort s.1)
    (happ : t₀.ty = .arr t₁.ty B) (hgt : (t₀.app t₁ happ).IsGroundTheory)
    (hgt₀ : t₀.IsGroundTheory) (hgt₁ : t₁.IsGroundTheory) :
    castTyInterp (Carrier := I.Carrier) (Term.ty_app t₀ t₁ happ)
      (I.evalGround (t₀.app t₁ happ) hgt) =
      (castTyInterp (Carrier := I.Carrier) h₀ (I.evalGround t₀ hgt₀) :
        I.Carrier s → (B.toTheoryTy
          (Term.ty_app t₀ t₁ happ ▸
            Term.isTheoryTy_of_isTheory_of_isGround (t₀.app t₁ happ) hgt.is_theory
              hgt.is_ground)).interp I.Carrier)
      (I.evalSort t₁ hgt₁ s h₁) :=
  I.evalGround_of_pre_app (Term.pre_app t₀ t₁ happ) (Term.ty_app t₀ t₁ happ) h₀ h₁ hgt hgt₀ hgt₁

/-- Evaluation of a 1-argument ground theory application at a base theory sort. -/
theorem evalSort_app {t₀ t₁ : Term sig} {s r : sig.TheorySort}
    (h₀ : t₀.ty = .arr (.sort s.1) (.sort r.1)) (h₁ : t₁.ty = .sort s.1)
    (happ : t₀.ty = .arr t₁.ty (.sort r.1)) (hgt : (t₀.app t₁ happ).IsGroundTheory)
    (hgt₀ : t₀.IsGroundTheory) (hgt₁ : t₁.IsGroundTheory) :
    I.evalSort (t₀.app t₁ happ) hgt r (Term.ty_app t₀ t₁ happ) =
      (castTyInterp (Carrier := I.Carrier) h₀ (I.evalGround t₀ hgt₀) : I.Carrier s → I.Carrier r)
        (I.evalSort t₁ hgt₁ s h₁) := by
  unfold evalSort
  rw [castSortInterp_eq_castTyInterp]
  exact I.evalGround_app h₀ h₁ happ hgt hgt₀ hgt₁

/-- Evaluation of a binary theory function symbol applied to two ground theory terms. -/
theorem evalSort_app₂ {f : sig.FunSym} {t₁ t₂ : Term sig} {s₁ s₂ r : sig.TheorySort}
    (hf : sig.isTheoryFun f)
    (hf_ty : sig.funTy f = .arr (.sort s₁.1) (.arr (.sort s₂.1) (.sort r.1)))
    (h₁ : t₁.ty = .sort s₁.1) (h₂ : t₂.ty = .sort s₂.1)
    (ha₁ : (Term.funSym sig f).ty = .arr t₁.ty (.arr (.sort s₂.1) (.sort r.1)))
    (ha₂ : ((Term.funSym sig f).app t₁ ha₁).ty = .arr t₂.ty (.sort r.1))
    (hgt : (((Term.funSym sig f).app t₁ ha₁).app t₂ ha₂).IsGroundTheory)
    (hgt₁ : t₁.IsGroundTheory) (hgt₂ : t₂.IsGroundTheory) :
    I.evalSort (((Term.funSym sig f).app t₁ ha₁).app t₂ ha₂) hgt r (Term.ty_app _ _ ha₂) =
      (castTyInterp (Carrier := I.Carrier) hf_ty (I.funInterp f hf) :
        I.Carrier s₁ → I.Carrier s₂ → I.Carrier r)
        (I.evalSort t₁ hgt₁ s₁ h₁) (I.evalSort t₂ hgt₂ s₂ h₂) := by
  have hgtf : (Term.funSym sig f).IsGroundTheory := Term.IsGroundTheory.funSym hf
  have hgt0 : ((Term.funSym sig f).app t₁ ha₁).IsGroundTheory :=
    Term.IsGroundTheory.app ha₁ hgtf hgt₁
  rw [I.evalSort_app (s := s₂) (r := r) (Term.ty_app _ _ ha₁) h₂ ha₂ hgt hgt0 hgt₂]
  have hinner := I.evalGround_app (s := s₁) (B := .arr (.sort s₂.1) (.sort r.1))
    ((Term.ty_funSym f).trans hf_ty) h₁ ha₁ hgt0 hgtf hgt₁
  rw [hinner, ← castTyInterp_trans (Term.ty_funSym f) hf_ty, I.evalGround_funSym f hgtf]

/-- `evalSort` of a value symbol equals `castSortInterp (I.funInterp f hf)`. -/
theorem evalSort_funSym (f : sig.FunSym) (hf : sig.isTheoryFun f) (s : sig.TheorySort)
    (hty : sig.funTy f = .sort s.1) (hgt : (Term.funSym sig f).IsGroundTheory) :
    I.evalSort (Term.funSym sig f) hgt s ((Term.ty_funSym f).trans hty) =
      castSortInterp (Carrier := I.Carrier) (s := s) hty (I.funInterp f hf) := by
  unfold evalSort
  rw [← castSortInterp_castTyInterp (Term.ty_funSym f) hty, I.evalGround_funSym f hgt]

/-- `evalSort` is extensional in equal terms. -/
theorem evalSort_congr {t₁ t₂ : Term sig} (heq : t₁ = t₂) (s : sig.TheorySort)
    (hgt₁ : t₁.IsGroundTheory) (hgt₂ : t₂.IsGroundTheory)
    (ht₁ : t₁.ty = .sort s.1) (ht₂ : t₂.ty = .sort s.1) :
    I.evalSort t₁ hgt₁ s ht₁ = I.evalSort t₂ hgt₂ s ht₂ := by
  subst heq
  rfl

/-- `evalBool` of `⊥` is `false`. -/
@[simp]
theorem evalBool_bot : I.evalBool (Term.bot sig) (Term.isValue_bot sig).isGroundTheory
    Term.ty_bot = false := by
  unfold evalBool
  have hbot : Term.bot sig = Term.funSym sig sig.botSym :=
    Term.ext (Term.pre_bot.trans (Term.pre_funSym sig.botSym).symm)
  rw [I.evalSort_congr hbot sig.boolTheorySort _ (Term.IsGroundTheory.funSym sig.botSym_theory)
    Term.ty_bot ((Term.ty_funSym sig.botSym).trans sig.botSym_ty)]
  rw [I.evalSort_funSym sig.botSym sig.botSym_theory sig.boolTheorySort sig.botSym_ty]
  exact I.bot_interp

/-- `evalBool` of `⊤` is `true`. -/
@[simp]
theorem evalBool_top : I.evalBool (Term.top sig) (Term.isValue_top sig).isGroundTheory
    Term.ty_top = true := by
  unfold evalBool
  have htop : Term.top sig = Term.funSym sig sig.topSym :=
    Term.ext (Term.pre_top.trans (Term.pre_funSym sig.topSym).symm)
  rw [I.evalSort_congr htop sig.boolTheorySort _ (Term.IsGroundTheory.funSym sig.topSym_theory)
    Term.ty_top ((Term.ty_funSym sig.topSym).trans sig.topSym_ty)]
  rw [I.evalSort_funSym sig.topSym sig.topSym_theory sig.boolTheorySort sig.topSym_ty]
  exact I.top_interp

/-- The unique value symbol of sort `s` whose interpretation is `x : I.Carrier s`. -/
noncomputable def valueSymOfElem (s : sig.TheorySort) (x : I.Carrier s) : sig.ValueOfSort s :=
  Classical.choose ((I.value_bijective s).2 x)

/-- The unique value term of sort `s` whose interpretation is `x : I.Carrier s`. -/
noncomputable def valueOfElem (s : sig.TheorySort) (x : I.Carrier s) : Term sig :=
  Term.funSym sig (I.valueSymOfElem s x).1

/-- `valueOfElem s x` is a value. -/
theorem valueOfElem_isValue (s : sig.TheorySort) (x : I.Carrier s) :
    (I.valueOfElem s x).IsValue := by
  rw [Term.isValue_iff]
  refine ⟨(I.valueSymOfElem s x).1, rfl, (I.valueSymOfElem s x).2.1, ?_⟩
  rw [(I.valueSymOfElem s x).2.2]
  exact s.2

/-- `valueOfElem s x` has type `.sort s.1`. -/
theorem valueOfElem_ty (s : sig.TheorySort) (x : I.Carrier s) :
    (I.valueOfElem s x).ty = .sort s.1 :=
  (Term.ty_funSym _).trans (I.valueSymOfElem s x).2.2

/-- `valueOfElem s x` interprets to `x`. -/
theorem evalSort_valueOfElem (s : sig.TheorySort) (x : I.Carrier s)
    (hgt : (I.valueOfElem s x).IsGroundTheory) :
    I.evalSort (I.valueOfElem s x) hgt s (I.valueOfElem_ty s x) = x := by
  have heq := I.evalSort_funSym (I.valueSymOfElem s x).1 (I.valueSymOfElem s x).2.1 s
    (I.valueSymOfElem s x).2.2 hgt
  exact heq.trans (Classical.choose_spec ((I.value_bijective s).2 x))

/-- Two values of the same theory sort with equal interpretations are identical terms. -/
theorem value_eq_of_evalSort_eq {v₁ v₂ : Term sig} (hv₁ : v₁.IsValue) (hv₂ : v₂.IsValue)
    (s : sig.TheorySort) (h₁ : v₁.ty = .sort s.1) (h₂ : v₂.ty = .sort s.1)
    (heq : I.evalSort v₁ hv₁.isGroundTheory s h₁ = I.evalSort v₂ hv₂.isGroundTheory s h₂) :
    v₁ = v₂ := by
  rcases (Term.isValue_iff v₁).mp hv₁ with ⟨f₁, rfl, hvs₁⟩
  rcases (Term.isValue_iff v₂).mp hv₂ with ⟨f₂, rfl, hvs₂⟩
  have h1' : sig.funTy f₁ = .sort s.1 := (Term.ty_funSym f₁).symm.trans h₁
  have h2' : sig.funTy f₂ = .sort s.1 := (Term.ty_funSym f₂).symm.trans h₂
  have heq1 := I.evalSort_funSym f₁ hvs₁.is_theory s h1' hv₁.isGroundTheory
  have heq2 := I.evalSort_funSym f₂ hvs₂.is_theory s h2' hv₂.isGroundTheory
  have hinj := (I.value_bijective s).1
  have hsub : (⟨f₁, hvs₁.is_theory, h1'⟩ : sig.ValueOfSort s) = ⟨f₂, hvs₂.is_theory, h2'⟩ :=
    hinj (heq1.symm.trans (heq.trans heq2))
  have hf : f₁ = f₂ := congrArg Subtype.val hsub
  subst hf
  rfl

end Interpretation

/-- A logical constraint: a theory term of type `𝔹` whose variables all have theory sorts
(Section 2, `main.tex:259-261`). -/
@[ext]
structure LogicalConstraint (sig : Signature.{u}) : Type u where
  /-- The underlying term `φ`. -/
  term : Term sig
  /-- `φ` is a theory term. -/
  is_theory : term.IsTheory
  /-- `φ` has type `𝔹`. -/
  ty_eq : term.ty = .sort sig.boolSort
  /-- Every variable occurring in `φ` has a theory sort. -/
  vars_theory_sort : ∀ x ∈ term.vars, (sig.varTy x).IsTheorySort sig.isTheorySort

namespace LogicalConstraint

variable {sig : Signature.{u}}

/-- The trivial constraint `⊤`. -/
def top (sig : Signature.{u}) : LogicalConstraint sig where
  term := Term.top sig
  is_theory := Term.isTheory_top
  ty_eq := Term.ty_top
  vars_theory_sort _ hx := by rw [Term.vars_top] at hx; exact hx.elim

/-- The unsatisfiable constraint `⊥`. -/
def bot (sig : Signature.{u}) : LogicalConstraint sig where
  term := Term.bot sig
  is_theory := Term.isTheory_bot
  ty_eq := Term.ty_bot
  vars_theory_sort _ hx := by rw [Term.vars_bot] at hx; exact hx.elim

@[simp] theorem term_top : (top sig).term = Term.top sig := by rfl
@[simp] theorem term_bot : (bot sig).term = Term.bot sig := by rfl
theorem vars_top : (top sig).term.vars = ∅ := by exact Term.vars_top
theorem vars_bot : (bot sig).term.vars = ∅ := by exact Term.vars_bot

end LogicalConstraint

/-- Boolean value of a logical constraint `φ` under a substitution `σ` assigning values to
`Var(φ)`. -/
noncomputable def Interpretation.evalConstraint {sig : Signature.{u}}
    (I : Interpretation.{u, v} sig) (φ : LogicalConstraint sig) (σ : Subst sig)
    (hval : ∀ x ∈ φ.term.vars, (σ.toFun x).IsValue) : Bool :=
  I.evalBool (σ.apply φ.term)
    (σ.isGroundTheory_apply_of_values φ.is_theory hval)
    (by simpa only [Subst.ty_apply] using φ.ty_eq)

/-- Unfolding `evalConstraint` in terms of `evalSort` and `boolEquiv`. -/
theorem Interpretation.evalConstraint_eq {sig : Signature.{u}} (I : Interpretation.{u, v} sig)
    (φ : LogicalConstraint sig) (σ : Subst sig)
    (hval : ∀ x ∈ φ.term.vars, (σ.toFun x).IsValue) :
    I.evalConstraint φ σ hval =
      I.boolEquiv (I.evalSort (σ.apply φ.term)
        (σ.isGroundTheory_apply_of_values φ.is_theory hval) sig.boolTheorySort
        ((Subst.ty_apply σ φ.term).trans φ.ty_eq)) := by
  rfl

@[simp]
theorem Interpretation.evalConstraint_top {sig : Signature.{u}} (I : Interpretation.{u, v} sig)
    (σ : Subst sig) (hval : ∀ x ∈ (LogicalConstraint.top sig).term.vars, (σ.toFun x).IsValue) :
    I.evalConstraint (LogicalConstraint.top sig) σ hval = true := by
  unfold evalConstraint evalBool
  have htop : σ.apply (LogicalConstraint.top sig).term = Term.top sig := Subst.apply_top σ
  have hty_lhs : (σ.apply (LogicalConstraint.top sig).term).ty = .sort sig.boolTheorySort.1 :=
    (Subst.ty_apply σ _).trans (LogicalConstraint.top sig).ty_eq
  have hsort :
      I.evalSort (σ.apply (LogicalConstraint.top sig).term)
        (σ.isGroundTheory_apply_of_values (LogicalConstraint.top sig).is_theory hval)
        sig.boolTheorySort hty_lhs =
      I.evalSort (Term.top sig) (Term.isValue_top sig).isGroundTheory sig.boolTheorySort
        Term.ty_top :=
    I.evalSort_congr htop sig.boolTheorySort _ _ _ _
  rw [hsort]
  exact I.evalBool_top

/-- Logical entailment `φ ⊨ φ'` (Section 3, `main.tex:464-468`): `Var(φ') ⊆ Var(φ)`, and for
every substitution mapping `Var(φ)` to values, `⟦φσ⟧ = 1` implies `⟦φ'σ⟧ = 1`. -/
structure Entails {sig : Signature.{u}} (I : Interpretation.{u, v} sig)
    (φ φ' : LogicalConstraint sig) : Prop where
  /-- Variable inclusion `Var(φ') ⊆ Var(φ)`. -/
  vars_subset : φ'.term.vars ⊆ φ.term.vars
  /-- Semantic implication on all value-assigning substitutions for `Var(φ)`. -/
  entails : ∀ (σ : Subst sig) (hval : ∀ x ∈ φ.term.vars, (σ.toFun x).IsValue),
    I.evalConstraint φ σ hval = true →
    I.evalConstraint φ' σ (fun x hx ↦ hval x (vars_subset hx)) = true

/-- A rewrite rule `ℓ → r [φ]` (Section 2, `main.tex:255-263`). -/
@[ext]
structure RewriteRule (sig : Signature.{u}) : Type u where
  /-- Left-hand side `ℓ`. -/
  lhs : Term sig
  /-- Right-hand side `r`. -/
  rhs : Term sig
  /-- Logical constraint `φ`. -/
  constraint : LogicalConstraint sig
  /-- `ℓ` and `r` have the same type. -/
  ty_eq : lhs.ty = rhs.ty
  /-- `ℓ` is not a theory term. -/
  lhs_not_theory : ¬ lhs.IsTheory
  /-- Every variable in `Var(r) \ Var(ℓ)` has a theory sort. -/
  fresh_vars_theory_sort : ∀ x ∈ rhs.vars \ lhs.vars, (sig.varTy x).IsTheorySort sig.isTheorySort

/-- A substitution `σ` respects a rewrite rule `ℓ → r [φ]` (Section 2, `main.tex:265-268`). -/
structure Respects {sig : Signature.{u}} (I : Interpretation.{u, v} sig)
    (ρ : RewriteRule sig) (σ : Subst sig) : Prop where
  /-- `σ(x)` is a value for every `x ∈ Var(φ) ∪ (Var(r) \ Var(ℓ))`. -/
  val_on : ∀ x ∈ ρ.constraint.term.vars ∪ (ρ.rhs.vars \ ρ.lhs.vars), (σ.toFun x).IsValue
  /-- `⟦φσ⟧ = 1`. -/
  sat : I.evalConstraint ρ.constraint σ (fun x hx ↦ val_on x (Or.inl hx)) = true

/-- A root calculation step `f v₁ ... vₙ →_∅ v` (Section 2, `main.tex:276-281`). -/
def IsCalcRoot {sig : Signature.{u}} (I : Interpretation.{u, v} sig) (t t' : Term sig) : Prop :=
  ∃ (f : sig.FunSym) (s : sig.TheorySort),
    t.spineHead = .inl f ∧
    sig.isTheoryFun f ∧
    ¬ sig.IsValueSym f ∧
    (∀ v ∈ t.spineArgs, v.IsValue) ∧
    (∃ (ht : t.ty = .sort s.1) (ht' : t'.ty = .sort s.1) (hv' : t'.IsValue),
      ∀ (hgt : t.IsGroundTheory),
        I.evalSort t hgt s ht = I.evalSort t' hv'.isGroundTheory s ht')

/-- Introduction rule for `IsCalcRoot`. -/
theorem IsCalcRoot.intro {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {t t' : Term sig} (f : sig.FunSym) (s : sig.TheorySort)
    (hhd : t.spineHead = .inl f) (hf : sig.isTheoryFun f) (hnv : ¬ sig.IsValueSym f)
    (hvals : ∀ v ∈ t.spineArgs, v.IsValue) (ht : t.ty = .sort s.1) (ht' : t'.ty = .sort s.1)
    (hv' : t'.IsValue)
    (hev : ∀ hgt : t.IsGroundTheory,
      I.evalSort t hgt s ht = I.evalSort t' hv'.isGroundTheory s ht') :
    IsCalcRoot I t t' :=
  ⟨f, s, hhd, hf, hnv, hvals, ht, ht', hv', hev⟩

/-- Every root calculation redex is a ground theory term. -/
theorem IsCalcRoot.lhs_isGroundTheory {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {t t' : Term sig} (h : IsCalcRoot I t t') : t.IsGroundTheory := by
  rcases h with ⟨f, s, hhd, hf, _, hvals, _⟩
  refine ⟨(Term.isTheory_iff_spine t).mpr (by
    rw [hhd]; exact ⟨hf, fun v hv ↦ (hvals v hv).isGroundTheory.is_theory⟩), ?_⟩
  rw [Term.isGround_iff, Term.vars_eq_pre_vars, t.pre_eq_appList_spine, hhd, PreTerm.vars_appList]
  ext x
  simp only [PreTerm.ofHead_inl, PreTerm.vars_funSym, Set.empty_union, Set.mem_iUnion,
    List.mem_map, Set.mem_empty_iff_false, iff_false, not_exists]
  rintro p ⟨v, hv, rfl⟩ hx
  have hv0 : v.pre.vars = ∅ :=
    (Term.vars_eq_pre_vars v).symm.trans
      ((Term.isGround_iff v).mp (hvals v hv).isGroundTheory.is_ground)
  rw [hv0] at hx; exact hx

/-- Every root calculation redex has at least one spine argument (`n ≥ 1`). -/
theorem IsCalcRoot.spineArgs_ne_nil {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {t t' : Term sig} (h : IsCalcRoot I t t') : t.spineArgs ≠ [] := by
  rcases h with ⟨f, s, hhd, hf, hnv, _, ht, _, _, _⟩
  intro hnil
  apply hnv
  refine ⟨hf, ?_⟩
  have hty : Term.headTy sig t.spineHead = t.ty := by
    rw [t.headTy_eq_foldr_arr, hnil, List.foldr_nil]
  rw [hhd, Term.headTy_inl] at hty; rw [hty, ht]; exact s.2

/-- Every root calculation step preserves types. -/
theorem IsCalcRoot.ty_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {t t' : Term sig} (h : IsCalcRoot I t t') : t.ty = t'.ty := by
  rcases h with ⟨_, _, _, _, _, _, ht, ht', _, _⟩; exact ht.trans ht'.symm

/-- The right-hand side of a root calculation step is a value. -/
theorem IsCalcRoot.rhs_isValue {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {t t' : Term sig} (h : IsCalcRoot I t t') : t'.IsValue := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hv', _⟩; exact hv'

/-- A root calculation redex cannot have a variable spine head. -/
theorem IsCalcRoot.not_var_head {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {t t' : Term sig} {x : sig.Var} (h : IsCalcRoot I t t') : t.spineHead ≠ .inr x := by
  rcases h with ⟨f, _, hhd, _⟩; rw [hhd]; intro heq; cases heq

/-- Every root calculation step strictly decreases term size. -/
theorem IsCalcRoot.size_lt {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {t t' : Term sig} (h : IsCalcRoot I t t') : t'.size < t.size := by
  have hne := h.spineArgs_ne_nil
  rcases h with ⟨f, _, hhd, _, _, _, _, _, hv', _⟩
  rw [hv'.size_eq_one, Term.size_eq_pre_size, t.pre_eq_appList_spine, hhd, PreTerm.ofHead_inl]
  have hmap_ne : t.spineArgs.map Term.pre ≠ [] := by
    intro hm
    exact hne (List.map_eq_nil_iff.mp hm)
  simpa only [PreTerm.size_funSym] using PreTerm.size_lt_size_appList (PreTerm.funSym f) hmap_ne

/-- Root calculation steps are deterministic: the result is the unique value with the same
interpretation. -/
theorem IsCalcRoot.unique {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {t t₁ t₂ : Term sig} (h₁ : IsCalcRoot I t t₁) (h₂ : IsCalcRoot I t t₂) : t₁ = t₂ := by
  have hgt := h₁.lhs_isGroundTheory
  rcases h₁ with ⟨_, s₁, _, _, _, _, ht₁, hr₁, hv₁, hev₁⟩
  rcases h₂ with ⟨_, s₂, _, _, _, _, ht₂, hr₂, hv₂, hev₂⟩
  have hs : s₁ = s₂ := by
    apply Subtype.ext
    have := ht₁.symm.trans ht₂
    injection this
  subst hs
  apply I.value_eq_of_evalSort_eq hv₁ hv₂ s₁ hr₁ hr₂
  rw [← hev₁ hgt, ← hev₂ hgt]

/-- Rewrite relation `→_R` induced by a set `R` of rewrite rules (Section 2, `main.tex:270-288`). -/
inductive RewriteStep {sig : Signature.{u}} (I : Interpretation.{u, v} sig)
    (R : Set (RewriteRule sig)) : Term sig → Term sig → Prop
  /-- Rule step `ℓσ →_R rσ` for a rule `ℓ → r [φ] ∈ R` and respecting substitution `σ`. -/
  | rule {ρ : RewriteRule sig} (hρ : ρ ∈ R) {σ : Subst sig} (hσ : Respects I ρ σ) :
      RewriteStep I R (σ.apply ρ.lhs) (σ.apply ρ.rhs)
  /-- Root calculation step `f v₁ ... vₙ →_R v`. -/
  | calcRoot {t t' : Term sig} (h : IsCalcRoot I t t') : RewriteStep I R t t'
  /-- Left application congruence. -/
  | appLeft {t₀ t₀' t₁ : Term sig} {B : Ty sig.BaseSort}
      (h₀ : t₀.ty = .arr t₁.ty B) (h₀' : t₀'.ty = .arr t₁.ty B) :
      RewriteStep I R t₀ t₀' → RewriteStep I R (t₀.app t₁ h₀) (t₀'.app t₁ h₀')
  /-- Right application congruence. -/
  | appRight {t₀ t₁ t₁' : Term sig} {B : Ty sig.BaseSort}
      (h₁ : t₀.ty = .arr t₁.ty B) (h₁' : t₀.ty = .arr t₁'.ty B) :
      RewriteStep I R t₁ t₁' → RewriteStep I R (t₀.app t₁ h₁) (t₀.app t₁' h₁')

/-- Calculation step relation `→_∅` (Section 2, `main.tex:346`). -/
abbrev CalcStep {sig : Signature.{u}} (I : Interpretation.{u, v} sig) :
    Term sig → Term sig → Prop :=
  RewriteStep I ∅

/-- Joinability by calculation steps `s ↓_∅ t` (Section 2, `main.tex:348-352`). -/
abbrev CalcJoinable {sig : Signature.{u}} (I : Interpretation.{u, v} sig) :
    Term sig → Term sig → Prop :=
  Relation.Join (Relation.ReflTransGen (CalcStep I))

/-- Every rewrite step preserves types. -/
theorem rewriteStep_ty_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {R : Set (RewriteRule sig)} {s t : Term sig} (h : RewriteStep I R s t) : s.ty = t.ty := by
  induction h with
  | @rule ρ _ _ _ => simpa only [Subst.ty_apply] using ρ.ty_eq
  | calcRoot hc => exact hc.ty_eq
  | appLeft _ _ _ _ => simp only [Term.ty_app]
  | appRight _ _ _ _ => simp only [Term.ty_app]

/-- `ReflTransGen (RewriteStep I R)` preserves types. -/
theorem reflTransGen_rewriteStep_ty_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {R : Set (RewriteRule sig)} {s t : Term sig}
    (h : Relation.ReflTransGen (RewriteStep I R) s t) : s.ty = t.ty := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (rewriteStep_ty_eq hstep)

/-- `CalcJoinable I` preserves types. -/
theorem calcJoinable_ty_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : CalcJoinable I s t) : s.ty = t.ty := by
  rcases h with ⟨r, hsr, htr⟩
  exact (reflTransGen_rewriteStep_ty_eq hsr).trans (reflTransGen_rewriteStep_ty_eq htr).symm

/-- Monotonicity of `RewriteStep` in the rule set `R`. -/
theorem rewriteStep_mono {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {R₁ R₂ : Set (RewriteRule sig)} (hsub : R₁ ⊆ R₂) {s t : Term sig}
    (h : RewriteStep I R₁ s t) : RewriteStep I R₂ s t := by
  induction h with
  | rule hρ hσ => exact .rule (hsub hρ) hσ
  | calcRoot hc => exact .calcRoot hc
  | appLeft h₀ h₀' _ ih => exact .appLeft h₀ h₀' ih
  | appRight h₁ h₁' _ ih => exact .appRight h₁ h₁' ih

/-- Every calculation step is a rewrite step in any rule set `R`. -/
theorem calcStep_to_rewriteStep {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {R : Set (RewriteRule sig)} {s t : Term sig} (h : CalcStep I s t) : RewriteStep I R s t :=
  rewriteStep_mono (Set.empty_subset R) h

/-- Every calculation step strictly decreases term size (`main.tex:491-492`). -/
theorem calcStep_size_lt {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : CalcStep I s t) : t.size < s.size := by
  induction h with
  | rule hρ _ => exact hρ.elim
  | calcRoot hc => exact hc.size_lt
  | appLeft _ _ _ ih =>
    simp only [Term.size_app]
    omega
  | appRight _ _ _ ih =>
    simp only [Term.size_app]
    omega

/-- The calculation relation `→_∅` is terminating (`main.tex:491-492`). -/
theorem calcStep_terminating {sig : Signature.{u}} (I : Interpretation.{u, v} sig) :
    Relation.Terminating (CalcStep I) := by
  refine Subrelation.wf (r := InvImage (· < ·) Term.size) ?_ (InvImage.wf Term.size Nat.lt_wfRel.wf)
  intro a b hab
  exact calcStep_size_lt hab

/-- No single function symbol can take a calculation step. -/
theorem not_calcStep_funSym {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    (f : sig.FunSym) (t : Term sig) : ¬ CalcStep I (Term.funSym sig f) t := by
  intro h
  have hsz := calcStep_size_lt h
  have hpos : 0 < t.size := t.size_pos
  simp only [Term.size_funSym] at hsz
  omega

/-- No variable can take a calculation step. -/
theorem not_calcStep_var {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    (x : sig.Var) (t : Term sig) : ¬ CalcStep I (Term.var sig x) t := by
  intro h
  have hsz := calcStep_size_lt h
  have hpos : 0 < t.size := t.size_pos
  simp only [Term.size_var] at hsz
  omega

/-- No value can take a calculation step. -/
theorem not_calcStep_of_isValue {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {v t : Term sig} (hv : v.IsValue) : ¬ CalcStep I v t := by
  rcases (Term.isValue_iff v).mp hv with ⟨f, rfl, _⟩
  exact not_calcStep_funSym f t

/-- No term of arrow type can be a root calculation redex. -/
theorem not_isCalcRoot_of_arr {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {t t' : Term sig} {A B : Ty sig.BaseSort} (hty : t.ty = .arr A B) :
    ¬ IsCalcRoot I t t' := by
  rintro ⟨_, s, _, _, _, _, ht, _, _, _⟩
  rw [hty] at ht
  cases ht

/-- A term whose spine arguments are all values cannot take a congruence calculation step. -/
private theorem not_calcStep_of_args_value_arrow {sig : Signature.{u}}
    {I : Interpretation.{u, v} sig} {t t' : Term sig}
    (hvals : ∀ v ∈ t.spineArgs, v.IsValue) (hnotroot : ∀ u, ¬ IsCalcRoot I t u) :
    ¬ CalcStep I t t' := by
  intro h
  induction h with
  | rule hρ _ => exact hρ.elim
  | calcRoot hc => exact hnotroot _ hc
  | @appLeft t₀ t₀' t₁ B h₀ _ _ ih =>
    have hvals₀ : ∀ v ∈ t₀.spineArgs, v.IsValue := by
      intro v hv
      apply hvals v
      rw [Term.spineArgs_app]
      exact List.mem_append_left _ hv
    exact ih hvals₀ (fun u ↦ not_isCalcRoot_of_arr h₀)
  | @appRight t₀ t₁ t₁' B _ _ hstep _ =>
    have hv₁ : t₁.IsValue := by
      apply hvals t₁
      rw [Term.spineArgs_app]
      exact List.mem_append_right _ (List.mem_singleton_self t₁)
    exact not_calcStep_of_isValue hv₁ hstep

/-- Two terms with identical pre-terms yield identical applications when decomposed. -/
private theorem app_eq_app_iff {sig : Signature.{u}} {a₀ a₁ b₀ b₁ : Term sig}
    {B₁ B₂ : Ty sig.BaseSort}
    (ha : a₀.ty = .arr a₁.ty B₁) (hb : b₀.ty = .arr b₁.ty B₂) :
    a₀.app a₁ ha = b₀.app b₁ hb ↔ a₀ = b₀ ∧ a₁ = b₁ := by
  constructor
  · intro heq
    have hp : a₀.pre.app a₁.pre = b₀.pre.app b₁.pre := by
      simpa only [Term.pre_app] using congrArg Term.pre heq
    injection hp with h0 h1
    exact ⟨Term.ext h0, Term.ext h1⟩
  · rintro ⟨rfl, rfl⟩
    exact Term.ext (by simp only [Term.pre_app])

/-- Reflexive diamond property for `CalcStep I`. -/
theorem calcStep_diamond_or_eq {sig : Signature.{u}} (I : Interpretation.{u, v} sig) :
    ∀ {a b c : Term sig}, CalcStep I a b → CalcStep I a c →
      b = c ∨ ∃ d, CalcStep I b d ∧ CalcStep I c d := by
  intro a b c hab hac
  induction hab generalizing c with
  | rule hρ _ => exact hρ.elim
  | @calcRoot t t' hc =>
    cases hac with
    | rule hρ _ => exact hρ.elim
    | calcRoot hc' => exact Or.inl (hc.unique hc')
    | @appLeft t₀ t₀' t₁ B h₀ _ hstep =>
      rcases hc with ⟨_, _, _, _, _, hvals, _⟩
      have hvals₀ : ∀ v ∈ t₀.spineArgs, v.IsValue := fun v hv ↦ by
        apply hvals v
        rw [Term.spineArgs_app]
        exact List.mem_append_left _ hv
      exact (not_calcStep_of_args_value_arrow hvals₀ (fun u ↦ not_isCalcRoot_of_arr h₀) hstep).elim
    | @appRight t₀ t₁ t₁' B _ _ hstep =>
      rcases hc with ⟨_, _, _, _, _, hvals, _⟩
      have hv₁ : t₁.IsValue := by
        apply hvals t₁
        rw [Term.spineArgs_app]
        exact List.mem_append_right _ (List.mem_singleton_self t₁)
      exact (not_calcStep_of_isValue hv₁ hstep).elim
  | @appLeft t₀ t₀' t₁ B h₀ h₀' hstep ih =>
    generalize heq : t₀.app t₁ h₀ = lhs at hac
    cases hac with
    | rule hρ _ => exact hρ.elim
    | calcRoot hc =>
      rw [← heq] at hc
      rcases hc with ⟨_, _, _, _, _, hvals, _⟩
      have hvals₀ : ∀ v ∈ t₀.spineArgs, v.IsValue := fun v hv ↦ by
        apply hvals v
        rw [Term.spineArgs_app]
        exact List.mem_append_left _ hv
      exact (not_calcStep_of_args_value_arrow hvals₀ (fun u ↦ not_isCalcRoot_of_arr h₀) hstep).elim
    | @appLeft s₀ s₀' s₁ B' h₀c h₀c' hstepc =>
      obtain ⟨rfl, rfl⟩ := (app_eq_app_iff h₀ h₀c).mp heq
      have hB : B = B' := by
        have := h₀.symm.trans h₀c
        injection this
      subst hB
      rcases ih hstepc with rfl | ⟨d₀, hd1, hd2⟩
      · exact Or.inl (Term.ext (by simp only [Term.pre_app]))
      · have hd_ty : d₀.ty = .arr t₁.ty B := (rewriteStep_ty_eq hd1).symm.trans h₀'
        exact Or.inr ⟨d₀.app t₁ hd_ty, .appLeft h₀' hd_ty hd1, .appLeft h₀c' hd_ty hd2⟩
    | @appRight s₀ s₁ s₁' B' h₁c h₁c' hstepc =>
      obtain ⟨rfl, rfl⟩ := (app_eq_app_iff h₀ h₁c).mp heq
      have hB : B = B' := by
        have := h₀.symm.trans h₁c
        injection this
      subst hB
      have ht₁_ty : t₁.ty = s₁'.ty := rewriteStep_ty_eq hstepc
      have h0'_ty : t₀'.ty = .arr s₁'.ty B := by rw [← ht₁_ty]; exact h₀'
      exact Or.inr ⟨t₀'.app s₁' h0'_ty, .appRight h₀' h0'_ty hstepc, .appLeft h₁c' h0'_ty hstep⟩
  | @appRight t₀ t₁ t₁' B h₁ h₁' hstep ih =>
    generalize heq : t₀.app t₁ h₁ = lhs at hac
    cases hac with
    | rule hρ _ => exact hρ.elim
    | calcRoot hc =>
      rw [← heq] at hc
      rcases hc with ⟨_, _, _, _, _, hvals, _⟩
      have hv₁ : t₁.IsValue := by
        apply hvals t₁
        rw [Term.spineArgs_app]
        exact List.mem_append_right _ (List.mem_singleton_self t₁)
      exact (not_calcStep_of_isValue hv₁ hstep).elim
    | @appLeft s₀ s₀' s₁ B' h₀c h₀c' hstepc =>
      obtain ⟨rfl, rfl⟩ := (app_eq_app_iff h₁ h₀c).mp heq
      have hB : B = B' := by
        have := h₁.symm.trans h₀c
        injection this
      subst hB
      have ht₁_ty : t₁.ty = t₁'.ty := rewriteStep_ty_eq hstep
      have h0'_ty : s₀'.ty = .arr t₁'.ty B := by rw [← ht₁_ty]; exact h₀c'
      exact Or.inr ⟨s₀'.app t₁' h0'_ty, .appLeft h₁' h0'_ty hstepc, .appRight h₀c' h0'_ty hstep⟩
    | @appRight s₀ s₁ s₁' B' h₁c h₁c' hstepc =>
      obtain ⟨rfl, rfl⟩ := (app_eq_app_iff h₁ h₁c).mp heq
      have hB : B = B' := by
        have := h₁.symm.trans h₁c
        injection this
      subst hB
      rcases ih hstepc with rfl | ⟨d₁, hd1, hd2⟩
      · exact Or.inl (Term.ext (by simp only [Term.pre_app]))
      · have hd_ty : t₀.ty = .arr d₁.ty B := by
          rw [← rewriteStep_ty_eq hd1]
          exact h₁'
        exact Or.inr ⟨t₀.app d₁ hd_ty, .appRight h₁' hd_ty hd1, .appRight h₁c' hd_ty hd2⟩

/-- `CalcStep I` is strongly confluent. -/
theorem calcStep_stronglyConfluent {sig : Signature.{u}} (I : Interpretation.{u, v} sig) :
    Relation.StronglyConfluent (CalcStep I) := by
  intro x y₁ y₂ h₁ h₂
  rcases calcStep_diamond_or_eq I h₁ h₂ with rfl | ⟨z, hz₁, hz₂⟩
  · exact ⟨y₁, .refl, .refl⟩
  · exact ⟨z, .single hz₁, .single hz₂⟩

/-- `CalcStep I` is confluent. -/
theorem calcStep_confluent {sig : Signature.{u}} (I : Interpretation.{u, v} sig) :
    Relation.Confluent (CalcStep I) :=
  Relation.StronglyConfluent.to_confluent (calcStep_stronglyConfluent I)

/-- `CalcStep I` is convergent (both confluent and terminating). -/
theorem calcStep_convergent {sig : Signature.{u}} (I : Interpretation.{u, v} sig) :
    Relation.Convergent (CalcStep I) :=
  ⟨calcStep_confluent I, calcStep_terminating I⟩

/-- Joinability `↓_∅` is an equivalence relation on terms. -/
theorem calcJoinable_equivalence {sig : Signature.{u}} (I : Interpretation.{u, v} sig) :
    Equivalence (CalcJoinable I) :=
  Relation.Confluent.equivalence_join_reflTransGen (calcStep_confluent I)

/-- The unique `→_∅`-normal form of a term `t`. -/
noncomputable def calcNf {sig : Signature.{u}} (I : Interpretation.{u, v} sig)
    (t : Term sig) : Term sig :=
  Classical.choose ((calcStep_convergent I).unique_normal t)

/-- `t →_∅* calcNf I t`. -/
theorem calcSteps_to_calcNf {sig : Signature.{u}} (I : Interpretation.{u, v} sig)
    (t : Term sig) : Relation.ReflTransGen (CalcStep I) t (calcNf I t) :=
  (Classical.choose_spec ((calcStep_convergent I).unique_normal t)).1.1

/-- `calcNf I t` is `→_∅`-normal. -/
theorem calcNf_normal {sig : Signature.{u}} (I : Interpretation.{u, v} sig)
    (t : Term sig) : Relation.Normal (CalcStep I) (calcNf I t) :=
  (Classical.choose_spec ((calcStep_convergent I).unique_normal t)).1.2

/-- Characterization of `CalcJoinable` via equality of unique `→_∅`-normal forms. -/
theorem calcJoinable_iff_calcNf_eq {sig : Signature.{u}} (I : Interpretation.{u, v} sig)
    {s t : Term sig} : CalcJoinable I s t ↔ calcNf I s = calcNf I t := by
  constructor
  · rintro ⟨r, hsr, htr⟩
    have huniq_s := (Classical.choose_spec ((calcStep_convergent I).unique_normal s)).2
    have huniq_t := (Classical.choose_spec ((calcStep_convergent I).unique_normal t)).2
    have hns := calcSteps_to_calcNf I r
    have hnorm := calcNf_normal I r
    have h1 : calcNf I r = calcNf I s := huniq_s (calcNf I r) ⟨hsr.trans hns, hnorm⟩
    have h2 : calcNf I r = calcNf I t := huniq_t (calcNf I r) ⟨htr.trans hns, hnorm⟩
    exact h1.symm.trans h2
  · intro heq
    exact ⟨calcNf I s, calcSteps_to_calcNf I s, heq ▸ calcSteps_to_calcNf I t⟩

/-- `CalcStep I` preserves `IsTheory` in both directions. -/
theorem calcStep_isTheory_iff {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : CalcStep I s t) : s.IsTheory ↔ t.IsTheory := by
  induction h with
  | rule hρ _ => exact hρ.elim
  | calcRoot hc =>
    have hgt := hc.lhs_isGroundTheory
    rcases hc with ⟨_, _, _, _, _, _, _, _, hv', _⟩
    exact ⟨fun _ ↦ hv'.isGroundTheory.is_theory, fun _ ↦ hgt.is_theory⟩
  | appLeft _ _ _ ih =>
    simp only [Term.isTheory_app_iff, ih]
  | appRight _ _ _ ih =>
    simp only [Term.isTheory_app_iff, ih]

/-- `ReflTransGen (CalcStep I)` preserves `IsTheory`. -/
theorem calcSteps_isTheory_iff {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : Relation.ReflTransGen (CalcStep I) s t) : s.IsTheory ↔ t.IsTheory := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (calcStep_isTheory_iff hstep)

/-- `CalcJoinable I` preserves `IsTheory`. -/
theorem calcJoinable_isTheory_iff {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : CalcJoinable I s t) : s.IsTheory ↔ t.IsTheory := by
  rcases h with ⟨r, hsr, htr⟩
  exact (calcSteps_isTheory_iff hsr).trans (calcSteps_isTheory_iff htr).symm

/-- `CalcStep I` preserves the variable set `Var(t)`. -/
theorem calcStep_vars_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : CalcStep I s t) : s.vars = t.vars := by
  induction h with
  | rule hρ _ => exact hρ.elim
  | calcRoot hc =>
    have hgt := hc.lhs_isGroundTheory
    rcases hc with ⟨_, _, _, _, _, _, _, _, hv', _⟩
    exact ((Term.isGround_iff _).mp hgt.is_ground).trans
      ((Term.isGround_iff _).mp hv'.isGroundTheory.is_ground).symm
  | appLeft _ _ _ ih =>
    simp only [Term.vars_app, ih]
  | appRight _ _ _ ih =>
    simp only [Term.vars_app, ih]

/-- `ReflTransGen (CalcStep I)` preserves `Var(t)`. -/
theorem calcSteps_vars_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : Relation.ReflTransGen (CalcStep I) s t) : s.vars = t.vars := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (calcStep_vars_eq hstep)

/-- `CalcStep I` preserves `IsGroundTheory` in both directions. -/
theorem calcStep_isGroundTheory_iff {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : CalcStep I s t) : s.IsGroundTheory ↔ t.IsGroundTheory := by
  constructor
  · intro hgt
    exact ⟨(calcStep_isTheory_iff h).mp hgt.is_theory,
      (Term.isGround_iff _).mpr
        ((calcStep_vars_eq h).symm.trans ((Term.isGround_iff _).mp hgt.is_ground))⟩
  · intro hgt
    exact ⟨(calcStep_isTheory_iff h).mpr hgt.is_theory,
      (Term.isGround_iff _).mpr
        ((calcStep_vars_eq h).trans ((Term.isGround_iff _).mp hgt.is_ground))⟩

/-- `CalcStep I` preserves the semantic interpretation of ground theory terms. -/
theorem calcStep_evalGround_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : CalcStep I s t) (hgts : s.IsGroundTheory) (hgtt : t.IsGroundTheory) :
    castTyInterp (Carrier := I.Carrier) (rewriteStep_ty_eq h) (I.evalGround s hgts) =
      I.evalGround t hgtt := by
  induction h with
  | rule hρ _ => exact hρ.elim
  | @calcRoot a b hc =>
    rcases hc with ⟨_, srt, _, _, _, _, ht, ht', hv', hev⟩
    have heq := hev hgts
    unfold Interpretation.evalSort at heq
    cases a with | mk pa Aa _ =>
    cases b with | mk pb Ab _ =>
    dsimp only at ht ht'
    subst ht
    subst ht'
    exact heq
  | @appLeft t₀ t₀' t₁ B h₀ h₀' hstep ih =>
    have hgt0 : t₀.IsGroundTheory := hgts.app_left
    have hgt1 : t₁.IsGroundTheory := hgts.app_right
    have hgt0' : t₀'.IsGroundTheory := (calcStep_isGroundTheory_iff hstep).mp hgt0
    have hAB : IsTheoryTy sig.isTheorySort t₀.ty :=
      Term.isTheoryTy_of_isTheory_of_isGround t₀ hgt0.is_theory hgt0.is_ground
    rw [h₀] at hAB
    cases h1ty : t₁.ty with
    | arr _ _ =>
      rw [h1ty] at hAB
      cases hAB
    | sort s =>
      have hs : sig.isTheorySort s := by
        rw [h1ty] at hAB
        exact hAB.dom_isTheorySort
      have h0s : t₀.ty = .arr (.sort s) B := h1ty ▸ h₀
      have h0's : t₀'.ty = .arr (.sort s) B := h1ty ▸ h₀'
      have hev1 := I.evalGround_app (s := ⟨s, hs⟩) h0s h1ty h₀ hgts hgt0 hgt1
      have hev2 := I.evalGround_app (s := ⟨s, hs⟩) h0's h1ty h₀' hgtt hgt0' hgt1
      have hih := ih hgt0 hgt0'
      have hcast0 :
          castTyInterp (Carrier := I.Carrier) h0s (I.evalGround t₀ hgt0) =
          castTyInterp (Carrier := I.Carrier) h0's (I.evalGround t₀' hgt0') := by
        rw [← hih, castTyInterp_trans]
      have hcongr :
          castTyInterp (Carrier := I.Carrier) (Term.ty_app t₀ t₁ h₀)
            (I.evalGround (t₀.app t₁ h₀) hgts) =
          castTyInterp (Carrier := I.Carrier) (Term.ty_app t₀' t₁ h₀')
            (I.evalGround (t₀'.app t₁ h₀') hgtt) := by
        rw [hev1, hev2, hcast0]
      have h2 := congrArg (castTyInterp (Carrier := I.Carrier) (Term.ty_app t₀' t₁ h₀').symm) hcongr
      rw [castTyInterp_trans, castTyInterp_trans] at h2
      simpa only [castTyInterp_rfl] using h2
  | @appRight t₀ t₁ t₁' B h₁ h₁' hstep ih =>
    have hgt0 : t₀.IsGroundTheory := hgts.app_left
    have hgt1 : t₁.IsGroundTheory := hgts.app_right
    have hgt1' : t₁'.IsGroundTheory := (calcStep_isGroundTheory_iff hstep).mp hgt1
    have hAB : IsTheoryTy sig.isTheorySort t₀.ty :=
      Term.isTheoryTy_of_isTheory_of_isGround t₀ hgt0.is_theory hgt0.is_ground
    rw [h₁] at hAB
    cases h1ty : t₁.ty with
    | arr _ _ =>
      rw [h1ty] at hAB
      cases hAB
    | sort s =>
      have hs : sig.isTheorySort s := by
        rw [h1ty] at hAB
        exact hAB.dom_isTheorySort
      have h1'ty : t₁'.ty = .sort s := (rewriteStep_ty_eq hstep).symm.trans h1ty
      have h0s : t₀.ty = .arr (.sort s) B := h1ty ▸ h₁
      have hev1 := I.evalGround_app (s := ⟨s, hs⟩) h0s h1ty h₁ hgts hgt0 hgt1
      have hev2 := I.evalGround_app (s := ⟨s, hs⟩) h0s h1'ty h₁' hgtt hgt0 hgt1'
      have hih := ih hgt1 hgt1'
      have harg : I.evalSort t₁ hgt1 ⟨s, hs⟩ h1ty = I.evalSort t₁' hgt1' ⟨s, hs⟩ h1'ty := by
        unfold Interpretation.evalSort
        rw [← hih, castSortInterp_castTyInterp]
      have hcongr :
          castTyInterp (Carrier := I.Carrier) (Term.ty_app t₀ t₁ h₁)
            (I.evalGround (t₀.app t₁ h₁) hgts) =
          castTyInterp (Carrier := I.Carrier) (Term.ty_app t₀ t₁' h₁')
            (I.evalGround (t₀.app t₁' h₁') hgtt) := by
        rw [hev1, hev2, harg]
      have h2 := congrArg (castTyInterp (Carrier := I.Carrier) (Term.ty_app t₀ t₁' h₁').symm) hcongr
      rw [castTyInterp_trans, castTyInterp_trans] at h2
      simpa only [castTyInterp_rfl] using h2

/-- `CalcStep I` preserves `evalSort`. -/
theorem calcStep_evalSort_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : CalcStep I s t) (srt : sig.TheorySort)
    (hgts : s.IsGroundTheory) (hgtt : t.IsGroundTheory)
    (hts : s.ty = .sort srt.1) (htt : t.ty = .sort srt.1) :
    I.evalSort s hgts srt hts = I.evalSort t hgtt srt htt := by
  have hev := calcStep_evalGround_eq h hgts hgtt
  unfold Interpretation.evalSort
  rw [← hev, castSortInterp_castTyInterp]

/-- `CalcStep I` is closed under substitution. -/
theorem calcStep_subst {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    (σ : Subst sig) {s t : Term sig} (h : CalcStep I s t) :
    CalcStep I (σ.apply s) (σ.apply t) := by
  induction h with
  | rule hρ _ => exact hρ.elim
  | @calcRoot a b hc =>
    have hgt := hc.lhs_isGroundTheory
    rcases hc with ⟨f, srt, hhd, hf, hnv, hvals, ht, ht', hv', hev⟩
    have ha_eq : σ.apply a = a :=
      (σ.apply_eq_of_eqOn (τ := Subst.id sig) (fun x hx ↦ by
        rw [(Term.isGround_iff a).mp hgt.is_ground] at hx; exact hx.elim)).trans (Subst.apply_id a)
    have hb_eq : σ.apply b = b := σ.apply_of_isValue hv'
    rw [ha_eq, hb_eq]
    exact .calcRoot ⟨f, srt, hhd, hf, hnv, hvals, ht, ht', hv', hev⟩
  | appLeft h₀ h₀' _ ih =>
    rw [Subst.apply_app, Subst.apply_app]
    exact .appLeft _ _ ih
  | appRight h₁ h₁' _ ih =>
    rw [Subst.apply_app, Subst.apply_app]
    exact .appRight _ _ ih

/-- `ReflTransGen (CalcStep I)` is closed under substitution. -/
theorem calcSteps_subst {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    (σ : Subst sig) {s t : Term sig} (h : Relation.ReflTransGen (CalcStep I) s t) :
    Relation.ReflTransGen (CalcStep I) (σ.apply s) (σ.apply t) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (calcStep_subst σ hstep)

/-- `CalcJoinable I` is closed under substitution. -/
theorem calcJoinable_subst {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    (σ : Subst sig) {s t : Term sig} (h : CalcJoinable I s t) :
    CalcJoinable I (σ.apply s) (σ.apply t) := by
  rcases h with ⟨r, hsr, htr⟩
  exact ⟨σ.apply r, calcSteps_subst σ hsr, calcSteps_subst σ htr⟩

/-- Left congruence for `ReflTransGen (CalcStep I)`. -/
theorem calcSteps_appLeft {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {t₀ t₀' t₁ : Term sig} {B : Ty sig.BaseSort}
    (h₀ : t₀.ty = .arr t₁.ty B) (h₀' : t₀'.ty = .arr t₁.ty B)
    (h : Relation.ReflTransGen (CalcStep I) t₀ t₀') :
    Relation.ReflTransGen (CalcStep I) (t₀.app t₁ h₀) (t₀'.app t₁ h₀') := by
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
    have hb_ty : b.ty = .arr t₁.ty B := (reflTransGen_rewriteStep_ty_eq hab).symm.trans h₀
    exact (ih hb_ty).tail (.appLeft hb_ty h₀' hbc)

/-- Right congruence for `ReflTransGen (CalcStep I)`. -/
theorem calcSteps_appRight {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {t₀ t₁ t₁' : Term sig} {B : Ty sig.BaseSort}
    (h₁ : t₀.ty = .arr t₁.ty B) (h₁' : t₀.ty = .arr t₁'.ty B)
    (h : Relation.ReflTransGen (CalcStep I) t₁ t₁') :
    Relation.ReflTransGen (CalcStep I) (t₀.app t₁ h₁) (t₀.app t₁' h₁') := by
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
    have hb_ty : t₀.ty = .arr b.ty B := by
      rw [← reflTransGen_rewriteStep_ty_eq hab]; exact h₁
    exact (ih hb_ty).tail (.appRight hb_ty h₁' hbc)

/-- Application congruence for `CalcJoinable I`. -/
theorem calcJoinable_app {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s₀ s₁ t₀ t₁ : Term sig} {B : Ty sig.BaseSort}
    (hs : s₀.ty = .arr s₁.ty B) (ht : t₀.ty = .arr t₁.ty B)
    (h0 : CalcJoinable I s₀ t₀) (h1 : CalcJoinable I s₁ t₁) :
    CalcJoinable I (s₀.app s₁ hs) (t₀.app t₁ ht) := by
  rcases h0 with ⟨r₀, hsr0, htr0⟩
  rcases h1 with ⟨r₁, hsr1, htr1⟩
  have hr_ty : r₀.ty = .arr r₁.ty B := by
    rw [← reflTransGen_rewriteStep_ty_eq hsr0, ← reflTransGen_rewriteStep_ty_eq hsr1]
    exact hs
  have hr0_s1 : r₀.ty = .arr s₁.ty B := by
    rw [← reflTransGen_rewriteStep_ty_eq hsr0]; exact hs
  have hr0_t1 : r₀.ty = .arr t₁.ty B := by
    rw [← reflTransGen_rewriteStep_ty_eq htr0]; exact ht
  refine ⟨r₀.app r₁ hr_ty, ?_, ?_⟩
  · exact (calcSteps_appLeft hs hr0_s1 hsr0).trans (calcSteps_appRight hr0_s1 hr_ty hsr1)
  · exact (calcSteps_appLeft ht hr0_t1 htr0).trans (calcSteps_appRight hr0_t1 hr_ty htr1)

/-- `ReflTransGen (CalcStep I)` preserves `evalSort`. -/
theorem calcSteps_evalSort_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : Relation.ReflTransGen (CalcStep I) s t) (srt : sig.TheorySort)
    (hgts : s.IsGroundTheory) (hgtt : t.IsGroundTheory)
    (hts : s.ty = .sort srt.1) (htt : t.ty = .sort srt.1) :
    I.evalSort s hgts srt hts = I.evalSort t hgtt srt htt := by
  induction h with
  | refl => rfl
  | @tail b c hab hbc ih =>
    have hgtb : b.IsGroundTheory :=
      ⟨(calcSteps_isTheory_iff hab).mp hgts.is_theory,
       (Term.isGround_iff b).mpr
         ((calcSteps_vars_eq hab).symm.trans ((Term.isGround_iff s).mp hgts.is_ground))⟩
    have htb : b.ty = .sort srt.1 := (reflTransGen_rewriteStep_ty_eq hab).symm.trans hts
    exact (ih hgtb htb).trans (calcStep_evalSort_eq hbc srt hgtb hgtt htb htt)

/-- Helper: a ground theory term of theory sort `s` whose spine arguments are all values, and
which is not itself a value, takes a root calculation step to its unique value. -/
private theorem calcStep_of_ground_theory_all_values {sig : Signature.{u}}
    (I : Interpretation.{u, v} sig) {t : Term sig} (hgt : t.IsGroundTheory)
    (s : sig.TheorySort) (ht : t.ty = .sort s.1) (hval : ¬ t.IsValue)
    (hall : ∀ v ∈ t.spineArgs, v.IsValue) :
    CalcStep I t (I.valueOfElem s (I.evalSort t hgt s ht)) := by
  cases hhd : t.spineHead with
  | inr x =>
    have hx : x ∈ t.vars := Term.mem_vars_of_spineHead_var hhd
    rw [(Term.isGround_iff t).mp hgt.is_ground] at hx
    exact hx.elim
  | inl f =>
    have hf : sig.isTheoryFun f := by
      have hsp := (Term.isTheory_iff_spine t).mp hgt.is_theory
      rw [hhd] at hsp
      exact hsp.1
    have hnv : ¬ sig.IsValueSym f := by
      intro hv
      apply hval
      have hnil : t.spineArgs = [] := by
        have hle := t.spineArgs_length_le_arity
        rw [hhd, Term.headTy_inl] at hle
        cases hfty : sig.funTy f with
        | sort _ =>
          rw [hfty, Ty.arity_sort] at hle
          exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
        | arr _ _ =>
          have hts := hv.ty_is_theory_sort
          rw [hfty] at hts
          exact hts.elim
      rw [Term.isValue_iff]
      refine ⟨f, Term.ext ?_, hv⟩
      rw [t.pre_eq_appList_spine, hhd, hnil, List.map_nil, PreTerm.appList_nil,
        PreTerm.ofHead_inl, Term.pre_funSym]
    refine .calcRoot ⟨f, s, hhd, hf, hnv, hall, ht, I.valueOfElem_ty s _,
      I.valueOfElem_isValue s _, fun _ ↦ (I.evalSort_valueOfElem s _ _).symm⟩

/-- Every ground theory term containing at least one non-value spine argument admits a
calculation step. -/
private theorem exists_calcStep_of_non_value_arg {sig : Signature.{u}}
    (I : Interpretation.{u, v} sig) :
    ∀ (w : Term sig), w.IsGroundTheory →
      (∃ v ∈ w.spineArgs, ¬ v.IsValue) → ∃ w', CalcStep I w w' := by
  intro w
  induction hw : w.size using Nat.strong_induction_on generalizing w with
  | _ m ihm =>
  intro hgtw ⟨v, hv_mem, hv_nv⟩
  have hwne : w.spineArgs ≠ [] := by
    intro hnil; rw [hnil] at hv_mem; cases hv_mem
  obtain ⟨w₀, w₁, hw_ty, hw_eq⟩ := Term.exists_app_of_spineArgs_ne_nil hwne
  rw [hw_eq] at hw hgtw hv_mem ⊢
  have hgtw0 : w₀.IsGroundTheory := hgtw.app_left
  have hgtw1 : w₁.IsGroundTheory := hgtw.app_right
  rw [Term.spineArgs_app, List.mem_append, List.mem_singleton] at hv_mem
  rcases hv_mem with hv0 | rfl
  · have hsz0 : w₀.size < m := by rw [← hw, Term.size_app]; omega
    obtain ⟨w₀', hstep⟩ := ihm w₀.size hsz0 w₀ rfl hgtw0 ⟨v, hv0, hv_nv⟩
    have h0'_ty : w₀'.ty = .arr w₁.ty _ := (rewriteStep_ty_eq hstep).symm.trans hw_ty
    exact ⟨w₀'.app w₁ h0'_ty, .appLeft hw_ty h0'_ty hstep⟩
  · have hAB : IsTheoryTy sig.isTheorySort w₀.ty :=
      Term.isTheoryTy_of_isTheory_of_isGround w₀ hgtw0.is_theory hgtw0.is_ground
    rw [hw_ty] at hAB
    cases h1ty : v.ty with
    | arr _ _ => rw [h1ty] at hAB; cases hAB
    | sort s₁ =>
      have hs₁ : sig.isTheorySort s₁ := by rw [h1ty] at hAB; exact hAB.dom_isTheorySort
      have hsz1 : v.size < m := by rw [← hw, Term.size_app]; omega
      by_cases hall1 : ∀ u ∈ v.spineArgs, u.IsValue
      · let val1 := I.valueOfElem ⟨s₁, hs₁⟩ (I.evalSort v hgtw1 ⟨s₁, hs₁⟩ h1ty)
        have hstep1 : CalcStep I v val1 :=
          calcStep_of_ground_theory_all_values I hgtw1 ⟨s₁, hs₁⟩ h1ty hv_nv hall1
        have hw_ty' : w₀.ty = .arr val1.ty w.ty := by
          rw [← rewriteStep_ty_eq hstep1]; exact hw_ty
        exact ⟨w₀.app val1 hw_ty', .appRight hw_ty hw_ty' hstep1⟩
      · push Not at hall1
        obtain ⟨w₁', hstep1⟩ := ihm v.size hsz1 v rfl hgtw1 hall1
        have hw_ty' : w₀.ty = .arr w₁'.ty w.ty := by
          rw [← rewriteStep_ty_eq hstep1]; exact hw_ty
        exact ⟨w₀.app w₁' hw_ty', .appRight hw_ty hw_ty' hstep1⟩

/-- Every ground theory term of a theory sort reduces via `→_∅*` to the unique value with the same
interpretation. -/
theorem evalGround_calcSteps_value {sig : Signature.{u}} (I : Interpretation.{u, v} sig) :
    ∀ (t : Term sig) (hgt : t.IsGroundTheory) (s : sig.TheorySort) (ht : t.ty = .sort s.1),
      Relation.ReflTransGen (CalcStep I) t (I.valueOfElem s (I.evalSort t hgt s ht)) := by
  intro t
  induction hsz : t.size using Nat.strong_induction_on generalizing t with
  | _ n ih =>
  intro hgt s ht
  by_cases hval : t.IsValue
  · have heq : t = I.valueOfElem s (I.evalSort t hgt s ht) :=
      I.value_eq_of_evalSort_eq hval (I.valueOfElem_isValue s _) s ht (I.valueOfElem_ty s _)
        (I.evalSort_valueOfElem s _ _).symm
    exact heq ▸ Relation.ReflTransGen.refl
  · by_cases hall : ∀ v ∈ t.spineArgs, v.IsValue
    · exact .single (calcStep_of_ground_theory_all_values I hgt s ht hval hall)
    · push Not at hall
      obtain ⟨u, hstep⟩ := exists_calcStep_of_non_value_arg I t hgt hall
      have hsz_u : u.size < n := hsz ▸ calcStep_size_lt hstep
      have hgt_u : u.IsGroundTheory := (calcStep_isGroundTheory_iff hstep).mp hgt
      have ht_u : u.ty = .sort s.1 := (rewriteStep_ty_eq hstep).symm.trans ht
      have hev_eq : I.evalSort t hgt s ht = I.evalSort u hgt_u s ht_u :=
        calcStep_evalSort_eq hstep s hgt hgt_u ht ht_u
      rw [hev_eq]
      exact Relation.ReflTransGen.head hstep (ih u.size hsz_u u rfl hgt_u s ht_u)

/-- Two ground theory terms of the same theory sort with equal interpretations are
`↓_∅`-joinable. -/
theorem calcJoinable_of_evalSort_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (hgts : s.IsGroundTheory) (hgtt : t.IsGroundTheory)
    (srt : sig.TheorySort) (hs : s.ty = .sort srt.1) (ht : t.ty = .sort srt.1)
    (heq : I.evalSort s hgts srt hs = I.evalSort t hgtt srt ht) :
    CalcJoinable I s t := by
  refine ⟨I.valueOfElem srt (I.evalSort s hgts srt hs),
    evalGround_calcSteps_value I s hgts srt hs, ?_⟩
  rw [heq]
  exact evalGround_calcSteps_value I t hgtt srt ht

/-- A calculation step on a term that is not a root redex preserves the spine head and updates
exactly one spine argument by a single `CalcStep`. -/
theorem calcStep_spine_of_not_root {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : CalcStep I s t) (hnot : ¬ IsCalcRoot I s t) :
    s.spineHead = t.spineHead ∧
    ∃ (hlen : s.spineArgs.length = t.spineArgs.length)
      (idx : ℕ) (hi : idx < s.spineArgs.length),
      CalcStep I s.spineArgs[idx] (t.spineArgs[idx]'(hlen ▸ hi)) ∧
      ∀ (j : ℕ) (hj : j < s.spineArgs.length), j ≠ idx →
        s.spineArgs[j] = t.spineArgs[j]'(hlen ▸ hj) := by
  induction h with
  | rule hρ _ => exact hρ.elim
  | calcRoot hc => exact (hnot hc).elim
  | @appLeft t₀ t₀' t₁ B h₀ h₀' hstep ih =>
    have ⟨hhd, hlen, idx, hi, hstep_i, hrest⟩ := ih (not_isCalcRoot_of_arr h₀)
    refine ⟨?_, ?_, idx, ?_, ?_, ?_⟩
    · simp only [Term.spineHead_app, hhd]
    · simp only [Term.spineArgs_app, List.length_append, List.length_singleton, hlen]
    · simp only [Term.spineArgs_app, List.length_append, List.length_singleton]; omega
    · simp only [Term.spineArgs_app, List.getElem_append_left hi,
        List.getElem_append_left (hlen ▸ hi)]
      exact hstep_i
    · intro j hj hne
      simp only [Term.spineArgs_app, List.length_append, List.length_singleton] at hj
      by_cases hlt : j < t₀.spineArgs.length
      · simp only [Term.spineArgs_app, List.getElem_append_left hlt,
          List.getElem_append_left (hlen ▸ hlt)]
        exact hrest j hlt hne
      · have hjeq : j = t₀.spineArgs.length := by omega
        subst hjeq
        simp only [Term.spineArgs_app]
        rw [List.getElem_append_right (le_refl _), List.getElem_append_right (by omega)]
        have hz1 : t₀.spineArgs.length - t₀.spineArgs.length = 0 := Nat.sub_self _
        have hz2 : t₀.spineArgs.length - t₀'.spineArgs.length = 0 := by omega
        simp only [hz1, hz2, List.getElem_singleton]
  | @appRight t₀ t₁ t₁' B h₁ h₁' hstep _ =>
    refine ⟨?_, ?_, t₀.spineArgs.length, ?_, ?_, ?_⟩
    · simp only [Term.spineHead_app]
    · simp only [Term.spineArgs_app, List.length_append, List.length_singleton]
    · simp only [Term.spineArgs_app, List.length_append, List.length_singleton]; omega
    · simp only [Term.spineArgs_app]
      rw [List.getElem_append_right (le_refl _), List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
      exact hstep
    · intro j hj hne
      simp only [Term.spineArgs_app, List.length_append, List.length_singleton] at hj
      have hlt : j < t₀.spineArgs.length := by omega
      simp only [Term.spineArgs_app, List.getElem_append_left hlt]

/-- A calculation step on a non-theory term preserves the spine head and updates exactly one
spine argument. -/
theorem calcStep_spine_of_not_theory {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} (h : CalcStep I s t) (hnt : ¬ s.IsTheory) :
    s.spineHead = t.spineHead ∧
    ∃ (hlen : s.spineArgs.length = t.spineArgs.length)
      (idx : ℕ) (hi : idx < s.spineArgs.length),
      CalcStep I s.spineArgs[idx] (t.spineArgs[idx]'(hlen ▸ hi)) ∧
      ∀ (j : ℕ) (hj : j < s.spineArgs.length), j ≠ idx →
        s.spineArgs[j] = t.spineArgs[j]'(hlen ▸ hj) :=
  calcStep_spine_of_not_root h (fun hc ↦ hnt hc.lhs_isGroundTheory.is_theory)

/-- `ReflTransGen (CalcStep I)` on an arrow-typed term preserves spine head, spine length, and
relates spine arguments pointwise by `ReflTransGen (CalcStep I)`. -/
theorem calcSteps_spine_of_arr {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} {A B : Ty sig.BaseSort} (hty : s.ty = .arr A B)
    (h : Relation.ReflTransGen (CalcStep I) s t) :
    s.spineHead = t.spineHead ∧
    ∃ (hlen : s.spineArgs.length = t.spineArgs.length),
      ∀ (i : ℕ) (hi : i < s.spineArgs.length),
        Relation.ReflTransGen (CalcStep I) s.spineArgs[i] (t.spineArgs[i]'(hlen ▸ hi)) := by
  induction h with
  | refl => exact ⟨rfl, rfl, fun _ _ ↦ .refl⟩
  | @tail b c hab hbc ih =>
    obtain ⟨hhd1, hlen1, hargs1⟩ := ih
    have htb : b.ty = .arr A B := (reflTransGen_rewriteStep_ty_eq hab).symm.trans hty
    obtain ⟨hhd2, hlen2, idx, hi, hstep_idx, hrest⟩ :=
      calcStep_spine_of_not_root hbc (not_isCalcRoot_of_arr htb)
    refine ⟨hhd1.trans hhd2, hlen1.trans hlen2, fun i hi_s ↦ ?_⟩
    have hi_b : i < b.spineArgs.length := hlen1 ▸ hi_s
    by_cases hidx : i = idx
    · subst hidx
      exact (hargs1 i hi_s).tail hstep_idx
    · rw [← hrest i hi_b hidx]
      exact hargs1 i hi_s

/-- `CalcJoinable I` on an arrow-typed term preserves spine head, spine length, and relates spine
arguments pointwise by `CalcJoinable I`. -/
theorem calcJoinable_spine_of_arr {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s t : Term sig} {A B : Ty sig.BaseSort} (hty : s.ty = .arr A B)
    (h : CalcJoinable I s t) :
    s.spineHead = t.spineHead ∧
    ∃ (hlen : s.spineArgs.length = t.spineArgs.length),
      ∀ (i : ℕ) (hi : i < s.spineArgs.length),
        CalcJoinable I s.spineArgs[i] (t.spineArgs[i]'(hlen ▸ hi)) := by
  rcases h with ⟨r, hsr, htr⟩
  have htt : t.ty = .arr A B := (calcJoinable_ty_eq ⟨r, hsr, htr⟩).symm.trans hty
  obtain ⟨hhd1, hlen1, hargs1⟩ := calcSteps_spine_of_arr hty hsr
  obtain ⟨hhd2, hlen2, hargs2⟩ := calcSteps_spine_of_arr htt htr
  refine ⟨hhd1.trans hhd2.symm, hlen1.trans hlen2.symm, fun i hi ↦ ?_⟩
  exact ⟨r.spineArgs[i]'(hlen1 ▸ hi), hargs1 i hi, hargs2 i (by omega)⟩

/-! ### Abstract Termination Concepts (Section 3, `main.tex:369-383, 475-493`) -/

/-- A binary relation on terms is type-preserving if related terms have the same type. -/
def IsTypePreserving {sig : Signature.{u}} (rel : Term sig → Term sig → Prop) : Prop :=
  ∀ ⦃s t : Term sig⦄, rel s t → s.ty = t.ty

/-- A relation `rel` orients a rewrite rule `ℓ → r [φ]` if `ℓσ rel rσ` for every substitution `σ`
respecting the rule (Section 3, `main.tex:369-371`). -/
def Orients {sig : Signature.{u}} (I : Interpretation.{u, v} sig)
    (rel : Term sig → Term sig → Prop) (ρ : RewriteRule sig) : Prop :=
  ∀ σ : Subst sig, Respects I ρ σ → rel (σ.apply ρ.lhs) (σ.apply ρ.rhs)

/-- Characterization of `Orients`. -/
theorem orients_iff {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {rel : Term sig → Term sig → Prop} {ρ : RewriteRule sig} :
    Orients I rel ρ ↔ ∀ σ : Subst sig, Respects I ρ σ → rel (σ.apply ρ.lhs) (σ.apply ρ.rhs) := by
  rfl

/-- A relation `rel` is rule-monotonic if it is preserved under application contexts whenever the
rewritten subterm is not a theory term (Section 3, `main.tex:376-382`). -/
structure IsRuleMonotonic {sig : Signature.{u}} (rel : Term sig → Term sig → Prop) : Prop where
  /-- Left congruence when `t₀` is not a theory term. -/
  app_left : ∀ {t₀ t₀' t₁ : Term sig} {B : Ty sig.BaseSort}
    (h₀ : t₀.ty = .arr t₁.ty B) (h₀' : t₀'.ty = .arr t₁.ty B),
    ¬ t₀.IsTheory → rel t₀ t₀' → rel (t₀.app t₁ h₀) (t₀'.app t₁ h₀')
  /-- Right congruence when `t₁` is not a theory term. -/
  app_right : ∀ {t₀ t₁ t₁' : Term sig} {B : Ty sig.BaseSort}
    (h₁ : t₀.ty = .arr t₁.ty B) (h₁' : t₀.ty = .arr t₁'.ty B),
    ¬ t₁.IsTheory → rel t₁ t₁' → rel (t₀.app t₁ h₁) (t₀.app t₁' h₁')

/-- Every rewrite step is either a calculation step `→_∅` or a step in any rule-monotonic relation
orienting every rule in `R`. -/
theorem rewriteStep_subset_calcStep_or_rel {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {R : Set (RewriteRule sig)} {rel : Term sig → Term sig → Prop}
    (horient : ∀ ρ ∈ R, Orients I rel ρ) (hmono : IsRuleMonotonic rel)
    {s t : Term sig} (h : RewriteStep I R s t) :
    CalcStep I s t ∨ (¬ s.IsTheory ∧ rel s t) := by
  induction h with
  | @rule ρ hρ σ hσ =>
    exact Or.inr ⟨σ.not_isTheory_apply ρ.lhs_not_theory, horient ρ hρ σ hσ⟩
  | calcRoot hc => exact Or.inl (.calcRoot hc)
  | appLeft h₀ h₀' _ ih =>
    rcases ih with hcalc | ⟨hnt, hrel⟩
    · exact Or.inl (.appLeft h₀ h₀' hcalc)
    · refine Or.inr ⟨?_, hmono.app_left h₀ h₀' hnt hrel⟩
      intro hth
      exact hnt ((Term.isTheory_app_iff _ _ _).mp hth).1
  | appRight h₁ h₁' _ ih =>
    rcases ih with hcalc | ⟨hnt, hrel⟩
    · exact Or.inl (.appRight h₁ h₁' hcalc)
    · refine Or.inr ⟨?_, hmono.app_right h₁ h₁' hnt hrel⟩
      intro hth
      exact hnt ((Term.isTheory_app_iff _ _ _).mp hth).2

/-- Relative termination: if `r₁` and `r₂` are terminating and `r₁ ; r₂ ⊆ r₂`, then `r₁ ⊔ r₂` is
terminating. -/
theorem terminating_sup_of_comp_le {α : Type*} {r₁ r₂ : α → α → Prop}
    (h₁ : Relation.Terminating r₁) (h₂ : Relation.Terminating r₂)
    (hcomp : Relation.Comp r₁ r₂ ≤ r₂) :
    Relation.Terminating (r₁ ⊔ r₂) := by
  have hstar : ∀ ⦃a b c⦄, Relation.ReflTransGen r₁ a b → r₂ b c → r₂ a c := by
    intro a b c hab hbc
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact hbc
    | head hstep _ ih => exact hcomp _ _ ⟨_, hstep, ih⟩
  rw [Relation.Terminating.iff_forall_sn]
  intro x
  have hsn2 : Relation.SN r₂ x := h₂.apply x
  induction hsn2 with
  | intro a _ ih2 =>
    have haux : ∀ b, Relation.ReflTransGen r₁ a b → Relation.SN (r₁ ⊔ r₂) b := by
      intro b hab
      have hsn1 : Relation.SN r₁ b := h₁.apply b
      induction hsn1 with
      | intro c _ ih1 =>
        refine Relation.SN.intro fun d hcd ↦ ?_
        rcases hcd with h1 | h2
        · exact ih1 d h1 (hab.tail h1)
        · exact ih2 d (hstar hab h2)
    exact haux a .refl

/-- Abstract LCSTRS termination criterion (Section 3, `main.tex:358-383, 475-493`): if a relation
`rel` orients all rules in `R`, is rule-monotonic, is terminating, and satisfies
`(→_∅ ; rel) ⊆ rel`, then `→_R` is terminating. -/
theorem terminating_of_orienting_relation {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {R : Set (RewriteRule sig)} {rel : Term sig → Term sig → Prop}
    (horient : ∀ ρ ∈ R, Orients I rel ρ) (hmono : IsRuleMonotonic rel)
    (hwf : Relation.Terminating rel) (hcomp : Relation.Comp (CalcStep I) rel ≤ rel) :
    Relation.Terminating (RewriteStep I R) := by
  have hsup := terminating_sup_of_comp_le (calcStep_terminating I) hwf hcomp
  refine hsup.of_le fun s t hst ↦ ?_
  rcases rewriteStep_subset_calcStep_or_rel horient hmono hst with hc | ⟨_, hr⟩
  · exact Or.inl hc
  · exact Or.inr hr

end Papers.arxiv_2307_13519
