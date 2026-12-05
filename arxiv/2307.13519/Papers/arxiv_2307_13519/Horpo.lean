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

public import Mathlib.Data.Multiset.ZeroCons
public import Papers.arxiv_2307_13519.Semantics

import Cslib.Foundations.Relation.Confluence
import Mathlib.Data.List.Perm.Basic

/-!
# Higher-Order Recursive Path Ordering (HORPO) for LCSTRSs

This module formalizes the higher-order recursive path ordering `(≽_φ, ≻_φ, ▷_φ)` on LCSTRSs
from Section 3 of *Higher-Order LCTRSs and Their Termination* (`arXiv:2307.13519`,
lines 386–490) and proves two of the four soundness properties required for termination:
rule orientation (`main.tex:484-485`) and rule-monotonicity (`main.tex:486`).

## Main definitions

- `Status`: function-symbol status `l` (lexicographic) or `m_k` (multiset of arity `k ≥ 2`).
- `HorpoParams`: theory order symbols `(⊐_A, ⊒_A)`, precedence `▶`, and status `stat`.
- `LexExt` and `GenMultisetExt`: lexicographic and generalized multiset extensions.
- `HorpoKind`, `HorpoRel`, `HorpoWeak` (`≽_φ`), `HorpoStrict` (`≻_φ`), and `HorpoUntyped` (`▷_φ`).

## Main results

- `horpoWeak_ty_eq` and `horpoStrict_ty_eq`: `≽_φ` and `≻_φ` are type-preserving.
- `genMultisetExt_iff_list_witness` and `horpoUntyped_mul_of_genMultisetExt`: exact equivalence
  between the multiset clause and `GenMultisetExt`.
- `horpoStrict_top_orients`: `ℓ ≻_φ r` implies `≻_⊤` orients `ℓ → r [φ]` (`main.tex:484-485`).
- `horpoStrict_top_ruleMonotonic`: `≻_⊤` is rule-monotonic (`main.tex:486`).
-/

public section

namespace Papers.arxiv_2307_13519

universe u v

/-- Status assigned to each function symbol: lexicographic `l` or multiset `m_k` (`k ≥ 2`)
(Section 3, `main.tex:400`). -/
inductive Status : Type
  /-- Lexicographic status `l`. -/
  | lex : Status
  /-- Multiset status `m_k` with `k ≥ 2`. -/
  | mul : (k : ℕ) → 2 ≤ k → Status

/-- Semantic interpretation of a binary relation symbol `sym : s → s → 𝔹` as a `Prop` relation on
`I.Carrier s`. -/
def relOfTheorySym {sig : Signature.{u}} (I : Interpretation.{u, v} sig) (s : sig.TheorySort)
    (sym : sig.FunSym) (h_th : sig.isTheoryFun sym)
    (h_ty : sig.funTy sym = .arr (.sort s.1) (.arr (.sort s.1) (.sort sig.boolSort)))
    (x y : I.Carrier s) : Prop :=
  I.boolEquiv
    ((castTyInterp (Carrier := I.Carrier) h_ty (I.funInterp sym h_th) :
      I.Carrier s → I.Carrier s → I.Carrier sig.boolTheorySort) x y) = true

/-- Characterization of `relOfTheorySym` in terms of `I.funInterp` and `I.boolEquiv`. -/
theorem relOfTheorySym_iff {sig : Signature.{u}} (I : Interpretation.{u, v} sig)
    (s : sig.TheorySort) (sym : sig.FunSym) (h_th : sig.isTheoryFun sym)
    (h_ty : sig.funTy sym = .arr (.sort s.1) (.arr (.sort s.1) (.sort sig.boolSort)))
    (x y : I.Carrier s) :
    relOfTheorySym I s sym h_th h_ty x y ↔
      I.boolEquiv
        ((castTyInterp (Carrier := I.Carrier) h_ty (I.funInterp sym h_th) :
          I.Carrier s → I.Carrier s → I.Carrier sig.boolTheorySort) x y) = true := by
  rfl

/-- Parameters defining HORPO on an LCSTRS: well-founded theory orderings `(⊐_A, ⊒_A)`, a
well-founded precedence `▶` placing non-theory symbols above theory symbols, and a status map
`stat` (Section 3, `main.tex:388-401`). -/
structure HorpoParams {sig : Signature.{u}} (I : Interpretation.{u, v} sig) :
    Type (max u (v + 1)) where
  /-- Theory symbol `⊐_A : A → A → 𝔹` for each theory sort `A`. -/
  gtSym : sig.TheorySort → sig.FunSym
  /-- Theory symbol `⊒_A : A → A → 𝔹` for each theory sort `A`. -/
  geSym : sig.TheorySort → sig.FunSym
  /-- Each `⊐_A` is a theory symbol. -/
  gtSym_theory : ∀ s, sig.isTheoryFun (gtSym s)
  /-- Each `⊒_A` is a theory symbol. -/
  geSym_theory : ∀ s, sig.isTheoryFun (geSym s)
  /-- Each `⊐_A` has type `A → A → 𝔹`. -/
  gtSym_ty : ∀ s, sig.funTy (gtSym s) = .arr (.sort s.1) (.arr (.sort s.1) (.sort sig.boolSort))
  /-- Each `⊒_A` has type `A → A → 𝔹`. -/
  geSym_ty : ∀ s, sig.funTy (geSym s) = .arr (.sort s.1) (.arr (.sort s.1) (.sort sig.boolSort))
  /-- `⟦⊐_A⟧` is well-founded (terminating, i.e. no infinite descending chains). -/
  gt_wf : ∀ s, Relation.Terminating (relOfTheorySym I s (gtSym s) (gtSym_theory s) (gtSym_ty s))
  /-- `⟦⊒_A⟧` is the reflexive closure of `⟦⊐_A⟧`. -/
  ge_refl_closure : ∀ s (x y : I.Carrier s),
    relOfTheorySym I s (geSym s) (geSym_theory s) (geSym_ty s) x y ↔
      x = y ∨ relOfTheorySym I s (gtSym s) (gtSym_theory s) (gtSym_ty s) x y
  /-- Precedence `▶` on function symbols. -/
  prec : sig.FunSym → sig.FunSym → Prop
  /-- Precedence `▶` is well-founded (no infinite descending chains). -/
  prec_wf : Relation.Terminating prec
  /-- Every non-theory symbol precedes every theory symbol (`f ▶ g` for `f ∉ F_ϑ, g ∈ F_ϑ`). -/
  prec_non_theory_theory : ∀ f g, ¬ sig.isTheoryFun f → sig.isTheoryFun g → prec f g
  /-- Status assignment `stat : F → {l, m_2, m_3, ...}`. -/
  stat : sig.FunSym → Status

namespace HorpoParams

variable {sig : Signature.{u}} {I : Interpretation.{u, v} sig} (P : HorpoParams I)

/-- Semantic strict theory relation `⟦⊐_s⟧` on `I.Carrier s`. -/
def gtRel (s : sig.TheorySort) (x y : I.Carrier s) : Prop :=
  relOfTheorySym I s (P.gtSym s) (P.gtSym_theory s) (P.gtSym_ty s) x y

/-- Characterization of `P.gtRel` via `relOfTheorySym`. -/
theorem gtRel_iff (s : sig.TheorySort) (x y : I.Carrier s) :
    P.gtRel s x y ↔ relOfTheorySym I s (P.gtSym s) (P.gtSym_theory s) (P.gtSym_ty s) x y := by
  rfl

/-- Semantic weak theory relation `⟦⊒_s⟧` on `I.Carrier s`. -/
def geRel (s : sig.TheorySort) (x y : I.Carrier s) : Prop :=
  relOfTheorySym I s (P.geSym s) (P.geSym_theory s) (P.geSym_ty s) x y

/-- `geRel` is the reflexive closure of `gtRel`. -/
theorem geRel_iff (s : sig.TheorySort) (x y : I.Carrier s) :
    P.geRel s x y ↔ x = y ∨ P.gtRel s x y :=
  P.ge_refl_closure s x y

/-- `gtRel` is terminating (well-founded). -/
theorem gtRel_terminating (s : sig.TheorySort) : Relation.Terminating (P.gtRel s) :=
  P.gt_wf s

/-- Build the binary comparison term `(sym s) t` for a binary theory predicate
`sym : srt → srt → 𝔹`. -/
def mkBinPredTerm (srt : sig.TheorySort) (sym : sig.FunSym)
    (hsym_ty : sig.funTy sym = .arr (.sort srt.1) (.arr (.sort srt.1) (.sort sig.boolSort)))
    (s t : Term sig) (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1) : Term sig :=
  let t0 : Term sig :=
    (Term.funSym sig sym).app s (B := .arr (.sort srt.1) (.sort sig.boolSort))
      (by rw [Term.ty_funSym, hsym_ty, hs_ty])
  t0.app t (B := .sort sig.boolSort) (by rw [Term.ty_app, ht_ty])

@[simp]
theorem ty_mkBinPredTerm (srt : sig.TheorySort) (sym : sig.FunSym)
    (hsym_ty : sig.funTy sym = .arr (.sort srt.1) (.arr (.sort srt.1) (.sort sig.boolSort)))
    (s t : Term sig) (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1) :
    (mkBinPredTerm srt sym hsym_ty s t hs_ty ht_ty).ty = .sort sig.boolSort :=
  Term.ty_app _ _ _

@[simp]
theorem vars_mkBinPredTerm (srt : sig.TheorySort) (sym : sig.FunSym)
    (hsym_ty : sig.funTy sym = .arr (.sort srt.1) (.arr (.sort srt.1) (.sort sig.boolSort)))
    (s t : Term sig) (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1) :
    (mkBinPredTerm srt sym hsym_ty s t hs_ty ht_ty).vars = s.vars ∪ t.vars := by
  unfold mkBinPredTerm
  simp only [Term.vars_app, Term.vars_funSym, Set.empty_union]

theorem isTheory_mkBinPredTerm (srt : sig.TheorySort) (sym : sig.FunSym)
    (hsym_th : sig.isTheoryFun sym)
    (hsym_ty : sig.funTy sym = .arr (.sort srt.1) (.arr (.sort srt.1) (.sort sig.boolSort)))
    (s t : Term sig) (hs_th : s.IsTheory) (ht_th : t.IsTheory)
    (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1) :
    (mkBinPredTerm srt sym hsym_ty s t hs_ty ht_ty).IsTheory := by
  unfold mkBinPredTerm
  rw [Term.isTheory_app_iff, Term.isTheory_app_iff, Term.isTheory_funSym]
  exact ⟨⟨hsym_th, hs_th⟩, ht_th⟩

/-- Build a logical constraint from a binary theory predicate `sym : srt → srt → 𝔹`. -/
def mkBinPredConstraint (φ : LogicalConstraint sig) (srt : sig.TheorySort)
    (sym : sig.FunSym) (hsym_th : sig.isTheoryFun sym)
    (hsym_ty : sig.funTy sym = .arr (.sort srt.1) (.arr (.sort srt.1) (.sort sig.boolSort)))
    (s t : Term sig) (hs_th : s.IsTheory) (ht_th : t.IsTheory)
    (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1)
    (hvars : s.vars ∪ t.vars ⊆ φ.term.vars) : LogicalConstraint sig where
  term := mkBinPredTerm srt sym hsym_ty s t hs_ty ht_ty
  is_theory := isTheory_mkBinPredTerm srt sym hsym_th hsym_ty s t hs_th ht_th hs_ty ht_ty
  ty_eq := ty_mkBinPredTerm srt sym hsym_ty s t hs_ty ht_ty
  vars_theory_sort x hx := by
    rw [vars_mkBinPredTerm] at hx
    exact φ.vars_theory_sort x (hvars hx)

@[simp]
theorem term_mkBinPredConstraint (φ : LogicalConstraint sig) (srt : sig.TheorySort)
    (sym : sig.FunSym) (hsym_th : sig.isTheoryFun sym)
    (hsym_ty : sig.funTy sym = .arr (.sort srt.1) (.arr (.sort srt.1) (.sort sig.boolSort)))
    (s t : Term sig) (hs_th : s.IsTheory) (ht_th : t.IsTheory)
    (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1)
    (hvars : s.vars ∪ t.vars ⊆ φ.term.vars) :
    (mkBinPredConstraint φ srt sym hsym_th hsym_ty s t hs_th ht_th hs_ty ht_ty hvars).term =
      mkBinPredTerm srt sym hsym_ty s t hs_ty ht_ty := by rfl

/-- Build the logical constraint `⊐_srt s t` when `Var(s) ∪ Var(t) ⊆ Var(φ)`. -/
def mkGtConstraint (φ : LogicalConstraint sig) (srt : sig.TheorySort)
    (s t : Term sig) (hs_th : s.IsTheory) (ht_th : t.IsTheory)
    (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1)
    (hvars : s.vars ∪ t.vars ⊆ φ.term.vars) : LogicalConstraint sig :=
  mkBinPredConstraint φ srt (P.gtSym srt) (P.gtSym_theory srt) (P.gtSym_ty srt)
    s t hs_th ht_th hs_ty ht_ty hvars

/-- Variables of `mkGtConstraint` are `s.vars ∪ t.vars`. -/
@[simp]
theorem vars_mkGtConstraint (φ : LogicalConstraint sig) (srt : sig.TheorySort)
    (s t : Term sig) (hs_th : s.IsTheory) (ht_th : t.IsTheory)
    (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1)
    (hvars : s.vars ∪ t.vars ⊆ φ.term.vars) :
    (P.mkGtConstraint φ srt s t hs_th ht_th hs_ty ht_ty hvars).term.vars = s.vars ∪ t.vars :=
  vars_mkBinPredTerm srt (P.gtSym srt) (P.gtSym_ty srt) s t hs_ty ht_ty

/-- Build the logical constraint `⊒_srt s t` when `Var(s) ∪ Var(t) ⊆ Var(φ)`. -/
def mkGeConstraint (φ : LogicalConstraint sig) (srt : sig.TheorySort)
    (s t : Term sig) (hs_th : s.IsTheory) (ht_th : t.IsTheory)
    (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1)
    (hvars : s.vars ∪ t.vars ⊆ φ.term.vars) : LogicalConstraint sig :=
  mkBinPredConstraint φ srt (P.geSym srt) (P.geSym_theory srt) (P.geSym_ty srt)
    s t hs_th ht_th hs_ty ht_ty hvars

/-- Variables of `mkGeConstraint` are `s.vars ∪ t.vars`. -/
@[simp]
theorem vars_mkGeConstraint (φ : LogicalConstraint sig) (srt : sig.TheorySort)
    (s t : Term sig) (hs_th : s.IsTheory) (ht_th : t.IsTheory)
    (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1)
    (hvars : s.vars ∪ t.vars ⊆ φ.term.vars) :
    (P.mkGeConstraint φ srt s t hs_th ht_th hs_ty ht_ty hvars).term.vars = s.vars ∪ t.vars :=
  vars_mkBinPredTerm srt (P.geSym srt) (P.geSym_ty srt) s t hs_ty ht_ty

/-- Evaluating `mkBinPredConstraint` under a value-assigning substitution `σ` reduces to
`relOfTheorySym` on `⟦sσ⟧` and `⟦tσ⟧`. -/
theorem evalConstraint_mkBinPredConstraint (φ : LogicalConstraint sig) (srt : sig.TheorySort)
    (sym : sig.FunSym) (hsym_th : sig.isTheoryFun sym)
    (hsym_ty : sig.funTy sym = .arr (.sort srt.1) (.arr (.sort srt.1) (.sort sig.boolSort)))
    (s t : Term sig) (hs_th : s.IsTheory) (ht_th : t.IsTheory)
    (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1)
    (hvars : s.vars ∪ t.vars ⊆ φ.term.vars)
    (σ : Subst sig) (hval : ∀ x ∈ s.vars ∪ t.vars, (σ.toFun x).IsValue) :
    (I.evalConstraint
      (mkBinPredConstraint φ srt sym hsym_th hsym_ty s t hs_th ht_th hs_ty ht_ty hvars) σ
      (fun x hx ↦ hval x (by simpa only [term_mkBinPredConstraint, vars_mkBinPredTerm] using hx)) =
        true) ↔
      relOfTheorySym I srt sym hsym_th hsym_ty
        (I.evalSort (σ.apply s)
          (σ.isGroundTheory_apply_of_values hs_th (fun x hx ↦ hval x (Or.inl hx)))
          srt ((Subst.ty_apply σ s).trans hs_ty))
        (I.evalSort (σ.apply t)
          (σ.isGroundTheory_apply_of_values ht_th (fun x hx ↦ hval x (Or.inr hx)))
          srt ((Subst.ty_apply σ t).trans ht_ty)) := by
  rw [I.evalConstraint_eq]
  unfold relOfTheorySym
  have happ_eq :
      σ.apply (mkBinPredConstraint φ srt sym hsym_th hsym_ty s t hs_th ht_th hs_ty ht_ty hvars).term
        = mkBinPredTerm srt sym hsym_ty (σ.apply s) (σ.apply t)
            ((Subst.ty_apply σ s).trans hs_ty) ((Subst.ty_apply σ t).trans ht_ty) := by
    apply Term.ext
    rw [Subst.pre_apply, term_mkBinPredConstraint]
    unfold mkBinPredTerm
    simp only [Term.pre_app, Term.pre_funSym, PreTerm.subst_app, PreTerm.subst_funSym,
      Subst.pre_apply]
  have hgt_s : (σ.apply s).IsGroundTheory :=
    σ.isGroundTheory_apply_of_values hs_th (fun x hx ↦ hval x (Or.inl hx))
  have hgt_t : (σ.apply t).IsGroundTheory :=
    σ.isGroundTheory_apply_of_values ht_th (fun x hx ↦ hval x (Or.inr hx))
  have hgt_rhs : (mkBinPredTerm srt sym hsym_ty (σ.apply s) (σ.apply t)
      ((Subst.ty_apply σ s).trans hs_ty) ((Subst.ty_apply σ t).trans ht_ty)).IsGroundTheory :=
    Term.IsGroundTheory.app _ (Term.IsGroundTheory.app _ (Term.IsGroundTheory.funSym hsym_th) hgt_s)
      hgt_t
  rw [I.evalSort_congr happ_eq sig.boolTheorySort _ hgt_rhs _ (Term.ty_app _ _ _)]
  have hev := I.evalSort_app₂ (f := sym) (t₁ := σ.apply s) (t₂ := σ.apply t)
    (s₁ := srt) (s₂ := srt) (r := sig.boolTheorySort) hsym_th hsym_ty
    ((Subst.ty_apply σ s).trans hs_ty) ((Subst.ty_apply σ t).trans ht_ty)
    (by rw [Term.ty_funSym, hsym_ty, Subst.ty_apply, hs_ty]; rfl)
    (by rw [Term.ty_app, Subst.ty_apply, ht_ty]) hgt_rhs hgt_s hgt_t
  exact Iff.of_eq (congrArg (fun b ↦ I.boolEquiv b = true) hev)

/-- Evaluating `P.mkGtConstraint` under a value-assigning substitution `σ` reduces to `P.gtRel`
on `⟦sσ⟧` and `⟦tσ⟧`. -/
theorem evalConstraint_mkGtConstraint (φ : LogicalConstraint sig) (srt : sig.TheorySort)
    (s t : Term sig) (hs_th : s.IsTheory) (ht_th : t.IsTheory)
    (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1)
    (hvars : s.vars ∪ t.vars ⊆ φ.term.vars)
    (σ : Subst sig) (hval : ∀ x ∈ s.vars ∪ t.vars, (σ.toFun x).IsValue) :
    (I.evalConstraint
      (P.mkGtConstraint φ srt s t hs_th ht_th hs_ty ht_ty hvars) σ
      (fun x hx ↦ hval x (by simpa only [vars_mkGtConstraint] using hx)) = true) ↔
      P.gtRel srt
        (I.evalSort (σ.apply s)
          (σ.isGroundTheory_apply_of_values hs_th (fun x hx ↦ hval x (Or.inl hx)))
          srt ((Subst.ty_apply σ s).trans hs_ty))
        (I.evalSort (σ.apply t)
          (σ.isGroundTheory_apply_of_values ht_th (fun x hx ↦ hval x (Or.inr hx)))
          srt ((Subst.ty_apply σ t).trans ht_ty)) :=
  evalConstraint_mkBinPredConstraint (I := I) φ srt (P.gtSym srt) (P.gtSym_theory srt)
    (P.gtSym_ty srt) s t hs_th ht_th hs_ty ht_ty hvars σ hval

/-- Characterization of `Entails I .top (P.mkGtConstraint .top ...)` directly via `P.gtRel`. -/
theorem entails_top_mkGtConstraint_iff (srt : sig.TheorySort)
    (s t : Term sig) (hs_th : s.IsTheory) (ht_th : t.IsTheory)
    (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1)
    (hvars : s.vars ∪ t.vars ⊆ (LogicalConstraint.top sig).term.vars)
    (hgts : s.IsGroundTheory) (hgtt : t.IsGroundTheory) :
    Entails I (LogicalConstraint.top sig)
      (P.mkGtConstraint (.top sig) srt s t hs_th ht_th hs_ty ht_ty hvars) ↔
      P.gtRel srt (I.evalSort s hgts srt hs_ty) (I.evalSort t hgtt srt ht_ty) := by
  have hst : ∀ (σ : Subst sig), σ.apply s = s ∧ σ.apply t = t := fun σ ↦
    ⟨(σ.apply_eq_of_eqOn (τ := Subst.id sig) (fun x hx ↦ by
      rw [(Term.isGround_iff s).mp hgts.is_ground] at hx; exact hx.elim)).trans (Subst.apply_id s),
     (σ.apply_eq_of_eqOn (τ := Subst.id sig) (fun x hx ↦ by
      rw [(Term.isGround_iff t).mp hgtt.is_ground] at hx; exact hx.elim)).trans (Subst.apply_id t)⟩
  constructor
  · intro hent
    have hsat := hent.entails (Subst.id sig)
      (fun x hx ↦ by rw [LogicalConstraint.vars_top] at hx; exact hx.elim)
      (I.evalConstraint_top _ _)
    have hev := (evalConstraint_mkBinPredConstraint (I := I) (.top sig) srt (P.gtSym srt)
      (P.gtSym_theory srt) (P.gtSym_ty srt) s t hs_th ht_th hs_ty ht_ty hvars (Subst.id sig)
      (fun x hx ↦ by have := hvars hx; rw [LogicalConstraint.vars_top] at this; exact this.elim)).mp
        hsat
    have ⟨hs_id, ht_id⟩ := hst (Subst.id sig)
    unfold gtRel
    rwa [I.evalSort_congr hs_id srt _ hgts _ hs_ty,
      I.evalSort_congr ht_id srt _ hgtt _ ht_ty] at hev
  · intro hgt
    refine ⟨?_, fun σ hval _ ↦ ?_⟩
    · unfold mkGtConstraint
      rw [term_mkBinPredConstraint, vars_mkBinPredTerm]
      exact hvars
    · have hval' : ∀ x ∈ s.vars ∪ t.vars, (σ.toFun x).IsValue := fun x hx ↦ hval x (hvars hx)
      refine (evalConstraint_mkBinPredConstraint (I := I) (.top sig) srt (P.gtSym srt)
        (P.gtSym_theory srt) (P.gtSym_ty srt) s t hs_th ht_th hs_ty ht_ty hvars σ hval').mpr ?_
      have ⟨hs_id, ht_id⟩ := hst σ
      rw [I.evalSort_congr hs_id srt _ hgts _ hs_ty, I.evalSort_congr ht_id srt _ hgtt _ ht_ty]
      exact hgt

/-- Characterization of `Entails I .top (P.mkGeConstraint .top ...)` directly via `P.geRel`. -/
theorem entails_top_mkGeConstraint_iff (srt : sig.TheorySort)
    (s t : Term sig) (hs_th : s.IsTheory) (ht_th : t.IsTheory)
    (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1)
    (hvars : s.vars ∪ t.vars ⊆ (LogicalConstraint.top sig).term.vars)
    (hgts : s.IsGroundTheory) (hgtt : t.IsGroundTheory) :
    Entails I (LogicalConstraint.top sig)
      (P.mkGeConstraint (.top sig) srt s t hs_th ht_th hs_ty ht_ty hvars) ↔
      P.geRel srt (I.evalSort s hgts srt hs_ty) (I.evalSort t hgtt srt ht_ty) := by
  have hst : ∀ (σ : Subst sig), σ.apply s = s ∧ σ.apply t = t := fun σ ↦
    ⟨(σ.apply_eq_of_eqOn (τ := Subst.id sig) (fun x hx ↦ by
      rw [(Term.isGround_iff s).mp hgts.is_ground] at hx; exact hx.elim)).trans (Subst.apply_id s),
     (σ.apply_eq_of_eqOn (τ := Subst.id sig) (fun x hx ↦ by
      rw [(Term.isGround_iff t).mp hgtt.is_ground] at hx; exact hx.elim)).trans (Subst.apply_id t)⟩
  constructor
  · intro hent
    have hsat := hent.entails (Subst.id sig)
      (fun x hx ↦ by rw [LogicalConstraint.vars_top] at hx; exact hx.elim)
      (I.evalConstraint_top _ _)
    have hev := (evalConstraint_mkBinPredConstraint (I := I) (.top sig) srt (P.geSym srt)
      (P.geSym_theory srt) (P.geSym_ty srt) s t hs_th ht_th hs_ty ht_ty hvars (Subst.id sig)
      (fun x hx ↦ by have := hvars hx; rw [LogicalConstraint.vars_top] at this; exact this.elim)).mp
        hsat
    have ⟨hs_id, ht_id⟩ := hst (Subst.id sig)
    unfold geRel
    rwa [I.evalSort_congr hs_id srt _ hgts _ hs_ty,
      I.evalSort_congr ht_id srt _ hgtt _ ht_ty] at hev
  · intro hge
    refine ⟨?_, fun σ hval _ ↦ ?_⟩
    · unfold mkGeConstraint
      rw [term_mkBinPredConstraint, vars_mkBinPredTerm]
      exact hvars
    · have hval' : ∀ x ∈ s.vars ∪ t.vars, (σ.toFun x).IsValue := fun x hx ↦ hval x (hvars hx)
      refine (evalConstraint_mkBinPredConstraint (I := I) (.top sig) srt (P.geSym srt)
        (P.geSym_theory srt) (P.geSym_ty srt) s t hs_th ht_th hs_ty ht_ty hvars σ hval').mpr ?_
      have ⟨hs_id, ht_id⟩ := hst σ
      rw [I.evalSort_congr hs_id srt _ hgts _ hs_ty, I.evalSort_congr ht_id srt _ hgtt _ ht_ty]
      exact hge

end HorpoParams

/-! ### Lexicographic and Generalized Multiset Extensions -/

/-- Lexicographic extension `≻^l` of a relation pair `(weak, strict)` on finite lists
(Section 3, `main.tex:461-462`). -/
def LexExt {α : Type*} (weak strict : α → α → Prop) (ss ts : List α) : Prop :=
  ∃ (i : ℕ) (hi : i < min ss.length ts.length),
    strict (ss[i]'(lt_of_lt_of_le hi (min_le_left _ _)))
      (ts[i]'(lt_of_lt_of_le hi (min_le_right _ _))) ∧
    ∀ (j : ℕ) (hj : j < i),
      weak (ss[j]'(lt_trans hj (lt_of_lt_of_le hi (min_le_left _ _))))
        (ts[j]'(lt_trans hj (lt_of_lt_of_le hi (min_le_right _ _))))

/-- Generalized multiset extension `≻^m` of a relation pair `(weak, strict)` on finite multisets
(Kop 2012, Definition 2.13; Section 3, `main.tex:463`). -/
def GenMultisetExt {α : Type*} (weak strict : α → α → Prop) (M N : Multiset α) : Prop :=
  ∃ X Y X' Y' : Multiset α,
    M = X + Y ∧ N = X' + Y' ∧ Y ≠ 0 ∧
    Multiset.Rel weak X X' ∧
    ∀ y' ∈ Y', ∃ y ∈ Y, strict y y'

/-! ### Indexed Mutual Inductive Definition of HORPO (`main.tex:404-469`) -/

/-- Index selecting the weak (`≽_φ`), strict (`≻_φ`), or untyped (`▷_φ`) HORPO relation. -/
inductive HorpoKind : Type
  /-- Weak HORPO relation `≽_φ`. -/
  | weak : HorpoKind
  /-- Strict HORPO relation `≻_φ`. -/
  | strict : HorpoKind
  /-- Untyped helper relation `▷_φ`. -/
  | untyped : HorpoKind
  deriving DecidableEq

/-- Simultaneous inductive definition of the HORPO relations `(≽_φ, ≻_φ, ▷_φ)`
(Section 3, `main.tex:404-469`). -/
inductive HorpoRel {sig : Signature.{u}} {I : Interpretation.{u, v} sig} (P : HorpoParams I)
    (φ : LogicalConstraint sig) : HorpoKind → Term sig → Term sig → Prop
  /-- Weak theory comparison `φ ⊨ s ⊒ t`. -/
  | weakTheory {s t : Term sig} (srt : sig.TheorySort)
      (hs_th : s.IsTheory) (ht_th : t.IsTheory)
      (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1)
      (hvars : s.vars ∪ t.vars ⊆ φ.term.vars)
      (hent : Entails I φ (P.mkGeConstraint φ srt s t hs_th ht_th hs_ty ht_ty hvars)) :
      HorpoRel P φ .weak s t
  /-- Inclusion `s ≻_φ t → s ≽_φ t`. -/
  | weakOfStrict {s t : Term sig} : HorpoRel P φ .strict s t → HorpoRel P φ .weak s t
  /-- Calculation joinability `s ↓_∅ t → s ≽_φ t`. -/
  | weakCalcJoin {s t : Term sig} : CalcJoinable I s t → HorpoRel P φ .weak s t
  /-- Application congruence for `≽_φ` when `s₀ s₁` is not a theory term. -/
  | weakApp {s₀ s₁ t₀ t₁ : Term sig} {Bs Bt : Ty sig.BaseSort}
      (hs : s₀.ty = .arr s₁.ty Bs) (ht : t₀.ty = .arr t₁.ty Bt)
      (hnt : ¬ (s₀.app s₁ hs).IsTheory)
      (h0 : HorpoRel P φ .weak s₀ t₀) (h1 : HorpoRel P φ .weak s₁ t₁) :
      HorpoRel P φ .weak (s₀.app s₁ hs) (t₀.app t₁ ht)
  /-- Strict theory comparison `φ ⊨ s ⊐ t`. -/
  | strictTheory {s t : Term sig} (srt : sig.TheorySort)
      (hs_th : s.IsTheory) (ht_th : t.IsTheory)
      (hs_ty : s.ty = .sort srt.1) (ht_ty : t.ty = .sort srt.1)
      (hvars : s.vars ∪ t.vars ⊆ φ.term.vars)
      (hent : Entails I φ (P.mkGtConstraint φ srt s t hs_th ht_th hs_ty ht_ty hvars)) :
      HorpoRel P φ .strict s t
  /-- Type-preserving untyped comparison `s ▷_φ t → s ≻_φ t`. -/
  | strictOfUntyped {s t : Term sig} (hty : s.ty = t.ty) :
      HorpoRel P φ .untyped s t → HorpoRel P φ .strict s t
  /-- Monotonicity under a function symbol head `f s₁ ... sₙ ≻_φ f t₁ ... tₙ`. -/
  | strictFunArgs {s t : Term sig} (f : sig.FunSym)
      (hnt : ¬ s.IsTheory) (hhs : s.spineHead = .inl f) (hht : t.spineHead = .inl f)
      (hlen : s.spineArgs.length = t.spineArgs.length)
      (hweak : ∀ j : Fin s.spineArgs.length,
        HorpoRel P φ .weak s.spineArgs[j.1] (t.spineArgs[j.1]'(hlen ▸ j.2)))
      (i : Fin s.spineArgs.length)
      (hstrict : HorpoRel P φ .strict s.spineArgs[i.1] (t.spineArgs[i.1]'(hlen ▸ i.2))) :
      HorpoRel P φ .strict s t
  /-- Monotonicity under a variable head `x s₁ ... sₙ ≻_φ x t₁ ... tₙ`. -/
  | strictVarArgs {s t : Term sig} (x : sig.Var)
      (hnt : ¬ s.IsTheory) (hhs : s.spineHead = .inr x) (hht : t.spineHead = .inr x)
      (hlen : s.spineArgs.length = t.spineArgs.length)
      (hweak : ∀ j : Fin s.spineArgs.length,
        HorpoRel P φ .weak s.spineArgs[j.1] (t.spineArgs[j.1]'(hlen ▸ j.2)))
      (i : Fin s.spineArgs.length)
      (hstrict : HorpoRel P φ .strict s.spineArgs[i.1] (t.spineArgs[i.1]'(hlen ▸ i.2))) :
      HorpoRel P φ .strict s t
  /-- Subterm rule: `sᵢ ≽_φ t` for some spine argument `sᵢ`. -/
  | untypedArg {s t : Term sig} (f : sig.FunSym)
      (hnt : ¬ s.IsTheory) (hhs : s.spineHead = .inl f)
      (i : Fin s.spineArgs.length) (h : HorpoRel P φ .weak s.spineArgs[i.1] t) :
      HorpoRel P φ .untyped s t
  /-- Application decomposition `s ▷_φ t₀ t₁` from `s ▷_φ t₀` and `s ▷_φ t₁`. -/
  | untypedApp {s t₀ t₁ : Term sig} {B : Ty sig.BaseSort} (f : sig.FunSym)
      (hnt : ¬ s.IsTheory) (hhs : s.spineHead = .inl f) (ht : t₀.ty = .arr t₁.ty B)
      (h0 : HorpoRel P φ .untyped s t₀) (h1 : HorpoRel P φ .untyped s t₁) :
      HorpoRel P φ .untyped s (t₀.app t₁ ht)
  /-- Precedence rule: `f ▶ g` and `s ▷_φ tⱼ` for all arguments `tⱼ` of `g`. -/
  | untypedPrec {s t : Term sig} (f g : sig.FunSym)
      (hnt : ¬ s.IsTheory) (hhs : s.spineHead = .inl f) (hht : t.spineHead = .inl g)
      (hfg : P.prec f g)
      (hargs : ∀ j : Fin t.spineArgs.length, HorpoRel P φ .untyped s t.spineArgs[j.1]) :
      HorpoRel P φ .untyped s t
  /-- Lexicographic status rule: `stat(f) = l`, `s₁...sₘ ≻^l_φ t₁...tₙ`, and `∀ j, s ▷_φ tⱼ`. -/
  | untypedLex {s t : Term sig} (f : sig.FunSym)
      (hnt : ¬ s.IsTheory) (hhs : s.spineHead = .inl f) (hht : t.spineHead = .inl f)
      (hstat : P.stat f = .lex)
      (i : ℕ) (hi : i < min s.spineArgs.length t.spineArgs.length)
      (hstrict : HorpoRel P φ .strict (s.spineArgs[i]'(lt_of_lt_of_le hi (min_le_left _ _)))
        (t.spineArgs[i]'(lt_of_lt_of_le hi (min_le_right _ _))))
      (hweak : ∀ j : Fin i,
        HorpoRel P φ .weak (s.spineArgs[j.1]'(lt_trans j.2 (lt_of_lt_of_le hi (min_le_left _ _))))
          (t.spineArgs[j.1]'(lt_trans j.2 (lt_of_lt_of_le hi (min_le_right _ _)))))
      (hargs : ∀ j : Fin t.spineArgs.length, HorpoRel P φ .untyped s t.spineArgs[j.1]) :
      HorpoRel P φ .untyped s t
  /-- Multiset status rule: `stat(f) = m_k`, `k ≤ n`, generalized multiset decrease on the first
  `k` arguments, and `∀ j, s ▷_φ tⱼ`. -/
  | untypedMul {s t : Term sig} (f : sig.FunSym) (k : ℕ) (hk : 2 ≤ k)
      (hnt : ¬ s.IsTheory) (hhs : s.spineHead = .inl f) (hht : t.spineHead = .inl f)
      (hstat : P.stat f = .mul k hk) (hkn : k ≤ t.spineArgs.length)
      (xs ys xs' ys' : List (Term sig))
      (hperm_s : (s.spineArgs.take k).Perm (xs ++ ys))
      (hperm_t : (t.spineArgs.take k).Perm (xs' ++ ys'))
      (hys : ys ≠ [])
      (hlen : xs.length = xs'.length)
      (hweak : ∀ j : Fin xs.length, HorpoRel P φ .weak xs[j.1] (xs'[j.1]'(hlen ▸ j.2)))
      (pick : Fin ys'.length → Fin ys.length)
      (hstrict : ∀ j : Fin ys'.length, HorpoRel P φ .strict ys[(pick j).1] ys'[j.1])
      (hargs : ∀ j : Fin t.spineArgs.length, HorpoRel P φ .untyped s t.spineArgs[j.1]) :
      HorpoRel P φ .untyped s t
  /-- Base rule (values): `t` is a value. -/
  | untypedVal {s t : Term sig} (f : sig.FunSym)
      (hnt : ¬ s.IsTheory) (hhs : s.spineHead = .inl f) (hv : t.IsValue) :
      HorpoRel P φ .untyped s t
  /-- Base rule (constraint variables): `t` is a variable occurring in `Var(φ)`. -/
  | untypedVar {s : Term sig} (f : sig.FunSym) (x : sig.Var)
      (hnt : ¬ s.IsTheory) (hhs : s.spineHead = .inl f) (hx : x ∈ φ.term.vars) :
      HorpoRel P φ .untyped s (Term.var sig x)

/-- Weak HORPO relation `≽_φ`. -/
abbrev HorpoWeak {sig : Signature.{u}} {I : Interpretation.{u, v} sig} (P : HorpoParams I)
    (φ : LogicalConstraint sig) : Term sig → Term sig → Prop :=
  HorpoRel P φ .weak

/-- Strict HORPO relation `≻_φ`. -/
abbrev HorpoStrict {sig : Signature.{u}} {I : Interpretation.{u, v} sig} (P : HorpoParams I)
    (φ : LogicalConstraint sig) : Term sig → Term sig → Prop :=
  HorpoRel P φ .strict

/-- Untyped HORPO helper relation `▷_φ`. -/
abbrev HorpoUntyped {sig : Signature.{u}} {I : Interpretation.{u, v} sig} (P : HorpoParams I)
    (φ : LogicalConstraint sig) : Term sig → Term sig → Prop :=
  HorpoRel P φ .untyped

/-! ### Basic Structural Properties and Equivalence Lemmas -/

/-- If two terms have the same spine head and the same number of spine arguments, then they have
the same type. -/
theorem Term.ty_eq_of_spineHead_eq_of_length_eq {sig : Signature.{u}} {s t : Term sig}
    (hh : s.spineHead = t.spineHead) (hlen : s.spineArgs.length = t.spineArgs.length) :
    s.ty = t.ty := by
  have hfold : s.spineArgs.foldr (fun a acc ↦ Ty.arr a.ty acc) s.ty =
      t.spineArgs.foldr (fun a acc ↦ Ty.arr a.ty acc) t.ty := by
    rw [← Term.headTy_eq_foldr_arr, ← Term.headTy_eq_foldr_arr, hh]
  revert hlen hfold
  generalize s.spineArgs = as
  generalize t.spineArgs = bs
  intro hlen hfold
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact hfold
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons a as ih =>
    cases bs with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons b bs =>
      simp only [List.foldr_cons] at hfold
      injection hfold with _ hrest
      exact ih (bs := bs) (by simp only [List.length_cons] at hlen; omega) hrest

/-- Both `HorpoWeak P φ` and `HorpoStrict P φ` are type-preserving. -/
theorem horpoRel_ty_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {φ : LogicalConstraint sig} {k : HorpoKind} {s t : Term sig}
    (h : HorpoRel P φ k s t) : k ≠ .untyped → s.ty = t.ty := by
  induction h with
  | weakTheory _ _ _ hs ht _ _ => intro _; exact hs.trans ht.symm
  | weakOfStrict _ ih => intro _; exact ih (by decide)
  | weakCalcJoin hj => intro _; exact calcJoinable_ty_eq hj
  | weakApp hs ht _ _ _ ih0 _ =>
    intro _
    have h0_ty := ih0 (by decide)
    rw [hs, ht] at h0_ty
    injection h0_ty with _ hB
    simp only [Term.ty_app, hB]
  | strictTheory _ _ _ hs ht _ _ => intro _; exact hs.trans ht.symm
  | strictOfUntyped hty _ _ => intro _; exact hty
  | strictFunArgs _ _ hhs hht hlen _ _ _ _ _ =>
    intro _
    exact Term.ty_eq_of_spineHead_eq_of_length_eq (hhs.trans hht.symm) hlen
  | strictVarArgs _ _ hhs hht hlen _ _ _ _ _ =>
    intro _
    exact Term.ty_eq_of_spineHead_eq_of_length_eq (hhs.trans hht.symm) hlen
  | untypedArg _ _ _ _ _ _ => intro hne; exact (hne rfl).elim
  | untypedApp _ _ _ _ _ _ _ _ => intro hne; exact (hne rfl).elim
  | untypedPrec _ _ _ _ _ _ _ _ => intro hne; exact (hne rfl).elim
  | untypedLex _ _ _ _ _ _ _ _ _ _ _ _ _ => intro hne; exact (hne rfl).elim
  | untypedMul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => intro hne; exact (hne rfl).elim
  | untypedVal _ _ _ _ => intro hne; exact (hne rfl).elim
  | untypedVar _ _ _ _ _ => intro hne; exact (hne rfl).elim

/-- `HorpoWeak P φ` is type-preserving. -/
theorem horpoWeak_ty_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {φ : LogicalConstraint sig} {s t : Term sig}
    (h : HorpoWeak P φ s t) : s.ty = t.ty :=
  horpoRel_ty_eq h (by decide)

/-- `HorpoStrict P φ` is type-preserving. -/
theorem horpoStrict_ty_eq {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {φ : LogicalConstraint sig} {s t : Term sig}
    (h : HorpoStrict P φ s t) : s.ty = t.ty :=
  horpoRel_ty_eq h (by decide)

/-- `HorpoWeak P φ` is reflexive (via `↓_∅`). -/
theorem horpoWeak_refl {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    (P : HorpoParams I) (φ : LogicalConstraint sig) (t : Term sig) :
    HorpoWeak P φ t t :=
  .weakCalcJoin ((calcJoinable_equivalence I).refl t)

/-- Every `s ▷_φ t` has non-theory left-hand side with a function-symbol head. -/
theorem horpoUntyped_lhs_spec {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {φ : LogicalConstraint sig} {s t : Term sig}
    (h : HorpoUntyped P φ s t) : ¬ s.IsTheory ∧ ∃ f, s.spineHead = .inl f := by
  cases h with
  | untypedArg f hnt hhs _ _ => exact ⟨hnt, f, hhs⟩
  | untypedApp f hnt hhs _ _ _ => exact ⟨hnt, f, hhs⟩
  | untypedPrec f _ hnt hhs _ _ _ => exact ⟨hnt, f, hhs⟩
  | untypedLex f hnt hhs _ _ _ _ _ _ _ => exact ⟨hnt, f, hhs⟩
  | untypedMul f _ _ hnt hhs _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨hnt, f, hhs⟩
  | untypedVal f hnt hhs _ => exact ⟨hnt, f, hhs⟩
  | untypedVar f _ hnt hhs _ => exact ⟨hnt, f, hhs⟩

private theorem multiset_rel_exists_forall₂ {α : Type*} {r : α → α → Prop}
    {X X' : Multiset α} (hrel : Multiset.Rel r X X') :
    ∃ (xs xs' : List α), (xs : Multiset α) = X ∧ (xs' : Multiset α) = X' ∧
      List.Forall₂ r xs xs' := by
  induction hrel with
  | zero => exact ⟨[], [], rfl, rfl, .nil⟩
  | cons hab _ ih =>
    rcases ih with ⟨xs, xs', rfl, rfl, hf⟩
    exact ⟨_ :: xs, _ :: xs', rfl, rfl, .cons hab hf⟩

private theorem multiset_rel_of_forall₂ {α : Type*} {r : α → α → Prop}
    {xs xs' : List α} (hfor : List.Forall₂ r xs xs') :
    Multiset.Rel r (xs : Multiset α) (xs' : Multiset α) := by
  induction hfor with
  | nil => exact .zero
  | cons hab _ ih => exact .cons hab ih

/-- Equivalence between `List`-witnessed multiset decrease (as in `HorpoRel.untypedMul`) and
`GenMultisetExt` on multisets. -/
theorem genMultisetExt_iff_list_witness {α : Type*} {weak strict : α → α → Prop}
    (ls lt : List α) :
    GenMultisetExt weak strict (ls : Multiset α) (lt : Multiset α) ↔
      ∃ (xs ys xs' ys' : List α),
        ls.Perm (xs ++ ys) ∧ lt.Perm (xs' ++ ys') ∧ ys ≠ [] ∧
        ∃ (hlen : xs.length = xs'.length),
          (∀ j : Fin xs.length, weak xs[j.1] (xs'[j.1]'(hlen ▸ j.2))) ∧
          ∃ (pick : Fin ys'.length → Fin ys.length),
            ∀ j : Fin ys'.length, strict ys[(pick j).1] ys'[j.1] := by
  constructor
  · rintro ⟨X, Y, X', Y', hM, hN, hYne, hrel, hdom⟩
    obtain ⟨xs, xs', rfl, rfl, hfor⟩ := multiset_rel_exists_forall₂ hrel
    obtain ⟨ys, rfl⟩ := Quotient.exists_rep Y
    obtain ⟨ys', rfl⟩ := Quotient.exists_rep Y'
    have hperm_s : ls.Perm (xs ++ ys) :=
      Multiset.coe_eq_coe.mp (hM.trans (Multiset.coe_add xs ys).symm)
    have hperm_t : lt.Perm (xs' ++ ys') :=
      Multiset.coe_eq_coe.mp (hN.trans (Multiset.coe_add xs' ys').symm)
    have hys : ys ≠ [] := by
      intro hnil
      subst hnil
      exact hYne rfl
    have hlen : xs.length = xs'.length := hfor.length_eq
    have hweak : ∀ j : Fin xs.length, weak xs[j.1] (xs'[j.1]'(hlen ▸ j.2)) := fun j ↦
      (List.forall₂_iff_get.mp hfor).2 j.1 j.2 (hlen ▸ j.2)
    have hpick_ex : ∀ j : Fin ys'.length, ∃ k : Fin ys.length, strict ys[k.1] ys'[j.1] := by
      intro j
      obtain ⟨y, hy_mem, hsy⟩ := hdom ys'[j.1] (Multiset.mem_coe.mpr (List.getElem_mem j.2))
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (Multiset.mem_coe.mp hy_mem)
      exact ⟨⟨k, hk⟩, hsy⟩
    refine ⟨xs, ys, xs', ys', hperm_s, hperm_t, hys, hlen, hweak,
      fun j ↦ Classical.choose (hpick_ex j), fun j ↦ Classical.choose_spec (hpick_ex j)⟩
  · rintro ⟨xs, ys, xs', ys', hperm_s, hperm_t, hys, hlen, hweak, pick, hstrict⟩
    refine ⟨↑xs, ↑ys, ↑xs', ↑ys', ?_, ?_, ?_, ?_, ?_⟩
    · exact (Multiset.coe_eq_coe.mpr hperm_s).trans (Multiset.coe_add xs ys)
    · exact (Multiset.coe_eq_coe.mpr hperm_t).trans (Multiset.coe_add xs' ys')
    · intro h0
      cases ys with
      | nil => exact hys rfl
      | cons a l =>
        have hmem : a ∈ (0 : Multiset α) := h0 ▸ Multiset.mem_coe.mpr (List.mem_cons_self ..)
        exact Multiset.notMem_zero a hmem
    · exact multiset_rel_of_forall₂ (List.forall₂_iff_get.mpr ⟨hlen, fun i hi _ ↦ hweak ⟨i, hi⟩⟩)
    · intro y' hy'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Multiset.mem_coe.mp hy')
      exact ⟨ys[(pick ⟨j, hj⟩).1], Multiset.mem_coe.mpr (List.getElem_mem _), hstrict ⟨j, hj⟩⟩

/-- Admissible `GenMultisetExt`-based constructor for `HorpoRel.untypedMul`
(`main.tex:451-455`). -/
theorem horpoUntyped_mul_of_genMultisetExt {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {φ : LogicalConstraint sig} {s t : Term sig} (f : sig.FunSym)
    (k : ℕ) (hk : 2 ≤ k) (hnt : ¬ s.IsTheory) (hhs : s.spineHead = .inl f)
    (hht : t.spineHead = .inl f) (hstat : P.stat f = .mul k hk) (hkn : k ≤ t.spineArgs.length)
    (hmul : GenMultisetExt (HorpoWeak P φ) (HorpoStrict P φ)
      (↑(s.spineArgs.take k)) (↑(t.spineArgs.take k)))
    (hargs : ∀ j : Fin t.spineArgs.length, HorpoUntyped P φ s t.spineArgs[j.1]) :
    HorpoUntyped P φ s t := by
  obtain ⟨xs, ys, xs', ys', hps, hpt, hys, hlen, hweak, pick, hstrict⟩ :=
    (genMultisetExt_iff_list_witness _ _).mp hmul
  exact .untypedMul f k hk hnt hhs hht hstat hkn xs ys xs' ys' hps hpt hys hlen hweak pick
    hstrict hargs

/-- Admissible `LexExt`-based constructor for `HorpoRel.untypedLex` (`main.tex:447-450`). -/
theorem horpoUntyped_lex_of_lexExt {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {φ : LogicalConstraint sig} {s t : Term sig} (f : sig.FunSym)
    (hnt : ¬ s.IsTheory) (hhs : s.spineHead = .inl f) (hht : t.spineHead = .inl f)
    (hstat : P.stat f = .lex)
    (hlex : LexExt (HorpoWeak P φ) (HorpoStrict P φ) s.spineArgs t.spineArgs)
    (hargs : ∀ j : Fin t.spineArgs.length, HorpoUntyped P φ s t.spineArgs[j.1]) :
    HorpoUntyped P φ s t := by
  rcases hlex with ⟨i, hi, hstrict, hweak⟩
  exact .untypedLex f hnt hhs hht hstat i hi hstrict (fun j ↦ hweak j.1 j.2) hargs

/-- Adding an extra argument on the left preserves `HorpoUntyped P φ`:
if `s ▷_φ t`, then `(s u) ▷_φ t`. -/
theorem horpoUntyped_app_left {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {φ : LogicalConstraint sig} {s u t : Term sig} {B : Ty sig.BaseSort}
    (hsu : s.ty = .arr u.ty B) (h : HorpoUntyped P φ s t) :
    HorpoUntyped P φ (s.app u hsu) t := by
  have hnt_app : ∀ {w : Term sig} {Bw : Ty sig.BaseSort} (hw : w.ty = .arr u.ty Bw),
      ¬ w.IsTheory → ¬ (w.app u hw).IsTheory :=
    fun {w _} hw hnt hth ↦ hnt ((Term.isTheory_app_iff w u hw).mp hth).1
  change HorpoRel P φ .untyped s t at h
  generalize hk : HorpoKind.untyped = kind at h
  induction h generalizing B with
  | weakTheory _ _ _ _ _ _ _ => cases hk
  | weakOfStrict _ _ => cases hk
  | weakCalcJoin _ => cases hk
  | weakApp _ _ _ _ _ _ _ => cases hk
  | strictTheory _ _ _ _ _ _ _ => cases hk
  | strictOfUntyped _ _ _ => cases hk
  | strictFunArgs _ _ _ _ _ _ _ _ _ _ => cases hk
  | strictVarArgs _ _ _ _ _ _ _ _ _ _ => cases hk
  | @untypedArg s t f hnt hhs i hwi _ =>
    refine .untypedArg f (hnt_app hsu hnt) (by rw [Term.spineHead_app, hhs])
      ⟨i.1, by rw [Term.spineArgs_app, List.length_append, List.length_singleton]; omega⟩ ?_
    simpa only [Term.spineArgs_app, List.getElem_append_left i.2] using hwi
  | @untypedApp s t₀ t₁ Bt f hnt hhs ht _ _ ih0 ih1 =>
    exact .untypedApp f (hnt_app hsu hnt) (by rw [Term.spineHead_app, hhs]) ht
      (ih0 hsu rfl) (ih1 hsu rfl)
  | @untypedPrec s t f g hnt hhs hht hfg _ ih =>
    exact .untypedPrec f g (hnt_app hsu hnt) (by rw [Term.spineHead_app, hhs]) hht hfg
      (fun j ↦ ih j hsu rfl)
  | @untypedLex s t f hnt hhs hht hstat i hi hstrict hweak _ _ _ ih =>
    have hi' : i < min (s.app u hsu).spineArgs.length t.spineArgs.length := by
      rw [Term.spineArgs_app, List.length_append, List.length_singleton]; omega
    have his : i < s.spineArgs.length := lt_of_lt_of_le hi (min_le_left _ _)
    refine .untypedLex f (hnt_app hsu hnt) (by rw [Term.spineHead_app, hhs]) hht hstat i hi'
      ?_ ?_ (fun j ↦ ih j hsu rfl)
    · simpa only [Term.spineArgs_app, List.getElem_append_left his] using hstrict
    · intro j
      simpa only [Term.spineArgs_app, List.getElem_append_left (lt_trans j.2 his)] using hweak j
  | @untypedMul s t f k hk' hnt hhs hht hstat hkn xs ys xs' ys' hps hpt hys hlen hweak pick
      hstrict _ _ _ ih =>
    by_cases hmk : k ≤ s.spineArgs.length
    · have htake : (s.app u hsu).spineArgs.take k = s.spineArgs.take k := by
        rw [Term.spineArgs_app, List.take_append_of_le_length hmk]
      exact .untypedMul f k hk' (hnt_app hsu hnt) (by rw [Term.spineHead_app, hhs]) hht hstat hkn
        xs ys xs' ys' (htake ▸ hps) hpt hys hlen hweak pick hstrict (fun j ↦ ih j hsu rfl)
    · have htake : (s.app u hsu).spineArgs.take k = s.spineArgs.take k ++ [u] := by
        rw [Term.spineArgs_app, List.take_append]
        have hsub : k - s.spineArgs.length = (k - s.spineArgs.length - 1) + 1 := by omega
        rw [hsub, List.take_succ_cons, List.take_nil]
      have hps' : ((s.app u hsu).spineArgs.take k).Perm (xs ++ (ys ++ [u])) := by
        rw [htake, ← List.append_assoc]
        exact hps.append_right [u]
      have hys' : ys ++ [u] ≠ [] := by
        simp only [ne_eq, List.append_eq_nil_iff, List.cons_ne_self, and_false, not_false_eq_true]
      refine .untypedMul f k hk' (hnt_app hsu hnt) (by rw [Term.spineHead_app, hhs]) hht hstat hkn
        xs (ys ++ [u]) xs' ys' hps' hpt hys' hlen hweak
        (fun j ↦ ⟨(pick j).1, by rw [List.length_append, List.length_singleton]; omega⟩)
        (fun j ↦ ?_) (fun j ↦ ih j hsu rfl)
      simpa only [List.getElem_append_left (pick j).2] using hstrict j
  | @untypedVal s t f hnt hhs hv =>
    exact .untypedVal f (hnt_app hsu hnt) (by rw [Term.spineHead_app, hhs]) hv
  | @untypedVar s f x hnt hhs hx =>
    exact .untypedVar f x (hnt_app hsu hnt) (by rw [Term.spineHead_app, hhs]) hx

/-! ### Property 2: Rule-Monotonicity (`main.tex:486`) -/

/-- `HorpoStrict P φ` is rule-monotonic for every logical constraint `φ` (`main.tex:486`). -/
theorem horpoStrict_ruleMonotonic {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    (P : HorpoParams I) (φ : LogicalConstraint sig) :
    IsRuleMonotonic (HorpoStrict P φ) where
  app_left {t₀ t₀' t₁ B} h₀ h₀' hnt hst := by
    have hnt_app : ¬ (t₀.app t₁ h₀).IsTheory := fun hth ↦
      hnt ((Term.isTheory_app_iff t₀ t₁ h₀).mp hth).1
    cases hst with
    | strictTheory _ hs_th _ _ _ _ _ => exact (hnt hs_th).elim
    | strictOfUntyped _ hu =>
      obtain ⟨_, f, hhs⟩ := horpoUntyped_lhs_spec hu
      refine .strictOfUntyped (by simp only [Term.ty_app]) ?_
      refine .untypedApp f hnt_app (by rw [Term.spineHead_app, hhs]) h₀'
        (horpoUntyped_app_left h₀ hu) ?_
      refine .untypedArg f hnt_app (by rw [Term.spineHead_app, hhs])
        ⟨t₀.spineArgs.length, by
          rw [Term.spineArgs_app, List.length_append, List.length_singleton]; omega⟩ ?_
      simp only [Term.spineArgs_app, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_singleton]
      exact horpoWeak_refl P φ t₁
    | strictFunArgs f _ hhs hht hlen hweak i hstrict =>
      have hi' : i.1 < t₀'.spineArgs.length := hlen ▸ i.2
      refine .strictFunArgs f hnt_app (by rw [Term.spineHead_app, hhs])
        (by rw [Term.spineHead_app, hht])
        (by simp only [Term.spineArgs_app, List.length_append, List.length_singleton, hlen]) ?_
        ⟨i.1, by rw [Term.spineArgs_app, List.length_append, List.length_singleton]; omega⟩ ?_
      · intro j
        have hj : j.1 < t₀.spineArgs.length + 1 := by
          simpa only [Term.spineArgs_app, List.length_append, List.length_singleton] using j.2
        by_cases hlt : j.1 < t₀.spineArgs.length
        · have hlt' : j.1 < t₀'.spineArgs.length := hlen ▸ hlt
          simp only [Term.spineArgs_app, List.getElem_append_left hlt,
            List.getElem_append_left hlt']
          exact hweak ⟨j.1, hlt⟩
        · have hjeq : j.1 = t₀.spineArgs.length := by omega
          simp only [Term.spineArgs_app]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hz1 : j.1 - t₀.spineArgs.length = 0 := by omega
          have hz2 : j.1 - t₀'.spineArgs.length = 0 := by omega
          simp only [hz1, hz2, List.getElem_singleton]
          exact horpoWeak_refl P φ t₁
      · simp only [Term.spineArgs_app, List.getElem_append_left i.2, List.getElem_append_left hi']
        exact hstrict
    | strictVarArgs x _ hhs hht hlen hweak i hstrict =>
      have hi' : i.1 < t₀'.spineArgs.length := hlen ▸ i.2
      refine .strictVarArgs x hnt_app (by rw [Term.spineHead_app, hhs])
        (by rw [Term.spineHead_app, hht])
        (by simp only [Term.spineArgs_app, List.length_append, List.length_singleton, hlen]) ?_
        ⟨i.1, by rw [Term.spineArgs_app, List.length_append, List.length_singleton]; omega⟩ ?_
      · intro j
        have hj : j.1 < t₀.spineArgs.length + 1 := by
          simpa only [Term.spineArgs_app, List.length_append, List.length_singleton] using j.2
        by_cases hlt : j.1 < t₀.spineArgs.length
        · have hlt' : j.1 < t₀'.spineArgs.length := hlen ▸ hlt
          simp only [Term.spineArgs_app, List.getElem_append_left hlt,
            List.getElem_append_left hlt']
          exact hweak ⟨j.1, hlt⟩
        · have hjeq : j.1 = t₀.spineArgs.length := by omega
          simp only [Term.spineArgs_app]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hz1 : j.1 - t₀.spineArgs.length = 0 := by omega
          have hz2 : j.1 - t₀'.spineArgs.length = 0 := by omega
          simp only [hz1, hz2, List.getElem_singleton]
          exact horpoWeak_refl P φ t₁
      · simp only [Term.spineArgs_app, List.getElem_append_left i.2, List.getElem_append_left hi']
        exact hstrict
  app_right {t₀ t₁ t₁' B} h₁ h₁' hnt hst := by
    have hnt_app : ¬ (t₀.app t₁ h₁).IsTheory := fun hth ↦
      hnt ((Term.isTheory_app_iff t₀ t₁ h₁).mp hth).2
    have hlen : (t₀.app t₁ h₁).spineArgs.length = (t₀.app t₁' h₁').spineArgs.length := by
      simp only [Term.spineArgs_app, List.length_append, List.length_singleton]
    have hweak : ∀ j : Fin (t₀.app t₁ h₁).spineArgs.length,
        HorpoWeak P φ (t₀.app t₁ h₁).spineArgs[j.1]
          ((t₀.app t₁' h₁').spineArgs[j.1]'(hlen ▸ j.2)) := by
      intro j
      have hj : j.1 < t₀.spineArgs.length + 1 := by
        simpa only [Term.spineArgs_app, List.length_append, List.length_singleton] using j.2
      by_cases hlt : j.1 < t₀.spineArgs.length
      · simp only [Term.spineArgs_app, List.getElem_append_left hlt]
        exact horpoWeak_refl P φ _
      · have hjeq : j.1 = t₀.spineArgs.length := by omega
        simp only [Term.spineArgs_app]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hz : j.1 - t₀.spineArgs.length = 0 := by omega
        simp only [hz, List.getElem_singleton]
        exact .weakOfStrict hst
    have hi_idx : t₀.spineArgs.length < (t₀.app t₁ h₁).spineArgs.length := by
      simp only [Term.spineArgs_app, List.length_append, List.length_singleton]; omega
    have hstrict : HorpoStrict P φ (t₀.app t₁ h₁).spineArgs[t₀.spineArgs.length]
        ((t₀.app t₁' h₁').spineArgs[t₀.spineArgs.length]'(hlen ▸ hi_idx)) := by
      simp only [Term.spineArgs_app]
      rw [List.getElem_append_right (le_refl _), List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
      exact hst
    cases hhd : t₀.spineHead with
    | inl f =>
      exact .strictFunArgs f hnt_app (by rw [Term.spineHead_app, hhd])
        (by rw [Term.spineHead_app, hhd]) hlen hweak ⟨t₀.spineArgs.length, hi_idx⟩ hstrict
    | inr x =>
      exact .strictVarArgs x hnt_app (by rw [Term.spineHead_app, hhd])
        (by rw [Term.spineHead_app, hhd]) hlen hweak ⟨t₀.spineArgs.length, hi_idx⟩ hstrict

/-- In particular, `≻_⊤` is rule-monotonic (`main.tex:486`). -/
theorem horpoStrict_top_ruleMonotonic {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    (P : HorpoParams I) : IsRuleMonotonic (HorpoStrict P (.top sig)) :=
  horpoStrict_ruleMonotonic P (.top sig)

/-! ### Property 1: Stability / Rule Orientation (`main.tex:484-485`) -/

/-- Applying a substitution satisfying `φ` maps `HorpoRel P φ` into `HorpoRel P .top`. -/
theorem horpoRel_subst_to_top {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {φ : LogicalConstraint sig} {σ : Subst sig}
    (hval : ∀ x ∈ φ.term.vars, (σ.toFun x).IsValue) (hsat : I.evalConstraint φ σ hval = true)
    {k : HorpoKind} {s t : Term sig} (h : HorpoRel P φ k s t) :
    HorpoRel P (.top sig) k (σ.apply s) (σ.apply t) := by
  induction h with
  | @weakTheory s t srt hs_th ht_th hs_ty ht_ty hvars hent =>
    have hval_st : ∀ x ∈ s.vars ∪ t.vars, (σ.toFun x).IsValue := fun x hx ↦ hval x (hvars hx)
    have hgts : (σ.apply s).IsGroundTheory :=
      σ.isGroundTheory_apply_of_values hs_th (fun x hx ↦ hval_st x (Or.inl hx))
    have hgtt : (σ.apply t).IsGroundTheory :=
      σ.isGroundTheory_apply_of_values ht_th (fun x hx ↦ hval_st x (Or.inr hx))
    have hvars' : (σ.apply s).vars ∪ (σ.apply t).vars ⊆ (LogicalConstraint.top sig).term.vars := by
      rw [(Term.isGround_iff _).mp hgts.is_ground, (Term.isGround_iff _).mp hgtt.is_ground,
        Set.union_self]
      exact Set.empty_subset _
    have hge_eval := hent.entails σ hval hsat
    have hge : P.geRel srt
        (I.evalSort (σ.apply s) hgts srt ((Subst.ty_apply σ s).trans hs_ty))
        (I.evalSort (σ.apply t) hgtt srt ((Subst.ty_apply σ t).trans ht_ty)) :=
      (HorpoParams.evalConstraint_mkBinPredConstraint (I := I) φ srt (P.geSym srt)
        (P.geSym_theory srt) (P.geSym_ty srt) s t hs_th ht_th hs_ty ht_ty hvars σ hval_st).mp
          hge_eval
    exact .weakTheory srt hgts.is_theory hgtt.is_theory
      ((Subst.ty_apply σ s).trans hs_ty) ((Subst.ty_apply σ t).trans ht_ty) hvars'
      ((P.entails_top_mkGeConstraint_iff srt _ _ _ _ _ _ hvars' hgts hgtt).mpr hge)
  | weakOfStrict _ ih => exact .weakOfStrict ih
  | weakCalcJoin hj => exact .weakCalcJoin (calcJoinable_subst σ hj)
  | @weakApp s₀ s₁ t₀ t₁ Bs Bt hs ht hnt _ _ ih0 ih1 =>
    rw [Subst.apply_app, Subst.apply_app]
    refine .weakApp (by simpa only [Subst.ty_apply] using hs)
      (by simpa only [Subst.ty_apply] using ht) ?_ ih0 ih1
    rw [← Subst.apply_app σ s₀ s₁ hs]
    exact σ.not_isTheory_apply hnt
  | @strictTheory s t srt hs_th ht_th hs_ty ht_ty hvars hent =>
    have hval_st : ∀ x ∈ s.vars ∪ t.vars, (σ.toFun x).IsValue := fun x hx ↦ hval x (hvars hx)
    have hgts : (σ.apply s).IsGroundTheory :=
      σ.isGroundTheory_apply_of_values hs_th (fun x hx ↦ hval_st x (Or.inl hx))
    have hgtt : (σ.apply t).IsGroundTheory :=
      σ.isGroundTheory_apply_of_values ht_th (fun x hx ↦ hval_st x (Or.inr hx))
    have hvars' : (σ.apply s).vars ∪ (σ.apply t).vars ⊆ (LogicalConstraint.top sig).term.vars := by
      rw [(Term.isGround_iff _).mp hgts.is_ground, (Term.isGround_iff _).mp hgtt.is_ground,
        Set.union_self]
      exact Set.empty_subset _
    have hgt_eval := hent.entails σ hval hsat
    have hgt : P.gtRel srt
        (I.evalSort (σ.apply s) hgts srt ((Subst.ty_apply σ s).trans hs_ty))
        (I.evalSort (σ.apply t) hgtt srt ((Subst.ty_apply σ t).trans ht_ty)) :=
      (HorpoParams.evalConstraint_mkBinPredConstraint (I := I) φ srt (P.gtSym srt)
        (P.gtSym_theory srt) (P.gtSym_ty srt) s t hs_th ht_th hs_ty ht_ty hvars σ hval_st).mp
          hgt_eval
    exact .strictTheory srt hgts.is_theory hgtt.is_theory
      ((Subst.ty_apply σ s).trans hs_ty) ((Subst.ty_apply σ t).trans ht_ty) hvars'
      ((P.entails_top_mkGtConstraint_iff srt _ _ _ _ _ _ hvars' hgts hgtt).mpr hgt)
  | strictOfUntyped hty _ ih =>
    exact .strictOfUntyped (by simpa only [Subst.ty_apply] using hty) ih
  | @strictFunArgs s t f hnt hhs hht hlen _ i _ ihw ihs =>
    have hsp_s := σ.spineArgs_apply_of_funSym hhs
    have hsp_t := σ.spineArgs_apply_of_funSym hht
    have hlen' : (σ.apply s).spineArgs.length = (σ.apply t).spineArgs.length := by
      rw [hsp_s, hsp_t, List.length_map, List.length_map, hlen]
    refine .strictFunArgs f (σ.not_isTheory_apply hnt)
      (σ.spineHead_apply_of_funSym hhs) (σ.spineHead_apply_of_funSym hht) hlen' ?_
      ⟨i.1, by rw [hsp_s, List.length_map]; exact i.2⟩ ?_
    · intro j
      have hj : j.1 < s.spineArgs.length := by simpa only [hsp_s, List.length_map] using j.2
      simp only [hsp_s, hsp_t, List.getElem_map]
      exact ihw ⟨j.1, hj⟩
    · simp only [hsp_s, hsp_t, List.getElem_map]
      exact ihs
  | @strictVarArgs s t x hnt hhs hht hlen _ i _ ihw ihs =>
    have hsp_s := σ.spineArgs_apply_of_var hhs
    have hsp_t := σ.spineArgs_apply_of_var hht
    have hlen' : (σ.apply s).spineArgs.length = (σ.apply t).spineArgs.length := by
      rw [hsp_s, hsp_t, List.length_append, List.length_append, List.length_map, List.length_map,
        hlen]
    have hweak' : ∀ j : Fin (σ.apply s).spineArgs.length,
        HorpoWeak P (.top sig) (σ.apply s).spineArgs[j.1]
          ((σ.apply t).spineArgs[j.1]'(hlen' ▸ j.2)) := by
      intro j
      have hj : j.1 < (σ.toFun x).spineArgs.length + s.spineArgs.length := by
        simpa only [hsp_s, List.length_append, List.length_map] using j.2
      by_cases hlt : j.1 < (σ.toFun x).spineArgs.length
      · simp only [hsp_s, hsp_t, List.getElem_append_left hlt]
        exact horpoWeak_refl P (.top sig) _
      · have hsub : j.1 - (σ.toFun x).spineArgs.length < s.spineArgs.length := by omega
        simp only [hsp_s, hsp_t, List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_map]
        exact ihw ⟨j.1 - (σ.toFun x).spineArgs.length, hsub⟩
    let idx : Fin (σ.apply s).spineArgs.length :=
      ⟨(σ.toFun x).spineArgs.length + i.1, by
        rw [hsp_s, List.length_append, List.length_map]; omega⟩
    have hstrict' : HorpoStrict P (.top sig) (σ.apply s).spineArgs[idx.1]
        ((σ.apply t).spineArgs[idx.1]'(hlen' ▸ idx.2)) := by
      have hge : (σ.toFun x).spineArgs.length ≤ idx.1 := Nat.le_add_right _ _
      have hsub : idx.1 - (σ.toFun x).spineArgs.length = i.1 := Nat.add_sub_cancel_left _ _
      simp only [hsp_s, hsp_t, List.getElem_append_right hge, List.getElem_map, hsub]
      exact ihs
    cases hhd : (σ.toFun x).spineHead with
    | inl f =>
      exact .strictFunArgs f (σ.not_isTheory_apply hnt)
        ((σ.spineHead_apply_of_var hhs).trans hhd)
        ((σ.spineHead_apply_of_var hht).trans hhd) hlen' hweak' idx hstrict'
    | inr y =>
      exact .strictVarArgs y (σ.not_isTheory_apply hnt)
        ((σ.spineHead_apply_of_var hhs).trans hhd)
        ((σ.spineHead_apply_of_var hht).trans hhd) hlen' hweak' idx hstrict'
  | @untypedArg s t f hnt hhs i _ ih =>
    have hsp_s := σ.spineArgs_apply_of_funSym hhs
    refine .untypedArg f (σ.not_isTheory_apply hnt) (σ.spineHead_apply_of_funSym hhs)
      ⟨i.1, by rw [hsp_s, List.length_map]; exact i.2⟩ ?_
    simp only [hsp_s, List.getElem_map]
    exact ih
  | @untypedApp s t₀ t₁ B f hnt hhs ht _ _ ih0 ih1 =>
    rw [Subst.apply_app]
    exact .untypedApp f (σ.not_isTheory_apply hnt) (σ.spineHead_apply_of_funSym hhs) _ ih0 ih1
  | @untypedPrec s t f g hnt hhs hht hfg _ ih =>
    have hsp_t := σ.spineArgs_apply_of_funSym hht
    refine .untypedPrec f g (σ.not_isTheory_apply hnt) (σ.spineHead_apply_of_funSym hhs)
      (σ.spineHead_apply_of_funSym hht) hfg ?_
    intro j
    have hj : j.1 < t.spineArgs.length := by simpa only [hsp_t, List.length_map] using j.2
    simp only [hsp_t, List.getElem_map]
    exact ih ⟨j.1, hj⟩
  | @untypedLex s t f hnt hhs hht hstat i hi _ _ _ ihs ihw iha =>
    have hsp_s := σ.spineArgs_apply_of_funSym hhs
    have hsp_t := σ.spineArgs_apply_of_funSym hht
    have hi' : i < min (σ.apply s).spineArgs.length (σ.apply t).spineArgs.length := by
      simpa only [hsp_s, hsp_t, List.length_map] using hi
    refine .untypedLex f (σ.not_isTheory_apply hnt) (σ.spineHead_apply_of_funSym hhs)
      (σ.spineHead_apply_of_funSym hht) hstat i hi' ?_ ?_ ?_
    · simp only [hsp_s, hsp_t, List.getElem_map]
      exact ihs
    · intro j
      simp only [hsp_s, hsp_t, List.getElem_map]
      exact ihw j
    · intro j
      have hj : j.1 < t.spineArgs.length := by simpa only [hsp_t, List.length_map] using j.2
      simp only [hsp_t, List.getElem_map]
      exact iha ⟨j.1, hj⟩
  | @untypedMul s t f k hk hnt hhs hht hstat hkn xs ys xs' ys' hps hpt hys hlen _ pick _ _
      ihw ihs iha =>
    have hsp_s := σ.spineArgs_apply_of_funSym hhs
    have hsp_t := σ.spineArgs_apply_of_funSym hht
    have hkn' : k ≤ (σ.apply t).spineArgs.length := by rw [hsp_t, List.length_map]; exact hkn
    have hps' : ((σ.apply s).spineArgs.take k).Perm (xs.map σ.apply ++ ys.map σ.apply) := by
      rw [hsp_s, ← List.map_take, ← List.map_append]
      exact hps.map σ.apply
    have hpt' : ((σ.apply t).spineArgs.take k).Perm (xs'.map σ.apply ++ ys'.map σ.apply) := by
      rw [hsp_t, ← List.map_take, ← List.map_append]
      exact hpt.map σ.apply
    have hys' : ys.map σ.apply ≠ [] := fun hm ↦ hys (List.map_eq_nil_iff.mp hm)
    have hlen' : (xs.map σ.apply).length = (xs'.map σ.apply).length := by
      simp only [List.length_map, hlen]
    let pick' : Fin (ys'.map σ.apply).length → Fin (ys.map σ.apply).length := fun j ↦
      let j0 : Fin ys'.length := ⟨j.1, by simpa only [List.length_map] using j.2⟩
      ⟨(pick j0).1, by simpa only [List.length_map] using (pick j0).2⟩
    refine .untypedMul f k hk (σ.not_isTheory_apply hnt) (σ.spineHead_apply_of_funSym hhs)
      (σ.spineHead_apply_of_funSym hht) hstat hkn'
      (xs.map σ.apply) (ys.map σ.apply) (xs'.map σ.apply) (ys'.map σ.apply)
      hps' hpt' hys' hlen' ?_ pick' ?_ ?_
    · intro j
      have hj : j.1 < xs.length := by simpa only [List.length_map] using j.2
      simp only [List.getElem_map]
      exact ihw ⟨j.1, hj⟩
    · intro j
      have hj : j.1 < ys'.length := by simpa only [List.length_map] using j.2
      simp only [pick', List.getElem_map]
      exact ihs ⟨j.1, hj⟩
    · intro j
      have hj : j.1 < t.spineArgs.length := by simpa only [hsp_t, List.length_map] using j.2
      simp only [hsp_t, List.getElem_map]
      exact iha ⟨j.1, hj⟩
  | @untypedVal s t f hnt hhs hv =>
    rw [σ.apply_of_isValue hv]
    exact .untypedVal f (σ.not_isTheory_apply hnt) (σ.spineHead_apply_of_funSym hhs) hv
  | @untypedVar s f x hnt hhs hx =>
    rw [Subst.apply_var]
    exact .untypedVal f (σ.not_isTheory_apply hnt) (σ.spineHead_apply_of_funSym hhs) (hval x hx)

/-- Property 1 (`main.tex:484-485`): if `ℓ ≻_φ r`, then `≻_⊤` orients the rewrite rule
`ℓ → r [φ]`. -/
theorem horpoStrict_top_orients {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {ρ : RewriteRule sig}
    (h : HorpoStrict P ρ.constraint ρ.lhs ρ.rhs) :
    Orients I (HorpoStrict P (.top sig)) ρ := by
  rw [orients_iff]
  intro σ hσ
  exact horpoRel_subst_to_top (fun x hx ↦ hσ.val_on x (Or.inl hx)) hσ.sat h

end Papers.arxiv_2307_13519
