module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew T. Walter, Ankit Kumar, Panagiotis
   Manolios, "Calculational Proofs in ACL2s", arXiv:2307.12224v1,
   https://arxiv.org/abs/2307.12224v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Papers.arxiv_2307_12224.Syntax

import Cslib.Logics.Propositional.NaturalDeduction.Lemmas

/-!
# Propositional Semantics and Natural-Deduction API

This module equips `Cslib.Logic.PL.Proposition` and `Cslib.Logic.PL.NaturalDeduction`
with Boolean valuation semantics, a soundness theorem for `ND` / `ND₁`, and derived
natural-deduction rules for finite conjunctions (`Cslib.Logic.finiteAnd`, `mkAnd`),
exportation (`exportation`, `splitImp`), bi-implications (`propIff`), and propositional
calculational chains.

These results support the Phase I and Phase II soundness proofs for CPC in `Checker.lean`
and `ProofBuilder.lean`.

## Main definitions

* `Papers.«arxiv-2307.12224».evalProp`: Boolean truth-value evaluation of
  `Cslib.Logic.PL.Proposition Atom` under a valuation `v : Atom → Bool`.
* `Papers.«arxiv-2307.12224».SatisfiesTheory`: a valuation satisfies every formula in `T`.

## Main results

* `Papers.«arxiv-2307.12224».evalProp_of_derivableIn`: semantic soundness of
  `Cslib.Logic.PL.NaturalDeduction.Derivation`.
* `Papers.«arxiv-2307.12224».evalProp_cpl`: classical axioms `CPL Atom` are valid under
  every Boolean valuation.
* `Papers.«arxiv-2307.12224».exportation_equiv_ipl`: syntactic exportation preserves
  logical equivalence already in intuitionistic logic `IPL Atom`.
* `Papers.«arxiv-2307.12224».derivableIn₁_imp_finiteAnd_of_forall`: deriving a conjunction
  of consequences from a shared antecedent.
* `Papers.«arxiv-2307.12224».derivableIn₁_propIff_trans`: transitivity of bi-implication.
-/

public section

namespace Papers.arxiv_2307_12224

open Cslib.Logic Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.Logic.InferenceSystem

section BooleanSemantics

variable {Atom : Type*}

/-- Classical Boolean evaluation of a `Cslib.Logic.PL.Proposition Atom` under an atomic
valuation `v : Atom → Bool`. -/
def evalProp (v : Atom → Bool) : Proposition Atom → Bool
  | .atom x => v x
  | .falsum => false
  | .and a b => evalProp v a && evalProp v b
  | .or a b => evalProp v a || evalProp v b
  | .imp a b => !evalProp v a || evalProp v b

@[simp]
theorem evalProp_atom (v : Atom → Bool) (x : Atom) :
    evalProp v (Proposition.atom x) = v x := by rfl

@[simp]
theorem evalProp_falsum (v : Atom → Bool) :
    evalProp v (⊥ : Proposition Atom) = false := by rfl

@[simp]
theorem evalProp_verum (v : Atom → Bool) :
    evalProp v (⊤ : Proposition Atom) = true := by rfl

@[simp]
theorem evalProp_and (v : Atom → Bool) (a b : Proposition Atom) :
    evalProp v (Proposition.and a b) = (evalProp v a && evalProp v b) := by rfl

@[simp]
theorem evalProp_or (v : Atom → Bool) (a b : Proposition Atom) :
    evalProp v (Proposition.or a b) = (evalProp v a || evalProp v b) := by rfl

@[simp]
theorem evalProp_imp (v : Atom → Bool) (a b : Proposition Atom) :
    evalProp v (Proposition.imp a b) = (!evalProp v a || evalProp v b) := by rfl

@[simp]
theorem evalProp_propIff (v : Atom → Bool) (a b : Proposition Atom) :
    evalProp v (propIff a b) = (evalProp v a == evalProp v b) := by
  simp only [propIff_eq, evalProp_and, evalProp_imp]
  cases evalProp v a <;> cases evalProp v b <;> rfl

/-- Evaluation of `finiteAnd` is `true` iff every formula in the list evaluates to `true`. -/
theorem evalProp_finiteAnd_eq_true (v : Atom → Bool) (ls : List (Proposition Atom)) :
    evalProp v (finiteAnd ls) = true ↔ ∀ p ∈ ls, evalProp v p = true := by
  induction ls with
  | nil => simp
  | cons a rest ih =>
    simp only [finiteAnd_cons, HasAnd.and, evalProp_and, Bool.and_eq_true, ih,
      List.mem_cons, forall_eq_or_imp]

/-- A Boolean valuation `v` satisfies a theory `T` when every axiom in `T` evaluates to `true`. -/
def SatisfiesTheory (v : Atom → Bool) (T : Set (Proposition Atom)) : Prop :=
  ∀ φ ∈ T, evalProp v φ = true

/-- Introduction principle for `SatisfiesTheory`. -/
theorem satisfiesTheory_iff {v : Atom → Bool} {T : Set (Proposition Atom)} :
    SatisfiesTheory v T ↔ ∀ φ ∈ T, evalProp v φ = true := Iff.rfl

/-- Every valuation satisfies the empty theory. -/
theorem satisfiesTheory_empty (v : Atom → Bool) : SatisfiesTheory v (∅ : Set (Proposition Atom)) :=
  fun _ h ↦ False.elim h

/-- A valuation satisfies a singleton theory `{φ}` when `evalProp v φ = true`. -/
theorem satisfiesTheory_singleton {v : Atom → Bool} {φ : Proposition Atom}
    (h : evalProp v φ = true) : SatisfiesTheory v {φ} := by
  intro ψ hψ
  rw [Set.mem_singleton_iff.mp hψ]
  exact h

/-- A valuation satisfies a union of theories when it satisfies each component. -/
theorem satisfiesTheory_union {v : Atom → Bool} {T₁ T₂ : Set (Proposition Atom)}
    (h₁ : SatisfiesTheory v T₁) (h₂ : SatisfiesTheory v T₂) :
    SatisfiesTheory v (T₁ ∪ T₂) := by
  intro φ hφ
  rcases hφ with h | h
  · exact h₁ φ h
  · exact h₂ φ h

/-- A valuation satisfies `env.full` when it satisfies each component rule set of `env`. -/
theorem satisfiesTheory_full_of {v : Atom → Bool} {env : TheoryEnv Atom}
    (hmin : SatisfiesTheory v env.minRules)
    (harith : SatisfiesTheory v env.arithRules)
    (harith5 : SatisfiesTheory v env.arith5Rules)
    (htp : SatisfiesTheory v env.typePrescriptionRules)
    (hexec : SatisfiesTheory v env.executableRules)
    (hcon : SatisfiesTheory v env.contractNamedRules)
    (hextra : SatisfiesTheory v env.extraRules) :
    SatisfiesTheory v env.full := by
  intro φ hφ
  rw [env.mem_full_iff] at hφ
  rcases hφ with h | h | h | h | h | h | h
  · exact hmin φ h
  · exact harith φ h
  · exact harith5 φ h
  · exact htp φ h
  · exact hexec φ h
  · exact hcon φ h
  · exact hextra φ h

/-- Every classical double-negation axiom in `CPL Atom` holds under every Boolean valuation. -/
theorem evalProp_cpl (v : Atom → Bool) : SatisfiesTheory v (CPL Atom) := by
  intro φ hφ
  rcases hφ with ⟨A, rfl⟩
  rw [← Proposition.not_eq (¬A), ← Proposition.not_eq A]
  simp only [HasImp.imp, evalProp_imp, evalProp_falsum]
  cases evalProp v A <;> rfl

/-- Soundness of a `Cslib.Logic.PL.NaturalDeduction.Derivation` with respect to Boolean
valuations. -/
theorem evalProp_of_derivation [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} (d : Derivation T Γ A)
    {v : Atom → Bool} (hT : SatisfiesTheory v T)
    (hΓ : ∀ B ∈ Γ, evalProp v B = true) :
    evalProp v A = true := by
  induction d with
  | ax hA => exact hT _ hA
  | ass hA => exact hΓ _ hA
  | efq _ _ ih =>
    have hbot : evalProp v (⊥ : Proposition Atom) = true := ih hΓ
    simp at hbot
  | andI _ _ ih1 ih2 =>
    simp only [HasAnd.and, evalProp_and, ih1 hΓ, ih2 hΓ, Bool.and_self]
  | andE₁ _ ih =>
    have h := ih hΓ
    simp only [HasAnd.and, evalProp_and, Bool.and_eq_true] at h
    exact h.1
  | andE₂ _ ih =>
    have h := ih hΓ
    simp only [HasAnd.and, evalProp_and, Bool.and_eq_true] at h
    exact h.2
  | orI₁ _ ih =>
    simp only [HasOr.or, evalProp_or, ih hΓ, Bool.true_or]
  | orI₂ _ ih =>
    simp only [HasOr.or, evalProp_or, ih hΓ, Bool.or_true]
  | orE _ _ _ ih ih1 ih2 =>
    have hor := ih hΓ
    simp only [HasOr.or, evalProp_or, Bool.or_eq_true] at hor
    rcases hor with ha | hb
    · refine ih1 (fun B hB ↦ ?_)
      rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact ha
      · exact hΓ B hB'
    · refine ih2 (fun B hB ↦ ?_)
      rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact hb
      · exact hΓ B hB'
  | impI _ _ ih =>
    simp only [HasImp.imp, evalProp_imp, Bool.or_eq_true, Bool.not_eq_true']
    cases ha : evalProp v _
    · exact Or.inl rfl
    · refine Or.inr (ih (fun B hB ↦ ?_))
      rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact ha
      · exact hΓ B hB'
  | impE _ _ ih1 ih2 =>
    have h1 := ih1 hΓ
    have h2 := ih2 hΓ
    simp only [HasImp.imp, evalProp_imp, h2, Bool.not_true, Bool.false_or] at h1
    exact h1

/-- Soundness of `DerivableIn (ND T)` under Boolean valuations. -/
theorem evalProp_of_derivableIn [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} (h : DerivableIn (ND T) (Γ, A))
    {v : Atom → Bool} (hT : SatisfiesTheory v T)
    (hΓ : ∀ B ∈ Γ, evalProp v B = true) :
    evalProp v A = true := by
  rcases h with ⟨d⟩
  exact evalProp_of_derivation d hT hΓ

/-- Soundness of `DerivableIn (ND₁ T)` (empty-context derivability) under Boolean valuations. -/
theorem evalProp_of_derivableIn₁ [DecidableEq Atom] {T : Set (Proposition Atom)}
    {A : Proposition Atom} (h : DerivableIn (ND₁ T) A)
    {v : Atom → Bool} (hT : SatisfiesTheory v T) :
    evalProp v A = true := by
  rw [derivableIn_nd₁_iff_derivableIn_nd_empty] at h
  exact evalProp_of_derivableIn h hT (by simp)

/-- Equivalent propositions in `T` have identical truth values under every model of `T`. -/
theorem evalProp_eq_of_equiv [DecidableEq Atom] {T : Set (Proposition Atom)}
    {A B : Proposition Atom} (h : NaturalDeduction.Equiv T A B)
    {v : Atom → Bool} (hT : SatisfiesTheory v T) :
    evalProp v A = evalProp v B := by
  have hmp := h.mp
  have hmpr := h.mpr
  cases hA : evalProp v A
  · cases hB : evalProp v B
    · rfl
    · have hA' := evalProp_of_derivableIn hmpr hT (fun C hC ↦ by
        rw [Finset.mem_singleton.mp hC]; exact hB)
      rw [hA] at hA'
      exact Bool.noConfusion hA'
  · cases hB : evalProp v B
    · have hB' := evalProp_of_derivableIn hmp hT (fun C hC ↦ by
        rw [Finset.mem_singleton.mp hC]; exact hA)
      rw [hB] at hB'
      exact Bool.noConfusion hB'
    · rfl

end BooleanSemantics

section NaturalDeductionAPI

variable {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}

/-- Implication introduction in `DerivableIn (ND T)`. -/
theorem derivableIn_impI {Γ : Ctx Atom} {A B : Proposition Atom}
    (h : DerivableIn (ND T) (insert A Γ, B)) :
    DerivableIn (ND T) (Γ, Proposition.imp A B) := by
  rcases h with ⟨d⟩
  exact ⟨Derivation.impI Γ d⟩

/-- Implication elimination (Modus Ponens) in `DerivableIn (ND T)`. -/
theorem derivableIn_impE {Γ : Ctx Atom} {A B : Proposition Atom}
    (h1 : DerivableIn (ND T) (Γ, Proposition.imp A B))
    (h2 : DerivableIn (ND T) (Γ, A)) :
    DerivableIn (ND T) (Γ, B) := by
  rcases h1 with ⟨d1⟩
  rcases h2 with ⟨d2⟩
  exact ⟨Derivation.impE d1 d2⟩

/-- Modus Ponens in empty context `ND₁ T`. -/
theorem derivableIn₁_impE {A B : Proposition Atom}
    (h1 : DerivableIn (ND₁ T) (Proposition.imp A B))
    (h2 : DerivableIn (ND₁ T) A) :
    DerivableIn (ND₁ T) B := by
  rw [derivableIn_nd₁_iff_derivableIn_nd_empty] at h1 h2 ⊢
  exact derivableIn_impE h1 h2

/-- Deduction theorem direction `({A} ⊢ B) → (∅ ⊢ A → B)`. -/
theorem derivableIn₁_imp_of_singleton {A B : Proposition Atom}
    (h : DerivableIn (ND T) (({A} : Ctx Atom), B)) :
    DerivableIn (ND₁ T) (Proposition.imp A B) := by
  rw [derivableIn_nd₁_iff_derivableIn_nd_empty]
  exact derivableIn_impI h

/-- Deduction theorem converse `(∅ ⊢ A → B) → ({A} ⊢ B)`. -/
theorem derivableIn_singleton_of_imp₁ {A B : Proposition Atom}
    (h : DerivableIn (ND₁ T) (Proposition.imp A B)) :
    DerivableIn (ND T) (({A} : Ctx Atom), B) := by
  rw [derivableIn_nd₁_iff_derivableIn_nd_empty] at h
  exact derivableIn_impE (derivableIn_weaken_ctx h (Finset.empty_subset _))
    ⟨Derivation.ass (Finset.mem_singleton_self A)⟩

/-- Conjunction introduction in `DerivableIn (ND T)`. -/
theorem derivableIn_andI {Γ : Ctx Atom} {A B : Proposition Atom}
    (h1 : DerivableIn (ND T) (Γ, A)) (h2 : DerivableIn (ND T) (Γ, B)) :
    DerivableIn (ND T) (Γ, Proposition.and A B) := by
  rcases h1 with ⟨d1⟩
  rcases h2 with ⟨d2⟩
  exact ⟨Derivation.andI d1 d2⟩

/-- Left conjunction elimination in `DerivableIn (ND T)`. -/
theorem derivableIn_andE₁ {Γ : Ctx Atom} {A B : Proposition Atom}
    (h : DerivableIn (ND T) (Γ, Proposition.and A B)) :
    DerivableIn (ND T) (Γ, A) := by
  rcases h with ⟨d⟩
  exact ⟨Derivation.andE₁ d⟩

/-- Right conjunction elimination in `DerivableIn (ND T)`. -/
theorem derivableIn_andE₂ {Γ : Ctx Atom} {A B : Proposition Atom}
    (h : DerivableIn (ND T) (Γ, Proposition.and A B)) :
    DerivableIn (ND T) (Γ, B) := by
  rcases h with ⟨d⟩
  exact ⟨Derivation.andE₂ d⟩

/-- Ex falso quodlibet in `DerivableIn (ND T)`. -/
theorem derivableIn_efq {Γ : Ctx Atom} (A : Proposition Atom)
    (h : DerivableIn (ND T) (Γ, (⊥ : Proposition Atom))) :
    DerivableIn (ND T) (Γ, A) := by
  rcases h with ⟨d⟩
  exact ⟨Derivation.efq A d⟩

/-- Derive an axiom `A ∈ T` in any context `Γ`. -/
theorem derivableIn_ax {Γ : Ctx Atom} {A : Proposition Atom} (hA : A ∈ T) :
    DerivableIn (ND T) (Γ, A) :=
  ⟨Derivation.ax hA⟩

/-- Derive an assumption `A ∈ Γ`. -/
theorem derivableIn_ass {Γ : Ctx Atom} {A : Proposition Atom} (hA : A ∈ Γ) :
    DerivableIn (ND T) (Γ, A) :=
  ⟨Derivation.ass hA⟩

/-- Transitivity of implication in `ND₁ T`. -/
theorem derivableIn₁_imp_trans {A B C : Proposition Atom}
    (h1 : DerivableIn (ND₁ T) (Proposition.imp A B))
    (h2 : DerivableIn (ND₁ T) (Proposition.imp B C)) :
    DerivableIn (ND₁ T) (Proposition.imp A C) := by
  apply derivableIn₁_imp_of_singleton
  have h1' := derivableIn_singleton_of_imp₁ h1
  have h2' := derivableIn_weaken_ctx (derivableIn_nd₁_iff_derivableIn_nd_empty.mp h2)
    (Finset.empty_subset {A})
  exact derivableIn_impE h2' h1'

/-- Combine two implications with a shared antecedent into an implication to their conjunction. -/
theorem derivableIn₁_imp_and {A B C : Proposition Atom}
    (h1 : DerivableIn (ND₁ T) (Proposition.imp A B))
    (h2 : DerivableIn (ND₁ T) (Proposition.imp A C)) :
    DerivableIn (ND₁ T) (Proposition.imp A (Proposition.and B C)) := by
  apply derivableIn₁_imp_of_singleton
  exact derivableIn_andI (derivableIn_singleton_of_imp₁ h1) (derivableIn_singleton_of_imp₁ h2)

/-- Transport `DerivableIn (ND₁ T)` across `NaturalDeduction.Equiv T`. -/
theorem derivableIn₁_of_equiv {A B : Proposition Atom}
    (heq : NaturalDeduction.Equiv T A B) (hA : DerivableIn (ND₁ T) A) :
    DerivableIn (ND₁ T) B := by
  have hmp : DerivableIn (ND₁ T) (Proposition.imp A B) :=
    derivableIn₁_imp_of_singleton heq.mp
  exact derivableIn₁_impE hmp hA

/-- Weakening of `NaturalDeduction.Equiv` along theory inclusion `T ⊆ T'`. -/
theorem equiv_weaken_ax {T T' : Set (Proposition Atom)} {A B : Proposition Atom}
    (hsub : T ⊆ T') (h : NaturalDeduction.Equiv T A B) : NaturalDeduction.Equiv T' A B := by
  rw [equiv_iff] at h ⊢
  exact ⟨derivableIn_weaken_ax h.1 hsub, derivableIn_weaken_ax h.2 hsub⟩

/-- Derive `finiteAnd ls` in context `Γ` iff every element of `ls` is derivable in `Γ`. -/
theorem derivableIn_finiteAnd_of_forall {Γ : Ctx Atom} {ls : List (Proposition Atom)}
    (h : ∀ p ∈ ls, DerivableIn (ND T) (Γ, p)) :
    DerivableIn (ND T) (Γ, finiteAnd ls) := by
  induction ls with
  | nil =>
    exact derivableIn_weaken_ctx (derivableIn_nd₁_iff_derivableIn_nd_empty.mp derivableIn_top)
      (Finset.empty_subset Γ)
  | cons a rest ih =>
    exact derivableIn_andI (h a (List.mem_cons_self ..))
      (ih (fun p hp ↦ h p (List.mem_cons_of_mem a hp)))

/-- Extract any member `p ∈ ls` from a derivation of `finiteAnd ls`. -/
theorem derivableIn_mem_of_finiteAnd {Γ : Ctx Atom} {ls : List (Proposition Atom)}
    (h : DerivableIn (ND T) (Γ, finiteAnd ls)) {p : Proposition Atom} (hp : p ∈ ls) :
    DerivableIn (ND T) (Γ, p) := by
  induction ls with
  | nil => exact nomatch hp
  | cons a rest ih =>
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact derivableIn_andE₁ h
    · exact ih (derivableIn_andE₂ h) hrest

/-- If `A → p` is derivable in `ND₁ T` for every `p ∈ ls`, then `A → finiteAnd ls` is derivable. -/
theorem derivableIn₁_imp_finiteAnd_of_forall {A : Proposition Atom}
    {ls : List (Proposition Atom)}
    (h : ∀ p ∈ ls, DerivableIn (ND₁ T) (Proposition.imp A p)) :
    DerivableIn (ND₁ T) (Proposition.imp A (finiteAnd ls)) := by
  apply derivableIn₁_imp_of_singleton
  exact derivableIn_finiteAnd_of_forall (fun p hp ↦ derivableIn_singleton_of_imp₁ (h p hp))

/-- If every element of `ls₂` belongs to `ls₁`, then `finiteAnd ls₁ → finiteAnd ls₂`. -/
theorem derivableIn₁_finiteAnd_mono {ls₁ ls₂ : List (Proposition Atom)}
    (hsub : ∀ p ∈ ls₂, p ∈ ls₁) :
    DerivableIn (ND₁ T) (Proposition.imp (finiteAnd ls₁) (finiteAnd ls₂)) := by
  apply derivableIn₁_imp_of_singleton
  apply derivableIn_finiteAnd_of_forall
  intro p hp
  exact derivableIn_mem_of_finiteAnd (derivableIn_ass (Finset.mem_singleton_self _)) (hsub p hp)

/-- Derive `finiteAnd ls` in `ND₁ T` whenever every element of `ls` is an axiom of `T`. -/
theorem derivableIn₁_finiteAnd_of_subset {ls : List (Proposition Atom)}
    (hsub : ∀ p ∈ ls, p ∈ T) :
    DerivableIn (ND₁ T) (finiteAnd ls) := by
  rw [derivableIn_nd₁_iff_derivableIn_nd_empty]
  exact derivableIn_finiteAnd_of_forall (fun p hp ↦ derivableIn_ax (hsub p hp))

/-- Extracting a derived context item `d` from `propIff d ⊤` in `ND₁ T`. -/
theorem derivableIn₁_imp_of_propIff_top {A d : Proposition Atom}
    (h : DerivableIn (ND₁ T) (Proposition.imp A (propIff d ⊤))) :
    DerivableIn (ND₁ T) (Proposition.imp A d) := by
  apply derivableIn₁_imp_of_singleton
  have hiff : DerivableIn (ND T) (({A} : Ctx Atom), propIff d ⊤) :=
    derivableIn_singleton_of_imp₁ h
  rw [propIff_eq] at hiff
  have hmpr : DerivableIn (ND T) (({A} : Ctx Atom), Proposition.imp ⊤ d) :=
    derivableIn_andE₂ hiff
  have htop : DerivableIn (ND T) (({A} : Ctx Atom), (⊤ : Proposition Atom)) :=
    derivableIn_weaken_ctx (derivableIn_nd₁_iff_derivableIn_nd_empty.mp derivableIn_top)
      (Finset.empty_subset _)
  exact derivableIn_impE hmpr htop

/-- Equivalence of `mkAnd ls` and `finiteAnd ls` in intuitionistic logic `IPL Atom`. -/
theorem mkAnd_equiv_finiteAnd (ls : List (Proposition Atom)) :
    NaturalDeduction.Equiv (IPL Atom) (mkAnd ls) (finiteAnd ls) := by
  induction ls with
  | nil =>
    rw [mkAnd_nil, finiteAnd_nil]
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [mkAnd_singleton, finiteAnd_cons, finiteAnd_nil, equiv_iff]
      refine ⟨?_, ?_⟩
      · exact derivableIn_andI (derivableIn_ass (Finset.mem_singleton_self a))
          (derivableIn_weaken_ctx
            (derivableIn_nd₁_iff_derivableIn_nd_empty.mp derivableIn_top)
            (Finset.empty_subset _))
      · exact derivableIn_andE₁ (derivableIn_ass (Finset.mem_singleton_self _))
    | cons b tail =>
      rw [mkAnd_cons_cons, finiteAnd_cons]
      rw [equiv_iff] at ih ⊢
      refine ⟨?_, ?_⟩
      · have ha : DerivableIn (ND (IPL Atom))
            (({Proposition.and a (mkAnd (b :: tail))} : Ctx Atom), a) :=
          derivableIn_andE₁ (derivableIn_ass (Finset.mem_singleton_self _))
        have hr : DerivableIn (ND (IPL Atom))
            (({Proposition.and a (mkAnd (b :: tail))} : Ctx Atom), mkAnd (b :: tail)) :=
          derivableIn_andE₂ (derivableIn_ass (Finset.mem_singleton_self _))
        have hr' : DerivableIn (ND (IPL Atom))
            (({Proposition.and a (mkAnd (b :: tail))} : Ctx Atom), finiteAnd (b :: tail)) :=
          derivableIn_impE
            (derivableIn_weaken_ctx
              (derivableIn_nd₁_iff_derivableIn_nd_empty.mp (derivableIn₁_imp_of_singleton ih.1))
              (Finset.empty_subset _))
            hr
        exact derivableIn_andI ha hr'
      · have ha : DerivableIn (ND (IPL Atom))
            (({Proposition.and a (finiteAnd (b :: tail))} : Ctx Atom), a) :=
          derivableIn_andE₁ (derivableIn_ass (Finset.mem_singleton_self _))
        have hr : DerivableIn (ND (IPL Atom))
            (({Proposition.and a (finiteAnd (b :: tail))} : Ctx Atom), finiteAnd (b :: tail)) :=
          derivableIn_andE₂ (derivableIn_ass (Finset.mem_singleton_self _))
        have hr' : DerivableIn (ND (IPL Atom))
            (({Proposition.and a (finiteAnd (b :: tail))} : Ctx Atom), mkAnd (b :: tail)) :=
          derivableIn_impE
            (derivableIn_weaken_ctx
              (derivableIn_nd₁_iff_derivableIn_nd_empty.mp (derivableIn₁_imp_of_singleton ih.2))
              (Finset.empty_subset _))
            hr
        exact derivableIn_andI ha hr'

/-- Equivalence `finiteAnd (l₁ ++ l₂) ≡ finiteAnd l₁ ∧ finiteAnd l₂` in `IPL Atom`. -/
theorem finiteAnd_append_equiv (l₁ l₂ : List (Proposition Atom)) :
    NaturalDeduction.Equiv (IPL Atom) (finiteAnd (l₁ ++ l₂))
      (Proposition.and (finiteAnd l₁) (finiteAnd l₂)) := by
  rw [equiv_iff]
  refine ⟨?_, ?_⟩
  · have h1 := derivableIn_singleton_of_imp₁
      (derivableIn₁_finiteAnd_mono (T := IPL Atom) (ls₁ := l₁ ++ l₂) (ls₂ := l₁)
        (fun p hp ↦ List.mem_append_left l₂ hp))
    have h2 := derivableIn_singleton_of_imp₁
      (derivableIn₁_finiteAnd_mono (T := IPL Atom) (ls₁ := l₁ ++ l₂) (ls₂ := l₂)
        (fun p hp ↦ List.mem_append_right l₁ hp))
    exact derivableIn_andI h1 h2
  · apply derivableIn_finiteAnd_of_forall
    intro p hp
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · exact derivableIn_mem_of_finiteAnd
        (derivableIn_andE₁ (derivableIn_ass (Finset.mem_singleton_self _))) hp₁
    · exact derivableIn_mem_of_finiteAnd
        (derivableIn_andE₂ (derivableIn_ass (Finset.mem_singleton_self _))) hp₂

/-- Singleton conjunction `finiteAnd [p]` is intuitionistically equivalent to `p`. -/
theorem finiteAnd_singleton_equiv (p : Proposition Atom) :
    NaturalDeduction.Equiv (IPL Atom) (finiteAnd [p]) p := by
  have h := mkAnd_equiv_finiteAnd [p]
  rw [mkAnd_singleton] at h
  exact NaturalDeduction.Equiv.symm h

/-- Flattening conjunctions preserves intuitionistic equivalence:
`finiteAnd (flattenAnd p) ≡[IPL] p`. -/
theorem finiteAnd_flattenAnd_equiv (p : Proposition Atom) :
    NaturalDeduction.Equiv (IPL Atom) (finiteAnd (flattenAnd p)) p := by
  induction p with
  | and a b iha ihb =>
    rw [flattenAnd_and]
    refine NaturalDeduction.Equiv.trans (finiteAnd_append_equiv (flattenAnd a) (flattenAnd b)) ?_
    rw [equiv_iff]
    refine ⟨?_, ?_⟩
    · have ha := derivableIn_andE₁ (derivableIn_ass (T := IPL Atom)
        (Finset.mem_singleton_self (Proposition.and (finiteAnd (flattenAnd a))
          (finiteAnd (flattenAnd b)))))
      have hb := derivableIn_andE₂ (derivableIn_ass (T := IPL Atom)
        (Finset.mem_singleton_self (Proposition.and (finiteAnd (flattenAnd a))
          (finiteAnd (flattenAnd b)))))
      have ha' := derivableIn_impE
        (derivableIn_weaken_ctx
          (derivableIn_nd₁_iff_derivableIn_nd_empty.mp (derivableIn₁_imp_of_singleton iha.mp))
          (Finset.empty_subset _)) ha
      have hb' := derivableIn_impE
        (derivableIn_weaken_ctx
          (derivableIn_nd₁_iff_derivableIn_nd_empty.mp (derivableIn₁_imp_of_singleton ihb.mp))
          (Finset.empty_subset _)) hb
      exact derivableIn_andI ha' hb'
    · have ha := derivableIn_andE₁ (derivableIn_ass (T := IPL Atom)
        (Finset.mem_singleton_self (Proposition.and a b)))
      have hb := derivableIn_andE₂ (derivableIn_ass (T := IPL Atom)
        (Finset.mem_singleton_self (Proposition.and a b)))
      have ha' := derivableIn_impE
        (derivableIn_weaken_ctx
          (derivableIn_nd₁_iff_derivableIn_nd_empty.mp (derivableIn₁_imp_of_singleton iha.mpr))
          (Finset.empty_subset _)) ha
      have hb' := derivableIn_impE
        (derivableIn_weaken_ctx
          (derivableIn_nd₁_iff_derivableIn_nd_empty.mp (derivableIn₁_imp_of_singleton ihb.mpr))
          (Finset.empty_subset _)) hb
      exact derivableIn_andI ha' hb'
  | atom x =>
    rw [flattenAnd_atom]
    exact finiteAnd_singleton_equiv (Proposition.atom x)
  | falsum =>
    rw [flattenAnd_falsum]
    exact finiteAnd_singleton_equiv Proposition.falsum
  | or a b =>
    rw [flattenAnd_or]
    exact finiteAnd_singleton_equiv (Proposition.or a b)
  | imp a b =>
    rw [flattenAnd_imp]
    exact finiteAnd_singleton_equiv (Proposition.imp a b)

/-- Currying / exportation equivalence in `IPL Atom`:
`((A ∧ B) → C) ≡[IPL] (A → B → C)`. -/
theorem imp_and_equiv_imp_imp (A B C : Proposition Atom) :
    NaturalDeduction.Equiv (IPL Atom) (Proposition.imp (Proposition.and A B) C)
      (Proposition.imp A (Proposition.imp B C)) := by
  rw [equiv_iff]
  refine ⟨?_, ?_⟩
  · apply derivableIn_impI
    apply derivableIn_impI
    have hab : DerivableIn (ND (IPL Atom))
        (insert B (insert A {Proposition.imp (Proposition.and A B) C}),
          Proposition.and A B) :=
      derivableIn_andI
        (derivableIn_ass (Finset.mem_insert_of_mem (Finset.mem_insert_self A _)))
        (derivableIn_ass (Finset.mem_insert_self B _))
    have hf : DerivableIn (ND (IPL Atom))
        (insert B (insert A {Proposition.imp (Proposition.and A B) C}),
          Proposition.imp (Proposition.and A B) C) :=
      derivableIn_ass (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))
    exact derivableIn_impE hf hab
  · apply derivableIn_impI
    have hab : DerivableIn (ND (IPL Atom))
        (insert (Proposition.and A B) {Proposition.imp A (Proposition.imp B C)},
          Proposition.and A B) :=
      derivableIn_ass (Finset.mem_insert_self _ _)
    have hf : DerivableIn (ND (IPL Atom))
        (insert (Proposition.and A B) {Proposition.imp A (Proposition.imp B C)},
          Proposition.imp A (Proposition.imp B C)) :=
      derivableIn_ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact derivableIn_impE (derivableIn_impE hf (derivableIn_andE₁ hab)) (derivableIn_andE₂ hab)

/-- Implication congruence along `NaturalDeduction.Equiv T` in both antecedent and consequent. -/
theorem imp_equiv_congr {A₁ A₂ B₁ B₂ : Proposition Atom}
    (hA : NaturalDeduction.Equiv T A₁ A₂) (hB : NaturalDeduction.Equiv T B₁ B₂) :
    NaturalDeduction.Equiv T (Proposition.imp A₁ B₁) (Proposition.imp A₂ B₂) := by
  rw [equiv_iff]
  refine ⟨?_, ?_⟩
  · apply derivableIn_impI
    have hA2 : DerivableIn (ND T) (insert A₂ {Proposition.imp A₁ B₁}, A₂) :=
      derivableIn_ass (Finset.mem_insert_self _ _)
    have hA1 : DerivableIn (ND T) (insert A₂ {Proposition.imp A₁ B₁}, A₁) :=
      derivableIn_impE
        (derivableIn_weaken_ctx
          (derivableIn_nd₁_iff_derivableIn_nd_empty.mp (derivableIn₁_imp_of_singleton hA.mpr))
          (Finset.empty_subset _)) hA2
    have hB1 : DerivableIn (ND T) (insert A₂ {Proposition.imp A₁ B₁}, B₁) :=
      derivableIn_impE (derivableIn_ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        hA1
    exact derivableIn_impE
      (derivableIn_weaken_ctx
        (derivableIn_nd₁_iff_derivableIn_nd_empty.mp (derivableIn₁_imp_of_singleton hB.mp))
        (Finset.empty_subset _)) hB1
  · apply derivableIn_impI
    have hA1 : DerivableIn (ND T) (insert A₁ {Proposition.imp A₂ B₂}, A₁) :=
      derivableIn_ass (Finset.mem_insert_self _ _)
    have hA2 : DerivableIn (ND T) (insert A₁ {Proposition.imp A₂ B₂}, A₂) :=
      derivableIn_impE
        (derivableIn_weaken_ctx
          (derivableIn_nd₁_iff_derivableIn_nd_empty.mp (derivableIn₁_imp_of_singleton hA.mp))
          (Finset.empty_subset _)) hA1
    have hB2 : DerivableIn (ND T) (insert A₁ {Proposition.imp A₂ B₂}, B₂) :=
      derivableIn_impE (derivableIn_ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        hA2
    exact derivableIn_impE
      (derivableIn_weaken_ctx
        (derivableIn_nd₁_iff_derivableIn_nd_empty.mp (derivableIn₁_imp_of_singleton hB.mpr))
        (Finset.empty_subset _)) hB2

/-- `⊤ → A` is intuitionistically equivalent to `A`. -/
theorem top_imp_equiv (A : Proposition Atom) :
    NaturalDeduction.Equiv (IPL Atom) (Proposition.imp ⊤ A) A := by
  rw [equiv_iff]
  refine ⟨?_, ?_⟩
  · exact derivableIn_impE (derivableIn_ass (Finset.mem_singleton_self _))
      (derivableIn_weaken_ctx (derivableIn_nd₁_iff_derivableIn_nd_empty.mp derivableIn_top)
        (Finset.empty_subset _))
  · apply derivableIn_impI
    exact derivableIn_ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self A))

/-- `splitImp` preserves logical equivalence already in `IPL Atom`:
`(finiteAnd (splitImp p).1 → (splitImp p).2) ≡[IPL] p`. -/
theorem splitImp_equiv_ipl (p : Proposition Atom) :
    NaturalDeduction.Equiv (IPL Atom)
      (Proposition.imp (finiteAnd (splitImp p).1) (splitImp p).2) p := by
  induction p with
  | imp a b _ ihb =>
    by_cases htop : a = .falsum ∧ b = .falsum
    · rcases htop with ⟨rfl, rfl⟩
      rw [show Proposition.imp Proposition.falsum Proposition.falsum = (⊤ : Proposition Atom)
        from rfl, splitImp_verum]
      exact top_imp_equiv _
    · rw [splitImp_imp_of_ne_verum htop]
      refine NaturalDeduction.Equiv.trans
        (imp_equiv_congr (finiteAnd_append_equiv _ _) (NaturalDeduction.Equiv.refl _)) ?_
      refine NaturalDeduction.Equiv.trans (imp_and_equiv_imp_imp _ _ _) ?_
      exact imp_equiv_congr (finiteAnd_flattenAnd_equiv _) ihb
  | atom _ =>
    rw [splitImp_atom]
    exact top_imp_equiv _
  | falsum =>
    rw [splitImp_falsum]
    exact top_imp_equiv _
  | and _ _ =>
    rw [splitImp_and]
    exact top_imp_equiv _
  | or _ _ =>
    rw [splitImp_or]
    exact top_imp_equiv _

/-- Syntactic exportation preserves logical equivalence already in `IPL Atom`
(`main.tex:534-537, 1146-1148`). -/
theorem exportation_equiv_ipl (p : Proposition Atom) :
    NaturalDeduction.Equiv (IPL Atom) (exportation p) p := by
  have hsp := splitImp_equiv_ipl p
  cases h : splitImp p with
  | mk hs c =>
    rw [h] at hsp
    cases hs with
    | nil =>
      rw [exportation_of_splitImp_nil h]
      exact NaturalDeduction.Equiv.trans (NaturalDeduction.Equiv.symm (top_imp_equiv c)) hsp
    | cons a rest =>
      rw [exportation_of_splitImp_cons h]
      exact NaturalDeduction.Equiv.trans
        (imp_equiv_congr (mkAnd_equiv_finiteAnd (a :: rest)) (NaturalDeduction.Equiv.refl c)) hsp

/-- Transitivity of `propIff` in `ND₁ T`: `(A ↔ B) ∧ (B ↔ C) → (A ↔ C)`. -/
theorem derivableIn₁_propIff_trans (A B C : Proposition Atom) :
    DerivableIn (ND₁ T)
      (Proposition.imp (Proposition.and (propIff A B) (propIff B C)) (propIff A C)) := by
  let Γ₀ : Ctx Atom := {Proposition.and (propIff A B) (propIff B C)}
  apply derivableIn₁_imp_of_singleton
  have hAB : DerivableIn (ND T) (Γ₀, propIff A B) :=
    derivableIn_andE₁ (derivableIn_ass (Finset.mem_singleton_self _))
  have hBC : DerivableIn (ND T) (Γ₀, propIff B C) :=
    derivableIn_andE₂ (derivableIn_ass (Finset.mem_singleton_self _))
  rw [propIff_eq A B] at hAB
  rw [propIff_eq B C] at hBC
  rw [propIff_eq A C]
  refine derivableIn_andI (Γ := Γ₀) ?_ ?_
  · apply derivableIn_impI
    have hA : DerivableIn (ND T) (insert A Γ₀, A) :=
      derivableIn_ass (Finset.mem_insert_self A Γ₀)
    have hB := derivableIn_impE
      (derivableIn_weaken_ctx (derivableIn_andE₁ hAB) (Finset.subset_insert A Γ₀)) hA
    exact derivableIn_impE
      (derivableIn_weaken_ctx (derivableIn_andE₁ hBC) (Finset.subset_insert A Γ₀)) hB
  · apply derivableIn_impI
    have hC : DerivableIn (ND T) (insert C Γ₀, C) :=
      derivableIn_ass (Finset.mem_insert_self C Γ₀)
    have hB := derivableIn_impE
      (derivableIn_weaken_ctx (derivableIn_andE₂ hBC) (Finset.subset_insert C Γ₀)) hC
    exact derivableIn_impE
      (derivableIn_weaken_ctx (derivableIn_andE₂ hAB) (Finset.subset_insert C Γ₀)) hB

end NaturalDeductionAPI

end Papers.arxiv_2307_12224
