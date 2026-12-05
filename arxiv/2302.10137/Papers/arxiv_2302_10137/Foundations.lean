module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Dominic P. Mulligan, "A
   modest proposal: explicit support for foundational pluralism", arXiv:2302.10137,
   https://arxiv.org/abs/2302.10137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10137.Deduction
import Cslib.Foundations.Data.HasFresh
import Mathlib.Data.Finset.Image

/-!
# Foundational Extensions, Derived Rules, and the Unwinding Lemma

This module formalizes Section 2.3 (adding Excluded Middle `C`, Weak Excluded Middle `W`, and
Axiom of Choice `Ch`, `main.tex:951-1046`), the derived set-theoretic and `Bool`/`Prop` rules of
Section 3 (`main.tex:1047-1217`), Lemma `lemm.unwinding` (`main.tex:1226-1229`), and Peirce's Law
(`main.tex:1284`) of Martin Berger and Dominic P. Mulligan, *"A modest proposal: explicit support
for foundational pluralism"* (`arXiv:2302.10137`).

## Main definitions

* `Papers.arxiv_2302_10137.ClassicalAx` and `ClassicalND`: the `{I, C}` extension with
  Excluded Middle `(Nlem)` (`main.tex:955-971`).
* `Papers.arxiv_2302_10137.PluralAx` and `PluralND`: the `{I, W, C, Ch}` extension with
  Excluded Middle, Weak Excluded Middle `(⋆)`, and Axiom of Choice `(⋆⋆)` (`main.tex:994-1031`).
* `Papers.arxiv_2302_10137.emFormula`: the universal Excluded Middle formula
  `∀ φ:Prop. φ ∨ ¬φ` (`main.tex:1228`).
* `Papers.arxiv_2302_10137.Term.setEmpty`, `Term.setUniv`, `Term.setUnion`, `Term.setCmpl`,
  `Term.comp`, `Term.idTerm`, `Term.liftBool`: Section 3 set and Boolean constructions
  (`main.tex:1068-1137`).

## Main results

* `ClassicalND.cases`, `ClassicalND.raa`, `ClassicalND.peirce`, `ClassicalND.exists_of_not_forall`:
  classical propositional case analysis, reductio ad absurdum, Peirce's law, and classical
  existence (`main.tex:976-991`, `1174-1178`, `1284`).
* `unwinding_classical`, `unwinding_classical_to_core`, `unwinding_plural`,
  `unwinding_plural_to_core`: `lemm.unwinding` (`main.tex:1226-1229`) in both `{I, C}` and
  `{I, W, C, Ch}`.
* `setUnion_comm_I`, `setCmpl_empty_I`, `setCmpl_comp_setCmpl_C`: Section 3 set-theory laws
  across worlds `I` and `C` (`main.tex:1080-1101`).
* `liftBool_true_I`, `liftBool_false_I`, `exists_bool_for_prop_C`, `exists_drop_Ch`: collapse
  of `Prop` and `Bool` in world `Ch` (`main.tex:1124-1165`).
-/

public section

namespace Papers.arxiv_2302_10137

universe u

/-! ### Classical `{I, C}` extension (`main.tex:955-992`) -/

/-- Every taint-label expression in `{I, C}` lies below `C`. -/
theorem classical_le_c (ℓ : ClassicalLabel) :
    TaintLe (TaintExpr.algebra Unit) ClassicalEq ℓ ClassicalLabel.C := by
  induction ℓ with
  | base => exact classical_i_le_c
  | atom a =>
    cases a
    exact TaintLe.refl trivial
  | join _ _ ih₁ ih₂ => exact TaintLe.join_le ih₁ ih₂

/-- Excluded Middle axiom `(Nlem)` for the `{I, C}` system (`main.tex:957-964`). -/
inductive ClassicalAx : Context → Term → ClassicalLabel → Prop
  | lem {Γ : Context} {φ : Term} :
      Context.Valid Γ → HasType φ .prop →
      ClassicalAx Γ (φ.or φ.not) ClassicalLabel.C

/-- `ClassicalAx` is well-formed. -/
theorem wellFormedAx_classical : WellFormedAx (TaintExpr.algebra Unit) ClassicalAx := by
  rw [wellFormedAx_iff]
  intro Γ φ ℓ h
  cases h with
  | lem hΓ hφ => exact ⟨hΓ, HasType.or hφ (HasType.not hφ), trivial⟩

/-- Natural Deduction for the `{I, C}` classical extension (`main.tex:955-992`). -/
abbrev ClassicalND : Context → Term → ClassicalLabel → Prop :=
  ND (TaintExpr.algebra Unit) ClassicalEq ClassicalAx

namespace ClassicalND

/-- Excluded Middle `(Nlem)` (`main.tex:957-964`): `Γ ⊢ φ ∨ ¬φ : C`. -/
theorem lem {Γ : Context} {φ : Term} (hΓ : Context.Valid Γ) (hφ : HasType φ .prop) :
    ClassicalND Γ (φ.or φ.not) ClassicalLabel.C :=
  ND.ax (.lem hΓ hφ)

/-- Propositional case analysis in `{I, C}` (`main.tex:976-984`):
if `Γ ∪ {φ} ⊢ ξ : ℓ`, `Γ ∪ {¬φ} ⊢ ξ : ℓ`, and `⊢ φ : Prop`, then `Γ ⊢ ξ : C`. -/
theorem cases {Γ : Context} {φ ξ : Term} {ℓ : ClassicalLabel}
    (h₁ : ClassicalND (Γ ∪ {φ}) ξ ℓ)
    (h₂ : ClassicalND (Γ ∪ {φ.not}) ξ ℓ)
    (hφ : HasType φ .prop) :
    ClassicalND Γ ξ ClassicalLabel.C := by
  have hΓ : Context.Valid Γ :=
    Context.valid_of_valid_union_singleton (ND.context_valid wellFormedAx_classical h₁)
  exact ND.disjE (lem hΓ hφ)
    (ND.lift h₁ (classical_le_c ℓ))
    (ND.lift h₂ (classical_le_c ℓ))

/-- Reductio ad absurdum `(Nraa)` in `{I, C}` (`main.tex:986-991`):
if `Γ ∪ {¬φ} ⊢ ⊥ : ℓ`, then `Γ ⊢ φ : C`. -/
theorem raa {Γ : Context} {φ : Term} {ℓ : ClassicalLabel}
    (h : ClassicalND (Γ ∪ {φ.not}) Term.bot ℓ) :
    ClassicalND Γ φ ClassicalLabel.C := by
  have hΓnφ : Context.Valid (Γ ∪ {φ.not}) := ND.context_valid wellFormedAx_classical h
  have hΓ : Context.Valid Γ := Context.valid_of_valid_union_singleton hΓnφ
  have hφ : HasType φ .prop := HasType.not_inv (Context.hasType_of_valid_union_singleton hΓnφ)
  have h₁ : ClassicalND (Γ ∪ {φ}) φ ClassicalLabel.C :=
    ND.lift (ND.init (Context.valid_union hΓ (Context.valid_singleton hφ))
      (Finset.mem_union_right _ (Finset.mem_singleton_self φ))) classical_i_le_c
  have h₂ : ClassicalND (Γ ∪ {φ.not}) φ ClassicalLabel.C :=
    ND.falseE (ND.lift h (classical_le_c ℓ)) hφ
  exact ND.disjE (lem hΓ hφ) h₁ h₂

/-- Peirce's Law in the classical world `C` (`main.tex:1284`):
`{} ⊢ ((φ ⟶ ψ) ⟶ φ) ⟶ φ : C`. -/
theorem peirce {φ ψ : Term} (hφ : HasType φ .prop) (hψ : HasType ψ .prop) :
    ClassicalND ∅ (((φ.imp ψ).imp φ).imp φ) ClassicalLabel.C := by
  set p : Term := (φ.imp ψ).imp φ
  have hp : HasType p .prop := HasType.imp (HasType.imp hφ hψ) hφ
  have hΓ₁ : Context.Valid (∅ ∪ {p}) := Context.valid_union Context.valid_empty
    (Context.valid_singleton hp)
  have hΓ₂ : Context.Valid ((∅ ∪ {p}) ∪ {φ.not}) :=
    Context.valid_union hΓ₁ (Context.valid_singleton (HasType.not hφ))
  have hΓ₃ : Context.Valid (((∅ ∪ {p}) ∪ {φ.not}) ∪ {φ}) :=
    Context.valid_union hΓ₂ (Context.valid_singleton hφ)
  have hφ_in_3 : ClassicalND (((∅ ∪ {p}) ∪ {φ.not}) ∪ {φ}) φ ClassicalLabel.I :=
    ND.init hΓ₃ (Finset.mem_union_right _ (Finset.mem_singleton_self φ))
  have hnφ_in_3 : ClassicalND (((∅ ∪ {p}) ∪ {φ.not}) ∪ {φ}) φ.not ClassicalLabel.I :=
    ND.init hΓ₃ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hψ_3 : ClassicalND (((∅ ∪ {p}) ∪ {φ.not}) ∪ {φ}) ψ ClassicalLabel.I :=
    ND.falseE (ND.negE hφ_in_3 hnφ_in_3) hψ
  have himp : ClassicalND ((∅ ∪ {p}) ∪ {φ.not}) (φ.imp ψ) ClassicalLabel.I := ND.impI hψ_3
  have hp_2 : ClassicalND ((∅ ∪ {p}) ∪ {φ.not}) p ClassicalLabel.I :=
    ND.init hΓ₂ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self p)))
  have hφ_2 : ClassicalND ((∅ ∪ {p}) ∪ {φ.not}) φ ClassicalLabel.I := ND.impE hp_2 himp
  have hnφ_2 : ClassicalND ((∅ ∪ {p}) ∪ {φ.not}) φ.not ClassicalLabel.I :=
    ND.init hΓ₂ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  exact ND.impI (raa (ND.negE hφ_2 hnφ_2))

/-- Classical existence in `{I, C}` (`main.tex:1174-1178`):
if `Γ ∪ {∀ x:τ. ¬(φ x)} ⊢ ⊥ : ℓ` (with `x:τ ∉ fv(Γ)`), then `Γ ⊢ ∃ x:τ. φ x : C`. -/
theorem exists_of_not_forall {Γ : Context} {φ : Term} {x : ℕ} {τ : PreType}
    {ℓ : ClassicalLabel}
    (h : ClassicalND (Γ ∪ {Term.all x τ (Term.app φ (Term.var x τ)).not}) Term.bot ℓ)
    (hxΓ : ⟨x, τ⟩ ∉ Context.fv Γ) :
    ClassicalND Γ (Term.ex x τ (Term.app φ (Term.var x τ))) ClassicalLabel.C := by
  have hΓall : Context.Valid (Γ ∪ {Term.all x τ (Term.app φ (Term.var x τ)).not}) :=
    ND.context_valid wellFormedAx_classical h
  have hΓ : Context.Valid Γ := Context.valid_of_valid_union_singleton hΓall
  obtain ⟨hnapp, hτ⟩ := HasType.all_inv (Context.hasType_of_valid_union_singleton hΓall)
  have happ : HasType (Term.app φ (Term.var x τ)) .prop := HasType.not_inv hnapp
  have hex : HasType (Term.ex x τ (Term.app φ (Term.var x τ))) .prop := HasType.ex happ hτ
  have hΓnex : Context.Valid (Γ ∪ {(Term.ex x τ (Term.app φ (Term.var x τ))).not}) :=
    Context.valid_union hΓ (Context.valid_singleton (HasType.not hex))
  have hΓnex_app : Context.Valid
      ((Γ ∪ {(Term.ex x τ (Term.app φ (Term.var x τ))).not}) ∪ {Term.app φ (Term.var x τ)}) :=
    Context.valid_union hΓnex (Context.valid_singleton happ)
  -- From `Γ ∪ {¬∃ x. φ x}`, derive `∀ x. ¬(φ x)` constructively in `I`.
  have happ_here : ClassicalND
      ((Γ ∪ {(Term.ex x τ (Term.app φ (Term.var x τ))).not}) ∪ {Term.app φ (Term.var x τ)})
      (Term.app φ (Term.var x τ)) ClassicalLabel.I :=
    ND.init hΓnex_app (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hex_here : ClassicalND
      ((Γ ∪ {(Term.ex x τ (Term.app φ (Term.var x τ))).not}) ∪ {Term.app φ (Term.var x τ)})
      (Term.ex x τ (Term.app φ (Term.var x τ))) ClassicalLabel.I :=
    ND.exI (r := Term.var x τ) (by simpa using happ_here) (HasType.var hτ)
  have hnex_here : ClassicalND
      ((Γ ∪ {(Term.ex x τ (Term.app φ (Term.var x τ))).not}) ∪ {Term.app φ (Term.var x τ)})
      (Term.ex x τ (Term.app φ (Term.var x τ))).not ClassicalLabel.I :=
    ND.init hΓnex_app
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hnapp_d : ClassicalND
      (Γ ∪ {(Term.ex x τ (Term.app φ (Term.var x τ))).not})
      (Term.app φ (Term.var x τ)).not ClassicalLabel.I :=
    ND.negI (ND.negE hex_here hnex_here)
  have hx_not_fv : ⟨x, τ⟩ ∉ Context.fv (Γ ∪ {(Term.ex x τ (Term.app φ (Term.var x τ))).not}) := by
    simp only [Context.fv_union, Context.fv_singleton, Term.fv_not, Term.fv_ex, Finset.mem_union,
      Finset.mem_erase, not_or, not_and]
    exact ⟨hxΓ, fun hne => absurd rfl hne⟩
  have hall_d : ClassicalND
      (Γ ∪ {(Term.ex x τ (Term.app φ (Term.var x τ))).not})
      (Term.all x τ (Term.app φ (Term.var x τ)).not) ClassicalLabel.I :=
    ND.allI hnapp_d hτ hx_not_fv
  -- Weaken `h` by `¬∃ x. φ x`, lift `hall_d`, and apply `cut_same`.
  have hwk : ClassicalND
      ((Γ ∪ {(Term.ex x τ (Term.app φ (Term.var x τ))).not}) ∪
        {Term.all x τ (Term.app φ (Term.var x τ)).not})
      Term.bot ClassicalLabel.C := by
    refine ND.weaken (ND.lift h (classical_le_c ℓ)) ?_
      (Context.valid_union hΓnex (Context.valid_singleton (HasType.all hnapp hτ)))
    intro χ hχ
    simp only [Finset.mem_union, Finset.mem_singleton] at hχ ⊢
    tauto
  have hbot : ClassicalND (Γ ∪ {(Term.ex x τ (Term.app φ (Term.var x τ))).not})
      Term.bot ClassicalLabel.C :=
    ND.cut_same (ND.lift hall_d classical_i_le_c) hwk
  exact raa hbot

end ClassicalND

/-! ### Full pluralistic `{I, W, C, Ch}` extension (`main.tex:993-1046`) -/

/-- The Axiom of Choice schema `(∀ x:τ₁. ∃ y:τ₂. P x y) ⟶ (∃ f:τ₁→τ₂. ∀ x:τ₁. P x (f x))`
(`main.tex:1028`). -/
@[expose] def choiceFormula (x y f : ℕ) (τ₁ τ₂ : PreType) (P : Term) : Term :=
  Term.imp
    (Term.all x τ₁ (Term.ex y τ₂ (Term.app (Term.app P (Term.var x τ₁)) (Term.var y τ₂))))
    (Term.ex f (τ₁.arrow τ₂)
      (Term.all x τ₁
        (Term.app (Term.app P (Term.var x τ₁))
          (Term.app (Term.var f (τ₁.arrow τ₂)) (Term.var x τ₁)))))

/-- Typing witness for `choiceFormula`. -/
theorem hasType_choiceFormula {x y f : ℕ} {τ₁ τ₂ : PreType} {P : Term}
    (hP : HasType P (τ₁.arrow (τ₂.arrow .prop))) :
    HasType (choiceFormula x y f τ₁ τ₂ P) .prop := by
  have hkP := hP.implies_kinding
  have hτ₁ : HasKind τ₁ .star := (HasKind.arrow_inv hkP).2.1
  have hτ₂ : HasKind τ₂ .star := (HasKind.arrow_inv (HasKind.arrow_inv hkP).2.2).2.1
  have hτ₁₂ : HasKind (τ₁.arrow τ₂) .star := HasKind.arrow hτ₁ hτ₂
  have hPxy : HasType (Term.app (Term.app P (Term.var x τ₁)) (Term.var y τ₂)) .prop :=
    HasType.app (HasType.app hP (HasType.var hτ₁)) (HasType.var hτ₂)
  have hPxfx : HasType
      (Term.app (Term.app P (Term.var x τ₁))
        (Term.app (Term.var f (τ₁.arrow τ₂)) (Term.var x τ₁))) .prop :=
    HasType.app (HasType.app hP (HasType.var hτ₁))
      (HasType.app (HasType.var hτ₁₂) (HasType.var hτ₁))
  exact HasType.imp
    (HasType.all (HasType.ex hPxy hτ₂) hτ₁)
    (HasType.ex (HasType.all hPxfx hτ₁) hτ₁₂)

/-- Foundational axioms for `{I, W, C, Ch}`: Excluded Middle (`C`), Weak Excluded Middle (`W`,
`main.tex:1014-1021`), and Axiom of Choice (`Ch`, `main.tex:1023-1030`). -/
inductive PluralAx : Context → Term → PluralLabel → Prop
  | lem {Γ : Context} {φ : Term} :
      Context.Valid Γ → HasType φ .prop →
      PluralAx Γ (φ.or φ.not) PluralLabel.C
  | wem {Γ : Context} {φ : Term} :
      Context.Valid Γ → HasType φ .prop →
      PluralAx Γ (φ.not.or φ.not.not) PluralLabel.W
  | choice {Γ : Context} {P : Term} {x y f : ℕ} {τ₁ τ₂ : PreType} :
      Context.Valid Γ →
      HasType P (τ₁.arrow (τ₂.arrow .prop)) →
      ⟨x, τ₁⟩ ∉ P.fv →
      ⟨y, τ₂⟩ ∉ P.fv →
      ⟨f, τ₁.arrow τ₂⟩ ∉ P.fv →
      (⟨x, τ₁⟩ : TermVar) ≠ ⟨y, τ₂⟩ →
      PluralAx Γ (choiceFormula x y f τ₁ τ₂ P) PluralLabel.Ch

/-- `PluralAx` is well-formed. -/
theorem wellFormedAx_plural : WellFormedAx (TaintExpr.algebra PluralAtom) PluralAx := by
  rw [wellFormedAx_iff]
  intro Γ φ ℓ h
  cases h with
  | lem hΓ hφ => exact ⟨hΓ, HasType.or hφ (HasType.not hφ), trivial⟩
  | wem hΓ hφ => exact ⟨hΓ, HasType.or (HasType.not hφ) (HasType.not (HasType.not hφ)), trivial⟩
  | choice hΓ hP _ _ _ _ => exact ⟨hΓ, hasType_choiceFormula hP, trivial⟩

/-- Natural Deduction for the pluralistic `{I, W, C, Ch}` logic (`main.tex:993-1031`). -/
abbrev PluralND : Context → Term → PluralLabel → Prop :=
  ND (TaintExpr.algebra PluralAtom) PluralEq PluralAx

/-! ### Lemma `lemm.unwinding` (`main.tex:1226-1229`) -/

/-- The universal Excluded Middle sentence `∀ φ:Prop. φ ∨ ¬φ` (`main.tex:1228`). -/
def emFormula : Term :=
  Term.all 0 .prop ((Term.var 0 .prop).or (Term.var 0 .prop).not)

/-- `emFormula` is independent of the bound variable name by `α`-equivalence. -/
theorem emFormula_eq (x : ℕ) :
    Term.all x .prop ((Term.var x .prop).or (Term.var x .prop).not) = emFormula := by
  by_cases hx : x = 0
  · subst hx; rfl
  · have hne : (⟨0, PreType.prop⟩ : TermVar) ≠ ⟨x, PreType.prop⟩ :=
      fun h => hx (congrArg TermVar.name h).symm
    have hnotmem : (⟨0, PreType.prop⟩ : TermVar) ∉
        ((Term.var x .prop).or (Term.var x .prop).not).fv := by
      simp [hne]
    rw [Term.all_alpha (y := 0) hnotmem]
    simp [emFormula]

@[simp]
theorem emFormula_fv : emFormula.fv = ∅ := by
  simp [emFormula]

@[simp]
theorem emFormula_ftv : emFormula.ftv = ∅ := by
  simp [emFormula]

theorem emFormula_hasType : HasType emFormula .prop :=
  HasType.all (HasType.or (HasType.var HasKind.prop) (HasType.not (HasType.var HasKind.prop)))
    HasKind.prop

@[simp]
theorem emFormula_subst (v : TermVar) (r : Term) : emFormula.subst v r = emFormula :=
  Term.subst_of_notMem_fv (by simp)

@[simp]
theorem emFormula_typeSubst (β : ℕ) (τ : PreType) : emFormula.typeSubst β τ = emFormula :=
  Term.typeSubst_of_notMem_ftv (by simp)

/-- Instantiating `emFormula` from context `Γ ∪ {emFormula}` yields `φ ∨ ¬φ` purely in `I`. -/
private theorem coreND_em_inst {α : Type u} {A : TaintAlgebra α} {extraEq : α → α → Prop}
    {Γ : Context} {φ : Term} (hΓ : Context.Valid Γ) (hφ : HasType φ .prop) :
    CoreND A extraEq (Γ ∪ {emFormula}) (φ.or φ.not) A.base := by
  have hvalid : Context.Valid (Γ ∪ {emFormula}) :=
    Context.valid_union hΓ (Context.valid_singleton emFormula_hasType)
  have hall : CoreND A extraEq (Γ ∪ {emFormula}) emFormula A.base :=
    ND.init hvalid (Finset.mem_union_right _ (Finset.mem_singleton_self emFormula))
  have hinst := ND.allE hall hφ
  simpa using hinst

private theorem union_singleton_comm (Γ : Context) (φ ψ : Term) :
    (Γ ∪ {φ}) ∪ {ψ} = (Γ ∪ {ψ}) ∪ {φ} := by
  ext χ
  simp only [Finset.mem_union, Finset.mem_singleton]
  tauto

/-- Generic unwinding induction: any derivation whose axioms unwind into `Γ ∪ {emFormula} ⊢ φ : I`
unwinds as a whole into `CoreND` at label `I`. -/
private theorem unwind_aux {α : Type u} {A : TaintAlgebra α} {extraEq : α → α → Prop}
    {extraAx : Context → Term → α → Prop} {P : α → Prop}
    (hP_down : ∀ {ℓ ℓ'}, TaintLe A extraEq ℓ ℓ' → P ℓ' → P ℓ)
    (hAx : ∀ {Γ φ ℓ}, extraAx Γ φ ℓ → P ℓ → CoreND A extraEq (Γ ∪ {emFormula}) φ A.base)
    {Γ : Context} {ψ : Term} {ℓ : α}
    (h : ND A extraEq extraAx Γ ψ ℓ) (hP : P ℓ) :
    CoreND A extraEq (Γ ∪ {emFormula}) ψ A.base := by
  induction h with
  | init hΓ hmem =>
    exact ND.init (Context.valid_union hΓ (Context.valid_singleton emFormula_hasType))
      (Finset.mem_union_left _ hmem)
  | trueI hΓ =>
    exact ND.trueI (Context.valid_union hΓ (Context.valid_singleton emFormula_hasType))
  | falseE _ hφ ih => exact ND.falseE (ih hP) hφ
  | lift _ hle ih => exact ih (hP_down hle hP)
  | refl hΓ hr =>
    exact ND.refl (Context.valid_union hΓ (Context.valid_singleton emFormula_hasType)) hr
  | sym _ ih => exact ND.sym (ih hP)
  | trans _ _ ih₁ ih₂ => exact ND.trans (ih₁ hP) (ih₂ hP)
  | lamCong _ hτ hfv ih =>
    refine ND.lamCong (ih hP) hτ ?_
    simp [hfv]
  | appCong _ _ hfr ih₁ ih₂ => exact ND.appCong (ih₁ hP) (ih₂ hP) hfr
  | @subst Γ₀ φ₀ r₀ x₀ τ₀ ℓ₀ _ hr ih =>
    have hstep := ND.subst (ih hP) hr (x := x₀)
    simpa [Context.subst_union, Context.subst_singleton] using hstep
  | beta hΓ hlam hs =>
    exact ND.beta (Context.valid_union hΓ (Context.valid_singleton emFormula_hasType)) hlam hs
  | @tySubst Γ₀ φ₀ β₀ τ₀ ℓ₀ _ hτ ih =>
    have hstep := ND.tySubst (ih hP) hτ (β := β₀)
    simpa [Context.typeSubst_union, Context.typeSubst_singleton] using hstep
  | eta hΓ hlam hfv =>
    exact ND.eta (Context.valid_union hΓ (Context.valid_singleton emFormula_hasType)) hlam hfv
  | @negI Γ₀ φ₀ ℓ₀ _ ih =>
    exact ND.negI (union_singleton_comm Γ₀ φ₀ emFormula ▸ ih hP)
  | negE _ _ ih₁ ih₂ => exact ND.negE (ih₁ hP) (ih₂ hP)
  | iffE1 _ _ ih₁ ih₂ => exact ND.iffE1 (ih₁ hP) (ih₂ hP)
  | @wk Γ₀ φ₀ ψ₀ ℓ₀ _ hψ ih =>
    exact union_singleton_comm Γ₀ emFormula ψ₀ ▸ ND.wk (ih hP) hψ
  | iffE2 _ _ ih₁ ih₂ => exact ND.iffE2 (ih₁ hP) (ih₂ hP)
  | @iffI Γ₀ φ₀ ψ₀ ℓ₀ _ _ ih₁ ih₂ =>
    exact ND.iffI
      (union_singleton_comm Γ₀ ψ₀ emFormula ▸ ih₁ hP)
      (union_singleton_comm Γ₀ φ₀ emFormula ▸ ih₂ hP)
  | conjI _ _ ih₁ ih₂ => exact ND.conjI (ih₁ hP) (ih₂ hP)
  | conjE1 _ ih => exact ND.conjE1 (ih hP)
  | conjE2 _ ih => exact ND.conjE2 (ih hP)
  | disjI1 _ hψ ih => exact ND.disjI1 (ih hP) hψ
  | @disjE Γ₀ φ₀ ψ₀ ξ₀ ℓ₀ _ _ _ ih₁ ih₂ ih₃ =>
    exact ND.disjE (ih₁ hP)
      (union_singleton_comm Γ₀ φ₀ emFormula ▸ ih₂ hP)
      (union_singleton_comm Γ₀ ψ₀ emFormula ▸ ih₃ hP)
  | disjI2 _ hφ ih => exact ND.disjI2 (ih hP) hφ
  | @impI Γ₀ φ₀ ψ₀ ℓ₀ _ ih =>
    exact ND.impI (union_singleton_comm Γ₀ φ₀ emFormula ▸ ih hP)
  | impE _ _ ih₁ ih₂ => exact ND.impE (ih₁ hP) (ih₂ hP)
  | allE _ hr ih => exact ND.allE (ih hP) hr
  | allI _ hτ hfv ih =>
    refine ND.allI (ih hP) hτ ?_
    simp [hfv]
  | exI _ hr ih => exact ND.exI (ih hP) hr
  | @exE Γ₀ φ₀ ψ₀ x₀ y₀ τ₀ ℓ₀ _ _ hfv ih₁ ih₂ =>
    refine ND.exE (ih₁ hP) (union_singleton_comm Γ₀ _ emFormula ▸ ih₂ hP) ?_
    simpa using hfv
  | ax hax => exact hAx hax hP

/-- Strong form of `lemm.unwinding` (`main.tex:1226-1229`) for `{I, C}`:
any derivation `Γ ⊢ ψ : ℓ` in `ClassicalND` unwinds to a pure `CoreND` derivation of
`Γ ⊢ (∀ φ. φ ∨ ¬φ) ⟶ ψ : I` without using `(Nlem)`. -/
theorem unwinding_classical_to_core {Γ : Context} {ψ : Term} {ℓ : ClassicalLabel}
    (h : ClassicalND Γ ψ ℓ) :
    CoreND (TaintExpr.algebra Unit) ClassicalEq Γ (emFormula.imp ψ) ClassicalLabel.I := by
  refine ND.impI (unwind_aux (P := fun _ => True) (fun _ _ => trivial) ?_ h trivial)
  intro Γ₀ φ₀ ℓ₀ hax _
  cases hax with
  | lem hΓ hφ => exact coreND_em_inst hΓ hφ

/-- `lemm.unwinding` (`main.tex:1226-1229`) in `{I, C}`:
if `Γ ⊢ ψ : C`, then `Γ ⊢ (∀ φ. φ ∨ ¬φ) ⟶ ψ : I`. -/
theorem unwinding_classical {Γ : Context} {ψ : Term}
    (h : ClassicalND Γ ψ ClassicalLabel.C) :
    ClassicalND Γ (emFormula.imp ψ) ClassicalLabel.I :=
  ND.mono (fun _ _ h => h) (fun _ _ _ h => False.elim (not_coreAx h))
    (unwinding_classical_to_core h)

/-- Strong form of `lemm.unwinding` (`main.tex:1226-1229`) for the full pluralistic system
`{I, W, C, Ch}`: any derivation `Γ ⊢ ψ : ℓ` with `⊢ ℓ ≤ C` unwinds to a pure `CoreND` derivation
of `Γ ⊢ (∀ φ. φ ∨ ¬φ) ⟶ ψ : I` (showing that Choice cannot occur in a derivation bounded by `C`,
and Weak Excluded Middle unwinds directly from Excluded Middle). -/
theorem unwinding_plural_to_core {Γ : Context} {ψ : Term} {ℓ : PluralLabel}
    (h : PluralND Γ ψ ℓ)
    (hℓ : TaintLe (TaintExpr.algebra PluralAtom) PluralEq ℓ PluralLabel.C) :
    CoreND (TaintExpr.algebra PluralAtom) PluralEq Γ (emFormula.imp ψ) PluralLabel.I := by
  have hℓ2 : evalPlural ℓ ≤ 2 := by
    simpa [evalPlural_C] using evalPlural_le_of_taintLe hℓ
  refine ND.impI (unwind_aux (P := fun l => evalPlural l ≤ 2)
    (fun hle hle2 => le_trans (evalPlural_le_of_taintLe hle) hle2)
    ?_ h hℓ2)
  intro Γ₀ φ₀ ℓ₀ hax hrank
  cases hax with
  | lem hΓ hφ => exact coreND_em_inst hΓ hφ
  | wem hΓ hφ => exact coreND_em_inst hΓ (HasType.not hφ)
  | choice _ _ _ _ _ _ =>
    rw [evalPlural_Ch] at hrank
    omega

/-- `lemm.unwinding` (`main.tex:1226-1229`) in `{I, W, C, Ch}`:
if `Γ ⊢ ψ : C`, then `Γ ⊢ (∀ φ. φ ∨ ¬φ) ⟶ ψ : I`. -/
theorem unwinding_plural {Γ : Context} {ψ : Term}
    (h : PluralND Γ ψ PluralLabel.C) :
    PluralND Γ (emFormula.imp ψ) PluralLabel.I :=
  ND.mono (fun _ _ h => h) (fun _ _ _ h => False.elim (not_coreAx h))
    (unwinding_plural_to_core h (TaintLe.refl trivial))

/-! ### Section 3 set-theory constructions and derived rules (`main.tex:1068-1123`) -/

namespace Term

/-- Empty set `∅ : Set τ` defined as `λ x:τ. ⊥` (`main.tex:1073`). -/
def setEmpty (τ : PreType) : Term := Term.lam 0 τ Term.bot

/-- Universal set `UNIV : Set τ` defined as `λ x:τ. ⊤` (`main.tex:1074`). -/
def setUniv (τ : PreType) : Term := Term.lam 0 τ Term.top

/-- Set union `S ∪ T` defined as `λ x:τ. S x ∨ T x` with `x` chosen fresh (`main.tex:1075`). -/
def setUnion (τ : PreType) (S T : Term) : Term :=
  let x := Cslib.HasFresh.fresh ((S.fv ∪ T.fv).image TermVar.name)
  Term.lam x τ ((Term.app S (Term.var x τ)).or (Term.app T (Term.var x τ)))

/-- Set complement `cmpl : Set τ → Set τ` defined as `λ S:(τ→Prop). λ x:τ. ¬(S x)`
(`main.tex:1076`). -/
def setCmpl (τ : PreType) : Term :=
  Term.lam 0 (τ.arrow .prop)
    (Term.lam 1 τ (Term.app (Term.var 0 (τ.arrow .prop)) (Term.var 1 τ)).not)

/-- Identity function `id : τ → τ` defined as `λ x:τ. x` (`main.tex:1103`). -/
def idTerm (τ : PreType) : Term := Term.lam 0 τ (Term.var 0 τ)

/-- Function composition `f ∘ g` of type `τ₁ → τ₃` defined as `λ x:τ₁. g (f x)` with `x` fresh
(`main.tex:1103`). -/
def comp (τ₁ : PreType) (f g : Term) : Term :=
  let x := Cslib.HasFresh.fresh ((f.fv ∪ g.fv).image TermVar.name)
  Term.lam x τ₁ (Term.app g (Term.app f (Term.var x τ₁)))

theorem setUnion_eq_of_fresh {τ : PreType} {S T : Term} {x : ℕ}
    (hS : ⟨x, τ⟩ ∉ S.fv) (hT : ⟨x, τ⟩ ∉ T.fv) :
    setUnion τ S T = Term.lam x τ ((Term.app S (Term.var x τ)).or (Term.app T (Term.var x τ))) := by
  unfold setUnion
  set y := Cslib.HasFresh.fresh ((S.fv ∪ T.fv).image TermVar.name)
  have hy : y ∉ (S.fv ∪ T.fv).image TermVar.name := Cslib.HasFresh.fresh_notMem _
  simp only [Finset.mem_image, Finset.mem_union, not_exists, not_and] at hy
  have hyS : ⟨y, τ⟩ ∉ S.fv := fun h => hy ⟨y, τ⟩ (Or.inl h) rfl
  have hyT : ⟨y, τ⟩ ∉ T.fv := fun h => hy ⟨y, τ⟩ (Or.inr h) rfl
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hxnot : ⟨x, τ⟩ ∉ ((Term.app S (Term.var y τ)).or (Term.app T (Term.var y τ))).fv := by
      simp only [Term.fv_or, Term.fv_app, Term.fv_var, Finset.mem_union, Finset.mem_singleton,
        not_or]
      have hne : (⟨x, τ⟩ : TermVar) ≠ ⟨y, τ⟩ := fun h => hxy (congrArg TermVar.name h)
      exact ⟨⟨hS, hne⟩, ⟨hT, hne⟩⟩
    rw [Term.lam_alpha (y := x) hxnot]
    simp [Term.subst_of_notMem_fv hyS, Term.subst_of_notMem_fv hyT]

theorem comp_eq_of_fresh {τ₁ : PreType} {f g : Term} {x : ℕ}
    (hf : ⟨x, τ₁⟩ ∉ f.fv) (hg : ⟨x, τ₁⟩ ∉ g.fv) :
    comp τ₁ f g = Term.lam x τ₁ (Term.app g (Term.app f (Term.var x τ₁))) := by
  unfold comp
  set y := Cslib.HasFresh.fresh ((f.fv ∪ g.fv).image TermVar.name)
  have hy : y ∉ (f.fv ∪ g.fv).image TermVar.name := Cslib.HasFresh.fresh_notMem _
  simp only [Finset.mem_image, Finset.mem_union, not_exists, not_and] at hy
  have hyf : ⟨y, τ₁⟩ ∉ f.fv := fun h => hy ⟨y, τ₁⟩ (Or.inl h) rfl
  have hyg : ⟨y, τ₁⟩ ∉ g.fv := fun h => hy ⟨y, τ₁⟩ (Or.inr h) rfl
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hxnot : ⟨x, τ₁⟩ ∉ (Term.app g (Term.app f (Term.var y τ₁))).fv := by
      simp only [Term.fv_app, Term.fv_var, Finset.mem_union, Finset.mem_singleton, not_or]
      have hne : (⟨x, τ₁⟩ : TermVar) ≠ ⟨y, τ₁⟩ := fun h => hxy (congrArg TermVar.name h)
      exact ⟨hg, ⟨hf, hne⟩⟩
    rw [Term.lam_alpha (y := x) hxnot]
    simp [Term.subst_of_notMem_fv hyf, Term.subst_of_notMem_fv hyg]

end Term

/-- Constructive commutativity of set union in world `I` (`main.tex:1081-1087`):
`Γ ⊢ S ∪ T = T ∪ S : I`. -/
theorem setUnion_comm_I {α : Type u} {A : TaintAlgebra α} {extraEq : α → α → Prop}
    {Γ : Context} {S T : Term} {τ : PreType}
    (hΓ : Context.Valid Γ) (hS : HasType S (τ.arrow .prop)) (hT : HasType T (τ.arrow .prop)) :
    CoreND A extraEq Γ (Term.eq (τ.arrow .prop) (Term.setUnion τ S T) (Term.setUnion τ T S))
      A.base := by
  have hτ : HasKind τ .star := (HasKind.arrow_inv hS.implies_kinding).2.1
  set x := Cslib.HasFresh.fresh ((Context.fv Γ ∪ S.fv ∪ T.fv).image TermVar.name)
  have hx : x ∉ (Context.fv Γ ∪ S.fv ∪ T.fv).image TermVar.name := Cslib.HasFresh.fresh_notMem _
  simp only [Finset.mem_image, Finset.mem_union, not_exists, not_and] at hx
  have hxΓ : ⟨x, τ⟩ ∉ Context.fv Γ := fun h => hx ⟨x, τ⟩ (Or.inl (Or.inl h)) rfl
  have hxS : ⟨x, τ⟩ ∉ S.fv := fun h => hx ⟨x, τ⟩ (Or.inl (Or.inr h)) rfl
  have hxT : ⟨x, τ⟩ ∉ T.fv := fun h => hx ⟨x, τ⟩ (Or.inr h) rfl
  rw [Term.setUnion_eq_of_fresh hxS hxT, Term.setUnion_eq_of_fresh hxT hxS]
  have hSx : HasType (Term.app S (Term.var x τ)) .prop := HasType.app hS (HasType.var hτ)
  have hTx : HasType (Term.app T (Term.var x τ)) .prop := HasType.app hT (HasType.var hτ)
  have hST : HasType ((Term.app S (Term.var x τ)).or (Term.app T (Term.var x τ))) .prop :=
    HasType.or hSx hTx
  have hTS : HasType ((Term.app T (Term.var x τ)).or (Term.app S (Term.var x τ))) .prop :=
    HasType.or hTx hSx
  have hdir1 : CoreND A extraEq
      (Γ ∪ {(Term.app T (Term.var x τ)).or (Term.app S (Term.var x τ))})
      ((Term.app S (Term.var x τ)).or (Term.app T (Term.var x τ))) A.base := by
    have hV := Context.valid_union hΓ (Context.valid_singleton hTS)
    refine ND.disjE (ND.init hV (Finset.mem_union_right _ (Finset.mem_singleton_self _))) ?_ ?_
    · exact ND.disjI2 (ND.init (Context.valid_union hV (Context.valid_singleton hTx))
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))) hSx
    · exact ND.disjI1 (ND.init (Context.valid_union hV (Context.valid_singleton hSx))
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))) hTx
  have hdir2 : CoreND A extraEq
      (Γ ∪ {(Term.app S (Term.var x τ)).or (Term.app T (Term.var x τ))})
      ((Term.app T (Term.var x τ)).or (Term.app S (Term.var x τ))) A.base := by
    have hV := Context.valid_union hΓ (Context.valid_singleton hST)
    refine ND.disjE (ND.init hV (Finset.mem_union_right _ (Finset.mem_singleton_self _))) ?_ ?_
    · exact ND.disjI2 (ND.init (Context.valid_union hV (Context.valid_singleton hSx))
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))) hTx
    · exact ND.disjI1 (ND.init (Context.valid_union hV (Context.valid_singleton hTx))
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))) hSx
  have hiff : CoreND A extraEq Γ
      (((Term.app S (Term.var x τ)).or (Term.app T (Term.var x τ))).iff
        ((Term.app T (Term.var x τ)).or (Term.app S (Term.var x τ)))) A.base :=
    ND.iffI hdir1 hdir2
  exact ND.lamCong (Term.iff_eq_eq _ _ ▸ hiff) hτ hxΓ

/-- Constructive complement of the empty set in world `I` (`main.tex:1089-1093`):
`Γ ⊢ cmpl ∅ = UNIV : I`. -/
theorem setCmpl_empty_I {α : Type u} {A : TaintAlgebra α} {extraEq : α → α → Prop}
    {Γ : Context} {τ : PreType} (hΓ : Context.Valid Γ) (hτ : HasKind τ .star) :
    CoreND A extraEq Γ
      (Term.eq (τ.arrow .prop) (Term.app (Term.setCmpl τ) (Term.setEmpty τ)) (Term.setUniv τ))
      A.base := by
  have hSτ : HasKind (τ.arrow .prop) .star := HasKind.arrow hτ HasKind.prop
  have hEmpty : HasType (Term.setEmpty τ) (τ.arrow .prop) := HasType.lam HasType.bot hτ
  have hCmpl : HasType (Term.setCmpl τ) ((τ.arrow .prop).arrow (τ.arrow .prop)) :=
    HasType.lam (HasType.lam (HasType.not (HasType.app (HasType.var hSτ) (HasType.var hτ))) hτ) hSτ
  have hbeta₁ : CoreND A extraEq Γ
      (Term.eq (τ.arrow .prop)
        (Term.app (Term.setCmpl τ) (Term.setEmpty τ))
        (Term.lam 1 τ (Term.app (Term.setEmpty τ) (Term.var 1 τ)).not)) A.base := by
    have h := ND.beta (A := A) (extraEq := extraEq) (extraAx := CoreAx) hΓ hCmpl hEmpty
    have hsub :
        (Term.lam 1 τ (Term.app (Term.var 0 (τ.arrow .prop)) (Term.var 1 τ)).not).subst
          ⟨0, τ.arrow .prop⟩ (Term.setEmpty τ) =
        Term.lam 1 τ (Term.app (Term.setEmpty τ) (Term.var 1 τ)).not := by
      rw [Term.subst_lam_of_ne]
      · simp
      · intro heq
        have h10 : (1 : ℕ) = 0 := congrArg TermVar.name heq
        cases h10
      · simp [Term.setEmpty]
    simpa [Term.setCmpl, hsub] using h
  -- Show `(λ 1:τ. ¬(∅ 1)) = (λ 0:τ. ⊤)` by extensionality on fresh `x`.
  set x := Cslib.HasFresh.fresh (Context.fv Γ |>.image TermVar.name)
  have hxΓ : ⟨x, τ⟩ ∉ Context.fv Γ := by
    have hx := Cslib.HasFresh.fresh_notMem ((Context.fv Γ).image TermVar.name)
    simp only [Finset.mem_image, not_exists, not_and] at hx
    exact fun h => hx ⟨x, τ⟩ h rfl
  have hbeta₂ : CoreND A extraEq Γ
      (Term.eq .prop (Term.app (Term.setEmpty τ) (Term.var x τ)) Term.bot) A.base := by
    have h := ND.beta (A := A) (extraEq := extraEq) (extraAx := CoreAx)
      hΓ hEmpty (HasType.var (x := x) hτ)
    simpa [Term.setEmpty] using h
  have hnot_bot : CoreND A extraEq Γ (Term.app (Term.setEmpty τ) (Term.var x τ)).not A.base := by
    refine ND.negI ?_
    have hV := Context.valid_union hΓ
      (Context.valid_singleton (HasType.app hEmpty (HasType.var (x := x) hτ)))
    have hwk := ND.wk hbeta₂ (HasType.app hEmpty (HasType.var (x := x) hτ))
    exact ND.iffE1 (Term.iff_eq_eq _ _ ▸ hwk)
      (ND.init hV (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hiff : CoreND A extraEq Γ
      ((Term.app (Term.setEmpty τ) (Term.var x τ)).not.iff Term.top) A.base :=
    ND.iffI (ND.wk hnot_bot HasType.top)
      (ND.trueI (Context.valid_union hΓ
        (Context.valid_singleton (HasType.not (HasType.app hEmpty (HasType.var hτ))))))
  have hlam : CoreND A extraEq Γ
      (Term.eq (τ.arrow .prop)
        (Term.lam x τ (Term.app (Term.setEmpty τ) (Term.var x τ)).not)
        (Term.lam x τ Term.top)) A.base :=
    ND.lamCong (Term.iff_eq_eq _ _ ▸ hiff) hτ hxΓ
  have hα₁ : Term.lam 1 τ (Term.app (Term.setEmpty τ) (Term.var 1 τ)).not =
      Term.lam x τ (Term.app (Term.setEmpty τ) (Term.var x τ)).not := by
    by_cases hx1 : x = 1
    · rw [hx1]
    · have hnot : ⟨x, τ⟩ ∉ (Term.app (Term.setEmpty τ) (Term.var 1 τ)).not.fv := by
        simp only [Term.fv_not, Term.fv_app, Term.fv_var, Term.setEmpty, Term.fv_lam, Term.fv_bot,
          Finset.erase_empty, Finset.empty_union, Finset.mem_singleton]
        intro h
        exact hx1 (congrArg TermVar.name h)
      rw [Term.lam_alpha (y := x) hnot]
      have hemp_sub : (Term.setEmpty τ).subst ⟨1, τ⟩ (Term.var x τ) = Term.setEmpty τ :=
        Term.subst_of_notMem_fv (by simp [Term.setEmpty])
      simp [hemp_sub]
  have hα₂ : Term.lam x τ Term.top = Term.setUniv τ := by
    change Term.lam x τ Term.top = Term.lam 0 τ Term.top
    rw [Term.lam_alpha (y := 0) (by simp)]
    simp
  rw [← hα₁, hα₂] at hlam
  exact ND.trans hbeta₁ hlam

/-- Classical double complement identity in world `C` (`main.tex:1095-1100`, `†`):
`Γ ⊢ cmpl ∘ cmpl = id : C`. -/
theorem setCmpl_comp_setCmpl_C {Γ : Context} {τ : PreType}
    (hΓ : Context.Valid Γ) (hτ : HasKind τ .star) :
    ClassicalND Γ
      (Term.eq ((τ.arrow .prop).arrow (τ.arrow .prop))
        (Term.comp (τ.arrow .prop) (Term.setCmpl τ) (Term.setCmpl τ))
        (Term.idTerm (τ.arrow .prop)))
      ClassicalLabel.C := by
  set σ : PreType := τ.arrow .prop
  have hσ : HasKind σ .star := HasKind.arrow hτ HasKind.prop
  have hCmpl : HasType (Term.setCmpl τ) (σ.arrow σ) :=
    HasType.lam (HasType.lam (HasType.not (HasType.app (HasType.var hσ) (HasType.var hτ))) hτ) hσ
  have hCmpl_fv : (Term.setCmpl τ).fv = ∅ := by
    ext v
    simp only [Term.setCmpl, Term.fv_lam, Term.fv_not, Term.fv_app, Term.fv_var,
      Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    tauto
  set s := Cslib.HasFresh.fresh ((Context.fv Γ).image TermVar.name)
  have hsΓ : ⟨s, σ⟩ ∉ Context.fv Γ := by
    have hs := Cslib.HasFresh.fresh_notMem ((Context.fv Γ).image TermVar.name)
    simp only [Finset.mem_image, not_exists, not_and] at hs
    exact fun h => hs ⟨s, σ⟩ h rfl
  have hcomp_eq : Term.comp σ (Term.setCmpl τ) (Term.setCmpl τ) =
      Term.lam s σ (Term.app (Term.setCmpl τ) (Term.app (Term.setCmpl τ) (Term.var s σ))) :=
    Term.comp_eq_of_fresh (by simp [hCmpl_fv]) (by simp [hCmpl_fv])
  have hid_eq : Term.idTerm σ = Term.lam s σ (Term.var s σ) := by
    change Term.lam 0 σ (Term.var 0 σ) = Term.lam s σ (Term.var s σ)
    by_cases hs0 : s = 0
    · rw [hs0]
    · rw [Term.lam_alpha (y := s) (by
        simp only [Term.fv_var, Finset.mem_singleton]
        intro h; exact hs0 (congrArg TermVar.name h))]
      simp
  rw [hcomp_eq, hid_eq]
  -- Pick `x` fresh for `Γ` and `s` so we prove `cmpl (cmpl S) x = S x` in `C`.
  set x := Cslib.HasFresh.fresh (((Context.fv Γ).image TermVar.name) ∪ {s})
  have hx_not : x ∉ ((Context.fv Γ).image TermVar.name) ∪ {s} := Cslib.HasFresh.fresh_notMem _
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or, not_exists,
    not_and] at hx_not
  have hxΓ : ⟨x, τ⟩ ∉ Context.fv Γ := fun h => hx_not.1 ⟨x, τ⟩ h rfl
  have hxs : x ≠ s := hx_not.2
  have hvar_ne : (⟨x, τ⟩ : TermVar) ≠ ⟨s, σ⟩ := fun h => hxs (congrArg TermVar.name h)
  -- Helper: for any `R : σ`, `Γ ⊢ cmpl R = λ x:τ. ¬(R x) : I`.
  have hcmpl_eval : ∀ R : Term, HasType R σ → ⟨x, τ⟩ ∉ R.fv →
      ClassicalND Γ (Term.eq σ (Term.app (Term.setCmpl τ) R)
        (Term.lam x τ (Term.app R (Term.var x τ)).not)) ClassicalLabel.I := by
    intro R hR hxR
    have hcmpl_x : Term.setCmpl τ =
        Term.lam 0 σ (Term.lam x τ (Term.app (Term.var 0 σ) (Term.var x τ)).not) := by
      unfold Term.setCmpl
      congr 1
      by_cases hx1 : x = 1
      · rw [hx1]
      · have hxnot : ⟨x, τ⟩ ∉ (Term.app (Term.var 0 σ) (Term.var 1 τ)).not.fv := by
          simp only [Term.fv_not, Term.fv_app, Term.fv_var, Finset.mem_union, Finset.mem_singleton,
            not_or]
          refine ⟨?_, fun h => hx1 (congrArg TermVar.name h)⟩
          intro h
          exact PreType.ne_arrow_left τ .prop (congrArg TermVar.ty h)
        rw [Term.lam_alpha (y := x) hxnot]
        have hne01 : (⟨0, σ⟩ : TermVar) ≠ ⟨1, τ⟩ := fun h =>
          PreType.ne_arrow_left τ .prop (congrArg TermVar.ty h).symm
        simp [hne01]
    have hbeta := ND.beta (A := TaintExpr.algebra Unit) (extraEq := ClassicalEq)
      (extraAx := ClassicalAx) hΓ (hcmpl_x ▸ hCmpl) hR
    have hne_x0 : (⟨x, τ⟩ : TermVar) ≠ ⟨0, σ⟩ := fun h =>
      PreType.ne_arrow_left τ .prop (congrArg TermVar.ty h)
    have hsub : (Term.lam x τ (Term.app (Term.var 0 σ) (Term.var x τ)).not).subst ⟨0, σ⟩ R =
        Term.lam x τ (Term.app R (Term.var x τ)).not := by
      rw [Term.subst_lam_of_ne hne_x0 hxR]
      simp [hne_x0]
    rw [hsub] at hbeta
    rwa [← hcmpl_x] at hbeta
  have hSvar : HasType (Term.var s σ) σ := HasType.var hσ
  have hstep1 := hcmpl_eval (Term.var s σ) hSvar (by simp [hvar_ne])
  have hstep2 := hcmpl_eval (Term.app (Term.setCmpl τ) (Term.var s σ))
    (HasType.app hCmpl hSvar) (by simp [hCmpl_fv, hvar_ne])
  -- Reduce `(cmpl (cmpl S)) x` to `¬¬(S x)` in `I`.
  have hxvar : HasType (Term.var x τ) τ := HasType.var hτ
  have hcmplS_x : ClassicalND Γ
      (Term.eq .prop
        (Term.app (Term.app (Term.setCmpl τ) (Term.var s σ)) (Term.var x τ))
        (Term.app (Term.var s σ) (Term.var x τ)).not) ClassicalLabel.I := by
    have happ := ND.appCong hstep1 (ND.refl hΓ hxvar)
      (HasType.app (HasType.app hCmpl hSvar) hxvar)
    have hbeta := ND.beta (A := TaintExpr.algebra Unit) (extraEq := ClassicalEq)
      (extraAx := ClassicalAx) hΓ
      (HasType.lam (x := x) (HasType.not (HasType.app hSvar hxvar)) hτ) hxvar
    simpa using ND.trans happ hbeta
  have hcmpl2_x : ClassicalND Γ
      (Term.eq .prop
        (Term.app (Term.app (Term.setCmpl τ) (Term.app (Term.setCmpl τ) (Term.var s σ)))
          (Term.var x τ))
        (Term.app (Term.app (Term.setCmpl τ) (Term.var s σ)) (Term.var x τ)).not)
      ClassicalLabel.I := by
    have happ := ND.appCong hstep2 (ND.refl hΓ hxvar)
      (HasType.app (HasType.app hCmpl (HasType.app hCmpl hSvar)) hxvar)
    have hbeta := ND.beta (A := TaintExpr.algebra Unit) (extraEq := ClassicalEq)
      (extraAx := ClassicalAx) hΓ
      (HasType.lam (x := x) (HasType.not (HasType.app (HasType.app hCmpl hSvar) hxvar)) hτ)
      hxvar
    simpa using ND.trans happ hbeta
  have hnot_cong : ClassicalND Γ
      (Term.eq .prop
        (Term.app (Term.app (Term.setCmpl τ) (Term.var s σ)) (Term.var x τ)).not
        (Term.app (Term.var s σ) (Term.var x τ)).not.not) ClassicalLabel.I := by
    rw [Term.not_eq_app, Term.not_eq_app]
    exact ND.appCong
      (ND.refl hΓ (HasType.const (c := .not) (HasKind.arrow HasKind.prop HasKind.prop)))
      hcmplS_x
      (Term.not_eq_app _ ▸ HasType.not (HasType.app (HasType.app hCmpl hSvar) hxvar))
  have hnn_eq : ClassicalND Γ
      (Term.eq .prop
        (Term.app (Term.app (Term.setCmpl τ) (Term.app (Term.setCmpl τ) (Term.var s σ)))
          (Term.var x τ))
        (Term.app (Term.var s σ) (Term.var x τ)).not.not) ClassicalLabel.I :=
    ND.trans hcmpl2_x hnot_cong
  -- Prove `¬¬(S x) ⟷ S x` in `C` via `raa`.
  set P := Term.app (Term.var s σ) (Term.var x τ)
  have hP : HasType P .prop := HasType.app hSvar (HasType.var hτ)
  have hdne : ClassicalND Γ (P.not.not.iff P) ClassicalLabel.C := by
    refine ND.iffI ?_ ?_
    · have hV₁ := Context.valid_union hΓ (Context.valid_singleton hP)
      have hV₂ := Context.valid_union hV₁ (Context.valid_singleton (HasType.not hP))
      refine ND.lift (ND.negI (ND.negE
        (ND.init hV₂
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
        (ND.init hV₂ (Finset.mem_union_right _ (Finset.mem_singleton_self _))))) classical_i_le_c
    · refine ClassicalND.raa (ℓ := ClassicalLabel.I) ?_
      have hV₁ := Context.valid_union hΓ (Context.valid_singleton (HasType.not (HasType.not hP)))
      have hV₂ := Context.valid_union hV₁ (Context.valid_singleton (HasType.not hP))
      exact ND.negE
        (ND.init hV₂ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
        (ND.init hV₂
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
  have hpt : ClassicalND Γ
      (Term.eq .prop
        (Term.app (Term.app (Term.setCmpl τ) (Term.app (Term.setCmpl τ) (Term.var s σ)))
          (Term.var x τ))
        (Term.app (Term.var s σ) (Term.var x τ))) ClassicalLabel.C :=
    ND.trans (ND.lift hnn_eq classical_i_le_c) (Term.iff_eq_eq _ _ ▸ hdne)
  have hset : ClassicalND Γ
      (Term.eq σ (Term.app (Term.setCmpl τ) (Term.app (Term.setCmpl τ) (Term.var s σ)))
        (Term.var s σ)) ClassicalLabel.C :=
    ND.funExt wellFormedAx_classical hpt hxΓ (by simp [hCmpl_fv, hvar_ne]) (by simp [hvar_ne])
  exact ND.lamCong hset hσ hsΓ

/-! ### Section 3 `Bool`/`Prop` `lift` and `drop` collapse in `Ch` (`main.tex:1124-1165`) -/

namespace Term

/-- Boolean constant `true : Bool` (`main.tex:1054`). -/
@[expose] def btrue : Term := Term.const .btrue .bool

/-- Boolean constant `false : Bool` (`main.tex:1054`). -/
@[expose] def bfalse : Term := Term.const .bfalse .bool

/-- Boolean primitive recursor `if r then t else f end` (`main.tex:1055-1058`). -/
@[expose] def ite (τ : PreType) (r t f : Term) : Term :=
  Term.app (Term.app (Term.app (Term.const .ite
    (PreType.bool.arrow (τ.arrow (τ.arrow τ)))) r) t) f

/-- Embedding `lift : Bool → Prop` defined via `ite` (`main.tex:1124-1137`). -/
def liftBool : Term :=
  Term.lam 0 .bool (Term.ite .prop (Term.var 0 .bool) Term.top Term.bot)

/-- Graph relation `R : Prop → Bool → Prop` relating `x : Prop` and `y : Bool` by
`x ⟷ lift y` (`main.tex:1140`). -/
def propBoolRel : Term :=
  Term.lam 0 .prop (Term.lam 1 .bool
    ((Term.var 0 .prop).iff (Term.app Term.liftBool (Term.var 1 .bool))))

end Term

/-- Equational axioms for the `Bool` primitive recursor `ite` living in world `I`
(`main.tex:1059-1061`), combined with `PluralAx`. -/
inductive PluralBoolAx : Context → Term → PluralLabel → Prop
  | plural {Γ : Context} {φ : Term} {ℓ : PluralLabel} :
      PluralAx Γ φ ℓ → PluralBoolAx Γ φ ℓ
  | iteTrue {Γ : Context} {t f : Term} {τ : PreType} :
      Context.Valid Γ → HasType t τ → HasType f τ →
      PluralBoolAx Γ (Term.eq τ (Term.ite τ Term.btrue t f) t) PluralLabel.I
  | iteFalse {Γ : Context} {t f : Term} {τ : PreType} :
      Context.Valid Γ → HasType t τ → HasType f τ →
      PluralBoolAx Γ (Term.eq τ (Term.ite τ Term.bfalse t f) f) PluralLabel.I

/-- `PluralBoolAx` is well-formed. -/
theorem wellFormedAx_pluralBool : WellFormedAx (TaintExpr.algebra PluralAtom) PluralBoolAx := by
  rw [wellFormedAx_iff]
  intro Γ φ ℓ h
  cases h with
  | plural hp => exact wellFormedAx_iff.mp wellFormedAx_plural _ _ _ hp
  | @iteTrue t f τ hΓ ht hf =>
    have hτ := ht.implies_kinding
    have hite : HasType (Term.ite τ Term.btrue t f) τ :=
      HasType.app (HasType.app (HasType.app
        (HasType.const (HasKind.arrow HasKind.bool (HasKind.arrow hτ (HasKind.arrow hτ hτ))))
        (HasType.const HasKind.bool)) ht) hf
    exact ⟨hΓ, HasType.eq hite ht, trivial⟩
  | @iteFalse t f τ hΓ ht hf =>
    have hτ := ht.implies_kinding
    have hite : HasType (Term.ite τ Term.bfalse t f) τ :=
      HasType.app (HasType.app (HasType.app
        (HasType.const (HasKind.arrow HasKind.bool (HasKind.arrow hτ (HasKind.arrow hτ hτ))))
        (HasType.const HasKind.bool)) ht) hf
    exact ⟨hΓ, HasType.eq hite hf, trivial⟩

/-- Natural Deduction for `{I, W, C, Ch}` equipped with the `Bool` datatype
(`main.tex:1051-1165`). -/
abbrev PluralBoolND : Context → Term → PluralLabel → Prop :=
  ND (TaintExpr.algebra PluralAtom) PluralEq PluralBoolAx

theorem hasType_btrue : HasType Term.btrue .bool := HasType.const HasKind.bool

theorem hasType_bfalse : HasType Term.bfalse .bool := HasType.const HasKind.bool

theorem hasType_liftBool : HasType Term.liftBool (PreType.bool.arrow .prop) :=
  HasType.lam
    (HasType.app (HasType.app (HasType.app
      (HasType.const (HasKind.arrow HasKind.bool (HasKind.arrow HasKind.prop
        (HasKind.arrow HasKind.prop HasKind.prop))))
      (HasType.var HasKind.bool)) HasType.top) HasType.bot)
    HasKind.bool

theorem hasType_propBoolRel :
    HasType Term.propBoolRel (PreType.prop.arrow (PreType.bool.arrow .prop)) :=
  HasType.lam
    (HasType.lam
      (HasType.iff (HasType.var HasKind.prop)
        (HasType.app hasType_liftBool (HasType.var HasKind.bool)))
      HasKind.bool)
    HasKind.prop

/-- `Γ ⊢ lift true = ⊤ : I` (`main.tex:1126-1130`). -/
theorem liftBool_true_I {Γ : Context} (hΓ : Context.Valid Γ) :
    PluralBoolND Γ (Term.eq .prop (Term.app Term.liftBool Term.btrue) Term.top) PluralLabel.I := by
  have hbeta := ND.beta (A := TaintExpr.algebra PluralAtom) (extraEq := PluralEq)
    (extraAx := PluralBoolAx) hΓ hasType_liftBool hasType_btrue
  have hite : PluralBoolND Γ (Term.eq .prop (Term.ite .prop Term.btrue Term.top Term.bot) Term.top)
      PluralLabel.I :=
    ND.ax (.iteTrue hΓ HasType.top HasType.bot)
  have hsub : (Term.ite .prop (Term.var 0 .bool) Term.top Term.bot).subst ⟨0, .bool⟩ Term.btrue =
      Term.ite .prop Term.btrue Term.top Term.bot := by
    simp [Term.ite]
  rw [hsub] at hbeta
  exact ND.trans hbeta hite

/-- `Γ ⊢ lift false = ⊥ : I` (`main.tex:1132-1136`). -/
theorem liftBool_false_I {Γ : Context} (hΓ : Context.Valid Γ) :
    PluralBoolND Γ (Term.eq .prop (Term.app Term.liftBool Term.bfalse) Term.bot) PluralLabel.I := by
  have hbeta := ND.beta (A := TaintExpr.algebra PluralAtom) (extraEq := PluralEq)
    (extraAx := PluralBoolAx) hΓ hasType_liftBool hasType_bfalse
  have hite : PluralBoolND Γ (Term.eq .prop (Term.ite .prop Term.bfalse Term.top Term.bot) Term.bot)
      PluralLabel.I :=
    ND.ax (.iteFalse hΓ HasType.top HasType.bot)
  have hsub : (Term.ite .prop (Term.var 0 .bool) Term.top Term.bot).subst ⟨0, .bool⟩ Term.bfalse =
      Term.ite .prop Term.bfalse Term.top Term.bot := by
    simp [Term.ite]
  rw [hsub] at hbeta
  exact ND.trans hbeta hite

/-- Classical totality of `R : Prop → Bool → Prop` in world `C` (`main.tex:1148`):
`Γ ⊢ ∀ x:Prop. ∃ y:Bool. R x y : C`. -/
theorem exists_bool_for_prop_C {Γ : Context} (hΓ : Context.Valid Γ) :
    PluralBoolND Γ
      (Term.all 2 .prop (Term.ex 3 .bool
        (Term.app (Term.app Term.propBoolRel (Term.var 2 .prop)) (Term.var 3 .bool))))
      PluralLabel.C := by
  set x := Cslib.HasFresh.fresh (((Context.fv Γ).image TermVar.name) ∪ {0, 1, 2, 3})
  have hx := Cslib.HasFresh.fresh_notMem (((Context.fv Γ).image TermVar.name) ∪ {0, 1, 2, 3})
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, not_or,
    not_exists, not_and] at hx
  have hxΓ : ⟨x, .prop⟩ ∉ Context.fv Γ := fun h => hx.1 ⟨x, .prop⟩ h rfl
  have hx1 : x ≠ 1 := hx.2.2.1
  have hx2 : x ≠ 2 := hx.2.2.2.1
  have hx3 : x ≠ 3 := hx.2.2.2.2
  have hlift_fv : Term.liftBool.fv = ∅ := by simp [Term.liftBool, Term.ite]
  have hR_fv : Term.propBoolRel.fv = ∅ := by
    ext v
    simp only [Term.propBoolRel, Term.fv_lam, Term.fv_iff, Term.fv_var, Term.fv_app, hlift_fv,
      Finset.empty_union, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    tauto
  have hne_10 : (⟨1, PreType.bool⟩ : TermVar) ≠ ⟨0, PreType.prop⟩ := fun h => by
    cases congrArg TermVar.name h
  have hne_x1 : (⟨x, PreType.prop⟩ : TermVar) ≠ ⟨1, PreType.bool⟩ := fun h =>
    hx1 (congrArg TermVar.name h)
  have hne_x3 : (⟨x, PreType.prop⟩ : TermVar) ≠ ⟨3, PreType.bool⟩ := fun h =>
    hx3 (congrArg TermVar.name h)
  set px : Term := Term.var x .prop
  have hpx : HasType px .prop := HasType.var HasKind.prop
  have hR_eval : ∀ (Δ : Context) (b : Term), Context.Valid Δ → HasType b .bool →
      PluralBoolND Δ
        (Term.eq .prop (Term.app (Term.app Term.propBoolRel px) b)
          (px.iff (Term.app Term.liftBool b))) PluralLabel.I := by
    intro Δ b hΔ hb
    have hbeta1 := ND.beta (A := TaintExpr.algebra PluralAtom) (extraEq := PluralEq)
      (extraAx := PluralBoolAx) hΔ hasType_propBoolRel hpx
    have hsub1 :
        (Term.lam 1 .bool
          ((Term.var 0 .prop).iff (Term.app Term.liftBool (Term.var 1 .bool)))).subst
          ⟨0, .prop⟩ px =
        Term.lam 1 .bool (px.iff (Term.app Term.liftBool (Term.var 1 .bool))) := by
      rw [Term.subst_lam_of_ne hne_10 (by simp [px, hne_x1.symm])]
      simp [hne_10, Term.subst_of_notMem_fv (by simp [hlift_fv] : ⟨0, .prop⟩ ∉ Term.liftBool.fv)]
    rw [hsub1] at hbeta1
    have happ := ND.appCong hbeta1 (ND.refl hΔ hb)
      (HasType.app (HasType.app hasType_propBoolRel hpx) hb)
    have hlam_ty : HasType (Term.lam 1 .bool (px.iff (Term.app Term.liftBool (Term.var 1 .bool))))
        (PreType.bool.arrow .prop) :=
      HasType.lam (HasType.iff hpx (HasType.app hasType_liftBool (HasType.var HasKind.bool)))
        HasKind.bool
    have hbeta2 := ND.beta (A := TaintExpr.algebra PluralAtom) (extraEq := PluralEq)
      (extraAx := PluralBoolAx) hΔ hlam_ty hb
    have hsub2 :
        (px.iff (Term.app Term.liftBool (Term.var 1 .bool))).subst ⟨1, .bool⟩ b =
        px.iff (Term.app Term.liftBool b) := by
      simp [px, hne_x1,
        Term.subst_of_notMem_fv (by simp [hlift_fv] : ⟨1, .bool⟩ ∉ Term.liftBool.fv)]
    rw [hsub2] at hbeta2
    exact ND.trans happ hbeta2
  have hsub_ex : ∀ b : Term,
      (Term.app (Term.app Term.propBoolRel px) (Term.var 3 .bool)).subst ⟨3, .bool⟩ b =
      Term.app (Term.app Term.propBoolRel px) b := by
    intro b
    simp [px, hne_x3, Term.subst_of_notMem_fv (by simp [hR_fv] : ⟨3, .bool⟩ ∉ Term.propBoolRel.fv)]
  -- Branch 1: assuming `px`, witness `y = true`.
  have hbr1 : PluralBoolND (Γ ∪ {px})
      (Term.ex 3 .bool (Term.app (Term.app Term.propBoolRel px) (Term.var 3 .bool)))
      PluralLabel.I := by
    have hV := Context.valid_union hΓ (Context.valid_singleton hpx)
    have hpx_iff_top : PluralBoolND (Γ ∪ {px}) (px.iff Term.top) PluralLabel.I :=
      ND.iffI
        (ND.wk (ND.init hV (Finset.mem_union_right _ (Finset.mem_singleton_self px))) HasType.top)
        (ND.trueI (Context.valid_union hV (Context.valid_singleton hpx)))
    have hpx_eq_lift : PluralBoolND (Γ ∪ {px})
        (px.iff (Term.app Term.liftBool Term.btrue)) PluralLabel.I :=
      Term.iff_eq_eq _ _ ▸
        ND.trans (Term.iff_eq_eq _ _ ▸ hpx_iff_top) (ND.sym (liftBool_true_I hV))
    have hR_true : PluralBoolND (Γ ∪ {px})
        (Term.app (Term.app Term.propBoolRel px) Term.btrue) PluralLabel.I :=
      ND.iffE2 (Term.iff_eq_eq _ _ ▸ hR_eval (Γ ∪ {px}) Term.btrue hV (HasType.const HasKind.bool))
        hpx_eq_lift
    exact ND.exI (hsub_ex Term.btrue ▸ hR_true) (HasType.const HasKind.bool)
  -- Branch 2: assuming `¬px`, witness `y = false`.
  have hbr2 : PluralBoolND (Γ ∪ {px.not})
      (Term.ex 3 .bool (Term.app (Term.app Term.propBoolRel px) (Term.var 3 .bool)))
      PluralLabel.I := by
    have hV := Context.valid_union hΓ (Context.valid_singleton (HasType.not hpx))
    have hpx_iff_bot : PluralBoolND (Γ ∪ {px.not}) (px.iff Term.bot) PluralLabel.I := by
      refine ND.iffI ?_ ?_
      · exact ND.falseE
          (ND.init (Context.valid_union hV (Context.valid_singleton HasType.bot))
            (Finset.mem_union_right _ (Finset.mem_singleton_self _))) hpx
      · have hV' := Context.valid_union hV (Context.valid_singleton hpx)
        exact ND.negE
          (ND.init hV' (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
          (ND.init hV' (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
    have hpx_eq_lift : PluralBoolND (Γ ∪ {px.not})
        (px.iff (Term.app Term.liftBool Term.bfalse)) PluralLabel.I :=
      Term.iff_eq_eq _ _ ▸
        ND.trans (Term.iff_eq_eq _ _ ▸ hpx_iff_bot) (ND.sym (liftBool_false_I hV))
    have hR_false : PluralBoolND (Γ ∪ {px.not})
        (Term.app (Term.app Term.propBoolRel px) Term.bfalse) PluralLabel.I :=
      ND.iffE2
        (Term.iff_eq_eq _ _ ▸ hR_eval (Γ ∪ {px.not}) Term.bfalse hV hasType_bfalse)
        hpx_eq_lift
    exact ND.exI (hsub_ex Term.bfalse ▸ hR_false) hasType_bfalse
  have hi_le_c : TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.I PluralLabel.C :=
    TaintLe.base_le trivial
  have hex_x : PluralBoolND Γ
      (Term.ex 3 .bool (Term.app (Term.app Term.propBoolRel px) (Term.var 3 .bool)))
      PluralLabel.C :=
    ND.disjE (ND.ax (.plural (.lem hΓ hpx))) (ND.lift hbr1 hi_le_c) (ND.lift hbr2 hi_le_c)
  have hall_x : PluralBoolND Γ
      (Term.all x .prop (Term.ex 3 .bool
        (Term.app (Term.app Term.propBoolRel px) (Term.var 3 .bool)))) PluralLabel.C :=
    ND.allI hex_x HasKind.prop hxΓ
  have hα : Term.all x .prop (Term.ex 3 .bool
        (Term.app (Term.app Term.propBoolRel px) (Term.var 3 .bool))) =
      Term.all 2 .prop (Term.ex 3 .bool
        (Term.app (Term.app Term.propBoolRel (Term.var 2 .prop)) (Term.var 3 .bool))) := by
    have hne_2x : (⟨2, PreType.prop⟩ : TermVar) ≠ ⟨x, PreType.prop⟩ := fun h =>
      hx2 (congrArg TermVar.name h).symm
    have hne_3x : (⟨3, PreType.bool⟩ : TermVar) ≠ ⟨x, PreType.prop⟩ := hne_x3.symm
    have h2not : ⟨2, .prop⟩ ∉
        (Term.ex 3 .bool (Term.app (Term.app Term.propBoolRel px) (Term.var 3 .bool))).fv := by
      simp only [Term.fv_ex, Term.fv_app, px, Term.fv_var, hR_fv, Finset.empty_union,
        Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, not_and, not_or]
      intro _
      refine ⟨hne_2x, ?_⟩
      intro h
      cases congrArg TermVar.name h
    rw [Term.all_alpha (y := 2) h2not]
    have hne_32 : (⟨3, PreType.bool⟩ : TermVar) ≠ ⟨2, PreType.prop⟩ := fun h => by
      cases congrArg TermVar.name h
    rw [Term.subst_ex_of_ne hne_3x (by simp [hne_32])]
    simp [px, hne_3x,
      Term.subst_of_notMem_fv (by simp [hR_fv] : ⟨x, .prop⟩ ∉ Term.propBoolRel.fv)]
  rwa [hα] at hall_x

/-- Collapse of `Prop` and `Bool` in world `Ch` (`main.tex:1160`):
`Γ ⊢ ∃ f:Prop→Bool. ∀ x:Prop. R x (f x) : Ch`. -/
theorem exists_drop_Ch {Γ : Context} (hΓ : Context.Valid Γ) :
    PluralBoolND Γ
      (Term.ex 4 (PreType.prop.arrow .bool)
        (Term.all 2 .prop
          (Term.app (Term.app Term.propBoolRel (Term.var 2 .prop))
            (Term.app (Term.var 4 (PreType.prop.arrow .bool)) (Term.var 2 .prop)))))
      PluralLabel.Ch := by
  have htot : PluralBoolND Γ
      (Term.all 2 .prop (Term.ex 3 .bool
        (Term.app (Term.app Term.propBoolRel (Term.var 2 .prop)) (Term.var 3 .bool))))
      PluralLabel.Ch :=
    ND.lift (exists_bool_for_prop_C hΓ) plural_c_le_ch
  have hlift_fv : Term.liftBool.fv = ∅ := by simp [Term.liftBool, Term.ite]
  have hR_fv : Term.propBoolRel.fv = ∅ := by
    ext v
    simp only [Term.propBoolRel, Term.fv_lam, Term.fv_iff, Term.fv_var, Term.fv_app, hlift_fv,
      Finset.empty_union, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    tauto
  have hne23 : (⟨2, PreType.prop⟩ : TermVar) ≠ ⟨3, PreType.bool⟩ := by
    intro h; cases congrArg TermVar.name h
  have hch : PluralBoolND Γ
      (choiceFormula 2 3 4 .prop .bool Term.propBoolRel) PluralLabel.Ch :=
    ND.ax (.plural (.choice hΓ hasType_propBoolRel
      (by simp [hR_fv]) (by simp [hR_fv]) (by simp [hR_fv]) hne23))
  exact ND.impE hch htot

end Papers.arxiv_2302_10137

end
