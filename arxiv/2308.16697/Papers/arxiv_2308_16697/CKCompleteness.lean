module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Game semantics for the
   constructive $\mu$-calculus", arXiv:2308.16697v1, https://arxiv.org/abs/2308.16697v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16697.Models

import Mathlib.Order.Zorn

/-!
# Hilbert Calculus $\mathsf{CK}$ and Mendler--de Paiva Completeness

Formalization of the Hilbert calculus $\mathsf{CK}$ for constructive modal logic, its soundness
under Mendler--de Paiva fallible-world semantics (`Formula.truthSetMdP`), a counterexample
refuting completeness/soundness under the literal negation and diamond clauses (`Formula.truthSet`)
on fallible models, and completeness over bi-relational $\mathsf{CK}$-models via a canonical model
of prime $\mathsf{CK}$-theories.

## Main declarations

- `CKProvable`: inductive Hilbert provability for modal formulas in $\mathsf{CK}$ (intuitionistic
  propositional axioms, $K_\Box$, $K_\Diamond$, necessitation, and modus ponens).
- `conjList`, `CKEntails`, `CKProvable.deduct`, `ckProvable_deduction`: finite conjunctions,
  finitary consequence, and the deduction theorem.
- `CKProvable.sound_truthSetMdP`, `CKProvable.sound_truthSetMdP_of_freeVars`,
  `CKProvable.sound_truthSetMdP_of_isClosed`, `CKProvable.sound_truthSet_of_fallible_eq_empty`:
  soundness under Mendler--de Paiva semantics (and literal semantics when $W^\bot = \emptyset$).
- `oneWorldFallibleCKModel`, `not_sound_truthSet_oneWorldFallible`: one-world fallible model
  witnessing that $\bot \to \neg P$ and $\bot \to \Diamond P$ are $\mathsf{CK}$-provable yet
  refuted by `Formula.truthSet`.
- `IsPrimeCKTheory`, `CanonicalCKWorld`, `canonicalCKModel`, `canonicalEnv`,
  `exists_primeCKTheory_avoiding`, `canonicalCKModel_truthSetMdP_iff`: Zorn extension to prime
  $\mathsf{CK}$-theories, canonical bi-relational $\mathsf{CK}$-model, and the Truth Lemma.
- `ck_completeness_truthSetMdP`, `ck_completeness_truthSetMdP_of_isClosed`: Mendler--de Paiva
  soundness and completeness for all modal formulas and closed modal formulas.

## Source correspondence

- `mu-game-semantics.tex` (`\label{sec::preliminaries}`, L276–291):
  - Hilbert calculus $\mathsf{CK}$ (L276–287): `CKProvable`, `conjList`, `CKEntails`,
    `CKProvable.deduct`, `ckProvable_deduction`.
  - Mendler--de Paiva soundness and completeness over $\mathsf{CK}$-models (Theorem 2, L288–291):
    `CKProvable.sound_truthSetMdP`, `canonicalCKModel`, `canonicalCKModel_truthSetMdP_iff`,
    `ck_completeness_truthSetMdP`, `ck_completeness_truthSetMdP_of_isClosed`.

## Formalization Notes

- Under the literal semantic clauses for negation and diamond (`mu-game-semantics.tex` L213,
  L215), the soundness/completeness claim (L289–291) fails on $\mathsf{CK}$-models with
  $W^\bot \neq \emptyset$: on `oneWorldFallibleCKModel` ($W = \{*\}$, $W^\bot = W$, $R = \emptyset$,
  $V(P) = W$), the $\mathsf{CK}$-theorems $\bot \to \neg P$ and $\bot \to \Diamond P$ both fail
  under `Formula.truthSet` (`not_sound_truthSet_oneWorldFallible`). Using the Mendler--de Paiva
  fallible-world clauses (`Formula.truthSetMdP`), soundness and completeness hold for all modal
  formulas (`ck_completeness_truthSetMdP`).
-/

@[expose] public section

namespace Papers.arxiv_2308_16697

universe u v w

/-! ### Hilbert Calculus $\mathsf{CK}$ -/

/-- Hilbert provability in constructive modal logic $\mathsf{CK}$, restricted to modal formulas
(`Formula.IsModal`). -/
inductive CKProvable {P : Type u} {V : Type v} : Formula P V → Prop
  /-- Intuitionistic K axiom $\varphi \to (\psi \to \varphi)$. -/
  | ax_k {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal → CKProvable (φ.imp (ψ.imp φ))
  /-- Intuitionistic S axiom $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to
  (\varphi \to \chi))$. -/
  | ax_s {φ ψ χ : Formula P V} :
      φ.IsModal → ψ.IsModal → χ.IsModal →
      CKProvable ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction left elimination $(\varphi \land \psi) \to \varphi$. -/
  | ax_and_elim₁ {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal → CKProvable ((φ.and ψ).imp φ)
  /-- Conjunction right elimination $(\varphi \land \psi) \to \psi$. -/
  | ax_and_elim₂ {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal → CKProvable ((φ.and ψ).imp ψ)
  /-- Conjunction introduction $\varphi \to (\psi \to (\varphi \land \psi))$. -/
  | ax_and_intro {φ ψ : Formula P V} :
      φ.IsModal → ψ.IsModal → CKProvable (φ.imp (ψ.imp (φ.and ψ)))
  /-- Disjunction left introduction $\varphi \to (\varphi \lor \psi)$. -/
  | ax_or_intro₁ {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal → CKProvable (φ.imp (φ.or ψ))
  /-- Disjunction right introduction $\psi \to (\varphi \lor \psi)$. -/
  | ax_or_intro₂ {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal → CKProvable (ψ.imp (φ.or ψ))
  /-- Disjunction elimination
  $(\varphi \to \chi) \to ((\psi \to \chi) \to ((\varphi \lor \psi) \to \chi))$. -/
  | ax_or_elim {φ ψ χ : Formula P V} :
      φ.IsModal → ψ.IsModal → χ.IsModal →
      CKProvable ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Ex falso quodlibet $\bot \to \varphi$. -/
  | ax_bot_elim {φ : Formula P V} : φ.IsModal → CKProvable (Formula.bot.imp φ)
  /-- Verum introduction $\top$. -/
  | ax_top_intro : CKProvable (.top : Formula P V)
  /-- Negation introduction $(\varphi \to \bot) \to \neg \varphi$. -/
  | ax_neg_intro {φ : Formula P V} : φ.IsModal → CKProvable ((φ.imp .bot).imp φ.neg)
  /-- Negation elimination $\neg \varphi \to (\varphi \to \bot)$. -/
  | ax_neg_elim {φ : Formula P V} : φ.IsModal → CKProvable (φ.neg.imp (φ.imp .bot))
  /-- Modal box distribution $K_\Box := \Box(\varphi \to \psi) \to (\Box \varphi \to \Box \psi)$.
  -/
  | ax_k_box {φ ψ : Formula P V} :
      φ.IsModal → ψ.IsModal → CKProvable ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Modal diamond distribution
  $K_\Diamond := \Box(\varphi \to \psi) \to (\Diamond \varphi \to \Diamond \psi)$. -/
  | ax_k_dia {φ ψ : Formula P V} :
      φ.IsModal → ψ.IsModal → CKProvable ((φ.imp ψ).box.imp (φ.dia.imp ψ.dia))
  /-- Necessitation rule: from $\vdash \varphi$ infer $\vdash \Box \varphi$. -/
  | nec {φ : Formula P V} : CKProvable φ → CKProvable φ.box
  /-- Modus ponens: from $\vdash \varphi \to \psi$ and $\vdash \varphi$ infer $\vdash \psi$. -/
  | mp {φ ψ : Formula P V} : CKProvable (φ.imp ψ) → CKProvable φ → CKProvable ψ

namespace CKProvable

variable {P : Type u} {V : Type v}

/-- Every `CKProvable` formula is modal. -/
theorem isModal {φ : Formula P V} (h : CKProvable φ) : φ.IsModal := by
  induction h with
  | ax_k hφ hψ => exact ⟨hφ, hψ, hφ⟩
  | ax_s hφ hψ hχ => exact ⟨⟨hφ, hψ, hχ⟩, ⟨hφ, hψ⟩, hφ, hχ⟩
  | ax_and_elim₁ hφ hψ => exact ⟨⟨hφ, hψ⟩, hφ⟩
  | ax_and_elim₂ hφ hψ => exact ⟨⟨hφ, hψ⟩, hψ⟩
  | ax_and_intro hφ hψ => exact ⟨hφ, hψ, hφ, hψ⟩
  | ax_or_intro₁ hφ hψ => exact ⟨hφ, hφ, hψ⟩
  | ax_or_intro₂ hφ hψ => exact ⟨hψ, hφ, hψ⟩
  | ax_or_elim hφ hψ hχ => exact ⟨⟨hφ, hχ⟩, ⟨hψ, hχ⟩, ⟨hφ, hψ⟩, hχ⟩
  | ax_bot_elim hφ => exact ⟨trivial, hφ⟩
  | ax_top_intro => exact trivial
  | ax_neg_intro hφ => exact ⟨⟨hφ, trivial⟩, hφ⟩
  | ax_neg_elim hφ => exact ⟨hφ, hφ, trivial⟩
  | ax_k_box hφ hψ => exact ⟨⟨hφ, hψ⟩, hφ, hψ⟩
  | ax_k_dia hφ hψ => exact ⟨⟨hφ, hψ⟩, hφ, hψ⟩
  | nec _ ih => exact ih
  | mp _ _ ih _ => exact ih.2

end CKProvable

section DerivedRules

variable {P : Type u} {V : Type v}

/-- Identity tautology $\varphi \to \varphi$ for modal formulas. -/
theorem ckProvable_id {φ : Formula P V} (hφ : φ.IsModal) : CKProvable (φ.imp φ) :=
  CKProvable.mp
    (CKProvable.mp (CKProvable.ax_s hφ (by simp [hφ]) hφ) (CKProvable.ax_k hφ (by simp [hφ])))
    (CKProvable.ax_k hφ hφ)

/-- Internalized modus ponens under a shared antecedent. -/
theorem ckProvable_mp_imp {φ ψ χ : Formula P V}
    (h₁ : CKProvable (φ.imp (ψ.imp χ))) (h₂ : CKProvable (φ.imp ψ)) :
    CKProvable (φ.imp χ) := by
  have hm₁ := h₁.isModal
  exact CKProvable.mp (CKProvable.mp (CKProvable.ax_s hm₁.1 hm₁.2.1 hm₁.2.2) h₁) h₂

/-- Weakening under an antecedent: from $\vdash \psi \to \chi$ infer
$\vdash (\varphi \to \psi) \to (\varphi \to \chi)$. -/
theorem ckProvable_imp_weaken {φ ψ χ : Formula P V} (hφ : φ.IsModal)
    (h : CKProvable (ψ.imp χ)) : CKProvable ((φ.imp ψ).imp (φ.imp χ)) := by
  have hm := h.isModal
  exact CKProvable.mp (CKProvable.ax_s hφ hm.1 hm.2)
    (CKProvable.mp (CKProvable.ax_k (by simp [hm.1, hm.2]) hφ) h)

/-- Transitivity of implication in $\mathsf{CK}$. -/
theorem ckProvable_imp_trans {φ ψ χ : Formula P V}
    (h₁ : CKProvable (φ.imp ψ)) (h₂ : CKProvable (ψ.imp χ)) :
    CKProvable (φ.imp χ) :=
  CKProvable.mp (ckProvable_imp_weaken h₁.isModal.1 h₂) h₁

/-- Argument swap for nested implications: from $\vdash \varphi \to (\psi \to \chi)$ infer
$\vdash \psi \to (\varphi \to \chi)$. -/
theorem ckProvable_imp_swap {φ ψ χ : Formula P V}
    (h : CKProvable (φ.imp (ψ.imp χ))) : CKProvable (ψ.imp (φ.imp χ)) := by
  have hm := h.isModal
  exact ckProvable_imp_trans (CKProvable.ax_k hm.2.1 hm.1)
    (CKProvable.mp (CKProvable.ax_s hm.1 hm.2.1 hm.2.2) h)

/-- Currying in $\mathsf{CK}$: from $\vdash (\varphi \land \psi) \to \chi$ infer
$\vdash \varphi \to (\psi \to \chi)$. -/
theorem ckProvable_curry {φ ψ χ : Formula P V}
    (h : CKProvable ((φ.and ψ).imp χ)) : CKProvable (φ.imp (ψ.imp χ)) := by
  have hm := h.isModal
  exact ckProvable_imp_trans (CKProvable.ax_and_intro hm.1.1 hm.1.2)
    (ckProvable_imp_weaken hm.1.2 h)

/-- Uncurrying in $\mathsf{CK}$: from $\vdash \varphi \to (\psi \to \chi)$ infer
$\vdash (\varphi \land \psi) \to \chi$. -/
theorem ckProvable_uncurry {φ ψ χ : Formula P V}
    (h : CKProvable (φ.imp (ψ.imp χ))) : CKProvable ((φ.and ψ).imp χ) := by
  have hm := h.isModal
  exact ckProvable_mp_imp
    (ckProvable_imp_trans (CKProvable.ax_and_elim₁ hm.1 hm.2.1) h)
    (CKProvable.ax_and_elim₂ hm.1 hm.2.1)

/-- Conjunction pairing under a shared antecedent. -/
theorem ckProvable_and_pair {φ ψ χ : Formula P V}
    (h₁ : CKProvable (φ.imp ψ)) (h₂ : CKProvable (φ.imp χ)) :
    CKProvable (φ.imp (ψ.and χ)) := by
  have hm₁ := h₁.isModal
  have hm₂ := h₂.isModal
  exact ckProvable_mp_imp
    (ckProvable_imp_trans h₁ (CKProvable.ax_and_intro hm₁.2 hm₂.2)) h₂

/-- Left monotonicity of conjunction in $\mathsf{CK}$. -/
theorem ckProvable_and_imp_left {φ ψ χ : Formula P V} (hχ : χ.IsModal)
    (h : CKProvable (φ.imp ψ)) : CKProvable ((φ.and χ).imp (ψ.and χ)) := by
  have hm := h.isModal
  exact ckProvable_and_pair
    (ckProvable_imp_trans (CKProvable.ax_and_elim₁ hm.1 hχ) h)
    (CKProvable.ax_and_elim₂ hm.1 hχ)

/-- Right monotonicity of conjunction in $\mathsf{CK}$. -/
theorem ckProvable_and_imp_right {φ ψ χ : Formula P V} (hφ : φ.IsModal)
    (h : CKProvable (ψ.imp χ)) : CKProvable ((φ.and ψ).imp (φ.and χ)) := by
  have hm := h.isModal
  exact ckProvable_and_pair
    (CKProvable.ax_and_elim₁ hφ hm.1)
    (ckProvable_imp_trans (CKProvable.ax_and_elim₂ hφ hm.1) h)

/-- Commutativity of conjunction in $\mathsf{CK}$. -/
theorem ckProvable_and_comm {φ ψ : Formula P V} (hφ : φ.IsModal) (hψ : ψ.IsModal) :
    CKProvable ((φ.and ψ).imp (ψ.and φ)) :=
  ckProvable_and_pair (CKProvable.ax_and_elim₂ hφ hψ) (CKProvable.ax_and_elim₁ hφ hψ)

/-- Combining nested implications into conjunction under an outer antecedent. -/
theorem ckProvable_imp_and_of_imp {α φ β γ : Formula P V}
    (h₁ : CKProvable (α.imp (φ.imp β))) (h₂ : CKProvable (α.imp (φ.imp γ))) :
    CKProvable (α.imp (φ.imp (β.and γ))) :=
  ckProvable_curry (ckProvable_and_pair (ckProvable_uncurry h₁) (ckProvable_uncurry h₂))

/-- Monotonicity of $\Box$ in $\mathsf{CK}$. -/
theorem ckProvable_box_imp {φ ψ : Formula P V} (h : CKProvable (φ.imp ψ)) :
    CKProvable (φ.box.imp ψ.box) := by
  have hm := h.isModal
  exact CKProvable.mp (CKProvable.ax_k_box hm.1 hm.2) (CKProvable.nec h)

/-- Monotonicity of $\Diamond$ in $\mathsf{CK}$. -/
theorem ckProvable_dia_imp {φ ψ : Formula P V} (h : CKProvable (φ.imp ψ)) :
    CKProvable (φ.dia.imp ψ.dia) := by
  have hm := h.isModal
  exact CKProvable.mp (CKProvable.ax_k_dia hm.1 hm.2) (CKProvable.nec h)

/-- Box distributes over conjunction introduction: $\Box \varphi \to (\Box \psi \to
\Box(\varphi \land \psi))$. -/
theorem ckProvable_box_and {φ ψ : Formula P V} (hφ : φ.IsModal) (hψ : ψ.IsModal) :
    CKProvable (φ.box.imp (ψ.box.imp (φ.and ψ).box)) := by
  have h1 : CKProvable (φ.box.imp (ψ.imp (φ.and ψ)).box) :=
    CKProvable.mp (CKProvable.ax_k_box hφ (by simp [hφ, hψ]))
      (CKProvable.nec (CKProvable.ax_and_intro hφ hψ))
  exact ckProvable_imp_trans h1 (CKProvable.ax_k_box hψ (by simp [hφ, hψ]))

end DerivedRules

/-! ### Finite Conjunctions, Finitary Entailment, and the Deduction Theorem -/

section Deduction

variable {P : Type u} {V : Type v}

/-- Conjunction of a finite list of formulas, defaulting to $\top$ on the empty list. -/
@[simp, grind =]
def conjList : List (Formula P V) → Formula P V
  | [] => .top
  | φ :: l => φ.and (conjList l)

/-- `conjList l` is modal iff every member of `l` is modal. -/
@[simp, grind =]
lemma isModal_conjList_iff {l : List (Formula P V)} :
    (conjList l).IsModal ↔ ∀ φ ∈ l, φ.IsModal := by
  induction l with
  | nil => simp
  | cons φ t ih => simp [ih]

/-- Every member of a modal list is implied by the conjunction of the list. -/
theorem ckProvable_conjList_imp_mem :
    ∀ {l : List (Formula P V)}, (∀ ψ ∈ l, ψ.IsModal) →
      ∀ {φ : Formula P V}, φ ∈ l → CKProvable ((conjList l).imp φ)
  | [], _, _, h => by simp at h
  | ψ :: t, hl, φ, hmem => by
      have hψ : ψ.IsModal := hl ψ (by simp)
      have ht : ∀ α ∈ t, α.IsModal := fun α hα ↦ hl α (by simp [hα])
      have htm : (conjList t).IsModal := isModal_conjList_iff.2 ht
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact CKProvable.ax_and_elim₁ hψ htm
      · exact ckProvable_imp_trans (CKProvable.ax_and_elim₂ hψ htm)
          (ckProvable_conjList_imp_mem ht hmem)

/-- Conjunction of an appended list implies the conjunction of both halves. -/
theorem ckProvable_conjList_append_imp :
    ∀ {l₁ l₂ : List (Formula P V)}, (∀ φ ∈ l₁, φ.IsModal) → (∀ φ ∈ l₂, φ.IsModal) →
      CKProvable ((conjList (l₁ ++ l₂)).imp ((conjList l₁).and (conjList l₂)))
  | [], l₂, _, h₂ => by
      have hm₂ : (conjList l₂).IsModal := isModal_conjList_iff.2 h₂
      exact ckProvable_and_pair
        (CKProvable.mp (CKProvable.ax_k trivial hm₂) CKProvable.ax_top_intro)
        (ckProvable_id hm₂)
  | φ :: t, l₂, h₁, h₂ => by
      have hφ : φ.IsModal := h₁ φ (by simp)
      have ht : ∀ α ∈ t, α.IsModal := fun α hα ↦ h₁ α (by simp [hα])
      have ih := ckProvable_conjList_append_imp ht h₂
      have htm : (conjList t).IsModal := isModal_conjList_iff.2 ht
      have hm₂ : (conjList l₂).IsModal := isModal_conjList_iff.2 h₂
      have hmapp : (conjList (t ++ l₂)).IsModal := by
        rw [isModal_conjList_iff]; intro α hα
        simp only [List.mem_append] at hα
        exact hα.elim (fun h ↦ ht α h) (fun h ↦ h₂ α h)
      have hfst : CKProvable ((φ.and (conjList (t ++ l₂))).imp (φ.and (conjList t))) :=
        ckProvable_and_imp_right hφ (ckProvable_imp_trans ih (CKProvable.ax_and_elim₁ htm hm₂))
      have hsnd : CKProvable ((φ.and (conjList (t ++ l₂))).imp (conjList l₂)) :=
        ckProvable_imp_trans (CKProvable.ax_and_elim₂ hφ hmapp)
          (ckProvable_imp_trans ih (CKProvable.ax_and_elim₂ htm hm₂))
      exact ckProvable_and_pair hfst hsnd

/-- List-level deduction theorem for `CKProvable`. -/
theorem CKProvable.deduct {φ ψ : Formula P V} {Γ : List (Formula P V)}
    (h : CKProvable ((conjList (φ :: Γ)).imp ψ)) :
    CKProvable ((conjList Γ).imp (φ.imp ψ)) :=
  ckProvable_imp_swap (ckProvable_curry h)

/-- Converse list-level deduction rule: moving a premise from the consequent implication back into
the context list. -/
theorem ckProvable_deduct_converse {φ ψ : Formula P V} {Γ : List (Formula P V)}
    (h : CKProvable ((conjList Γ).imp (φ.imp ψ))) :
    CKProvable ((conjList (φ :: Γ)).imp ψ) :=
  ckProvable_uncurry (ckProvable_imp_swap h)

/-- Finitary derivability from a set of modal assumptions `S` in $\mathsf{CK}$. -/
def CKEntails (S : Set (Formula P V)) (φ : Formula P V) : Prop :=
  ∃ l : List (Formula P V), (∀ ψ ∈ l, ψ ∈ S) ∧ CKProvable ((conjList l).imp φ)

/-- Definitional characterization of `CKEntails`. -/
lemma ckEntails_iff (S : Set (Formula P V)) (φ : Formula P V) :
    CKEntails S φ ↔
      ∃ l : List (Formula P V), (∀ ψ ∈ l, ψ ∈ S) ∧ CKProvable ((conjList l).imp φ) :=
  Iff.rfl

namespace CKEntails

/-- Every entailed formula is modal. -/
lemma isModal {S : Set (Formula P V)} {φ : Formula P V} (h : CKEntails S φ) : φ.IsModal := by
  obtain ⟨_, _, hp⟩ := h
  exact hp.isModal.2

/-- Every $\mathsf{CK}$-theorem is entailed by any premise set. -/
lemma of_ckProvable {S : Set (Formula P V)} {φ : Formula P V} (h : CKProvable φ) :
    CKEntails S φ :=
  ⟨[], fun _ hmem ↦ by simp at hmem, CKProvable.mp (CKProvable.ax_k h.isModal trivial) h⟩

/-- Any modal member of `S` is entailed by `S`. -/
lemma mem {S : Set (Formula P V)} {φ : Formula P V} (hφ : φ.IsModal) (hmem : φ ∈ S) :
    CKEntails S φ :=
  ⟨[φ], fun ψ hψ ↦ by simp only [List.mem_singleton] at hψ; subst hψ; exact hmem,
    CKProvable.ax_and_elim₁ hφ trivial⟩

/-- Monotonicity of `CKEntails` in the premise set. -/
lemma mono {S T : Set (Formula P V)} (hST : S ⊆ T) {φ : Formula P V}
    (h : CKEntails S φ) : CKEntails T φ :=
  let ⟨l, hl, hp⟩ := h
  ⟨l, fun ψ hψ ↦ hST (hl ψ hψ), hp⟩

/-- Modus ponens for `CKEntails`. -/
lemma mp {S : Set (Formula P V)} {φ ψ : Formula P V}
    (h₁ : CKEntails S (φ.imp ψ)) (h₂ : CKEntails S φ) : CKEntails S ψ := by
  obtain ⟨l₁, hl₁, hp₁⟩ := h₁
  obtain ⟨l₂, hl₂, hp₂⟩ := h₂
  have hm₁ : ∀ α ∈ l₁, α.IsModal :=
    isModal_conjList_iff.1 hp₁.isModal.1
  have hm₂ : ∀ α ∈ l₂, α.IsModal :=
    isModal_conjList_iff.1 hp₂.isModal.1
  have hclm₁ : (conjList l₁).IsModal := isModal_conjList_iff.2 hm₁
  have hclm₂ : (conjList l₂).IsModal := isModal_conjList_iff.2 hm₂
  have happ := ckProvable_conjList_append_imp hm₁ hm₂
  have hleft : CKProvable ((conjList (l₁ ++ l₂)).imp (φ.imp ψ)) :=
    ckProvable_imp_trans (ckProvable_imp_trans happ (CKProvable.ax_and_elim₁ hclm₁ hclm₂)) hp₁
  have hright : CKProvable ((conjList (l₁ ++ l₂)).imp φ) :=
    ckProvable_imp_trans (ckProvable_imp_trans happ (CKProvable.ax_and_elim₂ hclm₁ hclm₂)) hp₂
  refine ⟨l₁ ++ l₂, fun α hα ↦ ?_, ckProvable_mp_imp hleft hright⟩
  simp only [List.mem_append] at hα
  exact hα.elim (hl₁ α) (hl₂ α)

private lemma exists_sublist_imp_of_insert {S : Set (Formula P V)} {φ : Formula P V}
    (hφ : φ.IsModal) :
    ∀ {l : List (Formula P V)}, (∀ χ ∈ l, χ ∈ insert φ S) → (∀ χ ∈ l, χ.IsModal) →
      ∃ l' : List (Formula P V), (∀ χ ∈ l', χ ∈ S) ∧ (∀ χ ∈ l', χ.IsModal) ∧
        CKProvable ((conjList l').imp (φ.imp (conjList l)))
  | [], _, _ => ⟨[], fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      CKProvable.ax_k trivial hφ⟩
  | χ :: t, hmem, hm => by
      have hχm : χ.IsModal := hm χ (by simp)
      have htm : ∀ α ∈ t, α.IsModal := fun α hα ↦ hm α (by simp [hα])
      obtain ⟨t', ht'S, ht'm, ht'p⟩ :=
        exists_sublist_imp_of_insert hφ (fun α hα ↦ hmem α (by simp [hα])) htm
      have ht'cm : (conjList t').IsModal := isModal_conjList_iff.2 ht'm
      rcases hmem χ (by simp) with rfl | hχS
      · refine ⟨t', ht'S, ht'm, ckProvable_imp_and_of_imp ?_ ht'p⟩
        exact CKProvable.mp (CKProvable.ax_k (by simp [hχm]) ht'cm) (ckProvable_id hχm)
      · refine ⟨χ :: t', fun α hα ↦ ?_, fun α hα ↦ ?_, ckProvable_imp_and_of_imp ?_ ?_⟩
        · simp only [List.mem_cons] at hα
          exact hα.elim (fun h ↦ h ▸ hχS) (ht'S α)
        · simp only [List.mem_cons] at hα
          exact hα.elim (fun h ↦ h ▸ hχm) (ht'm α)
        · exact ckProvable_imp_trans (CKProvable.ax_and_elim₁ hχm ht'cm)
            (CKProvable.ax_k hχm hφ)
        · exact ckProvable_imp_trans (CKProvable.ax_and_elim₂ hχm ht'cm) ht'p

/-- Deduction theorem for `CKEntails`: from `insert φ S ⊢ ψ` infer `S ⊢ φ → ψ`. -/
lemma deduct {S : Set (Formula P V)} {φ ψ : Formula P V} (hφ : φ.IsModal)
    (h : CKEntails (insert φ S) ψ) : CKEntails S (φ.imp ψ) := by
  obtain ⟨l, hl, hp⟩ := h
  have hlm : ∀ χ ∈ l, χ.IsModal := isModal_conjList_iff.1 hp.isModal.1
  obtain ⟨l', hl'S, _, hl'p⟩ := exists_sublist_imp_of_insert hφ hl hlm
  exact ⟨l', hl'S, ckProvable_imp_trans hl'p (ckProvable_imp_weaken hφ hp)⟩

end CKEntails

/-- Alias for the finite-context deduction theorem `CKEntails.deduct`. -/
theorem ckProvable_deduction {S : Set (Formula P V)} {φ ψ : Formula P V} (hφ : φ.IsModal)
    (h : CKEntails (insert φ S) ψ) : CKEntails S (φ.imp ψ) :=
  CKEntails.deduct hφ h

/-- Entailment from the empty set coincides with `CKProvable`. -/
theorem ckEntails_empty_iff {φ : Formula P V} :
    CKEntails (∅ : Set (Formula P V)) φ ↔ CKProvable φ := by
  constructor
  · rintro ⟨l, hl, hp⟩
    cases l with
    | nil => exact CKProvable.mp hp CKProvable.ax_top_intro
    | cons α _ => exact (hl α (by simp)).elim
  · exact CKEntails.of_ckProvable

end Deduction

/-! ### Soundness under Mendler--de Paiva Semantics -/

section Soundness

variable {P : Type u} {V : Type v}

/-- Soundness of $\mathsf{CK}$ under Mendler--de Paiva fallible-world semantics for arbitrary
admissible variable valuations. -/
theorem CKProvable.sound_truthSetMdP [DecidableEq V] {φ : Formula P V} (h : CKProvable φ)
    (M : CKModel.{u, w} P) (env : V → Set M.W) (henv : ∀ y : V, M.IsMdPAdmissible (env y)) :
    φ.truthSetMdP M env = Set.univ := by
  have hadm : ∀ {ψ : Formula P V}, ψ.IsModal → M.IsMdPAdmissible (ψ.truthSetMdP M env) :=
    fun hm ↦ Formula.truthSetMdP_isMdPAdmissible M hm.isWf fun y _ ↦ henv y
  induction h with
  | ax_k hφ _ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp]
      intro v _ hv u hvu _
      exact (hadm hφ).isPersistent hvu hv
  | ax_s _ _ _ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp]
      intro v₁ _ hv₁ v₂ hv₁₂ hv₂ v₃ hv₂₃ hv₃
      exact hv₁ v₃ (M.le_trans hv₁₂ hv₂₃) hv₃ v₃ (M.le_refl v₃) (hv₂ v₃ hv₂₃ hv₃)
  | ax_and_elim₁ _ _ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp, Formula.truthSetMdP_and]
      intro _ _ ⟨h₁, _⟩; exact h₁
  | ax_and_elim₂ _ _ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp, Formula.truthSetMdP_and]
      intro _ _ ⟨_, h₂⟩; exact h₂
  | ax_and_intro hφ _ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp, Formula.truthSetMdP_and]
      intro v₁ _ hv₁ v₂ hv₁₂ hv₂
      exact ⟨(hadm hφ).isPersistent hv₁₂ hv₁, hv₂⟩
  | ax_or_intro₁ _ _ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp, Formula.truthSetMdP_or]
      intro _ _ hv; exact Or.inl hv
  | ax_or_intro₂ _ _ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp, Formula.truthSetMdP_or]
      intro _ _ hv; exact Or.inr hv
  | ax_or_elim _ _ _ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp, Formula.truthSetMdP_or]
      intro v₁ _ hv₁ v₂ hv₁₂ hv₂ v₃ hv₂₃ hv₃
      rcases hv₃ with hφ | hψ
      · exact hv₁ v₃ (M.le_trans hv₁₂ hv₂₃) hφ
      · exact hv₂ v₃ hv₂₃ hψ
  | ax_bot_elim hφ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp, Formula.truthSetMdP_bot]
      intro v _ hv; exact (hadm hφ).fallible_subset hv
  | ax_top_intro => exact rfl
  | ax_neg_intro _ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp, Formula.truthSetMdP_neg,
        Formula.truthSetMdP_bot]
      intro _ _ h; exact h
  | ax_neg_elim _ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp, Formula.truthSetMdP_neg,
        Formula.truthSetMdP_bot]
      intro _ _ h; exact h
  | ax_k_box _ _ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp, Formula.truthSetMdP_box]
      intro v₁ _ hv₁ v₂ hv₁₂ hv₂ v₃ u hv₂₃ hr
      exact hv₁ v₃ u (M.le_trans hv₁₂ hv₂₃) hr u (M.le_refl u) (hv₂ v₃ u hv₂₃ hr)
  | ax_k_dia _ _ =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_imp, Formula.truthSetMdP_box,
        Formula.truthSetMdP_dia]
      intro v₁ _ hv₁ v₂ hv₁₂ hv₂ v₃ hv₂₃
      rcases hv₂ v₃ hv₂₃ with hbot | ⟨u, hr, hu⟩
      · exact Or.inl hbot
      · exact Or.inr ⟨u, hr, hv₁ v₃ u (M.le_trans hv₁₂ hv₂₃) hr u (M.le_refl u) hu⟩
  | nec _ ih =>
      ext x; simp only [Set.mem_univ, iff_true, Formula.truthSetMdP_box]
      intro _ u _ _; rw [ih]; trivial
  | mp _ _ ih₁ ih₂ =>
      ext x; simp only [Set.mem_univ, iff_true]
      have h₁ : x ∈ Set.univ := trivial
      have h₂ : x ∈ Set.univ := trivial
      rw [← ih₁] at h₁
      rw [← ih₂] at h₂
      exact h₁ x (M.le_refl x) h₂

/-- Soundness under `truthSetMdP` when admissibility is only assumed on `φ.freeVars`. -/
theorem CKProvable.sound_truthSetMdP_of_freeVars [DecidableEq V] {φ : Formula P V}
    (h : CKProvable φ) (M : CKModel.{u, w} P) (env : V → Set M.W)
    (henv : ∀ y ∈ φ.freeVars, M.IsMdPAdmissible (env y)) :
    φ.truthSetMdP M env = Set.univ := by
  let env' : V → Set M.W := fun y ↦ if y ∈ φ.freeVars then env y else M.fallible
  have henv' : ∀ y : V, M.IsMdPAdmissible (env' y) := fun y ↦ by
    dsimp [env']; split_ifs with hy
    · exact henv y hy
    · exact M.isMdPAdmissible_fallible
  have hcongr : φ.truthSetMdP M env = φ.truthSetMdP M env' :=
    Formula.truthSetMdP_congr M fun y hy ↦ by dsimp [env']; exact (ite_eq_left hy).symm
  rw [hcongr]
  exact h.sound_truthSetMdP M env' henv'

/-- Soundness under `truthSetMdP` for closed formulas under any variable valuation. -/
theorem CKProvable.sound_truthSetMdP_of_isClosed [DecidableEq V] {φ : Formula P V}
    (h : CKProvable φ) (hc : φ.IsClosed) (M : CKModel.{u, w} P) (env : V → Set M.W) :
    φ.truthSetMdP M env = Set.univ :=
  h.sound_truthSetMdP_of_freeVars M env fun y hy ↦ by
    rw [(Formula.isClosed_iff φ).1 hc] at hy; simp at hy

/-- Soundness under literal semantics `truthSet` when `M.fallible = ∅`. -/
theorem CKProvable.sound_truthSet_of_fallible_eq_empty [DecidableEq V] {φ : Formula P V}
    (h : CKProvable φ) (M : CKModel.{u, w} P) (hbot : M.fallible = ∅) (env : V → Set M.W)
    (henv : ∀ y : V, M.IsMdPAdmissible (env y)) :
    φ.truthSet M env = Set.univ := by
  rw [Formula.truthSet_eq_truthSetMdP_of_fallible_eq_empty hbot env φ]
  exact h.sound_truthSetMdP M env henv

/-- Consistency of $\mathsf{CK}$: $\bot$ is not `CKProvable`. -/
theorem ckProvable_not_bot : ¬ CKProvable (.bot : Formula P V) := by
  classical
  intro hbot
  let M : CKModel.{u, 0} P :=
    { W := PUnit, fallible := ∅, le := fun _ _ ↦ True, le_refl := fun _ ↦ trivial,
      le_trans := fun _ _ ↦ trivial, rel := ∅, val := fun _ ↦ Set.univ,
      val_mono := fun _ _ _ _ _ ↦ trivial, fallible_subset_val := fun _ ↦ Set.empty_subset _,
      fallible_closed_le := fun _ _ _ h ↦ h.elim, fallible_closed_rel := fun _ _ _ h ↦ h.elim }
  have heq := hbot.sound_truthSetMdP_of_isClosed (by rw [Formula.isClosed_iff]; rfl) M (fun _ ↦ ∅)
  have hmem : PUnit.unit ∈ (.bot : Formula P V).truthSetMdP M (fun _ ↦ ∅) := by rw [heq]; trivial
  exact hmem

end Soundness

/-! ### Failure of Theorem 2 under Literal Semantics (`truthSet`) on Fallible Models -/

section LiteralCounterexample

/-- One-world fallible $\mathsf{CK}$-model with `W = PUnit`, `fallible = Set.univ`, `rel = ∅`,
and `val _ = Set.univ`. -/
def oneWorldFallibleCKModel (P : Type u) : CKModel.{u, 0} P where
  W := PUnit
  fallible := Set.univ
  le := fun _ _ ↦ True
  le_refl := fun _ ↦ trivial
  le_trans := fun _ _ ↦ trivial
  rel := ∅
  val := fun _ ↦ Set.univ
  val_mono := fun _ _ _ _ _ ↦ trivial
  fallible_subset_val := fun _ _ _ ↦ trivial
  fallible_closed_le := fun _ _ _ _ ↦ trivial
  fallible_closed_rel := fun _ _ h _ ↦ h.elim

/-- Both $\bot \to \neg P$ and $\bot \to \Diamond P$ are `CKProvable` closed modal formulas. -/
theorem ckProvable_bot_imp_neg_and_dia {P : Type u} {V : Type v} (p : P) :
    CKProvable (Formula.bot.imp (.neg (.prop p)) : Formula P V) ∧
    CKProvable (Formula.bot.imp (.dia (.prop p)) : Formula P V) :=
  ⟨CKProvable.ax_bot_elim (by simp), CKProvable.ax_bot_elim (by simp)⟩

/-- On `oneWorldFallibleCKModel`, both $\bot \to \neg P$ and $\bot \to \Diamond P$ are
`CKProvable` (and closed) yet fail at `PUnit.unit` under the literal negation and diamond clauses
of `Formula.truthSet`. -/
theorem not_sound_truthSet_oneWorldFallible {P : Type u} {V : Type v} [DecidableEq V]
    (p : P) (env : V → Set (oneWorldFallibleCKModel P).W) :
    let M := oneWorldFallibleCKModel P
    let φ₁ : Formula P V := Formula.bot.imp (.neg (.prop p))
    let φ₂ : Formula P V := Formula.bot.imp (.dia (.prop p))
    CKProvable φ₁ ∧ φ₁.IsClosed ∧ PUnit.unit ∉ φ₁.truthSet M env ∧ φ₁.truthSet M env ≠ Set.univ ∧
    CKProvable φ₂ ∧ φ₂.IsClosed ∧ PUnit.unit ∉ φ₂.truthSet M env ∧
      φ₂.truthSet M env ≠ Set.univ := by
  intro M φ₁ φ₂
  have h₁ : PUnit.unit ∉ φ₁.truthSet M env := by
    intro h
    have hneg := h PUnit.unit trivial (by rw [Formula.truthSet_bot]; trivial)
    exact hneg PUnit.unit trivial (by rw [Formula.truthSet_prop]; trivial)
  have h₂ : PUnit.unit ∉ φ₂.truthSet M env := by
    intro h
    obtain ⟨u, hu, _⟩ :=
      (h PUnit.unit trivial (by rw [Formula.truthSet_bot]; trivial)) PUnit.unit trivial
    exact hu
  refine ⟨(ckProvable_bot_imp_neg_and_dia p).1, by rw [Formula.isClosed_iff]; simp [φ₁], h₁, ?_,
    (ckProvable_bot_imp_neg_and_dia p).2, by rw [Formula.isClosed_iff]; simp [φ₂], h₂, ?_⟩
  · intro heq; apply h₁; rw [heq]; trivial
  · intro heq; apply h₂; rw [heq]; trivial

end LiteralCounterexample

/-! ### Prime $\mathsf{CK}$-Theories and Zorn Extension Lemma -/

section PrimeTheories

variable {P : Type u} {V : Type v}

/-- A prime $\mathsf{CK}$-theory is a set of modal formulas containing all $\mathsf{CK}$-theorems
and closed under modus ponens and the disjunction property (allowing $\bot \in \Gamma$). -/
structure IsPrimeCKTheory (Γ : Set (Formula P V)) : Prop where
  isModal : ∀ ⦃φ : Formula P V⦄, φ ∈ Γ → φ.IsModal
  provable : ∀ ⦃φ : Formula P V⦄, CKProvable φ → φ ∈ Γ
  mp : ∀ ⦃φ ψ : Formula P V⦄, φ.imp ψ ∈ Γ → φ ∈ Γ → ψ ∈ Γ
  or_elim : ∀ ⦃φ ψ : Formula P V⦄, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ

/-- Characterization of `IsPrimeCKTheory`. -/
theorem isPrimeCKTheory_iff (Γ : Set (Formula P V)) :
    IsPrimeCKTheory Γ ↔
      (∀ φ ∈ Γ, φ.IsModal) ∧
      (∀ φ, CKProvable φ → φ ∈ Γ) ∧
      (∀ φ ψ, φ.imp ψ ∈ Γ → φ ∈ Γ → ψ ∈ Γ) ∧
      (∀ φ ψ, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ) :=
  ⟨fun hΓ ↦ ⟨fun _ hφ ↦ hΓ.isModal hφ, fun _ hp ↦ hΓ.provable hp,
    fun _ _ h₁ h₂ ↦ hΓ.mp h₁ h₂, fun _ _ h ↦ hΓ.or_elim h⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨fun _ ↦ h₁ _, fun _ ↦ h₂ _, fun _ _ ↦ h₃ _ _, fun _ _ ↦ h₄ _ _⟩⟩

/-- Every prime $\mathsf{CK}$-theory contains every formula entailed by it via `CKEntails`. -/
lemma IsPrimeCKTheory.mem_of_ckEntails {Γ : Set (Formula P V)} (hΓ : IsPrimeCKTheory Γ)
    {φ : Formula P V} (h : CKEntails Γ φ) : φ ∈ Γ := by
  obtain ⟨l, hl, hp⟩ := h
  have hconj : conjList l ∈ Γ := by
    clear hp
    induction l with
    | nil => exact hΓ.provable CKProvable.ax_top_intro
    | cons α t ih =>
        have hα : α ∈ Γ := hl α (by simp)
        have ht : conjList t ∈ Γ := ih (fun β hβ ↦ hl β (by simp [hβ]))
        exact hΓ.mp (hΓ.mp (hΓ.provable (CKProvable.ax_and_intro (hΓ.isModal hα) (hΓ.isModal ht)))
          hα) ht
  exact hΓ.mp (hΓ.provable hp) hconj

/-- A prime $\mathsf{CK}$-theory contains $\Box(\mathrm{conjList}\; l)$ whenever it contains
$\Box \alpha$ for all $\alpha \in l$. -/
lemma IsPrimeCKTheory.box_conjList_mem {Γ : Set (Formula P V)} (hΓ : IsPrimeCKTheory Γ) :
    ∀ {l : List (Formula P V)}, (∀ α ∈ l, α.box ∈ Γ) → (conjList l).box ∈ Γ
  | [], _ => hΓ.provable (CKProvable.nec CKProvable.ax_top_intro)
  | α :: t, hl => by
      have hα : α.box ∈ Γ := hl α (by simp)
      have ht : (conjList t).box ∈ Γ := hΓ.box_conjList_mem (fun β hβ ↦ hl β (by simp [hβ]))
      have hαm : α.IsModal := by simpa using hΓ.isModal hα
      have htm : (conjList t).IsModal := by simpa using hΓ.isModal ht
      exact hΓ.mp (hΓ.mp (hΓ.provable (ckProvable_box_and hαm htm)) hα) ht

/-- If $\{ \alpha \mid \Box \alpha \in \Gamma \}$ entails $\beta$, then $\Box \beta \in \Gamma$. -/
lemma IsPrimeCKTheory.box_mem_of_ckEntails_boxPreimage {Γ : Set (Formula P V)}
    (hΓ : IsPrimeCKTheory Γ) {β : Formula P V}
    (h : CKEntails { α : Formula P V | α.box ∈ Γ } β) : β.box ∈ Γ := by
  obtain ⟨l, hl, hp⟩ := h
  exact hΓ.mp (hΓ.provable (ckProvable_box_imp hp)) (hΓ.box_conjList_mem hl)

/-- The trivial (fallible) prime $\mathsf{CK}$-theory consisting of all modal formulas. -/
theorem allModal_isPrimeCKTheory : IsPrimeCKTheory { φ : Formula P V | φ.IsModal } where
  isModal _ h := h
  provable _ h := h.isModal
  mp _ _ h₁ _ := h₁.2
  or_elim _ _ h := Or.inl (And.left h)

private lemma exists_chain_mem_of_list_subset_sUnion {α : Type*}
    {c : Set (Set α)} (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ {l : List α}, (∀ x ∈ l, x ∈ ⋃₀ c) → ∃ s ∈ c, ∀ x ∈ l, x ∈ s
  | [], _ => let ⟨s, hs⟩ := hne; ⟨s, hs, fun _ h ↦ by simp at h⟩
  | x :: t, hl => by
      obtain ⟨s₁, hs₁, hxs₁⟩ := hl x (by simp)
      obtain ⟨s₂, hs₂, hts₂⟩ := exists_chain_mem_of_list_subset_sUnion hc hne (l := t)
        (fun y hy ↦ hl y (by simp [hy]))
      rcases hc.total hs₁ hs₂ with h₁₂ | h₂₁
      · refine ⟨s₂, hs₂, ?_⟩
        intro y hy
        simp only [List.mem_cons] at hy
        exact hy.elim (fun h ↦ h ▸ h₁₂ hxs₁) (hts₂ y)
      · refine ⟨s₁, hs₁, ?_⟩
        intro y hy
        simp only [List.mem_cons] at hy
        exact hy.elim (fun h ↦ h ▸ hxs₁) (fun h ↦ h₂₁ (hts₂ y h))

/-- Zorn extension lemma: any modal set `S` not entailing modal `χ` extends to a prime
$\mathsf{CK}$-theory avoiding `χ`. -/
theorem exists_primeCKTheory_avoiding {S : Set (Formula P V)} {χ : Formula P V}
    (hS : ∀ ψ ∈ S, ψ.IsModal) (hχ : χ.IsModal) (hne : ¬ CKEntails S χ) :
    ∃ Γ : Set (Formula P V), IsPrimeCKTheory Γ ∧ S ⊆ Γ ∧ χ ∉ Γ := by
  let C : Set (Set (Formula P V)) :=
    { Γ | S ⊆ Γ ∧ (∀ ψ ∈ Γ, ψ.IsModal) ∧ ¬ CKEntails Γ χ }
  have hSC : S ∈ C := ⟨Set.Subset.rfl, hS, hne⟩
  have hzorn : ∃ Γ, S ⊆ Γ ∧ Maximal (· ∈ C) Γ := by
    refine zorn_subset_nonempty C (fun c hcS hchain hcne ↦ ?_) S hSC
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s₀, hs₀⟩ := hcne
      exact (hcS hs₀).1.trans (Set.subset_sUnion_of_mem hs₀)
    · rintro ψ ⟨s, hs, hψ⟩
      exact (hcS hs).2.1 ψ hψ
    · rintro ⟨l, hl, hp⟩
      obtain ⟨s, hs, hls⟩ := exists_chain_mem_of_list_subset_sUnion hchain hcne hl
      exact (hcS hs).2.2 ⟨l, hls, hp⟩
  obtain ⟨Γ, hSΓ, hmax⟩ := hzorn
  have hΓC : Γ ∈ C := hmax.prop
  have hmax_mem : ∀ {φ : Formula P V}, φ.IsModal → CKEntails Γ φ → φ ∈ Γ := by
    intro φ hφ hent
    have hC' : insert φ Γ ∈ C := by
      refine ⟨hSΓ.trans (Set.subset_insert φ Γ), fun ψ hψ ↦ ?_, fun hcontra ↦ ?_⟩
      · rcases hψ with rfl | hψ
        · exact hφ
        · exact hΓC.2.1 ψ hψ
      · exact hΓC.2.2 (CKEntails.mp (CKEntails.deduct hφ hcontra) hent)
    exact hmax.eq_of_subset hC' (Set.subset_insert φ Γ) ▸ Set.mem_insert φ Γ
  refine ⟨Γ, ⟨fun _ hψ ↦ hΓC.2.1 _ hψ, fun _ hp ↦ hmax_mem hp.isModal (CKEntails.of_ckProvable hp),
    fun φ ψ h₁ h₂ ↦ hmax_mem (hΓC.2.1 _ h₁).2
      (CKEntails.mp (CKEntails.mem (hΓC.2.1 _ h₁) h₁) (CKEntails.mem (hΓC.2.1 _ h₂) h₂)),
    fun φ ψ hor ↦ ?_⟩, hSΓ, fun hχΓ ↦ hΓC.2.2 (CKEntails.mem hχ hχΓ)⟩
  have hφm : φ.IsModal := (hΓC.2.1 _ hor).1
  have hψm : ψ.IsModal := (hΓC.2.1 _ hor).2
  by_contra hneither
  have hφn : φ ∉ Γ := fun h ↦ hneither (Or.inl h)
  have hψn : ψ ∉ Γ := fun h ↦ hneither (Or.inr h)
  have hent₁ : CKEntails (insert φ Γ) χ := by
    by_contra hnc
    have hC' : insert φ Γ ∈ C :=
      ⟨hSΓ.trans (Set.subset_insert φ Γ), fun α hα ↦ by
        rcases hα with rfl | hα
        · exact hφm
        · exact hΓC.2.1 α hα, hnc⟩
    exact hφn (hmax.eq_of_subset hC' (Set.subset_insert φ Γ) ▸ Set.mem_insert φ Γ)
  have hent₂ : CKEntails (insert ψ Γ) χ := by
    by_contra hnc
    have hC' : insert ψ Γ ∈ C :=
      ⟨hSΓ.trans (Set.subset_insert ψ Γ), fun α hα ↦ by
        rcases hα with rfl | hα
        · exact hψm
        · exact hΓC.2.1 α hα, hnc⟩
    exact hψn (hmax.eq_of_subset hC' (Set.subset_insert ψ Γ) ▸ Set.mem_insert ψ Γ)
  have hor_ent : CKEntails Γ ((φ.or ψ).imp χ) :=
    CKEntails.mp
      (CKEntails.mp (CKEntails.of_ckProvable (CKProvable.ax_or_elim hφm hψm hχ))
        (CKEntails.deduct hφm hent₁))
      (CKEntails.deduct hψm hent₂)
  exact hΓC.2.2 (CKEntails.mp hor_ent (CKEntails.mem ⟨hφm, hψm⟩ hor))

end PrimeTheories

/-! ### Canonical $\mathsf{CK}$-Model, Truth Lemma, and Theorem 2 -/

section CanonicalModel

/-- Worlds of the canonical $\mathsf{CK}$-model: pairs `(Γ, o)` of a prime $\mathsf{CK}$-theory
`Γ` and an optional modal formula `ψ` with `◇ψ ∉ Γ`. -/
abbrev CanonicalCKWorld (P : Type u) (V : Type v) : Type (max u v) :=
  { p : Set (Formula P V) × Option (Formula P V) //
    IsPrimeCKTheory p.1 ∧ ∀ ψ : Formula P V, p.2 = some ψ → ψ.IsModal ∧ Formula.dia ψ ∉ p.1 }

namespace CanonicalCKWorld

variable {P : Type u} {V : Type v}

/-- Construct a canonical world `(Γ, none)` from a prime $\mathsf{CK}$-theory `Γ`. -/
abbrev ofPrime (Γ : Set (Formula P V)) (hΓ : IsPrimeCKTheory Γ) : CanonicalCKWorld P V :=
  ⟨(Γ, none), hΓ, fun _ h ↦ by cases h⟩

/-- Construct a canonical world `(Γ, some ψ)` forbidding `ψ` in modal successors. -/
abbrev ofForbid (Γ : Set (Formula P V)) (hΓ : IsPrimeCKTheory Γ)
    (ψ : Formula P V) (hψ : ψ.IsModal) (hdia : ψ.dia ∉ Γ) : CanonicalCKWorld P V :=
  ⟨(Γ, some ψ), hΓ, fun _ h ↦ by cases h; exact ⟨hψ, hdia⟩⟩

end CanonicalCKWorld

/-- The canonical bi-relational $\mathsf{CK}$-model over `P` and `V`. -/
def canonicalCKModel (P : Type u) (V : Type v) : CKModel.{u, max u v} P where
  W := CanonicalCKWorld P V
  fallible := { w | .bot ∈ w.1.1 }
  le w v := w.1.1 ⊆ v.1.1
  le_refl _ := Set.Subset.rfl
  le_trans h₁ h₂ := Set.Subset.trans h₁ h₂
  rel := { p | (∀ φ : Formula P V, .box φ ∈ p.1.1.1 → φ ∈ p.2.1.1) ∧
               (∀ ψ : Formula P V, p.1.1.2 = some ψ → ψ ∉ p.2.1.1) }
  val p := { w | .prop p ∈ w.1.1 }
  val_mono _ _ _ hle hw := hle hw
  fallible_subset_val p w hw :=
    w.2.1.mp (w.2.1.provable (CKProvable.ax_bot_elim (by simp))) hw
  fallible_closed_le _ _ hle hw := hle hw
  fallible_closed_rel w v hrel hw := by
    have hboxbot : Formula.box (.bot : Formula P V) ∈ w.1.1 :=
      w.2.1.mp (w.2.1.provable (CKProvable.ax_bot_elim (by simp))) hw
    exact hrel.1 .bot hboxbot

/-- The carrier type of `canonicalCKModel P V` is `CanonicalCKWorld P V`. -/
@[simp] lemma canonicalCKModel_W (P : Type u) (V : Type v) :
    (canonicalCKModel P V).W = CanonicalCKWorld P V := rfl

/-- The fallible world set of `canonicalCKModel P V` consists of theories containing $\bot$. -/
@[simp] lemma canonicalCKModel_fallible (P : Type u) (V : Type v) :
    (canonicalCKModel P V).fallible = { w | .bot ∈ w.1.1 } := rfl

/-- The intuitionistic preorder of `canonicalCKModel P V` is theory inclusion. -/
@[simp] lemma canonicalCKModel_le (P : Type u) (V : Type v) (w v : CanonicalCKWorld P V) :
    (canonicalCKModel P V).le w v ↔ w.1.1 ⊆ v.1.1 := Iff.rfl

/-- Characterization of the modal accessibility relation of `canonicalCKModel P V`. -/
@[simp] lemma canonicalCKModel_rel (P : Type u) (V : Type v) (w v : CanonicalCKWorld P V) :
    (w, v) ∈ (canonicalCKModel P V).rel ↔
      (∀ φ : Formula P V, .box φ ∈ w.1.1 → φ ∈ v.1.1) ∧
      (∀ ψ : Formula P V, w.1.2 = some ψ → ψ ∉ v.1.1) := Iff.rfl

/-- The proposition valuation of `canonicalCKModel P V` at symbol `p`. -/
@[simp] lemma canonicalCKModel_val (P : Type u) (V : Type v) (p : P) :
    (canonicalCKModel P V).val p = { w | .prop p ∈ w.1.1 } := rfl

/-- Canonical variable valuation on `canonicalCKModel P V`. -/
def canonicalEnv (P : Type u) (V : Type v) : V → Set (canonicalCKModel P V).W :=
  fun x ↦ { w | .var x ∈ w.1.1 }

/-- Unfolding of `canonicalEnv` at variable `x`. -/
@[simp] lemma canonicalEnv_apply (P : Type u) (V : Type v) (x : V) :
    canonicalEnv P V x = { w | .var x ∈ w.1.1 } := rfl

/-- Every canonical variable valuation set is Mendler--de Paiva admissible. -/
theorem canonicalEnv_isMdPAdmissible (P : Type u) (V : Type v) (x : V) :
    (canonicalCKModel P V).IsMdPAdmissible (canonicalEnv P V x) :=
  ⟨fun _ _ hle hw ↦ hle hw, fun w hw ↦
    w.2.1.mp (w.2.1.provable (CKProvable.ax_bot_elim (by simp))) hw⟩

/-- Truth Lemma for `canonicalCKModel` under Mendler--de Paiva semantics `truthSetMdP`. -/
theorem canonicalCKModel_truthSetMdP_iff {P : Type u} {V : Type v} [DecidableEq V]
    {φ : Formula P V} (hm : φ.IsModal) (w : (canonicalCKModel P V).W) :
    w ∈ φ.truthSetMdP (canonicalCKModel P V) (canonicalEnv P V) ↔ φ ∈ w.1.1 := by
  induction φ generalizing w with
  | prop p => rfl
  | var x => rfl
  | bot => rfl
  | top =>
      simp only [Formula.truthSetMdP_top, Set.mem_univ, true_iff]
      exact w.2.1.provable CKProvable.ax_top_intro
  | neg ψ ih =>
      have hψ : ψ.IsModal := hm
      simp only [Formula.truthSetMdP_neg, ih hψ]
      constructor
      · intro h
        by_contra hnot
        have hnot_imp : ψ.imp .bot ∉ w.1.1 := fun himp ↦
          hnot (w.2.1.mp (w.2.1.provable (CKProvable.ax_neg_intro hψ)) himp)
        have hne : ¬ CKEntails (insert ψ w.1.1) (.bot : Formula P V) := fun hent ↦
          hnot_imp (w.2.1.mem_of_ckEntails (CKEntails.deduct hψ hent))
        have hS : ∀ α ∈ insert ψ w.1.1, α.IsModal := fun α hα ↦ by
          rcases hα with rfl | hα
          · exact hψ
          · exact w.2.1.isModal hα
        obtain ⟨Γ, hΓ, hsub, hbot⟩ := exists_primeCKTheory_avoiding hS (by simp) hne
        let v := CanonicalCKWorld.ofPrime Γ hΓ
        exact hbot (h v (fun α hα ↦ hsub (Set.mem_insert_of_mem ψ hα))
          (hsub (Set.mem_insert ψ w.1.1)))
      · intro hneg v hle hvψ
        exact v.2.1.mp (v.2.1.mp (v.2.1.provable (CKProvable.ax_neg_elim hψ)) (hle hneg)) hvψ
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [Formula.truthSetMdP_and, Set.mem_inter_iff, ih₁ hm.1, ih₂ hm.2]
      exact ⟨fun ⟨h₁, h₂⟩ ↦
          w.2.1.mp (w.2.1.mp (w.2.1.provable (CKProvable.ax_and_intro hm.1 hm.2)) h₁) h₂,
        fun h ↦ ⟨w.2.1.mp (w.2.1.provable (CKProvable.ax_and_elim₁ hm.1 hm.2)) h,
          w.2.1.mp (w.2.1.provable (CKProvable.ax_and_elim₂ hm.1 hm.2)) h⟩⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [Formula.truthSetMdP_or, Set.mem_union, ih₁ hm.1, ih₂ hm.2]
      constructor
      · intro h
        rcases h with h₁ | h₂
        · exact w.2.1.mp (w.2.1.provable (CKProvable.ax_or_intro₁ hm.1 hm.2)) h₁
        · exact w.2.1.mp (w.2.1.provable (CKProvable.ax_or_intro₂ hm.1 hm.2)) h₂
      · exact fun h ↦ w.2.1.or_elim h
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [Formula.truthSetMdP_imp, ih₁ hm.1, ih₂ hm.2]
      constructor
      · intro h
        by_contra hnot
        have hne : ¬ CKEntails (insert ψ₁ w.1.1) ψ₂ := fun hent ↦
          hnot (w.2.1.mem_of_ckEntails (CKEntails.deduct hm.1 hent))
        have hS : ∀ α ∈ insert ψ₁ w.1.1, α.IsModal := fun α hα ↦ by
          rcases hα with rfl | hα
          · exact hm.1
          · exact w.2.1.isModal hα
        obtain ⟨Γ, hΓ, hsub, hψ₂⟩ := exists_primeCKTheory_avoiding hS hm.2 hne
        let v := CanonicalCKWorld.ofPrime Γ hΓ
        exact hψ₂ (h v (fun α hα ↦ hsub (Set.mem_insert_of_mem ψ₁ hα))
          (hsub (Set.mem_insert ψ₁ w.1.1)))
      · intro himp v hle hv₁
        exact v.2.1.mp (hle himp) hv₁
  | box ψ ih =>
      have hψ : ψ.IsModal := hm
      simp only [Formula.truthSetMdP_box, ih hψ]
      constructor
      · intro h
        by_contra hnot
        let S : Set (Formula P V) := { α | α.box ∈ w.1.1 }
        have hne : ¬ CKEntails S ψ := fun hent ↦
          hnot (w.2.1.box_mem_of_ckEntails_boxPreimage hent)
        have hS : ∀ α ∈ S, α.IsModal := fun α (hα : α.box ∈ w.1.1) ↦ by
          simpa using w.2.1.isModal hα
        obtain ⟨Γ, hΓ, hsub, hψn⟩ := exists_primeCKTheory_avoiding hS hψ hne
        let v := CanonicalCKWorld.ofPrime w.1.1 w.2.1
        let u := CanonicalCKWorld.ofPrime Γ hΓ
        have hrel : (v, u) ∈ (canonicalCKModel P V).rel :=
          ⟨fun α hα ↦ hsub hα, fun _ hnone ↦ by cases hnone⟩
        exact hψn (h v u Set.Subset.rfl hrel)
      · intro hbox v u hle hrel
        exact hrel.1 ψ (hle hbox)
  | dia ψ ih =>
      have hψ : ψ.IsModal := hm
      simp only [Formula.truthSetMdP_dia, ih hψ]
      constructor
      · intro h
        by_contra hnot
        let v := CanonicalCKWorld.ofForbid w.1.1 w.2.1 ψ hψ hnot
        rcases h v Set.Subset.rfl with hbot | ⟨u, hrel, huψ⟩
        · exact hnot (w.2.1.mp (w.2.1.provable (CKProvable.ax_bot_elim hψ)) hbot)
        · exact hrel.2 ψ rfl huψ
      · intro hdia v hle
        have hv_dia : ψ.dia ∈ v.1.1 := hle hdia
        by_cases hbot : Formula.bot ∈ v.1.1
        · exact Or.inl hbot
        · cases hforb : v.1.2 with
          | none =>
              let u := CanonicalCKWorld.ofPrime { α : Formula P V | α.IsModal }
                allModal_isPrimeCKTheory
              have hrel : (v, u) ∈ (canonicalCKModel P V).rel :=
                ⟨fun α hα ↦ show α.IsModal from v.2.1.isModal (φ := α.box) hα,
                  fun θ hθ ↦ by rw [hforb] at hθ; cases hθ⟩
              exact Or.inr ⟨u, hrel, hψ⟩
          | some θ =>
              have hθm : θ.IsModal := (v.2.2 θ hforb).1
              have hθdia : θ.dia ∉ v.1.1 := (v.2.2 θ hforb).2
              let S : Set (Formula P V) := insert ψ { α | α.box ∈ v.1.1 }
              have hne : ¬ CKEntails S θ := fun hent ↦
                hθdia (v.2.1.mp (v.2.1.mp (v.2.1.provable (CKProvable.ax_k_dia hψ hθm))
                  (v.2.1.box_mem_of_ckEntails_boxPreimage (CKEntails.deduct hψ hent))) hv_dia)
              have hS : ∀ α ∈ S, α.IsModal := fun α hα ↦ by
                rcases hα with rfl | hα
                · exact hψ
                · simpa using v.2.1.isModal hα
              obtain ⟨Γ, hΓ, hsub, hθ⟩ := exists_primeCKTheory_avoiding hS hθm hne
              let u := CanonicalCKWorld.ofPrime Γ hΓ
              refine Or.inr ⟨u, ⟨fun α hα ↦ hsub (Set.mem_insert_of_mem ψ hα), fun ξ hξ ↦ ?_⟩,
                hsub (Set.mem_insert ψ _)⟩
              rw [hforb] at hξ; cases hξ; exact hθ
  | mu _ _ => cases hm
  | nu _ _ => cases hm

/-- Completeness (Mendler--de Paiva): a modal formula is `CKProvable` iff it holds everywhere in
every `CKModel` under every admissible variable valuation for `truthSetMdP`. -/
theorem ck_completeness_truthSetMdP {P : Type u} {V : Type v} [DecidableEq V]
    {φ : Formula P V} (hm : φ.IsModal) :
    CKProvable φ ↔
      ∀ (M : CKModel.{u, max u v} P) (env : V → Set M.W),
        (∀ y : V, M.IsMdPAdmissible (env y)) → φ.truthSetMdP M env = Set.univ := by
  constructor
  · intro hp M env henv
    exact hp.sound_truthSetMdP M env henv
  · intro hvalid
    by_contra hnot
    have hne : ¬ CKEntails (∅ : Set (Formula P V)) φ := fun hent ↦
      hnot (ckEntails_empty_iff.1 hent)
    obtain ⟨Γ, hΓ, _, hφ⟩ := exists_primeCKTheory_avoiding
      (fun _ hmem ↦ False.elim hmem) hm hne
    let w := CanonicalCKWorld.ofPrime Γ hΓ
    have heq := hvalid (canonicalCKModel P V) (canonicalEnv P V)
      (canonicalEnv_isMdPAdmissible P V)
    have hmem : w ∈ φ.truthSetMdP (canonicalCKModel P V) (canonicalEnv P V) := by
      rw [heq]; trivial
    exact hφ ((canonicalCKModel_truthSetMdP_iff hm w).1 hmem)

/-- Completeness for closed modal formulas under arbitrary variable valuations. -/
theorem ck_completeness_truthSetMdP_of_isClosed {P : Type u} {V : Type v} [DecidableEq V]
    {φ : Formula P V} (hm : φ.IsModal) (hc : φ.IsClosed) :
    CKProvable φ ↔
      ∀ (M : CKModel.{u, max u v} P) (env : V → Set M.W),
        φ.truthSetMdP M env = Set.univ := by
  constructor
  · intro hp M env
    exact hp.sound_truthSetMdP_of_isClosed hc M env
  · intro hvalid
    exact (ck_completeness_truthSetMdP hm).2 fun M env _ ↦ hvalid M env

/-- Non-vacuity witness for `canonicalCKModel`: it has both fallible and non-fallible worlds. -/
theorem canonicalCKModel_nonvacuous :
    ∃ (wbot wcons : (canonicalCKModel Bool Unit).W),
      wbot ∈ (canonicalCKModel Bool Unit).fallible ∧
      wcons ∉ (canonicalCKModel Bool Unit).fallible := by
  have hne : ¬ CKEntails (∅ : Set (Formula Bool Unit)) (.bot : Formula Bool Unit) := fun hent ↦
    ckProvable_not_bot (ckEntails_empty_iff.1 hent)
  obtain ⟨Γ, hΓ, _, hbot⟩ := exists_primeCKTheory_avoiding
    (fun _ hmem ↦ False.elim hmem) (by simp) hne
  exact ⟨CanonicalCKWorld.ofPrime { φ : Formula Bool Unit | φ.IsModal } allModal_isPrimeCKTheory,
    CanonicalCKWorld.ofPrime Γ hΓ,
    show (Formula.bot : Formula Bool Unit).IsModal from trivial, hbot⟩

end CanonicalModel

end Papers.arxiv_2308_16697
