module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Filippov, "Canonicity and
   Computability in Homotopy Type Theory", arXiv:2308.09621, https://arxiv.org/abs/2308.09621.
   Original paper copyright (c) 2023 Dmitry Filippov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Insert
public import Mathlib.ModelTheory.Syntax
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card

/-!
# Constructive First-Order Logic (Hilbert Calculus)

Formalization of Section 2.1 (`main.tex:141-177`, Definition 1) of Dmitry Filippov,
*Canonicity and Computability in Homotopy Type Theory* (`arXiv:2308.09621`).

We define first-order formulas with primitive intuitionistic connectives (`⊥`, `→`, `∧`, `∨`,
`∀`, `∃`) over Mathlib's `FirstOrder.Language` and `FirstOrder.Language.Term ℕ`, capture-avoiding
substitution, the Hilbert-style calculus for constructive first-order logic, Heyting-valued
semantics over any `Order.Frame` (complete Heyting algebra), soundness of the calculus, and
the unprovability of the law of excluded middle (`main.tex:127-138`).

## Main definitions

* `Papers.arxiv_2308_09621.FolFormula`: intuitionistic first-order formulas over `L`.
* `Papers.arxiv_2308_09621.freeVars`: finite set of free variables of a formula.
* `Papers.arxiv_2308_09621.IsFreeFor`: capture-avoidance predicate for term substitution.
* `Papers.arxiv_2308_09621.HilbertProvable`: Hilbert-style constructive first-order calculus
  (Definition 1, `main.tex:141-177`).
* `Papers.arxiv_2308_09621.HeytingStructure`: Heyting-valued first-order structure.

## Main results

* `Papers.arxiv_2308_09621.hilbertProvable_imp_refl`: derivability of `φ → φ`.
* `Papers.arxiv_2308_09621.hilbertProvable_sound`: soundness in any complete Heyting algebra.
* `Papers.arxiv_2308_09621.not_hilbertProvable_lem`: unprovability of the law of excluded
  middle `p ∨ ¬p` in the constructive calculus (`main.tex:127-138`).
-/

public section

namespace Papers.arxiv_2308_09621

universe u v w z

/-- First-order formulas with primitive intuitionistic connectives over a Mathlib
`FirstOrder.Language`. -/
inductive FolFormula (L : FirstOrder.Language.{u, v}) : Type max u v
  /-- Falsity `⊥`. -/
  | bot : FolFormula L
  /-- Atomic relation formula `R(t₁, ..., tₙ)`. -/
  | rel {n : ℕ} (r : L.Relations n) (ts : Fin n → L.Term ℕ) : FolFormula L
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : FolFormula L) : FolFormula L
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : FolFormula L) : FolFormula L
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : FolFormula L) : FolFormula L
  /-- Universal quantification `∀ x, φ`. -/
  | all (x : ℕ) (φ : FolFormula L) : FolFormula L
  /-- Existential quantification `∃ x, φ`. -/
  | ex (x : ℕ) (φ : FolFormula L) : FolFormula L

/-- Constructive negation `¬φ`, defined as `φ → ⊥` (`main.tex:226, 440-441`). -/
@[expose]
def FolFormula.neg {L : FirstOrder.Language.{u, v}} (φ : FolFormula L) : FolFormula L :=
  .imp φ .bot

/-- The finite set of variables occurring in a first-order term `t : L.Term ℕ`. -/
def termFreeVars {L : FirstOrder.Language.{u, v}} : L.Term ℕ → Finset ℕ
  | .var x => {x}
  | .func _ ts => Finset.univ.biUnion fun i ↦ termFreeVars (ts i)

@[simp]
theorem termFreeVars_var {L : FirstOrder.Language.{u, v}} (x : ℕ) :
    termFreeVars (L := L) (.var x) = {x} := by rfl

@[simp]
theorem termFreeVars_func {L : FirstOrder.Language.{u, v}} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term ℕ) :
    termFreeVars (.func f ts) = Finset.univ.biUnion fun i ↦ termFreeVars (ts i) := by rfl

/-- The finite set of free variables `FV(φ)` of a constructive first-order formula. -/
def freeVars {L : FirstOrder.Language.{u, v}} : FolFormula L → Finset ℕ
  | .bot => ∅
  | .rel _ ts => Finset.univ.biUnion fun i ↦ termFreeVars (ts i)
  | .imp φ ψ => freeVars φ ∪ freeVars ψ
  | .and φ ψ => freeVars φ ∪ freeVars ψ
  | .or φ ψ => freeVars φ ∪ freeVars ψ
  | .all x φ => (freeVars φ).erase x
  | .ex x φ => (freeVars φ).erase x

@[simp]
theorem freeVars_bot {L : FirstOrder.Language.{u, v}} :
    freeVars (L := L) .bot = ∅ := by rfl

@[simp]
theorem freeVars_rel {L : FirstOrder.Language.{u, v}} {n : ℕ}
    (r : L.Relations n) (ts : Fin n → L.Term ℕ) :
    freeVars (.rel r ts) = Finset.univ.biUnion fun i ↦ termFreeVars (ts i) := by rfl

@[simp]
theorem freeVars_imp {L : FirstOrder.Language.{u, v}} (φ ψ : FolFormula L) :
    freeVars (.imp φ ψ) = freeVars φ ∪ freeVars ψ := by rfl

@[simp]
theorem freeVars_and {L : FirstOrder.Language.{u, v}} (φ ψ : FolFormula L) :
    freeVars (.and φ ψ) = freeVars φ ∪ freeVars ψ := by rfl

@[simp]
theorem freeVars_or {L : FirstOrder.Language.{u, v}} (φ ψ : FolFormula L) :
    freeVars (.or φ ψ) = freeVars φ ∪ freeVars ψ := by rfl

@[simp]
theorem freeVars_all {L : FirstOrder.Language.{u, v}} (x : ℕ) (φ : FolFormula L) :
    freeVars (.all x φ) = (freeVars φ).erase x := by rfl

@[simp]
theorem freeVars_ex {L : FirstOrder.Language.{u, v}} (x : ℕ) (φ : FolFormula L) :
    freeVars (.ex x φ) = (freeVars φ).erase x := by rfl

/-- Substitute the term `t` for variable `x` inside a first-order term `s`. -/
def substTerm {L : FirstOrder.Language.{u, v}} (x : ℕ) (t : L.Term ℕ) (s : L.Term ℕ) :
    L.Term ℕ :=
  s.subst fun y ↦ if y = x then t else .var y

/-- `IsFreeFor t x φ` asserts that substituting `t` for free occurrences of `x` in `φ` causes
no variable capture. -/
def IsFreeFor {L : FirstOrder.Language.{u, v}} (t : L.Term ℕ) (x : ℕ) : FolFormula L → Prop
  | .bot => True
  | .rel _ _ => True
  | .imp φ ψ => IsFreeFor t x φ ∧ IsFreeFor t x ψ
  | .and φ ψ => IsFreeFor t x φ ∧ IsFreeFor t x ψ
  | .or φ ψ => IsFreeFor t x φ ∧ IsFreeFor t x ψ
  | .all y φ => y = x ∨ (x ∈ freeVars φ → y ∉ termFreeVars t ∧ IsFreeFor t x φ)
  | .ex y φ => y = x ∨ (x ∈ freeVars φ → y ∉ termFreeVars t ∧ IsFreeFor t x φ)

/-- Substitute term `t` for free occurrences of variable `x` in formula `φ`. -/
def substFormula {L : FirstOrder.Language.{u, v}} (x : ℕ) (t : L.Term ℕ) :
    FolFormula L → FolFormula L
  | .bot => .bot
  | .rel r ts => .rel r fun i ↦ substTerm x t (ts i)
  | .imp φ ψ => .imp (substFormula x t φ) (substFormula x t ψ)
  | .and φ ψ => .and (substFormula x t φ) (substFormula x t ψ)
  | .or φ ψ => .or (substFormula x t φ) (substFormula x t ψ)
  | .all y φ => if y = x then .all y φ else .all y (substFormula x t φ)
  | .ex y φ => if y = x then .ex y φ else .ex y (substFormula x t φ)

/-- Hilbert-style proof system for constructive first-order logic
(Definition 1, `main.tex:141-177`). -/
inductive HilbertProvable {L : FirstOrder.Language.{u, v}} : FolFormula L → Prop
  /-- Axiom `→1`: `φ → χ → φ`. -/
  | imp1 (φ χ : FolFormula L) : HilbertProvable (.imp φ (.imp χ φ))
  /-- Axiom `→2`: `(φ → χ → ψ) → ((φ → χ) → φ → ψ)`. -/
  | imp2 (φ χ ψ : FolFormula L) :
      HilbertProvable (.imp (.imp φ (.imp χ ψ)) (.imp (.imp φ χ) (.imp φ ψ)))
  /-- Axiom `∧1`: `(φ ∧ χ) → φ`. -/
  | and1 (φ χ : FolFormula L) : HilbertProvable (.imp (.and φ χ) φ)
  /-- Axiom `∧2`: `(φ ∧ χ) → χ`. -/
  | and2 (φ χ : FolFormula L) : HilbertProvable (.imp (.and φ χ) χ)
  /-- Axiom `∧3`: `φ → χ → (φ ∧ χ)`. -/
  | and3 (φ χ : FolFormula L) : HilbertProvable (.imp φ (.imp χ (.and φ χ)))
  /-- Axiom `∨1`: `φ → (φ ∨ χ)`. -/
  | or1 (φ χ : FolFormula L) : HilbertProvable (.imp φ (.or φ χ))
  /-- Axiom `∨2`: `χ → (φ ∨ χ)`. -/
  | or2 (φ χ : FolFormula L) : HilbertProvable (.imp χ (.or φ χ))
  /-- Axiom `∨3`: `(φ → ψ) → (χ → ψ) → (φ ∨ χ) → ψ`. -/
  | or3 (φ χ ψ : FolFormula L) :
      HilbertProvable (.imp (.imp φ ψ) (.imp (.imp χ ψ) (.imp (.or φ χ) ψ)))
  /-- Axiom `⊥1`: `⊥ → φ`. -/
  | bot1 (φ : FolFormula L) : HilbertProvable (.imp .bot φ)
  /-- Modus Ponens: from `φ` and `φ → ψ` deduce `ψ`. -/
  | mp {φ ψ : FolFormula L} :
      HilbertProvable φ → HilbertProvable (.imp φ ψ) → HilbertProvable ψ
  /-- Predicate axiom `∀1`: `(∀ x, φ(x)) → φ(t)` when `t` is free for `x` in `φ`. -/
  | all1 {x : ℕ} {t : L.Term ℕ} {φ : FolFormula L} (hfree : IsFreeFor t x φ) :
      HilbertProvable (.imp (.all x φ) (substFormula x t φ))
  /-- Predicate axiom `∃1`: `φ(t) → ∃ x, φ(x)` when `t` is free for `x` in `φ`. -/
  | ex1 {x : ℕ} {t : L.Term ℕ} {φ : FolFormula L} (hfree : IsFreeFor t x φ) :
      HilbertProvable (.imp (substFormula x t φ) (.ex x φ))
  /-- Universal generalization rule: from `ψ → φ` deduce `ψ → ∀ x, φ` if `x ∉ FV(ψ)`. -/
  | allIntro {x : ℕ} {ψ φ : FolFormula L} (hfree : x ∉ freeVars ψ) :
      HilbertProvable (.imp ψ φ) → HilbertProvable (.imp ψ (.all x φ))
  /-- Existential elimination rule: from `ψ → φ` deduce `(∃ x, ψ) → φ` if `x ∉ FV(φ)`. -/
  | exElim {x : ℕ} {ψ φ : FolFormula L} (hfree : x ∉ freeVars φ) :
      HilbertProvable (.imp ψ φ) → HilbertProvable (.imp (.ex x ψ) φ)

/-- Identity tautology `φ → φ` is provable in the constructive Hilbert calculus. -/
theorem hilbertProvable_imp_refl {L : FirstOrder.Language.{u, v}} (φ : FolFormula L) :
    HilbertProvable (.imp φ φ) :=
  HilbertProvable.mp (HilbertProvable.imp1 φ φ)
    (HilbertProvable.mp (HilbertProvable.imp1 φ (.imp φ φ))
      (HilbertProvable.imp2 φ (.imp φ φ) φ))

/-- A Heyting-valued first-order `L`-structure with domain `D` and truth values in a complete
Heyting algebra (`Order.Frame`) `H`. -/
structure HeytingStructure (L : FirstOrder.Language.{u, v}) (D : Type w) (H : Type z) where
  /-- Interpretation of `n`-ary function symbols. -/
  funMap : ∀ {n : ℕ}, L.Functions n → (Fin n → D) → D
  /-- Heyting-valued interpretation of `n`-ary relation symbols. -/
  relMap : ∀ {n : ℕ}, L.Relations n → (Fin n → D) → H

/-- Update a variable assignment `ρ : ℕ → D` at variable `x` with value `d`. -/
def updateEnv {D : Type w} (ρ : ℕ → D) (x : ℕ) (d : D) : ℕ → D :=
  fun y ↦ if y = x then d else ρ y

/-- Evaluate a first-order term in a `HeytingStructure` under assignment `ρ`. -/
def evalTerm {L : FirstOrder.Language.{u, v}} {D : Type w} {H : Type z}
    (M : HeytingStructure L D H) (ρ : ℕ → D) : L.Term ℕ → D
  | .var x => ρ x
  | .func f ts => M.funMap f fun i ↦ evalTerm M ρ (ts i)

/-- Evaluate a constructive first-order formula in a complete Heyting algebra (`Order.Frame`)
`H`. -/
noncomputable def evalFormula {L : FirstOrder.Language.{u, v}} {D : Type w} {H : Type z}
    [Order.Frame H] (M : HeytingStructure L D H) (ρ : ℕ → D) : FolFormula L → H
  | .bot => ⊥
  | .rel r ts => M.relMap r fun i ↦ evalTerm M ρ (ts i)
  | .imp φ ψ => evalFormula M ρ φ ⇨ evalFormula M ρ ψ
  | .and φ ψ => evalFormula M ρ φ ⊓ evalFormula M ρ ψ
  | .or φ ψ => evalFormula M ρ φ ⊔ evalFormula M ρ ψ
  | .all x φ => ⨅ d : D, evalFormula M (updateEnv ρ x d) φ
  | .ex x φ => ⨆ d : D, evalFormula M (updateEnv ρ x d) φ

private lemma evalTerm_congr {L : FirstOrder.Language.{u, v}} {D : Type w} {H : Type z}
    (M : HeytingStructure L D H) {ρ₁ ρ₂ : ℕ → D} :
    ∀ t : L.Term ℕ, (∀ y ∈ termFreeVars t, ρ₁ y = ρ₂ y) →
      evalTerm M ρ₁ t = evalTerm M ρ₂ t
  | .var x, h => h x (by simp only [termFreeVars_var, Finset.mem_singleton])
  | .func f ts, h => by
    simp only [evalTerm]
    congr 1
    funext i
    exact evalTerm_congr M (ts i) fun y hy ↦ by
      apply h y
      simp only [termFreeVars_func, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hy⟩

private lemma evalFormula_congr {L : FirstOrder.Language.{u, v}} {D : Type w} {H : Type z}
    [Order.Frame H] (M : HeytingStructure L D H) :
    ∀ (φ : FolFormula L) {ρ₁ ρ₂ : ℕ → D}, (∀ y ∈ freeVars φ, ρ₁ y = ρ₂ y) →
      evalFormula M ρ₁ φ = evalFormula M ρ₂ φ
  | .bot, _, _, _ => rfl
  | .rel r ts, _, _, h => by
    simp only [evalFormula]
    congr 1
    funext i
    exact evalTerm_congr M (ts i) fun y hy ↦ by
      apply h y
      simp only [freeVars_rel, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hy⟩
  | .imp φ ψ, _, _, h => by
    simp only [evalFormula]
    rw [evalFormula_congr M φ fun y hy ↦ h y (Finset.mem_union_left _ hy),
      evalFormula_congr M ψ fun y hy ↦ h y (Finset.mem_union_right _ hy)]
  | .and φ ψ, _, _, h => by
    simp only [evalFormula]
    rw [evalFormula_congr M φ fun y hy ↦ h y (Finset.mem_union_left _ hy),
      evalFormula_congr M ψ fun y hy ↦ h y (Finset.mem_union_right _ hy)]
  | .or φ ψ, _, _, h => by
    simp only [evalFormula]
    rw [evalFormula_congr M φ fun y hy ↦ h y (Finset.mem_union_left _ hy),
      evalFormula_congr M ψ fun y hy ↦ h y (Finset.mem_union_right _ hy)]
  | .all x φ, _, _, h => by
    simp only [evalFormula]
    congr 1
    funext d
    apply evalFormula_congr M φ
    intro y hy
    by_cases hyx : y = x
    · simp only [updateEnv, hyx, ↓reduceIte]
    · simp only [updateEnv, hyx, ↓reduceIte]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  | .ex x φ, _, _, h => by
    simp only [evalFormula]
    congr 1
    funext d
    apply evalFormula_congr M φ
    intro y hy
    by_cases hyx : y = x
    · simp only [updateEnv, hyx, ↓reduceIte]
    · simp only [updateEnv, hyx, ↓reduceIte]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)

private lemma evalTerm_subst {L : FirstOrder.Language.{u, v}} {D : Type w} {H : Type z}
    (M : HeytingStructure L D H) (ρ : ℕ → D) (x : ℕ) (t : L.Term ℕ) :
    ∀ s : L.Term ℕ, evalTerm M ρ (substTerm x t s) =
      evalTerm M (updateEnv ρ x (evalTerm M ρ t)) s
  | .var y => by
    unfold substTerm
    by_cases hyx : y = x <;>
      simp only [FirstOrder.Language.Term.subst, hyx, ↓reduceIte, updateEnv, evalTerm]
  | .func f ts => by
    simp only [substTerm, FirstOrder.Language.Term.subst, evalTerm]
    congr 1
    funext i
    exact evalTerm_subst M ρ x t (ts i)

private lemma substTerm_eq_self_of_not_mem {L : FirstOrder.Language.{u, v}}
    (x : ℕ) (t : L.Term ℕ) :
    ∀ s : L.Term ℕ, x ∉ termFreeVars s → substTerm x t s = s
  | .var w, hw => by
    have hwx : w ≠ x := fun hEq ↦ hw (by simp only [termFreeVars_var, Finset.mem_singleton, hEq])
    simp only [substTerm, FirstOrder.Language.Term.subst, hwx, ↓reduceIte]
  | .func f us, hfu => by
    simp only [substTerm, FirstOrder.Language.Term.subst,
      FirstOrder.Language.Term.func.injEq, heq_eq_eq, true_and]
    funext j
    exact substTerm_eq_self_of_not_mem x t (us j) fun hxj ↦ hfu (by
      simp only [termFreeVars_func, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, hxj⟩)

private lemma substFormula_eq_self_of_not_mem {L : FirstOrder.Language.{u, v}}
    (x : ℕ) (t : L.Term ℕ) :
    ∀ φ : FolFormula L, x ∉ freeVars φ → substFormula x t φ = φ
  | .bot, _ => rfl
  | .rel r ts, hmem => by
    simp only [substFormula, FolFormula.rel.injEq, heq_eq_eq, true_and]
    funext i
    exact substTerm_eq_self_of_not_mem x t (ts i) fun hxi ↦ hmem (by
      simp only [freeVars_rel, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hxi⟩)
  | .imp a b, hab => by
    simp only [substFormula,
      substFormula_eq_self_of_not_mem x t a fun ha ↦ hab (Finset.mem_union_left _ ha),
      substFormula_eq_self_of_not_mem x t b fun hb ↦ hab (Finset.mem_union_right _ hb)]
  | .and a b, hab => by
    simp only [substFormula,
      substFormula_eq_self_of_not_mem x t a fun ha ↦ hab (Finset.mem_union_left _ ha),
      substFormula_eq_self_of_not_mem x t b fun hb ↦ hab (Finset.mem_union_right _ hb)]
  | .or a b, hab => by
    simp only [substFormula,
      substFormula_eq_self_of_not_mem x t a fun ha ↦ hab (Finset.mem_union_left _ ha),
      substFormula_eq_self_of_not_mem x t b fun hb ↦ hab (Finset.mem_union_right _ hb)]
  | .all w a, hwa => by
    by_cases hwx : w = x
    · simp only [substFormula, hwx, ↓reduceIte]
    · simp only [substFormula, hwx, ↓reduceIte]
      rw [substFormula_eq_self_of_not_mem x t a
        fun hxa ↦ hwa (Finset.mem_erase.mpr ⟨Ne.symm hwx, hxa⟩)]
  | .ex w a, hwa => by
    by_cases hwx : w = x
    · simp only [substFormula, hwx, ↓reduceIte]
    · simp only [substFormula, hwx, ↓reduceIte]
      rw [substFormula_eq_self_of_not_mem x t a
        fun hxa ↦ hwa (Finset.mem_erase.mpr ⟨Ne.symm hwx, hxa⟩)]

private lemma evalFormula_subst {L : FirstOrder.Language.{u, v}} {D : Type w} {H : Type z}
    [Order.Frame H] (M : HeytingStructure L D H) (x : ℕ) (t : L.Term ℕ) :
    ∀ (φ : FolFormula L) (ρ : ℕ → D), IsFreeFor t x φ →
      evalFormula M ρ (substFormula x t φ) =
        evalFormula M (updateEnv ρ x (evalTerm M ρ t)) φ
  | .bot, _, _ => rfl
  | .rel r ts, ρ, _ => by
    simp only [substFormula, evalFormula]
    congr 1
    funext i
    exact evalTerm_subst M ρ x t (ts i)
  | .imp φ ψ, ρ, ⟨hφ, hψ⟩ => by
    simp only [substFormula, evalFormula]
    rw [evalFormula_subst M x t φ ρ hφ, evalFormula_subst M x t ψ ρ hψ]
  | .and φ ψ, ρ, ⟨hφ, hψ⟩ => by
    simp only [substFormula, evalFormula]
    rw [evalFormula_subst M x t φ ρ hφ, evalFormula_subst M x t ψ ρ hψ]
  | .or φ ψ, ρ, ⟨hφ, hψ⟩ => by
    simp only [substFormula, evalFormula]
    rw [evalFormula_subst M x t φ ρ hφ, evalFormula_subst M x t ψ ρ hψ]
  | .all y φ, ρ, h => by
    by_cases hyx : y = x
    · subst hyx
      simp only [substFormula, ↓reduceIte, evalFormula]
      congr 1
      funext d
      apply evalFormula_congr M φ
      intro z _
      by_cases hzx : z = y <;> simp only [updateEnv, hzx, ↓reduceIte]
    · simp only [substFormula, hyx, ↓reduceIte, evalFormula]
      congr 1
      funext d
      rcases h with rfl | hfree
      · exact absurd rfl hyx
      · by_cases hx : x ∈ freeVars φ
        · obtain ⟨hy_not_t, hφ⟩ := hfree hx
          rw [evalFormula_subst M x t φ (updateEnv ρ y d) hφ]
          apply evalFormula_congr M φ
          intro z _
          by_cases hzx : z = x
          · subst hzx
            simp only [updateEnv, ↓reduceIte, Ne.symm hyx]
            exact evalTerm_congr M t fun w hw ↦ by
              have hwy : w ≠ y := fun hEq ↦ hy_not_t (hEq ▸ hw)
              simp only [updateEnv, hwy, ↓reduceIte]
          · by_cases hzy : z = y <;> simp only [updateEnv, hzx, hzy, hyx, ↓reduceIte]
        · rw [substFormula_eq_self_of_not_mem x t φ hx]
          apply evalFormula_congr M φ
          intro z hz
          have hzx : z ≠ x := fun hEq ↦ hx (hEq ▸ hz)
          by_cases hzy : z = y <;> simp only [updateEnv, hzx, hzy, ↓reduceIte]
  | .ex y φ, ρ, h => by
    by_cases hyx : y = x
    · subst hyx
      simp only [substFormula, ↓reduceIte, evalFormula]
      congr 1
      funext d
      apply evalFormula_congr M φ
      intro z _
      by_cases hzx : z = y <;> simp only [updateEnv, hzx, ↓reduceIte]
    · simp only [substFormula, hyx, ↓reduceIte, evalFormula]
      congr 1
      funext d
      rcases h with rfl | hfree
      · exact absurd rfl hyx
      · by_cases hx : x ∈ freeVars φ
        · obtain ⟨hy_not_t, hφ⟩ := hfree hx
          rw [evalFormula_subst M x t φ (updateEnv ρ y d) hφ]
          apply evalFormula_congr M φ
          intro z _
          by_cases hzx : z = x
          · subst hzx
            simp only [updateEnv, ↓reduceIte, Ne.symm hyx]
            exact evalTerm_congr M t fun w hw ↦ by
              have hwy : w ≠ y := fun hEq ↦ hy_not_t (hEq ▸ hw)
              simp only [updateEnv, hwy, ↓reduceIte]
          · by_cases hzy : z = y <;> simp only [updateEnv, hzx, hzy, hyx, ↓reduceIte]
        · rw [substFormula_eq_self_of_not_mem x t φ hx]
          apply evalFormula_congr M φ
          intro z hz
          have hzx : z ≠ x := fun hEq ↦ hx (hEq ▸ hz)
          by_cases hzy : z = y <;> simp only [updateEnv, hzx, hzy, ↓reduceIte]

/-- Soundness of the Hilbert calculus for constructive first-order logic in any complete
Heyting algebra (`Order.Frame`) `H`. -/
theorem hilbertProvable_sound {L : FirstOrder.Language.{u, v}} {D : Type w} {H : Type z}
    [Order.Frame H] (M : HeytingStructure L D H) {φ : FolFormula L} (h : HilbertProvable φ) :
    ∀ ρ : ℕ → D, evalFormula M ρ φ = ⊤ := by
  induction h with
  | imp1 φ χ =>
    intro ρ
    rw [evalFormula, evalFormula, himp_eq_top_iff]
    exact le_himp_iff.mpr inf_le_left
  | imp2 φ χ ψ =>
    intro ρ
    simp only [evalFormula]
    rw [himp_eq_top_iff, le_himp_iff, le_himp_iff]
    have h1 : ((evalFormula M ρ φ ⇨ evalFormula M ρ χ ⇨ evalFormula M ρ ψ) ⊓
        (evalFormula M ρ φ ⇨ evalFormula M ρ χ)) ⊓ evalFormula M ρ φ ≤
        (evalFormula M ρ χ ⇨ evalFormula M ρ ψ) ⊓ evalFormula M ρ χ := by
      refine le_inf ?_ ?_
      · exact le_trans (inf_le_inf_right _ inf_le_left) himp_inf_le
      · exact le_trans (inf_le_inf_right _ inf_le_right) himp_inf_le
    exact le_trans h1 himp_inf_le
  | and1 φ χ =>
    intro ρ
    simp only [evalFormula, himp_eq_top_iff, inf_le_left]
  | and2 φ χ =>
    intro ρ
    simp only [evalFormula, himp_eq_top_iff, inf_le_right]
  | and3 φ χ =>
    intro ρ
    simp only [evalFormula, himp_eq_top_iff, le_himp_iff, le_rfl]
  | or1 φ χ =>
    intro ρ
    simp only [evalFormula, himp_eq_top_iff, le_sup_left]
  | or2 φ χ =>
    intro ρ
    simp only [evalFormula, himp_eq_top_iff, le_sup_right]
  | or3 φ χ ψ =>
    intro ρ
    simp only [evalFormula, himp_eq_top_iff]
    rw [le_himp_iff, le_himp_iff, inf_sup_left]
    refine sup_le ?_ ?_
    · exact le_trans (inf_le_inf_right _ inf_le_left) himp_inf_le
    · exact le_trans (inf_le_inf_right _ inf_le_right) himp_inf_le
  | bot1 φ =>
    intro ρ
    simp only [evalFormula, himp_eq_top_iff, bot_le]
  | mp _ _ ih1 ih2 =>
    intro ρ
    have h1 := ih1 ρ
    have h2 := ih2 ρ
    simp only [evalFormula, himp_eq_top_iff, h1, top_le_iff] at h2
    exact h2
  | @all1 x t φ hfree =>
    intro ρ
    simp only [evalFormula, himp_eq_top_iff]
    rw [evalFormula_subst M x t φ ρ hfree]
    exact iInf_le _ (evalTerm M ρ t)
  | @ex1 x t φ hfree =>
    intro ρ
    simp only [evalFormula, himp_eq_top_iff]
    rw [evalFormula_subst M x t φ ρ hfree]
    exact le_iSup (fun d ↦ evalFormula M (updateEnv ρ x d) φ) (evalTerm M ρ t)
  | @allIntro x ψ φ hfree _ ih =>
    intro ρ
    simp only [evalFormula, himp_eq_top_iff]
    refine le_iInf fun d ↦ ?_
    have hd := ih (updateEnv ρ x d)
    simp only [evalFormula, himp_eq_top_iff] at hd
    have hψ : evalFormula M (updateEnv ρ x d) ψ = evalFormula M ρ ψ :=
      evalFormula_congr M ψ fun y hy ↦ by
        have hyx : y ≠ x := fun hEq ↦ hfree (hEq ▸ hy)
        simp only [updateEnv, hyx, ↓reduceIte]
    rwa [hψ] at hd
  | @exElim x ψ φ hfree _ ih =>
    intro ρ
    simp only [evalFormula, himp_eq_top_iff]
    refine iSup_le fun d ↦ ?_
    have hd := ih (updateEnv ρ x d)
    simp only [evalFormula, himp_eq_top_iff] at hd
    have hφ : evalFormula M (updateEnv ρ x d) φ = evalFormula M ρ φ :=
      evalFormula_congr M φ fun y hy ↦ by
        have hyx : y ≠ x := fun hEq ↦ hfree (hEq ▸ hy)
        simp only [updateEnv, hyx, ↓reduceIte]
    rwa [hφ] at hd

private def unaryPropLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 0 => PUnit
    | _ + 1 => Empty

/-- The law of excluded middle `P ∨ ¬P` is not provable in the constructive first-order
Hilbert calculus (`main.tex:127-138`), witnessed by the complete Heyting algebra `ℕ∞`. -/
theorem not_hilbertProvable_lem :
    ∃ (L : FirstOrder.Language.{0, 0}) (φ : FolFormula L),
      ¬ HilbertProvable (.or φ φ.neg) := by
  refine ⟨unaryPropLang, .rel (n := 0) PUnit.unit Fin.elim0, fun hprov ↦ ?_⟩
  let M : HeytingStructure unaryPropLang Unit ℕ∞ :=
    { funMap := fun {n} f _ ↦ Empty.elim f
      relMap := fun {n} r _ ↦
        match n, r with
        | 0, PUnit.unit => (1 : ℕ∞)
        | _ + 1, r => Empty.elim r }
  have htop := hilbertProvable_sound M hprov (fun _ ↦ ())
  have hle : ((1 : ℕ∞) ⇨ (⊥ : ℕ∞)) ≤ (1 : ℕ∞) := by
    by_contra hlt
    have h1 : (1 : ℕ∞) ≤ ((1 : ℕ∞) ⇨ (⊥ : ℕ∞)) := le_of_not_ge hlt
    have hbot : (1 : ℕ∞) ⊓ (1 : ℕ∞) ≤ (⊥ : ℕ∞) := le_himp_iff.mp h1
    simp only [inf_idem, le_bot_iff] at hbot
    exact one_ne_zero hbot
  have hsup : (1 : ℕ∞) ⊔ ((1 : ℕ∞) ⇨ (⊥ : ℕ∞)) = (1 : ℕ∞) := sup_eq_left.mpr hle
  simp only [evalFormula, FolFormula.neg, M] at htop
  rw [hsup] at htop
  exact ENat.one_ne_top htop

end Papers.arxiv_2308_09621
