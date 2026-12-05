module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Egolf, Stavros Tripakis, "Synthesis
   of Distributed Protocols by Enumeration Modulo Isomorphisms", arXiv:2306.02967,
   https://arxiv.org/abs/2306.02967. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Logics.Propositional.Semantics
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Defs

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Propositional Logic Infrastructure for Protocol Synthesis

Boolean semantics, finite conjunctions and disjunctions, syntactic variable renaming, exact
assignment encodings, and equivalence-class formulas built on `Cslib.Logic.PL.Proposition` and
`Cslib.Logic.PL.Proposition.eval`.

This module provides the propositional logic substrate used throughout Sections 2–4 of
Egolf & Tripakis, *Synthesis of Distributed Protocols by Enumeration Modulo Isomorphisms*
(`arXiv:2306.02967`).

## Main definitions

- `Papers.arxiv_2306_02967.Asgn`: Boolean assignments `V → Bool`.
- `Papers.arxiv_2306_02967.Satisfies`: satisfaction relation `σ ⊨ φ`.
- `Papers.arxiv_2306_02967.Satisfiable`: existence of a satisfying assignment.
- `Papers.arxiv_2306_02967.FormulaEquiv`: semantic equivalence `φ ≡ ψ`.
- `Papers.arxiv_2306_02967.bigAnd`, `Papers.arxiv_2306_02967.bigOr`: finite conjunction and
  disjunction over a `Finset`.
- `Papers.arxiv_2306_02967.exactFormula`, `Papers.arxiv_2306_02967.eqClassFormula`: formulas
  satisfied uniquely by a single assignment or an equivalence class.
- `Papers.arxiv_2306_02967.renameVars`: syntactic variable substitution `φ.subst (atom ∘ f)`.

## Main results

- `Papers.arxiv_2306_02967.satisfies_bigAnd_iff`, `satisfies_bigOr_iff`: semantics of finite
  conjunctions and disjunctions.
- `Papers.arxiv_2306_02967.satisfies_exactFormula_iff`,
  `Papers.arxiv_2306_02967.satisfies_eqClassFormula_iff`: exact assignment and equivalence-class
  characterizations.
- `Papers.arxiv_2306_02967.eval_renameVars`: syntactic renaming commutes with Boolean evaluation.
-/

public section

namespace Papers.arxiv_2306_02967

open Cslib.Logic
open Cslib.Logic.PL

universe u v

/-- A Boolean assignment over a variable type `V`. -/
abbrev Asgn (V : Type u) : Type u := V → Bool

/-- An assignment `σ` satisfies a propositional formula `φ` (`σ ⊨ φ`) when `φ` evaluates to
`true` under `σ`. -/
def Satisfies {V : Type u} (φ : Proposition V) (σ : Asgn V) : Prop :=
  φ.eval σ = true

/-- The set of assignments satisfying a propositional formula `φ` (`⟦φ⟧`). -/
def models {V : Type u} (φ : Proposition V) : Set (Asgn V) :=
  { σ | Satisfies φ σ }

/-- A propositional formula `φ` is satisfiable if some Boolean assignment satisfies it. -/
def Satisfiable {V : Type u} (φ : Proposition V) : Prop :=
  ∃ σ : Asgn V, Satisfies φ σ

/-- Two propositional formulas are semantically equivalent (`φ ≡ ψ`) when they have the same
truth value under every Boolean assignment. -/
def FormulaEquiv {V : Type u} (φ ψ : Proposition V) : Prop :=
  ∀ σ : Asgn V, Satisfies φ σ ↔ Satisfies ψ σ

/-- Syntactic variable renaming on `Proposition V`, replacing each `atom x` by `atom (f x)`. -/
def renameVars {V : Type u} {W : Type v} (f : V → W) (φ : Proposition V) : Proposition W :=
  φ.subst (fun x ↦ Proposition.atom (f x))

/-- `renameVars` on an atomic variable. -/
@[simp]
theorem renameVars_atom {V : Type u} {W : Type v} (f : V → W) (x : V) :
    renameVars f (Proposition.atom x) = Proposition.atom (f x) := by rfl

/-- `renameVars` on `falsum`. -/
@[simp]
theorem renameVars_falsum {V : Type u} {W : Type v} (f : V → W) :
    renameVars f (Proposition.falsum : Proposition V) = Proposition.falsum := by rfl

/-- `renameVars` on a conjunction. -/
@[simp]
theorem renameVars_and {V : Type u} {W : Type v} (f : V → W) (A B : Proposition V) :
    renameVars f (Proposition.and A B) =
      Proposition.and (renameVars f A) (renameVars f B) := by rfl

/-- `renameVars` on a disjunction. -/
@[simp]
theorem renameVars_or {V : Type u} {W : Type v} (f : V → W) (A B : Proposition V) :
    renameVars f (Proposition.or A B) =
      Proposition.or (renameVars f A) (renameVars f B) := by rfl

/-- `renameVars` on an implication. -/
@[simp]
theorem renameVars_imp {V : Type u} {W : Type v} (f : V → W) (A B : Proposition V) :
    renameVars f (Proposition.imp A B) =
      Proposition.imp (renameVars f A) (renameVars f B) := by rfl

section BasicSemantics

variable {V : Type u}

/-- Satisfaction of an atomic proposition. -/
@[simp]
theorem satisfies_atom_iff (x : V) (σ : Asgn V) :
    Satisfies (Proposition.atom x) σ ↔ σ x = true := by rfl

/-- Characterization of `Satisfies` in terms of Boolean evaluation. -/
theorem satisfies_iff_eval_eq_true (φ : Proposition V) (σ : Asgn V) :
    Satisfies φ σ ↔ φ.eval σ = true := by rfl

/-- Characterization of `Satisfiable` as existence of a satisfying assignment. -/
theorem satisfiable_iff (φ : Proposition V) :
    Satisfiable φ ↔ ∃ σ : Asgn V, Satisfies φ σ := by rfl

/-- Characterization of `FormulaEquiv` as pointwise equivalence of satisfaction. -/
theorem formulaEquiv_iff (φ ψ : Proposition V) :
    FormulaEquiv φ ψ ↔ ∀ σ : Asgn V, Satisfies φ σ ↔ Satisfies ψ σ := by rfl

/-- Pointwise satisfaction equivalence extracted from `FormulaEquiv`. -/
theorem FormulaEquiv.satisfies_iff {φ ψ : Proposition V} (h : FormulaEquiv φ ψ) (σ : Asgn V) :
    Satisfies φ σ ↔ Satisfies ψ σ := h σ

/-- `falsum` is never satisfied. -/
@[simp]
theorem satisfies_falsum_iff (σ : Asgn V) :
    Satisfies (Proposition.falsum : Proposition V) σ ↔ False := by
  simp [Satisfies]

/-- `⊥` is never satisfied. -/
@[simp]
theorem satisfies_bot_iff (σ : Asgn V) :
    Satisfies (⊥ : Proposition V) σ ↔ False := by
  simp [Satisfies]

/-- `verum` is always satisfied. -/
@[simp]
theorem satisfies_verum_iff (σ : Asgn V) :
    Satisfies (Proposition.verum : Proposition V) σ ↔ True := by
  change (Proposition.imp Proposition.falsum Proposition.falsum).eval σ = true ↔ True
  simp

/-- `⊤` is always satisfied. -/
@[simp]
theorem satisfies_top_iff (σ : Asgn V) :
    Satisfies (⊤ : Proposition V) σ ↔ True :=
  satisfies_verum_iff σ

/-- Satisfaction of a conjunction. -/
theorem satisfies_and_iff (φ ψ : Proposition V) (σ : Asgn V) :
    Satisfies (Proposition.and φ ψ) σ ↔ Satisfies φ σ ∧ Satisfies ψ σ := by
  simp [Satisfies]

/-- Satisfaction of a disjunction. -/
theorem satisfies_or_iff (φ ψ : Proposition V) (σ : Asgn V) :
    Satisfies (Proposition.or φ ψ) σ ↔ Satisfies φ σ ∨ Satisfies ψ σ := by
  simp [Satisfies]

/-- Satisfaction of a negation. -/
theorem satisfies_neg_iff (φ : Proposition V) (σ : Asgn V) :
    Satisfies (Proposition.neg φ) σ ↔ ¬ Satisfies φ σ := by
  change (Proposition.imp φ Proposition.falsum).eval σ = true ↔ ¬ φ.eval σ = true
  simp

/-- Satisfaction of an implication. -/
theorem satisfies_imp_iff (φ ψ : Proposition V) (σ : Asgn V) :
    Satisfies (Proposition.imp φ ψ) σ ↔ (Satisfies φ σ → Satisfies ψ σ) := by
  simp [Satisfies, imp_iff_not_or]

/-- Membership in `models φ` is satisfaction of `φ`. -/
@[simp]
theorem mem_models_iff (φ : Proposition V) (σ : Asgn V) :
    σ ∈ models φ ↔ Satisfies φ σ := Iff.rfl

/-- Reflexivity of semantic formula equivalence. -/
theorem formulaEquiv_refl (φ : Proposition V) : FormulaEquiv φ φ :=
  fun _ ↦ Iff.rfl

/-- Symmetry of semantic formula equivalence. -/
theorem formulaEquiv_symm {φ ψ : Proposition V} (h : FormulaEquiv φ ψ) : FormulaEquiv ψ φ :=
  fun σ ↦ (h σ).symm

/-- Transitivity of semantic formula equivalence. -/
theorem formulaEquiv_trans {φ ψ χ : Proposition V}
    (h₁ : FormulaEquiv φ ψ) (h₂ : FormulaEquiv ψ χ) : FormulaEquiv φ χ :=
  fun σ ↦ (h₁ σ).trans (h₂ σ)

/-- Semantic formula equivalence is an equivalence relation. -/
theorem formulaEquiv_equivalence : Equivalence (FormulaEquiv (V := V)) where
  refl := formulaEquiv_refl
  symm := formulaEquiv_symm
  trans := formulaEquiv_trans

/-- Semantically equivalent formulas have identical model sets. -/
theorem formulaEquiv_models_eq {φ ψ : Proposition V} (h : FormulaEquiv φ ψ) :
    models φ = models ψ := by
  ext σ
  exact h σ

/-- Boolean semantics of `Cslib.Logic.finiteAnd`. -/
theorem eval_finiteAnd_eq_true_iff (l : List (Proposition V)) (σ : Asgn V) :
    Satisfies (finiteAnd l) σ ↔ ∀ φ ∈ l, Satisfies φ σ := by
  induction l with
  | nil => simp [finiteAnd]
  | cons φ l ih =>
    simp only [finiteAnd_cons, List.mem_cons, forall_eq_or_imp]
    change Satisfies (Proposition.and φ (finiteAnd l)) σ ↔ _
    rw [satisfies_and_iff, ih]

/-- Boolean semantics of `Cslib.Logic.finiteOr`. -/
theorem eval_finiteOr_eq_true_iff (l : List (Proposition V)) (σ : Asgn V) :
    Satisfies (finiteOr l) σ ↔ ∃ φ ∈ l, Satisfies φ σ := by
  induction l with
  | nil => simp [finiteOr]
  | cons φ l ih =>
    simp only [finiteOr_cons, List.mem_cons, exists_eq_or_imp]
    change Satisfies (Proposition.or φ (finiteOr l)) σ ↔ _
    rw [satisfies_or_iff, ih]

/-- Evaluating a syntactically renamed formula `renameVars f φ` under `σ` equals evaluating `φ`
under `σ ∘ f`. -/
theorem eval_renameVars {W : Type v} (f : V → W) (φ : Proposition V) (σ : Asgn W) :
    (renameVars f φ).eval σ = φ.eval (fun x ↦ σ (f x)) := by
  induction φ with
  | atom x => rfl
  | falsum => rfl
  | and A B ihA ihB =>
    change ((renameVars f A).eval σ && (renameVars f B).eval σ) = _
    rw [ihA, ihB]
    rfl
  | or A B ihA ihB =>
    change ((renameVars f A).eval σ || (renameVars f B).eval σ) = _
    rw [ihA, ihB]
    rfl
  | imp A B ihA ihB =>
    change (Proposition.imp (renameVars f A) (renameVars f B)).eval σ = _
    simp only [Proposition.eval_imp_bool, ihA, ihB]

/-- Satisfaction of a renamed formula reduces to satisfaction under the pulled-back assignment. -/
theorem satisfies_renameVars_iff {W : Type v} (f : V → W) (φ : Proposition V) (σ : Asgn W) :
    Satisfies (renameVars f φ) σ ↔ Satisfies φ (fun x ↦ σ (f x)) := by
  simp only [Satisfies, eval_renameVars]

/-- Renaming variables by `id` is the identity on formulas. -/
theorem renameVars_id (φ : Proposition V) : renameVars id φ = φ := by
  induction φ with
  | atom _ => rfl
  | falsum => rfl
  | and A B ihA ihB => exact congrArg₂ Proposition.and ihA ihB
  | or A B ihA ihB => exact congrArg₂ Proposition.or ihA ihB
  | imp A B ihA ihB => exact congrArg₂ Proposition.imp ihA ihB

/-- Composition law for syntactic variable renaming. -/
theorem renameVars_comp {W : Type v} {X : Type*} (g : W → X) (f : V → W) (φ : Proposition V) :
    renameVars (g ∘ f) φ = renameVars g (renameVars f φ) := by
  induction φ with
  | atom _ => rfl
  | falsum => rfl
  | and A B ihA ihB => exact congrArg₂ Proposition.and ihA ihB
  | or A B ihA ihB => exact congrArg₂ Proposition.or ihA ihB
  | imp A B ihA ihB => exact congrArg₂ Proposition.imp ihA ihB

end BasicSemantics

section FiniteConnectives

variable {V : Type u} {α : Type v}

/-- Finite conjunction over a `Finset`, built on `Cslib.Logic.finiteAnd`. -/
noncomputable def bigAnd (s : Finset α) (f : α → Proposition V) : Proposition V :=
  finiteAnd (s.toList.map f)

/-- Finite disjunction over a `Finset`, built on `Cslib.Logic.finiteOr`. -/
noncomputable def bigOr (s : Finset α) (f : α → Proposition V) : Proposition V :=
  finiteOr (s.toList.map f)

/-- Satisfaction of `bigAnd s f` holds iff every conjunct in `s` is satisfied. -/
theorem satisfies_bigAnd_iff (s : Finset α) (f : α → Proposition V) (σ : Asgn V) :
    Satisfies (bigAnd s f) σ ↔ ∀ a ∈ s, Satisfies (f a) σ := by
  unfold bigAnd
  rw [eval_finiteAnd_eq_true_iff]
  constructor
  · intro h a ha
    exact h (f a) (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨a, ha, rfl⟩
    exact h a (Finset.mem_toList.mp ha)

/-- Satisfaction of `bigOr s f` holds iff some disjunct in `s` is satisfied. -/
theorem satisfies_bigOr_iff (s : Finset α) (f : α → Proposition V) (σ : Asgn V) :
    Satisfies (bigOr s f) σ ↔ ∃ a ∈ s, Satisfies (f a) σ := by
  unfold bigOr
  rw [eval_finiteOr_eq_true_iff]
  constructor
  · intro ⟨φ, hφ, hsat⟩
    rcases List.mem_map.mp hφ with ⟨a, ha, rfl⟩
    exact ⟨a, Finset.mem_toList.mp ha, hsat⟩
  · intro ⟨a, ha, hsat⟩
    exact ⟨f a, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩, hsat⟩

/-- Semantic congruence for finite conjunctions. -/
theorem bigAnd_congr {s : Finset α} {f g : α → Proposition V}
    (h : ∀ a ∈ s, FormulaEquiv (f a) (g a)) :
    FormulaEquiv (bigAnd s f) (bigAnd s g) := by
  intro σ
  rw [satisfies_bigAnd_iff, satisfies_bigAnd_iff]
  exact ⟨fun hf a ha ↦ (h a ha σ).mp (hf a ha), fun hg a ha ↦ (h a ha σ).mpr (hg a ha)⟩

/-- Semantic congruence for finite disjunctions. -/
theorem bigOr_congr {s : Finset α} {f g : α → Proposition V}
    (h : ∀ a ∈ s, FormulaEquiv (f a) (g a)) :
    FormulaEquiv (bigOr s f) (bigOr s g) := by
  intro σ
  rw [satisfies_bigOr_iff, satisfies_bigOr_iff]
  exact ⟨fun ⟨a, ha, hf⟩ ↦ ⟨a, ha, (h a ha σ).mp hf⟩,
    fun ⟨a, ha, hg⟩ ↦ ⟨a, ha, (h a ha σ).mpr hg⟩⟩

/-- Literal encoding `x` if `b = true` and `¬x` if `b = false`. -/
def literalOfBool (x : V) (b : Bool) : Proposition V :=
  if b then Proposition.atom x else Proposition.neg (Proposition.atom x)

/-- Satisfaction of `literalOfBool x b` holds iff `σ x = b`. -/
theorem satisfies_literalOfBool_iff (x : V) (b : Bool) (σ : Asgn V) :
    Satisfies (literalOfBool x b) σ ↔ σ x = b := by
  cases b <;> simp [literalOfBool, satisfies_neg_iff]

/-- Propositional formula satisfied uniquely by a single assignment `σ` (over finite `V`). -/
noncomputable def exactFormula [Fintype V] (σ : Asgn V) : Proposition V :=
  bigAnd Finset.univ (fun x ↦ literalOfBool x (σ x))

/-- `exactFormula σ` is satisfied if and only if the assignment equals `σ`. -/
theorem satisfies_exactFormula_iff [Fintype V] (σ ρ : Asgn V) :
    Satisfies (exactFormula σ) ρ ↔ ρ = σ := by
  unfold exactFormula
  rw [satisfies_bigAnd_iff]
  constructor
  · intro h
    funext x
    exact (satisfies_literalOfBool_iff x (σ x) ρ).mp (h x (Finset.mem_univ x))
  · rintro rfl x _
    exact (satisfies_literalOfBool_iff x (ρ x) ρ).mpr rfl

/-- Propositional formula satisfied by exactly the assignments satisfying a predicate `P`
(over finite `V`). -/
noncomputable def predFormula [Fintype V] (P : Asgn V → Prop) : Proposition V := by
  classical
  exact bigOr (Finset.univ.filter P) exactFormula

/-- `predFormula P` is satisfied by `ρ` iff `P ρ` holds. -/
theorem satisfies_predFormula_iff [Fintype V] (P : Asgn V → Prop) (ρ : Asgn V) :
    Satisfies (predFormula P) ρ ↔ P ρ := by
  classical
  unfold predFormula
  rw [satisfies_bigOr_iff]
  constructor
  · rintro ⟨σ, hσ, hsat⟩
    have heq : ρ = σ := (satisfies_exactFormula_iff σ ρ).mp hsat
    rw [heq]
    exact (Finset.mem_filter.mp hσ).2
  · intro hP
    exact ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hP⟩,
      (satisfies_exactFormula_iff ρ ρ).mpr rfl⟩

/-- Propositional formula encoding the equivalence class `[σ] = { ρ | eqv ρ σ }` (Section 4.2,
Algorithm 2 line 571). -/
noncomputable def eqClassFormula [Fintype V]
    (eqv : Asgn V → Asgn V → Prop) (σ : Asgn V) : Proposition V :=
  predFormula (fun ρ ↦ eqv ρ σ)

/-- `eqClassFormula eqv σ` is satisfied by `ρ` iff `eqv ρ σ`. -/
theorem satisfies_eqClassFormula_iff [Fintype V]
    (eqv : Asgn V → Asgn V → Prop) (σ ρ : Asgn V) :
    Satisfies (eqClassFormula eqv σ) ρ ↔ eqv ρ σ :=
  satisfies_predFormula_iff (fun ρ ↦ eqv ρ σ) ρ

end FiniteConnectives

end Papers.arxiv_2306_02967
