module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno da Ré, Damian Szmuc, Emmanuel Chemla,
   Paul Égré, "On three-valued presentations of classical logic", arXiv:2312.16035,
   https://arxiv.org/abs/2312.16035, DOI: https://doi.org/10.1017/S1755020323000114. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.ThreeValued
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.FinCases

/-!
# Gentzen Regularity for $n$-ary Connectives and Erratum 2 Disproof A

Formalization of arbitrary $n$-ary propositional signatures, strong atomic reflexivity
(`AtomicOverlap` / `AtomicOverlapFinite`), Gentzen-regular connectives (`\label{def:regconn}`,
repaired with Boolean consistency `GentzenRuleConsistent`), canonical truth-table rule sets,
repaired Lemma `\label{lem:gr}` on finite sequents, translation to the standard signature `StdOp`,
and Erratum 2 Disproof A (showing uncoupled `Bᵖ, Bᶜ` in `\label{def:regconn}` allow non-classical
relations on finite sequents).

## Main declarations

All declarations live in `Papers.arxiv_2312_16035`:

- `PropositionalGenFormula`: arbitrary $n$-ary signature formulas, `IsAtomic`, `weight`,
  `evalGenBool`, `classicalGenEntails`, `classicalGenEntails_atomic_iff`.
- `PropositionalGenFormula.AtomicOverlap`, `PropositionalGenFormula.AtomicOverlapFinite`,
  `PropositionalGenFormula.atomicOverlapFinite_of_atomicOverlap`.
- `PropositionalGenFormula.IsGentzenRegular`, `PropositionalGenFormula.IsGentzenRegularFinite`,
  `PropositionalGenFormula.GentzenRuleConsistent`, `PropositionalGenFormula.IsGentzenRegularFor`,
  `PropositionalGenFormula.IsGentzenRegularFiniteFor`.
- `PropositionalGenFormula.truthTableClause`, `PropositionalGenFormula.canonicalPremiseRules`,
  `PropositionalGenFormula.canonicalConclRules`,
  `PropositionalGenFormula.gentzenRuleConsistent_canonical`,
  `PropositionalGenFormula.classicalGenEntails_gentzenRules_of_consistent`,
  `PropositionalGenFormula.isGentzenRegularFor_classicalGenEntails`,
  `PropositionalGenFormula.canonicalConclRules_zero_top`.
- `PropositionalGenFormula.gentzen_regular_of_classical_eq`,
  `PropositionalGenFormula.gentzen_regular_classical_finite_iff` (repaired `\label{lem:gr}`).
- `PropositionalGenFormula.StdOp`, `PropositionalGenFormula.stdArity`,
  `PropositionalGenFormula.stdTruthFun`, `PropositionalGenFormula.toGenFormula`,
  `PropositionalGenFormula.ofGenFormula`, `PropositionalGenFormula.equivGenFormula`,
  `PropositionalGenFormula.classicalGenEntails_image_toGenFormula_iff`.
- Erratum 2 Disproof A: `PropositionalGenFormula.decoupledNegPremEval`,
  `PropositionalGenFormula.decoupledNegConclEval`, `PropositionalGenFormula.decoupledNegEntails`,
  `PropositionalGenFormula.atomicOverlap_decoupledNegEntails`,
  `PropositionalGenFormula.isGentzenRegular_decoupledNegEntails`,
  `PropositionalGenFormula.not_exists_classical_eq_decoupledNegEntails`.

## Source correspondence

`revised_version.tex`:
- Appendix B:
  - `\label{def:regconn}` (L1274–L1289): `IsGentzenRegular`, `GentzenRuleConsistent`,
    `IsGentzenRegularFor`, `IsGentzenRegularFiniteFor`.
  - `\label{lem:gr}` (L1293–L1311): `gentzen_regular_of_classical_eq`,
    `gentzen_regular_classical_finite_iff`, plus Footnote 7 on 0-ary `⊤`
    (`canonicalConclRules_zero_top`).

## Formalization Notes

Erratum 2 Gap A (`README.md#formalization-notes`): `\label{def:regconn}` (L1274–L1289) leaves the
premise rule set
`Bᵖ` and conclusion rule set `Bᶜ` uncoupled. Consequently `decoupledNegEntails` satisfies
`AtomicOverlap` and `IsGentzenRegular` for every `c : StdOp` on all sets yet disagrees with
`classicalGenEntails g` for every `g` even on finite sequents
(`not_exists_classical_eq_decoupledNegEntails`). Repaired by coupling `(Bᵖ, Bᶜ)` via
`GentzenRuleConsistent Bᵖ Bᶜ (g c)` in `IsGentzenRegularFiniteFor` (see also `StandardLK.lean`
for Gap B on infinite `Set` sequents).
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2312_16035

open PaperLib PaperLib.ThreeValuedLogic

/-! ### Part 1: Arbitrary $n$-ary Signature and Gentzen-Regularity -/

/-- Propositional formulas over an arbitrary $n$-ary connective signature `S` with arities
`arity : S → ℕ` and atomic propositions `P`. -/
inductive PropositionalGenFormula (S : Type u) (arity : S → ℕ) (P : Type v) : Type (max u v)
  /-- Atomic proposition `p`. -/
  | atom : P → PropositionalGenFormula S arity P
  /-- Compound formula applying connective `c : S` to `arity c` subformulas. -/
  | op (c : S) : (Fin (arity c) → PropositionalGenFormula S arity P) →
      PropositionalGenFormula S arity P

namespace PropositionalGenFormula

section SyntaxAndSemantics
variable {S : Type u} {arity : S → ℕ} {P : Type v}

instance instInhabited [Inhabited P] : Inhabited (PropositionalGenFormula S arity P) :=
  ⟨.atom default⟩

/-- Predicate asserting that a generalized formula is an atomic proposition. -/
def IsAtomic (φ : PropositionalGenFormula S arity P) : Prop := ∃ p : P, φ = .atom p

instance instDecidablePredIsAtomic :
    DecidablePred (IsAtomic (S := S) (arity := arity) (P := P))
  | .atom p => isTrue ⟨p, rfl⟩
  | .op _ _ => isFalse fun ⟨_, h⟩ ↦ by cases h

/-- Definitional characterization of `PropositionalGenFormula.IsAtomic`. -/
@[simp, grind =] theorem isAtomic_iff (φ : PropositionalGenFormula S arity P) :
    φ.IsAtomic ↔ ∃ p : P, φ = .atom p := Iff.rfl

/-- Every atomic formula satisfies `IsAtomic`. -/
theorem isAtomic_atom (p : P) : IsAtomic (S := S) (arity := arity) (.atom p) := ⟨p, rfl⟩

/-- Compound operator formulas are never atomic. -/
theorem not_isAtomic_op (c : S) (F : Fin (arity c) → PropositionalGenFormula S arity P) :
    ¬(PropositionalGenFormula.op c F).IsAtomic := by simp

/-- Sequent-elimination weight: `0` on atoms and `1 + 2 * ∑ i, weight (F i)` on connectives, so
substituting subformulas into both sides of a sequent strictly decreases total sequent weight. -/
def weight : PropositionalGenFormula S arity P → ℕ
  | .atom _ => 0
  | .op _ F => 1 + 2 * ∑ i, weight (F i)

/-- Definitional unfolding of `PropositionalGenFormula.weight`. -/
theorem weight_def (φ : PropositionalGenFormula S arity P) :
    weight φ = match φ with
      | .atom _ => 0
      | .op _ F => 1 + 2 * ∑ i, weight (F i) := by cases φ <;> rfl

@[simp, grind =] lemma weight_atom (p : P) :
    weight (S := S) (arity := arity) (.atom p) = 0 := rfl

@[simp, grind =] lemma weight_op (c : S) (F : Fin (arity c) → PropositionalGenFormula S arity P) :
    weight (.op c F) = 1 + 2 * ∑ i, weight (F i) := rfl

/-- A generalized formula has weight `0` if and only if it is atomic. -/
theorem weight_eq_zero_iff_isAtomic (φ : PropositionalGenFormula S arity P) :
    φ.weight = 0 ↔ φ.IsAtomic := by
  cases φ with
  | atom p => exact iff_of_true rfl (isAtomic_atom p)
  | op c F => simp

/-- Classical two-valued evaluation of a `PropositionalGenFormula` under truth-function assignment
`g` and atomic valuation `v`. -/
def evalGenBool (g : ∀ c : S, (Fin (arity c) → Bool) → Bool) (v : P → Bool) :
    PropositionalGenFormula S arity P → Bool
  | .atom p => v p
  | .op c F => g c (fun i ↦ evalGenBool g v (F i))

/-- Definitional unfolding of `PropositionalGenFormula.evalGenBool`. -/
theorem evalGenBool_def (g : ∀ c : S, (Fin (arity c) → Bool) → Bool) (v : P → Bool)
    (φ : PropositionalGenFormula S arity P) :
    evalGenBool g v φ = match φ with
      | .atom p => v p
      | .op c F => g c (fun i ↦ evalGenBool g v (F i)) := by cases φ <;> rfl

@[simp, grind =] lemma evalGenBool_atom (g : ∀ c : S, (Fin (arity c) → Bool) → Bool)
    (v : P → Bool) (p : P) : evalGenBool g v (.atom p) = v p := rfl

@[simp, grind =] lemma evalGenBool_op (g : ∀ c : S, (Fin (arity c) → Bool) → Bool)
    (v : P → Bool) (c : S) (F : Fin (arity c) → PropositionalGenFormula S arity P) :
    evalGenBool g v (.op c F) = g c (fun i ↦ evalGenBool g v (F i)) := rfl

/-- Classical semantic consequence `Γ ⊨_g Δ` on `PropositionalGenFormula`. -/
def classicalGenEntails (g : ∀ c : S, (Fin (arity c) → Bool) → Bool)
    (Γ Δ : Set (PropositionalGenFormula S arity P)) : Prop :=
  ∀ v : P → Bool, (∀ φ ∈ Γ, evalGenBool g v φ = true) → ∃ ψ ∈ Δ, evalGenBool g v ψ = true

/-- Definitional characterization of `PropositionalGenFormula.classicalGenEntails`. -/
@[simp, grind =] theorem classicalGenEntails_iff
    (g : ∀ c : S, (Fin (arity c) → Bool) → Bool)
    (Γ Δ : Set (PropositionalGenFormula S arity P)) :
    classicalGenEntails g Γ Δ ↔
      ∀ v : P → Bool, (∀ φ ∈ Γ, evalGenBool g v φ = true) →
        ∃ ψ ∈ Δ, evalGenBool g v ψ = true := Iff.rfl

/-- Classical consequence on atomic sequents holds if and only if premise and conclusion sets
overlap. -/
theorem classicalGenEntails_atomic_iff (g : ∀ c : S, (Fin (arity c) → Bool) → Bool)
    {Γ Δ : Set (PropositionalGenFormula S arity P)}
    (hΓ : ∀ φ ∈ Γ, φ.IsAtomic) (hΔ : ∀ ψ ∈ Δ, ψ.IsAtomic) :
    classicalGenEntails g Γ Δ ↔ (Γ ∩ Δ).Nonempty := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφΓ, hφΔ⟩ v hv ↦ ⟨φ, hφΔ, hv φ hφΓ⟩⟩
  by_contra hinter
  obtain ⟨ψ, hψΔ, hψval⟩ := h (fun p ↦ decide (.atom p ∈ Γ)) fun φ hφ ↦ by
    obtain ⟨p, rfl⟩ := hΓ φ hφ; simp [hφ]
  obtain ⟨q, rfl⟩ := hΔ ψ hψΔ
  simp only [evalGenBool_atom, decide_eq_true_eq] at hψval
  exact hinter ⟨.atom q, hψval, hψΔ⟩

end SyntaxAndSemantics

section GentzenRegularityDefs
variable {S : Type u} {arity : S → ℕ} {P : Type v}

/-- Strong atomic reflexivity (overlap) on all sequents of atomic formulas. -/
def AtomicOverlap
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop) : Prop :=
  ∀ Γ Δ, (∀ φ ∈ Γ, φ.IsAtomic) → (∀ ψ ∈ Δ, ψ.IsAtomic) → (entails Γ Δ ↔ (Γ ∩ Δ).Nonempty)

/-- Definitional characterization of `AtomicOverlap`. -/
@[simp, grind =] theorem atomicOverlap_iff
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop) :
    AtomicOverlap entails ↔
      ∀ Γ Δ, (∀ φ ∈ Γ, φ.IsAtomic) → (∀ ψ ∈ Δ, ψ.IsAtomic) →
        (entails Γ Δ ↔ (Γ ∩ Δ).Nonempty) := Iff.rfl

/-- Strong atomic reflexivity (overlap) restricted to finite sequents of atomic formulas. -/
def AtomicOverlapFinite
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop) : Prop :=
  ∀ Γ Δ, Γ.Finite → Δ.Finite →
    (∀ φ ∈ Γ, φ.IsAtomic) → (∀ ψ ∈ Δ, ψ.IsAtomic) → (entails Γ Δ ↔ (Γ ∩ Δ).Nonempty)

/-- Definitional characterization of `AtomicOverlapFinite`. -/
@[simp, grind =] theorem atomicOverlapFinite_iff
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop) :
    AtomicOverlapFinite entails ↔
      ∀ Γ Δ, Γ.Finite → Δ.Finite →
        (∀ φ ∈ Γ, φ.IsAtomic) → (∀ ψ ∈ Δ, ψ.IsAtomic) →
          (entails Γ Δ ↔ (Γ ∩ Δ).Nonempty) := Iff.rfl

/-- Every relation satisfying full `AtomicOverlap` satisfies `AtomicOverlapFinite`. -/
theorem atomicOverlapFinite_of_atomicOverlap
    {entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop}
    (h : AtomicOverlap entails) : AtomicOverlapFinite entails :=
  fun Γ Δ _ _ hΓ hΔ ↦ h Γ Δ hΓ hΔ

/-- Uncoupled Gentzen-regularity of connective `c` on arbitrary sequents. -/
def IsGentzenRegular
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop) (c : S) : Prop :=
  ∃ Bp Bc : Set (Finset (Fin (arity c)) × Finset (Fin (arity c))),
    ∀ Γ Δ F,
      (entails (insert (.op c F) Γ) Δ ↔
        ∀ p ∈ Bp, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) ∧
      (entails Γ (insert (.op c F) Δ) ↔
        ∀ p ∈ Bc, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ))

/-- Definitional characterization of `IsGentzenRegular`. -/
@[simp, grind =] theorem isGentzenRegular_iff
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop) (c : S) :
    IsGentzenRegular entails c ↔
      ∃ Bp Bc : Set (Finset (Fin (arity c)) × Finset (Fin (arity c))),
        ∀ Γ Δ F,
          (entails (insert (.op c F) Γ) Δ ↔
            ∀ p ∈ Bp, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) ∧
          (entails Γ (insert (.op c F) Δ) ↔
            ∀ p ∈ Bc, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) := Iff.rfl

/-- Uncoupled Gentzen-regularity of connective `c` restricted to finite sequents. -/
def IsGentzenRegularFinite
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop) (c : S) : Prop :=
  ∃ Bp Bc : Set (Finset (Fin (arity c)) × Finset (Fin (arity c))),
    ∀ Γ Δ, Γ.Finite → Δ.Finite → ∀ F,
      (entails (insert (.op c F) Γ) Δ ↔
        ∀ p ∈ Bp, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) ∧
      (entails Γ (insert (.op c F) Δ) ↔
        ∀ p ∈ Bc, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ))

/-- Definitional characterization of `IsGentzenRegularFinite`. -/
@[simp, grind =] theorem isGentzenRegularFinite_iff
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop) (c : S) :
    IsGentzenRegularFinite entails c ↔
      ∃ Bp Bc : Set (Finset (Fin (arity c)) × Finset (Fin (arity c))),
        ∀ Γ Δ, Γ.Finite → Δ.Finite → ∀ F,
          (entails (insert (.op c F) Γ) Δ ↔
            ∀ p ∈ Bp, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) ∧
          (entails Γ (insert (.op c F) Δ) ↔
            ∀ p ∈ Bc, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) := Iff.rfl

/-- Boolean-consistency linkage between premise/conclusion rule sets `Bp, Bc` and an $n$-ary
truth function `f`. -/
def GentzenRuleConsistent {n : ℕ} (Bp Bc : Set (Finset (Fin n) × Finset (Fin n)))
    (f : (Fin n → Bool) → Bool) : Prop :=
  (∀ a : Fin n → Bool, f a = false ↔
    ∀ p ∈ Bp, (∀ i ∈ p.1, a i = true) → ∃ j ∈ p.2, a j = true) ∧
  (∀ a : Fin n → Bool, f a = true ↔
    ∀ p ∈ Bc, (∀ i ∈ p.1, a i = true) → ∃ j ∈ p.2, a j = true)

/-- Definitional characterization of `GentzenRuleConsistent`. -/
@[simp, grind =] theorem gentzenRuleConsistent_iff {n : ℕ}
    (Bp Bc : Set (Finset (Fin n) × Finset (Fin n))) (f : (Fin n → Bool) → Bool) :
    GentzenRuleConsistent Bp Bc f ↔
      (∀ a : Fin n → Bool, f a = false ↔
        ∀ p ∈ Bp, (∀ i ∈ p.1, a i = true) → ∃ j ∈ p.2, a j = true) ∧
      (∀ a : Fin n → Bool, f a = true ↔
        ∀ p ∈ Bc, (∀ i ∈ p.1, a i = true) → ∃ j ∈ p.2, a j = true) := Iff.rfl

/-- Gentzen-regularity of connective `c` coupled with Boolean consistency for `gc` on arbitrary
sequents. -/
def IsGentzenRegularFor
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop)
    (c : S) (gc : (Fin (arity c) → Bool) → Bool) : Prop :=
  ∃ Bp Bc : Set (Finset (Fin (arity c)) × Finset (Fin (arity c))),
    GentzenRuleConsistent Bp Bc gc ∧
    ∀ Γ Δ F,
      (entails (insert (.op c F) Γ) Δ ↔
        ∀ p ∈ Bp, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) ∧
      (entails Γ (insert (.op c F) Δ) ↔
        ∀ p ∈ Bc, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ))

/-- Definitional characterization of `IsGentzenRegularFor`. -/
@[simp, grind =] theorem isGentzenRegularFor_iff
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop)
    (c : S) (gc : (Fin (arity c) → Bool) → Bool) :
    IsGentzenRegularFor entails c gc ↔
      ∃ Bp Bc : Set (Finset (Fin (arity c)) × Finset (Fin (arity c))),
        GentzenRuleConsistent Bp Bc gc ∧
        ∀ Γ Δ F,
          (entails (insert (.op c F) Γ) Δ ↔
            ∀ p ∈ Bp, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) ∧
          (entails Γ (insert (.op c F) Δ) ↔
            ∀ p ∈ Bc, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) := Iff.rfl

/-- Gentzen-regularity of connective `c` coupled with Boolean consistency for `gc` on finite
sequents. -/
def IsGentzenRegularFiniteFor
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop)
    (c : S) (gc : (Fin (arity c) → Bool) → Bool) : Prop :=
  ∃ Bp Bc : Set (Finset (Fin (arity c)) × Finset (Fin (arity c))),
    GentzenRuleConsistent Bp Bc gc ∧
    ∀ Γ Δ, Γ.Finite → Δ.Finite → ∀ F,
      (entails (insert (.op c F) Γ) Δ ↔
        ∀ p ∈ Bp, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) ∧
      (entails Γ (insert (.op c F) Δ) ↔
        ∀ p ∈ Bc, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ))

/-- Definitional characterization of `IsGentzenRegularFiniteFor`. -/
@[simp, grind =] theorem isGentzenRegularFiniteFor_iff
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop)
    (c : S) (gc : (Fin (arity c) → Bool) → Bool) :
    IsGentzenRegularFiniteFor entails c gc ↔
      ∃ Bp Bc : Set (Finset (Fin (arity c)) × Finset (Fin (arity c))),
        GentzenRuleConsistent Bp Bc gc ∧
        ∀ Γ Δ, Γ.Finite → Δ.Finite → ∀ F,
          (entails (insert (.op c F) Γ) Δ ↔
            ∀ p ∈ Bp, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) ∧
          (entails Γ (insert (.op c F) Δ) ↔
            ∀ p ∈ Bc, entails (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) := Iff.rfl

/-- `IsGentzenRegularFor` forgets the consistency condition to `IsGentzenRegular`. -/
theorem isGentzenRegular_of_isGentzenRegularFor
    {entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop}
    {c : S} {gc : (Fin (arity c) → Bool) → Bool}
    (h : IsGentzenRegularFor entails c gc) : IsGentzenRegular entails c :=
  let ⟨Bp, Bc, _, hr⟩ := h; ⟨Bp, Bc, hr⟩

/-- `IsGentzenRegularFor` implies `IsGentzenRegularFiniteFor`. -/
theorem isGentzenRegularFiniteFor_of_isGentzenRegularFor
    {entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop}
    {c : S} {gc : (Fin (arity c) → Bool) → Bool}
    (h : IsGentzenRegularFor entails c gc) : IsGentzenRegularFiniteFor entails c gc :=
  let ⟨Bp, Bc, hc, hr⟩ := h; ⟨Bp, Bc, hc, fun Γ Δ _ _ F ↦ hr Γ Δ F⟩

/-- `IsGentzenRegular` implies `IsGentzenRegularFinite`. -/
theorem isGentzenRegularFinite_of_isGentzenRegular
    {entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop}
    {c : S} (h : IsGentzenRegular entails c) : IsGentzenRegularFinite entails c :=
  let ⟨Bp, Bc, hr⟩ := h; ⟨Bp, Bc, fun Γ Δ _ _ F ↦ hr Γ Δ F⟩

end GentzenRegularityDefs

section CanonicalRules
variable {S : Type u} {arity : S → ℕ} {P : Type v}

/-- Truth-table clause `(T, F)` separating row `a : Fin n → Bool` from all other rows. -/
def truthTableClause {n : ℕ} (a : Fin n → Bool) : Finset (Fin n) × Finset (Fin n) :=
  (Finset.univ.filter (fun i ↦ a i = true), Finset.univ.filter (fun j ↦ a j = false))

/-- Definitional unfolding of `truthTableClause`. -/
theorem truthTableClause_def {n : ℕ} (a : Fin n → Bool) :
    truthTableClause a =
      (Finset.univ.filter (fun i ↦ a i = true), Finset.univ.filter (fun j ↦ a j = false)) := rfl

/-- Canonical Gentzen premise rule set generated by truth function `f`. -/
def canonicalPremiseRules {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Set (Finset (Fin n) × Finset (Fin n)) :=
  truthTableClause '' {a : Fin n → Bool | f a = true}

/-- Definitional unfolding of `canonicalPremiseRules`. -/
theorem canonicalPremiseRules_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    canonicalPremiseRules f = truthTableClause '' {a : Fin n → Bool | f a = true} := rfl

/-- Canonical Gentzen conclusion rule set generated by truth function `f`. -/
def canonicalConclRules {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Set (Finset (Fin n) × Finset (Fin n)) :=
  truthTableClause '' {a : Fin n → Bool | f a = false}

/-- Definitional unfolding of `canonicalConclRules`. -/
theorem canonicalConclRules_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    canonicalConclRules f = truthTableClause '' {a : Fin n → Bool | f a = false} := rfl

private lemma truthTableClause_satisfied_iff {n : ℕ} (a b : Fin n → Bool) :
    ((∀ i ∈ (truthTableClause a).1, b i = true) →
      ∃ j ∈ (truthTableClause a).2, b j = true) ↔ b ≠ a := by
  simp only [truthTableClause, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, funext_iff,
    not_forall]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ h1 ↦ ?_⟩
  · by_cases h1 : ∀ x, a x = true → b x = true
    · obtain ⟨j, haj, hbj⟩ := h h1
      exact ⟨j, by rw [haj, hbj]; decide⟩
    · push Not at h1; obtain ⟨k, hak, hbk⟩ := h1
      exact ⟨k, by rw [hak]; exact hbk⟩
  · by_cases hak : a k = true
    · exact absurd (h1 k hak) (by rw [hak] at hk; exact hk)
    · have hkf : a k = false := Bool.eq_false_iff.mpr hak
      exact ⟨k, hkf, Bool.eq_true_of_not_eq_false (by rw [← hkf]; exact hk)⟩

/-- Canonical truth-table rule sets satisfy `GentzenRuleConsistent` for every truth function `f`
and every arity `n ≥ 0` (including 0-ary connectives). -/
theorem gentzenRuleConsistent_canonical {n : ℕ} (f : (Fin n → Bool) → Bool) :
    GentzenRuleConsistent (canonicalPremiseRules f) (canonicalConclRules f) f := by
  rw [gentzenRuleConsistent_iff, canonicalPremiseRules_def, canonicalConclRules_def]
  refine ⟨fun a ↦ ⟨fun hf p hp ↦ ?_, fun h ↦ ?_⟩, fun a ↦ ⟨fun ht p hp ↦ ?_, fun h ↦ ?_⟩⟩
  · rcases hp with ⟨b, hb, rfl⟩
    rw [truthTableClause_satisfied_iff]
    intro hba
    subst hba
    change f a = true at hb
    rw [hb] at hf
    cases hf
  · by_contra hf
    have ht : f a = true := Bool.eq_true_of_not_eq_false hf
    have hsat := h (truthTableClause a) ⟨a, ht, rfl⟩
    rw [truthTableClause_satisfied_iff] at hsat
    exact hsat rfl
  · rcases hp with ⟨b, hb, rfl⟩
    rw [truthTableClause_satisfied_iff]
    intro hba
    subst hba
    change f a = false at hb
    rw [hb] at ht
    cases ht
  · by_contra ht
    have hf : f a = false := Bool.eq_false_iff.mpr ht
    have hsat := h (truthTableClause a) ⟨a, hf, rfl⟩
    rw [truthTableClause_satisfied_iff] at hsat
    exact hsat rfl

/-- Any pair of rule sets `(Bp, Bc)` satisfying `GentzenRuleConsistent Bp Bc (g c)` realizes the
bidirectional Gentzen rules of `classicalGenEntails g` at connective `c`. -/
theorem classicalGenEntails_gentzenRules_of_consistent
    (g : ∀ c : S, (Fin (arity c) → Bool) → Bool) {c : S}
    {Bp Bc : Set (Finset (Fin (arity c)) × Finset (Fin (arity c)))}
    (hcons : GentzenRuleConsistent Bp Bc (g c))
    (Γ Δ : Set (PropositionalGenFormula S arity P))
    (F : Fin (arity c) → PropositionalGenFormula S arity P) :
    (classicalGenEntails g (insert (.op c F) Γ) Δ ↔
      ∀ p ∈ Bp, classicalGenEntails g (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) ∧
    (classicalGenEntails g Γ (insert (.op c F) Δ) ↔
      ∀ p ∈ Bc, classicalGenEntails g (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) := by
  have hc := (gentzenRuleConsistent_iff Bp Bc (g c)).mp hcons
  simp only [classicalGenEntails_iff, Set.mem_insert_iff, forall_eq_or_imp, exists_eq_or_imp,
    evalGenBool_op, Set.mem_union, Set.mem_image, Finset.mem_coe]
  refine ⟨?_, ?_⟩
  · constructor
    · intro h p hp v hv
      have hΓ : ∀ φ ∈ Γ, evalGenBool g v φ = true := fun φ hφ ↦ hv φ (Or.inl hφ)
      have hp1 : ∀ i ∈ p.1, evalGenBool g v (F i) = true := fun i hi ↦
        hv (F i) (Or.inr ⟨i, hi, rfl⟩)
      by_cases hp2 : ∃ j ∈ p.2, evalGenBool g v (F j) = true
      · obtain ⟨j, hj, hvj⟩ := hp2
        exact ⟨F j, Or.inl ⟨j, hj, rfl⟩, hvj⟩
      · have hnotf : g c (fun i ↦ evalGenBool g v (F i)) ≠ false := fun hf ↦
          hp2 (((hc.1 _).mp hf) p hp hp1)
        obtain ⟨ψ, hψ, hvψ⟩ := h v ⟨Bool.eq_true_of_not_eq_false hnotf, hΓ⟩
        exact ⟨ψ, Or.inr hψ, hvψ⟩
    · intro h v ⟨ht, hΓ⟩
      have hnf : ∃ p ∈ Bp, (∀ i ∈ p.1, evalGenBool g v (F i) = true) ∧
          ∀ j ∈ p.2, evalGenBool g v (F j) ≠ true := by
        have hfalse : ¬∀ p ∈ Bp,
            (∀ i ∈ p.1, evalGenBool g v (F i) = true) →
              ∃ j ∈ p.2, evalGenBool g v (F j) = true :=
          fun hall ↦ by have hf := (hc.1 _).mpr hall; simp [ht] at hf
        push Not at hfalse; exact hfalse
      obtain ⟨p, hp, hp1, hp2⟩ := hnf
      have hv : ∀ φ, (φ ∈ Γ ∨ ∃ i ∈ p.1, F i = φ) → evalGenBool g v φ = true := by
        rintro φ (hφ | ⟨i, hi, rfl⟩)
        · exact hΓ φ hφ
        · exact hp1 i hi
      obtain ⟨ψ, hψ, hvψ⟩ := h p hp v hv
      exact hψ.elim (fun ⟨j, hj, e⟩ ↦ absurd (e ▸ hvψ) (hp2 j hj)) fun hψΔ ↦ ⟨ψ, hψΔ, hvψ⟩
  · constructor
    · intro h p hp v hv
      have hΓ : ∀ φ ∈ Γ, evalGenBool g v φ = true := fun φ hφ ↦ hv φ (Or.inl hφ)
      have hp1 : ∀ i ∈ p.1, evalGenBool g v (F i) = true := fun i hi ↦
        hv (F i) (Or.inr ⟨i, hi, rfl⟩)
      rcases h v hΓ with ht | ⟨ψ, hψ, hvψ⟩
      · obtain ⟨j, hj, hvj⟩ := ((hc.2 _).mp ht) p hp hp1
        exact ⟨F j, Or.inl ⟨j, hj, rfl⟩, hvj⟩
      · exact ⟨ψ, Or.inr hψ, hvψ⟩
    · intro h v hΓ
      by_cases hΔ : ∃ ψ ∈ Δ, evalGenBool g v ψ = true
      · exact Or.inr hΔ
      · refine Or.inl ((hc.2 _).mpr fun p hp hp1 ↦ ?_)
        have hv : ∀ φ, (φ ∈ Γ ∨ ∃ i ∈ p.1, F i = φ) → evalGenBool g v φ = true := by
          rintro φ (hφ | ⟨i, hi, rfl⟩)
          · exact hΓ φ hφ
          · exact hp1 i hi
        obtain ⟨ψ, hψ, hvψ⟩ := h p hp v hv
        exact hψ.elim (fun ⟨j, hj, e⟩ ↦ ⟨j, hj, e ▸ hvψ⟩)
          fun hψΔ ↦ absurd ⟨ψ, hψΔ, hvψ⟩ hΔ

/-- For every signature `S`, truth-function family `g`, and connective `c : S` (including 0-ary
connectives), `classicalGenEntails g` satisfies `IsGentzenRegularFor` at `c`. -/
theorem isGentzenRegularFor_classicalGenEntails
    (g : ∀ c : S, (Fin (arity c) → Bool) → Bool) (c : S) :
    IsGentzenRegularFor (classicalGenEntails g (P := P)) c (g c) :=
  ⟨canonicalPremiseRules (g c), canonicalConclRules (g c),
    gentzenRuleConsistent_canonical (g c),
    classicalGenEntails_gentzenRules_of_consistent g (gentzenRuleConsistent_canonical (g c))⟩

/-- Zero-ary `⊤` (`arity c = 0`, `g c _ = true`) has empty canonical conclusion rule set, so
`Γ ⊢ insert (.op c F) Δ` holds unconditionally. -/
theorem canonicalConclRules_zero_top {f : (Fin 0 → Bool) → Bool} (hf : ∀ a, f a = true) :
    canonicalConclRules f = ∅ := by
  ext p; simp [canonicalConclRules_def, hf]

end CanonicalRules

section RepairedLemmaGR
variable {S : Type u} {arity : S → ℕ} {P : Type v}

private lemma sum_union_weight_le {α : Type*} [DecidableEq α] (w : α → ℕ) (A B : Finset α) :
    ∑ x ∈ A ∪ B, w x ≤ ∑ x ∈ A, w x + ∑ x ∈ B, w x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  omega

private lemma sum_image_weight_le {α ι : Type*} [DecidableEq α] (w : α → ℕ)
    (s : Finset ι) (F : ι → α) : ∑ x ∈ s.image F, w x ≤ ∑ i ∈ s, w (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hfa : F a ∈ s.image F
    · rw [Finset.insert_eq_of_mem hfa]; omega
    · rw [Finset.sum_insert hfa]; omega

private lemma gentzen_regular_step_weight_lt {S : Type u} {arity : S → ℕ} {P : Type v}
    [DecidableEq (PropositionalGenFormula S arity P)]
    (S₁ S₂ : Finset (PropositionalGenFormula S arity P))
    {c : S} (F : Fin (arity c) → PropositionalGenFormula S arity P)
    (hmem : .op c F ∈ S₁) (p : Finset (Fin (arity c)) × Finset (Fin (arity c))) :
    ∑ x ∈ (S₁.erase (.op c F) ∪ p.1.image F), x.weight +
        ∑ y ∈ (p.2.image F ∪ S₂), y.weight <
      ∑ x ∈ S₁, x.weight + ∑ y ∈ S₂, y.weight := by
  have h1 := sum_union_weight_le weight (S₁.erase (.op c F)) (p.1.image F)
  have h2 := sum_union_weight_le weight (p.2.image F) S₂
  have h3 := sum_image_weight_le weight p.1 F
  have h4 := sum_image_weight_le weight p.2 F
  have h5 := Finset.sum_sdiff (f := fun i ↦ weight (F i)) (Finset.subset_univ p.1)
  have h6 := Finset.sum_sdiff (f := fun i ↦ weight (F i)) (Finset.subset_univ p.2)
  have h7 := Finset.add_sum_erase S₁ weight hmem
  rw [weight_op] at h7
  omega

private lemma finset_coe_insert_erase {α : Type*} [DecidableEq α] (S : Finset α) {a : α}
    (ha : a ∈ S) : insert a ((S.erase a : Finset α) : Set α) = (S : Set α) := by
  ext x; simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase, ne_eq]
  exact ⟨fun h ↦ h.elim (fun e ↦ e ▸ ha) (fun ⟨_, h⟩ ↦ h),
    fun hx ↦ if e : x = a then Or.inl e else Or.inr ⟨e, hx⟩⟩

private lemma gentzen_regular_finite_sound_aux
    {g : ∀ c : S, (Fin (arity c) → Bool) → Bool}
    {entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop}
    (hatom : AtomicOverlapFinite entails)
    (hreg : ∀ c : S, IsGentzenRegularFiniteFor entails c (g c)) :
    ∀ k : ℕ, ∀ SΓ SΔ : Finset (PropositionalGenFormula S arity P),
      ∑ φ ∈ SΓ, φ.weight + ∑ ψ ∈ SΔ, ψ.weight = k →
      (entails (SΓ : Set _) (SΔ : Set _) ↔
        classicalGenEntails g (P := P) (SΓ : Set _) (SΔ : Set _)) := by
  intro k
  refine Nat.strongRecOn k fun k ih SΓ SΔ hk ↦ ?_
  classical
  by_cases hΓ : ∃ φ ∈ SΓ, ¬φ.IsAtomic
  · obtain ⟨φ, hφ, hna⟩ := hΓ
    cases φ with
    | atom p => exact absurd (isAtomic_atom p) hna
    | op c F =>
      obtain ⟨Bp, _, hcons, hr⟩ := hreg c
      let SΓ' := SΓ.erase (.op c F)
      have hL := (hr (SΓ' : Set _) (SΔ : Set _) SΓ'.finite_toSet SΔ.finite_toSet F).1
      have hR := (classicalGenEntails_gentzenRules_of_consistent g hcons
        (SΓ' : Set _) (SΔ : Set _) F).1
      rw [finset_coe_insert_erase SΓ hφ] at hL hR
      rw [hL, hR]
      refine forall₂_congr fun p _ ↦ ?_
      let SΓ₁ := SΓ' ∪ p.1.image F
      let SΔ₁ := p.2.image F ∪ SΔ
      have hcoeΓ : ((SΓ' : Set _) ∪ F '' (p.1 : Set _)) = (SΓ₁ : Set _) := by
        simp [SΓ₁, Finset.coe_union, Finset.coe_image]
      have hcoeΔ : ((F '' (p.2 : Set _)) ∪ (SΔ : Set _)) = (SΔ₁ : Set _) := by
        simp [SΔ₁, Finset.coe_union, Finset.coe_image]
      rw [hcoeΓ, hcoeΔ]
      have hwt := gentzen_regular_step_weight_lt SΓ SΔ F hφ p
      rw [hk] at hwt
      exact ih _ hwt SΓ₁ SΔ₁ rfl
  · by_cases hΔ : ∃ ψ ∈ SΔ, ¬ψ.IsAtomic
    · obtain ⟨ψ, hψ, hna⟩ := hΔ
      cases ψ with
      | atom p => exact absurd (isAtomic_atom p) hna
      | op c F =>
        obtain ⟨_, Bc, hcons, hr⟩ := hreg c
        let SΔ' := SΔ.erase (.op c F)
        have hL := (hr (SΓ : Set _) (SΔ' : Set _) SΓ.finite_toSet SΔ'.finite_toSet F).2
        have hR := (classicalGenEntails_gentzenRules_of_consistent g hcons
          (SΓ : Set _) (SΔ' : Set _) F).2
        rw [finset_coe_insert_erase SΔ hψ] at hL hR
        rw [hL, hR]
        refine forall₂_congr fun p _ ↦ ?_
        let SΓ₁ := SΓ ∪ p.1.image F
        let SΔ₁ := p.2.image F ∪ SΔ'
        have hcoeΓ : ((SΓ : Set _) ∪ F '' (p.1 : Set _)) = (SΓ₁ : Set _) := by
          simp [SΓ₁, Finset.coe_union, Finset.coe_image]
        have hcoeΔ : ((F '' (p.2 : Set _)) ∪ (SΔ' : Set _)) = (SΔ₁ : Set _) := by
          simp [SΔ₁, Finset.coe_union, Finset.coe_image]
        rw [hcoeΓ, hcoeΔ]
        have hwt := gentzen_regular_step_weight_lt SΔ SΓ F hψ (p.2, p.1)
        have hsum1 : ∑ x ∈ SΓ₁, x.weight + ∑ y ∈ SΔ₁, y.weight < k := by
          have hcomm : ∑ x ∈ SΓ₁, x.weight + ∑ y ∈ SΔ₁, y.weight =
              ∑ x ∈ SΔ.erase (.op c F) ∪ (p.2, p.1).1.image F, x.weight +
                ∑ y ∈ (p.2, p.1).2.image F ∪ SΓ, y.weight := by
            dsimp only [SΓ₁, SΔ₁, SΔ']
            rw [Finset.union_comm SΓ (p.1.image F), Finset.union_comm (p.2.image F) _, add_comm]
          rw [hcomm]
          exact lt_of_lt_of_eq hwt (by rw [add_comm, hk])
        exact ih _ hsum1 SΓ₁ SΔ₁ rfl
    · push Not at hΓ hΔ
      rw [(atomicOverlapFinite_iff entails).mp hatom _ _ SΓ.finite_toSet SΔ.finite_toSet
          (fun φ hφ ↦ hΓ φ hφ) (fun ψ hψ ↦ hΔ ψ hψ),
        classicalGenEntails_atomic_iff g (fun φ hφ ↦ hΓ φ hφ) (fun ψ hψ ↦ hΔ ψ hψ)]

/-- Any consequence relation agreeing with `classicalGenEntails g` on all sequents satisfies
`AtomicOverlap` and `IsGentzenRegularFor` for every connective. -/
theorem gentzen_regular_of_classical_eq
    {g : ∀ c : S, (Fin (arity c) → Bool) → Bool}
    {entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop}
    (heq : ∀ Γ Δ, entails Γ Δ ↔ classicalGenEntails g Γ Δ) :
    AtomicOverlap entails ∧ ∀ c : S, IsGentzenRegularFor entails c (g c) := by
  refine ⟨fun Γ Δ hΓ hΔ ↦ ?_, fun c ↦ ?_⟩
  · rw [heq Γ Δ]; exact classicalGenEntails_atomic_iff g hΓ hΔ
  · obtain ⟨Bp, Bc, hcons, hr⟩ := isGentzenRegularFor_classicalGenEntails (P := P) g c
    refine ⟨Bp, Bc, hcons, fun Γ Δ F ↦ ?_⟩
    simp only [heq]; exact hr Γ Δ F

/-- A consequence relation agrees with `classicalGenEntails g` on all finite sequents if and only
if it satisfies `AtomicOverlapFinite` and `IsGentzenRegularFiniteFor` for every connective `c`. -/
theorem gentzen_regular_classical_finite_iff
    (g : ∀ c : S, (Fin (arity c) → Bool) → Bool)
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop) :
    (∀ Γ Δ, Γ.Finite → Δ.Finite → (entails Γ Δ ↔ classicalGenEntails g Γ Δ)) ↔
      AtomicOverlapFinite entails ∧ ∀ c : S, IsGentzenRegularFiniteFor entails c (g c) := by
  constructor
  · intro heq
    refine ⟨fun Γ Δ hΓ hΔ haΓ haΔ ↦ ?_, fun c ↦ ?_⟩
    · rw [heq Γ Δ hΓ hΔ]; exact classicalGenEntails_atomic_iff g haΓ haΔ
    · obtain ⟨Bp, Bc, hcons, hr⟩ := isGentzenRegularFor_classicalGenEntails (P := P) g c
      refine ⟨Bp, Bc, hcons, fun Γ Δ hΓ hΔ F ↦ ?_⟩
      have hL := heq (insert (.op c F) Γ) Δ (hΓ.insert _) hΔ
      have hR := heq Γ (insert (.op c F) Δ) hΓ (hΔ.insert _)
      rw [hL, hR]
      refine ⟨?_, ?_⟩
      · rw [(hr Γ Δ F).1]
        exact forall₂_congr fun p _ ↦
          (heq _ _ (hΓ.union (p.1.finite_toSet.image F))
            ((p.2.finite_toSet.image F).union hΔ)).symm
      · rw [(hr Γ Δ F).2]
        exact forall₂_congr fun p _ ↦
          (heq _ _ (hΓ.union (p.1.finite_toSet.image F))
            ((p.2.finite_toSet.image F).union hΔ)).symm
  · rintro ⟨hatom, hreg⟩ Γ Δ hΓ hΔ
    have h := gentzen_regular_finite_sound_aux hatom hreg
      (∑ φ ∈ hΓ.toFinset, φ.weight + ∑ ψ ∈ hΔ.toFinset, ψ.weight)
      hΓ.toFinset hΔ.toFinset rfl
    simpa [Set.Finite.coe_toFinset] using h

end RepairedLemmaGR

/-! ### Part 2: Standard 3-Connective `StdOp` and Erratum 2 Disproof A -/

/-- The standard three propositional connectives `(¬, ∧, ∨)`. -/
inductive StdOp : Type
  | neg
  | conj
  | disj
  deriving DecidableEq, Repr

/-- Arity function for `StdOp` (`1, 2, 2`). -/
@[reducible] def stdArity : StdOp → ℕ
  | .neg => 1
  | .conj => 2
  | .disj => 2

/-- Definitional unfolding of `stdArity`. -/
theorem stdArity_def (c : StdOp) :
    stdArity c = match c with | .neg => 1 | .conj => 2 | .disj => 2 := by cases c <;> rfl

lemma stdArity_neg : stdArity .neg = 1 := rfl
lemma stdArity_conj : stdArity .conj = 2 := rfl
lemma stdArity_disj : stdArity .disj = 2 := rfl

/-- Standard classical Boolean truth functions for `StdOp`. -/
def stdTruthFun : (c : StdOp) → (Fin (stdArity c) → Bool) → Bool
  | .neg, a => !(a 0)
  | .conj, a => a 0 && a 1
  | .disj, a => a 0 || a 1

/-- Definitional unfolding of `stdTruthFun`. -/
theorem stdTruthFun_def (c : StdOp) (a : Fin (stdArity c) → Bool) :
    stdTruthFun c a = match c, a with
      | .neg, a => !(a 0)
      | .conj, a => a 0 && a 1
      | .disj, a => a 0 || a 1 := by cases c <;> rfl

@[simp, grind =] lemma stdTruthFun_neg (a : Fin 1 → Bool) : stdTruthFun .neg a = !(a 0) := rfl
@[simp, grind =] lemma stdTruthFun_conj (a : Fin 2 → Bool) :
    stdTruthFun .conj a = (a 0 && a 1) := rfl
@[simp, grind =] lemma stdTruthFun_disj (a : Fin 2 → Bool) :
    stdTruthFun .disj a = (a 0 || a 1) := rfl

section StdTranslation
variable {P : Type*}

/-- Translation from `PropositionalFormula P` into `PropositionalGenFormula StdOp stdArity P`. -/
def toGenFormula : PropositionalFormula P → PropositionalGenFormula StdOp stdArity P
  | .atom p => .atom p
  | .neg φ => .op .neg (fun _ ↦ toGenFormula φ)
  | .conj φ ψ => .op .conj (fun i ↦ if i = 0 then toGenFormula φ else toGenFormula ψ)
  | .disj φ ψ => .op .disj (fun i ↦ if i = 0 then toGenFormula φ else toGenFormula ψ)

/-- Inverse translation from `PropositionalGenFormula StdOp stdArity P` into
`PropositionalFormula P`. -/
def ofGenFormula : PropositionalGenFormula StdOp stdArity P → PropositionalFormula P
  | .atom p => .atom p
  | .op .neg F => .neg (ofGenFormula (F 0))
  | .op .conj F => .conj (ofGenFormula (F 0)) (ofGenFormula (F 1))
  | .op .disj F => .disj (ofGenFormula (F 0)) (ofGenFormula (F 1))

@[simp, grind =] lemma toGenFormula_atom (p : P) : toGenFormula (.atom p) = .atom p := rfl
@[simp, grind =] lemma toGenFormula_neg (φ : PropositionalFormula P) :
    toGenFormula (.neg φ) = .op .neg (fun _ ↦ toGenFormula φ) := rfl
@[simp, grind =] lemma toGenFormula_conj (φ ψ : PropositionalFormula P) :
    toGenFormula (.conj φ ψ) =
      .op .conj (fun i ↦ if i = 0 then toGenFormula φ else toGenFormula ψ) := rfl
@[simp, grind =] lemma toGenFormula_disj (φ ψ : PropositionalFormula P) :
    toGenFormula (.disj φ ψ) =
      .op .disj (fun i ↦ if i = 0 then toGenFormula φ else toGenFormula ψ) := rfl

@[simp, grind =] lemma ofGenFormula_atom (p : P) : ofGenFormula (.atom p) = .atom p := rfl
@[simp, grind =] lemma ofGenFormula_op_neg
    (F : Fin 1 → PropositionalGenFormula StdOp stdArity P) :
    ofGenFormula (.op .neg F) = .neg (ofGenFormula (F 0)) := rfl
@[simp, grind =] lemma ofGenFormula_op_conj
    (F : Fin 2 → PropositionalGenFormula StdOp stdArity P) :
    ofGenFormula (.op .conj F) = .conj (ofGenFormula (F 0)) (ofGenFormula (F 1)) := rfl
@[simp, grind =] lemma ofGenFormula_op_disj
    (F : Fin 2 → PropositionalGenFormula StdOp stdArity P) :
    ofGenFormula (.op .disj F) = .disj (ofGenFormula (F 0)) (ofGenFormula (F 1)) := rfl

/-- `ofGenFormula ∘ toGenFormula = id`. -/
@[simp, grind =] theorem ofGenFormula_toGenFormula (φ : PropositionalFormula P) :
    ofGenFormula (toGenFormula φ) = φ := by
  induction φ <;> simp_all

/-- `toGenFormula ∘ ofGenFormula = id`. -/
@[simp, grind =] theorem toGenFormula_ofGenFormula
    (φ : PropositionalGenFormula StdOp stdArity P) :
    toGenFormula (ofGenFormula φ) = φ := by
  induction φ with
  | atom _ => rfl
  | op c F ih =>
    cases c with
    | neg =>
      simp only [ofGenFormula_op_neg, toGenFormula_neg]; congr 1; funext i
      rw [Fin.fin_one_eq_zero i]; exact ih 0
    | conj =>
      simp only [ofGenFormula_op_conj, toGenFormula_conj]; congr 1; funext i
      fin_cases i <;> simp [ih]
    | disj =>
      simp only [ofGenFormula_op_disj, toGenFormula_disj]; congr 1; funext i
      fin_cases i <;> simp [ih]

/-- Canonical equivalence between `PropositionalFormula P` and
`PropositionalGenFormula StdOp stdArity P`. -/
def equivGenFormula : PropositionalFormula P ≃ PropositionalGenFormula StdOp stdArity P where
  toFun := toGenFormula
  invFun := ofGenFormula
  left_inv := ofGenFormula_toGenFormula
  right_inv := toGenFormula_ofGenFormula

@[simp] lemma equivGenFormula_apply (φ : PropositionalFormula P) :
    equivGenFormula φ = toGenFormula φ := rfl
@[simp] lemma equivGenFormula_symm_apply (φ : PropositionalGenFormula StdOp stdArity P) :
    equivGenFormula.symm φ = ofGenFormula φ := rfl

/-- Classical evaluation commutes with `toGenFormula`. -/
@[simp, grind =] theorem evalGenBool_toGenFormula (v : P → Bool)
    (φ : PropositionalFormula P) :
    evalGenBool stdTruthFun v (toGenFormula φ) = φ.evalBool v := by
  induction φ <;> simp_all

/-- Atomicity is preserved by `toGenFormula`. -/
theorem isAtomic_toGenFormula_iff (φ : PropositionalFormula P) :
    (toGenFormula φ).IsAtomic ↔ φ.IsAtomic := by
  cases φ <;> simp [PropositionalFormula.isAtomic_iff]

/-- Atomicity is preserved by `ofGenFormula`. -/
theorem isAtomic_ofGenFormula_iff
    (φ : PropositionalGenFormula StdOp stdArity P) :
    (ofGenFormula φ).IsAtomic ↔ φ.IsAtomic := by
  cases φ with
  | atom _ => simp [PropositionalFormula.isAtomic_iff]
  | op c _ => cases c <;> simp [PropositionalFormula.isAtomic_iff]

/-- Classical entailment on `PropositionalFormula P` matches `classicalGenEntails stdTruthFun`
along `toGenFormula '' ·`. -/
theorem classicalGenEntails_image_toGenFormula_iff (Γ Δ : Set (PropositionalFormula P)) :
    classicalGenEntails stdTruthFun (toGenFormula '' Γ) (toGenFormula '' Δ) ↔
      PropositionalFormula.classicalEntails Γ Δ := by
  simp only [classicalGenEntails_iff, PropositionalFormula.classicalEntails_iff,
    Set.forall_mem_image, Set.exists_mem_image, evalGenBool_toGenFormula]

end StdTranslation

section Erratum2DisproofA
variable {P : Type*}

/-- Premise evaluation for `decoupledNegEntails`: `.neg` acts as the identity `id`. -/
def decoupledNegPremEval (v : P → Bool) : PropositionalGenFormula StdOp stdArity P → Bool
  | .atom p => v p
  | .op .neg F => decoupledNegPremEval v (F 0)
  | .op .conj F => decoupledNegPremEval v (F 0) && decoupledNegPremEval v (F 1)
  | .op .disj F => decoupledNegPremEval v (F 0) || decoupledNegPremEval v (F 1)

/-- Conclusion evaluation for `decoupledNegEntails`: `.neg` acts as constant `true`. -/
def decoupledNegConclEval (v : P → Bool) : PropositionalGenFormula StdOp stdArity P → Bool
  | .atom p => v p
  | .op .neg _ => true
  | .op .conj F => decoupledNegConclEval v (F 0) && decoupledNegConclEval v (F 1)
  | .op .disj F => decoupledNegConclEval v (F 0) || decoupledNegConclEval v (F 1)

@[simp, grind =] lemma decoupledNegPremEval_atom (v : P → Bool) (p : P) :
    decoupledNegPremEval v (.atom p) = v p := rfl
@[simp, grind =] lemma decoupledNegPremEval_neg (v : P → Bool)
    (F : Fin 1 → PropositionalGenFormula StdOp stdArity P) :
    decoupledNegPremEval v (.op .neg F) = decoupledNegPremEval v (F 0) := rfl
@[simp, grind =] lemma decoupledNegPremEval_conj (v : P → Bool)
    (F : Fin 2 → PropositionalGenFormula StdOp stdArity P) :
    decoupledNegPremEval v (.op .conj F) =
      (decoupledNegPremEval v (F 0) && decoupledNegPremEval v (F 1)) := rfl
@[simp, grind =] lemma decoupledNegPremEval_disj (v : P → Bool)
    (F : Fin 2 → PropositionalGenFormula StdOp stdArity P) :
    decoupledNegPremEval v (.op .disj F) =
      (decoupledNegPremEval v (F 0) || decoupledNegPremEval v (F 1)) := rfl

@[simp, grind =] lemma decoupledNegConclEval_atom (v : P → Bool) (p : P) :
    decoupledNegConclEval v (.atom p) = v p := rfl
@[simp, grind =] lemma decoupledNegConclEval_neg (v : P → Bool)
    (F : Fin 1 → PropositionalGenFormula StdOp stdArity P) :
    decoupledNegConclEval v (.op .neg F) = true := rfl
@[simp, grind =] lemma decoupledNegConclEval_conj (v : P → Bool)
    (F : Fin 2 → PropositionalGenFormula StdOp stdArity P) :
    decoupledNegConclEval v (.op .conj F) =
      (decoupledNegConclEval v (F 0) && decoupledNegConclEval v (F 1)) := rfl
@[simp, grind =] lemma decoupledNegConclEval_disj (v : P → Bool)
    (F : Fin 2 → PropositionalGenFormula StdOp stdArity P) :
    decoupledNegConclEval v (.op .disj F) =
      (decoupledNegConclEval v (F 0) || decoupledNegConclEval v (F 1)) := rfl

/-- Consequence relation evaluating premises via `decoupledNegPremEval` and conclusions via
`decoupledNegConclEval`. -/
def decoupledNegEntails
    (Γ Δ : Set (PropositionalGenFormula StdOp stdArity P)) : Prop :=
  ∀ v : P → Bool, (∀ φ ∈ Γ, decoupledNegPremEval v φ = true) →
    ∃ ψ ∈ Δ, decoupledNegConclEval v ψ = true

/-- Definitional characterization of `decoupledNegEntails`. -/
@[simp, grind =] theorem decoupledNegEntails_iff
    (Γ Δ : Set (PropositionalGenFormula StdOp stdArity P)) :
    decoupledNegEntails Γ Δ ↔
      ∀ v : P → Bool, (∀ φ ∈ Γ, decoupledNegPremEval v φ = true) →
        ∃ ψ ∈ Δ, decoupledNegConclEval v ψ = true := Iff.rfl

/-- `decoupledNegEntails` satisfies `AtomicOverlap` on all atomic sequents. -/
theorem atomicOverlap_decoupledNegEntails :
    AtomicOverlap (decoupledNegEntails (P := P)) := by
  classical
  refine fun Γ Δ hΓ hΔ ↦ ⟨fun h ↦ ?_, fun ⟨φ, hφΓ, hφΔ⟩ v hv ↦ ?_⟩
  · by_contra hinter
    obtain ⟨ψ, hψΔ, hψval⟩ := h (fun p ↦ decide (.atom p ∈ Γ)) fun φ hφ ↦ by
      obtain ⟨p, rfl⟩ := hΓ φ hφ; simp [hφ]
    obtain ⟨q, rfl⟩ := hΔ ψ hψΔ
    simp only [decoupledNegConclEval_atom, decide_eq_true_eq] at hψval
    exact hinter ⟨.atom q, hψval, hψΔ⟩
  · obtain ⟨p, rfl⟩ := hΓ φ hφΓ
    exact ⟨.atom p, hφΔ, hv (.atom p) hφΓ⟩

private lemma image_coe_empty {ι α : Type*} (F : ι → α) : F '' ((∅ : Finset ι) : Set ι) = ∅ := by
  simp

private lemma image_coe_singleton {ι α : Type*} (F : ι → α) (i : ι) :
    F '' (({i} : Finset ι) : Set ι) = {F i} := by simp

private lemma image_coe_pair {ι α : Type*} [DecidableEq ι] (F : ι → α) (i j : ι) :
    F '' (({i, j} : Finset ι) : Set ι) = insert (F i) {F j} := by
  simp

/-- `decoupledNegEntails` satisfies `IsGentzenRegular` for every `c : StdOp` on arbitrary sets. -/
theorem isGentzenRegular_decoupledNegEntails (c : StdOp) :
    IsGentzenRegular (decoupledNegEntails (P := P)) c := by
  cases c with
  | neg =>
    refine ⟨{({0}, ∅)}, ∅, fun Γ Δ F ↦ ⟨?_, ?_⟩⟩
    · simp only [decoupledNegEntails_iff, Set.mem_singleton_iff, forall_eq, image_coe_singleton,
        image_coe_empty, Set.empty_union, Set.union_singleton, Set.mem_insert_iff,
        forall_eq_or_imp, decoupledNegPremEval_neg]
    · simp only [Set.mem_empty_iff_false, false_imp_iff, forall_const, iff_true,
        decoupledNegEntails_iff, Set.mem_insert_iff, exists_eq_or_imp, decoupledNegConclEval_neg]
      exact fun _ _ ↦ Or.inl trivial
  | conj =>
    refine ⟨{({0, 1}, ∅)}, {(∅, {0}), (∅, {1})}, fun Γ Δ F ↦ ⟨?_, ?_⟩⟩
    · simp only [decoupledNegEntails_iff, Set.mem_singleton_iff, forall_eq, image_coe_pair,
        image_coe_empty, Set.mem_union, Set.mem_insert_iff, decoupledNegPremEval_conj,
        Bool.and_eq_true, Set.mem_empty_iff_false, false_or, or_imp, forall_and]
      exact ⟨fun h v ⟨hΓ, h0, h1⟩ ↦ h v ⟨⟨h0, h1⟩, hΓ⟩,
        fun h v ⟨⟨h0, h1⟩, hΓ⟩ ↦ h v ⟨hΓ, h0, h1⟩⟩
    · simp only [decoupledNegEntails_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq, image_coe_empty, Set.union_empty, image_coe_singleton,
        Set.singleton_union, exists_eq_or_imp, decoupledNegConclEval_conj, Bool.and_eq_true]
      exact ⟨fun h ↦ ⟨fun v hv ↦ (h v hv).elim (fun ⟨h0, _⟩ ↦ Or.inl h0) Or.inr,
          fun v hv ↦ (h v hv).elim (fun ⟨_, h1⟩ ↦ Or.inl h1) Or.inr⟩,
        fun ⟨h0, h1⟩ v hv ↦
          (h0 v hv).elim (fun ha ↦ (h1 v hv).elim (fun hb ↦ Or.inl ⟨ha, hb⟩) Or.inr) Or.inr⟩
  | disj =>
    refine ⟨{({0}, ∅), ({1}, ∅)}, {(∅, {0, 1})}, fun Γ Δ F ↦ ⟨?_, ?_⟩⟩
    · simp only [decoupledNegEntails_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq, image_coe_singleton, image_coe_empty, Set.empty_union,
        Set.union_singleton, decoupledNegPremEval_disj, Bool.or_eq_true]
      exact ⟨fun h ↦ ⟨fun v ⟨h0, hΓ⟩ ↦ h v ⟨Or.inl h0, hΓ⟩, fun v ⟨h1, hΓ⟩ ↦ h v ⟨Or.inr h1, hΓ⟩⟩,
        fun ⟨h0, h1⟩ v ⟨hd, hΓ⟩ ↦ hd.elim (fun ha ↦ h0 v ⟨ha, hΓ⟩) (fun hb ↦ h1 v ⟨hb, hΓ⟩)⟩
    · simp only [decoupledNegEntails_iff, Set.mem_singleton_iff, forall_eq, image_coe_empty,
        image_coe_pair, Set.mem_union, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
        exists_eq_or_imp, decoupledNegConclEval_disj, Bool.or_eq_true, or_assoc]

/-- Erratum 2 Disproof A: whenever `P` is nonempty, NO classical truth-function assignment `g`
agrees with `decoupledNegEntails` even on finite sequents. -/
theorem not_exists_classical_eq_decoupledNegEntails [Nonempty P] :
    ¬∃ g : ∀ c : StdOp, (Fin (stdArity c) → Bool) → Bool,
      ∀ Γ Δ : Set (PropositionalGenFormula StdOp stdArity P),
        Γ.Finite → Δ.Finite → (decoupledNegEntails Γ Δ ↔ classicalGenEntails g Γ Δ) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  rintro ⟨g, hg⟩
  let negP : PropositionalGenFormula StdOp stdArity P := .op .neg (fun _ ↦ .atom p)
  have h1 : decoupledNegEntails {negP} {.atom p} := fun v hv ↦
    ⟨.atom p, Set.mem_singleton _, by simpa [negP] using hv negP (Set.mem_singleton _)⟩
  have h2 : decoupledNegEntails ∅ ({negP} : Set _) := fun v _ ↦
    ⟨negP, Set.mem_singleton _, rfl⟩
  have hc1 := ((hg {negP} {.atom p} (Set.finite_singleton _) (Set.finite_singleton _)).mp h1)
    (fun _ ↦ false)
  have hc2 := ((hg ∅ {negP} Set.finite_empty (Set.finite_singleton _)).mp h2)
    (fun _ ↦ false)
  obtain ⟨ψ2, hψ2, hv2⟩ := hc2 (fun _ hm ↦ False.elim hm)
  rcases Set.mem_singleton_iff.mp hψ2 with rfl
  simp only [negP, evalGenBool_op, evalGenBool_atom] at hv2
  obtain ⟨ψ1, hψ1, hv1⟩ := hc1 fun φ hφ ↦ by
    rcases Set.mem_singleton_iff.mp hφ with rfl
    simpa [negP] using hv2
  rcases Set.mem_singleton_iff.mp hψ1 with rfl
  simp at hv1

end Erratum2DisproofA

end PropositionalGenFormula

end Papers.arxiv_2312_16035
