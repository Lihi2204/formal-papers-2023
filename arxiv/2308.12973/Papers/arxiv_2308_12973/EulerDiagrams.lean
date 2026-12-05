module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonielly Garcia Rodrigues, Eduardo Mario
   Dias, "Proofs of valid categorical syllogisms in one diagrammatic and two symbolic axiomatic
   systems", arXiv:2308.12973 (v1), https://arxiv.org/abs/2308.12973v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.TermLogic.BooleanRelations

/-!
# Euler Diagrams, Boundary Hexagon, and Categorical Syllogisms

This module formalizes Sections 2, 3, and 5 (together with the equational complement identity from
Section 6.1) of Rodrigues and Dias, *"Proofs of valid categorical syllogisms in one diagrammatic
and two symbolic axiomatic systems"* (`arXiv:2308.12973v1`), under standard Lean axioms.

## Main declarations

- **Single-term relations, class boundaries, boundary hexagon, and monotonicity**:
  - `catI_self_iff`, `catE_self_iff`, `catI_compl_self_iff`, `catE_compl_self_iff`,
    `catI_compl_self_iff_ne_top`, `catE_compl_self_iff_eq_top`, `catA_and_catE_iff_eq_bot`.
  - `classBoundary`, `classBoundary_def`, `classBoundary_eq_bot`, `bot_eq_sup_inf_compl`,
    `bot_eq_finset_sup_inf_compl`, `sup_inf_compl_eq_self`, `compl_sup_inf_compl_eq_self`.
  - `boundaryHexagon_subaltern`, `boundaryHexagon_contraries`, `boundaryHexagon_subcontraries`,
    `boundaryHexagon_contradictories`, `boundaryHexagon`, `set_boundaryHexagon`.
  - `inf_eq_bot_of_right_eq_bot`, `right_ne_bot_of_inf_ne_bot`, `catE_of_catE_self_right`,
    `catI_self_of_catI`.
- **Three-term Euler diagrams, unification, entailment, and soundness**:
  - `EulerZone`, `EulerZone.eval`, `EulerZone.eval_eq_minterm`, `EulerZone.eval_eq_inter`,
    `EulerZone.mem_eval`, `EulerZone.pairwise_disjoint`, `EulerZone.iUnion_eq_univ`.
  - `EulerDiagram`, `EulerDiagram.Satisfies`, `EulerDiagram.unify`, `EulerDiagram.unify_def`,
    `EulerDiagram.unify_shaded`, `EulerDiagram.unify_marks`, `EulerDiagram.Entails`,
    `EulerDiagram.entails_def`, `EulerDiagram.satisfies_unify`, `EulerDiagram.sound_of_entails`,
    `EulerDiagram.entails_refl`, `EulerDiagram.entails_trans`,
    `EulerDiagram.entails_unify_right_iff`.
- **Categorical proposition diagrams and the 24 classic categorical syllogisms**:
  - `TermSlot`, `TermSlot.proj`, `TermSlot.eval`, `eulerA`, `eulerE`, `eulerI`, `eulerO`,
    `eulerStar`, `satisfies_eulerA`, `satisfies_eulerE`, `satisfies_eulerI`, `satisfies_eulerO`,
    `satisfies_eulerStar`, `satisfies_eulerStar_nonempty`, `satisfies_eulerStar_ne_empty`.
  - `euler_barbara_1`–`euler_calemos_4`, `set_barbara_1`–`set_calemos_4`, and
    `not_barbari_without_existential_import`.
- **Replacement rules, inference rules, and complement absorption**:
  - `subst_similars`, `subst_equiv`, `interchange_identicals`, `interchange_identicals_eq`,
    `inf_eq_bot_iff_eq_inf_compl`, `catE_iff_eq_inf_compl`.

## Source correspondence

- `arXiv:2308.12973v1`, Section 2.1 (Figure 1): `catI_self_iff`, `catE_self_iff`,
  `catI_compl_self_iff`, `catE_compl_self_iff`.
- `arXiv:2308.12973v1`, Section 2.2 (Figures 2–5): `catA_and_catE_iff_eq_bot`, `classBoundary`,
  `bot_eq_sup_inf_compl`, `boundaryHexagon_subaltern`, `boundaryHexagon_contraries`,
  `boundaryHexagon_subcontraries`, `boundaryHexagon_contradictories`, `boundaryHexagon`,
  `inf_eq_bot_of_right_eq_bot`, `right_ne_bot_of_inf_ne_bot`.
- `arXiv:2308.12973v1`, Section 3 (Figure 6, parts 1–3): `EulerZone`, `EulerZone.eval`,
  `EulerDiagram`, `EulerDiagram.Satisfies`, `EulerDiagram.unify`, `EulerDiagram.Entails`,
  `EulerDiagram.satisfies_unify`, `EulerDiagram.sound_of_entails`, `eulerA`, `eulerE`, `eulerI`,
  `eulerO`, `eulerStar`, `euler_barbara_1`–`euler_calemos_4`, and `set_barbara_1`–`set_calemos_4`.
- `arXiv:2308.12973v1`, Section 5 and Section 6.1: `subst_similars`, `subst_equiv`,
  `interchange_identicals`, `interchange_identicals_eq`, `inf_eq_bot_iff_eq_inf_compl`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_12973

open PaperLib

/-! ### Single-Term Relations, Boundaries, Logical Hexagon, and Monotonicity -/

section SingleTermAndBoundary

variable {B : Type*} [BooleanAlgebra B]

/-- Single-term particular affirmative relation: `TermLogic.CatI b b ↔ b ≠ ⊥`. -/
theorem catI_self_iff (b : B) : TermLogic.CatI b b ↔ b ≠ ⊥ := by
  rw [TermLogic.catI_def, inf_idem]

/-- Single-term universal negative relation: `TermLogic.CatE b b ↔ b = ⊥`. -/
theorem catE_self_iff (b : B) : TermLogic.CatE b b ↔ b = ⊥ := by
  rw [TermLogic.catE_def, inf_idem]

/-- Single-term particular affirmative relation on complements:
`TermLogic.CatI bᶜ bᶜ ↔ bᶜ ≠ ⊥`. -/
theorem catI_compl_self_iff (b : B) : TermLogic.CatI bᶜ bᶜ ↔ bᶜ ≠ ⊥ :=
  catI_self_iff bᶜ

/-- Single-term universal negative relation on complements:
`TermLogic.CatE bᶜ bᶜ ↔ bᶜ = ⊥`. -/
theorem catE_compl_self_iff (b : B) : TermLogic.CatE bᶜ bᶜ ↔ bᶜ = ⊥ :=
  catE_self_iff bᶜ

/-- Single-term particular affirmative relation on complements expressed via `⊤`:
`TermLogic.CatI bᶜ bᶜ ↔ b ≠ ⊤`. -/
theorem catI_compl_self_iff_ne_top (b : B) : TermLogic.CatI bᶜ bᶜ ↔ b ≠ ⊤ := by
  rw [catI_compl_self_iff, ne_eq, compl_eq_bot]

/-- Single-term universal negative relation on complements expressed via `⊤`:
`TermLogic.CatE bᶜ bᶜ ↔ b = ⊤`. -/
theorem catE_compl_self_iff_eq_top (b : B) : TermLogic.CatE bᶜ bᶜ ↔ b = ⊤ := by
  rw [catE_compl_self_iff, compl_eq_bot]

/-- A class `b` is simultaneously included in and excluded from a class `c` if and only if
`b = ⊥`. -/
theorem catA_and_catE_iff_eq_bot (b c : B) :
    TermLogic.CatA b c ∧ TermLogic.CatE b c ↔ b = ⊥ := by
  rw [TermLogic.catA_def, TermLogic.catE_def]
  constructor
  · rintro ⟨hA, hE⟩
    calc
      b = b ⊓ (c ⊔ cᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = (b ⊓ c) ⊔ (b ⊓ cᶜ) := inf_sup_left b c cᶜ
      _ = ⊥ := by rw [hE, hA, sup_idem]
  · intro hb
    subst hb
    simp

/-- The algebraic boundary `b ⊓ bᶜ` of a class `b` in a Boolean algebra. -/
def classBoundary (b : B) : B :=
  b ⊓ bᶜ

/-- Definitional expansion of `classBoundary`. -/
lemma classBoundary_def (b : B) : classBoundary b = b ⊓ bᶜ := rfl

/-- The boundary `classBoundary b = b ⊓ bᶜ` of any class equals `⊥`. -/
@[simp, grind =]
theorem classBoundary_eq_bot (b : B) : classBoundary b = ⊥ :=
  inf_compl_eq_bot

/-- Discontiguous boundary union: `⊥` equals the join `(b ⊓ bᶜ) ⊔ (c ⊓ cᶜ)` of the boundaries of
any two classes `b` and `c`. -/
theorem bot_eq_sup_inf_compl (b c : B) : (⊥ : B) = (b ⊓ bᶜ) ⊔ (c ⊓ cᶜ) := by
  rw [inf_compl_eq_bot, inf_compl_eq_bot, sup_idem]

/-- Discontiguous boundary union over any finite family of classes `s : Finset B`:
`(⊥ : B) = s.sup fun x ↦ x ⊓ xᶜ`. -/
theorem bot_eq_finset_sup_inf_compl (s : Finset B) : (⊥ : B) = s.sup fun x ↦ x ⊓ xᶜ := by
  simp

/-- Adjoining the boundary `b ⊓ bᶜ` to `b` leaves `b` unchanged: `b ⊔ (b ⊓ bᶜ) = b`. -/
theorem sup_inf_compl_eq_self (b : B) : b ⊔ (b ⊓ bᶜ) = b := by
  rw [inf_compl_eq_bot, sup_bot_eq]

/-- Adjoining the boundary `b ⊓ bᶜ` to `bᶜ` leaves `bᶜ` unchanged: `bᶜ ⊔ (b ⊓ bᶜ) = bᶜ`. -/
theorem compl_sup_inf_compl_eq_self (b : B) : bᶜ ⊔ (b ⊓ bᶜ) = bᶜ := by
  rw [inf_compl_eq_bot, sup_bot_eq]

/-- Subalternation inclusions of the boundary hexagon of opposition for a class `b`:
`⊥ ≤ b ⊔ ⊥`, `⊥ ≤ bᶜ ⊔ ⊥`, `b ≤ b ⊔ ⊥`, `bᶜ ≤ bᶜ ⊔ ⊥`, `b ≤ ⊤`, and `bᶜ ≤ ⊤`. -/
theorem boundaryHexagon_subaltern (b : B) :
    (⊥ ≤ b ⊔ ⊥) ∧ (⊥ ≤ bᶜ ⊔ ⊥) ∧ (b ≤ b ⊔ ⊥) ∧ (bᶜ ≤ bᶜ ⊔ ⊥) ∧ (b ≤ ⊤) ∧ (bᶜ ≤ ⊤) :=
  ⟨bot_le, bot_le, le_sup_left, le_sup_left, le_top, le_top⟩

/-- Contrary pairs of the boundary hexagon of opposition for a class `b`:
`b` and `bᶜ`, `b` and `⊥`, and `bᶜ` and `⊥` are pairwise disjoint. -/
theorem boundaryHexagon_contraries (b : B) :
    Disjoint b bᶜ ∧ Disjoint b (⊥ : B) ∧ Disjoint bᶜ (⊥ : B) :=
  ⟨disjoint_compl_right, disjoint_bot_right, disjoint_bot_right⟩

/-- Subcontrary pairs of the boundary hexagon of opposition for a class `b`:
`b ⊔ ⊥` and `bᶜ ⊔ ⊥`, `b ⊔ ⊥` and `⊤`, and `bᶜ ⊔ ⊥` and `⊤` are pairwise exhaustive. -/
theorem boundaryHexagon_subcontraries (b : B) :
    BooleanAlgebra.Exhaustive (b ⊔ ⊥) (bᶜ ⊔ ⊥) ∧
      BooleanAlgebra.Exhaustive (b ⊔ ⊥) ⊤ ∧
      BooleanAlgebra.Exhaustive (bᶜ ⊔ ⊥) ⊤ := by
  simp [BooleanAlgebra.exhaustive_iff]

/-- Contradictory pairs of the boundary hexagon of opposition for a class `b`:
`⊤` is complementary to `⊥`, `b` is complementary to `bᶜ ⊔ ⊥`, and `bᶜ` is complementary to
`b ⊔ ⊥`. -/
theorem boundaryHexagon_contradictories (b : B) :
    IsCompl (⊤ : B) ⊥ ∧ IsCompl b (bᶜ ⊔ ⊥) ∧ IsCompl bᶜ (b ⊔ ⊥) := by
  refine ⟨isCompl_top_bot, ?_, ?_⟩
  · simpa using isCompl_compl (x := b)
  · simpa using isCompl_compl.symm (x := b)

/-- Complete boundary hexagon of opposition relating `b`, `bᶜ`, `b ⊔ ⊥`, `bᶜ ⊔ ⊥`, `⊤`, and `⊥`
via subalternations, contraries, subcontraries, and contradictories. -/
theorem boundaryHexagon (b : B) :
    ((⊥ ≤ b ⊔ ⊥) ∧ (⊥ ≤ bᶜ ⊔ ⊥) ∧ (b ≤ b ⊔ ⊥) ∧ (bᶜ ≤ bᶜ ⊔ ⊥) ∧ (b ≤ ⊤) ∧ (bᶜ ≤ ⊤)) ∧
      (Disjoint b bᶜ ∧ Disjoint b (⊥ : B) ∧ Disjoint bᶜ (⊥ : B)) ∧
      (BooleanAlgebra.Exhaustive (b ⊔ ⊥) (bᶜ ⊔ ⊥) ∧
        BooleanAlgebra.Exhaustive (b ⊔ ⊥) ⊤ ∧
        BooleanAlgebra.Exhaustive (bᶜ ⊔ ⊥) ⊤) ∧
      (IsCompl (⊤ : B) ⊥ ∧ IsCompl b (bᶜ ⊔ ⊥) ∧ IsCompl bᶜ (b ⊔ ⊥)) :=
  ⟨boundaryHexagon_subaltern b, boundaryHexagon_contraries b,
    boundaryHexagon_subcontraries b, boundaryHexagon_contradictories b⟩

/-- Pointwise set-membership realization of the boundary hexagon of opposition on `Set I`: for
any subset `b : Set I` and element `x : I`, the membership predicates of `⊤`, `b`, `bᶜ`,
`b ∪ ∅`, `bᶜ ∪ ∅`, and `∅` satisfy the classical subaltern, contrary, subcontrary, and
contradictory laws. -/
theorem set_boundaryHexagon {I : Type*} (b : Set I) (x : I) :
    ((x ∈ (∅ : Set I) → x ∈ b ∪ ∅) ∧ (x ∈ (∅ : Set I) → x ∈ bᶜ ∪ ∅) ∧
        (x ∈ b → x ∈ b ∪ ∅) ∧ (x ∈ bᶜ → x ∈ bᶜ ∪ ∅) ∧
        (x ∈ b → x ∈ (Set.univ : Set I)) ∧ (x ∈ bᶜ → x ∈ (Set.univ : Set I))) ∧
      (¬ (x ∈ b ∧ x ∈ bᶜ) ∧ ¬ (x ∈ b ∧ x ∈ (∅ : Set I)) ∧
        ¬ (x ∈ bᶜ ∧ x ∈ (∅ : Set I))) ∧
      ((x ∈ b ∪ ∅ ∨ x ∈ bᶜ ∪ ∅) ∧ (x ∈ b ∪ ∅ ∨ x ∈ (Set.univ : Set I)) ∧
        (x ∈ bᶜ ∪ ∅ ∨ x ∈ (Set.univ : Set I))) ∧
      ((x ∈ (Set.univ : Set I) ↔ x ∉ (∅ : Set I)) ∧
        (x ∈ b ↔ x ∉ bᶜ ∪ ∅) ∧ (x ∈ bᶜ ↔ x ∉ b ∪ ∅)) := by
  simp only [Set.mem_empty_iff_false, Set.union_empty, Set.mem_compl_iff, Set.mem_univ]
  tauto

/-- Monotonicity of emptiness: if `c = ⊥`, then `b ⊓ c = ⊥`. -/
theorem inf_eq_bot_of_right_eq_bot {b c : B} (hc : c = ⊥) : b ⊓ c = ⊥ := by
  rw [hc, inf_bot_eq]

/-- Monotonicity of inhabitation: if `b ⊓ c ≠ ⊥`, then `c ≠ ⊥`. -/
theorem right_ne_bot_of_inf_ne_bot {b c : B} (h : b ⊓ c ≠ ⊥) : c ≠ ⊥ :=
  fun hc ↦ h (inf_eq_bot_of_right_eq_bot hc)

/-- Categorical monotonicity of emptiness: if `TermLogic.CatE c c`, then `TermLogic.CatE b c`. -/
theorem catE_of_catE_self_right {b c : B} (hc : TermLogic.CatE c c) : TermLogic.CatE b c := by
  rw [TermLogic.catE_def]
  exact inf_eq_bot_of_right_eq_bot ((catE_self_iff c).mp hc)

/-- Categorical monotonicity of inhabitation: if `TermLogic.CatI b c`, then
`TermLogic.CatI c c`. -/
theorem catI_self_of_catI {b c : B} (h : TermLogic.CatI b c) : TermLogic.CatI c c :=
  (catI_self_iff c).mpr (right_ne_bot_of_inf_ne_bot h)

end SingleTermAndBoundary

/-! ### Three-Term Euler Zones, Euler Diagrams, Unification, and Entailment -/

/-- One of the eight elementary minterm regions `(inS, inM, inP)` of a three-term Euler or Venn
configuration with subject `s`, middle term `m`, and predicate `p`. -/
abbrev EulerZone := Bool × Bool × Bool

/-- Set-theoretic evaluation of a three-term zone `z = (inS, inM, inP)` on subsets
`s, m, p : Set I` as the corresponding elementary minterm `BooleanAlgebra.minterm ![s, m, p]`. -/
def EulerZone.eval {I : Type*} (s m p : Set I) (z : EulerZone) : Set I :=
  BooleanAlgebra.minterm ![s, m, p] ![z.1, z.2.1, z.2.2]

/-- Definitional bridge from `EulerZone.eval` to `BooleanAlgebra.minterm ![s, m, p]`. -/
theorem EulerZone.eval_eq_minterm {I : Type*} (s m p : Set I) (z : EulerZone) :
    EulerZone.eval s m p z = BooleanAlgebra.minterm ![s, m, p] ![z.1, z.2.1, z.2.2] :=
  rfl

/-- Explicit intersection form of `EulerZone.eval`:
`EulerZone.eval s m p z = (if z.1 then s else sᶜ) ∩ (if z.2.1 then m else mᶜ) ∩
(if z.2.2 then p else pᶜ)`. -/
theorem EulerZone.eval_eq_inter {I : Type*} (s m p : Set I) (z : EulerZone) :
    EulerZone.eval s m p z =
      (if z.1 then s else sᶜ) ∩ (if z.2.1 then m else mᶜ) ∩ (if z.2.2 then p else pᶜ) := by
  rw [EulerZone.eval_eq_minterm, BooleanAlgebra.minterm_def, Fin.univ_succ]
  cases h1 : z.1 <;> cases h2 : z.2.1 <;> cases h3 : z.2.2 <;>
    simp [Fin.univ_succ, Set.inter_assoc]

/-- Pointwise membership characterization for `EulerZone.eval`:
`x ∈ EulerZone.eval s m p z ↔ (x ∈ s ↔ z.1 = true) ∧ (x ∈ m ↔ z.2.1 = true) ∧
(x ∈ p ↔ z.2.2 = true)`. -/
@[simp]
theorem EulerZone.mem_eval {I : Type*} {s m p : Set I} {z : EulerZone} {x : I} :
    x ∈ EulerZone.eval s m p z ↔
      (x ∈ s ↔ z.1 = true) ∧ (x ∈ m ↔ z.2.1 = true) ∧ (x ∈ p ↔ z.2.2 = true) := by
  rw [EulerZone.eval_eq_inter]
  cases h1 : z.1 <;> cases h2 : z.2.1 <;> cases h3 : z.2.2 <;> simp [and_assoc]

/-- Distinct three-term zones evaluate to disjoint subsets of `I`. -/
theorem EulerZone.pairwise_disjoint {I : Type*} (s m p : Set I) :
    Pairwise (Function.onFun Disjoint (EulerZone.eval s m p)) := by
  intro z₁ z₂ hne
  refine BooleanAlgebra.disjoint_minterm_of_ne ![s, m, p] fun hfun ↦ hne ?_
  have h1 : z₁.1 = z₂.1 := congrFun hfun 0
  have h2 : z₁.2.1 = z₂.2.1 := congrFun hfun 1
  have h3 : z₁.2.2 = z₂.2.2 := congrFun hfun 2
  ext <;> simp [h1, h2, h3]

/-- The union of `EulerZone.eval s m p z` over all eight zones `z : EulerZone` is `Set.univ`. -/
theorem EulerZone.iUnion_eq_univ {I : Type*} (s m p : Set I) :
    (⋃ z : EulerZone, EulerZone.eval s m p z) = Set.univ := by
  classical
  ext x
  simp only [Set.mem_iUnion, EulerZone.mem_eval, Set.mem_univ, iff_true]
  exact ⟨(decide (x ∈ s), decide (x ∈ m), decide (x ∈ p)),
    ⟨decide_eq_true_iff.symm, decide_eq_true_iff.symm, decide_eq_true_iff.symm⟩⟩

/-- An Euler/Venn diagram over three terms, specified by a set `shadedSet` of empty zones and a
list `marks` of zone-region predicates each marking an inhabited region. -/
@[ext]
structure EulerDiagram where
  /-- Zones marked empty (shaded). -/
  shadedSet : Set EulerZone
  /-- Regions marked inhabited (`×`), each requiring at least one matching zone to be
  nonempty. -/
  marks : List (EulerZone → Prop)

/-- Shading predicate `D.shaded z` of an `EulerDiagram`, defined as `z ∈ D.shadedSet`. -/
abbrev EulerDiagram.shaded (D : EulerDiagram) (z : EulerZone) : Prop :=
  z ∈ D.shadedSet

/-- Reduction of `EulerDiagram.shaded` on a diagram constructor `EulerDiagram.mk`. -/
@[simp]
theorem EulerDiagram.shaded_mk (s : Set EulerZone) (m : List (EulerZone → Prop)) (z : EulerZone) :
    (EulerDiagram.mk s m).shaded z ↔ z ∈ s :=
  Iff.rfl

/-- Set-theoretic satisfaction of an `EulerDiagram` `D` by subsets `s, m, p : Set I`: every
shaded zone is empty, and every inhabitation mark is witnessed by a nonempty zone. -/
@[simp]
def EulerDiagram.Satisfies {I : Type*} (s m p : Set I) (D : EulerDiagram) : Prop :=
  (∀ z : EulerZone, D.shaded z → EulerZone.eval s m p z = ∅) ∧
    (∀ M ∈ D.marks, ∃ z : EulerZone, M z ∧ (EulerZone.eval s m p z).Nonempty)

/-- Unification (conjunctive superposition) of two Euler diagrams `D₁` and `D₂`, combining
shaded zones by disjunction and concatenating inhabitation marks. -/
def EulerDiagram.unify (D₁ D₂ : EulerDiagram) : EulerDiagram where
  shadedSet := {z | D₁.shaded z ∨ D₂.shaded z}
  marks := D₁.marks ++ D₂.marks

/-- Definitional expansion of `EulerDiagram.unify`. -/
lemma EulerDiagram.unify_def (D₁ D₂ : EulerDiagram) :
    D₁.unify D₂ = ⟨{z | D₁.shaded z ∨ D₂.shaded z}, D₁.marks ++ D₂.marks⟩ := rfl

/-- Shaded zones of a unified diagram `D₁.unify D₂`. -/
@[simp]
theorem EulerDiagram.unify_shaded (D₁ D₂ : EulerDiagram) (z : EulerZone) :
    (D₁.unify D₂).shaded z ↔ D₁.shaded z ∨ D₂.shaded z :=
  Iff.rfl

/-- Inhabitation marks of a unified diagram `D₁.unify D₂`. -/
@[simp]
theorem EulerDiagram.unify_marks (D₁ D₂ : EulerDiagram) :
    (D₁.unify D₂).marks = D₁.marks ++ D₂.marks :=
  rfl

/-- Diagrammatic entailment `D₁.Entails D₂`: every zone shaded in `D₂` is already shaded in `D₁`,
and every inhabitation mark `M₂` of `D₂` is implied on unshaded zones by some inhabitation mark
`M₁` of `D₁`. -/
def EulerDiagram.Entails (D₁ D₂ : EulerDiagram) : Prop :=
  (∀ z : EulerZone, D₂.shaded z → D₁.shaded z) ∧
    (∀ M₂ ∈ D₂.marks, ∃ M₁ ∈ D₁.marks, ∀ z : EulerZone, M₁ z → ¬ D₁.shaded z → M₂ z)

/-- Definitional expansion of `EulerDiagram.Entails`. -/
lemma EulerDiagram.entails_def (D₁ D₂ : EulerDiagram) :
    D₁.Entails D₂ =
      ((∀ z : EulerZone, D₂.shaded z → D₁.shaded z) ∧
        (∀ M₂ ∈ D₂.marks, ∃ M₁ ∈ D₁.marks, ∀ z : EulerZone, M₁ z → ¬ D₁.shaded z → M₂ z)) :=
  rfl

/-- Satisfaction of a unified diagram `D₁.unify D₂` is equivalent to simultaneous satisfaction of
`D₁` and `D₂`. -/
theorem EulerDiagram.satisfies_unify {I : Type*} (s m p : Set I) (D₁ D₂ : EulerDiagram) :
    (D₁.unify D₂).Satisfies s m p ↔ D₁.Satisfies s m p ∧ D₂.Satisfies s m p := by
  simp only [EulerDiagram.Satisfies, EulerDiagram.unify_shaded, EulerDiagram.unify_marks,
    List.mem_append]
  constructor
  · rintro ⟨hshade, hmark⟩
    exact ⟨⟨fun z hz ↦ hshade z (Or.inl hz), fun M hM ↦ hmark M (Or.inl hM)⟩,
      ⟨fun z hz ↦ hshade z (Or.inr hz), fun M hM ↦ hmark M (Or.inr hM)⟩⟩
  · rintro ⟨⟨hs₁, hm₁⟩, ⟨hs₂, hm₂⟩⟩
    refine ⟨fun z hz ↦ hz.elim (hs₁ z) (hs₂ z), fun M hM ↦ hM.elim (hm₁ M) (hm₂ M)⟩

/-- Soundness of diagrammatic entailment: if `D₁.Entails D₂` and `D₁.Satisfies s m p`, then
`D₂.Satisfies s m p`. -/
theorem EulerDiagram.sound_of_entails {D₁ D₂ : EulerDiagram} (h : D₁.Entails D₂)
    {I : Type*} (s m p : Set I) (hsat : D₁.Satisfies s m p) :
    D₂.Satisfies s m p := by
  rcases h with ⟨hshade, hmark⟩
  rcases hsat with ⟨hs₁, hm₁⟩
  refine ⟨fun z hz ↦ hs₁ z (hshade z hz), fun M₂ hM₂ ↦ ?_⟩
  obtain ⟨M₁, hM₁, himp⟩ := hmark M₂ hM₂
  obtain ⟨z, hzM₁, hne⟩ := hm₁ M₁ hM₁
  have hunshaded : ¬ D₁.shaded z := fun hsz ↦ by
    rw [hs₁ z hsz] at hne
    exact Set.not_nonempty_empty hne
  exact ⟨z, himp z hzM₁ hunshaded, hne⟩

/-- Reflexivity of diagrammatic entailment `EulerDiagram.Entails`. -/
theorem EulerDiagram.entails_refl (D : EulerDiagram) : D.Entails D :=
  ⟨fun _ hz ↦ hz, fun M hM ↦ ⟨M, hM, fun _ hMz _ ↦ hMz⟩⟩

/-- Transitivity of diagrammatic entailment `EulerDiagram.Entails`. -/
theorem EulerDiagram.entails_trans {D₁ D₂ D₃ : EulerDiagram}
    (h₁₂ : D₁.Entails D₂) (h₂₃ : D₂.Entails D₃) : D₁.Entails D₃ := by
  refine ⟨fun z hz ↦ h₁₂.1 z (h₂₃.1 z hz), fun M₃ hM₃ ↦ ?_⟩
  obtain ⟨M₂, hM₂, himp₂₃⟩ := h₂₃.2 M₃ hM₃
  obtain ⟨M₁, hM₁, himp₁₂⟩ := h₁₂.2 M₂ hM₂
  exact ⟨M₁, hM₁, fun z hzM₁ hn₁ ↦
    himp₂₃ z (himp₁₂ z hzM₁ hn₁) (fun hn₂ ↦ hn₁ (h₁₂.1 z hn₂))⟩

/-- Entailing a unified diagram `C₁.unify C₂` is equivalent to entailing both `C₁` and `C₂`. -/
theorem EulerDiagram.entails_unify_right_iff (D C₁ C₂ : EulerDiagram) :
    D.Entails (C₁.unify C₂) ↔ D.Entails C₁ ∧ D.Entails C₂ := by
  simp only [EulerDiagram.Entails, EulerDiagram.unify_shaded, EulerDiagram.unify_marks,
    List.mem_append]
  constructor
  · rintro ⟨hs, hm⟩
    exact ⟨⟨fun z hz ↦ hs z (Or.inl hz), fun M hM ↦ hm M (Or.inl hM)⟩,
      ⟨fun z hz ↦ hs z (Or.inr hz), fun M hM ↦ hm M (Or.inr hM)⟩⟩
  · rintro ⟨⟨hs₁, hm₁⟩, ⟨hs₂, hm₂⟩⟩
    exact ⟨fun z hz ↦ hz.elim (hs₁ z) (hs₂ z), fun M hM ↦ hM.elim (hm₁ M) (hm₂ M)⟩

/-! ### Categorical Proposition Diagrams (`eulerA`, `eulerE`, `eulerI`, `eulerO`, `eulerStar`) -/

/-- Selector for one of the three terms (`subject`, `middle`, `predicate`) in a three-term Euler
diagram. -/
inductive TermSlot : Type
  | subject
  | middle
  | predicate
  deriving DecidableEq, Repr

/-- Boolean membership coordinate of a `TermSlot` in an `EulerZone`. -/
def TermSlot.proj : TermSlot → EulerZone → Bool
  | .subject, z => z.1
  | .middle, z => z.2.1
  | .predicate, z => z.2.2

/-- Set-theoretic evaluation of a `TermSlot` on `s, m, p : Set I`. -/
def TermSlot.eval {I : Type*} (s m p : Set I) : TermSlot → Set I
  | .subject => s
  | .middle => m
  | .predicate => p

private lemma mem_termSlot_eval_iff {I : Type*} {s m p : Set I} {z : EulerZone} {x : I}
    (hz : x ∈ EulerZone.eval s m p z) (t : TermSlot) :
    x ∈ t.eval s m p ↔ t.proj z = true := by
  rw [EulerZone.mem_eval] at hz
  cases t
  · exact hz.1
  · exact hz.2.1
  · exact hz.2.2

private lemma exists_zone_of_mem {I : Type*} (s m p : Set I) (x : I) :
    ∃ z : EulerZone, x ∈ EulerZone.eval s m p z := by
  classical
  exact ⟨(decide (x ∈ s), decide (x ∈ m), decide (x ∈ p)),
    EulerZone.mem_eval.mpr
      ⟨decide_eq_true_iff.symm, decide_eq_true_iff.symm, decide_eq_true_iff.symm⟩⟩

/-- Euler diagram for the universal affirmative proposition `Every b is c` (`A(b, c)`), shading
the region where `b` holds and `c` fails. -/
def eulerA (b c : TermSlot) : EulerDiagram where
  shadedSet := {z | b.proj z = true ∧ c.proj z = false}
  marks := []

/-- Euler diagram for the universal negative proposition `No b is c` (`E(b, c)`), shading the
overlap region where both `b` and `c` hold. -/
def eulerE (b c : TermSlot) : EulerDiagram where
  shadedSet := {z | b.proj z = true ∧ c.proj z = true}
  marks := []

/-- Euler diagram for the particular affirmative proposition `At least one b is c` (`I(b, c)`),
marking the overlap region where both `b` and `c` hold as inhabited. -/
def eulerI (b c : TermSlot) : EulerDiagram where
  shadedSet := ∅
  marks := [fun z ↦ b.proj z = true ∧ c.proj z = true]

/-- Euler diagram for the particular negative proposition `At least one b is not c` (`O(b, c)`),
marking the difference region where `b` holds and `c` fails as inhabited. -/
def eulerO (b c : TermSlot) : EulerDiagram where
  shadedSet := ∅
  marks := [fun z ↦ b.proj z = true ∧ c.proj z = false]

/-- Euler diagram for existential import `At least one b exists`, marking the region `b` as
inhabited. -/
def eulerStar (b : TermSlot) : EulerDiagram where
  shadedSet := ∅
  marks := [fun z ↦ b.proj z = true]

private lemma satisfies_shaded_pair_iff {I : Type*} (s m p : Set I) (b c : TermSlot)
    (target : Bool) :
    (∀ z : EulerZone, (b.proj z = true ∧ c.proj z = target) → EulerZone.eval s m p z = ∅) ↔
      (b.eval s m p ∩ (if target then c.eval s m p else (c.eval s m p)ᶜ)) = ∅ := by
  constructor
  · intro h
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxb hxc
    obtain ⟨z, hz⟩ := exists_zone_of_mem s m p x
    have hb : b.proj z = true := (mem_termSlot_eval_iff hz b).mp hxb
    have hc : c.proj z = target := by
      cases target <;> simp_all [mem_termSlot_eval_iff hz c]
    have hemp : EulerZone.eval s m p z = ∅ := h z ⟨hb, hc⟩
    rw [hemp] at hz
    exact hz
  · rintro hemp z ⟨hb, hc⟩
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    have hxb : x ∈ b.eval s m p := (mem_termSlot_eval_iff hz b).mpr hb
    have hxc : x ∈ if target then c.eval s m p else (c.eval s m p)ᶜ := by
      cases target <;> simp [mem_termSlot_eval_iff hz c, hc]
    have hx : x ∈ b.eval s m p ∩ (if target then c.eval s m p else (c.eval s m p)ᶜ) :=
      ⟨hxb, hxc⟩
    rw [hemp] at hx
    exact hx

private lemma satisfies_mark_pair_iff {I : Type*} (s m p : Set I) (b c : TermSlot)
    (target : Bool) :
    (∃ z : EulerZone, (b.proj z = true ∧ c.proj z = target) ∧ (EulerZone.eval s m p z).Nonempty) ↔
      (b.eval s m p ∩ (if target then c.eval s m p else (c.eval s m p)ᶜ)).Nonempty := by
  constructor
  · rintro ⟨z, ⟨hb, hc⟩, x, hz⟩
    refine ⟨x, (mem_termSlot_eval_iff hz b).mpr hb, ?_⟩
    cases target <;> simp [mem_termSlot_eval_iff hz c, hc]
  · rintro ⟨x, hxb, hxc⟩
    obtain ⟨z, hz⟩ := exists_zone_of_mem s m p x
    refine ⟨z, ⟨(mem_termSlot_eval_iff hz b).mp hxb, ?_⟩, x, hz⟩
    cases target
    · exact Bool.eq_false_iff.mpr ((mem_termSlot_eval_iff hz c).not.mp (by simpa using hxc))
    · exact (mem_termSlot_eval_iff hz c).mp (by simpa using hxc)

/-- Semantic equivalence for `eulerA`: `(eulerA b c).Satisfies s m p ↔
TermLogic.CatA (b.eval s m p) (c.eval s m p)`. -/
theorem satisfies_eulerA {I : Type*} (s m p : Set I) (b c : TermSlot) :
    (eulerA b c).Satisfies s m p ↔ TermLogic.CatA (b.eval s m p) (c.eval s m p) := by
  rw [TermLogic.catA_def]
  simp only [EulerDiagram.Satisfies, eulerA, List.not_mem_nil, false_implies, implies_true,
    and_true]
  simpa using satisfies_shaded_pair_iff s m p b c false

/-- Semantic equivalence for `eulerE`: `(eulerE b c).Satisfies s m p ↔
TermLogic.CatE (b.eval s m p) (c.eval s m p)`. -/
theorem satisfies_eulerE {I : Type*} (s m p : Set I) (b c : TermSlot) :
    (eulerE b c).Satisfies s m p ↔ TermLogic.CatE (b.eval s m p) (c.eval s m p) := by
  rw [TermLogic.catE_def]
  simp only [EulerDiagram.Satisfies, eulerE, List.not_mem_nil, false_implies, implies_true,
    and_true]
  simpa using satisfies_shaded_pair_iff s m p b c true

/-- Semantic equivalence for `eulerI`: `(eulerI b c).Satisfies s m p ↔
TermLogic.CatI (b.eval s m p) (c.eval s m p)`. -/
theorem satisfies_eulerI {I : Type*} (s m p : Set I) (b c : TermSlot) :
    (eulerI b c).Satisfies s m p ↔ TermLogic.CatI (b.eval s m p) (c.eval s m p) := by
  rw [Set.catI_iff]
  simp only [EulerDiagram.Satisfies, eulerI, EulerDiagram.shaded_mk, Set.mem_empty_iff_false,
    false_implies, implies_true, List.mem_singleton, forall_eq, true_and]
  simpa using satisfies_mark_pair_iff s m p b c true

/-- Semantic equivalence for `eulerO`: `(eulerO b c).Satisfies s m p ↔
TermLogic.CatO (b.eval s m p) (c.eval s m p)`. -/
theorem satisfies_eulerO {I : Type*} (s m p : Set I) (b c : TermSlot) :
    (eulerO b c).Satisfies s m p ↔ TermLogic.CatO (b.eval s m p) (c.eval s m p) := by
  rw [Set.catO_iff_diff_nonempty]
  simp only [EulerDiagram.Satisfies, eulerO, EulerDiagram.shaded_mk, Set.mem_empty_iff_false,
    false_implies, implies_true, List.mem_singleton, forall_eq, true_and]
  simpa [Set.sdiff_eq] using satisfies_mark_pair_iff s m p b c false

/-- Semantic equivalence for `eulerStar` in terms of `TermLogic.CatI`:
`(eulerStar b).Satisfies s m p ↔ TermLogic.CatI (b.eval s m p) (b.eval s m p)`. -/
theorem satisfies_eulerStar {I : Type*} (s m p : Set I) (b : TermSlot) :
    (eulerStar b).Satisfies s m p ↔ TermLogic.CatI (b.eval s m p) (b.eval s m p) := by
  rw [catI_self_iff, Set.bot_eq_empty, ← Set.nonempty_iff_ne_empty]
  simp only [EulerDiagram.Satisfies, eulerStar, EulerDiagram.shaded_mk, Set.mem_empty_iff_false,
    false_implies, implies_true, List.mem_singleton, forall_eq, true_and]
  simpa using satisfies_mark_pair_iff s m p b b true

/-- Semantic equivalence for `eulerStar` in terms of set nonemptiness:
`(eulerStar b).Satisfies s m p ↔ (b.eval s m p).Nonempty`. -/
theorem satisfies_eulerStar_nonempty {I : Type*} (s m p : Set I) (b : TermSlot) :
    (eulerStar b).Satisfies s m p ↔ (b.eval s m p).Nonempty := by
  rw [satisfies_eulerStar, catI_self_iff, Set.bot_eq_empty, ← Set.nonempty_iff_ne_empty]

/-- Semantic equivalence for `eulerStar` in terms of non-emptiness `≠ ∅`:
`(eulerStar b).Satisfies s m p ↔ b.eval s m p ≠ ∅`. -/
theorem satisfies_eulerStar_ne_empty {I : Type*} (s m p : Set I) (b : TermSlot) :
    (eulerStar b).Satisfies s m p ↔ b.eval s m p ≠ ∅ := by
  rw [satisfies_eulerStar, catI_self_iff, Set.bot_eq_empty]

/-! ### Diagrammatic and Set-Theoretic Proofs of All 24 Classic Categorical Syllogisms -/

private lemma forall_eulerZone_iff (P : EulerZone → Prop) :
    (∀ z : EulerZone, P z) ↔
      P (false, false, false) ∧ P (false, false, true) ∧
      P (false, true, false) ∧ P (false, true, true) ∧
      P (true, false, false) ∧ P (true, false, true) ∧
      P (true, true, false) ∧ P (true, true, true) := by
  constructor
  · intro h
    exact ⟨h _, h _, h _, h _, h _, h _, h _, h _⟩
  · rintro ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩ ⟨_ | _, _ | _, _ | _⟩ <;>
      assumption

private lemma entails_universal {D₁ D₂ : EulerDiagram} (hm : D₂.marks = [])
    (hs : ∀ z : EulerZone, D₂.shaded z → D₁.shaded z) : D₁.Entails D₂ :=
  ⟨hs, fun M hM ↦ by simp [hm] at hM⟩

private lemma entails_particular_p1 {P₁ P₂ D₂ : EulerDiagram}
    (hs : ∀ z : EulerZone, ¬ D₂.shaded z)
    {m₁ m₂ : EulerZone → Prop} (hm₁ : P₁.marks = [m₁]) (hm₂ : D₂.marks = [m₂])
    (himp : ∀ z : EulerZone, m₁ z → ¬ (P₁.unify P₂).shaded z → m₂ z) :
    (P₁.unify P₂).Entails D₂ := by
  refine ⟨fun z hz ↦ (hs z hz).elim, fun M hM ↦ ?_⟩
  rw [hm₂, List.mem_singleton] at hM
  subst hM
  exact ⟨m₁, List.mem_append_left _ (hm₁ ▸ List.mem_singleton.mpr rfl), himp⟩

private lemma entails_particular_p2 {P₁ P₂ D₂ : EulerDiagram}
    (hs : ∀ z : EulerZone, ¬ D₂.shaded z)
    {m₁ m₂ : EulerZone → Prop} (hm₁ : P₂.marks = [m₁]) (hm₂ : D₂.marks = [m₂])
    (himp : ∀ z : EulerZone, m₁ z → ¬ (P₁.unify P₂).shaded z → m₂ z) :
    (P₁.unify P₂).Entails D₂ := by
  refine ⟨fun z hz ↦ (hs z hz).elim, fun M hM ↦ ?_⟩
  rw [hm₂, List.mem_singleton] at hM
  subst hM
  exact ⟨m₁, List.mem_append_right _ (hm₁ ▸ List.mem_singleton.mpr rfl), himp⟩

private lemma entails_particular_p3 {P₁ P₂ P₃ D₂ : EulerDiagram}
    (hs : ∀ z : EulerZone, ¬ D₂.shaded z)
    {m₁ m₂ : EulerZone → Prop} (hm₁ : P₃.marks = [m₁]) (hm₂ : D₂.marks = [m₂])
    (himp : ∀ z : EulerZone, m₁ z → ¬ ((P₁.unify P₂).unify P₃).shaded z → m₂ z) :
    ((P₁.unify P₂).unify P₃).Entails D₂ := by
  refine ⟨fun z hz ↦ (hs z hz).elim, fun M hM ↦ ?_⟩
  rw [hm₂, List.mem_singleton] at hM
  subst hM
  exact ⟨m₁, List.mem_append_right _ (hm₁ ▸ List.mem_singleton.mpr rfl), himp⟩

private lemma set_syllogism₂ {I : Type*} {s m p : Set I}
    {P₁ P₂ C : EulerDiagram} {hp₁ hp₂ hc : Prop}
    (h1 : P₁.Satisfies s m p ↔ hp₁) (h2 : P₂.Satisfies s m p ↔ hp₂)
    (h3 : C.Satisfies s m p ↔ hc) (hent : (P₁.unify P₂).Entails C) :
    hp₁ → hp₂ → hc :=
  fun p1 p2 ↦ h3.mp (EulerDiagram.sound_of_entails hent s m p
    ((EulerDiagram.satisfies_unify s m p P₁ P₂).mpr ⟨h1.mpr p1, h2.mpr p2⟩))

private lemma set_syllogism₃ {I : Type*} {s m p : Set I}
    {P₁ P₂ P₃ C : EulerDiagram} {hp₁ hp₂ hp₃ hc : Prop}
    (h1 : P₁.Satisfies s m p ↔ hp₁) (h2 : P₂.Satisfies s m p ↔ hp₂)
    (h3 : P₃.Satisfies s m p ↔ hp₃) (h4 : C.Satisfies s m p ↔ hc)
    (hent : ((P₁.unify P₂).unify P₃).Entails C) :
    hp₁ → hp₂ → hp₃ → hc := by
  intro p1 p2 p3
  have hu12 : (P₁.unify P₂).Satisfies s m p :=
    (EulerDiagram.satisfies_unify s m p P₁ P₂).mpr ⟨h1.mpr p1, h2.mpr p2⟩
  have hu123 : ((P₁.unify P₂).unify P₃).Satisfies s m p :=
    (EulerDiagram.satisfies_unify s m p (P₁.unify P₂) P₃).mpr ⟨hu12, h3.mpr p3⟩
  exact h4.mp (EulerDiagram.sound_of_entails hent s m p hu123)

/-- Diagrammatic proof of Barbara-1 (`s A m`, `m A p` entails `s A p`). -/
theorem euler_barbara_1 :
    ((eulerA .subject .middle).unify (eulerA .middle .predicate)).Entails
      (eulerA .subject .predicate) := by
  refine entails_universal rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, TermSlot.proj]

/-- Set-theoretic Barbara-1: `TermLogic.CatA s m → TermLogic.CatA m p → TermLogic.CatA s p`. -/
theorem set_barbara_1 {I : Type*} (s m p : Set I) :
    TermLogic.CatA s m → TermLogic.CatA m p → TermLogic.CatA s p :=
  set_syllogism₂ (satisfies_eulerA s m p .subject .middle)
    (satisfies_eulerA s m p .middle .predicate)
    (satisfies_eulerA s m p .subject .predicate) euler_barbara_1

/-- Diagrammatic proof of Barbari-1 (`s A m`, `m A p`, `s *` entails `s A p` and `s I p`). -/
theorem euler_barbari_1 :
    (((eulerA .subject .middle).unify (eulerA .middle .predicate)).unify
      (eulerStar .subject)).Entails
      ((eulerA .subject .predicate).unify (eulerI .subject .predicate)) := by
  rw [EulerDiagram.entails_unify_right_iff]
  refine ⟨entails_universal rfl ?_,
    entails_particular_p3 (fun z ↦ by simp [eulerI]) rfl rfl ?_⟩ <;>
    · rw [forall_eulerZone_iff]; simp [eulerA, eulerStar, TermSlot.proj]

/-- Set-theoretic Barbari-1:
`TermLogic.CatA s m → TermLogic.CatA m p → s ≠ ∅ → TermLogic.CatA s p ∧ TermLogic.CatI s p`. -/
theorem set_barbari_1 {I : Type*} (s m p : Set I) :
    TermLogic.CatA s m → TermLogic.CatA m p → s ≠ ∅ →
      TermLogic.CatA s p ∧ TermLogic.CatI s p :=
  set_syllogism₃ (satisfies_eulerA s m p .subject .middle)
    (satisfies_eulerA s m p .middle .predicate) (satisfies_eulerStar_ne_empty s m p .subject)
    ((EulerDiagram.satisfies_unify s m p _ _).trans (and_congr
      (satisfies_eulerA s m p .subject .predicate) (satisfies_eulerI s m p .subject .predicate)))
    euler_barbari_1

/-- Diagrammatic proof of Celarent-1 (`s A m`, `m E p` entails `s E p`). -/
theorem euler_celarent_1 :
    ((eulerA .subject .middle).unify (eulerE .middle .predicate)).Entails
      (eulerE .subject .predicate) := by
  refine entails_universal rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerE, TermSlot.proj]

/-- Set-theoretic Celarent-1: `TermLogic.CatA s m → TermLogic.CatE m p → TermLogic.CatE s p`. -/
theorem set_celarent_1 {I : Type*} (s m p : Set I) :
    TermLogic.CatA s m → TermLogic.CatE m p → TermLogic.CatE s p :=
  set_syllogism₂ (satisfies_eulerA s m p .subject .middle)
    (satisfies_eulerE s m p .middle .predicate)
    (satisfies_eulerE s m p .subject .predicate) euler_celarent_1

/-- Diagrammatic proof of Celaront-1 (`s A m`, `m E p`, `s *` entails `s E p` and `s O p`). -/
theorem euler_celaront_1 :
    (((eulerA .subject .middle).unify (eulerE .middle .predicate)).unify
      (eulerStar .subject)).Entails
      ((eulerE .subject .predicate).unify (eulerO .subject .predicate)) := by
  rw [EulerDiagram.entails_unify_right_iff]
  refine ⟨entails_universal rfl ?_,
    entails_particular_p3 (fun z ↦ by simp [eulerO]) rfl rfl ?_⟩ <;>
    · rw [forall_eulerZone_iff]; simp [eulerA, eulerE, eulerStar, TermSlot.proj]

/-- Set-theoretic Celaront-1:
`TermLogic.CatA s m → TermLogic.CatE m p → s ≠ ∅ → TermLogic.CatE s p ∧ TermLogic.CatO s p`. -/
theorem set_celaront_1 {I : Type*} (s m p : Set I) :
    TermLogic.CatA s m → TermLogic.CatE m p → s ≠ ∅ →
      TermLogic.CatE s p ∧ TermLogic.CatO s p :=
  set_syllogism₃ (satisfies_eulerA s m p .subject .middle)
    (satisfies_eulerE s m p .middle .predicate) (satisfies_eulerStar_ne_empty s m p .subject)
    ((EulerDiagram.satisfies_unify s m p _ _).trans (and_congr
      (satisfies_eulerE s m p .subject .predicate) (satisfies_eulerO s m p .subject .predicate)))
    euler_celaront_1

/-- Diagrammatic proof of Camestres-2 (`s E m`, `p A m` entails `s E p`). -/
theorem euler_camestres_2 :
    ((eulerE .subject .middle).unify (eulerA .predicate .middle)).Entails
      (eulerE .subject .predicate) := by
  refine entails_universal rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerE, TermSlot.proj]

/-- Set-theoretic Camestres-2:
`TermLogic.CatE s m → TermLogic.CatA p m → TermLogic.CatE s p`. -/
theorem set_camestres_2 {I : Type*} (s m p : Set I) :
    TermLogic.CatE s m → TermLogic.CatA p m → TermLogic.CatE s p :=
  set_syllogism₂ (satisfies_eulerE s m p .subject .middle)
    (satisfies_eulerA s m p .predicate .middle)
    (satisfies_eulerE s m p .subject .predicate) euler_camestres_2

/-- Diagrammatic proof of Camestros-2 (`s E m`, `p A m`, `s *` entails `s E p` and `s O p`). -/
theorem euler_camestros_2 :
    (((eulerE .subject .middle).unify (eulerA .predicate .middle)).unify
      (eulerStar .subject)).Entails
      ((eulerE .subject .predicate).unify (eulerO .subject .predicate)) := by
  rw [EulerDiagram.entails_unify_right_iff]
  refine ⟨entails_universal rfl ?_,
    entails_particular_p3 (fun z ↦ by simp [eulerO]) rfl rfl ?_⟩ <;>
    · rw [forall_eulerZone_iff]; simp [eulerA, eulerE, eulerStar, TermSlot.proj]

/-- Set-theoretic Camestros-2:
`TermLogic.CatE s m → TermLogic.CatA p m → s ≠ ∅ → TermLogic.CatE s p ∧ TermLogic.CatO s p`. -/
theorem set_camestros_2 {I : Type*} (s m p : Set I) :
    TermLogic.CatE s m → TermLogic.CatA p m → s ≠ ∅ →
      TermLogic.CatE s p ∧ TermLogic.CatO s p :=
  set_syllogism₃ (satisfies_eulerE s m p .subject .middle)
    (satisfies_eulerA s m p .predicate .middle) (satisfies_eulerStar_ne_empty s m p .subject)
    ((EulerDiagram.satisfies_unify s m p _ _).trans (and_congr
      (satisfies_eulerE s m p .subject .predicate) (satisfies_eulerO s m p .subject .predicate)))
    euler_camestros_2

/-- Diagrammatic proof of Bamalip-4 (`m A s`, `p A m`, `p *` entails `s I p`). -/
theorem euler_bamalip_4 :
    (((eulerA .middle .subject).unify (eulerA .predicate .middle)).unify
      (eulerStar .predicate)).Entails
      (eulerI .subject .predicate) := by
  refine entails_particular_p3 (fun z ↦ by simp [eulerI]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerStar, TermSlot.proj]

/-- Set-theoretic Bamalip-4:
`TermLogic.CatA m s → TermLogic.CatA p m → p ≠ ∅ → TermLogic.CatI s p`. -/
theorem set_bamalip_4 {I : Type*} (s m p : Set I) :
    TermLogic.CatA m s → TermLogic.CatA p m → p ≠ ∅ → TermLogic.CatI s p :=
  set_syllogism₃ (satisfies_eulerA s m p .middle .subject)
    (satisfies_eulerA s m p .predicate .middle) (satisfies_eulerStar_ne_empty s m p .predicate)
    (satisfies_eulerI s m p .subject .predicate) euler_bamalip_4

/-- Diagrammatic proof of Darapti-3 (`m A s`, `m A p`, `m *` entails `s I p`). -/
theorem euler_darapti_3 :
    (((eulerA .middle .subject).unify (eulerA .middle .predicate)).unify
      (eulerStar .middle)).Entails
      (eulerI .subject .predicate) := by
  refine entails_particular_p3 (fun z ↦ by simp [eulerI]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerStar, TermSlot.proj]

/-- Set-theoretic Darapti-3:
`TermLogic.CatA m s → TermLogic.CatA m p → m ≠ ∅ → TermLogic.CatI s p`. -/
theorem set_darapti_3 {I : Type*} (s m p : Set I) :
    TermLogic.CatA m s → TermLogic.CatA m p → m ≠ ∅ → TermLogic.CatI s p :=
  set_syllogism₃ (satisfies_eulerA s m p .middle .subject)
    (satisfies_eulerA s m p .middle .predicate) (satisfies_eulerStar_ne_empty s m p .middle)
    (satisfies_eulerI s m p .subject .predicate) euler_darapti_3

/-- Diagrammatic proof of Felapton-3 (`m A s`, `m E p`, `m *` entails `s O p`). -/
theorem euler_felapton_3 :
    (((eulerA .middle .subject).unify (eulerE .middle .predicate)).unify
      (eulerStar .middle)).Entails
      (eulerO .subject .predicate) := by
  refine entails_particular_p3 (fun z ↦ by simp [eulerO]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerE, eulerStar, TermSlot.proj]

/-- Set-theoretic Felapton-3:
`TermLogic.CatA m s → TermLogic.CatE m p → m ≠ ∅ → TermLogic.CatO s p`. -/
theorem set_felapton_3 {I : Type*} (s m p : Set I) :
    TermLogic.CatA m s → TermLogic.CatE m p → m ≠ ∅ → TermLogic.CatO s p :=
  set_syllogism₃ (satisfies_eulerA s m p .middle .subject)
    (satisfies_eulerE s m p .middle .predicate) (satisfies_eulerStar_ne_empty s m p .middle)
    (satisfies_eulerO s m p .subject .predicate) euler_felapton_3

/-- Diagrammatic proof of Disamis-3 (`m A s`, `m I p` entails `s I p`). -/
theorem euler_disamis_3 :
    ((eulerA .middle .subject).unify (eulerI .middle .predicate)).Entails
      (eulerI .subject .predicate) := by
  refine entails_particular_p2 (fun z ↦ by simp [eulerI]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerI, TermSlot.proj]

/-- Set-theoretic Disamis-3:
`TermLogic.CatA m s → TermLogic.CatI m p → TermLogic.CatI s p`. -/
theorem set_disamis_3 {I : Type*} (s m p : Set I) :
    TermLogic.CatA m s → TermLogic.CatI m p → TermLogic.CatI s p :=
  set_syllogism₂ (satisfies_eulerA s m p .middle .subject)
    (satisfies_eulerI s m p .middle .predicate)
    (satisfies_eulerI s m p .subject .predicate) euler_disamis_3

/-- Diagrammatic proof of Bokardo-3 (`m A s`, `m O p` entails `s O p`). -/
theorem euler_bokardo_3 :
    ((eulerA .middle .subject).unify (eulerO .middle .predicate)).Entails
      (eulerO .subject .predicate) := by
  refine entails_particular_p2 (fun z ↦ by simp [eulerO]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerO, TermSlot.proj]

/-- Set-theoretic Bokardo-3:
`TermLogic.CatA m s → TermLogic.CatO m p → TermLogic.CatO s p`. -/
theorem set_bokardo_3 {I : Type*} (s m p : Set I) :
    TermLogic.CatA m s → TermLogic.CatO m p → TermLogic.CatO s p :=
  set_syllogism₂ (satisfies_eulerA s m p .middle .subject)
    (satisfies_eulerO s m p .middle .predicate)
    (satisfies_eulerO s m p .subject .predicate) euler_bokardo_3

/-- Diagrammatic proof of Darii-1 (`s I m`, `m A p` entails `s I p`). -/
theorem euler_darii_1 :
    ((eulerI .subject .middle).unify (eulerA .middle .predicate)).Entails
      (eulerI .subject .predicate) := by
  refine entails_particular_p1 (fun z ↦ by simp [eulerI]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerI, TermSlot.proj]

/-- Set-theoretic Darii-1: `TermLogic.CatI s m → TermLogic.CatA m p → TermLogic.CatI s p`. -/
theorem set_darii_1 {I : Type*} (s m p : Set I) :
    TermLogic.CatI s m → TermLogic.CatA m p → TermLogic.CatI s p :=
  set_syllogism₂ (satisfies_eulerI s m p .subject .middle)
    (satisfies_eulerA s m p .middle .predicate)
    (satisfies_eulerI s m p .subject .predicate) euler_darii_1

/-- Diagrammatic proof of Ferio-1 (`s I m`, `m E p` entails `s O p`). -/
theorem euler_ferio_1 :
    ((eulerI .subject .middle).unify (eulerE .middle .predicate)).Entails
      (eulerO .subject .predicate) := by
  refine entails_particular_p1 (fun z ↦ by simp [eulerO]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerE, eulerI, TermSlot.proj]

/-- Set-theoretic Ferio-1: `TermLogic.CatI s m → TermLogic.CatE m p → TermLogic.CatO s p`. -/
theorem set_ferio_1 {I : Type*} (s m p : Set I) :
    TermLogic.CatI s m → TermLogic.CatE m p → TermLogic.CatO s p :=
  set_syllogism₂ (satisfies_eulerI s m p .subject .middle)
    (satisfies_eulerE s m p .middle .predicate)
    (satisfies_eulerO s m p .subject .predicate) euler_ferio_1

/-- Diagrammatic proof of Baroko-2 (`s O m`, `p A m` entails `s O p`). -/
theorem euler_baroko_2 :
    ((eulerO .subject .middle).unify (eulerA .predicate .middle)).Entails
      (eulerO .subject .predicate) := by
  refine entails_particular_p1 (fun z ↦ by simp [eulerO]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerO, TermSlot.proj]

/-- Set-theoretic Baroko-2: `TermLogic.CatO s m → TermLogic.CatA p m → TermLogic.CatO s p`. -/
theorem set_baroko_2 {I : Type*} (s m p : Set I) :
    TermLogic.CatO s m → TermLogic.CatA p m → TermLogic.CatO s p :=
  set_syllogism₂ (satisfies_eulerO s m p .subject .middle)
    (satisfies_eulerA s m p .predicate .middle)
    (satisfies_eulerO s m p .subject .predicate) euler_baroko_2

/-- Diagrammatic proof of Dimatis-4 (`m A s`, `p I m` entails `s I p`). -/
theorem euler_dimatis_4 :
    ((eulerA .middle .subject).unify (eulerI .predicate .middle)).Entails
      (eulerI .subject .predicate) := by
  refine entails_particular_p2 (fun z ↦ by simp [eulerI]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerI, TermSlot.proj]

/-- Set-theoretic Dimatis-4:
`TermLogic.CatA m s → TermLogic.CatI p m → TermLogic.CatI s p`. -/
theorem set_dimatis_4 {I : Type*} (s m p : Set I) :
    TermLogic.CatA m s → TermLogic.CatI p m → TermLogic.CatI s p :=
  set_syllogism₂ (satisfies_eulerA s m p .middle .subject)
    (satisfies_eulerI s m p .predicate .middle)
    (satisfies_eulerI s m p .subject .predicate) euler_dimatis_4

/-- Diagrammatic proof of Datisi-3 (`m I s`, `m A p` entails `s I p`). -/
theorem euler_datisi_3 :
    ((eulerI .middle .subject).unify (eulerA .middle .predicate)).Entails
      (eulerI .subject .predicate) := by
  refine entails_particular_p1 (fun z ↦ by simp [eulerI]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerI, TermSlot.proj]

/-- Set-theoretic Datisi-3: `TermLogic.CatI m s → TermLogic.CatA m p → TermLogic.CatI s p`. -/
theorem set_datisi_3 {I : Type*} (s m p : Set I) :
    TermLogic.CatI m s → TermLogic.CatA m p → TermLogic.CatI s p :=
  set_syllogism₂ (satisfies_eulerI s m p .middle .subject)
    (satisfies_eulerA s m p .middle .predicate)
    (satisfies_eulerI s m p .subject .predicate) euler_datisi_3

/-- Diagrammatic proof of Ferison-3 (`m I s`, `m E p` entails `s O p`). -/
theorem euler_ferison_3 :
    ((eulerI .middle .subject).unify (eulerE .middle .predicate)).Entails
      (eulerO .subject .predicate) := by
  refine entails_particular_p1 (fun z ↦ by simp [eulerO]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerE, eulerI, TermSlot.proj]

/-- Set-theoretic Ferison-3:
`TermLogic.CatI m s → TermLogic.CatE m p → TermLogic.CatO s p`. -/
theorem set_ferison_3 {I : Type*} (s m p : Set I) :
    TermLogic.CatI m s → TermLogic.CatE m p → TermLogic.CatO s p :=
  set_syllogism₂ (satisfies_eulerI s m p .middle .subject)
    (satisfies_eulerE s m p .middle .predicate)
    (satisfies_eulerO s m p .subject .predicate) euler_ferison_3

/-- Diagrammatic proof of Festino-2 (`s I m`, `p E m` entails `s O p`). -/
theorem euler_festino_2 :
    ((eulerI .subject .middle).unify (eulerE .predicate .middle)).Entails
      (eulerO .subject .predicate) := by
  refine entails_particular_p1 (fun z ↦ by simp [eulerO]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerE, eulerI, TermSlot.proj]

/-- Set-theoretic Festino-2:
`TermLogic.CatI s m → TermLogic.CatE p m → TermLogic.CatO s p`. -/
theorem set_festino_2 {I : Type*} (s m p : Set I) :
    TermLogic.CatI s m → TermLogic.CatE p m → TermLogic.CatO s p :=
  set_syllogism₂ (satisfies_eulerI s m p .subject .middle)
    (satisfies_eulerE s m p .predicate .middle)
    (satisfies_eulerO s m p .subject .predicate) euler_festino_2

/-- Diagrammatic proof of Fresison-4 (`m I s`, `p E m` entails `s O p`). -/
theorem euler_fresison_4 :
    ((eulerI .middle .subject).unify (eulerE .predicate .middle)).Entails
      (eulerO .subject .predicate) := by
  refine entails_particular_p1 (fun z ↦ by simp [eulerO]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerE, eulerI, TermSlot.proj]

/-- Set-theoretic Fresison-4:
`TermLogic.CatI m s → TermLogic.CatE p m → TermLogic.CatO s p`. -/
theorem set_fresison_4 {I : Type*} (s m p : Set I) :
    TermLogic.CatI m s → TermLogic.CatE p m → TermLogic.CatO s p :=
  set_syllogism₂ (satisfies_eulerI s m p .middle .subject)
    (satisfies_eulerE s m p .predicate .middle)
    (satisfies_eulerO s m p .subject .predicate) euler_fresison_4

/-- Diagrammatic proof of Fesapo-4 (`m A s`, `p E m`, `m *` entails `s O p`). -/
theorem euler_fesapo_4 :
    (((eulerA .middle .subject).unify (eulerE .predicate .middle)).unify
      (eulerStar .middle)).Entails
      (eulerO .subject .predicate) := by
  refine entails_particular_p3 (fun z ↦ by simp [eulerO]) rfl rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerE, eulerStar, TermSlot.proj]

/-- Set-theoretic Fesapo-4:
`TermLogic.CatA m s → TermLogic.CatE p m → m ≠ ∅ → TermLogic.CatO s p`. -/
theorem set_fesapo_4 {I : Type*} (s m p : Set I) :
    TermLogic.CatA m s → TermLogic.CatE p m → m ≠ ∅ → TermLogic.CatO s p :=
  set_syllogism₃ (satisfies_eulerA s m p .middle .subject)
    (satisfies_eulerE s m p .predicate .middle) (satisfies_eulerStar_ne_empty s m p .middle)
    (satisfies_eulerO s m p .subject .predicate) euler_fesapo_4

/-- Diagrammatic proof of Cesare-2 (`s A m`, `p E m` entails `s E p`). -/
theorem euler_cesare_2 :
    ((eulerA .subject .middle).unify (eulerE .predicate .middle)).Entails
      (eulerE .subject .predicate) := by
  refine entails_universal rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerE, TermSlot.proj]

/-- Set-theoretic Cesare-2:
`TermLogic.CatA s m → TermLogic.CatE p m → TermLogic.CatE s p`. -/
theorem set_cesare_2 {I : Type*} (s m p : Set I) :
    TermLogic.CatA s m → TermLogic.CatE p m → TermLogic.CatE s p :=
  set_syllogism₂ (satisfies_eulerA s m p .subject .middle)
    (satisfies_eulerE s m p .predicate .middle)
    (satisfies_eulerE s m p .subject .predicate) euler_cesare_2

/-- Diagrammatic proof of Cesaro-2 (`s A m`, `p E m`, `s *` entails `s E p` and `s O p`). -/
theorem euler_cesaro_2 :
    (((eulerA .subject .middle).unify (eulerE .predicate .middle)).unify
      (eulerStar .subject)).Entails
      ((eulerE .subject .predicate).unify (eulerO .subject .predicate)) := by
  rw [EulerDiagram.entails_unify_right_iff]
  refine ⟨entails_universal rfl ?_,
    entails_particular_p3 (fun z ↦ by simp [eulerO]) rfl rfl ?_⟩ <;>
    · rw [forall_eulerZone_iff]; simp [eulerA, eulerE, eulerStar, TermSlot.proj]

/-- Set-theoretic Cesaro-2:
`TermLogic.CatA s m → TermLogic.CatE p m → s ≠ ∅ → TermLogic.CatE s p ∧ TermLogic.CatO s p`. -/
theorem set_cesaro_2 {I : Type*} (s m p : Set I) :
    TermLogic.CatA s m → TermLogic.CatE p m → s ≠ ∅ →
      TermLogic.CatE s p ∧ TermLogic.CatO s p :=
  set_syllogism₃ (satisfies_eulerA s m p .subject .middle)
    (satisfies_eulerE s m p .predicate .middle) (satisfies_eulerStar_ne_empty s m p .subject)
    ((EulerDiagram.satisfies_unify s m p _ _).trans (and_congr
      (satisfies_eulerE s m p .subject .predicate) (satisfies_eulerO s m p .subject .predicate)))
    euler_cesaro_2

/-- Diagrammatic proof of Calemes-4 (`m E s`, `p A m` entails `s E p`). -/
theorem euler_calemes_4 :
    ((eulerE .middle .subject).unify (eulerA .predicate .middle)).Entails
      (eulerE .subject .predicate) := by
  refine entails_universal rfl ?_
  rw [forall_eulerZone_iff]; simp [eulerA, eulerE, TermSlot.proj]

/-- Set-theoretic Calemes-4:
`TermLogic.CatE m s → TermLogic.CatA p m → TermLogic.CatE s p`. -/
theorem set_calemes_4 {I : Type*} (s m p : Set I) :
    TermLogic.CatE m s → TermLogic.CatA p m → TermLogic.CatE s p :=
  set_syllogism₂ (satisfies_eulerE s m p .middle .subject)
    (satisfies_eulerA s m p .predicate .middle)
    (satisfies_eulerE s m p .subject .predicate) euler_calemes_4

/-- Diagrammatic proof of Calemos-4 (`m E s`, `p A m`, `s *` entails `s E p` and `s O p`). -/
theorem euler_calemos_4 :
    (((eulerE .middle .subject).unify (eulerA .predicate .middle)).unify
      (eulerStar .subject)).Entails
      ((eulerE .subject .predicate).unify (eulerO .subject .predicate)) := by
  rw [EulerDiagram.entails_unify_right_iff]
  refine ⟨entails_universal rfl ?_,
    entails_particular_p3 (fun z ↦ by simp [eulerO]) rfl rfl ?_⟩ <;>
    · rw [forall_eulerZone_iff]; simp [eulerA, eulerE, eulerStar, TermSlot.proj]

/-- Set-theoretic Calemos-4:
`TermLogic.CatE m s → TermLogic.CatA p m → s ≠ ∅ → TermLogic.CatE s p ∧ TermLogic.CatO s p`. -/
theorem set_calemos_4 {I : Type*} (s m p : Set I) :
    TermLogic.CatE m s → TermLogic.CatA p m → s ≠ ∅ →
      TermLogic.CatE s p ∧ TermLogic.CatO s p :=
  set_syllogism₃ (satisfies_eulerE s m p .middle .subject)
    (satisfies_eulerA s m p .predicate .middle) (satisfies_eulerStar_ne_empty s m p .subject)
    ((EulerDiagram.satisfies_unify s m p _ _).trans (and_congr
      (satisfies_eulerE s m p .subject .predicate) (satisfies_eulerO s m p .subject .predicate)))
    euler_calemos_4

/-- Necessity of existential import: without `s ≠ ∅`, the premises `TermLogic.CatA s m` and
`TermLogic.CatA m p` do not entail `TermLogic.CatI s p` (witnessed by `s = ∅`). -/
theorem not_barbari_without_existential_import :
    ∃ s m p : Set Bool,
      TermLogic.CatA s m ∧ TermLogic.CatA m p ∧ ¬ TermLogic.CatI s p := by
  refine ⟨∅, {true}, Set.univ, ?_, ?_, ?_⟩
  · rw [TermLogic.catA_def]; simp
  · rw [TermLogic.catA_def]; simp
  · rw [TermLogic.catI_def]; simp

/-! ### Replacement Rules, Inference Rules, and Complement Absorption -/

/-- Jevons' rule of *substitution of similars*: if `expr₁ = expr₂` and `R expr₂ expr₃` holds for a
dyadic relation `R`, then `R expr₁ expr₃`. -/
theorem subst_similars {α β : Type*} (R : α → β → Prop) {expr₁ expr₂ : α} {expr₃ : β}
    (heq : expr₁ = expr₂) (hrel : R expr₂ expr₃) : R expr₁ expr₃ :=
  heq ▸ hrel

/-- Substitution of equivalent expressions: if `expr₁ = expr₂` and `P expr₂` holds, then
`P expr₁` holds. -/
theorem subst_equiv {α : Type*} (P : α → Prop) {expr₁ expr₂ : α}
    (heq : expr₁ = expr₂) (hrel : P expr₂) : P expr₁ :=
  heq ▸ hrel

/-- Leibniz's principle of *interchangeability of identicals*: if `x₁ = x₂`, then
`f x₁ = f x₂` for any function `f : α → β`. -/
theorem interchange_identicals {α β : Type*} (f : α → β) {x₁ x₂ : α}
    (heq : x₁ = x₂) : f x₁ = f x₂ :=
  congrArg f heq

/-- Two-premise equational form of *interchangeability of identicals*: if `x₁ = x₂` and
`f x₂ = y`, then `f x₁ = y`. -/
theorem interchange_identicals_eq {α β : Type*} (f : α → β) {x₁ x₂ : α} {y : β}
    (heq : x₁ = x₂) (hfy : f x₂ = y) : f x₁ = y :=
  heq ▸ hfy

/-- Algebraic characterization of disjointness as absorption into the complement:
`b ⊓ c = ⊥ ↔ b = b ⊓ cᶜ`. -/
theorem inf_eq_bot_iff_eq_inf_compl {B : Type*} [BooleanAlgebra B] (b c : B) :
    b ⊓ c = ⊥ ↔ b = b ⊓ cᶜ := by
  constructor
  · intro h
    calc
      b = b ⊓ (c ⊔ cᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = (b ⊓ c) ⊔ (b ⊓ cᶜ) := inf_sup_left b c cᶜ
      _ = ⊥ ⊔ (b ⊓ cᶜ) := by rw [h]
      _ = b ⊓ cᶜ := bot_sup_eq (b ⊓ cᶜ)
  · intro h
    calc
      b ⊓ c = (b ⊓ cᶜ) ⊓ c := by rw [← h]
      _ = b ⊓ (cᶜ ⊓ c) := inf_assoc b cᶜ c
      _ = b ⊓ ⊥ := by rw [compl_inf_eq_bot]
      _ = ⊥ := inf_bot_eq b

/-- Categorical universal negative relation `TermLogic.CatE b c` expressed as `b = b ⊓ cᶜ`. -/
theorem catE_iff_eq_inf_compl {B : Type*} [BooleanAlgebra B] (b c : B) :
    TermLogic.CatE b c ↔ b = b ⊓ cᶜ :=
  (TermLogic.catE_def b c).symm ▸ inf_eq_bot_iff_eq_inf_compl b c

end Papers.arxiv_2308_12973
