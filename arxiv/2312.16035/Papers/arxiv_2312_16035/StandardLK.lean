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
public import Papers.arxiv_2312_16035.GentzenRegularity

import Mathlib.Tactic.FinCases
import Papers.arxiv_2312_16035.MixedConsequence
import Papers.arxiv_2312_16035.PureConsequence

/-!
# Standard **LK** Rules, Repaired `lemma:gentzen+reflexivity`, and Appendix B Remarks

Formalization of Figure 1, Erratum 2 Disproof B and the repaired
`\label{lemma:gentzen+reflexivity}` (`hasStandardLKRulesFinite_iff_classical_finite`), Section 4.1
constant-free **LK** rules and atomic overlap for three-valued schemes, and Appendix B Remarks 1–3
(`IffNegOp` functional incompleteness, `stdSwappedTruthFun` naming invariance, and classical
atomic structural rules from `AtomicOverlap` / `ListAtomicOverlap`).

## Main declarations

All declarations live in `Papers.arxiv_2312_16035`:

- `AtomSeq`, `HasStandardLKRules`, `HasStandardLKRulesFinite`,
  `hasStandardLKRulesFinite_of_hasStandardLKRules`.
- Erratum 2 Disproof B and repair: `infExtraEntails`, `atomicOverlap_infExtraEntails`,
  `hasStandardLKRules_infExtraEntails`, `not_classical_eq_infExtraEntails`,
  `hasStandardLKRules_classicalEntails`, `hasStandardLKRulesFinite_iff_classical_finite`.
- Constant-free **LK** and atomic overlap: `schemeEntails_atomicOverlap`,
  `not_schemeEntails_ts_atomicOverlap`, `hasStandardLKRules_schemeEntails_of_classical`,
  `hasStandardLKRules_ss_of_isFalsityCollapsible`, `hasStandardLKRules_tt_of_isTruthCollapsible`,
  `hasStandardLKRules_st_of_isBooleanNormal_and_isMonotonic_or_isCollapsible`,
  `hasStandardLKRules_literature_schemes`.
- Appendix B Remarks 1–3 (`PropositionalGenFormula`): `PropositionalGenFormula.IffNegOp`,
  `PropositionalGenFormula.iffNegArity`, `PropositionalGenFormula.iffNegTruthFun`,
  `PropositionalGenFormula.iffNeg_atomicOverlap_and_gentzenRegular`,
  `PropositionalGenFormula.not_exists_iffNeg_eval_eq_conj`,
  `PropositionalGenFormula.stdSwappedTruthFun`,
  `PropositionalGenFormula.stdSwappedTruthFun_witness`,
  `PropositionalGenFormula.stdOp_conj_eq_or_of_swapped_lk`,
  `PropositionalGenFormula.atomic_refl_of_atomicOverlap`,
  `PropositionalGenFormula.atomic_weakening_of_atomicOverlap`,
  `PropositionalGenFormula.atomic_cut_of_atomicOverlap`,
  `PropositionalGenFormula.ListAtomicOverlap`, `PropositionalGenFormula.listEntails`,
  `PropositionalGenFormula.listAtomicOverlap_listEntails_of_atomicOverlap`,
  `PropositionalGenFormula.atomic_list_exchange_of_listAtomicOverlap`,
  `PropositionalGenFormula.atomic_list_contraction_of_listAtomicOverlap`.

## Source correspondence

`revised_version.tex`:
- Figure 1 (`\label{fig:LK-rules}`, L164–L215): `HasStandardLKRules`, `HasStandardLKRulesFinite`.
- Section 4.1 (`\label{sec:gr}`, L690–L717): `schemeEntails_atomicOverlap`,
  `not_schemeEntails_ts_atomicOverlap`, `hasStandardLKRules_schemeEntails_of_classical`,
  `hasStandardLKRules_literature_schemes`, `hasStandardLKRulesFinite_iff_classical_finite`.
- `\label{lemma:gentzen+reflexivity}` (L708–L711) and Appendix B Remarks 1–3 (L1313).

## Formalization Notes

Erratum 2 Gap B (`README.md#formalization-notes`): `\label{lem:gr}` (L1293–L1311) and
`\label{lemma:gentzen+reflexivity}` (L708–L711) quantify over arbitrary `Set` sequents, where
complexity induction fails to terminate.
`infExtraEntails` satisfies atomic overlap and all six **LK** rules on all sets yet disagrees with
`PropositionalFormula.classicalEntails` on infinite sets (`not_classical_eq_infExtraEntails`).
Repaired by restricting to finite sequents (`hasStandardLKRulesFinite_iff_classical_finite`).
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2312_16035

open PaperLib PaperLib.ThreeValuedLogic

section StandardLKDefs
variable {P : Type*}

/-- Predicate asserting that every formula in `Γ` is an atomic proposition. -/
def AtomSeq (Γ : Set (PropositionalFormula P)) : Prop := ∀ φ ∈ Γ, φ.IsAtomic

/-- Definitional characterization of `AtomSeq`. -/
@[simp, grind =] theorem atomSeq_iff (Γ : Set (PropositionalFormula P)) :
    AtomSeq Γ ↔ ∀ φ ∈ Γ, φ.IsAtomic := Iff.rfl

/-- All six bidirectional operational rules of Gentzen's **LK** on arbitrary sets. -/
def HasStandardLKRules
    (entails : Set (PropositionalFormula P) → Set (PropositionalFormula P) → Prop) : Prop :=
  ∀ (Γ Δ : Set (PropositionalFormula P)) (φ ψ : PropositionalFormula P),
    (entails (insert (.neg φ) Γ) Δ ↔ entails Γ (insert φ Δ)) ∧
    (entails Γ (insert (.neg φ) Δ) ↔ entails (insert φ Γ) Δ) ∧
    (entails (insert (.conj φ ψ) Γ) Δ ↔ entails (insert φ (insert ψ Γ)) Δ) ∧
    (entails Γ (insert (.conj φ ψ) Δ) ↔ entails Γ (insert φ Δ) ∧ entails Γ (insert ψ Δ)) ∧
    (entails (insert (.disj φ ψ) Γ) Δ ↔ entails (insert φ Γ) Δ ∧ entails (insert ψ Γ) Δ) ∧
    (entails Γ (insert (.disj φ ψ) Δ) ↔ entails Γ (insert φ (insert ψ Δ)))

/-- Definitional characterization of `HasStandardLKRules`. -/
@[simp, grind =] theorem hasStandardLKRules_iff
    (entails : Set (PropositionalFormula P) → Set (PropositionalFormula P) → Prop) :
    HasStandardLKRules entails ↔
      ∀ (Γ Δ : Set (PropositionalFormula P)) (φ ψ : PropositionalFormula P),
        (entails (insert (.neg φ) Γ) Δ ↔ entails Γ (insert φ Δ)) ∧
        (entails Γ (insert (.neg φ) Δ) ↔ entails (insert φ Γ) Δ) ∧
        (entails (insert (.conj φ ψ) Γ) Δ ↔ entails (insert φ (insert ψ Γ)) Δ) ∧
        (entails Γ (insert (.conj φ ψ) Δ) ↔ entails Γ (insert φ Δ) ∧ entails Γ (insert ψ Δ)) ∧
        (entails (insert (.disj φ ψ) Γ) Δ ↔ entails (insert φ Γ) Δ ∧ entails (insert ψ Γ) Δ) ∧
        (entails Γ (insert (.disj φ ψ) Δ) ↔ entails Γ (insert φ (insert ψ Δ))) := Iff.rfl

/-- All six bidirectional operational rules of Gentzen's **LK** on finite sets. -/
def HasStandardLKRulesFinite
    (entails : Set (PropositionalFormula P) → Set (PropositionalFormula P) → Prop) : Prop :=
  ∀ (Γ Δ : Set (PropositionalFormula P)), Γ.Finite → Δ.Finite →
    ∀ (φ ψ : PropositionalFormula P),
      (entails (insert (.neg φ) Γ) Δ ↔ entails Γ (insert φ Δ)) ∧
      (entails Γ (insert (.neg φ) Δ) ↔ entails (insert φ Γ) Δ) ∧
      (entails (insert (.conj φ ψ) Γ) Δ ↔ entails (insert φ (insert ψ Γ)) Δ) ∧
      (entails Γ (insert (.conj φ ψ) Δ) ↔ entails Γ (insert φ Δ) ∧ entails Γ (insert ψ Δ)) ∧
      (entails (insert (.disj φ ψ) Γ) Δ ↔ entails (insert φ Γ) Δ ∧ entails (insert ψ Γ) Δ) ∧
      (entails Γ (insert (.disj φ ψ) Δ) ↔ entails Γ (insert φ (insert ψ Δ)))

/-- Definitional characterization of `HasStandardLKRulesFinite`. -/
@[simp, grind =] theorem hasStandardLKRulesFinite_iff
    (entails : Set (PropositionalFormula P) → Set (PropositionalFormula P) → Prop) :
    HasStandardLKRulesFinite entails ↔
      ∀ (Γ Δ : Set (PropositionalFormula P)), Γ.Finite → Δ.Finite →
        ∀ (φ ψ : PropositionalFormula P),
          (entails (insert (.neg φ) Γ) Δ ↔ entails Γ (insert φ Δ)) ∧
          (entails Γ (insert (.neg φ) Δ) ↔ entails (insert φ Γ) Δ) ∧
          (entails (insert (.conj φ ψ) Γ) Δ ↔ entails (insert φ (insert ψ Γ)) Δ) ∧
          (entails Γ (insert (.conj φ ψ) Δ) ↔ entails Γ (insert φ Δ) ∧ entails Γ (insert ψ Δ)) ∧
          (entails (insert (.disj φ ψ) Γ) Δ ↔ entails (insert φ Γ) Δ ∧ entails (insert ψ Γ) Δ) ∧
          (entails Γ (insert (.disj φ ψ) Δ) ↔ entails Γ (insert φ (insert ψ Δ))) := Iff.rfl

/-- `HasStandardLKRules` implies `HasStandardLKRulesFinite`. -/
theorem hasStandardLKRulesFinite_of_hasStandardLKRules
    {entails : Set (PropositionalFormula P) → Set (PropositionalFormula P) → Prop}
    (h : HasStandardLKRules entails) : HasStandardLKRulesFinite entails :=
  fun Γ Δ _ _ φ ψ ↦ h Γ Δ φ ψ

end StandardLKDefs

section Erratum2DisproofBAndRepair
variable {P : Type*}

/-- Consequence relation extending classical consequence whenever either side has infinitely many
compound formulas. -/
def infExtraEntails (Γ Δ : Set (PropositionalFormula P)) : Prop :=
  (Γ ∩ {φ | ¬φ.IsAtomic}).Infinite ∨ (Δ ∩ {φ | ¬φ.IsAtomic}).Infinite ∨
    PropositionalFormula.classicalEntails Γ Δ

/-- Definitional characterization of `infExtraEntails`. -/
@[simp, grind =] theorem infExtraEntails_iff (Γ Δ : Set (PropositionalFormula P)) :
    infExtraEntails Γ Δ ↔
      (Γ ∩ {φ | ¬φ.IsAtomic}).Infinite ∨ (Δ ∩ {φ | ¬φ.IsAtomic}).Infinite ∨
        PropositionalFormula.classicalEntails Γ Δ := Iff.rfl

private lemma nonAtomic_insert_infinite_iff (S : Set (PropositionalFormula P))
    (φ : PropositionalFormula P) :
    ((insert φ S) ∩ {χ | ¬χ.IsAtomic}).Infinite ↔ (S ∩ {χ | ¬χ.IsAtomic}).Infinite := by
  by_cases hφ : ¬φ.IsAtomic
  · have heq : (insert φ S) ∩ {χ | ¬χ.IsAtomic} = insert φ (S ∩ {χ | ¬χ.IsAtomic}) := by
      ext χ; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | hS, hna⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hS, hna⟩
      · rintro (rfl | ⟨hS, hna⟩)
        · exact ⟨Or.inl rfl, hφ⟩
        · exact ⟨Or.inr hS, hna⟩
    rw [heq]; exact not_congr Set.finite_insert
  · have heq : (insert φ S) ∩ {χ | ¬χ.IsAtomic} = S ∩ {χ | ¬χ.IsAtomic} := by
      ext χ; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h, hna⟩ ↦ ⟨h.elim (fun e ↦ absurd (e ▸ hna) hφ) id, hna⟩,
        fun ⟨h, hna⟩ ↦ ⟨Or.inr h, hna⟩⟩
    rw [heq]

/-- `infExtraEntails` satisfies atomic overlap on all atomic sequents. -/
theorem atomicOverlap_infExtraEntails {Γ Δ : Set (PropositionalFormula P)}
    (hΓ : AtomSeq Γ) (hΔ : AtomSeq Δ) : infExtraEntails Γ Δ ↔ (Γ ∩ Δ).Nonempty := by
  have h1 : Γ ∩ {φ | ¬φ.IsAtomic} = ∅ := by
    ext φ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and, not_not]
    exact fun hφ ↦ hΓ φ hφ
  have h2 : Δ ∩ {φ | ¬φ.IsAtomic} = ∅ := by
    ext ψ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and, not_not]
    exact fun hψ ↦ hΔ ψ hψ
  have hne : ¬(∅ : Set (PropositionalFormula P)).Infinite := Set.finite_empty.not_infinite
  rw [infExtraEntails_iff, h1, h2]
  simp only [hne, false_or]
  rw [← PropositionalGenFormula.classicalGenEntails_image_toGenFormula_iff]
  rw [PropositionalGenFormula.classicalGenEntails_atomic_iff
    PropositionalGenFormula.stdTruthFun
    (Γ := PropositionalGenFormula.toGenFormula '' Γ)
    (Δ := PropositionalGenFormula.toGenFormula '' Δ)
    (fun _ ⟨φ, hφ, e⟩ ↦ e ▸ (PropositionalGenFormula.isAtomic_toGenFormula_iff φ).mpr (hΓ φ hφ))
    (fun _ ⟨ψ, hψ, e⟩ ↦ e ▸ (PropositionalGenFormula.isAtomic_toGenFormula_iff ψ).mpr (hΔ ψ hψ))]
  exact ⟨fun ⟨_, ⟨φ, hφ, rfl⟩, ⟨ψ, hψ, hpe⟩⟩ ↦
      ⟨φ, hφ, (PropositionalGenFormula.equivGenFormula.injective hpe) ▸ hψ⟩,
    fun ⟨φ, hφ, hψ⟩ ↦ ⟨PropositionalGenFormula.toGenFormula φ, ⟨φ, hφ, rfl⟩, ⟨φ, hψ, rfl⟩⟩⟩

/-- `infExtraEntails` satisfies all six **LK** rules on ALL `Set` sequents. -/
theorem hasStandardLKRules_infExtraEntails :
    HasStandardLKRules (infExtraEntails (P := P)) := by
  intro Γ Δ φ ψ
  simp only [infExtraEntails_iff, nonAtomic_insert_infinite_iff,
    PropositionalFormula.classicalEntails_neg_left_iff,
    PropositionalFormula.classicalEntails_neg_right_iff,
    PropositionalFormula.classicalEntails_conj_left_iff,
    PropositionalFormula.classicalEntails_conj_right_iff,
    PropositionalFormula.classicalEntails_disj_left_iff,
    PropositionalFormula.classicalEntails_disj_right_iff]
  refine ⟨?_, ?_⟩ <;> tauto

/-- Whenever `P` is nonempty, `infExtraEntails` fails to coincide with
`PropositionalFormula.classicalEntails` on infinite sequents despite satisfying atomic overlap and
all six **LK** rules on all sets. -/
theorem not_classical_eq_infExtraEntails [Nonempty P] :
    ∃ Γ Δ : Set (PropositionalFormula P),
      infExtraEntails Γ Δ ∧ ¬PropositionalFormula.classicalEntails Γ Δ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  let step : PropositionalFormula P → PropositionalFormula P := fun φ ↦ .neg (.neg φ)
  let seq : ℕ → PropositionalFormula P := fun k ↦ step^[k + 1] (.atom p)
  refine ⟨Set.range seq, ∅, ?_, ?_⟩
  · have hcomp : ∀ k : ℕ, (seq k).complexity = 2 * (k + 1) := fun k ↦ by
      induction k with
      | zero => simp [seq, step]
      | succ k ih =>
        rw [show seq (k + 1) = step (seq k) from
          Function.iterate_succ_apply' step (k + 1) (.atom p)]
        simp [step, ih]; omega
    have hinj : Function.Injective seq := fun a b hab ↦ by
      have hc := congrArg PropositionalFormula.complexity hab
      rw [hcomp a, hcomp b] at hc; omega
    have hsub : Set.range seq ⊆ Set.range seq ∩ {φ | ¬φ.IsAtomic} := by
      rintro _ ⟨k, rfl⟩
      refine ⟨⟨k, rfl⟩, fun ha ↦ ?_⟩
      have hz := (PropositionalFormula.complexity_eq_zero_iff_isAtomic (seq k)).mpr ha
      rw [hcomp k] at hz; omega
    exact Or.inl ((Set.infinite_range_of_injective hinj).mono hsub)
  · rw [PropositionalFormula.classicalEntails_iff]; intro hcl
    have heval : ∀ k : ℕ, (seq k).evalBool (fun _ ↦ true) = true := fun k ↦ by
      induction k with
      | zero => simp [seq, step]
      | succ k ih =>
        rw [show seq (k + 1) = step (seq k) from
          Function.iterate_succ_apply' step (k + 1) (.atom p)]
        simp [step, ih]
    obtain ⟨_, hmem, _⟩ := hcl (fun _ ↦ true) fun φ ⟨k, hk⟩ ↦ hk ▸ heval k
    exact hmem

/-- `PropositionalFormula.classicalEntails` satisfies all six **LK** rules on arbitrary sets. -/
theorem hasStandardLKRules_classicalEntails :
    HasStandardLKRules (PropositionalFormula.classicalEntails (P := P)) := fun Γ Δ φ ψ ↦
  ⟨PropositionalFormula.classicalEntails_neg_left_iff Γ Δ φ,
   PropositionalFormula.classicalEntails_neg_right_iff Γ Δ φ,
   PropositionalFormula.classicalEntails_conj_left_iff Γ Δ φ ψ,
   PropositionalFormula.classicalEntails_conj_right_iff Γ Δ φ ψ,
   PropositionalFormula.classicalEntails_disj_left_iff Γ Δ φ ψ,
   PropositionalFormula.classicalEntails_disj_right_iff Γ Δ φ ψ⟩

private lemma image_ofGenFormula_insert_pair {P : Type*}
    (Γ : Set (PropositionalGenFormula PropositionalGenFormula.StdOp
      PropositionalGenFormula.stdArity P))
    (F : Fin 2 → PropositionalGenFormula PropositionalGenFormula.StdOp
      PropositionalGenFormula.stdArity P) :
    PropositionalGenFormula.ofGenFormula '' (Γ ∪ F '' ({0, 1} : Set (Fin 2))) =
      insert (PropositionalGenFormula.ofGenFormula (F 0))
        (insert (PropositionalGenFormula.ofGenFormula (F 1))
          (PropositionalGenFormula.ofGenFormula '' Γ)) := by
  ext χ; simp only [Set.mem_image, Set.mem_union, Set.mem_insert_iff]
  constructor
  · rintro ⟨_, h | ⟨i, hi, rfl⟩, rfl⟩
    · exact Or.inr (Or.inr ⟨_, h, rfl⟩)
    · rcases hi with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | ⟨_, h, rfl⟩)
    · exact ⟨F 0, Or.inr ⟨0, Or.inl rfl, rfl⟩, rfl⟩
    · exact ⟨F 1, Or.inr ⟨1, Or.inr rfl, rfl⟩, rfl⟩
    · exact ⟨_, Or.inl h, rfl⟩

private lemma image_ofGenFormula_pair_union {P : Type*}
    (Δ : Set (PropositionalGenFormula PropositionalGenFormula.StdOp
      PropositionalGenFormula.stdArity P))
    (F : Fin 2 → PropositionalGenFormula PropositionalGenFormula.StdOp
      PropositionalGenFormula.stdArity P) :
    PropositionalGenFormula.ofGenFormula '' ({F 0, F 1} ∪ Δ) =
      insert (PropositionalGenFormula.ofGenFormula (F 0))
        (insert (PropositionalGenFormula.ofGenFormula (F 1))
          (PropositionalGenFormula.ofGenFormula '' Δ)) := by
  rw [Set.insert_union, Set.singleton_union, Set.image_insert_eq, Set.image_insert_eq]

private lemma hasStandardLKRulesFinite_to_gen
    {entails : Set (PropositionalFormula P) → Set (PropositionalFormula P) → Prop}
    (h : HasStandardLKRulesFinite entails) :
    ∀ c : PropositionalGenFormula.StdOp, PropositionalGenFormula.IsGentzenRegularFiniteFor
      (fun Γ' Δ' : Set (PropositionalGenFormula PropositionalGenFormula.StdOp
          PropositionalGenFormula.stdArity P) ↦
        entails (PropositionalGenFormula.ofGenFormula '' Γ')
          (PropositionalGenFormula.ofGenFormula '' Δ'))
      c (PropositionalGenFormula.stdTruthFun c) := by
  intro c
  cases c with
  | neg =>
    refine ⟨{(∅, {0})}, {({0}, ∅)}, ⟨?_, ?_⟩, fun Γ' Δ' hΓ' hΔ' F ↦ ?_⟩
    · intro a; cases ha : a 0 <;> simp [ha]
    · intro a; cases ha : a 0 <;> simp [ha]
    · have hLK := h _ _ (hΓ'.image PropositionalGenFormula.ofGenFormula)
        (hΔ'.image PropositionalGenFormula.ofGenFormula)
        (PropositionalGenFormula.ofGenFormula (F 0))
        (PropositionalGenFormula.ofGenFormula (F 0))
      simpa [Set.image_insert_eq] using ⟨hLK.1, hLK.2.1⟩
  | conj =>
    refine ⟨{({0, 1}, ∅)}, {(∅, {0}), (∅, {1})}, ⟨?_, ?_⟩, fun Γ' Δ' hΓ' hΔ' F ↦ ?_⟩
    · intro a; cases ha0 : a 0 <;> cases ha1 : a 1 <;> simp [ha0, ha1]
    · intro a; cases ha0 : a 0 <;> cases ha1 : a 1 <;> simp [ha0, ha1]
    · have hLK := h _ _ (hΓ'.image PropositionalGenFormula.ofGenFormula)
        (hΔ'.image PropositionalGenFormula.ofGenFormula)
        (PropositionalGenFormula.ofGenFormula (F 0))
        (PropositionalGenFormula.ofGenFormula (F 1))
      refine ⟨?_, ?_⟩
      · simpa [Set.image_insert_eq, image_ofGenFormula_insert_pair] using hLK.2.2.1
      · simpa [Set.image_insert_eq] using hLK.2.2.2.1
  | disj =>
    refine ⟨{({0}, ∅), ({1}, ∅)}, {(∅, {0, 1})}, ⟨?_, ?_⟩, fun Γ' Δ' hΓ' hΔ' F ↦ ?_⟩
    · intro a; cases ha0 : a 0 <;> cases ha1 : a 1 <;> simp [ha0, ha1]
    · intro a; cases ha0 : a 0 <;> cases ha1 : a 1 <;> simp [ha0, ha1]
    · have hLK := h _ _ (hΓ'.image PropositionalGenFormula.ofGenFormula)
        (hΔ'.image PropositionalGenFormula.ofGenFormula)
        (PropositionalGenFormula.ofGenFormula (F 0))
        (PropositionalGenFormula.ofGenFormula (F 1))
      refine ⟨?_, ?_⟩
      · simpa [Set.image_insert_eq] using hLK.2.2.2.2.1
      · simpa [Set.image_insert_eq, image_ofGenFormula_pair_union] using hLK.2.2.2.2.2

/-- A consequence relation `entails` agrees with classical consequence on all finite sequents if
and only if it satisfies atomic overlap and all six **LK** rules on finite sequents. -/
theorem hasStandardLKRulesFinite_iff_classical_finite
    (entails : Set (PropositionalFormula P) → Set (PropositionalFormula P) → Prop) :
    (∀ Γ Δ : Set (PropositionalFormula P), Γ.Finite → Δ.Finite →
        (entails Γ Δ ↔ PropositionalFormula.classicalEntails Γ Δ)) ↔
      (∀ Γ Δ, Γ.Finite → Δ.Finite → AtomSeq Γ → AtomSeq Δ →
        (entails Γ Δ ↔ (Γ ∩ Δ).Nonempty)) ∧ HasStandardLKRulesFinite entails := by
  constructor
  · intro heq
    refine ⟨fun Γ Δ hΓ hΔ haΓ haΔ ↦ ?_, fun Γ Δ hΓ hΔ φ ψ ↦ ?_⟩
    · rw [heq Γ Δ hΓ hΔ, ← PropositionalGenFormula.classicalGenEntails_image_toGenFormula_iff]
      have h1 := PropositionalGenFormula.classicalGenEntails_atomic_iff
        PropositionalGenFormula.stdTruthFun
        (Γ := PropositionalGenFormula.toGenFormula '' Γ)
        (Δ := PropositionalGenFormula.toGenFormula '' Δ)
        (fun _ ⟨φ, hφ, e⟩ ↦ e ▸ (PropositionalGenFormula.isAtomic_toGenFormula_iff φ).mpr
          (haΓ φ hφ))
        (fun _ ⟨ψ, hψ, e⟩ ↦ e ▸ (PropositionalGenFormula.isAtomic_toGenFormula_iff ψ).mpr
          (haΔ ψ hψ))
      rw [h1]
      exact ⟨fun ⟨_, ⟨φ, hφ, rfl⟩, ⟨ψ, hψ, hpe⟩⟩ ↦
          ⟨φ, hφ, (PropositionalGenFormula.equivGenFormula.injective hpe) ▸ hψ⟩,
        fun ⟨φ, hφ, hψ⟩ ↦ ⟨PropositionalGenFormula.toGenFormula φ, ⟨φ, hφ, rfl⟩,
          ⟨φ, hψ, rfl⟩⟩⟩
    · have hLK := hasStandardLKRules_classicalEntails Γ Δ φ ψ
      simp only [heq _ _ (hΓ.insert _) hΔ, heq _ _ hΓ (hΔ.insert _),
        heq _ _ ((hΓ.insert _).insert _) hΔ, heq _ _ hΓ ((hΔ.insert _).insert _)]
      exact hLK
  · rintro ⟨hatom, hLK⟩ Γ Δ hΓ hΔ
    let E : Set (PropositionalGenFormula PropositionalGenFormula.StdOp
        PropositionalGenFormula.stdArity P) →
      Set (PropositionalGenFormula PropositionalGenFormula.StdOp
        PropositionalGenFormula.stdArity P) → Prop :=
      fun Γ' Δ' ↦ entails (PropositionalGenFormula.ofGenFormula '' Γ')
        (PropositionalGenFormula.ofGenFormula '' Δ')
    have hatomE : PropositionalGenFormula.AtomicOverlapFinite E := by
      intro Γ' Δ' hΓ' hΔ' haΓ' haΔ'
      dsimp only [E]
      rw [hatom _ _ (hΓ'.image PropositionalGenFormula.ofGenFormula)
        (hΔ'.image PropositionalGenFormula.ofGenFormula)
        (fun _ ⟨φ, hφ, e⟩ ↦ e ▸ (PropositionalGenFormula.isAtomic_ofGenFormula_iff φ).mpr
          (haΓ' φ hφ))
        (fun _ ⟨ψ, hψ, e⟩ ↦ e ▸ (PropositionalGenFormula.isAtomic_ofGenFormula_iff ψ).mpr
          (haΔ' ψ hψ))]
      exact ⟨fun ⟨_, ⟨φ, hφ, rfl⟩, ⟨ψ, hψ, hpe⟩⟩ ↦
          ⟨φ, hφ, (PropositionalGenFormula.equivGenFormula.symm.injective hpe) ▸ hψ⟩,
        fun ⟨φ, hφ, hψ⟩ ↦ ⟨PropositionalGenFormula.ofGenFormula φ, ⟨φ, hφ, rfl⟩, ⟨φ, hψ, rfl⟩⟩⟩
    have heqE := (PropositionalGenFormula.gentzen_regular_classical_finite_iff
      PropositionalGenFormula.stdTruthFun E).mpr ⟨hatomE, hasStandardLKRulesFinite_to_gen hLK⟩
    have hΓeq : PropositionalGenFormula.ofGenFormula ''
        (PropositionalGenFormula.toGenFormula '' Γ) = Γ := by ext x; simp
    have hΔeq : PropositionalGenFormula.ofGenFormula ''
        (PropositionalGenFormula.toGenFormula '' Δ) = Δ := by ext x; simp
    have h := heqE (PropositionalGenFormula.toGenFormula '' Γ)
      (PropositionalGenFormula.toGenFormula '' Δ) (hΓ.image _) (hΔ.image _)
    rw [PropositionalGenFormula.classicalGenEntails_image_toGenFormula_iff] at h
    simpa [E, hΓeq, hΔeq] using h

end Erratum2DisproofBAndRepair

section ConstantFreeLK
variable {P : Type*}

/-- Atomic overlap holds for `schemeEntails kind X` on all atomic sequents whenever
`kind ≠ .ts`, for every valuation scheme `X`. -/
theorem schemeEntails_atomicOverlap {kind : ThreeValuedConsequence} (hk : kind ≠ .ts)
    (X : ThreeValuedScheme) {Γ Δ : Set (PropositionalFormula P)}
    (hΓ : AtomSeq Γ) (hΔ : AtomSeq Δ) :
    schemeEntails kind X Γ Δ ↔ (Γ ∩ Δ).Nonempty := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφΓ, hφΔ⟩ ↦ schemeEntails_refl hk hφΓ hφΔ⟩
  let v : P → KleeneThreeChain := fun p ↦ if .atom p ∈ Γ then .top else .bot
  have hvΓ : ∀ φ ∈ Γ, evalScheme X v φ = .top := fun φ hφ ↦ by
    obtain ⟨p, rfl⟩ := hΓ φ hφ; simp [v, hφ]
  have check_bot : ∀ ψ ∈ Δ, evalScheme X v ψ ≠ .bot → ψ ∈ Γ ∩ Δ := fun ψ hψ hnb ↦ by
    obtain ⟨q, rfl⟩ := hΔ ψ hψ
    refine ⟨?_, hψ⟩
    by_contra hnq
    exact hnb (by simp [v, hnq])
  cases kind with
  | ts => exact absurd rfl hk
  | ss =>
    obtain ⟨ψ, hψ, htop⟩ := (schemeEntails_ss_iff X Γ Δ).mp h v hvΓ
    exact ⟨ψ, check_bot ψ hψ (htop ▸ by decide)⟩
  | tt =>
    obtain ⟨ψ, hψ, hdes⟩ := (schemeEntails_tt_iff X Γ Δ).mp h v fun φ hφ ↦
      (hvΓ φ hφ) ▸ KleeneThreeChain.isDesignated_top
    exact ⟨ψ, check_bot ψ hψ ((KleeneThreeChain.isDesignated_iff_ne_bot _).mp hdes)⟩
  | st =>
    obtain ⟨ψ, hψ, hdes⟩ := (schemeEntails_st_iff X Γ Δ).mp h v hvΓ
    exact ⟨ψ, check_bot ψ hψ ((KleeneThreeChain.isDesignated_iff_ne_bot _).mp hdes)⟩
  | ssInterTt =>
    obtain ⟨ψ, hψ, htop⟩ := ((schemeEntails_ssInterTt_iff X Γ Δ).mp h v).1 hvΓ
    exact ⟨ψ, check_bot ψ hψ (htop ▸ by decide)⟩

/-- Atomic overlap fails for `schemeEntails .ts X` whenever `P` is nonempty. -/
theorem not_schemeEntails_ts_atomicOverlap [Nonempty P] (X : ThreeValuedScheme) :
    ∃ Γ Δ : Set (PropositionalFormula P), AtomSeq Γ ∧ AtomSeq Δ ∧
      (Γ ∩ Δ).Nonempty ∧ ¬schemeEntails .ts X Γ Δ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨{.atom p}, {.atom p}, ?_, ?_, ⟨.atom p, rfl, rfl⟩, not_schemeEntails_ts_self X p⟩
  · intro φ hφ; rcases Set.mem_singleton_iff.mp hφ with rfl; exact ⟨p, rfl⟩
  · intro ψ hψ; rcases Set.mem_singleton_iff.mp hψ with rfl; exact ⟨p, rfl⟩

/-- Any scheme that is inferentially classical under `kind` supports all six constant-free
**LK** rules. -/
theorem hasStandardLKRules_schemeEntails_of_classical {kind : ThreeValuedConsequence}
    {X : ThreeValuedScheme} (hX : X.IsInferentiallyClassical kind P) :
    HasStandardLKRules (schemeEntails kind X (P := P)) := by
  intro Γ Δ φ ψ
  have heq := (ThreeValuedScheme.isInferentiallyClassical_iff kind P X).mp hX
  simp only [heq]
  exact hasStandardLKRules_classicalEntails Γ Δ φ ψ

/-- Falsity-collapsible schemes support all six constant-free **LK** rules under `.ss`. -/
theorem hasStandardLKRules_ss_of_isFalsityCollapsible {X : ThreeValuedScheme}
    (hX : X.IsFalsityCollapsible) : HasStandardLKRules (schemeEntails .ss X (P := P)) :=
  hasStandardLKRules_schemeEntails_of_classical
    (isInferentiallyClassical_ss_of_isFalsityCollapsible hX)

/-- Truth-collapsible schemes support all six constant-free **LK** rules under `.tt`. -/
theorem hasStandardLKRules_tt_of_isTruthCollapsible {X : ThreeValuedScheme}
    (hX : X.IsTruthCollapsible) : HasStandardLKRules (schemeEntails .tt X (P := P)) :=
  hasStandardLKRules_schemeEntails_of_classical
    (isInferentiallyClassical_tt_of_isTruthCollapsible hX)

/-- Boolean-normal schemes that are monotonic or collapsible support all six constant-free
**LK** rules under `.st`. -/
theorem hasStandardLKRules_st_of_isBooleanNormal_and_isMonotonic_or_isCollapsible
    {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal)
    (hmc : X.IsMonotonic ∨ X.IsCollapsible) :
    HasStandardLKRules (schemeEntails .st X (P := P)) :=
  hasStandardLKRules_schemeEntails_of_classical
    (isInferentiallyClassical_st_of_isBooleanNormal_and_isMonotonic_or_isCollapsible hbn hmc)

/-- Strong Kleene, Weak Kleene, Lisp, and Cantwell schemes support constant-free **LK** rules
under `.st` (and Cantwell also under `.tt`). -/
theorem hasStandardLKRules_literature_schemes :
    HasStandardLKRules (schemeEntails .st strongKleeneScheme (P := P)) ∧
      HasStandardLKRules (schemeEntails .st weakKleeneScheme (P := P)) ∧
      HasStandardLKRules (schemeEntails .st lispScheme (P := P)) ∧
      HasStandardLKRules (schemeEntails .st cantwellScheme (P := P)) ∧
      HasStandardLKRules (schemeEntails .tt cantwellScheme (P := P)) :=
  ⟨hasStandardLKRules_schemeEntails_of_classical (isInferentiallyClassical_st_strongKleeneScheme P),
   hasStandardLKRules_schemeEntails_of_classical (isInferentiallyClassical_st_weakKleeneScheme P),
   hasStandardLKRules_schemeEntails_of_classical (isInferentiallyClassical_st_lispScheme P),
   hasStandardLKRules_schemeEntails_of_classical (isInferentiallyClassical_st_cantwellScheme P),
   hasStandardLKRules_schemeEntails_of_classical (isInferentiallyClassical_tt_cantwellScheme P)⟩

end ConstantFreeLK

/-! ### Appendix B Remarks 1–3 (`PropositionalGenFormula`) -/

namespace PropositionalGenFormula

/-! #### Remark 1: Functionally Incomplete Fragment `{¬, ↔}` -/

/-- Connective signature `{¬, ↔}` for Appendix B Remark 1. -/
inductive IffNegOp : Type
  | neg
  | iff
  deriving DecidableEq, Repr

/-- Arities for `IffNegOp` (`1, 2`). -/
@[reducible] def iffNegArity : IffNegOp → ℕ
  | .neg => 1
  | .iff => 2

/-- Definitional unfolding of `iffNegArity`. -/
theorem iffNegArity_def (c : IffNegOp) :
    iffNegArity c = match c with | .neg => 1 | .iff => 2 := by cases c <;> rfl

lemma iffNegArity_neg : iffNegArity .neg = 1 := rfl
lemma iffNegArity_iff : iffNegArity .iff = 2 := rfl

/-- Boolean truth functions for `{¬, ↔}`. -/
def iffNegTruthFun : (c : IffNegOp) → (Fin (iffNegArity c) → Bool) → Bool
  | .neg, a => !(a 0)
  | .iff, a => a 0 == a 1

/-- Definitional unfolding of `iffNegTruthFun`. -/
theorem iffNegTruthFun_def (c : IffNegOp) (a : Fin (iffNegArity c) → Bool) :
    iffNegTruthFun c a = match c, a with
      | .neg, a => !(a 0)
      | .iff, a => a 0 == a 1 := by cases c <;> rfl

@[simp, grind =] lemma iffNegTruthFun_neg (a : Fin 1 → Bool) :
    iffNegTruthFun .neg a = !(a 0) := rfl
@[simp, grind =] lemma iffNegTruthFun_iff (a : Fin 2 → Bool) :
    iffNegTruthFun .iff a = (a 0 == a 1) := rfl

/-- The `{¬, ↔}` fragment satisfies `AtomicOverlap` and `IsGentzenRegularFor`
for both connectives (`iffNegTruthFun`). -/
theorem iffNeg_atomicOverlap_and_gentzenRegular (P : Type*) :
    AtomicOverlap (classicalGenEntails iffNegTruthFun (P := P)) ∧
      ∀ c : IffNegOp,
        IsGentzenRegularFor (classicalGenEntails iffNegTruthFun (P := P)) c (iffNegTruthFun c) :=
  ⟨fun _ _ hΓ hΔ ↦ classicalGenEntails_atomic_iff iffNegTruthFun hΓ hΔ,
   fun c ↦ isGentzenRegularFor_classicalGenEntails iffNegTruthFun c⟩

private lemma xor4_even_of_iffNeg {P : Type*} (v00 v01 v10 v11 : P → Bool)
    (h : ∀ r : P, xor (xor (v00 r) (v01 r)) (xor (v10 r) (v11 r)) = false)
    (φ : PropositionalGenFormula IffNegOp iffNegArity P) :
    xor (xor (evalGenBool iffNegTruthFun v00 φ) (evalGenBool iffNegTruthFun v01 φ))
        (xor (evalGenBool iffNegTruthFun v10 φ) (evalGenBool iffNegTruthFun v11 φ)) = false := by
  induction φ with
  | atom r => exact h r
  | op c F ih =>
    cases c with
    | neg =>
      have h0 := ih 0
      simp only [evalGenBool_op, iffNegTruthFun_neg]
      revert h0
      cases evalGenBool iffNegTruthFun v00 (F 0) <;>
        cases evalGenBool iffNegTruthFun v01 (F 0) <;>
        cases evalGenBool iffNegTruthFun v10 (F 0) <;>
        cases evalGenBool iffNegTruthFun v11 (F 0) <;> exact (by decide)
    | iff =>
      have h0 := ih 0; have h1 := ih 1
      simp only [evalGenBool_op, iffNegTruthFun_iff]
      revert h0 h1
      cases evalGenBool iffNegTruthFun v00 (F 0) <;>
        cases evalGenBool iffNegTruthFun v01 (F 0) <;>
        cases evalGenBool iffNegTruthFun v10 (F 0) <;>
        cases evalGenBool iffNegTruthFun v11 (F 0) <;>
        cases evalGenBool iffNegTruthFun v00 (F 1) <;>
        cases evalGenBool iffNegTruthFun v01 (F 1) <;>
        cases evalGenBool iffNegTruthFun v10 (F 1) <;>
        cases evalGenBool iffNegTruthFun v11 (F 1) <;> exact (by decide)

/-- Remark 1: whenever `P` is nontrivial, the `{¬, ↔}` fragment is
functionally incomplete (no `{¬, ↔}`-formula expresses `p ∧ q`). -/
theorem not_exists_iffNeg_eval_eq_conj {P : Type*} [Nontrivial P] :
    ∃ p q : P, ¬∃ φ : PropositionalGenFormula IffNegOp iffNegArity P,
      ∀ v : P → Bool, evalGenBool iffNegTruthFun v φ = (v p && v q) := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  refine ⟨p, q, ?_⟩
  rintro ⟨φ, hφ⟩
  let v00 : P → Bool := fun _ ↦ false
  let v01 : P → Bool := fun r ↦ if r = q then true else false
  let v10 : P → Bool := fun r ↦ if r = p then true else false
  let v11 : P → Bool := fun r ↦ if r = p ∨ r = q then true else false
  have hv : ∀ r : P, xor (xor (v00 r) (v01 r)) (xor (v10 r) (v11 r)) = false := fun r ↦ by
    by_cases hrp : r = p <;> by_cases hrq : r = q
    · exact absurd (hrp.symm.trans hrq) hpq
    · subst hrp; simp [v00, v01, v10, v11, hpq]
    · subst hrq; simp [v00, v01, v10, v11, Ne.symm hpq]
    · simp [v00, v01, v10, v11, hrp, hrq]
  have h := xor4_even_of_iffNeg v00 v01 v10 v11 hv φ
  simp only [hφ, v00, v01, v10, v11, hpq, Ne.symm hpq] at h
  simp at h

/-! #### Remark 2: Connective Naming (`stdSwappedTruthFun`) -/

/-- Truth-function assignment swapping `.conj` and `.disj` interpretations on `StdOp`. -/
def stdSwappedTruthFun : (c : StdOp) → (Fin (stdArity c) → Bool) → Bool
  | .neg, a => !(a 0)
  | .conj, a => a 0 || a 1
  | .disj, a => a 0 && a 1

/-- Definitional unfolding of `stdSwappedTruthFun`. -/
theorem stdSwappedTruthFun_def (c : StdOp) (a : Fin (stdArity c) → Bool) :
    stdSwappedTruthFun c a = match c, a with
      | .neg, a => !(a 0)
      | .conj, a => a 0 || a 1
      | .disj, a => a 0 && a 1 := by cases c <;> rfl

@[simp, grind =] lemma stdSwappedTruthFun_neg (a : Fin 1 → Bool) :
    stdSwappedTruthFun .neg a = !(a 0) := rfl
@[simp, grind =] lemma stdSwappedTruthFun_conj (a : Fin 2 → Bool) :
    stdSwappedTruthFun .conj a = (a 0 || a 1) := rfl
@[simp, grind =] lemma stdSwappedTruthFun_disj (a : Fin 2 → Bool) :
    stdSwappedTruthFun .disj a = (a 0 && a 1) := rfl

/-- Remark 2 witness: `stdSwappedTruthFun` satisfies `AtomicOverlap` and `IsGentzenRegularFor`
for all connectives while giving `.conj` the disjunction premise **LK** rule. -/
theorem stdSwappedTruthFun_witness (P : Type*) :
    AtomicOverlap (classicalGenEntails stdSwappedTruthFun (P := P)) ∧
      (∀ c : StdOp, IsGentzenRegularFor
        (classicalGenEntails stdSwappedTruthFun (P := P)) c (stdSwappedTruthFun c)) ∧
      ∀ (Γ Δ : Set (PropositionalGenFormula StdOp stdArity P))
        (F : Fin 2 → PropositionalGenFormula StdOp stdArity P),
        classicalGenEntails stdSwappedTruthFun (insert (.op .conj F) Γ) Δ ↔
          classicalGenEntails stdSwappedTruthFun (insert (F 0) Γ) Δ ∧
            classicalGenEntails stdSwappedTruthFun (insert (F 1) Γ) Δ := by
  refine ⟨fun _ _ hΓ hΔ ↦ classicalGenEntails_atomic_iff stdSwappedTruthFun hΓ hΔ,
    fun c ↦ isGentzenRegularFor_classicalGenEntails stdSwappedTruthFun c, fun Γ Δ F ↦ ?_⟩
  simp only [classicalGenEntails_iff, Set.mem_insert_iff, forall_eq_or_imp, evalGenBool_op,
    stdSwappedTruthFun_conj, Bool.or_eq_true]
  exact ⟨fun h ↦ ⟨fun v ⟨h0, hΓ⟩ ↦ h v ⟨Or.inl h0, hΓ⟩, fun v ⟨h1, hΓ⟩ ↦ h v ⟨Or.inr h1, hΓ⟩⟩,
    fun ⟨h0, h1⟩ v ⟨hd, hΓ⟩ ↦ hd.elim (fun ha ↦ h0 v ⟨ha, hΓ⟩) (fun hb ↦ h1 v ⟨hb, hΓ⟩)⟩

/-- Remark 2: whenever `P` is nontrivial and `.op .conj` obeys the disjunction **LK** premise
rule under `classicalGenEntails g` on finite sequents, `g .conj` is Boolean disjunction. -/
theorem stdOp_conj_eq_or_of_swapped_lk {P : Type*} [Nontrivial P]
    {g : ∀ c : StdOp, (Fin (stdArity c) → Bool) → Bool}
    (hconj : ∀ (Γ Δ : Set (PropositionalGenFormula StdOp stdArity P))
      (F : Fin 2 → PropositionalGenFormula StdOp stdArity P),
      Γ.Finite → Δ.Finite →
      (classicalGenEntails g (insert (.op .conj F) Γ) Δ ↔
        classicalGenEntails g (insert (F 0) Γ) Δ ∧
          classicalGenEntails g (insert (F 1) Γ) Δ)) :
    ∀ a : Fin 2 → Bool, g .conj a = (a 0 || a 1) := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  let F : Fin 2 → PropositionalGenFormula StdOp stdArity P :=
    fun i ↦ if i = 0 then .atom p else .atom q
  let cF : PropositionalGenFormula StdOp stdArity P := .op .conj F
  have hrefl : classicalGenEntails g (insert cF ∅) {cF} :=
    fun v hv ↦ ⟨cF, Set.mem_singleton _, hv cF (Set.mem_insert _ _)⟩
  obtain ⟨hc0, hc1⟩ := (hconj ∅ {cF} F Set.finite_empty (Set.finite_singleton _)).mp hrefl
  have h10 : classicalGenEntails g (insert (F 0) ∅) {.atom p, .atom q} := fun v hv ↦
    ⟨.atom p, Set.mem_insert _ _, by simpa [F] using hv (F 0) (Set.mem_insert _ _)⟩
  have h11 : classicalGenEntails g (insert (F 1) ∅) {.atom p, .atom q} := fun v hv ↦
    ⟨.atom q, Set.mem_insert_of_mem _ (Set.mem_singleton _),
      by simpa [F] using hv (F 1) (Set.mem_insert _ _)⟩
  have hbot := (hconj ∅ {.atom p, .atom q} F Set.finite_empty
    ((Set.finite_singleton _).insert _)).mpr ⟨h10, h11⟩
  intro a
  let val : P → Bool := fun r ↦ if r = p then a 0 else a 1
  have ha_eq : (fun i : Fin 2 ↦ evalGenBool g val (F i)) = a := by
    funext i; fin_cases i <;> simp [F, val, hpq.symm]
  cases ha0 : a 0 <;> cases ha1 : a 1
  · refine Bool.eq_false_iff.mpr fun hg ↦ ?_
    obtain ⟨ψ, hψ, hval⟩ := hbot val fun φ hφ ↦ by
      rcases Set.mem_insert_iff.mp hφ with rfl | hm
      · rw [evalGenBool_op, ha_eq]; exact hg
      · exact False.elim hm
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ'
    · simp [val, ha0] at hval
    · rcases Set.mem_singleton_iff.mp hψ' with rfl
      simp [val, hpq.symm, ha1] at hval
  · obtain ⟨ψ, hψ, hval⟩ := hc1 val fun φ hφ ↦ by
      rcases Set.mem_insert_iff.mp hφ with rfl | hm
      · simp [F, val, hpq.symm, ha1]
      · exact False.elim hm
    rcases Set.mem_singleton_iff.mp hψ with rfl
    simp only [cF, evalGenBool_op, ha_eq] at hval
    simp [hval]
  · obtain ⟨ψ, hψ, hval⟩ := hc0 val fun φ hφ ↦ by
      rcases Set.mem_insert_iff.mp hφ with rfl | hm
      · simp [F, val, ha0]
      · exact False.elim hm
    rcases Set.mem_singleton_iff.mp hψ with rfl
    simp only [cF, evalGenBool_op, ha_eq] at hval
    simp [hval]
  · obtain ⟨ψ, hψ, hval⟩ := hc0 val fun φ hφ ↦ by
      rcases Set.mem_insert_iff.mp hφ with rfl | hm
      · simp [F, val, ha0]
      · exact False.elim hm
    rcases Set.mem_singleton_iff.mp hψ with rfl
    simp only [cF, evalGenBool_op, ha_eq] at hval
    simp [hval]

/-! #### Remark 3: Classical Structural Rules on Atoms from `AtomicOverlap` / `ListAtomicOverlap` -/

section AtomicStructural
variable {S : Type u} {arity : S → ℕ} {P : Type v}
variable {entails : Set (PropositionalGenFormula S arity P) →
  Set (PropositionalGenFormula S arity P) → Prop}

/-- Atomic Reflexivity from `AtomicOverlap`. -/
theorem atomic_refl_of_atomicOverlap (h : AtomicOverlap entails)
    {Γ Δ : Set (PropositionalGenFormula S arity P)}
    (hΓ : ∀ φ ∈ Γ, φ.IsAtomic) (hΔ : ∀ ψ ∈ Δ, ψ.IsAtomic)
    {φ : PropositionalGenFormula S arity P} (h1 : φ ∈ Γ) (h2 : φ ∈ Δ) :
    entails Γ Δ :=
  ((atomicOverlap_iff entails).mp h Γ Δ hΓ hΔ).mpr ⟨φ, h1, h2⟩

/-- Atomic Weakening from `AtomicOverlap`. -/
theorem atomic_weakening_of_atomicOverlap (h : AtomicOverlap entails)
    {Γ Γ' Δ Δ' : Set (PropositionalGenFormula S arity P)}
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
    (hΓ' : ∀ φ ∈ Γ', φ.IsAtomic) (hΔ' : ∀ ψ ∈ Δ', ψ.IsAtomic)
    (he : entails Γ Δ) : entails Γ' Δ' := by
  have haΓ : ∀ φ ∈ Γ, φ.IsAtomic := fun φ hφ ↦ hΓ' φ (hΓ hφ)
  have haΔ : ∀ ψ ∈ Δ, ψ.IsAtomic := fun ψ hψ ↦ hΔ' ψ (hΔ hψ)
  obtain ⟨χ, hχΓ, hχΔ⟩ := ((atomicOverlap_iff entails).mp h Γ Δ haΓ haΔ).mp he
  exact ((atomicOverlap_iff entails).mp h Γ' Δ' hΓ' hΔ').mpr ⟨χ, hΓ hχΓ, hΔ hχΔ⟩

/-- Atomic Cut (`Γ ⊢ Δ, φ` and `Γ', φ ⊢ Δ'` imply `Γ ∪ Γ' ⊢ Δ ∪ Δ'`) from `AtomicOverlap`. -/
theorem atomic_cut_of_atomicOverlap (h : AtomicOverlap entails)
    {Γ Γ' Δ Δ' : Set (PropositionalGenFormula S arity P)}
    {φ : PropositionalGenFormula S arity P} (hφ : φ.IsAtomic)
    (hΓ : ∀ χ ∈ Γ, χ.IsAtomic) (hΓ' : ∀ χ ∈ Γ', χ.IsAtomic)
    (hΔ : ∀ χ ∈ Δ, χ.IsAtomic) (hΔ' : ∀ χ ∈ Δ', χ.IsAtomic)
    (h1 : entails Γ (insert φ Δ)) (h2 : entails (insert φ Γ') Δ') :
    entails (Γ ∪ Γ') (Δ ∪ Δ') := by
  have h1i := ((atomicOverlap_iff entails).mp h Γ (insert φ Δ) hΓ
    (fun χ hχ ↦ (Set.mem_insert_iff.mp hχ).elim (fun e ↦ e ▸ hφ) (hΔ χ))).mp h1
  have h2i := ((atomicOverlap_iff entails).mp h (insert φ Γ') Δ'
    (fun χ hχ ↦ (Set.mem_insert_iff.mp hχ).elim (fun e ↦ e ▸ hφ) (hΓ' χ)) hΔ').mp h2
  refine ((atomicOverlap_iff entails).mp h (Γ ∪ Γ') (Δ ∪ Δ')
    (fun χ hχ ↦ hχ.elim (hΓ χ) (hΓ' χ)) (fun χ hχ ↦ hχ.elim (hΔ χ) (hΔ' χ))).mpr ?_
  obtain ⟨a, haΓ, haΔ⟩ := h1i
  rcases Set.mem_insert_iff.mp haΔ with ha_eq | haΔ'
  · obtain ⟨b, hbΓ', hbΔ'⟩ := h2i
    rcases Set.mem_insert_iff.mp hbΓ' with hb_eq | hbΓ''
    · exact ⟨a, Or.inl haΓ, Or.inr ((ha_eq.trans hb_eq.symm) ▸ hbΔ')⟩
    · exact ⟨b, Or.inr hbΓ'', Or.inr hbΔ'⟩
  · exact ⟨a, Or.inl haΓ, Or.inl haΔ'⟩

/-- Strong atomic reflexivity (overlap) on list-level sequents of atomic formulas. -/
def ListAtomicOverlap
    (rel : List (PropositionalGenFormula S arity P) →
      List (PropositionalGenFormula S arity P) → Prop) : Prop :=
  ∀ L₁ L₂, (∀ φ ∈ L₁, φ.IsAtomic) → (∀ ψ ∈ L₂, ψ.IsAtomic) → (rel L₁ L₂ ↔ ∃ x ∈ L₁, x ∈ L₂)

/-- Definitional characterization of `ListAtomicOverlap`. -/
@[simp, grind =] theorem listAtomicOverlap_iff
    (rel : List (PropositionalGenFormula S arity P) →
      List (PropositionalGenFormula S arity P) → Prop) :
    ListAtomicOverlap rel ↔
      ∀ L₁ L₂, (∀ φ ∈ L₁, φ.IsAtomic) → (∀ ψ ∈ L₂, ψ.IsAtomic) →
        (rel L₁ L₂ ↔ ∃ x ∈ L₁, x ∈ L₂) := Iff.rfl

/-- List-level sequent interpretation over `PropositionalGenFormula`. -/
def listEntails (entails : Set (PropositionalGenFormula S arity P) →
    Set (PropositionalGenFormula S arity P) → Prop)
    (L₁ L₂ : List (PropositionalGenFormula S arity P)) : Prop :=
  entails {x | x ∈ L₁} {y | y ∈ L₂}

/-- Definitional characterization of `listEntails`. -/
@[simp, grind =] theorem listEntails_iff
    (entails : Set (PropositionalGenFormula S arity P) →
      Set (PropositionalGenFormula S arity P) → Prop)
    (L₁ L₂ : List (PropositionalGenFormula S arity P)) :
    listEntails entails L₁ L₂ ↔ entails {x | x ∈ L₁} {y | y ∈ L₂} := Iff.rfl

/-- Any set sequent relation satisfying `AtomicOverlap` induces `ListAtomicOverlap` on
`listEntails entails`. -/
theorem listAtomicOverlap_listEntails_of_atomicOverlap (h : AtomicOverlap entails) :
    ListAtomicOverlap (listEntails entails) := by
  intro L₁ L₂ hL₁ hL₂
  rw [listEntails_iff, (atomicOverlap_iff entails).mp h {x | x ∈ L₁} {y | y ∈ L₂}
    (fun φ hφ ↦ hL₁ φ hφ) (fun ψ hψ ↦ hL₂ ψ hψ)]
  rfl

/-- Atomic `List` Exchange from `ListAtomicOverlap`. -/
theorem atomic_list_exchange_of_listAtomicOverlap
    {rel : List (PropositionalGenFormula S arity P) →
      List (PropositionalGenFormula S arity P) → Prop}
    (h : ListAtomicOverlap rel)
    {L₁ L₁' L₂ L₂' : List (PropositionalGenFormula S arity P)}
    (hL₁ : ∀ φ ∈ L₁, φ.IsAtomic) (hL₂ : ∀ ψ ∈ L₂, ψ.IsAtomic)
    (p1 : L₁.Perm L₁') (p2 : L₂.Perm L₂') :
    rel L₁ L₂ ↔ rel L₁' L₂' := by
  have hL₁' : ∀ φ ∈ L₁', φ.IsAtomic := fun φ hφ ↦ hL₁ φ (p1.mem_iff.mpr hφ)
  have hL₂' : ∀ ψ ∈ L₂', ψ.IsAtomic := fun ψ hψ ↦ hL₂ ψ (p2.mem_iff.mpr hψ)
  rw [(listAtomicOverlap_iff rel).mp h L₁ L₂ hL₁ hL₂,
    (listAtomicOverlap_iff rel).mp h L₁' L₂' hL₁' hL₂']
  exact ⟨fun ⟨x, hx1, hx2⟩ ↦ ⟨x, p1.mem_iff.mp hx1, p2.mem_iff.mp hx2⟩,
    fun ⟨x, hx1, hx2⟩ ↦ ⟨x, p1.mem_iff.mpr hx1, p2.mem_iff.mpr hx2⟩⟩

/-- Atomic `List` Contraction (left and right) from `ListAtomicOverlap`. -/
theorem atomic_list_contraction_of_listAtomicOverlap
    {rel : List (PropositionalGenFormula S arity P) →
      List (PropositionalGenFormula S arity P) → Prop}
    (h : ListAtomicOverlap rel)
    {a : PropositionalGenFormula S arity P} (ha : a.IsAtomic)
    {L₁ L₂ : List (PropositionalGenFormula S arity P)}
    (hL₁ : ∀ φ ∈ L₁, φ.IsAtomic) (hL₂ : ∀ ψ ∈ L₂, ψ.IsAtomic) :
    (rel (a :: a :: L₁) L₂ ↔ rel (a :: L₁) L₂) ∧
    (rel L₁ (a :: a :: L₂) ↔ rel L₁ (a :: L₂)) := by
  have h1 : ∀ φ ∈ a :: L₁, φ.IsAtomic := fun φ hφ ↦
    (List.mem_cons.mp hφ).elim (fun e ↦ e ▸ ha) (hL₁ φ)
  have h11 : ∀ φ ∈ a :: a :: L₁, φ.IsAtomic := fun φ hφ ↦
    (List.mem_cons.mp hφ).elim (fun e ↦ e ▸ ha) (h1 φ)
  have h2 : ∀ ψ ∈ a :: L₂, ψ.IsAtomic := fun ψ hψ ↦
    (List.mem_cons.mp hψ).elim (fun e ↦ e ▸ ha) (hL₂ ψ)
  have h22 : ∀ ψ ∈ a :: a :: L₂, ψ.IsAtomic := fun ψ hψ ↦
    (List.mem_cons.mp hψ).elim (fun e ↦ e ▸ ha) (h2 ψ)
  rw [(listAtomicOverlap_iff rel).mp h (a :: a :: L₁) L₂ h11 hL₂,
    (listAtomicOverlap_iff rel).mp h (a :: L₁) L₂ h1 hL₂,
    (listAtomicOverlap_iff rel).mp h L₁ (a :: a :: L₂) hL₁ h22,
    (listAtomicOverlap_iff rel).mp h L₁ (a :: L₂) hL₁ h2]
  simp [List.mem_cons]

end AtomicStructural

end PropositionalGenFormula

end Papers.arxiv_2312_16035
