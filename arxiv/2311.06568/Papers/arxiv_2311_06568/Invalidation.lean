module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaave Lajevardi, Saeed Salehi, "On a
   fallacy concerning I-am-unprovable sentences: what to take home from Goedel's introduction",
   arXiv:2311.06568, https://arxiv.org/abs/2311.06568v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kaave Lajevardi and Saeed Salehi,
"On a fallacy concerning I-am-unprovable sentences: what to take home from Gödel's
introduction", arXiv:2311.06568 (v1), https://arxiv.org/abs/2311.06568v1. Original paper
copyright (c) 2023 Kaave Lajevardi and Saeed Salehi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06568.Defs

/-!
# Invalidation of the `(1)-(2)-(3)` and `(1')-(2')-(3')` Self-Reference Schemes

This module formalizes Section 3 and Subsection 3.1
of Kaave Lajevardi and Saeed Salehi, *On a fallacy concerning I-am-unprovable sentences: what to
take home from Gödel's introduction* (`arXiv:2311.06568v1`):

1. **Step 1 (`(*)` and `(**)`)**: for any extension `T ⊇ robinsonQ` proving a sentence `φ` that is
   false in `ℕ`, and for any unary formula `Δ`, diagonalizing `φ ⇔ Δ` over `robinsonQ` produces a
   sentence `ψ` satisfying `SaysAboutSelf T ψ Δ` (`(*)`) and
   `ℕ ⊨ (ψ ⇔ ∼(substNumeral Δ (encodeSentence ψ)))` (`(**)`).
2. **One-Breath Disjunctive Invalidation (Footnote 7)**: Step 1 alone shows that for every unary
   `Δ`, `ψ` counterexamples either `(1)-(2)-(3)` or `(1')-(2')-(3')`.
3. **Step 2 (Three Concrete Counterexamples to `(1)-(2)-(3)`)**:
   - Tautological `Δ(x) := (x =' x)` over any unsound `T ⊇ robinsonQ`.
   - Provability `Δ₁(x) := P.provSigma1Formula` via Löb's theorem for any unsound `P` extending
     `peanoTheory`.
   - Unprovability `Δ₂(x) := ∼P.provSigma1Formula` via Gödel's First Incompleteness argument for
     any consistent unsound `P` whose theory entails `robinsonQ`.
4. **Digression (Invalidation of `(1')-(2')-(3')`)**: for any unsound `P` whose theory entails
   `robinsonQ` with `P.theory ⊨ᵇ φ` and `¬ (ℕ ⊨ φ)`, taking `ψ := ∼φ` and the consistency-with
   predicate `consistentWithFormula P` (`¬Pr_T(#¬x)`) gives `SaysAboutSelf P.theory ψ Δ` and
   `ℕ ⊨ ψ` while `¬ (ℕ ⊨ substNumeral Δ (encodeSentence ψ))`.
5. **Intended-Domain Instantiation on `PA + ¬Con(PA)`**: non-vacuous concrete presentation
   `paAddNotConPresentation` satisfying all hypotheses of Steps 1–2 and Subsection 3.1.

## Main declarations

- `Papers.arxiv_2311_06568.exists_saysAboutSelf_and_iff_not_of_unsound`:
  Step 1 (`(*)` and `(**)`).
- `Papers.arxiv_2311_06568.invalidation_scheme123_or_scheme123Prime`: one-breath disjunctive
  invalidation of `(1)-(2)-(3)` or `(1')-(2')-(3')` (Section 3.1 Footnote 7).
- `Papers.arxiv_2311_06568.exists_counterexample_scheme123_tautological`,
  `Papers.arxiv_2311_06568.exists_counterexample_scheme123_provable`,
  `Papers.arxiv_2311_06568.exists_counterexample_scheme123_unprovable`:
  Step 2 counterexamples (`x = x`, `Pr_T`, `¬Pr_T`).
- `Papers.arxiv_2311_06568.consistentWithFormula`,
  `Papers.arxiv_2311_06568.consistentWithFormula_def`,
  `Papers.arxiv_2311_06568.realize_consistentWithFormula_nat_iff`,
  `Papers.arxiv_2311_06568.exists_counterexample_scheme123Prime`:
  Subsection 3.1 explicit invalidation of `(1')-(2')-(3')` via `¬Pr_T(#¬x)`.
- `Papers.arxiv_2311_06568.paAddNotConPresentation`,
  `Papers.arxiv_2311_06568.paAddNotConPresentation_def`,
  `Papers.arxiv_2311_06568.paAddNotCon_counterexamples_scheme123_and_scheme123Prime`:
  concrete non-vacuous instantiation on `PA + ¬Con(PA)`.

## Source correspondence

- Specification file: `main.tex`
- Section 3 (Step 1 & Step 2): `exists_saysAboutSelf_and_iff_not_of_unsound`,
  `exists_counterexample_scheme123_tautological`,
  `exists_counterexample_scheme123_provable`,
  `exists_counterexample_scheme123_unprovable`,
  `paAddNotCon_counterexamples_scheme123_and_scheme123Prime`.
- Subsection 3.1 & Footnote 7:
  `invalidation_scheme123_or_scheme123Prime`,
  `consistentWithFormula`,
  `exists_counterexample_scheme123Prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06568

open FirstOrder FirstOrder.Arithmetic
open FirstOrder.Language (Theory Sentence Formula Term LHom Constants BoundedFormula)
open FirstOrder.Language.Structure FirstOrder.Language.BoundedFormula
open PaperLib.FirstOrder.Language.BoundedFormula (weakenLast realize_weakenLast)
open PaperLib.FirstOrder.Language.Theory
  (IsSyntacticallyConsistent isSyntacticallyConsistent_iff_isSatisfiable)

/-! ### 1. Step 1: General Diagonal Construction `(*)` and `(**)` -/

private lemma realize_substNumeral_weakenLast_iff {M : Type*} [Language.arithmetic.Structure M]
    (φ : Language.arithmetic.Sentence) (Δ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ) :
    (M ⊨ substNumeral (weakenLast φ ⇔ Δ) n) ↔ ((M ⊨ φ) ↔ (M ⊨ substNumeral Δ n)) := by
  rw [realize_substNumeral_evalNumeral_iff, realize_substNumeral_evalNumeral_iff]
  simp only [BoundedFormula.realize_iff, realize_weakenLast]
  refine iff_congr ?_ Iff.rfl
  rw [Sentence.Realize, Formula.Realize]
  exact iff_of_eq (by convert rfl)

/-- **Section 3 Step 1 (`(*)` and `(**)`)**: if `robinsonQ ⊆ T`, `T ⊨ᵇ φ`, and `¬ (ℕ ⊨ φ)`, then
for every unary formula `Δ` there exists a sentence `ψ` such that `SaysAboutSelf T ψ Δ` (`(*)`) and
`ℕ ⊨ (ψ ⇔ ∼(substNumeral Δ (encodeSentence ψ)))` (`(**)`). -/
theorem exists_saysAboutSelf_and_iff_not_of_unsound {T : Language.arithmetic.Theory}
    (hsub : robinsonQ ⊆ T) {φ : Language.arithmetic.Sentence} (hprov : T ⊨ᵇ φ)
    (hfalse : ¬ (ℕ ⊨ φ)) (Δ : Language.arithmetic.BoundedFormula Empty 1) :
    ∃ ψ : Language.arithmetic.Sentence,
      SaysAboutSelf T ψ Δ ∧ (ℕ ⊨ (ψ ⇔ ∼(substNumeral Δ (encodeSentence ψ)))) := by
  let θ : Language.arithmetic.BoundedFormula Empty 1 := weakenLast φ ⇔ Δ
  obtain ⟨ψ, hQ⟩ := exists_robinsonQ_diagonal_fixedPoint θ
  refine ⟨ψ, ?_, ?_⟩
  · rw [saysAboutSelf_iff]
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    have _ : M ⊨ robinsonQ := (M.is_model).mono hsub
    have hm := hQ.realize_sentence M
    rw [Sentence.realize_iff, realize_substNumeral_weakenLast_iff] at hm
    have hMφ : M ⊨ φ := hprov.realize_sentence M
    rw [Sentence.realize_iff]
    exact hm.trans ⟨fun h ↦ h.mp hMφ, fun h ↦ ⟨fun _ ↦ h, fun _ ↦ hMφ⟩⟩
  · have hnat := hQ.realize_sentence ℕ
    rw [Sentence.realize_iff, realize_substNumeral_weakenLast_iff] at hnat
    rw [Sentence.realize_iff, Sentence.realize_not]
    exact hnat.trans ⟨fun h hc ↦ hfalse (h.mpr hc),
      fun hnc ↦ ⟨fun hc ↦ False.elim (hfalse hc), fun hc ↦ False.elim (hnc hc)⟩⟩

/-- **One-Breath Disjunctive Invalidation (Section 3.1 Footnote 7)**: for any `T ⊇ robinsonQ`
proving a false sentence `φ` and any unary formula `Δ`, Step 1 produces a sentence `ψ` with
`SaysAboutSelf T ψ Δ` that invalidates either `(1)-(2)-(3)` or `(1')-(2')-(3')`. -/
theorem invalidation_scheme123_or_scheme123Prime {T : Language.arithmetic.Theory}
    (hsub : robinsonQ ⊆ T) {φ : Language.arithmetic.Sentence} (hprov : T ⊨ᵇ φ)
    (hfalse : ¬ (ℕ ⊨ φ)) (Δ : Language.arithmetic.BoundedFormula Empty 1) :
    ∃ ψ : Language.arithmetic.Sentence, SaysAboutSelf T ψ Δ ∧
      (((ℕ ⊨ substNumeral Δ (encodeSentence ψ)) ∧ ¬ (ℕ ⊨ ψ)) ∨
       ((ℕ ⊨ ψ) ∧ ¬ (ℕ ⊨ substNumeral Δ (encodeSentence ψ)))) := by
  obtain ⟨ψ, hsays, hnat⟩ := exists_saysAboutSelf_and_iff_not_of_unsound hsub hprov hfalse Δ
  rw [Sentence.realize_iff, Sentence.realize_not] at hnat
  refine ⟨ψ, hsays, ?_⟩
  by_cases hΔ : ℕ ⊨ substNumeral Δ (encodeSentence ψ)
  · exact Or.inl ⟨hΔ, fun hψ ↦ (hnat.mp hψ) hΔ⟩
  · exact Or.inr ⟨hnat.mpr hΔ, hΔ⟩

/-! ### 2. Step 2: Concrete Counterexamples (`x = x`, `Pr_T`, and `¬Pr_T`) -/

/-- **Step 2 (Tautological Predicate `x = x`)**: for any `T ⊇ robinsonQ` proving a false sentence
`φ`, taking `Δ := (&0 =' &0)` yields a false sentence `ψ` saying in `T` that `ψ = ψ` while `ℕ`
satisfies `substNumeral (&0 =' &0) (encodeSentence ψ)`. -/
theorem exists_counterexample_scheme123_tautological {T : Language.arithmetic.Theory}
    (hsub : robinsonQ ⊆ T) {φ : Language.arithmetic.Sentence} (hprov : T ⊨ᵇ φ)
    (hfalse : ¬ (ℕ ⊨ φ)) :
    ∃ ψ : Language.arithmetic.Sentence,
      SaysAboutSelf T ψ ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' &0) ∧
      (ℕ ⊨ substNumeral ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' &0)
        (encodeSentence ψ)) ∧
      ¬ (ℕ ⊨ ψ) := by
  let Δ : Language.arithmetic.BoundedFormula Empty 1 := (&0 =' &0)
  obtain ⟨ψ, hsays, hnat⟩ := exists_saysAboutSelf_and_iff_not_of_unsound hsub hprov hfalse Δ
  have hΔ : ℕ ⊨ substNumeral Δ (encodeSentence ψ) := by
    rw [realize_substNumeral_nat_iff]
    simp [Δ]
  rw [Sentence.realize_iff, Sentence.realize_not] at hnat
  exact ⟨ψ, hsays, hΔ, fun hψ ↦ (hnat.mp hψ) hΔ⟩

private lemma union_robinsonQ_models_iff {T : Language.arithmetic.Theory}
    (hQ : ∀ σ ∈ robinsonQ, T ⊨ᵇ σ) {τ : Language.arithmetic.Sentence} :
    ((robinsonQ ∪ T) ⊨ᵇ τ) ↔ (T ⊨ᵇ τ) := by
  simp only [Theory.models_sentence_iff]
  constructor
  · intro h M
    have hMP : ↑M ⊨ T := M.is_model
    have hMQ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
      (hQ σ hσ).realize_sentence M
    have _ : ↑M ⊨ (robinsonQ ∪ T) := Theory.model_union_iff.mpr ⟨hMQ, hMP⟩
    exact h (Theory.ModelType.of (robinsonQ ∪ T) ↑M)
  · intro h M
    have _ : ↑M ⊨ T := (M.is_model).mono Set.subset_union_right
    exact h (Theory.ModelType.of T ↑M)

/-- **Step 2 (Provability Predicate `Pr_T`, via Löb's Theorem)**: for any arithmetically presented
theory `P` extending `peanoTheory` (`peanoTheory ⊆ P.theory` and
`peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)`) that proves a false sentence `φ`, there
exists a sentence `ψ₁` saying about itself in `P.theory` that it is `P`-provable
(`SaysAboutSelf P.theory ψ₁ P.provSigma1Formula`), which is indeed `P`-provable (`ℕ` models
`substNumeral P.provSigma1Formula (encodeSentence ψ₁)`), yet is false (`¬ (ℕ ⊨ ψ₁)`). -/
theorem exists_counterexample_scheme123_provable {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula))
    {φ : Language.arithmetic.Sentence} (hprov : P.theory ⊨ᵇ φ) (hfalse : ¬ (ℕ ⊨ φ)) :
    ∃ ψ₁ : Language.arithmetic.Sentence,
      SaysAboutSelf P.theory ψ₁ P.provSigma1Formula ∧
      (ℕ ⊨ substNumeral P.provSigma1Formula (encodeSentence ψ₁)) ∧
      ¬ (ℕ ⊨ ψ₁) := by
  have hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ := fun σ hσ ↦
    Theory.models_sentence_iff.mpr fun M ↦ by
      have hMPA : ↑M ⊨ peanoTheory := (M.is_model).mono hsub
      have hMpaMinus : ↑M ⊨ paMinusTheory := hMPA.mono paMinusTheory_subset_peanoTheory
      have _ : ↑M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
      exact Theory.realize_sentence_of_mem robinsonQ hσ
  obtain ⟨ψ₁, hsays', hnat⟩ := exists_saysAboutSelf_and_iff_not_of_unsound
    (T := robinsonQ ∪ P.theory) Set.subset_union_left
    ((union_robinsonQ_models_iff hQ).mpr hprov) hfalse P.provSigma1Formula
  have hsays : SaysAboutSelf P.theory ψ₁ P.provSigma1Formula := by
    rw [saysAboutSelf_iff] at hsays' ⊢
    exact (union_robinsonQ_models_iff hQ).mp hsays'
  have himp : P.theory ⊨ᵇ (substNumeral P.provSigma1Formula (encodeSentence ψ₁) ⟹ ψ₁) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      have hm := (saysAboutSelf_iff.mp hsays).realize_sentence M
      rw [Sentence.realize_iff] at hm
      rw [Sentence.realize_imp]
      exact hm.mpr
  have hPψ₁ : P.theory ⊨ᵇ ψ₁ := P.models_of_models_provSigma1Formula_imp hsub hPA himp
  have hΔ₁ : ℕ ⊨ substNumeral P.provSigma1Formula (encodeSentence ψ₁) := by
    rw [realize_substNumeral_nat_iff, P.realize_provSigma1Formula_iff_models]
    exact hPψ₁
  rw [Sentence.realize_iff, Sentence.realize_not] at hnat
  exact ⟨ψ₁, hsays, hΔ₁, fun hψ₁ ↦ (hnat.mp hψ₁) hΔ₁⟩

/-- **Step 2 (Unprovability Predicate `¬Pr_T`, via Gödel's First Incompleteness Argument)**: for
any consistent (`P.theory.IsSyntacticallyConsistent`) arithmetically presented theory `P` whose
models satisfy `robinsonQ` (`∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ`, in particular whenever
`robinsonQ ⊆ P.theory` or `peanoTheory ⊆ P.theory`) and that proves a false sentence `φ`, there
exists a Gödelian sentence `ψ₂` saying about itself in `P.theory` that it is `P`-unprovable
(`SaysAboutSelf P.theory ψ₂ (∼P.provSigma1Formula)` and `IsGodelianSentence P ψ₂`), which is indeed
`P`-unprovable (`ℕ` models `substNumeral (∼P.provSigma1Formula) (encodeSentence ψ₂)`), yet is false
(`¬ (ℕ ⊨ ψ₂)`). -/
theorem exists_counterexample_scheme123_unprovable {P : ArithTheoryPresentation}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ) (hcons : IsSyntacticallyConsistent P.theory)
    {φ : Language.arithmetic.Sentence} (hprov : P.theory ⊨ᵇ φ) (hfalse : ¬ (ℕ ⊨ φ)) :
    ∃ ψ₂ : Language.arithmetic.Sentence,
      IsGodelianSentence P ψ₂ ∧
      SaysAboutSelf P.theory ψ₂ (∼P.provSigma1Formula) ∧
      (ℕ ⊨ substNumeral (∼P.provSigma1Formula) (encodeSentence ψ₂)) ∧
      ¬ (ℕ ⊨ ψ₂) := by
  obtain ⟨ψ₂, hsays', hnat⟩ := exists_saysAboutSelf_and_iff_not_of_unsound
    (T := robinsonQ ∪ P.theory) Set.subset_union_left
    ((union_robinsonQ_models_iff hQ).mpr hprov) hfalse (∼P.provSigma1Formula)
  have hsays : SaysAboutSelf P.theory ψ₂ (∼P.provSigma1Formula) := by
    rw [saysAboutSelf_iff] at hsays' ⊢
    exact (union_robinsonQ_models_iff hQ).mp hsays'
  have hgodel : IsGodelianSentence P ψ₂ := isGodelianSentence_iff_saysAboutSelf.mpr hsays
  have hunprov : ¬ (P.theory ⊨ᵇ ψ₂) := fun hmod ↦ by
    have hq := P.models_robinsonQ_provSigma1Formula_of_models hmod
    obtain ⟨M⟩ := isSyntacticallyConsistent_iff_isSatisfiable.mp hcons
    have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
      (hQ σ hσ).realize_sentence M
    have hMprov : ↑M ⊨ substNumeral P.provSigma1Formula (encodeSentence ψ₂) :=
      hq.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
    have hMiff := (isGodelianSentence_iff.mp hgodel).realize_sentence M
    rw [Sentence.realize_iff, Sentence.realize_not] at hMiff
    exact (hMiff.mp (hmod.realize_sentence M)) hMprov
  have hΔ₂ : ℕ ⊨ substNumeral (∼P.provSigma1Formula) (encodeSentence ψ₂) := by
    rw [realize_substNumeral_nat_iff, BoundedFormula.realize_not,
      P.realize_provSigma1Formula_iff_models]
    exact hunprov
  rw [Sentence.realize_iff, Sentence.realize_not] at hnat
  exact ⟨ψ₂, hgodel, hsays, hΔ₂, fun hψ₂ ↦ (hnat.mp hψ₂) hΔ₂⟩

/-! ### 3. Subsection 3.1: Explicit Invalidation of `(1')-(2')-(3')` via `¬Pr_T(#¬x)` -/

/-- Unary formula `¬Pr_P(#¬x)` (`consistentWithFormula P`) expressing that the negation of the
sentence with code `x` is not `P`-provable (i.e., the sentence is consistent with `P`). -/
@[nolint defsWithUnderscore]
noncomputable def consistentWithFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∼(∃' (negCodeFormula.substBound ![&0, &1] ⊓ P.provSigma1Formula.substBound ![&1]))

/-- Definitional equation unfolding `consistentWithFormula`. -/
theorem consistentWithFormula_def (P : ArithTheoryPresentation) :
    consistentWithFormula P =
      ∼(∃' (negCodeFormula.substBound ![&0, &1] ⊓ P.provSigma1Formula.substBound ![&1])) := by
  rfl

/-- Over `ℕ`, `consistentWithFormula P` at `encodeSentence σ` holds iff `(insert σ P.theory)` is
syntactically consistent (equivalently `¬ (P.theory ⊨ᵇ ∼σ)`). -/
@[simp, grind =]
theorem realize_consistentWithFormula_nat_iff (P : ArithTheoryPresentation)
    (σ : Language.arithmetic.Sentence) :
    (consistentWithFormula P).Realize Empty.elim ![encodeSentence σ] ↔ ¬ (P.theory ⊨ᵇ ∼σ) := by
  simp only [consistentWithFormula, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_substBound]
  refine not_congr ?_
  have h1 : ∀ y : ℕ,
      (fun i : Fin 2 ↦ (![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)), &1] i).realize
        (Sum.elim Empty.elim (Fin.snoc ![encodeSentence σ] y))) = ![encodeSentence σ, y] :=
    fun _ ↦ by ext i; fin_cases i <;> simp
  have h2 : ∀ y : ℕ,
      (fun i : Fin 1 ↦ (![(&1 : Language.arithmetic.Term (Empty ⊕ Fin 2))] i).realize
        (Sum.elim Empty.elim (Fin.snoc ![encodeSentence σ] y))) = ![y] :=
    fun _ ↦ by ext i; fin_cases i; simp
  simp_rw [h1, h2, realize_negCodeFormula_iff, ← negCode_def]
  have hneg : negCode (encodeSentence σ) = encodeSentence (∼σ) := by
    rw [encodeSentence_def, negCode_encodeBoundedFormula, ← encodeSentence_def]
  rw [hneg]
  exact ⟨fun ⟨_, rfl, hp⟩ ↦ (P.realize_provSigma1Formula_iff_models (∼σ)).mp hp,
    fun h ↦ ⟨encodeSentence (∼σ), rfl, (P.realize_provSigma1Formula_iff_models (∼σ)).mpr h⟩⟩

/-- **Subsection 3.1 Explicit Invalidation of `(1')-(2')-(3')`**: if `P.theory` entails
`robinsonQ` (`∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ`), `P.theory ⊨ᵇ φ`, and `¬ (ℕ ⊨ φ)`, then `ψ := ∼φ`
satisfies `SaysAboutSelf P.theory ψ (consistentWithFormula P)` and `ℕ ⊨ ψ`, yet
`¬ (ℕ ⊨ substNumeral (consistentWithFormula P) (encodeSentence ψ))`. -/
theorem exists_counterexample_scheme123Prime {P : ArithTheoryPresentation}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ) {φ : Language.arithmetic.Sentence}
    (hprov : P.theory ⊨ᵇ φ) (hfalse : ¬ (ℕ ⊨ φ)) :
    let ψ := ∼φ
    SaysAboutSelf P.theory ψ (consistentWithFormula P) ∧
      (ℕ ⊨ ψ) ∧
      ¬ (ℕ ⊨ substNumeral (consistentWithFormula P) (encodeSentence ψ)) := by
  intro ψ
  have hprov_neg : P.theory ⊨ᵇ ∼ψ := Theory.models_sentence_iff.mpr fun M ↦ by
    simp only [ψ, Sentence.realize_not, not_not]
    exact hprov.realize_sentence M
  have hq_prov : robinsonQ ⊨ᵇ substNumeral P.provSigma1Formula (encodeSentence (∼ψ)) :=
    P.models_robinsonQ_provSigma1Formula_of_models hprov_neg
  have hnat_negCode :
      negCodeFormula.Realize Empty.elim ![encodeSentence ψ, encodeSentence (∼ψ)] := by
    rw [realize_negCodeFormula_iff, ← negCode_def, encodeSentence_def,
      negCode_encodeBoundedFormula, ← encodeSentence_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [saysAboutSelf_iff]
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
      (hQ σ hσ).realize_sentence M
    have _ : ↑M ⊨ theoryR := models_theoryR_of_models_robinsonQ ↑M
    have hMφ : M ⊨ φ := hprov.realize_sentence M
    have hMnψ : ¬ (M ⊨ ψ) := by simpa [ψ, Sentence.realize_not] using hMφ
    have hMprov :
        P.provSigma1Formula.Realize Empty.elim ![evalNumeral (↑M) (encodeSentence (∼ψ))] := by
      have hm : ↑M ⊨ substNumeral P.provSigma1Formula (encodeSentence (∼ψ)) :=
        hq_prov.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
      exact (realize_substNumeral_evalNumeral_iff _ _).mp hm
    have hMnc : negCodeFormula.Realize Empty.elim
        ![evalNumeral (↑M) (encodeSentence ψ), evalNumeral (↑M) (encodeSentence (∼ψ))] := by
      have hM := (realize_isOrderDelta0_evalNumeral_iff (M := ↑M) isOrderDelta0_negCodeFormula
        ![encodeSentence ψ, encodeSentence (∼ψ)]).mpr hnat_negCode
      convert hM using 1
      ext i; fin_cases i <;> rfl
    have hMnΔ : ¬ (M ⊨ substNumeral (consistentWithFormula P) (encodeSentence ψ)) := by
      rw [realize_substNumeral_evalNumeral_iff]
      simp only [consistentWithFormula, BoundedFormula.realize_not, not_not,
        BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_substBound]
      refine ⟨evalNumeral (↑M) (encodeSentence (∼ψ)), ?_, ?_⟩
      · convert hMnc using 1
        ext i; fin_cases i <;> simp
      · convert hMprov using 1
        ext i; fin_cases i; simp
    rw [Sentence.realize_iff]
    exact ⟨fun hc ↦ False.elim (hMnψ hc), fun hc ↦ False.elim (hMnΔ hc)⟩
  · simpa [ψ, Sentence.realize_not] using hfalse
  · rw [realize_substNumeral_nat_iff, realize_consistentWithFormula_nat_iff, not_not]
    exact hprov_neg

/-! ### 4. Concrete Non-Vacuous Instantiation on `PA + ¬Con(PA)` -/

/-- Canonical arithmetical presentation of the consistent, unsound theory `PA + ¬Con(PA)`
(Section 3 Footnote 4). -/
@[nolint defsWithUnderscore]
noncomputable def paAddNotConPresentation : ArithTheoryPresentation :=
  peanoPresentation.addSentence (∼peanoPresentation.conSentence)

/-- Definitional equation unfolding `paAddNotConPresentation`. -/
theorem paAddNotConPresentation_def :
    paAddNotConPresentation = peanoPresentation.addSentence (∼peanoPresentation.conSentence) := by
  rfl

/-- **Non-Vacuity of Section 3 & Subsection 3.1 on `PA + ¬Con(PA)`**: `paAddNotConPresentation` is
syntactically consistent, extends `peanoTheory` (hence entails `robinsonQ`), proves the false
sentence `∼peanoPresentation.conSentence`, and simultaneously admits concrete counterexamples to
both `(1)-(2)-(3)` (for `x = x`, `Pr_T`, and `¬Pr_T`) and `(1')-(2')-(3')` (for `¬Pr_T(#¬x)`). -/
theorem paAddNotCon_counterexamples_scheme123_and_scheme123Prime :
    IsSyntacticallyConsistent paAddNotConPresentation.theory ∧
    (∃ ψ₀ : Language.arithmetic.Sentence,
      SaysAboutSelf paAddNotConPresentation.theory ψ₀
        ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' &0) ∧
      (ℕ ⊨ substNumeral ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' &0)
        (encodeSentence ψ₀)) ∧
      ¬ (ℕ ⊨ ψ₀)) ∧
    (∃ ψ₁ : Language.arithmetic.Sentence,
      SaysAboutSelf paAddNotConPresentation.theory ψ₁ paAddNotConPresentation.provSigma1Formula ∧
      (ℕ ⊨ substNumeral paAddNotConPresentation.provSigma1Formula (encodeSentence ψ₁)) ∧
      ¬ (ℕ ⊨ ψ₁)) ∧
    (∃ ψ₂ : Language.arithmetic.Sentence,
      IsGodelianSentence paAddNotConPresentation ψ₂ ∧
      (ℕ ⊨ substNumeral (∼paAddNotConPresentation.provSigma1Formula) (encodeSentence ψ₂)) ∧
      ¬ (ℕ ⊨ ψ₂)) ∧
    (∃ ψ' : Language.arithmetic.Sentence,
      SaysAboutSelf paAddNotConPresentation.theory ψ'
        (consistentWithFormula paAddNotConPresentation) ∧
      (ℕ ⊨ ψ') ∧
      ¬ (ℕ ⊨ substNumeral (consistentWithFormula paAddNotConPresentation)
        (encodeSentence ψ'))) := by
  let T₀ : Language.arithmetic.Theory := insert (∼peanoPresentation.conSentence) peanoTheory
  have hth : paAddNotConPresentation.theory = T₀ := by
    rw [paAddNotConPresentation_def, peanoPresentation.addSentence_def]
    simp [T₀, peanoPresentation_def]
  have hcons : IsSyntacticallyConsistent paAddNotConPresentation.theory := by
    rw [hth, isSyntacticallyConsistent_iff_isSatisfiable]
    exact isSatisfiable_insert_not_conSentence_peanoTheory
  have hsubPA : peanoTheory ⊆ paAddNotConPresentation.theory := by
    rw [hth]; exact Set.subset_insert _ _
  have hQ : ∀ σ ∈ robinsonQ, paAddNotConPresentation.theory ⊨ᵇ σ := fun σ hσ ↦
    Theory.models_sentence_iff.mpr fun M ↦ by
      have hMPA : ↑M ⊨ peanoTheory := (M.is_model).mono hsubPA
      have hMpaMinus : ↑M ⊨ paMinusTheory := hMPA.mono paMinusTheory_subset_peanoTheory
      have _ : ↑M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
      exact Theory.realize_sentence_of_mem robinsonQ hσ
  have hPAax : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ paAddNotConPresentation.axiomFormula) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      rw [ArithTheoryPresentation.realize_all1_M]; intro x
      rw [paAddNotConPresentation_def, peanoPresentation.addSentence_def, peanoPresentation_def]
      rw [BoundedFormula.realize_imp, BoundedFormula.realize_sup]
      exact Or.inl
  let φ : Language.arithmetic.Sentence := ∼peanoPresentation.conSentence
  have hprovφ : paAddNotConPresentation.theory ⊨ᵇ φ := by
    rw [hth]
    exact Theory.models_sentence_iff.mpr fun M ↦
      Theory.realize_sentence_of_mem T₀ (Set.mem_insert _ _)
  have hfalseφ : ¬ (ℕ ⊨ φ) := by
    rw [Sentence.realize_not, not_not, peanoPresentation.realize_conSentence_iff]
    simpa [peanoPresentation_def] using peanoTheory_isSyntacticallyConsistent
  have htaut : ∃ ψ₀ : Language.arithmetic.Sentence,
      SaysAboutSelf paAddNotConPresentation.theory ψ₀
        ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' &0) ∧
      (ℕ ⊨ substNumeral ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' &0)
        (encodeSentence ψ₀)) ∧
      ¬ (ℕ ⊨ ψ₀) := by
    obtain ⟨ψ₀, hsays₀, ht₀, hf₀⟩ := exists_counterexample_scheme123_tautological
      (T := robinsonQ ∪ paAddNotConPresentation.theory) Set.subset_union_left
      ((union_robinsonQ_models_iff hQ).mpr hprovφ) hfalseφ
    refine ⟨ψ₀, ?_, ht₀, hf₀⟩
    rw [saysAboutSelf_iff] at hsays₀ ⊢
    exact (union_robinsonQ_models_iff hQ).mp hsays₀
  obtain ⟨ψ₁, hs₁, ht₁, hf₁⟩ :=
    exists_counterexample_scheme123_provable hsubPA hPAax hprovφ hfalseφ
  obtain ⟨ψ₂, hg₂, _, ht₂, hf₂⟩ :=
    exists_counterexample_scheme123_unprovable hQ hcons hprovφ hfalseφ
  have hprime := exists_counterexample_scheme123Prime hQ hprovφ hfalseφ
  exact ⟨hcons, htaut, ⟨ψ₁, hs₁, ht₁, hf₁⟩, ⟨ψ₂, hg₂, ht₂, hf₂⟩, ⟨∼φ, hprime⟩⟩

end Papers.arxiv_2311_06568
