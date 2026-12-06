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
# Gödelian Sentences and Soundness

This module formalizes Section 5 (specifically Subsections 5.2.1–5.2.3) of
Kaave Lajevardi and Saeed Salehi, *On a fallacy concerning I-am-unprovable sentences: what to take
home from Gödel's introduction* (`arXiv:2311.06568v1`):

1. **Lemma**: if `P` satisfies HBL derivability conditions 1 and 2 (`P.theory ⊨ᵇ σ → P.theory ⊨ᵇ
   substNumeral P.provSigma1Formula (encodeSentence σ)` and modus ponens inside `Pr_P`),
   `P.theory ⊨ᵇ τ`, and `IsGodelianSentence P γ`, then `IsGodelianSentence P (τ ⊓ γ)`.
2. **Theorem**: for any arithmetically presented theory `P` satisfying HBL 1, HBL 2, and admitting
   a Gödelian sentence, `P.theory` is sound in `ℕ` (`ℕ ⊨ P.theory`) if and only if every Gödelian
   sentence `γ` of `P` is true in `ℕ` (`∀ γ, IsGodelianSentence P γ → ℕ ⊨ γ`). Specializations
   (`*_of_robinsonQ`, `*_of_peano`) are also provided.
3. **Coexistence of True and False Gödelian Sentences (Subsection 5.2.1)**: every syntactically
   consistent, unsound `P` whose theory entails `robinsonQ` and satisfies HBL 2 simultaneously
   admits a true Gödelian sentence `γ₁` (`ℕ ⊨ γ₁`) and a false Gödelian sentence `γ₂`
   (`¬ (ℕ ⊨ γ₂)`) that are provably equivalent in `P.theory` (`P.theory ⊨ᵇ (γ₁ ⇔ γ₂)`).
4. **Standard-Model Biconditional Criterion (Subsection 5.2.3(ii), Lajevardi–Salehi 2021 Theorem
   3.3)**: if `P` extends `robinsonQ` (`∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ`), `IsGodelianSentence P G`,
   and the defining biconditional also holds in `ℕ`
   (`ℕ ⊨ (G ⇔ ∼(substNumeral P.provSigma1Formula (encodeSentence G)))` — which holds automatically
   for diagonal-lemma Gödelian sentences), then `ℕ ⊨ G ↔ P.theory.IsSyntacticallyConsistent`.

## Main declarations

- `Papers.arxiv_2311_06568.IsGodelianSentence.inf_of_models`:
  Section 5.2.2 Lemma (`IsGodelianSentence P (τ ⊓ γ)` under HBL 1 and HBL 2).
- `Papers.arxiv_2311_06568.models_nat_iff_forall_isGodelianSentence`:
  Section 5.2.2 Theorem (`ℕ ⊨ P.theory ↔ ∀ γ, IsGodelianSentence P γ → ℕ ⊨ γ`).
- `Papers.arxiv_2311_06568.exists_true_and_false_godelianSentence`:
  Subsection 5.2.1 coexistence of `P`-equivalent true and false Gödelian sentences for consistent
  unsound theories entailing `robinsonQ` and HBL 2.
- `Papers.arxiv_2311_06568.realize_godelian_iff_consistent_of_realize_iff`,
  `Papers.arxiv_2311_06568.exists_diagonal_godelian_iff_consistent`:
  Subsection 5.2.3(ii) (Lajevardi–Salehi 2021 Theorem 3.3 and diagonal-lemma automaticity).

## Source correspondence

- Specification file: `main.tex`
- Section 5.2.1: `exists_true_and_false_godelianSentence`.
- Section 5.2.2 Lemma 1: `IsGodelianSentence.inf_of_models`.
- Section 5.2.2 Theorem 1: `models_nat_iff_forall_isGodelianSentence`.
- Section 5.2.3(ii):
  `realize_godelian_iff_consistent_of_realize_iff`,
  `exists_diagonal_godelian_iff_consistent`.

## Formalization Notes

- Section 5.2.2 Lemma 1 (`IsGodelianSentence.inf_of_models`) and Theorem 1
  (`models_nat_iff_forall_isGodelianSentence`) are stated directly under Löb's derivability
  conditions HBL 1 and HBL 2 (plus existence of a Gödelian sentence for Theorem 1), without any
  `peanoTheory` inclusion assumption; `*_of_robinsonQ` and `*_of_peano` specializations are
  provided alongside.
- Section 5.2.1 (`exists_true_and_false_godelianSentence`) assumes only `robinsonQ` entailment
  and HBL 2 (alongside consistency and unsoundness), with
  `exists_true_and_false_godelianSentence_of_peano` as a specialization.
-/

public section

namespace Papers.arxiv_2311_06568

open FirstOrder FirstOrder.Arithmetic
open FirstOrder.Language (Theory Sentence Formula Term LHom Constants BoundedFormula)
open FirstOrder.Language.Structure FirstOrder.Language.BoundedFormula
open PaperLib.FirstOrder.Language.Theory
  (HilbertProves IsSyntacticallyConsistent isSyntacticallyConsistent_iff_isSatisfiable)

/-! ### 1. Section 5.2.2 Lemma and Theorem: Soundness iff Collective Truth of Gödelian Sentences -/

private lemma models_robinsonQ_of_models_peano {T : Language.arithmetic.Theory}
    (hPA : ∀ σ ∈ peanoTheory, T ⊨ᵇ σ) :
    ∀ σ ∈ robinsonQ, T ⊨ᵇ σ := fun σ hσ ↦
  Theory.models_sentence_iff.mpr fun M ↦ by
    have hMPA : ↑M ⊨ peanoTheory := (Theory.model_iff peanoTheory).mpr fun α hα ↦
      (hPA α hα).realize_sentence M
    have hMpaMinus : ↑M ⊨ paMinusTheory := hMPA.mono paMinusTheory_subset_peanoTheory
    have _ : ↑M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
    exact Theory.realize_sentence_of_mem robinsonQ hσ

/-- HBL Derivability Condition 1 for `P.provSigma1Formula` whenever `P.theory` entails
`robinsonQ`. -/
theorem hbl1_of_models_robinsonQ {P : ArithTheoryPresentation}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ) {σ : Language.arithmetic.Sentence}
    (hσ : P.theory ⊨ᵇ σ) :
    P.theory ⊨ᵇ substNumeral P.provSigma1Formula (encodeSentence σ) :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun α hα ↦
      (hQ α hα).realize_sentence M
    exact (P.models_robinsonQ_provSigma1Formula_of_models hσ).realize_sentence
      (Theory.ModelType.of robinsonQ ↑M)

/-- HBL Derivability Condition 2 for `P.provSigma1Formula` whenever `P.theory` entails
`peanoTheory`. -/
theorem hbl2_of_models_peano {P : ArithTheoryPresentation}
    (hPA : ∀ σ ∈ peanoTheory, P.theory ⊨ᵇ σ) {σ τ : Language.arithmetic.Sentence} :
    P.theory ⊨ᵇ
      (substNumeral P.provSigma1Formula (encodeSentence (σ ⟹ τ)) ⟹
        substNumeral P.provSigma1Formula (encodeSentence σ) ⟹
        substNumeral P.provSigma1Formula (encodeSentence τ)) :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    have _ : ↑M ⊨ peanoTheory := (Theory.model_iff peanoTheory).mpr fun α hα ↦
      (hPA α hα).realize_sentence M
    exact (P.models_provSigma1Formula_mp (σ := σ) (τ := τ)).realize_sentence
      (Theory.ModelType.of peanoTheory ↑M)

/-- **Section 5.2.2 Lemma (Lemma 1)**: if `P` satisfies HBL derivability conditions 1 and 2, `τ`
is `P`-provable (`P.theory ⊨ᵇ τ`), and `γ` is a Gödelian sentence of `P` (`IsGodelianSentence P γ`),
then `τ ⊓ γ` is a Gödelian sentence of `P` as well (`IsGodelianSentence P (τ ⊓ γ)`). -/
theorem IsGodelianSentence.inf_of_models {P : ArithTheoryPresentation}
    (hHBL1 : ∀ {σ : Language.arithmetic.Sentence},
      (P.theory ⊨ᵇ σ) → P.theory ⊨ᵇ substNumeral P.provSigma1Formula (encodeSentence σ))
    (hHBL2 : ∀ {σ ρ : Language.arithmetic.Sentence},
      P.theory ⊨ᵇ
        (substNumeral P.provSigma1Formula (encodeSentence (σ ⟹ ρ)) ⟹
          substNumeral P.provSigma1Formula (encodeSentence σ) ⟹
          substNumeral P.provSigma1Formula (encodeSentence ρ)))
    {τ γ : Language.arithmetic.Sentence}
    (hτ : P.theory ⊨ᵇ τ) (hγ : IsGodelianSentence P γ) :
    IsGodelianSentence P (τ ⊓ γ) := by
  have himp1 : P.theory ⊨ᵇ ((τ ⊓ γ) ⟹ γ) := Theory.models_sentence_iff.mpr fun M ↦ by
    rw [Sentence.realize_imp, Sentence.realize_inf]
    exact And.right
  have himp2 : P.theory ⊨ᵇ (γ ⟹ (τ ⊓ γ)) := Theory.models_sentence_iff.mpr fun M ↦ by
    have hMτ : M ⊨ τ := hτ.realize_sentence M
    rw [Sentence.realize_imp, Sentence.realize_inf]
    exact fun hMγ ↦ ⟨hMτ, hMγ⟩
  have hprov1 := hHBL1 himp1
  have hprov2 := hHBL1 himp2
  rw [isGodelianSentence_iff] at hγ ⊢
  refine Theory.models_sentence_iff.mpr fun M ↦ ?_
  have hmp1 := (hHBL2 (σ := τ ⊓ γ) (ρ := γ)).realize_sentence M
  have hmp2 := (hHBL2 (σ := γ) (ρ := τ ⊓ γ)).realize_sentence M
  have hp1 := hprov1.realize_sentence M
  have hp2 := hprov2.realize_sentence M
  simp only [Sentence.realize_imp] at hmp1 hmp2
  have hprov_iff :
      (↑M ⊨ substNumeral P.provSigma1Formula (encodeSentence (τ ⊓ γ))) ↔
        (↑M ⊨ substNumeral P.provSigma1Formula (encodeSentence γ)) :=
    ⟨hmp1 hp1, hmp2 hp2⟩
  have hMτ : M ⊨ τ := hτ.realize_sentence M
  have hMγ := hγ.realize_sentence M
  rw [Sentence.realize_iff, Sentence.realize_not] at hMγ
  rw [Sentence.realize_iff, Sentence.realize_inf, Sentence.realize_not]
  exact ⟨fun ⟨_, hg⟩ ↦ fun hc ↦ (hMγ.mp hg) (hprov_iff.mp hc),
    fun hnc ↦ ⟨hMτ, hMγ.mpr fun hc ↦ hnc (hprov_iff.mpr hc)⟩⟩

/-- **Section 5.2.2 Lemma (Peano Arithmetic Specialization)**: if `P.theory` entails
`peanoTheory`, `P.theory ⊨ᵇ τ`, and `IsGodelianSentence P γ`, then
`IsGodelianSentence P (τ ⊓ γ)`. -/
theorem IsGodelianSentence.inf_of_models_of_peano {P : ArithTheoryPresentation}
    (hPA : ∀ σ ∈ peanoTheory, P.theory ⊨ᵇ σ) {τ γ : Language.arithmetic.Sentence}
    (hτ : P.theory ⊨ᵇ τ) (hγ : IsGodelianSentence P γ) :
    IsGodelianSentence P (τ ⊓ γ) :=
  hγ.inf_of_models (hbl1_of_models_robinsonQ (models_robinsonQ_of_models_peano hPA))
    (hbl2_of_models_peano hPA) hτ

/-- **Section 5.2.2 Theorem (Theorem 1)**: for any arithmetically presented theory `P` satisfying
HBL derivability conditions 1 and 2 and possessing at least one Gödelian sentence, `P.theory` is
sound in `ℕ` (`ℕ ⊨ P.theory`) if and only if every Gödelian sentence of `P` is true in `ℕ`. -/
theorem models_nat_iff_forall_isGodelianSentence {P : ArithTheoryPresentation}
    (hHBL1 : ∀ {σ : Language.arithmetic.Sentence},
      (P.theory ⊨ᵇ σ) → P.theory ⊨ᵇ substNumeral P.provSigma1Formula (encodeSentence σ))
    (hHBL2 : ∀ {σ ρ : Language.arithmetic.Sentence},
      P.theory ⊨ᵇ
        (substNumeral P.provSigma1Formula (encodeSentence (σ ⟹ ρ)) ⟹
          substNumeral P.provSigma1Formula (encodeSentence σ) ⟹
          substNumeral P.provSigma1Formula (encodeSentence ρ)))
    (hdiag : ∃ γ : Language.arithmetic.Sentence, IsGodelianSentence P γ) :
    (ℕ ⊨ P.theory) ↔ ∀ γ : Language.arithmetic.Sentence, IsGodelianSentence P γ → ℕ ⊨ γ := by
  constructor
  · intro hsound γ hγ
    have _ : ℕ ⊨ P.theory := hsound
    have hunprov : ¬ (P.theory ⊨ᵇ γ) := fun hmod ↦ by
      have hprov_nat : ℕ ⊨ substNumeral P.provSigma1Formula (encodeSentence γ) :=
        (hHBL1 hmod).realize_sentence ℕ
      have hiff_nat : ℕ ⊨ (γ ⇔ ∼(substNumeral P.provSigma1Formula (encodeSentence γ))) :=
        (isGodelianSentence_iff.mp hγ).realize_sentence ℕ
      rw [Sentence.realize_iff, Sentence.realize_not] at hiff_nat
      exact (hiff_nat.mp (hmod.realize_sentence ℕ)) hprov_nat
    have hnot_prov_nat : ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence γ)) := by
      rw [Sentence.realize_not, realize_substNumeral_nat_iff,
        P.realize_provSigma1Formula_iff_models]
      exact hunprov
    have hiff_nat := (isGodelianSentence_iff.mp hγ).realize_sentence ℕ
    rw [Sentence.realize_iff] at hiff_nat
    exact hiff_nat.mpr hnot_prov_nat
  · intro hall
    rw [Theory.model_iff]
    intro τ hτ_mem
    by_contra hfalse
    have hτ : P.theory ⊨ᵇ τ := Theory.models_sentence_iff.mpr fun M ↦
      Theory.realize_sentence_of_mem P.theory hτ_mem
    obtain ⟨γ, hγ⟩ := hdiag
    have hinf : IsGodelianSentence P (τ ⊓ γ) := hγ.inf_of_models hHBL1 hHBL2 hτ
    have htrue : ℕ ⊨ (τ ⊓ γ) := hall (τ ⊓ γ) hinf
    rw [Sentence.realize_inf] at htrue
    exact hfalse htrue.1

/-- **Section 5.2.2 Theorem (`robinsonQ` + HBL 2 Specialization)**: if `P.theory` entails
`robinsonQ` and satisfies HBL 2, then `ℕ ⊨ P.theory ↔ ∀ γ, IsGodelianSentence P γ → ℕ ⊨ γ`. -/
theorem models_nat_iff_forall_isGodelianSentence_of_robinsonQ {P : ArithTheoryPresentation}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ)
    (hHBL2 : ∀ {σ ρ : Language.arithmetic.Sentence},
      P.theory ⊨ᵇ
        (substNumeral P.provSigma1Formula (encodeSentence (σ ⟹ ρ)) ⟹
          substNumeral P.provSigma1Formula (encodeSentence σ) ⟹
          substNumeral P.provSigma1Formula (encodeSentence ρ))) :
    (ℕ ⊨ P.theory) ↔ ∀ γ : Language.arithmetic.Sentence, IsGodelianSentence P γ → ℕ ⊨ γ := by
  obtain ⟨γ, _, hQdiag⟩ := exists_robinsonQ_diagonal_fixedPoint_isArithPi (n := 1) (by decide)
    P.isArithPi_one_not_provSigma1Formula
  have hγ : IsGodelianSentence P γ := isGodelianSentence_iff_saysAboutSelf.mpr <|
    saysAboutSelf_iff.mpr <| Theory.models_sentence_iff.mpr fun M ↦ by
      have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
        (hQ σ hσ).realize_sentence M
      exact hQdiag.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
  exact models_nat_iff_forall_isGodelianSentence (hbl1_of_models_robinsonQ hQ) hHBL2 ⟨γ, hγ⟩

/-- **Section 5.2.2 Theorem (Peano Arithmetic Specialization)**: if `P.theory` entails
`peanoTheory`, then `ℕ ⊨ P.theory ↔ ∀ γ, IsGodelianSentence P γ → ℕ ⊨ γ`. -/
theorem models_nat_iff_forall_isGodelianSentence_of_peano {P : ArithTheoryPresentation}
    (hPA : ∀ σ ∈ peanoTheory, P.theory ⊨ᵇ σ) :
    (ℕ ⊨ P.theory) ↔ ∀ γ : Language.arithmetic.Sentence, IsGodelianSentence P γ → ℕ ⊨ γ :=
  models_nat_iff_forall_isGodelianSentence_of_robinsonQ (models_robinsonQ_of_models_peano hPA)
    (hbl2_of_models_peano hPA)

/-! ### 2. Subsection 5.2.3(ii): Lajevardi–Salehi (2021) Theorem 3.3 and Subsection 5.2.1 -/

/-- **Lajevardi–Salehi (2021) Theorem 3.3 (Subsection 5.2.3(ii))**: if `P.theory` entails
`robinsonQ` (`∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ`), `IsGodelianSentence P G`, and the defining
biconditional `G ⇔ ∼(substNumeral P.provSigma1Formula (encodeSentence G))` also holds in `ℕ`, then
`ℕ ⊨ G` if and only if `P.theory` is syntactically consistent. -/
theorem realize_godelian_iff_consistent_of_realize_iff {P : ArithTheoryPresentation}
    {G : Language.arithmetic.Sentence}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ) (hG : IsGodelianSentence P G)
    (hnat_iff : ℕ ⊨ (G ⇔ ∼(substNumeral P.provSigma1Formula (encodeSentence G)))) :
    (ℕ ⊨ G) ↔ IsSyntacticallyConsistent P.theory := by
  rw [Sentence.realize_iff, Sentence.realize_not, realize_substNumeral_nat_iff,
    P.realize_provSigma1Formula_iff_models] at hnat_iff
  rw [hnat_iff]
  constructor
  · intro hunprov hbot
    exact hunprov (Theory.models_sentence_iff.mpr fun M ↦
      False.elim (by simpa using (HilbertProves.models hbot).realize_sentence M))
  · intro hcons hmod
    have hq := P.models_robinsonQ_provSigma1Formula_of_models hmod
    obtain ⟨M⟩ := isSyntacticallyConsistent_iff_isSatisfiable.mp hcons
    have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
      (hQ σ hσ).realize_sentence M
    have hMprov : ↑M ⊨ substNumeral P.provSigma1Formula (encodeSentence G) :=
      hq.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
    have hMiff := (isGodelianSentence_iff.mp hG).realize_sentence M
    rw [Sentence.realize_iff, Sentence.realize_not] at hMiff
    exact (hMiff.mp (hmod.realize_sentence M)) hMprov

/-- **Diagonal-Lemma Gödelian Sentences Satisfy the Standard-Model Biconditional Automatically
(Subsection 5.2.3(ii))**: for every `P` whose theory entails `robinsonQ`, the diagonal lemma over
`robinsonQ` constructs an `IsArithPi 1` Gödelian sentence `G` whose biconditional holds in `ℕ` and
for which `ℕ ⊨ G ↔ P.theory.IsSyntacticallyConsistent`. -/
theorem exists_diagonal_godelian_iff_consistent (P : ArithTheoryPresentation)
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ) :
    ∃ G : Language.arithmetic.Sentence,
      G.IsArithPi 1 ∧
      IsGodelianSentence P G ∧
      (ℕ ⊨ (G ⇔ ∼(substNumeral P.provSigma1Formula (encodeSentence G)))) ∧
      ((ℕ ⊨ G) ↔ IsSyntacticallyConsistent P.theory) := by
  obtain ⟨G, hG_pi, hQdiag⟩ := exists_robinsonQ_diagonal_fixedPoint_isArithPi (n := 1) (by decide)
    P.isArithPi_one_not_provSigma1Formula
  have hsays : SaysAboutSelf P.theory G (∼P.provSigma1Formula) :=
    saysAboutSelf_iff.mpr <| Theory.models_sentence_iff.mpr fun M ↦ by
      have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
        (hQ σ hσ).realize_sentence M
      exact hQdiag.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
  have hgodel : IsGodelianSentence P G := isGodelianSentence_iff_saysAboutSelf.mpr hsays
  have hnat_iff : ℕ ⊨ (G ⇔ ∼(substNumeral P.provSigma1Formula (encodeSentence G))) := by
    have hn := hQdiag.realize_sentence ℕ
    rw [Sentence.realize_iff, realize_substNumeral_nat_iff, BoundedFormula.realize_not] at hn
    rw [Sentence.realize_iff, Sentence.realize_not, realize_substNumeral_nat_iff]
    exact hn
  exact ⟨G, hG_pi, hgodel, hnat_iff,
    realize_godelian_iff_consistent_of_realize_iff hQ hgodel hnat_iff⟩

/-- **Coexistence of `P`-Equivalent True and False Gödelian Sentences (Subsection 5.2.1)**: if `P`
entails `robinsonQ`, satisfies HBL 2, is syntactically consistent, and is unsound
(`¬ (ℕ ⊨ P.theory)`), then `P` simultaneously possesses a true Gödelian sentence `γ₁` (`ℕ ⊨ γ₁`)
and a false Gödelian sentence `γ₂` (`¬ (ℕ ⊨ γ₂)`) that are provably equivalent in `P.theory`
(`P.theory ⊨ᵇ (γ₁ ⇔ γ₂)`). -/
theorem exists_true_and_false_godelianSentence {P : ArithTheoryPresentation}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ)
    (hHBL2 : ∀ {σ ρ : Language.arithmetic.Sentence},
      P.theory ⊨ᵇ
        (substNumeral P.provSigma1Formula (encodeSentence (σ ⟹ ρ)) ⟹
          substNumeral P.provSigma1Formula (encodeSentence σ) ⟹
          substNumeral P.provSigma1Formula (encodeSentence ρ)))
    (hcons : IsSyntacticallyConsistent P.theory) (hunsound : ¬ (ℕ ⊨ P.theory)) :
    ∃ γ₁ γ₂ : Language.arithmetic.Sentence,
      IsGodelianSentence P γ₁ ∧
      IsGodelianSentence P γ₂ ∧
      (P.theory ⊨ᵇ (γ₁ ⇔ γ₂)) ∧
      (ℕ ⊨ γ₁) ∧
      ¬ (ℕ ⊨ γ₂) := by
  obtain ⟨γ₁, _, hg₁, _, hiff_cons⟩ := exists_diagonal_godelian_iff_consistent P hQ
  have ht₁ : ℕ ⊨ γ₁ := hiff_cons.mpr hcons
  have hex_false : ∃ τ ∈ P.theory, ¬ (ℕ ⊨ τ) := by
    by_contra hall
    push Not at hall
    exact hunsound ((Theory.model_iff P.theory).mpr hall)
  obtain ⟨τ, hτ_mem, hτ_false⟩ := hex_false
  have hτ_prov : P.theory ⊨ᵇ τ := Theory.models_sentence_iff.mpr fun M ↦
    Theory.realize_sentence_of_mem P.theory hτ_mem
  have hg₂ : IsGodelianSentence P (τ ⊓ γ₁) :=
    hg₁.inf_of_models (hbl1_of_models_robinsonQ hQ) hHBL2 hτ_prov
  have heq : P.theory ⊨ᵇ (γ₁ ⇔ (τ ⊓ γ₁)) := Theory.models_sentence_iff.mpr fun M ↦ by
    have hMτ : M ⊨ τ := hτ_prov.realize_sentence M
    rw [Sentence.realize_iff, Sentence.realize_inf]
    exact ⟨fun hg ↦ ⟨hMτ, hg⟩, And.right⟩
  have hf₂ : ¬ (ℕ ⊨ (τ ⊓ γ₁)) := by
    rw [Sentence.realize_inf]
    exact fun h ↦ hτ_false h.1
  exact ⟨γ₁, τ ⊓ γ₁, hg₁, hg₂, heq, ht₁, hf₂⟩

/-- **Coexistence of `P`-Equivalent True and False Gödelian Sentences (Peano Arithmetic
Specialization)**: if `P.theory` entails `peanoTheory`, is syntactically consistent, and is
unsound, then `P` admits `P`-equivalent true and false Gödelian sentences. -/
theorem exists_true_and_false_godelianSentence_of_peano {P : ArithTheoryPresentation}
    (hPA : ∀ σ ∈ peanoTheory, P.theory ⊨ᵇ σ) (hcons : IsSyntacticallyConsistent P.theory)
    (hunsound : ¬ (ℕ ⊨ P.theory)) :
    ∃ γ₁ γ₂ : Language.arithmetic.Sentence,
      IsGodelianSentence P γ₁ ∧
      IsGodelianSentence P γ₂ ∧
      (P.theory ⊨ᵇ (γ₁ ⇔ γ₂)) ∧
      (ℕ ⊨ γ₁) ∧
      ¬ (ℕ ⊨ γ₂) :=
  exists_true_and_false_godelianSentence (models_robinsonQ_of_models_peano hPA)
    (hbl2_of_models_peano hPA) hcons hunsound

end Papers.arxiv_2311_06568
