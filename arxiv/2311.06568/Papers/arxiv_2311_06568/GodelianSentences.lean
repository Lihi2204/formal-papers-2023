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
authors is implied. See Papers/arxiv_2311_06568/README.md.
-/

public import Papers.arxiv_2311_06568.Defs

/-!
# Gödelian Sentences and Soundness

This module formalizes Section 5 (, specifically Subsections 5.2.1–5.2.3) of
Kaave Lajevardi and Saeed Salehi, *On a fallacy concerning I-am-unprovable sentences: what to take
home from Gödel's introduction* (`arXiv:2311.06568v1`):

1. **Lemma**: if `peanoTheory ⊆ P.theory`, `P.theory ⊨ᵇ τ`, and
   `IsGodelianSentence P γ`, then `IsGodelianSentence P (τ ⊓ γ)`.
2. **Theorem**: for any arithmetically presented theory `P` extending `peanoTheory`,
   `P.theory` is sound in `ℕ` (`ℕ ⊨ P.theory`) if and only if every Gödelian sentence `γ` of `P` is
   true in `ℕ` (`∀ γ, IsGodelianSentence P γ → ℕ ⊨ γ`).
3. **Coexistence of True and False Gödelian Sentences (Subsection 5.2.1)**: every syntactically
   consistent, unsound `P` extending `peanoTheory` simultaneously admits a true Gödelian sentence
   `γ_true` (`ℕ ⊨ γ_true`) and a false Gödelian sentence `γ_false` (`¬ (ℕ ⊨ γ_false)`) that are
   provably equivalent in `P.theory` (`P.theory ⊨ᵇ (γ_true ⇔ γ_false)`), instantiated non-vacuously
   on `PA + ¬Con(PA)`.
4. **Standard-Model Biconditional Criterion (Subsection 5.2.3(ii), Lajevardi–Salehi 2021 Theorem
   3.3)**: if `P` extends `robinsonQ` (`∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ`), `IsGodelianSentence P G`,
   and the defining biconditional also holds in `ℕ`
   (`ℕ ⊨ (G ⇔ ∼(substNumeral P.provSigma1Formula (encodeSentence G)))` — which holds automatically
   for diagonal-lemma Gödelian sentences), then `ℕ ⊨ G ↔ P.theory.IsSyntacticallyConsistent`.

## Main declarations

- `Papers.arxiv_2311_06568.IsGodelianSentence.inf_of_models`:
  Section 5.2.2 Lemma (`IsGodelianSentence P (τ ⊓ γ)` when `P.theory ⊨ᵇ τ` and
  `IsGodelianSentence P γ`).
- `Papers.arxiv_2311_06568.models_nat_iff_forall_isGodelianSentence`:
  Section 5.2.2 Theorem (`ℕ ⊨ P.theory ↔ ∀ γ, IsGodelianSentence P γ → ℕ ⊨ γ`).
- `Papers.arxiv_2311_06568.exists_true_and_false_godelianSentence`:
  Subsection 5.2.1 coexistence of `P`-equivalent true and false Gödelian sentences for consistent
  unsound extensions of `peanoTheory`.
- `Papers.arxiv_2311_06568.realize_godelian_iff_consistent_of_realize_iff`,
  `Papers.arxiv_2311_06568.exists_diagonal_godelian_iff_consistent`:
  Subsection 5.2.3(ii) (Lajevardi–Salehi 2021 Theorem 3.3 and diagonal-lemma automaticity).

## Source correspondence

- Specification file: `main.tex`
-  (Section 5.2.1): `exists_true_and_false_godelianSentence`.
-  (Section 5.2.2 Lemma): `IsGodelianSentence.inf_of_models`.
-  (Section 5.2.2 Theorem): `models_nat_iff_forall_isGodelianSentence`.
-  (Section 5.2.3(ii)):
  `realize_godelian_iff_consistent_of_realize_iff`,
  `exists_diagonal_godelian_iff_consistent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06568

open FirstOrder FirstOrder.Arithmetic
open FirstOrder.Language (Theory Sentence Formula Term LHom Constants BoundedFormula)
open FirstOrder.Language.Structure FirstOrder.Language.BoundedFormula
open PaperLib.FirstOrder.Language.Theory
  (HilbertProves IsSyntacticallyConsistent isSyntacticallyConsistent_iff_isSatisfiable)

/-! ### 1. Section 5.2.2 Lemma and Theorem: Soundness iff Collective Truth of Gödelian Sentences -/

/-- **Section 5.2.2 Lemma**: if `peanoTheory ⊆ P.theory`, `τ` is `P`-provable (`P.theory ⊨ᵇ τ`),
and `γ` is a Gödelian sentence of `P` (`IsGodelianSentence P γ`), then `τ ⊓ γ` is a Gödelian
sentence of `P` as well (`IsGodelianSentence P (τ ⊓ γ)`). -/
theorem IsGodelianSentence.inf_of_models {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory) {τ γ : Language.arithmetic.Sentence}
    (hτ : P.theory ⊨ᵇ τ) (hγ : IsGodelianSentence P γ) :
    IsGodelianSentence P (τ ⊓ γ) := by
  have himp1 : P.theory ⊨ᵇ ((τ ⊓ γ) ⟹ γ) := Theory.models_sentence_iff.mpr fun M ↦ by
    rw [Sentence.realize_imp, Sentence.realize_inf]
    exact And.right
  have himp2 : P.theory ⊨ᵇ (γ ⟹ (τ ⊓ γ)) := Theory.models_sentence_iff.mpr fun M ↦ by
    have hMτ : M ⊨ τ := hτ.realize_sentence M
    rw [Sentence.realize_imp, Sentence.realize_inf]
    exact fun hMγ ↦ ⟨hMτ, hMγ⟩
  have hprov1_pa : peanoTheory ⊨ᵇ
      substNumeral P.provSigma1Formula (encodeSentence ((τ ⊓ γ) ⟹ γ)) := by
    have hq := P.models_robinsonQ_provSigma1Formula_of_models himp1
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    have hMpaMinus : ↑M ⊨ paMinusTheory := (M.is_model).mono paMinusTheory_subset_peanoTheory
    have _ : ↑M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
    exact hq.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
  have hprov2_pa : peanoTheory ⊨ᵇ
      substNumeral P.provSigma1Formula (encodeSentence (γ ⟹ (τ ⊓ γ))) := by
    have hq := P.models_robinsonQ_provSigma1Formula_of_models himp2
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    have hMpaMinus : ↑M ⊨ paMinusTheory := (M.is_model).mono paMinusTheory_subset_peanoTheory
    have _ : ↑M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
    exact hq.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
  rw [isGodelianSentence_iff] at hγ ⊢
  refine Theory.models_sentence_iff.mpr fun M ↦ ?_
  have hMPA : ↑M ⊨ peanoTheory := (M.is_model).mono hsub
  let MPA : peanoTheory.ModelType := Theory.ModelType.of peanoTheory ↑M
  have hmp1 := (P.models_provSigma1Formula_mp (σ := τ ⊓ γ) (τ := γ)).realize_sentence MPA
  have hmp2 := (P.models_provSigma1Formula_mp (σ := γ) (τ := τ ⊓ γ)).realize_sentence MPA
  have hp1 := hprov1_pa.realize_sentence MPA
  have hp2 := hprov2_pa.realize_sentence MPA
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

/-- **Section 5.2.2 Theorem**: for any arithmetically presented theory `P` extending `peanoTheory`,
`P.theory` is sound in `ℕ` (`ℕ ⊨ P.theory`) if and only if every Gödelian sentence of `P` is true
in `ℕ`. -/
theorem models_nat_iff_forall_isGodelianSentence {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory) :
    (ℕ ⊨ P.theory) ↔ ∀ γ : Language.arithmetic.Sentence, IsGodelianSentence P γ → ℕ ⊨ γ := by
  constructor
  · intro hsound γ hγ
    have _ : ℕ ⊨ P.theory := hsound
    have hunprov : ¬ (P.theory ⊨ᵇ γ) := fun hmod ↦ by
      have hq := P.models_robinsonQ_provSigma1Formula_of_models hmod
      have hprov_nat : ℕ ⊨ substNumeral P.provSigma1Formula (encodeSentence γ) :=
        hq.realize_sentence ℕ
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
    obtain ⟨γ, _, hQ⟩ := exists_robinsonQ_diagonal_fixedPoint_isArithPi (n := 1) (by decide)
      P.isArithPi_one_not_provSigma1Formula
    have hγ : IsGodelianSentence P γ := by
      rw [isGodelianSentence_iff_saysAboutSelf, saysAboutSelf_iff]
      refine Theory.models_sentence_iff.mpr fun M ↦ ?_
      have hMPA : ↑M ⊨ peanoTheory := (M.is_model).mono hsub
      have hMpaMinus : ↑M ⊨ paMinusTheory := hMPA.mono paMinusTheory_subset_peanoTheory
      have _ : ↑M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
      exact hQ.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
    have hinf : IsGodelianSentence P (τ ⊓ γ) := hγ.inf_of_models hsub hτ
    have htrue : ℕ ⊨ (τ ⊓ γ) := hall (τ ⊓ γ) hinf
    rw [Sentence.realize_inf] at htrue
    exact hfalse htrue.1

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
extends `peanoTheory`, is syntactically consistent, and is unsound (`¬ (ℕ ⊨ P.theory)`), then `P`
simultaneously possesses a true Gödelian sentence `γ₁` (`ℕ ⊨ γ₁`) and a false Gödelian sentence
`γ₂` (`¬ (ℕ ⊨ γ₂)`) that are provably equivalent in `P.theory` (`P.theory ⊨ᵇ (γ₁ ⇔ γ₂)`). -/
theorem exists_true_and_false_godelianSentence {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory) (hcons : IsSyntacticallyConsistent P.theory)
    (hunsound : ¬ (ℕ ⊨ P.theory)) :
    ∃ γ₁ γ₂ : Language.arithmetic.Sentence,
      IsGodelianSentence P γ₁ ∧
      IsGodelianSentence P γ₂ ∧
      (P.theory ⊨ᵇ (γ₁ ⇔ γ₂)) ∧
      (ℕ ⊨ γ₁) ∧
      ¬ (ℕ ⊨ γ₂) := by
  have hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ := fun σ hσ ↦
    Theory.models_sentence_iff.mpr fun M ↦ by
      have hMPA : ↑M ⊨ peanoTheory := (M.is_model).mono hsub
      have hMpaMinus : ↑M ⊨ paMinusTheory := hMPA.mono paMinusTheory_subset_peanoTheory
      have _ : ↑M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
      exact Theory.realize_sentence_of_mem robinsonQ hσ
  obtain ⟨γ₁, _, hg₁, _, hiff_cons⟩ := exists_diagonal_godelian_iff_consistent P hQ
  have ht₁ : ℕ ⊨ γ₁ := hiff_cons.mpr hcons
  have hex_false : ∃ τ ∈ P.theory, ¬ (ℕ ⊨ τ) := by
    by_contra hall
    push Not at hall
    exact hunsound ((Theory.model_iff P.theory).mpr hall)
  obtain ⟨τ, hτ_mem, hτ_false⟩ := hex_false
  have hτ_prov : P.theory ⊨ᵇ τ := Theory.models_sentence_iff.mpr fun M ↦
    Theory.realize_sentence_of_mem P.theory hτ_mem
  have hg₂ : IsGodelianSentence P (τ ⊓ γ₁) := hg₁.inf_of_models hsub hτ_prov
  have heq : P.theory ⊨ᵇ (γ₁ ⇔ (τ ⊓ γ₁)) := Theory.models_sentence_iff.mpr fun M ↦ by
    have hMτ : M ⊨ τ := hτ_prov.realize_sentence M
    rw [Sentence.realize_iff, Sentence.realize_inf]
    exact ⟨fun hg ↦ ⟨hMτ, hg⟩, And.right⟩
  have hf₂ : ¬ (ℕ ⊨ (τ ⊓ γ₁)) := by
    rw [Sentence.realize_inf]
    exact fun h ↦ hτ_false h.1
  exact ⟨γ₁, τ ⊓ γ₁, hg₁, hg₂, heq, ht₁, hf₂⟩

end Papers.arxiv_2311_06568
