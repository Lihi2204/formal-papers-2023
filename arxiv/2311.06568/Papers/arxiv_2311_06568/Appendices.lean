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

public import Papers.arxiv_2311_06568.Invalidation
public import Papers.arxiv_2311_06568.GodelianSentences

/-!
# Appendices A, B, and C: Self-Fulfilling Predicates, False Gödelian Sentences, and $\Pi_3$ Boundary

This module formalizes Appendices A, B, and C
of Kaave Lajevardi and Saeed Salehi, *On a fallacy concerning I-am-unprovable sentences: what to
take home from Gödel's introduction* (`arXiv:2311.06568v1`):

1. **Appendix A (More Self-Referential Sentences)**:
   - Self-fulfilling examples: `(&0 =' &0)` (for every `T`), `P.provSigma1Formula` (via Löb's
     theorem for `peanoTheory ⊆ P.theory`), `∼P.provSigma1Formula` (for consistent `P` entailing
     `robinsonQ`), and the axiomatic decidability predicate `decidableFormula P`
     (`Pr_P(x) ∨ Pr_P(#¬x)`) via Gödel's Second Incompleteness Theorem (`T + ¬ψ` proves its own
     consistency, hence `T ⊢ ψ`).
   - Self-falsifying examples: `refutableFormula P` (`Pr_P(#¬x)`, for consistent `P` entailing
     `robinsonQ`) and `consistentWithFormula P` (`¬Pr_P(#¬x)`, via Gödel's Second Incompleteness
     Theorem for `peanoTheory ⊆ P.theory`).
   - **Proposition**: for any `T` entailing `robinsonQ`, self-fulfilling `Δ`,
     and self-falsifying `Θ`, `(i)` `ℕ ⊨ T`, `(ii)` `∀ ψ, SaysAboutSelf T ψ Δ → ℕ ⊨ ψ`, and `(iii)`
     `∀ ψ, SaysAboutSelf T ψ Θ → ¬ (ℕ ⊨ ψ)` are pairwise equivalent.
   - Non-examples: syntactic recognizers `universalSentenceFormula` ("is a universal sentence
     `∀' φ`") and `existentialSentenceFormula` ("is an existential sentence `∃' φ`") are neither
     self-fulfilling nor self-falsifying with respect to any theory `T` entailing `peanoTheory`.
2. **Appendix B (False Gödelian Sentences)**:
   - **Proposition (Proposition 2)**:
     - `unprovable_iff_exists_consistent_ext_godelian_provFormula`: for any arithmetically
       presented theory `P` whose theory entails `robinsonQ` (`∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ`)
       and any sentence `φ`, `¬ (P.theory ⊨ᵇ φ)` if and only if there exists a consistent
       arithmetically presented extension `P'` (`P.theory ⊆ P'.theory`,
       `P'.theory.IsSyntacticallyConsistent`) satisfying the `P'.provFormula` Gödelian biconditional
       `P'.theory ⊨ᵇ (φ ⇔ ∼(substNumeral P'.provFormula (encodeSentence φ)))`.
     - `unprovable_iff_exists_consistent_ext_godelian`: the `IsGodelianSentence`
       (`P'.provSigma1Formula`) form for any `P` whose theory entails `peanoTheory`
       (`∀ σ ∈ peanoTheory, P.theory ⊨ᵇ σ`).
   - **Corollary (Corollary 1)**: for every sound arithmetically presented theory `S`
     (`ℕ ⊨ S.theory`) and every false sentence `φ` (`¬ (ℕ ⊨ φ)`), there exists a consistent
     arithmetically presented extension `P'` (`S.theory ⊆ P'.theory`,
     `P'.theory.IsSyntacticallyConsistent`) such that `IsGodelianSentence P' φ`.
3. **Appendix C (More on $\omega$-Consistency)**:
   - **Proposition (Proposition 3)**: for any $\omega$-consistent `P` whose theory entails
     `robinsonQ`, every `P`-provable `IsArithPi 3` sentence is true in `ℕ`, and so is every
     `IsArithPi 3` Gödelian sentence of `P`.
   - **Sharpness Boundary**: there exists an $\omega$-consistent arithmetically presented extension
     of `peanoTheory` (`paAddKreiselPresentation`) possessing a false `IsArithSigma 3` Gödelian
     sentence `kreiselSentence ⊓ γ`.
   - **Redundancy of Premise `(5)`**: for any $\omega$-consistent `P` entailing `robinsonQ` and any
     `IsArithPi 3` (in particular `IsArithPi 1`) sentence `G`, `(4)` `IsGodelianSentence P G`
     implies `(5)` `ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G))` automatically
     (by self-fulfillingness of `∼P.provSigma1Formula`), and hence `(6)` `ℕ ⊨ G` follows from `(4)`
     alone without assuming `(5)`.

## Main declarations

- `Papers.arxiv_2311_06568.isSelfFulfilling_eq_self`,
  `Papers.arxiv_2311_06568.isSelfFulfilling_provSigma1Formula`,
  `Papers.arxiv_2311_06568.isSelfFulfilling_not_provSigma1Formula`,
  `Papers.arxiv_2311_06568.decidableFormula`,
  `Papers.arxiv_2311_06568.models_of_saysAboutSelf_decidableFormula`,
  `Papers.arxiv_2311_06568.isSelfFulfilling_decidableFormula`:
  self-fulfilling predicates (Appendix A).
- `Papers.arxiv_2311_06568.refutableFormula`,
  `Papers.arxiv_2311_06568.isSelfFalsifying_refutableFormula`,
  `Papers.arxiv_2311_06568.isSelfFalsifying_consistentWithFormula`:
  self-falsifying predicates (Appendix A).
- `Papers.arxiv_2311_06568.tfae_sound_selfFulfilling_selfFalsifying`:
  Appendix A Proposition (Proposition 1).
- `Papers.arxiv_2311_06568.IsUniversalSentenceCode`,
  `Papers.arxiv_2311_06568.universalSentenceFormula`,
  `Papers.arxiv_2311_06568.IsExistentialSentenceCode`,
  `Papers.arxiv_2311_06568.existentialSentenceFormula`,
  `Papers.arxiv_2311_06568.neither_selfFulfilling_nor_selfFalsifying_universalSentenceFormula`,
  `Papers.arxiv_2311_06568.neither_selfFulfilling_nor_selfFalsifying_existentialSentenceFormula`:
  Appendix A non-examples.
- `Papers.arxiv_2311_06568.unprovable_iff_exists_consistent_ext_godelian_provFormula`,
  `Papers.arxiv_2311_06568.unprovable_iff_exists_consistent_ext_godelian`,
  `Papers.arxiv_2311_06568.exists_consistent_ext_godelian_of_sound_of_false`:
  Appendix B Proposition (Proposition 2) and Corollary (Corollary 1).
- `Papers.arxiv_2311_06568.pi3_soundness_and_godelian_of_omegaConsistent`,
  `Papers.arxiv_2311_06568.paAddKreiselPresentation`,
  `Papers.arxiv_2311_06568.exists_omegaConsistent_false_sigma3_godelianSentence`,
  `Papers.arxiv_2311_06568.godel_5_and_6_of_4_of_omegaConsistent`:
  Appendix C Proposition (Proposition 3), $\Sigma_3$ boundary counterexample, and redundancy of
  `(5)`.

## Source correspondence

- Specification file: `main.tex`
- Appendix A (Proposition 1): `isSelfFulfilling_eq_self`,
  `isSelfFulfilling_provSigma1Formula`,
  `isSelfFulfilling_not_provSigma1Formula`,
  `decidableFormula`,
  `models_of_saysAboutSelf_decidableFormula`,
  `isSelfFulfilling_decidableFormula`,
  `refutableFormula`,
  `isSelfFalsifying_refutableFormula`,
  `isSelfFalsifying_consistentWithFormula`,
  `tfae_sound_selfFulfilling_selfFalsifying`,
  `neither_selfFulfilling_nor_selfFalsifying_universalSentenceFormula`,
  `neither_selfFulfilling_nor_selfFalsifying_existentialSentenceFormula`.
- Appendix B (Proposition 2, Corollary 1):
  `unprovable_iff_exists_consistent_ext_godelian_provFormula`,
  `unprovable_iff_exists_consistent_ext_godelian`,
  `exists_consistent_ext_godelian_of_sound_of_false`.
- Appendix C (Proposition 3):
  `pi3_soundness_and_godelian_of_omegaConsistent`,
  `exists_omegaConsistent_false_sigma3_godelianSentence`,
  `godel_5_and_6_of_4_of_omegaConsistent`.

## Formalization Notes

- `unprovable_iff_exists_consistent_ext_godelian_provFormula` (Appendix B Proposition 2) holds
  for any `P` whose theory entails `robinsonQ` (`∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ`), using
  `P'.provFormula`. The `IsGodelianSentence` (`P'.provSigma1Formula`) variant
  `unprovable_iff_exists_consistent_ext_godelian` makes explicit `∀ σ ∈ peanoTheory, P.theory ⊨ᵇ σ`
  because `PaperLib`'s `P.provSigma1Formula` and `P.provAddCodeSigma1Formula` reduce `IsOrderSigma1`
  to `IsArithSigma 1` over `peanoTheory`; `exists_consistent_ext_godelian_of_sound_of_false`
  (Corollary 1) needs no base-theory hypothesis on `S`.
- `isSelfFulfilling_provSigma1Formula`, `isSelfFalsifying_consistentWithFormula`,
  `models_of_saysAboutSelf_decidableFormula`, and `isSelfFulfilling_decidableFormula` include the
  standard intensional axiom-inclusion hypothesis
  `peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)` alongside `peanoTheory ⊆ P.theory` for
  Löb's Theorem and Gödel's Second Incompleteness Theorem.
-/

public section

namespace Papers.arxiv_2311_06568

open FirstOrder FirstOrder.Arithmetic FirstOrder.Arithmetic.ArithTheoryPresentation
open FirstOrder.Language (Theory Sentence Formula Term LHom Constants BoundedFormula)
open FirstOrder.Language.Structure FirstOrder.Language.BoundedFormula
open PaperLib.FirstOrder.Language.BoundedFormula (weakenLast realize_weakenLast)
open PaperLib.FirstOrder.Language.Theory
  (HilbertProves IsSyntacticallyConsistent isSyntacticallyConsistent_iff
    isSyntacticallyConsistent_iff_isSatisfiable)

/-! ### 1. Appendix A: Self-Fulfilling and Self-Falsifying Predicates -/

/-- The tautological predicate `&0 =' &0` is self-fulfilling with respect to every theory `T`. -/
theorem isSelfFulfilling_eq_self (T : Language.arithmetic.Theory) :
    IsSelfFulfilling T ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' &0) := by
  rw [isSelfFulfilling_iff]
  intro ψ _
  rw [realize_substNumeral_nat_iff]
  simp

/-- **Self-Fulfillingness of `Pr_P` (Löb's Answer to Henkin's Problem, Appendix A)**: if
`peanoTheory ⊆ P.theory` and `peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)`, then
`P.provSigma1Formula` is self-fulfilling with respect to `P.theory` (indeed every sentence saying
about itself that it is `P`-provable is `P`-provable). -/
theorem isSelfFulfilling_provSigma1Formula {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)) :
    IsSelfFulfilling P.theory P.provSigma1Formula := by
  rw [isSelfFulfilling_iff]
  intro ψ hsays
  have himp : P.theory ⊨ᵇ (substNumeral P.provSigma1Formula (encodeSentence ψ) ⟹ ψ) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      have hm := (saysAboutSelf_iff.mp hsays).realize_sentence M
      rw [Sentence.realize_iff] at hm
      rw [Sentence.realize_imp]
      exact hm.mpr
  have hprov : P.theory ⊨ᵇ ψ := P.models_of_models_provSigma1Formula_imp hsub hPA himp
  rw [realize_substNumeral_nat_iff, P.realize_provSigma1Formula_iff_models]
  exact hprov

/-- **Self-Fulfillingness of `¬Pr_P` (Gödel's First Incompleteness Proof, Appendix A)**: if `P` is
syntactically consistent and `P.theory` entails `robinsonQ` (`∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ`),
then `∼P.provSigma1Formula` is self-fulfilling with respect to `P.theory`. -/
theorem isSelfFulfilling_not_provSigma1Formula {P : ArithTheoryPresentation}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ) (hcons : IsSyntacticallyConsistent P.theory) :
    IsSelfFulfilling P.theory (∼P.provSigma1Formula) := by
  rw [isSelfFulfilling_iff]
  intro ψ hsays
  rw [realize_substNumeral_nat_iff, BoundedFormula.realize_not,
    P.realize_provSigma1Formula_iff_models]
  intro hmod
  have hq := P.models_robinsonQ_provSigma1Formula_of_models hmod
  obtain ⟨M⟩ := isSyntacticallyConsistent_iff_isSatisfiable.mp hcons
  have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
    (hQ σ hσ).realize_sentence M
  have hMprov : ↑M ⊨ substNumeral P.provSigma1Formula (encodeSentence ψ) :=
    hq.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
  have hm := (saysAboutSelf_iff.mp hsays).realize_sentence M
  rw [Sentence.realize_iff, realize_substNumeral_evalNumeral_iff, BoundedFormula.realize_not] at hm
  rw [realize_substNumeral_evalNumeral_iff] at hMprov
  exact (hm.mp (hmod.realize_sentence M)) hMprov

/-- Unary refutability predicate `Pr_P(#¬x)` (`refutableFormula P`). -/
@[nolint defsWithUnderscore]
noncomputable def refutableFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∃' (negCodeFormula.substBound ![&0, &1] ⊓ P.provSigma1Formula.substBound ![&1])

/-- Definitional equation unfolding `refutableFormula`. -/
theorem refutableFormula_def (P : ArithTheoryPresentation) :
    refutableFormula P =
      ∃' (negCodeFormula.substBound ![&0, &1] ⊓ P.provSigma1Formula.substBound ![&1]) := by rfl

/-- Over `ℕ`, `refutableFormula P` at `encodeSentence σ` holds iff `P.theory ⊨ᵇ ∼σ`. -/
@[simp, grind =]
theorem realize_refutableFormula_nat_iff (P : ArithTheoryPresentation)
    (σ : Language.arithmetic.Sentence) :
    (refutableFormula P).Realize Empty.elim ![encodeSentence σ] ↔ (P.theory ⊨ᵇ ∼σ) := by
  have h := realize_consistentWithFormula_nat_iff P σ
  rw [consistentWithFormula_def, ← refutableFormula_def, BoundedFormula.realize_not, not_iff_not]
    at h
  exact h

/-- **Self-Falsifyingness of Refutability `Pr_P(#¬x)` (Appendix A)**: if `P` is syntactically
consistent and `P.theory` entails `robinsonQ`, then `refutableFormula P` is self-falsifying with
respect to `P.theory`. -/
theorem isSelfFalsifying_refutableFormula {P : ArithTheoryPresentation}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ) (hcons : IsSyntacticallyConsistent P.theory) :
    IsSelfFalsifying P.theory (refutableFormula P) := by
  rw [isSelfFalsifying_iff]
  intro ψ hsays
  rw [realize_substNumeral_nat_iff, realize_refutableFormula_nat_iff]
  intro href
  have hq_prov : robinsonQ ⊨ᵇ substNumeral P.provSigma1Formula (encodeSentence (∼ψ)) :=
    P.models_robinsonQ_provSigma1Formula_of_models href
  have hnat_nc : negCodeFormula.Realize Empty.elim ![encodeSentence ψ, encodeSentence (∼ψ)] := by
    rw [realize_negCodeFormula_iff, ← negCode_def, encodeSentence_def,
      negCode_encodeBoundedFormula, ← encodeSentence_def]
  obtain ⟨M⟩ := isSyntacticallyConsistent_iff_isSatisfiable.mp hcons
  have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
    (hQ σ hσ).realize_sentence M
  have _ : ↑M ⊨ theoryR := models_theoryR_of_models_robinsonQ ↑M
  have hMprov : P.provSigma1Formula.Realize Empty.elim ![evalNumeral (↑M) (encodeSentence (∼ψ))] :=
    (realize_substNumeral_evalNumeral_iff _ _).mp
      (hq_prov.realize_sentence (Theory.ModelType.of robinsonQ ↑M))
  have hMnc : negCodeFormula.Realize Empty.elim
      ![evalNumeral (↑M) (encodeSentence ψ), evalNumeral (↑M) (encodeSentence (∼ψ))] := by
    have hm := (realize_isOrderDelta0_evalNumeral_iff (M := ↑M) isOrderDelta0_negCodeFormula
      ![encodeSentence ψ, encodeSentence (∼ψ)]).mpr hnat_nc
    convert hm using 1
    ext i; fin_cases i <;> rfl
  have hMref : ↑M ⊨ substNumeral (refutableFormula P) (encodeSentence ψ) := by
    rw [realize_substNumeral_evalNumeral_iff]
    simp only [refutableFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_substBound]
    refine ⟨evalNumeral (↑M) (encodeSentence (∼ψ)), ?_, ?_⟩
    · convert hMnc using 1
      ext i; fin_cases i <;> simp
    · convert hMprov using 1
      ext i; fin_cases i; simp
  have hMiff := (saysAboutSelf_iff.mp hsays).realize_sentence M
  rw [Sentence.realize_iff] at hMiff
  have hMψ : M ⊨ ψ := hMiff.mpr hMref
  have hMnψ : M ⊨ ∼ψ := href.realize_sentence M
  rw [Sentence.realize_not] at hMnψ
  exact hMnψ hMψ

private lemma peanoTheory_models_refutableFormula_iff_provFormula_not (P : ArithTheoryPresentation)
    (ψ : Language.arithmetic.Sentence) :
    peanoTheory ⊨ᵇ
      (substNumeral (refutableFormula P) (encodeSentence ψ) ⇔
        substNumeral P.provFormula (encodeSentence (∼ψ))) := by
  have hnat_nc : negCodeFormula.Realize Empty.elim ![encodeSentence ψ, encodeSentence (∼ψ)] := by
    rw [realize_negCodeFormula_iff, ← negCode_def, encodeSentence_def,
      negCode_encodeBoundedFormula, ← encodeSentence_def]
  refine Theory.models_sentence_iff.mpr fun M ↦ ?_
  let _ := commSemiringOfPaMinus ↑M; let _ := linearOrderOfPaMinus ↑M
  let _ := compatibleArithmeticOfPaMinus ↑M
  have _ : ↑M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory ↑M
  have _ : ↑M ⊨ theoryR := models_theoryR_of_models_robinsonQ ↑M
  have hMnc : negCodeFormula.Realize Empty.elim
      ![(encodeSentence ψ : ↑M), (encodeSentence (∼ψ) : ↑M)] := by
    have hm := (realize_isOrderDelta0_evalNumeral_iff (M := ↑M) isOrderDelta0_negCodeFormula
      ![encodeSentence ψ, encodeSentence (∼ψ)]).mpr hnat_nc
    convert hm using 1
    ext i; fin_cases i <;> simp
  have heq := (realize_all1_M (M := ↑M) _).mp
    (P.peanoTheory_models_provSigma1Formula_iff.realize_sentence M)
  obtain ⟨y₀, _, hy₀_uniq⟩ :=
    isProvablyFunctional_negCodeFormula.existsUnique (M := ↑M) (encodeSentence ψ : ↑M)
  have hy₀_eq : (encodeSentence (∼ψ) : ↑M) = y₀ := hy₀_uniq _ hMnc
  rw [Sentence.realize_iff, realize_substNumeral_iff, realize_substNumeral_iff]
  simp only [refutableFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_subst2_M, realize_subst1_M, realize_bvar_M, fin_snoc_1, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨y, hny, hpy⟩
    have hy_eq : y = (encodeSentence (∼ψ) : ↑M) := (hy₀_uniq y hny).trans hy₀_eq.symm
    subst hy_eq
    exact ((BoundedFormula.realize_iff).mp (heq _)).mp hpy
  · intro hp
    exact ⟨(encodeSentence (∼ψ) : ↑M), hMnc, ((BoundedFormula.realize_iff).mp (heq _)).mpr hp⟩

/-- **Self-Falsifyingness of `consistentWithFormula` (`¬Pr_P(#¬x)`) via Gödel's Second
Incompleteness Theorem (Appendix A)**: if `peanoTheory ⊆ P.theory` and
`peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)`, then `consistentWithFormula P` is
self-falsifying with respect to `P.theory` (in fact `P.theory ⊨ᵇ ∼ψ` whenever
`SaysAboutSelf P.theory ψ (consistentWithFormula P)`). -/
theorem isSelfFalsifying_consistentWithFormula {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)) :
    IsSelfFalsifying P.theory (consistentWithFormula P) := by
  rw [isSelfFalsifying_iff]
  intro ψ hsays
  rw [realize_substNumeral_nat_iff, realize_consistentWithFormula_nat_iff, not_not]
  by_contra hnot_ref
  let Q := P.addSentence ψ
  have hQ_th : Q.theory = insert ψ P.theory := by dsimp [Q]; rw [P.addSentence_def]
  have hQ_sat : Q.theory.IsSatisfiable := by
    by_contra hnsat
    have hinc : ¬ IsSyntacticallyConsistent Q.theory := fun hc ↦
      hnsat (isSyntacticallyConsistent_iff_isSatisfiable.mp hc)
    rw [isSyntacticallyConsistent_iff, not_not, hQ_th,
      HilbertProves.deduction_iff] at hinc
    exact hnot_ref (HilbertProves.models hinc)
  have hQ_sub : peanoTheory ⊆ Q.theory := hsub.trans (by rw [hQ_th]; exact Set.subset_insert _ _)
  have hQ_PA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ Q.axiomFormula) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      have hm := hPA.realize_sentence M
      rw [realize_all1_M] at hm ⊢; intro x
      have hx := hm x
      rw [BoundedFormula.realize_imp] at hx ⊢
      intro hpx
      dsimp [Q]; rw [P.addSentence_def, BoundedFormula.realize_sup]
      exact Or.inl (hx hpx)
  have hQ_con : Q.theory ⊨ᵇ Q.conSentence := by
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    have hMP : ↑M ⊨ P.theory := (M.is_model).mono (by rw [hQ_th]; exact Set.subset_insert _ _)
    have hMPA : ↑M ⊨ peanoTheory := hMP.mono hsub
    let MPA : peanoTheory.ModelType := Theory.ModelType.of peanoTheory ↑M
    have hMψ : ↑M ⊨ ψ := Theory.realize_sentence_of_mem Q.theory
      (by rw [hQ_th]; exact Set.mem_insert _ _)
    have hMsays := (saysAboutSelf_iff.mp hsays).realize_sentence (Theory.ModelType.of P.theory ↑M)
    rw [Sentence.realize_iff] at hMsays
    have hMcw : ↑M ⊨ substNumeral (consistentWithFormula P) (encodeSentence ψ) := hMsays.mp hMψ
    rw [realize_substNumeral_evalNumeral_iff, consistentWithFormula_def, ← refutableFormula_def,
      BoundedFormula.realize_not, ← realize_substNumeral_evalNumeral_iff] at hMcw
    have href_iff := (peanoTheory_models_refutableFormula_iff_provFormula_not P ψ).realize_sentence
      MPA
    rw [Sentence.realize_iff] at href_iff
    have hnprov : ¬ (↑M ⊨ substNumeral P.provFormula (encodeSentence (∼ψ))) :=
      fun hp ↦ hMcw (href_iff.mpr hp)
    have hcon_iff := (P.models_conAddSentence_iff_not_provFormula_not ψ).realize_sentence MPA
    rw [Sentence.realize_iff, Sentence.realize_not, P.conAddSentence_def] at hcon_iff
    exact hcon_iff.mpr hnprov
  exact Q.not_models_conSentence_of_isSatisfiable hQ_sub hQ_PA hQ_sat hQ_con

/-- Unary axiomatic decidability predicate `Pr_P(x) ∨ Pr_P(#¬x)` (`decidableFormula P`, Appendix A).
-/
@[nolint defsWithUnderscore]
noncomputable def decidableFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  P.provSigma1Formula ⊔ refutableFormula P

/-- Definitional equation unfolding `decidableFormula`. -/
theorem decidableFormula_def (P : ArithTheoryPresentation) :
    decidableFormula P = P.provSigma1Formula ⊔ refutableFormula P := by rfl

/-- Over `ℕ`, `decidableFormula P` at `encodeSentence σ` holds iff `(P.theory ⊨ᵇ σ)` or
`(P.theory ⊨ᵇ ∼σ)`. -/
@[simp, grind =]
theorem realize_decidableFormula_nat_iff (P : ArithTheoryPresentation)
    (σ : Language.arithmetic.Sentence) :
    (decidableFormula P).Realize Empty.elim ![encodeSentence σ] ↔
      (P.theory ⊨ᵇ σ) ∨ (P.theory ⊨ᵇ ∼σ) := by
  rw [decidableFormula_def, BoundedFormula.realize_sup, P.realize_provSigma1Formula_iff_models,
    realize_refutableFormula_nat_iff]

/-- **Provability from Self-Attributed Decidability via Gödel's Second Incompleteness Theorem
(Appendix A)**: if `peanoTheory ⊆ P.theory` and
`peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)`, then any sentence `ψ` saying in
`P.theory` about itself that it is `P`-decidable (`SaysAboutSelf P.theory ψ (decidableFormula P)`)
is in fact `P`-provable (`P.theory ⊨ᵇ ψ`), because `P + ∼ψ` proves its own consistency and is
therefore inconsistent. -/
theorem models_of_saysAboutSelf_decidableFormula {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula))
    {ψ : Language.arithmetic.Sentence}
    (hsays : SaysAboutSelf P.theory ψ (decidableFormula P)) :
    P.theory ⊨ᵇ ψ := by
  by_contra hunprov
  let Q := P.addSentence (∼ψ)
  have hQ_th : Q.theory = insert (∼ψ) P.theory := by dsimp [Q]; rw [P.addSentence_def]
  have hQ_sat : Q.theory.IsSatisfiable := by
    by_contra hnsat
    have hinc : ¬ IsSyntacticallyConsistent Q.theory := fun hc ↦
      hnsat (isSyntacticallyConsistent_iff_isSatisfiable.mp hc)
    rw [isSyntacticallyConsistent_iff, not_not, hQ_th,
      HilbertProves.deduction_iff] at hinc
    have hmod_nn : P.theory ⊨ᵇ ((∼ψ) ⟹ ⊥) := HilbertProves.models hinc
    refine hunprov (Theory.models_sentence_iff.mpr fun M ↦ ?_)
    have hm := hmod_nn.realize_sentence M
    rw [Sentence.realize_imp, Sentence.realize_not] at hm
    by_contra hn
    exact BoundedFormula.realize_bot.mp (hm hn)
  have hQ_sub : peanoTheory ⊆ Q.theory := hsub.trans (by rw [hQ_th]; exact Set.subset_insert _ _)
  have hQ_PA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ Q.axiomFormula) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      have hm := hPA.realize_sentence M
      rw [realize_all1_M] at hm ⊢; intro x
      have hx := hm x
      rw [BoundedFormula.realize_imp] at hx ⊢
      intro hpx
      dsimp [Q]; rw [P.addSentence_def, BoundedFormula.realize_sup]
      exact Or.inl (hx hpx)
  have hdne : P.theory ⊨ᵇ ((∼∼ψ) ⟹ ψ) := Theory.models_sentence_iff.mpr fun M ↦ by
    simp only [Sentence.realize_imp, Sentence.realize_not, not_not]
    exact id
  have hdne_pa : peanoTheory ⊨ᵇ substNumeral P.provFormula (encodeSentence ((∼∼ψ) ⟹ ψ)) :=
    P.models_provFormula_of_models hdne
  have hQ_con : Q.theory ⊨ᵇ Q.conSentence := by
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    have hMP : ↑M ⊨ P.theory := (M.is_model).mono (by rw [hQ_th]; exact Set.subset_insert _ _)
    have hMPA : ↑M ⊨ peanoTheory := hMP.mono hsub
    let MPA : peanoTheory.ModelType := Theory.ModelType.of peanoTheory ↑M
    have hMnψ : ↑M ⊨ ∼ψ := Theory.realize_sentence_of_mem Q.theory
      (by rw [hQ_th]; exact Set.mem_insert _ _)
    rw [Sentence.realize_not] at hMnψ
    have hMsays := (saysAboutSelf_iff.mp hsays).realize_sentence (Theory.ModelType.of P.theory ↑M)
    rw [Sentence.realize_iff, realize_substNumeral_evalNumeral_iff, decidableFormula_def,
      BoundedFormula.realize_sup] at hMsays
    have hnprov_s1 :
        ¬ P.provSigma1Formula.Realize Empty.elim ![evalNumeral (↑M) (encodeSentence ψ)] :=
      fun hp ↦ hMnψ (hMsays.mpr (Or.inl hp))
    have heq := (realize_all1_M (M := ↑M) _).mp
      (P.peanoTheory_models_provSigma1Formula_iff.realize_sentence MPA)
      (evalNumeral (↑M) (encodeSentence ψ))
    rw [BoundedFormula.realize_iff] at heq
    have hnprov_ψ : ¬ (↑M ⊨ substNumeral P.provFormula (encodeSentence ψ)) := by
      rw [realize_substNumeral_evalNumeral_iff]
      exact fun hp ↦ hnprov_s1 (heq.mpr hp)
    have hmp := (P.models_provFormula_mp (σ := ∼∼ψ) (τ := ψ)).realize_sentence MPA
    simp only [Sentence.realize_imp] at hmp
    have hnprov_nnψ : ¬ (↑M ⊨ substNumeral P.provFormula (encodeSentence (∼∼ψ))) :=
      fun hp ↦ hnprov_ψ (hmp (hdne_pa.realize_sentence MPA) hp)
    have hcon_iff := (P.models_conAddSentence_iff_not_provFormula_not (∼ψ)).realize_sentence MPA
    rw [Sentence.realize_iff, Sentence.realize_not, P.conAddSentence_def] at hcon_iff
    exact hcon_iff.mpr hnprov_nnψ
  exact Q.not_models_conSentence_of_isSatisfiable hQ_sub hQ_PA hQ_sat hQ_con

/-- **Self-Fulfillingness of Axiomatic Decidability `decidableFormula P` (Appendix A)**: if
`peanoTheory ⊆ P.theory` and `peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)`, then
`decidableFormula P` is self-fulfilling with respect to `P.theory`. -/
theorem isSelfFulfilling_decidableFormula {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)) :
    IsSelfFulfilling P.theory (decidableFormula P) := by
  rw [isSelfFulfilling_iff]
  intro ψ hsays
  rw [realize_substNumeral_nat_iff, realize_decidableFormula_nat_iff]
  exact Or.inl (models_of_saysAboutSelf_decidableFormula hsub hPA hsays)

/-! ### 2. Appendix A Proposition and Non-Examples -/

/-- **Appendix A Proposition**: let `T` be a theory whose models satisfy
`robinsonQ` (`∀ σ ∈ robinsonQ, T ⊨ᵇ σ`, in particular whenever `robinsonQ ⊆ T` or
`peanoTheory ⊆ T`), let `Δ` be a self-fulfilling predicate (`IsSelfFulfilling T Δ`), and let `Θ` be
a self-falsifying predicate (`IsSelfFalsifying T Θ`) with respect to `T`. Then the following three
conditions are equivalent:
- `(i)` `ℕ ⊨ T` (soundness of `T`),
- `(ii)` `∀ ψ, SaysAboutSelf T ψ Δ → ℕ ⊨ ψ`,
- `(iii)` `∀ ψ, SaysAboutSelf T ψ Θ → ¬ (ℕ ⊨ ψ)`. -/
theorem tfae_sound_selfFulfilling_selfFalsifying {T : Language.arithmetic.Theory}
    (hQ : ∀ σ ∈ robinsonQ, T ⊨ᵇ σ) {Δ Θ : Language.arithmetic.BoundedFormula Empty 1}
    (hΔ : IsSelfFulfilling T Δ) (hΘ : IsSelfFalsifying T Θ) :
    List.TFAE
      [ℕ ⊨ T,
       ∀ ψ : Language.arithmetic.Sentence, SaysAboutSelf T ψ Δ → ℕ ⊨ ψ,
       ∀ ψ : Language.arithmetic.Sentence, SaysAboutSelf T ψ Θ → ¬ (ℕ ⊨ ψ)] := by
  have htr : ∀ {τ : Language.arithmetic.Sentence}, ((robinsonQ ∪ T) ⊨ᵇ τ) ↔ (T ⊨ᵇ τ) := fun {τ} ↦ by
    simp only [Theory.models_sentence_iff]
    constructor
    · intro h M
      have hMT : ↑M ⊨ T := M.is_model
      have hMQ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
        (hQ σ hσ).realize_sentence M
      have _ : ↑M ⊨ (robinsonQ ∪ T) := Theory.model_union_iff.mpr ⟨hMQ, hMT⟩
      exact h (Theory.ModelType.of (robinsonQ ∪ T) ↑M)
    · intro h M
      have _ : ↑M ⊨ T := (M.is_model).mono Set.subset_union_right
      exact h (Theory.ModelType.of T ↑M)
  tfae_have 1 → 2 := fun hsound ψ hsays ↦ by
    have _ : ℕ ⊨ T := hsound
    exact realize_of_saysAboutSelf_sound hsays ((isSelfFulfilling_iff.mp hΔ) ψ hsays)
  tfae_have 2 → 1 := fun hall ↦ by
    rw [Theory.model_iff]
    intro φ hφ_mem
    by_contra hfalse
    have hprov : T ⊨ᵇ φ := Theory.models_sentence_iff.mpr fun M ↦
      Theory.realize_sentence_of_mem T hφ_mem
    obtain ⟨ψ, hsays', hnat⟩ := exists_saysAboutSelf_and_iff_not_of_unsound
      (T := robinsonQ ∪ T) Set.subset_union_left (htr.mpr hprov) hfalse Δ
    have hsays : SaysAboutSelf T ψ Δ := by
      rw [saysAboutSelf_iff] at hsays' ⊢
      exact htr.mp hsays'
    have hψ_true : ℕ ⊨ ψ := hall ψ hsays
    have hΔ_true : ℕ ⊨ substNumeral Δ (encodeSentence ψ) := (isSelfFulfilling_iff.mp hΔ) ψ hsays
    rw [Sentence.realize_iff, Sentence.realize_not] at hnat
    exact (hnat.mp hψ_true) hΔ_true
  tfae_have 1 → 3 := fun hsound ψ hsays hψ_true ↦ by
    have _ : ℕ ⊨ T := hsound
    exact (isSelfFalsifying_iff.mp hΘ) ψ hsays
      (realize_substNumeral_of_saysAboutSelf_sound hsays hψ_true)
  tfae_have 3 → 1 := fun hall ↦ by
    rw [Theory.model_iff]
    intro φ hφ_mem
    by_contra hfalse
    have hprov : T ⊨ᵇ φ := Theory.models_sentence_iff.mpr fun M ↦
      Theory.realize_sentence_of_mem T hφ_mem
    obtain ⟨ψ, hsays', hnat⟩ := exists_saysAboutSelf_and_iff_not_of_unsound
      (T := robinsonQ ∪ T) Set.subset_union_left (htr.mpr hprov) hfalse Θ
    have hsays : SaysAboutSelf T ψ Θ := by
      rw [saysAboutSelf_iff] at hsays' ⊢
      exact htr.mp hsays'
    have hΘ_false : ¬ (ℕ ⊨ substNumeral Θ (encodeSentence ψ)) :=
      (isSelfFalsifying_iff.mp hΘ) ψ hsays
    rw [Sentence.realize_iff, Sentence.realize_not] at hnat
    exact hall ψ hsays (hnat.mpr hΘ_false)
  tfae_finish

/-- Code-level predicate asserting that `c` is the Gödel code of a universal sentence `∀' φ`. -/
@[nolint defsWithUnderscore]
def IsUniversalSentenceCode (c : ℕ) : Prop :=
  c.unpair.1 = 4 ∧ IsFormulaCode 1 c.unpair.2

/-- Definitional equation unfolding `IsUniversalSentenceCode`. -/
theorem isUniversalSentenceCode_def (c : ℕ) :
    IsUniversalSentenceCode c = (c.unpair.1 = 4 ∧ IsFormulaCode 1 c.unpair.2) := by rfl

/-- `IsUniversalSentenceCode` is primitive recursive. -/
theorem primrecPred_isUniversalSentenceCode : PrimrecPred IsUniversalSentenceCode := by
  have h1 : PrimrecPred (fun c : ℕ ↦ c.unpair.1 = 4) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 4)
  have h2 : PrimrecPred (fun c : ℕ ↦ IsFormulaCode 1 c.unpair.2) :=
    PrimrecRel.comp primrecRel_isFormulaCode (Primrec.const 1) (Primrec.snd.comp Primrec.unpair)
  exact h1.and h2

/-- Strong `IsOrderSigma1` unary formula recognizing Gödel codes of universal sentences `∀' φ`
(Appendix A). -/
@[nolint defsWithUnderscore]
noncomputable def universalSentenceFormula : Language.arithmetic.BoundedFormula Empty 1 :=
  (exists_isOrderSigma1_strong_of_primrecPred primrecPred_isUniversalSentenceCode).choose

/-- Definitional equation unfolding `universalSentenceFormula`. -/
theorem universalSentenceFormula_def :
    universalSentenceFormula =
      (exists_isOrderSigma1_strong_of_primrecPred primrecPred_isUniversalSentenceCode).choose := by
  rfl

/-- Over `ℕ`, `universalSentenceFormula` at `encodeSentence σ` holds iff `σ = ∀' φ` for some unary
formula `φ`. -/
@[simp, grind =]
theorem realize_universalSentenceFormula_nat_iff (σ : Language.arithmetic.Sentence) :
    universalSentenceFormula.Realize Empty.elim ![encodeSentence σ] ↔
      ∃ φ : Language.arithmetic.BoundedFormula Empty 1, σ = ∀' φ := by
  have hnat := (exists_isOrderSigma1_strong_of_primrecPred
    primrecPred_isUniversalSentenceCode).choose_spec.choose_spec.2.2.2.2.2 (encodeSentence σ)
  change universalSentenceFormula.Realize Empty.elim ![encodeSentence σ] ↔
    IsUniversalSentenceCode (encodeSentence σ) at hnat
  rw [hnat, isUniversalSentenceCode_def]
  constructor
  · rintro ⟨h1, φ, hφ⟩
    have hpair : encodeSentence (∀' φ) = encodeSentence σ := by
      rw [encodeSentence_def, ← allCode_encodeBoundedFormula, allCode_def, hφ, ← h1,
        Nat.pair_unpair]
    exact ⟨φ, (encodeSentence_injective hpair).symm⟩
  · rintro ⟨φ, rfl⟩
    have hcode : encodeSentence (∀' φ) = Nat.pair 4 (encodeBoundedFormula φ) := by
      rw [encodeSentence_def, ← allCode_encodeBoundedFormula, allCode_def]
    rw [hcode]
    exact ⟨by simp, φ, by simp⟩

/-- Code-level predicate asserting that `c` is the Gödel code of an existential sentence `∃' φ`
(`∼(∀' ∼φ)`). -/
@[nolint defsWithUnderscore]
def IsExistentialSentenceCode (c : ℕ) : Prop :=
  c.unpair.1 = 3 ∧ c.unpair.2.unpair.2 = botCode ∧
    c.unpair.2.unpair.1.unpair.1 = 4 ∧
    c.unpair.2.unpair.1.unpair.2.unpair.1 = 3 ∧
    c.unpair.2.unpair.1.unpair.2.unpair.2.unpair.2 = botCode ∧
    IsFormulaCode 1 c.unpair.2.unpair.1.unpair.2.unpair.2.unpair.1

/-- Definitional equation unfolding `IsExistentialSentenceCode`. -/
theorem isExistentialSentenceCode_def (c : ℕ) :
    IsExistentialSentenceCode c =
      (c.unpair.1 = 3 ∧ c.unpair.2.unpair.2 = botCode ∧
        c.unpair.2.unpair.1.unpair.1 = 4 ∧
        c.unpair.2.unpair.1.unpair.2.unpair.1 = 3 ∧
        c.unpair.2.unpair.1.unpair.2.unpair.2.unpair.2 = botCode ∧
        IsFormulaCode 1 c.unpair.2.unpair.1.unpair.2.unpair.2.unpair.1) := by rfl

/-- `IsExistentialSentenceCode` is primitive recursive. -/
theorem primrecPred_isExistentialSentenceCode : PrimrecPred IsExistentialSentenceCode := by
  have u1 : Primrec (fun c : ℕ ↦ c.unpair.1) := Primrec.fst.comp Primrec.unpair
  have u2 : Primrec (fun c : ℕ ↦ c.unpair.2) := Primrec.snd.comp Primrec.unpair
  have p1 : PrimrecPred (fun c : ℕ ↦ c.unpair.1 = 3) := Primrec.eq.comp u1 (Primrec.const 3)
  have p2 : PrimrecPred (fun c : ℕ ↦ c.unpair.2.unpair.2 = botCode) :=
    Primrec.eq.comp (u2.comp u2) (Primrec.const botCode)
  have v1 : Primrec (fun c : ℕ ↦ c.unpair.2.unpair.1) := u1.comp u2
  have p3 : PrimrecPred (fun c : ℕ ↦ c.unpair.2.unpair.1.unpair.1 = 4) :=
    Primrec.eq.comp (u1.comp v1) (Primrec.const 4)
  have v2 : Primrec (fun c : ℕ ↦ c.unpair.2.unpair.1.unpair.2) := u2.comp v1
  have p4 : PrimrecPred (fun c : ℕ ↦ c.unpair.2.unpair.1.unpair.2.unpair.1 = 3) :=
    Primrec.eq.comp (u1.comp v2) (Primrec.const 3)
  have v3 : Primrec (fun c : ℕ ↦ c.unpair.2.unpair.1.unpair.2.unpair.2) := u2.comp v2
  have p5 : PrimrecPred (fun c : ℕ ↦ c.unpair.2.unpair.1.unpair.2.unpair.2.unpair.2 = botCode) :=
    Primrec.eq.comp (u2.comp v3) (Primrec.const botCode)
  have p6 : PrimrecPred (fun c : ℕ ↦
      IsFormulaCode 1 c.unpair.2.unpair.1.unpair.2.unpair.2.unpair.1) :=
    PrimrecRel.comp primrecRel_isFormulaCode (Primrec.const 1) (u1.comp v3)
  exact p1.and (p2.and (p3.and (p4.and (p5.and p6))))

/-- Strong `IsOrderSigma1` unary formula recognizing Gödel codes of existential sentences `∃' φ`
(Appendix A). -/
@[nolint defsWithUnderscore]
noncomputable def existentialSentenceFormula : Language.arithmetic.BoundedFormula Empty 1 :=
  (exists_isOrderSigma1_strong_of_primrecPred primrecPred_isExistentialSentenceCode).choose

/-- Definitional equation unfolding `existentialSentenceFormula`. -/
theorem existentialSentenceFormula_def :
    existentialSentenceFormula =
      (exists_isOrderSigma1_strong_of_primrecPred
        primrecPred_isExistentialSentenceCode).choose := by rfl

/-- Over `ℕ`, `existentialSentenceFormula` at `encodeSentence σ` holds iff `σ = ∃' φ` for some
unary formula `φ`. -/
@[simp, grind =]
theorem realize_existentialSentenceFormula_nat_iff (σ : Language.arithmetic.Sentence) :
    existentialSentenceFormula.Realize Empty.elim ![encodeSentence σ] ↔
      ∃ φ : Language.arithmetic.BoundedFormula Empty 1, σ = ∃' φ := by
  have hnat := (exists_isOrderSigma1_strong_of_primrecPred
    primrecPred_isExistentialSentenceCode).choose_spec.choose_spec.2.2.2.2.2 (encodeSentence σ)
  change existentialSentenceFormula.Realize Empty.elim ![encodeSentence σ] ↔
    IsExistentialSentenceCode (encodeSentence σ) at hnat
  rw [hnat, isExistentialSentenceCode_def]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, φ, hφ⟩
    have hex_code : encodeSentence (∃' φ) =
        Nat.pair 3 (Nat.pair (Nat.pair 4 (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ) botCode)))
          botCode) := rfl
    have hpair : encodeSentence (∃' φ) = encodeSentence σ := by
      let c := encodeSentence σ
      have hc5 : Nat.pair (encodeBoundedFormula φ) botCode =
          c.unpair.2.unpair.1.unpair.2.unpair.2 := by
        rw [hφ, ← h5, Nat.pair_unpair]
      have hc4 : Nat.pair 3 (Nat.pair (encodeBoundedFormula φ) botCode) =
          c.unpair.2.unpair.1.unpair.2 := by
        rw [hc5, ← h4, Nat.pair_unpair]
      have hc3 : Nat.pair 4 (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ) botCode)) =
          c.unpair.2.unpair.1 := by
        rw [hc4, ← h3, Nat.pair_unpair]
      have hc2 :
          Nat.pair (Nat.pair 4 (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ) botCode))) botCode =
          c.unpair.2 := by
        rw [hc3, ← h2, Nat.pair_unpair]
      rw [hex_code, hc2, ← h1, Nat.pair_unpair]
    exact ⟨φ, (encodeSentence_injective hpair).symm⟩
  · rintro ⟨φ, rfl⟩
    have hex_code : encodeSentence (∃' φ) =
        Nat.pair 3 (Nat.pair (Nat.pair 4 (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ) botCode)))
          botCode) := rfl
    rw [hex_code]
    refine ⟨by simp, by simp, by simp, by simp, by simp, φ, by simp⟩

/-- **Appendix A Non-Example 1 (`universalSentenceFormula`)**: for any theory `T` whose models
satisfy `peanoTheory` (`∀ σ ∈ peanoTheory, T ⊨ᵇ σ`, in particular `peanoTheory` itself and every
consistent or inconsistent extension of `peanoTheory`), the predicate "is a universal sentence" is
neither self-fulfilling nor self-falsifying with respect to `T`. -/
theorem neither_selfFulfilling_nor_selfFalsifying_universalSentenceFormula
    {T : Language.arithmetic.Theory} (hPA : ∀ σ ∈ peanoTheory, T ⊨ᵇ σ) :
    ¬ IsSelfFulfilling T universalSentenceFormula ∧
      ¬ IsSelfFalsifying T universalSentenceFormula := by
  have hspec := (exists_isOrderSigma1_strong_of_primrecPred
    primrecPred_isUniversalSentenceCode).choose_spec.choose_spec
  refine ⟨fun hsf ↦ ?_, fun hsfa ↦ ?_⟩
  · let ψ₀ : Language.arithmetic.Sentence := ⊥
    have hn_nat : ¬ (ℕ ⊨ substNumeral universalSentenceFormula (encodeSentence ψ₀)) := by
      rw [realize_substNumeral_nat_iff, realize_universalSentenceFormula_nat_iff]
      rintro ⟨φ, h⟩
      have henc : encodeSentence ψ₀ = encodeSentence (∀' φ) := congrArg encodeSentence h
      have h0 : encodeSentence ψ₀ = Nat.pair 0 0 := rfl
      have h4 : encodeSentence (∀' φ) = Nat.pair 4 (encodeBoundedFormula φ) := rfl
      rw [h0, h4] at henc
      have hfst := congrArg (fun x ↦ x.unpair.1) henc
      simp at hfst
    have hn_code : ¬ IsUniversalSentenceCode (encodeSentence ψ₀) := fun hc ↦ hn_nat <| by
      rw [realize_substNumeral_nat_iff]
      exact (hspec.2.2.2.2.2 (encodeSentence ψ₀)).mpr hc
    have hpa_not : peanoTheory ⊨ᵇ ∼(substNumeral universalSentenceFormula (encodeSentence ψ₀)) :=
      hspec.2.2.2.2.1 (encodeSentence ψ₀) hn_code
    have hsays : SaysAboutSelf T ψ₀ universalSentenceFormula :=
      saysAboutSelf_iff.mpr <| Theory.models_sentence_iff.mpr fun M ↦ by
        have _ : ↑M ⊨ peanoTheory := (Theory.model_iff peanoTheory).mpr fun σ hσ ↦
          (hPA σ hσ).realize_sentence M
        have hMn := hpa_not.realize_sentence (Theory.ModelType.of peanoTheory ↑M)
        rw [Sentence.realize_not] at hMn
        rw [Sentence.realize_iff]
        exact ⟨fun hc ↦ False.elim (BoundedFormula.realize_bot.mp hc),
          fun hc ↦ False.elim (hMn hc)⟩
    exact hn_nat ((isSelfFulfilling_iff.mp hsf) ψ₀ hsays)
  · let ψ₁ : Language.arithmetic.Sentence :=
      ∀' ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' &0)
    have hp_nat : ℕ ⊨ substNumeral universalSentenceFormula (encodeSentence ψ₁) := by
      rw [realize_substNumeral_nat_iff, realize_universalSentenceFormula_nat_iff]
      exact ⟨(&0 =' &0), rfl⟩
    have hp_code : IsUniversalSentenceCode (encodeSentence ψ₁) := by
      rw [realize_substNumeral_nat_iff] at hp_nat
      exact (hspec.2.2.2.2.2 (encodeSentence ψ₁)).mp hp_nat
    have hpa_pos : peanoTheory ⊨ᵇ substNumeral universalSentenceFormula (encodeSentence ψ₁) :=
      hspec.2.2.2.1 (encodeSentence ψ₁) hp_code
    have hsays : SaysAboutSelf T ψ₁ universalSentenceFormula :=
      saysAboutSelf_iff.mpr <| Theory.models_sentence_iff.mpr fun M ↦ by
        have _ : ↑M ⊨ peanoTheory := (Theory.model_iff peanoTheory).mpr fun σ hσ ↦
          (hPA σ hσ).realize_sentence M
        have hMp := hpa_pos.realize_sentence (Theory.ModelType.of peanoTheory ↑M)
        have hMψ₁ : ↑M ⊨ ψ₁ := by
          simp [ψ₁, Sentence.Realize, Formula.Realize]
        rw [Sentence.realize_iff]
        exact ⟨fun _ ↦ hMp, fun _ ↦ hMψ₁⟩
    exact (isSelfFalsifying_iff.mp hsfa) ψ₁ hsays hp_nat

/-- **Appendix A Non-Example 2 (`existentialSentenceFormula`)**: for any theory `T` whose models
satisfy `peanoTheory` (`∀ σ ∈ peanoTheory, T ⊨ᵇ σ`), the predicate "is an existential sentence" is
neither self-fulfilling nor self-falsifying with respect to `T`. -/
theorem neither_selfFulfilling_nor_selfFalsifying_existentialSentenceFormula
    {T : Language.arithmetic.Theory} (hPA : ∀ σ ∈ peanoTheory, T ⊨ᵇ σ) :
    ¬ IsSelfFulfilling T existentialSentenceFormula ∧
      ¬ IsSelfFalsifying T existentialSentenceFormula := by
  have hspec := (exists_isOrderSigma1_strong_of_primrecPred
    primrecPred_isExistentialSentenceCode).choose_spec.choose_spec
  refine ⟨fun hsf ↦ ?_, fun hsfa ↦ ?_⟩
  · let ψ₀ : Language.arithmetic.Sentence := ⊥
    have hn_nat : ¬ (ℕ ⊨ substNumeral existentialSentenceFormula (encodeSentence ψ₀)) := by
      rw [realize_substNumeral_nat_iff, realize_existentialSentenceFormula_nat_iff]
      rintro ⟨φ, h⟩
      have henc : encodeSentence ψ₀ = encodeSentence (∃' φ) := congrArg encodeSentence h
      have h0 : encodeSentence ψ₀ = Nat.pair 0 0 := rfl
      have h3 : encodeSentence (∃' φ) =
          Nat.pair 3 (Nat.pair (Nat.pair 4 (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ) botCode)))
            botCode) := rfl
      rw [h0, h3] at henc
      have hfst := congrArg (fun x ↦ x.unpair.1) henc
      simp at hfst
    have hn_code : ¬ IsExistentialSentenceCode (encodeSentence ψ₀) := fun hc ↦ hn_nat <| by
      rw [realize_substNumeral_nat_iff]
      exact (hspec.2.2.2.2.2 (encodeSentence ψ₀)).mpr hc
    have hpa_not : peanoTheory ⊨ᵇ ∼(substNumeral existentialSentenceFormula (encodeSentence ψ₀)) :=
      hspec.2.2.2.2.1 (encodeSentence ψ₀) hn_code
    have hsays : SaysAboutSelf T ψ₀ existentialSentenceFormula :=
      saysAboutSelf_iff.mpr <| Theory.models_sentence_iff.mpr fun M ↦ by
        have _ : ↑M ⊨ peanoTheory := (Theory.model_iff peanoTheory).mpr fun σ hσ ↦
          (hPA σ hσ).realize_sentence M
        have hMn := hpa_not.realize_sentence (Theory.ModelType.of peanoTheory ↑M)
        rw [Sentence.realize_not] at hMn
        rw [Sentence.realize_iff]
        exact ⟨fun hc ↦ False.elim (BoundedFormula.realize_bot.mp hc),
          fun hc ↦ False.elim (hMn hc)⟩
    exact hn_nat ((isSelfFulfilling_iff.mp hsf) ψ₀ hsays)
  · let ψ₁ : Language.arithmetic.Sentence :=
      ∃' ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' &0)
    have hp_nat : ℕ ⊨ substNumeral existentialSentenceFormula (encodeSentence ψ₁) := by
      rw [realize_substNumeral_nat_iff, realize_existentialSentenceFormula_nat_iff]
      exact ⟨(&0 =' &0), rfl⟩
    have hp_code : IsExistentialSentenceCode (encodeSentence ψ₁) := by
      rw [realize_substNumeral_nat_iff] at hp_nat
      exact (hspec.2.2.2.2.2 (encodeSentence ψ₁)).mp hp_nat
    have hpa_pos : peanoTheory ⊨ᵇ substNumeral existentialSentenceFormula (encodeSentence ψ₁) :=
      hspec.2.2.2.1 (encodeSentence ψ₁) hp_code
    have hsays : SaysAboutSelf T ψ₁ existentialSentenceFormula :=
      saysAboutSelf_iff.mpr <| Theory.models_sentence_iff.mpr fun M ↦ by
        have _ : ↑M ⊨ peanoTheory := (Theory.model_iff peanoTheory).mpr fun σ hσ ↦
          (hPA σ hσ).realize_sentence M
        have hMp := hpa_pos.realize_sentence (Theory.ModelType.of peanoTheory ↑M)
        have hMψ₁ : ↑M ⊨ ψ₁ := by
          rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
          exact ⟨evalNumeral (↑M) 0, by simp⟩
        rw [Sentence.realize_iff]
        exact ⟨fun _ ↦ hMp, fun _ ↦ hMψ₁⟩
    exact (isSelfFalsifying_iff.mp hsfa) ψ₁ hsays hp_nat

/-! ### 3. Appendix B: False Gödelian Sentences -/

/-- Binary union of two `ArithTheoryPresentation`s `P₁` and `P₂` (`unionPresentation P₁ P₂`), with
theory `P₁.theory ∪ P₂.theory` and axiom formula `P₁.axiomFormula ⊔ P₂.axiomFormula`. -/
@[nolint defsWithUnderscore]
def unionPresentation (P₁ P₂ : ArithTheoryPresentation) : ArithTheoryPresentation where
  theory := P₁.theory ∪ P₂.theory
  axiomFormula := P₁.axiomFormula ⊔ P₂.axiomFormula
  isOrderSigma1_axiomFormula := P₁.isOrderSigma1_axiomFormula.sup P₂.isOrderSigma1_axiomFormula
  realize_axiomFormula_iff c := by
    rw [BoundedFormula.realize_sup, P₁.realize_axiomFormula_iff, P₂.realize_axiomFormula_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨σ, h1, h2⟩ ↦ ⟨σ, Or.inl h1, h2⟩)
        (fun ⟨σ, h1, h2⟩ ↦ ⟨σ, Or.inr h1, h2⟩),
      fun ⟨σ, h12, h2⟩ ↦ h12.elim (fun h1 ↦ Or.inl ⟨σ, h1, h2⟩)
        (fun h1 ↦ Or.inr ⟨σ, h1, h2⟩)⟩

/-- Underlying theory of `unionPresentation P₁ P₂`. -/
@[simp, grind =]
theorem unionPresentation_theory (P₁ P₂ : ArithTheoryPresentation) :
    (unionPresentation P₁ P₂).theory = P₁.theory ∪ P₂.theory := by rfl

/-- Axiom formula of `unionPresentation P₁ P₂`. -/
@[simp, grind =]
theorem unionPresentation_axiomFormula (P₁ P₂ : ArithTheoryPresentation) :
    (unionPresentation P₁ P₂).axiomFormula = P₁.axiomFormula ⊔ P₂.axiomFormula := by rfl

private lemma realize_provAddCodeFormula_eq_addSentence_any (P : ArithTheoryPresentation)
    {M : Type*} [Language.arithmetic.Structure M]
    (θ : Language.arithmetic.Sentence) (x : M) :
    P.provAddCodeFormula.Realize Empty.elim ![evalNumeral M (encodeSentence θ), x] ↔
      (P.addSentence θ).provFormula.Realize Empty.elim ![x] := by
  rw [P.provAddCodeFormula_def, (P.addSentence θ).provFormula_def]
  simp only [BoundedFormula.realize_ex]
  refine exists_congr fun p ↦ ?_
  rw [ArithTheoryPresentation.prfAddCodeFormula, ArithTheoryPresentation.prfFormula_def,
    ArithTheoryPresentation.prfFormulaOf, ArithTheoryPresentation.addSentence]
  dsimp only [bdExLe, bdAllLe, Term.le]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_substBound, ArithTheoryPresentation.prfStepWith,
    ArithTheoryPresentation.addCodeAxiomFormula, Term.realize_var, Sum.elim_inr,
    Function.comp_def, realize_natCast_eq_evalNumeral,
    FirstOrder.Language.Relations.boundedFormula₂, BoundedFormula.realize_rel]
  have hz : ∀ {n₁ n₂ : ℕ} (v₁ : Fin n₁ → M) (v₂ : Fin n₂ → M),
      Term.realize (Sum.elim Empty.elim v₁) (0 : Language.arithmetic.Term (Empty ⊕ Fin n₁)) =
        Term.realize (Sum.elim Empty.elim v₂) (0 : Language.arithmetic.Term (Empty ⊕ Fin n₂)) := by
    intro _ _ _ _
    simp only [OfNat.ofNat, Zero.zero, Term.realize_constants]
  refine exists_congr fun L ↦ and_congr ?_ (exists_congr fun c ↦ and_congr ?_ ?_)
  · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j <;> rfl
  · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j <;> rfl
  · refine and_congr (and_congr ?_ (exists_congr fun eL ↦ and_congr ?_ ?_))
      (forall_congr' fun i ↦ imp_congr ?_
        (exists_congr fun e ↦ exists_congr fun k ↦ exists_congr fun f ↦
          and_congr (and_congr ?_ ?_) ?_))
    · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j <;> rfl
    · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j
      · exact hz _ _
      · rfl
      · rfl
    · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j <;> rfl
    · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j
      · rfl
      · simp
    · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j <;> rfl
    · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j <;> rfl
    · simp only [or_assoc]
      refine or_congr (and_congr ?_ (or_congr ?_ ?_))
        (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))
      · exact iff_of_eq (congrArg _ (hz _ _))
      · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j; rfl
      · rfl
      · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j <;> rfl
      · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j <;> rfl
      · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j <;> rfl
      · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j <;> rfl
      · refine iff_of_eq (congrArg _ ?_); ext j; fin_cases j <;> rfl

/-- **Appendix B Proposition (Proposition 2, `robinsonQ` / `provFormula` form)**: for any
arithmetically presented theory `P` whose theory entails `robinsonQ`
(`∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ`) and any sentence `φ`, `φ` is `P`-unprovable (`¬ (P.theory ⊨ᵇ φ)`)
if and only if there exists a syntactically consistent arithmetically presented extension `P'` of
`P` (`P.theory ⊆ P'.theory`) in which `φ` satisfies the Gödelian biconditional with respect to
`P'.provFormula`. -/
theorem unprovable_iff_exists_consistent_ext_godelian_provFormula
    {P : ArithTheoryPresentation} (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ)
    (φ : Language.arithmetic.Sentence) :
    ¬ (P.theory ⊨ᵇ φ) ↔
      ∃ P' : ArithTheoryPresentation,
        P.theory ⊆ P'.theory ∧
        IsSyntacticallyConsistent P'.theory ∧
        (P'.theory ⊨ᵇ (φ ⇔ ∼(substNumeral P'.provFormula (encodeSentence φ)))) := by
  constructor
  · intro hunprov
    let ψ : Language.arithmetic.BoundedFormula Empty 1 :=
      weakenLast φ ⇔
        ∼(P.provAddCodeFormula.substBound
          ![&0, ((encodeSentence φ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 1))])
    obtain ⟨θ, hq_diag⟩ := exists_robinsonQ_diagonal_fixedPoint ψ
    let P' := P.addSentence θ
    have hP'_th : P'.theory = insert θ P.theory := by dsimp [P']; rw [P.addSentence_def]
    have hP'_sub : P.theory ⊆ P'.theory := by rw [hP'_th]; exact Set.subset_insert _ _
    have hq_iff_prov : robinsonQ ⊨ᵇ
        ((P.provAddCodeFormula.substBound
            ![((encodeSentence θ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0)),
              ((encodeSentence φ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0))]) ⇔
          substNumeral P'.provFormula (encodeSentence φ)) := by
      refine Theory.models_sentence_iff.mpr fun M ↦ ?_
      rw [Sentence.realize_iff, realize_substNumeral_evalNumeral_iff]
      simp only [Sentence.Realize, Formula.Realize, realize_substBound,
        Subsingleton.elim (default : Empty → ↑M) Empty.elim]
      have harg : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim default)
          (![((encodeSentence θ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0)),
            ((encodeSentence φ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0))] i)) =
          ![evalNumeral (↑M) (encodeSentence θ),
            evalNumeral (↑M) (encodeSentence φ)] := by
        ext i; fin_cases i <;> simp [realize_natCast_eq_evalNumeral]
      rw [harg]
      exact realize_provAddCodeFormula_eq_addSentence_any P θ
        (evalNumeral (↑M) (encodeSentence φ))
    have hq_θ_iff : robinsonQ ⊨ᵇ
        (θ ⇔ (φ ⇔ ∼(substNumeral P'.provFormula (encodeSentence φ)))) := by
      refine Theory.models_sentence_iff.mpr fun M ↦ ?_
      have hd := hq_diag.realize_sentence M
      have hp := hq_iff_prov.realize_sentence M
      rw [Sentence.realize_iff, realize_substNumeral_evalNumeral_iff] at hd
      rw [Sentence.realize_iff] at hp ⊢
      have hψM : ψ.Realize Empty.elim ![evalNumeral (↑M) (encodeSentence θ)] ↔
          ((↑M ⊨ φ) ↔ ¬ (↑M ⊨ P.provAddCodeFormula.substBound
            ![((encodeSentence θ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0)),
              ((encodeSentence φ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0))])) := by
        simp only [ψ, BoundedFormula.realize_iff, realize_weakenLast, BoundedFormula.realize_not,
          realize_substBound]
        refine iff_congr ?_ (not_congr ?_)
        · rw [Sentence.Realize, Formula.Realize]
          exact iff_of_eq (by convert rfl)
        · simp only [Sentence.Realize, Formula.Realize, realize_substBound,
            Subsingleton.elim (default : Empty → ↑M) Empty.elim]
          refine iff_of_eq (congrArg (P.provAddCodeFormula.Realize Empty.elim) ?_)
          ext i; fin_cases i <;> simp [realize_natCast_eq_evalNumeral]
      rw [hψM] at hd
      rw [Sentence.realize_iff, Sentence.realize_not]
      exact hd.trans (iff_congr Iff.rfl (not_congr hp))
    have hgodel :
        P'.theory ⊨ᵇ (φ ⇔ ∼(substNumeral P'.provFormula (encodeSentence φ))) := by
      refine Theory.models_sentence_iff.mpr fun M ↦ ?_
      have _ : ↑M ⊨ P.theory := (M.is_model).mono hP'_sub
      have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
        (hQ σ hσ).realize_sentence (Theory.ModelType.of P.theory ↑M)
      have hMθ : ↑M ⊨ θ := Theory.realize_sentence_of_mem P'.theory
        (by rw [hP'_th]; exact Set.mem_insert _ _)
      have hiff := hq_θ_iff.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
      rw [Sentence.realize_iff] at hiff
      exact hiff.mp hMθ
    have hcons : IsSyntacticallyConsistent P'.theory := by
      by_contra hinc
      rw [isSyntacticallyConsistent_iff, not_not] at hinc
      have hP'_φ : P'.theory ⊨ᵇ φ := Theory.models_sentence_iff.mpr fun M ↦
        False.elim (by simpa using (HilbertProves.models hinc).realize_sentence M)
      have hq_prov : robinsonQ ⊨ᵇ substNumeral P'.provFormula (encodeSentence φ) :=
        P'.models_robinsonQ_provFormula_of_models hP'_φ
      have hnotθ : P.theory ⊨ᵇ ∼θ := by
        rw [hP'_th, HilbertProves.deduction_iff] at hinc
        have hm := HilbertProves.models hinc
        exact Theory.models_sentence_iff.mpr fun M ↦ hm.realize_sentence M
      refine hunprov (Theory.models_sentence_iff.mpr fun M ↦ ?_)
      have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
        (hQ σ hσ).realize_sentence M
      let MQ : robinsonQ.ModelType := Theory.ModelType.of robinsonQ ↑M
      have hiff := hq_θ_iff.realize_sentence MQ
      have hp := hq_prov.realize_sentence MQ
      have hnθ := hnotθ.realize_sentence M
      rw [Sentence.realize_iff, Sentence.realize_iff, Sentence.realize_not] at hiff
      rw [Sentence.realize_not] at hnθ
      by_contra hnφ
      exact hnθ (hiff.mpr ⟨fun hc ↦ False.elim (hnφ hc), fun hnc ↦ False.elim (hnc hp)⟩)
    exact ⟨P', hP'_sub, hcons, hgodel⟩
  · rintro ⟨P', hP'_sub, hcons, hgodel⟩ hprov
    have hprov' : P'.theory ⊨ᵇ φ := Theory.models_sentence_iff.mpr fun M ↦ by
      have _ : ↑M ⊨ P.theory := (M.is_model).mono hP'_sub
      exact hprov.realize_sentence (Theory.ModelType.of P.theory ↑M)
    have hq := P'.models_robinsonQ_provFormula_of_models hprov'
    obtain ⟨M⟩ := isSyntacticallyConsistent_iff_isSatisfiable.mp hcons
    have _ : ↑M ⊨ P.theory := (M.is_model).mono hP'_sub
    have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
      (hQ σ hσ).realize_sentence (Theory.ModelType.of P.theory ↑M)
    have hMp : ↑M ⊨ substNumeral P'.provFormula (encodeSentence φ) :=
      hq.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
    have hm := hgodel.realize_sentence M
    rw [Sentence.realize_iff, Sentence.realize_not] at hm
    exact (hm.mp (hprov'.realize_sentence M)) hMp

/-- **Appendix B Proposition (Proposition 2, `IsGodelianSentence` / `provSigma1Formula` form)**:
for any arithmetically presented theory `P` whose theory entails `peanoTheory`
(`∀ σ ∈ peanoTheory, P.theory ⊨ᵇ σ`) and any sentence `φ`, `φ` is `P`-unprovable
(`¬ (P.theory ⊨ᵇ φ)`) if and only if `φ` is a Gödelian sentence of some syntactically consistent
arithmetically presented extension `P'` of `P` (`P.theory ⊆ P'.theory`). -/
theorem unprovable_iff_exists_consistent_ext_godelian {P : ArithTheoryPresentation}
    (hPA : ∀ σ ∈ peanoTheory, P.theory ⊨ᵇ σ) (φ : Language.arithmetic.Sentence) :
    ¬ (P.theory ⊨ᵇ φ) ↔
      ∃ P' : ArithTheoryPresentation,
        P.theory ⊆ P'.theory ∧
        IsSyntacticallyConsistent P'.theory ∧
        IsGodelianSentence P' φ := by
  constructor
  · intro hunprov
    let ψ : Language.arithmetic.BoundedFormula Empty 1 :=
      weakenLast φ ⇔
        ∼(P.provAddCodeSigma1Formula.substBound
          ![&0, ((encodeSentence φ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 1))])
    obtain ⟨θ, hpa_diag⟩ := exists_pa_diagonal_fixedPoint ψ
    let P' := P.addSentence θ
    have hP'_th : P'.theory = insert θ P.theory := by dsimp [P']; rw [P.addSentence_def]
    have hP'_sub : P.theory ⊆ P'.theory := by rw [hP'_th]; exact Set.subset_insert _ _
    have hpa_iff_prov : peanoTheory ⊨ᵇ
        ((P.provAddCodeSigma1Formula.substBound
            ![((encodeSentence θ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0)),
              ((encodeSentence φ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0))]) ⇔
          substNumeral P'.provSigma1Formula (encodeSentence φ)) := by
      refine Theory.models_sentence_iff.mpr fun M ↦ ?_
      let _ := commSemiringOfPaMinus ↑M; let _ := linearOrderOfPaMinus ↑M
      let _ := compatibleArithmeticOfPaMinus ↑M
      have _ : ↑M ⊨ peanoTheory := M.is_model
      have heq1 := (realize_alls_iff (M := ↑M) _).mp
        (P.peanoTheory_models_provAddCodeSigma1Formula_iff.realize_sentence M)
        ![(encodeSentence θ : ↑M), (encodeSentence φ : ↑M)]
      have heq2 := P.realize_provAddCodeFormula_eq_addSentence (M := ↑M) θ (encodeSentence φ : ↑M)
      have heq3 := (realize_all1_M (M := ↑M) _).mp
        (P'.peanoTheory_models_provSigma1Formula_iff.realize_sentence M)
        (encodeSentence φ : ↑M)
      rw [BoundedFormula.realize_iff] at heq1 heq3
      rw [Sentence.realize_iff, realize_substNumeral_iff]
      have hlhs : (M ⊨ P.provAddCodeSigma1Formula.substBound
          ![((encodeSentence θ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0)),
            ((encodeSentence φ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0))]) ↔
          P.provAddCodeSigma1Formula.Realize Empty.elim
            ![(encodeSentence θ : ↑M), (encodeSentence φ : ↑M)] := by
        simp only [Sentence.Realize, Formula.Realize, realize_substBound,
          Subsingleton.elim (default : Empty → ↑M) Empty.elim]
        refine iff_of_eq (congrArg (P.provAddCodeSigma1Formula.Realize Empty.elim) ?_)
        ext i; fin_cases i <;> simp
      exact hlhs.trans (heq1.trans (heq2.trans heq3.symm))
    have hpa_θ_iff : peanoTheory ⊨ᵇ
        (θ ⇔ (φ ⇔ ∼(substNumeral P'.provSigma1Formula (encodeSentence φ)))) := by
      refine Theory.models_sentence_iff.mpr fun M ↦ ?_
      have hd := hpa_diag.realize_sentence M
      have hp := hpa_iff_prov.realize_sentence M
      rw [Sentence.realize_iff, realize_substNumeral_evalNumeral_iff] at hd
      rw [Sentence.realize_iff] at hp ⊢
      have hψM : ψ.Realize Empty.elim ![evalNumeral (↑M) (encodeSentence θ)] ↔
          ((↑M ⊨ φ) ↔ ¬ (↑M ⊨ P.provAddCodeSigma1Formula.substBound
            ![((encodeSentence θ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0)),
              ((encodeSentence φ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0))])) := by
        simp only [ψ, BoundedFormula.realize_iff, realize_weakenLast, BoundedFormula.realize_not,
          realize_substBound]
        refine iff_congr ?_ (not_congr ?_)
        · rw [Sentence.Realize, Formula.Realize]
          exact iff_of_eq (by convert rfl)
        · simp only [Sentence.Realize, Formula.Realize, realize_substBound,
            Subsingleton.elim (default : Empty → ↑M) Empty.elim]
          refine iff_of_eq (congrArg (P.provAddCodeSigma1Formula.Realize Empty.elim) ?_)
          ext i; fin_cases i <;> simp [realize_natCast_eq_evalNumeral]
      rw [hψM] at hd
      rw [Sentence.realize_iff, Sentence.realize_not]
      exact hd.trans (iff_congr Iff.rfl (not_congr hp))
    have hgodel : IsGodelianSentence P' φ := by
      rw [isGodelianSentence_iff]
      refine Theory.models_sentence_iff.mpr fun M ↦ ?_
      have _ : ↑M ⊨ P.theory := (M.is_model).mono hP'_sub
      have hMPA : ↑M ⊨ peanoTheory := (Theory.model_iff peanoTheory).mpr fun σ hσ ↦
        (hPA σ hσ).realize_sentence (Theory.ModelType.of P.theory ↑M)
      have hMθ : ↑M ⊨ θ := Theory.realize_sentence_of_mem P'.theory
        (by rw [hP'_th]; exact Set.mem_insert _ _)
      have hiff := hpa_θ_iff.realize_sentence (Theory.ModelType.of peanoTheory ↑M)
      rw [Sentence.realize_iff] at hiff
      exact hiff.mp hMθ
    have hcons : IsSyntacticallyConsistent P'.theory := by
      by_contra hinc
      rw [isSyntacticallyConsistent_iff, not_not] at hinc
      have hP'_φ : P'.theory ⊨ᵇ φ := Theory.models_sentence_iff.mpr fun M ↦
        False.elim (by simpa using (HilbertProves.models hinc).realize_sentence M)
      have hq_prov : robinsonQ ⊨ᵇ substNumeral P'.provSigma1Formula (encodeSentence φ) :=
        P'.models_robinsonQ_provSigma1Formula_of_models hP'_φ
      have hpa_prov : peanoTheory ⊨ᵇ substNumeral P'.provSigma1Formula (encodeSentence φ) :=
        Theory.models_sentence_iff.mpr fun M ↦ by
          have hMpaMinus : ↑M ⊨ paMinusTheory := (M.is_model).mono paMinusTheory_subset_peanoTheory
          have _ : ↑M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
          exact hq_prov.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
      have hnotθ : P.theory ⊨ᵇ ∼θ := by
        rw [hP'_th, HilbertProves.deduction_iff] at hinc
        have hm := HilbertProves.models hinc
        exact Theory.models_sentence_iff.mpr fun M ↦ hm.realize_sentence M
      refine hunprov (Theory.models_sentence_iff.mpr fun M ↦ ?_)
      have hMPA : ↑M ⊨ peanoTheory := (Theory.model_iff peanoTheory).mpr fun σ hσ ↦
        (hPA σ hσ).realize_sentence M
      let MPA : peanoTheory.ModelType := Theory.ModelType.of peanoTheory ↑M
      have hiff := hpa_θ_iff.realize_sentence MPA
      have hp := hpa_prov.realize_sentence MPA
      have hnθ := hnotθ.realize_sentence M
      rw [Sentence.realize_iff, Sentence.realize_iff, Sentence.realize_not] at hiff
      rw [Sentence.realize_not] at hnθ
      by_contra hnφ
      exact hnθ (hiff.mpr ⟨fun hc ↦ False.elim (hnφ hc), fun hnc ↦ False.elim (hnc hp)⟩)
    exact ⟨P', hP'_sub, hcons, hgodel⟩
  · rintro ⟨P', hP'_sub, hcons, hgodel⟩ hprov
    have hprov' : P'.theory ⊨ᵇ φ := Theory.models_sentence_iff.mpr fun M ↦ by
      have _ : ↑M ⊨ P.theory := (M.is_model).mono hP'_sub
      exact hprov.realize_sentence (Theory.ModelType.of P.theory ↑M)
    have hq := P'.models_robinsonQ_provSigma1Formula_of_models hprov'
    obtain ⟨M⟩ := isSyntacticallyConsistent_iff_isSatisfiable.mp hcons
    have _ : ↑M ⊨ P.theory := (M.is_model).mono hP'_sub
    have hMPA : ↑M ⊨ peanoTheory := (Theory.model_iff peanoTheory).mpr fun σ hσ ↦
      (hPA σ hσ).realize_sentence (Theory.ModelType.of P.theory ↑M)
    have hMpaMinus : ↑M ⊨ paMinusTheory := hMPA.mono paMinusTheory_subset_peanoTheory
    have _ : ↑M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
    have hMp : ↑M ⊨ substNumeral P'.provSigma1Formula (encodeSentence φ) :=
      hq.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
    have hm := (isGodelianSentence_iff.mp hgodel).realize_sentence M
    rw [Sentence.realize_iff, Sentence.realize_not] at hm
    exact (hm.mp (hprov'.realize_sentence M)) hMp

/-- **Appendix B Corollary (Corollary 1)**: for every sound arithmetically presented theory `S`
(`ℕ ⊨ S.theory`) and every false sentence `φ` (`¬ (ℕ ⊨ φ)`), there exists a syntactically
consistent arithmetically presented extension `P'` of `S` (`S.theory ⊆ P'.theory`) such that `φ`
is a Gödelian sentence of `P'` (`IsGodelianSentence P' φ`). -/
theorem exists_consistent_ext_godelian_of_sound_of_false (S : ArithTheoryPresentation)
    [ℕ ⊨ S.theory] {φ : Language.arithmetic.Sentence} (hfalse : ¬ (ℕ ⊨ φ)) :
    ∃ P' : ArithTheoryPresentation,
      S.theory ⊆ P'.theory ∧
      IsSyntacticallyConsistent P'.theory ∧
      IsGodelianSentence P' φ := by
  let P₀ := unionPresentation S peanoPresentation
  have hP₀_th : P₀.theory = S.theory ∪ peanoTheory := by
    simp [P₀, peanoPresentation_def]
  have hsub_PA : peanoTheory ⊆ P₀.theory := by
    rw [hP₀_th]; exact Set.subset_union_right
  have hsub_S : S.theory ⊆ P₀.theory := by
    rw [hP₀_th]; exact Set.subset_union_left
  have _ : ℕ ⊨ P₀.theory := by
    rw [hP₀_th]
    exact Theory.model_union_iff.mpr ⟨inferInstance, inferInstance⟩
  have hunprov : ¬ (P₀.theory ⊨ᵇ φ) := fun hmod ↦ hfalse (hmod.realize_sentence ℕ)
  have hPA_P₀ : ∀ σ ∈ peanoTheory, P₀.theory ⊨ᵇ σ := fun σ hσ ↦
    Theory.models_sentence_iff.mpr fun M ↦
      Theory.realize_sentence_of_mem P₀.theory (hsub_PA hσ)
  obtain ⟨P', hsub', hcons, hgodel⟩ :=
    (unprovable_iff_exists_consistent_ext_godelian (P := P₀) hPA_P₀ φ).mp hunprov
  exact ⟨P', hsub_S.trans hsub', hcons, hgodel⟩

/-! ### 4. Appendix C: $\Pi_3$-Soundness, $\Sigma_3$ Boundary, and Redundancy of `(5)` -/

/-- **Appendix C Proposition**: if `P` is an $\omega$-consistent arithmetically
presented theory whose models satisfy `robinsonQ` (`∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ`, in particular
whenever `robinsonQ ⊆ P.theory` or `peanoTheory ⊆ P.theory`), then:
1. every `P`-provable `IsArithPi 3` sentence `σ` is true in `ℕ`; and
2. every `IsArithPi 3` Gödelian sentence `G` of `P` is true in `ℕ`. -/
theorem pi3_soundness_and_godelian_of_omegaConsistent {P : ArithTheoryPresentation}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ) (hω : P.theory.OmegaConsistent) :
    (∀ σ : Language.arithmetic.Sentence, σ.IsArithPi 3 → (P.theory ⊨ᵇ σ) → ℕ ⊨ σ) ∧
    (∀ G : Language.arithmetic.Sentence, G.IsArithPi 3 → IsGodelianSentence P G → ℕ ⊨ G) := by
  let T' : Language.arithmetic.Theory := robinsonQ ∪ P.theory
  have htr : ∀ {τ : Language.arithmetic.Sentence}, (T' ⊨ᵇ τ) ↔ (P.theory ⊨ᵇ τ) := fun {τ} ↦ by
    simp only [Theory.models_sentence_iff]
    constructor
    · intro h M
      have hMP : ↑M ⊨ P.theory := M.is_model
      have hMQ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
        (hQ σ hσ).realize_sentence M
      have _ : ↑M ⊨ T' := Theory.model_union_iff.mpr ⟨hMQ, hMP⟩
      exact h (Theory.ModelType.of T' ↑M)
    · intro h M
      have _ : ↑M ⊨ P.theory := (M.is_model).mono Set.subset_union_right
      exact h (Theory.ModelType.of P.theory ↑M)
  have hω' : T'.OmegaConsistent := by
    rw [Theory.omegaConsistent_iff]
    intro φ hex hall
    exact (Theory.omegaConsistent_iff.mp hω) φ (htr.mp hex) fun n ↦ htr.mp (hall n)
  have hpi3 : ∀ σ : Language.arithmetic.Sentence, σ.IsArithPi 3 → (P.theory ⊨ᵇ σ) → ℕ ⊨ σ :=
    fun σ hσ hmod ↦ realize_of_models_isArithPi_three_of_robinsonQ
      Set.subset_union_left hω' hσ (htr.mpr hmod)
  refine ⟨hpi3, fun G hG hgodel ↦ ?_⟩
  have h5_prop : ℕ ⊨ substNumeral (∼P.provSigma1Formula) (encodeSentence G) :=
    (isSelfFulfilling_iff.mp
      (isSelfFulfilling_not_provSigma1Formula hQ hω.isSyntacticallyConsistent))
      G (isGodelianSentence_iff_saysAboutSelf.mp hgodel)
  have h5 : ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G)) := by
    rw [realize_substNumeral_nat_iff, BoundedFormula.realize_not] at h5_prop
    rw [Sentence.realize_not, realize_substNumeral_nat_iff]
    exact h5_prop
  have hs2 : (∼(substNumeral P.provSigma1Formula (encodeSentence G))).IsArithSigma 2 := by
    have hs1 : (substNumeral P.provSigma1Formula (encodeSentence G)).IsArithSigma 1 := by
      rw [substNumeral_def]
      exact ((IsAtomic.equal _ _).isOrderDelta0.isArithSigma 1 |>.inf
        P.isArithSigma_one_provSigma1Formula).ex
    exact hs1.not.isArithSigma_succ
  have himp_pi3 : (∼(substNumeral P.provSigma1Formula (encodeSentence G)) ⟹ G).IsArithPi 3 :=
    IsArithPi.imp (hs2.mono (by decide)) hG
  have himp_mod : P.theory ⊨ᵇ (∼(substNumeral P.provSigma1Formula (encodeSentence G)) ⟹ G) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      have hm := (isGodelianSentence_iff.mp hgodel).realize_sentence M
      rw [Sentence.realize_iff] at hm
      rw [Sentence.realize_imp]
      exact hm.mpr
  have hnat_imp := hpi3 _ himp_pi3 himp_mod
  rw [Sentence.realize_imp] at hnat_imp
  exact hnat_imp h5

/-- **Redundancy of Gödel's Premise `(5)` in `(4)-(5)-(6)` (Appendix C & Section 6)**: for any
$\omega$-consistent `P` whose theory entails `robinsonQ` and any `IsArithPi 3` (in particular
`IsArithPi 1`) sentence `G`, premise `(4)` `IsGodelianSentence P G` alone implies both `(5)`
`ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G))` (because `∼P.provSigma1Formula` is
self-fulfilling for consistent theories) and `(6)` `ℕ ⊨ G` — making premise `(5)` redundant. -/
theorem godel_5_and_6_of_4_of_omegaConsistent {P : ArithTheoryPresentation}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ) (hω : P.theory.OmegaConsistent)
    {G : Language.arithmetic.Sentence} (hG : G.IsArithPi 3) (h4 : IsGodelianSentence P G) :
    (ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G))) ∧ (ℕ ⊨ G) := by
  have h5_prop : ℕ ⊨ substNumeral (∼P.provSigma1Formula) (encodeSentence G) :=
    (isSelfFulfilling_iff.mp
      (isSelfFulfilling_not_provSigma1Formula hQ hω.isSyntacticallyConsistent))
      G (isGodelianSentence_iff_saysAboutSelf.mp h4)
  have h5 : ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G)) := by
    rw [realize_substNumeral_nat_iff, BoundedFormula.realize_not] at h5_prop
    rw [Sentence.realize_not, realize_substNumeral_nat_iff]
    exact h5_prop
  exact ⟨h5, (pi3_soundness_and_godelian_of_omegaConsistent hQ hω).2 G hG h4⟩

/-- Canonical arithmetical presentation of Kreisel's $\omega$-consistent, unsound extension
`PA + kreiselSentence` (Appendix C). -/
@[nolint defsWithUnderscore]
noncomputable def paAddKreiselPresentation : ArithTheoryPresentation :=
  peanoPresentation.addSentence kreiselSentence

/-- Definitional equation unfolding `paAddKreiselPresentation`. -/
theorem paAddKreiselPresentation_def :
    paAddKreiselPresentation = peanoPresentation.addSentence kreiselSentence := by rfl

/-- **Sharpness of Appendix C Proposition (Proposition 3): False $\Sigma_3$ Gödelian Sentence in an
$\omega$-Consistent Extension of `PA` (Appendix C)**: `paAddKreiselPresentation` extends
`peanoTheory`, is $\omega$-consistent, and possesses a syntactic `IsArithSigma 3` Gödelian sentence
`G` that is false in `ℕ` (`¬ (ℕ ⊨ G)`). -/
theorem exists_omegaConsistent_false_sigma3_godelianSentence :
    peanoTheory ⊆ paAddKreiselPresentation.theory ∧
    paAddKreiselPresentation.theory.OmegaConsistent ∧
    ∃ G : Language.arithmetic.Sentence,
      G.IsArithSigma 3 ∧
      IsGodelianSentence paAddKreiselPresentation G ∧
      ¬ (ℕ ⊨ G) := by
  have hth : paAddKreiselPresentation.theory = insert kreiselSentence peanoTheory := by
    rw [paAddKreiselPresentation_def, peanoPresentation.addSentence_def]
    simp [peanoPresentation_def]
  have hsub : peanoTheory ⊆ paAddKreiselPresentation.theory := by
    rw [hth]; exact Set.subset_insert _ _
  have hω : paAddKreiselPresentation.theory.OmegaConsistent := by
    rw [hth]; exact omegaConsistent_insert_kreiselSentence_peanoTheory
  have hQ : ∀ σ ∈ robinsonQ, paAddKreiselPresentation.theory ⊨ᵇ σ := fun σ hσ ↦
    Theory.models_sentence_iff.mpr fun M ↦ by
      have hMPA : ↑M ⊨ peanoTheory := (M.is_model).mono hsub
      have hMpaMinus : ↑M ⊨ paMinusTheory := hMPA.mono paMinusTheory_subset_peanoTheory
      have _ : ↑M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
      exact Theory.realize_sentence_of_mem robinsonQ hσ
  obtain ⟨γ, hγ_pi1, hγ_godel, _, _⟩ :=
    exists_diagonal_godelian_iff_consistent paAddKreiselPresentation hQ
  have hK_prov : paAddKreiselPresentation.theory ⊨ᵇ kreiselSentence := by
    rw [hth]
    exact Theory.models_sentence_iff.mpr fun M ↦
      Theory.realize_sentence_of_mem (insert kreiselSentence peanoTheory) (Set.mem_insert _ _)
  have hPA_sub : ∀ σ ∈ peanoTheory, paAddKreiselPresentation.theory ⊨ᵇ σ := fun σ hσ ↦
    Theory.models_sentence_iff.mpr fun M ↦
      Theory.realize_sentence_of_mem paAddKreiselPresentation.theory (hsub hσ)
  have hG_godel : IsGodelianSentence paAddKreiselPresentation (kreiselSentence ⊓ γ) :=
    hγ_godel.inf_of_models_of_peano hPA_sub hK_prov
  have hG_sig3 : (kreiselSentence ⊓ γ).IsArithSigma 3 :=
    isArithSigma_three_kreiselSentence.inf (hγ_pi1.isArithSigma_succ.mono (by decide))
  have hG_false : ¬ (ℕ ⊨ (kreiselSentence ⊓ γ)) := by
    rw [Sentence.realize_inf]
    exact fun h ↦ not_realize_kreiselSentence h.1
  exact ⟨hsub, hω, kreiselSentence ⊓ γ, hG_sig3, hG_godel, hG_false⟩

end Papers.arxiv_2311_06568
