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
# Gödel's `(4)-(5)-(6)` Argument, $\omega$-Consistency, and $\Pi_1$ Rescue

This module formalizes Section 4 of Kaave Lajevardi and Saeed Salehi,
*On a fallacy concerning I-am-unprovable sentences: what to take home from Gödel's introduction*
(`arXiv:2311.06568v1`):

1. **Subsections 4.1–4.2 (`(4)-(5)-(6)` and Gödel's Construction)**: for any consistent
   arithmetically presented theory `P` whose theory entails `robinsonQ`, diagonalization produces a
   syntactic `IsArithPi 1` sentence `G` satisfying `(4)` `IsGodelianSentence P G` and `(5)`
   `ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G))`; when `P.theory` is sound
   (`ℕ ⊨ P.theory`), `(4)` and `(5)` imply `(6)` `ℕ ⊨ G`.
2. **Subsection 4.3 ($\omega$-Consistency Hierarchy and Invalidation)**:
   - Strict hierarchy separating standard soundness (`ℕ ⊨ T`), `T.OmegaConsistent`, and
     `T.IsSyntacticallyConsistent` via `PA` (sound), `PA + kreiselSentence` ($\omega$-consistent
     but unsound), and `PA + ¬Con(PA)` (syntactically consistent but not $\omega$-consistent).
   - Invalidation of `(1)-(2)-(3)` under $\omega$-consistency: taking `T := PA + kreiselSentence`,
     `ψ := kreiselSentence`, and `Δ(x) := (x =' encodeSentence kreiselSentence)` makes `(1)`
     `SaysAboutSelf T ψ Δ` and `(2)` `ℕ ⊨ substNumeral Δ (encodeSentence ψ)` hold while `(3)`
     `ℕ ⊨ ψ` fails.
   - Validity of `(1)-(2)-(3)` under $\omega$-consistency when both `A` and `F` have syntactic
     complexity `IsArithPi 1` (`realize_of_saysAboutSelf_isArithPi_one_of_omegaConsistent`),
     together with applicability to Gödel's `G` and `∼P.provSigma1Formula`.
3. **Subsection 4.4 (Direct Self-Reference `(1'')`)**: Kripke–Visser constant-symbol expansion
   showing `(1'')-(2)-(3)` is unconditionally valid and non-vacuously realized via
   `kripkeVisserName` for unprovability in
   `(Language.lhomWithConstants Language.arithmetic Unit).onTheory P.theory` over `ℕ`.

## Main declarations

- `Papers.arxiv_2311_06568.exists_godel_4_5_of_consistent`,
  `Papers.arxiv_2311_06568.realize_godel_6_of_sound`:
  Gödel's `(4)` and `(5)` under consistency, and `(4) + (5) ⟹ (6)` under soundness.
- `Papers.arxiv_2311_06568.sound_omegaConsistent_consistent_strict_hierarchy`:
  strict separation of soundness, $\omega$-consistency, and consistency on extensions of `PA`.
- `Papers.arxiv_2311_06568.invalidation_scheme123_omegaConsistent`:
  Kreisel counterexample invalidating `(1)-(2)-(3)` for an $\omega$-consistent extension of `PA`.
- `Papers.arxiv_2311_06568.realize_of_saysAboutSelf_isArithPi_one_of_omegaConsistent`,
  `Papers.arxiv_2311_06568.realize_godel_6_of_omegaConsistent`:
  $\Pi_1$ validity of `(1)-(2)-(3)` and Gödel's `(4)-(5)-(6)` under $\omega$-consistency.
- `Papers.arxiv_2311_06568.provWithConstFormula`,
  `Papers.arxiv_2311_06568.provWithConstFormula_def`,
  `Papers.arxiv_2311_06568.isOrderSigma1_provWithConstFormula`,
  `Papers.arxiv_2311_06568.realize_provWithConstFormula_nat_iff`,
  `Papers.arxiv_2311_06568.exists_direct_unprovable_scheme_valid`:
  concrete semantic realization of Kripke–Visser direct self-reference `(1'')-(2)-(3)` for
  unprovability in `(lhomWithConstants Language.arithmetic Unit).onTheory P.theory`.

## Source correspondence

- Specification file: `main.tex`
- Subsections 4.1–4.2:
  `exists_godel_4_5_of_consistent`, `realize_godel_6_of_sound`.
- Subsection 4.3:
  `sound_omegaConsistent_consistent_strict_hierarchy`,
  `invalidation_scheme123_omegaConsistent`,
  `realize_of_saysAboutSelf_isArithPi_one_of_omegaConsistent`,
  `realize_godel_6_of_omegaConsistent`.
- Subsection 4.4:
  `provWithConstFormula`, `exists_direct_unprovable_scheme_valid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06568

open FirstOrder FirstOrder.Arithmetic
open FirstOrder.Language (Theory Sentence Formula Term LHom Constants BoundedFormula)
open FirstOrder.Language.Structure FirstOrder.Language.BoundedFormula
open PaperLib.FirstOrder.Language.Theory
  (IsSyntacticallyConsistent isSyntacticallyConsistent_iff_isSatisfiable)

/-! ### 1. Subsections 4.1–4.2: Gödel's `(4)-(5)-(6)` Argument and Soundness -/

/-- **Gödel's Premises `(4)` and `(5)` under Consistency (Subsections 4.1–4.2)**: if `P` is a
syntactically consistent arithmetically presented theory whose models satisfy `robinsonQ`
(`∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ`), then there exists a syntactic `IsArithPi 1` sentence `G`
satisfying `(4)` `IsGodelianSentence P G`, `(5)`
`ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G))`, and `¬ (P.theory ⊨ᵇ G)`. -/
theorem exists_godel_4_5_of_consistent {P : ArithTheoryPresentation}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ) (hcons : IsSyntacticallyConsistent P.theory) :
    ∃ G : Language.arithmetic.Sentence,
      G.IsArithPi 1 ∧
      IsGodelianSentence P G ∧
      (ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G))) ∧
      ¬ (P.theory ⊨ᵇ G) := by
  obtain ⟨G, hG, hQdiag⟩ := exists_robinsonQ_diagonal_fixedPoint_isArithPi (n := 1) (by decide)
    P.isArithPi_one_not_provSigma1Formula
  have hsays : SaysAboutSelf P.theory G (∼P.provSigma1Formula) :=
    saysAboutSelf_iff.mpr <| Theory.models_sentence_iff.mpr fun M ↦ by
      have hMQ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
        (hQ σ hσ).realize_sentence M
      exact hQdiag.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
  have hgodel : IsGodelianSentence P G := isGodelianSentence_iff_saysAboutSelf.mpr hsays
  have hunprov : ¬ (P.theory ⊨ᵇ G) := fun hmod ↦ by
    have hq := P.models_robinsonQ_provSigma1Formula_of_models hmod
    obtain ⟨M⟩ := isSyntacticallyConsistent_iff_isSatisfiable.mp hcons
    have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
      (hQ σ hσ).realize_sentence M
    have hMprov : ↑M ⊨ substNumeral P.provSigma1Formula (encodeSentence G) :=
      hq.realize_sentence (Theory.ModelType.of robinsonQ ↑M)
    have hMiff := (isGodelianSentence_iff.mp hgodel).realize_sentence M
    rw [Sentence.realize_iff, Sentence.realize_not] at hMiff
    exact (hMiff.mp (hmod.realize_sentence M)) hMprov
  have h5 : ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G)) := by
    rw [Sentence.realize_not, realize_substNumeral_nat_iff, P.realize_provSigma1Formula_iff_models]
    exact hunprov
  exact ⟨G, hG, hgodel, h5, hunprov⟩

/-- **Validity of Gödel's `(4)-(5)-(6)` under Soundness (Subsection 4.3)**: if `ℕ ⊨ P.theory`,
`(4)` `IsGodelianSentence P G`, and `(5)`
`ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G))`, then `(6)` `ℕ ⊨ G`. -/
theorem realize_godel_6_of_sound {P : ArithTheoryPresentation} (hsound : ℕ ⊨ P.theory)
    {G : Language.arithmetic.Sentence} (h4 : IsGodelianSentence P G)
    (h5 : ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G))) : ℕ ⊨ G := by
  have _ : ℕ ⊨ P.theory := hsound
  have hnat := (isGodelianSentence_iff.mp h4).realize_sentence ℕ
  rw [Sentence.realize_iff] at hnat
  exact hnat.mpr h5

/-! ### 2. Subsection 4.3: Strict Hierarchy and Invalidation under $\omega$-Consistency -/

/-- **Strict Separation of Soundness, $\omega$-Consistency, and Simple Consistency
(Subsection 4.3)**:
1. Every sound theory (`ℕ ⊨ T`) is $\omega$-consistent (`peanoTheory` witnesses both).
2. `insert kreiselSentence peanoTheory` is $\omega$-consistent yet unsound (`¬ (ℕ ⊨ ...)`).
3. Every $\omega$-consistent theory is syntactically consistent.
4. `insert (∼peanoPresentation.conSentence) peanoTheory` is syntactically consistent yet not
   $\omega$-consistent. -/
theorem sound_omegaConsistent_consistent_strict_hierarchy :
    ((ℕ ⊨ peanoTheory) ∧ peanoTheory.OmegaConsistent) ∧
    ((insert kreiselSentence peanoTheory).OmegaConsistent ∧
      ¬ (ℕ ⊨ (insert kreiselSentence peanoTheory : Language.arithmetic.Theory))) ∧
    (IsSyntacticallyConsistent (insert (∼peanoPresentation.conSentence) peanoTheory) ∧
      ¬ (insert (∼peanoPresentation.conSentence) peanoTheory).OmegaConsistent) := by
  refine ⟨⟨inferInstance, Theory.OmegaConsistent.of_models_nat peanoTheory⟩,
    ⟨omegaConsistent_insert_kreiselSentence_peanoTheory, fun hmod ↦
      not_realize_kreiselSentence ((Theory.model_insert_iff).mp hmod).1⟩, ?_⟩
  obtain ⟨hsat, hnω⟩ := not_omegaConsistent_peano_not_conSentence
  exact ⟨isSyntacticallyConsistent_iff_isSatisfiable.mpr hsat, hnω⟩

/-- **Invalidation of `(1)-(2)-(3)` for an $\omega$-Consistent Extension of `PA` (Subsection 4.3)**:
taking `T := insert kreiselSentence peanoTheory`, `ψ := kreiselSentence`, and
`Δ(x) := (&0 =' encodeSentence kreiselSentence)` gives an $\omega$-consistent theory `T ⊇ PA` for
which `(1)` `SaysAboutSelf T ψ Δ` and `(2)` `ℕ ⊨ substNumeral Δ (encodeSentence ψ)` hold while `(3)`
`ℕ ⊨ ψ` is false. -/
theorem invalidation_scheme123_omegaConsistent :
    let T : Language.arithmetic.Theory := insert kreiselSentence peanoTheory
    let ψ : Language.arithmetic.Sentence := kreiselSentence
    let Δ : Language.arithmetic.BoundedFormula Empty 1 :=
      (&0 =' ((encodeSentence kreiselSentence : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 1)))
    peanoTheory ⊆ T ∧
    T.OmegaConsistent ∧
    SaysAboutSelf T ψ Δ ∧
    (ℕ ⊨ substNumeral Δ (encodeSentence ψ)) ∧
    ¬ (ℕ ⊨ ψ) := by
  intro T ψ Δ
  refine ⟨Set.subset_insert _ _, omegaConsistent_insert_kreiselSentence_peanoTheory, ?_, ?_,
    not_realize_kreiselSentence⟩
  · rw [saysAboutSelf_iff]
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    have hMψ : M ⊨ ψ := Theory.realize_sentence_of_mem T (Set.mem_insert _ _)
    have hMΔ : M ⊨ substNumeral Δ (encodeSentence ψ) := by
      rw [realize_substNumeral_evalNumeral_iff]
      simp [Δ, ψ, realize_natCast_eq_evalNumeral]
    rw [Sentence.realize_iff]
    exact ⟨fun _ ↦ hMΔ, fun _ ↦ hMψ⟩
  · rw [realize_substNumeral_nat_iff]
    simp [Δ, ψ]

/-! ### 3. Subsection 4.3: Validity of `(1)-(2)-(3)` for $\Pi_1$ Sentences and Predicates -/

private lemma isArithSigma_two_substNumeral_of_isArithPi_one
    {F : Language.arithmetic.BoundedFormula Empty 1} (hF : F.IsArithPi 1) (c : ℕ) :
    (substNumeral F c).IsArithSigma 2 := by
  rw [substNumeral_def]
  have heq : ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) ='
      (c : Language.arithmetic.Term (Empty ⊕ Fin 1))).IsArithSigma 2 :=
    (IsAtomic.equal _ _).isOrderDelta0.isArithSigma 2
  exact (heq.inf hF.isArithSigma_succ).ex

/-- **$\Pi_1$ Rescue of `(1)-(2)-(3)` under $\omega$-Consistency (Subsection 4.3)**: if `T` is an
$\omega$-consistent theory whose models satisfy `robinsonQ` (`∀ σ ∈ robinsonQ, T ⊨ᵇ σ`, in
particular if `robinsonQ ⊆ T` or `peanoTheory ⊆ T`), and both the sentence `A` and the unary
formula `F` have syntactic complexity `IsArithPi 1`, then `(1)` `SaysAboutSelf T A F` and `(2)`
`ℕ ⊨ substNumeral F (encodeSentence A)` imply `(3)` `ℕ ⊨ A`. -/
theorem realize_of_saysAboutSelf_isArithPi_one_of_omegaConsistent
    {T : Language.arithmetic.Theory} (hQ : ∀ σ ∈ robinsonQ, T ⊨ᵇ σ) (hω : T.OmegaConsistent)
    {A : Language.arithmetic.Sentence} {F : Language.arithmetic.BoundedFormula Empty 1}
    (hA : A.IsArithPi 1) (hF : F.IsArithPi 1)
    (hsays : SaysAboutSelf T A F) (hprop : ℕ ⊨ substNumeral F (encodeSentence A)) :
    ℕ ⊨ A := by
  let T' : Language.arithmetic.Theory := robinsonQ ∪ T
  have htr : ∀ {τ : Language.arithmetic.Sentence}, (T' ⊨ᵇ τ) ↔ (T ⊨ᵇ τ) := fun {τ} ↦ by
    simp only [Theory.models_sentence_iff]
    constructor
    · intro h M
      have hMT : ↑M ⊨ T := M.is_model
      have hMQ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
        (hQ σ hσ).realize_sentence M
      have _ : ↑M ⊨ T' := Theory.model_union_iff.mpr ⟨hMQ, hMT⟩
      exact h (Theory.ModelType.of T' ↑M)
    · intro h M
      have _ : ↑M ⊨ T := (M.is_model).mono Set.subset_union_right
      exact h (Theory.ModelType.of T ↑M)
  have hω' : T'.OmegaConsistent := by
    rw [Theory.omegaConsistent_iff]
    intro φ hex hall
    exact (Theory.omegaConsistent_iff.mp hω) φ (htr.mp hex) fun n ↦ htr.mp (hall n)
  have himp : T' ⊨ᵇ (substNumeral F (encodeSentence A) ⟹ A) :=
    htr.mpr <| Theory.models_sentence_iff.mpr fun M ↦ by
      have hm := (saysAboutSelf_iff.mp hsays).realize_sentence M
      rw [Sentence.realize_iff] at hm
      rw [Sentence.realize_imp]
      exact hm.mpr
  have hpi : (substNumeral F (encodeSentence A) ⟹ A).IsArithPi 3 :=
    IsArithPi.imp ((isArithSigma_two_substNumeral_of_isArithPi_one hF _).mono (by decide))
      (hA.mono (by decide))
  have hnat_imp :=
    realize_of_models_isArithPi_three_of_robinsonQ Set.subset_union_left hω' hpi himp
  rw [Sentence.realize_imp] at hnat_imp
  exact hnat_imp hprop

/-- **Validity of Gödel's `(4)-(5)-(6)` under $\omega$-Consistency for $\Pi_1$ `G`
(Subsection 4.3)**: if `P.theory` entails `robinsonQ` and is $\omega$-consistent, then for any
`IsArithPi 1` sentence `G` (such as the one produced by `exists_godel_4_5_of_consistent`), `(4)`
`IsGodelianSentence P G` and `(5)` `ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G))`
imply `(6)` `ℕ ⊨ G` — because both `G` and `∼P.provSigma1Formula` are `IsArithPi 1`. -/
theorem realize_godel_6_of_omegaConsistent {P : ArithTheoryPresentation}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ) (hω : P.theory.OmegaConsistent)
    {G : Language.arithmetic.Sentence} (hG : G.IsArithPi 1)
    (h4 : IsGodelianSentence P G)
    (h5 : ℕ ⊨ ∼(substNumeral P.provSigma1Formula (encodeSentence G))) : ℕ ⊨ G := by
  have hsays : SaysAboutSelf P.theory G (∼P.provSigma1Formula) :=
    isGodelianSentence_iff_saysAboutSelf.mp h4
  have hprop : ℕ ⊨ substNumeral (∼P.provSigma1Formula) (encodeSentence G) := by
    rw [Sentence.realize_not, realize_substNumeral_nat_iff] at h5
    rw [realize_substNumeral_nat_iff, BoundedFormula.realize_not]
    exact h5
  exact realize_of_saysAboutSelf_isArithPi_one_of_omegaConsistent
    hQ hω hG P.isArithPi_one_not_provSigma1Formula hsays hprop

/-! ### 4. Subsection 4.4: Non-Vacuous Direct Self-Reference `(1'')` for Unprovability -/

private def abstractTerm {k : ℕ} :
    (Language.arithmetic[[Unit]]).Term (Empty ⊕ Fin k) →
      Language.arithmetic.Term (Empty ⊕ Fin (k + 1))
  | .var (.inl e) => e.elim
  | .var (.inr i) => &i.succ
  | .func (.inl (.inl .zero)) _ => (0 : Language.arithmetic.Term (Empty ⊕ Fin (k + 1)))
  | .func (.inl (.inl .one)) _ => (1 : Language.arithmetic.Term (Empty ⊕ Fin (k + 1)))
  | .func (.inl (.inl .add)) ts => abstractTerm (ts 0) + abstractTerm (ts 1)
  | .func (.inl (.inl .mul)) ts => abstractTerm (ts 0) * abstractTerm (ts 1)
  | .func (.inl (.inr f)) _ => f.elim
  | @Term.func _ _ l (.inr f) _ =>
    match l, f with
    | 0, () => &0
    | _ + 1, f => f.elim

private def abstractBoundedFormula :
    ∀ {k : ℕ}, (Language.arithmetic[[Unit]]).BoundedFormula Empty k →
      Language.arithmetic.BoundedFormula Empty (k + 1)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (abstractTerm t₁).bdEqual (abstractTerm t₂)
  | _, .rel (.inl (.inl r)) _ => r.elim
  | _, .rel (.inl (.inr .le)) ts => (abstractTerm (ts 0)).le (abstractTerm (ts 1))
  | _, .rel (.inr r) _ => r.elim
  | _, .imp φ₁ φ₂ => .imp (abstractBoundedFormula φ₁) (abstractBoundedFormula φ₂)
  | _, .all φ => .all (abstractBoundedFormula φ)

private lemma fin_cons_snoc {α : Type*} {k : ℕ} (a : α) (xs : Fin k → α) (y : α) :
    Fin.cons (α := fun _ ↦ α) a (Fin.snoc (α := fun _ ↦ α) xs y) =
      Fin.snoc (α := fun _ ↦ α) (Fin.cons (α := fun _ ↦ α) a xs) y := by
  ext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.cons_succ, Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
    | cast l =>
      rw [Fin.cons_succ, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.cons_succ]

private abbrev ExtArithLang : Language := Language.arithmetic[[Unit]]

private lemma realize_abstractTerm {M : Type*} [instArith : Language.arithmetic.Structure M]
    (instExt : ExtArithLang.Structure M)
    (hExp : @LHom.IsExpansionOn _ _ (Language.lhomWithConstants Language.arithmetic Unit) M
      instArith instExt)
    {k : ℕ} (a : M) (ha : @funMap ExtArithLang M instExt 0 (.inr ()) default = a)
    (xs : Fin k → M) :
    ∀ t : ExtArithLang.Term (Empty ⊕ Fin k),
      @Term.realize ExtArithLang M instExt (Empty ⊕ Fin k) (Sum.elim Empty.elim xs) t =
        Term.realize (Sum.elim Empty.elim (Fin.cons (α := fun _ ↦ M) a xs)) (abstractTerm t)
  | .var (.inl e) => e.elim
  | .var (.inr i) => by simp [abstractTerm]
  | .func (.inl (.inl .zero)) ts => by
    let _ : ExtArithLang.Structure M := instExt
    have _ := hExp
    change funMap (L := Language.arithmetic[[Unit]])
        (Sum.inl (.inl .zero : Language.arithmetic.Functions 0)) _ =
      funMap (L := Language.arithmetic) (.inl .zero : Language.arithmetic.Functions 0) _
    rw [Language.withConstants_funMap_sumInl (L := Language.arithmetic)
      (f := (.inl .zero : Language.arithmetic.Functions 0))]
    exact congrArg (funMap (L := Language.arithmetic) (.inl .zero))
      (funext fun i : Fin 0 ↦ i.elim0)
  | .func (.inl (.inl .one)) ts => by
    let _ : ExtArithLang.Structure M := instExt
    have _ := hExp
    change funMap (L := Language.arithmetic[[Unit]])
        (Sum.inl (.inl .one : Language.arithmetic.Functions 0)) _ =
      funMap (L := Language.arithmetic) (.inl .one : Language.arithmetic.Functions 0) _
    rw [Language.withConstants_funMap_sumInl (L := Language.arithmetic)
      (f := (.inl .one : Language.arithmetic.Functions 0))]
    exact congrArg (funMap (L := Language.arithmetic) (.inl .one))
      (funext fun i : Fin 0 ↦ i.elim0)
  | .func (.inl (.inl .add)) ts => by
    let _ : ExtArithLang.Structure M := instExt
    have _ := hExp
    have ih0 := realize_abstractTerm instExt hExp a ha xs (ts 0)
    have ih1 := realize_abstractTerm instExt hExp a ha xs (ts 1)
    change funMap (L := Language.arithmetic[[Unit]])
        (Sum.inl (.inl .add : Language.arithmetic.Functions 2)) _ =
      funMap (L := Language.arithmetic) (.inl .add : Language.arithmetic.Functions 2) _
    rw [Language.withConstants_funMap_sumInl (L := Language.arithmetic)
      (f := (.inl .add : Language.arithmetic.Functions 2))]
    exact congrArg (funMap (L := Language.arithmetic) (.inl .add))
      (funext (Fin.forall_fin_two.mpr ⟨ih0, ih1⟩))
  | .func (.inl (.inl .mul)) ts => by
    let _ : ExtArithLang.Structure M := instExt
    have _ := hExp
    have ih0 := realize_abstractTerm instExt hExp a ha xs (ts 0)
    have ih1 := realize_abstractTerm instExt hExp a ha xs (ts 1)
    change funMap (L := Language.arithmetic[[Unit]])
        (Sum.inl (.inl .mul : Language.arithmetic.Functions 2)) _ =
      funMap (L := Language.arithmetic) (.inl .mul : Language.arithmetic.Functions 2) _
    rw [Language.withConstants_funMap_sumInl (L := Language.arithmetic)
      (f := (.inl .mul : Language.arithmetic.Functions 2))]
    exact congrArg (funMap (L := Language.arithmetic) (.inl .mul))
      (funext (Fin.forall_fin_two.mpr ⟨ih0, ih1⟩))
  | .func (.inl (.inr f)) _ => f.elim
  | @Term.func _ _ 0 (.inr ()) ts => by
    let _ : ExtArithLang.Structure M := instExt
    simp only [abstractTerm]
    change funMap (L := Language.arithmetic[[Unit]]) (n := 0) (.inr ()) _ = a
    have hts : (fun i ↦ @Term.realize ExtArithLang M instExt _
        (Sum.elim Empty.elim xs) (ts i)) = default := funext fun i : Fin 0 ↦ i.elim0
    rw [hts]
    exact ha
  | @Term.func _ _ (_ + 1) (.inr f) _ => f.elim

private lemma realize_abstractBoundedFormula {M : Type*}
    [instArith : Language.arithmetic.Structure M] (instExt : ExtArithLang.Structure M)
    (hExp : @LHom.IsExpansionOn _ _ (Language.lhomWithConstants Language.arithmetic Unit) M
      instArith instExt)
    (a : M) (ha : @funMap ExtArithLang M instExt 0 (.inr ()) default = a) :
    ∀ {k : ℕ} (φ : ExtArithLang.BoundedFormula Empty k) (xs : Fin k → M),
      @BoundedFormula.Realize ExtArithLang M instExt Empty k φ Empty.elim xs ↔
        (abstractBoundedFormula φ).Realize Empty.elim (Fin.cons (α := fun _ ↦ M) a xs) := by
  let _ : ExtArithLang.Structure M := instExt
  have _ := hExp
  intro k φ
  induction φ with
  | falsum => intro _; rfl
  | equal t₁ t₂ =>
    intro xs
    dsimp only [abstractBoundedFormula, BoundedFormula.Realize]
    rw [BoundedFormula.realize_bdEqual, realize_abstractTerm instExt hExp a ha xs t₁,
      realize_abstractTerm instExt hExp a ha xs t₂]
  | rel R ts =>
    rcases R with (r | r) | r
    · exact r.elim
    · cases r
      intro xs
      dsimp only [abstractBoundedFormula, BoundedFormula.Realize]
      change RelMap (L := Language.arithmetic[[Unit]]) (Sum.inl Language.leSymb) _ ↔
        RelMap Language.leSymb _
      rw [Language.withConstants_relMap_sumInl]
      simp only [realize_abstractTerm instExt hExp a ha xs]
      exact iff_of_eq (congrArg (RelMap Language.leSymb)
        (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))
    · exact r.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    simp only [abstractBoundedFormula, BoundedFormula.realize_imp, ih₁ xs, ih₂ xs]
  | all φ ih =>
    intro xs
    simp only [abstractBoundedFormula, BoundedFormula.realize_all]
    refine forall_congr' fun y ↦ ?_
    rw [ih (Fin.snoc xs y), fin_cons_snoc]

private lemma models_onTheory_withConstants_iff (T : Language.arithmetic.Theory)
    (σ : (Language.arithmetic[[Unit]]).Sentence) :
    ((Language.lhomWithConstants Language.arithmetic Unit).onTheory T ⊨ᵇ σ) ↔
      (T ⊨ᵇ ∀' (abstractBoundedFormula σ)) := by
  constructor
  · intro h
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
    intro a
    let _ : (Language.constantsOn Unit).Structure ↑M :=
      Language.constantsOn.structure (fun _ : Unit ↦ a)
    let instExt : (Language.arithmetic[[Unit]]).Structure ↑M :=
      Language.arithmetic.withConstantsStructure Unit
    let _ : (Language.arithmetic[[Unit]]).Structure ↑M := instExt
    have hExp : (Language.lhomWithConstants Language.arithmetic Unit).IsExpansionOn ↑M :=
      Language.withConstants_expansion Language.arithmetic Unit
    have _ : ↑M ⊨ (Language.lhomWithConstants Language.arithmetic Unit).onTheory T :=
      (LHom.onTheory_model _ _).mpr M.is_model
    have hsat := h.realize_sentence
      (Theory.ModelType.of ((Language.lhomWithConstants Language.arithmetic Unit).onTheory T) ↑M)
    have ha : (Language.arithmetic.con () : ↑M) = a := rfl
    have hsat' : @BoundedFormula.Realize (Language.arithmetic[[Unit]]) ↑M instExt Empty 0 σ
        Empty.elim Fin.elim0 := by
      have hs : @BoundedFormula.Realize (Language.arithmetic[[Unit]]) ↑M instExt Empty 0 σ
          default default := hsat
      rwa [Subsingleton.elim (default : Empty → ↑M) Empty.elim,
        Subsingleton.elim (default : Fin 0 → ↑M) Fin.elim0] at hs
    have habs := (realize_abstractBoundedFormula instExt hExp a ha σ Fin.elim0).mp hsat'
    have harg : Fin.snoc (α := fun _ ↦ ↑M) (default : Fin 0 → ↑M) a =
        Fin.cons (α := fun _ ↦ ↑M) a Fin.elim0 := by
      ext i; fin_cases i; rfl
    rw [Subsingleton.elim (default : Empty → ↑M) Empty.elim, harg]
    exact habs
  · intro h
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    let _ := (Language.lhomWithConstants Language.arithmetic Unit).reduct ↑M
    have hMT : ↑M ⊨ T := (LHom.onTheory_model _ _).mp M.is_model
    have hall : ↑M ⊨ ∀' (abstractBoundedFormula σ) :=
      h.realize_sentence (Theory.ModelType.of T ↑M)
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] at hall
    have ha := hall (Language.arithmetic.con () : ↑M)
    have hvec : Fin.snoc (α := fun _ ↦ ↑M) (default : Fin 0 → ↑M)
        (Language.arithmetic.con () : ↑M) =
        Fin.cons (α := fun _ ↦ ↑M) (Language.arithmetic.con () : ↑M) Fin.elim0 := by
      ext i; fin_cases i; rfl
    rw [Subsingleton.elim (default : Empty → ↑M) Empty.elim, hvec] at ha
    have hfin := (realize_abstractBoundedFormula inferInstance inferInstance
      (Language.arithmetic.con () : ↑M) rfl σ Fin.elim0).mpr ha
    change @BoundedFormula.Realize (Language.arithmetic[[Unit]]) ↑M _ Empty 0 σ default default
    rwa [Subsingleton.elim (default : Empty → ↑M) Empty.elim,
      Subsingleton.elim (default : Fin 0 → ↑M) Fin.elim0]

private def abstractTermStep (_ : Unit) (u : ℕ) (l : List ℕ) : ℕ :=
  if u.unpair.1 = 0 then Nat.pair 0 (u.unpair.2 + 1)
  else if u.unpair.1 = 5 then Nat.pair 0 0
  else if u.unpair.1 = 3 ∨ u.unpair.1 = 4 then
    Nat.pair u.unpair.1 (Nat.pair (l.getD u.unpair.2.unpair.1 0) (l.getD u.unpair.2.unpair.2 0))
  else u

private def abstractTermCode (t : ℕ) : ℕ :=
  covEval 0 abstractTermStep () t

private lemma primrec_abstractTermCode : Primrec abstractTermCode := by
  have hgetD : Primrec₂ (fun (l : List ℕ) (i : ℕ) ↦ l.getD i 0) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const 0)).to₂.of_eq fun l i ↦ by simp [List.getD_eq_getElem?_getD]
  have hstep : Primrec (fun x : Unit × (ℕ × List ℕ) ↦ abstractTermStep x.1 x.2.1 x.2.2) := by
    have hu := Primrec.fst.comp (Primrec.snd (α := Unit) (β := ℕ × List ℕ))
    have hl := Primrec.snd.comp (Primrec.snd (α := Unit) (β := ℕ × List ℕ))
    have hp1 := Primrec.fst.comp (Primrec.unpair.comp hu)
    have hp2 := Primrec.snd.comp (Primrec.unpair.comp hu)
    have hq1 := Primrec.fst.comp (Primrec.unpair.comp hp2)
    have hq2 := Primrec.snd.comp (Primrec.unpair.comp hp2)
    exact Primrec.ite (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 0))
      (Primrec₂.natPair.comp (Primrec.const 0) (Primrec.succ.comp hp2))
      (Primrec.ite (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 5))
        (Primrec.const (Nat.pair 0 0))
        (Primrec.ite
          (PrimrecPred.or (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 3))
            (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 4)))
          (Primrec₂.natPair.comp hp1
            (Primrec₂.natPair.comp (hgetD.comp hl hq1) (hgetD.comp hl hq2)))
          hu))
  exact (primrec₂_covEval 0 abstractTermStep hstep).comp (Primrec.const ()) Primrec.id

private lemma abstractTermCode_spec (t : ℕ) :
    abstractTermCode t =
      if t.unpair.1 = 0 then Nat.pair 0 (t.unpair.2 + 1)
      else if t.unpair.1 = 5 then Nat.pair 0 0
      else if t.unpair.1 = 3 ∨ t.unpair.1 = 4 then
        Nat.pair t.unpair.1
          (Nat.pair (abstractTermCode t.unpair.2.unpair.1)
            (abstractTermCode t.unpair.2.unpair.2))
      else t := by
  have hloc : ∀ a u l₁ l₂, l₁.length = u → l₂.length = u →
      (∀ i < u, l₁.getD i 0 = l₂.getD i 0) →
        abstractTermStep a u l₁ = abstractTermStep a u l₂ := by
    intro _ u l₁ l₂ _ _ h
    simp only [abstractTermStep]
    by_cases h0 : u.unpair.1 = 0; · simp [h0]
    by_cases h5 : u.unpair.1 = 5; · simp [h5]
    by_cases h34 : u.unpair.1 = 3 ∨ u.unpair.1 = 4
    · have h1lt : u.unpair.2.unpair.1 < u :=
        lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
      have h2lt : u.unpair.2.unpair.2 < u :=
        lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
      simp only [h0, h5, h34, ↓reduceIte, h _ h1lt, h _ h2lt]
    · simp [h0, h5, h34]
  rw [abstractTermCode, covEval_eq 0 abstractTermStep hloc () t]
  dsimp only [abstractTermStep]
  by_cases h0 : t.unpair.1 = 0; · simp [h0]
  by_cases h5 : t.unpair.1 = 5; · simp [h5]
  by_cases h34 : t.unpair.1 = 3 ∨ t.unpair.1 = 4
  · have h1lt : t.unpair.2.unpair.1 < t :=
      lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
    have h2lt : t.unpair.2.unpair.2 < t :=
      lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
    simp only [h0, h5, h34, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range h1lt, List.getElem?_range h2lt, Option.map_some, Option.getD_some]
    rfl
  · simp [h0, h5, h34]

private def abstractFormulaCode (c : ℕ) : ℕ :=
  mapFormulaCode (fun _ t ↦ abstractTermCode t) () c

private lemma primrec_abstractFormulaCode : Primrec abstractFormulaCode :=
  (primrec₂_mapFormulaCode (primrec_abstractTermCode.comp Primrec.snd).to₂).comp
    (Primrec.const ()) Primrec.id

private def liftToAllAbstractCode (c : ℕ) : ℕ :=
  allCode (abstractFormulaCode c)

private lemma primrec_liftToAllAbstractCode : Primrec liftToAllAbstractCode :=
  primrec_allCode.comp primrec_abstractFormulaCode

private lemma abstractTermCode_encodeTermWithConst {k : ℕ}
    (t : (Language.arithmetic[[Unit]]).Term (Empty ⊕ Fin k)) :
    abstractTermCode (encodeTermWithConst t) = encodeTerm (abstractTerm t) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rw [encodeTermWithConst_var, abstractTermCode_spec]
    simp [abstractTerm]
  | @func n f ts ih =>
    rcases f with (f | f) | f
    · cases f with
      | zero =>
        have hts : @Term.func (Language.arithmetic[[Unit]]) (Empty ⊕ Fin k) 0
            (Sum.inl (.inl .zero)) ts =
            (Language.lhomWithConstants Language.arithmetic Unit).onTerm
              (0 : Language.arithmetic.Term (Empty ⊕ Fin k)) :=
          congrArg _ (funext fun i : Fin 0 ↦ i.elim0)
        rw [hts, encodeTermWithConst_zero, abstractTermCode_spec]
        simp only [Nat.unpair_pair, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 5 by decide,
          show ¬ ((1 : ℕ) = 3 ∨ (1 : ℕ) = 4) by decide, ↓reduceIte]
        have h0 : abstractTerm ((Language.lhomWithConstants Language.arithmetic Unit).onTerm
            (0 : Language.arithmetic.Term (Empty ⊕ Fin k))) = 0 := rfl
        rw [h0, encodeTerm_zero]
      | one =>
        have hts : @Term.func (Language.arithmetic[[Unit]]) (Empty ⊕ Fin k) 0
            (Sum.inl (.inl .one)) ts =
            (Language.lhomWithConstants Language.arithmetic Unit).onTerm
              (1 : Language.arithmetic.Term (Empty ⊕ Fin k)) :=
          congrArg _ (funext fun i : Fin 0 ↦ i.elim0)
        rw [hts, encodeTermWithConst_one, abstractTermCode_spec]
        simp only [Nat.unpair_pair, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 5 by decide,
          show ¬ ((2 : ℕ) = 3 ∨ (2 : ℕ) = 4) by decide, ↓reduceIte]
        have h1 : abstractTerm ((Language.lhomWithConstants Language.arithmetic Unit).onTerm
            (1 : Language.arithmetic.Term (Empty ⊕ Fin k))) = 1 := rfl
        rw [h1, encodeTerm_one]
      | add =>
        rw [show (Sum.inl semiringFunc.add : Language.arithmetic.Functions 2) =
            Sum.inl .add from rfl, encodeTermWithConst_add, abstractTermCode_spec]
        simp only [Nat.unpair_pair, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 5 by decide,
          true_or, ↓reduceIte, ih 0, ih 1]
        have hadd : abstractTerm (Term.func (Sum.inl (Sum.inl .add)) ts) =
            abstractTerm (ts 0) + abstractTerm (ts 1) := rfl
        rw [hadd, encodeTerm_add]
      | mul =>
        rw [show (Sum.inl semiringFunc.mul : Language.arithmetic.Functions 2) =
            Sum.inl .mul from rfl, encodeTermWithConst_mul, abstractTermCode_spec]
        simp only [Nat.unpair_pair, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 5 by decide,
          or_true, ↓reduceIte, ih 0, ih 1]
        have hmul : abstractTerm (Term.func (Sum.inl (Sum.inl .mul)) ts) =
            abstractTerm (ts 0) * abstractTerm (ts 1) := rfl
        rw [hmul, encodeTerm_mul]
    · exact f.elim
    · cases n with
      | zero =>
        cases f
        have hts : @Term.func (Language.arithmetic[[Unit]]) (Empty ⊕ Fin k) 0
            (Sum.inr ()) ts =
            Term.relabel (Empty.elim : Empty → Empty ⊕ Fin k)
              (Constants.term (Language.arithmetic.con ())) :=
          congrArg _ (funext fun i : Fin 0 ↦ i.elim0)
        rw [hts, encodeTermWithConst_con, abstractTermCode_spec]
        simp only [Nat.unpair_pair, show (5 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rfl
      | succ _ => exact f.elim

private lemma abstractFormulaCode_encodeBoundedFormulaWithConst :
    ∀ {k : ℕ} (φ : (Language.arithmetic[[Unit]]).BoundedFormula Empty k),
      abstractFormulaCode (encodeBoundedFormulaWithConst φ) =
        encodeBoundedFormula (abstractBoundedFormula φ)
  | _, .falsum => by
    rw [show (BoundedFormula.falsum : (Language.arithmetic[[Unit]]).BoundedFormula Empty _) = ⊥
        from rfl, encodeBoundedFormulaWithConst_bot, abstractFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, show ¬ (0 = 1 ∨ 0 = 2) by decide, ↓reduceIte,
      show ¬ (0 = 3) by decide, show ¬ (0 = 4) by decide]
    change Nat.pair 0 0 = encodeBoundedFormula (⊥ : Language.arithmetic.BoundedFormula Empty _)
    rw [encodeBoundedFormula_bot]
  | _, .equal t₁ t₂ => by
    rw [show BoundedFormula.equal t₁ t₂ = (t₁ =' t₂) from rfl,
      encodeBoundedFormulaWithConst_equal, abstractFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, true_or, ↓reduceIte, abstractTermCode_encodeTermWithConst]
    rfl
  | _, .rel (.inl (.inl r)) _ => r.elim
  | _, .rel (.inl (.inr .le)) ts => by
    rw [encodeBoundedFormulaWithConst_le, abstractFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, or_true, ↓reduceIte, abstractTermCode_encodeTermWithConst]
    rfl
  | _, .rel (.inr r) _ => r.elim
  | _, .imp φ₁ φ₂ => by
    rw [encodeBoundedFormulaWithConst_imp, abstractFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, show ¬ (3 = 1 ∨ 3 = 2) by decide, ↓reduceIte]
    rw [← abstractFormulaCode, ← abstractFormulaCode,
      abstractFormulaCode_encodeBoundedFormulaWithConst φ₁,
      abstractFormulaCode_encodeBoundedFormulaWithConst φ₂]
    rfl
  | _, .all φ => by
    rw [encodeBoundedFormulaWithConst_all, abstractFormulaCode, mapFormulaCode_spec]
    simp only [Nat.unpair_pair, show ¬ (4 = 1 ∨ 4 = 2) by decide, show (4 : ℕ) ≠ 3 by decide,
      ↓reduceIte]
    rw [← abstractFormulaCode, abstractFormulaCode_encodeBoundedFormulaWithConst φ]
    rfl

private lemma liftToAllAbstractCode_encodeSentenceWithConst
    (σ : (Language.arithmetic[[Unit]]).Sentence) :
    liftToAllAbstractCode (encodeSentenceWithConst σ) =
      encodeSentence (∀' (abstractBoundedFormula σ)) := by
  rw [liftToAllAbstractCode, encodeSentenceWithConst_def,
    abstractFormulaCode_encodeBoundedFormulaWithConst, allCode_encodeBoundedFormula,
    encodeSentence_def]

/-- Graph formula in `Language.arithmetic` for lifting `Language.arithmetic[[Unit]]`-sentence codes
to universally quantified `Language.arithmetic`-sentence codes. -/
@[nolint defsWithUnderscore]
noncomputable def liftToAllAbstractGraph : Language.arithmetic.BoundedFormula Empty 2 :=
  (exists_isOrderSigma1_graph_of_primrec primrec_liftToAllAbstractCode).choose

private lemma isOrderSigma1_liftToAllAbstractGraph : liftToAllAbstractGraph.IsOrderSigma1 :=
  (exists_isOrderSigma1_graph_of_primrec primrec_liftToAllAbstractCode).choose_spec.1

private lemma realize_liftToAllAbstractGraph_nat_iff (x y : ℕ) :
    liftToAllAbstractGraph.Realize Empty.elim ![x, y] ↔ liftToAllAbstractCode x = y :=
  (exists_isOrderSigma1_graph_of_primrec primrec_liftToAllAbstractCode).choose_spec.2 x y

/-- Canonical `IsOrderSigma1` unary provability formula `provWithConstFormula P` over
`Language.arithmetic` characterizing provability of `Language.arithmetic[[Unit]]`-sentences
in `(Language.lhomWithConstants Language.arithmetic Unit).onTheory P.theory` over `ℕ` at
`encodeSentenceWithConst σ`. -/
@[nolint defsWithUnderscore]
noncomputable def provWithConstFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∃' (liftToAllAbstractGraph.substBound ![&0, &1] ⊓ P.provSigma1Formula.substBound ![&1])

/-- Definitional equation unfolding `provWithConstFormula`. -/
theorem provWithConstFormula_def (P : ArithTheoryPresentation) :
    provWithConstFormula P =
      ∃' (liftToAllAbstractGraph.substBound ![&0, &1] ⊓
        P.provSigma1Formula.substBound ![&1]) := by
  rfl

/-- `provWithConstFormula P` is an `IsOrderSigma1` formula. -/
theorem isOrderSigma1_provWithConstFormula (P : ArithTheoryPresentation) :
    (provWithConstFormula P).IsOrderSigma1 :=
  ((isOrderSigma1_liftToAllAbstractGraph.substBound _).inf
    (P.isOrderSigma1_provSigma1Formula.substBound _)).ex

/-- Over `ℕ`, `provWithConstFormula P` at `encodeSentenceWithConst σ` holds if and only if
`(Language.lhomWithConstants Language.arithmetic Unit).onTheory P.theory ⊨ᵇ σ`. -/
@[simp, grind =]
theorem realize_provWithConstFormula_nat_iff (P : ArithTheoryPresentation)
    (σ : (Language.arithmetic[[Unit]]).Sentence) :
    (provWithConstFormula P).Realize Empty.elim ![encodeSentenceWithConst σ] ↔
      ((Language.lhomWithConstants Language.arithmetic Unit).onTheory P.theory ⊨ᵇ σ) := by
  rw [provWithConstFormula_def]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_substBound]
  have h1 : ∀ y : ℕ,
      (fun i : Fin 2 ↦ (![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)), &1] i).realize
        (Sum.elim Empty.elim (Fin.snoc ![encodeSentenceWithConst σ] y))) =
          ![encodeSentenceWithConst σ, y] :=
    fun _ ↦ by ext i; fin_cases i <;> simp
  have h2 : ∀ y : ℕ,
      (fun i : Fin 1 ↦ (![(&1 : Language.arithmetic.Term (Empty ⊕ Fin 2))] i).realize
        (Sum.elim Empty.elim (Fin.snoc ![encodeSentenceWithConst σ] y))) = ![y] :=
    fun _ ↦ by ext i; fin_cases i; simp
  simp_rw [h1, h2, realize_liftToAllAbstractGraph_nat_iff,
    liftToAllAbstractCode_encodeSentenceWithConst]
  constructor
  · rintro ⟨_, rfl, hp⟩
    rw [P.realize_provSigma1Formula_iff_models] at hp
    exact (models_onTheory_withConstants_iff P.theory σ).mpr hp
  · intro h
    refine ⟨encodeSentence (∀' (abstractBoundedFormula σ)), rfl, ?_⟩
    rw [P.realize_provSigma1Formula_iff_models]
    exact (models_onTheory_withConstants_iff P.theory σ).mp h

/-- **Kripke–Visser Direct Self-Reference Witness for Unprovability (Subsection 4.4 `(1'')`)**:
for any syntactically consistent `P : ArithTheoryPresentation` whose models satisfy `robinsonQ`,
letting `T' := (Language.lhomWithConstants Language.arithmetic Unit).onTheory P.theory` and
`F := (Language.lhomWithConstants Language.arithmetic Unit).onBoundedFormula
(∼(provWithConstFormula P))`, there exist a `Language.arithmetic[[Unit]]`-expansion `(ℕ, inst)` of
`ℕ`, an injective syntactic naming map `name : L'.Sentence → L'.Term Empty` (`kripkeVisserName A`),
and a sentence `A` in `L' = Language.arithmetic[[Unit]]` such that:
1. `SaysAboutSelfDirectly name A F` (`A` is literally `F(name A)`),
2. `Function.Injective name`,
3. in `(ℕ, inst)`, `name σ` evaluates to `encodeSentenceWithConst σ` for **every**
   `σ : L'.Sentence`,
4. in `(ℕ, inst)`, `F(name σ)` holds iff `¬ (T' ⊨ᵇ σ)` for **every** `σ : L'.Sentence`,
5. `¬ (T' ⊨ᵇ A)` (`A` is unprovable in `T'`),
6. `(ℕ, inst) ⊨ F(name A)`, and
7. `(ℕ, inst) ⊨ A` (by `realize_of_saysAboutSelfDirectly`). -/
theorem exists_direct_unprovable_scheme_valid {P : ArithTheoryPresentation}
    (hQ : ∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ) (hcons : IsSyntacticallyConsistent P.theory) :
    let L' := Language.arithmetic[[Unit]]
    let T' : L'.Theory :=
      (Language.lhomWithConstants Language.arithmetic Unit).onTheory P.theory
    let F : L'.BoundedFormula Empty 1 :=
      (Language.lhomWithConstants Language.arithmetic Unit).onBoundedFormula
        (∼(provWithConstFormula P))
    ∃ (inst : (Language.constantsOn Unit).Structure ℕ)
      (name : L'.Sentence → L'.Term Empty) (A : L'.Sentence),
      let instL' : L'.Structure ℕ :=
        @Language.withConstantsStructure Language.arithmetic ℕ inferInstance Unit inst
      SaysAboutSelfDirectly name A F ∧
      Function.Injective name ∧
      (∀ σ : L'.Sentence,
        @Term.realize L' ℕ instL' Empty Empty.elim (name σ) = encodeSentenceWithConst σ) ∧
      (∀ σ : L'.Sentence,
        @Sentence.Realize L' ℕ instL'
          (F.substBound ![Term.relabel Empty.elim (name σ)]) ↔ ¬ (T' ⊨ᵇ σ)) ∧
      ¬ (T' ⊨ᵇ A) ∧
      (@Sentence.Realize L' ℕ instL'
        (F.substBound ![Term.relabel Empty.elim (name A)])) ∧
      (@Sentence.Realize L' ℕ instL' A) := by
  intro L' T' F
  let cTerm : L'.Term Empty := Constants.term (Language.arithmetic.con ())
  let A : L'.Sentence := F.substBound ![Term.relabel Empty.elim cTerm]
  let name : L'.Sentence → L'.Term Empty := kripkeVisserName A
  let instC : (Language.constantsOn Unit).Structure ℕ :=
    Language.constantsOn.structure (fun _ : Unit ↦ encodeSentenceWithConst A)
  let _ : (Language.constantsOn Unit).Structure ℕ := instC
  let instL' : L'.Structure ℕ := Language.arithmetic.withConstantsStructure Unit
  let _ : L'.Structure ℕ := instL'
  have _ : (Language.lhomWithConstants Language.arithmetic Unit).IsExpansionOn ℕ :=
    Language.withConstants_expansion Language.arithmetic Unit
  have hdir : SaysAboutSelfDirectly name A F := by
    rw [saysAboutSelfDirectly_iff]
    simp [name, A, cTerm]
  have hterm_val : ∀ σ : L'.Sentence,
      @Term.realize L' ℕ instL' Empty Empty.elim (name σ) = encodeSentenceWithConst σ := by
    intro σ
    dsimp only [name]
    rw [kripkeVisserName_eq_ite]
    split_ifs with hσ
    · subst hσ
      simp only [Term.realize_constants]
      rfl
    · simp [liftedNumeral_def, LHom.realize_onTerm]
  have hF_iff : ∀ σ : L'.Sentence,
      @Sentence.Realize L' ℕ instL'
        (F.substBound ![Term.relabel Empty.elim (name σ)]) ↔ ¬ (T' ⊨ᵇ σ) := by
    intro σ
    have hF_eq : (@Sentence.Realize L' ℕ instL'
        (F.substBound ![Term.relabel Empty.elim (name σ)])) =
        (@BoundedFormula.Realize L' ℕ instL' Empty 1 F Empty.elim
          ![encodeSentenceWithConst σ]) := by
      rw [Sentence.Realize, Formula.Realize, realize_substBound]
      refine congr_arg₂ (@BoundedFormula.Realize L' ℕ instL' Empty 1 F)
        (Subsingleton.elim _ _) ?_
      ext i; fin_cases i
      simp only [Fin.zero_eta, Matrix.cons_val_zero, Term.realize_relabel]
      exact (congrArg (fun v ↦ @Term.realize L' ℕ instL' _ v (name σ))
        (Subsingleton.elim _ Empty.elim)).trans (hterm_val σ)
    rw [hF_eq, LHom.realize_onBoundedFormula, BoundedFormula.realize_not,
      realize_provWithConstFormula_nat_iff]
  have hunprov : ¬ (T' ⊨ᵇ A) := by
    intro hTA
    have hnat : (provWithConstFormula P).Realize Empty.elim ![encodeSentenceWithConst A] :=
      (realize_provWithConstFormula_nat_iff P A).mpr hTA
    obtain ⟨M⟩ := isSyntacticallyConsistent_iff_isSatisfiable.mp hcons
    have _ : ↑M ⊨ robinsonQ := (Theory.model_iff robinsonQ).mpr fun σ hσ ↦
      (hQ σ hσ).realize_sentence M
    have _ : ↑M ⊨ theoryR := models_theoryR_of_models_robinsonQ ↑M
    have hMprov : (provWithConstFormula P).Realize Empty.elim
        ![evalNumeral (↑M) (encodeSentenceWithConst A)] := by
      have hm := realize_isOrderSigma1_evalNumeral (M := ↑M)
        (isOrderSigma1_provWithConstFormula P) hnat
      rwa [show (fun i : Fin 1 ↦ evalNumeral (↑M) (![encodeSentenceWithConst A] i)) =
          ![evalNumeral (↑M) (encodeSentenceWithConst A)] by ext i; fin_cases i; rfl] at hm
    have hall : P.theory ⊨ᵇ ∀' (abstractBoundedFormula A) :=
      (models_onTheory_withConstants_iff P.theory A).mp hTA
    have hMA : (abstractBoundedFormula A).Realize Empty.elim
        ![evalNumeral (↑M) (encodeSentenceWithConst A)] := by
      have hm := hall.realize_sentence M
      rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] at hm
      have ha := hm (evalNumeral (↑M) (encodeSentenceWithConst A))
      have hemp : (default : Empty → ↑M) = Empty.elim := Subsingleton.elim _ _
      have harg : Fin.snoc (α := fun _ ↦ ↑M) (default : Fin 0 → ↑M)
          (evalNumeral (↑M) (encodeSentenceWithConst A)) =
          ![evalNumeral (↑M) (encodeSentenceWithConst A)] := by
        ext i; fin_cases i; rfl
      rwa [hemp, harg] at ha
    let instC_M : (Language.constantsOn Unit).Structure ↑M :=
      Language.constantsOn.structure
        (fun _ : Unit ↦ evalNumeral (↑M) (encodeSentenceWithConst A))
    let _ : (Language.constantsOn Unit).Structure ↑M := instC_M
    let instL'_M : L'.Structure ↑M := Language.arithmetic.withConstantsStructure Unit
    let _ : L'.Structure ↑M := instL'_M
    have hExp_M : (Language.lhomWithConstants Language.arithmetic Unit).IsExpansionOn ↑M :=
      Language.withConstants_expansion Language.arithmetic Unit
    have haM : (Language.arithmetic.con () : ↑M) =
        evalNumeral (↑M) (encodeSentenceWithConst A) := rfl
    have hM_A : @Sentence.Realize L' (↑M) instL'_M A := by
      have h1 := (realize_abstractBoundedFormula instL'_M hExp_M
        (evalNumeral (↑M) (encodeSentenceWithConst A)) haM A Fin.elim0).mpr ?_
      · rw [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → ↑M) Empty.elim,
          Subsingleton.elim (default : Fin 0 → ↑M) Fin.elim0]
        exact h1
      · convert hMA using 1
        ext i; fin_cases i; rfl
    have hM_not : ¬ (provWithConstFormula P).Realize Empty.elim
        ![evalNumeral (↑M) (encodeSentenceWithConst A)] := by
      have hF_M_eq : (@Sentence.Realize L' (↑M) instL'_M A) =
          (@BoundedFormula.Realize L' (↑M) instL'_M Empty 1 F Empty.elim
            ![evalNumeral (↑M) (encodeSentenceWithConst A)]) := by
        dsimp only [A]
        rw [Sentence.Realize, Formula.Realize, realize_substBound]
        refine congr_arg₂ (@BoundedFormula.Realize L' (↑M) instL'_M Empty 1 F)
          (Subsingleton.elim _ _) ?_
        ext i; fin_cases i
        exact haM
      rw [hF_M_eq, LHom.realize_onBoundedFormula, BoundedFormula.realize_not] at hM_A
      exact hM_A
    exact hM_not hMprov
  have hpropA : @Sentence.Realize L' ℕ instL'
      (F.substBound ![Term.relabel Empty.elim (name A)]) := (hF_iff A).mpr hunprov
  exact ⟨instC, name, A, hdir, kripkeVisserName_injective A, hterm_val, hF_iff, hunprov, hpropA,
    realize_of_saysAboutSelfDirectly hdir hpropA⟩

end Papers.arxiv_2311_06568
