module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "On Chaitin's Heuristic
   Principle and Halting Probability", arXiv:2310.14807, https://arxiv.org/abs/2310.14807.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14807.Defs
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.ModelTheory.SequentialTheory.TheoryR
import PaperLib.ModelTheory.Decidability.EffectiveProof
import PaperLib.ModelTheory.SequentialTheory.TarskiRosser
import PaperLib.Computability.Halting.Completeness
import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation
import TauCeti.Computability.RE
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Part I Computability of Weightings: Incomputability, Finite Models, and RE Construction

Formalization of the computability results from §3.1 (including §3.1.1 `sec:re`) of
Saeed Salehi, *On Chaitin's Heuristic Principle and Halting Probability* (`arXiv:2310.14807v8`),
using only standard Lean axioms.

## Main declarations
- `Papers.arxiv_2310_14807.IsComputableRealWeighing`, `IsExactComputableWeighing`,
  `computablePred_of_rePred_and_compl`: computable real-valued weightings and Post's theorem.
- `Papers.arxiv_2310_14807.provable_empty_iff_neg_equiv_bot`,
  `provable_empty_iff_weight_neg_eq_bot`, `not_isComputableRealWeighing_of_isUndecidable`,
  `isEssentiallyUndecidable_robinsonQ`, `isUndecidable_empty_arithmetic`,
  `not_isComputableRealWeighing_arithmetic`:
  undecidability implies incomputability of any weighing satisfying `HP` and `EP` (`thm:hpep`),
  with a non-vacuity witness in `Language.arithmetic`.
- `Papers.arxiv_2310_14807.isComputableRealWeighing_weightV`:
  computability of the binary series weighing `weightV` over a decidable logic.
- `Papers.arxiv_2310_14807.trivFinStructure`, `weightFinModels`,
  `weightFinModels_satisfiesHP`, `weightFinModels_cardGe`, `weightFinModels_range_finite`,
  `weightFinModels_range_ncard`, `weightFinModels_exactComputable`, `weightFinModels_computable`,
  `weightFinModels_computable_finiteTheories`, `exists_computable_hp_weighing_finiteLanguage`:
  computable `(n + 1)`-valued `HP`-satisfying weightings via `n` pairwise non-equinumerous
  finite models (`thm:noep`).
- `Papers.arxiv_2310_14807.inductiveWeight`, `inductiveWeight_zero`, `inductiveWeight_hp`,
  `inductiveWeight_ep`, `inductiveWeight_cardGe_strictMono`:
  inductive construction of arbitrary `HP + EP` weightings on enumerated theories (`rem`).

## Source correspondence
- `thm:hpep`, `thm:noep`, `rem`, and the decidable-logic computability discussion in §3.1 of
  `arxiv-CHP+Omega-zml.tex` (`arXiv:2310.14807v8`).
-/

public section

namespace Papers.arxiv_2310_14807

open FirstOrder FirstOrder.Language

universe u v

/-! ### 1. Computable Real-Valued Weightings and Post's Theorem -/

section ComputableWeighingDefs

variable {L : Language.{0, 0}} [ComputableLanguage L]

/-- A weighing `W : L.Theory → ℝ` is computably approximable on sentences if there is a computable
rational approximation `approx c k` converging to `W {ψ}` within `2⁻ᵏ` at `c = encodeSentence ψ`.
-/
def IsComputableRealWeighing (W : L.Theory → ℝ) : Prop :=
  ∃ approx : ℕ → ℕ → ℚ, Computable₂ approx ∧
    ∀ (ψ : L.Sentence) (k : ℕ),
      |(approx (encodeSentence ψ) k : ℝ) - W ({ψ} : L.Theory)| ≤ (2 : ℝ)⁻¹ ^ k

lemma isComputableRealWeighing_def (W : L.Theory → ℝ) :
    IsComputableRealWeighing W =
      (∃ approx : ℕ → ℕ → ℚ, Computable₂ approx ∧
        ∀ (ψ : L.Sentence) (k : ℕ),
          |(approx (encodeSentence ψ) k : ℝ) - W ({ψ} : L.Theory)| ≤ (2 : ℝ)⁻¹ ^ k) := by
  rfl

@[simp]
lemma isComputableRealWeighing_iff {W : L.Theory → ℝ} :
    IsComputableRealWeighing W ↔
      ∃ approx : ℕ → ℕ → ℚ, Computable₂ approx ∧
        ∀ (ψ : L.Sentence) (k : ℕ),
          |(approx (encodeSentence ψ) k : ℝ) - W ({ψ} : L.Theory)| ≤ (2 : ℝ)⁻¹ ^ k :=
  Iff.rfl

/-- A weighing `W : L.Theory → ℝ` is exactly computable on sentences if its values `W {ψ}` are
computed by a computable rational function of `encodeSentence ψ`. -/
def IsExactComputableWeighing (W : L.Theory → ℝ) : Prop :=
  ∃ f : ℕ → ℚ, Computable f ∧
    ∀ ψ : L.Sentence, (f (encodeSentence ψ) : ℝ) = W ({ψ} : L.Theory)

lemma isExactComputableWeighing_def (W : L.Theory → ℝ) :
    IsExactComputableWeighing W =
      (∃ f : ℕ → ℚ, Computable f ∧
        ∀ ψ : L.Sentence, (f (encodeSentence ψ) : ℝ) = W ({ψ} : L.Theory)) := by
  rfl

@[simp]
lemma isExactComputableWeighing_iff {W : L.Theory → ℝ} :
    IsExactComputableWeighing W ↔
      ∃ f : ℕ → ℚ, Computable f ∧
        ∀ ψ : L.Sentence, (f (encodeSentence ψ) : ℝ) = W ({ψ} : L.Theory) :=
  Iff.rfl

/-- Every exact computable rational weighing is a computable real-valued weighing. -/
theorem IsExactComputableWeighing.isComputableRealWeighing {W : L.Theory → ℝ}
    (hW : IsExactComputableWeighing W) : IsComputableRealWeighing W := by
  obtain ⟨f, hf, hfeq⟩ := hW
  refine ⟨fun c _ ↦ f c, hf.comp Computable.fst, fun ψ k ↦ ?_⟩
  rw [hfeq ψ, sub_self, abs_zero]
  positivity

end ComputableWeighingDefs

/-- **Post's theorem**: a predicate on `ℕ` is computable if both it and its complement are
computably enumerable (`REPred`). -/
theorem computablePred_of_rePred_and_compl {p : ℕ → Prop}
    (hp : REPred p) (hnp : REPred fun n ↦ ¬ p n) : ComputablePred p :=
  ComputablePred.computable_iff_re_compl_re'.mpr ⟨hp, hnp⟩

/-! ### 2. Undecidability Implies Incomputability (`thm:hpep`) -/

section UndecidabilityImpliesIncomputability

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact Computable.computablePred (hp.decide.comp hf)

/-- Classical-logic equivalence used in `thm:hpep`: a sentence `ψ` is valid (`∅ ⊢ ψ`) iff
`{∼ψ} ≡ {⊥}`. -/
theorem provable_empty_iff_neg_equiv_bot {L : Language.{u, v}} (ψ : L.Sentence) :
    (∅ : L.Theory).Provable ψ ↔ TheoryEquiv ({∼ψ} : L.Theory) ({⊥} : L.Theory) := by
  rw [theoryEquiv_iff]
  constructor
  · intro hψ
    refine ⟨?_, ?_⟩
    · rw [theoryEntails_singleton_iff]
      exact Theory.Provable.mp (Theory.Provable.ax (Set.mem_singleton (∼ψ)))
        (hψ.mono (Set.empty_subset _))
    · rw [theoryEntails_singleton_iff]
      exact Theory.provable_singleton_bot L (∼ψ)
  · intro heq
    have hbot : ({∼ψ} : L.Theory).Provable (⊥ : L.Sentence) :=
      theoryEntails_singleton_iff.mp heq.1
    rw [Set.singleton_def] at hbot
    exact Theory.Provable.by_contra hbot

/-- Under `HP` and `EP`, validity of a sentence `ψ` is equivalent to `W {∼ψ} = W {⊥}`. -/
theorem provable_empty_iff_weight_neg_eq_bot {L : Language.{u, v}} {W : L.Theory → ℝ}
    (hHP : SatisfiesHP W) (hEP : SatisfiesEP W) (ψ : L.Sentence) :
    (∅ : L.Theory).Provable ψ ↔ W ({∼ψ} : L.Theory) = W ({⊥} : L.Theory) := by
  rw [provable_empty_iff_neg_equiv_bot]
  constructor
  · intro heq
    rw [theoryEquiv_iff] at heq
    have hle := satisfiesHP_iff_le.mp hHP
    exact le_antisymm (hle _ _ heq.2) (hle _ _ heq.1)
  · intro hW
    exact (satisfiesEP_iff.mp hEP) _ _ hW

private lemma exists_pow_inv_two_mul_four_lt {d : ℝ} (hd : 0 < d) :
    ∃ k : ℕ, 4 * (2 : ℝ)⁻¹ ^ k < d := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / d)
  refine ⟨k, ?_⟩
  have hlt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h4 : 4 / d < (2 : ℝ) ^ k := hk.trans hlt_pow
  rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ h2pos]
  exact ((div_lt_iff₀ hd).mp h4).trans_eq (mul_comm _ _)

/-- **Theorem (`thm:hpep`)**: over an undecidable classical first-order logic, no weighing
satisfying both `HP` and `EP` is computably approximable. -/
theorem not_isComputableRealWeighing_of_isUndecidable
    {L : Language.{0, 0}} [ComputableLanguage L] {W : L.Theory → ℝ}
    (hund : (∅ : L.Theory).IsUndecidable)
    (hHP : SatisfiesHP W) (hEP : SatisfiesEP W) :
    ¬ IsComputableRealWeighing W := by
  rintro ⟨approx, happrox, herr⟩
  have hRE : REPred (∅ : L.Theory).consequenceCodes :=
    Theory.isRE_consequenceCodes_of_isRE (Theory.IsRE.of_finite Set.finite_empty)
  have hLhs : Computable fun p : ℕ × ℕ ↦ (2 : ℚ) * (2 : ℚ)⁻¹ ^ p.2 :=
    Computability.computable_rat_mul.comp (Computable.const (2 : ℚ))
      (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Computable.snd)
  have hRhs : Computable fun p : ℕ × ℕ ↦
      |approx (negCode p.1) p.2 - approx falsumCode p.2| :=
    Computability.computable_rat_abs.comp
      (Computability.computable_rat_sub.comp
        (happrox.comp (primrec_negCode.to_comp.comp Computable.fst) Computable.snd)
        (happrox.comp (Computable.const falsumCode) Computable.snd))
  have hSepComp : ComputablePred (fun p : ℕ × ℕ ↦
      isSentenceCode L p.1 ∧
        (2 : ℚ) * (2 : ℚ)⁻¹ ^ p.2 < |approx (negCode p.1) p.2 - approx falsumCode p.2|) :=
    ComputablePred.and (computablePred_comp (computablePred_isSentenceCode L) Computable.fst)
      (computablePred_comp Computability.computablePred_rat_lt (hLhs.pair hRhs))
  have hSepRE : REPred fun c : ℕ ↦ ∃ k : ℕ, isSentenceCode L c ∧
      (2 : ℚ) * (2 : ℚ)⁻¹ ^ k < |approx (negCode c) k - approx falsumCode k| :=
    ComputablePred.rePred_exists
      (p := fun c k ↦ isSentenceCode L c ∧
        (2 : ℚ) * (2 : ℚ)⁻¹ ^ k < |approx (negCode c) k - approx falsumCode k|) hSepComp
  have hComplRE : REPred fun c ↦ ¬ (∅ : L.Theory).consequenceCodes c := by
    refine (((computablePred_isSentenceCode L).not.to_re).or hSepRE).of_eq fun c ↦ ?_
    constructor
    · rintro (hns | ⟨k, ⟨ψ, rfl⟩, hsep⟩)
      · rintro ⟨ψ, _, rfl⟩; exact hns ⟨ψ, rfl⟩
      · intro hcons
        have hprov : (∅ : L.Theory).Provable ψ :=
          (Theory.provable_iff_models _ _).mpr
            ((Theory.consequenceCodes_encodeSentence_iff _ _).mp hcons)
        have hWeq : W ({∼ψ} : L.Theory) = W ({⊥} : L.Theory) :=
          (provable_empty_iff_weight_neg_eq_bot hHP hEP ψ).mp hprov
        have hneg : encodeSentence (∼ψ) = negCode (encodeSentence ψ) := by
          rw [encodeSentence_def, encodeFormula_def, encodeBoundedFormula_not]; rfl
        have hbot : encodeSentence (⊥ : L.Sentence) = falsumCode := by
          rw [encodeSentence_def, encodeFormula_def, encodeBoundedFormula_bot]
        have h1 : |(approx (negCode (encodeSentence ψ)) k : ℝ) - W ({∼ψ} : L.Theory)| ≤
            (2 : ℝ)⁻¹ ^ k := by simpa [hneg] using herr (∼ψ) k
        have h2 : |(approx falsumCode k : ℝ) - W ({⊥} : L.Theory)| ≤ (2 : ℝ)⁻¹ ^ k := by
          simpa [hbot] using herr (⊥ : L.Sentence) k
        have htri : |(approx (negCode (encodeSentence ψ)) k : ℝ) - (approx falsumCode k : ℝ)| ≤
            2 * (2 : ℝ)⁻¹ ^ k := by
          have hsub : (approx (negCode (encodeSentence ψ)) k : ℝ) - (approx falsumCode k : ℝ) =
              ((approx (negCode (encodeSentence ψ)) k : ℝ) - W ({∼ψ} : L.Theory)) -
                ((approx falsumCode k : ℝ) - W ({⊥} : L.Theory)) := by rw [hWeq]; ring
          rw [hsub]
          calc |((approx (negCode (encodeSentence ψ)) k : ℝ) - W ({∼ψ} : L.Theory)) -
                  ((approx falsumCode k : ℝ) - W ({⊥} : L.Theory))|
              ≤ |(approx (negCode (encodeSentence ψ)) k : ℝ) - W ({∼ψ} : L.Theory)| +
                  |(approx falsumCode k : ℝ) - W ({⊥} : L.Theory)| := abs_sub _ _
            _ ≤ (2 : ℝ)⁻¹ ^ k + (2 : ℝ)⁻¹ ^ k := add_le_add h1 h2
            _ = 2 * (2 : ℝ)⁻¹ ^ k := by ring
        have hsepR : (2 : ℝ) * (2 : ℝ)⁻¹ ^ k <
            |(approx (negCode (encodeSentence ψ)) k : ℝ) - (approx falsumCode k : ℝ)| := by
          have hcast := (Rat.cast_lt (K := ℝ)).mpr hsep
          push_cast at hcast
          exact hcast
        linarith
    · intro hnc
      by_cases hsc : isSentenceCode L c
      · right
        obtain ⟨ψ, rfl⟩ := hsc
        have hnp : ¬ (∅ : L.Theory).Provable ψ := fun hprov ↦
          hnc ((Theory.consequenceCodes_encodeSentence_iff _ _).mpr
            ((Theory.provable_iff_models _ _).mp hprov))
        have hne : W ({∼ψ} : L.Theory) ≠ W ({⊥} : L.Theory) := fun heq ↦
          hnp ((provable_empty_iff_weight_neg_eq_bot hHP hEP ψ).mpr heq)
        have hd : 0 < |W ({∼ψ} : L.Theory) - W ({⊥} : L.Theory)| :=
          abs_pos.mpr (sub_ne_zero.mpr hne)
        obtain ⟨k, hk⟩ := exists_pow_inv_two_mul_four_lt hd
        refine ⟨k, ⟨ψ, rfl⟩, ?_⟩
        have hneg : encodeSentence (∼ψ) = negCode (encodeSentence ψ) := by
          rw [encodeSentence_def, encodeFormula_def, encodeBoundedFormula_not]; rfl
        have hbot : encodeSentence (⊥ : L.Sentence) = falsumCode := by
          rw [encodeSentence_def, encodeFormula_def, encodeBoundedFormula_bot]
        have h1 : |(approx (negCode (encodeSentence ψ)) k : ℝ) - W ({∼ψ} : L.Theory)| ≤
            (2 : ℝ)⁻¹ ^ k := by simpa [hneg] using herr (∼ψ) k
        have h2 : |(approx falsumCode k : ℝ) - W ({⊥} : L.Theory)| ≤ (2 : ℝ)⁻¹ ^ k := by
          simpa [hbot] using herr (⊥ : L.Sentence) k
        have htri : |W ({∼ψ} : L.Theory) - W ({⊥} : L.Theory)| ≤
            |(approx (negCode (encodeSentence ψ)) k : ℝ) - W ({∼ψ} : L.Theory)| +
              |(approx (negCode (encodeSentence ψ)) k : ℝ) - (approx falsumCode k : ℝ)| +
              |(approx falsumCode k : ℝ) - W ({⊥} : L.Theory)| := by
          have heq : W ({∼ψ} : L.Theory) - W ({⊥} : L.Theory) =
              -(approx (negCode (encodeSentence ψ)) k - W ({∼ψ} : L.Theory)) +
                ((approx (negCode (encodeSentence ψ)) k : ℝ) - (approx falsumCode k : ℝ)) +
                ((approx falsumCode k : ℝ) - W ({⊥} : L.Theory)) := by ring
          rw [heq]
          calc |-(approx (negCode (encodeSentence ψ)) k - W ({∼ψ} : L.Theory)) +
                  ((approx (negCode (encodeSentence ψ)) k : ℝ) - (approx falsumCode k : ℝ)) +
                  ((approx falsumCode k : ℝ) - W ({⊥} : L.Theory))|
              ≤ |-(approx (negCode (encodeSentence ψ)) k - W ({∼ψ} : L.Theory)) +
                  ((approx (negCode (encodeSentence ψ)) k : ℝ) - (approx falsumCode k : ℝ))| +
                  |(approx falsumCode k : ℝ) - W ({⊥} : L.Theory)| := abs_add_le _ _
            _ ≤ |-(approx (negCode (encodeSentence ψ)) k - W ({∼ψ} : L.Theory))| +
                  |(approx (negCode (encodeSentence ψ)) k : ℝ) - (approx falsumCode k : ℝ)| +
                  |(approx falsumCode k : ℝ) - W ({⊥} : L.Theory)| := by
                    gcongr; exact abs_add_le _ _
            _ = |(approx (negCode (encodeSentence ψ)) k : ℝ) - W ({∼ψ} : L.Theory)| +
                  |(approx (negCode (encodeSentence ψ)) k : ℝ) - (approx falsumCode k : ℝ)| +
                  |(approx falsumCode k : ℝ) - W ({⊥} : L.Theory)| := by rw [abs_neg]
        have hsepR : (2 : ℝ) * (2 : ℝ)⁻¹ ^ k <
            |(approx (negCode (encodeSentence ψ)) k : ℝ) - (approx falsumCode k : ℝ)| := by
          linarith
        rw [← Rat.cast_lt (K := ℝ)]
        push_cast
        exact hsepR
      · exact Or.inl hsc
  exact hund (computablePred_of_rePred_and_compl hRE hComplRE)

/-- Robinson's arithmetic `Q` is essentially undecidable (via strong representability in `theoryR`
and diagonalization). -/
theorem isEssentiallyUndecidable_robinsonQ :
    FirstOrder.Arithmetic.robinsonQ.IsEssentiallyUndecidable := by
  refine ⟨⟨Theory.ModelType.of FirstOrder.Arithmetic.robinsonQ ℕ⟩, ?_⟩
  intro T' hsub hsat hdec
  let I := SyntacticInterpretation.id Language.arithmetic
  have hP : ComputablePred fun c ↦ ¬ T'.consequenceCodes (diagCode I c) :=
    (computablePred_comp hdec (computable_diagCode I)).not
  obtain ⟨φ, hφ⟩ := FirstOrder.Arithmetic.exists_strong_rep_of_computablePred.{0} hP
  let c₀ : ℕ := encodeBoundedFormula φ
  let σ : Language.arithmetic.Sentence := I.atNumeral φ c₀
  have hPc₀ : (¬ T'.consequenceCodes (diagCode I c₀)) ↔ ¬ (T' ⊨ᵇ σ) := by
    rw [diagCode_encodeBoundedFormula I φ, Theory.consequenceCodes_encodeSentence_iff]
  have hModel : ∀ M : Theory.ModelType.{0, 0, 0} T', (M ⊨ σ) ↔ ¬ (T' ⊨ᵇ σ) := by
    intro M
    have _ : M ⊨ FirstOrder.Arithmetic.robinsonQ := Theory.Model.mono M.is_model hsub
    have _ : M ⊨ FirstOrder.Arithmetic.theoryR :=
      FirstOrder.Arithmetic.models_theoryR_of_models_robinsonQ M
    have hJ : I.Interprets M M _root_.id := SyntacticInterpretation.interprets_id M
    rw [I.realize_atNumeral_iff hJ φ c₀]
    constructor
    · rintro ⟨x, _, hx, hrx⟩
      have hx' : x = FirstOrder.Arithmetic.evalNumeral M c₀ := hx
      rw [hx'] at hrx
      exact hPc₀.mp ((hφ M c₀).mp hrx)
    · intro hnt
      refine ⟨FirstOrder.Arithmetic.evalNumeral M c₀,
        SyntacticInterpretation.mem_domSet_id _, rfl, (hφ M c₀).mpr (hPc₀.mpr hnt)⟩
  by_cases hmod : T' ⊨ᵇ σ
  · obtain ⟨M⟩ := hsat
    exact (hModel M).mp (hmod.realize_sentence M) hmod
  · apply hmod
    rw [Theory.models_sentence_iff]
    intro M
    exact (hModel M).mpr hmod

/-- Non-vacuity witness for `thm:hpep`: pure first-order logic in `Language.arithmetic` (the empty
theory) is undecidable, by Tarski's finite-subtheory criterion applied to Robinson's `Q`. -/
theorem isUndecidable_empty_arithmetic :
    (∅ : Language.arithmetic.Theory).IsUndecidable :=
  (Theory.isHereditarilyUndecidable_of_finite_essentiallyUndecidable
    ⟨Theory.ModelType.of FirstOrder.Arithmetic.robinsonQ ℕ⟩
    Set.Subset.rfl
    FirstOrder.Arithmetic.robinsonQ_finite
    isEssentiallyUndecidable_robinsonQ)
    ∅ (Set.empty_subset _)

/-- Concrete instance of `thm:hpep`: no weighing on `Language.arithmetic` satisfying both `HP` and
`EP` is computably approximable. -/
theorem not_isComputableRealWeighing_arithmetic {W : Language.arithmetic.Theory → ℝ}
    (hHP : SatisfiesHP W) (hEP : SatisfiesEP W) :
    ¬ IsComputableRealWeighing W :=
  not_isComputableRealWeighing_of_isUndecidable isUndecidable_empty_arithmetic hHP hEP

end UndecidabilityImpliesIncomputability

/-! ### 3. Positive Computability of `weightV` Over a Decidable Logic -/

section DecidableLogicPositive

private lemma weightV_term_summable {L : Language.{u, v}} (ψ : ℕ → L.Sentence) (T : L.Theory) :
    Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * sigmaSeq ψ T n := by
  have hgeo : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) := by
    have h0 : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    simpa [pow_succ] using h0.mul_right (2 : ℝ)⁻¹
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeo
  · rcases sigmaSeq_zero_or_one ψ T n with h | h <;> rw [h] <;> positivity
  · rcases sigmaSeq_zero_or_one ψ T n with h | h
    · rw [h, mul_zero]; positivity
    · rw [h, mul_one]

private def partialWeightVNum (dec : ℕ → Bool) (codeOf : ℕ → ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * partialWeightVNum dec codeOf c k + cond (dec (impCode c (codeOf k))) 1 0

private lemma computable₂_partialWeightVNum {dec : ℕ → Bool} {codeOf : ℕ → ℕ}
    (hdec : Computable dec) (hcode : Computable codeOf) :
    Computable₂ (partialWeightVNum dec codeOf) := by
  have hcond : Computable fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
      dec (impCode q.1.1 (codeOf q.2.1)) :=
    hdec.comp (primrec₂_impCode.to_comp.comp
      (Computable.fst.comp Computable.fst) (hcode.comp (Computable.fst.comp Computable.snd)))
  have hstep : Computable₂ fun (p : ℕ × ℕ) (acc : ℕ × ℕ) ↦
      2 * acc.2 + cond (dec (impCode p.1 (codeOf acc.1))) 1 0 :=
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.snd))
      (Computable.cond hcond (Computable.const 1) (Computable.const 0))).to₂
  have hrec := Computable.nat_rec (α := ℕ × ℕ) (σ := ℕ)
    Computable.snd (Computable.const 0) hstep
  refine hrec.of_eq (g := fun p : ℕ × ℕ ↦ partialWeightVNum dec codeOf p.1 p.2) fun ⟨c, k⟩ ↦ ?_
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun x ↦ 2 * x + _) ih

private def partialWeightV (dec : ℕ → Bool) (codeOf : ℕ → ℕ) (c k : ℕ) : ℚ :=
  (partialWeightVNum dec codeOf c k : ℚ) / (2 : ℚ) ^ k

private lemma computable₂_partialWeightV {dec : ℕ → Bool} {codeOf : ℕ → ℕ}
    (hdec : Computable dec) (hcode : Computable codeOf) :
    Computable₂ (partialWeightV dec codeOf) :=
  (Computability.computable_rat_div.comp
    (Computability.computable_rat_ofNat.comp (computable₂_partialWeightVNum hdec hcode))
    (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)) Computable.snd)).to₂

private lemma partialWeightV_eq_sum {L : Language.{0, 0}} [ComputableLanguage L]
    {dec : ℕ → Bool} {ψ : ℕ → L.Sentence}
    (hdec_iff : ∀ c, (dec c = true) ↔ (∅ : L.Theory).consequenceCodes c)
    (φ : L.Sentence) (k : ℕ) :
    (partialWeightV dec (fun n ↦ encodeSentence (ψ n)) (encodeSentence φ) k : ℝ) =
      ∑ i ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (i + 1) * sigmaSeq ψ ({φ} : L.Theory) i := by
  induction k with
  | zero => simp [partialWeightV, partialWeightVNum]
  | succ k ih =>
    have hstep :
        (partialWeightV dec (fun n ↦ encodeSentence (ψ n)) (encodeSentence φ) (k + 1) : ℝ) =
        (partialWeightV dec (fun n ↦ encodeSentence (ψ n)) (encodeSentence φ) k : ℝ) +
          (2 : ℝ)⁻¹ ^ (k + 1) *
            ((cond (dec (impCode (encodeSentence φ) (encodeSentence (ψ k)))) 1 0 : ℕ) : ℝ) := by
      simp only [partialWeightV, partialWeightVNum]
      push_cast
      rw [pow_succ, inv_pow, ← div_eq_inv_mul]
      field_simp
      ring
    rw [hstep, ih, Finset.sum_range_succ]
    congr 1
    have hprov : (dec (impCode (encodeSentence φ) (encodeSentence (ψ k))) = true) ↔
        ({φ} : L.Theory).Provable (ψ k) := by
      have himp : impCode (encodeSentence φ) (encodeSentence (ψ k)) =
          encodeSentence (φ ⟹ ψ k) := by
        simp only [encodeSentence_def, encodeFormula_def, encodeBoundedFormula_imp]
      rw [himp, hdec_iff, Theory.consequenceCodes_encodeSentence_iff,
        ← Theory.provable_iff_models, Theory.provable_imp_iff_provable_insert, ← Set.singleton_def]
    cases hb : dec (impCode (encodeSentence φ) (encodeSentence (ψ k)))
    · have hnp : ¬ ({φ} : L.Theory).Provable (ψ k) :=
        fun hp ↦ Bool.false_ne_true (hb ▸ hprov.mpr hp)
      rw [Bool.cond_false, sigmaSeq_eq_zero_iff.mpr hnp, Nat.cast_zero]
    · have hp : ({φ} : L.Theory).Provable (ψ k) := hprov.mp hb
      rw [Bool.cond_true, sigmaSeq_eq_one_iff.mpr hp, Nat.cast_one]

/-- Over a decidable first-order logic with an effective enumeration of sentences `ψ`, the binary
series weighing `weightV ψ` is computably approximable on sentences (§3.1). -/
theorem isComputableRealWeighing_weightV
    {L : Language.{0, 0}} [ComputableLanguage L]
    (hdec : (∅ : L.Theory).IsDecidable)
    (ψ : ℕ → L.Sentence)
    (hψ : Computable fun n ↦ encodeSentence (ψ n)) :
    IsComputableRealWeighing (weightV ψ) := by
  obtain ⟨dec, hdec_comp, hdec_eq⟩ := ComputablePred.computable_iff.mp hdec
  have hdec_iff : ∀ c, (dec c = true) ↔ (∅ : L.Theory).consequenceCodes c := fun c ↦ by
    have := congrFun hdec_eq c
    simpa using this.symm
  refine ⟨partialWeightV dec (fun n ↦ encodeSentence (ψ n)),
    computable₂_partialWeightV hdec_comp hψ, fun φ k ↦ ?_⟩
  rw [partialWeightV_eq_sum hdec_iff φ k, weightV_def]
  have hsum := weightV_term_summable ψ ({φ} : L.Theory)
  have hsplit := hsum.sum_add_tsum_nat_add k
  have hdiff : (∑ i ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (i + 1) * sigmaSeq ψ ({φ} : L.Theory) i) -
      ∑' n, (2 : ℝ)⁻¹ ^ (n + 1) * sigmaSeq ψ ({φ} : L.Theory) n =
      -(∑' n, (2 : ℝ)⁻¹ ^ (n + k + 1) * sigmaSeq ψ ({φ} : L.Theory) (n + k)) := by linarith
  rw [hdiff, abs_neg]
  have htail_nonneg :
      0 ≤ ∑' n, (2 : ℝ)⁻¹ ^ (n + k + 1) * sigmaSeq ψ ({φ} : L.Theory) (n + k) := by
    refine tsum_nonneg fun n ↦ ?_
    rcases sigmaSeq_zero_or_one ψ ({φ} : L.Theory) (n + k) with h | h <;> rw [h] <;> positivity
  rw [abs_of_nonneg htail_nonneg]
  have hrewrite : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + k + 1)) =
      fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ)⁻¹ ^ n := by
    funext n; rw [add_assoc, pow_add, mul_comm]
  have hgeo_tail : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + k + 1) := by
    rw [hrewrite]
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hle : (∑' n, (2 : ℝ)⁻¹ ^ (n + k + 1) * sigmaSeq ψ ({φ} : L.Theory) (n + k)) ≤
      ∑' n, (2 : ℝ)⁻¹ ^ (n + k + 1) := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (hsum.comp_injective (add_left_injective k)) hgeo_tail
    rcases sigmaSeq_zero_or_one ψ ({φ} : L.Theory) (n + k) with h | h
    · rw [h, mul_zero]; positivity
    · rw [h, mul_one]
  have hgeo_val : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + k + 1)) = (2 : ℝ)⁻¹ ^ k := by
    have htwo : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) = 2 := by simpa [one_div] using tsum_geometric_two
    rw [hrewrite, tsum_mul_left, htwo, pow_succ]
    ring
  exact hle.trans_eq hgeo_val

end DecidableLogicPositive

/-! ### 4. Computable `(n + 1)`-Valued Weightings Satisfying `HP` (`thm:noep`) -/

section FiniteModelsWeighing

/-- Trivial `L`-structure on `Fin (m + 1)` where every function symbol maps to `0` and every
relation symbol is `False`. -/
@[expose, instance_reducible]
def trivFinStructure (L : Language.{u, v}) (m : ℕ) : L.Structure (Fin (m + 1)) where
  funMap _ _ := 0
  RelMap _ _ := False

lemma trivFinStructure_funMap {L : Language.{u, v}} {m k : ℕ} (f : L.Functions k)
    (x : Fin k → Fin (m + 1)) :
    @Structure.funMap L (Fin (m + 1)) (trivFinStructure L m) k f x = 0 :=
  rfl

lemma trivFinStructure_relMap {L : Language.{u, v}} {m k : ℕ} (R : L.Relations k)
    (x : Fin k → Fin (m + 1)) :
    @Structure.RelMap L (Fin (m + 1)) (trivFinStructure L m) k R x = False :=
  rfl

/-- The `(n + 1)`-valued weighing from `thm:noep`: the number of finite structures among
`Fin 1, Fin 2, ..., Fin n` (equipped with `trivFinStructure`) that do not model `T`. -/
noncomputable def weightFinModels (L : Language.{u, v}) (n : ℕ) (T : L.Theory) : ℝ :=
  by classical
  exact ((Finset.univ.filter fun k : Fin n ↦
    ¬ (@Theory.Model L (Fin (k.1 + 1)) (trivFinStructure L k.1) T)).card : ℝ)

lemma weightFinModels_def (L : Language.{u, v}) (n : ℕ) (T : L.Theory) :
    weightFinModels L n T = by classical
      exact ((Finset.univ.filter fun k : Fin n ↦
        ¬ (@Theory.Model L (Fin (k.1 + 1)) (trivFinStructure L k.1) T)).card : ℝ) := by
  rfl

/-- `weightFinModels L n` satisfies Chaitin's Heuristic Principle (`HP`), proved via the
pigeonhole argument of `thm:noep`. -/
theorem weightFinModels_satisfiesHP (L : Language.{u, v}) (n : ℕ) :
    SatisfiesHP (weightFinModels L n) := by
  classical
  rw [satisfiesHP_iff]
  intro T U hgt hTU
  rw [weightFinModels_def, weightFinModels_def] at hgt
  have hcard : (Finset.univ.filter fun k : Fin n ↦
        ¬ (@Theory.Model L (Fin (k.1 + 1)) (trivFinStructure L k.1) T)).card <
      (Finset.univ.filter fun k : Fin n ↦
        ¬ (@Theory.Model L (Fin (k.1 + 1)) (trivFinStructure L k.1) U)).card := by
    exact_mod_cast hgt
  obtain ⟨k, hkU, hkT⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hkU hkT
  apply hkU
  let _ : L.Structure (Fin (k.1 + 1)) := trivFinStructure L k.1
  have _ : (Fin (k.1 + 1)) ⊨ T := hkT
  rw [Theory.model_iff]
  intro ψ hψ
  exact ((theoryEntails_iff.mp hTU) ψ hψ).models.realize_sentence (Fin (k.1 + 1))

/-- For any `j ≤ n`, the cardinality sentence `Sentence.cardGe L (j + 1)` has weight `j` under
`weightFinModels L n`. -/
theorem weightFinModels_cardGe (L : Language.{u, v}) {n j : ℕ} (hj : j ≤ n) :
    weightFinModels L n ({Sentence.cardGe L (j + 1)} : L.Theory) = (j : ℝ) := by
  classical
  rw [weightFinModels_def]
  have hfilt : (Finset.univ.filter fun k : Fin n ↦
      ¬ (@Theory.Model L (Fin (k.1 + 1)) (trivFinStructure L k.1)
          ({Sentence.cardGe L (j + 1)} : L.Theory))) =
      Finset.univ.filter fun k : Fin n ↦ k.1 < j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let _ : L.Structure (Fin (k.1 + 1)) := trivFinStructure L k.1
    rw [Theory.model_singleton_iff, Sentence.realize_cardGe, Cardinal.mk_fintype,
      Fintype.card_fin]
    have hnat : ((j + 1 : ℕ) : Cardinal) ≤ ((k.1 + 1 : ℕ) : Cardinal) ↔ j + 1 ≤ k.1 + 1 :=
      Nat.cast_le
    rw [hnat]
    omega
  rw [hfilt]
  have hcard : (Finset.univ.filter fun k : Fin n ↦ k.1 < j).card = j := by
    have heq : (Finset.univ.filter fun k : Fin n ↦ k.1 < j).image Fin.val = Finset.range j := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨k, hk, hkm⟩ ↦ hkm ▸ hk, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
  rw [hcard]

/-- The image of finite theories under `weightFinModels L n` is the `(n + 1)`-element set
`{0, 1, ..., n}`. -/
theorem weightFinModels_range_finite (L : Language.{u, v}) (n : ℕ) :
    Set.range (fun T : {T : L.Theory // T.Finite} ↦ weightFinModels L n T.1) =
      (fun j : ℕ ↦ (j : ℝ)) '' Set.Iic n := by
  classical
  ext r
  constructor
  · rintro ⟨⟨T, _⟩, rfl⟩
    dsimp only
    rw [weightFinModels_def]
    refine ⟨(Finset.univ.filter fun k : Fin n ↦
        ¬ (@Theory.Model L (Fin (k.1 + 1)) (trivFinStructure L k.1) T)).card, ?_, rfl⟩
    exact (Finset.card_filter_le _ _).trans (by simp)
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨{Sentence.cardGe L (j + 1)}, Set.finite_singleton _⟩, weightFinModels_cardGe L hj⟩

/-- The image of `weightFinModels L n` on finite theories has cardinality `n + 1`. -/
theorem weightFinModels_range_ncard (L : Language.{u, v}) (n : ℕ) :
    (Set.range (fun T : {T : L.Theory // T.Finite} ↦ weightFinModels L n T.1)).ncard = n + 1 := by
  rw [weightFinModels_range_finite, Set.ncard_image_of_injective _ Nat.cast_injective,
    ← Finset.coe_Iic, Set.ncard_coe_finset]
  simp

private def evalTrivTermCode (c : ℕ) (env : List ℕ) : ℕ :=
  if c.unpair.1 = 0 then env.getD (c.unpair.2 / 2) 0 else 0

private lemma primrec₂_evalTrivTermCode : Primrec₂ evalTrivTermCode := by
  have h1 : Primrec fun p : ℕ × List ℕ ↦ p.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have h2 : Primrec fun p : ℕ × List ℕ ↦ p.1.unpair.2 / 2 :=
    Primrec.nat_div.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) (Primrec.const 2)
  have hget : Primrec fun p : ℕ × List ℕ ↦ (p.2[p.1.unpair.2 / 2]?).getD 0 :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd h2) (Primrec.const 0)
  exact (Primrec.ite (Primrec.eq.comp h1 (Primrec.const 0)) hget (Primrec.const 0)).to₂.of_eq
    fun c env ↦ by simp [evalTrivTermCode, List.getD_eq_getElem?_getD]

private lemma evalTrivTermCode_encodeTerm {L : Language.{0, 0}} [ComputableLanguage L]
    {m k : ℕ} (t : L.Term (Empty ⊕ Fin k)) (v : Fin k → Fin (m + 1)) :
    evalTrivTermCode (encodeTerm t) (List.ofFn fun i : Fin k ↦ (v i).val) =
      (@Term.realize L (Fin (m + 1)) (trivFinStructure L m) _ (Sum.elim Empty.elim v) t).val := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · have hdiv : (2 * Encodable.encode i + 1) / 2 = i.val := by
        change (2 * i.val + 1) / 2 = i.val; omega
      simp [evalTrivTermCode, encodeTerm_var, varCode_def, hdiv]
  | func f ts =>
    simp [evalTrivTermCode, encodeTerm_func, funcCode_def, trivFinStructure_funMap]

private def evalTrivFormulaCode (m : ℕ) (c : ℕ) (env : List ℕ) : Bool :=
  match c.unpair.1 with
  | 0 => false
  | 1 => decide (evalTrivTermCode c.unpair.2.unpair.1 env =
      evalTrivTermCode c.unpair.2.unpair.2 env)
  | 2 => false
  | 3 =>
      let c₁ := c.unpair.2.unpair.1
      let c₂ := c.unpair.2.unpair.2
      if _ : c₁ < c then
        if _ : c₂ < c then
          !(evalTrivFormulaCode m c₁ env) || evalTrivFormulaCode m c₂ env
        else false
      else false
  | 4 =>
      let c₁ := c.unpair.2
      if _ : c₁ < c then
        (List.range (m + 1)).all fun a ↦ evalTrivFormulaCode m c₁ (env ++ [a])
      else false
  | _ => false
termination_by c

private lemma evalTrivFormulaCode_encodeBoundedFormula {L : Language.{0, 0}}
    [ComputableLanguage L] (m : ℕ) :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (v : Fin k → Fin (m + 1)),
      (evalTrivFormulaCode m (encodeBoundedFormula φ)
        (List.ofFn fun i : Fin k ↦ (v i).val) = true) ↔
        @BoundedFormula.Realize L (Fin (m + 1)) (trivFinStructure L m) Empty k φ Empty.elim v := by
  let _ : L.Structure (Fin (m + 1)) := trivFinStructure L m
  intro k φ
  induction φ with
  | falsum =>
    intro v
    rw [evalTrivFormulaCode]
    simp [encodeBoundedFormula_falsum, falsumCode_def, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro v
    rw [evalTrivFormulaCode]
    simp only [encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair, decide_eq_true_eq,
      evalTrivTermCode_encodeTerm, BoundedFormula.Realize]
    exact Fin.val_eq_val _ _
  | rel R ts =>
    intro v
    rw [evalTrivFormulaCode]
    simp [encodeBoundedFormula_rel, relCode_def, BoundedFormula.Realize, trivFinStructure_relMap]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro v
    have hlt₁ : encodeBoundedFormula φ₁ <
        Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)) :=
      lt_impCode_left _ _
    have hlt₂ : encodeBoundedFormula φ₂ <
        Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)) :=
      lt_impCode_right _ _
    rw [evalTrivFormulaCode]
    simp only [encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair, hlt₁, hlt₂, ↓reduceDIte,
      Bool.or_eq_true, Bool.not_eq_true', BoundedFormula.realize_imp]
    rw [← ih₁ v, ← ih₂ v]
    cases evalTrivFormulaCode m (encodeBoundedFormula φ₁) (List.ofFn fun i ↦ (v i).val) <;> simp
  | @all k' φ ih =>
    intro v
    have hlt : encodeBoundedFormula φ < Nat.pair 4 (encodeBoundedFormula φ) := lt_allCode _
    rw [evalTrivFormulaCode]
    simp only [encodeBoundedFormula_all, allCode_def, Nat.unpair_pair, hlt, ↓reduceDIte,
      List.all_eq_true, List.mem_range, BoundedFormula.realize_all]
    constructor
    · intro h a
      have hsnoc :
          (List.ofFn fun i : Fin (k' + 1) ↦ (Fin.snoc (α := fun _ ↦ Fin (m + 1)) v a i).val) =
          (List.ofFn fun i : Fin k' ↦ (v i).val) ++ [a.val] := by
        rw [List.ofFn_succ']
        simp [Fin.snoc]
      exact (ih (Fin.snoc v a)).mp (by rw [hsnoc]; exact h a.val a.isLt)
    · intro h a ha
      let a' : Fin (m + 1) := ⟨a, ha⟩
      have hsnoc :
          (List.ofFn fun i : Fin (k' + 1) ↦ (Fin.snoc (α := fun _ ↦ Fin (m + 1)) v a' i).val) =
          (List.ofFn fun i : Fin k' ↦ (v i).val) ++ [a] := by
        rw [List.ofFn_succ']
        simp [Fin.snoc, a']
      rw [← hsnoc]
      exact (ih (Fin.snoc v a')).mpr (h a')

private abbrev EvalState := List (ℕ × List ℕ) × List Bool

private def evalStep (m : ℕ) (s : EvalState) : EvalState :=
  if s.1.length = 0 then s
  else
    let t := (s.1[0]?).getD (0, [])
    let rest := s.1.tail
    let vals := s.2
    if t.1 = 0 then
      (rest, (!(vals.getD 1 false) || vals.getD 0 false) :: vals.drop 2)
    else if t.1 = 1 then
      (rest, (vals.take (m + 1)).all id :: vals.drop (m + 1))
    else
      let c := t.1 - 2
      let env := t.2
      if c.unpair.1 = 1 then
        (rest, decide (evalTrivTermCode c.unpair.2.unpair.1 env =
          evalTrivTermCode c.unpair.2.unpair.2 env) :: vals)
      else if c.unpair.1 = 3 ∧ c.unpair.2.unpair.1 < c ∧ c.unpair.2.unpair.2 < c then
        ((c.unpair.2.unpair.1 + 2, env) :: (c.unpair.2.unpair.2 + 2, env) :: (0, []) :: rest, vals)
      else if c.unpair.1 = 4 ∧ c.unpair.2 < c then
        (((List.range (m + 1)).map fun a ↦ (c.unpair.2 + 2, env ++ [a])) ++ (1, []) :: rest, vals)
      else
        (rest, false :: vals)

private lemma evalStep_nil (m : ℕ) (vals : List Bool) (t : ℕ) :
    (evalStep m)^[t] ([], vals) = ([], vals) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma evalStep_reaches_list (m c : ℕ)
    (ih : ∀ env rest vals,
      ∃ t, (evalStep m)^[t] ((c + 2, env) :: rest, vals) =
        (rest, evalTrivFormulaCode m c env :: vals)) :
    ∀ (l : List ℕ) (env : List ℕ) (rest : List (ℕ × List ℕ)) (vals : List Bool),
      ∃ t, (evalStep m)^[t]
        (((l.map fun a ↦ (c + 2, env ++ [a])) ++ rest), vals) =
        (rest, (l.map fun a ↦ evalTrivFormulaCode m c (env ++ [a])).reverse ++ vals) := by
  intro l
  induction l with
  | nil => intro _ _ _; exact ⟨0, rfl⟩
  | cons a l' ihl =>
    intro env rest vals
    obtain ⟨t₁, ht₁⟩ := ih (env ++ [a]) ((l'.map fun x ↦ (c + 2, env ++ [x])) ++ rest) vals
    obtain ⟨t₂, ht₂⟩ := ihl env rest (evalTrivFormulaCode m c (env ++ [a]) :: vals)
    refine ⟨t₂ + t₁, ?_⟩
    rw [Function.iterate_add_apply]
    change (evalStep m)^[t₂] ((evalStep m)^[t₁]
      ((c + 2, env ++ [a]) :: ((l'.map fun x ↦ (c + 2, env ++ [x])) ++ rest), vals)) = _
    rw [ht₁, ht₂]
    simp [List.append_assoc]

private lemma all_id_reverse_map (l : List ℕ) (f : ℕ → Bool) :
    (l.map f).reverse.all id = l.all f := by
  simp [List.all_reverse, List.all_map]

private lemma evalStep_reaches (m c : ℕ) :
    ∀ (env : List ℕ) (rest : List (ℕ × List ℕ)) (vals : List Bool),
      ∃ t, (evalStep m)^[t] ((c + 2, env) :: rest, vals) =
        (rest, evalTrivFormulaCode m c env :: vals) := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro env rest vals
    rw [evalTrivFormulaCode]
    rcases htag : c.unpair.1 with _ | _ | _ | _ | _ | _
    · exact ⟨1, by simp [evalStep, htag]⟩
    · exact ⟨1, by simp [evalStep, htag]⟩
    · exact ⟨1, by simp [evalStep, htag]⟩
    · by_cases hlt₁ : c.unpair.2.unpair.1 < c
      · by_cases hlt₂ : c.unpair.2.unpair.2 < c
        · obtain ⟨t₁, ht₁⟩ := ih _ hlt₁ env
            ((c.unpair.2.unpair.2 + 2, env) :: (0, []) :: rest) vals
          obtain ⟨t₂, ht₂⟩ := ih _ hlt₂ env ((0, []) :: rest)
            (evalTrivFormulaCode m c.unpair.2.unpair.1 env :: vals)
          refine ⟨1 + t₂ + t₁ + 1, ?_⟩
          rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
          have h0 : (evalStep m)^[1] ((c + 2, env) :: rest, vals) =
              ((c.unpair.2.unpair.1 + 2, env) ::
                (c.unpair.2.unpair.2 + 2, env) :: (0, []) :: rest, vals) := by
            simp [evalStep, htag, hlt₁, hlt₂]
          rw [h0, ht₁, ht₂]
          simp [evalStep, hlt₁, hlt₂]
        · exact ⟨1, by simp [evalStep, htag, hlt₁, hlt₂]⟩
      · exact ⟨1, by simp [evalStep, htag, hlt₁]⟩
    · by_cases hlt : c.unpair.2 < c
      · obtain ⟨t₁, ht₁⟩ := evalStep_reaches_list m c.unpair.2 (ih _ hlt)
          (List.range (m + 1)) env ((1, []) :: rest) vals
        refine ⟨1 + t₁ + 1, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_add_apply]
        have h0 : (evalStep m)^[1] ((c + 2, env) :: rest, vals) =
            (((List.range (m + 1)).map fun a ↦ (c.unpair.2 + 2, env ++ [a])) ++
              (1, []) :: rest, vals) := by
          simp [evalStep, htag, hlt]
        rw [h0, ht₁]
        have hlen : ((List.range (m + 1)).map fun a ↦
            evalTrivFormulaCode m c.unpair.2 (env ++ [a])).reverse.length = m + 1 := by simp
        simp only [Function.iterate_one, evalStep, List.length_cons, Nat.succ_ne_zero, ↓reduceIte,
          List.getElem?_cons_zero, Option.getD_some, List.tail_cons, hlt, ↓reduceDIte,
          List.take_append_of_le_length hlen.ge, List.drop_append_of_le_length hlen.ge]
        rw [List.take_of_length_le hlen.le, List.drop_of_length_le hlen.le, List.nil_append,
          all_id_reverse_map]
      · exact ⟨1, by simp [evalStep, htag, hlt]⟩
    · exact ⟨1, by simp [evalStep, htag]⟩

private lemma primrec_list_take {α : Type*} [Primcodable α] :
    Primrec₂ (fun (n : ℕ) (l : List α) ↦ l.take n) := by
  have hget : Primrec fun q : (ℕ × List α) × (ℕ × List α) ↦ q.1.2[q.2.1]? :=
    Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hstep :=
    (Primrec.option_casesOn hget (Primrec.snd.comp Primrec.snd)
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List α)))).to₂).to₂
  have h := Primrec.nat_rec' (α := ℕ × List α) (β := List α)
    Primrec.fst (Primrec.const ([] : List α)) hstep
  refine h.to₂.of_eq fun n l ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ih]
    by_cases hn : n < l.length
    · rw [List.getElem?_eq_getElem hn, List.take_succ_eq_append_getElem hn]
    · have hge : l.length ≤ n := Nat.le_of_not_lt hn
      rw [List.getElem?_eq_none hge, List.take_of_length_le hge,
        List.take_of_length_le (hge.trans (Nat.le_succ _))]

private lemma primrec_list_drop {α : Type*} [Primcodable α] :
    Primrec₂ (fun (n : ℕ) (l : List α) ↦ l.drop n) := by
  have h : Primrec fun p : ℕ × List α ↦ (List.tail)^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (Primrec.list_tail.comp Primrec.snd).to₂
  refine h.to₂.of_eq fun n l ↦ ?_
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    cases l <;> simp

private lemma primrec_list_all_id : Primrec fun l : List Bool ↦ l.all id := by
  have h : Primrec fun l : List Bool ↦ l.foldr (fun b acc ↦ b && acc) true :=
    Primrec.list_foldr Primrec.id (Primrec.const true)
      (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons b l' ih => simp [ih]

private lemma primrec_evalStep (m : ℕ) : Primrec (evalStep m) := by
  have htasks : Primrec fun s : EvalState ↦ s.1 := Primrec.fst
  have hvals : Primrec fun s : EvalState ↦ s.2 := Primrec.snd
  have ht : Primrec fun s : EvalState ↦ (s.1[0]?).getD (0, []) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp htasks (Primrec.const 0))
      (Primrec.const (0, []))
  have hrest : Primrec fun s : EvalState ↦ s.1.tail := Primrec.list_tail.comp htasks
  have ht1 : Primrec fun s : EvalState ↦ ((s.1[0]?).getD (0, [])).1 := Primrec.fst.comp ht
  have henv : Primrec fun s : EvalState ↦ ((s.1[0]?).getD (0, [])).2 := Primrec.snd.comp ht
  have hc : Primrec fun s : EvalState ↦ ((s.1[0]?).getD (0, [])).1 - 2 :=
    Primrec.nat_sub.comp ht1 (Primrec.const 2)
  have htag : Primrec fun s : EvalState ↦ (((s.1[0]?).getD (0, [])).1 - 2).unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp hc)
  have hbody : Primrec fun s : EvalState ↦ (((s.1[0]?).getD (0, [])).1 - 2).unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp hc)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hgetVal (i : ℕ) : Primrec fun s : EvalState ↦ s.2.getD i false :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp hvals (Primrec.const i))
      (Primrec.const false)).of_eq fun _ ↦ by simp [List.getD_eq_getElem?_getD]
  have hImpComb : Primrec fun s : EvalState ↦
      (s.1.tail, (!(s.2.getD 1 false) || s.2.getD 0 false) :: s.2.drop 2) :=
    hrest.pair (Primrec.list_cons.comp
      (Primrec.or.comp (Primrec.not.comp (hgetVal 1)) (hgetVal 0))
      (primrec_list_drop.comp (Primrec.const 2) hvals))
  have hAllComb : Primrec fun s : EvalState ↦
      (s.1.tail, (s.2.take (m + 1)).all id :: s.2.drop (m + 1)) :=
    hrest.pair (Primrec.list_cons.comp
      (primrec_list_all_id.comp (primrec_list_take.comp (Primrec.const (m + 1)) hvals))
      (primrec_list_drop.comp (Primrec.const (m + 1)) hvals))
  have hFalse : Primrec fun s : EvalState ↦ (s.1.tail, false :: s.2) :=
    hrest.pair (Primrec.list_cons.comp (Primrec.const false) hvals)
  have hEq : Primrec fun s : EvalState ↦
      (s.1.tail, decide (evalTrivTermCode (((s.1[0]?).getD (0, [])).1 - 2).unpair.2.unpair.1
          ((s.1[0]?).getD (0, [])).2 =
        evalTrivTermCode (((s.1[0]?).getD (0, [])).1 - 2).unpair.2.unpair.2
          ((s.1[0]?).getD (0, [])).2) :: s.2) :=
    hrest.pair (Primrec.list_cons.comp
      (Primrec.eq.decide.comp (primrec₂_evalTrivTermCode.comp hb1 henv)
        (primrec₂_evalTrivTermCode.comp hb2 henv)) hvals)
  have hImpPush : Primrec fun s : EvalState ↦
      (((((s.1[0]?).getD (0, [])).1 - 2).unpair.2.unpair.1 + 2, ((s.1[0]?).getD (0, [])).2) ::
        ((((s.1[0]?).getD (0, [])).1 - 2).unpair.2.unpair.2 + 2, ((s.1[0]?).getD (0, [])).2) ::
        (0, []) :: s.1.tail, s.2) :=
    (Primrec.list_cons.comp ((Primrec.nat_add.comp hb1 (Primrec.const 2)).pair henv)
      (Primrec.list_cons.comp ((Primrec.nat_add.comp hb2 (Primrec.const 2)).pair henv)
        (Primrec.list_cons.comp (Primrec.const (0, [])) hrest))).pair hvals
  have hAllList : Primrec fun s : EvalState ↦
      (List.range (m + 1)).map fun a ↦
        ((((s.1[0]?).getD (0, [])).1 - 2).unpair.2 + 2, ((s.1[0]?).getD (0, [])).2 ++ [a]) :=
    Primrec.list_map (Primrec.const (List.range (m + 1)))
      ((Primrec.nat_add.comp (hbody.comp Primrec.fst) (Primrec.const 2)).pair
        (Primrec.list_append.comp (henv.comp Primrec.fst)
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))).to₂
  have hAllPush : Primrec fun s : EvalState ↦
      (((List.range (m + 1)).map fun a ↦
        ((((s.1[0]?).getD (0, [])).1 - 2).unpair.2 + 2, ((s.1[0]?).getD (0, [])).2 ++ [a])) ++
        (1, []) :: s.1.tail, s.2) :=
    (Primrec.list_append.comp hAllList
      (Primrec.list_cons.comp (Primrec.const (1, [])) hrest)).pair hvals
  have hP0 : PrimrecPred fun s : EvalState ↦ s.1.length = 0 :=
    Primrec.eq.comp (Primrec.list_length.comp htasks) (Primrec.const 0)
  have hPt0 : PrimrecPred fun s : EvalState ↦ ((s.1[0]?).getD (0, [])).1 = 0 :=
    Primrec.eq.comp ht1 (Primrec.const 0)
  have hPt1 : PrimrecPred fun s : EvalState ↦ ((s.1[0]?).getD (0, [])).1 = 1 :=
    Primrec.eq.comp ht1 (Primrec.const 1)
  have hPtag1 : PrimrecPred fun s : EvalState ↦ (((s.1[0]?).getD (0, [])).1 - 2).unpair.1 = 1 :=
    Primrec.eq.comp htag (Primrec.const 1)
  have hPtag3 : PrimrecPred fun s : EvalState ↦
      (((s.1[0]?).getD (0, [])).1 - 2).unpair.1 = 3 ∧
        (((s.1[0]?).getD (0, [])).1 - 2).unpair.2.unpair.1 < ((s.1[0]?).getD (0, [])).1 - 2 ∧
        (((s.1[0]?).getD (0, [])).1 - 2).unpair.2.unpair.2 < ((s.1[0]?).getD (0, [])).1 - 2 :=
    (Primrec.eq.comp htag (Primrec.const 3)).and
      ((Primrec.nat_lt.comp hb1 hc).and (Primrec.nat_lt.comp hb2 hc))
  have hPtag4 : PrimrecPred fun s : EvalState ↦
      (((s.1[0]?).getD (0, [])).1 - 2).unpair.1 = 4 ∧
        (((s.1[0]?).getD (0, [])).1 - 2).unpair.2 < ((s.1[0]?).getD (0, [])).1 - 2 :=
    (Primrec.eq.comp htag (Primrec.const 4)).and (Primrec.nat_lt.comp hbody hc)
  exact Primrec.ite hP0 Primrec.id
    (Primrec.ite hPt0 hImpComb
      (Primrec.ite hPt1 hAllComb
        (Primrec.ite hPtag1 hEq
          (Primrec.ite hPtag3 hImpPush
            (Primrec.ite hPtag4 hAllPush hFalse)))))

private lemma computable_evalTrivFormulaCode_empty (m : ℕ) :
    Computable fun c ↦ evalTrivFormulaCode m c [] := by
  have hinit : Primrec fun c : ℕ ↦ ([(c + 2, ([] : List ℕ))], ([] : List Bool)) :=
    (Primrec.list_cons.comp
      ((Primrec.nat_add.comp Primrec.id (Primrec.const 2)).pair (Primrec.const []))
      (Primrec.const [])).pair (Primrec.const [])
  have hiter : Primrec fun p : ℕ × ℕ ↦ (evalStep m)^[p.2] ([(p.1 + 2, [])], []) :=
    Primrec.nat_iterate Primrec.snd (hinit.comp Primrec.fst)
      ((primrec_evalStep m).comp Primrec.snd).to₂
  have hex : ∀ c : ℕ, ∃ t : ℕ, ((evalStep m)^[t] ([(c + 2, [])], [])).1.length = 0 := fun c ↦ by
    obtain ⟨t, ht⟩ := evalStep_reaches m c [] [] []
    exact ⟨t, by rw [ht]; rfl⟩
  have hfind : Computable fun c : ℕ ↦ Nat.find (hex c) :=
    Computable.find
      ((Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp hiter))
        (Primrec.const 0)).computablePred) hex
  have hval : Primrec fun s : EvalState ↦ s.2.getD 0 false :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
      (Primrec.const false)).of_eq fun _ ↦ by simp [List.getD_eq_getElem?_getD]
  refine (hval.to_comp.comp (hiter.to_comp.comp (Computable.id.pair hfind))).of_eq fun c ↦ ?_
  have hnil : ((evalStep m)^[Nat.find (hex c)] ([(c + 2, [])], [])).1 = [] :=
    List.eq_nil_of_length_eq_zero (Nat.find_spec (hex c))
  obtain ⟨t₀, ht₀⟩ := evalStep_reaches m c [] [] []
  let b : Bool := evalTrivFormulaCode m c []
  let vals₁ : List Bool := ((evalStep m)^[Nat.find (hex c)] ([(c + 2, [])], [])).2
  have hs_eq : (evalStep m)^[Nat.find (hex c)] ([(c + 2, [])], []) = ([], vals₁) :=
    Prod.ext hnil rfl
  have hmax₁ : (evalStep m)^[max (Nat.find (hex c)) t₀] ([(c + 2, [])], []) = ([], vals₁) := by
    have : max (Nat.find (hex c)) t₀ = (max (Nat.find (hex c)) t₀ - Nat.find (hex c)) +
        Nat.find (hex c) := by omega
    rw [this, Function.iterate_add_apply, hs_eq, evalStep_nil]
  have hmax₂ : (evalStep m)^[max (Nat.find (hex c)) t₀] ([(c + 2, [])], []) = ([], [b]) := by
    have : max (Nat.find (hex c)) t₀ = (max (Nat.find (hex c)) t₀ - t₀) + t₀ := by omega
    rw [this, Function.iterate_add_apply, ht₀, evalStep_nil]
  have hvals_eq : vals₁ = [b] := congrArg Prod.snd (hmax₁.symm.trans hmax₂)
  change vals₁.getD 0 false = b
  rw [hvals_eq]; rfl

private def countRefutedFinModels (n : ℕ) (c : ℕ) : ℚ :=
  match n with
  | 0 => 0
  | k + 1 => countRefutedFinModels k c + cond (evalTrivFormulaCode k c []) 0 1

private lemma computable_countRefutedFinModels (n : ℕ) :
    Computable (countRefutedFinModels n) := by
  induction n with
  | zero => exact Computable.const (0 : ℚ)
  | succ k ih =>
    exact Computability.computable_rat_add.comp ih
      (Computable.cond (computable_evalTrivFormulaCode_empty k)
        (Computable.const (0 : ℚ)) (Computable.const (1 : ℚ)))

private lemma evalTrivFormulaCode_encodeSentence {L : Language.{0, 0}} [ComputableLanguage L]
    (m : ℕ) (σ : L.Sentence) :
    (evalTrivFormulaCode m (encodeSentence σ) [] = true) ↔
      @Sentence.Realize L (Fin (m + 1)) (trivFinStructure L m) σ := by
  have h := evalTrivFormulaCode_encodeBoundedFormula (L := L) m σ (default : Fin 0 → Fin (m + 1))
  have hlist : (List.ofFn fun i : Fin 0 ↦ ((default : Fin 0 → Fin (m + 1)) i).val) = [] := rfl
  rw [hlist] at h
  rw [encodeSentence_def, encodeFormula_def, h]
  let _ : L.Structure (Fin (m + 1)) := trivFinStructure L m
  rw [Sentence.Realize]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize σ) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _))

private lemma card_filter_fin_eq_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin n ↦ p i.1).card = ((Finset.range n).filter p).card := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext m
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  exact ⟨fun ⟨i, hi, him⟩ ↦ ⟨him ▸ i.2, him ▸ hi⟩, fun ⟨hm, hp⟩ ↦ ⟨⟨m, hm⟩, hp, rfl⟩⟩

private lemma card_filter_fin_succ (k : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin (k + 1) ↦ p i.1).card =
      (Finset.univ.filter fun i : Fin k ↦ p i.1).card + if p k then 1 else 0 := by
  rw [card_filter_fin_eq_range, card_filter_fin_eq_range, Finset.range_add_one,
    Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private lemma countRefutedFinModels_eq_weightFinModels
    {L : Language.{0, 0}} [ComputableLanguage L] (n : ℕ) (σ : L.Sentence) :
    (countRefutedFinModels n (encodeSentence σ) : ℝ) = weightFinModels L n ({σ} : L.Theory) := by
  classical
  induction n with
  | zero => simp [countRefutedFinModels, weightFinModels_def]
  | succ k ih =>
    rw [countRefutedFinModels, Rat.cast_add, ih, weightFinModels_def, weightFinModels_def]
    rw [card_filter_fin_succ k
      (fun m ↦ ¬ (@Theory.Model L (Fin (m + 1)) (trivFinStructure L m) ({σ} : L.Theory)))]
    push_cast
    congr 1
    have hiff : (evalTrivFormulaCode k (encodeSentence σ) [] = true) ↔
        @Theory.Model L (Fin (k + 1)) (trivFinStructure L k) ({σ} : L.Theory) := by
      let _ : L.Structure (Fin (k + 1)) := trivFinStructure L k
      rw [Theory.model_singleton_iff]
      exact evalTrivFormulaCode_encodeSentence k σ
    cases hb : evalTrivFormulaCode k (encodeSentence σ) []
    · have hnm : ¬ (@Theory.Model L (Fin (k + 1)) (trivFinStructure L k) ({σ} : L.Theory)) :=
        fun hm ↦ Bool.false_ne_true (hb ▸ hiff.mpr hm)
      simp [hnm]
    · have hm : @Theory.Model L (Fin (k + 1)) (trivFinStructure L k) ({σ} : L.Theory) :=
        hiff.mp hb
      simp [hm]

/-- **Theorem (`thm:noep`, exact computability)**: for any computable language `L` and every `n`,
`weightFinModels L n` is an exact computable weighing on sentences. -/
theorem weightFinModels_exactComputable {L : Language.{0, 0}} [ComputableLanguage L] (n : ℕ) :
    IsExactComputableWeighing (weightFinModels L n) :=
  ⟨countRefutedFinModels n, computable_countRefutedFinModels n,
    countRefutedFinModels_eq_weightFinModels n⟩

/-- `weightFinModels L n` is a computable real-valued weighing on sentences. -/
theorem weightFinModels_computable {L : Language.{0, 0}} [ComputableLanguage L] (n : ℕ) :
    IsComputableRealWeighing (weightFinModels L n) :=
  (weightFinModels_exactComputable n).isComputableRealWeighing

private def countRefutedFinModelsList (n : ℕ) (cs : List ℕ) : ℚ :=
  match n with
  | 0 => 0
  | k + 1 =>
      countRefutedFinModelsList k cs +
        cond (cs.all (fun c ↦ evalTrivFormulaCode k c [])) 0 1

private lemma computable_countRefutedFinModelsList (n : ℕ) :
    Computable (countRefutedFinModelsList n) := by
  induction n with
  | zero => exact Computable.const (0 : ℚ)
  | succ k ih =>
    have hall : Computable fun cs : List ℕ ↦ cs.all (fun c ↦ evalTrivFormulaCode k c []) :=
      (primrec_list_all_id.to_comp.comp
        (Computable.list_map Computable.id
          ((computable_evalTrivFormulaCode_empty k).comp Computable.snd).to₂)).of_eq fun cs ↦ by
        simp [List.all_map]
    exact Computability.computable_rat_add.comp ih
      (Computable.cond hall (Computable.const (0 : ℚ)) (Computable.const (1 : ℚ)))

/-- **Theorem (`thm:noep`, finite-theory computability)**: for any computable language `L` and
every `n`, `weightFinModels L n` is computable directly from any finite list of axiom codes. -/
theorem weightFinModels_computable_finiteTheories {L : Language.{0, 0}} [ComputableLanguage L]
    (n : ℕ) :
    ∃ f : List ℕ → ℚ, Computable f ∧
      ∀ l : List L.Sentence,
        (f (l.map encodeSentence) : ℝ) = weightFinModels L n {σ | σ ∈ l} := by
  classical
  refine ⟨countRefutedFinModelsList n, computable_countRefutedFinModelsList n, fun l ↦ ?_⟩
  induction n with
  | zero => simp [countRefutedFinModelsList, weightFinModels_def]
  | succ k ih =>
    rw [countRefutedFinModelsList, Rat.cast_add, ih, weightFinModels_def, weightFinModels_def]
    rw [card_filter_fin_succ k
      (fun m ↦ ¬ (@Theory.Model L (Fin (m + 1)) (trivFinStructure L m) {σ | σ ∈ l}))]
    push_cast
    congr 1
    have hiff : ((l.map encodeSentence).all (fun c ↦ evalTrivFormulaCode k c []) = true) ↔
        @Theory.Model L (Fin (k + 1)) (trivFinStructure L k) {σ | σ ∈ l} := by
      let _ : L.Structure (Fin (k + 1)) := trivFinStructure L k
      rw [Theory.model_iff, List.all_eq_true]
      constructor
      · intro h σ hσ
        exact (evalTrivFormulaCode_encodeSentence k σ).mp
          (h (encodeSentence σ) (List.mem_map_of_mem hσ))
      · intro h c hc
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hc
        exact (evalTrivFormulaCode_encodeSentence k σ).mpr (h σ hσ)
    cases hb : (l.map encodeSentence).all (fun c ↦ evalTrivFormulaCode k c [])
    · have hnm : ¬ (@Theory.Model L (Fin (k + 1)) (trivFinStructure L k) {σ | σ ∈ l}) :=
        fun hm ↦ Bool.false_ne_true (hb ▸ hiff.mpr hm)
      simp [hnm]
    · have hm : @Theory.Model L (Fin (k + 1)) (trivFinStructure L k) {σ | σ ∈ l} :=
        hiff.mp hb
      simp [hm]

/-- **Theorem (`thm:noep`, finite-language corollary)**: over any finite language `L`, for every
`n : ℕ`, there exists an `(n + 1)`-valued weighing of finite theories satisfying `HP` that is
computable (relative to `ComputableLanguage.ofFinite L`). -/
theorem exists_computable_hp_weighing_finiteLanguage (L : Language.{0, 0})
    [Finite (Σ m, L.Functions m)] [Finite (Σ m, L.Relations m)] (n : ℕ) :
    let _ : ComputableLanguage L := ComputableLanguage.ofFinite L
    ∃ W : L.Theory → ℝ,
      SatisfiesHP W ∧
      IsExactComputableWeighing W ∧
      (Set.range (fun T : {T : L.Theory // T.Finite} ↦ W T.1)).ncard = n + 1 := by
  let _ : ComputableLanguage L := ComputableLanguage.ofFinite L
  exact ⟨weightFinModels L n, weightFinModels_satisfiesHP L n,
    weightFinModels_exactComputable n, weightFinModels_range_ncard L n⟩

end FiniteModelsWeighing

/-! ### 5. Inductive `HP + EP` Weighting for Enumerated Theories (`rem`) -/

section InductiveWeighting

private noncomputable def chooseBetween (S L U : Finset ℝ) : ℝ :=
  if hL : L.Nonempty then
    if hU : U.Nonempty then
      if hmid : (S.filter fun x ↦ L.max' hL < x ∧ x < U.min' hU).Nonempty then
        (L.max' hL + (S.filter fun x ↦ L.max' hL < x ∧ x < U.min' hU).min' hmid) / 2
      else
        (L.max' hL + U.min' hU) / 2
    else if hS : S.Nonempty then max (L.max' hL) (S.max' hS) + 1 else L.max' hL + 1
  else if hU : U.Nonempty then
    if hS : S.Nonempty then min (U.min' hU) (S.min' hS) - 1 else U.min' hU - 1
  else if hS : S.Nonempty then S.max' hS + 1 else 0

private lemma lt_chooseBetween {S L U : Finset ℝ}
    (hLU : ∀ x ∈ L, ∀ y ∈ U, x < y) {x : ℝ} (hx : x ∈ L) :
    x < chooseBetween S L U := by
  have hL : L.Nonempty := ⟨x, hx⟩
  have hxle : x ≤ L.max' hL := Finset.le_max' L x hx
  rw [chooseBetween]
  simp only [hL, ↓reduceDIte]
  by_cases hU : U.Nonempty
  · simp only [hU, ↓reduceDIte]
    by_cases hmid : (S.filter fun z ↦ L.max' hL < z ∧ z < U.min' hU).Nonempty
    · simp only [hmid, ↓reduceDIte]
      have hlt : L.max' hL < (S.filter fun z ↦ L.max' hL < z ∧ z < U.min' hU).min' hmid :=
        ((Finset.mem_filter.mp (Finset.min'_mem _ hmid)).2).1
      linarith
    · simp only [hmid, ↓reduceDIte]
      have hlt : L.max' hL < U.min' hU :=
        hLU _ (Finset.max'_mem L hL) _ (Finset.min'_mem U hU)
      linarith
  · simp only [hU, ↓reduceDIte]
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte]
      have : L.max' hL ≤ max (L.max' hL) (S.max' hS) := le_max_left _ _
      linarith
    · simp only [hS, ↓reduceDIte]
      linarith

private lemma chooseBetween_lt {S L U : Finset ℝ}
    (hLU : ∀ x ∈ L, ∀ y ∈ U, x < y) {y : ℝ} (hy : y ∈ U) :
    chooseBetween S L U < y := by
  have hU : U.Nonempty := ⟨y, hy⟩
  have hyle : U.min' hU ≤ y := Finset.min'_le U y hy
  rw [chooseBetween]
  by_cases hL : L.Nonempty
  · simp only [hL, hU, ↓reduceDIte]
    by_cases hmid : (S.filter fun z ↦ L.max' hL < z ∧ z < U.min' hU).Nonempty
    · simp only [hmid, ↓reduceDIte]
      have h1 : L.max' hL < (S.filter fun z ↦ L.max' hL < z ∧ z < U.min' hU).min' hmid :=
        ((Finset.mem_filter.mp (Finset.min'_mem _ hmid)).2).1
      have h2 : (S.filter fun z ↦ L.max' hL < z ∧ z < U.min' hU).min' hmid < U.min' hU :=
        ((Finset.mem_filter.mp (Finset.min'_mem _ hmid)).2).2
      linarith
    · simp only [hmid, ↓reduceDIte]
      have hlt : L.max' hL < U.min' hU :=
        hLU _ (Finset.max'_mem L hL) _ (Finset.min'_mem U hU)
      linarith
  · simp only [hL, hU, ↓reduceDIte]
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte]
      have : min (U.min' hU) (S.min' hS) ≤ U.min' hU := min_le_left _ _
      linarith
    · simp only [hS, ↓reduceDIte]
      linarith

private lemma chooseBetween_notMem {S L U : Finset ℝ}
    (hLU : ∀ x ∈ L, ∀ y ∈ U, x < y) :
    chooseBetween S L U ∉ S := by
  intro hmem
  have hS : S.Nonempty := ⟨_, hmem⟩
  rw [chooseBetween] at hmem
  by_cases hL : L.Nonempty
  · simp only [hL, ↓reduceDIte] at hmem
    by_cases hU : U.Nonempty
    · simp only [hU, ↓reduceDIte] at hmem
      set mid := S.filter fun z ↦ L.max' hL < z ∧ z < U.min' hU
      by_cases hmid : mid.Nonempty
      · simp only [hmid, ↓reduceDIte] at hmem
        have h1 : L.max' hL < mid.min' hmid :=
          ((Finset.mem_filter.mp (Finset.min'_mem mid hmid)).2).1
        have h2 : mid.min' hmid < U.min' hU :=
          ((Finset.mem_filter.mp (Finset.min'_mem mid hmid)).2).2
        have hmidmem : (L.max' hL + mid.min' hmid) / 2 ∈ mid :=
          Finset.mem_filter.mpr ⟨hmem, by linarith, by linarith⟩
        have hle := Finset.min'_le mid _ hmidmem
        linarith
      · simp only [hmid, ↓reduceDIte] at hmem
        have hlt : L.max' hL < U.min' hU :=
          hLU _ (Finset.max'_mem L hL) _ (Finset.min'_mem U hU)
        exact hmid ⟨_, Finset.mem_filter.mpr ⟨hmem, by linarith, by linarith⟩⟩
    · simp only [hU, hS, ↓reduceDIte] at hmem
      have hle := Finset.le_max' S _ hmem
      have : S.max' hS ≤ max (L.max' hL) (S.max' hS) := le_max_right _ _
      linarith
  · simp only [hL, ↓reduceDIte] at hmem
    by_cases hU : U.Nonempty
    · simp only [hU, hS, ↓reduceDIte] at hmem
      have hle := Finset.min'_le S _ hmem
      have : min (U.min' hU) (S.min' hS) ≤ S.min' hS := min_le_right _ _
      linarith
    · simp only [hU, hS, ↓reduceDIte] at hmem
      have hle := Finset.le_max' S _ hmem
      linarith

/-- Inductive construction of a real-valued weighing `U(T_n)` on an enumerated sequence of theories
`T : ℕ → L.Theory` starting from an arbitrary real number `u₀` (`rem`, §3.1.1). -/
noncomputable def inductiveWeight {L : Language.{u, v}} (T : ℕ → L.Theory) (u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | n + 1 => by
      classical
      exact if h : ∃ m : Fin (n + 1), TheoryEquiv (T (n + 1)) (T m.1) then
        inductiveWeight T u₀ (Classical.choose h).1
      else
        let S : Finset ℝ := Finset.univ.image fun k : Fin (n + 1) ↦ inductiveWeight T u₀ k.1
        let Lset : Finset ℝ :=
          (Finset.univ.filter fun i : Fin (n + 1) ↦ TheoryEntails (T (n + 1)) (T i.1)).image
            fun i : Fin (n + 1) ↦ inductiveWeight T u₀ i.1
        let Uset : Finset ℝ :=
          (Finset.univ.filter fun j : Fin (n + 1) ↦ TheoryEntails (T j.1) (T (n + 1))).image
            fun j : Fin (n + 1) ↦ inductiveWeight T u₀ j.1
        chooseBetween S Lset Uset
termination_by n => n

@[simp]
theorem inductiveWeight_zero {L : Language.{u, v}} (T : ℕ → L.Theory) (u₀ : ℝ) :
    inductiveWeight T u₀ 0 = u₀ := by
  rw [inductiveWeight]

private theorem inductiveWeight_hp_ep_upto {L : Language.{u, v}} (T : ℕ → L.Theory) (u₀ : ℝ) :
    ∀ N : ℕ,
      (∀ m ≤ N, ∀ n ≤ N, TheoryEntails (T m) (T n) →
        inductiveWeight T u₀ n ≤ inductiveWeight T u₀ m) ∧
      (∀ m ≤ N, ∀ n ≤ N, inductiveWeight T u₀ m = inductiveWeight T u₀ n →
        TheoryEquiv (T m) (T n)) := by
  intro N
  induction N with
  | zero =>
    refine ⟨fun m hm n hn _ ↦ ?_, fun m hm n hn _ ↦ ?_⟩
    · obtain rfl := Nat.le_zero.mp hm; obtain rfl := Nat.le_zero.mp hn; exact le_rfl
    · obtain rfl := Nat.le_zero.mp hm; obtain rfl := Nat.le_zero.mp hn; exact theoryEquiv_refl _
  | succ N ih =>
    obtain ⟨ihHP, ihEP⟩ := ih
    classical
    by_cases heq : ∃ m : Fin (N + 1), TheoryEquiv (T (N + 1)) (T m.1)
    · set m₀ : Fin (N + 1) := Classical.choose heq
      have hm₀ : TheoryEquiv (T (N + 1)) (T m₀.1) := Classical.choose_spec heq
      have hval : inductiveWeight T u₀ (N + 1) = inductiveWeight T u₀ m₀.1 := by
        rw [inductiveWeight]; simp only [heq, ↓reduceDIte]; rfl
      have hm₀le : m₀.1 ≤ N := Nat.lt_succ_iff.mp m₀.2
      refine ⟨fun m hm n hn hmn ↦ ?_, fun m hm n hn hmn ↦ ?_⟩
      · rcases Nat.eq_or_lt_of_le hm with rfl | hmlt <;>
          rcases Nat.eq_or_lt_of_le hn with rfl | hnlt
        · exact le_rfl
        · rw [hval]
          exact ihHP m₀.1 hm₀le n (Nat.lt_succ_iff.mp hnlt)
            (theoryEntails_trans (theoryEquiv_iff.mp hm₀).2 hmn)
        · rw [hval]
          exact ihHP m (Nat.lt_succ_iff.mp hmlt) m₀.1 hm₀le
            (theoryEntails_trans hmn (theoryEquiv_iff.mp hm₀).1)
        · exact ihHP m (Nat.lt_succ_iff.mp hmlt) n (Nat.lt_succ_iff.mp hnlt) hmn
      · rcases Nat.eq_or_lt_of_le hm with rfl | hmlt <;>
          rcases Nat.eq_or_lt_of_le hn with rfl | hnlt
        · exact theoryEquiv_refl _
        · rw [hval] at hmn
          exact theoryEquiv_trans hm₀ (ihEP m₀.1 hm₀le n (Nat.lt_succ_iff.mp hnlt) hmn)
        · rw [hval] at hmn
          exact theoryEquiv_trans (ihEP m (Nat.lt_succ_iff.mp hmlt) m₀.1 hm₀le hmn)
            (theoryEquiv_symm hm₀)
        · exact ihEP m (Nat.lt_succ_iff.mp hmlt) n (Nat.lt_succ_iff.mp hnlt) hmn
    · set S : Finset ℝ := Finset.univ.image fun k : Fin (N + 1) ↦ inductiveWeight T u₀ k.1
      set Lset : Finset ℝ :=
        (Finset.univ.filter fun i : Fin (N + 1) ↦ TheoryEntails (T (N + 1)) (T i.1)).image
          fun i : Fin (N + 1) ↦ inductiveWeight T u₀ i.1
      set Uset : Finset ℝ :=
        (Finset.univ.filter fun j : Fin (N + 1) ↦ TheoryEntails (T j.1) (T (N + 1))).image
          fun j : Fin (N + 1) ↦ inductiveWeight T u₀ j.1
      have hval : inductiveWeight T u₀ (N + 1) = chooseBetween S Lset Uset := by
        rw [inductiveWeight]
        simp only [heq, ↓reduceDIte]
        congr 1
      have hLU : ∀ x ∈ Lset, ∀ y ∈ Uset, x < y := by
        intro x hx y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        have hNi : TheoryEntails (T (N + 1)) (T i.1) := (Finset.mem_filter.mp hi).2
        have hjN : TheoryEntails (T j.1) (T (N + 1)) := (Finset.mem_filter.mp hj).2
        have hji : TheoryEntails (T j.1) (T i.1) := theoryEntails_trans hjN hNi
        have hle : inductiveWeight T u₀ i.1 ≤ inductiveWeight T u₀ j.1 :=
          ihHP j.1 (Nat.lt_succ_iff.mp j.2) i.1 (Nat.lt_succ_iff.mp i.2) hji
        refine lt_of_le_of_ne hle fun heqw ↦ heq ⟨i, theoryEquiv_iff.mpr ⟨hNi, ?_⟩⟩
        have hij := ihEP i.1 (Nat.lt_succ_iff.mp i.2) j.1 (Nat.lt_succ_iff.mp j.2) heqw
        exact theoryEntails_trans (theoryEquiv_iff.mp hij).1 hjN
      refine ⟨fun m hm n hn hmn ↦ ?_, fun m hm n hn hmn ↦ ?_⟩
      · rcases Nat.eq_or_lt_of_le hm with rfl | hmlt <;>
          rcases Nat.eq_or_lt_of_le hn with rfl | hnlt
        · exact le_rfl
        · rw [hval]
          have hmem : inductiveWeight T u₀ n ∈ Lset :=
            Finset.mem_image.mpr ⟨⟨n, hnlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmn⟩, rfl⟩
          exact (lt_chooseBetween hLU hmem).le
        · rw [hval]
          have hmem : inductiveWeight T u₀ m ∈ Uset :=
            Finset.mem_image.mpr ⟨⟨m, hmlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmn⟩, rfl⟩
          exact (chooseBetween_lt hLU hmem).le
        · exact ihHP m (Nat.lt_succ_iff.mp hmlt) n (Nat.lt_succ_iff.mp hnlt) hmn
      · rcases Nat.eq_or_lt_of_le hm with rfl | hmlt <;>
          rcases Nat.eq_or_lt_of_le hn with rfl | hnlt
        · exact theoryEquiv_refl _
        · exfalso
          rw [hval] at hmn
          have hmem : chooseBetween S Lset Uset ∈ S :=
            hmn ▸ Finset.mem_image.mpr ⟨⟨n, hnlt⟩, Finset.mem_univ _, rfl⟩
          exact chooseBetween_notMem hLU hmem
        · exfalso
          rw [hval] at hmn
          have hmem : chooseBetween S Lset Uset ∈ S :=
            hmn.symm ▸ Finset.mem_image.mpr ⟨⟨m, hmlt⟩, Finset.mem_univ _, rfl⟩
          exact chooseBetween_notMem hLU hmem
        · exact ihEP m (Nat.lt_succ_iff.mp hmlt) n (Nat.lt_succ_iff.mp hnlt) hmn

/-- **Remark (`rem`, `HP`)**: `inductiveWeight T u₀` satisfies Chaitin's Heuristic Principle on
the enumerated family `T`. -/
theorem inductiveWeight_hp {L : Language.{u, v}} (T : ℕ → L.Theory) (u₀ : ℝ) {m n : ℕ}
    (h : TheoryEntails (T m) (T n)) :
    inductiveWeight T u₀ n ≤ inductiveWeight T u₀ m :=
  (inductiveWeight_hp_ep_upto T u₀ (max m n)).1 m (le_max_left _ _) n (le_max_right _ _) h

/-- **Remark (`rem`, `EP`)**: `inductiveWeight T u₀` satisfies the Equivalence Principle on
the enumerated family `T`. -/
theorem inductiveWeight_ep {L : Language.{u, v}} (T : ℕ → L.Theory) (u₀ : ℝ) {m n : ℕ}
    (h : inductiveWeight T u₀ m = inductiveWeight T u₀ n) :
    TheoryEquiv (T m) (T n) :=
  (inductiveWeight_hp_ep_upto T u₀ (max m n)).2 m (le_max_left _ _) n (le_max_right _ _) h

/-- Non-vacuity witness for `inductiveWeight`: on the strictly ascending chain of cardinality
theories `{Sentence.cardGe Language.empty (n + 1)}`, `inductiveWeight` starts at any chosen `u₀`
and is strictly increasing. -/
theorem inductiveWeight_cardGe_strictMono (u₀ : ℝ) :
    StrictMono (inductiveWeight (fun n ↦ ({Sentence.cardGe Language.empty (n + 1)} :
      Language.empty.Theory)) u₀) := by
  intro m n hmn
  have hent : TheoryEntails ({Sentence.cardGe Language.empty (n + 1)} : Language.empty.Theory)
      ({Sentence.cardGe Language.empty (m + 1)} : Language.empty.Theory) := by
    rw [theoryEntails_iff_models]
    intro ψ hψ
    obtain rfl := Set.mem_singleton_iff.mp hψ
    rw [Theory.models_sentence_iff]
    intro M
    have hMn : M ⊨ Sentence.cardGe Language.empty (n + 1) :=
      M.is_model.realize_of_mem _ (Set.mem_singleton _)
    rw [Sentence.realize_cardGe] at hMn ⊢
    exact le_trans (by exact_mod_cast Nat.succ_le_succ hmn.le) hMn
  have hle := inductiveWeight_hp
    (fun k ↦ ({Sentence.cardGe Language.empty (k + 1)} : Language.empty.Theory)) u₀ hent
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hequiv := inductiveWeight_ep
    (fun k ↦ ({Sentence.cardGe Language.empty (k + 1)} : Language.empty.Theory)) u₀ heq
  have hprov : ({Sentence.cardGe Language.empty (m + 1)} : Language.empty.Theory) ⊨ᵇ
      Sentence.cardGe Language.empty (n + 1) :=
    (theoryEntails_iff_models.mp (theoryEquiv_iff.mp hequiv).1) _ (Set.mem_singleton _)
  let _ : Language.empty.Structure (Fin (m + 1)) := trivFinStructure Language.empty m
  have _ : (Fin (m + 1)) ⊨ ({Sentence.cardGe Language.empty (m + 1)} : Language.empty.Theory) := by
    rw [Theory.model_singleton_iff, Sentence.realize_cardGe, Cardinal.mk_fintype, Fintype.card_fin]
  have hMn : (Fin (m + 1)) ⊨ Sentence.cardGe Language.empty (n + 1) :=
    hprov.realize_sentence (Fin (m + 1))
  rw [Sentence.realize_cardGe, Cardinal.mk_fintype, Fintype.card_fin] at hMn
  have hnat : n + 1 ≤ m + 1 := Nat.cast_le.mp hMn
  omega

end InductiveWeighting

end Papers.arxiv_2310_14807

end
