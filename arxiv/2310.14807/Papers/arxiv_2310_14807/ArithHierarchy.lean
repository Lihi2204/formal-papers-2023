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
public import PaperLib.ModelTheory.SequentialTheory.TheoryR
import PaperLib.ModelTheory.SequentialTheory.TarskiRosser
import PaperLib.ModelTheory.Decidability.EffectiveProof
import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation

/-!
# Part I: Bounds on `HP`-Satisfying Weightings and the Arithmetical Hierarchy

Formalization of the Part I results (`minmax`, `corollary1`, `thm:arith`, the `ℤ`-indexed
Rosser chain, `corollary2`, and the arithmetical version of `rem0`) from Saeed Salehi,
*On Chaitin's Heuristic Principle and Halting Probability* (`arXiv:2310.14807v8`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results
- `Papers.arxiv_2310_14807.satisfiesHP_min_max`,
  `Papers.arxiv_2310_14807.isLeast_range_of_satisfiesHP`,
  `Papers.arxiv_2310_14807.isGreatest_range_of_satisfiesHP`,
  `Papers.arxiv_2310_14807.satisfiesHP_sentence_bounds`,
  `Papers.arxiv_2310_14807.satisfiesHP_empty_eq_top`,
  `Papers.arxiv_2310_14807.propSatisfiesHP_min_max`,
  `Papers.arxiv_2310_14807.isLeast_range_of_propSatisfiesHP`,
  `Papers.arxiv_2310_14807.isGreatest_range_of_propSatisfiesHP`:
  minimum and maximum bounds for any `HP`-satisfying weighing (`minmax`), with a non-vacuity
  witness via `weightBot`.
- `Papers.arxiv_2310_14807.finite_range_of_satisfiesHP_intValued`,
  `Papers.arxiv_2310_14807.finite_range_of_satisfiesHP_int`,
  `Papers.arxiv_2310_14807.finite_range_sentence_of_satisfiesHP_intValued`,
  `Papers.arxiv_2310_14807.finite_range_of_propSatisfiesHP_intValued`:
  finiteness of the range of any integer-valued `HP`-satisfying weighing (`corollary1`).
- `Papers.arxiv_2310_14807.exists_undecided_of_finite_extends_robinsonQ`,
  `Papers.arxiv_2310_14807.exists_infinite_chain_robinsonQ`,
  `Papers.arxiv_2310_14807.exists_two_incomparable_between_robinsonQ`,
  `Papers.arxiv_2310_14807.exists_finite_strictly_between_robinsonQ`,
  `Papers.arxiv_2310_14807.exists_finite_strictly_between_robinsonQ_subset`,
  `Papers.arxiv_2310_14807.robinsonQ_strictly_between_witness`,
  `Papers.arxiv_2310_14807.exists_int_chain_between_robinsonQ_and_rosser`:
  infinite strictly increasing chain and pseudo-dense hierarchy of finite consistent extensions
  of Robinson's `Q` (`thm:arith` and its `ℤ`-indexed chain).
- `Papers.arxiv_2310_14807.exists_infinite_const_of_satisfiesHP_intValued_arithmetic`,
  `Papers.arxiv_2310_14807.exists_infinite_const_of_satisfiesHP_realIntValued_arithmetic`,
  `Papers.arxiv_2310_14807.not_satisfiesHP_and_EP_of_intValued_arithmetic`,
  `Papers.arxiv_2310_14807.not_satisfiesHP_and_EP_of_realIntValued_arithmetic`:
  constancy on infinitely many non-equivalent finite extensions of `Q` (`corollary2`) and failure
  of `HP + EP` for integer-valued arithmetical weightings (`rem0`).

## Source correspondence
- `minmax`, `corollary1`, `thm:arith`, `corollary2`, and `rem0` in
  `arxiv-CHP+Omega-zml.tex` (`arXiv:2310.14807v8`).
-/

public section

namespace Papers.arxiv_2310_14807

open FirstOrder FirstOrder.Language

/-! ### 1. Minimum and Maximum Bounds Under `HP` (`minmax`) -/

section MinMaxBounds

universe u v

variable {L : Language.{u, v}}

private lemma theoryEntails_top (T : L.Theory) : TheoryEntails T ({⊤} : L.Theory) := by
  rw [theoryEntails_iff]
  intro ψ hψ
  rw [Set.mem_singleton_iff.1 hψ]
  exact Theory.provable_top T

private lemma bot_theoryEntails (T : L.Theory) : TheoryEntails ({⊥} : L.Theory) T := by
  rw [theoryEntails_iff]
  exact fun ψ _ ↦ Theory.provable_singleton_bot L ψ

/-- Every weighing `W` satisfying `HP` achieves its minimum at `{⊤}` and its maximum at `{⊥}`
(`minmax`). -/
theorem satisfiesHP_min_max {W : L.Theory → ℝ} (hW : SatisfiesHP W) (T : L.Theory) :
    W ({⊤} : L.Theory) ≤ W T ∧ W T ≤ W ({⊥} : L.Theory) :=
  ⟨satisfiesHP_iff_le.1 hW T ({⊤} : L.Theory) (theoryEntails_top T),
   satisfiesHP_iff_le.1 hW ({⊥} : L.Theory) T (bot_theoryEntails T)⟩

/-- `W {⊤}` is the least element in the range of any `HP`-satisfying weighing `W` (`minmax`). -/
theorem isLeast_range_of_satisfiesHP {W : L.Theory → ℝ} (hW : SatisfiesHP W) :
    IsLeast (Set.range W) (W ({⊤} : L.Theory)) :=
  ⟨⟨{⊤}, rfl⟩, fun _ ⟨T, hT⟩ ↦ hT ▸ (satisfiesHP_min_max hW T).1⟩

/-- `W {⊥}` is the greatest element in the range of any `HP`-satisfying weighing `W` (`minmax`). -/
theorem isGreatest_range_of_satisfiesHP {W : L.Theory → ℝ} (hW : SatisfiesHP W) :
    IsGreatest (Set.range W) (W ({⊥} : L.Theory)) :=
  ⟨⟨{⊥}, rfl⟩, fun _ ⟨T, hT⟩ ↦ hT ▸ (satisfiesHP_min_max hW T).2⟩

/-- Sentence-level bounds under `HP`: `W {⊤} ≤ W {ψ} ≤ W {⊥}` (`minmax`). -/
theorem satisfiesHP_sentence_bounds {W : L.Theory → ℝ} (hW : SatisfiesHP W) (ψ : L.Sentence) :
    W ({⊤} : L.Theory) ≤ W ({ψ} : L.Theory) ∧ W ({ψ} : L.Theory) ≤ W ({⊥} : L.Theory) :=
  satisfiesHP_min_max hW {ψ}

/-- Under `HP`, the empty theory has the same weight as `{⊤}` (`minmax`). -/
theorem satisfiesHP_empty_eq_top {W : L.Theory → ℝ} (hW : SatisfiesHP W) :
    W (∅ : L.Theory) = W ({⊤} : L.Theory) :=
  le_antisymm
    (satisfiesHP_iff_le.1 hW ({⊤} : L.Theory) ∅ (theoryEntails_empty _))
    (satisfiesHP_iff_le.1 hW ∅ ({⊤} : L.Theory) (theoryEntails_top ∅))

private lemma propEntails_top {Φ : Type*} (T : PropTheory Φ) :
    PropEntails T ({PropositionalLogic.PropFormula.top} : PropTheory Φ) := by
  rw [propEntails_iff]
  intro v _
  rw [propModels_iff]
  intro τ hτ
  rw [Set.mem_singleton_iff.1 hτ]
  exact PropositionalLogic.eval_top v

private lemma bot_propEntails {Φ : Type*} (T : PropTheory Φ) :
    PropEntails ({PropositionalLogic.PropFormula.bot} : PropTheory Φ) T := by
  rw [propEntails_iff]
  intro v hv
  rw [propModels_iff] at hv
  have hbot : PropositionalLogic.eval v PropositionalLogic.PropFormula.bot = true :=
    hv _ (Set.mem_singleton _)
  rw [PropositionalLogic.eval_bot] at hbot
  exact Bool.noConfusion hbot

/-- Propositional analogue of `minmax`: every `PropSatisfiesHP` weighing is bounded between
`W {.top}` and `W {.bot}`. -/
theorem propSatisfiesHP_min_max {Φ : Type*} {W : PropTheory Φ → ℝ}
    (hW : PropSatisfiesHP W) (T : PropTheory Φ) :
    W ({PropositionalLogic.PropFormula.top} : PropTheory Φ) ≤ W T ∧
      W T ≤ W ({PropositionalLogic.PropFormula.bot} : PropTheory Φ) :=
  ⟨propSatisfiesHP_iff_le.1 hW T _ (propEntails_top T),
   propSatisfiesHP_iff_le.1 hW _ T (bot_propEntails T)⟩

/-- `W {.top}` is the least element in the range of a propositional `HP` weighing (`minmax`). -/
theorem isLeast_range_of_propSatisfiesHP {Φ : Type*} {W : PropTheory Φ → ℝ}
    (hW : PropSatisfiesHP W) :
    IsLeast (Set.range W) (W ({PropositionalLogic.PropFormula.top} : PropTheory Φ)) :=
  ⟨⟨{PropositionalLogic.PropFormula.top}, rfl⟩,
   fun _ ⟨T, hT⟩ ↦ hT ▸ (propSatisfiesHP_min_max hW T).1⟩

/-- `W {.bot}` is the greatest element in the range of a propositional `HP` weighing
(`minmax`). -/
theorem isGreatest_range_of_propSatisfiesHP {Φ : Type*} {W : PropTheory Φ → ℝ}
    (hW : PropSatisfiesHP W) :
    IsGreatest (Set.range W) (W ({PropositionalLogic.PropFormula.bot} : PropTheory Φ)) :=
  ⟨⟨{PropositionalLogic.PropFormula.bot}, rfl⟩,
   fun _ ⟨T, hT⟩ ↦ hT ▸ (propSatisfiesHP_min_max hW T).2⟩

private lemma satisfiesHP_weightBot : SatisfiesHP (weightBot (L := L)) := by
  rw [satisfiesHP_iff_le]
  intro T U hTU
  by_cases hU : IsInconsistent U
  · have hT : IsInconsistent T := by
      rw [isInconsistent_iff]
      exact theoryEntails_singleton_iff.1 (theoryEntails_trans hTU (isInconsistent_def _ ▸ hU))
    rw [weightBot_eq_one_iff.2 hU, weightBot_eq_one_iff.2 hT]
  · rw [weightBot_eq_zero_iff.2 hU]
    by_cases hT : IsInconsistent T
    · rw [weightBot_eq_one_iff.2 hT]; norm_num
    · rw [weightBot_eq_zero_iff.2 hT]

/-- Non-vacuity witness for `minmax`: `weightBot` satisfies `HP` and attains its minimum `0` at
`{⊤}` and its maximum `1` at `{⊥}` over any first-order language `L`. -/
theorem weightBot_min_max_witness (L : Language.{u, v}) :
    SatisfiesHP (weightBot (L := L)) ∧
      weightBot ({⊤} : L.Theory) = 0 ∧
      weightBot ({⊥} : L.Theory) = 1 ∧
      IsLeast (Set.range (weightBot (L := L))) 0 ∧
      IsGreatest (Set.range (weightBot (L := L))) 1 := by
  have hHP : SatisfiesHP (weightBot (L := L)) := satisfiesHP_weightBot
  have htop : weightBot ({⊤} : L.Theory) = 0 :=
    weightBot_eq_zero_iff.2 (not_isInconsistent_of_isTautological (isTautological_iff.2
      (theoryEntails_refl _)))
  have hbot : weightBot ({⊥} : L.Theory) = 1 :=
    weightBot_eq_one_iff.2 (isInconsistent_def _ ▸ theoryEntails_refl _)
  refine ⟨hHP, htop, hbot, ?_, ?_⟩
  · rw [← htop]
    exact isLeast_range_of_satisfiesHP hHP
  · rw [← hbot]
    exact isGreatest_range_of_satisfiesHP hHP

end MinMaxBounds

/-! ### 2. Integer-Valued `HP` Weightings Are Finitely Many Valued (`corollary1`) -/

section IntegerValuedFiniteRange

universe u v

variable {L : Language.{u, v}}

/-- Any real-valued weighing taking only integer values and satisfying `HP` has a finite range
(`corollary1`). -/
theorem finite_range_of_satisfiesHP_intValued {W : L.Theory → ℝ} (hW : SatisfiesHP W)
    (hint : ∀ T : L.Theory, ∃ z : ℤ, W T = (z : ℝ)) :
    (Set.range W).Finite := by
  obtain ⟨z_top, htop⟩ := hint ({⊤} : L.Theory)
  obtain ⟨z_bot, hbot⟩ := hint ({⊥} : L.Theory)
  refine ((Set.finite_Icc z_top z_bot).image (Int.cast : ℤ → ℝ)).subset ?_
  rintro _ ⟨T, rfl⟩
  obtain ⟨z, hz⟩ := hint T
  obtain ⟨h1, h2⟩ := satisfiesHP_min_max hW T
  rw [htop] at h1
  rw [hbot] at h2
  rw [hz] at h1 h2
  have h1' : z_top ≤ z := by exact_mod_cast h1
  have h2' : z ≤ z_bot := by exact_mod_cast h2
  exact ⟨z, ⟨h1', h2'⟩, hz.symm⟩

/-- Convenience `ℤ`-valued version of `corollary1`: any `W : L.Theory → ℤ` satisfying `HP` has
a finite range. -/
theorem finite_range_of_satisfiesHP_int {W : L.Theory → ℤ}
    (hW : SatisfiesHP (fun T ↦ (W T : ℝ))) :
    (Set.range W).Finite := by
  refine (Set.finite_Icc (W ({⊤} : L.Theory)) (W ({⊥} : L.Theory))).subset ?_
  rintro _ ⟨T, rfl⟩
  obtain ⟨h1, h2⟩ := satisfiesHP_min_max hW T
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Sentence-level version of `corollary1`: any `HP`-satisfying weighing taking integer values on
singleton theories `{ψ}` takes only finitely many values on sentences. -/
theorem finite_range_sentence_of_satisfiesHP_intValued {W : L.Theory → ℝ} (hW : SatisfiesHP W)
    (hint : ∀ ψ : L.Sentence, ∃ z : ℤ, W ({ψ} : L.Theory) = (z : ℝ)) :
    (Set.range (fun ψ : L.Sentence ↦ W ({ψ} : L.Theory))).Finite := by
  obtain ⟨z_top, htop⟩ := hint (⊤ : L.Sentence)
  obtain ⟨z_bot, hbot⟩ := hint (⊥ : L.Sentence)
  refine ((Set.finite_Icc z_top z_bot).image (Int.cast : ℤ → ℝ)).subset ?_
  rintro _ ⟨ψ, rfl⟩
  obtain ⟨z, hz⟩ := hint ψ
  obtain ⟨h1, h2⟩ := satisfiesHP_sentence_bounds hW ψ
  rw [htop] at h1
  rw [hbot] at h2
  rw [hz] at h1 h2
  exact ⟨z, ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, hz.symm⟩

/-- Propositional version of `corollary1`. -/
theorem finite_range_of_propSatisfiesHP_intValued {Φ : Type*} {W : PropTheory Φ → ℝ}
    (hW : PropSatisfiesHP W) (hint : ∀ T : PropTheory Φ, ∃ z : ℤ, W T = (z : ℝ)) :
    (Set.range W).Finite := by
  obtain ⟨z_top, htop⟩ := hint ({PropositionalLogic.PropFormula.top} : PropTheory Φ)
  obtain ⟨z_bot, hbot⟩ := hint ({PropositionalLogic.PropFormula.bot} : PropTheory Φ)
  refine ((Set.finite_Icc z_top z_bot).image (Int.cast : ℤ → ℝ)).subset ?_
  rintro _ ⟨T, rfl⟩
  obtain ⟨z, hz⟩ := hint T
  obtain ⟨h1, h2⟩ := propSatisfiesHP_min_max hW T
  rw [htop] at h1
  rw [hbot] at h2
  rw [hz] at h1 h2
  exact ⟨z, ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, hz.symm⟩

end IntegerValuedFiniteRange

/-! ### 3. Infinite and Pseudo-Dense Arithmetical Hierarchy (`thm:arith`) -/

section ArithmeticalHierarchy

private lemma not_isInconsistent_robinsonQ :
    ¬ IsInconsistent FirstOrder.Arithmetic.robinsonQ := by
  rw [isInconsistent_iff, ← Theory.isSatisfiable_iff_not_provable_bot]
  exact ⟨Theory.ModelType.of FirstOrder.Arithmetic.robinsonQ ℕ⟩

private lemma not_isInconsistent_of_model {T : Language.arithmetic.Theory}
    {M : Type} [Nonempty M] [Language.arithmetic.Structure M] (hMT : M ⊨ T) :
    ¬ IsInconsistent T := by
  have _ : M ⊨ T := hMT
  rw [isInconsistent_iff, ← Theory.isSatisfiable_iff_not_provable_bot]
  exact ⟨Theory.ModelType.of T M⟩

private lemma model_of_entails {T U : Language.arithmetic.Theory} (hTU : TheoryEntails T U)
    {M : Type} [Nonempty M] [Language.arithmetic.Structure M] (hMT : M ⊨ T) : M ⊨ U := by
  have _ : M ⊨ T := hMT
  rw [Theory.model_iff]
  intro ψ hψ
  exact (theoryEntails_iff.1 hTU ψ hψ).models.realize_sentence M

private lemma not_isInconsistent_insert_of_not_provable_neg {T : Language.arithmetic.Theory}
    {ρ : Language.arithmetic.Sentence} (hneg : ¬ T.Provable (∼ρ)) :
    ¬ IsInconsistent (insert ρ T) := by
  rw [isInconsistent_iff]
  intro hbot
  exact hneg ((Theory.provable_imp_iff_provable_insert T ρ ⊥).2 hbot)

/-- Every finite consistent extension of Robinson's `Q` admits an undecided sentence `ρ`
(`thm:arith`, Gödel–Rosser incompleteness). -/
theorem exists_undecided_of_finite_extends_robinsonQ
    {T : Language.arithmetic.Theory} (hfin : T.Finite)
    (hcons : ¬ IsInconsistent T)
    (hQ : TheoryEntails T FirstOrder.Arithmetic.robinsonQ) :
    ∃ ρ : Language.arithmetic.Sentence, ¬ T.Provable ρ ∧ ¬ T.Provable (∼ρ) := by
  have hsat : T.IsSatisfiable :=
    (Theory.isSatisfiable_iff_not_provable_bot T).2 fun hbot ↦ hcons (isInconsistent_iff.2 hbot)
  have hre : T.IsRE := Theory.IsRE.of_finite hfin
  have hI : T.Interprets FirstOrder.Arithmetic.theoryR :=
    ⟨SyntacticInterpretation.id Language.arithmetic,
      FirstOrder.Arithmetic.robinsonQ_interpretsVia_theoryR.of_entails
        (theoryEntails_iff_models.1 hQ)⟩
  obtain ⟨ρ, h1, h2⟩ := Theory.exists_undecided_of_isRE_of_interprets_theoryR hsat hre hI
  exact ⟨ρ, fun hp ↦ h1 ((Theory.provable_iff_models T ρ).1 hp),
    fun hn ↦ h2 ((Theory.provable_iff_models T (∼ρ)).1 hn)⟩

private abbrev ChainStep :=
  {S : Language.arithmetic.Theory // S.Finite ∧ ¬ IsInconsistent S ∧
    FirstOrder.Arithmetic.robinsonQ ⊆ S}

private noncomputable def chainStepNext (S : ChainStep) : ChainStep :=
  let ρ := Classical.choose (exists_undecided_of_finite_extends_robinsonQ
    S.2.1 S.2.2.1 (theoryEntails_of_subset S.2.2.2))
  ⟨insert ρ S.1, S.2.1.insert ρ,
    not_isInconsistent_insert_of_not_provable_neg
      (Classical.choose_spec (exists_undecided_of_finite_extends_robinsonQ
        S.2.1 S.2.2.1 (theoryEntails_of_subset S.2.2.2))).2,
    S.2.2.2.trans (Set.subset_insert ρ S.1)⟩

private lemma chainStepNext_props (S : ChainStep) :
    S.1 ⊆ (chainStepNext S).1 ∧
      TheoryEntails (chainStepNext S).1 S.1 ∧
      ¬ TheoryEntails S.1 (chainStepNext S).1 := by
  let h := Classical.choose_spec (exists_undecided_of_finite_extends_robinsonQ
    S.2.1 S.2.2.1 (theoryEntails_of_subset S.2.2.2))
  refine ⟨Set.subset_insert _ _, theoryEntails_of_subset (Set.subset_insert _ _), fun hent ↦ ?_⟩
  exact h.1 (theoryEntails_iff.1 hent _ (Set.mem_insert _ _))

private noncomputable def arithChain : ℕ → ChainStep
  | 0 => ⟨FirstOrder.Arithmetic.robinsonQ, FirstOrder.Arithmetic.robinsonQ_finite,
      not_isInconsistent_robinsonQ, Set.Subset.rfl⟩
  | n + 1 => chainStepNext (arithChain n)

/-- **Theorem `thm:arith` (Part 1)**: there exists an infinite strictly increasing chain of finite,
consistent arithmetical theories containing Robinson's `Q`. -/
theorem exists_infinite_chain_robinsonQ :
    ∃ T : ℕ → Language.arithmetic.Theory,
      (∀ n : ℕ, (T n).Finite ∧ ¬ IsInconsistent (T n) ∧
        FirstOrder.Arithmetic.robinsonQ ⊆ T n ∧
        TheoryEntails (T n) FirstOrder.Arithmetic.robinsonQ) ∧
      (∀ m n : ℕ, m < n →
        T m ⊆ T n ∧ TheoryEntails (T n) (T m) ∧ ¬ TheoryEntails (T m) (T n)) := by
  refine ⟨fun n ↦ (arithChain n).1, fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · exact ⟨(arithChain n).2.1, (arithChain n).2.2.1, (arithChain n).2.2.2,
      theoryEntails_of_subset (arithChain n).2.2.2⟩
  · have hmono : ∀ a b : ℕ, a ≤ b → (arithChain a).1 ⊆ (arithChain b).1 := by
      intro a b hab
      induction hab with
      | refl => exact Set.Subset.rfl
      | @step k _ ih => exact ih.trans (chainStepNext_props (arithChain k)).1
    have hstep := chainStepNext_props (arithChain m)
    have hsub : (arithChain m).1 ⊆ (arithChain n).1 := hmono m n (le_of_lt hmn)
    have hsucc : (arithChain (m + 1)).1 ⊆ (arithChain n).1 := hmono (m + 1) n hmn
    refine ⟨hsub, theoryEntails_of_subset hsub, fun hent ↦ ?_⟩
    exact hstep.2.2 (theoryEntails_trans hent (theoryEntails_of_subset hsucc))

section ConjHelpers

universe u v

private def conjList {L : Language.{u, v}} : List L.Sentence → L.Sentence
  | [] => ⊤
  | φ :: l => φ ⊓ conjList l

private lemma realize_conjList_iff {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (l : List L.Sentence) : M ⊨ conjList l ↔ ∀ φ ∈ l, M ⊨ φ := by
  induction l with
  | nil =>
    simp only [conjList, Sentence.Realize, Formula.Realize, BoundedFormula.realize_top,
      List.mem_nil_iff, false_implies, implies_true]
  | cons φ l ih =>
    simp only [conjList, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
      List.mem_cons, forall_eq_or_imp]
    exact and_congr Iff.rfl ih

private noncomputable def conjTheory {L : Language.{u, v}} (T : L.Theory) (hfin : T.Finite) :
    L.Sentence :=
  conjList hfin.toFinset.toList

private lemma realize_conjTheory_iff {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (T : L.Theory) (hfin : T.Finite) : M ⊨ conjTheory T hfin ↔ M ⊨ T := by
  rw [conjTheory, realize_conjList_iff, Theory.model_iff]
  constructor
  · intro h φ hφ
    exact h φ (Finset.mem_toList.2 (hfin.mem_toFinset.2 hφ))
  · intro h φ hφ
    exact h φ (hfin.mem_toFinset.1 (Finset.mem_toList.1 hφ))

end ConjHelpers

private lemma between_half_props {S T : Language.arithmetic.Theory}
    (hSfin : S.Finite) (hTfin : T.Finite)
    (hSQ : TheoryEntails S FirstOrder.Arithmetic.robinsonQ) (hTS : TheoryEntails T S)
    (χ : Language.arithmetic.Sentence)
    {M_in M_out : Type} [Nonempty M_in] [Nonempty M_out]
    [Language.arithmetic.Structure M_in] [Language.arithmetic.Structure M_out]
    (hMin_S : M_in ⊨ S) (hMin_nT : ¬ (M_in ⊨ conjTheory T hTfin)) (hMin_χ : M_in ⊨ χ)
    (hMout_S : M_out ⊨ S) (hMout_nχ : ¬ (M_out ⊨ χ))
    (hMout_nT : ¬ (M_out ⊨ conjTheory T hTfin)) :
    let U : Language.arithmetic.Theory :=
      FirstOrder.Arithmetic.robinsonQ ∪ {conjTheory T hTfin ⊔ (conjTheory S hSfin ⊓ χ)}
    (M_in ⊨ U) ∧ ¬ (M_out ⊨ U) ∧
      U.Finite ∧ FirstOrder.Arithmetic.robinsonQ ⊆ U ∧ ¬ IsInconsistent U ∧
      TheoryEntails U S ∧ ¬ TheoryEntails S U ∧
      TheoryEntails T U ∧ ¬ TheoryEntails U T := by
  let σS := conjTheory S hSfin
  let σT := conjTheory T hTfin
  let ψ := σT ⊔ (σS ⊓ χ)
  let U := FirstOrder.Arithmetic.robinsonQ ∪ {ψ}
  have hMin_σS : M_in ⊨ σS := (realize_conjTheory_iff S hSfin).2 hMin_S
  have hMin_Q : M_in ⊨ FirstOrder.Arithmetic.robinsonQ := model_of_entails hSQ hMin_S
  have hMin_U : M_in ⊨ U := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with hφQ | hφψ
    · exact (Theory.model_iff _).1 hMin_Q φ hφQ
    · rw [Set.mem_singleton_iff.1 hφψ]
      simp only [ψ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_sup,
        BoundedFormula.realize_inf]
      exact Or.inr ⟨hMin_σS, hMin_χ⟩
  have hMout_nU : ¬ (M_out ⊨ U) := by
    intro h
    have hψ := (Theory.model_iff U).1 h ψ (Set.mem_union_right _ (Set.mem_singleton _))
    simp only [ψ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_sup,
      BoundedFormula.realize_inf] at hψ
    rcases hψ with h1 | ⟨_, h2⟩
    · exact hMout_nT h1
    · exact hMout_nχ h2
  refine ⟨hMin_U, hMout_nU, FirstOrder.Arithmetic.robinsonQ_finite.union (Set.finite_singleton _),
    Set.subset_union_left, not_isInconsistent_of_model hMin_U, ?_, ?_, ?_, ?_⟩
  · rw [theoryEntails_iff_models]
    intro φ hφ
    rw [Theory.models_sentence_iff]
    intro M
    have hψ : (M : Type) ⊨ ψ :=
      (Theory.model_iff U).1 M.is_model ψ (Set.mem_union_right _ (Set.mem_singleton _))
    simp only [ψ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_sup,
      BoundedFormula.realize_inf] at hψ
    rcases hψ with hMT | ⟨hMS, _⟩
    · exact (Theory.model_iff S).1
        (model_of_entails hTS ((realize_conjTheory_iff T hTfin).1 hMT)) φ hφ
    · exact (Theory.model_iff S).1 ((realize_conjTheory_iff S hSfin).1 hMS) φ hφ
  · exact fun hSU ↦ hMout_nU (model_of_entails hSU hMout_S)
  · rw [theoryEntails_iff]
    intro φ hφ
    rcases hφ with hφQ | hφψ
    · exact theoryEntails_iff.1 (theoryEntails_trans hTS hSQ) φ hφQ
    · rw [Set.mem_singleton_iff.1 hφψ, Theory.provable_iff_models, Theory.models_sentence_iff]
      intro M
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_sup]
      exact Or.inl ((realize_conjTheory_iff T hTfin).2 M.is_model)
  · exact fun hUT ↦ hMin_nT ((realize_conjTheory_iff T hTfin).2 (model_of_entails hUT hMin_U))

/-- **Theorem `thm:arith` (Part 2, incomparable midpoints)**: between any two finite extensions
`S` and `T` of Robinson's `Q` with `T ⊢ S` and `S ⊬ T`, there exist two finite, consistent,
mutually incomparable theories `U` and `U'` containing `Q` strictly between `S` and `T`. -/
theorem exists_two_incomparable_between_robinsonQ
    {S T : Language.arithmetic.Theory} (hSfin : S.Finite) (hTfin : T.Finite)
    (hSQ : TheoryEntails S FirstOrder.Arithmetic.robinsonQ)
    (hTS : TheoryEntails T S) (hST : ¬ TheoryEntails S T) :
    ∃ U U' : Language.arithmetic.Theory,
      (U.Finite ∧ FirstOrder.Arithmetic.robinsonQ ⊆ U ∧ ¬ IsInconsistent U ∧
        TheoryEntails U S ∧ ¬ TheoryEntails S U ∧
        TheoryEntails T U ∧ ¬ TheoryEntails U T) ∧
      (U'.Finite ∧ FirstOrder.Arithmetic.robinsonQ ⊆ U' ∧ ¬ IsInconsistent U' ∧
        TheoryEntails U' S ∧ ¬ TheoryEntails S U' ∧
        TheoryEntails T U' ∧ ¬ TheoryEntails U' T) ∧
      ¬ TheoryEntails U U' ∧ ¬ TheoryEntails U' U := by
  let σT : Language.arithmetic.Sentence := conjTheory T hTfin
  let W : Language.arithmetic.Theory := insert (∼σT) S
  have hWfin : W.Finite := hSfin.insert (∼σT)
  have hWcons : ¬ IsInconsistent W := by
    rw [isInconsistent_iff]
    intro hbot
    have hSσT : S.Provable σT := Theory.Provable.by_contra hbot
    apply hST
    rw [theoryEntails_iff_models]
    intro φ hφ
    rw [Theory.models_sentence_iff]
    intro M
    have hMσT : (M : Type) ⊨ σT :=
      ((Theory.provable_iff_models S σT).1 hSσT).realize_sentence M
    exact (Theory.model_iff T).1 ((realize_conjTheory_iff T hTfin).1 hMσT) φ hφ
  have hWQ : TheoryEntails W FirstOrder.Arithmetic.robinsonQ :=
    theoryEntails_trans (theoryEntails_of_subset (Set.subset_insert _ _)) hSQ
  obtain ⟨ρ, hWρ, hWnρ⟩ := exists_undecided_of_finite_extends_robinsonQ hWfin hWcons hWQ
  have hWρ_mod : ¬ (W ⊨ᵇ ρ) := fun hm ↦ hWρ ((Theory.provable_iff_models W ρ).2 hm)
  have hWnρ_mod : ¬ (W ⊨ᵇ ∼ρ) := fun hm ↦ hWnρ ((Theory.provable_iff_models W (∼ρ)).2 hm)
  rw [Theory.models_sentence_iff] at hWρ_mod hWnρ_mod
  push Not at hWρ_mod hWnρ_mod
  obtain ⟨M₁, hM₁_nρ⟩ := hWρ_mod
  obtain ⟨M₂, hM₂_nnρ⟩ := hWnρ_mod
  have hM₂_ρ : (M₂ : Type) ⊨ ρ := by
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not, not_not] at hM₂_nnρ
    exact hM₂_nnρ
  have hM₁_not_ρ : (M₁ : Type) ⊨ ∼ρ := by
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not]
    exact hM₁_nρ
  have hM₁_W : (M₁ : Type) ⊨ W := M₁.is_model
  have hM₂_W : (M₂ : Type) ⊨ W := M₂.is_model
  have hM₁_S : (M₁ : Type) ⊨ S := hM₁_W.mono (Set.subset_insert _ _)
  have hM₂_S : (M₂ : Type) ⊨ S := hM₂_W.mono (Set.subset_insert _ _)
  have hM₁_nσT : ¬ ((M₁ : Type) ⊨ σT) := by
    have h := (Theory.model_iff W).1 hM₁_W (∼σT) (Set.mem_insert _ _)
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not] at h
    exact h
  have hM₂_nσT : ¬ ((M₂ : Type) ⊨ σT) := by
    have h := (Theory.model_iff W).1 hM₂_W (∼σT) (Set.mem_insert _ _)
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not] at h
    exact h
  obtain ⟨hM₂_U, hM₁_nU, hU⟩ :=
    between_half_props hSfin hTfin hSQ hTS ρ hM₂_S hM₂_nσT hM₂_ρ hM₁_S hM₁_nρ hM₁_nσT
  obtain ⟨hM₁_U', hM₂_nU', hU'⟩ :=
    between_half_props hSfin hTfin hSQ hTS (∼ρ) hM₁_S hM₁_nσT hM₁_not_ρ hM₂_S hM₂_nnρ hM₂_nσT
  exact ⟨_, _, hU, hU',
    fun hUU' ↦ hM₂_nU' (model_of_entails hUU' hM₂_U),
    fun hU'U ↦ hM₁_nU (model_of_entails hU'U hM₁_U')⟩

/-- **Theorem `thm:arith` (Part 2)**: between any two finite extensions `S` and `T` of Robinson's
`Q` with `T ⊢ S` and `S ⊬ T`, there exists a finite, consistent theory `U` containing `Q` strictly
between `S` and `T`. -/
theorem exists_finite_strictly_between_robinsonQ
    {S T : Language.arithmetic.Theory} (hSfin : S.Finite) (hTfin : T.Finite)
    (hSQ : TheoryEntails S FirstOrder.Arithmetic.robinsonQ)
    (hTS : TheoryEntails T S) (hST : ¬ TheoryEntails S T) :
    ∃ U : Language.arithmetic.Theory,
      U.Finite ∧ FirstOrder.Arithmetic.robinsonQ ⊆ U ∧ ¬ IsInconsistent U ∧
      TheoryEntails U S ∧ ¬ TheoryEntails S U ∧
      TheoryEntails T U ∧ ¬ TheoryEntails U T := by
  obtain ⟨U, _, hU, _⟩ := exists_two_incomparable_between_robinsonQ hSfin hTfin hSQ hTS hST
  exact ⟨U, hU⟩

/-- Subset corollary of `thm:arith` (Part 2) when `FirstOrder.Arithmetic.robinsonQ ⊆ S`, also
ensuring `S ⊆ U`. -/
theorem exists_finite_strictly_between_robinsonQ_subset
    {S T : Language.arithmetic.Theory} (hSfin : S.Finite) (hTfin : T.Finite)
    (hSQ : FirstOrder.Arithmetic.robinsonQ ⊆ S)
    (hTS : TheoryEntails T S) (hST : ¬ TheoryEntails S T) :
    ∃ U : Language.arithmetic.Theory,
      U.Finite ∧ FirstOrder.Arithmetic.robinsonQ ⊆ U ∧ S ⊆ U ∧ ¬ IsInconsistent U ∧
      TheoryEntails U S ∧ ¬ TheoryEntails S U ∧
      TheoryEntails T U ∧ ¬ TheoryEntails U T := by
  obtain ⟨U, hUfin, _, hUcons, hUS, hSU, hTU, hUT⟩ :=
    exists_finite_strictly_between_robinsonQ hSfin hTfin (theoryEntails_of_subset hSQ) hTS hST
  have hUU : TheoryEntails U (S ∪ U) := by
    rw [theoryEntails_iff]
    intro φ hφ
    rcases hφ with hφS | hφU
    · exact theoryEntails_iff.1 hUS φ hφS
    · exact .ax hφU
  have hUU' : TheoryEntails (S ∪ U) U := theoryEntails_of_subset Set.subset_union_right
  refine ⟨S ∪ U, hSfin.union hUfin, hSQ.trans Set.subset_union_left, Set.subset_union_left,
    fun hinc ↦ hUcons (isInconsistent_iff.2 (theoryEntails_singleton_iff.1
      (theoryEntails_trans hUU (theoryEntails_singleton_iff.2 (isInconsistent_iff.1 hinc))))),
    theoryEntails_of_subset Set.subset_union_left,
    fun h ↦ hSU (theoryEntails_trans h hUU'),
    theoryEntails_trans hTU hUU,
    fun h ↦ hUT (theoryEntails_trans hUU h)⟩

/-- Non-vacuity witness for `thm:arith` (Part 2): instantiates
`exists_finite_strictly_between_robinsonQ` between `robinsonQ` and `insert ρ robinsonQ` for a
Rosser sentence `ρ` of `robinsonQ`. -/
theorem robinsonQ_strictly_between_witness :
    ∃ ρ : Language.arithmetic.Sentence, ∃ U : Language.arithmetic.Theory,
      ¬ IsInconsistent (insert ρ FirstOrder.Arithmetic.robinsonQ) ∧
      U.Finite ∧ FirstOrder.Arithmetic.robinsonQ ⊆ U ∧ ¬ IsInconsistent U ∧
      TheoryEntails U FirstOrder.Arithmetic.robinsonQ ∧
      ¬ TheoryEntails FirstOrder.Arithmetic.robinsonQ U ∧
      TheoryEntails (insert ρ FirstOrder.Arithmetic.robinsonQ) U ∧
      ¬ TheoryEntails U (insert ρ FirstOrder.Arithmetic.robinsonQ) := by
  obtain ⟨ρ, hQρ, hQnρ⟩ := exists_undecided_of_finite_extends_robinsonQ
    FirstOrder.Arithmetic.robinsonQ_finite not_isInconsistent_robinsonQ
    (theoryEntails_refl FirstOrder.Arithmetic.robinsonQ)
  have hQρ_not : ¬ TheoryEntails FirstOrder.Arithmetic.robinsonQ
      (insert ρ FirstOrder.Arithmetic.robinsonQ) :=
    fun h ↦ hQρ (theoryEntails_iff.1 h ρ (Set.mem_insert _ _))
  obtain ⟨U, hU⟩ := exists_finite_strictly_between_robinsonQ
    FirstOrder.Arithmetic.robinsonQ_finite (FirstOrder.Arithmetic.robinsonQ_finite.insert ρ)
    (theoryEntails_refl _) (theoryEntails_of_subset (Set.subset_insert _ _)) hQρ_not
  exact ⟨ρ, U, not_isInconsistent_insert_of_not_provable_neg hQnρ, hU⟩

private structure BetweenQρ (ρ : Language.arithmetic.Sentence) where
  theory : Language.arithmetic.Theory
  finite : theory.Finite
  subsetQ : FirstOrder.Arithmetic.robinsonQ ⊆ theory
  consistent : ¬ IsInconsistent theory
  entailsQ : TheoryEntails theory FirstOrder.Arithmetic.robinsonQ
  notEntailedByQ : ¬ TheoryEntails FirstOrder.Arithmetic.robinsonQ theory
  entailedByQρ : TheoryEntails (insert ρ FirstOrder.Arithmetic.robinsonQ) theory
  notEntailsQρ : ¬ TheoryEntails theory (insert ρ FirstOrder.Arithmetic.robinsonQ)

private noncomputable def stepUpBetween {ρ : Language.arithmetic.Sentence}
    (U : BetweenQρ ρ) :
    {V : BetweenQρ ρ // TheoryEntails V.theory U.theory ∧ ¬ TheoryEntails U.theory V.theory} :=
  let h := exists_finite_strictly_between_robinsonQ U.finite
    (FirstOrder.Arithmetic.robinsonQ_finite.insert ρ)
    U.entailsQ U.entailedByQρ U.notEntailsQρ
  let V := Classical.choose h
  let hV := Classical.choose_spec h
  ⟨{ theory := V
     finite := hV.1
     subsetQ := hV.2.1
     consistent := hV.2.2.1
     entailsQ := theoryEntails_trans hV.2.2.2.1 U.entailsQ
     notEntailedByQ := fun hQV ↦ U.notEntailedByQ (theoryEntails_trans hQV hV.2.2.2.1)
     entailedByQρ := hV.2.2.2.2.2.1
     notEntailsQρ := hV.2.2.2.2.2.2 },
   hV.2.2.2.1, hV.2.2.2.2.1⟩

private noncomputable def stepDownBetween {ρ : Language.arithmetic.Sentence}
    (U : BetweenQρ ρ) :
    {V : BetweenQρ ρ // TheoryEntails U.theory V.theory ∧ ¬ TheoryEntails V.theory U.theory} :=
  let h := exists_finite_strictly_between_robinsonQ
    FirstOrder.Arithmetic.robinsonQ_finite U.finite
    (theoryEntails_refl _) U.entailsQ U.notEntailedByQ
  let V := Classical.choose h
  let hV := Classical.choose_spec h
  ⟨{ theory := V
     finite := hV.1
     subsetQ := hV.2.1
     consistent := hV.2.2.1
     entailsQ := hV.2.2.2.1
     notEntailedByQ := hV.2.2.2.2.1
     entailedByQρ := theoryEntails_trans U.entailedByQρ hV.2.2.2.2.2.1
     notEntailsQρ := fun hVQρ ↦ hV.2.2.2.2.2.2 (theoryEntails_trans hVQρ U.entailedByQρ) },
   hV.2.2.2.2.2.1, hV.2.2.2.2.2.2⟩

private noncomputable def posChain {ρ : Language.arithmetic.Sentence} (T₀ : BetweenQρ ρ) :
    ℕ → BetweenQρ ρ
  | 0 => T₀
  | k + 1 => (stepUpBetween (posChain T₀ k)).1

private noncomputable def negChain {ρ : Language.arithmetic.Sentence} (T₀ : BetweenQρ ρ) :
    ℕ → BetweenQρ ρ
  | 0 => T₀
  | k + 1 => (stepDownBetween (negChain T₀ k)).1

private lemma int_chain_strict_of_succ {f : ℤ → Language.arithmetic.Theory}
    (hstep : ∀ k : ℤ, TheoryEntails (f (k + 1)) (f k) ∧ ¬ TheoryEntails (f k) (f (k + 1)))
    {m n : ℤ} (hmn : m < n) :
    TheoryEntails (f n) (f m) ∧ ¬ TheoryEntails (f m) (f n) := by
  have hnat : ∀ (d : ℕ), 1 ≤ d →
      TheoryEntails (f (m + (d : ℤ))) (f m) ∧ ¬ TheoryEntails (f m) (f (m + (d : ℤ))) := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base =>
      rw [Nat.cast_one]
      exact hstep m
    | succ k _ ih =>
      have hk_add : m + ((k + 1 : ℕ) : ℤ) = (m + (k : ℤ)) + 1 := by push_cast; ring
      rw [hk_add]
      obtain ⟨h_up, h_not⟩ := hstep (m + (k : ℤ))
      exact ⟨theoryEntails_trans h_up ih.1,
        fun hbad ↦ h_not (theoryEntails_trans ih.1 hbad)⟩
  have hd : 1 ≤ (n - m).toNat := by omega
  have heq : m + ((n - m).toNat : ℤ) = n := by omega
  rw [← heq]
  exact hnat (n - m).toNat hd

/-- **ℤ-indexed Rosser chain (`thm:arith`, L333–341)**: there exist an undecided sentence `ρ` of
Robinson's `Q` and a `ℤ`-indexed family `{T m}_{m : ℤ}` of finite consistent extensions of `Q`
strictly between `Q` and `Q + ρ`. -/
theorem exists_int_chain_between_robinsonQ_and_rosser :
    ∃ ρ : Language.arithmetic.Sentence, ∃ T : ℤ → Language.arithmetic.Theory,
      ¬ FirstOrder.Arithmetic.robinsonQ.Provable ρ ∧
      ¬ FirstOrder.Arithmetic.robinsonQ.Provable (∼ρ) ∧
      ¬ IsInconsistent (insert ρ FirstOrder.Arithmetic.robinsonQ) ∧
      (∀ m : ℤ, (T m).Finite ∧ ¬ IsInconsistent (T m) ∧
        FirstOrder.Arithmetic.robinsonQ ⊆ T m ∧
        TheoryEntails (T m) FirstOrder.Arithmetic.robinsonQ ∧
        ¬ TheoryEntails FirstOrder.Arithmetic.robinsonQ (T m) ∧
        TheoryEntails (insert ρ FirstOrder.Arithmetic.robinsonQ) (T m) ∧
        ¬ TheoryEntails (T m) (insert ρ FirstOrder.Arithmetic.robinsonQ)) ∧
      (∀ m n : ℤ, m < n →
        TheoryEntails (T n) (T m) ∧ ¬ TheoryEntails (T m) (T n)) := by
  obtain ⟨ρ, hQρ, hQnρ⟩ := exists_undecided_of_finite_extends_robinsonQ
    FirstOrder.Arithmetic.robinsonQ_finite not_isInconsistent_robinsonQ
    (theoryEntails_refl FirstOrder.Arithmetic.robinsonQ)
  have hQρ_not : ¬ TheoryEntails FirstOrder.Arithmetic.robinsonQ
      (insert ρ FirstOrder.Arithmetic.robinsonQ) :=
    fun h ↦ hQρ (theoryEntails_iff.1 h ρ (Set.mem_insert _ _))
  have h0 := exists_finite_strictly_between_robinsonQ
    FirstOrder.Arithmetic.robinsonQ_finite (FirstOrder.Arithmetic.robinsonQ_finite.insert ρ)
    (theoryEntails_refl _) (theoryEntails_of_subset (Set.subset_insert _ _)) hQρ_not
  let h0s := Classical.choose_spec h0
  let T₀ : BetweenQρ ρ :=
    { theory := Classical.choose h0
      finite := h0s.1
      subsetQ := h0s.2.1
      consistent := h0s.2.2.1
      entailsQ := h0s.2.2.2.1
      notEntailedByQ := h0s.2.2.2.2.1
      entailedByQρ := h0s.2.2.2.2.2.1
      notEntailsQρ := h0s.2.2.2.2.2.2 }
  let Tbox : ℤ → BetweenQρ ρ := fun m ↦
    if 0 ≤ m then posChain T₀ m.toNat else negChain T₀ (-m).toNat
  refine ⟨ρ, fun m ↦ (Tbox m).theory, hQρ, hQnρ,
    not_isInconsistent_insert_of_not_provable_neg hQnρ, fun m ↦ ?_, ?_⟩
  · exact ⟨(Tbox m).finite, (Tbox m).consistent, (Tbox m).subsetQ, (Tbox m).entailsQ,
      (Tbox m).notEntailedByQ, (Tbox m).entailedByQρ, (Tbox m).notEntailsQρ⟩
  · refine fun {m n} hmn ↦ int_chain_strict_of_succ (f := fun m ↦ (Tbox m).theory) (fun k ↦ ?_) hmn
    by_cases hk0 : 0 ≤ k
    · have hk1 : 0 ≤ k + 1 := by omega
      have htoNat : (k + 1).toNat = k.toNat + 1 := by omega
      simp only [Tbox, hk0, hk1, ↓reduceIte, htoNat, posChain]
      exact (stepUpBetween (posChain T₀ k.toNat)).2
    · by_cases hkneg1 : k = -1
      · subst hkneg1
        have h0le : (0 : ℤ) ≤ -1 + 1 := by norm_num
        have hn0 : ¬ (0 : ℤ) ≤ -1 := by norm_num
        simp only [Tbox, h0le, hn0, ↓reduceIte]
        change TheoryEntails (posChain T₀ 0).theory (negChain T₀ 1).theory ∧
          ¬ TheoryEntails (negChain T₀ 1).theory (posChain T₀ 0).theory
        rw [posChain, negChain]
        exact (stepDownBetween T₀).2
      · have hk1n : ¬ (0 ≤ k + 1) := by omega
        have htoNat : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
        simp only [Tbox, hk0, hk1n, ↓reduceIte, htoNat, negChain]
        exact (stepDownBetween (negChain T₀ (-(k + 1)).toNat)).2

end ArithmeticalHierarchy

/-! ### 4. Constant Fibers and Failure of `HP + EP` (`corollary2`, `rem0`) -/

section Corollary2AndRem0

/-- **Corollary `corollary2`**: any integer-valued `HP`-satisfying weighing on arithmetical
theories takes a constant value `c` on infinitely many pairwise non-equivalent finite, consistent
extensions of Robinson's `Q`. -/
theorem exists_infinite_const_of_satisfiesHP_intValued_arithmetic
    {W : Language.arithmetic.Theory → ℤ}
    (hW : SatisfiesHP (fun T ↦ (W T : ℝ))) :
    ∃ c : ℤ, ∃ f : ℕ → Language.arithmetic.Theory,
      (∀ k : ℕ, (f k).Finite ∧ ¬ IsInconsistent (f k) ∧
        FirstOrder.Arithmetic.robinsonQ ⊆ f k ∧ W (f k) = c) ∧
      (∀ i j : ℕ, i ≠ j → ¬ TheoryEquiv (f i) (f j)) := by
  obtain ⟨_, T, _, _, _, hT_prop, hT_lt⟩ := exists_int_chain_between_robinsonQ_and_rosser
  have hfin : (Set.range W).Finite := finite_range_of_satisfiesHP_int hW
  have _ : Finite (Set.range W) := hfin.to_subtype
  let g : ℕ → Set.range W := fun n ↦ ⟨W (T (n : ℤ)), ⟨T (n : ℤ), rfl⟩⟩
  obtain ⟨c_sub, hinf_fiber⟩ := Finite.exists_infinite_fiber g
  have _ : Infinite (g ⁻¹' {c_sub}) := hinf_fiber
  let e : ℕ ↪ g ⁻¹' {c_sub} := Infinite.natEmbedding (g ⁻¹' {c_sub})
  refine ⟨c_sub.1, fun k ↦ T ((e k).1 : ℤ), fun k ↦ ?_, fun i j hij heq ↦ ?_⟩
  · have hp := hT_prop ((e k).1 : ℤ)
    have hgk : g (e k).1 = c_sub := (e k).2
    have hW_eq : W (T ((e k).1 : ℤ)) = c_sub.1 := congrArg Subtype.val hgk
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hW_eq⟩
  · have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hltz : ((e i).1 : ℤ) < ((e j).1 : ℤ) := by exact_mod_cast hlt
      exact (hT_lt _ _ hltz).2 (theoryEquiv_iff.1 heq).1
    · have hgtz : ((e j).1 : ℤ) < ((e i).1 : ℤ) := by exact_mod_cast hgt
      exact (hT_lt _ _ hgtz).2 (theoryEquiv_iff.1 heq).2

/-- Real-valued version of `corollary2` for weightings taking only integer values. -/
theorem exists_infinite_const_of_satisfiesHP_realIntValued_arithmetic
    {W : Language.arithmetic.Theory → ℝ} (hW : SatisfiesHP W)
    (hint : ∀ T : Language.arithmetic.Theory, ∃ z : ℤ, W T = (z : ℝ)) :
    ∃ c : ℤ, ∃ f : ℕ → Language.arithmetic.Theory,
      (∀ k : ℕ, (f k).Finite ∧ ¬ IsInconsistent (f k) ∧
        FirstOrder.Arithmetic.robinsonQ ⊆ f k ∧ W (f k) = (c : ℝ)) ∧
      (∀ i j : ℕ, i ≠ j → ¬ TheoryEquiv (f i) (f j)) := by
  let Wz : Language.arithmetic.Theory → ℤ := fun T ↦ Classical.choose (hint T)
  have hWz : ∀ T, (Wz T : ℝ) = W T := fun T ↦ (Classical.choose_spec (hint T)).symm
  have hHPz : SatisfiesHP (fun T ↦ (Wz T : ℝ)) := by
    rw [satisfiesHP_iff]
    intro T U hgt
    rw [hWz T, hWz U] at hgt
    exact satisfiesHP_iff.1 hW T U hgt
  obtain ⟨c, f, hf_prop, hf_ne⟩ := exists_infinite_const_of_satisfiesHP_intValued_arithmetic hHPz
  exact ⟨c, f, fun k ↦
    ⟨(hf_prop k).1, (hf_prop k).2.1, (hf_prop k).2.2.1, by rw [← hWz, (hf_prop k).2.2.2]⟩,
    hf_ne⟩

/-- **Arithmetical version of `rem0`** (from `corollary2`): no integer-valued weighing on
arithmetical theories satisfies both `HP` and `EP`. -/
theorem not_satisfiesHP_and_EP_of_intValued_arithmetic
    (W : Language.arithmetic.Theory → ℤ) :
    ¬ (SatisfiesHP (fun T ↦ (W T : ℝ)) ∧ SatisfiesEP (fun T ↦ (W T : ℝ))) := by
  rintro ⟨hHP, hEP⟩
  obtain ⟨_, f, hf_prop, hf_ne⟩ := exists_infinite_const_of_satisfiesHP_intValued_arithmetic hHP
  have heq : (W (f 0) : ℝ) = (W (f 1) : ℝ) := by
    rw [(hf_prop 0).2.2.2, (hf_prop 1).2.2.2]
  exact hf_ne 0 1 Nat.zero_ne_one (satisfiesEP_iff.1 hEP (f 0) (f 1) heq)

/-- Real-valued version of `rem0` for arithmetical weightings taking only integer values. -/
theorem not_satisfiesHP_and_EP_of_realIntValued_arithmetic
    {W : Language.arithmetic.Theory → ℝ}
    (hint : ∀ T : Language.arithmetic.Theory, ∃ z : ℤ, W T = (z : ℝ)) :
    ¬ (SatisfiesHP W ∧ SatisfiesEP W) := by
  rintro ⟨hHP, hEP⟩
  obtain ⟨_, f, hf_prop, hf_ne⟩ :=
    exists_infinite_const_of_satisfiesHP_realIntValued_arithmetic hHP hint
  have heq : W (f 0) = W (f 1) := by
    rw [(hf_prop 0).2.2.2, (hf_prop 1).2.2.2]
  exact hf_ne 0 1 Nat.zero_ne_one (satisfiesEP_iff.1 hEP (f 0) (f 1) heq)

end Corollary2AndRem0

end Papers.arxiv_2310_14807

end
