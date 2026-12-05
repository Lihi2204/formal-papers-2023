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

public import PaperLib.Logic.Propositional.Basic
public import PaperLib.ModelTheory.Decidability.ProofSystem
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Part I Definitions: Weighing Theories and Chaitin's Heuristic Principle

Core definitions and foundational API for Part I of Saeed Salehi,
*On Chaitin's Heuristic Principle and Halting Probability* (`arXiv:2310.14807v8`),
covering propositional and first-order theory entailment, Chaitin's Heuristic Principle
(`HP`), the Equivalence Principle (`EP`), finite-valued weightings, binary signature
sequences `σ(T)`, and the infinite-series weightings `V(T)` and `V^{<a,b>}_α(T)`.

## Main declarations
- `Papers.arxiv_2310_14807.PropTheory`, `PropModels`, `PropEntails`, `PropSatisfiesHP`,
  `weightEval`: propositional logic theories, entailment, `HP`, and evaluation weighting.
- `Papers.arxiv_2310_14807.TheoryEntails`, `TheoryEquiv`, `IsTautological`, `IsInconsistent`,
  `deductiveClosure`: first-order derivability between theories.
- `Papers.arxiv_2310_14807.SatisfiesHP`, `SatisfiesHPInv`, `SatisfiesEP`: Heuristic Principle,
  its converse, and the Equivalence Principle.
- `Papers.arxiv_2310_14807.weightModel`, `weightTop`, `weightBot`, `weightLower`, `weightUpper`,
  `weightThree`, `weightFour`, `weightFive`: finitely-many-valued weightings.
- `Papers.arxiv_2310_14807.sigmaSeq`, `seqLe`, `weightV`, `sigmaAB`, `weightVAB`:
  sequence and series weightings.

## Source correspondence
- `def:hp`, `def:mu`, `def:botop`, `def:wv`, `prop:3,5`, `def:sn`, `def:sigma`, `def:ep`,
  `def:wdash`, `def:wab` in `arxiv-CHP+Omega-zml.tex`
  (`arXiv:2310.14807v8`).
-/

public section

namespace Papers.arxiv_2310_14807

open FirstOrder FirstOrder.Language PropositionalLogic

/-! ### Propositional Theories and Evaluation Weightings -/

section Propositional

variable {Φ : Type*}

/-- A propositional theory over atom type `Φ` is a set of propositional formulas. -/
abbrev PropTheory (Φ : Type*) := Set (PropFormula Φ)

/-- A truth assignment `v : Φ → Bool` satisfies a propositional theory `T` iff it evaluates every
formula in `T` to `true` (`V ⊨ T` in `def:mu`). -/
def PropModels (v : Φ → Bool) (T : PropTheory Φ) : Prop :=
  ∀ τ ∈ T, PropositionalLogic.eval v τ = true

lemma propModels_def (v : Φ → Bool) (T : PropTheory Φ) :
    PropModels v T = (∀ τ ∈ T, PropositionalLogic.eval v τ = true) := by rfl

@[simp]
lemma propModels_iff {v : Φ → Bool} {T : PropTheory Φ} :
    PropModels v T ↔ ∀ τ ∈ T, PropositionalLogic.eval v τ = true := Iff.rfl

lemma propModels_singleton {v : Φ → Bool} {φ : PropFormula Φ} :
    PropModels v ({φ} : PropTheory Φ) ↔ PropositionalLogic.eval v φ = true := by
  simp [PropModels]

/-- Semantic entailment `T ⊢ U` between propositional theories: every valuation satisfying `T`
also satisfies `U`. -/
def PropEntails (T U : PropTheory Φ) : Prop :=
  ∀ v : Φ → Bool, PropModels v T → PropModels v U

lemma propEntails_def (T U : PropTheory Φ) :
    PropEntails T U = (∀ v : Φ → Bool, PropModels v T → PropModels v U) := by rfl

@[simp]
lemma propEntails_iff {T U : PropTheory Φ} :
    PropEntails T U ↔ ∀ v : Φ → Bool, PropModels v T → PropModels v U := Iff.rfl

lemma propEntails_refl (T : PropTheory Φ) : PropEntails T T :=
  fun _ h ↦ h

lemma propEntails_trans {S T U : PropTheory Φ}
    (h₁ : PropEntails S T) (h₂ : PropEntails T U) : PropEntails S U :=
  fun v hv ↦ h₂ v (h₁ v hv)

/-- Chaitin's Heuristic Principle (`HP`, `def:hp`) for a real-valued weighing on propositional
theories: heavier theories cannot be deduced from lighter ones. -/
def PropSatisfiesHP (W : PropTheory Φ → ℝ) : Prop :=
  ∀ T U : PropTheory Φ, W U > W T → ¬ PropEntails T U

lemma propSatisfiesHP_def (W : PropTheory Φ → ℝ) :
    PropSatisfiesHP W = (∀ T U : PropTheory Φ, W U > W T → ¬ PropEntails T U) := by rfl

@[simp]
lemma propSatisfiesHP_iff {W : PropTheory Φ → ℝ} :
    PropSatisfiesHP W ↔ ∀ T U : PropTheory Φ, W U > W T → ¬ PropEntails T U := Iff.rfl

/-- Equivalent formulation of propositional `HP`: provable theories weigh no more than the
proving theory. -/
theorem propSatisfiesHP_iff_le {W : PropTheory Φ → ℝ} :
    PropSatisfiesHP W ↔ ∀ T U : PropTheory Φ, PropEntails T U → W U ≤ W T := by
  constructor
  · intro hHP T U hTU
    by_contra hlt
    push Not at hlt
    exact hHP T U hlt hTU
  · intro hle T U hgt hTU
    exact absurd (hle T U hTU) (not_le_of_gt hgt)

/-- The two-valued weighing `W_V` induced by a propositional valuation `v` (`def:mu`):
`0` if `v ⊨ T` and `1` otherwise. -/
noncomputable def weightEval (v : Φ → Bool) (T : PropTheory Φ) : ℝ :=
  by classical exact if PropModels v T then 0 else 1

lemma weightEval_def (v : Φ → Bool) (T : PropTheory Φ) :
    weightEval v T = by classical exact if PropModels v T then 0 else 1 := by rfl

lemma weightEval_eq_zero_of_models {v : Φ → Bool} {T : PropTheory Φ} (h : PropModels v T) :
    weightEval v T = 0 := by
  classical rw [weightEval]; exact ite_eq_left_iff.2 fun h' ↦ absurd h h'

lemma weightEval_eq_one_of_not_models {v : Φ → Bool} {T : PropTheory Φ} (h : ¬ PropModels v T) :
    weightEval v T = 1 := by
  classical rw [weightEval]; exact ite_eq_right_iff.2 fun h' ↦ absurd h' h

@[simp]
lemma weightEval_eq_zero_iff {v : Φ → Bool} {T : PropTheory Φ} :
    weightEval v T = 0 ↔ PropModels v T := by
  classical
  rw [weightEval]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero h

@[simp]
lemma weightEval_eq_one_iff {v : Φ → Bool} {T : PropTheory Φ} :
    weightEval v T = 1 ↔ ¬ PropModels v T := by
  classical
  rw [weightEval]
  split_ifs with h
  · exact iff_of_false zero_ne_one (not_not.2 h)
  · exact iff_of_true rfl h

end Propositional

/-! ### First-Order Theory Derivability, `HP`, and `EP` -/

section FirstOrder

universe u v

variable {L : Language.{u, v}}

/-- Theory-to-theory derivability `T ⊢ U`: every sentence in `U` is Hilbert-derivable from `T`. -/
def TheoryEntails (T U : L.Theory) : Prop :=
  ∀ ψ ∈ U, T.Provable ψ

lemma theoryEntails_def (T U : L.Theory) :
    TheoryEntails T U = (∀ ψ ∈ U, T.Provable ψ) := by rfl

@[simp]
lemma theoryEntails_iff {T U : L.Theory} :
    TheoryEntails T U ↔ ∀ ψ ∈ U, T.Provable ψ := Iff.rfl

lemma theoryEntails_singleton_iff {T : L.Theory} {ψ : L.Sentence} :
    TheoryEntails T ({ψ} : L.Theory) ↔ T.Provable ψ := by
  simp [TheoryEntails]

lemma theoryEntails_empty (T : L.Theory) : TheoryEntails T (∅ : L.Theory) := by
  intro ψ hψ
  exact False.elim hψ

/-- By Gödel's soundness and completeness (`Theory.provable_iff_models`), `T ⊢ U` holds iff `T`
semantically entails every sentence in `U`. -/
theorem theoryEntails_iff_models {T U : L.Theory} :
    TheoryEntails T U ↔ ∀ ψ ∈ U, T ⊨ᵇ ψ := by
  simp [TheoryEntails, Theory.provable_iff_models]

lemma theoryEntails_refl (T : L.Theory) : TheoryEntails T T :=
  fun _ h ↦ .ax h

lemma theoryEntails_of_subset {T U : L.Theory} (h : U ⊆ T) : TheoryEntails T U :=
  fun _ hψ ↦ .ax (h hψ)

/-- Transitivity (cut) of theory-to-theory derivability: if `S ⊢ T` and `T ⊢ U`, then `S ⊢ U`. -/
theorem theoryEntails_trans {S T U : L.Theory}
    (hST : TheoryEntails S T) (hTU : TheoryEntails T U) : TheoryEntails S U := by
  rw [theoryEntails_iff_models] at hST hTU ⊢
  intro ψ hψ
  rw [Theory.models_sentence_iff]
  intro M
  have hMT : M ⊨ T := by
    rw [Theory.model_iff]
    intro τ hτ
    exact (Theory.models_sentence_iff.1 (hST τ hτ)) M
  exact (Theory.models_sentence_iff.1 (hTU ψ hψ)) (Theory.ModelType.of T M)

/-- Deductive equivalence `T ≡ U` between first-order theories (`def:ep`). -/
def TheoryEquiv (T U : L.Theory) : Prop :=
  TheoryEntails T U ∧ TheoryEntails U T

lemma theoryEquiv_def (T U : L.Theory) :
    TheoryEquiv T U = (TheoryEntails T U ∧ TheoryEntails U T) := by rfl

@[simp]
lemma theoryEquiv_iff {T U : L.Theory} :
    TheoryEquiv T U ↔ TheoryEntails T U ∧ TheoryEntails U T := Iff.rfl

lemma theoryEquiv_refl (T : L.Theory) : TheoryEquiv T T :=
  ⟨theoryEntails_refl T, theoryEntails_refl T⟩

lemma theoryEquiv_symm {T U : L.Theory} (h : TheoryEquiv T U) : TheoryEquiv U T :=
  ⟨h.2, h.1⟩

lemma theoryEquiv_trans {S T U : L.Theory}
    (hST : TheoryEquiv S T) (hTU : TheoryEquiv T U) : TheoryEquiv S U :=
  ⟨theoryEntails_trans hST.1 hTU.1, theoryEntails_trans hTU.2 hST.2⟩

/-- A theory `T` is tautological (`⊤ ⊢ T`) iff every axiom of `T` is provable from `{⊤}`. -/
def IsTautological (T : L.Theory) : Prop :=
  TheoryEntails ({⊤} : L.Theory) T

lemma isTautological_def (T : L.Theory) :
    IsTautological T = TheoryEntails ({⊤} : L.Theory) T := by rfl

@[simp]
lemma isTautological_iff {T : L.Theory} :
    IsTautological T ↔ TheoryEntails ({⊤} : L.Theory) T := Iff.rfl

/-- A theory is tautological iff every sentence in `T` is derivable from the empty theory. -/
theorem isTautological_iff_empty_entails {T : L.Theory} :
    IsTautological T ↔ TheoryEntails (∅ : L.Theory) T := by
  constructor
  · intro h
    exact theoryEntails_trans (by simp [TheoryEntails, Theory.provable_top]) h
  · intro h
    exact fun ψ hψ ↦ (h ψ hψ).mono (Set.empty_subset _)

/-- Every theory entails every tautological theory. -/
theorem theoryEntails_of_isTautological (T : L.Theory) {U : L.Theory} (hU : IsTautological U) :
    TheoryEntails T U :=
  theoryEntails_trans (by simp [TheoryEntails, Theory.provable_top]) hU

/-- A theory `T` is inconsistent (`T ⊢ ⊥`) iff `⊥` is derivable from `T`. -/
def IsInconsistent (T : L.Theory) : Prop :=
  TheoryEntails T ({⊥} : L.Theory)

lemma isInconsistent_def (T : L.Theory) :
    IsInconsistent T = TheoryEntails T ({⊥} : L.Theory) := by rfl

@[simp]
lemma isInconsistent_iff {T : L.Theory} :
    IsInconsistent T ↔ T.Provable (⊥ : L.Sentence) := by
  simp [IsInconsistent]

/-- An inconsistent theory entails every theory. -/
theorem theoryEntails_of_isInconsistent {T : L.Theory} (hT : IsInconsistent T) (U : L.Theory) :
    TheoryEntails T U := by
  have hbot : TheoryEntails ({⊥} : L.Theory) U :=
    fun ψ _ ↦ Theory.provable_singleton_bot L ψ
  exact theoryEntails_trans hT hbot

/-- No tautological theory is inconsistent. -/
theorem not_isInconsistent_of_isTautological {T : L.Theory} (hT : IsTautological T) :
    ¬ IsInconsistent T := by
  intro hinc
  have hemp : TheoryEntails (∅ : L.Theory) ({⊥} : L.Theory) :=
    theoryEntails_trans (isTautological_iff_empty_entails.1 hT) hinc
  exact Theory.not_provable_bot_empty L (hemp ⊥ (Set.mem_singleton _))

/-- Deductive closure `T^⊢` of a theory `T`: the set of all `T`-provable sentences (§3). -/
def deductiveClosure (T : L.Theory) : L.Theory :=
  {ψ : L.Sentence | T.Provable ψ}

lemma deductiveClosure_def (T : L.Theory) :
    deductiveClosure T = {ψ : L.Sentence | T.Provable ψ} := by rfl

@[simp]
lemma mem_deductiveClosure_iff {T : L.Theory} {ψ : L.Sentence} :
    ψ ∈ deductiveClosure T ↔ T.Provable ψ := Iff.rfl

/-- Chaitin's Heuristic Principle (`HP`, `def:hp`) for a real-valued weighing on first-order
theories: if `W(U) > W(T)` then `T ⊬ U`. -/
def SatisfiesHP (W : L.Theory → ℝ) : Prop :=
  ∀ T U : L.Theory, W U > W T → ¬ TheoryEntails T U

lemma satisfiesHP_def (W : L.Theory → ℝ) :
    SatisfiesHP W = (∀ T U : L.Theory, W U > W T → ¬ TheoryEntails T U) := by rfl

@[simp]
lemma satisfiesHP_iff {W : L.Theory → ℝ} :
    SatisfiesHP W ↔ ∀ T U : L.Theory, W U > W T → ¬ TheoryEntails T U := Iff.rfl

/-- Equivalent formulation of `HP`: if `T ⊢ U`, then `W(U) ≤ W(T)`. -/
theorem satisfiesHP_iff_le {W : L.Theory → ℝ} :
    SatisfiesHP W ↔ ∀ T U : L.Theory, TheoryEntails T U → W U ≤ W T := by
  constructor
  · intro hHP T U hTU
    by_contra hlt
    push Not at hlt
    exact hHP T U hlt hTU
  · intro hle T U hgt hTU
    exact absurd (hle T U hTU) (not_le_of_gt hgt)

/-- Sentence-level formulation of `HP` (`def:hp`): taking the weight of a sentence `ψ` to be
`W {ψ}`, if `W {ψ} > W T` then `T ⊬ ψ`. -/
theorem SatisfiesHP.sentence {W : L.Theory → ℝ} (hW : SatisfiesHP W)
    {T : L.Theory} {ψ : L.Sentence} (hgt : W {ψ} > W T) : ¬ T.Provable ψ := by
  simpa using hW T {ψ} hgt

/-- Converse of the Heuristic Principle (`HP⁻¹`, §3): if `T ⊬ U`, then `W(U) > W(T)`. -/
def SatisfiesHPInv (W : L.Theory → ℝ) : Prop :=
  ∀ T U : L.Theory, ¬ TheoryEntails T U → W U > W T

lemma satisfiesHPInv_def (W : L.Theory → ℝ) :
    SatisfiesHPInv W = (∀ T U : L.Theory, ¬ TheoryEntails T U → W U > W T) := by rfl

@[simp]
lemma satisfiesHPInv_iff {W : L.Theory → ℝ} :
    SatisfiesHPInv W ↔ ∀ T U : L.Theory, ¬ TheoryEntails T U → W U > W T := Iff.rfl

/-- Equivalence Principle (`EP`, `def:ep`): equally weighted theories are deductively equivalent. -/
def SatisfiesEP (W : L.Theory → ℝ) : Prop :=
  ∀ T U : L.Theory, W T = W U → TheoryEquiv T U

lemma satisfiesEP_def (W : L.Theory → ℝ) :
    SatisfiesEP W = (∀ T U : L.Theory, W T = W U → TheoryEquiv T U) := by rfl

@[simp]
lemma satisfiesEP_iff {W : L.Theory → ℝ} :
    SatisfiesEP W ↔ ∀ T U : L.Theory, W T = W U → TheoryEquiv T U := Iff.rfl

/-! ### Finitely-Many-Valued Weightings -/

/-- The two-valued weighing `W_M` induced by a first-order structure `M` (`def:mu`):
`0` if `M ⊨ T` and `1` otherwise. -/
noncomputable def weightModel (M : Type*) [L.Structure M] (T : L.Theory) : ℝ :=
  by classical exact if M ⊨ T then 0 else 1

lemma weightModel_def (M : Type*) [L.Structure M] (T : L.Theory) :
    weightModel M T = by classical exact if M ⊨ T then 0 else 1 := by rfl

@[simp]
lemma weightModel_eq_zero_iff {M : Type*} [L.Structure M] {T : L.Theory} :
    weightModel M T = 0 ↔ M ⊨ T := by
  classical
  rw [weightModel]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero h

@[simp]
lemma weightModel_eq_one_iff {M : Type*} [L.Structure M] {T : L.Theory} :
    weightModel M T = 1 ↔ ¬ (M ⊨ T) := by
  classical
  rw [weightModel]
  split_ifs with h
  · exact iff_of_false zero_ne_one (not_not.2 h)
  · exact iff_of_true rfl h

/-- The tautology weighing `W_⊤` (`def:botop`): `0` if `⊤ ⊢ T` and `1` otherwise. -/
noncomputable def weightTop (T : L.Theory) : ℝ :=
  by classical exact if IsTautological T then 0 else 1

lemma weightTop_def (T : L.Theory) :
    weightTop T = by classical exact if IsTautological T then 0 else 1 := by rfl

@[simp]
lemma weightTop_eq_zero_iff {T : L.Theory} :
    weightTop T = 0 ↔ IsTautological T := by
  classical
  rw [weightTop]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero h

@[simp]
lemma weightTop_eq_one_iff {T : L.Theory} :
    weightTop T = 1 ↔ ¬ IsTautological T := by
  classical
  rw [weightTop]
  split_ifs with h
  · exact iff_of_false zero_ne_one (not_not.2 h)
  · exact iff_of_true rfl h

/-- The drastic inconsistency weighing `W^⊥` (`def:botop`): `0` if `T ⊬ ⊥` and `1` if `T ⊢ ⊥`. -/
noncomputable def weightBot (T : L.Theory) : ℝ :=
  by classical exact if IsInconsistent T then 1 else 0

lemma weightBot_def (T : L.Theory) :
    weightBot T = by classical exact if IsInconsistent T then 1 else 0 := by rfl

@[simp]
lemma weightBot_eq_zero_iff {T : L.Theory} :
    weightBot T = 0 ↔ ¬ IsInconsistent T := by
  classical
  rw [weightBot]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.2 h)
  · exact iff_of_true rfl h

@[simp]
lemma weightBot_eq_one_iff {T : L.Theory} :
    weightBot T = 1 ↔ IsInconsistent T := by
  classical
  rw [weightBot]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- The lower reference-theory weighing `W_V` (`def:wv`): `0` if `V ⊢ T` and `1` otherwise. -/
noncomputable def weightLower (V T : L.Theory) : ℝ :=
  by classical exact if TheoryEntails V T then 0 else 1

lemma weightLower_def (V T : L.Theory) :
    weightLower V T = by classical exact if TheoryEntails V T then 0 else 1 := by rfl

@[simp]
lemma weightLower_eq_zero_iff {V T : L.Theory} :
    weightLower V T = 0 ↔ TheoryEntails V T := by
  classical
  rw [weightLower]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero h

@[simp]
lemma weightLower_eq_one_iff {V T : L.Theory} :
    weightLower V T = 1 ↔ ¬ TheoryEntails V T := by
  classical
  rw [weightLower]
  split_ifs with h
  · exact iff_of_false zero_ne_one (not_not.2 h)
  · exact iff_of_true rfl h

/-- The upper reference-theory weighing `W^V` (`def:wv`): `1` if `T ⊢ V` and `0` otherwise. -/
noncomputable def weightUpper (V T : L.Theory) : ℝ :=
  by classical exact if TheoryEntails T V then 1 else 0

lemma weightUpper_def (V T : L.Theory) :
    weightUpper V T = by classical exact if TheoryEntails T V then 1 else 0 := by rfl

@[simp]
lemma weightUpper_eq_zero_iff {V T : L.Theory} :
    weightUpper V T = 0 ↔ ¬ TheoryEntails T V := by
  classical
  rw [weightUpper]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.2 h)
  · exact iff_of_true rfl h

@[simp]
lemma weightUpper_eq_one_iff {V T : L.Theory} :
    weightUpper V T = 1 ↔ TheoryEntails T V := by
  classical
  rw [weightUpper]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- The three-valued weighing from `prop:3,5`: `0` on tautological theories, `1` on
non-tautological consistent theories, and `2` on inconsistent theories. -/
noncomputable def weightThree (T : L.Theory) : ℝ :=
  by classical
  exact if IsTautological T then 0 else if IsInconsistent T then 2 else 1

lemma weightThree_def (T : L.Theory) :
    weightThree T = by classical
      exact if IsTautological T then 0 else if IsInconsistent T then 2 else 1 := by rfl

/-- The four-valued weighing from `prop:3,5` relative to a consistent, non-tautological theory
`V`: `0` if `T ⊬ V ∧ V ⊢ T`, `1` if `T ≡ V` or `T, V` are incomparable, `2` if
`T ⊢ V ∧ V ⊬ T ∧ T ⊬ ⊥`, and `3` if `T ⊢ ⊥`. -/
noncomputable def weightFour (V T : L.Theory) : ℝ :=
  by classical
  exact if IsInconsistent T then 3
    else if TheoryEntails T V ∧ ¬ TheoryEntails V T then 2
    else if ¬ TheoryEntails T V ∧ TheoryEntails V T then 0
    else 1

lemma weightFour_def (V T : L.Theory) :
    weightFour V T = by classical
      exact if IsInconsistent T then 3
        else if TheoryEntails T V ∧ ¬ TheoryEntails V T then 2
        else if ¬ TheoryEntails T V ∧ TheoryEntails V T then 0
        else 1 := by rfl

/-- The five-valued weighing from `prop:3,5` relative to a consistent, non-tautological theory
`V`: `0` if `⊤ ⊢ T`, `1` if `⊤ ⊬ T ∧ T ⊬ V ∧ V ⊢ T`, `2` if `T ≡ V` or `T, V` are incomparable,
`3` if `T ⊢ V ∧ V ⊬ T ∧ T ⊬ ⊥`, and `4` if `T ⊢ ⊥`. -/
noncomputable def weightFive (V T : L.Theory) : ℝ :=
  by classical
  exact if IsTautological T then 0
    else if IsInconsistent T then 4
    else if TheoryEntails T V ∧ ¬ TheoryEntails V T then 3
    else if ¬ TheoryEntails T V ∧ TheoryEntails V T then 1
    else 2

lemma weightFive_def (V T : L.Theory) :
    weightFive V T = by classical
      exact if IsTautological T then 0
        else if IsInconsistent T then 4
        else if TheoryEntails T V ∧ ¬ TheoryEntails V T then 3
        else if ¬ TheoryEntails T V ∧ TheoryEntails V T then 1
        else 2 := by rfl

/-! ### Binary Sequences and Infinite-Series Weightings -/

/-- The characteristic sequence `σ(T) = ⟨W^{{ψ_n}}(T)⟩` of `T`-provability along an enumeration
`ψ : ℕ → L.Sentence` (`def:sigma`, indexed from `0` corresponding to `n + 1 > 0`). -/
noncomputable def sigmaSeq (ψ : ℕ → L.Sentence) (T : L.Theory) (n : ℕ) : ℝ :=
  weightUpper ({ψ n} : L.Theory) T

lemma sigmaSeq_def (ψ : ℕ → L.Sentence) (T : L.Theory) (n : ℕ) :
    sigmaSeq ψ T n = weightUpper ({ψ n} : L.Theory) T := by rfl

@[simp]
lemma sigmaSeq_eq_one_iff {ψ : ℕ → L.Sentence} {T : L.Theory} {n : ℕ} :
    sigmaSeq ψ T n = 1 ↔ T.Provable (ψ n) := by
  simp [sigmaSeq]

@[simp]
lemma sigmaSeq_eq_zero_iff {ψ : ℕ → L.Sentence} {T : L.Theory} {n : ℕ} :
    sigmaSeq ψ T n = 0 ↔ ¬ T.Provable (ψ n) := by
  simp [sigmaSeq]

lemma sigmaSeq_zero_or_one (ψ : ℕ → L.Sentence) (T : L.Theory) (n : ℕ) :
    sigmaSeq ψ T n = 0 ∨ sigmaSeq ψ T n = 1 := by
  by_cases h : T.Provable (ψ n)
  · exact Or.inr (sigmaSeq_eq_one_iff.2 h)
  · exact Or.inl (sigmaSeq_eq_zero_iff.2 h)

/-- Coordinatewise ordering `ς ⊑ τ` on sequences (`def:sigma`). -/
def seqLe (s t : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, s n ≤ t n

lemma seqLe_def (s t : ℕ → ℝ) : seqLe s t = (∀ n : ℕ, s n ≤ t n) := by rfl

@[simp]
lemma seqLe_iff {s t : ℕ → ℝ} : seqLe s t ↔ ∀ n : ℕ, s n ≤ t n := Iff.rfl

/-- The binary series weighing `V(T) = ∑_{n ≥ 0} 2^{-(n+1)} W^{{ψ_n}}(T)` (`def:wdash`). -/
noncomputable def weightV (ψ : ℕ → L.Sentence) (T : L.Theory) : ℝ :=
  ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * sigmaSeq ψ T n

lemma weightV_def (ψ : ℕ → L.Sentence) (T : L.Theory) :
    weightV ψ T = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * sigmaSeq ψ T n := by rfl

/-- The two-value indicator `σ_n^{<a,b>}(T)` (`def:wab`): `b` if `T ⊢ ψ_n` and `a` otherwise. -/
noncomputable def sigmaAB (ψ : ℕ → L.Sentence) (a b : ℝ) (T : L.Theory) (n : ℕ) : ℝ :=
  by classical exact if T.Provable (ψ n) then b else a

lemma sigmaAB_def (ψ : ℕ → L.Sentence) (a b : ℝ) (T : L.Theory) (n : ℕ) :
    sigmaAB ψ a b T n = by classical exact if T.Provable (ψ n) then b else a := by rfl

lemma sigmaAB_of_provable {ψ : ℕ → L.Sentence} {a b : ℝ} {T : L.Theory} {n : ℕ}
    (h : T.Provable (ψ n)) : sigmaAB ψ a b T n = b := by
  classical rw [sigmaAB]; exact ite_eq_left_iff.2 fun h' ↦ absurd h h'

lemma sigmaAB_of_not_provable {ψ : ℕ → L.Sentence} {a b : ℝ} {T : L.Theory} {n : ℕ}
    (h : ¬ T.Provable (ψ n)) : sigmaAB ψ a b T n = a := by
  classical rw [sigmaAB]; exact ite_eq_right_iff.2 fun h' ↦ absurd h' h

/-- The generalized series weighing `V^{<a,b>}_α(T) = ∑_{n ≥ 0} α_n σ_n^{<a,b>}(T)`
(`def:wab`). -/
noncomputable def weightVAB (ψ : ℕ → L.Sentence) (a b : ℝ) (α : ℕ → ℝ) (T : L.Theory) : ℝ :=
  ∑' n : ℕ, α n * sigmaAB ψ a b T n

lemma weightVAB_def (ψ : ℕ → L.Sentence) (a b : ℝ) (α : ℕ → ℝ) (T : L.Theory) :
    weightVAB ψ a b α T = ∑' n : ℕ, α n * sigmaAB ψ a b T n := by rfl

end FirstOrder

end Papers.arxiv_2310_14807

end
