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

import Papers.arxiv_2312_16035.HyperClassical
import Papers.arxiv_2312_16035.PureConsequence

/-!
# Mixed Three-Valued Consequence `st`, Erratum 1 Repair, and Literature Schemes

Characterization of inferential classicality for mixed consequence `st`, Erratum 1 counterexamples
and repair for monotonic schemes, domain sharpness on `Unit`, concrete literature schemes (Weak
Kleene, Lisp, Cantwell, and a Boolean-normal falsity-collapsible witness), and the conditional
extension comparing `(cantwellScheme, cantwellCondOp)` vs `(strongKleeneScheme, cantwellCondOp)`.

## Main declarations

All declarations live in `Papers.arxiv_2312_16035`:

- **Erratum 1**: `constantBotScheme`, `constantTopScheme`, `isMonotonic_constantBotScheme`,
  `isMonotonic_constantTopScheme`, `not_classicalEntails_subset_st_constantBotScheme`,
  `not_classicalEntails_subset_st_constantTopScheme`, `not_lemma_monotonic_unrepaired`,
  `schemeEntails_st_of_classicalEntails_of_isMonotonic`.
- **`st` characterization**:
  `isInferentiallyClassical_st_of_isBooleanNormal_and_isMonotonic_or_isCollapsible`,
  `exists_schemeEntails_st_not_classicalEntails_of_not_isBooleanNormal`,
  `isBooleanNormal_of_isInferentiallyClassical_st`, `st_classical_three_cases`,
  `st_classical_three_cases_or`,
  `isBooleanNormal_and_isMonotonic_or_isCollapsible_of_isInferentiallyClassical_st`,
  `isInferentiallyClassical_st_iff`.
- **Unit sharpness**: `unitStCounterexampleScheme`,
  `unitStCounterexampleScheme_classical_unit_not_monotonic_or_collapsible`.
- **Literature schemes & conditionals**: `isInferentiallyClassical_st_weakKleeneScheme`,
  `isInferentiallyClassical_st_lispScheme`, `isInferentiallyClassical_tt_cantwellScheme`,
  `isInferentiallyClassical_st_cantwellScheme`, `falsityNormalScheme`,
  `isInferentiallyClassical_st_falsityNormalScheme`, `CondPropositionalFormula`,
  `CondPropositionalFormula.ofPropositionalFormula`, `evalCondBool`, `classicalCondEntails`,
  `evalCondScheme`, `condSchemeEntails`, `condSchemeEntails_tt_cantwell_iff_classicalCondEntails`,
  `condSchemeEntails_st_cantwell_of_classicalCondEntails`,
  `not_condInferentiallyClassical_st_cantwell`, `not_isCollapsible_strongKleene_cantwellCondOp`,
  `not_condClassical_strongKleene_cantwellCondOp`.

## Source correspondence

`revised_version.tex`:
- Literature schemes & Cantwell's tables (L539–L574, L728):
  `isInferentiallyClassical_st_weakKleeneScheme`, `isInferentiallyClassical_st_lispScheme`,
  `isInferentiallyClassical_tt_cantwellScheme`, `isInferentiallyClassical_st_cantwellScheme`,
  `CondPropositionalFormula`, `condSchemeEntails_tt_cantwell_iff_classicalCondEntails`,
  `not_isCollapsible_strongKleene_cantwellCondOp`, `not_condClassical_strongKleene_cantwellCondOp`.
- `\label{theorem:st}` (L668–L670): `isInferentiallyClassical_st_iff`.
- `\label{lemma:monotonic}` (L813–L860): `schemeEntails_st_of_classicalEntails_of_isMonotonic`.
- `\label{theorem:sufficient-conditions}` (L863–L869):
  `isInferentiallyClassical_st_of_isBooleanNormal_and_isMonotonic_or_isCollapsible`.
- `\label{lemma:normal}` (L876–L892):
  `exists_schemeEntails_st_not_classicalEntails_of_not_isBooleanNormal`,
  `isBooleanNormal_of_isInferentiallyClassical_st`.
- `\label{lemma:three-cases}` (L896–L999):
  `st_classical_three_cases`, `st_classical_three_cases_or`.
- `\label{theorem:necessary-conditions}` (L1002–L1011):
  `isBooleanNormal_and_isMonotonic_or_isCollapsible_of_isInferentiallyClassical_st`.

## Formalization Notes

Erratum 1 (`README.md#formalization-notes`): `\label{lemma:monotonic}` (L813–L815) omits Boolean
normality;
`constantBotScheme` and `constantTopScheme` are monotonic yet violate $\models_2 \subseteq
\models^{st}$ (`not_lemma_monotonic_unrepaired`), repaired by `X.IsBooleanNormal`
(`schemeEntails_st_of_classicalEntails_of_isMonotonic`). Adding `cantwellCondOp` to `cantwellScheme`
preserves `tt`-classicality (L728) and $\models_2 \subseteq \models^{st}$, but fails $\models^{st}
\subseteq \models_2$ when `P` is nonempty (`not_condInferentiallyClassical_st_cantwell`).
-/

@[expose] public section

universe u

namespace Papers.arxiv_2312_16035

open PaperLib PaperLib.ThreeValuedLogic

/-! ### Part 1: Erratum 1 Counterexamples and Repaired Monotonic Inclusion -/

/-- Constant-`.bot` three-valued valuation scheme: monotonic, not Boolean normal. -/
def constantBotScheme : ThreeValuedScheme := ⟨fun _ ↦ .bot, fun _ _ ↦ .bot, fun _ _ ↦ .bot⟩
theorem constantBotScheme_def :
    constantBotScheme = ⟨fun _ ↦ .bot, fun _ _ ↦ .bot, fun _ _ ↦ .bot⟩ := rfl
@[simp, grind =] lemma constantBotScheme_negOp (x : KleeneThreeChain) :
    constantBotScheme.negOp x = .bot := rfl
@[simp, grind =] lemma constantBotScheme_conjOp (x y : KleeneThreeChain) :
    constantBotScheme.conjOp x y = .bot := rfl
@[simp, grind =] lemma constantBotScheme_disjOp (x y : KleeneThreeChain) :
    constantBotScheme.disjOp x y = .bot := rfl

/-- Constant-`.top` three-valued valuation scheme: monotonic, not Boolean normal. -/
def constantTopScheme : ThreeValuedScheme := ⟨fun _ ↦ .top, fun _ _ ↦ .top, fun _ _ ↦ .top⟩
theorem constantTopScheme_def :
    constantTopScheme = ⟨fun _ ↦ .top, fun _ _ ↦ .top, fun _ _ ↦ .top⟩ := rfl
@[simp, grind =] lemma constantTopScheme_negOp (x : KleeneThreeChain) :
    constantTopScheme.negOp x = .top := rfl
@[simp, grind =] lemma constantTopScheme_conjOp (x y : KleeneThreeChain) :
    constantTopScheme.conjOp x y = .top := rfl
@[simp, grind =] lemma constantTopScheme_disjOp (x y : KleeneThreeChain) :
    constantTopScheme.disjOp x y = .top := rfl

/-- `constantBotScheme` is information-monotonic. -/
theorem isMonotonic_constantBotScheme : constantBotScheme.IsMonotonic := by decide
/-- `constantTopScheme` is information-monotonic. -/
theorem isMonotonic_constantTopScheme : constantTopScheme.IsMonotonic := by decide

/-- Counterexample on `constantBotScheme`: `∅ ⊨ {p, ¬p}` holds classically yet fails under
`st` for `constantBotScheme` whenever `P` is nonempty. -/
theorem not_classicalEntails_subset_st_constantBotScheme {P : Type*} [Nonempty P] :
    ∃ Γ Δ : Set (PropositionalFormula P),
      PropositionalFormula.classicalEntails Γ Δ ∧ ¬schemeEntails .st constantBotScheme Γ Δ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨∅, {.atom p, .neg (.atom p)}, ?_, ?_⟩
  · rw [PropositionalFormula.classicalEntails_iff]; intro v _
    cases hv : v p
    · exact ⟨.neg (.atom p), Set.mem_insert_of_mem _ rfl, by simp [hv]⟩
    · exact ⟨.atom p, Set.mem_insert _ _, by simp [hv]⟩
  · rw [schemeEntails_st_iff]; intro h
    obtain ⟨ψ, hψ, hdes⟩ := h (fun _ ↦ .bot) fun _ hm ↦ False.elim hm
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ'
    · exact KleeneThreeChain.not_isDesignated_bot hdes
    · rcases Set.mem_singleton_iff.mp hψ' with rfl; exact KleeneThreeChain.not_isDesignated_bot hdes

/-- Counterexample on `constantTopScheme`: `{p, ¬p} ⊨ ∅` holds classically yet fails under
`st` for `constantTopScheme` whenever `P` is nonempty. -/
theorem not_classicalEntails_subset_st_constantTopScheme {P : Type*} [Nonempty P] :
    ∃ Γ Δ : Set (PropositionalFormula P),
      PropositionalFormula.classicalEntails Γ Δ ∧ ¬schemeEntails .st constantTopScheme Γ Δ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨{.atom p, .neg (.atom p)}, ∅, ?_, ?_⟩
  · rw [PropositionalFormula.classicalEntails_iff]; intro v hv
    have hp := hv (.atom p) (Set.mem_insert _ _)
    have hnp := hv (.neg (.atom p)) (Set.mem_insert_of_mem _ rfl)
    simp only [PropositionalFormula.evalBool_atom, PropositionalFormula.evalBool_neg] at hp hnp
    simp [hp] at hnp
  · rw [schemeEntails_st_iff]; intro h
    obtain ⟨_, hmem, _⟩ := h (fun _ ↦ .top) fun φ hφ ↦ (Set.mem_insert_iff.mp hφ).elim
      (fun e ↦ e ▸ rfl) (fun e ↦ (Set.mem_singleton_iff.mp e) ▸ rfl)
    exact hmem

/-- Refutation of the unrepaired claim that monotonicity alone gives $\models_2 \subseteq
\models_{\mathbf{X}}^{st}$ whenever `P` is nonempty. -/
theorem not_lemma_monotonic_unrepaired {P : Type*} [Nonempty P] :
    ¬∀ X : ThreeValuedScheme, X.IsMonotonic →
      ∀ Γ Δ : Set (PropositionalFormula P),
        PropositionalFormula.classicalEntails Γ Δ → schemeEntails .st X Γ Δ := by
  intro h
  obtain ⟨Γ, Δ, hcl, hnst⟩ := not_classicalEntails_subset_st_constantBotScheme (P := P)
  exact hnst (h constantBotScheme isMonotonic_constantBotScheme Γ Δ hcl)

/-- Repaired monotonic inclusion for `st`: every Boolean-normal monotonic scheme validates all
classically valid sequents under `st`. -/
theorem schemeEntails_st_of_classicalEntails_of_isMonotonic {P : Type*}
    {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) (hm : X.IsMonotonic)
    {Γ Δ : Set (PropositionalFormula P)} (h : PropositionalFormula.classicalEntails Γ Δ) :
    schemeEntails .st X Γ Δ := by
  rw [schemeEntails_st_iff]; intro v hv
  let w : P → Bool := fun p ↦ KleeneThreeChain.collapser false (v p)
  have hinfo : ∀ φ : PropositionalFormula P,
      KleeneThreeChain.fittingLE (evalScheme X v φ) (KleeneThreeChain.fromBool (φ.evalBool w)) := by
    intro φ; rw [← evalScheme_fromBool hbn w φ]
    refine evalScheme_fittingLE_of_isMonotonic hm (fun p ↦ ?_) φ
    cases hvp : v p <;> simp [w, hvp, KleeneThreeChain.fittingLE_iff]
  obtain ⟨ψ, hψ, hw⟩ := (PropositionalFormula.classicalEntails_iff Γ Δ).mp h w fun φ hφ ↦ by
    have hi := hinfo φ; rw [hv φ hφ, KleeneThreeChain.top_fittingLE_iff] at hi
    cases hb : φ.evalBool w <;> simp_all
  have hi := hinfo ψ; rw [hw, KleeneThreeChain.fromBool_true, KleeneThreeChain.fittingLE_iff] at hi
  exact ⟨ψ, hψ, hi.elim (fun e ↦ e ▸ KleeneThreeChain.isDesignated_mid)
    (fun e ↦ e ▸ KleeneThreeChain.isDesignated_top)⟩

/-! ### Part 2: Sufficient and Necessary Conditions for `st` -/

/-- Every Boolean-normal scheme that is either monotonic or collapsible is inferentially classical
under `st`. -/
theorem isInferentiallyClassical_st_of_isBooleanNormal_and_isMonotonic_or_isCollapsible
    {P : Type*} {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal)
    (hmc : X.IsMonotonic ∨ X.IsCollapsible) : X.IsInferentiallyClassical .st P := by
  rw [ThreeValuedScheme.isInferentiallyClassical_iff]; intro Γ Δ
  refine ⟨classicalEntails_of_schemeEntails_of_isBooleanNormal (Or.inr (Or.inr rfl)) hbn, ?_⟩
  rcases hmc with hm | hc
  · exact schemeEntails_st_of_classicalEntails_of_isMonotonic hbn hm
  · rcases (ThreeValuedScheme.isCollapsible_iff X).mp hc with htc | hfc
    · exact schemeEntails_of_classicalEntails_of_isTruthCollapsible (Or.inr rfl) htc
    · exact schemeEntails_of_classicalEntails_of_isFalsityCollapsible (Or.inr rfl) hfc

private lemma normal_failure_left_atom {P : Type*} (X : ThreeValuedScheme) (p : P)
    (ψ : PropositionalFormula P)
    (hne : ∀ v : P → KleeneThreeChain, v p = .top → evalScheme X v ψ ≠ .bot)
    (hbot : ψ.evalBool (fun _ ↦ true) = false) :
    ∃ Γ Δ : Set (PropositionalFormula P),
      schemeEntails .st X Γ Δ ∧ ¬PropositionalFormula.classicalEntails Γ Δ := by
  refine ⟨{.atom p}, {ψ}, ?_, ?_⟩
  · rw [schemeEntails_st_iff]; intro v hv
    exact ⟨ψ, rfl, (KleeneThreeChain.isDesignated_iff_ne_bot _).mpr (hne v (hv (.atom p) rfl))⟩
  · rw [PropositionalFormula.classicalEntails_iff]; intro hcl
    obtain ⟨γ, hγ, hval⟩ := hcl (fun _ ↦ true) fun φ hφ ↦ (Set.mem_singleton_iff.mp hφ) ▸ rfl
    rcases Set.mem_singleton_iff.mp hγ with rfl; rw [hbot] at hval; cases hval

private lemma normal_failure_right_atom {P : Type*} (X : ThreeValuedScheme) (p : P)
    (φ : PropositionalFormula P)
    (hne : ∀ v : P → KleeneThreeChain, evalScheme X v φ = .top → v p ≠ .bot)
    (htrue : φ.evalBool (fun _ ↦ false) = true) :
    ∃ Γ Δ : Set (PropositionalFormula P),
      schemeEntails .st X Γ Δ ∧ ¬PropositionalFormula.classicalEntails Γ Δ := by
  refine ⟨{φ}, {.atom p}, ?_, ?_⟩
  · rw [schemeEntails_st_iff]; intro v hv
    exact ⟨.atom p, rfl, (KleeneThreeChain.isDesignated_iff_ne_bot _).mpr (hne v (hv φ rfl))⟩
  · rw [PropositionalFormula.classicalEntails_iff]; intro hcl
    obtain ⟨γ, hγ, hval⟩ := hcl (fun _ ↦ false) fun χ hχ ↦ (Set.mem_singleton_iff.mp hχ) ▸ htrue
    rcases Set.mem_singleton_iff.mp hγ with rfl; simp at hval

/-- Any scheme failing Boolean normality validates some classically invalid sequent under `st`
whenever `P` is nonempty (covering all ten Boolean-normality conditions, including asymmetric
conjunction and disjunction entries). -/
theorem exists_schemeEntails_st_not_classicalEntails_of_not_isBooleanNormal {P : Type*}
    [Nonempty P] {X : ThreeValuedScheme} (hnb : ¬X.IsBooleanNormal) :
    ∃ Γ Δ : Set (PropositionalFormula P),
      schemeEntails .st X Γ Δ ∧ ¬PropositionalFormula.classicalEntails Γ Δ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  by_cases hn1 : X.negOp .top = .bot; swap
  · exact normal_failure_left_atom X p (.neg (.atom p))
      (fun v hv ↦ by rw [evalScheme_neg, evalScheme_atom, hv]; exact hn1) (by simp)
  by_cases hn0 : X.negOp .bot = .top; swap
  · exact normal_failure_right_atom X p (.neg (.atom p))
      (fun v hv hb ↦ by rw [evalScheme_neg, evalScheme_atom, hb] at hv; exact hn0 hv) (by simp)
  by_cases hc11 : X.conjOp .top .top = .top; swap
  · exact normal_failure_right_atom X p (.conj (.neg (.atom p)) (.neg (.atom p))) (fun v hv hb ↦ by
      rw [evalScheme_conj, evalScheme_neg, evalScheme_atom, hb, hn0] at hv; exact hc11 hv)
      (by simp)
  by_cases hc10 : X.conjOp .top .bot = .bot; swap
  · exact normal_failure_left_atom X p (.conj (.atom p) (.neg (.atom p))) (fun v hv ↦ by
      rw [evalScheme_conj, evalScheme_neg, evalScheme_atom, hv, hn1]; exact hc10) (by simp)
  by_cases hc01 : X.conjOp .bot .top = .bot; swap
  · exact normal_failure_left_atom X p (.conj (.neg (.atom p)) (.atom p)) (fun v hv ↦ by
      rw [evalScheme_conj, evalScheme_neg, evalScheme_atom, hv, hn1]; exact hc01) (by simp)
  by_cases hc00 : X.conjOp .bot .bot = .bot; swap
  · exact normal_failure_left_atom X p (.conj (.neg (.atom p)) (.neg (.atom p))) (fun v hv ↦ by
      rw [evalScheme_conj, evalScheme_neg, evalScheme_atom, hv, hn1]; exact hc00) (by simp)
  by_cases hd11 : X.disjOp .top .top = .top; swap
  · exact normal_failure_right_atom X p (.disj (.neg (.atom p)) (.neg (.atom p))) (fun v hv hb ↦ by
      rw [evalScheme_disj, evalScheme_neg, evalScheme_atom, hb, hn0] at hv; exact hd11 hv)
      (by simp)
  by_cases hd10 : X.disjOp .top .bot = .top; swap
  · exact normal_failure_right_atom X p (.disj (.neg (.atom p)) (.atom p)) (fun v hv hb ↦ by
      rw [evalScheme_disj, evalScheme_neg, evalScheme_atom, hb, hn0] at hv; exact hd10 hv)
      (by simp)
  by_cases hd01 : X.disjOp .bot .top = .top; swap
  · exact normal_failure_right_atom X p (.disj (.atom p) (.neg (.atom p))) (fun v hv hb ↦ by
      rw [evalScheme_disj, evalScheme_neg, evalScheme_atom, hb, hn0] at hv; exact hd01 hv)
      (by simp)
  by_cases hd00 : X.disjOp .bot .bot = .bot; swap
  · exact normal_failure_left_atom X p (.disj (.neg (.atom p)) (.neg (.atom p))) (fun v hv ↦ by
      rw [evalScheme_disj, evalScheme_neg, evalScheme_atom, hv, hn1]; exact hd00) (by simp)
  exfalso; apply hnb
  rw [ThreeValuedScheme.isBooleanNormal_iff, KleeneThreeChain.isBooleanNormalUnary_iff,
    KleeneThreeChain.isBooleanNormalBinary_iff, KleeneThreeChain.isBooleanNormalBinary_iff]
  exact ⟨fun b ↦ by cases b <;> simp [hn1, hn0],
    fun a b ↦ by cases a <;> cases b <;> simp [hc11, hc10, hc01, hc00],
    fun a b ↦ by cases a <;> cases b <;> simp [hd11, hd10, hd01, hd00]⟩

/-- Every scheme that is inferentially classical under `st` over a nonempty atom type is Boolean
normal. -/
theorem isBooleanNormal_of_isInferentiallyClassical_st {P : Type*} [Nonempty P]
    {X : ThreeValuedScheme} (hX : X.IsInferentiallyClassical .st P) : X.IsBooleanNormal := by
  by_contra hnb
  obtain ⟨Γ, Δ, hst, hncl⟩ :=
    exists_schemeEntails_st_not_classicalEntails_of_not_isBooleanNormal (P := P) hnb
  exact hncl (((ThreeValuedScheme.isInferentiallyClassical_iff .st P X).mp hX Γ Δ).mp hst)

private lemma booleanNormal_cells {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) :
    (X.negOp .top = .bot ∧ X.negOp .bot = .top) ∧
    (X.conjOp .top .top = .top ∧ X.conjOp .top .bot = .bot ∧
      X.conjOp .bot .top = .bot ∧ X.conjOp .bot .bot = .bot) ∧
    (X.disjOp .top .top = .top ∧ X.disjOp .top .bot = .top ∧
      X.disjOp .bot .top = .top ∧ X.disjOp .bot .bot = .bot) := by
  have hb := (ThreeValuedScheme.isBooleanNormal_iff X).mp hbn
  exact ⟨⟨by simpa using hb.1 true, by simpa using hb.1 false⟩,
    ⟨by simpa using hb.2.1 true true, by simpa using hb.2.1 true false,
     by simpa using hb.2.1 false true, by simpa using hb.2.1 false false⟩,
    ⟨by simpa using hb.2.2 true true, by simpa using hb.2.2 true false,
     by simpa using hb.2.2 false true, by simpa using hb.2.2 false false⟩⟩

private lemma or_top_mid_of_ne_bot {x : KleeneThreeChain} (hx : x ≠ .bot) :
    x = .top ∨ x = .mid := by cases x <;> simp_all
private lemma or_mid_bot_of_ne_top {x : KleeneThreeChain} (hx : x ≠ .top) :
    x = .mid ∨ x = .bot := by cases x <;> simp_all
private lemma eq_mid_of_ne_bot_of_ne_top {x : KleeneThreeChain} (hb : x ≠ .bot) (ht : x ≠ .top) :
    x = .mid := by cases x <;> simp_all
private lemma eq_top_of_ne_bot_of_ne_mid {x : KleeneThreeChain} (hb : x ≠ .bot) (hm : x ≠ .mid) :
    x = .top := by cases x <;> simp_all
private lemma eq_bot_of_ne_mid_of_ne_top {x : KleeneThreeChain} (hm : x ≠ .mid) (ht : x ≠ .top) :
    x = .bot := by cases x <;> simp_all

private lemma countermodel_01 {P : Type*} {X : ThreeValuedScheme}
    (hX : X.IsInferentiallyClassical .st P) (ψ : PropositionalFormula P)
    (hcl : ∀ w : P → Bool, ψ.evalBool w = true)
    (v : P → KleeneThreeChain) (hψ : evalScheme X v ψ = .bot) : False := by
  have hcl' : PropositionalFormula.classicalEntails ∅ {ψ} := by
    rw [PropositionalFormula.classicalEntails_iff]; exact fun w _ ↦ ⟨ψ, rfl, hcl w⟩
  obtain ⟨γ, hγ, hdes⟩ := ((ThreeValuedScheme.isInferentiallyClassical_iff .st P X).mp hX ∅ {ψ}).mpr
    hcl' v (fun _ hm ↦ False.elim hm)
  rcases Set.mem_singleton_iff.mp hγ with rfl
  rw [hψ] at hdes; exact KleeneThreeChain.not_isDesignated_bot hdes

private lemma countermodel_11 {P : Type*} {X : ThreeValuedScheme}
    (hX : X.IsInferentiallyClassical .st P) (φ ψ : PropositionalFormula P)
    (hcl : ∀ w : P → Bool, φ.evalBool w = true → ψ.evalBool w = true)
    (v : P → KleeneThreeChain) (hφ : evalScheme X v φ = .top)
    (hψ : evalScheme X v ψ = .bot) : False := by
  have hcl' : PropositionalFormula.classicalEntails {φ} {ψ} := by
    rw [PropositionalFormula.classicalEntails_iff]; exact fun w hw ↦ ⟨ψ, rfl, hcl w (hw φ rfl)⟩
  obtain ⟨γ, hγ, hdes⟩ :=
    ((ThreeValuedScheme.isInferentiallyClassical_iff .st P X).mp hX {φ} {ψ}).mpr hcl' v
      fun χ hχ ↦ (Set.mem_singleton_iff.mp hχ) ▸ hφ
  rcases Set.mem_singleton_iff.mp hγ with rfl
  rw [hψ] at hdes; exact KleeneThreeChain.not_isDesignated_bot hdes

private lemma countermodel_21 {P : Type*} {X : ThreeValuedScheme}
    (hX : X.IsInferentiallyClassical .st P) (φ₁ φ₂ ψ : PropositionalFormula P)
    (hcl : ∀ w : P → Bool, φ₁.evalBool w = true → φ₂.evalBool w = true → ψ.evalBool w = true)
    (v : P → KleeneThreeChain) (hφ₁ : evalScheme X v φ₁ = .top)
    (hφ₂ : evalScheme X v φ₂ = .top) (hψ : evalScheme X v ψ = .bot) : False := by
  have hcl' : PropositionalFormula.classicalEntails {φ₁, φ₂} {ψ} := by
    rw [PropositionalFormula.classicalEntails_iff]; exact fun w hw ↦
      ⟨ψ, rfl, hcl w (hw φ₁ (Set.mem_insert _ _)) (hw φ₂ (Set.mem_insert_of_mem _ rfl))⟩
  obtain ⟨γ, hγ, hdes⟩ :=
    ((ThreeValuedScheme.isInferentiallyClassical_iff .st P X).mp hX {φ₁, φ₂} {ψ}).mpr hcl' v
      fun χ hχ ↦ (Set.mem_insert_iff.mp hχ).elim
        (fun e ↦ e ▸ hφ₁) (fun e ↦ (Set.mem_singleton_iff.mp e) ▸ hφ₂)
  rcases Set.mem_singleton_iff.mp hγ with rfl
  rw [hψ] at hdes; exact KleeneThreeChain.not_isDesignated_bot hdes

private noncomputable def twoVal {P : Type*} (p q : P) (a b : KleeneThreeChain) :
    P → KleeneThreeChain := by
  classical exact fun r ↦ if r = p then a else if r = q then b else .bot

private lemma twoVal_fst {P : Type*} (p q : P) (a b : KleeneThreeChain) :
    twoVal p q a b p = a := by classical simp [twoVal]
private lemma twoVal_snd {P : Type*} {p q : P} (hne : p ≠ q)
    (a b : KleeneThreeChain) : twoVal p q a b q = b := by classical simp [twoVal, hne.symm]

private lemma conj_mid_bot_ne_top_of_st {P : Type*} {X : ThreeValuedScheme}
    (hX : X.IsInferentiallyClassical .st P) {p q : P} (hne : p ≠ q) :
    X.conjOp .mid .bot ≠ .top ∧ X.conjOp .bot .mid ≠ .top :=
  ⟨fun h ↦ countermodel_11 hX (.conj (.atom p) (.atom q)) (.atom q)
     (fun w hw ↦ by cases w p <;> cases w q <;> simp_all) (twoVal p q .mid .bot)
     (by simp [twoVal_fst, twoVal_snd hne, h]) (by simp [twoVal_snd hne]),
   fun h ↦ countermodel_11 hX (.conj (.atom q) (.atom p)) (.atom q)
     (fun w hw ↦ by cases w p <;> cases w q <;> simp_all) (twoVal p q .mid .bot)
     (by simp [twoVal_fst, twoVal_snd hne, h]) (by simp [twoVal_snd hne])⟩

private lemma disj_top_mid_ne_bot_of_st {P : Type*} {X : ThreeValuedScheme}
    (hX : X.IsInferentiallyClassical .st P) {p q : P} (hne : p ≠ q) :
    X.disjOp .top .mid ≠ .bot ∧ X.disjOp .mid .top ≠ .bot :=
  ⟨fun h ↦ countermodel_11 hX (.atom p) (.disj (.atom p) (.atom q)) (fun w hw ↦ by simp [hw])
     (twoVal p q .top .mid) (by simp [twoVal_fst]) (by simp [twoVal_fst, twoVal_snd hne, h]),
   fun h ↦ countermodel_11 hX (.atom p) (.disj (.atom q) (.atom p)) (fun w hw ↦ by simp [hw])
     (twoVal p q .top .mid) (by simp [twoVal_fst]) (by simp [twoVal_fst, twoVal_snd hne, h])⟩

private lemma st_case_mid_monotonic {P : Type*} [Nontrivial P] {X : ThreeValuedScheme}
    (hX : X.IsInferentiallyClassical .st P) (hbn : X.IsBooleanNormal)
    (hmid : X.negOp .mid = .mid) : X.IsMonotonic := by
  obtain ⟨p, q, hne⟩ := exists_pair_ne P
  obtain ⟨⟨hn1, hn0⟩, ⟨hc11, hc10, hc01, hc00⟩, ⟨hd11, hd10, hd01, hd00⟩⟩ :=
    booleanNormal_cells hbn
  obtain ⟨hcm0_nt, hc0m_nt⟩ := conj_mid_bot_ne_top_of_st hX hne
  obtain ⟨hd1m_nb, hdm1_nb⟩ := disj_top_mid_ne_bot_of_st hX hne
  have hcmm : X.conjOp .mid .mid = .mid := eq_mid_of_ne_bot_of_ne_top
    (fun h ↦ countermodel_11 hX (.neg (.conj (.neg (.atom p)) (.neg (.atom p))))
      (.conj (.atom p) (.atom p)) (fun w hw ↦ by cases hwp : w p <;> simp_all)
      (fun _ ↦ .mid) (by simp [hmid, h, hn0]) (by simp [h]))
    (fun h ↦ countermodel_11 hX (.conj (.atom p) (.neg (.atom p))) (.atom q)
      (fun w hw ↦ by simp at hw) (twoVal p q .mid .bot) (by simp [twoVal_fst, hmid, h])
      (by simp [twoVal_snd hne]))
  have hcm1 : X.conjOp .mid .top = .mid := eq_mid_of_ne_bot_of_ne_top
    (fun h ↦ countermodel_11 hX (.atom p)
      (.conj (.neg (.conj (.atom q) (.neg (.atom q)))) (.atom p))
      (fun w hw ↦ by simp [hw]) (twoVal p q .top .mid) (by simp [twoVal_fst])
      (by simp [twoVal_fst, twoVal_snd hne, hmid, hcmm, h]))
    (fun h ↦ countermodel_11 hX (.conj (.conj (.atom p) (.neg (.atom p))) (.atom q))
      (.neg (.atom q)) (fun w hw ↦ by simp at hw) (twoVal p q .mid .top)
      (by simp [twoVal_fst, twoVal_snd hne, hmid, hcmm, h]) (by simp [twoVal_snd hne, hn1]))
  have hc1m : X.conjOp .top .mid = .mid := eq_mid_of_ne_bot_of_ne_top
    (fun h ↦ countermodel_11 hX (.atom p)
      (.conj (.atom p) (.neg (.conj (.atom q) (.neg (.atom q)))))
      (fun w hw ↦ by simp [hw]) (twoVal p q .top .mid) (by simp [twoVal_fst])
      (by simp [twoVal_fst, twoVal_snd hne, hmid, hcmm, h]))
    (fun h ↦ countermodel_11 hX (.conj (.atom q) (.conj (.atom p) (.neg (.atom p))))
      (.neg (.atom q)) (fun w hw ↦ by simp at hw) (twoVal p q .mid .top)
      (by simp [twoVal_fst, twoVal_snd hne, hmid, hcmm, h]) (by simp [twoVal_snd hne, hn1]))
  have hdmm : X.disjOp .mid .mid = .mid := eq_mid_of_ne_bot_of_ne_top
    (fun h ↦ countermodel_01 hX (.disj (.atom p) (.neg (.atom p)))
      (fun w ↦ by cases hwp : w p <;> simp [hwp]) (fun _ ↦ .mid) (by simp [hmid, h]))
    (fun h ↦ countermodel_11 hX (.disj (.atom p) (.atom p))
      (.neg (.disj (.neg (.atom p)) (.neg (.atom p)))) (fun w hw ↦ by cases hwp : w p <;> simp_all)
      (fun _ ↦ .mid) (by simp [h]) (by simp [hmid, h, hn1]))
  have hdm0 : X.disjOp .mid .bot = .mid := eq_mid_of_ne_bot_of_ne_top
    (fun h ↦ countermodel_01 hX (.disj (.disj (.atom p) (.neg (.atom p))) (.atom q))
      (fun w ↦ by cases hwp : w p <;> simp [hwp]) (twoVal p q .mid .bot)
      (by simp [twoVal_fst, twoVal_snd hne, hmid, hdmm, h]))
    (fun h ↦ countermodel_11 hX (.disj (.neg (.disj (.atom p) (.neg (.atom p)))) (.atom q))
      (.atom q) (fun w hw ↦ by cases hwp : w p <;> simp_all) (twoVal p q .mid .bot)
      (by simp [twoVal_fst, twoVal_snd hne, hmid, hdmm, h]) (by simp [twoVal_snd hne]))
  have hd0m : X.disjOp .bot .mid = .mid := eq_mid_of_ne_bot_of_ne_top
    (fun h ↦ countermodel_01 hX (.disj (.atom q) (.disj (.atom p) (.neg (.atom p))))
      (fun w ↦ by cases hwp : w p <;> simp [hwp]) (twoVal p q .mid .bot)
      (by simp [twoVal_fst, twoVal_snd hne, hmid, hdmm, h]))
    (fun h ↦ countermodel_11 hX (.disj (.atom q) (.neg (.disj (.atom p) (.neg (.atom p)))))
      (.atom q) (fun w hw ↦ by cases hwp : w p <;> simp_all) (twoVal p q .mid .bot)
      (by simp [twoVal_fst, twoVal_snd hne, hmid, hdmm, h]) (by simp [twoVal_snd hne]))
  exact ((isBooleanNormal_and_isMonotonic_iff_cells X).mpr
    ⟨⟨hn1, hmid, hn0⟩, ⟨hc11, hc1m, hc10, hcm1, hcmm, or_mid_bot_of_ne_top hcm0_nt,
       hc01, or_mid_bot_of_ne_top hc0m_nt, hc00⟩,
     ⟨hd11, or_top_mid_of_ne_bot hd1m_nb, hd10, or_top_mid_of_ne_bot hdm1_nb,
       hdmm, hdm0, hd01, hd0m, hd00⟩⟩).2

private lemma st_case_bot_truthCollapsible {P : Type*} [Nontrivial P] {X : ThreeValuedScheme}
    (hX : X.IsInferentiallyClassical .st P) (hbn : X.IsBooleanNormal)
    (hmid : X.negOp .mid = .bot) : X.IsTruthCollapsible := by
  obtain ⟨p, q, hne⟩ := exists_pair_ne P
  obtain ⟨⟨hn1, hn0⟩, ⟨hc11, hc10, hc01, hc00⟩, ⟨hd11, hd10, hd01, hd00⟩⟩ :=
    booleanNormal_cells hbn
  obtain ⟨hd1m_nb, hdm1_nb⟩ := disj_top_mid_ne_bot_of_st hX hne
  have hcm0 : X.conjOp .mid .bot = .bot := eq_bot_of_ne_mid_of_ne_top
    (fun h ↦ countermodel_01 hX (.neg (.conj (.atom p) (.neg (.atom p))))
      (fun w ↦ by cases hwp : w p <;> simp [hwp]) (fun _ ↦ .mid) (by simp [hmid, h]))
    (fun h ↦ countermodel_11 hX (.conj (.atom p) (.neg (.atom p))) (.atom q)
      (fun w hw ↦ by simp at hw) (twoVal p q .mid .bot)
      (by simp [twoVal_fst, hmid, h]) (by simp [twoVal_snd hne]))
  have hc0m : X.conjOp .bot .mid = .bot := eq_bot_of_ne_mid_of_ne_top
    (fun h ↦ countermodel_01 hX (.neg (.conj (.neg (.atom p)) (.atom p)))
      (fun w ↦ by cases hwp : w p <;> simp [hwp]) (fun _ ↦ .mid) (by simp [hmid, h]))
    (fun h ↦ countermodel_11 hX (.conj (.neg (.atom p)) (.atom p)) (.atom q)
      (fun w hw ↦ by simp at hw) (twoVal p q .mid .bot)
      (by simp [twoVal_fst, hmid, h]) (by simp [twoVal_snd hne]))
  refine ((isBooleanNormal_and_isTruthCollapsible_iff_cells X).mpr ⟨⟨hn1, hmid, hn0⟩,
    ⟨hc11, or_top_mid_of_ne_bot fun h ↦ countermodel_21 hX (.neg (.conj (.atom p) (.atom q)))
       (.atom p) (.neg (.atom q)) (fun w h1 h2 ↦ by simp_all) (twoVal p q .top .mid)
       (by simp [twoVal_fst, twoVal_snd hne, h, hn0]) (by simp [twoVal_fst])
       (by simp [twoVal_snd hne, hmid]),
     hc10, or_top_mid_of_ne_bot fun h ↦ countermodel_21 hX (.neg (.conj (.atom q) (.atom p)))
       (.atom p) (.neg (.atom q)) (fun w h1 h2 ↦ by simp_all) (twoVal p q .top .mid)
       (by simp [twoVal_fst, twoVal_snd hne, h, hn0]) (by simp [twoVal_fst])
       (by simp [twoVal_snd hne, hmid]),
     or_top_mid_of_ne_bot fun h ↦ countermodel_11 hX (.neg (.neg (.atom p)))
       (.conj (.atom p) (.atom p)) (fun w hw ↦ by simp_all) (fun _ ↦ .mid)
       (by simp [hmid, hn0]) (by simp [h]), hcm0, hc01, hc0m, hc00⟩,
    ⟨hd11, or_top_mid_of_ne_bot hd1m_nb, hd10, or_top_mid_of_ne_bot hdm1_nb,
     or_top_mid_of_ne_bot fun h ↦ countermodel_11 hX (.neg (.neg (.atom p)))
       (.disj (.atom p) (.atom p)) (fun w hw ↦ by simp_all) (fun _ ↦ .mid)
       (by simp [hmid, hn0]) (by simp [h]),
     or_top_mid_of_ne_bot fun h ↦ countermodel_01 hX (.disj (.atom p) (.neg (.atom p)))
       (fun w ↦ by cases hwp : w p <;> simp [hwp]) (fun _ ↦ .mid) (by simp [hmid, h]),
     hd01,
     or_top_mid_of_ne_bot fun h ↦ countermodel_01 hX (.disj (.neg (.atom p)) (.atom p))
       (fun w ↦ by cases hwp : w p <;> simp [hwp]) (fun _ ↦ .mid) (by simp [hmid, h]),
     hd00⟩⟩).2

private lemma st_case_top_falsityCollapsible {P : Type*} [Nontrivial P] {X : ThreeValuedScheme}
    (hX : X.IsInferentiallyClassical .st P) (hbn : X.IsBooleanNormal)
    (hmid : X.negOp .mid = .top) : X.IsFalsityCollapsible := by
  obtain ⟨p, q, hne⟩ := exists_pair_ne P
  obtain ⟨⟨hn1, hn0⟩, ⟨hc11, hc10, hc01, hc00⟩, ⟨hd11, hd10, hd01, hd00⟩⟩ :=
    booleanNormal_cells hbn
  obtain ⟨hcm0_nt, hc0m_nt⟩ := conj_mid_bot_ne_top_of_st hX hne
  obtain ⟨hd1m_nb, hdm1_nb⟩ := disj_top_mid_ne_bot_of_st hX hne
  have hd1m : X.disjOp .top .mid = .top := eq_top_of_ne_bot_of_ne_mid hd1m_nb
    (fun h ↦ countermodel_21 hX (.neg (.disj (.atom p) (.atom q))) (.atom p)
      (.neg (.neg (.atom q))) (fun w h1 h2 ↦ by simp_all) (twoVal p q .top .mid)
      (by simp [twoVal_fst, twoVal_snd hne, h, hmid]) (by simp [twoVal_fst])
      (by simp [twoVal_snd hne, hmid, hn1]))
  have hdm1 : X.disjOp .mid .top = .top := eq_top_of_ne_bot_of_ne_mid hdm1_nb
    (fun h ↦ countermodel_21 hX (.neg (.disj (.atom q) (.atom p))) (.atom p)
      (.neg (.neg (.atom q))) (fun w h1 h2 ↦ by simp_all) (twoVal p q .top .mid)
      (by simp [twoVal_fst, twoVal_snd hne, h, hmid]) (by simp [twoVal_fst])
      (by simp [twoVal_snd hne, hmid, hn1]))
  refine ((isBooleanNormal_and_isFalsityCollapsible_iff_cells X).mpr ⟨⟨hn1, hmid, hn0⟩,
    ⟨hc11, or_mid_bot_of_ne_top fun h ↦ countermodel_11 hX (.conj (.atom p) (.atom q))
       (.neg (.neg (.atom q))) (fun w hw ↦ by simp_all) (twoVal p q .top .mid)
       (by simp [twoVal_fst, twoVal_snd hne, h]) (by simp [twoVal_snd hne, hmid, hn1]),
     hc10, or_mid_bot_of_ne_top fun h ↦ countermodel_11 hX (.conj (.atom q) (.atom p))
       (.neg (.neg (.atom q))) (fun w hw ↦ by simp_all) (twoVal p q .top .mid)
       (by simp [twoVal_fst, twoVal_snd hne, h]) (by simp [twoVal_snd hne, hmid, hn1]),
     or_mid_bot_of_ne_top fun h ↦ countermodel_11 hX (.conj (.atom p) (.atom p))
       (.neg (.neg (.atom p))) (fun w hw ↦ by simp_all) (fun _ ↦ .mid)
       (by simp [h]) (by simp [hmid, hn1]),
     or_mid_bot_of_ne_top hcm0_nt, hc01, or_mid_bot_of_ne_top hc0m_nt, hc00⟩,
    ⟨hd11, hd1m, hd10, hdm1,
     or_mid_bot_of_ne_top fun h ↦ countermodel_11 hX (.disj (.atom p) (.atom p))
       (.neg (.neg (.atom p))) (fun w hw ↦ by simp_all) (fun _ ↦ .mid)
       (by simp [h]) (by simp [hmid, hn1]),
     or_mid_bot_of_ne_top fun h ↦ countermodel_11 hX (.disj (.atom p) (.neg (.neg (.atom p))))
       (.neg (.neg (.atom p))) (fun w hw ↦ by cases hwp : w p <;> simp_all)
       (fun _ ↦ .mid) (by simp [hmid, hn1, h]) (by simp [hmid, hn1]),
     hd01,
     or_mid_bot_of_ne_top fun h ↦ countermodel_11 hX (.disj (.neg (.neg (.atom p))) (.atom p))
       (.neg (.neg (.atom p))) (fun w hw ↦ by cases hwp : w p <;> simp_all)
       (fun _ ↦ .mid) (by simp [hmid, hn1, h]) (by simp [hmid, hn1]),
     hd00⟩⟩).2

/-- Three-case necessity lemma for `st` over a nontrivial atom type `P`: any `st`-classical
scheme is Boolean normal, and the value of `X.negOp .mid` forces monotonicity,
truth-collapsibility, or falsity-collapsibility. -/
theorem st_classical_three_cases {P : Type*} [Nontrivial P] {X : ThreeValuedScheme}
    (hX : X.IsInferentiallyClassical .st P) :
    X.IsBooleanNormal ∧
      ((X.negOp .mid = .mid → X.IsMonotonic) ∧
       (X.negOp .mid = .bot → X.IsTruthCollapsible) ∧
       (X.negOp .mid = .top → X.IsFalsityCollapsible)) := by
  have hbn := isBooleanNormal_of_isInferentiallyClassical_st hX
  exact ⟨hbn, st_case_mid_monotonic hX hbn, st_case_bot_truthCollapsible hX hbn,
    st_case_top_falsityCollapsible hX hbn⟩

/-- Disjunctive three-case corollary for `st` over a nontrivial atom type `P`. -/
theorem st_classical_three_cases_or {P : Type*} [Nontrivial P] {X : ThreeValuedScheme}
    (hX : X.IsInferentiallyClassical .st P) :
    X.IsBooleanNormal ∧ (X.IsMonotonic ∨ X.IsTruthCollapsible ∨ X.IsFalsityCollapsible) := by
  obtain ⟨hbn, hm, ht, hf⟩ := st_classical_three_cases hX
  refine ⟨hbn, ?_⟩
  cases hmid : X.negOp .mid
  · exact Or.inr (Or.inl (ht hmid))
  · exact Or.inl (hm hmid)
  · exact Or.inr (Or.inr (hf hmid))

/-- Necessary conditions for `st`-classicality over a nontrivial atom type `P`. -/
theorem isBooleanNormal_and_isMonotonic_or_isCollapsible_of_isInferentiallyClassical_st
    {P : Type*} [Nontrivial P] {X : ThreeValuedScheme} (hX : X.IsInferentiallyClassical .st P) :
    X.IsBooleanNormal ∧ (X.IsMonotonic ∨ X.IsCollapsible) := by
  obtain ⟨hbn, h⟩ := st_classical_three_cases_or hX
  exact ⟨hbn, h.elim Or.inl fun hc ↦ Or.inr ((ThreeValuedScheme.isCollapsible_iff X).mpr hc)⟩

/-- Full characterization of inferential classicality for `st` over any nontrivial atom type `P`:
a valuation scheme yields classical consequence under `st` if and only if it is Boolean normal
and either monotonic or collapsible. -/
theorem isInferentiallyClassical_st_iff {P : Type*} [Nontrivial P] (X : ThreeValuedScheme) :
    X.IsInferentiallyClassical .st P ↔ X.IsBooleanNormal ∧ (X.IsMonotonic ∨ X.IsCollapsible) :=
  ⟨isBooleanNormal_and_isMonotonic_or_isCollapsible_of_isInferentiallyClassical_st,
   fun ⟨hbn, hmc⟩ ↦
     isInferentiallyClassical_st_of_isBooleanNormal_and_isMonotonic_or_isCollapsible hbn hmc⟩

/-! ### Part 3: Domain Sharpness on `Unit` -/

/-- Boolean-normal scheme agreeing with Strong Kleene everywhere except `.top ∧ .mid = .bot`. Over
`Unit`, it is `st`-classical despite being neither monotonic nor collapsible. -/
def unitStCounterexampleScheme : ThreeValuedScheme :=
  ⟨KleeneThreeChain.inv, fun x y ↦ if x = .top ∧ y = .mid then .bot else x ⊓ y, (· ⊔ ·)⟩
theorem unitStCounterexampleScheme_def :
    unitStCounterexampleScheme = ⟨KleeneThreeChain.inv,
      fun x y ↦ if x = .top ∧ y = .mid then .bot else x ⊓ y, (· ⊔ ·)⟩ := rfl
@[simp, grind =] lemma unitStCounterexampleScheme_negOp (x : KleeneThreeChain) :
    unitStCounterexampleScheme.negOp x = KleeneThreeChain.inv x := rfl
@[simp, grind =] lemma unitStCounterexampleScheme_conjOp (x y : KleeneThreeChain) :
    unitStCounterexampleScheme.conjOp x y = if x = .top ∧ y = .mid then .bot else x ⊓ y := rfl
@[simp, grind =] lemma unitStCounterexampleScheme_disjOp (x y : KleeneThreeChain) :
    unitStCounterexampleScheme.disjOp x y = x ⊔ y := rfl

private lemma evalScheme_unitSt_const_mid (φ : PropositionalFormula Unit) :
    evalScheme unitStCounterexampleScheme (fun _ ↦ .mid) φ = .mid := by
  induction φ <;> simp_all

private lemma unitSt_fromBool_branch {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal)
    {Γ Δ : Set (PropositionalFormula Unit)} (hcl : PropositionalFormula.classicalEntails Γ Δ)
    {v : Unit → KleeneThreeChain} {b : Bool} (hb : v () = KleeneThreeChain.fromBool b)
    (hv : ∀ φ ∈ Γ, evalScheme X v φ = .top) :
    ∃ ψ ∈ Δ, (evalScheme X v ψ).IsDesignated := by
  have hv' : v = KleeneThreeChain.fromBool ∘ (fun _ ↦ b) := funext fun () ↦ hb
  obtain ⟨ψ, hψ, hval⟩ := (PropositionalFormula.classicalEntails_iff Γ Δ).mp hcl (fun _ ↦ b)
    fun φ hφ ↦ by
      have htop := hv φ hφ; rw [hv', evalScheme_fromBool hbn] at htop
      cases hfb : φ.evalBool (fun _ ↦ b) <;> simp_all
  refine ⟨ψ, hψ, ?_⟩
  rw [hv', evalScheme_fromBool hbn, hval, KleeneThreeChain.fromBool_true]
  exact KleeneThreeChain.isDesignated_top

/-- Sharpness of `[Nontrivial P]` in `isInferentiallyClassical_st_iff`: over `Unit`,
`unitStCounterexampleScheme` is `st`-classical and Boolean normal yet neither monotonic nor
collapsible. -/
theorem unitStCounterexampleScheme_classical_unit_not_monotonic_or_collapsible :
    unitStCounterexampleScheme.IsInferentiallyClassical .st Unit ∧
      unitStCounterexampleScheme.IsBooleanNormal ∧
      ¬unitStCounterexampleScheme.IsMonotonic ∧
      ¬unitStCounterexampleScheme.IsCollapsible := by
  have hbn : unitStCounterexampleScheme.IsBooleanNormal := by decide
  refine ⟨?_, hbn, by decide, by decide⟩
  rw [ThreeValuedScheme.isInferentiallyClassical_iff]; intro Γ Δ
  refine ⟨classicalEntails_of_schemeEntails_of_isBooleanNormal (Or.inr (Or.inr rfl)) hbn, ?_⟩
  intro hcl; rw [schemeEntails_st_iff]; intro v hv
  cases hv0 : v () with
  | top => exact unitSt_fromBool_branch hbn hcl (b := true) hv0 hv
  | bot => exact unitSt_fromBool_branch hbn hcl (b := false) hv0 hv
  | mid =>
    have hv' : v = fun _ ↦ .mid := funext fun () ↦ hv0
    obtain ⟨ψ, hψ, _⟩ := (PropositionalFormula.classicalEntails_iff Γ Δ).mp hcl (fun _ ↦ true)
      fun φ hφ ↦ by have htop := hv φ hφ; rw [hv', evalScheme_unitSt_const_mid] at htop; cases htop
    exact ⟨ψ, hψ, by rw [hv', evalScheme_unitSt_const_mid]; exact KleeneThreeChain.isDesignated_mid⟩

/-! ### Part 4: Literature Schemes and Cantwell Conditional Extension -/

/-- Weak Kleene (Bochvar) `st`-consequence coincides with classical consequence. -/
theorem isInferentiallyClassical_st_weakKleeneScheme (P : Type*) :
    weakKleeneScheme.IsInferentiallyClassical .st P :=
  isInferentiallyClassical_st_of_isBooleanNormal_and_isMonotonic_or_isCollapsible
    isBooleanNormal_weakKleeneScheme (Or.inl isMonotonic_weakKleeneScheme)

/-- Lisp (McCarthy / Peters) `st`-consequence coincides with classical consequence. -/
theorem isInferentiallyClassical_st_lispScheme (P : Type*) :
    lispScheme.IsInferentiallyClassical .st P :=
  isInferentiallyClassical_st_of_isBooleanNormal_and_isMonotonic_or_isCollapsible
    isBooleanNormal_lispScheme (Or.inl isMonotonic_lispScheme)

/-- Cantwell's valuation scheme is inferentially classical under `tt`. -/
theorem isInferentiallyClassical_tt_cantwellScheme (P : Type*) :
    cantwellScheme.IsInferentiallyClassical .tt P :=
  isInferentiallyClassical_tt_of_isTruthCollapsible isTruthCollapsible_cantwellScheme

/-- Cantwell's valuation scheme is inferentially classical under `st`. -/
theorem isInferentiallyClassical_st_cantwellScheme (P : Type*) :
    cantwellScheme.IsInferentiallyClassical .st P :=
  isInferentiallyClassical_st_of_isBooleanNormal_and_isMonotonic_or_isCollapsible
    isBooleanNormal_cantwellScheme (Or.inr isCollapsible_cantwellScheme)

/-- Concrete Boolean-normal falsity-collapsible scheme with Strong Kleene meet/join and negation
mapping `.top ↦ .bot` and `.mid, .bot ↦ .top`. -/
def falsityNormalScheme : ThreeValuedScheme :=
  ⟨fun | .top => .bot | _ => .top, (· ⊓ ·), (· ⊔ ·)⟩
theorem falsityNormalScheme_def :
    falsityNormalScheme = ⟨fun | .top => .bot | _ => .top, (· ⊓ ·), (· ⊔ ·)⟩ := rfl
@[simp, grind =] lemma falsityNormalScheme_negOp (x : KleeneThreeChain) :
    falsityNormalScheme.negOp x = match x with | .top => .bot | _ => .top := rfl
@[simp, grind =] lemma falsityNormalScheme_conjOp : falsityNormalScheme.conjOp = (· ⊓ ·) := rfl
@[simp, grind =] lemma falsityNormalScheme_disjOp : falsityNormalScheme.disjOp = (· ⊔ ·) := rfl

/-- `falsityNormalScheme` is Boolean normal. -/
theorem isBooleanNormal_falsityNormalScheme : falsityNormalScheme.IsBooleanNormal := by decide
/-- `falsityNormalScheme` is falsity-collapsible. -/
theorem isFalsityCollapsible_falsityNormalScheme : falsityNormalScheme.IsFalsityCollapsible := by
  decide
/-- `falsityNormalScheme` is not truth-collapsible. -/
theorem not_isTruthCollapsible_falsityNormalScheme : ¬falsityNormalScheme.IsTruthCollapsible := by
  decide
/-- `falsityNormalScheme` is not information-monotonic. -/
theorem not_isMonotonic_falsityNormalScheme : ¬falsityNormalScheme.IsMonotonic := by decide

/-- `falsityNormalScheme` is inferentially classical under `st`. -/
theorem isInferentiallyClassical_st_falsityNormalScheme (P : Type*) :
    falsityNormalScheme.IsInferentiallyClassical .st P :=
  isInferentiallyClassical_st_of_isBooleanNormal_and_isMonotonic_or_isCollapsible
    isBooleanNormal_falsityNormalScheme (Or.inr ((ThreeValuedScheme.isCollapsible_iff _).mpr
      (Or.inr isFalsityCollapsible_falsityNormalScheme)))

/-- Constant-free propositional formulas over `P` in the signature `(\neg, \wedge, \vee, \to)`. -/
inductive CondPropositionalFormula (P : Type u) : Type u
  /-- Atomic proposition `p`. -/ | atom : P → CondPropositionalFormula P
  /-- Negation `\neg φ`. -/ | neg : CondPropositionalFormula P → CondPropositionalFormula P
  /-- Conjunction `φ \wedge ψ`. -/
  | conj : CondPropositionalFormula P → CondPropositionalFormula P → CondPropositionalFormula P
  /-- Disjunction `φ \vee ψ`. -/
  | disj : CondPropositionalFormula P → CondPropositionalFormula P → CondPropositionalFormula P
  /-- Conditional `φ \to ψ`. -/
  | cond : CondPropositionalFormula P → CondPropositionalFormula P → CondPropositionalFormula P
  deriving DecidableEq

/-- Canonical inclusion of `PropositionalFormula P` into `CondPropositionalFormula P`. -/
def CondPropositionalFormula.ofPropositionalFormula {P : Type*} :
    PropositionalFormula P → CondPropositionalFormula P
  | .atom p => .atom p | .neg φ => .neg (ofPropositionalFormula φ)
  | .conj φ ψ => .conj (ofPropositionalFormula φ) (ofPropositionalFormula ψ)
  | .disj φ ψ => .disj (ofPropositionalFormula φ) (ofPropositionalFormula ψ)

section CondSemantics
variable {P : Type*}

@[simp, grind =] lemma CondPropositionalFormula.ofPropositionalFormula_atom (p : P) :
    CondPropositionalFormula.ofPropositionalFormula (.atom p) = .atom p := rfl
@[simp, grind =] lemma CondPropositionalFormula.ofPropositionalFormula_neg
    (φ : PropositionalFormula P) : CondPropositionalFormula.ofPropositionalFormula (.neg φ) =
      .neg (CondPropositionalFormula.ofPropositionalFormula φ) := rfl
@[simp, grind =] lemma CondPropositionalFormula.ofPropositionalFormula_conj
    (φ ψ : PropositionalFormula P) : CondPropositionalFormula.ofPropositionalFormula (.conj φ ψ) =
      .conj (CondPropositionalFormula.ofPropositionalFormula φ)
        (CondPropositionalFormula.ofPropositionalFormula ψ) := rfl
@[simp, grind =] lemma CondPropositionalFormula.ofPropositionalFormula_disj
    (φ ψ : PropositionalFormula P) : CondPropositionalFormula.ofPropositionalFormula (.disj φ ψ) =
      .disj (CondPropositionalFormula.ofPropositionalFormula φ)
        (CondPropositionalFormula.ofPropositionalFormula ψ) := rfl

/-- Classical two-valued evaluation of a `CondPropositionalFormula P` under `v : P → Bool`. -/
def evalCondBool (v : P → Bool) : CondPropositionalFormula P → Bool
  | .atom p => v p | .neg φ => !(evalCondBool v φ)
  | .conj φ ψ => evalCondBool v φ && evalCondBool v ψ
  | .disj φ ψ => evalCondBool v φ || evalCondBool v ψ
  | .cond φ ψ => !(evalCondBool v φ) || evalCondBool v ψ

@[simp, grind =] lemma evalCondBool_atom (v : P → Bool) (p : P) :
    evalCondBool v (.atom p) = v p := rfl
@[simp, grind =] lemma evalCondBool_neg (v : P → Bool) (φ : CondPropositionalFormula P) :
    evalCondBool v (.neg φ) = !(evalCondBool v φ) := rfl
@[simp, grind =] lemma evalCondBool_conj (v : P → Bool) (φ ψ : CondPropositionalFormula P) :
    evalCondBool v (.conj φ ψ) = (evalCondBool v φ && evalCondBool v ψ) := rfl
@[simp, grind =] lemma evalCondBool_disj (v : P → Bool) (φ ψ : CondPropositionalFormula P) :
    evalCondBool v (.disj φ ψ) = (evalCondBool v φ || evalCondBool v ψ) := rfl
@[simp, grind =] lemma evalCondBool_cond (v : P → Bool) (φ ψ : CondPropositionalFormula P) :
    evalCondBool v (.cond φ ψ) = (!(evalCondBool v φ) || evalCondBool v ψ) := rfl
@[simp, grind =] theorem evalCondBool_ofPropositionalFormula (v : P → Bool)
    (φ : PropositionalFormula P) : evalCondBool v
      (CondPropositionalFormula.ofPropositionalFormula φ) = φ.evalBool v := by
  induction φ <;> simp_all

/-- Classical multiple-conclusion consequence on `CondPropositionalFormula P`. -/
def classicalCondEntails (Γ Δ : Set (CondPropositionalFormula P)) : Prop :=
  ∀ v : P → Bool, (∀ φ ∈ Γ, evalCondBool v φ = true) → ∃ ψ ∈ Δ, evalCondBool v ψ = true

@[simp, grind =] theorem classicalCondEntails_iff (Γ Δ : Set (CondPropositionalFormula P)) :
    classicalCondEntails Γ Δ ↔ ∀ v : P → Bool, (∀ φ ∈ Γ, evalCondBool v φ = true) →
      ∃ ψ ∈ Δ, evalCondBool v ψ = true := Iff.rfl

/-- Three-valued evaluation of `CondPropositionalFormula P` under `(X, condOp)`. -/
def evalCondScheme (X : ThreeValuedScheme)
    (condOp : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain)
    (v : P → KleeneThreeChain) : CondPropositionalFormula P → KleeneThreeChain
  | .atom p => v p | .neg φ => X.negOp (evalCondScheme X condOp v φ)
  | .conj φ ψ => X.conjOp (evalCondScheme X condOp v φ) (evalCondScheme X condOp v ψ)
  | .disj φ ψ => X.disjOp (evalCondScheme X condOp v φ) (evalCondScheme X condOp v ψ)
  | .cond φ ψ => condOp (evalCondScheme X condOp v φ) (evalCondScheme X condOp v ψ)

section EvalCondScheme
variable (X : ThreeValuedScheme) (condOp : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain)
  (v : P → KleeneThreeChain)
@[simp, grind =] lemma evalCondScheme_atom (p : P) :
    evalCondScheme X condOp v (.atom p) = v p := rfl
@[simp, grind =] lemma evalCondScheme_neg (φ : CondPropositionalFormula P) :
    evalCondScheme X condOp v (.neg φ) = X.negOp (evalCondScheme X condOp v φ) := rfl
@[simp, grind =] lemma evalCondScheme_conj (φ ψ : CondPropositionalFormula P) :
    evalCondScheme X condOp v (.conj φ ψ) =
      X.conjOp (evalCondScheme X condOp v φ) (evalCondScheme X condOp v ψ) := rfl
@[simp, grind =] lemma evalCondScheme_disj (φ ψ : CondPropositionalFormula P) :
    evalCondScheme X condOp v (.disj φ ψ) =
      X.disjOp (evalCondScheme X condOp v φ) (evalCondScheme X condOp v ψ) := rfl
@[simp, grind =] lemma evalCondScheme_cond (φ ψ : CondPropositionalFormula P) :
    evalCondScheme X condOp v (.cond φ ψ) =
      condOp (evalCondScheme X condOp v φ) (evalCondScheme X condOp v ψ) := rfl
@[simp, grind =] theorem evalCondScheme_ofPropositionalFormula (φ : PropositionalFormula P) :
    evalCondScheme X condOp v (CondPropositionalFormula.ofPropositionalFormula φ) =
      evalScheme X v φ := by induction φ <;> simp_all
end EvalCondScheme

/-- Three-valued semantic consequence on `CondPropositionalFormula P` for `(X, condOp)` under
consequence relation `kind`. -/
def condSchemeEntails (kind : ThreeValuedConsequence) (X : ThreeValuedScheme)
    (condOp : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain)
    (Γ Δ : Set (CondPropositionalFormula P)) : Prop :=
  match kind with
  | .ss => ∀ v, (∀ φ ∈ Γ, evalCondScheme X condOp v φ = .top) →
      ∃ ψ ∈ Δ, evalCondScheme X condOp v ψ = .top
  | .tt => ∀ v, (∀ φ ∈ Γ, (evalCondScheme X condOp v φ).IsDesignated) →
      ∃ ψ ∈ Δ, (evalCondScheme X condOp v ψ).IsDesignated
  | .st => ∀ v, (∀ φ ∈ Γ, evalCondScheme X condOp v φ = .top) →
      ∃ ψ ∈ Δ, (evalCondScheme X condOp v ψ).IsDesignated
  | .ts => ∀ v, (∀ φ ∈ Γ, (evalCondScheme X condOp v φ).IsDesignated) →
      ∃ ψ ∈ Δ, evalCondScheme X condOp v ψ = .top
  | .ssInterTt => ∀ v, ((∀ φ ∈ Γ, evalCondScheme X condOp v φ = .top) →
        ∃ ψ ∈ Δ, evalCondScheme X condOp v ψ = .top) ∧
      ((∀ φ ∈ Γ, (evalCondScheme X condOp v φ).IsDesignated) →
        ∃ ψ ∈ Δ, (evalCondScheme X condOp v ψ).IsDesignated)
section CondEntailsIff
variable (X : ThreeValuedScheme) (condOp : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain)
  (Γ Δ : Set (CondPropositionalFormula P))
theorem condSchemeEntails_def (kind : ThreeValuedConsequence) :
    condSchemeEntails kind X condOp Γ Δ = match kind with
      | .ss => ∀ v, (∀ φ ∈ Γ, evalCondScheme X condOp v φ = .top) →
          ∃ ψ ∈ Δ, evalCondScheme X condOp v ψ = .top
      | .tt => ∀ v, (∀ φ ∈ Γ, (evalCondScheme X condOp v φ).IsDesignated) →
          ∃ ψ ∈ Δ, (evalCondScheme X condOp v ψ).IsDesignated
      | .st => ∀ v, (∀ φ ∈ Γ, evalCondScheme X condOp v φ = .top) →
          ∃ ψ ∈ Δ, (evalCondScheme X condOp v ψ).IsDesignated
      | .ts => ∀ v, (∀ φ ∈ Γ, (evalCondScheme X condOp v φ).IsDesignated) →
          ∃ ψ ∈ Δ, evalCondScheme X condOp v ψ = .top
      | .ssInterTt => ∀ v, ((∀ φ ∈ Γ, evalCondScheme X condOp v φ = .top) →
            ∃ ψ ∈ Δ, evalCondScheme X condOp v ψ = .top) ∧
          ((∀ φ ∈ Γ, (evalCondScheme X condOp v φ).IsDesignated) →
            ∃ ψ ∈ Δ, (evalCondScheme X condOp v ψ).IsDesignated) := rfl
@[simp, grind =] theorem condSchemeEntails_ss_iff : condSchemeEntails .ss X condOp Γ Δ ↔ ∀ v,
    (∀ φ ∈ Γ, evalCondScheme X condOp v φ = .top) →
      ∃ ψ ∈ Δ, evalCondScheme X condOp v ψ = .top := Iff.rfl
@[simp, grind =] theorem condSchemeEntails_tt_iff : condSchemeEntails .tt X condOp Γ Δ ↔ ∀ v,
    (∀ φ ∈ Γ, (evalCondScheme X condOp v φ).IsDesignated) →
      ∃ ψ ∈ Δ, (evalCondScheme X condOp v ψ).IsDesignated := Iff.rfl
@[simp, grind =] theorem condSchemeEntails_st_iff : condSchemeEntails .st X condOp Γ Δ ↔ ∀ v,
    (∀ φ ∈ Γ, evalCondScheme X condOp v φ = .top) →
      ∃ ψ ∈ Δ, (evalCondScheme X condOp v ψ).IsDesignated := Iff.rfl
@[simp, grind =] theorem condSchemeEntails_ts_iff : condSchemeEntails .ts X condOp Γ Δ ↔ ∀ v,
    (∀ φ ∈ Γ, (evalCondScheme X condOp v φ).IsDesignated) →
      ∃ ψ ∈ Δ, evalCondScheme X condOp v ψ = .top := Iff.rfl
@[simp, grind =] theorem condSchemeEntails_ssInterTt_iff :
    condSchemeEntails .ssInterTt X condOp Γ Δ ↔ ∀ v,
      ((∀ φ ∈ Γ, evalCondScheme X condOp v φ = .top) →
        ∃ ψ ∈ Δ, evalCondScheme X condOp v ψ = .top) ∧
      ((∀ φ ∈ Γ, (evalCondScheme X condOp v φ).IsDesignated) →
        ∃ ψ ∈ Δ, (evalCondScheme X condOp v ψ).IsDesignated) := Iff.rfl
end CondEntailsIff
end CondSemantics

private lemma collapser_true_evalCondScheme_cantwell {P : Type*} (v : P → KleeneThreeChain)
    (φ : CondPropositionalFormula P) :
    KleeneThreeChain.collapser true (evalCondScheme cantwellScheme cantwellCondOp v φ) =
      evalCondBool (fun p ↦ KleeneThreeChain.collapser true (v p)) φ := by
  have htc := (ThreeValuedScheme.isTruthCollapsible_iff cantwellScheme).mp
    isTruthCollapsible_cantwellScheme
  have hcond := (KleeneThreeChain.isCollapsibleBinary_iff true cantwellCondOp (!· || ·)).mp
    isCollapsibleBinary_cantwellCondOp
  induction φ with
  | atom _ => rfl
  | neg _ ih => simp only [evalCondScheme_neg, evalCondBool_neg,
      (KleeneThreeChain.isCollapsibleUnary_iff true cantwellScheme.negOp (!·)).mp htc.1, ih]
  | conj _ _ ih₁ ih₂ => simp only [evalCondScheme_conj, evalCondBool_conj,
      (KleeneThreeChain.isCollapsibleBinary_iff true cantwellScheme.conjOp (· && ·)).mp htc.2.1,
      ih₁, ih₂]
  | disj _ _ ih₁ ih₂ => simp only [evalCondScheme_disj, evalCondBool_disj,
      (KleeneThreeChain.isCollapsibleBinary_iff true cantwellScheme.disjOp (· || ·)).mp htc.2.2,
      ih₁, ih₂]
  | cond _ _ ih₁ ih₂ => simp only [evalCondScheme_cond, evalCondBool_cond, hcond, ih₁, ih₂]

/-- Cantwell's full four-connective system `(cantwellScheme, cantwellCondOp)` is inferentially
classical under `tt` over `CondPropositionalFormula P` for every atom type `P`. -/
theorem condSchemeEntails_tt_cantwell_iff_classicalCondEntails {P : Type*}
    (Γ Δ : Set (CondPropositionalFormula P)) :
    condSchemeEntails .tt cantwellScheme cantwellCondOp Γ Δ ↔ classicalCondEntails Γ Δ := by
  rw [condSchemeEntails_tt_iff, classicalCondEntails_iff]; constructor
  · intro htt w hw
    obtain ⟨ψ, hψ, hdes⟩ := htt (KleeneThreeChain.fromBool ∘ w) fun φ hφ ↦ by
      rw [← KleeneThreeChain.collapser_true_eq_true_iff, collapser_true_evalCondScheme_cantwell]
      simpa using hw φ hφ
    have hcol : KleeneThreeChain.collapser true
        (evalCondScheme cantwellScheme cantwellCondOp (KleeneThreeChain.fromBool ∘ w) ψ) = true :=
      (KleeneThreeChain.collapser_true_eq_true_iff _).mpr hdes
    rw [collapser_true_evalCondScheme_cantwell] at hcol; exact ⟨ψ, hψ, by simpa using hcol⟩
  · intro hcl v hv
    obtain ⟨ψ, hψ, hval⟩ := hcl (fun p ↦ KleeneThreeChain.collapser true (v p)) fun φ hφ ↦ by
      rw [← collapser_true_evalCondScheme_cantwell, KleeneThreeChain.collapser_true_eq_true_iff]
      exact hv φ hφ
    rw [← collapser_true_evalCondScheme_cantwell,
      KleeneThreeChain.collapser_true_eq_true_iff] at hval
    exact ⟨ψ, hψ, hval⟩

/-- Classical validity implies `st`-validity for `(cantwellScheme, cantwellCondOp)` over
`CondPropositionalFormula P`. -/
theorem condSchemeEntails_st_cantwell_of_classicalCondEntails {P : Type*}
    {Γ Δ : Set (CondPropositionalFormula P)} (h : classicalCondEntails Γ Δ) :
    condSchemeEntails .st cantwellScheme cantwellCondOp Γ Δ := by
  have htt := (condSchemeEntails_tt_cantwell_iff_classicalCondEntails Γ Δ).mpr h
  rw [condSchemeEntails_st_iff]; intro v hv
  exact htt v fun φ hφ ↦ hv φ hφ ▸ KleeneThreeChain.isDesignated_top

/-- Unlike the conditional-free fragment, `(cantwellScheme, cantwellCondOp)` fails inferential
classicality under `st` over `CondPropositionalFormula P` whenever `P` is nonempty, because
`cantwellCondOp` is not Boolean normal (`{p → ¬p} ⊨^{st} ∅` holds yet fails classically). -/
theorem not_condInferentiallyClassical_st_cantwell {P : Type*} [Nonempty P] :
    ∃ Γ Δ : Set (CondPropositionalFormula P),
      condSchemeEntails .st cantwellScheme cantwellCondOp Γ Δ ∧ ¬classicalCondEntails Γ Δ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨{.cond (.atom p) (.neg (.atom p))}, ∅, ?_, ?_⟩
  · rw [condSchemeEntails_st_iff]; intro v hv
    have htop := hv (.cond (.atom p) (.neg (.atom p))) rfl
    simp only [evalCondScheme_cond, evalCondScheme_neg, evalCondScheme_atom,
      cantwellScheme_negOp] at htop
    cases hp : v p <;> simp [hp] at htop
  · rw [classicalCondEntails_iff]; intro hcl
    obtain ⟨_, hmem, _⟩ := hcl (fun _ ↦ false) fun φ hφ ↦ (Set.mem_singleton_iff.mp hφ) ▸ by simp
    exact hmem

/-- Pairing `strongKleeneScheme` with `cantwellCondOp` is neither truth-collapsible nor
falsity-collapsible, and `cantwellCondOp` fails Boolean normality. -/
theorem not_isCollapsible_strongKleene_cantwellCondOp :
    ¬(∃ α : Bool,
      KleeneThreeChain.IsCollapsibleUnary α strongKleeneScheme.negOp (!·) ∧
      KleeneThreeChain.IsCollapsibleBinary α strongKleeneScheme.conjOp (· && ·) ∧
      KleeneThreeChain.IsCollapsibleBinary α strongKleeneScheme.disjOp (· || ·) ∧
      KleeneThreeChain.IsCollapsibleBinary α cantwellCondOp (fun a b ↦ !a || b)) ∧
    ¬KleeneThreeChain.IsBooleanNormalBinary cantwellCondOp (fun a b ↦ !a || b) := by
  refine ⟨fun ⟨α, hn, _, _, hc⟩ ↦ ?_, not_isBooleanNormalBinary_cantwellCondOp⟩
  cases α
  · have h := (KleeneThreeChain.isCollapsibleBinary_iff false cantwellCondOp _).mp hc .bot .bot
    simp at h
  · have h := (KleeneThreeChain.isCollapsibleUnary_iff true strongKleeneScheme.negOp (!·)).mp
      hn .mid; simp at h

private lemma sk_cantwell_ss_failure {P : Type*} (p : P)
    (h : ∀ v : P → KleeneThreeChain, (∀ φ ∈ (∅ : Set (CondPropositionalFormula P)),
        evalCondScheme strongKleeneScheme cantwellCondOp v φ = .top) →
      ∃ ψ ∈ ({.atom p, .neg (.atom p)} : Set (CondPropositionalFormula P)),
        evalCondScheme strongKleeneScheme cantwellCondOp v ψ = .top) : False := by
  obtain ⟨ψ, hψ, htop⟩ := h (fun _ ↦ .mid) fun _ hm ↦ False.elim hm
  rcases Set.mem_insert_iff.mp hψ with rfl | hψ'
  · cases htop
  · rcases Set.mem_singleton_iff.mp hψ' with rfl; cases htop

/-- Pairing `strongKleeneScheme` with `cantwellCondOp` fails inferential classicality over
`CondPropositionalFormula P` for every `kind : ThreeValuedConsequence` whenever `P` is
nonempty. -/
theorem not_condClassical_strongKleene_cantwellCondOp {P : Type*} [Nonempty P]
    (kind : ThreeValuedConsequence) :
    ¬∀ Γ Δ : Set (CondPropositionalFormula P),
      condSchemeEntails kind strongKleeneScheme cantwellCondOp Γ Δ ↔
        classicalCondEntails Γ Δ := by
  obtain ⟨p⟩ := ‹Nonempty P›; intro hcl
  let condPP : CondPropositionalFormula P := .cond (.atom p) (.atom p)
  have hlem : classicalCondEntails ∅ {.atom p, .neg (.atom p)} := fun w _ ↦ by
    cases hw : w p
    · exact ⟨.neg (.atom p), Set.mem_insert_of_mem _ rfl, by simp [hw]⟩
    · exact ⟨.atom p, Set.mem_insert _ _, by simp [hw]⟩
  cases kind with
  | ts =>
    have hvalid : classicalCondEntails {.atom p} {.atom p} := fun w hw ↦ ⟨.atom p, rfl, hw _ rfl⟩
    obtain ⟨ψ, hψ, htop⟩ := ((hcl {.atom p} {.atom p}).mpr hvalid) (fun _ ↦ .mid)
      fun φ hφ ↦ (Set.mem_singleton_iff.mp hφ) ▸ KleeneThreeChain.isDesignated_mid
    rcases Set.mem_singleton_iff.mp hψ with rfl; cases htop
  | ss => exact sk_cantwell_ss_failure p ((condSchemeEntails_ss_iff _ _ _ _).mp
      ((hcl ∅ {.atom p, .neg (.atom p)}).mpr hlem))
  | ssInterTt => exact sk_cantwell_ss_failure p fun v hv ↦
      (((hcl ∅ {.atom p, .neg (.atom p)}).mpr hlem) v).1 hv
  | tt =>
    have hvalid : classicalCondEntails {condPP, .neg condPP} {.atom p} := fun w hw ↦ by
      have h1 := hw condPP (Set.mem_insert _ _); have h2 := hw (.neg condPP)
        (Set.mem_insert_of_mem _ rfl); simp only [evalCondBool_neg] at h2; simp [h1] at h2
    obtain ⟨ψ, hψ, hdes⟩ := ((hcl {condPP, .neg condPP} {.atom p}).mpr hvalid) (fun _ ↦ .bot)
      fun φ hφ ↦ (Set.mem_insert_iff.mp hφ).elim (fun e ↦ e ▸ KleeneThreeChain.isDesignated_mid)
        fun e ↦ (Set.mem_singleton_iff.mp e) ▸ by
          simp only [condPP, evalCondScheme_neg, evalCondScheme_cond, evalCondScheme_atom,
            strongKleeneScheme_negOp, cantwellCondOp_bot, KleeneThreeChain.inv_mid]
          exact KleeneThreeChain.isDesignated_mid
    rcases Set.mem_singleton_iff.mp hψ with rfl; exact KleeneThreeChain.not_isDesignated_bot hdes
  | st =>
    have hst : condSchemeEntails .st strongKleeneScheme cantwellCondOp
        {.neg (.atom p)} {.conj condPP (.neg condPP)} := by
      rw [condSchemeEntails_st_iff]; intro v hv
      have hvp : v p = .bot := by
        have h := hv (.neg (.atom p)) rfl
        simp only [evalCondScheme_neg, evalCondScheme_atom, strongKleeneScheme_negOp] at h
        cases h0 : v p <;> simp [h0] at h; rfl
      refine ⟨.conj condPP (.neg condPP), rfl, ?_⟩
      simp only [condPP, evalCondScheme_conj, evalCondScheme_neg, evalCondScheme_cond,
        evalCondScheme_atom, strongKleeneScheme_conjOp, strongKleeneScheme_negOp, hvp,
        cantwellCondOp_bot, KleeneThreeChain.inv_mid, min_self]
      exact KleeneThreeChain.isDesignated_mid
    obtain ⟨ψ, hψ, hval⟩ := ((hcl {.neg (.atom p)} {.conj condPP (.neg condPP)}).mp hst)
      (fun _ ↦ false) fun φ hφ ↦ (Set.mem_singleton_iff.mp hφ) ▸ by simp
    rcases Set.mem_singleton_iff.mp hψ with rfl; simp [condPP] at hval

end Papers.arxiv_2312_16035
