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

/-!
# Pure Three-Valued Consequence Relations and Negative Results

Formalization of the rational order characterization of `ss ∩ tt`, the negative classicality
results for `ts` and `ss ∩ tt` (multiple- and single-conclusion), the common inclusion lemmas for
Boolean-normal and collapsible schemes, and the full iff characterizations of inferential
classicality for `ss` and `tt`, with concrete `ℕ`-domain separation witnesses against `st`.

## Main declarations

All declarations live in `Papers.arxiv_2312_16035`:

- `schemeEntails_ssInterTt_iff_toRat_setInf_le_toRat_setSup`, `isInferentiallyClassical_of_isEmpty`,
  `isInferentiallyClassical_empty`
- `not_isInferentiallyClassical_ts_witness`, `not_exists_isInferentiallyClassical_ts`,
  `isInferentiallyClassical_ts_iff_isEmpty`
- `not_isInferentiallyClassical_ssInterTt_witness`, `not_lem_and_explosion_ssInterTt`,
  `not_singleConclusion_classical_ssInterTt`, `not_exists_isInferentiallyClassical_ssInterTt`,
  `isInferentiallyClassical_ssInterTt_iff_isEmpty`
- `classicalEntails_of_schemeEntails_of_isBooleanNormal`,
  `schemeEntails_of_classicalEntails_of_isFalsityCollapsible`,
  `schemeEntails_of_classicalEntails_of_isTruthCollapsible`
- `classicalEntails_of_schemeEntails_ss_of_isFalsityCollapsible`,
  `isInferentiallyClassical_ss_of_isFalsityCollapsible`,
  `isFalsityCollapsible_of_isInferentiallyClassical_ss`, `isInferentiallyClassical_ss_iff`
- `classicalEntails_of_schemeEntails_tt_of_isTruthCollapsible`,
  `isInferentiallyClassical_tt_of_isTruthCollapsible`,
  `isTruthCollapsible_of_isInferentiallyClassical_tt`, `isInferentiallyClassical_tt_iff`
- `falsityCollapsibleNonNormalScheme`, `falsityCollapsibleNonNormalScheme_sep_st_nat`,
  `truthCollapsibleNonNormalScheme`, `truthCollapsibleNonNormalScheme_sep_st_nat`

## Source correspondence

`revised_version.tex`:
- Rational inf/sup equivalence (L260, L287):
  `schemeEntails_ssInterTt_iff_toRat_setInf_le_toRat_setSup`.
- Failure for `ts` (`\label{theorem:ts}`, L615–L622): `not_isInferentiallyClassical_ts_witness`,
  `not_exists_isInferentiallyClassical_ts`, `isInferentiallyClassical_ts_iff_isEmpty`, and
  `ThreeValuedLogic.not_isInferentiallyClassical_ts`.
- Failure for `ss ∩ tt` (L629–L637): `not_isInferentiallyClassical_ssInterTt_witness`,
  `not_lem_and_explosion_ssInterTt`, `not_singleConclusion_classical_ssInterTt`,
  `not_exists_isInferentiallyClassical_ssInterTt`, `isInferentiallyClassical_ssInterTt_iff_isEmpty`,
  `isInferentiallyClassical_of_isEmpty`, `isInferentiallyClassical_empty`.
- Inclusion lemmas (`\label{lemma:bn}` L743, `\label{lemma:falsitycollapsible}` L752,
  `\label{lemma:truthcollapsible}` L803): `classicalEntails_of_schemeEntails_of_isBooleanNormal`,
  `schemeEntails_of_classicalEntails_of_isFalsityCollapsible`,
  `schemeEntails_of_classicalEntails_of_isTruthCollapsible`.
- Characterization of `ss` (`\label{thm:ss}` L647, `\label{lemma:falsity-collapsible and ss}`
  L1016, `\label{theorem:sufficient-conditions-ss}` L1118,
  `\label{theorem:necessary-conditions-ss}` L1128):
  `classicalEntails_of_schemeEntails_ss_of_isFalsityCollapsible`,
  `isInferentiallyClassical_ss_of_isFalsityCollapsible`,
  `isFalsityCollapsible_of_isInferentiallyClassical_ss`, `isInferentiallyClassical_ss_iff`.
- Characterization of `tt` (`\label{thm:tt}` L656, `\label{lemma:truth-collapsible and tt}`
  L1165, `\label{theorem:sufficient-conditions-tt}` L1224,
  `\label{theorem:necessary-conditions-tt}` L1234):
  `classicalEntails_of_schemeEntails_tt_of_isTruthCollapsible`,
  `isInferentiallyClassical_tt_of_isTruthCollapsible`,
  `isTruthCollapsible_of_isInferentiallyClassical_tt`, `isInferentiallyClassical_tt_iff`.
- Concrete `ℕ`-domain separation witnesses: `falsityCollapsibleNonNormalScheme_sep_st_nat`,
  `truthCollapsibleNonNormalScheme_sep_st_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_16035

open PaperLib PaperLib.ThreeValuedLogic

/-! ### Rational Order Characterization of `ss ∩ tt` -/

/-- Intersective `ss ∩ tt`-consequence holds if and only if for every three-valued valuation the
rational infimum of premise values is at most the rational supremum of conclusion values. -/
theorem schemeEntails_ssInterTt_iff_toRat_setInf_le_toRat_setSup {P : Type*}
    (X : ThreeValuedScheme) (Γ Δ : Set (PropositionalFormula P)) :
    schemeEntails .ssInterTt X Γ Δ ↔
      ∀ v, (KleeneThreeChain.setInf (evalScheme X v '' Γ)).toRat ≤
        (KleeneThreeChain.setSup (evalScheme X v '' Δ)).toRat := by
  rw [schemeEntails_ssInterTt_iff_setInf_le_setSup]
  exact forall_congr' fun v ↦ (KleeneThreeChain.toRat_le_iff _ _).symm

/-! ### Empty-Atom Domain Sharpness and Negative Results for `ts` and `ss ∩ tt` -/

private lemma isEmpty_propositionalFormula_of_isEmpty {P : Type*} [IsEmpty P] :
    IsEmpty (PropositionalFormula P) :=
  ⟨fun φ ↦ by
    induction φ with
    | atom p => exact isEmptyElim p
    | neg _ ih | conj _ _ ih _ | disj _ _ ih _ => exact ih⟩

/-- When the atomic proposition type `P` is empty, every three-valued scheme and consequence
relation is vacuously inferentially classical since `PropositionalFormula P` is empty. -/
theorem isInferentiallyClassical_of_isEmpty {P : Type*} [IsEmpty P]
    (kind : ThreeValuedConsequence) (X : ThreeValuedScheme) :
    X.IsInferentiallyClassical kind P := by
  have he : IsEmpty (PropositionalFormula P) := isEmpty_propositionalFormula_of_isEmpty
  rw [ThreeValuedScheme.isInferentiallyClassical_iff]
  refine fun Γ Δ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [PropositionalFormula.classicalEntails_iff]; intro _ _
    cases kind <;> first
      | (obtain ⟨ψ, _, _⟩ := h (fun _ ↦ .bot) fun φ _ ↦ False.elim (he.false φ)
         exact False.elim (he.false ψ))
      | (obtain ⟨ψ, _, _⟩ := (h (fun _ ↦ .bot)).1 fun φ _ ↦ False.elim (he.false φ)
         exact False.elim (he.false ψ))
  · rw [PropositionalFormula.classicalEntails_iff] at h
    obtain ⟨ψ, _, _⟩ := h (fun _ ↦ false) fun φ _ ↦ False.elim (he.false φ)
    exact False.elim (he.false ψ)

/-- Over the empty atom type `Empty`, every valuation scheme and intersective mixed consequence
relation coincides with classical consequence. -/
theorem isInferentiallyClassical_empty (kind : ThreeValuedConsequence) (X : ThreeValuedScheme) :
    X.IsInferentiallyClassical kind Empty :=
  isInferentiallyClassical_of_isEmpty kind X

/-- Explicit atomic reflexivity failure witnessing non-classicality of `ts` for any scheme over a
nonempty atom type. -/
theorem not_isInferentiallyClassical_ts_witness {P : Type*} [Nonempty P]
    (X : ThreeValuedScheme) :
    ∃ p : P, ¬schemeEntails .ts X {.atom p} {.atom p} ∧
      PropositionalFormula.classicalEntails {.atom p} {.atom p} :=
  let ⟨p⟩ := ‹Nonempty P›
  ⟨p, not_schemeEntails_ts_self X p,
    PropositionalFormula.classicalEntails_refl (Set.mem_singleton (PropositionalFormula.atom p))
      rfl⟩

/-- No valuation scheme makes `ts`-consequence inferentially classical over a nonempty atom type. -/
theorem not_exists_isInferentiallyClassical_ts {P : Type*} [Nonempty P] :
    ¬∃ X : ThreeValuedScheme, X.IsInferentiallyClassical .ts P :=
  fun ⟨X, hX⟩ ↦ not_isInferentiallyClassical_ts X hX

/-- A valuation scheme makes `ts`-consequence inferentially classical over `P` if and only if
`P` is empty. -/
theorem isInferentiallyClassical_ts_iff_isEmpty {P : Type*} (X : ThreeValuedScheme) :
    X.IsInferentiallyClassical .ts P ↔ IsEmpty P :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ not_isInferentiallyClassical_ts X h,
    fun _ ↦ isInferentiallyClassical_of_isEmpty .ts X⟩

/-- Explicit non-classicality witness for `ss ∩ tt` over any nonempty atom type. -/
theorem not_isInferentiallyClassical_ssInterTt_witness {P : Type*} [Nonempty P]
    (X : ThreeValuedScheme) :
    ∃ Γ Δ : Set (PropositionalFormula P),
      ¬(schemeEntails .ssInterTt X Γ Δ ↔ PropositionalFormula.classicalEntails Γ Δ) := by
  have h := not_isInferentiallyClassical_ssInterTt (P := P) X
  rw [ThreeValuedScheme.isInferentiallyClassical_iff] at h
  obtain ⟨Γ, hΓ⟩ := not_forall.mp h; obtain ⟨Δ, hΔ⟩ := not_forall.mp hΓ; exact ⟨Γ, Δ, hΔ⟩

private lemma classicalEntails_atom_neg_empty {P : Type*} (p : P) :
    PropositionalFormula.classicalEntails {.atom p, .neg (.atom p)} ∅ := by
  rw [PropositionalFormula.classicalEntails_iff]; intro v hv
  have hp : v p = true := by simpa using hv (.atom p) (Set.mem_insert _ _)
  have hnp : !(v p) = true := by simpa using hv (.neg (.atom p)) (Set.mem_insert_of_mem _ rfl)
  simp [hp] at hnp

private lemma classicalEntails_empty_atom_neg {P : Type*} (p : P) :
    PropositionalFormula.classicalEntails ∅ {.atom p, .neg (.atom p)} := by
  rw [PropositionalFormula.classicalEntails_iff]; intro v _
  cases hv : v p
  · exact ⟨.neg (.atom p), Set.mem_insert_of_mem _ rfl, by simp [hv]⟩
  · exact ⟨.atom p, Set.mem_insert _ _, by simp [hv]⟩

private lemma classicalEntails_atom_neg_atom {P : Type*} (p q : P) :
    PropositionalFormula.classicalEntails {.atom p, .neg (.atom p)} {.atom q} :=
  (classicalEntails_atom_neg_empty p).mono Set.Subset.rfl (Set.empty_subset _)

/-- No valuation scheme can simultaneously validate excluded middle and explosion for `ss ∩ tt`
over a nontrivial atom type. -/
theorem not_lem_and_explosion_ssInterTt {P : Type*} [Nontrivial P] (X : ThreeValuedScheme) :
    ∃ p q : P, p ≠ q ∧
      PropositionalFormula.classicalEntails ∅ {.atom p, .neg (.atom p)} ∧
      PropositionalFormula.classicalEntails {.atom p, .neg (.atom p)} {.atom q} ∧
      ¬(schemeEntails .ssInterTt X ∅ {.atom p, .neg (.atom p)} ∧
        schemeEntails .ssInterTt X {.atom p, .neg (.atom p)} {.atom q}) := by
  classical
  obtain ⟨p, q, hne⟩ := exists_pair_ne P
  refine ⟨p, q, hne, classicalEntails_empty_atom_neg p, classicalEntails_atom_neg_atom p q, ?_⟩
  rintro ⟨hlem, hexp⟩
  obtain ⟨ψ, hψ, htop⟩ :=
    (schemeEntails_ss_of_ssInterTt hlem) (fun _ ↦ .mid) fun _ hm ↦ False.elim hm
  have hmid_top : X.negOp .mid = .top := (Set.mem_insert_iff.mp hψ).elim
    (fun e ↦ by cases e ▸ htop) (fun e ↦ by rw [Set.mem_singleton_iff.mp e] at htop; exact htop)
  let v : P → KleeneThreeChain := fun r ↦ if r = p then .mid else .bot
  have hvp : v p = .mid := by simp [v]
  have hvq : v q = .bot := by simp [v, hne.symm]
  obtain ⟨ψ', hψ', hdes⟩ := (schemeEntails_tt_of_ssInterTt hexp) v fun φ hφ ↦ by
    rcases Set.mem_insert_iff.mp hφ with rfl | hφ'
    · rw [evalScheme_atom, hvp]; exact KleeneThreeChain.isDesignated_mid
    · rcases Set.mem_singleton_iff.mp hφ' with rfl
      rw [evalScheme_neg, evalScheme_atom, hvp, hmid_top]; exact KleeneThreeChain.isDesignated_top
  rcases Set.mem_singleton_iff.mp hψ' with rfl
  rw [evalScheme_atom, hvq] at hdes; exact KleeneThreeChain.not_isDesignated_bot hdes

/-- Even when restricted to single-conclusion sequents, `ss ∩ tt` fails to coincide with classical
consequence for every three-valued scheme over a nontrivial atom type. -/
theorem not_singleConclusion_classical_ssInterTt {P : Type*} [Nontrivial P]
    (X : ThreeValuedScheme) :
    ∃ (Γ : Set (PropositionalFormula P)) (ψ : PropositionalFormula P),
      ¬(schemeEntails .ssInterTt X Γ {ψ} ↔ PropositionalFormula.classicalEntails Γ {ψ}) := by
  classical
  obtain ⟨p, q, hne⟩ := exists_pair_ne P
  have hexp_cl := classicalEntails_atom_neg_atom p q
  have hdni_cl : PropositionalFormula.classicalEntails {.atom p} {.neg (.neg (.atom p))} := by
    rw [PropositionalFormula.classicalEntails_iff]; intro v hv
    exact ⟨.neg (.neg (.atom p)), rfl, by simpa using hv (.atom p) rfl⟩
  have hdne_cl : PropositionalFormula.classicalEntails {.neg (.neg (.atom p))} {.atom p} := by
    rw [PropositionalFormula.classicalEntails_iff]; intro v hv
    exact ⟨.atom p, rfl, by simpa using hv (.neg (.neg (.atom p))) rfl⟩
  by_cases h1 : schemeEntails .ssInterTt X {.atom p, .neg (.atom p)} {.atom q}
  · by_cases h2 : schemeEntails .ssInterTt X {.atom p} {.neg (.neg (.atom p))}
    · by_cases h3 : schemeEntails .ssInterTt X {.neg (.neg (.atom p))} {.atom p}
      · exfalso
        have hneg_bot : ∀ x : KleeneThreeChain, x.IsDesignated → X.negOp x = .bot := by
          intro x hx; by_contra hnb
          have hdes := (KleeneThreeChain.isDesignated_iff_ne_bot _).mpr hnb
          let v : P → KleeneThreeChain := fun r ↦ if r = p then x else .bot
          have hvp : v p = x := by simp [v]
          have hvq : v q = .bot := by simp [v, hne.symm]
          obtain ⟨ψ, hψ, hψd⟩ := (schemeEntails_tt_of_ssInterTt h1) v fun φ hφ ↦ by
            rcases Set.mem_insert_iff.mp hφ with rfl | hφ'
            · rw [evalScheme_atom, hvp]; exact hx
            · rcases Set.mem_singleton_iff.mp hφ' with rfl
              rw [evalScheme_neg, evalScheme_atom, hvp]; exact hdes
          rcases Set.mem_singleton_iff.mp hψ with rfl
          rw [evalScheme_atom, hvq] at hψd; exact KleeneThreeChain.not_isDesignated_bot hψd
        have htop_bot := hneg_bot .top KleeneThreeChain.isDesignated_top
        have hmid_bot := hneg_bot .mid KleeneThreeChain.isDesignated_mid
        have hbot_nb : X.negOp .bot ≠ .bot := by
          obtain ⟨ψ, hψ, hψd⟩ := (schemeEntails_tt_of_ssInterTt h2) (fun _ ↦ .mid) fun φ hφ ↦ by
            rcases Set.mem_singleton_iff.mp hφ with rfl
            rw [evalScheme_atom]; exact KleeneThreeChain.isDesignated_mid
          rcases Set.mem_singleton_iff.mp hψ with rfl
          simp only [evalScheme_neg, evalScheme_atom, hmid_bot] at hψd
          exact (KleeneThreeChain.isDesignated_iff_ne_bot _).mp hψd
        have hbot_nt : X.negOp .bot ≠ .top := fun hbt ↦ by
          obtain ⟨ψ, hψ, hψt⟩ := (schemeEntails_ss_of_ssInterTt h3) (fun _ ↦ .mid) fun φ hφ ↦ by
            rcases Set.mem_singleton_iff.mp hφ with rfl; simp [hmid_bot, hbt]
          rcases Set.mem_singleton_iff.mp hψ with rfl; simp at hψt
        have hbot_mid : X.negOp .bot = .mid := by cases h : X.negOp .bot <;> simp_all
        obtain ⟨ψ, hψ, hψt⟩ := (schemeEntails_ss_of_ssInterTt h2) (fun _ ↦ .top) fun φ hφ ↦ by
          rcases Set.mem_singleton_iff.mp hφ with rfl; rfl
        rcases Set.mem_singleton_iff.mp hψ with rfl
        simp only [evalScheme_neg, evalScheme_atom, htop_bot, hbot_mid] at hψt; cases hψt
      · exact ⟨{.neg (.neg (.atom p))}, .atom p, fun h ↦ h3 (h.mpr hdne_cl)⟩
    · exact ⟨{.atom p}, .neg (.neg (.atom p)), fun h ↦ h2 (h.mpr hdni_cl)⟩
  · exact ⟨{.atom p, .neg (.atom p)}, .atom q, fun h ↦ h1 (h.mpr hexp_cl)⟩

/-- No valuation scheme makes `ss ∩ tt`-consequence inferentially classical over a nonempty atom
type. -/
theorem not_exists_isInferentiallyClassical_ssInterTt {P : Type*} [Nonempty P] :
    ¬∃ X : ThreeValuedScheme, X.IsInferentiallyClassical .ssInterTt P :=
  fun ⟨X, hX⟩ ↦ not_isInferentiallyClassical_ssInterTt X hX

/-- A valuation scheme makes `ss ∩ tt`-consequence inferentially classical over `P` if and only
if `P` is empty. -/
theorem isInferentiallyClassical_ssInterTt_iff_isEmpty {P : Type*} (X : ThreeValuedScheme) :
    X.IsInferentiallyClassical .ssInterTt P ↔ IsEmpty P :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ not_isInferentiallyClassical_ssInterTt X h,
    fun _ ↦ isInferentiallyClassical_of_isEmpty .ssInterTt X⟩

/-! ### Common Inclusion Lemmas -/

/-- For any Boolean-normal scheme `X` and `k ∈ {ss, tt, st}`, `k`-validity implies classical
validity. -/
theorem classicalEntails_of_schemeEntails_of_isBooleanNormal {P : Type*}
    {k : ThreeValuedConsequence} (hk : k = .ss ∨ k = .tt ∨ k = .st)
    {X : ThreeValuedScheme} (hX : X.IsBooleanNormal)
    {Γ Δ : Set (PropositionalFormula P)} (h : schemeEntails k X Γ Δ) :
    PropositionalFormula.classicalEntails Γ Δ := by
  have hst : schemeEntails .st X Γ Δ := by
    rcases hk with rfl | rfl | rfl
    · exact schemeEntails_st_of_ss h
    · exact schemeEntails_st_of_tt h
    · exact h
  rw [PropositionalFormula.classicalEntails_iff]; intro v hv
  obtain ⟨ψ, hψ, hdes⟩ := (schemeEntails_st_iff X Γ Δ).mp hst (KleeneThreeChain.fromBool ∘ v)
    fun φ hφ ↦ by rw [evalScheme_fromBool hX, hv φ hφ]; rfl
  rw [evalScheme_fromBool hX] at hdes
  cases hval : ψ.evalBool v with
  | false =>
    rw [hval, KleeneThreeChain.fromBool_false] at hdes
    exact absurd hdes KleeneThreeChain.not_isDesignated_bot
  | true => exact ⟨ψ, hψ, hval⟩

/-- For any falsity-collapsible scheme `X` and `k ∈ {ss, st}`, classical validity implies
`k`-validity. -/
theorem schemeEntails_of_classicalEntails_of_isFalsityCollapsible {P : Type*}
    {k : ThreeValuedConsequence} (hk : k = .ss ∨ k = .st)
    {X : ThreeValuedScheme} (hX : X.IsFalsityCollapsible)
    {Γ Δ : Set (PropositionalFormula P)} (h : PropositionalFormula.classicalEntails Γ Δ) :
    schemeEntails k X Γ Δ := by
  have hss : schemeEntails .ss X Γ Δ := by
    rw [schemeEntails_ss_iff]; intro v hv
    obtain ⟨ψ, hψ, hval⟩ := (PropositionalFormula.classicalEntails_iff Γ Δ).mp h
      (fun p ↦ KleeneThreeChain.collapser false (v p)) fun φ hφ ↦ by
        rw [← collapser_false_evalScheme_of_isFalsityCollapsible hX, hv φ hφ,
          KleeneThreeChain.collapser_top]
    rw [← collapser_false_evalScheme_of_isFalsityCollapsible hX,
      KleeneThreeChain.collapser_false_eq_true_iff] at hval
    exact ⟨ψ, hψ, hval⟩
  rcases hk with rfl | rfl <;> [exact hss; exact schemeEntails_st_of_ss hss]

/-- For any truth-collapsible scheme `X` and `k ∈ {tt, st}`, classical validity implies
`k`-validity. -/
theorem schemeEntails_of_classicalEntails_of_isTruthCollapsible {P : Type*}
    {k : ThreeValuedConsequence} (hk : k = .tt ∨ k = .st)
    {X : ThreeValuedScheme} (hX : X.IsTruthCollapsible)
    {Γ Δ : Set (PropositionalFormula P)} (h : PropositionalFormula.classicalEntails Γ Δ) :
    schemeEntails k X Γ Δ := by
  have htt : schemeEntails .tt X Γ Δ := by
    rw [schemeEntails_tt_iff]; intro v hv
    obtain ⟨ψ, hψ, hval⟩ := (PropositionalFormula.classicalEntails_iff Γ Δ).mp h
      (fun p ↦ KleeneThreeChain.collapser true (v p)) fun φ hφ ↦ by
        rw [← collapser_true_evalScheme_of_isTruthCollapsible hX]
        exact (KleeneThreeChain.collapser_true_eq_true_iff _).mpr (hv φ hφ)
    rw [← collapser_true_evalScheme_of_isTruthCollapsible hX,
      KleeneThreeChain.collapser_true_eq_true_iff] at hval
    exact ⟨ψ, hψ, hval⟩
  rcases hk with rfl | rfl <;> [exact htt; exact schemeEntails_st_of_tt htt]

/-! ### Private Classical and Realizability Helpers for Pure Consequence -/

private lemma classicalEntails_conj_pair_empty {P : Type*} {p : P}
    {φ ψ : PropositionalFormula P}
    (h : (φ = .atom p ∧ ψ = .neg (.atom p)) ∨ (φ = .neg (.atom p) ∧ ψ = .atom p)) :
    PropositionalFormula.classicalEntails {.conj φ ψ} ∅ := by
  rw [PropositionalFormula.classicalEntails_iff]; intro v hv
  have hc := hv (.conj φ ψ) rfl; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hc

private lemma classicalEntails_empty_disj_pair {P : Type*} {p : P}
    {φ ψ : PropositionalFormula P}
    (h : (φ = .atom p ∧ ψ = .neg (.atom p)) ∨ (φ = .neg (.atom p) ∧ ψ = .atom p)) :
    PropositionalFormula.classicalEntails ∅ {.disj φ ψ} := by
  rw [PropositionalFormula.classicalEntails_iff]; intro v _
  refine ⟨.disj φ ψ, rfl, ?_⟩; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma evalBool_conj_equiv {P : Type*} {p : P} (v : P → Bool)
    {φ ψ : PropositionalFormula P} (hφ : φ = .atom p ∨ φ = .neg (.neg (.atom p)))
    (hψ : ψ = .atom p ∨ ψ = .neg (.neg (.atom p))) :
    (PropositionalFormula.conj φ ψ).evalBool v = v p := by
  rcases hφ with rfl | rfl <;> rcases hψ with rfl | rfl <;> simp

private lemma evalBool_disj_equiv {P : Type*} {p : P} (v : P → Bool)
    {φ ψ : PropositionalFormula P} (hφ : φ = .atom p ∨ φ = .neg (.neg (.atom p)))
    (hψ : ψ = .atom p ∨ ψ = .neg (.neg (.atom p))) :
    (PropositionalFormula.disj φ ψ).evalBool v = v p := by
  rcases hφ with rfl | rfl <;> rcases hψ with rfl | rfl <;> simp

private lemma classicalEntails_bin_equiv_atom {P : Type*} {p : P}
    (mk : PropositionalFormula P → PropositionalFormula P → PropositionalFormula P)
    (hsame : ∀ v φ ψ, (φ = .atom p ∨ φ = .neg (.neg (.atom p))) →
      (ψ = .atom p ∨ ψ = .neg (.neg (.atom p))) → (mk φ ψ).evalBool v = v p)
    {φ ψ : PropositionalFormula P} (hφ : φ = .atom p ∨ φ = .neg (.neg (.atom p)))
    (hψ : ψ = .atom p ∨ ψ = .neg (.neg (.atom p))) :
    PropositionalFormula.classicalEntails {mk φ ψ} {.atom p} ∧
      PropositionalFormula.classicalEntails {.atom p} {mk φ ψ} := by
  rw [PropositionalFormula.classicalEntails_iff, PropositionalFormula.classicalEntails_iff]
  refine ⟨fun v hv ↦ ⟨.atom p, rfl, by simpa [hsame v φ ψ hφ hψ] using hv (mk φ ψ) rfl⟩,
    fun v hv ↦ ⟨mk φ ψ, rfl, by simpa [hsame v φ ψ hφ hψ] using hv (.atom p) rfl⟩⟩

private lemma realize_falsity_opp {P : Type*} (X : ThreeValuedScheme) (p : P)
    (hnt : X.negOp .top ≠ .top) (hm : X.negOp .mid = .top) (hb : X.negOp .bot = .top)
    {x y : KleeneThreeChain}
    (hxy : KleeneThreeChain.collapser false x ≠ KleeneThreeChain.collapser false y) :
    ∃ c φ ψ, evalScheme X (fun _ ↦ c) φ = x ∧ evalScheme X (fun _ ↦ c) ψ = y ∧
      ((φ = .atom p ∧ ψ = .neg (.atom p)) ∨ (φ = .neg (.atom p) ∧ ψ = .atom p)) := by
  cases htop : X.negOp .top with
  | top => exact absurd htop hnt
  | bot =>
    cases x <;> cases y <;> simp at hxy
    · exact ⟨.bot, .atom p, .neg (.atom p), rfl, hb, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.mid, .atom p, .neg (.atom p), rfl, hm, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.top, .atom p, .neg (.atom p), rfl, htop, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.mid, .neg (.atom p), .atom p, hm, rfl, Or.inr ⟨rfl, rfl⟩⟩
  | mid =>
    cases x <;> cases y <;> simp at hxy
    · exact ⟨.bot, .atom p, .neg (.atom p), rfl, hb, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.mid, .atom p, .neg (.atom p), rfl, hm, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.bot, .neg (.atom p), .atom p, hb, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨.top, .atom p, .neg (.atom p), rfl, htop, Or.inl ⟨rfl, rfl⟩⟩

private lemma realize_falsity_both_false {P : Type*} (X : ThreeValuedScheme) (p : P)
    (hnt : X.negOp .top ≠ .top) (hm : X.negOp .mid = .top) (hb : X.negOp .bot = .top)
    {x y : KleeneThreeChain} (hx : KleeneThreeChain.collapser false x = false)
    (hy : KleeneThreeChain.collapser false y = false) :
    ∃ c φ ψ, c ≠ .top ∧ evalScheme X (fun _ ↦ c) φ = x ∧
      evalScheme X (fun _ ↦ c) ψ = y ∧ (φ = .atom p ∨ φ = .neg (.neg (.atom p))) ∧
      (ψ = .atom p ∨ ψ = .neg (.neg (.atom p))) := by
  cases htop : X.negOp .top with
  | top => exact absurd htop hnt
  | bot =>
    cases x <;> cases y <;> simp at hx hy
    · exact ⟨.bot, .atom p, .atom p, by decide, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨.mid, .neg (.neg (.atom p)), .atom p, by decide,
        by simp [hm, htop], rfl, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨.mid, .atom p, .neg (.neg (.atom p)), by decide,
        rfl, by simp [hm, htop], Or.inl rfl, Or.inr rfl⟩
    · exact ⟨.mid, .atom p, .atom p, by decide, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
  | mid =>
    cases x <;> cases y <;> simp at hx hy
    · exact ⟨.bot, .atom p, .atom p, by decide, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨.bot, .atom p, .neg (.neg (.atom p)), by decide,
        rfl, by simp [hb, htop], Or.inl rfl, Or.inr rfl⟩
    · exact ⟨.bot, .neg (.neg (.atom p)), .atom p, by decide,
        by simp [hb, htop], rfl, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨.mid, .atom p, .atom p, by decide, rfl, rfl, Or.inl rfl, Or.inl rfl⟩

private lemma realize_truth_opp {P : Type*} (X : ThreeValuedScheme) (p : P)
    (ht : X.negOp .top = .bot) (hm : X.negOp .mid = .bot) {x y : KleeneThreeChain}
    (hxy : KleeneThreeChain.collapser true x ≠ KleeneThreeChain.collapser true y) :
    ∃ c φ ψ, evalScheme X (fun _ ↦ c) φ = x ∧ evalScheme X (fun _ ↦ c) ψ = y ∧
      ((φ = .atom p ∧ ψ = .neg (.atom p)) ∨ (φ = .neg (.atom p) ∧ ψ = .atom p)) := by
  cases x <;> cases y <;> simp at hxy
  · exact ⟨.mid, .neg (.atom p), .atom p, hm, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨.top, .neg (.atom p), .atom p, ht, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨.mid, .atom p, .neg (.atom p), rfl, hm, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨.top, .atom p, .neg (.atom p), rfl, ht, Or.inl ⟨rfl, rfl⟩⟩

private lemma realize_truth_both_true {P : Type*} (X : ThreeValuedScheme) (p : P)
    (ht : X.negOp .top = .bot) (hm : X.negOp .mid = .bot) (hnb : X.negOp .bot ≠ .bot)
    {x y : KleeneThreeChain} (hx : KleeneThreeChain.collapser true x = true)
    (hy : KleeneThreeChain.collapser true y = true) :
    ∃ c φ ψ, c.IsDesignated ∧ evalScheme X (fun _ ↦ c) φ = x ∧
      evalScheme X (fun _ ↦ c) ψ = y ∧ (φ = .atom p ∨ φ = .neg (.neg (.atom p))) ∧
      (ψ = .atom p ∨ ψ = .neg (.neg (.atom p))) := by
  cases hbot : X.negOp .bot with
  | bot => exact absurd hbot hnb
  | mid =>
    cases x <;> cases y <;> simp at hx hy
    · exact ⟨.mid, .atom p, .atom p, KleeneThreeChain.isDesignated_mid,
        rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨.top, .neg (.neg (.atom p)), .atom p, KleeneThreeChain.isDesignated_top,
        by simp [ht, hbot], rfl, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨.top, .atom p, .neg (.neg (.atom p)), KleeneThreeChain.isDesignated_top,
        rfl, by simp [ht, hbot], Or.inl rfl, Or.inr rfl⟩
    · exact ⟨.top, .atom p, .atom p, KleeneThreeChain.isDesignated_top,
        rfl, rfl, Or.inl rfl, Or.inl rfl⟩
  | top =>
    cases x <;> cases y <;> simp at hx hy
    · exact ⟨.mid, .atom p, .atom p, KleeneThreeChain.isDesignated_mid,
        rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨.mid, .atom p, .neg (.neg (.atom p)), KleeneThreeChain.isDesignated_mid,
        rfl, by simp [hm, hbot], Or.inl rfl, Or.inr rfl⟩
    · exact ⟨.mid, .neg (.neg (.atom p)), .atom p, KleeneThreeChain.isDesignated_mid,
        by simp [hm, hbot], rfl, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨.top, .atom p, .atom p, KleeneThreeChain.isDesignated_top,
        rfl, rfl, Or.inl rfl, Or.inl rfl⟩

/-! ### Characterization of `ss` via Falsity-Collapsibility -/

/-- For any falsity-collapsible scheme `X`, `ss`-validity implies classical validity. -/
theorem classicalEntails_of_schemeEntails_ss_of_isFalsityCollapsible {P : Type*}
    {X : ThreeValuedScheme} (hX : X.IsFalsityCollapsible)
    {Γ Δ : Set (PropositionalFormula P)} (h : schemeEntails .ss X Γ Δ) :
    PropositionalFormula.classicalEntails Γ Δ := by
  rw [PropositionalFormula.classicalEntails_iff]; intro v hv
  obtain ⟨ψ, hψ, htop⟩ := (schemeEntails_ss_iff X Γ Δ).mp h (KleeneThreeChain.fromBool ∘ v)
    fun φ hφ ↦ by
      rw [← KleeneThreeChain.collapser_false_eq_true_iff,
        collapser_false_evalScheme_of_isFalsityCollapsible hX]
      simpa using hv φ hφ
  have hcol : KleeneThreeChain.collapser false (evalScheme X (KleeneThreeChain.fromBool ∘ v) ψ) =
      true := by rw [htop, KleeneThreeChain.collapser_top]
  rw [collapser_false_evalScheme_of_isFalsityCollapsible hX] at hcol
  exact ⟨ψ, hψ, by simpa using hcol⟩

/-- Every falsity-collapsible valuation scheme is inferentially classical under `ss`. -/
theorem isInferentiallyClassical_ss_of_isFalsityCollapsible {P : Type*}
    {X : ThreeValuedScheme} (hX : X.IsFalsityCollapsible) :
    X.IsInferentiallyClassical .ss P := by
  rw [ThreeValuedScheme.isInferentiallyClassical_iff]; intro Γ Δ
  exact ⟨classicalEntails_of_schemeEntails_ss_of_isFalsityCollapsible hX,
    schemeEntails_of_classicalEntails_of_isFalsityCollapsible (Or.inl rfl) hX⟩

private lemma falsity_bin_same_of_ss {P : Type*} {X : ThreeValuedScheme} (p : P)
    (hcl : ∀ Γ Δ : Set (PropositionalFormula P),
      schemeEntails .ss X Γ Δ ↔ PropositionalFormula.classicalEntails Γ Δ)
    (hnt : X.negOp .top ≠ .top) (hm : X.negOp .mid = .top) (hb : X.negOp .bot = .top)
    (op : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain)
    (mk : PropositionalFormula P → PropositionalFormula P → PropositionalFormula P)
    (heval : ∀ v φ ψ, evalScheme X v (mk φ ψ) = op (evalScheme X v φ) (evalScheme X v ψ))
    (hsame : ∀ v φ ψ, (φ = .atom p ∨ φ = .neg (.neg (.atom p))) →
      (ψ = .atom p ∨ ψ = .neg (.neg (.atom p))) → (mk φ ψ).evalBool v = v p)
    {x y : KleeneThreeChain}
    (hxy : KleeneThreeChain.collapser false x = KleeneThreeChain.collapser false y) :
    KleeneThreeChain.collapser false (op x y) = KleeneThreeChain.collapser false x := by
  cases hx : KleeneThreeChain.collapser false x
  · have hy := hxy.symm.trans hx
    rw [Bool.eq_false_iff, ne_eq, KleeneThreeChain.collapser_false_eq_true_iff]; intro htop
    obtain ⟨c, φ, ψ, hc, hφ, hψ, hφf, hψf⟩ := realize_falsity_both_false X p hnt hm hb hx hy
    have hss := (hcl {mk φ ψ} {.atom p}).mpr
      (classicalEntails_bin_equiv_atom mk hsame hφf hψf).1
    obtain ⟨ψ', hψ', hψ't⟩ := (schemeEntails_ss_iff _ _ _).mp hss (fun _ ↦ c) fun γ hγ ↦ by
      rcases Set.mem_singleton_iff.mp hγ with rfl; rw [heval, hφ, hψ, htop]
    rcases Set.mem_singleton_iff.mp hψ' with rfl; exact hc hψ't
  · have hy := hxy.symm.trans hx
    rw [KleeneThreeChain.collapser_false_eq_true_iff] at hx hy ⊢; subst hx; subst hy
    have hss := (hcl {.atom p} {mk (.atom p) (.atom p)}).mpr
      (classicalEntails_bin_equiv_atom mk hsame (Or.inl rfl) (Or.inl rfl)).2
    obtain ⟨ψ', hψ', hψ't⟩ := (schemeEntails_ss_iff _ _ _).mp hss (fun _ ↦ .top) fun γ hγ ↦ by
      rcases Set.mem_singleton_iff.mp hγ with rfl; rfl
    rcases Set.mem_singleton_iff.mp hψ' with rfl; simpa [heval] using hψ't

private lemma falsityCollapsible_conj_and_disj_of_ss {P : Type*} {X : ThreeValuedScheme} (p : P)
    (hcl : ∀ Γ Δ : Set (PropositionalFormula P),
      schemeEntails .ss X Γ Δ ↔ PropositionalFormula.classicalEntails Γ Δ)
    (hnt : X.negOp .top ≠ .top) (hm : X.negOp .mid = .top) (hb : X.negOp .bot = .top) :
    KleeneThreeChain.IsCollapsibleBinary false X.conjOp (· && ·) ∧
      KleeneThreeChain.IsCollapsibleBinary false X.disjOp (· || ·) := by
  rw [KleeneThreeChain.isCollapsibleBinary_iff, KleeneThreeChain.isCollapsibleBinary_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hxy : KleeneThreeChain.collapser false x = KleeneThreeChain.collapser false y
    · rw [falsity_bin_same_of_ss p hcl hnt hm hb X.conjOp .conj
        (fun _ _ _ ↦ rfl) (fun v _ _ ↦ evalBool_conj_equiv v) hxy, ← hxy, Bool.and_self]
    · have hf : (KleeneThreeChain.collapser false x &&
          KleeneThreeChain.collapser false y) = false := by
        cases x <;> cases y <;> simp at hxy ⊢
      rw [hf, Bool.eq_false_iff, ne_eq, KleeneThreeChain.collapser_false_eq_true_iff]; intro htop
      obtain ⟨c, φ, ψ, hφ, hψ, hpair⟩ := realize_falsity_opp X p hnt hm hb hxy
      have hss := (hcl {.conj φ ψ} ∅).mpr (classicalEntails_conj_pair_empty hpair)
      obtain ⟨_, hmem, _⟩ := (schemeEntails_ss_iff _ _ _).mp hss (fun _ ↦ c) fun γ hγ ↦ by
        rcases Set.mem_singleton_iff.mp hγ with rfl; simp [hφ, hψ, htop]
      exact hmem
  · by_cases hxy : KleeneThreeChain.collapser false x = KleeneThreeChain.collapser false y
    · rw [falsity_bin_same_of_ss p hcl hnt hm hb X.disjOp .disj
        (fun _ _ _ ↦ rfl) (fun v _ _ ↦ evalBool_disj_equiv v) hxy, ← hxy, Bool.or_self]
    · have ht : (KleeneThreeChain.collapser false x ||
          KleeneThreeChain.collapser false y) = true := by
        cases x <;> cases y <;> simp at hxy ⊢
      rw [ht, KleeneThreeChain.collapser_false_eq_true_iff]
      obtain ⟨c, φ, ψ, hφ, hψ, hpair⟩ := realize_falsity_opp X p hnt hm hb hxy
      have hss := (hcl ∅ {.disj φ ψ}).mpr (classicalEntails_empty_disj_pair hpair)
      obtain ⟨ψ', hψ', hψ't⟩ :=
        (schemeEntails_ss_iff _ _ _).mp hss (fun _ ↦ c) fun _ hm ↦ False.elim hm
      rcases Set.mem_singleton_iff.mp hψ' with rfl; simpa [hφ, hψ] using hψ't

/-- Every scheme that is inferentially classical under `ss` over a nonempty atom type is
falsity-collapsible. -/
theorem isFalsityCollapsible_of_isInferentiallyClassical_ss {P : Type*} [Nonempty P]
    {X : ThreeValuedScheme} (hX : X.IsInferentiallyClassical .ss P) :
    X.IsFalsityCollapsible := by
  obtain ⟨p⟩ := ‹Nonempty P›
  have hcl := (ThreeValuedScheme.isInferentiallyClassical_iff .ss P X).mp hX
  have hnt : X.negOp .top ≠ .top := by
    intro htop
    have hss := (hcl {.atom p, .neg (.atom p)} ∅).mpr (classicalEntails_atom_neg_empty p)
    obtain ⟨_, hmem, _⟩ := (schemeEntails_ss_iff _ _ _).mp hss (fun _ ↦ .top) fun φ hφ ↦ by
      rcases Set.mem_insert_iff.mp hφ with rfl | hφ'
      · rfl
      · rcases Set.mem_singleton_iff.mp hφ' with rfl; exact htop
    exact hmem
  have hnm : ∀ c : KleeneThreeChain, c ≠ .top → X.negOp c = .top := fun c hc ↦ by
    have hss := (hcl ∅ {.atom p, .neg (.atom p)}).mpr (classicalEntails_empty_atom_neg p)
    obtain ⟨ψ, hψ, htop⟩ :=
      (schemeEntails_ss_iff _ _ _).mp hss (fun _ ↦ c) fun _ hm ↦ False.elim hm
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ'
    · exact absurd htop hc
    · rcases Set.mem_singleton_iff.mp hψ' with rfl; exact htop
  have hm := hnm .mid (by decide); have hb := hnm .bot (by decide)
  rw [ThreeValuedScheme.isFalsityCollapsible_iff]
  refine ⟨?_, falsityCollapsible_conj_and_disj_of_ss p hcl hnt hm hb⟩
  rw [KleeneThreeChain.isCollapsibleUnary_iff]; intro x
  cases x with
  | bot => simp [hb]
  | mid => simp [hm]
  | top =>
    simp only [KleeneThreeChain.collapser_top, Bool.not_true]
    exact Bool.eq_false_iff.mpr fun h ↦ hnt ((KleeneThreeChain.collapser_false_eq_true_iff _).mp h)

/-- Over any nonempty atom type `P`, a valuation scheme is inferentially classical under `ss` if
and only if it is falsity-collapsible. -/
theorem isInferentiallyClassical_ss_iff {P : Type*} [Nonempty P] (X : ThreeValuedScheme) :
    X.IsInferentiallyClassical .ss P ↔ X.IsFalsityCollapsible :=
  ⟨isFalsityCollapsible_of_isInferentiallyClassical_ss,
    isInferentiallyClassical_ss_of_isFalsityCollapsible⟩

/-! ### Characterization of `tt` via Truth-Collapsibility -/

/-- For any truth-collapsible scheme `X`, `tt`-validity implies classical validity. -/
theorem classicalEntails_of_schemeEntails_tt_of_isTruthCollapsible {P : Type*}
    {X : ThreeValuedScheme} (hX : X.IsTruthCollapsible)
    {Γ Δ : Set (PropositionalFormula P)} (h : schemeEntails .tt X Γ Δ) :
    PropositionalFormula.classicalEntails Γ Δ := by
  rw [PropositionalFormula.classicalEntails_iff]; intro v hv
  obtain ⟨ψ, hψ, hdes⟩ := (schemeEntails_tt_iff X Γ Δ).mp h (KleeneThreeChain.fromBool ∘ v)
    fun φ hφ ↦ by
      rw [← KleeneThreeChain.collapser_true_eq_true_iff,
        collapser_true_evalScheme_of_isTruthCollapsible hX]
      simpa using hv φ hφ
  have hcol : KleeneThreeChain.collapser true (evalScheme X (KleeneThreeChain.fromBool ∘ v) ψ) =
      true := (KleeneThreeChain.collapser_true_eq_true_iff _).mpr hdes
  rw [collapser_true_evalScheme_of_isTruthCollapsible hX] at hcol
  exact ⟨ψ, hψ, by simpa using hcol⟩

/-- Every truth-collapsible valuation scheme is inferentially classical under `tt`. -/
theorem isInferentiallyClassical_tt_of_isTruthCollapsible {P : Type*}
    {X : ThreeValuedScheme} (hX : X.IsTruthCollapsible) :
    X.IsInferentiallyClassical .tt P := by
  rw [ThreeValuedScheme.isInferentiallyClassical_iff]; intro Γ Δ
  exact ⟨classicalEntails_of_schemeEntails_tt_of_isTruthCollapsible hX,
    schemeEntails_of_classicalEntails_of_isTruthCollapsible (Or.inl rfl) hX⟩

private lemma truth_bin_same_of_tt {P : Type*} {X : ThreeValuedScheme} (p : P)
    (hcl : ∀ Γ Δ : Set (PropositionalFormula P),
      schemeEntails .tt X Γ Δ ↔ PropositionalFormula.classicalEntails Γ Δ)
    (ht : X.negOp .top = .bot) (hm : X.negOp .mid = .bot) (hnb : X.negOp .bot ≠ .bot)
    (op : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain)
    (mk : PropositionalFormula P → PropositionalFormula P → PropositionalFormula P)
    (heval : ∀ v φ ψ, evalScheme X v (mk φ ψ) = op (evalScheme X v φ) (evalScheme X v ψ))
    (hsame : ∀ v φ ψ, (φ = .atom p ∨ φ = .neg (.neg (.atom p))) →
      (ψ = .atom p ∨ ψ = .neg (.neg (.atom p))) → (mk φ ψ).evalBool v = v p)
    {x y : KleeneThreeChain}
    (hxy : KleeneThreeChain.collapser true x = KleeneThreeChain.collapser true y) :
    KleeneThreeChain.collapser true (op x y) = KleeneThreeChain.collapser true x := by
  cases hx : KleeneThreeChain.collapser true x
  · have hy := hxy.symm.trans hx
    have hxb : x = .bot := by cases x <;> simp_all
    have hyb : y = .bot := by cases y <;> simp_all
    subst hxb; subst hyb
    rw [Bool.eq_false_iff, ne_eq, KleeneThreeChain.collapser_true_eq_true_iff]; intro hdes
    have htt := (hcl {mk (.atom p) (.atom p)} {.atom p}).mpr
      (classicalEntails_bin_equiv_atom mk hsame (Or.inl rfl) (Or.inl rfl)).1
    obtain ⟨ψ', hψ', hψ'd⟩ := (schemeEntails_tt_iff _ _ _).mp htt (fun _ ↦ .bot) fun γ hγ ↦ by
      rcases Set.mem_singleton_iff.mp hγ with rfl; simpa [heval] using hdes
    rcases Set.mem_singleton_iff.mp hψ' with rfl; exact KleeneThreeChain.not_isDesignated_bot hψ'd
  · have hy := hxy.symm.trans hx
    rw [KleeneThreeChain.collapser_true_eq_true_iff]
    obtain ⟨c, φ, ψ, hc, hφ, hψ, hφt, hψt⟩ := realize_truth_both_true X p ht hm hnb hx hy
    have htt := (hcl {.atom p} {mk φ ψ}).mpr
      (classicalEntails_bin_equiv_atom mk hsame hφt hψt).2
    obtain ⟨ψ', hψ', hψ'd⟩ := (schemeEntails_tt_iff _ _ _).mp htt (fun _ ↦ c) fun γ hγ ↦ by
      rcases Set.mem_singleton_iff.mp hγ with rfl; exact hc
    rcases Set.mem_singleton_iff.mp hψ' with rfl; simpa [heval, hφ, hψ] using hψ'd

private lemma truthCollapsible_conj_and_disj_of_tt {P : Type*} {X : ThreeValuedScheme} (p : P)
    (hcl : ∀ Γ Δ : Set (PropositionalFormula P),
      schemeEntails .tt X Γ Δ ↔ PropositionalFormula.classicalEntails Γ Δ)
    (ht : X.negOp .top = .bot) (hm : X.negOp .mid = .bot) (hnb : X.negOp .bot ≠ .bot) :
    KleeneThreeChain.IsCollapsibleBinary true X.conjOp (· && ·) ∧
      KleeneThreeChain.IsCollapsibleBinary true X.disjOp (· || ·) := by
  rw [KleeneThreeChain.isCollapsibleBinary_iff, KleeneThreeChain.isCollapsibleBinary_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hxy : KleeneThreeChain.collapser true x = KleeneThreeChain.collapser true y
    · rw [truth_bin_same_of_tt p hcl ht hm hnb X.conjOp .conj
        (fun _ _ _ ↦ rfl) (fun v _ _ ↦ evalBool_conj_equiv v) hxy, ← hxy, Bool.and_self]
    · have hf : (KleeneThreeChain.collapser true x &&
          KleeneThreeChain.collapser true y) = false := by
        cases x <;> cases y <;> simp at hxy ⊢
      rw [hf, Bool.eq_false_iff, ne_eq, KleeneThreeChain.collapser_true_eq_true_iff]; intro hdes
      obtain ⟨c, φ, ψ, hφ, hψ, hpair⟩ := realize_truth_opp X p ht hm hxy
      have htt := (hcl {.conj φ ψ} ∅).mpr (classicalEntails_conj_pair_empty hpair)
      obtain ⟨_, hmem, _⟩ := (schemeEntails_tt_iff _ _ _).mp htt (fun _ ↦ c) fun γ hγ ↦ by
        rcases Set.mem_singleton_iff.mp hγ with rfl; simpa [hφ, hψ] using hdes
      exact hmem
  · by_cases hxy : KleeneThreeChain.collapser true x = KleeneThreeChain.collapser true y
    · rw [truth_bin_same_of_tt p hcl ht hm hnb X.disjOp .disj
        (fun _ _ _ ↦ rfl) (fun v _ _ ↦ evalBool_disj_equiv v) hxy, ← hxy, Bool.or_self]
    · have htr : (KleeneThreeChain.collapser true x ||
          KleeneThreeChain.collapser true y) = true := by
        cases x <;> cases y <;> simp at hxy ⊢
      rw [htr, KleeneThreeChain.collapser_true_eq_true_iff]
      obtain ⟨c, φ, ψ, hφ, hψ, hpair⟩ := realize_truth_opp X p ht hm hxy
      have htt := (hcl ∅ {.disj φ ψ}).mpr (classicalEntails_empty_disj_pair hpair)
      obtain ⟨ψ', hψ', hψ'd⟩ :=
        (schemeEntails_tt_iff _ _ _).mp htt (fun _ ↦ c) fun _ hm ↦ False.elim hm
      rcases Set.mem_singleton_iff.mp hψ' with rfl; simpa [hφ, hψ] using hψ'd

/-- Every scheme that is inferentially classical under `tt` over a nonempty atom type is
truth-collapsible. -/
theorem isTruthCollapsible_of_isInferentiallyClassical_tt {P : Type*} [Nonempty P]
    {X : ThreeValuedScheme} (hX : X.IsInferentiallyClassical .tt P) :
    X.IsTruthCollapsible := by
  obtain ⟨p⟩ := ‹Nonempty P›
  have hcl := (ThreeValuedScheme.isInferentiallyClassical_iff .tt P X).mp hX
  have hnb : X.negOp .bot ≠ .bot := by
    intro hbot
    have htt := (hcl ∅ {.atom p, .neg (.atom p)}).mpr (classicalEntails_empty_atom_neg p)
    obtain ⟨ψ, hψ, hdes⟩ :=
      (schemeEntails_tt_iff _ _ _).mp htt (fun _ ↦ .bot) fun _ hm ↦ False.elim hm
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ'
    · exact KleeneThreeChain.not_isDesignated_bot hdes
    · rcases Set.mem_singleton_iff.mp hψ' with rfl
      simp only [evalScheme_neg, evalScheme_atom, hbot] at hdes
      exact KleeneThreeChain.not_isDesignated_bot hdes
  have hdes_bot : ∀ c : KleeneThreeChain, c.IsDesignated → X.negOp c = .bot := fun c hc ↦ by
    by_contra hnc
    have hdes := (KleeneThreeChain.isDesignated_iff_ne_bot _).mpr hnc
    have htt := (hcl {.atom p, .neg (.atom p)} ∅).mpr (classicalEntails_atom_neg_empty p)
    obtain ⟨_, hmem, _⟩ := (schemeEntails_tt_iff _ _ _).mp htt (fun _ ↦ c) fun φ hφ ↦ by
      rcases Set.mem_insert_iff.mp hφ with rfl | hφ'
      · exact hc
      · rcases Set.mem_singleton_iff.mp hφ' with rfl; exact hdes
    exact hmem
  have ht := hdes_bot .top KleeneThreeChain.isDesignated_top
  have hm := hdes_bot .mid KleeneThreeChain.isDesignated_mid
  rw [ThreeValuedScheme.isTruthCollapsible_iff]
  refine ⟨?_, truthCollapsible_conj_and_disj_of_tt p hcl ht hm hnb⟩
  rw [KleeneThreeChain.isCollapsibleUnary_iff]; intro x
  cases x with
  | bot =>
    simp only [KleeneThreeChain.collapser_bot, Bool.not_false]
    exact (KleeneThreeChain.collapser_true_eq_true_iff _).mpr
      ((KleeneThreeChain.isDesignated_iff_ne_bot _).mpr hnb)
  | mid => simp [hm]
  | top => simp [ht]

/-- Over any nonempty atom type `P`, a valuation scheme is inferentially classical under `tt` if
and only if it is truth-collapsible. -/
theorem isInferentiallyClassical_tt_iff {P : Type*} [Nonempty P] (X : ThreeValuedScheme) :
    X.IsInferentiallyClassical .tt P ↔ X.IsTruthCollapsible :=
  ⟨isTruthCollapsible_of_isInferentiallyClassical_tt,
    isInferentiallyClassical_tt_of_isTruthCollapsible⟩

/-! ### Concrete `ℕ`-Domain Separation Witnesses Against `st` -/

/-- Falsity-collapsible valuation scheme `(neg, · ⊓ ·, · ⊔ ·)` mapping `.top ↦ .mid` and
`.mid, .bot ↦ .top`, failing Boolean normality at `.top`. -/
def falsityCollapsibleNonNormalScheme : ThreeValuedScheme :=
  ⟨fun | .top => .mid | _ => .top, (· ⊓ ·), (· ⊔ ·)⟩

/-- Definitional unfolding of `falsityCollapsibleNonNormalScheme`. -/
theorem falsityCollapsibleNonNormalScheme_def :
    falsityCollapsibleNonNormalScheme =
      ⟨fun | .top => .mid | _ => .top, (· ⊓ ·), (· ⊔ ·)⟩ := rfl

/-- Negation table of `falsityCollapsibleNonNormalScheme`. -/
@[simp, grind =] lemma falsityCollapsibleNonNormalScheme_negOp (x : KleeneThreeChain) :
    falsityCollapsibleNonNormalScheme.negOp x = match x with | .top => .mid | _ => .top := rfl

/-- Conjunction table of `falsityCollapsibleNonNormalScheme`. -/
@[simp, grind =] lemma falsityCollapsibleNonNormalScheme_conjOp :
    falsityCollapsibleNonNormalScheme.conjOp = (· ⊓ ·) := rfl

/-- Disjunction table of `falsityCollapsibleNonNormalScheme`. -/
@[simp, grind =] lemma falsityCollapsibleNonNormalScheme_disjOp :
    falsityCollapsibleNonNormalScheme.disjOp = (· ⊔ ·) := rfl

/-- Concrete separation witness on `ℕ`: `falsityCollapsibleNonNormalScheme` is falsity-collapsible
and non-Boolean-normal, hence inferentially classical under `ss` for `ℕ`, yet fails inferential
classicality under `st` for `ℕ`. -/
theorem falsityCollapsibleNonNormalScheme_sep_st_nat :
    ¬falsityCollapsibleNonNormalScheme.IsBooleanNormal ∧
      falsityCollapsibleNonNormalScheme.IsFalsityCollapsible ∧
      falsityCollapsibleNonNormalScheme.IsInferentiallyClassical .ss ℕ ∧
      ¬falsityCollapsibleNonNormalScheme.IsInferentiallyClassical .st ℕ := by
  have hnb : ¬falsityCollapsibleNonNormalScheme.IsBooleanNormal := by decide
  have hfc : falsityCollapsibleNonNormalScheme.IsFalsityCollapsible := by decide
  refine ⟨hnb, hfc, isInferentiallyClassical_ss_of_isFalsityCollapsible hfc, fun hst ↦ ?_⟩
  have hst' := ((ThreeValuedScheme.isInferentiallyClassical_iff .st ℕ
    falsityCollapsibleNonNormalScheme).mp hst) {.atom 0} {.neg (.atom 0)}
  have hvalid : schemeEntails .st falsityCollapsibleNonNormalScheme {.atom 0} {.neg (.atom 0)} := by
    rw [schemeEntails_st_iff]; intro v hv
    have hv0 : v 0 = .top := hv (.atom 0) rfl
    refine ⟨.neg (.atom 0), rfl, ?_⟩
    simp only [evalScheme_neg, evalScheme_atom, hv0, falsityCollapsibleNonNormalScheme_negOp]
    exact KleeneThreeChain.isDesignated_mid
  have hcl := hst'.mp hvalid
  rw [PropositionalFormula.classicalEntails_iff] at hcl
  obtain ⟨ψ, hψ, hval⟩ := hcl (fun _ ↦ true) fun φ hφ ↦ by
    rcases Set.mem_singleton_iff.mp hφ with rfl; rfl
  rcases Set.mem_singleton_iff.mp hψ with rfl; simp at hval

/-- Truth-collapsible valuation scheme `(neg, · ⊓ ·, · ⊔ ·)` mapping `.bot ↦ .mid` and
`.mid, .top ↦ .bot`, failing Boolean normality at `.bot`. -/
def truthCollapsibleNonNormalScheme : ThreeValuedScheme :=
  ⟨fun | .bot => .mid | _ => .bot, (· ⊓ ·), (· ⊔ ·)⟩

/-- Definitional unfolding of `truthCollapsibleNonNormalScheme`. -/
theorem truthCollapsibleNonNormalScheme_def :
    truthCollapsibleNonNormalScheme =
      ⟨fun | .bot => .mid | _ => .bot, (· ⊓ ·), (· ⊔ ·)⟩ := rfl

/-- Negation table of `truthCollapsibleNonNormalScheme`. -/
@[simp, grind =] lemma truthCollapsibleNonNormalScheme_negOp (x : KleeneThreeChain) :
    truthCollapsibleNonNormalScheme.negOp x = match x with | .bot => .mid | _ => .bot := rfl

/-- Conjunction table of `truthCollapsibleNonNormalScheme`. -/
@[simp, grind =] lemma truthCollapsibleNonNormalScheme_conjOp :
    truthCollapsibleNonNormalScheme.conjOp = (· ⊓ ·) := rfl

/-- Disjunction table of `truthCollapsibleNonNormalScheme`. -/
@[simp, grind =] lemma truthCollapsibleNonNormalScheme_disjOp :
    truthCollapsibleNonNormalScheme.disjOp = (· ⊔ ·) := rfl

/-- Concrete separation witness on `ℕ`: `truthCollapsibleNonNormalScheme` is truth-collapsible
and non-Boolean-normal, hence inferentially classical under `tt` for `ℕ`, yet fails inferential
classicality under `st` for `ℕ`. -/
theorem truthCollapsibleNonNormalScheme_sep_st_nat :
    ¬truthCollapsibleNonNormalScheme.IsBooleanNormal ∧
      truthCollapsibleNonNormalScheme.IsTruthCollapsible ∧
      truthCollapsibleNonNormalScheme.IsInferentiallyClassical .tt ℕ ∧
      ¬truthCollapsibleNonNormalScheme.IsInferentiallyClassical .st ℕ := by
  have hnb : ¬truthCollapsibleNonNormalScheme.IsBooleanNormal := by decide
  have htc : truthCollapsibleNonNormalScheme.IsTruthCollapsible := by decide
  refine ⟨hnb, htc, isInferentiallyClassical_tt_of_isTruthCollapsible htc, fun hst ↦ ?_⟩
  have hst' := ((ThreeValuedScheme.isInferentiallyClassical_iff .st ℕ
    truthCollapsibleNonNormalScheme).mp hst) {.neg (.atom 0)} ∅
  have hvalid : schemeEntails .st truthCollapsibleNonNormalScheme {.neg (.atom 0)} ∅ := by
    rw [schemeEntails_st_iff]; intro v hv
    have hv0 := hv (.neg (.atom 0)) rfl
    simp only [evalScheme_neg, evalScheme_atom, truthCollapsibleNonNormalScheme_negOp] at hv0
    cases h : v 0 <;> simp [h] at hv0
  have hcl := hst'.mp hvalid
  rw [PropositionalFormula.classicalEntails_iff] at hcl
  obtain ⟨_, hψ, _⟩ := hcl (fun _ ↦ false) fun φ hφ ↦ by
    rcases Set.mem_singleton_iff.mp hφ with rfl; rfl
  exact hψ

end Papers.arxiv_2312_16035
