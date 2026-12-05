module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Fang Chen, David Chocholatý, Vojtěch
   Havlena, Lukáš Holík, Ondřej Lengál, Juraj Síč, "Z3-Noodler: An Automata-based String Solver
   (Technical Report)", arXiv:2310.08327, https://arxiv.org/abs/2310.08327. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08327.AxiomSaturation
public import Papers.arxiv_2310_08327.Nielsen

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Intended-Domain Non-Vacuity Witnesses

Provides unconditional, non-degenerate joint-hypothesis witnesses for all headline definitions
and theorems across `StringLogic`, `AxiomSaturation`, `Stabilization`, and `Nielsen`.

## Main results

* `extRegex_nondegenerate_witness`: non-trivial extended regular expression over `Fin 2`
  combining Kleene star, intersection, and complement, with concrete positive and negative words.
* `stabilization_nondegenerate_witness`: non-trivial 2-variable, 2-letter stable NFA assignment
  on `x · 0 = 0 · y` with 2-state NFAs accepting `{0}+` (neither empty nor universal).
* `simulation_reduction_nondegenerate_witness`: concrete 3-state `Cslib` NFA over `Fin 2` whose
  accepting-simulation quotient strictly reduces the state count from `3` to `2` while preserving
  its non-trivial accepted language.
* `nielsen_appendixB_nondegenerate_witness`: concrete `Fin 2` witness for `appendixBEq`,
  `fig2CounterAutomaton`, `appendixBLengthFormula`, and `nielsenCounterAutomaton`.
* `substr_nondegenerate_witness`: concrete `Fin 2` witnesses for both interior and end-clipped
  cases of `substrPrefixSuffixSpec`.
-/

public section

namespace Papers.arxiv_2310_08327

open Cslib.Automata Cslib.Automata.Acceptor Cslib.LTS
open scoped Computability Language

/-! ### Non-degenerate `ExtRegex` witness over `Fin 2` -/

/-- Non-empty strings of `0` over `Fin 2`: `0* ∩ {ε}ᶜ`. -/
private def zeroPlusRegex : ExtRegex (Fin 2) :=
  .inter (.star (.char 0)) (.compl .epsilon)

/-- Unconditional non-degenerate witness for `ExtRegex` and `extRegex_isRegular`: over `Fin 2`,
`0* ∩ {ε}ᶜ` is regular, accepts `[0, 0]`, and rejects both `[]` and `[0, 1]`. -/
theorem extRegex_nondegenerate_witness :
    ∃ r : ExtRegex (Fin 2),
      r.denote.IsRegular ∧
      [0, 0] ∈ r.denote ∧
      [] ∉ r.denote ∧
      [0, 1] ∉ r.denote := by
  refine ⟨zeroPlusRegex, extRegex_isRegular zeroPlusRegex, ?_, ?_, ?_⟩
  · simp only [zeroPlusRegex, ExtRegex.denote_inter, ExtRegex.denote_star, ExtRegex.denote_char,
      ExtRegex.denote_compl, ExtRegex.denote_epsilon]
    constructor
    · exact Language.mem_kstar.mpr ⟨[[0], [0]], rfl, by intro w hw; simp at hw; simp [hw]⟩
    · intro h
      change ([0, 0] : List (Fin 2)) = [] at h
      exact absurd h (by decide)
  · simp only [zeroPlusRegex, ExtRegex.denote_inter, ExtRegex.denote_compl, ExtRegex.denote_epsilon]
    intro h
    exact h.2 (by rfl)
  · simp only [zeroPlusRegex, ExtRegex.denote_inter, ExtRegex.denote_star, ExtRegex.denote_char]
    intro h
    have hstar : ([0, 1] : List (Fin 2)) ∈ ({[0]} : Language (Fin 2))∗ := h.1
    rw [Language.mem_kstar] at hstar
    rcases hstar with ⟨L, hflat, hmem⟩
    have h1 : (1 : Fin 2) ∈ [0, 1] := by simp
    rw [hflat, List.mem_flatten] at h1
    rcases h1 with ⟨w, hwL, h1w⟩
    have hw : w = [0] := hmem w hwL
    subst hw
    simp at h1w

/-! ### Non-degenerate `AutomataAssignment` and `IsStable` witness -/

/-- Concrete 2-state `Cslib` NFA over `Fin 2` accepting `{0}+` (all nonempty words of `0`s). -/
private def zeroPlusNFA : NA.FinAcc (Fin 2) (Fin 2) where
  Tr _ a q' := a = 0 ∧ q' = 1
  start := {0}
  accept := {1}

private theorem zeroPlusNFA_mtr_iff :
    ∀ (w : List (Fin 2)) (q q' : Fin 2),
      zeroPlusNFA.MTr q w q' ↔
        (w = [] ∧ q = q') ∨ (w ≠ [] ∧ q' = 1 ∧ ∀ a ∈ w, a = 0)
  | [], q, q' => by
    constructor
    · intro h
      exact Or.inl ⟨rfl, h.nil_eq⟩
    · rintro (⟨_, rfl⟩ | ⟨hne, _⟩)
      · exact MTr.refl
      · exact absurd rfl hne
  | a :: w, q, q' => by
    constructor
    · intro h
      cases h with
      | stepL htr hrest =>
        rcases htr with ⟨rfl, rfl⟩
        rcases (zeroPlusNFA_mtr_iff w 1 q').mp hrest with ⟨rfl, rfl⟩ | ⟨_, rfl, hall⟩
        · exact Or.inr ⟨List.cons_ne_nil _ _, rfl, by simp⟩
        · exact Or.inr ⟨List.cons_ne_nil _ _, rfl, by
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · exact hall b hb'⟩
    · rintro (⟨hnil, _⟩ | ⟨_, rfl, hall⟩)
      · exact absurd hnil (List.cons_ne_nil _ _)
      · have ha : a = 0 := hall a (List.mem_cons_self)
        subst ha
        have hstep : zeroPlusNFA.Tr q 0 1 := ⟨rfl, rfl⟩
        apply MTr.stepL hstep
        rw [zeroPlusNFA_mtr_iff]
        cases w with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons b w' =>
          exact Or.inr ⟨List.cons_ne_nil _ _, rfl, fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)⟩

private theorem mem_zeroPlusNFA_iff (w : List (Fin 2)) :
    w ∈ language zeroPlusNFA ↔ w ≠ [] ∧ ∀ a ∈ w, a = 0 := by
  constructor
  · rintro ⟨q, hq, q', hq', hmtr⟩
    change q = 0 at hq
    change q' = 1 at hq'
    subst hq hq'
    rcases (zeroPlusNFA_mtr_iff w 0 1).mp hmtr with ⟨_, h01⟩ | ⟨hne, _, hall⟩
    · exact absurd h01 (by decide)
    · exact ⟨hne, hall⟩
  · rintro ⟨hne, hall⟩
    refine ⟨0, rfl, 1, rfl, ?_⟩
    rw [zeroPlusNFA_mtr_iff]
    exact Or.inr ⟨hne, rfl, hall⟩

/-- Unconditional non-degenerate witness for `AutomataAssignment`, `IsStable`, and
`solution_length_satisfies_constraints` on the 2-variable equation `x · 0 = 0 · y` over `Fin 2`
with 2-state NFAs accepting `{0}+` (neither empty nor universal). -/
theorem stabilization_nondegenerate_witness :
    ∃ (Aut : AutomataAssignment (Fin 2) XYVar (fun _ ↦ Fin 2))
      (E : WordEqSystem (Fin 2) XYVar)
      (ν : XYVar → List (Fin 2)),
      IsStable E Aut ∧
      E.Satisfies ν ∧
      Aut.Satisfies ν ∧
      ν .x = [0, 0] ∧
      ν .y = [0, 0] ∧
      [] ∉ Aut.lang .x ∧
      [1] ∉ Aut.lang .x := by
  let Aut : AutomataAssignment (Fin 2) XYVar (fun _ ↦ Fin 2) :=
    ⟨fun _ ↦ zeroPlusNFA, fun _ ↦ inferInstance⟩
  let eq : WordEq (Fin 2) XYVar := ([.inl .x, .inr 0], [.inr 0, .inl .y])
  let E : WordEqSystem (Fin 2) XYVar := [eq]
  let ν : XYVar → List (Fin 2) := fun _ ↦ [0, 0]
  refine ⟨Aut, E, ν, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · rw [isStable_iff]
    intro eq' heq'
    simp only [E, List.mem_singleton] at heq'
    subst heq'
    ext w
    simp only [eq, evalTermLang_cons_var, evalTermLang_cons_char, evalTermLang_nil, mul_one]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [AutomataAssignment.lang_eq_language] at hu
      change u ∈ language zeroPlusNFA at hu
      change v = [0] at hv
      subst hv
      rw [mem_zeroPlusNFA_iff] at hu
      cases u with
      | nil => exact absurd rfl hu.1
      | cons b u' =>
        have hb : b = 0 := hu.2 b List.mem_cons_self
        subst hb
        refine ⟨[0], rfl, u' ++ [0], ?_, rfl⟩
        rw [AutomataAssignment.lang_eq_language]
        change u' ++ [0] ∈ language zeroPlusNFA
        rw [mem_zeroPlusNFA_iff]
        refine ⟨by simp, fun c hc ↦ ?_⟩
        rcases List.mem_append.mp hc with hc' | hc'
        · exact hu.2 c (List.mem_cons_of_mem _ hc')
        · simpa using hc'
    · rintro ⟨v, hv, u, hu, rfl⟩
      change v = [0] at hv
      rw [AutomataAssignment.lang_eq_language] at hu
      change u ∈ language zeroPlusNFA at hu
      subst hv
      rw [mem_zeroPlusNFA_iff] at hu
      rcases List.eq_nil_or_concat u with rfl | ⟨u', b, rfl⟩
      · exact absurd rfl hu.1
      have hb : b = 0 := hu.2 b (by simp)
      subst hb
      refine ⟨0 :: u', ?_, [0], rfl, by simp⟩
      rw [AutomataAssignment.lang_eq_language]
      change 0 :: u' ∈ language zeroPlusNFA
      rw [mem_zeroPlusNFA_iff]
      refine ⟨List.cons_ne_nil _ _, fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · rfl
      · exact hu.2 c (by simp [hc'])
  · rw [WordEqSystem.satisfies_iff]
    intro eq' heq'
    simp only [E, List.mem_singleton] at heq'
    subst heq'
    rw [WordEq.satisfies_iff]
    simp [eq, ν]
  · rw [AutomataAssignment.satisfies_iff]
    intro v
    rw [AutomataAssignment.lang_eq_language]
    change [0, 0] ∈ language zeroPlusNFA
    rw [mem_zeroPlusNFA_iff]
    exact ⟨List.cons_ne_nil _ _, by intro a ha; simpa using ha⟩
  · intro h
    rw [AutomataAssignment.lang_eq_language] at h
    change [] ∈ language zeroPlusNFA at h
    exact ((mem_zeroPlusNFA_iff []).mp h).1 rfl
  · intro h
    rw [AutomataAssignment.lang_eq_language] at h
    change [1] ∈ language zeroPlusNFA at h
    have h0 := ((mem_zeroPlusNFA_iff [1]).mp h).2 1 List.mem_cons_self
    exact absurd h0 (by decide)

/-! ### Non-degenerate 3-state NFA simulation reduction witness -/

/-- Concrete 3-state `Cslib` NFA over `Fin 2` where states `1` and `2` are distinct but
accepting-simulation equivalent. -/
private def threeStateNFA : NA.FinAcc (Fin 3) (Fin 2) where
  Tr q a q' :=
    (q = 0 ∧ a = 0 ∧ (q' = 1 ∨ q' = 2)) ∨
    (q = 1 ∧ a = 1 ∧ q' = 1) ∨
    (q = 2 ∧ a = 1 ∧ q' = 2)
  start := {0}
  accept := {1, 2}

/-- Equivalence relation on `Fin 3` merging states `1` and `2` while keeping `0` separate. -/
private def mergeOneTwoSetoid : Setoid (Fin 3) where
  r q₁ q₂ := (q₁ = 0 ∧ q₂ = 0) ∨ (q₁ ≠ 0 ∧ q₂ ≠ 0)
  iseqv :=
    { refl := fun q ↦ by by_cases h : q = 0 <;> simp [h]
      symm := fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨h₂, h₁⟩
      trans := fun h₁₂ h₂₃ ↦ by
        rcases h₁₂ with ⟨rfl, rfl⟩ | ⟨h₁, h₂⟩
        · exact h₂₃
        · rcases h₂₃ with ⟨h20, _⟩ | ⟨_, h₃⟩
          · exact absurd h20 h₂
          · exact Or.inr ⟨h₁, h₃⟩ }

/-- Unconditional non-degenerate witness for `IsAcceptingSimulation`, `quotientNFA_language_eq`,
and `quotientNFA_card_le`: merges two distinct equivalent states in a 3-state NFA, strictly
reducing the state count from `3` to `2` while preserving its non-trivial language. -/
theorem simulation_reduction_nondegenerate_witness :
    ∃ (M : NA.FinAcc (Fin 3) (Fin 2)) (s : Setoid (Fin 3)),
      IsAcceptingSimulation M s.r ∧
      language (quotientNFA M s) = language M ∧
      [0, 1] ∈ language (quotientNFA M s) ∧
      [1] ∉ language (quotientNFA M s) ∧
      Nat.card (Quotient s) = 2 ∧
      Nat.card (Quotient s) < Nat.card (Fin 3) := by
  have hsim : IsAcceptingSimulation threeStateNFA mergeOneTwoSetoid.r := by
    rw [isAcceptingSimulation_iff]
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hrel a q₁' htr
      rcases hrel with ⟨rfl, rfl⟩ | ⟨hq₁, hq₂⟩
      · exact ⟨q₁', htr, mergeOneTwoSetoid.refl q₁'⟩
      · rcases htr with ⟨h10, _⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd h10 hq₁
        · fin_cases q₂
          · exact absurd rfl hq₂
          · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), mergeOneTwoSetoid.refl 1⟩
          · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), Or.inr ⟨by decide, by decide⟩⟩
        · fin_cases q₂
          · exact absurd rfl hq₂
          · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inr ⟨by decide, by decide⟩⟩
          · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), mergeOneTwoSetoid.refl 2⟩
    · intro q₁ q₂ hrel hacc
      rcases hrel with ⟨rfl, rfl⟩ | ⟨_, hq₂⟩
      · exact hacc
      · fin_cases q₂
        · exact absurd rfl hq₂
        · exact Or.inl rfl
        · exact Or.inr rfl
  have hlang : language (quotientNFA threeStateNFA mergeOneTwoSetoid) = language threeStateNFA :=
    quotientNFA_language_eq hsim
  have hmem : [0, 1] ∈ language threeStateNFA := by
    refine ⟨0, rfl, 1, Or.inl rfl, ?_⟩
    apply MTr.stepL (s2 := 1) (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)
    apply MTr.stepL (s2 := 1) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    exact MTr.refl
  have hnotmem : [1] ∉ language threeStateNFA := by
    rintro ⟨q, hq, q', _, hmtr⟩
    change q = 0 at hq
    subst hq
    cases hmtr with
    | stepL htr _ =>
      rcases htr with ⟨_, h10, _⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
      · exact absurd h10 (by decide)
      · exact absurd h01 (by decide)
      · exact absurd h02 (by decide)
  have hcard : Nat.card (Quotient mergeOneTwoSetoid) = 2 := by
    have hlift : ∀ q₁ q₂ : Fin 3, mergeOneTwoSetoid.r q₁ q₂ → (q₁ != 0) = (q₂ != 0) := by
      intro q₁ q₂ h
      rcases h with ⟨rfl, rfl⟩ | ⟨h₁, h₂⟩
      · rfl
      · fin_cases q₁ <;> fin_cases q₂ <;> simp_all
    let e : Quotient mergeOneTwoSetoid ≃ Bool :=
      { toFun := Quotient.lift (fun q : Fin 3 ↦ q != 0) hlift
        invFun := fun b ↦ if b then Quotient.mk mergeOneTwoSetoid 1
          else Quotient.mk mergeOneTwoSetoid 0
        left_inv := fun c ↦ by
          refine Quotient.inductionOn c fun q ↦ ?_
          fin_cases q
          · rfl
          · rfl
          · exact Quotient.sound (Or.inr ⟨by decide, by decide⟩)
        right_inv := fun b ↦ by cases b <;> rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hcard3 : Nat.card (Fin 3) = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨threeStateNFA, mergeOneTwoSetoid, hsim, hlang, by rwa [hlang], by rwa [hlang], hcard,
    by omega⟩

/-! ### Non-degenerate Nielsen, flat counter automaton, and `substr` witnesses -/

/-- Unconditional non-degenerate witness for the Appendix B quadratic equation `xy = ax` over
`Fin 2`, its flat counter automaton, and its length formula (`main.tex:1348-1424`). -/
theorem nielsen_appendixB_nondegenerate_witness :
    ∃ cPos cNeg : XYVar → ℕ,
      cPos .x = 3 ∧ cPos .y = 1 ∧ cNeg .x = 3 ∧ cNeg .y = 2 ∧
      IsQuadraticSystem [appendixBEq (0 : Fin 2)] ∧
      fig2CounterAutomaton.IsFlat ∧
      cPos ∈ fig2CounterAutomaton.acceptedLengths ∧
      cPos ∈ (nielsenCounterAutomaton (appendixBEq (0 : Fin 2))).acceptedLengths ∧
      appendixBLengthFormula (cPos .x) (cPos .y) ∧
      cNeg ∉ fig2CounterAutomaton.acceptedLengths := by
  let a : Fin 2 := 0
  let cPos : XYVar → ℕ := fun v ↦ match v with | .x => 3 | .y => 1
  let cNeg : XYVar → ℕ := fun v ↦ match v with | .x => 3 | .y => 2
  have hcharPos := appendixB_lengths_characterization a cPos
  have hcharNeg := appendixB_lengths_characterization a cNeg
  have hformPos : appendixBLengthFormula (cPos .x) (cPos .y) := by
    rw [appendixBLengthFormula_iff]
    exact ⟨rfl, by omega⟩
  have hfigPos : cPos ∈ fig2CounterAutomaton.acceptedLengths := hcharPos.1.mpr hformPos
  have hsolPos : ∃ ν : XYVar → List (Fin 2),
      (appendixBEq a).Satisfies ν ∧ ∀ v, (ν v).length = cPos v := hcharPos.2.mp hfigPos
  have hnielsenPos : cPos ∈ (nielsenCounterAutomaton (appendixBEq a)).acceptedLengths := by
    rw [nielsenCounterAutomaton_acceptedLengths_eq]
    exact hsolPos
  have hfigNeg : cNeg ∉ fig2CounterAutomaton.acceptedLengths := by
    intro h
    have hf := hcharNeg.1.mp h
    rw [appendixBLengthFormula_iff] at hf
    exact absurd hf.1 (by decide)
  exact ⟨cPos, cNeg, rfl, rfl, rfl, rfl, appendixBEq_system_isQuadratic a,
    fig2CounterAutomaton_isFlat, hfigPos, hnielsenPos, hformPos, hfigNeg⟩

/-- Unconditional non-degenerate witness for `substr_iff_prefix_suffix_spec` over `Fin 2`,
exercising both the strict interior slice (`i = 2, n = 3`) and the end-clipped slice
(`i = 4, n = 5`) on a 6-element word. -/
theorem substr_nondegenerate_witness :
    substrPrefixSuffixSpec ([0, 1, 0, 1, 1, 0] : List (Fin 2)) [0, 1, 1] 2 3 ∧
      substrPrefixSuffixSpec ([0, 1, 0, 1, 1, 0] : List (Fin 2)) [1, 0] 4 5 ∧
      substrPrefixSuffixSpec ([0, 1, 0, 1, 1, 0] : List (Fin 2)) [] (-1) 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← substr_iff_prefix_suffix_spec,
      strSubstr_of_in_bounds (by decide) (by decide) (by decide)]
    rfl
  · rw [← substr_iff_prefix_suffix_spec,
      strSubstr_of_in_bounds (by decide) (by decide) (by decide)]
    rfl
  · rw [← substr_iff_prefix_suffix_spec, strSubstr_eq_nil_of_not_in_bounds (by decide)]

end Papers.arxiv_2310_08327
