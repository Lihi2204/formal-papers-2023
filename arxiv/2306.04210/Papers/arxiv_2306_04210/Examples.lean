module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Boigelot, Pascal Fontaine, Baptiste
   Vergain, "First-Order Quantification over Automata", arXiv:2306.04210,
   https://arxiv.org/abs/2306.04210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04210.Automata
public import Papers.arxiv_2306_04210.Logic
public import Papers.arxiv_2306_04210.Construction
public import Papers.arxiv_2306_04210.Correctness
import Cslib.Foundations.Semantics.LTS.Execution

/-!
# Worked Examples and Section 4.5 Illustration (Figures 1, 2, 3, and 4)

This module formalizes the running examples of Boigelot, Fontaine, and Vergain
(`arXiv:2306.04210`):

* Figure 1(a) (`main.tex:326-347, 374-376`): automaton `fig1aAutomaton` recognizing
  `x₁ < x₂ ∧ X₁(x₂)` in `(ℕ, <)`.
* Figure 1(b) (`main.tex:348-369`): automaton `fig1bAutomaton` recognizing
  `∃ x₂ (x₁ < x₂ ∧ X₁(x₂))` in `(ℕ, <)`.
* Section 4.5 Illustration (`main.tex:800-899`): exact computation of Steps 1–4 languages
  (`cycleLang`, `pairProjLang`, `langU`, `langU'`) on `fig1bAutomaton`, and exact language
  recognition of `∀ x₁ ∃ x₂ (x₁ < x₂ ∧ X₁(x₂))` by both `repairedUniversalAutomaton` and (since
  only `q₂` has a nonempty cycle language here) literal `universalAutomaton`.
* Concrete intended-domain joint non-vacuity witnesses showing non-degeneracy of the main
  correctness theorems (`repairedUniversalAutomaton_language_eq`, `theorem_one_repaired`,
  `theorem_two_repaired`, `theorem_two_literal`).
-/

public section

namespace Papers.arxiv_2306_04210

open Cslib Cslib.Automata Cslib.ωSequence Filter Set
open scoped Cslib.LTS Computability

section FigureOne

/-- Figure 1(a) formula `φ(x₁, x₂, X₁) = x₁ < x₂ ∧ X₁(x₂)` (`main.tex:345, 375`). -/
def fig1aFormula : Formula ltStructure.arity 2 1 :=
  .and (.rel () ![0, 1]) (.memSO 0 1)

/-- Semantics of `fig1aFormula`. -/
theorem satisfies_fig1aFormula (I : Interp 2 1) :
    fig1aFormula.Satisfies ltStructure I ↔ I.fo 0 < I.fo 1 ∧ I.fo 1 ∈ I.so 0 := by
  simp [fig1aFormula, Formula.satisfies_and, satisfies_ltStructure_rel]

/-- Figure 1(a) Büchi automaton (`main.tex:326-347`): states `0, 1, 2` represent `q₀, q₁, q₂`,
with `Q₀ = {0}` and `F = {2}`. -/
def fig1aAutomaton : εBuchi (Fin 3) (TapeSymbol 2 1) where
  Tr s μ t :=
    match μ with
    | none => False
    | some a =>
      match s.1, t.1 with
      | 0, 0 => a.1 0 = false ∧ a.1 1 = false
      | 0, 1 => a.1 0 = true ∧ a.1 1 = false
      | 1, 1 => a.1 0 = false ∧ a.1 1 = false
      | 1, 2 => a.1 0 = false ∧ a.1 1 = true ∧ a.2 0 = true
      | 2, 2 => a.1 0 = false ∧ a.1 1 = false
      | _, _ => False
  start := {0}
  accept := {2}

/-- Figure 1(a) automaton recognizes `modelLang ltStructure fig1aFormula` (`main.tex:374-376`). -/
theorem fig1aAutomaton_language_eq :
    fig1aAutomaton.language = modelLang ltStructure fig1aFormula := by
  apply ωLanguage.mem_ext
  intro w
  rw [εBuchi.mem_language_iff, mem_modelLang_iff]
  constructor
  · rintro ⟨ss, μs, h0, ⟨_, htrans, hreads⟩, hacc⟩
    have hμs : μs = w.map some := by
      have hall : ∀ m, (μs m).isSome := fun m ↦ by
        have hstep := htrans m
        cases hm : μs m with
        | none => simp [fig1aAutomaton, hm] at hstep
        | some _ => simp
      rcases hreads with ⟨idx, hmono, hval, hrange⟩
      have hidx_id : idx = id := by
        apply strictMono_range_eq hmono strictMono_id
        ext m; simp [hrange m (hall m)]
      subst hidx_id
      exact ωSequence.ext fun m ↦ hval m
    subst hμs
    have hss0 : ss 0 = 0 := h0
    have hstep_mono : ∀ m, (ss m).1 ≤ (ss (m + 1)).1 := fun m ↦ by
      have h := htrans m
      generalize h1 : ss m = a at h ⊢
      generalize h2 : ss (m + 1) = b at h ⊢
      fin_cases a <;> fin_cases b <;> simp_all [fig1aAutomaton]
    have hmono_ss : Monotone (fun m ↦ (ss m).1) := monotone_nat_of_le_succ hstep_mono
    obtain ⟨m2, hm2⟩ := Frequently.exists hacc
    have hex_ge1 : ∃ m, 1 ≤ (ss m).1 := ⟨m2, by rw [hm2]; simp⟩
    have hex_ge2 : ∃ m, 2 ≤ (ss m).1 := ⟨m2, by rw [hm2]; simp⟩
    classical
    let t₁ := Nat.find hex_ge1
    let t₂ := Nat.find hex_ge2
    have ht1_ge : 1 ≤ (ss t₁).1 := Nat.find_spec hex_ge1
    have ht2_ge : 2 ≤ (ss t₂).1 := Nat.find_spec hex_ge2
    have ht1_pos : 0 < t₁ := by
      by_contra h; have h0' : t₁ = 0 := by omega
      rw [h0', hss0] at ht1_ge; simp at ht1_ge
    have hlt1 : ∀ m < t₁, ss m = 0 := fun m hm ↦ by
      have hnot := Nat.find_min hex_ge1 hm
      apply Fin.ext; omega
    have hlt2 : ∀ m < t₂, (ss m).1 ≤ 1 := fun m hm ↦ by
      have hnot := Nat.find_min hex_ge2 hm
      omega
    have ht1_eq : ss t₁ = 1 := by
      have hprev := htrans (t₁ - 1)
      rw [hlt1 (t₁ - 1) (by omega), show t₁ - 1 + 1 = t₁ by omega] at hprev
      have h2 := (ss t₁).2
      match hs : ss t₁ with
      | ⟨0, _⟩ => rw [hs] at ht1_ge; simp at ht1_ge
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rw [hs] at hprev; exact False.elim hprev
    have ht1_lt_t2 : t₁ < t₂ := by
      by_contra hge
      push Not at hge
      have := hmono_ss hge
      dsimp only at this
      rw [ht1_eq] at this
      omega
    have hmid1 : ∀ m, t₁ ≤ m → m < t₂ → ss m = 1 := fun m hm1 hm2 ↦ by
      apply Fin.ext
      have hlo := hmono_ss hm1
      dsimp only at hlo
      rw [ht1_eq] at hlo
      have hhi := hlt2 m hm2
      omega
    have hge2_eq : ∀ m, t₂ ≤ m → ss m = 2 := fun m hm ↦ by
      apply Fin.ext
      have hlo := hmono_ss hm
      dsimp only at hlo
      have hhi := (ss m).2
      omega
    let x₁ := t₁ - 1
    let x₂ := t₂ - 1
    have hx_lt : x₁ < x₂ := by omega
    have htr1 := htrans x₁
    rw [hlt1 x₁ (by omega), show x₁ + 1 = t₁ by omega, ht1_eq] at htr1
    have htr2 := htrans x₂
    rw [hmid1 x₂ (by omega) (by omega), show x₂ + 1 = t₂ by omega, hge2_eq t₂ le_rfl] at htr2
    have hvalid : IsValidEncoding w := by
      rw [isValidEncoding_iff]
      intro i
      fin_cases i
      · refine ⟨x₁, htr1.1, fun m hm ↦ ?_⟩
        change (w m).1 0 = true at hm
        by_contra hne
        have hstep := htrans m
        by_cases h1 : m < x₁
        · rw [hlt1 m (by omega), hlt1 (m + 1) (by omega)] at hstep
          rw [hstep.1] at hm; simp at hm
        · by_cases h2 : m < x₂
          · rw [hmid1 m (by omega) (by omega), hmid1 (m + 1) (by omega) (by omega)] at hstep
            rw [hstep.1] at hm; simp at hm
          · by_cases h3 : m = x₂
            · subst h3; rw [htr2.1] at hm; simp at hm
            · rw [hge2_eq m (by omega), hge2_eq (m + 1) (by omega)] at hstep
              rw [hstep.1] at hm; simp at hm
      · refine ⟨x₂, htr2.2.1, fun m hm ↦ ?_⟩
        change (w m).1 1 = true at hm
        by_contra hne
        have hstep := htrans m
        by_cases h1 : m < x₁
        · rw [hlt1 m (by omega), hlt1 (m + 1) (by omega)] at hstep
          rw [hstep.2] at hm; simp at hm
        · by_cases h1e : m = x₁
          · subst h1e; rw [htr1.2] at hm; simp at hm
          · by_cases h2 : m < x₂
            · rw [hmid1 m (by omega) (by omega), hmid1 (m + 1) (by omega) (by omega)] at hstep
              rw [hstep.2] at hm; simp at hm
            · rw [hge2_eq m (by omega), hge2_eq (m + 1) (by omega)] at hstep
              rw [hstep.2] at hm; simp at hm
    refine ⟨decodeInterp w hvalid, ?_, encodeInterp_decodeInterp hvalid⟩
    rw [satisfies_fig1aFormula]
    have hfo0 : (decodeInterp w hvalid).fo 0 = x₁ := (decodeInterp_fo_eq_iff hvalid 0 x₁).mpr htr1.1
    have hfo1 : (decodeInterp w hvalid).fo 1 = x₂ :=
      (decodeInterp_fo_eq_iff hvalid 1 x₂).mpr htr2.2.1
    rw [hfo0, hfo1, mem_decodeInterp_so_iff]
    exact ⟨hx_lt, htr2.2.2⟩
  · rintro ⟨I, hsat, rfl⟩
    rw [satisfies_fig1aFormula] at hsat
    rcases hsat with ⟨hlt, hmem⟩
    let x₁ := I.fo 0
    let x₂ := I.fo 1
    let ss : ωSequence (Fin 3) := ωSequence.mk fun m ↦
      if m ≤ x₁ then 0 else if m ≤ x₂ then 1 else 2
    refine ⟨ss, (encodeInterp I).map some, ?_, ⟨rfl, fun m ↦ ?_, readsWord_map_some _⟩, ?_⟩
    · change ss 0 = 0; simp [ss]
    · change fig1aAutomaton.Tr (ss m) (some (encodeInterp I m)) (ss (m + 1))
      by_cases h1 : m < x₁
      · have hs1 : ss m = 0 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
        have hs2 : ss (m + 1) = 0 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
        rw [hs1, hs2]; exact ⟨by simp; omega, by simp; omega⟩
      · by_cases h1e : m = x₁
        · subst h1e
          have hs1 : ss x₁ = 0 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
          have hs2 : ss (x₁ + 1) = 1 := by
            simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
          rw [hs1, hs2]; exact ⟨by simp [x₁], by simp; omega⟩
        · by_cases h2 : m < x₂
          · have hs1 : ss m = 1 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
            have hs2 : ss (m + 1) = 1 := by
              simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
            rw [hs1, hs2]; exact ⟨by simp; omega, by simp; omega⟩
          · by_cases h2e : m = x₂
            · subst h2e
              have hs1 : ss x₂ = 1 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              have hs2 : ss (x₂ + 1) = 2 := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              rw [hs1, hs2]
              exact ⟨by simp; omega, by simp [x₂],
                (encodeInterp_so_eq_true_iff I x₂ 0).mpr hmem⟩
            · have hs1 : ss m = 2 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              have hs2 : ss (m + 1) = 2 := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              rw [hs1, hs2]; exact ⟨by simp; omega, by simp; omega⟩
    · rw [frequently_atTop]
      intro m
      refine ⟨max m (x₂ + 1), le_max_left _ _, ?_⟩
      change ss (max m (x₂ + 1)) = 2
      simp only [ss, get_fun]; split_ifs <;> first | rfl | omega

/-- Figure 1(b) formula `ψ(x₁, X₁) = ∃ x₂ (x₁ < x₂ ∧ X₁(x₂))` (`main.tex:367`). -/
def fig1bFormula : Formula ltStructure.arity 1 1 :=
  .existsFO 1 fig1aFormula

/-- Semantics of `fig1bFormula`. -/
theorem satisfies_fig1bFormula (I : Interp 1 1) :
    fig1bFormula.Satisfies ltStructure I ↔ ∃ x₂ : ℕ, I.fo 0 < x₂ ∧ x₂ ∈ I.so 0 := by
  have h10 : ∀ (J : Interp 1 1) (m : ℕ), (J.insertFO 1 m).fo 0 = J.fo 0 := fun J m ↦ by
    have : (0 : Fin 2) = (1 : Fin 2).succAbove 0 := rfl
    rw [this, Interp.insertFO_fo_succAbove]
  simp only [fig1bFormula, Formula.satisfies_existsFO, satisfies_fig1aFormula,
    Interp.insertFO_fo_same, h10, Interp.insertFO_so]

/-- Figure 1(b) Büchi automaton (`main.tex:348-369`): obtained from Figure 1(a) by projecting out
tape `x₂`. -/
def fig1bAutomaton : εBuchi (Fin 3) (TapeSymbol 1 1) where
  Tr s μ t :=
    match μ with
    | none => False
    | some a =>
      match s.1, t.1 with
      | 0, 0 => a.1 0 = false
      | 0, 1 => a.1 0 = true
      | 1, 1 => a.1 0 = false
      | 1, 2 => a.1 0 = false ∧ a.2 0 = true
      | 2, 2 => a.1 0 = false
      | _, _ => False
  start := {0}
  accept := {2}

/-- Figure 1(b) automaton recognizes `modelLang ltStructure fig1bFormula`. -/
theorem fig1bAutomaton_language_eq :
    fig1bAutomaton.language = modelLang ltStructure fig1bFormula := by
  apply ωLanguage.mem_ext
  intro w
  rw [εBuchi.mem_language_iff, mem_modelLang_iff]
  constructor
  · rintro ⟨ss, μs, h0, ⟨_, htrans, hreads⟩, hacc⟩
    have hμs : μs = w.map some := by
      have hall : ∀ m, (μs m).isSome := fun m ↦ by
        have hstep := htrans m
        cases hm : μs m with
        | none => simp [fig1bAutomaton, hm] at hstep
        | some _ => simp
      rcases hreads with ⟨idx, hmono, hval, hrange⟩
      have hidx_id : idx = id := by
        apply strictMono_range_eq hmono strictMono_id
        ext m; simp [hrange m (hall m)]
      subst hidx_id
      exact ωSequence.ext fun m ↦ hval m
    subst hμs
    have hss0 : ss 0 = 0 := h0
    have hstep_mono : ∀ m, (ss m).1 ≤ (ss (m + 1)).1 := fun m ↦ by
      have h := htrans m
      generalize h1 : ss m = a at h ⊢
      generalize h2 : ss (m + 1) = b at h ⊢
      fin_cases a <;> fin_cases b <;> simp_all [fig1bAutomaton]
    have hmono_ss : Monotone (fun m ↦ (ss m).1) := monotone_nat_of_le_succ hstep_mono
    obtain ⟨m2, hm2⟩ := Frequently.exists hacc
    have hex_ge1 : ∃ m, 1 ≤ (ss m).1 := ⟨m2, by rw [hm2]; simp⟩
    have hex_ge2 : ∃ m, 2 ≤ (ss m).1 := ⟨m2, by rw [hm2]; simp⟩
    classical
    let t₁ := Nat.find hex_ge1
    let t₂ := Nat.find hex_ge2
    have ht1_ge : 1 ≤ (ss t₁).1 := Nat.find_spec hex_ge1
    have ht2_ge : 2 ≤ (ss t₂).1 := Nat.find_spec hex_ge2
    have ht1_pos : 0 < t₁ := by
      by_contra h; have h0' : t₁ = 0 := by omega
      rw [h0', hss0] at ht1_ge; simp at ht1_ge
    have hlt1 : ∀ m < t₁, ss m = 0 := fun m hm ↦ by
      have hnot := Nat.find_min hex_ge1 hm
      apply Fin.ext; omega
    have hlt2 : ∀ m < t₂, (ss m).1 ≤ 1 := fun m hm ↦ by
      have hnot := Nat.find_min hex_ge2 hm; omega
    have ht1_eq : ss t₁ = 1 := by
      have hprev := htrans (t₁ - 1)
      rw [hlt1 (t₁ - 1) (by omega), show t₁ - 1 + 1 = t₁ by omega] at hprev
      have h2 := (ss t₁).2
      match hs : ss t₁ with
      | ⟨0, _⟩ => rw [hs] at ht1_ge; simp at ht1_ge
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rw [hs] at hprev; exact False.elim hprev
    have ht1_lt_t2 : t₁ < t₂ := by
      by_contra hge; push Not at hge
      have := hmono_ss hge; dsimp only at this; rw [ht1_eq] at this; omega
    have hmid1 : ∀ m, t₁ ≤ m → m < t₂ → ss m = 1 := fun m hm1 hm2 ↦ by
      apply Fin.ext
      have hlo := hmono_ss hm1; dsimp only at hlo; rw [ht1_eq] at hlo
      have hhi := hlt2 m hm2; omega
    have hge2_eq : ∀ m, t₂ ≤ m → ss m = 2 := fun m hm ↦ by
      apply Fin.ext
      have hlo := hmono_ss hm; dsimp only at hlo; have hhi := (ss m).2; omega
    let x₁ := t₁ - 1
    let x₂ := t₂ - 1
    have htr1 := htrans x₁
    rw [hlt1 x₁ (by omega), show x₁ + 1 = t₁ by omega, ht1_eq] at htr1
    have htr2 := htrans x₂
    rw [hmid1 x₂ (by omega) (by omega), show x₂ + 1 = t₂ by omega, hge2_eq t₂ le_rfl] at htr2
    have hvalid : IsValidEncoding w := by
      rw [isValidEncoding_iff]
      intro j
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      refine ⟨x₁, htr1, fun m hm ↦ ?_⟩
      dsimp only at hm
      by_contra hne
      have hstep := htrans m
      by_cases h1 : m < x₁
      · rw [hlt1 m (by omega), hlt1 (m + 1) (by omega)] at hstep
        rw [hstep] at hm; simp at hm
      · by_cases h2 : m < x₂
        · rw [hmid1 m (by omega) (by omega), hmid1 (m + 1) (by omega) (by omega)] at hstep
          rw [hstep] at hm; simp at hm
        · by_cases h3 : m = x₂
          · subst h3; rw [htr2.1] at hm; simp at hm
          · rw [hge2_eq m (by omega), hge2_eq (m + 1) (by omega)] at hstep
            rw [hstep] at hm; simp at hm
    refine ⟨decodeInterp w hvalid, ?_, encodeInterp_decodeInterp hvalid⟩
    rw [satisfies_fig1bFormula]
    have hfo0 : (decodeInterp w hvalid).fo 0 = x₁ := (decodeInterp_fo_eq_iff hvalid 0 x₁).mpr htr1
    refine ⟨x₂, by rw [hfo0]; omega, ?_⟩
    rw [mem_decodeInterp_so_iff]
    exact htr2.2
  · rintro ⟨I, hsat, rfl⟩
    rw [satisfies_fig1bFormula] at hsat
    rcases hsat with ⟨x₂, hlt, hmem⟩
    let x₁ := I.fo 0
    let ss : ωSequence (Fin 3) := ωSequence.mk fun m ↦
      if m ≤ x₁ then 0 else if m ≤ x₂ then 1 else 2
    refine ⟨ss, (encodeInterp I).map some, ?_, ⟨rfl, fun m ↦ ?_, readsWord_map_some _⟩, ?_⟩
    · change ss 0 = 0; simp [ss]
    · change fig1bAutomaton.Tr (ss m) (some (encodeInterp I m)) (ss (m + 1))
      by_cases h1 : m < x₁
      · have hs1 : ss m = 0 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
        have hs2 : ss (m + 1) = 0 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
        rw [hs1, hs2]; change (encodeInterp I m).1 0 = false; simp; omega
      · by_cases h1e : m = x₁
        · subst h1e
          have hs1 : ss x₁ = 0 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
          have hs2 : ss (x₁ + 1) = 1 := by
            simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
          rw [hs1, hs2]; change (encodeInterp I x₁).1 0 = true; simp [x₁]
        · by_cases h2 : m < x₂
          · have hs1 : ss m = 1 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
            have hs2 : ss (m + 1) = 1 := by
              simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
            rw [hs1, hs2]; change (encodeInterp I m).1 0 = false; simp; omega
          · by_cases h2e : m = x₂
            · have hs1 : ss m = 1 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              have hs2 : ss (m + 1) = 2 := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              rw [hs1, hs2, h2e]
              exact ⟨by simp; omega, (encodeInterp_so_eq_true_iff I x₂ 0).mpr hmem⟩
            · have hs1 : ss m = 2 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              have hs2 : ss (m + 1) = 2 := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              rw [hs1, hs2]; change (encodeInterp I m).1 0 = false; simp; omega
    · rw [frequently_atTop]
      intro m
      refine ⟨max m (x₂ + 1), le_max_left _ _, ?_⟩
      change ss (max m (x₂ + 1)) = 2
      simp only [ss, get_fun]; split_ifs <;> first | rfl | omega

end FigureOne

section Section45Illustration

private lemma fig1b_mTr_mono {s t : Fin 3} {νs : List (Option (TapeSymbol 1 1))}
    (hm : fig1bAutomaton.MTr s νs t) : s.1 ≤ t.1 := by
  induction hm with
  | refl => exact le_rfl
  | @stepL x μ y _ z htr _ ih =>
    cases μ with
    | none => exact False.elim htr
    | some a =>
      have hxy : x.1 ≤ y.1 := by
        fin_cases x <;> fin_cases y <;> simp_all [fig1bAutomaton]
      exact le_trans hxy ih

private lemma fig1b_mTr_eps_free {s t : Fin 3} {νs : List (Option (TapeSymbol 1 1))}
    (hm : fig1bAutomaton.MTr s νs t) : ∀ μ ∈ νs, μ.isSome := by
  induction hm with
  | refl => intro μ hμ; simp at hμ
  | @stepL x μ y _ z htr _ ih =>
    intro μ' hμ'
    rcases List.mem_cons.mp hμ' with rfl | hmem
    · cases μ' with
      | none => exact False.elim htr
      | some _ => rfl
    · exact ih μ' hmem

private lemma fig1b_mTr_loop {q : Fin 3} (u : List (TapeSymbol 0 1)) :
    ∃ νs : List (Option (TapeSymbol 1 1)),
      fig1bAutomaton.MTr q νs q ∧ νs.reduceOption.map (projectFO 0) = u := by
  induction u with
  | nil => exact ⟨[], .refl, rfl⟩
  | cons a' u ih =>
    obtain ⟨νs, hm, hred⟩ := ih
    let a : TapeSymbol 1 1 := (fun _ ↦ false, a'.2)
    have htr : fig1bAutomaton.Tr q (some a) q := by fin_cases q <;> rfl
    have hproj : projectFO 0 a = a' := by
      ext j
      · exact Fin.elim0 j
      · simp [a]
    refine ⟨some a :: νs, .stepL htr hm, ?_⟩
    have h1 : (some a :: νs).reduceOption = a :: νs.reduceOption := rfl
    rw [h1, List.map_cons, hproj, hred]

/-- Section 4.5, Step 1 (`main.tex:814-816`):
`L(A_{q₀}) = L(A_{q₁}) = ∅` and `L(A_{q₂}) = (0 + 1)^+`. -/
theorem illustration_step1 :
    cycleLang fig1bAutomaton 0 0 = 0 ∧
    cycleLang fig1bAutomaton 0 1 = 0 ∧
    ∀ u, u ∈ cycleLang fig1bAutomaton 0 2 ↔ u ≠ [] := by
  refine ⟨?_, ?_, ?_⟩
  · ext u
    refine ⟨fun h ↦ ?_, False.elim⟩
    rcases (mem_cycleLang_iff _ _ _ _).mp h with ⟨_, qF, hqF, _, _, _, hm₂, _⟩
    have hqF2 : qF = 2 := hqF
    subst hqF2
    have := fig1b_mTr_mono hm₂
    simp at this
  · ext u
    refine ⟨fun h ↦ ?_, False.elim⟩
    rcases (mem_cycleLang_iff _ _ _ _).mp h with ⟨_, qF, hqF, _, _, _, hm₂, _⟩
    have hqF2 : qF = 2 := hqF
    subst hqF2
    have := fig1b_mTr_mono hm₂
    simp at this
  · intro u
    rw [mem_cycleLang_iff]
    constructor
    · exact fun h ↦ h.1
    · intro hne
      obtain ⟨νs, hm, hred⟩ := fig1b_mTr_loop (q := 2) u
      exact ⟨hne, 2, rfl, νs, [], hm, .refl, by simpa using hred⟩

/-- Section 4.5, Step 2 (`main.tex:817-824`): exact languages `L(A_{q_j, q_{j'}})` for all 9 pairs
of states of Figure 1(b). -/
theorem illustration_step2 :
    (∀ q : Fin 3, pairProjLang fig1bAutomaton 0 q q = Set.univ) ∧
    (∀ u, u ∈ pairProjLang fig1bAutomaton 0 0 1 ↔ u ≠ []) ∧
    (∀ u, u ∈ pairProjLang fig1bAutomaton 0 1 2 ↔ ∃ a ∈ u, a.2 0 = true) ∧
    (∀ u, u ∈ pairProjLang fig1bAutomaton 0 0 2 ↔
      ∃ j : Fin u.length, 0 < j.1 ∧ (u[j]).2 0 = true) ∧
    pairProjLang fig1bAutomaton 0 1 0 = 0 ∧
    pairProjLang fig1bAutomaton 0 2 0 = 0 ∧
    pairProjLang fig1bAutomaton 0 2 1 = 0 := by
  have h12 : ∀ u, u ∈ pairProjLang fig1bAutomaton 0 1 2 ↔ ∃ a ∈ u, a.2 0 = true := by
    intro u
    rw [mem_pairProjLang_iff]
    constructor
    · rintro ⟨νs, hm, rfl⟩
      have hgo : ∀ {x y : Fin 3} {ms : List (Option (TapeSymbol 1 1))},
          fig1bAutomaton.MTr x ms y → x = 1 → y = 2 →
          ∃ a ∈ ms.reduceOption.map (projectFO 0), a.2 0 = true := by
        intro x y ms h
        induction h with
        | refl => intro h1 h2; rw [h1] at h2; simp at h2
        | @stepL x μ z ms' y htr hrest ih =>
          intro hx hy
          subst hx
          cases μ with
          | none => exact False.elim htr
          | some c =>
            fin_cases z
            · exact False.elim htr
            · obtain ⟨a, ha, hbit⟩ := ih rfl hy
              exact ⟨a, List.mem_cons_of_mem _ ha, hbit⟩
            · refine ⟨projectFO 0 c, List.mem_cons_self, ?_⟩
              simp [htr.2]
      exact hgo hm rfl rfl
    · rintro ⟨a', ha', hbit⟩
      obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem ha'
      obtain ⟨ν₁, hm₁, hr₁⟩ := fig1b_mTr_loop (q := 1) u₁
      obtain ⟨ν₂, hm₂, hr₂⟩ := fig1b_mTr_loop (q := 2) u₂
      let a : TapeSymbol 1 1 := (fun _ ↦ false, a'.2)
      have htr : fig1bAutomaton.Tr 1 (some a) 2 := ⟨rfl, hbit⟩
      have hproj : projectFO 0 a = a' := Prod.ext (funext fun x ↦ Fin.elim0 x) (by simp [a])
      refine ⟨ν₁ ++ some a :: ν₂, hm₁.comp _ (.stepL htr hm₂), ?_⟩
      have hred : (some a :: ν₂).reduceOption = a :: ν₂.reduceOption := rfl
      rw [List.reduceOption_append, hred, List.map_append, List.map_cons, hr₁, hr₂, hproj]
  refine ⟨?_, ?_, h12, ?_, ?_, ?_, ?_⟩
  · intro q
    ext u
    exact ⟨fun _ ↦ trivial, fun _ ↦ (mem_pairProjLang_iff _ _ _ _ _).mpr (fig1b_mTr_loop u)⟩
  · intro u
    rw [mem_pairProjLang_iff]
    constructor
    · rintro ⟨νs, hm, rfl⟩
      cases νs with
      | nil => have := hm.nil_eq _; simp at this
      | cons μ νs' =>
        obtain ⟨y, htr, _⟩ := LTS.MTr.cons_iff.mp hm
        cases μ with
        | none => exact False.elim htr
        | some a =>
          have h1 : (some a :: νs').reduceOption = a :: νs'.reduceOption := rfl
          rw [h1, List.map_cons]
          exact List.cons_ne_nil _ _
    · intro hne
      cases u with
      | nil => exact absurd rfl hne
      | cons a' u' =>
        obtain ⟨νs, hm, hr⟩ := fig1b_mTr_loop (q := 1) u'
        let a : TapeSymbol 1 1 := (fun _ ↦ true, a'.2)
        have htr : fig1bAutomaton.Tr 0 (some a) 1 := rfl
        have hproj : projectFO 0 a = a' := Prod.ext (funext fun x ↦ Fin.elim0 x) (by simp [a])
        refine ⟨some a :: νs, .stepL htr hm, ?_⟩
        have h1 : (some a :: νs).reduceOption = a :: νs.reduceOption := rfl
        rw [h1, List.map_cons, hproj, hr]
  · intro u
    rw [mem_pairProjLang_iff]
    constructor
    · rintro ⟨νs, hm, rfl⟩
      have hgo : ∀ {x y : Fin 3} {ms : List (Option (TapeSymbol 1 1))},
          fig1bAutomaton.MTr x ms y → x = 0 → y = 2 →
          ∃ j : Fin (ms.reduceOption.map (projectFO 0)).length,
            0 < j.1 ∧ ((ms.reduceOption.map (projectFO 0))[j]).2 0 = true := by
        intro x y ms h
        induction h with
        | refl => intro h1 h2; rw [h1] at h2; simp at h2
        | @stepL x μ z ms' y htr hrest ih =>
          intro hx hy; subst hx
          cases μ with
          | none => exact False.elim htr
          | some c =>
            fin_cases z
            · obtain ⟨j, hjpos, hjbit⟩ := ih rfl hy
              have hred : (some c :: ms').reduceOption.map (projectFO 0) =
                  projectFO 0 c :: ms'.reduceOption.map (projectFO 0) := rfl
              refine ⟨⟨j.1 + 1, by rw [hred, List.length_cons]; exact Nat.succ_lt_succ j.2⟩,
                Nat.succ_pos _, ?_⟩
              simpa [hred] using hjbit
            · have hmem12 :
                  ms'.reduceOption.map (projectFO 0) ∈ pairProjLang fig1bAutomaton 0 1 2 :=
                (mem_pairProjLang_iff _ _ _ _ _).mpr ⟨ms', hy ▸ hrest, rfl⟩
              obtain ⟨a, ha, hbit⟩ := (h12 _).mp hmem12
              obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem ha
              have hred : (some c :: ms').reduceOption.map (projectFO 0) =
                  projectFO 0 c :: ms'.reduceOption.map (projectFO 0) := rfl
              refine ⟨⟨j + 1, by rw [hred, List.length_cons]; omega⟩, Nat.succ_pos _, ?_⟩
              simpa [hred, hj_eq] using hbit
            · exact False.elim htr
      exact hgo hm rfl rfl
    · rintro ⟨j, hjpos, hjbit⟩
      cases u with
      | nil => exact Fin.elim0 j
      | cons a' u' =>
        have hlt_u' : j.1 - 1 < u'.length := by have := j.2; simp at this; omega
        have hmem_u' : u'[j.1 - 1]'hlt_u' ∈ u' := List.getElem_mem hlt_u'
        have hbit' : (u'[j.1 - 1]'hlt_u').2 0 = true := by
          rcases j with ⟨_ | k, hk⟩
          · simp at hjpos
          · exact hjbit
        obtain ⟨ν', hm', hr'⟩ := (mem_pairProjLang_iff _ _ _ _ _).mp
          ((h12 u').mpr ⟨_, hmem_u', hbit'⟩)
        let a : TapeSymbol 1 1 := (fun _ ↦ true, a'.2)
        have htr : fig1bAutomaton.Tr 0 (some a) 1 := rfl
        have hproj : projectFO 0 a = a' := Prod.ext (funext fun x ↦ Fin.elim0 x) (by simp [a])
        refine ⟨some a :: ν', .stepL htr hm', ?_⟩
        have h1 : (some a :: ν').reduceOption = a :: ν'.reduceOption := rfl
        rw [h1, List.map_cons, hproj, hr']
  · ext u
    refine ⟨fun h ↦ ?_, False.elim⟩
    rcases (mem_pairProjLang_iff _ _ _ _ _).mp h with ⟨_, hm, _⟩
    have := fig1b_mTr_mono hm; simp at this
  · ext u
    refine ⟨fun h ↦ ?_, False.elim⟩
    rcases (mem_pairProjLang_iff _ _ _ _ _).mp h with ⟨_, hm, _⟩
    have := fig1b_mTr_mono hm; simp at this
  · ext u
    refine ⟨fun h ↦ ?_, False.elim⟩
    rcases (mem_pairProjLang_iff _ _ _ _ _).mp h with ⟨_, hm, _⟩
    have := fig1b_mTr_mono hm; simp at this

/-- Section 4.5, Step 3 (`main.tex:825-828`):
`U_{q₀} = (0+1)^+ 1 (0+1)^*`, `U_{q₁} = (0+1)^* 1 (0+1)^*`, `U_{q₂} = (0+1)^+`. -/
theorem illustration_step3 :
    (∀ u, u ∈ langU fig1bAutomaton 0 0 ↔
      ∃ j : Fin u.length, 0 < j.1 ∧ (u[j]).2 0 = true) ∧
    (∀ u, u ∈ langU fig1bAutomaton 0 1 ↔ ∃ a ∈ u, a.2 0 = true) ∧
    (∀ u, u ∈ langU fig1bAutomaton 0 2 ↔ u ≠ []) := by
  obtain ⟨hc0, hc1, hc2⟩ := illustration_step1
  obtain ⟨hdiag, _, h12, h02, _, _, _⟩ := illustration_step2
  have hU_eq_2 : ∀ q u, u ∈ langU fig1bAutomaton 0 q ↔
      u ∈ pairProjLang fig1bAutomaton 0 q 2 ∧ u ≠ [] := fun q u ↦ by
    rw [mem_langU_iff]
    constructor
    · rintro ⟨r, hp, hc⟩
      fin_cases r
      · change u ∈ cycleLang fig1bAutomaton 0 0 at hc; rw [hc0] at hc; exact False.elim hc
      · change u ∈ cycleLang fig1bAutomaton 0 1 at hc; rw [hc1] at hc; exact False.elim hc
      · exact ⟨hp, (hc2 u).mp hc⟩
    · rintro ⟨hp, hne⟩
      exact ⟨2, hp, (hc2 u).mpr hne⟩
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [hU_eq_2 0 u, h02 u]
    exact ⟨fun h ↦ h.1, fun ⟨j, hj1, hj2⟩ ↦ ⟨⟨j, hj1, hj2⟩, fun hnil ↦ by
      subst hnil; exact Fin.elim0 j⟩⟩
  · rw [hU_eq_2 1 u, h12 u]
    exact ⟨fun h ↦ h.1, fun ⟨a, ha, hb⟩ ↦ ⟨⟨a, ha, hb⟩, fun hnil ↦ by subst hnil; simp at ha⟩⟩
  · rw [hU_eq_2 2 u, hdiag 2]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

/-- Section 4.5, Step 4 (`main.tex:829-833`):
`U'_{\{q₁, q₂\}} = ∅` and `U'_{\{q₀, q₁, q₂\}} = (0+1)^+ 1 (0+1)^*`. -/
theorem illustration_step4 :
    langU' fig1bAutomaton 0 ⟨{1, 2}, ⟨1, Or.inl rfl⟩⟩ = 0 ∧
    ∀ u, u ∈ langU' fig1bAutomaton 0 ⟨{0, 1, 2}, ⟨0, Or.inl rfl⟩⟩ ↔
      ∃ j : Fin u.length, 0 < j.1 ∧ (u[j]).2 0 = true := by
  obtain ⟨hU0, hU1, hU2⟩ := illustration_step3
  let q12 : NonemptySubset (Fin 3) := ⟨{1, 2}, ⟨1, Or.inl rfl⟩⟩
  let q012 : NonemptySubset (Fin 3) := ⟨{0, 1, 2}, ⟨0, Or.inl rfl⟩⟩
  refine ⟨?_, ?_⟩
  · ext u
    refine ⟨fun h ↦ ?_, False.elim⟩
    rcases (mem_langU'_iff _ _ _ _).mp h with ⟨hpair, hall⟩
    have hne : u ≠ [] := (hU2 u).mp (hall 2 (Or.inr rfl))
    obtain ⟨νs, hred, hm⟩ :=
      ((subsetAutomaton fig1bAutomaton 0).mem_pairLang_iff q12 q12 u).mp hpair
    cases νs with
    | nil => exact hne hred.symm
    | cons μ νs' =>
      obtain ⟨y, htr, _⟩ := LTS.MTr.cons_iff.mp hm
      cases μ with
      | none =>
        rcases (subsetAutomaton_tr_none_iff.mp htr) with ⟨r₁, r₂, hA, _, _⟩
        exact False.elim hA
      | some a' =>
        rcases (subsetAutomaton_tr_some_iff.mp htr) with ⟨T, hTtr, hsrc, _, _, ⟨t, ⟨htT, htbit⟩, _⟩⟩
        have ht1_mem : t.1 ∈ q12.val := hsrc ▸ ⟨t, htT, rfl⟩
        have hAtr := hTtr t htT
        rcases ht1_mem with h1 | h2
        · have ht1 : t.1 = 1 := h1
          rw [ht1] at hAtr
          have h2' := t.2.2.2
          match hs : t.2.2 with
          | ⟨0, _⟩ => rw [hs] at hAtr; exact False.elim hAtr
          | ⟨1, _⟩ => rw [hs] at hAtr; rw [hAtr] at htbit; simp at htbit
          | ⟨2, _⟩ => rw [hs] at hAtr; rw [hAtr.1] at htbit; simp at htbit
        · have ht2 : t.1 = 2 := h2
          rw [ht2] at hAtr
          have h2' := t.2.2.2
          match hs : t.2.2 with
          | ⟨0, _⟩ | ⟨1, _⟩ => rw [hs] at hAtr; exact False.elim hAtr
          | ⟨2, _⟩ => rw [hs] at hAtr; rw [hAtr] at htbit; simp at htbit
  · intro u
    rw [mem_langU'_iff]
    constructor
    · rintro ⟨_, hall⟩
      exact (hU0 u).mp (hall 0 (Or.inl rfl))
    · rintro ⟨j, hjpos, hjbit⟩
      refine ⟨?_, fun q hq ↦ ?_⟩
      · -- Every word `u` loops `q012 →* q012` in `subsetAutomaton fig1bAutomaton 0`
        have hstep : ∀ a' : TapeSymbol 0 1,
            (subsetAutomaton fig1bAutomaton 0).Tr q012 (some a') q012 := fun a' ↦ by
          rw [subsetAutomaton_tr_some_iff]
          let a0 : TapeSymbol 1 1 := (fun _ ↦ false, a'.2)
          let a1 : TapeSymbol 1 1 := (fun _ ↦ true, a'.2)
          have hp0 : projectFO 0 a0 = a' := Prod.ext (funext fun x ↦ Fin.elim0 x) (by simp [a0])
          have hp1 : projectFO 0 a1 = a' := Prod.ext (funext fun x ↦ Fin.elim0 x) (by simp [a1])
          refine ⟨{(0, a0, 0), (0, a1, 1), (1, a0, 1), (2, a0, 2)}, ?_, ?_, ?_, ?_, ?_⟩
          · rintro t (rfl | rfl | rfl | rfl) <;> rfl
          · ext x; simp [q012]
          · ext x; simp [q012]
          · rintro t (rfl | rfl | rfl | rfl)
            · exact hp0
            · exact hp1
            · exact hp0
            · exact hp0
          · refine ⟨(0, a1, 1), ⟨Or.inr (Or.inl rfl), rfl⟩, ?_⟩
            rintro t ⟨rfl | rfl | rfl | rfl, hb⟩
            · simp [a0] at hb
            · rfl
            · simp [a0] at hb
            · simp [a0] at hb
        rw [εBuchi.mem_pairLang_iff]
        refine ⟨u.map some, ?_, ?_⟩
        · clear j hjpos hjbit
          induction u with
          | nil => rfl
          | cons a' u' ih =>
            have h1 :
                (some a' :: u'.map some).reduceOption = a' :: (u'.map some).reduceOption := rfl
            rw [List.map_cons, h1, ih]
        · clear j hjpos hjbit
          induction u with
          | nil => exact .refl
          | cons a' u' ih => exact .stepL (hstep a') ih
      · rcases hq with rfl | rfl | rfl
        · exact (hU0 u).mpr ⟨j, hjpos, hjbit⟩
        · exact (hU1 u).mpr ⟨u[j], List.getElem_mem j.2, hjbit⟩
        · exact (hU2 u).mpr (fun hnil ↦ by subst hnil; exact Fin.elim0 j)

/-- Exact universal quantification on Figure 1(b) via `repairedUniversalAutomaton`: recognizes
`∀ x₁ ∃ x₂ (x₁ < x₂ ∧ X₁(x₂))` (i.e. `X₁` is infinite). -/
theorem fig1b_repairedUniversalAutomaton_language_eq :
    (repairedUniversalAutomaton fig1bAutomaton 0).language =
      modelLang ltStructure (.forallFO 0 fig1bFormula) :=
  repairedUniversalAutomaton_language_eq ltStructure fig1bAutomaton 0 fig1bFormula
    fig1bAutomaton_language_eq

/-- On Figure 1(b), `q₂` is the unique state with nonempty `cycleLang`, so the paper's literal
`universalAutomaton` also recognizes `∀ x₁ ∃ x₂ (x₁ < x₂ ∧ X₁(x₂))` (`main.tex:896-898`). -/
theorem fig1b_universalAutomaton_language_eq :
    (universalAutomaton fig1bAutomaton 0).language =
      modelLang ltStructure (.forallFO 0 fig1bFormula) := by
  rw [← fig1b_repairedUniversalAutomaton_language_eq]
  apply le_antisymm
  · rw [ωLanguage.le_def]
    intro w'' hw''
    have hw''m : w'' ∈ (universalAutomaton fig1bAutomaton 0).language := hw''
    rw [mem_universalAutomaton_language_iff] at hw''m
    change w'' ∈ (repairedUniversalAutomaton fig1bAutomaton 0).language
    rw [mem_repairedUniversalAutomaton_language_iff]
    rcases hw''m with ⟨q', hq', q'₀, hq'₀, u₁, hu₁, w₂, hw₂, rfl⟩
    obtain ⟨hc0, hc1, _⟩ := illustration_step1
    refine ⟨q', hq', fun _ ↦ 2, q'₀, hq'₀, u₁, hu₁, w₂, ?_, rfl⟩
    refine ωLanguage.le_omegaPow_congr (fun u hu ↦ ?_) hw₂
    have hu' : u ∈ langU' fig1bAutomaton 0 q' := hu
    rw [mem_langU'_iff] at hu'
    change u ∈ repairedLangU' fig1bAutomaton 0 q' (fun _ ↦ 2)
    rw [mem_repairedLangU'_iff]
    refine ⟨hu'.1, fun q hq ↦ ?_⟩
    obtain ⟨r, hp, hc⟩ := (mem_langU_iff fig1bAutomaton 0 q u).mp (hu'.2 q hq)
    fin_cases r
    · change u ∈ cycleLang fig1bAutomaton 0 0 at hc; rw [hc0] at hc; exact False.elim hc
    · change u ∈ cycleLang fig1bAutomaton 0 1 at hc; rw [hc1] at hc; exact False.elim hc
    · exact ⟨hp, hc⟩
  · exact repairedUniversalAutomaton_language_le_universalAutomaton fig1bAutomaton 0

/-- Intended-domain joint non-vacuity witness for `repairedUniversalAutomaton_language_eq`,
`theorem_one_repaired`, `theorem_two_repaired`, and `theorem_two_literal`: the periodic word
`(01)^ω` (representing `{2n + 1 | n ∈ ℕ}`) satisfies `∀ x₁ ∃ x₂ (x₁ < x₂ ∧ X₁(x₂))` and is
accepted by `repairedUniversalAutomaton fig1bAutomaton 0`, while `0^ω` is rejected. -/
theorem main_theorems_nonvacuous_witness :
    let sym0 : TapeSymbol 0 1 := (Fin.elim0, fun _ ↦ false)
    let sym1 : TapeSymbol 0 1 := (Fin.elim0, fun _ ↦ true)
    let w_odd := omegaRepeat [sym0, sym1] (by simp)
    let w_zero := omegaRepeat [sym0] (by simp)
    IsUltimatelyPeriodic w_odd ∧
    w_odd ∈ (repairedUniversalAutomaton fig1bAutomaton 0).language ∧
    (∀ n, HasRunAt fig1bAutomaton 0 n w_odd) ∧
    w_zero ∉ (repairedUniversalAutomaton fig1bAutomaton 0).language := by
  let sym0 : TapeSymbol 0 1 := (Fin.elim0, fun _ ↦ false)
  let sym1 : TapeSymbol 0 1 := (Fin.elim0, fun _ ↦ true)
  let w_odd := omegaRepeat [sym0, sym1] (by simp)
  let w_zero := omegaRepeat [sym0] (by simp)
  have hodd_model : w_odd ∈ modelLang ltStructure (.forallFO 0 fig1bFormula) := by
    let I : Interp 0 1 := ⟨Fin.elim0, fun _ ↦ { m | m % 2 = 1 }⟩
    rw [mem_modelLang_iff]
    refine ⟨I, ?_, ?_⟩
    · rw [Formula.satisfies_forallFO]
      intro n
      rw [satisfies_fig1bFormula]
      refine ⟨2 * n + 1, ?_, ?_⟩
      · simp; omega
      · simp [I]
    · apply ωSequence.ext; intro m; ext j
      · exact Fin.elim0 j
      · have hj : j = 0 := Subsingleton.elim j 0; subst hj
        have hiff := encodeInterp_so_eq_true_iff I m 0
        have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · have hlhs : (encodeInterp I m).2 0 = false := by
            cases hb : (encodeInterp I m).2 0
            · rfl
            · have := hiff.mp hb; simp [I, h0] at this
          rw [hlhs]
          simp [w_odd, omegaRepeat_get, h0, sym0]
        · have hlhs : (encodeInterp I m).2 0 = true := hiff.mpr (by simp [I, h1])
          rw [hlhs]
          simp [w_odd, omegaRepeat_get, h1, sym1]
  have hodd_acc : w_odd ∈ (repairedUniversalAutomaton fig1bAutomaton 0).language :=
    fig1b_repairedUniversalAutomaton_language_eq.symm ▸ hodd_model
  refine ⟨isUltimatelyPeriodic_iff.mpr ⟨[], [sym0, sym1], by simp, by simp; rfl⟩,
    hodd_acc, fun n ↦ theorem_one_repaired fig1bAutomaton 0 w_odd hodd_acc n, ?_⟩
  rw [fig1b_repairedUniversalAutomaton_language_eq, mem_modelLang_iff]
  rintro ⟨I, hsat, hI_eq⟩
  rw [Formula.satisfies_forallFO] at hsat
  obtain ⟨x₂, _, hx₂_mem⟩ := (satisfies_fig1bFormula (I.insertFO 0 0)).mp (hsat 0)
  rw [Interp.insertFO_so] at hx₂_mem
  have htrue : (encodeInterp I x₂).2 0 = true := (encodeInterp_so_eq_true_iff I x₂ 0).mpr hx₂_mem
  have hfalse : (w_zero x₂).2 0 = false := by simp [w_zero, omegaRepeat_get, sym0]
  rw [hI_eq, hfalse] at htrue
  simp at htrue

end Section45Illustration

end Papers.arxiv_2306_04210
