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

public import Cslib.Computability.Automata.EpsilonNA.Basic
public import Cslib.Computability.Automata.EpsilonNA.ThompsonConstruction
public import Cslib.Computability.Languages.OmegaLanguage
public import Papers.arxiv_2306_04210.Automata
public import Papers.arxiv_2306_04210.Logic
import Cslib.Foundations.Semantics.LTS.Execution
import Cslib.Foundations.Semantics.LTS.HasTau
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic

/-!
# Universal Quantification Construction (`A'`, Steps 1–6, Literal `A''`, and Repaired `A''`)

This module formalizes Sections 4.1–4.4 (`main.tex:487-799`) of Boigelot, Fontaine, and Vergain
(`arXiv:2306.04210`), including:

* the restricted-position run predicate `HasRunAt`,
* the subset automaton `subsetAutomaton` (`A'`, Section 4.2, `main.tex:561-605`), together with
  finite-path lifting and `ε`-transition simulation lemmas,
* finite-word `ε`-automaton intersection, union, and Step 1–4 automata (`A_q`, `A_{q₁, q₂}`,
  `A_{U_q}`, `A'_{U'_{q'}}`),
* the generic widget-attachment construction `attachWidgets` (Steps 5–6),
* the paper's literal universal-quantification automaton `universalAutomaton` (`A''`), and
* the repaired universal-quantification automaton `repairedUniversalAutomaton`, which indexes
  widgets by `(q', f)` with `f : Q → Q` so the finite union over cycle states sits outside the
  `ω`-power.
-/

public section

namespace Papers.arxiv_2306_04210

open Cslib Cslib.Automata Cslib.ωSequence Filter Set
open scoped Cslib.LTS Computability

private lemma reduceOption_nil' {α : Type*} : ([] : List (Option α)).reduceOption = [] := rfl
private lemma reduceOption_cons_none' {α : Type*} (l : List (Option α)) :
    (none :: l).reduceOption = l.reduceOption := rfl
private lemma reduceOption_cons_some' {α : Type*} (a : α) (l : List (Option α)) :
    (some a :: l).reduceOption = a :: l.reduceOption := rfl
private lemma reduceOption_map_option' {α β : Type*} (f : α → β) (l : List (Option α)) :
    (l.map (Option.map f)).reduceOption = l.reduceOption.map f := by
  induction l with
  | nil => rfl
  | cons μ l ih =>
    cases μ with
    | none => simp [ih]
    | some a => simp [ih]

private lemma reduceOption_replicate_none' {α : Type*} (m : ℕ) :
    (List.replicate m (none : Option α)).reduceOption = [] := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

private lemma mem_language_iInf_iff {α ι : Type*} {L : ι → Language α} {u : List α} :
    u ∈ (⨅ j, L j) ↔ ∀ j, u ∈ L j :=
  Set.mem_iInter

private lemma mem_language_iSup_iff {α ι : Type*} {L : ι → Language α} {u : List α} :
    u ∈ (⨆ j, L j) ↔ ∃ j, u ∈ L j :=
  Set.mem_iUnion

section FiniteAutomataCombinators

variable {Symbol : Type*}

/-- Binary intersection of two finite-word `ε`-automata: `ε`-steps occur asynchronously in either
component, while visible symbol steps synchronize. -/
def epsFinAccInter {S₁ S₂ : Type*} (M₁ : εNA.FinAcc S₁ Symbol) (M₂ : εNA.FinAcc S₂ Symbol) :
    εNA.FinAcc (S₁ × S₂) Symbol where
  Tr s μ t :=
    match μ with
    | none => (M₁.Tr s.1 none t.1 ∧ t.2 = s.2) ∨ (t.1 = s.1 ∧ M₂.Tr s.2 none t.2)
    | some a => M₁.Tr s.1 (some a) t.1 ∧ M₂.Tr s.2 (some a) t.2
  start := M₁.start ×ˢ M₂.start
  accept := M₁.accept ×ˢ M₂.accept

/-- Helper: interleaving two `MTr` runs with the same reduced word into `epsFinAccInter`. -/
private lemma epsFinAccInter_mTr_of_pair {S₁ S₂ : Type*} {M₁ : εNA.FinAcc S₁ Symbol}
    {M₂ : εNA.FinAcc S₂ Symbol} {s₁ t₁ : S₁} {s₂ t₂ : S₂}
    {νs₁ νs₂ : List (Option Symbol)}
    (h₁ : M₁.MTr s₁ νs₁ t₁) (h₂ : M₂.MTr s₂ νs₂ t₂)
    (heq : νs₁.reduceOption = νs₂.reduceOption) :
    ∃ νs : List (Option Symbol), νs.reduceOption = νs₁.reduceOption ∧
      (epsFinAccInter M₁ M₂).MTr (s₁, s₂) νs (t₁, t₂) := by
  induction h₁ generalizing s₂ νs₂ with
  | @refl a₁ =>
    have hred₂ : νs₂.reduceOption = [] := heq.symm
    clear heq
    induction h₂ with
    | refl => exact ⟨[], rfl, .refl⟩
    | @stepL a μ b μs c htr _ ih =>
      cases μ with
      | none =>
        obtain ⟨νs, hred, hmtr⟩ := ih hred₂
        have hstep : (epsFinAccInter M₁ M₂).Tr (a₁, a) none (a₁, b) := Or.inr ⟨rfl, htr⟩
        exact ⟨none :: νs, hred, .stepL hstep hmtr⟩
      | some x =>
        rw [reduceOption_cons_some'] at hred₂
        exact absurd hred₂ (List.cons_ne_nil _ _)
  | @stepL a₁ μ₁ b₁ μs₁ c₁ htr₁ hrest₁ ih₁ =>
    cases μ₁ with
    | none =>
      obtain ⟨νs, hred, hmtr⟩ := ih₁ h₂ heq
      have hstep : (epsFinAccInter M₁ M₂).Tr (a₁, s₂) none (b₁, s₂) := Or.inl ⟨htr₁, rfl⟩
      exact ⟨none :: νs, hred, .stepL hstep hmtr⟩
    | some x =>
      have hstep : ∀ {a₂ b₂ : S₂} {ms₂ : List (Option Symbol)},
          M₂.MTr a₂ ms₂ b₂ → b₂ = t₂ → ms₂.reduceOption = x :: μs₁.reduceOption →
          ∃ νs : List (Option Symbol), νs.reduceOption = x :: μs₁.reduceOption ∧
            (epsFinAccInter M₁ M₂).MTr (a₁, a₂) νs (c₁, t₂) := by
        intro a₂ b₂ ms₂ h₂'
        induction h₂' with
        | refl =>
          intro _ h
          rw [reduceOption_nil'] at h
          exact absurd h.symm (List.cons_ne_nil _ _)
        | @stepL p μ₂ q ms₂' r htr₂ hrest₂ ih₂ =>
          intro hrt hred
          cases μ₂ with
          | none =>
            obtain ⟨νs, hr, hmtr⟩ := ih₂ hrt hred
            have htr' : (epsFinAccInter M₁ M₂).Tr (a₁, p) none (a₁, q) := Or.inr ⟨rfl, htr₂⟩
            exact ⟨none :: νs, hr, .stepL htr' hmtr⟩
          | some y =>
            subst hrt
            rw [reduceOption_cons_some'] at hred
            obtain ⟨hxy, htail⟩ := List.cons.inj hred
            subst hxy
            obtain ⟨νs, hr, hmtr⟩ := ih₁ hrest₂ htail.symm
            have htr' : (epsFinAccInter M₁ M₂).Tr (a₁, p) (some y) (b₁, q) := ⟨htr₁, htr₂⟩
            exact ⟨some y :: νs, by rw [reduceOption_cons_some', hr], .stepL htr' hmtr⟩
      exact hstep h₂ rfl heq.symm

/-- `epsFinAccInter` accepts the intersection of the two languages. -/
theorem language_epsFinAccInter {S₁ S₂ : Type*} (M₁ : εNA.FinAcc S₁ Symbol)
    (M₂ : εNA.FinAcc S₂ Symbol) :
    Acceptor.language (epsFinAccInter M₁ M₂) = Acceptor.language M₁ ⊓ Acceptor.language M₂ := by
  ext u
  simp only [Language.mem_inf, εNA.FinAcc.mem_language_iff]
  constructor
  · rintro ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, ⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, νs, rfl, hmtr⟩
    have hproj : ∀ {p q : S₁ × S₂} {ms : List (Option Symbol)},
        (epsFinAccInter M₁ M₂).MTr p ms q →
        (∃ ms₁, ms₁.reduceOption = ms.reduceOption ∧ M₁.MTr p.1 ms₁ q.1) ∧
        (∃ ms₂, ms₂.reduceOption = ms.reduceOption ∧ M₂.MTr p.2 ms₂ q.2) := by
      intro p q ms h
      induction h with
      | refl => exact ⟨⟨[], rfl, .refl⟩, ⟨[], rfl, .refl⟩⟩
      | @stepL p μ r ms' q htr _ ih =>
        rcases ih with ⟨⟨ms₁, hr₁, hm₁⟩, ⟨ms₂, hr₂, hm₂⟩⟩
        cases μ with
        | none =>
          rcases htr with ⟨htr₁, hr_eq⟩ | ⟨hr_eq, htr₂⟩
          · exact ⟨⟨none :: ms₁, hr₁, .stepL htr₁ hm₁⟩, ⟨ms₂, hr₂, hr_eq ▸ hm₂⟩⟩
          · exact ⟨⟨ms₁, hr₁, hr_eq ▸ hm₁⟩, ⟨none :: ms₂, hr₂, .stepL htr₂ hm₂⟩⟩
        | some a =>
          exact ⟨⟨some a :: ms₁, by rw [reduceOption_cons_some', reduceOption_cons_some', hr₁],
              .stepL htr.1 hm₁⟩,
            ⟨some a :: ms₂, by rw [reduceOption_cons_some', reduceOption_cons_some', hr₂],
              .stepL htr.2 hm₂⟩⟩
    obtain ⟨⟨ms₁, hr₁, hm₁⟩, ⟨ms₂, hr₂, hm₂⟩⟩ := hproj hmtr
    exact ⟨⟨s₁, hs₁, t₁, ht₁, ms₁, hr₁, hm₁⟩, ⟨s₂, hs₂, t₂, ht₂, ms₂, hr₂, hm₂⟩⟩
  · rintro ⟨⟨s₁, hs₁, t₁, ht₁, νs₁, rfl, hm₁⟩, ⟨s₂, hs₂, t₂, ht₂, νs₂, hr₂, hm₂⟩⟩
    obtain ⟨νs, hred, hmtr⟩ := epsFinAccInter_mTr_of_pair hm₁ hm₂ hr₂.symm
    exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, (t₁, t₂), ⟨ht₁, ht₂⟩, νs, hred, hmtr⟩

/-- Indexed disjoint union of finite-word `ε`-automata. -/
def epsFinAccIUnion {ι : Type*} {S : ι → Type*} (M : ∀ j, εNA.FinAcc (S j) Symbol) :
    εNA.FinAcc (Σ j, S j) Symbol where
  Tr s μ t := ∃ (h : s.1 = t.1), (M t.1).Tr (h ▸ s.2) μ t.2
  start := { s | s.2 ∈ (M s.1).start }
  accept := { s | s.2 ∈ (M s.1).accept }

/-- `epsFinAccIUnion` accepts the indexed union of the component languages. -/
theorem language_epsFinAccIUnion {ι : Type*} {S : ι → Type*}
    (M : ∀ j, εNA.FinAcc (S j) Symbol) :
    Acceptor.language (epsFinAccIUnion M) = ⨆ j, Acceptor.language (M j) := by
  ext u
  rw [mem_language_iSup_iff]
  simp only [εNA.FinAcc.mem_language_iff]
  constructor
  · rintro ⟨⟨j, s⟩, hs, ⟨j', t⟩, ht, νs, rfl, hmtr⟩
    have hstay : ∀ {p q : Σ j, S j} {ms : List (Option Symbol)},
        (epsFinAccIUnion M).MTr p ms q →
        ∃ (h : p.1 = q.1), (M q.1).MTr (h ▸ p.2) ms q.2 := by
      intro p q ms h
      induction h with
      | refl => exact ⟨rfl, .refl⟩
      | @stepL p μ r ms' q htr _ ih =>
        rcases htr with ⟨hpr, htr'⟩
        rcases ih with ⟨hrq, hmtr'⟩
        rcases p with ⟨jp, sp⟩
        rcases r with ⟨jr, sr⟩
        rcases q with ⟨jq, sq⟩
        dsimp only at hpr hrq htr' hmtr'
        subst hpr; subst hrq
        exact ⟨rfl, .stepL htr' hmtr'⟩
    obtain ⟨hjj', hmtr'⟩ := hstay hmtr
    dsimp only at hjj' hmtr'
    subst hjj'
    exact ⟨j, s, hs, t, ht, νs, rfl, hmtr'⟩
  · rintro ⟨j, s, hs, t, ht, νs, rfl, hmtr⟩
    refine ⟨⟨j, s⟩, hs, ⟨j, t⟩, ht, νs, rfl, ?_⟩
    clear hs ht
    induction hmtr with
    | refl => exact .refl
    | @stepL a μ b ms c htr _ ih =>
      have hstep : (epsFinAccIUnion M).Tr ⟨j, a⟩ μ ⟨j, b⟩ := ⟨rfl, htr⟩
      exact .stepL hstep ih

/-- Finite indexed intersection of finite-word `ε`-automata over a `Fintype` index `ι`. -/
def epsFinAccIInter {ι S : Type*} (M : ι → εNA.FinAcc S Symbol) :
    εNA.FinAcc (ι → S) Symbol where
  Tr f μ g :=
    match μ with
    | none => ∃ j : ι, (M j).Tr (f j) none (g j) ∧ ∀ j' ≠ j, g j' = f j'
    | some a => ∀ j : ι, (M j).Tr (f j) (some a) (g j)
  start := { f | ∀ j, f j ∈ (M j).start }
  accept := { f | ∀ j, f j ∈ (M j).accept }

/-- Lifting a finite `ε`-path in one coordinate `j` to `epsFinAccIInter`. -/
private lemma epsFinAccIInter_mTr_update {ι S : Type*} [DecidableEq ι]
    (M : ι → εNA.FinAcc S Symbol) (f : ι → S) (j : ι) {t : S} {n : ℕ}
    (h : (M j).MTr (f j) (List.replicate n none) t) :
    (epsFinAccIInter M).MTr f (List.replicate n none) (Function.update f j t) := by
  induction n generalizing f with
  | zero =>
    have heq : f j = t := h.nil_eq _
    rw [← heq, Function.update_eq_self]
    exact .refl
  | succ n ih =>
    obtain ⟨s', htr, hrest⟩ := LTS.MTr.cons_iff.mp h
    let f' := Function.update f j s'
    have hstep : (epsFinAccIInter M).Tr f none f' :=
      ⟨j, by simpa [f'] using htr, fun j' hj' ↦ Function.update_of_ne hj' _ _⟩
    have hrest' : (M j).MTr (f' j) (List.replicate n none) t := by
      simpa [f'] using hrest
    have hm := ih f' hrest'
    rw [Function.update_idem] at hm
    exact .stepL hstep hm

/-- Running `ε`-paths in every coordinate of a finite index set `s : Finset ι`. -/
private lemma epsFinAccIInter_mTr_finset_none {ι S : Type*}
    (M : ι → εNA.FinAcc S Symbol) (s : Finset ι) (f g : ι → S)
    (hagree : ∀ j ∉ s, g j = f j)
    (hreach : ∀ j ∈ s, ∃ n, (M j).MTr (f j) (List.replicate n none) (g j)) :
    ∃ m, (epsFinAccIInter M).MTr f (List.replicate m none) g := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have heq : f = g := funext fun j ↦ (hagree j (by simp)).symm
    subst heq
    exact ⟨0, .refl⟩
  | @insert j₀ s hj₀ ih =>
    obtain ⟨n, hn⟩ := hreach j₀ (Finset.mem_insert_self j₀ s)
    let f' := Function.update f j₀ (g j₀)
    have h1 := epsFinAccIInter_mTr_update M f j₀ hn
    obtain ⟨m, hm⟩ := ih f'
      (fun j hj ↦ by
        by_cases hjeq : j = j₀
        · subst hjeq; simp [f']
        · change g j = Function.update f j₀ (g j₀) j
          rw [Function.update_of_ne hjeq]
          exact hagree j (by simp [hjeq, hj]))
      (fun j hj ↦ by
        have hne : j ≠ j₀ := fun heq ↦ hj₀ (heq ▸ hj)
        simpa [f', Function.update_of_ne hne] using hreach j (Finset.mem_insert_of_mem hj))
    refine ⟨n + m, ?_⟩
    rw [List.replicate_add]
    exact h1.comp _ hm

/-- `epsFinAccIInter` accepts the indexed intersection over any finite index type `ι`. -/
theorem language_epsFinAccIInter {ι S : Type*} [Finite ι] (M : ι → εNA.FinAcc S Symbol) :
    Acceptor.language (epsFinAccIInter M) = ⨅ j, Acceptor.language (M j) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  ext u
  rw [mem_language_iInf_iff]
  simp only [εNA.FinAcc.mem_language_iff]
  constructor
  · rintro ⟨f, hf, g, hg, νs, rfl, hmtr⟩ j
    have hproj : ∀ {p q : ι → S} {ms : List (Option Symbol)},
        (epsFinAccIInter M).MTr p ms q →
        ∃ msj, msj.reduceOption = ms.reduceOption ∧ (M j).MTr (p j) msj (q j) := by
      intro p q ms h
      induction h with
      | refl => exact ⟨[], rfl, .refl⟩
      | @stepL p μ r ms' q htr _ ih =>
        obtain ⟨msj, hrj, hmj⟩ := ih
        cases μ with
        | none =>
          rcases htr with ⟨j₀, htr₀, hother⟩
          by_cases hjeq : j = j₀
          · subst hjeq
            exact ⟨none :: msj, hrj, .stepL htr₀ hmj⟩
          · exact ⟨msj, hrj, (hother j hjeq) ▸ hmj⟩
        | some a =>
          exact ⟨some a :: msj, by rw [reduceOption_cons_some', reduceOption_cons_some', hrj],
            .stepL (htr j) hmj⟩
    obtain ⟨msj, hrj, hmj⟩ := hproj hmtr
    exact ⟨f j, hf j, g j, hg j, msj, hrj, hmj⟩
  · intro hall
    choose s hs t ht νs hred hmtr using hall
    have hbuild : ∀ (w : List Symbol) (p q : ι → S),
        (∀ j, ∃ ms, ms.reduceOption = w ∧ (M j).MTr (p j) ms (q j)) →
        ∃ νs', νs'.reduceOption = w ∧ (epsFinAccIInter M).MTr p νs' q := by
      intro w
      induction w with
      | nil =>
        intro p q hnil
        have hrep : ∀ j, ∃ n, (M j).MTr (p j) (List.replicate n none) (q j) := by
          intro j
          obtain ⟨ms, hred_j, hm_j⟩ := hnil j
          have hall_none : ms = List.replicate ms.length none := by
            apply List.eq_replicate_iff.mpr
            refine ⟨rfl, fun x hx ↦ ?_⟩
            cases x with
            | none => rfl
            | some c =>
              have hc : c ∈ ms.reduceOption := List.mem_filterMap.mpr ⟨some c, hx, rfl⟩
              rw [hred_j] at hc
              simp at hc
          exact ⟨ms.length, hall_none ▸ hm_j⟩
        obtain ⟨m, hm⟩ := epsFinAccIInter_mTr_finset_none M Finset.univ p q
          (fun j hj ↦ absurd (Finset.mem_univ j) hj) (fun j _ ↦ hrep j)
        exact ⟨List.replicate m none, reduceOption_replicate_none' m, hm⟩
      | cons a w ih =>
        intro p q hcons
        have hsplit : ∀ j, ∃ r₁ r₂ n ms₂,
            (M j).MTr (p j) (List.replicate n none) r₁ ∧
            (M j).Tr r₁ (some a) r₂ ∧
            ms₂.reduceOption = w ∧ (M j).MTr r₂ ms₂ (q j) := by
          intro j
          obtain ⟨ms, hred_j, hm_j⟩ := hcons j
          have hgo : ∀ {x z : S} {ls : List (Option Symbol)},
              (M j).MTr x ls z → z = q j → ls.reduceOption = a :: w →
              ∃ r₁ r₂ n ms₂, (M j).MTr x (List.replicate n none) r₁ ∧
                (M j).Tr r₁ (some a) r₂ ∧ ms₂.reduceOption = w ∧ (M j).MTr r₂ ms₂ (q j) := by
            intro x z ls hls
            induction hls with
            | refl =>
              intro _ h
              rw [reduceOption_nil'] at h
              exact absurd h.symm (List.cons_ne_nil _ _)
            | @stepL x μ y ls' z htr hrest ihls =>
              intro hz hred'
              cases μ with
              | none =>
                obtain ⟨r₁, r₂, n, ms₂, h1, h2, h3, h4⟩ := ihls hz hred'
                exact ⟨r₁, r₂, n + 1, ms₂, .stepL htr h1, h2, h3, h4⟩
              | some b =>
                subst hz
                rw [reduceOption_cons_some'] at hred'
                obtain ⟨hba, hw⟩ := List.cons.inj hred'
                subst hba
                exact ⟨x, y, 0, ls', .refl, htr, hw, hrest⟩
          exact hgo hm_j rfl hred_j
        choose r₁ r₂ n ms₂ h1 h2 h3 h4 using hsplit
        obtain ⟨m, hm⟩ := epsFinAccIInter_mTr_finset_none M Finset.univ p r₁
          (fun j hj ↦ absurd (Finset.mem_univ j) hj) (fun j _ ↦ ⟨n j, h1 j⟩)
        obtain ⟨νs_tail, hred_tail, hmtr_tail⟩ := ih r₂ q (fun j ↦ ⟨ms₂ j, h3 j, h4 j⟩)
        refine ⟨List.replicate m none ++ some a :: νs_tail, ?_, ?_⟩
        · rw [List.reduceOption_append, reduceOption_cons_some', hred_tail,
            reduceOption_replicate_none', List.nil_append]
        · exact hm.comp _ (.stepL h2 hmtr_tail)
    obtain ⟨νs', hred', hmtr'⟩ := hbuild u s t (fun j ↦ ⟨νs j, hred j, hmtr j⟩)
    exact ⟨s, hs, t, ht, νs', hred', hmtr'⟩

end FiniteAutomataCombinators

section GenericWidgetAttachment

variable {S₀ ι Symbol : Type*} {S_w : ι → Type*}

/-- State space obtained by attaching an indexed family of widgets `W : ∀ j, εNA.FinAcc (S_w j) Σ`
to a base automaton over `S₀` (`main.tex:789-796`). -/
abbrev AttachedState (S₀ : Type*) (ι : Type*) (S_w : ι → Type*) :=
  S₀ ⊕ (Σ j : ι, Unit ⊕ S_w j)

/-- Steps 5–6 generic widget attachment (`main.tex:774-796`): combines a base automaton `base` with
the widgets `widgetOfFinAcc (W j)` attached via `ε`-transitions `(anchor j, ε, q_repeat_j)` and
marks only the `q_repeat_j` states as accepting. -/
def attachWidgets (base : εBuchi S₀ Symbol) (anchor : ι → S₀)
    (W : ∀ j : ι, εNA.FinAcc (S_w j) Symbol) :
    εBuchi (AttachedState S₀ ι S_w) Symbol where
  Tr s μ t :=
    match s, t with
    | .inl q₁, .inl q₂ => base.Tr q₁ μ q₂
    | .inl q₁, .inr ⟨j, .inl ()⟩ => μ = none ∧ q₁ = anchor j
    | .inl _, .inr ⟨_, .inr _⟩ => False
    | .inr _, .inl _ => False
    | .inr ⟨j₁, x⟩, .inr ⟨j₂, y⟩ => ∃ h : j₁ = j₂, εNA.FinAcc.StarTr (W j₂) (h ▸ x) μ y
  start := Sum.inl '' base.start
  accept := { s | ∃ j : ι, s = .inr ⟨j, .inl ()⟩ }

/-- Exact language characterization of `attachWidgets`: a word is accepted iff `base` reaches some
`anchor j` on a finite prefix `u₁` and the widget `W j` accepts the remaining suffix `w₂`. -/
theorem attachWidgets_language_eq [Inhabited Symbol] (base : εBuchi S₀ Symbol)
    (anchor : ι → S₀) (W : ∀ j : ι, εNA.FinAcc (S_w j) Symbol)
    (h_nil : ∀ j, [] ∉ Acceptor.language (W j)) :
    (attachWidgets base anchor W).language =
      ⨆ j : ι, ⨆ q₀ ∈ base.start, base.pairLang q₀ (anchor j) * (Acceptor.language (W j))^ω := by
  apply ωLanguage.mem_ext
  intro w
  rw [εBuchi.mem_language_iff]
  simp only [ωLanguage.mem_iSup, ωLanguage.mem_hmul]
  constructor
  · rintro ⟨ss, μs, h0, ⟨_, htrans, hreads⟩, hacc⟩
    obtain ⟨q₀, hq₀_start, hss0⟩ := h0
    have hex_inr : ∃ k, (ss k).isRight := by
      obtain ⟨k, j, hkj⟩ := Frequently.exists hacc
      exact ⟨k, by rw [hkj]; rfl⟩
    classical
    let k₀ := Nat.find hex_inr
    have hk₀_right : (ss k₀).isRight := Nat.find_spec hex_inr
    have hk₀_pos : 0 < k₀ := by
      by_contra h
      have hk0 : k₀ = 0 := by omega
      rw [hk0, ← hss0] at hk₀_right
      simp at hk₀_right
    have hprev_left : ∀ m < k₀, (ss m).isLeft := fun m hm ↦ by
      have hnot := Nat.find_min hex_inr hm
      cases h : ss m <;> simp_all
    obtain ⟨q_pre, hq_pre⟩ := Sum.isLeft_iff.mp (hprev_left (k₀ - 1) (by omega))
    obtain ⟨⟨j, x₀⟩, hkj⟩ := Sum.isRight_iff.mp hk₀_right
    have hbridge := htrans (k₀ - 1)
    rw [hq_pre, show k₀ - 1 + 1 = k₀ by omega, hkj] at hbridge
    cases x₀ with
    | inr _ => exact False.elim hbridge
    | inl u =>
      cases u
      rcases hbridge with ⟨hμ_bridge, hq_anchor⟩
      have hstay : ∀ r, ∃ x : Unit ⊕ S_w j, ss (k₀ + r) = .inr ⟨j, x⟩ := by
        intro r
        induction r with
        | zero => exact ⟨.inl (), by simpa using hkj⟩
        | succ r ih =>
          obtain ⟨x, hx⟩ := ih
          have hstep := htrans (k₀ + r)
          rw [hx] at hstep
          cases hnext : ss (k₀ + r + 1) with
          | inl _ => rw [hnext] at hstep; exact False.elim hstep
          | inr p =>
            rcases p with ⟨j', y⟩
            rw [hnext] at hstep
            rcases hstep with ⟨hjj', _⟩
            subst hjj'
            exact ⟨y, rfl⟩
      choose sw hsw using hstay
      have hsw0 : sw 0 = .inl () := by
        have h1 := hsw 0
        rw [Nat.add_zero, hkj] at h1
        have h2 := Sum.inr.inj h1
        exact (eq_of_heq (Sigma.mk.inj_iff.mp h2).2).symm
      have hbase_mtr : ∀ m ≤ k₀ - 1, ∀ qm, ss m = .inl qm →
          base.MTr q₀ (μs.take m) qm := by
        intro m
        induction m with
        | zero =>
          intro _ qm hqm
          have : q₀ = qm := Sum.inl.inj (hss0.trans hqm)
          subst this
          exact .refl
        | succ m ih =>
          intro hm qm hqm
          obtain ⟨qprev, hqprev⟩ := Sum.isLeft_iff.mp (hprev_left m (by omega))
          have hprev_mtr := ih (by omega) qprev hqprev
          have hstep := htrans m
          rw [hqprev, hqm] at hstep
          rw [take_succ']
          exact hprev_mtr.stepR _ hstep
      have hu₁ : (μs.take (k₀ - 1)).reduceOption ∈ base.pairLang q₀ (anchor j) := by
        rw [εBuchi.mem_pairLang_iff]
        exact ⟨μs.take (k₀ - 1), rfl, hq_anchor ▸ hbase_mtr (k₀ - 1) le_rfl q_pre hq_pre⟩
      have hdrop_eq : (μs.take k₀).reduceOption = (μs.take (k₀ - 1)).reduceOption := by
        have hk_eq : k₀ = (k₀ - 1) + 1 := by omega
        conv_lhs => rw [hk_eq, take_succ', hμ_bridge]
        rw [List.reduceOption_append, reduceOption_cons_none', reduceOption_nil', List.append_nil]
      have hreads_drop := hreads.drop_at k₀
      have hw₂_mem : w.drop (μs.take k₀).reduceOption.length ∈ (widgetOfFinAcc (W j)).language := by
        rw [εBuchi.mem_language_iff]
        refine ⟨ωSequence.mk sw, μs.drop k₀, ?_, ⟨rfl, fun r ↦ ?_, hreads_drop.1⟩, ?_⟩
        · rw [widgetOfFinAcc_start]
          exact hsw0
        · rw [widgetOfFinAcc_tr]
          have hstep := htrans (k₀ + r)
          rw [hsw r, show k₀ + r + 1 = k₀ + (r + 1) by omega, hsw (r + 1)] at hstep
          rcases hstep with ⟨hjj, hstar⟩
          simpa [get_drop] using hstar
        · have hacc' := (drop_frequently_iff_frequently k₀).mpr hacc
          refine hacc'.mono fun r hr ↦ ?_
          rw [widgetOfFinAcc_accept]
          rcases hr with ⟨j', hj'⟩
          rw [get_drop, hsw r] at hj'
          have hinj := Sum.inr.inj hj'
          have hjeq : j = j' := congrArg Sigma.fst hinj
          subst hjeq
          exact eq_of_heq (Sigma.mk.inj_iff.mp hinj).2
      rw [widgetOfFinAcc_language_eq (W j) (h_nil j)] at hw₂_mem
      refine ⟨j, q₀, hq₀_start, (μs.take (k₀ - 1)).reduceOption, hu₁,
        w.drop (μs.take k₀).reduceOption.length, hw₂_mem, ?_⟩
      rw [← hdrop_eq, hreads_drop.2, length_take, append_take_drop]
  · rintro ⟨j, q₀, hq₀_start, u₁, hu₁, w₂, hw₂, rfl⟩
    obtain ⟨ν₁, rfl, hmtr₁⟩ := (base.mem_pairLang_iff q₀ (anchor j) u₁).mp hu₁
    rw [← widgetOfFinAcc_language_eq (W j) (h_nil j), εBuchi.mem_language_iff] at hw₂
    obtain ⟨sw, μw, hsw0, ⟨_, htrans_w, hreads_w⟩, hacc_w⟩ := hw₂
    have hsw0' : sw 0 = .inl () := by
      rw [widgetOfFinAcc_start] at hsw0
      exact hsw0
    have hlift_base : ∀ {a b : S₀} {ms : List (Option Symbol)},
        base.MTr a ms b → (attachWidgets base anchor W).MTr (.inl a) ms (.inl b) := by
      intro a b ms h
      induction h with
      | refl => exact .refl
      | stepL htr _ ih =>
        have hstep : (attachWidgets base anchor W).Tr (.inl _) _ (.inl _) := htr
        exact .stepL hstep ih
    have hbridge_tr : (attachWidgets base anchor W).Tr (.inl (anchor j)) none (.inr ⟨j, .inl ()⟩) :=
      ⟨rfl, rfl⟩
    have hprefix_mtr : (attachWidgets base anchor W).MTr (.inl q₀) (ν₁ ++ [none])
        (.inr ⟨j, .inl ()⟩) :=
      (hlift_base hmtr₁).stepR _ hbridge_tr
    have hlift_w : (attachWidgets base anchor W).OmegaExecution
        (sw.map fun x ↦ .inr ⟨j, x⟩) μw :=
      fun r ↦ ⟨rfl, (widgetOfFinAcc_tr (W j) _ _ _).mp (htrans_w r)⟩
    obtain ⟨ss, hω, hss0, _, hdrop⟩ := LTS.OmegaExecution.append hprefix_mtr hlift_w (by
      simp [hsw0'])
    refine ⟨ss, (ν₁ ++ [none]) ++ω μw, hss0 ▸ ⟨q₀, hq₀_start, rfl⟩, ⟨rfl, hω, ?_⟩, ?_⟩
    · have hred : (ν₁ ++ [none]).reduceOption = ν₁.reduceOption := by
        rw [List.reduceOption_append, reduceOption_cons_none', reduceOption_nil', List.append_nil]
      rw [← hred]
      exact hreads_w.append
    · rw [← drop_frequently_iff_frequently (ν₁ ++ [none]).length, hdrop]
      refine hacc_w.mono fun r hr ↦ ?_
      rw [widgetOfFinAcc_accept] at hr
      have hr' : sw r = .inl () := hr
      exact ⟨j, by simp [hr']⟩

end GenericWidgetAttachment

section SubsetAutomaton

variable {Q : Type*} {k l : ℕ}

/-- A nonempty subset of states `q' ∈ 2^Q \ {∅}` (`main.tex:569`). -/
@[ext]
structure NonemptySubset (Q : Type*) where
  /-- The underlying set of states. -/
  val : Set Q
  /-- Nonemptiness witness. -/
  nonempty : val.Nonempty

/-- `NonemptySubset Q` is finite whenever `Q` is finite. -/
instance [Finite Q] : Finite (NonemptySubset Q) :=
  Finite.of_injective NonemptySubset.val fun _ _ h ↦ NonemptySubset.ext h

/-- The predicate from Theorem 1 and Theorem 2 (`main.tex:918-928, 1003-1011`): there exists an
accepting run of `A` reading a word `w` with `Π_{≠ i}(w) = w''` whose `(n+1)`-th non-`ε` symbol
is associated to the quantified variable `x_i`. -/
def HasRunAt (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (n : ℕ)
    (w'' : ωSequence (TapeSymbol k l)) : Prop :=
  ∃ w : ωSequence (TapeSymbol (k + 1) l),
    w.map (projectFO i) = w'' ∧ (w n).1 i = true ∧ w ∈ A.language

/-- Unfolding characterization of `HasRunAt`. -/
theorem hasRunAt_iff (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (n : ℕ)
    (w'' : ωSequence (TapeSymbol k l)) :
    HasRunAt A i n w'' ↔
      ∃ w : ωSequence (TapeSymbol (k + 1) l),
        w.map (projectFO i) = w'' ∧ (w n).1 i = true ∧ w ∈ A.language := by
  rfl

/-- Equivalence of `HasRunAt` with the explicit run-level formulation in Theorems 1 and 2
(`main.tex:919-926, 1004-1010`). -/
theorem hasRunAt_iff_exists_run (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (n : ℕ)
    (w'' : ωSequence (TapeSymbol k l)) :
    HasRunAt A i n w'' ↔
      ∃ (w : ωSequence (TapeSymbol (k + 1) l)) (ss : ωSequence Q)
        (μs : ωSequence (Option (TapeSymbol (k + 1) l))),
        A.AcceptingRun w ss μs ∧ w.map (projectFO i) = w'' ∧
        ∃ idx : ℕ → ℕ, StrictMono idx ∧ (∀ m, μs (idx m) = some (w m)) ∧
          (∀ m, (μs m).isSome → m ∈ Set.range idx) ∧
          ∃ a, μs (idx n) = some a ∧ a.1 i = true := by
  constructor
  · rintro ⟨w, hproj, hbit, hw⟩
    obtain ⟨ss, μs, hrun⟩ := (A.mem_language_iff w).mp hw
    rcases hrun.2.1.reads with ⟨idx, hmono, hval, hrange⟩
    exact ⟨w, ss, μs, hrun, hproj, idx, hmono, hval, hrange, w n, hval n, hbit⟩
  · rintro ⟨w, ss, μs, hrun, hproj, idx, hmono, hval, hrange, a, ha_eq, ha_bit⟩
    have haw : a = w n := Option.some.inj (ha_eq.symm.trans (hval n))
    exact ⟨w, hproj, haw ▸ ha_bit, (A.mem_language_iff w).mpr ⟨ss, μs, hrun⟩⟩

/-- Automaton `A` accepts only words with at most one `true` on first-order tape `i` (implied by
accepting only valid encodings `L(A) ⊆ L_valid`). -/
def AtMostOneOnTape (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) : Prop :=
  ∀ w ∈ A.language, ∀ m₁ m₂, (w m₁).1 i = true → (w m₂).1 i = true → m₁ = m₂

/-- Unfolding characterization of `AtMostOneOnTape`. -/
theorem atMostOneOnTape_iff {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)} :
    AtMostOneOnTape A i ↔
      ∀ w ∈ A.language, ∀ m₁ m₂, (w m₁).1 i = true → (w m₂).1 i = true → m₁ = m₂ := by
  rfl

/-- Any automaton accepting only valid encodings satisfies `AtMostOneOnTape` on every FO tape. -/
theorem atMostOneOnTape_of_le_valid {A : εBuchi Q (TapeSymbol (k + 1) l)}
    (hvalid : A.language ≤ validEncodingLang (k + 1) l) (i : Fin (k + 1)) :
    AtMostOneOnTape A i := by
  intro w hw m₁ m₂ h1 h2
  have huniq := (isValidEncoding_iff.mp (mem_validEncodingLang_iff.mp (hvalid hw))) i
  exact huniq.unique h1 h2

/-- Section 4.2 construction of `A'` (`main.tex:561-605`): states are nonempty subsets of `Q`,
non-`ε` transitions synchronize a set `T ⊆ Δ` with exactly one transition associated to `x_i`,
and `ε`-transitions fire a single `ε`-transition of `A` (either keeping or removing its source). -/
def subsetAutomaton (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) :
    εBuchi (NonemptySubset Q) (TapeSymbol k l) where
  Tr q'₁ μ q'₂ :=
    match μ with
    | some a' =>
      ∃ T : Set (Q × TapeSymbol (k + 1) l × Q),
        (∀ t ∈ T, A.Tr t.1 (some t.2.1) t.2.2) ∧
        q'₁.val = Prod.fst '' T ∧
        q'₂.val = (fun t ↦ t.2.2) '' T ∧
        (∀ t ∈ T, projectFO i t.2.1 = a') ∧
        (∃! t, t ∈ T ∧ t.2.1.1 i = true)
    | none =>
      ∃ q₁ q₂ : Q, A.Tr q₁ none q₂ ∧ q₁ ∈ q'₁.val ∧
        (q'₂.val = insert q₂ q'₁.val ∨ q'₂.val = insert q₂ (q'₁.val \ {q₁}))
  start := { q' | q'.val ⊆ A.start }
  accept := Set.univ

/-- Initial states of `subsetAutomaton A i`. -/
theorem mem_subsetAutomaton_start_iff {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {q' : NonemptySubset Q} :
    q' ∈ (subsetAutomaton A i).start ↔ q'.val ⊆ A.start := by
  rfl

/-- Visible-symbol transitions of `subsetAutomaton A i`. -/
theorem subsetAutomaton_tr_some_iff {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {q'₁ q'₂ : NonemptySubset Q} {a' : TapeSymbol k l} :
    (subsetAutomaton A i).Tr q'₁ (some a') q'₂ ↔
      ∃ T : Set (Q × TapeSymbol (k + 1) l × Q),
        (∀ t ∈ T, A.Tr t.1 (some t.2.1) t.2.2) ∧
        q'₁.val = Prod.fst '' T ∧
        q'₂.val = (fun t ↦ t.2.2) '' T ∧
        (∀ t ∈ T, projectFO i t.2.1 = a') ∧
        (∃! t, t ∈ T ∧ t.2.1.1 i = true) := by
  rfl

/-- `ε`-transitions of `subsetAutomaton A i`. -/
theorem subsetAutomaton_tr_none_iff {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {q'₁ q'₂ : NonemptySubset Q} :
    (subsetAutomaton A i).Tr q'₁ none q'₂ ↔
      ∃ q₁ q₂ : Q, A.Tr q₁ none q₂ ∧ q₁ ∈ q'₁.val ∧
        (q'₂.val = insert q₂ q'₁.val ∨ q'₂.val = insert q₂ (q'₁.val \ {q₁})) := by
  rfl

/-- Single-step backward lifting for `subsetAutomaton A i`. -/
theorem subsetAutomaton_step_backward {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {q'₁ q'₂ : NonemptySubset Q} {μ' : Option (TapeSymbol k l)}
    (htr : (subsetAutomaton A i).Tr q'₁ μ' q'₂) {q₂ : Q} (hq₂ : q₂ ∈ q'₂.val) :
    ∃ q₁ ∈ q'₁.val, ∃ νs : List (Option (TapeSymbol (k + 1) l)),
      A.MTr q₁ νs q₂ ∧ νs.reduceOption.map (projectFO i) = [μ'].reduceOption := by
  cases μ' with
  | some a' =>
    rcases htr with ⟨T, hTtr, hsrc, htgt, hproj, _⟩
    rw [htgt] at hq₂
    rcases hq₂ with ⟨t, htT, rfl⟩
    refine ⟨t.1, hsrc ▸ ⟨t, htT, rfl⟩, [some t.2.1], .stepL (hTtr t htT) .refl, ?_⟩
    rw [reduceOption_cons_some', reduceOption_cons_some', reduceOption_nil', reduceOption_nil',
      List.map_cons, List.map_nil, hproj t htT]
  | none =>
    rcases htr with ⟨r₁, r₂, hA, hr₁, hcase | hcase⟩
    · rw [hcase] at hq₂
      rcases Set.mem_insert_iff.mp hq₂ with rfl | hq₂'
      · exact ⟨r₁, hr₁, [none], .stepL hA .refl, rfl⟩
      · exact ⟨q₂, hq₂', [], .refl, rfl⟩
    · rw [hcase] at hq₂
      rcases Set.mem_insert_iff.mp hq₂ with rfl | hq₂'
      · exact ⟨r₁, hr₁, [none], .stepL hA .refl, rfl⟩
      · exact ⟨q₂, hq₂'.1, [], .refl, rfl⟩

/-- Single-step forward lifting for `subsetAutomaton A i`. -/
theorem subsetAutomaton_step_forward {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {q'₁ q'₂ : NonemptySubset Q} {μ' : Option (TapeSymbol k l)}
    (htr : (subsetAutomaton A i).Tr q'₁ μ' q'₂) {q₁ : Q} (hq₁ : q₁ ∈ q'₁.val) :
    ∃ q₂ ∈ q'₂.val, ∃ νs : List (Option (TapeSymbol (k + 1) l)),
      A.MTr q₁ νs q₂ ∧ νs.reduceOption.map (projectFO i) = [μ'].reduceOption := by
  cases μ' with
  | some a' =>
    rcases htr with ⟨T, hTtr, hsrc, htgt, hproj, _⟩
    rw [hsrc] at hq₁
    rcases hq₁ with ⟨t, htT, rfl⟩
    refine ⟨t.2.2, htgt ▸ ⟨t, htT, rfl⟩, [some t.2.1], .stepL (hTtr t htT) .refl, ?_⟩
    rw [reduceOption_cons_some', reduceOption_cons_some', reduceOption_nil', reduceOption_nil',
      List.map_cons, List.map_nil, hproj t htT]
  | none =>
    rcases htr with ⟨r₁, r₂, hA, hr₁, hcase | hcase⟩
    · exact ⟨q₁, hcase ▸ Set.mem_insert_of_mem _ hq₁, [], .refl, rfl⟩
    · by_cases heq : q₁ = r₁
      · subst heq
        exact ⟨r₂, hcase ▸ Set.mem_insert _ _, [none], .stepL hA .refl, rfl⟩
      · exact ⟨q₁, hcase ▸ Set.mem_insert_of_mem _ ⟨hq₁, heq⟩, [], .refl, rfl⟩

/-- Multi-step backward lifting for `subsetAutomaton A i`. -/
theorem subsetAutomaton_mTr_backward {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {q'₁ q'₂ : NonemptySubset Q} {νs' : List (Option (TapeSymbol k l))}
    (hmtr : (subsetAutomaton A i).MTr q'₁ νs' q'₂) {q₂ : Q} (hq₂ : q₂ ∈ q'₂.val) :
    ∃ q₁ ∈ q'₁.val, ∃ νs : List (Option (TapeSymbol (k + 1) l)),
      A.MTr q₁ νs q₂ ∧ νs.reduceOption.map (projectFO i) = νs'.reduceOption := by
  induction hmtr generalizing q₂ with
  | refl => exact ⟨q₂, hq₂, [], .refl, rfl⟩
  | @stepL p μ r ms q htr _ ih =>
    obtain ⟨qr, hqr, νs₂, hm₂, hr₂⟩ := ih hq₂
    obtain ⟨qp, hqp, νs₁, hm₁, hr₁⟩ := subsetAutomaton_step_backward htr hqr
    refine ⟨qp, hqp, νs₁ ++ νs₂, hm₁.comp _ hm₂, ?_⟩
    rw [List.reduceOption_append, List.map_append, hr₁, hr₂]
    cases μ <;> rfl

/-- Multi-step forward lifting for `subsetAutomaton A i`. -/
theorem subsetAutomaton_mTr_forward {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {q'₁ q'₂ : NonemptySubset Q} {νs' : List (Option (TapeSymbol k l))}
    (hmtr : (subsetAutomaton A i).MTr q'₁ νs' q'₂) {q₁ : Q} (hq₁ : q₁ ∈ q'₁.val) :
    ∃ q₂ ∈ q'₂.val, ∃ νs : List (Option (TapeSymbol (k + 1) l)),
      A.MTr q₁ νs q₂ ∧ νs.reduceOption.map (projectFO i) = νs'.reduceOption := by
  induction hmtr generalizing q₁ with
  | refl => exact ⟨q₁, hq₁, [], .refl, rfl⟩
  | @stepL p μ r ms q htr _ ih =>
    obtain ⟨qr, hqr, νs₁, hm₁, hr₁⟩ := subsetAutomaton_step_forward htr hq₁
    obtain ⟨qq, hqq, νs₂, hm₂, hr₂⟩ := ih hqr
    refine ⟨qq, hqq, νs₁ ++ νs₂, hm₁.comp _ hm₂, ?_⟩
    rw [List.reduceOption_append, List.map_append, hr₁, hr₂]
    cases μ <;> rfl

/-- Splitting a list `νs` at its `n`-th `some` entry (`n < νs.reduceOption.length`). -/
private lemma list_split_at_nth_some {α : Type*} (νs : List (Option α)) {n : ℕ}
    (hn : n < νs.reduceOption.length) :
    ∃ νs₁ a νs₂, νs = νs₁ ++ some a :: νs₂ ∧ νs₁.reduceOption.length = n := by
  induction νs generalizing n with
  | nil =>
    rw [reduceOption_nil'] at hn
    simp at hn
  | cons μ νs ih =>
    cases μ with
    | none =>
      rw [reduceOption_cons_none'] at hn
      obtain ⟨νs₁, a, νs₂, rfl, hlen⟩ := ih hn
      exact ⟨none :: νs₁, a, νs₂, rfl, hlen⟩
    | some b =>
      rw [reduceOption_cons_some', List.length_cons] at hn
      cases n with
      | zero => exact ⟨[], b, νs, rfl, rfl⟩
      | succ n =>
        obtain ⟨νs₁, a, νs₂, rfl, hlen⟩ := ih (n := n) (by omega)
        exact ⟨some b :: νs₁, a, νs₂, rfl, by
          rw [reduceOption_cons_some', List.length_cons, hlen]⟩

/-- Path lifting for `subsetAutomaton A i` (`main.tex:985-990`): any path `q'₀ →* q'` in `A'`
reading a word of length `> n` lifts to a path `q₀ →* q` in `A` with `q₀ ∈ q'₀`, `q ∈ q'`,
matching projection, and whose `(n+1)`-th non-`ε` symbol has `x_i = true`. -/
theorem subsetAutomaton_mTr_lift {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {q'₀ q'end : NonemptySubset Q} {νs' : List (Option (TapeSymbol k l))}
    (hmtr : (subsetAutomaton A i).MTr q'₀ νs' q'end) {n : ℕ}
    (hn : n < νs'.reduceOption.length) :
    ∃ q₀ ∈ q'₀.val, ∃ qend ∈ q'end.val, ∃ νs : List (Option (TapeSymbol (k + 1) l)),
      A.MTr q₀ νs qend ∧
      νs.reduceOption.map (projectFO i) = νs'.reduceOption ∧
      ∃ hlen : n < νs.reduceOption.length, (νs.reduceOption[n]'hlen).1 i = true := by
  obtain ⟨νs'₁, a', νs'₂, rfl, hlen₁⟩ := list_split_at_nth_some νs' hn
  obtain ⟨q'a, hm₁, hm₂₃⟩ := LTS.MTr.split hmtr
  obtain ⟨q'b, hstep, hm₂⟩ := LTS.MTr.cons_iff.mp hm₂₃
  rcases hstep with ⟨T, hTtr, hsrc, htgt, hproj, ⟨t, ⟨htT, htbit⟩, _⟩⟩
  have ht1_mem : t.1 ∈ q'a.val := hsrc ▸ ⟨t, htT, rfl⟩
  have ht2_mem : t.2.2 ∈ q'b.val := htgt ▸ ⟨t, htT, rfl⟩
  obtain ⟨q₀, hq₀, νs₁, hA₁, hred₁⟩ := subsetAutomaton_mTr_backward hm₁ ht1_mem
  obtain ⟨qend, hqend, νs₂, hA₂, hred₂⟩ := subsetAutomaton_mTr_forward hm₂ ht2_mem
  have hred_eq : (νs₁ ++ some t.2.1 :: νs₂).reduceOption =
      νs₁.reduceOption ++ t.2.1 :: νs₂.reduceOption := by
    rw [List.reduceOption_append, reduceOption_cons_some']
  refine ⟨q₀, hq₀, qend, hqend, νs₁ ++ some t.2.1 :: νs₂,
    hA₁.comp _ (.stepL (hTtr t htT) hA₂), ?_, ?_⟩
  · rw [hred_eq, List.map_append, List.map_cons, hred₁, hred₂, hproj t htT,
      List.reduceOption_append, reduceOption_cons_some']
  · have hlen_νs₁ : νs₁.reduceOption.length = n := by
      have := congrArg List.length hred₁
      simpa [hlen₁] using this
    have hlt : n < (νs₁ ++ some t.2.1 :: νs₂).reduceOption.length := by
      rw [hred_eq, List.length_append, List.length_cons, hlen_νs₁]
      omega
    refine ⟨hlt, ?_⟩
    have hget : (νs₁ ++ some t.2.1 :: νs₂).reduceOption[n]'hlt = t.2.1 := by
      simp only [hred_eq]
      rw [List.getElem_append_right (by omega)]
      simp [hlen_νs₁]
    rw [hget]
    exact htbit

/-- Finite `ε`-simulation lemma for `subsetAutomaton A i`: if every state in `S₁` can `ε`-reach
`S₂` and every state in `S₂` is `ε`-reachable from `S₁`, then `A'` has a finite `ε`-path from
`S₁` to `S₂`. -/
theorem subsetAutomaton_eps_mTr [Finite Q] {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {S₁ S₂ : NonemptySubset Q}
    (hfwd : ∀ q₁ ∈ S₁.val, ∃ q₂ ∈ S₂.val, A.τSTr q₁ q₂)
    (hbwd : ∀ q₂ ∈ S₂.val, ∃ q₁ ∈ S₁.val, A.τSTr q₁ q₂) :
    ∃ νs : List (Option (TapeSymbol k l)),
      νs.reduceOption = [] ∧ (subsetAutomaton A i).MTr S₁ νs S₂ := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let U : Set Q := { q | (∃ q₁ ∈ S₁.val, A.τSTr q₁ q) ∧ (∃ q₂ ∈ S₂.val, A.τSTr q q₂) }
  have hS₁_U : S₁.val ⊆ U := fun q₁ hq₁ ↦ ⟨⟨q₁, hq₁, .refl⟩, hfwd q₁ hq₁⟩
  have hS₂_U : S₂.val ⊆ U := fun q₂ hq₂ ↦ ⟨hbwd q₂ hq₂, ⟨q₂, hq₂, .refl⟩⟩
  have hU_ne : U.Nonempty := S₁.nonempty.mono hS₁_U
  let SU : NonemptySubset Q := ⟨U, hU_ne⟩
  let rem (S : NonemptySubset Q) : Finset Q := Finset.univ.filter (fun q ↦ q ∈ U ∧ q ∉ S.val)
  have hgrow : ∀ m (S : NonemptySubset Q), S₁.val ⊆ S.val → S.val ⊆ U → (rem S).card = m →
      ∃ νs : List (Option (TapeSymbol k l)),
        νs.reduceOption = [] ∧ (subsetAutomaton A i).MTr S νs SU := by
    intro m
    induction m with
    | zero =>
      intro S _ hSU hcard
      have hSU_eq : S = SU := by
        ext q
        constructor
        · exact fun h ↦ hSU h
        · intro hqU
          have hqU' : q ∈ U := hqU
          by_contra hqS
          have hmem : q ∈ rem S := by simp [rem, hqU', hqS]
          have hpos : 0 < (rem S).card := Finset.card_pos.mpr ⟨q, hmem⟩
          omega
      subst hSU_eq
      exact ⟨[], rfl, .refl⟩
    | succ m ih =>
      intro S hS₁S hSU hcard
      have hne : (rem S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨q_target, hqt_mem⟩ := hne
      simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and] at hqt_mem
      rcases hqt_mem with ⟨⟨⟨q₁, hq₁, hreach⟩, hto₂⟩, hqt_notS⟩
      have hedge : ∀ {a b : Q}, A.τSTr a b → a ∈ S.val → b ∈ U → b ∉ S.val →
          ∃ r₁ ∈ S.val, ∃ r₂ ∈ U, r₂ ∉ S.val ∧ A.Tr r₁ none r₂ := by
        intro a b htr
        induction htr with
        | refl => intro ha _ hna; exact absurd ha hna
        | @tail x y hax hxy ih_tr =>
          intro ha hyU hy_notS
          have hxU : x ∈ U := by
            obtain ⟨q₁', hq₁', hq₁'a⟩ := (hSU ha).1
            obtain ⟨q₂', hq₂', hyq₂'⟩ := hyU.2
            exact ⟨⟨q₁', hq₁', hq₁'a.trans hax⟩, ⟨q₂', hq₂', .head hxy hyq₂'⟩⟩
          by_cases hxS : x ∈ S.val
          · exact ⟨x, hxS, y, hyU, hy_notS, hxy⟩
          · exact ih_tr ha hxU hxS
      obtain ⟨r₁, hr₁S, r₂, hr₂U, hr₂_notS, hA_tr⟩ :=
        hedge hreach (hS₁S hq₁) ⟨⟨q₁, hq₁, hreach⟩, hto₂⟩ hqt_notS
      let S' : NonemptySubset Q := ⟨insert r₂ S.val, ⟨r₂, Set.mem_insert _ _⟩⟩
      have hstep : (subsetAutomaton A i).Tr S none S' := ⟨r₁, r₂, hA_tr, hr₁S, Or.inl rfl⟩
      have hcard' : (rem S').card = m := by
        have hfeq : rem S' = (rem S).erase r₂ := by
          ext q
          simp [rem, S', and_comm]
          tauto
        rw [hfeq, Finset.card_erase_of_mem (by simp [rem, hr₂U, hr₂_notS]), hcard]
        omega
      obtain ⟨νs, hred, hmtr⟩ := ih S' (hS₁S.trans (Set.subset_insert _ _))
        (Set.insert_subset hr₂U hSU) hcard'
      exact ⟨none :: νs, hred, .stepL hstep hmtr⟩
  obtain ⟨νs₁, hred₁, hm₁⟩ := hgrow _ S₁ Set.Subset.rfl hS₁_U rfl
  have hdist_ex : ∀ q ∈ U, ∃ d : ℕ, ∃ q₂ ∈ S₂.val, A.MTr q (List.replicate d none) q₂ := by
    intro q hq
    obtain ⟨q₂, hq₂, htr⟩ := hq.2
    obtain ⟨d, hd⟩ := LTS.τSTr_iff_exists_mTr_replicate.mp htr
    exact ⟨d, q₂, hq₂, hd⟩
  let dist : Q → ℕ := fun q ↦ if hq : q ∈ U then Nat.find (hdist_ex q hq) else 0
  have hdist_eq : ∀ q (hq : q ∈ U), dist q = Nat.find (hdist_ex q hq) := by
    intro q hq
    simp only [dist]
    split_ifs
    rfl
  have hdist_spec : ∀ q ∈ U, ∃ q₂ ∈ S₂.val, A.MTr q (List.replicate (dist q) none) q₂ := by
    intro q hq
    rw [hdist_eq q hq]
    exact Nat.find_spec (hdist_ex q hq)
  have hdist_min : ∀ q ∈ U, ∀ d < dist q, ¬ ∃ q₂ ∈ S₂.val, A.MTr q (List.replicate d none) q₂ := by
    intro q hq d hd
    rw [hdist_eq q hq] at hd
    exact Nat.find_min (hdist_ex q hq) hd
  have hdist_pos : ∀ q ∈ U, q ∉ S₂.val → 0 < dist q := by
    intro q hq hnot
    by_contra h0
    have hd0 : dist q = 0 := by omega
    obtain ⟨q₂, hq₂, hm⟩ := hdist_spec q hq
    rw [hd0] at hm
    exact hnot (hm.nil_eq _ ▸ hq₂)
  have hdist_step : ∀ q ∈ U, q ∉ S₂.val →
      ∃ q' ∈ U, A.Tr q none q' ∧ dist q' < dist q := by
    intro q hq hnot
    have hpos := hdist_pos q hq hnot
    obtain ⟨q₂, hq₂, hm⟩ := hdist_spec q hq
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hd', List.replicate_succ] at hm
    obtain ⟨q', htr, hrest⟩ := LTS.MTr.cons_iff.mp hm
    have hq'_U : q' ∈ U := by
      obtain ⟨q₁, hq₁, hq₁q⟩ := hq.1
      have hq'q₂ : A.τSTr q' q₂ := LTS.τSTr_iff_exists_mTr_replicate.mpr ⟨d', hrest⟩
      exact ⟨⟨q₁, hq₁, .tail hq₁q htr⟩, ⟨q₂, hq₂, hq'q₂⟩⟩
    have hle : dist q' ≤ d' := by
      by_contra hgt
      push Not at hgt
      exact hdist_min q' hq'_U d' hgt ⟨q₂, hq₂, hrest⟩
    exact ⟨q', hq'_U, htr, by omega⟩
  let diffSet (S : NonemptySubset Q) : Finset Q :=
    Finset.univ.filter (fun q ↦ q ∈ S.val ∧ q ∉ S₂.val)
  let pot (S : NonemptySubset Q) : ℕ := (diffSet S).sum (fun q ↦ 2 ^ dist q)
  have hshrink : ∀ N (S : NonemptySubset Q), S₂.val ⊆ S.val → S.val ⊆ U → pot S = N →
      ∃ νs : List (Option (TapeSymbol k l)),
        νs.reduceOption = [] ∧ (subsetAutomaton A i).MTr S νs S₂ := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro S hS₂S hSU hpot
      by_cases hemp : diffSet S = ∅
      · have hSeq : S = S₂ := by
          ext q
          constructor
          · intro hqS
            by_contra hq₂
            have : q ∈ diffSet S := by simp [diffSet, hqS, hq₂]
            rw [hemp] at this
            simp at this
          · exact fun h ↦ hS₂S h
        subst hSeq
        exact ⟨[], rfl, .refl⟩
      · obtain ⟨q₁, hq₁_diff⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hq₁S : q₁ ∈ S.val := (Finset.mem_filter.mp hq₁_diff).2.1
        have hq₁_not₂ : q₁ ∉ S₂.val := (Finset.mem_filter.mp hq₁_diff).2.2
        obtain ⟨q₂, hq₂U, hA_tr, hdist_lt⟩ := hdist_step q₁ (hSU hq₁S) hq₁_not₂
        let S' : NonemptySubset Q := ⟨insert q₂ (S.val \ {q₁}), ⟨q₂, Set.mem_insert _ _⟩⟩
        have hstep : (subsetAutomaton A i).Tr S none S' := ⟨q₁, q₂, hA_tr, hq₁S, Or.inr rfl⟩
        have hS₂S' : S₂.val ⊆ S'.val := fun x hx ↦
          Set.mem_insert_of_mem _ ⟨hS₂S hx, fun heq ↦ hq₁_not₂ (heq ▸ hx)⟩
        have hS'U : S'.val ⊆ U :=
          Set.insert_subset hq₂U (Set.sdiff_subset.trans hSU)
        have hpot_lt : pot S' < N := by
          rw [← hpot]
          dsimp only [pot]
          have hsub : diffSet S' ⊆ insert q₂ ((diffSet S).erase q₁) := by
            intro x hx
            simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hx with ⟨hxS', hx₂⟩
            rcases Set.mem_insert_iff.mp hxS' with rfl | ⟨hxS, hxne⟩
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hxne, by simp [diffSet, hxS, hx₂]⟩)
          have hle1 : (diffSet S').sum (fun q ↦ 2 ^ dist q) ≤
              (insert q₂ ((diffSet S).erase q₁)).sum (fun q ↦ 2 ^ dist q) :=
            Finset.sum_le_sum_of_subset hsub
          have hle2 : (insert q₂ ((diffSet S).erase q₁)).sum (fun q ↦ 2 ^ dist q) ≤
              2 ^ dist q₂ + ((diffSet S).erase q₁).sum (fun q ↦ 2 ^ dist q) := by
            by_cases hmem : q₂ ∈ (diffSet S).erase q₁
            · rw [Finset.insert_eq_of_mem hmem]
              exact Nat.le_add_left _ _
            · rw [Finset.sum_insert hmem]
          have hsum_split : (diffSet S).sum (fun q ↦ 2 ^ dist q) =
              2 ^ dist q₁ + ((diffSet S).erase q₁).sum (fun q ↦ 2 ^ dist q) :=
            (Finset.add_sum_erase (diffSet S) (fun q ↦ 2 ^ dist q) hq₁_diff).symm
          have hpow_lt : 2 ^ dist q₂ < 2 ^ dist q₁ :=
            Nat.pow_lt_pow_right (by omega) hdist_lt
          omega
        obtain ⟨νs, hred, hmtr⟩ := ih (pot S') hpot_lt S' hS₂S' hS'U rfl
        exact ⟨none :: νs, hred, .stepL hstep hmtr⟩
  obtain ⟨νs₂, hred₂, hm₂⟩ := hshrink (pot SU) SU hS₂_U Set.Subset.rfl rfl
  exact ⟨νs₁ ++ νs₂, by rw [List.reduceOption_append, hred₁, hred₂]; rfl, hm₁.comp _ hm₂⟩

end SubsetAutomaton

section ComputationSteps

variable {Q : Type*} {k l : ℕ}

/-- Step 1 (`main.tex:746-755`): finite-word `ε`-automaton `A_q` accepting all nonempty words `u`
for which there exists a cycle `q →* q` in `A` visiting at least one accepting state `q_F ∈ F`
whose projected word is `u`. State `(s, seenAccept, seenSymbol)`. -/
def cycleAutomaton (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (q : Q) :
    εNA.FinAcc (Q × Bool × Bool) (TapeSymbol k l) where
  Tr s μ' t :=
    match μ' with
    | none =>
      A.Tr s.1 none t.1 ∧ t.2.2 = s.2.2 ∧
        (if s.2.1 then t.2.1 = true else t.2.1 = true ↔ t.1 ∈ A.accept)
    | some a' =>
      ∃ a : TapeSymbol (k + 1) l, projectFO i a = a' ∧ A.Tr s.1 (some a) t.1 ∧
        t.2.2 = true ∧ (if s.2.1 then t.2.1 = true else t.2.1 = true ↔ t.1 ∈ A.accept)
  start := { s | s.1 = q ∧ s.2.2 = false ∧ (s.2.1 = true ↔ q ∈ A.accept) }
  accept := { (q, true, true) }

/-- Step 1 language `L(A_q)` (`main.tex:746-750`). -/
def cycleLang (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (q : Q) :
    Language (TapeSymbol k l) :=
  Acceptor.language (cycleAutomaton A i q)

/-- Exact characterization of `cycleLang A i q` matching Step 1 (`main.tex:746-750`). -/
theorem mem_cycleLang_iff (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (q : Q)
    (u : List (TapeSymbol k l)) :
    u ∈ cycleLang A i q ↔
      u ≠ [] ∧ ∃ qF ∈ A.accept, ∃ νs₁ νs₂ : List (Option (TapeSymbol (k + 1) l)),
        A.MTr q νs₁ qF ∧ A.MTr qF νs₂ q ∧
        (νs₁ ++ νs₂).reduceOption.map (projectFO i) = u := by
  classical
  rw [cycleLang, εNA.FinAcc.mem_language_iff]
  constructor
  · rintro ⟨⟨s₀, acc₀, sym₀⟩, ⟨hs₀, hsym₀, hacc₀⟩, ⟨t, acct, symt⟩, ht_eq, νs', rfl, hmtr⟩
    simp only [cycleAutomaton, Set.mem_singleton_iff, Prod.mk.injEq] at ht_eq
    rcases ht_eq with ⟨htq, rfl, rfl⟩
    subst htq
    dsimp only at hs₀ hsym₀ hacc₀
    obtain rfl : s₀ = t := hs₀
    obtain rfl : sym₀ = false := hsym₀
    have hgo : ∀ {p r : Q × Bool × Bool} {ms' : List (Option (TapeSymbol k l))},
        (cycleAutomaton A i s₀).MTr p ms' r →
        (∃ ms : List (Option (TapeSymbol (k + 1) l)),
          A.MTr p.1 ms r.1 ∧ ms.reduceOption.map (projectFO i) = ms'.reduceOption) ∧
        (p.2.2 = false → r.2.2 = true → ms'.reduceOption ≠ []) ∧
        (p.2.1 = false → r.2.1 = true →
          ∃ qF ∈ A.accept, ∃ ms₁ ms₂ : List (Option (TapeSymbol (k + 1) l)),
            A.MTr p.1 ms₁ qF ∧ A.MTr qF ms₂ r.1 ∧
            (ms₁ ++ ms₂).reduceOption.map (projectFO i) = ms'.reduceOption) := by
      intro p r ms' h
      induction h with
      | refl =>
        refine ⟨⟨[], .refl, rfl⟩, fun hp hr ↦ by rw [hp] at hr; simp at hr,
          fun hp hr ↦ by rw [hp] at hr; simp at hr⟩
      | @stepL p μ' y ms'' r htr hrest ih =>
        rcases ih with ⟨⟨ms, hAm, hred⟩, hsym_ih, hacc_ih⟩
        cases μ' with
        | none =>
          rcases htr with ⟨hA, hsym_y, hacc_y⟩
          refine ⟨⟨none :: ms, .stepL hA hAm, hred⟩,
            fun hp hr ↦ hsym_ih (hsym_y.trans hp) hr, fun hp hr ↦ ?_⟩
          rw [hp] at hacc_y
          simp only [Bool.false_eq_true, ↓reduceIte] at hacc_y
          cases hy : y.2.1
          · obtain ⟨qF, hqF, ms₁, ms₂, hm₁, hm₂, hred'⟩ := hacc_ih hy hr
            exact ⟨qF, hqF, none :: ms₁, ms₂, .stepL hA hm₁, hm₂, hred'⟩
          · exact ⟨y.1, hacc_y.mp hy, [none], ms, .stepL hA .refl, hAm, hred⟩
        | some a' =>
          rcases htr with ⟨a, hproj, hA, hsym_y, hacc_y⟩
          refine ⟨⟨some a :: ms, .stepL hA hAm, by
              rw [reduceOption_cons_some', reduceOption_cons_some', List.map_cons, hproj, hred]⟩,
            fun _ _ ↦ by
              rw [reduceOption_cons_some']
              exact List.cons_ne_nil _ _,
            fun hp hr ↦ ?_⟩
          rw [hp] at hacc_y
          simp only [Bool.false_eq_true, ↓reduceIte] at hacc_y
          cases hy : y.2.1
          · obtain ⟨qF, hqF, ms₁, ms₂, hm₁, hm₂, hred'⟩ := hacc_ih hy hr
            exact ⟨qF, hqF, some a :: ms₁, ms₂, .stepL hA hm₁, hm₂, by
              rw [List.cons_append, reduceOption_cons_some', reduceOption_cons_some',
                List.map_cons, hproj, hred']⟩
          · exact ⟨y.1, hacc_y.mp hy, [some a], ms, .stepL hA .refl, hAm, by
              rw [List.singleton_append, reduceOption_cons_some', reduceOption_cons_some',
                List.map_cons, hproj, hred]⟩
    obtain ⟨⟨ms, hAm, hred⟩, hsym_ne, hacc_split⟩ := hgo hmtr
    refine ⟨hsym_ne rfl rfl, ?_⟩
    cases hacc0_val : acc₀
    · exact hacc_split hacc0_val rfl
    · exact ⟨s₀, hacc₀.mp hacc0_val, [], ms, .refl, hAm, hred⟩
  · rintro ⟨hne, qF, hqF, νs₁, νs₂, hm₁, hm₂, rfl⟩
    have hlift : ∀ {s t : Q} {νs : List (Option (TapeSymbol (k + 1) l))}
        (acc sym : Bool), A.MTr s νs t →
        ∃ acc' sym',
          (cycleAutomaton A i q).MTr (s, acc, sym) (νs.map (Option.map (projectFO i)))
            (t, acc', sym') ∧
          (acc = true → acc' = true) ∧
          (t ∈ A.accept → νs ≠ [] → acc' = true) ∧
          (sym = true → sym' = true) ∧
          (νs.reduceOption ≠ [] → sym' = true) := by
      intro s t νs acc sym hm
      induction hm generalizing acc sym with
      | refl =>
        exact ⟨acc, sym, .refl, id, fun _ h ↦ absurd rfl h, id, fun h ↦ absurd rfl h⟩
      | @stepL s μ y νs' t htr hrest ih =>
        let acc1 : Bool := acc || decide (y ∈ A.accept)
        let sym1 : Bool := sym || μ.isSome
        have hstep : (cycleAutomaton A i q).Tr (s, acc, sym) (Option.map (projectFO i) μ)
            (y, acc1, sym1) := by
          cases μ with
          | none =>
            refine ⟨htr, by simp [sym1], ?_⟩
            cases acc <;> simp [acc1]
          | some a =>
            refine ⟨a, rfl, htr, by simp [sym1], ?_⟩
            cases acc <;> simp [acc1]
        obtain ⟨acc', sym', hmtr', ha1, ha2, hs1, hs2⟩ := ih acc1 sym1
        refine ⟨acc', sym', .stepL hstep hmtr',
          fun ha ↦ ha1 (by simp [acc1, ha]),
          fun ht _ ↦ ?_,
          fun hs ↦ hs1 (by simp [sym1, hs]),
          fun hred ↦ ?_⟩
        · cases νs' with
          | nil =>
            have hy : y = t := hrest.nil_eq _
            subst hy
            exact ha1 (by simp [acc1, ht])
          | cons _ _ => exact ha2 ht (List.cons_ne_nil _ _)
        · cases μ with
          | none => exact hs2 hred
          | some _ => exact hs1 (by simp [sym1])
    let acc₀ : Bool := decide (q ∈ A.accept)
    obtain ⟨acc₁, sym₁, hmtr₁, ha₁_mono, ha₁_end, _, hs₁_ne⟩ := hlift acc₀ false hm₁
    have hacc₁ : acc₁ = true := by
      cases νs₁ with
      | nil =>
        have hqqF : q = qF := hm₁.nil_eq _
        subst hqqF
        exact ha₁_mono (by simp [acc₀, hqF])
      | cons _ _ => exact ha₁_end hqF (List.cons_ne_nil _ _)
    obtain ⟨acc₂, sym₂, hmtr₂, ha₂_mono, _, hs₂_mono, hs₂_ne⟩ := hlift acc₁ sym₁ hm₂
    have hacc₂ : acc₂ = true := ha₂_mono hacc₁
    have hsym₂ : sym₂ = true := by
      have hne_or : νs₁.reduceOption ≠ [] ∨ νs₂.reduceOption ≠ [] := by
        by_contra hboth
        push Not at hboth
        apply hne
        simp [List.reduceOption_append, hboth.1, hboth.2]
      rcases hne_or with h1 | h2
      · exact hs₂_mono (hs₁_ne h1)
      · exact hs₂_ne h2
    have hmtr₂' : (cycleAutomaton A i q).MTr (qF, acc₁, sym₁)
        (νs₂.map (Option.map (projectFO i))) (q, true, true) := by
      simpa [hacc₂, hsym₂] using hmtr₂
    refine ⟨(q, acc₀, false), ⟨rfl, rfl, by simp [acc₀]⟩, (q, true, true), rfl,
      (νs₁ ++ νs₂).map (Option.map (projectFO i)), reduceOption_map_option' _ _, ?_⟩
    rw [List.map_append]
    exact hmtr₁.comp _ hmtr₂'

/-- Step 1 language never contains the empty word. -/
theorem nil_notMem_cycleLang (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (q : Q) :
    [] ∉ cycleLang A i q := by
  rw [mem_cycleLang_iff]
  rintro ⟨hne, _⟩
  exact hne rfl

/-- Step 2 (`main.tex:757-760`): finite-word `ε`-automaton `A_{q₁, q₂}` accepting
`Π_{≠ i}(L(A, q₁, q₂))`. -/
def pairProjAutomaton (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (q₁ q₂ : Q) :
    εNA.FinAcc Q (TapeSymbol k l) where
  Tr s μ' t :=
    match μ' with
    | none => A.Tr s none t
    | some a' => ∃ a, projectFO i a = a' ∧ A.Tr s (some a) t
  start := {q₁}
  accept := {q₂}

/-- Step 2 language `Π_{≠ i}(L(A, q₁, q₂))`. -/
def pairProjLang (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (q₁ q₂ : Q) :
    Language (TapeSymbol k l) :=
  Acceptor.language (pairProjAutomaton A i q₁ q₂)

/-- Exact characterization of `pairProjLang A i q₁ q₂` (`main.tex:757-760`). -/
theorem mem_pairProjLang_iff (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (q₁ q₂ : Q) (u : List (TapeSymbol k l)) :
    u ∈ pairProjLang A i q₁ q₂ ↔
      ∃ νs : List (Option (TapeSymbol (k + 1) l)),
        A.MTr q₁ νs q₂ ∧ νs.reduceOption.map (projectFO i) = u := by
  rw [pairProjLang, εNA.FinAcc.mem_language_iff]
  constructor
  · rintro ⟨s, hs, t, ht, νs', rfl, hmtr⟩
    obtain rfl : s = q₁ := hs
    obtain rfl : t = q₂ := ht
    have hlift : ∀ {x y : Q} {ms' : List (Option (TapeSymbol k l))},
        (pairProjAutomaton A i s t).MTr x ms' y →
        ∃ ms : List (Option (TapeSymbol (k + 1) l)),
          A.MTr x ms y ∧ ms.reduceOption.map (projectFO i) = ms'.reduceOption := by
      intro x y ms' h
      induction h with
      | refl => exact ⟨[], .refl, rfl⟩
      | @stepL x μ' r ms'' y htr _ ih =>
        obtain ⟨ms, hAm, hred⟩ := ih
        cases μ' with
        | none => exact ⟨none :: ms, .stepL htr hAm, hred⟩
        | some a' =>
          rcases htr with ⟨a, rfl, hA⟩
          exact ⟨some a :: ms, .stepL hA hAm, by
            rw [reduceOption_cons_some', reduceOption_cons_some', List.map_cons, hred]⟩
    exact hlift hmtr
  · rintro ⟨νs, hmtr, rfl⟩
    refine ⟨q₁, rfl, q₂, rfl, νs.map (Option.map (projectFO i)),
      reduceOption_map_option' _ _, ?_⟩
    induction hmtr with
    | refl => exact .refl
    | @stepL x μ r ms y htr _ ih =>
      cases μ with
      | none => exact .stepL htr ih
      | some a => exact .stepL ⟨a, rfl, htr⟩ ih

/-- Step 3 (`main.tex:761-765`): finite-word `ε`-automaton
`A_{U_q} = ⋃_{r ∈ Q} (A_{q, r} ∩ A_r)`. -/
def automatonU (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (q : Q) :
    εNA.FinAcc (Σ _ : Q, Q × (Q × Bool × Bool)) (TapeSymbol k l) :=
  epsFinAccIUnion fun r ↦ epsFinAccInter (pairProjAutomaton A i q r) (cycleAutomaton A i r)

/-- Step 3 language `U_q = ⋃_{r ∈ Q} (Π_{≠ i}(L(A, q, r)) ∩ L(A_r))` (`main.tex:762-764`). -/
def langU (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (q : Q) :
    Language (TapeSymbol k l) :=
  ⨆ r : Q, pairProjLang A i q r ⊓ cycleLang A i r

/-- `automatonU A i q` accepts `langU A i q`. -/
theorem language_automatonU (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (q : Q) :
    Acceptor.language (automatonU A i q) = langU A i q := by
  rw [automatonU, language_epsFinAccIUnion]
  congr 1
  funext r
  exact language_epsFinAccInter (pairProjAutomaton A i q r) (cycleAutomaton A i r)

/-- Membership in `langU A i q`. -/
theorem mem_langU_iff (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (q : Q)
    (u : List (TapeSymbol k l)) :
    u ∈ langU A i q ↔ ∃ r : Q, u ∈ pairProjLang A i q r ∧ u ∈ cycleLang A i r := by
  rw [langU, mem_language_iSup_iff]
  rfl

/-- `langU A i q` never contains the empty word. -/
theorem nil_notMem_langU (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (q : Q) :
    [] ∉ langU A i q := by
  rw [mem_langU_iff]
  rintro ⟨r, _, hcyc⟩
  exact nil_notMem_cycleLang A i r hcyc

/-- Step 4 (`main.tex:766-773`): finite-word `ε`-automaton `A'_{U'_{q'}}` accepting
`U'_{q'} = L(A', q', q') ∩ ⋂_{q ∈ q'} U_q`. -/
def automatonU' (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (q' : NonemptySubset Q) :
    εNA.FinAcc (NonemptySubset Q × (q'.val → Σ _ : Q, Q × (Q × Bool × Bool))) (TapeSymbol k l) :=
  epsFinAccInter ((subsetAutomaton A i).pairFinAcc q' q')
    (epsFinAccIInter fun q : q'.val ↦ automatonU A i q.1)

/-- Step 4 language `U'_{q'} = L(A', q', q') ∩ ⋂_{q ∈ q'} U_q` (`main.tex:713-715, 769-772`). -/
def langU' (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (q' : NonemptySubset Q) : Language (TapeSymbol k l) :=
  (subsetAutomaton A i).pairLang q' q' ⊓ ⨅ q : q'.val, langU A i q.1

/-- Membership in `langU' A i q'`. -/
theorem mem_langU'_iff (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (q' : NonemptySubset Q) (u : List (TapeSymbol k l)) :
    u ∈ langU' A i q' ↔
      u ∈ (subsetAutomaton A i).pairLang q' q' ∧ ∀ q ∈ q'.val, u ∈ langU A i q := by
  rw [langU', Language.mem_inf, mem_language_iInf_iff]
  simp

/-- `automatonU' A i q'` accepts `langU' A i q'` when `Q` is finite. -/
theorem language_automatonU' [Finite Q] (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (q' : NonemptySubset Q) :
    Acceptor.language (automatonU' A i q') = langU' A i q' := by
  rw [automatonU', language_epsFinAccInter, language_epsFinAccIInter]
  ext u
  rw [mem_langU'_iff, Language.mem_inf, mem_language_iInf_iff,
    ← εBuchi.pairLang_eq_language_pairFinAcc]
  simp [language_automatonU]

/-- `langU' A i q'` never contains the empty word. -/
theorem nil_notMem_langU' (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (q' : NonemptySubset Q) : [] ∉ langU' A i q' := by
  rw [mem_langU'_iff]
  rintro ⟨_, hall⟩
  obtain ⟨q, hq⟩ := q'.nonempty
  exact nil_notMem_langU A i q (hall q hq)

/-- Index type for states `q'` of `A'` with `q' ∩ F ≠ ∅` (`main.tex:767-768`). -/
abbrev AcceptingSubset (A : εBuchi Q (TapeSymbol (k + 1) l)) :=
  { q' : NonemptySubset Q // (q'.val ∩ A.accept).Nonempty }

/-- Steps 5–6 literal construction of `A''` (`main.tex:774-797`): attaches the widget for
`automatonU' A i q'` to every state `q'` of `A'` with `q' ∩ F ≠ ∅`. -/
def universalAutomaton (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) :
    εBuchi
      (AttachedState (NonemptySubset Q) (AcceptingSubset A)
        (fun q' ↦ NonemptySubset Q × (q'.1.val → Σ _ : Q, Q × (Q × Bool × Bool))))
      (TapeSymbol k l) :=
  attachWidgets (subsetAutomaton A i) Subtype.val (fun q' ↦ automatonU' A i q'.1)

/-- Exact language characterization of the paper's literal automaton `A''`
(`universalAutomaton A i`). -/
theorem mem_universalAutomaton_language_iff [Finite Q]
    (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (w'' : ωSequence (TapeSymbol k l)) :
    w'' ∈ (universalAutomaton A i).language ↔
      ∃ q' : NonemptySubset Q, (q'.val ∩ A.accept).Nonempty ∧
        ∃ q'₀ ∈ (subsetAutomaton A i).start,
          ∃ u₁ ∈ (subsetAutomaton A i).pairLang q'₀ q',
            ∃ w₂ ∈ (langU' A i q')^ω, u₁ ++ω w₂ = w'' := by
  have hnil : ∀ q' : AcceptingSubset A, [] ∉ Acceptor.language (automatonU' A i q'.1) := by
    intro q'
    rw [language_automatonU']
    exact nil_notMem_langU' A i q'.1
  rw [universalAutomaton, attachWidgets_language_eq _ _ _ hnil]
  simp only [ωLanguage.mem_iSup, ωLanguage.mem_hmul, Subtype.exists]
  constructor
  · rintro ⟨q', hq', q'₀, hq'₀, u₁, hu₁, w₂, hw₂, rfl⟩
    rw [language_automatonU'] at hw₂
    exact ⟨q', hq', q'₀, hq'₀, u₁, hu₁, w₂, hw₂, rfl⟩
  · rintro ⟨q', hq', q'₀, hq'₀, u₁, hu₁, w₂, hw₂, rfl⟩
    refine ⟨q', hq', q'₀, hq'₀, u₁, hu₁, w₂, ?_, rfl⟩
    rwa [language_automatonU']

/-- Repaired Step 4 finite-word automaton for a fixed cycle-state assignment `f : Q → Q`:
accepts `L(A', q', q') ∩ ⋂_{q ∈ q'} (Π_{≠ i}(L(A, q, f q)) ∩ L(A_{f q}))`. -/
def repairedAutomatonU' (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (q' : NonemptySubset Q) (f : Q → Q) :
    εNA.FinAcc (NonemptySubset Q × (q'.val → Q × (Q × Bool × Bool))) (TapeSymbol k l) :=
  epsFinAccInter ((subsetAutomaton A i).pairFinAcc q' q')
    (epsFinAccIInter fun q : q'.val ↦
      epsFinAccInter (pairProjAutomaton A i q.1 (f q.1)) (cycleAutomaton A i (f q.1)))

/-- Repaired Step 4 language `W_{q', f} = L(A', q', q') ∩ ⋂_{q ∈ q'} (L(A_{q, f q}) ∩ L(A_{f q}))`,
moving the choice of cycle state `r = f q` outside the widget's `ω`-power. -/
def repairedLangU' (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (q' : NonemptySubset Q) (f : Q → Q) : Language (TapeSymbol k l) :=
  (subsetAutomaton A i).pairLang q' q' ⊓
    ⨅ q : q'.val, (pairProjLang A i q.1 (f q.1) ⊓ cycleLang A i (f q.1))

/-- Membership in `repairedLangU' A i q' f`. -/
theorem mem_repairedLangU'_iff (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (q' : NonemptySubset Q) (f : Q → Q) (u : List (TapeSymbol k l)) :
    u ∈ repairedLangU' A i q' f ↔
      u ∈ (subsetAutomaton A i).pairLang q' q' ∧
        ∀ q ∈ q'.val, u ∈ pairProjLang A i q (f q) ∧ u ∈ cycleLang A i (f q) := by
  rw [repairedLangU', Language.mem_inf, mem_language_iInf_iff]
  simp [Language.mem_inf]

/-- `repairedAutomatonU' A i q' f` accepts `repairedLangU' A i q' f` when `Q` is finite. -/
theorem language_repairedAutomatonU' [Finite Q] (A : εBuchi Q (TapeSymbol (k + 1) l))
    (i : Fin (k + 1)) (q' : NonemptySubset Q) (f : Q → Q) :
    Acceptor.language (repairedAutomatonU' A i q' f) = repairedLangU' A i q' f := by
  rw [repairedAutomatonU', language_epsFinAccInter, language_epsFinAccIInter]
  ext u
  rw [mem_repairedLangU'_iff, Language.mem_inf, mem_language_iInf_iff,
    ← εBuchi.pairLang_eq_language_pairFinAcc]
  simp [language_epsFinAccInter, pairProjLang, cycleLang]

/-- `repairedLangU' A i q' f` never contains the empty word. -/
theorem nil_notMem_repairedLangU' (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (q' : NonemptySubset Q) (f : Q → Q) : [] ∉ repairedLangU' A i q' f := by
  rw [mem_repairedLangU'_iff]
  rintro ⟨_, hall⟩
  obtain ⟨q, hq⟩ := q'.nonempty
  exact nil_notMem_cycleLang A i (f q) (hall q hq).2

/-- `repairedLangU' A i q' f` is contained in the paper's `langU' A i q'`. -/
theorem repairedLangU'_le_langU' (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (q' : NonemptySubset Q) (f : Q → Q) :
    repairedLangU' A i q' f ≤ langU' A i q' := by
  intro u hu
  have hu' : u ∈ repairedLangU' A i q' f := hu
  rw [mem_repairedLangU'_iff] at hu'
  change u ∈ langU' A i q'
  rw [mem_langU'_iff]
  exact ⟨hu'.1, fun q hq ↦ (mem_langU_iff A i q u).mpr ⟨f q, hu'.2 q hq⟩⟩

/-- Repaired Steps 5–6 universal-quantification automaton `A''_repaired`: attaches one widget per
pair `(q', f)` with `q' ∩ F ≠ ∅` and `f : Q → Q`, moving the union over target cycle states
outside the `ω`-power so that every widget run stays on a fixed accepting cycle per state
`q ∈ q'`. -/
def repairedUniversalAutomaton (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) :
    εBuchi
      (AttachedState (NonemptySubset Q) (AcceptingSubset A × (Q → Q))
        (fun p ↦ NonemptySubset Q × (p.1.1.val → Q × (Q × Bool × Bool))))
      (TapeSymbol k l) :=
  attachWidgets (subsetAutomaton A i) (fun p ↦ p.1.1)
    (fun p ↦ repairedAutomatonU' A i p.1.1 p.2)

/-- Exact language characterization of `repairedUniversalAutomaton A i`. -/
theorem mem_repairedUniversalAutomaton_language_iff [Finite Q]
    (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (w'' : ωSequence (TapeSymbol k l)) :
    w'' ∈ (repairedUniversalAutomaton A i).language ↔
      ∃ q' : NonemptySubset Q, (q'.val ∩ A.accept).Nonempty ∧ ∃ f : Q → Q,
        ∃ q'₀ ∈ (subsetAutomaton A i).start,
          ∃ u₁ ∈ (subsetAutomaton A i).pairLang q'₀ q',
            ∃ w₂ ∈ (repairedLangU' A i q' f)^ω, u₁ ++ω w₂ = w'' := by
  have hnil : ∀ p : AcceptingSubset A × (Q → Q),
      [] ∉ Acceptor.language (repairedAutomatonU' A i p.1.1 p.2) := by
    intro p
    rw [language_repairedAutomatonU']
    exact nil_notMem_repairedLangU' A i p.1.1 p.2
  rw [repairedUniversalAutomaton, attachWidgets_language_eq _ _ _ hnil]
  simp only [ωLanguage.mem_iSup, ωLanguage.mem_hmul, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨q', hq', f, q'₀, hq'₀, u₁, hu₁, w₂, hw₂, rfl⟩
    rw [language_repairedAutomatonU'] at hw₂
    exact ⟨q', hq', f, q'₀, hq'₀, u₁, hu₁, w₂, hw₂, rfl⟩
  · rintro ⟨q', hq', f, q'₀, hq'₀, u₁, hu₁, w₂, hw₂, rfl⟩
    refine ⟨q', hq', f, q'₀, hq'₀, u₁, hu₁, w₂, ?_, rfl⟩
    rwa [language_repairedAutomatonU']

/-- Every word accepted by `repairedUniversalAutomaton A i` is also accepted by the paper's
literal `universalAutomaton A i`. -/
theorem repairedUniversalAutomaton_language_le_universalAutomaton [Finite Q]
    (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) :
    (repairedUniversalAutomaton A i).language ≤ (universalAutomaton A i).language := by
  rw [ωLanguage.le_def]
  intro w'' hw''
  have hw''m : w'' ∈ (repairedUniversalAutomaton A i).language := hw''
  rw [mem_repairedUniversalAutomaton_language_iff] at hw''m
  change w'' ∈ (universalAutomaton A i).language
  rw [mem_universalAutomaton_language_iff]
  rcases hw''m with ⟨q', hq', f, q'₀, hq'₀, u₁, hu₁, w₂, hw₂, rfl⟩
  exact ⟨q', hq', q'₀, hq'₀, u₁, hu₁, w₂,
    ωLanguage.le_omegaPow_congr (repairedLangU'_le_langU' A i q' f) hw₂, rfl⟩

end ComputationSteps

end Papers.arxiv_2306_04210
