module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Grobler, Sebastian Siebertz,
   "Büchi-like characterizations for Parikh-recognizable omega-languages", arXiv:2302.04087,
   https://arxiv.org/abs/2302.04087. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Buchi
public import Cslib.Computability.Languages.ExampleEventuallyZero
public import Papers.arxiv_2302_04087.BasicProps

import Mathlib.Tactic.IntervalCases

/-!
# Example 3.1 and Remark 3.2

This module formalizes Example 3.1 (`ex`, `fig:ex`, `main.tex:355-385`) and Remark 3.2
(`main.tex:387-389`): all six interpretations (PA, SPBA, PPBA, LPBA, RPA, RPBA) of the
two-state deterministic automaton `𝒜` over `{0, 1}` (`1 = a`, `0 = b`) with
`C = {(z, z), (z, ∞) | z ∈ ℕ}`, together with the proof that `L_ω(𝒜)` is deterministic
LPBA-recognizable yet not recognized by any deterministic Büchi automaton.
-/

public section

namespace Papers.arxiv_2302_04087

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata
open scoped Pointwise

/-- The transition set of the two-state automaton `𝒜` from Example 3.1 (`main.tex:355-385`),
over alphabet `Fin 2` (`1 = a`, `0 = b`) and state set `Fin 2` (`0 = q₀`, `1 = q₁`). -/
def exampleTransitions : Set (LabeledTransition (Fin 2) (Fin 2) 2) :=
  { ⟨0, 1, ![1, 0], 0⟩, ⟨0, 0, ![0, 1], 1⟩, ⟨1, 0, ![0, 1], 1⟩, ⟨1, 1, ![1, 0], 0⟩ }

theorem exampleTransitions_finite : exampleTransitions.Finite := by
  exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- The semi-linear target set `C = {(z, z), (z, ∞) | z ∈ ℕ} ⊆ (ℕ ∪ {∞})²` of Example 3.1. -/
def exampleLimitTarget : Set (Fin 2 → ℕ∞) :=
  { v | (∃ z : ℕ, v = ![(z : ℕ∞), (z : ℕ∞)]) ∨ (∃ z : ℕ, v = ![(z : ℕ∞), ⊤]) }

theorem isSemilinearSet_exampleLimitTarget : IsSemilinearSet exampleLimitTarget := by
  have h1 : IsLinearSet ({ v : Fin 2 → ℕ∞ | ∃ z : ℕ, v = ![(z : ℕ∞), (z : ℕ∞)] }) := by
    refine ⟨0, {![(1 : ℕ∞), 1]}, Set.finite_singleton _, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, zero_vadd, SetLike.mem_coe, AddSubmonoid.mem_closure_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      ext i; fin_cases i <;> simp
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      ext i; fin_cases i <;> simp
  have h2 : IsLinearSet ({ v : Fin 2 → ℕ∞ | ∃ z : ℕ, v = ![(z : ℕ∞), ⊤] }) := by
    refine ⟨![(0 : ℕ∞), ⊤], {![(1 : ℕ∞), 0]}, Set.finite_singleton _, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe,
      AddSubmonoid.mem_closure_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨z • ![(1 : ℕ∞), 0], ⟨z, rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨z, ?_⟩
      ext i; fin_cases i <;> simp
  exact h1.isSemilinearSet.union h2.isSemilinearSet

/-- The finite-target Parikh automaton `𝒜` from Example 3.1 (`C ∩ ℕ² = {(z, z) | z ∈ ℕ}`). -/
def examplePA : ParikhAutomaton (Fin 2) (Fin 2) 2 where
  init := 0
  transitions := exampleTransitions
  finite_transitions := exampleTransitions_finite
  accept := {1}
  target := { v | v 0 = v 1 }
  semilinear_target := isSemilinearSet_diag_nat

/-- The LPBA interpretation of the automaton `𝒜` from Example 3.1. -/
def exampleLPBA : LimitParikhAutomaton (Fin 2) (Fin 2) 2 where
  init := 0
  transitions := exampleTransitions
  finite_transitions := exampleTransitions_finite
  accept := {1}
  target := exampleLimitTarget
  semilinear_target := isSemilinearSet_exampleLimitTarget

private theorem example_step_unique {p a : Fin 2} {v : Fin 2 → ℕ} {q : Fin 2}
    (h : ⟨p, a, v, q⟩ ∈ exampleTransitions) :
    (a = 1 ∧ v = ![1, 0] ∧ q = 0) ∨ (a = 0 ∧ v = ![0, 1] ∧ q = 1) := by
  simp only [exampleTransitions, mem_insert_iff, mem_singleton_iff,
    LabeledTransition.mk.injEq] at h
  rcases h with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩

private theorem example_step_mem (p a : Fin 2) :
    ⟨p, a, if a = 1 then ![1, 0] else ![0, 1], if a = 1 then 0 else 1⟩ ∈ exampleTransitions := by
  fin_cases p <;> fin_cases a <;> simp [exampleTransitions]

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private theorem example_finRun_char (p q : Fin 2) (w : List (Fin 2))
    (trs : List (LabeledTransition (Fin 2) (Fin 2) 2))
    (h : FinRunFrom exampleTransitions p q w trs) :
    parikhImage trs 0 = w.count 1 ∧ parikhImage trs 1 = w.count 0 ∧
      (w = [] → q = p) ∧ (∀ u a, w = u ++ [a] → q = if a = 1 then 0 else 1) := by
  induction h with
  | nil p => exact ⟨rfl, rfl, fun _ ↦ rfl, fun u a heq ↦ by simp at heq⟩
  | @cons p₁ q₁ r₁ a v w₁ trs₁ hmem hrest ih =>
    rcases ih with ⟨hc1, hc0, hnil, hlast⟩
    rcases example_step_unique hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨(by simp [parikhImage_cons, hc1]; omega),
        by simp [parikhImage_cons, hc0], (fun h ↦ by cases h), fun u b heq ↦ ?_⟩
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact hnil rfl
      | cons x u' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact hlast u' b heq.2
    · refine ⟨by simp [parikhImage_cons, hc1],
        (by simp [parikhImage_cons, hc0]; omega), (fun h ↦ by cases h), fun u b heq ↦ ?_⟩
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact hnil rfl
      | cons x u' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact hlast u' b heq.2

private theorem example_exists_finRun (p : Fin 2) (w : List (Fin 2)) :
    ∃ q trs, FinRunFrom exampleTransitions p q w trs := by
  induction w generalizing p with
  | nil => exact ⟨p, [], FinRunFrom.nil p⟩
  | cons a w ih =>
    let q₁ : Fin 2 := if a = 1 then 0 else 1
    rcases ih q₁ with ⟨q, trs, htrs⟩
    exact ⟨q, _, FinRunFrom.cons (example_step_mem p a) htrs⟩

private theorem example_exists_omegaRun (w : ωSequence (Fin 2)) :
    ∃ r, OmegaRun exampleTransitions 0 w r := by
  let state : ℕ → Fin 2
    | 0 => 0
    | n + 1 => if w n = 1 then 0 else 1
  let r : ωSequence (LabeledTransition (Fin 2) (Fin 2) 2) :=
    ⟨fun n ↦ ⟨state n, w n, if w n = 1 then ![1, 0] else ![0, 1], state (n + 1)⟩⟩
  exact ⟨r, ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun n ↦ example_step_mem (state n) (w n)⟩⟩

private theorem example_omegaRun_state_succ {w : ωSequence (Fin 2)}
    {r : ωSequence (LabeledTransition (Fin 2) (Fin 2) 2)}
    (hrun : OmegaRun exampleTransitions 0 w r) (n : ℕ) :
    runState r (n + 1) = if w n = 1 then 0 else 1 := by
  have hm := hrun.mem n
  have hs := hrun.sym n
  have hc := hrun.chain n
  cases h : r n with
  | mk p a v q =>
    rw [h] at hm hs hc
    simp only at hs hc
    rw [runState_apply, ← hc, ← hs]
    rcases example_step_unique hm with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> simp

private theorem example_omegaRun_vec {w : ωSequence (Fin 2)}
    {r : ωSequence (LabeledTransition (Fin 2) (Fin 2) 2)}
    (hrun : OmegaRun exampleTransitions 0 w r) (n : ℕ) :
    (r n).vec = if w n = 1 then ![1, 0] else ![0, 1] := by
  have hm := hrun.mem n
  have hs := hrun.sym n
  cases h : r n with
  | mk p a v q =>
    rw [h] at hm hs
    simp only at hs
    rw [← hs]
    rcases example_step_unique hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp

/-- **Example 3.1, Bullet 1** (`main.tex:378`): as a PA,
`L(𝒜) = { w ∈ {0, 1}* · {0} | |w|₁ = |w|₀ }`. -/
theorem examplePA_language (w : List (Fin 2)) :
    w ∈ examplePA.language ↔ (∃ u, w = u ++ [0]) ∧ w.count 1 = w.count 0 := by
  rw [ParikhAutomaton.mem_language_iff]
  constructor
  · rintro ⟨q, trs, hrun, hq, hsum⟩
    have hq1 : q = 1 := hq
    subst hq1
    rcases example_finRun_char 0 1 w trs hrun with ⟨hc1, hc0, hnil, hlast⟩
    cases w using List.reverseRecOn with
    | nil => exact absurd (hnil rfl) (by decide)
    | append_singleton u a =>
      have ha : a = 0 := by
        have h1 := hlast u a rfl
        fin_cases a
        · rfl
        · simp at h1
      subst ha
      exact ⟨⟨u, rfl⟩, hc1.symm.trans (hsum.trans hc0)⟩
  · rintro ⟨⟨u, rfl⟩, hcnt⟩
    rcases example_exists_finRun 0 (u ++ [0]) with ⟨q, trs, hrun⟩
    rcases example_finRun_char 0 q (u ++ [0]) trs hrun with ⟨hc1, hc0, _, hlast⟩
    have hq1 : q = 1 := by simpa using hlast u 0 rfl
    exact ⟨q, trs, hrun, hq1, hc1.trans (hcnt.trans hc0.symm)⟩

/-- **Example 3.1, Bullet 2** (`main.tex:379`): as an SPBA, `S_ω(𝒜) = {[1, 0]}^ω` (`{ab}^ω`). -/
theorem examplePA_spbaLanguage :
    examplePA.spbaLanguage = ({([1, 0] : List (Fin 2))} : Language (Fin 2))^ω := by
  apply ωLanguage.mem_ext
  intro w
  rw [ParikhAutomaton.mem_spbaLanguage_iff, ωLanguage.omegaPow_def, ωLanguage.mem_def]
  simp_rw [ParikhAutomaton.spbaAccepts_iff]
  constructor
  · rintro ⟨r, hrun, k, hk0, hkmono, hkacc, hktgt⟩
    have hk_eq : ∀ m, k m = 2 * m ∧ w (2 * m) = 1 ∧ w (2 * m + 1) = 0 := by
      intro m
      induction m with
      | zero =>
        have hpos1 : 0 < k 1 := hk0 ▸ hkmono Nat.zero_lt_one
        have hfin1 := hrun.extract_finRunFrom (Nat.zero_le (k 1))
        rcases example_finRun_char _ _ _ _ hfin1 with ⟨hc1, hc0, _, _⟩
        have heq_cnt : (w.extract 0 (k 1)).count 1 = (w.extract 0 (k 1)).count 0 := by
          have ht0 : parikhImage (r.extract 0 (k 1)) 0 = parikhImage (r.extract 0 (k 1)) 1 := by
            have h0 := hktgt 0
            rw [hk0] at h0
            exact h0
          exact hc1.symm.trans (ht0.trans hc0)
        have hlast0 : w (k 1 - 1) = 0 := by
          have hk1acc : runState r (k 1) = 1 := (hkacc (k 1) hpos1).mpr ⟨0, rfl⟩
          have hst := example_omegaRun_state_succ hrun (k 1 - 1)
          rw [Nat.sub_add_cancel hpos1, hk1acc] at hst
          rcases fin2_eq_zero_or_one (w (k 1 - 1)) with h | h
          · exact h
          · simp [h] at hst
        have hprev1 : ∀ j < k 1 - 1, w j = 1 := by
          intro j hj
          have hjpos : 0 < j + 1 := Nat.succ_pos j
          have hjnot : runState r (j + 1) ≠ 1 := by
            intro h1
            rcases (hkacc (j + 1) hjpos).mp h1 with ⟨m', hm'⟩
            have hle : k 1 ≤ k (m' + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m'))
            omega
          have hst := example_omegaRun_state_succ hrun j
          rcases fin2_eq_zero_or_one (w j) with h | h
          · rw [h] at hst
            simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at hst
            exact (hjnot hst).elim
          · exact h
        have hcnt0 : (w.extract 0 (k 1)).count 0 = 1 := by
          have hsplit : w.extract 0 (k 1) = w.extract 0 (k 1 - 1) ++ [w (k 1 - 1)] := by
            have := extract_succ_right (xs := w) (m := 0) (n := k 1 - 1) (Nat.zero_le _)
            simpa [Nat.sub_add_cancel hpos1] using this
          rw [hsplit, List.count_append, hlast0]
          have h0zero : (w.extract 0 (k 1 - 1)).count 0 = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            rw [List.mem_iff_getElem] at hmem
            rcases hmem with ⟨j, hj, hjeq⟩
            have hlt : j < k 1 - 1 := by simpa [length_extract] using hj
            rw [get_extract (by simpa [length_extract] using hj), Nat.zero_add,
              hprev1 j hlt] at hjeq
            exact absurd hjeq (by decide)
          simp [h0zero]
        have hcnt1 : (w.extract 0 (k 1)).count 1 = k 1 - 1 := by
          have hsplit : w.extract 0 (k 1) = w.extract 0 (k 1 - 1) ++ [w (k 1 - 1)] := by
            have := extract_succ_right (xs := w) (m := 0) (n := k 1 - 1) (Nat.zero_le _)
            simpa [Nat.sub_add_cancel hpos1] using this
          rw [hsplit, List.count_append, hlast0]
          have hall1 : ∀ x ∈ w.extract 0 (k 1 - 1), x = 1 := by
            intro x hx
            rw [List.mem_iff_getElem] at hx
            rcases hx with ⟨j, hj, rfl⟩
            have hlt : j < k 1 - 1 := by simpa [length_extract] using hj
            rw [get_extract (by simpa [length_extract] using hj), Nat.zero_add]
            exact hprev1 j hlt
          have hceq : (w.extract 0 (k 1 - 1)).count 1 = (w.extract 0 (k 1 - 1)).length :=
            List.count_eq_length.mpr (by simpa using hall1)
          simp [hceq, length_extract]
        have hk1_eq : k 1 = 2 := by omega
        refine ⟨hk0, ?_, ?_⟩
        · exact hprev1 0 (by omega)
        · simpa [hk1_eq] using hlast0
      | succ m ih =>
        have hkm : k (m + 1) = 2 * (m + 1) := by
          have hnot1 : runState r (2 * m + 1) ≠ 1 := by
            rw [example_omegaRun_state_succ hrun (2 * m), ih.2.1]
            decide
          have his1 : runState r (2 * m + 2) = 1 := by
            rw [example_omegaRun_state_succ hrun (2 * m + 1), ih.2.2]
            rfl
          have hgt : k m < k (m + 1) := hkmono (Nat.lt_succ_self m)
          have hne1 : k (m + 1) ≠ 2 * m + 1 := by
            intro heq
            have h1 : runState r (k (m + 1)) = 1 :=
              (hkacc (k (m + 1)) (by omega)).mpr ⟨m, rfl⟩
            rw [heq] at h1
            exact hnot1 h1
          have hle2 : k (m + 1) ≤ 2 * m + 2 := by
            rcases (hkacc (2 * m + 2) (by omega)).mp his1 with ⟨j, hj⟩
            have hjm : m < j + 1 := by
              by_contra hle'
              have := hkmono.monotone (show j + 1 ≤ m by omega)
              omega
            have := hkmono.monotone (show m + 1 ≤ j + 1 by omega)
            omega
          omega
        have hle12 : k (m + 1) < k (m + 2) := hkmono (Nat.lt_succ_self (m + 1))
        have hfin := hrun.extract_finRunFrom (le_of_lt hle12)
        rcases example_finRun_char _ _ _ _ hfin with ⟨hc1, hc0, _, _⟩
        have heq_cnt : (w.extract (k (m + 1)) (k (m + 2))).count 1 =
            (w.extract (k (m + 1)) (k (m + 2))).count 0 :=
          hc1.symm.trans ((hktgt (m + 1)).trans hc0)
        have hlast0 : w (k (m + 2) - 1) = 0 := by
          have hk2acc : runState r (k (m + 2)) = 1 :=
            (hkacc (k (m + 2)) (by omega)).mpr ⟨m + 1, rfl⟩
          have hst := example_omegaRun_state_succ hrun (k (m + 2) - 1)
          rw [Nat.sub_add_cancel (by omega), hk2acc] at hst
          rcases fin2_eq_zero_or_one (w (k (m + 2) - 1)) with h | h
          · exact h
          · simp [h] at hst
        have hprev1 : ∀ j, k (m + 1) ≤ j → j < k (m + 2) - 1 → w j = 1 := by
          intro j hj₁ hj₂
          have hjnot : runState r (j + 1) ≠ 1 := by
            intro h1
            rcases (hkacc (j + 1) (by omega)).mp h1 with ⟨j', hj'⟩
            rcases lt_or_ge j' (m + 1) with hlt' | hge'
            · have := hkmono.monotone (show j' + 1 ≤ m + 1 by omega)
              omega
            · have := hkmono.monotone (show m + 2 ≤ j' + 1 by omega)
              omega
          have hst := example_omegaRun_state_succ hrun j
          rcases fin2_eq_zero_or_one (w j) with h | h
          · rw [h] at hst
            simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at hst
            exact (hjnot hst).elim
          · exact h
        have hsplit : w.extract (k (m + 1)) (k (m + 2)) =
            w.extract (k (m + 1)) (k (m + 2) - 1) ++ [w (k (m + 2) - 1)] := by
          have := extract_succ_right (xs := w) (m := k (m + 1)) (n := k (m + 2) - 1) (by omega)
          simpa [Nat.sub_add_cancel (show 1 ≤ k (m + 2) by omega)] using this
        have hcnt0 : (w.extract (k (m + 1)) (k (m + 2))).count 0 = 1 := by
          rw [hsplit, List.count_append, hlast0]
          have h0zero : (w.extract (k (m + 1)) (k (m + 2) - 1)).count 0 = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            rw [List.mem_iff_getElem] at hmem
            rcases hmem with ⟨j, hj, hjeq⟩
            have hlt : j < k (m + 2) - 1 - k (m + 1) := by simpa [length_extract] using hj
            rw [get_extract (by simpa [length_extract] using hj),
              hprev1 (k (m + 1) + j) (Nat.le_add_right _ _) (by omega)] at hjeq
            exact absurd hjeq (by decide)
          simp [h0zero]
        have hcnt1 : (w.extract (k (m + 1)) (k (m + 2))).count 1 = k (m + 2) - 1 - k (m + 1) := by
          rw [hsplit, List.count_append, hlast0]
          have hall1 : ∀ x ∈ w.extract (k (m + 1)) (k (m + 2) - 1), x = 1 := by
            intro x hx
            rw [List.mem_iff_getElem] at hx
            rcases hx with ⟨j, hj, rfl⟩
            have hlt : j < k (m + 2) - 1 - k (m + 1) := by simpa [length_extract] using hj
            rw [get_extract (by simpa [length_extract] using hj)]
            exact hprev1 (k (m + 1) + j) (Nat.le_add_right _ _) (by omega)
          have hceq : (w.extract (k (m + 1)) (k (m + 2) - 1)).count 1 =
              (w.extract (k (m + 1)) (k (m + 2) - 1)).length :=
            List.count_eq_length.mpr (by simpa using hall1)
          simp [hceq, length_extract]
        have hk2_eq : k (m + 2) = 2 * (m + 1) + 2 := by omega
        refine ⟨hkm, ?_, ?_⟩
        · exact hprev1 (2 * (m + 1)) (by omega) (by omega)
        · simpa [hk2_eq] using hlast0
    refine ⟨ωSequence.const ([1, 0] : List (Fin 2)), ?_,
      fun _ ↦ ⟨rfl, fun h ↦ by cases h⟩⟩
    apply ωSequence.ext
    intro n
    have hcum : (ωSequence.const ([1, 0] : List (Fin 2))).cumLen (n / 2) = 2 * (n / 2) := by
      induction (n / 2) with
      | zero => rfl
      | succ t ih => simp [cumLen_succ, ih]; omega
    have hpos : ∀ j, 0 < ((ωSequence.const ([1, 0] : List (Fin 2))) j).length := fun _ ↦ by simp
    have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
    have hflat := flatten_get_add (ωSequence.const ([1, 0] : List (Fin 2))) (n := n / 2)
      (k := n % 2) (by simpa using hmod) hpos
    have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
    rw [hcum, hdiv] at hflat
    rw [hflat]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hn : n = 2 * (n / 2) := by omega
      have hget : ((ωSequence.const ([1, 0] : List (Fin 2))) (n / 2))[n % 2]'(by simpa using hmod) =
          1 := by simp [ωSequence.const, h0]
      rw [hget, hn]
      exact (hk_eq (n / 2)).2.1.symm
    · have hn : n = 2 * (n / 2) + 1 := by omega
      have hget : ((ωSequence.const ([1, 0] : List (Fin 2))) (n / 2))[n % 2]'(by simpa using hmod) =
          0 := by simp [ωSequence.const, h1]
      rw [hget, hn]
      exact (hk_eq (n / 2)).2.2.symm
  · rintro ⟨xs, rfl, hxs⟩
    have hxs_eq : xs = ωSequence.const ([1, 0] : List (Fin 2)) := by
      apply ωSequence.ext
      intro m
      exact (hxs m).1
    subst hxs_eq
    rcases example_exists_omegaRun (ωSequence.const ([1, 0] : List (Fin 2))).flatten with ⟨r, hrun⟩
    have hpos : ∀ j, 0 < ((ωSequence.const ([1, 0] : List (Fin 2))) j).length := fun _ ↦ by simp
    have hcum : ∀ m, (ωSequence.const ([1, 0] : List (Fin 2))).cumLen m = 2 * m := by
      intro m
      induction m with
      | zero => rfl
      | succ t ih => simp [cumLen_succ, ih]; omega
    have hget_even : ∀ m, (ωSequence.const ([1, 0] : List (Fin 2))).flatten (2 * m) = 1 := by
      intro m
      have := flatten_get_add (ωSequence.const ([1, 0] : List (Fin 2))) (n := m) (k := 0)
        (by simp [ωSequence.const]) hpos
      simpa [hcum m] using this
    have hget_odd : ∀ m, (ωSequence.const ([1, 0] : List (Fin 2))).flatten (2 * m + 1) = 0 := by
      intro m
      have := flatten_get_add (ωSequence.const ([1, 0] : List (Fin 2))) (n := m) (k := 1)
        (by simp [ωSequence.const]) hpos
      simpa [hcum m] using this
    refine ⟨r, hrun, fun m ↦ 2 * m, rfl, fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab (by decide),
      ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ n =>
        change runState r (n + 1) = 1 ↔ ∃ m, n + 1 = 2 * (m + 1)
        rw [example_omegaRun_state_succ hrun n]
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hev : m + m = 2 * m := by omega
          rw [hev, hget_even m]
          simp only [↓reduceIte]
          constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨j, hj⟩; omega
        · rw [hget_odd m]
          simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, true_iff]
          exact ⟨m, by omega⟩
    · intro m
      have hfin := hrun.extract_finRunFrom (show 2 * m ≤ 2 * (m + 1) by omega)
      rcases example_finRun_char _ _ _ _ hfin with ⟨hc1, hc0, _, _⟩
      have hextr : (ωSequence.const ([1, 0] : List (Fin 2))).flatten.extract (2 * m)
          (2 * (m + 1)) = [1, 0] := by
        refine List.ext_getElem (by simp [length_extract]; omega) fun j hj₁ hj₂ ↦ ?_
        have hlt : j < 2 := by simpa using hj₂
        rw [get_extract (by simpa [length_extract] using hj₁)]
        interval_cases j
        · simpa using hget_even m
        · simpa using hget_odd m
      change parikhImage _ 0 = parikhImage _ 1
      rw [hc1, hc0, hextr]
      rfl

/-- **Example 3.1, Bullet 3** (`main.tex:380`): as a PPBA, `P_ω(𝒜) = L(𝒜)^ω`. -/
theorem examplePA_ppbaLanguage :
    examplePA.ppbaLanguage = examplePA.language^ω := by
  apply ωLanguage.mem_ext
  intro w
  rw [ParikhAutomaton.mem_ppbaLanguage_iff, ωLanguage.omegaPow_def, ωLanguage.mem_def]
  simp_rw [ParikhAutomaton.ppbaAccepts_iff]
  constructor
  · rintro ⟨r, hrun, hinf⟩
    have hinf_set : { i | 0 < i ∧ runState r i = 1 ∧ parikhImage (r.extract 0 i) 0 =
        parikhImage (r.extract 0 i) 1 }.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro a
      rcases (Filter.frequently_atTop.mp hinf) (a + 1) with ⟨i, hi, h1, h2, h3⟩
      exact ⟨i, ⟨h1, h2, h3⟩, by omega⟩
    rcases strictMono_of_infinite hinf_set with ⟨φ, hφmono, hφrange⟩
    let idx : ℕ → ℕ
      | 0 => 0
      | m + 1 => φ m
    have hidx_mono : StrictMono idx := by
      intro a b hab
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          have hmem : φ b' ∈ Set.range φ := ⟨b', rfl⟩
          rw [hφrange] at hmem
          exact hmem.1
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' => exact hφmono (by omega)
    let xs : ωSequence (List (Fin 2)) := ⟨fun m ↦ w.extract (idx m) (idx (m + 1))⟩
    have hxs_apply : ∀ m, xs m = w.extract (idx m) (idx (m + 1)) := fun _ ↦ rfl
    have hpos : ∀ m, 0 < (xs m).length := fun m ↦ by
      rw [hxs_apply, length_extract]
      have : idx m < idx (m + 1) := hidx_mono (Nat.lt_succ_self m)
      omega
    have hcum : ∀ m, xs.cumLen m = idx m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have hlt : idx m < idx (m + 1) := hidx_mono (Nat.lt_succ_self m)
        rw [cumLen_succ, ih, hxs_apply, length_extract]
        omega
    refine ⟨xs, ?_, fun m ↦ ?_⟩
    · apply ωSequence.ext
      intro n
      have hseg_lo := Nat.segment_lower_bound (cumLen_strictMono hpos) cumLen_zero n
      have hseg_hi := Nat.segment_upper_bound (cumLen_strictMono hpos) cumLen_zero n
      set k := Nat.segment xs.cumLen n
      have hlt : n - xs.cumLen k < (xs k).length := by
        simp only [cumLen_succ] at hseg_hi
        omega
      have hflat := flatten_get_add xs hlt hpos
      rw [Nat.add_sub_of_le hseg_lo] at hflat
      rw [hflat]
      have hlt' : n - xs.cumLen k < idx (k + 1) - idx k := by
        simpa [hxs_apply, length_extract] using hlt
      have hget : (xs k)[n - xs.cumLen k]'hlt = w (idx k + (n - xs.cumLen k)) := by
        simpa [hxs_apply] using get_extract (xs := w) hlt'
      rw [hget, hcum k, Nat.add_sub_of_le (hcum k ▸ hseg_lo)]
    · have hlt : idx m < idx (m + 1) := hidx_mono (Nat.lt_succ_self m)
      have hne : xs m ≠ [] := List.ne_nil_of_length_pos (hpos m)
      refine ⟨?_, hne⟩
      change xs m ∈ examplePA.language
      rw [examplePA_language]
      have hφm : φ m ∈ Set.range φ := ⟨m, rfl⟩
      rw [hφrange] at hφm
      have hlast0 : w (φ m - 1) = 0 := by
        have hst := example_omegaRun_state_succ hrun (φ m - 1)
        rw [Nat.sub_add_cancel hφm.1, hφm.2.1] at hst
        rcases fin2_eq_zero_or_one (w (φ m - 1)) with h | h
        · exact h
        · simp [h] at hst
      have hle_phi : idx m ≤ φ m - 1 := by
        have : idx m < φ m := hlt
        omega
      have hsplit : xs m = w.extract (idx m) (φ m - 1) ++ [0] := by
        have h := extract_succ_right (xs := w) (m := idx m) (n := φ m - 1) hle_phi
        simpa [hxs_apply, idx, Nat.sub_add_cancel hφm.1, hlast0] using h
      refine ⟨⟨w.extract (idx m) (φ m - 1), hsplit⟩, ?_⟩
      have hfin0 := hrun.extract_finRunFrom (Nat.zero_le (idx m))
      have hfin1 := hrun.extract_finRunFrom (Nat.zero_le (idx (m + 1)))
      have hfinseg := hrun.extract_finRunFrom (le_of_lt hlt)
      rcases example_finRun_char _ _ _ _ hfin0 with ⟨hc01, hc00, _, _⟩
      rcases example_finRun_char _ _ _ _ hfin1 with ⟨hc11, hc10, _, _⟩
      rcases example_finRun_char _ _ _ _ hfinseg with ⟨hcs1, hcs0, _, _⟩
      have hbal0 : parikhImage (r.extract 0 (idx m)) 0 = parikhImage (r.extract 0 (idx m)) 1 := by
        cases m with
        | zero => simp [idx, extract_eq_nil]
        | succ m' =>
          have hmem' : φ m' ∈ Set.range φ := ⟨m', rfl⟩
          rw [hφrange] at hmem'
          exact hmem'.2.2
      have hbal1 : parikhImage (r.extract 0 (idx (m + 1))) 0 =
          parikhImage (r.extract 0 (idx (m + 1))) 1 := hφm.2.2
      have hadd := parikhImage_extract_split r (Nat.zero_le (idx m)) (le_of_lt hlt)
      have hadd0 := congrFun hadd 0
      have hadd1 := congrFun hadd 1
      simp only [Pi.add_apply] at hadd0 hadd1
      have : parikhImage (r.extract (idx m) (idx (m + 1))) 0 =
          parikhImage (r.extract (idx m) (idx (m + 1))) 1 := by omega
      exact hcs1.symm.trans (this.trans hcs0)
  · rintro ⟨xs, rfl, hxs⟩
    rcases example_exists_omegaRun xs.flatten with ⟨r, hrun⟩
    have hpos : ∀ m, 0 < (xs m).length := fun m ↦ List.length_pos_iff.mpr (hxs m).2
    refine ⟨r, hrun, ?_⟩
    rw [Filter.frequently_atTop]
    intro N
    have hmono := cumLen_strictMono hpos
    have hge : N + 1 ≤ xs.cumLen (N + 1) := hmono.id_le (N + 1)
    refine ⟨xs.cumLen (N + 1), by omega, by omega, ?_, ?_⟩
    · have hm := (examplePA_language (xs N)).mp (hxs N).1
      rcases hm.1 with ⟨u, hu⟩
      have hlenN : (xs N).length = u.length + 1 := by simp [hu]
      have hlast : xs.flatten (xs.cumLen (N + 1) - 1) = 0 := by
        have hlt : u.length < (xs N).length := by omega
        have hflat := flatten_get_add xs hlt hpos
        have hidx : xs.cumLen N + u.length = xs.cumLen (N + 1) - 1 := by
          simp [cumLen_succ, hlenN]
        rw [hidx] at hflat
        rw [hflat]
        simp [hu]
      have hst := example_omegaRun_state_succ hrun (xs.cumLen (N + 1) - 1)
      rw [Nat.sub_add_cancel (by omega), hlast] at hst
      exact hst
    · have hfin := hrun.extract_finRunFrom (Nat.zero_le (xs.cumLen (N + 1)))
      rcases example_finRun_char _ _ _ _ hfin with ⟨hc1, hc0, _, _⟩
      change parikhImage _ 0 = parikhImage _ 1
      rw [hc1, hc0]
      have htake : xs.flatten.extract 0 (xs.cumLen (N + 1)) = (xs.take (N + 1)).flatten := by
        rw [extract_eq_take, flatten_take hpos]
      rw [htake]
      clear hc1 hc0 hfin htake hge
      induction (N + 1) with
      | zero => simp
      | succ k ih =>
        rw [take_succ', List.flatten_append, List.flatten_singleton,
          List.count_append, List.count_append, ih, ((examplePA_language (xs k)).mp (hxs k).1).2]

/-- **Example 3.1, Bullet 4** (`main.tex:381`): as an LPBA,
`L_ω(𝒜) = { α ∈ {0, 1}^ω | |α|₁ < ∞ }`, which equals `Cslib.ωLanguage.Example.eventuallyZero`. -/
theorem exampleLPBA_lpbaLanguage :
    exampleLPBA.lpbaLanguage = Cslib.ωLanguage.Example.eventuallyZero := by
  apply ωLanguage.mem_ext
  intro w
  rw [LimitParikhAutomaton.mem_lpbaLanguage_iff]
  simp_rw [LimitParikhAutomaton.lpbaAccepts_iff]
  change (∃ r, OmegaRun exampleTransitions 0 w r ∧
      (∃ᶠ i in atTop, runState r i ∈ ({1} : Set (Fin 2))) ∧
      limitParikhImage r ∈ exampleLimitTarget) ↔
    ∀ᶠ k in atTop, w k = 0
  constructor
  · rintro ⟨r, hrun, _, hlim⟩
    have hfin1 : limitParikhImage r 0 ≠ ⊤ := by
      rcases hlim with ⟨z, hz⟩ | ⟨z, hz⟩
      · rw [hz]; exact ENat.natCast_ne_top z
      · rw [hz]; exact ENat.natCast_ne_top z
    rw [limitParikhImage_ne_top_iff] at hfin1
    refine hfin1.mono fun n hn ↦ ?_
    have hvec := example_omegaRun_vec hrun n
    rw [hvec] at hn
    rcases fin2_eq_zero_or_one (w n) with h | h
    · exact h
    · simp [h] at hn
  · intro hev
    rcases example_exists_omegaRun w with ⟨r, hrun⟩
    refine ⟨r, hrun, ?_, ?_⟩
    · rw [Filter.frequently_atTop]
      rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
      intro M
      refine ⟨max N M + 1, by omega, ?_⟩
      rw [example_omegaRun_state_succ hrun (max N M), hN (max N M) (le_max_left N M)]
      rfl
    · rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
      right
      refine ⟨parikhImage (r.extract 0 N) 0, ?_⟩
      ext j
      fin_cases j
      · change limitParikhImage r 0 = (parikhImage (r.extract 0 N) 0 : ℕ∞)
        apply limitParikhImage_eq_natCast_of_forall_zero r 0 N
        intro n hn
        rw [example_omegaRun_vec hrun n, hN n hn]
        rfl
      · change limitParikhImage r 1 = ⊤
        rw [limitParikhImage_eq_top_iff, Filter.frequently_atTop]
        intro M
        refine ⟨max N M, le_max_right N M, ?_⟩
        rw [example_omegaRun_vec hrun (max N M), hN (max N M) (le_max_left N M)]
        decide

/-- **Example 3.1, Bullet 5** (`main.tex:382`): as an RPA, `w ∈ R_ω(𝒜)` iff `w` has a prefix
in `L(𝒜)`. -/
theorem examplePA_rpaLanguage (w : ωSequence (Fin 2)) :
    w ∈ examplePA.rpaLanguage ↔ ∃ i, w.take i ∈ examplePA.language := by
  rw [ParikhAutomaton.mem_rpaLanguage_iff]
  simp_rw [ParikhAutomaton.rpaAccepts_iff]
  constructor
  · rintro ⟨r, hrun, i, _, hiacc, hisum⟩
    refine ⟨i, ?_⟩
    rw [← extract_eq_take, ParikhAutomaton.mem_language_iff]
    have hfin := hrun.extract_finRunFrom (Nat.zero_le i)
    rw [hrun.runState_zero] at hfin
    exact ⟨runState r i, r.extract 0 i, hfin, hiacc, hisum⟩
  · rintro ⟨i, hi⟩
    rcases example_exists_omegaRun w with ⟨r, hrun⟩
    rw [examplePA_language] at hi
    rcases hi with ⟨⟨u, hu⟩, hcnt⟩
    have hipos : 0 < i := by
      have : (w.take i).length = i := length_take i w
      rw [hu] at this
      simp at this
      omega
    have hfin := hrun.extract_finRunFrom (Nat.zero_le i)
    rcases example_finRun_char _ _ _ _ hfin with ⟨hc1, hc0, _, hlast⟩
    rw [extract_eq_take] at hc1 hc0 hlast
    have hq1 : runState r i = 1 := by simpa using hlast u 0 hu
    exact ⟨r, hrun, i, hipos, hq1, hc1.trans (hcnt.trans hc0.symm)⟩

/-- **Example 3.1, Bullet 6** (`main.tex:383`): as an RPBA, `w ∈ B_ω(𝒜)` iff `w` has a prefix
in `L(𝒜)` and infinitely many `0`s (`b`s). -/
theorem examplePA_rpbaLanguage (w : ωSequence (Fin 2)) :
    w ∈ examplePA.rpbaLanguage ↔
      (∃ i, w.take i ∈ examplePA.language) ∧ (∃ᶠ j in atTop, w j = 0) := by
  rw [ParikhAutomaton.mem_rpbaLanguage_iff]
  simp_rw [ParikhAutomaton.rpbaAccepts_iff]
  constructor
  · rintro ⟨r, hrun, ⟨i, hi, hiacc, hisum⟩, hinf⟩
    have hrpa : w ∈ examplePA.rpaLanguage := by
      rw [ParikhAutomaton.mem_rpaLanguage_iff]
      exact ⟨r, hrun, (ParikhAutomaton.rpaAccepts_iff examplePA r).mpr ⟨i, hi, hiacc, hisum⟩⟩
    refine ⟨(examplePA_rpaLanguage w).mp hrpa, ?_⟩
    rw [Filter.frequently_atTop] at hinf ⊢
    intro N
    rcases hinf (N + 1) with ⟨j, hj, hjacc⟩
    cases j with
    | zero => omega
    | succ m =>
      refine ⟨m, by omega, ?_⟩
      have hst := example_omegaRun_state_succ hrun m
      rw [hjacc] at hst
      rcases fin2_eq_zero_or_one (w m) with h | h
      · exact h
      · simp [h] at hst
  · rintro ⟨hpfx, hinf⟩
    have hrpa := (examplePA_rpaLanguage w).mpr hpfx
    rw [ParikhAutomaton.mem_rpaLanguage_iff] at hrpa
    rcases hrpa with ⟨r, hrun, hrpa_acc⟩
    rw [ParikhAutomaton.rpaAccepts_iff] at hrpa_acc
    refine ⟨r, hrun, hrpa_acc, ?_⟩
    rw [Filter.frequently_atTop] at hinf ⊢
    intro N
    rcases hinf N with ⟨m, hm, hm0⟩
    refine ⟨m + 1, by omega, ?_⟩
    rw [example_omegaRun_state_succ hrun m, hm0]
    rfl

/-- **Remark 3.2** (`main.tex:387-389`): `exampleLPBA` is deterministic. -/
theorem exampleLPBA_isDeterministic : exampleLPBA.IsDeterministic := by
  rw [LimitParikhAutomaton.isDeterministic_iff]
  intro p a v₁ q₁ v₂ q₂ h₁ h₂
  rcases example_step_unique h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases example_step_unique h₂ with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨rfl, rfl⟩

/-- **Remark 3.2** (`main.tex:387-389`): `exampleLPBA.lpbaLanguage` is deterministic
LPBA-recognizable, yet not recognized by any deterministic Büchi automaton (`DA.Buchi`). -/
theorem remark_det_lpba_not_dba :
    IsDetLLPBA exampleLPBA.lpbaLanguage ∧
      ¬ ∃ (State : Type) (da : DA.Buchi State (Fin 2)),
        ωAcceptor.language da = exampleLPBA.lpbaLanguage := by
  refine ⟨(isDetLLPBA_iff _).mpr
    ⟨Fin 2, inferInstance, 2, exampleLPBA, exampleLPBA_isDeterministic, rfl⟩, ?_⟩
  rintro ⟨State, ⟨da, acc⟩, hlang⟩
  rw [exampleLPBA_lpbaLanguage, DA.buchi_eq_finAcc_omegaLim] at hlang
  exact Cslib.ωLanguage.Example.eventuallyZero_not_omegaLim ⟨_, hlang⟩

end Papers.arxiv_2302_04087
