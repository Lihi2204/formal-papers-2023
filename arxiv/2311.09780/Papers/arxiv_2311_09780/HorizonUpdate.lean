module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Chandler, Bernd Porr, Alice
   Miller, Giulia Lafratta, "Model Checking for Closed-Loop Robot Reactive Planning",
   arXiv:2311.09780, https://arxiv.org/abs/2311.09780, DOI: https://doi.org/10.4204/EPTCS.395.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09780.PointCloud

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Horizon Safety Assignment and Non-Vacuity Witnesses

Formalization of the point-cloud model update procedure assigning safe horizon states
(`safeHorizonStates`), reflection equivariance under `reflectXAxis`, exact characterization of
blocked scenarios, and concrete cul-de-sac non-vacuity witnesses from Chandler, Porr, Miller, and
Lafratta (`arXiv:2311.09780`).

## Main declarations

* `safeHorizonStates`: model-update mapping sending `(p, D, O)` to safe states in
  `horizonStates` across one-step (`{3, 4}`, `{3}`, `{4}`), two-step boxed-in (`{14}`), and
  three-step (`⊆ {7, 11, 8, 12}`) regimes.
* `mem_safeHorizonStates_iff`, `safeHorizonStates_subset_horizon`,
  `safeHorizonStates_eq_empty_iff`: exact regime characterizations and subset containment.
* `three_mem_safeHorizonStates_reflectXAxis_iff`,
  `four_mem_safeHorizonStates_reflectXAxis_iff`,
  `fourteen_mem_safeHorizonStates_reflectXAxis_iff`,
  `seven_mem_safeHorizonStates_reflectXAxis_iff`,
  `eleven_mem_safeHorizonStates_reflectXAxis_iff`,
  `eight_mem_safeHorizonStates_reflectXAxis_iff`,
  `twelve_mem_safeHorizonStates_reflectXAxis_iff`: axis-reflection symmetries of safe horizon
  states.
* `safeHorizonStates_empty_cloud`, `safeHorizonStates_boxedIn_witness`,
  `safeHorizonStates_threeStep_witness`, `safeHorizonStates_left_empty_witness`,
  `safeHorizonStates_right_empty_witness`, `safeHorizonStates_blocked_threeStep_empty_witness`:
  joint non-vacuity witnesses exercising every regime of `safeHorizonStates`.

## Source correspondence

`main.tex` (`\label{sect:update}`, lines 312–342;
`\label{fig:sets}`, lines 383–385):
* One-step, two-step (`{14}`), and three-step (`{7, 8, 11, 12}`) safe-state assignment:
  `safeHorizonStates`, `mem_safeHorizonStates_iff`.
* Cul-de-sac regimes: `safeHorizonStates_threeStep_witness`,
  `safeHorizonStates_boxedIn_witness`, `safeHorizonStates_blocked_threeStep_empty_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09780

/-! ## Horizon Safety Assignment -/

/-- Horizon states in `Fin 15` (indexing `s₀, ..., s₁₄`) determined safe by the point-cloud
model update procedure: `{3, 4}`, `{3}`, or `{4}` in the one-step regime; `{14}` in the
two-step boxed-in regime; and the corresponding subset of `{7, 11, 8, 12}` in the three-step
regime. -/
noncomputable def safeHorizonStates (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (Fin 15) := by
  classical
  exact if ho1 : (leftLateralSet p D O).Nonempty then
    if ho2 : (rightLateralSet p D O).Nonempty then
      let dp := |nearestPosLateralY p D O ho1|
      let dm := |nearestNegLateralY p D O ho2|
      if dp ≤ p.dMin ∧ dm ≤ p.dMin then {14}
      else
        (if p.dMin < dp ∧ posFrontSet p D O = ∅ then {7} else ∅) ∪
        (if p.dMin < dp ∧ posBackSet p D O = ∅ then {11} else ∅) ∪
        (if p.dMin < dm ∧ negFrontSet p D O = ∅ then {8} else ∅) ∪
        (if p.dMin < dm ∧ negBackSet p D O = ∅ then {12} else ∅)
    else {4}
  else
    if (rightLateralSet p D O).Nonempty then {3} else {3, 4}

/-- Definitional unfolding of `safeHorizonStates`. -/
lemma safeHorizonStates_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    safeHorizonStates p D O = by
      classical
      exact if ho1 : (leftLateralSet p D O).Nonempty then
        if ho2 : (rightLateralSet p D O).Nonempty then
          let dp := |nearestPosLateralY p D O ho1|
          let dm := |nearestNegLateralY p D O ho2|
          if dp ≤ p.dMin ∧ dm ≤ p.dMin then {14}
          else
            (if p.dMin < dp ∧ posFrontSet p D O = ∅ then {7} else ∅) ∪
            (if p.dMin < dp ∧ posBackSet p D O = ∅ then {11} else ∅) ∪
            (if p.dMin < dm ∧ negFrontSet p D O = ∅ then {8} else ∅) ∪
            (if p.dMin < dm ∧ negBackSet p D O = ∅ then {12} else ∅)
        else {4}
      else
        if (rightLateralSet p D O).Nonempty then {3} else {3, 4} := rfl

/-- When both lateral corridors `o₁` and `o₂` are empty, both one-step horizon states `{3, 4}`
are safe. -/
theorem safeHorizonStates_eq_pair_of_empty {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (h1 : leftLateralSet p D O = ∅)
    (h2 : rightLateralSet p D O = ∅) : safeHorizonStates p D O = {3, 4} := by
  rw [safeHorizonStates_def]; simp [h1, h2]

/-- When `o₁ = ∅` and `o₂ ≠ ∅`, only the one-step left horizon state `{3}` is safe. -/
theorem safeHorizonStates_eq_three_of_left_empty {p : PlannerParams}
    {D : EuclideanSpace ℝ (Fin 2)} {O : Finset (EuclideanSpace ℝ (Fin 2))}
    (h1 : leftLateralSet p D O = ∅) (h2 : (rightLateralSet p D O).Nonempty) :
    safeHorizonStates p D O = {3} := by
  rw [safeHorizonStates_def]; simp [h1, h2]

/-- When `o₁ ≠ ∅` and `o₂ = ∅`, only the one-step right horizon state `{4}` is safe. -/
theorem safeHorizonStates_eq_four_of_right_empty {p : PlannerParams}
    {D : EuclideanSpace ℝ (Fin 2)} {O : Finset (EuclideanSpace ℝ (Fin 2))}
    (h1 : (leftLateralSet p D O).Nonempty) (h2 : rightLateralSet p D O = ∅) :
    safeHorizonStates p D O = {4} := by
  rw [safeHorizonStates_def]; simp [h1, h2]

/-- In the boxed-in regime (`|D⁺_y| ≤ dMin` and `|D⁻_y| ≤ dMin` with both corridors nonempty),
only the two-step turnaround state `{14}` is safe. -/
theorem safeHorizonStates_eq_fourteen_of_boxedIn {p : PlannerParams}
    {D : EuclideanSpace ℝ (Fin 2)} {O : Finset (EuclideanSpace ℝ (Fin 2))}
    (ho1 : (leftLateralSet p D O).Nonempty) (ho2 : (rightLateralSet p D O).Nonempty)
    (hdp : |nearestPosLateralY p D O ho1| ≤ p.dMin)
    (hdm : |nearestNegLateralY p D O ho2| ≤ p.dMin) :
    safeHorizonStates p D O = {14} := by
  rw [safeHorizonStates_def]; simp [ho1, ho2, hdp, hdm]

/-- In the three-step regime (both corridors nonempty and at least one side exceeding `dMin`),
`safeHorizonStates` collects `{7, 11, 8, 12}` according to empty three-step bands on open sides. -/
theorem safeHorizonStates_eq_threeStep {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (ho1 : (leftLateralSet p D O).Nonempty)
    (ho2 : (rightLateralSet p D O).Nonempty)
    (hopen : p.dMin < |nearestPosLateralY p D O ho1| ∨
      p.dMin < |nearestNegLateralY p D O ho2|) :
    safeHorizonStates p D O =
      (if p.dMin < |nearestPosLateralY p D O ho1| ∧ posFrontSet p D O = ∅ then {7} else ∅) ∪
      (if p.dMin < |nearestPosLateralY p D O ho1| ∧ posBackSet p D O = ∅ then {11} else ∅) ∪
      (if p.dMin < |nearestNegLateralY p D O ho2| ∧ negFrontSet p D O = ∅ then {8} else ∅) ∪
      (if p.dMin < |nearestNegLateralY p D O ho2| ∧ negBackSet p D O = ∅ then {12} else ∅) := by
  have hnot : ¬ (|nearestPosLateralY p D O ho1| ≤ p.dMin ∧
      |nearestNegLateralY p D O ho2| ≤ p.dMin) := fun hc => by
    rcases hopen with h | h <;> linarith [hc.1, hc.2]
  rw [safeHorizonStates_def]; simp [ho1, ho2, hnot]

/-- Membership characterization for `safeHorizonStates p D O` in the three-step regime. -/
theorem mem_safeHorizonStates_iff_threeStep {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (ho1 : (leftLateralSet p D O).Nonempty)
    (ho2 : (rightLateralSet p D O).Nonempty)
    (hopen : p.dMin < |nearestPosLateralY p D O ho1| ∨
      p.dMin < |nearestNegLateralY p D O ho2|) (s : Fin 15) :
    s ∈ safeHorizonStates p D O ↔
      (s = 7 ∧ p.dMin < |nearestPosLateralY p D O ho1| ∧ posFrontSet p D O = ∅) ∨
      (s = 11 ∧ p.dMin < |nearestPosLateralY p D O ho1| ∧ posBackSet p D O = ∅) ∨
      (s = 8 ∧ p.dMin < |nearestNegLateralY p D O ho2| ∧ negFrontSet p D O = ∅) ∨
      (s = 12 ∧ p.dMin < |nearestNegLateralY p D O ho2| ∧ negBackSet p D O = ∅) := by
  rw [safeHorizonStates_eq_threeStep ho1 ho2 hopen]
  simp only [Finset.mem_union]
  constructor
  · rintro (((h | h) | h) | h) <;> split_ifs at h with c
    · exact Or.inl ⟨Finset.mem_singleton.mp h, c⟩
    · simp at h
    · exact Or.inr (Or.inl ⟨Finset.mem_singleton.mp h, c⟩)
    · simp at h
    · exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_singleton.mp h, c⟩))
    · simp at h
    · exact Or.inr (Or.inr (Or.inr ⟨Finset.mem_singleton.mp h, c⟩))
    · simp at h
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp [h]

/-- Complete membership characterization across all regimes of `safeHorizonStates p D O`. -/
theorem mem_safeHorizonStates_iff (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (s : Fin 15) :
    s ∈ safeHorizonStates p D O ↔
      (s = 3 ∧ leftLateralSet p D O = ∅) ∨
      (s = 4 ∧ rightLateralSet p D O = ∅) ∨
      ∃ (ho1 : (leftLateralSet p D O).Nonempty) (ho2 : (rightLateralSet p D O).Nonempty),
        (s = 14 ∧ |nearestPosLateralY p D O ho1| ≤ p.dMin ∧
          |nearestNegLateralY p D O ho2| ≤ p.dMin) ∨
        (s = 7 ∧ p.dMin < |nearestPosLateralY p D O ho1| ∧ posFrontSet p D O = ∅) ∨
        (s = 11 ∧ p.dMin < |nearestPosLateralY p D O ho1| ∧ posBackSet p D O = ∅) ∨
        (s = 8 ∧ p.dMin < |nearestNegLateralY p D O ho2| ∧ negFrontSet p D O = ∅) ∨
        (s = 12 ∧ p.dMin < |nearestNegLateralY p D O ho2| ∧ negBackSet p D O = ∅) := by
  by_cases ho1 : (leftLateralSet p D O).Nonempty
  · by_cases ho2 : (rightLateralSet p D O).Nonempty
    · by_cases hbox : |nearestPosLateralY p D O ho1| ≤ p.dMin ∧
          |nearestNegLateralY p D O ho2| ≤ p.dMin
      · rw [safeHorizonStates_eq_fourteen_of_boxedIn ho1 ho2 hbox.1 hbox.2, Finset.mem_singleton]
        refine ⟨fun h => Or.inr (Or.inr ⟨ho1, ho2, Or.inl ⟨h, hbox⟩⟩), ?_⟩
        rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ |
            ⟨_, hm, _⟩ | ⟨_, hm, _⟩⟩)
        · exact absurd h ho1.ne_empty
        · exact absurd h ho2.ne_empty
        · rfl
        all_goals linarith [hbox.1, hbox.2]
      · have hopen : p.dMin < |nearestPosLateralY p D O ho1| ∨
            p.dMin < |nearestNegLateralY p D O ho2| := by
          by_contra hc; push Not at hc; exact hbox hc
        rw [mem_safeHorizonStates_iff_threeStep ho1 ho2 hopen]
        refine ⟨fun h => Or.inr (Or.inr ⟨ho1, ho2, Or.inr h⟩), ?_⟩
        rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, ⟨_, h1, h2⟩ | h⟩)
        · exact absurd h ho1.ne_empty
        · exact absurd h ho2.ne_empty
        · exact absurd ⟨h1, h2⟩ hbox
        · exact h
    · have he2 := Finset.not_nonempty_iff_eq_empty.mp ho2
      rw [safeHorizonStates_eq_four_of_right_empty ho1 he2, Finset.mem_singleton]
      refine ⟨fun h => Or.inr (Or.inl ⟨h, he2⟩), ?_⟩
      rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h, _⟩)
      · exact absurd h ho1.ne_empty
      · exact h
      · exact absurd h ho2
  · have he1 := Finset.not_nonempty_iff_eq_empty.mp ho1
    by_cases ho2 : (rightLateralSet p D O).Nonempty
    · rw [safeHorizonStates_eq_three_of_left_empty he1 ho2, Finset.mem_singleton]
      refine ⟨fun h => Or.inl ⟨h, he1⟩, ?_⟩
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd h ho2.ne_empty
      · exact absurd h ho1
    · have he2 := Finset.not_nonempty_iff_eq_empty.mp ho2
      rw [safeHorizonStates_eq_pair_of_empty he1 he2, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => h.elim (fun h => Or.inl ⟨h, he1⟩) (fun h => Or.inr (Or.inl ⟨h, he2⟩)), ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h ho1

/-- Every safe horizon state belongs to `horizonStates`. -/
theorem safeHorizonStates_subset_horizon (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    safeHorizonStates p D O ⊆ horizonStates := by
  intro s hs
  rw [mem_safeHorizonStates_iff] at hs
  rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp

/-- State `s3` is safe iff `leftLateralSet p D O = ∅`. -/
theorem mem_safeHorizonStates_iff_three (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (3 : Fin 15) ∈ safeHorizonStates p D O ↔ leftLateralSet p D O = ∅ := by
  rw [mem_safeHorizonStates_iff]
  refine ⟨?_, fun h => Or.inl ⟨rfl, h⟩⟩
  rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩)
  · exact h
  all_goals exact absurd h (by decide)

/-- State `s4` is safe iff `rightLateralSet p D O = ∅`. -/
theorem mem_safeHorizonStates_iff_four (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (4 : Fin 15) ∈ safeHorizonStates p D O ↔ rightLateralSet p D O = ∅ := by
  rw [mem_safeHorizonStates_iff]
  refine ⟨?_, fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩)
  · exact absurd h (by decide)
  · exact h
  all_goals exact absurd h (by decide)

/-- Turnaround state `s14` is safe iff both lateral corridors are nonempty with clearances
`≤ dMin`. -/
theorem mem_safeHorizonStates_iff_fourteen (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (14 : Fin 15) ∈ safeHorizonStates p D O ↔
      ∃ (ho1 : (leftLateralSet p D O).Nonempty) (ho2 : (rightLateralSet p D O).Nonempty),
        |nearestPosLateralY p D O ho1| ≤ p.dMin ∧ |nearestNegLateralY p D O ho2| ≤ p.dMin := by
  rw [mem_safeHorizonStates_iff]
  refine ⟨?_, fun ⟨ho1, ho2, h1, h2⟩ => Or.inr (Or.inr ⟨ho1, ho2, Or.inl ⟨rfl, h1, h2⟩⟩)⟩
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨ho1, ho2, ⟨_, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨ho1, ho2, h1, h2⟩
  all_goals exact absurd h (by decide)

/-- State `s7` is safe iff both corridors are nonempty, `|D⁺_y| > dMin`, and `o₃ = ∅`. -/
theorem mem_safeHorizonStates_iff_seven (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (7 : Fin 15) ∈ safeHorizonStates p D O ↔
      ∃ (ho1 : (leftLateralSet p D O).Nonempty) (_ho2 : (rightLateralSet p D O).Nonempty),
        p.dMin < |nearestPosLateralY p D O ho1| ∧ posFrontSet p D O = ∅ := by
  rw [mem_safeHorizonStates_iff]
  refine ⟨?_, fun ⟨ho1, ho2, hp, h3⟩ => Or.inr (Or.inr ⟨ho1, ho2, Or.inr (Or.inl ⟨rfl, hp, h3⟩)⟩)⟩
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨ho1, ho2, ⟨h, _⟩ | ⟨_, hp, h3⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨ho1, ho2, hp, h3⟩
  all_goals exact absurd h (by decide)

/-- State `s11` is safe iff both corridors are nonempty, `|D⁺_y| > dMin`, and `o₅ = ∅`. -/
theorem mem_safeHorizonStates_iff_eleven (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (11 : Fin 15) ∈ safeHorizonStates p D O ↔
      ∃ (ho1 : (leftLateralSet p D O).Nonempty) (_ho2 : (rightLateralSet p D O).Nonempty),
        p.dMin < |nearestPosLateralY p D O ho1| ∧ posBackSet p D O = ∅ := by
  rw [mem_safeHorizonStates_iff]
  refine ⟨?_, fun ⟨ho1, ho2, hp, h5⟩ =>
    Or.inr (Or.inr ⟨ho1, ho2, Or.inr (Or.inr (Or.inl ⟨rfl, hp, h5⟩))⟩)⟩
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨ho1, ho2, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hp, h5⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨ho1, ho2, hp, h5⟩
  all_goals exact absurd h (by decide)

/-- State `s8` is safe iff both corridors are nonempty, `|D⁻_y| > dMin`, and `o₄ = ∅`. -/
theorem mem_safeHorizonStates_iff_eight (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (8 : Fin 15) ∈ safeHorizonStates p D O ↔
      ∃ (_ho1 : (leftLateralSet p D O).Nonempty) (ho2 : (rightLateralSet p D O).Nonempty),
        p.dMin < |nearestNegLateralY p D O ho2| ∧ negFrontSet p D O = ∅ := by
  rw [mem_safeHorizonStates_iff]
  refine ⟨?_, fun ⟨ho1, ho2, hm, h4⟩ =>
    Or.inr (Or.inr ⟨ho1, ho2, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hm, h4⟩)))⟩)⟩
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨ho1, ho2, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hm, h4⟩ | ⟨h, _⟩⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨ho1, ho2, hm, h4⟩
  · exact absurd h (by decide)

/-- State `s12` is safe iff both corridors are nonempty, `|D⁻_y| > dMin`, and `o₆ = ∅`. -/
theorem mem_safeHorizonStates_iff_twelve (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (12 : Fin 15) ∈ safeHorizonStates p D O ↔
      ∃ (_ho1 : (leftLateralSet p D O).Nonempty) (ho2 : (rightLateralSet p D O).Nonempty),
        p.dMin < |nearestNegLateralY p D O ho2| ∧ negBackSet p D O = ∅ := by
  rw [mem_safeHorizonStates_iff]
  refine ⟨?_, fun ⟨ho1, ho2, hm, h6⟩ =>
    Or.inr (Or.inr ⟨ho1, ho2, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hm, h6⟩)))⟩)⟩
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨ho1, ho2, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hm, h6⟩⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨ho1, ho2, hm, h6⟩

/-- Reflecting the point cloud across the `x`-axis maps safety of `s3` to safety of `s4`. -/
theorem three_mem_safeHorizonStates_reflectXAxis_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (3 : Fin 15) ∈ safeHorizonStates p D (O.image reflectXAxis) ↔
      (4 : Fin 15) ∈ safeHorizonStates p D O := by
  rw [mem_safeHorizonStates_iff_three, mem_safeHorizonStates_iff_four, leftLateralSet_reflectXAxis,
    Finset.image_eq_empty]

/-- Reflecting the point cloud across the `x`-axis maps safety of `s4` to safety of `s3`. -/
theorem four_mem_safeHorizonStates_reflectXAxis_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (4 : Fin 15) ∈ safeHorizonStates p D (O.image reflectXAxis) ↔
      (3 : Fin 15) ∈ safeHorizonStates p D O := by
  rw [mem_safeHorizonStates_iff_four, mem_safeHorizonStates_iff_three,
    rightLateralSet_reflectXAxis, Finset.image_eq_empty]

/-- Reflecting the point cloud across the `x`-axis preserves safety of the turnaround state
`s14`. -/
theorem fourteen_mem_safeHorizonStates_reflectXAxis_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (14 : Fin 15) ∈ safeHorizonStates p D (O.image reflectXAxis) ↔
      (14 : Fin 15) ∈ safeHorizonStates p D O := by
  simp only [mem_safeHorizonStates_iff_fourteen]
  constructor
  · rintro ⟨ho1', ho2', h1, h2⟩
    have ho2 := (leftLateralSet_nonempty_reflectXAxis_iff p D O).mp ho1'
    have ho1 := (rightLateralSet_nonempty_reflectXAxis_iff p D O).mp ho2'
    rw [nearestPosLateralY_reflectXAxis p D O ho2, abs_neg] at h1
    rw [nearestNegLateralY_reflectXAxis p D O ho1, abs_neg] at h2
    exact ⟨ho1, ho2, h2, h1⟩
  · rintro ⟨ho1, ho2, h1, h2⟩
    refine ⟨(leftLateralSet_nonempty_reflectXAxis_iff p D O).mpr ho2,
      (rightLateralSet_nonempty_reflectXAxis_iff p D O).mpr ho1, ?_, ?_⟩
    · rw [nearestPosLateralY_reflectXAxis p D O ho2, abs_neg]; exact h2
    · rw [nearestNegLateralY_reflectXAxis p D O ho1, abs_neg]; exact h1

/-- Reflecting the point cloud across the `x`-axis maps safety of `s7` to safety of `s8`. -/
theorem seven_mem_safeHorizonStates_reflectXAxis_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (7 : Fin 15) ∈ safeHorizonStates p D (O.image reflectXAxis) ↔
      (8 : Fin 15) ∈ safeHorizonStates p D O := by
  simp only [mem_safeHorizonStates_iff_seven, mem_safeHorizonStates_iff_eight,
    posFrontSet_reflectXAxis, Finset.image_eq_empty]
  refine ⟨fun ⟨ho1', ho2', hp, h3⟩ => ?_, fun ⟨ho1, ho2, hm, h4⟩ => ?_⟩
  · have ho2 := (leftLateralSet_nonempty_reflectXAxis_iff p D O).mp ho1'
    refine ⟨(rightLateralSet_nonempty_reflectXAxis_iff p D O).mp ho2', ho2, ?_, h3⟩
    rw [nearestPosLateralY_reflectXAxis p D O ho2, abs_neg] at hp
    exact hp
  · refine ⟨(leftLateralSet_nonempty_reflectXAxis_iff p D O).mpr ho2,
      (rightLateralSet_nonempty_reflectXAxis_iff p D O).mpr ho1, ?_, h4⟩
    rw [nearestPosLateralY_reflectXAxis p D O ho2, abs_neg]
    exact hm

/-- Reflecting the point cloud across the `x`-axis maps safety of `s11` to safety of `s12`. -/
theorem eleven_mem_safeHorizonStates_reflectXAxis_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (11 : Fin 15) ∈ safeHorizonStates p D (O.image reflectXAxis) ↔
      (12 : Fin 15) ∈ safeHorizonStates p D O := by
  simp only [mem_safeHorizonStates_iff_eleven, mem_safeHorizonStates_iff_twelve,
    posBackSet_reflectXAxis, Finset.image_eq_empty]
  refine ⟨fun ⟨ho1', ho2', hp, h5⟩ => ?_, fun ⟨ho1, ho2, hm, h6⟩ => ?_⟩
  · have ho2 := (leftLateralSet_nonempty_reflectXAxis_iff p D O).mp ho1'
    refine ⟨(rightLateralSet_nonempty_reflectXAxis_iff p D O).mp ho2', ho2, ?_, h5⟩
    rw [nearestPosLateralY_reflectXAxis p D O ho2, abs_neg] at hp
    exact hp
  · refine ⟨(leftLateralSet_nonempty_reflectXAxis_iff p D O).mpr ho2,
      (rightLateralSet_nonempty_reflectXAxis_iff p D O).mpr ho1, ?_, h6⟩
    rw [nearestPosLateralY_reflectXAxis p D O ho2, abs_neg]
    exact hm

/-- Reflecting the point cloud across the `x`-axis maps safety of `s8` to safety of `s7`. -/
theorem eight_mem_safeHorizonStates_reflectXAxis_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (8 : Fin 15) ∈ safeHorizonStates p D (O.image reflectXAxis) ↔
      (7 : Fin 15) ∈ safeHorizonStates p D O := by
  have himg : (O.image reflectXAxis).image reflectXAxis = O := by
    ext o; simp [reflectXAxis_reflectXAxis]
  simpa [himg] using (seven_mem_safeHorizonStates_reflectXAxis_iff p D (O.image reflectXAxis)).symm

/-- Reflecting the point cloud across the `x`-axis maps safety of `s12` to safety of `s11`. -/
theorem twelve_mem_safeHorizonStates_reflectXAxis_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (12 : Fin 15) ∈ safeHorizonStates p D (O.image reflectXAxis) ↔
      (11 : Fin 15) ∈ safeHorizonStates p D O := by
  have himg : (O.image reflectXAxis).image reflectXAxis = O := by
    ext o; simp [reflectXAxis_reflectXAxis]
  simpa [himg] using
    (eleven_mem_safeHorizonStates_reflectXAxis_iff p D (O.image reflectXAxis)).symm

/-! ### Non-Vacuity Witnesses on Benchmark Cul-de-Sac Parameters -/

/-- Empty-cloud one-step witness yielding `{3, 4}`. -/
theorem safeHorizonStates_empty_cloud :
    safeHorizonStates PlannerParams.defaultCulDeSac !₂[0.5, 0] ∅ = {3, 4} := by
  apply safeHorizonStates_eq_pair_of_empty <;>
    simp [leftLateralSet_def, rightLateralSet_def, forwardSimX_def]

/-- Boxed-in cul-de-sac witness yielding the two-step turnaround state `{14}`. -/
theorem safeHorizonStates_boxedIn_witness [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    safeHorizonStates PlannerParams.defaultCulDeSac !₂[0.5, 0]
      {!₂[0.5, 0.4], !₂[0.5, -0.4]} = {14} := by
  let p := PlannerParams.defaultCulDeSac
  let D : EuclideanSpace ℝ (Fin 2) := !₂[0.5, 0]
  let O : Finset (EuclideanSpace ℝ (Fin 2)) := {!₂[0.5, 0.4], !₂[0.5, -0.4]}
  have hdx : longOffset p.dSafe D = 1 / 4 := by
    rw [longOffset_def]; simp [p, D]; norm_num
  have h1 : !₂[(0.25 : ℝ), 0.4] ∈ leftLateralSet p D O := by
    rw [mem_leftLateralSet, mem_forwardSimX]
    refine ⟨⟨!₂[0.5, 0.4], by simp [O], ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [hdx]; norm_num
    · simp only [inLeftCorridor_def, p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe]; norm_num
  have h2 : !₂[(0.25 : ℝ), -0.4] ∈ rightLateralSet p D O := by
    rw [mem_rightLateralSet, mem_forwardSimX]
    refine ⟨⟨!₂[0.5, -0.4], by simp [O], ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [hdx]; norm_num
    · simp only [inRightCorridor_def, p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe]; norm_num
  have ho1 : (leftLateralSet p D O).Nonempty := ⟨_, h1⟩
  have ho2 : (rightLateralSet p D O).Nonempty := ⟨_, h2⟩
  have hdp : |nearestPosLateralY p D O ho1| ≤ p.dMin := by
    have hle : nearestPosLateralY p D O ho1 ≤ 0.4 := by simpa using nearestPosLateralY_le ho1 h1
    rw [abs_of_pos (nearestPosLateralY_pos p D O ho1)]
    change nearestPosLateralY p D O ho1 ≤ 0.5; linarith
  have hdm : |nearestNegLateralY p D O ho2| ≤ p.dMin := by
    have hle : |nearestNegLateralY p D O ho2| ≤ |(-0.4 : ℝ)| := by
      simpa using abs_nearestNegLateralY_le ho2 h2
    change |nearestNegLateralY p D O ho2| ≤ 0.5; norm_num at hle; linarith
  exact safeHorizonStates_eq_fourteen_of_boxedIn ho1 ho2 hdp hdm

/-- Three-step cul-de-sac witness where both `o₃` and `o₅` are blocked while `o₄` and `o₆` are
empty, yielding safe horizon states `{8, 12}`. -/
theorem safeHorizonStates_threeStep_witness [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    safeHorizonStates PlannerParams.defaultCulDeSac !₂[0.5, 0]
      {!₂[0.25, 0.7], !₂[0.25, -0.7], !₂[0.65, 0.45], !₂[-0.15, 0.45]} = {8, 12} := by
  let p := PlannerParams.defaultCulDeSac
  let D : EuclideanSpace ℝ (Fin 2) := !₂[0.5, 0]
  let O : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {!₂[0.25, 0.7], !₂[0.25, -0.7], !₂[0.65, 0.45], !₂[-0.15, 0.45]}
  have hdx : longOffset p.dSafe D = 1 / 4 := by
    rw [longOffset_def]; simp [p, D]; norm_num
  have hmem1 : !₂[(0 : ℝ), 0.7] ∈ leftLateralSet p D O := by
    rw [mem_leftLateralSet, mem_forwardSimX]
    refine ⟨⟨!₂[0.25, 0.7], by simp [O], ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [hdx]; norm_num
    · simp only [inLeftCorridor_def, p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe]; norm_num
  have hmem2 : !₂[(0 : ℝ), -0.7] ∈ rightLateralSet p D O := by
    rw [mem_rightLateralSet, mem_forwardSimX]
    refine ⟨⟨!₂[0.25, -0.7], by simp [O], ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [hdx]; norm_num
    · simp only [inRightCorridor_def, p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe]; norm_num
  have ho1 : (leftLateralSet p D O).Nonempty := ⟨_, hmem1⟩
  have ho2 : (rightLateralSet p D O).Nonempty := ⟨_, hmem2⟩
  have ho1_eq : ∀ o ∈ leftLateralSet p D O, o = !₂[(0 : ℝ), 0.7] := by
    intro o ho; rcases mem_leftLateralSet.mp ho with ⟨hf, hc⟩
    rcases mem_forwardSimX.mp hf with ⟨o₀, ho₀, rfl⟩
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at ho₀
    rcases ho₀ with rfl | rfl | rfl | rfl
    · ext i; fin_cases i <;> simp [hdx]; norm_num
    all_goals
      exfalso
      simp only [inLeftCorridor_def, shiftPoint_apply_zero, shiftPoint_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hdx] at hc
      simp only [p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe] at hc
      norm_num at hc
  have ho2_eq : ∀ o ∈ rightLateralSet p D O, o = !₂[(0 : ℝ), -0.7] := by
    intro o ho; rcases mem_rightLateralSet.mp ho with ⟨hf, hc⟩
    rcases mem_forwardSimX.mp hf with ⟨o₀, ho₀, rfl⟩
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at ho₀
    rcases ho₀ with rfl | rfl | rfl | rfl
    · exfalso
      simp only [inRightCorridor_def, shiftPoint_apply_zero, shiftPoint_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hdx] at hc
      simp only [p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe] at hc
      norm_num at hc
    · ext i; fin_cases i <;> simp [hdx]; norm_num
    all_goals
      exfalso
      simp only [inRightCorridor_def, shiftPoint_apply_zero, shiftPoint_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hdx] at hc
      simp only [p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe] at hc
      norm_num at hc
  have hdp_eq : nearestPosLateralY p D O ho1 = 0.7 := by
    rcases exists_mem_leftLateralSet_eq_nearestPosLateralY p D O ho1 with ⟨o, ho, heo⟩
    rw [ho1_eq o ho] at heo; simpa using heo.symm
  have hdm_eq : nearestNegLateralY p D O ho2 = -0.7 := by
    rcases exists_mem_rightLateralSet_eq_nearestNegLateralY p D O ho2 with ⟨o, ho, heo⟩
    rw [ho2_eq o ho] at heo; simpa using heo.symm
  have hdp_gt : p.dMin < |nearestPosLateralY p D O ho1| := by
    rw [hdp_eq]; change (0.5 : ℝ) < |(0.7 : ℝ)|; norm_num
  have hdm_gt : p.dMin < |nearestNegLateralY p D O ho2| := by
    rw [hdm_eq]; change (0.5 : ℝ) < |(-0.7 : ℝ)|; norm_num
  have hdy_pos : posLatOffset p D O ho1 = 9 / 20 := by
    rw [posLatOffset_def, hdp_eq]; change (0.7 : ℝ) - 0.25 = 9 / 20; norm_num
  have hdy_neg : negLatOffset p D O ho2 = -(9 / 20) := by
    rw [negLatOffset_def, hdm_eq]; change (-0.7 : ℝ) + 0.25 = -(9 / 20); norm_num
  have ho3_ne : posFrontSet p D O ≠ ∅ := by
    refine Finset.Nonempty.ne_empty ⟨!₂[0.4, 0], (mem_posFrontSet_iff ho1).mpr ⟨⟨!₂[0.65, 0.45],
      by simp [O], ?_⟩, ?_⟩⟩
    · ext i; fin_cases i <;> simp [hdx, hdy_pos] <;> norm_num
    · simp only [inFrontLateralBand_def, p, PlannerParams.defaultCulDeSac_dSafe,
        PlannerParams.defaultCulDeSac_beta, PlannerParams.defaultCulDeSac_wheelbase,
        PlannerParams.defaultCulDeSac_tol]; norm_num
  have ho5_ne : posBackSet p D O ≠ ∅ := by
    refine Finset.Nonempty.ne_empty ⟨!₂[-0.4, 0], (mem_posBackSet_iff ho1).mpr ⟨⟨!₂[-0.15, 0.45],
      by simp [O], ?_⟩, ?_⟩⟩
    · ext i; fin_cases i <;> simp [hdx, hdy_pos] <;> norm_num
    · simp only [inBackLateralBand_def, p, PlannerParams.defaultCulDeSac_dSafe,
        PlannerParams.defaultCulDeSac_beta, PlannerParams.defaultCulDeSac_wheelbase,
        PlannerParams.defaultCulDeSac_tol]; norm_num
  have ho4_eq : negFrontSet p D O = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro o ho
    rcases (mem_negFrontSet_iff ho2).mp ho with ⟨⟨o₀, ho₀, rfl⟩, hband⟩
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at ho₀
    rw [hdx, hdy_neg] at hband
    simp only [inFrontLateralBand_def, p, PlannerParams.defaultCulDeSac_dSafe,
      PlannerParams.defaultCulDeSac_beta, PlannerParams.defaultCulDeSac_wheelbase,
      PlannerParams.defaultCulDeSac_tol, shiftPoint_apply_zero, shiftPoint_apply_one] at hband
    rcases ho₀ with rfl | rfl | rfl | rfl <;> norm_num at hband
  have ho6_eq : negBackSet p D O = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro o ho
    rcases (mem_negBackSet_iff ho2).mp ho with ⟨⟨o₀, ho₀, rfl⟩, hband⟩
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at ho₀
    rw [hdx, hdy_neg] at hband
    simp only [inBackLateralBand_def, p, PlannerParams.defaultCulDeSac_dSafe,
      PlannerParams.defaultCulDeSac_beta, PlannerParams.defaultCulDeSac_wheelbase,
      PlannerParams.defaultCulDeSac_tol, shiftPoint_apply_zero, shiftPoint_apply_one] at hband
    rcases ho₀ with rfl | rfl | rfl | rfl <;> norm_num at hband
  rw [safeHorizonStates_eq_threeStep ho1 ho2 (Or.inl hdp_gt)]
  simp [hdp_gt, hdm_gt, ho3_ne, ho5_ne, ho4_eq, ho6_eq]

/-- Exact characterization of when `safeHorizonStates p D O = ∅`: both lateral corridors are
nonempty, at least one side admits lateral clearance `> dMin`, and every open side has both its
front and back three-step bands occupied. -/
theorem safeHorizonStates_eq_empty_iff (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    safeHorizonStates p D O = ∅ ↔
      ∃ (ho1 : (leftLateralSet p D O).Nonempty) (ho2 : (rightLateralSet p D O).Nonempty),
        (p.dMin < |nearestPosLateralY p D O ho1| ∨
          p.dMin < |nearestNegLateralY p D O ho2|) ∧
        (p.dMin < |nearestPosLateralY p D O ho1| →
          posFrontSet p D O ≠ ∅ ∧ posBackSet p D O ≠ ∅) ∧
        (p.dMin < |nearestNegLateralY p D O ho2| →
          negFrontSet p D O ≠ ∅ ∧ negBackSet p D O ≠ ∅) := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hnone
    have ho1 : (leftLateralSet p D O).Nonempty := by
      by_contra h1
      exact hnone 3 ((mem_safeHorizonStates_iff_three p D O).mpr
        (Finset.not_nonempty_iff_eq_empty.mp h1))
    have ho2 : (rightLateralSet p D O).Nonempty := by
      by_contra h2
      exact hnone 4 ((mem_safeHorizonStates_iff_four p D O).mpr
        (Finset.not_nonempty_iff_eq_empty.mp h2))
    have h14 := hnone 14
    rw [mem_safeHorizonStates_iff_fourteen] at h14
    have hopen : p.dMin < |nearestPosLateralY p D O ho1| ∨
        p.dMin < |nearestNegLateralY p D O ho2| := by
      by_contra hc; push Not at hc
      exact h14 ⟨ho1, ho2, hc.1, hc.2⟩
    refine ⟨ho1, ho2, hopen, fun hp => ⟨?_, ?_⟩, fun hm => ⟨?_, ?_⟩⟩
    · intro h3
      exact hnone 7 ((mem_safeHorizonStates_iff_seven p D O).mpr ⟨ho1, ho2, hp, h3⟩)
    · intro h5
      exact hnone 11 ((mem_safeHorizonStates_iff_eleven p D O).mpr ⟨ho1, ho2, hp, h5⟩)
    · intro h4
      exact hnone 8 ((mem_safeHorizonStates_iff_eight p D O).mpr ⟨ho1, ho2, hm, h4⟩)
    · intro h6
      exact hnone 12 ((mem_safeHorizonStates_iff_twelve p D O).mpr ⟨ho1, ho2, hm, h6⟩)
  · rintro ⟨ho1, ho2, hopen, hpos, hneg⟩ s hs
    rw [mem_safeHorizonStates_iff_threeStep ho1 ho2 hopen] at hs
    rcases hs with ⟨_, hp, h3⟩ | ⟨_, hp, h5⟩ | ⟨_, hm, h4⟩ | ⟨_, hm, h6⟩
    · exact (hpos hp).1 h3
    · exact (hpos hp).2 h5
    · exact (hneg hm).1 h4
    · exact (hneg hm).2 h6

/-- Asymmetric one-step witness where `o₁ = ∅` and `o₂ ≠ ∅`, yielding `{3}`. -/
theorem safeHorizonStates_left_empty_witness :
    safeHorizonStates PlannerParams.defaultCulDeSac !₂[0.5, 0] {!₂[0.5, -0.4]} = {3} := by
  let p := PlannerParams.defaultCulDeSac
  let D : EuclideanSpace ℝ (Fin 2) := !₂[0.5, 0]
  let O : Finset (EuclideanSpace ℝ (Fin 2)) := {!₂[0.5, -0.4]}
  have hdx : longOffset p.dSafe D = 1 / 4 := by
    rw [longOffset_def]; simp [p, D]; norm_num
  have h1 : leftLateralSet p D O = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro o ho
    rcases mem_leftLateralSet.mp ho with ⟨hf, hc⟩
    rcases mem_forwardSimX.mp hf with ⟨o₀, ho₀, rfl⟩
    simp only [O, Finset.mem_singleton] at ho₀; subst ho₀
    simp only [inLeftCorridor_def, shiftPoint_apply_zero, shiftPoint_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, hdx] at hc
    norm_num at hc
  have h2 : (rightLateralSet p D O).Nonempty := by
    refine ⟨!₂[(0.25 : ℝ), -0.4], mem_rightLateralSet.mpr ⟨mem_forwardSimX.mpr
      ⟨!₂[0.5, -0.4], Finset.mem_singleton_self _, ?_⟩, ?_⟩⟩
    · ext i; fin_cases i <;> simp [hdx]; norm_num
    · simp only [inRightCorridor_def, p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe]; norm_num
  exact safeHorizonStates_eq_three_of_left_empty h1 h2

/-- Asymmetric one-step witness where `o₁ ≠ ∅` and `o₂ = ∅`, yielding `{4}`. -/
theorem safeHorizonStates_right_empty_witness :
    safeHorizonStates PlannerParams.defaultCulDeSac !₂[0.5, 0] {!₂[0.5, 0.4]} = {4} := by
  classical
  have himg : ({!₂[(0.5 : ℝ), -0.4]} : Finset (EuclideanSpace ℝ (Fin 2))).image reflectXAxis =
      {!₂[(0.5 : ℝ), 0.4]} := by
    ext o; simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl, rfl⟩; ext i; fin_cases i <;> simp
    · rintro rfl; refine ⟨!₂[0.5, -0.4], rfl, ?_⟩; ext i; fin_cases i <;> simp
  have h3 : (3 : Fin 15) ∈ safeHorizonStates PlannerParams.defaultCulDeSac !₂[0.5, 0]
      {!₂[0.5, -0.4]} := by
    rw [safeHorizonStates_left_empty_witness]; exact Finset.mem_singleton_self 3
  have h4 : (4 : Fin 15) ∈ safeHorizonStates PlannerParams.defaultCulDeSac !₂[0.5, 0]
      {!₂[0.5, 0.4]} := by
    rw [← himg]; exact (four_mem_safeHorizonStates_reflectXAxis_iff _ _ _).mpr h3
  by_cases ho1 : (leftLateralSet PlannerParams.defaultCulDeSac !₂[0.5, 0] {!₂[0.5, 0.4]}).Nonempty
  · by_cases ho2 : (rightLateralSet PlannerParams.defaultCulDeSac !₂[0.5, 0]
        {!₂[0.5, 0.4]}).Nonempty
    · exact absurd ((mem_safeHorizonStates_iff_four _ _ _).mp h4) ho2.ne_empty
    · exact safeHorizonStates_eq_four_of_right_empty ho1 (Finset.not_nonempty_iff_eq_empty.mp ho2)
  · have h3' : (3 : Fin 15) ∈ safeHorizonStates PlannerParams.defaultCulDeSac !₂[0.5, 0]
        {!₂[0.5, 0.4]} :=
      (mem_safeHorizonStates_iff_three _ _ _).mpr (Finset.not_nonempty_iff_eq_empty.mp ho1)
    have h4' := (three_mem_safeHorizonStates_reflectXAxis_iff PlannerParams.defaultCulDeSac
      !₂[0.5, 0] {!₂[0.5, -0.4]}).mp (by rwa [himg])
    rw [safeHorizonStates_left_empty_witness] at h4'; exact absurd h4' (by decide)

/-- Witness where lateral clearance exceeds `dMin` on both sides while all four three-step bands
`o₃, o₄, o₅, o₆` are occupied, yielding `safeHorizonStates = ∅`. -/
theorem safeHorizonStates_blocked_threeStep_empty_witness
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    safeHorizonStates PlannerParams.defaultCulDeSac !₂[0.5, 0]
      {!₂[0.25, 0.7], !₂[0.25, -0.7], !₂[0.65, 0.45], !₂[-0.15, 0.45],
        !₂[0.65, -0.45], !₂[-0.15, -0.45]} = ∅ := by
  let p := PlannerParams.defaultCulDeSac
  let D : EuclideanSpace ℝ (Fin 2) := !₂[0.5, 0]
  let O : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {!₂[0.25, 0.7], !₂[0.25, -0.7], !₂[0.65, 0.45], !₂[-0.15, 0.45],
      !₂[0.65, -0.45], !₂[-0.15, -0.45]}
  have hdx : longOffset p.dSafe D = 1 / 4 := by
    rw [longOffset_def]; simp [p, D]; norm_num
  have hmem1 : !₂[(0 : ℝ), 0.7] ∈ leftLateralSet p D O := by
    rw [mem_leftLateralSet, mem_forwardSimX]
    refine ⟨⟨!₂[0.25, 0.7], by simp [O], ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [hdx]; norm_num
    · simp only [inLeftCorridor_def, p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe]; norm_num
  have hmem2 : !₂[(0 : ℝ), -0.7] ∈ rightLateralSet p D O := by
    rw [mem_rightLateralSet, mem_forwardSimX]
    refine ⟨⟨!₂[0.25, -0.7], by simp [O], ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [hdx]; norm_num
    · simp only [inRightCorridor_def, p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe]; norm_num
  have ho1 : (leftLateralSet p D O).Nonempty := ⟨_, hmem1⟩
  have ho2 : (rightLateralSet p D O).Nonempty := ⟨_, hmem2⟩
  have ho1_eq : ∀ o ∈ leftLateralSet p D O, o = !₂[(0 : ℝ), 0.7] := by
    intro o ho; rcases mem_leftLateralSet.mp ho with ⟨hf, hc⟩
    rcases mem_forwardSimX.mp hf with ⟨o₀, ho₀, rfl⟩
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at ho₀
    rcases ho₀ with rfl | rfl | rfl | rfl | rfl | rfl
    · ext i; fin_cases i <;> simp [hdx]; norm_num
    all_goals
      exfalso
      simp only [inLeftCorridor_def, shiftPoint_apply_zero, shiftPoint_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hdx] at hc
      simp only [p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe] at hc
      norm_num at hc
  have ho2_eq : ∀ o ∈ rightLateralSet p D O, o = !₂[(0 : ℝ), -0.7] := by
    intro o ho; rcases mem_rightLateralSet.mp ho with ⟨hf, hc⟩
    rcases mem_forwardSimX.mp hf with ⟨o₀, ho₀, rfl⟩
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at ho₀
    rcases ho₀ with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      simp only [inRightCorridor_def, shiftPoint_apply_zero, shiftPoint_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hdx] at hc
      simp only [p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe] at hc
      norm_num at hc
    · ext i; fin_cases i <;> simp [hdx]; norm_num
    all_goals
      exfalso
      simp only [inRightCorridor_def, shiftPoint_apply_zero, shiftPoint_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hdx] at hc
      simp only [p, PlannerParams.defaultCulDeSac_dMax,
        PlannerParams.defaultCulDeSac_dSafe] at hc
      norm_num at hc
  have hdp_eq : nearestPosLateralY p D O ho1 = 0.7 := by
    rcases exists_mem_leftLateralSet_eq_nearestPosLateralY p D O ho1 with ⟨o, ho, heo⟩
    rw [ho1_eq o ho] at heo; simpa using heo.symm
  have hdm_eq : nearestNegLateralY p D O ho2 = -0.7 := by
    rcases exists_mem_rightLateralSet_eq_nearestNegLateralY p D O ho2 with ⟨o, ho, heo⟩
    rw [ho2_eq o ho] at heo; simpa using heo.symm
  have hdp_gt : p.dMin < |nearestPosLateralY p D O ho1| := by
    rw [hdp_eq]; change (0.5 : ℝ) < |(0.7 : ℝ)|; norm_num
  have hdm_gt : p.dMin < |nearestNegLateralY p D O ho2| := by
    rw [hdm_eq]; change (0.5 : ℝ) < |(-0.7 : ℝ)|; norm_num
  have hdy_pos : posLatOffset p D O ho1 = 9 / 20 := by
    rw [posLatOffset_def, hdp_eq]; change (0.7 : ℝ) - 0.25 = 9 / 20; norm_num
  have hdy_neg : negLatOffset p D O ho2 = -(9 / 20) := by
    rw [negLatOffset_def, hdm_eq]; change (-0.7 : ℝ) + 0.25 = -(9 / 20); norm_num
  have ho3_ne : posFrontSet p D O ≠ ∅ := by
    refine Finset.Nonempty.ne_empty ⟨!₂[0.4, 0], (mem_posFrontSet_iff ho1).mpr ⟨⟨!₂[0.65, 0.45],
      by simp [O], ?_⟩, ?_⟩⟩
    · ext i; fin_cases i <;> simp [hdx, hdy_pos] <;> norm_num
    · simp only [inFrontLateralBand_def, p, PlannerParams.defaultCulDeSac_dSafe,
        PlannerParams.defaultCulDeSac_beta, PlannerParams.defaultCulDeSac_wheelbase,
        PlannerParams.defaultCulDeSac_tol]; norm_num
  have ho5_ne : posBackSet p D O ≠ ∅ := by
    refine Finset.Nonempty.ne_empty ⟨!₂[-0.4, 0], (mem_posBackSet_iff ho1).mpr ⟨⟨!₂[-0.15, 0.45],
      by simp [O], ?_⟩, ?_⟩⟩
    · ext i; fin_cases i <;> simp [hdx, hdy_pos] <;> norm_num
    · simp only [inBackLateralBand_def, p, PlannerParams.defaultCulDeSac_dSafe,
        PlannerParams.defaultCulDeSac_beta, PlannerParams.defaultCulDeSac_wheelbase,
        PlannerParams.defaultCulDeSac_tol]; norm_num
  have ho4_ne : negFrontSet p D O ≠ ∅ := by
    refine Finset.Nonempty.ne_empty ⟨!₂[0.4, 0], (mem_negFrontSet_iff ho2).mpr ⟨⟨!₂[0.65, -0.45],
      by simp [O], ?_⟩, ?_⟩⟩
    · ext i; fin_cases i <;> simp [hdx, hdy_neg] <;> norm_num
    · simp only [inFrontLateralBand_def, p, PlannerParams.defaultCulDeSac_dSafe,
        PlannerParams.defaultCulDeSac_beta, PlannerParams.defaultCulDeSac_wheelbase,
        PlannerParams.defaultCulDeSac_tol]; norm_num
  have ho6_ne : negBackSet p D O ≠ ∅ := by
    refine Finset.Nonempty.ne_empty ⟨!₂[-0.4, 0], (mem_negBackSet_iff ho2).mpr ⟨⟨!₂[-0.15, -0.45],
      by simp [O], ?_⟩, ?_⟩⟩
    · ext i; fin_cases i <;> simp [hdx, hdy_neg] <;> norm_num
    · simp only [inBackLateralBand_def, p, PlannerParams.defaultCulDeSac_dSafe,
        PlannerParams.defaultCulDeSac_beta, PlannerParams.defaultCulDeSac_wheelbase,
        PlannerParams.defaultCulDeSac_tol]; norm_num
  exact (safeHorizonStates_eq_empty_iff p D O).mpr
    ⟨ho1, ho2, Or.inl hdp_gt, fun _ => ⟨ho3_ne, ho5_ne⟩, fun _ => ⟨ho4_ne, ho6_ne⟩⟩

end Papers.arxiv_2311_09780
