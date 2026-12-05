/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Kshitij Gajjar, "Sum
   labelling graphs of maximum degree two", arXiv:2301.02178, https://arxiv.org/abs/2301.02178,
   DOI: https://doi.org/10.1016/j.disc.2024.113893. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02178.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Structural Rigidity of `C₄` Sum Labellings and `σ(C₄ + P₂) = 2` (`arXiv:2301.02178`)

This module formalizes the `4`-cycle structural lemmas and the proof of `σ(C₄ + P₂) = 2` from
Section 5.1 of Henning Fernau and Kshitij Gajjar, *Sum Labelling Graphs of Maximum Degree Two*
(`arXiv:2301.02178`), proved under standard Lean axioms:

- **`C₄` structural rigidity**: edge sums of `cycleGraph 4` in any sum graph `C₄ + H` lie
  strictly outside `C₄` (`cycleGraph_four_notMem_range_inl`, `exists_inr_add_eq_of_cycleGraph_four`,
  Lemma 10 `c4_edge_sums_external`), realize at least `3` distinct values
  (`three_le_card_cycleFourEdgeSums`, Lemma 11 `c4_three_le_card_edgeSums`), and form a `3`-term
  arithmetic progression whenever exactly `3` distinct edge sums occur
  (`cycleFourEdgeSums_arithProg_of_card_eq_three`,
  Lemma 12 `c4_edgeSums_arithProg_of_card_eq_three`).
- **Harary's theorem `σ(C₄) = 3`**: deduced directly from Lemmas 10 and 11 together with the
  `3`-isolate witness `(2, 5, 8, 11; 7, 13, 19)` (`isSumLabeling_cycleGraph_four_sum_bot_three`,
  `sumNumber_cycleGraph_four`).
- **Proposition 4: `σ(C₄ + P₂) = 2`**: refutes the proof-step isolate typo
  `(8, 44)` (`not_isSumLabeling_c4_p2_typo_44`), verifies the repaired isolate pair `(8, 52)`
  (`isSumLabeling_cycleGraph_four_sum_pathGraph_two_sum_bot_two`), and establishes
  `(cycleGraph 4 ⊕g pathGraph 2).sumNumber = 2` (`sumNumber_cycleGraph_four_sum_pathGraph_two`).

## Main declarations

- `Papers.arxiv_2301_02178.cycleFourEdgeSums`,
  `Papers.arxiv_2301_02178.mem_cycleFourEdgeSums_iff`.
- `Papers.arxiv_2301_02178.cycleGraph_four_notMem_range_inl`,
  `Papers.arxiv_2301_02178.exists_inr_add_eq_of_cycleGraph_four`,
  `Papers.arxiv_2301_02178.three_le_card_cycleFourEdgeSums`,
  `Papers.arxiv_2301_02178.cycleFourEdgeSums_arithProg_of_card_eq_three`.
- `Papers.arxiv_2301_02178.c4_edge_sums_external`,
  `Papers.arxiv_2301_02178.c4_three_le_card_edgeSums`,
  `Papers.arxiv_2301_02178.c4_edgeSums_arithProg_of_card_eq_three`.
- `Papers.arxiv_2301_02178.isSumLabeling_cycleGraph_four_sum_bot_three`,
  `Papers.arxiv_2301_02178.sumNumber_cycleGraph_four`.
- `Papers.arxiv_2301_02178.not_isSumLabeling_c4_p2_typo_44`,
  `Papers.arxiv_2301_02178.isSumLabeling_cycleGraph_four_sum_pathGraph_two_sum_bot_two`,
  `Papers.arxiv_2301_02178.sumNumber_cycleGraph_four_sum_pathGraph_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02178`):
-  (Lemma 10, Section 5.1, lines 1685–1703):
  `cycleGraph_four_notMem_range_inl`, `exists_inr_add_eq_of_cycleGraph_four`,
  `c4_edge_sums_external`, `sumNumber_cycleGraph_four`.
-  (Lemma 11, Section 5.1, lines 1705–1716):
  `cycleFourEdgeSums`, `three_le_card_cycleFourEdgeSums`, `c4_three_le_card_edgeSums`.
-  (Lemma 12, Section 5.1, lines 1718–1740):
  `cycleFourEdgeSums_arithProg_of_card_eq_three`, `c4_edgeSums_arithProg_of_card_eq_three`.
-  (Proposition 4, Section 5.1, line 1677; proof lines 1745–1774):
  `not_isSumLabeling_c4_p2_typo_44`,
  `isSumLabeling_cycleGraph_four_sum_pathGraph_two_sum_bot_two`,
  `sumNumber_cycleGraph_four_sum_pathGraph_two`.

## Formalization Notes

In Section 5.1, proof of Proposition 4 (, line 1746 of `arXiv:2301.02178`),
the upper-bound witness labels `C₄` as `(1, 7, 13, 19)`, `P₂` as `(20, 32)`, and the two isolated
vertices as `8` and `44`. Because `20 + 32 = 52 ∉ {1, 7, 13, 19, 20, 32, 8, 44}`, `(8, 44)` omits
the `P₂` edge (`not_isSumLabeling_c4_p2_typo_44`). Replacing `44` by `52` yields a valid
`2`-isolate sum labelling (`isSumLabeling_cycleGraph_four_sum_pathGraph_two_sum_bot_two`), leaving
Proposition 4 itself (`σ(C₄ + P₂) = 2`) unchanged.
-/

public section

open SimpleGraph PaperLib.SimpleGraph
open scoped Finset

namespace Papers.arxiv_2301_02178

/-! ### 1. Exclusivity, Distinct Edge Sums, and Arithmetic-Progression Rigidity of `C₄` -/

section FourCycleLemmas

variable {W : Type*} {H : SimpleGraph W}

private lemma cycleGraph_four_adj_decide {i j : Fin 4} :
    (cycleGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma cycleGraph_four_step_eq {i j : Fin 4} (hadj : (cycleGraph 4).Adj i j) :
    j = i + 1 ∨ i = j + 1 :=
  TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj

private lemma cycleGraph_four_nbr_eq_pair {x a b c : Fin 4} (ha : (cycleGraph 4).Adj x a)
    (hb : (cycleGraph 4).Adj x b) (hab : a ≠ b) (hc : (cycleGraph 4).Adj x c) :
    c = a ∨ c = b := by
  have hsub : ({a, b} : Finset (Fin 4)) ⊆ (cycleGraph 4).neighborFinset x := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (mem_neighborFinset _ _ _).mpr ha
    · rw [Finset.mem_singleton.mp hy']; exact (mem_neighborFinset _ _ _).mpr hb
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le, Finset.card_pair hab])
  have hc_mem : c ∈ ({a, b} : Finset (Fin 4)) := heq.symm ▸ (mem_neighborFinset _ _ _).mpr hc
  exact (Finset.mem_insert.mp hc_mem).imp id Finset.mem_singleton.mp

private lemma cycleGraph_four_ext_helper {f : Fin 4 ⊕ W → ℕ}
    (hf : IsSumLabeling (cycleGraph 4 ⊕g H) f)
    {a b c d : Fin 4} (hab : (cycleGraph 4).Adj a b) (hbc : (cycleGraph 4).Adj b c)
    (hcd : (cycleGraph 4).Adj c d) (hda : (cycleGraph 4).Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d)
    (heq : f (.inl a) + f (.inl b) = f (.inl c)) : False := by
  have hpos := hf.pos
  have had_adj : (cycleGraph 4 ⊕g H).Adj (.inl a) (.inl d) := sum_adj_inl.mpr hda.symm
  have hcd_adj : (cycleGraph 4 ⊕g H).Adj (.inl c) (.inl d) := sum_adj_inl.mpr hcd
  obtain ⟨w, hw⟩ := hf.exists_add_eq_of_adj had_adj
  obtain ⟨z, hz⟩ := hf.exists_add_eq_of_adj hcd_adj
  have hne_bw : (.inl b : Fin 4 ⊕ W) ≠ w := by
    intro hbw
    subst hbw
    have hbc_adj : (cycleGraph 4 ⊕g H).Adj (.inl b) (.inl c) := sum_adj_inl.mpr hbc
    obtain ⟨u, hu⟩ := hf.exists_add_eq_of_adj hbc_adj
    have hna : (.inl a : Fin 4 ⊕ W) ≠ z := fun h ↦ by
      have h1 : f (.inl a) = f z := congrArg f h
      have := hpos (.inl d)
      have := hpos (.inl b)
      omega
    have hau : f (.inl a) + f z = f u := by omega
    have hadj_az : (cycleGraph 4 ⊕g H).Adj (.inl a) z := hf.adj_of_add_eq hna hau
    rcases z with j | y
    · have hj : (cycleGraph 4).Adj a j := sum_adj_inl.mp hadj_az
      have hjb : j ≠ b := fun h ↦ by
        have := congrArg (fun x ↦ f (.inl x)) h
        have := hpos (.inl c)
        omega
      have hjd : j ≠ d := fun h ↦ by
        have := congrArg (fun x ↦ f (.inl x)) h
        have := hpos (.inl c)
        omega
      rcases cycleGraph_four_nbr_eq_pair hab hda.symm hbd hj with rfl | rfl
      · exact hjb rfl
      · exact hjd rfl
    · simp [sum_adj] at hadj_az
  have hbw_sum : f (.inl b) + f w = f z := by omega
  have hadj_bw : (cycleGraph 4 ⊕g H).Adj (.inl b) w := hf.adj_of_add_eq hne_bw hbw_sum
  rcases w with j | y
  · have hbj : (cycleGraph 4).Adj b j := sum_adj_inl.mp hadj_bw
    have hja : j ≠ a := fun h ↦ by
      have h1 : f (.inl j) = f (.inl a) := congrArg (fun x ↦ f (.inl x)) h
      have h2 : f (.inl a) + f (.inl d) = f (.inl j) := hw
      have := hpos (.inl d)
      omega
    have hjc : j ≠ c := fun h ↦ by
      have h1 : f (.inl j) = f (.inl c) := congrArg (fun x ↦ f (.inl x)) h
      have h2 : f (.inl a) + f (.inl d) = f (.inl j) := hw
      have hbd_ne : f (.inl b) ≠ f (.inl d) := fun hbd_eq ↦
        hbd (Sum.inl.inj (hf.injective hbd_eq))
      omega
    rcases cycleGraph_four_nbr_eq_pair hab.symm hbc hac hbj with rfl | rfl
    · exact hja rfl
    · exact hjc rfl
  · simp [sum_adj] at hadj_bw

/-- In any sum labelling `f` of `cycleGraph 4 ⊕g H`, no edge sum of `cycleGraph 4` can equal the
label of a vertex of `cycleGraph 4`. -/
theorem cycleGraph_four_notMem_range_inl {f : Fin 4 ⊕ W → ℕ}
    (hf : IsSumLabeling (cycleGraph 4 ⊕g H) f) {i j k : Fin 4} (hadj : (cycleGraph 4).Adj i j) :
    f (.inl i) + f (.inl j) ≠ f (.inl k) := by
  intro heq
  have hpos := hf.pos
  have hki : k ≠ i := fun h ↦ by subst h; have := hpos (.inl j); omega
  have hkj : k ≠ j := fun h ↦ by subst h; have := hpos (.inl i); omega
  have hstep : ∀ (a b c : Fin 4), (cycleGraph 4).Adj a b → c ≠ a → c ≠ b →
      f (.inl a) + f (.inl b) = f (.inl c) → False := by
    intro a b c hab hca hcb heq'
    have hsucc : ∀ x : Fin 4, (cycleGraph 4).Adj x (x + 1) := fun x ↦
      TauCeti.cycleGraph_adj_add_one (by decide) x
    have hfour : ∀ x z : Fin 4, z ≠ x → z ≠ x + 1 → z = x + 2 ∨ z = x + 3 := by
      intro x z hzx hzx1
      fin_cases x <;> fin_cases z <;> simp_all
    rcases cycleGraph_four_step_eq hab with rfl | rfl
    · have hadj12 : (cycleGraph 4).Adj (a + 1) (a + 2) := by
        simpa [add_assoc] using hsucc (a + 1)
      have hadj23 : (cycleGraph 4).Adj (a + 2) (a + 3) := by
        simpa [add_assoc] using hsucc (a + 2)
      have hadj30 : (cycleGraph 4).Adj (a + 3) a := by
        simpa [add_assoc] using hsucc (a + 3)
      have hac : a ≠ a + 2 := by fin_cases a <;> decide
      have hbd : a + 1 ≠ a + 3 := by fin_cases a <;> decide
      rcases hfour a c hca hcb with rfl | rfl
      · exact cycleGraph_four_ext_helper hf (hsucc a) hadj12 hadj23 hadj30 hac hbd heq'
      · exact cycleGraph_four_ext_helper hf (hsucc a).symm hadj30.symm hadj23.symm hadj12.symm
          hbd hac (by rw [add_comm]; exact heq')
    · have hadj12 : (cycleGraph 4).Adj (b + 1) (b + 2) := by
        simpa [add_assoc] using hsucc (b + 1)
      have hadj23 : (cycleGraph 4).Adj (b + 2) (b + 3) := by
        simpa [add_assoc] using hsucc (b + 2)
      have hadj30 : (cycleGraph 4).Adj (b + 3) b := by
        simpa [add_assoc] using hsucc (b + 3)
      have hac : b ≠ b + 2 := by fin_cases b <;> decide
      have hbd : b + 1 ≠ b + 3 := by fin_cases b <;> decide
      rcases hfour b c hcb hca with rfl | rfl
      · exact cycleGraph_four_ext_helper hf (hsucc b) hadj12 hadj23 hadj30 hac hbd
          (by rw [add_comm]; exact heq')
      · exact cycleGraph_four_ext_helper hf (hsucc b).symm hadj30.symm hadj23.symm hadj12.symm
          hbd hac heq'
  exact hstep i j k hadj hki hkj heq

/-- Every edge sum of `cycleGraph 4` in a sum labelling of `cycleGraph 4 ⊕g H` equals `f (.inr w)`
for some external vertex `w : W`. -/
theorem exists_inr_add_eq_of_cycleGraph_four {f : Fin 4 ⊕ W → ℕ}
    (hf : IsSumLabeling (cycleGraph 4 ⊕g H) f) {i j : Fin 4} (hadj : (cycleGraph 4).Adj i j) :
    ∃ w : W, f (.inl i) + f (.inl j) = f (.inr w) := by
  obtain ⟨z, hz⟩ := hf.exists_add_eq_of_adj (sum_adj_inl.mpr hadj)
  rcases z with k | w
  · exact absurd hz (cycleGraph_four_notMem_range_inl hf hadj)
  · exact ⟨w, hz⟩

/-- The finset `{f 0 + f 1, f 1 + f 2, f 2 + f 3, f 3 + f 0}` of the four edge sums of a labelling
`f : Fin 4 → ℕ` on `cycleGraph 4`. -/
@[expose]
def cycleFourEdgeSums (f : Fin 4 → ℕ) : Finset ℕ :=
  {f 0 + f 1, f 1 + f 2, f 2 + f 3, f 3 + f 0}

/-- Membership characterization for `cycleFourEdgeSums`. -/
@[simp, grind =]
theorem mem_cycleFourEdgeSums_iff {f : Fin 4 → ℕ} {n : ℕ} :
    n ∈ cycleFourEdgeSums f ↔
      n = f 0 + f 1 ∨ n = f 1 + f 2 ∨ n = f 2 + f 3 ∨ n = f 3 + f 0 := by
  simp [cycleFourEdgeSums]

/-- In any sum labelling of `cycleGraph 4 ⊕g H`, the four edges of `cycleGraph 4` realize at least
three distinct sums. -/
theorem three_le_card_cycleFourEdgeSums {f : Fin 4 ⊕ W → ℕ}
    (hf : IsSumLabeling (cycleGraph 4 ⊕g H) f) :
    3 ≤ (cycleFourEdgeSums (fun i ↦ f (.inl i))).card := by
  classical
  let s : Finset ℕ := cycleFourEdgeSums (fun i ↦ f (.inl i))
  have hne01_12 : f (.inl 0) + f (.inl 1) ≠ f (.inl 1) + f (.inl 2) := fun h ↦ by
    have : f (.inl 0) = f (.inl 2) := by omega
    exact absurd (Sum.inl.inj (hf.injective this)) (by decide)
  have hne12_23 : f (.inl 1) + f (.inl 2) ≠ f (.inl 2) + f (.inl 3) := fun h ↦ by
    have : f (.inl 1) = f (.inl 3) := by omega
    exact absurd (Sum.inl.inj (hf.injective this)) (by decide)
  have hne30_01 : f (.inl 3) + f (.inl 0) ≠ f (.inl 0) + f (.inl 1) := fun h ↦ by
    have : f (.inl 3) = f (.inl 1) := by omega
    exact absurd (Sum.inl.inj (hf.injective this)) (by decide)
  have hnot_both : ¬ (f (.inl 0) + f (.inl 1) = f (.inl 2) + f (.inl 3) ∧
      f (.inl 1) + f (.inl 2) = f (.inl 3) + f (.inl 0)) := by
    rintro ⟨h1, h2⟩
    have : f (.inl 1) = f (.inl 3) := by omega
    exact absurd (Sum.inl.inj (hf.injective this)) (by decide)
  by_cases h01_23 : f (.inl 0) + f (.inl 1) = f (.inl 2) + f (.inl 3)
  · have h12_30 : f (.inl 1) + f (.inl 2) ≠ f (.inl 3) + f (.inl 0) :=
      fun h ↦ hnot_both ⟨h01_23, h⟩
    have hsub : ({f (.inl 0) + f (.inl 1), f (.inl 1) + f (.inl 2), f (.inl 3) + f (.inl 0)} :
        Finset ℕ) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [s]
    have hcard : ({f (.inl 0) + f (.inl 1), f (.inl 1) + f (.inl 2), f (.inl 3) + f (.inl 0)} :
        Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12_30]
      simp [hne01_12, hne30_01.symm]
    exact hcard ▸ Finset.card_le_card hsub
  · have hsub : ({f (.inl 0) + f (.inl 1), f (.inl 1) + f (.inl 2), f (.inl 2) + f (.inl 3)} :
        Finset ℕ) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [s]
    have hcard : ({f (.inl 0) + f (.inl 1), f (.inl 1) + f (.inl 2), f (.inl 2) + f (.inl 3)} :
        Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne12_23]
      simp [hne01_12, h01_23]
    exact hcard ▸ Finset.card_le_card hsub

/-- If the four edge sums of `cycleGraph 4` in a sum labelling of `cycleGraph 4 ⊕g H` take exactly
three distinct values, then those three values form an arithmetic progression `s₁ < s₂ < s₃` with
`s₂ - s₁ = s₃ - s₂`. -/
theorem cycleFourEdgeSums_arithProg_of_card_eq_three {f : Fin 4 ⊕ W → ℕ}
    (hf : IsSumLabeling (cycleGraph 4 ⊕g H) f)
    (hcard : (cycleFourEdgeSums (fun i ↦ f (.inl i))).card = 3) :
    ∃ s₁ s₂ s₃ : ℕ, s₁ < s₂ ∧ s₂ < s₃ ∧ s₂ - s₁ = s₃ - s₂ ∧
      cycleFourEdgeSums (fun i ↦ f (.inl i)) = {s₁, s₂, s₃} := by
  have hne01_12 : f (.inl 0) + f (.inl 1) ≠ f (.inl 1) + f (.inl 2) := fun h ↦ by
    have : f (.inl 0) = f (.inl 2) := by omega
    exact absurd (Sum.inl.inj (hf.injective this)) (by decide)
  have hne12_23 : f (.inl 1) + f (.inl 2) ≠ f (.inl 2) + f (.inl 3) := fun h ↦ by
    have : f (.inl 1) = f (.inl 3) := by omega
    exact absurd (Sum.inl.inj (hf.injective this)) (by decide)
  have hne23_30 : f (.inl 2) + f (.inl 3) ≠ f (.inl 3) + f (.inl 0) := fun h ↦ by
    have : f (.inl 2) = f (.inl 0) := by omega
    exact absurd (Sum.inl.inj (hf.injective this)) (by decide)
  have hne30_01 : f (.inl 3) + f (.inl 0) ≠ f (.inl 0) + f (.inl 1) := fun h ↦ by
    have : f (.inl 3) = f (.inl 1) := by omega
    exact absurd (Sum.inl.inj (hf.injective this)) (by decide)
  have h13 : f (.inl 1) ≠ f (.inl 3) := fun h ↦ absurd (Sum.inl.inj (hf.injective h)) (by decide)
  by_cases h01_23 : f (.inl 0) + f (.inl 1) = f (.inl 2) + f (.inl 3)
  · have h12_30 : f (.inl 1) + f (.inl 2) ≠ f (.inl 3) + f (.inl 0) := fun h ↦ by
      have : f (.inl 1) = f (.inl 3) := by omega
      exact h13 this
    have heq_set : cycleFourEdgeSums (fun i ↦ f (.inl i)) =
        {f (.inl 0) + f (.inl 1), f (.inl 1) + f (.inl 2), f (.inl 3) + f (.inl 0)} := by
      ext x; simp only [mem_cycleFourEdgeSums_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h) <;> [exact Or.inl h; exact Or.inr (Or.inl h);
          exact Or.inl (h.trans h01_23.symm); exact Or.inr (Or.inr h)]
      · rintro (h | h | h) <;> [exact Or.inl h; exact Or.inr (Or.inl h);
          exact Or.inr (Or.inr (Or.inr h))]
    rcases lt_or_gt_of_ne h12_30 with hlt | hgt
    · refine ⟨f (.inl 1) + f (.inl 2), f (.inl 0) + f (.inl 1), f (.inl 3) + f (.inl 0),
        by omega, by omega, by omega, ?_⟩
      rw [heq_set]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine ⟨f (.inl 3) + f (.inl 0), f (.inl 0) + f (.inl 1), f (.inl 1) + f (.inl 2),
        by omega, by omega, by omega, ?_⟩
      rw [heq_set]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · have h12_30 : f (.inl 1) + f (.inl 2) = f (.inl 3) + f (.inl 0) := by
      by_contra hne
      have hcard4 : (cycleFourEdgeSums (fun i ↦ f (.inl i))).card = 4 := by
        dsimp only [cycleFourEdgeSums]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne23_30]
        · simp [hne12_23, hne]
        · simp [hne01_12, h01_23, hne30_01.symm]
      omega
    have heq_set : cycleFourEdgeSums (fun i ↦ f (.inl i)) =
        {f (.inl 1) + f (.inl 2), f (.inl 0) + f (.inl 1), f (.inl 2) + f (.inl 3)} := by
      ext x; simp only [mem_cycleFourEdgeSums_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h) <;> [exact Or.inr (Or.inl h); exact Or.inl h;
          exact Or.inr (Or.inr h); exact Or.inl (h.trans h12_30.symm)]
      · rintro (h | h | h) <;> [exact Or.inr (Or.inl h); exact Or.inl h;
          exact Or.inr (Or.inr (Or.inl h))]
    rcases lt_or_gt_of_ne h01_23 with hlt | hgt
    · refine ⟨f (.inl 0) + f (.inl 1), f (.inl 1) + f (.inl 2), f (.inl 2) + f (.inl 3),
        by omega, by omega, by omega, ?_⟩
      rw [heq_set]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine ⟨f (.inl 2) + f (.inl 3), f (.inl 1) + f (.inl 2), f (.inl 0) + f (.inl 1),
        by omega, by omega, by omega, ?_⟩
      rw [heq_set]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private def assoc_c4_sum_bot {V W : Type*} (G : SimpleGraph V) :
    ((cycleGraph 4 ⊕g G) ⊕g (⊥ : SimpleGraph W)) ≃g
      (cycleGraph 4 ⊕g (G ⊕g (⊥ : SimpleGraph W))) :=
  Iso.sumAssoc

/-- In any sum labelling `f` of `(cycleGraph 4 ⊕g G) ⊕g ⊥_W`, every edge sum of the `cycleGraph 4`
component is realized strictly outside `cycleGraph 4` (either in `V` or among the isolated vertices
`W`, and never on a vertex of `cycleGraph 4`). -/
theorem c4_edge_sums_external {V W : Type*} {G : SimpleGraph V}
    {f : (Fin 4 ⊕ V) ⊕ W → ℕ}
    (hf : IsSumLabeling ((cycleGraph 4 ⊕g G) ⊕g (⊥ : SimpleGraph W)) f)
    {i j : Fin 4} (hadj : (cycleGraph 4).Adj i j) :
    (∀ k : Fin 4, f (.inl (.inl i)) + f (.inl (.inl j)) ≠ f (.inl (.inl k))) ∧
      ∃ x : V ⊕ W, f (.inl (.inl i)) + f (.inl (.inl j)) =
        Sum.elim (fun v ↦ f (.inl (.inr v))) (fun w ↦ f (.inr w)) x := by
  let iso := assoc_c4_sum_bot (W := W) G
  have hf' : IsSumLabeling (cycleGraph 4 ⊕g (G ⊕g (⊥ : SimpleGraph W))) (f ∘ iso.symm) :=
    ((Iso.isSumLabeling_comp_iff iso.symm)).mpr hf
  refine ⟨fun k ↦ cycleGraph_four_notMem_range_inl hf' hadj, ?_⟩
  obtain ⟨x, hx⟩ := exists_inr_add_eq_of_cycleGraph_four hf' hadj
  refine ⟨x, ?_⟩
  rcases x with v | w <;> exact hx

/-- In any sum labelling `f` of `(cycleGraph 4 ⊕g G) ⊕g ⊥_W`, the four edges of the `cycleGraph 4`
component produce at least `3` distinct edge sums. -/
theorem c4_three_le_card_edgeSums {V W : Type*} {G : SimpleGraph V}
    {f : (Fin 4 ⊕ V) ⊕ W → ℕ}
    (hf : IsSumLabeling ((cycleGraph 4 ⊕g G) ⊕g (⊥ : SimpleGraph W)) f) :
    3 ≤ (cycleFourEdgeSums (fun i ↦ f (.inl (.inl i)))).card := by
  let iso := assoc_c4_sum_bot (W := W) G
  have hf' : IsSumLabeling (cycleGraph 4 ⊕g (G ⊕g (⊥ : SimpleGraph W))) (f ∘ iso.symm) :=
    ((Iso.isSumLabeling_comp_iff iso.symm)).mpr hf
  exact three_le_card_cycleFourEdgeSums hf'

/-- In any sum labelling `f` of `(cycleGraph 4 ⊕g G) ⊕g ⊥_W`, if the `cycleGraph 4` component
produces exactly `3` distinct edge sums, those three numbers form a strictly increasing `3`-term
arithmetic progression. -/
theorem c4_edgeSums_arithProg_of_card_eq_three {V W : Type*} {G : SimpleGraph V}
    {f : (Fin 4 ⊕ V) ⊕ W → ℕ}
    (hf : IsSumLabeling ((cycleGraph 4 ⊕g G) ⊕g (⊥ : SimpleGraph W)) f)
    (hcard : (cycleFourEdgeSums (fun i ↦ f (.inl (.inl i)))).card = 3) :
    ∃ s₁ s₂ s₃ : ℕ, s₁ < s₂ ∧ s₂ < s₃ ∧ s₂ - s₁ = s₃ - s₂ ∧
      cycleFourEdgeSums (fun i ↦ f (.inl (.inl i))) = {s₁, s₂, s₃} := by
  let iso := assoc_c4_sum_bot (W := W) G
  have hf' : IsSumLabeling (cycleGraph 4 ⊕g (G ⊕g (⊥ : SimpleGraph W))) (f ∘ iso.symm) :=
    ((Iso.isSumLabeling_comp_iff iso.symm)).mpr hf
  exact cycleFourEdgeSums_arithProg_of_card_eq_three hf' hcard

end FourCycleLemmas

/-! ### 2. Harary's Theorem `σ(C₄) = 3` and `σ(C₄ + P₂) = 2` -/

section FourCycleAndEdge

/-- Valid `3`-isolate sum labelling `(2, 5, 8, 11; 7, 13, 19)` of `cycleGraph 4 ⊕g ⊥₃`. -/
theorem isSumLabeling_cycleGraph_four_sum_bot_three :
    IsSumLabeling (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 3)))
      (Sum.elim ![2, 5, 8, 11] ![7, 13, 19]) := by
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | i)
    · fin_cases v <;> decide
    · fin_cases i <;> decide
  · rintro (u | i) (v | j) heq
    · fin_cases u <;> fin_cases v <;> simp_all
    · fin_cases u <;> fin_cases j <;> simp_all
    · fin_cases i <;> fin_cases v <;> simp_all
    · fin_cases i <;> fin_cases j <;> simp_all
  · intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd rfl huv
      | decide
  · intro u i z
    fin_cases u <;> fin_cases i <;> rcases z with w | j <;>
      first | (fin_cases w <;> simp) | (fin_cases j <;> simp)
  · intro i j hij z
    fin_cases i <;> fin_cases j <;> rcases z with w | m <;>
      first | exact absurd rfl hij | (fin_cases w <;> simp) | (fin_cases m <;> simp)

/-- The `4`-cycle `cycleGraph 4` has sum number `3`. -/
theorem sumNumber_cycleGraph_four : sumNumber (cycleGraph 4) = 3 := by
  apply le_antisymm
  · exact sumNumber_le_of_isSumLabeling isSumLabeling_cycleGraph_four_sum_bot_three
  · rw [le_sumNumber_iff]
    intro m hm hG
    obtain ⟨f, hf⟩ := isSumGraph_iff.mp hG
    have himg : (cycleFourEdgeSums (fun i ↦ f (.inl i))) ⊆
        Finset.univ.image (fun j : Fin m ↦ f (.inr j)) := by
      intro x hx
      rw [mem_cycleFourEdgeSums_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · obtain ⟨j, hj⟩ := exists_inr_add_eq_of_cycleGraph_four hf
          (by decide : (cycleGraph 4).Adj 0 1)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
      · obtain ⟨j, hj⟩ := exists_inr_add_eq_of_cycleGraph_four hf
          (by decide : (cycleGraph 4).Adj 1 2)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
      · obtain ⟨j, hj⟩ := exists_inr_add_eq_of_cycleGraph_four hf
          (by decide : (cycleGraph 4).Adj 2 3)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
      · obtain ⟨j, hj⟩ := exists_inr_add_eq_of_cycleGraph_four hf
          (by decide : (cycleGraph 4).Adj 3 0)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
    have hcard := three_le_card_cycleFourEdgeSums hf
    have hcard_le := (Finset.card_le_card himg).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hcard_le
    omega

/-- Labelling `cycleGraph 4` as `(1, 7, 13, 19)`, `pathGraph 2` as `(20, 32)`, and two isolated
vertices as `(8, 44)` is not a valid sum labelling of `(cycleGraph 4 ⊕g pathGraph 2) ⊕g ⊥₂`
because the `pathGraph 2` edge `{0, 1}` has sum `20 + 32 = 52 ∉ {1, 7, 13, 19, 20, 32, 8, 44}`. -/
theorem not_isSumLabeling_c4_p2_typo_44 :
    ¬ IsSumLabeling ((cycleGraph 4 ⊕g pathGraph 2) ⊕g (⊥ : SimpleGraph (Fin 2)))
      (Sum.elim (Sum.elim ![1, 7, 13, 19] ![20, 32]) ![8, 44]) := by
  intro hf
  have hadj : ((cycleGraph 4 ⊕g pathGraph 2) ⊕g (⊥ : SimpleGraph (Fin 2))).Adj
      (.inl (.inr 0)) (.inl (.inr 1)) := by decide
  obtain ⟨(u | v) | i, hz⟩ := hf.exists_add_eq_of_adj hadj
  · fin_cases u <;> revert hz <;> decide
  · fin_cases v <;> revert hz <;> decide
  · fin_cases i <;> revert hz <;> decide

/-- Valid `2`-isolate sum labelling `(1, 7, 13, 19; 20, 32; 8, 52)` of
`(cycleGraph 4 ⊕g pathGraph 2) ⊕g ⊥₂`. -/
theorem isSumLabeling_cycleGraph_four_sum_pathGraph_two_sum_bot_two :
    IsSumLabeling ((cycleGraph 4 ⊕g pathGraph 2) ⊕g (⊥ : SimpleGraph (Fin 2)))
      (Sum.elim (Sum.elim ![1, 7, 13, 19] ![20, 32]) ![8, 52]) := by
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ((v | p) | i)
    · fin_cases v <;> decide
    · fin_cases p <;> decide
    · fin_cases i <;> decide
  · rintro ((u | p) | i) ((v | q) | j) heq
    · fin_cases u <;> fin_cases v <;> simp_all
    · fin_cases u <;> fin_cases q <;> simp_all
    · fin_cases u <;> fin_cases j <;> simp_all
    · fin_cases p <;> fin_cases v <;> simp_all
    · fin_cases p <;> fin_cases q <;> simp_all
    · fin_cases p <;> fin_cases j <;> simp_all
    · fin_cases i <;> fin_cases v <;> simp_all
    · fin_cases i <;> fin_cases q <;> simp_all
    · fin_cases i <;> fin_cases j <;> simp_all
  · rintro (u | p) (v | q) huv
    · fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd rfl huv
        | decide
    · fin_cases u <;> fin_cases q <;>
        simp only [sum_adj, false_iff, not_exists] <;>
        rintro ((w | r) | k) <;>
        first | (fin_cases w <;> simp) | (fin_cases r <;> simp) | (fin_cases k <;> simp)
    · fin_cases p <;> fin_cases v <;>
        simp only [sum_adj, false_iff, not_exists] <;>
        rintro ((w | r) | k) <;>
        first | (fin_cases w <;> simp) | (fin_cases r <;> simp) | (fin_cases k <;> simp)
    · fin_cases p <;> fin_cases q
      all_goals first
        | exact absurd rfl huv
        | decide
  · rintro (u | p) i z
    · fin_cases u <;> fin_cases i <;> rcases z with (w | r) | j <;>
        first | (fin_cases w <;> simp) | (fin_cases r <;> simp) | (fin_cases j <;> simp)
    · fin_cases p <;> fin_cases i <;> rcases z with (w | r) | j <;>
        first | (fin_cases w <;> simp) | (fin_cases r <;> simp) | (fin_cases j <;> simp)
  · intro i j hij z
    fin_cases i <;> fin_cases j <;> rcases z with (w | r) | m <;>
      first | exact absurd rfl hij | (fin_cases w <;> simp) |
        (fin_cases r <;> simp) | (fin_cases m <;> simp)

private lemma cycleGraph_four_sum_pathGraph_two_aux
    {g : Fin 4 ⊕ (Fin 2 ⊕ Fin 1) → ℕ}
    (hg : IsSumLabeling (cycleGraph 4 ⊕g (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1)))) g)
    (hp₁₂ : ∀ p₁ p₂ : Fin 2, p₁ ≠ p₂ → g (.inr (.inl p₁)) < g (.inr (.inl p₂)) → False) :
    False := by
  have ha01_ne : g (.inr (.inl 0)) ≠ g (.inr (.inl 1)) := hg.injective.ne (by decide)
  rcases lt_or_gt_of_ne ha01_ne with h01 | h10
  · exact hp₁₂ 0 1 (by decide) h01
  · exact hp₁₂ 1 0 (by decide) h10

/-- The disjoint union `cycleGraph 4 ⊕g pathGraph 2` has sum number `2`. -/
theorem sumNumber_cycleGraph_four_sum_pathGraph_two :
    sumNumber (cycleGraph 4 ⊕g pathGraph 2) = 2 := by
  apply le_antisymm
  · exact sumNumber_le_of_isSumLabeling isSumLabeling_cycleGraph_four_sum_pathGraph_two_sum_bot_two
  · rw [le_sumNumber_iff]
    intro m hm hG
    obtain ⟨f, hf⟩ := isSumGraph_iff.mp hG
    have hnoiso : (cycleGraph 4 ⊕g pathGraph 2).HasNoIsolatedVertices := by
      rintro (u | p)
      · fin_cases u
        exacts [⟨.inl 1, by decide⟩, ⟨.inl 2, by decide⟩,
          ⟨.inl 3, by decide⟩, ⟨.inl 0, by decide⟩]
      · fin_cases p
        exacts [⟨.inr 1, by decide⟩, ⟨.inr 0, by decide⟩]
    have hm1 : m = 1 := by
      have hpos := sumNumber_pos_of_hasNoIsolatedVertices (V := Fin 4 ⊕ Fin 2) hnoiso
      have hle := sumNumber_le_of_isSumLabeling hf
      omega
    subst hm1
    let iso : ((cycleGraph 4 ⊕g pathGraph 2) ⊕g (⊥ : SimpleGraph (Fin 1))) ≃g
        (cycleGraph 4 ⊕g (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1)))) :=
      Iso.sumAssoc
    let g : Fin 4 ⊕ (Fin 2 ⊕ Fin 1) → ℕ := f ∘ iso.symm
    have hg : IsSumLabeling (cycleGraph 4 ⊕g (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1)))) g :=
      ((Iso.isSumLabeling_comp_iff iso.symm)).mpr hf
    let extSet : Finset ℕ := {g (.inr (.inl 0)), g (.inr (.inl 1)), g (.inr (.inr 0))}
    have himg : cycleFourEdgeSums (fun i ↦ g (.inl i)) ⊆ extSet := by
      intro x hx
      rw [mem_cycleFourEdgeSums_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · obtain ⟨w, hw⟩ := exists_inr_add_eq_of_cycleGraph_four hg
          (by decide : (cycleGraph 4).Adj 0 1)
        rcases w with p | k
        · fin_cases p <;> simp [extSet, hw]
        · have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0; simp [extSet, hw]
      · obtain ⟨w, hw⟩ := exists_inr_add_eq_of_cycleGraph_four hg
          (by decide : (cycleGraph 4).Adj 1 2)
        rcases w with p | k
        · fin_cases p <;> simp [extSet, hw]
        · have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0; simp [extSet, hw]
      · obtain ⟨w, hw⟩ := exists_inr_add_eq_of_cycleGraph_four hg
          (by decide : (cycleGraph 4).Adj 2 3)
        rcases w with p | k
        · fin_cases p <;> simp [extSet, hw]
        · have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0; simp [extSet, hw]
      · obtain ⟨w, hw⟩ := exists_inr_add_eq_of_cycleGraph_four hg
          (by decide : (cycleGraph 4).Adj 3 0)
        rcases w with p | k
        · fin_cases p <;> simp [extSet, hw]
        · have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0; simp [extSet, hw]
    have hcard_le : extSet.card ≤ 3 := Finset.card_le_three
    have hcard_ge := three_le_card_cycleFourEdgeSums hg
    have hcard3 : (cycleFourEdgeSums (fun i ↦ g (.inl i))).card = 3 := by
      have := Finset.card_le_card himg
      omega
    have heq_ext : cycleFourEdgeSums (fun i ↦ g (.inl i)) = extSet :=
      Finset.eq_of_subset_of_card_le himg (by omega)
    obtain ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, hap, hs_eq⟩ :=
      cycleFourEdgeSums_arithProg_of_card_eq_three hg hcard3
    obtain ⟨w₀, _, himax_V⟩ := hf.exists_inr_forall_inl_lt hnoiso
    have hw₀ : w₀ = 0 := Subsingleton.elim w₀ 0
    subst hw₀
    have ha0_lt : g (.inr (.inl 0)) < g (.inr (.inr 0)) := himax_V (.inr 0)
    have ha1_lt : g (.inr (.inl 1)) < g (.inr (.inr 0)) := himax_V (.inr 1)
    refine cycleGraph_four_sum_pathGraph_two_aux hg fun p₁ p₂ hp_ne hp_lt ↦ ?_
    have hp₁_lt_c : g (.inr (.inl p₁)) < g (.inr (.inr 0)) := by
      fin_cases p₁ <;> [exact ha0_lt; exact ha1_lt]
    have hp₂_lt_c : g (.inr (.inl p₂)) < g (.inr (.inr 0)) := by
      fin_cases p₂ <;> [exact ha0_lt; exact ha1_lt]
    have hset_p : extSet = {g (.inr (.inl p₁)), g (.inr (.inl p₂)), g (.inr (.inr 0))} := by
      fin_cases p₁ <;> fin_cases p₂
      · exact absurd rfl hp_ne
      · rfl
      · ext x; simp only [extSet, Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact absurd rfl hp_ne
    have hs_eq' : ({s₁, s₂, s₃} : Finset ℕ) =
        {g (.inr (.inl p₁)), g (.inr (.inl p₂)), g (.inr (.inr 0))} :=
      hs_eq.symm.trans (heq_ext.trans hset_p)
    have htri1 : s₁ = g (.inr (.inl p₁)) ∧ s₂ = g (.inr (.inl p₂)) ∧
        s₃ = g (.inr (.inr 0)) := by
      have hs₃ : s₃ ∈ ({g (.inr (.inl p₁)), g (.inr (.inl p₂)), g (.inr (.inr 0))} : Finset ℕ) :=
        hs_eq' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hc_mem : g (.inr (.inr 0)) ∈ ({s₁, s₂, s₃} : Finset ℕ) :=
        hs_eq'.symm ▸ Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hs₃_eq : s₃ = g (.inr (.inr 0)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs₃ hc_mem
        omega
      have hs₂ : s₂ ∈ ({g (.inr (.inl p₁)), g (.inr (.inl p₂)), g (.inr (.inr 0))} : Finset ℕ) :=
        hs_eq' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hp₂_mem : g (.inr (.inl p₂)) ∈ ({s₁, s₂, s₃} : Finset ℕ) :=
        hs_eq'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hs₂_eq : s₂ = g (.inr (.inl p₂)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs₂ hp₂_mem
        omega
      have hs₁ : s₁ ∈ ({g (.inr (.inl p₁)), g (.inr (.inl p₂)), g (.inr (.inr 0))} : Finset ℕ) :=
        hs_eq' ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁
      exact ⟨by omega, hs₂_eq, hs₃_eq⟩
    have hC4_lt_p₂ : ∀ i : Fin 4, g (.inl i) < g (.inr (.inl p₂)) := by
      intro i
      by_contra hle
      push Not at hle
      have hne_nbr : i + 1 ≠ i - 1 := by fin_cases i <;> decide
      have he1 : g (.inl i) + g (.inl (i + 1)) ∈ cycleFourEdgeSums (fun j ↦ g (.inl j)) := by
        fin_cases i <;> simp only [mem_cycleFourEdgeSums_iff]
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      have he2 : g (.inl i) + g (.inl (i - 1)) ∈ cycleFourEdgeSums (fun j ↦ g (.inl j)) := by
        fin_cases i <;> simp only [mem_cycleFourEdgeSums_iff]
        · exact Or.inr (Or.inr (Or.inr (add_comm _ _)))
        · exact Or.inl (add_comm _ _)
        · exact Or.inr (Or.inl (add_comm _ _))
        · exact Or.inr (Or.inr (Or.inl (add_comm _ _)))
      rw [hs_eq] at he1 he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
      have hpos1 := hg.pos (.inl (i + 1))
      have hpos2 := hg.pos (.inl (i - 1))
      have he1_eq : g (.inl i) + g (.inl (i + 1)) = s₃ := by omega
      have he2_eq : g (.inl i) + g (.inl (i - 1)) = s₃ := by omega
      have heq_v : g (.inl (i + 1)) = g (.inl (i - 1)) := by omega
      exact hne_nbr (Sum.inl.inj (hg.injective heq_v))
    have hP2_adj : (cycleGraph 4 ⊕g (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1)))).Adj
        (.inr (.inl p₁)) (.inr (.inl p₂)) := by
      refine sum_adj_inr.mpr (sum_adj_inl.mpr ?_)
      rw [pathGraph_adj]
      fin_cases p₁ <;> fin_cases p₂ <;> simp_all
    obtain ⟨wP, hwP⟩ := hg.exists_add_eq_of_adj hP2_adj
    have hP2_sum : s₁ + s₂ = s₃ := by
      have hwP_ge : g (.inr (.inl p₂)) < g wP := by
        have := hg.pos (.inr (.inl p₁))
        omega
      rcases wP with i | (p | k)
      · exact absurd (hC4_lt_p₂ i) (not_lt_of_ge hwP_ge.le)
      · have hple : g (.inr (.inl p)) ≤ g (.inr (.inl p₂)) := by
          fin_cases p <;> fin_cases p₁ <;> fin_cases p₂ <;> simp_all
        omega
      · have hk0 : k = 0 := Subsingleton.elim k 0
        subst hk0
        rw [← htri1.1, ← htri1.2.1] at hwP
        exact hwP.trans htri1.2.2.symm
    have hs₂_eq_two : s₂ = 2 * s₁ := by omega
    have hs₃_eq_three : s₃ = 3 * s₁ := by omega
    have hs₂_mem : s₂ ∈ cycleFourEdgeSums (fun i ↦ g (.inl i)) := by
      rw [hs_eq]; simp
    have hfour_step : ∀ (a₁ a₂ a₃ : Fin 4),
        g (.inl a₁) + g (.inl a₂) = s₂ →
        (cycleGraph 4).Adj a₂ a₃ → a₁ ≠ a₃ → False := by
      intro a₁ a₂ a₃ he12 hadj23 hne13
      have he23 : g (.inl a₂) + g (.inl a₃) ∈ cycleFourEdgeSums (fun i ↦ g (.inl i)) := by
        rw [mem_cycleFourEdgeSums_iff]
        rw [cycleGraph_four_adj_decide] at hadj23
        rcases hadj23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inl (add_comm _ _)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl (add_comm _ _))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inl (add_comm _ _)))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inr (add_comm _ _)))
      rw [hs_eq] at he23
      simp only [Finset.mem_insert, Finset.mem_singleton] at he23
      have hne_sums : g (.inl a₂) + g (.inl a₃) ≠ s₂ := fun h ↦
        hne13 (Sum.inl.inj (hg.injective (by omega)))
      rcases he23 with h_s1 | h_s2 | h_s3
      · have hdiff : g (.inl a₃) + g (.inr (.inl p₁)) = g (.inl a₁) := by
          rw [← htri1.1]; omega
        have hbad := hg.adj_of_add_eq
          (by simp : (.inl a₃ : Fin 4 ⊕ Fin 2 ⊕ Fin 1) ≠ .inr (.inl p₁)) hdiff
        simp [sum_adj] at hbad
      · exact absurd h_s2 hne_sums
      · have hdiff : g (.inl a₁) + g (.inr (.inl p₁)) = g (.inl a₃) := by
          rw [← htri1.1]; omega
        have hbad := hg.adj_of_add_eq
          (by simp : (.inl a₁ : Fin 4 ⊕ Fin 2 ⊕ Fin 1) ≠ .inr (.inl p₁)) hdiff
        simp [sum_adj] at hbad
    rw [mem_cycleFourEdgeSums_iff] at hs₂_mem
    rcases hs₂_mem with h01 | h12 | h23 | h30
    · exact hfour_step 0 1 2 h01.symm (by decide) (by decide)
    · exact hfour_step 1 2 3 h12.symm (by decide) (by decide)
    · exact hfour_step 2 3 0 h23.symm (by decide) (by decide)
    · exact hfour_step 3 0 1 h30.symm (by decide) (by decide)

end FourCycleAndEdge

end Papers.arxiv_2301_02178
