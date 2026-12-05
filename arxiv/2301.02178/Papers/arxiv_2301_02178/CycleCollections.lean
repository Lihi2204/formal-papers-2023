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

public import Papers.arxiv_2301_02178.FourCycleRigidity
public import Papers.arxiv_2301_02178.LongCycleSchemes
public import Papers.arxiv_2301_02178.TriangleSchemes

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Cycle Collections and the `2`-Regular Sum-Number Theorem (`arXiv:2301.02178`)

This module completes Section 4 of Henning Fernau and Kshitij Gajjar, *Sum Labelling Graphs of
Maximum Degree Two* (`arXiv:2301.02178`), assembling the `2`-isolate cycle schemes from
`OptimalFourCycles`, `LongCycleSchemes`, and `TriangleSchemes` to classify the sum number of all
finite `2`-regular simple graphs under standard Lean axioms:

- **Optimal `C₅ + C_n` sum labellings (`n ≥ 3`, Section 4.2.1 lines 1012–1025)**: proves that every
  disjoint union `cycleGraph 5 ⊕g cycleGraph n` (`n ≥ 3`) admits a `2`-isolate sum labelling
  satisfying `HasNTAP` (`exists_isSumLabeling_cycleGraph_five_sum_cycleGraph`) and hence has sum
  number `2` (`sumNumber_cycleGraph_five_sum_cycleGraph`).
- **Figures 10 and 11 ( and , lines 1348–1413)**:
  verifies the `C₅ + C₄ + C₃` labelling `c3ChainLabel c5c4SpecialLabel` with isolates `98` and `115`
  and NTAP `10, 18, 26` (`isSumLabeling_fig10_c5_c4_c3`), refutes the `4×`-scaled `3 + 4 = 7`
  collision in the printed Figure 11 labelling of `C₅ + C₃ + C₄` both for the printed vertex
  assignment (`not_isSumLabeling_fig11_c5_c3_c4_typo`) and across all vertex assignments of its
  label set (`not_isSumLabeling_fig11_c5_c3_c4_of_range_eq`), and verifies the repaired strategy
  `c4StepLabel (c3ChainLabel c5OptimalNTAPBaseLabel) 2 3` with isolates `108` and `120`
  (`isSumLabeling_fig11_c5_c3_c4_repaired`).
- **Arbitrary finite cycle collections**: constructs `2`-isolate sum labellings satisfying the
  two-isolate path-extension invariants for every nonempty cycle list `cs ≠ [4]`
  (`exists_isSumLabeling_cycleListGraph_of_ne_four`) and deduces
  `(cycleListGraph cs).sumNumber = 2` (`sumNumber_cycleListGraph_eq_two`).
- **`2`-regular sum-number classification (Section 4.2, line 1256)**: proves that every finite
  nonempty `2`-regular graph `G` satisfies `G.sumNumber = 3` if `G ≃g cycleGraph 4` and
  `G.sumNumber = 2` otherwise (`sumNumber_of_isRegularOfDegree_two`,
  `sumNumber_eq_of_isRegularOfDegree_two`).

## Main declarations

- `Papers.arxiv_2301_02178.exists_isSumLabeling_cycleGraph_five_sum_cycleGraph`,
  `Papers.arxiv_2301_02178.sumNumber_cycleGraph_five_sum_cycleGraph`.
- `Papers.arxiv_2301_02178.isSumLabeling_fig10_c5_c4_c3`,
  `Papers.arxiv_2301_02178.not_isSumLabeling_fig11_c5_c3_c4_typo`,
  `Papers.arxiv_2301_02178.not_isSumLabeling_fig11_c5_c3_c4_of_range_eq`,
  `Papers.arxiv_2301_02178.isSumLabeling_fig11_c5_c3_c4_repaired`.
- `Papers.arxiv_2301_02178.exists_isSumLabeling_cycleListGraph_of_ne_four`,
  `Papers.arxiv_2301_02178.sumNumber_cycleListGraph_eq_two`.
- `Papers.arxiv_2301_02178.sumNumber_of_isRegularOfDegree_two`,
  `Papers.arxiv_2301_02178.sumNumber_eq_of_isRegularOfDegree_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02178`):
- Section 4.2.1 `C₅ + C_n` consequence (lines 1012–1025):
  `exists_isSumLabeling_cycleGraph_five_sum_cycleGraph`,
  `sumNumber_cycleGraph_five_sum_cycleGraph`.
-  and  (Section 4.2.2, lines 1348–1413):
  `isSumLabeling_fig10_c5_c4_c3`, `not_isSumLabeling_fig11_c5_c3_c4_typo`,
  `not_isSumLabeling_fig11_c5_c3_c4_of_range_eq`, `isSumLabeling_fig11_c5_c3_c4_repaired`.
- Section 4.2 arbitrary cycle collections and `2`-regular theorem (line 1256):
  `exists_isSumLabeling_cycleListGraph_of_ne_four`, `sumNumber_cycleListGraph_eq_two`,
  `sumNumber_of_isRegularOfDegree_two`, `sumNumber_eq_of_isRegularOfDegree_two`.

## Formalization Notes

In Figure 11 (, lines 1383–1413 of `arXiv:2301.02178`), the displayed
`C₅ + C₃ + C₄` labelling `(4, 8, 28, 36, 12; 16, 48, 64; 5, 3, 25, 23)` with isolates `(124, 140)`
inherits the `4×`-scaled `12 + 16 = 28` collision from the printed `C₅ + C₃` witness of Lemma 7
(`not_isSumLabeling_fig11_c5_c3_c4_typo`, `not_isSumLabeling_fig11_c5_c3_c4_of_range_eq`).
Starting from the repaired `C₅` base `c5OptimalNTAPBaseLabel` `(1, 4, 2, 6, 5; 8, 11)`, chaining
`c3ChainLabel` and `c4StepLabel _ 2 3` yields the valid `2`-isolate NTAP sum labelling
`(4, 16, 8, 24, 20; 32, 44, 76; 5, 3, 17, 15)` with isolates `(108, 120)`
(`isSumLabeling_fig11_c5_c3_c4_repaired`).
-/

public section

open SimpleGraph PaperLib.SimpleGraph
open scoped Finset

namespace Papers.arxiv_2301_02178

/-! ### Internal Helpers -/

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, hn⟩ => absurd hn (by omega)

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨_ + 3, hn⟩ => absurd hn (by omega)

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨_ + 4, hn⟩ => absurd hn (by omega)

private lemma fin5_cases {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4
  | ⟨_ + 5, hn⟩ => absurd hn (by omega)

private def NoThreeAdj {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ u v₁ v₂ v₃ : W, H.Adj u v₁ → H.Adj u v₂ → H.Adj u v₃ →
    v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ → False

private lemma noThreeAdj_bot {W : Type*} : NoThreeAdj (⊥ : SimpleGraph W) :=
  fun _ _ _ _ h _ _ _ _ _ ↦ h

private lemma noThreeAdj_sum {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (hG : NoThreeAdj G) (hH : NoThreeAdj H) : NoThreeAdj (G ⊕g H) := by
  rintro (u | w) (v₁ | w₁) (v₂ | w₂) (v₃ | w₃) h1 h2 h3 h12 h13 h23
  · exact hG u v₁ v₂ v₃ (sum_adj_inl.mp h1) (sum_adj_inl.mp h2) (sum_adj_inl.mp h3)
      (fun h ↦ h12 (congrArg Sum.inl h)) (fun h ↦ h13 (congrArg Sum.inl h))
      (fun h ↦ h23 (congrArg Sum.inl h))
  all_goals simp only [sum_adj] at h1 h2 h3
  exact hH w w₁ w₂ w₃ h1 h2 h3 (fun h ↦ h12 (congrArg Sum.inr h))
    (fun h ↦ h13 (congrArg Sum.inr h)) (fun h ↦ h23 (congrArg Sum.inr h))

private lemma noThreeAdj_cycleGraph {n : ℕ} (hn : 3 ≤ n) : NoThreeAdj (cycleGraph n) := by
  intro u v₁ v₂ v₃ h1 h2 h3 h12 h13 h23
  rw [cycleGraph_adj_iff_val hn] at h1 h2 h3
  have := Fin.val_ne_of_ne h12; have := Fin.val_ne_of_ne h13; have := Fin.val_ne_of_ne h23
  omega

/-! ### 1. Sum Number and NTAP Labellings of `C₅ + C_n` (`n ≥ 3`) -/

section C5PlusCycle

/-- For every `n ≥ 3`, `(cycleGraph 5 ⊕g cycleGraph n) ⊕g ⊥₂` admits a `2`-isolate sum labelling
whose label set satisfies `HasNTAP`. -/
theorem exists_isSumLabeling_cycleGraph_five_sum_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ∃ f : (Fin 5 ⊕ Fin n) ⊕ Fin 2 → ℕ,
      IsSumLabeling ((cycleGraph 5 ⊕g cycleGraph n) ⊕g (⊥ : SimpleGraph (Fin 2))) f ∧
      HasNTAP (Set.range f) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · exact ⟨_, isSumLabeling_c5_sum_c3_repaired.1, isSumLabeling_c5_sum_c3_repaired.2⟩
  · rcases eq_or_lt_of_le (show 4 ≤ n from hn4) with rfl | hn5
    · exact ⟨c5c4SpecialLabel, isSumLabeling_c5c4SpecialLabel,
        c5c4SpecialLabel_invariants.2.2.2.2⟩
    · have hb_is := isSumLabeling_c5OptimalNTAPBaseLabel.1
      obtain ⟨hb_max0, hb_lt, _, _, hb_ntap⟩ := c5OptimalNTAPBaseLabel_invariants
      exact ⟨fibCycleChainLabel c5OptimalNTAPBaseLabel n,
        (isSumLabeling_fibCycleChainLabel hb_is hb_max0 hb_lt hn5).1,
        fibCycleChainLabel_hasNTAP hb_is hb_max0 hb_lt hn5 hb_ntap⟩

/-- For every `n ≥ 3`, `(cycleGraph 5 ⊕g cycleGraph n).sumNumber = 2`. -/
theorem sumNumber_cycleGraph_five_sum_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    sumNumber (cycleGraph 5 ⊕g cycleGraph n) = 2 := by
  obtain ⟨f, hf, _⟩ := exists_isSumLabeling_cycleGraph_five_sum_cycleGraph hn
  let iso : cycleListGraph [5, n] ≃g (cycleGraph 5 ⊕g cycleGraph n) :=
    ({ toEquiv := Equiv.refl _
       map_rel_iff' := fun {a b} ↦ cycleListGraph_cons_adj a b } :
      cycleListGraph [5, n] ≃g (cycleGraph 5 ⊕g cycleListGraph [n])).trans
      (Iso.sumCongr Iso.refl (cycleListGraphSingletonIso n))
  have hge : 2 ≤ sumNumber (cycleListGraph [5, n]) :=
    two_le_sumNumber_cycleListGraph (by simp) (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> omega)
  exact le_antisymm (sumNumber_le_of_isSumLabeling hf) ((Iso.sumNumber_eq iso) ▸ hge)

end C5PlusCycle

/-! ### 2. `C₅ + C₄ + C₃` and `C₅ + C₃ + C₄` Strategy Comparison -/

section StrategyComparison

/-- Applying `c3ChainLabel` to `c5c4SpecialLabel` yields the valid `2`-isolate sum labelling
`(2, 4, 6, 10, 16; 1, 9, 18, 26; 27, 44, 71)` of
`((cycleGraph 5 ⊕g cycleGraph 4) ⊕g cycleGraph 3) ⊕g ⊥₂` with isolates `98` and `115` and the
non-trivial arithmetic progression `10, 18, 26` of step `8` absent from the range. -/
theorem isSumLabeling_fig10_c5_c4_c3 :
    IsSumLabeling (((cycleGraph 5 ⊕g cycleGraph 4) ⊕g cycleGraph 3) ⊕g
      (⊥ : SimpleGraph (Fin 2))) (c3ChainLabel c5c4SpecialLabel) ∧
    c3ChainLabel c5c4SpecialLabel =
      Sum.elim
        (Sum.elim (Sum.elim ![2, 4, 6, 10, 16] ![1, 9, 18, 26]) ![27, 44, 71])
        ![98, 115] ∧
    c3ChainLabel c5c4SpecialLabel (.inr 0) = 98 ∧
    c3ChainLabel c5c4SpecialLabel (.inr 1) = 115 ∧
    10 ∈ Set.range (c3ChainLabel c5c4SpecialLabel) ∧
    18 ∈ Set.range (c3ChainLabel c5c4SpecialLabel) ∧
    26 ∈ Set.range (c3ChainLabel c5c4SpecialLabel) ∧
    8 ∉ Set.range (c3ChainLabel c5c4SpecialLabel) ∧
    HasNTAP (Set.range (c3ChainLabel c5c4SpecialLabel)) := by
  have hb_is := isSumLabeling_c5c4SpecialLabel
  obtain ⟨hb_max0, hb_lt, hb_diff, hb_ne2, hb_ntap⟩ := c5c4SpecialLabel_invariants
  have hstep := isSumLabeling_c3ChainLabel hb_is hb_max0 hb_lt hb_diff hb_ne2
  have hntap := c3ChainLabel_hasNTAP hb_is hb_max0 hb_lt hb_ntap
  have h8not : 8 ∉ Set.range (c3ChainLabel c5c4SpecialLabel) := by
    rintro ⟨((u | v) | w) | r, h⟩
    · induction u using fin5_cases <;> exact absurd h (by decide)
    · induction v using fin4_cases <;> exact absurd h (by decide)
    · induction w using fin3_cases <;> exact absurd h (by decide)
    · induction r using fin2_cases <;> exact absurd h (by decide)
  refine ⟨hstep.1, ?_, rfl, rfl, ⟨.inl (.inl (.inl 3)), rfl⟩, ⟨.inl (.inl (.inr 2)), rfl⟩,
    ⟨.inl (.inl (.inr 3)), rfl⟩, h8not, hntap⟩
  ext (((u | v) | w) | r)
  · induction u using fin5_cases <;> rfl
  · induction v using fin4_cases <;> rfl
  · induction w using fin3_cases <;> rfl
  · induction r using fin2_cases <;> rfl

/-- The vertex assignment `(4, 8, 28, 36, 12; 16, 48, 64; 5, 3, 25, 23)` with isolates `(124, 140)`
fails `IsSumLabeling` on `((cycleGraph 5 ⊕g cycleGraph 3) ⊕g cycleGraph 4) ⊕g ⊥₂` because
`12 + 16 = 28` forces a cross-edge between `cycleGraph 5` and `cycleGraph 3`. -/
theorem not_isSumLabeling_fig11_c5_c3_c4_typo :
    ¬ IsSumLabeling (((cycleGraph 5 ⊕g cycleGraph 3) ⊕g cycleGraph 4) ⊕g
        (⊥ : SimpleGraph (Fin 2)))
      (Sum.elim
        (Sum.elim (Sum.elim ![4, 8, 28, 36, 12] ![16, 48, 64]) ![5, 3, 25, 23])
        ![124, 140]) := by
  intro hf
  have hadj := hf.adj_of_add_eq (u := .inl (.inl (.inl 4))) (v := .inl (.inl (.inr 0)))
    (w := .inl (.inl (.inl 2))) (by simp) (by decide)
  simp [sum_adj] at hadj

/-- No vertex assignment with label set `{4, 8, 28, 36, 12, 16, 48, 64, 5, 3, 25, 23, 124, 140}` is
a sum labelling of `((cycleGraph 5 ⊕g cycleGraph 3) ⊕g cycleGraph 4) ⊕g ⊥₂`, since the vertex
labelled `12` would be adjacent to the three distinct vertices labelled `4`, `16`, and `36`. -/
theorem not_isSumLabeling_fig11_c5_c3_c4_of_range_eq
    (f : (((Fin 5 ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) → ℕ)
    (hrange : Set.range f = {4, 8, 28, 36, 12, 16, 48, 64, 5, 3, 25, 23, 124, 140}) :
    ¬ IsSumLabeling (((cycleGraph 5 ⊕g cycleGraph 3) ⊕g cycleGraph 4) ⊕g
        (⊥ : SimpleGraph (Fin 2))) f := by
  intro hf
  have hsub : ({4, 12, 16, 28, 36, 48} : Set ℕ) ⊆ Set.range f := by
    rw [hrange]
    intro m hm
    simp at hm ⊢
    omega
  obtain ⟨x4, hx4⟩ := hsub (by simp : (4 : ℕ) ∈ {4, 12, 16, 28, 36, 48})
  obtain ⟨x12, hx12⟩ := hsub (by simp : (12 : ℕ) ∈ {4, 12, 16, 28, 36, 48})
  obtain ⟨x16, hx16⟩ := hsub (by simp : (16 : ℕ) ∈ {4, 12, 16, 28, 36, 48})
  obtain ⟨x28, hx28⟩ := hsub (by simp : (28 : ℕ) ∈ {4, 12, 16, 28, 36, 48})
  obtain ⟨x36, hx36⟩ := hsub (by simp : (36 : ℕ) ∈ {4, 12, 16, 28, 36, 48})
  obtain ⟨x48, hx48⟩ := hsub (by simp : (48 : ℕ) ∈ {4, 12, 16, 28, 36, 48})
  have hno3 : NoThreeAdj
      (((cycleGraph 5 ⊕g cycleGraph 3) ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2))) :=
    noThreeAdj_sum (noThreeAdj_sum (noThreeAdj_sum (noThreeAdj_cycleGraph (by decide))
      (noThreeAdj_cycleGraph (by decide))) (noThreeAdj_cycleGraph (by decide))) noThreeAdj_bot
  exact hno3 x12 x4 x16 x36
    (hf.adj_of_add_eq (w := x16) (fun h ↦ by have := congrArg f h; omega) (by omega))
    (hf.adj_of_add_eq (w := x28) (fun h ↦ by have := congrArg f h; omega) (by omega))
    (hf.adj_of_add_eq (w := x48) (fun h ↦ by have := congrArg f h; omega) (by omega))
    (fun h ↦ by have := congrArg f h; omega)
    (fun h ↦ by have := congrArg f h; omega)
    (fun h ↦ by have := congrArg f h; omega)

/-- Chaining `c3ChainLabel` and `c4StepLabel _ 2 3` from `c5OptimalNTAPBaseLabel` yields the valid
`2`-isolate sum labelling `(4, 16, 8, 24, 20; 32, 44, 76; 5, 3, 17, 15)` of
`((cycleGraph 5 ⊕g cycleGraph 3) ⊕g cycleGraph 4) ⊕g ⊥₂` satisfying `HasNTAP` with isolates `108`
and `120`. -/
theorem isSumLabeling_fig11_c5_c3_c4_repaired :
    IsSumLabeling (((cycleGraph 5 ⊕g cycleGraph 3) ⊕g cycleGraph 4) ⊕g
      (⊥ : SimpleGraph (Fin 2)))
      (c4StepLabel (c3ChainLabel c5OptimalNTAPBaseLabel) 2 3) ∧
    HasNTAP (Set.range (c4StepLabel (c3ChainLabel c5OptimalNTAPBaseLabel) 2 3)) ∧
    c4StepLabel (c3ChainLabel c5OptimalNTAPBaseLabel) 2 3 =
      Sum.elim
        (Sum.elim (Sum.elim ![4, 16, 8, 24, 20] ![32, 44, 76]) ![5, 3, 17, 15])
        ![108, 120] ∧
    c4StepLabel (c3ChainLabel c5OptimalNTAPBaseLabel) 2 3 (.inr 0) = 108 ∧
    c4StepLabel (c3ChainLabel c5OptimalNTAPBaseLabel) 2 3 (.inr 1) = 120 := by
  have hb_is := isSumLabeling_c5OptimalNTAPBaseLabel.1
  obtain ⟨hb_max0, hb_lt, hb_diff, hb_ne2, _⟩ := c5OptimalNTAPBaseLabel_invariants
  have hc3 := (isSumLabeling_c3ChainLabel hb_is hb_max0 hb_lt hb_diff hb_ne2).1
  have h3not : 3 ∉ Set.range (c3ChainLabel c5OptimalNTAPBaseLabel) := by
    rintro ⟨(u | v) | r, h⟩
    · induction u using fin5_cases <;> exact absurd h (by decide)
    · induction v using fin3_cases <;> exact absurd h (by decide)
    · induction r using fin2_cases <;> exact absurd h (by decide)
  have hc4 := isSumLabeling_c4Step hc3 (x := 2) (d := 3) (by decide)
    ⟨.inl (.inl 2), rfl⟩ ⟨.inl (.inl 4), rfl⟩ ⟨.inl (.inr 0), rfl⟩ h3not
  refine ⟨hc4.1, hc4.2, ?_, rfl, rfl⟩
  ext (((u | v) | w) | r)
  · induction u using fin5_cases <;> rfl
  · induction v using fin3_cases <;> rfl
  · induction w using fin4_cases <;> rfl
  · induction r using fin2_cases <;> rfl

end StrategyComparison

/-! ### 3. Arbitrary Finite Cycle Collections (`cs ≠ [4]`) -/

section CycleCollection

private lemma transport_sum_bot_two_full {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {f : V₂ ⊕ Fin 2 → ℕ} (hf : IsSumLabeling (G₂ ⊕g (⊥ : SimpleGraph (Fin 2))) f) :
    let f' := f ∘ (Iso.sumCongr e (Iso.refl (G := (⊥ : SimpleGraph (Fin 2)))))
    IsSumLabeling (G₁ ⊕g (⊥ : SimpleGraph (Fin 2))) f' ∧
    ((∀ v : V₂, f (.inl v) < f (.inr 0)) → ∀ v : V₁, f' (.inl v) < f' (.inr 0)) ∧
    ((∀ v : V₂, f (.inl v) < f (.inr 1)) → ∀ v : V₁, f' (.inl v) < f' (.inr 1)) ∧
    (f (.inr 0) < f (.inr 1) → f' (.inr 0) < f' (.inr 1)) ∧
    (f (.inr 1) - f (.inr 0) ∉ Set.range (f ∘ Sum.inl) →
      f' (.inr 1) - f' (.inr 0) ∉ Set.range (f' ∘ Sum.inl)) ∧
    (f (.inr 1) ≠ 2 * f (.inr 0) → f' (.inr 1) ≠ 2 * f' (.inr 0)) ∧
    (HasNTAP (Set.range f) → HasNTAP (Set.range f')) ∧
    ((∀ u v : V₂, u ≠ v → f (.inr 0) + f (.inr 1) ≠ f (.inl u) + f (.inl v)) →
      ∀ u v : V₁, u ≠ v → f' (.inr 0) + f' (.inr 1) ≠ f' (.inl u) + f' (.inl v)) := by
  refine ⟨(Iso.isSumLabeling_comp_iff (Iso.sumCongr e Iso.refl)).mpr hf,
    fun h v ↦ h (e v), fun h v ↦ h (e v), fun h ↦ h,
    fun h ⟨v, hv⟩ ↦ h ⟨e v, hv⟩, fun h ↦ h, fun h ↦ ?_,
    fun h u v huv ↦ h (e u) (e v) (e.injective.ne huv)⟩
  have hr : Set.range (f ∘ Iso.sumCongr e (Iso.refl (G := (⊥ : SimpleGraph (Fin 2))))) =
      Set.range f := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(Iso.sumCongr e Iso.refl).symm x,
        congrArg f ((Iso.sumCongr e Iso.refl).apply_symm_apply x)⟩
  exact hr ▸ h

private lemma extend_by_long_cycles {V : Type*} {G : SimpleGraph V} {f : V ⊕ Fin 2 → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    (hmax0 : ∀ v : V, f (.inl v) < f (.inr 0)) (hlt : f (.inr 0) < f (.inr 1))
    (hdiff : f (.inr 1) - f (.inr 0) ∉ Set.range (f ∘ Sum.inl))
    (hne2 : f (.inr 1) ≠ 2 * f (.inr 0)) (hntap : HasNTAP (Set.range f))
    (ls : List ℕ) (hls : ∀ n ∈ ls, 5 ≤ n) :
    ∃ g : (V ⊕ CycleListVert ls) ⊕ Fin 2 → ℕ,
      IsSumLabeling ((G ⊕g cycleListGraph ls) ⊕g (⊥ : SimpleGraph (Fin 2))) g ∧
      (∀ w : V ⊕ CycleListVert ls, g (.inl w) < g (.inr 0)) ∧
      g (.inr 0) < g (.inr 1) ∧
      g (.inr 1) - g (.inr 0) ∉ Set.range (g ∘ Sum.inl) ∧
      g (.inr 1) ≠ 2 * g (.inr 0) ∧ HasNTAP (Set.range g) := by
  induction ls generalizing V G with
  | nil =>
    let iso : (G ⊕g cycleListGraph []) ≃g G :=
      ⟨Equiv.sumEmpty V Empty,
        by rintro (u | e) (v | e') <;> first | exact e.elim | exact e'.elim | exact Iff.rfl⟩
    obtain ⟨his, hlt0', _, h01', hdiff', hne2', hntap', _⟩ := transport_sum_bot_two_full iso hf
    exact ⟨_, his, hlt0' hmax0, h01' hlt, hdiff' hdiff, hne2' hne2, hntap' hntap⟩
  | cons n ls ih =>
    have hn : 5 ≤ n := hls n (by simp)
    have hstep := isSumLabeling_fibCycleChainLabel hf hmax0 hlt hn
    have hntap1 := fibCycleChainLabel_hasNTAP hf hmax0 hlt hn hntap
    obtain ⟨g, hg, hg0, hg01, hgdiff, hgne2, hgntap⟩ :=
      ih hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 hstep.2.2.2.2 hntap1
        (fun m hm ↦ hls m (by simp [hm]))
    let iso : (G ⊕g cycleListGraph (n :: ls)) ≃g ((G ⊕g cycleGraph n) ⊕g cycleListGraph ls) :=
      Iso.sumAssoc.symm
    obtain ⟨his, hlt0', _, h01', hdiff', hne2', hntap', _⟩ := transport_sum_bot_two_full iso hg
    exact ⟨_, his, hlt0' hg0, h01' hg01, hdiff' hgdiff, hne2' hgne2, hntap' hgntap⟩

private lemma extend_by_long_cycles_simple {V : Type*} {G : SimpleGraph V} {f : V ⊕ Fin 2 → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    (hmax0 : ∀ v : V, f (.inl v) < f (.inr 0)) (hlt : f (.inr 0) < f (.inr 1))
    (ls : List ℕ) (hls : ∀ n ∈ ls, 5 ≤ n) :
    ∃ g : (V ⊕ CycleListVert ls) ⊕ Fin 2 → ℕ,
      IsSumLabeling ((G ⊕g cycleListGraph ls) ⊕g (⊥ : SimpleGraph (Fin 2))) g ∧
      (∀ w : V ⊕ CycleListVert ls, g (.inl w) < g (.inr 0)) ∧ g (.inr 0) < g (.inr 1) := by
  induction ls generalizing V G with
  | nil =>
    let iso : (G ⊕g cycleListGraph []) ≃g G :=
      ⟨Equiv.sumEmpty V Empty,
        by rintro (u | e) (v | e') <;> first | exact e.elim | exact e'.elim | exact Iff.rfl⟩
    obtain ⟨his, hlt0', _, h01', _⟩ := transport_sum_bot_two_full iso hf
    exact ⟨_, his, hlt0' hmax0, h01' hlt⟩
  | cons n ls ih =>
    have hn : 5 ≤ n := hls n (by simp)
    have hstep := isSumLabeling_fibCycleChainLabel hf hmax0 hlt hn
    obtain ⟨g, hg, hg0, hg01⟩ := ih hstep.1 hstep.2.1 hstep.2.2.1 (fun m hm ↦ hls m (by simp [hm]))
    let iso : (G ⊕g cycleListGraph (n :: ls)) ≃g ((G ⊕g cycleGraph n) ⊕g cycleListGraph ls) :=
      Iso.sumAssoc.symm
    obtain ⟨his, hlt0', _, h01', _⟩ := transport_sum_bot_two_full iso hg
    exact ⟨_, his, hlt0' hg0, h01' hg01⟩

private lemma extend_by_triangles {V : Type*} {G : SimpleGraph V} {f : V ⊕ Fin 2 → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    (hmax0 : ∀ v : V, f (.inl v) < f (.inr 0)) (hlt : f (.inr 0) < f (.inr 1))
    (hdiff : f (.inr 1) - f (.inr 0) ∉ Set.range (f ∘ Sum.inl))
    (hne2 : f (.inr 1) ≠ 2 * f (.inr 0)) (hntap : HasNTAP (Set.range f)) (k : ℕ) :
    ∃ g : (V ⊕ CycleListVert (List.replicate k 3)) ⊕ Fin 2 → ℕ,
      IsSumLabeling ((G ⊕g cycleListGraph (List.replicate k 3)) ⊕g (⊥ : SimpleGraph (Fin 2))) g ∧
      (∀ w : V ⊕ CycleListVert (List.replicate k 3), g (.inl w) < g (.inr 1)) ∧
      g (.inr 0) < g (.inr 1) ∧
      (∀ u v : V ⊕ CycleListVert (List.replicate k 3), u ≠ v →
        g (.inr 0) + g (.inr 1) ≠ g (.inl u) + g (.inl v)) ∧
      HasNTAP (Set.range g) := by
  induction k generalizing V G with
  | zero =>
    let iso : (G ⊕g cycleListGraph (List.replicate 0 3)) ≃g G :=
      ⟨Equiv.sumEmpty V Empty,
        by rintro (u | e) (v | e') <;> first | exact e.elim | exact e'.elim | exact Iff.rfl⟩
    obtain ⟨his, _, hlt1', h01', _, _, hntap', hno'⟩ := transport_sum_bot_two_full iso hf
    refine ⟨_, his, hlt1' (fun v ↦ (hmax0 v).trans hlt), h01' hlt, hno' ?_, hntap' hntap⟩
    intro u v _ heq
    have := hmax0 u; have := hmax0 v; omega
  | succ k ih =>
    have hstep := isSumLabeling_c3ChainLabel hf hmax0 hlt hdiff hne2
    have hntap1 := c3ChainLabel_hasNTAP hf hmax0 hlt hntap
    obtain ⟨g, hg, hg1, hg01, hgno, hgntap⟩ :=
      ih hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 hstep.2.2.2.2 hntap1
    let iso : (G ⊕g cycleListGraph (List.replicate (k + 1) 3)) ≃g
        ((G ⊕g cycleGraph 3) ⊕g cycleListGraph (List.replicate k 3)) :=
      Iso.sumAssoc.symm
    obtain ⟨his, _, hlt1', h01', _, _, hntap', hno'⟩ := transport_sum_bot_two_full iso hg
    exact ⟨_, his, hlt1' hg1, h01' hg01, hno' hgno, hntap' hgntap⟩

private lemma extend_by_c4s {V : Type*} {G : SimpleGraph V} {f : V ⊕ Fin 2 → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    (hmax : ∀ v : V, f (.inl v) < f (.inr 1)) (hlt : f (.inr 0) < f (.inr 1))
    (hno : ∀ u v : V, u ≠ v → f (.inr 0) + f (.inr 1) ≠ f (.inl u) + f (.inl v))
    (hntap : HasNTAP (Set.range f)) (k : ℕ) :
    ∃ g : (V ⊕ CycleListVert (List.replicate k 4)) ⊕ Fin 2 → ℕ,
      IsSumLabeling ((G ⊕g cycleListGraph (List.replicate k 4)) ⊕g (⊥ : SimpleGraph (Fin 2))) g ∧
      (∀ w : V ⊕ CycleListVert (List.replicate k 4), g (.inl w) < g (.inr 1)) ∧
      g (.inr 0) < g (.inr 1) ∧
      (∀ u v : V ⊕ CycleListVert (List.replicate k 4), u ≠ v →
        g (.inr 0) + g (.inr 1) ≠ g (.inl u) + g (.inl v)) := by
  induction k generalizing V G with
  | zero =>
    let iso : (G ⊕g cycleListGraph (List.replicate 0 4)) ≃g G :=
      ⟨Equiv.sumEmpty V Empty,
        by rintro (u | e) (v | e') <;> first | exact e.elim | exact e'.elim | exact Iff.rfl⟩
    obtain ⟨his, _, hlt1', h01', _, _, _, hno'⟩ := transport_sum_bot_two_full iso hf
    exact ⟨_, his, hlt1' hmax, h01' hlt, hno' hno⟩
  | succ k ih =>
    obtain ⟨x, d, hd, hx, hxd, hx2d, hdnot⟩ := hntap
    have hstep := isSumLabeling_c4Step hf hd hx hxd hx2d hdnot
    have hinv := c4StepLabel_invariants hf hx hx2d hmax hlt hno
    obtain ⟨g, hg, hg1, hg01, hgno⟩ := ih hstep.1 hinv.1 hinv.2.1 hinv.2.2 hstep.2
    let iso : (G ⊕g cycleListGraph (List.replicate (k + 1) 4)) ≃g
        ((G ⊕g cycleGraph 4) ⊕g cycleListGraph (List.replicate k 4)) :=
      Iso.sumAssoc.symm
    obtain ⟨his, _, hlt1', h01', _, _, _, hno'⟩ := transport_sum_bot_two_full iso hg
    exact ⟨_, his, hlt1' hg1, h01' hg01, hno' hgno⟩

private lemma count_filter_eq (p : ℕ → Bool) (cs : List ℕ) (a : ℕ) :
    (cs.filter p).count a = if p a then cs.count a else 0 := by
  induction cs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.filter_cons]
    by_cases hb : p b = true <;> by_cases hba : b = a <;> by_cases ha : p a = true
    all_goals simp_all

private lemma list_perm_cycle_split {cs : List ℕ} (hcs : ∀ n ∈ cs, 3 ≤ n) :
    cs.Perm (cs.filter (fun n ↦ decide (6 ≤ n)) ++ cs.filter (· == 5) ++
      cs.filter (· == 3) ++ cs.filter (· == 4)) := by
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, count_filter_eq]
  by_cases ha : a ∈ cs
  · have h3 : 3 ≤ a := hcs a ha
    have hcases : (6 ≤ a) ∨ a = 5 ∨ a = 3 ∨ a = 4 := by omega
    rcases hcases with h6 | rfl | rfl | rfl
    · have h1 : decide (6 ≤ a) = true := decide_eq_true h6
      have h2 : (a == 5) = false := beq_false_of_ne (by omega)
      have h3' : (a == 3) = false := beq_false_of_ne (by omega)
      have h4 : (a == 4) = false := beq_false_of_ne (by omega)
      simp [h1, h2, h3', h4]
    · simp
    · simp
    · simp
  · have hc : cs.count a = 0 := List.count_eq_zero.mpr ha
    split_ifs <;> simp [hc]

private lemma filter_eq_replicate (cs : List ℕ) (m : ℕ) :
    cs.filter (· == m) = List.replicate (cs.filter (· == m)).length m := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun x hx ↦ ?_⟩
  rw [List.mem_filter] at hx
  exact beq_iff_eq.mp hx.2

/-- Every nonempty finite disjoint union of cycles `cycleListGraph cs` (`∀ n ∈ cs, 3 ≤ n`) not
equal to `[4]` admits a `2`-isolate sum labelling whose larger isolate strictly dominates all
cycle-vertex labels and whose isolate sum avoids all pairwise sums of distinct cycle vertices. -/
theorem exists_isSumLabeling_cycleListGraph_of_ne_four {cs : List ℕ} (hne : cs ≠ [])
    (hne4 : cs ≠ [4]) (hcs : ∀ n ∈ cs, 3 ≤ n) :
    ∃ f : CycleListVert cs ⊕ Fin 2 → ℕ,
      IsSumLabeling (cycleListGraph cs ⊕g (⊥ : SimpleGraph (Fin 2))) f ∧
      (∀ v : CycleListVert cs, f (.inl v) < f (.inr 1)) ∧
      f (.inr 0) < f (.inr 1) ∧
      (∀ u v : CycleListVert cs, u ≠ v →
        f (.inr 0) + f (.inr 1) ≠ f (.inl u) + f (.inl v)) := by
  let longs := cs.filter (fun n ↦ decide (6 ≤ n))
  let c5s := cs.filter (· == 5)
  let c3s := cs.filter (· == 3)
  let c4s := cs.filter (· == 4)
  have hperm : cs.Perm (longs ++ c5s ++ c3s ++ c4s) := list_perm_cycle_split hcs
  have hc5_ge : ∀ m ∈ c5s, 5 ≤ m := fun m hm ↦ by
    have := beq_iff_eq.mp (List.mem_filter.mp hm).2; omega
  have hc3_rep : c3s = List.replicate c3s.length 3 := filter_eq_replicate cs 3
  have hc4_rep : c4s = List.replicate c4s.length 4 := filter_eq_replicate cs 4
  have hlong_ge : ∀ m ∈ longs, 6 ≤ m := fun m hm ↦ decide_eq_true_eq.mp (List.mem_filter.mp hm).2
  have hfrom_split : ∀ {cs' : List ℕ}, cs.Perm cs' →
      (∃ f : CycleListVert cs' ⊕ Fin 2 → ℕ,
        IsSumLabeling (cycleListGraph cs' ⊕g (⊥ : SimpleGraph (Fin 2))) f ∧
        (∀ v : CycleListVert cs', f (.inl v) < f (.inr 1)) ∧ f (.inr 0) < f (.inr 1) ∧
        (∀ u v : CycleListVert cs', u ≠ v →
          f (.inr 0) + f (.inr 1) ≠ f (.inl u) + f (.inl v))) →
      ∃ f : CycleListVert cs ⊕ Fin 2 → ℕ,
        IsSumLabeling (cycleListGraph cs ⊕g (⊥ : SimpleGraph (Fin 2))) f ∧
        (∀ v : CycleListVert cs, f (.inl v) < f (.inr 1)) ∧ f (.inr 0) < f (.inr 1) ∧
        (∀ u v : CycleListVert cs, u ≠ v →
          f (.inr 0) + f (.inr 1) ≠ f (.inl u) + f (.inl v)) := by
    intro cs' hp ⟨f', hf', hm1, h01, hno⟩
    obtain ⟨iso⟩ := cycleListGraph_iso_of_perm hp
    obtain ⟨his, _, hlt1, hlt01, _, _, _, hno'⟩ := transport_sum_bot_two_full iso hf'
    exact ⟨_, his, hlt1 hm1, hlt01 h01, hno' hno⟩
  rcases hlong_cases : longs with _ | ⟨n₀, longs'⟩
  · rcases hc3_cases : c3s with _ | ⟨a₃, c3s'⟩
    · rcases hc5_cases : c5s with _ | ⟨a₅, c5s'⟩
      · have hperm4 : cs.Perm (List.replicate c4s.length 4) := by
          have hp := hperm
          rw [hlong_cases, hc5_cases, hc3_cases, hc4_rep] at hp
          simpa only [List.nil_append] using hp
        have hlen4 : 2 ≤ c4s.length := by
          rcases Nat.lt_trichotomy c4s.length 1 with h0 | h1 | h2
          · have hlen0 : cs.length = 0 := by
              have hlen := hperm4.length_eq
              have hc40 : c4s.length = 0 := by omega
              simpa [hc40] using hlen
            exact absurd (List.length_eq_zero_iff.mp hlen0) hne
          · have h1' : cs.Perm [4] := by simpa [h1] using hperm4
            exact absurd (List.perm_singleton.mp h1') hne4
          · exact h2
        obtain ⟨f, hf, _, hm1, h01, hno, _⟩ :=
          exists_isSumLabeling_cycleListGraph_four_replicate hlen4
        exact hfrom_split hperm4 ⟨f, hf, hm1, h01, hno⟩
      · have ha₅_mem : a₅ ∈ c5s := by rw [hc5_cases]; simp
        have ha₅ : a₅ = 5 := beq_iff_eq.mp (List.mem_filter.mp ha₅_mem).2
        subst ha₅
        rcases hc4_cases : c4s with _ | ⟨a₄, c4s'⟩
        · have hperm5 : cs.Perm (5 :: c5s') := by
            have hp := hperm
            rw [hlong_cases, hc3_cases, hc4_cases, hc5_cases] at hp
            simpa only [List.nil_append, List.append_nil] using hp
          obtain ⟨hval, hlt0, h01⟩ := isSumLabeling_c5FibBaseLabel
          obtain ⟨his0, hlt0', _, h01', _⟩ :=
            transport_sum_bot_two_full (cycleListGraphSingletonIso 5) hval
          have hc5s' : ∀ m ∈ c5s', 5 ≤ m := fun m hm ↦ hc5_ge m (by rw [hc5_cases]; simp [hm])
          obtain ⟨g, hg, hg0, hg01⟩ :=
            extend_by_long_cycles_simple his0 (hlt0' hlt0) (h01' h01) c5s' hc5s'
          let iso : cycleListGraph (5 :: c5s') ≃g (cycleListGraph [5] ⊕g cycleListGraph c5s') :=
            cycleListGraphAppendIso [5] c5s'
          obtain ⟨his', hlt0'', _, h01'', _⟩ := transport_sum_bot_two_full iso hg
          refine hfrom_split hperm5 ⟨_, his', fun v ↦ (hlt0'' hg0 v).trans (h01'' hg01), h01'' hg01,
            fun u v _ h ↦ ?_⟩
          have h1 := hlt0'' hg0 u; have h2 := (hlt0'' hg0 v).trans (h01'' hg01); omega
        · have ha₄_mem : a₄ ∈ c4s := by rw [hc4_cases]; simp
          have ha₄ : a₄ = 4 := beq_iff_eq.mp (List.mem_filter.mp ha₄_mem).2
          subst ha₄
          have hperm_split : cs.Perm ([5, 4] ++ c5s' ++ List.replicate c4s'.length 4) := by
            have hrep4 : c4s' = List.replicate c4s'.length 4 := by
              have hc4m : ∀ x ∈ c4s', x = 4 := fun x hx ↦ by
                have hx' : x ∈ c4s := by rw [hc4_cases]; simp [hx]
                exact beq_iff_eq.mp (List.mem_filter.mp hx').2
              exact List.eq_replicate_iff.mpr ⟨rfl, hc4m⟩
            have hp0 : cs.Perm ((5 :: c5s') ++ (4 :: c4s')) := by
              have hp := hperm
              rw [hlong_cases, hc3_cases, hc5_cases, hc4_cases] at hp
              simpa only [List.nil_append, List.append_nil] using hp
            refine hp0.trans ?_
            have hp1 : ((5 :: c5s') ++ (4 :: c4s')).Perm ([5, 4] ++ c5s' ++ c4s') := by
              simpa only [List.cons_append, List.nil_append, List.append_assoc] using
                (List.Perm.cons 5 (List.perm_middle (a := 4) (l₁ := c5s') (l₂ := c4s')))
            exact hrep4 ▸ hp1
          obtain ⟨hlt0, h01, hdiff, hne2, hntap⟩ := c5c4SpecialLabel_invariants
          have hc5s' : ∀ m ∈ c5s', 5 ≤ m := fun m hm ↦ hc5_ge m (by rw [hc5_cases]; simp [hm])
          obtain ⟨g1, hg1, hg1_0, hg1_01, hg1_diff, hg1_ne2, hg1_ntap⟩ :=
            extend_by_long_cycles isSumLabeling_c5c4SpecialLabel hlt0 h01 hdiff hne2 hntap
              c5s' hc5s'
          obtain ⟨g2, hg2, hg2_1, hg2_01, hg2_no⟩ :=
            extend_by_c4s hg1 (fun w ↦ (hg1_0 w).trans hg1_01) hg1_01
              (fun u v _ h ↦ by have := hg1_0 u; have := (hg1_0 v).trans hg1_01; omega)
              hg1_ntap c4s'.length
          let iso54 : cycleListGraph [5, 4] ≃g (cycleGraph 5 ⊕g cycleGraph 4) :=
            (cycleListGraphAppendIso [5] [4]).trans
              (Iso.sumCongr (cycleListGraphSingletonIso 5) (cycleListGraphSingletonIso 4))
          let iso : cycleListGraph ([5, 4] ++ c5s' ++ List.replicate c4s'.length 4) ≃g
              (((cycleGraph 5 ⊕g cycleGraph 4) ⊕g cycleListGraph c5s') ⊕g
                cycleListGraph (List.replicate c4s'.length 4)) :=
            (cycleListGraphAppendIso ([5, 4] ++ c5s') (List.replicate c4s'.length 4)).trans
              (Iso.sumCongr ((cycleListGraphAppendIso [5, 4] c5s').trans
                (Iso.sumCongr iso54 Iso.refl)) Iso.refl)
          obtain ⟨his', _, hlt1'', h01'', _, _, _, hno''⟩ := transport_sum_bot_two_full iso hg2
          exact hfrom_split hperm_split ⟨_, his', hlt1'' hg2_1, h01'' hg2_01, hno'' hg2_no⟩
    · have ha₃_mem : a₃ ∈ c3s := by rw [hc3_cases]; simp
      have ha₃ : a₃ = 3 := beq_iff_eq.mp (List.mem_filter.mp ha₃_mem).2
      subst ha₃
      have hc3' : c3s' = List.replicate c3s'.length 3 := by
        have hm : ∀ x ∈ c3s', x = 3 := fun x hx ↦ by
          have hx' : x ∈ c3s := by rw [hc3_cases]; simp [hx]
          exact beq_iff_eq.mp (List.mem_filter.mp hx').2
        exact List.eq_replicate_iff.mpr ⟨rfl, hm⟩
      have hperm_split :
          cs.Perm ([3] ++ c5s ++ List.replicate c3s'.length 3 ++ List.replicate c4s.length 4) := by
        have hp0 : cs.Perm (c5s ++ (3 :: c3s') ++ List.replicate c4s.length 4) := by
          have hp := hperm
          rw [hlong_cases, hc3_cases, hc4_rep] at hp
          simpa only [List.nil_append] using hp
        refine hp0.trans ?_
        rw [← hc3']
        refine List.Perm.append_right _ ?_
        simp only [List.singleton_append]
        exact List.perm_middle (a := 3) (l₁ := c5s) (l₂ := c3s')
      obtain ⟨hlt0, h01, hdiff, hne2, hntap⟩ := c3BaseLabel_invariants
      obtain ⟨g1, hg1, hg1_0, hg1_01, hg1_diff, hg1_ne2, hg1_ntap⟩ :=
        extend_by_long_cycles isSumLabeling_c3BaseLabel hlt0 h01 hdiff hne2 hntap c5s hc5_ge
      obtain ⟨g2, hg2, hg2_1, hg2_01, hg2_no, hg2_ntap⟩ :=
        extend_by_triangles hg1 hg1_0 hg1_01 hg1_diff hg1_ne2 hg1_ntap c3s'.length
      obtain ⟨g3, hg3, hg3_1, hg3_01, hg3_no⟩ :=
        extend_by_c4s hg2 hg2_1 hg2_01 hg2_no hg2_ntap c4s.length
      let iso :
          cycleListGraph ([3] ++ c5s ++ List.replicate c3s'.length 3 ++
            List.replicate c4s.length 4) ≃g
          ((((cycleGraph 3 ⊕g cycleListGraph c5s) ⊕g
            cycleListGraph (List.replicate c3s'.length 3)) ⊕g
            cycleListGraph (List.replicate c4s.length 4))) :=
        (cycleListGraphAppendIso ([3] ++ c5s ++ List.replicate c3s'.length 3)
          (List.replicate c4s.length 4)).trans
          (Iso.sumCongr ((cycleListGraphAppendIso ([3] ++ c5s)
            (List.replicate c3s'.length 3)).trans
            (Iso.sumCongr ((cycleListGraphAppendIso [3] c5s).trans
              (Iso.sumCongr (cycleListGraphSingletonIso 3) Iso.refl)) Iso.refl)) Iso.refl)
      obtain ⟨his', _, hlt1'', h01'', _, _, _, hno''⟩ := transport_sum_bot_two_full iso hg3
      exact hfrom_split hperm_split ⟨_, his', hlt1'' hg3_1, h01'' hg3_01, hno'' hg3_no⟩
  · have hn₀ : 6 ≤ n₀ := hlong_ge n₀ (by rw [hlong_cases]; simp)
    have hrest : ∀ m ∈ longs' ++ c5s, 5 ≤ m := fun m hm ↦ by
      rcases List.mem_append.mp hm with h1 | h2
      · exact (hlong_ge m (by rw [hlong_cases]; simp [h1])).trans' (by decide)
      · exact hc5_ge m h2
    have hperm_split :
        cs.Perm ([n₀] ++ (longs' ++ c5s) ++
          List.replicate c3s.length 3 ++ List.replicate c4s.length 4) := by
      have hp0 : cs.Perm ((n₀ :: longs') ++ c5s ++
          List.replicate c3s.length 3 ++ List.replicate c4s.length 4) := by
        have hp := hperm
        rw [hlong_cases, hc3_rep, hc4_rep] at hp
        exact hp
      simpa [List.singleton_append, List.cons_append, List.append_assoc] using hp0
    have hbase : ∃ f₀ : Fin n₀ ⊕ Fin 2 → ℕ,
        IsSumLabeling (cycleGraph n₀ ⊕g (⊥ : SimpleGraph (Fin 2))) f₀ ∧
        (∀ v : Fin n₀, f₀ (.inl v) < f₀ (.inr 0)) ∧ f₀ (.inr 0) < f₀ (.inr 1) ∧
        f₀ (.inr 1) - f₀ (.inr 0) ∉ Set.range (f₀ ∘ Sum.inl) ∧
        f₀ (.inr 1) ≠ 2 * f₀ (.inr 0) ∧ HasNTAP (Set.range f₀) := by
      rcases Nat.even_or_odd n₀ with heven | hodd
      · exact ⟨sttEvenCycleLabel n₀, sttEvenCycleLabel_props heven hn₀⟩
      · have hn7 : 7 ≤ n₀ := by
          rcases eq_or_lt_of_le hn₀ with rfl | hgt
          · exact absurd hodd (by decide)
          · exact hgt
        exact ⟨sttOddCycleLabel n₀, sttOddCycleLabel_props hodd hn7⟩
    obtain ⟨f₀, hf₀, hlt0, h01, hdiff, hne2, hntap⟩ := hbase
    obtain ⟨g1, hg1, hg1_0, hg1_01, hg1_diff, hg1_ne2, hg1_ntap⟩ :=
      extend_by_long_cycles hf₀ hlt0 h01 hdiff hne2 hntap (longs' ++ c5s) hrest
    obtain ⟨g2, hg2, hg2_1, hg2_01, hg2_no, hg2_ntap⟩ :=
      extend_by_triangles hg1 hg1_0 hg1_01 hg1_diff hg1_ne2 hg1_ntap c3s.length
    obtain ⟨g3, hg3, hg3_1, hg3_01, hg3_no⟩ :=
      extend_by_c4s hg2 hg2_1 hg2_01 hg2_no hg2_ntap c4s.length
    let iso :
        cycleListGraph ([n₀] ++ (longs' ++ c5s) ++
          List.replicate c3s.length 3 ++ List.replicate c4s.length 4) ≃g
        ((((cycleGraph n₀ ⊕g cycleListGraph (longs' ++ c5s)) ⊕g
          cycleListGraph (List.replicate c3s.length 3)) ⊕g
          cycleListGraph (List.replicate c4s.length 4))) :=
      (cycleListGraphAppendIso ([n₀] ++ (longs' ++ c5s) ++ List.replicate c3s.length 3)
        (List.replicate c4s.length 4)).trans
        (Iso.sumCongr ((cycleListGraphAppendIso ([n₀] ++ (longs' ++ c5s))
          (List.replicate c3s.length 3)).trans
          (Iso.sumCongr ((cycleListGraphAppendIso [n₀] (longs' ++ c5s)).trans
            (Iso.sumCongr (cycleListGraphSingletonIso n₀) Iso.refl)) Iso.refl)) Iso.refl)
    obtain ⟨his', _, hlt1'', h01'', _, _, _, hno''⟩ := transport_sum_bot_two_full iso hg3
    exact hfrom_split hperm_split ⟨_, his', hlt1'' hg3_1, h01'' hg3_01, hno'' hg3_no⟩

/-- Every nonempty finite disjoint union of cycles (`∀ n ∈ cs, 3 ≤ n`) distinct from `[4]` has sum
number `2`. -/
theorem sumNumber_cycleListGraph_eq_two {cs : List ℕ} (hne : cs ≠ []) (hne4 : cs ≠ [4])
    (hcs : ∀ n ∈ cs, 3 ≤ n) : sumNumber (cycleListGraph cs) = 2 := by
  obtain ⟨f, hf, _⟩ := exists_isSumLabeling_cycleListGraph_of_ne_four hne hne4 hcs
  exact le_antisymm (sumNumber_le_of_isSumLabeling hf) (two_le_sumNumber_cycleListGraph hne hcs)

end CycleCollection

/-! ### 4. Sum Number of Finite `2`-Regular Graphs -/

section TwoRegularClassification

/-- Every finite `2`-regular simple graph `G` is isomorphic to `cycleListGraph cs` for some list
`cs` of cycle lengths at least `3`. -/
theorem exists_iso_cycleListGraph_of_isRegularOfDegree_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    ∃ cs : List ℕ, (∀ n ∈ cs, 3 ≤ n) ∧ Nonempty (G ≃g cycleListGraph cs) := by
  classical
  have hnoiso : G.HasNoIsolatedVertices := fun v ↦ by
    have hpos : 0 < G.degree v := by rw [hreg v]; decide
    exact (G.degree_pos_iff_exists_adj v).mp hpos
  have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ (hreg v).le
  obtain ⟨cs, ps, hcs, hps, ⟨iso⟩⟩ := exists_iso_cycleListGraph_sum_pathListGraph hnoiso hdeg
  have hps_nil : ps = [] := by
    cases ps with
    | nil => rfl
    | cons k ps' =>
      exfalso
      have hk2 : 2 ≤ k := hps k (by simp)
      let w : CycleListVert cs ⊕ PathListVert (k :: ps') := .inr (.inl ⟨0, by omega⟩)
      have hcard2 : 1 < (G.neighborFinset (iso.symm w)).card := by
        rw [G.card_neighborFinset_eq_degree, hreg (iso.symm w)]; decide
      obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard2
      have hadj_a : (cycleListGraph cs ⊕g pathListGraph (k :: ps')).Adj w (iso a) := by
        simpa only [iso.apply_symm_apply] using
          (iso.map_rel_iff).mpr ((G.mem_neighborFinset _ _).mp ha)
      have hadj_b : (cycleListGraph cs ⊕g pathListGraph (k :: ps')).Adj w (iso b) := by
        simpa only [iso.apply_symm_apply] using
          (iso.map_rel_iff).mpr ((G.mem_neighborFinset _ _).mp hb)
      have huniq : ∀ z, (cycleListGraph cs ⊕g pathListGraph (k :: ps')).Adj w z →
          z = .inr (.inl ⟨1, by omega⟩) := by
        rintro (z | (z | z)) hz
        · simp [w, sum_adj] at hz
        · have hz1 : (pathListGraph (k :: ps')).Adj
              (Sum.inl ⟨0, by omega⟩ : PathListVert (k :: ps'))
              (Sum.inl z : PathListVert (k :: ps')) := sum_adj_inr.mp hz
          have hz2 : (pathGraph k).Adj ⟨0, by omega⟩ z :=
            sum_adj_inl.mp ((pathListGraph_cons_adj _ _).mp hz1)
          rw [pathGraph_adj] at hz2; dsimp at hz2
          refine congrArg Sum.inr (congrArg Sum.inl (Fin.ext ?_))
          change z.val = 1; omega
        · have hz1 : (pathListGraph (k :: ps')).Adj
              (Sum.inl ⟨0, by omega⟩ : PathListVert (k :: ps'))
              (Sum.inr z : PathListVert (k :: ps')) := sum_adj_inr.mp hz
          have hz2 := (pathListGraph_cons_adj _ _).mp hz1
          simp [sum_adj] at hz2
      exact hab (iso.injective ((huniq _ hadj_a).trans (huniq _ hadj_b).symm))
  subst hps_nil
  let isoEmpty : (cycleListGraph cs ⊕g pathListGraph []) ≃g cycleListGraph cs :=
    { toEquiv := Equiv.sumEmpty (CycleListVert cs) Empty
      map_rel_iff' := by
        rintro (u | e) (v | e')
        · exact @sum_adj_inl (CycleListVert cs) Empty (cycleListGraph cs) (pathListGraph []) u v
        · exact e'.elim
        · exact e.elim
        · exact e.elim }
  exact ⟨cs, hcs, ⟨iso.trans isoEmpty⟩⟩

/-- For every finite nonempty `2`-regular simple graph `G`, `G.sumNumber = 3` if `G` is isomorphic
to `cycleGraph 4`, and `G.sumNumber = 2` otherwise. -/
theorem sumNumber_of_isRegularOfDegree_two {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    (Nonempty (G ≃g cycleGraph 4) → sumNumber G = 3) ∧
      (IsEmpty (G ≃g cycleGraph 4) → sumNumber G = 2) := by
  refine ⟨fun ⟨iso⟩ ↦ (Iso.sumNumber_eq iso).trans sumNumber_cycleGraph_four, fun hemp4 ↦ ?_⟩
  obtain ⟨cs, hcs, ⟨isoC⟩⟩ := exists_iso_cycleListGraph_of_isRegularOfDegree_two hreg
  have hcne : cs ≠ [] := fun hnil ↦ by
    subst hnil; obtain ⟨v₀⟩ := ‹Nonempty V›; exact (isoC v₀).elim
  have hc4 : cs ≠ [4] := fun heq4 ↦ by
    subst heq4; exact hemp4.false (isoC.trans (cycleListGraphSingletonIso 4))
  exact (Iso.sumNumber_eq isoC).trans (sumNumber_cycleListGraph_eq_two hcne hc4 hcs)

/-- Exact `iff` characterization of the sum number for any finite nonempty `2`-regular simple
graph `G`: `G.sumNumber = 3` iff `G ≃g cycleGraph 4`, and `G.sumNumber = 2` iff `G` is not
isomorphic to `cycleGraph 4`. -/
theorem sumNumber_eq_of_isRegularOfDegree_two {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    ((sumNumber G) = 3 ↔ Nonempty (G ≃g cycleGraph 4)) ∧
      ((sumNumber G) = 2 ↔ IsEmpty (G ≃g cycleGraph 4)) := by
  have h := sumNumber_of_isRegularOfDegree_two hreg
  refine ⟨⟨fun h3 ↦ not_isEmpty_iff.mp fun hemp ↦ by have := h.2 hemp; omega, h.1⟩,
    ⟨fun h2 ↦ not_nonempty_iff.mp fun hne ↦ by have := h.1 hne; omega, h.2⟩⟩

end TwoRegularClassification

end Papers.arxiv_2301_02178
