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
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Optimal Two-Isolate Sum Labellings of Four-Cycle Collections (`arXiv:2301.02178`)

This module formalizes Section 4.1.2 of Henning Fernau and Kshitij Gajjar, *Sum Labelling Graphs of
Maximum Degree Two* (`arXiv:2301.02178`), establishing optimal `2`-isolate sum labellings for
collections of `k ≥ 2` disjoint `4`-cycles and general `C₄`-extensions from non-trivial arithmetic
progressions:

- **Algebraic uniqueness of the `2C₄` base (`fig4_c4_algebra_uniqueness`, `fig4AlgebraLabel`,
  `isSumLabeling_fig4AlgebraLabel_iff`)**: proves that an arithmetic-progression first cycle
  `(x, x + d, x + 2d, x + 3d)` paired with `(2x + 5d, 2x + 3d, 2x + d, 2x - d)` and isolates
  `(4x + 4d, 4x + 8d)` absorbs the third edge sum `4x` if and only if `3x = 2d` (`(x, d) = (2c, 3c)`
  for `c ≥ 1`), uniquely singling out `(2, 3)` up to positive scaling.
- **NTAP-preserving `C₄` insertion (`c4NewLabel`, `c4StepLabel`, `isSumLabeling_c4Step`,
  `c4StepLabel_invariants`)**: scales an existing `2`-isolate sum labelling containing an NTAP
  `x, x + d, x + 2d` (`d ∉ range f`) by `4` and labels a new `C₄` by
  `(2x + 1, 2x - 1, 2x + 4d + 1, 2x + 4d - 1)` while preserving `HasNTAP`, isolate ordering, and
  path-extension non-collision invariants.
- **Concrete `2C₄`, `3C₄`, `4C₄` labellings and `kC₄` induction (`twoC4Label`,
  `isSumLabeling_fig5_twoC4`, `isSumLabeling_fig6_threeC4`, `isSumLabeling_fig7_fourC4`,
  `exists_isSumLabeling_cycleListGraph_four_replicate`, `sumNumber_cycleListGraph_four_replicate`,
  `sumNumber_kC4_eq_two_with_ntap_and_range`)**: establishes `σ(k C₄) = 2` for all `k ≥ 2` with an
  NTAP-bearing labelling of range at most `2 * 2^(2k)` (`= 2 * 2^(n/2)` for `n = 4k` vertices).
- **General `G + C₄` extension and `C₃ + C₄` example (`sumOptimal_extension_cycleGraph_four`,
  `c3BaseLabel`, `isSumLabeling_c3BaseLabel`, `c3BaseLabel_invariants`,
  `isSumLabeling_c3_sum_c4_example`)**: proves `σ(G + C₄) = 2` with NTAP preservation whenever
  `δ(G) = σ(G) = 2` has an NTAP sum-optimal labelling, and verifies the `(4, 12, 16; 1, 3, 9, 11;
  20, 28)` example on `(C₃ + C₄) + N₂`.

## Main declarations

- `Papers.arxiv_2301_02178.fig4_c4_algebra_uniqueness`,
  `Papers.arxiv_2301_02178.fig4AlgebraLabel`,
  `Papers.arxiv_2301_02178.isSumLabeling_fig4AlgebraLabel_iff`.
- `Papers.arxiv_2301_02178.c4NewLabel`, `Papers.arxiv_2301_02178.c4StepLabel`,
  `Papers.arxiv_2301_02178.isSumLabeling_c4Step`,
  `Papers.arxiv_2301_02178.c4StepLabel_invariants`.
- `Papers.arxiv_2301_02178.twoC4Label`, `Papers.arxiv_2301_02178.isSumLabeling_twoC4Label`,
  `Papers.arxiv_2301_02178.isSumLabeling_fig5_twoC4`,
  `Papers.arxiv_2301_02178.isSumLabeling_fig6_threeC4`,
  `Papers.arxiv_2301_02178.isSumLabeling_fig7_fourC4`.
- `Papers.arxiv_2301_02178.exists_isSumLabeling_cycleListGraph_four_replicate`,
  `Papers.arxiv_2301_02178.sumNumber_cycleListGraph_four_replicate`,
  `Papers.arxiv_2301_02178.sumNumber_kC4_eq_two_with_ntap_and_range`.
- `Papers.arxiv_2301_02178.sumOptimal_extension_cycleGraph_four`,
  `Papers.arxiv_2301_02178.c3BaseLabel`, `Papers.arxiv_2301_02178.isSumLabeling_c3BaseLabel`,
  `Papers.arxiv_2301_02178.c3BaseLabel_invariants`,
  `Papers.arxiv_2301_02178.isSumLabeling_c3_sum_c4_example`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02178`):
-  (Figure 4 and algebraic analysis, lines 645–685):
  `fig4_c4_algebra_uniqueness`, `fig4AlgebraLabel`, `isSumLabeling_fig4AlgebraLabel_iff`.
-  (Figure 5, lines 686–721):
  `twoC4Label`, `isSumLabeling_twoC4Label`, `isSumLabeling_fig5_twoC4`.
-  (Figure 6, lines 723–771):
  `isSumLabeling_fig6_threeC4`.
-  (Figure 7, lines 775–824):
  `isSumLabeling_fig7_fourC4`.
-  (Lemma 4, line 826) and  (Lemma 5,
  line 840): `exists_isSumLabeling_cycleListGraph_four_replicate`,
  `sumNumber_cycleListGraph_four_replicate`, `sumNumber_kC4_eq_two_with_ntap_and_range`.
-  (Proposition 2, line 851):
  `c4NewLabel`, `c4StepLabel`, `isSumLabeling_c4Step`, `c4StepLabel_invariants`,
  `sumOptimal_extension_cycleGraph_four`.
- Section 4.1.2 `C₃ + C₄` example (line 860):
  `c3BaseLabel`, `isSumLabeling_c3BaseLabel`, `c3BaseLabel_invariants`,
  `isSumLabeling_c3_sum_c4_example`.

## Formalization Notes

None.
-/

public section

open SimpleGraph PaperLib.SimpleGraph
open scoped Finset

namespace Papers.arxiv_2301_02178

/-! ### 1. Algebraic Uniqueness of the `2C₄` Base (`fig:C4-algebra`) -/

section AlgebraAnalysis

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨n + 2, hn⟩ => absurd hn (by omega)

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨n + 4, hn⟩ => absurd hn (by omega)

/-- If an arithmetic progression `x, x + d, x + 2d, x + 3d` (`x > 0`, `d > 0`) satisfies
`d < 2 * x` (positivity of `2 * x - d`), `x ≠ d` (distinctness of `2 * x + d` and `x + 2 * d`),
and contains the edge sum `4 * x = (2 * x + d) + (2 * x - d)`, then `3 * x = 2 * d`; consequently
`2 ≤ x`, `3 ≤ d`, and `(x, d) = (2 * c, 3 * c)` for a unique scale factor `c ≥ 1` (with minimal
solution `(2, 3)` at `c = 1`). -/
theorem fig4_c4_algebra_uniqueness {x d : ℕ} (hx : 0 < x) (hd : 0 < d) (hpos : d < 2 * x)
    (hne : x ≠ d) (hmem : 4 * x ∈ ({x, x + d, x + 2 * d, x + 3 * d} : Set ℕ)) :
    3 * x = 2 * d ∧ 2 ≤ x ∧ 3 ≤ d ∧ ∃ c : ℕ, 0 < c ∧ x = 2 * c ∧ d = 3 * c := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h
  · omega
  · omega
  · refine ⟨by omega, by omega, by omega, x / 2, by omega, by omega, by omega⟩
  · omega

/-- Parametric `2`-isolate vertex assignment on `2C₄ + N₂` assigning `(x, x + d, x + 2d, x + 3d)`
to the first `4`-cycle, `(2x + 5d, 2x + 3d, 2x + d, 2x - d)` to the second `4`-cycle, and
`(4x + 4d, 4x + 8d)` to the two isolated vertices. -/
@[expose]
def fig4AlgebraLabel (x d : ℕ) : CycleListVert [4, 4] ⊕ Fin 2 → ℕ :=
  Sum.elim
    (Sum.elim ![x, x + d, x + 2 * d, x + 3 * d]
      (Sum.elim ![2 * x + 5 * d, 2 * x + 3 * d, 2 * x + d, 2 * x - d] Empty.elim))
    ![4 * x + 4 * d, 4 * x + 8 * d]

@[simp]
theorem fig4AlgebraLabel_inr (x d : ℕ) (i : Fin 2) :
    fig4AlgebraLabel x d (.inr i) = ![4 * x + 4 * d, 4 * x + 8 * d] i := rfl

end AlgebraAnalysis

/-! ### 2. NTAP-Preserving `C₄` Insertion (`prop:induction-step+C4s`) -/

section C4Insertion

variable {V : Type*} {G : SimpleGraph V}

/-- Labels `(2x + 1, 2x - 1, 2x + 4d + 1, 2x + 4d - 1)` assigned to the newly inserted `4`-cycle
in `c4StepLabel`. -/
@[expose]
def c4NewLabel (x d : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => 2 * x + 1
  | ⟨1, _⟩ => 2 * x - 1
  | ⟨2, _⟩ => 2 * x + 4 * d + 1
  | ⟨3, _⟩ => 2 * x + 4 * d - 1

/-- Extended labelling inserting a `4`-cycle into `G ⊕g ⊥₂` from an NTAP `x, x + d, x + 2d`
(`d ∉ Set.range f`) by scaling existing labels by `4` and labelling `cycleGraph 4` via
`c4NewLabel x d`. -/
@[expose]
def c4StepLabel (f : V ⊕ Fin 2 → ℕ) (x d : ℕ) : (V ⊕ Fin 4) ⊕ Fin 2 → ℕ
  | .inl (.inl v) => 4 * f (.inl v)
  | .inl (.inr i) => c4NewLabel x d i
  | .inr i => 4 * f (.inr i)

@[simp]
theorem c4StepLabel_inl_inl (f : V ⊕ Fin 2 → ℕ) (x d : ℕ) (v : V) :
    c4StepLabel f x d (.inl (.inl v)) = 4 * f (.inl v) := rfl

@[simp]
theorem c4StepLabel_inl_inr (f : V ⊕ Fin 2 → ℕ) (x d : ℕ) (i : Fin 4) :
    c4StepLabel f x d (.inl (.inr i)) = c4NewLabel x d i := rfl

@[simp]
theorem c4StepLabel_inr (f : V ⊕ Fin 2 → ℕ) (x d : ℕ) (i : Fin 2) :
    c4StepLabel f x d (.inr i) = 4 * f (.inr i) := rfl

private lemma c4NewLabel_pos {x d : ℕ} (hx : 0 < x) (i : Fin 4) : 0 < c4NewLabel x d i := by
  induction i using fin4_cases <;> dsimp only [c4NewLabel] <;> omega

private lemma c4NewLabel_mod_two {x d : ℕ} (hx : 0 < x) (i : Fin 4) :
    c4NewLabel x d i % 2 = 1 := by
  induction i using fin4_cases <;> dsimp only [c4NewLabel] <;> omega

private lemma c4NewLabel_mod_four {x d : ℕ} (hx : 0 < x) (i : Fin 4) :
    (c4NewLabel x d i % 4 = (2 * x + 1) % 4 ∧ (i = 0 ∨ i = 2)) ∨
    (c4NewLabel x d i % 4 = (2 * x - 1) % 4 ∧ (i = 1 ∨ i = 3)) := by
  induction i using fin4_cases <;> dsimp only [c4NewLabel]
  · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact Or.inl ⟨by omega, Or.inr rfl⟩
  · exact Or.inr ⟨by omega, Or.inr rfl⟩

/-- If `f` is a `2`-isolate sum labelling of `G ⊕g ⊥₂` whose label set contains an NTAP
`x, x + d, x + 2d` (`d ∉ Set.range f`), then `c4StepLabel f x d` is a valid `2`-isolate sum
labelling of `(G ⊕g cycleGraph 4) ⊕g ⊥₂` whose label set also satisfies `HasNTAP`. -/
theorem isSumLabeling_c4Step {f : V ⊕ Fin 2 → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    {x d : ℕ} (hd : 0 < d) (hx : x ∈ Set.range f) (hxd : x + d ∈ Set.range f)
    (hx2d : x + 2 * d ∈ Set.range f) (hdnot : d ∉ Set.range f) :
    IsSumLabeling ((G ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2))) (c4StepLabel f x d) ∧
      HasNTAP (Set.range (c4StepLabel f x d)) := by
  obtain ⟨vx, hvx⟩ := hx
  have hxpos : 0 < x := hvx ▸ hf.pos vx
  have hf_parts := isSumLabeling_sum_bot_iff.mp hf
  let newLab : Fin 4 → ℕ := c4NewLabel x d
  have hnew_pos : ∀ i : Fin 4, 0 < newLab i := c4NewLabel_pos hxpos
  have hnew_odd : ∀ i : Fin 4, newLab i % 2 = 1 := c4NewLabel_mod_two hxpos
  have hmod_ne : (2 * x + 1) % 4 ≠ (2 * x - 1) % 4 := by omega
  have hnot_eq_new_old : ∀ (i : Fin 4) (y : V ⊕ Fin 2), newLab i ≠ 4 * f y := fun i y heq ↦ by
    have h1 := congrArg (· % 2) heq
    rw [hnew_odd i] at h1
    omega
  have hnew_inj : Function.Injective newLab := fun i j heq ↦ by
    induction i using fin4_cases <;> induction j using fin4_cases <;>
      dsimp only [newLab, c4NewLabel] at heq <;> first | rfl | omega
  have hnot_old_add_new : ∀ (i : Fin 4) (y : V ⊕ Fin 2) (z : Fin 4),
      4 * f y + newLab i ≠ newLab z := fun i y z hsum ↦ by
    have hfy_pos : 0 < f y := hf.pos y
    have hmod_y : (4 * f y) % 4 = 0 := by omega
    rcases c4NewLabel_mod_four hxpos i with ⟨hi1, hi02⟩ | ⟨hi3, hi13⟩ <;>
      rcases c4NewLabel_mod_four hxpos z with ⟨hz1, hz02⟩ | ⟨hz3, hz13⟩
    · rcases hi02 with rfl | rfl <;> rcases hz02 with rfl | rfl
      · dsimp only [newLab, c4NewLabel] at hsum; omega
      · dsimp only [newLab, c4NewLabel] at hsum
        exact hdnot ⟨y, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by omega)⟩
      · dsimp only [newLab, c4NewLabel] at hsum; omega
      · dsimp only [newLab, c4NewLabel] at hsum; omega
    · have hmod := congrArg (· % 4) hsum
      rw [Nat.add_mod, hmod_y, hi1, hz3] at hmod
      omega
    · have hmod := congrArg (· % 4) hsum
      rw [Nat.add_mod, hmod_y, hi3, hz1] at hmod
      omega
    · rcases hi13 with rfl | rfl <;> rcases hz13 with rfl | rfl
      · dsimp only [newLab, c4NewLabel] at hsum; omega
      · dsimp only [newLab, c4NewLabel] at hsum
        exact hdnot ⟨y, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by omega)⟩
      · dsimp only [newLab, c4NewLabel] at hsum; omega
      · dsimp only [newLab, c4NewLabel] at hsum; omega
  have hin_range4 : ∀ {m : ℕ}, m ∈ Set.range f →
      ∃ z : (V ⊕ Fin 4) ⊕ Fin 2, c4StepLabel f x d z = 4 * m := by
    rintro m ⟨y | k, rfl⟩
    · exact ⟨.inl (.inl y), rfl⟩
    · exact ⟨.inr k, rfl⟩
  have his : IsSumLabeling ((G ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2)))
      (c4StepLabel f x d) := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ((v | i) | k)
      · exact Nat.mul_pos (by decide) (hf.pos (.inl v))
      · exact hnew_pos i
      · exact Nat.mul_pos (by decide) (hf.pos (.inr k))
    · rintro ((u | i) | k) ((v | j) | l) heq
      · exact congrArg (Sum.inl : V ⊕ Fin 4 → (V ⊕ Fin 4) ⊕ Fin 2)
          (congrArg (Sum.inl : V → V ⊕ Fin 4)
            (Sum.inl.inj (hf.injective (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) heq))))
      · exact absurd heq.symm (hnot_eq_new_old j (.inl u))
      · exact absurd (hf.injective (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) heq)) (by simp)
      · exact absurd heq (hnot_eq_new_old i (.inl v))
      · exact congrArg (Sum.inl : V ⊕ Fin 4 → (V ⊕ Fin 4) ⊕ Fin 2)
          (congrArg (Sum.inr : Fin 4 → V ⊕ Fin 4) (hnew_inj heq))
      · exact absurd heq (hnot_eq_new_old i (.inr l))
      · exact absurd (hf.injective (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) heq)) (by simp)
      · exact absurd heq.symm (hnot_eq_new_old j (.inr k))
      · exact congrArg Sum.inr
          (Sum.inr.inj (hf.injective (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) heq)))
    · rintro (u | i) (v | j) huv
      · constructor
        · intro hadj
          obtain ⟨w | k, hw⟩ :=
            (hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mp (sum_adj_inl.mp hadj)
          · exact ⟨.inl (.inl w), by dsimp only [c4StepLabel]; omega⟩
          · exact ⟨.inr k, by dsimp only [c4StepLabel]; omega⟩
        · rintro ⟨(w | m) | k, hw⟩
          · have hw' : f (.inl u) + f (.inl v) = f (.inl w) :=
              Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
                (by dsimp only [c4StepLabel] at hw; omega)
            exact sum_adj_inl.mpr
              ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr ⟨.inl w, hw'⟩)
          · have hm := congrArg (· % 2) hw
            change (4 * f (.inl u) + 4 * f (.inl v)) % 2 = newLab m % 2 at hm
            rw [hnew_odd m] at hm; omega
          · have hw' : f (.inl u) + f (.inl v) = f (.inr k) :=
              Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
                (by dsimp only [c4StepLabel] at hw; omega)
            exact sum_adj_inl.mpr
              ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr ⟨.inr k, hw'⟩)
      · simp only [sum_adj, false_iff, not_exists]
        have hpar : ∀ b : ℕ, 4 * f (.inl u) + newLab j ≠ 4 * b := fun b hz ↦ by
          have hm := congrArg (· % 2) hz; rw [Nat.add_mod, hnew_odd j] at hm; omega
        rintro ((w | m) | k) hz
        · exact hpar (f (.inl w)) hz
        · exact hnot_old_add_new j (.inl u) m hz
        · exact hpar (f (.inr k)) hz
      · simp only [sum_adj, false_iff, not_exists]
        have hpar : ∀ b : ℕ, newLab i + 4 * f (.inl v) ≠ 4 * b := fun b hz ↦ by
          have hm := congrArg (· % 2) hz; rw [Nat.add_mod, hnew_odd i] at hm; omega
        rintro ((w | m) | k) hz
        · exact hpar (f (.inl w)) hz
        · exact hnot_old_add_new i (.inl v) m (by rw [add_comm]; exact hz)
        · exact hpar (f (.inr k)) hz
      · have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inr h)
        rw [sum_adj_inr]
        constructor
        · intro hadjC
          have hsum_in : newLab i + newLab j = 4 * x ∨ newLab i + newLab j = 4 * (x + d) ∨
              newLab i + newLab j = 4 * (x + 2 * d) := by
            induction i using fin4_cases <;> induction j using fin4_cases <;>
              dsimp only [newLab, c4NewLabel] <;>
              first | exact absurd hadjC (by decide) | exact Or.inl (by omega) |
                exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (by omega))
          rcases hsum_in with h | h | h
          · obtain ⟨z, hz⟩ := hin_range4 ⟨vx, hvx⟩; exact ⟨z, h.trans hz.symm⟩
          · obtain ⟨z, hz⟩ := hin_range4 hxd; exact ⟨z, h.trans hz.symm⟩
          · obtain ⟨z, hz⟩ := hin_range4 hx2d; exact ⟨z, h.trans hz.symm⟩
        · rintro ⟨(w | m) | k, hz⟩
          · change newLab i + newLab j = 4 * f (.inl w) at hz
            induction i using fin4_cases <;> induction j using fin4_cases <;>
              dsimp only [newLab, c4NewLabel] at hz <;>
              first | exact absurd rfl hij | decide | omega
          · change newLab i + newLab j = newLab m at hz
            have hm := congrArg (· % 2) hz
            rw [Nat.add_mod, hnew_odd i, hnew_odd j, hnew_odd m] at hm; omega
          · change newLab i + newLab j = 4 * f (.inr k) at hz
            induction i using fin4_cases <;> induction j using fin4_cases <;>
              dsimp only [newLab, c4NewLabel] at hz <;>
              first | exact absurd rfl hij | decide | omega
    · rintro (u | i) k ((w | m) | l) hz
      · exact hf_parts.2.2.2.1 u k (.inl w)
          (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by dsimp only [c4StepLabel] at hz; omega))
      · have hm := congrArg (· % 2) hz
        change (4 * f (.inl u) + 4 * f (.inr k)) % 2 = newLab m % 2 at hm; rw [hnew_odd m] at hm
        omega
      · exact hf_parts.2.2.2.1 u k (.inr l)
          (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by dsimp only [c4StepLabel] at hz; omega))
      · have hm := congrArg (· % 2) hz
        change (newLab i + 4 * f (.inr k)) % 2 = (4 * f (.inl w)) % 2 at hm
        rw [Nat.add_mod, hnew_odd i] at hm; omega
      · exact hnot_old_add_new i (.inr k) m (by rw [add_comm]; exact hz)
      · have hm := congrArg (· % 2) hz
        change (newLab i + 4 * f (.inr k)) % 2 = (4 * f (.inr l)) % 2 at hm
        rw [Nat.add_mod, hnew_odd i] at hm; omega
    · rintro k l hkl ((w | m) | p) hz
      · exact hf_parts.2.2.2.2 hkl (.inl w)
          (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by dsimp only [c4StepLabel] at hz; omega))
      · have hm := congrArg (· % 2) hz
        change (4 * f (.inr k) + 4 * f (.inr l)) % 2 = newLab m % 2 at hm; rw [hnew_odd m] at hm
        omega
      · exact hf_parts.2.2.2.2 hkl (.inr p)
          (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by dsimp only [c4StepLabel] at hz; omega))
  refine ⟨his, ?_⟩
  obtain ⟨z0, hz0⟩ := hin_range4 ⟨vx, hvx⟩
  obtain ⟨z1, hz1⟩ := hin_range4 hxd
  obtain ⟨z2, hz2⟩ := hin_range4 hx2d
  refine ⟨4 * x, 4 * d, by omega, ⟨z0, hz0⟩, ⟨z1, by omega⟩, ⟨z2, by omega⟩, ?_⟩
  rintro ⟨(v | i) | k, hdk⟩
  · exact hdnot ⟨.inl v, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hdk⟩
  · have hm := congrArg (· % 2) hdk
    change newLab i % 2 = (4 * d) % 2 at hm; rw [hnew_odd i] at hm; omega
  · exact hdnot ⟨.inr k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hdk⟩

/-- Given a `2`-isolate sum labelling `f` containing `x` and `x + 2 * d`, `c4StepLabel f x d`
preserves the isolate ordering, upper bound on all vertex labels, and non-realizability of the
isolate sum as a sum of two distinct graph-vertex labels. -/
theorem c4StepLabel_invariants {f : V ⊕ Fin 2 → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    {x d : ℕ} (hx : x ∈ Set.range f) (hx2d : x + 2 * d ∈ Set.range f)
    (hmax : ∀ v : V, f (.inl v) < f (.inr 1)) (hlt : f (.inr 0) < f (.inr 1))
    (hno : ∀ u v : V, u ≠ v → f (.inr 0) + f (.inr 1) ≠ f (.inl u) + f (.inl v)) :
    (∀ w : V ⊕ Fin 4, c4StepLabel f x d (.inl w) < c4StepLabel f x d (.inr 1)) ∧
    c4StepLabel f x d (.inr 0) < c4StepLabel f x d (.inr 1) ∧
    (∀ u v : V ⊕ Fin 4, u ≠ v →
      c4StepLabel f x d (.inr 0) + c4StepLabel f x d (.inr 1) ≠
        c4StepLabel f x d (.inl u) + c4StepLabel f x d (.inl v)) := by
  obtain ⟨vx, hvx⟩ := hx
  obtain ⟨vy, hvy⟩ := hx2d
  have hxpos : 0 < x := hvx ▸ hf.pos vx
  have hle_max : ∀ z : V ⊕ Fin 2, f z ≤ f (.inr 1) := by
    rintro (v | k)
    · exact (hmax v).le
    · induction k using fin2_cases <;> [exact hlt.le; exact le_rfl]
  have hx2d_le : x + 2 * d ≤ f (.inr 1) := hvy ▸ hle_max vy
  refine ⟨?_, by dsimp only [c4StepLabel]; omega, ?_⟩
  · rintro (v | i)
    · dsimp only [c4StepLabel]; have := hmax v; omega
    · induction i using fin4_cases <;> dsimp only [c4StepLabel, c4NewLabel] <;> omega
  · rintro (u | i) (v | j) huv hsum
    · dsimp only [c4StepLabel] at hsum
      exact hno u v (fun h ↦ huv (congrArg Sum.inl h)) (by omega)
    · have hmod := congrArg (· % 2) hsum
      change (4 * f (.inr 0) + 4 * f (.inr 1)) % 2 = (4 * f (.inl u) + c4NewLabel x d j) % 2 at hmod
      rw [Nat.add_mod (4 * f (.inl u)), c4NewLabel_mod_two hxpos j] at hmod; omega
    · have hmod := congrArg (· % 2) hsum
      change (4 * f (.inr 0) + 4 * f (.inr 1)) % 2 = (c4NewLabel x d i + 4 * f (.inl v)) % 2 at hmod
      rw [Nat.add_mod (c4NewLabel x d i), c4NewLabel_mod_two hxpos i] at hmod; omega
    · have hnew_le : ∀ r : Fin 4, c4StepLabel f x d (.inl (.inr r)) ≤ 2 * f (.inr 1) + 1 :=
        fun r ↦ by induction r using fin4_cases <;> dsimp only [c4StepLabel, c4NewLabel] <;> omega
      have h1 := hnew_le i; have h2 := hnew_le j; have hi1_pos : 0 < f (.inr 0) := hf.pos (.inr 0)
      change 4 * f (.inr 0) + 4 * f (.inr 1) =
        c4StepLabel f x d (.inl (.inr i)) + c4StepLabel f x d (.inl (.inr j)) at hsum
      omega

end C4Insertion

/-! ### 3. Minimal `2C₄` Base, Concrete `3C₄` and `4C₄` Labellings, and `kC₄` Induction -/

section OptimalKC4

/-- Minimal `2`-isolate sum labelling `(2, 5, 8, 11; 19, 13, 7, 1; 20, 32)` of `2C₄ + N₂`. -/
@[expose]
def twoC4Label : CycleListVert [4, 4] ⊕ Fin 2 → ℕ :=
  Sum.elim (Sum.elim ![2, 5, 8, 11] (Sum.elim ![19, 13, 7, 1] Empty.elim)) ![20, 32]

/-- Definitional equation for `twoC4Label`. -/
theorem twoC4Label_def :
    twoC4Label =
      Sum.elim (Sum.elim ![2, 5, 8, 11] (Sum.elim ![19, 13, 7, 1] Empty.elim)) ![20, 32] := rfl

@[simp]
theorem twoC4Label_inr (i : Fin 2) : twoC4Label (.inr i) = ![20, 32] i := rfl

private lemma twoC4Vert_cases {P : CycleListVert [4, 4] → Prop}
    (h0 : ∀ u : Fin 4, P (.inl u)) (h1 : ∀ v : Fin 4, P (.inr (.inl v))) :
    ∀ x : CycleListVert [4, 4], P x
  | .inl u => h0 u
  | .inr (.inl v) => h1 v
  | .inr (.inr e) => e.elim

private lemma twoC4All_cases {P : CycleListVert [4, 4] ⊕ Fin 2 → Prop}
    (h0 : ∀ u : Fin 4, P (.inl (.inl u))) (h1 : ∀ v : Fin 4, P (.inl (.inr (.inl v))))
    (h2 : ∀ i : Fin 2, P (.inr i)) : ∀ z : CycleListVert [4, 4] ⊕ Fin 2, P z
  | .inl x => twoC4Vert_cases (P := fun x ↦ P (.inl x)) h0 h1 x
  | .inr i => h2 i

private lemma twoC4Label_props :
    IsSumLabeling (cycleListGraph [4, 4] ⊕g (⊥ : SimpleGraph (Fin 2))) twoC4Label ∧
    HasNTAP (Set.range twoC4Label) ∧
    (∀ v : CycleListVert [4, 4], twoC4Label (.inl v) < twoC4Label (.inr 1)) ∧
    twoC4Label (.inr 0) < twoC4Label (.inr 1) ∧
    (∀ u v : CycleListVert [4, 4], u ≠ v →
      twoC4Label (.inr 0) + twoC4Label (.inr 1) ≠
        twoC4Label (.inl u) + twoC4Label (.inl v)) ∧
    twoC4Label (.inr 1) = 32 := by
  have his : IsSumLabeling (cycleListGraph [4, 4] ⊕g (⊥ : SimpleGraph (Fin 2))) twoC4Label := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine twoC4All_cases (fun u ↦ ?_) (fun v ↦ ?_) (fun i ↦ ?_)
      · induction u using fin4_cases <;> decide
      · induction v using fin4_cases <;> decide
      · induction i using fin2_cases <;> decide
    · intro x y heq
      induction x using twoC4All_cases <;> induction y using twoC4All_cases
      all_goals
        rename_i a b
        first
        | (induction a using fin4_cases <;> induction b using fin4_cases <;>
            first | rfl | exact absurd heq (by decide))
        | (induction a using fin4_cases <;> induction b using fin2_cases <;>
            exact absurd heq (by decide))
        | (induction a using fin2_cases <;> induction b using fin4_cases <;>
            exact absurd heq (by decide))
        | (induction a using fin2_cases <;> induction b using fin2_cases <;>
            first | rfl | exact absurd heq (by decide))
    · intro x y huv
      induction x using twoC4Vert_cases <;> induction y using twoC4Vert_cases
      · rename_i u₁ u₂
        have hne : u₁ ≠ u₂ := fun h ↦ huv (congrArg Sum.inl h)
        change (cycleGraph 4).Adj u₁ u₂ ↔ _
        constructor
        · intro hadj
          induction u₁ using fin4_cases <;> induction u₂ using fin4_cases
          all_goals first | exact absurd hadj (by decide) |
            exact ⟨.inl (.inr (.inl 2)), by decide⟩ | exact ⟨.inl (.inr (.inl 1)), by decide⟩ |
            exact ⟨.inl (.inr (.inl 0)), by decide⟩
        · rintro ⟨z, hw⟩
          induction z using twoC4All_cases <;> rename_i w
          · induction u₁ using fin4_cases <;> induction u₂ using fin4_cases <;>
              induction w using fin4_cases <;>
              first | exact absurd rfl hne | exact absurd hw (by decide)
          · induction u₁ using fin4_cases <;> induction u₂ using fin4_cases <;>
              induction w using fin4_cases <;>
              first | exact absurd rfl hne | exact absurd hw (by decide) | decide
          · induction u₁ using fin4_cases <;> induction u₂ using fin4_cases <;>
              induction w using fin2_cases <;>
              first | exact absurd rfl hne | exact absurd hw (by decide)
      · rename_i u₁ v₂
        refine ⟨fun h ↦ by simp [cycleListGraph_cons_adj, sum_adj] at h, fun ⟨z, hw⟩ ↦ ?_⟩
        induction z using twoC4All_cases <;> rename_i w <;>
          induction u₁ using fin4_cases <;> induction v₂ using fin4_cases <;>
          first | (induction w using fin4_cases <;> exact absurd hw (by decide)) |
            (induction w using fin2_cases <;> exact absurd hw (by decide))
      · rename_i v₁ u₂
        refine ⟨fun h ↦ by simp [cycleListGraph_cons_adj, sum_adj] at h, fun ⟨z, hw⟩ ↦ ?_⟩
        induction z using twoC4All_cases <;> rename_i w <;>
          induction v₁ using fin4_cases <;> induction u₂ using fin4_cases <;>
          first | (induction w using fin4_cases <;> exact absurd hw (by decide)) |
            (induction w using fin2_cases <;> exact absurd hw (by decide))
      · rename_i v₁ v₂
        have hne : v₁ ≠ v₂ := fun h ↦ huv (congrArg Sum.inr (congrArg Sum.inl h))
        change (cycleGraph 4).Adj v₁ v₂ ↔ _
        constructor
        · intro hadj
          induction v₁ using fin4_cases <;> induction v₂ using fin4_cases
          all_goals first | exact absurd hadj (by decide) |
            exact ⟨.inl (.inl 2), by decide⟩ | exact ⟨.inr 0, by decide⟩ |
            exact ⟨.inr 1, by decide⟩
        · rintro ⟨z, hw⟩
          induction z using twoC4All_cases <;> rename_i w
          · induction v₁ using fin4_cases <;> induction v₂ using fin4_cases <;>
              induction w using fin4_cases <;>
              first | exact absurd rfl hne | exact absurd hw (by decide) | decide
          · induction v₁ using fin4_cases <;> induction v₂ using fin4_cases <;>
              induction w using fin4_cases <;>
              first | exact absurd rfl hne | exact absurd hw (by decide)
          · induction v₁ using fin4_cases <;> induction v₂ using fin4_cases <;>
              induction w using fin2_cases <;>
              first | exact absurd rfl hne | exact absurd hw (by decide) | decide
    · intro x i z hz
      induction x using twoC4Vert_cases <;> induction z using twoC4All_cases
      all_goals
        rename_i a b
        induction a using fin4_cases <;> induction i using fin2_cases <;>
          first | (induction b using fin4_cases <;> exact absurd hz (by decide)) |
            (induction b using fin2_cases <;> exact absurd hz (by decide))
    · intro i j hij z hz
      induction i using fin2_cases <;> induction j using fin2_cases <;>
        induction z using twoC4All_cases
      all_goals
        first | exact absurd rfl hij |
          (rename_i b; first | (induction b using fin4_cases <;> exact absurd hz (by decide)) |
            (induction b using fin2_cases <;> exact absurd hz (by decide)))
  have hntap : HasNTAP (Set.range twoC4Label) := by
    refine ⟨2, 3, by decide, ⟨.inl (.inl 0), rfl⟩, ⟨.inl (.inl 1), rfl⟩, ⟨.inl (.inl 2), rfl⟩, ?_⟩
    rintro ⟨z, h⟩
    induction z using twoC4All_cases <;> rename_i a
    · induction a using fin4_cases <;> exact absurd h (by decide)
    · induction a using fin4_cases <;> exact absurd h (by decide)
    · induction a using fin2_cases <;> exact absurd h (by decide)
  have hmax : ∀ v : CycleListVert [4, 4], twoC4Label (.inl v) < twoC4Label (.inr 1) :=
    twoC4Vert_cases (fun u ↦ by induction u using fin4_cases <;> decide)
      (fun v ↦ by induction v using fin4_cases <;> decide)
  have hno : ∀ u v : CycleListVert [4, 4], u ≠ v →
      twoC4Label (.inr 0) + twoC4Label (.inr 1) ≠
        twoC4Label (.inl u) + twoC4Label (.inl v) :=
    twoC4Vert_cases
      (fun u ↦ twoC4Vert_cases
        (fun v _ ↦ by induction u using fin4_cases <;> induction v using fin4_cases <;> decide)
        (fun v _ ↦ by induction u using fin4_cases <;> induction v using fin4_cases <;> decide))
      (fun u ↦ twoC4Vert_cases
        (fun v _ ↦ by induction u using fin4_cases <;> induction v using fin4_cases <;> decide)
        (fun v _ ↦ by induction u using fin4_cases <;> induction v using fin4_cases <;> decide))
  exact ⟨his, hntap, hmax, by decide, hno, rfl⟩

/-- `twoC4Label` is a valid `2`-isolate sum labelling of `cycleListGraph [4, 4] ⊕g ⊥₂`. -/
theorem isSumLabeling_twoC4Label :
    IsSumLabeling (cycleListGraph [4, 4] ⊕g (⊥ : SimpleGraph (Fin 2))) twoC4Label :=
  twoC4Label_props.1

/-- Complete characterization of `fig4AlgebraLabel x d`: the parametric `2C₄ + N₂` vertex
assignment is a valid sum labelling if and only if `(x, d) = (2 * c, 3 * c)` for some `c > 0`, i.e.
a positive multiple of `twoC4Label`. -/
theorem isSumLabeling_fig4AlgebraLabel_iff {x d : ℕ} :
    IsSumLabeling (cycleListGraph [4, 4] ⊕g (⊥ : SimpleGraph (Fin 2))) (fig4AlgebraLabel x d) ↔
      ∃ c : ℕ, 0 < c ∧ x = 2 * c ∧ d = 3 * c := by
  constructor
  · intro hf
    have hx : 0 < x := hf.pos (.inl (.inl 0))
    have hpos : d < 2 * x := by
      have h := hf.pos (.inl (.inr (.inl 3)))
      dsimp only [fig4AlgebraLabel, Sum.elim_inl, Sum.elim_inr] at h
      change 0 < 2 * x - d at h
      omega
    have hd : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      have hinj : (Sum.inl (.inl 0) : CycleListVert [4, 4] ⊕ Fin 2) = .inl (.inl 1) :=
        hf.injective (by
          dsimp only [fig4AlgebraLabel, Sum.elim_inl]
          change x = x + d
          omega)
      exact absurd hinj (by decide)
    have hne : x ≠ d := by
      intro hxd
      have hinj : (Sum.inl (.inl 2) : CycleListVert [4, 4] ⊕ Fin 2) = .inl (.inr (.inl 2)) :=
        hf.injective (by
          dsimp only [fig4AlgebraLabel, Sum.elim_inl, Sum.elim_inr]
          change x + 2 * d = 2 * x + d
          omega)
      exact absurd hinj (by decide)
    have hadj23 : (cycleListGraph [4, 4] ⊕g (⊥ : SimpleGraph (Fin 2))).Adj
        (.inl (.inr (.inl 2))) (.inl (.inr (.inl 3))) :=
      sum_adj_inl.mpr (sum_adj_inr.mpr (sum_adj_inl.mpr (by decide : (cycleGraph 4).Adj 2 3)))
    obtain ⟨z, hz⟩ := hf.exists_add_eq_of_adj hadj23
    have hz4 : 4 * x = fig4AlgebraLabel x d z := by
      dsimp only [fig4AlgebraLabel, Sum.elim_inl, Sum.elim_inr] at hz
      change (2 * x + d) + (2 * x - d) = fig4AlgebraLabel x d z at hz
      omega
    rcases z with (u | (v | e)) | i
    · have hmem : 4 * x ∈ ({x, x + d, x + 2 * d, x + 3 * d} : Set ℕ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        induction u using fin4_cases
        · exact Or.inl hz4
        · exact Or.inr (Or.inl hz4)
        · exact Or.inr (Or.inr (Or.inl hz4))
        · exact Or.inr (Or.inr (Or.inr hz4))
      exact (fig4_c4_algebra_uniqueness hx hd hpos hne hmem).2.2.2
    · exfalso
      induction v using fin4_cases
      · change 4 * x = 2 * x + 5 * d at hz4
        have hadj := hf.adj_of_add_eq
          (u := .inl (.inr (.inl 3))) (v := .inr 0) (w := .inr 1) (by decide) (by
            dsimp only [fig4AlgebraLabel, Sum.elim_inl, Sum.elim_inr]
            change (2 * x - d) + (4 * x + 4 * d) = 4 * x + 8 * d
            omega)
        simp [sum_adj] at hadj
      · change 4 * x = 2 * x + 3 * d at hz4
        have hadj := hf.adj_of_add_eq
          (u := .inl (.inl 0)) (v := .inl (.inr (.inl 3))) (w := .inl (.inl 2)) (by decide) (by
            dsimp only [fig4AlgebraLabel, Sum.elim_inl, Sum.elim_inr]
            change x + (2 * x - d) = x + 2 * d
            omega)
        simp [sum_adj, cycleListGraph_cons_adj] at hadj
      · change 4 * x = 2 * x + d at hz4
        omega
      · change 4 * x = 2 * x - d at hz4
        omega
    · exact e.elim
    · exfalso
      induction i using fin2_cases
      · change 4 * x = 4 * x + 4 * d at hz4; omega
      · change 4 * x = 4 * x + 8 * d at hz4; omega
  · rintro ⟨c, hc, rfl, rfl⟩
    have hfun : fig4AlgebraLabel (2 * c) (3 * c) = fun z ↦ c * twoC4Label z := by
      ext z
      rcases z with (u | (v | e)) | i
      · induction u using fin4_cases <;>
          dsimp only [fig4AlgebraLabel, twoC4Label, Sum.elim_inl] <;>
          [change 2 * c = c * 2; change 2 * c + 3 * c = c * 5;
            change 2 * c + 2 * (3 * c) = c * 8; change 2 * c + 3 * (3 * c) = c * 11] <;> omega
      · induction v using fin4_cases <;>
          dsimp only [fig4AlgebraLabel, twoC4Label, Sum.elim_inl, Sum.elim_inr] <;>
          [change 2 * (2 * c) + 5 * (3 * c) = c * 19;
            change 2 * (2 * c) + 3 * (3 * c) = c * 13;
            change 2 * (2 * c) + 3 * c = c * 7;
            change 2 * (2 * c) - 3 * c = c * 1] <;> omega
      · exact e.elim
      · induction i using fin2_cases <;>
          dsimp only [fig4AlgebraLabel, twoC4Label, Sum.elim_inr] <;>
          [change 4 * (2 * c) + 4 * (3 * c) = c * 20;
            change 4 * (2 * c) + 8 * (3 * c) = c * 32] <;> omega
    rw [hfun]
    exact isSumLabeling_twoC4Label.mul_const hc

/-- Concrete verification of `twoC4Label` (`(2, 5, 8, 11; 19, 13, 7, 1)` with isolates `(20, 32)`):
it is a valid `2`-isolate sum labelling of `2C₄ + N₂` containing the NTAP `2, 5, 8` with step
`3 ∉ Set.range twoC4Label`. -/
theorem isSumLabeling_fig5_twoC4 :
    IsSumLabeling (cycleListGraph [4, 4] ⊕g (⊥ : SimpleGraph (Fin 2))) twoC4Label ∧
    twoC4Label (.inr 0) = 20 ∧ twoC4Label (.inr 1) = 32 ∧
    2 ∈ Set.range twoC4Label ∧ 5 ∈ Set.range twoC4Label ∧ 8 ∈ Set.range twoC4Label ∧
    3 ∉ Set.range twoC4Label ∧ HasNTAP (Set.range twoC4Label) := by
  refine ⟨isSumLabeling_twoC4Label, rfl, rfl, ⟨.inl (.inl 0), rfl⟩, ⟨.inl (.inl 1), rfl⟩,
    ⟨.inl (.inl 2), rfl⟩, ?_, twoC4Label_props.2.1⟩
  rintro ⟨(u | (v | e)) | i, h⟩
  · induction u using fin4_cases <;> exact absurd h (by decide)
  · induction v using fin4_cases <;> exact absurd h (by decide)
  · exact e.elim
  · induction i using fin2_cases <;> exact absurd h (by decide)

/-- Applying `c4StepLabel` to `twoC4Label` at `(x, d) = (2, 3)` yields a valid `2`-isolate sum
labelling of `(cycleListGraph [4, 4] ⊕g cycleGraph 4) ⊕g ⊥₂` with cycle labels `(8, 20, 32, 44)`,
`(76, 52, 28, 4)`, and `(5, 3, 17, 15)` (`5 - 3 - 17 - 15 - 5` around the third `4`-cycle),
isolates `(80, 128)`, and `HasNTAP`. -/
theorem isSumLabeling_fig6_threeC4 :
    IsSumLabeling ((cycleListGraph [4, 4] ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2)))
      (c4StepLabel twoC4Label 2 3) ∧
    HasNTAP (Set.range (c4StepLabel twoC4Label 2 3)) ∧
    (∀ u : Fin 4, c4StepLabel twoC4Label 2 3 (.inl (.inl (.inl u))) = ![8, 20, 32, 44] u) ∧
    (∀ v : Fin 4,
      c4StepLabel twoC4Label 2 3 (.inl (.inl (.inr (.inl v)))) = ![76, 52, 28, 4] v) ∧
    (∀ w : Fin 4, c4StepLabel twoC4Label 2 3 (.inl (.inr w)) = ![5, 3, 17, 15] w) ∧
    c4StepLabel twoC4Label 2 3 (.inr 0) = 80 ∧
    c4StepLabel twoC4Label 2 3 (.inr 1) = 128 := by
  obtain ⟨his2, _, _, h2, h5, h8, h3not, _⟩ := isSumLabeling_fig5_twoC4
  have hstep := isSumLabeling_c4Step his2 (x := 2) (d := 3) (by decide) h2 h5 h8 h3not
  refine ⟨hstep.1, hstep.2, ?_, ?_, ?_, rfl, rfl⟩
  · intro u; induction u using fin4_cases <;> rfl
  · intro v; induction v using fin4_cases <;> rfl
  · intro w; induction w using fin4_cases <;> rfl

/-- Applying `c4StepLabel` twice starting from `twoC4Label` (first at `(2, 3)`, then at `(8, 12)`)
yields a valid `2`-isolate sum labelling of
`((cycleListGraph [4, 4] ⊕g cycleGraph 4) ⊕g cycleGraph 4) ⊕g ⊥₂` with cycle labels
`(32, 80, 128, 176)`, `(304, 208, 112, 16)`, `(20, 12, 68, 60)`, and `(17, 15, 65, 63)`, isolates
`(320, 512)`, and `HasNTAP`. -/
theorem isSumLabeling_fig7_fourC4 :
    IsSumLabeling (((cycleListGraph [4, 4] ⊕g cycleGraph 4) ⊕g cycleGraph 4) ⊕g
        (⊥ : SimpleGraph (Fin 2)))
      (c4StepLabel (c4StepLabel twoC4Label 2 3) 8 12) ∧
    HasNTAP (Set.range (c4StepLabel (c4StepLabel twoC4Label 2 3) 8 12)) ∧
    c4StepLabel (c4StepLabel twoC4Label 2 3) 8 12 (.inr 0) = 320 ∧
    c4StepLabel (c4StepLabel twoC4Label 2 3) 8 12 (.inr 1) = 512 := by
  obtain ⟨his2, _, _, _, _, _, h3not, _⟩ := isSumLabeling_fig5_twoC4
  have hstep1 := (isSumLabeling_fig6_threeC4).1
  have h8' : 8 ∈ Set.range (c4StepLabel twoC4Label 2 3) := ⟨.inl (.inl (.inl 0)), rfl⟩
  have h20' : 8 + 12 ∈ Set.range (c4StepLabel twoC4Label 2 3) := ⟨.inl (.inl (.inl 1)), rfl⟩
  have h32' : 8 + 2 * 12 ∈ Set.range (c4StepLabel twoC4Label 2 3) := ⟨.inl (.inl (.inl 2)), rfl⟩
  have h12not : 12 ∉ Set.range (c4StepLabel twoC4Label 2 3) := by
    rintro ⟨((u | (v | e)) | w) | i, h⟩
    · have hval : 4 * twoC4Label (.inl (.inl u)) = 12 := h
      exact h3not ⟨.inl (.inl u), by omega⟩
    · have hval : 4 * twoC4Label (.inl (.inr (.inl v))) = 12 := h
      exact h3not ⟨.inl (.inr (.inl v)), by omega⟩
    · exact e.elim
    · induction w using fin4_cases <;> exact absurd h (by decide)
    · have hval : 4 * twoC4Label (.inr i) = 12 := h
      exact h3not ⟨.inr i, by omega⟩
  have hstep2 := isSumLabeling_c4Step hstep1 (x := 8) (d := 12) (by decide) h8' h20' h32' h12not
  exact ⟨hstep2.1, hstep2.2, rfl, rfl⟩

/-- Inductive construction of a `2`-isolate sum labelling for `k` disjoint copies of `cycleGraph 4`
(`k ≥ 2`) satisfying `HasNTAP`, the path-extension invariants, and the range bound
`labelingRange f ≤ 2 * 2 ^ (2 * k)`. -/
theorem exists_isSumLabeling_cycleListGraph_four_replicate {k : ℕ} (hk : 2 ≤ k) :
    ∃ f : CycleListVert (List.replicate k 4) ⊕ Fin 2 → ℕ,
      IsSumLabeling (cycleListGraph (List.replicate k 4) ⊕g (⊥ : SimpleGraph (Fin 2))) f ∧
      HasNTAP (Set.range f) ∧
      (∀ v : CycleListVert (List.replicate k 4), f (.inl v) < f (.inr 1)) ∧
      f (.inr 0) < f (.inr 1) ∧
      (∀ u v : CycleListVert (List.replicate k 4), u ≠ v →
        f (.inr 0) + f (.inr 1) ≠ f (.inl u) + f (.inl v)) ∧
      labelingRange f ≤ 2 * 2 ^ (2 * k) := by
  have hmain : ∀ m : ℕ, ∃ f : CycleListVert (List.replicate (m + 2) 4) ⊕ Fin 2 → ℕ,
      IsSumLabeling (cycleListGraph (List.replicate (m + 2) 4) ⊕g (⊥ : SimpleGraph (Fin 2))) f ∧
      HasNTAP (Set.range f) ∧
      (∀ v : CycleListVert (List.replicate (m + 2) 4), f (.inl v) < f (.inr 1)) ∧
      f (.inr 0) < f (.inr 1) ∧
      (∀ u v : CycleListVert (List.replicate (m + 2) 4), u ≠ v →
        f (.inr 0) + f (.inr 1) ≠ f (.inl u) + f (.inl v)) ∧
      f (.inr 1) ≤ 2 * 2 ^ (2 * (m + 2)) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨his, hntap, hmax, hlt, hno, h32⟩ := twoC4Label_props
      exact ⟨twoC4Label, his, hntap, hmax, hlt, hno, by rw [h32]; decide⟩
    | succ m ih =>
      obtain ⟨f, hf, hntap, hmax, hlt, hno, hbound⟩ := ih
      obtain ⟨x, d, hd, hx, hxd, hx2d, hdnot⟩ := hntap
      let g := c4StepLabel f x d
      have hg_step := isSumLabeling_c4Step hf hd hx hxd hx2d hdnot
      have hinv := c4StepLabel_invariants hf hx hx2d hmax hlt hno
      obtain ⟨isoPerm⟩ := cycleListGraph_iso_of_perm (by
        simpa [List.replicate_succ] using
          (List.perm_append_singleton 4 (List.replicate (m + 2) 4)).symm)
      let isoCycle : cycleListGraph (List.replicate (m + 3) 4) ≃g
          (cycleListGraph (List.replicate (m + 2) 4) ⊕g cycleGraph 4) :=
        isoPerm.trans ((cycleListGraphAppendIso (List.replicate (m + 2) 4) [4]).trans
          (Iso.sumCongr Iso.refl (cycleListGraphSingletonIso 4)))
      let iso := Iso.sumCongr isoCycle (Iso.refl (G := (⊥ : SimpleGraph (Fin 2))))
      have hrange_eq : Set.range (g ∘ iso) = Set.range g := by
        ext n
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨iso.symm x, by simp⟩
      refine ⟨g ∘ iso, ((Iso.isSumLabeling_comp_iff iso)).mpr hg_step.1, hrange_eq ▸ hg_step.2,
        fun v ↦ hinv.1 (isoCycle v), hinv.2.1,
        fun u v huv ↦ hinv.2.2 (isoCycle u) (isoCycle v) (isoCycle.injective.ne huv), ?_⟩
      change 4 * f (.inr 1) ≤ 2 * 2 ^ (2 * (m + 3))
      have hpow : 2 * 2 ^ (2 * (m + 3)) = 4 * (2 * 2 ^ (2 * (m + 2))) := by
        rw [show 2 * (m + 3) = 2 * (m + 2) + 2 from by omega, Nat.pow_add]
        omega
      rw [hpow]
      omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨f, hf, hntap, hmax, hlt, hno, hbound⟩ := hmain m
  refine ⟨f, hf, hntap, hmax, hlt, hno, ?_⟩
  rw [labelingRange_le_iff]
  rintro (u | i) (v | j)
  · have := hmax u; omega
  · have := hmax u; omega
  · induction i using fin2_cases <;> omega
  · induction i using fin2_cases <;> omega

/-- Every disjoint union of `k ≥ 2` copies of `cycleGraph 4` has sum number `2`. -/
theorem sumNumber_cycleListGraph_four_replicate {k : ℕ} (hk : 2 ≤ k) :
    sumNumber (cycleListGraph (List.replicate k 4)) = 2 := by
  obtain ⟨f, hf, _⟩ := exists_isSumLabeling_cycleListGraph_four_replicate hk
  refine le_antisymm (sumNumber_le_of_isSumLabeling hf)
    (two_le_sumNumber_cycleListGraph ?_ fun n hn ↦ by
      rw [List.mem_replicate] at hn; omega)
  intro hnil
  have hlen : (List.replicate k 4).length = 0 := by rw [hnil]; rfl
  simp at hlen
  omega

/-- For every `k ≥ 2`, `cycleListGraph (List.replicate k 4)` has sum number `2` and admits a
sum-optimal `2`-isolate sum labelling satisfying `HasNTAP` with range at most `2 * 2^(2k)`
(`= 2 * 2^(n/2)` for `n = 4k` vertices). -/
theorem sumNumber_kC4_eq_two_with_ntap_and_range {k : ℕ} (hk : 2 ≤ k) :
    sumNumber (cycleListGraph (List.replicate k 4)) = 2 ∧
    ∃ f : CycleListVert (List.replicate k 4) ⊕ Fin 2 → ℕ,
      IsSumLabeling (cycleListGraph (List.replicate k 4) ⊕g (⊥ : SimpleGraph (Fin 2))) f ∧
      HasNTAP (Set.range f) ∧
      labelingRange f ≤ 2 * 2 ^ (2 * k) := by
  obtain ⟨f, hf, hntap, _, _, _, hrange⟩ := exists_isSumLabeling_cycleListGraph_four_replicate hk
  exact ⟨sumNumber_cycleListGraph_four_replicate hk, f, hf, hntap, hrange⟩

end OptimalKC4

/-! ### 4. General `G + C₄` Extension and `C₃ + C₄` Example -/

section ExtensionAndC3C4

/-- If a finite graph `G` satisfies `G.minDegree = 2` and `G.sumNumber = 2`, witnessed by a
sum-optimal labelling `f` of `G ⊕g ⊥_{G.sumNumber}` whose label set satisfies `HasNTAP`, then
`(G ⊕g cycleGraph 4).sumNumber = 2` and `(G ⊕g cycleGraph 4) ⊕g ⊥₂` admits a sum-optimal
`2`-isolate sum labelling whose label set also satisfies `HasNTAP`. -/
theorem sumOptimal_extension_cycleGraph_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : G.minDegree = 2) (hsum : sumNumber G = 2)
    {f : V ⊕ Fin (sumNumber G) → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin (sumNumber G)))) f)
    (hntap : HasNTAP (Set.range f)) :
    sumNumber (G ⊕g cycleGraph 4) = 2 ∧
    ∃ f' : (V ⊕ Fin 4) ⊕ Fin 2 → ℕ,
      IsSumLabeling ((G ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2))) f' ∧
      HasNTAP (Set.range f') := by
  let iso : G ⊕g (⊥ : SimpleGraph (Fin 2)) ≃g G ⊕g (⊥ : SimpleGraph (Fin (sumNumber G))) :=
    Iso.sumCongr Iso.refl ⟨finCongr hsum.symm, fun {a b} ↦ by simp⟩
  let f₂ : V ⊕ Fin 2 → ℕ := f ∘ iso
  have hf₂ : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f₂ :=
    ((Iso.isSumLabeling_comp_iff iso)).mpr hf
  have hrange_eq : Set.range f₂ = Set.range f := by
    ext n
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨iso x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨iso.symm y, by simp [f₂, hy]⟩⟩
  obtain ⟨x, d, hd, hx, hxd, hx2d, hdnot⟩ := hrange_eq.symm ▸ hntap
  have hstep := isSumLabeling_c4Step hf₂ hd hx hxd hx2d hdnot
  refine ⟨le_antisymm (sumNumber_le_of_isSumLabeling hstep.1) ?_,
    c4StepLabel f₂ x d, hstep.1, hstep.2⟩
  have : Nonempty (V ⊕ Fin 4) := ⟨.inr 0⟩
  obtain ⟨w, hw⟩ := (G ⊕g cycleGraph 4).exists_minimal_degree_vertex
  have hdeg2 : 2 ≤ (G ⊕g cycleGraph 4).minDegree := by
    rw [hw]
    rcases w with v | u
    · have hdeg_inl : (G ⊕g cycleGraph 4).degree (.inl v) = G.degree v := by
        rw [← ncard_neighborSet, ← ncard_neighborSet]
        have him : (G ⊕g cycleGraph 4).neighborSet (.inl v) = Sum.inl '' G.neighborSet v := by
          ext (x | y) <;> simp [mem_neighborSet]
        rw [him, Set.ncard_image_of_injective _ Sum.inl_injective]
      rw [hdeg_inl]
      exact hmin ▸ G.minDegree_le_degree v
    · have hdeg_inr : (G ⊕g cycleGraph 4).degree (.inr u) = (cycleGraph 4).degree u := by
        rw [← ncard_neighborSet, ← ncard_neighborSet]
        have him : (G ⊕g cycleGraph 4).neighborSet (.inr u) =
            Sum.inr '' (cycleGraph 4).neighborSet u := by
          ext (x | y) <;> simp [mem_neighborSet]
        rw [him, Set.ncard_image_of_injective _ Sum.inr_injective]
      rw [hdeg_inr]
      exact (cycleGraph_degree_three_le (n := 1) (v := u)).ge
  exact hdeg2.trans (minDegree_le_sumNumber (G ⊕g cycleGraph 4))

/-- Concrete `2`-isolate sum labelling `(1, 3, 4; 5, 7)` of `cycleGraph 3 ⊕g ⊥₂` containing the
NTAP `(1, 3, 5)` with step `2 ∉ Set.range c3BaseLabel`. -/
@[expose]
def c3BaseLabel : Fin 3 ⊕ Fin 2 → ℕ := Sum.elim ![1, 3, 4] ![5, 7]

/-- Definitional equation for `c3BaseLabel`. -/
theorem c3BaseLabel_def : c3BaseLabel = Sum.elim ![1, 3, 4] ![5, 7] := rfl

@[simp]
theorem c3BaseLabel_inr (i : Fin 2) : c3BaseLabel (.inr i) = ![5, 7] i := rfl

/-- `c3BaseLabel` is a valid `2`-isolate sum labelling of `cycleGraph 3 ⊕g ⊥₂`. -/
theorem isSumLabeling_c3BaseLabel :
    IsSumLabeling (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2))) c3BaseLabel := by
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (u | i)
    · fin_cases u <;> decide
    · fin_cases i <;> decide
  · rintro (u | i) (v | j) heq
    · fin_cases u <;> fin_cases v <;> simp_all [c3BaseLabel_def]
    · fin_cases u <;> fin_cases j <;> simp_all [c3BaseLabel_def]
    · fin_cases i <;> fin_cases v <;> simp_all [c3BaseLabel_def]
    · fin_cases i <;> fin_cases j <;> simp_all [c3BaseLabel_def]
  · intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first | exact absurd rfl huv | decide
  · intro u i z
    fin_cases u <;> fin_cases i <;> rcases z with w | j <;>
      first | (fin_cases w <;> simp [c3BaseLabel_def]) | (fin_cases j <;> simp [c3BaseLabel_def])
  · intro i j hij z
    fin_cases i <;> fin_cases j <;> rcases z with w | m <;>
      first | exact absurd rfl hij | (fin_cases w <;> simp [c3BaseLabel_def]) |
        (fin_cases m <;> simp [c3BaseLabel_def])

/-- Isolate-ordering, difference, and `HasNTAP` invariants for `c3BaseLabel`. -/
theorem c3BaseLabel_invariants :
    (∀ u : Fin 3, c3BaseLabel (.inl u) < c3BaseLabel (.inr 0)) ∧
    c3BaseLabel (.inr 0) < c3BaseLabel (.inr 1) ∧
    c3BaseLabel (.inr 1) - c3BaseLabel (.inr 0) ∉ Set.range (c3BaseLabel ∘ Sum.inl) ∧
    c3BaseLabel (.inr 1) ≠ 2 * c3BaseLabel (.inr 0) ∧
    HasNTAP (Set.range c3BaseLabel) := by
  refine ⟨fun u ↦ by fin_cases u <;> decide, by decide, ?_, by decide, ?_⟩
  · rintro ⟨u, h⟩; fin_cases u <;> simp [c3BaseLabel_def] at h
  · refine ⟨1, 2, by decide, ⟨.inl 0, rfl⟩, ⟨.inl 1, rfl⟩, ⟨.inr 0, rfl⟩, ?_⟩
    rintro ⟨u | i, h⟩
    · fin_cases u <;> simp [c3BaseLabel_def] at h
    · fin_cases i <;> simp [c3BaseLabel_def] at h

/-- Labelling `cycleGraph 3` by `(4, 12, 16)`, `cycleGraph 4` by `(1, 3, 9, 11)`, and two isolated
vertices by `(20, 28)` yields a valid `2`-isolate sum labelling of
`(cycleGraph 3 ⊕g cycleGraph 4) ⊕g ⊥₂`, obtained by applying `c4StepLabel` to `c3BaseLabel` at
`(x, d) = (1, 2)` up to reversing the first and second halves of the `4`-cycle. -/
theorem isSumLabeling_c3_sum_c4_example :
    IsSumLabeling ((cycleGraph 3 ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2)))
      (Sum.elim (Sum.elim ![4, 12, 16] ![1, 3, 9, 11]) ![20, 28]) := by
  have hstep := isSumLabeling_c4Step isSumLabeling_c3BaseLabel (x := 1) (d := 2) (by decide)
    ⟨.inl 0, rfl⟩ ⟨.inl 1, rfl⟩ ⟨.inr 0, rfl⟩ (by
      rintro ⟨u | i, h⟩
      · fin_cases u <;> simp [c3BaseLabel_def] at h
      · fin_cases i <;> simp [c3BaseLabel_def] at h)
  let eSwap : (cycleGraph 3 ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2)) ≃g
      (cycleGraph 3 ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2)) :=
    Iso.sumCongr (Iso.sumCongr Iso.refl
      { toEquiv := Equiv.swap 0 1 * Equiv.swap 2 3
        map_rel_iff' := fun {a b} ↦ by
          induction a using fin4_cases <;> induction b using fin4_cases <;> decide })
      Iso.refl
  have hEq : c4StepLabel c3BaseLabel 1 2 ∘ eSwap =
      Sum.elim (Sum.elim ![4, 12, 16] ![1, 3, 9, 11]) ![20, 28] := by
    ext x
    rcases x with (u | v) | i
    · fin_cases u <;> rfl
    · induction v using fin4_cases <;> decide
    · fin_cases i <;> rfl
  exact hEq ▸ ((Iso.isSumLabeling_comp_iff eSwap)).mpr hstep.1

end ExtensionAndC3C4

end Papers.arxiv_2301_02178
