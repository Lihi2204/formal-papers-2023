/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marine Cases-Thomas, "On a question of Matt Baker regarding the dollar game", arXiv:2308.12787
(staged source 2023-08-24), https://arxiv.org/abs/2308.12787. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.ChipFiring.Basic
public import PaperLib.Combinatorics.ChipFiring.LeastAction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Lower Bound and Dollar-Game / Chip-Firing Equivalence

This module formalizes the dollar-game/chip-firing equivalence table, Lemma 1 (Least action
principle), Lemma 2 (minimum kernel-shift lower bound), and Theorem 1
(the $M_{\min} \ge M_0 / (n - 1)$ lower bound) of Marine Cases-Thomas, *On a question of Matt Baker
regarding the dollar game* (`arXiv:2308.12787`).

## Main declarations

* `Papers.arxiv_2308_12787.dollar_effective_iff_dual_stable`,
  `Papers.arxiv_2308_12787.dollar_borrow_on_debt_iff_dual_lend_ge_degree`,
  `Papers.arxiv_2308_12787.borrowing_binge_iff_greedy_chip_firing`,
  `Papers.arxiv_2308_12787.riemann_roch_removable_addable_duality`: the dollar-game /
  chip-firing duality correspondences via $C \mapsto K_G - C$.
* `Papers.arxiv_2308_12787.least_action_principle`: Lemma 1 (Least action principle for greedy
  chip-firing).
* `Papers.arxiv_2308_12787.firingNorm_le_card_sub_one_mul_of_connected`,
  `Papers.arxiv_2308_12787.div_card_sub_one_le_firingNorm_rat_of_connected`,
  `Papers.arxiv_2308_12787.lemma_two_rat`, `Papers.arxiv_2308_12787.lemma_two_real`:
  Lemma 2 ($L^1$-norm bound under $\ker \Delta$ shifts).
* `Papers.arxiv_2308_12787.card_sub_one_mul_divisorDist_ge_of_isGreedy`,
  `Papers.arxiv_2308_12787.main_theorem_chip_firing_rat`,
  `Papers.arxiv_2308_12787.main_theorem_chip_firing_real`,
  `Papers.arxiv_2308_12787.main_theorem_chip_firing_minStableDist_real`,
  `Papers.arxiv_2308_12787.main_theorem_dollar_game_rat`,
  `Papers.arxiv_2308_12787.main_theorem_dollar_game_real`,
  `Papers.arxiv_2308_12787.main_theorem_dollar_game_minEffectiveDist_real`: Theorem 1 in both
  the chip-firing and dollar-game formulations.

## Source correspondence

Corresponds to `Main.tex` (compiled text prior to
`\end{document}`):
* Lines 166--171, 185--228 (Definitions and Dollar Game / Chip-Firing Equivalence Table):
  `Papers.arxiv_2308_12787.dollar_effective_iff_dual_stable`,
  `Papers.arxiv_2308_12787.dollar_borrow_on_debt_iff_dual_lend_ge_degree`,
  `Papers.arxiv_2308_12787.borrowing_binge_iff_greedy_chip_firing`,
  `Papers.arxiv_2308_12787.riemann_roch_removable_addable_duality`.
* Lemma 1 (Least action principle, lines 245--248):
  `Papers.arxiv_2308_12787.least_action_principle`.
* Lemma 2 (Kernel-shift lower bound, lines 251--253):
  `Papers.arxiv_2308_12787.firingNorm_le_card_sub_one_mul_of_connected`,
  `Papers.arxiv_2308_12787.div_card_sub_one_le_firingNorm_rat_of_connected`,
  `Papers.arxiv_2308_12787.lemma_two_rat`, `Papers.arxiv_2308_12787.lemma_two_real`.
* Theorem 1 (Main theorem, lines 28, 164, 234--239):
  `Papers.arxiv_2308_12787.card_sub_one_mul_divisorDist_ge_of_isGreedy`,
  `Papers.arxiv_2308_12787.main_theorem_chip_firing_rat`,
  `Papers.arxiv_2308_12787.main_theorem_chip_firing_real`,
  `Papers.arxiv_2308_12787.main_theorem_chip_firing_minStableDist_real`,
  `Papers.arxiv_2308_12787.main_theorem_dollar_game_rat`,
  `Papers.arxiv_2308_12787.main_theorem_dollar_game_real`,
  `Papers.arxiv_2308_12787.main_theorem_dollar_game_minEffectiveDist_real`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_12787

open Finset SimpleGraph

/-! ### 1. Dollar-Game and Chip-Firing Equivalence Table -/

section DollarChipDuality

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A divisor `C` is effective in the dollar game iff `K_G - C` is stable in chip-firing. -/
theorem dollar_effective_iff_dual_stable (C : V → ℤ) :
    IsEffectiveDivisor C ↔ G.IsStableDivisor (G.canonicalStableDivisor - C) :=
  (G.isStableDivisor_canonicalStableDivisor_sub_iff C).symm

/-- Vertex `i` is in debt (`C i < 0`) in the dollar game iff `K_G - C` has at least `G.degree i`
chips at vertex `i`. -/
theorem dollar_borrow_on_debt_iff_dual_lend_ge_degree (C : V → ℤ) (i : V) :
    C i < 0 ↔ (G.degree i : ℤ) ≤ (G.canonicalStableDivisor - C) i := by
  rw [Pi.sub_apply, G.canonicalStableDivisor_apply]
  omega

/-- A borrowing binge sequence from `C` in the dollar game is precisely a greedy lending sequence
from `K_G - C` in chip-firing. -/
theorem borrowing_binge_iff_greedy_chip_firing [DecidableEq V] (C : V → ℤ) (l : List V) :
    G.IsBorrowingBingeSeq C l ↔ G.IsGreedyLendingSeq (G.canonicalStableDivisor - C) l :=
  G.isBorrowingBingeSeq_iff_isGreedyLendingSeq_canonicalStableDivisor_sub C l

/-- Riemann--Roch duality row: removing an effective divisor `E` from `C` keeps an effective
divisor in the linear equivalence class iff adding `E` to `K_G - C` keeps a stable divisor in the
linear equivalence class. -/
theorem riemann_roch_removable_addable_duality [DecidableEq V] (C E : V → ℤ) :
    (∃ D' : V → ℤ, G.DivisorEquiv (C - E) D' ∧ IsEffectiveDivisor D') ↔
      (∃ X' : V → ℤ, G.DivisorEquiv ((G.canonicalStableDivisor - C) + E) X' ∧
        G.IsStableDivisor X') := by
  have hsub : G.canonicalStableDivisor - (C - E) = (G.canonicalStableDivisor - C) + E := by
    ext i
    simp [Pi.sub_apply, Pi.add_apply]
    ring
  constructor
  · rintro ⟨D', hCD', hD'⟩
    refine ⟨G.canonicalStableDivisor - D', ?_,
      (G.isStableDivisor_canonicalStableDivisor_sub_iff D').mpr hD'⟩
    rw [← hsub]
    exact (G.divisorEquiv_canonicalStableDivisor_sub_iff (C - E) D').mpr hCD'
  · rintro ⟨X', hCX', hX'⟩
    refine ⟨G.canonicalStableDivisor - X', ?_,
      (G.isEffectiveDivisor_canonicalStableDivisor_sub_iff X').mpr hX'⟩
    rw [← hsub] at hCX'
    exact (G.divisorEquiv_canonicalStableDivisor_sub_iff (C - E)
      (G.canonicalStableDivisor - X')).mp (by simpa [sub_sub_cancel] using hCX')

end DollarChipDuality

/-! ### 2. Lemma 1 (Least Action Principle) and Lemma 2 (Kernel-Shift Bound) -/

section Lemmas

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Least action principle: if `l` is a greedy lending sequence from `C` on a finite simple
graph `G`, and `v₁ ≥ 0` reaches a stable divisor `G.chipFire C v₁`, then `firingVector l ≤ v₁`
coordinatewise. -/
theorem least_action_principle (C : V → ℤ) (l : List V) (hl : G.IsGreedyLendingSeq C l)
    (v₁ : V → ℤ) (hv₁ : ∀ i, 0 ≤ v₁ i) (hX₁ : G.IsStableDivisor (G.chipFire C v₁)) :
    ∀ i : V, firingVector l i ≤ v₁ i :=
  hl.firingVector_le_of_isStableDivisor hv₁ hX₁

/-- Kernel-shift `ℓ¹` lower bound (integer division-free form): on a connected finite simple
graph `G`, if `v ≥ 0` has at least one zero coordinate and `G.chipFire C v = X`, then any vector
`v'` with `G.chipFire C v' = X` obeys `firingNorm v ≤ (Fintype.card V - 1) * firingNorm v'`. -/
theorem firingNorm_le_card_sub_one_mul_of_connected (hG : G.Connected) {C X v v' : V → ℤ}
    (hv_nonneg : ∀ i, 0 ≤ v i) (hv_zero : ∃ i₀ : V, v i₀ = 0)
    (hv_reach : G.chipFire C v = X) (hv'_reach : G.chipFire C v' = X) :
    firingNorm v ≤ (Fintype.card V - 1) * firingNorm v' := by
  have heq : G.chipFire C v = G.chipFire C v' := hv_reach.trans hv'_reach.symm
  obtain ⟨c, hc⟩ := hG.chipFire_eq_iff.mp heq
  obtain ⟨i₀, hi₀⟩ := hv_zero
  have hci₀ : v' i₀ = -c := by
    have := congrFun hc i₀
    simp only [Pi.add_apply, hi₀] at this
    omega
  have hcoord : ∀ j : V, (v j).natAbs ≤ (v' j).natAbs + (v' i₀).natAbs := fun j ↦ by
    have hj := congrFun hc j
    simp only [Pi.add_apply] at hj
    have hnn := hv_nonneg j
    omega
  by_cases hcard : Fintype.card V ≤ 1
  · have hsub : ∀ j : V, j = i₀ := fun j ↦ by
      by_contra hne
      have h2 : 2 ≤ Fintype.card V :=
        Fintype.one_lt_card_iff.mpr ⟨j, i₀, hne⟩
      omega
    have hv0 : v = 0 := funext fun j ↦ (hsub j).symm ▸ hi₀
    simp [hv0]
  · have hcard2 : 2 ≤ Fintype.card V := by omega
    have h1 : 1 ≤ Fintype.card V - 1 := by omega
    have hv_sum : firingNorm v = ∑ j ∈ Finset.univ.erase i₀, (v j).natAbs := by
      rw [firingNorm_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ (v j).natAbs) (mem_univ i₀),
        hi₀, Int.natAbs_zero, zero_add]
    have herase_card : (Finset.univ.erase i₀).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ i₀), Finset.card_univ]
    have hv'_split :
        firingNorm v' = (v' i₀).natAbs + ∑ j ∈ Finset.univ.erase i₀, (v' j).natAbs := by
      rw [firingNorm_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ (v' j).natAbs) (mem_univ i₀)]
    calc
      firingNorm v = ∑ j ∈ Finset.univ.erase i₀, (v j).natAbs := hv_sum
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, ((v' j).natAbs + (v' i₀).natAbs) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (∑ j ∈ Finset.univ.erase i₀, (v' j).natAbs) + (Fintype.card V - 1) * (v' i₀).natAbs := by
          rw [Finset.sum_add_distrib, Finset.sum_const, herase_card, smul_eq_mul]
      _ ≤ (Fintype.card V - 1) * (∑ j ∈ Finset.univ.erase i₀, (v' j).natAbs) +
            (Fintype.card V - 1) * (v' i₀).natAbs :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
      _ = (Fintype.card V - 1) * firingNorm v' := by
          rw [← Nat.mul_add, hv'_split, Nat.add_comm]

/-- Kernel-shift `ℓ¹` lower bound (rational form for any equivalent path): on a connected finite
simple graph `G` with `2 ≤ Fintype.card V`, if `v ≥ 0` has at least one zero coordinate and
`G.chipFire C v = X`, then any `v'` with `G.chipFire C v' = X` satisfies
`(firingNorm v : ℚ) / (Fintype.card V - 1 : ℚ) ≤ firingNorm v'`. -/
theorem div_card_sub_one_le_firingNorm_rat_of_connected (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) {C X v v' : V → ℤ} (hv_nonneg : ∀ i, 0 ≤ v i)
    (hv_zero : ∃ i₀ : V, v i₀ = 0) (hv_reach : G.chipFire C v = X)
    (hv'_reach : G.chipFire C v' = X) :
    (firingNorm v : ℚ) / ((Fintype.card V : ℚ) - 1) ≤ (firingNorm v' : ℚ) := by
  have hmul := firingNorm_le_card_sub_one_mul_of_connected hG hv_nonneg hv_zero hv_reach hv'_reach
  have hpos : (0 : ℚ) < (Fintype.card V : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hpos]
  have hcast : (firingNorm v : ℚ) ≤
      ((Fintype.card V - 1 : ℕ) : ℚ) * (firingNorm v' : ℚ) := by
    exact_mod_cast hmul
  have hcard : ((Fintype.card V - 1 : ℕ) : ℚ) = (Fintype.card V : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcard] at hcast
  linarith

/-- Kernel-shift `ℓ¹` lower bound (`ℚ` shortest-path form): on a connected finite simple graph `G`
with `2 ≤ Fintype.card V`, if `v ≥ 0` has at least one zero coordinate and `G.chipFire C v = X`,
then any shortest path `v'` from `C` to `X` satisfies
`(firingNorm v : ℚ) / ((Fintype.card V : ℚ) - 1) ≤ (firingNorm v' : ℚ)`. -/
theorem lemma_two_rat (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (C X v v' : V → ℤ)
    (hv_nonneg : ∀ i, 0 ≤ v i) (hv_zero : ∃ i₀ : V, v i₀ = 0)
    (hv_reach : G.chipFire C v = X) (hv'_shortest : G.IsShortestPath C X v') :
    (firingNorm v : ℚ) / ((Fintype.card V : ℚ) - 1) ≤ (firingNorm v' : ℚ) :=
  div_card_sub_one_le_firingNorm_rat_of_connected hG hn hv_nonneg hv_zero hv_reach hv'_shortest.1

/-- Kernel-shift `ℓ¹` lower bound (`ℝ` shortest-path form): on a connected finite simple graph `G`
with `2 ≤ Fintype.card V`, if `v ≥ 0` has at least one zero coordinate and `G.chipFire C v = X`,
then any shortest path `v'` from `C` to `X` satisfies
`(firingNorm v : ℝ) / ((Fintype.card V : ℝ) - 1) ≤ (firingNorm v' : ℝ)`. -/
theorem lemma_two_real (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (C X v v' : V → ℤ)
    (hv_nonneg : ∀ i, 0 ≤ v i) (hv_zero : ∃ i₀ : V, v i₀ = 0)
    (hv_reach : G.chipFire C v = X) (hv'_shortest : G.IsShortestPath C X v') :
    (firingNorm v : ℝ) / ((Fintype.card V : ℝ) - 1) ≤ (firingNorm v' : ℝ) := by
  have hq := lemma_two_rat hG hn C X v v' hv_nonneg hv_zero hv_reach hv'_shortest
  have hr : (((firingNorm v : ℚ) / ((Fintype.card V : ℚ) - 1) : ℚ) : ℝ) ≤
      ((firingNorm v' : ℚ) : ℝ) := Rat.cast_mono hq
  simpa using hr

end Lemmas

/-! ### 3. Main Theorem (Chip-Firing and Dollar-Game Forms) -/

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- General stable-target integer form of the chip-firing lower bound: on a connected finite
simple graph `G`, if `l` is a greedy lending sequence from `C` and `X` is any reachable stable
divisor, then `firingNorm (firingVector l) ≤ (Fintype.card V - 1) * G.divisorDist C X`. -/
theorem card_sub_one_mul_divisorDist_ge_of_isGreedy_of_isStable (hG : G.Connected)
    {C : V → ℤ} {l : List V} (hl : G.IsGreedyLendingSeq C l)
    {X : V → ℤ} (hCX : G.DivisorEquiv C X) (hX : G.IsStableDivisor X) :
    firingNorm (firingVector l) ≤ (Fintype.card V - 1) * G.divisorDist C X := by
  obtain ⟨v', hv'_reach, hv'_norm⟩ := hCX.exists_chipFire_eq_and_firingNorm_eq_divisorDist
  let _ : Nonempty V := hG.nonempty
  obtain ⟨i₀, _, hi₀min⟩ := Finset.univ.exists_min_image v' Finset.univ_nonempty
  let k : ℤ := v' i₀
  let v₁ : V → ℤ := fun j ↦ v' j - k
  have hv₁_nonneg : ∀ j : V, 0 ≤ v₁ j := fun j ↦ sub_nonneg.mpr (hi₀min j (mem_univ j))
  have hv₁_zero : ∃ j : V, v₁ j = 0 := ⟨i₀, sub_self k⟩
  have hv₁_add : v₁ + (fun _ ↦ k) = v' := by
    ext j
    simp [v₁]
  have hv₁_reach : G.chipFire C v₁ = X := by
    rw [← G.chipFire_add_const C v₁ k, hv₁_add, hv'_reach]
  have hleast : ∀ j : V, firingVector l j ≤ v₁ j :=
    least_action_principle C l hl v₁ hv₁_nonneg (hv₁_reach ▸ hX)
  have hnorm_le : firingNorm (firingVector l) ≤ firingNorm v₁ :=
    firingNorm_le_of_nonneg_of_le (firingVector_nonneg l) hleast
  have hlem2 : firingNorm v₁ ≤ (Fintype.card V - 1) * firingNorm v' :=
    firingNorm_le_card_sub_one_mul_of_connected hG hv₁_nonneg hv₁_zero hv₁_reach hv'_reach
  rw [← hv'_norm]
  exact hnorm_le.trans hlem2

/-- Integer division-free chip-firing lower bound: on a connected finite simple graph `G`, if `l`
is a greedy lending sequence from `C`, then any closest stable divisor `C_star` satisfies
`firingNorm (firingVector l) ≤ (Fintype.card V - 1) * G.divisorDist C C_star`. -/
theorem card_sub_one_mul_divisorDist_ge_of_isGreedy (hG : G.Connected)
    {C : V → ℤ} {l : List V} (hl : G.IsGreedyLendingSeq C l)
    {C_star : V → ℤ} (hC_star : G.IsClosestStableDivisor C C_star) :
    firingNorm (firingVector l) ≤ (Fintype.card V - 1) * G.divisorDist C C_star :=
  card_sub_one_mul_divisorDist_ge_of_isGreedy_of_isStable hG hl hC_star.1 hC_star.2.1

/-- Chip-firing lower bound (`ℚ` form): on a connected finite simple graph `G` with
`2 ≤ Fintype.card V`, if `l` is a greedy lending sequence from `C`, then any closest stable
divisor `C_star` has distance at least `firingNorm (firingVector l) / (Fintype.card V - 1)`. -/
theorem main_theorem_chip_firing_rat (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (C : V → ℤ) (l : List V) (hl : G.IsGreedyLendingSeq C l)
    (C_star : V → ℤ) (hC_star : G.IsClosestStableDivisor C C_star) :
    (firingNorm (firingVector l) : ℚ) / ((Fintype.card V : ℚ) - 1) ≤
      (G.divisorDist C C_star : ℚ) := by
  have hmul := card_sub_one_mul_divisorDist_ge_of_isGreedy hG hl hC_star
  have hpos : (0 : ℚ) < (Fintype.card V : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hpos]
  have hcast : (firingNorm (firingVector l) : ℚ) ≤
      ((Fintype.card V - 1 : ℕ) : ℚ) * (G.divisorDist C C_star : ℚ) := by
    exact_mod_cast hmul
  have hcard : ((Fintype.card V - 1 : ℕ) : ℚ) = (Fintype.card V : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcard] at hcast
  linarith

/-- Chip-firing lower bound (`ℝ` form): on a connected finite simple graph `G` with
`2 ≤ Fintype.card V`, if `l` is a greedy lending sequence from `C`, then any closest stable
divisor `C_star` has distance at least `firingNorm (firingVector l) / (Fintype.card V - 1)`. -/
theorem main_theorem_chip_firing_real (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (C : V → ℤ) (l : List V) (hl : G.IsGreedyLendingSeq C l)
    (C_star : V → ℤ) (hC_star : G.IsClosestStableDivisor C C_star) :
    (firingNorm (firingVector l) : ℝ) / ((Fintype.card V : ℝ) - 1) ≤
      (G.divisorDist C C_star : ℝ) := by
  have hq := main_theorem_chip_firing_rat hG hn C l hl C_star hC_star
  have hr : (((firingNorm (firingVector l) : ℚ) / ((Fintype.card V : ℚ) - 1) : ℚ) : ℝ) ≤
      ((G.divisorDist C C_star : ℚ) : ℝ) := Rat.cast_mono hq
  simpa using hr

/-- Chip-firing lower bound (`minStableDist` `ℝ` form): on a connected finite simple graph `G`
with `2 ≤ Fintype.card V`, if `l` is a greedy lending sequence from `C`, then
`(firingNorm (firingVector l) : ℝ) / ((Fintype.card V : ℝ) - 1) ≤ (G.minStableDist C : ℝ)`. -/
theorem main_theorem_chip_firing_minStableDist_real (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (C : V → ℤ) (l : List V) (hl : G.IsGreedyLendingSeq C l) :
    (firingNorm (firingVector l) : ℝ) / ((Fintype.card V : ℝ) - 1) ≤
      (G.minStableDist C : ℝ) := by
  have hex : ∃ X : V → ℤ, G.DivisorEquiv C X ∧ G.IsStableDivisor X :=
    ⟨G.chipFire C (firingVector l), ⟨firingVector l, rfl⟩, hl.2⟩
  obtain ⟨C_star, hC_star⟩ := G.exists_isClosestStableDivisor_of_exists hex
  rw [← hC_star.divisorDist_eq_minStableDist]
  exact main_theorem_chip_firing_real hG hn C l hl C_star hC_star

/-- Dollar-game lower bound (`ℚ` form): on a connected finite simple graph `G` with
`2 ≤ Fintype.card V`, if `l` is a borrowing binge sequence from `C`, then any closest effective
divisor `E_star` has distance at least `firingNorm (firingVector l) / (Fintype.card V - 1)`. -/
theorem main_theorem_dollar_game_rat (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (C : V → ℤ) (l : List V) (hl : G.IsBorrowingBingeSeq C l)
    (E_star : V → ℤ) (hE_star : G.IsClosestEffectiveDivisor C E_star) :
    (firingNorm (firingVector l) : ℚ) / ((Fintype.card V : ℚ) - 1) ≤
      (G.divisorDist C E_star : ℚ) := by
  have hl' := (G.isBorrowingBingeSeq_iff_isGreedyLendingSeq_canonicalStableDivisor_sub C l).mp hl
  have hE' := (G.isClosestStableDivisor_canonicalStableDivisor_sub_iff C E_star).mpr hE_star
  simpa [divisorDist_canonicalStableDivisor_sub] using
    main_theorem_chip_firing_rat hG hn (G.canonicalStableDivisor - C) l hl'
      (G.canonicalStableDivisor - E_star) hE'

/-- Dollar-game lower bound (`ℝ` form): on a connected finite simple graph `G` with
`2 ≤ Fintype.card V`, if `l` is a borrowing binge sequence from `C`, then any closest effective
divisor `E_star` has distance at least `firingNorm (firingVector l) / (Fintype.card V - 1)`. -/
theorem main_theorem_dollar_game_real (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (C : V → ℤ) (l : List V) (hl : G.IsBorrowingBingeSeq C l)
    (E_star : V → ℤ) (hE_star : G.IsClosestEffectiveDivisor C E_star) :
    (firingNorm (firingVector l) : ℝ) / ((Fintype.card V : ℝ) - 1) ≤
      (G.divisorDist C E_star : ℝ) := by
  have hq := main_theorem_dollar_game_rat hG hn C l hl E_star hE_star
  have hr : (((firingNorm (firingVector l) : ℚ) / ((Fintype.card V : ℚ) - 1) : ℚ) : ℝ) ≤
      ((G.divisorDist C E_star : ℚ) : ℝ) := Rat.cast_mono hq
  simpa using hr

/-- Dollar-game lower bound (`minEffectiveDist` `ℝ` form): on a connected finite simple graph `G`
with `2 ≤ Fintype.card V`, if `l` is a borrowing binge sequence from `C`, then
`(firingNorm (firingVector l) : ℝ) / ((Fintype.card V : ℝ) - 1) ≤ (G.minEffectiveDist C : ℝ)`. -/
theorem main_theorem_dollar_game_minEffectiveDist_real (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (C : V → ℤ) (l : List V) (hl : G.IsBorrowingBingeSeq C l) :
    (firingNorm (firingVector l) : ℝ) / ((Fintype.card V : ℝ) - 1) ≤
      (G.minEffectiveDist C : ℝ) := by
  have hex : ∃ E : V → ℤ, G.DivisorEquiv C E ∧ IsEffectiveDivisor E :=
    ⟨G.chipFire C (-firingVector l), ⟨-firingVector l, rfl⟩, hl.2⟩
  obtain ⟨E_star, hE_star⟩ := G.exists_isClosestEffectiveDivisor_of_exists hex
  rw [← hE_star.divisorDist_eq_minEffectiveDist]
  exact main_theorem_dollar_game_real hG hn C l hl E_star hE_star

end MainTheorem

end Papers.arxiv_2308_12787
