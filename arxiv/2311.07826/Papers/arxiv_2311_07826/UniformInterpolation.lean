module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakikat Singh, "Adaptive Search
   Optimization: Dynamic Algorithm Selection and Caching for Enhanced Database Performance",
   arXiv:2311.07826, https://arxiv.org/abs/2311.07826, DOI:
   https://doi.org/10.13140/RG.2.2.34751.69281. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2311_07826.UniformPotential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O(log log n)` Expected Time Complexity of Interpolation Search on Uniformly Distributed Data

This module proves the core theoretical claim of Section 4, Item 1 of Hakikat Singh, *Adaptive
Search Optimization: Dynamic Algorithm Selection and Caching for Enhanced Database Performance*
(`arXiv:2311.07826`, `paper.md:279-281`, citing Perl, Itai, and Avni 1978): on uniformly
distributed sorted arrays of size `n`, interpolation search achieves expected time complexity
`T(n) = O(log log n)`.

The theorem is proved directly for the exact guarded `interpolationSearchSteps` implementation from
`Papers.arxiv_2311_07826.InterpolationSearch`, solely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2311_07826.expectedUniformSteps`: exact uniform average of
  `interpolationSearchSteps (toSortedArray S) x` (with no artificial sentinels) over all
  `n`-element subsets `S ⊆ {1, ..., M}`.

## Main results

* `expectedSentineledSteps_le_potentialPhi`: for all `n ≤ M` and `x ∈ {1, ..., M}`,
  `expectedSentineledSteps n M x ≤ potentialPhi (rankPotential n M x)`.
* `expectedUniformSteps_le`: for all `n ≤ M` and target `x`,
  `expectedUniformSteps n M x ≤ 4 * Real.log (Real.log (n + 8)) + 501`.
* `expectedUniformSteps_isBigO`: for any universe-size schedule `M n ≥ n` and target schedule `x`,
  `(fun n ↦ expectedUniformSteps n (M n) (x n)) =O[atTop] (fun n ↦ Real.log (Real.log n))`.
-/

public section

namespace Papers.arxiv_2311_07826

open Asymptotics Filter Finset

/-! ### Helper lemma: `toSortedArray` loop reduction -/

private theorem toSortedArray_steps_eq_loop {n x : ℕ} {S : Finset ℕ} (hn1 : 1 ≤ n)
    (hcard : S.card = n) :
    interpolationSearchSteps (toSortedArray S) (x : ℤ) =
      (interpolationSearchLoop (toSortedArray S) (x : ℤ) 0 (n - 1) (by simp [hcard]; omega)).2 := by
  subst hcard
  have hne : (toSortedArray S).size ≠ 0 := by rw [toSortedArray_size]; omega
  rw [interpolationSearchSteps_eq_loop hne]
  exact congrArg Prod.snd (interpolationSearchLoop_right_eq (by simp) _ _)

/-! ### Shared first-probe lemmas on pivot-decomposed sentineled arrays -/

private theorem sentineledArray_pivot_probe_val {n M x k y : ℕ} {L R : Finset ℕ}
    (hk : k = (x * (n + 1)) / (M + 1)) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hy1 : 1 ≤ y)
    (hL : L ∈ uniformSubsets (k - 1) (y - 1)) (hR : R ∈ uniformSubsets (n - k) (M - y))
    (hcard : (pivotJoin y L R).card = n) :
    interpolationProbe 0 (n + 1)
        ((sentineledArray M (pivotJoin y L R))[0]'(by simp [hcard]))
        ((sentineledArray M (pivotJoin y L R))[n + 1]'(by simp [hcard])) (x : ℤ) = k ∧
      (sentineledArray M (pivotJoin y L R))[k]'(by simp [hcard]; omega) = (y : ℤ) := by
  have h0 := sentineledArray_get_zero M (pivotJoin y L R)
  have hlast := sentineledArray_get_last_of_card M (pivotJoin y L R) hcard
  refine ⟨by rw [h0, hlast, interpolationProbe_zero_nat, hk], ?_⟩
  rw [sentineledArray_get_interior M _ hcard hk1 hkn]
  rw [(pivotJoin_orderEmbOfFin hk1 hkn hy1 hL hR hcard).1]

private theorem sentineledSteps_pivot_lt {n M x k y : ℕ} {L R : Finset ℕ}
    (hxM : x ≤ M) (hk : k = (x * (n + 1)) / (M + 1)) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hy1 : 1 ≤ y) (hyx : y < x)
    (hL : L ∈ uniformSubsets (k - 1) (y - 1)) (hR : R ∈ uniformSubsets (n - k) (M - y))
    (hcard : (pivotJoin y L R).card = n) :
    sentineledSteps M x (pivotJoin y L R) =
      1 + (interpolationSearchLoop (sentineledArray M (pivotJoin y L R)) (x : ℤ) (k + 1) (n + 1)
        (by simp [hcard])).2 := by
  have h0 := sentineledArray_get_zero M (pivotJoin y L R)
  have hlast := sentineledArray_get_last_of_card M (pivotJoin y L R) hcard
  obtain ⟨hpos_eq, hy_at_k⟩ := sentineledArray_pivot_probe_val hk hk1 hkn hy1 hL hR hcard
  have hvlt : (sentineledArray M (pivotJoin y L R))[interpolationProbe 0 (n + 1)
      ((sentineledArray M (pivotJoin y L R))[0]'(by simp [hcard]))
      ((sentineledArray M (pivotJoin y L R))[n + 1]'(by simp [hcard]))
      (x : ℤ)]'(by simp [hcard]; omega) < (x : ℤ) := by
    simp only [hpos_eq, hy_at_k]; exact Int.ofNat_lt.mpr hyx
  rw [sentineledSteps_eq_loop hcard, interpolationSearchLoop_of_lt (by simp [hcard]) (Nat.zero_le _)
    (by rw [h0, hlast]; omega) (by rw [h0, hlast]; omega) hvlt]
  dsimp only; simp only [hpos_eq]; rw [Nat.add_comm]

private theorem sentineledSteps_pivot_gt {n M x k y : ℕ} {L R : Finset ℕ}
    (hxM : x ≤ M) (hk : k = (x * (n + 1)) / (M + 1)) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hy1 : 1 ≤ y) (hxy : x < y)
    (hL : L ∈ uniformSubsets (k - 1) (y - 1)) (hR : R ∈ uniformSubsets (n - k) (M - y))
    (hcard : (pivotJoin y L R).card = n) :
    sentineledSteps M x (pivotJoin y L R) =
      1 + (interpolationSearchLoop (sentineledArray M (pivotJoin y L R)) (x : ℤ) 0 (k - 1)
        (by simp [hcard]; omega)).2 := by
  have h0 := sentineledArray_get_zero M (pivotJoin y L R)
  have hlast := sentineledArray_get_last_of_card M (pivotJoin y L R) hcard
  obtain ⟨hpos_eq, hy_at_k⟩ := sentineledArray_pivot_probe_val hk hk1 hkn hy1 hL hR hcard
  have hvgt : (x : ℤ) < (sentineledArray M (pivotJoin y L R))[interpolationProbe 0 (n + 1)
      ((sentineledArray M (pivotJoin y L R))[0]'(by simp [hcard]))
      ((sentineledArray M (pivotJoin y L R))[n + 1]'(by simp [hcard]))
      (x : ℤ)]'(by simp [hcard]; omega) := by
    simp only [hpos_eq, hy_at_k]; exact Int.ofNat_lt.mpr hxy
  have hpl : 0 < interpolationProbe 0 (n + 1)
      ((sentineledArray M (pivotJoin y L R))[0]'(by simp [hcard]))
      ((sentineledArray M (pivotJoin y L R))[n + 1]'(by simp [hcard])) (x : ℤ) := by
    rw [hpos_eq]; omega
  rw [sentineledSteps_eq_loop hcard, interpolationSearchLoop_of_gt_pos (by simp [hcard])
    (Nat.zero_le _) (by rw [h0, hlast]; omega) (by rw [h0, hlast]; omega) hvgt hpl]
  dsimp only; simp only [hpos_eq]; rw [Nat.add_comm]

private theorem sentineledSteps_pivot_hit {n M k y : ℕ} {L R : Finset ℕ}
    (hk : k = (y * (n + 1)) / (M + 1)) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hy1 : 1 ≤ y) (hyM : y ≤ M)
    (hL : L ∈ uniformSubsets (k - 1) (y - 1)) (hR : R ∈ uniformSubsets (n - k) (M - y))
    (hcard : (pivotJoin y L R).card = n) :
    sentineledSteps M y (pivotJoin y L R) = 1 := by
  have h0 := sentineledArray_get_zero M (pivotJoin y L R)
  have hlast := sentineledArray_get_last_of_card M (pivotJoin y L R) hcard
  obtain ⟨hpos_eq, hy_at_k⟩ := sentineledArray_pivot_probe_val hk hk1 hkn hy1 hL hR hcard
  have hhit : (sentineledArray M (pivotJoin y L R))[interpolationProbe 0 (n + 1)
      ((sentineledArray M (pivotJoin y L R))[0]'(by simp [hcard]))
      ((sentineledArray M (pivotJoin y L R))[n + 1]'(by simp [hcard])) (y : ℤ)]'(
      by simp [hcard]; omega) = (y : ℤ) := by
    simp only [hpos_eq, hy_at_k]
  rw [sentineledSteps_eq_loop hcard, interpolationSearchLoop_of_hit (by simp [hcard])
    (Nat.zero_le _) (by rw [h0, hlast]; omega) (by rw [h0, hlast]; omega) hhit]

/-! ### Conditional single-step bounds for `y < x` and `y > x` -/

private theorem cond_bound_right_branch {n M x k y : ℕ} (hxM : x ≤ M)
    (hk : k = (x * (n + 1)) / (M + 1)) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hy1 : 1 ≤ y) (hyM : y ≤ M) (hyx : y < x)
    (ih : ∀ m < n, ∀ M' x', m ≤ M' → 1 ≤ x' → x' ≤ M' →
      expectedSentineledSteps m M' x' ≤ potentialPhi (rankPotential m M' x')) :
    ∑ L ∈ uniformSubsets (k - 1) (y - 1),
      ∑ R ∈ uniformSubsets (n - k) (M - y),
        (sentineledSteps M x (pivotJoin y L R) : ℝ) ≤
      (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) *
        (1 + potentialPhi (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|)) := by
  set dev : ℝ := ((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|
  have hdev0 : 0 ≤ dev := by positivity
  have hphi0_le : 1 ≤ potentialPhi dev := by
    linarith [five_hundred_one_le_potentialPhi hdev0]
  have hstep_L : ∀ L ∈ uniformSubsets (k - 1) (y - 1),
      ∑ R ∈ uniformSubsets (n - k) (M - y),
        (sentineledSteps M x (pivotJoin y L R) : ℝ) ≤
      ((M - y).choose (n - k) : ℝ) * (1 + potentialPhi dev) := by
    intro L hL
    by_cases hnk0 : n - k = 0
    · calc
        ∑ R ∈ uniformSubsets (n - k) (M - y), (sentineledSteps M x (pivotJoin y L R) : ℝ)
            ≤ ∑ _R ∈ uniformSubsets (n - k) (M - y), (1 + potentialPhi dev) := by
              refine Finset.sum_le_sum fun R hR ↦ ?_
              have hS_mem := pivotJoin_mem_uniformSubsets hk1 hkn hy1 hyM hL hR
              have hcard := (mem_uniformSubsets.mp hS_mem).2
              have hlast := sentineledArray_get_last_of_card M (pivotJoin y L R) hcard
              rw [sentineledSteps_pivot_lt hxM hk hk1 hkn hy1 hyx hL hR hcard]
              have hkn_eq : k + 1 = n + 1 := by omega
              simp only [hkn_eq]
              rw [interpolationSearchLoop_of_not_range (by simp [hcard]) le_rfl
                (by rw [hlast]; omega)]
              dsimp only; rw [add_zero, Nat.cast_one]; linarith
        _ = ((M - y).choose (n - k) : ℝ) * (1 + potentialPhi dev) := by
              rw [Finset.sum_const, nsmul_eq_mul, card_uniformSubsets]
    · have hnk1 : 1 ≤ n - k := by omega
      rw [sum_uniformSubsets_pivot (n := n - k) (M := M - y) (k := 1) le_rfl hnk1]
      have hinner : ∀ y₁ ∈ Finset.Icc 1 (M - y),
          ∑ L₁ ∈ uniformSubsets 0 (y₁ - 1),
            ∑ R' ∈ uniformSubsets (n - k - 1) (M - y - y₁),
              (sentineledSteps M x (pivotJoin y L (pivotJoin y₁ L₁ R')) : ℝ) ≤
          (((y₁ - 1).choose 0 * (M - y - y₁).choose (n - k - 1) : ℕ) : ℝ) *
            (1 + potentialPhi dev) := by
        intro y₁ hy₁
        have hy₁_bds := Finset.mem_Icc.mp hy₁
        rw [uniformSubsets_zero, Finset.sum_singleton, Nat.choose_zero_right, one_mul]
        have hR_step : ∀ R' ∈ uniformSubsets (n - k - 1) (M - y - y₁),
            sentineledSteps M x (pivotJoin y L (pivotJoin y₁ ∅ R')) =
              1 + (if y₁ + y < x then sentineledSteps (M - y - y₁) (x - y - y₁) R'
                else if y₁ + y = x then 1 else 0) := by
          intro R' hR'
          have hR_mem : pivotJoin y₁ ∅ R' ∈ uniformSubsets (n - k) (M - y) :=
            pivotJoin_mem_uniformSubsets le_rfl hnk1 hy₁_bds.1 hy₁_bds.2
              (empty_mem_uniformSubsets _) hR'
          have hS_mem := pivotJoin_mem_uniformSubsets hk1 hkn hy1 hyM hL hR_mem
          have hcard := (mem_uniformSubsets.mp hS_mem).2
          have hlast := sentineledArray_get_last_of_card M
            (pivotJoin y L (pivotJoin y₁ ∅ R')) hcard
          rw [sentineledSteps_pivot_lt hxM hk hk1 hkn hy1 hyx hL hR_mem hcard]
          congr 1
          have hR_card := (mem_uniformSubsets.mp hR_mem).2
          have hR'_card := (mem_uniformSubsets.mp hR').2
          have hy₁_at_k1 : (sentineledArray M
              (pivotJoin y L (pivotJoin y₁ ∅ R')))[k + 1]'(by simp [hcard]; omega) =
              ((y₁ + y : ℕ) : ℤ) := by
            rw [sentineledArray_get_interior M _ hcard (by omega) (by omega)]
            have h1 := (pivotJoin_orderEmbOfFin hk1 hkn hy1 hL hR_mem hcard).2.2 0 (by omega)
            have h2 := (pivotJoin_orderEmbOfFin le_rfl hnk1 hy₁_bds.1
              (empty_mem_uniformSubsets _) hR' hR_card).1
            have hidx : (⟨k + 1 - 1, by omega⟩ : Fin n) = ⟨k + 0, by omega⟩ :=
              Fin.ext (by change k + 1 - 1 = k + 0; omega)
            rw [hidx, h1, h2]
          split_ifs with hlt1 heq1
          · rw [sentineledSteps_eq_loop hR'_card]
            have hre := interpolationSearchLoop_steps_reindex
              (arr₁ := sentineledArray (M - y - y₁) R')
              (arr₂ := sentineledArray M (pivotJoin y L (pivotJoin y₁ ∅ R')))
              (target := ((x - y - y₁ : ℕ) : ℤ))
              (left := 0) (right := n - k - 1 + 1) (offset := k + 1)
              (shift := ((y₁ + y : ℕ) : ℤ))
              (by simp [hR'_card]) (by simp [hcard]; omega)
              (fun i hi₁ hi₂ _ hir ↦ ?_)
            · have htarget : ((x - y - y₁ : ℕ) : ℤ) + ((y₁ + y : ℕ) : ℤ) = (x : ℤ) := by omega
              have hr_eq : n - k - 1 + 1 + (k + 1) = n + 1 := by omega
              rw [htarget, Nat.zero_add] at hre
              exact (congrArg Prod.snd
                (interpolationSearchLoop_right_eq hr_eq.symm _ _)).trans hre
            · by_cases hi0 : i = 0
              · subst hi0; simp only [Nat.zero_add]
                rw [hy₁_at_k1, sentineledArray_get_zero, zero_add]
              · by_cases hil : i = n - k - 1 + 1
                · subst hil
                  have hl2 : (n - k - 1 + 1) + (k + 1) = n + 1 := by omega
                  have h1 := sentineledArray_get_last_of_card (M - y - y₁) R' hR'_card
                  have h2 : (sentineledArray M (pivotJoin y L (pivotJoin y₁ ∅ R')))[
                      n - k - 1 + 1 + (k + 1)]'(by simp [hcard]; omega) =
                      ((M + 1 : ℕ) : ℤ) := by
                    simp only [hl2]; exact hlast
                  rw [h1, h2]; omega
                · rw [sentineledArray_get_interior (M - y - y₁) R' hR'_card (by omega) (by omega),
                    sentineledArray_get_interior M _ hcard (by omega) (by omega)]
                  have h3 := (pivotJoin_orderEmbOfFin hk1 hkn hy1 hL hR_mem hcard).2.2 i (by omega)
                  have h4 := (pivotJoin_orderEmbOfFin le_rfl hnk1 hy₁_bds.1
                    (empty_mem_uniformSubsets _) hR' hR_card).2.2 (i - 1) (by omega)
                  have hidx1 : (⟨i + (k + 1) - 1, by omega⟩ : Fin n) = ⟨k + i, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  have hidx2 : (⟨i, by omega⟩ : Fin (n - k)) = ⟨1 + (i - 1), by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx1, h3, hidx2, h4]; push_cast; ring
          · have hpos1 : interpolationProbe (k + 1) (n + 1)
                ((sentineledArray M (pivotJoin y L (pivotJoin y₁ ∅ R')))[k + 1]'(
                  by simp [hcard]; omega))
                ((sentineledArray M (pivotJoin y L (pivotJoin y₁ ∅ R')))[n + 1]'(by simp [hcard]))
                (x : ℤ) = k + 1 := by
              rw [hy₁_at_k1, hlast, ← heq1, interpolationProbe_eq_left]
            have hhit1 : (sentineledArray M (pivotJoin y L (pivotJoin y₁ ∅ R')))[
                interpolationProbe (k + 1) (n + 1)
                  ((sentineledArray M (pivotJoin y L (pivotJoin y₁ ∅ R')))[k + 1]'(
                    by simp [hcard]; omega))
                  ((sentineledArray M (pivotJoin y L (pivotJoin y₁ ∅ R')))[n + 1]'(
                    by simp [hcard])) (x : ℤ)]'(by simp [hcard]; omega) = (x : ℤ) := by
              simp only [hpos1]; rw [hy₁_at_k1]; exact_mod_cast heq1
            rw [interpolationSearchLoop_of_hit (by simp [hcard]) (by omega)
              (by rw [hy₁_at_k1, hlast]; omega) (by rw [hy₁_at_k1, hlast]; omega) hhit1]
          · rw [interpolationSearchLoop_of_not_range (by simp [hcard]) (by omega)
              (by rw [hy₁_at_k1, hlast]; omega)]
        rw [Finset.sum_congr rfl fun R' hR' ↦ by rw [hR_step R' hR']]
        split_ifs with hlt1 heq1
        · by_cases hfit : n - k - 1 ≤ M - y - y₁
          · have hih := ih (n - k - 1) (by omega) (M - y - y₁) (x - y - y₁) hfit
              (by omega) (by omega)
            have hch_pos : (0 : ℝ) < ((M - y - y₁).choose (n - k - 1) : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos hfit)
            have hsum_ih : ∑ R' ∈ uniformSubsets (n - k - 1) (M - y - y₁),
                (sentineledSteps (M - y - y₁) (x - y - y₁) R' : ℝ) ≤
                ((M - y - y₁).choose (n - k - 1) : ℝ) *
                  potentialPhi (rankPotential (n - k - 1) (M - y - y₁) (x - y - y₁)) :=
              sum_sentineledSteps_le_of_expected_le hfit hih
            have hμ_le : rankPotential (n - k - 1) (M - y - y₁) (x - y - y₁) ≤ dev := by
              have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
              have hMy1 : (0 : ℝ) < ((M - y - y₁ + 1 : ℕ) : ℝ) := by positivity
              have hMx : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) - (x : ℝ) := by
                have : (x : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (show x < M + 1 by omega)
                linarith
              have h1 : rankPotential (n - k - 1) (M - y - y₁) (x - y - y₁) ≤
                  ((n - k - 1 : ℕ) : ℝ) *
                    (((x - y - y₁ : ℕ) : ℝ) / ((M - y - y₁ + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
              have hnk_le : ((n - k - 1 : ℕ) : ℝ) ≤
                  ((n + 1 : ℕ) : ℝ) * (1 - (x : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
                have hk_gt : ((n + 1 : ℕ) : ℝ) * ((x : ℝ) / ((M + 1 : ℕ) : ℝ)) - 1 < (k : ℝ) := by
                  rw [show ((n + 1 : ℕ) : ℝ) * ((x : ℝ) / ((M + 1 : ℕ) : ℝ)) =
                    ((x * (n + 1) : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) by rw [Nat.cast_mul]; ring,
                    sub_lt_iff_lt_add, div_lt_iff₀ hM1, hk]
                  have hlt_d : x * (n + 1) < ((x * (n + 1)) / (M + 1) + 1) * (M + 1) := by
                    simpa [Nat.mul_comm] using
                      Nat.lt_mul_div_succ (x * (n + 1)) (show 0 < M + 1 by omega)
                  exact_mod_cast hlt_d
                have hsub : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
                have hmul : ((n + 1 : ℕ) : ℝ) * (1 - (x : ℝ) / ((M + 1 : ℕ) : ℝ)) =
                    (n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ) * ((x : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
                  push_cast; ring
                linarith
              have hfrac_le : ((x - y - y₁ : ℕ) : ℝ) / ((M - y - y₁ + 1 : ℕ) : ℝ) ≤
                  ((x : ℝ) - (y : ℝ)) / (((M + 1 : ℕ) : ℝ) - (x : ℝ)) := by
                rw [div_le_div_iff₀ hMy1 hMx]
                have hnum : ((x - y - y₁ : ℕ) : ℝ) ≤ (x : ℝ) - (y : ℝ) := by
                  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; linarith
                have hden : ((M + 1 : ℕ) : ℝ) - (x : ℝ) ≤ ((M - y - y₁ + 1 : ℕ) : ℝ) := by
                  have hnat : M + 1 - x ≤ M - y - y₁ + 1 := by omega
                  have hcast : ((M + 1 - x : ℕ) : ℝ) ≤ ((M - y - y₁ + 1 : ℕ) : ℝ) :=
                    Nat.cast_le.mpr hnat
                  rwa [Nat.cast_sub (by omega : x ≤ M + 1)] at hcast
                have hxy_nn : 0 ≤ (x : ℝ) - (y : ℝ) := by
                  have : (y : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr (le_of_lt hyx)
                  linarith
                nlinarith
              have habs : |(y : ℝ) - (x : ℝ)| = (x : ℝ) - (y : ℝ) := by
                rw [abs_of_neg (by exact_mod_cast (show (y : ℤ) - x < 0 by omega))]; ring
              calc
                rankPotential (n - k - 1) (M - y - y₁) (x - y - y₁)
                    ≤ ((n - k - 1 : ℕ) : ℝ) *
                        (((x - y - y₁ : ℕ) : ℝ) / ((M - y - y₁ + 1 : ℕ) : ℝ)) := h1
                _ ≤ (((n + 1 : ℕ) : ℝ) * (1 - (x : ℝ) / ((M + 1 : ℕ) : ℝ))) *
                      (((x : ℝ) - (y : ℝ)) / (((M + 1 : ℕ) : ℝ) - (x : ℝ))) :=
                      mul_le_mul hnk_le hfrac_le (by positivity) (by
                        have : (x : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 := by
                          rw [div_le_one hM1]; exact_mod_cast (show x ≤ M + 1 by omega)
                        exact mul_nonneg (by positivity) (by linarith))
                _ = dev := by simp only [dev, habs]; field_simp [hM1.ne', hMx.ne']
            have hphi_le := potentialPhi_monotoneOn
              (Set.mem_Ici.mpr (rankPotential_nonneg (by omega)))
              (Set.mem_Ici.mpr hdev0) hμ_le
            calc
              ∑ R' ∈ uniformSubsets (n - k - 1) (M - y - y₁),
                  ((1 + sentineledSteps (M - y - y₁) (x - y - y₁) R' : ℕ) : ℝ)
                  = ((M - y - y₁).choose (n - k - 1) : ℝ) +
                      ∑ R' ∈ uniformSubsets (n - k - 1) (M - y - y₁),
                        (sentineledSteps (M - y - y₁) (x - y - y₁) R' : ℝ) := by
                    simp only [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib,
                      Finset.sum_const, nsmul_eq_mul, mul_one, card_uniformSubsets]
              _ ≤ ((M - y - y₁).choose (n - k - 1) : ℝ) * (1 + potentialPhi dev) := by nlinarith
          · have hch0 : (M - y - y₁).choose (n - k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have hempty : uniformSubsets (n - k - 1) (M - y - y₁) = ∅ := by
              rw [← Finset.card_eq_zero, card_uniformSubsets, hch0]
            simp [hempty, hch0]
        · simp only [Finset.sum_const, nsmul_eq_mul, card_uniformSubsets]
          have hnn : (0 : ℝ) ≤ ((M - y - y₁).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
          push_cast; nlinarith
        · simp only [add_zero, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one,
            card_uniformSubsets]
          have hnn : (0 : ℝ) ≤ ((M - y - y₁).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
          nlinarith
      calc
        ∑ y₁ ∈ Finset.Icc 1 (M - y),
          ∑ L₁ ∈ uniformSubsets 0 (y₁ - 1),
            ∑ R' ∈ uniformSubsets (n - k - 1) (M - y - y₁),
              (sentineledSteps M x (pivotJoin y L (pivotJoin y₁ L₁ R')) : ℝ)
            ≤ ∑ y₁ ∈ Finset.Icc 1 (M - y),
                (((y₁ - 1).choose 0 * (M - y - y₁).choose (n - k - 1) : ℕ) : ℝ) *
                  (1 + potentialPhi dev) := Finset.sum_le_sum hinner
        _ = ((∑ y₁ ∈ Finset.Icc 1 (M - y),
              (y₁ - 1).choose (1 - 1) * (M - y - y₁).choose (n - k - 1) : ℕ) : ℝ) *
              (1 + potentialPhi dev) := by rw [← Finset.sum_mul]; push_cast; rfl
        _ = ((M - y).choose (n - k) : ℝ) * (1 + potentialPhi dev) := by
              rw [sum_choose_pivot (n := n - k) (M := M - y) (k := 1) le_rfl hnk1]
  calc
    ∑ L ∈ uniformSubsets (k - 1) (y - 1),
      ∑ R ∈ uniformSubsets (n - k) (M - y),
        (sentineledSteps M x (pivotJoin y L R) : ℝ)
        ≤ ∑ _L ∈ uniformSubsets (k - 1) (y - 1),
            ((M - y).choose (n - k) : ℝ) * (1 + potentialPhi dev) := Finset.sum_le_sum hstep_L
    _ = (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) *
          (1 + potentialPhi dev) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_uniformSubsets, Nat.cast_mul, mul_assoc]

private theorem cond_bound_left_branch {n M x k y : ℕ} (hx1 : 1 ≤ x) (hxM : x ≤ M)
    (hk : k = (x * (n + 1)) / (M + 1)) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hy1 : 1 ≤ y) (hyM : y ≤ M) (hxy : x < y)
    (ih : ∀ m < n, ∀ M' x', m ≤ M' → 1 ≤ x' → x' ≤ M' →
      expectedSentineledSteps m M' x' ≤ potentialPhi (rankPotential m M' x')) :
    ∑ L ∈ uniformSubsets (k - 1) (y - 1),
      ∑ R ∈ uniformSubsets (n - k) (M - y),
        (sentineledSteps M x (pivotJoin y L R) : ℝ) ≤
      (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) *
        (1 + potentialPhi (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|)) := by
  set dev : ℝ := ((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|
  have hdev0 : 0 ≤ dev := by positivity
  have hphi0_le : 1 ≤ potentialPhi dev := by
    linarith [five_hundred_one_le_potentialPhi hdev0]
  rw [Finset.sum_comm]
  have hstep_R : ∀ R ∈ uniformSubsets (n - k) (M - y),
      ∑ L ∈ uniformSubsets (k - 1) (y - 1),
        (sentineledSteps M x (pivotJoin y L R) : ℝ) ≤
      ((y - 1).choose (k - 1) : ℝ) * (1 + potentialPhi dev) := by
    intro R hR
    by_cases hk1_0 : k - 1 = 0
    · calc
        ∑ L ∈ uniformSubsets (k - 1) (y - 1), (sentineledSteps M x (pivotJoin y L R) : ℝ)
            ≤ ∑ _L ∈ uniformSubsets (k - 1) (y - 1), (1 + potentialPhi dev) := by
              refine Finset.sum_le_sum fun L hL ↦ ?_
              have hS_mem := pivotJoin_mem_uniformSubsets hk1 hkn hy1 hyM hL hR
              have hcard := (mem_uniformSubsets.mp hS_mem).2
              have h0 := sentineledArray_get_zero M (pivotJoin y L R)
              rw [sentineledSteps_pivot_gt hxM hk hk1 hkn hy1 hxy hL hR hcard]
              simp only [hk1_0]
              rw [interpolationSearchLoop_of_not_range (by simp [hcard]) le_rfl (by rw [h0]; omega)]
              dsimp only; rw [add_zero, Nat.cast_one]; linarith
        _ = ((y - 1).choose (k - 1) : ℝ) * (1 + potentialPhi dev) := by
              rw [Finset.sum_const, nsmul_eq_mul, card_uniformSubsets]
    · have hk2 : 1 ≤ k - 1 := by omega
      rw [sum_uniformSubsets_pivot (n := k - 1) (M := y - 1) (k := k - 1) hk2 le_rfl]
      have hinner : ∀ y₂ ∈ Finset.Icc 1 (y - 1),
          ∑ L' ∈ uniformSubsets (k - 1 - 1) (y₂ - 1),
            ∑ R₂ ∈ uniformSubsets (k - 1 - (k - 1)) (y - 1 - y₂),
              (sentineledSteps M x (pivotJoin y (pivotJoin y₂ L' R₂) R) : ℝ) ≤
          (((y₂ - 1).choose (k - 1 - 1) * (y - 1 - y₂).choose (k - 1 - (k - 1)) : ℕ) : ℝ) *
            (1 + potentialPhi dev) := by
        intro y₂ hy₂
        have hy₂_bds := Finset.mem_Icc.mp hy₂
        rw [Nat.sub_self, uniformSubsets_zero, Nat.choose_zero_right, mul_one]
        simp only [Finset.sum_singleton]
        have hL_step : ∀ L' ∈ uniformSubsets (k - 1 - 1) (y₂ - 1),
            sentineledSteps M x (pivotJoin y (pivotJoin y₂ L' ∅) R) =
              1 + (if x < y₂ then sentineledSteps (y₂ - 1) x L'
                else if x = y₂ then 1 else 0) := by
          intro L' hL'
          have hL_mem : pivotJoin y₂ L' ∅ ∈ uniformSubsets (k - 1) (y - 1) :=
            pivotJoin_mem_uniformSubsets hk2 le_rfl hy₂_bds.1 hy₂_bds.2 hL'
              (by rw [Nat.sub_self]; exact empty_mem_uniformSubsets _)
          have hS_mem := pivotJoin_mem_uniformSubsets hk1 hkn hy1 hyM hL_mem hR
          have hcard := (mem_uniformSubsets.mp hS_mem).2
          have h0 := sentineledArray_get_zero M (pivotJoin y (pivotJoin y₂ L' ∅) R)
          rw [sentineledSteps_pivot_gt hxM hk hk1 hkn hy1 hxy hL_mem hR hcard]
          congr 1
          have hL_card := (mem_uniformSubsets.mp hL_mem).2
          have hL'_card := (mem_uniformSubsets.mp hL').2
          have hy₂_at_km1 : (sentineledArray M (pivotJoin y (pivotJoin y₂ L' ∅) R))[k - 1]'(
              by simp [hcard]; omega) = (y₂ : ℤ) := by
            rw [sentineledArray_get_interior M _ hcard hk2 (by omega)]
            have h1 := (pivotJoin_orderEmbOfFin hk1 hkn hy1 hL_mem hR hcard).2.1
              (k - 1 - 1) (by omega)
            have h2 := (pivotJoin_orderEmbOfFin (M := y - 1) hk2 le_rfl hy₂_bds.1 hL'
              (by rw [Nat.sub_self]; exact empty_mem_uniformSubsets _) hL_card).1
            rw [h1, h2]
          split_ifs with hlt2 heq2
          · rw [sentineledSteps_eq_loop hL'_card]
            have hcongr := interpolationSearchLoop_congr
              (arr₁ := sentineledArray M (pivotJoin y (pivotJoin y₂ L' ∅) R))
              (arr₂ := sentineledArray (y₂ - 1) L')
              (target := (x : ℤ)) (left := 0) (right := k - 1)
              (by simp [hcard]; omega) (by simp [hL'_card]; omega)
              (fun i hi₁ hi₂ _ hir ↦ ?_)
            · have hr_eq : k - 1 - 1 + 1 = k - 1 := by omega
              exact (congrArg Prod.snd hcongr).trans
                (congrArg Prod.snd (interpolationSearchLoop_right_eq hr_eq.symm _ _))
            · by_cases hi0 : i = 0
              · subst hi0; rw [sentineledArray_get_zero, sentineledArray_get_zero]
              · by_cases hil : i = k - 1
                · subst hil
                  rw [hy₂_at_km1]
                  have h1 : (sentineledArray (y₂ - 1) L')[k - 1]'(by simp [hL'_card]; omega) =
                      ((y₂ - 1 + 1 : ℕ) : ℤ) := by
                    have hl' : k - 1 - 1 + 1 = k - 1 := by omega
                    simpa [hl'] using sentineledArray_get_last_of_card (y₂ - 1) L' hL'_card
                  rw [h1]; omega
                · rw [sentineledArray_get_interior M _ hcard (by omega) (by omega),
                    sentineledArray_get_interior (y₂ - 1) L' hL'_card (by omega) (by omega)]
                  have h1 := (pivotJoin_orderEmbOfFin hk1 hkn hy1 hL_mem hR hcard).2.1
                    (i - 1) (by omega)
                  have h2 := (pivotJoin_orderEmbOfFin (M := y - 1) hk2 le_rfl hy₂_bds.1 hL'
                    (by rw [Nat.sub_self]; exact empty_mem_uniformSubsets _) hL_card).2.1
                    (i - 1) (by omega)
                  rw [h1, h2]
          · have hpos2 : interpolationProbe 0 (k - 1)
                ((sentineledArray M (pivotJoin y (pivotJoin y₂ L' ∅) R))[0]'(by simp [hcard]))
                ((sentineledArray M (pivotJoin y (pivotJoin y₂ L' ∅) R))[k - 1]'(
                  by simp [hcard]; omega)) (x : ℤ) = k - 1 := by
              rw [h0, hy₂_at_km1, heq2,
                interpolationProbe_eq_right (Nat.zero_le _) (by omega)]
            have hhit2 : (sentineledArray M (pivotJoin y (pivotJoin y₂ L' ∅) R))[
                interpolationProbe 0 (k - 1)
                  ((sentineledArray M (pivotJoin y (pivotJoin y₂ L' ∅) R))[0]'(by simp [hcard]))
                  ((sentineledArray M (pivotJoin y (pivotJoin y₂ L' ∅) R))[k - 1]'(
                    by simp [hcard]; omega)) (x : ℤ)]'(by simp [hcard]; omega) = (x : ℤ) := by
              simp only [hpos2]; rw [hy₂_at_km1]; exact_mod_cast heq2.symm
            rw [interpolationSearchLoop_of_hit (by simp [hcard]; omega) (Nat.zero_le _)
              (by rw [h0, hy₂_at_km1]; omega) (by rw [h0, hy₂_at_km1]; omega) hhit2]
          · rw [interpolationSearchLoop_of_not_range (by simp [hcard]; omega)
              (Nat.zero_le _) (by rw [h0, hy₂_at_km1]; omega)]
        rw [Finset.sum_congr rfl fun L' hL' ↦ by rw [hL_step L' hL']]
        split_ifs with hlt2 heq2
        · by_cases hfit : k - 1 - 1 ≤ y₂ - 1
          · have hih := ih (k - 1 - 1) (by omega) (y₂ - 1) x hfit hx1 (by omega)
            have hsum_ih : ∑ L' ∈ uniformSubsets (k - 1 - 1) (y₂ - 1),
                (sentineledSteps (y₂ - 1) x L' : ℝ) ≤
                ((y₂ - 1).choose (k - 1 - 1) : ℝ) *
                  potentialPhi (rankPotential (k - 1 - 1) (y₂ - 1) x) :=
              sum_sentineledSteps_le_of_expected_le hfit hih
            have hμ_le : rankPotential (k - 1 - 1) (y₂ - 1) x ≤ dev := by
              have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
              have hy₂_pos : (0 : ℝ) < (y₂ : ℝ) := by exact_mod_cast (show 0 < y₂ by omega)
              have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
              have h1 : rankPotential (k - 1 - 1) (y₂ - 1) x ≤
                  ((k - 1 - 1 : ℕ) : ℝ) * (1 - (x : ℝ) / ((y₂ - 1 + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
              have hk_le : ((k - 1 - 1 : ℕ) : ℝ) ≤
                  ((n + 1 : ℕ) : ℝ) * ((x : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
                have hle1 : ((k - 1 - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
                have hle2 : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((x : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
                  rw [show ((n + 1 : ℕ) : ℝ) * ((x : ℝ) / ((M + 1 : ℕ) : ℝ)) =
                    ((x * (n + 1) : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) by rw [Nat.cast_mul]; ring,
                    le_div_iff₀ hM1, hk]
                  exact_mod_cast Nat.div_mul_le_self (x * (n + 1)) (M + 1)
                linarith
              have hfrac_le : 1 - (x : ℝ) / ((y₂ - 1 + 1 : ℕ) : ℝ) ≤
                  ((y : ℝ) - (x : ℝ)) / (x : ℝ) := by
                have hy₂_eq : ((y₂ - 1 + 1 : ℕ) : ℝ) = (y₂ : ℝ) := by
                  exact_mod_cast (show y₂ - 1 + 1 = y₂ by omega)
                rw [hy₂_eq, one_sub_div hy₂_pos.ne', div_le_div_iff₀ hy₂_pos hx_pos]
                have hlt_xy₂ : (x : ℝ) < (y₂ : ℝ) := Nat.cast_lt.mpr hlt2
                have hle_y₂y : (y₂ : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr (by omega)
                nlinarith
              have habs : |(y : ℝ) - (x : ℝ)| = (y : ℝ) - (x : ℝ) :=
                abs_of_pos (by exact_mod_cast (show (0 : ℤ) < y - x by omega))
              calc
                rankPotential (k - 1 - 1) (y₂ - 1) x
                    ≤ ((k - 1 - 1 : ℕ) : ℝ) * (1 - (x : ℝ) / ((y₂ - 1 + 1 : ℕ) : ℝ)) := h1
                _ ≤ (((n + 1 : ℕ) : ℝ) * ((x : ℝ) / ((M + 1 : ℕ) : ℝ))) *
                      (((y : ℝ) - (x : ℝ)) / (x : ℝ)) :=
                      mul_le_mul hk_le hfrac_le (by
                        have hy₂_eq : ((y₂ - 1 + 1 : ℕ) : ℝ) = (y₂ : ℝ) := by
                          exact_mod_cast (show y₂ - 1 + 1 = y₂ by omega)
                        rw [hy₂_eq, sub_nonneg, div_le_one hy₂_pos]
                        exact Nat.cast_le.mpr (le_of_lt hlt2)) (by positivity)
                _ = dev := by simp only [dev, habs]; field_simp [hM1.ne', hx_pos.ne']
            have hphi_le := potentialPhi_monotoneOn
              (Set.mem_Ici.mpr (rankPotential_nonneg (by omega)))
              (Set.mem_Ici.mpr hdev0) hμ_le
            calc
              ∑ L' ∈ uniformSubsets (k - 1 - 1) (y₂ - 1),
                  ((1 + sentineledSteps (y₂ - 1) x L' : ℕ) : ℝ)
                  = ((y₂ - 1).choose (k - 1 - 1) : ℝ) +
                      ∑ L' ∈ uniformSubsets (k - 1 - 1) (y₂ - 1),
                        (sentineledSteps (y₂ - 1) x L' : ℝ) := by
                    simp only [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib,
                      Finset.sum_const, nsmul_eq_mul, mul_one, card_uniformSubsets]
              _ ≤ ((y₂ - 1).choose (k - 1 - 1) : ℝ) * (1 + potentialPhi dev) := by nlinarith
          · have hch0 : (y₂ - 1).choose (k - 1 - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have hempty : uniformSubsets (k - 1 - 1) (y₂ - 1) = ∅ := by
              rw [← Finset.card_eq_zero, card_uniformSubsets, hch0]
            simp [hempty, hch0]
        · simp only [Finset.sum_const, nsmul_eq_mul, card_uniformSubsets]
          have hnn : (0 : ℝ) ≤ ((y₂ - 1).choose (k - 1 - 1) : ℝ) := Nat.cast_nonneg _
          push_cast; nlinarith
        · simp only [add_zero, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one,
            card_uniformSubsets]
          have hnn : (0 : ℝ) ≤ ((y₂ - 1).choose (k - 1 - 1) : ℝ) := Nat.cast_nonneg _
          nlinarith
      calc
        ∑ y₂ ∈ Finset.Icc 1 (y - 1),
          ∑ L' ∈ uniformSubsets (k - 1 - 1) (y₂ - 1),
            ∑ R₂ ∈ uniformSubsets (k - 1 - (k - 1)) (y - 1 - y₂),
              (sentineledSteps M x (pivotJoin y (pivotJoin y₂ L' R₂) R) : ℝ)
            ≤ ∑ y₂ ∈ Finset.Icc 1 (y - 1),
                (((y₂ - 1).choose (k - 1 - 1) *
                  (y - 1 - y₂).choose (k - 1 - (k - 1)) : ℕ) : ℝ) *
                  (1 + potentialPhi dev) := Finset.sum_le_sum hinner
        _ = ((∑ y₂ ∈ Finset.Icc 1 (y - 1),
              (y₂ - 1).choose (k - 1 - 1) * (y - 1 - y₂).choose (k - 1 - (k - 1)) : ℕ) : ℝ) *
              (1 + potentialPhi dev) := by rw [← Finset.sum_mul]; push_cast; rfl
        _ = ((y - 1).choose (k - 1) : ℝ) * (1 + potentialPhi dev) := by
              rw [sum_choose_pivot (n := k - 1) (M := y - 1) (k := k - 1) hk2 le_rfl]
  calc
    ∑ R ∈ uniformSubsets (n - k) (M - y),
      ∑ L ∈ uniformSubsets (k - 1) (y - 1),
        (sentineledSteps M x (pivotJoin y L R) : ℝ)
        ≤ ∑ _R ∈ uniformSubsets (n - k) (M - y),
            ((y - 1).choose (k - 1) : ℝ) * (1 + potentialPhi dev) := Finset.sum_le_sum hstep_R
    _ = (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) *
          (1 + potentialPhi dev) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_uniformSubsets, Nat.cast_mul]; ring

/-! ### Main induction for sentineled interpolation search -/

/-- **Main potential bound for sentineled interpolation search**: for all `n ≤ M` and
`1 ≤ x ≤ M`, `expectedSentineledSteps n M x ≤ potentialPhi (rankPotential n M x)`. -/
theorem expectedSentineledSteps_le_potentialPhi :
    ∀ (n M x : ℕ), n ≤ M → 1 ≤ x → x ≤ M →
      expectedSentineledSteps n M x ≤ potentialPhi (rankPotential n M x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M x hnM hx1 hxM
    set μ := rankPotential n M x
    have hμ0 : 0 ≤ μ := rankPotential_nonneg hxM
    by_cases hsmall : μ ≤ 248
    · exact le_trans (expectedSentineledSteps_le_linear hnM hx1 hxM)
        (potentialPhi_ge_linear hμ0 hsmall)
    · push Not at hsmall
      set k := (x * (n + 1)) / (M + 1)
      have hk1 : 1 ≤ k := by
        have h1 : (248 : ℝ) < (n : ℝ) * ((x : ℝ) / ((M + 1 : ℕ) : ℝ)) :=
          lt_of_lt_of_le hsmall (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg n))
        have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have h2 : ((M + 1 : ℕ) : ℝ) < ((x * (n + 1) : ℕ) : ℝ) := by
          have h248 : (248 : ℝ) * ((M + 1 : ℕ) : ℝ) < (n : ℝ) * (x : ℝ) := by
            have := (lt_div_iff₀ hM1).mp (show (248 : ℝ) < (n : ℝ) * (x : ℝ) / ((M + 1 : ℕ) : ℝ)
              by simpa [mul_div_assoc] using h1)
            linarith
          have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
          push_cast at h248 hM1 ⊢
          nlinarith
        have hnat : M + 1 ≤ x * (n + 1) := by
          have : M + 1 < x * (n + 1) := by exact_mod_cast h2
          omega
        exact Nat.div_pos hnat (by omega)
      have hkn : k ≤ n := by
        have hlt : x * (n + 1) < (n + 1) * (M + 1) := by
          rw [Nat.mul_comm (n + 1)]
          exact Nat.mul_lt_mul_of_pos_right (by omega : x < M + 1) (by omega)
        have hdiv : (x * (n + 1)) / (M + 1) < n + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hlt
        omega
      have hcond : ∀ y ∈ Finset.Icc 1 M,
          ∑ L ∈ uniformSubsets (k - 1) (y - 1),
            ∑ R ∈ uniformSubsets (n - k) (M - y),
              (sentineledSteps M x (pivotJoin y L R) : ℝ) ≤
          (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) *
            (1 + potentialPhi (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|)) := by
        intro y hy
        have hy_bds := Finset.mem_Icc.mp hy
        rcases lt_trichotomy y x with hyx | rfl | hxy
        · exact cond_bound_right_branch hxM rfl hk1 hkn hy_bds.1 hy_bds.2 hyx ih
        · have hphi0 : 0 ≤ potentialPhi (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) *
              |(y : ℝ) - (y : ℝ)|) := by
            linarith [five_hundred_one_le_potentialPhi (show 0 ≤ ((n + 1 : ℕ) : ℝ) /
              ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (y : ℝ)| by positivity)]
          calc
            ∑ L ∈ uniformSubsets (k - 1) (y - 1),
              ∑ R ∈ uniformSubsets (n - k) (M - y), (sentineledSteps M y (pivotJoin y L R) : ℝ)
                ≤ ∑ _L ∈ uniformSubsets (k - 1) (y - 1),
                    ∑ _R ∈ uniformSubsets (n - k) (M - y),
                      (1 + potentialPhi (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) *
                        |(y : ℝ) - (y : ℝ)|)) := by
                  refine Finset.sum_le_sum fun L hL ↦ Finset.sum_le_sum fun R hR ↦ ?_
                  have hS_mem := pivotJoin_mem_uniformSubsets hk1 hkn hy_bds.1 hy_bds.2 hL hR
                  have hcard := (mem_uniformSubsets.mp hS_mem).2
                  rw [sentineledSteps_pivot_hit rfl hk1 hkn hy_bds.1 hy_bds.2 hL hR hcard]
                  rw [Nat.cast_one]; linarith
            _ = (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) *
                  (1 + potentialPhi (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) *
                    |(y : ℝ) - (y : ℝ)|)) := by
                  simp only [Finset.sum_const, nsmul_eq_mul, card_uniformSubsets, Nat.cast_mul,
                    mul_assoc]
        · exact cond_bound_left_branch hx1 hxM rfl hk1 hkn hy_bds.1 hy_bds.2 hxy ih
      have hpos : (0 : ℝ) < (M.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnM)
      have hw1 : ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y = 1 := sum_pivotWeight hk1 hkn hnM
      have hdecomp : expectedSentineledSteps n M x ≤
          1 + ∑ y ∈ Finset.Icc 1 M,
            pivotWeight n M k y *
              potentialPhi (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|) := by
        rw [expectedSentineledSteps_eq_pivot_div hk1 hkn]
        have hsum_le :
            (∑ y ∈ Finset.Icc 1 M,
              ∑ L ∈ uniformSubsets (k - 1) (y - 1),
                ∑ R ∈ uniformSubsets (n - k) (M - y),
                  (sentineledSteps M x (pivotJoin y L R) : ℝ)) / (M.choose n : ℝ) ≤
            (∑ y ∈ Finset.Icc 1 M,
              (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) *
                (1 + potentialPhi (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) *
                  |(y : ℝ) - (x : ℝ)|))) / (M.choose n : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hcond) hpos.le
        refine le_trans hsum_le ?_
        rw [Finset.sum_div]
        have hsplit : ∑ y ∈ Finset.Icc 1 M,
            (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) *
              (1 + potentialPhi (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|)) /
              (M.choose n : ℝ) =
            (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y) +
              ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y *
                potentialPhi (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ pivotWeight_mul_one_add n M k y _
        rw [hsplit, hw1]
      have hjensen :
          ∑ y ∈ Finset.Icc 1 M,
            pivotWeight n M k y *
              potentialPhi (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|) ≤
          potentialPhi (∑ y ∈ Finset.Icc 1 M,
            pivotWeight n M k y *
              (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|)) := by
        simpa [smul_eq_mul] using potentialPhi_concaveOn.le_map_sum
          (fun y _ ↦ pivotWeight_nonneg n M k y) hw1
          (fun y _ ↦ Set.mem_Ici.mpr (by positivity))
      have hdev_le := expected_scaled_deviation_le hnM hx1 hxM rfl hk1 hkn
      have hdev_nn : 0 ≤ ∑ y ∈ Finset.Icc 1 M,
          pivotWeight n M k y *
            (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|) :=
        Finset.sum_nonneg fun y _ ↦ mul_nonneg (pivotWeight_nonneg n M k y) (by positivity)
      have hphi_dev : potentialPhi (∑ y ∈ Finset.Icc 1 M,
          pivotWeight n M k y *
            (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|)) ≤
          potentialPhi (1 + Real.sqrt (μ + 2)) :=
        potentialPhi_monotoneOn (Set.mem_Ici.mpr hdev_nn)
          (Set.mem_Ici.mpr (by positivity)) hdev_le
      have hstep := potentialPhi_step hsmall
      linarith

/-! ### Unsentineled uniform interpolation search & `T(n) = O(log log n)` -/

/-- Uniform expectation of `interpolationSearchSteps (toSortedArray S) x` (with no artificial
sentinels) over all `n`-element subsets `S ⊆ {1, ..., M}`. -/
@[expose] noncomputable def expectedUniformSteps (n M x : ℕ) : ℝ :=
  (∑ S ∈ uniformSubsets n M,
    (interpolationSearchSteps (toSortedArray S) (x : ℤ) : ℝ)) / (M.choose n : ℝ)

/-- Congruence lemma for `expectedUniformSteps`: any function agreeing with
`interpolationSearchSteps (toSortedArray S) x` on `uniformSubsets n M` has the same uniform
average. -/
theorem expectedUniformSteps_eq_of_eq {n M x : ℕ} {f : Finset ℕ → ℝ}
    (h : ∀ S ∈ uniformSubsets n M,
      f S = (interpolationSearchSteps (toSortedArray S) (x : ℤ) : ℝ)) :
    (∑ S ∈ uniformSubsets n M, f S) / (M.choose n : ℝ) = expectedUniformSteps n M x := by
  unfold expectedUniformSteps
  congr 1
  exact Finset.sum_congr rfl h

/-- **Uniform `O(log log n)` probe bound for unsentineled interpolation search** (Section 4,
Item 1, `paper.md:279-281`, citing Perl–Itai–Avni 1978): for every `n ≤ M` and target `x`,
`expectedUniformSteps n M x ≤ 4 * Real.log (Real.log (n + 8)) + 501`. -/
theorem expectedUniformSteps_le {n M x : ℕ} (hnM : n ≤ M) :
    expectedUniformSteps n M x ≤ 4 * Real.log (Real.log ((n : ℝ) + 8)) + 501 := by
  have hphi_ge1 : (1 : ℝ) ≤ potentialPhi (n : ℝ) := by
    linarith [five_hundred_one_le_potentialPhi (Nat.cast_nonneg n)]
  have hpos : (0 : ℝ) < (M.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnM)
  by_cases hn2 : n < 2
  · unfold expectedUniformSteps
    rw [div_le_iff₀ hpos]
    calc
      ∑ S ∈ uniformSubsets n M, (interpolationSearchSteps (toSortedArray S) (x : ℤ) : ℝ)
          ≤ ∑ _S ∈ uniformSubsets n M, (1 : ℝ) := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            have hle := interpolationSearchSteps_le_size (toSortedArray S) (x : ℤ)
            rw [toSortedArray_size, (mem_uniformSubsets.mp hS).2] at hle
            exact_mod_cast (show interpolationSearchSteps (toSortedArray S) (x : ℤ) ≤ 1 by omega)
      _ = (M.choose n : ℝ) * 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, card_uniformSubsets]
      _ ≤ potentialPhi (n : ℝ) * (M.choose n : ℝ) := by nlinarith
  · have hsum_bound :
        ∑ S ∈ uniformSubsets n M, (interpolationSearchSteps (toSortedArray S) (x : ℤ) : ℝ) ≤
          (M.choose n : ℝ) * potentialPhi (n : ℝ) := by
      rw [sum_uniformSubsets_pivot (n := n) (M := M) (k := 1) le_rfl (by omega)]
      have hmin_step : ∀ a ∈ Finset.Icc 1 M,
          ∑ L ∈ uniformSubsets 0 (a - 1),
            ∑ R ∈ uniformSubsets (n - 1) (M - a),
              (interpolationSearchSteps (toSortedArray (pivotJoin a L R)) (x : ℤ) : ℝ) ≤
          (((a - 1).choose 0 * (M - a).choose (n - 1) : ℕ) : ℝ) * potentialPhi (n : ℝ) := by
        intro a ha
        have ha_bds := Finset.mem_Icc.mp ha
        rw [uniformSubsets_zero, Finset.sum_singleton, Nat.choose_zero_right, one_mul]
        rw [sum_uniformSubsets_pivot (n := n - 1) (M := M - a) (k := n - 1) (by omega) le_rfl]
        have hmax_step : ∀ d ∈ Finset.Icc 1 (M - a),
            ∑ S' ∈ uniformSubsets (n - 1 - 1) (d - 1),
              ∑ R₂ ∈ uniformSubsets (n - 1 - (n - 1)) (M - a - d),
                (interpolationSearchSteps
                  (toSortedArray (pivotJoin a ∅ (pivotJoin d S' R₂))) (x : ℤ) : ℝ) ≤
            (((d - 1).choose (n - 1 - 1) * (M - a - d).choose (n - 1 - (n - 1)) : ℕ) : ℝ) *
              potentialPhi (n : ℝ) := by
          intro d hd
          have hd_bds := Finset.mem_Icc.mp hd
          rw [Nat.sub_self, uniformSubsets_zero, Nat.choose_zero_right, mul_one]
          simp only [Finset.sum_singleton]
          have hS'_eq : ∀ S' ∈ uniformSubsets (n - 1 - 1) (d - 1),
              interpolationSearchSteps (toSortedArray (pivotJoin a ∅ (pivotJoin d S' ∅)))
                  (x : ℤ) =
                if a < x ∧ x < a + d then sentineledSteps (d - 1) (x - a) S'
                else if x = a ∨ x = a + d then 1 else 0 := by
            intro S' hS'
            have hR_mem : pivotJoin d S' ∅ ∈ uniformSubsets (n - 1) (M - a) :=
              pivotJoin_mem_uniformSubsets (by omega) le_rfl hd_bds.1 hd_bds.2 hS'
                (by rw [Nat.sub_self]; exact empty_mem_uniformSubsets _)
            have hS_mem : pivotJoin a ∅ (pivotJoin d S' ∅) ∈ uniformSubsets n M :=
              pivotJoin_mem_uniformSubsets (n := n) (M := M) (k := 1) le_rfl
                (by omega) ha_bds.1 ha_bds.2 (empty_mem_uniformSubsets _) hR_mem
            have hcard := (mem_uniformSubsets.mp hS_mem).2
            have hR_card := (mem_uniformSubsets.mp hR_mem).2
            have hS'_card := (mem_uniformSubsets.mp hS').2
            set arr := toSortedArray (pivotJoin a ∅ (pivotJoin d S' ∅))
            have h0 : arr[0]'(by simp [arr, hcard]; omega) = (a : ℤ) := by
              rw [toSortedArray_getElem _ hcard 0 (by omega)]
              rw [(pivotJoin_orderEmbOfFin (n := n) (M := M) (k := 1) le_rfl (by omega)
                ha_bds.1 (empty_mem_uniformSubsets _) hR_mem hcard).1]
            have hlast : arr[n - 1]'(by simp [arr, hcard]; omega) = ((a + d : ℕ) : ℤ) := by
              rw [toSortedArray_getElem _ hcard (n - 1) (by omega)]
              have h1 := (pivotJoin_orderEmbOfFin (n := n) (M := M) (k := 1) le_rfl (by omega)
                ha_bds.1 (empty_mem_uniformSubsets _) hR_mem hcard).2.2 (n - 2) (by omega)
              have h2 := (pivotJoin_orderEmbOfFin (n := n - 1) (M := M - a) (k := n - 1)
                (by omega) le_rfl hd_bds.1 hS'
                (by rw [Nat.sub_self]; exact empty_mem_uniformSubsets _) hR_card).1
              have hidx1 : (⟨n - 1, by omega⟩ : Fin n) = ⟨1 + (n - 2), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hidx2 : (⟨n - 2, by omega⟩ : Fin (n - 1)) = ⟨n - 1 - 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx1, h1, hidx2, h2]
              omega
            rw [toSortedArray_steps_eq_loop (by omega) hcard]
            split_ifs with hmid hend
            · rw [sentineledSteps_eq_loop hS'_card]
              have hre := interpolationSearchLoop_steps_reindex
                (arr₁ := sentineledArray (d - 1) S') (arr₂ := arr)
                (target := ((x - a : ℕ) : ℤ)) (left := 0) (right := n - 1 - 1 + 1)
                (offset := 0) (shift := (a : ℤ))
                (by simp [hS'_card]) (by simp [arr, hcard]; omega)
                (fun i hi₁ hi₂ _ hir ↦ ?_)
              · have htarget : ((x - a : ℕ) : ℤ) + (a : ℤ) = (x : ℤ) := by omega
                have hr_eq : n - 1 - 1 + 1 + 0 = n - 1 := by omega
                rw [htarget, Nat.zero_add] at hre
                exact (congrArg Prod.snd
                  (interpolationSearchLoop_right_eq hr_eq.symm _ _)).trans hre
              · by_cases hi0 : i = 0
                · subst hi0; simp only [Nat.add_zero]
                  rw [h0, sentineledArray_get_zero, zero_add]
                · by_cases hil : i = n - 1 - 1 + 1
                  · subst hil
                    have hl2 : n - 1 - 1 + 1 = n - 1 := by omega
                    have h1 := sentineledArray_get_last_of_card (d - 1) S' hS'_card
                    simp only [Nat.add_zero]
                    rw [h1]
                    simp only [hl2]; rw [hlast]; omega
                  · simp only [Nat.add_zero]
                    rw [toSortedArray_getElem _ hcard i (by omega),
                      sentineledArray_get_interior (d - 1) S' hS'_card (by omega) (by omega)]
                    have h1 := (pivotJoin_orderEmbOfFin (n := n) (M := M) (k := 1) le_rfl
                      (by omega) ha_bds.1 (empty_mem_uniformSubsets _) hR_mem hcard).2.2
                      (i - 1) (by omega)
                    have h2 := (pivotJoin_orderEmbOfFin (n := n - 1) (M := M - a) (k := n - 1)
                      (by omega) le_rfl hd_bds.1 hS'
                      (by rw [Nat.sub_self]; exact empty_mem_uniformSubsets _) hR_card).2.1
                      (i - 1) (by omega)
                    have hidx1 : (⟨i, by omega⟩ : Fin n) = ⟨1 + (i - 1), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [hidx1, h1, h2]
                    push_cast; ring
            · rcases hend with rfl | rfl
              · have hpos0 : interpolationProbe 0 (n - 1)
                    (arr[0]'(by simp [arr, hcard]; omega))
                    (arr[n - 1]'(by simp [arr, hcard]; omega)) (x : ℤ) = 0 := by
                  rw [h0, hlast, interpolationProbe_eq_left]
                have hhit0 : arr[interpolationProbe 0 (n - 1)
                    (arr[0]'(by simp [arr, hcard]; omega))
                    (arr[n - 1]'(by simp [arr, hcard]; omega)) (x : ℤ)]'(
                    by rw [hpos0]; simp [arr, hcard]; omega) = (x : ℤ) := by
                  simp only [hpos0]; exact h0
                rw [interpolationSearchLoop_of_hit (by simp [arr, hcard]; omega) (Nat.zero_le _)
                  (by rw [h0, hlast]; omega) (by rw [h0, hlast]; omega) hhit0]
              · have hpos1 : interpolationProbe 0 (n - 1)
                    (arr[0]'(by simp [arr, hcard]; omega))
                    (arr[n - 1]'(by simp [arr, hcard]; omega)) ((a + d : ℕ) : ℤ) = n - 1 := by
                  rw [h0, hlast, interpolationProbe_eq_right (Nat.zero_le _) (by omega)]
                have hhit1 : arr[interpolationProbe 0 (n - 1)
                    (arr[0]'(by simp [arr, hcard]; omega))
                    (arr[n - 1]'(by simp [arr, hcard]; omega)) ((a + d : ℕ) : ℤ)]'(
                    by rw [hpos1]; simp [arr, hcard]; omega) = ((a + d : ℕ) : ℤ) := by
                  simp only [hpos1]; exact hlast
                rw [interpolationSearchLoop_of_hit (by simp [arr, hcard]; omega) (Nat.zero_le _)
                  (by rw [h0, hlast]; omega) (by rw [h0, hlast]; omega) hhit1]
            · rw [interpolationSearchLoop_of_not_range (by simp [hcard]; omega)
                (Nat.zero_le _) (by rw [h0, hlast]; omega)]
          rw [Finset.sum_congr rfl fun S' hS' ↦ by rw [hS'_eq S' hS']]
          split_ifs with hmid hend
          · by_cases hfit : n - 1 - 1 ≤ d - 1
            · have hsent := sum_sentineledSteps_le_of_expected_le hfit
                (expectedSentineledSteps_le_potentialPhi (n - 1 - 1) (d - 1) (x - a)
                  hfit (by omega) (by omega))
              have hμ_le : rankPotential (n - 1 - 1) (d - 1) (x - a) ≤ (n : ℝ) := by
                have h1 := rankPotential_le_half (n := n - 1 - 1) (M := d - 1) (x := x - a)
                have h2 : ((n - 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
                linarith
              have hphi_le := potentialPhi_monotoneOn
                (Set.mem_Ici.mpr (rankPotential_nonneg (by omega)))
                (Set.mem_Ici.mpr (Nat.cast_nonneg n)) hμ_le
              have hch_nn : (0 : ℝ) ≤ ((d - 1).choose (n - 1 - 1) : ℝ) := Nat.cast_nonneg _
              nlinarith
            · have hch0 : (d - 1).choose (n - 1 - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              have hempty : uniformSubsets (n - 1 - 1) (d - 1) = ∅ := by
                rw [← Finset.card_eq_zero, card_uniformSubsets, hch0]
              simp [hempty, hch0]
          · simp only [Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one, card_uniformSubsets]
            have hnn : (0 : ℝ) ≤ ((d - 1).choose (n - 1 - 1) : ℝ) := Nat.cast_nonneg _
            nlinarith
          · simp only [Nat.cast_zero, Finset.sum_const_zero]
            exact mul_nonneg (Nat.cast_nonneg _) (le_trans (by norm_num) hphi_ge1)
        calc
          ∑ d ∈ Finset.Icc 1 (M - a),
            ∑ S' ∈ uniformSubsets (n - 1 - 1) (d - 1),
              ∑ R₂ ∈ uniformSubsets (n - 1 - (n - 1)) (M - a - d),
                (interpolationSearchSteps
                  (toSortedArray (pivotJoin a ∅ (pivotJoin d S' R₂))) (x : ℤ) : ℝ)
              ≤ ∑ d ∈ Finset.Icc 1 (M - a),
                  (((d - 1).choose (n - 1 - 1) *
                    (M - a - d).choose (n - 1 - (n - 1)) : ℕ) : ℝ) *
                    potentialPhi (n : ℝ) := Finset.sum_le_sum hmax_step
          _ = ((∑ d ∈ Finset.Icc 1 (M - a),
                (d - 1).choose (n - 1 - 1) *
                  (M - a - d).choose (n - 1 - (n - 1)) : ℕ) : ℝ) *
                potentialPhi (n : ℝ) := by rw [← Finset.sum_mul]; push_cast; rfl
          _ = ((M - a).choose (n - 1) : ℝ) * potentialPhi (n : ℝ) := by
                rw [sum_choose_pivot (n := n - 1) (M := M - a) (k := n - 1) (by omega) le_rfl]
      calc
        ∑ a ∈ Finset.Icc 1 M,
          ∑ L ∈ uniformSubsets 0 (a - 1),
            ∑ R ∈ uniformSubsets (n - 1) (M - a),
              (interpolationSearchSteps (toSortedArray (pivotJoin a L R)) (x : ℤ) : ℝ)
            ≤ ∑ a ∈ Finset.Icc 1 M,
                (((a - 1).choose 0 * (M - a).choose (n - 1) : ℕ) : ℝ) *
                  potentialPhi (n : ℝ) := Finset.sum_le_sum hmin_step
        _ = ((∑ a ∈ Finset.Icc 1 M,
              (a - 1).choose (1 - 1) * (M - a).choose (n - 1) : ℕ) : ℝ) *
              potentialPhi (n : ℝ) := by rw [← Finset.sum_mul]; push_cast; rfl
        _ = (M.choose n : ℝ) * potentialPhi (n : ℝ) := by
              rw [sum_choose_pivot (n := n) (M := M) (k := 1) le_rfl (by omega)]
    unfold expectedUniformSteps
    rw [div_le_iff₀ hpos, mul_comm]
    exact hsum_bound

/-- **Asymptotic `T(n) = O(log log n)` time complexity of interpolation search on uniformly
distributed sorted arrays** (Section 4, Item 1, `paper.md:279-281`, citing Perl–Itai–Avni 1978):
for every universe-size schedule `M n ≥ n` and every target schedule `x`, the expected probe count
of `interpolationSearchSteps` is `O(log (log n))`. -/
theorem expectedUniformSteps_isBigO (M x : ℕ → ℕ) (hM : ∀ n, n ≤ M n) :
    (fun n : ℕ ↦ expectedUniformSteps n (M n) (x n)) =O[atTop]
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨510, Filter.eventually_atTop.mpr ⟨21, fun n hn ↦ ?_⟩⟩
  have hnR : (21 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hexp : Real.exp (Real.exp 1) < 21 := by
    have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp (Real.exp 1) < Real.exp 3 :=
      Real.exp_lt_exp.mpr (lt_trans h1 (by norm_num))
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    have h4 : Real.exp 1 * Real.exp 1 * Real.exp 1 < 2.72 * 2.72 * 2.72 := by nlinarith
    linarith [show (2.72 : ℝ) * 2.72 * 2.72 < 21 by norm_num]
  have hlog_ge_e : Real.exp 1 < Real.log (n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) (lt_of_lt_of_le hexp hnR)
    rwa [Real.log_exp] at this
  have hloglog_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    have := Real.log_lt_log (Real.exp_pos 1) hlog_ge_e
    rw [Real.log_exp] at this
    exact le_of_lt this
  have hnn : 0 ≤ expectedUniformSteps n (M n) (x n) := by
    unfold expectedUniformSteps
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by linarith)]
  have hbound := expectedUniformSteps_le (n := n) (M := M n) (x := x n) (hM n)
  have hadd8 : Real.log ((n : ℝ) + 8) ≤ 2 * Real.log (n : ℝ) := by
    have hle : (n : ℝ) + 8 ≤ (n : ℝ) ^ 2 := by nlinarith
    have h := Real.log_le_log (by linarith) hle
    simpa [Real.log_pow] using h
  have hlog2_le : Real.log (Real.log ((n : ℝ) + 8)) ≤ Real.log (Real.log (n : ℝ)) + 1 := by
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans (Real.exp_pos 1) hlog_ge_e
    have h1 := Real.log_le_log (Real.log_pos (by linarith)) hadd8
    rw [Real.log_mul (by norm_num) hlogn_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2lt : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
      have := Real.log_lt_log (by norm_num) h2lt
      rw [Real.log_exp] at this
      exact le_of_lt this
    linarith
  linarith

/-- Non-vacuity witness for `expectedUniformSteps_le`: on `n = 2`, `M = 4`, `x = 2`,
`expectedUniformSteps 2 4 2` is strictly positive and satisfies the uniform bound. -/
theorem uniformInterpolation_nonvacuity :
    0 < expectedUniformSteps 2 4 2 ∧
      expectedUniformSteps 2 4 2 ≤ 4 * Real.log (Real.log ((2 : ℝ) + 8)) + 501 := by
  refine ⟨?_, expectedUniformSteps_le (by decide)⟩
  unfold expectedUniformSteps
  have hch_pos : (0 : ℝ) < ((4 : ℕ).choose 2 : ℝ) := Nat.cast_pos.mpr (by decide)
  apply div_pos _ hch_pos
  set S₀ : Finset ℕ := {1, 2}
  have hmem : S₀ ∈ uniformSubsets 2 4 := by
    rw [mem_uniformSubsets]; decide
  have hcard : S₀.card = 2 := by decide
  have h0 : (toSortedArray S₀)[0]'(by simp [hcard]) = 1 := by
    rw [toSortedArray_getElem S₀ hcard 0 (by decide), Finset.orderEmbOfFin_zero hcard (by decide)]
    have : S₀.min' (by simp [S₀]) = 1 := by decide
    simp [this]
  have h1 : (toSortedArray S₀)[1]'(by simp [hcard]) = 2 := by
    rw [toSortedArray_getElem S₀ hcard 1 (by decide), Finset.orderEmbOfFin_last hcard (by decide)]
    have : S₀.max' (by simp [S₀]) = 2 := by decide
    simp [this]
  have hstep : interpolationSearchSteps (toSortedArray S₀) ((2 : ℕ) : ℤ) = 1 := by
    rw [toSortedArray_steps_eq_loop (by decide) hcard]
    have hpos1 : interpolationProbe 0 1 ((toSortedArray S₀)[0]'(by simp [hcard]))
        ((toSortedArray S₀)[1]'(by simp [hcard])) ((2 : ℕ) : ℤ) = 1 := by
      rw [h0, h1]; decide
    have hhit1 : (toSortedArray S₀)[interpolationProbe 0 1
        ((toSortedArray S₀)[0]'(by simp [hcard]))
        ((toSortedArray S₀)[1]'(by simp [hcard])) ((2 : ℕ) : ℤ)]'(
        by rw [hpos1]; simp [hcard]) = ((2 : ℕ) : ℤ) := by
      simp only [hpos1]; exact h1
    rw [interpolationSearchLoop_of_hit (by simp [hcard]) (by decide)
      (by rw [h0, h1]; omega) (by rw [h0, h1]; omega) hhit1]
  have hle : (interpolationSearchSteps (toSortedArray S₀) ((2 : ℕ) : ℤ) : ℝ) ≤
      ∑ S ∈ uniformSubsets 2 4, (interpolationSearchSteps (toSortedArray S) ((2 : ℕ) : ℤ) : ℝ) :=
    Finset.single_le_sum
      (f := fun S ↦ (interpolationSearchSteps (toSortedArray S) ((2 : ℕ) : ℤ) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) hmem
  rw [hstep] at hle
  simp only [Nat.cast_one] at hle
  linarith

end Papers.arxiv_2311_07826
