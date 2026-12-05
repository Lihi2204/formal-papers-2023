module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Weiner, "Realization of an arbitrary
   structure of perfect distinguishability of states in general probability theory",
   arXiv:2301.06553 (v1), https://arxiv.org/abs/2301.06553v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Basic
public import Papers.arxiv_2301_06553.Distinguishability
public import Papers.arxiv_2301_06553.SimplexProjection

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# State Space Construction and Non-Distinguishability of Dependent Sets

Formalization of Section 3 (Part 1: perturbation points, coordinate estimates, state space `S`,
affine extension on `unitSumHyperplane`, and Proposition 1) of Mihály Weiner, *"Realization of an
arbitrary structure of perfect distinguishability of states in general probability theory"*
(`arXiv:2301.06553v1`).

## Main declarations

* **Vertices, indicators, and perturbation points**: `basisVertex`, `basisVertex_apply`,
  `basisVertex_mem_simplexSet`, `basisVertex_mem_unitSumHyperplane`, `indicatorVec`,
  `indicatorVec_apply`, `indicatorVec_singleton`, `sum_indicatorVec`,
  `indicatorVec_eq_sum_basisVertex`, `constructionEps`, `constructionEps_pos`,
  `natCast_mul_constructionEps`, `perturbPoint`.
* **Coordinate evaluations and bounds**: `perturbPoint_apply_self_of_lt`,
  `perturbPoint_apply_mem_erase_of_lt`, `perturbPoint_apply_notMem_of_lt`,
  `perturbPoint_apply_self_of_eq`, `perturbPoint_apply_ne_of_eq`,
  `perturbPoint_mem_unitSumHyperplane`, `perturbPoint_self_neg`, `perturbPoint_notMem_simplexSet`,
  `neg_two_mul_eps_le_perturbPoint`, `perturbPoint_pos_of_ne`,
  `two_mul_n_mul_eps_le_perturbPoint_of_mem_erase`, `perturbPoint_notMem_lt_n_mul_eps`,
  `n_mul_eps_lt_perturbPoint_of_mem_erase`, `perturbPoint_notMem_lt_mem_erase`.
* **Constructed state space**: `stateSpaceGenerators`, `mem_stateSpaceGenerators_iff`,
  `stateSpace`, `stateSpace_def`, `stateSpaceVertex`, `coe_stateSpaceVertex`,
  `convex_stateSpace`, `isCompact_stateSpace`, `basisVertex_mem_stateSpace`,
  `simplexSet_subset_stateSpace`, `perturbPoint_mem_stateSpace`,
  `stateSpace_subset_unitSumHyperplane`, `stateSpace_eq_simplexSet_of_univ`.
* **Affine extension and non-distinguishability of minimally dependent sets**:
  `affineMap_unitSumHyperplane_eq`, `not_isJPD_of_isMinimallyDependent`.

## Source correspondence

* Section 3 ("The construction", Equations (185), (190), (200)–(209)): `basisVertex`,
  `indicatorVec`, `constructionEps`, `perturbPoint`, coordinate bounds, `stateSpaceGenerators`,
  `stateSpace`, `stateSpaceVertex`.
* Section 3, Proposition 1: `affineMap_unitSumHyperplane_eq`,
  `not_isJPD_of_isMinimallyDependent`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2301_06553

/-! ### Basis Vertices, Indicator Vectors, and Perturbation Scale -/

/-- The `j`-th standard basis vertex in `Fin n → ℝ`. -/
@[expose]
def basisVertex (n : ℕ) (j : Fin n) : Fin n → ℝ :=
  Pi.single j 1

/-- Coordinate evaluation of `basisVertex n j`. -/
@[simp]
theorem basisVertex_apply (n : ℕ) (j i : Fin n) :
    basisVertex n j i = if i = j then 1 else 0 :=
  Pi.single_apply j (1 : ℝ) i

/-- Every `basisVertex n j` belongs to `simplexSet (Fin n)`. -/
theorem basisVertex_mem_simplexSet (n : ℕ) (j : Fin n) :
    basisVertex n j ∈ simplexSet (Fin n) :=
  single_mem_simplexSet j

/-- Every `basisVertex n j` belongs to `unitSumHyperplane (Fin n)`. -/
theorem basisVertex_mem_unitSumHyperplane (n : ℕ) (j : Fin n) :
    basisVertex n j ∈ unitSumHyperplane (Fin n) :=
  simplexSet_subset_unitSumHyperplane (Fin n) (basisVertex_mem_simplexSet n j)

/-- The indicator vector of a finite subset `H ⊆ Fin n` in `Fin n → ℝ`. -/
@[expose]
def indicatorVec (n : ℕ) (H : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ H then 1 else 0

/-- Coordinate evaluation of `indicatorVec n H`. -/
@[simp]
theorem indicatorVec_apply (n : ℕ) (H : Finset (Fin n)) (i : Fin n) :
    indicatorVec n H i = if i ∈ H then 1 else 0 :=
  rfl

/-- The indicator vector of a singleton `{j}` equals `basisVertex n j`. -/
@[simp]
theorem indicatorVec_singleton (n : ℕ) (j : Fin n) :
    indicatorVec n {j} = basisVertex n j := by
  ext i
  simp [Finset.mem_singleton]

/-- The sum of coordinates of `indicatorVec n H` equals `H.card`. -/
theorem sum_indicatorVec (n : ℕ) (H : Finset (Fin n)) :
    ∑ i : Fin n, indicatorVec n H i = (H.card : ℝ) := by
  simp [indicatorVec_apply]

/-- `indicatorVec n H` is the sum of `basisVertex n j` over `j ∈ H`. -/
theorem indicatorVec_eq_sum_basisVertex (n : ℕ) (H : Finset (Fin n)) :
    indicatorVec n H = ∑ j ∈ H, basisVertex n j := by
  ext i
  simp [Finset.sum_ite_eq]

/-- The perturbation parameter `ε = 1 / (3 * n^2)`. -/
@[expose]
def constructionEps (n : ℕ) : ℝ :=
  1 / (3 * (n : ℝ) ^ 2)

/-- For `0 < n`, `constructionEps n` is strictly positive. -/
theorem constructionEps_pos {n : ℕ} (hn : 0 < n) : 0 < constructionEps n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [constructionEps]
  positivity

/-- For `0 < n`, `(n : ℝ) * constructionEps n = 1 / (3 * (n : ℝ))`. -/
theorem natCast_mul_constructionEps {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * constructionEps n = 1 / (3 * (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [constructionEps]
  field_simp

/-! ### Perturbation Points and Coordinate Estimates -/

/-- The perturbation point `q_H^{(j)} ∈ Fin n → ℝ` associated to a subset `H ⊆ Fin n` and an
element `j ∈ H`. -/
@[expose]
def perturbPoint (n : ℕ) (H : Finset (Fin n)) (j : Fin n) : Fin n → ℝ :=
  if H.card < n then
    (-2 * constructionEps n) • basisVertex n j +
      ((1 - constructionEps n * ((H.card : ℝ) - 2)) / ((H.card : ℝ) - 1)) •
        indicatorVec n (H.erase j) +
      (constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ))) •
        indicatorVec n (Finset.univ \ H)
  else
    (-constructionEps n) • basisVertex n j +
      ((1 + constructionEps n) / ((n : ℝ) - 1)) •
        indicatorVec n (Finset.univ.erase j)

/-- Definitional equation for `perturbPoint`. -/
theorem perturbPoint_def (n : ℕ) (H : Finset (Fin n)) (j : Fin n) :
    perturbPoint n H j =
      if H.card < n then
        (-2 * constructionEps n) • basisVertex n j +
          ((1 - constructionEps n * ((H.card : ℝ) - 2)) / ((H.card : ℝ) - 1)) •
            indicatorVec n (H.erase j) +
          (constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ))) •
            indicatorVec n (Finset.univ \ H)
      else
        (-constructionEps n) • basisVertex n j +
          ((1 + constructionEps n) / ((n : ℝ) - 1)) •
            indicatorVec n (Finset.univ.erase j) :=
  rfl

/-- Coordinate of `perturbPoint n H j` at `j` when `H.card < n` and `j ∈ H`. -/
theorem perturbPoint_apply_self_of_lt {n : ℕ} {H : Finset (Fin n)} {j : Fin n}
    (hcard : H.card < n) (hj : j ∈ H) :
    perturbPoint n H j j = -2 * constructionEps n := by
  rw [perturbPoint_def]
  split_ifs
  simp [hj]

/-- Coordinate of `perturbPoint n H j` at `i ∈ H \ {j}` when `H.card < n`. -/
theorem perturbPoint_apply_mem_erase_of_lt {n : ℕ} {H : Finset (Fin n)} {j i : Fin n}
    (hcard : H.card < n) (hi : i ∈ H) (hij : i ≠ j) :
    perturbPoint n H j i =
      (1 - constructionEps n * ((H.card : ℝ) - 2)) / ((H.card : ℝ) - 1) := by
  rw [perturbPoint_def]
  split_ifs
  simp [hij, hi]

/-- Coordinate of `perturbPoint n H j` at `b ∉ H` when `H.card < n` and `j ∈ H`. -/
theorem perturbPoint_apply_notMem_of_lt {n : ℕ} {H : Finset (Fin n)} {j b : Fin n}
    (hcard : H.card < n) (hj : j ∈ H) (hb : b ∉ H) :
    perturbPoint n H j b =
      constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ)) := by
  have hbj : b ≠ j := fun h => hb (h ▸ hj)
  rw [perturbPoint_def]
  split_ifs
  simp [hbj, hb]

/-- Coordinate of `perturbPoint n H j` at `j` when `H.card = n`. -/
theorem perturbPoint_apply_self_of_eq {n : ℕ} {H : Finset (Fin n)} {j : Fin n}
    (hcard : H.card = n) :
    perturbPoint n H j j = -constructionEps n := by
  rw [perturbPoint_def]
  split_ifs with hlt
  · omega
  · simp

/-- Coordinate of `perturbPoint n H j` at `i ≠ j` when `H.card = n`. -/
theorem perturbPoint_apply_ne_of_eq {n : ℕ} {H : Finset (Fin n)} {j i : Fin n}
    (hcard : H.card = n) (hij : i ≠ j) :
    perturbPoint n H j i = (1 + constructionEps n) / ((n : ℝ) - 1) := by
  rw [perturbPoint_def]
  split_ifs with hlt
  · omega
  · simp [hij]

private lemma card_le_nat (n : ℕ) (H : Finset (Fin n)) : H.card ≤ n := by
  simpa using Finset.card_le_univ H

private lemma one_sub_eps_mul_pos {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (5 : ℝ) / 6 ≤ 1 - constructionEps n * ((m : ℝ) - 2) := by
  have hn2 : 2 ≤ n := hm.trans hmn
  have hn0 : 0 < n := by omega
  have hn_real : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
  have hm_real : (m : ℝ) - 2 ≤ n := by
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    linarith
  have heps : 0 < constructionEps n := constructionEps_pos hn0
  have hprod : constructionEps n * ((m : ℝ) - 2) ≤ (n : ℝ) * constructionEps n := by
    rw [mul_comm (constructionEps n)]
    exact mul_le_mul_of_nonneg_right hm_real heps.le
  have hmul : (n : ℝ) * constructionEps n ≤ 1 / 6 := by
    rw [natCast_mul_constructionEps hn0]
    have h6 : (6 : ℝ) ≤ 3 * (n : ℝ) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h6
  linarith

private lemma two_mul_n_mul_eps_le_mem_erase_coeff {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    2 * (n : ℝ) * constructionEps n ≤
      (1 - constructionEps n * ((m : ℝ) - 2)) / ((m : ℝ) - 1) := by
  have hn0 : 0 < n := by omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm' : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
    linarith
  have hm1_le : (m : ℝ) - 1 ≤ n := by
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn.le
    linarith
  have hnum : (5 : ℝ) / 6 ≤ 1 - constructionEps n * ((m : ℝ) - 2) :=
    one_sub_eps_mul_pos hm hmn.le
  have hdiv : (5 : ℝ) / (6 * (n : ℝ)) ≤
      (1 - constructionEps n * ((m : ℝ) - 2)) / ((m : ℝ) - 1) := by
    rw [div_le_div_iff₀ (by positivity) hm1_pos]
    calc
      5 * ((m : ℝ) - 1) ≤ 5 * (n : ℝ) := by nlinarith
      _ = (5 / 6) * (6 * (n : ℝ)) := by ring
      _ ≤ (1 - constructionEps n * ((m : ℝ) - 2)) * (6 * (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hnum (by positivity)
  have hlhs : 2 * (n : ℝ) * constructionEps n = 2 / (3 * (n : ℝ)) := by
    rw [mul_assoc, natCast_mul_constructionEps hn0]
    ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have h45 : (2 : ℝ) / (3 * (n : ℝ)) ≤ 5 / (6 * (n : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

private lemma two_mul_n_mul_eps_le_univ_coeff {n : ℕ} (hn : 1 < n) :
    2 * (n : ℝ) * constructionEps n ≤ (1 + constructionEps n) / ((n : ℝ) - 1) := by
  have hn0 : 0 < n := by omega
  have hn_real : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have heps : 0 < constructionEps n := constructionEps_pos hn0
  have hlhs : 2 * (n : ℝ) * constructionEps n = 2 / (3 * (n : ℝ)) := by
    rw [mul_assoc, natCast_mul_constructionEps hn0]
    ring
  rw [hlhs, div_le_div_iff₀ (by positivity) hn1_pos]
  nlinarith

/-- For `2 ≤ H.card` and `j ∈ H`, `perturbPoint n H j` lies in `unitSumHyperplane (Fin n)`. -/
theorem perturbPoint_mem_unitSumHyperplane {n : ℕ} {H : Finset (Fin n)} {j : Fin n}
    (hm : 2 ≤ H.card) (hj : j ∈ H) :
    perturbPoint n H j ∈ unitSumHyperplane (Fin n) := by
  rw [mem_unitSumHyperplane_iff]
  have hle : H.card ≤ n := card_le_nat n H
  have hn2 : 2 ≤ n := hm.trans hle
  have h1 : ∑ i : Fin n, basisVertex n j i = 1 :=
    (mem_unitSumHyperplane_iff _).mp (basisVertex_mem_unitSumHyperplane n j)
  rw [perturbPoint_def]
  split_ifs with hcard
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1, sum_indicatorVec]
    have herase : ((H.erase j).card : ℝ) = (H.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hj, Nat.cast_sub (by omega), Nat.cast_one]
    have hsdiff : ((Finset.univ \ H).card : ℝ) = (n : ℝ) - (H.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hle]
    have hm1 : (H.card : ℝ) - 1 ≠ 0 := by
      have hm' : (2 : ℝ) ≤ H.card := Nat.cast_le.mpr hm
      linarith
    have hnm : (n : ℝ) - (H.card : ℝ) ≠ 0 := by
      have hcard' : (H.card : ℝ) < n := Nat.cast_lt.mpr hcard
      linarith
    rw [herase, hsdiff]
    field_simp
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1, sum_indicatorVec]
    have herase : ((Finset.univ.erase j).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
      linarith
    rw [herase]
    field_simp
    ring

/-- The `j`-th coordinate of `perturbPoint n H j` is strictly negative for `j ∈ H`. -/
theorem perturbPoint_self_neg {n : ℕ} {H : Finset (Fin n)} {j : Fin n} (hj : j ∈ H) :
    perturbPoint n H j j < 0 := by
  have hn0 : 0 < n := j.pos
  have heps : 0 < constructionEps n := constructionEps_pos hn0
  have hle : H.card ≤ n := card_le_nat n H
  by_cases hcard : H.card < n
  · rw [perturbPoint_apply_self_of_lt hcard hj]
    linarith
  · rw [perturbPoint_apply_self_of_eq (by omega)]
    linarith

/-- For `j ∈ H`, `perturbPoint n H j` does not belong to `simplexSet (Fin n)`. -/
theorem perturbPoint_notMem_simplexSet {n : ℕ} {H : Finset (Fin n)} {j : Fin n} (hj : j ∈ H) :
    perturbPoint n H j ∉ simplexSet (Fin n) := by
  intro hp
  rw [mem_simplexSet_iff] at hp
  exact (perturbPoint_self_neg hj).not_ge (hp.1 j)

/-- Every coordinate of `perturbPoint n H j` is at least `-2 * constructionEps n`. -/
theorem neg_two_mul_eps_le_perturbPoint {n : ℕ} {H : Finset (Fin n)} {j : Fin n}
    (hm : 2 ≤ H.card) (hj : j ∈ H) :
    ∀ i : Fin n, -2 * constructionEps n ≤ perturbPoint n H j i := by
  have hle : H.card ≤ n := card_le_nat n H
  have hn2 : 2 ≤ n := hm.trans hle
  have hn0 : 0 < n := by omega
  have heps : 0 < constructionEps n := constructionEps_pos hn0
  intro i
  by_cases hij : i = j
  · subst hij
    by_cases hcard : H.card < n
    · rw [perturbPoint_apply_self_of_lt hcard hj]
    · rw [perturbPoint_apply_self_of_eq (by omega)]
      linarith
  · by_cases hcard : H.card < n
    · by_cases hi : i ∈ H
      · rw [perturbPoint_apply_mem_erase_of_lt hcard hi hij]
        have hpos : 0 ≤ 2 * (n : ℝ) * constructionEps n := by positivity
        exact le_trans (by linarith) (hpos.trans (two_mul_n_mul_eps_le_mem_erase_coeff hm hcard))
      · rw [perturbPoint_apply_notMem_of_lt hcard hj hi]
        have hnm : (0 : ℝ) < (n : ℝ) - (H.card : ℝ) := by
          have hcard' : (H.card : ℝ) < n := Nat.cast_lt.mpr hcard
          linarith
        have hpos : 0 ≤ constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ)) := by
          positivity
        linarith
    · rw [perturbPoint_apply_ne_of_eq (by omega) hij]
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
        have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
        linarith
      have hpos : 0 ≤ (1 + constructionEps n) / ((n : ℝ) - 1) := by positivity
      linarith

/-- Every coordinate of `perturbPoint n H j` away from `j` is strictly positive. -/
theorem perturbPoint_pos_of_ne {n : ℕ} {H : Finset (Fin n)} {j : Fin n}
    (hm : 2 ≤ H.card) (hj : j ∈ H) :
    ∀ {i : Fin n}, i ≠ j → 0 < perturbPoint n H j i := by
  have hle : H.card ≤ n := card_le_nat n H
  have hn2 : 2 ≤ n := hm.trans hle
  have hn0 : 0 < n := by omega
  have heps : 0 < constructionEps n := constructionEps_pos hn0
  intro i hij
  by_cases hcard : H.card < n
  · by_cases hi : i ∈ H
    · rw [perturbPoint_apply_mem_erase_of_lt hcard hi hij]
      have hpos : 0 < 2 * (n : ℝ) * constructionEps n := by positivity
      exact lt_of_lt_of_le hpos (two_mul_n_mul_eps_le_mem_erase_coeff hm hcard)
    · rw [perturbPoint_apply_notMem_of_lt hcard hj hi]
      have hm_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (by omega)
      have hnm : (0 : ℝ) < (n : ℝ) - (H.card : ℝ) := by
        have hcard' : (H.card : ℝ) < n := Nat.cast_lt.mpr hcard
        linarith
      positivity
  · rw [perturbPoint_apply_ne_of_eq (by omega) hij]
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
      linarith
    positivity

/-- For `i ∈ H` with `i ≠ j`, `2 * n * constructionEps n ≤ perturbPoint n H j i`. -/
theorem two_mul_n_mul_eps_le_perturbPoint_of_mem_erase {n : ℕ} {H : Finset (Fin n)} {j : Fin n}
    (hm : 2 ≤ H.card) :
    ∀ {i : Fin n}, i ∈ H → i ≠ j → 2 * (n : ℝ) * constructionEps n ≤ perturbPoint n H j i := by
  have hle : H.card ≤ n := card_le_nat n H
  have hn2 : 2 ≤ n := hm.trans hle
  intro i hi hij
  by_cases hcard : H.card < n
  · rw [perturbPoint_apply_mem_erase_of_lt hcard hi hij]
    exact two_mul_n_mul_eps_le_mem_erase_coeff hm hcard
  · rw [perturbPoint_apply_ne_of_eq (by omega) hij]
    exact two_mul_n_mul_eps_le_univ_coeff (by omega)

/-- When `H.card < n` and `b ∉ H`, `perturbPoint n H j b < n * constructionEps n`. -/
theorem perturbPoint_notMem_lt_n_mul_eps {n : ℕ} {H : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ H) (hcard : H.card < n) :
    ∀ {b : Fin n}, b ∉ H → perturbPoint n H j b < (n : ℝ) * constructionEps n := by
  have hm1 : 1 ≤ H.card := Finset.card_pos.mpr ⟨j, hj⟩
  have hn0 : 0 < n := by omega
  have heps : 0 < constructionEps n := constructionEps_pos hn0
  intro b hb
  rw [perturbPoint_apply_notMem_of_lt hcard hj hb]
  have hnm : (0 : ℝ) < (n : ℝ) - (H.card : ℝ) := by
    have hcard' : (H.card : ℝ) < n := Nat.cast_lt.mpr hcard
    linarith
  have hm_le : (H.card : ℝ) ≤ (n : ℝ) - 1 := by
    have hle1 : H.card ≤ n - 1 := Nat.le_pred_of_lt hcard
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
    exact Nat.cast_le.mpr hle1
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hquad : (H.card : ℝ) * ((n : ℝ) + 1) < (n : ℝ) ^ 2 := by
    calc
      (H.card : ℝ) * ((n : ℝ) + 1) ≤ ((n : ℝ) - 1) * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hm_le hn_nonneg
      _ = (n : ℝ) ^ 2 - 1 := by ring
      _ < (n : ℝ) ^ 2 := by linarith
  have hdiv : (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ)) < n := by
    rw [div_lt_iff₀ hnm]
    linarith
  calc
    constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ))
      = constructionEps n * ((H.card : ℝ) / ((n : ℝ) - (H.card : ℝ))) := by ring
    _ < constructionEps n * n := mul_lt_mul_of_pos_left hdiv heps
    _ = (n : ℝ) * constructionEps n := mul_comm _ _

/-- When `H.card < n` and `i ∈ H` with `i ≠ j`,
`n * constructionEps n < perturbPoint n H j i`. -/
theorem n_mul_eps_lt_perturbPoint_of_mem_erase {n : ℕ} {H : Finset (Fin n)} {j : Fin n}
    (hm : 2 ≤ H.card) (hcard : H.card < n) :
    ∀ {i : Fin n}, i ∈ H → i ≠ j → (n : ℝ) * constructionEps n < perturbPoint n H j i := by
  have hn0 : 0 < n := by omega
  have heps : 0 < constructionEps n := constructionEps_pos hn0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  intro i hi hij
  have h1 : (n : ℝ) * constructionEps n < 2 * (n : ℝ) * constructionEps n := by
    have hprod : 0 < (n : ℝ) * constructionEps n := mul_pos hn_pos heps
    linarith
  exact lt_of_lt_of_le h1 (two_mul_n_mul_eps_le_perturbPoint_of_mem_erase hm hi hij)

/-- When `H.card < n`, `i ∈ H` with `i ≠ j`, and `b ∉ H`,
`perturbPoint n H j b < perturbPoint n H j i`. -/
theorem perturbPoint_notMem_lt_mem_erase {n : ℕ} {H : Finset (Fin n)} {j : Fin n}
    (hm : 2 ≤ H.card) (hj : j ∈ H) (hcard : H.card < n) :
    ∀ {i b : Fin n}, i ∈ H → i ≠ j → b ∉ H → perturbPoint n H j b < perturbPoint n H j i := by
  intro i b hi hij hb
  exact (perturbPoint_notMem_lt_n_mul_eps hj hcard hb).trans
    (n_mul_eps_lt_perturbPoint_of_mem_erase hm hcard hi hij)

/-! ### Constructed State Space -/

/-- The generating set of the state space `S` for an independence system `𝒜` on `Fin n`. -/
@[expose]
def stateSpaceGenerators (n : ℕ) (𝒜 : Set (Finset (Fin n))) : Set (Fin n → ℝ) :=
  Set.range (basisVertex n) ∪
    { x | ∃ H : Finset (Fin n), IsMinimallyDependent 𝒜 H ∧ ∃ j ∈ H, x = perturbPoint n H j }

/-- Membership characterization for `stateSpaceGenerators n 𝒜`. -/
@[simp]
theorem mem_stateSpaceGenerators_iff (n : ℕ) (𝒜 : Set (Finset (Fin n))) (x : Fin n → ℝ) :
    x ∈ stateSpaceGenerators n 𝒜 ↔
      (∃ j : Fin n, basisVertex n j = x) ∨
        (∃ H : Finset (Fin n), IsMinimallyDependent 𝒜 H ∧ ∃ j ∈ H, x = perturbPoint n H j) :=
  Iff.rfl

/-- The convex state space `S ⊆ Fin n → ℝ` associated to an independence system `𝒜` on
`Fin n`. -/
@[expose]
def stateSpace (n : ℕ) (𝒜 : Set (Finset (Fin n))) : Set (Fin n → ℝ) :=
  convexHull ℝ (stateSpaceGenerators n 𝒜)

/-- Definitional equation for `stateSpace`. -/
theorem stateSpace_def (n : ℕ) (𝒜 : Set (Finset (Fin n))) :
    stateSpace n 𝒜 = convexHull ℝ (stateSpaceGenerators n 𝒜) :=
  rfl

/-- `stateSpace n 𝒜` is convex. -/
theorem convex_stateSpace (n : ℕ) (𝒜 : Set (Finset (Fin n))) :
    Convex ℝ (stateSpace n 𝒜) :=
  convex_convexHull ℝ (stateSpaceGenerators n 𝒜)

/-- Every `basisVertex n j` belongs to `stateSpace n 𝒜`. -/
theorem basisVertex_mem_stateSpace (n : ℕ) (𝒜 : Set (Finset (Fin n))) (j : Fin n) :
    basisVertex n j ∈ stateSpace n 𝒜 :=
  subset_convexHull ℝ (stateSpaceGenerators n 𝒜) (Or.inl ⟨j, rfl⟩)

/-- The `j`-th standard basis vertex viewed as an element of `stateSpace n 𝒜`. -/
@[expose]
def stateSpaceVertex (n : ℕ) (𝒜 : Set (Finset (Fin n))) (j : Fin n) : stateSpace n 𝒜 :=
  ⟨basisVertex n j, basisVertex_mem_stateSpace n 𝒜 j⟩

/-- Coercion of `stateSpaceVertex n 𝒜 j` to `Fin n → ℝ` is `basisVertex n j`. -/
@[simp]
theorem coe_stateSpaceVertex (n : ℕ) (𝒜 : Set (Finset (Fin n))) (j : Fin n) :
    (stateSpaceVertex n 𝒜 j : Fin n → ℝ) = basisVertex n j :=
  rfl

/-- `stateSpace n 𝒜` is compact in `Fin n → ℝ`. -/
theorem isCompact_stateSpace (n : ℕ) (𝒜 : Set (Finset (Fin n))) :
    IsCompact (stateSpace n 𝒜) := by
  have hfin_pert :
      ({ x : Fin n → ℝ | ∃ H : Finset (Fin n),
        IsMinimallyDependent 𝒜 H ∧ ∃ j ∈ H, x = perturbPoint n H j }).Finite := by
    have heq :
        ({ x : Fin n → ℝ |
          ∃ H : Finset (Fin n), IsMinimallyDependent 𝒜 H ∧ ∃ j ∈ H, x = perturbPoint n H j }) =
          ↑((minDependentSets 𝒜).biUnion fun H => H.image (perturbPoint n H)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion,
        Finset.mem_coe, mem_minDependentSets, Set.mem_image]
      constructor
      · rintro ⟨H, hH, j, hj, rfl⟩
        exact ⟨H, hH, j, hj, rfl⟩
      · rintro ⟨H, hH, j, hj, rfl⟩
        exact ⟨H, hH, j, hj, rfl⟩
    rw [heq]
    exact Finset.finite_toSet _
  have hfin : (stateSpaceGenerators n 𝒜).Finite :=
    (Set.finite_range (basisVertex n)).union hfin_pert
  rw [stateSpace_def]
  exact hfin.isCompact_convexHull ℝ

/-- The standard simplex `simplexSet (Fin n)` is contained in `stateSpace n 𝒜`. -/
theorem simplexSet_subset_stateSpace (n : ℕ) (𝒜 : Set (Finset (Fin n))) :
    simplexSet (Fin n) ⊆ stateSpace n 𝒜 := by
  have hrange : (Set.range fun i : Fin n => Pi.single i (1 : ℝ)) ⊆ stateSpaceGenerators n 𝒜 := by
    rintro _ ⟨i, rfl⟩
    exact Or.inl ⟨i, rfl⟩
  rw [← convexHull_range_single_eq_simplexSet (Fin n), stateSpace_def]
  exact convexHull_mono hrange

/-- Every perturbation point `perturbPoint n H j` for a minimally dependent set `H` and `j ∈ H`
belongs to `stateSpace n 𝒜`. -/
theorem perturbPoint_mem_stateSpace {n : ℕ} {𝒜 : Set (Finset (Fin n))} {H : Finset (Fin n)}
    (hH : IsMinimallyDependent 𝒜 H) {j : Fin n} (hj : j ∈ H) :
    perturbPoint n H j ∈ stateSpace n 𝒜 :=
  subset_convexHull ℝ (stateSpaceGenerators n 𝒜) (Or.inr ⟨H, hH, j, hj, rfl⟩)

/-- For an independence system `𝒜`, `stateSpace n 𝒜` is contained in `unitSumHyperplane (Fin n)`. -/
theorem stateSpace_subset_unitSumHyperplane {n : ℕ} {𝒜 : Set (Finset (Fin n))}
    (h𝒜 : IsIndepSystem 𝒜) :
    stateSpace n 𝒜 ⊆ unitSumHyperplane (Fin n) := by
  have hconv : Convex ℝ (unitSumHyperplane (Fin n)) := by
    intro x hx y hy a b ha hb hab
    simpa [Convexity.convexCombPair_eq_sum] using
      (convex_unitSumHyperplane (Fin n)).convexCombPair_mem hx hy ha hb hab
  rw [stateSpace_def]
  refine convexHull_min ?_ hconv
  rintro x (⟨j, rfl⟩ | ⟨H, hH, j, hj, rfl⟩)
  · exact basisVertex_mem_unitSumHyperplane n j
  · exact perturbPoint_mem_unitSumHyperplane (two_le_card_of_isMinimallyDependent h𝒜 hH) hj

/-- If `Finset.univ ∈ 𝒜` for an independence system `𝒜`, then `stateSpace n 𝒜` coincides with
`simplexSet (Fin n)`. -/
theorem stateSpace_eq_simplexSet_of_univ {n : ℕ} {𝒜 : Set (Finset (Fin n))}
    (h𝒜 : IsIndepSystem 𝒜) (huniv : (Finset.univ : Finset (Fin n)) ∈ 𝒜) :
    stateSpace n 𝒜 = simplexSet (Fin n) := by
  have hgen : stateSpaceGenerators n 𝒜 = Set.range (basisVertex n) := by
    ext x
    simp only [mem_stateSpaceGenerators_iff, Set.mem_range, or_iff_left_iff_imp]
    rintro ⟨H, hH, _⟩
    exact False.elim (hH.1 (h𝒜.subset huniv (Finset.subset_univ H)))
  rw [stateSpace_def, hgen]
  exact convexHull_range_single_eq_simplexSet (Fin n)

/-! ### Affine Extension on the Unit-Sum Hyperplane -/

private lemma affineMap_finset_convexComb_eq {n : ℕ} {S : Set (Fin n → ℝ)} (hS : Convex ℝ S)
    {κ : Type*} (Φ : S → (κ → ℝ))
    (hΦ : ∀ (u v : S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      Φ ⟨a • (u : Fin n → ℝ) + b • (v : Fin n → ℝ), hS u.2 v.2 ha hb hab⟩ =
        a • Φ u + b • Φ v)
    (s : Finset (Fin n)) (v : Fin n → S) :
    ∀ (w : Fin n → ℝ), (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
      ∃ hmem : (∑ i ∈ s, w i • (v i : Fin n → ℝ)) ∈ S,
        Φ ⟨∑ i ∈ s, w i • (v i : Fin n → ℝ), hmem⟩ = ∑ i ∈ s, w i • Φ (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro w _ hw1
    simp at hw1
  | insert a s ha ih =>
    intro w hw0 hw1
    rw [Finset.sum_insert ha] at hw1
    have hwa : 0 ≤ w a := hw0 a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw0 i (Finset.mem_insert_of_mem hi)
    set b : ℝ := ∑ i ∈ s, w i
    have hb0 : 0 ≤ b := Finset.sum_nonneg hws
    by_cases hb : b = 0
    · have hzero : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hws).mp hb
      have hwa1 : w a = 1 := by linarith
      have hsum_v : (∑ i ∈ insert a s, w i • (v i : Fin n → ℝ)) = (v a : Fin n → ℝ) := by
        rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun i hi => by simp [hzero i hi]),
          add_zero, hwa1, one_smul]
      have hsum_phi : (∑ i ∈ insert a s, w i • Φ (v i)) = Φ (v a) := by
        rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun i hi => by simp [hzero i hi]),
          add_zero, hwa1, one_smul]
      refine ⟨hsum_v ▸ (v a).2, ?_⟩
      have hsub :
          (⟨∑ i ∈ insert a s, w i • (v i : Fin n → ℝ), hsum_v ▸ (v a).2⟩ : S) = v a :=
        Subtype.ext hsum_v
      rw [hsub, hsum_phi]
    · let w' : Fin n → ℝ := fun i => w i / b
      have hw'0 : ∀ i ∈ s, 0 ≤ w' i := fun i hi => div_nonneg (hws i hi) hb0
      have hw'1 : ∑ i ∈ s, w' i = 1 := by
        simp only [w', ← Finset.sum_div]
        exact div_self hb
      obtain ⟨hu_mem, hu_phi⟩ := ih w' hw'0 hw'1
      let u : S := ⟨∑ i ∈ s, w' i • (v i : Fin n → ℝ), hu_mem⟩
      have hbu : b • (u : Fin n → ℝ) = ∑ i ∈ s, w i • (v i : Fin n → ℝ) := by
        simp only [u, Finset.smul_sum, w', smul_smul, mul_div_cancel₀ _ hb]
      have hcomb_eq :
          (∑ i ∈ insert a s, w i • (v i : Fin n → ℝ)) =
            w a • (v a : Fin n → ℝ) + b • (u : Fin n → ℝ) := by
        rw [Finset.sum_insert ha, hbu]
      have hmem : (∑ i ∈ insert a s, w i • (v i : Fin n → ℝ)) ∈ S := by
        rw [hcomb_eq]
        exact hS (v a).2 u.2 hwa hb0 hw1
      refine ⟨hmem, ?_⟩
      have hsub :
          (⟨∑ i ∈ insert a s, w i • (v i : Fin n → ℝ), hmem⟩ : S) =
            ⟨w a • (v a : Fin n → ℝ) + b • (u : Fin n → ℝ), hS (v a).2 u.2 hwa hb0 hw1⟩ :=
        Subtype.ext hcomb_eq
      rw [hsub, hΦ (v a) u hwa hb0 hw1, hu_phi, Finset.sum_insert ha, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [w', smul_smul, mul_div_cancel₀ _ hb]

private lemma affineMap_simplexSet_eq {n : ℕ} {S : Set (Fin n → ℝ)} (hS : Convex ℝ S)
    (hsimp : simplexSet (Fin n) ⊆ S) {κ : Type*} (Φ : S → (κ → ℝ))
    (hΦ : ∀ (u v : S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      Φ ⟨a • (u : Fin n → ℝ) + b • (v : Fin n → ℝ), hS u.2 v.2 ha hb hab⟩ =
        a • Φ u + b • Φ v)
    {q : Fin n → ℝ} (hq : q ∈ simplexSet (Fin n)) :
    Φ ⟨q, hsimp hq⟩ =
      ∑ i : Fin n, q i • Φ ⟨basisVertex n i, hsimp (basisVertex_mem_simplexSet n i)⟩ := by
  let v : Fin n → S := fun i => ⟨basisVertex n i, hsimp (basisVertex_mem_simplexSet n i)⟩
  have hsum_q : (∑ i : Fin n, q i • (v i : Fin n → ℝ)) = q := by
    ext j
    simp [v]
  obtain ⟨hmem, hphi⟩ :=
    affineMap_finset_convexComb_eq hS Φ hΦ Finset.univ v q (fun i _ => hq.1 i) hq.2
  have hsub : (⟨q, hsimp hq⟩ : S) = ⟨∑ i : Fin n, q i • (v i : Fin n → ℝ), hmem⟩ :=
    Subtype.ext hsum_q.symm
  rw [hsub, hphi]

/-- Any map `Φ : S → (κ → ℝ)` preserving binary convex combinations on a convex set
`S ⊇ simplexSet (Fin n)` extends uniquely to `unitSumHyperplane (Fin n)` via the basis
vertices `basisVertex n i`. -/
theorem affineMap_unitSumHyperplane_eq {n : ℕ} {S : Set (Fin n → ℝ)} (hS : Convex ℝ S)
    (hsimp : simplexSet (Fin n) ⊆ S) {κ : Type*} (Φ : S → (κ → ℝ))
    (hΦ : ∀ (u v : S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      Φ ⟨a • (u : Fin n → ℝ) + b • (v : Fin n → ℝ), hS u.2 v.2 ha hb hab⟩ =
        a • Φ u + b • Φ v)
    {x : Fin n → ℝ} (hxS : x ∈ S) (hx : x ∈ unitSumHyperplane (Fin n)) :
    Φ ⟨x, hxS⟩ =
      ∑ i : Fin n, x i • Φ ⟨basisVertex n i, hsimp (basisVertex_mem_simplexSet n i)⟩ := by
  rw [mem_unitSumHyperplane_iff] at hx
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set M : ℝ := ∑ i : Fin n, |x i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  set D : ℝ := 1 + (n : ℝ) * M
  have hD_pos : 0 < D := by positivity
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let p : Fin n → ℝ := fun i => (x i + M) / D
  have hp : p ∈ simplexSet (Fin n) := by
    rw [mem_simplexSet_iff]
    refine ⟨fun i => ?_, ?_⟩
    · have hxi : -x i ≤ M :=
        (neg_le_abs (x i)).trans
          (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i))
      exact div_nonneg (by linarith) hD_pos.le
    · simp only [p, ← Finset.sum_div, Finset.sum_add_distrib, hx, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact div_self hD_ne
  let u : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hu : u ∈ simplexSet (Fin n) := by
    rw [mem_simplexSet_iff]
    refine ⟨fun _ => by positivity, ?_⟩
    simp [u, hn_pos.ne']
  set a : ℝ := 1 / D
  set b : ℝ := (n : ℝ) * M / D
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a + b = 1 := by
    simp only [a, b, ← add_div]
    exact div_self hD_ne
  have hp_comb : a • x + b • u = p := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b, u, p]
    field_simp
  have hcomb :
      Φ ⟨p, hsimp hp⟩ = a • Φ ⟨x, hxS⟩ + b • Φ ⟨u, hsimp hu⟩ := by
    have hsub :
        (⟨p, hsimp hp⟩ : S) =
          ⟨a • x + b • u, hS hxS (hsimp hu) ha hb hab⟩ :=
      Subtype.ext hp_comb.symm
    rw [hsub]
    exact hΦ ⟨x, hxS⟩ ⟨u, hsimp hu⟩ ha hb hab
  let v : Fin n → (κ → ℝ) :=
    fun i => Φ ⟨basisVertex n i, hsimp (basisVertex_mem_simplexSet n i)⟩
  have hp_aff : Φ ⟨p, hsimp hp⟩ = a • (∑ i : Fin n, x i • v i) + b • Φ ⟨u, hsimp hu⟩ := by
    rw [affineMap_simplexSet_eq hS hsimp Φ hΦ hp, affineMap_simplexSet_eq hS hsimp Φ hΦ hu]
    have h1 : (∑ i : Fin n, p i • v i) =
        a • (∑ i : Fin n, x i • v i) + b • (∑ i : Fin n, u i • v i) := by
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [p, a, b, u, smul_smul, ← add_smul]
      congr 1
      field_simp
    exact h1
  have hcancel : a • Φ ⟨x, hxS⟩ = a • (∑ i : Fin n, x i • v i) :=
    add_right_cancel (hcomb.symm.trans hp_aff)
  calc
    Φ ⟨x, hxS⟩ = D • (a • Φ ⟨x, hxS⟩) := by
      rw [smul_smul, mul_one_div_cancel hD_ne, one_smul]
    _ = D • (a • (∑ i : Fin n, x i • v i)) := by rw [hcancel]
    _ = ∑ i : Fin n, x i • v i := by
      rw [smul_smul, mul_one_div_cancel hD_ne, one_smul]

/-! ### Non-Distinguishability of Minimally Dependent Collections (Proposition 1) -/

private lemma affine_vertex_eq_ite {n : ℕ} {S : Set (Fin n → ℝ)} (hsimp : simplexSet (Fin n) ⊆ S)
    {H : Finset (Fin n)} (Φ : S → (H → ℝ))
    (hsimpΦ : ∀ x : S, (∀ k : H, 0 ≤ Φ x k) ∧ ∑ k : H, Φ x k = 1)
    (hdiag : ∀ k : H, Φ ⟨basisVertex n k.1, hsimp (basisVertex_mem_simplexSet n k.1)⟩ k = 1)
    {i : Fin n} (hi : i ∈ H) (k : H) :
    Φ ⟨basisVertex n i, hsimp (basisVertex_mem_simplexSet n i)⟩ k = if k.1 = i then 1 else 0 := by
  let si : S := ⟨basisVertex n i, hsimp (basisVertex_mem_simplexSet n i)⟩
  change Φ si k = if k.1 = i then 1 else 0
  have hik : Φ si ⟨i, hi⟩ = 1 := hdiag ⟨i, hi⟩
  split_ifs with hki
  · have hsub : k = ⟨i, hi⟩ := Subtype.ext hki
    rw [hsub, hik]
  · have hne : (⟨i, hi⟩ : H) ≠ k := fun h => hki (congrArg Subtype.val h).symm
    have hle : Φ si ⟨i, hi⟩ + Φ si k ≤ ∑ l : H, Φ si l := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ =>
        (hsimpΦ si).1 l
    have hsum1 : ∑ l : H, Φ si l = 1 := (hsimpΦ si).2
    have hk0 : 0 ≤ Φ si k := (hsimpΦ si).1 k
    linarith

/-- For any independence system `𝒜` on `Fin n` (`1 < n`) and any minimally dependent subset
`H ⊆ Fin n`, the corresponding vertices `(stateSpaceVertex n 𝒜 j)_{j ∈ H}` are not jointly
perfectly distinguishable in `stateSpace n 𝒜`. -/
theorem not_isJPD_of_isMinimallyDependent {n : ℕ} (hn : 1 < n)
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜)
    {H : Finset (Fin n)} (hH : IsMinimallyDependent 𝒜 H) :
    ¬ SetIsJPD (stateSpace n 𝒜) (convex_stateSpace n 𝒜)
      (fun j : H => stateSpaceVertex n 𝒜 j.1) := by
  have hm : 2 ≤ H.card := two_le_card_of_isMinimallyDependent h𝒜 hH
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  have : Nonempty H := hHne.coe_sort
  rw [setIsJPD_iff_exists_affine_fun]
  rintro ⟨Φ, haff, hsimpΦ, hdiag⟩
  have hsimpS : simplexSet (Fin n) ⊆ stateSpace n 𝒜 := simplexSet_subset_stateSpace n 𝒜
  have hdiag' :
      ∀ k : H, Φ ⟨basisVertex n k.1, hsimpS (basisVertex_mem_simplexSet n k.1)⟩ k = 1 :=
    fun k => hdiag k
  have hvert :
      ∀ {i : Fin n}, i ∈ H → ∀ k : H,
        Φ ⟨basisVertex n i, hsimpS (basisVertex_mem_simplexSet n i)⟩ k =
          if k.1 = i then 1 else 0 :=
    fun hi k => affine_vertex_eq_ite hsimpS Φ hsimpΦ hdiag' hi k
  have hle : H.card ≤ n := card_le_nat n H
  have heps_pos : 0 < constructionEps n := constructionEps_pos (by omega)
  by_cases hcard : H.card = n
  · obtain ⟨j0, hj0⟩ := hHne
    let j : H := ⟨j0, hj0⟩
    let q : Fin n → ℝ := perturbPoint n H j.1
    have hqS : q ∈ stateSpace n 𝒜 := perturbPoint_mem_stateSpace hH j.2
    have hqU : q ∈ unitSumHyperplane (Fin n) := perturbPoint_mem_unitSumHyperplane hm j.2
    have haff_q :=
      affineMap_unitSumHyperplane_eq (convex_stateSpace n 𝒜) hsimpS Φ haff hqS hqU
    have huniv : H = Finset.univ := Finset.eq_univ_of_card H (by simpa using hcard)
    have hval : Φ ⟨q, hqS⟩ j = q j.1 := by
      rw [haff_q, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ i : Fin n,
          q i * Φ ⟨basisVertex n i, hsimpS (basisVertex_mem_simplexSet n i)⟩ j =
            if j.1 = i then q i else 0 := by
        intro i
        have hiH : i ∈ H := huniv ▸ Finset.mem_univ i
        rw [hvert hiH j]
        split_ifs <;> ring
      simp [hterm]
    have hneg : q j.1 = -constructionEps n := perturbPoint_apply_self_of_eq hcard
    have hnonneg : 0 ≤ Φ ⟨q, hqS⟩ j := (hsimpΦ ⟨q, hqS⟩).1 j
    linarith
  · have hcard_lt : H.card < n := by omega
    let ξ : H → ℝ :=
      ∑ b ∈ Finset.univ \ H,
        Φ ⟨basisVertex n b, hsimpS (basisVertex_mem_simplexSet n b)⟩
    have hξ_sum : ∑ k : H, ξ k = (n : ℝ) - (H.card : ℝ) := by
      simp only [ξ, Finset.sum_apply]
      rw [Finset.sum_comm]
      have h1 : ∀ b ∈ Finset.univ \ H,
          (∑ k : H, Φ ⟨basisVertex n b, hsimpS (basisVertex_mem_simplexSet n b)⟩ k) = 1 :=
        fun b _ => (hsimpΦ _).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hle]
    have hex_j : ∃ j : H, ξ j ≤ ((n : ℝ) - (H.card : ℝ)) / (H.card : ℝ) := by
      by_contra! hgt
      have hm_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (by omega)
      have hlt : ∑ j : H, ((n : ℝ) - (H.card : ℝ)) / (H.card : ℝ) < ∑ j : H, ξ j :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hgt j
      have hconst :
          (∑ j : H, ((n : ℝ) - (H.card : ℝ)) / (H.card : ℝ)) =
            (n : ℝ) - (H.card : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hm_pos.ne'
      linarith
    obtain ⟨j, hj_le⟩ := hex_j
    let q : Fin n → ℝ := perturbPoint n H j.1
    have hqS : q ∈ stateSpace n 𝒜 := perturbPoint_mem_stateSpace hH j.2
    have hqU : q ∈ unitSumHyperplane (Fin n) := perturbPoint_mem_unitSumHyperplane hm j.2
    have haff_q :=
      affineMap_unitSumHyperplane_eq (convex_stateSpace n 𝒜) hsimpS Φ haff hqS hqU
    have hval : Φ ⟨q, hqS⟩ j =
        -2 * constructionEps n +
          (constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ))) * ξ j := by
      rw [haff_q, Finset.sum_apply, ← Finset.sum_sdiff (Finset.subset_univ H)]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hsumH :
          (∑ i ∈ H, q i * Φ ⟨basisVertex n i, hsimpS (basisVertex_mem_simplexSet n i)⟩ j) =
            -2 * constructionEps n := by
        have hterm : ∀ i ∈ H,
            q i * Φ ⟨basisVertex n i, hsimpS (basisVertex_mem_simplexSet n i)⟩ j =
              if j.1 = i then q i else 0 := by
          intro i hi
          rw [hvert hi j]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq H j.1 q]
        simp only [j.2, ↓reduceIte]
        exact perturbPoint_apply_self_of_lt hcard_lt j.2
      have hsumOut :
          (∑ b ∈ Finset.univ \ H,
            q b * Φ ⟨basisVertex n b, hsimpS (basisVertex_mem_simplexSet n b)⟩ j) =
            (constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ))) * ξ j := by
        have hterm : ∀ b ∈ Finset.univ \ H,
            q b * Φ ⟨basisVertex n b, hsimpS (basisVertex_mem_simplexSet n b)⟩ j =
              (constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ))) *
                Φ ⟨basisVertex n b, hsimpS (basisVertex_mem_simplexSet n b)⟩ j := by
          intro b hb
          have hbH : b ∉ H := (Finset.mem_sdiff.mp hb).2
          have hqb : q b =
              constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ)) :=
            perturbPoint_apply_notMem_of_lt hcard_lt j.2 hbH
          rw [hqb]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        simp [ξ]
      rw [hsumH, hsumOut, add_comm]
    have hm_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (by omega)
    have hnm_pos : (0 : ℝ) < (n : ℝ) - (H.card : ℝ) := by
      have hcard' : (H.card : ℝ) < n := Nat.cast_lt.mpr hcard_lt
      linarith
    have hcoeff_nonneg :
        0 ≤ constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ)) := by
      positivity
    have hprod_le :
        (constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ))) * ξ j ≤
          constructionEps n := by
      calc
        (constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ))) * ξ j
          ≤ (constructionEps n * (H.card : ℝ) / ((n : ℝ) - (H.card : ℝ))) *
              (((n : ℝ) - (H.card : ℝ)) / (H.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hj_le hcoeff_nonneg
        _ = constructionEps n := by
            field_simp [hm_pos.ne', hnm_pos.ne']
    have hnonneg : 0 ≤ Φ ⟨q, hqS⟩ j := (hsimpΦ ⟨q, hqS⟩).1 j
    linarith

end Papers.arxiv_2301_06553
