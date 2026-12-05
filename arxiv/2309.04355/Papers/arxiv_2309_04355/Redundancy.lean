module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Skyler Ruiter, Seth Wolfgang, Marc Tunnell,
   Timothy Triche, Erin Carrier, Zachary DeBruine, "Value-Compressed Sparse Column (VCSC):
   Sparse Matrix Storage for Redundant Data", arXiv:2309.04355,
   https://arxiv.org/abs/2309.04355, DOI: https://doi.org/10.1109/BigData62323.2024.10825091.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2309_04355.IVCSC

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Redundancy Metric (Equation 4), MMR, and Analytical Memory Comparison Bounds

This module formalizes Equation (4) (`eq:redundancy`), Mean Matrix Redundancy (`MMR`), and the
analytical memory-usage comparisons among Dense, CSC, VCSC, and IVCSC from `arXiv:2309.04355`
(Sections 3.1–3.2 and 4.2, `main.tex:204-265, 298-357`):

1. **Column redundancy and MMR** (`columnRedundancy`, `matrixColRedundancy`,
   `meanMatrixRedundancy`): range `[0, 1)`, zero iff `nUniq = nnz`, scale-invariance and strict
   monotonicity in `nnz / nUniq`, strict inequality against naive redundancy `1 - nUniq / nnz`
   (including the `1,000,000` vs `100,000` example from `main.tex:313`), and the row-count upper
   bound `1 - 1 / (log₁₀ m + 1)` strictly increasing to `1` as `m → ∞` (`main.tex:356`).
2. **CSC independence from redundancy and dense ratio** (`main.tex:350`): exact CSC-to-dense ratio
   formula, converging to `20% = 1/5` at 90% sparsity with 4-byte values and 4-byte indices.
3. **VCSC vs CSC crossover and theoretical minimum** (`main.tex:351-352`): exact necessary and
   sufficient inequality, redundancy crossover threshold `vcscCrossoverThreshold` (pinned in
   `(0.23, 0.232)` for 4B/4B), low-redundancy overhead when `MMR = 0`, and exact theoretical
   minimum achieved iff `colNUniq = 1` per nonempty column.
4. **IVCSC width bounds, CSC crossover, and dense-matrix compression** (`main.tex:259-260, 321,
   351-355`): uniform width upper bound, IVCSC crossover threshold `ivcscCrossoverThreshold`
   (pinned in `(0.167, 0.171)` for 4B/4B at width `w = 3`, automatic for `m ≤ 2^24`), and proofs
   that both IVCSC and VCSC compress strictly below dense storage even on fully dense matrices in
   high-redundancy regimes.

All results are proved strictly under standard Lean axioms.

## Main definitions

* `columnRedundancy`, `matrixColRedundancy`, `meanMatrixRedundancy`, `naiveRedundancy`,
  `maxColumnRedundancy`
* `denseByteSize`
* `vcscCrossoverThreshold`, `ivcscCrossoverThreshold`

## Main results

* `columnRedundancy_nonneg`, `columnRedundancy_lt_one`, `columnRedundancy_eq_zero_iff`
* `columnRedundancy_lt_iff_ratio_lt`, `columnRedundancy_lt_naiveRedundancy`
* `tendsto_maxColumnRedundancy`
* `vcsc_le_csc_iff`, `vcsc_lt_csc_of_redundancy_gt_threshold`,
  `vcscCrossoverThreshold_four_four_bounds`
* `vcsc_byteSize_ge_min`, `vcsc_byteSize_eq_min_iff`
* `ivcsc_byteSize_le_of_rows`, `ivcscCrossoverThreshold_four_four_three_bounds`
* `ivcsc_lt_dense_of_fully_dense_constant`, `vcsc_lt_dense_of_fully_dense_constant`
-/

public section

namespace Papers.arxiv_2309_04355

/-! ### Column redundancy (`eq:redundancy`) and Mean Matrix Redundancy (`MMR`) -/

/-- **Equation (4) (`eq:redundancy`, `main.tex:303-306`)**: column redundancy
`r_i = 1 - 1 / (log₁₀(nnz_i) - log₁₀(nUniq_i) + 1)`. -/
public noncomputable def columnRedundancy (nnz nUniq : ℕ) : ℝ :=
  1 - 1 / (Real.logb 10 (nnz : ℝ) - Real.logb 10 (nUniq : ℝ) + 1)

/-- Column redundancy of column `j` of matrix `A`. -/
public noncomputable def matrixColRedundancy {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) (j : Fin n) : ℝ :=
  columnRedundancy (colNnz A j) (colNUniq A j)

/-- Mean Matrix Redundancy (`MMR`, `main.tex:315`): average of `r_i` over all columns containing at
least one nonzero entry. -/
public noncomputable def meanMatrixRedundancy {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) : ℝ :=
  (∑ j ∈ nonemptyCols A, matrixColRedundancy A j) / ((nonemptyCols A).card : ℝ)

/-- Naive linear redundancy `1 - nUniq_i / nnz_i` discussed in `main.tex:312-314`. -/
public noncomputable def naiveRedundancy (nnz nUniq : ℕ) : ℝ :=
  1 - (nUniq : ℝ) / (nnz : ℝ)

/-- Maximum possible column redundancy for a matrix with `m` rows (`main.tex:356`):
`1 - 1 / (log₁₀(m) + 1)`. -/
public noncomputable def maxColumnRedundancy (m : ℕ) : ℝ :=
  1 - 1 / (Real.logb 10 (m : ℝ) + 1)

private theorem ten_gt_one : (1 : ℝ) < 10 := by norm_num

private theorem log_ten_pos : 0 < Real.log 10 := Real.log_pos ten_gt_one

/-- Ratio form of Equation (4): `r_i = 1 - 1 / (log₁₀(nnz / nUniq) + 1)`. -/
public theorem columnRedundancy_eq_ratio {nnz nUniq : ℕ} (hnnz : 0 < nnz) (huniq : 0 < nUniq) :
    columnRedundancy nnz nUniq =
      1 - 1 / (Real.logb 10 ((nnz : ℝ) / (nUniq : ℝ)) + 1) := by
  unfold columnRedundancy
  have hz : (nnz : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnnz)
  have hu : (nUniq : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt huniq)
  rw [Real.logb_div hz hu]

private theorem logb_ten_ratio_nonneg {nnz nUniq : ℕ} (huniq : 0 < nUniq) (hle : nUniq ≤ nnz) :
    0 ≤ Real.logb 10 ((nnz : ℝ) / (nUniq : ℝ)) := by
  have hu : (0 : ℝ) < nUniq := Nat.cast_pos.mpr huniq
  have h1 : (1 : ℝ) ≤ (nnz : ℝ) / (nUniq : ℝ) := by
    rw [one_le_div hu]
    exact_mod_cast hle
  exact Real.logb_nonneg ten_gt_one h1

/-- Column redundancy is nonnegative whenever `1 ≤ nUniq ≤ nnz`. -/
public theorem columnRedundancy_nonneg {nnz nUniq : ℕ} (huniq : 0 < nUniq) (hle : nUniq ≤ nnz) :
    0 ≤ columnRedundancy nnz nUniq := by
  have hnnz : 0 < nnz := lt_of_lt_of_le huniq hle
  rw [columnRedundancy_eq_ratio hnnz huniq]
  have hlog : 0 ≤ Real.logb 10 ((nnz : ℝ) / (nUniq : ℝ)) := logb_ten_ratio_nonneg huniq hle
  have hden : 1 ≤ Real.logb 10 ((nnz : ℝ) / (nUniq : ℝ)) + 1 := by linarith
  have hdiv : 1 / (Real.logb 10 ((nnz : ℝ) / (nUniq : ℝ)) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hden
  linarith

/-- Column redundancy is strictly less than `1` whenever `1 ≤ nUniq ≤ nnz`. -/
public theorem columnRedundancy_lt_one {nnz nUniq : ℕ} (huniq : 0 < nUniq) (hle : nUniq ≤ nnz) :
    columnRedundancy nnz nUniq < 1 := by
  have hnnz : 0 < nnz := lt_of_lt_of_le huniq hle
  rw [columnRedundancy_eq_ratio hnnz huniq]
  have hlog : 0 ≤ Real.logb 10 ((nnz : ℝ) / (nUniq : ℝ)) := logb_ten_ratio_nonneg huniq hle
  have hpos : 0 < 1 / (Real.logb 10 ((nnz : ℝ) / (nUniq : ℝ)) + 1) := by positivity
  linarith

/-- Column redundancy vanishes iff every nonzero value in the column is distinct (`nUniq = nnz`).
-/
public theorem columnRedundancy_eq_zero_iff {nnz nUniq : ℕ} (huniq : 0 < nUniq)
    (hle : nUniq ≤ nnz) :
    columnRedundancy nnz nUniq = 0 ↔ nUniq = nnz := by
  have hnnz : 0 < nnz := lt_of_lt_of_le huniq hle
  rw [columnRedundancy_eq_ratio hnnz huniq]
  have hlog : 0 ≤ Real.logb 10 ((nnz : ℝ) / (nUniq : ℝ)) := logb_ten_ratio_nonneg huniq hle
  have hden_pos : 0 < Real.logb 10 ((nnz : ℝ) / (nUniq : ℝ)) + 1 := by linarith
  have hu : (0 : ℝ) < nUniq := Nat.cast_pos.mpr huniq
  constructor
  · intro h
    have hinv : 1 / (Real.logb 10 ((nnz : ℝ) / (nUniq : ℝ)) + 1) = 1 := by linarith
    have hden1 : Real.logb 10 ((nnz : ℝ) / (nUniq : ℝ)) + 1 = 1 := by
      have := (div_eq_one_iff_eq (ne_of_gt hden_pos)).mp hinv
      exact this.symm
    have hlog0 : Real.logb 10 ((nnz : ℝ) / (nUniq : ℝ)) = 0 := by linarith
    have hratio_pos : 0 < (nnz : ℝ) / (nUniq : ℝ) := by positivity
    have hrpow := (Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) hratio_pos).mp hlog0
    simp only [Real.rpow_zero] at hrpow
    have hcast : (nnz : ℝ) = (nUniq : ℝ) := (div_eq_one_iff_eq (ne_of_gt hu)).mp hrpow.symm
    exact (Nat.cast_injective (R := ℝ) hcast).symm
  · intro heq
    subst heq
    have hdiv : (nUniq : ℝ) / (nUniq : ℝ) = 1 := div_self (ne_of_gt hu)
    rw [hdiv, Real.logb_one]
    norm_num

/-- Scale invariance of Equation (4) (`main.tex:314`): scaling both `nnz` and `nUniq` by the same
positive factor leaves column redundancy unchanged. -/
public theorem columnRedundancy_scale_invariant {k nnz nUniq : ℕ} (hk : 0 < k) (hnnz : 0 < nnz)
    (huniq : 0 < nUniq) :
    columnRedundancy (k * nnz) (k * nUniq) = columnRedundancy nnz nUniq := by
  rw [columnRedundancy_eq_ratio (Nat.mul_pos hk hnnz) (Nat.mul_pos hk huniq),
    columnRedundancy_eq_ratio hnnz huniq]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  push_cast
  rw [mul_div_mul_left _ _ hk']

/-- Strict monotonicity of `columnRedundancy` in the redundancy ratio `nnz / nUniq`
(`main.tex:311-314`). -/
public theorem columnRedundancy_lt_iff_ratio_lt {z₁ u₁ z₂ u₂ : ℕ}
    (hu₁ : 0 < u₁) (h₁ : u₁ ≤ z₁) (hu₂ : 0 < u₂) (h₂ : u₂ ≤ z₂) :
    columnRedundancy z₁ u₁ < columnRedundancy z₂ u₂ ↔
      (z₁ : ℝ) / (u₁ : ℝ) < (z₂ : ℝ) / (u₂ : ℝ) := by
  have hz₁ : 0 < z₁ := lt_of_lt_of_le hu₁ h₁
  have hz₂ : 0 < z₂ := lt_of_lt_of_le hu₂ h₂
  rw [columnRedundancy_eq_ratio hz₁ hu₁, columnRedundancy_eq_ratio hz₂ hu₂]
  have hlog₁ := logb_ten_ratio_nonneg hu₁ h₁
  have hlog₂ := logb_ten_ratio_nonneg hu₂ h₂
  have hd₁ : 0 < Real.logb 10 ((z₁ : ℝ) / (u₁ : ℝ)) + 1 := by linarith
  have hd₂ : 0 < Real.logb 10 ((z₂ : ℝ) / (u₂ : ℝ)) + 1 := by linarith
  have hr₁ : 0 < (z₁ : ℝ) / (u₁ : ℝ) := by positivity
  have hr₂ : 0 < (z₂ : ℝ) / (u₂ : ℝ) := by positivity
  constructor
  · intro hlt
    have hinv : 1 / (Real.logb 10 ((z₂ : ℝ) / (u₂ : ℝ)) + 1) <
        1 / (Real.logb 10 ((z₁ : ℝ) / (u₁ : ℝ)) + 1) := by linarith
    have hden : Real.logb 10 ((z₁ : ℝ) / (u₁ : ℝ)) + 1 <
        Real.logb 10 ((z₂ : ℝ) / (u₂ : ℝ)) + 1 := by
      rwa [one_div_lt_one_div hd₂ hd₁] at hinv
    have hlog : Real.logb 10 ((z₁ : ℝ) / (u₁ : ℝ)) < Real.logb 10 ((z₂ : ℝ) / (u₂ : ℝ)) := by
      linarith
    exact (Real.logb_lt_logb_iff ten_gt_one hr₁ hr₂).mp hlog
  · intro hlt
    have hlog : Real.logb 10 ((z₁ : ℝ) / (u₁ : ℝ)) < Real.logb 10 ((z₂ : ℝ) / (u₂ : ℝ)) :=
      (Real.logb_lt_logb_iff ten_gt_one hr₁ hr₂).mpr hlt
    have hden : Real.logb 10 ((z₁ : ℝ) / (u₁ : ℝ)) + 1 <
        Real.logb 10 ((z₂ : ℝ) / (u₂ : ℝ)) + 1 := by linarith
    have hinv : 1 / (Real.logb 10 ((z₂ : ℝ) / (u₂ : ℝ)) + 1) <
        1 / (Real.logb 10 ((z₁ : ℝ) / (u₁ : ℝ)) + 1) :=
      (one_div_lt_one_div hd₂ hd₁).mpr hden
    linarith

/-- Comparison with naive redundancy (`main.tex:312-314`): whenever `1 ≤ nUniq < nnz`, the
logarithmic redundancy `r_i` is strictly smaller than `1 - nUniq / nnz`, providing greater
resolution in the high-redundancy regime. -/
public theorem columnRedundancy_lt_naiveRedundancy {nnz nUniq : ℕ} (huniq : 0 < nUniq)
    (hlt : nUniq < nnz) :
    columnRedundancy nnz nUniq < naiveRedundancy nnz nUniq := by
  have hnnz : 0 < nnz := lt_trans huniq hlt
  rw [columnRedundancy_eq_ratio hnnz huniq, naiveRedundancy]
  set x : ℝ := (nnz : ℝ) / (nUniq : ℝ)
  have hu : (0 : ℝ) < nUniq := Nat.cast_pos.mpr huniq
  have hx_gt : 1 < x := by
    rw [one_lt_div hu]
    exact_mod_cast hlt
  have hx_pos : 0 < x := by linarith
  have hlog_le : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
  have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt
  have hlog10_gt_one : 1 < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10)]
    linarith [Real.exp_one_lt_d9]
  have hlogb_lt : Real.logb 10 x < Real.log x := by
    rw [Real.logb]
    exact (div_lt_iff₀ log_ten_pos).mpr (by nlinarith)
  have hden_lt : Real.logb 10 x + 1 < x := by linarith
  have hden_pos : 0 < Real.logb 10 x + 1 := by
    have := Real.logb_nonneg ten_gt_one (le_of_lt hx_gt)
    linarith
  have hinv : 1 / x < 1 / (Real.logb 10 x + 1) := (one_div_lt_one_div hx_pos hden_pos).mpr hden_lt
  have hxeq : 1 / x = (nUniq : ℝ) / (nnz : ℝ) := by
    simp [x]
  linarith

/-- Concrete illustration from `main.tex:313`: with `1,000,000` nonzeros and `100,000` unique
values, naive redundancy is `0.9` whereas Equation (4) yields `0.5`. -/
public theorem columnRedundancy_example_million :
    columnRedundancy 1000000 100000 = 1 / 2 ∧ naiveRedundancy 1000000 100000 = 9 / 10 := by
  constructor
  · rw [columnRedundancy_eq_ratio (by norm_num) (by norm_num)]
    have hratio : ((1000000 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ) = 10 := by norm_num
    rw [hratio, Real.logb_self_eq_one ten_gt_one]
    norm_num
  · unfold naiveRedundancy
    norm_num

/-- Every nonempty column of an `m × n` matrix has redundancy at most `maxColumnRedundancy m`. -/
public theorem matrixColRedundancy_le_max {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) (j : Fin n) (hj : 0 < colNnz A j) :
    matrixColRedundancy A j ≤ maxColumnRedundancy m := by
  unfold matrixColRedundancy maxColumnRedundancy
  have huniq_pos : 0 < colNUniq A j := (colNUniq_pos_iff A j).mpr hj
  have hle_nnz : colNUniq A j ≤ colNnz A j := colNUniq_le_colNnz A j
  have hnnz_le_m : colNnz A j ≤ m := colNnz_le_rows A j
  have : 0 < m := lt_of_lt_of_le hj hnnz_le_m
  rw [columnRedundancy_eq_ratio hj huniq_pos]
  have hratio_le : (colNnz A j : ℝ) / (colNUniq A j : ℝ) ≤ (m : ℝ) := by
    have hu : (1 : ℝ) ≤ colNUniq A j := by exact_mod_cast huniq_pos
    have h1 : (colNnz A j : ℝ) / (colNUniq A j : ℝ) ≤ (colNnz A j : ℝ) :=
      div_le_self (Nat.cast_nonneg _) hu
    exact le_trans h1 (by exact_mod_cast hnnz_le_m)
  have hlog_le : Real.logb 10 ((colNnz A j : ℝ) / (colNUniq A j : ℝ)) ≤ Real.logb 10 (m : ℝ) :=
    Real.logb_le_logb_of_le ten_gt_one (by positivity) hratio_le
  have hden₁ : 0 < Real.logb 10 ((colNnz A j : ℝ) / (colNUniq A j : ℝ)) + 1 := by
    have := logb_ten_ratio_nonneg huniq_pos hle_nnz
    linarith
  have hden₂ : 0 < Real.logb 10 (m : ℝ) + 1 := by linarith
  have hinv : 1 / (Real.logb 10 (m : ℝ) + 1) ≤
      1 / (Real.logb 10 ((colNnz A j : ℝ) / (colNUniq A j : ℝ)) + 1) :=
    (one_div_le_one_div hden₂ hden₁).mpr (by linarith)
  linarith

/-- Maximum possible column redundancy is strictly increasing in the number of rows `m ≥ 1`
(`main.tex:356`). -/
public theorem maxColumnRedundancy_strictMono {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂) :
    maxColumnRedundancy m₁ < maxColumnRedundancy m₂ := by
  unfold maxColumnRedundancy
  have hm₁_pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁
  have hm₂_pos : (0 : ℝ) < m₂ := Nat.cast_pos.mpr (lt_trans hm₁ hlt)
  have hlog₁ : 0 ≤ Real.logb 10 (m₁ : ℝ) := Real.logb_nonneg ten_gt_one (by exact_mod_cast hm₁)
  have hlog_lt : Real.logb 10 (m₁ : ℝ) < Real.logb 10 (m₂ : ℝ) :=
    (Real.logb_lt_logb_iff ten_gt_one hm₁_pos hm₂_pos).mpr (by exact_mod_cast hlt)
  have hden₁ : 0 < Real.logb 10 (m₁ : ℝ) + 1 := by linarith
  have hden₂ : 0 < Real.logb 10 (m₂ : ℝ) + 1 := by linarith
  have hinv : 1 / (Real.logb 10 (m₂ : ℝ) + 1) < 1 / (Real.logb 10 (m₁ : ℝ) + 1) :=
    (one_div_lt_one_div hden₂ hden₁).mpr (by linarith)
  linarith

/-- Maximum possible column redundancy is strictly below `1` for every `m ≥ 1`. -/
public theorem maxColumnRedundancy_lt_one {m : ℕ} (hm : 1 ≤ m) :
    maxColumnRedundancy m < 1 := by
  unfold maxColumnRedundancy
  have hlog : 0 ≤ Real.logb 10 (m : ℝ) := Real.logb_nonneg ten_gt_one (by exact_mod_cast hm)
  have hpos : 0 < 1 / (Real.logb 10 (m : ℝ) + 1) := by positivity
  linarith

/-- **Asymptotic limit of maximum redundancy (`main.tex:356`)**: as the number of rows `m → ∞`,
`maxColumnRedundancy m → 1`. -/
public theorem tendsto_maxColumnRedundancy :
    Filter.Tendsto maxColumnRedundancy Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogb : Filter.Tendsto (fun m : ℕ ↦ Real.logb 10 (m : ℝ)) Filter.atTop Filter.atTop := by
    have hmul : Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) * (Real.log 10)⁻¹)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const (inv_pos.mpr log_ten_pos) hlog
    simpa [Real.logb, div_eq_mul_inv] using hmul
  have hadd : Filter.Tendsto (fun m : ℕ ↦ Real.logb 10 (m : ℝ) + 1) Filter.atTop Filter.atTop :=
    hlogb.atTop_add tendsto_const_nhds
  have hinv : Filter.Tendsto (fun m : ℕ ↦ (Real.logb 10 (m : ℝ) + 1)⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hadd
  have hsub : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) - (Real.logb 10 (m : ℝ) + 1)⁻¹)
      Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  have hfun : maxColumnRedundancy = fun m : ℕ ↦ (1 : ℝ) - (Real.logb 10 (m : ℝ) + 1)⁻¹ := by
    funext m
    simp [maxColumnRedundancy, one_div]
  rw [hfun]
  simpa using hsub

/-- Mean Matrix Redundancy is nonnegative for every matrix. -/
public theorem meanMatrixRedundancy_nonneg {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) :
    0 ≤ meanMatrixRedundancy A := by
  unfold meanMatrixRedundancy
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro j hj
  have hj_pos : 0 < colNnz A j := mem_nonemptyCols.mp hj
  exact columnRedundancy_nonneg ((colNUniq_pos_iff A j).mpr hj_pos) (colNUniq_le_colNnz A j)

/-- For any nonzero matrix `A`, `meanMatrixRedundancy A ≤ maxColumnRedundancy m`. -/
public theorem meanMatrixRedundancy_le_max {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) (hA : A ≠ 0) :
    meanMatrixRedundancy A ≤ maxColumnRedundancy m := by
  unfold meanMatrixRedundancy
  have hne : (nonemptyCols A).Nonempty := (nonemptyCols_nonempty_iff A).mpr hA
  have hcard : (0 : ℝ) < (nonemptyCols A).card := Nat.cast_pos.mpr hne.card_pos
  rw [div_le_iff₀ hcard]
  calc
    ∑ j ∈ nonemptyCols A, matrixColRedundancy A j
        ≤ ∑ _j ∈ nonemptyCols A, maxColumnRedundancy m :=
      Finset.sum_le_sum (fun j hj ↦ matrixColRedundancy_le_max A j (mem_nonemptyCols.mp hj))
    _ = ((nonemptyCols A).card : ℝ) * maxColumnRedundancy m := by simp
    _ = maxColumnRedundancy m * ((nonemptyCols A).card : ℝ) := mul_comm _ _

/-- For any nonzero matrix `A`, `meanMatrixRedundancy A < 1`. -/
public theorem meanMatrixRedundancy_lt_one {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) (hA : A ≠ 0) :
    meanMatrixRedundancy A < 1 := by
  have hne : (nonemptyCols A).Nonempty := (nonemptyCols_nonempty_iff A).mpr hA
  rcases hne with ⟨j, hj⟩
  have hm_pos : 1 ≤ m := lt_of_lt_of_le (mem_nonemptyCols.mp hj) (colNnz_le_rows A j)
  exact lt_of_le_of_lt (meanMatrixRedundancy_le_max A hA) (maxColumnRedundancy_lt_one hm_pos)

/-- Mean Matrix Redundancy is `0` whenever every column has zero redundancy (`colNUniq = colNnz`).
-/
public theorem meanMatrixRedundancy_eq_zero_of_all_distinct {m n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] {A : Matrix (Fin m) (Fin n) α}
    (hzero : ∀ j : Fin n, colNUniq A j = colNnz A j) :
    meanMatrixRedundancy A = 0 := by
  unfold meanMatrixRedundancy
  have hsum : ∑ j ∈ nonemptyCols A, matrixColRedundancy A j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    unfold matrixColRedundancy
    exact (columnRedundancy_eq_zero_iff ((colNUniq_pos_iff A j).mpr (mem_nonemptyCols.mp hj))
      (colNUniq_le_colNnz A j)).mpr (hzero j)
  rw [hsum, zero_div]

/-! ### Dense storage, CSC redundancy-independence, and VCSC vs CSC crossover -/

/-- Byte size of a dense `m × n` matrix with `valSize`-byte entries. -/
public def denseByteSize (m n valSize : ℕ) : ℕ := m * n * valSize

/-- Formula for `denseByteSize`. -/
public theorem denseByteSize_eq (m n valSize : ℕ) :
    denseByteSize m n valSize = m * n * valSize := by rfl

/-- **CSC redundancy independence (`main.tex:350`)**: CSC byte size depends only on `matrixNnz` and
dimensions, not on value redundancy or `colNUniq`. -/
public theorem csc_byteSize_indep_of_redundancy {m n : ℕ} {α β : Type*} [Zero α] [DecidableEq α]
    [Zero β] [DecidableEq β] (valSize idxSize : ℕ) (C₁ : CSCMatrix m n α) (C₂ : CSCMatrix m n β)
    (hnnz : matrixNnz C₁.toMatrix = matrixNnz C₂.toMatrix) :
    C₁.byteSize valSize idxSize = C₂.byteSize valSize idxSize := by
  rw [C₁.byteSize_eq_formula, C₂.byteSize_eq_formula, hnnz]

/-- Exact CSC-to-dense memory ratio formula (`main.tex:350`). -/
public theorem csc_dense_ratio_eq {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (valSize idxSize : ℕ) (hm : 0 < m) (hn : 0 < n) (hv : 0 < valSize)
    (C : CSCMatrix m n α) :
    (C.byteSize valSize idxSize : ℝ) / (denseByteSize m n valSize : ℝ) =
      ((matrixNnz C.toMatrix : ℝ) / ((m : ℝ) * (n : ℝ))) *
          (((valSize : ℝ) + (idxSize : ℝ)) / (valSize : ℝ)) +
        ((idxSize : ℝ) * ((n : ℝ) + 1)) / ((valSize : ℝ) * (m : ℝ) * (n : ℝ)) := by
  rw [C.byteSize_eq_formula, denseByteSize]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hv' : (valSize : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
  push_cast
  field_simp

/-- **90% sparsity CSC ratio (`main.tex:348, 350`)**: for 4-byte values and 4-byte indices at 90%
sparsity (10% density), the CSC-to-dense ratio converges to `1 / 5` (`20%`) as `m → ∞`. -/
public theorem csc_dense_ratio_ninety_percent_tendsto {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto
      (fun m : ℕ ↦ (8 * (((m : ℝ) * n) / 10) + 4 * ((n : ℝ) + 1)) / (4 * (m : ℝ) * n))
      Filter.atTop (nhds (1 / 5 : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hconst : Filter.Tendsto (fun m : ℕ ↦ ((n : ℝ) + 1) / ((m : ℝ) * n))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const (Nat.cast_pos.mpr hn) tendsto_natCast_atTop_atTop
    have hinv := tendsto_inv_atTop_zero.comp hmul
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have htarget : Filter.Tendsto (fun m : ℕ ↦ (1 / 5 : ℝ) + ((n : ℝ) + 1) / ((m : ℝ) * n))
      Filter.atTop (nhds (1 / 5 + 0)) :=
    tendsto_const_nhds.add hconst
  rw [add_zero] at htarget
  refine htarget.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private theorem vcsc_byteSize_expanded {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (valSize idxSize : ℕ) (V : VCSCMatrix m n α) :
    V.byteSize valSize idxSize =
      (valSize + idxSize) * (∑ j : Fin n, colNUniq V.toMatrix j) +
        idxSize * matrixNnz V.toMatrix + idxSize * n := by
  rw [V.byteSize_eq_formula, matrixNnz_eq_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- **Exact VCSC vs CSC byte-size characterization (`eq:cscmem`, `eq:vcscmem`, `main.tex:351`)**:
`VCSC_size ≤ CSC_size` iff `(valSize + idxSize) * ∑_i nUniq_i ≤ valSize * nnz + idxSize`. -/
public theorem vcsc_le_csc_iff {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (valSize idxSize : ℕ) (V : VCSCMatrix m n α) (C : CSCMatrix m n α)
    (heq : V.toMatrix = C.toMatrix) :
    V.byteSize valSize idxSize ≤ C.byteSize valSize idxSize ↔
      (valSize + idxSize) * (∑ j : Fin n, colNUniq V.toMatrix j) ≤
        valSize * matrixNnz V.toMatrix + idxSize := by
  rw [vcsc_byteSize_expanded, C.byteSize_eq_formula, ← heq]
  have h1 : idxSize * (n + 1) = idxSize * n + idxSize := by ring
  rw [h1]
  omega

/-- Strict VCSC vs CSC byte-size characterization. -/
public theorem vcsc_lt_csc_iff {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (valSize idxSize : ℕ) (V : VCSCMatrix m n α) (C : CSCMatrix m n α)
    (heq : V.toMatrix = C.toMatrix) :
    V.byteSize valSize idxSize < C.byteSize valSize idxSize ↔
      (valSize + idxSize) * (∑ j : Fin n, colNUniq V.toMatrix j) <
        valSize * matrixNnz V.toMatrix + idxSize := by
  rw [vcsc_byteSize_expanded, C.byteSize_eq_formula, ← heq]
  have h1 : idxSize * (n + 1) = idxSize * n + idxSize := by ring
  rw [h1]
  omega

/-- **Low-redundancy overhead (`main.tex:351`)**: when a matrix has zero redundancy
(`colNUniq = colNnz` in every column), VCSC requires strictly more memory than CSC whenever
`1 < matrixNnz` and `0 < idxSize`. -/
public theorem vcsc_gt_csc_of_zero_redundancy {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (valSize idxSize : ℕ) (hidx : 0 < idxSize) (V : VCSCMatrix m n α) (C : CSCMatrix m n α)
    (heq : V.toMatrix = C.toMatrix)
    (hzero : ∀ j : Fin n, colNUniq V.toMatrix j = colNnz V.toMatrix j)
    (hnnz : 1 < matrixNnz V.toMatrix) :
    C.byteSize valSize idxSize < V.byteSize valSize idxSize := by
  rw [vcsc_byteSize_expanded, C.byteSize_eq_formula, ← heq]
  have hsum : ∑ j : Fin n, colNUniq V.toMatrix j = matrixNnz V.toMatrix := by
    rw [matrixNnz_eq_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ hzero j)
  rw [hsum]
  nlinarith

/-- Theoretical column-redundancy crossover threshold above which VCSC strictly compresses beyond
CSC (`main.tex:351`): `1 - 1 / (log₁₀(1 + idxSize / valSize) + 1)`. -/
public noncomputable def vcscCrossoverThreshold (valSize idxSize : ℕ) : ℝ :=
  1 - 1 / (Real.logb 10 (1 + (idxSize : ℝ) / (valSize : ℝ)) + 1)

/-- **VCSC compression crossover theorem (`main.tex:351`)**: if every nonempty column of a nonzero
matrix has redundancy strictly greater than `vcscCrossoverThreshold valSize idxSize`, then VCSC
uses strictly less memory than CSC. -/
public theorem vcsc_lt_csc_of_redundancy_gt_threshold {m n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] {valSize idxSize : ℕ} (hv : 0 < valSize) (hi : 0 < idxSize)
    (V : VCSCMatrix m n α) (C : CSCMatrix m n α) (heq : V.toMatrix = C.toMatrix)
    (hA : V.toMatrix ≠ 0)
    (hred : ∀ j ∈ nonemptyCols V.toMatrix,
      vcscCrossoverThreshold valSize idxSize < matrixColRedundancy V.toMatrix j) :
    V.byteSize valSize idxSize < C.byteSize valSize idxSize := by
  rw [vcsc_lt_csc_iff valSize idxSize V C heq, sum_colNUniq_eq_sum_nonemptyCols,
    matrixNnz_eq_sum_nonemptyCols]
  have hv' : (0 : ℝ) < valSize := Nat.cast_pos.mpr hv
  have : (0 : ℝ) < idxSize := Nat.cast_pos.mpr hi
  have hcol : ∀ j ∈ nonemptyCols V.toMatrix,
      (valSize + idxSize) * colNUniq V.toMatrix j < valSize * colNnz V.toMatrix j := by
    intro j hj
    have hj_pos : 0 < colNnz V.toMatrix j := mem_nonemptyCols.mp hj
    have hu_pos : 0 < colNUniq V.toMatrix j := (colNUniq_pos_iff V.toMatrix j).mpr hj_pos
    have hlt := hred j hj
    unfold vcscCrossoverThreshold matrixColRedundancy at hlt
    rw [columnRedundancy_eq_ratio hj_pos hu_pos] at hlt
    have hratio_gt1 : (1 : ℝ) < 1 + (idxSize : ℝ) / (valSize : ℝ) := by
      have : (0 : ℝ) < (idxSize : ℝ) / (valSize : ℝ) := by positivity
      linarith
    have hlog₁ : 0 ≤ Real.logb 10 (1 + (idxSize : ℝ) / (valSize : ℝ)) :=
      Real.logb_nonneg ten_gt_one (le_of_lt hratio_gt1)
    have hlog₂ : 0 ≤ Real.logb 10 ((colNnz V.toMatrix j : ℝ) / (colNUniq V.toMatrix j : ℝ)) :=
      logb_ten_ratio_nonneg hu_pos (colNUniq_le_colNnz V.toMatrix j)
    have hd₁ : 0 < Real.logb 10 (1 + (idxSize : ℝ) / (valSize : ℝ)) + 1 := by linarith
    have hd₂ : 0 < Real.logb 10 ((colNnz V.toMatrix j : ℝ) / (colNUniq V.toMatrix j : ℝ)) + 1 := by
      linarith
    have hinv : 1 / (Real.logb 10 ((colNnz V.toMatrix j : ℝ) / (colNUniq V.toMatrix j : ℝ)) + 1) <
        1 / (Real.logb 10 (1 + (idxSize : ℝ) / (valSize : ℝ)) + 1) := by linarith
    have hden : Real.logb 10 (1 + (idxSize : ℝ) / (valSize : ℝ)) + 1 <
        Real.logb 10 ((colNnz V.toMatrix j : ℝ) / (colNUniq V.toMatrix j : ℝ)) + 1 := by
      rwa [one_div_lt_one_div hd₂ hd₁] at hinv
    have hlog_lt : Real.logb 10 (1 + (idxSize : ℝ) / (valSize : ℝ)) <
        Real.logb 10 ((colNnz V.toMatrix j : ℝ) / (colNUniq V.toMatrix j : ℝ)) := by linarith
    have hratio_lt : 1 + (idxSize : ℝ) / (valSize : ℝ) <
        (colNnz V.toMatrix j : ℝ) / (colNUniq V.toMatrix j : ℝ) :=
      (Real.logb_lt_logb_iff ten_gt_one (by positivity) (by positivity)).mp hlog_lt
    have hreal : ((valSize : ℝ) + (idxSize : ℝ)) * (colNUniq V.toMatrix j : ℝ) <
        (valSize : ℝ) * (colNnz V.toMatrix j : ℝ) := by
      have hu' : (0 : ℝ) < colNUniq V.toMatrix j := Nat.cast_pos.mpr hu_pos
      have hmul := (lt_div_iff₀ hu').mp hratio_lt
      have hmul2 := mul_lt_mul_of_pos_left hmul hv'
      have hleft : (valSize : ℝ) * ((1 + (idxSize : ℝ) / (valSize : ℝ)) *
          (colNUniq V.toMatrix j : ℝ)) =
          ((valSize : ℝ) + (idxSize : ℝ)) * (colNUniq V.toMatrix j : ℝ) := by
        field_simp
      linarith
    exact_mod_cast hreal
  have hne : (nonemptyCols V.toMatrix).Nonempty := (nonemptyCols_nonempty_iff V.toMatrix).mpr hA
  have hsum : ∑ j ∈ nonemptyCols V.toMatrix, (valSize + idxSize) * colNUniq V.toMatrix j <
      ∑ j ∈ nonemptyCols V.toMatrix, valSize * colNnz V.toMatrix j :=
    Finset.sum_lt_sum_of_nonempty hne hcol
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  omega

private theorem logb_ten_gt_of_pow_lt {x : ℝ} {a b : ℕ} (hb : 0 < b)
    (hpow : (10 : ℝ) ^ a < x ^ b) :
    (a : ℝ) / (b : ℝ) < Real.logb 10 x := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [div_lt_iff₀ hb', Real.logb, div_mul_eq_mul_div, lt_div_iff₀ log_ten_pos]
  have hlog : Real.log ((10 : ℝ) ^ a) < Real.log (x ^ b) :=
    Real.log_lt_log (by positivity) hpow
  simp only [Real.log_pow] at hlog
  linarith

private theorem logb_ten_lt_of_pow_lt {x : ℝ} {a b : ℕ} (hx : 0 < x) (hb : 0 < b)
    (hpow : x ^ b < (10 : ℝ) ^ a) :
    Real.logb 10 x < (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [lt_div_iff₀ hb', Real.logb, div_mul_eq_mul_div, div_lt_iff₀ log_ten_pos]
  have hlog : Real.log (x ^ b) < Real.log ((10 : ℝ) ^ a) :=
    Real.log_lt_log (by positivity) hpow
  simp only [Real.log_pow] at hlog
  linarith

/-- **Numerical pin for 4-byte floats and 4-byte indices (`main.tex:344, 351`)**: the exact VCSC
crossover threshold satisfies `0.23 < vcscCrossoverThreshold 4 4 < 0.232`. -/
public theorem vcscCrossoverThreshold_four_four_bounds :
    (23 / 100 : ℝ) < vcscCrossoverThreshold 4 4 ∧
      vcscCrossoverThreshold 4 4 < (232 / 1000 : ℝ) := by
  unfold vcscCrossoverThreshold
  have hval : (1 : ℝ) + ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 2 := by norm_num
  rw [hval]
  have hlo : (3 / 10 : ℝ) < Real.logb 10 2 := by
    have h := logb_ten_gt_of_pow_lt (x := 2) (a := 3) (b := 10) (by norm_num) (by norm_num)
    simpa using h
  have hhi : Real.logb 10 2 < (16 / 53 : ℝ) := by
    have h := logb_ten_lt_of_pow_lt (x := 2) (a := 16) (b := 53) (by norm_num) (by norm_num)
      (by norm_num)
    simpa using h
  have hd : 0 < Real.logb 10 2 + 1 := by linarith
  constructor
  · have hinv : 1 / (Real.logb 10 2 + 1) < 1 / (3 / 10 + 1 : ℝ) :=
      (one_div_lt_one_div hd (by norm_num)).mpr (by linarith)
    linarith
  · have hinv : 1 / (16 / 53 + 1 : ℝ) < 1 / (Real.logb 10 2 + 1) :=
      (one_div_lt_one_div (by norm_num) hd).mpr (by linarith)
    linarith

/-- **VCSC theoretical lower bound (`main.tex:352`)**: every nonempty column must store at least
one unique value, giving a sharp lower bound on `VCSCMatrix.byteSize`. -/
public theorem vcsc_byteSize_ge_min {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (valSize idxSize : ℕ) (V : VCSCMatrix m n α) :
    (nonemptyCols V.toMatrix).card * (valSize + idxSize) +
      idxSize * (matrixNnz V.toMatrix + n) ≤ V.byteSize valSize idxSize := by
  rw [vcsc_byteSize_expanded, sum_colNUniq_eq_sum_nonemptyCols]
  have hcard : (nonemptyCols V.toMatrix).card ≤
      ∑ j ∈ nonemptyCols V.toMatrix, colNUniq V.toMatrix j := by
    calc
      (nonemptyCols V.toMatrix).card = ∑ _j ∈ nonemptyCols V.toMatrix, 1 := by simp
      _ ≤ ∑ j ∈ nonemptyCols V.toMatrix, colNUniq V.toMatrix j :=
        Finset.sum_le_sum (fun j hj ↦ (colNUniq_pos_iff V.toMatrix j).mpr (mem_nonemptyCols.mp hj))
  have hmul : (valSize + idxSize) * (nonemptyCols V.toMatrix).card ≤
      (valSize + idxSize) * ∑ j ∈ nonemptyCols V.toMatrix, colNUniq V.toMatrix j :=
    Nat.mul_le_mul_left _ hcard
  nlinarith

/-- **Exact characterization of the VCSC theoretical minimum (`main.tex:352`)**: for
`0 < valSize + idxSize`, VCSC achieves its minimum byte size iff every nonempty column contains a
single unique value (`colNUniq = 1`). -/
public theorem vcsc_byteSize_eq_min_iff {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {valSize idxSize : ℕ} (hpos : 0 < valSize + idxSize) (V : VCSCMatrix m n α) :
    V.byteSize valSize idxSize =
        (nonemptyCols V.toMatrix).card * (valSize + idxSize) +
          idxSize * (matrixNnz V.toMatrix + n) ↔
      ∀ j ∈ nonemptyCols V.toMatrix, colNUniq V.toMatrix j = 1 := by
  rw [vcsc_byteSize_expanded, sum_colNUniq_eq_sum_nonemptyCols]
  constructor
  · intro heq j hj
    have hsum_eq : ∑ i ∈ nonemptyCols V.toMatrix, colNUniq V.toMatrix i =
        (nonemptyCols V.toMatrix).card := by
      have hmul : (valSize + idxSize) * ∑ i ∈ nonemptyCols V.toMatrix, colNUniq V.toMatrix i =
          (valSize + idxSize) * (nonemptyCols V.toMatrix).card := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left hpos hmul
    have hge : ∀ i ∈ nonemptyCols V.toMatrix, 1 ≤ colNUniq V.toMatrix i :=
      fun i hi ↦ (colNUniq_pos_iff V.toMatrix i).mpr (mem_nonemptyCols.mp hi)
    have hsum1 : ∑ i ∈ nonemptyCols V.toMatrix, 1 =
        ∑ i ∈ nonemptyCols V.toMatrix, colNUniq V.toMatrix i := by
      simpa using hsum_eq.symm
    exact ((Finset.sum_eq_sum_iff_of_le hge).mp hsum1 j hj).symm
  · intro h1
    have hsum : ∑ j ∈ nonemptyCols V.toMatrix, colNUniq V.toMatrix j =
        (nonemptyCols V.toMatrix).card := by
      calc
        ∑ j ∈ nonemptyCols V.toMatrix, colNUniq V.toMatrix j
            = ∑ _j ∈ nonemptyCols V.toMatrix, 1 := Finset.sum_congr rfl (fun j hj ↦ h1 j hj)
        _ = (nonemptyCols V.toMatrix).card := by simp
    rw [hsum]
    ring

/-- **Asymptotic fully redundant VCSC-to-CSC ratio (`main.tex:352`)**: as the number of nonzeros per
column `d → ∞` with `1` unique value per column, the ratio `VCSC / CSC` converges to
`idxSize / (valSize + idxSize)`. -/
public theorem vcsc_fully_redundant_ratio_csc_tendsto {n valSize idxSize : ℕ} (hn : 0 < n)
    (hsum : 0 < valSize + idxSize) :
    Filter.Tendsto
      (fun d : ℕ ↦
        ((n : ℝ) * ((valSize : ℝ) + 2 * (idxSize : ℝ) + (idxSize : ℝ) * d)) /
          (((valSize : ℝ) + (idxSize : ℝ)) * ((n : ℝ) * d) + (idxSize : ℝ) * ((n : ℝ) + 1)))
      Filter.atTop (nhds ((idxSize : ℝ) / ((valSize : ℝ) + (idxSize : ℝ)))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum' : (0 : ℝ) < (valSize : ℝ) + (idxSize : ℝ) := by exact_mod_cast hsum
  have hinv : Filter.Tendsto (fun d : ℕ ↦ ((d : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Filter.Tendsto
      (fun d : ℕ ↦ (idxSize : ℝ) + ((valSize : ℝ) + 2 * (idxSize : ℝ)) * (d : ℝ)⁻¹)
      Filter.atTop (nhds ((idxSize : ℝ) + ((valSize : ℝ) + 2 * (idxSize : ℝ)) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hden : Filter.Tendsto
      (fun d : ℕ ↦ ((valSize : ℝ) + (idxSize : ℝ)) +
        ((idxSize : ℝ) * ((n : ℝ) + 1) / (n : ℝ)) * (d : ℝ)⁻¹)
      Filter.atTop (nhds (((valSize : ℝ) + (idxSize : ℝ)) +
        ((idxSize : ℝ) * ((n : ℝ) + 1) / (n : ℝ)) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hquot := hnum.div hden (by linarith)
  simp only [mul_zero, add_zero] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn'
  dsimp only [Pi.div_apply]
  field_simp
  ring

/-! ### IVCSC width bounds, CSC crossover, and dense-matrix compression -/

/-- Uniform index-width upper bound on `IVCSCMatrix.byteSize` (`eq:ivcscmem`, `main.tex:253-260`).
-/
public theorem ivcsc_byteSize_le_of_width_bound {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (valSize w : ℕ) (I : IVCSCMatrix m n α)
    (hw : ∀ (j : Fin n), ∀ s ∈ (I.cols j).sections, s.idxWidth ≤ w) :
    I.byteSize valSize ≤
      8 * n + (valSize + 1 + w) * (∑ j : Fin n, colNUniq I.toMatrix j) +
        w * matrixNnz I.toMatrix := by
  rw [I.byteSize_eq_formula, matrixNnz_eq_sum]
  have hcol : ∀ j : Fin n,
      8 + colNUniq I.toMatrix j * (valSize + 1) +
        ((I.cols j).sections.map (fun s ↦ (s.deltas.length + 1) * s.idxWidth)).sum ≤
      8 + (valSize + 1 + w) * colNUniq I.toMatrix j + w * colNnz I.toMatrix j := by
    intro j
    have hsec : ((I.cols j).sections.map (fun s ↦ (s.deltas.length + 1) * s.idxWidth)).sum ≤
        w * colNnz I.toMatrix j + w * colNUniq I.toMatrix j := by
      rw [← I.col_deltas_sum_eq_colNnz j, ← I.col_sections_length_eq_colNUniq j]
      have haux : ∀ secs : List (IVCSCSection m α), (∀ s ∈ secs, s.idxWidth ≤ w) →
          (secs.map (fun s ↦ (s.deltas.length + 1) * s.idxWidth)).sum ≤
            w * (secs.map (fun s ↦ s.deltas.length)).sum + w * secs.length := by
        intro secs hsecs
        induction secs with
        | nil => simp
        | cons s ss ih =>
          have hs := hsecs s List.mem_cons_self
          have hss := ih (fun x hx ↦ hsecs x (List.mem_cons_of_mem s hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hmul : (s.deltas.length + 1) * s.idxWidth ≤ (s.deltas.length + 1) * w :=
            Nat.mul_le_mul_left _ hs
          linarith
      exact haux (I.cols j).sections (hw j)
    linarith
  calc
    ∑ j : Fin n, (8 + colNUniq I.toMatrix j * (valSize + 1) +
        ((I.cols j).sections.map (fun s ↦ (s.deltas.length + 1) * s.idxWidth)).sum)
        ≤ ∑ j : Fin n,
            (8 + (valSize + 1 + w) * colNUniq I.toMatrix j + w * colNnz I.toMatrix j) :=
      Finset.sum_le_sum (fun j _ ↦ hcol j)
    _ = 8 * n + (valSize + 1 + w) * (∑ j : Fin n, colNUniq I.toMatrix j) +
          w * ∑ j : Fin n, colNnz I.toMatrix j := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring

/-- Row-count upper bound on `IVCSCMatrix.byteSize` (`main.tex:354-355`): whenever `m ≤ 256 ^ w`
(`1 ≤ w`), every section automatically byte-packs into at most `w` bytes per index. -/
public theorem ivcsc_byteSize_le_of_rows {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (valSize w : ℕ) (hw : 1 ≤ w) (hm : m ≤ 256 ^ w) (I : IVCSCMatrix m n α) :
    I.byteSize valSize ≤
      8 * n + (valSize + 1 + w) * (∑ j : Fin n, colNUniq I.toMatrix j) +
        w * matrixNnz I.toMatrix :=
  ivcsc_byteSize_le_of_width_bound valSize w I
    (fun _ s _ ↦ s.idxWidth_le_of_rows hw hm)

/-- Asymptotic column-redundancy crossover threshold above which `w`-byte-packed IVCSC beats CSC
in variable storage (`main.tex:351`):
`1 - 1 / (log₁₀((valSize + 1 + w) / (valSize + idxSize - w)) + 1)`. -/
public noncomputable def ivcscCrossoverThreshold (valSize idxSize w : ℕ) : ℝ :=
  1 - 1 / (Real.logb 10 (((valSize + 1 + w : ℕ) : ℝ) / ((valSize + idxSize - w : ℕ) : ℝ)) + 1)

/-- **Numerical pin for 4-byte values, 4-byte indices, and 3-byte delta packing (`m ≤ 2^24`, e.g.,
`m = 10^6` in Figure 3a, `main.tex:344, 351`)**: the exact IVCSC crossover threshold satisfies
`0.167 < ivcscCrossoverThreshold 4 4 3 < 0.171`. -/
public theorem ivcscCrossoverThreshold_four_four_three_bounds :
    (167 / 1000 : ℝ) < ivcscCrossoverThreshold 4 4 3 ∧
      ivcscCrossoverThreshold 4 4 3 < (171 / 1000 : ℝ) := by
  unfold ivcscCrossoverThreshold
  have hval : (((4 + 1 + 3 : ℕ) : ℝ) / ((4 + 4 - 3 : ℕ) : ℝ)) = 8 / 5 := by norm_num
  rw [hval]
  have hlo : (11 / 54 : ℝ) < Real.logb 10 (8 / 5) := by
    have h := logb_ten_gt_of_pow_lt (x := 8 / 5) (a := 11) (b := 54) (by norm_num) (by norm_num)
    simpa using h
  have hhi : Real.logb 10 (8 / 5) < (8 / 39 : ℝ) := by
    have h := logb_ten_lt_of_pow_lt (x := 8 / 5) (a := 8) (b := 39) (by norm_num) (by norm_num)
      (by norm_num)
    simpa using h
  have hd : 0 < Real.logb 10 (8 / 5) + 1 := by linarith
  constructor
  · have hinv : 1 / (Real.logb 10 (8 / 5) + 1) < 1 / (11 / 54 + 1 : ℝ) :=
      (one_div_lt_one_div hd (by norm_num)).mpr (by linarith)
    linarith
  · have hinv : 1 / (8 / 39 + 1 : ℝ) < 1 / (Real.logb 10 (8 / 5) + 1) :=
      (one_div_lt_one_div (by norm_num) hd).mpr (by linarith)
    linarith

/-- **IVCSC vs CSC compression theorem (`main.tex:351`)**: when `m ≤ 256 ^ w` (`1 ≤ w`) and the
variable savings outweigh the per-column 8-byte header difference, IVCSC strictly beats CSC. -/
public theorem ivcsc_lt_csc_of_bound {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {valSize idxSize w : ℕ} (hw : 1 ≤ w) (hm : m ≤ 256 ^ w) (I : IVCSCMatrix m n α)
    (C : CSCMatrix m n α) (heq : I.toMatrix = C.toMatrix)
    (hmargin : 8 * n + (valSize + 1 + w) * (∑ j : Fin n, colNUniq I.toMatrix j) +
        w * matrixNnz I.toMatrix <
      (valSize + idxSize) * matrixNnz I.toMatrix + idxSize * (n + 1)) :
    I.byteSize valSize < C.byteSize valSize idxSize := by
  have hle := ivcsc_byteSize_le_of_rows valSize w hw hm I
  rw [C.byteSize_eq_formula, ← heq]
  linarith

/-- **Dense-matrix compression by IVCSC (`main.tex:321`)**: on any fully dense columnwise-constant
matrix (`colNnz = m`, `colNUniq = 1` in every column), every section packs into 1-byte deltas and
IVCSC uses `n * (m + valSize + 10)` bytes — strictly less than dense storage `m * n * valSize`
whenever `2 ≤ valSize`, `0 < n`, and `valSize + 10 < (valSize - 1) * m` (e.g., all `m ≥ 5` for
4-byte floats). -/
public theorem ivcsc_lt_dense_of_fully_dense_constant {m n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] {valSize : ℕ} (hn : 0 < n) (hv : 2 ≤ valSize)
    (hm_large : valSize + 10 < (valSize - 1) * m) (I : IVCSCMatrix m n α)
    (hdense : ∀ j : Fin n, colNnz I.toMatrix j = m)
    (hconst : ∀ j : Fin n, colNUniq I.toMatrix j = 1) :
    I.byteSize valSize < denseByteSize m n valSize := by
  have hcol : ∀ j : Fin n,
      8 + colNUniq I.toMatrix j * (valSize + 1) +
        ((I.cols j).sections.map (fun s ↦ (s.deltas.length + 1) * s.idxWidth)).sum =
      m + valSize + 10 := by
    intro j
    have hlen : (I.cols j).sections.length = 1 := by
      rw [I.col_sections_length_eq_colNUniq j, hconst j]
    cases hsecs : (I.cols j).sections with
    | nil => simp [hsecs] at hlen
    | cons s ss =>
      have hss : ss = [] := by
        have : ss.length = 0 := by
          simp only [hsecs, List.length_cons] at hlen
          omega
        exact List.eq_nil_of_length_eq_zero this
      subst hss
      have hs_len : s.deltas.length = m := by
        have hsum := I.col_deltas_sum_eq_colNnz j
        rw [hsecs, hdense j] at hsum
        simpa using hsum
      have hs_w : s.idxWidth = 1 := s.idxWidth_eq_one_of_dense hs_len
      rw [hconst j, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hs_len, hs_w]
      ring
  have htotal : I.byteSize valSize = n * (m + valSize + 10) := by
    rw [I.byteSize_eq_formula]
    calc
      ∑ j : Fin n, (8 + colNUniq I.toMatrix j * (valSize + 1) +
          ((I.cols j).sections.map (fun s ↦ (s.deltas.length + 1) * s.idxWidth)).sum)
          = ∑ _j : Fin n, (m + valSize + 10) := Finset.sum_congr rfl (fun j _ ↦ hcol j)
      _ = n * (m + valSize + 10) := by simp
  rw [htotal, denseByteSize]
  have h1 : m + valSize + 10 < m * valSize := by
    have hmul : (valSize - 1) * m + m = m * valSize := by
      cases valSize with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
    omega
  have h2 : n * (m + valSize + 10) < n * (m * valSize) := Nat.mul_lt_mul_of_pos_left h1 hn
  have h3 : n * (m * valSize) = m * n * valSize := by ring
  omega

/-- **Dense-matrix compression by VCSC (`main.tex:321`)**: on any fully dense columnwise-constant
matrix with `idxSize < valSize` (e.g., 8-byte doubles and 4-byte indices), VCSC compresses strictly
below dense storage whenever `valSize + 2 * idxSize < (valSize - idxSize) * m`. -/
public theorem vcsc_lt_dense_of_fully_dense_constant {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {valSize idxSize : ℕ} (hn : 0 < n) (hlt : idxSize < valSize)
    (hm_large : valSize + 2 * idxSize < (valSize - idxSize) * m)
    (V : VCSCMatrix m n α)
    (hdense : ∀ j : Fin n, colNnz V.toMatrix j = m)
    (hconst : ∀ j : Fin n, colNUniq V.toMatrix j = 1) :
    V.byteSize valSize idxSize < denseByteSize m n valSize := by
  rw [vcsc_byteSize_expanded, matrixNnz_eq_sum, denseByteSize]
  have hsum_u : ∑ j : Fin n, colNUniq V.toMatrix j = n := by
    calc
      ∑ j : Fin n, colNUniq V.toMatrix j = ∑ _j : Fin n, 1 :=
        Finset.sum_congr rfl (fun j _ ↦ hconst j)
      _ = n := by simp
  have hsum_z : ∑ j : Fin n, colNnz V.toMatrix j = n * m := by
    calc
      ∑ j : Fin n, colNnz V.toMatrix j = ∑ _j : Fin n, m :=
        Finset.sum_congr rfl (fun j _ ↦ hdense j)
      _ = n * m := by simp
  rw [hsum_u, hsum_z]
  have hsub : (valSize - idxSize) * m + idxSize * m = valSize * m := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
  have h1 : valSize + 2 * idxSize + idxSize * m < valSize * m := by omega
  have h2 : n * (valSize + 2 * idxSize + idxSize * m) < n * (valSize * m) :=
    Nat.mul_lt_mul_of_pos_left h1 hn
  have hleft : (valSize + idxSize) * n + idxSize * (n * m) + idxSize * n =
      n * (valSize + 2 * idxSize + idxSize * m) := by ring
  have hright : n * (valSize * m) = m * n * valSize := by ring
  omega

end Papers.arxiv_2309_04355

end
