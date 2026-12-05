module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills,
"Max-convolution through numerics and tropical geometry", arXiv:2306.11506,
https://arxiv.org/abs/2306.11506. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Maximum Approximations: Core Definitions and Fundamental Identities

This module establishes the vector statistics, smooth maximum approximations, differentiability and
smoothness properties, exact error representations, asymptotic limits, and foundational identities
from Sections 1 and 2 of Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills,
*Max-convolution through numerics and tropical geometry* (`arXiv:2306.11506`).

## Main declarations

- **Vector statistics**: `vecMax`, `vecMin`, `mult`, `maxMult`, `minMult`, `distinctVals`,
  `numDistinct`, `sortedDistinct`, `gaps`, `secondMax`, `secondGap`, together with definitional
  (`_def`), multiplicity, duality, integer-gap, and sorted-list APIs.
- **Smooth maximum approximations**: `expSum` ($F_v$), `logExpSum` ($\mathcal{L}_v$), `logApprox`
  ($L_v$), `ratioApprox` ($R_v$), `higherRatio` ($R_v^{(k)}$), `diffApprox` ($D_v$), `uDeriv`
  ($\mathcal{D}_v^{(k)}$), and `pNorm` ($\|v\|_p$), together with `_def` lemmas.
- **Smoothness, duality, and Section 1–2 identities**: `expSum_pos`, `contDiffOn_expSum_Ioi`,
  `contDiffOn_logExpSum_Ioi`, `contDiff_logExpSum_exp`, `logApprox_exp`,
  `logApprox_eq_inv_mul_logExpSum`, `ratioApprox_exp_eq_deriv_logExpSum_exp`,
  `ratioApprox_eq_deriv_logExpSum_exp`, `pNorm_eq_exp_logApprox_log_abs`,
  `pNorm_eq_exp_inv_mul_logExpSum_log_abs`, `logExpSum_rpow`, `logExpSum_eq_finset_logSumExp`,
  `logExpSum_exp_one`, `tendsto_diffApprox_nhdsWithin_one`.
- **Exact error representations and limits**: `expSum_eq_rpow_mul_filter`,
  `expSum_eq_rpow_mul_distinctVals`, `logApprox_sub_vecMax_eq`, `vecMax_le_logApprox`,
  `vecMax_sub_ratioApprox_eq`, `ratioApprox_le_vecMax`, `vecMax_sub_diffApprox_eq`,
  `diffApprox_le_vecMax`, `vecMax_sub_diffApprox_eq_integral`, `tendsto_logApprox_atTop`,
  `tendsto_ratioApprox_atTop`, `tendsto_pNorm_atTop`.
- **Concrete example**: `ex21Vec` and verified values for its maximum, distinct-value count,
  multiplicities, sorted distinct entries, and gaps.

## Source correspondence

- Section 1 (`F_v`, `L_v`, `R_v`, `\|v\|_p`, `R_v^{(k)}`): `expSum`,
  `logApprox`, `ratioApprox`, `pNorm`, `logExpSum`, `higherRatio`, `higherRatio_one`,
  `tendsto_logApprox_atTop`, `tendsto_ratioApprox_atTop`, `tendsto_pNorm_atTop`.
- Proposition 1.1: `logApprox_exp`,
  `logApprox_eq_inv_mul_logExpSum`, `ratioApprox_exp_eq_deriv_logExpSum_exp`,
  `ratioApprox_eq_deriv_logExpSum_exp`, `pNorm_eq_exp_logApprox_log_abs`,
  `pNorm_eq_exp_inv_mul_logExpSum_log_abs`.
- Section 2 (`\label{sec:Basic}`, notation and Example 2.1): `vecMax`, `vecMin`, `mult`, `maxMult`,
  `minMult`, `distinctVals`, `numDistinct`, `sortedDistinct`, `gaps`, `secondMax`, `secondGap`,
  `ex21Vec` and accompanying lemmas.
- Equation (2): `logExpSum_rpow`.
- Remark 2.2 (`\mathrm{lse}`): `logExpSum_eq_finset_logSumExp`, `logExpSum_exp_one`.
- Proposition 2.5: `diffApprox`,
  `diffApprox_eq_log_div`, `tendsto_diffApprox_nhdsWithin_one`.
- Remark 3.12 / Section 4 (`\mathcal{D}_v^{(k)}`): `uDeriv`.

## Formalization Notes

- In Proposition 1.1, the identity
  `\|v\|_{\log t} = \exp(L_{\log |v|}(t))` is stated for arbitrary $v \in \mathbb{R}^n$ without
  excluding zero coordinates. Because $\log |0|$ is not a real number (and `Real.log 0 = 0` gives
  $t^0 = 1 \ne 0 = |0|^{\log t}$), the formalization includes the exact hypothesis `∀ i, v i ≠ 0`
  in `pNorm_eq_exp_logApprox_log_abs` and `pNorm_eq_exp_inv_mul_logExpSum_log_abs`.
- Throughout Sections 1–2, vectors $v \in \mathbb{R}^n$ are implicitly nonempty ($n \ge 1$), which
  is made explicit via `[NeZero n]` whenever `vecMax`, `vecMin`, or positivity of `expSum` is used.
  Similarly, strict positivity of the second gap (`secondGap_pos`) requires `2 ≤ numDistinct v`.
- In Proposition 2.5, the source assumes $t > 1$, whereas
  `tendsto_diffApprox_nhdsWithin_one` holds for all $t > 0$.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2306_11506

/-! ### Vector statistics: definitions and definitional API -/

section VectorStatsDefs

variable {n : ℕ}

/-- The maximum entry $M = \max_i v_i$ of a nonempty real vector `v : Fin n → ℝ`. -/
noncomputable def vecMax (v : Fin n → ℝ) [NeZero n] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v

/-- The minimum entry $\min_i v_i$ of a nonempty real vector `v : Fin n → ℝ`. -/
noncomputable def vecMin (v : Fin n → ℝ) [NeZero n] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty v

/-- The multiplicity $\mu_c = \#\{i \mid v_i = c\}$ of a real value `c` in `v : Fin n → ℝ`. -/
noncomputable def mult (v : Fin n → ℝ) (c : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ v i = c).card

/-- The multiplicity $\mu_M$ of the maximum entry of a nonempty real vector `v : Fin n → ℝ`. -/
noncomputable def maxMult (v : Fin n → ℝ) [NeZero n] : ℕ :=
  mult v (vecMax v)

/-- The multiplicity of the minimum entry of a nonempty real vector `v : Fin n → ℝ`. -/
noncomputable def minMult (v : Fin n → ℝ) [NeZero n] : ℕ :=
  mult v (vecMin v)

/-- The finite set of distinct real values occurring among the entries of `v : Fin n → ℝ`. -/
noncomputable def distinctVals (v : Fin n → ℝ) : Finset ℝ :=
  Finset.univ.image v

/-- The number $\ell$ of distinct entries occurring in `v : Fin n → ℝ`. -/
noncomputable def numDistinct (v : Fin n → ℝ) : ℕ :=
  (distinctVals v).card

/-- The strictly decreasing list $w = (w_1, \ldots, w_\ell)$ of distinct entries of `v`. -/
noncomputable def sortedDistinct (v : Fin n → ℝ) : List ℝ :=
  (distinctVals v).sort (· ≥ ·)

/-- The strictly increasing list of gaps $g_i = M - w_i$ from the maximum of `v`. -/
noncomputable def gaps (v : Fin n → ℝ) [NeZero n] : List ℝ :=
  (sortedDistinct v).map fun w ↦ vecMax v - w

/-- The second largest distinct entry $w_2$ of `v : Fin n → ℝ`; defaults to `vecMax v` when all
entries of `v` are equal (`numDistinct v = 1`). -/
noncomputable def secondMax (v : Fin n → ℝ) [NeZero n] : ℝ :=
  if h : ((distinctVals v).erase (vecMax v)).Nonempty then
    ((distinctVals v).erase (vecMax v)).sup' h id
  else
    vecMax v

/-- The gap $g_2 = M - w_2$ between the largest and second largest distinct entries of `v`;
equals `0` when all entries of `v` are equal (`numDistinct v = 1`). -/
noncomputable def secondGap (v : Fin n → ℝ) [NeZero n] : ℝ :=
  vecMax v - secondMax v

/-- Definitional expansion of `vecMax`. -/
lemma vecMax_def (v : Fin n → ℝ) [NeZero n] :
    vecMax v = Finset.univ.sup' Finset.univ_nonempty v := rfl

/-- Definitional expansion of `vecMin`. -/
lemma vecMin_def (v : Fin n → ℝ) [NeZero n] :
    vecMin v = Finset.univ.inf' Finset.univ_nonempty v := rfl

/-- Definitional expansion of `mult`. -/
lemma mult_def (v : Fin n → ℝ) (c : ℝ) :
    mult v c = (Finset.univ.filter fun i ↦ v i = c).card := rfl

/-- Definitional expansion of `maxMult`. -/
lemma maxMult_def (v : Fin n → ℝ) [NeZero n] : maxMult v = mult v (vecMax v) := rfl

/-- Definitional expansion of `minMult`. -/
lemma minMult_def (v : Fin n → ℝ) [NeZero n] : minMult v = mult v (vecMin v) := rfl

/-- Definitional expansion of `distinctVals`. -/
lemma distinctVals_def (v : Fin n → ℝ) : distinctVals v = Finset.univ.image v := rfl

/-- Definitional expansion of `numDistinct`. -/
lemma numDistinct_def (v : Fin n → ℝ) : numDistinct v = (distinctVals v).card := rfl

/-- Definitional expansion of `sortedDistinct`. -/
lemma sortedDistinct_def (v : Fin n → ℝ) :
    sortedDistinct v = (distinctVals v).sort (· ≥ ·) := rfl

/-- Definitional expansion of `gaps`. -/
lemma gaps_def (v : Fin n → ℝ) [NeZero n] :
    gaps v = (sortedDistinct v).map fun w ↦ vecMax v - w := rfl

/-- Definitional expansion of `secondMax`. -/
lemma secondMax_def (v : Fin n → ℝ) [NeZero n] :
    secondMax v = if h : ((distinctVals v).erase (vecMax v)).Nonempty then
      ((distinctVals v).erase (vecMax v)).sup' h id else vecMax v := rfl

/-- Definitional expansion of `secondGap`. -/
lemma secondGap_def (v : Fin n → ℝ) [NeZero n] : secondGap v = vecMax v - secondMax v := rfl

end VectorStatsDefs

/-! ### Vector statistics: basic properties, multiplicities, gaps, and sorting -/

section VectorStatsGeneral

variable {n : ℕ}

/-- Membership characterization for `distinctVals v`. -/
@[simp, grind =]
theorem mem_distinctVals_iff (v : Fin n → ℝ) (w : ℝ) :
    w ∈ distinctVals v ↔ ∃ i : Fin n, v i = w := by
  simp [distinctVals_def]

/-- Negating `v` negates the value counted by `mult`. -/
@[simp, grind =]
theorem mult_neg (v : Fin n → ℝ) (c : ℝ) : mult (-v) c = mult v (-c) := by
  simp [mult_def, neg_eq_iff_eq_neg]

/-- Every element of `distinctVals v` occurs with strictly positive multiplicity in `v`. -/
theorem mult_pos_of_mem_distinctVals (v : Fin n → ℝ) {w : ℝ} (hw : w ∈ distinctVals v) :
    0 < mult v w := by
  rw [mem_distinctVals_iff] at hw
  obtain ⟨i, rfl⟩ := hw
  rw [mult_def, Finset.card_pos]
  exact ⟨i, by simp⟩

/-- The sum of multiplicities over all distinct entries of `v : Fin n → ℝ` equals `n`. -/
@[simp, grind =]
theorem sum_mult_distinctVals (v : Fin n → ℝ) :
    ∑ w ∈ distinctVals v, mult v w = n := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
    (t := distinctVals v) (g := v)
  have hfilter : Finset.univ.filter (fun i : Fin n ↦ v i ∈ distinctVals v) = Finset.univ := by
    ext i
    simp [mem_distinctVals_iff]
  rw [hfilter, Finset.card_univ, Fintype.card_fin] at h
  simpa [mult_def] using h

private lemma sum_eq_sum_distinctVals_nsmul {M : Type*} [AddCommMonoid M]
    (v : Fin n → ℝ) (f : ℝ → M) :
    ∑ i : Fin n, f (v i) = ∑ w ∈ distinctVals v, mult v w • f w := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), v i ∈ distinctVals v :=
    fun i _ ↦ (mem_distinctVals_iff v (v i)).mpr ⟨i, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i ↦ f (v i))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [mult_def, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]

/-- Grouping a real-valued sum `∑ i, f (v i)` by the distinct entries of `v`. -/
theorem sum_eq_sum_distinctVals (v : Fin n → ℝ) (f : ℝ → ℝ) :
    ∑ i : Fin n, f (v i) = ∑ w ∈ distinctVals v, (mult v w : ℝ) * f w := by
  simpa [nsmul_eq_mul] using sum_eq_sum_distinctVals_nsmul v f

/-- Grouping a complex-valued sum `∑ i, f (v i)` by the distinct entries of `v`. -/
theorem sum_eq_sum_distinctVals_complex (v : Fin n → ℝ) (f : ℝ → ℂ) :
    ∑ i : Fin n, f (v i) = ∑ w ∈ distinctVals v, (mult v w : ℂ) * f w := by
  simpa [nsmul_eq_mul] using sum_eq_sum_distinctVals_nsmul v f

/-- The list `sortedDistinct v` is strictly decreasing. -/
theorem sortedDistinct_pairwise_gt (v : Fin n → ℝ) :
    (sortedDistinct v).Pairwise (· > ·) := by
  rw [sortedDistinct_def, ← List.sortedGT_iff_pairwise]
  exact Finset.sortedGT_sort (distinctVals v)

/-- The length of `sortedDistinct v` equals `numDistinct v`. -/
@[simp, grind =]
theorem sortedDistinct_length (v : Fin n → ℝ) :
    (sortedDistinct v).length = numDistinct v := by
  simp [sortedDistinct_def, numDistinct_def, Finset.length_sort]

end VectorStatsGeneral

section VectorStatsNonempty

variable {n : ℕ} [NeZero n]

/-- Every entry `v i` is bounded above by `vecMax v`. -/
theorem le_vecMax (v : Fin n → ℝ) (i : Fin n) : v i ≤ vecMax v :=
  Finset.le_sup' v (Finset.mem_univ i)

/-- The maximum `vecMax v` is attained at some index `i : Fin n`. -/
theorem exists_eq_vecMax (v : Fin n → ℝ) : ∃ i : Fin n, v i = vecMax v := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty v
  exact ⟨i, hi.symm⟩

/-- Every entry `v i` is bounded below by `vecMin v`. -/
theorem vecMin_le (v : Fin n → ℝ) (i : Fin n) : vecMin v ≤ v i :=
  Finset.inf'_le v (Finset.mem_univ i)

/-- The minimum `vecMin v` is attained at some index `i : Fin n`. -/
theorem exists_eq_vecMin (v : Fin n → ℝ) : ∃ i : Fin n, v i = vecMin v := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty v
  exact ⟨i, hi.symm⟩

/-- The minimum entry of `v` is at most the maximum entry of `v`. -/
theorem vecMin_le_vecMax (v : Fin n → ℝ) : vecMin v ≤ vecMax v := by
  obtain ⟨i, hi⟩ := exists_eq_vecMin v
  exact hi ▸ le_vecMax v i

/-- Negating `v` turns its minimum into the negated maximum: `vecMax (-v) = -vecMin v`. -/
@[simp, grind =]
theorem vecMax_neg (v : Fin n → ℝ) : vecMax (-v) = -vecMin v := by
  apply le_antisymm
  · rw [vecMax_def]
    exact Finset.sup'_le _ _ fun i _ ↦ neg_le_neg (vecMin_le v i)
  · obtain ⟨i, hi⟩ := exists_eq_vecMin v
    calc -vecMin v = (-v) i := by simp [hi]
      _ ≤ vecMax (-v) := le_vecMax (-v) i

/-- Negating `v` turns its maximum into the negated minimum: `vecMin (-v) = -vecMax v`. -/
@[simp, grind =]
theorem vecMin_neg (v : Fin n → ℝ) : vecMin (-v) = -vecMax v := by
  have h := vecMax_neg (-v)
  rw [neg_neg] at h
  linarith

/-- The maximum multiplicity of `-v` equals the minimum multiplicity of `v`. -/
@[simp, grind =]
theorem maxMult_neg (v : Fin n → ℝ) : maxMult (-v) = minMult v := by
  simp [maxMult_def, minMult_def]

/-- The minimum multiplicity of `-v` equals the maximum multiplicity of `v`. -/
@[simp, grind =]
theorem minMult_neg (v : Fin n → ℝ) : minMult (-v) = maxMult v := by
  simp [maxMult_def, minMult_def]

/-- Casting an integer vector `v : Fin n → ℤ` to `ℝ` commutes with `vecMax`. -/
theorem vecMax_intCast (v : Fin n → ℤ) :
    vecMax (fun i ↦ (v i : ℝ)) = ((Finset.univ.sup' Finset.univ_nonempty v : ℤ) : ℝ) := by
  apply le_antisymm
  · rw [vecMax_def]
    exact Finset.sup'_le _ _ fun i _ ↦ Int.cast_le.mpr (Finset.le_sup' v (Finset.mem_univ i))
  · obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty v
    rw [hi]
    exact le_vecMax (fun k ↦ (v k : ℝ)) i

/-- Casting an integer vector `v : Fin n → ℤ` to `ℝ` commutes with `vecMin`. -/
theorem vecMin_intCast (v : Fin n → ℤ) :
    vecMin (fun i ↦ (v i : ℝ)) = ((Finset.univ.inf' Finset.univ_nonempty v : ℤ) : ℝ) := by
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty v
    rw [hi]
    exact vecMin_le (fun k ↦ (v k : ℝ)) i
  · rw [vecMin_def]
    exact Finset.le_inf' _ _ fun i _ ↦ Int.cast_le.mpr (Finset.inf'_le v (Finset.mem_univ i))

/-- `vecMax v` belongs to `distinctVals v`. -/
theorem vecMax_mem_distinctVals (v : Fin n → ℝ) : vecMax v ∈ distinctVals v :=
  (mem_distinctVals_iff v (vecMax v)).mpr (exists_eq_vecMax v)

/-- `vecMin v` belongs to `distinctVals v`. -/
theorem vecMin_mem_distinctVals (v : Fin n → ℝ) : vecMin v ∈ distinctVals v :=
  (mem_distinctVals_iff v (vecMin v)).mpr (exists_eq_vecMin v)

/-- The maximum multiplicity of a nonempty vector is strictly positive. -/
theorem maxMult_pos (v : Fin n → ℝ) : 0 < maxMult v :=
  mult_pos_of_mem_distinctVals v (vecMax_mem_distinctVals v)

/-- The maximum multiplicity of `v : Fin n → ℝ` is at most `n`. -/
theorem maxMult_le (v : Fin n → ℝ) : maxMult v ≤ n := by
  rw [maxMult_def, mult_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The minimum multiplicity of a nonempty vector is strictly positive. -/
theorem minMult_pos (v : Fin n → ℝ) : 0 < minMult v :=
  mult_pos_of_mem_distinctVals v (vecMin_mem_distinctVals v)

/-- The minimum multiplicity of `v : Fin n → ℝ` is at most `n`. -/
theorem minMult_le (v : Fin n → ℝ) : minMult v ≤ n := by
  rw [minMult_def, mult_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The number of indices with `v i < vecMax v` equals `n - maxMult v`. -/
theorem card_filter_lt_vecMax (v : Fin n → ℝ) :
    (Finset.univ.filter fun i ↦ v i < vecMax v).card = n - maxMult v := by
  have hfilt : (Finset.univ.filter fun i ↦ v i < vecMax v) =
      Finset.univ.filter fun i ↦ ¬ v i = vecMax v := by
    ext i
    simp [lt_iff_le_and_ne, le_vecMax v i]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i ↦ v i = vecMax v)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  rw [hfilt, maxMult_def, mult_def]
  omega

private lemma erase_vecMax_nonempty_iff (v : Fin n → ℝ) :
    ((distinctVals v).erase (vecMax v)).Nonempty ↔ 2 ≤ numDistinct v := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (vecMax_mem_distinctVals v), numDistinct_def]
  omega

/-- A nonempty vector has at least two distinct entries iff some entry is strictly below
`vecMax v`. -/
theorem two_le_numDistinct_iff_exists_lt (v : Fin n → ℝ) :
    2 ≤ numDistinct v ↔ ∃ i : Fin n, v i < vecMax v := by
  rw [← erase_vecMax_nonempty_iff]
  constructor
  · rintro ⟨w, hw⟩
    rw [Finset.mem_erase, mem_distinctVals_iff] at hw
    obtain ⟨hne, i, rfl⟩ := hw
    exact ⟨i, lt_of_le_of_ne (le_vecMax v i) hne⟩
  · rintro ⟨i, hi⟩
    exact ⟨v i, Finset.mem_erase.mpr ⟨hi.ne, (mem_distinctVals_iff v (v i)).mpr ⟨i, rfl⟩⟩⟩

/-- A nonempty vector has at least two distinct entries iff `maxMult v < n`. -/
theorem two_le_numDistinct_iff_maxMult_lt (v : Fin n → ℝ) :
    2 ≤ numDistinct v ↔ maxMult v < n := by
  rw [two_le_numDistinct_iff_exists_lt]
  have hcard := card_filter_lt_vecMax v
  have hle := maxMult_le v
  constructor
  · rintro ⟨i, hi⟩
    have hpos : 0 < (Finset.univ.filter fun j ↦ v j < vecMax v).card :=
      Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    omega
  · intro hlt
    have hpos : 0 < (Finset.univ.filter fun j ↦ v j < vecMax v).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- A nonempty vector has at least two distinct entries iff `vecMin v < vecMax v`. -/
theorem two_le_numDistinct_iff_vecMin_lt (v : Fin n → ℝ) :
    2 ≤ numDistinct v ↔ vecMin v < vecMax v := by
  rw [two_le_numDistinct_iff_exists_lt]
  constructor
  · rintro ⟨i, hi⟩
    exact (vecMin_le v i).trans_lt hi
  · intro hlt
    obtain ⟨i, hi⟩ := exists_eq_vecMin v
    exact ⟨i, hi.symm ▸ hlt⟩

/-- A nonempty vector has exactly one distinct entry iff every entry equals `vecMax v`. -/
theorem numDistinct_eq_one_iff (v : Fin n → ℝ) :
    numDistinct v = 1 ↔ ∀ i : Fin n, v i = vecMax v := by
  have hpos : 1 ≤ numDistinct v :=
    Finset.card_pos.mpr ⟨vecMax v, vecMax_mem_distinctVals v⟩
  constructor
  · intro h1 i
    have hnot : ¬ 2 ≤ numDistinct v := by omega
    rw [two_le_numDistinct_iff_exists_lt] at hnot
    push Not at hnot
    exact le_antisymm (le_vecMax v i) (hnot i)
  · intro hall
    by_contra hne
    have h2 : 2 ≤ numDistinct v := by omega
    obtain ⟨i, hi⟩ := (two_le_numDistinct_iff_exists_lt v).mp h2
    exact hi.ne (hall i)

private lemma secondMax_eq_sup'_erase (v : Fin n → ℝ) (h : 2 ≤ numDistinct v) :
    secondMax v = ((distinctVals v).erase (vecMax v)).sup'
      ((erase_vecMax_nonempty_iff v).mpr h) id := by
  rw [secondMax_def]
  exact dite_eq_left ((erase_vecMax_nonempty_iff v).mpr h)

/-- When `v` has at least two distinct entries, `secondMax v` belongs to `distinctVals v`. -/
theorem secondMax_mem_distinctVals (v : Fin n → ℝ) (h : 2 ≤ numDistinct v) :
    secondMax v ∈ distinctVals v := by
  have hne := (erase_vecMax_nonempty_iff v).mpr h
  rw [secondMax_eq_sup'_erase v h]
  obtain ⟨w, hw, hweq⟩ := Finset.exists_mem_eq_sup' hne id
  rw [hweq]
  exact Finset.mem_of_mem_erase hw

/-- When `v` has at least two distinct entries, `secondMax v` is strictly less than `vecMax v`. -/
theorem secondMax_lt_vecMax (v : Fin n → ℝ) (h : 2 ≤ numDistinct v) :
    secondMax v < vecMax v := by
  have hne := (erase_vecMax_nonempty_iff v).mpr h
  rw [secondMax_eq_sup'_erase v h]
  obtain ⟨w, hw, hweq⟩ := Finset.exists_mem_eq_sup' hne id
  rw [hweq]
  rw [Finset.mem_erase, mem_distinctVals_iff] at hw
  obtain ⟨hneq, i, rfl⟩ := hw
  exact lt_of_le_of_ne (le_vecMax v i) hneq

/-- When `v` has at least two distinct entries, `secondGap v` is strictly positive. -/
theorem secondGap_pos (v : Fin n → ℝ) (h : 2 ≤ numDistinct v) : 0 < secondGap v := by
  rw [secondGap_def]
  exact sub_pos.mpr (secondMax_lt_vecMax v h)

/-- Any entry strictly smaller than `vecMax v` is bounded above by `secondMax v`. -/
theorem le_secondMax_of_lt_vecMax (v : Fin n → ℝ) {i : Fin n} (hi : v i < vecMax v) :
    v i ≤ secondMax v := by
  have h2 : 2 ≤ numDistinct v := (two_le_numDistinct_iff_exists_lt v).mpr ⟨i, hi⟩
  rw [secondMax_eq_sup'_erase v h2]
  have hmem : v i ∈ (distinctVals v).erase (vecMax v) :=
    Finset.mem_erase.mpr ⟨hi.ne, (mem_distinctVals_iff v (v i)).mpr ⟨i, rfl⟩⟩
  exact Finset.le_sup' (f := id) hmem

/-- For any entry strictly smaller than `vecMax v`, the gap `vecMax v - v i` is at least
`secondGap v`. -/
theorem secondGap_le_vecMax_sub (v : Fin n → ℝ) {i : Fin n} (hi : v i < vecMax v) :
    secondGap v ≤ vecMax v - v i := by
  rw [secondGap_def]
  linarith [le_secondMax_of_lt_vecMax v hi]

/-- When `v` has at least two distinct entries, `secondMax v` is attained at some index. -/
theorem exists_eq_secondMax (v : Fin n → ℝ) (h : 2 ≤ numDistinct v) :
    ∃ i : Fin n, v i = secondMax v :=
  (mem_distinctVals_iff v (secondMax v)).mp (secondMax_mem_distinctVals v h)

/-- When `v` has at least two distinct entries, `secondMax v` has strictly positive multiplicity. -/
theorem mult_secondMax_pos (v : Fin n → ℝ) (h : 2 ≤ numDistinct v) :
    0 < mult v (secondMax v) :=
  mult_pos_of_mem_distinctVals v (secondMax_mem_distinctVals v h)

/-- For an integer vector with at least two distinct entries, `secondGap` is a positive natural
number cast to `ℝ`. -/
theorem secondGap_intCast (v : Fin n → ℤ) (h : 2 ≤ numDistinct (fun i ↦ (v i : ℝ))) :
    ∃ g : ℕ, 0 < g ∧ secondGap (fun i ↦ (v i : ℝ)) = g := by
  obtain ⟨i, hi⟩ := exists_eq_vecMax (fun k ↦ (v k : ℝ))
  obtain ⟨j, hj⟩ := exists_eq_secondMax (fun k ↦ (v k : ℝ)) h
  have hpos : 0 < secondGap (fun k ↦ (v k : ℝ)) := secondGap_pos _ h
  have hlt : v j < v i := by
    have : (v j : ℝ) < (v i : ℝ) := by
      rw [hi, hj]
      exact secondMax_lt_vecMax _ h
    exact_mod_cast this
  refine ⟨(v i - v j).toNat, by omega, ?_⟩
  rw [secondGap_def, ← hi, ← hj]
  have hcast : ((v i - v j).toNat : ℤ) = v i - v j := Int.toNat_of_nonneg (by omega)
  exact_mod_cast hcast.symm

/-- For an integer vector with at least two distinct entries, `secondGap` is at least `1`. -/
theorem one_le_secondGap_int (v : Fin n → ℤ) (h : 2 ≤ numDistinct (fun i ↦ (v i : ℝ))) :
    1 ≤ secondGap (fun i ↦ (v i : ℝ)) := by
  obtain ⟨g, hgpos, hgeq⟩ := secondGap_intCast v h
  rw [hgeq]
  exact_mod_cast hgpos

/-- The length of `gaps v` equals `numDistinct v`. -/
@[simp, grind =]
theorem gaps_length (v : Fin n → ℝ) : (gaps v).length = numDistinct v := by
  simp [gaps_def]

/-- The head of `sortedDistinct v` is `some (vecMax v)`. -/
theorem sortedDistinct_head? (v : Fin n → ℝ) :
    (sortedDistinct v).head? = some (vecMax v) := by
  have hlen : 0 < (sortedDistinct v).length := by
    rw [sortedDistinct_length, numDistinct_def]
    exact Finset.card_pos.mpr ⟨vecMax v, vecMax_mem_distinctVals v⟩
  cases hsd : sortedDistinct v with
  | nil => simp [hsd] at hlen
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq]
    have hmem_a : a ∈ distinctVals v := by
      rw [← Finset.mem_sort (r := (· ≥ ·)), ← sortedDistinct_def, hsd]
      simp
    obtain ⟨i, rfl⟩ := (mem_distinctVals_iff v a).mp hmem_a
    have hle : v i ≤ vecMax v := le_vecMax v i
    have hmem_M : vecMax v ∈ v i :: l := by
      rw [← hsd, sortedDistinct_def, Finset.mem_sort]
      exact vecMax_mem_distinctVals v
    rcases List.mem_cons.mp hmem_M with hEq | hMemL
    · exact hEq.symm
    · have hp := sortedDistinct_pairwise_gt v
      rw [hsd, List.pairwise_cons] at hp
      exact absurd (hp.1 (vecMax v) hMemL) (not_lt.mpr hle)

/-- The list `gaps v` is strictly increasing. -/
theorem gaps_pairwise_lt (v : Fin n → ℝ) : (gaps v).Pairwise (· < ·) := by
  rw [gaps_def, List.pairwise_map]
  exact (sortedDistinct_pairwise_gt v).imp fun {a b} hab ↦ by linarith

/-- The head of `gaps v` is `some 0`. -/
theorem gaps_head? (v : Fin n → ℝ) : (gaps v).head? = some 0 := by
  rw [gaps_def, List.head?_map, sortedDistinct_head? v]
  simp

/-- When `2 ≤ numDistinct v`, the index-1 element of `sortedDistinct v` equals `secondMax v`. -/
theorem sortedDistinct_getElem_one (v : Fin n → ℝ) (h : 2 ≤ numDistinct v) :
    (sortedDistinct v)[1]'(by rw [sortedDistinct_length]; omega) = secondMax v := by
  have hlen : 2 ≤ (sortedDistinct v).length := by
    rw [sortedDistinct_length]
    exact h
  have hsd_cases : ∀ l : List ℝ, l = sortedDistinct v → ∀ hl : 2 ≤ l.length,
      l[1]'(by omega) = secondMax v := by
    rintro (_ | ⟨w0, _ | ⟨w1, tail⟩⟩) hsd hl
    · simp at hl
    · simp at hl
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      have hw0 : w0 = vecMax v := by
        have hh := sortedDistinct_head? v
        rw [← hsd] at hh
        simpa using hh
      have hp := sortedDistinct_pairwise_gt v
      rw [← hsd, List.pairwise_cons] at hp
      have hp1 := List.pairwise_cons.mp hp.2
      have hw1_lt : w1 < vecMax v := hw0 ▸ hp.1 w1 (by simp)
      have hw1_mem : w1 ∈ distinctVals v := by
        rw [← Finset.mem_sort (r := (· ≥ ·)), ← sortedDistinct_def, ← hsd]
        simp
      obtain ⟨i, rfl⟩ := (mem_distinctVals_iff v w1).mp hw1_mem
      have hle : v i ≤ secondMax v := le_secondMax_of_lt_vecMax v hw1_lt
      have hsec_mem : secondMax v ∈ w0 :: v i :: tail := by
        rw [hsd, sortedDistinct_def, Finset.mem_sort]
        exact secondMax_mem_distinctVals v h
      rcases List.mem_cons.mp hsec_mem with hEq0 | hMem1
      · exact absurd (hw0 ▸ hEq0) (secondMax_lt_vecMax v h).ne
      · rcases List.mem_cons.mp hMem1 with hEq1 | hMemTail
        · exact hEq1.symm
        · exact absurd (hp1.1 (secondMax v) hMemTail) (not_lt.mpr hle)
  exact hsd_cases (sortedDistinct v) rfl hlen

/-- When `2 ≤ numDistinct v`, the index-1 element of `gaps v` equals `secondGap v`. -/
theorem gaps_getElem_one (v : Fin n → ℝ) (h : 2 ≤ numDistinct v) :
    (gaps v)[1]'(by rw [gaps_length]; omega) = secondGap v := by
  simp only [gaps_def, List.getElem_map]
  rw [sortedDistinct_getElem_one v h, secondGap_def]

end VectorStatsNonempty

/-! ### Smooth maximum approximation functions -/

section SmoothApproxDefs

variable {n : ℕ}

/-- The exponential sum $F_v(t) = \sum_{i=1}^n t^{v_i}$. -/
noncomputable def expSum (v : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, t ^ (v i)

/-- The logarithmic exponential sum $\mathcal{L}_v(t) = \log F_v(t)$. -/
noncomputable def logExpSum (v : Fin n → ℝ) (t : ℝ) : ℝ :=
  Real.log (expSum v t)

/-- The base-$t$ logarithmic smooth maximum approximation $L_v(t) = \log_t(F_v(t)) =
\mathcal{L}_v(t) / \log t$. -/
noncomputable def logApprox (v : Fin n → ℝ) (t : ℝ) : ℝ :=
  logExpSum v t / Real.log t

/-- The ratio smooth maximum approximation $R_v(t) = t F_v'(t) / F_v(t)$. -/
noncomputable def ratioApprox (v : Fin n → ℝ) (t : ℝ) : ℝ :=
  t * deriv (expSum v) t / expSum v t

/-- The $k$-th higher-order ratio approximation
$R_v^{(k)}(t) = -\frac{(-t)^k}{(k-1)!} \frac{d^k}{dt^k} \mathcal{L}_v(t)$. -/
noncomputable def higherRatio (v : Fin n → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  -((-t) ^ k / ((k - 1).factorial : ℝ)) * iteratedDeriv k (logExpSum v) t

/-- The finite-difference approximation
$D_v(t, \alpha) = (\mathcal{L}_v(\alpha t) - \mathcal{L}_v(t)) / \log \alpha$. -/
noncomputable def diffApprox (v : Fin n → ℝ) (t α : ℝ) : ℝ :=
  (logExpSum v (α * t) - logExpSum v t) / Real.log α

/-- The $k$-th $u$-derivative $\mathcal{D}_v^{(k)}(t) = \left.\frac{d^k}{du^k}
\mathcal{L}_v(e^u)\right|_{u = \log t}$. -/
noncomputable def uDeriv (v : Fin n → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv k (fun u ↦ logExpSum v (Real.exp u)) (Real.log t)

/-- The $p$-norm $\|v\|_p = \left(\sum_{i=1}^n |v_i|^p\right)^{1/p}$. -/
noncomputable def pNorm (v : Fin n → ℝ) (p : ℝ) : ℝ :=
  (∑ i : Fin n, |v i| ^ p) ^ (1 / p)

/-- Definitional expansion of `expSum`. -/
lemma expSum_def (v : Fin n → ℝ) (t : ℝ) : expSum v t = ∑ i : Fin n, t ^ (v i) := rfl

/-- Definitional expansion of `logExpSum`. -/
lemma logExpSum_def (v : Fin n → ℝ) (t : ℝ) : logExpSum v t = Real.log (expSum v t) := rfl

/-- Definitional expansion of `logApprox`. -/
lemma logApprox_def (v : Fin n → ℝ) (t : ℝ) :
    logApprox v t = logExpSum v t / Real.log t := rfl

/-- Definitional expansion of `ratioApprox`. -/
lemma ratioApprox_def (v : Fin n → ℝ) (t : ℝ) :
    ratioApprox v t = t * deriv (expSum v) t / expSum v t := rfl

/-- Definitional expansion of `higherRatio`. -/
lemma higherRatio_def (v : Fin n → ℝ) (k : ℕ) (t : ℝ) :
    higherRatio v k t =
      -((-t) ^ k / ((k - 1).factorial : ℝ)) * iteratedDeriv k (logExpSum v) t := rfl

/-- Definitional expansion of `diffApprox`. -/
lemma diffApprox_def (v : Fin n → ℝ) (t α : ℝ) :
    diffApprox v t α = (logExpSum v (α * t) - logExpSum v t) / Real.log α := rfl

/-- Definitional expansion of `uDeriv`. -/
lemma uDeriv_def (v : Fin n → ℝ) (k : ℕ) (t : ℝ) :
    uDeriv v k t = iteratedDeriv k (fun u ↦ logExpSum v (Real.exp u)) (Real.log t) := rfl

/-- Definitional expansion of `pNorm`. -/
lemma pNorm_def (v : Fin n → ℝ) (p : ℝ) :
    pNorm v p = (∑ i : Fin n, |v i| ^ p) ^ (1 / p) := rfl

end SmoothApproxDefs

/-! ### Positivity, duality, power scaling, and log-sum-exp connection -/

section BasicIdentities

variable {n : ℕ}

/-- For a nonempty vector `v` and `0 < t`, `expSum v t` is strictly positive. -/
theorem expSum_pos [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) : 0 < expSum v t :=
  Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos ht (v i)) Finset.univ_nonempty

/-- Evaluating `expSum v` at `Real.exp u` yields `∑ i, Real.exp (u * v i)`. -/
theorem expSum_exp (v : Fin n → ℝ) (u : ℝ) :
    expSum v (Real.exp u) = ∑ i : Fin n, Real.exp (u * v i) := by
  simp [expSum_def, Real.exp_mul]

/-- Inversion duality for `expSum`: for `0 < t`, `expSum v t⁻¹ = expSum (-v) t`. -/
theorem expSum_inv (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    expSum v t⁻¹ = expSum (-v) t := by
  rw [expSum_def, expSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, Real.inv_rpow ht.le, Real.rpow_neg ht.le]

/-- Inversion duality for `logExpSum`: for `0 < t`, `logExpSum v t⁻¹ = logExpSum (-v) t`. -/
theorem logExpSum_inv (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    logExpSum v t⁻¹ = logExpSum (-v) t := by
  rw [logExpSum_def, logExpSum_def, expSum_inv v ht]

/-- Inversion duality for `logApprox`: for `0 < t`, `logApprox v t⁻¹ = -logApprox (-v) t`. -/
theorem logApprox_inv (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    logApprox v t⁻¹ = -logApprox (-v) t := by
  rw [logApprox_def, logApprox_def, logExpSum_inv v ht, Real.log_inv, div_neg]

/-- Power-scaling identity for `logExpSum`: for `0 < t` and any `k : ℝ`,
`logExpSum v (t ^ k) = logExpSum (fun i ↦ k * v i) t`. -/
theorem logExpSum_rpow (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (k : ℝ) :
    logExpSum v (t ^ k) = logExpSum (fun i ↦ k * v i) t := by
  rw [logExpSum_def, logExpSum_def, expSum_def, expSum_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_mul ht.le]

/-- Connection between `logExpSum` and `Finset.logSumExp`: for `0 < t`,
`logExpSum v t = Finset.univ.logSumExp (fun i ↦ Real.log t * v i)`. -/
theorem logExpSum_eq_finset_logSumExp (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    logExpSum v t = Finset.univ.logSumExp (fun i ↦ Real.log t * v i) := by
  rw [logExpSum_def, expSum_def, Finset.logSumExp_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_def_of_pos ht]

/-- At `t = Real.exp 1`, `logExpSum v (Real.exp 1)` coincides with `Finset.univ.logSumExp v`. -/
theorem logExpSum_exp_one (v : Fin n → ℝ) :
    logExpSum v (Real.exp 1) = Finset.univ.logSumExp v := by
  rw [logExpSum_eq_finset_logSumExp v (Real.exp_pos 1)]
  simp

/-- Inversion duality for `diffApprox`: for `0 < t` and `0 < α`,
`diffApprox v t α = -diffApprox (-v) (α * t)⁻¹ α`. -/
theorem diffApprox_inv_duality (v : Fin n → ℝ) {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    diffApprox v t α = -diffApprox (-v) (α * t)⁻¹ α := by
  have hαt : 0 < α * t := mul_pos hα ht
  have hmul : α * (α * t)⁻¹ = t⁻¹ := by
    field_simp [hα.ne', ht.ne']
  rw [diffApprox_def, diffApprox_def, hmul, logExpSum_inv (-v) ht, logExpSum_inv (-v) hαt, neg_neg]
  ring

end BasicIdentities

/-! ### Differentiability, smoothness, and core representation propositions -/

section SmoothnessAndPropositions

variable {n : ℕ}

/-- The derivative of `expSum v` at `t > 0` is `∑ i, v i * t ^ (v i - 1)`. -/
theorem hasDerivAt_expSum (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (expSum v) (∑ i : Fin n, v i * t ^ (v i - 1)) t := by
  have h : expSum v = fun x ↦ ∑ i : Fin n, x ^ (v i) := rfl
  rw [h]
  exact HasDerivAt.fun_sum fun i _ ↦ Real.hasDerivAt_rpow_const (Or.inl ht.ne')

/-- Explicit formula for `deriv (expSum v) t` when `0 < t`. -/
theorem deriv_expSum (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (expSum v) t = ∑ i : Fin n, v i * t ^ (v i - 1) :=
  (hasDerivAt_expSum v ht).deriv

/-- Explicit sum-quotient formula for `ratioApprox v t` when `0 < t`. -/
theorem ratioApprox_eq_sum_div (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    ratioApprox v t = (∑ i : Fin n, v i * t ^ (v i)) / (∑ i : Fin n, t ^ (v i)) := by
  rw [ratioApprox_def, deriv_expSum v ht, expSum_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc t * (v i * t ^ (v i - 1)) = v i * (t ^ (1 : ℝ) * t ^ (v i - 1)) := by
        rw [Real.rpow_one]; ring
    _ = v i * t ^ (v i) := by rw [← Real.rpow_add ht]; ring_nf

/-- Inversion duality for `ratioApprox`: for `0 < t`, `ratioApprox v t⁻¹ = -ratioApprox (-v) t`. -/
theorem ratioApprox_inv (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    ratioApprox v t⁻¹ = -ratioApprox (-v) t := by
  rw [ratioApprox_eq_sum_div v (inv_pos.mpr ht), ratioApprox_eq_sum_div (-v) ht, ← neg_div]
  congr 1
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.neg_apply, Real.inv_rpow ht.le, Real.rpow_neg ht.le]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.neg_apply, Real.inv_rpow ht.le, Real.rpow_neg ht.le]

/-- `expSum v` is real-analytic (`ContDiffOn ℝ ⊤`) on `(0, ∞)`. -/
theorem contDiffOn_expSum_Ioi (v : Fin n → ℝ) :
    ContDiffOn ℝ ⊤ (expSum v) (Set.Ioi 0) := by
  have h : expSum v = fun x ↦ ∑ i : Fin n, x ^ (v i) := rfl
  rw [h]
  refine ContDiffOn.sum fun i _ x hx ↦ ?_
  exact (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt

/-- Derivative of `logExpSum v` at `t > 0` for a nonempty vector `v`. -/
theorem hasDerivAt_logExpSum [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logExpSum v) (deriv (expSum v) t / expSum v t) t := by
  have h : logExpSum v = fun x ↦ Real.log (expSum v x) := rfl
  rw [h, deriv_expSum v ht]
  exact (hasDerivAt_expSum v ht).log (expSum_pos v ht).ne'

/-- Explicit formula for `deriv (logExpSum v) t` when `0 < t` and `v` is nonempty. -/
theorem deriv_logExpSum [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (logExpSum v) t = deriv (expSum v) t / expSum v t :=
  (hasDerivAt_logExpSum v ht).deriv

/-- `logExpSum v` is real-analytic (`ContDiffOn ℝ ⊤`) on `(0, ∞)` for a nonempty vector `v`. -/
theorem contDiffOn_logExpSum_Ioi [NeZero n] (v : Fin n → ℝ) :
    ContDiffOn ℝ ⊤ (logExpSum v) (Set.Ioi 0) := by
  have h : logExpSum v = fun x ↦ Real.log (expSum v x) := rfl
  rw [h]
  exact (contDiffOn_expSum_Ioi v).log fun x hx ↦ (expSum_pos v hx).ne'

/-- `u ↦ logExpSum v (Real.exp u)` is globally real-analytic (`ContDiff ℝ ⊤`) for a nonempty
vector `v`. -/
theorem contDiff_logExpSum_exp [NeZero n] (v : Fin n → ℝ) :
    ContDiff ℝ ⊤ (fun u ↦ logExpSum v (Real.exp u)) := by
  have h : (fun u ↦ logExpSum v (Real.exp u)) =
      fun u ↦ Real.log (∑ i : Fin n, Real.exp (u * v i)) := by
    ext u
    rw [logExpSum_def, expSum_exp]
  rw [h]
  refine ContDiff.log ?_ fun u ↦ (expSum_exp v u ▸ expSum_pos v (Real.exp_pos u)).ne'
  refine ContDiff.sum fun i _ ↦ ?_
  exact Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)

/-- The first-order higher ratio `higherRatio v 1 t` coincides with `ratioApprox v t` for `0 < t`
and a nonempty vector `v`. -/
theorem higherRatio_one [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    higherRatio v 1 t = ratioApprox v t := by
  rw [higherRatio_def, ratioApprox_def, iteratedDeriv_one, deriv_logExpSum v ht]
  simp [mul_div_assoc]

/-- Difference approximation rewritten as the base-`α` logarithm of the quotient
`expSum v (α * t) / expSum v t` for `0 < t`, `0 < α`, and nonempty `v`. -/
theorem diffApprox_eq_log_div [NeZero n] (v : Fin n → ℝ) {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    diffApprox v t α = Real.log (expSum v (α * t) / expSum v t) / Real.log α := by
  rw [diffApprox_def, logExpSum_def, logExpSum_def,
    Real.log_div (expSum_pos v (mul_pos hα ht)).ne' (expSum_pos v ht).ne']

/-- Evaluating `logApprox v` at `Real.exp u` for `u ≠ 0` gives `u⁻¹ * logExpSum v (Real.exp u)`. -/
theorem logApprox_exp (v : Fin n → ℝ) {u : ℝ} (hu : u ≠ 0) :
    logApprox v (Real.exp u) = u⁻¹ * logExpSum v (Real.exp u) := by
  rw [logApprox_def, Real.log_exp]
  field_simp [hu]

/-- For `1 < t`, `logApprox v t = (Real.log t)⁻¹ * logExpSum v t`. -/
theorem logApprox_eq_inv_mul_logExpSum (v : Fin n → ℝ) {t : ℝ} (ht : 1 < t) :
    logApprox v t = (Real.log t)⁻¹ * logExpSum v t := by
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  rw [logApprox_def]
  field_simp [hlog]

/-- Derivative of `u ↦ logExpSum v (Real.exp u)` equals `ratioApprox v (Real.exp u)` for nonempty
`v`. -/
theorem hasDerivAt_logExpSum_exp [NeZero n] (v : Fin n → ℝ) (u : ℝ) :
    HasDerivAt (fun x ↦ logExpSum v (Real.exp x)) (ratioApprox v (Real.exp u)) u := by
  have hcomp : HasDerivAt (fun x ↦ logExpSum v (Real.exp x))
      ((deriv (expSum v) (Real.exp u) / expSum v (Real.exp u)) * Real.exp u) u :=
    (hasDerivAt_logExpSum v (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u)
  convert hcomp using 1
  rw [ratioApprox_def]
  ring

/-- `ratioApprox v (Real.exp u)` equals the derivative of `x ↦ logExpSum v (Real.exp x)` at `u`
for a nonempty vector `v`. -/
theorem ratioApprox_exp_eq_deriv_logExpSum_exp [NeZero n] (v : Fin n → ℝ) (u : ℝ) :
    ratioApprox v (Real.exp u) = deriv (fun x ↦ logExpSum v (Real.exp x)) u :=
  (hasDerivAt_logExpSum_exp v u).deriv.symm

/-- For `0 < t` and nonempty `v`, `ratioApprox v t` equals the derivative of
`x ↦ logExpSum v (Real.exp x)` evaluated at `Real.log t`. -/
theorem ratioApprox_eq_deriv_logExpSum_exp [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    ratioApprox v t = deriv (fun x ↦ logExpSum v (Real.exp x)) (Real.log t) := by
  simpa [Real.exp_log ht] using ratioApprox_exp_eq_deriv_logExpSum_exp v (Real.log t)

/-- Evaluating `uDeriv v k` at `Real.exp u` removes the outer logarithm. -/
@[simp]
theorem uDeriv_exp (v : Fin n → ℝ) (k : ℕ) (u : ℝ) :
    uDeriv v k (Real.exp u) = iteratedDeriv k (fun x ↦ logExpSum v (Real.exp x)) u := by
  rw [uDeriv_def, Real.log_exp]

/-- For `0 < t` and nonempty `v`, `uDeriv v 1 t = ratioApprox v t`. -/
theorem uDeriv_one [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    uDeriv v 1 t = ratioApprox v t := by
  rw [uDeriv_def, iteratedDeriv_one, ← ratioApprox_eq_deriv_logExpSum_exp v ht]

/-- Expression of the `log t`-norm of a nonzero-entry vector in terms of `logApprox` of the
componentwise log-absolute value vector. -/
theorem pNorm_eq_exp_logApprox_log_abs [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 1 < t)
    (hv : ∀ i : Fin n, v i ≠ 0) :
    pNorm v (Real.log t) = Real.exp (logApprox (fun i ↦ Real.log |v i|) t) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hsum : ∑ i : Fin n, |v i| ^ (Real.log t) = expSum (fun i ↦ Real.log |v i|) t := by
    rw [expSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have habs : 0 < |v i| := abs_pos.mpr (hv i)
    rw [Real.rpow_def_of_pos habs, Real.rpow_def_of_pos ht0, mul_comm]
  rw [pNorm_def, hsum,
    Real.rpow_def_of_pos (expSum_pos (fun i ↦ Real.log |v i|) ht0),
    logApprox_def, logExpSum_def, mul_one_div]

/-- Expression of the `log t`-norm of a nonzero-entry vector in terms of `logExpSum` at
`Real.exp (Real.log t)`. -/
theorem pNorm_eq_exp_inv_mul_logExpSum_log_abs [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 1 < t)
    (hv : ∀ i : Fin n, v i ≠ 0) :
    pNorm v (Real.log t) =
      Real.exp ((Real.log t)⁻¹ * logExpSum (fun i ↦ Real.log |v i|) (Real.exp (Real.log t))) := by
  rw [pNorm_eq_exp_logApprox_log_abs v ht hv, Real.exp_log (zero_lt_one.trans ht),
    logApprox_eq_inv_mul_logExpSum _ ht]

/-- As `α → 1` (`α ≠ 1`), the difference approximation `diffApprox v t α` converges to
`ratioApprox v t` for every `0 < t` and nonempty vector `v`. -/
theorem tendsto_diffApprox_nhdsWithin_one [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun α ↦ diffApprox v t α) (𝓝[≠] 1) (𝓝 (ratioApprox v t)) := by
  have hf : HasDerivAt (fun α ↦ logExpSum v (α * t)) (ratioApprox v t) 1 := by
    have hmul : HasDerivAt (fun α : ℝ ↦ α * t) t 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const t
    have houter : HasDerivAt (logExpSum v) (deriv (expSum v) (1 * t) / expSum v (1 * t)) (1 * t) :=
      hasDerivAt_logExpSum v (by simpa using ht : 0 < (1 : ℝ) * t)
    have hcomp : HasDerivAt (logExpSum v ∘ fun α : ℝ ↦ α * t)
        ((deriv (expSum v) (1 * t) / expSum v (1 * t)) * t) 1 :=
      houter.comp 1 hmul
    change HasDerivAt (fun α ↦ logExpSum v (α * t))
      ((deriv (expSum v) (1 * t) / expSum v (1 * t)) * t) 1 at hcomp
    convert hcomp using 1
    rw [one_mul, ratioApprox_def]
    ring
  have hg : HasDerivAt Real.log 1 1 := by
    simpa using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
  have hdiv : Tendsto (fun α ↦ slope (fun x ↦ logExpSum v (x * t)) 1 α / slope Real.log 1 α)
      (𝓝[≠] 1) (𝓝 (ratioApprox v t / 1)) :=
    hf.tendsto_slope.div hg.tendsto_slope one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  simp only [slope_def_field, one_mul, Real.log_one, sub_zero, diffApprox_def]
  rw [div_div_div_cancel_right₀ hsub]

end SmoothnessAndPropositions

/-! ### Exact error representations and asymptotic limits -/

section ErrorRepresentationsAndLimits

variable {n : ℕ} [NeZero n]

private lemma filter_ne_vecMax_eq_lt (v : Fin n → ℝ) :
    (Finset.univ.filter fun i ↦ ¬ v i = vecMax v) =
      Finset.univ.filter fun i ↦ v i < vecMax v := by
  ext i
  simp [lt_iff_le_and_ne, le_vecMax v i]

/-- Factored form of `expSum v t` separating the maximizing coordinates from those strictly below
`vecMax v`. -/
theorem expSum_eq_rpow_mul_filter (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    expSum v t = t ^ vecMax v * ((maxMult v : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v)) := by
  rw [expSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ v i = vecMax v),
    filter_ne_vecMax_eq_lt v]
  have hmax : ∑ i ∈ Finset.univ.filter (fun i ↦ v i = vecMax v), t ^ (v i) =
      t ^ vecMax v * (maxMult v : ℝ) := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ v i = vecMax v), t ^ (v i) =
        ∑ _i ∈ Finset.univ.filter (fun i ↦ v i = vecMax v), t ^ vecMax v :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, maxMult_def, mult_def, mul_comm]
  have hlt : ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i) =
      t ^ vecMax v * ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_add ht, add_sub_cancel]
  rw [hmax, hlt, ← mul_add]

/-- Factored form of `expSum v t` grouped over `distinctVals v` with normalized weights
`mult v w / maxMult v` and negative gap exponents `-(vecMax v - w)`. -/
theorem expSum_eq_rpow_mul_distinctVals (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    expSum v t = (maxMult v : ℝ) * t ^ vecMax v *
      ∑ w ∈ distinctVals v, ((mult v w : ℝ) / (maxMult v : ℝ)) * t ^ (-(vecMax v - w)) := by
  rw [expSum_def, sum_eq_sum_distinctVals v (fun w ↦ t ^ w), Finset.mul_sum]
  have hμ : (maxMult v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (maxMult_pos v).ne'
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  calc (mult v w : ℝ) * t ^ w
      = (maxMult v : ℝ) * ((mult v w : ℝ) / (maxMult v : ℝ)) *
          (t ^ vecMax v * t ^ (-(vecMax v - w))) := by
        rw [mul_div_cancel₀ _ hμ, ← Real.rpow_add ht]
        ring_nf
    _ = (maxMult v : ℝ) * t ^ vecMax v *
          (((mult v w : ℝ) / (maxMult v : ℝ)) * t ^ (-(vecMax v - w))) := by ring

/-- Exact error identity for `logApprox v t - vecMax v` when `0 < t` and `t ≠ 1`. -/
theorem logApprox_sub_vecMax_eq (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    logApprox v t - vecMax v =
      Real.log ((maxMult v : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v)) / Real.log t := by
  have hSpos : 0 < (maxMult v : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) := by
    have h1 : (0 : ℝ) < (maxMult v : ℝ) := Nat.cast_pos.mpr (maxMult_pos v)
    have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) :=
      Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos ht _).le
    linarith
  have hlogt : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht ht1
  rw [logApprox_def, logExpSum_def, expSum_eq_rpow_mul_filter v ht,
    Real.log_mul (Real.rpow_pos_of_pos ht _).ne' hSpos.ne', Real.log_rpow ht]
  field_simp [hlogt]
  ring

/-- For `1 < t`, `logApprox v t` overestimates `vecMax v`. -/
theorem vecMax_le_logApprox (v : Fin n → ℝ) {t : ℝ} (ht : 1 < t) :
    vecMax v ≤ logApprox v t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hdiff := logApprox_sub_vecMax_eq v ht0 ht.ne'
  have h1 : (1 : ℝ) ≤ (maxMult v : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) := by
    have hμ : (1 : ℝ) ≤ (maxMult v : ℝ) := by exact_mod_cast maxMult_pos v
    have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) :=
      Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos ht0 _).le
    linarith
  have hnonneg : 0 ≤ logApprox v t - vecMax v := by
    rw [hdiff]
    exact div_nonneg (Real.log_nonneg h1) (Real.log_pos ht).le
  linarith

/-- Exact error identity for `vecMax v - ratioApprox v t` when `0 < t`. -/
theorem vecMax_sub_ratioApprox_eq (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    vecMax v - ratioApprox v t =
      (∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
          (vecMax v - v i) * t ^ (v i - vecMax v)) /
        ((maxMult v : ℝ) +
          ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v)) := by
  have hFpos : 0 < expSum v t := expSum_pos v ht
  have hnum : vecMax v * expSum v t - ∑ i : Fin n, v i * t ^ (v i) =
      t ^ vecMax v * ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
        (vecMax v - v i) * t ^ (v i - vecMax v) := by
    rw [expSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ v i = vecMax v),
      filter_ne_vecMax_eq_lt v]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ v i = vecMax v),
        (vecMax v * t ^ (v i) - v i * t ^ (v i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, sub_self]
    rw [hzero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc vecMax v * t ^ (v i) - v i * t ^ (v i)
        = (vecMax v - v i) * t ^ (v i) := by ring
      _ = (vecMax v - v i) * (t ^ vecMax v * t ^ (v i - vecMax v)) := by
          rw [← Real.rpow_add ht, add_sub_cancel]
      _ = t ^ vecMax v * ((vecMax v - v i) * t ^ (v i - vecMax v)) := by ring
  rw [ratioApprox_eq_sum_div v ht, ← expSum_def, sub_div' hFpos.ne', hnum,
    expSum_eq_rpow_mul_filter v ht, mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht _).ne']

/-- For `0 < t`, `ratioApprox v t` underestimates `vecMax v`. -/
theorem ratioApprox_le_vecMax (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    ratioApprox v t ≤ vecMax v := by
  have hdiff := vecMax_sub_ratioApprox_eq v ht
  have hnum : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
      (vecMax v - v i) * t ^ (v i - vecMax v) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hlt : v i < vecMax v := (Finset.mem_filter.mp hi).2
    exact mul_nonneg (sub_nonneg.mpr hlt.le) (Real.rpow_pos_of_pos ht _).le
  have hden : 0 < (maxMult v : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) := by
    have h1 : (0 : ℝ) < (maxMult v : ℝ) := Nat.cast_pos.mpr (maxMult_pos v)
    have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) :=
      Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos ht _).le
    linarith
  have hnonneg : 0 ≤ vecMax v - ratioApprox v t := by
    rw [hdiff]
    exact div_nonneg hnum hden.le
  linarith

/-- Exact error identity for `vecMax v - diffApprox v t α` when `0 < t`, `0 < α`, and `α ≠ 1`. -/
theorem vecMax_sub_diffApprox_eq (v : Fin n → ℝ) {t α : ℝ} (ht : 0 < t) (hα : 0 < α)
    (hα1 : α ≠ 1) :
    vecMax v - diffApprox v t α =
      Real.log (1 +
        (∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
            t ^ (v i - vecMax v) * (1 - α ^ (v i - vecMax v))) /
          ((maxMult v : ℝ) +
            ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
              (α * t) ^ (v i - vecMax v))) / Real.log α := by
  set s := Finset.univ.filter (fun i ↦ v i < vecMax v)
  set A := (maxMult v : ℝ) + ∑ i ∈ s, t ^ (v i - vecMax v)
  set B := (maxMult v : ℝ) + ∑ i ∈ s, (α * t) ^ (v i - vecMax v)
  have hαt : 0 < α * t := mul_pos hα ht
  have hApos : 0 < A := by
    have h1 : (0 : ℝ) < (maxMult v : ℝ) := Nat.cast_pos.mpr (maxMult_pos v)
    have h2 : 0 ≤ ∑ i ∈ s, t ^ (v i - vecMax v) :=
      Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos ht _).le
    linarith
  have hBpos : 0 < B := by
    have h1 : (0 : ℝ) < (maxMult v : ℝ) := Nat.cast_pos.mpr (maxMult_pos v)
    have h2 : 0 ≤ ∑ i ∈ s, (α * t) ^ (v i - vecMax v) :=
      Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hαt _).le
    linarith
  have hlogα : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα hα1
  have hquot : expSum v (α * t) / expSum v t = α ^ vecMax v * (B / A) := by
    rw [expSum_eq_rpow_mul_filter v hαt, expSum_eq_rpow_mul_filter v ht,
      Real.mul_rpow hα.le ht.le]
    have htM : t ^ vecMax v ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    change (α ^ vecMax v * t ^ vecMax v * B) / (t ^ vecMax v * A) = α ^ vecMax v * (B / A)
    field_simp [htM, hApos.ne']
  have hAB : A / B = 1 + (∑ i ∈ s, t ^ (v i - vecMax v) * (1 - α ^ (v i - vecMax v))) / B := by
    have hsub : A - B = ∑ i ∈ s, t ^ (v i - vecMax v) * (1 - α ^ (v i - vecMax v)) := by
      simp only [A, B, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.mul_rpow hα.le ht.le]
      ring
    rw [← hsub]
    field_simp [hBpos.ne']
    ring
  rw [diffApprox_eq_log_div v ht hα, hquot,
    Real.log_mul (Real.rpow_pos_of_pos hα _).ne' (div_pos hBpos hApos).ne',
    Real.log_rpow hα, ← hAB]
  have hlogBA : Real.log (B / A) = -Real.log (A / B) := by
    rw [Real.log_div hBpos.ne' hApos.ne', Real.log_div hApos.ne' hBpos.ne']
    ring
  rw [hlogBA]
  field_simp [hlogα]
  ring

/-- For `0 < t` and `1 < α`, `diffApprox v t α` underestimates `vecMax v`. -/
theorem diffApprox_le_vecMax (v : Fin n → ℝ) {t α : ℝ} (ht : 0 < t) (hα : 1 < α) :
    diffApprox v t α ≤ vecMax v := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hdiff := vecMax_sub_diffApprox_eq v ht hα0 hα.ne'
  have hnum : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
      t ^ (v i - vecMax v) * (1 - α ^ (v i - vecMax v)) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hlt : v i < vecMax v := (Finset.mem_filter.mp hi).2
    have hle1 : α ^ (v i - vecMax v) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hα.le (sub_nonpos.mpr hlt.le)
    exact mul_nonneg (Real.rpow_pos_of_pos ht _).le (sub_nonneg.mpr hle1)
  have hden : 0 < (maxMult v : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), (α * t) ^ (v i - vecMax v) := by
    have h1 : (0 : ℝ) < (maxMult v : ℝ) := Nat.cast_pos.mpr (maxMult_pos v)
    have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
        (α * t) ^ (v i - vecMax v) :=
      Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (mul_pos hα0 ht) _).le
    linarith
  have hnonneg : 0 ≤ vecMax v - diffApprox v t α := by
    rw [hdiff]
    refine div_nonneg (Real.log_nonneg ?_) (Real.log_pos hα).le
    linarith [div_nonneg hnum hden.le]
  linarith

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous (fun x : X ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x : X ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Integral representation of the error `vecMax v - diffApprox v t α` as the average of
`vecMax v - ratioApprox v (Real.exp u)` over `[Real.log t, Real.log (α * t)]`. -/
theorem vecMax_sub_diffApprox_eq_integral (v : Fin n → ℝ) {t α : ℝ} (ht : 0 < t) (hα : 1 < α) :
    vecMax v - diffApprox v t α =
      (Real.log α)⁻¹ *
        ∫ u in Real.log t..Real.log (α * t), (vecMax v - ratioApprox v (Real.exp u)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hlogα : Real.log α ≠ 0 := (Real.log_pos hα).ne'
  let F : ℝ → ℝ := fun u ↦ vecMax v * u - logExpSum v (Real.exp u)
  have hderiv : ∀ u ∈ Set.uIcc (Real.log t) (Real.log (α * t)),
      HasDerivAt F (vecMax v - ratioApprox v (Real.exp u)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ ↦ vecMax v * x) (vecMax v) u := by
      simpa using (hasDerivAt_id u).const_mul (vecMax v)
    exact hlin.sub (hasDerivAt_logExpSum_exp v u)
  have hcont : Continuous (fun u ↦ vecMax v - ratioApprox v (Real.exp u)) := by
    have hratio : (fun u ↦ ratioApprox v (Real.exp u)) =
        fun u ↦ (∑ i : Fin n, v i * Real.exp (u * v i)) /
          (∑ i : Fin n, Real.exp (u * v i)) := by
      ext u
      rw [ratioApprox_eq_sum_div v (Real.exp_pos u)]
      simp only [Real.exp_mul]
    rw [show (fun u ↦ vecMax v - ratioApprox v (Real.exp u)) =
        fun u ↦ vecMax v - (∑ i : Fin n, v i * Real.exp (u * v i)) /
          (∑ i : Fin n, Real.exp (u * v i)) by
      ext u; exact congrArg (vecMax v - ·) (congrFun hratio u)]
    refine continuous_const.sub (Continuous.div ?_ ?_ fun u ↦ ?_)
    · exact continuous_finset_sum_real _ fun i _ ↦
        continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    · exact continuous_finset_sum_real _ fun i _ ↦
        Real.continuous_exp.comp (continuous_id.mul continuous_const)
    · exact (expSum_exp v u ▸ expSum_pos v (Real.exp_pos u)).ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable _ _)
  rw [hint]
  simp only [F, Real.log_mul hα0.ne' ht.ne', diffApprox_def]
  have hexp : Real.exp (Real.log α + Real.log t) = α * t := by
    rw [Real.exp_add, Real.exp_log hα0, Real.exp_log ht]
  rw [hexp, Real.exp_log ht]
  field_simp [hlogα]
  ring

/-- As `t → ∞`, `logApprox v t` converges to `vecMax v`. -/
theorem tendsto_logApprox_atTop (v : Fin n → ℝ) :
    Tendsto (logApprox v) atTop (𝓝 (vecMax v)) := by
  have hupper : Tendsto (fun t : ℝ ↦ vecMax v + Real.log n / Real.log t)
      atTop (𝓝 (vecMax v)) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.log n / Real.log t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact vecMax_le_logApprox v ht
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hle : expSum v t ≤ (n : ℝ) * t ^ vecMax v := by
      rw [expSum_def]
      calc ∑ i : Fin n, t ^ (v i)
          ≤ ∑ _i : Fin n, t ^ vecMax v :=
            Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow_of_exponent_le ht.le (le_vecMax v i)
        _ = (n : ℝ) * t ^ vecMax v := by simp
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hlog : logExpSum v t ≤ Real.log n + vecMax v * Real.log t := by
      rw [logExpSum_def, ← Real.log_rpow ht0,
        ← Real.log_mul hn.ne' (Real.rpow_pos_of_pos ht0 _).ne']
      exact Real.log_le_log (expSum_pos v ht0) hle
    have hlogt : 0 < Real.log t := Real.log_pos ht
    calc logApprox v t = logExpSum v t / Real.log t := rfl
      _ ≤ (Real.log n + vecMax v * Real.log t) / Real.log t :=
          div_le_div_of_nonneg_right hlog hlogt.le
      _ = vecMax v + Real.log n / Real.log t := by field_simp [hlogt.ne']; ring

/-- As `t → ∞`, `ratioApprox v t` converges to `vecMax v`. -/
theorem tendsto_ratioApprox_atTop (v : Fin n → ℝ) :
    Tendsto (ratioApprox v) atTop (𝓝 (vecMax v)) := by
  set s := Finset.univ.filter (fun i ↦ v i < vecMax v)
  have hterm : ∀ i ∈ s, Tendsto (fun t : ℝ ↦ t ^ (v i - vecMax v)) atTop (𝓝 0) := by
    intro i hi
    have hpos : 0 < vecMax v - v i := sub_pos.mpr (Finset.mem_filter.mp hi).2
    simpa [neg_sub] using tendsto_rpow_neg_atTop hpos
  have hnum : Tendsto (fun t : ℝ ↦
      ∑ i ∈ s, (vecMax v - v i) * t ^ (v i - vecMax v)) atTop (𝓝 0) := by
    have h := tendsto_finset_sum_real s fun i hi ↦
      (tendsto_const_nhds (x := vecMax v - v i)).mul (hterm i hi)
    simpa using h
  have hden : Tendsto (fun t : ℝ ↦ (maxMult v : ℝ) + ∑ i ∈ s, t ^ (v i - vecMax v))
      atTop (𝓝 (maxMult v : ℝ)) := by
    have hsum : Tendsto (fun t : ℝ ↦ ∑ i ∈ s, t ^ (v i - vecMax v)) atTop (𝓝 0) := by
      simpa using tendsto_finset_sum_real s hterm
    simpa using (tendsto_const_nhds (x := (maxMult v : ℝ))).add hsum
  have hμ : (maxMult v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (maxMult_pos v).ne'
  have hdiff : Tendsto (fun t : ℝ ↦ vecMax v - ratioApprox v t) atTop (𝓝 0) := by
    have hquot : Tendsto (fun t : ℝ ↦
        (∑ i ∈ s, (vecMax v - v i) * t ^ (v i - vecMax v)) /
          ((maxMult v : ℝ) + ∑ i ∈ s, t ^ (v i - vecMax v))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun t : ℝ ↦
          (∑ i ∈ s, (vecMax v - v i) * t ^ (v i - vecMax v)) /
            ((maxMult v : ℝ) + ∑ i ∈ s, t ^ (v i - vecMax v)))
          atTop (𝓝 (0 / (maxMult v : ℝ))) := hnum.div hden hμ
      simpa using hdiv
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (vecMax_sub_ratioApprox_eq v ht).symm
  have hsub := (tendsto_const_nhds (x := vecMax v)).sub hdiff
  simpa using hsub

/-- For a vector with nonnegative entries, `pNorm v p` converges to `vecMax v` as `p → ∞`. -/
theorem tendsto_pNorm_atTop (v : Fin n → ℝ) (hv : ∀ i : Fin n, 0 ≤ v i) :
    Tendsto (pNorm v) atTop (𝓝 (vecMax v)) := by
  have hMnonneg : 0 ≤ vecMax v := by
    obtain ⟨i, hi⟩ := exists_eq_vecMax v
    exact hi ▸ hv i
  rcases eq_or_lt_of_le hMnonneg with hM0 | hMpos
  · have hv0 : ∀ i : Fin n, v i = 0 := fun i ↦
      le_antisymm ((le_vecMax v i).trans hM0.symm.le) (hv i)
    rw [← hM0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have h1p : (1 : ℝ) / p ≠ 0 := (one_div_pos.mpr hp).ne'
    simp only [pNorm_def, hv0, abs_zero, Real.zero_rpow hp.ne', Finset.sum_const_zero]
    exact (Real.zero_rpow h1p).symm
  · have hupper : Tendsto (fun p : ℝ ↦ (n : ℝ) ^ (1 / p) * vecMax v)
        atTop (𝓝 (vecMax v)) := by
      have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have h1p : Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hpow : Tendsto (fun p : ℝ ↦ (n : ℝ) ^ (1 / p)) atTop (𝓝 1) := by
        have hcont : ContinuousAt (fun x : ℝ ↦ (n : ℝ) ^ x) 0 :=
          (Real.continuousAt_const_rpow hn.ne')
        have hcomp : Tendsto (fun p : ℝ ↦ (n : ℝ) ^ (1 / p)) atTop (𝓝 ((n : ℝ) ^ (0 : ℝ))) :=
          hcont.tendsto.comp h1p
        simpa [Real.rpow_zero] using hcomp
      simpa using hpow.mul tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      obtain ⟨i0, hi0⟩ := exists_eq_vecMax v
      have hsingle : vecMax v ^ p ≤ ∑ i : Fin n, |v i| ^ p := by
        have hterm : |v i0| ^ p = vecMax v ^ p := by rw [hi0, abs_of_pos hMpos]
        rw [← hterm]
        exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
          (Finset.mem_univ i0)
      calc vecMax v = (vecMax v ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul hMpos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
        _ ≤ pNorm v p := by
            rw [pNorm_def]
            exact Real.rpow_le_rpow (Real.rpow_nonneg hMpos.le p) hsingle
              (one_div_pos.mpr hp).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      have hsum : ∑ i : Fin n, |v i| ^ p ≤ (n : ℝ) * vecMax v ^ p := by
        calc ∑ i : Fin n, |v i| ^ p
            ≤ ∑ _i : Fin n, vecMax v ^ p :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [abs_of_nonneg (hv i)]
                exact Real.rpow_le_rpow (hv i) (le_vecMax v i) hp.le
          _ = (n : ℝ) * vecMax v ^ p := by simp
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      calc pNorm v p ≤ ((n : ℝ) * vecMax v ^ p) ^ (1 / p) := by
            rw [pNorm_def]
            exact Real.rpow_le_rpow
              (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
              hsum (one_div_pos.mpr hp).le
        _ = (n : ℝ) ^ (1 / p) * (vecMax v ^ p) ^ (1 / p) :=
            Real.mul_rpow hn (Real.rpow_nonneg hMpos.le p)
        _ = (n : ℝ) ^ (1 / p) * vecMax v := by
            rw [← Real.rpow_mul hMpos.le, mul_one_div_cancel hp.ne', Real.rpow_one]

end ErrorRepresentationsAndLimits

/-! ### Concrete running example -/

section ConcreteExample

/-- The 10-entry real vector `![7, 7, -1, 0, 1, 1, 2.5, 2.5, 7, 7]` illustrating the vector
statistics notation. -/
def ex21Vec : Fin 10 → ℝ :=
  ![7, 7, -1, 0, 1, 1, 2.5, 2.5, 7, 7]

/-- The maximum entry of `ex21Vec` is `7`. -/
theorem ex21Vec_vecMax : vecMax ex21Vec = 7 := by
  apply le_antisymm
  · rw [vecMax_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> norm_num [ex21Vec]
  · calc (7 : ℝ) = ex21Vec 0 := by norm_num [ex21Vec]
      _ ≤ vecMax ex21Vec := le_vecMax ex21Vec 0

/-- The set of distinct values of `ex21Vec` is `{7, 2.5, 1, 0, -1}`. -/
theorem ex21Vec_distinctVals : distinctVals ex21Vec = {7, 2.5, 1, 0, -1} := by
  ext x
  simp only [mem_distinctVals_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [ex21Vec]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num [ex21Vec]⟩
    · exact ⟨6, by norm_num [ex21Vec]⟩
    · exact ⟨4, by norm_num [ex21Vec]⟩
    · exact ⟨3, by norm_num [ex21Vec]⟩
    · exact ⟨2, by norm_num [ex21Vec]⟩

/-- The number of distinct entries of `ex21Vec` is `5`. -/
theorem ex21Vec_numDistinct : numDistinct ex21Vec = 5 := by
  rw [numDistinct_def, ex21Vec_distinctVals]
  norm_num

private lemma ex21Vec_mult_eq (c : ℝ) :
    mult ex21Vec c =
      ∑ i : Fin 10, if ex21Vec i = c then 1 else 0 := by
  rw [mult_def, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The multiplicity of `7` in `ex21Vec` is `4`. -/
theorem ex21Vec_mult_seven : mult ex21Vec 7 = 4 := by
  rw [ex21Vec_mult_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ex21Vec, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

/-- The multiplicity of `2.5` in `ex21Vec` is `2`. -/
theorem ex21Vec_mult_two_point_five : mult ex21Vec 2.5 = 2 := by
  rw [ex21Vec_mult_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ex21Vec, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

/-- The multiplicity of `1` in `ex21Vec` is `2`. -/
theorem ex21Vec_mult_one : mult ex21Vec 1 = 2 := by
  rw [ex21Vec_mult_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ex21Vec, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

/-- The multiplicity of `0` in `ex21Vec` is `1`. -/
theorem ex21Vec_mult_zero : mult ex21Vec 0 = 1 := by
  rw [ex21Vec_mult_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ex21Vec, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

/-- The multiplicity of `-1` in `ex21Vec` is `1`. -/
theorem ex21Vec_mult_neg_one : mult ex21Vec (-1) = 1 := by
  rw [ex21Vec_mult_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ex21Vec, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

/-- The strictly decreasing list of distinct entries of `ex21Vec` is `[7, 2.5, 1, 0, -1]`. -/
theorem ex21Vec_sortedDistinct : sortedDistinct ex21Vec = [7, 2.5, 1, 0, -1] := by
  have hnodup : ([7, 2.5, 1, 0, -1] : List ℝ).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    norm_num
  have hge : ([7, 2.5, 1, 0, -1] : List ℝ).Pairwise (· ≥ ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    norm_num
  have hperm : List.Perm (sortedDistinct ex21Vec) [7, 2.5, 1, 0, -1] := by
    rw [sortedDistinct_def, List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup]
    intro x
    simp only [Finset.mem_sort, ex21Vec_distinctVals, Finset.mem_insert, Finset.mem_singleton,
      List.mem_cons, List.not_mem_nil, or_false]
  rw [sortedDistinct_def]
  exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _) hge

/-- The gap list of `ex21Vec` is `[0, 4.5, 6, 7, 8]`. -/
theorem ex21Vec_gaps : gaps ex21Vec = [0, 4.5, 6, 7, 8] := by
  rw [gaps_def, ex21Vec_sortedDistinct, ex21Vec_vecMax]
  norm_num

end ConcreteExample

end Papers.arxiv_2306_11506
