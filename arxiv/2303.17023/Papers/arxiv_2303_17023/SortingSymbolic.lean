module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Experimenting with Standard Young Tableaux", arXiv:2303.17023,
   https://arxiv.org/abs/2303.17023v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.SkewDecomposition
public import PaperLib.Combinatorics.Young.SkewReflection
public import Papers.arxiv_2303_17023.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symbolic First-Row Sorting Probabilities and Minimal Sorting Champions

This module formalizes the sections *"Computing the Sorting Probabilities for symbolic shape and
any two cells where one of them is at the first row"* and *"How Does Maple find The Symbolic
Sorting Probabilities?"* of Ekhad–Zeilberger, *Experimenting with Standard Young Tableaux*
(`arXiv:2303.17023v1`, `main.tex`, lines 359–401):

1. **Cell-poset monotonicity and comparable cells** (`sortingGtCount_mono`, `sortingProb_mono`,
   `sortingProb_eq_one_of_gt`, `abs_sortingProb_eq_one_of_comparable`,
   `sortingProb_firstRow_of_col_le`): monotonicity of pairwise comparison counts and sorting
   probabilities under the coordinatewise order on cells of a Young diagram, together with the
   sorting probabilities $\pm 1$ on comparable cell pairs.
2. **Subdiagram corner decomposition and first-row occupancy expansion**
   (`sortingGtCount_eq_orderComparisonCount`, `sortingGtCount_eq_sum_subdiagrams`,
   `sortingProb_eq_two_mul_sum_subdiagrams_sub_one`, `isCorner_firstRow_iff`,
   `sortingGtCount_firstRow_eq_sum_Icc`, `sortingProb_firstRow_eq_sum_Icc`): expresses
   $\Pr(T_{c_1} > T_{c_2})$ and $\mathrm{SP}(\mu, c_1, c_2) = 2\Pr(T_{c_1} > T_{c_2}) - 1$ via sums
   of $f^{\nu \setminus \{c_1\}} f^{\mu / \nu} / f^\mu$ over corner-filtered subdiagrams
   $\nu \le \mu$, and refines this for a first-row cell $c_1 = (0, j)$ into a double sum over
   legal occupants $r \in [j + 1, k j + 1]$.
3. **Closed-form symbolic sorting probability on $(n, n, n)$**
   (`sortingProb_rectThree_cell13_cell22`): proves that for every $n \ge 3$, the sorting
   probability between $[1, 3]$ (`(0, 2)`) and $[2, 2]$ (`(1, 1)`) in `YoungDiagram.rectangle 3 n`
   is
   $$-\frac{(17n - 4)(n - 3)}{3(3n - 1)(3n - 4)}.$$
4. **Exact minimal sorting probability and unique champion on $(10, 4, 3)$**
   (`shapeTenFourThree`, `shapeTenFourThree_card_and_pairs`,
   `sortingProb_tenFourThree_cell15_cell31`, `minAbsSortingProb_tenFourThree`,
   `minAbsSortingProb_tenFourThree_achievers`, `minAbsSortingProb_tenFourThree_ne_erratum`): proves
   that `shapeTenFourThree` has $17$ cells, $272 = 2 \binom{17}{2}$ ordered pairs of distinct
   cells, $f^{(10,4,3)} = 129948$, $\mathrm{SP}((10,4,3), (0,4), (2,0)) = -1/273$, minimal absolute
   sorting probability $1/273$, and unique achieving pair $\{(0, 4), (2, 0)\}$ (1-based
   $\{[1, 5], [3, 1]\}$).

## Main declarations

* `Papers.arxiv_2303_17023.sortingGtCount_mono`, `Papers.arxiv_2303_17023.sortingProb_mono`,
  `Papers.arxiv_2303_17023.sortingProb_eq_one_of_gt`,
  `Papers.arxiv_2303_17023.abs_sortingProb_eq_one_of_comparable`,
  `Papers.arxiv_2303_17023.sortingProb_firstRow_of_col_le`.
* `Papers.arxiv_2303_17023.sortingGtCount_eq_orderComparisonCount`,
  `Papers.arxiv_2303_17023.sortingGtCount_eq_sum_subdiagrams`,
  `Papers.arxiv_2303_17023.sortingProb_eq_two_mul_sum_subdiagrams_sub_one`,
  `Papers.arxiv_2303_17023.isCorner_firstRow_iff`,
  `Papers.arxiv_2303_17023.sortingGtCount_firstRow_eq_sum_Icc`,
  `Papers.arxiv_2303_17023.sortingProb_firstRow_eq_sum_Icc`,
  `Papers.arxiv_2303_17023.firstRow_corner_rowLen_one_witness`.
* `Papers.arxiv_2303_17023.sortingProb_rectThree_cell13_cell22`.
* `Papers.arxiv_2303_17023.shapeTenFourThree`,
  `Papers.arxiv_2303_17023.shapeTenFourThree_card_and_pairs`,
  `Papers.arxiv_2303_17023.sortingProb_tenFourThree_cell15_cell31`,
  `Papers.arxiv_2303_17023.minAbsSortingProb_tenFourThree`,
  `Papers.arxiv_2303_17023.minAbsSortingProb_tenFourThree_achievers`,
  `Papers.arxiv_2303_17023.minAbsSortingProb_tenFourThree_ne_erratum`.

## Source correspondence

* Source: `main.tex` (`arXiv:2303.17023v1`), lines 359–401.
* Numeric procedure `MinPr([10, 4, 3])` and champion pair `[[1, 5], [3, 1]]`: lines 363–374.
* Triviality `-1` when the lower cell is not strictly to the left of `[1, j]`: lines 376–378.
* Symbolic procedure `PrS([n, n, n], 3, [2, 2])`: lines 379–385.
* Subdiagram corner expansion for first-row sorting probabilities: lines 390–400.

## Formalization Notes

* In `main.tex` line 371, the Maple output for `MinPr([10,4,3])` is
  reported accurately as `1/273, {[[1, 5], [3, 1]]}`, whereas the explanatory prose on line 373
  transposes digits and writes $\frac{1}{127}$. Theorem `minAbsSortingProb_tenFourThree` proves
  that the exact minimum is $\frac{1}{273}$, and `minAbsSortingProb_tenFourThree_ne_erratum`
  records $\delta((10, 4, 3)) \ne \frac{1}{127}$.
* In `main.tex` lines 393–395, the corner condition that $c_1 =
  [1, j]$ is a corner of a size-$r$ subdiagram $\nu$ containing $c_2 = [m_1, m_2]$ is restated as
  $\nu_1 = j$ and $m_2 \le \nu_{m_1}$. In general, $[1, j]$ is a corner of $\nu$ if and only if
  $\nu_1 = j$ **and** $\nu_2 \le j - 1$ (`isCorner_firstRow_iff`). While $\nu_2 \le j - 1$ holds
  automatically on two-row shapes when $|\nu| \le 2j - 1$, it is non-redundant for shapes with at
  least three rows (for example $\nu = (2, 2, 0) \subseteq (3, 3, 3)$ at $c_1 = [1, 2]$, $r = 4$;
  see `firstRow_corner_rowLen_one_witness`).
-/

public section

namespace Papers.arxiv_2303_17023

open scoped BigOperators Nat
open TauCeti

/-! ### 1. Cell-Poset Monotonicity and Comparable Cells -/

/-- Weak monotonicity of `occupant` with respect to the coordinatewise order `c₁ ≤ c₂` on cells of
`μ`. -/
theorem occupant_le_of_le {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {c₁ c₂ : ℕ × ℕ} (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) (hle : c₁ ≤ c₂) :
    occupant T c₁ h₁ ≤ occupant T c₂ h₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (occupant_lt_of_lt T h₁ h₂ hlt).le

/-- **Cell-poset monotonicity of `sortingGtCount`**: moving `c₁` weakly down-right to `c₁' ∈ μ`
and `c₂` weakly up-left to `c₂'` weakly increases the number of standard Young tableaux with
`T_{c₁} > T_{c₂}`. -/
theorem sortingGtCount_mono {μ : YoungDiagram} {c₁ c₁' c₂ c₂' : ℕ × ℕ}
    (h₁' : c₁' ∈ μ) (h₂ : c₂ ∈ μ) (hc₁ : c₁ ≤ c₁') (hc₂ : c₂' ≤ c₂) :
    sortingGtCount μ c₁ c₂ ≤ sortingGtCount μ c₁' c₂' := by
  have h₁ : c₁ ∈ μ := μ.isLowerSet hc₁ h₁'
  have h₂' : c₂' ∈ μ := μ.isLowerSet hc₂ h₂
  rw [sortingGtCount_of_mem h₁ h₂, sortingGtCount_of_mem h₁' h₂']
  refine Finset.card_le_card fun T hT ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
  exact (occupant_le_of_le T h₂' h₂ hc₂).trans_lt (hT.trans_le (occupant_le_of_le T h₁ h₁' hc₁))

/-- **Cell-poset monotonicity of `sortingProb`**: if `c₁ ≤ c₁' ∈ μ` and `c₂' ≤ c₂ ∈ μ`, then
`sortingProb μ c₁ c₂ ≤ sortingProb μ c₁' c₂'`. -/
theorem sortingProb_mono {μ : YoungDiagram} {c₁ c₁' c₂ c₂' : ℕ × ℕ}
    (h₁' : c₁' ∈ μ) (h₂ : c₂ ∈ μ) (hc₁ : c₁ ≤ c₁') (hc₂ : c₂' ≤ c₂) :
    sortingProb μ c₁ c₂ ≤ sortingProb μ c₁' c₂' := by
  have hfwd : (sortingGtCount μ c₁ c₂ : ℚ) ≤ (sortingGtCount μ c₁' c₂' : ℚ) := by
    exact_mod_cast sortingGtCount_mono h₁' h₂ hc₁ hc₂
  have hrev : (sortingGtCount μ c₂' c₁' : ℚ) ≤ (sortingGtCount μ c₂ c₁ : ℚ) := by
    exact_mod_cast sortingGtCount_mono h₂ h₁' hc₂ hc₁
  rw [sortingProb_def, sortingProb_def]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- If `c₂ < c₁` in the Young diagram cell order and `c₁ ∈ μ`, then `T_{c₂} < T_{c₁}` in every
standard tableau and `sortingProb μ c₁ c₂ = 1`. -/
theorem sortingProb_eq_one_of_gt {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ μ) (hlt : c₂ < c₁) :
    sortingProb μ c₁ c₂ = 1 := by
  have h₂ : c₂ ∈ μ := μ.isLowerSet hlt.le h₁
  have hswap := sortingProb_swap μ c₂ c₁
  rw [sortingProb_of_lt h₂ h₁ hlt] at hswap
  linarith

/-- Any two distinct comparable cells `c₁, c₂ ∈ μ` (`c₁ ≤ c₂` or `c₂ ≤ c₁`) have
`|sortingProb μ c₁ c₂| = 1`. -/
theorem abs_sortingProb_eq_one_of_comparable {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) (hne : c₁ ≠ c₂) (hcomp : c₁ ≤ c₂ ∨ c₂ ≤ c₁) :
    |sortingProb μ c₁ c₂| = 1 := by
  rcases hcomp with hle | hge
  · rw [sortingProb_of_lt h₁ h₂ (lt_of_le_of_ne hle hne)]; norm_num
  · rw [sortingProb_eq_one_of_gt h₁ (lt_of_le_of_ne hge hne.symm)]; norm_num

/-- A cell `(0, j)` in the first row compared against any cell `(i, c) ∈ μ` in a strictly lower row
(`1 ≤ i`) that is not strictly to its left (`j ≤ c`) has sorting probability `-1`
(`main.tex` line 377). -/
theorem sortingProb_firstRow_of_col_le {μ : YoungDiagram} {j i c : ℕ}
    (h₂ : (i, c) ∈ μ) (hi : 1 ≤ i) (hc : j ≤ c) :
    sortingProb μ (0, j) (i, c) = -1 := by
  have hlt : (0, j) < (i, c) := Prod.lt_iff.mpr (Or.inl ⟨hi, hc⟩)
  exact sortingProb_of_lt (μ.isLowerSet hlt.le h₂) h₂ hlt

/-! ### 2. Subdiagram Corner Decomposition and First-Row Expansion -/

/-- **Subdiagram corner decomposition for `sortingGtCount`**: for distinct cells `c₁, c₂ ∈ μ`, the
number of standard Young tableaux with `T_{c₁} > T_{c₂}` equals the sum of
`standardCount (ν.erase c₁) * ν.skewStandardCount μ` over subdiagrams `ν ≤ μ` containing `c₂` for
which `c₁` is a corner. -/
theorem sortingGtCount_eq_sum_subdiagrams {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) (hne : c₁ ≠ c₂) :
    sortingGtCount μ c₁ c₂ =
      ∑ ν ∈ μ.subdiagrams.filter (fun ν ↦ ν.IsCorner c₁ ∧ c₂ ∈ ν),
        standardCount (ν.erase c₁) * ν.skewStandardCount μ := by
  classical
  rw [sortingGtCount_of_mem h₁ h₂]
  have hcard : (Finset.univ.filter fun T : StandardYoungTableau μ ↦
        occupant T c₂ h₂ < occupant T c₁ h₁).card =
      Fintype.card { T : StandardYoungTableau μ // T ⟨c₂, h₂⟩ < T ⟨c₁, h₁⟩ } := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun T ↦ ?_)
    simp only [occupant_def, Fin.lt_def]
    omega
  let _inst : Fintype { ν : YoungDiagram // ν ≤ μ ∧ ν.IsCorner c₁ ∧ c₂ ∈ ν } :=
    @Fintype.ofFinite _ (Finite.of_injective
      (fun ν : { ν : YoungDiagram // ν ≤ μ ∧ ν.IsCorner c₁ ∧ c₂ ∈ ν } ↦
        (⟨ν.1, ν.2.1⟩ : { ν // ν ≤ μ }))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun z : { ν // ν ≤ μ } ↦ z.1) h)))
  rw [hcard, Fintype.card_congr (YoungDiagram.orderComparisonEquivOfNe h₁ h₂ hne.symm),
    Fintype.card_sigma, ← Finset.sum_coe_sort (μ.subdiagrams.filter
      (fun ν ↦ ν.IsCorner c₁ ∧ c₂ ∈ ν))]
  refine Fintype.sum_equiv
    { toFun := fun ν ↦ ⟨ν.1, Finset.mem_filter.mpr
        ⟨YoungDiagram.mem_subdiagrams.mpr ν.2.1, ν.2.2⟩⟩
      invFun := fun ν ↦ ⟨ν.1, YoungDiagram.mem_subdiagrams.mp (Finset.mem_filter.mp ν.2).1,
        (Finset.mem_filter.mp ν.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun ν ↦ ?_
  rw [Fintype.card_prod, TauCeti.standardCount_def, YoungDiagram.skewStandardCount_def]
  rfl

/-- Bridge identifying `sortingGtCount μ c₁ c₂` with `YoungDiagram.orderComparisonCount μ c₂ c₁`
for all cells `c₁, c₂ ∈ μ`. -/
theorem sortingGtCount_eq_orderComparisonCount {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) :
    sortingGtCount μ c₁ c₂ = μ.orderComparisonCount c₂ c₁ := by
  by_cases hne : c₁ = c₂
  · subst hne
    have h0 : sortingGtCount μ c₁ c₁ = 0 := by
      rw [sortingGtCount_of_mem h₁ h₁, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ ↦ lt_irrefl _
    rw [h0, YoungDiagram.orderComparisonCount_eq_sum]
    exact (Finset.sum_eq_zero fun _ hν ↦
      False.elim (YoungDiagram.notMem_erase (Finset.mem_filter.mp hν).2.2)).symm
  · rw [sortingGtCount_eq_sum_subdiagrams h₁ h₂ hne,
      YoungDiagram.orderComparisonCount_eq_sum_of_ne μ (Ne.symm hne)]

/-- Rational subdiagram-ratio formula for `sortingProb μ c₁ c₂` (`main.tex` lines 397–400). -/
theorem sortingProb_eq_two_mul_sum_subdiagrams_sub_one {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) (hne : c₁ ≠ c₂) :
    sortingProb μ c₁ c₂ =
      2 * (∑ ν ∈ μ.subdiagrams.filter (fun ν ↦ ν.IsCorner c₁ ∧ c₂ ∈ ν),
        (standardCount (ν.erase c₁) : ℚ) *
          ((ν.skewStandardCount μ : ℚ) / (standardCount μ : ℚ))) - 1 := by
  rw [sortingProb_eq_two_mul_sub_one h₁ h₂ hne, sortingGtCount_eq_sum_subdiagrams h₁ h₂ hne]
  push_cast
  rw [Finset.sum_div]
  exact congrArg (fun x ↦ 2 * x - 1) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Characterization of when a first-row cell `(0, j)` is a corner of a Young diagram `ν`:
`ν.rowLen 0 = j + 1` and `ν.rowLen 1 ≤ j`. -/
theorem isCorner_firstRow_iff (ν : YoungDiagram) (j : ℕ) :
    ν.IsCorner (0, j) ↔ ν.rowLen 0 = j + 1 ∧ ν.rowLen 1 ≤ j := by
  rw [YoungDiagram.isCorner_def, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen]
  change (j < ν.rowLen 0 ∧ ¬ j + 1 < ν.rowLen 0 ∧ ¬ j < ν.rowLen 1) ↔ _
  omega

private theorem card_mem_Icc_of_isCorner_firstRow {μ ν : YoungDiagram} {k j : ℕ}
    (hμk : μ.colLen 0 ≤ k) (hνμ : ν ≤ μ) (hc : ν.IsCorner (0, j)) :
    ν.card ∈ Finset.Icc (j + 1) (k * j + 1) := by
  obtain ⟨hr0, hr1⟩ := (isCorner_firstRow_iff ν j).mp hc
  have hk : 1 ≤ k := (YoungDiagram.lt_colLen_zero_of_mem (hνμ hc.mem)).trans_le hμk
  have hνk : ν.colLen 0 ≤ k := (YoungDiagram.colLen_le_of_le hνμ 0).trans hμk
  have hcard : ν.card = ∑ i ∈ Finset.range k, ν.rowLen i :=
    YoungDiagram.card_eq_sum_range_rowLen ν hνk
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq, Finset.sum_range_succ', hr0] at hcard
  have htail : ∑ i ∈ Finset.range (k - 1), ν.rowLen (i + 1) ≤ (k - 1) * j := by
    calc ∑ i ∈ Finset.range (k - 1), ν.rowLen (i + 1)
        ≤ ∑ _i ∈ Finset.range (k - 1), j :=
          Finset.sum_le_sum fun i _ ↦ (ν.rowLen_anti 1 (i + 1) (by omega)).trans hr1
      _ = (k - 1) * j := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hmul : (k - 1) * j + j = k * j := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.succ_mul]
  rw [Finset.mem_Icc]
  omega

/-- **First-row occupancy decomposition of `sortingGtCount`** (`main.tex` lines 392–398): for a
diagram `μ` with `μ.colLen 0 ≤ k`, first-row cell `(0, j) ∈ μ`, and lower-row cell `(m₁, m₂) ∈ μ`
(`1 ≤ m₁`), `sortingGtCount μ (0, j) (m₁, m₂)` equals the sum over legal first-row occupants
`r ∈ [j + 1, k * j + 1]` of `standardCount (ν.erase (0, j)) * ν.skewStandardCount μ` across size-`r`
subdiagrams `ν ≤ μ` with `ν.rowLen 0 = j + 1`, `ν.rowLen 1 ≤ j`, and `m₂ + 1 ≤ ν.rowLen m₁`. -/
theorem sortingGtCount_firstRow_eq_sum_Icc {μ : YoungDiagram} {k j m₁ m₂ : ℕ}
    (hμk : μ.colLen 0 ≤ k) (h₁ : (0, j) ∈ μ) (h₂ : (m₁, m₂) ∈ μ) (hm₁ : 1 ≤ m₁) :
    sortingGtCount μ (0, j) (m₁, m₂) =
      ∑ r ∈ Finset.Icc (j + 1) (k * j + 1),
        ∑ ν ∈ μ.subdiagrams.filter (fun ν ↦
            ν.card = r ∧ ν.rowLen 0 = j + 1 ∧ ν.rowLen 1 ≤ j ∧ m₂ + 1 ≤ ν.rowLen m₁),
          standardCount (ν.erase (0, j)) * ν.skewStandardCount μ := by
  have hne : (0, j) ≠ (m₁, m₂) := fun h ↦ by have := congrArg Prod.fst h; omega
  rw [sortingGtCount_eq_sum_subdiagrams h₁ h₂ hne]
  let S := μ.subdiagrams.filter (fun ν ↦ ν.IsCorner (0, j) ∧ (m₁, m₂) ∈ ν)
  have hmaps : ∀ ν ∈ S, ν.card ∈ Finset.Icc (j + 1) (k * j + 1) := fun ν hν ↦ by
    obtain ⟨hsub, hc, -⟩ := Finset.mem_filter.mp hν
    exact card_mem_Icc_of_isCorner_firstRow hμk (YoungDiagram.mem_subdiagrams.mp hsub) hc
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ν
  simp only [S, Finset.mem_filter, isCorner_firstRow_iff, YoungDiagram.mem_iff_lt_rowLen]
  exact ⟨fun ⟨⟨hsub, ⟨hr0, hr1⟩, hm⟩, hcard⟩ ↦ ⟨hsub, hcard, hr0, hr1, hm⟩,
    fun ⟨hsub, hcard, hr0, hr1, hm⟩ ↦ ⟨⟨hsub, ⟨hr0, hr1⟩, hm⟩, hcard⟩⟩

/-- **First-row symbolic sorting probability expansion** (`main.tex` lines 392–400). -/
theorem sortingProb_firstRow_eq_sum_Icc {μ : YoungDiagram} {k j m₁ m₂ : ℕ}
    (hμk : μ.colLen 0 ≤ k) (h₁ : (0, j) ∈ μ) (h₂ : (m₁, m₂) ∈ μ) (hm₁ : 1 ≤ m₁) :
    sortingProb μ (0, j) (m₁, m₂) =
      2 * (∑ r ∈ Finset.Icc (j + 1) (k * j + 1),
        ∑ ν ∈ μ.subdiagrams.filter (fun ν ↦
            ν.card = r ∧ ν.rowLen 0 = j + 1 ∧ ν.rowLen 1 ≤ j ∧ m₂ + 1 ≤ ν.rowLen m₁),
          (standardCount (ν.erase (0, j)) : ℚ) *
            ((ν.skewStandardCount μ : ℚ) / (standardCount μ : ℚ))) - 1 := by
  have hne : (0, j) ≠ (m₁, m₂) := fun h ↦ by have := congrArg Prod.fst h; omega
  rw [sortingProb_eq_two_mul_sub_one h₁ h₂ hne, sortingGtCount_firstRow_eq_sum_Icc hμk h₁ h₂ hm₁]
  push_cast
  rw [Finset.sum_div]
  refine congrArg (fun x ↦ 2 * x - 1) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Witness for the `ν.rowLen 1 ≤ j` condition on `main.tex` line 395:
(1) on two-row shapes (`ν.colLen 0 ≤ 2`), `ν.card ≤ 2 * j + 1` and `ν.rowLen 0 = j + 1`
automatically force `ν.rowLen 1 ≤ j`;
(2) on three-row shapes, `ν = YoungDiagram.rectangle 2 2 ≤ YoungDiagram.rectangle 3 3` has
`ν.card = 4 ∈ [2, 4]`, `ν.rowLen 0 = 2`, and `1 ≤ ν.rowLen 1`, yet `(0, 1)` is not a corner of
`ν`. -/
theorem firstRow_corner_rowLen_one_witness :
    (∀ (ν : YoungDiagram) (j : ℕ), ν.colLen 0 ≤ 2 → ν.card ≤ 2 * j + 1 →
      ν.rowLen 0 = j + 1 → ν.rowLen 1 ≤ j) ∧
    (YoungDiagram.rectangle 2 2 ≤ YoungDiagram.rectangle 3 3 ∧
      (YoungDiagram.rectangle 2 2).card = 4 ∧
      (YoungDiagram.rectangle 2 2).rowLen 0 = 2 ∧
      1 ≤ (YoungDiagram.rectangle 2 2).rowLen 1 ∧
      ¬ (YoungDiagram.rectangle 2 2).IsCorner (0, 1)) := by
  refine ⟨fun ν j hcol hcard hr0 ↦ ?_, ?_⟩
  · have hc := YoungDiagram.card_eq_sum_range_rowLen ν hcol
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hr0] at hc
    omega
  · refine ⟨fun c hc ↦ ?_, by simp [YoungDiagram.card_rectangle],
      by simp [YoungDiagram.rowLen_rectangle], by simp [YoungDiagram.rowLen_rectangle], ?_⟩
    · rw [YoungDiagram.mem_rectangle_iff] at hc ⊢
      exact ⟨by omega, by omega⟩
    · rw [isCorner_firstRow_iff]
      simp [YoungDiagram.rowLen_rectangle]

/-! ### 3. Three-Row Subdiagrams and `PrS([n, n, n], 3, [2, 2])` -/

private theorem youngDiagram_eq_of_rowLen_eq {D₁ D₂ : YoungDiagram}
    (h : ∀ i, D₁.rowLen i = D₂.rowLen i) : D₁ = D₂ := by
  ext ⟨i, j⟩
  simp [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h i]

private def tripleToDiagram (u₀ u₁ u₂ : ℕ) : YoungDiagram :=
  if h : u₁ ≤ u₀ ∧ u₂ ≤ u₁ then
    YoungDiagram.ofRowLensFin ![u₀, u₁, u₂] (by
      refine Fin.antitone_iff_succ_le.mpr fun i ↦ ?_
      fin_cases i
      · exact h.1
      · exact h.2)
  else ⊥

private theorem rowLen_tripleToDiagram {u₀ u₁ u₂ : ℕ} (h10 : u₁ ≤ u₀) (h21 : u₂ ≤ u₁) :
    (tripleToDiagram u₀ u₁ u₂).rowLen 0 = u₀ ∧
      (tripleToDiagram u₀ u₁ u₂).rowLen 1 = u₁ ∧
      (tripleToDiagram u₀ u₁ u₂).rowLen 2 = u₂ ∧
      ∀ i, 3 ≤ i → (tripleToDiagram u₀ u₁ u₂).rowLen i = 0 := by
  have hdef : tripleToDiagram u₀ u₁ u₂ = YoungDiagram.ofRowLensFin ![u₀, u₁, u₂] _ :=
    dite_eq_left ⟨h10, h21⟩
  refine ⟨?_, ?_, ?_, fun i hi ↦ ?_⟩
  · simpa [hdef] using YoungDiagram.rowLen_ofRowLensFin ![u₀, u₁, u₂] _ ⟨0, by decide⟩
  · simpa [hdef] using YoungDiagram.rowLen_ofRowLensFin ![u₀, u₁, u₂] _ ⟨1, by decide⟩
  · simpa [hdef] using YoungDiagram.rowLen_ofRowLensFin ![u₀, u₁, u₂] _ ⟨2, by decide⟩
  · rw [hdef]; exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

private theorem colLen_tripleToDiagram_le (u₀ u₁ u₂ : ℕ) :
    (tripleToDiagram u₀ u₁ u₂).colLen 0 ≤ 3 := by
  dsimp only [tripleToDiagram]
  split_ifs
  · exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  · simp

private theorem card_tripleToDiagram {u₀ u₁ u₂ : ℕ} (h10 : u₁ ≤ u₀) (h21 : u₂ ≤ u₁) :
    (tripleToDiagram u₀ u₁ u₂).card = u₀ + u₁ + u₂ := by
  have hdef : tripleToDiagram u₀ u₁ u₂ = YoungDiagram.ofRowLensFin ![u₀, u₁, u₂] _ :=
    dite_eq_left ⟨h10, h21⟩
  rw [hdef, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_three]
  simp [Nat.add_assoc]

private def subRowTriples (a₀ a₁ a₂ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (a₀ + 1)).biUnion fun u₀ ↦
    (Finset.range (min u₀ a₁ + 1)).biUnion fun u₁ ↦
      (Finset.range (min u₁ a₂ + 1)).image fun u₂ ↦ (u₀, u₁, u₂)

private theorem mem_subRowTriples {a₀ a₁ a₂ u₀ u₁ u₂ : ℕ} :
    (u₀, u₁, u₂) ∈ subRowTriples a₀ a₁ a₂ ↔
      u₀ ≤ a₀ ∧ u₁ ≤ a₁ ∧ u₂ ≤ a₂ ∧ u₁ ≤ u₀ ∧ u₂ ≤ u₁ := by
  simp only [subRowTriples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq,
    Nat.lt_succ_iff, le_min_iff]
  exact ⟨fun ⟨_, hx₀, _, ⟨hx₁₀, hx₁a⟩, _, ⟨hx₂₁, hx₂a⟩, rfl, rfl, rfl⟩ ↦
      ⟨hx₀, hx₁a, hx₂a, hx₁₀, hx₂₁⟩,
    fun ⟨h₀, h₁, h₂, h₁₀, h₂₁⟩ ↦ ⟨u₀, h₀, u₁, ⟨h₁₀, h₁⟩, u₂, ⟨h₂₁, h₂⟩, rfl, rfl, rfl⟩⟩

private theorem sum_subdiagrams_of_colLen_le_three {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 3)
    {M : Type*} [AddCommMonoid M] (P : YoungDiagram → Prop) [DecidablePred P]
    (F : YoungDiagram → M) :
    ∑ ν ∈ μ.subdiagrams.filter P, F ν =
      ∑ u ∈ (subRowTriples (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2)).filter
        (fun u ↦ P (tripleToDiagram u.1 u.2.1 u.2.2)),
        F (tripleToDiagram u.1 u.2.1 u.2.2) := by
  symm
  refine Finset.sum_bij (fun u _ ↦ tripleToDiagram u.1 u.2.1 u.2.2)
    (fun u hu ↦ ?_) (fun u hu v hv heq ↦ ?_) (fun ν hν ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hmem, hP⟩ := Finset.mem_filter.mp hu
    rcases u with ⟨u₀, u₁, u₂⟩
    obtain ⟨h₀, h₁, h₂, h₁₀, h₂₁⟩ := mem_subRowTriples.mp hmem
    obtain ⟨hr₀, hr₁, hr₂, hr_ge⟩ := rowLen_tripleToDiagram h₁₀ h₂₁
    refine Finset.mem_filter.mpr ⟨YoungDiagram.mem_subdiagrams.mpr ?_, hP⟩
    rw [YoungDiagram.le_iff_forall_rowLen_le]
    rintro (_ | _ | _ | i)
    · exact hr₀.trans_le h₀
    · exact hr₁.trans_le h₁
    · exact hr₂.trans_le h₂
    · rw [hr_ge (i + 3) (by omega)]; exact Nat.zero_le _
  · rcases u with ⟨u₀, u₁, u₂⟩; rcases v with ⟨v₀, v₁, v₂⟩
    dsimp only at heq
    obtain ⟨-, -, -, hu₁₀, hu₂₁⟩ := mem_subRowTriples.mp (Finset.mem_filter.mp hu).1
    obtain ⟨-, -, -, hv₁₀, hv₂₁⟩ := mem_subRowTriples.mp (Finset.mem_filter.mp hv).1
    obtain ⟨hur₀, hur₁, hur₂, -⟩ := rowLen_tripleToDiagram hu₁₀ hu₂₁
    obtain ⟨hvr₀, hvr₁, hvr₂, -⟩ := rowLen_tripleToDiagram hv₁₀ hv₂₁
    have h0 := congrArg (fun D : YoungDiagram ↦ D.rowLen 0) heq
    have h1 := congrArg (fun D : YoungDiagram ↦ D.rowLen 1) heq
    have h2 := congrArg (fun D : YoungDiagram ↦ D.rowLen 2) heq
    have e0 : u₀ = v₀ := by omega
    have e1 : u₁ = v₁ := by omega
    have e2 : u₂ = v₂ := by omega
    simp [e0, e1, e2]
  · obtain ⟨hsub, hP⟩ := Finset.mem_filter.mp hν
    have hle : ν ≤ μ := YoungDiagram.mem_subdiagrams.mp hsub
    have hν3 : ν.colLen 0 ≤ 3 := (YoungDiagram.colLen_le_of_le hle 0).trans hμ
    have h10 : ν.rowLen 1 ≤ ν.rowLen 0 := ν.rowLen_anti 0 1 (by decide)
    have h21 : ν.rowLen 2 ≤ ν.rowLen 1 := ν.rowLen_anti 1 2 (by decide)
    obtain ⟨hr₀, hr₁, hr₂, hr_ge⟩ := rowLen_tripleToDiagram h10 h21
    have heq : tripleToDiagram (ν.rowLen 0) (ν.rowLen 1) (ν.rowLen 2) = ν := by
      refine youngDiagram_eq_of_rowLen_eq fun i ↦ ?_
      rcases i with _ | _ | _ | i
      · exact hr₀
      · exact hr₁
      · exact hr₂
      · rw [hr_ge (i + 3) (by omega),
          YoungDiagram.rowLen_eq_zero_of_colLen_le (hν3.trans (by omega))]
    refine ⟨(ν.rowLen 0, ν.rowLen 1, ν.rowLen 2), Finset.mem_filter.mpr ⟨mem_subRowTriples.mpr
      ⟨YoungDiagram.rowLen_le_of_le hle 0, YoungDiagram.rowLen_le_of_le hle 1,
       YoungDiagram.rowLen_le_of_le hle 2, h10, h21⟩, heq.symm ▸ hP⟩, heq⟩

private theorem cast_descFactorial_eq_prod (x k : ℕ) :
    (x.descFactorial k : ℤ) = ∏ j ∈ Finset.range k, ((x : ℤ) - (j : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : k ≤ x
    · rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih]
      push_cast [Nat.cast_sub h]
      ring
    · rw [Nat.descFactorial_of_lt (by omega)]
      have hmem : x ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.prod_eq_zero hmem (by simp)).symm

private def straightCountTriple (w₀ w₁ w₂ : ℕ) : ℕ :=
  let b₀ := w₀ + 2
  let b₁ := w₁ + 1
  let b₂ := w₂
  ((w₀ + w₁ + w₂)! * ((b₀ - b₁) * (b₀ - b₂) * (b₁ - b₂))) / (b₀ ! * b₁ ! * b₂ !)

private theorem standardCount_tripleToDiagram {w₀ w₁ w₂ : ℕ} (h10 : w₁ ≤ w₀) (h21 : w₂ ≤ w₁) :
    standardCount (tripleToDiagram w₀ w₁ w₂) = straightCountTriple w₀ w₁ w₂ := by
  let D := tripleToDiagram w₀ w₁ w₂
  have hfrob := TauCeti.standardCount_mul_prod_factorial_betaNumber D
    (colLen_tripleToDiagram_le w₀ w₁ w₂)
  obtain ⟨hr0, hr1, hr2, -⟩ := rowLen_tripleToDiagram h10 h21
  have hc : D.card = w₀ + w₁ + w₂ := card_tripleToDiagram h10 h21
  have hb0 : D.betaNumber 3 0 = w₀ + 2 := by rw [YoungDiagram.betaNumber_def, hr0]
  have hb1 : D.betaNumber 3 1 = w₁ + 1 := by rw [YoungDiagram.betaNumber_def, hr1]
  have hb2 : D.betaNumber 3 2 = w₂ := by rw [YoungDiagram.betaNumber_def, hr2]; omega
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Finset.Ico_self, hc, hb0, hb1, hb2] at hfrob
  have hico0 : ∏ j ∈ Finset.Ico 1 3, (w₀ + 2 - D.betaNumber 3 j) =
      (w₀ + 2 - (w₁ + 1)) * (w₀ + 2 - w₂) := by
    rw [show Finset.Ico 1 3 = {1, 2} from by decide, Finset.prod_pair (by decide), hb1, hb2]
  have hico1 : ∏ j ∈ Finset.Ico 2 3, (w₁ + 1 - D.betaNumber 3 j) = w₁ + 1 - w₂ := by
    rw [show Finset.Ico 2 3 = {2} from by decide, Finset.prod_singleton, hb2]
  rw [hico0, hico1] at hfrob
  have hpos : 0 < (w₀ + 2)! * (w₁ + 1)! * w₂ ! := by positivity
  dsimp only [straightCountTriple]
  have hmul : (w₀ + w₁ + w₂)! * ((w₀ + 2 - (w₁ + 1)) * (w₀ + 2 - w₂) * (w₁ + 1 - w₂)) =
      standardCount D * ((w₀ + 2)! * (w₁ + 1)! * w₂ !) := by
    calc (w₀ + w₁ + w₂)! * ((w₀ + 2 - (w₁ + 1)) * (w₀ + 2 - w₂) * (w₁ + 1 - w₂))
        = (w₀ + w₁ + w₂)! *
            ((w₀ + 2 - (w₁ + 1)) * (w₀ + 2 - w₂) * (w₁ + 1 - w₂) * 1) := by ring
      _ = standardCount D * ((w₀ + 2)! * (w₁ + 1)! * w₂ !) := hfrob.symm
  rw [hmul, Nat.mul_div_cancel _ hpos]

private theorem skewRatio_rectThree {n u₂ : ℕ} (hn : 3 ≤ n) (hu₂ : u₂ ≤ 2) :
    ((tripleToDiagram 3 2 u₂).skewStandardCount (YoungDiagram.rectangle 3 n) : ℚ) /
      (standardCount (YoungDiagram.rectangle 3 n) : ℚ) =
      (((3 * n - (5 + u₂))! : ℚ) / ((3 * n)! : ℚ)) *
        ((((n + 2 : ℚ) * (n + 1) * n * (n - 1) * (n - 2)) *
            (((n + 1 : ℚ) * n * (n - 1)) * (∏ j ∈ Finset.range u₂, ((n : ℚ) - j)) -
             (∏ j ∈ Finset.range u₂, ((n + 1 : ℚ) - j)) * ((n : ℚ) * (n - 1) * (n - 2))) -
          ((n + 2 : ℚ) * (n + 1) * n) *
            (((n + 1 : ℚ) * n * (n - 1) * (n - 2) * (n - 3)) *
               (∏ j ∈ Finset.range u₂, ((n : ℚ) - j)) -
             (∏ j ∈ Finset.range u₂, ((n + 1 : ℚ) - j)) *
               ((n : ℚ) * (n - 1) * (n - 2) * (n - 3) * (n - 4))) +
          (∏ j ∈ Finset.range u₂, ((n + 2 : ℚ) - j)) *
            (((n + 1 : ℚ) * n * (n - 1) * (n - 2) * (n - 3)) * ((n : ℚ) * (n - 1) * (n - 2)) -
             ((n + 1 : ℚ) * n * (n - 1)) *
               ((n : ℚ) * (n - 1) * (n - 2) * (n - 3) * (n - 4)))) / 2) := by
  let μ := YoungDiagram.rectangle 3 n
  let ν := tripleToDiagram 3 2 u₂
  have hνk : ν.colLen 0 ≤ 3 := colLen_tripleToDiagram_le 3 2 u₂
  have hμk : μ.colLen 0 ≤ 3 := by
    rw [YoungDiagram.colLen_rectangle_eq_ite]; split_ifs <;> omega
  rw [YoungDiagram.skewStandardCount_div_standardCount_eq (K := ℚ) hνk hμk]
  have hμc : μ.card = 3 * n := YoungDiagram.card_rectangle 3 n
  have hνc : ν.card = 5 + u₂ := card_tripleToDiagram (by decide) hu₂
  obtain ⟨hr0, hr1, hr2, -⟩ := rowLen_tripleToDiagram (show 2 ≤ 3 by decide) hu₂
  have hμ0 : μ.betaNumber 3 0 = n + 2 := by simp [μ, YoungDiagram.betaNumber_def]
  have hμ1 : μ.betaNumber 3 1 = n + 1 := by simp [μ, YoungDiagram.betaNumber_def]
  have hμ2 : μ.betaNumber 3 2 = n := by simp [μ, YoungDiagram.betaNumber_def]
  have hν0 : ν.betaNumber 3 0 = 5 := by rw [YoungDiagram.betaNumber_def, hr0]
  have hν1 : ν.betaNumber 3 1 = 3 := by rw [YoungDiagram.betaNumber_def, hr1]
  have hν2 : ν.betaNumber 3 2 = u₂ := by rw [YoungDiagram.betaNumber_def, hr2]; omega
  have hvand : (∏ i ∈ Finset.range 3, ∏ j ∈ Finset.Ico (i + 1) 3,
      ((μ.betaNumber 3 i : ℚ) - (μ.betaNumber 3 j : ℚ))) = 2 := by
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      Finset.Ico_self, hμ0, hμ1, hμ2]
    rw [show Finset.Ico 1 3 = {1, 2} from by decide, Finset.prod_pair (by decide),
      show Finset.Ico 2 3 = {2} from by decide, Finset.prod_singleton, hμ1, hμ2]
    push_cast; ring
  rw [hμc, hνc, hvand, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    hμ0, hμ1, hμ2, hν0, hν1, hν2, cast_descFactorial_eq_prod]
  push_cast
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat]
  congr 2; ring

private theorem factorial_sub_div_factorial {M r : ℕ} (h : r ≤ M) :
    ((M - r)! : ℚ) * (∏ t ∈ Finset.range r, ((M : ℚ) - (t : ℚ))) = (M ! : ℚ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : r ≤ M := by omega
    rw [Finset.prod_range_succ]
    have hstep : ((M - r : ℕ) : ℚ) * ((M - (r + 1))! : ℚ) = ((M - r)! : ℚ) := by
      have hpos : M - r = (M - (r + 1)) + 1 := by omega
      rw [hpos, Nat.factorial_succ]; push_cast; ring
    have hcast : (M : ℚ) - (r : ℚ) = ((M - r : ℕ) : ℚ) := (Nat.cast_sub hr).symm
    calc ((M - (r + 1))! : ℚ) * ((∏ t ∈ Finset.range r, ((M : ℚ) - (t : ℚ))) * ((M : ℚ) - (r : ℚ)))
        = (((M - r : ℕ) : ℚ) * ((M - (r + 1))! : ℚ)) *
            ∏ t ∈ Finset.range r, ((M : ℚ) - (t : ℚ)) := by rw [hcast]; ring
      _ = (M ! : ℚ) := by rw [hstep, ih hr]

/-- **Symbolic sorting probability `PrS([n, n, n], 3, [2, 2])`** (`main.tex` lines 380–385): for
every `n ≥ 3`, the sorting probability of `[1, 3]` (`(0, 2)`) versus `[2, 2]` (`(1, 1)`) in a
uniformly random standard Young tableau of rectangular shape `(n, n, n)` is
$$-\frac{(17n - 4)(n - 3)}{3(3n - 1)(3n - 4)}.$$ -/
theorem sortingProb_rectThree_cell13_cell22 {n : ℕ} (hn : 3 ≤ n) :
    sortingProb (YoungDiagram.rectangle 3 n) (0, 2) (1, 1) =
      -(((17 * (n : ℚ) - 4) * ((n : ℚ) - 3)) /
        (3 * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 4))) := by
  let μ := YoungDiagram.rectangle 3 n
  have h₁ : (0, 2) ∈ μ := YoungDiagram.mem_rectangle_iff.mpr ⟨by decide, by omega⟩
  have h₂ : (1, 1) ∈ μ := YoungDiagram.mem_rectangle_iff.mpr ⟨by decide, by omega⟩
  have hne : ((0, 2) : ℕ × ℕ) ≠ (1, 1) := by decide
  have hμk : μ.colLen 0 ≤ 3 := by
    rw [YoungDiagram.colLen_rectangle_eq_ite]; split_ifs <;> omega
  rw [sortingProb_eq_two_mul_sum_subdiagrams_sub_one h₁ h₂ hne]
  let P : YoungDiagram → Prop := fun ν ↦ ν.IsCorner (0, 2) ∧ (1, 1) ∈ ν
  let F : YoungDiagram → ℚ := fun ν ↦
    (standardCount (ν.erase (0, 2)) : ℚ) * ((ν.skewStandardCount μ : ℚ) / (standardCount μ : ℚ))
  change 2 * (∑ ν ∈ μ.subdiagrams.filter P, F ν) - 1 = _
  rw [sum_subdiagrams_of_colLen_le_three hμk P F]
  have hrow : μ.rowLen 0 = n ∧ μ.rowLen 1 = n ∧ μ.rowLen 2 = n :=
    ⟨by simp [μ, YoungDiagram.rowLen_rectangle],
     by simp [μ, YoungDiagram.rowLen_rectangle],
     by simp [μ, YoungDiagram.rowLen_rectangle]⟩
  rw [hrow.1, hrow.2.1, hrow.2.2]
  have hfilt : (subRowTriples n n n).filter (fun u ↦ P (tripleToDiagram u.1 u.2.1 u.2.2)) =
      {(3, 2, 0), (3, 2, 1), (3, 2, 2)} := by
    ext ⟨u₀, u₁, u₂⟩
    simp only [Finset.mem_filter, mem_subRowTriples, P, isCorner_firstRow_iff,
      YoungDiagram.mem_iff_lt_rowLen, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, _, h₁₀, h₂₁⟩, ⟨hr0, hr1⟩, hm⟩
      obtain ⟨tr0, tr1, -, -⟩ := rowLen_tripleToDiagram h₁₀ h₂₁
      rw [tr0] at hr0; rw [tr1] at hr1 hm
      omega
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · obtain ⟨tr0, tr1, -, -⟩ :=
          rowLen_tripleToDiagram (show 2 ≤ 3 by decide) (show 0 ≤ 2 by decide)
        rw [tr0, tr1]; omega
      · obtain ⟨tr0, tr1, -, -⟩ :=
          rowLen_tripleToDiagram (show 2 ≤ 3 by decide) (show 1 ≤ 2 by decide)
        rw [tr0, tr1]; omega
      · obtain ⟨tr0, tr1, -, -⟩ :=
          rowLen_tripleToDiagram (show 2 ≤ 3 by decide) (show 2 ≤ 2 by decide)
        rw [tr0, tr1]; omega
  have herase : ∀ u₂ ≤ 2, (tripleToDiagram 3 2 u₂).erase (0, 2) = tripleToDiagram 2 2 u₂ := by
    intro u₂ hu₂
    obtain ⟨hr0, hr1, hr2, hr_ge⟩ := rowLen_tripleToDiagram (show 2 ≤ 3 by decide) hu₂
    obtain ⟨er0, er1, er2, er_ge⟩ := rowLen_tripleToDiagram (le_refl 2) hu₂
    have hc : (tripleToDiagram 3 2 u₂).IsCorner (0, 2) :=
      (isCorner_firstRow_iff _ 2).mpr ⟨hr0, hr1.le⟩
    refine youngDiagram_eq_of_rowLen_eq fun i ↦ ?_
    rw [hc.rowLen_erase]
    rcases i with _ | _ | _ | i
    · simp [hr0, er0]
    · simp [hr1, er1]
    · simp [hr2, er2]
    · simp [hr_ge (i + 3) (by omega), er_ge (i + 3) (by omega)]
  have hc0 : standardCount (tripleToDiagram 2 2 0) = 2 := by
    rw [standardCount_tripleToDiagram le_rfl (by decide)]; decide
  have hc1 : standardCount (tripleToDiagram 2 2 1) = 5 := by
    rw [standardCount_tripleToDiagram le_rfl (by decide)]; decide
  have hc2 : standardCount (tripleToDiagram 2 2 2) = 5 := by
    rw [standardCount_tripleToDiagram le_rfl (by decide)]; decide
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only [F]
  rw [herase 0 (by decide), herase 1 (by decide), herase 2 (by decide), hc0, hc1, hc2,
    skewRatio_rectThree hn (by decide), skewRatio_rectThree hn (by decide),
    skewRatio_rectThree hn (by decide)]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, add_zero]
  have hn_q : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hfac_ne : ((3 * n)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hrat : ∀ r ≤ 7, (((3 * n - r)! : ℚ) / ((3 * n)! : ℚ)) =
      1 / (∏ t ∈ Finset.range r, ((3 * n : ℕ) - (t : ℚ))) := by
    intro r hr
    have hp : (∏ t ∈ Finset.range r, ((3 * n : ℕ) - (t : ℚ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t ht ↦ by
        have ht' : (t : ℚ) < 7 := by exact_mod_cast (Finset.mem_range.mp ht).trans_le hr
        push_cast; linarith
    rw [div_eq_div_iff hfac_ne hp, one_mul]
    exact factorial_sub_div_factorial (by omega)
  rw [hrat 5 (by decide), hrat (5 + 1) (by decide), hrat (5 + 2) (by decide)]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, sub_zero]
  have hd0 : (3 * (n : ℚ)) ≠ 0 := by linarith
  have hd1 : (3 * (n : ℚ) - 1) ≠ 0 := by linarith
  have hd2 : (3 * (n : ℚ) - 2) ≠ 0 := by linarith
  have hd3 : (3 * (n : ℚ) - 3) ≠ 0 := by linarith
  have hd4 : (3 * (n : ℚ) - 4) ≠ 0 := by linarith
  have hd5 : (3 * (n : ℚ) - 5) ≠ 0 := by linarith
  have hd6 : (3 * (n : ℚ) - 6) ≠ 0 := by linarith
  have hn0 : (n : ℚ) ≠ 0 := by linarith
  have hn1 : -1 + (n : ℚ) ≠ 0 := by linarith
  have hn1' : (n : ℚ) - 1 ≠ 0 := by linarith
  have hn2 : -2 + (n : ℚ) ≠ 0 := by linarith
  have hn2' : (n : ℚ) - 2 ≠ 0 := by linarith
  field_simp [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hn0, hn1, hn1', hn2, hn2']
  ring

/-! ### 4. Minimal Sorting Probability and Unique Champion for `(10, 4, 3)` -/

/-- For any Young diagram `μ`, the number of ordered pairs of distinct cells in `μ` is
`μ.card * (μ.card - 1) = 2 * μ.card.choose 2`. -/
theorem card_distinctCellPairs (μ : YoungDiagram) :
    (distinctCellPairs μ).card = μ.card * (μ.card - 1) ∧
      (distinctCellPairs μ).card = 2 * μ.card.choose 2 := by
  have hoff : distinctCellPairs μ = μ.cells.offDiag := by
    ext ⟨c₁, c₂⟩
    simp [mem_distinctCellPairs, Finset.mem_offDiag, YoungDiagram.mem_cells]
  have h1 : (distinctCellPairs μ).card = μ.card * (μ.card - 1) := by
    rw [hoff, Finset.offDiag_card]
    change μ.card * μ.card - μ.card = μ.card * (μ.card - 1)
    rcases μ.card with _ | m
    · simp
    · simp [Nat.mul_succ]
  refine ⟨h1, h1.trans ?_⟩
  rw [Nat.choose_two_right, mul_comm 2, Nat.div_two_mul_two_of_even]
  rcases Nat.even_or_odd μ.card with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (μ.card - 1), by rw [hk]; ring⟩
  · exact ⟨μ.card * k, by rw [show μ.card - 1 = 2 * k by omega]; ring⟩

/-- The Young diagram of shape `(10, 4, 3)` (`main.tex` lines 367–374). -/
def shapeTenFourThree : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![10, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))

/-- Definitional equation for `shapeTenFourThree`. -/
theorem shapeTenFourThree_def :
    shapeTenFourThree =
      YoungDiagram.ofRowLensFin ![10, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide)) := (rfl)

private theorem rowLen_shapeTenFourThree :
    shapeTenFourThree.rowLen 0 = 10 ∧
      shapeTenFourThree.rowLen 1 = 4 ∧
      shapeTenFourThree.rowLen 2 = 3 ∧
      ∀ i, 3 ≤ i → shapeTenFourThree.rowLen i = 0 :=
  ⟨by simpa [shapeTenFourThree] using
        YoungDiagram.rowLen_ofRowLensFin (![10, 4, 3] : Fin 3 → ℕ) _ ⟨0, by decide⟩,
   by simpa [shapeTenFourThree] using
        YoungDiagram.rowLen_ofRowLensFin (![10, 4, 3] : Fin 3 → ℕ) _ ⟨1, by decide⟩,
   by simpa [shapeTenFourThree] using
        YoungDiagram.rowLen_ofRowLensFin (![10, 4, 3] : Fin 3 → ℕ) _ ⟨2, by decide⟩,
   fun _ hi ↦ YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi⟩

private theorem mem_shapeTenFourThree_iff {c : ℕ × ℕ} :
    c ∈ shapeTenFourThree ↔
      (c.1 = 0 ∧ c.2 < 10) ∨ (c.1 = 1 ∧ c.2 < 4) ∨ (c.1 = 2 ∧ c.2 < 3) := by
  obtain ⟨hr0, hr1, hr2, hr_ge⟩ := rowLen_shapeTenFourThree
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rcases c with ⟨_ | _ | _ | i, j⟩
  · simp [hr0]
  · simp [hr1]
  · simp [hr2]
  · simp [hr_ge (i + 3) (by omega)]

/-- Basic enumerative invariants of `shapeTenFourThree = (10, 4, 3)`: `17` cells,
`272 = 2 * Nat.choose 17 2` ordered pairs of distinct cells (`136` unordered pairs), and
`129948` standard Young tableaux. -/
theorem shapeTenFourThree_card_and_pairs :
    shapeTenFourThree.card = 17 ∧
      (distinctCellPairs shapeTenFourThree).card = 272 ∧
      standardCount shapeTenFourThree = 129948 := by
  have hcard : shapeTenFourThree.card = 17 := by
    rw [shapeTenFourThree, YoungDiagram.card_ofRowLensFin]; decide
  have hpairs : (distinctCellPairs shapeTenFourThree).card = 272 := by
    rw [(card_distinctCellPairs shapeTenFourThree).1, hcard]
  have hcol : shapeTenFourThree.colLen 0 ≤ 3 :=
    YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  obtain ⟨hr0, hr1, hr2, -⟩ := rowLen_shapeTenFourThree
  have hb0 : shapeTenFourThree.betaNumber 3 0 = 12 := by simp [YoungDiagram.betaNumber_def, hr0]
  have hb1 : shapeTenFourThree.betaNumber 3 1 = 5 := by simp [YoungDiagram.betaNumber_def, hr1]
  have hb2 : shapeTenFourThree.betaNumber 3 2 = 3 := by simp [YoungDiagram.betaNumber_def, hr2]
  have hfrob := TauCeti.standardCount_mul_prod_factorial_betaNumber shapeTenFourThree hcol
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Finset.Ico_self, hcard, hb0, hb1, hb2] at hfrob
  have hico0 : ∏ j ∈ Finset.Ico 1 3, (12 - shapeTenFourThree.betaNumber 3 j) = 63 := by
    rw [show Finset.Ico 1 3 = {1, 2} from by decide, Finset.prod_pair (by decide), hb1, hb2]
    decide
  have hico1 : ∏ j ∈ Finset.Ico 2 3, (5 - shapeTenFourThree.betaNumber 3 j) = 2 := by
    rw [show Finset.Ico 2 3 = {2} from by decide, Finset.prod_singleton, hb2]
  rw [hico0, hico1] at hfrob
  have hnum : 17! * (63 * (2 * 1)) = 129948 * (12! * 5! * 3!) := by decide
  have hpos : 0 < 12! * 5! * 3! := by positivity
  exact ⟨hcard, hpairs, Nat.eq_of_mul_eq_mul_right hpos (hfrob.trans hnum.symm)⟩

private def isCornerTriple (u₀ u₁ u₂ : ℕ) (c : ℕ × ℕ) : Bool :=
  match c.1 with
  | 0 => decide (u₀ = c.2 + 1 ∧ u₁ ≤ c.2)
  | 1 => decide (u₁ = c.2 + 1 ∧ u₂ ≤ c.2)
  | 2 => decide (u₂ = c.2 + 1)
  | _ => false

private def memTriple (u₀ u₁ u₂ : ℕ) (c : ℕ × ℕ) : Bool :=
  match c.1 with
  | 0 => decide (c.2 < u₀)
  | 1 => decide (c.2 < u₁)
  | 2 => decide (c.2 < u₂)
  | _ => false

private def det3Nat1043 (b₀ b₁ b₂ : ℕ) : ℕ :=
  let d := Nat.descFactorial
  (d 12 b₀ * d 5 b₁ * d 3 b₂ + d 12 b₁ * d 5 b₂ * d 3 b₀ + d 12 b₂ * d 5 b₀ * d 3 b₁) -
    (d 12 b₀ * d 5 b₂ * d 3 b₁ + d 12 b₁ * d 5 b₀ * d 3 b₂ + d 12 b₂ * d 5 b₁ * d 3 b₀)

private def skewCount1043 (u₀ u₁ u₂ : ℕ) : ℕ :=
  ((17 - (u₀ + u₁ + u₂))! * det3Nat1043 (u₀ + 2) (u₁ + 1) u₂) / (12! * 5! * 3!)

private def erasedStraightCount (u₀ u₁ u₂ r : ℕ) : ℕ :=
  match r with
  | 0 => straightCountTriple (u₀ - 1) u₁ u₂
  | 1 => straightCountTriple u₀ (u₁ - 1) u₂
  | 2 => straightCountTriple u₀ u₁ (u₂ - 1)
  | _ => straightCountTriple u₀ u₁ u₂

private def gtCount1043 (c₁ c₂ : ℕ × ℕ) : ℕ :=
  ((List.range 11).map fun u₀ ↦
    ((List.range (min u₀ 4 + 1)).map fun u₁ ↦
      ((List.range (min u₁ 3 + 1)).map fun u₂ ↦
        if isCornerTriple u₀ u₁ u₂ c₁ && memTriple u₀ u₁ u₂ c₂ then
          erasedStraightCount u₀ u₁ u₂ c₁.1 * skewCount1043 u₀ u₁ u₂
        else 0).sum).sum).sum

private theorem isCorner_tripleToDiagram_iff {u₀ u₁ u₂ : ℕ} (h10 : u₁ ≤ u₀) (h21 : u₂ ≤ u₁)
    (c : ℕ × ℕ) :
    (tripleToDiagram u₀ u₁ u₂).IsCorner c ↔ isCornerTriple u₀ u₁ u₂ c = true := by
  obtain ⟨hr0, hr1, hr2, hr_ge⟩ := rowLen_tripleToDiagram h10 h21
  rw [YoungDiagram.isCorner_def, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen]
  rcases c with ⟨_ | _ | _ | i, j⟩
  · change (j < (tripleToDiagram u₀ u₁ u₂).rowLen 0 ∧
      ¬ j + 1 < (tripleToDiagram u₀ u₁ u₂).rowLen 0 ∧
      ¬ j < (tripleToDiagram u₀ u₁ u₂).rowLen 1) ↔ decide (u₀ = j + 1 ∧ u₁ ≤ j) = true
    rw [hr0, hr1, decide_eq_true_eq]; omega
  · change (j < (tripleToDiagram u₀ u₁ u₂).rowLen 1 ∧
      ¬ j + 1 < (tripleToDiagram u₀ u₁ u₂).rowLen 1 ∧
      ¬ j < (tripleToDiagram u₀ u₁ u₂).rowLen 2) ↔ decide (u₁ = j + 1 ∧ u₂ ≤ j) = true
    rw [hr1, hr2, decide_eq_true_eq]; omega
  · change (j < (tripleToDiagram u₀ u₁ u₂).rowLen 2 ∧
      ¬ j + 1 < (tripleToDiagram u₀ u₁ u₂).rowLen 2 ∧
      ¬ j < (tripleToDiagram u₀ u₁ u₂).rowLen 3) ↔ decide (u₂ = j + 1) = true
    rw [hr2, hr_ge 3 le_rfl, decide_eq_true_eq]; omega
  · change (j < (tripleToDiagram u₀ u₁ u₂).rowLen (i + 3) ∧ _ ∧ _) ↔ false = true
    rw [hr_ge (i + 3) (by omega)]; simp

private theorem mem_tripleToDiagram_iff {u₀ u₁ u₂ : ℕ} (h10 : u₁ ≤ u₀) (h21 : u₂ ≤ u₁)
    (c : ℕ × ℕ) :
    c ∈ tripleToDiagram u₀ u₁ u₂ ↔ memTriple u₀ u₁ u₂ c = true := by
  obtain ⟨hr0, hr1, hr2, hr_ge⟩ := rowLen_tripleToDiagram h10 h21
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rcases c with ⟨_ | _ | _ | i, j⟩
  · simp [memTriple, hr0]
  · simp [memTriple, hr1]
  · simp [memTriple, hr2]
  · simp [memTriple, hr_ge (i + 3) (by omega)]

private theorem standardCount_erase_tripleToDiagram {u₀ u₁ u₂ : ℕ}
    (h10 : u₁ ≤ u₀) (h21 : u₂ ≤ u₁) {c : ℕ × ℕ} (hc : (tripleToDiagram u₀ u₁ u₂).IsCorner c) :
    standardCount ((tripleToDiagram u₀ u₁ u₂).erase c) =
      erasedStraightCount u₀ u₁ u₂ c.1 := by
  have hct := (isCorner_tripleToDiagram_iff h10 h21 c).mp hc
  obtain ⟨hr0, hr1, hr2, hr_ge⟩ := rowLen_tripleToDiagram h10 h21
  rcases c with ⟨_ | _ | _ | ci, cj⟩
  · simp only [isCornerTriple, decide_eq_true_eq] at hct
    have heq : (tripleToDiagram u₀ u₁ u₂).erase (0, cj) = tripleToDiagram (u₀ - 1) u₁ u₂ := by
      obtain ⟨er0, er1, er2, er_ge⟩ := rowLen_tripleToDiagram (show u₁ ≤ u₀ - 1 by omega) h21
      refine youngDiagram_eq_of_rowLen_eq fun i ↦ ?_
      rw [hc.rowLen_erase]
      rcases i with _ | _ | _ | i <;>
        [simp [hr0, er0]; simp [hr1, er1]; simp [hr2, er2];
         simp [hr_ge (i + 3) (by omega), er_ge (i + 3) (by omega)]]
    rw [heq, standardCount_tripleToDiagram (by omega) h21]; rfl
  · simp only [isCornerTriple, decide_eq_true_eq] at hct
    have heq : (tripleToDiagram u₀ u₁ u₂).erase (1, cj) = tripleToDiagram u₀ (u₁ - 1) u₂ := by
      obtain ⟨er0, er1, er2, er_ge⟩ :=
        rowLen_tripleToDiagram (show u₁ - 1 ≤ u₀ by omega) (show u₂ ≤ u₁ - 1 by omega)
      refine youngDiagram_eq_of_rowLen_eq fun i ↦ ?_
      rw [hc.rowLen_erase]
      rcases i with _ | _ | _ | i <;>
        [simp [hr0, er0]; simp [hr1, er1]; simp [hr2, er2];
         simp [hr_ge (i + 3) (by omega), er_ge (i + 3) (by omega)]]
    rw [heq, standardCount_tripleToDiagram (by omega) (by omega)]; rfl
  · simp only [isCornerTriple, decide_eq_true_eq] at hct
    have heq : (tripleToDiagram u₀ u₁ u₂).erase (2, cj) = tripleToDiagram u₀ u₁ (u₂ - 1) := by
      obtain ⟨er0, er1, er2, er_ge⟩ :=
        rowLen_tripleToDiagram h10 (show u₂ - 1 ≤ u₁ by omega)
      refine youngDiagram_eq_of_rowLen_eq fun i ↦ ?_
      rw [hc.rowLen_erase]
      rcases i with _ | _ | _ | i <;>
        [simp [hr0, er0]; simp [hr1, er1]; simp [hr2, er2];
         simp [hr_ge (i + 3) (by omega), er_ge (i + 3) (by omega)]]
    rw [heq, standardCount_tripleToDiagram h10 (by omega)]; rfl
  · simp [isCornerTriple] at hct

private theorem skewStandardCount_shapeTenFourThree {u₀ u₁ u₂ : ℕ}
    (h10 : u₁ ≤ u₀) (h21 : u₂ ≤ u₁) :
    (tripleToDiagram u₀ u₁ u₂).skewStandardCount shapeTenFourThree =
      skewCount1043 u₀ u₁ u₂ := by
  let ν := tripleToDiagram u₀ u₁ u₂
  let μ := shapeTenFourThree
  have hνk : ν.colLen 0 ≤ 3 := colLen_tripleToDiagram_le u₀ u₁ u₂
  have hμk : μ.colLen 0 ≤ 3 := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hdet := YoungDiagram.skewStandardCount_mul_prod_factorial_betaNumber_eq_det hνk hμk
  obtain ⟨mr0, mr1, mr2, -⟩ := rowLen_shapeTenFourThree
  obtain ⟨nr0, nr1, nr2, -⟩ := rowLen_tripleToDiagram h10 h21
  have hμc : μ.card = 17 := shapeTenFourThree_card_and_pairs.1
  have hνc : ν.card = u₀ + u₁ + u₂ := card_tripleToDiagram h10 h21
  have hμ0 : μ.betaNumber 3 0 = 12 := by simp [μ, YoungDiagram.betaNumber_def, mr0]
  have hμ1 : μ.betaNumber 3 1 = 5 := by simp [μ, YoungDiagram.betaNumber_def, mr1]
  have hμ2 : μ.betaNumber 3 2 = 3 := by simp [μ, YoungDiagram.betaNumber_def, mr2]
  have hν0 : ν.betaNumber 3 0 = u₀ + 2 := by rw [YoungDiagram.betaNumber_def, nr0]
  have hν1 : ν.betaNumber 3 1 = u₁ + 1 := by rw [YoungDiagram.betaNumber_def, nr1]
  have hν2 : ν.betaNumber 3 2 = u₂ := by rw [YoungDiagram.betaNumber_def, nr2]; omega
  have hprod : (∏ r : Fin 3, ((μ.betaNumber 3 r)! : ℤ)) = ((12! * 5! * 3! : ℕ) : ℤ) := by
    rw [Fin.prod_univ_three]
    change ((μ.betaNumber 3 0)! : ℤ) * ((μ.betaNumber 3 1)! : ℤ) *
      ((μ.betaNumber 3 2)! : ℤ) = _
    rw [hμ0, hμ1, hμ2]; push_cast; rfl
  let posN := Nat.descFactorial 12 (u₀ + 2) * Nat.descFactorial 5 (u₁ + 1) *
      Nat.descFactorial 3 u₂ +
    Nat.descFactorial 12 (u₁ + 1) * Nat.descFactorial 5 u₂ * Nat.descFactorial 3 (u₀ + 2) +
    Nat.descFactorial 12 u₂ * Nat.descFactorial 5 (u₀ + 2) * Nat.descFactorial 3 (u₁ + 1)
  let negN := Nat.descFactorial 12 (u₀ + 2) * Nat.descFactorial 5 u₂ *
      Nat.descFactorial 3 (u₁ + 1) +
    Nat.descFactorial 12 (u₁ + 1) * Nat.descFactorial 5 (u₀ + 2) * Nat.descFactorial 3 u₂ +
    Nat.descFactorial 12 u₂ * Nat.descFactorial 5 (u₁ + 1) * Nat.descFactorial 3 (u₀ + 2)
  have hmat : (Matrix.of fun i j : Fin 3 ↦
      ((μ.betaNumber 3 i).descFactorial (ν.betaNumber 3 j) : ℤ)).det =
      (posN : ℤ) - (negN : ℤ) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      hμ0, hμ1, hμ2, hν0, hν1, hν2, posN, negN]
    push_cast; ring
  rw [hμc, hνc, hprod, hmat] at hdet
  have hfac_pos : (0 : ℤ) < ((17 - (u₀ + u₁ + u₂))! : ℤ) := by positivity
  have hlhs_nonneg : (0 : ℤ) ≤ (ν.skewStandardCount μ : ℤ) * ((12! * 5! * 3! : ℕ) : ℤ) := by
    positivity
  rw [hdet] at hlhs_nonneg
  have hdiff_nonneg : (0 : ℤ) ≤ (posN : ℤ) - (negN : ℤ) :=
    nonneg_of_mul_nonneg_right hlhs_nonneg hfac_pos
  have hle_pn : negN ≤ posN := by omega
  have hnat_eq : ν.skewStandardCount μ * (12! * 5! * 3!) =
      (17 - (u₀ + u₁ + u₂))! * det3Nat1043 (u₀ + 2) (u₁ + 1) u₂ := by
    have hdet' : ((ν.skewStandardCount μ * (12! * 5! * 3!) : ℕ) : ℤ) =
        (((17 - (u₀ + u₁ + u₂))! * (posN - negN) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hle_pn]
      exact hdet
    exact Int.ofNat.inj hdet'
  have hpos_den : 0 < 12! * 5! * 3! := by positivity
  dsimp only [skewCount1043]
  rw [← hnat_eq, Nat.mul_div_cancel _ hpos_den]

private theorem sum_range_eq_listSum (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range m, f i = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

private theorem sortingGtCount_shapeTenFourThree_eq {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ shapeTenFourThree) (h₂ : c₂ ∈ shapeTenFourThree) (hne : c₁ ≠ c₂) :
    sortingGtCount shapeTenFourThree c₁ c₂ = gtCount1043 c₁ c₂ := by
  have hcol : shapeTenFourThree.colLen 0 ≤ 3 :=
    YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  obtain ⟨hr0, hr1, hr2, -⟩ := rowLen_shapeTenFourThree
  rw [sortingGtCount_eq_sum_subdiagrams h₁ h₂ hne]
  let P : YoungDiagram → Prop := fun ν ↦ ν.IsCorner c₁ ∧ c₂ ∈ ν
  let F : YoungDiagram → ℕ := fun ν ↦
    standardCount (ν.erase c₁) * ν.skewStandardCount shapeTenFourThree
  change ∑ ν ∈ shapeTenFourThree.subdiagrams.filter P, F ν = _
  rw [sum_subdiagrams_of_colLen_le_three hcol P F, hr0, hr1, hr2, Finset.sum_filter]
  dsimp only [subRowTriples, gtCount1043]
  rw [Finset.sum_biUnion]
  · simp_rw [← sum_range_eq_listSum]
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by simpa using h)]
      refine Finset.sum_congr rfl fun u₂ hu₂ ↦ ?_
      have h₁_le : u₁ ≤ u₀ ∧ u₁ ≤ 4 := le_min_iff.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu₁))
      have h₂_le : u₂ ≤ u₁ ∧ u₂ ≤ 3 := le_min_iff.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu₂))
      have hiff : P (tripleToDiagram u₀ u₁ u₂) ↔
          (isCornerTriple u₀ u₁ u₂ c₁ && memTriple u₀ u₁ u₂ c₂) = true := by
        dsimp only [P]
        rw [Bool.and_eq_true, isCorner_tripleToDiagram_iff h₁_le.1 h₂_le.1,
          mem_tripleToDiagram_iff h₁_le.1 h₂_le.1]
      by_cases hp : P (tripleToDiagram u₀ u₁ u₂)
      · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
        dsimp only [F]
        rw [standardCount_erase_tripleToDiagram h₁_le.1 h₂_le.1 hp.1,
          skewStandardCount_shapeTenFourThree h₁_le.1 h₂_le.1]
      · have hnp : ¬ (isCornerTriple u₀ u₁ u₂ c₁ && memTriple u₀ u₁ u₂ c₂) = true :=
          fun h ↦ hp (hiff.mpr h)
        rw [ite_eq_right hp, ite_eq_right hnp]
    · intro x₁ _ y₁ _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨_, _, hz1⟩ := Finset.mem_image.mp hz1
      obtain ⟨_, _, hz2⟩ := Finset.mem_image.mp hz2
      exact hxy (by subst hz1; exact (Prod.mk.inj (Prod.mk.inj hz2).2).1.symm)
  · intro x₀ _ y₀ _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_biUnion, Finset.mem_image] at hz1 hz2
    obtain ⟨_, _, _, _, rfl⟩ := hz1
    obtain ⟨_, _, _, _, hz2⟩ := hz2
    exact hxy (Prod.mk.inj hz2).1.symm

/-- On `shapeTenFourThree = (10, 4, 3)`, the sorting probability between `[1, 5]` (`(0, 4)`) and
`[3, 1]` (`(2, 0)`) is `-1 / 273` (`main.tex` lines 371–374). -/
theorem sortingProb_tenFourThree_cell15_cell31 :
    sortingProb shapeTenFourThree (0, 4) (2, 0) = -1 / 273 := by
  have h₁ : (0, 4) ∈ shapeTenFourThree := by rw [mem_shapeTenFourThree_iff]; decide
  have h₂ : (2, 0) ∈ shapeTenFourThree := by rw [mem_shapeTenFourThree_iff]; decide
  have hne : ((0, 4) : ℕ × ℕ) ≠ (2, 0) := by decide
  have hgt : gtCount1043 (0, 4) (2, 0) = 64736 := by decide
  rw [sortingProb_eq_two_mul_sub_one h₁ h₂ hne,
    sortingGtCount_shapeTenFourThree_eq h₁ h₂ hne, hgt,
    shapeTenFourThree_card_and_pairs.2.2]
  norm_num

private theorem abs_sortingProb_gt_of_le_col {i₁ j₀ j₁ : ℕ} {c₂ : ℕ × ℕ}
    (hj₀ : (i₁, j₀) ∈ shapeTenFourThree) (hc₂ : c₂ ∈ shapeTenFourThree)
    (hne₀ : (i₁, j₀) ≠ c₂) (hle : j₁ ≤ j₀) (hlt : gtCount1043 (i₁, j₀) c₂ < 64736) :
    (1 : ℚ) / 273 < |sortingProb shapeTenFourThree (i₁, j₁) c₂| := by
  have hmono := sortingProb_mono hj₀ hc₂ (Prod.mk_le_mk.mpr ⟨le_rfl, hle⟩) le_rfl
  have hsp₀ : sortingProb shapeTenFourThree (i₁, j₀) c₂ < -1 / 273 := by
    rw [sortingProb_eq_two_mul_sub_one hj₀ hc₂ hne₀,
      sortingGtCount_shapeTenFourThree_eq hj₀ hc₂ hne₀, shapeTenFourThree_card_and_pairs.2.2]
    have hq : (gtCount1043 (i₁, j₀) c₂ : ℚ) ≤ 64735 := by exact_mod_cast Nat.le_sub_one_of_lt hlt
    linarith
  have hneg : sortingProb shapeTenFourThree (i₁, j₁) c₂ < -1 / 273 := hmono.trans_lt hsp₀
  rw [abs_of_neg (by linarith)]; linarith

private theorem abs_sortingProb_gt_of_col_le {i₁ j₀ j₁ : ℕ} {c₂ : ℕ × ℕ}
    (hj₀ : (i₁, j₀) ∈ shapeTenFourThree) (hj₁ : (i₁, j₁) ∈ shapeTenFourThree)
    (hc₂ : c₂ ∈ shapeTenFourThree) (hne₀ : (i₁, j₀) ≠ c₂) (hle : j₀ ≤ j₁)
    (hgt : 65212 < gtCount1043 (i₁, j₀) c₂) :
    (1 : ℚ) / 273 < |sortingProb shapeTenFourThree (i₁, j₁) c₂| := by
  have hmono := sortingProb_mono hj₁ hc₂ (Prod.mk_le_mk.mpr ⟨le_rfl, hle⟩) le_rfl
  have hsp₀ : (1 : ℚ) / 273 < sortingProb shapeTenFourThree (i₁, j₀) c₂ := by
    rw [sortingProb_eq_two_mul_sub_one hj₀ hc₂ hne₀,
      sortingGtCount_shapeTenFourThree_eq hj₀ hc₂ hne₀, shapeTenFourThree_card_and_pairs.2.2]
    have hq : (65213 : ℚ) ≤ (gtCount1043 (i₁, j₀) c₂ : ℚ) := by exact_mod_cast hgt
    linarith
  have hpos : (1 : ℚ) / 273 < sortingProb shapeTenFourThree (i₁, j₁) c₂ := hsp₀.trans_le hmono
  rw [abs_of_pos (by linarith)]; exact hpos

private theorem incomp_tenFourThree_lower_bound {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ shapeTenFourThree) (h₂ : c₂ ∈ shapeTenFourThree)
    (hi : c₁.1 < c₂.1) (hj : c₂.2 < c₁.2) :
    (c₁ = (0, 4) ∧ c₂ = (2, 0)) ∨
      (1 : ℚ) / 273 < |sortingProb shapeTenFourThree c₁ c₂| := by
  rcases c₁ with ⟨i₁, j₁⟩; rcases c₂ with ⟨i₂, j₂⟩
  dsimp only at hi hj
  have mem0 : ∀ col < 10, (0, col) ∈ shapeTenFourThree := fun col hcol ↦
    mem_shapeTenFourThree_iff.mpr (Or.inl ⟨rfl, hcol⟩)
  have mem1 : ∀ col < 4, (1, col) ∈ shapeTenFourThree := fun col hcol ↦
    mem_shapeTenFourThree_iff.mpr (Or.inr (Or.inl ⟨rfl, hcol⟩))
  have mem2 : ∀ col < 3, (2, col) ∈ shapeTenFourThree := fun col hcol ↦
    mem_shapeTenFourThree_iff.mpr (Or.inr (Or.inr ⟨rfl, hcol⟩))
  have splitRow : ∀ r₁ c₂ j₀, (r₁, j₀) ∈ shapeTenFourThree →
      (r₁, j₀ + 1) ∈ shapeTenFourThree → c₂ ∈ shapeTenFourThree →
      (r₁, j₀) ≠ c₂ → (r₁, j₀ + 1) ≠ c₂ →
      gtCount1043 (r₁, j₀) c₂ < 64736 → 65212 < gtCount1043 (r₁, j₀ + 1) c₂ →
      (r₁, j₁) ∈ shapeTenFourThree →
      (1 : ℚ) / 273 < |sortingProb shapeTenFourThree (r₁, j₁) c₂| :=
    fun r₁ c₂ j₀ hm0 hm1 hc2 hne0 hne1 hlo hhi hm ↦
      if h : j₁ ≤ j₀ then abs_sortingProb_gt_of_le_col hm0 hc2 hne0 h hlo
      else abs_sortingProb_gt_of_col_le hm1 hm hc2 hne1 (by omega) hhi
  rcases mem_shapeTenFourThree_iff.mp h₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, -⟩
  · rcases mem_shapeTenFourThree_iff.mp h₂ with ⟨rfl, -⟩ | ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩
    · omega
    · interval_cases j₂
      · exact Or.inr (splitRow 0 (1, 0) 1 (mem0 1 (by decide)) (mem0 2 (by decide))
          (mem1 0 (by decide)) (by decide) (by decide) (by decide) (by decide) h₁)
      · exact Or.inr (splitRow 0 (1, 1) 3 (mem0 3 (by decide)) (mem0 4 (by decide))
          (mem1 1 (by decide)) (by decide) (by decide) (by decide) (by decide) h₁)
      · exact Or.inr (splitRow 0 (1, 2) 5 (mem0 5 (by decide)) (mem0 6 (by decide))
          (mem1 2 (by decide)) (by decide) (by decide) (by decide) (by decide) h₁)
      · exact Or.inr (splitRow 0 (1, 3) 7 (mem0 7 (by decide)) (mem0 8 (by decide))
          (mem1 3 (by decide)) (by decide) (by decide) (by decide) (by decide) h₁)
    · interval_cases j₂
      · by_cases h3 : j₁ ≤ 3
        · exact Or.inr (abs_sortingProb_gt_of_le_col (mem0 3 (by decide)) (mem2 0 (by decide))
            (by decide) h3 (by decide))
        · by_cases h4 : j₁ = 4
          · subst h4; exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (abs_sortingProb_gt_of_col_le (mem0 5 (by decide)) h₁
              (mem2 0 (by decide)) (by decide) (by omega) (by decide))
      · exact Or.inr (splitRow 0 (2, 1) 6 (mem0 6 (by decide)) (mem0 7 (by decide))
          (mem2 1 (by decide)) (by decide) (by decide) (by decide) (by decide) h₁)
      · exact Or.inr (splitRow 0 (2, 2) 8 (mem0 8 (by decide)) (mem0 9 (by decide))
          (mem2 2 (by decide)) (by decide) (by decide) (by decide) (by decide) h₁)
  · rcases mem_shapeTenFourThree_iff.mp h₂ with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, hj₂⟩
    · omega
    · omega
    · interval_cases j₂
      · exact Or.inr (splitRow 1 (2, 0) 1 (mem1 1 (by decide)) (mem1 2 (by decide))
          (mem2 0 (by decide)) (by decide) (by decide) (by decide) (by decide) h₁)
      · exact Or.inr (splitRow 1 (2, 1) 2 (mem1 2 (by decide)) (mem1 3 (by decide))
          (mem2 1 (by decide)) (by decide) (by decide) (by decide) (by decide) h₁)
      · exact Or.inr (abs_sortingProb_gt_of_le_col (mem1 3 (by decide)) (mem2 2 (by decide))
          (by decide) (by omega) (by decide))
  · rcases mem_shapeTenFourThree_iff.mp h₂ with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega

private theorem tenFourThree_pair_dichotomy {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ shapeTenFourThree) (h₂ : c₂ ∈ shapeTenFourThree) (hne : c₁ ≠ c₂) :
    ((c₁ = (0, 4) ∧ c₂ = (2, 0)) ∨ (c₁ = (2, 0) ∧ c₂ = (0, 4))) ∨
      (1 : ℚ) / 273 < |sortingProb shapeTenFourThree c₁ c₂| := by
  by_cases hcomp : c₁ ≤ c₂ ∨ c₂ ≤ c₁
  · right; rw [abs_sortingProb_eq_one_of_comparable h₁ h₂ hne hcomp]; norm_num
  · push Not at hcomp
    rw [Prod.mk_le_mk, Prod.mk_le_mk] at hcomp
    have hincomp : (c₁.1 < c₂.1 ∧ c₂.2 < c₁.2) ∨ (c₂.1 < c₁.1 ∧ c₁.2 < c₂.2) := by omega
    rcases hincomp with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact (incomp_tenFourThree_lower_bound h₁ h₂ hi hj).imp_left Or.inl
    · rcases incomp_tenFourThree_lower_bound h₂ h₁ hi hj with ⟨hc2, hc1⟩ | hgt
      · exact Or.inl (Or.inr ⟨hc1, hc2⟩)
      · rw [sortingProb_swap shapeTenFourThree c₂ c₁, abs_neg]; exact Or.inr hgt

/-- **Exact minimal absolute sorting probability for `(10, 4, 3)`** (`main.tex` line 371):
`minAbsSortingProb shapeTenFourThree = 1 / 273`. -/
theorem minAbsSortingProb_tenFourThree :
    minAbsSortingProb shapeTenFourThree = 1 / 273 := by
  have h₁ : (0, 4) ∈ shapeTenFourThree := by rw [mem_shapeTenFourThree_iff]; decide
  have h₂ : (2, 0) ∈ shapeTenFourThree := by rw [mem_shapeTenFourThree_iff]; decide
  have habs : |sortingProb shapeTenFourThree (0, 4) (2, 0)| = 1 / 273 := by
    rw [sortingProb_tenFourThree_cell15_cell31]; norm_num
  apply le_antisymm
  · rw [← habs]; exact minAbsSortingProb_le h₁ h₂ (by decide)
  · have hcard : 2 ≤ shapeTenFourThree.card := by
      rw [shapeTenFourThree_card_and_pairs.1]; decide
    obtain ⟨d₁, hd₁, d₂, hd₂, hdne, hmin⟩ := exists_eq_minAbsSortingProb hcard
    rw [← hmin]
    rcases tenFourThree_pair_dichotomy hd₁ hd₂ hdne with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hgt
    · rw [habs]
    · rw [sortingProb_swap shapeTenFourThree (0, 4) (2, 0), abs_neg, habs]
    · exact hgt.le

/-- **Unique achieving pair for `MinPr([10, 4, 3])`** (`main.tex` lines 371–374): among all
distinct cells `c₁, c₂ ∈ shapeTenFourThree`, `|sortingProb shapeTenFourThree c₁ c₂| = 1 / 273`
holds if and only if `{c₁, c₂} = {(0, 4), (2, 0)}` (1-based `{[1, 5], [3, 1]}`). -/
theorem minAbsSortingProb_tenFourThree_achievers {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ shapeTenFourThree) (h₂ : c₂ ∈ shapeTenFourThree) (hne : c₁ ≠ c₂) :
    |sortingProb shapeTenFourThree c₁ c₂| = 1 / 273 ↔
      (c₁ = (0, 4) ∧ c₂ = (2, 0)) ∨ (c₁ = (2, 0) ∧ c₂ = (0, 4)) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases tenFourThree_pair_dichotomy h₁ h₂ hne with hchamp | hgt
    · exact hchamp
    · linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [sortingProb_tenFourThree_cell15_cell31]; norm_num
    · rw [sortingProb_swap shapeTenFourThree (0, 4) (2, 0), abs_neg,
        sortingProb_tenFourThree_cell15_cell31]; norm_num

/-- Erratum witness for `main.tex` line 373: the minimal absolute
sorting probability on `(10, 4, 3)` is `1 / 273` (matching the Maple output on line 371), not the
prose typo `1 / 127`. -/
theorem minAbsSortingProb_tenFourThree_ne_erratum :
    minAbsSortingProb shapeTenFourThree ≠ 1 / 127 := by
  rw [minAbsSortingProb_tenFourThree]
  norm_num

end Papers.arxiv_2303_17023
