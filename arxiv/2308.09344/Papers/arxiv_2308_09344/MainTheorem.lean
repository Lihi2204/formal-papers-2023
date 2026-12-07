module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Bao, Giulio Cerbai, Yunseo
   Choi, Katelyn Gan, Owen Zhang, "On a conjecture on pattern-avoiding machines",
   arXiv:2308.09344 (v2), https://arxiv.org/abs/2308.09344. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09344.Machine132And321
public import Papers.arxiv_2308_09344.WestEnumeration
public import Papers.arxiv_2308_09344.DyckBijection
public import Papers.arxiv_2308_09344.Machine123And321Enum
public import PaperLib.RingTheory.PowerSeries.Sqrt

import Mathlib.Tactic.LinearCombination

/-!
# Main Enumeration Theorems for Pattern-Avoiding Two-Stack Machines

Synthesizes the end-to-end bijective, recurrence, Dyck-path, and generating-series
characterizations of `(132, 321)`-sortable permutations alongside the complete closed-form
enumeration of `(123, 321)`-sortable permutations, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.09344».sort132_321_equiv_avoids132_123Star`,
  `Papers.«arxiv-2308.09344».sort132_321_equiv_avoids132_123Star_def`,
  `Papers.«arxiv-2308.09344».sort132_321_equiv_avoids132_123Star_apply_val`,
  `Papers.«arxiv-2308.09344».sort132_321_equiv_avoids132_123Star_symm_apply_val`, and
  `Papers.«arxiv-2308.09344».card_sort132_321_eq_gSeq`: explicit equivalence
  `Sort_n(132, 321) ≃ Av_n(132, 123*)` via West's bijection and equality
  `|Sort_n(132, 321)| = gSeq n`.
- `Papers.«arxiv-2308.09344».theorem_main` and
  `Papers.«arxiv-2308.09344».card_sort132_321_recurrence`: equality
  `|Sort_n(132, 321)| = a102407 n` with OEIS A102407 and the direct convolution recurrence on
  `|Sort_n(132, 321)|` for `n ≥ 2`.
- `Papers.«arxiv-2308.09344».card_dyckWord_avoidsDudu_eq_a102407`: equality between the number of
  `dudu`-avoiding Dyck words of semilength `n` and `a102407 n`.
- `Papers.«arxiv-2308.09344».sort132_321_series`,
  `Papers.«arxiv-2308.09344».sort132_321_series_def`,
  `Papers.«arxiv-2308.09344».coeff_sort132_321_series`,
  `Papers.«arxiv-2308.09344».sort132_321_series_eq_gSeries`,
  `Papers.«arxiv-2308.09344».sort132_321_series_quadratic_eq`, and
  `Papers.«arxiv-2308.09344».sort132_321_series_eq_posSqrt`: ordinary generating function of
  `|Sort_n(132, 321)|`, its quadratic functional equation, and its closed-form expression in terms
  of `PowerSeries.posSqrt`.
- `Papers.«arxiv-2308.09344».card_sort132_321_table`: exact values `1, 2, 4, 10, 26, 72, 206, 606`
  of `|Sort_n(132, 321)|` for `n = 1, ..., 8`.
- `Papers.«arxiv-2308.09344».card_sort123_321_closed_form` and
  `Papers.«arxiv-2308.09344».card_sort123_321_five`: complete piecewise closed-form formula for
  `|Sort_n(123, 321)|` for all `n ≥ 1` and intended-domain evaluation at `n = 5`.

## Source correspondence

Corresponds to Christopher Bao, Giulio Cerbai, Yunseo Choi, Katelyn Gan, and Owen Zhang,
*On a conjecture on pattern-avoiding machines*, `arXiv:2308.09344v2`
(`paper_single_file.tex`):
- Theorem 1.1 (`\label{main}`, lines 315–317) and its proof (`paper_single_file.tex:606–621`):
  `sort132_321_equiv_avoids132_123Star`, `card_sort132_321_eq_gSeq`, `theorem_main`,
  `card_sort132_321_recurrence`, `sort132_321_series`, `sort132_321_series_eq_gSeries`,
  `sort132_321_series_quadratic_eq`, and `sort132_321_series_eq_posSqrt`.
- Section 3.1 (`\label{Dyck}`, lines 625 and 753): `card_dyckWord_avoidsDudu_eq_a102407`
  (bridging `card_sort132_321_eq_card_dyckWord_avoidsDudu` and `theorem_main`).
- Table 2 (`\label{iplenum}`, lines 307–308): `card_sort132_321_table` and
  `card_sort123_321_closed_form`.
- Theorem 1.2 (`\label{secondary}`, lines 323–325 and 866–869): `card_sort123_321_closed_form`
  (combining `card_sort123_321_le_three` and `theorem_secondary`) and `card_sort123_321_five`.
-/

public section

namespace Papers.arxiv_2308_09344

open Equiv (Perm)
open Equiv.Perm PatternPerm MeshPattern

/-! ### Equivalence and Enumeration for `Sort_n(132, 321)` -/

/-- Explicit equivalence between `(132, 321)`-sortable permutations of `Fin n` and permutations
of `Fin n` avoiding `132` and the bivincular mesh pattern `123*`, obtained by composing the
pattern-avoidance characterization of `Sort_n(132, 321)` with the restriction of West's
bijection. -/
def sort132_321_equiv_avoids132_123Star (n : ℕ) :
    {ω : Perm (Fin n) // ω ∈ pairMachineSortable n perm132 perm321} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern perm132 ∧ ω.AvoidsMeshPattern perm123Star} :=
  (Equiv.subtypeEquivRight fun ω ↦ by
    rw [sort132_321_eq_avoids_perm123_perm132Star n]
    simp).trans (westBijectionRestrict132Star n)

/-- Definitional expansion of `sort132_321_equiv_avoids132_123Star` as the composition of the
`Av_n(123, 132*)` subtype equivalence with `westBijectionRestrict132Star`. -/
theorem sort132_321_equiv_avoids132_123Star_def (n : ℕ) :
    sort132_321_equiv_avoids132_123Star n =
      (Equiv.subtypeEquivRight fun ω ↦ by
        rw [sort132_321_eq_avoids_perm123_perm132Star n]
        simp).trans (westBijectionRestrict132Star n) := by
  rfl

/-- Underlying permutation of `sort132_321_equiv_avoids132_123Star n x` via `westBijection n`. -/
@[simp, grind =]
theorem sort132_321_equiv_avoids132_123Star_apply_val (n : ℕ)
    (x : {ω : Perm (Fin n) // ω ∈ pairMachineSortable n perm132 perm321}) :
    (sort132_321_equiv_avoids132_123Star n x).1 =
      (westBijection n ⟨x.1, avoids_perm123_of_mem_sort132_321 x.2⟩).1 := by
  rfl

/-- Underlying permutation of `(sort132_321_equiv_avoids132_123Star n).symm y` via
`(westBijection n).symm`. -/
@[simp, grind =]
theorem sort132_321_equiv_avoids132_123Star_symm_apply_val (n : ℕ)
    (y : {ω : Perm (Fin n) // ω.AvoidsPattern perm132 ∧ ω.AvoidsMeshPattern perm123Star}) :
    ((sort132_321_equiv_avoids132_123Star n).symm y).1 =
      ((westBijection n).symm ⟨y.1, y.2.1⟩).1 := by
  rfl

/-- For every `n : ℕ`, the number of `(132, 321)`-sortable permutations of `Fin n` equals
`gSeq n = |Av_n(132, 123*)|`. -/
theorem card_sort132_321_eq_gSeq (n : ℕ) :
    (pairMachineSortable n perm132 perm321).card = gSeq n := by
  rw [← Fintype.card_coe, Fintype.card_congr (sort132_321_equiv_avoids132_123Star n),
    Fintype.card_subtype]
  rfl

/-- For every `n : ℕ`, the number of `(132, 321)`-sortable permutations of `Fin n` equals the
`n`-th OEIS A102407 term `a102407 n`. -/
theorem theorem_main (n : ℕ) :
    (pairMachineSortable n perm132 perm321).card = a102407 n :=
  (card_sort132_321_eq_gSeq n).trans (gSeq_eq_a102407 n)

/-- Direct convolution recurrence satisfied by `|Sort_n(132, 321)|` for every `n ≥ 2`:
`|Sort_n(132, 321)| + |Sort_{n-1}(132, 321)| =`
`∑_{i < n} |Sort_i(132, 321)| · |Sort_{n-1-i}(132, 321)| + |Sort_{n-2}(132, 321)|`. -/
theorem card_sort132_321_recurrence {n : ℕ} (hn : 2 ≤ n) :
    (pairMachineSortable n perm132 perm321).card +
        (pairMachineSortable (n - 1) perm132 perm321).card =
      ∑ i ∈ Finset.range n,
        (pairMachineSortable i perm132 perm321).card *
          (pairMachineSortable (n - 1 - i) perm132 perm321).card +
        (pairMachineSortable (n - 2) perm132 perm321).card := by
  simp only [card_sort132_321_eq_gSeq]
  exact gSeq_recurrence hn

/-- For every `n : ℕ`, the number of `dudu`-avoiding Dyck words of semilength `n` equals the
`n`-th OEIS A102407 term `a102407 n`. -/
theorem card_dyckWord_avoidsDudu_eq_a102407 (n : ℕ) :
    Fintype.card {p : DyckWord // p.semilength = n ∧ AvoidsDudu p} = a102407 n :=
  (card_sort132_321_eq_card_dyckWord_avoidsDudu n).symm.trans (theorem_main n)

/-! ### Ordinary Generating Function for `Sort_n(132, 321)` -/

/-- Ordinary generating function `∑_{n ≥ 0} |Sort_n(132, 321)| X^n` over `ℚ` for the number of
`(132, 321)`-sortable permutations. -/
noncomputable def sort132_321_series : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ((pairMachineSortable n perm132 perm321).card : ℚ)

/-- Definitional expansion of `sort132_321_series` via `PowerSeries.mk`. -/
theorem sort132_321_series_def :
    sort132_321_series =
      PowerSeries.mk fun n ↦ ((pairMachineSortable n perm132 perm321).card : ℚ) := by
  rfl

/-- The degree-`n` coefficient of `sort132_321_series` is `|Sort_n(132, 321)|` cast to `ℚ`. -/
@[simp, grind =]
theorem coeff_sort132_321_series (n : ℕ) :
    PowerSeries.coeff n sort132_321_series =
      ((pairMachineSortable n perm132 perm321).card : ℚ) := by
  exact PowerSeries.coeff_mk n _

/-- The generating series `sort132_321_series` of `|Sort_n(132, 321)|` coincides with the
generating series `gSeries` of `|Av_n(132, 123*)|`. -/
theorem sort132_321_series_eq_gSeries : sort132_321_series = gSeries := by
  ext n
  rw [coeff_sort132_321_series, coeff_gSeries, card_sort132_321_eq_gSeq]

/-- Quadratic functional equation
`X · S(X)^2 + (X^2 - X - 1) · S(X) + (X + 1) = 0` satisfied by `sort132_321_series`. -/
theorem sort132_321_series_quadratic_eq :
    PowerSeries.X * sort132_321_series ^ 2 +
      (PowerSeries.X ^ 2 - PowerSeries.X - 1) * sort132_321_series +
      (PowerSeries.X + 1) = 0 := by
  rw [sort132_321_series_eq_gSeries]
  exact gSeries_quadratic_eq

/-- Closed-form formal square-root identity
`2 X · S(X) = (1 + X - X^2) - √(1 - 2X - 5X^2 - 2X^3 + X^4)` in `PowerSeries ℚ` for
`sort132_321_series`, expressed via the canonical unit-constant-term square root
`PowerSeries.posSqrt`. -/
theorem sort132_321_series_eq_posSqrt :
    2 * PowerSeries.X * sort132_321_series =
      (1 + PowerSeries.X - PowerSeries.X ^ 2) -
        PowerSeries.posSqrt
          (1 - 2 * PowerSeries.X - 5 * PowerSeries.X ^ 2 -
            2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) := by
  rw [sort132_321_series_eq_gSeries]
  have hsqrt :
      1 + PowerSeries.X - PowerSeries.X ^ 2 - 2 * PowerSeries.X * gSeries =
        PowerSeries.posSqrt
          (1 - 2 * PowerSeries.X - 5 * PowerSeries.X ^ 2 -
            2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) :=
    PowerSeries.eq_posSqrt_of_sq_eq (by simp) gSeries_discriminant_eq
  linear_combination -hsqrt

/-- Initial values `|Sort_n(132, 321)| = 1, 2, 4, 10, 26, 72, 206, 606` for `n = 1, ..., 8`. -/
theorem card_sort132_321_table :
    (pairMachineSortable 1 perm132 perm321).card = 1 ∧
      (pairMachineSortable 2 perm132 perm321).card = 2 ∧
      (pairMachineSortable 3 perm132 perm321).card = 4 ∧
      (pairMachineSortable 4 perm132 perm321).card = 10 ∧
      (pairMachineSortable 5 perm132 perm321).card = 26 ∧
      (pairMachineSortable 6 perm132 perm321).card = 72 ∧
      (pairMachineSortable 7 perm132 perm321).card = 206 ∧
      (pairMachineSortable 8 perm132 perm321).card = 606 := by
  simp only [card_sort132_321_eq_gSeq]
  exact ⟨gSeq_one, gSeq_two, gSeq_three, gSeq_four,
    gSeq_five, gSeq_six, gSeq_seven, gSeq_eight⟩

/-! ### Complete Enumeration for `Sort_n(123, 321)` -/

/-- Complete closed-form count of `(123, 321)`-sortable permutations of `Fin n` for every `n ≥ 1`:
`2 ^ (n - 1)` when `1 ≤ n ≤ 3`, and `7 * 2 ^ (n - 4)` when `n ≥ 4`. -/
theorem card_sort123_321_closed_form {n : ℕ} (hn : 1 ≤ n) :
    (pairMachineSortable n perm123 perm321).card =
      if n ≤ 3 then 2 ^ (n - 1) else 7 * 2 ^ (n - 4) := by
  split_ifs with h3
  · exact card_sort123_321_le_three hn h3
  · exact theorem_secondary (by omega)

/-- Concrete evaluation `|Sort_5(123, 321)| = 14` in the `n ≥ 5` doubling regime. -/
theorem card_sort123_321_five :
    (pairMachineSortable 5 perm123 perm321).card = 14 := by
  rw [theorem_secondary (by decide)]
  norm_num

end Papers.arxiv_2308_09344
