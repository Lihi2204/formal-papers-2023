module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike R Jeffrey, "Elementary catastrophes
   underlying bifurcations of vector fields and PDEs", arXiv:2310.14818,
   https://arxiv.org/abs/2310.14818v1, DOI: https://doi.org/10.1088/1361-6544/ad5637. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2310_14818.ThomBoardman

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Condition Counting and Thom–Boardman Minor Growth

Formalization of condition counting for non-full-subrank `\mathcal{B}_{m+1, K}` systems and
Appendix A Thom–Boardman minor recurrences, Table 1 evaluations, and superfactorial lower bounds
from Mike R. Jeffrey, *Elementary catastrophes
underlying bifurcations of vector fields and PDEs* (`arXiv:2310.14818v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2310_14818.geomSum_card_tuples`,
  `Papers.arxiv_2310_14818.geomSum_card_tuples_rat`,
  `Papers.arxiv_2310_14818.geomSum_card_tuples_real`: geometric sum `(1 - n^r) / (1 - n)` for
  the total number of `\mathcal{B}_{i, K(i-1)}` conditions when full subrank fails.
* `Papers.arxiv_2310_14818.tbTotalCount`, `Papers.arxiv_2310_14818.tbTotalCount_def`,
  `Papers.arxiv_2310_14818.tbTotalCount_zero`, `Papers.arxiv_2310_14818.tbTotalCount_succ`,
  `Papers.arxiv_2310_14818.tbStageCount`, `Papers.arxiv_2310_14818.tbStageCount_def`,
  `Papers.arxiv_2310_14818.tbStageCount_zero`, `Papers.arxiv_2310_14818.tbStageCount_succ`,
  `Papers.arxiv_2310_14818.tbMinorSum`, `Papers.arxiv_2310_14818.tbMinorSum_def`,
  `Papers.arxiv_2310_14818.tbMinorSum_apply`,
  `Papers.arxiv_2310_14818.tbTotalCount_eq_add_minorSum`,
  `Papers.arxiv_2310_14818.tbTotalCount_eq_tbHeight`,
  `Papers.arxiv_2310_14818.tbTotalCount_corank1_eq_tbHeight`,
  `Papers.arxiv_2310_14818.tbMinorSum_ne_tbTotalCount`,
  `Papers.arxiv_2310_14818.tbMinorSum_one_one_counterexample`: Thom–Boardman stage minor counts
  `N_j`, cumulative minor counts `\mathcal{N}(r) = \sum_{j=1}^r N_j`, total equation counts
  `n + \sum_{j=1}^r N_j`, bridge to `tbHeight`, and their strict discrepancy for `n ≥ 1`.
* `Papers.arxiv_2310_14818.tbTotalCount_corank1_step`,
  `Papers.arxiv_2310_14818.tbTotalCount_one`,
  `Papers.arxiv_2310_14818.tbTotalCount_one_table`,
  `Papers.arxiv_2310_14818.tbTotalCount_two_table`,
  `Papers.arxiv_2310_14818.tbTotalCount_three_table`,
  `Papers.arxiv_2310_14818.tbTotalCount_four_table`: corank-one recurrence and exact Table 1
  top-subtable evaluations for `n = 1..4` and `r = 1..5`.
* `Papers.arxiv_2310_14818.underlyingCatastropheCount`,
  `Papers.arxiv_2310_14818.underlyingCatastropheCount_def`,
  `Papers.arxiv_2310_14818.underlyingCatastropheCount_apply`,
  `Papers.arxiv_2310_14818.underlyingCatastropheCount_table`: total equation count `n + r` for
  underlying catastrophes and exact Table 1 bottom-subtable evaluations (`n = 1..4`, `r = 1..5`).
* `Papers.arxiv_2310_14818.factorial_succ_le_tbTotalCount`,
  `Papers.arxiv_2310_14818.factorial_le_tbTotalCount`,
  `Papers.arxiv_2310_14818.factorial_succ_le_tbTotalCount_of_three_le`,
  `Papers.arxiv_2310_14818.tbTotalCount_superfactorial`: factorial and superfactorial growth
  bounds for corank-one Thom–Boardman equation counts when `n ≥ 2`.

## Source correspondence

* `BG-TB-unifiedR.tex` (`arXiv:2310.14818v1`):
  - Section 3 (line 541): geometric sum `(1 - n^r) / (1 - n)` of `\mathcal{B}_{i, K(i-1)}`
    conditions -> `geomSum_card_tuples`, `geomSum_card_tuples_rat`, `geomSum_card_tuples_real`.
  - Appendix A (`\label{sec:count}`, lines 942–990) and Table 1 (`\label{tab:count}`, lines
    993–1020) -> `tbTotalCount`, `tbStageCount`, `tbMinorSum`, `underlyingCatastropheCount`,
    table evaluations, and `tbTotalCount_superfactorial`.

## Formalization Notes

* Appendix A (line 978) defines `\mathcal{N}(r) = \sum_{j=1}^r N_j`, whereas the top subtable of
  Table 1 (`\label{tab:count}`, lines 999–1002) tabulates `N_0 + \sum_{j=1}^r N_j = n +
  \mathcal{N}(r)` (with `(4, 5)` equal to `3389064862738503046956274404130`), and the bottom
  subtable (lines 1012–1015) tabulates `n + r` total equations rather than `r` determinants alone;
  verified by `tbTotalCount_eq_add_minorSum`, `tbMinorSum_ne_tbTotalCount`,
  `tbMinorSum_one_one_counterexample`, and `underlyingCatastropheCount_table`.
-/

public section

namespace Papers.arxiv_2310_14818

section ConditionCounting

/-- Number of `\mathcal{B}_{m+1, K}` conditions summed over `0 ≤ m < r`. -/
theorem geomSum_card_tuples (n r : ℕ) :
    ∑ m ∈ Finset.range r, Fintype.card (Fin m → Fin n) = ∑ m ∈ Finset.range r, n ^ m := by
  simp [Fintype.card_fin]

/-- Closed-form geometric sum `(1 - n^r)/(1 - n)` in `ℚ` for `n ≠ 1`. -/
theorem geomSum_card_tuples_rat {n : ℕ} (hn : n ≠ 1) (r : ℕ) :
    (∑ m ∈ Finset.range r, (Fintype.card (Fin m → Fin n) : ℚ)) =
      (1 - (n : ℚ) ^ r) / (1 - (n : ℚ)) := by
  have hne : (n : ℚ) ≠ 1 := by exact_mod_cast hn
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, geom_sum_eq hne]
  have : (n : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr hne
  have : (1 : ℚ) - n ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp; ring

/-- Closed-form geometric sum `(1 - n^r)/(1 - n)` in `ℝ` for `n ≠ 1`. -/
theorem geomSum_card_tuples_real {n : ℕ} (hn : n ≠ 1) (r : ℕ) :
    (∑ m ∈ Finset.range r, (Fintype.card (Fin m → Fin n) : ℝ)) =
      (1 - (n : ℝ) ^ r) / (1 - (n : ℝ)) := by
  have hne : (n : ℝ) ≠ 1 := by exact_mod_cast hn
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, geom_sum_eq hne]
  have : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hne
  have : (1 : ℝ) - n ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp; ring

/-- Total Thom–Boardman equation count `n + ∑_{j=1}^r N_j`. -/
def tbTotalCount (n : ℕ) (i : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | r + 1 => tbTotalCount n i r +
      Nat.choose n (n + 1 - i r) * Nat.choose (tbTotalCount n i r) (n + 1 - i r)

/-- Definitional equation for `Papers.arxiv_2310_14818.tbTotalCount`. -/
theorem tbTotalCount_def (n : ℕ) (i : ℕ → ℕ) (r : ℕ) :
    tbTotalCount n i r = match r with
      | 0 => n
      | k + 1 => tbTotalCount n i k +
          Nat.choose n (n + 1 - i k) * Nat.choose (tbTotalCount n i k) (n + 1 - i k) := by
  cases r <;> rfl

/-- Base case `r = 0` of `Papers.arxiv_2310_14818.tbTotalCount`. -/
@[simp, grind =]
theorem tbTotalCount_zero (n : ℕ) (i : ℕ → ℕ) : tbTotalCount n i 0 = n := by rfl

/-- Recursive step of `Papers.arxiv_2310_14818.tbTotalCount`. -/
@[simp, grind =]
theorem tbTotalCount_succ (n : ℕ) (i : ℕ → ℕ) (r : ℕ) :
    tbTotalCount n i (r + 1) = tbTotalCount n i r +
      Nat.choose n (n + 1 - i r) * Nat.choose (tbTotalCount n i r) (n + 1 - i r) := by rfl

/-- Stage count `N_j` of new minors in the Thom–Boardman procedure. -/
def tbStageCount (n : ℕ) (i : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => Nat.choose n (n + 1 - i j) * Nat.choose (tbTotalCount n i j) (n + 1 - i j)

/-- Definitional equation for `Papers.arxiv_2310_14818.tbStageCount`. -/
theorem tbStageCount_def (n : ℕ) (i : ℕ → ℕ) (j : ℕ) :
    tbStageCount n i j = match j with
      | 0 => n
      | k + 1 => Nat.choose n (n + 1 - i k) * Nat.choose (tbTotalCount n i k) (n + 1 - i k) := by
  cases j <;> rfl

/-- Base case `N_0 = n` of `Papers.arxiv_2310_14818.tbStageCount`. -/
@[simp, grind =]
theorem tbStageCount_zero (n : ℕ) (i : ℕ → ℕ) : tbStageCount n i 0 = n := by rfl

/-- Recursive minor formula `N_{j+1}` of `Papers.arxiv_2310_14818.tbStageCount`. -/
@[simp, grind =]
theorem tbStageCount_succ (n : ℕ) (i : ℕ → ℕ) (j : ℕ) :
    tbStageCount n i (j + 1) =
      Nat.choose n (n + 1 - i j) * Nat.choose (tbTotalCount n i j) (n + 1 - i j) := by rfl

/-- Cumulative minor count `\mathcal{N}(r) = ∑_{j=1}^r N_j`. -/
def tbMinorSum (n : ℕ) (i : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, tbStageCount n i (j + 1)

/-- Definitional equation for `Papers.arxiv_2310_14818.tbMinorSum`. -/
theorem tbMinorSum_def (n : ℕ) (i : ℕ → ℕ) (r : ℕ) :
    tbMinorSum n i r = ∑ j ∈ Finset.range r, tbStageCount n i (j + 1) := by rfl

/-- Evaluation formula for `Papers.arxiv_2310_14818.tbMinorSum`. -/
@[simp, grind =]
theorem tbMinorSum_apply (n : ℕ) (i : ℕ → ℕ) (r : ℕ) :
    tbMinorSum n i r = ∑ j ∈ Finset.range r, tbStageCount n i (j + 1) := by rfl

/-- Total Thom–Boardman count equals `n` plus the cumulative minor sum `\mathcal{N}(r)`. -/
theorem tbTotalCount_eq_add_minorSum (n : ℕ) (i : ℕ → ℕ) (r : ℕ) :
    tbTotalCount n i r = n + tbMinorSum n i r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [tbTotalCount_succ, tbMinorSum_apply, Finset.sum_range_succ,
      tbStageCount_succ, ih, tbMinorSum_apply]
    ring

/-- Exact agreement between `tbTotalCount` and `tbHeight` when all Boardman symbols satisfy
`1 ≤ i k ≤ n`. -/
theorem tbTotalCount_eq_tbHeight (n : ℕ) (i : ℕ → ℕ) :
    ∀ {r : ℕ}, (∀ k < r, 1 ≤ i k ∧ i k ≤ n) →
      tbTotalCount n i r = tbHeight n (fun k : Fin r ↦ i k.val)
  | 0, _ => by simp
  | r + 1, hi => by
    have hir : 1 ≤ i r ∧ i r ≤ n := hi r (Nat.lt_succ_self r)
    have hinit : Fin.init (fun k : Fin (r + 1) ↦ i k.val) = fun k : Fin r ↦ i k.val := by
      ext k; rfl
    rw [tbTotalCount_succ, tbHeight_succ, hinit,
      tbTotalCount_eq_tbHeight n i (fun k hk ↦ hi k (Nat.lt_succ_of_lt hk))]
    simp [Fin.val_last, tbStepCount_apply, hir]

/-- For `1 ≤ n`, corank-one `tbTotalCount n (fun _ ↦ 1) r` equals `tbHeight n (fun _ ↦ 1)`. -/
theorem tbTotalCount_corank1_eq_tbHeight {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    tbTotalCount n (fun _ ↦ 1) r = tbHeight n (fun _ : Fin r ↦ 1) :=
  tbTotalCount_eq_tbHeight n (fun _ ↦ 1) (fun _ _ ↦ ⟨le_rfl, hn⟩)

/-- For every positive dimension `n ≥ 1`, the cumulative minor sum `\mathcal{N}(r)`
strictly differs from the total Thom–Boardman equation count `n + ∑_{j=1}^r N_j`. -/
theorem tbMinorSum_ne_tbTotalCount {n : ℕ} (hn : 1 ≤ n) (i : ℕ → ℕ) (r : ℕ) :
    tbMinorSum n i r ≠ tbTotalCount n i r := by
  rw [tbTotalCount_eq_add_minorSum]
  omega

/-- Concrete `(n, r) = (1, 1)` corank-one discrepancy between `\mathcal{N}(1) = 1` and the
tabulated count `n + \mathcal{N}(1) = 2`. -/
theorem tbMinorSum_one_one_counterexample :
    tbMinorSum 1 (fun _ ↦ 1) 1 = 1 ∧
      tbTotalCount 1 (fun _ ↦ 1) 1 = 2 ∧
      tbMinorSum 1 (fun _ ↦ 1) 1 ≠ tbTotalCount 1 (fun _ ↦ 1) 1 := by
  simp

/-- Total equation count `n + r` (`n` vector-field components plus `r` `\mathcal{B}`-determinants)
for identifying a codimension-`r` underlying catastrophe in dimension `n`. -/
def underlyingCatastropheCount (n r : ℕ) : ℕ := n + r

/-- Definitional equation for `Papers.arxiv_2310_14818.underlyingCatastropheCount`. -/
theorem underlyingCatastropheCount_def (n r : ℕ) :
    underlyingCatastropheCount n r = n + r := by rfl

/-- Evaluation formula for `Papers.arxiv_2310_14818.underlyingCatastropheCount`. -/
@[simp, grind =]
theorem underlyingCatastropheCount_apply (n r : ℕ) :
    underlyingCatastropheCount n r = n + r := by rfl

/-- Tabulated equation counts `n + r` for underlying catastrophes across `n = 1..4` and
`r = 1..5`. -/
theorem underlyingCatastropheCount_table :
    (underlyingCatastropheCount 1 1, underlyingCatastropheCount 1 2,
      underlyingCatastropheCount 1 3, underlyingCatastropheCount 1 4,
      underlyingCatastropheCount 1 5) = (2, 3, 4, 5, 6) ∧
    (underlyingCatastropheCount 2 1, underlyingCatastropheCount 2 2,
      underlyingCatastropheCount 2 3, underlyingCatastropheCount 2 4,
      underlyingCatastropheCount 2 5) = (3, 4, 5, 6, 7) ∧
    (underlyingCatastropheCount 3 1, underlyingCatastropheCount 3 2,
      underlyingCatastropheCount 3 3, underlyingCatastropheCount 3 4,
      underlyingCatastropheCount 3 5) = (4, 5, 6, 7, 8) ∧
    (underlyingCatastropheCount 4 1, underlyingCatastropheCount 4 2,
      underlyingCatastropheCount 4 3, underlyingCatastropheCount 4 4,
      underlyingCatastropheCount 4 5) = (5, 6, 7, 8, 9) := by
  simp

/-- Corank-one recurrence: `T(r + 1) = T(r) + choose (T r) n`. -/
theorem tbTotalCount_corank1_step (n r : ℕ) :
    tbTotalCount n (fun _ ↦ 1) (r + 1) =
      tbTotalCount n (fun _ ↦ 1) r + Nat.choose (tbTotalCount n (fun _ ↦ 1) r) n := by
  simp [Nat.choose_self]

/-- Exact corank-one count for `n = 1`: `tbTotalCount 1 (fun _ ↦ 1) r = 2 ^ r`. -/
theorem tbTotalCount_one (r : ℕ) : tbTotalCount 1 (fun _ ↦ 1) r = 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [tbTotalCount_corank1_step, ih, Nat.choose_one_right, pow_succ]; omega

/-- Tabulated corank-one counts for `n = 1` and `r = 1..5`. -/
theorem tbTotalCount_one_table :
    (tbTotalCount 1 (fun _ ↦ 1) 1, tbTotalCount 1 (fun _ ↦ 1) 2,
      tbTotalCount 1 (fun _ ↦ 1) 3, tbTotalCount 1 (fun _ ↦ 1) 4,
      tbTotalCount 1 (fun _ ↦ 1) 5) = (2, 4, 8, 16, 32) := by simp

/-- Tabulated corank-one counts for `n = 2` and `r = 1..5`. -/
theorem tbTotalCount_two_table :
    (tbTotalCount 2 (fun _ ↦ 1) 1, tbTotalCount 2 (fun _ ↦ 1) 2,
      tbTotalCount 2 (fun _ ↦ 1) 3, tbTotalCount 2 (fun _ ↦ 1) 4,
      tbTotalCount 2 (fun _ ↦ 1) 5) = (3, 6, 21, 231, 26796) := by
  simp only [tbTotalCount_corank1_step, tbTotalCount_zero, Nat.choose_two_right]

private lemma choose_three_eq (m : ℕ) : Nat.choose m 3 = m * (m - 1) * (m - 2) / 6 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp [Nat.descFactorial_succ, Nat.factorial_succ]; ring_nf

private lemma choose_four_eq (m : ℕ) : Nat.choose m 4 = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp [Nat.descFactorial_succ, Nat.factorial_succ]; ring_nf

/-- Tabulated corank-one counts for `n = 3` and `r = 1..5`. -/
theorem tbTotalCount_three_table :
    (tbTotalCount 3 (fun _ ↦ 1) 1, tbTotalCount 3 (fun _ ↦ 1) 2,
      tbTotalCount 3 (fun _ ↦ 1) 3, tbTotalCount 3 (fun _ ↦ 1) 4,
      tbTotalCount 3 (fun _ ↦ 1) 5) = (4, 8, 64, 41728, 12108775752704) := by
  simp only [tbTotalCount_corank1_step, tbTotalCount_zero, choose_three_eq]

/-- Tabulated corank-one counts for `n = 4` and `r = 1..5`, with `≥ 3 * 10^30` bound. -/
theorem tbTotalCount_four_table :
    (tbTotalCount 4 (fun _ ↦ 1) 1, tbTotalCount 4 (fun _ ↦ 1) 2,
      tbTotalCount 4 (fun _ ↦ 1) 3, tbTotalCount 4 (fun _ ↦ 1) 4,
      tbTotalCount 4 (fun _ ↦ 1) 5) =
        (5, 10, 220, 94967015, 3389064862738503046956274404130) ∧
      3 * 10 ^ 30 ≤ tbTotalCount 4 (fun _ ↦ 1) 5 := by
  simp only [tbTotalCount_corank1_step, tbTotalCount_zero, choose_four_eq]; norm_num

private lemma choose_two_le_choose {a n : ℕ} (hn : 2 ≤ n) (han : 2 * n ≤ a) :
    a * (a - 1) / 2 ≤ Nat.choose a n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (by omega : 2 ≤ k + 1) with h | h
    · rw [← h, Nat.choose_two_right]
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma tbTotalCount_corank1_two (n : ℕ) : tbTotalCount n (fun _ ↦ 1) 2 = 2 * n + 2 := by
  simp only [tbTotalCount_corank1_step, tbTotalCount_zero]
  rw [Nat.choose_self, Nat.choose_succ_self_right]; omega

private lemma tbTotalCount_corank1_quad {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    let T := tbTotalCount n (fun _ ↦ 1) r
    T + T * (T - 1) / 2 ≤ tbTotalCount n (fun _ ↦ 1) (r + 1) := by
  have hge : ∀ k, 2 ≤ k → 2 * n ≤ tbTotalCount n (fun _ ↦ 1) k := by
    intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; induction d with
    | zero => rw [tbTotalCount_corank1_two]; omega
    | succ d ih => rw [show d + 1 + 2 = d + 2 + 1 by omega, tbTotalCount_corank1_step]; omega
  rw [tbTotalCount_corank1_step]; exact Nat.add_le_add_left (choose_two_le_choose hn (hge r hr)) _

private lemma tbTotalCount_quad_mono {a b : ℕ} (h : a ≤ b) :
    a + a * (a - 1) / 2 ≤ b + b * (b - 1) / 2 :=
  Nat.add_le_add h (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)))

private lemma tbTotalCount_corank1_lower_three {n : ℕ} (hn : 2 ≤ n) :
    21 ≤ tbTotalCount n (fun _ ↦ 1) 3 :=
  ((show 21 ≤ 6 + 6 * 5 / 2 by norm_num).trans
    (tbTotalCount_quad_mono (by rw [tbTotalCount_corank1_two n]; omega))).trans
    (tbTotalCount_corank1_quad hn le_rfl)

/-- Superfactorial bound `(r + 1)! ≤ tbTotalCount` for `n ≥ 2` and `r ≥ 4`. -/
theorem factorial_succ_le_tbTotalCount {n : ℕ} (hn : 2 ≤ n) :
    ∀ {r : ℕ}, 4 ≤ r → (r + 1).factorial ≤ tbTotalCount n (fun _ ↦ 1) r := by
  intro r hr; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction k with
  | zero =>
    exact ((show (4 + 1).factorial ≤ 21 + 21 * 20 / 2 by norm_num [Nat.factorial_succ]).trans
      (tbTotalCount_quad_mono (tbTotalCount_corank1_lower_three hn))).trans
      (tbTotalCount_corank1_quad hn (by omega))
  | succ k ih =>
    have hge : 2 * (k + 5) + 1 ≤ (k + 4 + 1).factorial := by
      clear ih; induction k with
      | zero => norm_num [Nat.factorial_succ]
      | succ j ihj => rw [Nat.factorial_succ]; nlinarith
    have hT : 2 * (k + 5) + 1 ≤ tbTotalCount n (fun _ ↦ 1) (k + 4) := hge.trans ih
    have hmul : (k + 5) * tbTotalCount n (fun _ ↦ 1) (k + 4) ≤
        tbTotalCount n (fun _ ↦ 1) (k + 4) * (tbTotalCount n (fun _ ↦ 1) (k + 4) - 1) / 2 :=
      (Nat.le_div_iff_mul_le zero_lt_two).mpr (by
        have h1 : 2 * (k + 5) ≤ tbTotalCount n (fun _ ↦ 1) (k + 4) - 1 := by omega
        simpa [Nat.mul_assoc, Nat.mul_comm] using
          Nat.mul_le_mul_right (tbTotalCount n (fun _ ↦ 1) (k + 4)) h1)
    have hq := tbTotalCount_corank1_quad hn (r := k + 4) (by omega)
    rw [show k + 1 + 4 + 1 = (k + 5) + 1 by omega, Nat.factorial_succ]
    refine (Nat.mul_le_mul_left (k + 6) ih).trans ?_
    simpa [add_assoc] using (by linarith :
      (k + 6) * tbTotalCount n (fun _ ↦ 1) (k + 4) ≤ tbTotalCount n (fun _ ↦ 1) (k + 4 + 1))

/-- For `n ≥ 2` and all `r : ℕ`, `r! ≤ tbTotalCount n (fun _ ↦ 1) r`. -/
theorem factorial_le_tbTotalCount {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    r.factorial ≤ tbTotalCount n (fun _ ↦ 1) r := by
  rcases lt_or_ge r 4 with hr | hr
  · interval_cases r
    · simp; omega
    · simp only [Nat.factorial_one, tbTotalCount_corank1_step, tbTotalCount_zero, Nat.choose_self]
      omega
    · rw [tbTotalCount_corank1_two n]; norm_num
    · have := tbTotalCount_corank1_lower_three hn; norm_num [Nat.factorial_succ]; omega
  · exact (Nat.factorial_le (Nat.le_succ r)).trans (factorial_succ_le_tbTotalCount hn hr)

/-- For `n ≥ 3` and `r ≥ 3`, `(r + 1)! ≤ tbTotalCount n (fun _ ↦ 1) r`. -/
theorem factorial_succ_le_tbTotalCount_of_three_le {n : ℕ} (hn : 3 ≤ n) {r : ℕ} (hr : 3 ≤ r) :
    (r + 1).factorial ≤ tbTotalCount n (fun _ ↦ 1) r := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · exact ((show (3 + 1).factorial ≤ 8 + 8 * 7 / 2 by norm_num [Nat.factorial_succ]).trans
      (tbTotalCount_quad_mono (by rw [tbTotalCount_corank1_two n]; omega))).trans
      (tbTotalCount_corank1_quad (by omega) le_rfl)
  · exact factorial_succ_le_tbTotalCount (by omega) hgt

/-- Superfactorial growth: for `n ≥ 2`, `tbTotalCount` dominates every multiple of `r!`. -/
theorem tbTotalCount_superfactorial {n : ℕ} (hn : 2 ≤ n) (C : ℕ) :
    ∃ R : ℕ, ∀ r ≥ R, C * r.factorial ≤ tbTotalCount n (fun _ ↦ 1) r :=
  ⟨max C 4, fun r hr ↦
    (Nat.mul_le_mul_right _ (by omega : C ≤ r + 1)).trans_eq (Nat.factorial_succ r).symm |>.trans
      (factorial_succ_le_tbTotalCount hn (by omega))⟩

end ConditionCounting

end Papers.arxiv_2310_14818
