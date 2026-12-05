module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaëlle Candel, "The theoretical limits of
   biometry", arXiv:2312.00019 (v1), https://arxiv.org/abs/2312.00019. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00019.Defs
import Mathlib.MeasureTheory.Measure.Real

/-!
# Counterexamples to Source Formula Discrepancies

This module formalizes concrete counterexamples on canonical carriers witnessing the six
mathematical statement discrepancies identified in Gaëlle Candel, *The Theoretical Limits of
Biometry* (`arXiv:2312.00019v1`, `template.tex`):

1. `erratum_interGtProb_index_shift`: Off-by-one binomial upper index $\binom{k}{i+1}$ in the
   unnumbered tail identity preceding Eq. `\label{eq:noise_proba}` (line 779) at $k = 2, d = 0$.
2. `erratum_proba_zero_exponent`: Reversed product exponent $N - i - 1$ instead of $i - 1$ in
   Eq. `\label{eq:proba_zero}` (line 840) at $k = 1, N = 2$.
3. `erratum_product_binom_arg`: Binomial upper argument $\binom{d}{i}$ instead of $\binom{k}{i}$
   in the definition of $a_d$ following Eq. `\label{eq:product}` (line 891) at $k = 2, d = 0$.
4. `erratum_approx_product_overlap`: Closed sub-interval overlap $[n_i, n_{i+1}]$ (line 912) and
   dropped initial factor under exponent $n_{i+1} - n_i$ in Eq. `\label{eq:approx_product}`
   (line 916) at $k = 2, N = 2, p = 1/2$.
5. `erratum_fnir_n_strict_boundary`: Strict inequality $FNIR_n < P(D > thr, p)$ instead of
   non-strict $\le$ in Eq. `\label{eq:fnir_n}` (lines 1048, 1056) at $k = 2, N = 2, p = 1/2,
   thr = 2$.
6. `erratum_fnir_i_strict_boundary`: Strict inequality $FNIR_i(thr) < FNIR_i^{\infty}$ instead of
   non-strict $\le$ in Section `\label{fnir_i}` (line 1083) at $k = 2, N = 2, p = 1/2, thr = 2$.

## Main declarations

* `Papers.arxiv_2312_00019.erratum_interGtProb_index_shift`
* `Papers.arxiv_2312_00019.erratum_proba_zero_exponent`
* `Papers.arxiv_2312_00019.erratum_product_binom_arg`
* `Papers.arxiv_2312_00019.erratum_approx_product_overlap`
* `Papers.arxiv_2312_00019.erratum_fnir_n_strict_boundary`
* `Papers.arxiv_2312_00019.erratum_fnir_i_strict_boundary`

## Source correspondence

* `template.tex`, lines 779, 840, 891, 909–916, 1048, 1056, 1083.
-/

public section

namespace Papers.arxiv_2312_00019

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval

/-! ### Private Exact Evaluations at Small Parameters -/

private lemma binomGtProb_two_halfProb_zero : binomGtProb 2 halfProb 0 = 3 / 4 := by
  rw [binomGtProb_def]
  have hcompl : Ioi (0 : ℕ) = ({0} : Set ℕ)ᶜ := by
    ext d
    simp [Nat.pos_iff_ne_zero]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton 0), binomial_real_zero,
    coe_halfProb]
  norm_num

private lemma binomGtProb_two_halfProb_one : binomGtProb 2 halfProb 1 = 1 / 4 := by
  rw [binomGtProb_def]
  have hcompl : Ioi (1 : ℕ) = ({0} ∪ {1} : Set ℕ)ᶜ := by
    ext d
    simp only [mem_Ioi, mem_compl_iff, mem_union, mem_singleton_iff]
    omega
  rw [hcompl, probReal_compl_eq_one_sub ((measurableSet_singleton 0).union
    (measurableSet_singleton 1)), measureReal_union (disjoint_singleton.mpr (by decide))
    (measurableSet_singleton 1), binomial_real_zero, binomial_real_singleton, coe_halfProb]
  norm_num

private lemma binomGtProb_two_halfProb_two : binomGtProb 2 halfProb 2 = 0 := by
  rw [binomGtProb_def]
  have hcompl : Ioi (2 : ℕ) = (({0} ∪ {1}) ∪ {2} : Set ℕ)ᶜ := by
    ext d
    simp only [mem_Ioi, mem_compl_iff, mem_union, mem_singleton_iff]
    omega
  have hm01 : MeasurableSet (({0} ∪ {1}) : Set ℕ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  have hdisj2 : Disjoint (({0} ∪ {1}) : Set ℕ) {2} := by
    rw [disjoint_singleton_right]
    simp
  rw [hcompl, probReal_compl_eq_one_sub (hm01.union (measurableSet_singleton 2)),
    measureReal_union hdisj2 (measurableSet_singleton 2),
    measureReal_union (disjoint_singleton.mpr (by decide)) (measurableSet_singleton 1),
    binomial_real_zero, binomial_real_singleton, binomial_real_self, coe_halfProb]
  norm_num

private lemma stepFactor_two_halfProb_one : stepFactor 2 halfProb 1 = 3 / 4 := by
  rw [stepFactor_def, userRecogProb_def, show Finset.range 2 = {0, 1} by decide]
  rw [Finset.sum_pair (by decide), intraWeight_def, intraWeight_def, binomEqProb_apply,
    binomEqProb_apply, coe_halfProb]
  norm_num

private lemma stepFactor_two_halfProb_two : stepFactor 2 halfProb 2 = 5 / 16 := by
  rw [stepFactor_def, userRecogProb_def, show Finset.range 2 = {0, 1} by decide]
  rw [Finset.sum_pair (by decide), intraWeight_def, intraWeight_def, binomEqProb_apply,
    binomEqProb_apply, interGtProb_def, interGtProb_def, binomGtProb_two_halfProb_zero,
    binomGtProb_two_halfProb_one, coe_halfProb]
  norm_num

private lemma stepFactor_two_halfProb_three : stepFactor 2 halfProb 3 = 11 / 64 := by
  rw [stepFactor_def, userRecogProb_def, show Finset.range 2 = {0, 1} by decide]
  rw [Finset.sum_pair (by decide), intraWeight_def, intraWeight_def, binomEqProb_apply,
    binomEqProb_apply, interGtProb_def, interGtProb_def, binomGtProb_two_halfProb_zero,
    binomGtProb_two_halfProb_one, coe_halfProb]
  norm_num

/-! ### Counterexamples to the Six Discrepancies -/

/-- Counterexample 1 (line 779): replacing $\binom{k}{i}$ by $\binom{k}{i+1}$ in
$P(D \ge d + 1; 1/2)$ yields $1/4$ instead of $3/4$ at $k = 2, d = 0$. -/
theorem erratum_interGtProb_index_shift :
    interGtProb 2 0 = 3 / 4 ∧
      ((1 : ℝ) / (2 : ℝ) ^ 2) * ∑ i ∈ Finset.Icc (0 + 1) 2, (Nat.choose 2 (i + 1) : ℝ) = 1 / 4 ∧
      interGtProb 2 0 ≠
        ((1 : ℝ) / (2 : ℝ) ^ 2) * ∑ i ∈ Finset.Icc (0 + 1) 2, (Nat.choose 2 (i + 1) : ℝ) := by
  have htrue : interGtProb 2 0 = 3 / 4 := by
    rw [interGtProb_def, binomGtProb_two_halfProb_zero]
  have hpaper : ((1 : ℝ) / (2 : ℝ) ^ 2) *
      ∑ i ∈ Finset.Icc (0 + 1) 2, (Nat.choose 2 (i + 1) : ℝ) = 1 / 4 := by
    rw [show Finset.Icc (0 + 1) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num
  exact ⟨htrue, hpaper, by linarith⟩

/-- Counterexample 2 (Eq. `\label{eq:proba_zero}`, line 840): using exponent $N - i - 1$ instead
of $i - 1$ yields $1$ (under `ℕ` subtraction) or $2$ (under `ℤ` subtraction) instead of
`acceptAllProb 1 0 2 = 1 / 2` at $k = 1, N = 2$. -/
theorem erratum_proba_zero_exponent :
    acceptAllProb 1 0 2 = 1 / 2 ∧
      (∏ i ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) * binomGtProb 1 halfProb 0 ^ (2 - i - 1)) = 1 ∧
      (∏ i ∈ Finset.Icc (1 : ℕ) 2,
        (1 : ℝ) * binomGtProb 1 halfProb 0 ^ ((2 : ℤ) - (i : ℤ) - 1)) = 2 ∧
      acceptAllProb 1 0 2 ≠
        (∏ i ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) * binomGtProb 1 halfProb 0 ^ (2 - i - 1)) ∧
      acceptAllProb 1 0 2 ≠
        (∏ i ∈ Finset.Icc (1 : ℕ) 2,
          (1 : ℝ) * binomGtProb 1 halfProb 0 ^ ((2 : ℤ) - (i : ℤ) - 1)) := by
  have hgt : binomGtProb 1 halfProb 0 = 1 / 2 := by
    rw [binomGtProb_def]
    have hcompl : Ioi (0 : ℕ) = ({0} : Set ℕ)ᶜ := by
      ext d
      simp [Nat.pos_iff_ne_zero]
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton 0), binomial_real_zero,
      coe_halfProb]
    norm_num
  have htrue : acceptAllProb 1 0 2 = 1 / 2 := by
    rw [acceptAllProb_def, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
      Finset.prod_pair (by decide), userRecogProb_def, userRecogProb_def,
      show Finset.range 1 = {0} by decide, Finset.sum_singleton, Finset.sum_singleton,
      intraWeight_def, binomEqProb_apply, interGtProb_def, hgt]
    norm_num
  have hnat : (∏ i ∈ Finset.Icc (1 : ℕ) 2,
      (1 : ℝ) * binomGtProb 1 halfProb 0 ^ (2 - i - 1)) = 1 := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.prod_pair (by decide), hgt]
    norm_num
  have hint : (∏ i ∈ Finset.Icc (1 : ℕ) 2,
      (1 : ℝ) * binomGtProb 1 halfProb 0 ^ ((2 : ℤ) - (i : ℤ) - 1)) = 2 := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.prod_pair (by decide), hgt]
    norm_num
  exact ⟨htrue, hnat, hint, by linarith, by linarith⟩

/-- Counterexample 3 (line 891 following Eq. `\label{eq:product}`): writing $\binom{d}{i}$
instead of $\binom{k}{i}$ evaluates to $0$ instead of `interGtProb 2 0 = 3 / 4` at
$k = 2, d = 0$. -/
theorem erratum_product_binom_arg :
    interGtProb 2 0 = 3 / 4 ∧
      ((1 : ℝ) / (2 : ℝ) ^ 2) * ∑ i ∈ Finset.Icc (0 + 1) 2, (Nat.choose 0 i : ℝ) = 0 ∧
      interGtProb 2 0 ≠
        ((1 : ℝ) / (2 : ℝ) ^ 2) * ∑ i ∈ Finset.Icc (0 + 1) 2, (Nat.choose 0 i : ℝ) := by
  have htrue : interGtProb 2 0 = 3 / 4 := by
    rw [interGtProb_def, binomGtProb_two_halfProb_zero]
  have hpaper : ((1 : ℝ) / (2 : ℝ) ^ 2) *
      ∑ i ∈ Finset.Icc (0 + 1) 2, (Nat.choose 0 i : ℝ) = 0 := by
    rw [show Finset.Icc (0 + 1) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num
  exact ⟨htrue, hpaper, by linarith⟩

/-- Counterexample 4 (Eq. `\label{eq:approx_product}`, lines 909–916): for partition points
$n_i = i + 1$ at $k = 2, N = 2, p = 1/2$, the alleged lower bound $f(2)^{2-1} = 5/16$ exceeds
`acceptAllProb 2 halfProb 2 = 15 / 64`, and the overlapping closed-interval product on lines
912 double-counts interior endpoints at $z = 2, N = 3$. -/
theorem erratum_approx_product_overlap :
    acceptAllProb 2 halfProb 2 = 15 / 64 ∧
      (∏ i ∈ Finset.range 1, stepFactor 2 halfProb (i + 2) ^ ((i + 2) - (i + 1))) = 5 / 16 ∧
      ¬ ((∏ i ∈ Finset.range 1, stepFactor 2 halfProb (i + 2) ^ ((i + 2) - (i + 1))) ≤
          acceptAllProb 2 halfProb 2) ∧
      (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.Icc (i + 1) (i + 2), stepFactor 2 halfProb j) ≠
        acceptAllProb 2 halfProb 3 := by
  have hacc2 : acceptAllProb 2 halfProb 2 = 15 / 64 := by
    rw [acceptAllProb_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by decide),
      ← stepFactor_def, ← stepFactor_def, stepFactor_two_halfProb_one, stepFactor_two_halfProb_two]
    norm_num
  have hlow : (∏ i ∈ Finset.range 1,
      stepFactor 2 halfProb (i + 2) ^ ((i + 2) - (i + 1))) = 5 / 16 := by
    rw [Finset.prod_range_one, stepFactor_two_halfProb_two]
    norm_num
  have hoverlap : (∏ i ∈ Finset.range 2,
      ∏ j ∈ Finset.Icc (i + 1) (i + 2), stepFactor 2 halfProb j) ≠
        acceptAllProb 2 halfProb 3 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one,
      show Finset.Icc 1 2 = {1, 2} by decide, show Finset.Icc 2 3 = {2, 3} by decide,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      acceptAllProb_def, show Finset.Icc 1 3 = insert 1 {2, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      ← stepFactor_def, ← stepFactor_def, ← stepFactor_def,
      stepFactor_two_halfProb_one, stepFactor_two_halfProb_two, stepFactor_two_halfProb_three]
    norm_num
  exact ⟨hacc2, hlow, by linarith, hoverlap⟩

/-- Counterexample 5 (Eq. `\label{eq:fnir_n}`, lines 1048 & 1056): strict inequality
$FNIR_n < P(D > thr, p)$ fails at $k = 2, N = 2, p = 1/2, thr = 2$, where both sides are $0$. -/
theorem erratum_fnir_n_strict_boundary :
    fnirNone 2 halfProb 2 2 = 0 ∧
      binomGtProb 2 halfProb 2 = 0 ∧
      ¬ (fnirNone 2 halfProb 2 2 < binomGtProb 2 halfProb 2) := by
  have hgt : binomGtProb 2 halfProb 2 = 0 := binomGtProb_two_halfProb_two
  have hfn : fnirNone 2 halfProb 2 2 = 0 := by
    rw [fnirNone_def, hgt]
    ring
  exact ⟨hfn, hgt, by linarith⟩

/-- Counterexample 6 (Section `\label{fnir_i}`, line 1083): strict inequality
$FNIR_i(thr) < FNIR_i^{\infty}$ fails at $k = 2, N = 2, p = 1/2, thr = 2$, where both sides
are equal. -/
theorem erratum_fnir_i_strict_boundary :
    fnirConfusion 2 halfProb 2 2 = fnirConfusionInf 2 halfProb 2 ∧
      ¬ (fnirConfusion 2 halfProb 2 2 < fnirConfusionInf 2 halfProb 2) := by
  have heq : fnirConfusion 2 halfProb 2 2 = fnirConfusionInf 2 halfProb 2 := by
    rw [fnirConfusionInf_def]
  exact ⟨heq, by linarith⟩

end Papers.arxiv_2312_00019
