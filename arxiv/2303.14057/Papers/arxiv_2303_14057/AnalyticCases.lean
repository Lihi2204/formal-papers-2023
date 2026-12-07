module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v2 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v2. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Analytic.ThinnedExp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Analytic Cases and Reduction Lemmas for Reciprocals of Thinned Exponential Series

This module formalizes (under standard Lean axioms) the analytic reciprocal-positivity results of
Engbers, Galvin, and Smyth ([arXiv:2303.14057v2](https://arxiv.org/abs/2303.14057v2),
`4-arxiv-submission-2.tex`):
1. **Unthinned exponential reciprocal (Sec. 1)**: reciprocal of `exp (-X)` is `exp X`, which has
   nonnegative coefficients over ordered `ℚ`-algebras (`unthinned_reciprocal_eq_exp`).
2. **Subtractive reduction (Sec. 5.3)**: monotonicity of reciprocal nonnegativity under subtracting
   a nonnegative series with zero constant term (`lem_conjreduce`) and strict generalization of
    reducing initial-gap reciprocal positivity for arbitrary
   `A : Set ℕ`, `B ⊆ {positive even}`, and `m : ℕ` (`cor_sufficientreduce`).
3. **Analytic case `m = 1` (Sec. 5.3)**: using `∑ X^n / 2^n` and `Real.cosh 2 < 4`, establishing
   `thm_analytic` and `conj_sufficient_m_one`.
4. **Analytic case `m = 2` and `m = 5` obstruction (Sec. 5.3)**: using `analyticWitnessG2`, degree
   `0..7` coefficients, sharp even/odd remainder bounds for `n ≥ 4`, and `-1/4 < f2AtTwo < -1/5`,
   establishing `thm_analytic2` and `conj_sufficient_m_two`; plus `not_exists_a_m_five` showing no
   `a : ℝ` makes `1 - f5 * g5 a` nonnegative.

## Main declarations

- `Papers.arxiv_2303_14057.unthinned_reciprocal_eq_exp`, `inv_thinnedExp_odds_evens_eq_exp`,
  `hasNonnegCoeffs_invOfUnit_thinnedExp_odds_evens`: unthinned exponential reciprocal.
- `lem_conjreduce`, `lem_conjreduce_field`, `cor_sufficientreduce`, `cor_sufficientreduce_rat`,
  `cor_sufficientreduce_real`: subtractive monotonicity and initial-gap extremal reduction.
- `thinnedExpExtremalOdd_one`, `thinnedExpExtremalEven_one`, `cosh_two_lt_four`, `thm_analytic`,
  `thm_analytic_inv`, `thm_analytic_rat`, `conj_sufficient_m_one`: analytic case `m = 1`.
- `thinnedExpExtremalOdd_two`, `thinnedExpExtremalEven_two`, `f2AtTwo`, `f2AtTwo_def`,
  `f2AtTwo_eq_cosh_sub_four`, `f2AtTwo_lt_neg_fifth`, `neg_quarter_lt_f2AtTwo`,
  `analyticWitnessG2`, `analyticWitnessG2_def`, `coeff_analyticWitnessG2`,
  `hasNonnegCoeffs_analyticWitnessG2`, `coeff_zero_thinnedExp_two_mul_g2`..
  `coeff_seven_thinnedExp_two_mul_g2`, `coeff_two_mul_thinnedExp_two_mul_g2_le`,
  `coeff_two_mul_add_one_thinnedExp_two_mul_g2_le`, `even_bound_neg_of_four_le`,
  `odd_bound_neg_of_four_le`, `odd_unrepaired_bound_pos_at_four`, `thm_analytic2`,
  `thm_analytic2_inv`, `thm_analytic2_rat`, `conj_sufficient_m_two`: analytic case `m = 2`.
- `analyticWitnessG5`, `analyticWitnessG5_def`, `coeff_analyticWitnessG5`, `not_exists_a_m_five`:
  parameter obstruction at `m = 5`.

## Source correspondence (`4-arxiv-submission-2.tex`, `arXiv:2303.14057v2`)

- Sec. 1 (ll. 85–89): `unthinned_reciprocal_eq_exp`, `inv_thinnedExp_odds_evens_eq_exp`,
  `hasNonnegCoeffs_invOfUnit_thinnedExp_odds_evens`.
- Sec. 5.3,  (ll. 873–885): `lem_conjreduce`, `lem_conjreduce_field`.
- Sec. 5.3,  (ll. 889–916): `cor_sufficientreduce`,
  `cor_sufficientreduce_rat`, `cor_sufficientreduce_real`.
- Sec. 5.3,  (ll. 927–942): `thinnedExpExtremalOdd_one`,
  `thinnedExpExtremalEven_one`, `cosh_two_lt_four`, `thm_analytic`, `thm_analytic_inv`,
  `thm_analytic_rat`, `conj_sufficient_m_one`.
- Sec. 5.3,  (ll. 947–983): `thinnedExpExtremalOdd_two`,
  `thinnedExpExtremalEven_two`, `f2AtTwo`, `f2AtTwo_eq_cosh_sub_four`, `f2AtTwo_lt_neg_fifth`,
  `neg_quarter_lt_f2AtTwo`, `analyticWitnessG2`, `coeff_zero_thinnedExp_two_mul_g2`..
  `coeff_seven_thinnedExp_two_mul_g2`, `coeff_two_mul_thinnedExp_two_mul_g2_le`,
  `coeff_two_mul_add_one_thinnedExp_two_mul_g2_le`, `even_bound_neg_of_four_le`,
  `odd_bound_neg_of_four_le`, `odd_unrepaired_bound_pos_at_four`, `thm_analytic2`,
  `thm_analytic2_inv`, `thm_analytic2_rat`, `conj_sufficient_m_two`.
- Sec. 5.3, `m = 5` remark (ll. 985–988): `analyticWitnessG5`, `not_exists_a_m_five`.

## Formalization notes

In `4-arxiv-submission-2.tex` (`arXiv:2303.14057v2`, proof of Theorem 5.4, lines 962, 971, and
980; see `Papers/arxiv_2303_14057/README.md`), the odd-degree remainder bound for
`[x^(2n+1)] (f(x) g(x))` contains an off-by-one factorial index shift: line 962 prints
`1 / (3! (2n - 3)!) + 1 / (2n - 1)!` instead of `1 / (3! (2n - 2)!) + 1 / (2n)!` (line 971 uses
the true `n = 4` values `6!`, `8!`; line 980 repeats `(2n - 1)!`, `(2n + 1)!` on the left and
`(2n - 3)!`, `(2n - 1)!` with `2!` on the right). At `n = 4, a = 1/2`, both unrepaired expressions
are strictly positive rather than negative (`odd_unrepaired_bound_pos_at_four`). We formalize the
sharp repaired bound (`coeff_two_mul_add_one_thinnedExp_two_mul_g2_le`, `odd_bound_neg_of_four_le`).
-/

@[expose] public section

namespace Papers.arxiv_2303_14057

open Combinatorics
open scoped PowerSeries

/-! ### Unthinned Exponential Reciprocal (Section 1) -/

section Unthinned

/-- Over any commutative `ℚ`-algebra `R`, the unit reciprocal of the unthinned exponential series
`thinnedExp R {a : ℕ | Odd a} {b : ℕ | Even b ∧ 0 < b}` (which equals `exp (-X)`) is
`PowerSeries.exp R`. -/
theorem unthinned_reciprocal_eq_exp (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.invOfUnit
      (PowerSeries.thinnedExp R {a : ℕ | Odd a} {b : ℕ | Even b ∧ 0 < b}) 1 =
      PowerSeries.exp R := by
  let f : PowerSeries R := PowerSeries.thinnedExp R {a : ℕ | Odd a} {b : ℕ | Even b ∧ 0 < b}
  have hf_cc : PowerSeries.constantCoeff f = ((1 : Rˣ) : R) := by simp [f]
  have hmul : f * PowerSeries.exp R = 1 := by
    change PowerSeries.thinnedExp R {a : ℕ | Odd a} {b : ℕ | Even b ∧ 0 < b} *
      PowerSeries.exp R = 1
    rw [PowerSeries.thinnedExp_odds_evens_eq_exp_neg, mul_comm, PowerSeries.exp_mul_exp_neg_eq_one]
  calc PowerSeries.invOfUnit f 1 = PowerSeries.invOfUnit f 1 * (f * PowerSeries.exp R) := by
        rw [hmul, mul_one]
    _ = (PowerSeries.invOfUnit f 1 * f) * PowerSeries.exp R := (mul_assoc _ _ _).symm
    _ = PowerSeries.exp R := by rw [PowerSeries.invOfUnit_mul f 1 hf_cc, one_mul]

/-- Field-inverse form of `unthinned_reciprocal_eq_exp` over any characteristic-`0` field `F`. -/
theorem inv_thinnedExp_odds_evens_eq_exp (F : Type*) [Field F] [CharZero F] :
    (PowerSeries.thinnedExp F {a : ℕ | Odd a} {b : ℕ | Even b ∧ 0 < b})⁻¹ =
      PowerSeries.exp F := by
  rw [← PowerSeries.invOfUnit_eq' _ 1 (by simp)]; exact unthinned_reciprocal_eq_exp F

/-- Over any partially ordered commutative `ℚ`-algebra `R` where nonnegative rationals map to
nonnegative elements, `invOfUnit (thinnedExp R {odd} {pos even}) 1` has nonnegative coeffs. -/
theorem hasNonnegCoeffs_invOfUnit_thinnedExp_odds_evens (R : Type*) [CommRing R] [PartialOrder R]
    [Algebra ℚ R] (hQ : ∀ q : ℚ, 0 ≤ q → 0 ≤ algebraMap ℚ R q) : PowerSeries.HasNonnegCoeffs
      (PowerSeries.invOfUnit
        (PowerSeries.thinnedExp R {a : ℕ | Odd a} {b : ℕ | Even b ∧ 0 < b}) 1) := by
  rw [unthinned_reciprocal_eq_exp R]; exact PowerSeries.hasNonnegCoeffs_exp hQ

end Unthinned

/-! ### Subtractive Reduction Lemma and Extremal Gap Reduction (Section 5.3) -/

section Reduction

/-- Monotone subtraction closure for unit reciprocals: if `constantCoeff f = 1`,
`constantCoeff g = 0`, `invOfUnit f 1` has nonnegative coefficients, and `g` has nonnegative
coefficients, then `invOfUnit (f - g) 1` has nonnegative coefficients. -/
theorem lem_conjreduce {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {f g : PowerSeries R} (hf0 : PowerSeries.constantCoeff f = 1)
    (hg0 : PowerSeries.constantCoeff g = 0)
    (hfinv : PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit f 1))
    (hg : PowerSeries.HasNonnegCoeffs g) :
    PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (f - g) 1) :=
  PowerSeries.hasNonnegCoeffs_invOfUnit_sub hf0 hg0 hfinv hg

/-- Field-inverse form of `lem_conjreduce` over any linearly ordered field `F`. -/
theorem lem_conjreduce_field {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {f g : PowerSeries F} (hf0 : PowerSeries.constantCoeff f = 1)
    (hg0 : PowerSeries.constantCoeff g = 0)
    (hfinv : PowerSeries.HasNonnegCoeffs f⁻¹) (hg : PowerSeries.HasNonnegCoeffs g) :
    PowerSeries.HasNonnegCoeffs (f - g)⁻¹ := by
  have hcc_f : PowerSeries.constantCoeff f = ((1 : Fˣ) : F) := by simpa using hf0
  have hcc_fg : PowerSeries.constantCoeff (f - g) = ((1 : Fˣ) : F) := by
    rw [map_sub, hf0, hg0, sub_zero, Units.val_one]
  rw [← PowerSeries.invOfUnit_eq' (f - g) 1 hcc_fg, ← PowerSeries.invOfUnit_eq' f 1 hcc_f] at *
  exact lem_conjreduce hf0 hg0 hfinv hg

/-- **Initial-gap extremal reduction**: for arbitrary `A : Set ℕ`, `B ⊆ {b : ℕ | Even b ∧ 0 < b}`,
and `m : ℕ` with `{1, ..., 2m - 1} ⊆ A ∪ B` and `2m ∉ A ∪ B`, reciprocal nonnegativity for the
extremal pair `(thinnedExpExtremalOdd m, thinnedExpExtremalEven m)` implies reciprocal
nonnegativity for `(A, B)`. -/
theorem cor_sufficientreduce {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    [Algebra ℚ R] (hQ : ∀ q : ℚ, 0 ≤ q → 0 ≤ algebraMap ℚ R q) {A B : Set ℕ} {m : ℕ}
    (hB : B ⊆ {b : ℕ | Even b ∧ 0 < b}) (hinit : ∀ k, 1 ≤ k → k < 2 * m → k ∈ A ∪ B)
    (hmiss : 2 * m ∉ A ∪ B)
    (hred : PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit
      (PowerSeries.thinnedExp R (thinnedExpExtremalOdd m) (thinnedExpExtremalEven m)) 1)) :
    PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp R A B) 1) := by
  have hA_sub : thinnedExpExtremalOdd m ⊆ A := fun a ha ↦ by
    rw [mem_thinnedExpExtremalOdd] at ha
    rcases hinit a ha.1.pos ha.2 with haA | haB
    · exact haA
    · exact (Nat.not_even_iff_odd.mpr ha.1 (hB haB).1).elim
  have hB_sub : B ⊆ thinnedExpExtremalEven m := fun b hbB ↦ by
    obtain ⟨hev, hbpos⟩ := hB hbB
    exact mem_thinnedExpExtremalEven.mpr ⟨hev, hbpos, fun hbm ↦ hmiss (Or.inr (hbm ▸ hbB))⟩
  rw [(sub_sub_cancel (PowerSeries.thinnedExp R _ _) (PowerSeries.thinnedExp R A B)).symm]
  exact lem_conjreduce (PowerSeries.constantCoeff_thinnedExp R _ _) (by simp) hred
    (PowerSeries.hasNonnegCoeffs_thinnedExp_sub_thinnedExp hQ hA_sub hB_sub)

/-- Specialization of `cor_sufficientreduce` to `ℚ`. -/
theorem cor_sufficientreduce_rat {A B : Set ℕ} {m : ℕ}
    (hB : B ⊆ {b : ℕ | Even b ∧ 0 < b}) (hinit : ∀ k, 1 ≤ k → k < 2 * m → k ∈ A ∪ B)
    (hmiss : 2 * m ∉ A ∪ B)
    (hred : PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit
      (PowerSeries.thinnedExp ℚ (thinnedExpExtremalOdd m) (thinnedExpExtremalEven m)) 1)) :
    PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) :=
  cor_sufficientreduce (fun _ hq ↦ hq) hB hinit hmiss hred

/-- Specialization of `cor_sufficientreduce` to `ℝ`. -/
theorem cor_sufficientreduce_real {A B : Set ℕ} {m : ℕ}
    (hB : B ⊆ {b : ℕ | Even b ∧ 0 < b}) (hinit : ∀ k, 1 ≤ k → k < 2 * m → k ∈ A ∪ B)
    (hmiss : 2 * m ∉ A ∪ B)
    (hred : PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit
      (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd m) (thinnedExpExtremalEven m)) 1)) :
    PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℝ A B) 1) :=
  cor_sufficientreduce (fun _ hq ↦ by simpa using hq) hB hinit hmiss hred

end Reduction

/-! ### Common Extremal Coefficient and Hyperbolic Cosine Helpers -/

section Helpers

private lemma disjoint_extremal (m : ℕ) :
    Disjoint (thinnedExpExtremalOdd m) (thinnedExpExtremalEven m) := by
  rw [Set.disjoint_left]; intro k hkA hkB
  rw [mem_thinnedExpExtremalOdd] at hkA; rw [mem_thinnedExpExtremalEven] at hkB
  exact Nat.not_even_iff_odd.mpr hkA.1 hkB.1

private lemma coeff_thinnedExp_extremal (m k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff k
      (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd m) (thinnedExpExtremalEven m)) =
      if k < 2 * m then (-1 : ℝ) ^ k / (k.factorial : ℝ)
      else if Even k ∧ k ≠ 2 * m then 1 / (k.factorial : ℝ) else 0 := by
  rw [PowerSeries.coeff_thinnedExp_of_disjoint ℝ (disjoint_extremal m) hk]
  have halg : algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) = 1 / (k.factorial : ℝ) := by simp [one_div]
  have hk0 : 0 < k := hk
  rw [halg]; simp only [mem_thinnedExpExtremalOdd, mem_thinnedExpExtremalEven]
  rcases Nat.even_or_odd k with hev | hodd
  · have hnotodd : ¬ Odd k := Nat.not_odd_iff_even.mpr hev
    by_cases hlt : k < 2 * m
    · have hne : k ≠ 2 * m := by omega
      simp [hnotodd, hev, hk0, hlt, hne, hev.neg_one_pow]
    · by_cases hne : k ≠ 2 * m <;> simp [hnotodd, hev, hk0, hlt, hne]
  · have hnotev : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
    by_cases hlt : k < 2 * m <;> simp [hodd, hnotev, hlt, hodd.neg_one_pow, neg_div]

private lemma sum_filter_even_ge_le_cosh_two_sub (c N : ℕ) :
    ∑ k ∈ (Finset.range c).filter Even, (2 : ℝ) ^ k / (k.factorial : ℝ) +
      ∑ k ∈ (Finset.range N).filter (fun k ↦ Even k ∧ c ≤ k),
        (2 : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.cosh 2 := by
  let S₁ := (Finset.range c).filter Even
  let S₂ := (Finset.range N).filter (fun k ↦ Even k ∧ c ≤ k)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range] at hk1 hk2; omega
  have hsub : S₁ ∪ S₂ ⊆ (Finset.range (max c N + 1)).image (2 * ·) := by
    intro k hk; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_image]
    rcases hk with ⟨hc, ⟨j, rfl⟩⟩ | ⟨hn, ⟨j, rfl⟩, _⟩ <;>
      exact ⟨j, Finset.mem_range.mpr (by omega), two_mul j⟩
  rw [← Finset.sum_union hdisj]
  have hle1 : ∑ k ∈ S₁ ∪ S₂, (2 : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ k ∈ (Finset.range (max c N + 1)).image (2 * ·), (2 : ℝ) ^ k / (k.factorial : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  rw [Finset.sum_image fun _ _ _ _ h ↦ mul_right_injective₀ two_ne_zero h] at hle1
  have hle2 := (Real.hasSum_cosh 2).summable.sum_le_tsum (Finset.range (max c N + 1))
    fun _ _ ↦ by positivity
  rw [← Real.cosh_eq_tsum 2] at hle2; exact hle1.trans hle2

private lemma cosh_two_bounds : (3.75 : ℝ) < Real.cosh 2 ∧ Real.cosh 2 < 3.8 := by
  have hlo : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hhi : Real.exp 1 < (2.719 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h2lo : (2.718 : ℝ) ^ 2 < Real.exp 2 := by
    rw [hexp2, sq]; exact mul_lt_mul' hlo.le hlo (by positivity) (by positivity)
  have h2hi : Real.exp 2 < (2.719 : ℝ) ^ 2 := by
    rw [hexp2, sq]; exact mul_lt_mul' hhi.le hhi (Real.exp_pos 1).le (by positivity)
  have hnlo : ((2.719 : ℝ) ^ 2)⁻¹ < Real.exp (-2) := by
    rw [Real.exp_neg]; exact (inv_lt_inv₀ (by positivity) (Real.exp_pos 2)).mpr h2hi
  have hnhi : Real.exp (-2) < ((2.718 : ℝ) ^ 2)⁻¹ := by
    rw [Real.exp_neg]; exact (inv_lt_inv₀ (Real.exp_pos 2) (by positivity)).mpr h2lo
  rw [Real.cosh_eq]; constructor <;> linarith

private lemma one_half_pow_sub_eq {n k : ℕ} (hkn : k ≤ n) :
    (1 / 2 : ℝ) ^ (n - k) = (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ k := by
  have hsplit : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (n - k) := by
    rw [← pow_add, add_tsub_cancel_of_le hkn]
  rw [hsplit, mul_assoc, mul_comm ((1 / 2 : ℝ) ^ (n - k)) ((2 : ℝ) ^ k), ← mul_assoc, ← mul_pow]
  norm_num

private lemma sum_range_shift_sub (a N : ℕ) (ha : a ≤ N) (F : ℕ → ℝ) :
    ∑ x ∈ Finset.range (N - a), F (a + x) = ∑ k ∈ (Finset.range N).filter (a ≤ ·), F k := by
  symm; refine Finset.sum_bij (fun k _ ↦ k - a)
    (fun k hk ↦ Finset.mem_range.mpr
      (by rw [Finset.mem_filter, Finset.mem_range] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_filter] at hk₁ hk₂; omega)
    (fun x hx ↦ ⟨a + x, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega), by omega⟩, by omega⟩)
    (fun k hk ↦ by rw [Finset.mem_filter] at hk; rw [show a + (k - a) = k by omega])

end Helpers

/-! ### Analytic Proof for `m = 1` (Section 5.3) -/

section CaseM1

/-- Explicit characterization of the extremal odd set at `m = 1`:
`thinnedExpExtremalOdd 1 = {1}`. -/
@[simp]
theorem thinnedExpExtremalOdd_one : thinnedExpExtremalOdd 1 = {1} := by
  ext a; rw [mem_thinnedExpExtremalOdd, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hodd, halt⟩; rcases a with _ | _ | a; exacts [absurd hodd (by decide), rfl, by omega]
  · rintro rfl; exact ⟨odd_one, by omega⟩

/-- Explicit characterization of the extremal even set at `m = 1`:
`thinnedExpExtremalEven 1 = {b : ℕ | Even b ∧ 4 ≤ b}`. -/
theorem thinnedExpExtremalEven_one : thinnedExpExtremalEven 1 = {b : ℕ | Even b ∧ 4 ≤ b} := by
  ext b; rw [mem_thinnedExpExtremalEven]
  constructor
  · rintro ⟨hev, hpos, hne⟩; refine ⟨hev, ?_⟩; rcases hev with ⟨k, rfl⟩; omega
  · rintro ⟨hev, h4⟩; exact ⟨hev, by omega, by omega⟩

/-- Numerical inequality `Real.cosh 2 < 4`, used in the `m = 1` analytic positivity proof. -/
theorem cosh_two_lt_four : Real.cosh 2 < 4 := lt_trans cosh_two_bounds.2 (by norm_num)

private lemma coeff_thinnedExp_one_mul_geom_nonpos (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 1)
      (thinnedExpExtremalEven 1) * PowerSeries.mk (fun k ↦ (1 / 2 : ℝ) ^ k)) ≤ 0 := by
  let f1 : ℝ⟦X⟧ := PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 1) (thinnedExpExtremalEven 1)
  let g1 : ℝ⟦X⟧ := PowerSeries.mk (fun k ↦ (1 / 2 : ℝ) ^ k)
  change PowerSeries.coeff n (f1 * g1) ≤ 0
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  have hrew : (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f1 * PowerSeries.coeff (n - k) g1) =
      (1 / 2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f1 * (2 : ℝ) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [PowerSeries.coeff_mk, one_half_pow_sub_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring
  rw [hrew]; refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have h2le : 2 ≤ n + 1 := by omega
  rw [← Nat.add_sub_of_le h2le, Finset.sum_range_add]
  have hhead : ∑ k ∈ Finset.range 2, PowerSeries.coeff k f1 * (2 : ℝ) ^ k = -1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hc1 : PowerSeries.coeff 1 f1 = -1 := by rw [coeff_thinnedExp_extremal 1 1 le_rfl]; norm_num
    rw [PowerSeries.coeff_thinnedExp_zero, hc1]; norm_num
  have htail_eq :
      (∑ x ∈ Finset.range (n + 1 - 2), PowerSeries.coeff (2 + x) f1 * (2 : ℝ) ^ (2 + x)) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ Even k ∧ 4 ≤ k),
          (2 : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [sum_range_shift_sub 2 (n + 1) h2le (fun k ↦ PowerSeries.coeff k f1 * (2 : ℝ) ^ k)]
    have hterm :
        (∑ k ∈ (Finset.range (n + 1)).filter (2 ≤ ·), PowerSeries.coeff k f1 * (2 : ℝ) ^ k) =
          ∑ k ∈ (Finset.range (n + 1)).filter (2 ≤ ·),
            if Even k ∧ 4 ≤ k then (2 : ℝ) ^ k / (k.factorial : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_filter] at hk
      have hk2le : 2 ≤ k := hk.2
      rw [coeff_thinnedExp_extremal 1 k (by omega)]
      have hnotlt : ¬ k < 2 * 1 := by omega
      by_cases hev : Even k
      · by_cases h4 : 4 ≤ k
        · have hne : k ≠ 2 * 1 := by omega
          simp [hnotlt, hev, hne, h4, inv_mul_eq_div]
        · have hk2 : k = 2 := by rcases hev with ⟨j, rfl⟩; omega
          simp [hk2]
      · simp [hnotlt, hev]
    rw [hterm, ← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hkn, _, h4⟩ ↦ ⟨hkn, h4⟩, fun ⟨hkn, hev, h4⟩ ↦ ⟨hkn, by omega, hev, h4⟩⟩
  have hcosh := sum_filter_even_ge_le_cosh_two_sub 4 (n + 1)
  have hpre : ∑ k ∈ (Finset.range 4).filter Even, (2 : ℝ) ^ k / (k.factorial : ℝ) = 3 := by
    rw [show (Finset.range 4).filter Even = {0, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [Nat.factorial_two]
  rw [hhead, htail_eq]; linarith [cosh_two_lt_four]

/-- **Analytic positivity for `m = 1`**: the unit reciprocal of
`thinnedExp ℝ (thinnedExpExtremalOdd 1) (thinnedExpExtremalEven 1)` has all nonnegative real
coefficients. -/
theorem thm_analytic :
    PowerSeries.HasNonnegCoeffs
      (PowerSeries.invOfUnit
        (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 1) (thinnedExpExtremalEven 1)) 1) := by
  let f1 : ℝ⟦X⟧ := PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 1) (thinnedExpExtremalEven 1)
  let g1 : ℝ⟦X⟧ := PowerSeries.mk (fun k ↦ (1 / 2 : ℝ) ^ k)
  let p1 : ℝ⟦X⟧ := 1 - f1 * g1
  have hp0 : PowerSeries.constantCoeff p1 = 0 := by simp [p1, f1, g1]
  have hg_nn : PowerSeries.HasNonnegCoeffs g1 := by
    rw [PowerSeries.hasNonnegCoeffs_mk_iff]; intro n; positivity
  have hp_nn : PowerSeries.HasNonnegCoeffs p1 := by
    rw [PowerSeries.hasNonnegCoeffs_iff]; rintro (_ | n)
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, hp0]
    · rw [show p1 = 1 - f1 * g1 from rfl, map_sub, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero n), zero_sub, neg_nonneg]
      exact coeff_thinnedExp_one_mul_geom_nonpos (n + 1) (Nat.succ_pos n)
  exact PowerSeries.hasNonnegCoeffs_invOfUnit_of_mul_eq_one_sub
    (PowerSeries.constantCoeff_thinnedExp ℝ _ _) hp0 hg_nn hp_nn (sub_sub_cancel 1 (f1 * g1)).symm

/-- Field-inverse form of `thm_analytic`. -/
theorem thm_analytic_inv :
    PowerSeries.HasNonnegCoeffs
      (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 1) (thinnedExpExtremalEven 1))⁻¹ := by
  rw [← PowerSeries.invOfUnit_eq' _ 1 (by simp)]; exact thm_analytic

/-- Rational-coefficient form of `thm_analytic`. -/
theorem thm_analytic_rat :
    PowerSeries.HasNonnegCoeffs
      (PowerSeries.invOfUnit
        (PowerSeries.thinnedExp ℚ (thinnedExpExtremalOdd 1) (thinnedExpExtremalEven 1)) 1) :=
  (PowerSeries.hasNonnegCoeffs_invOfUnit_thinnedExp_rat_iff_real _ _).mpr thm_analytic

/-- **Initial-gap reciprocal positivity for `m = 1`**: for any `A : Set ℕ` with `1 ∈ A`,
`B ⊆ {b : ℕ | Even b ∧ 0 < b}`, and `2 ∉ A ∪ B`, `invOfUnit (thinnedExp ℚ A B) 1` has all
nonnegative coefficients. -/
theorem conj_sufficient_m_one {A B : Set ℕ} (hB : B ⊆ {b : ℕ | Even b ∧ 0 < b})
    (h1A : 1 ∈ A) (hmiss : 2 ∉ A ∪ B) :
    PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) :=
  cor_sufficientreduce_rat (m := 1) hB
    (fun k hk1 hklt ↦ (by omega : k = 1).symm ▸ Or.inl h1A) hmiss thm_analytic_rat

end CaseM1

/-! ### Analytic Proof for `m = 2` (Section 5.3) -/

section CaseM2

/-- Explicit characterization of the extremal odd set at `m = 2`:
`thinnedExpExtremalOdd 2 = {1, 3}`. -/
theorem thinnedExpExtremalOdd_two : thinnedExpExtremalOdd 2 = {1, 3} := by
  ext a; rw [mem_thinnedExpExtremalOdd, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hodd, halt⟩; rcases a with _ | _ | _ | _ | a
    exacts [absurd hodd (by decide), Or.inl rfl, absurd hodd (by decide), Or.inr rfl, by omega]
  · rintro (rfl | rfl)
    · exact ⟨odd_one, by omega⟩
    · exact ⟨by decide, by omega⟩

/-- Explicit characterization of the extremal even set at `m = 2`:
`thinnedExpExtremalEven 2 = insert 2 {b : ℕ | Even b ∧ 6 ≤ b}`. -/
theorem thinnedExpExtremalEven_two :
    thinnedExpExtremalEven 2 = insert 2 {b : ℕ | Even b ∧ 6 ≤ b} := by
  ext b; rw [mem_thinnedExpExtremalEven, Set.mem_insert_iff]
  constructor
  · rintro ⟨hev, hpos, hne⟩; rcases hev with ⟨k, rfl⟩
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · exact Or.inl (by omega)
    · exact Or.inr ⟨⟨k, rfl⟩, by omega⟩
  · rintro (rfl | ⟨hev, h6⟩)
    · exact ⟨even_two, by omega, by omega⟩
    · exact ⟨hev, by omega, by omega⟩

/-- Evaluation at `x = 2` of the `m = 2` extremal thinned exponential series
`f_2(x) = \cosh x - x - x^3 / 3! - x^4 / 4!`. -/
noncomputable def f2AtTwo : ℝ := Real.cosh 2 - 2 - 2 ^ 3 / 6 - 2 ^ 4 / 24

/-- Definitional unfolding of `f2AtTwo`. -/
theorem f2AtTwo_def : f2AtTwo = Real.cosh 2 - 2 - 2 ^ 3 / 6 - 2 ^ 4 / 24 := rfl

/-- Closed-form identity `f2AtTwo = Real.cosh 2 - 4`. -/
theorem f2AtTwo_eq_cosh_sub_four : f2AtTwo = Real.cosh 2 - 4 := by rw [f2AtTwo_def]; ring

/-- Upper bound `f2AtTwo < -(1 / 5)` used in the `m = 2` inductive negativity proof. -/
theorem f2AtTwo_lt_neg_fifth : f2AtTwo < -(1 / 5) := by
  rw [f2AtTwo_eq_cosh_sub_four]; linarith [cosh_two_bounds.2]

/-- Lower bound `-(1 / 4) < f2AtTwo` (exported for checking the `m = 2` odd-degree remainder
erratum at `n = 4`). -/
theorem neg_quarter_lt_f2AtTwo : -(1 / 4) < f2AtTwo := by
  rw [f2AtTwo_eq_cosh_sub_four]; linarith [cosh_two_bounds.1]

/-- Auxiliary multiplier series `g_2(X) = 1 + X + X^2 / 2! + X^3 / 3! + ∑_{n ≥ 4} (X / 2)^n`
used in the analytic proof for `m = 2`. -/
noncomputable def analyticWitnessG2 : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n ≤ 3 then 1 / (n.factorial : ℝ) else (1 / 2 : ℝ) ^ n

/-- Definitional unfolding of `analyticWitnessG2`. -/
theorem analyticWitnessG2_def :
    analyticWitnessG2 =
      PowerSeries.mk fun n ↦ if n ≤ 3 then 1 / (n.factorial : ℝ) else (1 / 2 : ℝ) ^ n := rfl

/-- Coefficient formula for `analyticWitnessG2`. -/
@[simp]
theorem coeff_analyticWitnessG2 (n : ℕ) :
    PowerSeries.coeff n analyticWitnessG2 =
      if n ≤ 3 then 1 / (n.factorial : ℝ) else (1 / 2 : ℝ) ^ n := by
  rw [analyticWitnessG2_def, PowerSeries.coeff_mk]

/-- Every coefficient of `analyticWitnessG2` is nonnegative. -/
theorem hasNonnegCoeffs_analyticWitnessG2 : PowerSeries.HasNonnegCoeffs analyticWitnessG2 := by
  rw [PowerSeries.hasNonnegCoeffs_iff]; intro n
  rw [coeff_analyticWitnessG2]; split_ifs <;> positivity

private lemma coeff_f2_ge_five {k : ℕ} (hk5 : 5 ≤ k) :
    PowerSeries.coeff k
      (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2)) =
      if Even k then 1 / (k.factorial : ℝ) else 0 := by
  rw [coeff_thinnedExp_extremal 2 k (by omega)]
  have hnotlt : ¬ k < 2 * 2 := by omega
  have hne : k ≠ 2 * 2 := by omega
  by_cases hev : Even k <;> simp [hnotlt, hev, hne]

private lemma coeff_f2_le_seven (k : ℕ) (hk : k ≤ 7) :
    PowerSeries.coeff k
      (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2)) =
      if k = 0 then 1 else if k = 1 then -1 else if k = 2 then 1 / 2
      else if k = 3 then -(1 / 6) else if k = 6 then 1 / 720 else 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · rw [PowerSeries.coeff_thinnedExp_zero]; norm_num
  · rw [coeff_thinnedExp_extremal 2 1 (by omega)]; norm_num
  · rw [coeff_thinnedExp_extremal 2 2 (by omega)]; norm_num [Nat.factorial_two]
  · rw [coeff_thinnedExp_extremal 2 3 (by omega)]; norm_num [Nat.factorial_succ]
  · rw [coeff_thinnedExp_extremal 2 4 (by omega)]; simp
  · rw [coeff_f2_ge_five (by omega)]; simp [show ¬ Even 5 by decide]
  · rw [coeff_f2_ge_five (by omega)]; norm_num [show Even 6 by decide, Nat.factorial_succ]
  · rw [coeff_f2_ge_five (by omega)]; simp [show ¬ Even 7 by decide]
  · omega

private lemma coeff_f2_mul_g2_small {n : ℕ} (hn : n ≤ 7) :
    PowerSeries.coeff n
      (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2) *
        analyticWitnessG2) =
      ∑ k ∈ Finset.range (n + 1),
        (if k = 0 then (1 : ℝ) else if k = 1 then -1 else if k = 2 then 1 / 2
          else if k = 3 then -(1 / 6) else if k = 6 then 1 / 720 else 0) *
          (if n - k ≤ 3 then 1 / ((n - k).factorial : ℝ) else (1 / 2 : ℝ) ^ (n - k)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [coeff_f2_le_seven k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn),
    coeff_analyticWitnessG2]

/-- Degree-`0` coefficient of `f_2 * g_2` is `1`. -/
theorem coeff_zero_thinnedExp_two_mul_g2 : PowerSeries.coeff 0 (PowerSeries.thinnedExp ℝ
    (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2) * analyticWitnessG2) = 1 := by
  rw [coeff_f2_mul_g2_small (by omega)]; norm_num [Finset.sum_range_succ]

/-- Degree-`1` coefficient of `f_2 * g_2` is `0`. -/
theorem coeff_one_thinnedExp_two_mul_g2 : PowerSeries.coeff 1 (PowerSeries.thinnedExp ℝ
    (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2) * analyticWitnessG2) = 0 := by
  rw [coeff_f2_mul_g2_small (by omega)]; norm_num [Finset.sum_range_succ]

/-- Degree-`2` coefficient of `f_2 * g_2` is `0`. -/
theorem coeff_two_thinnedExp_two_mul_g2 : PowerSeries.coeff 2 (PowerSeries.thinnedExp ℝ
    (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2) * analyticWitnessG2) = 0 := by
  rw [coeff_f2_mul_g2_small (by omega)]; norm_num [Finset.sum_range_succ, Nat.factorial_two]

/-- Degree-`3` coefficient of `f_2 * g_2` is `0`. -/
theorem coeff_three_thinnedExp_two_mul_g2 : PowerSeries.coeff 3 (PowerSeries.thinnedExp ℝ
    (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2) * analyticWitnessG2) = 0 := by
  rw [coeff_f2_mul_g2_small (by omega)]; norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Degree-`4` coefficient of `f_2 * g_2` is `-1 / 48`. -/
theorem coeff_four_thinnedExp_two_mul_g2 : PowerSeries.coeff 4 (PowerSeries.thinnedExp ℝ
    (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2) * analyticWitnessG2) = -(1 / 48) := by
  rw [coeff_f2_mul_g2_small (by omega)]; norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Degree-`5` coefficient of `f_2 * g_2` is `-1 / 32`. -/
theorem coeff_five_thinnedExp_two_mul_g2 : PowerSeries.coeff 5 (PowerSeries.thinnedExp ℝ
    (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2) * analyticWitnessG2) = -(1 / 32) := by
  rw [coeff_f2_mul_g2_small (by omega)]; norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Degree-`6` coefficient of `f_2 * g_2` is `-31 / 2880`. -/
theorem coeff_six_thinnedExp_two_mul_g2 : PowerSeries.coeff 6 (PowerSeries.thinnedExp ℝ
    (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2) * analyticWitnessG2) = -(31 / 2880) := by
  rw [coeff_f2_mul_g2_small (by omega)]; norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Degree-`7` coefficient of `f_2 * g_2` is `-7 / 5760`. -/
theorem coeff_seven_thinnedExp_two_mul_g2 : PowerSeries.coeff 7 (PowerSeries.thinnedExp ℝ
    (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2) * analyticWitnessG2) = -(7 / 5760) := by
  rw [coeff_f2_mul_g2_small (by omega)]; norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private lemma sum_range_sub_three_coeff_f2_le {m : ℕ} (hm : 8 ≤ m) :
    ∑ k ∈ Finset.range (m - 3), PowerSeries.coeff k (PowerSeries.thinnedExp ℝ
      (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2)) * (2 : ℝ) ^ k ≤ f2AtTwo := by
  let f2 : ℝ⟦X⟧ := PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2)
  have h5le : 5 ≤ m - 3 := by omega
  rw [← Nat.add_sub_of_le h5le, Finset.sum_range_add]
  have hhead : ∑ k ∈ Finset.range 5, PowerSeries.coeff k f2 * (2 : ℝ) ^ k = 1 - 2 ^ 3 / 6 := by
    have h4 : ∀ k ∈ Finset.range 5, PowerSeries.coeff k f2 * (2 : ℝ) ^ k =
        (if k = 0 then (1 : ℝ) else if k = 1 then -1 else if k = 2 then 1 / 2
          else if k = 3 then -(1 / 6) else 0) * (2 : ℝ) ^ k := by
      intro k hk; rw [Finset.mem_range] at hk; rw [coeff_f2_le_seven k (by omega)]
      have hne6 : k ≠ 6 := by omega
      simp [hne6]
    rw [Finset.sum_congr rfl h4]; norm_num [Finset.sum_range_succ]
  have htail_eq :
      (∑ x ∈ Finset.range (m - 3 - 5), PowerSeries.coeff (5 + x) f2 * (2 : ℝ) ^ (5 + x)) =
        ∑ k ∈ (Finset.range (m - 3)).filter (fun k ↦ Even k ∧ 6 ≤ k),
          (2 : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [sum_range_shift_sub 5 (m - 3) h5le (fun k ↦ PowerSeries.coeff k f2 * (2 : ℝ) ^ k)]
    have hterm :
        (∑ k ∈ (Finset.range (m - 3)).filter (5 ≤ ·), PowerSeries.coeff k f2 * (2 : ℝ) ^ k) =
          ∑ k ∈ (Finset.range (m - 3)).filter (5 ≤ ·),
            if Even k ∧ 6 ≤ k then (2 : ℝ) ^ k / (k.factorial : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_filter] at hk
      rw [coeff_f2_ge_five hk.2]
      rcases Nat.even_or_odd k with hev | hodd
      · have hk6 : 6 ≤ k := by rcases hev with ⟨j, rfl⟩; omega
        simp [hev, hk6, inv_mul_eq_div]
      · simp [Nat.not_even_iff_odd.mpr hodd]
    rw [hterm, ← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hkm, _, h6⟩ ↦ ⟨hkm, h6⟩, fun ⟨hkm, hev, h6⟩ ↦ ⟨hkm, by omega, hev, h6⟩⟩
  have hcosh := sum_filter_even_ge_le_cosh_two_sub 6 (m - 3)
  have hpre : ∑ k ∈ (Finset.range 6).filter Even, (2 : ℝ) ^ k / (k.factorial : ℝ) =
      1 + 2 + 2 ^ 4 / 24 := by
    rw [show (Finset.range 6).filter Even = {0, 2, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [Nat.factorial_succ]
  rw [hhead, htail_eq, f2AtTwo_def]; linarith

private lemma coeff_f2_mul_g2_split_bound {m : ℕ} (hm : 8 ≤ m) : PowerSeries.coeff m
    (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2) *
      analyticWitnessG2) ≤ (1 / 2 : ℝ) ^ m * f2AtTwo + ∑ i ∈ Finset.range 4,
        PowerSeries.coeff (m - 3 + i) (PowerSeries.thinnedExp ℝ
          (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2)) *
          PowerSeries.coeff (3 - i) analyticWitnessG2 := by
  let f2 : ℝ⟦X⟧ := PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2)
  change PowerSeries.coeff m (f2 * analyticWitnessG2) ≤ _
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  dsimp only; rw [← (by omega : m - 3 + 4 = m + 1), Finset.sum_range_add]
  have hhead : (∑ k ∈ Finset.range (m - 3), PowerSeries.coeff k f2 *
      PowerSeries.coeff (m - k) analyticWitnessG2) ≤ (1 / 2 : ℝ) ^ m * f2AtTwo := by
    have hrew : (∑ k ∈ Finset.range (m - 3), PowerSeries.coeff k f2 *
        PowerSeries.coeff (m - k) analyticWitnessG2) = (1 / 2 : ℝ) ^ m *
          ∑ k ∈ Finset.range (m - 3), PowerSeries.coeff k f2 * (2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
      rw [coeff_analyticWitnessG2, ite_eq_right (by omega), one_half_pow_sub_eq (by omega)]; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left (sum_range_sub_three_coeff_f2_le hm) (by positivity)
  have htail : (∑ x ∈ Finset.range 4, PowerSeries.coeff (m - 3 + x) f2 *
      PowerSeries.coeff (m - (m - 3 + x)) analyticWitnessG2) = ∑ i ∈ Finset.range 4,
        PowerSeries.coeff (m - 3 + i) f2 * PowerSeries.coeff (3 - i) analyticWitnessG2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [show m - (m - 3 + i) = 3 - i by omega]
  rw [htail]; gcongr

/-- Sharp even-degree upper bound (`m = 2n`, `n ≥ 4`) for `coeff (2n) (f_2 * g_2)`. -/
theorem coeff_two_mul_thinnedExp_two_mul_g2_le {n : ℕ} (hn : 4 ≤ n) :
    PowerSeries.coeff (2 * n)
      (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2) *
        analyticWitnessG2) ≤
      (1 / 2 : ℝ) ^ (2 * n) * f2AtTwo +
        1 / (2 * ((2 * n - 2).factorial : ℝ)) + 1 / ((2 * n).factorial : ℝ) := by
  refine (coeff_f2_mul_g2_split_bound (m := 2 * n) (by omega)).trans_eq ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    coeff_f2_ge_five (by omega), coeff_f2_ge_five (by omega), coeff_f2_ge_five (by omega),
    coeff_f2_ge_five (by omega),
    ite_eq_right (Nat.not_even_iff_odd.mpr ⟨n - 2, by omega⟩), ite_eq_left ⟨n - 1, by omega⟩,
    ite_eq_right (Nat.not_even_iff_odd.mpr ⟨n - 1, by omega⟩), ite_eq_left ⟨n, by omega⟩,
    show 2 * n - 3 + 1 = 2 * n - 2 by omega, show 2 * n - 3 + 3 = 2 * n by omega]
  simp only [coeff_analyticWitnessG2]; norm_num [Nat.factorial_two]; ring

/-- Sharp repaired odd-degree upper bound (`m = 2n + 1`, `n ≥ 4`) for
`coeff (2n + 1) (f_2 * g_2)`. -/
theorem coeff_two_mul_add_one_thinnedExp_two_mul_g2_le {n : ℕ} (hn : 4 ≤ n) :
    PowerSeries.coeff (2 * n + 1)
      (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2) *
        analyticWitnessG2) ≤
      (1 / 2 : ℝ) ^ (2 * n + 1) * f2AtTwo +
        1 / (6 * ((2 * n - 2).factorial : ℝ)) + 1 / ((2 * n).factorial : ℝ) := by
  refine (coeff_f2_mul_g2_split_bound (m := 2 * n + 1) (by omega)).trans_eq ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    coeff_f2_ge_five (by omega), coeff_f2_ge_five (by omega), coeff_f2_ge_five (by omega),
    coeff_f2_ge_five (by omega),
    ite_eq_left ⟨n - 1, by omega⟩, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨n - 1, by omega⟩),
    ite_eq_left ⟨n, by omega⟩, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨n, by omega⟩),
    show 2 * n + 1 - 3 + 0 = 2 * n - 2 by omega, show 2 * n + 1 - 3 + 2 = 2 * n by omega]
  simp only [coeff_analyticWitnessG2]; norm_num [Nat.factorial_succ]; ring

private lemma inv_factorial_add_two_le {c : ℝ} (hc : 0 < c) (k : ℕ) (hk : 1 ≤ k) :
    1 / (c * ((k + 2).factorial : ℝ)) ≤ (1 / 4 : ℝ) * (1 / (c * (k.factorial : ℝ))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h12 : (4 : ℝ) ≤ (k + 1 + 1 : ℝ) * (k + 1 : ℝ) := by nlinarith
  have hkpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfac : (4 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast
    exact (mul_le_mul_of_nonneg_right h12 hkpos.le).trans_eq (by ring)
  have hmul : c * (k.factorial : ℝ) * 4 ≤ c * ((k + 2).factorial : ℝ) := by nlinarith
  have hcpos : (0 : ℝ) < c * (k.factorial : ℝ) := mul_pos hc hkpos
  rw [one_div_mul_one_div, mul_comm (4 : ℝ) (c * (k.factorial : ℝ))]
  exact one_div_le_one_div_of_le (by positivity) hmul

private lemma bound_step_neg {c : ℝ} (hc : 0 < c) (m a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ih : (1 / 2 : ℝ) ^ m * f2AtTwo + 1 / (c * (a.factorial : ℝ)) + 1 / (b.factorial : ℝ) < 0) :
    (1 / 2 : ℝ) ^ (m + 2) * f2AtTwo +
      1 / (c * ((a + 2).factorial : ℝ)) + 1 / ((b + 2).factorial : ℝ) < 0 := by
  have hpow : (1 / 2 : ℝ) ^ (m + 2) * f2AtTwo = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ m * f2AtTwo) := by
    rw [pow_add]; ring
  have hfa := inv_factorial_add_two_le hc a ha
  have hfb : 1 / ((b + 2).factorial : ℝ) ≤ (1 / 4 : ℝ) * (1 / (b.factorial : ℝ)) := by
    simpa using inv_factorial_add_two_le (c := 1) one_pos b hb
  linarith

/-- Strict negativity of the sharp even-degree remainder bound for all `n ≥ 4`. -/
theorem even_bound_neg_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (1 / 2 : ℝ) ^ (2 * n) * f2AtTwo +
      1 / (2 * ((2 * n - 2).factorial : ℝ)) + 1 / ((2 * n).factorial : ℝ) < 0 := by
  induction n, hn using Nat.le_induction with
  | base => have hf := f2AtTwo_lt_neg_fifth; norm_num [Nat.factorial_succ] at *; linarith
  | succ k hk ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 - 2 = (2 * k - 2) + 2 by omega]
    exact bound_step_neg (by norm_num) (2 * k) (2 * k - 2) (2 * k) (by omega) (by omega) ih

/-- Strict negativity of the sharp repaired odd-degree remainder bound for all `n ≥ 4`. -/
theorem odd_bound_neg_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (1 / 2 : ℝ) ^ (2 * n + 1) * f2AtTwo +
      1 / (6 * ((2 * n - 2).factorial : ℝ)) + 1 / ((2 * n).factorial : ℝ) < 0 := by
  induction n, hn using Nat.le_induction with
  | base => have hf := f2AtTwo_lt_neg_fifth; norm_num [Nat.factorial_succ] at *; linarith
  | succ k hk ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
      show 2 * (k + 1) - 2 = (2 * k - 2) + 2 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
    exact bound_step_neg (by norm_num) (2 * k + 1) (2 * k - 2) (2 * k) (by omega) (by omega) ih

/-- Positivity witness at `n = 4` and `a = 1 / 2`: the shifted odd-degree remainder bounds
`(1 / 2) ^ 9 * f2AtTwo + 1 / (3! * 5!) + 1 / 7!` and
`(1 / 4) * ((1 / 2) ^ 9 * f2AtTwo + 1 / (2! * 5!) + 1 / 7!)` are strictly positive. -/
theorem odd_unrepaired_bound_pos_at_four :
    0 < (1 / 2 : ℝ) ^ (2 * 4 + 1) * f2AtTwo +
        1 / ((Nat.factorial 3 : ℝ) * (Nat.factorial (2 * 4 - 3) : ℝ)) +
        1 / (Nat.factorial (2 * 4 - 1) : ℝ) ∧
      0 < (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (2 * 4 + 1) * f2AtTwo +
        1 / ((Nat.factorial 2 : ℝ) * (Nat.factorial (2 * 4 - 3) : ℝ)) +
        1 / (Nat.factorial (2 * 4 - 1) : ℝ)) := by
  have hf := neg_quarter_lt_f2AtTwo
  norm_num [Nat.factorial_succ] at *
  constructor <;> linarith

/-- Nonnegativity of all real coefficients of the unit reciprocal of
`thinnedExp ℝ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2)`. -/
theorem thm_analytic2 : PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit
    (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2)) 1) := by
  let f2 : ℝ⟦X⟧ := PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2)
  let p2 : ℝ⟦X⟧ := 1 - f2 * analyticWitnessG2
  have hp0 : PowerSeries.constantCoeff p2 = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [p2, map_sub, PowerSeries.coeff_one, ↓reduceIte]
    rw [coeff_zero_thinnedExp_two_mul_g2, sub_self]
  have hmul_nonpos : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff m (f2 * analyticWitnessG2) ≤ 0 := by
    intro m hm; rcases Nat.lt_or_ge m 8 with hm8 | hm8
    · rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
      exacts [by omega, by rw [coeff_one_thinnedExp_two_mul_g2],
        by rw [coeff_two_thinnedExp_two_mul_g2], by rw [coeff_three_thinnedExp_two_mul_g2],
        by rw [coeff_four_thinnedExp_two_mul_g2]; norm_num,
        by rw [coeff_five_thinnedExp_two_mul_g2]; norm_num,
        by rw [coeff_six_thinnedExp_two_mul_g2]; norm_num,
        by rw [coeff_seven_thinnedExp_two_mul_g2]; norm_num, by omega]
    · rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · rw [← two_mul]
        exact (coeff_two_mul_thinnedExp_two_mul_g2_le (by omega)).trans
          (even_bound_neg_of_four_le (by omega)).le
      · exact (coeff_two_mul_add_one_thinnedExp_two_mul_g2_le (by omega)).trans
          (odd_bound_neg_of_four_le (by omega)).le
  have hp_nn : PowerSeries.HasNonnegCoeffs p2 := by
    rw [PowerSeries.hasNonnegCoeffs_iff]; rintro (_ | m)
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, hp0]
    · rw [show p2 = 1 - f2 * analyticWitnessG2 from rfl, map_sub, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero m), zero_sub, neg_nonneg]
      exact hmul_nonpos (m + 1) (Nat.succ_pos m)
  exact PowerSeries.hasNonnegCoeffs_invOfUnit_of_mul_eq_one_sub
    (PowerSeries.constantCoeff_thinnedExp ℝ _ _) hp0 hasNonnegCoeffs_analyticWitnessG2 hp_nn
    (sub_sub_cancel 1 (f2 * analyticWitnessG2)).symm

/-- Field-inverse form of `thm_analytic2`. -/
theorem thm_analytic2_inv : PowerSeries.HasNonnegCoeffs
    (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2))⁻¹ := by
  rw [← PowerSeries.invOfUnit_eq' _ 1 (by simp)]; exact thm_analytic2

/-- Rational-coefficient form of `thm_analytic2`. -/
theorem thm_analytic2_rat : PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit
    (PowerSeries.thinnedExp ℚ (thinnedExpExtremalOdd 2) (thinnedExpExtremalEven 2)) 1) :=
  (PowerSeries.hasNonnegCoeffs_invOfUnit_thinnedExp_rat_iff_real _ _).mpr thm_analytic2

/-- Initial-gap reciprocal nonnegativity for `m = 2`: for arbitrary `A : Set ℕ`,
`B ⊆ {b : ℕ | Even b ∧ 0 < b}` with `{1, 2, 3} ⊆ A ∪ B` and `4 ∉ A ∪ B`,
`invOfUnit (thinnedExp ℚ A B) 1` has all nonnegative coefficients. -/
theorem conj_sufficient_m_two {A B : Set ℕ} (hB : B ⊆ {b : ℕ | Even b ∧ 0 < b})
    (hinit : ∀ k, 1 ≤ k → k < 4 → k ∈ A ∪ B) (hmiss : 4 ∉ A ∪ B) :
    PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) :=
  cor_sufficientreduce_rat hB hinit hmiss thm_analytic2_rat

end CaseM2

/-! ### Parameter Obstruction at `m = 5` (Section 5.3) -/

section CaseM5

/-- Auxiliary multiplier family `g_5(a) = ∑_{n ≤ 9} X^n / n! + ∑_{n ≥ 10} a^n X^n`. -/
noncomputable def analyticWitnessG5 (a : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n ≤ 9 then 1 / (n.factorial : ℝ) else a ^ n

/-- Definitional unfolding of `analyticWitnessG5`. -/
theorem analyticWitnessG5_def (a : ℝ) : analyticWitnessG5 a =
    PowerSeries.mk fun n ↦ if n ≤ 9 then 1 / (n.factorial : ℝ) else a ^ n := rfl

/-- Coefficient formula for `analyticWitnessG5 a`. -/
@[simp]
theorem coeff_analyticWitnessG5 (a : ℝ) (n : ℕ) : PowerSeries.coeff n (analyticWitnessG5 a) =
    if n ≤ 9 then 1 / (n.factorial : ℝ) else a ^ n := by
  rw [analyticWitnessG5_def, PowerSeries.coeff_mk]

private lemma bernstein_pow_expand (N d : ℕ) (hd : d ≤ N) (u : ℝ) :
    u ^ d = ∑ j ∈ Finset.range (N + 1),
      (if d ≤ j then ((j.choose d : ℝ) / (Nat.choose N d : ℝ)) else 0) *
        (Nat.choose N j : ℝ) * u ^ j * (1 - u) ^ (N - j) := by
  rw [show u ^ d = u ^ d * (u + (1 - u)) ^ (N - d) by simp, add_pow, Finset.mul_sum]
  have hshift : (∑ k ∈ Finset.range (N - d + 1),
        u ^ d * (u ^ k * (1 - u) ^ (N - d - k) * ((N - d).choose k : ℝ))) =
      ∑ j ∈ (Finset.range (N + 1)).filter (d ≤ ·), ((j.choose d : ℝ) / (Nat.choose N d : ℝ)) *
        (Nat.choose N j : ℝ) * u ^ j * (1 - u) ^ (N - j) := by
    refine Finset.sum_bij (fun k _ ↦ d + k)
      (fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega), by omega⟩)
      (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ⟨j - d, Finset.mem_range.mpr
        (by rw [Finset.mem_filter, Finset.mem_range] at hj; omega),
        by rw [Finset.mem_filter] at hj; omega⟩) ?_
    intro k hk; rw [Finset.mem_range] at hk
    have hchoose_nat : Nat.choose N (d + k) * (d + k).choose d =
        Nat.choose N d * (N - d).choose k := by
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul (n := N) (k := d + k) (s := d) (by omega)
    have hchoose : (Nat.choose N (d + k) : ℝ) * ((d + k).choose d : ℝ) =
        (Nat.choose N d : ℝ) * ((N - d).choose k : ℝ) := by exact_mod_cast hchoose_nat
    have hpos : (Nat.choose N d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
    have hdiv : ((d + k).choose d : ℝ) / (Nat.choose N d : ℝ) * (Nat.choose N (d + k) : ℝ) =
        ((N - d).choose k : ℝ) := by
      rw [div_mul_eq_mul_div, mul_comm ((d + k).choose d : ℝ), hchoose, mul_div_cancel_left₀ _ hpos]
    rw [hdiv, show N - (d + k) = N - d - k by omega, pow_add]; ring
  rw [hshift, Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

private def f5BernsteinInt (j : ℕ) : ℤ :=
  (25 : ℤ) ^ 19 * 76 * 829 + ∑ d ∈ Finset.Ico 10 (j + 1),
    (-1 : ℤ) ^ (19 - d) * 6 ^ d * 25 ^ (19 - d) * (d.factorial : ℤ) * (j.choose d : ℤ)

private lemma f5BernsteinInt_ge (j : Fin 20) :
    (Nat.factorial 19 : ℤ) * 25 ^ 19 ≤ 10 ^ 14 * f5BernsteinInt j.val := by
  revert j; decide

private lemma coeff_20_f5_mul_g5_pos {a : ℝ} (ha0 : a ≤ 0) :
    1 / ((Nat.factorial 20 : ℕ) : ℝ) ≤ PowerSeries.coeff 20 (PowerSeries.thinnedExp ℝ
      (thinnedExpExtremalOdd 5) (thinnedExpExtremalEven 5) * analyticWitnessG5 a) := by
  let f5 : ℝ⟦X⟧ := PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 5) (thinnedExpExtremalEven 5)
  change 1 / ((Nat.factorial 20 : ℕ) : ℝ) ≤ PowerSeries.coeff 20 (f5 * analyticWitnessG5 a)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm_nonneg : ∀ k ∈ Finset.range 21,
      0 ≤ PowerSeries.coeff k f5 * PowerSeries.coeff (20 - k) (analyticWitnessG5 a) := by
    intro k hk; rw [Finset.mem_range] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [PowerSeries.coeff_thinnedExp_zero, coeff_analyticWitnessG5, ite_eq_right (by omega),
        show a ^ 20 = (-a) ^ 20 by ring, one_mul]; exact pow_nonneg (neg_nonneg.mpr ha0) 20
    · rw [coeff_thinnedExp_extremal 5 k hkpos, coeff_analyticWitnessG5]
      by_cases hk10 : k < 10
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        have hpar : (-1 : ℝ) ^ (20 - k) = (-1 : ℝ) ^ k := by
          rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k)]; congr 1; omega
        rw [show ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * a ^ (20 - k) =
            (-a) ^ (20 - k) / (k.factorial : ℝ) by
          conv_rhs => rw [neg_eq_neg_one_mul, mul_pow, hpar]
          ring]
        exact div_nonneg (pow_nonneg (neg_nonneg.mpr ha0) _) (by positivity)
      · rw [ite_eq_right (by omega)]
        by_cases hk10eq : k = 10
        · simp [hk10eq]
        · rw [ite_eq_left (by omega : 20 - k ≤ 9)]; split_ifs <;> positivity
  have hle := Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr (by omega : 20 < 21))
  have hc20 : PowerSeries.coeff 20 f5 * PowerSeries.coeff (20 - 20) (analyticWitnessG5 a) =
      1 / ((Nat.factorial 20 : ℕ) : ℝ) := by
    rw [coeff_thinnedExp_extremal 5 20 (by omega), coeff_analyticWitnessG5]; norm_num [Nat.even_iff]
  linarith

private lemma bernstein_sum_one (u : ℝ) :
    (1 : ℝ) = ∑ j ∈ Finset.range 20, (Nat.choose 19 j : ℝ) * u ^ j * (1 - u) ^ (19 - j) := by
  calc (1 : ℝ) = (u + (1 - u)) ^ 19 := by rw [add_sub_cancel, one_pow]
    _ = ∑ j ∈ Finset.range 20, u ^ j * (1 - u) ^ (19 - j) * (Nat.choose 19 j : ℝ) :=
        add_pow u (1 - u) 19
    _ = _ := Finset.sum_congr rfl fun j _ ↦ by ring

private lemma coeff_19_f5_mul_g5_bernstein (a : ℝ) : ((Nat.factorial 19 : ℝ) * 25 ^ 19) *
    PowerSeries.coeff 19 (PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 5)
      (thinnedExpExtremalEven 5) * analyticWitnessG5 a) = ∑ j ∈ Finset.range 20,
      (f5BernsteinInt j : ℝ) * (Nat.choose 19 j : ℝ) *
        (a / (6 / 25 : ℝ)) ^ j * (1 - a / (6 / 25 : ℝ)) ^ (19 - j) := by
  let f5 : ℝ⟦X⟧ := PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 5) (thinnedExpExtremalEven 5)
  let u : ℝ := a / (6 / 25 : ℝ)
  change ((Nat.factorial 19 : ℝ) * 25 ^ 19) * PowerSeries.coeff 19 (f5 * analyticWitnessG5 a) =
    ∑ j ∈ Finset.range 20,
      (f5BernsteinInt j : ℝ) * (Nat.choose 19 j : ℝ) * u ^ j * (1 - u) ^ (19 - j)
  conv_lhs => rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one, show (19 + 1 : ℕ) = 10 + 10 by rfl, Finset.sum_range_add]
  have hconst_sum : (∑ x ∈ Finset.range 10, PowerSeries.coeff (10 + x) f5 *
      PowerSeries.coeff (19 - (10 + x)) (analyticWitnessG5 a)) = (829 : ℝ) / 1600593426432000 := by
    have hterm : ∀ x ∈ Finset.range 10, PowerSeries.coeff (10 + x) f5 *
        PowerSeries.coeff (19 - (10 + x)) (analyticWitnessG5 a) =
        (if Even (10 + x) ∧ 10 + x ≠ 10 then 1 / ((10 + x).factorial : ℝ) else 0) *
          (1 / ((19 - (10 + x)).factorial : ℝ)) := by
      intro x hx; rw [Finset.mem_range] at hx
      rw [coeff_thinnedExp_extremal 5 (10 + x) (by omega),
        ite_eq_right (by omega : ¬ 10 + x < 2 * 5),
        coeff_analyticWitnessG5, ite_eq_left (by omega : 19 - (10 + x) ≤ 9)]
    rw [Finset.sum_congr rfl hterm]
    norm_num [Finset.sum_range_succ, Nat.factorial_succ, Nat.even_iff]
  have hDconst : ((Nat.factorial 19 : ℝ) * 25 ^ 19) * ((829 : ℝ) / 1600593426432000) =
      ∑ j ∈ Finset.range 20, ((25 : ℤ) ^ 19 * 76 * 829 : ℝ) *
        (Nat.choose 19 j : ℝ) * u ^ j * (1 - u) ^ (19 - j) := by
    rw [show ((Nat.factorial 19 : ℝ) * 25 ^ 19) * ((829 : ℝ) / 1600593426432000) =
      ((25 : ℤ) ^ 19 * 76 * 829 : ℝ) by norm_num [Nat.factorial_succ]]
    conv_lhs => rw [← mul_one ((25 : ℤ) ^ 19 * 76 * 829 : ℝ), bernstein_sum_one u]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hhead_bij : ((Nat.factorial 19 : ℝ) * 25 ^ 19) * (∑ k ∈ Finset.range 10,
      PowerSeries.coeff k f5 * PowerSeries.coeff (19 - k) (analyticWitnessG5 a)) =
      ∑ d ∈ Finset.Ico 10 20, ((-1 : ℝ) ^ (19 - d) * 6 ^ d * 25 ^ (19 - d) *
        (Nat.factorial 19 : ℝ) / ((19 - d).factorial : ℝ)) * u ^ d := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun k _ ↦ 19 - k)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨by rw [Finset.mem_range] at hk; omega,
        by rw [Finset.mem_range] at hk; omega⟩)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
      (fun d hd ↦ ⟨19 - d, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hd; omega),
        by rw [Finset.mem_Ico] at hd; omega⟩) ?_
    intro k hk; rw [Finset.mem_range] at hk
    have hf5k : PowerSeries.coeff k f5 = (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp [f5]
      · rw [coeff_thinnedExp_extremal 5 k hk1, ite_eq_left (by omega)]
    rw [hf5k, coeff_analyticWitnessG5, ite_eq_right (by omega),
      (mul_div_cancel₀ a (by norm_num) : (6 / 25 : ℝ) * u = a).symm, mul_pow,
      show 19 - (19 - k) = k by omega]
    have h25 : (25 : ℝ) ^ 19 * ((6 / 25 : ℝ) ^ (19 - k)) = 6 ^ (19 - k) * 25 ^ k := by
      rw [div_pow, show (25 : ℝ) ^ 19 = (25 : ℝ) ^ (19 - k) * (25 : ℝ) ^ k by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]]; field_simp
    calc ((Nat.factorial 19 : ℝ) * 25 ^ 19) * (((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
          ((6 / 25 : ℝ) ^ (19 - k) * u ^ (19 - k)))
        = ((Nat.factorial 19 : ℝ) * ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
            (25 ^ 19 * (6 / 25 : ℝ) ^ (19 - k))) * u ^ (19 - k) := by ring
      _ = _ := by rw [h25]; ring
  have hhead_bern : (∑ d ∈ Finset.Ico 10 20, ((-1 : ℝ) ^ (19 - d) * 6 ^ d * 25 ^ (19 - d) *
      (Nat.factorial 19 : ℝ) / ((19 - d).factorial : ℝ)) * u ^ d) =
      ∑ j ∈ Finset.range 20, (∑ d ∈ Finset.Ico 10 (j + 1), ((-1 : ℤ) ^ (19 - d) * 6 ^ d *
        25 ^ (19 - d) * (d.factorial : ℤ) * (j.choose d : ℤ) : ℝ)) *
        (Nat.choose 19 j : ℝ) * u ^ j * (1 - u) ^ (19 - j) := by
    have hexp : ∀ d ∈ Finset.Ico 10 20, ((-1 : ℝ) ^ (19 - d) * 6 ^ d * 25 ^ (19 - d) *
        (Nat.factorial 19 : ℝ) / ((19 - d).factorial : ℝ)) * u ^ d =
        ∑ j ∈ Finset.range 20, (if d ≤ j then ((-1 : ℤ) ^ (19 - d) * 6 ^ d * 25 ^ (19 - d) *
          (d.factorial : ℤ) * (j.choose d : ℤ) : ℝ) else 0) *
          (Nat.choose 19 j : ℝ) * u ^ j * (1 - u) ^ (19 - j) := by
      intro d hd; rw [Finset.mem_Ico] at hd
      rw [bernstein_pow_expand 19 d (by omega) u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hdj
      · have hfac : (Nat.factorial 19 : ℝ) = (Nat.choose 19 d : ℝ) * (d.factorial : ℝ) *
            ((19 - d).factorial : ℝ) := by
          exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ 19)).symm
        have hcpos : (Nat.choose 19 d : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hfpos : ((19 - d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac]; push_cast; field_simp
      · ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    simp_rw [← Finset.sum_mul]; congr 3
    rw [← Finset.sum_filter, show (Finset.Ico 10 20).filter (· ≤ j) = Finset.Ico 10 (j + 1) by
      ext d; simp only [Finset.mem_filter, Finset.mem_Ico]; omega]
  rw [mul_add, hconst_sum, hDconst, hhead_bij, hhead_bern, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [f5BernsteinInt]; push_cast; ring

/-- **Parameter obstruction at `m = 5`**: there is no real scalar `a : ℝ` for which
`1 - f_5 * g_5(a)` has all nonnegative coefficients, where `f_5` is the `m = 5` extremal series
and `g_5(a)` is `analyticWitnessG5 a`. -/
theorem not_exists_a_m_five :
    ¬ ∃ a : ℝ, PowerSeries.HasNonnegCoeffs (1 - PowerSeries.thinnedExp ℝ
      (thinnedExpExtremalOdd 5) (thinnedExpExtremalEven 5) * analyticWitnessG5 a) := by
  rintro ⟨a, ha⟩
  let f5 : ℝ⟦X⟧ := PowerSeries.thinnedExp ℝ (thinnedExpExtremalOdd 5) (thinnedExpExtremalEven 5)
  have hnonpos : ∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n (f5 * analyticWitnessG5 a) ≤ 0 := by
    intro n hn; have hcoeff := ha.coeff_nonneg n
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), zero_sub, neg_nonneg] at hcoeff
    exact hcoeff
  rcases le_or_gt a 0 with ha0 | ha0
  · have h20 := coeff_20_f5_mul_g5_pos ha0; have hneg20 := hnonpos 20 (by omega)
    have hpos20 : (0 : ℝ) < 1 / ((Nat.factorial 20 : ℕ) : ℝ) := by positivity
    linarith
  · have hc10_eq : PowerSeries.coeff 10 (f5 * analyticWitnessG5 a) =
        a ^ 10 - 2 / ((Nat.factorial 10 : ℕ) : ℝ) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ]
      have h10f : PowerSeries.coeff 10 f5 = 0 := by
        rw [coeff_thinnedExp_extremal 5 10 (by omega)]; simp
      have htail : (∑ k ∈ Finset.range 10, PowerSeries.coeff k f5 *
            PowerSeries.coeff (10 - k) (analyticWitnessG5 a)) = a ^ 10 +
          ∑ k ∈ Finset.Ico 1 10, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
            (1 / ((10 - k).factorial : ℝ)) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 10)]
        have h0 : PowerSeries.coeff 0 f5 * PowerSeries.coeff (10 - 0) (analyticWitnessG5 a) =
            a ^ 10 := by rw [PowerSeries.coeff_thinnedExp_zero, coeff_analyticWitnessG5]; simp
        rw [h0]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
        rw [coeff_thinnedExp_extremal 5 k hk.1, ite_eq_left (by omega : k < 2 * 5),
          coeff_analyticWitnessG5, ite_eq_left (by omega : 10 - k ≤ 9)]
      have hnum : (∑ k ∈ Finset.Ico 1 10, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
          (1 / ((10 - k).factorial : ℝ))) = -(2 / ((Nat.factorial 10 : ℕ) : ℝ)) := by
        norm_num [Finset.sum_Ico_succ_top, Nat.factorial_succ]
      rw [h10f, zero_mul, add_zero, htail, hnum]; ring
    have ha10 : a ^ 10 ≤ 2 / ((Nat.factorial 10 : ℕ) : ℝ) := by
      have h10 := hnonpos 10 (by omega); linarith
    have ha10_lt : a ^ 10 < (6 / 25 : ℝ) ^ 10 := lt_of_le_of_lt ha10
      (by norm_num [Nat.factorial_succ])
    have ha_lt : a < 6 / 25 := by
      by_contra hle; push Not at hle
      exact (pow_le_pow_left₀ (by positivity) hle 10).not_gt ha10_lt
    let u : ℝ := a / (6 / 25 : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr ((div_le_one (by norm_num)).mpr ha_lt.le)
    have hDpos : (0 : ℝ) < (Nat.factorial 19 : ℝ) * 25 ^ 19 := by positivity
    have hlow : (Nat.factorial 19 : ℝ) * 25 ^ 19 ≤ 10 ^ 14 * (((Nat.factorial 19 : ℝ) *
        25 ^ 19) * PowerSeries.coeff 19 (f5 * analyticWitnessG5 a)) := by
      rw [coeff_19_f5_mul_g5_bernstein a, Finset.mul_sum]
      have hterm_ge : ∀ j ∈ Finset.range 20, ((Nat.factorial 19 : ℝ) * 25 ^ 19) *
          ((Nat.choose 19 j : ℝ) * u ^ j * (1 - u) ^ (19 - j)) ≤ 10 ^ 14 *
            ((f5BernsteinInt j : ℝ) * (Nat.choose 19 j : ℝ) * u ^ j * (1 - u) ^ (19 - j)) := by
        intro j hj; rw [Finset.mem_range] at hj
        have hbj : (Nat.factorial 19 : ℝ) * 25 ^ 19 ≤ 10 ^ 14 * (f5BernsteinInt j : ℝ) := by
          exact_mod_cast f5BernsteinInt_ge ⟨j, hj⟩
        have hnonneg : 0 ≤ (Nat.choose 19 j : ℝ) * u ^ j * (1 - u) ^ (19 - j) := by positivity
        exact (mul_le_mul_of_nonneg_right hbj hnonneg).trans_eq (by ring)
      have hsum_ge := Finset.sum_le_sum hterm_ge
      rw [← Finset.mul_sum, ← bernstein_sum_one u, mul_one] at hsum_ge; exact hsum_ge
    have hneg19 := hnonpos 19 (by omega); nlinarith

end CaseM5

end Papers.arxiv_2303_14057
