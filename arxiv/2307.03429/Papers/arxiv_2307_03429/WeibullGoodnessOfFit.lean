
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, Simos Meintanis,
   "Mle-equivariance, data transformations and invariant tests of fit", arXiv:2307.03429,
   https://arxiv.org/abs/2307.03429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2307_03429.InvariantTests

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Parameter-Free Weibull Goodness-of-Fit Tests

This module formalizes Section 4 of Matsui and Meintanis (`arXiv:2307.03429v1`): the three
exponentiality test statistics applied to the standardized Weibull sample
`\widehat{Y}_j = (X_j / \widehat{c}_n)^{\widehat{\kappa}_n}`—namely the Anderson–Darling
statistic `\mathrm{AD}_n`, the Henze–Meintanis empirical Laplace transform statistic
`\mathrm{HM}_n`, and the Rayner–Best smooth Laguerre test statistic `\mathrm{RB}_n`—together
with their nonnegativity, invariance under root-type transformations `(X_1, …, X_n) ↦
(a X_1^{1/b}, …, a X_n^{1/b})`, and parameter-free null distributions under any Weibull law.

## Main declarations

* `orderStat`, `monotone_orderStat`, `measurable_orderStat`, `expTransformOrderStat`,
  `measurable_expTransformOrderStat`: order statistics
  `\widehat{Y}_{(1)} \le \dots \le \widehat{Y}_{(n)}` via `Tuple.sort`, their Borel measurability,
  and exponential-CDF transforms `Z_{(j)} = 1 - \exp(-\widehat{Y}_{(j)})`.
* `andersonDarlingExpStat`, `measurable_andersonDarlingExpStat`, `andersonDarlingWeibullTest`,
  `measurable_andersonDarlingWeibullTest`,
  `isRootTransformInvariantTest_andersonDarlingWeibullTest`: the Anderson–Darling test statistic
  `\mathrm{AD}_n`, its measurability, and its root-transform invariance.
* `henzeMeintanisExpStat`, `measurable_henzeMeintanisExpStat`, `henzeMeintanisExpStat_nonneg`,
  `henzeMeintanisWeibullTest`, `measurable_henzeMeintanisWeibullTest`,
  `isRootTransformInvariantTest_henzeMeintanisWeibullTest`: the Henze–Meintanis test statistic
  `\mathrm{HM}_n`, its measurability, its nonnegativity on nonnegative samples via the weighted
  Laplace-transform representation, and its root-transform invariance.
* `laguerreTwo`, `laguerreThree`, `raynerBestExpStat`, `measurable_raynerBestExpStat`,
  `raynerBestExpStat_nonneg`, `raynerBestWeibullTest`, `measurable_raynerBestWeibullTest`,
  `isRootTransformInvariantTest_raynerBestWeibullTest`: Laguerre polynomials `L_2, L_3`, the
  Rayner–Best smooth test statistic `\mathrm{RB}_n`, its measurability, its nonnegativity, and
  its root-transform invariance.
* `map_weibull_test_eq_expMeasure`: parameter-free null distribution corollary showing that
  under `Measure.pi (fun _ : Fin n ↦ weibullMeasure κ c)` with `c, κ > 0`, the distribution of
  any measurable root-transform invariant Weibull test statistic coincides with its distribution
  under `Measure.pi (fun _ : Fin n ↦ expMeasure 1)`.

## Source correspondence

`GOF_Weibull_arxiv.tex` (`arXiv:2307.03429v1`):
* Section 4 Anderson–Darling statistic `\mathrm{AD}_n` (lines 321–324): `orderStat`,
  `expTransformOrderStat`, `andersonDarlingExpStat`, `andersonDarlingWeibullTest`,
  `measurable_andersonDarlingWeibullTest`,
  `isRootTransformInvariantTest_andersonDarlingWeibullTest`.
* Section 4 Henze–Meintanis statistic `\mathrm{HM}_n` (lines 331–334): `henzeMeintanisExpStat`,
  `henzeMeintanisExpStat_nonneg`, `henzeMeintanisWeibullTest`,
  `measurable_henzeMeintanisWeibullTest`,
  `isRootTransformInvariantTest_henzeMeintanisWeibullTest`.
* Section 4 Rayner–Best smooth statistic `\mathrm{RB}_n` (lines 339–344): `laguerreTwo`,
  `laguerreThree`, `raynerBestExpStat`, `raynerBestExpStat_nonneg`, `raynerBestWeibullTest`,
  `measurable_raynerBestWeibullTest`, `isRootTransformInvariantTest_raynerBestWeibullTest`.
* Section 4 parameter-free reduction to unit exponentiality (lines 319 and 348):
  `map_weibull_test_eq_expMeasure`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2307_03429

/-! ### Order Statistics and Exponential CDF Transforms -/

/-- The `j`-th order statistic `y_{(j)}` of a sample `y : Fin n → ℝ`, sorted in nondecreasing
order via `Tuple.sort y`. -/
@[nolint defsWithUnderscore]
noncomputable def orderStat {n : ℕ} (y : Fin n → ℝ) (j : Fin n) : ℝ :=
  y (Tuple.sort y j)

theorem orderStat_apply {n : ℕ} (y : Fin n → ℝ) (j : Fin n) :
    orderStat y j = y (Tuple.sort y j) := by
  unfold orderStat; rfl

/-- Order statistics are monotone in the rank index `j : Fin n`. -/
theorem monotone_orderStat {n : ℕ} (y : Fin n → ℝ) : Monotone (orderStat y) :=
  Tuple.monotone_sort y

/-- Order statistics preserve strict positivity. -/
theorem orderStat_pos {n : ℕ} {y : Fin n → ℝ} (hy : ∀ j, 0 < y j) (j : Fin n) :
    0 < orderStat y j := by
  rw [orderStat_apply]
  exact hy (Tuple.sort y j)

/-- Each order statistic `y ↦ y_{(j)}` is Borel-measurable on `ℝ^n`. -/
theorem measurable_orderStat {n : ℕ} (j : Fin n) :
    Measurable (fun y : Fin n → ℝ ↦ orderStat y j) := by
  refine measurable_of_Iic fun t ↦ ?_
  have hpre : (fun y : Fin n → ℝ ↦ orderStat y j) ⁻¹' Iic t =
      ⋃ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = j.1 + 1),
        ⋂ i ∈ S, (fun y : Fin n → ℝ ↦ y i) ⁻¹' Iic t := by
    ext y
    simp only [mem_preimage, mem_Iic, mem_iUnion, mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hy
      refine ⟨(Finset.Iic j).map (Tuple.sort y).toEmbedding, ?_, ?_⟩
      · rw [Finset.card_map, Fin.card_Iic]
      · intro i hi
        rcases Finset.mem_map.mp hi with ⟨k, hk, rfl⟩
        exact (monotone_orderStat y (Finset.mem_Iic.mp hk)).trans hy
    · rintro ⟨S, hcard, hS⟩
      let T : Finset (Fin n) := S.map (Tuple.sort y).symm.toEmbedding
      have hTcard : T.card = j.1 + 1 := by rw [Finset.card_map, hcard]
      have hex : ∃ k ∈ T, j ≤ k := by
        by_contra hall
        have hsub : T ⊆ Finset.Iio j := fun k hk ↦
          Finset.mem_Iio.mpr (lt_of_not_ge fun hjk ↦ hall ⟨k, hk, hjk⟩)
        have hle := Finset.card_le_card hsub
        rw [hTcard, Fin.card_Iio] at hle
        omega
      rcases hex with ⟨k, hk, hjk⟩
      rcases Finset.mem_map.mp hk with ⟨i, hiS, hki⟩
      have hsort : Tuple.sort y k = i := by
        have hk_eq : k = (Tuple.sort y).symm i := hki.symm
        rw [hk_eq, Equiv.apply_symm_apply]
      calc
        orderStat y j ≤ orderStat y k := monotone_orderStat y hjk
        _ = y i := by rw [orderStat_apply, hsort]
        _ ≤ t := hS i hiS
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable _) fun S _ ↦
    MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
      (measurable_pi_apply i) measurableSet_Iic

/-- Exponential probability-integral transform `Z_{(j)} = 1 - \exp(-y_{(j)})` of the order
statistics (Section 4, line 324). -/
@[nolint defsWithUnderscore]
noncomputable def expTransformOrderStat {n : ℕ} (y : Fin n → ℝ) (j : Fin n) : ℝ :=
  1 - Real.exp (-orderStat y j)

theorem expTransformOrderStat_apply {n : ℕ} (y : Fin n → ℝ) (j : Fin n) :
    expTransformOrderStat y j = 1 - Real.exp (-orderStat y j) := by
  unfold expTransformOrderStat; rfl

/-- Each exponential-CDF order statistic `y ↦ Z_{(j)}` is Borel-measurable. -/
theorem measurable_expTransformOrderStat {n : ℕ} (j : Fin n) :
    Measurable (fun y : Fin n → ℝ ↦ expTransformOrderStat y j) := by
  have heq : (fun y : Fin n → ℝ ↦ expTransformOrderStat y j) =
      fun y ↦ 1 - Real.exp (-orderStat y j) := by
    ext y
    exact expTransformOrderStat_apply y j
  rw [heq]
  exact measurable_const.sub (Real.measurable_exp.comp (measurable_orderStat j).neg)

/-- On positive samples, `Z_{(j)} ∈ (0, 1)` so `log Z_{(j)}` and `log (1 - Z_{(n+1-j)})`
are evaluated strictly inside the domain `(0, ∞)` of `Real.log`. -/
theorem expTransformOrderStat_mem_Ioo {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ j, 0 < y j) (j : Fin n) :
    expTransformOrderStat y j ∈ Ioo (0 : ℝ) 1 := by
  rw [expTransformOrderStat_apply]
  have hpos : 0 < orderStat y j := orderStat_pos hy j
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)),
    sub_lt_self 1 (Real.exp_pos _)⟩

/-! ### 1. Anderson–Darling Exponentiality and Weibull Test Statistic (`\mathrm{AD}_n`) -/

/-- The Anderson–Darling statistic for unit exponentiality (Section 4, lines 321–324):
`\mathrm{AD}_n(y) = -n - \frac{1}{n} \sum_{j=1}^n (2j - 1)(\log Z_{(j)} +
\log(1 - Z_{(n+1-j)}))`. -/
@[nolint defsWithUnderscore]
noncomputable def andersonDarlingExpStat {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  -(n : ℝ) - (1 / (n : ℝ)) *
    ∑ j : Fin n, ((2 * (j.1 + 1) - 1 : ℕ) : ℝ) *
      (Real.log (expTransformOrderStat y j) +
        Real.log (1 - expTransformOrderStat y (Fin.rev j)))

theorem andersonDarlingExpStat_def {n : ℕ} (y : Fin n → ℝ) :
    andersonDarlingExpStat y =
      -(n : ℝ) - (1 / (n : ℝ)) *
        ∑ j : Fin n, ((2 * (j.1 + 1) - 1 : ℕ) : ℝ) *
          (Real.log (expTransformOrderStat y j) +
            Real.log (1 - expTransformOrderStat y (Fin.rev j))) := by
  unfold andersonDarlingExpStat; rfl

/-- Measurability of the Anderson–Darling exponentiality test statistic. -/
theorem measurable_andersonDarlingExpStat {n : ℕ} :
    Measurable (@andersonDarlingExpStat n) := by
  have heq : (@andersonDarlingExpStat n) = fun y ↦
      -(n : ℝ) - (1 / (n : ℝ)) *
        ∑ j : Fin n, ((2 * (j.1 + 1) - 1 : ℕ) : ℝ) *
          (Real.log (expTransformOrderStat y j) +
            Real.log (1 - expTransformOrderStat y (Fin.rev j))) := by
    ext y
    exact andersonDarlingExpStat_def y
  rw [heq]
  refine measurable_const.sub (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_))
  exact measurable_const.mul
    ((Real.measurable_log.comp (measurable_expTransformOrderStat j)).add
      (Real.measurable_log.comp (measurable_const.sub
        (measurable_expTransformOrderStat (Fin.rev j)))))

/-- The Anderson–Darling Weibull test statistic `\mathrm{AD}_n(\widehat{Y}_1, …, \widehat{Y}_n)`
evaluated on standardized observations
`\widehat{Y}_j = (X_j / \widehat{c}_n)^{\widehat{\kappa}_n}`. -/
@[nolint defsWithUnderscore]
noncomputable def andersonDarlingWeibullTest {n : ℕ}
    (cHat kappaHat : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  andersonDarlingExpStat (scaleShapeStandardize cHat kappaHat x)

theorem andersonDarlingWeibullTest_def {n : ℕ}
    (cHat kappaHat : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    andersonDarlingWeibullTest cHat kappaHat x =
      andersonDarlingExpStat (scaleShapeStandardize cHat kappaHat x) := by
  unfold andersonDarlingWeibullTest; rfl

/-- Measurability of the Anderson–Darling Weibull test statistic when `ĉ` and `κ̂` are
measurable. -/
theorem measurable_andersonDarlingWeibullTest {n : ℕ}
    {cHat kappaHat : (Fin n → ℝ) → ℝ} (hc : Measurable cHat) (hκ : Measurable kappaHat) :
    Measurable (andersonDarlingWeibullTest cHat kappaHat) :=
  measurable_andersonDarlingExpStat.comp (measurable_scaleShapeStandardize hc hκ)

/-- Root-transform invariance (Eq. (3.6)) of the Anderson–Darling Weibull test. -/
theorem isRootTransformInvariantTest_andersonDarlingWeibullTest {n : ℕ}
    {cHat kappaHat : (Fin n → ℝ) → ℝ} (heq : IsScaleShapeEquivariant cHat kappaHat)
    (hcPos : ∀ x : Fin n → ℝ, (∀ j, 0 < x j) → 0 < cHat x) :
    IsRootTransformInvariantTest (andersonDarlingWeibullTest cHat kappaHat) :=
  isRootTransformInvariantTest_comp_scaleShapeStandardize heq hcPos andersonDarlingExpStat

/-! ### 2. Henze–Meintanis Empirical Laplace Transform Test Statistic (`\mathrm{HM}_n`) -/

/-- The Henze–Meintanis test statistic for unit exponentiality (Section 4, lines 331–334):
`\mathrm{HM}_n(y) = \frac{1}{n} \sum_{j,k=1}^n \frac{1 + (y_j + y_k + 2)^2}{(y_j + y_k + 1)^3}
- 2 \sum_{j=1}^n \frac{y_j + 2}{(y_j + 1)^2} + n`. -/
@[nolint defsWithUnderscore]
noncomputable def henzeMeintanisExpStat {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) *
      ∑ j : Fin n, ∑ k : Fin n, (1 + (y j + y k + 2) ^ 2) / (y j + y k + 1) ^ 3 -
    2 * ∑ j : Fin n, (y j + 2) / (y j + 1) ^ 2 + (n : ℝ)

theorem henzeMeintanisExpStat_def {n : ℕ} (y : Fin n → ℝ) :
    henzeMeintanisExpStat y =
      (1 / (n : ℝ)) *
          ∑ j : Fin n, ∑ k : Fin n, (1 + (y j + y k + 2) ^ 2) / (y j + y k + 1) ^ 3 -
        2 * ∑ j : Fin n, (y j + 2) / (y j + 1) ^ 2 + (n : ℝ) := by
  unfold henzeMeintanisExpStat; rfl

/-- Measurability of the Henze–Meintanis exponentiality test statistic. -/
theorem measurable_henzeMeintanisExpStat {n : ℕ} :
    Measurable (@henzeMeintanisExpStat n) := by
  have heq : (@henzeMeintanisExpStat n) = fun y ↦
      (1 / (n : ℝ)) *
          ∑ j : Fin n, ∑ k : Fin n, (1 + (y j + y k + 2) ^ 2) / (y j + y k + 1) ^ 3 -
        2 * ∑ j : Fin n, (y j + 2) / (y j + 1) ^ 2 + (n : ℝ) := by
    ext y
    exact henzeMeintanisExpStat_def y
  rw [heq]
  refine ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
    Finset.measurable_sum _ fun k _ ↦ ?_)).sub
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_))).add measurable_const
  · have hsum : Measurable (fun y : Fin n → ℝ ↦ y j + y k) :=
      (measurable_pi_apply j).add (measurable_pi_apply k)
    exact (measurable_const.add ((hsum.add measurable_const).pow_const 2)).div
      ((hsum.add measurable_const).pow_const 3)
  · exact ((measurable_pi_apply j).add measurable_const).div
      (((measurable_pi_apply j).add measurable_const).pow_const 2)

private lemma integrableOn_pow_mul_exp {r : ℝ} (hr : 0 < r) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-(r * t))) (Ioi 0) := by
  have h : Integrable (fun x : ℝ ↦ x ^ m) (expMeasure r) :=
    TauCeti.Probability.integrable_pow_expMeasure hr m
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr] at h
  refine IntegrableOn.congr_fun (Integrable.const_mul h r⁻¹) (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  field_simp [hr.ne']

private lemma integral_pow_mul_exp {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-(r * t)) = (Nat.factorial m : ℝ) / r ^ (m + 1) := by
  have hi := TauCeti.Probability.integral_pow_expMeasure hr m
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr] at hi
  have hpull : (∫ t in Ioi (0 : ℝ), (r * Real.exp (-(r * t))) • t ^ m) =
      r * ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-(r * t)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  rw [hpull] at hi
  have hmul : r * ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-(r * t)) =
      r * ((Nat.factorial m : ℝ) / r ^ (m + 1)) := by
    rw [hi, pow_succ]
    field_simp [hr.ne']
  exact mul_left_cancel₀ hr.ne' hmul

private lemma integrableOn_sq_add_one_mul_exp {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ 2 * Real.exp (-(r * t))) (Ioi 0) := by
  have hint0 := integrableOn_pow_mul_exp hr 0
  have hint1 := integrableOn_pow_mul_exp hr 1
  have hint2 := integrableOn_pow_mul_exp hr 2
  exact IntegrableOn.congr_fun
    (Integrable.add (Integrable.add hint0 (Integrable.const_mul hint1 2)) hint2)
    (fun t _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi

private lemma integral_sq_add_one_mul_exp {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), (1 + t) ^ 2 * Real.exp (-(r * t)) =
      (1 + (r + 1) ^ 2) / r ^ 3 := by
  have hint0 := integrableOn_pow_mul_exp hr 0
  have hint1 := integrableOn_pow_mul_exp hr 1
  have hint2 := integrableOn_pow_mul_exp hr 2
  have hexp : EqOn (fun t : ℝ ↦ (1 + t) ^ 2 * Real.exp (-(r * t)))
      (fun t : ℝ ↦ (t ^ 0 * Real.exp (-(r * t)) + 2 * (t ^ 1 * Real.exp (-(r * t)))) +
        t ^ 2 * Real.exp (-(r * t))) (Ioi 0) := by
    intro t _; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hexp,
    MeasureTheory.integral_add
      (f := fun t : ℝ ↦ t ^ 0 * Real.exp (-(r * t)) + 2 * (t ^ 1 * Real.exp (-(r * t))))
      (g := fun t : ℝ ↦ t ^ 2 * Real.exp (-(r * t)))
      (Integrable.add hint0 (Integrable.const_mul hint1 2)) hint2,
    MeasureTheory.integral_add
      (f := fun t : ℝ ↦ t ^ 0 * Real.exp (-(r * t)))
      (g := fun t : ℝ ↦ 2 * (t ^ 1 * Real.exp (-(r * t))))
      hint0 (Integrable.const_mul hint1 2),
    MeasureTheory.integral_const_mul,
    integral_pow_mul_exp hr 0, integral_pow_mul_exp hr 1, integral_pow_mul_exp hr 2]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat]
  field_simp [hr.ne']
  ring

private lemma integrableOn_add_one_mul_exp {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) * Real.exp (-(r * t))) (Ioi 0) := by
  have hint0 := integrableOn_pow_mul_exp hr 0
  have hint1 := integrableOn_pow_mul_exp hr 1
  exact IntegrableOn.congr_fun (Integrable.add hint0 hint1)
    (fun t _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi

private lemma integral_add_one_mul_exp {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), (1 + t) * Real.exp (-(r * t)) = (r + 1) / r ^ 2 := by
  have hint0 := integrableOn_pow_mul_exp hr 0
  have hint1 := integrableOn_pow_mul_exp hr 1
  have hexp : EqOn (fun t : ℝ ↦ (1 + t) * Real.exp (-(r * t)))
      (fun t : ℝ ↦ t ^ 0 * Real.exp (-(r * t)) + t ^ 1 * Real.exp (-(r * t))) (Ioi 0) := by
    intro t _; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hexp,
    MeasureTheory.integral_add
      (f := fun t : ℝ ↦ t ^ 0 * Real.exp (-(r * t)))
      (g := fun t : ℝ ↦ t ^ 1 * Real.exp (-(r * t)))
      hint0 hint1,
    integral_pow_mul_exp hr 0, integral_pow_mul_exp hr 1]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  field_simp [hr.ne']
  ring

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi 0)) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Ioi 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have ha' : IntegrableOn (f a) (Ioi 0) := hf a (Finset.mem_insert_self a s)
    have hs' : IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Ioi 0) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine IntegrableOn.congr_fun (Integrable.add ha' hs') (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Finset.sum_insert ha]

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in Ioi (0 : ℝ), f i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have ha' : IntegrableOn (f a) (Ioi 0) := hf a (Finset.mem_insert_self a s)
    have hs' : IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Ioi 0) :=
      integrableOn_finset_sum' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : EqOn (fun t ↦ ∑ i ∈ insert a s, f i t)
        (fun t ↦ f a t + ∑ i ∈ s, f i t) (Ioi 0) := by
      intro t _; exact Finset.sum_insert ha
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_add (f := f a) (g := fun t ↦ ∑ i ∈ s, f i t) ha' hs',
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- **Nonnegativity of the Henze–Meintanis test statistic**: for `n ≥ 1` and any nonnegative
sample `y : Fin n → ℝ`, `\mathrm{HM}_n(y) \ge 0` (by its weighted `L^2` empirical Laplace
transform representation `\int_0^\infty (n^{-1/2} \sum_j e^{-t y_j} - n^{1/2}(1+t)^{-1})^2
(1+t)^2 e^{-t}\,dt \ge 0`). -/
theorem henzeMeintanisExpStat_nonneg {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ}
    (hy : ∀ j, 0 ≤ y j) :
    0 ≤ henzeMeintanisExpStat y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  let g : ℝ → ℝ := fun t ↦
    ((1 / Real.sqrt n) * (∑ j : Fin n, Real.exp (-t * y j)) * (1 + t) - Real.sqrt n) ^ 2 *
      Real.exp (-t)
  have hint_exp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) := by
    simpa using integrableOn_pow_mul_exp zero_lt_one 0
  have hsum_int : IntegrableOn
      (fun t : ℝ ↦ (1 / (n : ℝ)) *
        ∑ j : Fin n, ∑ k : Fin n, (1 + t) ^ 2 * Real.exp (-((y j + y k + 1) * t))) (Ioi 0) := by
    refine Integrable.const_mul ?_ _
    refine integrableOn_finset_sum' Finset.univ _ fun j _ ↦
      integrableOn_finset_sum' Finset.univ _ fun k _ ↦ ?_
    exact integrableOn_sq_add_one_mul_exp (by linarith [hy j, hy k])
  have hlin_int : IntegrableOn
      (fun t : ℝ ↦ 2 * ∑ j : Fin n, (1 + t) * Real.exp (-((y j + 1) * t))) (Ioi 0) := by
    refine Integrable.const_mul ?_ _
    refine integrableOn_finset_sum' Finset.univ _ fun j _ ↦ ?_
    exact integrableOn_add_one_mul_exp (by linarith [hy j])
  have hg_eq : EqOn g
      (fun t : ℝ ↦
        ((1 / (n : ℝ)) *
            ∑ j : Fin n, ∑ k : Fin n, (1 + t) ^ 2 * Real.exp (-((y j + y k + 1) * t)) -
          2 * ∑ j : Fin n, (1 + t) * Real.exp (-((y j + 1) * t))) +
          (n : ℝ) * Real.exp (-t)) (Ioi 0) := by
    intro t _
    dsimp only [g]
    have hsq : (1 / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
    have hmul_sq : (1 / Real.sqrt n) * Real.sqrt n = 1 :=
      one_div_mul_cancel (Real.sqrt_ne_zero'.mpr hn_pos)
    have hnsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hsum_sq : (∑ j : Fin n, Real.exp (-t * y j)) ^ 2 =
        ∑ j : Fin n, ∑ k : Fin n, Real.exp (-t * y j) * Real.exp (-t * y k) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    have hexp_jk : ∀ j k : Fin n,
        Real.exp (-t * y j) * Real.exp (-t * y k) * (1 + t) ^ 2 * Real.exp (-t) =
          (1 + t) ^ 2 * Real.exp (-((y j + y k + 1) * t)) := by
      intro j k
      have harg : -t * y j + -t * y k + -t = -((y j + y k + 1) * t) := by ring
      calc
        Real.exp (-t * y j) * Real.exp (-t * y k) * (1 + t) ^ 2 * Real.exp (-t)
          = (1 + t) ^ 2 * (Real.exp (-t * y j) * Real.exp (-t * y k) * Real.exp (-t)) := by ring
        _ = (1 + t) ^ 2 * Real.exp (-t * y j + -t * y k + -t) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ = (1 + t) ^ 2 * Real.exp (-((y j + y k + 1) * t)) := by rw [harg]
    have hexp_j : ∀ j : Fin n,
        Real.exp (-t * y j) * (1 + t) * Real.exp (-t) =
          (1 + t) * Real.exp (-((y j + 1) * t)) := by
      intro j
      have harg : -t * y j + -t = -((y j + 1) * t) := by ring
      calc
        Real.exp (-t * y j) * (1 + t) * Real.exp (-t)
          = (1 + t) * (Real.exp (-t * y j) * Real.exp (-t)) := by ring
        _ = (1 + t) * Real.exp (-t * y j + -t) := by rw [← Real.exp_add]
        _ = (1 + t) * Real.exp (-((y j + 1) * t)) := by rw [harg]
    have hlin_sum : (∑ j : Fin n, Real.exp (-t * y j)) * ((1 + t) * Real.exp (-t)) =
        ∑ j : Fin n, (Real.exp (-t * y j) * (1 + t) * Real.exp (-t)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hquad_sum : (∑ j : Fin n, ∑ k : Fin n, Real.exp (-t * y j) * Real.exp (-t * y k)) *
        ((1 + t) ^ 2 * Real.exp (-t)) =
        ∑ j : Fin n, ∑ k : Fin n,
          (Real.exp (-t * y j) * Real.exp (-t * y k) * (1 + t) ^ 2 * Real.exp (-t)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc
      ((1 / Real.sqrt n) * (∑ j : Fin n, Real.exp (-t * y j)) * (1 + t) - Real.sqrt n) ^ 2 *
          Real.exp (-t)
        = (1 / Real.sqrt n) ^ 2 * ((∑ j : Fin n, Real.exp (-t * y j)) ^ 2 *
            ((1 + t) ^ 2 * Real.exp (-t))) -
          2 * ((1 / Real.sqrt n) * Real.sqrt n) *
            ((∑ j : Fin n, Real.exp (-t * y j)) * ((1 + t) * Real.exp (-t))) +
          (Real.sqrt n) ^ 2 * Real.exp (-t) := by ring
      _ = ((1 / (n : ℝ)) *
            ∑ j : Fin n, ∑ k : Fin n,
              (Real.exp (-t * y j) * Real.exp (-t * y k) * (1 + t) ^ 2 * Real.exp (-t)) -
          2 * ∑ j : Fin n, (Real.exp (-t * y j) * (1 + t) * Real.exp (-t))) +
          (n : ℝ) * Real.exp (-t) := by
            rw [hsq, hmul_sq, hnsq, hsum_sq, hquad_sum, hlin_sum]
            ring
      _ = ((1 / (n : ℝ)) *
            ∑ j : Fin n, ∑ k : Fin n, (1 + t) ^ 2 * Real.exp (-((y j + y k + 1) * t)) -
          2 * ∑ j : Fin n, (1 + t) * Real.exp (-((y j + 1) * t))) +
          (n : ℝ) * Real.exp (-t) := by
            simp_rw [hexp_jk, hexp_j]
  have h1_eval : (∫ t in Ioi (0 : ℝ), (1 / (n : ℝ)) *
      ∑ j : Fin n, ∑ k : Fin n, (1 + t) ^ 2 * Real.exp (-((y j + y k + 1) * t))) =
      (1 / (n : ℝ)) *
        ∑ j : Fin n, ∑ k : Fin n, (1 + (y j + y k + 2) ^ 2) / (y j + y k + 1) ^ 3 := by
    rw [MeasureTheory.integral_const_mul,
      integral_finset_sum' Finset.univ _ fun j _ ↦ integrableOn_finset_sum' Finset.univ _ fun k _ ↦
        integrableOn_sq_add_one_mul_exp (by linarith [hy j, hy k])]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finset_sum' Finset.univ _ fun k _ ↦
      integrableOn_sq_add_one_mul_exp (by linarith [hy j, hy k])]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h := integral_sq_add_one_mul_exp (r := y j + y k + 1) (by linarith [hy j, hy k])
    have hr : y j + y k + 1 + 1 = y j + y k + 2 := by ring
    rwa [hr] at h
  have h2_eval : (∫ t in Ioi (0 : ℝ),
      2 * ∑ j : Fin n, (1 + t) * Real.exp (-((y j + 1) * t))) =
      2 * ∑ j : Fin n, (y j + 2) / (y j + 1) ^ 2 := by
    rw [MeasureTheory.integral_const_mul,
      integral_finset_sum' Finset.univ _ fun j _ ↦
        integrableOn_add_one_mul_exp (by linarith [hy j])]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := integral_add_one_mul_exp (r := y j + 1) (by linarith [hy j])
    have hr : y j + 1 + 1 = y j + 2 := by ring
    rwa [hr] at h
  have h3_eval : (∫ t in Ioi (0 : ℝ), (n : ℝ) * Real.exp (-t)) = (n : ℝ) := by
    have hi0 := integral_pow_mul_exp zero_lt_one 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add,
      pow_one, div_one] at hi0
    rw [MeasureTheory.integral_const_mul, hi0, mul_one]
  have hnonneg_int : 0 ≤ ∫ t in Ioi (0 : ℝ), g t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  rw [setIntegral_congr_fun measurableSet_Ioi hg_eq,
    MeasureTheory.integral_add
      (f := fun t : ℝ ↦
        (1 / (n : ℝ)) *
            ∑ j : Fin n, ∑ k : Fin n, (1 + t) ^ 2 * Real.exp (-((y j + y k + 1) * t)) -
          2 * ∑ j : Fin n, (1 + t) * Real.exp (-((y j + 1) * t)))
      (g := fun t : ℝ ↦ (n : ℝ) * Real.exp (-t))
      (Integrable.sub hsum_int hlin_int) (Integrable.const_mul hint_exp1 _),
    MeasureTheory.integral_sub
      (f := fun t : ℝ ↦ (1 / (n : ℝ)) *
        ∑ j : Fin n, ∑ k : Fin n, (1 + t) ^ 2 * Real.exp (-((y j + y k + 1) * t)))
      (g := fun t : ℝ ↦ 2 * ∑ j : Fin n, (1 + t) * Real.exp (-((y j + 1) * t)))
      hsum_int hlin_int,
    h1_eval, h2_eval, h3_eval, ← henzeMeintanisExpStat_def] at hnonneg_int
  exact hnonneg_int

/-- The Henze–Meintanis Weibull test statistic
`\mathrm{HM}_n(\widehat{Y}_1, …, \widehat{Y}_n)`. -/
@[nolint defsWithUnderscore]
noncomputable def henzeMeintanisWeibullTest {n : ℕ}
    (cHat kappaHat : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  henzeMeintanisExpStat (scaleShapeStandardize cHat kappaHat x)

theorem henzeMeintanisWeibullTest_def {n : ℕ}
    (cHat kappaHat : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    henzeMeintanisWeibullTest cHat kappaHat x =
      henzeMeintanisExpStat (scaleShapeStandardize cHat kappaHat x) := by
  unfold henzeMeintanisWeibullTest; rfl

/-- Measurability of the Henze–Meintanis Weibull test statistic when `ĉ` and `κ̂` are
measurable. -/
theorem measurable_henzeMeintanisWeibullTest {n : ℕ}
    {cHat kappaHat : (Fin n → ℝ) → ℝ} (hc : Measurable cHat) (hκ : Measurable kappaHat) :
    Measurable (henzeMeintanisWeibullTest cHat kappaHat) :=
  measurable_henzeMeintanisExpStat.comp (measurable_scaleShapeStandardize hc hκ)

/-- Root-transform invariance (Eq. (3.6)) of the Henze–Meintanis Weibull test. -/
theorem isRootTransformInvariantTest_henzeMeintanisWeibullTest {n : ℕ}
    {cHat kappaHat : (Fin n → ℝ) → ℝ} (heq : IsScaleShapeEquivariant cHat kappaHat)
    (hcPos : ∀ x : Fin n → ℝ, (∀ j, 0 < x j) → 0 < cHat x) :
    IsRootTransformInvariantTest (henzeMeintanisWeibullTest cHat kappaHat) :=
  isRootTransformInvariantTest_comp_scaleShapeStandardize heq hcPos henzeMeintanisExpStat

/-! ### 3. Rayner–Best Smooth Laguerre Test Statistic (`\mathrm{RB}_n`) -/

/-- Laguerre polynomial of order 2: `L_2(z) = 1 - 2z + z^2 / 2` (Section 4, line 343). -/
@[nolint defsWithUnderscore]
noncomputable def laguerreTwo (z : ℝ) : ℝ :=
  1 - 2 * z + z ^ 2 / 2

theorem laguerreTwo_apply (z : ℝ) : laguerreTwo z = 1 - 2 * z + z ^ 2 / 2 := by
  unfold laguerreTwo; rfl

/-- Measurability of the order-2 Laguerre polynomial. -/
theorem measurable_laguerreTwo : Measurable laguerreTwo := by
  have heq : laguerreTwo = fun z : ℝ ↦ 1 - 2 * z + z ^ 2 / 2 := by
    ext z; exact laguerreTwo_apply z
  rw [heq]
  exact (measurable_const.sub (measurable_const.mul measurable_id)).add
    ((measurable_id.pow_const 2).div_const 2)

/-- Laguerre polynomial of order 3: `L_3(z) = 1 - 3z + 3z^2 / 2 - z^3 / 6` (Section 4, line 343). -/
@[nolint defsWithUnderscore]
noncomputable def laguerreThree (z : ℝ) : ℝ :=
  1 - 3 * z + 3 * z ^ 2 / 2 - z ^ 3 / 6

theorem laguerreThree_apply (z : ℝ) :
    laguerreThree z = 1 - 3 * z + 3 * z ^ 2 / 2 - z ^ 3 / 6 := by
  unfold laguerreThree; rfl

/-- Measurability of the order-3 Laguerre polynomial. -/
theorem measurable_laguerreThree : Measurable laguerreThree := by
  have heq : laguerreThree = fun z : ℝ ↦ 1 - 3 * z + 3 * z ^ 2 / 2 - z ^ 3 / 6 := by
    ext z; exact laguerreThree_apply z
  rw [heq]
  exact ((measurable_const.sub (measurable_const.mul measurable_id)).add
    ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2)).sub
    ((measurable_id.pow_const 3).div_const 6)

/-- The Rayner–Best smooth test statistic for unit exponentiality (Section 4, lines 339–340):
`\mathrm{RB}_n(y) = \frac{1}{n} (\sum_{j=1}^n L_2(y_j))^2 +
\frac{1}{n} (\sum_{j=1}^n L_3(y_j))^2`. -/
@[nolint defsWithUnderscore]
noncomputable def raynerBestExpStat {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * (∑ j : Fin n, laguerreTwo (y j)) ^ 2 +
    (1 / (n : ℝ)) * (∑ j : Fin n, laguerreThree (y j)) ^ 2

theorem raynerBestExpStat_def {n : ℕ} (y : Fin n → ℝ) :
    raynerBestExpStat y =
      (1 / (n : ℝ)) * (∑ j : Fin n, laguerreTwo (y j)) ^ 2 +
        (1 / (n : ℝ)) * (∑ j : Fin n, laguerreThree (y j)) ^ 2 := by
  unfold raynerBestExpStat; rfl

/-- Measurability of the Rayner–Best exponentiality test statistic. -/
theorem measurable_raynerBestExpStat {n : ℕ} :
    Measurable (@raynerBestExpStat n) := by
  have heq : (@raynerBestExpStat n) = fun y ↦
      (1 / (n : ℝ)) * (∑ j : Fin n, laguerreTwo (y j)) ^ 2 +
        (1 / (n : ℝ)) * (∑ j : Fin n, laguerreThree (y j)) ^ 2 := by
    ext y; exact raynerBestExpStat_def y
  rw [heq]
  exact (measurable_const.mul ((Finset.measurable_sum _ fun j _ ↦
    measurable_laguerreTwo.comp (measurable_pi_apply j)).pow_const 2)).add
    (measurable_const.mul ((Finset.measurable_sum _ fun j _ ↦
      measurable_laguerreThree.comp (measurable_pi_apply j)).pow_const 2))

/-- Nonnegativity of the Rayner–Best smooth test statistic for every sample `y : Fin n → ℝ`. -/
theorem raynerBestExpStat_nonneg {n : ℕ} (y : Fin n → ℝ) :
    0 ≤ raynerBestExpStat y := by
  rw [raynerBestExpStat_def]
  exact add_nonneg
    (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n)) (sq_nonneg _))
    (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n)) (sq_nonneg _))

/-- The Rayner–Best smooth Weibull test statistic
`\mathrm{RB}_n(\widehat{Y}_1, …, \widehat{Y}_n)`. -/
@[nolint defsWithUnderscore]
noncomputable def raynerBestWeibullTest {n : ℕ}
    (cHat kappaHat : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  raynerBestExpStat (scaleShapeStandardize cHat kappaHat x)

theorem raynerBestWeibullTest_def {n : ℕ}
    (cHat kappaHat : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    raynerBestWeibullTest cHat kappaHat x =
      raynerBestExpStat (scaleShapeStandardize cHat kappaHat x) := by
  unfold raynerBestWeibullTest; rfl

/-- Measurability of the Rayner–Best Weibull test statistic when `ĉ` and `κ̂` are measurable. -/
theorem measurable_raynerBestWeibullTest {n : ℕ}
    {cHat kappaHat : (Fin n → ℝ) → ℝ} (hc : Measurable cHat) (hκ : Measurable kappaHat) :
    Measurable (raynerBestWeibullTest cHat kappaHat) :=
  measurable_raynerBestExpStat.comp (measurable_scaleShapeStandardize hc hκ)

/-- Root-transform invariance (Eq. (3.6)) of the Rayner–Best smooth Weibull test. -/
theorem isRootTransformInvariantTest_raynerBestWeibullTest {n : ℕ}
    {cHat kappaHat : (Fin n → ℝ) → ℝ} (heq : IsScaleShapeEquivariant cHat kappaHat)
    (hcPos : ∀ x : Fin n → ℝ, (∀ j, 0 < x j) → 0 < cHat x) :
    IsRootTransformInvariantTest (raynerBestWeibullTest cHat kappaHat) :=
  isRootTransformInvariantTest_comp_scaleShapeStandardize heq hcPos raynerBestExpStat

/-! ### Parameter-Free Null Distribution for Weibull Goodness-of-Fit Tests -/

/-- **Parameter-free null distribution for Weibull tests** (Section 4, lines 319 and 348):
for any measurable root-transform invariant test statistic `T : (Fin n → ℝ) → ℝ` (in particular
`andersonDarlingWeibullTest`, `henzeMeintanisWeibullTest`, or `raynerBestWeibullTest`), its
distribution under i.i.d. `weibullMeasure κ c` observations (`c, κ > 0`) is independent of
`(c, κ)` and equals its distribution under i.i.d. unit exponential `expMeasure 1` observations. -/
theorem map_weibull_test_eq_expMeasure {n : ℕ}
    {T : (Fin n → ℝ) → ℝ} (hTmeas : Measurable T) (hTinv : IsRootTransformInvariantTest T)
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.weibullMeasure κ c).map T =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).map T := by
  have h11 : TauCeti.Probability.weibullMeasure 1 1 = expMeasure 1 := by
    rw [TauCeti.Probability.weibullMeasure_one_eq_expMeasure, inv_one]
  have hMap : ∀ (c' κ' : ℝ), 0 < c' → 0 < κ' →
      (expMeasure 1).map (rootTransform c' κ') =
        TauCeti.Probability.weibullMeasure κ' c' := by
    intro c' κ' hc' hκ'
    calc
      (expMeasure 1).map (rootTransform c' κ')
        = (TauCeti.Probability.weibullMeasure 1 1).map (rootTransform c' κ') := by rw [h11]
      _ = TauCeti.Probability.weibullMeasure (κ' * 1) (c' * 1 ^ κ'⁻¹) :=
          weibullMeasure_map_rootTransform hc' hκ' zero_lt_one zero_lt_one
      _ = TauCeti.Probability.weibullMeasure κ' c' := by simp
  have hExp0 : (expMeasure 1) (Iic 0) = 0 := by
    rw [← h11]
    exact TauCeti.Probability.weibullMeasure_Iic_zero 1 1
  have hpExp : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have hMain := map_test_pi_scaleShapeMeasure_eq_standard hExp0 hTmeas hTinv hc hκ
  simp_rw [hMap c κ hc hκ, hMap 1 1 zero_lt_one zero_lt_one, h11] at hMain
  exact hMain

end Papers.arxiv_2307_03429
