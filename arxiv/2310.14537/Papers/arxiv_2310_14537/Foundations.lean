module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Scaling behavior for the
   median of the Poisson distribution of order $k$", arXiv:2310.14537v1,
   https://arxiv.org/abs/2310.14537v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PoissonOrder.Combinatorics
public import Papers.arxiv_2310_14537.Defs

import PaperLib.Probability.Distributions.CountConvergence
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Background Identities for Adelson Compound Poisson Laws and Poisson Laws of Order $k$

This module formalizes the foundational identities summarized in Sections 1 and 2 of S. R. Mane,
*Scaling behavior for the median of the Poisson distribution of order $k$* (`arXiv:2310.14537`),
bridging Adelson's (1966) compound Poisson generating function, Philippou's (1984) closed-form
mean and variance, the zero-median criterion, the unit-step median progression, the modal behavior
for $k = 1$ versus $k \ge 2$, and Kostadinova and Minkova's (2013) combinatorial probability mass
formula onto the canonical `PaperLib` declarations.

## Main declarations

- `Papers.«arxiv-2310.14537».adelsonCompoundPoissonMeasure`,
  `Papers.«arxiv-2310.14537».adelsonTupleMeasure`,
  `Papers.«arxiv-2310.14537».adelson_pgf_eq`: Adelson's compound Poisson law and
  probability-generating function $f(\bm{a}, x) = \exp(-\sum_i a_i)\exp(\sum_i a_i x^i)$ on
  $[-1, 1]$.
- `Papers.«arxiv-2310.14537».poissonOrder_eq_adelsonTuple`,
  `Papers.«arxiv-2310.14537».poissonOrder_one_eq_poisson`: specialization of Adelson's law to
  $a_1 = \dots = a_k = r$ and reduction to `ProbabilityTheory.poissonMeasure` at $k = 1$.
- `Papers.«arxiv-2310.14537».mean_poissonOrder_eq_sum`,
  `Papers.«arxiv-2310.14537».memLp_two_natCast_poissonOrderMeasure`,
  `Papers.«arxiv-2310.14537».var_poissonOrder_eq_sum`,
  `Papers.«arxiv-2310.14537».varPoissonOrder_eq`,
  `Papers.«arxiv-2310.14537».var_sub_mean_poissonOrder`: Philippou's sum and closed-form identities
  for $\mu_k(r)$ and $\sigma_k^2(r)$, and strict overdispersion $\sigma_k^2(r) > \mu_k(r)$ for
  $k \ge 2$ and $r > 0$.
- `Papers.«arxiv-2310.14537».median_eq_zero_iff`,
  `Papers.«arxiv-2310.14537».median_isLeast_half`,
  `Papers.«arxiv-2310.14537».median_unit_step_iff`: zero-median equivalence
  $r \le (\ln 2)/k$, least-integer cumulative-mass definition, and unit-step jumps of the median.
- `Papers.«arxiv-2310.14537».standard_poisson_mode_of_not_pos_nat`,
  `Papers.«arxiv-2310.14537».standard_poisson_mode_of_eq_pos_nat`,
  `Papers.«arxiv-2310.14537».order_two_mode_skips_one`,
  `Papers.«arxiv-2310.14537».order_two_mode_jump_across_sqrt_three_sub_one`: single/double modes of
  the standard Poisson distribution and non-unit modal jump at $k = 2$.
- `Papers.«arxiv-2310.14537».kostadinova_minkova_pmf_zero`,
  `Papers.«arxiv-2310.14537».kostadinova_minkova_pmf_le_k`,
  `Papers.«arxiv-2310.14537».kostadinova_minkova_pmf_gt_k`: Kostadinova–Minkova Theorem 1 exact
  combinatorial probability mass formulas for $n = 0$, $1 \le n \le k$, and
  $n = \ell(k + 1) + m$ ($\ell \ge 1$, $0 \le m \le k$).

## Source correspondence

- `CC23_10.tex` (`arXiv:2310.14537`):
  - Section 1 (`\label{sec:intro}`):
    - `\label{eq:Adelson_pgf}`: `adelsonCompoundPoissonMeasure`, `adelsonTupleMeasure`,
      `adelson_pgf_eq`, `poissonOrder_eq_adelsonTuple`, `poissonOrder_one_eq_poisson`.
    - `\label{eq:mean_Poisson_orderk}`: `mean_poissonOrder_eq_sum`,
      `meanPoissonOrder_eq_kappa_mul`.
    - `\label{eq:variance_Poisson_orderk}`: `memLp_two_natCast_poissonOrderMeasure`,
      `var_poissonOrder_eq_sum`, `varPoissonOrder_eq`, `var_sub_mean_poissonOrder`.
    - Line 180: `median_eq_zero_iff`.
  - Section 2 (`\label{sec:notation}`):
    - Lines 217–220: `median_isLeast_half`, `median_unit_step_iff`.
    - Lines 223–225: `standard_poisson_mode_of_not_pos_nat`,
      `standard_poisson_mode_of_eq_pos_nat`, `order_two_mode_skips_one`,
      `order_two_mode_jump_across_sqrt_three_sub_one`.
    - `\label{eq:KM_Thm1}`: `kostadinova_minkova_pmf_zero`, `kostadinova_minkova_pmf_le_k`,
      `kostadinova_minkova_pmf_gt_k`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2310_14537

/-! ### Private summation, uniform, and compound-Poisson helpers -/

private lemma card_finset_Icc_one (k : ℕ) : (Finset.Icc 1 k).card = k := by
  simp only [Nat.card_Icc]
  omega

private lemma isProbabilityMeasure_uniformOn_Icc_one {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.Icc 1 k : Set ℕ)) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.finite_Icc 1 k)
    ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hk⟩⟩

private lemma sum_Icc_one_natCast (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (i : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    push_cast
    ring

private lemma sum_Icc_one_natCast_sq (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ 2 =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    push_cast
    ring

private lemma map_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    (poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ) =
      TauCeti.Probability.compoundPoissonMeasure ((k : ℝ≥0) * r)
        ((ProbabilityTheory.uniformOn (Set.Icc 1 k : Set ℕ)).map (Nat.cast : ℕ → ℝ)) := by
  rw [poissonOrderMeasure_def]
  exact TauCeti.Probability.map_compoundPoissonMeasure ((k : ℝ≥0) * r)
    (ProbabilityTheory.uniformOn (Set.Icc 1 k : Set ℕ)) (Nat.castAddMonoidHom ℝ)
    Measurable.of_discrete

private lemma memLp_two_id_map_natCast_uniformOn_Icc (k : ℕ) :
    MemLp id 2 ((ProbabilityTheory.uniformOn (Set.Icc 1 k : Set ℕ)).map (Nat.cast : ℕ → ℝ)) := by
  rw [memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable]
  refine (memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete).mpr ?_
  simpa only [Function.id_comp, Finset.coe_Icc] using
    Finset.integrable_uniformOn_finset (Finset.Icc 1 k) (fun i : ℕ ↦ (i : ℝ) ^ 2)

private lemma isFiniteMeasure_sum_dirac_succ {a : ℕ → ℝ≥0}
    (ha : Summable fun i : ℕ ↦ (a i : ℝ)) :
    IsFiniteMeasure (Measure.sum fun i : ℕ ↦ ((a i : ℝ≥0∞) • Measure.dirac (i + 1))) := by
  have ha_nn : Summable a := NNReal.summable_coe.mp ha
  refine ⟨?_⟩
  rw [Measure.sum_apply_of_countable]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_coe_eq ha_nn.hasSum]
  exact ENNReal.coe_lt_top

private lemma restrict_Ici_one_sum_dirac_succ (a : ℕ → ℝ≥0) :
    (Measure.sum fun i : ℕ ↦ ((a i : ℝ≥0∞) • Measure.dirac (i + 1))).restrict (Set.Ici 1) =
      Measure.sum fun i : ℕ ↦ ((a i : ℝ≥0∞) • Measure.dirac (i + 1)) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
  refine tsum_congr fun i ↦ ?_
  have hmem : i + 1 ∈ Set.Ici 1 := Nat.le_add_left 1 i
  rw [smul_apply, smul_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ (hs.inter measurableSet_Ici)]
  congr 1
  by_cases his : i + 1 ∈ s
  · have his' : i + 1 ∈ s ∩ Set.Ici 1 := ⟨his, hmem⟩
    rw [Set.indicator_of_mem his', Set.indicator_of_mem his]
  · have his' : i + 1 ∉ s ∩ Set.Ici 1 := fun h ↦ his h.1
    rw [Set.indicator_of_notMem his', Set.indicator_of_notMem his]

/-! ### Adelson's compound Poisson pgf and specialization to order $k$ -/

/-- Adelson's discrete compound Poisson distribution associated with a jump-rate measure `ν` on
`ℕ`, compounding the conditional jump law `ProbabilityTheory.cond ν (Set.Ici 1)` on `{1, 2, …}`
against a Poisson count of rate `(ν (Set.Ici 1)).toNNReal`. -/
def adelsonCompoundPoissonMeasure (ν : Measure ℕ) : Measure ℕ :=
  TauCeti.Probability.compoundPoissonMeasure (ν (Set.Ici 1)).toNNReal
    (ProbabilityTheory.cond ν (Set.Ici 1))

private lemma isProbabilityMeasure_adelsonCompoundPoissonMeasure (ν : Measure ℕ)
    [IsFiniteMeasure ν] :
    IsProbabilityMeasure (adelsonCompoundPoissonMeasure ν) := by
  rw [adelsonCompoundPoissonMeasure]
  by_cases h0 : ν (Set.Ici 1) = 0
  · rw [h0, ENNReal.toNNReal_zero, TauCeti.Probability.compoundPoissonMeasure_zero]
    infer_instance
  · have hcond : IsProbabilityMeasure (ProbabilityTheory.cond ν (Set.Ici 1)) :=
      ProbabilityTheory.cond_isProbabilityMeasure h0
    infer_instance

private lemma pgf_adelsonCompoundPoissonMeasure_of_abs_le_one (ν : Measure ℕ) [IsFiniteMeasure ν]
    {x : ℝ} (hx : |x| ≤ 1) :
    TauCeti.Probability.pgf id (adelsonCompoundPoissonMeasure ν) x =
      Real.exp (-ν.real (Set.Ici 1)) * Real.exp (∫ i in Set.Ici 1, x ^ i ∂ν) := by
  rw [adelsonCompoundPoissonMeasure]
  by_cases h0 : ν (Set.Ici 1) = 0
  · rw [h0, ENNReal.toNNReal_zero, TauCeti.Probability.compoundPoissonMeasure_zero,
      TauCeti.Probability.pgf_def, Measure.restrict_eq_zero.mpr h0]
    simp [measureReal_def, h0]
  · have htop : ν (Set.Ici 1) ≠ ∞ := measure_ne_top ν (Set.Ici 1)
    have hcond : IsProbabilityMeasure (ProbabilityTheory.cond ν (Set.Ici 1)) :=
      ProbabilityTheory.cond_isProbabilityMeasure h0
    have hreal_ne : ν.real (Set.Ici 1) ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h0, htop⟩
    rw [pgf_compoundPoissonMeasure_of_abs_le_one _ _ hx]
    have hpgf_cond :
        TauCeti.Probability.pgf id (ProbabilityTheory.cond ν (Set.Ici 1)) x =
          (ν.real (Set.Ici 1))⁻¹ * ∫ i in Set.Ici 1, x ^ i ∂ν := by
      rw [TauCeti.Probability.pgf_def, ProbabilityTheory.cond, integral_smul_measure,
        ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
      rfl
    have hrate : (((ν (Set.Ici 1)).toNNReal : ℝ≥0) : ℝ) = ν.real (Set.Ici 1) := by
      rw [ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def]
    rw [hpgf_cond, hrate, ← Real.exp_add]
    congr 1
    field_simp
    ring

/-- Sequence-indexed Adelson discrete compound Poisson law on `ℕ`, where `a i` is the arrival
intensity of jumps of size `i + 1`. -/
def adelsonTupleMeasure (a : ℕ → ℝ≥0) : Measure ℕ :=
  adelsonCompoundPoissonMeasure (Measure.sum fun i : ℕ ↦ ((a i : ℝ≥0∞) • Measure.dirac (i + 1)))

private lemma isProbabilityMeasure_adelsonTupleMeasure {a : ℕ → ℝ≥0}
    (ha : Summable fun i : ℕ ↦ (a i : ℝ)) :
    IsProbabilityMeasure (adelsonTupleMeasure a) := by
  have hfin := isFiniteMeasure_sum_dirac_succ ha
  exact isProbabilityMeasure_adelsonCompoundPoissonMeasure _

/-- Adelson's (1966) probability-generating function identity (`eq:Adelson_pgf`) on `[-1, 1]`: for
a summable rate sequence `a : ℕ → ℝ≥0` (where `a i` is the rate for jump size `i + 1`),
`pgf id (adelsonTupleMeasure a) x = exp (-∑' i, a i) * exp (∑' i, a i * x ^ (i + 1))`. -/
theorem adelson_pgf_eq {a : ℕ → ℝ≥0} (ha : Summable fun i : ℕ ↦ (a i : ℝ))
    {x : ℝ} (hx : |x| ≤ 1) :
    TauCeti.Probability.pgf id (adelsonTupleMeasure a) x =
      Real.exp (-∑' i : ℕ, (a i : ℝ)) * Real.exp (∑' i : ℕ, (a i : ℝ) * x ^ (i + 1)) := by
  let ν : Measure ℕ := Measure.sum fun i : ℕ ↦ ((a i : ℝ≥0∞) • Measure.dirac (i + 1))
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_sum_dirac_succ ha
  have ha_nn : Summable a := NNReal.summable_coe.mp ha
  rw [adelsonTupleMeasure, pgf_adelsonCompoundPoissonMeasure_of_abs_le_one ν hx]
  have hmass : ν.real (Set.Ici 1) = ∑' i : ℕ, (a i : ℝ) := by
    rw [measureReal_def, Measure.sum_apply_of_countable]
    have h1 (i : ℕ) : ((a i : ℝ≥0∞) • Measure.dirac (i + 1)) (Set.Ici 1) = (a i : ℝ≥0∞) := by
      have hmem : i + 1 ∈ Set.Ici 1 := Nat.le_add_left 1 i
      simp [Measure.dirac_apply' _ measurableSet_Ici, hmem]
    simp_rw [h1]
    rw [ENNReal.tsum_coe_eq ha_nn.hasSum, ENNReal.coe_toReal, NNReal.coe_tsum]
  have hint : Integrable (fun j : ℕ ↦ x ^ j) ν :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id hx
  have hint_sum : ∫ j in Set.Ici 1, x ^ j ∂ν = ∑' i : ℕ, (a i : ℝ) * x ^ (i + 1) := by
    rw [restrict_Ici_one_sum_dirac_succ, integral_sum_measure hint]
    refine tsum_congr fun i ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]
  rw [hmass, hint_sum]

/-- Specialization of Adelson's tuple law to $a_1 = \dots = a_k = r$ and $a_i = 0$ for $i > k$
yields `ProbabilityTheory.poissonOrderMeasure k r`. -/
theorem poissonOrder_eq_adelsonTuple (k : ℕ) (r : ℝ≥0) :
    adelsonTupleMeasure (fun i : ℕ ↦ if i < k then r else 0) = poissonOrderMeasure k r := by
  let a : ℕ → ℝ≥0 := fun i ↦ if i < k then r else 0
  have ha_supp : ∀ i ∉ Finset.range k, (a i : ℝ) = 0 := fun i hi ↦ by
    have hik : ¬ i < k := by simpa only [Finset.mem_range] using hi
    simp [a, hik]
  have ha : Summable (fun i : ℕ ↦ (a i : ℝ)) := summable_of_ne_finset_zero ha_supp
  have hprob : IsProbabilityMeasure (adelsonTupleMeasure a) :=
    isProbabilityMeasure_adelsonTupleMeasure ha
  refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun x hx ↦ ?_
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
  rw [adelson_pgf_eq ha hx_abs, pgf_poissonOrderMeasure]
  have hsum1 : (∑' i : ℕ, (a i : ℝ)) = (k : ℝ) * (r : ℝ) := by
    rw [tsum_eq_sum ha_supp]
    have hcongr : ∑ i ∈ Finset.range k, (a i : ℝ) = ∑ _i ∈ Finset.range k, (r : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [a, Finset.mem_range.mp hi]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum2 : (∑' i : ℕ, (a i : ℝ) * x ^ (i + 1)) = ∑ j ∈ Finset.Icc 1 k, (r : ℝ) * x ^ j := by
    rw [tsum_eq_sum fun i hi ↦ by rw [ha_supp i hi, zero_mul]]
    have hcongr :
        ∑ i ∈ Finset.range k, (a i : ℝ) * x ^ (i + 1) =
          ∑ i ∈ Finset.range k, (r : ℝ) * x ^ (i + 1) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [a, Finset.mem_range.mp hi]
    have hshift :
        ∀ m : ℕ, ∑ i ∈ Finset.range m, (r : ℝ) * x ^ (i + 1) =
          ∑ j ∈ Finset.Icc 1 m, (r : ℝ) * x ^ j := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    rw [hcongr, hshift k]
  rw [hsum1, hsum2, ← Real.exp_add, Finset.sum_sub_distrib, Finset.sum_const,
    card_finset_Icc_one, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  congr 1
  ring

/-- At order $k = 1$, `poissonOrderMeasure 1 r` reduces to the standard Poisson distribution
`ProbabilityTheory.poissonMeasure r`. -/
theorem poissonOrder_one_eq_poisson (r : ℝ≥0) :
    poissonOrderMeasure 1 r = poissonMeasure r :=
  poissonOrderMeasure_one r

/-! ### Philippou's mean and variance formulas and overdispersion -/

/-- Sum and closed-form expressions for the mean (`eq:mean_Poisson_orderk`):
$\mu_k(r) = \left(\sum_{i=1}^k i\right) r = \frac{1}{2}k(k + 1)r$. -/
theorem mean_poissonOrder_eq_sum (k : ℕ) (r : ℝ≥0) :
    meanPoissonOrder k r = (∑ i ∈ Finset.Icc 1 k, (i : ℝ)) * (r : ℝ) ∧
      meanPoissonOrder k r = (k : ℝ) * ((k : ℝ) + 1) / 2 * (r : ℝ) := by
  have hclosed : meanPoissonOrder k r = (k : ℝ) * ((k : ℝ) + 1) / 2 * (r : ℝ) :=
    meanPoissonOrder_eq_kappa_mul k r
  refine ⟨?_, hclosed⟩
  rw [hclosed, sum_Icc_one_natCast]

/-- Membership of `n ↦ (n : ℝ)` in `L²(poissonOrderMeasure k r)`. -/
theorem memLp_two_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonOrderMeasure k r) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [poissonOrderMeasure_zero_left]
    refine (memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete).mpr ?_
    exact integrable_dirac' (by fun_prop) (by simp)
  · have hprob_u := isProbabilityMeasure_uniformOn_Icc_one hk
    have hcp := TauCeti.Probability.memLp_two_id_compoundPoissonMeasure
      (memLp_two_id_map_natCast_uniformOn_Icc k) ((k : ℝ≥0) * r)
    rw [← map_natCast_poissonOrderMeasure k r,
      memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable] at hcp
    simpa only [Function.id_comp] using hcp

/-- Sum and closed-form expressions for the variance (`eq:variance_Poisson_orderk`):
$\sigma_k^2(r) = \left(\sum_{i=1}^k i^2\right) r = \frac{1}{6}k(k + 1)(2k + 1)r$. -/
theorem var_poissonOrder_eq_sum (k : ℕ) (r : ℝ≥0) :
    varPoissonOrder k r = (∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ 2) * (r : ℝ) ∧
      varPoissonOrder k r =
        (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 * (r : ℝ) := by
  have hsum : varPoissonOrder k r = (∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ 2) * (r : ℝ) := by
    rw [varPoissonOrder_def]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [poissonOrderMeasure_zero_left]
    · have hprob_u := isProbabilityMeasure_uniformOn_Icc_one hk
      let μ : Measure ℕ := ProbabilityTheory.uniformOn (Set.Icc 1 k : Set ℕ)
      have hvar_map :
          variance (fun n : ℕ ↦ (n : ℝ)) (poissonOrderMeasure k r) =
            variance id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) := by
        rw [variance_map aemeasurable_id Measurable.of_discrete.aemeasurable, Function.id_comp]
      rw [hvar_map, map_natCast_poissonOrderMeasure k r,
        TauCeti.Probability.variance_id_compoundPoissonMeasure ((k : ℝ≥0) * r),
        integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
      have hint_sq : ∫ i : ℕ, (i : ℝ) ^ 2 ∂μ = (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ 2 := by
        rw [show μ = ProbabilityTheory.uniformOn ((Finset.Icc 1 k : Finset ℕ) : Set ℕ) by
          simp [μ, Finset.coe_Icc]]
        rw [Finset.integral_uniformOn_finset, card_finset_Icc_one, smul_eq_mul]
      rw [hint_sq]
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
  refine ⟨hsum, ?_⟩
  rw [hsum, sum_Icc_one_natCast_sq]

/-- Closed-form expression $\sigma_k^2(r) = \frac{1}{6}k(k + 1)(2k + 1)r$ for `varPoissonOrder`. -/
@[simp]
theorem varPoissonOrder_eq (k : ℕ) (r : ℝ≥0) :
    varPoissonOrder k r = (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 * (r : ℝ) :=
  (var_poissonOrder_eq_sum k r).2

/-- Variance-minus-mean identity $\sigma_k^2(r) - \mu_k(r) = \frac{1}{3}(k - 1)k(k + 1)r$, showing
strict overdispersion $\sigma_k^2(r) > \mu_k(r)$ whenever $k \ge 2$ and $r > 0$. -/
theorem var_sub_mean_poissonOrder (k : ℕ) (r : ℝ≥0) :
    varPoissonOrder k r - meanPoissonOrder k r =
      ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 3 * (r : ℝ) := by
  rw [varPoissonOrder_eq, meanPoissonOrder_eq_kappa_mul, kappa_def]
  ring

/-! ### Median definition, zero-median criterion, unit-step jumps, and modal behavior -/

/-- For fixed $k \ge 1$, the median $\nu_k(r)$ equals zero if and only if $r \le (\ln 2) / k$. -/
theorem median_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0) :
    poissonOrderMedian k r = 0 ↔ (r : ℝ) ≤ Real.log 2 / (k : ℝ) :=
  poissonOrderMedian_eq_zero_iff hk r

/-- Following Adell and Jodr\'a (2005), `poissonOrderMedian k r` is the smallest integer $\nu$
such that $\mathbb{P}(Y_{k, r} \le \nu) \ge \frac{1}{2}$. -/
theorem median_isLeast_half (k : ℕ) (r : ℝ≥0) :
    IsLeast {ν : ℕ | 1 / 2 ≤ (poissonOrderMeasure k r).real (Set.Iic ν)}
      (poissonOrderMedian k r) :=
  isLeast_poissonOrderMedian k r

/-- For fixed $k \ge 1$, as $r$ increases, the median advances in unit steps across the strictly
increasing threshold rates `poissonOrderMedianRate k ν`. -/
theorem median_unit_step_iff {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0) (ν : ℕ) :
    poissonOrderMedian k r = ν + 1 ↔
      r ∈ Set.Ioc (poissonOrderMedianRate k ν) (poissonOrderMedianRate k (ν + 1)) :=
  poissonOrderMedian_eq_succ_iff hk r ν

/-- For the standard Poisson distribution ($k = 1$) with $r > 0$ not a positive integer, the
unique global mode is $\lfloor r \rfloor$. -/
theorem standard_poisson_mode_of_not_pos_nat {r : ℝ≥0} (hr : 0 < r)
    (hnot : ∀ d : ℕ, 1 ≤ d → (r : ℝ) ≠ d) (m : ℕ) :
    IsDiscreteMode (poissonOrderMeasure 1 r) m ↔ m = ⌊(r : ℝ)⌋₊ := by
  rw [poissonOrder_one_eq_poisson]
  exact isDiscreteMode_poissonMeasure_iff_of_not_pos_nat hr hnot m

/-- For the standard Poisson distribution ($k = 1$) with $(r : \mathbb{R}) = d \ge 1$ an integer,
both $d - 1$ and $d$ are global modes. -/
theorem standard_poisson_mode_of_eq_pos_nat {r : ℝ≥0} {d : ℕ} (hd : 1 ≤ d)
    (hr : (r : ℝ) = d) (m : ℕ) :
    IsDiscreteMode (poissonOrderMeasure 1 r) m ↔ m = d - 1 ∨ m = d := by
  rw [poissonOrder_one_eq_poisson]
  exact isDiscreteMode_poissonMeasure_iff_of_eq_pos_nat hd hr m

/-- Unlike the median, for $k = 2$ the integer $1$ is never a global mode for any rate
$r \in [0, \infty)$. -/
theorem order_two_mode_skips_one (r : ℝ≥0) :
    ¬ IsDiscreteMode (poissonOrderMeasure 2 r) 1 :=
  not_isDiscreteMode_poissonOrderMeasure_two_one_all r

/-- At order $k = 2$, the global mode jumps by $2$ from $\{0\}$ (for $r < \sqrt{3} - 1$) across
the double mode $\{0, 2\}$ (at $r = \sqrt{3} - 1$) directly to $\{2\}$ (for
$\sqrt{3} - 1 < r \le 1$). -/
theorem order_two_mode_jump_across_sqrt_three_sub_one {r : ℝ≥0} (hr : (r : ℝ) ≤ 1) :
    ((r : ℝ) < Real.sqrt 3 - 1 →
        ∀ m : ℕ, IsDiscreteMode (poissonOrderMeasure 2 r) m ↔ m = 0) ∧
      ((r : ℝ) = Real.sqrt 3 - 1 →
        ∀ m : ℕ, IsDiscreteMode (poissonOrderMeasure 2 r) m ↔ m = 0 ∨ m = 2) ∧
      (Real.sqrt 3 - 1 < (r : ℝ) →
        ∀ m : ℕ, IsDiscreteMode (poissonOrderMeasure 2 r) m ↔ m = 2) :=
  ⟨fun hlt ↦ isDiscreteMode_poissonOrderMeasure_two_of_lt hlt,
   fun heq ↦ isDiscreteMode_poissonOrderMeasure_two_of_eq heq,
   fun hgt ↦ isDiscreteMode_poissonOrderMeasure_two_of_gt_of_le_one hgt hr⟩

/-! ### Kostadinova–Minkova (2013) combinatorial probability mass formula -/

/-- Kostadinova–Minkova (`eq:KM_Thm1`, first line): $p_0 = e^{-kr}$. -/
theorem kostadinova_minkova_pmf_zero (k : ℕ) (r : ℝ≥0) :
    (poissonOrderMeasure k r).real {0} = Real.exp (-(k : ℝ) * (r : ℝ)) :=
  poissonOrderMeasure_real_singleton_zero k r

/-- Kostadinova–Minkova (`eq:KM_Thm1`, second line): for $1 \le k$ and $1 \le n \le k$,
$p_n = e^{-kr} \sum_{j=1}^n \binom{n - 1}{j - 1} \frac{r^j}{j!}$. -/
theorem kostadinova_minkova_pmf_le_k {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0)
    {n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    (poissonOrderMeasure k r).real {n} =
      Real.exp (-(k : ℝ) * (r : ℝ)) *
        ∑ j ∈ Finset.Icc 1 n,
          (Nat.choose (n - 1) (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) := by
  rw [poissonOrderMeasure_real_singleton_eq_sum_of_le hk r hn1 hnk]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Kostadinova–Minkova (`eq:KM_Thm1`, third line): for $1 \le k$ and $n = \ell(k + 1) + m$ with
$1 \le \ell$ and $0 \le m \le k$,
$p_n = e^{-kr}\left[\sum_{j=1}^n \binom{n - 1}{j - 1}\frac{r^j}{j!}
- \sum_{i=1}^\ell (-1)^{i-1}\frac{r^i}{i!} \sum_{j=0}^{n - i(k+1)}
  \binom{n - i(k + 1) + i - 1}{j + i - 1}\frac{r^j}{j!}\right]$. -/
theorem kostadinova_minkova_pmf_gt_k {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0)
    {ℓ m n : ℕ} (hℓ : 1 ≤ ℓ) (hm : m ≤ k) (hn : n = ℓ * (k + 1) + m) :
    (poissonOrderMeasure k r).real {n} =
      Real.exp (-(k : ℝ) * (r : ℝ)) *
        ((∑ j ∈ Finset.Icc 1 n,
            (Nat.choose (n - 1) (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) -
          ∑ i ∈ Finset.Icc 1 ℓ,
            (-1 : ℝ) ^ (i - 1) * ((r : ℝ) ^ i / (i.factorial : ℝ)) *
              ∑ j ∈ Finset.range (n - i * (k + 1) + 1),
                (Nat.choose (n - i * (k + 1) + i - 1) (j + i - 1) : ℝ) *
                  (r : ℝ) ^ j / (j.factorial : ℝ)) := by
  have hn_pos : 1 ≤ n := by
    have hmul : 1 ≤ ℓ * (k + 1) := Nat.mul_pos hℓ (Nat.succ_pos k)
    omega
  have hdiv : n / (k + 1) = ℓ := by
    rw [hn, add_comm (ℓ * (k + 1)) m, Nat.add_mul_div_right _ _ (Nat.succ_pos k),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le hm), zero_add]
  rw [poissonOrderMeasure_real_singleton_eq_kostadinovaMinkova hk r hn_pos, hdiv]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring

end Papers.arxiv_2310_14537
