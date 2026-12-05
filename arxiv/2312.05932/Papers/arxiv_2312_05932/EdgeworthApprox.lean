module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoe Shapcott, "Approximating the
   distribution of the $L_q$-norm of a random point in a $d$-dimensional cube",
   arXiv:2312.05932, https://arxiv.org/abs/2312.05932. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.Edgeworth.Basic
public import PaperLib.Probability.CentralLimitTheorem.Edgeworth.Cramer
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_05932.Basic

import PaperLib.Probability.CentralLimitTheorem.Edgeworth.Expansion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2312_05932.Moments
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Cumulants, Cramér's Condition, and First-Order Edgeworth Approximation

This module formalizes Sections 2.2.1, 2.2.2, and 4.3 of the source preprint: the exponential
integrability and first three cumulants of $z_i^q$ for $z_i \sim \mathrm{Unif}(0, 1)$, Cramér's
characteristic-function condition for the pushed-forward law of $z^q$ ($0 < q$), the general
cumulant-form first-order Edgeworth expansion, the standardized and normalized-threshold Edgeworth
expansions for $\sum_{i=1}^d z_i^q$, the Box 2 improved normal approximation
`Papers.arxiv_2312_05932.improvedNormalApprox` with uniform over $r \ge 0$ and pointwise
$o(d^{-1/2})$ convergence to `Papers.arxiv_2312_05932.cubeBallFraction`, and exact reduction
to the normal approximation at $q = 1$.

## Main declarations

* `Papers.arxiv_2312_05932.integrableExpSet_lqCoordPow`,
  `Papers.arxiv_2312_05932.zero_mem_interior_integrableExpSet_lqCoordPow`,
  `Papers.arxiv_2312_05932.cumulant_one_lqCoordPow`,
  `Papers.arxiv_2312_05932.cumulant_two_lqCoordPow`,
  `Papers.arxiv_2312_05932.cumulant_three_lqCoordPow_eq_intervalIntegral`,
  `Papers.arxiv_2312_05932.cumulant_three_lqCoordPow_sub`,
  `Papers.arxiv_2312_05932.cumulant_three_lqCoordPow`: exponential domain and exact formulas for
  the first three cumulants of $z_i^q$.
* `Papers.arxiv_2312_05932.hasCramerCondition_lqCoordPow`: Cramér's condition for
  `unitUniformMeasure.map (fun z : ℝ ↦ z ^ q)` when $0 < q$, proved via its explicit Lebesgue
  density on $(0, 1]$.
* `Papers.arxiv_2312_05932.improvedApproxArg`,
  `Papers.arxiv_2312_05932.improvedNormalApprox`,
  `Papers.arxiv_2312_05932.improvedNormalApprox_eq_edgeworthApprox`: the Box 2 threshold $t_r$,
  improved normal approximation, and identification with `ProbabilityTheory.edgeworthApprox`.
* `Papers.arxiv_2312_05932.tendsto_sqrt_mul_cdf_sub_edgeworthApprox_cumulant_general`,
  `Papers.arxiv_2312_05932.tendsto_sqrt_mul_sSup_abs_unitInfiniteMeasure_sum_rpow_sub_edgeworth`,
  `Papers.arxiv_2312_05932.tendsto_sqrt_mul_abs_prob_sum_le_line321`,
  `Papers.arxiv_2312_05932.tendsto_sqrt_mul_sSup_abs_cubeBallFraction_sub_improvedNormalApprox`,
  `Papers.arxiv_2312_05932.tendsto_sqrt_mul_abs_cubeBallFraction_sub_improvedNormalApprox`:
  general and $L_q$-cube $o(d^{-1/2})$ first-order Edgeworth convergence theorems.
* `Papers.arxiv_2312_05932.cumulant_three_lqCoordPow_one`,
  `Papers.arxiv_2312_05932.improvedNormalApprox_one`: vanishing third cumulant and coincidence of
  the two approximations at $q = 1$.

## Source correspondence

* Cumulants of $z_i^q$ (§2.2.1, `eq:CumulantSubstep`, `eq:ThirdCumulant`):
  `integrableExpSet_lqCoordPow`, `zero_mem_interior_integrableExpSet_lqCoordPow`,
  `zero_mem_interior_integrableExpSet_eval_rpow_unitInfiniteMeasure`,
  `cumulant_eval_rpow_unitInfiniteMeasure`, `cumulant_one_lqCoordPow`, `cumulant_two_lqCoordPow`,
  `cumulant_three_lqCoordPow_eq_intervalIntegral`, `cumulant_three_lqCoordPow_sub`,
  `cumulant_three_lqCoordPow`.
* Edgeworth Expansion & Approximation 2 (§2.2.2, `eq:Approx2BoxVersion`,
  `eq:Approx2BoxVersiontrValue`): `hasCramerCondition_lqCoordPow`, `improvedApproxArg`,
  `improvedNormalApprox`, `normalApproxFormula_eq_cdf_improvedApproxArg`,
  `improvedNormalApprox_eq_edgeworthApprox`, `abs_sub_improvedNormalApprox_le`,
  `tendsto_sqrt_mul_cdf_sub_edgeworthApprox_cumulant_general`,
  `tendsto_sqrt_mul_sSup_abs_unitInfiniteMeasure_sum_rpow_sub_edgeworth`,
  `tendsto_sqrt_mul_abs_prob_sum_le_line321`,
  `tendsto_sqrt_mul_sSup_abs_cubeBallFraction_sub_improvedNormalApprox`,
  `tendsto_sqrt_mul_abs_cubeBallFraction_sub_improvedNormalApprox`.
* Special case $q = 1$ (§4.3): `cumulant_three_lqCoordPow_one`, `improvedNormalApprox_one`.

## Formalization Notes

In Section 2.2.2 of `main.tex`:
- Line 309 states $\phi(t) = (2\pi)^{-1} e^{-t^2/2}$ without the square root on $2\pi$.
- Equation `eq:EdgeworthStep` (line 314) writes $2 q^2 (q - 1)$ instead of $2 q^3 (q - 1)$ in the
  numerator of $\mathrm{cum}_3(z_i^q)$ before simplifying correctly at line 321 and Box 2.
Formal disproofs of the unamended formulas and verification of the repairs appear in
`Papers.arxiv_2312_05932.RegimesAndErrata`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_05932

/-! ### §2.2.1 Exponential-integrability interior and cumulants of $z_i^q$ -/

/-- For `0 ≤ q`, the random variable `z ↦ z ^ q` under `unitUniformMeasure` has exponential
moments of every real order. -/
theorem integrableExpSet_lqCoordPow {q : ℝ} (hq : 0 ≤ q) :
    integrableExpSet (fun z : ℝ ↦ z ^ q) unitUniformMeasure = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine (integrable_const (Real.exp |t|)).mono'
    ((((measurable_id.pow_const q).const_mul t).exp).aestronglyMeasurable) ?_
  rw [unitUniformMeasure_def]
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with z hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hz0 : 0 ≤ z ^ q := Real.rpow_nonneg hz.1.le q
  have hz1 : z ^ q ≤ 1 := Real.rpow_le_one hz.1.le hz.2 hq
  calc t * z ^ q ≤ |t * z ^ q| := le_abs_self _
    _ = |t| * z ^ q := by rw [abs_mul, abs_of_nonneg hz0]
    _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hz1 (abs_nonneg t)
    _ = |t| := mul_one |t|

/-- For `0 ≤ q`, `0` lies in the interior of
`integrableExpSet (fun z : ℝ ↦ z ^ q) unitUniformMeasure`. -/
theorem zero_mem_interior_integrableExpSet_lqCoordPow {q : ℝ} (hq : 0 ≤ q) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun z : ℝ ↦ z ^ q) unitUniformMeasure) := by
  rw [integrableExpSet_lqCoordPow hq, interior_univ]
  exact Set.mem_univ 0

/-- For `0 ≤ q`, `0` belongs to the interior of
`integrableExpSet (fun z : ℕ → ℝ ↦ (z i) ^ q) unitInfiniteMeasure`. -/
theorem zero_mem_interior_integrableExpSet_eval_rpow_unitInfiniteMeasure (i : ℕ) {q : ℝ}
    (hq : 0 ≤ q) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun z : ℕ → ℝ ↦ (z i) ^ q) unitInfiniteMeasure) := by
  have h0 := (identDistrib_rpow_unitInfiniteMeasure i q).trans
    (identDistrib_rpow_zero_unitUniformMeasure q)
  have heq : integrableExpSet (fun z : ℕ → ℝ ↦ (z i) ^ q) unitInfiniteMeasure =
      integrableExpSet (fun z : ℝ ↦ z ^ q) unitUniformMeasure := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq]
    have hc : Continuous (fun y : ℝ ↦ Real.exp (t * y)) := by fun_prop
    have hL := (integrable_map_measure (μ := unitInfiniteMeasure) hc.aestronglyMeasurable
      h0.aemeasurable_fst).symm
    have hR := (integrable_map_measure (μ := unitUniformMeasure) hc.aestronglyMeasurable
      h0.aemeasurable_snd).symm
    change Integrable ((fun y : ℝ ↦ Real.exp (t * y)) ∘ fun z : ℕ → ℝ ↦ (z i) ^ q)
        unitInfiniteMeasure ↔
      Integrable ((fun y : ℝ ↦ Real.exp (t * y)) ∘ fun z : ℝ ↦ z ^ q) unitUniformMeasure
    rw [hL, hR, h0.map_eq]
  rw [heq]
  exact zero_mem_interior_integrableExpSet_lqCoordPow hq

/-- Cumulants of `(z i) ^ q` under `unitInfiniteMeasure` agree with those of `z ^ q` under
`unitUniformMeasure`. -/
theorem cumulant_eval_rpow_unitInfiniteMeasure (i : ℕ) (q : ℝ) (n : ℕ) :
    cumulant (fun z : ℕ → ℝ ↦ (z i) ^ q) n unitInfiniteMeasure =
      cumulant (fun z : ℝ ↦ z ^ q) n unitUniformMeasure :=
  cumulant_congr_identDistrib
    ((identDistrib_rpow_unitInfiniteMeasure i q).trans
      (identDistrib_rpow_zero_unitUniformMeasure q)) n

/-- First cumulant of `z_i^q`: `cumulant (fun z ↦ z ^ q) 1 unitUniformMeasure = (q + 1)⁻¹`. -/
theorem cumulant_one_lqCoordPow {q : ℝ} (hq : 0 < q) :
    cumulant (fun z : ℝ ↦ z ^ q) 1 unitUniformMeasure = (q + 1)⁻¹ := by
  rw [cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_lqCoordPow hq.le),
    integral_lqCoordPow hq]

/-- Second cumulant of `z_i^q`:
`cumulant (fun z ↦ z ^ q) 2 unitUniformMeasure = q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2)`. -/
theorem cumulant_two_lqCoordPow {q : ℝ} (hq : 0 < q) :
    cumulant (fun z : ℝ ↦ z ^ q) 2 unitUniformMeasure = q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2) := by
  rw [cumulant_two_eq_variance (zero_mem_interior_integrableExpSet_lqCoordPow hq.le),
    variance_lqCoordPow hq]

/-- Integral expression (`eq:CumulantSubstep`) for the third cumulant of `z_i^q`. -/
theorem cumulant_three_lqCoordPow_eq_intervalIntegral {q : ℝ} (hq : 0 < q) :
    cumulant (fun z : ℝ ↦ z ^ q) 3 unitUniformMeasure =
      ∫ t in (0 : ℝ)..1, (t ^ q - (q + 1)⁻¹) ^ 3 := by
  rw [cumulant_three_eq_centralMoment (zero_mem_interior_integrableExpSet_lqCoordPow hq.le)]
  simp only [centralMoment, Pi.pow_apply, Pi.sub_apply]
  rw [integral_lqCoordPow hq, unitUniformMeasure_def,
    TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]

/-- Unsimplified raw-moment expansion of the third cumulant of `z_i^q`. -/
theorem cumulant_three_lqCoordPow_sub {q : ℝ} (hq : 0 < q) :
    cumulant (fun z : ℝ ↦ z ^ q) 3 unitUniformMeasure =
      (3 * q + 1)⁻¹ - 3 / ((2 * q + 1) * (q + 1)) + 2 / (q + 1) ^ 3 := by
  rw [cumulant_three_eq_moment (zero_mem_interior_integrableExpSet_lqCoordPow hq.le)]
  have hm1 : moment (fun z : ℝ ↦ z ^ q) 1 unitUniformMeasure = (q + 1)⁻¹ := by
    rw [moment_one, integral_lqCoordPow hq]
  have hm2 : moment (fun z : ℝ ↦ z ^ q) 2 unitUniformMeasure = (2 * q + 1)⁻¹ := by
    simpa [moment_def] using integral_lqCoordPow_sq hq
  have hm3 : moment (fun z : ℝ ↦ z ^ q) 3 unitUniformMeasure = (3 * q + 1)⁻¹ := by
    simp only [moment_def, Pi.pow_apply, ← Real.rpow_natCast]
    simpa using rawMoment_lqCoordPow (by norm_num : (0 : ℝ) ≤ 3) hq
  rw [hm1, hm2, hm3]
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-- Simplified third cumulant formula (`eq:ThirdCumulant`):
`cumulant (fun z ↦ z ^ q) 3 unitUniformMeasure =
  2 * q ^ 3 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3)`. -/
theorem cumulant_three_lqCoordPow {q : ℝ} (hq : 0 < q) :
    cumulant (fun z : ℝ ↦ z ^ q) 3 unitUniformMeasure =
      2 * q ^ 3 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3) := by
  rw [cumulant_three_lqCoordPow_sub hq]
  have h1 : 3 * q + 1 ≠ 0 := by linarith
  have h2 : 2 * q + 1 ≠ 0 := by linarith
  have h3 : q + 1 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ring

/-! ### Cramér's condition for $z_i^q$ ($0 < q$) -/

private lemma map_rpow_unitUniformMeasure_eq_withDensity {q : ℝ} (hq : 0 < q) :
    unitUniformMeasure.map (fun z : ℝ ↦ z ^ q) =
      volume.withDensity
        ((Set.Ioc (0 : ℝ) 1).indicator (fun y : ℝ ↦ ENNReal.ofReal (q⁻¹ * y ^ (1 / q - 1)))) := by
  let g : ℝ → ℝ := fun y ↦ q⁻¹ * y ^ (1 / q - 1)
  let f : ℝ → ℝ≥0∞ := (Set.Ioc (0 : ℝ) 1).indicator fun y ↦ ENNReal.ofReal (g y)
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const (1 / q - 1)).const_mul q⁻¹)).indicator measurableSet_Ioc
  have hmeas_q : Measurable (fun z : ℝ ↦ z ^ q) := measurable_id.pow_const q
  have hprob : IsProbabilityMeasure (unitUniformMeasure.map fun z : ℝ ↦ z ^ q) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_q.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ (volume.withDensity f) fun c ↦ ?_
  rw [Measure.map_apply hmeas_q measurableSet_Iic, unitUniformMeasure_def,
    TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    withDensity_apply f measurableSet_Iic, setLIntegral_indicator measurableSet_Ioc]
  rcases le_or_gt c 0 with hc0 | hc0
  · have hpre_empty : (fun z : ℝ ↦ z ^ q) ⁻¹' Set.Iic c ∩ Set.Ioc 0 1 = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hz h0 _
      have hz_pos : 0 < z ^ q := Real.rpow_pos_of_pos h0 q
      linarith
    have hint_empty : Set.Ioc (0 : ℝ) 1 ∩ Set.Iic c = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hy
      linarith [hy.1]
    rw [hpre_empty, measure_empty, hint_empty, Measure.restrict_empty, lintegral_zero_measure]
  · let u : ℝ := min 1 c
    have hu_pos : 0 < u := lt_min zero_lt_one hc0
    have hu_le_one : u ≤ 1 := min_le_left 1 c
    have hu_rpow_le : u ^ (1 / q) ≤ 1 := Real.rpow_le_one hu_pos.le hu_le_one (by positivity)
    have hpre_eq : (fun z : ℝ ↦ z ^ q) ⁻¹' Set.Iic c ∩ Set.Ioc 0 1 = Set.Ioc 0 (u ^ (1 / q)) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨hz_c, hz0, hz1⟩
        refine ⟨hz0, ?_⟩
        have hz_u : z ^ q ≤ u := le_min (Real.rpow_le_one hz0.le hz1 hq.le) hz_c
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hz0.le q) hz_u (by positivity : 0 ≤ 1 / q)
        rwa [← Real.rpow_mul hz0.le, mul_one_div_cancel hq.ne', Real.rpow_one] at hpow
      · rintro ⟨hz0, hzu⟩
        have hz_le1 : z ≤ 1 := hzu.trans hu_rpow_le
        refine ⟨?_, hz0, hz_le1⟩
        have hpow := Real.rpow_le_rpow hz0.le hzu hq.le
        rw [← Real.rpow_mul hu_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one] at hpow
        exact hpow.trans (min_le_right 1 c)
    have hint_eq : Set.Ioc (0 : ℝ) 1 ∩ Set.Iic c = Set.Ioc 0 u := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, u, le_min_iff]
      tauto
    have hg_int_ii : IntervalIntegrable g volume 0 u := by
      have hexp : (-1 : ℝ) < 1 / q - 1 := by linarith [div_pos one_pos hq]
      exact (intervalIntegral.intervalIntegrable_rpow' hexp).const_mul q⁻¹
    have hg_int : IntegrableOn g (Set.Ioc 0 u) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hu_pos.le).mp hg_int_ii
    have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 u)] g := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      exact mul_nonneg (inv_nonneg.mpr hq.le) (Real.rpow_nonneg hy.1.le _)
    have hg_val : ∫ y in (0 : ℝ)..u, g y = u ^ (1 / q) := by
      have hexp : (-1 : ℝ) < 1 / q - 1 := by linarith [div_pos one_pos hq]
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp)]
      have h1q_ne : 1 / q ≠ 0 := (div_pos one_pos hq).ne'
      have hsub : 1 / q - 1 + 1 = 1 / q := by ring
      rw [hsub, Real.zero_rpow h1q_ne, sub_zero]
      field_simp [hq.ne']
    rw [hpre_eq, Real.volume_Ioc, sub_zero, hint_eq,
      ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
      ← intervalIntegral.integral_of_le hu_pos.le, hg_val]

/-- Cramér's characteristic-function condition for `unitUniformMeasure.map (fun z : ℝ ↦ z ^ q)`
when `0 < q`. -/
theorem hasCramerCondition_lqCoordPow {q : ℝ} (hq : 0 < q) :
    HasCramerCondition (unitUniformMeasure.map (fun z : ℝ ↦ z ^ q)) := by
  have hmeas_q : Measurable (fun z : ℝ ↦ z ^ q) := measurable_id.pow_const q
  have : IsProbabilityMeasure (unitUniformMeasure.map fun z : ℝ ↦ z ^ q) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_q.aemeasurable).2 inferInstance
  exact hasCramerCondition_of_withDensity (map_rpow_unitUniformMeasure_eq_withDensity hq)

/-! ### §2.2.2 Improved Normal Approximation (Edgeworth Expansion) -/

/-- The standardized threshold argument
`t_r = √(2 * q + 1) * ((q + 1) * r ^ q - d) / (q * √d)` of Boxes 1 and 2. -/
def improvedApproxArg (d : ℕ) (q r : ℝ) : ℝ :=
  √(2 * q + 1) * ((q + 1) * r ^ q - (d : ℝ)) / (q * √(d : ℝ))

theorem improvedApproxArg_def (d : ℕ) (q r : ℝ) :
    improvedApproxArg d q r =
      √(2 * q + 1) * ((q + 1) * r ^ q - (d : ℝ)) / (q * √(d : ℝ)) :=
  rfl

/-- The improved normal approximation formula (`eq:Approx2BoxVersion`) for `C_{d,q,r}` using the
first-order Edgeworth correction term. -/
def improvedNormalApprox (d : ℕ) (q r : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (improvedApproxArg d q r) +
    ((1 - (improvedApproxArg d q r) ^ 2) * gaussianPDFReal 0 1 (improvedApproxArg d q r) /
      (6 * √(d : ℝ))) * (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1))

theorem improvedNormalApprox_def (d : ℕ) (q r : ℝ) :
    improvedNormalApprox d q r =
      cdf (gaussianReal 0 1) (improvedApproxArg d q r) +
        ((1 - (improvedApproxArg d q r) ^ 2) * gaussianPDFReal 0 1 (improvedApproxArg d q r) /
          (6 * √(d : ℝ))) * (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)) :=
  rfl

/-- `normalApproxFormula d q r` evaluates `cdf (gaussianReal 0 1)` at `improvedApproxArg d q r`. -/
theorem normalApproxFormula_eq_cdf_improvedApproxArg (d : ℕ) (q r : ℝ) :
    normalApproxFormula d q r = cdf (gaussianReal 0 1) (improvedApproxArg d q r) := by
  rw [normalApproxFormula_def, improvedApproxArg_def]

/-- Algebraic identification of `improvedNormalApprox d q r` with
`ProbabilityTheory.edgeworthApprox κ₃ σ d (improvedApproxArg d q r)`. -/
theorem improvedNormalApprox_eq_edgeworthApprox {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q)
    (r : ℝ) :
    improvedNormalApprox d q r =
      edgeworthApprox (2 * q ^ 3 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3))
        (√(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2))) d (improvedApproxArg d q r) := by
  have hq1 : (0 : ℝ) < q + 1 := by linarith
  have h2q1 : (0 : ℝ) < 2 * q + 1 := by linarith
  have h3q1 : (0 : ℝ) < 3 * q + 1 := by linarith
  have hsqd : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  have hsq2q1 : √(2 * q + 1) ≠ 0 := (Real.sqrt_pos.mpr h2q1).ne'
  have hsqrt_v :
      √(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2)) = q / (√(2 * q + 1) * (q + 1)) := by
    rw [Real.sqrt_div (sq_nonneg q), Real.sqrt_mul h2q1.le, Real.sqrt_sq hq.le,
      Real.sqrt_sq hq1.le]
  rw [improvedNormalApprox_def, edgeworthApprox_def, edgeworthDensityFactor_def, hsqrt_v]
  congr 1
  have hcoeff :
      (2 * q ^ 3 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3)) /
          (6 * (q / (√(2 * q + 1) * (q + 1))) ^ 3 * √(d : ℝ)) =
        (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)) / (6 * √(d : ℝ)) := by
    have hpow : √(2 * q + 1) ^ 3 = (2 * q + 1) * √(2 * q + 1) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt h2q1.le]
    rw [div_pow, mul_pow, hpow]
    field_simp [hq.ne', hq1.ne', h2q1.ne', h3q1.ne', hsqd, hsq2q1]
  rw [hcoeff]
  ring

/-- Uniform bound on `|p - improvedNormalApprox d q r|` for any `p ∈ [0, 1]`. -/
theorem abs_sub_improvedNormalApprox_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : ℕ) (q r : ℝ) :
    |p - improvedNormalApprox d q r| ≤
      1 + |(2 * (q - 1) * √(2 * q + 1)) / (6 * √(d : ℝ) * (3 * q + 1))| := by
  rw [improvedNormalApprox_def]
  have hcdf : |p - cdf (gaussianReal 0 1) (improvedApproxArg d q r)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [cdf_le_one (gaussianReal 0 1) (improvedApproxArg d q r)],
      by linarith [cdf_nonneg (gaussianReal 0 1) (improvedApproxArg d q r)]⟩
  have hfactor : |edgeworthDensityFactor (improvedApproxArg d q r)| ≤ 1 :=
    abs_edgeworthDensityFactor_le _
  have hedg :
      |((1 - (improvedApproxArg d q r) ^ 2) * gaussianPDFReal 0 1 (improvedApproxArg d q r) /
            (6 * √(d : ℝ))) * (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1))| ≤
        |(2 * (q - 1) * √(2 * q + 1)) / (6 * √(d : ℝ) * (3 * q + 1))| := by
    have hrew :
        ((1 - (improvedApproxArg d q r) ^ 2) * gaussianPDFReal 0 1 (improvedApproxArg d q r) /
            (6 * √(d : ℝ))) * (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)) =
          ((2 * (q - 1) * √(2 * q + 1)) / (6 * √(d : ℝ) * (3 * q + 1))) *
            edgeworthDensityFactor (improvedApproxArg d q r) := by
      rw [edgeworthDensityFactor_def]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hrew, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hfactor
  calc
    |p - (cdf (gaussianReal 0 1) (improvedApproxArg d q r) +
        ((1 - (improvedApproxArg d q r) ^ 2) * gaussianPDFReal 0 1 (improvedApproxArg d q r) /
          (6 * √(d : ℝ))) * (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)))|
      = |(p - cdf (gaussianReal 0 1) (improvedApproxArg d q r)) -
          ((1 - (improvedApproxArg d q r) ^ 2) * gaussianPDFReal 0 1 (improvedApproxArg d q r) /
            (6 * √(d : ℝ))) * (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1))| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hcdf hedg)

/-- **General i.i.d. first-order Edgeworth expansion (uniform cumulant form)**:
under Cramér's condition, exponential integrability around `0`, and positive variance,
the uniform approximation error scaled by `√n` converges to `0`. -/
theorem tendsto_sqrt_mul_cdf_sub_edgeworthApprox_cumulant_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hexp : (0 : ℝ) ∈ interior (integrableExpSet (X 0) P)) (hvar : 0 < Var[X 0; P])
    (hcramer : HasCramerCondition (P.map (X 0))) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * sSup (Set.range fun t : ℝ ↦
        |P.real {ω | (∑ j ∈ Finset.range n, X j ω - (n : ℝ) * P[X 0]) /
              (√Var[X 0; P] * √(n : ℝ)) ≤ t} -
          (cdf (gaussianReal 0 1) t + (1 - t ^ 2) * gaussianPDFReal 0 1 t / (6 * √(n : ℝ)) *
            (cumulant (X 0) 3 P / (√Var[X 0; P]) ^ 3))|))
      atTop (𝓝 0) := by
  have hmain := tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero_cumulant hind hident hexp hvar hcramer
  refine hmain.congr fun n ↦ ?_
  congr 2; ext y; simp only [Set.mem_range]
  refine exists_congr fun t ↦ ?_
  have hset :
      {ω | (∑ j ∈ Finset.range n, X j ω - (n : ℝ) * P[X 0]) /
          (√Var[X 0; P] * √(n : ℝ)) ≤ t} =
        {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, div_eq_inv_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hedg :
      edgeworthApprox (cumulant (X 0) 3 P) (√Var[X 0; P]) n t =
        cdf (gaussianReal 0 1) t + (1 - t ^ 2) * gaussianPDFReal 0 1 t / (6 * √(n : ℝ)) *
          (cumulant (X 0) 3 P / (√Var[X 0; P]) ^ 3) := by
    rw [edgeworthApprox_def, edgeworthDensityFactor_def]
    ring
  rw [hset, hedg]

/-- **First-order Edgeworth expansion for standardized sums of `z_i^q`** (`0 < q`): uniform
`o(d^{-1/2})` error relative to the repaired Edgeworth approximation with third cumulant
`2 * q ^ 3 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3)`. -/
theorem tendsto_sqrt_mul_sSup_abs_unitInfiniteMeasure_sum_rpow_sub_edgeworth {q : ℝ}
    (hq : 0 < q) :
    let κ₃ : ℝ := 2 * q ^ 3 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3)
    let σ : ℝ := √(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2))
    Tendsto (fun d : ℕ ↦ √(d : ℝ) * sSup (Set.range fun t : ℝ ↦
        |unitInfiniteMeasure.real {z : ℕ → ℝ |
            (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
          (cdf (gaussianReal 0 1) t +
            (1 - t ^ 2) * gaussianPDFReal 0 1 t / (6 * √(d : ℝ)) * (κ₃ / σ ^ 3))|))
      atTop (𝓝 0) := by
  intro κ₃ σ
  have hind := iIndepFun_rpow_unitInfiniteMeasure q
  have hident := fun i : ℕ ↦ identDistrib_rpow_unitInfiniteMeasure i q
  have hexp := zero_mem_interior_integrableExpSet_eval_rpow_unitInfiniteMeasure 0 hq.le
  have hmean : unitInfiniteMeasure[fun z : ℕ → ℝ ↦ (z 0) ^ q] = (q + 1)⁻¹ :=
    integral_eval_rpow_unitInfiniteMeasure 0 hq
  have hvar_eq : Var[fun z : ℕ → ℝ ↦ (z 0) ^ q; unitInfiniteMeasure] =
      q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2) :=
    variance_eval_rpow_unitInfiniteMeasure 0 hq
  have hvar_pos : 0 < Var[fun z : ℕ → ℝ ↦ (z 0) ^ q; unitInfiniteMeasure] := by
    rw [hvar_eq]; positivity
  have hk3 : cumulant (fun z : ℕ → ℝ ↦ (z 0) ^ q) 3 unitInfiniteMeasure = κ₃ := by
    rw [cumulant_eval_rpow_unitInfiniteMeasure 0 q 3, cumulant_three_lqCoordPow hq]
  have hcramer :
      HasCramerCondition (unitInfiniteMeasure.map (fun z : ℕ → ℝ ↦ (z 0) ^ q)) := by
    rw [(identDistrib_rpow_zero_unitUniformMeasure q).map_eq]
    exact hasCramerCondition_lqCoordPow hq
  have hlim := tendsto_sqrt_mul_cdf_sub_edgeworthApprox_cumulant_general
    hind hident hexp hvar_pos hcramer
  simp only [hmean, hvar_eq, hk3] at hlim
  dsimp only [κ₃, σ] at hlim ⊢
  simpa only [div_eq_mul_inv, mul_one] using hlim

/-- Uniform upper bound on the pointwise Edgeworth error range under `unitInfiniteMeasure`. -/
theorem bddAbove_range_unitInfiniteMeasure_sub_edgeworth (d : ℕ) (q κ₃ σ : ℝ) :
    BddAbove (Set.range fun y : ℝ ↦
      |unitInfiniteMeasure.real {z : ℕ → ℝ |
          (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ y} -
        (cdf (gaussianReal 0 1) y +
          (1 - y ^ 2) * gaussianPDFReal 0 1 y / (6 * √(d : ℝ)) * (κ₃ / σ ^ 3))|) := by
  refine ⟨1 + |κ₃ / (6 * σ ^ 3 * √(d : ℝ))|, ?_⟩
  rintro _ ⟨y, rfl⟩
  let S : Set (ℕ → ℝ) :=
    {z : ℕ → ℝ | (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ y}
  have hdiff1 : |unitInfiniteMeasure.real S - cdf (gaussianReal 0 1) y| ≤ 1 := by
    rw [abs_le]
    have h0 : 0 ≤ unitInfiniteMeasure.real S := measureReal_nonneg
    have h1 : unitInfiniteMeasure.real S ≤ 1 := measureReal_le_one
    exact ⟨by linarith [cdf_le_one (gaussianReal 0 1) y],
      by linarith [cdf_nonneg (gaussianReal 0 1) y]⟩
  have hdiff2 :
      |(1 - y ^ 2) * gaussianPDFReal 0 1 y / (6 * √(d : ℝ)) * (κ₃ / σ ^ 3)| ≤
        |κ₃ / (6 * σ ^ 3 * √(d : ℝ))| := by
    have hrew : (1 - y ^ 2) * gaussianPDFReal 0 1 y / (6 * √(d : ℝ)) * (κ₃ / σ ^ 3) =
        (κ₃ / (6 * σ ^ 3 * √(d : ℝ))) * edgeworthDensityFactor y := by
      rw [edgeworthDensityFactor_def]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hrew, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_edgeworthDensityFactor_le y)
  calc
    |unitInfiniteMeasure.real S -
        (cdf (gaussianReal 0 1) y +
          (1 - y ^ 2) * gaussianPDFReal 0 1 y / (6 * √(d : ℝ)) * (κ₃ / σ ^ 3))|
      = |(unitInfiniteMeasure.real S - cdf (gaussianReal 0 1) y) -
          ((1 - y ^ 2) * gaussianPDFReal 0 1 y / (6 * √(d : ℝ)) * (κ₃ / σ ^ 3))| := by
        congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hdiff1 hdiff2)

/-- Normalized fixed-threshold form (line 321 of the preprint) of the first-order Edgeworth
expansion for `∑_{i=0}^{d-1} z_i^q` (`0 < q`) with `o(d^{-1/2})` error. -/
theorem tendsto_sqrt_mul_abs_prob_sum_le_line321 {q : ℝ} (hq : 0 < q) (t : ℝ) :
    Tendsto (fun d : ℕ ↦ √(d : ℝ) *
        |unitInfiniteMeasure.real {z : ℕ → ℝ |
            ∑ i ∈ Finset.range d, (z i) ^ q ≤
              t * √(d : ℝ) * q / ((q + 1) * √(2 * q + 1)) + (d : ℝ) / (q + 1)} -
          (cdf (gaussianReal 0 1) t +
            (1 - t ^ 2) * gaussianPDFReal 0 1 t / (6 * √(d : ℝ)) *
              (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)))|)
      atTop (𝓝 0) := by
  have hsup := tendsto_sqrt_mul_sSup_abs_unitInfiniteMeasure_sum_rpow_sub_edgeworth hq
  dsimp only at hsup
  have hq1 : (0 : ℝ) < q + 1 := by linarith
  have h2q1 : (0 : ℝ) < 2 * q + 1 := by linarith
  have h3q1 : (0 : ℝ) < 3 * q + 1 := by linarith
  have hsq2q1 : √(2 * q + 1) ≠ 0 := (Real.sqrt_pos.mpr h2q1).ne'
  set σ : ℝ := √(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2))
  set κ₃ : ℝ := 2 * q ^ 3 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3)
  have hsqrt_v : σ = q / (√(2 * q + 1) * (q + 1)) := by
    dsimp only [σ]
    rw [Real.sqrt_div (sq_nonneg q), Real.sqrt_mul h2q1.le, Real.sqrt_sq hq.le,
      Real.sqrt_sq hq1.le]
  have hκ3_eq : κ₃ / σ ^ 3 = 2 * (q - 1) * √(2 * q + 1) / (3 * q + 1) := by
    dsimp only [κ₃]
    rw [hsqrt_v, div_pow, mul_pow,
      show √(2 * q + 1) ^ 3 = (2 * q + 1) * √(2 * q + 1) by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt h2q1.le]]
    field_simp [hq.ne', hq1.ne', h2q1.ne', h3q1.ne', hsq2q1]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _)
    (abs_nonneg _)) ?_ hsup
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hσ_pos : 0 < σ := by rw [hsqrt_v]; positivity
  have hset :
      {z : ℕ → ℝ |
          ∑ i ∈ Finset.range d, (z i) ^ q ≤
            t * √(d : ℝ) * q / ((q + 1) * √(2 * q + 1)) + (d : ℝ) / (q + 1)} =
        {z : ℕ → ℝ |
          (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ (mul_pos hσ_pos hsqd_pos), hsqrt_v]
    have hrhs : t * (q / (√(2 * q + 1) * (q + 1)) * √(d : ℝ)) =
        t * √(d : ℝ) * q / ((q + 1) * √(2 * q + 1)) := by ring
    rw [hrhs]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset, ← hκ3_eq]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_range_unitInfiniteMeasure_sub_edgeworth d q κ₃ σ) ⟨t, rfl⟩)
    (Real.sqrt_nonneg _)

/-- Uniform `o(d^{-1/2})` convergence over `r ≥ 0` of `improvedNormalApprox d q r` (Box 2) to
`cubeBallFraction d q r` as `d → ∞` for every `q > 0`. -/
theorem tendsto_sqrt_mul_sSup_abs_cubeBallFraction_sub_improvedNormalApprox {q : ℝ} (hq : 0 < q) :
    Tendsto (fun d : ℕ ↦ √(d : ℝ) * sSup (Set.range fun r : Set.Ici (0 : ℝ) ↦
        |cubeBallFraction d q r - improvedNormalApprox d q r|))
      atTop (𝓝 0) := by
  have hsup := tendsto_sqrt_mul_sSup_abs_unitInfiniteMeasure_sum_rpow_sub_edgeworth hq
  dsimp only at hsup
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _)
    (Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _)) ?_ hsup
  filter_upwards [eventually_ge_atTop 1] with d hd
  refine mul_le_mul_of_nonneg_left (csSup_le (Set.range_nonempty _) ?_) (Real.sqrt_nonneg _)
  rintro _ ⟨r, rfl⟩
  dsimp only
  have hq1 : (0 : ℝ) < q + 1 := by linarith
  have h2q1 : (0 : ℝ) < 2 * q + 1 := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  set σ : ℝ := √(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2))
  set κ₃ : ℝ := 2 * q ^ 3 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3)
  have hsqrt_v : σ = q / (√(2 * q + 1) * (q + 1)) := by
    dsimp only [σ]
    rw [Real.sqrt_div (sq_nonneg q), Real.sqrt_mul h2q1.le, Real.sqrt_sq hq.le,
      Real.sqrt_sq hq1.le]
  have hσ_pos : 0 < σ := by rw [hsqrt_v]; positivity
  let t : ℝ := improvedApproxArg d q r.1
  have hset :
      {z : ℕ → ℝ | ∑ i ∈ Finset.range d, (z i) ^ q ≤ (r.1) ^ q} =
        {z : ℕ → ℝ |
          (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ (mul_pos hσ_pos hsqd_pos), hsqrt_v]
    have hprod :
        t * (q / (√(2 * q + 1) * (q + 1)) * √(d : ℝ)) = (r.1) ^ q - (d : ℝ) / (q + 1) := by
      dsimp only [t, improvedApproxArg_def]
      have hsq2q1 : √(2 * q + 1) ≠ 0 := (Real.sqrt_pos.mpr h2q1).ne'
      field_simp [hq.ne', hq1.ne', hsq2q1, hsqd_pos.ne']
    rw [hprod]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have heq_edg :
      improvedNormalApprox d q r.1 =
        cdf (gaussianReal 0 1) t +
          (1 - t ^ 2) * gaussianPDFReal 0 1 t / (6 * √(d : ℝ)) * (κ₃ / σ ^ 3) := by
    rw [improvedNormalApprox_eq_edgeworthApprox hd hq r.1, edgeworthApprox_def,
      edgeworthDensityFactor_def]
    dsimp only [t]
    ring
  rw [cubeBallFraction_eq_unitInfiniteMeasure hq r.2, hset, heq_edg]
  exact le_csSup (bddAbove_range_unitInfiniteMeasure_sub_edgeworth d q κ₃ σ) ⟨t, rfl⟩

/-- Pointwise `o(d^{-1/2})` convergence of `improvedNormalApprox d q (r d)` to
`cubeBallFraction d q (r d)` along any nonnegative radius sequence `r : ℕ → ℝ`. -/
theorem tendsto_sqrt_mul_abs_cubeBallFraction_sub_improvedNormalApprox {q : ℝ} (hq : 0 < q)
    (r : ℕ → ℝ) (hr : ∀ d : ℕ, 0 ≤ r d) :
    Tendsto (fun d : ℕ ↦ √(d : ℝ) * |cubeBallFraction d q (r d) - improvedNormalApprox d q (r d)|)
      atTop (𝓝 0) := by
  have hsup := tendsto_sqrt_mul_sSup_abs_cubeBallFraction_sub_improvedNormalApprox hq
  have hle : ∀ d : ℕ,
      √(d : ℝ) * |cubeBallFraction d q (r d) - improvedNormalApprox d q (r d)| ≤
        √(d : ℝ) * sSup (Set.range fun s : Set.Ici (0 : ℝ) ↦
          |cubeBallFraction d q s - improvedNormalApprox d q s|) := by
    intro d
    refine mul_le_mul_of_nonneg_left (le_csSup ?_ ⟨⟨r d, hr d⟩, rfl⟩) (Real.sqrt_nonneg _)
    refine ⟨1 + |(2 * (q - 1) * √(2 * q + 1)) / (6 * √(d : ℝ) * (3 * q + 1))|, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact abs_sub_improvedNormalApprox_le (cubeBallFraction_nonneg d q s.1)
      (cubeBallFraction_le_one d q s.1) d q s.1
  exact squeeze_zero (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hle hsup

/-! ### §4.3 Special case $q = 1$: vanishing third cumulant and coincidence of approximations -/

/-- When `q = 1`, the third cumulant of `z_i^1` vanishes. -/
theorem cumulant_three_lqCoordPow_one :
    cumulant (fun z : ℝ ↦ z ^ (1 : ℝ)) 3 unitUniformMeasure = 0 := by
  rw [cumulant_three_lqCoordPow zero_lt_one]
  norm_num

/-- When `q = 1`, the improved normal approximation coincides identically with the first normal
approximation for every `d` and `r`. -/
theorem improvedNormalApprox_one (d : ℕ) (r : ℝ) :
    improvedNormalApprox d 1 r = normalApproxFormula d 1 r := by
  simp [improvedNormalApprox_def, normalApproxFormula_eq_cdf_improvedApproxArg]

end Papers.arxiv_2312_05932
