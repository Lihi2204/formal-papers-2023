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

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2312_05932.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.StrongLaw

/-!
# Moments, Strong Law of Large Numbers, and Normal Approximation for $L_q$-Norm Powers

This module formalizes Sections 2.1.1–2.1.3 of the source preprint: raw moments, mean, and variance
of $z_i^q$ for $z_i \sim \mathrm{Unif}(0, 1)$, the strong law of large numbers for
$\frac{1}{d}\sum_{i=1}^d z_i^q$, the general i.i.d. central limit theorem (both standardized and in
fixed-threshold form), and uniform as well as pointwise convergence of the first normal
approximation `Papers.arxiv_2312_05932.normalApproxFormula` to
`Papers.arxiv_2312_05932.cubeBallFraction`.

## Main declarations

* `Papers.arxiv_2312_05932.integrable_rpow_unitUniformMeasure`,
  `Papers.arxiv_2312_05932.memLp_rpow_unitUniformMeasure`: integrability and $L^p$ regularity of
  $z \mapsto z^r$ on $[0, 1]$ under `unitUniformMeasure`.
* `Papers.arxiv_2312_05932.rawMoment_lqCoordPow`,
  `Papers.arxiv_2312_05932.integral_lqCoordPow`,
  `Papers.arxiv_2312_05932.integral_lqCoordPow_sq`,
  `Papers.arxiv_2312_05932.variance_lqCoordPow_sub`,
  `Papers.arxiv_2312_05932.variance_lqCoordPow`,
  `Papers.arxiv_2312_05932.variance_lqCoordPow_pos`: raw moments $(\alpha q + 1)^{-1}$, mean
  $(q + 1)^{-1}$, second moment $(2q + 1)^{-1}$, and positive variance
  $q^2 / ((2q + 1)(q + 1)^2)$ of $z_i^q$.
* `Papers.arxiv_2312_05932.strong_law_ae_iid`,
  `Papers.arxiv_2312_05932.strong_law_lqCoordPow_ae`: strong law of large numbers in general
  i.i.d. form and for $d^{-1} \sum_{i=0}^{d-1} z_i^q \to (q + 1)^{-1}$ almost surely under
  `unitInfiniteMeasure`.
* `Papers.arxiv_2312_05932.integral_finset_range_sum_eq`,
  `Papers.arxiv_2312_05932.variance_finset_range_sum_eq`,
  `Papers.arxiv_2312_05932.standardized_finset_range_sum_eq`,
  `Papers.arxiv_2312_05932.tendsto_sSup_abs_cdf_standardized_sum_sub_gaussianReal`,
  `Papers.arxiv_2312_05932.tendsto_prob_standardized_sum_le_gaussianReal`,
  `Papers.arxiv_2312_05932.tendsto_sSup_abs_prob_sum_le_sub_gaussianReal`,
  `Papers.arxiv_2312_05932.tendsto_abs_prob_sum_le_sub_gaussianReal`: mean and variance of partial
  sums, standardization identity, uniform and pointwise general i.i.d. central limit theorems, and
  rearranged threshold forms.
* `Papers.arxiv_2312_05932.normalApproxFormula_eq_cdf_standardized`,
  `Papers.arxiv_2312_05932.tendsto_sSup_abs_cubeBallFraction_sub_normalApproxFormula`,
  `Papers.arxiv_2312_05932.tendsto_abs_cubeBallFraction_sub_normalApproxFormula`: uniform over
  $r \ge 0$ and pointwise convergence of `normalApproxFormula` to `cubeBallFraction` as
  $d \to \infty$.

## Source correspondence

* Moments of $z_i^q$ (§2.1.1, `eq:MomentsDef`, `eq:Moments`, `eq:ziqMean`, `eq:VarStep`,
  `eq:ziqVar`): `integrable_rpow_unitUniformMeasure`, `rawMoment_lqCoordPow`,
  `integral_lqCoordPow`, `integral_lqCoordPow_sq`, `variance_lqCoordPow_sub`,
  `variance_lqCoordPow`, `variance_lqCoordPow_pos`.
* Law of Large Numbers (§2.1.2): `strong_law_ae_iid`, `strong_law_lqCoordPow_ae`.
* Central Limit Theorem & Approximation 1 (§2.1.3, `eq:CLTSn`, `eq:FirstApproxGeneral`,
  `eq:Approx1`, `eq:Approx1BoxVersion`): `integral_finset_range_sum_eq`,
  `variance_finset_range_sum_eq`, `standardized_finset_range_sum_eq`,
  `tendsto_sSup_abs_cdf_standardized_sum_sub_gaussianReal`,
  `tendsto_prob_standardized_sum_le_gaussianReal`,
  `tendsto_sSup_abs_prob_sum_le_sub_gaussianReal`, `tendsto_abs_prob_sum_le_sub_gaussianReal`,
  `normalApproxFormula_eq_cdf_standardized`,
  `tendsto_sSup_abs_unitInfiniteMeasure_sum_rpow_sub_gaussianReal`,
  `tendsto_sSup_abs_cubeBallFraction_sub_normalApproxFormula`,
  `tendsto_abs_cubeBallFraction_sub_normalApproxFormula`.

## Formalization Notes

None in §§2.1.1–2.1.3.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_05932

/-! ### §2.1.1 Moments of $z_i^q$ -/

/-- For every exponent `r > -1`, `z ↦ z ^ r` is integrable under `unitUniformMeasure` with
integral `(r + 1)⁻¹`. -/
theorem integrable_rpow_unitUniformMeasure {r : ℝ} (hr : -1 < r) :
    Integrable (fun z : ℝ ↦ z ^ r) unitUniformMeasure := by
  rw [unitUniformMeasure_def]
  refine TauCeti.Probability.integrable_uniformMeasure ?_
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  change IntegrableOn (fun z : ℝ ↦ z ^ r) (Ioo 0 1) volume
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' hr

/-- For `0 ≤ r` and any `p : ℝ≥0∞`, `z ↦ z ^ r` belongs to `Lp` under `unitUniformMeasure`. -/
theorem memLp_rpow_unitUniformMeasure {r : ℝ} (hr : 0 ≤ r) (p : ℝ≥0∞) :
    MemLp (fun z : ℝ ↦ z ^ r) p unitUniformMeasure := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ z ^ r) unitUniformMeasure :=
    (measurable_id.pow_const r).aestronglyMeasurable
  refine MemLp.of_bound hmeas 1 ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with z hz
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le r)]
  exact Real.rpow_le_one hz.1.le hz.2 hr

/-- Exact integral `∫ z, z ^ r ∂unitUniformMeasure = (r + 1)⁻¹` for `r > -1`. -/
theorem integral_rpow_unitUniformMeasure {r : ℝ} (hr : -1 < r) :
    ∫ z : ℝ, z ^ r ∂unitUniformMeasure = (r + 1)⁻¹ := by
  rw [unitUniformMeasure_def, TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero,
    inv_one, one_smul, integral_rpow (Or.inl hr), Real.one_rpow,
    Real.zero_rpow (by linarith), sub_zero, one_div]

/-- Raw moments of order `α ≥ 0` of `z ^ q` (`0 < q`):
`∫ z, (z ^ q) ^ α ∂unitUniformMeasure = (α * q + 1)⁻¹`. -/
theorem rawMoment_lqCoordPow {α q : ℝ} (hα : 0 ≤ α) (hq : 0 < q) :
    ∫ z : ℝ, (z ^ q) ^ α ∂unitUniformMeasure = (α * q + 1)⁻¹ := by
  have hae : (fun z : ℝ ↦ (z ^ q) ^ α) =ᵐ[unitUniformMeasure] fun z : ℝ ↦ z ^ (α * q) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with z hz
    rw [← Real.rpow_mul hz.1.le, mul_comm q α]
  rw [integral_congr_ae hae]
  exact integral_rpow_unitUniformMeasure (by nlinarith)

/-- First moment (mean) `𝔼[z_i^q] = 1 / (q + 1)` for `0 < q`. -/
theorem integral_lqCoordPow {q : ℝ} (hq : 0 < q) :
    ∫ z : ℝ, z ^ q ∂unitUniformMeasure = (q + 1)⁻¹ := by
  simpa using integral_rpow_unitUniformMeasure (by linarith : (-1 : ℝ) < q)

/-- Second raw moment `𝔼[(z_i^q)^2] = 1 / (2 * q + 1)` for `0 < q`. -/
theorem integral_lqCoordPow_sq {q : ℝ} (hq : 0 < q) :
    ∫ z : ℝ, (z ^ q) ^ 2 ∂unitUniformMeasure = (2 * q + 1)⁻¹ := by
  have hae : (fun z : ℝ ↦ (z ^ q) ^ 2) =ᵐ[unitUniformMeasure] fun z : ℝ ↦ z ^ (2 * q) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with z hz
    rw [← Real.rpow_natCast (z ^ q) 2, ← Real.rpow_mul hz.1.le, Nat.cast_ofNat, mul_comm q 2]
  rw [integral_congr_ae hae]
  exact integral_rpow_unitUniformMeasure (by linarith)

/-- Variance difference identity `Var[z^q] = 1 / (2 * q + 1) - 1 / (q + 1)^2` for `0 < q`. -/
theorem variance_lqCoordPow_sub {q : ℝ} (hq : 0 < q) :
    Var[fun z : ℝ ↦ z ^ q; unitUniformMeasure] = (2 * q + 1)⁻¹ - ((q + 1) ^ 2)⁻¹ := by
  rw [variance_eq_sub (memLp_rpow_unitUniformMeasure hq.le 2), integral_lqCoordPow hq]
  change (∫ z : ℝ, (z ^ q) ^ 2 ∂unitUniformMeasure) - (q + 1)⁻¹ ^ 2 =
    (2 * q + 1)⁻¹ - ((q + 1) ^ 2)⁻¹
  rw [integral_lqCoordPow_sq hq, inv_pow]

/-- Simplified variance formula `Var[z^q] = q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2)` for `0 < q`. -/
theorem variance_lqCoordPow {q : ℝ} (hq : 0 < q) :
    Var[fun z : ℝ ↦ z ^ q; unitUniformMeasure] = q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2) := by
  rw [variance_lqCoordPow_sub hq]
  have h1 : 2 * q + 1 ≠ 0 := by linarith
  have h2 : q + 1 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

/-- Positivity `0 < Var[z^q]` for `0 < q`. -/
theorem variance_lqCoordPow_pos {q : ℝ} (hq : 0 < q) :
    0 < Var[fun z : ℝ ↦ z ^ q; unitUniformMeasure] := by
  rw [variance_lqCoordPow hq]
  positivity

/-- Independence of the coordinate powers `(z i) ^ q` under `unitInfiniteMeasure`. -/
theorem iIndepFun_rpow_unitInfiniteMeasure (q : ℝ) :
    iIndepFun (fun i (z : ℕ → ℝ) ↦ (z i) ^ q) unitInfiniteMeasure :=
  iIndepFun_eval_unitInfiniteMeasure.comp (fun _ z ↦ z ^ q) fun _ ↦
    (measurable_id.pow_const q)

/-- Identical distribution of `(z i) ^ q` and `(z 0) ^ q` under `unitInfiniteMeasure`. -/
theorem identDistrib_rpow_unitInfiniteMeasure (i : ℕ) (q : ℝ) :
    IdentDistrib (fun z : ℕ → ℝ ↦ (z i) ^ q) (fun z : ℕ → ℝ ↦ (z 0) ^ q)
      unitInfiniteMeasure unitInfiniteMeasure := by
  have hmp_i := measurePreserving_eval_unitInfiniteMeasure i
  have hmp_0 := measurePreserving_eval_unitInfiniteMeasure 0
  have hmeas : Measurable (fun z : ℝ ↦ z ^ q) := measurable_id.pow_const q
  refine ⟨(hmeas.comp (measurable_pi_apply i)).aemeasurable,
    (hmeas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
  change unitInfiniteMeasure.map ((fun z : ℝ ↦ z ^ q) ∘ Function.eval i) =
    unitInfiniteMeasure.map ((fun z : ℝ ↦ z ^ q) ∘ Function.eval 0)
  rw [← Measure.map_map hmeas (measurable_pi_apply i),
    ← Measure.map_map hmeas (measurable_pi_apply 0), hmp_i.map_eq, hmp_0.map_eq]

/-- Identical distribution of `(z 0) ^ q` under `unitInfiniteMeasure` with `z ↦ z ^ q` under
`unitUniformMeasure`. -/
theorem identDistrib_rpow_zero_unitUniformMeasure (q : ℝ) :
    IdentDistrib (fun z : ℕ → ℝ ↦ (z 0) ^ q) (fun z : ℝ ↦ z ^ q)
      unitInfiniteMeasure unitUniformMeasure := by
  have hmp := measurePreserving_eval_unitInfiniteMeasure 0
  have hmeas : Measurable (fun z : ℝ ↦ z ^ q) := measurable_id.pow_const q
  refine ⟨(hmeas.comp (measurable_pi_apply 0)).aemeasurable, hmeas.aemeasurable, ?_⟩
  change unitInfiniteMeasure.map ((fun z : ℝ ↦ z ^ q) ∘ Function.eval 0) =
    unitUniformMeasure.map fun z ↦ z ^ q
  rw [← Measure.map_map hmeas (measurable_pi_apply 0), hmp.map_eq]

/-- Expectation of each coordinate power `(z i) ^ q` under `unitInfiniteMeasure`. -/
theorem integral_eval_rpow_unitInfiniteMeasure (i : ℕ) {q : ℝ} (hq : 0 < q) :
    ∫ z : ℕ → ℝ, (z i) ^ q ∂unitInfiniteMeasure = (q + 1)⁻¹ := by
  have h0 : IdentDistrib (fun z : ℕ → ℝ ↦ (z i) ^ q) (fun z : ℝ ↦ z ^ q)
      unitInfiniteMeasure unitUniformMeasure :=
    (identDistrib_rpow_unitInfiniteMeasure i q).trans (identDistrib_rpow_zero_unitUniformMeasure q)
  rw [h0.integral_eq, integral_lqCoordPow hq]

/-- Variance of each coordinate power `(z i) ^ q` under `unitInfiniteMeasure`. -/
theorem variance_eval_rpow_unitInfiniteMeasure (i : ℕ) {q : ℝ} (hq : 0 < q) :
    Var[fun z : ℕ → ℝ ↦ (z i) ^ q; unitInfiniteMeasure] = q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2) := by
  have h0 : IdentDistrib (fun z : ℕ → ℝ ↦ (z i) ^ q) (fun z : ℝ ↦ z ^ q)
      unitInfiniteMeasure unitUniformMeasure :=
    (identDistrib_rpow_unitInfiniteMeasure i q).trans (identDistrib_rpow_zero_unitUniformMeasure q)
  rw [h0.variance_eq, variance_lqCoordPow hq]

/-- `MemLp` regularity of coordinate powers `(z i) ^ q` (`0 ≤ q`) under `unitInfiniteMeasure`. -/
theorem memLp_eval_rpow_unitInfiniteMeasure (i : ℕ) {q : ℝ} (hq : 0 ≤ q) (p : ℝ≥0∞) :
    MemLp (fun z : ℕ → ℝ ↦ (z i) ^ q) p unitInfiniteMeasure := by
  have h0 : IdentDistrib (fun z : ℕ → ℝ ↦ (z i) ^ q) (fun z : ℝ ↦ z ^ q)
      unitInfiniteMeasure unitUniformMeasure :=
    (identDistrib_rpow_unitInfiniteMeasure i q).trans (identDistrib_rpow_zero_unitUniformMeasure q)
  exact h0.memLp_iff.mpr (memLp_rpow_unitUniformMeasure hq p)

/-! ### §2.1.2 Law of Large Numbers -/

/-- Strong Law of Large Numbers for an integrable i.i.d. sequence on a probability space. -/
theorem strong_law_ae_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 P[X 0]) := by
  simpa only [smul_eq_mul] using
    strong_law_ae X hint (fun _ _ hij ↦ hind.indepFun hij) hident

/-- Strong Law of Large Numbers for `z_i^q` (`0 < q`):
`d⁻¹ * ∑_{i=0}^{d-1} (z i)^q → (q + 1)⁻¹` almost surely under `unitInfiniteMeasure`. -/
theorem strong_law_lqCoordPow_ae {q : ℝ} (hq : 0 < q) :
    ∀ᵐ z ∂unitInfiniteMeasure,
      Tendsto (fun d : ℕ ↦ (d : ℝ)⁻¹ * ∑ i ∈ Finset.range d, (z i) ^ q)
        atTop (𝓝 ((q + 1)⁻¹)) := by
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi unitUniformMeasure
    (integrable_rpow_unitUniformMeasure (by linarith : (-1 : ℝ) < q))
  rw [integral_lqCoordPow hq] at hslln
  simpa only [unitInfiniteMeasure_def, smul_eq_mul] using hslln

/-! ### §2.1.3 Central Limit Theorem and Normal Approximation -/

/-- Expectation of the partial sum `∑_{i=0}^{n-1} X_i` equals `n * P[X 0]`. -/
theorem integral_finset_range_sum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (X 0) P) (n : ℕ) :
    P[fun ω ↦ ∑ i ∈ Finset.range n, X i ω] = (n : ℝ) * P[X 0] := by
  have hint_i : ∀ i : ℕ, Integrable (X i) P := fun i ↦ (hident i).integrable_iff.mpr hint
  rw [integral_finsetSum _ fun i _ ↦ hint_i i]
  simp_rw [fun i ↦ (hident i).integral_eq]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Variance of the partial sum `∑_{i=0}^{n-1} X_i` of independent identically distributed
square-integrable variables equals `n * Var[X 0; P]`. -/
theorem variance_finset_range_sum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) (hmem : MemLp (X 0) 2 P) (n : ℕ) :
    Var[fun ω ↦ ∑ i ∈ Finset.range n, X i ω; P] = (n : ℝ) * Var[X 0; P] := by
  have hmem_i : ∀ i : ℕ, MemLp (X i) 2 P := fun i ↦ (hident i).memLp_iff.mpr hmem
  have hfun : (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) = ∑ i ∈ Finset.range n, X i := by
    ext ω; simp
  rw [hfun, IndepFun.variance_sum (fun i _ ↦ hmem_i i) (fun i _ j _ hij ↦ hind.indepFun hij)]
  simp_rw [fun i ↦ (hident i).variance_eq]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Standardization identity `(S_n - E[S_n]) / √Var[S_n] = (S_n - n * μ) / (σ * √n)`. -/
theorem standardized_finset_range_sum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) (hmem : MemLp (X 0) 2 P) (n : ℕ) :
    (fun ω ↦ (∑ i ∈ Finset.range n, X i ω - P[fun ω' ↦ ∑ i ∈ Finset.range n, X i ω']) /
        √Var[fun ω' ↦ ∑ i ∈ Finset.range n, X i ω'; P]) =
      fun ω ↦ (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * P[X 0]) /
        (√Var[X 0; P] * √(n : ℝ)) := by
  ext ω
  rw [integral_finset_range_sum_eq hident (hmem.integrable one_le_two) n,
    variance_finset_range_sum_eq hind hident hmem n,
    Real.sqrt_mul (Nat.cast_nonneg n), mul_comm (√(n : ℝ)) (√Var[X 0; P])]

/-- Uniform Central Limit Theorem for an i.i.d. sequence with positive finite variance:
the Kolmogorov distance between the standardized partial sum and `gaussianReal 0 1` converges
to `0`. -/
theorem tendsto_sSup_abs_cdf_standardized_sum_sub_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) (hvar : 0 < Var[X 0; P]) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun t : ℝ ↦
        |P.real {ω | (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * P[X 0]) /
            (√Var[X 0; P] * √(n : ℝ)) ≤ t} -
          cdf (gaussianReal 0 1) t|))
      atTop (𝓝 0) := by
  have hm0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hmem : MemLp (X 0) 2 P :=
    memLp_two_of_variance_ne_zero hm0.aestronglyMeasurable hvar.ne'
  let v : ℝ≥0 := Var[X 0; P].toNNReal
  have hv_coe : (v : ℝ) = Var[X 0; P] := Real.coe_toNNReal _ hvar.le
  let P' : Measure ℝ := gaussianReal 0 v
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) P' := HasLaw.id
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hmem hind hident
  have hstd_law : HasLaw (fun x : ℝ ↦ x / √Var[X 0; P]) (gaussianReal 0 1) P' := by
    have hv_eq : v / NNReal.mk (√Var[X 0; P] ^ 2) (sq_nonneg _) = (1 : ℝ≥0) := by
      apply NNReal.coe_injective
      simp [hv_coe, Real.sq_sqrt hvar.le, hvar.ne']
    simpa only [id_eq, zero_div, hv_eq] using gaussianReal_div_const hY √Var[X 0; P]
  have hclt_std := hclt.continuous_comp (g := fun x : ℝ ↦ x / √Var[X 0; P]) (by fun_prop)
  have hclt_rw : TendstoInDistribution
      (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * P[X 0]) / (√Var[X 0; P] * √(n : ℝ)))
      atTop (fun x : ℝ ↦ x / √Var[X 0; P]) (fun _ ↦ P) P' := by
    have hfn :
        (fun (n : ℕ) ω ↦
            (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * P[X 0]) / (√Var[X 0; P] * √(n : ℝ))) =
          fun (n : ℕ) ↦ (fun x : ℝ ↦ x / √Var[X 0; P]) ∘
            fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * P[X 0]) := by
      ext n ω
      simp only [Function.comp_def]
      ring
    rw [hfn]
    exact hclt_std
  have hae : ∀ n : ℕ, AEMeasurable (fun ω ↦
      (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * P[X 0]) / (√Var[X 0; P] * √(n : ℝ))) P :=
    fun n ↦ ((Finset.aemeasurable_fun_sum _ fun i _ ↦
      (hident i).aemeasurable_fst).sub_const _).div_const _
  exact (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (m := 0) (v := 1) one_ne_zero hae hstd_law).mp hclt_rw

private lemma bddAbove_range_abs_prob_sub_cdf {f : ℝ → ℝ} (g : ℝ → ℝ)
    (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, f s ≤ 1) :
    BddAbove (Set.range fun s : ℝ ↦ |f s - cdf (gaussianReal 0 1) (g s)|) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨s, rfl⟩
  calc |f s - cdf (gaussianReal 0 1) (g s)|
      ≤ |f s| + |cdf (gaussianReal 0 1) (g s)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (by rw [abs_of_nonneg (h0 s)]; exact h1 s)
        (by rw [abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
    _ = 2 := by norm_num

/-- Pointwise Central Limit Theorem: `P{(∑ X_i - n * μ) / (σ * √n) ≤ t} → Φ(t)`. -/
theorem tendsto_prob_standardized_sum_le_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) (hvar : 0 < Var[X 0; P]) (t : ℝ) :
    Tendsto (fun n : ℕ ↦
        P.real {ω | (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * P[X 0]) /
            (√Var[X 0; P] * √(n : ℝ)) ≤ t})
      atTop (𝓝 (cdf (gaussianReal 0 1) t)) := by
  have hsup := tendsto_sSup_abs_cdf_standardized_sum_sub_gaussianReal hind hident hvar
  have hdiff : Tendsto (fun n : ℕ ↦
      P.real {ω | (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * P[X 0]) /
          (√Var[X 0; P] * √(n : ℝ)) ≤ t} - cdf (gaussianReal 0 1) t)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsup
    refine Eventually.of_forall fun n ↦ ?_
    rw [Real.norm_eq_abs]
    exact le_csSup (bddAbove_range_abs_prob_sub_cdf id
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)) ⟨t, rfl⟩
  simpa using hdiff.add_const (cdf (gaussianReal 0 1) t)

/-- Uniform non-standardized CLT threshold approximation:
`sSup_c |P{∑_{i<n} X_i ≤ c} - Φ((c - n * μ) / (σ * √n))| → 0`. -/
theorem tendsto_sSup_abs_prob_sum_le_sub_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) (hvar : 0 < Var[X 0; P]) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun c : ℝ ↦
        |P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ c} -
          cdf (gaussianReal 0 1) ((c - (n : ℝ) * P[X 0]) / (√Var[X 0; P] * √(n : ℝ)))|))
      atTop (𝓝 0) := by
  have hsup := tendsto_sSup_abs_cdf_standardized_sum_sub_gaussianReal hind hident hvar
  refine squeeze_zero' (Eventually.of_forall fun n ↦ Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦
    hx ▸ abs_nonneg _) ?_ hsup
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hden : 0 < √Var[X 0; P] * √(n : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr hvar) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨c, rfl⟩
  dsimp only
  let t : ℝ := (c - (n : ℝ) * P[X 0]) / (√Var[X 0; P] * √(n : ℝ))
  have hset : {ω | ∑ i ∈ Finset.range n, X i ω ≤ c} =
      {ω | (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * P[X 0]) /
        (√Var[X 0; P] * √(n : ℝ)) ≤ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, t, div_le_div_iff_of_pos_right hden]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset]
  exact le_csSup (bddAbove_range_abs_prob_sub_cdf id
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)) ⟨t, rfl⟩

/-- Pointwise fixed-threshold form (`c : ℝ`) of `tendsto_sSup_abs_prob_sum_le_sub_gaussianReal`. -/
theorem tendsto_abs_prob_sum_le_sub_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) (hvar : 0 < Var[X 0; P]) (c : ℝ) :
    Tendsto (fun n : ℕ ↦
        |P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ c} -
          cdf (gaussianReal 0 1) ((c - (n : ℝ) * P[X 0]) / (√Var[X 0; P] * √(n : ℝ)))|)
      atTop (𝓝 0) := by
  have hsup := tendsto_sSup_abs_prob_sum_le_sub_gaussianReal hind hident hvar
  refine squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun n ↦ le_csSup (bddAbove_range_abs_prob_sub_cdf _
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)) ⟨c, rfl⟩) hsup

/-- Rearranged CLT inequality: `P{S_n ≤ t * σ * √n + n * μ} → Φ(t)`. -/
theorem tendsto_prob_sum_le_add_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) (hvar : 0 < Var[X 0; P]) (t : ℝ) :
    Tendsto (fun n : ℕ ↦
        P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤
          t * √Var[X 0; P] * √(n : ℝ) + (n : ℝ) * P[X 0]})
      atTop (𝓝 (cdf (gaussianReal 0 1) t)) := by
  have hlim := tendsto_prob_standardized_sum_le_gaussianReal hind hident hvar t
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hden : 0 < √Var[X 0; P] * √(n : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr hvar) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  congr 2
  ext ω
  simp only [div_le_iff₀ hden]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Algebraic identification of the standardized CLT argument for `∑_{i=0}^{d-1} z_i^q ≤ r^q` with
the argument of `normalApproxFormula d q r`. -/
theorem normalApproxFormula_eq_cdf_standardized {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q)
    (r : ℝ) :
    normalApproxFormula d q r =
      cdf (gaussianReal 0 1)
        ((r ^ q - (d : ℝ) * (q + 1)⁻¹) / (√(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2)) * √(d : ℝ))) := by
  have hq1 : (0 : ℝ) < q + 1 := by linarith
  have h2q1 : (0 : ℝ) < 2 * q + 1 := by linarith
  have hsqd : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  have hsqrt_v :
      √(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2)) = q / (√(2 * q + 1) * (q + 1)) := by
    rw [Real.sqrt_div (sq_nonneg q), Real.sqrt_mul h2q1.le, Real.sqrt_sq hq.le,
      Real.sqrt_sq hq1.le]
  rw [normalApproxFormula_def, hsqrt_v]
  congr 1
  field_simp [hq.ne', hq1.ne', h2q1.ne', hsqd]

/-- Uniform convergence over `t : ℝ` of `ℙ{∑_{i=0}^{d-1} z_i^q ≤ t}` to the normal approximation
under `unitInfiniteMeasure`. -/
theorem tendsto_sSup_abs_unitInfiniteMeasure_sum_rpow_sub_gaussianReal {q : ℝ} (hq : 0 < q) :
    Tendsto (fun d : ℕ ↦ sSup (Set.range fun t : ℝ ↦
        |unitInfiniteMeasure.real {z | ∑ i ∈ Finset.range d, (z i) ^ q ≤ t} -
          cdf (gaussianReal 0 1)
            ((t - (d : ℝ) / (q + 1)) / (√(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2)) * √(d : ℝ)))|))
      atTop (𝓝 0) := by
  have hlim := tendsto_sSup_abs_prob_sum_le_sub_gaussianReal
    (iIndepFun_rpow_unitInfiniteMeasure q)
    (fun i ↦ identDistrib_rpow_unitInfiniteMeasure i q)
    (by rw [variance_eval_rpow_unitInfiniteMeasure 0 hq]; positivity)
  simpa only [integral_eval_rpow_unitInfiniteMeasure 0 hq,
    variance_eval_rpow_unitInfiniteMeasure 0 hq, div_eq_mul_inv] using hlim

/-- Uniform convergence over `r ≥ 0` of `normalApproxFormula d q r` to `cubeBallFraction d q r`
as `d → ∞`. -/
theorem tendsto_sSup_abs_cubeBallFraction_sub_normalApproxFormula {q : ℝ} (hq : 0 < q) :
    Tendsto (fun d : ℕ ↦ sSup (Set.range fun r : Set.Ici (0 : ℝ) ↦
        |cubeBallFraction d q r - normalApproxFormula d q r|))
      atTop (𝓝 0) := by
  have hlim := tendsto_sSup_abs_unitInfiniteMeasure_sum_rpow_sub_gaussianReal hq
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦
    hx ▸ abs_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with d hd
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨r, rfl⟩
  dsimp only
  rw [cubeBallFraction_eq_unitInfiniteMeasure hq r.2,
    normalApproxFormula_eq_cdf_standardized hd hq r.1, div_eq_mul_inv]
  exact le_csSup (bddAbove_range_abs_prob_sub_cdf _
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)) ⟨(r.1) ^ q, rfl⟩

/-- Pointwise convergence of `|cubeBallFraction d q (r d) - normalApproxFormula d q (r d)| → 0`
for any nonnegative radius sequence `r : ℕ → ℝ`. -/
theorem tendsto_abs_cubeBallFraction_sub_normalApproxFormula {q : ℝ} (hq : 0 < q)
    (r : ℕ → ℝ) (hr : ∀ d : ℕ, 0 ≤ r d) :
    Tendsto (fun d : ℕ ↦ |cubeBallFraction d q (r d) - normalApproxFormula d q (r d)|)
      atTop (𝓝 0) := by
  have hlim := tendsto_sSup_abs_cubeBallFraction_sub_normalApproxFormula hq
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun d ↦ ?_) hlim
  refine le_csSup ⟨2, ?_⟩ ⟨⟨r d, hr d⟩, rfl⟩
  rintro _ ⟨s, rfl⟩
  calc |cubeBallFraction d q s.1 - normalApproxFormula d q s.1|
      ≤ |cubeBallFraction d q s.1| + |normalApproxFormula d q s.1| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add
        (by rw [abs_of_nonneg (cubeBallFraction_nonneg _ _ _)]; exact cubeBallFraction_le_one _ _ _)
        (by rw [abs_of_nonneg (normalApproxFormula_nonneg _ _ _)]
            exact normalApproxFormula_le_one _ _ _)
    _ = 2 := by norm_num

end Papers.arxiv_2312_05932
