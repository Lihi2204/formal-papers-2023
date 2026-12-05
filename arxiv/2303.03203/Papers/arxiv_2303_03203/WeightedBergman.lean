/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Béhani, "Linear dynamics of an
   operator associated to the Collatz map", arXiv:2303.03203, https://arxiv.org/abs/2303.03203v1,
   DOI: https://doi.org/10.1090/proc/16627. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import PaperLib.Analysis.Complex.WeightedHardy.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Weighted Bergman Spaces $\mathcal{B}_\omega^2$ and Quotient Spaces $\mathcal{X}_\omega$

Constructs the weighted Bergman Hilbert spaces $\mathcal{B}_\omega^2$ as
`Lp ℂ 2 (weightedCountMeasure ω)` on `ℕ`, proves their holomorphic realization `evalDisk` on
`Metric.ball (0 : ℂ) 1` for disk-analytic weights `IsDiskAnalyticWeight ω`, establishes the
isometric equivalence `weightedBergmanEquivWeightedHardy` with `Complex.WeightedHardySpace`,
constructs the topological linear isomorphism `bergmanToDiskBergman` between
`WeightedBergmanSpace bergmanWeight` ($\omega_0(n) = (n + 1)/\pi$) and
`Complex.DiskBergmanSpace 2`, and builds the quotient Hilbert space
$\mathcal{X}_\omega = \mathcal{B}_\omega^2 / \mathcal{H}_0$ modulo
$\mathcal{H}_0 = \mathrm{span}\{1, z, z^2\}$ together with its isomorphism to
`Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace`.

## Main declarations

All declarations lie in `namespace Papers.arxiv_2303_03203`:

* `bergmanWeight`, `weightedCountMeasure`, `ae_eq_iff_eq_weightedCountMeasure`,
  `lintegral_weightedCountMeasure`, `integral_weightedCountMeasure`,
  `memLp_two_weightedCountMeasure_iff`:
  weight $\omega_0(n) = (n + 1)/\pi$ and weighted counting measure on `ℕ`.
* `WeightedBergmanSpace`, `nontrivial_weightedBergmanSpace`, `WeightedBergmanSpace.coeff`,
  `WeightedBergmanSpace.coeffCLM`, `WeightedBergmanSpace.ofSeq`,
  `WeightedBergmanSpace.norm_sq_eq_tsum`, `WeightedBergmanSpace.inner_eq_tsum`,
  `WeightedBergmanSpace.monomial`, `WeightedBergmanSpace.dense_span_monomial`:
  weighted Bergman Hilbert space $\mathcal{B}_\omega^2$ and its API.
* `IsDiskAnalyticWeight`, `isDiskAnalyticWeight_bergmanWeight`,
  `isDiskAnalyticWeight_iff_isDiscWeight`, `not_isDiskAnalyticWeight_four_pow`,
  `weightedBergmanEquivWeightedHardy`, `weightedBergmanEquivWeightedHardy_monomial`,
  `WeightedBergmanSpace.evalDisk`, `WeightedBergmanSpace.evalDisk_monomial`,
  `WeightedBergmanSpace.differentiableOn_evalDisk`, `WeightedBergmanSpace.taylorCoeff_evalDisk`,
  `WeightedBergmanSpace.evalDisk_injective`,
  `WeightedBergmanSpace.evalDisk_ofSeq_eq_of_differentiableOn`, `bergmanToDiskBergman`,
  `norm_bergmanToDiskBergman`, `norm_sq_eq_setIntegral_ball`:
  holomorphic realization on the open unit disc and equivalences with `Complex.WeightedHardySpace`
  and `Complex.DiskBergmanSpace 2`.
* `lowDegreeSubspace`, `WeightedBergmanQuotient`, `nontrivial_weightedBergmanQuotient`,
  `quotientEquivOrthogonal`, `quotCoeff`, `quotCoeffCLM`, `quotOfSeq`, `quotMonomial`,
  `quot_norm_sq_eq_tsum`, `quot_inner_eq_tsum`, `quot_ext_coeff`, `dense_span_quotMonomial`,
  `weightedHardyLowDegreeSubspace`, `weightedBergmanQuotEquivWeightedHardyQuot`,
  `diskLowDegreeSubspace`, `bergmanQuotEquivDiskBergmanQuot`:
  quotient Hilbert space $\mathcal{X}_\omega$ and isomorphisms with the `WeightedHardySpace` and
  `DiskBergmanSpace 2` quotients.

## Source correspondence

* `main.tex` (`arXiv:2303.03203`, Section 1, lines 193--245):
  - Classical Bergman space $\mathcal{B}^2$ and $\omega_0(n) = (n + 1)/\pi$:
    `bergmanWeight`, `bergmanToDiskBergman`, `norm_sq_eq_setIntegral_ball`.
  - Weighted Bergman space $\mathcal{B}_\omega^2$: `WeightedBergmanSpace`,
    `WeightedBergmanSpace.evalDisk`, `WeightedBergmanSpace.norm_sq_eq_tsum`.
  - Quotient space $\mathcal{X}_\omega = \mathcal{B}_\omega^2 / \mathcal{H}_0$:
    `lowDegreeSubspace`, `WeightedBergmanQuotient`, `bergmanQuotEquivDiskBergmanQuot`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2303_03203

/-! ### Classical Bergman Weight and Weighted Counting Measure -/

section WeightAndMeasure

/-- The classical Bergman space weight $\omega_0(n) = (n + 1) / \pi$. -/
def bergmanWeight (n : ℕ) : ℝ := ((n : ℝ) + 1) / Real.pi
theorem bergmanWeight_def (n : ℕ) : bergmanWeight n = ((n : ℝ) + 1) / Real.pi := by rfl

/-- The classical Bergman weight is strictly positive at every index `n`. -/
theorem bergmanWeight_pos (n : ℕ) : 0 < bergmanWeight n := by rw [bergmanWeight_def]; positivity

/-- Lower bound `1 / π ≤ bergmanWeight n` for every `n : ℕ`. -/
theorem bergmanWeight_ge (n : ℕ) : 1 / Real.pi ≤ bergmanWeight n := by
  rw [bergmanWeight_def]
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) Real.pi_pos.le

/-- The weighted counting measure on `ℕ` assigning mass `(ω n)⁻¹` (in `ℝ≥0∞`) to `{n}`. -/
def weightedCountMeasure (ω : ℕ → ℝ) : Measure ℕ :=
  Measure.count.withDensity (fun n ↦ ENNReal.ofReal (ω n)⁻¹)
theorem weightedCountMeasure_def (ω : ℕ → ℝ) :
    weightedCountMeasure ω = Measure.count.withDensity (fun n ↦ ENNReal.ofReal (ω n)⁻¹) := by rfl

/-- `weightedCountMeasure ω` is σ-finite for every weight `ω : ℕ → ℝ`. -/
instance instSigmaFiniteWeightedCountMeasure (ω : ℕ → ℝ) :
    SigmaFinite (weightedCountMeasure ω) := by rw [weightedCountMeasure_def]; infer_instance

@[simp, grind =] theorem weightedCountMeasure_singleton (ω : ℕ → ℝ) (n : ℕ) :
    weightedCountMeasure ω {n} = ENNReal.ofReal (ω n)⁻¹ := by
  rw [weightedCountMeasure_def, withDensity_apply _ (MeasurableSet.singleton n),
    lintegral_singleton, Measure.count_singleton, mul_one]

/-- The real measure of `{n}` under `weightedCountMeasure ω` for `0 < ω n`. -/
theorem weightedCountMeasure_real_singleton {ω : ℕ → ℝ} {n : ℕ} (hωn : 0 < ω n) :
    (weightedCountMeasure ω).real {n} = (ω n)⁻¹ := by
  rw [Measure.real, weightedCountMeasure_singleton, ENNReal.toReal_ofReal (inv_pos.mpr hωn).le]

/-- For `0 < ω`, a.e. equality under `weightedCountMeasure ω` equals pointwise equality on `ℕ`. -/
theorem ae_eq_iff_eq_weightedCountMeasure {α : Type*} {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    {f g : ℕ → α} : f =ᵐ[weightedCountMeasure ω] g ↔ f = g := by
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h ↦ h ▸ EventuallyEq.rfl⟩
  by_contra hne
  have hle : weightedCountMeasure ω {n} ≤ weightedCountMeasure ω {k : ℕ | f k ≠ g k} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [weightedCountMeasure_singleton, ae_iff.mp h, nonpos_iff_eq_zero] at hle
  exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hω n))).ne' hle

/-- Lebesgue integration against `weightedCountMeasure ω` is the weighted `tsum`. -/
theorem lintegral_weightedCountMeasure (ω : ℕ → ℝ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂weightedCountMeasure ω = ∑' n : ℕ, ENNReal.ofReal (ω n)⁻¹ * f n := by
  rw [weightedCountMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (Measurable.of_discrete) (Measurable.of_discrete),
    lintegral_count]; rfl

/-- Bochner integration against `weightedCountMeasure ω` equals `∑' n, (ω n)⁻¹ • f n`. -/
theorem integral_weightedCountMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) {f : ℕ → E}
    (hf : Integrable f (weightedCountMeasure ω)) :
    ∫ n, f n ∂weightedCountMeasure ω = ∑' n : ℕ, (ω n)⁻¹ • f n := by
  rw [integral_countable hf]
  exact tsum_congr fun n ↦ by rw [weightedCountMeasure_real_singleton (hω n)]

/-- Integrability against `weightedCountMeasure ω` (`0 < ω`) iff `Summable (‖f n‖ / ω n)`. -/
theorem integrable_weightedCountMeasure_iff {E : Type*} [NormedAddCommGroup E] {ω : ℕ → ℝ}
    (hω : ∀ n, 0 < ω n) {f : ℕ → E} :
    Integrable f (weightedCountMeasure ω) ↔ Summable fun n : ℕ ↦ ‖f n‖ / ω n := by
  have hsm : AEStronglyMeasurable f (weightedCountMeasure ω) :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  let g : ℕ → NNReal := fun n ↦ ⟨‖f n‖ / ω n, div_nonneg (norm_nonneg _) (hω n).le⟩
  rw [Integrable, hasFiniteIntegral_iff_eNorm, lintegral_weightedCountMeasure]
  have hterm : (fun n : ℕ ↦ ENNReal.ofReal (ω n)⁻¹ * ‖f n‖ₑ) = fun n : ℕ ↦ (g n : ℝ≥0∞) := by
    funext n
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (inv_pos.mpr (hω n)).le, ← div_eq_inv_mul,
      ENNReal.ofReal_eq_coe_nnreal (div_nonneg (norm_nonneg _) (hω n).le)]; rfl
  rw [hterm, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsm, h⟩⟩

/-- `MemLp c 2 (weightedCountMeasure ω)` (`0 < ω`) iff `Summable (‖c n‖ ^ 2 / ω n)`. -/
theorem memLp_two_weightedCountMeasure_iff {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) {c : ℕ → ℂ} :
    MemLp c 2 (weightedCountMeasure ω) ↔ Summable fun n : ℕ ↦ ‖c n‖ ^ 2 / ω n := by
  have hsm : AEStronglyMeasurable c (weightedCountMeasure ω) :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hsm (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, integrable_weightedCountMeasure_iff hω,
    Real.norm_of_nonneg (sq_nonneg _)]

end WeightAndMeasure

/-! ### Weighted Bergman Hilbert Space $\mathcal{B}_\omega^2$ -/

/-- Weighted Bergman Hilbert space $\mathcal{B}_\omega^2$ as `Lp ℂ 2 (weightedCountMeasure ω)`. -/
abbrev WeightedBergmanSpace (ω : ℕ → ℝ) := MeasureTheory.Lp ℂ 2 (weightedCountMeasure ω)

namespace WeightedBergmanSpace

section BasicAPI

variable {ω : ℕ → ℝ}

/-- `WeightedBergmanSpace ω` is second-countable. -/
instance instSecondCountableTopology (ω : ℕ → ℝ) :
    SecondCountableTopology (WeightedBergmanSpace ω) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  exact MeasureTheory.Lp.SecondCountableTopology

/-- The `n`-th Taylor coefficient of `f : WeightedBergmanSpace ω`, evaluated on `ℕ`. -/
def coeff (ω : ℕ → ℝ) (f : WeightedBergmanSpace ω) (n : ℕ) : ℂ := (f : ℕ → ℂ) n
theorem coeff_def (ω : ℕ → ℝ) (f : WeightedBergmanSpace ω) (n : ℕ) :
    coeff ω f n = (f : ℕ → ℂ) n := by rfl
@[simp, grind =] theorem coeff_zero (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (n : ℕ) :
    coeff ω (0 : WeightedBergmanSpace ω) n = 0 :=
  congrFun ((ae_eq_iff_eq_weightedCountMeasure hω).mp
    (Lp.coeFn_zero ℂ 2 (weightedCountMeasure ω))) n
@[simp, grind =] theorem coeff_add (hω : ∀ n, 0 < ω n) (f g : WeightedBergmanSpace ω) (n : ℕ) :
    coeff ω (f + g) n = coeff ω f n + coeff ω g n :=
  congrFun ((ae_eq_iff_eq_weightedCountMeasure hω).mp (Lp.coeFn_add f g)) n
@[simp, grind =] theorem coeff_neg (hω : ∀ n, 0 < ω n) (f : WeightedBergmanSpace ω) (n : ℕ) :
    coeff ω (-f) n = -coeff ω f n :=
  congrFun ((ae_eq_iff_eq_weightedCountMeasure hω).mp (Lp.coeFn_neg f)) n
@[simp, grind =] theorem coeff_sub (hω : ∀ n, 0 < ω n) (f g : WeightedBergmanSpace ω) (n : ℕ) :
    coeff ω (f - g) n = coeff ω f n - coeff ω g n :=
  congrFun ((ae_eq_iff_eq_weightedCountMeasure hω).mp (Lp.coeFn_sub f g)) n
@[simp, grind =] theorem coeff_smul (hω : ∀ n, 0 < ω n) (c : ℂ) (f : WeightedBergmanSpace ω)
    (n : ℕ) : coeff ω (c • f) n = c * coeff ω f n :=
  congrFun ((ae_eq_iff_eq_weightedCountMeasure hω).mp (Lp.coeFn_smul c f)) n

/-- Two elements of `WeightedBergmanSpace ω` (`0 < ω`) with equal coefficients are equal. -/
theorem ext_coeff (hω : ∀ n, 0 < ω n) {f g : WeightedBergmanSpace ω}
    (h : ∀ n : ℕ, coeff ω f n = coeff ω g n) : f = g :=
  Lp.ext ((ae_eq_iff_eq_weightedCountMeasure hω).mpr (funext h))

/-- Construct an element of `WeightedBergmanSpace ω` from a weighted square-summable sequence. -/
def ofSeq (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (c : ℕ → ℂ)
    (hc : Summable fun n ↦ ‖c n‖ ^ 2 / ω n) : WeightedBergmanSpace ω :=
  ((memLp_two_weightedCountMeasure_iff hω).mpr hc).toLp c
theorem ofSeq_def (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (c : ℕ → ℂ)
    (hc : Summable fun n ↦ ‖c n‖ ^ 2 / ω n) :
    ofSeq ω hω c hc = ((memLp_two_weightedCountMeasure_iff hω).mpr hc).toLp c := by rfl
@[simp, grind =] theorem coeff_ofSeq (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (c : ℕ → ℂ)
    (hc : Summable fun n ↦ ‖c n‖ ^ 2 / ω n) (n : ℕ) : coeff ω (ofSeq ω hω c hc) n = c n :=
  congrFun ((ae_eq_iff_eq_weightedCountMeasure hω).mp
    (MemLp.coeFn_toLp ((memLp_two_weightedCountMeasure_iff hω).mpr hc))) n

/-- For every `f : WeightedBergmanSpace ω`, `∑' n, ‖coeff ω f n‖ ^ 2 / ω n` converges. -/
theorem summable_norm_sq_div (hω : ∀ n, 0 < ω n) (f : WeightedBergmanSpace ω) :
    Summable fun n : ℕ ↦ ‖coeff ω f n‖ ^ 2 / ω n :=
  (memLp_two_weightedCountMeasure_iff hω).mp (Lp.memLp f)

/-- Squared norm formula `‖f‖ ^ 2 = ∑' n, ‖coeff ω f n‖ ^ 2 / ω n`. -/
theorem norm_sq_eq_tsum (hω : ∀ n, 0 < ω n) (f : WeightedBergmanSpace ω) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖coeff ω f n‖ ^ 2 / ω n := by
  have hint : Integrable (fun n : ℕ ↦ ‖coeff ω f n‖ ^ 2) (weightedCountMeasure ω) := by
    rw [integrable_weightedCountMeasure_iff hω]
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using summable_norm_sq_div hω f
  have hnorm : ‖f‖ ^ 2 = ∫ n, ‖coeff ω f n‖ ^ 2 ∂weightedCountMeasure ω := by
    rw [Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg,
      inv_mul_cancel₀ two_ne_zero, Real.rpow_one,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun n ↦ by
      rw [coeff_def, ← ofReal_norm, ← Real.rpow_two,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
  rw [hnorm, integral_weightedCountMeasure hω hint]
  exact tsum_congr fun n ↦ by rw [smul_eq_mul, div_eq_inv_mul]

/-- Pointwise coefficient bound `‖coeff ω f n‖ ≤ Real.sqrt (ω n) * ‖f‖`. -/
theorem norm_coeff_le (hω : ∀ n, 0 < ω n) (f : WeightedBergmanSpace ω) (n : ℕ) :
    ‖coeff ω f n‖ ≤ Real.sqrt (ω n) * ‖f‖ := by
  have hsq : ‖coeff ω f n‖ ^ 2 / ω n ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_eq_tsum hω f]
    exact (summable_norm_sq_div hω f).le_tsum n (fun k _ ↦ div_nonneg (sq_nonneg _) (hω k).le)
  have hmul : ‖coeff ω f n‖ ^ 2 ≤ (Real.sqrt (ω n) * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hω n).le]
    exact ((div_le_iff₀ (hω n)).mp hsq).trans_eq (mul_comm _ _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hmul

/-- Bounded `n`-th Taylor coefficient functional `f ↦ coeff ω f n`. -/
def coeffCLM (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (n : ℕ) : WeightedBergmanSpace ω →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ coeff ω f n
      map_add' := fun f g ↦ coeff_add hω f g n
      map_smul' := fun c f ↦ coeff_smul hω c f n }
    (Real.sqrt (ω n)) (fun f ↦ norm_coeff_le hω f n)
@[simp, grind =] theorem coeffCLM_apply (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (n : ℕ)
    (f : WeightedBergmanSpace ω) : coeffCLM ω hω n f = coeff ω f n := by rfl

/-- Summability of `n ↦ star (coeff ω f n) * coeff ω g n / (ω n : ℂ)`. -/
theorem summable_inner_term (hω : ∀ n, 0 < ω n) (f g : WeightedBergmanSpace ω) :
    Summable fun n : ℕ ↦ star (coeff ω f n) * coeff ω g n / (ω n : ℂ) := by
  refine Summable.of_norm ?_
  refine (((summable_norm_sq_div hω f).add (summable_norm_sq_div hω g)).div_const 2).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_star, Complex.norm_of_nonneg (hω n).le]
  have hωpos : 0 < ω n := hω n
  have h2ab : 2 * (‖coeff ω f n‖ * ‖coeff ω g n‖) ≤ ‖coeff ω f n‖ ^ 2 + ‖coeff ω g n‖ ^ 2 := by
    nlinarith [sq_nonneg (‖coeff ω f n‖ - ‖coeff ω g n‖)]
  calc ‖coeff ω f n‖ * ‖coeff ω g n‖ / ω n
      = 2 * (‖coeff ω f n‖ * ‖coeff ω g n‖) / (2 * ω n) := by field_simp [hωpos.ne']
    _ ≤ (‖coeff ω f n‖ ^ 2 + ‖coeff ω g n‖ ^ 2) / (2 * ω n) :=
        div_le_div_of_nonneg_right h2ab (by positivity)
    _ = (‖coeff ω f n‖ ^ 2 / ω n + ‖coeff ω g n‖ ^ 2 / ω n) / 2 := by field_simp [hωpos.ne']

/-- Inner product formula `inner ℂ f g = ∑' n, star (coeff ω f n) * coeff ω g n / (ω n : ℂ)`. -/
theorem inner_eq_tsum (hω : ∀ n, 0 < ω n) (f g : WeightedBergmanSpace ω) :
    inner ℂ f g = ∑' n : ℕ, star (coeff ω f n) * coeff ω g n / (ω n : ℂ) := by
  rw [L2.inner_def, integral_weightedCountMeasure hω (L2.integrable_inner f g)]
  exact tsum_congr fun n ↦ by
    rw [Complex.real_smul, RCLike.inner_apply, Complex.ofReal_inv, coeff_def, coeff_def,
      Complex.star_def, div_eq_inv_mul, mul_comm (g n)]

/-- The `n`-th monomial basis element $z^n$ in `WeightedBergmanSpace ω`. -/
def monomial (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (n : ℕ) : WeightedBergmanSpace ω :=
  ofSeq ω hω (fun k ↦ if k = n then 1 else 0) <|
    summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by simp [Finset.notMem_singleton.mp hk]
theorem monomial_def (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (n : ℕ) :
    monomial ω hω n = ofSeq ω hω (fun k ↦ if k = n then 1 else 0)
      (summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by simp [Finset.notMem_singleton.mp hk]) :=
  by rfl
@[simp, grind =] theorem coeff_monomial (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (n k : ℕ) :
    coeff ω (monomial ω hω n) k = if k = n then 1 else 0 := coeff_ofSeq ω hω _ _ k

/-- Squared norm of a monomial: `‖monomial ω hω n‖ ^ 2 = (ω n)⁻¹`. -/
theorem norm_monomial_sq (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (n : ℕ) :
    ‖monomial ω hω n‖ ^ 2 = (ω n)⁻¹ := by
  rw [norm_sq_eq_tsum hω, tsum_eq_single n]
  · simp [div_eq_inv_mul]
  · intro k hk; simp [hk]

/-- `inner ℂ (monomial ω hω n) f = coeff ω f n / (ω n : ℂ)`. -/
theorem inner_monomial_left (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (n : ℕ)
    (f : WeightedBergmanSpace ω) : inner ℂ (monomial ω hω n) f = coeff ω f n / (ω n : ℂ) := by
  rw [inner_eq_tsum hω, tsum_eq_single n] <;> simp_all

/-- `inner ℂ f (monomial ω hω n) = star (coeff ω f n) / (ω n : ℂ)`. -/
theorem inner_monomial_right (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (f : WeightedBergmanSpace ω)
    (n : ℕ) : inner ℂ f (monomial ω hω n) = star (coeff ω f n) / (ω n : ℂ) := by
  rw [inner_eq_tsum hω, tsum_eq_single n] <;> simp_all

private lemma coeff_range_sum_monomial (hω : ∀ n, 0 < ω n) (N : ℕ) (c : ℕ → ℂ) (k : ℕ) :
    coeff ω (∑ n ∈ Finset.range N, c n • monomial ω hω n) k = if k < N then c k else 0 := by
  have hsum : ∀ s : Finset ℕ, coeff ω (∑ n ∈ s, c n • monomial ω hω n) k =
      ∑ n ∈ s, c n * (if k = n then 1 else 0) := by
    classical
    intro s; induction s using Finset.induction with
    | empty => simp [coeff_zero ω hω]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add hω, coeff_smul hω,
        coeff_monomial, ih]
  rw [hsum]; split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro n _ hnk; simp [Ne.symm hnk]
    · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
  · exact Finset.sum_eq_zero fun n hn ↦ by
      simp [show k ≠ n from fun h ↦ hk (h ▸ Finset.mem_range.mp hn)]

/-- Partial Taylor sums converge to `f` in `WeightedBergmanSpace ω`. -/
theorem tendsto_partialSum_monomial (hω : ∀ n, 0 < ω n) (f : WeightedBergmanSpace ω) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coeff ω f n • monomial ω hω n) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_sum_nat_add fun n : ℕ ↦ ‖coeff ω f n‖ ^ 2 / ω n)
    (ε ^ 2) (sq_pos_of_pos hε)] with N hN
  rw [dist_eq_norm, norm_sub_rev]
  have hsq : ‖f - ∑ n ∈ Finset.range N, coeff ω f n • monomial ω hω n‖ ^ 2 =
      ∑' k : ℕ, ‖coeff ω f (k + N)‖ ^ 2 / ω (k + N) := by
    rw [norm_sq_eq_tsum hω]
    have hcoeff : ∀ k : ℕ, coeff ω (f - ∑ n ∈ Finset.range N, coeff ω f n • monomial ω hω n) k =
        if k < N then 0 else coeff ω f k := fun k ↦ by
      rw [coeff_sub hω, coeff_range_sum_monomial hω]; split_ifs <;> simp
    simp_rw [hcoeff]
    have hsumm : Summable fun k : ℕ ↦ ‖if k < N then (0 : ℂ) else coeff ω f k‖ ^ 2 / ω k :=
      (summable_norm_sq_div hω f).of_nonneg_of_le (fun _ ↦ div_nonneg (sq_nonneg _) (hω _).le)
        fun k ↦ by split_ifs <;> simp [div_nonneg (sq_nonneg _) (hω _).le]
    rw [← hsumm.sum_add_tsum_nat_add N,
      Finset.sum_eq_zero (fun k hk ↦ by simp [Finset.mem_range.mp hk]), zero_add]
    exact tsum_congr fun k ↦ by simp [show ¬ (k + N < N) by omega]
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (tsum_nonneg fun k ↦ div_nonneg (sq_nonneg _) (hω _).le)] at hN
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hsq.trans_lt hN)

/-- The `ℂ`-linear span of monomials is dense in `WeightedBergmanSpace ω`. -/
theorem dense_span_monomial (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) :
    Dense (Submodule.span ℂ (Set.range (monomial ω hω)) : Set (WeightedBergmanSpace ω)) := by
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp (tendsto_partialSum_monomial hω f) ε hε).exists
  exact ⟨∑ n ∈ Finset.range N, coeff ω f n • monomial ω hω n, hN,
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)⟩

end BasicAPI
end WeightedBergmanSpace

/-- `WeightedBergmanSpace ω` is nontrivial whenever `0 < ω n` for all `n`. -/
theorem nontrivial_weightedBergmanSpace (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) :
    Nontrivial (WeightedBergmanSpace ω) :=
  ⟨⟨WeightedBergmanSpace.monomial ω hω 0, 0, fun h ↦ by
    have h0 := congrArg (fun f ↦ WeightedBergmanSpace.coeff ω f 0) h
    simp [WeightedBergmanSpace.coeff_zero ω hω] at h0⟩⟩

/-! ### Holomorphic Realization on the Open Unit Disc -/

section DiskAnalytic

/-- A weight `ω : ℕ → ℝ` is disk-analytic if `∑' n, ω n * r ^ (2 * n)` converges on `(0, 1)`. -/
def IsDiskAnalyticWeight (ω : ℕ → ℝ) : Prop :=
  ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable fun n : ℕ ↦ ω n * r ^ (2 * n)
theorem isDiskAnalyticWeight_def (ω : ℕ → ℝ) :
    IsDiskAnalyticWeight ω ↔ ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable fun n : ℕ ↦ ω n * r ^ (2 * n) :=
  Iff.rfl

/-- The classical Bergman weight `bergmanWeight` is disk-analytic. -/
theorem isDiskAnalyticWeight_bergmanWeight : IsDiskAnalyticWeight bergmanWeight := by
  intro r ⟨_, hr1⟩
  have hr2 : 0 ≤ r ^ 2 ∧ r ^ 2 < 1 := ⟨sq_nonneg r, by nlinarith⟩
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) * (r ^ 2) ^ n := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (r := r ^ 2) 1
      (by rw [Real.norm_of_nonneg hr2.1]; exact hr2.2)
  refine ((h1.add (summable_geometric_of_lt_one hr2.1 hr2.2)).mul_left Real.pi⁻¹).congr fun n ↦ ?_
  rw [bergmanWeight_def, ← pow_mul]; ring

/-- `IsDiskAnalyticWeight ω` holds iff `n ↦ (ω n)⁻¹` is a `Complex.IsDiscWeight`. -/
theorem isDiskAnalyticWeight_iff_isDiscWeight {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) :
    IsDiskAnalyticWeight ω ↔ Complex.IsDiscWeight (fun n ↦ (ω n)⁻¹) := by
  have hinv : ∀ n : ℕ, 0 < (ω n)⁻¹ := fun n ↦ inv_pos.mpr (hω n)
  rw [isDiskAnalyticWeight_def, Complex.isDiscWeight_iff_summable_pow_two_mul_div hinv]
  constructor
  · intro hA r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
      simp [zero_pow (by omega : 2 * n ≠ 0)]
    · exact (hA r ⟨hr0, hr.2⟩).congr fun n ↦ by rw [div_inv_eq_mul, mul_comm]
  · intro hD r hr
    exact (hD r ⟨hr.1.le, hr.2⟩).congr fun n ↦ by rw [div_inv_eq_mul, mul_comm]

/-- Rapidly growing weights such as `n ↦ 4 ^ n` fail `IsDiskAnalyticWeight`. -/
theorem not_isDiskAnalyticWeight_four_pow : ¬ IsDiskAnalyticWeight (fun n : ℕ ↦ (4 : ℝ) ^ n) := by
  intro hA
  have hhalf := hA (1 / 2) ⟨by norm_num, by norm_num⟩
  have h1 : (fun n : ℕ ↦ (4 : ℝ) ^ n * (1 / 2 : ℝ) ^ (2 * n)) = fun _ : ℕ ↦ (1 : ℝ) := by
    funext n
    rw [pow_mul, ← mul_pow]
    norm_num
  rw [h1, summable_const_iff] at hhalf
  norm_num at hhalf

namespace WeightedBergmanSpace

/-- Power-series evaluation `z ↦ ∑' n, coeff ω f n * z ^ n` of `f : WeightedBergmanSpace ω`. -/
def evalDisk (ω : ℕ → ℝ) (f : WeightedBergmanSpace ω) (z : ℂ) : ℂ :=
  ∑' n : ℕ, coeff ω f n * z ^ n
theorem evalDisk_def (ω : ℕ → ℝ) (f : WeightedBergmanSpace ω) (z : ℂ) :
    evalDisk ω f z = ∑' n : ℕ, coeff ω f n * z ^ n := by rfl

/-- Evaluating `monomial ω hω n` via `evalDisk` yields `z ^ n`. -/
theorem evalDisk_monomial (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (n : ℕ) (z : ℂ) :
    evalDisk ω (monomial ω hω n) z = z ^ n := by
  rw [evalDisk_def, tsum_eq_single n]
  · simp
  · intro k hk; simp [hk]

/-- For disk-analytic `ω > 0`, `n ↦ ‖coeff ω f n * z ^ n‖` is summable on `Metric.ball 0 1`. -/
theorem summable_norm_evalDisk {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hA : IsDiskAnalyticWeight ω)
    (f : WeightedBergmanSpace ω) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ ‖coeff ω f n * z ^ n‖ := by
  by_cases hz0 : z = 0
  · subst hz0; exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [zero_pow (Finset.notMem_singleton.mp hn)]
  · have hdom := ((summable_norm_sq_div hω f).add
      (hA ‖z‖ ⟨norm_pos_iff.mpr hz0, mem_ball_zero_iff.mp hz⟩)).div_const 2
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    have hωpos : 0 < ω n := hω n
    have hspos : Real.sqrt (ω n) ≠ 0 := (Real.sqrt_pos.mpr hωpos).ne'
    have hsq := sq_nonneg (‖coeff ω f n‖ / Real.sqrt (ω n) - Real.sqrt (ω n) * ‖z‖ ^ n)
    have h1 : (‖coeff ω f n‖ / Real.sqrt (ω n)) ^ 2 = ‖coeff ω f n‖ ^ 2 / ω n := by
      rw [div_pow, Real.sq_sqrt hωpos.le]
    have h2 : (Real.sqrt (ω n) * ‖z‖ ^ n) ^ 2 = ω n * ‖z‖ ^ (2 * n) := by
      rw [mul_pow, Real.sq_sqrt hωpos.le, ← pow_mul, mul_comm n 2]
    have h3 : (‖coeff ω f n‖ / Real.sqrt (ω n)) * (Real.sqrt (ω n) * ‖z‖ ^ n) =
        ‖coeff ω f n‖ * ‖z‖ ^ n := by field_simp [hspos]
    linarith [sub_sq (‖coeff ω f n‖ / Real.sqrt (ω n)) (Real.sqrt (ω n) * ‖z‖ ^ n)]

/-- For disk-analytic `ω > 0`, `n ↦ coeff ω f n * z ^ n` is summable on `Metric.ball 0 1`. -/
theorem summable_evalDisk {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hA : IsDiskAnalyticWeight ω)
    (f : WeightedBergmanSpace ω) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ coeff ω f n * z ^ n := (summable_norm_evalDisk hω hA f hz).of_norm

/-- For disk-analytic `ω > 0`, `n ↦ coeff ω f n * z ^ n` has sum `evalDisk ω f z`. -/
theorem hasSum_evalDisk {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hA : IsDiskAnalyticWeight ω)
    (f : WeightedBergmanSpace ω) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ coeff ω f n * z ^ n) (evalDisk ω f z) :=
  (summable_evalDisk hω hA f hz).hasSum

/-- Formal power series of `evalDisk ω f` at `0` on `Metric.eball 0 1`. -/
theorem hasFPowerSeriesOnBall_evalDisk {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hA : IsDiskAnalyticWeight ω) (f : WeightedBergmanSpace ω) :
    HasFPowerSeriesOnBall (evalDisk ω f) (FormalMultilinearSeries.ofScalars ℂ (coeff ω f)) 0 1 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (coeff ω f)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine le_of_forall_lt fun r hr ↦ ?_
    lift r to NNReal using (hr.trans_le le_top).ne
    have hr_lt : (r : ℝ) < 1 := by exact_mod_cast hr
    let s : NNReal := ⟨((r : ℝ) + 1) / 2, by linarith [r.coe_nonneg]⟩
    have hrs : r < s := by change (r : ℝ) < ((r : ℝ) + 1) / 2; linarith
    have hs_ball : ((s : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg s.coe_nonneg]
      change ((r : ℝ) + 1) / 2 < 1; linarith
    have hsum : Summable fun n : ℕ ↦ ‖p n‖ * (s : ℝ) ^ n :=
      (summable_norm_evalDisk hω hA f hs_ball).congr fun n ↦ by
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg s.coe_nonneg]; simp [p]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hrs) (p.le_radius_of_summable hsum)
  have hp := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).mono zero_lt_one hrad
  refine hp.congr fun z _ ↦ ?_
  change p.sum z = evalDisk ω f z
  rw [evalDisk_def]; exact tsum_congr fun n ↦ by simp [p, mul_comm]

/-- For disk-analytic `ω > 0`, `evalDisk ω f` is holomorphic on `Metric.ball 0 1`. -/
theorem differentiableOn_evalDisk {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hA : IsDiskAnalyticWeight ω)
    (f : WeightedBergmanSpace ω) :
    DifferentiableOn ℂ (evalDisk ω f) (Metric.ball (0 : ℂ) 1) := by
  have heq : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext z; rw [Metric.mem_eball, Metric.mem_ball, edist_dist, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  rw [← heq]; exact (hasFPowerSeriesOnBall_evalDisk hω hA f).analyticOnNhd.differentiableOn

/-- Recovering `coeff ω f n` from the `n`-th Taylor coefficient of `evalDisk ω f` at `0`. -/
theorem taylorCoeff_evalDisk {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hA : IsDiskAnalyticWeight ω)
    (f : WeightedBergmanSpace ω) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (evalDisk ω f) 0 = coeff ω f n := by
  have hfact := (hasFPowerSeriesOnBall_evalDisk hω hA f).factorial_smul (n := n) (1 : ℂ)
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_pow, one_mul, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul,
    nsmul_eq_mul] at hfact
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hfact]
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hfac]

/-- Two elements of `WeightedBergmanSpace ω` (`0 < ω`, disk-analytic) whose `evalDisk`
realizations agree on `Metric.ball (0 : ℂ) 1` are equal. -/
theorem evalDisk_injective {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hA : IsDiskAnalyticWeight ω)
    {f g : WeightedBergmanSpace ω}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, evalDisk ω f z = evalDisk ω g z) : f = g := by
  have heq : evalDisk ω f =ᶠ[𝓝 (0 : ℂ)] evalDisk ω g :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) h
  refine ext_coeff hω fun n ↦ ?_
  rw [← taylorCoeff_evalDisk hω hA f n, ← taylorCoeff_evalDisk hω hA g n,
    (heq.iteratedDeriv n).eq_of_nhds]

/-- For a holomorphic function `F` on `Metric.ball (0 : ℂ) 1` with square-summable Taylor
coefficients against `1 / ω`, `evalDisk ω (ofSeq ...)` recovers `F` on `Metric.ball (0 : ℂ) 1`. -/
theorem evalDisk_ofSeq_eq_of_differentiableOn {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (hc : Summable fun n : ℕ ↦ ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F 0‖ ^ 2 / ω n)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalDisk ω (ofSeq ω hω (fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n F 0) hc) z = F z := by
  rw [evalDisk_def]
  simp_rw [coeff_ofSeq]
  simpa using Complex.taylorSeries_eq_on_ball' (c := 0) (r := 1) hz hF

end WeightedBergmanSpace

/-- Canonical linear isometric equivalence between `WeightedBergmanSpace ω` and
`Complex.WeightedHardySpace (fun n ↦ (ω n)⁻¹)`. -/
def weightedBergmanEquivWeightedHardy {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    [Complex.IsDiscWeight (fun n ↦ (ω n)⁻¹)] :
    WeightedBergmanSpace ω ≃ₗᵢ[ℂ] Complex.WeightedHardySpace (fun n ↦ (ω n)⁻¹) where
  toFun f := Complex.WeightedHardySpace.ofCoeff (WeightedBergmanSpace.coeff ω f)
    ((WeightedBergmanSpace.summable_norm_sq_div hω f).congr fun n ↦ div_eq_mul_inv _ _)
  map_add' f g := Complex.WeightedHardySpace.ext_coeff fun n ↦ by
    simp [WeightedBergmanSpace.coeff_add hω]
  map_smul' c f := Complex.WeightedHardySpace.ext_coeff fun n ↦ by
    simp [WeightedBergmanSpace.coeff_smul hω]
  invFun g := WeightedBergmanSpace.ofSeq ω hω g.coeff
    (g.summable_norm_sq_mul.congr fun n ↦ (div_eq_mul_inv _ _).symm)
  left_inv f := WeightedBergmanSpace.ext_coeff hω fun n ↦ by simp
  right_inv g := Complex.WeightedHardySpace.ext_coeff fun n ↦ by simp
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.WeightedHardySpace.norm_sq_eq_tsum,
      WeightedBergmanSpace.norm_sq_eq_tsum hω]
    exact tsum_congr fun n ↦ by simp [div_eq_mul_inv]

@[simp] theorem coeff_weightedBergmanEquivWeightedHardy {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    [Complex.IsDiscWeight (fun n ↦ (ω n)⁻¹)] (f : WeightedBergmanSpace ω) (n : ℕ) :
    (weightedBergmanEquivWeightedHardy hω f).coeff n = WeightedBergmanSpace.coeff ω f n := by
  rfl

@[simp] theorem weightedBergmanEquivWeightedHardy_symm_coeff {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    [Complex.IsDiscWeight (fun n ↦ (ω n)⁻¹)]
    (g : Complex.WeightedHardySpace (fun n ↦ (ω n)⁻¹)) (n : ℕ) :
    WeightedBergmanSpace.coeff ω ((weightedBergmanEquivWeightedHardy hω).symm g) n = g.coeff n :=
  WeightedBergmanSpace.coeff_ofSeq ω hω g.coeff
    (g.summable_norm_sq_mul.congr fun _ ↦ (div_eq_mul_inv _ _).symm) n

theorem weightedBergmanEquivWeightedHardy_apply_of_mem {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    [Complex.IsDiscWeight (fun n ↦ (ω n)⁻¹)] (f : WeightedBergmanSpace ω)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    weightedBergmanEquivWeightedHardy hω f z = WeightedBergmanSpace.evalDisk ω f z := by
  rw [Complex.WeightedHardySpace.apply_of_mem _ hz, WeightedBergmanSpace.evalDisk_def]
  simp only [coeff_weightedBergmanEquivWeightedHardy]

@[simp, grind =] theorem weightedBergmanEquivWeightedHardy_monomial {ω : ℕ → ℝ}
    (hω : ∀ n, 0 < ω n) [Complex.IsDiscWeight (fun n ↦ (ω n)⁻¹)] (n : ℕ) :
    weightedBergmanEquivWeightedHardy hω (WeightedBergmanSpace.monomial ω hω n) =
      Complex.WeightedHardySpace.monomial (fun k ↦ (ω k)⁻¹) n := by
  refine Complex.WeightedHardySpace.ext_coeff fun k ↦ ?_
  rw [coeff_weightedBergmanEquivWeightedHardy, WeightedBergmanSpace.coeff_monomial,
    Complex.WeightedHardySpace.coeff_monomial]

end DiskAnalytic

/-! ### Exact Bridge to `Complex.DiskBergmanSpace 2` -/

section DiskBergmanBridge

private def polyBergmanMap : (ℕ →₀ ℂ) →ₗ[ℂ] WeightedBergmanSpace bergmanWeight :=
  Finsupp.linearCombination ℂ (WeightedBergmanSpace.monomial bergmanWeight bergmanWeight_pos)

private def polyDiskMap : (ℕ →₀ ℂ) →ₗ[ℂ] Complex.DiskBergmanSpace 2 :=
  Finsupp.linearCombination ℂ (Complex.DiskBergmanSpace.monomial 2)

private lemma polyDiskMap_apply_of_mem (p : ℕ →₀ ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    polyDiskMap p z = p.sum fun n c ↦ c * z ^ n := by
  classical
  induction p using Finsupp.induction_linear with
  | zero => simp [polyDiskMap]
  | add a b iha ihb =>
    simp only [map_add, Complex.DiskBergmanSpace.add_apply, iha, ihb]
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  | single n c => simp [polyDiskMap, Complex.DiskBergmanSpace.monomial_apply_of_mem _ _ hz]

private lemma coeff_polyBergmanMap (p : ℕ →₀ ℂ) (k : ℕ) :
    WeightedBergmanSpace.coeff bergmanWeight (polyBergmanMap p) k = p k := by
  classical
  induction p using Finsupp.induction_linear with
  | zero => simp [polyBergmanMap, WeightedBergmanSpace.coeff_zero bergmanWeight bergmanWeight_pos]
  | add a b iha ihb =>
    rw [map_add, WeightedBergmanSpace.coeff_add bergmanWeight_pos, iha, ihb, Finsupp.add_apply]
  | single n c =>
    rw [polyBergmanMap, Finsupp.linearCombination_single,
      WeightedBergmanSpace.coeff_smul bergmanWeight_pos, WeightedBergmanSpace.coeff_monomial,
      Finsupp.single_apply]
    by_cases hkn : k = n <;> simp [hkn, eq_comm]

private lemma norm_polyDiskMap (p : ℕ →₀ ℂ) :
    ‖polyDiskMap p‖ = (Real.sqrt Real.pi)⁻¹ * ‖polyBergmanMap p‖ := by
  classical
  let P : Complex.DiskBergmanSpace 2 := polyDiskMap p
  have hcomplex : ((‖P‖ ^ 2 : ℝ) : ℂ) =
      ∫ z in Metric.ball (0 : ℂ) 1, star (P z) * P z ∂Complex.diskAreaMeasure := by
    have hae : (Metric.ball (0 : ℂ) 1 : Set ℂ) =ᵐ[Complex.diskAreaMeasure] Set.univ :=
      ae_eq_univ.mpr Complex.ae_mem_ball_diskAreaMeasure
    rw [show ‖P‖ ^ 2 = ∫ z, ‖P z‖ ^ 2 ∂Complex.diskAreaMeasure by
        simpa only [Real.rpow_two] using P.norm_rpow_eq_integral,
      ← integral_complex_ofReal, setIntegral_congr_set hae, setIntegral_univ]
    refine integral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun z _ ↦ ?_)
    dsimp only; rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hint_ball : ∀ g : ℂ → ℂ, Continuous g →
      IntegrableOn g (Metric.ball (0 : ℂ) 1) Complex.diskAreaMeasure := fun g hg ↦ by
    rw [IntegrableOn, Complex.diskAreaMeasure_def, Measure.restrict_smul,
      Measure.restrict_restrict isOpen_ball.measurableSet, Set.inter_self]
    exact ((hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall).smul_measure ENNReal.ofReal_ne_top
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      star (P z) * P z = ∑ m ∈ p.support, ∑ n ∈ p.support,
        (star (p m) * p n) * (star (z ^ m) * z ^ n) := fun z hz ↦ by
    rw [show P z = ∑ n ∈ p.support, p n * z ^ n from polyDiskMap_apply_of_mem p hz,
      star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [star_mul']; ring
  rw [setIntegral_congr_fun isOpen_ball.measurableSet hpt,
    integral_finsetSum _ fun m _ ↦ hint_ball _ (by fun_prop)] at hcomplex
  have hL : ‖P‖ ^ 2 = ∑ n ∈ p.support, ‖p n‖ ^ 2 / ((n : ℝ) + 1) :=
    Complex.ofReal_injective <| by
      rw [hcomplex]; push_cast
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [integral_finsetSum _ fun n _ ↦ hint_ball _ (by fun_prop), Finset.sum_eq_single m]
      · rw [integral_const_mul,
          Complex.setIntegral_star_pow_mul_pow_diskAreaMeasure zero_le_one le_rfl m m]
        simp only [↓reduceIte, one_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add,
          Complex.ofReal_natCast, Complex.star_def, Complex.conj_mul']; ring
      · intro n _ hnm; rw [integral_const_mul,
          Complex.setIntegral_star_pow_mul_pow_diskAreaMeasure zero_le_one le_rfl m n]
        simp [Ne.symm hnm]
      · exact fun hm' ↦ absurd hm hm'
  have hR : ‖polyBergmanMap p‖ ^ 2 = Real.pi * ∑ n ∈ p.support, ‖p n‖ ^ 2 / ((n : ℝ) + 1) := by
    rw [WeightedBergmanSpace.norm_sq_eq_tsum bergmanWeight_pos]
    simp_rw [coeff_polyBergmanMap]
    rw [tsum_eq_sum (s := p.support) (fun k hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [bergmanWeight_def]; field_simp [Real.pi_pos.ne']
  have hsq : ‖P‖ ^ 2 = ((Real.sqrt Real.pi)⁻¹ * ‖polyBergmanMap p‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le, hR, hL, inv_mul_cancel_left₀ Real.pi_pos.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (norm_nonneg _))).mp hsq

private lemma denseRange_polyBergmanMap : DenseRange polyBergmanMap := by
  rw [DenseRange, ← LinearMap.coe_range, polyBergmanMap, Finsupp.range_linearCombination]
  exact WeightedBergmanSpace.dense_span_monomial bergmanWeight bergmanWeight_pos

private lemma denseRange_polyDiskMap : DenseRange polyDiskMap := by
  rw [DenseRange, ← LinearMap.coe_range, polyDiskMap, Finsupp.range_linearCombination]
  exact Complex.DiskBergmanSpace.dense_span_monomial (p := 2)

/-- Continuous linear equivalence between `WeightedBergmanSpace bergmanWeight` and
`Complex.DiskBergmanSpace 2`, scaling norms by `(Real.sqrt Real.pi)⁻¹`. -/
def bergmanToDiskBergman :
    WeightedBergmanSpace bergmanWeight ≃L[ℂ] Complex.DiskBergmanSpace 2 :=
  (LinearEquiv.refl ℂ (ℕ →₀ ℂ)).extend polyBergmanMap polyDiskMap
    denseRange_polyBergmanMap ⟨(Real.sqrt Real.pi)⁻¹, fun p ↦ (norm_polyDiskMap p).le⟩
    denseRange_polyDiskMap ⟨Real.sqrt Real.pi, fun p ↦ by
      have heq : ‖polyBergmanMap p‖ = Real.sqrt Real.pi * ‖polyDiskMap p‖ := by
        rw [norm_polyDiskMap, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
      exact heq.le⟩

private lemma bergmanToDiskBergman_poly (p : ℕ →₀ ℂ) :
    bergmanToDiskBergman (polyBergmanMap p) = polyDiskMap p :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ p

@[simp, grind =] theorem bergmanToDiskBergman_monomial (n : ℕ) :
    bergmanToDiskBergman (WeightedBergmanSpace.monomial bergmanWeight bergmanWeight_pos n) =
      Complex.DiskBergmanSpace.monomial 2 n := by
  simpa [polyBergmanMap, polyDiskMap] using bergmanToDiskBergman_poly (Finsupp.single n 1)

@[simp, grind =] theorem bergmanToDiskBergman_apply_of_mem
    {f : WeightedBergmanSpace bergmanWeight} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (bergmanToDiskBergman f) z = WeightedBergmanSpace.evalDisk bergmanWeight f z := by
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      WeightedBergmanSpace.coeff bergmanWeight f n * z ^ n)
      atTop (𝓝 ((bergmanToDiskBergman f) z)) := by
    have hev := (((Complex.DiskBergmanSpace.evalCLM 2 z hz).comp
      bergmanToDiskBergman.toContinuousLinearMap).continuous.tendsto _).comp
      (WeightedBergmanSpace.tendsto_partialSum_monomial bergmanWeight_pos f)
    refine hev.congr fun N ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, map_sum, map_smul, bergmanToDiskBergman_monomial,
      Complex.DiskBergmanSpace.evalCLM_apply]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [smul_eq_mul, Complex.DiskBergmanSpace.monomial_apply_of_mem _ _ hz]
  exact tendsto_nhds_unique hlim1
    (WeightedBergmanSpace.hasSum_evalDisk bergmanWeight_pos
      isDiskAnalyticWeight_bergmanWeight f hz).tendsto_sum_nat

/-- The `n`-th Taylor coefficient of `bergmanToDiskBergman f` equals `coeff bergmanWeight f n`. -/
theorem taylorCoeffCLM_bergmanToDiskBergman
    (f : WeightedBergmanSpace bergmanWeight) (n : ℕ) :
    Complex.DiskBergmanSpace.taylorCoeffCLM 2 n (bergmanToDiskBergman f) =
      WeightedBergmanSpace.coeff bergmanWeight f n := by
  have heq : (bergmanToDiskBergman f : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
      WeightedBergmanSpace.evalDisk bergmanWeight f :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      fun _ hz ↦ bergmanToDiskBergman_apply_of_mem hz
  rw [Complex.DiskBergmanSpace.taylorCoeffCLM_apply, (heq.iteratedDeriv n).eq_of_nhds,
    WeightedBergmanSpace.taylorCoeff_evalDisk bergmanWeight_pos isDiskAnalyticWeight_bergmanWeight]

/-- Exact norm scaling `‖bergmanToDiskBergman f‖ = (Real.sqrt Real.pi)⁻¹ * ‖f‖`. -/
theorem norm_bergmanToDiskBergman (f : WeightedBergmanSpace bergmanWeight) :
    ‖bergmanToDiskBergman f‖ = (Real.sqrt Real.pi)⁻¹ * ‖f‖ :=
  denseRange_polyBergmanMap.induction_on f
    (isClosed_eq (continuous_norm.comp bergmanToDiskBergman.continuous)
      (continuous_const.mul continuous_norm))
    fun p ↦ by rw [bergmanToDiskBergman_poly, norm_polyDiskMap]

/-- Area-integral identity `‖f‖ ^ 2 = ∫ z in ball 0 1, ‖(bergmanToDiskBergman f) z‖ ^ 2`. -/
theorem norm_sq_eq_setIntegral_ball (f : WeightedBergmanSpace bergmanWeight) :
    ‖f‖ ^ 2 = ∫ z in Metric.ball (0 : ℂ) 1, ‖(bergmanToDiskBergman f) z‖ ^ 2 := by
  have h1 : ‖bergmanToDiskBergman f‖ ^ 2 =
      ∫ z, ‖(bergmanToDiskBergman f) z‖ ^ 2 ∂Complex.diskAreaMeasure := by
    simpa only [Real.rpow_two] using (bergmanToDiskBergman f).norm_rpow_eq_integral
  rw [norm_bergmanToDiskBergman, mul_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le,
    Complex.integral_diskAreaMeasure_eq, smul_eq_mul] at h1
  exact mul_left_cancel₀ (inv_ne_zero Real.pi_pos.ne') h1

end DiskBergmanBridge

/-! ### Quotient Hilbert Space $\mathcal{X}_\omega = \mathcal{B}_\omega^2 / \mathcal{H}_0$ -/

section QuotientSpace

variable (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n)

/-- The subspace $\mathcal{H}_0 = \mathrm{span}\{1, z, z^2\}$ of $\mathcal{B}_\omega^2$. -/
def lowDegreeSubspace : Submodule ℂ (WeightedBergmanSpace ω) :=
  Submodule.span ℂ
    {WeightedBergmanSpace.monomial ω hω 0, WeightedBergmanSpace.monomial ω hω 1,
     WeightedBergmanSpace.monomial ω hω 2}
theorem lowDegreeSubspace_def :
    lowDegreeSubspace ω hω = Submodule.span ℂ
      {WeightedBergmanSpace.monomial ω hω 0, WeightedBergmanSpace.monomial ω hω 1,
       WeightedBergmanSpace.monomial ω hω 2} := by rfl

/-- `lowDegreeSubspace ω hω` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalLowDegreeSubspace :
    FiniteDimensional ℂ (lowDegreeSubspace ω hω) := by
  rw [lowDegreeSubspace_def]; exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)

/-- `lowDegreeSubspace ω hω` is closed in `WeightedBergmanSpace ω`. -/
instance instIsClosedLowDegreeSubspace :
    IsClosed (lowDegreeSubspace ω hω : Set (WeightedBergmanSpace ω)) :=
  Submodule.isClosed_of_finiteDimensional (lowDegreeSubspace ω hω)

/-- `lowDegreeSubspace ω hω` admits an orthogonal projection in `WeightedBergmanSpace ω`. -/
instance instHasOrthogonalProjectionLowDegreeSubspace :
    (lowDegreeSubspace ω hω).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (lowDegreeSubspace ω hω)

/-- `f ∈ (lowDegreeSubspace ω hω)ᗮ` iff its coefficients at indices `0`, `1`, and `2` vanish. -/
theorem mem_orthogonal_lowDegreeSubspace_iff {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    {f : WeightedBergmanSpace ω} :
    f ∈ (lowDegreeSubspace ω hω)ᗮ ↔
      WeightedBergmanSpace.coeff ω f 0 = 0 ∧
        WeightedBergmanSpace.coeff ω f 1 = 0 ∧ WeightedBergmanSpace.coeff ω f 2 = 0 := by
  rw [lowDegreeSubspace_def, Submodule.mem_orthogonal]
  constructor
  · intro hf
    have hcoeff0 : ∀ n ∈ ({0, 1, 2} : Set ℕ), WeightedBergmanSpace.coeff ω f n = 0 := fun n hn ↦ by
      have hm : WeightedBergmanSpace.monomial ω hω n ∈ Submodule.span ℂ
          {WeightedBergmanSpace.monomial ω hω 0, WeightedBergmanSpace.monomial ω hω 1,
           WeightedBergmanSpace.monomial ω hω 2} := by
        rcases hn with rfl | rfl | rfl <;> exact Submodule.subset_span (by simp)
      have hin := hf _ hm
      rw [WeightedBergmanSpace.inner_monomial_left ω hω n f] at hin
      exact (div_eq_zero_iff.mp hin).resolve_right (by exact_mod_cast (hω n).ne')
    exact ⟨hcoeff0 0 (by simp), hcoeff0 1 (by simp), hcoeff0 2 (by simp)⟩
  · rintro ⟨h0, h1, h2⟩ u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl <;>
        simp [WeightedBergmanSpace.inner_monomial_left, h0, h1, h2]
    | zero => simp
    | add _ _ _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
    | smul _ _ _ ihx => rw [inner_smul_left, ihx, mul_zero]

/-- The quotient Hilbert space $\mathcal{X}_\omega = \mathcal{B}_\omega^2 / \mathcal{H}_0$. -/
abbrev WeightedBergmanQuotient := (WeightedBergmanSpace ω) ⧸ (lowDegreeSubspace ω hω)

/-- Isometric equivalence `WeightedBergmanQuotient ω hω ≃ₗᵢ[ℂ] (lowDegreeSubspace ω hω)ᗮ`. -/
def quotientEquivOrthogonal : WeightedBergmanQuotient ω hω ≃ₗᵢ[ℂ] (lowDegreeSubspace ω hω)ᗮ :=
  (lowDegreeSubspace ω hω).quotientEquivOrthogonal
theorem quotientEquivOrthogonal_def :
    quotientEquivOrthogonal ω hω = (lowDegreeSubspace ω hω).quotientEquivOrthogonal := by rfl

/-- `WeightedBergmanQuotient ω hω` is second-countable. -/
instance instSecondCountableTopologyQuotient :
    SecondCountableTopology (WeightedBergmanQuotient ω hω) :=
  (quotientEquivOrthogonal ω hω).toHomeomorph.secondCountableTopology

/-- Canonical `n`-th coefficient of `f : WeightedBergmanQuotient ω hω`. -/
def quotCoeff (f : WeightedBergmanQuotient ω hω) (n : ℕ) : ℂ :=
  WeightedBergmanSpace.coeff ω ((quotientEquivOrthogonal ω hω f : WeightedBergmanSpace ω)) n
theorem quotCoeff_def (f : WeightedBergmanQuotient ω hω) (n : ℕ) :
    quotCoeff ω hω f n = WeightedBergmanSpace.coeff ω
      ((quotientEquivOrthogonal ω hω f : WeightedBergmanSpace ω)) n := by rfl

/-- Coefficients of index `n < 3` vanish for every `f : WeightedBergmanQuotient ω hω`. -/
theorem quotCoeff_lt_three (f : WeightedBergmanQuotient ω hω) {n : ℕ} (hn : n < 3) :
    quotCoeff ω hω f n = 0 := by
  have hmem := (mem_orthogonal_lowDegreeSubspace_iff hω).mp (quotientEquivOrthogonal ω hω f).2
  interval_cases n
  · exact hmem.1
  · exact hmem.2.1
  · exact hmem.2.2

private lemma coeff_eq_zero_of_mem_lowDegreeSubspace {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    {u : WeightedBergmanSpace ω} (hu : u ∈ lowDegreeSubspace ω hω) {n : ℕ} (hn : 3 ≤ n) :
    WeightedBergmanSpace.coeff ω u n = 0 := by
  rw [lowDegreeSubspace_def] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl <;>
      simp [WeightedBergmanSpace.coeff_monomial, show n ≠ 0 by omega,
        show n ≠ 1 by omega, show n ≠ 2 by omega]
  | zero => exact WeightedBergmanSpace.coeff_zero ω hω n
  | add _ _ _ _ ihx ihy => rw [WeightedBergmanSpace.coeff_add hω, ihx, ihy, add_zero]
  | smul _ _ _ ihx => rw [WeightedBergmanSpace.coeff_smul hω, ihx, mul_zero]

/-- For `3 ≤ n`, `quotCoeff` of `Submodule.Quotient.mk g` equals `coeff ω g n`. -/
theorem quotCoeff_mk_of_three_le (g : WeightedBergmanSpace ω) {n : ℕ} (hn : 3 ≤ n) :
    quotCoeff ω hω (Submodule.Quotient.mk g) n = WeightedBergmanSpace.coeff ω g n := by
  let r : (lowDegreeSubspace ω hω)ᗮ := quotientEquivOrthogonal ω hω (Submodule.Quotient.mk g)
  have hmk : (Submodule.Quotient.mk (r : WeightedBergmanSpace ω) : WeightedBergmanQuotient ω hω) =
      Submodule.Quotient.mk g :=
    ((lowDegreeSubspace ω hω).quotientEquivOrthogonal_symm_eq_mk r.1 r.2).symm.trans
      ((quotientEquivOrthogonal ω hω).symm_apply_apply (Submodule.Quotient.mk g))
  have hzero := coeff_eq_zero_of_mem_lowDegreeSubspace hω
    ((Submodule.Quotient.eq (lowDegreeSubspace ω hω)).mp hmk) hn
  rw [WeightedBergmanSpace.coeff_sub hω] at hzero; exact sub_eq_zero.mp hzero

@[simp, grind =] theorem quotCoeff_zero (n : ℕ) : quotCoeff ω hω 0 n = 0 := by
  rw [quotCoeff_def, map_zero, ZeroMemClass.coe_zero, WeightedBergmanSpace.coeff_zero ω hω]
@[simp, grind =] theorem quotCoeff_add (f g : WeightedBergmanQuotient ω hω) (n : ℕ) :
    quotCoeff ω hω (f + g) n = quotCoeff ω hω f n + quotCoeff ω hω g n := by
  rw [quotCoeff_def, map_add, Submodule.coe_add, WeightedBergmanSpace.coeff_add hω]; rfl
@[simp, grind =] theorem quotCoeff_smul (c : ℂ) (f : WeightedBergmanQuotient ω hω) (n : ℕ) :
    quotCoeff ω hω (c • f) n = c * quotCoeff ω hω f n := by
  rw [quotCoeff_def, map_smul, SetLike.val_smul, WeightedBergmanSpace.coeff_smul hω]; rfl

/-- Bounded `n`-th coefficient functional on `WeightedBergmanQuotient ω hω`. -/
def quotCoeffCLM (n : ℕ) : WeightedBergmanQuotient ω hω →L[ℂ] ℂ :=
  ((WeightedBergmanSpace.coeffCLM ω hω n).comp (lowDegreeSubspace ω hω)ᗮ.subtypeL).comp
    (quotientEquivOrthogonal ω hω).toContinuousLinearEquiv.toContinuousLinearMap
@[simp, grind =] theorem quotCoeffCLM_apply (n : ℕ) (f : WeightedBergmanQuotient ω hω) :
    quotCoeffCLM ω hω n f = quotCoeff ω hω f n := by rfl

/-- Construct an element of `WeightedBergmanQuotient ω hω` from a square-summable sequence. -/
def quotOfSeq (c : ℕ → ℂ) (hc : Summable fun n ↦ ‖c n‖ ^ 2 / ω n) :
    WeightedBergmanQuotient ω hω :=
  Submodule.Quotient.mk (WeightedBergmanSpace.ofSeq ω hω c hc)
theorem quotOfSeq_def (c : ℕ → ℂ) (hc : Summable fun n ↦ ‖c n‖ ^ 2 / ω n) :
    quotOfSeq ω hω c hc = Submodule.Quotient.mk (WeightedBergmanSpace.ofSeq ω hω c hc) := by rfl

/-- `quotCoeff` of `quotOfSeq ω hω c hc` is `c n` for `3 ≤ n` and `0` for `n < 3`. -/
theorem quotCoeff_quotOfSeq (c : ℕ → ℂ) (hc : Summable fun n ↦ ‖c n‖ ^ 2 / ω n) (n : ℕ) :
    quotCoeff ω hω (quotOfSeq ω hω c hc) n = if 3 ≤ n then c n else 0 := by
  split_ifs with hn
  · rw [quotOfSeq_def, quotCoeff_mk_of_three_le ω hω _ hn, WeightedBergmanSpace.coeff_ofSeq]
  · exact quotCoeff_lt_three ω hω _ (Nat.lt_of_not_ge hn)

/-- The image of the `n`-th monomial in `WeightedBergmanQuotient ω hω`. -/
def quotMonomial (n : ℕ) : WeightedBergmanQuotient ω hω :=
  Submodule.Quotient.mk (WeightedBergmanSpace.monomial ω hω n)
theorem quotMonomial_def (n : ℕ) :
    quotMonomial ω hω n = Submodule.Quotient.mk (WeightedBergmanSpace.monomial ω hω n) := by rfl
@[simp, grind =] theorem quotMonomial_zero : quotMonomial ω hω 0 = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (by simp))
@[simp, grind =] theorem quotMonomial_one : quotMonomial ω hω 1 = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (by simp))
@[simp, grind =] theorem quotMonomial_two : quotMonomial ω hω 2 = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (by simp))

/-- `quotCoeff` of `quotMonomial ω hω n` is `1` if `3 ≤ k ∧ k = n`, else `0`. -/
theorem quotCoeff_quotMonomial (n k : ℕ) :
    quotCoeff ω hω (quotMonomial ω hω n) k = if 3 ≤ k ∧ k = n then 1 else 0 := by
  by_cases hk : 3 ≤ k
  · rw [quotMonomial_def, quotCoeff_mk_of_three_le ω hω _ hk, WeightedBergmanSpace.coeff_monomial]
    simp [hk]
  · rw [quotCoeff_lt_three ω hω _ (Nat.lt_of_not_ge hk)]; simp [hk]

/-- Summability of `n ↦ ‖quotCoeff ω hω f n‖ ^ 2 / ω n` in `WeightedBergmanQuotient ω hω`. -/
theorem quot_summable_norm_sq_div (f : WeightedBergmanQuotient ω hω) :
    Summable fun n : ℕ ↦ ‖quotCoeff ω hω f n‖ ^ 2 / ω n :=
  WeightedBergmanSpace.summable_norm_sq_div hω
    (quotientEquivOrthogonal ω hω f : WeightedBergmanSpace ω)

/-- Squared norm formula `‖f‖ ^ 2 = ∑' n, ‖quotCoeff ω hω f n‖ ^ 2 / ω n`. -/
theorem quot_norm_sq_eq_tsum (f : WeightedBergmanQuotient ω hω) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖quotCoeff ω hω f n‖ ^ 2 / ω n := by
  rw [← (quotientEquivOrthogonal ω hω).norm_map f, ← Submodule.norm_coe,
    WeightedBergmanSpace.norm_sq_eq_tsum hω]; rfl

/-- Summability of the inner-product series in `WeightedBergmanQuotient ω hω`. -/
theorem quot_summable_inner_term (f g : WeightedBergmanQuotient ω hω) :
    Summable fun n : ℕ ↦ star (quotCoeff ω hω f n) * quotCoeff ω hω g n / (ω n : ℂ) :=
  WeightedBergmanSpace.summable_inner_term hω
    (quotientEquivOrthogonal ω hω f : WeightedBergmanSpace ω)
    (quotientEquivOrthogonal ω hω g : WeightedBergmanSpace ω)

/-- Inner product formula `inner ℂ f g = ∑' n, star (quotCoeff f n) * quotCoeff g n / ω n`. -/
theorem quot_inner_eq_tsum (f g : WeightedBergmanQuotient ω hω) :
    inner ℂ f g = ∑' n : ℕ, star (quotCoeff ω hω f n) * quotCoeff ω hω g n / (ω n : ℂ) := by
  change inner ℂ (quotientEquivOrthogonal ω hω f) (quotientEquivOrthogonal ω hω g) = _
  rw [Submodule.coe_inner, WeightedBergmanSpace.inner_eq_tsum hω]; rfl

/-- Squared norm of `quotMonomial ω hω k` (`3 ≤ k`): `‖quotMonomial ω hω k‖ ^ 2 = (ω k)⁻¹`. -/
theorem norm_quotMonomial_sq {k : ℕ} (hk : 3 ≤ k) : ‖quotMonomial ω hω k‖ ^ 2 = (ω k)⁻¹ := by
  rw [quot_norm_sq_eq_tsum ω hω, tsum_eq_single k]
  · simp [quotCoeff_quotMonomial, hk, div_eq_inv_mul]
  · intro n hn; simp [quotCoeff_quotMonomial, hn]

/-- `inner ℂ (quotMonomial ω hω k) f = quotCoeff ω hω f k / (ω k : ℂ)`. -/
theorem inner_quotMonomial_left (k : ℕ) (f : WeightedBergmanQuotient ω hω) :
    inner ℂ (quotMonomial ω hω k) f = quotCoeff ω hω f k / (ω k : ℂ) := by
  rw [quot_inner_eq_tsum ω hω, tsum_eq_single k]
  · by_cases hk : 3 ≤ k
    · simp [quotCoeff_quotMonomial, hk]
    · simp [quotCoeff_quotMonomial, hk, quotCoeff_lt_three ω hω f (Nat.lt_of_not_ge hk)]
  · intro n hn; simp [quotCoeff_quotMonomial, hn]

/-- `inner ℂ f (quotMonomial ω hω k) = star (quotCoeff ω hω f k) / (ω k : ℂ)`. -/
theorem inner_quotMonomial_right (f : WeightedBergmanQuotient ω hω) (k : ℕ) :
    inner ℂ f (quotMonomial ω hω k) = star (quotCoeff ω hω f k) / (ω k : ℂ) := by
  rw [← inner_conj_symm, inner_quotMonomial_left, map_div₀, Complex.conj_ofReal, Complex.star_def]

/-- Two elements of `WeightedBergmanQuotient ω hω` with equal coefficients `n ≥ 3` are equal. -/
theorem quot_ext_coeff {f g : WeightedBergmanQuotient ω hω}
    (h : ∀ n ≥ 3, quotCoeff ω hω f n = quotCoeff ω hω g n) : f = g := by
  refine (quotientEquivOrthogonal ω hω).injective (Subtype.ext (WeightedBergmanSpace.ext_coeff hω
    fun n ↦ ?_))
  by_cases hn : 3 ≤ n
  · exact h n hn
  · rw [← quotCoeff_def, ← quotCoeff_def, quotCoeff_lt_three ω hω f (Nat.lt_of_not_ge hn),
      quotCoeff_lt_three ω hω g (Nat.lt_of_not_ge hn)]

/-- The `ℂ`-linear span of `{quotMonomial ω hω k | 3 ≤ k}` is dense in $\mathcal{X}_\omega$. -/
theorem dense_span_quotMonomial :
    Dense (Submodule.span ℂ (Set.range fun k : {k : ℕ // 3 ≤ k} ↦ quotMonomial ω hω k.1) :
      Set (WeightedBergmanQuotient ω hω)) := by
  refine ((Submodule.mkQ_surjective (lowDegreeSubspace ω hω)).denseRange.dense_image
    (lowDegreeSubspace ω hω).mkQL.continuous
    (WeightedBergmanSpace.dense_span_monomial ω hω)).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy; change quotMonomial ω hω n ∈ _
    by_cases hn : 3 ≤ n
    · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
    · have hlt : n < 3 := Nat.lt_of_not_ge hn; interval_cases n <;> simp
  | zero => simp
  | add _ _ _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
  | smul c _ _ iha => rw [map_smul]; exact Submodule.smul_mem _ c iha

end QuotientSpace

/-- `WeightedBergmanQuotient ω hω` is nontrivial whenever `0 < ω n` for all `n`. -/
theorem nontrivial_weightedBergmanQuotient (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) :
    Nontrivial (WeightedBergmanQuotient ω hω) :=
  ⟨⟨quotMonomial ω hω 3, 0, fun h ↦ by
    have h0 := congrArg (fun f ↦ quotCoeff ω hω f 3) h
    simp [quotCoeff_quotMonomial] at h0⟩⟩

section WeightedHardyQuotientEquiv

/-- The three-dimensional subspace $\mathrm{span}\{1, z, z^2\}$ in
`Complex.WeightedHardySpace (fun n ↦ (ω n)⁻¹)`. -/
def weightedHardyLowDegreeSubspace (ω : ℕ → ℝ) [Complex.IsDiscWeight (fun n ↦ (ω n)⁻¹)] :
    Submodule ℂ (Complex.WeightedHardySpace (fun n ↦ (ω n)⁻¹)) :=
  Submodule.span ℂ
    {Complex.WeightedHardySpace.monomial (fun n ↦ (ω n)⁻¹) 0,
     Complex.WeightedHardySpace.monomial (fun n ↦ (ω n)⁻¹) 1,
     Complex.WeightedHardySpace.monomial (fun n ↦ (ω n)⁻¹) 2}

theorem weightedHardyLowDegreeSubspace_def (ω : ℕ → ℝ)
    [Complex.IsDiscWeight (fun n ↦ (ω n)⁻¹)] :
    weightedHardyLowDegreeSubspace ω = Submodule.span ℂ
      {Complex.WeightedHardySpace.monomial (fun n ↦ (ω n)⁻¹) 0,
       Complex.WeightedHardySpace.monomial (fun n ↦ (ω n)⁻¹) 1,
       Complex.WeightedHardySpace.monomial (fun n ↦ (ω n)⁻¹) 2} := by rfl

/-- `weightedHardyLowDegreeSubspace ω` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalWeightedHardyLowDegreeSubspace (ω : ℕ → ℝ)
    [Complex.IsDiscWeight (fun n ↦ (ω n)⁻¹)] :
    FiniteDimensional ℂ (weightedHardyLowDegreeSubspace ω) := by
  rw [weightedHardyLowDegreeSubspace_def]
  exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)

/-- `weightedHardyLowDegreeSubspace ω` is closed in
`Complex.WeightedHardySpace (fun n ↦ (ω n)⁻¹)`. -/
instance instIsClosedWeightedHardyLowDegreeSubspace (ω : ℕ → ℝ)
    [Complex.IsDiscWeight (fun n ↦ (ω n)⁻¹)] :
    IsClosed
      (weightedHardyLowDegreeSubspace ω : Set (Complex.WeightedHardySpace (fun n ↦ (ω n)⁻¹))) :=
  Submodule.isClosed_of_finiteDimensional (weightedHardyLowDegreeSubspace ω)

/-- Continuous linear equivalence between `WeightedBergmanQuotient ω hω` and
`Complex.WeightedHardySpace (fun n ↦ (ω n)⁻¹) ⧸ weightedHardyLowDegreeSubspace ω`. -/
def weightedBergmanQuotEquivWeightedHardyQuot {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    [Complex.IsDiscWeight (fun n ↦ (ω n)⁻¹)] :
    WeightedBergmanQuotient ω hω ≃L[ℂ]
      (Complex.WeightedHardySpace (fun n ↦ (ω n)⁻¹) ⧸ weightedHardyLowDegreeSubspace ω) := by
  let e := (weightedBergmanEquivWeightedHardy hω).toContinuousLinearEquiv
  have hmap_le : lowDegreeSubspace ω hω ≤
      ((weightedHardyLowDegreeSubspace ω).mkQL.comp e.toContinuousLinearMap).ker := by
    rw [lowDegreeSubspace_def, Submodule.span_le]
    rintro x (rfl | rfl | rfl) <;>
      · change (weightedHardyLowDegreeSubspace ω).mkQ (weightedBergmanEquivWeightedHardy hω _) = 0
        rw [weightedBergmanEquivWeightedHardy_monomial, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, weightedHardyLowDegreeSubspace_def]
        exact Submodule.subset_span (by simp)
  have hinv_le : weightedHardyLowDegreeSubspace ω ≤
      ((lowDegreeSubspace ω hω).mkQL.comp e.symm.toContinuousLinearMap).ker := by
    rw [weightedHardyLowDegreeSubspace_def, Submodule.span_le]
    have hmem : ∀ n ∈ ({0, 1, 2} : Set ℕ),
        (lowDegreeSubspace ω hω).mkQ ((weightedBergmanEquivWeightedHardy hω).symm
          (Complex.WeightedHardySpace.monomial (fun k ↦ (ω k)⁻¹) n)) = 0 := fun n hn ↦ by
      rw [← weightedBergmanEquivWeightedHardy_monomial hω n,
        (weightedBergmanEquivWeightedHardy hω).symm_apply_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, lowDegreeSubspace_def]
      rcases hn with rfl | rfl | rfl <;> exact Submodule.subset_span (by simp)
    rintro x (rfl | rfl | rfl) <;> exact hmem _ (by simp)
  let fwd := (lowDegreeSubspace ω hω).liftQL
    ((weightedHardyLowDegreeSubspace ω).mkQL.comp e.toContinuousLinearMap) hmap_le
  let bwd := (weightedHardyLowDegreeSubspace ω).liftQL
    ((lowDegreeSubspace ω hω).mkQL.comp e.symm.toContinuousLinearMap) hinv_le
  exact { toLinearMap := fwd.toLinearMap, invFun := bwd, continuous_toFun := fwd.continuous
          continuous_invFun := bwd.continuous
          left_inv := fun x ↦ by
            obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
            change bwd (fwd (Submodule.Quotient.mk f)) = Submodule.Quotient.mk f; simp [fwd, bwd]
          right_inv := fun y ↦ by
            obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
            change fwd (bwd (Submodule.Quotient.mk g)) = Submodule.Quotient.mk g; simp [fwd, bwd] }

end WeightedHardyQuotientEquiv

section DiskQuotientEquiv

/-- The three-dimensional subspace $\mathrm{span}\{1, z, z^2\}$ in `Complex.DiskBergmanSpace 2`. -/
def diskLowDegreeSubspace : Submodule ℂ (Complex.DiskBergmanSpace 2) :=
  Submodule.span ℂ
    {Complex.DiskBergmanSpace.monomial 2 0, Complex.DiskBergmanSpace.monomial 2 1,
     Complex.DiskBergmanSpace.monomial 2 2}
theorem diskLowDegreeSubspace_def :
    diskLowDegreeSubspace = Submodule.span ℂ
      {Complex.DiskBergmanSpace.monomial 2 0, Complex.DiskBergmanSpace.monomial 2 1,
       Complex.DiskBergmanSpace.monomial 2 2} := by rfl

/-- `diskLowDegreeSubspace` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalDiskLowDegreeSubspace :
    FiniteDimensional ℂ diskLowDegreeSubspace := by
  rw [diskLowDegreeSubspace_def]; exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)

/-- `diskLowDegreeSubspace` is closed in `Complex.DiskBergmanSpace 2`. -/
instance instIsClosedDiskLowDegreeSubspace :
    IsClosed (diskLowDegreeSubspace : Set (Complex.DiskBergmanSpace 2)) :=
  Submodule.isClosed_of_finiteDimensional diskLowDegreeSubspace

/-- Continuous linear equivalence between `WeightedBergmanQuotient bergmanWeight bergmanWeight_pos`
and `Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace`. -/
def bergmanQuotEquivDiskBergmanQuot :
    WeightedBergmanQuotient bergmanWeight bergmanWeight_pos ≃L[ℂ]
      (Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace) := by
  have hmap_le : lowDegreeSubspace bergmanWeight bergmanWeight_pos ≤
      (diskLowDegreeSubspace.mkQL.comp bergmanToDiskBergman.toContinuousLinearMap).ker := by
    rw [lowDegreeSubspace_def, Submodule.span_le]
    rintro x (rfl | rfl | rfl) <;>
      · change diskLowDegreeSubspace.mkQ (bergmanToDiskBergman _) = 0
        rw [bergmanToDiskBergman_monomial, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          diskLowDegreeSubspace_def]
        exact Submodule.subset_span (by simp)
  have hinv_le : diskLowDegreeSubspace ≤
      ((lowDegreeSubspace bergmanWeight bergmanWeight_pos).mkQL.comp
        bergmanToDiskBergman.symm.toContinuousLinearMap).ker := by
    rw [diskLowDegreeSubspace_def, Submodule.span_le]
    have hmem : ∀ n ∈ ({0, 1, 2} : Set ℕ),
        (lowDegreeSubspace bergmanWeight bergmanWeight_pos).mkQ
          (bergmanToDiskBergman.symm (Complex.DiskBergmanSpace.monomial 2 n)) = 0 := fun n hn ↦ by
      rw [← bergmanToDiskBergman_monomial n, bergmanToDiskBergman.symm_apply_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, lowDegreeSubspace_def]
      rcases hn with rfl | rfl | rfl <;> exact Submodule.subset_span (by simp)
    rintro x (rfl | rfl | rfl) <;> exact hmem _ (by simp)
  let fwd := (lowDegreeSubspace bergmanWeight bergmanWeight_pos).liftQL
    (diskLowDegreeSubspace.mkQL.comp bergmanToDiskBergman.toContinuousLinearMap) hmap_le
  let bwd := diskLowDegreeSubspace.liftQL
    ((lowDegreeSubspace bergmanWeight bergmanWeight_pos).mkQL.comp
      bergmanToDiskBergman.symm.toContinuousLinearMap) hinv_le
  exact { toLinearMap := fwd.toLinearMap, invFun := bwd, continuous_toFun := fwd.continuous
          continuous_invFun := bwd.continuous
          left_inv := fun x ↦ by
            obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
            change bwd (fwd (Submodule.Quotient.mk f)) = Submodule.Quotient.mk f; simp [fwd, bwd]
          right_inv := fun y ↦ by
            obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
            change fwd (bwd (Submodule.Quotient.mk g)) = Submodule.Quotient.mk g; simp [fwd, bwd] }

end DiskQuotientEquiv

end Papers.arxiv_2303_03203
