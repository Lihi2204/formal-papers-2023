module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Polunin, Vladimir Vasilyev,
   Nelly Erygina, "Mapping properties of certain integral operators", arXiv:2305.08214 (v1),
   https://arxiv.org/abs/2305.08214v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Power-Weighted Function Spaces and Kernel Conditions

This module defines the power-weighted Lebesgue measures, weighted function spaces, weight-transfer
linear isometries, and kernel growth conditions studied in Victor Polunin, Vladimir Vasilyev, and
Nelly Erygina, *Mapping properties of certain integral operators* (`arXiv:2305.08214v1`).

For a real weight exponent `r : ℝ`, `Papers.arxiv_2305_08214.powerWeightMeasure r` is Lebesgue
measure on `ℝ` weighted by the strictly positive continuous density `x ↦ (1 + |x|) ^ r`. On top of
this measure we realize the three function spaces of the paper directly as `MeasureTheory.Lp`
spaces:

* `Papers.arxiv_2305_08214.WeightedSobolevH 𝕜 s`: the Hilbert space $H^s(\mathbb{R})$ with norm
  $\|f\|_s = \left(\int_{\mathbb{R}} |f(x)|^2 (1 + |x|)^{2s}\,dx\right)^{1/2}$;
* `Papers.arxiv_2305_08214.WeightedSobolevFirst 𝕜 s p`: the first Banach-space generalization
  $H^{s,p}(\mathbb{R})$ with norm
  $\|f\|_{s,p} = \left(\int_{\mathbb{R}} |f(x)|^p (1 + |x|)^{ps}\,dx\right)^{1/p}$;
* `Papers.arxiv_2305_08214.WeightedSobolevSecond 𝕜 p s`: the second Banach-space generalization
  $H^{p,s}(\mathbb{R})$ with norm
  $\|f\|_{p,s} = \left(\int_{\mathbb{R}} |f(x)|^p (1 + |x|)^{2s}\,dx\right)^{1/p}$.

Multiplication by `(1 + |x|) ^ (r / p)` defines a linear isometric equivalence
`Papers.arxiv_2305_08214.powerWeightLpIsometry` from the weighted space onto unweighted
`L^p(ℝ)`, and the specializations at `p = 2` together with weight-rescaling
`2 * s = p * (2 * s / p)` provide linear isometric identifications among the three families.
Finally, `Papers.arxiv_2305_08214.IsPowerBoundedKernel`,
`Papers.arxiv_2305_08214.IsPowerEquivKernel`, and
`Papers.arxiv_2305_08214.modelPowerKernel` formalize the kernel condition
$|K(x, y)| \sim (1 + |x| + |y|)^{-\varkappa}$.

## Main declarations

* `Papers.arxiv_2305_08214.instFactOneLtTwoReal`,
  `Papers.arxiv_2305_08214.instFactOneLtFourReal`,
  `Papers.arxiv_2305_08214.instFactOneLeOfFactOneLt`,
  `Papers.arxiv_2305_08214.instFactOneLeENNRealOfReal`: scoped `Fact` instances for real and
  `ℝ≥0∞` `L^p` exponents.
* `Papers.arxiv_2305_08214.powerWeightMeasure`: Lebesgue measure on `ℝ` with density
  `(1 + |x|) ^ r`, together with `Papers.arxiv_2305_08214.one_add_abs_pos`,
  `Papers.arxiv_2305_08214.one_add_abs_rpow_pos`,
  `Papers.arxiv_2305_08214.one_add_abs_rpow_nonneg`,
  `Papers.arxiv_2305_08214.continuous_one_add_abs_rpow`,
  `Papers.arxiv_2305_08214.instIsLocallyFiniteMeasurePowerWeightMeasure`,
  `Papers.arxiv_2305_08214.instSigmaFinitePowerWeightMeasure`,
  `Papers.arxiv_2305_08214.powerWeightMeasure_absolutelyContinuous`,
  `Papers.arxiv_2305_08214.volume_absolutelyContinuous_powerWeightMeasure`,
  `Papers.arxiv_2305_08214.ae_powerWeightMeasure_iff`,
  `Papers.arxiv_2305_08214.ae_eq_powerWeightMeasure_iff`,
  `Papers.arxiv_2305_08214.aestronglyMeasurable_powerWeightMeasure_iff`,
  `Papers.arxiv_2305_08214.lintegral_powerWeightMeasure`,
  `Papers.arxiv_2305_08214.integrable_powerWeightMeasure_iff`,
  `Papers.arxiv_2305_08214.integral_powerWeightMeasure`,
  `Papers.arxiv_2305_08214.eLpNorm_powerWeightMeasure_eq`,
  `Papers.arxiv_2305_08214.memLp_powerWeightMeasure_iff`,
  `Papers.arxiv_2305_08214.norm_lp_powerWeightMeasure_eq`, and
  `Papers.arxiv_2305_08214.norm_rpow_lp_powerWeightMeasure_eq`.
* `Papers.arxiv_2305_08214.powerWeightLpIsometry`,
  `Papers.arxiv_2305_08214.powerWeightL2Isometry`: weight-transfer linear isometric equivalences
  onto unweighted `L^p(ℝ)` and `L^2(ℝ)`, with
  `Papers.arxiv_2305_08214.coeFn_powerWeightLpIsometry`,
  `Papers.arxiv_2305_08214.coeFn_powerWeightLpIsometry_symm`,
  `Papers.arxiv_2305_08214.coeFn_powerWeightL2Isometry`, and
  `Papers.arxiv_2305_08214.coeFn_powerWeightL2Isometry_symm`.
* `Papers.arxiv_2305_08214.WeightedSobolevH`,
  `Papers.arxiv_2305_08214.WeightedSobolevFirst`,
  `Papers.arxiv_2305_08214.WeightedSobolevSecond`: the three weighted spaces of the paper, with
  norm formulas and linear isometric identifications
  `Papers.arxiv_2305_08214.weightedSobolevFirstTwoIso`,
  `Papers.arxiv_2305_08214.weightedSobolevSecondTwoIso`, and
  `Papers.arxiv_2305_08214.weightedSobolevSecondEquivFirst`.
* `Papers.arxiv_2305_08214.IsPowerBoundedKernel`,
  `Papers.arxiv_2305_08214.IsPowerEquivKernel`,
  `Papers.arxiv_2305_08214.modelPowerKernel`: upper and two-sided power kernel conditions and the
  canonical kernel `(x, y) ↦ (1 + |x| + |y|) ^ (-κ)`, with
  `Papers.arxiv_2305_08214.norm_modelPowerKernel` and
  `Papers.arxiv_2305_08214.abs_one_add_abs_add_abs_rpow`.
* `Papers.arxiv_2305_08214.holderConjugate_of_one_lt_and_inv_add`: constructs
  `Real.HolderConjugate p q` from `1 < p` and `1 / p + 1 / q = 1`.

## Source correspondence

* `arXiv:2305.08214v1`, Section 2 (norm `‖f‖_s` and space $H^s(\mathbb{R})$):
  `Papers.arxiv_2305_08214.WeightedSobolevH`,
  `Papers.arxiv_2305_08214.norm_weightedSobolevH_eq`,
  `Papers.arxiv_2305_08214.norm_sq_weightedSobolevH_eq`.
* `arXiv:2305.08214v1`, Section 2, equation `(1)` (`|K(x, y)| ∼ (1 + |x| + |y|)^{-κ}`):
  `Papers.arxiv_2305_08214.IsPowerBoundedKernel`,
  `Papers.arxiv_2305_08214.IsPowerEquivKernel`,
  `Papers.arxiv_2305_08214.modelPowerKernel`.
* `arXiv:2305.08214v1`, Section 3.1 (norm `‖f‖_{s,p}`, space $H^{s,p}(\mathbb{R})$, and
  identification $H^{s,2}(\mathbb{R}) \equiv H^s(\mathbb{R})$):
  `Papers.arxiv_2305_08214.WeightedSobolevFirst`,
  `Papers.arxiv_2305_08214.norm_weightedSobolevFirst_eq`,
  `Papers.arxiv_2305_08214.norm_rpow_weightedSobolevFirst_eq`,
  `Papers.arxiv_2305_08214.weightedSobolevFirstTwoIso`.
* `arXiv:2305.08214v1`, Section 3.2 (norm `‖f‖_{p,s}`, space $H^{p,s}(\mathbb{R})$, and
  identification at $p = 2$ with $H^s(\mathbb{R})$):
  `Papers.arxiv_2305_08214.WeightedSobolevSecond`,
  `Papers.arxiv_2305_08214.norm_weightedSobolevSecond_eq`,
  `Papers.arxiv_2305_08214.norm_rpow_weightedSobolevSecond_eq`,
  `Papers.arxiv_2305_08214.weightedSobolevSecondTwoIso`,
  `Papers.arxiv_2305_08214.weightedSobolevSecondEquivFirst`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08214

open MeasureTheory
open scoped ENNReal NNReal

/-! ### Exponent `Fact` instances and Hölder conjugate helper -/

/-- `1 < (2 : ℝ)` packaged as a `Fact` instance for `p = 2` specializations of `L^p` spaces. -/
scoped instance instFactOneLtTwoReal : Fact (1 < (2 : ℝ)) := ⟨one_lt_two⟩

/-- `1 < (4 : ℝ)` packaged as a `Fact` instance for concrete `p = 4` weighted `L^p` spaces. -/
scoped instance instFactOneLtFourReal : Fact (1 < (4 : ℝ)) := ⟨by norm_num⟩

/-- Weakens `Fact (1 < p)` to `Fact (1 ≤ p)` for real `L^p` exponents. -/
scoped instance instFactOneLeOfFactOneLt {p : ℝ} [Fact (1 < p)] : Fact (1 ≤ p) :=
  ⟨(Fact.out : 1 < p).le⟩

/-- Lifts `Fact (1 ≤ p)` on `ℝ` to `Fact (1 ≤ ENNReal.ofReal p)` for `MeasureTheory.Lp`. -/
scoped instance instFactOneLeENNRealOfReal {p : ℝ} [Fact (1 ≤ p)] :
    Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.one_le_ofReal.2 Fact.out⟩

/-- If `1 < p` and `1 / p + 1 / q = 1`, then `(p, q)` is a Hölder conjugate pair; in particular
`0 < q` and `1 < q`. -/
theorem holderConjugate_of_one_lt_and_inv_add {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) :
    p.HolderConjugate q := by
  refine Real.holderConjugate_iff.2 ⟨hp, ?_⟩
  simpa only [one_div] using hpq

/-! ### Power-weighted Lebesgue measure on `ℝ` -/

/-- Strictly positive base `1 + |x| > 0` of the one-dimensional power weight at any `x : ℝ`. -/
theorem one_add_abs_pos (x : ℝ) : 0 < 1 + |x| := by positivity

/-- Strict positivity `(1 + |x|) ^ r > 0` of the power weight for all `r x : ℝ`. -/
theorem one_add_abs_rpow_pos (r x : ℝ) : 0 < (1 + |x|) ^ r :=
  Real.rpow_pos_of_pos (one_add_abs_pos x) r

/-- Nonnegativity `0 ≤ (1 + |x|) ^ r` of the power weight for all `r x : ℝ`. -/
theorem one_add_abs_rpow_nonneg (r x : ℝ) : 0 ≤ (1 + |x|) ^ r :=
  (one_add_abs_rpow_pos r x).le

/-- Continuity of the real power weight `x ↦ (1 + |x|) ^ r` on `ℝ`. -/
theorem continuous_one_add_abs_rpow (r : ℝ) : Continuous fun x : ℝ ↦ (1 + |x|) ^ r :=
  (continuous_const.add continuous_abs).rpow_const fun x ↦ Or.inl (one_add_abs_pos x).ne'

/-- Lebesgue measure on `ℝ` weighted by the power density `x ↦ (1 + |x|) ^ r`. -/
noncomputable def powerWeightMeasure (r : ℝ) : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ ENNReal.ofReal ((1 + |x|) ^ r)

/-- Unfolding equation for `powerWeightMeasure`. -/
theorem powerWeightMeasure_def (r : ℝ) :
    powerWeightMeasure r = volume.withDensity fun x : ℝ ↦ ENNReal.ofReal ((1 + |x|) ^ r) := by
  rfl

/-- `powerWeightMeasure r` is locally finite because `x ↦ (1 + |x|) ^ r` is continuous on `ℝ`. -/
instance instIsLocallyFiniteMeasurePowerWeightMeasure (r : ℝ) :
    IsLocallyFiniteMeasure (powerWeightMeasure r) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_one_add_abs_rpow r)

/-- `powerWeightMeasure r` is σ-finite (and therefore automatically `SFinite`). -/
instance instSigmaFinitePowerWeightMeasure (r : ℝ) : SigmaFinite (powerWeightMeasure r) :=
  inferInstanceAs (SigmaFinite (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal ((1 + |x|) ^ r)))

/-- `powerWeightMeasure r` is absolutely continuous with respect to Lebesgue measure on `ℝ`. -/
theorem powerWeightMeasure_absolutelyContinuous (r : ℝ) : powerWeightMeasure r ≪ volume :=
  withDensity_absolutelyContinuous volume _

/-- Lebesgue measure on `ℝ` is absolutely continuous with respect to `powerWeightMeasure r`
because `(1 + |x|) ^ r > 0` everywhere. -/
theorem volume_absolutelyContinuous_powerWeightMeasure (r : ℝ) : volume ≪ powerWeightMeasure r :=
  withDensity_absolutelyContinuous'
    (continuous_one_add_abs_rpow r).measurable.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun x ↦
      (ENNReal.ofReal_pos.2 (one_add_abs_rpow_pos r x)).ne')

@[simp, grind =]
theorem ae_powerWeightMeasure_iff {r : ℝ} {P : ℝ → Prop} :
    (∀ᵐ x ∂powerWeightMeasure r, P x) ↔ ∀ᵐ x : ℝ, P x :=
  ⟨fun h ↦ (volume_absolutelyContinuous_powerWeightMeasure r).ae_le h,
   fun h ↦ (powerWeightMeasure_absolutelyContinuous r).ae_le h⟩

@[simp]
theorem ae_eq_powerWeightMeasure_iff {α : Type*} {r : ℝ} {f g : ℝ → α} :
    (f =ᵐ[powerWeightMeasure r] g) ↔ f =ᵐ[volume] g :=
  ae_powerWeightMeasure_iff

@[simp]
theorem aestronglyMeasurable_powerWeightMeasure_iff {β : Type*} [TopologicalSpace β] {r : ℝ}
    {f : ℝ → β} :
    AEStronglyMeasurable f (powerWeightMeasure r) ↔ AEStronglyMeasurable f volume :=
  ⟨fun h ↦ h.mono_ac (volume_absolutelyContinuous_powerWeightMeasure r),
   fun h ↦ h.mono_ac (powerWeightMeasure_absolutelyContinuous r)⟩

/-- Lower Lebesgue integral against `powerWeightMeasure r` written against unweighted Lebesgue
measure on `ℝ`. -/
theorem lintegral_powerWeightMeasure {r : ℝ} (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂powerWeightMeasure r =
      ∫⁻ x : ℝ, ENNReal.ofReal ((1 + |x|) ^ r) * f x :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable volume
    (continuous_one_add_abs_rpow r).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f

/-- Bochner integrability against `powerWeightMeasure r` is equivalent to unweighted Lebesgue
integrability of `x ↦ (1 + |x|) ^ r • f x`. -/
theorem integrable_powerWeightMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {f : ℝ → E} :
    Integrable f (powerWeightMeasure r) ↔
      Integrable (fun x : ℝ ↦ ((1 + |x|) ^ r : ℝ) • f x) volume := by
  rw [powerWeightMeasure_def,
    integrable_withDensity_iff_integrable_smul'
      (continuous_one_add_abs_rpow r).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (one_add_abs_rpow_nonneg r x)]

/-- Bochner integral against `powerWeightMeasure r` written against unweighted Lebesgue measure on
`ℝ`. -/
theorem integral_powerWeightMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}
    (f : ℝ → E) :
    ∫ x, f x ∂powerWeightMeasure r = ∫ x : ℝ, ((1 + |x|) ^ r : ℝ) • f x := by
  rw [powerWeightMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_one_add_abs_rpow r).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (one_add_abs_rpow_nonneg r x)]

/-- Explicit formula for `eLpNorm` with respect to `powerWeightMeasure r` for `0 < p` and an
a.e. strongly measurable function `f`. -/
theorem eLpNorm_powerWeightMeasure_eq {𝕜 : Type*} [NormedAddCommGroup 𝕜] {p : ℝ} (hp : 0 < p)
    {r : ℝ} {f : ℝ → 𝕜} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f (ENNReal.ofReal p) (powerWeightMeasure r) =
      (∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ p * (1 + |x|) ^ r)) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hfm : AEStronglyMeasurable f (powerWeightMeasure r) :=
    aestronglyMeasurable_powerWeightMeasure_iff.2 hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hfm,
    ENNReal.toReal_ofReal hp.le, lintegral_powerWeightMeasure]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [mul_comm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) p)]

/-- Membership in `L^p(powerWeightMeasure r)` for `0 < p` is equivalent to a.e. strong measurability
and Lebesgue integrability of `x ↦ ‖f x‖ ^ p * (1 + |x|) ^ r`. -/
theorem memLp_powerWeightMeasure_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜] {p : ℝ} (hp : 0 < p)
    {r : ℝ} {f : ℝ → 𝕜} :
    MemLp f (ENNReal.ofReal p) (powerWeightMeasure r) ↔
      AEStronglyMeasurable f volume ∧
        Integrable (fun x : ℝ ↦ ‖f x‖ ^ p * (1 + |x|) ^ r) volume := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  by_cases hf : AEStronglyMeasurable f volume
  · have hfm : AEStronglyMeasurable f (powerWeightMeasure r) :=
      aestronglyMeasurable_powerWeightMeasure_iff.2 hf
    rw [← integrable_norm_rpow_iff hfm hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
      powerWeightMeasure_def,
      integrable_withDensity_iff (continuous_one_add_abs_rpow r).measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [hf, true_and]
    refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (one_add_abs_rpow_nonneg r x)]
  · exact ⟨fun h ↦ (hf (aestronglyMeasurable_powerWeightMeasure_iff.1 h.aestronglyMeasurable)).elim,
      fun h ↦ (hf h.1).elim⟩

/-- Norm of `f : Lp 𝕜 (ENNReal.ofReal p) (powerWeightMeasure r)` as an unweighted Lebesgue integral
over `ℝ`. -/
theorem norm_lp_powerWeightMeasure_eq {𝕜 : Type*} [NormedAddCommGroup 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {r : ℝ} (f : Lp 𝕜 (ENNReal.ofReal p) (powerWeightMeasure r)) :
    ‖f‖ = (∫ x : ℝ, ‖f x‖ ^ p * (1 + |x|) ^ r) ^ (1 / p) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  change lpNorm f (ENNReal.ofReal p) (powerWeightMeasure r) = _
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable f),
    ENNReal.toReal_ofReal hp.le, integral_powerWeightMeasure, ← one_div]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- `p`-th power of the norm of `f : Lp 𝕜 (ENNReal.ofReal p) (powerWeightMeasure r)` as an
unweighted Lebesgue integral over `ℝ`. -/
theorem norm_rpow_lp_powerWeightMeasure_eq {𝕜 : Type*} [NormedAddCommGroup 𝕜] {p : ℝ}
    [Fact (1 ≤ p)] {r : ℝ} (f : Lp 𝕜 (ENNReal.ofReal p) (powerWeightMeasure r)) :
    ‖f‖ ^ p = ∫ x : ℝ, ‖f x‖ ^ p * (1 + |x|) ^ r := by
  have hp : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hint_nonneg : 0 ≤ ∫ x : ℝ, ‖f x‖ ^ p * (1 + |x|) ^ r :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (one_add_abs_rpow_nonneg r x)
  rw [norm_lp_powerWeightMeasure_eq, ← Real.rpow_mul hint_nonneg, one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-! ### Weight-transfer linear isometries onto unweighted `L^p(ℝ)` -/

/-- Core `eLpNorm` identity: multiplying by `(1 + |x|) ^ (r / p)` transfers `powerWeightMeasure r`
to unweighted Lebesgue measure on `ℝ` for every `0 < p`. -/
private theorem eLpNorm_rpow_smul_eq_eLpNorm_powerWeightMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p) (r : ℝ) (f : ℝ → E) :
    eLpNorm (fun x : ℝ ↦ ((1 + |x|) ^ (r / p) : ℝ) • f x) (ENNReal.ofReal p) volume =
      eLpNorm f (ENNReal.ofReal p) (powerWeightMeasure r) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  by_cases hf : AEStronglyMeasurable f volume
  · have hsmul : AEStronglyMeasurable (fun x : ℝ ↦ ((1 + |x|) ^ (r / p) : ℝ) • f x) volume :=
      (continuous_one_add_abs_rpow (r / p)).aestronglyMeasurable.smul hf
    have hfm : AEStronglyMeasurable f (powerWeightMeasure r) :=
      aestronglyMeasurable_powerWeightMeasure_iff.2 hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hsmul,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hfm,
      ENNReal.toReal_ofReal hp.le, lintegral_powerWeightMeasure]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      Real.eNorm_of_nonneg (one_add_abs_rpow_nonneg (r / p) x),
      ENNReal.ofReal_rpow_of_nonneg (one_add_abs_rpow_nonneg (r / p) x) hp.le,
      ← Real.rpow_mul (one_add_abs_pos x).le, div_mul_cancel₀ r hp.ne']
  · have hnot_smul :
        ¬AEStronglyMeasurable (fun x : ℝ ↦ ((1 + |x|) ^ (r / p) : ℝ) • f x) volume := by
      intro hsmul
      refine hf ?_
      have hrec : AEStronglyMeasurable
          (fun x : ℝ ↦ ((1 + |x|) ^ (-r / p) : ℝ) •
            (((1 + |x|) ^ (r / p) : ℝ) • f x)) volume :=
        (continuous_one_add_abs_rpow (-r / p)).aestronglyMeasurable.smul hsmul
      refine hrec.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [smul_smul, ← Real.rpow_add (one_add_abs_pos x), neg_div, neg_add_cancel,
        Real.rpow_zero, one_smul]
    have hnot_f : ¬AEStronglyMeasurable f (powerWeightMeasure r) :=
      fun hfm ↦ hf (aestronglyMeasurable_powerWeightMeasure_iff.1 hfm)
    rw [eLpNorm_of_not_aestronglyMeasurable hnot_smul,
      eLpNorm_of_not_aestronglyMeasurable hnot_f]

private theorem memLp_rpow_smul_of_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)] (r : ℝ)
    (f : Lp 𝕜 (ENNReal.ofReal p) (powerWeightMeasure r)) :
    MemLp (fun x : ℝ ↦ ((1 + |x|) ^ (r / p) : ℝ) • f x) (ENNReal.ofReal p)
      (volume : Measure ℝ) := by
  have hp : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  rw [memLp_iff, eLpNorm_rpow_smul_eq_eLpNorm_powerWeightMeasure hp r]
  exact Lp.eLpNorm_lt_top f

private theorem memLp_neg_rpow_smul_of_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)] (r : ℝ)
    (g : Lp 𝕜 (ENNReal.ofReal p) (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ ((1 + |x|) ^ (-r / p) : ℝ) • g x)
      (ENNReal.ofReal p) (powerWeightMeasure r) := by
  have hp : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  rw [memLp_iff, ← eLpNorm_rpow_smul_eq_eLpNorm_powerWeightMeasure hp r]
  refine (eLpNorm_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans_lt (Lp.eLpNorm_lt_top g)
  rw [smul_smul, ← Real.rpow_add (one_add_abs_pos x), neg_div, add_neg_cancel, Real.rpow_zero,
    one_smul]

/-- Weight-transfer linear isometric equivalence from
`Lp 𝕜 (ENNReal.ofReal p) (powerWeightMeasure r)` onto unweighted `Lp 𝕜 (ENNReal.ofReal p) volume`,
given almost everywhere by multiplying by `(1 + |x|) ^ (r / p)`. -/
noncomputable def powerWeightLpIsometry (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) [Fact (1 ≤ p)] (r : ℝ) :
    Lp 𝕜 (ENNReal.ofReal p) (powerWeightMeasure r) ≃ₗᵢ[𝕜]
      Lp 𝕜 (ENNReal.ofReal p) (volume : Measure ℝ) where
  toFun f := (memLp_rpow_smul_of_lp r f).toLp _
  invFun g := (memLp_neg_rpow_smul_of_lp r g).toLp _
  map_add' f₁ f₂ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_eq_powerWeightMeasure_iff.1 (Lp.coeFn_add f₁ f₂)] with x hx
    simp only [Pi.add_apply, hx, smul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_eq_powerWeightMeasure_iff.1 (Lp.coeFn_smul c f)] with x hx
    rw [Pi.smul_apply, hx, Pi.smul_apply, smul_comm]
  left_inv f := by
    refine Lp.ext ?_
    rw [ae_eq_powerWeightMeasure_iff]
    filter_upwards [ae_eq_powerWeightMeasure_iff.1
        (MemLp.coeFn_toLp (memLp_neg_rpow_smul_of_lp r ((memLp_rpow_smul_of_lp r f).toLp _))),
      MemLp.coeFn_toLp (memLp_rpow_smul_of_lp r f)] with x h₁ h₂
    rw [h₁, h₂, smul_smul, ← Real.rpow_add (one_add_abs_pos x), neg_div, neg_add_cancel,
      Real.rpow_zero, one_smul]
  right_inv g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp
        (memLp_rpow_smul_of_lp r ((memLp_neg_rpow_smul_of_lp r g).toLp _)),
      ae_eq_powerWeightMeasure_iff.1 (MemLp.coeFn_toLp (memLp_neg_rpow_smul_of_lp r g))]
      with x h₁ h₂
    rw [h₁, h₂, smul_smul, ← Real.rpow_add (one_add_abs_pos x), neg_div, add_neg_cancel,
      Real.rpow_zero, one_smul]
  norm_map' f := (Lp.norm_toLp _ (memLp_rpow_smul_of_lp r f)).trans <| by
    have hp : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
    rw [Lp.norm_def, eLpNorm_rpow_smul_eq_eLpNorm_powerWeightMeasure hp r]

/-- Almost-everywhere formula for `powerWeightLpIsometry`: multiplication by
`(1 + |x|) ^ (r / p)`. -/
theorem coeFn_powerWeightLpIsometry {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)] {r : ℝ}
    (f : Lp 𝕜 (ENNReal.ofReal p) (powerWeightMeasure r)) :
    ∀ᵐ x : ℝ, powerWeightLpIsometry 𝕜 p r f x = ((1 + |x|) ^ (r / p) : ℝ) • f x :=
  MemLp.coeFn_toLp (memLp_rpow_smul_of_lp r f)

/-- Almost-everywhere formula for `(powerWeightLpIsometry 𝕜 p r).symm`: multiplication by
`(1 + |x|) ^ (-r / p)`. -/
theorem coeFn_powerWeightLpIsometry_symm {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)] {r : ℝ}
    (g : Lp 𝕜 (ENNReal.ofReal p) (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ, (powerWeightLpIsometry 𝕜 p r).symm g x = ((1 + |x|) ^ (-r / p) : ℝ) • g x :=
  ae_eq_powerWeightMeasure_iff.1 (MemLp.coeFn_toLp (memLp_neg_rpow_smul_of_lp r g))

private theorem memLp_of_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p₁ p₂ : ℝ≥0∞} {μ₁ μ₂ : Measure α} (hp : p₁ = p₂) (hμ : μ₁ = μ₂) (f : Lp E p₁ μ₁) :
    MemLp (f : α → E) p₂ μ₂ := by
  rw [memLp_iff, ← hp, ← hμ]
  exact Lp.eLpNorm_lt_top f

/-- Congruence of `MeasureTheory.Lp` across equal exponents and equal measures, preserving the
underlying equivalence class almost everywhere. -/
private noncomputable def lpCongr (𝕜 : Type*) {α : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] {μ₁ μ₂ : Measure α}
    (hp : p₁ = p₂) (hμ : μ₁ = μ₂) :
    Lp 𝕜 p₁ μ₁ ≃ₗᵢ[𝕜] Lp 𝕜 p₂ μ₂ where
  toFun f := (memLp_of_eq hp hμ f).toLp (f : α → 𝕜)
  invFun g := (memLp_of_eq hp.symm hμ.symm g).toLp (g : α → 𝕜)
  map_add' f₁ f₂ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    exact (Lp.coeFn_add f₁ f₂).filter_mono (by rw [hμ])
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    exact (Lp.coeFn_smul c f).filter_mono (by rw [hμ])
  left_inv f := by
    refine Lp.ext ?_
    exact (MemLp.coeFn_toLp _).trans ((MemLp.coeFn_toLp _).filter_mono (by rw [hμ]))
  right_inv g := by
    refine Lp.ext ?_
    exact (MemLp.coeFn_toLp _).trans ((MemLp.coeFn_toLp _).filter_mono (by rw [hμ]))
  norm_map' f := (Lp.norm_toLp _ (memLp_of_eq hp hμ f)).trans <| by
    rw [Lp.norm_def, ← hp, ← hμ]

private theorem coeFn_lpCongr {𝕜 α : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] {μ₁ μ₂ : Measure α}
    (hp : p₁ = p₂) (hμ : μ₁ = μ₂) (f : Lp 𝕜 p₁ μ₁) :
    (lpCongr 𝕜 hp hμ f : α → 𝕜) =ᵐ[μ₂] (f : α → 𝕜) :=
  MemLp.coeFn_toLp (memLp_of_eq hp hμ f)

private theorem coeFn_lpCongr_symm {𝕜 α : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] {μ₁ μ₂ : Measure α}
    (hp : p₁ = p₂) (hμ : μ₁ = μ₂) (g : Lp 𝕜 p₂ μ₂) :
    ((lpCongr 𝕜 hp hμ).symm g : α → 𝕜) =ᵐ[μ₁] (g : α → 𝕜) :=
  MemLp.coeFn_toLp (memLp_of_eq hp.symm hμ.symm g)

/-- Weight-transfer linear isometric equivalence from `Lp 𝕜 2 (powerWeightMeasure r)` onto
`Lp 𝕜 (ENNReal.ofReal 2) volume`, bridging exponent `2 : ℝ≥0∞` and `ENNReal.ofReal 2` via
`powerWeightLpIsometry 𝕜 2 r`. -/
noncomputable def powerWeightL2Isometry (𝕜 : Type*) [RCLike 𝕜] (r : ℝ) :
    Lp 𝕜 2 (powerWeightMeasure r) ≃ₗᵢ[𝕜] Lp 𝕜 (ENNReal.ofReal 2) (volume : Measure ℝ) :=
  (lpCongr 𝕜 (ENNReal.ofReal_ofNat 2).symm rfl).trans (powerWeightLpIsometry 𝕜 2 r)

/-- Almost-everywhere formula for `powerWeightL2Isometry`: multiplication by
`(1 + |x|) ^ (r / 2)`. -/
theorem coeFn_powerWeightL2Isometry {𝕜 : Type*} [RCLike 𝕜] {r : ℝ}
    (f : Lp 𝕜 2 (powerWeightMeasure r)) :
    ∀ᵐ x : ℝ, powerWeightL2Isometry 𝕜 r f x = ((1 + |x|) ^ (r / 2) : ℝ) • f x := by
  have h₁ := coeFn_powerWeightLpIsometry
    (lpCongr 𝕜 (ENNReal.ofReal_ofNat 2).symm (rfl : powerWeightMeasure r = _) f)
  have h₂ := ae_eq_powerWeightMeasure_iff.1
    (coeFn_lpCongr (ENNReal.ofReal_ofNat 2).symm (rfl : powerWeightMeasure r = _) f)
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  exact hx₁.trans (congrArg _ hx₂)

/-- Almost-everywhere formula for `(powerWeightL2Isometry 𝕜 r).symm`: multiplication by
`(1 + |x|) ^ (-r / 2)`. -/
theorem coeFn_powerWeightL2Isometry_symm {𝕜 : Type*} [RCLike 𝕜] {r : ℝ}
    (g : Lp 𝕜 (ENNReal.ofReal 2) (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ, (powerWeightL2Isometry 𝕜 r).symm g x = ((1 + |x|) ^ (-r / 2) : ℝ) • g x := by
  have h₁ := ae_eq_powerWeightMeasure_iff.1
    (coeFn_lpCongr_symm (ENNReal.ofReal_ofNat 2).symm (rfl : powerWeightMeasure r = _)
      ((powerWeightLpIsometry 𝕜 2 r).symm g))
  filter_upwards [h₁, coeFn_powerWeightLpIsometry_symm g] with x hx₁ hx₂
  exact hx₁.trans hx₂

/-! ### The three weighted function spaces of `arXiv:2305.08214v1` -/

/-- The weighted Hilbert space $H^s(\mathbb{R})$ with norm
$\|f\|_s = (\int_{\mathbb{R}} |f(x)|^2 (1 + |x|)^{2s}\,dx)^{1/2}$. -/
abbrev WeightedSobolevH (𝕜 : Type*) [NormedAddCommGroup 𝕜] (s : ℝ) : Type _ :=
  Lp 𝕜 2 (powerWeightMeasure (2 * s))

/-- Norm of `f : WeightedSobolevH 𝕜 s` as the square root of the `(1 + |x|) ^ (2 * s)`-weighted
`L^2` integral on `ℝ`. -/
theorem norm_weightedSobolevH_eq {𝕜 : Type*} [NormedAddCommGroup 𝕜] {s : ℝ}
    (f : WeightedSobolevH 𝕜 s) :
    ‖f‖ = (∫ x : ℝ, ‖f x‖ ^ 2 * (1 + |x|) ^ (2 * s)) ^ ((1 : ℝ) / 2) := by
  change lpNorm f 2 (powerWeightMeasure (2 * s)) = _
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat, integral_powerWeightMeasure, ← one_div]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.rpow_two, smul_eq_mul, mul_comm]

/-- Squared norm of `f : WeightedSobolevH 𝕜 s` as the `(1 + |x|) ^ (2 * s)`-weighted `L^2`
integral on `ℝ`. -/
theorem norm_sq_weightedSobolevH_eq {𝕜 : Type*} [NormedAddCommGroup 𝕜] {s : ℝ}
    (f : WeightedSobolevH 𝕜 s) :
    ‖f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 * (1 + |x|) ^ (2 * s) := by
  have hint_nonneg : 0 ≤ ∫ x : ℝ, ‖f x‖ ^ 2 * (1 + |x|) ^ (2 * s) :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (one_add_abs_rpow_nonneg (2 * s) x)
  rw [norm_weightedSobolevH_eq, ← Real.rpow_two, ← Real.rpow_mul hint_nonneg]
  norm_num

/-- The first weighted Banach-space generalization $H^{s,p}(\mathbb{R})$ with norm
$\|f\|_{s,p} = (\int_{\mathbb{R}} |f(x)|^p (1 + |x|)^{ps}\,dx)^{1/p}$. -/
abbrev WeightedSobolevFirst (𝕜 : Type*) [NormedAddCommGroup 𝕜] (s p : ℝ) : Type _ :=
  Lp 𝕜 (ENNReal.ofReal p) (powerWeightMeasure (p * s))

/-- Norm formula for `f : WeightedSobolevFirst 𝕜 s p` when `1 ≤ p`. -/
theorem norm_weightedSobolevFirst_eq {𝕜 : Type*} [NormedAddCommGroup 𝕜] {s p : ℝ} [Fact (1 ≤ p)]
    (f : WeightedSobolevFirst 𝕜 s p) :
    ‖f‖ = (∫ x : ℝ, ‖f x‖ ^ p * (1 + |x|) ^ (p * s)) ^ (1 / p) :=
  norm_lp_powerWeightMeasure_eq f

/-- `p`-th power norm formula for `f : WeightedSobolevFirst 𝕜 s p` when `1 ≤ p`. -/
theorem norm_rpow_weightedSobolevFirst_eq {𝕜 : Type*} [NormedAddCommGroup 𝕜] {s p : ℝ}
    [Fact (1 ≤ p)] (f : WeightedSobolevFirst 𝕜 s p) :
    ‖f‖ ^ p = ∫ x : ℝ, ‖f x‖ ^ p * (1 + |x|) ^ (p * s) :=
  norm_rpow_lp_powerWeightMeasure_eq f

/-- Linear isometric identification `H^{s,2}(ℝ) ≃ₗᵢ[𝕜] H^s(ℝ)` acting almost everywhere as the
identity on underlying functions. -/
noncomputable def weightedSobolevFirstTwoIso (𝕜 : Type*) [RCLike 𝕜] (s : ℝ) :
    WeightedSobolevFirst 𝕜 s 2 ≃ₗᵢ[𝕜] WeightedSobolevH 𝕜 s :=
  lpCongr 𝕜 (ENNReal.ofReal_ofNat 2) rfl

/-- Almost-everywhere identity formula for `weightedSobolevFirstTwoIso`. -/
theorem coeFn_weightedSobolevFirstTwoIso {𝕜 : Type*} [RCLike 𝕜] {s : ℝ}
    (f : WeightedSobolevFirst 𝕜 s 2) :
    ∀ᵐ x : ℝ, weightedSobolevFirstTwoIso 𝕜 s f x = f x :=
  ae_eq_powerWeightMeasure_iff.1 (coeFn_lpCongr (ENNReal.ofReal_ofNat 2) rfl f)

/-- Almost-everywhere identity formula for `(weightedSobolevFirstTwoIso 𝕜 s).symm`. -/
theorem coeFn_weightedSobolevFirstTwoIso_symm {𝕜 : Type*} [RCLike 𝕜] {s : ℝ}
    (f : WeightedSobolevH 𝕜 s) :
    ∀ᵐ x : ℝ, (weightedSobolevFirstTwoIso 𝕜 s).symm f x = f x :=
  ae_eq_powerWeightMeasure_iff.1 (coeFn_lpCongr_symm (ENNReal.ofReal_ofNat 2) rfl f)

/-- The second weighted Banach-space generalization $H^{p,s}(\mathbb{R})$ with norm
$\|f\|_{p,s} = (\int_{\mathbb{R}} |f(x)|^p (1 + |x|)^{2s}\,dx)^{1/p}$. -/
abbrev WeightedSobolevSecond (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p s : ℝ) : Type _ :=
  Lp 𝕜 (ENNReal.ofReal p) (powerWeightMeasure (2 * s))

/-- Norm formula for `f : WeightedSobolevSecond 𝕜 p s` when `1 ≤ p`. -/
theorem norm_weightedSobolevSecond_eq {𝕜 : Type*} [NormedAddCommGroup 𝕜] {p s : ℝ} [Fact (1 ≤ p)]
    (f : WeightedSobolevSecond 𝕜 p s) :
    ‖f‖ = (∫ x : ℝ, ‖f x‖ ^ p * (1 + |x|) ^ (2 * s)) ^ (1 / p) :=
  norm_lp_powerWeightMeasure_eq f

/-- `p`-th power norm formula for `f : WeightedSobolevSecond 𝕜 p s` when `1 ≤ p`. -/
theorem norm_rpow_weightedSobolevSecond_eq {𝕜 : Type*} [NormedAddCommGroup 𝕜] {p s : ℝ}
    [Fact (1 ≤ p)] (f : WeightedSobolevSecond 𝕜 p s) :
    ‖f‖ ^ p = ∫ x : ℝ, ‖f x‖ ^ p * (1 + |x|) ^ (2 * s) :=
  norm_rpow_lp_powerWeightMeasure_eq f

/-- Linear isometric identification `H^{2,s}(ℝ) ≃ₗᵢ[𝕜] H^s(ℝ)` at `p = 2`, acting almost
everywhere as the identity on underlying functions. -/
noncomputable def weightedSobolevSecondTwoIso (𝕜 : Type*) [RCLike 𝕜] (s : ℝ) :
    WeightedSobolevSecond 𝕜 2 s ≃ₗᵢ[𝕜] WeightedSobolevH 𝕜 s :=
  lpCongr 𝕜 (ENNReal.ofReal_ofNat 2) rfl

/-- Almost-everywhere identity formula for `weightedSobolevSecondTwoIso`. -/
theorem coeFn_weightedSobolevSecondTwoIso {𝕜 : Type*} [RCLike 𝕜] {s : ℝ}
    (f : WeightedSobolevSecond 𝕜 2 s) :
    ∀ᵐ x : ℝ, weightedSobolevSecondTwoIso 𝕜 s f x = f x :=
  ae_eq_powerWeightMeasure_iff.1 (coeFn_lpCongr (ENNReal.ofReal_ofNat 2) rfl f)

/-- Almost-everywhere identity formula for `(weightedSobolevSecondTwoIso 𝕜 s).symm`. -/
theorem coeFn_weightedSobolevSecondTwoIso_symm {𝕜 : Type*} [RCLike 𝕜] {s : ℝ}
    (f : WeightedSobolevH 𝕜 s) :
    ∀ᵐ x : ℝ, (weightedSobolevSecondTwoIso 𝕜 s).symm f x = f x :=
  ae_eq_powerWeightMeasure_iff.1 (coeFn_lpCongr_symm (ENNReal.ofReal_ofNat 2) rfl f)

private theorem powerWeightMeasure_two_mul_eq {p : ℝ} [Fact (1 ≤ p)] (s : ℝ) :
    powerWeightMeasure (2 * s) = powerWeightMeasure (p * (2 * s / p)) :=
  congrArg powerWeightMeasure
    (mul_div_cancel₀ (2 * s) (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').symm

/-- Linear isometric equivalence `H^{p,s}(ℝ) ≃ₗᵢ[𝕜] H^{2s/p,p}(ℝ)` for `1 ≤ p`, reducing the
second variant of weighted space to the first via `2 * s = p * (2 * s / p)`. -/
noncomputable def weightedSobolevSecondEquivFirst (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) [Fact (1 ≤ p)]
    (s : ℝ) :
    WeightedSobolevSecond 𝕜 p s ≃ₗᵢ[𝕜] WeightedSobolevFirst 𝕜 (2 * s / p) p :=
  lpCongr 𝕜 rfl (powerWeightMeasure_two_mul_eq s)

/-- Almost-everywhere identity formula for `weightedSobolevSecondEquivFirst`. -/
theorem coeFn_weightedSobolevSecondEquivFirst {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {s : ℝ} (f : WeightedSobolevSecond 𝕜 p s) :
    ∀ᵐ x : ℝ, weightedSobolevSecondEquivFirst 𝕜 p s f x = f x :=
  ae_eq_powerWeightMeasure_iff.1 (coeFn_lpCongr rfl (powerWeightMeasure_two_mul_eq s) f)

/-- Almost-everywhere identity formula for `(weightedSobolevSecondEquivFirst 𝕜 p s).symm`. -/
theorem coeFn_weightedSobolevSecondEquivFirst_symm {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {s : ℝ} (f : WeightedSobolevFirst 𝕜 (2 * s / p) p) :
    ∀ᵐ x : ℝ, (weightedSobolevSecondEquivFirst 𝕜 p s).symm f x = f x :=
  ae_eq_powerWeightMeasure_iff.1 (coeFn_lpCongr_symm rfl (powerWeightMeasure_two_mul_eq s) f)

/-! ### Power-bounded and power-equivalent integral kernels -/

/-- Upper power-growth kernel condition: `K` is a.e. strongly measurable on `ℝ × ℝ` and satisfies
`‖K x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ)` almost everywhere for some `C ≥ 0`. -/
def IsPowerBoundedKernel {𝕜 : Type*} [NormedAddCommGroup 𝕜] (K : ℝ → ℝ → 𝕜) (κ : ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) ∧
    ∃ C ≥ (0 : ℝ), ∀ᵐ z : ℝ × ℝ ∂volume.prod volume,
      ‖K z.1 z.2‖ ≤ C * (1 + |z.1| + |z.2|) ^ (-κ)

@[simp, grind =]
theorem isPowerBoundedKernel_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜] {K : ℝ → ℝ → 𝕜} {κ : ℝ} :
    IsPowerBoundedKernel K κ ↔
      AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) ∧
        ∃ C ≥ (0 : ℝ), ∀ᵐ z : ℝ × ℝ ∂volume.prod volume,
          ‖K z.1 z.2‖ ≤ C * (1 + |z.1| + |z.2|) ^ (-κ) :=
  Iff.rfl

/-- Uncurried product measurability extracted from `IsPowerBoundedKernel`. -/
theorem IsPowerBoundedKernel.aestronglyMeasurable {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {K : ℝ → ℝ → 𝕜} {κ : ℝ} (hK : IsPowerBoundedKernel K κ) :
    AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) :=
  hK.1

/-- Almost-everywhere upper bound extracted from `IsPowerBoundedKernel`. -/
theorem IsPowerBoundedKernel.exists_ae_norm_le {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {K : ℝ → ℝ → 𝕜} {κ : ℝ} (hK : IsPowerBoundedKernel K κ) :
    ∃ C ≥ (0 : ℝ), ∀ᵐ z : ℝ × ℝ ∂volume.prod volume,
      ‖K z.1 z.2‖ ≤ C * (1 + |z.1| + |z.2|) ^ (-κ) :=
  hK.2

/-- Constructs `IsPowerBoundedKernel K κ` from product measurability and a pointwise upper bound on
`ℝ × ℝ`. -/
theorem isPowerBoundedKernel_of_le {𝕜 : Type*} [NormedAddCommGroup 𝕜] {K : ℝ → ℝ → 𝕜} {κ C : ℝ}
    (hKm : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume)) (hC : 0 ≤ C)
    (hle : ∀ x y : ℝ, ‖K x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ)) :
    IsPowerBoundedKernel K κ :=
  ⟨hKm, C, hC, Filter.Eventually.of_forall fun z ↦ hle z.1 z.2⟩

/-- Two-sided power-equivalence kernel condition `|K(x, y)| ∼ (1 + |x| + |y|) ^ (-κ)`: `K` is a.e.
strongly measurable on `ℝ × ℝ` and comparable almost everywhere to `(1 + |x| + |y|) ^ (-κ)` with
strictly positive constants `c₁, c₂ > 0`. -/
def IsPowerEquivKernel {𝕜 : Type*} [NormedAddCommGroup 𝕜] (K : ℝ → ℝ → 𝕜) (κ : ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) ∧
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᵐ z : ℝ × ℝ ∂volume.prod volume,
      c₁ * (1 + |z.1| + |z.2|) ^ (-κ) ≤ ‖K z.1 z.2‖ ∧
        ‖K z.1 z.2‖ ≤ c₂ * (1 + |z.1| + |z.2|) ^ (-κ)

@[simp, grind =]
theorem isPowerEquivKernel_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜] {K : ℝ → ℝ → 𝕜} {κ : ℝ} :
    IsPowerEquivKernel K κ ↔
      AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) ∧
        ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᵐ z : ℝ × ℝ ∂volume.prod volume,
          c₁ * (1 + |z.1| + |z.2|) ^ (-κ) ≤ ‖K z.1 z.2‖ ∧
            ‖K z.1 z.2‖ ≤ c₂ * (1 + |z.1| + |z.2|) ^ (-κ) :=
  Iff.rfl

/-- Uncurried product measurability extracted from `IsPowerEquivKernel`. -/
theorem IsPowerEquivKernel.aestronglyMeasurable {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {K : ℝ → ℝ → 𝕜} {κ : ℝ} (hK : IsPowerEquivKernel K κ) :
    AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) :=
  hK.1

/-- Two-sided almost-everywhere bounds extracted from `IsPowerEquivKernel`. -/
theorem IsPowerEquivKernel.exists_ae_bounds {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {K : ℝ → ℝ → 𝕜} {κ : ℝ} (hK : IsPowerEquivKernel K κ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᵐ z : ℝ × ℝ ∂volume.prod volume,
      c₁ * (1 + |z.1| + |z.2|) ^ (-κ) ≤ ‖K z.1 z.2‖ ∧
        ‖K z.1 z.2‖ ≤ c₂ * (1 + |z.1| + |z.2|) ^ (-κ) :=
  hK.2

/-- Every kernel satisfying the two-sided equivalence `IsPowerEquivKernel K κ` also satisfies the
upper bound `IsPowerBoundedKernel K κ`. -/
theorem IsPowerEquivKernel.isPowerBoundedKernel {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {K : ℝ → ℝ → 𝕜} {κ : ℝ} (hK : IsPowerEquivKernel K κ) :
    IsPowerBoundedKernel K κ := by
  rcases hK with ⟨hKm, _, _, c₂, hc₂, hbounds⟩
  exact ⟨hKm, c₂, hc₂.le, hbounds.mono fun _ hz ↦ hz.2⟩

/-- Constructs `IsPowerEquivKernel K κ` from product measurability and pointwise two-sided bounds
on `ℝ × ℝ`. -/
theorem isPowerEquivKernel_of_bounds {𝕜 : Type*} [NormedAddCommGroup 𝕜] {K : ℝ → ℝ → 𝕜}
    {κ c₁ c₂ : ℝ} (hKm : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ x y : ℝ, c₁ * (1 + |x| + |y|) ^ (-κ) ≤ ‖K x y‖)
    (hhi : ∀ x y : ℝ, ‖K x y‖ ≤ c₂ * (1 + |x| + |y|) ^ (-κ)) :
    IsPowerEquivKernel K κ :=
  ⟨hKm, c₁, hc₁, c₂, hc₂, Filter.Eventually.of_forall fun z ↦ ⟨hlo z.1 z.2, hhi z.1 z.2⟩⟩

/-- Canonical model kernel `K(x, y) = (1 + |x| + |y|) ^ (-κ)` valued in `𝕜`. -/
noncomputable def modelPowerKernel (𝕜 : Type*) [RCLike 𝕜] (κ : ℝ) (x y : ℝ) : 𝕜 :=
  ((1 + |x| + |y|) ^ (-κ) : ℝ)

/-- Unfolding equation for `modelPowerKernel`. -/
theorem modelPowerKernel_def (𝕜 : Type*) [RCLike 𝕜] (κ : ℝ) :
    modelPowerKernel 𝕜 κ = fun x y : ℝ ↦ (((1 + |x| + |y|) ^ (-κ) : ℝ) : 𝕜) := by
  rfl

@[simp, grind =]
theorem modelPowerKernel_apply (𝕜 : Type*) [RCLike 𝕜] (κ x y : ℝ) :
    modelPowerKernel 𝕜 κ x y = (((1 + |x| + |y|) ^ (-κ) : ℝ) : 𝕜) := by
  rfl

/-- Absolute value of `(1 + |x| + |y|) ^ r` simplifies to `(1 + |x| + |y|) ^ r`. -/
theorem abs_one_add_abs_add_abs_rpow (x y r : ℝ) :
    |(1 + |x| + |y|) ^ r| = (1 + |x| + |y|) ^ r :=
  abs_of_pos (Real.rpow_pos_of_pos (by positivity) r)

/-- Norm of the canonical model kernel at `(x, y)`. -/
theorem norm_modelPowerKernel (𝕜 : Type*) [RCLike 𝕜] (κ x y : ℝ) :
    ‖modelPowerKernel 𝕜 κ x y‖ = (1 + |x| + |y|) ^ (-κ) := by
  simp [abs_one_add_abs_add_abs_rpow]

/-- The canonical model kernel `(x, y) ↦ (1 + |x| + |y|) ^ (-κ)` satisfies `IsPowerEquivKernel`. -/
theorem isPowerEquivKernel_modelPowerKernel (𝕜 : Type*) [RCLike 𝕜] (κ : ℝ) :
    IsPowerEquivKernel (modelPowerKernel 𝕜 κ) κ := by
  have hcont_base : Continuous fun z : ℝ × ℝ ↦ 1 + |z.1| + |z.2| :=
    (continuous_const.add continuous_fst.abs).add continuous_snd.abs
  have hcont : Continuous (Function.uncurry (modelPowerKernel 𝕜 κ)) :=
    RCLike.continuous_ofReal.comp
      (hcont_base.rpow_const fun z ↦ Or.inl (by positivity : (1 + |z.1| + |z.2|) ≠ 0))
  refine isPowerEquivKernel_of_bounds hcont.aestronglyMeasurable zero_lt_one zero_lt_one
    (fun x y ↦ ?_) (fun x y ↦ ?_) <;> simp [abs_one_add_abs_add_abs_rpow]

/-- The canonical model kernel `(x, y) ↦ (1 + |x| + |y|) ^ (-κ)` satisfies
`IsPowerBoundedKernel`. -/
theorem isPowerBoundedKernel_modelPowerKernel (𝕜 : Type*) [RCLike 𝕜] (κ : ℝ) :
    IsPowerBoundedKernel (modelPowerKernel 𝕜 κ) κ :=
  (isPowerEquivKernel_modelPowerKernel 𝕜 κ).isPowerBoundedKernel

end Papers.arxiv_2305_08214
