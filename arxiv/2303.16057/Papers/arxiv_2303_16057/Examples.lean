module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaimae Mezzat, Samir Kabbaj, Abdelkarim
   Bourouihia, "$K$-$b$-frames for Hilbert spaces and the $b$-adjoint operator",
   arXiv:2303.16057, https://arxiv.org/abs/2303.16057. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2303_16057.FramePredicates

import Mathlib.MeasureTheory.Function.Holder

/-!
# Weighted $L^2([a, b[; \omega\,dt)$ Multiplication and Subdivision Indicators

This module formalizes Example 1 from Section 1 of Chaimae Mezzat, Samir Kabbaj, and Abdelkarim
Bourouihia, *"$K$-$b$-frames for Hilbert spaces and the $b$-adjoint operator"* (`arXiv:2303.16057`),
under standard Lean axioms.

Working on the canonical weighted Lebesgue spaces `MeasureTheory.Lp ℂ 2` and `MeasureTheory.Lp ℂ ⊤`,
we construct the bounded bilinear weighted multiplication operator
`b : L^2([a, b[; \omega\,dt) \times L^\infty([a, b[) \to L^2([a, b[)` given by
`b(h, g)(t) = h(t) g(t) \sqrt{\omega(t)}`, compute its exact $b$-dual product, and analyze the
uniform `m`-subdivision indicator family `g_i(t) = \omega(t)^{-1/4} \mathbf{1}_{[a_i, a_{i+1}[}(t)`.

## Main declarations

* `ex1BaseMeasure`, `ex1WeightedMeasure`, `integrableOn_pow_mul_ex1Weight`: restricted Lebesgue
  measure on `[a, b[`, weighted measure `\omega(t)\,dt`, and polynomial moment integrability.
* `ex1WeightedMulBilinear`, `coeFn_ex1WeightedMulBilinear`, `norm_ex1WeightedMulBilinear_le`,
  `coeFn_bDual_ex1WeightedMulBilinear`: bounded bilinear multiplication on weighted $L^2$ and its
  $b$-dual formula.
* `ex1SubdivisionPoint`, `ex1SubdivisionInterval`, `ex1Subdivision`, `coeFn_ex1Subdivision`:
  uniform `m`-subdivision grid points, subintervals, and indicator family.
* `bDual_apply_ex1Subdivision_ne`, `coeFn_bDual_apply_ex1Subdivision_self`,
  `isBComplete_ex1Subdivision`, `not_isBOrthonormal_ex1Subdivision_of_two_le`,
  `not_isBOrthonormal_ex1Subdivision_of_ne_one`, `isBOrthonormalBasis_ex1Subdivision_one`:
  off-diagonal $b$-orthogonality, diagonal $b$-dual evaluation `h(t)\omega(t)^{-1/2}`,
  $b$-completeness for all `m \ge 1`, failure of $b$-orthonormality whenever `m \ge 2` or
  `\omega(t_0) \ne 1`, and the $b$-orthonormal basis property for `m = 1` and `\omega \equiv 1`.

## Source correspondence

* Section 1, weighted $L^2([a, b[; \omega\,dt)$ example (`main.tex` lines 284–308):
  `ex1WeightedMulBilinear`, `coeFn_bDual_ex1WeightedMulBilinear`, `ex1Subdivision`,
  `bDual_apply_ex1Subdivision_ne`, `coeFn_bDual_apply_ex1Subdivision_self`,
  `isBComplete_ex1Subdivision`, `not_isBOrthonormal_ex1Subdivision_of_two_le`,
  `not_isBOrthonormal_ex1Subdivision_of_ne_one`, `isBOrthonormalBasis_ex1Subdivision_one`.

## Formalization notes

* **Section 1, weighted $L^2([a, b[; \omega\,dt)$ subdivision (`main.tex` line 307)**: For
  `g_i(t) = \omega(t)^{-1/4} \mathbf{1}_{[a_i, a_{i+1}[}(t)`, off-diagonal $b$-orthogonality
  (`i \ne j`) and $b$-completeness hold for all `m \ge 1` (`bDual_apply_ex1Subdivision_ne`,
  `isBComplete_ex1Subdivision`), whereas on the diagonal `b^*(b(h, g_i), g_i)` equals
  `\mathbf{1}_{[a_i, a_{i+1}[} h \omega^{-1/2}` rather than `h`
  (`coeFn_bDual_apply_ex1Subdivision_self`). Consequently, `IsBOrthonormal` fails whenever
  `m \ge 2` (`not_isBOrthonormal_ex1Subdivision_of_two_le`) or `\omega(t_0) \ne 1` at any
  `t_0 \in [a, b[` (`not_isBOrthonormal_ex1Subdivision_of_ne_one`), while for `m = 1` and
  `\omega \equiv 1` the singleton family is a $b$-orthonormal basis
  (`isBOrthonormalBasis_ex1Subdivision_one`).
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap MeasureTheory
open scoped ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate

namespace Papers.arxiv_2303_16057

/-! ### Internal unweighted $L^2 \times L^\infty \to L^2$ multiplication helpers -/

section PrivateLpMul

private def lpMulCLM {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ ⊤ μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ 2 ⊤ 2

private lemma coeFn_lpMulCLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : Lp ℂ 2 μ) (g : Lp ℂ ⊤ μ) :
    lpMulCLM μ h g =ᵐ[μ] fun x ↦ h x * g x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder h g

private lemma opNorm_mul_complex_le_one : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun _ ↦ by simp [one_mul]

private lemma norm_lpMulCLM_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : Lp ℂ 2 μ) (g : Lp ℂ ⊤ μ) :
    ‖lpMulCLM μ h g‖ ≤ ‖h‖ * ‖g‖ := by
  calc ‖lpMulCLM μ h g‖
      ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖h‖ * ‖g‖ :=
        (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le h g
    _ ≤ 1 * ‖h‖ * ‖g‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right opNorm_mul_complex_le_one (norm_nonneg h)) (norm_nonneg g)
    _ = ‖h‖ * ‖g‖ := by ring

private lemma memLp_star_top {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : Lp ℂ ⊤ μ) :
    MemLp (fun x ↦ star (g x)) ⊤ μ :=
  (Lp.memLp g).of_le
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun _ ↦ by simp)

private def conjTopLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : Lp ℂ ⊤ μ) :
    Lp ℂ ⊤ μ :=
  (memLp_star_top g).toLp (fun x ↦ star (g x))

private lemma coeFn_conjTopLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : Lp ℂ ⊤ μ) :
    conjTopLp g =ᵐ[μ] fun x ↦ star (g x) :=
  (memLp_star_top g).coeFn_toLp

private lemma bDual_lpMulCLM_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) (g : Lp ℂ ⊤ μ) :
    bDual (lpMulCLM μ) f g = lpMulCLM μ f (conjTopLp g) := by
  refine ((eq_bDual_iff_forall_inner_eq (𝕜 := ℂ)).mpr fun h ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpMulCLM μ f (conjTopLp g), coeFn_conjTopLp g,
    coeFn_lpMulCLM μ h g] with x hfg hconj hhg
  rw [hfg, hconj, hhg]
  simp only [RCLike.inner_apply, map_mul, starRingEnd_apply]
  ring

private lemma coeFn_bDual_lpMulCLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) (g : Lp ℂ ⊤ μ) :
    bDual (lpMulCLM μ) f g =ᵐ[μ] fun x ↦ star (g x) * f x := by
  rw [bDual_lpMulCLM_eq]
  filter_upwards [coeFn_lpMulCLM μ f (conjTopLp g), coeFn_conjTopLp g] with x hfg hconj
  rw [hfg, hconj, mul_comm]

end PrivateLpMul

/-! ### Example 1: Weighted $L^2([a, b[; \omega\,dt)$ and uniform subdivision indicators -/

section Example1

/-- Lebesgue measure restricted to the half-open interval `[a, b[`. -/
abbrev ex1BaseMeasure (a b : ℝ) : Measure ℝ := MeasureTheory.volume.restrict (Set.Ico a b)

theorem ex1BaseMeasure_def (a b : ℝ) :
    ex1BaseMeasure a b = MeasureTheory.volume.restrict (Set.Ico a b) := by rfl

/-- Weighted Lebesgue measure `ω(t) dt` on `[a, b[`. -/
abbrev ex1WeightedMeasure (a b : ℝ) (ω : ℝ → ℝ) : Measure ℝ :=
  (ex1BaseMeasure a b).withDensity (fun t ↦ ENNReal.ofReal (ω t))

theorem ex1WeightedMeasure_def (a b : ℝ) (ω : ℝ → ℝ) :
    ex1WeightedMeasure a b ω =
      (ex1BaseMeasure a b).withDensity (fun t ↦ ENNReal.ofReal (ω t)) := by rfl

private def clampWeight {a b : ℝ} (hab : a < b) (ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  ω (Set.projIcc a b hab.le t)

private lemma continuous_clampWeight {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) : Continuous (clampWeight hab ω) :=
  hω_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun t ↦ (Set.projIcc a b hab.le t).2

private lemma clampWeight_pos {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t) (t : ℝ) : 0 < clampWeight hab ω t :=
  hω_pos _ (Set.projIcc a b hab.le t).2

private lemma clampWeight_eq_on_Ico {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    {t : ℝ} (ht : t ∈ Set.Ico a b) : clampWeight hab ω t = ω t := by
  simp only [clampWeight, Set.projIcc_of_mem hab.le (Set.Ico_subset_Icc_self ht)]

private lemma aemeasurable_ofReal_weight {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) :
    AEMeasurable (fun t ↦ ENNReal.ofReal (ω t)) (ex1BaseMeasure a b) := by
  refine (ENNReal.measurable_ofReal.comp
    (continuous_clampWeight hab hω_cont).measurable).aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  simp only [Function.comp_apply, clampWeight_eq_on_Ico hab ht]

private lemma ae_ofReal_weight_ne_zero {a b : ℝ} {ω : ℝ → ℝ}
    (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t) :
    ∀ᵐ t ∂ex1BaseMeasure a b, ENNReal.ofReal (ω t) ≠ 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  exact (ENNReal.ofReal_pos.mpr (hω_pos t (Set.Ico_subset_Icc_self ht))).ne'

private lemma base_absCont_weighted {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t) :
    ex1BaseMeasure a b ≪ ex1WeightedMeasure a b ω :=
  withDensity_absolutelyContinuous' (aemeasurable_ofReal_weight hab hω_cont)
    (ae_ofReal_weight_ne_zero hω_pos)

private lemma weighted_absCont_base (a b : ℝ) (ω : ℝ → ℝ) :
    ex1WeightedMeasure a b ω ≪ ex1BaseMeasure a b :=
  withDensity_absolutelyContinuous (ex1BaseMeasure a b) _

private lemma exists_pos_lower_upper_weight {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ t ∈ Set.Icc a b, c₀ ≤ ω t ∧ ω t ≤ C₀ := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab.le
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hω_cont
  obtain ⟨t₁, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hω_cont
  exact ⟨ω t₀, ω t₁, hω_pos t₀ ht₀, fun t ht ↦ ⟨hmin ht, hmax ht⟩⟩

/-- Finite polynomial moments `∫ t in [a, b[, |t|^n * ω(t) dt < ∞` for a continuous weight on
`[a, b]`. -/
theorem integrableOn_pow_mul_ex1Weight {a b : ℝ} {ω : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (n : ℕ) :
    IntegrableOn (fun t ↦ |t| ^ n * ω t) (Set.Ico a b) MeasureTheory.volume :=
  (((continuous_abs.pow n).continuousOn.mul hω_cont).integrableOn_Icc).mono_set
    Set.Ico_subset_Icc_self

private lemma aestronglyMeasurable_mul_sqrt_weight {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (h : Lp ℂ 2 (ex1WeightedMeasure a b ω)) :
    AEStronglyMeasurable (fun t ↦ h t * (Real.sqrt (ω t) : ℂ)) (ex1BaseMeasure a b) := by
  have hh := (Lp.aestronglyMeasurable h).mono_ac (base_absCont_weighted hab hω_cont hω_pos)
  have hsqrt_clamp : Continuous (fun t ↦ ((Real.sqrt (clampWeight hab ω t) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_clampWeight hab hω_cont))
  refine hh.mul (hsqrt_clamp.aestronglyMeasurable.congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [clampWeight_eq_on_Ico hab ht]

private lemma eLpNorm_mul_sqrt_weight {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (h : Lp ℂ 2 (ex1WeightedMeasure a b ω)) :
    eLpNorm (fun t ↦ h t * (Real.sqrt (ω t) : ℂ)) 2 (ex1BaseMeasure a b) =
      eLpNorm h 2 (ex1WeightedMeasure a b ω) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_mul_sqrt_weight hab hω_cont hω_pos h),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable h)]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ (ex1BaseMeasure a b)
    (aemeasurable_ofReal_weight hab hω_cont) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  have hpos : 0 < ω t := hω_pos t (Set.Ico_subset_Icc_self ht)
  have hsqrt_nn : 0 ≤ Real.sqrt (ω t) := Real.sqrt_nonneg _
  simp only [Pi.mul_apply, eNorm_mul]
  have hcast : ‖(Real.sqrt (ω t) : ℂ)‖ₑ = ENNReal.ofReal (Real.sqrt (ω t)) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hsqrt_nn]
  rw [hcast, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hsqrt_nn (by positivity),
    Real.rpow_two, Real.sq_sqrt hpos.le, mul_comm]

private lemma memLp_mul_sqrt_weight {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (h : Lp ℂ 2 (ex1WeightedMeasure a b ω)) :
    MemLp (fun t ↦ h t * (Real.sqrt (ω t) : ℂ)) 2 (ex1BaseMeasure a b) :=
  memLp_iff.mpr (by rw [eLpNorm_mul_sqrt_weight hab hω_cont hω_pos h]; exact Lp.eLpNorm_lt_top h)

private lemma aestronglyMeasurable_mul_inv_sqrt_weight {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (f : Lp ℂ 2 (ex1BaseMeasure a b)) :
    AEStronglyMeasurable (fun t ↦ f t * ((Real.sqrt (ω t))⁻¹ : ℂ))
      (ex1WeightedMeasure a b ω) := by
  have hf := (Lp.aestronglyMeasurable f).mono_ac (weighted_absCont_base a b ω)
  have hinv_clamp : Continuous (fun t ↦ (((Real.sqrt (clampWeight hab ω t))⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Continuous.inv₀
      (Real.continuous_sqrt.comp (continuous_clampWeight hab hω_cont))
      fun t ↦ (Real.sqrt_pos.mpr (clampWeight_pos hab hω_pos t)).ne')
  have hinv_base : AEStronglyMeasurable (fun t ↦ (((Real.sqrt (ω t))⁻¹ : ℝ) : ℂ))
      (ex1BaseMeasure a b) := by
    refine hinv_clamp.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [clampWeight_eq_on_Ico hab ht]
  exact (hf.mul (hinv_base.mono_ac (weighted_absCont_base a b ω))).congr
    (Eventually.of_forall fun _ ↦ by simp)

private lemma eLpNorm_mul_inv_sqrt_weight {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (f : Lp ℂ 2 (ex1BaseMeasure a b)) :
    eLpNorm (fun t ↦ f t * ((Real.sqrt (ω t))⁻¹ : ℂ)) 2 (ex1WeightedMeasure a b ω) =
      eLpNorm f 2 (ex1BaseMeasure a b) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_mul_inv_sqrt_weight hab hω_cont hω_pos f),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ (ex1BaseMeasure a b)
    (aemeasurable_ofReal_weight hab hω_cont) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  have hpos : 0 < ω t := hω_pos t (Set.Ico_subset_Icc_self ht)
  have hinv_nn : 0 ≤ (Real.sqrt (ω t))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  simp only [Pi.mul_apply, eNorm_mul]
  have hcast : ‖((Real.sqrt (ω t))⁻¹ : ℂ)‖ₑ = ENNReal.ofReal ((Real.sqrt (ω t))⁻¹) := by
    rw [← Complex.ofReal_inv, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hinv_nn]
  rw [hcast, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hinv_nn (by positivity),
    Real.rpow_two, inv_pow, Real.sq_sqrt hpos.le, ← mul_assoc,
    mul_comm (ENNReal.ofReal (ω t)), mul_assoc,
    ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne',
    ENNReal.ofReal_one, mul_one]

private lemma memLp_mul_inv_sqrt_weight {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (f : Lp ℂ 2 (ex1BaseMeasure a b)) :
    MemLp (fun t ↦ f t * ((Real.sqrt (ω t))⁻¹ : ℂ)) 2 (ex1WeightedMeasure a b ω) :=
  memLp_iff.mpr
    (by rw [eLpNorm_mul_inv_sqrt_weight hab hω_cont hω_pos f]; exact Lp.eLpNorm_lt_top f)

private def ex1WeightIso {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t) :
    Lp ℂ 2 (ex1WeightedMeasure a b ω) ≃ₗᵢ[ℂ] Lp ℂ 2 (ex1BaseMeasure a b) where
  toFun h := (memLp_mul_sqrt_weight hab hω_cont hω_pos h).toLp _
  invFun f := (memLp_mul_inv_sqrt_weight hab hω_cont hω_pos f).toLp _
  map_add' h₁ h₂ := by
    ext1
    filter_upwards [(memLp_mul_sqrt_weight hab hω_cont hω_pos (h₁ + h₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_mul_sqrt_weight hab hω_cont hω_pos h₁).toLp _)
        ((memLp_mul_sqrt_weight hab hω_cont hω_pos h₂).toLp _),
      (memLp_mul_sqrt_weight hab hω_cont hω_pos h₁).coeFn_toLp,
      (memLp_mul_sqrt_weight hab hω_cont hω_pos h₂).coeFn_toLp,
      (base_absCont_weighted hab hω_cont hω_pos).ae_eq (Lp.coeFn_add h₁ h₂)]
      with t h12 hadd h1 h2 hh
    rw [h12, hadd, Pi.add_apply, h1, h2, hh, Pi.add_apply, add_mul]
  map_smul' c h := by
    ext1
    filter_upwards [(memLp_mul_sqrt_weight hab hω_cont hω_pos (c • h)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_mul_sqrt_weight hab hω_cont hω_pos h).toLp _),
      (memLp_mul_sqrt_weight hab hω_cont hω_pos h).coeFn_toLp,
      (base_absCont_weighted hab hω_cont hω_pos).ae_eq (Lp.coeFn_smul c h)]
      with t hch hsmul h1 hh
    simp only [RingHom.id_apply] at hsmul ⊢
    rw [hch, hsmul, Pi.smul_apply, h1, hh, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  left_inv h := by
    ext1
    let fh := (memLp_mul_sqrt_weight hab hω_cont hω_pos h).toLp _
    filter_upwards [(memLp_mul_inv_sqrt_weight hab hω_cont hω_pos fh).coeFn_toLp,
      (weighted_absCont_base a b ω).ae_eq (memLp_mul_sqrt_weight hab hω_cont hω_pos h).coeFn_toLp,
      (weighted_absCont_base a b ω).ae_le (ae_restrict_mem measurableSet_Ico)] with t hinv hfwd ht
    have hne : (Real.sqrt (ω t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hω_pos t (Set.Ico_subset_Icc_self ht))).ne'
    rw [hinv, hfwd, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  right_inv f := by
    ext1
    let hf := (memLp_mul_inv_sqrt_weight hab hω_cont hω_pos f).toLp _
    filter_upwards [(memLp_mul_sqrt_weight hab hω_cont hω_pos hf).coeFn_toLp,
      (base_absCont_weighted hab hω_cont hω_pos).ae_eq
        (memLp_mul_inv_sqrt_weight hab hω_cont hω_pos f).coeFn_toLp,
      ae_restrict_mem measurableSet_Ico] with t hfwd hinv ht
    have hne : (Real.sqrt (ω t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hω_pos t (Set.Ico_subset_Icc_self ht))).ne'
    rw [hfwd, hinv, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  norm_map' h := by
    change ‖(memLp_mul_sqrt_weight hab hω_cont hω_pos h).toLp _‖ = ‖h‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_mul_sqrt_weight hab hω_cont hω_pos h]

private lemma coeFn_ex1WeightIso {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (h : Lp ℂ 2 (ex1WeightedMeasure a b ω)) :
    ex1WeightIso hab hω_cont hω_pos h =ᵐ[ex1BaseMeasure a b] fun t ↦ h t * (Real.sqrt (ω t) : ℂ) :=
  (memLp_mul_sqrt_weight hab hω_cont hω_pos h).coeFn_toLp

private lemma coeFn_ex1WeightIso_symm {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (f : Lp ℂ 2 (ex1BaseMeasure a b)) :
    (ex1WeightIso hab hω_cont hω_pos).symm f =ᵐ[ex1WeightedMeasure a b ω]
      fun t ↦ f t * ((Real.sqrt (ω t))⁻¹ : ℂ) :=
  (memLp_mul_inv_sqrt_weight hab hω_cont hω_pos f).coeFn_toLp

/-- Bounded bilinear multiplication operator
`b : L^2([a, b[; ω dt) × L^∞([a, b[) → L^2([a, b[)` sending `(h, g)` to
`t ↦ h(t) g(t) √(ω(t))`. -/
def ex1WeightedMulBilinear {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t) :
    Lp ℂ 2 (ex1WeightedMeasure a b ω) →L[ℂ]
      Lp ℂ ⊤ (ex1BaseMeasure a b) →L[ℂ] Lp ℂ 2 (ex1BaseMeasure a b) :=
  (lpMulCLM (ex1BaseMeasure a b)).comp
    (ex1WeightIso hab hω_cont hω_pos).toLinearIsometry.toContinuousLinearMap

/-- Pointwise almost-everywhere formula for `ex1WeightedMulBilinear`. -/
theorem coeFn_ex1WeightedMulBilinear {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (h : Lp ℂ 2 (ex1WeightedMeasure a b ω)) (g : Lp ℂ ⊤ (ex1BaseMeasure a b)) :
    ex1WeightedMulBilinear hab hω_cont hω_pos h g =ᵐ[ex1BaseMeasure a b]
      fun t ↦ h t * g t * (Real.sqrt (ω t) : ℂ) := by
  change lpMulCLM (ex1BaseMeasure a b) (ex1WeightIso hab hω_cont hω_pos h) g =ᵐ[ex1BaseMeasure a b]
    fun t ↦ h t * g t * (Real.sqrt (ω t) : ℂ)
  filter_upwards [coeFn_lpMulCLM (ex1BaseMeasure a b) (ex1WeightIso hab hω_cont hω_pos h) g,
    coeFn_ex1WeightIso hab hω_cont hω_pos h] with t hmul hiso
  rw [hmul, hiso]
  ring

/-- Norm inequality `‖ex1WeightedMulBilinear hab hω_cont hω_pos h g‖ ≤ ‖h‖ * ‖g‖`. -/
theorem norm_ex1WeightedMulBilinear_le {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (h : Lp ℂ 2 (ex1WeightedMeasure a b ω)) (g : Lp ℂ ⊤ (ex1BaseMeasure a b)) :
    ‖ex1WeightedMulBilinear hab hω_cont hω_pos h g‖ ≤ ‖h‖ * ‖g‖ := by
  calc ‖lpMulCLM (ex1BaseMeasure a b) (ex1WeightIso hab hω_cont hω_pos h) g‖
      ≤ ‖ex1WeightIso hab hω_cont hω_pos h‖ * ‖g‖ := norm_lpMulCLM_le (ex1BaseMeasure a b) _ g
    _ = ‖h‖ * ‖g‖ := by rw [LinearIsometryEquiv.norm_map]

private lemma bDual_ex1WeightedMulBilinear_eq {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (f : Lp ℂ 2 (ex1BaseMeasure a b)) (g : Lp ℂ ⊤ (ex1BaseMeasure a b)) :
    bDual (ex1WeightedMulBilinear hab hω_cont hω_pos) f g =
      (ex1WeightIso hab hω_cont hω_pos).symm (bDual (lpMulCLM (ex1BaseMeasure a b)) f g) := by
  refine ((eq_bDual_iff_forall_inner_eq (𝕜 := ℂ)).mpr fun h ↦ ?_).symm
  let Φ := ex1WeightIso hab hω_cont hω_pos
  calc ⟪h, Φ.symm (bDual (lpMulCLM (ex1BaseMeasure a b)) f g)⟫_ℂ
      = ⟪Φ h, Φ (Φ.symm (bDual (lpMulCLM (ex1BaseMeasure a b)) f g))⟫_ℂ :=
        (Φ.inner_map_map _ _).symm
    _ = ⟪Φ h, bDual (lpMulCLM (ex1BaseMeasure a b)) f g⟫_ℂ := by rw [Φ.apply_symm_apply]
    _ = ⟪lpMulCLM (ex1BaseMeasure a b) (Φ h) g, f⟫_ℂ := inner_bDual_right _ _ _ _
    _ = ⟪ex1WeightedMulBilinear hab hω_cont hω_pos h g, f⟫_ℂ := rfl

/-- Pointwise almost-everywhere formula for the $b$-dual product of `ex1WeightedMulBilinear`:
`bDual b f g (t) = conj(g(t)) * f(t) * (√(ω(t)))⁻¹`. -/
theorem coeFn_bDual_ex1WeightedMulBilinear {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (f : Lp ℂ 2 (ex1BaseMeasure a b)) (g : Lp ℂ ⊤ (ex1BaseMeasure a b)) :
    bDual (ex1WeightedMulBilinear hab hω_cont hω_pos) f g =ᵐ[ex1WeightedMeasure a b ω]
      fun t ↦ star (g t) * f t * ((Real.sqrt (ω t))⁻¹ : ℂ) := by
  rw [bDual_ex1WeightedMulBilinear_eq hab hω_cont hω_pos f g]
  filter_upwards [coeFn_ex1WeightIso_symm hab hω_cont hω_pos
      (bDual (lpMulCLM (ex1BaseMeasure a b)) f g),
    (weighted_absCont_base a b ω).ae_eq (coeFn_bDual_lpMulCLM (ex1BaseMeasure a b) f g)]
    with t hiso hu
  rw [hiso, hu]

/-- The `k`-th uniform subdivision point `a_k = a + k * (b - a) / m` of `[a, b[`. -/
def ex1SubdivisionPoint (a b : ℝ) (m k : ℕ) : ℝ :=
  a + (k : ℝ) * (b - a) / (m : ℝ)

theorem ex1SubdivisionPoint_def (a b : ℝ) (m k : ℕ) :
    ex1SubdivisionPoint a b m k = a + (k : ℝ) * (b - a) / (m : ℝ) := by rfl

@[simp, grind =] theorem ex1SubdivisionPoint_zero (a b : ℝ) (m : ℕ) :
    ex1SubdivisionPoint a b m 0 = a := by simp [ex1SubdivisionPoint]

theorem ex1SubdivisionPoint_self (a b : ℝ) {m : ℕ} (hm : 0 < m) :
    ex1SubdivisionPoint a b m m = b := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [ex1SubdivisionPoint, mul_div_cancel_left₀ _ hm']
  ring

/-- The `i`-th half-open subinterval `[a_i, a_{i+1}[` of the uniform `m`-subdivision of `[a, b[`. -/
def ex1SubdivisionInterval (a b : ℝ) (m : ℕ) (i : Fin m) : Set ℝ :=
  Set.Ico (ex1SubdivisionPoint a b m i.1) (ex1SubdivisionPoint a b m (i.1 + 1))

theorem ex1SubdivisionInterval_def (a b : ℝ) (m : ℕ) (i : Fin m) :
    ex1SubdivisionInterval a b m i =
      Set.Ico (ex1SubdivisionPoint a b m i.1) (ex1SubdivisionPoint a b m (i.1 + 1)) := by rfl

private lemma ex1SubdivisionPoint_mono {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    Monotone (ex1SubdivisionPoint a b m) := fun _ _ hjk ↦ by
  unfold ex1SubdivisionPoint
  have : 0 ≤ b - a := sub_nonneg.mpr hab
  have : (_ : ℝ) ≤ (_ : ℝ) := Nat.cast_le.mpr hjk
  gcongr

private lemma ex1SubdivisionPoint_strictMono {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m) :
    StrictMono (ex1SubdivisionPoint a b m) := fun _ _ hjk ↦ by
  unfold ex1SubdivisionPoint
  have : 0 < b - a := sub_pos.mpr hab
  have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : (_ : ℝ) < (_ : ℝ) := Nat.cast_lt.mpr hjk
  gcongr

private lemma pairwiseDisjoint_ex1SubdivisionInterval {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    Pairwise fun i j : Fin m ↦
      Disjoint (ex1SubdivisionInterval a b m i) (ex1SubdivisionInterval a b m j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro t hti htj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact (hti.2.trans_le (ex1SubdivisionPoint_mono hab m hlt)).not_ge htj.1
  · exact (htj.2.trans_le (ex1SubdivisionPoint_mono hab m hgt)).not_ge hti.1

private lemma biUnion_range_ex1SubdivisionPoint {a b : ℝ} (hab : a ≤ b) (m k : ℕ) :
    (⋃ j < k, Set.Ico (ex1SubdivisionPoint a b m j) (ex1SubdivisionPoint a b m (j + 1))) =
      Set.Ico a (ex1SubdivisionPoint a b m k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit :
        (⋃ j < k + 1, Set.Ico (ex1SubdivisionPoint a b m j) (ex1SubdivisionPoint a b m (j + 1))) =
          (⋃ j < k, Set.Ico (ex1SubdivisionPoint a b m j) (ex1SubdivisionPoint a b m (j + 1))) ∪
            Set.Ico (ex1SubdivisionPoint a b m k) (ex1SubdivisionPoint a b m (k + 1)) := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_union, Nat.lt_succ_iff_lt_or_eq]
      aesop
    rw [hsplit, ih, Set.Ico_union_Ico_eq_Ico]
    · simpa only [ex1SubdivisionPoint_zero] using ex1SubdivisionPoint_mono hab m (Nat.zero_le k)
    · exact ex1SubdivisionPoint_mono hab m (Nat.le_succ k)

private lemma iUnion_ex1SubdivisionInterval {a b : ℝ} (hab : a ≤ b) {m : ℕ} (hm : 0 < m) :
    (⋃ i : Fin m, ex1SubdivisionInterval a b m i) = Set.Ico a b := by
  conv_rhs => rw [← ex1SubdivisionPoint_self a b hm, ← biUnion_range_ex1SubdivisionPoint hab m m]
  ext t
  simp only [Set.mem_iUnion, ex1SubdivisionInterval]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨j, hj, htj⟩ ↦ ⟨⟨j, hj⟩, htj⟩⟩

private lemma memLp_ex1Subdivision {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (m : ℕ) (i : Fin m) :
    MemLp ((ex1SubdivisionInterval a b m i).indicator
      (fun t ↦ ((ω t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ))) ⊤ (ex1BaseMeasure a b) := by
  obtain ⟨c₀, _, hc₀_pos, hbounds⟩ := exists_pos_lower_upper_weight hab hω_cont hω_pos
  have hcont_clamp : Continuous (fun t ↦ (((clampWeight hab ω t) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Continuous.rpow_const (continuous_clampWeight hab hω_cont)
      fun t ↦ Or.inl (clampWeight_pos hab hω_pos t).ne')
  have haesm : AEStronglyMeasurable ((ex1SubdivisionInterval a b m i).indicator
      (fun t ↦ ((ω t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ))) (ex1BaseMeasure a b) := by
    have hs : MeasurableSet (ex1SubdivisionInterval a b m i) := measurableSet_Ico
    refine (hcont_clamp.measurable.indicator hs).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    by_cases hti : t ∈ ex1SubdivisionInterval a b m i
    · simp only [Set.indicator_of_mem hti, clampWeight_eq_on_Ico hab ht]
    · simp only [Set.indicator_of_notMem hti]
  refine memLp_top_of_bound haesm (c₀ ^ (-(1 / 4 : ℝ))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  by_cases hti : t ∈ ex1SubdivisionInterval a b m i
  · rw [Set.indicator_of_mem hti, Complex.norm_real]
    have hωt_ge : c₀ ≤ ω t := (hbounds t (Set.Ico_subset_Icc_self ht)).1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hc₀_pos.trans_le hωt_ge).le _)]
    exact Real.rpow_le_rpow_of_nonpos hc₀_pos hωt_ge (by norm_num)
  · rw [Set.indicator_of_notMem hti, norm_zero]
    exact Real.rpow_nonneg hc₀_pos.le _

/-- The `m`-subdivision indicator family `g_i(t) = ω(t)^{-1/4} 1_{[a_i, a_{i+1}[}(t)` in
`L^∞([a, b[)`. -/
def ex1Subdivision {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (m : ℕ) (i : Fin m) : Lp ℂ ⊤ (ex1BaseMeasure a b) :=
  (memLp_ex1Subdivision hab hω_cont hω_pos m i).toLp _

/-- Pointwise almost-everywhere formula for `ex1Subdivision`. -/
theorem coeFn_ex1Subdivision {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (m : ℕ) (i : Fin m) :
    ex1Subdivision hab hω_cont hω_pos m i =ᵐ[ex1BaseMeasure a b]
      (ex1SubdivisionInterval a b m i).indicator (fun t ↦ ((ω t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) :=
  (memLp_ex1Subdivision hab hω_cont hω_pos m i).coeFn_toLp

/-- Off-diagonal $b$-orthogonality of `ex1Subdivision`: for `i ≠ j` in `Fin m`,
`bDual b (b h (g i)) (g j) = 0`. -/
theorem bDual_apply_ex1Subdivision_ne {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    {m : ℕ} (h : Lp ℂ 2 (ex1WeightedMeasure a b ω)) {i j : Fin m} (hij : i ≠ j) :
    bDual (ex1WeightedMulBilinear hab hω_cont hω_pos)
      (ex1WeightedMulBilinear hab hω_cont hω_pos h (ex1Subdivision hab hω_cont hω_pos m i))
      (ex1Subdivision hab hω_cont hω_pos m j) = 0 := by
  let bMap := ex1WeightedMulBilinear hab hω_cont hω_pos
  let g := ex1Subdivision hab hω_cont hω_pos m
  have hdisj := pairwiseDisjoint_ex1SubdivisionInterval hab.le m hij
  ext1
  filter_upwards [coeFn_bDual_ex1WeightedMulBilinear hab hω_cont hω_pos (bMap h (g i)) (g j),
    (weighted_absCont_base a b ω).ae_eq (coeFn_ex1WeightedMulBilinear hab hω_cont hω_pos h (g i)),
    (weighted_absCont_base a b ω).ae_eq (coeFn_ex1Subdivision hab hω_cont hω_pos m i),
    (weighted_absCont_base a b ω).ae_eq (coeFn_ex1Subdivision hab hω_cont hω_pos m j),
    Lp.coeFn_zero ℂ 2 (ex1WeightedMeasure a b ω)] with t hbd hbh hgi hgj hzero
  rw [hbd, hbh, hgi, hgj, hzero, Pi.zero_apply]
  by_cases hti : t ∈ ex1SubdivisionInterval a b m i
  · simp [Set.disjoint_left.mp hdisj hti]
  · simp [hti]

/-- Diagonal $b$-dual evaluation for `ex1Subdivision`: on `[a_i, a_{i+1}[`,
`bDual b (b h (g i)) (g i)` equals `h(t) * ω(t)^{-1/2}` almost everywhere (which equals `h`
only when `m = 1` and `ω ≡ 1` a.e.). -/
theorem coeFn_bDual_apply_ex1Subdivision_self {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (m : ℕ) (h : Lp ℂ 2 (ex1WeightedMeasure a b ω)) (i : Fin m) :
    bDual (ex1WeightedMulBilinear hab hω_cont hω_pos)
        (ex1WeightedMulBilinear hab hω_cont hω_pos h (ex1Subdivision hab hω_cont hω_pos m i))
        (ex1Subdivision hab hω_cont hω_pos m i) =ᵐ[ex1WeightedMeasure a b ω]
      (ex1SubdivisionInterval a b m i).indicator
        (fun t ↦ h t * ((ω t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
  let bMap := ex1WeightedMulBilinear hab hω_cont hω_pos
  let g := ex1Subdivision hab hω_cont hω_pos m
  filter_upwards [coeFn_bDual_ex1WeightedMulBilinear hab hω_cont hω_pos (bMap h (g i)) (g i),
    (weighted_absCont_base a b ω).ae_eq (coeFn_ex1WeightedMulBilinear hab hω_cont hω_pos h (g i)),
    (weighted_absCont_base a b ω).ae_eq (coeFn_ex1Subdivision hab hω_cont hω_pos m i),
    (weighted_absCont_base a b ω).ae_le (ae_restrict_mem measurableSet_Ico)]
    with t hbd hbh hgi ht_Ico
  rw [hbd, hbh, hgi]
  by_cases hti : t ∈ ex1SubdivisionInterval a b m i
  · simp only [Set.indicator_of_mem hti, Complex.star_def, Complex.conj_ofReal]
    have hpos : 0 < ω t := hω_pos t (Set.Ico_subset_Icc_self ht_Ico)
    have hrpow :
        ω t ^ (-(1 / 4 : ℝ)) * (ω t ^ (-(1 / 4 : ℝ)) * Real.sqrt (ω t)) *
          (Real.sqrt (ω t))⁻¹ = ω t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos,
        ← Real.rpow_add hpos, ← Real.rpow_add hpos]
      congr 1
      norm_num
    calc ((ω t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
            (h t * ((ω t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (Real.sqrt (ω t) : ℂ)) *
            ((Real.sqrt (ω t))⁻¹ : ℂ)
        = h t * (((ω t ^ (-(1 / 4 : ℝ)) * (ω t ^ (-(1 / 4 : ℝ)) * Real.sqrt (ω t)) *
            (Real.sqrt (ω t))⁻¹ : ℝ) : ℂ)) := by
          push_cast
          ring
      _ = h t * ((ω t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by rw [hrpow]
  · simp [hti]

/-- For every `m ≥ 1` and every continuous strictly positive weight `ω` on `[a, b]`, the uniform
`m`-subdivision indicator family `ex1Subdivision` is $b$-complete in `L^2([a, b[)`. -/
theorem isBComplete_ex1Subdivision {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    {m : ℕ} (hm : 0 < m) :
    IsBComplete (ex1WeightedMulBilinear hab hω_cont hω_pos)
      (ex1Subdivision hab hω_cont hω_pos m) := by
  rw [isBComplete_iff]
  intro f hf
  have hvanish : ∀ i : Fin m, ∀ᵐ t ∂ex1BaseMeasure a b,
      t ∈ ex1SubdivisionInterval a b m i → f t = 0 := fun i ↦ by
    have h0 : bDual (ex1WeightedMulBilinear hab hω_cont hω_pos) f
        (ex1Subdivision hab hω_cont hω_pos m i) =ᵐ[ex1WeightedMeasure a b ω] 0 := by
      rw [hf i]; exact Lp.coeFn_zero _ _ _
    have h0_base := (base_absCont_weighted hab hω_cont hω_pos).ae_eq
      ((coeFn_bDual_ex1WeightedMulBilinear hab hω_cont hω_pos f
        (ex1Subdivision hab hω_cont hω_pos m i)).symm.trans h0)
    filter_upwards [h0_base, coeFn_ex1Subdivision hab hω_cont hω_pos m i,
      ae_restrict_mem measurableSet_Ico] with t ht_eq hgi ht_Ico hti
    rw [hgi, Set.indicator_of_mem hti, Pi.zero_apply] at ht_eq
    have hω_gt : 0 < ω t := hω_pos t (Set.Ico_subset_Icc_self ht_Ico)
    have hrpow_ne : star (((ω t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) ≠ 0 := by
      rw [Complex.star_def, Complex.conj_ofReal]
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hω_gt _).ne'
    have hinv_ne : ((Real.sqrt (ω t))⁻¹ : ℂ) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hω_gt).ne')
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht_eq).resolve_right hinv_ne)).resolve_left hrpow_ne
  ext1
  filter_upwards [eventually_all.mpr hvanish, ae_restrict_mem measurableSet_Ico,
    Lp.coeFn_zero ℂ 2 (ex1BaseMeasure a b)] with t hall ht hzero
  rw [← iUnion_ex1SubdivisionInterval hab.le hm, Set.mem_iUnion] at ht
  obtain ⟨i, hti⟩ := ht
  rw [hzero, Pi.zero_apply, hall i hti]

private lemma ex1WeightedMeasure_ico_lt_top {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    {u v : ℝ} (hsub : Set.Ico u v ⊆ Set.Ico a b) :
    (ex1WeightedMeasure a b ω) (Set.Ico u v) < ⊤ := by
  obtain ⟨_, C₀, _, hbounds⟩ := exists_pos_lower_upper_weight hab hω_cont hω_pos
  rw [withDensity_apply _ measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    Set.inter_eq_self_of_subset_left hsub]
  calc ∫⁻ t in Set.Ico u v, ENNReal.ofReal (ω t) ∂MeasureTheory.volume
      ≤ ∫⁻ _ in Set.Ico u v, ENNReal.ofReal C₀ ∂MeasureTheory.volume :=
        setLIntegral_mono' measurableSet_Ico fun t ht ↦
          ENNReal.ofReal_le_ofReal (hbounds t (Set.Ico_subset_Icc_self (hsub ht))).2
    _ = ENNReal.ofReal C₀ * MeasureTheory.volume (Set.Ico u v) := by rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ico_lt_top

private lemma ex1WeightedMeasure_ico_pos {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    {u v : ℝ} (huv : u < v) (hsub : Set.Ico u v ⊆ Set.Ico a b) :
    0 < (ex1WeightedMeasure a b ω) (Set.Ico u v) := by
  obtain ⟨c₀, _, hc₀_pos, hbounds⟩ := exists_pos_lower_upper_weight hab hω_cont hω_pos
  have hvol_pos : 0 < MeasureTheory.volume (Set.Ico u v) := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  rw [withDensity_apply _ measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    Set.inter_eq_self_of_subset_left hsub]
  calc 0 < ENNReal.ofReal c₀ * MeasureTheory.volume (Set.Ico u v) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne' hvol_pos.ne'
    _ = ∫⁻ _ in Set.Ico u v, ENNReal.ofReal c₀ ∂MeasureTheory.volume := by rw [setLIntegral_const]
    _ ≤ ∫⁻ t in Set.Ico u v, ENNReal.ofReal (ω t) ∂MeasureTheory.volume :=
        setLIntegral_mono' measurableSet_Ico fun t ht ↦
          ENNReal.ofReal_le_ofReal (hbounds t (Set.Ico_subset_Icc_self (hsub ht))).1

/-- Whenever `2 ≤ m`, the subdivision family `ex1Subdivision` is not $b$-orthonormal because a
function supported on `[a_1, a_2[` has nonzero norm in `L^2(μ_ω)` while its product with `g_0`
vanishes identically. -/
theorem not_isBOrthonormal_ex1Subdivision_of_two_le {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsBOrthonormal (ex1WeightedMulBilinear hab hω_cont hω_pos)
      (ex1Subdivision hab hω_cont hω_pos m) := by
  intro horth
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi_ne : i₁ ≠ i₀ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  have hs₁_meas : MeasurableSet (ex1SubdivisionInterval a b m i₁) := measurableSet_Ico
  have hs₁_sub : ex1SubdivisionInterval a b m i₁ ⊆ Set.Ico a b := by
    rw [← iUnion_ex1SubdivisionInterval hab.le (by omega : 0 < m)]
    exact Set.subset_iUnion (ex1SubdivisionInterval a b m) i₁
  have hμ_s₁_lt : (ex1WeightedMeasure a b ω) (ex1SubdivisionInterval a b m i₁) < ⊤ :=
    ex1WeightedMeasure_ico_lt_top hab hω_cont hω_pos hs₁_sub
  have hbg_zero : ex1WeightedMulBilinear hab hω_cont hω_pos
      (indicatorConstLp 2 hs₁_meas hμ_s₁_lt.ne (1 : ℂ))
      (ex1Subdivision hab hω_cont hω_pos m i₀) = 0 := by
    have hdisj := pairwiseDisjoint_ex1SubdivisionInterval hab.le m hi_ne
    ext1
    filter_upwards [coeFn_ex1WeightedMulBilinear hab hω_cont hω_pos
        (indicatorConstLp 2 hs₁_meas hμ_s₁_lt.ne (1 : ℂ))
        (ex1Subdivision hab hω_cont hω_pos m i₀),
      (base_absCont_weighted hab hω_cont hω_pos).ae_eq
        (indicatorConstLp_coeFn (p := 2) (hs := hs₁_meas) (hμs := hμ_s₁_lt.ne) (c := (1 : ℂ))),
      coeFn_ex1Subdivision hab hω_cont hω_pos m i₀,
      Lp.coeFn_zero ℂ 2 (ex1BaseMeasure a b)] with t hmul hh₁ hg₀ hzero
    rw [hmul, hh₁, hg₀, hzero, Pi.zero_apply]
    by_cases ht₁ : t ∈ ex1SubdivisionInterval a b m i₁
    · simp [Set.disjoint_left.mp hdisj ht₁]
    · simp [ht₁]
  have hnorm_eq := horth.norm_apply (indicatorConstLp 2 hs₁_meas hμ_s₁_lt.ne (1 : ℂ)) i₀
  rw [hbg_zero, norm_zero] at hnorm_eq
  have hμ_s₁_pos : 0 < (ex1WeightedMeasure a b ω) (ex1SubdivisionInterval a b m i₁) :=
    ex1WeightedMeasure_ico_pos hab hω_cont hω_pos
      (ex1SubdivisionPoint_strictMono hab (by omega) (by omega)) hs₁_sub
  have hnorm_pos : 0 < ‖(indicatorConstLp 2 hs₁_meas hμ_s₁_lt.ne (1 : ℂ) :
      Lp ℂ 2 (ex1WeightedMeasure a b ω))‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hμ_s₁_pos.ne' hμ_s₁_lt.ne) _
  linarith

/-- Whenever `m ≥ 1` and `ω t₀ ≠ 1` at some point `t₀ ∈ [a, b[`, the subdivision family
`ex1Subdivision` is not $b$-orthonormal (even for `m = 1`). -/
theorem not_isBOrthonormal_ex1Subdivision_of_ne_one {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    {m : ℕ} (hm : 0 < m) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ico a b) (hω_ne : ω t₀ ≠ 1) :
    ¬ IsBOrthonormal (ex1WeightedMulBilinear hab hω_cont hω_pos)
      (ex1Subdivision hab hω_cont hω_pos m) := by
  intro horth
  have ht₀_iUnion := ht₀
  rw [← iUnion_ex1SubdivisionInterval hab.le hm, Set.mem_iUnion] at ht₀_iUnion
  obtain ⟨i₀, hti₀⟩ := ht₀_iUnion
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hω_cont t₀
    (Set.Ico_subset_Icc_self ht₀) |ω t₀ - 1| (abs_pos.mpr (sub_ne_zero.mpr hω_ne))
  let d : ℝ := min (t₀ + δ) (ex1SubdivisionPoint a b m (i₀.1 + 1))
  let I : Set ℝ := Set.Ico t₀ d
  have ht₀_lt_d : t₀ < d := lt_min (lt_add_of_pos_right t₀ hδ_pos) hti₀.2
  have hI_meas : MeasurableSet I := measurableSet_Ico
  have hI_sub_i₀ : I ⊆ ex1SubdivisionInterval a b m i₀ := fun t ht ↦
    ⟨hti₀.1.trans ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hI_sub_Ico : I ⊆ Set.Ico a b := hI_sub_i₀.trans (by
    rw [← iUnion_ex1SubdivisionInterval hab.le hm]
    exact Set.subset_iUnion (ex1SubdivisionInterval a b m) i₀)
  have hω_ne_on_I : ∀ t ∈ I, ω t ≠ 1 := by
    intro t ht h1
    have hdist_lt : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2.trans_le (min_le_left _ _)]
    have hdist := hδ t (Set.Ico_subset_Icc_self (hI_sub_Ico ht)) hdist_lt
    rw [h1, Real.dist_eq, abs_sub_comm] at hdist
    exact lt_irrefl _ hdist
  have hμI_lt : (ex1WeightedMeasure a b ω) I < ⊤ :=
    ex1WeightedMeasure_ico_lt_top hab hω_cont hω_pos hI_sub_Ico
  have hμI_pos : 0 < (ex1WeightedMeasure a b ω) I :=
    ex1WeightedMeasure_ico_pos hab hω_cont hω_pos ht₀_lt_d hI_sub_Ico
  let h : Lp ℂ 2 (ex1WeightedMeasure a b ω) := indicatorConstLp 2 hI_meas hμI_lt.ne (1 : ℂ)
  have hdiag := horth.bDual_self h i₀
  have hae : ∀ᵐ t ∂ex1WeightedMeasure a b ω, t ∉ I := by
    filter_upwards [coeFn_bDual_apply_ex1Subdivision_self hab hω_cont hω_pos m h i₀,
      indicatorConstLp_coeFn (p := 2) (hs := hI_meas) (hμs := hμI_lt.ne) (c := (1 : ℂ)),
      (weighted_absCont_base a b ω).ae_le (ae_restrict_mem measurableSet_Ico)]
      with t hbd hh ht_Ico htI
    rw [hdiag] at hbd
    dsimp only [h] at hbd
    simp only [hh, Set.indicator_of_mem htI, Set.indicator_of_mem (hI_sub_i₀ htI), one_mul] at hbd
    have hrpow_eq : ω t ^ (-(1 / 2 : ℝ)) = 1 :=
      Complex.ofReal_injective (by simpa using hbd.symm)
    have hω_gt : 0 < ω t := hω_pos t (Set.Ico_subset_Icc_self ht_Ico)
    have hω_one : ω t = 1 := by
      have hmul : (ω t ^ (-(1 / 2 : ℝ))) ^ (-2 : ℝ) = ω t := by
        rw [← Real.rpow_mul hω_gt.le]; norm_num
      rw [← hmul, hrpow_eq, Real.one_rpow]
    exact hω_ne_on_I t htI hω_one
  exact hμI_pos.ne' (by simpa [ae_iff] using hae)

/-- For `m = 1` and unit weight `ω ≡ 1` on `[a, b]`, the single-interval indicator family
`ex1Subdivision` is a $b$-orthonormal basis in `L^2([a, b[)`. -/
theorem isBOrthonormalBasis_ex1Subdivision_one {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b)
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_pos : ∀ t ∈ Set.Icc a b, 0 < ω t)
    (hω_one : ∀ t ∈ Set.Icc a b, ω t = 1) :
    IsBOrthonormalBasis (ex1WeightedMulBilinear hab hω_cont hω_pos)
      (ex1Subdivision hab hω_cont hω_pos 1) := by
  have horth : IsBOrthonormal (ex1WeightedMulBilinear hab hω_cont hω_pos)
      (ex1Subdivision hab hω_cont hω_pos 1) := by
    rw [isBOrthonormal_iff]
    intro h i j
    have hij : i = j := Subsingleton.elim i j; subst hij
    simp only [↓reduceIte]
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _; subst hi0
    have hint : ex1SubdivisionInterval a b 1 ⟨0, Nat.zero_lt_one⟩ = Set.Ico a b := by
      rw [ex1SubdivisionInterval_def, ex1SubdivisionPoint_zero,
        ex1SubdivisionPoint_self a b Nat.zero_lt_one]
    let bMap := ex1WeightedMulBilinear hab hω_cont hω_pos
    let g₀ := ex1Subdivision hab hω_cont hω_pos 1 ⟨0, Nat.zero_lt_one⟩
    ext1
    filter_upwards [coeFn_bDual_ex1WeightedMulBilinear hab hω_cont hω_pos (bMap h g₀) g₀,
      (weighted_absCont_base a b ω).ae_eq (coeFn_ex1WeightedMulBilinear hab hω_cont hω_pos h g₀),
      (weighted_absCont_base a b ω).ae_eq (coeFn_ex1Subdivision hab hω_cont hω_pos 1 _),
      (weighted_absCont_base a b ω).ae_le (ae_restrict_mem measurableSet_Ico)]
      with t hbd hmul hg₀ ht
    rw [hbd, hmul, hg₀, hint, Set.indicator_of_mem ht, hω_one t (Set.Ico_subset_Icc_self ht)]
    simp
  exact (isBOrthonormalBasis_iff_isBComplete_of_isBOrthonormal horth).mpr
    (isBComplete_ex1Subdivision hab hω_cont hω_pos Nat.zero_lt_one)

end Example1

end Papers.arxiv_2303_16057
