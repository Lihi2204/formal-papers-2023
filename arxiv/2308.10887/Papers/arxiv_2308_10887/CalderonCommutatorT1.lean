module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.CalderonCommutatorIBP

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First Calderón Commutator: David–Journé $T(1) \in \mathrm{BMO}(\mathbb{R})$ Hypothesis

This module establishes the David–Journé $T(1) \in \mathrm{BMO}(\mathbb{R})$ condition
(`MeasureTheory.HasT1InBMO`) for the distributional first Calderón commutator
`calderonCommutatorDistOp A hA` against the kernel `calderonCommutatorKernel A`, witnessed by
`hilbertOfDeriv A hA` (the canonical realization of $H(A')$ in $\mathrm{BMO}(\mathbb{R})$). All
results are proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.hilbertOfDeriv_t1_pairing_eq`: explicit localized pairing identity
  between `calderonCommutatorDistOp A hA` and `hilbertOfDeriv A hA`.
* `Papers.arxiv_2308_10887.hasT1InBMO_calderonCommutatorDistOp`: verification of
  `MeasureTheory.HasT1InBMO (calderonCommutatorDistOp A hA) (calderonCommutatorKernel A)` for every
  Lipschitz profile $A : \mathbb{R} \to \mathbb{R}$.

## Source correspondence

* `main.tex`: §1.4 and §4.1 (`\label{t_com}`, identification
  $\mathcal{C}_A(1) = \mathcal{H}(A') \in \mathrm{BMO}(\mathbb{R})$).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2308_10887

/-! ### 1. Kernel Estimates and Local Integrability Helpers -/

private lemma abs_one_sub_testFunction_le (η : 𝓓((⊤ : Opens ℝ), ℝ)) (y : ℝ) :
    |1 - η y| ≤ 1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖ := by
  calc |1 - η y| ≤ |1| + |η y| := abs_sub _ _
    _ ≤ 1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖ := by
        rw [abs_one]; gcongr
        simpa [Real.norm_eq_abs] using
          BoundedContinuousFunction.norm_coe_le_norm (η : BoundedContinuousFunction ℝ ℝ) y

private lemma dist_ge_of_mem_ball_notMem_two_ball {x₀ R x y : ℝ}
    (hx : x ∈ Metric.ball x₀ R) (hy : y ∉ Metric.ball x₀ (2 * R)) : R ≤ |x - y| := by
  rw [Metric.mem_ball, Real.dist_eq, not_lt] at hy
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have := dist_triangle y x x₀
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm y x] at this
  linarith

private lemma abs_ge_of_notMem_Ioc {M y : ℝ} (hy : y ∉ Set.Ioc (-M) M) : M ≤ |y| := by
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
  rcases hy with h1 | h2
  · linarith [neg_le_abs y]
  · linarith [le_abs_self y]

private lemma ae_compl_ball_eq_compl_Ioc (M : ℝ) :
    (Metric.ball (0 : ℝ) M)ᶜ =ᵐ[volume] (Set.Ioc (-M) M)ᶜ := by
  have hdiff : ((Metric.ball (0 : ℝ) M)ᶜ \ (Set.Ioc (-M) M)ᶜ) ∪
      ((Set.Ioc (-M) M)ᶜ \ (Metric.ball (0 : ℝ) M)ᶜ) ⊆ ({M} : Set ℝ) := by
    intro y hy
    simp only [mem_union, Set.mem_sdiff, mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs,
      not_lt, Set.mem_Ioc, not_and_or, not_le, mem_singleton_iff] at hy ⊢
    rcases hy with ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩
    · have h2' : -M < y ∧ y ≤ M := by push Not at h2; exact h2
      rcases le_abs.mp h1 with hge | hle
      · linarith [h2'.2]
      · linarith [h2'.1]
    · linarith [neg_le_abs y]
    · linarith [le_abs_self y]
  exact ae_eq_set.mpr ⟨measure_mono_null (subset_union_left.trans hdiff) (measure_singleton _),
    measure_mono_null (subset_union_right.trans hdiff) (measure_singleton _)⟩

private lemma norm_calderonKernel_sub_zero_le {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {M w y : ℝ} (hw : |w| < M / 2) (hy : M ≤ |y|) :
    ‖calderonCommutatorKernel A w y - calderonCommutatorKernel A 0 y‖ ≤
      (14 * Real.pi⁻¹ * (L : ℝ) * |w|) * |y| ^ (-(2 : ℝ)) := by
  have h1 := isStandardCZKernel_calderonCommutatorKernel hA
  have hdist : 2 * dist w 0 < dist 0 y := by
    rw [Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg]; linarith
  have hsm := h1.2.2.2.2.2 w 0 y hdist
  rw [Module.finrank_self, Nat.cast_one, show -((1 : ℝ) + 1) = -(2 : ℝ) by ring,
    NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (inv_nonneg.mpr Real.pi_pos.le),
    Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg, Real.rpow_one] at hsm
  calc ‖calderonCommutatorKernel A w y - calderonCommutatorKernel A 0 y‖
      ≤ Real.pi⁻¹ * (14 * (L : ℝ)) * (|w| * |y| ^ (-(2 : ℝ))) := hsm
    _ = (14 * Real.pi⁻¹ * (L : ℝ) * |w|) * |y| ^ (-(2 : ℝ)) := by ring

private lemma integrableOn_calderonKernel_sub_zero_compl_ball {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {η : 𝓓((⊤ : Opens ℝ), ℝ)} {M w : ℝ} (hM : 0 < M)
    (hw : |w| < M / 2) (hη_van : ∀ y : ℝ, M ≤ |y| → η y = 0) :
    IntegrableOn
      (fun y : ℝ ↦ (calderonCommutatorKernel A w y - calderonCommutatorKernel A 0 y) *
        (1 - (η y : ℂ)))
      (Metric.ball (0 : ℝ) M)ᶜ volume := by
  have h1 := isStandardCZKernel_calderonCommutatorKernel hA
  refine ((integrableOn_abs_rpow_neg_two_compl_ball hM).const_mul
    (14 * Real.pi⁻¹ * (L : ℝ) * |w|)).mono'
    (((h1.2.1.comp_measurable (measurable_const.prodMk measurable_id)).sub
      (h1.2.1.comp_measurable (measurable_const.prodMk measurable_id))).mul
      (measurable_const.sub (Complex.measurable_ofReal.comp
        η.continuous.measurable)).stronglyMeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt] at hy
  rw [hη_van y hy, Complex.ofReal_zero, sub_zero, mul_one]
  exact norm_calderonKernel_sub_zero_le hA hw hy

private lemma norm_integral_calderonKernel_sub_zero_compl_ball_le {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {η : 𝓓((⊤ : Opens ℝ), ℝ)} {M w : ℝ} (hM : 0 < M)
    (hw : |w| < M / 2) (hη_van : ∀ y : ℝ, M ≤ |y| → η y = 0) :
    ‖∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
        (calderonCommutatorKernel A w y - calderonCommutatorKernel A 0 y) * (1 - (η y : ℂ))‖ ≤
      (14 * Real.pi⁻¹ * (L : ℝ) * |w|) * (2 * M⁻¹) := by
  have hint := integrableOn_calderonKernel_sub_zero_compl_ball hA hM hw hη_van
  have hdom := (integrableOn_abs_rpow_neg_two_compl_ball hM).const_mul
    (14 * Real.pi⁻¹ * (L : ℝ) * |w|)
  calc ‖∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
          (calderonCommutatorKernel A w y - calderonCommutatorKernel A 0 y) *
            (1 - (η y : ℂ))‖
      ≤ ∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
          ‖(calderonCommutatorKernel A w y - calderonCommutatorKernel A 0 y) *
            (1 - (η y : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in (Metric.ball (0 : ℝ) M)ᶜ, (14 * Real.pi⁻¹ * (L : ℝ) * |w|) * |y| ^ (-(2 : ℝ)) := by
        refine setIntegral_mono_on hint.norm hdom measurableSet_ball.compl fun y hy ↦ ?_
        rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt] at hy
        rw [hη_van y hy, Complex.ofReal_zero, sub_zero, mul_one]
        exact norm_calderonKernel_sub_zero_le hA hw hy
    _ = (14 * Real.pi⁻¹ * (L : ℝ) * |w|) * (2 * M⁻¹) := by
        rw [integral_const_mul, integral_abs_rpow_neg_two_compl_ball hM]

private lemma norm_calderonKernel_mul_one_sub_le {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {η : 𝓓((⊤ : Opens ℝ), ℝ)} {x₀ R w y : ℝ} (hR : 0 < R) (hw : w ∈ Metric.ball x₀ R)
    (hη : ∀ z ∈ Metric.ball x₀ (2 * R), η z = 1) :
    ‖calderonCommutatorKernel A w y * (1 - (η y : ℂ))‖ ≤
      Real.pi⁻¹ * (L : ℝ) * R⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) := by
  by_cases hy_ball : y ∈ Metric.ball x₀ (2 * R)
  · simp only [hη y hy_ball, Complex.ofReal_one, sub_self, mul_zero, norm_zero]
    positivity
  · have hwy_ge : R ≤ |w - y| := dist_ge_of_mem_ball_notMem_two_ball hw hy_ball
    have hwy_ne : w ≠ y := fun heq ↦ by rw [heq, sub_self, abs_zero] at hwy_ge; linarith
    have hsz := (isStandardCZKernel_calderonCommutatorKernel hA).2.2.2.1 w y hwy_ne
    rw [Module.finrank_self, Nat.cast_one, NNReal.coe_mul,
      Real.coe_toNNReal _ (inv_nonneg.mpr Real.pi_pos.le), Real.dist_eq,
      Real.rpow_neg (abs_nonneg _), Real.rpow_one] at hsz
    have hη_bd : ‖1 - (η y : ℂ)‖ ≤ 1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_one_sub_testFunction_le η y
    rw [norm_mul]
    calc ‖calderonCommutatorKernel A w y‖ * ‖1 - (η y : ℂ)‖
        ≤ (Real.pi⁻¹ * (L : ℝ) * |w - y|⁻¹) * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) :=
          mul_le_mul hsz hη_bd (norm_nonneg _) (by positivity)
      _ ≤ Real.pi⁻¹ * (L : ℝ) * R⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) := by gcongr

private lemma integrableOn_calderonKernel_mul_one_sub_Ioc {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {η : 𝓓((⊤ : Opens ℝ), ℝ)} {x₀ R M w : ℝ} (hR : 0 < R)
    (hw : w ∈ Metric.ball x₀ R) (hη : ∀ z ∈ Metric.ball x₀ (2 * R), η z = 1) :
    IntegrableOn (fun y : ℝ ↦ calderonCommutatorKernel A w y * (1 - (η y : ℂ)))
      (Set.Ioc (-M) M) volume :=
  (integrableOn_const
    (C := Real.pi⁻¹ * (L : ℝ) * R⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖))
    measure_Ioc_lt_top.ne).mono'
    (((isStandardCZKernel_calderonCommutatorKernel hA).2.1.comp_measurable
      (measurable_const.prodMk measurable_id)).mul
      (measurable_const.sub (Complex.measurable_ofReal.comp
        η.continuous.measurable)).stronglyMeasurable).aestronglyMeasurable
    (.of_forall fun _ ↦ norm_calderonKernel_mul_one_sub_le hA hR hw hη)

private lemma norm_integral_calderonKernel_mul_one_sub_Ioc_le {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {η : 𝓓((⊤ : Opens ℝ), ℝ)} {x₀ R M w : ℝ} (hR : 0 < R)
    (hM : 0 < M) (hw : w ∈ Metric.ball x₀ R) (hη : ∀ z ∈ Metric.ball x₀ (2 * R), η z = 1) :
    ‖∫ y in Set.Ioc (-M) M, calderonCommutatorKernel A w y * (1 - (η y : ℂ))‖ ≤
      Real.pi⁻¹ * (L : ℝ) * R⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) * (2 * M) := by
  have hint := integrableOn_calderonKernel_mul_one_sub_Ioc hA (M := M) hR hw hη
  calc ‖∫ y in Set.Ioc (-M) M, calderonCommutatorKernel A w y * (1 - (η y : ℂ))‖
      ≤ ∫ y in Set.Ioc (-M) M, ‖calderonCommutatorKernel A w y * (1 - (η y : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Set.Ioc (-M) M,
          Real.pi⁻¹ * (L : ℝ) * R⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) :=
        setIntegral_mono_on hint.norm (integrableOn_const measure_Ioc_lt_top.ne)
          measurableSet_Ioc fun _ _ ↦ norm_calderonKernel_mul_one_sub_le hA hR hw hη
    _ = Real.pi⁻¹ * (L : ℝ) * R⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) * (2 * M) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring

private lemma norm_sub_kernel_zero_mul_one_sub_le {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {η : 𝓓((⊤ : Opens ℝ), ℝ)} {x₀ R M x y : ℝ} (hR : 0 < R) (hx : x ∈ Metric.ball x₀ R)
    (hη : ∀ z ∈ Metric.ball x₀ (2 * R), η z = 1) (hy : |y| ≤ M) :
    ‖((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ)‖ ≤
      Real.pi⁻¹ * ((L : ℝ) * M) * (R ^ 2)⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) := by
  have hM_nn : 0 ≤ M := (abs_nonneg y).trans hy
  by_cases hy_ball : y ∈ Metric.ball x₀ (2 * R)
  · simp only [hη y hy_ball, sub_self, mul_zero, Complex.ofReal_zero, norm_zero]
    positivity
  · have hxy_ge : R ≤ |x - y| := dist_ge_of_mem_ball_notMem_two_ball hx hy_ball
    have hA_bd : |A 0 - A y| ≤ (L : ℝ) * M := by
      have hd := hA.dist_le_mul 0 y
      rw [Real.dist_eq, Real.dist_eq, zero_sub, abs_neg] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left hy L.coe_nonneg)
    have hη_bd := abs_one_sub_testFunction_le η y
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr Real.pi_pos), abs_div, abs_pow, div_eq_mul_inv]
    calc Real.pi⁻¹ * (|A 0 - A y| * (|x - y| ^ 2)⁻¹) * |1 - η y|
        = Real.pi⁻¹ * |A 0 - A y| * (|x - y| ^ 2)⁻¹ * |1 - η y| := by ring
      _ ≤ Real.pi⁻¹ * ((L : ℝ) * M) * (R ^ 2)⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) := by
          gcongr

private lemma integrableOn_sub_kernel_zero_Ioc {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {η : 𝓓((⊤ : Opens ℝ), ℝ)} {x₀ R M x : ℝ} (hR : 0 < R) (hx : x ∈ Metric.ball x₀ R)
    (hη : ∀ z ∈ Metric.ball x₀ (2 * R), η z = 1) :
    IntegrableOn
      (fun y : ℝ ↦ ((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ))
      (Set.Ioc (-M) M) volume := by
  refine (integrableOn_const
    (C := Real.pi⁻¹ * ((L : ℝ) * M) * (R ^ 2)⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖))
    measure_Ioc_lt_top.ne).mono'
    (Complex.measurable_ofReal.comp
      ((((measurable_const.sub (hA.continuous.comp continuous_id).measurable).div
        ((continuous_const.sub continuous_id).pow 2).measurable).const_mul Real.pi⁻¹).mul
        (measurable_const.sub (η.continuous.comp continuous_id).measurable))).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact norm_sub_kernel_zero_mul_one_sub_le hA hR hx hη (abs_le.mpr ⟨hy.1.le, hy.2⟩)

private lemma norm_integral_sub_kernel_zero_Ioc_le {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {η : 𝓓((⊤ : Opens ℝ), ℝ)} {x₀ R M x : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hx : x ∈ Metric.ball x₀ R) (hη : ∀ z ∈ Metric.ball x₀ (2 * R), η z = 1) :
    ‖∫ y in Set.Ioc (-M) M,
        ((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ)‖ ≤
      Real.pi⁻¹ * ((L : ℝ) * M) * (R ^ 2)⁻¹ *
        (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) * (2 * M) := by
  have hint := integrableOn_sub_kernel_zero_Ioc hA (M := M) hR hx hη
  calc ‖∫ y in Set.Ioc (-M) M,
          ((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ)‖
      ≤ ∫ y in Set.Ioc (-M) M,
          ‖((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Set.Ioc (-M) M,
          Real.pi⁻¹ * ((L : ℝ) * M) * (R ^ 2)⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) :=
        setIntegral_mono_on hint.norm (integrableOn_const measure_Ioc_lt_top.ne)
          measurableSet_Ioc fun y hy ↦
            norm_sub_kernel_zero_mul_one_sub_le hA hR hx hη (abs_le.mpr ⟨hy.1.le, hy.2⟩)
    _ = Real.pi⁻¹ * ((L : ℝ) * M) * (R ^ 2)⁻¹ *
          (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) * (2 * M) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring

/-! ### 2. Pairing Decomposition Helpers -/

private lemma integral_hilbertOfDeriv_mul_eq_piece {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {N : ℕ} (hmean : ∫ x : ℝ, ψ x = 0)
    (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) ((2 : ℝ) ^ N)) :
    ∫ x : ℝ, hilbertOfDeriv A hA x * (ψ x : ℂ) =
      (∫ x : ℝ, MeasureTheory.hilbertTransform
        (derivIndicatorLp hA (measurableSet_ball (x := (0 : ℝ)) (ε := (2 : ℝ) ^ (N + 1)))
          measure_ball_lt_top.ne) x * (ψ x : ℂ)) +
      ∫ x : ℝ, (∫ y in (Metric.ball (0 : ℝ) ((2 : ℝ) ^ (N + 1)))ᶜ,
        (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) *
        (ψ x : ℂ) := by
  let M : ℝ := (2 : ℝ) ^ (N + 1)
  have hM_pos : 0 < M := by positivity
  have hhalf : (2 : ℝ) ^ N = M / 2 := by dsimp [M]; ring
  let dA_N : Lp ℂ 2 (volume : Measure ℝ) :=
    derivIndicatorLp hA (measurableSet_ball (x := (0 : ℝ)) (ε := M)) measure_ball_lt_top.ne
  have hmean_c : ∫ x : ℝ, (ψ x : ℂ) = 0 := by
    rw [show ∫ x : ℝ, (ψ x : ℂ) = Complex.ofRealCLM (∫ x : ℝ, ψ x) from
        Complex.ofRealCLM.integral_comp_comm
          (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport),
      hmean, map_zero]
  have hae : ∀ᵐ x : ℝ, hilbertOfDeriv A hA x * (ψ x : ℂ) =
      hilbertOfDerivPiece A hA N x * (ψ x : ℂ) := by
    filter_upwards [ae_hilbertOfDeriv_eq_piece A hA N] with x hx
    by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
    · rw [hx (hsupp hxψ)]
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  rw [integral_congr_ae hae]
  let cN : ℂ := ∫ y in Metric.ball (0 : ℝ) M \ Metric.ball (0 : ℝ) 2,
    (((Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)
  have hint1 : Integrable (fun x : ℝ ↦ MeasureTheory.hilbertTransform dA_N x * (ψ x : ℂ))
      volume := by
    simpa only [Complex.real_smul, mul_comm] using
      ((Lp.memLp (MeasureTheory.hilbertTransform dA_N)).locallyIntegrable
        (by norm_num)).integrable_smul_left_of_hasCompactSupport ψ.continuous ψ.hasCompactSupport
  have hint2 : Integrable (fun x : ℝ ↦ (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
      (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) *
      (ψ x : ℂ)) volume := by
    have hsm : StronglyMeasurable (fun x : ℝ ↦ ∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
        (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) *
          ((deriv A y : ℝ) : ℂ)) := by
      have hprod : StronglyMeasurable fun p : ℝ × ℝ ↦
          (Set.univ ×ˢ (Metric.ball (0 : ℝ) M)ᶜ).indicator
            (fun q : ℝ × ℝ ↦
              (((Real.pi * (q.1 - q.2))⁻¹ - (Real.pi * (0 - q.2))⁻¹ : ℝ) : ℂ) *
                ((deriv A q.2 : ℝ) : ℂ)) p :=
        (((Complex.measurable_ofReal.comp ((measurable_const.mul
          (measurable_fst.sub measurable_snd)).inv.sub
          (measurable_const.mul (measurable_const.sub measurable_snd)).inv)).mul
          (Complex.measurable_ofReal.comp ((measurable_deriv A).comp measurable_snd))).indicator
          (MeasurableSet.univ.prod measurableSet_ball.compl)).stronglyMeasurable
      convert hprod.integral_prod_right' (ν := volume) using 1
      ext x; rw [← integral_indicator measurableSet_ball.compl]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ (Metric.ball (0 : ℝ) M)ᶜ <;> simp [hy]
    refine ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.const_mul
      (2 * Real.pi⁻¹ * (L : ℝ))).mono'
      (hsm.mul
        (Complex.continuous_ofReal.comp ψ.continuous).stronglyMeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
    · have hx_lt : |x| < (2 : ℝ) ^ N := by simpa [mem_ball_zero_iff] using hsupp hxψ
      have hdom_abs : IntegrableOn
          (fun y : ℝ ↦ ((L : ℝ) * (2 * Real.pi⁻¹ * |x|)) * |y| ^ (-(2 : ℝ)))
          (Metric.ball (0 : ℝ) M)ᶜ volume :=
        (integrableOn_abs_rpow_neg_two_compl_ball hM_pos).const_mul _
      have hint_x : IntegrableOn
          (fun y : ℝ ↦ (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) *
            ((deriv A y : ℝ) : ℂ))
          (Metric.ball (0 : ℝ) M)ᶜ volume := by
        refine ((integrableOn_hilbertKernel_sub_compl_ball hM_pos
          (hx_lt.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ N)))).norm.const_mul
          (L : ℝ)).mono'
          (((Complex.measurable_ofReal.comp ((measurable_const.mul
            (measurable_const.sub measurable_id)).inv.sub
            (measurable_const.mul (measurable_const.sub measurable_id)).inv)).mul
            (Complex.measurable_ofReal.comp (measurable_deriv A))).aestronglyMeasurable)
          (.of_forall fun y ↦ ?_)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hA (x₀ := y))
          (abs_nonneg _)
      have hbd : ‖∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
          (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)‖ ≤
          2 * Real.pi⁻¹ * (L : ℝ) := by
        calc ‖∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
                (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) *
                  ((deriv A y : ℝ) : ℂ)‖
            ≤ ∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
                ‖(((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) *
                  ((deriv A y : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
                ((L : ℝ) * (2 * Real.pi⁻¹ * |x|)) * |y| ^ (-(2 : ℝ)) := by
              refine setIntegral_mono_on hint_x.norm hdom_abs measurableSet_ball.compl fun y hy ↦ ?_
              rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt] at hy
              have hy_pos : 0 < |y| := lt_of_lt_of_le hM_pos hy
              have hxy_ge : |y| / 2 ≤ |x - y| := by
                have htri : |y| ≤ |x - y| + |x| := by
                  simpa [Real.dist_eq, abs_sub_comm] using dist_triangle y x 0
                linarith
              have hxy_pos : 0 < |x - y| := lt_of_lt_of_le (half_pos hy_pos) hxy_ge
              have hdiff : (Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ =
                  Real.pi⁻¹ * x / ((x - y) * y) := by
                rw [zero_sub]
                field_simp [Real.pi_ne_zero, abs_pos.mp hxy_pos, abs_pos.mp hy_pos]; ring
              rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, hdiff, abs_div,
                abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos),
                Real.rpow_neg hy_pos.le, Real.rpow_two, div_eq_mul_inv]
              have h1 : Real.pi⁻¹ * |x| * (|x - y| * |y|)⁻¹ ≤
                  2 * Real.pi⁻¹ * |x| * (|y| ^ 2)⁻¹ := by
                have hle1 : Real.pi⁻¹ * |x| * (|x - y| * |y|)⁻¹ ≤
                    Real.pi⁻¹ * |x| * (|y| / 2 * |y|)⁻¹ :=
                  mul_le_mul_of_nonneg_left
                    (inv_anti₀ (mul_pos (half_pos hy_pos) hy_pos)
                      (mul_le_mul_of_nonneg_right hxy_ge (abs_nonneg _))) (by positivity)
                have heq2 : Real.pi⁻¹ * |x| * (|y| / 2 * |y|)⁻¹ =
                    2 * Real.pi⁻¹ * |x| * (|y| ^ 2)⁻¹ := by field_simp [hy_pos.ne']
                linarith
              calc Real.pi⁻¹ * |x| * (|x - y| * |y|)⁻¹ * |deriv A y|
                  ≤ (2 * Real.pi⁻¹ * |x| * (|y| ^ 2)⁻¹) * (L : ℝ) :=
                    mul_le_mul h1
                      (by simpa only [Real.norm_eq_abs] using
                        norm_deriv_le_of_lipschitz hA (x₀ := y))
                      (abs_nonneg _) (by positivity)
                _ = ((L : ℝ) * (2 * Real.pi⁻¹ * |x|)) * (|y| ^ 2)⁻¹ := by ring
          _ = ((L : ℝ) * (2 * Real.pi⁻¹ * |x|)) * (2 * M⁻¹) := by
              rw [integral_const_mul, integral_abs_rpow_neg_two_compl_ball hM_pos]
          _ ≤ 2 * Real.pi⁻¹ * (L : ℝ) := by
              calc ((L : ℝ) * (2 * Real.pi⁻¹ * |x|)) * (2 * M⁻¹)
                  ≤ ((L : ℝ) * (2 * Real.pi⁻¹ * (2 : ℝ) ^ N)) * (2 * M⁻¹) := by gcongr
                _ = 2 * Real.pi⁻¹ * (L : ℝ) := by rw [hhalf]; field_simp [hM_pos.ne']
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  have hint3 : Integrable (fun x : ℝ ↦ cN * (ψ x : ℂ)) volume :=
    ((Complex.continuous_ofReal.comp ψ.continuous).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.comp_left Complex.ofReal_zero)).const_mul cN
  have hint12 : Integrable (fun x : ℝ ↦ MeasureTheory.hilbertTransform dA_N x * (ψ x : ℂ) +
      (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
        (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) *
        (ψ x : ℂ)) volume := hint1.add hint2
  have hsplit : (fun x : ℝ ↦ hilbertOfDerivPiece A hA N x * (ψ x : ℂ)) =
      fun x : ℝ ↦ (MeasureTheory.hilbertTransform dA_N x * (ψ x : ℂ) +
        (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
          (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) *
            ((deriv A y : ℝ) : ℂ)) *
          (ψ x : ℂ)) - cN * (ψ x : ℂ) :=
    funext fun x ↦ by dsimp only [cN, dA_N, M]; rw [hilbertOfDerivPiece_def]; ring
  rw [hsplit, integral_sub hint12 hint3, integral_add hint1 hint2,
    integral_const_mul, hmean_c, mul_zero, sub_zero]

private lemma integral_hilbertTransform_derivIndicatorLp_mul {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {M : ℝ} (hM : 0 < M) :
    ∫ x : ℝ, MeasureTheory.hilbertTransform
      (derivIndicatorLp hA (measurableSet_ball (x := (0 : ℝ)) (ε := M))
        measure_ball_lt_top.ne) x * (ψ x : ℂ) =
      -(((∫ y in (-M)..M, hilbertSmoothApply ψ y * deriv A y : ℝ) : ℂ)) := by
  let dA_N := derivIndicatorLp hA (measurableSet_ball (x := (0 : ℝ)) (ε := M))
    measure_ball_lt_top.ne
  have hdA_ae : (dA_N : ℝ → ℂ) =ᵐ[volume]
      (Metric.ball (0 : ℝ) M).indicator fun y : ℝ ↦ ((deriv A y : ℝ) : ℂ) :=
    coeFn_derivIndicatorLp hA measurableSet_ball measure_ball_lt_top.ne
  rw [← MeasureTheory.inner_testFunctionToLpComplex, ← ContinuousLinearMap.adjoint_inner_left,
    MeasureTheory.hilbertTransform_def, TauCeti.adjoint_rieszTransform, neg_apply, inner_neg_left,
    ← MeasureTheory.hilbertTransform_def, L2.inner_def, neg_inj]
  have hball_eq : Metric.ball (0 : ℝ) M = Set.Ioo (-M) M := by ext y; simp [abs_lt]
  have hi_ind : Integrable
      ((Metric.ball (0 : ℝ) M).indicator fun y : ℝ ↦ hilbertSmoothApply ψ y * deriv A y)
      volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (((continuous_hilbertSmoothApply ψ).continuousOn.integrableOn_Icc.mono_set
        (by rw [hball_eq]; exact Set.Ioo_subset_Icc_self)).norm.const_mul (L : ℝ) |>.mono'
        ((continuous_hilbertSmoothApply ψ).measurable.mul
          (measurable_deriv A)).aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hA (x₀ := y))
            (abs_nonneg _)))
  have hclm := Complex.ofRealCLM.integral_comp_comm hi_ind
  simp only [Complex.ofRealCLM_apply] at hclm
  rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← hball_eq, ← integral_indicator measurableSet_ball, ← hclm]
  refine integral_congr_ae ?_
  filter_upwards [ae_hilbertTransform_testFunction_eq ψ, hdA_ae] with y hy1 hy2
  rw [RCLike.inner_apply, hy1, hy2]
  by_cases hy : y ∈ Metric.ball (0 : ℝ) M <;> simp [hy, mul_comm]

private lemma integrable_ibp_bdry_mul_testFunction (A : ℝ → ℝ) (ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    {M : ℝ} (hM : 0 < M) (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) (M / 2)) :
    Integrable (fun x : ℝ ↦ ((Real.pi⁻¹ *
      ((A M - A 0) * ((x - M)⁻¹ - (0 - M)⁻¹) -
       (A (-M) - A 0) * ((x - (-M))⁻¹ - (0 - (-M))⁻¹))) : ℝ) * (ψ x : ℂ)) volume := by
  have hi_b : Integrable (fun x : ℝ ↦ (Real.pi⁻¹ *
      ((A M - A 0) * ((x - M)⁻¹ - (0 - M)⁻¹) -
       (A (-M) - A 0) * ((x - (-M))⁻¹ - (0 - (-M))⁻¹))) * ψ x) volume := by
    refine ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.const_mul
      (Real.pi⁻¹ * (|A M - A 0| * ((M / 2)⁻¹ + M⁻¹) +
        |A (-M) - A 0| * ((M / 2)⁻¹ + M⁻¹)))).mono'
      (((measurable_const.mul (((measurable_const.mul ((measurable_id.sub measurable_const).inv.sub
        measurable_const)).sub (measurable_const.mul ((measurable_id.sub measurable_const).inv.sub
        measurable_const))))).mul ψ.continuous.measurable).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
    · have hx_lt : |x| < M / 2 := by simpa [mem_ball_zero_iff] using hsupp hxψ
      have hMx : M / 2 ≤ |x - M| := by
        have := abs_sub_abs_le_abs_sub M x; rw [abs_of_pos hM, abs_sub_comm] at this; linarith
      have hmMx : M / 2 ≤ |x - (-M)| := by
        have := abs_sub_abs_le_abs_sub (-M) x
        rw [abs_neg, abs_of_pos hM, abs_sub_comm] at this; linarith
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
      have ht1 : |(A M - A 0) * ((x - M)⁻¹ - (0 - M)⁻¹)| ≤
          |A M - A 0| * ((M / 2)⁻¹ + M⁻¹) := by
        rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |(x - M)⁻¹ - (0 - M)⁻¹| ≤ |(x - M)⁻¹| + |(0 - M)⁻¹| := abs_sub _ _
          _ = |x - M|⁻¹ + M⁻¹ := by rw [abs_inv, abs_inv, zero_sub, abs_neg, abs_of_pos hM]
          _ ≤ (M / 2)⁻¹ + M⁻¹ := add_le_add (inv_anti₀ (half_pos hM) hMx) le_rfl
      have ht2 : |(A (-M) - A 0) * ((x - (-M))⁻¹ - (0 - (-M))⁻¹)| ≤
          |A (-M) - A 0| * ((M / 2)⁻¹ + M⁻¹) := by
        rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |(x - (-M))⁻¹ - (0 - (-M))⁻¹| ≤ |(x - (-M))⁻¹| + |(0 - (-M))⁻¹| := abs_sub _ _
          _ = |x - (-M)|⁻¹ + M⁻¹ := by
              rw [abs_inv, abs_inv, zero_sub, neg_neg, abs_of_pos hM]
          _ ≤ (M / 2)⁻¹ + M⁻¹ := add_le_add (inv_anti₀ (half_pos hM) hmMx) le_rfl
      exact (abs_sub _ _).trans (add_le_add ht1 ht2)
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  exact (Complex.ofRealCLM.integrable_comp hi_b).congr
    (.of_forall fun x ↦ by dsimp only; rw [Complex.ofRealCLM_apply, Complex.ofReal_mul])

private lemma neg_integral_hilbertSmoothApply_mul_deriv_complex {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {M : ℝ} (hM : 0 < M)
    (hmean : ∫ x : ℝ, ψ x = 0) (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) (M / 2)) :
    -(((∫ y in (-M)..M, hilbertSmoothApply ψ y * deriv A y : ℝ) : ℂ)) =
      (∫ y in Set.Ioc (-M) M,
        ((hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ) y * (A y - A 0) : ℝ) : ℂ)) +
      ∫ x : ℝ, ((Real.pi⁻¹ *
        ((A M - A 0) * ((x - M)⁻¹ - (0 - M)⁻¹) -
         (A (-M) - A 0) * ((x - (-M))⁻¹ - (0 - (-M))⁻¹))) : ℝ) * (ψ x : ℂ) := by
  let dψ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ
  have hibp_real := ibp_hilbertSmoothApply_mul_deriv hA ψ hM hmean hsupp
  have hi_a : IntegrableOn (fun y : ℝ ↦ hilbertSmoothApply dψ y * (A y - A 0))
      (Set.Ioc (-M) M) volume :=
    ((continuous_hilbertSmoothApply dψ).mul
      (hA.continuous.sub continuous_const)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hi_b : Integrable (fun x : ℝ ↦ (Real.pi⁻¹ *
      ((A M - A 0) * ((x - M)⁻¹ - (0 - M)⁻¹) -
       (A (-M) - A 0) * ((x - (-M))⁻¹ - (0 - (-M))⁻¹))) * ψ x) volume :=
    (Complex.reCLM.integrable_comp (integrable_ibp_bdry_mul_testFunction A ψ hM hsupp)).congr
      (.of_forall fun x ↦ by
        dsimp only; rw [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re])
  have hclm1 := Complex.ofRealCLM.integral_comp_comm hi_a
  have hclm2 := Complex.ofRealCLM.integral_comp_comm hi_b
  simp only [Complex.ofRealCLM_apply] at hclm1 hclm2
  rw [← Complex.ofReal_neg, hibp_real, Complex.ofReal_add, ← hclm1, ← hclm2]
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ Complex.ofReal_mul _ _)

private lemma integrable_calderonKernel_tail_mul_testFunction {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) (ψ η : 𝓓((⊤ : Opens ℝ), ℝ)) {M : ℝ} (hM : 0 < M)
    (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) (M / 2))
    (hη_van : ∀ y : ℝ, M ≤ |y| → η y = 0) :
    Integrable (fun x : ℝ ↦ (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
      (calderonCommutatorKernel A x y - calderonCommutatorKernel A 0 y) * (1 - (η y : ℂ))) *
      (ψ x : ℂ)) volume := by
  have h1 := isStandardCZKernel_calderonCommutatorKernel hA
  have hsm : StronglyMeasurable (fun x : ℝ ↦ ∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
      (calderonCommutatorKernel A x y - calderonCommutatorKernel A 0 y) *
        (1 - (η y : ℂ))) := by
    have hprod : StronglyMeasurable fun p : ℝ × ℝ ↦ (Set.univ ×ˢ (Metric.ball (0 : ℝ) M)ᶜ).indicator
        (fun q : ℝ × ℝ ↦ (calderonCommutatorKernel A q.1 q.2 -
          calderonCommutatorKernel A 0 q.2) * (1 - (η q.2 : ℂ))) p :=
      (((h1.2.1.comp_measurable (measurable_fst.prodMk measurable_snd)).sub
        (h1.2.1.comp_measurable (measurable_const.prodMk measurable_snd))).mul
        (measurable_const.sub (Complex.measurable_ofReal.comp
          (η.continuous.comp continuous_snd).measurable)).stronglyMeasurable).indicator
        (MeasurableSet.univ.prod measurableSet_ball.compl)
    convert hprod.integral_prod_right' (ν := volume) using 1
    ext x; rw [← integral_indicator measurableSet_ball.compl]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ (Metric.ball (0 : ℝ) M)ᶜ <;> simp [hy]
  refine ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.const_mul
    (14 * Real.pi⁻¹ * (L : ℝ))).mono'
    (hsm.mul (Complex.continuous_ofReal.comp ψ.continuous).stronglyMeasurable).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
  · have hx_lt : |x| < M / 2 := by simpa [mem_ball_zero_iff] using hsupp hxψ
    have hbd : ‖∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
        (calderonCommutatorKernel A x y - calderonCommutatorKernel A 0 y) * (1 - (η y : ℂ))‖ ≤
        14 * Real.pi⁻¹ * (L : ℝ) := by
      calc ‖∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
              (calderonCommutatorKernel A x y - calderonCommutatorKernel A 0 y) *
                (1 - (η y : ℂ))‖
          ≤ (14 * Real.pi⁻¹ * (L : ℝ) * |x|) * (2 * M⁻¹) :=
            norm_integral_calderonKernel_sub_zero_compl_ball_le hA hM hx_lt hη_van
        _ ≤ (14 * Real.pi⁻¹ * (L : ℝ) * (M / 2)) * (2 * M⁻¹) := by gcongr
        _ = 14 * Real.pi⁻¹ * (L : ℝ) := by field_simp [hM.ne']
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hxψ]

private lemma integrable_tail_bdry_mul_testFunction {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {M : ℝ} (hM : 0 < M)
    (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) (M / 2)) :
    Integrable (fun x : ℝ ↦
      ((Real.pi⁻¹ * ((A (-M) - A x) / (x - (-M)) - (A (-M) - A 0) / (0 - (-M))) -
        Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M)) : ℝ) : ℂ) * (ψ x : ℂ))
      volume := by
  have hcont : Continuous fun x : ℝ ↦
      (Real.pi⁻¹ * ((A (-M) - A x) / (x - (-M)) - (A (-M) - A 0) / (0 - (-M))) -
        Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M))) * ψ x := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx_ball : x ∈ Metric.ball (0 : ℝ) (3 * M / 4)
    · have hxM : x - M ≠ 0 := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx_ball; linarith [abs_lt.mp hx_ball]
      have hxmM : x - (-M) ≠ 0 := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx_ball; linarith [abs_lt.mp hx_ball]
      exact (((continuousAt_const.mul (((continuousAt_const.sub hA.continuous.continuousAt).div
        (continuousAt_id.sub continuousAt_const) hxmM).sub continuousAt_const)).sub
        (continuousAt_const.mul (((continuousAt_const.sub hA.continuous.continuousAt).div
        (continuousAt_id.sub continuousAt_const) hxM).sub continuousAt_const))).mul
        ψ.continuous.continuousAt)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      have hopen : IsOpen (Metric.closedBall (0 : ℝ) (M / 2))ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      have hx_out : x ∈ (Metric.closedBall (0 : ℝ) (M / 2))ᶜ := by
        rw [mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le]
        rw [mem_ball_zero_iff, Real.norm_eq_abs, not_lt] at hx_ball; linarith
      refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hx_out) fun z hz ↦ ?_
      rw [mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hz
      have hz_not : z ∉ tsupport (ψ : ℝ → ℝ) := fun hm ↦ by
        have : |z| < M / 2 := by simpa [mem_ball_zero_iff] using hsupp hm
        linarith
      simp [image_eq_zero_of_notMem_tsupport hz_not]
  exact (Complex.ofRealCLM.integrable_comp
    (hcont.integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left)).congr
    (.of_forall fun x ↦ by dsimp only; rw [Complex.ofRealCLM_apply, Complex.ofReal_mul])

private lemma integral_tail_mul_testFunction_eq {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) (ψ η : 𝓓((⊤ : Opens ℝ), ℝ)) {M : ℝ} (hM : 0 < M)
    (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) (M / 2))
    (hη_van : ∀ y : ℝ, M ≤ |y| → η y = 0) :
    ∫ x : ℝ, (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
      (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) *
      (ψ x : ℂ) =
      (∫ x : ℝ, (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
        (calderonCommutatorKernel A x y - calderonCommutatorKernel A 0 y) * (1 - (η y : ℂ))) *
        (ψ x : ℂ)) +
      ∫ x : ℝ, ((Real.pi⁻¹ * ((A (-M) - A x) / (x - (-M)) - (A (-M) - A 0) / (0 - (-M))) -
        Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M)) : ℝ) : ℂ) * (ψ x : ℂ) := by
  have hpt_x : ∀ x : ℝ, (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
      (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) *
      (ψ x : ℂ) =
      (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
        (calderonCommutatorKernel A x y - calderonCommutatorKernel A 0 y) * (1 - (η y : ℂ))) *
        (ψ x : ℂ) +
      ((Real.pi⁻¹ * ((A (-M) - A x) / (x - (-M)) - (A (-M) - A 0) / (0 - (-M))) -
        Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M)) : ℝ) : ℂ) *
        (ψ x : ℂ) := fun x ↦ by
    by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
    · have hx_lt : |x| < M / 2 := by simpa [mem_ball_zero_iff] using hsupp hxψ
      rw [integral_compl_ball_eq_tail_rays hA hM hx_lt hη_van]; ring
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  simp_rw [hpt_x]
  exact integral_add (integrable_calderonKernel_tail_mul_testFunction hA ψ η hM hsupp hη_van)
    (integrable_tail_bdry_mul_testFunction hA ψ hM hsupp)

private lemma calderonCommutatorDistOp_eq_Ioc_sub {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) (η ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {M : ℝ}
    (hη_van : ∀ y : ℝ, M ≤ |y| → η y = 0) :
    calderonCommutatorDistOp A hA η ψ =
      (∫ y in Set.Ioc (-M) M, (((A y - A 0) * η y *
        hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ) y : ℝ) : ℂ)) -
      ∫ x : ℝ, (((A x - A 0) *
        hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) η) x * ψ x : ℝ) : ℂ) := by
  let dη : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) η
  let dψ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ
  let A₀ : ℝ → ℝ := fun y ↦ A y - A 0
  rw [← calderonCommutatorDistOp_sub_const A hA (A 0) η ψ, calderonCommutatorDistOp_apply]
  have hsub_fn : (fun y : ℝ ↦ (A₀ y : ℂ) *
      ((η y : ℂ) * (hilbertSmoothApply dψ y : ℂ) -
        (hilbertSmoothApply dη y : ℂ) * (ψ y : ℂ))) =
      fun y : ℝ ↦ (((A y - A 0) * η y * hilbertSmoothApply dψ y : ℝ) : ℂ) -
        (((A y - A 0) * hilbertSmoothApply dη y * ψ y : ℝ) : ℂ) :=
    funext fun y ↦ by dsimp [A₀]; push_cast; ring
  have hi1 : Integrable (fun y : ℝ ↦ (((A y - A 0) * η y * hilbertSmoothApply dψ y : ℝ) : ℂ))
      volume := by
    have hcont : Continuous fun y : ℝ ↦ (A y - A 0) * η y * hilbertSmoothApply dψ y :=
      ((hA.continuous.sub continuous_const).mul η.continuous).mul (continuous_hilbertSmoothApply dψ)
    exact (Complex.continuous_ofReal.comp hcont).integrable_of_hasCompactSupport
      (((η.hasCompactSupport.mul_left).mul_right).comp_left Complex.ofReal_zero)
  have hi2 : Integrable (fun x : ℝ ↦ (((A x - A 0) * hilbertSmoothApply dη x * ψ x : ℝ) : ℂ))
      volume := by
    have hcont : Continuous fun x : ℝ ↦ (A x - A 0) * hilbertSmoothApply dη x * ψ x :=
      ((hA.continuous.sub continuous_const).mul (continuous_hilbertSmoothApply dη)).mul ψ.continuous
    exact (Complex.continuous_ofReal.comp hcont).integrable_of_hasCompactSupport
      ((ψ.hasCompactSupport.mul_left).comp_left Complex.ofReal_zero)
  rw [hsub_fn, integral_sub hi1 hi2]
  congr 1
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Set.Ioc (-M) M
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    simp [hη_van y (abs_ge_of_notMem_Ioc hy)]

private lemma swap_Ioc_hilbertSmoothApply_lineDeriv {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) (ψ η : 𝓓((⊤ : Opens ℝ), ℝ)) {x₀ R M : ℝ} (hR : 0 < R)
    (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball x₀ R)
    (hη : ∀ y ∈ Metric.ball x₀ (2 * R), η y = 1) :
    (∫ y in Set.Ioc (-M) M,
      ((hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ) y * (A y - A 0) : ℝ) : ℂ)) -
    (∫ y in Set.Ioc (-M) M, (((A y - A 0) * η y *
      hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ) y : ℝ) : ℂ)) =
    ∫ x : ℝ, (∫ y in Set.Ioc (-M) M,
      (((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ))) * (ψ x : ℂ) := by
  let dψ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ
  have hi_a : IntegrableOn (fun y : ℝ ↦ ((hilbertSmoothApply dψ y * (A y - A 0) : ℝ) : ℂ))
      (Set.Ioc (-M) M) volume :=
    (Complex.continuous_ofReal.comp
      ((continuous_hilbertSmoothApply dψ).mul
        (hA.continuous.sub continuous_const))).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hi_b : IntegrableOn (fun y : ℝ ↦ (((A y - A 0) * η y * hilbertSmoothApply dψ y : ℝ) : ℂ))
      (Set.Ioc (-M) M) volume :=
    (Complex.continuous_ofReal.comp
      (((hA.continuous.sub continuous_const).mul η.continuous).mul
        (continuous_hilbertSmoothApply dψ))).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [← integral_sub hi_a hi_b]
  have hpt_y : ∀ y : ℝ, ((hilbertSmoothApply dψ y * (A y - A 0) : ℝ) : ℂ) -
      (((A y - A 0) * η y * hilbertSmoothApply dψ y : ℝ) : ℂ) =
      ∫ x : ℝ, (((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ)) * (ψ x : ℂ) :=
    fun y ↦ by
      by_cases hy_ball : y ∈ Metric.ball x₀ (2 * R)
      · simp only [hη y hy_ball, sub_self, mul_zero, Complex.ofReal_zero, zero_mul,
          integral_zero]
        rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero]
        ring
      · have hy_not_ψ : y ∉ tsupport (ψ : ℝ → ℝ) := fun hm ↦ by
          have := dist_ge_of_mem_ball_notMem_two_ball (hsupp hm) hy_ball
          rw [sub_self, abs_zero] at this; linarith
        have hy_not_dψ : y ∉ tsupport (dψ : ℝ → ℝ) := fun hm ↦
          hy_not_ψ (lineDeriv_tsupport_subset ψ hm)
        rw [hilbertSmoothApply_eq_integral_of_notMem_tsupport dψ hy_not_dψ,
          integral_lineDeriv_div_sub_eq_neg_integral_div_sq ψ hy_not_ψ]
        have hint_x : Integrable (fun x : ℝ ↦ ψ x / (y - x) ^ 2) volume := by
          refine ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.mul_const
            (R ^ 2)⁻¹).mono' ((ψ.continuous.measurable.div
            ((continuous_const.sub continuous_id).pow 2).measurable).aestronglyMeasurable)
            (.of_forall fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_div, abs_pow]
          by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
          · have hyx_ge : R ≤ |y - x| := by
              rw [abs_sub_comm]; exact dist_ge_of_mem_ball_notMem_two_ball (hsupp hx) hy_ball
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left
              (inv_anti₀ (sq_pos_of_pos hR) (pow_le_pow_left₀ hR.le hyx_ge 2)) (abs_nonneg _)
          · simp [image_eq_zero_of_notMem_tsupport hx]
        have hclm := Complex.ofRealCLM.integral_comp_comm hint_x
        simp only [Complex.ofRealCLM_apply] at hclm
        have hint_c : Integrable (fun x : ℝ ↦ ((ψ x / (y - x) ^ 2 : ℝ) : ℂ)) volume :=
          Complex.ofRealCLM.integrable_comp hint_x
        have hi1 : Integrable (fun a : ℝ ↦
            (Real.pi : ℂ)⁻¹ * -((ψ a / (y - a) ^ 2 : ℝ) : ℂ) * ((A y : ℂ) - (A 0 : ℂ)))
            volume := (hint_c.neg.const_mul _).mul_const _
        have hi2 : Integrable (fun a : ℝ ↦
            ((A y : ℂ) - (A 0 : ℂ)) * (η y : ℂ) *
              ((Real.pi : ℂ)⁻¹ * -((ψ a / (y - a) ^ 2 : ℝ) : ℂ))) volume :=
          (hint_c.neg.const_mul _).const_mul _
        push_cast
        rw [← hclm, ← integral_neg, ← integral_const_mul, ← integral_mul_const,
          ← integral_const_mul, ← integral_sub hi1 hi2]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        have hsq : (y - x) ^ 2 = (x - y) ^ 2 := by ring
        rw [hsq]; push_cast; ring
  have hcongr_y : ∫ y in Set.Ioc (-M) M,
      (((hilbertSmoothApply dψ y * (A y - A 0) : ℝ) : ℂ) -
        (((A y - A 0) * η y * hilbertSmoothApply dψ y : ℝ) : ℂ)) =
      ∫ y in Set.Ioc (-M) M, ∫ x : ℝ,
        (((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ)) * (ψ x : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ hpt_y y
  rw [hcongr_y]
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      (((Real.pi⁻¹ * ((A 0 - A p.1) / (p.2 - p.1) ^ 2) * (1 - η p.1) : ℝ) : ℂ)) * (ψ p.2 : ℂ))
      ((volume.restrict (Set.Ioc (-M) M)).prod volume) := by
    set C_y : ℝ :=
      Real.pi⁻¹ * ((L : ℝ) * M) * (R ^ 2)⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖)
    have hdom : Integrable (fun p : ℝ × ℝ ↦ C_y * ‖ψ p.2‖)
        ((volume.restrict (Set.Ioc (-M) M)).prod volume) :=
      (((integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod
        (ψ.continuous.integrable_of_hasCompactSupport
          ψ.hasCompactSupport).norm).const_mul C_y).congr
        (.of_forall fun p ↦ by dsimp only; ring)
    have hmeas : Measurable fun p : ℝ × ℝ ↦
        (((Real.pi⁻¹ * ((A 0 - A p.1) / (p.2 - p.1) ^ 2) * (1 - η p.1) : ℝ) : ℂ)) * (ψ p.2 : ℂ) :=
      (Complex.measurable_ofReal.comp
        ((((measurable_const.sub (hA.continuous.comp continuous_fst).measurable).div
          ((continuous_snd.sub continuous_fst).pow 2).measurable).const_mul Real.pi⁻¹).mul
          (measurable_const.sub (η.continuous.comp continuous_fst).measurable))).mul
        (Complex.measurable_ofReal.comp (ψ.continuous.comp continuous_snd).measurable)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    have hae_p : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioc (-M) M)).prod volume,
        p ∈ Set.Ioc (-M) M ×ˢ (Set.univ : Set ℝ) := by
      have hmr : ((volume.restrict (Set.Ioc (-M) M)).prod volume) =
          (volume.prod volume).restrict (Set.Ioc (-M) M ×ˢ (Set.univ : Set ℝ)) := by
        conv_rhs => rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hmr]; exact ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)
    filter_upwards [hae_p] with ⟨y, x⟩ hp
    by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
    · rw [norm_mul, Complex.norm_real (ψ x)]
      exact mul_le_mul_of_nonneg_right
        (norm_sub_kernel_zero_mul_one_sub_le hA hR (hsupp hxψ) hη (abs_le.mpr ⟨hp.1.1.le, hp.1.2⟩))
        (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  rw [integral_integral_swap
    (f := fun y x ↦ (((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ)) * (ψ x : ℂ))
    hprod_int]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact integral_mul_const _ _

/-! ### 3. David–Journé $T(1) \in \mathrm{BMO}(\mathbb{R})$ Verification -/

/-- **Explicit $T(1) = H(A')$ Distributional Pairing Identity**: for every $L$-Lipschitz
profile $A : \mathbb{R} \to \mathbb{R}$, the distributional first Calderón commutator satisfies the
localized David–Journé $T(1)$ pairing against `hilbertOfDeriv A hA`. -/
theorem hilbertOfDeriv_t1_pairing_eq (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (ψ η : 𝓓((⊤ : Opens ℝ), ℝ)) (x₀ R : ℝ) (hR : 0 < R)
    (hmean : ∫ x : ℝ, ψ x = 0) (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball x₀ R)
    (hη : ∀ x ∈ Metric.ball x₀ (2 * R), η x = 1) :
    ∫ x : ℝ, hilbertOfDeriv A hA x * (ψ x : ℂ) =
      calderonCommutatorDistOp A hA η ψ +
        ∫ x : ℝ, ∫ y : ℝ, (calderonCommutatorKernel A x y - calderonCommutatorKernel A x₀ y) *
          (1 - (η y : ℂ)) * (ψ x : ℂ) := by
  obtain ⟨R₁, hR₁⟩ := η.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℝ)
  let N : ℕ := Nat.ceil (|x₀| + 2 * R + max R₁ 0 + 2)
  let M : ℝ := (2 : ℝ) ^ (N + 1)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hhalf : (2 : ℝ) ^ N = M / 2 := by dsimp [M]; ring
  have hN_gt : |x₀| + 2 * R + max R₁ 0 + 2 ≤ (2 : ℝ) ^ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hM_gt_box : |x₀| + 2 * R < M := by
    linarith [le_max_right R₁ 0, show 0 < (2 : ℝ) ^ N by positivity]
  have hQ2_sub_BN : Metric.ball x₀ (2 * R) ⊆ Metric.ball (0 : ℝ) ((2 : ℝ) ^ N) := fun x hx ↦ by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    have hx' : |x - x₀| < 2 * R := by simpa [Real.dist_eq] using hx
    have htri : |x| ≤ |x - x₀| + |x₀| := by simpa [Real.dist_eq] using dist_triangle x x₀ 0
    linarith [le_max_right R₁ 0]
  have hQ_sub_BN : Metric.ball x₀ R ⊆ Metric.ball (0 : ℝ) ((2 : ℝ) ^ N) :=
    (Metric.ball_subset_ball (by linarith)).trans hQ2_sub_BN
  have hQ_sub_half : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) (M / 2) := by
    rw [← hhalf]; exact hsupp.trans hQ_sub_BN
  have hη_sub_BM : tsupport (η : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) M := fun x hx ↦ by
    have hx' : |x| < R₁ := by simpa [Real.dist_eq] using hR₁ hx
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith [le_max_left R₁ 0, abs_nonneg x₀, show 0 < (2 : ℝ) ^ N by positivity]
  have hη_van_M : ∀ y : ℝ, M ≤ |y| → η y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have : |y| < M := by simpa [mem_ball_zero_iff] using hη_sub_BM hm
      linarith
  let dη : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) η
  have hmean_c : ∫ x : ℝ, (ψ x : ℂ) = 0 := by
    rw [show ∫ x : ℝ, (ψ x : ℂ) = Complex.ofRealCLM (∫ x : ℝ, ψ x) from
        Complex.ofRealCLM.integral_comp_comm
          (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport),
      hmean, map_zero]
  let K_in : ℝ → ℂ := fun x ↦ ∫ y in Set.Ioc (-M) M,
    calderonCommutatorKernel A x y * (1 - (η y : ℂ))
  let K_out : ℝ → ℂ := fun x ↦ ∫ y in (Set.Ioc (-M) M)ᶜ,
    (calderonCommutatorKernel A x y - calderonCommutatorKernel A 0 y) * (1 - (η y : ℂ))
  have hK_merge : ∀ z : ℝ, z ∈ Metric.ball x₀ R → |z| < M / 2 →
      K_in z + K_out z - (K_in x₀ + K_out x₀) =
      ∫ y : ℝ, (calderonCommutatorKernel A z y - calderonCommutatorKernel A x₀ y) *
        (1 - (η y : ℂ)) := fun z hzQ hz_half ↦ by
    have hint_in : ∀ w : ℝ, w ∈ Metric.ball x₀ R → IntegrableOn
        (fun y : ℝ ↦ calderonCommutatorKernel A w y * (1 - (η y : ℂ)))
        (Set.Ioc (-M) M) volume := fun w hwQ ↦
      integrableOn_calderonKernel_mul_one_sub_Ioc hA (M := M) hR hwQ hη
    have hint_out : ∀ w : ℝ, |w| < M / 2 → IntegrableOn
        (fun y : ℝ ↦ (calderonCommutatorKernel A w y - calderonCommutatorKernel A 0 y) *
          (1 - (η y : ℂ)))
        (Set.Ioc (-M) M)ᶜ volume := fun w hw_half ↦ by
      rw [← integrableOn_congr_set_ae (ae_compl_ball_eq_compl_Ioc M)]
      exact integrableOn_calderonKernel_sub_zero_compl_ball hA hM_pos hw_half hη_van_M
    have hx0Q : x₀ ∈ Metric.ball x₀ R := Metric.mem_ball_self hR
    have hx0_half : |x₀| < M / 2 := by
      rw [← hhalf]; simpa [mem_ball_zero_iff] using hQ_sub_BN hx0Q
    have hsub_in : K_in z - K_in x₀ = ∫ y in Set.Ioc (-M) M,
        (calderonCommutatorKernel A z y - calderonCommutatorKernel A x₀ y) * (1 - (η y : ℂ)) := by
      dsimp only [K_in]; rw [← integral_sub (hint_in z hzQ) (hint_in x₀ hx0Q)]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by ring
    have hsub_out : K_out z - K_out x₀ = ∫ y in (Set.Ioc (-M) M)ᶜ,
        (calderonCommutatorKernel A z y - calderonCommutatorKernel A x₀ y) * (1 - (η y : ℂ)) := by
      dsimp only [K_out]; rw [← integral_sub (hint_out z hz_half) (hint_out x₀ hx0_half)]
      refine setIntegral_congr_fun measurableSet_Ioc.compl fun y _ ↦ by ring
    have h_all : Integrable
        (fun y : ℝ ↦ (calderonCommutatorKernel A z y - calderonCommutatorKernel A x₀ y) *
          (1 - (η y : ℂ))) volume := by
      rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ioc (-M) M)]
      exact ((hint_in z hzQ).sub (hint_in x₀ hx0Q) |>.congr_fun
        (fun y _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc).union
        ((hint_out z hz_half).sub (hint_out x₀ hx0_half) |>.congr_fun
          (fun y _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc.compl)
    rw [show K_in z + K_out z - (K_in x₀ + K_out x₀) = (K_in z - K_in x₀) + (K_out z - K_out x₀)
        by ring, hsub_in, hsub_out, integral_add_compl measurableSet_Ioc h_all]
  have hint_const : Integrable (fun x : ℝ ↦ (K_in x₀ + K_out x₀) * (ψ x : ℂ)) volume :=
    ((Complex.continuous_ofReal.comp ψ.continuous).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.comp_left Complex.ofReal_zero)).const_mul _
  have hconst_zero : ∫ x : ℝ, (K_in x₀ + K_out x₀) * (ψ x : ℂ) = 0 := by
    rw [integral_const_mul, hmean_c, mul_zero]
  have hint_rhs : Integrable (fun x : ℝ ↦ (∫ y : ℝ,
      (calderonCommutatorKernel A x y - calderonCommutatorKernel A x₀ y) *
        (1 - (η y : ℂ))) * (ψ x : ℂ)) volume := by
    have h1 := isStandardCZKernel_calderonCommutatorKernel hA
    have hsm : StronglyMeasurable (fun x : ℝ ↦ ∫ y : ℝ,
        (calderonCommutatorKernel A x y - calderonCommutatorKernel A x₀ y) *
          (1 - (η y : ℂ))) :=
      (((h1.2.1.comp_measurable (measurable_fst.prodMk measurable_snd)).sub
        (h1.2.1.comp_measurable (measurable_const.prodMk measurable_snd))).mul
        (measurable_const.sub (Complex.measurable_ofReal.comp
          (η.continuous.comp continuous_snd).measurable)).stronglyMeasurable).integral_prod_right'
    let B_in : ℝ := Real.pi⁻¹ * (L : ℝ) * R⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) *
      (2 * M)
    let B_tot : ℝ := B_in + (14 * Real.pi⁻¹ * (L : ℝ) * (M / 2)) * (2 * M⁻¹) +
      (B_in + (14 * Real.pi⁻¹ * (L : ℝ) * |x₀|) * (2 * M⁻¹))
    refine ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.const_mul
      (|B_tot| + 1)).mono'
      (hsm.mul
        (Complex.continuous_ofReal.comp ψ.continuous).stronglyMeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
    · have hxQ : x ∈ Metric.ball x₀ R := hsupp hxψ
      have hx_half : |x| < M / 2 := by
        rw [← hhalf]; simpa [mem_ball_zero_iff] using hQ_sub_BN hxQ
      have hx0Q : x₀ ∈ Metric.ball x₀ R := Metric.mem_ball_self hR
      have hx0_half : |x₀| < M / 2 := by
        rw [← hhalf]; simpa [mem_ball_zero_iff] using hQ_sub_BN hx0Q
      rw [← hK_merge x hxQ hx_half]
      have hbd_out : ∀ w : ℝ, |w| < M / 2 →
          ‖K_out w‖ ≤ (14 * Real.pi⁻¹ * (L : ℝ) * |w|) * (2 * M⁻¹) := fun w hw_half ↦ by
        dsimp only [K_out]; rw [setIntegral_congr_set (ae_compl_ball_eq_compl_Ioc M).symm]
        exact norm_integral_calderonKernel_sub_zero_compl_ball_le hA hM_pos hw_half hη_van_M
      have htot : ‖K_in x + K_out x - (K_in x₀ + K_out x₀)‖ ≤ |B_tot| + 1 := by
        calc ‖K_in x + K_out x - (K_in x₀ + K_out x₀)‖
            ≤ (‖K_in x‖ + ‖K_out x‖) + (‖K_in x₀‖ + ‖K_out x₀‖) :=
              (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
          _ ≤ (B_in + (14 * Real.pi⁻¹ * (L : ℝ) * (M / 2)) * (2 * M⁻¹)) +
              (B_in + (14 * Real.pi⁻¹ * (L : ℝ) * |x₀|) * (2 * M⁻¹)) := by
              have hb1 := norm_integral_calderonKernel_mul_one_sub_Ioc_le hA hR hM_pos hxQ hη
              have hb2 : ‖K_out x‖ ≤ (14 * Real.pi⁻¹ * (L : ℝ) * (M / 2)) * (2 * M⁻¹) :=
                (hbd_out x hx_half).trans (by gcongr)
              have hb3 := norm_integral_calderonKernel_mul_one_sub_Ioc_le hA hR hM_pos hx0Q hη
              have hb4 := hbd_out x₀ hx0_half
              linarith
          _ = B_tot := rfl
          _ ≤ |B_tot| + 1 := (le_abs_self _).trans (by linarith)
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right htot (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  have hi_x1 : Integrable (fun x : ℝ ↦ (∫ y in Set.Ioc (-M) M,
      (((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ))) * (ψ x : ℂ)) volume := by
    have hsm : StronglyMeasurable (fun x : ℝ ↦ ∫ y in Set.Ioc (-M) M,
        (((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ))) := by
      have hprod : StronglyMeasurable fun p : ℝ × ℝ ↦ (Set.univ ×ˢ Set.Ioc (-M) M).indicator
          (fun q : ℝ × ℝ ↦
            ((Real.pi⁻¹ * ((A 0 - A q.2) / (q.1 - q.2) ^ 2) * (1 - η q.2) : ℝ) : ℂ)) p :=
        ((Complex.measurable_ofReal.comp
          ((((measurable_const.sub (hA.continuous.comp continuous_snd).measurable).div
            ((continuous_fst.sub continuous_snd).pow 2).measurable).const_mul Real.pi⁻¹).mul
            (measurable_const.sub (η.continuous.comp continuous_snd).measurable))).indicator
          (MeasurableSet.univ.prod measurableSet_Ioc)).stronglyMeasurable
      convert hprod.integral_prod_right' (ν := volume) using 1
      ext x; rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Set.Ioc (-M) M <;> simp [hy]
    refine ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.const_mul
      (Real.pi⁻¹ * ((L : ℝ) * M) * (R ^ 2)⁻¹ *
        (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) * (2 * M))).mono'
      (hsm.mul
        (Complex.continuous_ofReal.comp ψ.continuous).stronglyMeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right
        (norm_integral_sub_kernel_zero_Ioc_le hA hR hM_pos (hsupp hxψ) hη) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  have hi_x4 : Integrable (fun x : ℝ ↦ (((A x - A 0) * hilbertSmoothApply dη x : ℝ) : ℂ) *
      (ψ x : ℂ)) volume :=
    ((Complex.continuous_ofReal.comp ((hA.continuous.sub continuous_const).mul
      (continuous_hilbertSmoothApply dη))).mul
      (Complex.continuous_ofReal.comp ψ.continuous)).integrable_of_hasCompactSupport
      ((ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
  have hi_b_c := integrable_ibp_bdry_mul_testFunction A ψ hM_pos hQ_sub_half
  have hi_tail := integrable_calderonKernel_tail_mul_testFunction hA ψ η hM_pos hQ_sub_half hη_van_M
  have hi_bdry2 := integrable_tail_bdry_mul_testFunction hA ψ hM_pos hQ_sub_half
  have hi_b2 : Integrable (fun x : ℝ ↦
      ((Real.pi⁻¹ * ((A M - A 0) * ((x - M)⁻¹ - (0 - M)⁻¹) -
        (A (-M) - A 0) * ((x - (-M))⁻¹ - (0 - (-M))⁻¹))) : ℝ) * (ψ x : ℂ) +
      ((Real.pi⁻¹ * ((A (-M) - A x) / (x - (-M)) - (A (-M) - A 0) / (0 - (-M))) -
        Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M)) : ℝ) : ℂ) *
        (ψ x : ℂ)) volume := hi_b_c.add hi_bdry2
  have hi_12 : Integrable (fun x : ℝ ↦
      (∫ y in Set.Ioc (-M) M,
        (((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ))) * (ψ x : ℂ) +
      (((Real.pi⁻¹ * ((A M - A 0) * ((x - M)⁻¹ - (0 - M)⁻¹) -
        (A (-M) - A 0) * ((x - (-M))⁻¹ - (0 - (-M))⁻¹))) : ℝ) * (ψ x : ℂ) +
      ((Real.pi⁻¹ * ((A (-M) - A x) / (x - (-M)) - (A (-M) - A 0) / (0 - (-M))) -
        Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M)) : ℝ) : ℂ) *
        (ψ x : ℂ))) volume := hi_x1.add hi_b2
  have hi_124 : Integrable (fun x : ℝ ↦
      ((∫ y in Set.Ioc (-M) M,
        (((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ))) * (ψ x : ℂ) +
      (((Real.pi⁻¹ * ((A M - A 0) * ((x - M)⁻¹ - (0 - M)⁻¹) -
        (A (-M) - A 0) * ((x - (-M))⁻¹ - (0 - (-M))⁻¹))) : ℝ) * (ψ x : ℂ) +
      ((Real.pi⁻¹ * ((A (-M) - A x) / (x - (-M)) - (A (-M) - A 0) / (0 - (-M))) -
        Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M)) : ℝ) : ℂ) *
        (ψ x : ℂ))) +
      (((A x - A 0) * hilbertSmoothApply dη x : ℝ) : ℂ) * (ψ x : ℂ)) volume := hi_12.add hi_x4
  have hrhs_pull : (∫ x : ℝ, ∫ y : ℝ,
      (calderonCommutatorKernel A x y - calderonCommutatorKernel A x₀ y) *
        (1 - (η y : ℂ)) * (ψ x : ℂ)) =
      ∫ x : ℝ, (∫ y : ℝ,
        (calderonCommutatorKernel A x y - calderonCommutatorKernel A x₀ y) *
          (1 - (η y : ℂ))) * (ψ x : ℂ) :=
    integral_congr_ae (.of_forall fun _ ↦ integral_mul_const _ _)
  rw [hrhs_pull, ← sub_eq_iff_eq_add']
  rw [integral_hilbertOfDeriv_mul_eq_piece hA ψ hmean (hsupp.trans hQ_sub_BN),
    integral_hilbertTransform_derivIndicatorLp_mul hA ψ hM_pos,
    neg_integral_hilbertSmoothApply_mul_deriv_complex hA ψ hM_pos hmean hQ_sub_half,
    integral_tail_mul_testFunction_eq hA ψ η hM_pos hQ_sub_half hη_van_M,
    calderonCommutatorDistOp_eq_Ioc_sub hA η ψ hη_van_M,
    show (fun x : ℝ ↦ (((A x - A 0) * hilbertSmoothApply dη x * ψ x : ℝ) : ℂ)) =
        fun x : ℝ ↦ (((A x - A 0) * hilbertSmoothApply dη x : ℝ) : ℂ) * (ψ x : ℂ) from
      funext fun x ↦ by dsimp [dη]; rw [Complex.ofReal_mul]]
  have hrearr : ∀ a b c d e f : ℂ, (a + b) + (c + d) - (e - f) =
      (a - e) + (b + d) + f + c := fun a b c d e f ↦ by ring
  rw [hrearr, swap_Ioc_hilbertSmoothApply_lineDeriv hA ψ η hR hsupp hη,
    ← integral_add hi_b_c hi_bdry2,
    ← integral_add hi_x1 hi_b2,
    ← integral_add hi_12 hi_x4,
    ← integral_add hi_124 hi_tail,
    ← add_zero (∫ x : ℝ, (∫ y : ℝ,
      (calderonCommutatorKernel A x y - calderonCommutatorKernel A x₀ y) *
        (1 - (η y : ℂ))) * (ψ x : ℂ)),
    ← hconst_zero, ← integral_add hint_rhs hint_const]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
  · have hxQ : x ∈ Metric.ball x₀ R := hsupp hxψ
    have hx_half : |x| < M / 2 := by
      rw [← hhalf]; simpa [mem_ball_zero_iff] using hQ_sub_BN hxQ
    have hxM : x - M ≠ 0 := by linarith [abs_lt.mp hx_half]
    have hxmM : x - (-M) ≠ 0 := by linarith [abs_lt.mp hx_half]
    have hbdry_alg : ((Real.pi⁻¹ *
        ((A M - A 0) * ((x - M)⁻¹ - (0 - M)⁻¹) -
         (A (-M) - A 0) * ((x - (-M))⁻¹ - (0 - (-M))⁻¹))) : ℝ) +
        (Real.pi⁻¹ * ((A (-M) - A x) / (x - (-M)) - (A (-M) - A 0) / (0 - (-M))) -
         Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M))) =
        Real.pi⁻¹ * (A x - A 0) * ((x - M)⁻¹ - (x - (-M))⁻¹) := by
      field_simp [Real.pi_ne_zero, hxM, hxmM, hM_pos.ne']; ring
    have hi_k2_real : IntegrableOn (fun y : ℝ ↦
        Real.pi⁻¹ * ((A x - A 0) / (x - y) ^ 2) * (1 - η y)) (Set.Ioc (-M) M) volume := by
      refine (integrableOn_const (C := Real.pi⁻¹ * |A x - A 0| * (R ^ 2)⁻¹ *
            (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖)) measure_Ioc_lt_top.ne).mono'
        ((((measurable_const.div
            ((continuous_const.sub continuous_id).pow 2).measurable).const_mul Real.pi⁻¹).mul
            (measurable_const.sub
              (η.continuous.comp continuous_id).measurable)).aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      by_cases hy_ball : y ∈ Metric.ball x₀ (2 * R)
      · simp only [hη y hy_ball, sub_self, mul_zero, norm_zero]
        positivity
      · have hxy_ge : R ≤ |x - y| := dist_ge_of_mem_ball_notMem_two_ball hxQ hy_ball
        have hη_bd := abs_one_sub_testFunction_le η y
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (inv_pos.mpr Real.pi_pos), abs_div, abs_pow, div_eq_mul_inv]
        calc Real.pi⁻¹ * (|A x - A 0| * (|x - y| ^ 2)⁻¹) * |1 - η y|
            = Real.pi⁻¹ * |A x - A 0| * (|x - y| ^ 2)⁻¹ * |1 - η y| := by ring
          _ ≤ Real.pi⁻¹ * |A x - A 0| * (R ^ 2)⁻¹ *
                (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖) := by gcongr
    have hclm_k2 := Complex.ofRealCLM.integral_comp_comm hi_k2_real
    simp only [Complex.ofRealCLM_apply] at hclm_k2
    have hdη_c := congrArg Complex.ofRealCLM
      (integral_lineDeriv_div_sub_Ioc (A := A) η hR hM_gt_box hxQ hη hη_sub_BM)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_add] at hdη_c
    rw [← hclm_k2] at hdη_c
    have hbdry_c := congrArg Complex.ofRealCLM hbdry_alg
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_add] at hbdry_c
    have hsum_Ioc : (∫ y in Set.Ioc (-M) M,
        (((Real.pi⁻¹ * ((A 0 - A y) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ))) +
        (∫ y in Set.Ioc (-M) M,
          (((Real.pi⁻¹ * ((A x - A 0) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ))) =
        K_in x := by
      have hi_k1 := integrableOn_sub_kernel_zero_Ioc hA (M := M) hR hxQ hη
      have hi_k2 : IntegrableOn (fun y : ℝ ↦
          (((Real.pi⁻¹ * ((A x - A 0) / (x - y) ^ 2) * (1 - η y) : ℝ) : ℂ)))
          (Set.Ioc (-M) M) volume :=
        Complex.ofRealCLM.integrable_comp hi_k2_real
      dsimp only [K_in]
      rw [← integral_add hi_k1 hi_k2]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
      rw [calderonCommutatorKernel_apply]; push_cast; ring
    have hK_out_eq : (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
        (calderonCommutatorKernel A x y - calderonCommutatorKernel A 0 y) * (1 - (η y : ℂ))) =
        K_out x :=
      setIntegral_congr_set (ae_compl_ball_eq_compl_Ioc M)
    rw [← hK_merge x hxQ hx_half, ← hsum_Ioc, ← hK_out_eq]
    linear_combination (hbdry_c + hdη_c) * (ψ x : ℂ)
  · simp [image_eq_zero_of_notMem_tsupport hxψ]

/-- **David–Journé $T(1) \in \mathrm{BMO}(\mathbb{R})$ Condition**: for every $L$-Lipschitz
profile $A : \mathbb{R} \to \mathbb{R}$, the distributional first Calderón commutator
`calderonCommutatorDistOp A hA` satisfies `MeasureTheory.HasT1InBMO` with kernel
`calderonCommutatorKernel A`, witnessed by `hilbertOfDeriv A hA`. -/
theorem hasT1InBMO_calderonCommutatorDistOp (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    MeasureTheory.HasT1InBMO (calderonCommutatorDistOp A hA) (calderonCommutatorKernel A) :=
  ⟨hilbertOfDeriv A hA, memBMO_hilbertOfDeriv A hA, fun ψ η x₀ R ↦
    hilbertOfDeriv_t1_pairing_eq A hA ψ η x₀ R⟩

end Papers.arxiv_2308_10887

end
