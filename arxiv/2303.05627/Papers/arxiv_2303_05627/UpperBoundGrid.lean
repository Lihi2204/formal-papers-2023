module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_05627.Estimators
public import Papers.arxiv_2303_05627.Hypotheses
public import Papers.arxiv_2303_05627.UpperBoundAsymptotics

import PaperLib.Probability.EmpiricalProcess.MaximalBernsteinBousquet
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Centered Kernel Increments and Discrete Maximal Bernstein Bound for `D_n`

This module implements the discrete-grid stage of Lemma 1 in Seck and Mamane (2023):
centered kernel increments `centeredKernel`, second-moment scaling bounds, and the almost sure
maximal Bernstein bound over regular dyadic grid points `ae_eventually_grid_rateSeq_estDn_le`.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2303_05627

/-! ### 1. Centered Kernel Increments and Second-Moment Bounds -/

/-- Centered wavelet kernel increment
`K(2^{j₀} s, 2^{j₀} u) - E[K(2^{j₀} U, 2^{j₀} u)]` for `U ~ C.measure`. -/
def centeredKernel (d : ℕ) [NeZero d] (φ : ℝ → ℝ) (j₀ : ℕ)
    (C : ProbabilityTheory.MultivariateCopula d) (u s : Fin d → ℝ) : ℝ :=
  tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m) -
    ∫ s', tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s' m) (fun m ↦ (2 : ℝ) ^ j₀ * u m) ∂C.measure

/-- Definitional unfolding of `centeredKernel`. -/
theorem centeredKernel_def (d : ℕ) [NeZero d] (φ : ℝ → ℝ) (j₀ : ℕ)
    (C : ProbabilityTheory.MultivariateCopula d) (u : Fin d → ℝ) :
    centeredKernel d φ j₀ C u = fun s ↦
      tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m) -
        ∫ s', tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s' m)
          (fun m ↦ (2 : ℝ) ^ j₀ * u m) ∂C.measure := (rfl)

/-- Pointwise evaluation of `centeredKernel`. -/
@[simp] theorem centeredKernel_apply (d : ℕ) [NeZero d] (φ : ℝ → ℝ) (j₀ : ℕ)
    (C : ProbabilityTheory.MultivariateCopula d) (u s : Fin d → ℝ) :
    centeredKernel d φ j₀ C u s =
      tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m) -
        ∫ s', tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s' m)
          (fun m ↦ (2 : ℝ) ^ j₀ * u m) ∂C.measure := (rfl)

/-- Measurability of `s ↦ centeredKernel d φ j₀ C u s` under `WaveletH1 φ B`. -/
theorem measurable_centeredKernel {d B : ℕ} [NeZero d] {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    (j₀ : ℕ) (C : ProbabilityTheory.MultivariateCopula d) (u : Fin d → ℝ) :
    Measurable (centeredKernel d φ j₀ C u) := by
  simp_rw [centeredKernel_def]
  refine ((measurable_tensorKernelZ_fst h1 _).comp (measurable_pi_iff.mpr fun m ↦
    measurable_const.mul (measurable_pi_apply m))).sub measurable_const

/-- Uniform pointwise bound `|centeredKernel d φ j₀ C u s| ≤ 2 * M_K ^ d`. -/
theorem abs_centeredKernel_le {d : ℕ} [NeZero d] {φ Φ : ℝ → ℝ} (h2 : WaveletH2 φ Φ) {M_K : ℝ}
    (hMK : ∀ z : ℝ, Φ z ≤ M_K) (j₀ : ℕ) (C : ProbabilityTheory.MultivariateCopula d)
    (u s : Fin d → ℝ) : |centeredKernel d φ j₀ C u s| ≤ 2 * M_K ^ d := by
  obtain ⟨_, hΦ_nn, _, _, _⟩ := (WaveletH2_def φ Φ).mp h2
  have hMK_nn : 0 ≤ M_K := (hΦ_nn 0).trans (hMK 0)
  have hint_abs : |∫ s', tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s' m)
      (fun m ↦ (2 : ℝ) ^ j₀ * u m) ∂C.measure| ≤ M_K ^ d := by
    by_cases hint : Integrable (fun s' ↦ tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s' m)
        (fun m ↦ (2 : ℝ) ^ j₀ * u m)) C.measure
    · calc |∫ s', tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s' m)
              (fun m ↦ (2 : ℝ) ^ j₀ * u m) ∂C.measure|
          ≤ ∫ s', |tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s' m)
              (fun m ↦ (2 : ℝ) ^ j₀ * u m)| ∂C.measure := abs_integral_le_integral_abs
        _ ≤ ∫ _s', M_K ^ d ∂C.measure :=
            integral_mono hint.abs (integrable_const _) fun s' ↦ abs_tensorKernelZ_le h2 hMK _ _
        _ = M_K ^ d := by simp
    · rw [integral_undef hint, abs_zero]; positivity
  rw [centeredKernel_apply]
  calc |tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m) -
        ∫ s', tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s' m)
          (fun m ↦ (2 : ℝ) ^ j₀ * u m) ∂C.measure|
      ≤ |tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)| +
          |∫ s', tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s' m)
            (fun m ↦ (2 : ℝ) ^ j₀ * u m) ∂C.measure| := abs_sub _ _
    _ ≤ M_K ^ d + M_K ^ d := add_le_add (abs_tensorKernelZ_le h2 hMK _ _) hint_abs
    _ = 2 * M_K ^ d := by ring

/-- Mean-zero property `∫ s, centeredKernel d φ j₀ C u s ∂C.measure = 0`. -/
theorem integral_centeredKernel_eq_zero {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ}
    (h1 : WaveletH1 φ B) (j₀ : ℕ) (C : ProbabilityTheory.MultivariateCopula d)
    (u : Fin d → ℝ) : ∫ s, centeredKernel d φ j₀ C u s ∂C.measure = 0 := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨_, _, ⟨M, _, _, _, hΦM, _⟩, _, _⟩ := (WaveletH2_def φ Φ).mp h2
  have hf_int : Integrable (fun s : Fin d → ℝ ↦
      tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)) C.measure :=
    Integrable.of_bound (measurable_rescaled_tensorKernelZ h1 j₀ u).aestronglyMeasurable (M ^ d)
      (Eventually.of_forall fun s ↦ by
        simpa [Real.norm_eq_abs] using abs_tensorKernelZ_le h2 hΦM _ _)
  simp_rw [centeredKernel_apply]
  rw [integral_sub hf_int (integrable_const _)]
  simp

private lemma integrable_rescaled_tensorKernelZ_sq {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    (j₀ : ℕ) (u : Fin d → ℝ) :
    Integrable (fun s : Fin d → ℝ ↦
      (tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)) ^ 2) := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨_, _, ⟨M, _, _, _, hΦM, _⟩, _, _⟩ := (WaveletH2_def φ Φ).mp h2
  let h : ℝ := ((2 : ℝ) ^ j₀)⁻¹
  let Box : Set (Fin d → ℝ) := Set.pi Set.univ fun m ↦
    Set.Icc (u m - (B : ℝ) * h) (u m + (B : ℝ) * h)
  let f : (Fin d → ℝ) → ℝ := fun s ↦
    (tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)) ^ 2
  have hBox_meas : MeasurableSet Box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hBox_lt : volume Box < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hzero_out : ∀ s ∉ Box, f s = 0 := by
    intro s hs
    simp only [Box, Set.mem_univ_pi, Set.mem_Icc, not_forall, not_and] at hs
    obtain ⟨m, hm⟩ := hs
    have hgt : (B : ℝ) * h < |s m - u m| := by
      have hBh : 0 ≤ (B : ℝ) * h := by positivity
      rcases lt_or_ge (s m) (u m - (B : ℝ) * h) with hlt | hle
      · rw [abs_of_neg (by linarith)]; linarith
      · have hgt' : u m + (B : ℝ) * h < s m := lt_of_not_ge (hm hle)
        rw [abs_of_pos (by linarith)]; linarith
    have hgt2 : (B : ℝ) < |(2 : ℝ) ^ j₀ * s m - (2 : ℝ) ^ j₀ * u m| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      have hh : (2 : ℝ) ^ j₀ * h = 1 := mul_inv_cancel₀ (by positivity)
      calc (B : ℝ) = (2 : ℝ) ^ j₀ * ((B : ℝ) * h) := by rw [mul_left_comm, hh, mul_one]
        _ < (2 : ℝ) ^ j₀ * |s m - u m| := mul_lt_mul_of_pos_left hgt (by positivity)
    have hk0 := waveletKernelZ_eq_zero_of_abs_sub_gt h1.support hgt2
    dsimp only [f]
    rw [tensorKernelZ_apply, Finset.prod_eq_zero (Finset.mem_univ m) hk0, zero_pow two_ne_zero]
  have hf_meas : Measurable f := (measurable_rescaled_tensorKernelZ h1 j₀ u).pow_const 2
  have hf_on : IntegrableOn f Box :=
    (integrableOn_const (C := M ^ (2 * d)) (hs := hBox_lt.ne)).mono'
      hf_meas.aestronglyMeasurable.restrict
      (Eventually.of_forall fun s ↦ by
        have hbd := abs_tensorKernelZ_le h2 hΦM (fun m ↦ (2 : ℝ) ^ j₀ * s m)
          (fun m ↦ (2 : ℝ) ^ j₀ * u m)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simpa [f, pow_mul, mul_comm 2 d] using pow_le_pow_left₀ (abs_nonneg _) hbd 2)
  have hind : Box.indicator f = f := by
    ext s; by_cases hs : s ∈ Box <;> simp [hs, hzero_out]
  change Integrable f volume
  rw [← hind]
  exact (integrable_indicator_iff hBox_meas).mpr hf_on

private lemma integral_rescaled_tensorKernelZ_sq {d : ℕ} (φ : ℝ → ℝ) (j₀ : ℕ)
    (u : Fin d → ℝ) :
    ∫ s : Fin d → ℝ,
        (tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)) ^ 2 =
      ((2 : ℝ) ^ (d * j₀))⁻¹ * kernelSqIntegral d φ j₀ u := by
  have hprod :
      ∫ s : Fin d → ℝ,
          (tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)) ^ 2 =
        ∏ m : Fin d,
          ∫ t : ℝ, (waveletKernelZ φ ((2 : ℝ) ^ j₀ * t) ((2 : ℝ) ^ j₀ * u m)) ^ 2 := by
    simp_rw [tensorKernelZ_apply, ← Finset.prod_pow]
    exact MeasureTheory.integral_fin_nat_prod_volume_eq_prod
      (fun m t ↦ (waveletKernelZ φ ((2 : ℝ) ^ j₀ * t) ((2 : ℝ) ^ j₀ * u m)) ^ 2)
  rw [hprod]
  have hterm (m : Fin d) :
      ∫ t : ℝ, (waveletKernelZ φ ((2 : ℝ) ^ j₀ * t) ((2 : ℝ) ^ j₀ * u m)) ^ 2 =
        ((2 : ℝ) ^ j₀)⁻¹ * ∫ x : ℝ, (waveletKernelZ φ x ((2 : ℝ) ^ j₀ * u m)) ^ 2 := by
    rw [MeasureTheory.Measure.integral_comp_mul_left
        (fun x : ℝ ↦ (waveletKernelZ φ x ((2 : ℝ) ^ j₀ * u m)) ^ 2) ((2 : ℝ) ^ j₀),
      smul_eq_mul, abs_of_pos (by positivity)]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow, ← pow_mul, mul_comm j₀ d, kernelSqIntegral_eq_prod]

/-- Second-moment upper bound for `centeredKernel d φ j₀ C u` under `C.measure`:
`∫ s, (centeredKernel d φ j₀ C u s)^2 ∂C.measure ≤ 2^{-(d j₀)} * ‖c‖_∞ * kernelSqIntegral d φ j₀ u`.
-/
theorem integral_centeredKernel_sq_le {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ}
    (h1 : WaveletH1 φ B) {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c)
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    (j₀ : ℕ) (u : Fin d → ℝ) :
    ∫ s, (centeredKernel d φ j₀ C u s) ^ 2 ∂C.measure ≤
      ((2 : ℝ) ^ (d * j₀))⁻¹ * copulaSupNorm d c * kernelSqIntegral d φ j₀ u := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨_, _, ⟨M, _, _, _, hΦM, _⟩, _, _⟩ := (WaveletH2_def φ Φ).mp h2
  let f : (Fin d → ℝ) → ℝ := fun s ↦
    tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)
  let μf : ℝ := ∫ s', f s' ∂C.measure
  have hf_meas : Measurable f := measurable_rescaled_tensorKernelZ h1 j₀ u
  have hf_int : Integrable f C.measure :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (M ^ d)
      (Eventually.of_forall fun s ↦ by
        simpa [Real.norm_eq_abs, f] using abs_tensorKernelZ_le h2 hΦM _ _)
  have hf_sq_int : Integrable (fun s ↦ f s ^ 2) C.measure :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (M ^ (2 * d))
      (Eventually.of_forall fun s ↦ by
        have hbd := abs_tensorKernelZ_le h2 hΦM (fun m ↦ (2 : ℝ) ^ j₀ * s m)
          (fun m ↦ (2 : ℝ) ^ j₀ * u m)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simpa [f, pow_mul, mul_comm 2 d] using pow_le_pow_left₀ (abs_nonneg _) hbd 2)
  have hvar_le : ∫ s, (centeredKernel d φ j₀ C u s) ^ 2 ∂C.measure ≤ ∫ s, f s ^ 2 ∂C.measure := by
    have heq : ∫ s, (f s - μf) ^ 2 ∂C.measure = ∫ s, f s ^ 2 ∂C.measure - μf ^ 2 := by
      have hsub_int : Integrable (fun s ↦ 2 * μf * f s - μf ^ 2) C.measure :=
        (hf_int.const_mul (2 * μf)).sub (integrable_const _)
      calc ∫ s, (f s - μf) ^ 2 ∂C.measure
          = ∫ s, f s ^ 2 - (2 * μf * f s - μf ^ 2) ∂C.measure := by
            congr 1; ext s; ring
        _ = (∫ s, f s ^ 2 ∂C.measure) - ∫ s, (2 * μf * f s - μf ^ 2) ∂C.measure :=
            integral_sub hf_sq_int hsub_int
        _ = (∫ s, f s ^ 2 ∂C.measure) -
              ((∫ s, 2 * μf * f s ∂C.measure) - ∫ _s, μf ^ 2 ∂C.measure) := by
            rw [integral_sub (hf_int.const_mul _) (integrable_const _)]
        _ = (∫ s, f s ^ 2 ∂C.measure) - μf ^ 2 := by
            rw [integral_const_mul, integral_const]; simp [μf]; ring
    simp_rw [centeredKernel_apply]
    change ∫ s, (f s - μf) ^ 2 ∂C.measure ≤ _
    rw [heq]; linarith [sq_nonneg μf]
  have hvol_int : Integrable (fun s ↦ copulaSupNorm d c * f s ^ 2) :=
    (integrable_rescaled_tensorKernelZ_sq h1 j₀ u).const_mul (copulaSupNorm d c)
  have hc_int_le : ∫ s, f s ^ 2 ∂C.measure ≤
      copulaSupNorm d c * ∫ s, f s ^ 2 := by
    rw [hc_dens.integral_eq]
    calc ∫ s in unitOpenCube d, f s ^ 2 * c s
        ≤ ∫ s in unitOpenCube d, copulaSupNorm d c * f s ^ 2 := by
          refine setIntegral_mono_on (hc_dens.integrable_mul hf_sq_int) hvol_int.integrableOn
            (measurableSet_unitOpenCube d) fun s hs ↦ ?_
          have hcs : c s ≤ copulaSupNorm d c :=
            (abs_of_nonneg (hc_dens.nonneg s)).symm.trans_le (le_copulaSupNorm hc_bdd hs)
          simpa only [mul_comm (copulaSupNorm d c)] using
            mul_le_mul_of_nonneg_left hcs (sq_nonneg (f s))
      _ ≤ ∫ s, copulaSupNorm d c * f s ^ 2 :=
          setIntegral_le_integral hvol_int (Eventually.of_forall fun s ↦
            mul_nonneg (copulaSupNorm_nonneg d c) (sq_nonneg (f s)))
      _ = copulaSupNorm d c * ∫ s, f s ^ 2 := integral_const_mul _ _
  calc ∫ s, (centeredKernel d φ j₀ C u s) ^ 2 ∂C.measure
      ≤ ∫ s, f s ^ 2 ∂C.measure := hvar_le
    _ ≤ copulaSupNorm d c * ∫ s, f s ^ 2 := hc_int_le
    _ = ((2 : ℝ) ^ (d * j₀))⁻¹ * copulaSupNorm d c * kernelSqIntegral d φ j₀ u := by
        rw [integral_rescaled_tensorKernelZ_sq]; ring

/-- Representation of `estDn` as a scaled sum of `centeredKernel` increments. -/
theorem estDn_eq_sum_centeredKernel {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ}
    (h1 : WaveletH1 φ B) {C : ProbabilityTheory.MultivariateCopula d}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure)
    (j₀ n : ℕ) (ω : Ω) (u : Fin d → ℝ) :
    estDn μ d φ j₀ n F X ω u = ((2 : ℝ) ^ (d * j₀) / (n : ℝ)) *
      ∑ i ∈ Finset.range n, centeredKernel d φ j₀ C u (fun m ↦ F m (X i ω m)) := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨_, _, ⟨M, _, _, _, hΦM, _⟩, _, _⟩ := (WaveletH2_def φ Φ).mp h2
  let f : (Fin d → ℝ) → ℝ := fun s ↦
    tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)
  have hf_meas : Measurable f := measurable_rescaled_tensorKernelZ h1 j₀ u
  have hU_meas (i : ℕ) : Measurable (fun ω' m ↦ F m (X i ω' m)) :=
    measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp ((measurable_pi_apply m).comp (hX_meas i))
  have hf_int (i : ℕ) : Integrable (fun ω' ↦ f (fun m ↦ F m (X i ω' m))) μ :=
    Integrable.of_bound (hf_meas.comp (hU_meas i)).aestronglyMeasurable (M ^ d)
      (Eventually.of_forall fun ω' ↦ by
        simpa [Real.norm_eq_abs, f] using abs_tensorKernelZ_le h2 hΦM _ _)
  have hint_eq (i : ℕ) : ∫ ω', f (fun m ↦ F m (X i ω' m)) ∂μ = ∫ s, f s ∂C.measure := by
    rw [← hU_law i, integral_map (hU_meas i).aemeasurable hf_meas.aestronglyMeasurable]
  have htilde (ω' : Ω) : tildeEstimatorZ d φ j₀ n F (fun i ↦ X i ω') u =
      ((n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j₀)) * ∑ i : Fin n, f (fun m ↦ F m (X i ω' m)) := by
    rw [tildeEstimatorZ_apply]; simp_rw [tensorKernelZRescaled_eq, ← Finset.mul_sum]
    change (n : ℝ)⁻¹ * ((2 : ℝ) ^ (d * j₀) * ∑ i : Fin n, f _) = _; ring
  rw [estDn_apply]; simp_rw [htilde]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun (i : Fin n) _ ↦ hf_int i]
  simp_rw [hint_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    centeredKernel_apply]
  change ((n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j₀)) * ∑ i : Fin n, f _ -
      ((n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j₀)) * ((n : ℝ) * ∫ s', f s' ∂C.measure) =
    ((2 : ℝ) ^ (d * j₀) / (n : ℝ)) *
      ∑ i ∈ Finset.range n, (f (fun m ↦ F m (X i ω m)) - ∫ s', f s' ∂C.measure)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ f (fun m ↦ F m (X i ω m)))]
  ring

/-! ### 4. Almost-Sure Discrete Grid Upper Bound via Maximal Bernstein -/

/-- Almost-sure maximal Bernstein upper bound for `rateSeq d j n * |D_n(u_p)| / √[K²](u_p)` over
regular spatial grid points `gridPoint _ p` along dyadic blocks `Icc n_{k-1} n_k`. -/
theorem ae_eventually_grid_rateSeq_estDn_le
    {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B) (h3 : WaveletH3 φ)
    {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c)
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure)
    {lam η : ℝ} (hlam : 1 < lam) (hη0 : 0 < η) (hη1 : η < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop,
      ∀ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1))) (j (dyadicBlock lam k)),
      ∀ p : Fin d → Fin (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)),
      ∀ n ∈ Finset.Icc (dyadicBlock lam (k - 1)) (dyadicBlock lam k), j n = j₀ →
        rateSeq d j n * (|estDn μ d φ (j n) n F X ω
            (gridPoint (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)) p)| /
          Real.sqrt (kernelSqIntegral d φ (j n)
            (gridPoint (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)) p))) ≤
          Real.sqrt (lam * (1 + η) * copulaSupNorm d c) := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨_, _, ⟨M_K, _, hMK_nn, _, hΦM, _⟩, _, _⟩ := (WaveletH2_def φ Φ).mp h2
  obtain ⟨D₁, _, hD₁_pos, _, hK_bd⟩ := kernelSqIntegral_bounds h2 h3
  have hc_ge1 : 1 ≤ copulaSupNorm d c := one_le_copulaSupNorm hc_dens hc_bdd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let J : ℝ := 2 * M_K ^ d
  have hJ_nn : 0 ≤ J := by positivity
  let δ_b : ℝ := D₁ * (η ^ 2 / 64) / ((J ^ 2 / 9) * (2 * (1 + η / 2) * (d : ℝ) * Real.log 2) + 1)
  have hδ_b_pos : 0 < δ_b := by positivity
  have h_ev_all : ∀ᶠ k : ℕ in atTop,
      1 ≤ k ∧ 1 ≤ j (dyadicBlock lam (k - 1)) ∧
      (dyadicBlock lam k : ℝ) / (dyadicBlock lam (k - 1) : ℝ) ≤ lam * (1 + η / 4) ∧
      (j (dyadicBlock lam k) : ℝ) * (2 : ℝ) ^ (d * j (dyadicBlock lam k)) /
        (dyadicBlock lam k : ℝ) ≤ δ_b :=
    (eventually_ge_atTop 1).and (((hj.tendsto_j_dyadicBlock_pred hlam).eventually
      (eventually_ge_atTop 1)).and ((eventually_dyadicBlock_div_le hlam (by positivity :
        0 < η / 4)).and (hj.eventually_j_mul_two_pow_div_le hlam hδ_b_pos)))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp h_ev_all
  let Mgrid (j₀ : ℕ) : ℕ := Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)
  let V (k j₀ : ℕ) (p : Fin d → Fin (Mgrid j₀)) : ℝ :=
    (dyadicBlock lam k : ℝ) * ((2 : ℝ) ^ (d * j₀))⁻¹ * copulaSupNorm d c *
      kernelSqIntegral d φ j₀ (gridPoint (Mgrid j₀) p)
  let thr (k j₀ : ℕ) (p : Fin d → Fin (Mgrid j₀)) : ℝ :=
    Real.sqrt (2 * (1 + η / 2) * (d : ℝ) * (j₀ : ℝ) * Real.log 2 * V k j₀ p)
  let badPt (k j₀ : ℕ) (p : Fin d → Fin (Mgrid j₀)) : Set Ω :=
    {ω | ∃ n ≤ dyadicBlock lam k, thr k j₀ p <
      |∑ i ∈ Finset.range n,
        centeredKernel d φ j₀ C (gridPoint (Mgrid j₀) p) (fun m' ↦ F m' (X i ω m'))|}
  let E (k : ℕ) : Set Ω :=
    if K₀ ≤ k then
      ⋃ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1))) (j (dyadicBlock lam k)),
        ⋃ p : Fin d → Fin (Mgrid j₀), badPt k j₀ p
    else ∅
  have hU_meas (i : ℕ) : Measurable (fun ω m' ↦ F m' (X i ω m')) :=
    measurable_pi_iff.mpr fun m' ↦ (hF_meas m').comp ((measurable_pi_apply m').comp (hX_meas i))
  have hU_indep : ProbabilityTheory.iIndepFun (fun i ω m' ↦ F m' (X i ω m')) μ :=
    hX_indep.comp (fun _ x m' ↦ F m' (x m')) fun _ ↦
      measurable_pi_iff.mpr fun m' ↦ (hF_meas m').comp (measurable_pi_apply m')
  have hE_bound (k : ℕ) : μ.real (E k) ≤
      (2 * ((m : ℝ) + 1) ^ d) * (((j (dyadicBlock lam k) : ℝ) + 1) *
        (2 : ℝ) ^ (-((η / 4) * (d : ℝ)) * (j (dyadicBlock lam (k - 1)) : ℝ))) := by
    by_cases hk : K₀ ≤ k
    · obtain ⟨hk1, hj1, hdiv, hrat⟩ := hK₀ k hk
      have hnk_pos : (0 : ℝ) < (dyadicBlock lam k : ℝ) :=
        Nat.cast_pos.mpr (dyadicBlock_pos hlam.le k)
      have hbad_pt (j₀ : ℕ) (hj₀ : j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1)))
          (j (dyadicBlock lam k))) (p : Fin d → Fin (Mgrid j₀)) :
          μ.real (badPt k j₀ p) ≤ 2 * (2 : ℝ) ^ (-(1 + η / 4) * (d : ℝ) * (j₀ : ℝ)) := by
        rw [Finset.mem_Icc] at hj₀
        have hj₀_pos : 1 ≤ j₀ := hj1.trans hj₀.1
        have hj₀_r : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast hj₀_pos
        have hV_pos : 0 < V k j₀ p := by
          have hk1 := (hK_bd j₀ (gridPoint (Mgrid j₀) p)).1
          dsimp only [V]
          exact mul_pos (mul_pos (mul_pos hnk_pos (by positivity)) (by linarith))
            (lt_of_lt_of_le hD₁_pos hk1)
        have hZ_indep : ProbabilityTheory.iIndepFun
            (fun i ω ↦ centeredKernel d φ j₀ C (gridPoint (Mgrid j₀) p)
              (fun m' ↦ F m' (X i ω m'))) μ :=
          hU_indep.comp (fun _ ↦ centeredKernel d φ j₀ C (gridPoint (Mgrid j₀) p))
            fun _ ↦ measurable_centeredKernel h1 j₀ C _
        have hZ_meas : ∀ i < dyadicBlock lam k, Measurable (fun ω ↦
            centeredKernel d φ j₀ C (gridPoint (Mgrid j₀) p) (fun m' ↦ F m' (X i ω m'))) :=
          fun i _ ↦ (measurable_centeredKernel h1 j₀ C _).comp (hU_meas i)
        have hZ_mean : ∀ i < dyadicBlock lam k, ∫ ω, centeredKernel d φ j₀ C
            (gridPoint (Mgrid j₀) p) (fun m' ↦ F m' (X i ω m')) ∂μ = 0 := fun i _ ↦ by
          rw [← integral_map (hU_meas i).aemeasurable
              (measurable_centeredKernel h1 j₀ C _).aestronglyMeasurable, hU_law i]
          exact integral_centeredKernel_eq_zero h1 j₀ C _
        have hZ_bd : ∀ i < dyadicBlock lam k, ∀ᵐ ω ∂μ,
            |centeredKernel d φ j₀ C (gridPoint (Mgrid j₀) p) (fun m' ↦ F m' (X i ω m'))| ≤ J :=
          fun _ _ ↦ Eventually.of_forall fun _ ↦ abs_centeredKernel_le h2 hΦM j₀ C _ _
        have hZ_var : ∑ i ∈ Finset.range (dyadicBlock lam k), ∫ ω, (centeredKernel d φ j₀ C
            (gridPoint (Mgrid j₀) p) (fun m' ↦ F m' (X i ω m'))) ^ 2 ∂μ ≤ V k j₀ p := by
          have hterm (i : ℕ) : ∫ ω, (centeredKernel d φ j₀ C (gridPoint (Mgrid j₀) p)
              (fun m' ↦ F m' (X i ω m'))) ^ 2 ∂μ ≤ ((2 : ℝ) ^ (d * j₀))⁻¹ *
                copulaSupNorm d c * kernelSqIntegral d φ j₀ (gridPoint (Mgrid j₀) p) := by
            rw [← integral_map (hU_meas i).aemeasurable
                ((measurable_centeredKernel h1 j₀ C _).pow_const 2).aestronglyMeasurable, hU_law i]
            exact integral_centeredKernel_sq_le h1 hc_dens hc_bdd j₀ _
          exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, V]; ring)
        have hbern := hZ_indep.measureReal_exists_le_abs_sum_range_gt_le_bernstein
          hZ_meas hZ_mean hJ_nn hV_pos (e := thr k j₀ p) (Real.sqrt_nonneg _) hZ_bd hZ_var
        have hJe_le : J * thr k j₀ p / 3 ≤ (η / 8) * V k j₀ p := by
          have hpow_le : (j₀ : ℝ) * (2 : ℝ) ^ (d * j₀) ≤
              (j (dyadicBlock lam k) : ℝ) * (2 : ℝ) ^ (d * j (dyadicBlock lam k)) :=
            mul_le_mul (Nat.cast_le.mpr hj₀.2)
              (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d hj₀.2))
              (by positivity) (by positivity)
          have hrat_j₀ : (j₀ : ℝ) * (2 : ℝ) ^ (d * j₀) / (dyadicBlock lam k : ℝ) ≤ δ_b :=
            (div_le_div_of_nonneg_right hpow_le hnk_pos.le).trans hrat
          have hV_ge : D₁ * ((dyadicBlock lam k : ℝ) * ((2 : ℝ) ^ (d * j₀))⁻¹) ≤ V k j₀ p := by
            have h1k := (hK_bd j₀ (gridPoint (Mgrid j₀) p)).1
            dsimp only [V]
            calc D₁ * ((dyadicBlock lam k : ℝ) * ((2 : ℝ) ^ (d * j₀))⁻¹)
                ≤ kernelSqIntegral d φ j₀ (gridPoint (Mgrid j₀) p) *
                    ((dyadicBlock lam k : ℝ) * ((2 : ℝ) ^ (d * j₀))⁻¹) :=
                  mul_le_mul_of_nonneg_right h1k (by positivity)
              _ ≤ copulaSupNorm d c * kernelSqIntegral d φ j₀ (gridPoint (Mgrid j₀) p) *
                    ((dyadicBlock lam k : ℝ) * ((2 : ℝ) ^ (d * j₀))⁻¹) := by
                  nlinarith [(hK_bd j₀ (gridPoint (Mgrid j₀) p)).1, hD₁_pos,
                    show (0 : ℝ) ≤ (dyadicBlock lam k : ℝ) * ((2 : ℝ) ^ (d * j₀))⁻¹ by positivity]
              _ = (dyadicBlock lam k : ℝ) * ((2 : ℝ) ^ (d * j₀))⁻¹ * copulaSupNorm d c *
                    kernelSqIntegral d φ j₀ (gridPoint (Mgrid j₀) p) := by ring
          have hsq : (J * thr k j₀ p / 3) ^ 2 ≤ ((η / 8) * V k j₀ p) ^ 2 := by
            rw [mul_pow, div_pow, mul_pow,
              Real.sq_sqrt (by dsimp only [V]; positivity)]
            have hcoef : (J ^ 2 / 9) * (2 * (1 + η / 2) * (d : ℝ) * Real.log 2) * (j₀ : ℝ) ≤
                (η ^ 2 / 64) * V k j₀ p := by
              have hc_pos : 0 < (J ^ 2 / 9) * (2 * (1 + η / 2) * (d : ℝ) * Real.log 2) + 1 := by
                positivity
              have hdiv_b := (div_le_iff₀ hnk_pos).mp hrat_j₀
              have hmul_j : ((J ^ 2 / 9) * (2 * (1 + η / 2) * (d : ℝ) * Real.log 2) + 1) *
                  ((j₀ : ℝ) * (2 : ℝ) ^ (d * j₀)) ≤
                  D₁ * (η ^ 2 / 64) * (dyadicBlock lam k : ℝ) := by
                calc ((J ^ 2 / 9) * (2 * (1 + η / 2) * (d : ℝ) * Real.log 2) + 1) *
                      ((j₀ : ℝ) * (2 : ℝ) ^ (d * j₀))
                    ≤ ((J ^ 2 / 9) * (2 * (1 + η / 2) * (d : ℝ) * Real.log 2) + 1) *
                        (δ_b * (dyadicBlock lam k : ℝ)) :=
                      mul_le_mul_of_nonneg_left hdiv_b hc_pos.le
                  _ = D₁ * (η ^ 2 / 64) * (dyadicBlock lam k : ℝ) := by
                      dsimp only [δ_b]; field_simp
              have hmul_inv : ((J ^ 2 / 9) * (2 * (1 + η / 2) * (d : ℝ) * Real.log 2) + 1) *
                  (j₀ : ℝ) ≤ D₁ * (η ^ 2 / 64) *
                    ((dyadicBlock lam k : ℝ) * ((2 : ℝ) ^ (d * j₀))⁻¹) := by
                have h2p : (0 : ℝ) < (2 : ℝ) ^ (d * j₀) := by positivity
                rw [show D₁ * (η ^ 2 / 64) * ((dyadicBlock lam k : ℝ) * ((2 : ℝ) ^ (d * j₀))⁻¹) =
                    (D₁ * (η ^ 2 / 64) * (dyadicBlock lam k : ℝ)) * ((2 : ℝ) ^ (d * j₀))⁻¹ by
                    ring,
                  le_mul_inv_iff₀ h2p]
                linarith
              calc (J ^ 2 / 9) * (2 * (1 + η / 2) * (d : ℝ) * Real.log 2) * (j₀ : ℝ)
                  ≤ ((J ^ 2 / 9) * (2 * (1 + η / 2) * (d : ℝ) * Real.log 2) + 1) * (j₀ : ℝ) := by
                    nlinarith [hj₀_r]
                _ ≤ (η ^ 2 / 64) * (D₁ * ((dyadicBlock lam k : ℝ) *
                      ((2 : ℝ) ^ (d * j₀))⁻¹)) := by linarith
                _ ≤ (η ^ 2 / 64) * V k j₀ p := mul_le_mul_of_nonneg_left hV_ge (by positivity)
            calc J ^ 2 * (2 * (1 + η / 2) * (d : ℝ) * (j₀ : ℝ) * Real.log 2 * V k j₀ p) / 3 ^ 2
                = ((J ^ 2 / 9) * (2 * (1 + η / 2) * (d : ℝ) * Real.log 2) * (j₀ : ℝ)) *
                    V k j₀ p := by ring
              _ ≤ ((η ^ 2 / 64) * V k j₀ p) * V k j₀ p :=
                  mul_le_mul_of_nonneg_right hcoef hV_pos.le
              _ = (η / 8) ^ 2 * V k j₀ p ^ 2 := by ring
          exact (Real.sqrt_sq (by positivity)).symm.trans_le
            ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
        have hexp_ge : (1 + η / 4) * (d : ℝ) * (j₀ : ℝ) * Real.log 2 ≤
            (thr k j₀ p) ^ 2 / (2 * (V k j₀ p + J * thr k j₀ p / 3)) := by
          rw [Real.sq_sqrt (by positivity)]
          have hden_le : 2 * (V k j₀ p + J * thr k j₀ p / 3) ≤ 2 * (1 + η / 8) * V k j₀ p := by
            linarith
          have hden_pos : 0 < 2 * (V k j₀ p + J * thr k j₀ p / 3) := by positivity
          have hratio : 1 + η / 4 ≤ (1 + η / 2) / (1 + η / 8) := by
            rw [le_div_iff₀ (by linarith)]
            nlinarith
          calc (1 + η / 4) * (d : ℝ) * (j₀ : ℝ) * Real.log 2
              ≤ ((1 + η / 2) / (1 + η / 8)) * ((d : ℝ) * (j₀ : ℝ) * Real.log 2) := by
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hratio
                  (by positivity : 0 ≤ (d : ℝ) * (j₀ : ℝ) * Real.log 2)
            _ = (2 * (1 + η / 2) * (d : ℝ) * (j₀ : ℝ) * Real.log 2 * V k j₀ p) /
                  (2 * (1 + η / 8) * V k j₀ p) := by
                have hne : (1 + η / 8 : ℝ) ≠ 0 := by linarith
                field_simp
            _ ≤ (2 * (1 + η / 2) * (d : ℝ) * (j₀ : ℝ) * Real.log 2 * V k j₀ p) /
                  (2 * (V k j₀ p + J * thr k j₀ p / 3)) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        refine hbern.trans ?_
        rw [show (2 : ℝ) ^ (-(1 + η / 4) * (d : ℝ) * (j₀ : ℝ)) =
            Real.exp (-((1 + η / 4) * (d : ℝ) * (j₀ : ℝ) * Real.log 2)) by
          rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
        rw [neg_div]; exact neg_le_neg hexp_ge
      have hcard_p (j₀ : ℕ) : (Fintype.card (Fin d → Fin (Mgrid j₀)) : ℝ) ≤
          ((m : ℝ) + 1) ^ d * (2 : ℝ) ^ (d * j₀) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
        have hM_le : (Mgrid j₀ : ℝ) ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ j₀ := by
          have hlt := Nat.ceil_lt_add_one (show 0 ≤ (m : ℝ) * (2 : ℝ) ^ j₀ by positivity)
          have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ j₀ := one_le_pow₀ (by norm_num)
          dsimp only [Mgrid]; linarith
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le d).trans_eq ?_
        rw [mul_pow, ← pow_mul, mul_comm j₀ d]
      have hE_eq : E k = ⋃ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1)))
          (j (dyadicBlock lam k)), ⋃ p : Fin d → Fin (Mgrid j₀), badPt k j₀ p :=
        ite_eq_left_iff.mpr fun hnot ↦ (hnot hk).elim
      rw [hE_eq]
      calc μ.real (⋃ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1)))
              (j (dyadicBlock lam k)), ⋃ p : Fin d → Fin (Mgrid j₀), badPt k j₀ p)
          ≤ ∑ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1))) (j (dyadicBlock lam k)),
              μ.real (⋃ p : Fin d → Fin (Mgrid j₀), badPt k j₀ p) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1))) (j (dyadicBlock lam k)),
              ∑ p : Fin d → Fin (Mgrid j₀), μ.real (badPt k j₀ p) :=
            Finset.sum_le_sum fun j₀ _ ↦ measureReal_iUnion_fintype_le _
        _ ≤ ∑ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1))) (j (dyadicBlock lam k)),
              (2 * ((m : ℝ) + 1) ^ d) *
                (2 : ℝ) ^ (-((η / 4) * (d : ℝ)) * (j (dyadicBlock lam (k - 1)) : ℝ)) := by
            refine Finset.sum_le_sum fun j₀ hj₀ ↦ ?_
            have hsum_p : ∑ p : Fin d → Fin (Mgrid j₀), μ.real (badPt k j₀ p) ≤
                (Fintype.card (Fin d → Fin (Mgrid j₀)) : ℝ) *
                  (2 * (2 : ℝ) ^ (-(1 + η / 4) * (d : ℝ) * (j₀ : ℝ))) :=
              (Finset.sum_le_sum fun p _ ↦ hbad_pt j₀ hj₀ p).trans_eq (by simp)
            refine hsum_p.trans ?_
            have hpow_comb : (2 : ℝ) ^ (d * j₀) * (2 : ℝ) ^ (-(1 + η / 4) * (d : ℝ) * (j₀ : ℝ)) =
                (2 : ℝ) ^ (-((η / 4) * (d : ℝ)) * (j₀ : ℝ)) := by
              rw [← Real.rpow_natCast (2 : ℝ) (d * j₀),
                ← Real.rpow_add zero_lt_two, Nat.cast_mul]
              congr 1; ring
            have hpow_mono : (2 : ℝ) ^ (-((η / 4) * (d : ℝ)) * (j₀ : ℝ)) ≤
                (2 : ℝ) ^ (-((η / 4) * (d : ℝ)) * (j (dyadicBlock lam (k - 1)) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have hle : (j (dyadicBlock lam (k - 1)) : ℝ) ≤ (j₀ : ℝ) :=
                  Nat.cast_le.mpr (Finset.mem_Icc.mp hj₀).1
                have hcoef : 0 ≤ (η / 4) * (d : ℝ) := by positivity
                nlinarith)
            calc (Fintype.card (Fin d → Fin (Mgrid j₀)) : ℝ) *
                    (2 * (2 : ℝ) ^ (-(1 + η / 4) * (d : ℝ) * (j₀ : ℝ)))
                ≤ (((m : ℝ) + 1) ^ d * (2 : ℝ) ^ (d * j₀)) *
                    (2 * (2 : ℝ) ^ (-(1 + η / 4) * (d : ℝ) * (j₀ : ℝ))) :=
                  mul_le_mul_of_nonneg_right (hcard_p j₀) (by positivity)
              _ = (2 * ((m : ℝ) + 1) ^ d) *
                    ((2 : ℝ) ^ (d * j₀) * (2 : ℝ) ^ (-(1 + η / 4) * (d : ℝ) * (j₀ : ℝ))) := by
                  ring
              _ = (2 * ((m : ℝ) + 1) ^ d) * (2 : ℝ) ^ (-((η / 4) * (d : ℝ)) * (j₀ : ℝ)) := by
                  rw [hpow_comb]
              _ ≤ (2 * ((m : ℝ) + 1) ^ d) *
                    (2 : ℝ) ^ (-((η / 4) * (d : ℝ)) * (j (dyadicBlock lam (k - 1)) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hpow_mono (by positivity)
        _ ≤ (2 * ((m : ℝ) + 1) ^ d) * (((j (dyadicBlock lam k) : ℝ) + 1) *
              (2 : ℝ) ^ (-((η / 4) * (d : ℝ)) * (j (dyadicBlock lam (k - 1)) : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            have hcard_j : (((j (dyadicBlock lam k) + 1 -
                j (dyadicBlock lam (k - 1))) : ℕ) : ℝ) ≤
                (j (dyadicBlock lam k) : ℝ) + 1 := by
              exact_mod_cast Nat.sub_le (j (dyadicBlock lam k) + 1) _
            have hle := mul_le_mul_of_nonneg_right hcard_j (show 0 ≤ (2 * ((m : ℝ) + 1) ^ d) *
                (2 : ℝ) ^ (-((η / 4) * (d : ℝ)) * (j (dyadicBlock lam (k - 1)) : ℝ)) by
              positivity)
            linarith
    · rw [show E k = ∅ from ite_eq_right_iff.mpr fun hle ↦ (hk hle).elim, measureReal_empty]
      positivity
  have hE_sum : Summable (fun k : ℕ ↦ μ.real (E k)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hE_bound
      ((hj.summable_j_mul_two_pow_neg hlam (by positivity : 0 < (η / 4) * (d : ℝ))).mul_left _)
  have hBC : ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ω ∉ E k :=
    ae_eventually_notMem
      ((ProbabilityTheory.tsum_measure_ne_top_iff_summable_measureReal E).mpr hE_sum)
  filter_upwards [hBC] with ω hω
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨max K₀ K₁, fun k hk j₀ hj₀ p n hn hjn ↦ ?_⟩
  obtain ⟨hk1, hj1, hdiv, _⟩ := hK₀ k ((le_max_left K₀ K₁).trans hk)
  have hωk : ω ∉ E k := hK₁ k ((le_max_right K₀ K₁).trans hk)
  rw [show E k = ⋃ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1))) (j (dyadicBlock lam k)),
      ⋃ p : Fin d → Fin (Mgrid j₀), badPt k j₀ p from
    ite_eq_left_iff.mpr fun hnot ↦ (hnot ((le_max_left K₀ K₁).trans hk)).elim] at hωk
  simp only [mem_iUnion, not_exists] at hωk
  have hn_le_nk : n ≤ dyadicBlock lam k := (Finset.mem_Icc.mp hn).2
  have hsum_le : |∑ i ∈ Finset.range n, centeredKernel d φ j₀ C (gridPoint (Mgrid j₀) p)
      (fun m' ↦ F m' (X i ω m'))| ≤ thr k j₀ p :=
    not_lt.mp fun hgt ↦ hωk j₀ hj₀ p ⟨n, hn_le_nk, hgt⟩
  have hj₀_pos : 1 ≤ j₀ := hj1.trans (Finset.mem_Icc.mp hj₀).1
  have hn_pos_nat : 1 ≤ n :=
    (Nat.succ_le_of_lt (dyadicBlock_pos hlam.le (k - 1))).trans (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hnkm1_pos : (0 : ℝ) < (dyadicBlock lam (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (dyadicBlock_pos hlam.le (k - 1))
  have hnk_pos : (0 : ℝ) < (dyadicBlock lam k : ℝ) :=
    Nat.cast_pos.mpr (dyadicBlock_pos hlam.le k)
  have hj₀_r : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast hj₀_pos
  have hK_pos : 0 < kernelSqIntegral d φ j₀ (gridPoint (Mgrid j₀) p) :=
    lt_of_lt_of_le hD₁_pos (hK_bd j₀ _).1
  have hnk_div : (dyadicBlock lam k : ℝ) / (n : ℝ) ≤ lam * (1 + η / 4) :=
    (div_le_div_of_nonneg_left hnk_pos.le hnkm1_pos
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)).trans hdiv
  have hprod_eta : (1 + η / 4) * (1 + η / 2) ≤ 1 + η := by nlinarith
  change rateSeq d j n * (|estDn μ d φ (j n) n F X ω (gridPoint (Mgrid j₀) p)| /
    Real.sqrt (kernelSqIntegral d φ (j n) (gridPoint (Mgrid j₀) p))) ≤ _
  have hest_eq : |estDn μ d φ (j n) n F X ω (gridPoint (Mgrid j₀) p)| =
      ((2 : ℝ) ^ (d * j₀) / (n : ℝ)) *
        |∑ i ∈ Finset.range n, centeredKernel d φ j₀ C (gridPoint (Mgrid j₀) p)
          (fun m' ↦ F m' (X i ω m'))| := by
    rw [hjn, estDn_eq_sum_centeredKernel h1 hX_meas hF_meas hU_law j₀ n ω _, abs_mul,
      abs_of_nonneg (by positivity)]
  rw [hest_eq, hjn]
  have hrate_eq : rateSeq d j n * (((2 : ℝ) ^ (d * j₀) / (n : ℝ)) /
      Real.sqrt (kernelSqIntegral d φ j₀ (gridPoint (Mgrid j₀) p))) =
      Real.sqrt (copulaSupNorm d c * ((dyadicBlock lam k : ℝ) / (n : ℝ))) /
        Real.sqrt (2 * (d : ℝ) * (j₀ : ℝ) * Real.log 2 * V k j₀ p) := by
    rw [rateSeq_apply, hjn]
    have hpre : (2 : ℝ) ^ (d * j₀) / (n : ℝ) = Real.sqrt (((2 : ℝ) ^ (d * j₀) / (n : ℝ)) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm
    rw [hpre, ← Real.sqrt_div (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_div (by positivity)]
    congr 1; dsimp only [V]
    have h2p : (2 : ℝ) ^ (d * j₀) ≠ 0 := by positivity
    have hcp : copulaSupNorm d c ≠ 0 := by linarith
    field_simp [hn_pos.ne', hnk_pos.ne', hd_pos.ne', hj₀_r.ne', hlog2_pos.ne', hK_pos.ne',
      h2p, hcp]
  calc rateSeq d j n * (((2 : ℝ) ^ (d * j₀) / (n : ℝ)) *
        |∑ i ∈ Finset.range n, centeredKernel d φ j₀ C (gridPoint (Mgrid j₀) p)
          (fun m' ↦ F m' (X i ω m'))| /
        Real.sqrt (kernelSqIntegral d φ j₀ (gridPoint (Mgrid j₀) p)))
      = (rateSeq d j n * (((2 : ℝ) ^ (d * j₀) / (n : ℝ)) /
          Real.sqrt (kernelSqIntegral d φ j₀ (gridPoint (Mgrid j₀) p)))) *
          |∑ i ∈ Finset.range n, centeredKernel d φ j₀ C (gridPoint (Mgrid j₀) p)
            (fun m' ↦ F m' (X i ω m'))| := by ring
    _ ≤ (Real.sqrt (copulaSupNorm d c * ((dyadicBlock lam k : ℝ) / (n : ℝ))) /
          Real.sqrt (2 * (d : ℝ) * (j₀ : ℝ) * Real.log 2 * V k j₀ p)) * thr k j₀ p := by
        rw [hrate_eq]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = Real.sqrt (copulaSupNorm d c * ((dyadicBlock lam k : ℝ) / (n : ℝ))) *
          Real.sqrt (1 + η / 2) := by
        dsimp only [thr]
        have hden_pos : 0 < Real.sqrt (2 * (d : ℝ) * (j₀ : ℝ) * Real.log 2 * V k j₀ p) := by
          rw [Real.sqrt_pos]; dsimp only [V]; positivity
        rw [show 2 * (1 + η / 2) * (d : ℝ) * (j₀ : ℝ) * Real.log 2 * V k j₀ p =
            (1 + η / 2) * (2 * (d : ℝ) * (j₀ : ℝ) * Real.log 2 * V k j₀ p) by ring,
          Real.sqrt_mul (show 0 ≤ 1 + η / 2 by positivity)
            (2 * (d : ℝ) * (j₀ : ℝ) * Real.log 2 * V k j₀ p)]
        field_simp [hden_pos.ne']
    _ ≤ Real.sqrt (copulaSupNorm d c * (lam * (1 + η / 4))) * Real.sqrt (1 + η / 2) :=
        mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnk_div (copulaSupNorm_nonneg d c)))
          (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (lam * (1 + η) * copulaSupNorm d c) := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        calc (copulaSupNorm d c * (lam * (1 + η / 4))) * (1 + η / 2)
            = lam * ((1 + η / 4) * (1 + η / 2)) * copulaSupNorm d c := by ring
          _ ≤ lam * (1 + η) * copulaSupNorm d c := by
              gcongr

end Papers.arxiv_2303_05627
