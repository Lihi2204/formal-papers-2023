module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "HWI
   inequalities in discrete spaces via couplings", arXiv:2312.01368,
   https://arxiv.org/abs/2312.01368, DOI: https://doi.org/10.1214/24-ecp595. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01368.GaussianFlow

import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Basic
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Tweedie
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bakry–Émery Exponential Decay of Relative Fisher Information

This module proves the Bakry–Émery contraction estimate along the Ornstein–Uhlenbeck semigroup
`ouFlow d t ν` (`arXiv:2312.01368`, Section 2, `main.tex` line 167) unconditionally for every
probability measure `ν` on `EuclideanSpace ℝ (Fin d)` using the weak-gradient definition of
`gaussianRelFisherInfo`:

* `Papers.arxiv_2312_01368.gaussianRelFisherInfo_ouFlow_le_ennreal`:
  `gaussianRelFisherInfo d (ouFlow d t ν) ≤ ENNReal.ofReal (Real.exp (-2 * t)) *
    gaussianRelFisherInfo d ν` for all `0 ≤ t`.
* `Papers.arxiv_2312_01368.gaussianRelFisherInfo_ouFlow_le`:
  real-valued contraction bound when `gaussianRelFisherInfo d ν ≠ ⊤`.
* `Papers.arxiv_2312_01368.gaussianRelFisherInfo_ouFlow_ne_top`:
  preservation of finite relative Fisher information along `ouFlow`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Pointwise
  RealInnerProductSpace Topology

namespace Papers.arxiv_2312_01368

private lemma one_sub_exp_neg_two_mul_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-2 * t) := by
  have := Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0); linarith

private lemma one_sub_exp_neg_two_mul_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - Real.exp (-2 * t) := by
  have := Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0); linarith

private lemma sigma_lt_one {t : ℝ} : Real.sqrt (1 - Real.exp (-2 * t)) < 1 :=
  Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [Real.exp_pos (-2 * t)])

private lemma sqrt_one_sub_sq_sigma {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (1 - (Real.sqrt (1 - Real.exp (-2 * t))) ^ 2) = Real.exp (-t) := by
  rw [Real.sq_sqrt (one_sub_exp_neg_two_mul_nonneg ht), sub_sub_cancel,
    show Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le]

private lemma antitone_deriv_nonpos {μ : ℝ → ℝ} (hanti : Antitone μ) (r : ℝ) :
    deriv μ r ≤ 0 := by
  by_cases hdiff : DifferentiableAt ℝ μ r
  · have htend := hdiff.hasDerivAt.tendsto_slope_zero_right
    refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
    have hle : μ (r + h) ≤ μ r := hanti (by linarith [hh.out])
    rw [smul_eq_mul, inv_mul_eq_div]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hh.out.le
  · rw [deriv_zero_of_not_differentiableAt hdiff]

private lemma exists_radial_cutoff {d : ℕ} (R : ℕ) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 1 χ ∧
      (∀ x, 0 ≤ χ x) ∧
      (∀ x, χ x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, χ x = 1) ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1) ∧
      (∀ x, ∃ c ≤ (0 : ℝ), HasGradientAt χ (c • x) x ∧ ‖c • x‖ ≤ 4) := by
  let a : ℝ := (R : ℝ) ^ 2
  let b : ℝ := ((R : ℝ) + 1) ^ 2
  have hab : a < b := by dsimp [a, b]; nlinarith [Nat.cast_nonneg (α := ℝ) R]
  let τ : ℝ := 2 / (b - a)
  have h1τ : (1 : ℝ) < τ * (b - a) := by
    dsimp [τ]; rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; norm_num
  obtain ⟨μ, hμ_smooth, hμ_anti, hμ_nn, hμ_zero, hμ_one, hμ_bd, hμ_supp⟩ :=
    TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le hab zero_le_one h1τ
  have hμ_le1 : ∀ r, μ r ≤ 1 := fun r ↦ by
    rcases le_or_gt r a with h | h
    · exact (hμ_one r h).le
    · exact (hμ_anti h.le).trans (hμ_one a le_rfl).le
  have hsupp_sub : tsupport (fun x : EuclideanSpace ℝ (Fin d) ↦ μ (‖x‖ ^ 2)) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1) := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    exact hx (hμ_zero _ (by dsimp [b]; nlinarith [norm_nonneg x]))
  refine ⟨fun x ↦ μ (‖x‖ ^ 2), ?_, fun x ↦ hμ_nn _, fun x ↦ hμ_le1 _, ?_, ?_, hsupp_sub,
    fun x ↦ ?_⟩
  · exact (hμ_smooth.of_le (by simp)).comp (contDiff_id.norm_sq ℝ)
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact hμ_one _ (by nlinarith [norm_nonneg x])
  · exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1)).of_isClosed_subset
      (isClosed_tsupport _) hsupp_sub
  · refine ⟨2 * deriv μ (‖x‖ ^ 2),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (antitone_deriv_nonpos hμ_anti _), ?_, ?_⟩
    · have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine ((hasFDerivAt_id x).norm_sq).congr_fderiv ?_
        ext v
        simp
      have hμd : HasDerivAt μ (deriv μ (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
        ((hμ_smooth.of_le (by simp)).differentiable one_ne_zero _).hasDerivAt
      have hcomp := hμd.comp_hasFDerivAt x (hasGradientAt_iff_hasFDerivAt.mp hsq)
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
        smul_apply, smul_eq_mul]
      ring
    · by_cases hx : ‖x‖ ^ 2 ∈ Ioo a b
      · have hx_lt : ‖x‖ < (R : ℝ) + 1 := by
          have : ‖x‖ ^ 2 < ((R : ℝ) + 1) ^ 2 := hx.2
          nlinarith [norm_nonneg x, Nat.cast_nonneg (α := ℝ) R]
        have hτ : |deriv μ (‖x‖ ^ 2)| ≤ τ := hμ_bd _
        have hba : b - a = 2 * (R : ℝ) + 1 := by dsimp [a, b]; ring
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |deriv μ (‖x‖ ^ 2)| * ‖x‖
            ≤ 2 * τ * ((R : ℝ) + 1) := by gcongr
          _ = 4 * ((R : ℝ) + 1) / (2 * (R : ℝ) + 1) := by dsimp [τ]; rw [hba]; ring
          _ ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) R]
      · rw [hμ_supp _ hx, mul_zero, zero_smul, norm_zero]; norm_num

private def radialCutoff (d R : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (exists_radial_cutoff (d := d) R).choose

private lemma radialCutoff_spec (d R : ℕ) :
    ContDiff ℝ 1 (radialCutoff d R) ∧
      (∀ x, 0 ≤ radialCutoff d R x) ∧
      (∀ x, radialCutoff d R x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, radialCutoff d R x = 1) ∧
      HasCompactSupport (radialCutoff d R) ∧
      tsupport (radialCutoff d R) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1) ∧
      (∀ x, ∃ c ≤ (0 : ℝ), HasGradientAt (radialCutoff d R) (c • x) x ∧ ‖c • x‖ ≤ 4) :=
  (exists_radial_cutoff (d := d) R).choose_spec

private lemma withDensity_stdGaussianDensity_mul {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_meas : AEMeasurable ρ volume) :
    (stdGaussianMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (stdGaussianDensity d x * ρ x)) := by
  rw [stdGaussianMeasure_eq_withDensity d, ← withDensity_mul₀
    (measurable_stdGaussianDensity d).aemeasurable.ennreal_ofReal hρ_meas.ennreal_ofReal]
  refine congrArg (volume.withDensity) (funext fun x ↦ ?_)
  rw [Pi.mul_apply, ENNReal.ofReal_mul (stdGaussianDensity_nonneg d x)]

private lemma ouKernelPDF_eq_isotropicGaussianPDF {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (u x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.ProbabilityTheory.ouKernelPDF σ u x =
      InformationTheory.isotropicGaussianPDF (σ ^ 2) (u - Real.sqrt (1 - σ ^ 2) • x) := by
  rw [PaperLib.ProbabilityTheory.ouKernelPDF_of_pos hσ,
    InformationTheory.isotropicGaussianPDF_apply (sq_pos_of_pos hσ)]

private lemma lintegral_ouKernelPDF_left {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ u, ENNReal.ofReal (PaperLib.ProbabilityTheory.ouKernelPDF σ u x) ∂volume = 1 := by
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (PaperLib.ProbabilityTheory.ouKernelPDF σ u x)) =
      fun u ↦ ENNReal.ofReal
        (InformationTheory.isotropicGaussianPDF (σ ^ 2) (u + (-Real.sqrt (1 - σ ^ 2) • x))) := by
    funext u
    rw [ouKernelPDF_eq_isotropicGaussianPDF hσ, sub_eq_add_neg, neg_smul]
  rw [heq,
    lintegral_add_right_eq_self
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (InformationTheory.isotropicGaussianPDF (σ ^ 2) u))
      (-Real.sqrt (1 - σ ^ 2) • x),
    ← ofReal_integral_eq_lintegral_ofReal
      (InformationTheory.integrable_isotropicGaussianPDF (σ ^ 2))
      (ae_of_all _ fun u ↦ InformationTheory.isotropicGaussianPDF_nonneg (σ ^ 2) u),
    InformationTheory.integral_isotropicGaussianPDF (sq_pos_of_pos hσ), ENNReal.ofReal_one]

private lemma adjoint_ouKernelPDF_eq {d : ℕ} {t : ℝ} (ht : 0 < t)
    (u x : EuclideanSpace ℝ (Fin d)) :
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let a := Real.exp (-t)
    ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - a • u‖ ^ 2 / (2 * σ ^ 2))) * stdGaussianDensity d u =
      PaperLib.ProbabilityTheory.ouKernelPDF σ u x * stdGaussianDensity d x := by
  intro σ a
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (one_sub_exp_neg_two_mul_pos ht)
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have ha_sq : a ^ 2 + σ ^ 2 = 1 := by
    dsimp [a, σ]
    rw [Real.sq_sqrt (one_sub_exp_neg_two_mul_nonneg ht.le), ← Real.exp_nat_mul]
    ring_nf
  have ha_eq : Real.sqrt (1 - σ ^ 2) = a := sqrt_one_sub_sq_sigma ht.le
  rw [PaperLib.ProbabilityTheory.ouKernelPDF_of_pos hσ_pos, finrank_euclideanSpace_fin, ha_eq]
  simp only [stdGaussianDensity_apply]
  have hexp_eq :
      -‖x - a • u‖ ^ 2 / (2 * σ ^ 2) + -‖u‖ ^ 2 / 2 =
        -‖u - a • x‖ ^ 2 / (2 * σ ^ 2) + -‖x‖ ^ 2 / 2 := by
    have h1 : ‖x - a • u‖ ^ 2 = ‖x‖ ^ 2 - 2 * a * ⟪x, u⟫_ℝ + a ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      ring
    have h2 : ‖u - a • x‖ ^ 2 = ‖u‖ ^ 2 - 2 * a * ⟪u, x⟫_ℝ + a ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      ring
    rw [h1, h2, real_inner_comm u x]
    have hσ2 : σ ^ 2 = 1 - a ^ 2 := by linarith
    field_simp [hσ_ne]
    rw [hσ2]
    ring
  calc ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x - a • u‖ ^ 2 / (2 * σ ^ 2))) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2))
      = ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
          (Real.exp (-‖x - a • u‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (-‖u‖ ^ 2 / 2)) := by ring
    _ = ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
          Real.exp (-‖x - a • u‖ ^ 2 / (2 * σ ^ 2) + -‖u‖ ^ 2 / 2) := by rw [Real.exp_add]
    _ = ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
          Real.exp (-‖u - a • x‖ ^ 2 / (2 * σ ^ 2) + -‖x‖ ^ 2 / 2) := by rw [hexp_eq]
    _ = ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
          (Real.exp (-‖u - a • x‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (-‖x‖ ^ 2 / 2)) := by
        rw [← Real.exp_add]
    _ = ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖u - a • x‖ ^ 2 / (2 * σ ^ 2))) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by ring

private lemma ouKernelPDF_mul_stdGaussianDensity_contDiff_and_hasGradientAt {d : ℕ} {t : ℝ}
    (ht : 0 < t) (u : EuclideanSpace ℝ (Fin d)) :
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let a := Real.exp (-t)
    ContDiff ℝ 1 (fun y ↦ PaperLib.ProbabilityTheory.ouKernelPDF σ u y * stdGaussianDensity d y) ∧
      ∀ x, HasGradientAt
        (fun y ↦ PaperLib.ProbabilityTheory.ouKernelPDF σ u y * stdGaussianDensity d y)
        ((PaperLib.ProbabilityTheory.ouKernelPDF σ u x * stdGaussianDensity d x) •
          (-(σ ^ 2)⁻¹ • (x - a • u))) x := by
  intro σ a
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦
      PaperLib.ProbabilityTheory.ouKernelPDF σ u y * stdGaussianDensity d y) =
      fun y ↦ ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖y - a • u‖ ^ 2 / (2 * σ ^ 2))) * stdGaussianDensity d u :=
    funext fun y ↦ (adjoint_ouKernelPDF_eq ht u y).symm
  rw [hfn]
  refine ⟨?_, fun x ↦ ?_⟩
  · have hK_smooth : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖y - a • u‖ ^ 2 / (2 * σ ^ 2))) :=
      contDiff_const.mul
        (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div_const (2 * σ ^ 2) |>.exp)
    exact hK_smooth.mul contDiff_const
  · have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - a • u)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_id x).sub_const (a • u)
    have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
        -‖y - a • u‖ ^ 2 / (2 * σ ^ 2))
        (-(σ ^ 2)⁻¹ • innerSL ℝ (x - a • u)) x := by
      have h1 := ((hsub.norm_sq).const_mul (-1 / (2 * σ ^ 2)))
      have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ -1 / (2 * σ ^ 2) * ‖y - a • u‖ ^ 2) =
          fun y ↦ -‖y - a • u‖ ^ 2 / (2 * σ ^ 2) := funext fun y ↦ by ring
      rw [hfun] at h1
      refine h1.congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    have hexp := (Real.hasDerivAt_exp _).comp_hasFDerivAt x hnorm
    have hK := (hexp.const_mul ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2))).mul_const
      (stdGaussianDensity d u)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hK.congr_fderiv ?_
    ext v
    have hadj := adjoint_ouKernelPDF_eq ht u x
    dsimp [σ, a] at hadj ⊢
    simp only [real_inner_smul_left, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [← hadj]
    ring

private lemma integrable_norm_of_integrable_norm_sq {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν) : Integrable (fun x ↦ ‖x‖) ν := by
  refine ((integrable_const (1 : ℝ)).add h2).mono'
    (continuous_norm.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (norm_nonneg x)]
  nlinarith [norm_nonneg x]

private lemma integrable_norm_g_stdGaussian {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hg : HasWeakGradient ρ g)
    (hρ_int : Integrable ρ (stdGaussianMeasure d))
    (hI_int : Integrable (fun x ↦ ‖g x‖ ^ 2 / ρ x) (stdGaussianMeasure d)) :
    Integrable (fun x ↦ ‖g x‖) (stdGaussianMeasure d) := by
  have hstam : ∀ᵐ x ∂(stdGaussianMeasure d), ρ x = 0 → g x = 0 :=
    stdGaussianMeasure_ac_volume d (hg.ae_eq_zero_of_eq_zero hρ_nn)
  refine ((hρ_int.add hI_int).const_mul (1 / 2 : ℝ)).mono'
    ((hg.2.1.aestronglyMeasurable.mono_ac (stdGaussianMeasure_ac_volume d)).norm) ?_
  filter_upwards [hstam] with x hx
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  by_cases h0 : ρ x = 0
  · simp [hx h0, h0]
  · have hpos : 0 < ρ x := lt_of_le_of_ne (hρ_nn x) (Ne.symm h0)
    have hsq1 : (Real.sqrt (ρ x)) ^ 2 = ρ x := Real.sq_sqrt (hρ_nn x)
    have hsq2 : (‖g x‖ / Real.sqrt (ρ x)) ^ 2 = ‖g x‖ ^ 2 / ρ x := by
      rw [div_pow, hsq1]
    have hmul : Real.sqrt (ρ x) * (‖g x‖ / Real.sqrt (ρ x)) = ‖g x‖ := by
      rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hpos)]
    nlinarith [sq_nonneg (Real.sqrt (ρ x) - ‖g x‖ / Real.sqrt (ρ x))]

private lemma ouKernelPDF_weakGradient_ibp {d : ℕ} {t : ℝ} (ht : 0 < t)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hg : HasWeakGradient ρ g)
    (hν : ν = (stdGaussianMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hI_int : Integrable (fun x ↦ ‖g x‖ ^ 2 / ρ x) (stdGaussianMeasure d))
    (hν_norm_sq : Integrable (fun x ↦ ‖x‖ ^ 2) ν)
    (u : EuclideanSpace ℝ (Fin d)) :
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let a := Real.exp (-t)
    let h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (ρ x)⁻¹ • g x
    (σ ^ 2)⁻¹ • ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • (x - a • u) ∂ν =
      ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • h x ∂ν := by
  intro σ a h
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (one_sub_exp_neg_two_mul_pos ht)
  let γ := stdGaussianMeasure d
  let γd := stdGaussianDensity d
  have hρ_meas_vol : AEMeasurable ρ volume := hg.1.aestronglyMeasurable.aemeasurable
  have hρ_meas_γ : AEMeasurable ρ γ := hρ_meas_vol.mono_ac (stdGaussianMeasure_ac_volume d)
  obtain ⟨hρ_int, _⟩ := integrable_density_of_withDensity_prob hρ_nn hρ_meas_γ hν
  have hν_vol : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (γd x * ρ x)) := by
    rw [hν, withDensity_stdGaussianDensity_mul hρ_meas_vol]
  have hν_norm : Integrable (fun x ↦ ‖x‖) ν := integrable_norm_of_integrable_norm_sq hν_norm_sq
  have hγ_norm_g : Integrable (fun x ↦ ‖g x‖) γ :=
    integrable_norm_g_stdGaussian hρ_nn hg hρ_int hI_int
  have hvol_ρ : Integrable (fun x ↦ ρ x * γd x) volume := by
    refine (integrable_mul_stdGaussianDensity_iff.mp hρ_int).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  have hvol_norm_ρ : Integrable (fun x ↦ (‖x‖ + a * ‖u‖) * (ρ x * γd x)) volume := by
    have h1 : Integrable (fun x ↦ (‖x‖ + a * ‖u‖) * ρ x) γ := by
      have hsum : Integrable (fun x ↦ ‖x‖ + a * ‖u‖) ν := hν_norm.add (integrable_const _)
      rw [hν, integrable_withDensity_iff_integrable_smul₀' hρ_meas_γ.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsum
      refine hsum.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (hρ_nn x), smul_eq_mul, mul_comm]
    refine (integrable_mul_stdGaussianDensity_iff.mp h1).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul]; ring
  have hvol_norm_g : Integrable (fun x ↦ γd x * ‖g x‖) volume := by
    refine (integrable_mul_stdGaussianDensity_iff.mp hγ_norm_g).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul]
  let κ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    PaperLib.ProbabilityTheory.ouKernelPDF σ u x * γd x
  obtain ⟨hκ_smooth, hκ_grad⟩ :=
    ouKernelPDF_mul_stdGaussianDensity_contDiff_and_hasGradientAt ht u
  set M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  have hκ_bd : ∀ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x ≤ M := fun x ↦ by
    simpa [M, finrank_euclideanSpace_fin] using
      PaperLib.ProbabilityTheory.ouKernelPDF_le hσ_pos u x
  have hκ_nn : ∀ x, 0 ≤ κ x := fun x ↦
    mul_nonneg (PaperLib.ProbabilityTheory.ouKernelPDF_nonneg _ _ _) (stdGaussianDensity_nonneg d x)
  have hκ_le : ∀ x, κ x ≤ M * γd x := fun x ↦
    mul_le_mul_of_nonneg_right (hκ_bd x) (stdGaussianDensity_nonneg d x)
  have hnorm_sub : ∀ x, ‖x - a • u‖ ≤ ‖x‖ + a * ‖u‖ := fun x ↦ by
    calc ‖x - a • u‖ ≤ ‖x‖ + ‖a • u‖ := norm_sub_le _ _
      _ = ‖x‖ + a * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  let bdySeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun R x ↦
    (ρ x * κ x) • ∇ (radialCutoff d R) x
  let mainSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun R x ↦
    ((radialCutoff d R x * ρ x * κ x) * (-(σ ^ 2)⁻¹)) • (x - a • u)
  let rhsSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun R x ↦
    -((radialCutoff d R x * κ x) • g x)
  have hbdy_int : ∀ R : ℕ, Integrable (bdySeq R) volume := fun R ↦ by
    rcases radialCutoff_spec d R with ⟨hχ_smooth, _, _, _, _, _, hχ_grad⟩
    refine (hvol_ρ.const_mul (4 * M)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((hg.1.aestronglyMeasurable.mul
        (hκ_smooth.continuous.aestronglyMeasurable)).smul
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
            (hχ_smooth.continuous_fderiv one_ne_zero)).aestronglyMeasurable)
    · obtain ⟨c, _, hcg, hc_bd⟩ := hχ_grad x
      dsimp [bdySeq]
      rw [hcg.gradient, norm_smul, Real.norm_of_nonneg (mul_nonneg (hρ_nn x) (hκ_nn x))]
      have h_rk : ρ x * κ x ≤ ρ x * (M * γd x) :=
        mul_le_mul_of_nonneg_left (hκ_le x) (hρ_nn x)
      have h_rkc : ρ x * κ x * ‖c • x‖ ≤ ρ x * (M * γd x) * 4 :=
        mul_le_mul h_rk hc_bd (norm_nonneg _)
          (mul_nonneg (hρ_nn x) (mul_nonneg (by positivity) (stdGaussianDensity_nonneg d x)))
      linarith
  have hmain_int : ∀ R : ℕ, Integrable (mainSeq R) volume := fun R ↦ by
    rcases radialCutoff_spec d R with ⟨hχ_smooth, hχ_nn, hχ_le1, _, _, _, _⟩
    refine (hvol_norm_ρ.const_mul (M * (σ ^ 2)⁻¹)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((((hχ_smooth.continuous.aestronglyMeasurable.mul hg.1.aestronglyMeasurable).mul
        hκ_smooth.continuous.aestronglyMeasurable).mul_const _).smul
          (continuous_id.sub continuous_const).aestronglyMeasurable)
    · dsimp [mainSeq]
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (mul_nonneg (hχ_nn x) (hρ_nn x)) (hκ_nn x)),
        abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg σ))]
      have h1 : radialCutoff d R x * ρ x ≤ 1 * ρ x :=
        mul_le_mul_of_nonneg_right (hχ_le1 x) (hρ_nn x)
      have h2 : radialCutoff d R x * ρ x * κ x ≤ 1 * ρ x * (M * γd x) :=
        mul_le_mul h1 (hκ_le x) (hκ_nn x) (mul_nonneg zero_le_one (hρ_nn x))
      have h3 : radialCutoff d R x * ρ x * κ x * (σ ^ 2)⁻¹ ≤
          1 * ρ x * (M * γd x) * (σ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 := mul_le_mul h3 (hnorm_sub x) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (hρ_nn x))
          (mul_nonneg (by positivity) (stdGaussianDensity_nonneg d x))) (by positivity))
      linarith
  have hseq_eq : ∀ R : ℕ,
      ∫ x, bdySeq R x ∂volume + ∫ x, mainSeq R x ∂volume = ∫ x, rhsSeq R x ∂volume := fun R ↦ by
    rcases radialCutoff_spec d R with ⟨hχ_smooth, _, _, _, hχ_cpt, _, hχ_grad⟩
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ radialCutoff d R y * κ y
    have hφ_smooth : ContDiff ℝ 1 φ := hχ_smooth.mul hκ_smooth
    have hφ_cpt : HasCompactSupport φ := hχ_cpt.mul_right
    have hgrad_φ : ∀ x, ∇ φ x = κ x • ∇ (radialCutoff d R) x +
        (radialCutoff d R x * κ x * (-(σ ^ 2)⁻¹)) • (x - a • u) := fun x ↦ by
      obtain ⟨c, _, hcg, _⟩ := hχ_grad x
      have hmul := (hasGradientAt_iff_hasFDerivAt.mp hcg).mul
        (hasGradientAt_iff_hasFDerivAt.mp (hκ_grad x))
      have hgrad_at : HasGradientAt φ
          (κ x • (c • x) + radialCutoff d R x • (κ x • (-(σ ^ 2)⁻¹ • (x - a • u)))) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine hmul.congr_fderiv ?_
        ext v
        dsimp only [κ, σ, a]
        simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
          inner_add_left, inner_smul_left, smul_eq_mul, conj_trivial]
        ring
      rw [hgrad_at.gradient, hcg.gradient]
      simp only [smul_smul, κ]
      module
    have h_lhs_eq : (fun x ↦ ρ x • ∇ φ x) = fun x ↦ bdySeq R x + mainSeq R x := by
      funext x
      dsimp [bdySeq, mainSeq]
      rw [hgrad_φ x, smul_add, smul_smul, smul_smul,
        show ρ x * (radialCutoff d R x * κ x * -(σ ^ 2)⁻¹) =
          radialCutoff d R x * ρ x * κ x * -(σ ^ 2)⁻¹ by ring]
    have hwe := hg.2.2 φ hφ_smooth hφ_cpt
    rw [h_lhs_eq, integral_add (hbdy_int R) (hmain_int R)] at hwe
    rw [hwe, ← integral_neg]
  have hbdy_tend : Tendsto (fun R ↦ ∫ x, bdySeq R x ∂volume) atTop (𝓝 0) := by
    have hz : (0 : EuclideanSpace ℝ (Fin d)) =
        ∫ x : EuclideanSpace ℝ (Fin d), (0 : EuclideanSpace ℝ (Fin d)) ∂volume := by simp
    rw [hz]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * M * (ρ x * γd x))
      (fun R ↦ (hbdy_int R).1) (hvol_ρ.const_mul (4 * M)) ?_ (ae_of_all _ fun x ↦ ?_)
    · refine fun R ↦ ae_of_all _ fun x ↦ ?_
      obtain ⟨_, _, _, _, _, _, hχ_grad⟩ := radialCutoff_spec d R
      obtain ⟨c, _, hcg, hc_bd⟩ := hχ_grad x
      dsimp [bdySeq]
      rw [hcg.gradient, norm_smul, Real.norm_of_nonneg (mul_nonneg (hρ_nn x) (hκ_nn x))]
      have h_rk : ρ x * κ x ≤ ρ x * (M * γd x) :=
        mul_le_mul_of_nonneg_left (hκ_le x) (hρ_nn x)
      have h_rkc : ρ x * κ x * ‖c • x‖ ≤ ρ x * (M * γd x) * 4 :=
        mul_le_mul h_rk hc_bd (norm_nonneg _)
          (mul_nonneg (hρ_nn x) (mul_nonneg (by positivity) (stdGaussianDensity_nonneg d x)))
      linarith
    · obtain ⟨R₀, hR₀⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop R₀).mono fun R hR ↦ ?_)
      obtain ⟨_, _, _, hχ_one, _, _, _⟩ := radialCutoff_spec d R
      have hx_in : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le hR₀ (Nat.cast_le.mpr hR)
      have hev : radialCutoff d R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx_in) fun y hy ↦
          hχ_one y (Metric.ball_subset_closedBall hy)
      have hgrad0 : ∇ (radialCutoff d R) x = 0 := by simp [gradient, hev.fderiv_eq]
      dsimp [bdySeq]
      rw [hgrad0, smul_zero]
  have hmain_tend : Tendsto (fun R ↦ ∫ x, mainSeq R x ∂volume) atTop
      (𝓝 (-(σ ^ 2)⁻¹ • ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • (x - a • u) ∂ν)) := by
    have h_lim_eq :
        -(σ ^ 2)⁻¹ • ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • (x - a • u) ∂ν =
          ∫ x, ((ρ x * κ x) * (-(σ ^ 2)⁻¹)) • (x - a • u) ∂volume := by
      rw [hν_vol, integral_withDensity_eq_integral_toReal_smul₀
        (f := fun x ↦ ENNReal.ofReal (γd x * ρ x))
        ((measurable_stdGaussianDensity d).aemeasurable.mul hρ_meas_vol).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [κ, γd]
      rw [ENNReal.toReal_ofReal (mul_nonneg (stdGaussianDensity_nonneg d x) (hρ_nn x)),
        smul_smul, smul_smul]
      congr 1; ring
    rw [h_lim_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ M * (σ ^ 2)⁻¹ * ((‖x‖ + a * ‖u‖) * (ρ x * γd x))) (fun R ↦ (hmain_int R).1)
      (hvol_norm_ρ.const_mul (M * (σ ^ 2)⁻¹)) ?_ (ae_of_all _ fun x ↦ ?_)
    · refine fun R ↦ ae_of_all _ fun x ↦ ?_
      obtain ⟨_, hχ_nn, hχ_le1, _, _, _, _⟩ := radialCutoff_spec d R
      dsimp [mainSeq]
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (mul_nonneg (hχ_nn x) (hρ_nn x)) (hκ_nn x)),
        abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg σ))]
      have h1 : radialCutoff d R x * ρ x ≤ 1 * ρ x :=
        mul_le_mul_of_nonneg_right (hχ_le1 x) (hρ_nn x)
      have h2 : radialCutoff d R x * ρ x * κ x ≤ 1 * ρ x * (M * γd x) :=
        mul_le_mul h1 (hκ_le x) (hκ_nn x) (mul_nonneg zero_le_one (hρ_nn x))
      have h3 : radialCutoff d R x * ρ x * κ x * (σ ^ 2)⁻¹ ≤
          1 * ρ x * (M * γd x) * (σ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 := mul_le_mul h3 (hnorm_sub x) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (hρ_nn x))
          (mul_nonneg (by positivity) (stdGaussianDensity_nonneg d x))) (by positivity))
      linarith
    · obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop R₀).mono fun R hR ↦ ?_)
      obtain ⟨_, _, _, hχ_one, _, _, _⟩ := radialCutoff_spec d R
      have hx_in : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans hR₀ (Nat.cast_le.mpr hR)
      dsimp [mainSeq]
      rw [hχ_one x hx_in, one_mul]
  have hrhs_tend : Tendsto (fun R ↦ ∫ x, rhsSeq R x ∂volume) atTop
      (𝓝 (-∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • h x ∂ν)) := by
    have h_lim_eq :
        -∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • h x ∂ν =
          ∫ x, -(κ x • g x) ∂volume := by
      have hstam : ∀ᵐ x ∂volume, ρ x = 0 → g x = 0 := hg.ae_eq_zero_of_eq_zero hρ_nn
      have h_ae : (fun x ↦ (γd x * ρ x) •
            (PaperLib.ProbabilityTheory.ouKernelPDF σ u x • h x)) =ᵐ[volume]
          fun x ↦ κ x • g x := by
        filter_upwards [hstam] with x hx
        dsimp [κ, h]
        by_cases h0 : ρ x = 0
        · simp [h0, hx h0]
        · rw [smul_smul, smul_smul]
          congr 1
          field_simp [h0]
      rw [hν_vol, integral_withDensity_eq_integral_toReal_smul₀
        (f := fun x ↦ ENNReal.ofReal (γd x * ρ x))
        ((measurable_stdGaussianDensity d).aemeasurable.mul hρ_meas_vol).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [h_ae] with x hx
      rw [ENNReal.toReal_ofReal (mul_nonneg (stdGaussianDensity_nonneg d x) (hρ_nn x))]
      exact congrArg Neg.neg hx
    rw [h_lim_eq]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ M * (γd x * ‖g x‖))
      (fun R ↦ ?_) (hvol_norm_g.const_mul M) ?_ (ae_of_all _ fun x ↦ ?_)
    · obtain ⟨hχ_smooth, _, _, _, _, _, _⟩ := radialCutoff_spec d R
      exact (((hχ_smooth.continuous.aestronglyMeasurable.mul
        hκ_smooth.continuous.aestronglyMeasurable).smul hg.2.1.aestronglyMeasurable).neg)
    · refine fun R ↦ ae_of_all _ fun x ↦ ?_
      obtain ⟨_, hχ_nn, hχ_le1, _, _, _, _⟩ := radialCutoff_spec d R
      dsimp [rhsSeq]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg (hχ_nn x) (hκ_nn x))]
      have h1 : radialCutoff d R x * κ x ≤ 1 * (M * γd x) :=
        mul_le_mul (hχ_le1 x) (hκ_le x) (hκ_nn x) zero_le_one
      have h2 : radialCutoff d R x * κ x * ‖g x‖ ≤ 1 * (M * γd x) * ‖g x‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      linarith
    · obtain ⟨R₀, hR₀⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop R₀).mono fun R hR ↦ ?_)
      obtain ⟨_, _, _, hχ_one, _, _, _⟩ := radialCutoff_spec d R
      have hx_in : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le hR₀ (Nat.cast_le.mpr hR)
      dsimp [rhsSeq]
      rw [hχ_one x (Metric.ball_subset_closedBall hx_in), one_mul]
  have hsum_tend := hbdy_tend.add hmain_tend
  rw [zero_add] at hsum_tend
  have h_eq := tendsto_nhds_unique (hsum_tend.congr hseq_eq) hrhs_tend
  calc (σ ^ 2)⁻¹ • ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • (x - a • u) ∂ν
      = -(-(σ ^ 2)⁻¹ • ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • (x - a • u) ∂ν) := by
          rw [← neg_smul, neg_neg]
    _ = -(-∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • h x ∂ν) := congrArg Neg.neg h_eq
    _ = ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • h x ∂ν := neg_neg _

private lemma norm_integral_sq_le_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {h : E → E} (h_int : Integrable h μ) (h2_int : Integrable (fun x ↦ ‖h x‖ ^ 2) μ) :
    ‖∫ x, h x ∂μ‖ ^ 2 ≤ ∫ x, ‖h x‖ ^ 2 ∂μ := by
  set m : ℝ := ∫ x, ‖h x‖ ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg fun x ↦ norm_nonneg _
  have hnorm_le : ‖∫ x, h x ∂μ‖ ≤ m := norm_integral_le_integral_norm h
  have h1 : ‖∫ x, h x ∂μ‖ ^ 2 ≤ m ^ 2 := by nlinarith [norm_nonneg (∫ x, h x ∂μ)]
  have h2 : m ^ 2 ≤ ∫ x, ‖h x‖ ^ 2 ∂μ := by
    have h_exp : Integrable (fun x ↦ (‖h x‖ - m) ^ 2) μ := by
      have h_eq : (fun x ↦ (‖h x‖ - m) ^ 2) =
          fun x ↦ ‖h x‖ ^ 2 - 2 * m * ‖h x‖ + m ^ 2 := funext fun x ↦ by ring
      rw [h_eq]
      exact (h2_int.sub (h_int.norm.const_mul (2 * m))).add (integrable_const _)
    have hnn : 0 ≤ ∫ x, (‖h x‖ - m) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have h_eq_int : ∫ x, (‖h x‖ - m) ^ 2 ∂μ = (∫ x, ‖h x‖ ^ 2 ∂μ) - m ^ 2 := by
      have h_eq : (fun x ↦ (‖h x‖ - m) ^ 2) =
          fun x ↦ (‖h x‖ ^ 2 - 2 * m * ‖h x‖) + m ^ 2 := funext fun x ↦ by ring
      rw [h_eq,
        integral_add (f := fun x ↦ ‖h x‖ ^ 2 - 2 * m * ‖h x‖) (g := fun _ ↦ m ^ 2)
          (h2_int.sub (h_int.norm.const_mul (2 * m))) (integrable_const _),
        integral_sub (f := fun x ↦ ‖h x‖ ^ 2) (g := fun x ↦ 2 * m * ‖h x‖)
          h2_int (h_int.norm.const_mul (2 * m)),
        integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
          smul_eq_mul, one_mul]
      dsimp [m]
      ring
    linarith
  exact h1.trans h2

/-- **Bakry–Émery exponential decay of relative Fisher information** along the
Ornstein–Uhlenbeck semigroup (`arXiv:2312.01368`, Section 2, `main.tex` line 167):
for every probability measure `ν` on `EuclideanSpace ℝ (Fin d)` and every `0 ≤ t`,
`I(P_t^* ν | γ) ≤ e^{-2t} I(ν | γ)` in `ℝ≥0∞`. -/
theorem gaussianRelFisherInfo_ouFlow_le_ennreal {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 ≤ t) :
    gaussianRelFisherInfo d (ouFlow d t ν) ≤
      ENNReal.ofReal (Real.exp (-2 * t)) * gaussianRelFisherInfo d ν := by
  by_cases hI : gaussianRelFisherInfo d ν = ⊤
  · rw [hI, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    exact le_top
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  obtain ⟨ρ, g, hρ_nn, hg, hν, hint_I, hI_eq⟩ :=
    exists_weakGradient_of_gaussianRelFisherInfo_ne_top hI
  let γ := stdGaussianMeasure d
  let γd := stdGaussianDensity d
  let σ : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  let a : ℝ := Real.exp (-t)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (one_sub_exp_neg_two_mul_pos ht_pos)
  have hσ_le1 : σ ≤ 1 := sigma_lt_one.le
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have ha_eq : Real.sqrt (1 - σ ^ 2) = a := sqrt_one_sub_sq_sigma ht
  let q : EuclideanSpace ℝ (Fin d) → ℝ := PaperLib.ProbabilityTheory.ouSmoothedPDF ν σ
  let ρt : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ q u / γd u
  have hq_pos : ∀ u, 0 < q u := fun u ↦ PaperLib.ProbabilityTheory.ouSmoothedPDF_pos ν hσ_pos u
  have hρt_pos : ∀ u, 0 < ρt u := fun u ↦ div_pos (hq_pos u) (stdGaussianDensity_pos d u)
  have hρt_nn : ∀ u, 0 ≤ ρt u := fun u ↦ (hρt_pos u).le
  have hρt_diff : Differentiable ℝ ρt := fun u ↦ by
    have hq_u : DifferentiableAt ℝ q u :=
      (PaperLib.ProbabilityTheory.hasGradientAt_ouSmoothedPDF ν hσ_pos u).differentiableAt
    have hγ_u : DifferentiableAt ℝ γd u :=
      (hasGradientAt_stdGaussianDensity u).differentiableAt
    change DifferentiableAt ℝ (fun y ↦ q y / γd y) u
    fun_prop (disch := exact (stdGaussianDensity_pos d u).ne')
  have hou_eq_withDensity : ouFlow d t ν = γ.withDensity (fun u ↦ ENNReal.ofReal (ρt u)) := by
    rw [ouFlow_eq_withDensity_ouSmoothedPDF d ht_pos ν,
      withDensity_stdGaussianDensity_mul hρt_diff.continuous.aemeasurable]
    refine congrArg (volume.withDensity) (funext fun u ↦ ?_)
    change ENNReal.ofReal (q u) = ENNReal.ofReal (γd u * (q u / γd u))
    rw [mul_div_cancel₀ _ (stdGaussianDensity_pos d u).ne']
  let h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (ρ x)⁻¹ • g x
  have hρ_meas_vol : AEMeasurable ρ volume := hg.1.aestronglyMeasurable.aemeasurable
  have hρ_meas_γ : AEMeasurable ρ γ := hρ_meas_vol.mono_ac (stdGaussianMeasure_ac_volume d)
  have hν_norm_sq : Integrable (fun x ↦ ‖x‖ ^ 2) ν :=
    (integrable_norm_sq_of_gaussianRelFisherInfo_ne_top hI).1
  have hh_aesm : AEStronglyMeasurable h volume :=
    hρ_meas_vol.inv.aestronglyMeasurable.smul hg.2.1.aestronglyMeasurable
  have hh_sq_ν : Integrable (fun x ↦ ‖h x‖ ^ 2) ν := by
    rw [hν, integrable_withDensity_iff_integrable_smul₀' hρ_meas_γ.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_I.congr (ae_of_all _ fun x ↦ ?_)
    dsimp [h]
    rw [ENNReal.toReal_ofReal (hρ_nn x), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
    by_cases h0 : ρ x = 0
    · simp [h0]
    · field_simp [h0]
  have hh_ν : Integrable h ν := by
    refine ((integrable_const (1 : ℝ)).add hh_sq_ν).mono'
      (hh_aesm.mono_ac (hν ▸ withDensity_absolutelyContinuous _ _ |>.trans
        (stdGaussianMeasure_ac_volume d))) (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    nlinarith [norm_nonneg (h x)]
  have hgrad_log_ρt : ∀ u : EuclideanSpace ℝ (Fin d),
      HasGradientAt (fun y ↦ Real.log (ρt y))
        (a • ∫ x, h x ∂(PaperLib.ProbabilityTheory.ouReverseKernel ν σ u)) u := fun u ↦ by
    have hlog_q := PaperLib.ProbabilityTheory.hasGradientAt_log_ouSmoothedPDF ν hσ_pos u
    have hlog_γd : HasGradientAt (fun y ↦ Real.log (γd y)) (-u) u := by
      have h1 := ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_stdGaussianDensity u)).log
        (stdGaussianDensity_pos d u).ne')
      rw [hasGradientAt_iff_hasFDerivAt]
      refine h1.congr_fderiv ?_
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul]
      rw [inner_neg_left, inner_smul_left, conj_trivial]
      field_simp [(stdGaussianDensity_pos d u).ne']
    have hlog_sub : (fun y ↦ Real.log (ρt y)) = fun y ↦ Real.log (q y) - Real.log (γd y) := by
      funext y; exact Real.log_div (hq_pos y).ne' (stdGaussianDensity_pos d y).ne'
    rw [hlog_sub]
    have hdiff := (hasGradientAt_iff_hasFDerivAt.mp hlog_q).sub
      (hasGradientAt_iff_hasFDerivAt.mp hlog_γd)
    have h_score_eq : ∇ (fun y ↦ Real.log (q y)) u - (-u) =
        a • ∫ x, h x ∂(PaperLib.ProbabilityTheory.ouReverseKernel ν σ u) := by
      have htweedie :=
        PaperLib.ProbabilityTheory.gradient_log_ouSmoothedPDF_eq_ouReverseKernel ν hσ_pos hσ_le1 u
      have hrev := PaperLib.ProbabilityTheory.integral_ouReverseKernel_eq_div ν hσ_pos hσ_le1 u h
      have hibp := ouKernelPDF_weakGradient_ibp ht_pos hρ_nn hg hν hint_I hν_norm_sq u
      have hrev_x : ∫ x, x ∂(PaperLib.ProbabilityTheory.ouReverseKernel ν σ u) =
          (q u)⁻¹ • ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • x ∂ν :=
        PaperLib.ProbabilityTheory.integral_ouReverseKernel_eq_div ν hσ_pos hσ_le1 u id
      have hker_id_int :
          Integrable (fun x ↦ PaperLib.ProbabilityTheory.ouKernelPDF σ u x • x) ν := by
        have hν_norm : Integrable (fun x ↦ ‖x‖) ν :=
          integrable_norm_of_integrable_norm_sq hν_norm_sq
        set M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
        refine (hν_norm.const_mul M).mono'
          ((PaperLib.ProbabilityTheory.continuous_ouKernelPDF_right σ u).aestronglyMeasurable.smul
            continuous_id.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (PaperLib.ProbabilityTheory.ouKernelPDF_nonneg _ _ _)]
        have hbd : PaperLib.ProbabilityTheory.ouKernelPDF σ u x ≤ M := by
          simpa [M, finrank_euclideanSpace_fin] using
            PaperLib.ProbabilityTheory.ouKernelPDF_le hσ_pos u x
        exact mul_le_mul_of_nonneg_right hbd (norm_nonneg x)
      have hker_const_int :
          Integrable (fun x ↦ PaperLib.ProbabilityTheory.ouKernelPDF σ u x • (a • u)) ν := by
        have hq_int : Integrable (fun x ↦ PaperLib.ProbabilityTheory.ouKernelPDF σ u x) ν :=
          ((integrable_const ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2))).mono'
            (PaperLib.ProbabilityTheory.continuous_ouKernelPDF_right σ u).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (PaperLib.ProbabilityTheory.ouKernelPDF_nonneg _ _ _)]
              simpa [finrank_euclideanSpace_fin] using
                PaperLib.ProbabilityTheory.ouKernelPDF_le hσ_pos u x))
        exact hq_int.smul_const (a • u)
      have hsub_eq :
          ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • x ∂ν -
              ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • (a • u) ∂ν =
            ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • (x - a • u) ∂ν := by
        rw [← integral_sub hker_id_int hker_const_int]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [smul_sub]
      have hconst_eval :
          (q u)⁻¹ • ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • (a • u) ∂ν = a • u := by
        rw [integral_smul_const, ← PaperLib.ProbabilityTheory.ouSmoothedPDF_def]
        dsimp only [q]
        rw [smul_smul, inv_mul_cancel₀ (hq_pos u).ne', one_smul]
      have ha2_eq : 1 - (σ ^ 2)⁻¹ = -(a ^ 2 / σ ^ 2) := by
        have ha2 : a ^ 2 + σ ^ 2 = 1 := by
          dsimp [a, σ]
          rw [Real.sq_sqrt (one_sub_exp_neg_two_mul_nonneg ht), ← Real.exp_nat_mul]
          ring_nf
        field_simp [hσ_ne]
        linarith
      calc ∇ (fun y ↦ Real.log (q y)) u - (-u)
          = (1 - (σ ^ 2)⁻¹) • u +
              (Real.sqrt (1 - σ ^ 2) / σ ^ 2) •
                ∫ x, x ∂(PaperLib.ProbabilityTheory.ouReverseKernel ν σ u) := by
              rw [htweedie]; module
        _ = (a / σ ^ 2) •
              ((q u)⁻¹ • ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • x ∂ν - a • u) := by
              rw [ha2_eq, ha_eq, hrev_x]; module
        _ = (a / σ ^ 2) • ((q u)⁻¹ •
              (∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • x ∂ν -
                ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • (a • u) ∂ν)) := by
              congr 1; rw [smul_sub (q u)⁻¹, hconst_eval]
        _ = a • ((q u)⁻¹ • ((σ ^ 2)⁻¹ •
              ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • (x - a • u) ∂ν)) := by
              rw [hsub_eq]; module
        _ = a • ((q u)⁻¹ • ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x • h x ∂ν) := by
              rw [hibp]
        _ = a • ∫ x, h x ∂(PaperLib.ProbabilityTheory.ouReverseKernel ν σ u) := by
              rw [hrev]
    rw [hasGradientAt_iff_hasFDerivAt, ← h_score_eq, map_sub]
    dsimp only [q] at hdiff ⊢
    rw [← hlog_q.gradient] at hdiff
    exact hdiff
  have hker_h_sq_int : ∀ u,
      Integrable (fun x ↦ PaperLib.ProbabilityTheory.ouKernelPDF σ u x * ‖h x‖ ^ 2) ν :=
    fun u ↦ by
    set M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
    refine (hh_sq_ν.const_mul M).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((PaperLib.ProbabilityTheory.continuous_ouKernelPDF_right σ u).aestronglyMeasurable.mul
        ((hh_aesm.mono_ac (hν ▸ withDensity_absolutelyContinuous _ _ |>.trans
          (stdGaussianMeasure_ac_volume d))).norm.pow 2))
    · rw [Real.norm_of_nonneg (mul_nonneg (PaperLib.ProbabilityTheory.ouKernelPDF_nonneg _ _ _)
        (sq_nonneg _))]
      have hbd : PaperLib.ProbabilityTheory.ouKernelPDF σ u x ≤ M := by
        simpa [M, finrank_euclideanSpace_fin] using
          PaperLib.ProbabilityTheory.ouKernelPDF_le hσ_pos u x
      exact mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
  have hrev_h_int : ∀ u,
      Integrable h (PaperLib.ProbabilityTheory.ouReverseKernel ν σ u) ∧
        Integrable (fun x ↦ ‖h x‖ ^ 2) (PaperLib.ProbabilityTheory.ouReverseKernel ν σ u) :=
    fun u ↦ by
    set M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
    have hdens_meas : Measurable (fun x ↦ PaperLib.ProbabilityTheory.ouKernelPDF σ u x / q u) :=
      (PaperLib.ProbabilityTheory.continuous_ouKernelPDF_right σ u).measurable.div_const _
    have hdens_nn : ∀ x, 0 ≤ PaperLib.ProbabilityTheory.ouKernelPDF σ u x / q u := fun x ↦
      div_nonneg (PaperLib.ProbabilityTheory.ouKernelPDF_nonneg _ _ _) (hq_pos u).le
    have hdens_le : ∀ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x / q u ≤ M / q u := fun x ↦ by
      refine div_le_div_of_nonneg_right ?_ (hq_pos u).le
      simpa [M, finrank_euclideanSpace_fin] using
        PaperLib.ProbabilityTheory.ouKernelPDF_le hσ_pos u x
    rw [PaperLib.ProbabilityTheory.ouReverseKernel_eq_withDensity ν hσ_pos hσ_le1 u]
    refine ⟨?_, ?_⟩
    · rw [integrable_withDensity_iff_integrable_smul' hdens_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (hh_ν.norm.const_mul (M / q u)).mono'
        (hdens_meas.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul
          (hh_aesm.mono_ac (hν ▸ withDensity_absolutelyContinuous _ _ |>.trans
            (stdGaussianMeasure_ac_volume d)))) (ae_of_all _ fun x ↦ ?_)
      rw [ENNReal.toReal_ofReal (hdens_nn x), norm_smul, Real.norm_of_nonneg (hdens_nn x)]
      exact mul_le_mul_of_nonneg_right (hdens_le x) (norm_nonneg _)
    · rw [integrable_withDensity_iff_integrable_smul' hdens_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (hh_sq_ν.const_mul (M / q u)).mono'
        (hdens_meas.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul
          ((hh_aesm.mono_ac (hν ▸ withDensity_absolutelyContinuous _ _ |>.trans
            (stdGaussianMeasure_ac_volume d))).norm.pow 2)) (ae_of_all _ fun x ↦ ?_)
      rw [ENNReal.toReal_ofReal (hdens_nn x), smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg (hdens_nn x) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hdens_le x) (sq_nonneg _)
  have hpt_bd : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ ρt u‖ ^ 2 / ρt u ≤
        a ^ 2 * (γd u)⁻¹ * ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x * ‖h x‖ ^ 2 ∂ν :=
    fun u ↦ by
    have hmul_log := InformationTheory.mul_norm_fderiv_log_sq_eq_div (hρt_diff u) (hρt_pos u)
    have hgrad_norm : ‖fderiv ℝ (fun y ↦ Real.log (ρt y)) u‖ =
        ‖a • ∫ x, h x ∂(PaperLib.ProbabilityTheory.ouReverseKernel ν σ u)‖ := by
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp (hgrad_log_ρt u)).fderiv
      rw [hfd]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map _
    have hjensen := norm_integral_sq_le_integral_norm_sq (hrev_h_int u).1 (hrev_h_int u).2
    have hrev2 : ∫ x, ‖h x‖ ^ 2 ∂(PaperLib.ProbabilityTheory.ouReverseKernel ν σ u) =
        (q u)⁻¹ * ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x * ‖h x‖ ^ 2 ∂ν := by
      simpa [smul_eq_mul] using
        PaperLib.ProbabilityTheory.integral_ouReverseKernel_eq_div ν hσ_pos hσ_le1 u
          (fun x ↦ ‖h x‖ ^ 2)
    rw [← hmul_log, hgrad_norm, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    calc ρt u * (a ^ 2 * ‖∫ x, h x ∂(PaperLib.ProbabilityTheory.ouReverseKernel ν σ u)‖ ^ 2)
        ≤ ρt u * (a ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂(PaperLib.ProbabilityTheory.ouReverseKernel ν σ u)) := by
            gcongr
            exact hρt_nn u
      _ = (q u / γd u) * (a ^ 2 * ((q u)⁻¹ *
            ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x * ‖h x‖ ^ 2 ∂ν)) := by
            rw [hrev2]
      _ = a ^ 2 * (γd u)⁻¹ * ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x * ‖h x‖ ^ 2 ∂ν := by
            field_simp [(hq_pos u).ne', (stdGaussianDensity_pos d u).ne']
  have htonelli_le :
      ∫⁻ u, ENNReal.ofReal (‖fderiv ℝ ρt u‖ ^ 2 / ρt u) ∂γ ≤
        ENNReal.ofReal (Real.exp (-2 * t)) * gaussianRelFisherInfo d ν := by
    have ha2_eq : a ^ 2 = Real.exp (-2 * t) := by
      dsimp [a]; rw [← Real.exp_nat_mul]; ring_nf
    have h_ae_meas_h2 : AEMeasurable (fun x ↦ ENNReal.ofReal (‖h x‖ ^ 2)) ν :=
      ((hh_aesm.mono_ac (hν ▸ withDensity_absolutelyContinuous _ _ |>.trans
        (stdGaussianMeasure_ac_volume d))).norm.pow 2).aemeasurable.ennreal_ofReal
    have h_ae_meas_pair :
        AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (PaperLib.ProbabilityTheory.ouKernelPDF σ p.1 p.2) *
            ENNReal.ofReal (‖h p.2‖ ^ 2)) (volume.prod ν) :=
      (PaperLib.ProbabilityTheory.measurable_ouKernelPDF_uncurry σ
        ).aemeasurable.ennreal_ofReal.mul
        (h_ae_meas_h2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have h_inner_eq : ∀ u,
        ENNReal.ofReal (a ^ 2 * (γd u)⁻¹ *
            ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x * ‖h x‖ ^ 2 ∂ν) =
          ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (γd u)⁻¹ *
            ∫⁻ x, ENNReal.ofReal (PaperLib.ProbabilityTheory.ouKernelPDF σ u x) *
              ENNReal.ofReal (‖h x‖ ^ 2) ∂ν := fun u ↦ by
      have hγd_inv_nn : 0 ≤ (γd u)⁻¹ := inv_nonneg.mpr (stdGaussianDensity_nonneg d u)
      rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg a) hγd_inv_nn),
        ENNReal.ofReal_mul (sq_nonneg a),
        ofReal_integral_eq_lintegral_ofReal (hker_h_sq_int u)
          (ae_of_all _ fun x ↦ mul_nonneg (PaperLib.ProbabilityTheory.ouKernelPDF_nonneg _ _ _)
            (sq_nonneg _))]
      congr 1
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.ofReal_mul (PaperLib.ProbabilityTheory.ouKernelPDF_nonneg _ _ _)]
    have h_step1 :
        ∫⁻ u, ENNReal.ofReal (‖fderiv ℝ ρt u‖ ^ 2 / ρt u) ∂γ ≤
          ENNReal.ofReal (a ^ 2) *
            ∫⁻ u, ENNReal.ofReal (γd u)⁻¹ *
              ∫⁻ x, ENNReal.ofReal (PaperLib.ProbabilityTheory.ouKernelPDF σ u x) *
                ENNReal.ofReal (‖h x‖ ^ 2) ∂ν ∂γ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
      refine lintegral_mono fun u ↦ ?_
      calc ENNReal.ofReal (‖fderiv ℝ ρt u‖ ^ 2 / ρt u)
          ≤ ENNReal.ofReal (a ^ 2 * (γd u)⁻¹ *
              ∫ x, PaperLib.ProbabilityTheory.ouKernelPDF σ u x * ‖h x‖ ^ 2 ∂ν) :=
            ENNReal.ofReal_le_ofReal (hpt_bd u)
        _ = ENNReal.ofReal (a ^ 2) * (ENNReal.ofReal (γd u)⁻¹ *
              ∫⁻ x, ENNReal.ofReal (PaperLib.ProbabilityTheory.ouKernelPDF σ u x) *
                ENNReal.ofReal (‖h x‖ ^ 2) ∂ν) := by
            rw [h_inner_eq u, mul_assoc]
    have h_step2 :
        ∫⁻ u, ENNReal.ofReal (γd u)⁻¹ *
            ∫⁻ x, ENNReal.ofReal (PaperLib.ProbabilityTheory.ouKernelPDF σ u x) *
              ENNReal.ofReal (‖h x‖ ^ 2) ∂ν ∂γ =
          ∫⁻ u, ∫⁻ x, ENNReal.ofReal (PaperLib.ProbabilityTheory.ouKernelPDF σ u x) *
            ENNReal.ofReal (‖h x‖ ^ 2) ∂ν ∂volume := by
      have h_aem : AEMeasurable (fun u ↦ ENNReal.ofReal (γd u)⁻¹ *
          ∫⁻ x, ENNReal.ofReal (PaperLib.ProbabilityTheory.ouKernelPDF σ u x) *
            ENNReal.ofReal (‖h x‖ ^ 2) ∂ν)
          (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianDensity d x)) :=
        (((measurable_stdGaussianDensity d).inv.ennreal_ofReal.aemeasurable.mul
          h_ae_meas_pair.lintegral_prod_right').mono_ac (withDensity_absolutelyContinuous _ _))
      dsimp [γ]
      rw [stdGaussianMeasure_eq_withDensity d,
        lintegral_withDensity_eq_lintegral_mul₀'
          (measurable_stdGaussianDensity d).aemeasurable.ennreal_ofReal h_aem]
      refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
      change ENNReal.ofReal (γd u) * (ENNReal.ofReal (γd u)⁻¹ *
        ∫⁻ x, ENNReal.ofReal (PaperLib.ProbabilityTheory.ouKernelPDF σ u x) *
          ENNReal.ofReal (‖h x‖ ^ 2) ∂ν) = _
      rw [← mul_assoc, ← ENNReal.ofReal_mul (stdGaussianDensity_nonneg d u),
        mul_inv_cancel₀ (stdGaussianDensity_pos d u).ne', ENNReal.ofReal_one, one_mul]
    have h_step3 :
        ∫⁻ u, ∫⁻ x, ENNReal.ofReal (PaperLib.ProbabilityTheory.ouKernelPDF σ u x) *
            ENNReal.ofReal (‖h x‖ ^ 2) ∂ν ∂volume =
          ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) ∂ν := by
      rw [lintegral_lintegral_swap h_ae_meas_pair]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [lintegral_mul_const _
        (PaperLib.ProbabilityTheory.continuous_ouKernelPDF_left σ x).measurable.ennreal_ofReal,
        lintegral_ouKernelPDF_left hσ_pos x, one_mul]
    have h_step4 : ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) ∂ν = gaussianRelFisherInfo d ν := by
      have h_aem_h2_γ : AEMeasurable (fun x ↦ ENNReal.ofReal (‖h x‖ ^ 2))
          (γ.withDensity fun x ↦ ENNReal.ofReal (ρ x)) := by
        rw [← hν]
        exact h_ae_meas_h2
      conv_lhs =>
        rw [hν, lintegral_withDensity_eq_lintegral_mul₀' hρ_meas_γ.ennreal_ofReal h_aem_h2_γ]
      rw [hI_eq, ofReal_integral_eq_lintegral_ofReal hint_I
          (ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _) (hρ_nn x))]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hρ_nn x)]
      congr 1
      dsimp [h]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
      by_cases h0 : ρ x = 0
      · simp [h0]
      · field_simp [h0]
    rw [ha2_eq] at h_step1
    exact h_step1.trans_eq (by rw [h_step2, h_step3, h_step4])
  have hfin_ρt : Integrable (fun u ↦ ‖fderiv ℝ ρt u‖ ^ 2 / ρt u) γ := by
    have h_lt : ∫⁻ u, ENNReal.ofReal (‖fderiv ℝ ρt u‖ ^ 2 / ρt u) ∂γ < ⊤ :=
      lt_of_le_of_lt htonelli_le
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hI))
    have h_meas : AEStronglyMeasurable (fun u ↦ ‖fderiv ℝ ρt u‖ ^ 2 / ρt u) γ :=
      (((measurable_fderiv ℝ ρt).norm.pow_const 2).div
        hρt_diff.continuous.measurable).aestronglyMeasurable
    refine ⟨h_meas, ?_⟩
    change ∫⁻ u, ‖‖fderiv ℝ ρt u‖ ^ 2 / ρt u‖ₑ ∂γ < ⊤
    have heq : (fun u ↦ ‖‖fderiv ℝ ρt u‖ ^ 2 / ρt u‖ₑ) =
        fun u ↦ ENNReal.ofReal (‖fderiv ℝ ρt u‖ ^ 2 / ρt u) := funext fun u ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hρt_nn u))]
    rwa [heq]
  rw [hou_eq_withDensity, gaussianRelFisherInfo_withDensity hρt_nn hρt_diff hfin_ρt,
    ofReal_integral_eq_lintegral_ofReal hfin_ρt
      (ae_of_all _ fun u ↦ div_nonneg (sq_nonneg _) (hρt_nn u))]
  exact htonelli_le

/-- Finite relative Fisher information is preserved along the Ornstein–Uhlenbeck flow
for `0 ≤ t`. -/
theorem gaussianRelFisherInfo_ouFlow_ne_top {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    gaussianRelFisherInfo d (ouFlow d t ν) ≠ ⊤ := by
  have h_enn := gaussianRelFisherInfo_ouFlow_le_ennreal (d := d) (ν := ν) ht
  exact (lt_of_le_of_lt h_enn
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hI))).ne

/-- Real-valued **Bakry–Émery exponential decay of relative Fisher information**:
if `gaussianRelFisherInfo d ν ≠ ⊤`, then for all `0 ≤ t`,
`(gaussianRelFisherInfo d (ouFlow d t ν)).toReal ≤ Real.exp (-2 * t) *
  (gaussianRelFisherInfo d ν).toReal`. -/
theorem gaussianRelFisherInfo_ouFlow_le {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianRelFisherInfo d (ouFlow d t ν)).toReal ≤
      Real.exp (-2 * t) * (gaussianRelFisherInfo d ν).toReal := by
  have h_enn := gaussianRelFisherInfo_ouFlow_le_ennreal (d := d) (ν := ν) ht
  have h_ne := gaussianRelFisherInfo_ouFlow_ne_top hI ht
  rw [← ENNReal.ofReal_toReal h_ne, ← ENNReal.ofReal_toReal hI,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)] at h_enn
  exact h_enn

end Papers.arxiv_2312_01368
