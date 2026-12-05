/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang, "A
   Novel Stochastic Interacting Particle-Field Algorithm for 3D Parabolic-Parabolic Keller-Segel
   Chemotaxis System", arXiv:2309.13554, https://arxiv.org/abs/2309.13554, DOI:
   https://doi.org/10.1007/s10915-025-02816-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Fourier Blowup Asymptotics for Self-Similar $|x|^{-2}$ and Dirac $\delta$ Profiles in 3D

Exact three-dimensional radial ball integrals and truncated Fourier frequency-box scaling bounds
distinguishing self-similar $\rho(x) \sim \|x\|^{-2}$ ($\hat{\rho}(\omega) \sim \|\omega\|^{-1}$)
singularities from Dirac-mass $\rho(x) \sim \delta(x)$ ($\hat{\rho}(\omega) \sim 1$) blowups in
the 3D Keller-Segel chemotaxis concentration field.

## Main declarations

* `Papers.«arxiv-2309.13554».invNormSqProfileIntegrand`,
  `Papers.«arxiv-2309.13554».deltaProfileIntegrand`: 3D Fourier concentration integrands
  $((\|\omega\|^2 + k^2)\|\omega\|)^{-1}$ and $(\|\omega\|^2 + k^2)^{-1}$.
* `Papers.«arxiv-2309.13554».integral_ball_invNormSqProfileIntegrand`,
  `Papers.«arxiv-2309.13554».integral_ball_deltaProfileIntegrand`: exact 3D ball integrals
  $2 \pi \ln(1 + R^2 / k^2)$ and $4 \pi (R - k \arctan(R / k))$.
* `Papers.«arxiv-2309.13554».sipfFreqBox`, `Papers.«arxiv-2309.13554».ball_subset_sipfFreqBox`,
  `Papers.«arxiv-2309.13554».sipfFreqBox_subset_closedBall`,
  `Papers.«arxiv-2309.13554».sipfFreqBox_subset_ball`: 3D truncated Fourier frequency box
  $[-\frac{\pi}{L}(\frac{H}{2} - 1), \frac{\pi}{L}\frac{H}{2}]^3$ and Euclidean ball inclusions.
* `Papers.«arxiv-2309.13554».integral_sipfFreqBox_invNormSq_bounds`,
  `Papers.«arxiv-2309.13554».integral_sipfFreqBox_invNormSq_log_bounds`,
  `Papers.«arxiv-2309.13554».integral_sipfFreqBox_delta_bounds`,
  `Papers.«arxiv-2309.13554».delta_dominates_invNormSq_asymptotic`: explicit two-sided
  $\Theta(\ln H)$ and $\Theta(H)$ bounds and ratio divergence as $H \to \infty$.

## Source correspondence

* `arXiv:2309.13554` (`TDKS-JSC-Final.tex`): Section 4.1 (Eqs. (35)–(37), lines 476-493).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_13554

open Filter InnerProductSpace MeasureTheory Metric Real Set TauCeti
open scoped Topology

/-! ### Part 1: Asymptotic Profile Integrands -/

/-- Three-dimensional Fourier integrand $((\|\omega\|^2 + k^2)\|\omega\|)^{-1}$ for the chemical
concentration at the origin associated with a self-similar profile $\rho(x) \sim \|x\|^{-2}$. -/
def invNormSqProfileIntegrand (k : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((‖ω‖ ^ 2 + k ^ 2) * ‖ω‖)⁻¹

/-- Defining formula for `invNormSqProfileIntegrand`. -/
@[simp, grind =]
theorem invNormSqProfileIntegrand_def (k : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    invNormSqProfileIntegrand k ω = ((‖ω‖ ^ 2 + k ^ 2) * ‖ω‖)⁻¹ := by
  rw [invNormSqProfileIntegrand]

/-- Three-dimensional Fourier integrand $(\|\omega\|^2 + k^2)^{-1}$ for the chemical concentration
at the origin associated with a Dirac-mass blowup profile $\rho(x) \sim \delta(x)$. -/
def deltaProfileIntegrand (k : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (‖ω‖ ^ 2 + k ^ 2)⁻¹

/-- Defining formula for `deltaProfileIntegrand`. -/
@[simp, grind =]
theorem deltaProfileIntegrand_def (k : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    deltaProfileIntegrand k ω = (‖ω‖ ^ 2 + k ^ 2)⁻¹ := by
  rw [deltaProfileIntegrand]

/-- Pointwise nonnegativity of `invNormSqProfileIntegrand`. -/
theorem invNormSqProfileIntegrand_nonneg (k : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ invNormSqProfileIntegrand k ω := by rw [invNormSqProfileIntegrand_def]; positivity

/-- Pointwise nonnegativity of `deltaProfileIntegrand`. -/
theorem deltaProfileIntegrand_nonneg (k : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ deltaProfileIntegrand k ω := by rw [deltaProfileIntegrand_def]; positivity

private lemma continuous_deltaProfileIntegrand {k : ℝ} (hk : k ≠ 0) :
    Continuous (deltaProfileIntegrand k) := by
  rw [show deltaProfileIntegrand k = fun ω : EuclideanSpace ℝ (Fin 3) ↦ (‖ω‖ ^ 2 + k ^ 2)⁻¹ from
    funext (deltaProfileIntegrand_def k)]
  exact ((continuous_norm.pow 2).add continuous_const).inv₀ fun ω ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hk)).ne'

/-! ### Part 2: Exact 3D Euclidean Ball Integrals -/

private lemma toSphere_volume_real_univ_fin_three :
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ).toReal = 4 * Real.pi := by
  have hgamma : Real.Gamma (3 / 2 : ℝ) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hpi : Real.pi ^ (3 / 2 : ℝ) = Real.pi * √Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  have hval : 2 * Real.pi ^ ((3 : ℕ) / 2 : ℝ) / Real.Gamma ((3 : ℕ) / 2 : ℝ) = 4 * Real.pi := by
    norm_num [hgamma, hpi]; field_simp [hsqrt]; ring
  rw [hval, ENNReal.toReal_ofReal (by positivity)]

private lemma ball_ae_eq_closedBall_fin_three (R : ℝ) :
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R : Set (EuclideanSpace ℝ (Fin 3))) =ᵐ[volume]
      Metric.closedBall 0 R :=
  ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall]; simp,
    by rw [Metric.closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume 0 R⟩

/-- Local integrability of `invNormSqProfileIntegrand k` on any 3D ball around `0` ($k > 0$). -/
theorem integrableOn_ball_invNormSqProfileIntegrand {k R : ℝ} (hk : 0 < k) :
    IntegrableOn (invNormSqProfileIntegrand k) (Metric.ball 0 R) volume := by
  have hrad_cont : Continuous fun s : ℝ ↦ s / (s ^ 2 + k ^ 2) :=
    continuous_id.div ((continuous_id.pow 2).add continuous_const) fun s ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos hk)).ne'
  have hIcc : IntegrableOn (fun s : ℝ ↦ s / (s ^ 2 + k ^ 2)) (Ioo 0 R) volume :=
    (hrad_cont.continuousOn.integrableOn_Icc (a := 0) (b := max R 0)).mono_set
      fun s hs ↦ ⟨hs.1.le, hs.2.le.trans (le_max_left R 0)⟩
  have hrad_int : IntegrableOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
      (((s ^ 2 + k ^ 2) * s)⁻¹ : ℝ)) (Ioo 0 R) volume :=
    hIcc.congr_fun (fun s hs ↦ by
      rw [finrank_euclideanSpace_fin, show (3 - 1 : ℕ) = 2 by rfl, smul_eq_mul]
      field_simp [(mem_Ioo.mp hs).1.ne']) measurableSet_Ioo
  refine ((TauCeti.integrableOn_fun_norm_sub_addHaar (f := fun s : ℝ ↦ ((s ^ 2 + k ^ 2) * s)⁻¹)
    (c := (0 : EuclideanSpace ℝ (Fin 3))) (r := R) (μ := volume)).mpr hrad_int).congr_fun
    (fun ω _ ↦ by simp [sub_zero, invNormSqProfileIntegrand_def]) measurableSet_ball

/-- Exact 3D ball integral $\int_{B(0, R)} ((\|\omega\|^2 + k^2)\|\omega\|)^{-1}\, d\omega =
2 \pi \ln(1 + R^2 / k^2)$ ($k > 0$, $R \ge 0$). -/
theorem integral_ball_invNormSqProfileIntegrand {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R) :
    (∫ ω in Metric.ball 0 R, invNormSqProfileIntegrand k ω) =
      2 * Real.pi * Real.log (1 + R ^ 2 / k ^ 2) := by
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo
    (integrableOn_ball_invNormSqProfileIntegrand hk), finrank_euclideanSpace_fin]
  have heq : ∀ s ∈ Ioo (0 : ℝ) R, s ^ (3 - 1) • (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      invNormSqProfileIntegrand k (s • (θ : _))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      (4 * Real.pi) * (s / (s ^ 2 + k ^ 2)) := fun s hs ↦ by
    have hs_pos : 0 < s := (mem_Ioo.mp hs).1
    simp_rw [show ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      invNormSqProfileIntegrand k (s • (θ : _)) = ((s ^ 2 + k ^ 2) * s)⁻¹ from fun θ ↦ by
        simp [invNormSqProfileIntegrand_def, norm_smul, norm_eq_of_mem_sphere θ,
          Real.norm_of_nonneg hs_pos.le],
      integral_const, Measure.real_def, toSphere_volume_real_univ_fin_three, smul_eq_mul,
      show (3 - 1 : ℕ) = 2 by rfl]; field_simp [hs_pos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Real.log (1 + s ^ 2 / k ^ 2)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) R, HasDerivAt F (s / (s ^ 2 + k ^ 2)) s := fun s _ ↦ by
    have hpos : 1 + s ^ 2 / k ^ 2 ≠ 0 := by positivity
    have hpos2 : s ^ 2 + k ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / k ^ 2) (2 * s / k ^ 2) s := by
      simpa using (((hasDerivAt_pow 2 s).div_const (k ^ 2)).const_add (1 : ℝ))
    exact ((h1.log hpos).const_mul (1 / 2 : ℝ)).congr_deriv (by
      field_simp [hk.ne', hpos, hpos2]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.div ((continuous_id.pow 2).add continuous_const) fun s ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos hk)).ne').intervalIntegrable 0 R)]
  simp only [F, sq, zero_div, add_zero, Real.log_one, mul_zero, sub_zero]; ring

/-- Local integrability of `deltaProfileIntegrand k` on any 3D ball around `0` ($k > 0$). -/
theorem integrableOn_ball_deltaProfileIntegrand {k R : ℝ} (hk : 0 < k) :
    IntegrableOn (deltaProfileIntegrand k) (Metric.ball 0 R) volume :=
  ((continuous_deltaProfileIntegrand hk.ne').continuousOn.integrableOn_compact
    (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall

/-- Exact 3D ball integral $\int_{B(0, R)} (\|\omega\|^2 + k^2)^{-1}\, d\omega =
4 \pi (R - k \arctan(R / k))$ ($k > 0$, $R \ge 0$). -/
theorem integral_ball_deltaProfileIntegrand {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R) :
    (∫ ω in Metric.ball 0 R, deltaProfileIntegrand k ω) =
      4 * Real.pi * (R - k * Real.arctan (R / k)) := by
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo
    (integrableOn_ball_deltaProfileIntegrand hk), finrank_euclideanSpace_fin]
  have heq : ∀ s ∈ Ioo (0 : ℝ) R, s ^ (3 - 1) • (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      deltaProfileIntegrand k (s • (θ : _))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      (4 * Real.pi) * (s ^ 2 / (s ^ 2 + k ^ 2)) := fun s hs ↦ by
    have hs_pos : 0 < s := (mem_Ioo.mp hs).1
    simp_rw [show ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      deltaProfileIntegrand k (s • (θ : _)) = (s ^ 2 + k ^ 2)⁻¹ from fun θ ↦ by
        simp [deltaProfileIntegrand_def, norm_smul, norm_eq_of_mem_sphere θ,
          Real.norm_of_nonneg hs_pos.le],
      integral_const, Measure.real_def, toSphere_volume_real_univ_fin_three, smul_eq_mul,
      show (3 - 1 : ℕ) = 2 by rfl]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul]
  let G : ℝ → ℝ := fun s ↦ s - k * Real.arctan (s / k)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) R, HasDerivAt G (s ^ 2 / (s ^ 2 + k ^ 2)) s := fun s _ ↦ by
    have hpos2 : s ^ 2 + k ^ 2 ≠ 0 := by positivity
    have hpos1 : 1 + (s / k) ^ 2 ≠ 0 := by positivity
    have hatan : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / k))
        ((1 / (1 + (s / k) ^ 2)) * (1 / k)) s := by
      simpa [Function.comp_def, one_div] using
        (Real.hasDerivAt_arctan (s / k)).comp s ((hasDerivAt_id s).div_const k)
    exact ((hasDerivAt_id s).sub (hatan.const_mul k)).congr_deriv (by
      field_simp [hk.ne', hpos1, hpos2]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_id.pow 2).div ((continuous_id.pow 2).add continuous_const) fun s ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos hk)).ne').intervalIntegrable 0 R)]
  simp [G]

/-! ### Part 3: Truncated 3D Fourier Frequency Box and Asymptotic Scaling -/

/-- Three-dimensional truncated discrete Fourier frequency cube
$[-\frac{\pi}{L}(\frac{H}{2} - 1), \frac{\pi}{L}\frac{H}{2}]^3 \subseteq \mathbb{R}^3$. -/
def sipfFreqBox (L : ℝ) (H : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ω | ∀ i, ω i ∈ Set.Icc (-(Real.pi / L * ((H : ℝ) / 2 - 1))) (Real.pi / L * ((H : ℝ) / 2))}

/-- Defining formula for `sipfFreqBox`. -/
theorem sipfFreqBox_def (L : ℝ) (H : ℕ) :
    sipfFreqBox L H = {ω | ∀ i, ω i ∈ Set.Icc (-(Real.pi / L * ((H : ℝ) / 2 - 1)))
      (Real.pi / L * ((H : ℝ) / 2))} := by rw [sipfFreqBox]

/-- Coordinate membership characterization of `sipfFreqBox`. -/
@[simp, grind =]
theorem mem_sipfFreqBox_iff {L : ℝ} {H : ℕ} {ω : EuclideanSpace ℝ (Fin 3)} :
    ω ∈ sipfFreqBox L H ↔
      ∀ i, ω i ∈ Set.Icc (-(Real.pi / L * ((H : ℝ) / 2 - 1))) (Real.pi / L * ((H : ℝ) / 2)) := by
  rw [sipfFreqBox, Set.mem_ofPred_eq]

/-- Borel measurability of `sipfFreqBox L H`. -/
theorem measurableSet_sipfFreqBox (L : ℝ) (H : ℕ) : MeasurableSet (sipfFreqBox L H) := by
  rw [show sipfFreqBox L H = ⋂ i : Fin 3, (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω i) ⁻¹'
    Set.Icc (-(Real.pi / L * ((H : ℝ) / 2 - 1))) (Real.pi / L * ((H : ℝ) / 2)) by ext; simp]
  exact (isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).measurableSet

/-- Inscribed open Euclidean ball inclusion for `sipfFreqBox L H` ($L > 0$). -/
theorem ball_subset_sipfFreqBox {L : ℝ} (hL : 0 < L) (H : ℕ) :
    Metric.ball 0 (Real.pi / L * ((H : ℝ) / 2 - 1)) ⊆ sipfFreqBox L H := by
  intro ω hω; rw [mem_sipfFreqBox_iff]; intro i
  have hnorm_ω : ‖ω‖ < Real.pi / L * ((H : ℝ) / 2 - 1) := by
    simpa [Metric.mem_ball, dist_zero_right] using hω
  have hi : |ω i| < Real.pi / L * ((H : ℝ) / 2 - 1) := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le ω i).trans_lt hnorm_ω
  exact ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2.le.trans
    (mul_le_mul_of_nonneg_left (by linarith) (div_pos Real.pi_pos hL).le)⟩

/-- Circumscribed closed Euclidean ball inclusion of exact corner radius
$\sqrt{3} \frac{\pi}{L} \frac{H}{2}$ for `sipfFreqBox L H` ($L > 0$). -/
theorem sipfFreqBox_subset_closedBall {L : ℝ} (hL : 0 < L) (H : ℕ) :
    sipfFreqBox L H ⊆ Metric.closedBall 0 (√3 * (Real.pi / L * ((H : ℝ) / 2))) := by
  intro ω hω; rw [mem_sipfFreqBox_iff] at hω
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos hL
  set M : ℝ := Real.pi / L * ((H : ℝ) / 2)
  have hM_nonneg : 0 ≤ M := by positivity
  have hcoord : ∀ i : Fin 3, ‖ω i‖ ^ 2 ≤ M ^ 2 := fun i ↦ by
    have hlow : -M ≤ ω i := by
      dsimp only [M]
      linarith [(hω i).1, mul_le_mul_of_nonneg_left
        (show (H : ℝ) / 2 - 1 ≤ (H : ℝ) / 2 by linarith) hpiL.le]
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hlow, (hω i).2⟩) 2
  have hsum : ∑ i : Fin 3, ‖ω i‖ ^ 2 ≤ 3 * M ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by norm_num)
  calc √(∑ i : Fin 3, ‖ω i‖ ^ 2) ≤ √(3 * M ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √3 * M := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hM_nonneg]

/-- Open Euclidean ball inclusion `sipfFreqBox L H ⊆ Metric.ball 0 (Real.pi / L * H)` ($L > 0$). -/
theorem sipfFreqBox_subset_ball {L : ℝ} (hL : 0 < L) (H : ℕ) :
    sipfFreqBox L H ⊆ Metric.ball 0 (Real.pi / L * (H : ℝ)) := by
  intro ω hω; have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos hL
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · have h0 := (mem_sipfFreqBox_iff.mp hω) 0
    simp only [Nat.cast_zero, zero_div, zero_sub, mul_neg, mul_one, neg_neg, mul_zero] at h0
    linarith [h0.1, h0.2]
  · have hclosed := sipfFreqBox_subset_closedBall hL H hω
    rw [Metric.mem_closedBall, dist_zero_right] at hclosed; rw [Metric.mem_ball, dist_zero_right]
    have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hsqrt3 : √3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    calc ‖ω‖ ≤ √3 * (Real.pi / L * ((H : ℝ) / 2)) := hclosed
      _ < 2 * (Real.pi / L * ((H : ℝ) / 2)) := mul_lt_mul_of_pos_right hsqrt3 (by positivity)
      _ = Real.pi / L * (H : ℝ) := by ring

/-- Integrability of `invNormSqProfileIntegrand k` on `sipfFreqBox L H` ($L > 0, k > 0$). -/
theorem integrableOn_sipfFreqBox_invNormSqProfileIntegrand {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    (H : ℕ) : IntegrableOn (invNormSqProfileIntegrand k) (sipfFreqBox L H) volume :=
  (integrableOn_ball_invNormSqProfileIntegrand hk).mono_set (sipfFreqBox_subset_ball hL H)

/-- Integrability of `deltaProfileIntegrand k` on `sipfFreqBox L H` ($L > 0, k > 0$). -/
theorem integrableOn_sipfFreqBox_deltaProfileIntegrand {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    (H : ℕ) : IntegrableOn (deltaProfileIntegrand k) (sipfFreqBox L H) volume :=
  (integrableOn_ball_deltaProfileIntegrand hk).mono_set (sipfFreqBox_subset_ball hL H)

/-- Explicit two-sided radial logarithmic bounds for `invNormSqProfileIntegrand k` over
`sipfFreqBox L H` ($L > 0$, $k > 0$, $H \ge 2$). -/
theorem integral_sipfFreqBox_invNormSq_bounds {L k : ℝ} (hL : 0 < L) (hk : 0 < k) {H : ℕ}
    (hH : 2 ≤ H) :
    2 * Real.pi * Real.log (1 + (Real.pi / L * ((H : ℝ) / 2 - 1)) ^ 2 / k ^ 2) ≤
        ∫ ω in sipfFreqBox L H, invNormSqProfileIntegrand k ω ∧
      (∫ ω in sipfFreqBox L H, invNormSqProfileIntegrand k ω) ≤
        2 * Real.pi * Real.log (1 + 3 * (Real.pi / L * ((H : ℝ) / 2)) ^ 2 / k ^ 2) := by
  set r_in : ℝ := Real.pi / L * ((H : ℝ) / 2 - 1)
  set r_out : ℝ := √3 * (Real.pi / L * ((H : ℝ) / 2))
  have hH2 : (2 : ℝ) ≤ H := Nat.ofNat_le_cast.mpr hH
  have hr_in : 0 ≤ r_in := mul_nonneg (div_pos Real.pi_pos hL).le (by linarith)
  have hr_out : 0 ≤ r_out := by positivity
  have hae := ball_ae_eq_closedBall_fin_three r_out
  refine ⟨?_, ?_⟩
  · rw [← integral_ball_invNormSqProfileIntegrand hk hr_in]
    exact setIntegral_mono_set (integrableOn_sipfFreqBox_invNormSqProfileIntegrand hL hk H)
      (ae_of_all _ fun ω ↦ invNormSqProfileIntegrand_nonneg k ω)
      (Filter.Eventually.of_forall (ball_subset_sipfFreqBox hL H))
  · have hsq : r_out ^ 2 = 3 * (Real.pi / L * ((H : ℝ) / 2)) ^ 2 := by
      dsimp only [r_out]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [← hsq, ← integral_ball_invNormSqProfileIntegrand hk hr_out, setIntegral_congr_set hae]
    exact setIntegral_mono_set
      ((integrableOn_congr_set_ae hae.symm).mpr (integrableOn_ball_invNormSqProfileIntegrand hk))
      (ae_of_all _ fun ω ↦ invNormSqProfileIntegrand_nonneg k ω)
      (Filter.Eventually.of_forall (sipfFreqBox_subset_closedBall hL H))

/-- Explicit $\Theta(\ln H)$ bounds with exact $4\pi \ln H$ leading term for
`invNormSqProfileIntegrand k` over `sipfFreqBox L H` ($L > 0$, $k > 0$, $H \ge 4$). -/
theorem integral_sipfFreqBox_invNormSq_log_bounds {L k : ℝ} (hL : 0 < L) (hk : 0 < k) {H : ℕ}
    (hH : 4 ≤ H) :
    4 * Real.pi * Real.log (H : ℝ) + 4 * Real.pi * Real.log (Real.pi / (4 * L * k)) ≤
        ∫ ω in sipfFreqBox L H, invNormSqProfileIntegrand k ω ∧
      (∫ ω in sipfFreqBox L H, invNormSqProfileIntegrand k ω) ≤
        4 * Real.pi * Real.log (H : ℝ) +
          2 * Real.pi * Real.log (1 / 4 + 3 * (Real.pi / (2 * L * k)) ^ 2) := by
  have hbounds := integral_sipfFreqBox_invNormSq_bounds hL hk (by omega : 2 ≤ H)
  have hH4 : (4 : ℝ) ≤ H := Nat.ofNat_le_cast.mpr hH
  have hH_pos : (0 : ℝ) < H := by linarith
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos hL
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left
      (show (H : ℝ) / 4 ≤ (H : ℝ) / 2 - 1 by linarith) hpiL.le
    have hrad : Real.pi / (4 * L * k) * (H : ℝ) ≤ (Real.pi / L * ((H : ℝ) / 2 - 1)) / k := by
      calc Real.pi / (4 * L * k) * (H : ℝ) = (Real.pi / L * ((H : ℝ) / 4)) / k := by ring
        _ ≤ (Real.pi / L * ((H : ℝ) / 2 - 1)) / k := div_le_div_of_nonneg_right h1 hk.le
    have hc_pos : 0 < Real.pi / (4 * L * k) := by positivity
    have hsq0 := pow_le_pow_left₀ (by positivity) hrad 2; rw [div_pow] at hsq0
    have hlog := Real.log_le_log (by positivity) (show (Real.pi / (4 * L * k) * (H : ℝ)) ^ 2 ≤
      1 + (Real.pi / L * ((H : ℝ) / 2 - 1)) ^ 2 / k ^ 2 by linarith)
    rw [Real.log_pow, Real.log_mul hc_pos.ne' hH_pos.ne'] at hlog
    linarith [hbounds.1, mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * Real.pi)]
  · set C : ℝ := 1 / 4 + 3 * (Real.pi / (2 * L * k)) ^ 2
    have hC_pos : 0 < C := by positivity
    have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (H : ℝ) ^ 2 := by nlinarith
    have hrew : 3 * (Real.pi / L * ((H : ℝ) / 2)) ^ 2 / k ^ 2 =
        3 * (Real.pi / (2 * L * k)) ^ 2 * (H : ℝ) ^ 2 := by field_simp [hL.ne', hk.ne']
    have hlog := Real.log_le_log (by positivity)
      (show 1 + 3 * (Real.pi / L * ((H : ℝ) / 2)) ^ 2 / k ^ 2 ≤ C * (H : ℝ) ^ 2 by
        dsimp only [C]; linarith)
    rw [Real.log_mul hC_pos.ne' (pow_ne_zero 2 hH_pos.ne'), Real.log_pow] at hlog
    linarith [hbounds.2, mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * Real.pi)]

/-- Explicit two-sided linear $\Theta(H)$ bounds for `deltaProfileIntegrand k` over
`sipfFreqBox L H` ($L > 0, k > 0$). -/
theorem integral_sipfFreqBox_delta_bounds {L k : ℝ} (hL : 0 < L) (hk : 0 < k) (H : ℕ) :
    (2 * Real.pi ^ 2 / L) * (H : ℝ) - 2 * Real.pi ^ 2 * (2 / L + k) ≤
        ∫ ω in sipfFreqBox L H, deltaProfileIntegrand k ω ∧
      (∫ ω in sipfFreqBox L H, deltaProfileIntegrand k ω) ≤
        (2 * √3 * Real.pi ^ 2 / L) * (H : ℝ) := by
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos hL
  refine ⟨?_, ?_⟩
  · by_cases hH : 2 ≤ H
    · set r_in : ℝ := Real.pi / L * ((H : ℝ) / 2 - 1)
      have hH2 : (2 : ℝ) ≤ H := Nat.ofNat_le_cast.mpr hH
      have hr_in : 0 ≤ r_in := mul_nonneg hpiL.le (by linarith)
      have hsub := setIntegral_mono_set (integrableOn_sipfFreqBox_deltaProfileIntegrand hL hk H)
        (ae_of_all _ fun ω ↦ deltaProfileIntegrand_nonneg k ω)
        (Filter.Eventually.of_forall (ball_subset_sipfFreqBox hL H))
      rw [integral_ball_deltaProfileIntegrand hk hr_in] at hsub
      have hatan := mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two (r_in / k)).le hk.le
      have halg : (2 * Real.pi ^ 2 / L) * (H : ℝ) - 2 * Real.pi ^ 2 * (2 / L + k) =
          4 * Real.pi * (r_in - k * (Real.pi / 2)) := by
        dsimp only [r_in]; field_simp [hL.ne']; ring
      linarith [mul_le_mul_of_nonneg_left (show r_in - k * (Real.pi / 2) ≤
        r_in - k * Real.arctan (r_in / k) by linarith) (by positivity : 0 ≤ 4 * Real.pi)]
    · have hH1 : (H : ℝ) ≤ 1 := by exact_mod_cast (by omega : H ≤ 1)
      have h1 : (2 * Real.pi ^ 2 / L) * (H : ℝ) ≤ 2 * Real.pi ^ 2 / L := by
        simpa using mul_le_mul_of_nonneg_left hH1 (by positivity : 0 ≤ 2 * Real.pi ^ 2 / L)
      have h3 : 1 / L ≤ 2 / L + k := by
        linarith [div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hL.le]
      have h2 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * Real.pi ^ 2)
      have hneg : (2 * Real.pi ^ 2 / L) * (H : ℝ) - 2 * Real.pi ^ 2 * (2 / L + k) ≤ 0 := by
        linarith [show 2 * Real.pi ^ 2 * (1 / L) = 2 * Real.pi ^ 2 / L by ring]
      exact hneg.trans (setIntegral_nonneg (measurableSet_sipfFreqBox L H) fun ω _ ↦
        deltaProfileIntegrand_nonneg k ω)
  · set r_out : ℝ := √3 * (Real.pi / L * ((H : ℝ) / 2))
    have hr_out : 0 ≤ r_out := by positivity
    have hae := ball_ae_eq_closedBall_fin_three r_out
    have hsup := setIntegral_mono_set
      ((integrableOn_congr_set_ae hae.symm).mpr (integrableOn_ball_deltaProfileIntegrand hk))
      (ae_of_all _ fun ω ↦ deltaProfileIntegrand_nonneg k ω)
      (Filter.Eventually.of_forall (sipfFreqBox_subset_closedBall hL H))
    rw [← setIntegral_congr_set hae, integral_ball_deltaProfileIntegrand hk hr_out] at hsup
    have hatan0 := mul_nonneg hk.le (Real.arctan_nonneg.mpr (div_nonneg hr_out hk.le))
    have h1 : 4 * Real.pi * (r_out - k * Real.arctan (r_out / k)) ≤ 4 * Real.pi * r_out :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 4 * Real.pi * r_out = (2 * √3 * Real.pi ^ 2 / L) * (H : ℝ) := by
      dsimp only [r_out]; field_simp [hL.ne']; ring
    linarith

/-- Asymptotic dominance of the $\delta$-type Fourier integral over the $\|x\|^{-2}$ self-similar
Fourier integral as $H \to \infty$, distinguishing $\Theta(H)$ from $\Theta(\ln H)$ growth. -/
theorem delta_dominates_invNormSq_asymptotic {L k : ℝ} (hL : 0 < L) (hk : 0 < k) :
    Tendsto (fun H : ℕ ↦ (∫ ω in sipfFreqBox L H, deltaProfileIntegrand k ω) /
      (∫ ω in sipfFreqBox L H, invNormSqProfileIntegrand k ω)) atTop atTop := by
  set c₁ : ℝ := 2 * Real.pi ^ 2 / L; set c₀ : ℝ := 2 * Real.pi ^ 2 * (2 / L + k)
  set d₂ : ℝ := max 0 (2 * Real.pi * Real.log (1 / 4 + 3 * (Real.pi / (2 * L * k)) ^ 2))
  have hc₁_pos : 0 < c₁ := by positivity
  set K : ℝ := (c₁ / 2) / (8 * Real.pi + d₂)
  have hsqrt_top : Tendsto (fun H : ℕ ↦ K * √(H : ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hsqrt_top
  obtain ⟨H₀, hH₀⟩ := exists_nat_gt (max 4 (2 * c₀ / c₁))
  filter_upwards [eventually_ge_atTop H₀] with H hH
  have hH_real : max 4 (2 * c₀ / c₁) < (H : ℝ) := hH₀.trans_le (Nat.cast_le.mpr hH)
  have hH4r : (4 : ℝ) < H := (le_max_left _ _).trans_lt hH_real
  have hH4 : 4 ≤ H := by exact_mod_cast hH4r.le
  have hH_pos : (0 : ℝ) < H := by linarith
  have hsqrtH_ge1 : 1 ≤ √(H : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hnum : c₁ / 2 * (H : ℝ) ≤ ∫ ω in sipfFreqBox L H, deltaProfileIntegrand k ω := by
    linarith [(integral_sipfFreqBox_delta_bounds hL hk H).1,
      (div_le_iff₀ hc₁_pos).mp ((le_max_right 4 (2 * c₀ / c₁)).trans hH_real.le)]
  have hden_pos : 0 < ∫ ω in sipfFreqBox L H, invNormSqProfileIntegrand k ω := by
    have hb := (integral_sipfFreqBox_invNormSq_bounds hL hk (by omega : 2 ≤ H)).1
    have hr_pos := mul_pos (div_pos Real.pi_pos hL) (show 0 < (H : ℝ) / 2 - 1 by linarith)
    have hlog_pos := Real.log_pos (show 1 < 1 + (Real.pi / L * ((H : ℝ) / 2 - 1)) ^ 2 / k ^ 2 by
      linarith [div_pos (sq_pos_of_pos hr_pos) (sq_pos_of_pos hk)])
    nlinarith [hb, Real.pi_pos]
  have hden_le : (∫ ω in sipfFreqBox L H, invNormSqProfileIntegrand k ω) ≤
      (8 * Real.pi + d₂) * √(H : ℝ) := by
    have hlogb := (integral_sipfFreqBox_invNormSq_log_bounds hL hk hH4).2
    have hrp := Real.log_le_rpow_div hH_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at hrp
    have hlog_sqrt : 4 * Real.pi * Real.log (H : ℝ) ≤ 8 * Real.pi * √(H : ℝ) :=
      (mul_le_mul_of_nonneg_left (by linarith : Real.log (H : ℝ) ≤ 2 * √(H : ℝ))
        (by positivity : 0 ≤ 4 * Real.pi)).trans_eq (by ring)
    have hd2_le : 2 * Real.pi * Real.log (1 / 4 + 3 * (Real.pi / (2 * L * k)) ^ 2) ≤
        d₂ * √(H : ℝ) :=
      (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left 0 _) hsqrtH_ge1)
    linarith
  have hsqrtH_pos : 0 < √(H : ℝ) := Real.sqrt_pos.mpr hH_pos
  have hd_pos : 0 < 8 * Real.pi + d₂ := by positivity
  calc K * √(H : ℝ) = (c₁ / 2 * (H : ℝ)) / ((8 * Real.pi + d₂) * √(H : ℝ)) := by
        dsimp only [K]; field_simp [hd_pos.ne', hsqrtH_pos.ne']; rw [Real.sq_sqrt hH_pos.le]
    _ ≤ (c₁ / 2 * (H : ℝ)) / (∫ ω in sipfFreqBox L H, invNormSqProfileIntegrand k ω) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ ≤ (∫ ω in sipfFreqBox L H, deltaProfileIntegrand k ω) /
          (∫ ω in sipfFreqBox L H, invNormSqProfileIntegrand k ω) :=
        div_le_div_of_nonneg_right hnum hden_pos.le

end Papers.arxiv_2309_13554
