module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ghattassi, Nader Masmoudi, Eliot
   Pacherie, "Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in
   Large Corridors", arXiv:2310.06449, https://arxiv.org/abs/2310.06449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2310_06449.LinearSymbol
public import Papers.arxiv_2310_06449.WeightedDuhamel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Viscous Fourier Symbol Diagonalization and Uniform Boundary-Value Estimates

Spectral diagonalization of $A_\sigma(\xi)$ ($\sigma \ge 0$), uniform ellipticity of
$\theta_\sigma(\xi)$, uniform-in-$(\sigma, T)$ lower bounds on $D_\sigma(\xi)$, and homogeneous
and inhomogeneous viscous BVP estimates under standard Lean axioms (`arXiv:2310.06449v1`, Sec. 4.1,
`PaperStabGMP.tex:1135-1272`).
-/
public section
noncomputable section
namespace Papers.arxiv_2310_06449
open Complex Filter Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal Topology

private lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma cont0 : Continuous (fun ξ : Plane ↦ ξ 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
private lemma drv_ofReal (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp
private lemma drv_cexp (a b : ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ cexp (a * (s : ℂ) + b))
    (a * cexp (a * (t : ℂ) + b)) t := by
  convert (((drv_ofReal t).const_mul a).add_const b).cexp using 1; ring
private lemma prim_Icc {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, f s) (f t) t ∧
      HasDerivAt (fun r ↦ ∫ s in r..T, f s) (-f t) t := by
  have hi := hf.intervalIntegrable_of_Icc (μ := volume) hT.le
  have hn := Icc_mem_nhds ht.1 ht.2
  have hm : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) T)) :=
    hf.aestronglyMeasurable measurableSet_Icc
  exact ⟨intervalIntegral.integral_hasDerivAt_right (hi.mono_set (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2.le))
    ⟨Icc 0 T, hn, hm⟩ (hf.continuousAt hn), intervalIntegral.integral_hasDerivAt_left (hi.mono_set
      (by rw [uIcc_of_le ht.2.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_left ht.1.le))
    ⟨Icc 0 T, hn, hm⟩ (hf.continuousAt hn)⟩
private lemma hexp_conj (z : ℂ) : star (cexp z) = cexp (star z) := (Complex.exp_conj z).symm
private lemma sat_pos {r b : ℝ} (h0 : 0 < b) (h : b < r / 2) : 0 < saturation r b := by
  rw [saturation_def]; linarith
private lemma plane_zero_le (ξ : Plane) : |ξ 0| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
private lemma xi_r_pos {ξ : Plane} (hξ : ξ ≠ 0) {σ : ℝ} (hσ : 0 ≤ σ) : 0 < ‖ξ‖ + σ * ‖ξ‖ ^ 2 :=
  add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hξ) (by positivity)
private lemma mv_drv (M : Matrix (Fin 2) (Fin 2) ℂ) {f0 f1 : ℝ → ℂ} {d0 d1 : ℂ} {t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) :
    HasDerivAt (fun s ↦ M *ᵥ ![f0 s, f1 s]) (M *ᵥ ![d0, d1]) t := by
  rw [hasDerivAt_pi]; intro i; simp only [mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]; exact (h0.const_mul (M i 0)).add (h1.const_mul _)

/-! ### Explicit right-half-plane complex square root -/
/-- Principal right-half-plane square root with $\mathrm{Re}\,\sqrt{z} \ge 0$. -/
def sqrtRightHalf (z : ℂ) : ℂ := ⟨Real.sqrt ((‖z‖ + z.re) / 2),
  (if 0 ≤ z.im then 1 else -1) * Real.sqrt ((‖z‖ - z.re) / 2)⟩
@[simp] theorem sqrtRightHalf_re (z : ℂ) :
    (sqrtRightHalf z).re = Real.sqrt ((‖z‖ + z.re) / 2) := by rw [sqrtRightHalf]
@[simp] theorem sqrtRightHalf_im (z : ℂ) : (sqrtRightHalf z).im =
    (if 0 ≤ z.im then 1 else -1) * Real.sqrt ((‖z‖ - z.re) / 2) := by rw [sqrtRightHalf]
@[simp] theorem sqrtRightHalf_zero : sqrtRightHalf 0 = 0 := by apply Complex.ext <;> simp
theorem sqrtRightHalf_re_nonneg (z : ℂ) : 0 ≤ (sqrtRightHalf z).re := Real.sqrt_nonneg _
theorem sqrt_re_le_sqrtRightHalf_re (z : ℂ) : Real.sqrt z.re ≤ (sqrtRightHalf z).re :=
  Real.sqrt_le_sqrt (by linarith [(le_abs_self z.re).trans (Complex.abs_re_le_norm z)])
private lemma norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  have h := (Complex.normSq_eq_norm_sq z).symm; rw [Complex.normSq_apply] at h; nlinarith
private lemma sqrtRH_sq (z : ℂ) :
    ((if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)) ^ 2 = (‖z‖ - z.re) / 2 ∧
      Real.sqrt ((‖z‖ + z.re) / 2) ^ 2 = (‖z‖ + z.re) / 2 := by
  obtain ⟨_, _⟩ := abs_le.mp (Complex.abs_re_le_norm z)
  have hs : (if 0 ≤ z.im then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  exact ⟨by rw [mul_pow, hs, one_mul, Real.sq_sqrt (by linarith)], Real.sq_sqrt (by linarith)⟩
theorem sqrtRightHalf_sq (z : ℂ) : sqrtRightHalf z ^ 2 = z := by
  obtain ⟨_, _⟩ := abs_le.mp (Complex.abs_re_le_norm z); obtain ⟨h1, h2⟩ := sqrtRH_sq z
  apply Complex.ext
  · simp only [sq, Complex.mul_re, sqrtRightHalf_re, sqrtRightHalf_im]; linear_combination h2 - h1
  · simp only [sq, Complex.mul_im, sqrtRightHalf_re, sqrtRightHalf_im]
    let s : ℝ := if 0 ≤ z.im then 1 else -1
    have hp : (‖z‖ + z.re) / 2 * ((‖z‖ - z.re) / 2) = (z.im / 2) ^ 2 := by
      linear_combination (norm_sq_re_im z) / 4
    rw [show _ * (s * _) + s * _ * _ = 2 * s * (Real.sqrt ((‖z‖ + z.re) / 2) *
        Real.sqrt ((‖z‖ - z.re) / 2)) by ring, ← Real.sqrt_mul (by linarith), hp,
      Real.sqrt_sq_eq_abs, abs_div, abs_two]
    dsimp [s]; split_ifs with h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg (not_le.mp h)]] <;> ring
theorem norm_sqrtRightHalf (z : ℂ) : ‖sqrtRightHalf z‖ = Real.sqrt ‖z‖ := by
  obtain ⟨h1, h2⟩ := sqrtRH_sq z; rw [← Real.sqrt_sq (norm_nonneg (sqrtRightHalf z))]; congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sqrtRightHalf_re, sqrtRightHalf_im]
  linear_combination h2 + h1
theorem sqrtRightHalf_ofReal {r : ℝ} (hr : 0 ≤ r) :
    sqrtRightHalf (r : ℂ) = (Real.sqrt r : ℂ) := by
  apply Complex.ext <;> simp [sqrtRightHalf, Complex.norm_real, Real.norm_of_nonneg hr]
theorem star_sqrtRightHalf {z : ℂ} (hz : 0 ≤ z.re) :
    star (sqrtRightHalf z) = sqrtRightHalf (star z) := by
  apply Complex.ext; · simp [RCLike.star_def]
  simp only [RCLike.star_def, Complex.conj_im, Complex.conj_re, Complex.norm_conj, sqrtRightHalf_im]
  rcases lt_trichotomy z.im 0 with h | h | h
  · split_ifs <;> linarith
  · have hn : ‖z‖ = z.re := (sq_eq_sq₀ (norm_nonneg z) hz).mp (by nlinarith [norm_sq_re_im z, h])
    simp [h, hn]
  · split_ifs <;> linarith
theorem continuousOn_sqrtRightHalf : ContinuousOn sqrtRightHalf {z : ℂ | 0 ≤ z.re} := by
  intro z (hz : 0 ≤ z.re); suffices ContinuousAt sqrtRightHalf z from this.continuousWithinAt
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [ContinuousAt, sqrtRightHalf_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hc : ContinuousAt (fun w : ℂ ↦ Real.sqrt ‖w‖) 0 := by fun_prop
    rw [ContinuousAt, norm_zero, Real.sqrt_zero] at hc
    exact hc.congr fun w ↦ (norm_sqrtRightHalf w).symm
  · let u : ℂ → ℝ := fun w ↦ Real.sqrt ((‖w‖ + w.re) / 2)
    have hzpos : 0 < ‖z‖ + z.re := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hz0) hz
    have huz : 0 < u z := Real.sqrt_pos.mpr (half_pos hzpos)
    refine (by dsimp [u]; fun_prop (disch := exact mul_ne_zero two_ne_zero huz.ne') :
      ContinuousAt (fun w ↦ (u w : ℂ) + ((w.im / (2 * u w) : ℝ) : ℂ) * I) z).congr
      (Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const
        (continuous_norm.add Complex.continuous_re)).mem_nhds hzpos) fun w hw ↦ ?_)
    have huw : 0 < u w := Real.sqrt_pos.mpr (half_pos hw)
    have him := congr_arg Complex.im (sqrtRightHalf_sq w)
    simp only [sq, Complex.mul_im, sqrtRightHalf_re] at him
    have him_eq : (sqrtRightHalf w).im = w.im / (2 * u w) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero huw.ne')]; dsimp [u]; linarith
    calc _ = ↑(sqrtRightHalf w).re + ↑(sqrtRightHalf w).im * I := by
          dsimp [u]; rw [sqrtRightHalf_re, him_eq]
      _ = sqrtRightHalf w := Complex.re_add_im _

/-! ### Viscous characteristic frequency $\theta_\sigma(\xi)$ and uniform ellipticity -/
/-- Complex radicand inside $\theta_\sigma(\xi) = 2\sqrt{\cdots}$ for viscosity $\sigma$. -/
def thetaSigmaRadicand (ρm ρbar σ : ℝ) (ξ : Plane) : ℂ :=
  ((saturation ρm ρbar * ρbar * ‖ξ‖ ^ 2 - ρbar ^ 2 * ξ 0 ^ 2 + σ ^ 2 * ‖ξ‖ ^ 4 : ℝ) : ℂ) +
    2 * I * ((σ * ρbar * ξ 0 * ‖ξ‖ ^ 2 : ℝ) : ℂ)
private lemma re_im_add_two_I (a b : ℝ) :
    ((a : ℂ) + 2 * I * (b : ℂ)).re = a ∧ ((a : ℂ) + 2 * I * (b : ℂ)).im = 2 * b := by
  constructor <;> simp [mul_assoc]
@[simp] theorem thetaSigmaRadicand_re (ρm ρbar σ : ℝ) (ξ : Plane) :
    (thetaSigmaRadicand ρm ρbar σ ξ).re = saturation ρm ρbar * ρbar * ‖ξ‖ ^ 2 -
      ρbar ^ 2 * ξ 0 ^ 2 + σ ^ 2 * ‖ξ‖ ^ 4 := (re_im_add_two_I _ _).1
@[simp] theorem thetaSigmaRadicand_im (ρm ρbar σ : ℝ) (ξ : Plane) :
    (thetaSigmaRadicand ρm ρbar σ ξ).im = 2 * (σ * ρbar * ξ 0 * ‖ξ‖ ^ 2) :=
  (re_im_add_two_I _ _).2
theorem thetaSigmaRadicand_eq_sub_sq (ρm ρbar σ : ℝ) (ξ : Plane) :
    thetaSigmaRadicand ρm ρbar σ ξ = ((saturation ρm ρbar * ρbar * ‖ξ‖ ^ 2 : ℝ) : ℂ) -
      ((ρbar : ℂ) * (ξ 0 : ℂ) - I * (σ : ℂ) * (‖ξ‖ : ℂ) ^ 2) ^ 2 := by
  rw [thetaSigmaRadicand]; push_cast; ring_nf; rw [I_sq]; ring
theorem thetaSigmaRadicand_re_eq {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (σ : ℝ)
    (ξ : Plane) : (thetaSigmaRadicand ρm ρbar σ ξ).re =
      (thetaFreq ρm ρbar ξ / 2) ^ 2 + (σ * ‖ξ‖ ^ 2) ^ 2 := by
  rw [thetaSigmaRadicand_re]; linarith [thetaFreq_sq_add_four_mul_sq hρ₀ hρ ξ,
    show (σ * ‖ξ‖ ^ 2) ^ 2 = σ ^ 2 * ‖ξ‖ ^ 4 by ring]
theorem thetaSigmaRadicand_re_nonneg {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2)
    (σ : ℝ) (ξ : Plane) : 0 ≤ (thetaSigmaRadicand ρm ρbar σ ξ).re := by
  have hfsub : 0 ≤ saturation ρm ρbar - ρbar := by rw [saturation_def]; linarith
  have hfsat : 0 ≤ saturation ρm ρbar := by linarith
  rw [thetaSigmaRadicand_re, show ‖ξ‖ ^ 4 = (‖ξ‖ ^ 2) ^ 2 by ring, plane_norm_sq,
    show saturation ρm ρbar * ρbar * (ξ 0 ^ 2 + ξ 1 ^ 2) - ρbar ^ 2 * ξ 0 ^ 2 +
      σ ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) ^ 2 = ρbar * (saturation ρm ρbar - ρbar) * ξ 0 ^ 2 +
      ρbar * saturation ρm ρbar * ξ 1 ^ 2 + σ ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) ^ 2 by ring]; positivity
theorem star_thetaSigmaRadicand (ρm ρbar σ : ℝ) (ξ : Plane) :
    star (thetaSigmaRadicand ρm ρbar σ ξ) = thetaSigmaRadicand ρm ρbar σ (-ξ) := by
  apply Complex.ext <;> simp [RCLike.star_def]
/-- Viscous characteristic frequency $\theta_\sigma(\xi) = 2\,\mathrm{sqrtRightHalf}(\cdots)$. -/
def thetaSigma (ρm ρbar σ : ℝ) (ξ : Plane) : ℂ :=
  2 * sqrtRightHalf (thetaSigmaRadicand ρm ρbar σ ξ)
@[simp] theorem thetaSigma_zero (ρm ρbar σ : ℝ) : thetaSigma ρm ρbar σ 0 = 0 := by
  simp [thetaSigma, thetaSigmaRadicand]
theorem thetaSigma_sq (ρm ρbar σ : ℝ) (ξ : Plane) :
    thetaSigma ρm ρbar σ ξ ^ 2 = 4 * thetaSigmaRadicand ρm ρbar σ ξ := by
  rw [thetaSigma, mul_pow, sqrtRightHalf_sq]; ring
theorem thetaSigma_re_nonneg (ρm ρbar σ : ℝ) (ξ : Plane) : 0 ≤ (thetaSigma ρm ρbar σ ξ).re := by
  rw [thetaSigma, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  exact mul_nonneg zero_le_two (sqrtRightHalf_re_nonneg _)
theorem thetaSigma_zero_visc {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2) (ξ : Plane) :
    thetaSigma ρm ρbar 0 ξ = (thetaFreq ρm ρbar ξ : ℂ) := by
  have hrad := thetaSigmaRadicand_re_nonneg hρ₀ hρ 0 ξ
  rw [thetaSigmaRadicand_re, zero_pow two_ne_zero, zero_mul, add_zero] at hrad
  simp only [thetaSigma, thetaSigmaRadicand, zero_pow two_ne_zero, zero_mul, add_zero, mul_zero,
    Complex.ofReal_zero]; rw [sqrtRightHalf_ofReal hrad, thetaFreq_def]; push_cast; rfl
theorem star_thetaSigma {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2) (σ : ℝ) (ξ : Plane) :
    star (thetaSigma ρm ρbar σ ξ) = thetaSigma ρm ρbar σ (-ξ) := by
  rw [thetaSigma, star_mul', star_ofNat,
    star_sqrtRightHalf (thetaSigmaRadicand_re_nonneg hρ₀ hρ σ ξ), star_thetaSigmaRadicand]; rfl
theorem continuous_thetaSigma {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2) (σ : ℝ) :
    Continuous (thetaSigma ρm ρbar σ) :=
  have := cont0; continuous_const.mul (continuousOn_sqrtRightHalf.comp_continuous
    (by rw [funext (thetaSigmaRadicand_eq_sub_sq ρm ρbar σ)]; fun_prop)
    (thetaSigmaRadicand_re_nonneg hρ₀ hρ σ))
/-- Explicit $\sigma$-independent lower ellipticity constant for $\mathrm{Re}\,\theta_\sigma$. -/
def viscousThetaLower (ρm ρbar : ℝ) : ℝ := min (thetaLowerConst ρm ρbar / 2) 1
theorem viscousThetaLower_pos {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    0 < viscousThetaLower ρm ρbar := lt_min (half_pos (thetaLowerConst_pos hρ₀ hρ)) zero_lt_one
theorem viscousThetaLower_mul_le_re {ρm ρbar σ : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (ξ : Plane) :
    viscousThetaLower ρm ρbar * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ≤ (thetaSigma ρm ρbar σ ξ).re := by
  let L := viscousThetaLower ρm ρbar; have hL0 := (viscousThetaLower_pos hρ₀ hρ).le
  have h1 : L * ‖ξ‖ ≤ thetaFreq ρm ρbar ξ / 2 := by
    have : L ≤ thetaLowerConst ρm ρbar / 2 := min_le_left _ _
    nlinarith [thetaLowerConst_mul_norm_le hρ₀ hρ ξ, norm_nonneg ξ]
  have h2 : L * (σ * ‖ξ‖ ^ 2) ≤ σ * ‖ξ‖ ^ 2 :=
    mul_le_of_le_one_left (by positivity) (min_le_right _ _)
  have hrad : (L / 2 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) ^ 2 ≤ (thetaSigmaRadicand ρm ρbar σ ξ).re := by
    rw [thetaSigmaRadicand_re_eq hρ₀ hρ σ ξ]; nlinarith [sq_nonneg (L * ‖ξ‖ - L * (σ * ‖ξ‖ ^ 2)),
      mul_le_mul h1 h1 (by positivity) (div_nonneg (thetaFreq_nonneg ρm ρbar ξ) zero_le_two),
      mul_le_mul h2 h2 (by positivity) (by positivity)]
  have hsq := (Real.sqrt_le_sqrt hrad).trans (sqrt_re_le_sqrtRightHalf_re _)
  rw [Real.sqrt_sq (by positivity)] at hsq
  rw [thetaSigma, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  dsimp [L] at hsq; linarith
theorem thetaSigma_ne_zero {ρm ρbar σ : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (hσ : 0 ≤ σ)
    {ξ : Plane} (hξ : ξ ≠ 0) : thetaSigma ρm ρbar σ ξ ≠ 0 := fun h0 ↦ by
  have := mul_pos (viscousThetaLower_pos hρ₀ hρ) (xi_r_pos hξ hσ)
  have := viscousThetaLower_mul_le_re hρ₀ hρ hσ ξ; rw [h0, Complex.zero_re] at this; linarith
/-- Explicit $\sigma$-independent upper constant for $\|\theta_\sigma(\xi)\|$. -/
def viscousThetaUpper (ρm ρbar : ℝ) : ℝ :=
  2 * max (1 / (2 * thetaLowerConst ρm ρbar)) (ρbar + 1)
theorem viscousThetaUpper_pos {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (_hρ : ρbar < ρm / 2) :
    0 < viscousThetaUpper ρm ρbar :=
  mul_pos zero_lt_two (lt_of_lt_of_le (by linarith) (le_max_right _ _))
theorem norm_thetaSigma_le {ρm ρbar σ : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (hσ : 0 ≤ σ)
    (ξ : Plane) : ‖thetaSigma ρm ρbar σ ξ‖ ≤ viscousThetaUpper ρm ρbar * (‖ξ‖ + σ * ‖ξ‖ ^ 2) := by
  let U := max (1 / (2 * thetaLowerConst ρm ρbar)) (ρbar + 1); have hc := thetaLowerConst_pos hρ₀ hρ
  have hU1 : 1 ≤ U := le_trans (by linarith) (le_max_right _ _)
  have hUρ : ρbar ≤ U := le_trans (by linarith) (le_max_right _ _)
  have hU_th : thetaFreq ρm ρbar ξ / 2 ≤ U * ‖ξ‖ := by
    have h0 := (le_div_iff₀ hc).mp (thetaFreq_le_norm_div_thetaLowerConst hρ₀ hρ ξ)
    have h1 : thetaFreq ρm ρbar ξ / 2 ≤ 1 / (2 * thetaLowerConst ρm ρbar) * ‖ξ‖ := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ zero_lt_two (by positivity)]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg ξ))
  set z := thetaSigmaRadicand ρm ρbar σ ξ
  have hzn : 0 ≤ z.re := thetaSigmaRadicand_re_nonneg hρ₀.le hρ.le σ ξ
  have htri : ‖z‖ ≤ z.re + |z.im| :=
    (Complex.re_add_im z ▸ norm_add_le _ _).trans_eq (by simp [abs_of_nonneg hzn])
  have him : |2 * (σ * ρbar * ξ 0 * ‖ξ‖ ^ 2)| ≤ 2 * U ^ 2 * ‖ξ‖ * (σ * ‖ξ‖ ^ 2) := by
    rw [show |2 * (σ * ρbar * ξ 0 * ‖ξ‖ ^ 2)| = 2 * ρbar * |ξ 0| * (σ * ‖ξ‖ ^ 2) by
      simp [abs_mul, abs_of_pos hρ₀, abs_of_nonneg hσ]; ring]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (plane_zero_le ξ)
      (by positivity)).trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg ξ)))
      (by positivity)
  have hrad : ‖z‖ ≤ (U * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) ^ 2 := by
    simp only [z, thetaSigmaRadicand_re_eq hρ₀ hρ σ ξ, thetaSigmaRadicand_im] at htri
    have := pow_le_pow_left₀ (div_nonneg (thetaFreq_nonneg ρm ρbar ξ) zero_le_two) hU_th 2
    have := pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity : 0 ≤ σ * ‖ξ‖ ^ 2) hU1) 2
    nlinarith [mul_nonneg (norm_nonneg ξ) (mul_nonneg hσ (sq_nonneg ‖ξ‖)),
      show (1 : ℝ) ≤ U ^ 2 by nlinarith]
  rw [thetaSigma, norm_mul, Complex.norm_ofNat, norm_sqrtRightHalf, viscousThetaUpper]
  have hsq := (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
  dsimp [U] at hsq; linarith
theorem exists_thetaSigma_re_bounds {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ c > 0, ∀ {σ : ℝ}, 0 ≤ σ → ∀ ξ : Plane,
      c * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ≤ (thetaSigma ρm ρbar σ ξ).re ∧
        (thetaSigma ρm ρbar σ ξ).re ≤ (1 / c) * (‖ξ‖ + σ * ‖ξ‖ ^ 2) := by
  let c := min (viscousThetaLower ρm ρbar) (viscousThetaUpper ρm ρbar)⁻¹
  have hc : 0 < c := lt_min (viscousThetaLower_pos hρ₀ hρ)
    (inv_pos.mpr (viscousThetaUpper_pos hρ₀ hρ))
  exact ⟨c, hc, fun {σ} hσ ξ ↦ ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _)
    (by positivity)).trans (viscousThetaLower_mul_le_re hρ₀ hρ hσ ξ), ((le_abs_self _).trans
    ((Complex.abs_re_le_norm _).trans (norm_thetaSigma_le hρ₀ hρ hσ ξ))).trans
    (mul_le_mul_of_nonneg_right (by rw [one_div]; simpa using inv_anti₀ hc (min_le_right _ _))
      (by positivity))⟩⟩

/-! ### Viscous Fourier symbol $A_\sigma(\xi)$, eigenvalues, and diagonalization -/
/-- Fourier symbol matrix $A_\sigma(\xi) \in M_2(\mathbb{C})$ of the viscous linearized system. -/
def linearSymbolSigma (ρm ρbar σ : ℝ) (ξ : Plane) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then
    if j = 0 then I * ((saturation ρm ρbar - 2 * ρbar : ℝ) : ℂ) * (ξ 0 : ℂ) -
      ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)
    else -(((ρbar * saturation ρm ρbar ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))
  else if j = 0 then -(((1 / saturation ρm ρbar : ℝ) : ℂ))
    else I * (saturation ρm ρbar : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)
@[simp] theorem linearSymbolSigma_apply (ρm ρbar σ : ℝ) (ξ : Plane) (i j : Fin 2) :
    linearSymbolSigma ρm ρbar σ ξ i j = if i = 0 then
      if j = 0 then I * ((saturation ρm ρbar - 2 * ρbar : ℝ) : ℂ) * (ξ 0 : ℂ) -
        ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)
      else -(((ρbar * saturation ρm ρbar ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))
    else if j = 0 then -(((1 / saturation ρm ρbar : ℝ) : ℂ))
      else I * (saturation ρm ρbar : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [linearSymbolSigma]; rfl
@[simp] theorem linearSymbolSigma_zero_visc (ρm ρbar : ℝ) (ξ : Plane) :
    linearSymbolSigma ρm ρbar 0 ξ = linearSymbol ρm ρbar ξ := by
  ext i j; rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
    simp [linearSymbolSigma_apply, linearSymbol_apply]
/-- First viscous eigenvalue $\lambda_{1,\sigma}(\xi)$ of $A_\sigma(\xi)$. -/
def lambda1Sigma (ρm ρbar σ : ℝ) (ξ : Plane) : ℂ := (1 / 2 : ℂ) *
  (-thetaSigma ρm ρbar σ ξ + 2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ))
/-- Second viscous eigenvalue $\lambda_{2,\sigma}(\xi)$ of $A_\sigma(\xi)$. -/
def lambda2Sigma (ρm ρbar σ : ℝ) (ξ : Plane) : ℂ := (1 / 2 : ℂ) *
  (thetaSigma ρm ρbar σ ξ + 2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ))
@[simp] theorem lambda1Sigma_re (ρm ρbar σ : ℝ) (ξ : Plane) :
    (lambda1Sigma ρm ρbar σ ξ).re = -(thetaSigma ρm ρbar σ ξ).re / 2 := by
  rw [lambda1Sigma]; simp; ring
@[simp] theorem lambda2Sigma_re (ρm ρbar σ : ℝ) (ξ : Plane) :
    (lambda2Sigma ρm ρbar σ ξ).re = (thetaSigma ρm ρbar σ ξ).re / 2 := by
  rw [lambda2Sigma]; simp; ring
theorem lambda1Sigma_sub_lambda2Sigma (ρm ρbar σ : ℝ) (ξ : Plane) :
    lambda1Sigma ρm ρbar σ ξ - lambda2Sigma ρm ρbar σ ξ = -thetaSigma ρm ρbar σ ξ := by
  rw [lambda1Sigma, lambda2Sigma]; ring
theorem lambda1Sigma_zero_visc {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2) (ξ : Plane) :
    lambda1Sigma ρm ρbar 0 ξ = lambda1 ρm ρbar ξ := by
  rw [lambda1Sigma, thetaSigma_zero_visc hρ₀ hρ, lambda1_def]
theorem lambda2Sigma_zero_visc {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2) (ξ : Plane) :
    lambda2Sigma ρm ρbar 0 ξ = lambda2 ρm ρbar ξ := by
  rw [lambda2Sigma, thetaSigma_zero_visc hρ₀ hρ, lambda2_def]
theorem star_lambda1Sigma {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2) (σ : ℝ)
    (ξ : Plane) : star (lambda1Sigma ρm ρbar σ ξ) = lambda1Sigma ρm ρbar σ (-ξ) := by
  rw [lambda1Sigma, lambda1Sigma]; simp [star_thetaSigma hρ₀ hρ σ ξ]
theorem star_lambda2Sigma {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2) (σ : ℝ)
    (ξ : Plane) : star (lambda2Sigma ρm ρbar σ ξ) = lambda2Sigma ρm ρbar σ (-ξ) := by
  rw [lambda2Sigma, lambda2Sigma]; simp [star_thetaSigma hρ₀ hρ σ ξ]
theorem continuous_lambda1Sigma {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2) (σ : ℝ) :
    Continuous (lambda1Sigma ρm ρbar σ) := by
  have := continuous_thetaSigma hρ₀ hρ σ; have := cont0
  rw [show lambda1Sigma ρm ρbar σ = fun ξ ↦ (1 / 2 : ℂ) * (-thetaSigma ρm ρbar σ ξ +
    2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ)) from
    funext fun _ ↦ by rw [lambda1Sigma]]; fun_prop
theorem continuous_lambda2Sigma {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2) (σ : ℝ) :
    Continuous (lambda2Sigma ρm ρbar σ) := by
  have := continuous_thetaSigma hρ₀ hρ σ; have := cont0
  rw [show lambda2Sigma ρm ρbar σ = fun ξ ↦ (1 / 2 : ℂ) * (thetaSigma ρm ρbar σ ξ +
    2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ)) from
    funext fun _ ↦ by rw [lambda2Sigma]]; fun_prop
/-- First viscous eigenvector $V_{1,\sigma}(\xi)$ of $A_\sigma(\xi)$. -/
def eigenVec1Sigma (ρm ρbar σ : ℝ) (ξ : Plane) : Fin 2 → ℂ := ![(saturation ρm ρbar : ℂ) *
  (thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)), 1]
/-- Second viscous eigenvector $V_{2,\sigma}(\xi)$ of $A_\sigma(\xi)$. -/
def eigenVec2Sigma (ρm ρbar σ : ℝ) (ξ : Plane) : Fin 2 → ℂ := ![(saturation ρm ρbar : ℂ) *
  (-thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)), 1]
/-- Viscous eigenvector matrix $P_\sigma(\xi) = (V_{1,\sigma}(\xi)\;\;V_{2,\sigma}(\xi))$. -/
def eigenMatrixSigma (ρm ρbar σ : ℝ) (ξ : Plane) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then eigenVec1Sigma ρm ρbar σ ξ i else eigenVec2Sigma ρm ρbar σ ξ i
@[simp] theorem eigenMatrixSigma_apply (ρm ρbar σ : ℝ) (ξ : Plane) (i j : Fin 2) :
    eigenMatrixSigma ρm ρbar σ ξ i j =
      if j = 0 then eigenVec1Sigma ρm ρbar σ ξ i else eigenVec2Sigma ρm ρbar σ ξ i := by
  rw [eigenMatrixSigma]; rfl
/-- Exact inverse $P_\sigma(\xi)^{-1} \in M_2(\mathbb{C})$ of `eigenMatrixSigma`. -/
def eigenMatrixInvSigma (ρm ρbar σ : ℝ) (ξ : Plane) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then
    if j = 0 then 1 / ((saturation ρm ρbar : ℂ) * thetaSigma ρm ρbar σ ξ)
    else (thetaSigma ρm ρbar σ ξ / 2 - I * (ρbar : ℂ) * (ξ 0 : ℂ) - ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) /
        thetaSigma ρm ρbar σ ξ
  else if j = 0 then -1 / ((saturation ρm ρbar : ℂ) * thetaSigma ρm ρbar σ ξ)
    else (thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) /
        thetaSigma ρm ρbar σ ξ
@[simp] theorem eigenMatrixInvSigma_apply (ρm ρbar σ : ℝ) (ξ : Plane) (i j : Fin 2) :
    eigenMatrixInvSigma ρm ρbar σ ξ i j = if i = 0 then
      if j = 0 then 1 / ((saturation ρm ρbar : ℂ) * thetaSigma ρm ρbar σ ξ)
      else (thetaSigma ρm ρbar σ ξ / 2 - I * (ρbar : ℂ) * (ξ 0 : ℂ) - ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) /
          thetaSigma ρm ρbar σ ξ
    else if j = 0 then -1 / ((saturation ρm ρbar : ℂ) * thetaSigma ρm ρbar σ ξ)
      else (thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) /
          thetaSigma ρm ρbar σ ξ := by rw [eigenMatrixInvSigma]; rfl
private lemma mv_eigen_aux {r b σ : ℝ} {ξ : Plane} (s : ℂ) (hs : s ^ 2 = 1)
    (hf : saturation r b ≠ 0) : let v : Fin 2 → ℂ := ![(saturation r b : ℂ) *
      (s * thetaSigma r b σ ξ / 2 + I * (b : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)), 1]
    linearSymbolSigma r b σ ξ *ᵥ v = ((1 / 2 : ℂ) * (-s * thetaSigma r b σ ξ +
      2 * I * ((saturation r b - b : ℝ) : ℂ) * (ξ 0 : ℂ))) • v := by
  have hf1 : (r : ℂ) - (b : ℂ) ≠ 0 := by exact_mod_cast (by rwa [saturation_def] at hf)
  have hsq : thetaSigma r b σ ξ ^ 2 = 4 * (((r : ℂ) - (b : ℂ)) * (b : ℂ) * (‖ξ‖ : ℂ) ^ 2 -
      (b : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2 + (σ : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 4 +
      2 * I * ((σ : ℂ) * (b : ℂ) * (ξ 0 : ℂ) * (‖ξ‖ : ℂ) ^ 2)) := by
    rw [thetaSigma_sq, thetaSigmaRadicand, saturation_def]; push_cast; rfl
  intro v; ext i; rcases fin2 i with rfl | rfl
  · simp [v, linearSymbolSigma_apply, mulVec, dotProduct]; ring_nf; rw [I_sq, hs]
    linear_combination (((r : ℂ) - (b : ℂ)) / 4) * hsq
  · simp [v, linearSymbolSigma_apply, mulVec, dotProduct]; field_simp [hf1]; ring
theorem linearSymbolSigma_mulVec_eigenVec1Sigma {ρm ρbar σ : ℝ} {ξ : Plane}
    (hf : saturation ρm ρbar ≠ 0) : linearSymbolSigma ρm ρbar σ ξ *ᵥ eigenVec1Sigma ρm ρbar σ ξ =
      lambda1Sigma ρm ρbar σ ξ • eigenVec1Sigma ρm ρbar σ ξ := by
  simpa [eigenVec1Sigma, lambda1Sigma] using mv_eigen_aux (σ := σ) (ξ := ξ) 1 (by norm_num) hf
theorem linearSymbolSigma_mulVec_eigenVec2Sigma {ρm ρbar σ : ℝ} {ξ : Plane}
    (hf : saturation ρm ρbar ≠ 0) : linearSymbolSigma ρm ρbar σ ξ *ᵥ eigenVec2Sigma ρm ρbar σ ξ =
      lambda2Sigma ρm ρbar σ ξ • eigenVec2Sigma ρm ρbar σ ξ := by
  simpa [eigenVec2Sigma, lambda2Sigma, neg_div] using
    mv_eigen_aux (σ := σ) (ξ := ξ) (-1) (by norm_num) hf
theorem eigenMatrixSigma_mul_inv {ρm ρbar σ : ℝ} {ξ : Plane} (hf : saturation ρm ρbar ≠ 0)
    (hθ : thetaSigma ρm ρbar σ ξ ≠ 0) :
    eigenMatrixSigma ρm ρbar σ ξ * eigenMatrixInvSigma ρm ρbar σ ξ = 1 := by
  have hf1 : (ρm : ℂ) - (ρbar : ℂ) ≠ 0 := by exact_mod_cast (by rwa [saturation_def] at hf)
  have hf2 : -(ρbar : ℂ) + (ρm : ℂ) ≠ 0 := fun h ↦ hf1 (by linear_combination h)
  ext i j; rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, eigenVec1Sigma, eigenVec2Sigma] <;>
    field_simp [hf1, hf2, hθ] <;> ring
theorem eigenMatrixInvSigma_mul {ρm ρbar σ : ℝ} {ξ : Plane} (hf : saturation ρm ρbar ≠ 0)
    (hθ : thetaSigma ρm ρbar σ ξ ≠ 0) :
    eigenMatrixInvSigma ρm ρbar σ ξ * eigenMatrixSigma ρm ρbar σ ξ = 1 :=
  mul_eq_one_comm.mp (eigenMatrixSigma_mul_inv hf hθ)
theorem linearSymbolSigma_eq_conj_diag {ρm ρbar σ : ℝ} {ξ : Plane}
    (hf : saturation ρm ρbar ≠ 0) (hθ : thetaSigma ρm ρbar σ ξ ≠ 0) :
    linearSymbolSigma ρm ρbar σ ξ = eigenMatrixSigma ρm ρbar σ ξ *
      Matrix.diagonal ![lambda1Sigma ρm ρbar σ ξ, lambda2Sigma ρm ρbar σ ξ] *
        eigenMatrixInvSigma ρm ρbar σ ξ := by
  have hAP : linearSymbolSigma ρm ρbar σ ξ * eigenMatrixSigma ρm ρbar σ ξ =
      eigenMatrixSigma ρm ρbar σ ξ *
        Matrix.diagonal ![lambda1Sigma ρm ρbar σ ξ, lambda2Sigma ρm ρbar σ ξ] := by
    ext i j; rcases fin2 j with rfl | rfl
    · simpa [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal, mul_comm]
        using congr_fun (linearSymbolSigma_mulVec_eigenVec1Sigma (σ := σ) (ξ := ξ) hf) i
    · simpa [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal, mul_comm]
        using congr_fun (linearSymbolSigma_mulVec_eigenVec2Sigma (σ := σ) (ξ := ξ) hf) i
  rw [← Matrix.mul_one (linearSymbolSigma ρm ρbar σ ξ), ← eigenMatrixSigma_mul_inv hf hθ,
    ← Matrix.mul_assoc, hAP]
private lemma symSigma_diag_mv {r b σ : ℝ} {ξ : Plane} (hf : saturation r b ≠ 0)
    (hθ : thetaSigma r b σ ξ ≠ 0) (v : Fin 2 → ℂ) :
    linearSymbolSigma r b σ ξ *ᵥ (eigenMatrixSigma r b σ ξ *ᵥ v) = eigenMatrixSigma r b σ ξ *ᵥ
      ![lambda1Sigma r b σ ξ * v 0, lambda2Sigma r b σ ξ * v 1] := by
  rw [linearSymbolSigma_eq_conj_diag hf hθ, mulVec_mulVec, Matrix.mul_assoc,
    eigenMatrixInvSigma_mul hf hθ, Matrix.mul_one, ← mulVec_mulVec]
  congr 1; ext j; rcases fin2 j with rfl | rfl <;> simp [mulVec, dotProduct, Matrix.diagonal]

/-! ### Uniform-in-$(\sigma, T)$ boundary determinant lower bound and viscous linear BVP -/
/-- Viscous BVP determinant $D_\sigma(\xi)$ on $[0, T]$. -/
def viscousDenom (ρm ρbar σ T : ℝ) (ξ : Plane) : ℂ := (saturation ρm ρbar : ℂ) *
  (thetaSigma ρm ρbar σ ξ / 2 * (1 + cexp (-thetaSigma ρm ρbar σ ξ * (T : ℂ))) +
    (((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) + I * (ρbar : ℂ) * (ξ 0 : ℂ)) *
      (1 - cexp (-thetaSigma ρm ρbar σ ξ * (T : ℂ))))
theorem star_viscousDenom {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2) (σ T : ℝ)
    (ξ : Plane) : star (viscousDenom ρm ρbar σ T ξ) = viscousDenom ρm ρbar σ T (-ξ) := by
  rw [viscousDenom, viscousDenom]; simp [hexp_conj, star_thetaSigma hρ₀ hρ σ ξ]
/-- Explicit $(\sigma, T)$-independent lower-bound constant for $\|D_\sigma(\xi)\|$. -/
def viscousDenomConst (ρm ρbar : ℝ) : ℝ :=
  let M₀ := max 1 ρbar / viscousThetaLower ρm ρbar; let δ₀ := 1 / (8 * (M₀ + 1))
  let γ₀ := viscousThetaLower ρm ρbar / viscousThetaUpper ρm ρbar * δ₀
  saturation ρm ρbar * min (5 / 8 * viscousThetaLower ρm ρbar)
    ((1 - Real.exp (-γ₀)) * (viscousThetaLower ρm ρbar / 2))
theorem viscousDenomConst_pos {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    0 < viscousDenomConst ρm ρbar := by
  have hf := sat_pos hρ₀ hρ; have hL := viscousThetaLower_pos hρ₀ hρ
  have hU := viscousThetaUpper_pos hρ₀ hρ; rw [viscousDenomConst]
  have hγ : 0 < viscousThetaLower ρm ρbar / viscousThetaUpper ρm ρbar *
      (1 / (8 * (max 1 ρbar / viscousThetaLower ρm ρbar + 1))) := by positivity
  exact mul_pos hf (lt_min (by positivity)
    (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) (half_pos hL)))
private lemma b_re_im (b σ : ℝ) (ξ : Plane) :
    (((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) + I * (b : ℂ) * (ξ 0 : ℂ)).re = σ * ‖ξ‖ ^ 2 ∧
      (((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) + I * (b : ℂ) * (ξ 0 : ℂ)).im = b * ξ 0 := by
  constructor <;> [rw [Complex.add_re, Complex.ofReal_re, mul_assoc, Complex.mul_re];
    rw [Complex.add_im, Complex.ofReal_im, mul_assoc, Complex.mul_im]] <;> simp
private lemma viscous_wM_le_wP {r b σ : ℝ} (h0 : 0 < b) (h : b < r / 2) (hσ : 0 ≤ σ)
    {ξ : Plane} (hξ : ξ ≠ 0) : let θ := thetaSigma r b σ ξ
    let w : ℂ := ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) + I * (b : ℂ) * (ξ 0 : ℂ); ‖θ / 2 - w‖ ≤ ‖θ / 2 + w‖ := by
  intro θ w; let u := θ.re / 2; let v := θ.im / 2
  have hu : 0 < u := by
    have := mul_pos (viscousThetaLower_pos h0 h) (xi_r_pos hξ hσ)
    have := viscousThetaLower_mul_le_re h0 h hσ ξ; dsimp [u, θ]; linarith
  have huv : u * v = σ * b * ξ 0 * ‖ξ‖ ^ 2 := by
    have him := congr_arg Complex.im (thetaSigma_sq r b σ ξ)
    simp only [sq, Complex.mul_im, thetaSigmaRadicand_im, Complex.re_ofNat, Complex.im_ofNat]
      at him; dsimp [u, v, θ]; linarith
  have hvξ : 0 ≤ v * (b * ξ 0) := nonneg_of_mul_nonneg_right (by
    rw [show u * (v * (b * ξ 0)) = σ * (b * ξ 0) ^ 2 * ‖ξ‖ ^ 2 by
      linear_combination (b * ξ 0) * huv]; positivity) hu
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, (b_re_im b σ ξ).1, (b_re_im b σ ξ).2]
  change (u - σ * ‖ξ‖ ^ 2) * (u - σ * ‖ξ‖ ^ 2) + (v - b * ξ 0) * (v - b * ξ 0) ≤
    (u + σ * ‖ξ‖ ^ 2) * (u + σ * ‖ξ‖ ^ 2) + (v + b * ξ 0) * (v + b * ξ 0)
  nlinarith [mul_nonneg hu.le (mul_nonneg hσ (sq_nonneg ‖ξ‖)), hvξ]
theorem viscousDenomConst_mul_le_norm {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (hT : 0 ≤ T) (ξ : Plane) :
    viscousDenomConst ρm ρbar * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ≤ ‖viscousDenom ρm ρbar σ T ξ‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp [norm_nonneg]
  have hf := sat_pos hρ₀ hρ; have hL := viscousThetaLower_pos hρ₀ hρ
  have hU := viscousThetaUpper_pos hρ₀ hρ; let r := ‖ξ‖ + σ * ‖ξ‖ ^ 2
  let θ := thetaSigma ρm ρbar σ ξ; let E := cexp (-θ * (T : ℂ))
  let b : ℂ := ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) + I * (ρbar : ℂ) * (ξ 0 : ℂ)
  let M₀ := max 1 ρbar / viscousThetaLower ρm ρbar; let δ₀ := 1 / (8 * (M₀ + 1))
  let γ₀ := viscousThetaLower ρm ρbar / viscousThetaUpper ρm ρbar * δ₀
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  have hL_re := viscousThetaLower_mul_le_re hρ₀ hρ hσ ξ
  have hθ_ge : viscousThetaLower ρm ρbar * r ≤ ‖θ‖ :=
    hL_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hb_norm : ‖b‖ ≤ M₀ * ‖θ‖ := by
    have hb1 : ‖b‖ ≤ σ * ‖ξ‖ ^ 2 + ρbar * ‖ξ‖ := (norm_add_le _ _).trans (by
      simp only [Complex.norm_real, norm_mul, norm_I, one_mul, Real.norm_of_nonneg
        (mul_nonneg hσ (sq_nonneg ‖ξ‖)), Real.norm_of_nonneg hρ₀.le, Real.norm_eq_abs]
      linarith [mul_le_mul_of_nonneg_left (plane_zero_le ξ) hρ₀.le])
    have hb2 : σ * ‖ξ‖ ^ 2 + ρbar * ‖ξ‖ ≤ max 1 ρbar * r := by
      dsimp [r]; nlinarith [le_max_left 1 ρbar, le_max_right 1 ρbar, norm_nonneg ξ,
        mul_nonneg hσ (sq_nonneg ‖ξ‖)]
    refine (hb1.trans hb2).trans (by
      dsimp [M₀]; rw [div_mul_eq_mul_div, le_div_iff₀ hL]
      linarith [mul_le_mul_of_nonneg_left hθ_ge (le_trans zero_le_one (le_max_left 1 ρbar))])
  rw [viscousDenom, norm_mul, Complex.norm_real, Real.norm_of_nonneg hf.le, viscousDenomConst,
    mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hf.le
  rcases le_or_gt (‖θ‖ * T) δ₀ with hsmall | hlarge
  · have hδ1 : δ₀ ≤ 1 / 8 := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hz : ‖-(θ * (T : ℂ))‖ ≤ δ₀ := by
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hT] using hsmall
    have hsub : ‖1 - E‖ ≤ 2 * δ₀ := by
      rw [norm_sub_rev]; dsimp [E]; rw [neg_mul]
      exact (Complex.norm_exp_sub_one_le (hz.trans (by linarith))).trans (by linarith)
    have hadd : 7 / 4 ≤ ‖1 + E‖ := by
      have htri := norm_sub_norm_le (2 : ℂ) (1 - E)
      rw [show (2 : ℂ) - (1 - E) = 1 + E by ring, Complex.norm_ofNat] at htri; linarith
    have hmain : (7 / 8) * ‖θ‖ ≤ ‖θ / 2 * (1 + E)‖ := by
      rw [norm_mul, norm_div, Complex.norm_ofNat]; nlinarith [norm_nonneg θ]
    have h2M : M₀ * (2 * δ₀) ≤ 1 / 4 := by
      dsimp [δ₀]; rw [show M₀ * (2 * (1 / (8 * (M₀ + 1)))) = 2 * M₀ / (8 * (M₀ + 1)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have herr : ‖b * (1 - E)‖ ≤ (1 / 4) * ‖θ‖ := by
      rw [norm_mul]; have := mul_le_mul hb_norm hsub (norm_nonneg _) (by positivity)
      nlinarith [norm_nonneg θ]
    have htri := norm_sub_norm_le (θ / 2 * (1 + E)) (-(b * (1 - E)))
    rw [sub_neg_eq_add, norm_neg] at htri
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ r)).trans
      (by nlinarith [hθ_ge])
  · have hre_ge : viscousThetaLower ρm ρbar / viscousThetaUpper ρm ρbar * ‖θ‖ ≤ θ.re := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hU]
      linarith [mul_le_mul_of_nonneg_left (norm_thetaSigma_le hρ₀ hρ hσ ξ) hL.le,
        mul_le_mul_of_nonneg_left hL_re hU.le]
    have hγ_le : γ₀ ≤ θ.re * T := by
      dsimp [γ₀]; nlinarith [mul_le_mul_of_nonneg_right hre_ge hT,
        mul_le_mul_of_nonneg_left hlarge.le (div_nonneg hL.le hU.le)]
    have hexp_z : ‖E‖ ≤ Real.exp (-γ₀) := by
      dsimp [E]; rw [Complex.norm_exp]; simp only [neg_mul, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    let wP := θ / 2 + b; let wM := θ / 2 - b
    change _ ≤ ‖θ / 2 * (1 + E) + b * (1 - E)‖
    rw [show θ / 2 * (1 + E) + b * (1 - E) = wP + E * wM by dsimp [wP, wM]; ring]
    have hwM_le : ‖E * wM‖ ≤ Real.exp (-γ₀) * ‖wP‖ := (norm_mul E wM).symm ▸ mul_le_mul hexp_z
      (viscous_wM_le_wP hρ₀ hρ hσ hξ) (norm_nonneg _) (Real.exp_nonneg _)
    have hwP_ge : viscousThetaLower ρm ρbar / 2 * r ≤ ‖wP‖ := by
      have hwP_re : wP.re = θ.re / 2 + σ * ‖ξ‖ ^ 2 := by
        change (θ / 2 + b).re = _; rw [Complex.add_re, Complex.div_ofNat_re, (b_re_im ρbar σ ξ).1]
      exact (by linarith [hL_re, mul_nonneg hσ (sq_nonneg ‖ξ‖)] :
        viscousThetaLower ρm ρbar / 2 * r ≤ wP.re).trans
        ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have htri := norm_sub_norm_le wP (-(E * wM)); rw [sub_neg_eq_add, norm_neg] at htri
    have h1e : 0 ≤ 1 - Real.exp (-γ₀) := by
      have hγ₀ : 0 < γ₀ := by dsimp [γ₀, δ₀]; positivity
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ r)).trans
      (by have := mul_le_mul_of_nonneg_left hwP_ge h1e; linarith)
theorem viscousDenom_ne_zero {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (hT : 0 ≤ T) {ξ : Plane} (hξ : ξ ≠ 0) : viscousDenom ρm ρbar σ T ξ ≠ 0 :=
  norm_pos_iff.mp ((mul_pos (viscousDenomConst_pos hρ₀ hρ) (xi_r_pos hξ hσ)).trans_le
    (viscousDenomConst_mul_le_norm hρ₀ hρ hσ hT ξ))
theorem exists_viscousDenom_lower_bound {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ κ > 0, ∀ {σ T : ℝ}, 0 ≤ σ → 0 ≤ T → ∀ ξ : Plane,
      κ * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ≤ ‖viscousDenom ρm ρbar σ T ξ‖ :=
  ⟨viscousDenomConst ρm ρbar, viscousDenomConst_pos hρ₀ hρ,
    fun hσ hT ξ ↦ viscousDenomConst_mul_le_norm hρ₀ hρ hσ hT ξ⟩
/-- Forward-mode initial amplitude $\hat{u}_\sigma(\xi, 0)$ for the viscous linear BVP. -/
def viscousModeU0 (ρm ρbar σ T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) : ℂ :=
  (ψ0Hat ξ + cexp (-lambda2Sigma ρm ρbar σ ξ * (T : ℂ)) * (saturation ρm ρbar : ℂ) *
    (thetaSigma ρm ρbar σ ξ / 2 - I * (ρbar : ℂ) * (ξ 0 : ℂ) - ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
      φTHat ξ) / viscousDenom ρm ρbar σ T ξ
/-- Backward-mode terminal amplitude $\hat{v}_\sigma(\xi, T)$ for the viscous linear BVP. -/
def viscousModeVT (ρm ρbar σ T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) : ℂ :=
  (-cexp (lambda1Sigma ρm ρbar σ ξ * (T : ℂ)) * ψ0Hat ξ + (saturation ρm ρbar : ℂ) *
    (thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
      φTHat ξ) / viscousDenom ρm ρbar σ T ξ
/-- Density Fourier mode $\hat{\psi}_\sigma(\xi, t)$ solving the homogeneous viscous BVP. -/
def viscousLinearPsi (ρm ρbar σ T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  if ξ = 0 then ψ0Hat 0 else (eigenMatrixSigma ρm ρbar σ ξ *ᵥ
    ![cexp (lambda1Sigma ρm ρbar σ ξ * (t : ℂ)) * viscousModeU0 ρm ρbar σ T ψ0Hat φTHat ξ,
      cexp (-lambda2Sigma ρm ρbar σ ξ * ((T - t : ℝ) : ℂ)) *
        viscousModeVT ρm ρbar σ T ψ0Hat φTHat ξ]) 0
/-- Potential Fourier mode $\hat{\varphi}_\sigma(\xi, t)$ solving the homogeneous viscous BVP. -/
def viscousLinearPhi (ρm ρbar σ T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  if ξ = 0 then φTHat 0 + ((T - t : ℝ) : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0 else
    (eigenMatrixSigma ρm ρbar σ ξ *ᵥ
      ![cexp (lambda1Sigma ρm ρbar σ ξ * (t : ℂ)) * viscousModeU0 ρm ρbar σ T ψ0Hat φTHat ξ,
        cexp (-lambda2Sigma ρm ρbar σ ξ * ((T - t : ℝ) : ℂ)) *
          viscousModeVT ρm ρbar σ T ψ0Hat φTHat ξ]) 1
private lemma cexp_gap_T (r b σ T : ℝ) (ξ : Plane) :
    cexp (-lambda2Sigma r b σ ξ * (T : ℂ)) * cexp (lambda1Sigma r b σ ξ * (T : ℂ)) =
      cexp (-thetaSigma r b σ ξ * (T : ℂ)) := by
  rw [← Complex.exp_add]; congr 1
  linear_combination (T : ℂ) * lambda1Sigma_sub_lambda2Sigma r b σ ξ
theorem viscousLinear_hasDerivAt {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ![viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ s,
        viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ s])
      (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ t,
        viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ t]) t := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [hasDerivAt_pi]; intro i; rcases fin2 i with rfl | rfl
    · simpa [viscousLinearPsi, mulVec] using hasDerivAt_const t (ψ0Hat 0)
    · rw [show (fun s : ℝ ↦ ![viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat 0 s,
          viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat 0 s] 1) = fun s : ℝ ↦
          -(ψ0Hat 0 / (saturation ρm ρbar : ℂ)) * s +
            (φTHat 0 + (T : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0) by
        ext s; simp only [Matrix.cons_val_one, viscousLinearPhi, reduceIte]; push_cast; ring]
      convert ((drv_ofReal t).const_mul _).add_const _ using 1
      simp [viscousLinearPsi, mulVec, dotProduct]; ring
  · let u0 := viscousModeU0 ρm ρbar σ T ψ0Hat φTHat ξ
    let vT := viscousModeVT ρm ρbar σ T ψ0Hat φTHat ξ
    have hcomp (s : ℝ) : ![viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ s,
        viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ s] = eigenMatrixSigma ρm ρbar σ ξ *ᵥ
        ![cexp (lambda1Sigma ρm ρbar σ ξ * s) * u0,
          cexp (-lambda2Sigma ρm ρbar σ ξ * ((T - s : ℝ) : ℂ)) * vT] := by
      ext i; rcases fin2 i with rfl | rfl <;> simp [viscousLinearPsi, viscousLinearPhi, hξ, u0, vT]
    have hdu : HasDerivAt (fun s : ℝ ↦ cexp (lambda1Sigma ρm ρbar σ ξ * (s : ℂ)) * u0)
        (lambda1Sigma ρm ρbar σ ξ * (cexp (lambda1Sigma ρm ρbar σ ξ * t) * u0)) t := by
      simpa [mul_assoc] using (drv_cexp (lambda1Sigma ρm ρbar σ ξ) 0 t).mul_const u0
    have hdv : HasDerivAt (fun s : ℝ ↦ cexp (-lambda2Sigma ρm ρbar σ ξ * ((T - s : ℝ) : ℂ)) * vT)
        (lambda2Sigma ρm ρbar σ ξ *
          (cexp (-lambda2Sigma ρm ρbar σ ξ * ((T - t : ℝ) : ℂ)) * vT)) t := by
      rw [show (fun s : ℝ ↦ cexp (-lambda2Sigma ρm ρbar σ ξ * ((T - s : ℝ) : ℂ)) * vT) =
          fun s : ℝ ↦ cexp (lambda2Sigma ρm ρbar σ ξ * s + -lambda2Sigma ρm ρbar σ ξ * T) * vT by
        ext s; congr 2; push_cast; ring]
      convert (drv_cexp (lambda2Sigma ρm ρbar σ ξ) (-lambda2Sigma ρm ρbar σ ξ * T) t).mul_const vT
        using 1
      rw [show lambda2Sigma ρm ρbar σ ξ * (t : ℂ) + -lambda2Sigma ρm ρbar σ ξ * (T : ℂ) =
        -lambda2Sigma ρm ρbar σ ξ * ((T - t : ℝ) : ℂ) by push_cast; ring]; ring
    rw [funext hcomp, hcomp t, symSigma_diag_mv (sat_pos hρ₀ hρ).ne'
      (thetaSigma_ne_zero hρ₀ hρ hσ hξ)]
    exact mv_drv (eigenMatrixSigma ρm ρbar σ ξ) hdu hdv
theorem viscousLinearPsi_zero_time {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (hT : 0 ≤ T) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ 0 = ψ0Hat ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp [viscousLinearPsi]
  simp only [viscousLinearPsi, hξ, reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul, sub_zero, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, eigenMatrixSigma_apply, one_ne_zero, eigenVec1Sigma, eigenVec2Sigma,
    viscousModeU0, viscousModeVT]
  rw [show ∀ a b c e f d : ℂ, a * (b / d) + c * (e * (f / d)) = (a * b + c * e * f) / d by
      intros; ring, div_eq_iff (viscousDenom_ne_zero hρ₀ hρ hσ hT hξ), viscousDenom]
  let qn := -thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)
  linear_combination -((saturation ρm ρbar : ℂ) * qn * ψ0Hat ξ) * cexp_gap_T ρm ρbar σ T ξ
theorem viscousLinearPhi_terminal_time {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (hT : 0 ≤ T) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ T = φTHat ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp [viscousLinearPhi]
  simp only [viscousLinearPhi, hξ, reduceIte, sub_self, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, eigenMatrixSigma_apply, one_ne_zero,
    eigenVec1Sigma, eigenVec2Sigma, viscousModeU0, viscousModeVT]
  rw [show ∀ a b c d : ℂ, a * (b / d) + c / d = (a * b + c) / d by intros; ring,
    div_eq_iff (viscousDenom_ne_zero hρ₀ hρ hσ hT hξ), viscousDenom]
  let qp := thetaSigma ρm ρbar σ ξ / 2 - I * (ρbar : ℂ) * (ξ 0 : ℂ) - ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)
  linear_combination ((saturation ρm ρbar : ℂ) * qp * φTHat ξ) *
    ((mul_comm _ _).trans (cexp_gap_T ρm ρbar σ T ξ))
private lemma scalar_exp_ode_Icc {T : ℝ} (hT : 0 < T) (lam : ℂ) {f : ℝ → ℂ}
    (hc : ContinuousOn f (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (lam * f t) t)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    f t = cexp (lam * ((t - s : ℝ) : ℂ)) * f s := by
  let g : ℝ → ℂ := fun r ↦ cexp (-lam * (r : ℂ)) * f r
  have hgc : ContinuousOn g (Icc 0 T) := (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hc
  have hgd : ∀ r ∈ Ioo 0 T, HasDerivAt g 0 r := fun r hr ↦ by
    have he := drv_cexp (-lam) 0 r; simp only [add_zero] at he
    convert he.mul (hd r hr) using 1; ring
  have ho : ∀ r ∈ Ioo 0 T, g r = g (T / 2) := fun r hr ↦ isOpen_Ioo.is_const_of_deriv_eq_zero
    isPreconnected_Ioo (fun u hu ↦ (hgd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hgd u hu).deriv) hr ⟨by linarith, by linarith⟩
  have ha : ∀ r ∈ Icc 0 T, g r = g (T / 2) := fun r hr ↦ by
    have _ : (𝓝[Ioo 0 T] r).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo hT.ne).symm ▸ hr)
    exact tendsto_nhds_unique ((hgc r hr).mono Ioo_subset_Icc_self) (tendsto_const_nhds.congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun u hu ↦ (ho u hu).symm)))
  have h : g t = g s := (ha t ht).trans (ha s hs).symm
  calc f t = cexp (lam * (t : ℂ)) * g t := by dsimp [g]; rw [← mul_assoc, ← Complex.exp_add]; simp
    _ = cexp (lam * ((t - s : ℝ) : ℂ)) * f s := by
        rw [h]; dsimp [g]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
private lemma ode_const_Icc {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t) {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    f t = f s := by
  simpa using scalar_exp_ode_Icc hT 0 hc (fun r hr ↦ by simpa using hd r hr) ht hs
theorem viscousLinear_unique {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (hT : 0 < T) {ψ0Hat φTHat : Plane → ℂ} {ξ : Plane} {y : ℝ → Fin 2 → ℂ}
    (hcont : ContinuousOn y (Icc 0 T))
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt y (linearSymbolSigma ρm ρbar σ ξ *ᵥ y t) t)
    (hy0 : y 0 0 = ψ0Hat ξ) (hyT : y T 1 = φTHat ξ) :
    ∀ t ∈ Icc 0 T, y t = ![viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ t,
      viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ t] := by
  let w : ℝ → Fin 2 → ℂ := fun t ↦ y t -
    ![viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ t, viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ t]
  have hyR := viscousLinear_hasDerivAt (T := T) hρ₀ hρ hσ ψ0Hat φTHat ξ
  have hw_c : ContinuousOn w (Icc 0 T) :=
    hcont.sub (continuous_iff_continuousAt.mpr fun t ↦ (hyR t).continuousAt).continuousOn
  have hw_d : ∀ t ∈ Ioo 0 T, HasDerivAt w (linearSymbolSigma ρm ρbar σ ξ *ᵥ w t) t :=
    fun t ht ↦ by convert (hode t ht).sub (hyR t) using 1; dsimp [w]; rw [mulVec_sub]
  have hw0 : w 0 0 = 0 := by
    change y 0 0 - _ = 0; simp [hy0, viscousLinearPsi_zero_time hρ₀ hρ hσ hT.le]
  have hwT : w T 1 = 0 := by
    change y T 1 - _ = 0; simp [hyT, viscousLinearPhi_terminal_time hρ₀ hρ hσ hT.le]
  suffices hzero : ∀ t ∈ Icc 0 T, w t = 0 from fun t ht ↦ sub_eq_zero.mp (hzero t ht)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hw0z : ∀ t ∈ Icc 0 T, w t 0 = 0 := fun t ht ↦ (ode_const_Icc hT
      ((continuous_apply 0).comp_continuousOn hw_c) (fun s hs ↦ by
        have h0 := (hasDerivAt_pi.mp (hw_d s hs)) 0
        have h0' : (linearSymbolSigma ρm ρbar σ 0 *ᵥ w s) 0 = 0 := by
          simp [linearSymbolSigma_apply, mulVec, dotProduct]
        rwa [h0'] at h0) ht ⟨le_rfl, hT.le⟩).trans hw0
    have hw1z : ∀ t ∈ Icc 0 T, w t 1 = 0 := fun t ht ↦ (ode_const_Icc hT
      ((continuous_apply 1).comp_continuousOn hw_c) (fun s hs ↦ by
        have h1 := (hasDerivAt_pi.mp (hw_d s hs)) 1
        have h1' : (linearSymbolSigma ρm ρbar σ 0 *ᵥ w s) 1 = 0 := by
          simp [linearSymbolSigma_apply, mulVec, dotProduct, hw0z s ⟨hs.1.le, hs.2.le⟩]
        rwa [h1'] at h1) ht ⟨hT.le, le_rfl⟩).trans hwT
    intro t ht; ext i; rcases fin2 i with rfl | rfl <;> [exact hw0z t ht; exact hw1z t ht]
  · have hf := (sat_pos hρ₀ hρ).ne'; have hθ := thetaSigma_ne_zero hρ₀ hρ hσ hξ
    let Pinv := eigenMatrixInvSigma ρm ρbar σ ξ
    let z : Fin 2 → ℝ → ℂ := fun j t ↦ Pinv j 0 * w t 0 + Pinv j 1 * w t 1
    have hPA : Pinv * linearSymbolSigma ρm ρbar σ ξ =
        Matrix.diagonal ![lambda1Sigma ρm ρbar σ ξ, lambda2Sigma ρm ρbar σ ξ] * Pinv := by
      rw [linearSymbolSigma_eq_conj_diag hf hθ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        eigenMatrixInvSigma_mul hf hθ, Matrix.one_mul]
    have hzc (j : Fin 2) : ContinuousOn (z j) (Icc 0 T) :=
      (continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hw_c)).add
        (continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hw_c))
    have hzd (j : Fin 2) : ∀ t ∈ Ioo 0 T,
        HasDerivAt (z j) (![lambda1Sigma ρm ρbar σ ξ, lambda2Sigma ρm ρbar σ ξ] j * z j t) t :=
      fun t ht ↦ by
        have hvec : (Pinv *ᵥ (linearSymbolSigma ρm ρbar σ ξ *ᵥ w t)) j =
            ![lambda1Sigma ρm ρbar σ ξ, lambda2Sigma ρm ρbar σ ξ] j * z j t := by
          rw [mulVec_mulVec, hPA, ← mulVec_mulVec]
          rcases fin2 j with rfl | rfl <;> simp [z, mulVec, dotProduct, Matrix.diagonal]
        convert (((hasDerivAt_pi.mp (hw_d t ht)) 0).const_mul (Pinv j 0)).add
          (((hasDerivAt_pi.mp (hw_d t ht)) 1).const_mul (Pinv j 1)) using 1
        simpa [z, mulVec, dotProduct, Fin.sum_univ_two] using hvec.symm
    have hw_rec : ∀ t ∈ Icc 0 T, w t = eigenMatrixSigma ρm ρbar σ ξ *ᵥ
        ![cexp (lambda1Sigma ρm ρbar σ ξ * t) * z 0 0,
          cexp (-lambda2Sigma ρm ρbar σ ξ * ((T - t : ℝ) : ℂ)) * z 1 T] := fun t ht ↦ by
      have hu := scalar_exp_ode_Icc hT (lambda1Sigma ρm ρbar σ ξ) (hzc 0) (hzd 0)
        ht ⟨le_rfl, hT.le⟩
      have hv := scalar_exp_ode_Icc hT (lambda2Sigma ρm ρbar σ ξ) (hzc 1) (hzd 1)
        ht ⟨hT.le, le_rfl⟩
      have huv : ![cexp (lambda1Sigma ρm ρbar σ ξ * t) * z 0 0,
          cexp (-lambda2Sigma ρm ρbar σ ξ * ((T - t : ℝ) : ℂ)) * z 1 T] = Pinv *ᵥ w t := by
        ext i; rcases fin2 i with rfl | rfl
        · simpa [z, mulVec, dotProduct] using hu.symm
        · rw [show lambda2Sigma ρm ρbar σ ξ * ((t - T : ℝ) : ℂ) =
            -lambda2Sigma ρm ρbar σ ξ * ((T - t : ℝ) : ℂ) by push_cast; ring] at hv
          simpa [z, mulVec, dotProduct] using hv.symm
      rw [huv, mulVec_mulVec, eigenMatrixSigma_mul_inv hf hθ, one_mulVec]
    have hb0 : eigenMatrixSigma ρm ρbar σ ξ 0 0 * z 0 0 + eigenMatrixSigma ρm ρbar σ ξ 0 1 *
        (cexp (-lambda2Sigma ρm ρbar σ ξ * T) * z 1 T) = 0 := by
      have h0 := congr_fun (hw_rec 0 ⟨le_rfl, hT.le⟩) 0; rw [hw0] at h0
      simpa [mulVec, dotProduct] using h0.symm
    have hvT : z 1 T = -cexp (lambda1Sigma ρm ρbar σ ξ * T) * z 0 0 := by
      have h1 := congr_fun (hw_rec T ⟨hT.le, le_rfl⟩) 1; rw [hwT] at h1
      simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        eigenMatrixSigma_apply, one_ne_zero, reduceIte, eigenVec1Sigma, eigenVec2Sigma] at h1
      linear_combination h1.symm
    have hu0 : z 0 0 = 0 := by
      simp only [eigenMatrixSigma_apply, Fin.isValue, one_ne_zero, reduceIte, eigenVec1Sigma,
        eigenVec2Sigma, Matrix.cons_val_zero, hvT] at hb0
      have hp : viscousDenom ρm ρbar σ T ξ * z 0 0 = 0 := by
        rw [viscousDenom]; let qn := -thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) +
          ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)
        linear_combination hb0 + ((saturation ρm ρbar : ℂ) * qn * z 0 0) * cexp_gap_T ρm ρbar σ T ξ
      exact (mul_eq_zero.mp hp).resolve_left (viscousDenom_ne_zero hρ₀ hρ hσ hT.le hξ)
    intro t ht; rw [hw_rec t ht, hvT, hu0]
    ext i; rcases fin2 i with rfl | rfl <;> simp [mulVec, dotProduct]
theorem viscousLinear_solves_ode_and_bvp {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (hT : 0 < T) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ![viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ s,
        viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ s])
      (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ t,
        viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ t]) t) ∧
    viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ 0 = ψ0Hat ξ ∧
    viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ T = φTHat ξ ∧
    (∀ y : ℝ → Fin 2 → ℂ, ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt y (linearSymbolSigma ρm ρbar σ ξ *ᵥ y t) t) →
      y 0 0 = ψ0Hat ξ → y T 1 = φTHat ξ → ∀ t ∈ Icc 0 T,
        y t = ![viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ t,
          viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ t]) :=
  ⟨viscousLinear_hasDerivAt hρ₀ hρ hσ ψ0Hat φTHat ξ,
    viscousLinearPsi_zero_time hρ₀ hρ hσ hT.le ψ0Hat φTHat ξ,
    viscousLinearPhi_terminal_time hρ₀ hρ hσ hT.le ψ0Hat φTHat ξ,
    fun _y hc hd h0 hT' ↦ viscousLinear_unique hρ₀ hρ hσ hT hc hd h0 hT'⟩
private lemma star_viscousModes_eq {r b : ℝ} (h0 : 0 ≤ b) (h : b ≤ r / 2) (σ T : ℝ)
    {p q : Plane → ℂ} (hp : ∀ ξ, star (p ξ) = p (-ξ)) (hq : ∀ ξ, star (q ξ) = q (-ξ)) (ξ : Plane) :
    star (viscousModeU0 r b σ T p q ξ) = viscousModeU0 r b σ T p q (-ξ) ∧
      star (viscousModeVT r b σ T p q ξ) = viscousModeVT r b σ T p q (-ξ) := by
  constructor <;> simp [viscousModeU0, viscousModeVT, hexp_conj, star_thetaSigma h0 h σ ξ,
    star_lambda1Sigma h0 h σ ξ, star_lambda2Sigma h0 h σ ξ, star_viscousDenom h0 h σ T ξ, hp ξ,
    hq ξ]
theorem star_viscousLinearPsi {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2) (σ T : ℝ)
    {ψ0Hat φTHat : Plane → ℂ} (hψ : ∀ ξ, star (ψ0Hat ξ) = ψ0Hat (-ξ))
    (hφ : ∀ ξ, star (φTHat ξ) = φTHat (-ξ)) (ξ : Plane) (t : ℝ) :
    star (viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ t) =
      viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat (-ξ) t := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simpa [viscousLinearPsi] using hψ 0
  obtain ⟨hu, hv⟩ := star_viscousModes_eq hρ₀ hρ σ T hψ hφ ξ
  simp [viscousLinearPsi, hξ, neg_ne_zero.mpr hξ, mulVec, dotProduct, Fin.sum_univ_two,
    eigenVec1Sigma, eigenVec2Sigma, hexp_conj, star_thetaSigma hρ₀ hρ σ ξ,
    star_lambda1Sigma hρ₀ hρ σ ξ, star_lambda2Sigma hρ₀ hρ σ ξ, hu, hv]
theorem star_viscousLinearPhi {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2) (σ T : ℝ)
    {ψ0Hat φTHat : Plane → ℂ} (hψ : ∀ ξ, star (ψ0Hat ξ) = ψ0Hat (-ξ))
    (hφ : ∀ ξ, star (φTHat ξ) = φTHat (-ξ)) (ξ : Plane) (t : ℝ) :
    star (viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ t) =
      viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat (-ξ) t := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hp := hψ 0; have hq := hφ 0; simp only [neg_zero] at hp hq; simp [viscousLinearPhi, hp, hq]
  obtain ⟨hu, hv⟩ := star_viscousModes_eq hρ₀ hρ σ T hψ hφ ξ
  simp [viscousLinearPhi, hξ, neg_ne_zero.mpr hξ, mulVec, dotProduct, Fin.sum_univ_two,
    eigenVec1Sigma, eigenVec2Sigma, hexp_conj, star_lambda1Sigma hρ₀ hρ σ ξ,
    star_lambda2Sigma hρ₀ hρ σ ξ, hu, hv]
/-- Canonical $(\sigma, T)$-independent exponential decay rate for the viscous linear system. -/
def viscousDecayRate (ρm ρbar : ℝ) : ℝ := viscousThetaLower ρm ρbar / 2
theorem viscousDecayRate_pos {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    0 < viscousDecayRate ρm ρbar := half_pos (viscousThetaLower_pos hρ₀ hρ)
private lemma norm_thetaSigma_half_pm_le {r b σ : ℝ} (h0 : 0 < b) (h : b < r / 2) (hσ : 0 ≤ σ)
    (ξ : Plane) :
    ‖thetaSigma r b σ ξ / 2 + I * (b : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (viscousThetaUpper r b / 2 + b + 1) * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ∧
    ‖thetaSigma r b σ ξ / 2 - I * (b : ℂ) * (ξ 0 : ℂ) - ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (viscousThetaUpper r b / 2 + b + 1) * (‖ξ‖ + σ * ‖ξ‖ ^ 2) := by
  have hθ : ‖thetaSigma r b σ ξ / 2‖ ≤ viscousThetaUpper r b / 2 * (‖ξ‖ + σ * ‖ξ‖ ^ 2) := by
    rw [norm_div, Complex.norm_ofNat]; linarith [norm_thetaSigma_le h0 h hσ ξ]
  have hI : ‖I * (b : ℂ) * (ξ 0 : ℂ)‖ ≤ b * ‖ξ‖ := by
    simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg h0.le,
      Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (plane_zero_le ξ) h0.le
  have hS : ‖((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ = σ * ‖ξ‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnn : 0 ≤ σ * ‖ξ‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have := (norm_add_le (thetaSigma r b σ ξ / 2 + I * (b : ℂ) * (ξ 0 : ℂ))
      ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [hS] at this; nlinarith [norm_nonneg ξ]
  · have := (norm_sub_le (thetaSigma r b σ ξ / 2 - I * (b : ℂ) * (ξ 0 : ℂ))
      ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [hS] at this; nlinarith [norm_nonneg ξ]
private lemma cexp_lambdaSigma_le {r b σ : ℝ} (h0 : 0 < b) (h : b < r / 2) (hσ : 0 ≤ σ) (ξ : Plane)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖cexp (lambda1Sigma r b σ ξ * (s : ℂ))‖ ≤
      Real.exp (-viscousDecayRate r b * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * s) ∧
    ‖cexp (-lambda2Sigma r b σ ξ * (s : ℂ))‖ ≤
      Real.exp (-viscousDecayRate r b * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * s) := by
  have hθ := viscousThetaLower_mul_le_re h0 h hσ ξ
  constructor <;> rw [Complex.norm_exp] <;> refine Real.exp_le_exp.mpr ?_
  · rw [show (lambda1Sigma r b σ ξ * (s : ℂ)).re = -(thetaSigma r b σ ξ).re / 2 * s by
      simp [lambda1Sigma_re], viscousDecayRate]; nlinarith
  · rw [show (-lambda2Sigma r b σ ξ * (s : ℂ)).re = -(thetaSigma r b σ ξ).re / 2 * s by
      simp [lambda2Sigma_re]; ring, viscousDecayRate]; nlinarith
/-- Explicit $(\sigma, T)$-independent constant in the viscous homogeneous linear decay bound. -/
def viscousLinearBoundConst (ρm ρbar : ℝ) : ℝ :=
  let Q := saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1)
  max 1 (2 * (Q + 1) * (max 1 Q / viscousDenomConst ρm ρbar))
theorem viscousLinearBoundConst_pos {ρm ρbar : ℝ} (_hρ₀ : 0 < ρbar) (_hρ : ρbar < ρm / 2) :
    0 < viscousLinearBoundConst ρm ρbar := by
  rw [viscousLinearBoundConst]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
private lemma viscousMode_bd_aux {r b σ : ℝ} (h0 : 0 < b) (h : b < r / 2) (hσ : 0 ≤ σ)
    {ξ : Plane} (hξ : ξ ≠ 0) (x y N D : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hD : viscousDenomConst r b * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ≤ D)
    (hN : N ≤ x + saturation r b * (viscousThetaUpper r b / 2 + b + 1) * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * y) :
    let w := ‖ξ‖ + σ * ‖ξ‖ ^ 2; let Q := saturation r b * (viscousThetaUpper r b / 2 + b + 1)
    w * (N / D) ≤ (max 1 Q / viscousDenomConst r b) * (x + w * y) := by
  intro w Q; have hκ := viscousDenomConst_pos h0 h; have hw := xi_r_pos hξ hσ
  have hf := sat_pos h0 h; have hU := viscousThetaUpper_pos h0 h
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hnum : N ≤ max 1 Q * (x + w * y) := by
    have := mul_le_mul_of_nonneg_right (le_max_right 1 Q) (mul_nonneg hw.le hy)
    have := le_mul_of_one_le_left hx (le_max_left 1 Q); dsimp [Q, w] at *; nlinarith
  have hd : w * (N / D) ≤ w * (max 1 Q * (x + w * y)) / (viscousDenomConst r b * w) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum hw.le) (mul_pos hκ hw) hD
  have hw' : w ≠ 0 := hw.ne'; exact hd.trans_eq (by field_simp [hκ.ne', hw'])
theorem viscousLinear_pointwise_decay_rate {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) {t : ℝ} (ht : t ∈ Icc 0 T) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    ‖viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ t‖ +
        (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ t‖ ≤
      viscousLinearBoundConst ρm ρbar *
        (Real.exp (-viscousDecayRate ρm ρbar * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * t) * ‖ψ0Hat ξ‖ +
          Real.exp (-viscousDecayRate ρm ρbar * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * (T - t)) *
            ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φTHat ξ‖)) := by
  have hT : 0 ≤ T := ht.1.trans ht.2; rw [viscousLinearBoundConst]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [viscousLinearPsi, reduceIte, norm_zero, sq, mul_zero, add_zero, neg_mul, zero_mul,
      Real.exp_zero, one_mul]; exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  have hf := sat_pos hρ₀ hρ; have hU := viscousThetaUpper_pos hρ₀ hρ
  have hκ := viscousDenomConst_pos hρ₀ hρ; let r := ‖ξ‖ + σ * ‖ξ‖ ^ 2; have hr := xi_r_pos hξ hσ
  let Q := saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1)
  let M := max 1 Q / viscousDenomConst ρm ρbar; let c := viscousDecayRate ρm ρbar
  let E1 := Real.exp (-c * r * t); let E2 := Real.exp (-c * r * (T - t))
  let ET := Real.exp (-c * r * T); let B := E1 * ‖ψ0Hat ξ‖ + E2 * (r * ‖φTHat ξ‖)
  let u0 := viscousModeU0 ρm ρbar σ T ψ0Hat φTHat ξ
  let vT := viscousModeVT ρm ρbar σ T ψ0Hat φTHat ξ
  have hu0 : r * ‖u0‖ ≤ M * (‖ψ0Hat ξ‖ + ET * (r * ‖φTHat ξ‖)) := by
    dsimp [u0]; rw [viscousModeU0, norm_div]
    refine (viscousMode_bd_aux hρ₀ hρ hσ hξ ‖ψ0Hat ξ‖ (ET * ‖φTHat ξ‖) _ _ (norm_nonneg _)
      (by positivity) (viscousDenomConst_mul_le_norm hρ₀ hρ hσ hT ξ) ?_).trans_eq (by ring)
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hf.le]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul
      (cexp_lambdaSigma_le hρ₀ hρ hσ ξ hT).2 (norm_thetaSigma_half_pm_le hρ₀ hρ hσ ξ).2
      (norm_nonneg _) (Real.exp_nonneg _)) hf.le) (norm_nonneg (φTHat ξ))
    dsimp [ET, c, r] at this ⊢; linarith
  have hvT : r * ‖vT‖ ≤ M * (ET * ‖ψ0Hat ξ‖ + r * ‖φTHat ξ‖) := by
    dsimp [vT]; rw [viscousModeVT, norm_div]
    refine viscousMode_bd_aux hρ₀ hρ hσ hξ (ET * ‖ψ0Hat ξ‖) ‖φTHat ξ‖ _ _ (by positivity)
      (norm_nonneg _) (viscousDenomConst_mul_le_norm hρ₀ hρ hσ hT ξ) ?_
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right (cexp_lambdaSigma_le hρ₀ hρ hσ ξ hT).1 (norm_nonneg _)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hf.le]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (norm_thetaSigma_half_pm_le hρ₀ hρ hσ ξ).1 hf.le) (norm_nonneg (φTHat ξ)); linarith
  have he1 := (cexp_lambdaSigma_le hρ₀ hρ hσ ξ ht.1).1
  have he2 := (cexp_lambdaSigma_le hρ₀ hρ hσ ξ (sub_nonneg.mpr ht.2)).2
  have hpsi : ‖viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ t‖ ≤
      Q * (E1 * (r * ‖u0‖) + E2 * (r * ‖vT‖)) := by
    simp only [viscousLinearPsi, hξ, reduceIte, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have hP0 (j : Fin 2) : ‖eigenMatrixSigma ρm ρbar σ ξ 0 j‖ ≤ Q * r := by
      obtain ⟨hqp, hqm⟩ := norm_thetaSigma_half_pm_le hρ₀ hρ hσ ξ; rcases fin2 j with rfl | rfl
      · simp only [eigenMatrixSigma_apply, Fin.isValue, reduceIte, eigenVec1Sigma,
          Matrix.cons_val_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hf.le]
        exact (mul_le_mul_of_nonneg_left hqp hf.le).trans_eq (by dsimp [Q, r]; ring)
      · rw [show eigenMatrixSigma ρm ρbar σ ξ 0 1 = -((saturation ρm ρbar : ℂ) *
            (thetaSigma ρm ρbar σ ξ / 2 - I * (ρbar : ℂ) * (ξ 0 : ℂ) - ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)))
            by simp [eigenVec2Sigma]; ring, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hf.le]
        exact (mul_le_mul_of_nonneg_left hqm hf.le).trans_eq (by dsimp [Q, r]; ring)
    have := mul_le_mul (hP0 0) (mul_le_mul_of_nonneg_right he1 (norm_nonneg u0))
      (by positivity) (by positivity)
    have := mul_le_mul (hP0 1) (mul_le_mul_of_nonneg_right he2 (norm_nonneg vT))
      (by positivity) (by positivity); dsimp [Q, E1, E2, r, u0, vT] at *; linarith
  have hphi : r * ‖viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ t‖ ≤
      E1 * (r * ‖u0‖) + E2 * (r * ‖vT‖) := by
    simp only [viscousLinearPhi, hξ, reduceIte, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      eigenMatrixSigma_apply, one_ne_zero, eigenVec1Sigma, eigenVec2Sigma, Matrix.cons_val_one,
      one_mul, Matrix.cons_val_zero]
    have hs : ‖cexp (lambda1Sigma ρm ρbar σ ξ * (t : ℂ)) * u0 +
        cexp (-lambda2Sigma ρm ρbar σ ξ * ((T - t : ℝ) : ℂ)) * vT‖ ≤ E1 * ‖u0‖ + E2 * ‖vT‖ := by
      refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right he1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right he2 (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left hs hr.le; dsimp [u0, vT] at *; linarith
  have hcr : 0 ≤ c * r := mul_nonneg (viscousDecayRate_pos hρ₀ hρ).le hr.le
  have htT : E1 * ET ≤ E2 := by
    dsimp [E1, ET, E2]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
  have hTt : E2 * ET ≤ E1 := by
    dsimp [E2, ET, E1]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hA' : E1 * (r * ‖u0‖) ≤ M * B := by
    nlinarith [mul_le_mul_of_nonneg_left hu0 (Real.exp_nonneg (-c * r * t)),
      mul_le_mul_of_nonneg_right htT (mul_nonneg hr.le (norm_nonneg (φTHat ξ)))]
  have hB' : E2 * (r * ‖vT‖) ≤ M * B := by
    nlinarith [mul_le_mul_of_nonneg_left hvT (Real.exp_nonneg (-c * r * (T - t))),
      mul_le_mul_of_nonneg_right hTt (norm_nonneg (ψ0Hat ξ))]
  exact (by nlinarith : ‖viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ t‖ +
      r * ‖viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ t‖ ≤ 2 * (Q + 1) * M * B).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by dsimp [B, E1, E2]; positivity))
theorem viscousLinear_pointwise_decay {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ K > 0, ∃ c > 0, ∀ {σ T : ℝ}, 0 ≤ σ → 0 < T → ∀ {t : ℝ}, t ∈ Icc 0 T →
      ∀ (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane),
        ‖viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ t‖ +
            (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ t‖ ≤
          K * (Real.exp (-c * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * t) * ‖ψ0Hat ξ‖ +
            Real.exp (-c * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * (T - t)) *
              ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φTHat ξ‖)) :=
  ⟨viscousLinearBoundConst ρm ρbar, viscousLinearBoundConst_pos hρ₀ hρ,
    viscousDecayRate ρm ρbar, viscousDecayRate_pos hρ₀ hρ,
    fun hσ _ _ ht p q ξ ↦ viscousLinear_pointwise_decay_rate hρ₀ hρ hσ ht p q ξ⟩

/-! ### Inhomogeneous viscous Duhamel BVP and uniform-in-$(\sigma, T)$ bounds -/
/-- Viscous forward Duhamel mode $S_{1,\sigma}(\xi, t)$ for inhomogeneous forcing. -/
def viscousDuhamelS1 (ρm ρbar σ : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, cexp (lambda1Sigma ρm ρbar σ ξ * ((t : ℂ) - s)) *
    ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (eigenMatrixInvSigma ρm ρbar σ ξ *ᵥ ![F1 ξ s, F2 ξ s]) 0
/-- Viscous backward Duhamel mode $S_{2,\sigma}(\xi, t)$ for inhomogeneous forcing. -/
def viscousDuhamelS2 (ρm ρbar σ T : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  -∫ s in t..T, cexp (-lambda2Sigma ρm ρbar σ ξ * ((s : ℂ) - t)) *
    ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (eigenMatrixInvSigma ρm ρbar σ ξ *ᵥ ![F1 ξ s, F2 ξ s]) 1
@[simp] theorem viscousDuhamelS1_zero (ρm ρbar σ : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) :
    viscousDuhamelS1 ρm ρbar σ F1 F2 ξ 0 = 0 := by
  rw [viscousDuhamelS1, intervalIntegral.integral_same]
@[simp] theorem viscousDuhamelS2_terminal (ρm ρbar σ T : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) :
    viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ T = 0 := by
  rw [viscousDuhamelS2, intervalIntegral.integral_same, neg_zero]
/-- Effective initial density data absorbing the backward viscous Duhamel trace at $t = 0$. -/
def viscousEffPsi0 (ρm ρbar σ T : ℝ) (ψ0Hat : Plane → ℂ) (F1 F2 : Plane → ℝ → ℂ)
    (ξ : Plane) : ℂ :=
  if ξ = 0 then ψ0Hat 0 else ψ0Hat ξ - eigenMatrixSigma ρm ρbar σ ξ 0 1 *
    (((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ 0)
/-- Effective terminal potential data absorbing the forward viscous Duhamel trace at $t = T$. -/
def viscousEffPhiT (ρm ρbar σ T : ℝ) (φTHat : Plane → ℂ) (F1 F2 : Plane → ℝ → ℂ)
    (ξ : Plane) : ℂ :=
  if ξ = 0 then φTHat 0 else
    φTHat ξ - ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ T
/-- Full inhomogeneous viscous BVP density Fourier mode $\hat{\psi}_\sigma(\xi, t)$. -/
def viscousInhomogPsi (ρm ρbar σ T : ℝ) (ψ0Hat φTHat : Plane → ℂ)
    (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  if ξ = 0 then ψ0Hat 0 + ∫ s in (0 : ℝ)..t, F1 0 s else
    viscousLinearPsi ρm ρbar σ T (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2)
      (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ t + (eigenMatrixSigma ρm ρbar σ ξ *ᵥ
      ![((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t,
        ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t]) 0
/-- Full inhomogeneous viscous BVP potential Fourier mode $\hat{\varphi}_\sigma(\xi, t)$. -/
def viscousInhomogPhi (ρm ρbar σ T : ℝ) (ψ0Hat φTHat : Plane → ℂ)
    (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  if ξ = 0 then φTHat 0 + ((T - t : ℝ) : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0 +
      (1 / (saturation ρm ρbar : ℂ)) * (∫ s in t..T, ∫ u in (0 : ℝ)..s, F1 0 u) -
      ∫ s in t..T, F2 0 s else
    viscousLinearPhi ρm ρbar σ T (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2)
      (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ t + (eigenMatrixSigma ρm ρbar σ ξ *ᵥ
      ![((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t,
        ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t]) 1
private lemma duhamel_drv_scaled {T : ℝ} (hT : 0 < T) (lam r : ℂ) (hr : r ≠ 0) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u : ℝ ↦ r⁻¹ * ∫ s in (0 : ℝ)..u, cexp (lam * ((u : ℂ) - s)) * r * g s)
        (lam * (r⁻¹ * ∫ s in (0 : ℝ)..t, cexp (lam * ((t : ℂ) - s)) * r * g s) + g t) t ∧
      HasDerivAt (fun u : ℝ ↦ r⁻¹ * -∫ s in u..T, cexp (-lam * ((s : ℂ) - u)) * r * g s)
        (lam * (r⁻¹ * -∫ s in t..T, cexp (-lam * ((s : ℂ) - t)) * r * g s) + g t) t := by
  let h : ℝ → ℂ := fun s ↦ cexp (-lam * (s : ℂ)) * g s
  have hch : ContinuousOn h (Icc 0 T) := (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hg
  have hed : HasDerivAt (fun u : ℝ ↦ cexp (lam * (u : ℂ))) (lam * cexp (lam * (t : ℂ))) t := by
    simpa [add_zero] using drv_cexp lam 0 t
  have hun : ∀ a b : ℝ, ∀ f : ℝ → ℂ,
      r⁻¹ * ∫ s in a..b, f s * r * g s = ∫ s in a..b, f s * g s := fun a b f ↦ by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [show r⁻¹ * (f s * r * g s) = (r⁻¹ * r) * (f s * g s) by ring, inv_mul_cancel₀ hr, one_mul]
  constructor
  · have heq : (fun u : ℝ ↦ r⁻¹ * ∫ s in (0 : ℝ)..u, cexp (lam * ((u : ℂ) - s)) * r * g s) =
        fun u : ℝ ↦ cexp (lam * (u : ℂ)) * ∫ s in (0 : ℝ)..u, h s := by
      ext u; rw [hun, ← intervalIntegral.integral_const_mul]; congr 1; ext s
      rw [show lam * ((u : ℂ) - s) = lam * u + -lam * s by ring, Complex.exp_add]; ring
    rw [heq]; convert hed.mul (prim_Icc hT hch ht).1 using 1
    rw [show cexp (lam * (t : ℂ)) * h t = g t by
      dsimp [h]; rw [← mul_assoc, ← Complex.exp_add]; simp, congr_fun heq t]; ring
  · have heq : (fun u : ℝ ↦ r⁻¹ * -∫ s in u..T, cexp (-lam * ((s : ℂ) - u)) * r * g s) =
        fun u : ℝ ↦ -(cexp (lam * (u : ℂ)) * ∫ s in u..T, h s) := by
      ext u; rw [mul_neg, hun, ← intervalIntegral.integral_const_mul]; congr 2; ext s
      rw [show -lam * ((s : ℂ) - u) = lam * u + -lam * s by ring, Complex.exp_add]; ring
    rw [heq]; convert (hed.mul (prim_Icc hT hch ht).2).neg using 1
    rw [show cexp (lam * (t : ℂ)) * -h t = -g t by
      dsimp [h]; rw [mul_neg, ← mul_assoc, ← Complex.exp_add]; simp, congr_fun heq t]; ring
theorem viscousInhomog_solves_ode_and_bvp {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (hT : 0 < T) (ψ0Hat φTHat : Plane → ℂ) {F1 F2 : Plane → ℝ → ℂ} {ξ : Plane}
    (hF1 : ContinuousOn (F1 ξ) (Icc 0 T)) (hF2 : ContinuousOn (F2 ξ) (Icc 0 T)) :
    ContinuousOn (fun t : ℝ ↦ ![viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t,
        viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t]) (Icc 0 T) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt (fun s : ℝ ↦ ![viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ s,
        viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ s])
      (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t,
        viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t] + ![F1 ξ t, F2 ξ t]) t) ∧
    viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ 0 = ψ0Hat ξ ∧
    viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ T = φTHat ξ ∧
    (∀ y : ℝ → Fin 2 → ℂ, ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt y (linearSymbolSigma ρm ρbar σ ξ *ᵥ y t + ![F1 ξ t, F2 ξ t]) t) →
      y 0 0 = ψ0Hat ξ → y T 1 = φTHat ξ → ∀ t ∈ Icc 0 T,
        y t = ![viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t,
          viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t]) := by
  have hsol : ContinuousOn (fun t : ℝ ↦ ![viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t,
        viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t]) (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (fun s : ℝ ↦
          ![viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ s,
            viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ s])
        (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t,
          viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t] + ![F1 ξ t, F2 ξ t]) t) ∧
      viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ 0 = ψ0Hat ξ ∧
      viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ T = φTHat ξ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · have hI1c : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, F1 0 s) (Icc 0 T) := by
        simpa [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval
          (by rwa [uIcc_of_le hT.le] : ContinuousOn (F1 0) (uIcc 0 T)).integrableOn_Icc
      have hI2c : ContinuousOn (fun t ↦ ∫ s in t..T, ∫ u in (0 : ℝ)..s, F1 0 u) (Icc 0 T) := by
        simpa [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval_left
          (by rwa [uIcc_of_le hT.le] : ContinuousOn _ (uIcc 0 T)).integrableOn_Icc
      have hI3c : ContinuousOn (fun t ↦ ∫ s in t..T, F2 0 s) (Icc 0 T) := by
        simpa [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval_left
          (by rwa [uIcc_of_le hT.le] : ContinuousOn (F2 0) (uIcc 0 T)).integrableOn_Icc
      refine ⟨?_, ?_, by simp [viscousInhomogPsi], by simp [viscousInhomogPhi]⟩
      · rw [continuousOn_pi]; intro i; rcases fin2 i with rfl | rfl
        · simpa only [Matrix.cons_val_zero, viscousInhomogPsi, reduceIte, Pi.add_def] using
            (continuousOn_const (c := ψ0Hat 0)).add hI1c
        · refine (((continuousOn_const (c := φTHat 0)).add ((((continuousOn_const (c := (T : ℂ)).sub
              Complex.continuous_ofReal.continuousOn).div_const (saturation ρm ρbar : ℂ))).mul
              (continuousOn_const (c := ψ0Hat 0)))).add ((continuousOn_const
            (c := 1 / (saturation ρm ρbar : ℂ))).mul hI2c)).sub hI3c |>.congr fun t _ ↦ by
              simp [Matrix.cons_val_one, viscousInhomogPhi]
      · intro t ht; rw [hasDerivAt_pi]; intro i; rcases fin2 i with rfl | rfl
        · rw [show (fun s : ℝ ↦ ![viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 0 s,
              viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 0 s] 0) =
              fun s ↦ ψ0Hat 0 + ∫ u in (0 : ℝ)..s, F1 0 u by ext s; simp [viscousInhomogPsi]]
          convert (hasDerivAt_const t (ψ0Hat 0)).add (prim_Icc hT hF1 ht).1 using 1
          simp [linearSymbolSigma_apply, mulVec, dotProduct]
        · rw [show (fun s : ℝ ↦ ![viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 0 s,
              viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 0 s] 1) = fun s ↦ φTHat 0 +
              ((T : ℂ) - s) / (saturation ρm ρbar : ℂ) * ψ0Hat 0 + (1 / (saturation ρm ρbar : ℂ)) *
              (∫ u in s..T, ∫ v in (0 : ℝ)..u, F1 0 v) - ∫ u in s..T, F2 0 u by
            ext s; simp [viscousInhomogPhi]]
          have hlin : HasDerivAt (fun s : ℝ ↦ φTHat 0 + ((T : ℂ) - s) / (saturation ρm ρbar : ℂ) *
              ψ0Hat 0) (-(ψ0Hat 0 / (saturation ρm ρbar : ℂ))) t := by
            convert ((((drv_ofReal t).const_sub (T : ℂ)).div_const (saturation ρm ρbar : ℂ)
              ).mul_const (ψ0Hat 0)).const_add (φTHat 0) using 1; ring
          convert (hlin.add ((prim_Icc hT hI1c ht).2.const_mul _)).sub
            (prim_Icc hT hF2 ht).2 using 1
          simp [linearSymbolSigma_apply, viscousInhomogPsi, mulVec, dotProduct]; ring
    · have hf := (sat_pos hρ₀ hρ).ne'; have hθ := thetaSigma_ne_zero hρ₀ hρ hσ hξ
      let rC : ℂ := ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)
      have hrC : rC ≠ 0 := Complex.ofReal_ne_zero.mpr (xi_r_pos hξ hσ).ne'
      let Pinv := eigenMatrixInvSigma ρm ρbar σ ξ
      let g : Fin 2 → ℝ → ℂ := fun j s ↦ (Pinv *ᵥ ![F1 ξ s, F2 ξ s]) j
      have hgc (j : Fin 2) : ContinuousOn (g j) (Icc 0 T) := by
        simp only [g, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]; exact (continuousOn_const.mul hF1).add (continuousOn_const.mul hF2)
      have hS1c : ContinuousOn (fun t ↦ viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t) (Icc 0 T) :=
        continuousOn_forwardDuhamel hT.le (lambda1Sigma ρm ρbar σ)
          (fun ν ↦ ((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ)) (F := fun ν s ↦ (eigenMatrixInvSigma ρm ρbar σ ν
            *ᵥ ![F1 ν s, F2 ν s]) 0) (ξ := ξ) (hgc 0)
      have hS2c : ContinuousOn (fun t ↦ viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t) (Icc 0 T) :=
        (continuousOn_backwardDuhamel hT.le (lambda2Sigma ρm ρbar σ)
          (fun ν ↦ ((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ)) (F := fun ν s ↦ (eigenMatrixInvSigma ρm ρbar σ ν
            *ᵥ ![F1 ν s, F2 ν s]) 1) (ξ := ξ) (hgc 1)).neg
      let ψE := viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2
      let φE := viscousEffPhiT ρm ρbar σ T φTHat F1 F2
      have hdec (t : ℝ) : ![viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t,
          viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t] =
          ![viscousLinearPsi ρm ρbar σ T ψE φE ξ t, viscousLinearPhi ρm ρbar σ T ψE φE ξ t] +
          eigenMatrixSigma ρm ρbar σ ξ *ᵥ ![rC⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t,
            rC⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t] := by
        ext i; rcases fin2 i with rfl | rfl <;>
          simp [viscousInhomogPsi, viscousInhomogPhi, hξ, ψE, φE, rC]
      have hlind := viscousLinear_hasDerivAt (T := T) hρ₀ hρ hσ ψE φE ξ
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [funext hdec]
        refine (continuous_iff_continuousAt.mpr fun t ↦ (hlind t).continuousAt).continuousOn.add ?_
        rw [continuousOn_pi]; intro i; simp only [mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (continuousOn_const.mul (continuousOn_const.mul hS1c)).add
          (continuousOn_const.mul (continuousOn_const.mul hS2c))
      · intro t ht; let S : Fin 2 → ℂ := ![rC⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t,
          rC⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t]
        have hd1 : HasDerivAt (fun u ↦ rC⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ u)
            (lambda1Sigma ρm ρbar σ ξ * S 0 + g 0 t) t :=
          (duhamel_drv_scaled hT (lambda1Sigma ρm ρbar σ ξ) rC hrC (hgc 0) ht).1
        have hd2 : HasDerivAt (fun u ↦ rC⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ u)
            (lambda2Sigma ρm ρbar σ ξ * S 1 + g 1 t) t :=
          (duhamel_drv_scaled hT (lambda2Sigma ρm ρbar σ ξ) rC hrC (hgc 1) ht).2
        have hsrc : eigenMatrixSigma ρm ρbar σ ξ *ᵥ ![g 0 t, g 1 t] = ![F1 ξ t, F2 ξ t] := by
          rw [show ![g 0 t, g 1 t] = Pinv *ᵥ ![F1 ξ t, F2 ξ t] by
            ext i; rcases fin2 i with rfl | rfl <;> rfl, mulVec_mulVec,
            eigenMatrixSigma_mul_inv hf hθ, one_mulVec]
        have hS_eq : ![lambda1Sigma ρm ρbar σ ξ * S 0 + g 0 t,
            lambda2Sigma ρm ρbar σ ξ * S 1 + g 1 t] =
            ![lambda1Sigma ρm ρbar σ ξ * S 0, lambda2Sigma ρm ρbar σ ξ * S 1] + ![g 0 t, g 1 t] :=
          by ext j; rcases fin2 j with rfl | rfl <;> rfl
        rw [funext hdec]; convert (hlind t).add ((mv_drv (eigenMatrixSigma ρm ρbar σ ξ) hd1 hd2
          ).congr_deriv (by rw [hS_eq, mulVec_add, hsrc, ← symSigma_diag_mv hf hθ S])) using 1
        rw [hdec t, mulVec_add]; ring
      · have he := congr_fun (hdec 0) 0; simp only [Matrix.cons_val_zero, Pi.add_apply,
          viscousLinearPsi_zero_time hρ₀ hρ hσ hT.le ψE φE ξ, viscousDuhamelS1_zero, mul_zero,
          mulVec, dotProduct, Fin.sum_univ_two, zero_add] at he
        rw [he]; simp [ψE, viscousEffPsi0, hξ, rC]
      · have he := congr_fun (hdec T) 1; simp only [Matrix.cons_val_one, Pi.add_apply,
          viscousLinearPhi_terminal_time hρ₀ hρ hσ hT.le ψE φE ξ, viscousDuhamelS2_terminal,
          mul_zero, mulVec, dotProduct, Fin.sum_univ_two, eigenMatrixSigma_apply, Fin.isValue,
          one_ne_zero, eigenVec1Sigma, eigenVec2Sigma] at he
        change viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ T =
          φE ξ + (1 * (rC⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ T) + 1 * 0) at he
        rw [he]; simp [φE, viscousEffPhiT, hξ, rC]
  obtain ⟨hcont, hode, h0, hT'⟩ := hsol
  refine ⟨hcont, hode, h0, hT', fun y hyc hyo hy0 hyT t ht ↦ ?_⟩
  have hwu := viscousLinear_unique hρ₀ hρ hσ hT (ψ0Hat := 0) (φTHat := 0) (ξ := ξ) (hyc.sub hcont)
    (fun s hs ↦ by convert (hyo s hs).sub (hode s hs) using 1; dsimp; rw [mulVec_sub]; ring)
    (by simp [hy0, h0]) (by simp [hyT, hT']) t ht
  have hz : ![viscousLinearPsi ρm ρbar σ T 0 0 ξ t, viscousLinearPhi ρm ρbar σ T 0 0 ξ t] = 0 := by
    ext i; rcases fin2 i with rfl | rfl <;>
      simp [viscousLinearPsi, viscousLinearPhi, viscousModeU0, viscousModeVT, mulVec, dotProduct]
  rw [hz] at hwu; exact sub_eq_zero.mp hwu
/-- Viscous decay rate $c_{\mathrm{nl},\sigma} = \mathrm{viscousDecayRate} / 2$. -/
def viscousNonlinearDecayRate (ρm ρbar : ℝ) : ℝ := viscousDecayRate ρm ρbar / 2
theorem viscousNonlinearDecayRate_pos {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    0 < viscousNonlinearDecayRate ρm ρbar := half_pos (viscousDecayRate_pos hρ₀ hρ)
private lemma lambdaSigma_re_bounds {r b σ : ℝ} (h0 : 0 < b) (h : b < r / 2) (hσ : 0 ≤ σ)
    (ξ : Plane) : (lambda1Sigma r b σ ξ).re ≤ -2 * viscousNonlinearDecayRate r b *
      (‖ξ‖ + σ * ‖ξ‖ ^ 2) ∧ 2 * viscousNonlinearDecayRate r b * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ≤
      (lambda2Sigma r b σ ξ).re := by
  rw [lambda1Sigma_re, lambda2Sigma_re, viscousNonlinearDecayRate, viscousDecayRate]
  have := viscousThetaLower_mul_le_re h0 h hσ ξ; exact ⟨by linarith, by linarith⟩
private lemma viscous_Pinv_pt {r b σ M1 M2 w : ℝ} {k : ℕ} (h0 : 0 < b) (h : b < r / 2)
    (hσ : 0 ≤ σ) {ξ : Plane} (hξ : ξ ≠ 0) (hw : 0 ≤ w) (v0 v1 : ℂ)
    (h1 : (1 + ‖ξ‖) ^ k * ‖v0‖ ≤ M1 * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * w)
    (h2 : (1 + ‖ξ‖) ^ k * ‖v1‖ ≤ M2 * w) (j : Fin 2) :
    let CP := 1 / (saturation r b * viscousThetaLower r b) +
      (viscousThetaUpper r b / 2 + b + 1) / viscousThetaLower r b
    (1 + ‖ξ‖) ^ k * ‖(eigenMatrixInvSigma r b σ ξ *ᵥ ![v0, v1]) j‖ ≤ 2 * CP * max M1 M2 * w := by
  intro CP; have hf := sat_pos h0 h; have hL := viscousThetaLower_pos h0 h
  have hU := viscousThetaUpper_pos h0 h; let ρ := ‖ξ‖ + σ * ‖ξ‖ ^ 2; have hρ := xi_r_pos hξ hσ
  have hθ_ge : viscousThetaLower r b * ρ ≤ ‖thetaSigma r b σ ξ‖ :=
    (viscousThetaLower_mul_le_re h0 h hσ ξ).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hθ_pos : 0 < ‖thetaSigma r b σ ξ‖ := (mul_pos hL hρ).trans_le hθ_ge
  obtain ⟨hqp, hqm⟩ := norm_thetaSigma_half_pm_le h0 h hσ ξ
  let A := 1 / (saturation r b * viscousThetaLower r b)
  let B := (viscousThetaUpper r b / 2 + b + 1) / viscousThetaLower r b
  have hdiv_r {z : ℂ} (hz : ‖z‖ ≤ (viscousThetaUpper r b / 2 + b + 1) * ρ) :
      ‖z‖ / ‖thetaSigma r b σ ξ‖ ≤ B := (div_le_div_iff₀ hθ_pos hL).mpr (by nlinarith [hθ_ge])
  have hc0 : 1 / (saturation r b * ‖thetaSigma r b σ ξ‖) * ‖v0‖ ≤ A * (‖v0‖ / ρ) := by
    rw [show A * (‖v0‖ / ρ) = (saturation r b * viscousThetaLower r b * ρ)⁻¹ * ‖v0‖ by
      dsimp [A]; rw [one_div, mul_inv, mul_inv, mul_div_assoc', mul_assoc]; ring, one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by nlinarith)) (norm_nonneg _)
  have hPj : ‖(eigenMatrixInvSigma r b σ ξ *ᵥ ![v0, v1]) j‖ ≤ CP * (‖v0‖ / ρ + ‖v1‖) := by
    have hA_le : A ≤ A + B := le_add_of_nonneg_right (by positivity)
    have hB_le : B ≤ A + B := le_add_of_nonneg_left (by positivity)
    have := mul_le_mul_of_nonneg_right hA_le (div_nonneg (norm_nonneg v0) hρ.le)
    have := mul_le_mul_of_nonneg_right hB_le (norm_nonneg v1)
    change _ ≤ (A + B) * (‖v0‖ / ρ + ‖v1‖)
    rcases fin2 j with rfl | rfl <;> simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      eigenMatrixInvSigma_apply, one_ne_zero, reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> refine (norm_add_le _ _).trans ?_ <;>
      simp only [norm_mul, norm_div, norm_one, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hf.le]
    · have := mul_le_mul_of_nonneg_right (hdiv_r hqm) (norm_nonneg v1); linarith
    · have := mul_le_mul_of_nonneg_right (hdiv_r hqp) (norm_nonneg v1); linarith
  have h1' : (1 + ‖ξ‖) ^ k * (‖v0‖ / ρ) ≤ max M1 M2 * w := by
    rw [mul_div_assoc', div_le_iff₀ hρ]
    exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left M1 M2)
      hρ.le) hw).trans_eq (by ring))
  have hk_nn : 0 ≤ (1 + ‖ξ‖) ^ k := pow_nonneg (by linarith [norm_nonneg ξ]) k
  have hCP_nn : 0 ≤ CP := by dsimp [CP]; positivity
  calc (1 + ‖ξ‖) ^ k * ‖(eigenMatrixInvSigma r b σ ξ *ᵥ ![v0, v1]) j‖
      ≤ (1 + ‖ξ‖) ^ k * (CP * (‖v0‖ / ρ + ‖v1‖)) := mul_le_mul_of_nonneg_left hPj hk_nn
    _ = CP * ((1 + ‖ξ‖) ^ k * (‖v0‖ / ρ) + (1 + ‖ξ‖) ^ k * ‖v1‖) := by ring
    _ ≤ CP * (max M1 M2 * w + max M1 M2 * w) := mul_le_mul_of_nonneg_left
        (add_le_add h1' (h2.trans (mul_le_mul_of_nonneg_right (le_max_right M1 M2) hw))) hCP_nn
    _ = 2 * CP * max M1 M2 * w := by ring
theorem viscousDuhamel_fbSplitWeight_le {ρm ρbar σ T ε₁ ε₂ M : ℝ}
    (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (hσ : 0 ≤ σ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hM : 0 ≤ M)
    {k : ℕ} {F1 F2 : Plane → ℝ → ℂ} {ξ : Plane} (hξ : ξ ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hF1 : ∀ᵐ s ∂volume, s ∈ Icc 0 T → (1 + ‖ξ‖) ^ k * ‖F1 ξ s‖ ≤
      M * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * fbSplitWeight (viscousNonlinearDecayRate ρm ρbar) T ε₁ ε₂ ξ s)
    (hF2 : ∀ᵐ s ∂volume, s ∈ Icc 0 T → (1 + ‖ξ‖) ^ k * ‖F2 ξ s‖ ≤
      M * fbSplitWeight (viscousNonlinearDecayRate ρm ρbar) T ε₁ ε₂ ξ s) :
    let CP := 1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) +
      (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar
    let K := 2 * CP / viscousNonlinearDecayRate ρm ρbar
    (1 + ‖ξ‖) ^ k * ‖viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t‖ ≤
        K * M * fbSplitWeight (viscousNonlinearDecayRate ρm ρbar) T ε₁ ε₂ ξ t ∧
      (1 + ‖ξ‖) ^ k * ‖viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t‖ ≤
        K * M * fbSplitWeight (viscousNonlinearDecayRate ρm ρbar) T ε₁ ε₂ ξ t := by
  intro CP K; let c := viscousNonlinearDecayRate ρm ρbar
  have hf := sat_pos hρ₀ hρ; have hL := viscousThetaLower_pos hρ₀ hρ
  have hU := viscousThetaUpper_pos hρ₀ hρ; have hc := viscousNonlinearDecayRate_pos hρ₀ hρ
  have hCP : 0 < CP := by dsimp [CP]; positivity
  obtain ⟨hlam1, hlam2⟩ := lambdaSigma_re_bounds hρ₀ hρ hσ ξ
  have hae (j : Fin 2) : ∀ᵐ s ∂volume, s ∈ Icc 0 T → (1 + ‖ξ‖) ^ k *
      ‖(eigenMatrixInvSigma ρm ρbar σ ξ *ᵥ ![F1 ξ s, F2 ξ s]) j‖ ≤
      2 * CP * M * fbSplitWeight c T ε₁ ε₂ ξ s := by
    filter_upwards [hF1, hF2] with s hs1 hs2 hsT
    have hw : 0 ≤ fbSplitWeight c T ε₁ ε₂ ξ s := by rw [fbSplitWeight_apply]; positivity
    have hpt := viscous_Pinv_pt hρ₀ hρ hσ hξ hw (F1 ξ s) (F2 ξ s) (hs1 hsT) (hs2 hsT) j
    rwa [max_self] at hpt
  have hS1 := forwardDuhamel_fbSplitWeight_le (c := c) (T := T) (σ := σ) (ε₁ := ε₁) (ε₂ := ε₂)
    (M := 2 * CP * M) hc hσ hε₁ hε₂ (by positivity) (μ := lambda1Sigma ρm ρbar σ)
    (F := fun ν s ↦ (eigenMatrixInvSigma ρm ρbar σ ν *ᵥ ![F1 ν s, F2 ν s]) 0) hlam1 ht (hae 0)
  have hS2 := backwardDuhamel_fbSplitWeight_le (c := c) (T := T) (σ := σ) (ε₁ := ε₁) (ε₂ := ε₂)
    (M := 2 * CP * M) hc hσ hε₁ hε₂ (by positivity) (μ := lambda2Sigma ρm ρbar σ)
    (F := fun ν s ↦ (eigenMatrixInvSigma ρm ρbar σ ν *ᵥ ![F1 ν s, F2 ν s]) 1) hlam2 ht (hae 1)
  refine ⟨by simpa [viscousDuhamelS1, K, c, div_mul_eq_mul_div, mul_assoc] using hS1, ?_⟩
  rw [viscousDuhamelS2, norm_neg]; simpa [K, c, div_mul_eq_mul_div, mul_assoc] using hS2
theorem viscousInhomog_weightedFourierNorm_le {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) (hσ : 0 ≤ σ) (_hT : 0 < T) (k : ℕ) {F1 F2 : Plane → ℝ → ℂ}
    (hF1m : AEStronglyMeasurable (Function.uncurry F1) (volume.prod (volume.restrict (Icc 0 T))))
    (hF2m : AEStronglyMeasurable (Function.uncurry F2) (volume.prod (volume.restrict (Icc 0 T))))
    (hF1s : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F1 ξ t) volume)
    (hF2s : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F2 ξ t) volume)
    {M1 M2 : ℝ} (hM1 : 0 ≤ M1) (_hM2 : 0 ≤ M2)
    (hF1 : ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ k * ‖F1 ξ t‖ ≤
      M1 * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * fbDecayWeight (viscousNonlinearDecayRate ρm ρbar) T ξ t)
    (hF2 : ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ k * ‖F2 ξ t‖ ≤
      M2 * fbDecayWeight (viscousNonlinearDecayRate ρm ρbar) T ξ t) :
    let c := viscousNonlinearDecayRate ρm ρbar
    let CP := 1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) +
      (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar
    let K := 2 * CP / c
    weightedFourierNorm c T k (viscousDuhamelS1 ρm ρbar σ F1 F2) ≤ K * max M1 M2 ∧
      weightedFourierNorm c T k (viscousDuhamelS2 ρm ρbar σ T F1 F2) ≤ K * max M1 M2 := by
  intro c CP K; have hc := viscousNonlinearDecayRate_pos hρ₀ hρ
  have hf := sat_pos hρ₀ hρ; have hL := viscousThetaLower_pos hρ₀ hρ
  have hU := viscousThetaUpper_pos hρ₀ hρ; have hCP : 0 < CP := by dsimp [CP]; positivity
  have hMM : 0 ≤ max M1 M2 := le_max_of_le_left hM1
  have hθm : Measurable (thetaSigma ρm ρbar σ) :=
    (continuous_thetaSigma hρ₀.le hρ.le σ).measurable
  have hc0 : Measurable (fun ξ : Plane ↦ (ξ 0 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp cont0.measurable
  have hsm : Measurable (fun ξ : Plane ↦ ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.mul (measurable_norm.pow_const 2))
  have hPm (i j : Fin 2) : Measurable (fun ξ : Plane ↦ eigenMatrixInvSigma ρm ρbar σ ξ i j) := by
    rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
      simp only [eigenMatrixInvSigma_apply, Fin.isValue, reduceIte, one_ne_zero]
    · exact measurable_const.div (measurable_const.mul hθm)
    · exact (((hθm.div_const _).sub (measurable_const.mul hc0)).sub hsm).div hθm
    · exact measurable_const.div (measurable_const.mul hθm)
    · exact (((hθm.div_const _).add (measurable_const.mul hc0)).add hsm).div hθm
  let G (j : Fin 2) : Plane → ℝ → ℂ := fun ξ s ↦
    (eigenMatrixInvSigma ρm ρbar σ ξ *ᵥ ![F1 ξ s, F2 ξ s]) j
  have hGm (j : Fin 2) : AEStronglyMeasurable (Function.uncurry (G j))
      (volume.prod (volume.restrict (Icc 0 T))) := by
    simp only [Function.uncurry_def, G, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ((hPm j 0).aestronglyMeasurable.comp_fst.mul hF1m).add
      ((hPm j 1).aestronglyMeasurable.comp_fst.mul hF2m)
  have hGs (j : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 T) :
      AEStronglyMeasurable (fun ξ ↦ G j ξ t) volume := by
    simp only [G, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ((hPm j 0).aestronglyMeasurable.mul (hF1s t ht)).add
      ((hPm j 1).aestronglyMeasurable.mul (hF2s t ht))
  have hGae (j : Fin 2) : ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ k * ‖G j ξ t‖ ≤ 2 * CP * max M1 M2 * fbDecayWeight c T ξ t := fun t ht ↦ by
    filter_upwards [Measure.ae_ne (volume : Measure Plane) 0, hF1 t ht, hF2 t ht] with ξ hξ h1 h2
    exact viscous_Pinv_pt hρ₀ hρ hσ hξ (fbDecayWeight_nonneg c T ξ t) (F1 ξ t) (F2 ξ t) h1 h2 j
  have hGn (j : Fin 2) : weightedFourierNorm c T k (G j) ≤ 2 * CP * max M1 M2 :=
    weightedFourierNorm_le_of_ae_bound (by positivity) (hGs j) (hGae j)
  have hS1 := weightedFourierNorm_viscousForwardDuhamel_le (σ := σ) hc hσ k
    (continuous_lambda1Sigma hρ₀.le hρ.le σ).aestronglyMeasurable
    (fun ξ ↦ (lambdaSigma_re_bounds hρ₀ hρ hσ ξ).1) (hGm 0)
    ((weightedFourierENorm_le_of_ae_bound (hGs 0) (hGae 0)).trans_lt ENNReal.ofReal_lt_top)
  have hS2 := weightedFourierNorm_viscousBackwardDuhamel_le (σ := σ) hc hσ k
    (continuous_lambda2Sigma hρ₀.le hρ.le σ).aestronglyMeasurable
    (fun ξ ↦ (lambdaSigma_re_bounds hρ₀ hρ hσ ξ).2) (hGm 1)
    ((weightedFourierENorm_le_of_ae_bound (hGs 1) (hGae 1)).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨?_, ?_⟩
  · exact (show viscousDuhamelS1 ρm ρbar σ F1 F2 = fun ξ (t : ℝ) ↦ ∫ s in (0 : ℝ)..t,
      cexp (lambda1Sigma ρm ρbar σ ξ * ((t : ℂ) - s)) * ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        G 0 ξ s from rfl) ▸ hS1.trans
      ((mul_le_mul_of_nonneg_left (hGn 0) (by positivity)).trans_eq (by dsimp [K]; ring))
  · rw [show viscousDuhamelS2 ρm ρbar σ T F1 F2 = -fun ξ (t : ℝ) ↦ ∫ s in t..T,
      cexp (-lambda2Sigma ρm ρbar σ ξ * ((s : ℂ) - t)) * ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        G 1 ξ s from rfl, weightedFourierNorm_neg]
    exact hS2.trans
      ((mul_le_mul_of_nonneg_left (hGn 1) (by positivity)).trans_eq (by dsimp [K]; ring))

/-! ### Public definitional unfoldings and matrix entry bounds for downstream fixed-point modules -/

theorem viscousThetaLower_def (ρm ρbar : ℝ) :
    viscousThetaLower ρm ρbar = min (thetaLowerConst ρm ρbar / 2) 1 := by rw [viscousThetaLower]
theorem viscousDecayRate_def (ρm ρbar : ℝ) :
    viscousDecayRate ρm ρbar = viscousThetaLower ρm ρbar / 2 := by rw [viscousDecayRate]
theorem viscousNonlinearDecayRate_def (ρm ρbar : ℝ) :
    viscousNonlinearDecayRate ρm ρbar = viscousDecayRate ρm ρbar / 2 := by
  rw [viscousNonlinearDecayRate]
theorem one_le_viscousLinearBoundConst (ρm ρbar : ℝ) :
    1 ≤ viscousLinearBoundConst ρm ρbar := by rw [viscousLinearBoundConst]; exact le_max_left 1 _
theorem eigenVec1Sigma_def (ρm ρbar σ : ℝ) (ξ : Plane) :
    eigenVec1Sigma ρm ρbar σ ξ = ![(saturation ρm ρbar : ℂ) *
      (thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)), 1] := by
  rw [eigenVec1Sigma]
theorem eigenVec2Sigma_def (ρm ρbar σ : ℝ) (ξ : Plane) :
    eigenVec2Sigma ρm ρbar σ ξ = ![(saturation ρm ρbar : ℂ) *
      (-thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)), 1] := by
  rw [eigenVec2Sigma]
theorem viscousDenom_def (ρm ρbar σ T : ℝ) (ξ : Plane) :
    viscousDenom ρm ρbar σ T ξ = (saturation ρm ρbar : ℂ) *
      (thetaSigma ρm ρbar σ ξ / 2 * (1 + cexp (-thetaSigma ρm ρbar σ ξ * (T : ℂ))) +
        (((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) + I * (ρbar : ℂ) * (ξ 0 : ℂ)) *
          (1 - cexp (-thetaSigma ρm ρbar σ ξ * (T : ℂ)))) := by rw [viscousDenom]
theorem viscousModeU0_def (ρm ρbar σ T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    viscousModeU0 ρm ρbar σ T ψ0Hat φTHat ξ =
      (ψ0Hat ξ + cexp (-lambda2Sigma ρm ρbar σ ξ * (T : ℂ)) * (saturation ρm ρbar : ℂ) *
        (thetaSigma ρm ρbar σ ξ / 2 - I * (ρbar : ℂ) * (ξ 0 : ℂ) - ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          φTHat ξ) / viscousDenom ρm ρbar σ T ξ := by rw [viscousModeU0]
theorem viscousModeVT_def (ρm ρbar σ T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    viscousModeVT ρm ρbar σ T ψ0Hat φTHat ξ =
      (-cexp (lambda1Sigma ρm ρbar σ ξ * (T : ℂ)) * ψ0Hat ξ + (saturation ρm ρbar : ℂ) *
        (thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          φTHat ξ) / viscousDenom ρm ρbar σ T ξ := by rw [viscousModeVT]
theorem viscousLinearPsi_def (ρm ρbar σ T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) (t : ℝ) :
    viscousLinearPsi ρm ρbar σ T ψ0Hat φTHat ξ t =
      if ξ = 0 then ψ0Hat 0 else (eigenMatrixSigma ρm ρbar σ ξ *ᵥ
        ![cexp (lambda1Sigma ρm ρbar σ ξ * (t : ℂ)) * viscousModeU0 ρm ρbar σ T ψ0Hat φTHat ξ,
          cexp (-lambda2Sigma ρm ρbar σ ξ * ((T - t : ℝ) : ℂ)) *
            viscousModeVT ρm ρbar σ T ψ0Hat φTHat ξ]) 0 := by rw [viscousLinearPsi]
theorem viscousLinearPhi_def (ρm ρbar σ T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) (t : ℝ) :
    viscousLinearPhi ρm ρbar σ T ψ0Hat φTHat ξ t =
      if ξ = 0 then φTHat 0 + ((T - t : ℝ) : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0 else
        (eigenMatrixSigma ρm ρbar σ ξ *ᵥ
          ![cexp (lambda1Sigma ρm ρbar σ ξ * (t : ℂ)) * viscousModeU0 ρm ρbar σ T ψ0Hat φTHat ξ,
            cexp (-lambda2Sigma ρm ρbar σ ξ * ((T - t : ℝ) : ℂ)) *
              viscousModeVT ρm ρbar σ T ψ0Hat φTHat ξ]) 1 := by rw [viscousLinearPhi]
theorem viscousDuhamelS1_def (ρm ρbar σ : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) :
    viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t =
      ∫ s in (0 : ℝ)..t, cexp (lambda1Sigma ρm ρbar σ ξ * ((t : ℂ) - s)) *
        ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          (eigenMatrixInvSigma ρm ρbar σ ξ *ᵥ ![F1 ξ s, F2 ξ s]) 0 := by rw [viscousDuhamelS1]
theorem viscousDuhamelS2_def (ρm ρbar σ T : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) :
    viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t =
      -∫ s in t..T, cexp (-lambda2Sigma ρm ρbar σ ξ * ((s : ℂ) - t)) *
        ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          (eigenMatrixInvSigma ρm ρbar σ ξ *ᵥ ![F1 ξ s, F2 ξ s]) 1 := by rw [viscousDuhamelS2]
theorem viscousEffPsi0_def (ρm ρbar σ T : ℝ) (ψ0Hat : Plane → ℂ) (F1 F2 : Plane → ℝ → ℂ)
    (ξ : Plane) : viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2 ξ =
      if ξ = 0 then ψ0Hat 0 else ψ0Hat ξ - eigenMatrixSigma ρm ρbar σ ξ 0 1 *
        (((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ 0) := by
  rw [viscousEffPsi0]
theorem viscousEffPhiT_def (ρm ρbar σ T : ℝ) (φTHat : Plane → ℂ) (F1 F2 : Plane → ℝ → ℂ)
    (ξ : Plane) : viscousEffPhiT ρm ρbar σ T φTHat F1 F2 ξ =
      if ξ = 0 then φTHat 0 else
        φTHat ξ - ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ T := by
  rw [viscousEffPhiT]
theorem viscousInhomogPsi_def (ρm ρbar σ T : ℝ) (ψ0Hat φTHat : Plane → ℂ)
    (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) :
    viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t =
      if ξ = 0 then ψ0Hat 0 + ∫ s in (0 : ℝ)..t, F1 0 s else
        viscousLinearPsi ρm ρbar σ T (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2)
          (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ t + (eigenMatrixSigma ρm ρbar σ ξ *ᵥ
          ![((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t,
            ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t]) 0 := by
  rw [viscousInhomogPsi]
theorem viscousInhomogPhi_def (ρm ρbar σ T : ℝ) (ψ0Hat φTHat : Plane → ℂ)
    (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) :
    viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t =
      if ξ = 0 then φTHat 0 + ((T - t : ℝ) : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0 +
          (1 / (saturation ρm ρbar : ℂ)) * (∫ s in t..T, ∫ u in (0 : ℝ)..s, F1 0 u) -
          ∫ s in t..T, F2 0 s else
        viscousLinearPhi ρm ρbar σ T (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2)
          (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ t + (eigenMatrixSigma ρm ρbar σ ξ *ᵥ
          ![((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t,
            ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t]) 1 := by
  rw [viscousInhomogPhi]
theorem norm_eigenMatrixSigma_row0_le {ρm ρbar σ : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (ξ : Plane) (j : Fin 2) :
    ‖eigenMatrixSigma ρm ρbar σ ξ 0 j‖ ≤
      saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) * (‖ξ‖ + σ * ‖ξ‖ ^ 2) := by
  have hf := sat_pos hρ₀ hρ; obtain ⟨hqp, hqm⟩ := norm_thetaSigma_half_pm_le hρ₀ hρ hσ ξ
  rcases fin2 j with rfl | rfl
  · simp only [eigenMatrixSigma_apply, Fin.isValue, reduceIte, eigenVec1Sigma,
      Matrix.cons_val_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hf.le]
    exact (mul_le_mul_of_nonneg_left hqp hf.le).trans_eq (by ring)
  · rw [show eigenMatrixSigma ρm ρbar σ ξ 0 1 = -((saturation ρm ρbar : ℂ) *
        (thetaSigma ρm ρbar σ ξ / 2 - I * (ρbar : ℂ) * (ξ 0 : ℂ) - ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)))
        by simp [eigenVec2Sigma]; ring, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hf.le]
    exact (mul_le_mul_of_nonneg_left hqm hf.le).trans_eq (by ring)

end Papers.arxiv_2310_06449
