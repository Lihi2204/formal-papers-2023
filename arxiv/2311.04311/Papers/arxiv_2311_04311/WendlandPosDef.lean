module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cavoretto, Alessandra De Rossi,
   Sandro Lancellotti, "Bayesian Approach for Radial Kernel Parameter Tuning", arXiv:2311.04311,
   https://arxiv.org/abs/2311.04311. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Mathlib.Analysis.Fourier.FourierTransform

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Strict Positive Definiteness and Regularity of Wendland $C^2$ and Matérn $5/2$ Kernels

This module formalizes the analytical properties of two radial basis kernels used in scattered-data
interpolation, least-squares approximation, and Bayesian hyperparameter optimization:

1. **Wendland's $C^2$ ($\mathrm{W2}$) kernel**:
   $\varphi(\varepsilon r) = \max(1 - \varepsilon r, 0)^4 (4\varepsilon r + 1)$,
   $\kappa_\varepsilon(x, z) = \varphi(\varepsilon \|x - z\|)$, establishing its relation to
   $\phi_{3,1}$, compact support on closed balls of radius $\varepsilon^{-1}$ ($\varepsilon > 0$),
   global $C^2$ regularity on any real inner-product space, explicit radial 3D Fourier transform,
   positivity and $L^1(\mathbb{R}^3)$ integrability of $\widehat{\varphi}$, and unconditional strict
   positive definiteness (`Matrix.IsStrictlyPosDefKernel`) on `EuclideanSpace ℝ (Fin d)` for all
   $d \le 3$ and $\varepsilon > 0$.
2. **Matérn $5/2$ kernel**:
   $k_{\ell}(x, z) = \bigl(1 + \frac{\sqrt{5}\,\|x - z\|}{\ell} +
   \frac{5\,\|x - z\|^2}{3\ell^2}\bigr) \exp(-\sqrt{5}\,\|x - z\|/\ell)$, establishing its Gaussian
   scale-mixture representation via the fourth-moment Cauchy--Schlömilch subordination integral and
   deducing unconditional strict positive definiteness for every $\ell > 0$ on arbitrary real
   inner-product spaces.

## Main declarations

* `Papers.arxiv_2311_04311.wendlandC2Profile`, `Papers.arxiv_2311_04311.wendlandC2Kernel`,
  `Papers.arxiv_2311_04311.wendlandC2Kernel_support`,
  `Papers.arxiv_2311_04311.contDiff_wendlandC2Kernel`
* `Papers.arxiv_2311_04311.wendland3DFourierRad`,
  `Papers.arxiv_2311_04311.wendland3DFourierRad_pos`,
  `Papers.arxiv_2311_04311.fourier_wendlandC2Profile_three`,
  `Papers.arxiv_2311_04311.integrable_fourier_wendlandC2Profile_three`
* `Papers.arxiv_2311_04311.isStrictlyPosDefKernel_wendlandC2Kernel_three`,
  `Papers.arxiv_2311_04311.isStrictlyPosDefKernel_wendlandC2Kernel`
* `Papers.arxiv_2311_04311.matern52Profile`, `Papers.arxiv_2311_04311.matern52Kernel`,
  `Papers.arxiv_2311_04311.integral_Ioi_pow_four_mul_exp_neg_sq_sub_div_sq`,
  `Papers.arxiv_2311_04311.matern52Profile_eq_integral`,
  `Papers.arxiv_2311_04311.isStrictlyPosDefKernel_matern52Kernel`

## Source correspondence

`revised_jcam_paper_clean_version.tex`:
* Section 5 (lines 583--598, $\mathrm{W2}$) and line 607 (compact support): `wendlandC2Profile`,
  `wendlandC2Kernel`, `wendlandC2Kernel_support`, `contDiff_wendlandC2Kernel`,
  `isStrictlyPosDefKernel_wendlandC2Kernel`.
* Section 5 (line 566) and Section 7 (line 1094) (Matérn $5/2$ kernel): `matern52Profile`,
  `matern52Kernel`, `matern52Profile_eq_integral`, `isStrictlyPosDefKernel_matern52Kernel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_04311

open MeasureTheory Set Filter Function ContinuousLinearMap InnerProductSpace Matrix
open scoped InnerProductSpace Topology ContDiff FourierTransform Real

/-! ### 1. Wendland $C^2$ ($\mathrm{W2}$) Kernel, Support, and Global $C^2$ Regularity -/

/-- The Wendland $C^2$ radial profile $\varphi(r) = \max(1 - r, 0)^4 (4r + 1)$ on $\mathbb{R}$. -/
def wendlandC2Profile (r : ℝ) : ℝ := max (1 - r) 0 ^ 4 * (4 * r + 1)

/-- Definitional unfolding of `wendlandC2Profile`. -/
theorem wendlandC2Profile_def (r : ℝ) :
    wendlandC2Profile r = max (1 - r) 0 ^ 4 * (4 * r + 1) := by rfl

/-- Pointwise evaluation of `wendlandC2Profile`. -/
@[simp, grind =]
theorem wendlandC2Profile_apply (r : ℝ) :
    wendlandC2Profile r = max (1 - r) 0 ^ 4 * (4 * r + 1) := by rfl

/-- Relation between `wendlandC2Profile` and Wendland's radial walk $\phi_{3,1}$. -/
theorem wendlandC2Profile_eq_twenty_mul_phi31 (r : ℝ) :
    wendlandC2Profile r = 20 * Wendland.wendlandPhi31 r := by
  rw [wendlandC2Profile_def, Wendland.wendlandPhi31_eq]; ring

/-- `wendlandC2Profile` vanishes for all $r \ge 1$. -/
theorem wendlandC2Profile_of_one_le {r : ℝ} (hr : 1 ≤ r) : wendlandC2Profile r = 0 := by
  rw [wendlandC2Profile_def, max_eq_right (sub_nonpos.mpr hr)]; ring

/-- `wendlandC2Profile r` is nonnegative for all $r \ge 0$. -/
theorem wendlandC2Profile_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ wendlandC2Profile r := by
  rw [wendlandC2Profile_def]; positivity

section SeminormedWendland
variable {V : Type*} [SeminormedAddCommGroup V]

/-- The Wendland $C^2$ radial kernel with shape parameter $\varepsilon \in \mathbb{R}$. -/
noncomputable def wendlandC2Kernel (ε : ℝ) (x z : V) : ℝ := wendlandC2Profile (ε * ‖x - z‖)

/-- Definitional unfolding of `wendlandC2Kernel`. -/
theorem wendlandC2Kernel_def (ε : ℝ) (x z : V) :
    wendlandC2Kernel ε x z = wendlandC2Profile (ε * ‖x - z‖) := by rfl

/-- Pointwise evaluation of `wendlandC2Kernel`. -/
@[simp, grind =]
theorem wendlandC2Kernel_apply (ε : ℝ) (x z : V) :
    wendlandC2Kernel ε x z = wendlandC2Profile (ε * ‖x - z‖) := by rfl

/-- Symmetry of `wendlandC2Kernel`. -/
theorem wendlandC2Kernel_symm (ε : ℝ) (x z : V) :
    wendlandC2Kernel ε x z = wendlandC2Kernel ε z x := by
  rw [wendlandC2Kernel_def, wendlandC2Kernel_def, norm_sub_rev]

/-- Diagonal evaluation of `wendlandC2Kernel`: $\kappa_\varepsilon(x, x) = 1$. -/
theorem wendlandC2Kernel_self (ε : ℝ) (x : V) : wendlandC2Kernel ε x x = 1 := by simp

/-- Compact support of `wendlandC2Kernel` for $\varepsilon > 0$. -/
theorem wendlandC2Kernel_support {ε : ℝ} (hε : 0 < ε) {x z : V} (hdist : ε⁻¹ ≤ ‖x - z‖) :
    wendlandC2Kernel ε x z = 0 := by
  rw [wendlandC2Kernel_def]; apply wendlandC2Profile_of_one_le
  calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
    _ ≤ ε * ‖x - z‖ := mul_le_mul_of_nonneg_left hdist hε.le

end SeminormedWendland

section RegularityWendland

private lemma hasDerivAt_max_one_sub_pow (n : ℕ) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max (1 - s) 0 ^ (n + 2))
      (-((n + 2 : ℕ) : ℝ) * max (1 - u) 0 ^ (n + 1)) u := by
  have hpoly : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (n + 2))
      (-((n + 2 : ℕ) : ℝ) * (1 - r) ^ (n + 1)) r := fun r ↦
    (((hasDerivAt_id' r).const_sub 1).pow (n + 2)).congr_deriv
      (by rw [show (1 - r) ^ (n + 2 - 1) = (1 - r) ^ (n + 1) by congr 1]; ring)
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · refine ((hpoly u).congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ by
      dsimp only; rw [max_eq_left (sub_nonneg.mpr hs.le)])).congr_deriv ?_
    rw [max_eq_left (sub_nonneg.mpr hlt.le)]
  · rw [show -((n + 2 : ℕ) : ℝ) * max (1 - (1 : ℝ)) 0 ^ (n + 1) = 0 by simp,
      ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
    refine HasDerivWithinAt.union ?_ ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun s hs ↦ by rw [max_eq_right (sub_nonpos.mpr hs), zero_pow (Nat.succ_ne_zero _)])
      (by simp))
    refine ((hpoly 1).hasDerivWithinAt.congr_deriv (by simp)).congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin] with s hs; rw [max_eq_left (sub_nonneg.mpr hs)]
  · rw [show -((n + 2 : ℕ) : ℝ) * max (1 - u) 0 ^ (n + 1) = 0 by
      rw [max_eq_right (sub_nonpos.mpr hgt.le), zero_pow (Nat.succ_ne_zero _), mul_zero]]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    rw [max_eq_right (sub_nonpos.mpr hs.le), zero_pow (Nat.succ_ne_zero _)]

private lemma hasDerivAt_wendlandC2Profile (u : ℝ) :
    HasDerivAt wendlandC2Profile (-20 * u * max (1 - u) 0 ^ 3) u := by
  refine ((hasDerivAt_max_one_sub_pow 2 u).mul (by
    simpa using ((hasDerivAt_id' u).const_mul 4).add_const 1 :
      HasDerivAt (fun s : ℝ ↦ 4 * s + 1) 4 u)).congr_deriv ?_
  rcases le_total u 1 with hu | hu
  · rw [max_eq_left (sub_nonneg.mpr hu)]; push_cast; ring
  · rw [max_eq_right (sub_nonpos.mpr hu)]; simp

private lemma hasFDerivAt_norm_of_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {w : V} (hw : w ≠ 0) :
    HasFDerivAt (fun v : V ↦ ‖v‖) (‖w‖⁻¹ • innerSL ℝ w) w := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm)).comp_hasFDerivAt w
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  change HasFDerivAt (fun v : V ↦ Real.sqrt (‖v‖ ^ 2)) _ w at hsqrt
  rw [show (fun v : V ↦ Real.sqrt (‖v‖ ^ 2)) = fun v : V ↦ ‖v‖ by
    ext v; exact Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg w)] at hsqrt
  refine hsqrt.congr_fderiv ?_; ext u; simp only [smul_apply, two_smul, add_apply, smul_eq_mul]
  field_simp [hnorm]; ring

private lemma hasFDerivAt_wendland_radial {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ε : ℝ) (w : V) :
    HasFDerivAt (fun v : V ↦ wendlandC2Profile (ε * ‖v‖))
      ((-20 * ε ^ 2 * max (1 - ε * ‖w‖) 0 ^ 3) • innerSL ℝ w) w := by
  have h1d : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ wendlandC2Profile (ε * s))
      (ε * (-20 * (ε * r) * max (1 - ε * r) 0 ^ 3)) r := fun r ↦
    ((hasDerivAt_wendlandC2Profile (ε * r)).comp r
      ((hasDerivAt_id' r).const_mul ε)).congr_deriv (by ring)
  by_cases hw : w = 0
  · subst hw; simp only [norm_zero, mul_zero, map_zero, smul_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    have ho := Asymptotics.isLittleO_iff.mp (((h1d 0).congr_deriv (by ring) :
      HasDerivAt (fun s : ℝ ↦ wendlandC2Profile (ε * s)) 0 0).hasFDerivAt.isLittleO.comp_tendsto
      (continuous_norm.tendsto' (0 : V) 0 norm_zero))
    intro δ hδ; filter_upwards [ho hδ] with h hh; simpa [wendlandC2Profile_def] using hh
  · refine ((h1d ‖w‖).comp_hasFDerivAt w (hasFDerivAt_norm_of_ne_zero hw)).congr_fderiv ?_
    ext u; simp only [smul_apply, smul_eq_mul]; field_simp [norm_ne_zero_iff.mpr hw]

private lemma norm_smulRight_le_mul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (A B : V →L[ℝ] ℝ) : ‖A.smulRight B‖ ≤ ‖A‖ * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  simp only [smulRight_apply, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (A.le_opNorm u) (norm_nonneg B)).trans_eq (by ring)

private lemma contDiff_one_truncCube_mul_innerSL {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ε : ℝ) :
    ContDiff ℝ 1 (fun w : V ↦ max (1 - ε * ‖w‖) 0 ^ 3 • innerSL ℝ w) := by
  let L₀ : V →L[ℝ] (V →L[ℝ] ℝ) := innerSL ℝ (E := V)
  let α : V → ℝ := fun w ↦ max (1 - ε * ‖w‖) 0 ^ 3; let H : V → (V →L[ℝ] ℝ) := fun w ↦ α w • L₀ w
  let T : V → (V →L[ℝ] (V →L[ℝ] ℝ)) := fun v ↦
    ((3 * ε * max (1 - ε * ‖v‖) 0 ^ 2 * ‖v‖⁻¹) • L₀ v).smulRight (L₀ v)
  let DH : V → (V →L[ℝ] (V →L[ℝ] ℝ)) := fun w ↦ α w • L₀ - T w
  have hH_deriv : ∀ w : V, HasFDerivAt H (DH w) w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; rw [show DH 0 = L₀ by ext u v; simp [DH, T, α, L₀],
        hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro δ hδ
      have htend : Tendsto (fun v : V ↦ α v - 1) (𝓝 0) (𝓝 0) := by
        simpa [α] using (by unfold α; fun_prop : Continuous fun v : V ↦ α v - 1).tendsto 0
      filter_upwards [Metric.tendsto_nhds.mp htend δ hδ] with h hh
      simp only [H, α, zero_add, norm_zero, mul_zero, sub_zero, max_eq_left zero_le_one, one_pow,
        map_zero, smul_zero]
      rw [show max (1 - ε * ‖h‖) 0 ^ 3 • L₀ h - L₀ h = (α h - 1) • L₀ h by
        ext u; simp only [α, sub_apply, smul_apply, smul_eq_mul]; ring, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by simpa [Real.dist_eq] using hh.le) (innerSL_apply_norm ℝ h).le
        (norm_nonneg _) hδ.le
    · have hα : HasFDerivAt α (-((3 * ε * max (1 - ε * ‖w‖) 0 ^ 2 * ‖w‖⁻¹) • L₀ w)) w :=
        ((((hasDerivAt_max_one_sub_pow 1 (ε * ‖w‖)).comp ‖w‖
          ((hasDerivAt_id' ‖w‖).const_mul ε)).congr_deriv (by push_cast; ring) :
          HasDerivAt (fun r : ℝ ↦ max (1 - ε * r) 0 ^ 3)
            (-(3 * ε * max (1 - ε * ‖w‖) 0 ^ 2)) ‖w‖).comp_hasFDerivAt w
          (hasFDerivAt_norm_of_ne_zero hw)).congr_fderiv
          (by ext u; simp only [L₀, neg_apply, smul_apply, smul_eq_mul]; ring)
      refine (hα.smul (L₀.hasFDerivAt (x := w))).congr_fderiv ?_
      ext u v; simp only [DH, T, sub_apply, add_apply, neg_apply, smul_apply, smulRight_apply,
        smul_eq_mul]; ring
  have hDH_cont : Continuous DH := by
    rw [show DH = fun w : V ↦ α w • L₀ + -T w by ext w; simp [DH, sub_eq_add_neg]]
    refine ((by unfold α; fun_prop : Continuous α).smul continuous_const).add
      (continuous_iff_continuousAt.mpr fun w ↦ ?_).neg
    by_cases hw : w = 0
    · subst hw; rw [ContinuousAt, show T 0 = 0 by simp [T]]
      refine squeeze_zero_norm (a := fun v : V ↦ 3 * |ε| * max (1 - ε * ‖v‖) 0 ^ 2 * ‖v‖)
        (fun v ↦ (norm_smulRight_le_mul _ _).trans (by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_nonneg (sq_nonneg (max (1 - ε * ‖v‖) 0)),
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), innerSL_apply_norm ℝ v]
          by_cases hv : ‖v‖ = 0 <;> simp [hv, mul_assoc]))
        (by simpa using (by fun_prop :
          Continuous fun v : V ↦ 3 * |ε| * max (1 - ε * ‖v‖) 0 ^ 2 * ‖v‖).tendsto 0)
    · exact (ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] ℝ)).isBoundedBilinearMap
        |>.continuous.continuousAt.comp
          ((((by fun_prop : Continuous fun v : V ↦ 3 * ε * max (1 - ε * ‖v‖) 0 ^ 2).continuousAt
            |>.mul (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hw))).smul
            L₀.continuous.continuousAt).prodMk L₀.continuous.continuousAt)
  exact contDiff_one_iff_fderiv.mpr
    ⟨fun w ↦ (hH_deriv w).differentiableAt, (funext fun w ↦ (hH_deriv w).fderiv) ▸ hDH_cont⟩

/-- **Global $C^2$ regularity of `wendlandC2Kernel`**. -/
theorem contDiff_wendlandC2Kernel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ε : ℝ) : ContDiff ℝ 2 (fun p : V × V ↦ wendlandC2Kernel ε p.1 p.2) := by
  let G : V → ℝ := fun w ↦ wendlandC2Profile (ε * ‖w‖)
  have hG : ContDiff ℝ 2 G := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun w ↦ (hasFDerivAt_wendland_radial ε w).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ G = (-20 * ε ^ 2 : ℝ) • fun w : V ↦ max (1 - ε * ‖w‖) 0 ^ 3 • innerSL ℝ w by
      ext w u; rw [(hasFDerivAt_wendland_radial ε w).fderiv]; simp [smul_smul]]
    exact (contDiff_one_truncCube_mul_innerSL (V := V) ε).const_smul (-20 * ε ^ 2)
  exact hG.comp (contDiff_fst.sub contDiff_snd)

end RegularityWendland

/-! ### 2. Positivity of the 3D Radial Fourier Transform of Wendland's $C^2$ Kernel -/

/-- The 3D radial Fourier transform of `wendlandC2Profile` evaluated at $\rho = 2\pi \|\xi\|$. -/
noncomputable def wendland3DFourierRad (ρ : ℝ) : ℝ :=
  if ρ = 0 then 2 * Real.pi / 21
  else (480 * Real.pi / ρ ^ 8) *
    (4 * ρ ^ 2 + (24 - ρ ^ 2) * Real.cos ρ + 9 * ρ * Real.sin ρ - 24)

/-- Definitional unfolding of `wendland3DFourierRad`. -/
theorem wendland3DFourierRad_def (ρ : ℝ) :
    wendland3DFourierRad ρ =
      if ρ = 0 then 2 * Real.pi / 21
      else (480 * Real.pi / ρ ^ 8) *
        (4 * ρ ^ 2 + (24 - ρ ^ 2) * Real.cos ρ + 9 * ρ * Real.sin ρ - 24) := by rfl

private noncomputable def wendlandFourierNum (ρ : ℝ) : ℝ :=
  4 * ρ ^ 2 + (24 - ρ ^ 2) * Real.cos ρ + 9 * ρ * Real.sin ρ - 24

private noncomputable def wendlandFourierNum1 (ρ : ℝ) : ℝ :=
  8 * ρ + 7 * ρ * Real.cos ρ + (ρ ^ 2 - 15) * Real.sin ρ

private noncomputable def wendlandFourierNum2 (ρ : ℝ) : ℝ :=
  8 + (ρ ^ 2 - 8) * Real.cos ρ - 5 * ρ * Real.sin ρ

private noncomputable def wendlandFourierNum3 (ρ : ℝ) : ℝ :=
  -3 * ρ * Real.cos ρ + (3 - ρ ^ 2) * Real.sin ρ

private lemma hasDerivAt_wendlandFourierNum (ρ : ℝ) :
    HasDerivAt wendlandFourierNum (wendlandFourierNum1 ρ) ρ :=
  (((((hasDerivAt_pow 2 ρ).const_mul 4).add
    (((hasDerivAt_pow 2 ρ).const_sub 24).mul (Real.hasDerivAt_cos ρ))).add
    (((hasDerivAt_id' ρ).const_mul 9).mul (Real.hasDerivAt_sin ρ))).sub_const 24).congr_deriv
    (by unfold wendlandFourierNum1; norm_num; ring)

private lemma hasDerivAt_wendlandFourierNum1 (ρ : ℝ) :
    HasDerivAt wendlandFourierNum1 (wendlandFourierNum2 ρ) ρ :=
  ((((hasDerivAt_id' ρ).const_mul 8).add
    (((hasDerivAt_id' ρ).const_mul 7).mul (Real.hasDerivAt_cos ρ))).add
    (((hasDerivAt_pow 2 ρ).sub_const 15).mul (Real.hasDerivAt_sin ρ))).congr_deriv
    (by unfold wendlandFourierNum2; norm_num; ring)

private lemma hasDerivAt_wendlandFourierNum2 (ρ : ℝ) :
    HasDerivAt wendlandFourierNum2 (wendlandFourierNum3 ρ) ρ :=
  (((((hasDerivAt_pow 2 ρ).sub_const 8).mul (Real.hasDerivAt_cos ρ)).const_add 8).sub
    (((hasDerivAt_id' ρ).const_mul 5).mul (Real.hasDerivAt_sin ρ))).congr_deriv
    (by unfold wendlandFourierNum3; norm_num; ring)

private lemma hasDerivAt_wendlandFourierNum3 (ρ : ℝ) :
    HasDerivAt wendlandFourierNum3 (ρ * (Real.sin ρ - ρ * Real.cos ρ)) ρ :=
  ((((hasDerivAt_id' ρ).const_mul (-3)).mul (Real.hasDerivAt_cos ρ)).add
    (((hasDerivAt_pow 2 ρ).const_sub 3).mul (Real.hasDerivAt_sin ρ))).congr_deriv
    (by norm_num; ring)

private lemma pos_Ioc_of_deriv_pos {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ g a)
    (hderiv : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ Ioo a b, 0 < g' x) :
    ∀ x ∈ Ioc a b, 0 < g x :=
  fun x hx ↦ ha.trans_lt ((strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt) fun y hy ↦ by
      rw [interior_Icc] at hy; rw [(hderiv y).deriv]; exact hg' y hy)
    ⟨le_rfl, hab⟩ ⟨hx.1.le, hx.2⟩ hx.1)

private lemma pos_Icc_of_deriv_nonneg {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : 0 < g a)
    (hderiv : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ Ioo a b, 0 ≤ g' x) :
    ∀ x ∈ Icc a b, 0 < g x :=
  fun x hx ↦ ha.trans_le ((monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt) fun y hy ↦ by
      rw [interior_Icc] at hy; rw [(hderiv y).deriv]; exact hg' y hy)
    ⟨le_rfl, hab⟩ hx hx.1)

private lemma wendlandFourierNum_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < wendlandFourierNum ρ := by
  have hsc_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.sin t - t * Real.cos t)
      (x * Real.sin x) x := fun x ↦ by
    convert (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)) using 1
    ring
  have hsin_cos_pos := pos_Ioc_of_deriv_pos Real.pi_pos.le (by simp) hsc_deriv
    fun x hx ↦ mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have hnum3_pi := pos_Ioc_of_deriv_pos Real.pi_pos.le (by simp [wendlandFourierNum3])
    hasDerivAt_wendlandFourierNum3 fun x hx ↦ mul_pos hx.1 (hsin_cos_pos x ⟨hx.1, hx.2.le⟩)
  have hnum2_pi := pos_Ioc_of_deriv_pos Real.pi_pos.le (by simp [wendlandFourierNum2])
    hasDerivAt_wendlandFourierNum2 fun x hx ↦ hnum3_pi x ⟨hx.1, hx.2.le⟩
  have hnum1_pi := pos_Ioc_of_deriv_pos Real.pi_pos.le (by simp [wendlandFourierNum1])
    hasDerivAt_wendlandFourierNum1 fun x hx ↦ hnum2_pi x ⟨hx.1, hx.2.le⟩
  have hnum_pi := pos_Ioc_of_deriv_pos Real.pi_pos.le (by simp [wendlandFourierNum])
    hasDerivAt_wendlandFourierNum fun x hx ↦ hnum1_pi x ⟨hx.1, hx.2.le⟩
  rcases le_total ρ Real.pi with h1 | h1
  · exact hnum_pi ρ ⟨hρ, h1⟩
  have hpi_le : Real.pi ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have hnum3_mid : ∀ x ∈ Ioo Real.pi (3 * Real.pi / 2), 0 ≤ wendlandFourierNum3 x := fun x hx ↦ by
    have hcos : Real.cos x ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_pos])
    have hsin : Real.sin x ≤ 0 := by
      rw [← Real.sin_sub_two_pi]; exact Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (by linarith [hx.2, Real.pi_pos]) (by linarith [hx.1, Real.pi_pos])
    have hx3 : 3 < x := lt_trans Real.pi_gt_three hx.1
    have hcoeff : 3 - x ^ 2 ≤ 0 := by nlinarith
    unfold wendlandFourierNum3; nlinarith [Real.pi_pos]
  have hnum2_mid := pos_Icc_of_deriv_nonneg hpi_le (hnum2_pi Real.pi ⟨Real.pi_pos, le_rfl⟩)
    hasDerivAt_wendlandFourierNum2 hnum3_mid
  have hnum1_mid := pos_Icc_of_deriv_nonneg hpi_le (hnum1_pi Real.pi ⟨Real.pi_pos, le_rfl⟩)
    hasDerivAt_wendlandFourierNum1 fun x hx ↦ (hnum2_mid x ⟨hx.1.le, hx.2.le⟩).le
  have hnum_mid := pos_Icc_of_deriv_nonneg hpi_le (hnum_pi Real.pi ⟨Real.pi_pos, le_rfl⟩)
    hasDerivAt_wendlandFourierNum fun x hx ↦ (hnum1_mid x ⟨hx.1.le, hx.2.le⟩).le
  rcases le_total ρ (3 * Real.pi / 2) with h2 | h2
  · exact hnum_mid ρ ⟨h1, h2⟩
  have h9sin : -9 * ρ ≤ 9 * ρ * Real.sin ρ := by nlinarith [Real.neg_one_le_sin ρ]
  rcases le_total ρ (Real.sqrt 24) with h3 | h3
  · have hρ2_le : ρ ^ 2 ≤ 24 :=
      (pow_le_pow_left₀ hρ.le h3 2).trans_eq (Real.sq_sqrt (by norm_num))
    have hcos_nn : 0 ≤ Real.cos ρ := by
      rw [← Real.cos_sub_two_pi]; exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith)
        (by have : Real.sqrt 24 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
            linarith [Real.pi_gt_d2])
    have hterm1 : 0 ≤ (24 - ρ ^ 2) * Real.cos ρ := mul_nonneg (sub_nonneg.mpr hρ2_le) hcos_nn
    unfold wendlandFourierNum; nlinarith [Real.pi_gt_three]
  · have h24_le : 24 ≤ ρ ^ 2 :=
      (Real.sq_sqrt (by norm_num)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg 24) h3 2)
    have hterm1 : 24 - ρ ^ 2 ≤ (24 - ρ ^ 2) * Real.cos ρ := by nlinarith [Real.cos_le_one ρ]
    have h3lt : 3 < ρ := lt_of_lt_of_le (by rw [Real.lt_sqrt (by norm_num)]; norm_num) h3
    unfold wendlandFourierNum; nlinarith

/-- **Strict positivity of `wendland3DFourierRad`**: $\widehat{\varphi}_{\mathrm{rad}}$ is positive
everywhere on $\mathbb{R}$. -/
theorem wendland3DFourierRad_pos (ρ : ℝ) : 0 < wendland3DFourierRad ρ := by
  have heven : wendland3DFourierRad (-ρ) = wendland3DFourierRad ρ := by
    rw [wendland3DFourierRad_def, wendland3DFourierRad_def]; simp only [neg_eq_zero, even_two,
      Even.neg_pow, show Even 8 from ⟨4, rfl⟩, Real.cos_neg, Real.sin_neg]; split_ifs <;> ring_nf
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · rw [← heven, wendland3DFourierRad_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (neg_pos.mpr hneg).ne']
    exact mul_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos (neg_pos.mpr hneg) 8))
      (wendlandFourierNum_pos (neg_pos.mpr hneg))
  · simp only [wendland3DFourierRad_def, ↓reduceIte]; positivity
  · rw [wendland3DFourierRad_def, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']
    exact mul_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hpos 8))
      (wendlandFourierNum_pos hpos)

/-! ### 3. Explicit 3D Fourier Transform and Integrability of Wendland's $C^2$ Profile -/

private noncomputable def wendlandSlice2D (x₀ : ℝ) : ℝ :=
  if |x₀| ≤ 1 then (Real.pi / 7) * (1 - |x₀|) ^ 5 * (8 * x₀ ^ 2 + 5 * |x₀| + 1) else 0

private lemma wendlandSlice2D_eq_zero_of_one_le {x₀ : ℝ} (hx₀ : 1 ≤ |x₀|) :
    wendlandSlice2D x₀ = 0 := by
  rw [wendlandSlice2D]; split_ifs with h
  · rw [le_antisymm h hx₀]; ring
  · rfl

private lemma radial_integral_wendlandC2Profile (x₀ : ℝ) :
    (∫ r in Ioi (0 : ℝ), r * wendlandC2Profile √(x₀ ^ 2 + r ^ 2)) =
      if |x₀| ≤ 1 then (1 / 14 : ℝ) * (1 - |x₀|) ^ 5 * (8 * x₀ ^ 2 + 5 * |x₀| + 1) else 0 := by
  let g : ℝ → ℝ := fun r ↦ r * wendlandC2Profile √(x₀ ^ 2 + r ^ 2)
  change ∫ r in Ioi (0 : ℝ), g r = _
  rcases le_or_gt 1 |x₀| with hx₀ | hx₀
  · have hzero : ∀ r ∈ Ioi (0 : ℝ), g r = 0 := fun r _ ↦ by
      dsimp only [g]; rw [wendlandC2Profile_of_one_le
        ((Real.sqrt_sq_eq_abs x₀ ▸ hx₀).trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg r]))),
        mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
    split_ifs with hle
    · rw [le_antisymm hle hx₀]; ring
    · rfl
  · split_ifs with hle
    · have hx₀_sq : x₀ ^ 2 < 1 := by have habs := abs_lt.mp hx₀; nlinarith
      let R : ℝ := √(1 - x₀ ^ 2); have hR : 0 < R := Real.sqrt_pos.mpr (sub_pos.mpr hx₀_sq)
      have hR_sq : R ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₀_sq.le)
      have hg_cont : Continuous g := by unfold g wendlandC2Profile; fun_prop
      have hg_IoiR : ∀ r ∈ Ioi R, g r = 0 := fun r (hr : R < r) ↦ by
        dsimp only [g]; rw [wendlandC2Profile_of_one_le
          (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)), mul_zero]
      rw [← Ioc_union_Ioi_eq_Ioi hR.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          hg_cont.integrableOn_Ioc ((integrableOn_zero (μ := volume) (s := Ioi R)).congr_fun
            (fun r hr ↦ (hg_IoiR r hr).symm) measurableSet_Ioi),
        setIntegral_congr_fun measurableSet_Ioi hg_IoiR, integral_zero, add_zero,
        ← intervalIntegral.integral_of_le hR.le]
      let p : ℝ → ℝ := fun r ↦ r * (1 - √(x₀ ^ 2 + r ^ 2)) ^ 4 * (4 * √(x₀ ^ 2 + r ^ 2) + 1)
      have hp_eq : EqOn g p (uIcc 0 R) := fun r hr ↦ by
        rw [uIcc_of_le hR.le] at hr
        have hsqrt : √(x₀ ^ 2 + r ^ 2) ≤ 1 :=
          Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [hr.1, hr.2]⟩
        simp only [g, p, wendlandC2Profile_def, max_eq_left (sub_nonneg.mpr hsqrt)]; ring
      rw [intervalIntegral.integral_congr hp_eq]
      let G : ℝ → ℝ := fun r ↦ -(1 / 14 : ℝ) * (1 - √(x₀ ^ 2 + r ^ 2)) ^ 5 *
        (8 * √(x₀ ^ 2 + r ^ 2) ^ 2 + 5 * √(x₀ ^ 2 + r ^ 2) + 1)
      have hG_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt G (p r) r := fun r hr ↦ by
        have hpos : 0 < x₀ ^ 2 + r ^ 2 := by linarith [sq_nonneg x₀, sq_pos_of_pos hr.1]
        have hs : HasDerivAt (fun t : ℝ ↦ √(x₀ ^ 2 + t ^ 2)) (r / √(x₀ ^ 2 + r ^ 2)) r :=
          ((Real.hasDerivAt_sqrt hpos.ne').comp r (by
            convert (hasDerivAt_pow 2 r).const_add (x₀ ^ 2) using 1; norm_num :
              HasDerivAt (fun t : ℝ ↦ x₀ ^ 2 + t ^ 2) (2 * r) r)).congr_deriv (by ring)
        have hpoly : HasDerivAt (fun s : ℝ ↦ -(1 / 14 : ℝ) * (1 - s) ^ 5 * (8 * s ^ 2 + 5 * s + 1))
            (√(x₀ ^ 2 + r ^ 2) * (1 - √(x₀ ^ 2 + r ^ 2)) ^ 4 * (4 * √(x₀ ^ 2 + r ^ 2) + 1))
            √(x₀ ^ 2 + r ^ 2) := by
          convert ((((hasDerivAt_id' _).const_sub 1).pow 5).const_mul (-(1 / 14 : ℝ))).mul
            (((hasDerivAt_pow 2 _).const_mul 8).add ((hasDerivAt_id' _).const_mul 5)
              |>.add_const 1) using 1; norm_num; ring
        refine (hpoly.comp r hs).congr_deriv ?_
        dsimp only [p]; field_simp [Real.sqrt_ne_zero'.mpr hpos]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
        (by unfold G; fun_prop : Continuous G).continuousOn hG_deriv
        ((by unfold p; fun_prop : Continuous p).intervalIntegrable 0 R),
        show G R = 0 by simp [G, show x₀ ^ 2 + R ^ 2 = 1 by linarith],
        show G 0 = -(1 / 14 : ℝ) * (1 - |x₀|) ^ 5 * (8 * x₀ ^ 2 + 5 * |x₀| + 1) by
          simp [G, Real.sqrt_sq_eq_abs]]
      ring
    · exact absurd hx₀.le hle

private lemma inner2D_integral_wendland (x₀ : ℝ) :
    (∫ y : ℝ × ℝ, wendlandC2Profile √(x₀ ^ 2 + (y.1 ^ 2 + y.2 ^ 2))) = wendlandSlice2D x₀ := by
  rw [← integral_comp_polarCoord_symm]
  have hcongr : EqOn
      (fun p : ℝ × ℝ ↦ p.1 • wendlandC2Profile √(x₀ ^ 2 + ((polarCoord.symm p).1 ^ 2 +
        (polarCoord.symm p).2 ^ 2)))
      (fun p : ℝ × ℝ ↦ p.1 * wendlandC2Profile √(x₀ ^ 2 + p.1 ^ 2)) polarCoord.target :=
    fun p _ ↦ by
      simp only [polarCoord_symm_apply, smul_eq_mul]; congr 2; apply congrArg Real.sqrt
      calc x₀ ^ 2 + ((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2)
          = x₀ ^ 2 + p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = x₀ ^ 2 + p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    show (∫ p : ℝ × ℝ, p.1 * wendlandC2Profile √(x₀ ^ 2 + p.1 ^ 2)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)))) =
      (∫ r in Ioi (0 : ℝ), r * wendlandC2Profile √(x₀ ^ 2 + r ^ 2)) *
        (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) by
      simpa using integral_prod_mul (fun r : ℝ ↦ r * wendlandC2Profile √(x₀ ^ 2 + r ^ 2))
        (fun _ : ℝ ↦ (1 : ℝ)) (μ := volume.restrict (Ioi (0 : ℝ)))
        (ν := volume.restrict (Ioo (-Real.pi) Real.pi)),
    radial_integral_wendlandC2Profile, show (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) =
      2 * Real.pi by rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring, wendlandSlice2D]
  split_ifs <;> ring

private def wendlandPolyDeriv : ℕ → ℝ → ℝ
  | 0 => fun z ↦ 14 * (1 - z) ^ 5 - 21 * (1 - z) ^ 6 + 8 * (1 - z) ^ 7
  | 1 => fun z ↦ -70 * (1 - z) ^ 4 + 126 * (1 - z) ^ 5 - 56 * (1 - z) ^ 6
  | 2 => fun z ↦ 280 * (1 - z) ^ 3 - 630 * (1 - z) ^ 4 + 336 * (1 - z) ^ 5
  | 3 => fun z ↦ -840 * (1 - z) ^ 2 + 2520 * (1 - z) ^ 3 - 1680 * (1 - z) ^ 4
  | 4 => fun z ↦ 1680 * (1 - z) ^ 1 - 7560 * (1 - z) ^ 2 + 6720 * (1 - z) ^ 3
  | 5 => fun z ↦ -1680 + 15120 * (1 - z) ^ 1 - 20160 * (1 - z) ^ 2
  | 6 => fun z ↦ -15120 + 40320 * (1 - z) ^ 1
  | _ => fun _ ↦ -40320

private lemma hasDerivAt_c_mul_one_sub_pow (c : ℝ) (m : ℕ) (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * (1 - x) ^ (m + 1)) (-c * ((m + 1 : ℕ) : ℝ) * (1 - z) ^ m) z := by
  convert (((hasDerivAt_id' z).const_sub 1).pow (m + 1)).const_mul c using 1
  simp only [Nat.add_sub_cancel]; ring

private lemma hasDerivAt_poly3 (a b c : ℝ) (m : ℕ) (z d : ℝ)
    (hd : d = (-a * ((m + 1 : ℕ) : ℝ) + b * ((m + 2 : ℕ) : ℝ) * (1 - z) -
      c * ((m + 3 : ℕ) : ℝ) * (1 - z) ^ 2) * (1 - z) ^ m) :
    HasDerivAt (fun x : ℝ ↦ a * (1 - x) ^ (m + 1) - b * (1 - x) ^ (m + 2) +
      c * (1 - x) ^ (m + 3)) d z :=
  (((hasDerivAt_c_mul_one_sub_pow a m z).sub (hasDerivAt_c_mul_one_sub_pow b (m + 1) z)).add
    (hasDerivAt_c_mul_one_sub_pow c (m + 2) z)).congr_deriv (by rw [hd]; ring)

private lemma hasDerivAt_wendlandPolyDeriv {k : ℕ} (hk : k < 7) (z : ℝ) :
    HasDerivAt (wendlandPolyDeriv k) (wendlandPolyDeriv (k + 1) z) z := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · exact hasDerivAt_poly3 14 21 8 4 z _ (by simp only [wendlandPolyDeriv]; ring)
  · exact (((hasDerivAt_c_mul_one_sub_pow (-70) 3 z).add
      (hasDerivAt_c_mul_one_sub_pow 126 4 z)).sub
      (hasDerivAt_c_mul_one_sub_pow 56 5 z)).congr_deriv (by simp only [wendlandPolyDeriv]; ring)
  · exact hasDerivAt_poly3 280 630 336 2 z _ (by simp only [wendlandPolyDeriv]; ring)
  · exact (((hasDerivAt_c_mul_one_sub_pow (-840) 1 z).add
      (hasDerivAt_c_mul_one_sub_pow 2520 2 z)).sub
      (hasDerivAt_c_mul_one_sub_pow 1680 3 z)).congr_deriv (by simp only [wendlandPolyDeriv]; ring)
  · exact hasDerivAt_poly3 1680 7560 6720 0 z _ (by simp only [wendlandPolyDeriv]; ring)
  · exact (((hasDerivAt_c_mul_one_sub_pow 15120 0 z).const_add (-1680)).sub
      (hasDerivAt_c_mul_one_sub_pow 20160 1 z)).congr_deriv (by simp only [wendlandPolyDeriv]; ring)
  · exact ((hasDerivAt_c_mul_one_sub_pow 40320 0 z).const_add (-15120)).congr_deriv
      (by simp only [wendlandPolyDeriv]; ring)
  · omega

private lemma intervalIntegral_cos_mul_wendlandPoly (ρ : ℝ) :
    (2 * (Real.pi / 7)) *
      ∫ z in (0 : ℝ)..1, Real.cos (ρ * z) * ((1 - z) ^ 5 * (8 * z ^ 2 + 5 * z + 1)) =
      wendland3DFourierRad ρ := by
  simp_rw [show ∀ z : ℝ, (1 - z) ^ 5 * (8 * z ^ 2 + 5 * z + 1) = wendlandPolyDeriv 0 z from
    fun z ↦ by simp only [wendlandPolyDeriv]; ring]
  by_cases hρ : ρ = 0
  · subst hρ; simp only [zero_mul, Real.cos_zero, one_mul]
    let Q : ℝ → ℝ := fun z ↦ -(7 / 3 : ℝ) * (1 - z) ^ 6 + 3 * (1 - z) ^ 7 - 1 * (1 - z) ^ 8
    have hQ : ∀ z ∈ uIcc (0 : ℝ) 1, HasDerivAt Q (wendlandPolyDeriv 0 z) z := fun z _ ↦
      (((hasDerivAt_c_mul_one_sub_pow (-(7 / 3 : ℝ)) 5 z).add
        (hasDerivAt_c_mul_one_sub_pow 3 6 z)).sub
        (hasDerivAt_c_mul_one_sub_pow 1 7 z)).congr_deriv (by simp only [wendlandPolyDeriv]; ring)
    have hint : IntervalIntegrable (wendlandPolyDeriv 0) volume 0 1 := by
      simp only [wendlandPolyDeriv]; exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ hint, wendland3DFourierRad_def]
    simp [Q]; ring
  · let A : ℝ → ℝ := fun z ↦ wendlandPolyDeriv 0 z / ρ - wendlandPolyDeriv 2 z / ρ ^ 3 +
      wendlandPolyDeriv 4 z / ρ ^ 5 - wendlandPolyDeriv 6 z / ρ ^ 7
    let B : ℝ → ℝ := fun z ↦ wendlandPolyDeriv 1 z / ρ ^ 2 - wendlandPolyDeriv 3 z / ρ ^ 4 +
      wendlandPolyDeriv 5 z / ρ ^ 6 - wendlandPolyDeriv 7 z / ρ ^ 8
    let H : ℝ → ℝ := fun z ↦ A z * Real.sin (ρ * z) + B z * Real.cos (ρ * z)
    have hA : ∀ z : ℝ, HasDerivAt A (ρ * B z) z := fun z ↦
      (((((hasDerivAt_wendlandPolyDeriv (by omega : 0 < 7) z).div_const ρ).sub
        ((hasDerivAt_wendlandPolyDeriv (by omega : 2 < 7) z).div_const (ρ ^ 3))).add
        ((hasDerivAt_wendlandPolyDeriv (by omega : 4 < 7) z).div_const (ρ ^ 5))).sub
        ((hasDerivAt_wendlandPolyDeriv (by omega : 6 < 7) z).div_const (ρ ^ 7))).congr_deriv
        (by dsimp only [B]; field_simp [hρ])
    have hB : ∀ z : ℝ, HasDerivAt B (wendlandPolyDeriv 0 z - ρ * A z) z := fun z ↦
      (((((hasDerivAt_wendlandPolyDeriv (by omega : 1 < 7) z).div_const (ρ ^ 2)).sub
        ((hasDerivAt_wendlandPolyDeriv (by omega : 3 < 7) z).div_const (ρ ^ 4))).add
        ((hasDerivAt_wendlandPolyDeriv (by omega : 5 < 7) z).div_const (ρ ^ 6))).sub
        ((hasDerivAt_const z ((-40320 : ℝ) / ρ ^ 8)).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by simp [wendlandPolyDeriv]))).congr_deriv
        (by dsimp only [A]; field_simp [hρ]; ring)
    have hH : ∀ z ∈ uIcc (0 : ℝ) 1,
        HasDerivAt H (Real.cos (ρ * z) * wendlandPolyDeriv 0 z) z := fun z _ ↦ by
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (ρ * t)) (ρ * Real.cos (ρ * z)) z :=
        ((Real.hasDerivAt_sin (ρ * z)).comp z
          ((hasDerivAt_id' z).const_mul ρ)).congr_deriv (by ring)
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (ρ * t)) (-(ρ * Real.sin (ρ * z))) z :=
        ((Real.hasDerivAt_cos (ρ * z)).comp z
          ((hasDerivAt_id' z).const_mul ρ)).congr_deriv (by ring)
      exact (((hA z).mul hsin).add ((hB z).mul hcos)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun z : ℝ ↦ Real.cos (ρ * z) * wendlandPolyDeriv 0 z)
        volume 0 1 := by
      simp only [wendlandPolyDeriv]; exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH hint, wendland3DFourierRad_def,
      ite_eq_right_iff.mpr (fun h ↦ (hρ h).elim)]
    simp only [H, A, B, wendlandPolyDeriv, mul_one, mul_zero, Real.sin_zero, Real.cos_zero]
    field_simp [hρ]; ring

private noncomputable def splitEuclideanThree : ℝ × (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

private lemma measurePreserving_splitEuclideanThree :
    MeasurePreserving splitEuclideanThree volume volume :=
  ((PiLp.volume_preserving_toLp (Fin 3)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).comp
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm)

private lemma splitEuclideanThree_eq (x₀ : ℝ) (y : ℝ × ℝ) :
    splitEuclideanThree (x₀, y) = WithLp.toLp 2 ![x₀, y.1, y.2] := by
  ext i; fin_cases i <;> rfl

private lemma splitEuclideanThree_norm (x₀ : ℝ) (y : ℝ × ℝ) :
    ‖splitEuclideanThree (x₀, y)‖ = √(x₀ ^ 2 + (y.1 ^ 2 + y.2 ^ 2)) := by
  rw [splitEuclideanThree_eq, EuclideanSpace.norm_eq]; congr 1; rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  ring

private lemma integrable_wendlandC2Profile_three :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (wendlandC2Profile ‖x‖ : ℂ)) := by
  refine (by unfold wendlandC2Profile; fun_prop : Continuous _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦ ?_)
  rw [mem_closedBall_zero_iff]; by_contra hlt; push Not at hlt; apply hx
  simp only [Complex.ofReal_eq_zero]; exact wendlandC2Profile_of_one_le hlt.le

/-- **Explicit 3D Fourier transform of `wendlandC2Profile`**: for every frequency vector
$\xi \in \mathbb{R}^3$, $$\mathcal{F}\bigl(x \mapsto \varphi(\|x\|)\bigr)(\xi) =
  \widehat{\varphi}_{\mathrm{rad}}(2\pi\|\xi\|).$$ -/
theorem fourier_wendlandC2Profile_three (ξ : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (wendlandC2Profile ‖x‖ : ℂ)) ξ =
      (wendland3DFourierRad (2 * Real.pi * ‖ξ‖) : ℂ) := by
  let F : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ (wendlandC2Profile ‖x‖ : ℂ)
  change 𝓕 F ξ = _
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let u : EuclideanSpace ℝ (Fin 3) := if ξ = 0 then e₀ else ‖ξ‖⁻¹ • ξ
  have hu_norm : ‖u‖ = 1 := by
    by_cases hξ : ξ = 0 <;> simp [u, hξ, e₀, PiLp.norm_single, norm_smul, norm_ne_zero_iff.mpr]
  have hξ_eq : ξ = ‖ξ‖ • u := by
    by_cases hξ : ξ = 0 <;> simp [u, hξ, smul_smul, norm_ne_zero_iff.mpr]
  have horth : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ : Fin 3 ↦ u) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := hi; have hj0 : j = 0 := hj; subst hi0 hj0; simp [hu_norm]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3))
  let A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := b.repr.symm
  have hrot : 𝓕 F ξ = 𝓕 F (‖ξ‖ • e₀) := by
    conv_lhs => rw [← show A (‖ξ‖ • e₀) = ξ by
      rw [map_smul, show A e₀ = b 0 from b.repr_symm_single 0, hb 0 rfl, ← hξ_eq]]
    rw [← Real.fourier_comp_linearIsometry A F, show F ∘ A = F from funext fun x ↦ by simp [F, A]]
  rw [hrot, Real.fourier_eq,
    ← measurePreserving_splitEuclideanThree.integral_comp splitEuclideanThree.measurableEmbedding]
  have hint_E : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ 𝐞 (-⟪x, ‖ξ‖ • e₀⟫_ℝ) • F x) :=
    (Real.fourierIntegral_convergent_iff (‖ξ‖ • e₀)).2 integrable_wendlandC2Profile_three
  have hcongr_prod : (fun p : ℝ × (ℝ × ℝ) ↦
      𝐞 (-⟪splitEuclideanThree p, ‖ξ‖ • e₀⟫_ℝ) • F (splitEuclideanThree p)) =
      fun p : ℝ × (ℝ × ℝ) ↦ Complex.exp (-2 * Real.pi * Complex.I * (‖ξ‖ * p.1)) *
        (wendlandC2Profile √(p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)) : ℂ) := by
    ext ⟨x₀, y⟩; simp only [F, Circle.smul_def, Real.fourierChar_apply, splitEuclideanThree_norm]
    congr 2; rw [real_inner_smul_right, splitEuclideanThree_eq,
      show ⟪WithLp.toLp 2 ![x₀, y.1, y.2], e₀⟫_ℝ = x₀ by
        simp [e₀, EuclideanSpace.inner_single_right]]; push_cast; ring
  rw [hcongr_prod, Measure.volume_eq_prod, integral_prod _ (hcongr_prod ▸
    (measurePreserving_splitEuclideanThree.integrable_comp_emb
      splitEuclideanThree.measurableEmbedding).mpr hint_E)]
  have hy_int : ∀ x₀ : ℝ,
      Integrable (fun y : ℝ × ℝ ↦ wendlandC2Profile √(x₀ ^ 2 + (y.1 ^ 2 + y.2 ^ 2))) :=
    fun x₀ ↦ (by unfold wendlandC2Profile; fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun y hy ↦ by
        rw [mem_closedBall_zero_iff]; by_contra hlt; push Not at hlt; apply hy
        refine wendlandC2Profile_of_one_le (by
          rw [← Real.sqrt_one]; apply Real.sqrt_le_sqrt
          rcases lt_max_iff.mp hlt with h1 | h2
          · rw [Real.norm_eq_abs] at h1
            linarith [sq_nonneg x₀, sq_nonneg y.2, show 1 ≤ y.1 ^ 2 by
              rw [← sq_abs y.1]; nlinarith [abs_nonneg y.1]]
          · rw [Real.norm_eq_abs] at h2
            linarith [sq_nonneg x₀, sq_nonneg y.1, show 1 ≤ y.2 ^ 2 by
              rw [← sq_abs y.2]; nlinarith [abs_nonneg y.2]]))
  simp_rw [fun x₀ : ℝ ↦ show (∫ y : ℝ × ℝ, Complex.exp (-2 * Real.pi * Complex.I * (‖ξ‖ * x₀)) *
        (wendlandC2Profile √(x₀ ^ 2 + (y.1 ^ 2 + y.2 ^ 2)) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (‖ξ‖ * x₀)) * (wendlandSlice2D x₀ : ℂ) by
    have hcomm := Complex.ofRealCLM.integral_comp_comm (hy_int x₀)
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [integral_const_mul, hcomm, inner2D_integral_wendland]]
  let G : ℝ → ℂ := fun x₀ ↦
    Complex.exp (-2 * Real.pi * Complex.I * (‖ξ‖ * x₀)) * (wendlandSlice2D x₀ : ℂ)
  change ∫ x₀ : ℝ, G x₀ = _
  have hcompl : ∀ x₀ ∉ Ioc (-1 : ℝ) 1, G x₀ = 0 := fun x₀ hx₀ ↦ by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx₀
    simp only [G, mul_eq_zero, Complex.exp_ne_zero, Complex.ofReal_eq_zero, false_or]
    refine wendlandSlice2D_eq_zero_of_one_le ?_
    rcases hx₀ with hle | hgt
    · rw [← abs_neg]; exact (by linarith : 1 ≤ -x₀).trans (le_abs_self _)
    · exact hgt.le.trans (le_abs_self _)
  have hG_cont : Continuous G := by
    have hslice_cont : Continuous wendlandSlice2D := by
      rw [show wendlandSlice2D = fun x₀ : ℝ ↦
          (Real.pi / 7) * max (1 - |x₀|) 0 ^ 5 * (8 * x₀ ^ 2 + 5 * |x₀| + 1) by
        ext x₀; rw [wendlandSlice2D]; split_ifs with hle
        · rw [max_eq_left (sub_nonneg.mpr hle)]
        · rw [max_eq_right (sub_nonpos.mpr (not_le.mp hle).le)]; ring]
      fun_prop
    unfold G; fun_prop
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable (-1) 0) (hG_cont.intervalIntegrable 0 1),
    show ∫ x₀ in (-1 : ℝ)..0, G x₀ = ∫ z in (0 : ℝ)..1, G (-z) by simpa only [neg_zero] using
      (intervalIntegral.integral_comp_neg G (a := (0 : ℝ)) (b := 1)).symm,
    ← intervalIntegral.integral_add (f := fun z ↦ G (-z)) (g := G)
      (hG_cont.comp continuous_neg |>.intervalIntegrable 0 1) (hG_cont.intervalIntegrable 0 1)]
  have hsymm : ∀ z ∈ uIcc (0 : ℝ) 1, G (-z) + G z = (((2 * (Real.pi / 7)) *
      (Real.cos ((2 * Real.pi * ‖ξ‖) * z) * ((1 - z) ^ 5 * (8 * z ^ 2 + 5 * z + 1))) : ℝ) : ℂ) :=
    fun z hz ↦ by
      rw [uIcc_of_le zero_le_one] at hz
      have hslice : wendlandSlice2D z = (Real.pi / 7) * (1 - z) ^ 5 * (8 * z ^ 2 + 5 * z + 1) := by
        rw [wendlandSlice2D, ite_eq_left_iff.mpr (fun h ↦
          (h (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)).elim), abs_of_nonneg hz.1]
      dsimp only [G]; rw [show wendlandSlice2D (-z) = wendlandSlice2D z by
        simp only [wendlandSlice2D, abs_neg, neg_sq], hslice, ← add_mul,
        show Complex.exp (-2 * Real.pi * Complex.I * (‖ξ‖ * ((-z : ℝ) : ℂ))) +
            Complex.exp (-2 * Real.pi * Complex.I * (‖ξ‖ * (z : ℂ))) =
            (2 * Real.cos ((2 * Real.pi * ‖ξ‖) * z) : ℝ) by
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
            show (-2 * Real.pi * Complex.I * (‖ξ‖ * ((-z : ℝ) : ℂ))) =
              ((2 * Real.pi * ‖ξ‖ * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
            show (-2 * Real.pi * Complex.I * (‖ξ‖ * (z : ℂ))) =
              -((2 * Real.pi * ‖ξ‖ * z : ℝ) : ℂ) * Complex.I by push_cast; ring]; ring,
        ← Complex.ofReal_mul]; congr 1; ring
  rw [intervalIntegral.integral_congr hsymm, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, intervalIntegral_cos_mul_wendlandPoly]

/-- **Integrability of the 3D Fourier transform of `wendlandC2Profile`**. -/
theorem integrable_fourier_wendlandC2Profile_three :
    Integrable (𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (wendlandC2Profile ‖x‖ : ℂ))) := by
  let F : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ (wendlandC2Profile ‖x‖ : ℂ)
  change Integrable (𝓕 F)
  have hFF_cont : Continuous (𝓕 F) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous₂
    integrable_wendlandC2Profile_three
  let C₀ : ℝ := 480 * Real.pi * 62 / (2 * Real.pi) ^ 6
  let C : ℝ := max (∫ x : EuclideanSpace ℝ (Fin 3), ‖F x‖) C₀
  let maj : ℝ → ℝ := fun r ↦ if r ≤ 1 then 1 else r ^ (-6 : ℝ)
  have hmaj_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ C * maj ‖ξ‖) := by
    refine Integrable.const_mul ?_ C
    rw [integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) (f := maj),
      finrank_euclideanSpace_fin, Nat.add_one_sub_one, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      integrableOn_union]; simp only [smul_eq_mul]
    refine ⟨(by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).integrableOn_Ioc.congr_fun
      (fun y hy ↦ by simp [maj, hy.2]) measurableSet_Ioc,
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one).congr_fun
        (fun y (hy : 1 < y) ↦ by rw [show maj y = y ^ (-6 : ℝ) by simp [maj, not_le.mpr hy],
          ← Real.rpow_natCast y 2, ← Real.rpow_add (zero_lt_one.trans hy)]; norm_num)
        measurableSet_Ioi⟩
  refine hmaj_int.mono' hFF_cont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ‖ξ‖ ≤ 1
  · rw [show maj ‖ξ‖ = 1 by simp [maj, hξ], mul_one]
    exact (Real.norm_fourier_le_integral_norm F ξ).trans (le_max_left _ _)
  · push Not at hξ; rw [show maj ‖ξ‖ = ‖ξ‖ ^ (-6 : ℝ) by simp [maj, not_le.mpr hξ],
      fourier_wendlandC2Profile_three ξ, Complex.norm_real, Real.norm_eq_abs]
    let ρ : ℝ := 2 * Real.pi * ‖ξ‖; have hρ_gt : 1 < ρ := by nlinarith [Real.pi_gt_three]
    have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt; have hρ_sq : 1 ≤ ρ ^ 2 := by nlinarith
    rw [wendland3DFourierRad_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hρ_pos.ne'), abs_mul,
      abs_of_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hρ_pos 8))]
    have h1 : |(24 - ρ ^ 2) * Real.cos ρ| ≤ 25 * ρ ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul ((abs_sub (24 : ℝ) (ρ ^ 2)).trans_eq (by
        rw [abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg ρ)]))
        (Real.abs_cos_le_one ρ) (abs_nonneg _) (by positivity)).trans (by nlinarith)
    have h2 : |9 * ρ * Real.sin ρ| ≤ 9 * ρ ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ρ)
        (abs_nonneg _)).trans (by rw [abs_of_pos (by positivity)]; nlinarith)
    have hnum_abs :
        |4 * ρ ^ 2 + (24 - ρ ^ 2) * Real.cos ρ + 9 * ρ * Real.sin ρ - 24| ≤ 62 * ρ ^ 2 := by
      have h0 : |4 * ρ ^ 2| = 4 * ρ ^ 2 := abs_of_pos (by positivity)
      have h24 : |(24 : ℝ)| = 24 := by norm_num
      have htri := (abs_sub (4 * ρ ^ 2 + (24 - ρ ^ 2) * Real.cos ρ + 9 * ρ * Real.sin ρ)
        (24 : ℝ)).trans (add_le_add ((abs_add_le (4 * ρ ^ 2 + (24 - ρ ^ 2) * Real.cos ρ)
          (9 * ρ * Real.sin ρ)).trans (add_le_add (abs_add_le (4 * ρ ^ 2)
          ((24 - ρ ^ 2) * Real.cos ρ)) le_rfl)) le_rfl)
      linarith
    have hξ_pos : 0 < ‖ξ‖ := zero_lt_one.trans hξ
    exact (calc (480 * Real.pi / ρ ^ 8) *
          |4 * ρ ^ 2 + (24 - ρ ^ 2) * Real.cos ρ + 9 * ρ * Real.sin ρ - 24|
        ≤ (480 * Real.pi / ρ ^ 8) * (62 * ρ ^ 2) :=
          mul_le_mul_of_nonneg_left hnum_abs (by positivity)
      _ = C₀ * (‖ξ‖ ^ 6)⁻¹ := by
          dsimp only [C₀, ρ]; field_simp [hρ_pos.ne', hξ_pos.ne', Real.pi_ne_zero]
      _ = C₀ * ‖ξ‖ ^ (-6 : ℝ) := by
          rw [← Real.rpow_natCast ‖ξ‖ 6, ← Real.rpow_neg hξ_pos.le]; norm_num).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ_pos.le _))

/-! ### 4. Strict Positive Definiteness of `wendlandC2Kernel` for Dimensions $d \le 3$ -/

private lemma exists_separating_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Finite ι] {x : ι → V} (hx : Function.Injective x) :
    ∃ u : V, Function.Injective (fun a : ι ↦ ⟪x a, u⟫_ℝ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ S : Finset (ι × ι), (∀ p ∈ S, p.1 ≠ p.2) →
      ∃ u : V, ∀ p ∈ S, ⟪x p.1 - x p.2, u⟫_ℝ ≠ 0 by
    obtain ⟨u, hu⟩ := h (Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2)
      fun _ hp ↦ (Finset.mem_filter.mp hp).2
    refine ⟨u, fun a b hab ↦ ?_⟩; dsimp only at hab; by_contra hne
    exact hu (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      (by dsimp only; rw [inner_sub_left, hab, sub_self])
  intro S; induction S using Finset.induction_on with
  | empty => intro _; exact ⟨0, by simp⟩
  | insert q S _ ih =>
    intro hne; obtain ⟨u, hu⟩ := ih fun p hp ↦ hne p (Finset.mem_insert_of_mem hp)
    let v : V := x q.1 - x q.2
    have hv : ⟪x q.1 - x q.2, v⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (sub_ne_zero.mpr fun heq ↦ hne q (Finset.mem_insert_self q S) (hx heq)))
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
      ((insert q S).image fun p ↦ -⟪x p.1 - x p.2, u⟫_ℝ / ⟪x p.1 - x p.2, v⟫_ℝ)
    refine ⟨u + s • v, fun p hp hzero ↦ ?_⟩
    rw [inner_add_right, real_inner_smul_right] at hzero
    by_cases hpv : ⟪x p.1 - x p.2, v⟫_ℝ = 0
    · rw [hpv, mul_zero, add_zero] at hzero
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact hv hpv
      · exact hu p hpS hzero
    · exact hs ((show s = -⟪x p.1 - x p.2, u⟫_ℝ / ⟪x p.1 - x p.2, v⟫_ℝ by
        field_simp [hpv]; linarith) ▸ Finset.mem_image_of_mem _ hp)

private lemma eq_zero_of_sum_cexp_eq_zero {ι : Type*} [Fintype ι] {z : ι → ℂ}
    (hz : Function.Injective z) {w : ι → ℂ}
    (hsum : ∀ s : ℝ, ∑ a : ι, w a * Complex.exp (z a * (s : ℂ)) = 0) :
    ∀ a : ι, w a = 0 := by
  classical
  have hpow : ∀ k : ℕ, ∀ s : ℝ, ∑ a : ι, (w a * z a ^ k) * Complex.exp (z a * (s : ℂ)) = 0 := by
    intro k; induction k with
    | zero => simpa using hsum
    | succ k ih =>
      intro s
      have hderiv : HasDerivAt
          (fun t : ℝ ↦ ∑ a : ι, (w a * z a ^ k) * Complex.exp (z a * (t : ℂ)))
          (∑ a : ι, (w a * z a ^ (k + 1)) * Complex.exp (z a * (s : ℂ))) s :=
        HasDerivAt.fun_sum fun a _ ↦ (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul
          (z a)).cexp.const_mul (w a * z a ^ k)).congr_deriv
          (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, pow_succ]; ring)
      exact hderiv.unique (by
        rw [show (fun t : ℝ ↦ ∑ a : ι, (w a * z a ^ k) * Complex.exp (z a * (t : ℂ))) = 0 from
          funext ih]; exact hasDerivAt_const s (0 : ℂ))
  have hpoly : ∀ P : Polynomial ℂ, ∑ a : ι, w a * P.eval (z a) = 0 := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [mul_add, Finset.sum_add_distrib, hp, hq]
    | monomial k c =>
      simpa [Finset.mul_sum, mul_left_comm, mul_comm] using
        congrArg (c * ·) (by simpa using hpow k 0 : ∑ a : ι, w a * z a ^ k = 0)
  intro a₀; let P : Polynomial ℂ := ∏ a ∈ Finset.univ.erase a₀, (Polynomial.X - Polynomial.C (z a))
  have hPeval : ∑ a : ι, w a * P.eval (z a) = w a₀ * P.eval (z a₀) :=
    Finset.sum_eq_single a₀ (fun a _ ha ↦ by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩) (sub_self _),
        mul_zero]) (fun h ↦ (h (Finset.mem_univ a₀)).elim)
  have hPne : P.eval (z a₀) ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun a ha ↦ sub_ne_zero.mpr fun heq ↦
      (Finset.mem_erase.mp ha).1 (hz heq).symm
  exact (mul_eq_zero.mp (hPeval ▸ hpoly P)).resolve_right hPne

private lemma isStrictlyPosDefKernel_wendlandC2Kernel_three_one :
    Matrix.IsStrictlyPosDefKernel (wendlandC2Kernel 1 (V := EuclideanSpace ℝ (Fin 3))) := by
  rw [Matrix.isStrictlyPosDefKernel_iff]; refine ⟨wendlandC2Kernel_symm 1, fun N x hx c hc ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin 3); let F : E → ℂ := fun v ↦ (wendlandC2Profile ‖v‖ : ℂ)
  have hF_int : Integrable F := integrable_wendlandC2Profile_three
  have hFF_int : Integrable (𝓕 F) := integrable_fourier_wendlandC2Profile_three
  have hinv : 𝓕⁻ (𝓕 F) = F :=
    (by unfold F wendlandC2Profile; fun_prop : Continuous F).fourierInv_fourier_eq hF_int hFF_int
  have hpair : ∀ a b : Fin (N + 1), ((wendlandC2Kernel 1 (x a) (x b) : ℝ) : ℂ) =
      ∫ ξ : E, (wendland3DFourierRad (2 * Real.pi * ‖ξ‖) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪x a - x b, ξ⟫_ℝ : ℂ)) := fun a b ↦ by
    rw [show ((wendlandC2Kernel 1 (x a) (x b) : ℝ) : ℂ) = 𝓕⁻ (𝓕 F) (x a - x b) by
      rw [hinv]; simp [F], Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    rw [smul_eq_mul, fourier_wendlandC2Profile_three ξ, real_inner_comm ξ (x a - x b),
      mul_comm (Complex.exp _) _]; congr 2; push_cast; ring
  have hterm_int : ∀ a b : Fin (N + 1), Integrable (fun ξ : E ↦
      (c a : ℂ) * (c b : ℂ) * ((wendland3DFourierRad (2 * Real.pi * ‖ξ‖) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪x a - x b, ξ⟫_ℝ : ℂ)))) := fun a b ↦ by
    refine Integrable.const_mul ?_ ((c a : ℂ) * (c b : ℂ))
    refine ((Real.fourierIntegral_convergent_iff (-(x a - x b))).2 hFF_int).congr
      (.of_forall fun ξ ↦ ?_); dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, fourier_wendlandC2Profile_three ξ,
      inner_neg_right, neg_neg, real_inner_comm ξ (x a - x b), mul_comm (Complex.exp _) _]
    congr 2; push_cast; ring
  let g : E → ℝ := fun ξ ↦ wendland3DFourierRad (2 * Real.pi * ‖ξ‖) *
    ‖∑ a : Fin (N + 1), (c a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (⟪x a, ξ⟫_ℝ : ℂ))‖ ^ 2
  have hpoint : ∀ ξ : E, (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), (c a : ℂ) * (c b : ℂ) *
      ((wendland3DFourierRad (2 * Real.pi * ‖ξ‖) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪x a - x b, ξ⟫_ℝ : ℂ)))) = (g ξ : ℂ) :=
    fun ξ ↦ by
      let S : ℂ := ∑ a : Fin (N + 1),
        (c a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (⟪x a, ξ⟫_ℝ : ℂ))
      have hconj : starRingEnd ℂ S = ∑ b : Fin (N + 1),
          (c b : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (⟪x b, ξ⟫_ℝ : ℂ))) := by
        simp only [S, map_sum, map_mul, Complex.conj_ofReal, map_ofNat, Complex.conj_I,
          ← Complex.exp_conj]
        exact Finset.sum_congr rfl fun b _ ↦ by congr 2; ring
      rw [show (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), (c a : ℂ) * (c b : ℂ) *
          ((wendland3DFourierRad (2 * Real.pi * ‖ξ‖) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (⟪x a - x b, ξ⟫_ℝ : ℂ)))) =
          (wendland3DFourierRad (2 * Real.pi * ‖ξ‖) : ℂ) * (S * starRingEnd ℂ S) by
        rw [hconj, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [show Complex.exp (2 * Real.pi * Complex.I * (⟪x a - x b, ξ⟫_ℝ : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (⟪x a, ξ⟫_ℝ : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (⟪x b, ξ⟫_ℝ : ℂ))) by
          rw [← Complex.exp_add]; congr 1; rw [inner_sub_left]; push_cast; ring]; ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp [g, S]
  have hg_int : Integrable g := by simpa [Complex.ofReal_re] using
    ((integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hterm_int a b).congr
      (.of_forall hpoint)).re
  have hident : (∑ a, ∑ b, c a * c b * wendlandC2Kernel 1 (x a) (x b)) = ∫ ξ : E, g ξ := by
    apply Complex.ofReal_injective; rw [show ((∫ ξ : E, g ξ : ℝ) : ℂ) = ∫ ξ : E, (g ξ : ℂ) from
      integral_ofReal.symm, ← integral_congr_ae (.of_forall hpoint),
      integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hterm_int a b]
    push_cast; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hterm_int a b]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hpair a b, integral_const_mul]
  have hg_cont : Continuous g := by
    have hrad_cont : Continuous (fun ξ : E ↦ wendland3DFourierRad (2 * Real.pi * ‖ξ‖)) := by
      rw [show (fun ξ : E ↦ wendland3DFourierRad (2 * Real.pi * ‖ξ‖)) = fun ξ : E ↦ (𝓕 F ξ).re by
        ext ξ; rw [fourier_wendlandC2Profile_three ξ, Complex.ofReal_re]]
      exact Complex.continuous_re.comp (VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar (innerSL ℝ (E := E)).continuous₂ hF_int)
    unfold g; fun_prop
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : E, g ξ₀ ≠ 0 := by
    by_contra hall; push Not at hall; obtain ⟨u, hu⟩ := exists_separating_vector hx
    have hsum0 : ∀ s : ℝ, ∑ a : Fin (N + 1),
        (c a : ℂ) * Complex.exp ((2 * Real.pi * Complex.I * (⟪x a, u⟫_ℝ : ℂ)) * (s : ℂ)) = 0 := by
      intro s; have hnorm0 : ‖∑ a : Fin (N + 1), (c a : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (⟪x a, s • u⟫_ℝ : ℂ))‖ ^ 2 = 0 :=
        (mul_eq_zero.mp (hall (s • u))).resolve_left (wendland3DFourierRad_pos _).ne'
      convert norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0) using 1
      exact Finset.sum_congr rfl fun a _ ↦ by rw [real_inner_smul_right]; push_cast; ring_nf
    have hz_inj : Function.Injective
        (fun a : Fin (N + 1) ↦ 2 * Real.pi * Complex.I * (⟪x a, u⟫_ℝ : ℂ)) := fun a b hab ↦
      hu (Complex.ofReal_injective (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hab))
    exact hc (funext fun a ↦ Complex.ofReal_injective (eq_zero_of_sum_cexp_eq_zero hz_inj hsum0 a))
  exact hident ▸ MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hg_cont hg_int
    (fun _ ↦ mul_nonneg (wendland3DFourierRad_pos _).le (sq_nonneg _)) hξ₀

/-- **Strict positive definiteness of `wendlandC2Kernel` in $\mathbb{R}^3$**. -/
theorem isStrictlyPosDefKernel_wendlandC2Kernel_three {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDefKernel (wendlandC2Kernel ε (V := EuclideanSpace ℝ (Fin 3))) := by
  rw [show wendlandC2Kernel ε (V := EuclideanSpace ℝ (Fin 3)) =
      fun x z ↦ wendlandC2Kernel 1 (ε • x) (ε • z) by
    ext x z; simp only [wendlandC2Kernel_def, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]; ring_nf]
  exact isStrictlyPosDefKernel_wendlandC2Kernel_three_one.comp_injective
    (smul_right_injective (EuclideanSpace ℝ (Fin 3)) hε.ne')

/-- **Strict positive definiteness of `wendlandC2Kernel` in dimensions $d \le 3$**. -/
theorem isStrictlyPosDefKernel_wendlandC2Kernel {d : ℕ} (hd : d ≤ 3) {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDefKernel (wendlandC2Kernel ε (V := EuclideanSpace ℝ (Fin d))) := by
  let ι : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ if hj : (j : ℕ) < d then x ⟨j, hj⟩ else 0)
  have hι_inj : Function.Injective ι := fun x y hxy ↦ by
    ext k; simpa [ι, k.isLt] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v ⟨k.1, by omega⟩) hxy
  have hι_norm : ∀ x z : EuclideanSpace ℝ (Fin d), ‖ι x - ι z‖ = ‖x - z‖ := fun x z ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    interval_cases d <;> simp [ι, Fin.sum_univ_three, Fin.sum_univ_two]
  rw [show wendlandC2Kernel ε (V := EuclideanSpace ℝ (Fin d)) =
      fun x z ↦ wendlandC2Kernel ε (ι x) (ι z) by
    ext x z; rw [wendlandC2Kernel_def, wendlandC2Kernel_def, hι_norm]]
  exact (isStrictlyPosDefKernel_wendlandC2Kernel_three hε).comp_injective hι_inj

/-! ### 5. Matérn $5/2$ Kernel, Subordination Integral, and Strict Positive Definiteness -/

/-- The Matérn $5/2$ radial profile with length-scale parameter $\ell > 0$. -/
noncomputable def matern52Profile (ℓ r : ℝ) : ℝ :=
  (1 + Real.sqrt 5 * r / ℓ + 5 * r ^ 2 / (3 * ℓ ^ 2)) * Real.exp (-(Real.sqrt 5 * r / ℓ))

/-- Definitional unfolding of `matern52Profile`. -/
theorem matern52Profile_def (ℓ r : ℝ) :
    matern52Profile ℓ r =
      (1 + Real.sqrt 5 * r / ℓ + 5 * r ^ 2 / (3 * ℓ ^ 2)) *
        Real.exp (-(Real.sqrt 5 * r / ℓ)) := by rfl

/-- Pointwise evaluation of `matern52Profile`. -/
@[simp, grind =]
theorem matern52Profile_apply (ℓ r : ℝ) :
    matern52Profile ℓ r =
      (1 + Real.sqrt 5 * r / ℓ + 5 * r ^ 2 / (3 * ℓ ^ 2)) *
        Real.exp (-(Real.sqrt 5 * r / ℓ)) := by rfl

section SeminormedMatern52
variable {V : Type*} [SeminormedAddCommGroup V]

/-- The Matérn $5/2$ radial kernel on a seminormed space $V$. -/
noncomputable def matern52Kernel (ℓ : ℝ) (x z : V) : ℝ := matern52Profile ℓ ‖x - z‖

/-- Definitional unfolding of `matern52Kernel`. -/
theorem matern52Kernel_def (ℓ : ℝ) (x z : V) :
    matern52Kernel ℓ x z = matern52Profile ℓ ‖x - z‖ := by rfl

/-- Pointwise evaluation of `matern52Kernel`. -/
@[simp, grind =]
theorem matern52Kernel_apply (ℓ : ℝ) (x z : V) :
    matern52Kernel ℓ x z = matern52Profile ℓ ‖x - z‖ := by rfl

/-- Symmetry of `matern52Kernel`. -/
theorem matern52Kernel_symm (ℓ : ℝ) (x z : V) : matern52Kernel ℓ x z = matern52Kernel ℓ z x := by
  rw [matern52Kernel_def, matern52Kernel_def, norm_sub_rev]

/-- Diagonal evaluation of `matern52Kernel`: $k_\ell(x, x) = 1$. -/
theorem matern52Kernel_self (ℓ : ℝ) (x : V) : matern52Kernel ℓ x x = 1 := by simp
end SeminormedMatern52

private lemma sq_mul_exp_neg_le_four {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * Real.exp (-u) ≤ 4 := by
  have h2 : (u / 2) ^ 2 ≤ Real.exp (u / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (u / 2)]) 2
  rw [pow_two (Real.exp (u / 2)), ← Real.exp_add, add_halves] at h2
  calc u ^ 2 * Real.exp (-u) = 4 * ((u / 2) ^ 2 * Real.exp (-u)) := by ring
    _ ≤ 4 * (Real.exp u * Real.exp (-u)) := by gcongr
    _ = 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma integrableOn_pow_four_mul_exp_neg_sq :
    IntegrableOn (fun t : ℝ ↦ t ^ 4 * Real.exp (-t ^ 2)) (Ioi 0) := by
  have hhalf := (integrableOn_Ioi_exp_neg_mul_sq_iff (b := (1 / 2 : ℝ))).mpr (by norm_num)
  refine (hhalf.const_mul 16).mono' (((continuous_pow 4).mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
  have hexp : Real.exp (-t ^ 2) = Real.exp (-(t ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show t ^ 4 * Real.exp (-t ^ 2) =
      4 * ((t ^ 2 / 2) ^ 2 * Real.exp (-(t ^ 2 / 2))) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) by
    rw [hexp]; ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sq_mul_exp_neg_le_four (by positivity)) (by norm_num)) (Real.exp_pos _).le).trans_eq (by ring)

/-- **Fourth-moment Cauchy--Schlömilch subordination integral**. -/
theorem integral_Ioi_pow_four_mul_exp_neg_sq_sub_div_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-t ^ 2 - a ^ 2 / t ^ 2) =
      (Real.sqrt Real.pi / 8) * (3 + 6 * a + 4 * a ^ 2) * Real.exp (-2 * a) := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 - a ^ 2 / t ^ 2)
  have hE_le : ∀ t : ℝ, E t ≤ Real.exp (-t ^ 2) := fun t ↦
    Real.exp_le_exp.mpr (by linarith [show 0 ≤ a ^ 2 / t ^ 2 by positivity])
  have hE_contOn : ContinuousOn E (Ioi 0) := fun t ht ↦ (Real.continuous_exp.continuousAt.comp
    (((continuousAt_id.pow 2).neg).sub (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 ht.ne')))).continuousWithinAt
  have hgauss : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Ioi 0) :=
    ((integrableOn_Ioi_exp_neg_mul_sq_iff (b := 1)).mpr one_pos).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hE_int : IntegrableOn E (Ioi 0) := hgauss.mono'
    (hE_contOn.aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono
      fun t _ ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hE_le t)
  have hpow4_int : IntegrableOn (fun t : ℝ ↦ t ^ 4 * E t) (Ioi 0) :=
    integrableOn_pow_four_mul_exp_neg_sq.mono'
      (((continuousOn_pow 4).mul hE_contOn).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le 4) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left (hE_le t) (pow_nonneg ht.le 4))
  have hsq_int : IntegrableOn (fun t : ℝ ↦ t ^ 2 * E t) (Ioi 0) := (hE_int.add hpow4_int).mono'
    (((continuousOn_pow 2).mul hE_contOn).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
      have hle : t ^ 2 ≤ 1 + t ^ 4 := by nlinarith [sq_nonneg (t ^ 2 - 1 / 2)]
      dsimp only [Pi.add_apply]; nlinarith [Real.exp_pos (-t ^ 2 - a ^ 2 / t ^ 2)])
  let g : ℝ → ℝ := fun t ↦ -t ^ 3 * E t
  let g' : ℝ → ℝ := fun t ↦ (2 * t ^ 4 - 3 * t ^ 2 - 2 * a ^ 2) * E t
  have hg_zero : ContinuousWithinAt g (Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ 3) (Eventually.mono self_mem_nhdsWithin
      fun t (ht : 0 ≤ t) ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg ht 3),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (pow_nonneg ht 3)
          ((hE_le t).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))))
      (by simpa using
        ((continuous_pow 3).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
  have hg_top : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 4 / t) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (pow_pos ht 3), abs_of_pos (Real.exp_pos _)]
    calc t ^ 3 * E t ≤ t ^ 3 * Real.exp (-t ^ 2) :=
          mul_le_mul_of_nonneg_left (hE_le t) (by positivity)
      _ = ((t ^ 2) ^ 2 * Real.exp (-t ^ 2)) / t := by field_simp [ht.ne']
      _ ≤ 4 / t := by gcongr; exact sq_mul_exp_neg_le_four (sq_nonneg t)
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.ne'
    have hpow2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
    have harg : HasDerivAt (fun s : ℝ ↦ -s ^ 2 - a ^ 2 / s ^ 2) (-2 * t + 2 * a ^ 2 / t ^ 3) t :=
      (hpow2.fun_neg.fun_sub ((hasDerivAt_const t (a ^ 2)).div hpow2
        (pow_ne_zero 2 ht0))).congr_deriv (by field_simp [ht0]; ring)
    exact (((hasDerivAt_pow 3 t).neg.congr_deriv (by norm_num) :
      HasDerivAt (fun s : ℝ ↦ -s ^ 3) (-3 * t ^ 2) t).mul
      (by simpa only [E, mul_comm] using harg.exp :
        HasDerivAt E ((-2 * t + 2 * a ^ 2 / t ^ 3) * E t) t)).congr_deriv
      (by dsimp only [g', Pi.neg_apply]; field_simp [ht0]; ring)
  have h12_int : IntegrableOn (fun t : ℝ ↦ 2 * (t ^ 4 * E t) - 3 * (t ^ 2 * E t)) (Ioi 0) :=
    (hpow4_int.const_mul 2).sub (hsq_int.const_mul 3)
  have h3_int : IntegrableOn (fun t : ℝ ↦ 2 * a ^ 2 * E t) (Ioi 0) := hE_int.const_mul (2 * a ^ 2)
  have hg'_eq : g' = fun t ↦ (2 * (t ^ 4 * E t) - 3 * (t ^ 2 * E t)) - 2 * a ^ 2 * E t := by
    ext t; simp only [g']; ring
  have hftc : ∫ t in Ioi (0 : ℝ), g' t = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hg_zero hg_deriv (hg'_eq ▸ h12_int.sub h3_int) hg_top]
    simp [g]
  rw [show ∫ t in Ioi (0 : ℝ), g' t = 2 * (∫ t in Ioi (0 : ℝ), t ^ 4 * E t) -
      3 * (∫ t in Ioi (0 : ℝ), t ^ 2 * E t) - 2 * a ^ 2 * (∫ t in Ioi (0 : ℝ), E t) by
    rw [hg'_eq, integral_sub h12_int h3_int, integral_sub (hpow4_int.const_mul 2)
      (hsq_int.const_mul 3), integral_const_mul, integral_const_mul, integral_const_mul],
    integral_Ioi_sq_mul_exp_neg_sq_sub_div_sq ha,
    integral_Ioi_exp_neg_sq_sub_div_sq ha] at hftc
  change ∫ t in Ioi (0 : ℝ), t ^ 4 * E t = _; linarith

/-- **Gaussian scale-mixture representation of `matern52Profile`**. -/
theorem matern52Profile_eq_integral {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 ≤ r) :
    matern52Profile ℓ r = (8 / (3 * Real.sqrt Real.pi)) * ∫ t in Set.Ioi (0 : ℝ),
        t ^ 4 * Real.exp (-t ^ 2) * Real.exp (-((5 / (4 * ℓ ^ 2 * t ^ 2)) * r ^ 2)) := by
  let a : ℝ := Real.sqrt 5 * r / (2 * ℓ); have ha : 0 ≤ a := by positivity
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show (fun t : ℝ ↦ t ^ 4 * Real.exp (-t ^ 2) *
        Real.exp (-((5 / (4 * ℓ ^ 2 * t ^ 2)) * r ^ 2))) =
      fun t : ℝ ↦ t ^ 4 * Real.exp (-t ^ 2 - a ^ 2 / t ^ 2) by
    ext t; rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [a]; field_simp [hℓ.ne']
    rw [h5]; ring, integral_Ioi_pow_four_mul_exp_neg_sq_sub_div_sq ha, matern52Profile_def,
    show -2 * a = -(Real.sqrt 5 * r / ℓ) by dsimp only [a]; ring,
    ← show (3 + 6 * a + 4 * a ^ 2) / 3 = 1 + Real.sqrt 5 * r / ℓ + 5 * r ^ 2 / (3 * ℓ ^ 2) by
      dsimp only [a]; field_simp [hℓ.ne']; nlinarith [h5]]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- **Strict positive definiteness of `matern52Kernel`**. -/
theorem isStrictlyPosDefKernel_matern52Kernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Matrix.IsStrictlyPosDefKernel (matern52Kernel ℓ (V := V)) := by
  rw [Matrix.isStrictlyPosDefKernel_iff]; refine ⟨matern52Kernel_symm ℓ, fun N x hx w hw ↦ ?_⟩
  let α : ℝ := 8 / (3 * Real.sqrt Real.pi); let c : ℝ := Real.sqrt 5 / ℓ
  let φ : ℝ → ℝ := fun t ↦ t ^ 4 * Real.exp (-t ^ 2); have hα : 0 < α := by positivity
  have hφ_cont : ContinuousOn φ (Ioi 0) := by unfold φ; fun_prop
  have hφ_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < φ t := fun _ ht ↦ mul_pos (pow_pos ht 4) (Real.exp_pos _)
  have hrep : ∀ y z : V, matern52Kernel ℓ y z =
      α * ∫ t in Ioi (0 : ℝ), φ t * RadialBasis.gaussianKernel (c ^ 2 / (4 * t ^ 2)) y z := by
    intro y z; rw [matern52Kernel_def, matern52Profile_eq_integral hℓ (norm_nonneg (y - z))]
    refine congrArg (α * ·) (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
    rw [RadialBasis.gaussianKernel_def]; congr 2; dsimp only [c]; field_simp [hℓ.ne']
    rw [Real.sq_sqrt (by norm_num)]; ring
  let g : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ := fun j k t ↦
    w j * w k * (φ t * RadialBasis.gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k))
  have hg_int : ∀ j k, IntegrableOn (g j k) (Ioi 0) := fun j k ↦ by
    have hgk_cont : ContinuousOn
        (fun t : ℝ ↦ RadialBasis.gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k)) (Ioi 0) :=
      fun t ht ↦ by
        simp only [RadialBasis.gaussianKernel_def]
        exact (Real.continuous_exp.continuousAt.comp (((continuousAt_const.div
          (continuousAt_const.mul (continuousAt_id.pow 2)) (mul_ne_zero four_ne_zero
          (pow_ne_zero 2 ht.ne'))).neg).mul continuousAt_const)).continuousWithinAt
    refine (integrableOn_pow_four_mul_exp_neg_sq.const_mul |w j * w k|).mono'
      ((continuousOn_const.mul (hφ_cont.mul hgk_cont)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have hφt : 0 ≤ φ t := (hφ_pos t ht).le
        dsimp only [g]; rw [Real.norm_eq_abs, RadialBasis.gaussianKernel_def, show |w j * w k *
            (φ t * Real.exp (-(c ^ 2 / (4 * t ^ 2)) * ‖x j - x k‖ ^ 2))| =
            |w j * w k| * (φ t * Real.exp (-(c ^ 2 / (4 * t ^ 2)) * ‖x j - x k‖ ^ 2)) by
          simp only [abs_mul, abs_of_nonneg hφt, abs_of_pos (Real.exp_pos _)]]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
          (by linarith [show 0 ≤ (c ^ 2 / (4 * t ^ 2)) * ‖x j - x k‖ ^ 2 by positivity])) hφt)
          (abs_nonneg _)).trans_eq (by ring))
  let F : ℝ → ℝ := fun t ↦ ∑ j, ∑ k, g j k t
  have hF_int : IntegrableOn F (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int j k
  rw [show (∑ j, ∑ k, w j * w k * matern52Kernel ℓ (x j) (x k)) = α * ∫ t in Ioi (0 : ℝ), F t by
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int j k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hg_int j k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hrep (x j) (x k), show g j k = fun t ↦ (w j * w k) *
        (φ t * RadialBasis.gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k)) from rfl,
        integral_const_mul]; ring]
  refine mul_pos hα ?_
  have hF_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < F t := fun t (ht : 0 < t) ↦ by
    rw [show F t = φ t * ∑ j, ∑ k, w j * w k *
        RadialBasis.gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k) by
      simp only [F, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_pos (hφ_pos t ht) ((Matrix.isStrictlyPosDefKernel_iff.mp
      (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := V) (t := c ^ 2 / (4 * t ^ 2))
        (by positivity))).2 N x hx w hw)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hF_pos t ht).le) hF_int]
  exact (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Ioo (1 : ℝ) 2)).trans_le
    (measure_mono fun t ht ↦ ⟨(hF_pos t (lt_trans zero_lt_one ht.1)).ne',
      lt_trans zero_lt_one ht.1⟩)

end Papers.arxiv_2311_04311
