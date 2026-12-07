module

/- Source paper attribution (adapted work):
   Adapted from: Ali Alshawabkeh, Georgios Tzounas, Ángel Molina-García, and Federico Milano,
   "Instantaneous Frequency Estimation in Unbalanced Systems Using Affine Differential Geometry",
   arXiv:2310.12299 (v2), https://arxiv.org/abs/2310.12299.
   Copyright (c) 2023 Ali Alshawabkeh, Georgios Tzounas, Ángel Molina-García, and Federico Milano.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Geometry.AffineDifferentialGeometry.EquiaffineFrenet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Arbitrary-Parameter Planar Affine Moving Frames and Curvature

Planar affine differential geometry for arbitrary-parameter non-inflectional curves
$x : \mathbb{R} \to \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) equipped with `Affine.planarDetForm`:
1. **Signed affine speed and arc length**: `signedAffineSpeed` via
`Real.signedCbrt` of
   `Affine.affineWronskian`, `signedAffineArcLength`, comparison with
   `Affine.equiaffineSpeed` and `Affine.equiaffineArcLength`, regularity, and the Fundamental
   Theorem of Calculus.
2. **Chain-rule affine moving frame and curvature**: `affineParamTangent`,
   `affineParamNormal`, `affineParamThirdDeriv`,
   `affineParamCurvature`,
   second-jet normal expansion, unit-bracket normalization, collinearity of first and third affine
   derivatives, the third-order affine Frenet equation, agreement with `Affine.equiaffineTangent`,
   `Affine.equiaffineNormal`, and `Affine.equiaffineCurvature` along unit-Wronskian curves, and
   invariance under positive reparameterizations and unimodular affine maps.
3. **Constant-Wronskian reductions and conic sign trichotomy**: closed-form simplifications under
   locally constant Wronskian, plus explicit Wronskian, constant affine curvature, and sign
   trichotomy ($\kappa_a = 0$, $\kappa_a > 0$, $\kappa_a < 0$) for nonsingular parabolas, ellipses,
   and hyperbolas.

## Main declarations

- `signedAffineSpeed`,
  `signedAffineSpeed_pow_three`,
  `abs_signedAffineSpeed`,
  `contDiffAt_signedAffineSpeed`,
  `signedAffineArcLength`,
  `signedAffineArcLength_of_nonneg_wronskian`,
  `hasDerivAt_signedAffineArcLength`,
  `deriv_signedAffineArcLength`.
- `affineParamTangent`, `affineParamNormal`,
  `affineParamNormal_eq_jets`,
  `affineParamThirdDeriv`,
  `affineParamCurvature`,
  `planarDetForm_affineParamTangent_affineParamNormal`,
  `planarDetForm_affineParamTangent_affineParamThirdDeriv`,
  `not_linearIndependent_affineParamTangent_affineParamThirdDeriv`,
  `not_linearIndependent_planarUnitCircle_deriv_three`,
  `affineParamThirdDeriv_eq_neg_curvature_smul`.
- `affineParamTangent_eq_equiaffineTangent`,
  `affineParamNormal_eq_equiaffineNormal`,
  `affineParamThirdDeriv_of_wronskian_eq_one`,
  `affineParamCurvature_eq_equiaffineCurvature`,
  `affineParamTangent_comp`,
  `affineParamNormal_comp`,
  `affineParamThirdDeriv_comp`,
  `affineParamCurvature_comp`,
  `affineParamCurvature_affineMap_comp_of_det_eq_one`.
- `affineParamTangent_of_const_wronskian`,
  `affineParamNormal_of_const_wronskian`,
  `affineParamThirdDeriv_of_const_wronskian`,
  `affineParamThirdDeriv_of_const_wronskian_signedCbrt`,
  `affineParamCurvature_of_const_wronskian`,
  `affineWronskian_parabola`,
  `affineParamCurvature_parabola`,
  `affineWronskian_ellipse`,
  `affineParamCurvature_ellipse`,
  `affineParamCurvature_ellipse_pos`,
  `affineWronskian_hyperbola`,
  `affineParamCurvature_hyperbola`,
  `affineParamCurvature_hyperbola_neg`.

## Source correspondence

- `freqaffine.tex`:
  - `\label{eq:outer}`, `\label{eq: dot sigma}`:
    `signedAffineSpeed`,
    `signedAffineArcLength`,
    `hasDerivAt_signedAffineArcLength`,
    `deriv_signedAffineArcLength`.
  - `\label{eq: cond}`, eq. (6), `\label{eq: affine curvature}`:
    `affineParamTangent`, `affineParamNormal`,
    `affineParamThirdDeriv`,
    `affineParamCurvature`,
    `planarDetForm_affineParamTangent_affineParamNormal`,
    `planarDetForm_affineParamTangent_affineParamThirdDeriv`,
    `affineParamThirdDeriv_eq_neg_curvature_smul`.
  - `\label{eq:xprime}`, `\label{eq:kappa_base}`:
    `affineParamTangent_of_const_wronskian`,
    `affineParamNormal_of_const_wronskian`,
    `affineParamThirdDeriv_of_const_wronskian`,
    `affineParamThirdDeriv_of_const_wronskian_signedCbrt`,
    `affineParamCurvature_of_const_wronskian`.
  - Lines 177–178 (conic section affine curvature constancy and sign trichotomy):
    `affineParamCurvature_parabola`,
    `affineParamCurvature_ellipse`,
    `affineParamCurvature_ellipse_pos`,
    `affineParamCurvature_hyperbola`,
    `affineParamCurvature_hyperbola_neg`.

## Formalization Notes

- Prose slip on lines 159–160: after deriving
  $[\mathbf{x}'(\sigma), \mathbf{x}'''(\sigma)] = 0$, the text states that $\mathbf{x}'$ and
  $\mathbf{x}'''$ are "linearly independent", before writing the proportional relation
  $\mathbf{x}'''(\sigma) = -\kappa_a(\sigma)\,\mathbf{x}'(\sigma)$ in eq. (6). Vanishing of the
  two-dimensional determinant with nonzero $\mathbf{x}'$ instead expresses linear *dependence*
  (collinearity), formalized in
  `not_linearIndependent_affineParamTangent_affineParamThirdDeriv`
  together with the
  unit-circle witness
  `not_linearIndependent_planarUnitCircle_deriv_three`.
-/

public section

open Set MeasureTheory
open scoped Matrix Topology

namespace Papers.arxiv_2310_12299

open Affine

section PrivateHelpers

private lemma finrank_plane : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
  finrank_euclideanSpace_fin

private lemma planarDetForm_swap (u v : EuclideanSpace ℝ (Fin 2)) :
    planarDetForm ![v, u] = -planarDetForm ![u, v] := by
  simpa using alternatingTwoForm_linear_comb planarDetForm 0 1 1 0 u v

private lemma inv_mul_smul_cancel {a b : ℝ} (ha : a ≠ 0) {V : Type*} [AddCommGroup V]
    [Module ℝ V] (v : V) : (a * b)⁻¹ • (a • v) = b⁻¹ • v := by
  rw [mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ ha, one_mul]

private lemma contDiffAt_affineWronskian {n : WithTop ℕ∞}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hx : ContDiffAt ℝ (n + 2) x t) :
    ContDiffAt ℝ n (affineWronskian planarDetForm x) t := by
  have hd1 : ContDiffAt ℝ (n + 1) (deriv x) t := hx.derivWithin (by rw [add_assoc]; norm_num)
  have hd2 : ContDiffAt ℝ n (deriv (deriv x)) t := hd1.derivWithin le_rfl
  let B := alternatingTwoFormToCLM planarDetForm
  have hB : ContDiffAt ℝ n (fun s ↦ B (deriv x s) (deriv (deriv x) s)) t :=
    (B.contDiff.contDiffAt.comp t (hd1.of_le le_self_add)).clm_apply hd2
  simpa only [B, alternatingTwoFormToCLM_apply, affineWronskian_def] using hB

private lemma contDiffAt_signedCbrt {n : WithTop ℕ∞} {u : ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ n Real.signedCbrt u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hev : Real.signedCbrt =ᶠ[𝓝 u] fun y : ℝ ↦ -((-y) ^ ((1 : ℝ) / 3)) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy using Real.signedCbrt_of_neg hy
    exact ((contDiffAt_id.neg.rpow_const_of_ne (neg_ne_zero.mpr hu)).neg).congr_of_eventuallyEq hev
  · have hev : Real.signedCbrt =ᶠ[𝓝 u] fun y : ℝ ↦ y ^ ((1 : ℝ) / 3) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy using Real.signedCbrt_of_nonneg hy.le
    exact (contDiffAt_id.rpow_const_of_ne hu).congr_of_eventuallyEq hev

end PrivateHelpers

section SignedSpeedAndArcLength

/-- The *signed affine speed* $\dot{\sigma}(t) := [\dot{x}(t), \ddot{x}(t)]^{1/3}$ of a planar
curve $x : \mathbb{R} \to \mathbb{R}^2$, defined via `Real.signedCbrt` of `affineWronskian`. -/
noncomputable def signedAffineSpeed (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.signedCbrt (affineWronskian planarDetForm x t)
/-- Definitional equality for `signedAffineSpeed`. -/
lemma signedAffineSpeed_def (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    signedAffineSpeed x = fun t ↦ Real.signedCbrt (affineWronskian planarDetForm x t) := by rfl
/-- Pointwise evaluation of `signedAffineSpeed` at parameter `t`. -/
@[grind =] lemma signedAffineSpeed_apply (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    signedAffineSpeed x t = Real.signedCbrt (affineWronskian planarDetForm x t) := by rfl
/-- A constant planar curve has zero signed affine speed everywhere. -/
@[simp] lemma signedAffineSpeed_const (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    signedAffineSpeed (fun _ ↦ c) t = 0 := by
  rw [signedAffineSpeed_apply, affineWronskian_const, Real.signedCbrt_zero]
/-- Cubing `signedAffineSpeed x t` recovers `Affine.affineWronskian
planarDetForm x t`. -/
@[simp, grind =] theorem signedAffineSpeed_pow_three (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    signedAffineSpeed x t ^ 3 = affineWronskian planarDetForm x t := by
  rw [signedAffineSpeed_apply, Real.signedCbrt_pow_three]
/-- For nonnegative planar affine Wronskian at `t`, `signedAffineSpeed` equals `W ^ (1 / 3)`. -/
theorem signedAffineSpeed_of_nonneg {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hW : 0 ≤ affineWronskian planarDetForm x t) :
    signedAffineSpeed x t = affineWronskian planarDetForm x t ^ ((1 : ℝ) / 3) := by
  rw [signedAffineSpeed_apply, Real.signedCbrt_of_nonneg hW]
/-- The magnitude of `signedAffineSpeed` equals `Affine.equiaffineSpeed
planarDetForm`. -/
@[simp, grind =] theorem abs_signedAffineSpeed (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    |signedAffineSpeed x t| = equiaffineSpeed planarDetForm x t := by
  rw [signedAffineSpeed_apply, equiaffineSpeed_apply]
  rcases le_or_gt 0 (affineWronskian planarDetForm x t) with hW | hW
  · rw [Real.signedCbrt_of_nonneg hW, abs_of_nonneg (Real.rpow_nonneg hW _), abs_of_nonneg hW]
  · have hneg : 0 ≤ -affineWronskian planarDetForm x t := by linarith
    rw [Real.signedCbrt_of_neg hW, abs_neg, abs_of_nonneg (Real.rpow_nonneg hneg _), abs_of_neg hW]
/-- `signedAffineSpeed x t` vanishes iff the planar affine Wronskian
vanishes at `t`. -/
@[simp, grind =] theorem signedAffineSpeed_eq_zero_iff {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    signedAffineSpeed x t = 0 ↔ affineWronskian planarDetForm x t = 0 := by
  rw [signedAffineSpeed_apply, Real.signedCbrt_eq_zero_iff]
/-- `signedAffineSpeed x t` is nonzero iff the planar affine Wronskian is
nonzero at `t`. -/
theorem signedAffineSpeed_ne_zero_iff {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    signedAffineSpeed x t ≠ 0 ↔ affineWronskian planarDetForm x t ≠ 0 :=
  not_congr signedAffineSpeed_eq_zero_iff
/-- At any non-inflectional point of a planar curve, `signedAffineSpeed`
is nonzero. -/
theorem signedAffineSpeed_ne_zero_of_isNonInflectionalAt {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : IsNonInflectionalAt planarDetForm x t) : signedAffineSpeed x t ≠ 0 :=
  signedAffineSpeed_ne_zero_iff.mpr h.affineWronskian_ne_zero
/-- `signedAffineSpeed x t` is positive iff `affineWronskian planarDetForm x t` is positive. -/
@[simp, grind =] theorem signedAffineSpeed_pos_iff {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    0 < signedAffineSpeed x t ↔ 0 < affineWronskian planarDetForm x t := by
  rw [signedAffineSpeed_apply, Real.signedCbrt_pos_iff]
/-- `signedAffineSpeed x t` is negative iff `affineWronskian planarDetForm x t` is negative. -/
@[simp, grind =] theorem signedAffineSpeed_neg_iff {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    signedAffineSpeed x t < 0 ↔ affineWronskian planarDetForm x t < 0 := by
  rw [signedAffineSpeed_apply, Real.signedCbrt_neg_iff]

/-- If $x$ is $C^2$ at $t$, then `signedAffineSpeed x` is continuous at
$t$. -/
theorem continuousAt_signedAffineSpeed {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) : ContinuousAt (signedAffineSpeed x) t :=
  Real.continuous_signedCbrt.continuousAt.comp
    (contDiffAt_affineWronskian (n := 0) (hx.of_le (by norm_num))).continuousAt

/-- If $x$ is $C^{n + 2}$ at $t$ with nonzero Wronskian, `signedAffineSpeed x` is $C^n$ at $t$. -/
theorem contDiffAt_signedAffineSpeed {n : WithTop ℕ∞} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ (n + 2) x t) (hW : affineWronskian planarDetForm x t ≠ 0) :
    ContDiffAt ℝ n (signedAffineSpeed x) t :=
  (contDiffAt_signedCbrt hW).comp t (contDiffAt_affineWronskian hx)

/-- The *signed affine arc length*
$\sigma(t) := \int_{t_0}^{t} [\dot{x}(\tau), \ddot{x}(\tau)]^{1/3}\,d\tau$ from $t_0$ to $t$. -/
noncomputable def signedAffineArcLength (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t : ℝ) : ℝ :=
  ∫ τ in t₀..t, signedAffineSpeed x τ
/-- Definitional equality for `signedAffineArcLength`. -/
lemma signedAffineArcLength_def (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t : ℝ) :
    signedAffineArcLength x t₀ t = ∫ τ in t₀..t, signedAffineSpeed x τ := by rfl
/-- The signed affine arc length over `[t₀, t₀]` vanishes. -/
@[simp] lemma signedAffineArcLength_self (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    signedAffineArcLength x t₀ t₀ = 0 := by
  rw [signedAffineArcLength_def, intervalIntegral.integral_same]

/-- When $t_0 \le t$ and the planar affine Wronskian is nonnegative on $[t_0, t]$,
`signedAffineArcLength` coincides with `Affine.equiaffineArcLength
planarDetForm`. -/
theorem signedAffineArcLength_of_nonneg_wronskian {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ t : ℝ}
    (hle : t₀ ≤ t) (hW : ∀ τ ∈ Icc t₀ t, 0 ≤ affineWronskian planarDetForm x τ) :
    signedAffineArcLength x t₀ t = equiaffineArcLength planarDetForm x t₀ t := by
  rw [signedAffineArcLength_def, equiaffineArcLength_def, intervalIntegral.integral_of_le hle,
    ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_
  have hnonneg : 0 ≤ signedAffineSpeed x τ := by
    rw [signedAffineSpeed_apply, Real.signedCbrt_nonneg_iff]; exact hW τ hτ
  rw [← abs_signedAffineSpeed, abs_of_nonneg hnonneg]

/-- **Fundamental Theorem of Calculus (`HasDerivAt` form)** for
`signedAffineArcLength`: if
$x$ is $C^2$ on `Set.uIcc t₀ t`, then $\sigma$ has derivative `signedAffineSpeed x t` at $t$. -/
theorem hasDerivAt_signedAffineArcLength {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ t : ℝ}
    (hx : ∀ τ ∈ uIcc t₀ t, ContDiffAt ℝ 2 x τ) :
    HasDerivAt (signedAffineArcLength x t₀) (signedAffineSpeed x t) t := by
  have hxt : ContDiffAt ℝ 2 x t := hx t right_mem_uIcc
  have hint : IntervalIntegrable (signedAffineSpeed x) volume t₀ t :=
    ContinuousOn.intervalIntegrable fun τ hτ ↦
      (continuousAt_signedAffineSpeed (hx τ hτ)).continuousWithinAt
  obtain ⟨U, hU_sub, hU_open, htU⟩ := mem_nhds_iff.mp (hxt.eventually (by simp))
  have hmeas : StronglyMeasurableAtFilter (signedAffineSpeed x) (𝓝 t) volume :=
    ContinuousAt.stronglyMeasurableAtFilter hU_open
      (fun s hs ↦ continuousAt_signedAffineSpeed (hU_sub hs)) t htU
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas (continuousAt_signedAffineSpeed hxt)

/-- **Fundamental Theorem of Calculus (`deriv` form)** for
`signedAffineArcLength`:
$\frac{d}{dt} \sigma(t) = [\dot{x}(t), \ddot{x}(t)]^{1/3}$ when $x$ is $C^2$ on `Set.uIcc t₀ t`. -/
theorem deriv_signedAffineArcLength {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ t : ℝ}
    (hx : ∀ τ ∈ uIcc t₀ t, ContDiffAt ℝ 2 x τ) :
    deriv (signedAffineArcLength x t₀) t = signedAffineSpeed x t :=
  (hasDerivAt_signedAffineArcLength hx).deriv

end SignedSpeedAndArcLength

section ArbitraryParameterFrameAndCurvature

/-- The *arbitrary-parameter affine tangent* $x'(\sigma) = \dot{x}(t) / \dot{\sigma}(t)$. -/
noncomputable def affineParamTangent (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := (signedAffineSpeed x t)⁻¹ • deriv x t
/-- Definitional equality for `affineParamTangent`. -/
lemma affineParamTangent_def (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    affineParamTangent x = fun t ↦ (signedAffineSpeed x t)⁻¹ • deriv x t := by rfl
/-- Pointwise evaluation of `affineParamTangent` at parameter `t`. -/
@[grind =] lemma affineParamTangent_apply (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineParamTangent x t = (signedAffineSpeed x t)⁻¹ • deriv x t := by rfl
/-- A constant planar curve has vanishing `affineParamTangent` everywhere.
-/
@[simp] lemma affineParamTangent_const (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineParamTangent (fun _ ↦ c) t = 0 := by rw [affineParamTangent_apply, deriv_const, smul_zero]
/-- For nonnegative planar affine Wronskian at `t`, `affineParamTangent` uses `W ^ (1 / 3)`. -/
theorem affineParamTangent_of_nonneg_wronskian {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hW : 0 ≤ affineWronskian planarDetForm x t) :
    affineParamTangent x t = (affineWronskian planarDetForm x t ^ ((1 : ℝ) / 3))⁻¹ • deriv x t := by
  rw [affineParamTangent_apply, signedAffineSpeed_of_nonneg hW]

/-- The *arbitrary-parameter affine normal* $x''(\sigma) = \frac{d}{dt}(x'(\sigma))/\dot{\sigma}$.
-/
noncomputable def affineParamNormal (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := (signedAffineSpeed x t)⁻¹ • deriv (affineParamTangent x) t
/-- Definitional equality for `affineParamNormal`. -/
lemma affineParamNormal_def (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    affineParamNormal x =
      fun t ↦ (signedAffineSpeed x t)⁻¹ • deriv (affineParamTangent x) t := by rfl
/-- Pointwise evaluation of `affineParamNormal` at parameter `t`. -/
@[grind =] lemma affineParamNormal_apply (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineParamNormal x t = (signedAffineSpeed x t)⁻¹ • deriv (affineParamTangent x) t := by rfl
/-- A constant planar curve has vanishing `affineParamNormal` everywhere.
-/
@[simp] lemma affineParamNormal_const (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineParamNormal (fun _ ↦ c) t = 0 := by
  rw [affineParamNormal_apply, funext (affineParamTangent_const c), deriv_const, smul_zero]

/-- The *arbitrary-parameter third affine derivative*
$x'''(\sigma) = \frac{d}{dt}(x''(\sigma)) / \dot{\sigma}(t)$. -/
noncomputable def affineParamThirdDeriv (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := (signedAffineSpeed x t)⁻¹ • deriv (affineParamNormal x) t
/-- Definitional equality for `affineParamThirdDeriv`. -/
lemma affineParamThirdDeriv_def (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    affineParamThirdDeriv x =
      fun t ↦ (signedAffineSpeed x t)⁻¹ • deriv (affineParamNormal x) t := by rfl
/-- Pointwise evaluation of `affineParamThirdDeriv` at parameter `t`. -/
@[grind =] lemma affineParamThirdDeriv_apply (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineParamThirdDeriv x t = (signedAffineSpeed x t)⁻¹ • deriv (affineParamNormal x) t := by rfl
/-- A constant planar curve has vanishing `affineParamThirdDeriv`
everywhere. -/
@[simp] lemma affineParamThirdDeriv_const (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineParamThirdDeriv (fun _ ↦ c) t = 0 := by
  rw [affineParamThirdDeriv_apply, funext (affineParamNormal_const c), deriv_const, smul_zero]

/-- The *arbitrary-parameter affine curvature* $\kappa_a(t) := [x''(\sigma), x'''(\sigma)]$. -/
noncomputable def affineParamCurvature (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  planarDetForm ![affineParamNormal x t, affineParamThirdDeriv x t]
/-- Definitional equality for `affineParamCurvature`. -/
lemma affineParamCurvature_def (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    affineParamCurvature x =
      fun t ↦ planarDetForm ![affineParamNormal x t, affineParamThirdDeriv x t] := by rfl
/-- Pointwise evaluation of `affineParamCurvature` at parameter `t`. -/
@[grind =] lemma affineParamCurvature_apply (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineParamCurvature x t =
      planarDetForm ![affineParamNormal x t, affineParamThirdDeriv x t] := by rfl
/-- A constant planar curve has vanishing `affineParamCurvature`
everywhere. -/
@[simp] lemma affineParamCurvature_const (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineParamCurvature (fun _ ↦ c) t = 0 := by
  rw [affineParamCurvature_apply, affineParamNormal_const, affineParamThirdDeriv_const]; simp

private lemma contDiffAt_affineParamTangent {n : WithTop ℕ∞}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ (n + 2) x t) (hW : affineWronskian planarDetForm x t ≠ 0) :
    ContDiffAt ℝ n (affineParamTangent x) t := by
  have hdx : ContDiffAt ℝ n (deriv x) t :=
    (hx.derivWithin (m := n + 1) (by rw [add_assoc]; norm_num)).of_le le_self_add
  exact ((contDiffAt_signedAffineSpeed hx hW).inv (signedAffineSpeed_ne_zero_iff.mpr hW)).smul hdx

private lemma contDiffAt_affineParamNormal {n : WithTop ℕ∞}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ (n + 3) x t) (hW : affineWronskian planarDetForm x t ≠ 0) :
    ContDiffAt ℝ n (affineParamNormal x) t := by
  have hx' : ContDiffAt ℝ ((n + 1) + 2) x t := by convert hx using 1; rw [add_assoc]; norm_num
  have hT : ContDiffAt ℝ n (deriv (affineParamTangent x)) t :=
    (contDiffAt_affineParamTangent hx' hW).derivWithin le_rfl
  have hσ : ContDiffAt ℝ n (signedAffineSpeed x) t :=
    (contDiffAt_signedAffineSpeed hx' hW).of_le le_self_add
  exact (hσ.inv (signedAffineSpeed_ne_zero_iff.mpr hW)).smul hT

/-- **Second-jet expansion of the arbitrary-parameter affine normal**: for a $C^3$ non-inflectional
planar curve at $t$,
$x''(\sigma) = \dot{\sigma}(t)^{-2}\ddot{x}(t) - (\ddot{\sigma}(t)/\dot{\sigma}(t)^3)\dot{x}(t)$. -/
theorem affineParamNormal_eq_jets {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hW : affineWronskian planarDetForm x t ≠ 0) :
    affineParamNormal x t =
      (signedAffineSpeed x t ^ 2)⁻¹ • deriv (deriv x) t -
        (deriv (signedAffineSpeed x) t / signedAffineSpeed x t ^ 3) • deriv x t := by
  have hx1 : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 2) x t := hx.of_le (by norm_num)
  have hσ_diff : HasDerivAt (signedAffineSpeed x) (deriv (signedAffineSpeed x) t) t :=
    ((contDiffAt_signedAffineSpeed hx1 hW).differentiableAt one_ne_zero).hasDerivAt
  have hσ_ne : signedAffineSpeed x t ≠ 0 := signedAffineSpeed_ne_zero_iff.mpr hW
  have hdx_diff : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hT_hd : HasDerivAt (affineParamTangent x)
      ((signedAffineSpeed x t)⁻¹ • deriv (deriv x) t +
        (-deriv (signedAffineSpeed x) t / signedAffineSpeed x t ^ 2) • deriv x t) t :=
    (hσ_diff.inv hσ_ne).smul hdx_diff
  rw [affineParamNormal_apply, hT_hd.deriv, smul_add, smul_smul, smul_smul]
  have hc1 : (signedAffineSpeed x t)⁻¹ * (signedAffineSpeed x t)⁻¹ =
      (signedAffineSpeed x t ^ 2)⁻¹ := by rw [sq, mul_inv]
  have hc2 : (signedAffineSpeed x t)⁻¹ *
      (-deriv (signedAffineSpeed x) t / signedAffineSpeed x t ^ 2) =
      -(deriv (signedAffineSpeed x) t / signedAffineSpeed x t ^ 3) := by field_simp [hσ_ne]
  rw [hc1, hc2, neg_smul, ← sub_eq_add_neg]

/-- **Unit-bracket identity**: along any $C^3$ curve with nonzero planar affine Wronskian at $t$,
$[x'(\sigma), x''(\sigma)] = 1$. -/
theorem planarDetForm_affineParamTangent_affineParamNormal
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hW : affineWronskian planarDetForm x t ≠ 0) :
    planarDetForm ![affineParamTangent x t, affineParamNormal x t] = 1 := by
  set s := signedAffineSpeed x t
  have hT : affineParamTangent x t = s⁻¹ • deriv x t + (0 : ℝ) • deriv (deriv x) t := by
    simp [affineParamTangent_apply, s]
  have hN : affineParamNormal x t = (-(deriv (signedAffineSpeed x) t / s ^ 3)) • deriv x t +
      (s ^ 2)⁻¹ • deriv (deriv x) t := by
    rw [affineParamNormal_eq_jets hx hW, sub_eq_add_neg, ← neg_smul, add_comm]
  rw [hT, hN, alternatingTwoForm_linear_comb, ← affineWronskian_apply]
  have hpow : s⁻¹ * (s ^ 2)⁻¹ = (s ^ 3)⁻¹ := by rw [← mul_inv, ← pow_succ']
  rw [zero_mul, sub_zero, hpow, signedAffineSpeed_pow_three, inv_mul_cancel₀ hW]

/-- **Collinearity of first and third arbitrary-parameter affine derivatives**: along any $C^4$
curve with nonzero planar affine Wronskian at $t$, $[x'(\sigma), x'''(\sigma)] = 0$. -/
theorem planarDetForm_affineParamTangent_affineParamThirdDeriv
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 4 x t) (hW : affineWronskian planarDetForm x t ≠ 0) :
    planarDetForm ![affineParamTangent x t, affineParamThirdDeriv x t] = 0 := by
  have hxT : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 2) x t := hx.of_le (by norm_num)
  have hxN : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 3) x t := hx.of_le (by norm_num)
  have hdT : HasDerivAt (affineParamTangent x) (deriv (affineParamTangent x) t) t :=
    ((contDiffAt_affineParamTangent hxT hW).differentiableAt one_ne_zero).hasDerivAt
  have hdN : HasDerivAt (affineParamNormal x) (deriv (affineParamNormal x) t) t :=
    ((contDiffAt_affineParamNormal hxN hW).differentiableAt one_ne_zero).hasDerivAt
  let B := alternatingTwoFormToCLM planarDetForm
  have hB := B.hasDerivAt_of_bilinear (fun _ ↦ hdT) (fun _ ↦ hdN)
  have hW_cont : ContinuousAt (affineWronskian planarDetForm x) t :=
    (contDiffAt_affineWronskian (n := 0) (hx.of_le (by norm_num))).continuousAt
  have hev1 : (fun s ↦ B (affineParamTangent x s) (affineParamNormal x s)) =ᶠ[𝓝 t] fun _ ↦ 1 := by
    filter_upwards [hx.eventually (by simp), hW_cont.eventually_ne hW] with s hxs hWs
    rw [alternatingTwoFormToCLM_apply]
    exact planarDetForm_affineParamTangent_affineParamNormal (hxs.of_le (by norm_num)) hWs
  have heq := hB.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev1)
  have hs_ne : signedAffineSpeed x t ≠ 0 := signedAffineSpeed_ne_zero_iff.mpr hW
  have hT' : deriv (affineParamTangent x) t = signedAffineSpeed x t • affineParamNormal x t := by
    rw [affineParamNormal_apply, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  have hN' : deriv (affineParamNormal x) t = signedAffineSpeed x t • affineParamThirdDeriv x t := by
    rw [affineParamThirdDeriv_apply, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  have hdiag : planarDetForm ![signedAffineSpeed x t • affineParamNormal x t,
      affineParamNormal x t] = 0 := by
    simpa using alternatingTwoForm_linear_comb planarDetForm (signedAffineSpeed x t) 0 1 0
      (affineParamNormal x t) 0
  have hscale : planarDetForm ![affineParamTangent x t,
      signedAffineSpeed x t • affineParamThirdDeriv x t] =
      signedAffineSpeed x t *
        planarDetForm ![affineParamTangent x t, affineParamThirdDeriv x t] := by
    simpa using alternatingTwoForm_linear_comb planarDetForm 1 0 0 (signedAffineSpeed x t)
      (affineParamTangent x t) (affineParamThirdDeriv x t)
  rw [alternatingTwoFormToCLM_apply, alternatingTwoFormToCLM_apply, hT', hN', hdiag, add_zero,
    hscale] at heq
  exact (mul_eq_zero.mp heq).resolve_left hs_ne

/-- **Arbitrary-parameter third-order affine Frenet equation**: along any $C^4$ curve with nonzero
planar affine Wronskian at $t$, $x'''(\sigma) = -\kappa_a(t)\,x'(\sigma)$. -/
theorem affineParamThirdDeriv_eq_neg_curvature_smul {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 4 x t) (hW : affineWronskian planarDetForm x t ≠ 0) :
    affineParamThirdDeriv x t = -affineParamCurvature x t • affineParamTangent x t := by
  have h1 := planarDetForm_affineParamTangent_affineParamNormal
    (hx.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) hW
  have hexp := cramer_frame_expansion finrank_plane h1 (affineParamThirdDeriv x t)
  rw [planarDetForm_affineParamTangent_affineParamThirdDeriv hx hW, zero_smul, add_zero,
    planarDetForm_swap, neg_smul, ← affineParamCurvature_apply] at hexp
  rw [hexp, neg_smul]

/-- **Linear dependence of $x'(\sigma)$ and $x'''(\sigma)$**: along any $C^4$ curve with nonzero
planar affine Wronskian at $t$, `affineParamTangent x t` and `affineParamThirdDeriv x t` are
linearly dependent over $\mathbb{R}$. -/
theorem not_linearIndependent_affineParamTangent_affineParamThirdDeriv
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 4 x t) (hW : affineWronskian planarDetForm x t ≠ 0) :
    ¬ LinearIndependent ℝ ![affineParamTangent x t, affineParamThirdDeriv x t] := by
  intro hli
  have hcomb : ∑ i : Fin 2, (![affineParamCurvature x t, (1 : ℝ)] i) •
      ![affineParamTangent x t, affineParamThirdDeriv x t] i = 0 := by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul,
      affineParamThirdDeriv_eq_neg_curvature_smul hx hW, neg_smul, add_neg_cancel]
  exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![affineParamCurvature x t, 1] hcomb 1)

/-- Concrete unit-circle witness showing that `equiaffineTangent planarUnitCircle σ` and
`deriv (deriv (deriv planarUnitCircle)) σ` are linearly dependent at every $\sigma \in \mathbb{R}$.
-/
theorem not_linearIndependent_planarUnitCircle_deriv_three (σ : ℝ) :
    ¬ LinearIndependent ℝ
      ![equiaffineTangent planarUnitCircle σ, deriv (deriv (deriv planarUnitCircle)) σ] := by
  intro hli
  have hdecomp : planarUnitCircle = fun t ↦
      Real.cos t • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) + Real.sin t • !₂[0, 1] := by
    ext t i; fin_cases i <;> simp
  have hcd : ContDiff ℝ 3 planarUnitCircle := by
    rw [hdecomp]
    exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hode := iteratedDeriv_three_add_equiaffineCurvature_smul_deriv (t := σ) finrank_plane
    hcd.contDiffAt (Filter.Eventually.of_forall affineWronskian_planarUnitCircle)
  rw [equiaffineCurvature_planarUnitCircle, one_smul,
    ← equiaffineTangent_apply planarUnitCircle σ] at hode
  have hcomb : ∑ i : Fin 2, (![(1 : ℝ), 1] i) •
      ![equiaffineTangent planarUnitCircle σ, deriv (deriv (deriv planarUnitCircle)) σ] i = 0 := by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul, one_smul,
      add_comm]
    exact hode
  exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![1, 1] hcomb 0)

end ArbitraryParameterFrameAndCurvature

section ConstantWronskianAndBridges

/-- If `affineWronskian planarDetForm x t = c`, then
$x'(\sigma) = (\mathrm{signedCbrt}\,c)^{-1} \dot{x}(t)$. -/
theorem affineParamTangent_of_const_wronskian {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ}
    (hW : affineWronskian planarDetForm x t = c) :
    affineParamTangent x t = (Real.signedCbrt c)⁻¹ • deriv x t := by
  rw [affineParamTangent_apply, signedAffineSpeed_apply, hW]

/-- If $x$ is $C^3$ at $t$ and has constant nonzero planar affine Wronskian $c$ near $t$, then
$x''(\sigma) = (\mathrm{signedCbrt}\,c)^{-2} \ddot{x}(t)$. -/
theorem affineParamNormal_of_const_wronskian {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hW : ∀ᶠ s in 𝓝 t, affineWronskian planarDetForm x s = c)
    (hc : c ≠ 0) : affineParamNormal x t = (Real.signedCbrt c ^ 2)⁻¹ • deriv (deriv x) t := by
  have hWt : affineWronskian planarDetForm x t = c := hW.self_of_nhds
  have hσ_ev : signedAffineSpeed x =ᶠ[𝓝 t] fun _ ↦ Real.signedCbrt c :=
    hW.mono fun s hs ↦ by rw [signedAffineSpeed_apply, hs]
  rw [affineParamNormal_eq_jets hx (hWt ▸ hc), hσ_ev.deriv_eq.trans (deriv_const t _), zero_div,
    zero_smul, sub_zero, signedAffineSpeed_apply, hWt]

/-- If $x$ is $C^3$ at $t$ and has constant nonzero planar affine Wronskian $c$ near $t$, then
$x'''(\sigma) = (\mathrm{signedCbrt}\,c)^{-3} \dddot{x}(t)$. -/
theorem affineParamThirdDeriv_of_const_wronskian_signedCbrt
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hW : ∀ᶠ s in 𝓝 t, affineWronskian planarDetForm x s = c)
    (hc : c ≠ 0) :
    affineParamThirdDeriv x t = (Real.signedCbrt c ^ 3)⁻¹ • deriv (deriv (deriv x)) t := by
  have hN_ev : affineParamNormal x =ᶠ[𝓝 t]
      fun s ↦ (Real.signedCbrt c ^ 2)⁻¹ • deriv (deriv x) s := by
    filter_upwards [hx.eventually (by simp), hW.eventually_nhds] with s hxs hWs
    exact affineParamNormal_of_const_wronskian hxs hWs hc
  have hd2 : HasDerivAt (deriv (deriv x)) (deriv (deriv (deriv x)) t) t :=
    (((hx.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  rw [affineParamThirdDeriv_apply, signedAffineSpeed_apply, hW.self_of_nhds,
    ((hd2.const_smul (Real.signedCbrt c ^ 2)⁻¹).congr_of_eventuallyEq hN_ev).deriv, smul_smul,
    ← mul_inv, ← pow_succ']

/-- If $x$ is $C^3$ at $t$ and has constant nonzero planar affine Wronskian $c$ near $t$, then
$x'''(\sigma) = c^{-1} \dddot{x}(t)$. -/
theorem affineParamThirdDeriv_of_const_wronskian {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hW : ∀ᶠ s in 𝓝 t, affineWronskian planarDetForm x s = c)
    (hc : c ≠ 0) : affineParamThirdDeriv x t = c⁻¹ • deriv (deriv (deriv x)) t := by
  rw [affineParamThirdDeriv_of_const_wronskian_signedCbrt hx hW hc, Real.signedCbrt_pow_three]

/-- **Constant-Wronskian affine curvature formula**: if $x$ is $C^3$ at $t$ and has constant
nonzero planar affine Wronskian $c$ near $t$, then
$\kappa_a(t) = [\ddot{x}(t), \dddot{x}(t)] / (\mathrm{signedCbrt}\,c)^5$. -/
theorem affineParamCurvature_of_const_wronskian {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hW : ∀ᶠ s in 𝓝 t, affineWronskian planarDetForm x s = c)
    (hc : c ≠ 0) : affineParamCurvature x t =
      planarDetForm ![deriv (deriv x) t, deriv (deriv (deriv x)) t] / Real.signedCbrt c ^ 5 := by
  rw [affineParamCurvature_apply, affineParamNormal_of_const_wronskian hx hW hc,
    affineParamThirdDeriv_of_const_wronskian_signedCbrt hx hW hc]
  have hlin := alternatingTwoForm_linear_comb planarDetForm (Real.signedCbrt c ^ 2)⁻¹ 0 0
    (Real.signedCbrt c ^ 3)⁻¹ (deriv (deriv x) t) (deriv (deriv (deriv x)) t)
  simp only [zero_smul, add_zero, zero_add, mul_zero, sub_zero] at hlin
  rw [hlin, ← mul_inv, show Real.signedCbrt c ^ 2 * Real.signedCbrt c ^ 3 = Real.signedCbrt c ^ 5
    by ring, div_eq_inv_mul]

/-- Along any curve with unit planar affine Wronskian near $t$, `affineParamTangent` agrees with
`equiaffineTangent` at $t$. -/
theorem affineParamTangent_eq_equiaffineTangent {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hW : ∀ᶠ s in 𝓝 t, affineWronskian planarDetForm x s = 1) :
    affineParamTangent x t = equiaffineTangent x t := by
  rw [affineParamTangent_of_const_wronskian hW.self_of_nhds, Real.signedCbrt_one, inv_one, one_smul,
    equiaffineTangent_apply]

/-- Along any $C^3$ curve with unit planar affine Wronskian near $t$, `affineParamNormal` agrees
with `equiaffineNormal` at $t$. -/
theorem affineParamNormal_eq_equiaffineNormal {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hW : ∀ᶠ s in 𝓝 t, affineWronskian planarDetForm x s = 1) :
    affineParamNormal x t = equiaffineNormal x t := by
  rw [affineParamNormal_of_const_wronskian hx hW one_ne_zero, Real.signedCbrt_one, one_pow, inv_one,
    one_smul, equiaffineNormal_apply]

/-- Along any $C^3$ curve with unit planar affine Wronskian near $t$, `affineParamThirdDeriv x t`
equals `deriv (deriv (deriv x)) t`. -/
theorem affineParamThirdDeriv_of_wronskian_eq_one {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hW : ∀ᶠ s in 𝓝 t, affineWronskian planarDetForm x s = 1) :
    affineParamThirdDeriv x t = deriv (deriv (deriv x)) t := by
  rw [affineParamThirdDeriv_of_const_wronskian hx hW one_ne_zero, inv_one, one_smul]

/-- Along any $C^3$ curve with unit planar affine Wronskian near $t$, `affineParamCurvature x t`
agrees with `equiaffineCurvature planarDetForm x t`. -/
theorem affineParamCurvature_eq_equiaffineCurvature {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hW : ∀ᶠ s in 𝓝 t, affineWronskian planarDetForm x s = 1) :
    affineParamCurvature x t = equiaffineCurvature planarDetForm x t := by
  rw [affineParamCurvature_of_const_wronskian hx hW one_ne_zero, Real.signedCbrt_one, one_pow,
    div_one, equiaffineCurvature_apply]

end ConstantWronskianAndBridges

section ReparametrizationAndEquiaffineInvariance

/-- **Reparameterization covariance of signed affine speed**:
$\dot{\sigma}(x \circ \varphi)(u) = \varphi'(u)\,\dot{\sigma}(x)(\varphi(u))$ for $C^2$ maps. -/
theorem signedAffineSpeed_comp {x : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {u : ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hx : ContDiffAt ℝ 2 x (φ u)) :
    signedAffineSpeed (x ∘ φ) u = deriv φ u * signedAffineSpeed x (φ u) := by
  rw [signedAffineSpeed_apply, signedAffineSpeed_apply, affineWronskian_comp planarDetForm hφ hx,
    Real.signedCbrt_mul, Real.signedCbrt_cube]

/-- **Positive reparameterization invariance of `affineParamTangent`**. -/
theorem affineParamTangent_comp {x : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {u : ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hφ' : 0 < deriv φ u) (hx : ContDiffAt ℝ 2 x (φ u)) :
    affineParamTangent (x ∘ φ) u = affineParamTangent x (φ u) := by
  have hdφ := ((hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
    one_ne_zero).hasDerivAt
  have hdx := ((hx.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
    one_ne_zero).hasDerivAt
  rw [affineParamTangent_apply, affineParamTangent_apply, signedAffineSpeed_comp hφ hx,
    (hdx.scomp u hdφ).deriv, inv_mul_smul_cancel hφ'.ne']

/-- **Positive reparameterization invariance of `affineParamNormal`**. -/
theorem affineParamNormal_comp {x : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {u : ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hφ' : 0 < deriv φ u) (hx : ContDiffAt ℝ 3 x (φ u))
    (hW : affineWronskian planarDetForm x (φ u) ≠ 0) :
    affineParamNormal (x ∘ φ) u = affineParamNormal x (φ u) := by
  have hdφ_cont := (hφ.derivWithin (m := 1) (by norm_num)).continuousAt
  have hT_ev : affineParamTangent (x ∘ φ) =ᶠ[𝓝 u] (affineParamTangent x) ∘ φ := by
    filter_upwards [hφ.eventually (by simp), hdφ_cont.eventually (Ioi_mem_nhds hφ'),
      hφ.continuousAt.eventually (hx.eventually (by simp))] with v hφv hφ'v hxv
    exact affineParamTangent_comp hφv hφ'v (hxv.of_le (by norm_num))
  have hdφ := ((hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
    one_ne_zero).hasDerivAt
  have hx1 : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 2) x (φ u) := hx.of_le (by norm_num)
  have hdT := ((contDiffAt_affineParamTangent hx1 hW).differentiableAt one_ne_zero).hasDerivAt
  rw [affineParamNormal_apply, affineParamNormal_apply,
    signedAffineSpeed_comp hφ (hx.of_le (by norm_num)),
    ((hdT.scomp u hdφ).congr_of_eventuallyEq hT_ev).deriv, inv_mul_smul_cancel hφ'.ne']

/-- **Positive reparameterization invariance of `affineParamThirdDeriv`**.
-/
theorem affineParamThirdDeriv_comp {x : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {u : ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hφ' : 0 < deriv φ u) (hx : ContDiffAt ℝ 4 x (φ u))
    (hW : affineWronskian planarDetForm x (φ u) ≠ 0) :
    affineParamThirdDeriv (x ∘ φ) u = affineParamThirdDeriv x (φ u) := by
  have hdφ_cont := (hφ.derivWithin (m := 1) (by norm_num)).continuousAt
  have hW_cont := (contDiffAt_affineWronskian (n := 0) (hx.of_le (by norm_num))).continuousAt
  have hN_ev : affineParamNormal (x ∘ φ) =ᶠ[𝓝 u] (affineParamNormal x) ∘ φ := by
    filter_upwards [hφ.eventually (by simp), hdφ_cont.eventually (Ioi_mem_nhds hφ'),
      hφ.continuousAt.eventually (hx.eventually (by simp)),
      hφ.continuousAt.eventually (hW_cont.eventually_ne hW)] with v hφv hφ'v hxv hWv
    exact affineParamNormal_comp hφv hφ'v (hxv.of_le (by norm_num)) hWv
  have hdφ := ((hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
    one_ne_zero).hasDerivAt
  have hx1 : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 3) x (φ u) := hx.of_le (by norm_num)
  have hdN := ((contDiffAt_affineParamNormal hx1 hW).differentiableAt one_ne_zero).hasDerivAt
  rw [affineParamThirdDeriv_apply, affineParamThirdDeriv_apply,
    signedAffineSpeed_comp hφ (hx.of_le (by norm_num)),
    ((hdN.scomp u hdφ).congr_of_eventuallyEq hN_ev).deriv, inv_mul_smul_cancel hφ'.ne']

/-- **Positive reparameterization invariance of `affineParamCurvature`**.
-/
theorem affineParamCurvature_comp {x : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {u : ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hφ' : 0 < deriv φ u) (hx : ContDiffAt ℝ 4 x (φ u))
    (hW : affineWronskian planarDetForm x (φ u) ≠ 0) :
    affineParamCurvature (x ∘ φ) u = affineParamCurvature x (φ u) := by
  rw [affineParamCurvature_apply, affineParamCurvature_apply,
    affineParamNormal_comp hφ hφ' (hx.of_le (by norm_num)) hW,
    affineParamThirdDeriv_comp hφ hφ' hx hW]

/-- **Unimodular affine invariance of `signedAffineSpeed`**. -/
theorem signedAffineSpeed_affineMap_comp_of_det_eq_one
    {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hdet : LinearMap.det A.linear = 1) {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) : signedAffineSpeed (A ∘ x) t = signedAffineSpeed x t := by
  rw [signedAffineSpeed_apply, signedAffineSpeed_apply,
    affineWronskian_affineMap_comp_of_det_eq_one finrank_plane planarDetForm hdet hx]

/-- **Unimodular affine equivariance of `affineParamTangent`**. -/
theorem affineParamTangent_affineMap_comp_of_det_eq_one
    {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hdet : LinearMap.det A.linear = 1) {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) :
    affineParamTangent (A ∘ x) t = A.linear (affineParamTangent x t) := by
  have hd := deriv_affineMap_comp A
    ((hx.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero)
  rw [affineParamTangent_apply, affineParamTangent_apply,
    signedAffineSpeed_affineMap_comp_of_det_eq_one hdet hx, hd, map_smul]

/-- **Unimodular affine equivariance of `affineParamNormal`**. -/
theorem affineParamNormal_affineMap_comp_of_det_eq_one
    {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hdet : LinearMap.det A.linear = 1) {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hW : affineWronskian planarDetForm x t ≠ 0) :
    affineParamNormal (A ∘ x) t = A.linear (affineParamNormal x t) := by
  have hT_ev : affineParamTangent (A ∘ x) =ᶠ[𝓝 t]
      fun s ↦ A.linear.toContinuousLinearMap (affineParamTangent x s) := by
    filter_upwards [hx.eventually (by simp)] with s hxs
    exact affineParamTangent_affineMap_comp_of_det_eq_one hdet (hxs.of_le (by norm_num))
  have hx1 : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 2) x t := hx.of_le (by norm_num)
  have hdT := ((contDiffAt_affineParamTangent hx1 hW).differentiableAt one_ne_zero).hasDerivAt
  rw [affineParamNormal_apply, affineParamNormal_apply,
    signedAffineSpeed_affineMap_comp_of_det_eq_one hdet (hx.of_le (by norm_num)),
    ((A.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdT).congr_of_eventuallyEq
      hT_ev).deriv, LinearMap.coe_toContinuousLinearMap', map_smul]

/-- **Unimodular affine equivariance of `affineParamThirdDeriv`**. -/
theorem affineParamThirdDeriv_affineMap_comp_of_det_eq_one
    {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hdet : LinearMap.det A.linear = 1) {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 4 x t) (hW : affineWronskian planarDetForm x t ≠ 0) :
    affineParamThirdDeriv (A ∘ x) t = A.linear (affineParamThirdDeriv x t) := by
  have hW_cont := (contDiffAt_affineWronskian (n := 0) (hx.of_le (by norm_num))).continuousAt
  have hN_ev : affineParamNormal (A ∘ x) =ᶠ[𝓝 t]
      fun s ↦ A.linear.toContinuousLinearMap (affineParamNormal x s) := by
    filter_upwards [hx.eventually (by simp), hW_cont.eventually_ne hW] with s hxs hWs
    exact affineParamNormal_affineMap_comp_of_det_eq_one hdet (hxs.of_le (by norm_num)) hWs
  have hx1 : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 3) x t := hx.of_le (by norm_num)
  have hdN := ((contDiffAt_affineParamNormal hx1 hW).differentiableAt one_ne_zero).hasDerivAt
  rw [affineParamThirdDeriv_apply, affineParamThirdDeriv_apply,
    signedAffineSpeed_affineMap_comp_of_det_eq_one hdet (hx.of_le (by norm_num)),
    ((A.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdN).congr_of_eventuallyEq
      hN_ev).deriv, LinearMap.coe_toContinuousLinearMap', map_smul]

/-- **Unimodular affine invariance of `affineParamCurvature`**: for any
planar affine map $A$
with $\det A_{\mathrm{lin}} = 1$ and $C^4$ non-inflectional curve $x$ at $t$,
$\kappa_a(A \circ x)(t) = \kappa_a(x)(t)$. -/
theorem affineParamCurvature_affineMap_comp_of_det_eq_one
    {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hdet : LinearMap.det A.linear = 1) {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ContDiffAt ℝ 4 x t) (hW : affineWronskian planarDetForm x t ≠ 0) :
    affineParamCurvature (A ∘ x) t = affineParamCurvature x t := by
  rw [affineParamCurvature_apply, affineParamCurvature_apply,
    affineParamNormal_affineMap_comp_of_det_eq_one hdet (hx.of_le (by norm_num)) hW,
    affineParamThirdDeriv_affineMap_comp_of_det_eq_one hdet hx hW,
    alternatingTwoForm_comp_linearMap finrank_plane planarDetForm A.linear, hdet, one_mul]

end ReparametrizationAndEquiaffineInvariance

section ConicSectionSignTrichotomy

private lemma hasDerivAt_affine_comb {f₁ f₂ : ℝ → ℝ} {a₁ a₂ t : ℝ} (hf₁ : HasDerivAt f₁ a₁ t)
    (hf₂ : HasDerivAt f₂ a₂ t) (c₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ c₀ + f₁ s • u₁ + f₂ s • u₂) (a₁ • u₁ + a₂ • u₂) t := by
  have h : HasDerivAt (fun s ↦ c₀ + f₁ s • u₁ + f₂ s • u₂) (0 + a₁ • u₁ + a₂ • u₂) t :=
    ((hasDerivAt_const t c₀).add (hf₁.smul_const u₁)).add (hf₂.smul_const u₂)
  simpa only [zero_add] using h

private lemma parabola_jets (p₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 3 (fun t : ℝ ↦ p₀ + t • u₁ + (t ^ 2 / 2) • u₂) ∧
      (∀ t : ℝ, deriv (fun s : ℝ ↦ p₀ + s • u₁ + (s ^ 2 / 2) • u₂) t = u₁ + t • u₂) ∧
      (∀ t : ℝ, deriv (deriv (fun s : ℝ ↦ p₀ + s • u₁ + (s ^ 2 / 2) • u₂)) t = u₂) ∧
      (∀ t : ℝ, deriv (deriv (deriv (fun s : ℝ ↦ p₀ + s • u₁ + (s ^ 2 / 2) • u₂))) t = 0) := by
  have hcd : ContDiff ℝ 3 (fun t : ℝ ↦ p₀ + t • u₁ + (t ^ 2 / 2) • u₂) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      (((contDiff_id.pow 2).div_const 2).smul contDiff_const)
  have hd1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ p₀ + s • u₁ + (s ^ 2 / 2) • u₂) t = u₁ + t • u₂ :=
    fun t ↦ by
      have hq := ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring : 2 * t ^ (2 - 1) / 2 = t)
      simpa only [one_smul] using (hasDerivAt_affine_comb (hasDerivAt_id' t) hq p₀ u₁ u₂).deriv
  have hd2 : ∀ t : ℝ, deriv (deriv (fun s : ℝ ↦ p₀ + s • u₁ + (s ^ 2 / 2) • u₂)) t = u₂ :=
    fun t ↦ by
      rw [funext hd1]
      have h : HasDerivAt (fun s : ℝ ↦ u₁ + s • u₂) (0 + (1 : ℝ) • u₂) t :=
        (hasDerivAt_const t u₁).add ((hasDerivAt_id' t).smul_const u₂)
      simpa only [zero_add, one_smul] using h.deriv
  exact ⟨hcd, hd1, hd2, fun t ↦ by rw [funext hd2, deriv_const]⟩

/-- Planar affine Wronskian of $x(t) = p_0 + t u_1 + \frac{1}{2} t^2 u_2$:
$W(t) = \det_{\mathbb{R}^2}(u_1, u_2)$. -/
theorem affineWronskian_parabola (p₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    affineWronskian planarDetForm (fun s ↦ p₀ + s • u₁ + (s ^ 2 / 2) • u₂) t =
      planarDetForm ![u₁, u₂] := by
  obtain ⟨-, hd1, hd2, -⟩ := parabola_jets p₀ u₁ u₂
  rw [affineWronskian_apply, hd1 t, hd2 t]
  simpa using alternatingTwoForm_linear_comb planarDetForm 1 t 0 1 u₁ u₂

/-- **Parabola affine curvature ($\kappa_a = 0$)**: every nonsingular planar parabola
$x(t) = p_0 + t u_1 + \frac{1}{2} t^2 u_2$ with $\det_{\mathbb{R}^2}(u_1, u_2) \neq 0$ has
identically vanishing affine curvature. -/
theorem affineParamCurvature_parabola {p₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu : planarDetForm ![u₁, u₂] ≠ 0) (t : ℝ) :
    affineParamCurvature (fun s ↦ p₀ + s • u₁ + (s ^ 2 / 2) • u₂) t = 0 := by
  obtain ⟨hcd, -, hd2, hd3⟩ := parabola_jets p₀ u₁ u₂
  rw [affineParamCurvature_of_const_wronskian hcd.contDiffAt
    (Filter.Eventually.of_forall (affineWronskian_parabola p₀ u₁ u₂)) hu, hd2 t, hd3 t]
  simp

private lemma central_conic_wronskian_and_curvature {f₁ f₂ : ℝ → ℝ} {ε ω θ₀ : ℝ}
    (hε : ε ^ 2 = 1) (hf₁_cd : ContDiff ℝ 3 f₁) (hf₂_cd : ContDiff ℝ 3 f₂)
    (hf₁' : ∀ s, HasDerivAt f₁ (ε * f₂ s) s) (hf₂' : ∀ s, HasDerivAt f₂ (f₁ s) s)
    (hunit : ∀ s, f₁ s ^ 2 - ε * f₂ s ^ 2 = 1) (c₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    (∀ t, affineWronskian planarDetForm
        (fun s ↦ c₀ + f₁ (ω * s + θ₀) • u₁ + f₂ (ω * s + θ₀) • u₂) t =
      -ε * (ω ^ 3 * planarDetForm ![u₁, u₂])) ∧
    (ω ≠ 0 → planarDetForm ![u₁, u₂] ≠ 0 → ∀ t,
      affineParamCurvature (fun s ↦ c₀ + f₁ (ω * s + θ₀) • u₁ + f₂ (ω * s + θ₀) • u₂) t =
        -ε * (Real.signedCbrt (planarDetForm ![u₁, u₂]) ^ 2)⁻¹) := by
  let θ : ℝ → ℝ := fun s ↦ ω * s + θ₀
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ c₀ + f₁ (θ s) • u₁ + f₂ (θ s) • u₂
  have hθ : ∀ s, HasDerivAt θ ω s := fun s ↦ by
    have h : HasDerivAt (fun r ↦ ω * r + θ₀) (ω * 1 + 0) s :=
      ((hasDerivAt_id' s).const_mul ω).add (hasDerivAt_const s θ₀)
    exact h.congr_deriv (by ring)
  have hθ_cd : ContDiff ℝ 3 θ := (contDiff_const.mul contDiff_id).add contDiff_const
  have hx_cd : ContDiff ℝ 3 x :=
    (contDiff_const.add ((hf₁_cd.comp hθ_cd).smul contDiff_const)).add
      ((hf₂_cd.comp hθ_cd).smul contDiff_const)
  have hg₁ : ∀ s, HasDerivAt (fun r ↦ f₁ (θ r)) (ε * ω * f₂ (θ s)) s := fun s ↦
    ((hf₁' (θ s)).comp s (hθ s)).congr_deriv (by ring)
  have hg₂ : ∀ s, HasDerivAt (fun r ↦ f₂ (θ r)) (ω * f₁ (θ s)) s := fun s ↦
    ((hf₂' (θ s)).comp s (hθ s)).congr_deriv (by ring)
  have hd1 : ∀ t, deriv x t = (ε * ω * f₂ (θ t)) • u₁ + (ω * f₁ (θ t)) • u₂ := fun t ↦
    (hasDerivAt_affine_comb (hg₁ t) (hg₂ t) c₀ u₁ u₂).deriv
  have hd2 : ∀ t, deriv (deriv x) t =
      (ε * ω ^ 2 * f₁ (θ t)) • u₁ + (ε * ω ^ 2 * f₂ (θ t)) • u₂ := fun t ↦ by
    rw [funext hd1]
    have ha := ((hg₂ t).const_mul (ε * ω)).congr_deriv (by ring : ε * ω * (ω * f₁ (θ t)) =
      ε * ω ^ 2 * f₁ (θ t))
    have hb := ((hg₁ t).const_mul ω).congr_deriv (by ring : ω * (ε * ω * f₂ (θ t)) =
      ε * ω ^ 2 * f₂ (θ t))
    have h : HasDerivAt (fun r ↦ (ε * ω * f₂ (θ r)) • u₁ + (ω * f₁ (θ r)) • u₂)
        ((ε * ω ^ 2 * f₁ (θ t)) • u₁ + (ε * ω ^ 2 * f₂ (θ t)) • u₂) t :=
      (ha.smul_const u₁).add (hb.smul_const u₂)
    exact h.deriv
  have hd3 : ∀ t, deriv (deriv (deriv x)) t =
      (ω ^ 3 * f₂ (θ t)) • u₁ + (ε * ω ^ 3 * f₁ (θ t)) • u₂ := fun t ↦ by
    rw [funext hd2]
    have ha : HasDerivAt (fun r ↦ ε * ω ^ 2 * f₁ (θ r)) (ω ^ 3 * f₂ (θ t)) t :=
      ((hg₁ t).const_mul (ε * ω ^ 2)).congr_deriv (by linear_combination ω ^ 3 * f₂ (θ t) * hε)
    have hb := ((hg₂ t).const_mul (ε * ω ^ 2)).congr_deriv (by ring : ε * ω ^ 2 * (ω * f₁ (θ t)) =
      ε * ω ^ 3 * f₁ (θ t))
    have h : HasDerivAt (fun r ↦ (ε * ω ^ 2 * f₁ (θ r)) • u₁ + (ε * ω ^ 2 * f₂ (θ r)) • u₂)
        ((ω ^ 3 * f₂ (θ t)) • u₁ + (ε * ω ^ 3 * f₁ (θ t)) • u₂) t :=
      (ha.smul_const u₁).add (hb.smul_const u₂)
    exact h.deriv
  have hW : ∀ t, affineWronskian planarDetForm x t =
      -ε * (ω ^ 3 * planarDetForm ![u₁, u₂]) := fun t ↦ by
    rw [affineWronskian_apply, hd1 t, hd2 t, alternatingTwoForm_linear_comb]
    have hdet : ε * ω * f₂ (θ t) * (ε * ω ^ 2 * f₂ (θ t)) -
        ω * f₁ (θ t) * (ε * ω ^ 2 * f₁ (θ t)) = -ε * ω ^ 3 := by
      linear_combination -ε * ω ^ 3 * hunit (θ t)
    rw [hdet]; ring
  refine ⟨hW, fun hω hu t ↦ ?_⟩
  have hε_ne : ε ≠ 0 := fun h0 ↦ by rw [h0] at hε; norm_num at hε
  have hc_ne : -ε * (ω ^ 3 * planarDetForm ![u₁, u₂]) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hε_ne) (mul_ne_zero (pow_ne_zero 3 hω) hu)
  rw [affineParamCurvature_of_const_wronskian hx_cd.contDiffAt (Filter.Eventually.of_forall hW)
    hc_ne, hd2 t, hd3 t, alternatingTwoForm_linear_comb]
  have hnum : ε * ω ^ 2 * f₁ (θ t) * (ε * ω ^ 3 * f₁ (θ t)) -
      ε * ω ^ 2 * f₂ (θ t) * (ω ^ 3 * f₂ (θ t)) = ω ^ 5 := by
    linear_combination ω ^ 5 * f₁ (θ t) ^ 2 * hε + ω ^ 5 * hunit (θ t)
  set s := Real.signedCbrt (planarDetForm ![u₁, u₂])
  have hs_ne : s ≠ 0 := Real.signedCbrt_eq_zero_iff.not.mpr hu
  have hs3 : planarDetForm ![u₁, u₂] = s ^ 3 := (Real.signedCbrt_pow_three _).symm
  have hcbrt : Real.signedCbrt (-ε * (ω ^ 3 * planarDetForm ![u₁, u₂])) = -ε * ω * s := by
    have hcube : -ε * (ω ^ 3 * planarDetForm ![u₁, u₂]) = (-ε * ω * s) ^ 3 := by
      rw [hs3]; linear_combination ε * ω ^ 3 * s ^ 3 * hε
    rw [hcube, Real.signedCbrt_cube]
  have hden : (-ε * ω * s) ^ 5 = -ε * (ω ^ 5 * s ^ 5) := by
    linear_combination -ε * (1 + ε ^ 2) * ω ^ 5 * s ^ 5 * hε
  rw [hnum, hcbrt, hs3, hden]
  have hω5 : ω ^ 5 ≠ 0 := pow_ne_zero 5 hω
  field_simp [hε_ne, hω5, hs_ne]; linear_combination hε

/-- Planar affine Wronskian of an arbitrary-parameter ellipse
$x(t) = c_0 + \cos(\omega t + \theta_0)\,u_1 + \sin(\omega t + \theta_0)\,u_2$. -/
theorem affineWronskian_ellipse (c₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) (ω θ₀ t : ℝ) :
    affineWronskian planarDetForm
        (fun s ↦ c₀ + Real.cos (ω * s + θ₀) • u₁ + Real.sin (ω * s + θ₀) • u₂) t =
      ω ^ 3 * planarDetForm ![u₁, u₂] := by
  simpa using (central_conic_wronskian_and_curvature (f₁ := Real.cos) (f₂ := Real.sin) (ε := -1)
    (ω := ω) (θ₀ := θ₀) (by norm_num) Real.contDiff_cos Real.contDiff_sin
    (fun s ↦ (Real.hasDerivAt_cos s).congr_deriv (by ring)) Real.hasDerivAt_sin
    (fun s ↦ by simp [sub_neg_eq_add]) c₀ u₁ u₂).1 t

/-- **Ellipse affine curvature**: every nonsingular planar ellipse with $\omega \neq 0$ and
$\det_{\mathbb{R}^2}(u_1, u_2) \neq 0$ has constant affine curvature
$\kappa_a(t) = (\mathrm{signedCbrt}(\det_{\mathbb{R}^2}(u_1, u_2))^2)^{-1}$. -/
theorem affineParamCurvature_ellipse {c₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)} {ω θ₀ : ℝ}
    (hω : ω ≠ 0) (hu : planarDetForm ![u₁, u₂] ≠ 0) (t : ℝ) :
    affineParamCurvature
        (fun s ↦ c₀ + Real.cos (ω * s + θ₀) • u₁ + Real.sin (ω * s + θ₀) • u₂) t =
      (Real.signedCbrt (planarDetForm ![u₁, u₂]) ^ 2)⁻¹ := by
  simpa using (central_conic_wronskian_and_curvature (f₁ := Real.cos) (f₂ := Real.sin) (ε := -1)
    (ω := ω) (θ₀ := θ₀) (by norm_num) Real.contDiff_cos Real.contDiff_sin
    (fun s ↦ (Real.hasDerivAt_cos s).congr_deriv (by ring)) Real.hasDerivAt_sin
    (fun s ↦ by simp [sub_neg_eq_add]) c₀ u₁ u₂).2 hω hu t

/-- **Ellipse affine curvature positivity ($\kappa_a > 0$)**: every nonsingular planar ellipse
with $\omega \neq 0$ and $\det_{\mathbb{R}^2}(u_1, u_2) \neq 0$ has strictly positive curvature. -/
theorem affineParamCurvature_ellipse_pos {c₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)} {ω θ₀ : ℝ}
    (hω : ω ≠ 0) (hu : planarDetForm ![u₁, u₂] ≠ 0) (t : ℝ) :
    0 < affineParamCurvature
      (fun s ↦ c₀ + Real.cos (ω * s + θ₀) • u₁ + Real.sin (ω * s + θ₀) • u₂) t := by
  rw [affineParamCurvature_ellipse hω hu t]
  exact inv_pos.mpr (sq_pos_of_ne_zero (Real.signedCbrt_eq_zero_iff.not.mpr hu))

/-- Planar affine Wronskian of an arbitrary-parameter hyperbola branch
$x(t) = c_0 + \cosh(\omega t + \theta_0)\,u_1 + \sinh(\omega t + \theta_0)\,u_2$. -/
theorem affineWronskian_hyperbola (c₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) (ω θ₀ t : ℝ) :
    affineWronskian planarDetForm
        (fun s ↦ c₀ + Real.cosh (ω * s + θ₀) • u₁ + Real.sinh (ω * s + θ₀) • u₂) t =
      -(ω ^ 3 * planarDetForm ![u₁, u₂]) := by
  simpa using (central_conic_wronskian_and_curvature (f₁ := Real.cosh) (f₂ := Real.sinh) (ε := 1)
    (ω := ω) (θ₀ := θ₀) (by norm_num) Real.contDiff_cosh Real.contDiff_sinh
    (fun s ↦ (Real.hasDerivAt_cosh s).congr_deriv (by ring)) Real.hasDerivAt_sinh
    (fun s ↦ by simp) c₀ u₁ u₂).1 t

/-- **Hyperbola affine curvature**: every nonsingular planar hyperbola branch with $\omega \neq 0$
and $\det_{\mathbb{R}^2}(u_1, u_2) \neq 0$ has constant affine curvature
$\kappa_a(t) = -(\mathrm{signedCbrt}(\det_{\mathbb{R}^2}(u_1, u_2))^2)^{-1}$. -/
theorem affineParamCurvature_hyperbola {c₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)} {ω θ₀ : ℝ}
    (hω : ω ≠ 0) (hu : planarDetForm ![u₁, u₂] ≠ 0) (t : ℝ) :
    affineParamCurvature
        (fun s ↦ c₀ + Real.cosh (ω * s + θ₀) • u₁ + Real.sinh (ω * s + θ₀) • u₂) t =
      -(Real.signedCbrt (planarDetForm ![u₁, u₂]) ^ 2)⁻¹ := by
  simpa using (central_conic_wronskian_and_curvature (f₁ := Real.cosh) (f₂ := Real.sinh) (ε := 1)
    (ω := ω) (θ₀ := θ₀) (by norm_num) Real.contDiff_cosh Real.contDiff_sinh
    (fun s ↦ (Real.hasDerivAt_cosh s).congr_deriv (by ring)) Real.hasDerivAt_sinh
    (fun s ↦ by simp) c₀ u₁ u₂).2 hω hu t

/-- **Hyperbola affine curvature negativity ($\kappa_a < 0$)**: every nonsingular planar hyperbola
branch with $\omega \neq 0$ and $\det_{\mathbb{R}^2}(u_1, u_2) \neq 0$ has negative curvature. -/
theorem affineParamCurvature_hyperbola_neg {c₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)} {ω θ₀ : ℝ}
    (hω : ω ≠ 0) (hu : planarDetForm ![u₁, u₂] ≠ 0) (t : ℝ) :
    affineParamCurvature
      (fun s ↦ c₀ + Real.cosh (ω * s + θ₀) • u₁ + Real.sinh (ω * s + θ₀) • u₂) t < 0 := by
  rw [affineParamCurvature_hyperbola hω hu t]
  exact neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_ne_zero (Real.signedCbrt_eq_zero_iff.not.mpr hu)))

end ConicSectionSignTrichotomy

end Papers.arxiv_2310_12299
