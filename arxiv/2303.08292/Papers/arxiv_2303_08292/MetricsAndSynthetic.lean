module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Breckling, Malena I. Español, Victoria
   Uribe, Chrisitan Bobmara, Jordan Pillow, Brandon Baldonado, "Box-Constrained $L_1/L_2$
   Minimization in Single-View Tomographic Reconstruction", arXiv:2303.08292,
   https://arxiv.org/abs/2303.08292v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08292.AbelTransform

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 3D Ray-Axis Distance, Synthetic Targets, and Reconstruction Quality Metrics

Formalizes Sections 1, 2.1, 3.1, and 3.2 of Breckling et al. (`arXiv:2303.08292v1`): 3D
photon-ray axis distance, Section 3.1 synthetic targets and Abel transforms, `\eqref{eqn:trueu}`
discrepancy witnesses, and RMSE/SSIM/CNR quality metrics.

## Main declarations

- **Axis distance**: `ConeBeamGeometry.axisDist`, `ConeBeamGeometry.axisDistMinParam`,
  `ConeBeamGeometry.axisDist_sq_le_ray_radial_sq`,
  `ConeBeamGeometry.axisDistMinParam_mem_Icc`,
  `ConeBeamGeometry.axisDist_sq_eq_ray_radial_sq_minParam`,
  `ConeBeamGeometry.axisDistMinParam_zero_eq_inv_magnification`.
- **Synthetic targets & Abel transforms**: `syntheticAlpha`, `syntheticNu`, `syntheticAbsNu`,
  `syntheticSphereProfile`, `rectAnnulusTarget`, `syntheticTarget`,
  `abelTransform_rectAnnulusTarget`, `abelTransform_syntheticSphereProfile`,
  `abelTransform_syntheticTarget`, `syntheticGridX`, `syntheticGridY`,
  `syntheticAlpha_card_lt_twelve`, `syntheticNu_neg_witness`, `sphereCrossRadius_neg_lt_zero`,
  `abelKernel₁_sphereCrossRadius_eq_zero_of_neg`.
- **Quality metrics**: `rmse`, `sampleMean`, `sampleVar`, `sampleCov`, `sampleStd`, `ssimBlock`,
  `ssim`, `cnr`, `sealabThreshPartition`, `cnrOn`, `exists_metrics_and_axisDist_witness`.

## Source correspondence

From `ex_article.tex`:
- `\label{eqn::integral_eqn}`, `\label{eqn::line_seg}` (lines 70–73, 145–148): `axisDist`,
  `axisDistMinParam`, `axisDist_nonneg`, `axisDist_neg_fst`, `axisDist_eq_zero_iff`,
  `axisDist_le_abs_zSource`, `axisDist_sq_le_ray_radial_sq`, `axisDistMinParam_mem_Icc`,
  `axisDist_sq_eq_ray_radial_sq_minParam`, `axisDist_zero_zero`,
  `axisDistMinParam_zero_eq_inv_magnification`.
- Section 3.1, `\label{eqn:trueu}` (lines 227–269): `syntheticAlpha`, `syntheticNu`,
  `syntheticAbsNu`, `syntheticSphereProfile`, `rectAnnulusTarget`, `syntheticTarget`,
  `abelTransform_rectAnnulusTarget`, `abelTransform_syntheticSphereProfile`,
  `abelTransform_syntheticTarget`, `syntheticGridX`, `syntheticGridY`, `syntheticGridX_spacing`,
  `syntheticGridY_spacing`, `syntheticAlpha_card_lt_twelve`, `syntheticNu_neg_witness`,
  `sphereCrossRadius_neg_lt_zero`, `abelKernel₁_sphereCrossRadius_eq_zero_of_neg`.
- Sections 3.1–3.2 (lines 273–277, 313, 315–318): `rmse` (formalized literally as
  `‖u - u'‖ / N`), `sampleMean`, `sampleVar`, `sampleCov`, `sampleStd`, `ssimBlock`, `ssim`, `cnr`,
  `sealabThreshPartition`, `cnrOn`, `exists_metrics_and_axisDist_witness`.

## Formalization Notes

- **Synthetic target `\eqref{eqn:trueu}` (lines 230, 254, 258–259)**: sums up to $i = 12$ against
  $10$-element `syntheticAlpha`/`syntheticNu` (`syntheticAlpha_card_lt_twelve`), and uses negative
  $\nu_1 = -1.25$ (`syntheticNu_neg_witness`) despite $\nu > 0$ (`sphereCrossRadius_neg_lt_zero`,
  `abelKernel₁_sphereCrossRadius_eq_zero_of_neg`).
-/

@[expose] public section

namespace Papers.arxiv_2303_08292

/-! ### 1. 3D Photon-Ray Minimum Distance to the $y$-Axis -/

section AxisDistance

open Set

/-- Minimum Euclidean distance $a(x, y)$ between `g.photonRay x y t` and the $y$-axis. -/
noncomputable def ConeBeamGeometry.axisDist (g : ConeBeamGeometry) (x _y : ℝ) : ℝ :=
  |g.zSource * x| / Real.sqrt (x ^ 2 + (g.zDetector - g.zSource) ^ 2)
/-- Definitional unfolding of `ConeBeamGeometry.axisDist`. -/
lemma ConeBeamGeometry.axisDist_def (g : ConeBeamGeometry) : g.axisDist = fun x _y : ℝ ↦
    |g.zSource * x| / Real.sqrt (x ^ 2 + (g.zDetector - g.zSource) ^ 2) := rfl
@[simp, grind =] lemma ConeBeamGeometry.axisDist_apply (g : ConeBeamGeometry) (x y : ℝ) :
    g.axisDist x y = |g.zSource * x| / Real.sqrt (x ^ 2 + (g.zDetector - g.zSource) ^ 2) := rfl

/-- Ray parameter $t_* \in \mathbb{R}$ minimizing the radial distance to the $y$-axis. -/
noncomputable def ConeBeamGeometry.axisDistMinParam (g : ConeBeamGeometry) (x _y : ℝ) : ℝ :=
  -(g.zSource * (g.zDetector - g.zSource)) / (x ^ 2 + (g.zDetector - g.zSource) ^ 2)
/-- Definitional unfolding of `ConeBeamGeometry.axisDistMinParam`. -/
lemma ConeBeamGeometry.axisDistMinParam_def (g : ConeBeamGeometry) : g.axisDistMinParam =
    fun x _y : ℝ ↦ -(g.zSource * (g.zDetector - g.zSource)) /
      (x ^ 2 + (g.zDetector - g.zSource) ^ 2) := rfl
@[simp, grind =] lemma ConeBeamGeometry.axisDistMinParam_apply (g : ConeBeamGeometry) (x y : ℝ) :
    g.axisDistMinParam x y =
      -(g.zSource * (g.zDetector - g.zSource)) / (x ^ 2 + (g.zDetector - g.zSource) ^ 2) := rfl

private lemma ConeBeamGeometry.ray_denom_pos (g : ConeBeamGeometry) (x : ℝ) :
    0 < x ^ 2 + (g.zDetector - g.zSource) ^ 2 := by
  have hne : g.zDetector - g.zSource ≠ 0 := sub_ne_zero.mpr g.zSource_ne_zDetector.symm
  linarith [sq_nonneg x, sq_pos_iff.mpr hne]
/-- Nonnegativity of `ConeBeamGeometry.axisDist`. -/
theorem ConeBeamGeometry.axisDist_nonneg (g : ConeBeamGeometry) (x y : ℝ) :
    0 ≤ g.axisDist x y := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
/-- Evenness of `ConeBeamGeometry.axisDist` in the detector coordinate $x$. -/
theorem ConeBeamGeometry.axisDist_neg_fst (g : ConeBeamGeometry) (x y : ℝ) :
    g.axisDist (-x) y = g.axisDist x y := by
  simp only [ConeBeamGeometry.axisDist_apply, mul_neg, abs_neg, neg_sq]
/-- `ConeBeamGeometry.axisDist x y = 0` iff $x = 0$. -/
theorem ConeBeamGeometry.axisDist_eq_zero_iff (g : ConeBeamGeometry) (x y : ℝ) :
    g.axisDist x y = 0 ↔ x = 0 := by
  have hden : 0 < Real.sqrt (x ^ 2 + (g.zDetector - g.zSource) ^ 2) :=
    Real.sqrt_pos.mpr (g.ray_denom_pos x)
  rw [ConeBeamGeometry.axisDist_apply, div_eq_zero_iff]
  simp [hden.ne', abs_eq_zero, mul_eq_zero, g.zSource_ne_zero]
/-- Upper bound `g.axisDist x y ≤ |g.zSource|`. -/
theorem ConeBeamGeometry.axisDist_le_abs_zSource (g : ConeBeamGeometry) (x y : ℝ) :
    g.axisDist x y ≤ |g.zSource| := by
  have hle : |x| ≤ Real.sqrt (x ^ 2 + (g.zDetector - g.zSource) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs x]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (g.zDetector - g.zSource)])
  rw [ConeBeamGeometry.axisDist_apply,
    div_le_iff₀ (Real.sqrt_pos.mpr (g.ray_denom_pos x)), abs_mul]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
private lemma ConeBeamGeometry.ray_radial_sq_eq (g : ConeBeamGeometry) (x y t : ℝ) :
    (g.photonRay x y t 0) ^ 2 + (g.photonRay x y t 2) ^ 2 = g.axisDist x y ^ 2 +
      (x ^ 2 + (g.zDetector - g.zSource) ^ 2) * (t - g.axisDistMinParam x y) ^ 2 := by
  have hden : 0 < x ^ 2 + (g.zDetector - g.zSource) ^ 2 := g.ray_denom_pos x
  rw [ConeBeamGeometry.photonRay_apply, ConeBeamGeometry.axisDist_apply,
    ConeBeamGeometry.axisDistMinParam_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val]
  rw [div_pow, sq_abs, Real.sq_sqrt hden.le]; field_simp [hden.ne']; ring
/-- Squared radial distance from `g.photonRay x y t` to the $y$-axis is at least
`g.axisDist x y ^ 2`. -/
theorem ConeBeamGeometry.axisDist_sq_le_ray_radial_sq (g : ConeBeamGeometry) (x y t : ℝ) :
    g.axisDist x y ^ 2 ≤ (g.photonRay x y t 0) ^ 2 + (g.photonRay x y t 2) ^ 2 := by
  rw [g.ray_radial_sq_eq x y t]
  linarith [mul_nonneg (g.ray_denom_pos x).le (sq_nonneg (t - g.axisDistMinParam x y))]
/-- When $z_S < 0 < z_D$, `g.axisDistMinParam x y` lies in $[0, 1]$. -/
theorem ConeBeamGeometry.axisDistMinParam_mem_Icc (g : ConeBeamGeometry)
    (hzS : g.zSource < 0) (hzD : 0 < g.zDetector) (x y : ℝ) :
    g.axisDistMinParam x y ∈ Icc (0 : ℝ) 1 := by
  have hD : 0 < g.zDetector - g.zSource := by linarith
  have hden : 0 < x ^ 2 + (g.zDetector - g.zSource) ^ 2 := g.ray_denom_pos x
  rw [ConeBeamGeometry.axisDistMinParam_apply, mem_Icc]
  exact ⟨div_nonneg (by nlinarith) hden.le, (div_le_one hden).mpr (by nlinarith [sq_nonneg x])⟩
/-- Exact attainment of the minimum radial squared distance at `t = g.axisDistMinParam x y`. -/
theorem ConeBeamGeometry.axisDist_sq_eq_ray_radial_sq_minParam (g : ConeBeamGeometry) (x y : ℝ) :
    g.axisDist x y ^ 2 = (g.photonRay x y (g.axisDistMinParam x y) 0) ^ 2 +
      (g.photonRay x y (g.axisDistMinParam x y) 2) ^ 2 := by
  rw [g.ray_radial_sq_eq x y (g.axisDistMinParam x y), sub_self]; ring
/-- At $(0, 0)$, the ray-axis distance vanishes. -/
theorem ConeBeamGeometry.axisDist_zero_zero (g : ConeBeamGeometry) : g.axisDist 0 0 = 0 := by
  simp [ConeBeamGeometry.axisDist_apply]
/-- When $z_S < 0 < z_D$, the minimizer at $(0, 0)$ equals the inverse magnification $\xi^{-1}$. -/
theorem ConeBeamGeometry.axisDistMinParam_zero_eq_inv_magnification (g : ConeBeamGeometry)
    (hzS : g.zSource < 0) (hzD : 0 < g.zDetector) :
    g.axisDistMinParam 0 0 = g.magnification⁻¹ := by
  have hD : g.zDetector - g.zSource ≠ 0 := by linarith
  rw [ConeBeamGeometry.axisDistMinParam_apply, ConeBeamGeometry.magnification_apply,
    abs_of_pos hzD, abs_of_neg hzS, inv_div, zero_pow two_ne_zero, zero_add,
    show g.zDetector + -g.zSource = g.zDetector - g.zSource by ring, sq,
    show -(g.zSource * (g.zDetector - g.zSource)) = -g.zSource * (g.zDetector - g.zSource) by ring,
    mul_div_mul_right _ _ hD]

end AxisDistance

/-! ### 2. Synthetic Targets, Exact Abel Transform, and `\eqref{eqn:trueu}` Witnesses -/

section SyntheticTargets

open MeasureTheory Set
open scoped Real

/-- Literal 10-element coefficient vector $\alpha$ from `\eqref{eqn:trueu}` in Section 3.1. -/
noncomputable def syntheticAlpha : Fin 10 → ℝ :=
  ![0.50, 1.00, 3.25, 3.50, 2.50, 3.00, 1.50, 2.00, 3.00, 3.25]
/-- Definitional unfolding of `syntheticAlpha`. -/
lemma syntheticAlpha_def :
    syntheticAlpha = ![0.50, 1.00, 3.25, 3.50, 2.50, 3.00, 1.50, 2.00, 3.00, 3.25] := rfl
@[simp, grind =] lemma syntheticAlpha_apply (i : Fin 10) : syntheticAlpha i =
    (![0.50, 1.00, 3.25, 3.50, 2.50, 3.00, 1.50, 2.00, 3.00, 3.25] : Fin 10 → ℝ) i := rfl

/-- Literal 10-element parameter vector $\nu$ from `\eqref{eqn:trueu}` in Section 3.1. -/
noncomputable def syntheticNu : Fin 10 → ℝ :=
  ![-1.25, 1.00, -1.00, 1.00, -0.25, 0.25, -0.20, 0.20, -0.25, 0.25]
/-- Definitional unfolding of `syntheticNu`. -/
lemma syntheticNu_def :
    syntheticNu = ![-1.25, 1.00, -1.00, 1.00, -0.25, 0.25, -0.20, 0.20, -0.25, 0.25] := rfl
@[simp, grind =] lemma syntheticNu_apply (i : Fin 10) : syntheticNu i =
    (![-1.25, 1.00, -1.00, 1.00, -0.25, 0.25, -0.20, 0.20, -0.25, 0.25] : Fin 10 → ℝ) i := rfl

/-- Magnitude radii $|\nu_i|$ of `syntheticNu`. -/
noncomputable def syntheticAbsNu (i : Fin 10) : ℝ := |syntheticNu i|
/-- Definitional unfolding of `syntheticAbsNu`. -/
lemma syntheticAbsNu_def : syntheticAbsNu = fun i : Fin 10 ↦ |syntheticNu i| := rfl
@[simp, grind =] lemma syntheticAbsNu_apply (i : Fin 10) :
    syntheticAbsNu i = |syntheticNu i| := rfl
/-- Every magnitude radius `syntheticAbsNu i` is strictly positive. -/
theorem syntheticAbsNu_pos (i : Fin 10) : 0 < syntheticAbsNu i := by
  rw [syntheticAbsNu_apply, syntheticNu_apply]; fin_cases i <;> norm_num

/-- Spherically-symmetric component of the synthetic target built from Table 1 kernels
`abelKernel₁`, `abelKernel₂`, and `abelKernel₃` with cross-section radius `sphereCrossRadius`. -/
noncomputable def syntheticSphereProfile (α ν : Fin 10 → ℝ) (y r : ℝ) : ℝ :=
  ∑ i : Fin 10, α i * (if (i : ℕ) < 4 then abelKernel₁ (sphereCrossRadius y (ν i)) r
    else if (i : ℕ) < 7 then abelKernel₂ (sphereCrossRadius y (ν i)) r
    else abelKernel₃ (sphereCrossRadius y (ν i)) r)
/-- Function-level unfolding of `syntheticSphereProfile`. -/
lemma syntheticSphereProfile_def (α ν : Fin 10 → ℝ) (y : ℝ) :
    syntheticSphereProfile α ν y = fun r : ℝ ↦ ∑ i : Fin 10, α i *
      (if (i : ℕ) < 4 then abelKernel₁ (sphereCrossRadius y (ν i)) r
        else if (i : ℕ) < 7 then abelKernel₂ (sphereCrossRadius y (ν i)) r
        else abelKernel₃ (sphereCrossRadius y (ν i)) r) := rfl
@[simp, grind =] lemma syntheticSphereProfile_apply (α ν : Fin 10 → ℝ) (y r : ℝ) :
    syntheticSphereProfile α ν y r = ∑ i : Fin 10, α i *
      (if (i : ℕ) < 4 then abelKernel₁ (sphereCrossRadius y (ν i)) r
        else if (i : ℕ) < 7 then abelKernel₂ (sphereCrossRadius y (ν i)) r
        else abelKernel₃ (sphereCrossRadius y (ν i)) r) := rfl

/-- Characteristic function of a rectangular annulus $[r_0, r_1] \times [y_0, y_1)$. -/
noncomputable def rectAnnulusTarget (r₀ r₁ y₀ y₁ y r : ℝ) : ℝ :=
  if y ∈ Ico y₀ y₁ then (if r ∈ Icc r₀ r₁ then 1 else 0) else 0
/-- Function-level unfolding of `rectAnnulusTarget`. -/
lemma rectAnnulusTarget_def (r₀ r₁ y₀ y₁ y : ℝ) : rectAnnulusTarget r₀ r₁ y₀ y₁ y =
    fun r : ℝ ↦ if y ∈ Ico y₀ y₁ then (if r ∈ Icc r₀ r₁ then 1 else 0) else 0 := rfl
@[simp, grind =] lemma rectAnnulusTarget_apply (r₀ r₁ y₀ y₁ y r : ℝ) :
    rectAnnulusTarget r₀ r₁ y₀ y₁ y r =
      if y ∈ Ico y₀ y₁ then (if r ∈ Icc r₀ r₁ then 1 else 0) else 0 := rfl

/-- Full synthetic target combining `syntheticSphereProfile` with weighted rectangular
annuli `rectAnnulusTarget`. -/
noncomputable def syntheticTarget {κ : Type*} [Fintype κ] (α ν : Fin 10 → ℝ)
    (rect : κ → ℝ × ℝ × ℝ × ℝ) (w : κ → ℝ) (y r : ℝ) : ℝ :=
  syntheticSphereProfile α ν y r +
    ∑ j : κ, w j * rectAnnulusTarget (rect j).1 (rect j).2.1 (rect j).2.2.1 (rect j).2.2.2 y r
/-- Function-level unfolding of `syntheticTarget`. -/
lemma syntheticTarget_def {κ : Type*} [Fintype κ] (α ν : Fin 10 → ℝ)
    (rect : κ → ℝ × ℝ × ℝ × ℝ) (w : κ → ℝ) (y : ℝ) :
    syntheticTarget α ν rect w y = fun r : ℝ ↦ syntheticSphereProfile α ν y r +
      ∑ j : κ, w j *
        rectAnnulusTarget (rect j).1 (rect j).2.1 (rect j).2.2.1 (rect j).2.2.2 y r := rfl
@[simp, grind =] lemma syntheticTarget_apply {κ : Type*} [Fintype κ] (α ν : Fin 10 → ℝ)
    (rect : κ → ℝ × ℝ × ℝ × ℝ) (w : κ → ℝ) (y r : ℝ) :
    syntheticTarget α ν rect w y r = syntheticSphereProfile α ν y r +
      ∑ j : κ, w j *
        rectAnnulusTarget (rect j).1 (rect j).2.1 (rect j).2.2.1 (rect j).2.2.2 y r := rfl

private lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    IntegrableOn (fun r : ℝ ↦ ∑ i ∈ s, f i r) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun r : ℝ ↦ ∑ i ∈ insert a s, f i r) = fun r : ℝ ↦ f a r + ∑ i ∈ s, f i r from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_rectAnnulusTarget {r₀ r₁ : ℝ} (hr : r₀ ≤ r₁) (y₀ y₁ y x : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r * rectAnnulusTarget r₀ r₁ y₀ y₁ y r / Real.sqrt (r ^ 2 - x ^ 2))
      (Ioi |x|) := by
  by_cases hy : y ∈ Ico y₀ y₁
  · have hsub : IntegrableOn (fun r : ℝ ↦ r * abelKernel₁ r₁ r / Real.sqrt (r ^ 2 - x ^ 2) -
        r * abelKernel₁ r₀ r / Real.sqrt (r ^ 2 - x ^ 2)) (Ioi |x|) :=
      (integrableOn_abelKernel₁ r₁ x).sub (integrableOn_abelKernel₁ r₀ x)
    refine hsub.congr_fun_ae ?_
    have hnot : ({r₀} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_of_ae hnot] with r hr_ne
    rw [rectAnnulusTarget_apply, ite_eq_left hy]
    by_cases h1 : r ≤ r₁ <;> by_cases h0 : r ≤ r₀
    · simp [abelKernel₁_apply, h1, h0, (lt_of_le_of_ne h0 hr_ne).not_ge]
    · simp [abelKernel₁_apply, h1, h0, (lt_of_not_ge h0).le]
    · exact absurd (h0.trans hr) h1
    · simp [abelKernel₁_apply, h1, h0]
  · refine (integrableOn_zero (μ := volume) (s := Ioi |x|)).congr_fun
      (fun r _ ↦ by simp [rectAnnulusTarget_apply, hy]) measurableSet_Ioi
/-- Exact Abel transform of `rectAnnulusTarget` for $0 \le r_0 \le r_1$, matching
`parallelOnionCoeff`. -/
theorem abelTransform_rectAnnulusTarget {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ r₁)
    (y₀ y₁ y x : ℝ) :
    abelTransform (rectAnnulusTarget r₀ r₁ y₀ y₁ y) x = parallelOnionCoeff x y r₀ r₁ y₀ y₁ := by
  by_cases hy : y ∈ Ico y₀ y₁
  · rw [show rectAnnulusTarget r₀ r₁ y₀ y₁ y = fun r : ℝ ↦ if r ∈ Icc r₀ r₁ then 1 else 0 from
      funext fun _ ↦ by simp [rectAnnulusTarget_apply, hy],
      ← parallelOnionCoeff_eq_abelTransform hr₀ hr hy]
  · rw [show rectAnnulusTarget r₀ r₁ y₀ y₁ y = fun _ : ℝ ↦ 0 from
      funext fun _ ↦ by simp [rectAnnulusTarget_apply, hy],
      abelTransform_zero, parallelOnionCoeff_apply, ite_eq_right hy]
private lemma sphereCrossRadius_eq_zero_of_lt {y ν : ℝ} (hν : 0 < ν) (hy : ν < |y|) :
    sphereCrossRadius y ν = 0 := by
  rw [sphereCrossRadius_apply, Real.sin_arccos]
  have hsq : ν ^ 2 < y ^ 2 := by simpa [sq_abs] using (sq_lt_sq₀ hν.le (abs_nonneg y)).mpr hy
  have hdiv : 1 < (y / ν) ^ 2 := by rw [div_pow, one_lt_div (sq_pos_of_pos hν)]; exact hsq
  rw [Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero]
private lemma integrableOn_syntheticTerm (i : Fin 10) (δ x : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r * (if (i : ℕ) < 4 then abelKernel₁ δ r
      else if (i : ℕ) < 7 then abelKernel₂ δ r else abelKernel₃ δ r) /
        Real.sqrt (r ^ 2 - x ^ 2)) (Ioi |x|) := by
  split_ifs <;> [exact integrableOn_abelKernel₁ δ x;
    exact integrableOn_abelKernel₂ δ x; exact integrableOn_abelKernel₃ δ x]
private lemma abelTransform_syntheticTerm (i : Fin 10) {ν y x : ℝ} (hν : 0 < ν) :
    abelTransform (fun r : ℝ ↦ if (i : ℕ) < 4 then abelKernel₁ (sphereCrossRadius y ν) r
      else if (i : ℕ) < 7 then abelKernel₂ (sphereCrossRadius y ν) r
      else abelKernel₃ (sphereCrossRadius y ν) r) x =
      if x ^ 2 + y ^ 2 ≤ ν ^ 2 then
        (if (i : ℕ) < 4 then 2 * Real.sqrt (ν ^ 2 - y ^ 2 - x ^ 2)
        else if (i : ℕ) < 7 then (Real.pi / 2) * (ν ^ 2 - y ^ 2 - x ^ 2)
        else (3 * Real.pi / 8) * (ν ^ 2 - y ^ 2 - x ^ 2) ^ 2)
      else 0 := by
  by_cases hxy : x ^ 2 + y ^ 2 ≤ ν ^ 2
  · rw [ite_eq_left hxy]
    have hy : |y| ≤ ν :=
      (sq_le_sq₀ (abs_nonneg y) hν.le).mp (by rw [sq_abs]; linarith [sq_nonneg x])
    have hδ2 : sphereCrossRadius y ν ^ 2 = ν ^ 2 - y ^ 2 := by
      rw [sphereCrossRadius_eq_sqrt hν hy, Real.sq_sqrt (by linarith [sq_nonneg x])]
    have hx : |x| ≤ sphereCrossRadius y ν :=
      (sq_le_sq₀ (abs_nonneg x) (sphereCrossRadius_nonneg hν.le)).mp (by rw [sq_abs, hδ2]; linarith)
    split_ifs <;>
      [rw [abelTransform_abelKernel₁ hx, hδ2]; rw [abelTransform_abelKernel₂ hx, hδ2];
        rw [abelTransform_abelKernel₃ hx, hδ2]]
  · rw [ite_eq_right hxy]; have hxy_gt : ν ^ 2 < x ^ 2 + y ^ 2 := lt_of_not_ge hxy
    rcases le_or_gt |y| ν with hy | hy
    · have hy2 : y ^ 2 ≤ ν ^ 2 := by simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg y) hν.le).mpr hy
      have hδ2 : sphereCrossRadius y ν ^ 2 = ν ^ 2 - y ^ 2 := by
        rw [sphereCrossRadius_eq_sqrt hν hy, Real.sq_sqrt (by linarith)]
      have hlt : sphereCrossRadius y ν < |x| :=
        (sq_lt_sq₀ (sphereCrossRadius_nonneg hν.le) (abs_nonneg x)).mp
          (by rw [hδ2, sq_abs]; linarith)
      split_ifs <;> [exact abelTransform_abelKernel₁_of_lt hlt;
        exact abelTransform_abelKernel₂_of_lt hlt; exact abelTransform_abelKernel₃_of_lt hlt]
    · rw [sphereCrossRadius_eq_zero_of_lt hν hy]
      rcases eq_or_ne x 0 with rfl | hx0
      · have h0 : |(0 : ℝ)| ≤ 0 := by norm_num
        by_cases hi4 : (i : ℕ) < 4
        · simp only [hi4, ↓reduceIte]; rw [abelTransform_abelKernel₁ h0]; norm_num
        · by_cases hi7 : (i : ℕ) < 7
          · simp only [hi4, hi7, ↓reduceIte]; rw [abelTransform_abelKernel₂ h0]; norm_num
          · simp only [hi4, hi7, ↓reduceIte]; rw [abelTransform_abelKernel₃ h0]; norm_num
      · have h0 : (0 : ℝ) < |x| := abs_pos.mpr hx0
        split_ifs <;> [exact abelTransform_abelKernel₁_of_lt h0;
          exact abelTransform_abelKernel₂_of_lt h0; exact abelTransform_abelKernel₃_of_lt h0]
private lemma integrableOn_syntheticSphereProfile (α ν : Fin 10 → ℝ) (y x : ℝ) :
    IntegrableOn (fun r : ℝ ↦
      r * syntheticSphereProfile α ν y r / Real.sqrt (r ^ 2 - x ^ 2)) (Ioi |x|) := by
  let K : Fin 10 → ℝ → ℝ := fun i r ↦ if (i : ℕ) < 4 then abelKernel₁ (sphereCrossRadius y (ν i)) r
    else if (i : ℕ) < 7 then abelKernel₂ (sphereCrossRadius y (ν i)) r
    else abelKernel₃ (sphereCrossRadius y (ν i)) r
  have heq : (fun r : ℝ ↦ r * syntheticSphereProfile α ν y r / Real.sqrt (r ^ 2 - x ^ 2)) =
      fun r : ℝ ↦ ∑ i : Fin 10, α i * (r * K i r / Real.sqrt (r ^ 2 - x ^ 2)) := by
    ext r; simp only [syntheticSphereProfile_apply, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [K]; ring
  rw [heq]
  exact integrableOn_finset_sum Finset.univ fun i _ ↦ (integrableOn_syntheticTerm i _ x).const_mul _
/-- Exact closed-form Abel transform of `syntheticSphereProfile` when every radius
$\nu_i > 0$. -/
theorem abelTransform_syntheticSphereProfile (α ν : Fin 10 → ℝ) (hν : ∀ i, 0 < ν i) (y x : ℝ) :
    abelTransform (syntheticSphereProfile α ν y) x =
      ∑ i : Fin 10, α i * if x ^ 2 + y ^ 2 ≤ ν i ^ 2 then
          (if (i : ℕ) < 4 then 2 * Real.sqrt (ν i ^ 2 - y ^ 2 - x ^ 2)
          else if (i : ℕ) < 7 then (Real.pi / 2) * (ν i ^ 2 - y ^ 2 - x ^ 2)
          else (3 * Real.pi / 8) * (ν i ^ 2 - y ^ 2 - x ^ 2) ^ 2) else 0 := by
  let K : Fin 10 → ℝ → ℝ := fun i r ↦ if (i : ℕ) < 4 then abelKernel₁ (sphereCrossRadius y (ν i)) r
    else if (i : ℕ) < 7 then abelKernel₂ (sphereCrossRadius y (ν i)) r
    else abelKernel₃ (sphereCrossRadius y (ν i)) r
  have hfun : syntheticSphereProfile α ν y = fun r : ℝ ↦ ∑ i : Fin 10, α i * K i r := by
    ext r; simp [syntheticSphereProfile_apply, K]
  rw [hfun, abelTransform_finset_sum Finset.univ _ x]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abelTransform_const_mul, abelTransform_syntheticTerm i (hν i)]
  · intro i _
    rw [show (fun r : ℝ ↦ r * (α i * K i r) / Real.sqrt (r ^ 2 - x ^ 2)) =
      fun r : ℝ ↦ α i * (r * K i r / Real.sqrt (r ^ 2 - x ^ 2)) from funext fun _ ↦ by ring]
    exact (integrableOn_syntheticTerm i _ x).const_mul (α i)
/-- Exact closed-form Abel transform of `syntheticTarget` when $0 < \nu_i$ and
$0 \le r_0 \le r_1$ for every annular component. -/
theorem abelTransform_syntheticTarget {κ : Type*} [Fintype κ] (α ν : Fin 10 → ℝ)
    (rect : κ → ℝ × ℝ × ℝ × ℝ) (w : κ → ℝ) (hν : ∀ i, 0 < ν i)
    (hrect : ∀ j, 0 ≤ (rect j).1 ∧ (rect j).1 ≤ (rect j).2.1) (y x : ℝ) :
    abelTransform (syntheticTarget α ν rect w y) x =
      (∑ i : Fin 10, α i * if x ^ 2 + y ^ 2 ≤ ν i ^ 2 then
          (if (i : ℕ) < 4 then 2 * Real.sqrt (ν i ^ 2 - y ^ 2 - x ^ 2)
          else if (i : ℕ) < 7 then (Real.pi / 2) * (ν i ^ 2 - y ^ 2 - x ^ 2)
          else (3 * Real.pi / 8) * (ν i ^ 2 - y ^ 2 - x ^ 2) ^ 2) else 0) +
      ∑ j : κ, w j *
        parallelOnionCoeff x y (rect j).1 (rect j).2.1 (rect j).2.2.1 (rect j).2.2.2 := by
  let R : κ → ℝ → ℝ := fun j r ↦
    rectAnnulusTarget (rect j).1 (rect j).2.1 (rect j).2.2.1 (rect j).2.2.2 y r
  have hint_rect : ∀ j : κ, IntegrableOn
      (fun r : ℝ ↦ r * (w j * R j r) / Real.sqrt (r ^ 2 - x ^ 2)) (Ioi |x|) := fun j ↦ by
    rw [show (fun r : ℝ ↦ r * (w j * R j r) / Real.sqrt (r ^ 2 - x ^ 2)) =
      fun r : ℝ ↦ w j * (r * R j r / Real.sqrt (r ^ 2 - x ^ 2)) from funext fun _ ↦ by ring]
    exact (integrableOn_rectAnnulusTarget (hrect j).2 _ _ y x).const_mul (w j)
  have hint_sum : IntegrableOn
      (fun r : ℝ ↦ r * (∑ j : κ, w j * R j r) / Real.sqrt (r ^ 2 - x ^ 2)) (Ioi |x|) := by
    have heq : (fun r : ℝ ↦ r * (∑ j : κ, w j * R j r) / Real.sqrt (r ^ 2 - x ^ 2)) =
        fun r : ℝ ↦ ∑ j : κ, r * (w j * R j r) / Real.sqrt (r ^ 2 - x ^ 2) := by
      ext r; rw [Finset.mul_sum, Finset.sum_div]
    rw [heq]; exact integrableOn_finset_sum Finset.univ fun j _ ↦ hint_rect j
  have hfun : syntheticTarget α ν rect w y =
      fun r : ℝ ↦ syntheticSphereProfile α ν y r + ∑ j : κ, w j * R j r := by
    ext r; simp [syntheticTarget_apply, R]
  rw [hfun, abelTransform_add x (integrableOn_syntheticSphereProfile α ν y x) hint_sum,
    abelTransform_syntheticSphereProfile α ν hν y x,
    abelTransform_finset_sum Finset.univ _ x (fun j _ ↦ hint_rect j)]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abelTransform_const_mul, abelTransform_rectAnnulusTarget (hrect j).1 (hrect j).2]
/-- Horizontal grid on $[-5, 5]$ discretized into $700$ uniform steps of size $1/70$. -/
noncomputable def syntheticGridX (i : Fin 700) : ℝ := -5 + (i : ℝ) * (1 / 70)
/-- Function-level unfolding of `syntheticGridX`. -/
lemma syntheticGridX_def : syntheticGridX = fun i : Fin 700 ↦ -5 + (i : ℝ) * (1 / 70) := rfl
@[simp, grind =] lemma syntheticGridX_apply (i : Fin 700) :
    syntheticGridX i = -5 + (i : ℝ) * (1 / 70) := rfl
/-- Vertical/radial grid on $[0, 5]$ discretized into $350$ uniform steps of size $1/70$. -/
noncomputable def syntheticGridY (j : Fin 350) : ℝ := (j : ℝ) * (1 / 70)
/-- Function-level unfolding of `syntheticGridY`. -/
lemma syntheticGridY_def : syntheticGridY = fun j : Fin 350 ↦ (j : ℝ) * (1 / 70) := rfl
@[simp, grind =] lemma syntheticGridY_apply (j : Fin 350) :
    syntheticGridY j = (j : ℝ) * (1 / 70) := rfl
/-- All nodes of `syntheticGridX` lie in $[-5, 5]$. -/
theorem syntheticGridX_mem_Icc (i : Fin 700) : syntheticGridX i ∈ Icc (-5 : ℝ) 5 := by
  have hi : (i : ℝ) ≤ 700 := by exact_mod_cast i.isLt.le
  rw [syntheticGridX_apply, mem_Icc]
  exact ⟨by linarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg _], by linarith⟩
/-- All nodes of `syntheticGridY` lie in $[0, 5]$. -/
theorem syntheticGridY_mem_Icc (j : Fin 350) : syntheticGridY j ∈ Icc (0 : ℝ) 5 := by
  have hj : (j : ℝ) ≤ 350 := by exact_mod_cast j.isLt.le
  rw [syntheticGridY_apply, mem_Icc]
  exact ⟨by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg _], by linarith⟩
/-- Consecutive grid spacing of `syntheticGridX` equals $(5 - (-5)) / 700 = 1 / 70$. -/
theorem syntheticGridX_spacing (i : Fin 699) :
    syntheticGridX i.succ - syntheticGridX i.castSucc = 1 / 70 ∧ (5 - (-5 : ℝ)) / 700 = 1 / 70 := by
  simp only [syntheticGridX_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  exact ⟨by ring, by ring⟩
/-- Consecutive grid spacing of `syntheticGridY` equals $(5 - 0) / 350 = 1 / 70$. -/
theorem syntheticGridY_spacing (j : Fin 349) :
    syntheticGridY j.succ - syntheticGridY j.castSucc = 1 / 70 ∧ (5 - (0 : ℝ)) / 350 = 1 / 70 := by
  simp only [syntheticGridY_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  exact ⟨by ring, by ring⟩
/-- Witness to `\eqref{eqn:trueu}` index discrepancy: `Fintype.card (Fin 10) < 12`. -/
theorem syntheticAlpha_card_lt_twelve : Fintype.card (Fin 10) < 12 := by simp
/-- Witness to `\eqref{eqn:trueu}` sign discrepancy: `syntheticNu 0 = -1.25 < 0`. -/
theorem syntheticNu_neg_witness : syntheticNu 0 = -1.25 ∧ syntheticNu 0 < 0 := by
  rw [syntheticNu_apply]; norm_num
/-- Whenever $\nu < 0$ and $|y| < |\nu|$, $\delta(y, \nu) < 0$. -/
theorem sphereCrossRadius_neg_lt_zero {y ν : ℝ} (hν : ν < 0) (hy : |y| < |ν|) :
    sphereCrossRadius y ν < 0 := by
  rw [sphereCrossRadius_apply, Real.sin_arccos]
  have hsq : y ^ 2 < ν ^ 2 := by
    simpa [sq_abs] using (sq_lt_sq₀ (abs_nonneg y) (abs_nonneg ν)).mpr hy
  have hpos : 0 < 1 - (y / ν) ^ 2 := by
    have hdiv : (y / ν) ^ 2 < 1 := by rw [div_pow, div_lt_one (sq_pos_of_ne_zero hν.ne)]; exact hsq
    linarith
  exact mul_neg_of_neg_of_pos hν (Real.sqrt_pos.mpr hpos)
/-- Under $\nu < 0$ and $|y| < |\nu|$, `abelKernel₁ (sphereCrossRadius y ν) r = 0` for $r \ge 0$. -/
theorem abelKernel₁_sphereCrossRadius_eq_zero_of_neg {y ν r : ℝ} (hν : ν < 0) (hy : |y| < |ν|)
    (hr : 0 ≤ r) : abelKernel₁ (sphereCrossRadius y ν) r = 0 :=
  abelKernel₁_of_gt ((sphereCrossRadius_neg_lt_zero hν hy).trans_le hr)

end SyntheticTargets

/-! ### 3. Quality Metrics: RMSE, SSIM, and CNR -/

section QualityMetrics

/-- Root mean squared error $RMSE(u, u') = \|u - u'\|_2 / N$ on `EuclideanSpace ℝ ι`. -/
noncomputable def rmse {ι : Type*} [Fintype ι] (u u' : EuclideanSpace ℝ ι) (N : ℝ) : ℝ :=
  ‖u - u'‖ / N
/-- Definitional unfolding of `rmse`. -/
lemma rmse_def {ι : Type*} [Fintype ι] (u u' : EuclideanSpace ℝ ι) (N : ℝ) :
    rmse u u' N = ‖u - u'‖ / N := rfl
@[simp, grind =] lemma rmse_apply {ι : Type*} [Fintype ι] (u u' : EuclideanSpace ℝ ι) (N : ℝ) :
    rmse u u' N = ‖u - u'‖ / N := rfl
/-- Nonnegativity of `rmse` when $0 \le N$. -/
theorem rmse_nonneg {ι : Type*} [Fintype ι] (u u' : EuclideanSpace ℝ ι) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ rmse u u' N := div_nonneg (norm_nonneg _) hN
/-- Symmetry of `rmse`. -/
theorem rmse_comm {ι : Type*} [Fintype ι] (u u' : EuclideanSpace ℝ ι) (N : ℝ) :
    rmse u u' N = rmse u' u N := by rw [rmse_apply, rmse_apply, norm_sub_rev]
/-- Triangle inequality for `rmse` when $0 \le N$. -/
theorem rmse_triangle {ι : Type*} [Fintype ι] (u v w : EuclideanSpace ℝ ι) {N : ℝ}
    (hN : 0 ≤ N) : rmse u w N ≤ rmse u v N + rmse v w N := by
  rw [rmse_apply, rmse_apply, rmse_apply, ← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub u v w) hN
/-- Definiteness of `rmse` for $0 < N$. -/
theorem rmse_eq_zero_iff {ι : Type*} [Fintype ι] (u u' : EuclideanSpace ℝ ι) {N : ℝ}
    (hN : 0 < N) : rmse u u' N = 0 ↔ u = u' := by
  rw [rmse_apply, div_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hN.ne', Or.inl⟩

/-- Sample mean $\mu_v = \frac{1}{|κ|} \sum_{i \in κ} v_i$. -/
noncomputable def sampleMean {κ : Type*} [Fintype κ] (v : κ → ℝ) : ℝ :=
  (∑ i, v i) / (Fintype.card κ : ℝ)
/-- Function-level unfolding of `sampleMean`. -/
lemma sampleMean_def {κ : Type*} [Fintype κ] :
    sampleMean (κ := κ) = fun v : κ → ℝ ↦ (∑ i, v i) / (Fintype.card κ : ℝ) := rfl
@[simp, grind =] lemma sampleMean_apply {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    sampleMean v = (∑ i, v i) / (Fintype.card κ : ℝ) := rfl
/-- Sample mean of a constant vector on a nonempty finite domain. -/
theorem sampleMean_const {κ : Type*} [Fintype κ] [Nonempty κ] (c : ℝ) :
    sampleMean (fun _ : κ ↦ c) = c := by
  rw [sampleMean_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
/-- Shift equivariance of `sampleMean` on a nonempty finite domain. -/
theorem sampleMean_add_const {κ : Type*} [Fintype κ] [Nonempty κ] (v : κ → ℝ) (c : ℝ) :
    sampleMean (fun i ↦ v i + c) = sampleMean v + c := by
  rw [sampleMean_apply, sampleMean_apply, Finset.sum_add_distrib, add_div, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
/-- Scalar homogeneity of `sampleMean`. -/
theorem sampleMean_smul {κ : Type*} [Fintype κ] (c : ℝ) (v : κ → ℝ) :
    sampleMean (fun i ↦ c * v i) = c * sampleMean v := by
  rw [sampleMean_apply, sampleMean_apply, ← Finset.mul_sum, mul_div_assoc']
/-- Population sample variance $\sigma_v^2 = \frac{1}{|κ|} \sum_{i \in κ} (v_i - \mu_v)^2$. -/
noncomputable def sampleVar {κ : Type*} [Fintype κ] (v : κ → ℝ) : ℝ :=
  (∑ i, (v i - sampleMean v) ^ 2) / (Fintype.card κ : ℝ)
/-- Function-level unfolding of `sampleVar`. -/
lemma sampleVar_def {κ : Type*} [Fintype κ] : sampleVar (κ := κ) =
    fun v : κ → ℝ ↦ (∑ i, (v i - sampleMean v) ^ 2) / (Fintype.card κ : ℝ) := rfl
@[simp, grind =] lemma sampleVar_apply {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    sampleVar v = (∑ i, (v i - sampleMean v) ^ 2) / (Fintype.card κ : ℝ) := rfl
/-- Nonnegativity of `sampleVar`. -/
theorem sampleVar_nonneg {κ : Type*} [Fintype κ] (v : κ → ℝ) : 0 ≤ sampleVar v :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
/-- Shift invariance of `sampleVar`. -/
theorem sampleVar_add_const {κ : Type*} [Fintype κ] (v : κ → ℝ) (c : ℝ) :
    sampleVar (fun i ↦ v i + c) = sampleVar v := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [sampleVar_apply, Fintype.card_eq_zero]
  · simp only [sampleVar_apply, sampleMean_add_const]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
/-- Quadratic homogeneity of `sampleVar`. -/
theorem sampleVar_smul {κ : Type*} [Fintype κ] (c : ℝ) (v : κ → ℝ) :
    sampleVar (fun i ↦ c * v i) = c ^ 2 * sampleVar v := by
  simp only [sampleVar_apply, sampleMean_smul]
  rw [show (∑ i : κ, (c * v i - c * sampleMean v) ^ 2) =
      c ^ 2 * ∑ i : κ, (v i - sampleMean v) ^ 2 from by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring, mul_div_assoc']

/-- Population sample covariance
$\sigma_{vw} = \frac{1}{|κ|} \sum_{i \in κ} (v_i - \mu_v)(w_i - \mu_w)$. -/
noncomputable def sampleCov {κ : Type*} [Fintype κ] (v w : κ → ℝ) : ℝ :=
  (∑ i, (v i - sampleMean v) * (w i - sampleMean w)) / (Fintype.card κ : ℝ)
/-- Function-level unfolding of `sampleCov`. -/
lemma sampleCov_def {κ : Type*} [Fintype κ] : sampleCov (κ := κ) = fun v w : κ → ℝ ↦
    (∑ i, (v i - sampleMean v) * (w i - sampleMean w)) / (Fintype.card κ : ℝ) := rfl
@[simp, grind =] lemma sampleCov_apply {κ : Type*} [Fintype κ] (v w : κ → ℝ) : sampleCov v w =
    (∑ i, (v i - sampleMean v) * (w i - sampleMean w)) / (Fintype.card κ : ℝ) := rfl
private lemma sampleCov_comm {κ : Type*} [Fintype κ] (v w : κ → ℝ) :
    sampleCov v w = sampleCov w v := by
  simp only [sampleCov_apply]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
private lemma sampleCov_self {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    sampleCov v v = sampleVar v := by simp only [sampleCov_apply, sampleVar_apply, sq]
/-- Cauchy–Schwarz inequality $|\sigma_{vw}| \le \sqrt{\sigma_v^2 \sigma_w^2}$. -/
theorem abs_sampleCov_le_sqrt_mul {κ : Type*} [Fintype κ] (v w : κ → ℝ) :
    |sampleCov v w| ≤ Real.sqrt (sampleVar v * sampleVar w) := by
  rw [← Real.sqrt_sq_eq_abs (sampleCov v w)]; refine Real.sqrt_le_sqrt ?_
  rw [sampleCov_apply, sampleVar_apply, sampleVar_apply, div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ v i - sampleMean v) (fun i ↦ w i - sampleMean w)
/-- Covariance-variance AM-GM bound $2 |\sigma_{vw}| \le \sigma_v^2 + \sigma_w^2$. -/
theorem two_mul_abs_sampleCov_le_add_sampleVar {κ : Type*} [Fintype κ] (v w : κ → ℝ) :
    2 * |sampleCov v w| ≤ sampleVar v + sampleVar w := by
  have hv : 0 ≤ sampleVar v := sampleVar_nonneg v
  have hw : 0 ≤ sampleVar w := sampleVar_nonneg w
  have hcs := abs_sampleCov_le_sqrt_mul v w; rw [Real.sqrt_mul hv] at hcs
  have ham : 2 * (Real.sqrt (sampleVar v) * Real.sqrt (sampleVar w)) ≤
      sampleVar v + sampleVar w := by
    nlinarith [sq_nonneg (Real.sqrt (sampleVar v) - Real.sqrt (sampleVar w)),
      Real.sq_sqrt hv, Real.sq_sqrt hw]
  linarith

/-- Population sample standard deviation $\sigma_v = \sqrt{\sigma_v^2}$. -/
noncomputable def sampleStd {κ : Type*} [Fintype κ] (v : κ → ℝ) : ℝ :=
  Real.sqrt (sampleVar v)
/-- Function-level unfolding of `sampleStd`. -/
lemma sampleStd_def {κ : Type*} [Fintype κ] :
    sampleStd (κ := κ) = fun v : κ → ℝ ↦ Real.sqrt (sampleVar v) := rfl
@[simp, grind =] lemma sampleStd_apply {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    sampleStd v = Real.sqrt (sampleVar v) := rfl
/-- Shift invariance of `sampleStd`. -/
theorem sampleStd_add_const {κ : Type*} [Fintype κ] (v : κ → ℝ) (c : ℝ) :
    sampleStd (fun i ↦ v i + c) = sampleStd v := by
  rw [sampleStd_apply, sampleStd_apply, sampleVar_add_const]
/-- Positive scalar homogeneity of `sampleStd`. -/
theorem sampleStd_smul_of_nonneg {κ : Type*} [Fintype κ] {c : ℝ} (hc : 0 ≤ c) (v : κ → ℝ) :
    sampleStd (fun i ↦ c * v i) = c * sampleStd v := by
  rw [sampleStd_apply, sampleStd_apply, sampleVar_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc]

/-- Single-block SSIM index $(2\mu_v\mu_w + c_1)(2\sigma_{vw} + c_2) /
((\mu_v^2 + \mu_w^2 + c_1)(\sigma_v^2 + \sigma_w^2 + c_2))$. -/
noncomputable def ssimBlock {κ : Type*} [Fintype κ] (c₁ c₂ : ℝ) (v w : κ → ℝ) : ℝ :=
  ((2 * sampleMean v * sampleMean w + c₁) * (2 * sampleCov v w + c₂)) /
    ((sampleMean v ^ 2 + sampleMean w ^ 2 + c₁) * (sampleVar v + sampleVar w + c₂))
/-- Function-level unfolding of `ssimBlock`. -/
lemma ssimBlock_def {κ : Type*} [Fintype κ] (c₁ c₂ : ℝ) : ssimBlock (κ := κ) c₁ c₂ =
    fun v w : κ → ℝ ↦ ((2 * sampleMean v * sampleMean w + c₁) * (2 * sampleCov v w + c₂)) /
      ((sampleMean v ^ 2 + sampleMean w ^ 2 + c₁) * (sampleVar v + sampleVar w + c₂)) := rfl
@[simp, grind =] lemma ssimBlock_apply {κ : Type*} [Fintype κ] (c₁ c₂ : ℝ) (v w : κ → ℝ) :
    ssimBlock c₁ c₂ v w = ((2 * sampleMean v * sampleMean w + c₁) * (2 * sampleCov v w + c₂)) /
      ((sampleMean v ^ 2 + sampleMean w ^ 2 + c₁) * (sampleVar v + sampleVar w + c₂)) := rfl
/-- Symmetry of `ssimBlock`. -/
theorem ssimBlock_comm {κ : Type*} [Fintype κ] (c₁ c₂ : ℝ) (v w : κ → ℝ) :
    ssimBlock c₁ c₂ v w = ssimBlock c₁ c₂ w v := by
  rw [ssimBlock_apply, ssimBlock_apply, sampleCov_comm]; ring
/-- Normalization `ssimBlock c₁ c₂ v v = 1` when $c_1 > 0$ and $c_2 > 0$. -/
theorem ssimBlock_self {κ : Type*} [Fintype κ] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (v : κ → ℝ) : ssimBlock c₁ c₂ v v = 1 := by
  rw [ssimBlock_apply, sampleCov_self]
  have h1 : sampleMean v ^ 2 + sampleMean v ^ 2 + c₁ ≠ 0 := by positivity
  have h2 : sampleVar v + sampleVar v + c₂ ≠ 0 := by linarith [sampleVar_nonneg v]
  have hnum : (2 * sampleMean v * sampleMean v + c₁) * (2 * sampleVar v + c₂) =
      (sampleMean v ^ 2 + sampleMean v ^ 2 + c₁) * (sampleVar v + sampleVar v + c₂) := by ring
  rw [hnum, div_self (mul_ne_zero h1 h2)]
/-- Unit bound $|\mathrm{ssimBlock}(v, w)| \le 1$ when $c_1 \ge 0$ and $c_2 \ge 0$. -/
theorem abs_ssimBlock_le_one {κ : Type*} [Fintype κ] {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (v w : κ → ℝ) : |ssimBlock c₁ c₂ v w| ≤ 1 := by
  rw [ssimBlock_apply]
  have hB1 : 0 ≤ sampleMean v ^ 2 + sampleMean w ^ 2 + c₁ := by positivity
  have hB2 : 0 ≤ sampleVar v + sampleVar w + c₂ :=
    add_nonneg (add_nonneg (sampleVar_nonneg v) (sampleVar_nonneg w)) hc₂
  have hA1 : |2 * sampleMean v * sampleMean w + c₁| ≤ sampleMean v ^ 2 + sampleMean w ^ 2 + c₁ := by
    have h2 : |2 * sampleMean v * sampleMean w| ≤ sampleMean v ^ 2 + sampleMean w ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← sq_abs (sampleMean v),
        ← sq_abs (sampleMean w)]
      nlinarith [sq_nonneg (|sampleMean v| - |sampleMean w|)]
    linarith [abs_add_le (2 * sampleMean v * sampleMean w) c₁, abs_of_nonneg hc₁]
  have hA2 : |2 * sampleCov v w + c₂| ≤ sampleVar v + sampleVar w + c₂ := by
    have h2 : |2 * sampleCov v w| = 2 * |sampleCov v w| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_add_le (2 * sampleCov v w) c₂, two_mul_abs_sampleCov_le_add_sampleVar v w,
      abs_of_nonneg hc₂]
  rw [abs_div, abs_of_nonneg (mul_nonneg hB1 hB2), abs_mul]
  exact div_le_one_of_le₀ (mul_le_mul hA1 hA2 (abs_nonneg _) hB1) (mul_nonneg hB1 hB2)
/-- Block-averaged SSIM index
$SSIM(u, u') = \frac{1}{M} \sum_{m=1}^M \mathrm{ssim}(u_m, u'_m)$. -/
noncomputable def ssim {M : ℕ} {κ : Type*} [Fintype κ] (c₁ c₂ : ℝ)
    (u u' : Fin M → (κ → ℝ)) : ℝ :=
  (∑ m : Fin M, ssimBlock c₁ c₂ (u m) (u' m)) / (M : ℝ)
/-- Function-level unfolding of `ssim`. -/
lemma ssim_def {M : ℕ} {κ : Type*} [Fintype κ] (c₁ c₂ : ℝ) : ssim (M := M) (κ := κ) c₁ c₂ =
    fun u u' : Fin M → (κ → ℝ) ↦ (∑ m : Fin M, ssimBlock c₁ c₂ (u m) (u' m)) / (M : ℝ) := rfl
@[simp, grind =] lemma ssim_apply {M : ℕ} {κ : Type*} [Fintype κ] (c₁ c₂ : ℝ)
    (u u' : Fin M → (κ → ℝ)) :
    ssim c₁ c₂ u u' = (∑ m : Fin M, ssimBlock c₁ c₂ (u m) (u' m)) / (M : ℝ) := rfl
/-- Symmetry of `ssim`. -/
theorem ssim_comm {M : ℕ} {κ : Type*} [Fintype κ] (c₁ c₂ : ℝ) (u u' : Fin M → (κ → ℝ)) :
    ssim c₁ c₂ u u' = ssim c₁ c₂ u' u := by
  rw [ssim_apply, ssim_apply]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ ssimBlock_comm c₁ c₂ (u m) (u' m)
/-- Normalization `ssim c₁ c₂ u u = 1` when $M > 0$, $c_1 > 0$, and $c_2 > 0$. -/
theorem ssim_self {M : ℕ} {κ : Type*} [Fintype κ] (hM : 0 < M) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (u : Fin M → (κ → ℝ)) : ssim c₁ c₂ u u = 1 := by
  rw [ssim_apply, Finset.sum_congr rfl (fun m _ ↦ ssimBlock_self hc₁ hc₂ (u m)),
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    div_self (Nat.cast_ne_zero.mpr hM.ne')]
/-- Unit bound $|SSIM(u, u')| \le 1$ when $c_1 \ge 0$ and $c_2 \ge 0$. -/
theorem abs_ssim_le_one {M : ℕ} {κ : Type*} [Fintype κ] {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (u u' : Fin M → (κ → ℝ)) : |ssim c₁ c₂ u u'| ≤ 1 := by
  have hM0 : |(M : ℝ)| = M := abs_of_nonneg (Nat.cast_nonneg M)
  rw [ssim_apply, abs_div, hM0]
  have hsum : |∑ m : Fin M, ssimBlock c₁ c₂ (u m) (u' m)| ≤ (M : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun m _ ↦ abs_ssimBlock_le_one hc₁ hc₂ (u m) (u' m)).trans (by simp)
  exact div_le_one_of_le₀ hsum (Nat.cast_nonneg M)
/-- Contrast-to-noise ratio
$CNR(v_1, v_2) = |\mu_{v_1} - \mu_{v_2}| / |\sigma_{v_1} - \sigma_{v_2}|$. -/
noncomputable def cnr {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (v₁ : κ₁ → ℝ) (v₂ : κ₂ → ℝ) : ℝ :=
  |sampleMean v₁ - sampleMean v₂| / |sampleStd v₁ - sampleStd v₂|
/-- Function-level unfolding of `cnr`. -/
lemma cnr_def {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] : cnr (κ₁ := κ₁) (κ₂ := κ₂) =
    fun v₁ v₂ ↦ |sampleMean v₁ - sampleMean v₂| / |sampleStd v₁ - sampleStd v₂| := rfl
@[simp, grind =] lemma cnr_apply {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (v₁ : κ₁ → ℝ) (v₂ : κ₂ → ℝ) :
    cnr v₁ v₂ = |sampleMean v₁ - sampleMean v₂| / |sampleStd v₁ - sampleStd v₂| := rfl
/-- Nonnegativity of `cnr`. -/
theorem cnr_nonneg {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (v₁ : κ₁ → ℝ) (v₂ : κ₂ → ℝ) :
    0 ≤ cnr v₁ v₂ := by rw [cnr_apply]; exact div_nonneg (abs_nonneg _) (abs_nonneg _)
/-- Symmetry of `cnr`. -/
theorem cnr_comm {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (v₁ : κ₁ → ℝ) (v₂ : κ₂ → ℝ) :
    cnr v₁ v₂ = cnr v₂ v₁ := by
  rw [cnr_apply, cnr_apply, abs_sub_comm (sampleMean v₁), abs_sub_comm (sampleStd v₁)]
/-- Shift invariance of `cnr` on nonempty regions. -/
theorem cnr_add_const {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] [Nonempty κ₁] [Nonempty κ₂]
    (v₁ : κ₁ → ℝ) (v₂ : κ₂ → ℝ) (c : ℝ) :
    cnr (fun i ↦ v₁ i + c) (fun j ↦ v₂ j + c) = cnr v₁ v₂ := by
  rw [cnr_apply, cnr_apply, sampleMean_add_const, sampleMean_add_const, sampleStd_add_const,
    sampleStd_add_const]; ring_nf
/-- Positive scale invariance of `cnr`. -/
theorem cnr_smul_pos {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] {c : ℝ} (hc : 0 < c)
    (v₁ : κ₁ → ℝ) (v₂ : κ₂ → ℝ) :
    cnr (fun i ↦ c * v₁ i) (fun j ↦ c * v₂ j) = cnr v₁ v₂ := by
  rw [cnr_apply, cnr_apply, sampleMean_smul, sampleMean_smul,
    sampleStd_smul_of_nonneg hc.le, sampleStd_smul_of_nonneg hc.le,
    ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']
/-- SEALab $0.5\,\mathrm{g/cm^2}$ threshold partition $(\{p \mid d(p) < 0.5\},
\{p \mid 0.5 \le d(p)\})$. -/
noncomputable def sealabThreshPartition {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    Finset ι × Finset ι :=
  (Finset.univ.filter fun p ↦ d p < 0.5, Finset.univ.filter fun p ↦ 0.5 ≤ d p)
/-- Function-level unfolding of `sealabThreshPartition`. -/
lemma sealabThreshPartition_def {ι : Type*} [Fintype ι] : sealabThreshPartition (ι := ι) =
    fun d : ι → ℝ ↦ (Finset.univ.filter fun p ↦ d p < 0.5,
      Finset.univ.filter fun p ↦ 0.5 ≤ d p) := rfl
@[simp, grind =] lemma sealabThreshPartition_apply {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    sealabThreshPartition d =
      (Finset.univ.filter fun p ↦ d p < 0.5, Finset.univ.filter fun p ↦ 0.5 ≤ d p) := rfl
/-- Disjointness of `sealabThreshPartition`. -/
theorem disjoint_sealabThreshPartition {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    Disjoint (sealabThreshPartition d).1 (sealabThreshPartition d).2 := by
  rw [sealabThreshPartition_apply, Finset.disjoint_filter]; intro p _ h1 h2; linarith
/-- Union coverage of `sealabThreshPartition`. -/
theorem union_sealabThreshPartition {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (sealabThreshPartition d).1 ∪ (sealabThreshPartition d).2 = Finset.univ := by
  ext p; rw [sealabThreshPartition_apply]
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_ge (d p) 0.5⟩
/-- Contrast-to-noise ratio of `d : ι → ℝ` across two `Finset` regions `Ω₁, Ω₂ : Finset ι`. -/
noncomputable def cnrOn {ι : Type*} (d : ι → ℝ) (Ω₁ Ω₂ : Finset ι) : ℝ :=
  cnr (fun p : Ω₁ ↦ d p.1) (fun p : Ω₂ ↦ d p.1)
/-- Function-level unfolding of `cnrOn`. -/
lemma cnrOn_def {ι : Type*} (d : ι → ℝ) :
    cnrOn d = fun Ω₁ Ω₂ : Finset ι ↦ cnr (fun p : Ω₁ ↦ d p.1) (fun p : Ω₂ ↦ d p.1) := rfl
@[simp, grind =] lemma cnrOn_apply {ι : Type*} (d : ι → ℝ) (Ω₁ Ω₂ : Finset ι) :
    cnrOn d Ω₁ Ω₂ = cnr (fun p : Ω₁ ↦ d p.1) (fun p : Ω₂ ↦ d p.1) := rfl
private lemma sampleMean_subtype {ι : Type*} (d : ι → ℝ) (Ω : Finset ι) :
    sampleMean (fun p : Ω ↦ d p.1) = (∑ p ∈ Ω, d p) / (Ω.card : ℝ) := by
  rw [sampleMean_apply, Fintype.card_coe]; congr 1; exact Finset.sum_coe_sort Ω d
private lemma sampleVar_subtype {ι : Type*} (d : ι → ℝ) (Ω : Finset ι) :
    sampleVar (fun p : Ω ↦ d p.1) =
      (∑ p ∈ Ω, (d p - (∑ q ∈ Ω, d q) / (Ω.card : ℝ)) ^ 2) / (Ω.card : ℝ) := by
  rw [sampleVar_apply, sampleMean_subtype, Fintype.card_coe]; congr 1
  exact Finset.sum_coe_sort Ω (fun p ↦ (d p - (∑ q ∈ Ω, d q) / (Ω.card : ℝ)) ^ 2)
/-- Concrete `Fin 2 × Fin 2` witness demonstrating nontrivial `rmse`, `ssim`, `cnrOn` with
`sealabThreshPartition`, and `sealabGeometry.axisDist`. -/
theorem exists_metrics_and_axisDist_witness :
    ∃ (u u' : EuclideanSpace ℝ (Fin 2 × Fin 2)) (v w : Fin 1 → (Fin 2 × Fin 2 → ℝ)),
      rmse u u' 4 = 1 / 2 ∧ 0 < ssim 1 1 v w ∧ ssim 1 1 v w < 1 ∧
      cnrOn (WithLp.ofLp u) (sealabThreshPartition (WithLp.ofLp u)).1
        (sealabThreshPartition (WithLp.ofLp u)).2 = 11 / 3 ∧
      sealabGeometry.axisDist 44.4 0 = 19.2 := by
  let f : Fin 2 × Fin 2 → ℝ := fun p ↦
    if p.1 = 0 then (if p.2 = 0 then 0 else 1 / 4) else (if p.2 = 0 then 1 else 2)
  let g : Fin 2 × Fin 2 → ℝ := fun p ↦ f p + 1
  let u : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 f
  let u' : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 g
  have hmean_f : sampleMean f = 13 / 16 := by
    rw [sampleMean_apply, Fintype.sum_prod_type]; simp [f]; norm_num
  have hmean_g : sampleMean g = 29 / 16 := by
    rw [sampleMean_apply, Fintype.sum_prod_type]; simp [g, f]; norm_num
  have hvar_f : 0 ≤ sampleVar f := sampleVar_nonneg f
  have hcov : sampleCov f g = sampleVar f := by
    simp only [sampleCov_apply, sampleVar_apply, hmean_f, hmean_g]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [g]; ring
  have hvar_eq : sampleVar g = sampleVar f := sampleVar_add_const f 1
  have hden : 0 < (((13 / 16 : ℝ) ^ 2 + (29 / 16) ^ 2 + 1) * (sampleVar f + sampleVar f + 1)) :=
    mul_pos (by norm_num) (by linarith)
  refine ⟨u, u', (fun _ ↦ f), (fun _ ↦ g), ?_, ?_, ?_, ?_, ?_⟩
  · have hnorm : ‖u - u'‖ = 2 := by
      rw [EuclideanSpace.norm_eq, show (∑ i : Fin 2 × Fin 2, ‖(u - u') i‖ ^ 2) = 4 from by
        rw [Fintype.sum_prod_type]; simp [u, u', f, g]; norm_num,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [rmse_apply, hnorm]; norm_num
  · rw [ssim_apply, Fin.sum_univ_one, ssimBlock_apply, hmean_f, hmean_g, hcov, hvar_eq]
    exact div_pos (div_pos (mul_pos (by norm_num) (by linarith)) hden) (by norm_num)
  · rw [ssim_apply, Fin.sum_univ_one, ssimBlock_apply, hmean_f, hmean_g, hcov, hvar_eq,
      Nat.cast_one, div_one, div_lt_one hden,
      show sampleVar f + sampleVar f + 1 = 2 * sampleVar f + 1 by ring]
    exact mul_lt_mul_of_pos_right (by norm_num) (by linarith)
  · set Ω₁ : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}
    set Ω₂ : Finset (Fin 2 × Fin 2) := {(1, 0), (1, 1)}
    have h1 : (sealabThreshPartition (WithLp.ofLp u)).1 = Ω₁ := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [sealabThreshPartition_apply, Ω₁, u, f] <;> norm_num
    have h2 : (sealabThreshPartition (WithLp.ofLp u)).2 = Ω₂ := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [sealabThreshPartition_apply, Ω₂, u, f] <;> norm_num
    rw [cnrOn_apply, cnr_apply, h1, h2, sampleMean_subtype, sampleMean_subtype,
      sampleStd_apply, sampleStd_apply, sampleVar_subtype, sampleVar_subtype]
    have hm1 : (∑ p ∈ Ω₁, WithLp.ofLp u p) / (Ω₁.card : ℝ) = 1 / 8 := by simp [Ω₁, u, f]; norm_num
    have hm2 : (∑ p ∈ Ω₂, WithLp.ofLp u p) / (Ω₂.card : ℝ) = 3 / 2 := by simp [Ω₂, u, f]; norm_num
    have hv1 : (∑ p ∈ Ω₁, (WithLp.ofLp u p - (∑ q ∈ Ω₁, WithLp.ofLp u q) / (Ω₁.card : ℝ)) ^ 2) /
        (Ω₁.card : ℝ) = 1 / 64 := by simp [Ω₁, u, f]; norm_num
    have hv2 : (∑ p ∈ Ω₂, (WithLp.ofLp u p - (∑ q ∈ Ω₂, WithLp.ofLp u q) / (Ω₂.card : ℝ)) ^ 2) /
        (Ω₂.card : ℝ) = 1 / 4 := by simp [Ω₂, u, f]; norm_num
    rw [hv1, hv2, hm1, hm2,
      show Real.sqrt (1 / 64) = 1 / 8 from by
        rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show Real.sqrt (1 / 4) = 1 / 2 from by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  · rw [ConeBeamGeometry.axisDist_apply, show sealabGeometry.zSource = -59.2 from rfl,
      show sealabGeometry.zDetector = 70.3 from rfl,
      show (44.4 : ℝ) ^ 2 + (70.3 - -59.2) ^ 2 = (136.9 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
end QualityMetrics
end Papers.arxiv_2303_08292
