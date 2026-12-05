module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Grieshammer, Lukas Pflug, Michael
   Stingl, Andrian Uihlein, "The Continuous Stochastic Gradient Method: Part II -- Application
   and Numerics", arXiv:2303.12477 (v1), https://arxiv.org/abs/2303.12477v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Distributions.UniformSphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field

/-!
# Nanoparticle Design Color Model

Formalization of the physical and colorimetric forward model for nanoparticle paint-film
optimization under standard Lean axioms, covering:
1. The nonlinear CIE 1931 XYZ to CIELAB color space transformation and transfer function,
   including boundary value matching and global continuity at the piecewise threshold.
2. The Kubelka-Munk two-flux reflectance model augmented by the Saunderson interface
   correction, together with physical unit-interval bounds.
3. The core-shell and discrete dipole approximation (DDA) color design objectives, full integral
   tristimulus pipeline, weighted product outer norm, `3σ` truncation interval, and equal-mass
   quantile interval partitions.

## Source correspondence

From `main.tex`, Section 2:

* Section 2.1 (lines 149–182): `cieWhitePoint`, `cieEpsilon`, `cieKappa`, `cieLabTransfer`,
  `cieLabTransferSourceTypo`, `xyzToLab`, continuity at `t = ε`, and white-point normalization.
* Section 2.3 (lines 190–205): `kubelkaMunkOptical`, `kubelkaMunkReflectance`,
  `saundersonReflectance`, `defaultSaundersonRho0`, `defaultSaundersonRho1`, and `paintFilmXYZ`.
* Section 2.4 (lines 206–235): `coreShellDesignDomain`, `coreShellAveragedKS`,
  `coreShellColorObjective`, and `coreShellFullObjective`.
* Section 2.6 (lines 283–309): `threeSigmaInterval`, `equalMassQuantileGrid`,
  `apply_equalMassQuantileGrid`, and `measure_Ioc_equalMassQuantileGrid`.
* Section 2.8 (, lines 375–519): `ddaColorObjective`, `ddaOuterNorm`,
  `ddaInterpolateOptical`, `ddaDesignDomain`, `ddaSphereAveragedKS`, and `ddaFullObjective`.

## Formalization Notes

* Display equation for `f(t)` (`main.tex`, line 172) prints the
  piecewise guard `X̃ > ε` in place of `t > ε`; `cieLabTransfer` implements the standard CIE guard
  `t > ε`, while `cieLabTransferSourceTypo` records the literal expression.
-/

public section

namespace Papers.arxiv_2303_12477

open MeasureTheory ProbabilityTheory

/-! ### CIE 1931 XYZ to CIELAB Transformation -/

/-- Reference white point `(X_r, Y_r, Z_r)` in the CIE 1931 XYZ color space. -/
@[expose] noncomputable def cieWhitePoint : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![94.72528492, 100, 107.13012997]

theorem cieWhitePoint_def :
    cieWhitePoint = WithLp.toLp 2 ![94.72528492, 100, 107.13012997] := rfl

@[simp]
theorem cieWhitePoint_apply (i : Fin 3) :
    cieWhitePoint i = (![94.72528492, 100, 107.13012997] : Fin 3 → ℝ) i := rfl

theorem cieWhitePoint_zero : cieWhitePoint 0 = 94.72528492 := rfl

theorem cieWhitePoint_one : cieWhitePoint 1 = 100 := rfl

theorem cieWhitePoint_two : cieWhitePoint 2 = 107.13012997 := rfl

theorem cieWhitePoint_pos (i : Fin 3) : 0 < cieWhitePoint i := by
  fin_cases i <;> norm_num

/-- Standard CIE piecewise threshold parameter `ε = 216 / 24389 = (6 / 29)^3`. -/
@[expose] noncomputable def cieEpsilon : ℝ := 216 / 24389

theorem cieEpsilon_def : cieEpsilon = 216 / 24389 := rfl

theorem cieEpsilon_pos : 0 < cieEpsilon := by
  rw [cieEpsilon_def]
  norm_num

/-- Standard CIE linear-segment slope parameter `κ = 24389 / 27`. -/
@[expose] noncomputable def cieKappa : ℝ := 24389 / 27

theorem cieKappa_def : cieKappa = 24389 / 27 := rfl

theorem cieKappa_pos : 0 < cieKappa := by
  rw [cieKappa_def]
  norm_num

/-- Standard CIE nonlinear transfer function `f : ℝ → ℝ` with cube-root branch for `t > ε` and
affine branch `(κ * t + 16) / 116` for `t ≤ ε`. Note that the source display formula prints the
branch guard `X̃ > ε` in place of `t > ε`; `cieLabTransferSourceTypo` records that literal
expression alongside this standard definition. -/
@[expose] noncomputable def cieLabTransfer (t : ℝ) : ℝ :=
  if cieEpsilon < t then t ^ ((1 : ℝ) / 3) else (cieKappa * t + 16) / 116

theorem cieLabTransfer_def :
    cieLabTransfer = fun t ↦
      if cieEpsilon < t then t ^ ((1 : ℝ) / 3) else (cieKappa * t + 16) / 116 := rfl

@[simp]
theorem cieLabTransfer_apply (t : ℝ) :
    cieLabTransfer t =
      if cieEpsilon < t then t ^ ((1 : ℝ) / 3) else (cieKappa * t + 16) / 116 := rfl

theorem cieLabTransfer_of_gt {t : ℝ} (ht : cieEpsilon < t) :
    cieLabTransfer t = t ^ ((1 : ℝ) / 3) := by
  rw [cieLabTransfer_apply]
  exact ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)

theorem cieLabTransfer_of_le {t : ℝ} (ht : t ≤ cieEpsilon) :
    cieLabTransfer t = (cieKappa * t + 16) / 116 := by
  rw [cieLabTransfer_apply]
  exact ite_eq_right_iff.mpr (fun h ↦ ((not_lt.mpr ht) h).elim)

/-- Literal display expression from the source manuscript where the branch condition uses `X̃ > ε`
instead of `t > ε`. On the diagonal `xRel = t` it agrees with `cieLabTransfer`. -/
@[expose] noncomputable def cieLabTransferSourceTypo (xRel t : ℝ) : ℝ :=
  if cieEpsilon < xRel then t ^ ((1 : ℝ) / 3) else (cieKappa * t + 16) / 116

theorem cieLabTransferSourceTypo_def :
    cieLabTransferSourceTypo = fun xRel t ↦
      if cieEpsilon < xRel then t ^ ((1 : ℝ) / 3) else (cieKappa * t + 16) / 116 := rfl

@[simp]
theorem cieLabTransferSourceTypo_apply (xRel t : ℝ) :
    cieLabTransferSourceTypo xRel t =
      if cieEpsilon < xRel then t ^ ((1 : ℝ) / 3) else (cieKappa * t + 16) / 116 := rfl

theorem cieLabTransferSourceTypo_diag (t : ℝ) :
    cieLabTransferSourceTypo t t = cieLabTransfer t := rfl

/-- Exact cube-root identity `ε ^ (1 / 3) = 6 / 29` at the CIE threshold. -/
theorem cieEpsilon_rpow_third : cieEpsilon ^ ((1 : ℝ) / 3) = 6 / 29 := by
  have hbase : cieEpsilon = ((6 / 29 : ℝ) ^ (3 : ℕ)) := by
    rw [cieEpsilon_def]
    norm_num
  rw [hbase, ← Real.rpow_natCast (6 / 29 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Value of the CIE transfer function at the threshold `t = ε`. -/
theorem cieLabTransfer_at_epsilon : cieLabTransfer cieEpsilon = 6 / 29 := by
  rw [cieLabTransfer_of_le le_rfl, cieKappa_def, cieEpsilon_def]
  norm_num

theorem cieLabTransfer_zero : cieLabTransfer 0 = 4 / 29 := by
  rw [cieLabTransfer_of_le (le_of_lt cieEpsilon_pos), cieKappa_def]
  norm_num

theorem cieLabTransfer_one : cieLabTransfer 1 = 1 := by
  have hlt : cieEpsilon < 1 := by
    rw [cieEpsilon_def]
    norm_num
  rw [cieLabTransfer_of_gt hlt, Real.one_rpow]

/-- The CIE transfer function `cieLabTransfer` is globally continuous on `ℝ`, with both branches
matching at `t = cieEpsilon` with common value `6 / 29`. -/
theorem continuous_cieLabTransfer : Continuous cieLabTransfer := by
  have hpiece : Continuous (fun t : ℝ ↦
      if t ≤ cieEpsilon then (cieKappa * t + 16) / 116 else t ^ ((1 : ℝ) / 3)) := by
    refine continuous_if_le continuous_id continuous_const
      (((continuous_const.mul continuous_id).add continuous_const).div_const _).continuousOn
      ?_ (fun t ht ↦ ?_)
    · intro t ht
      have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le cieEpsilon_pos ht)
      exact (continuousAt_id.rpow_const (Or.inl ht_ne)).continuousWithinAt
    · subst ht
      rw [cieEpsilon_rpow_third, cieKappa_def, cieEpsilon_def]
      norm_num
  convert hpiece using 1
  ext t
  by_cases ht : t ≤ cieEpsilon
  · rw [cieLabTransfer_of_le ht, ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)]
  · have hgt : cieEpsilon < t := lt_of_not_ge ht
    rw [cieLabTransfer_of_gt hgt, ite_eq_right_iff.mpr (fun h ↦ (ht h).elim)]

/-- Nonlinear transformation `Ψ : ℝ³ → ℝ³` mapping CIE 1931 `(X, Y, Z)` tristimulus coordinates
to CIELAB `(L, a, b)` coordinates relative to `cieWhitePoint`. -/
@[expose] noncomputable def xyzToLab
    (xyz : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![116 * cieLabTransfer (xyz 1 / cieWhitePoint 1) - 16,
      500 * (cieLabTransfer (xyz 0 / cieWhitePoint 0) - cieLabTransfer (xyz 1 / cieWhitePoint 1)),
      200 * (cieLabTransfer (xyz 1 / cieWhitePoint 1) - cieLabTransfer (xyz 2 / cieWhitePoint 2))]

theorem xyzToLab_def :
    xyzToLab = fun xyz ↦ WithLp.toLp 2
      ![116 * cieLabTransfer (xyz 1 / cieWhitePoint 1) - 16,
        500 * (cieLabTransfer (xyz 0 / cieWhitePoint 0) -
          cieLabTransfer (xyz 1 / cieWhitePoint 1)),
        200 * (cieLabTransfer (xyz 1 / cieWhitePoint 1) -
          cieLabTransfer (xyz 2 / cieWhitePoint 2))] := rfl

@[simp]
theorem xyzToLab_apply (xyz : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    xyzToLab xyz i =
      (![116 * cieLabTransfer (xyz 1 / cieWhitePoint 1) - 16,
        500 * (cieLabTransfer (xyz 0 / cieWhitePoint 0) -
          cieLabTransfer (xyz 1 / cieWhitePoint 1)),
        200 * (cieLabTransfer (xyz 1 / cieWhitePoint 1) -
          cieLabTransfer (xyz 2 / cieWhitePoint 2))] : Fin 3 → ℝ) i := rfl

theorem xyzToLab_zero (xyz : EuclideanSpace ℝ (Fin 3)) :
    xyzToLab xyz 0 = 116 * cieLabTransfer (xyz 1 / cieWhitePoint 1) - 16 := rfl

theorem xyzToLab_one (xyz : EuclideanSpace ℝ (Fin 3)) :
    xyzToLab xyz 1 =
      500 * (cieLabTransfer (xyz 0 / cieWhitePoint 0) -
        cieLabTransfer (xyz 1 / cieWhitePoint 1)) := rfl

theorem xyzToLab_two (xyz : EuclideanSpace ℝ (Fin 3)) :
    xyzToLab xyz 2 =
      200 * (cieLabTransfer (xyz 1 / cieWhitePoint 1) -
        cieLabTransfer (xyz 2 / cieWhitePoint 2)) := rfl

/-- The CIE 1931 reference white point maps to CIELAB `(100, 0, 0)`. -/
theorem xyzToLab_whitePoint :
    xyzToLab cieWhitePoint = WithLp.toLp 2 ![100, 0, 0] := by
  ext i
  fin_cases i <;> simp [cieEpsilon_def] <;> norm_num

/-- The CIE 1931 XYZ to CIELAB color transformation is continuous on `ℝ³`. -/
theorem continuous_xyzToLab : Continuous xyzToLab := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hc (j : Fin 3) : Continuous (fun xyz : EuclideanSpace ℝ (Fin 3) ↦
      cieLabTransfer (xyz j / cieWhitePoint j)) :=
    continuous_cieLabTransfer.comp
      (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).div_const _)
  fin_cases i
  · exact (continuous_const.mul (hc 1)).sub continuous_const
  · exact continuous_const.mul ((hc 0).sub (hc 1))
  · exact continuous_const.mul ((hc 1).sub (hc 2))

/-! ### Kubelka-Munk Reflectance and Saunderson Correction -/

/-- Effective Kubelka-Munk absorption and scattering pair `(K, S) = (Abs, Sca * (1 - Geo))`
determined by single-particle absorption `abs`, scattering `sca`, and asymmetry factor `geo`. -/
@[expose] def kubelkaMunkOptical (abs sca geo : ℝ) : ℝ × ℝ :=
  (abs, sca * (1 - geo))

theorem kubelkaMunkOptical_def :
    kubelkaMunkOptical = fun abs sca geo ↦ (abs, sca * (1 - geo)) := rfl

@[simp]
theorem kubelkaMunkOptical_apply (abs sca geo : ℝ) :
    kubelkaMunkOptical abs sca geo = (abs, sca * (1 - geo)) := rfl

theorem kubelkaMunkOptical_fst_nonneg {abs sca geo : ℝ} (habs : 0 ≤ abs) :
    0 ≤ (kubelkaMunkOptical abs sca geo).1 := habs

theorem kubelkaMunkOptical_snd_pos {abs sca geo : ℝ} (hsca : 0 < sca) (hgeo : geo < 1) :
    0 < (kubelkaMunkOptical abs sca geo).2 :=
  mul_pos hsca (sub_pos.mpr hgeo)

/-- Kubelka-Munk diffuse reflectance `R_∞(K, S)` of an optically thick paint layer. -/
@[expose] noncomputable def kubelkaMunkReflectance (K S : ℝ) : ℝ :=
  1 + (8 / 3) * (K / S) - Real.sqrt (((8 / 3) * (K / S)) ^ 2 + (16 / 3) * (K / S))

theorem kubelkaMunkReflectance_def :
    kubelkaMunkReflectance = fun K S ↦
      1 + (8 / 3) * (K / S) - Real.sqrt (((8 / 3) * (K / S)) ^ 2 + (16 / 3) * (K / S)) := rfl

@[simp]
theorem kubelkaMunkReflectance_apply (K S : ℝ) :
    kubelkaMunkReflectance K S =
      1 + (8 / 3) * (K / S) - Real.sqrt (((8 / 3) * (K / S)) ^ 2 + (16 / 3) * (K / S)) := rfl

/-- Zero absorption (`K = 0`) produces unit Kubelka-Munk reflectance `R_∞(0, S) = 1`. -/
theorem kubelkaMunkReflectance_zero_left (S : ℝ) :
    kubelkaMunkReflectance 0 S = 1 := by
  simp [kubelkaMunkReflectance_apply]

/-- For `K ≥ 0` and `S > 0`, the Kubelka-Munk reflectance is strictly positive. -/
theorem kubelkaMunkReflectance_pos {K S : ℝ} (hK : 0 ≤ K) (hS : 0 < S) :
    0 < kubelkaMunkReflectance K S := by
  rw [kubelkaMunkReflectance_apply, sub_pos]
  have hx : 0 ≤ K / S := div_nonneg hK (le_of_lt hS)
  have h1 : 0 ≤ 1 + (8 / 3) * (K / S) := by linarith
  have hsq : ((8 / 3) * (K / S)) ^ 2 + (16 / 3) * (K / S) < (1 + (8 / 3) * (K / S)) ^ 2 := by
    nlinarith
  exact (Real.sqrt_lt_sqrt_iff_of_pos (by nlinarith)).mpr hsq |>.trans_eq (Real.sqrt_sq h1)

/-- For `K ≥ 0` and `S > 0`, the Kubelka-Munk reflectance is nonnegative. -/
theorem kubelkaMunkReflectance_nonneg {K S : ℝ} (hK : 0 ≤ K) (hS : 0 < S) :
    0 ≤ kubelkaMunkReflectance K S :=
  le_of_lt (kubelkaMunkReflectance_pos hK hS)

/-- For `K ≥ 0` and `S > 0`, the Kubelka-Munk reflectance is bounded above by `1`. -/
theorem kubelkaMunkReflectance_le_one {K S : ℝ} (hK : 0 ≤ K) (hS : 0 < S) :
    kubelkaMunkReflectance K S ≤ 1 := by
  rw [kubelkaMunkReflectance_apply]
  have hx : 0 ≤ K / S := div_nonneg hK (le_of_lt hS)
  have h8 : 0 ≤ (8 / 3) * (K / S) := by linarith
  have hsq : ((8 / 3) * (K / S)) ^ 2 ≤ ((8 / 3) * (K / S)) ^ 2 + (16 / 3) * (K / S) := by
    linarith
  have hroot : (8 / 3) * (K / S) ≤ Real.sqrt (((8 / 3) * (K / S)) ^ 2 + (16 / 3) * (K / S)) := by
    calc (8 / 3) * (K / S) = Real.sqrt (((8 / 3) * (K / S)) ^ 2) := (Real.sqrt_sq h8).symm
      _ ≤ Real.sqrt (((8 / 3) * (K / S)) ^ 2 + (16 / 3) * (K / S)) := Real.sqrt_le_sqrt hsq
  linarith

/-- For strictly positive absorption `K > 0` and scattering `S > 0`, the Kubelka-Munk
reflectance is strictly less than `1`. -/
theorem kubelkaMunkReflectance_lt_one {K S : ℝ} (hK : 0 < K) (hS : 0 < S) :
    kubelkaMunkReflectance K S < 1 := by
  rw [kubelkaMunkReflectance_apply]
  have hx : 0 < K / S := div_pos hK hS
  have h8 : 0 ≤ (8 / 3) * (K / S) := by linarith
  have hsq : ((8 / 3) * (K / S)) ^ 2 < ((8 / 3) * (K / S)) ^ 2 + (16 / 3) * (K / S) := by
    linarith
  have hroot : (8 / 3) * (K / S) < Real.sqrt (((8 / 3) * (K / S)) ^ 2 + (16 / 3) * (K / S)) := by
    calc (8 / 3) * (K / S) = Real.sqrt (((8 / 3) * (K / S)) ^ 2) := (Real.sqrt_sq h8).symm
      _ < Real.sqrt (((8 / 3) * (K / S)) ^ 2 + (16 / 3) * (K / S)) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith

/-- Saunderson boundary-reflection correction mapping bulk reflectance `R_inf` to apparent
paint-film reflectance under external/internal interface reflection coefficients `ρ₀, ρ₁`. -/
@[expose] noncomputable def saundersonReflectance (ρ₀ ρ₁ R_inf : ℝ) : ℝ :=
  ((1 - ρ₀ - ρ₁) * R_inf + ρ₀) / (1 - ρ₁ * R_inf)

theorem saundersonReflectance_def :
    saundersonReflectance = fun ρ₀ ρ₁ R_inf ↦
      ((1 - ρ₀ - ρ₁) * R_inf + ρ₀) / (1 - ρ₁ * R_inf) := rfl

@[simp]
theorem saundersonReflectance_apply (ρ₀ ρ₁ R_inf : ℝ) :
    saundersonReflectance ρ₀ ρ₁ R_inf =
      ((1 - ρ₀ - ρ₁) * R_inf + ρ₀) / (1 - ρ₁ * R_inf) := rfl

/-- Default external interface reflectance coefficient `ρ₀ = 0.04` used for the paint film. -/
@[expose] noncomputable def defaultSaundersonRho0 : ℝ := 0.04

theorem defaultSaundersonRho0_def : defaultSaundersonRho0 = 0.04 := rfl

/-- Default internal interface reflectance coefficient `ρ₁ = 0.6` used for the paint film. -/
@[expose] noncomputable def defaultSaundersonRho1 : ℝ := 0.6

theorem defaultSaundersonRho1_def : defaultSaundersonRho1 = 0.6 := rfl

theorem defaultSaunderson_params_valid :
    0 ≤ defaultSaundersonRho0 ∧ 0 ≤ defaultSaundersonRho1 ∧
      defaultSaundersonRho0 + defaultSaundersonRho1 ≤ 1 ∧ defaultSaundersonRho1 < 1 := by
  rw [defaultSaundersonRho0_def, defaultSaundersonRho1_def]
  norm_num

/-- Under `0 ≤ ρ₁ < 1` and `R_inf ≤ 1`, the Saunderson denominator `1 - ρ₁ * R_inf` is strictly
positive. -/
theorem saundersonDenom_pos {ρ₁ R_inf : ℝ}
    (hρ₁_nonneg : 0 ≤ ρ₁) (hρ₁_lt : ρ₁ < 1) (hR_le : R_inf ≤ 1) :
    0 < 1 - ρ₁ * R_inf := by
  have hmul : ρ₁ * R_inf ≤ ρ₁ * 1 := mul_le_mul_of_nonneg_left hR_le hρ₁_nonneg
  linarith

/-- Under `0 ≤ ρ₁ < 1` and `R_inf ≤ 1`, the Saunderson denominator `1 - ρ₁ * R_inf` is nonzero. -/
theorem saundersonDenom_ne_zero {ρ₁ R_inf : ℝ}
    (hρ₁_nonneg : 0 ≤ ρ₁) (hρ₁_lt : ρ₁ < 1) (hR_le : R_inf ≤ 1) :
    1 - ρ₁ * R_inf ≠ 0 :=
  ne_of_gt (saundersonDenom_pos hρ₁_nonneg hρ₁_lt hR_le)

/-- Under standard interface bounds `0 ≤ ρ₀`, `0 ≤ ρ₁`, `ρ₀ + ρ₁ ≤ 1`, `ρ₁ < 1`, and
`0 ≤ R_inf ≤ 1`, the Saunderson-corrected reflectance is nonnegative. -/
theorem saundersonReflectance_nonneg {ρ₀ ρ₁ R_inf : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) (hsum : ρ₀ + ρ₁ ≤ 1) (hρ₁_lt : ρ₁ < 1)
    (hR₀ : 0 ≤ R_inf) (hR₁ : R_inf ≤ 1) :
    0 ≤ saundersonReflectance ρ₀ ρ₁ R_inf := by
  rw [saundersonReflectance_apply]
  refine div_nonneg ?_ (le_of_lt (saundersonDenom_pos hρ₁ hρ₁_lt hR₁))
  have hcoeff : 0 ≤ 1 - ρ₀ - ρ₁ := by linarith
  have hprod : 0 ≤ (1 - ρ₀ - ρ₁) * R_inf := mul_nonneg hcoeff hR₀
  linarith

/-- Under `ρ₀ ≤ 1`, `0 ≤ ρ₁ < 1`, and `R_inf ≤ 1`, the Saunderson-corrected reflectance is
bounded above by `1`. -/
theorem saundersonReflectance_le_one {ρ₀ ρ₁ R_inf : ℝ}
    (hρ₀ : ρ₀ ≤ 1) (hρ₁ : 0 ≤ ρ₁) (hρ₁_lt : ρ₁ < 1) (hR₁ : R_inf ≤ 1) :
    saundersonReflectance ρ₀ ρ₁ R_inf ≤ 1 := by
  rw [saundersonReflectance_apply]
  have hden : 0 < 1 - ρ₁ * R_inf := saundersonDenom_pos hρ₁ hρ₁_lt hR₁
  rw [div_le_one hden]
  have hprod : 0 ≤ (1 - ρ₀) * (1 - R_inf) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Combining Kubelka-Munk reflectance with the Saunderson correction preserves `[0, 1]` whenever
`K ≥ 0`, `S > 0`, and `(ρ₀, ρ₁)` satisfy the standard interface bounds. -/
theorem saundersonReflectance_kubelkaMunk_mem_Icc {ρ₀ ρ₁ K S : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) (hsum : ρ₀ + ρ₁ ≤ 1) (hρ₁_lt : ρ₁ < 1)
    (hK : 0 ≤ K) (hS : 0 < S) :
    saundersonReflectance ρ₀ ρ₁ (kubelkaMunkReflectance K S) ∈ Set.Icc 0 1 := by
  have hR₀ : 0 ≤ kubelkaMunkReflectance K S := kubelkaMunkReflectance_nonneg hK hS
  have hR₁ : kubelkaMunkReflectance K S ≤ 1 := kubelkaMunkReflectance_le_one hK hS
  have hρ₀_le : ρ₀ ≤ 1 := by linarith
  exact ⟨saundersonReflectance_nonneg hρ₀ hρ₁ hsum hρ₁_lt hR₀ hR₁,
    saundersonReflectance_le_one hρ₀_le hρ₁ hρ₁_lt hR₁⟩

/-! ### Core-Shell and DDA Color Objectives and Weighted Outer Norm -/

/-- Bright-red color objective `(1 / 20) * L + (19 / 20) * a` for radially symmetric core-shell
nanoparticle design optimization. -/
@[expose] noncomputable def coreShellColorObjective (lab : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 20 : ℝ) * lab 0 + (19 / 20 : ℝ) * lab 1

theorem coreShellColorObjective_def :
    coreShellColorObjective = fun lab ↦ (1 / 20 : ℝ) * lab 0 + (19 / 20 : ℝ) * lab 1 := rfl

@[simp]
theorem coreShellColorObjective_apply (lab : EuclideanSpace ℝ (Fin 3)) :
    coreShellColorObjective lab = (1 / 20 : ℝ) * lab 0 + (19 / 20 : ℝ) * lab 1 := rfl

theorem coreShellColorObjective_whitePoint :
    coreShellColorObjective (xyzToLab cieWhitePoint) = 5 := by
  rw [xyzToLab_whitePoint]
  simp [coreShellColorObjective_apply]
  norm_num

/-- Balanced lightness-redness color objective `(1 / 2) * L + (1 / 2) * a` for arbitrary-shape
discrete dipole approximation (DDA) nanoparticle optimization. -/
@[expose] noncomputable def ddaColorObjective (lab : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * lab 0 + (1 / 2 : ℝ) * lab 1

theorem ddaColorObjective_def :
    ddaColorObjective = fun lab ↦ (1 / 2 : ℝ) * lab 0 + (1 / 2 : ℝ) * lab 1 := rfl

@[simp]
theorem ddaColorObjective_apply (lab : EuclideanSpace ℝ (Fin 3)) :
    ddaColorObjective lab = (1 / 2 : ℝ) * lab 0 + (1 / 2 : ℝ) * lab 1 := rfl

theorem ddaColorObjective_whitePoint :
    ddaColorObjective (xyzToLab cieWhitePoint) = 50 := by
  rw [xyzToLab_whitePoint]
  simp [ddaColorObjective_apply]
  norm_num

/-- Weighted product outer norm `c_u * ‖u‖ + c_λ * ‖λ‖ + c_ν * ‖ν‖` on `U × Λ × 𝕊²` used to
compute nearest-neighbor integration weights in the DDA setting. -/
@[expose] noncomputable def ddaOuterNorm {E_u E_lam E_nu : Type*}
    [Norm E_u] [Norm E_lam] [Norm E_nu]
    (c_u c_lam c_nu : ℝ) (u : E_u) (lam : E_lam) (nu : E_nu) : ℝ :=
  c_u * ‖u‖ + c_lam * ‖lam‖ + c_nu * ‖nu‖

theorem ddaOuterNorm_def {E_u E_lam E_nu : Type*} [Norm E_u] [Norm E_lam] [Norm E_nu] :
    (ddaOuterNorm : ℝ → ℝ → ℝ → E_u → E_lam → E_nu → ℝ) =
      fun c_u c_lam c_nu u lam nu ↦ c_u * ‖u‖ + c_lam * ‖lam‖ + c_nu * ‖nu‖ := rfl

@[simp]
theorem ddaOuterNorm_apply {E_u E_lam E_nu : Type*} [Norm E_u] [Norm E_lam] [Norm E_nu]
    (c_u c_lam c_nu : ℝ) (u : E_u) (lam : E_lam) (nu : E_nu) :
    ddaOuterNorm c_u c_lam c_nu u lam nu = c_u * ‖u‖ + c_lam * ‖lam‖ + c_nu * ‖nu‖ := rfl

theorem ddaOuterNorm_zero {E_u E_lam E_nu : Type*}
    [SeminormedAddCommGroup E_u] [SeminormedAddCommGroup E_lam] [SeminormedAddCommGroup E_nu]
    (c_u c_lam c_nu : ℝ) :
    ddaOuterNorm c_u c_lam c_nu (0 : E_u) (0 : E_lam) (0 : E_nu) = 0 := by
  simp [ddaOuterNorm_apply]

theorem ddaOuterNorm_nonneg {E_u E_lam E_nu : Type*}
    [SeminormedAddCommGroup E_u] [SeminormedAddCommGroup E_lam] [SeminormedAddCommGroup E_nu]
    {c_u c_lam c_nu : ℝ} (hu : 0 ≤ c_u) (hlam : 0 ≤ c_lam) (hnu : 0 ≤ c_nu)
    (u : E_u) (lam : E_lam) (nu : E_nu) :
    0 ≤ ddaOuterNorm c_u c_lam c_nu u lam nu := by
  rw [ddaOuterNorm_apply]
  exact add_nonneg
    (add_nonneg (mul_nonneg hu (norm_nonneg u)) (mul_nonneg hlam (norm_nonneg lam)))
    (mul_nonneg hnu (norm_nonneg nu))

theorem ddaOuterNorm_add_le {E_u E_lam E_nu : Type*}
    [SeminormedAddCommGroup E_u] [SeminormedAddCommGroup E_lam] [SeminormedAddCommGroup E_nu]
    {c_u c_lam c_nu : ℝ} (hu : 0 ≤ c_u) (hlam : 0 ≤ c_lam) (hnu : 0 ≤ c_nu)
    (u₁ u₂ : E_u) (lam₁ lam₂ : E_lam) (nu₁ nu₂ : E_nu) :
    ddaOuterNorm c_u c_lam c_nu (u₁ + u₂) (lam₁ + lam₂) (nu₁ + nu₂) ≤
      ddaOuterNorm c_u c_lam c_nu u₁ lam₁ nu₁ + ddaOuterNorm c_u c_lam c_nu u₂ lam₂ nu₂ := by
  rw [ddaOuterNorm_apply, ddaOuterNorm_apply, ddaOuterNorm_apply]
  have h1 : c_u * ‖u₁ + u₂‖ ≤ c_u * (‖u₁‖ + ‖u₂‖) :=
    mul_le_mul_of_nonneg_left (norm_add_le u₁ u₂) hu
  have h2 : c_lam * ‖lam₁ + lam₂‖ ≤ c_lam * (‖lam₁‖ + ‖lam₂‖) :=
    mul_le_mul_of_nonneg_left (norm_add_le lam₁ lam₂) hlam
  have h3 : c_nu * ‖nu₁ + nu₂‖ ≤ c_nu * (‖nu₁‖ + ‖nu₂‖) :=
    mul_le_mul_of_nonneg_left (norm_add_le nu₁ nu₂) hnu
  linarith

theorem ddaOuterNorm_smul {E_u E_lam E_nu : Type*}
    [SeminormedAddCommGroup E_u] [SeminormedAddCommGroup E_lam] [SeminormedAddCommGroup E_nu]
    [NormedSpace ℝ E_u] [NormedSpace ℝ E_lam] [NormedSpace ℝ E_nu]
    (c_u c_lam c_nu r : ℝ) (u : E_u) (lam : E_lam) (nu : E_nu) :
    ddaOuterNorm c_u c_lam c_nu (r • u) (r • lam) (r • nu) =
      |r| * ddaOuterNorm c_u c_lam c_nu u lam nu := by
  rw [ddaOuterNorm_apply, ddaOuterNorm_apply, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs]
  ring

theorem ddaOuterNorm_neg {E_u E_lam E_nu : Type*}
    [SeminormedAddCommGroup E_u] [SeminormedAddCommGroup E_lam] [SeminormedAddCommGroup E_nu]
    (c_u c_lam c_nu : ℝ) (u : E_u) (lam : E_lam) (nu : E_nu) :
    ddaOuterNorm c_u c_lam c_nu (-u) (-lam) (-nu) =
      ddaOuterNorm c_u c_lam c_nu u lam nu := by
  simp [ddaOuterNorm_apply]

theorem ddaOuterNorm_eq_zero_iff {E_u E_lam E_nu : Type*}
    [NormedAddCommGroup E_u] [NormedAddCommGroup E_lam] [NormedAddCommGroup E_nu]
    {c_u c_lam c_nu : ℝ} (hu : 0 < c_u) (hlam : 0 < c_lam) (hnu : 0 < c_nu)
    (u : E_u) (lam : E_lam) (nu : E_nu) :
    ddaOuterNorm c_u c_lam c_nu u lam nu = 0 ↔ u = 0 ∧ lam = 0 ∧ nu = 0 := by
  constructor
  · intro h
    rw [ddaOuterNorm_apply] at h
    have h1 : 0 ≤ c_u * ‖u‖ := mul_nonneg (le_of_lt hu) (norm_nonneg u)
    have h2 : 0 ≤ c_lam * ‖lam‖ := mul_nonneg (le_of_lt hlam) (norm_nonneg lam)
    have h3 : 0 ≤ c_nu * ‖nu‖ := mul_nonneg (le_of_lt hnu) (norm_nonneg nu)
    have hu0 : c_u * ‖u‖ = 0 := by linarith
    have hlam0 : c_lam * ‖lam‖ = 0 := by linarith
    have hnu0 : c_nu * ‖nu‖ = 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · exact norm_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_left (ne_of_gt hu))
    · exact norm_eq_zero.mp ((mul_eq_zero.mp hlam0).resolve_left (ne_of_gt hlam))
    · exact norm_eq_zero.mp ((mul_eq_zero.mp hnu0).resolve_left (ne_of_gt hnu))
  · rintro ⟨rfl, rfl, rfl⟩
    exact ddaOuterNorm_zero c_u c_lam c_nu

/-! ### Full Integral Tristimulus Pipeline, Core-Shell/DDA Objectives, and Quantile Partitions -/

/-- Full integral CIE 1931 `(X, Y, Z)` tristimulus vector obtained by integrating the color
matching functions `cmfX, cmfY, cmfZ : ℝ → ℝ` against the Saunderson-corrected Kubelka-Munk
reflectance over the visible wavelength spectrum `Λ : Set ℝ`. -/
@[expose] noncomputable def paintFilmXYZ
    (Λ : Set ℝ) (cmfX cmfY cmfZ : ℝ → ℝ) (ρ₀ ρ₁ : ℝ)
    (K S : ℝ → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let R_app : ℝ → ℝ := fun lam ↦
    saundersonReflectance ρ₀ ρ₁ (kubelkaMunkReflectance (K lam) (S lam))
  WithLp.toLp 2
    ![∫ lam in Λ, cmfX lam * R_app lam,
      ∫ lam in Λ, cmfY lam * R_app lam,
      ∫ lam in Λ, cmfZ lam * R_app lam]

theorem paintFilmXYZ_def
    (Λ : Set ℝ) (cmfX cmfY cmfZ : ℝ → ℝ) (ρ₀ ρ₁ : ℝ) (K S : ℝ → ℝ) :
    paintFilmXYZ Λ cmfX cmfY cmfZ ρ₀ ρ₁ K S =
      let R_app : ℝ → ℝ := fun lam ↦
        saundersonReflectance ρ₀ ρ₁ (kubelkaMunkReflectance (K lam) (S lam))
      WithLp.toLp 2
        ![∫ lam in Λ, cmfX lam * R_app lam,
          ∫ lam in Λ, cmfY lam * R_app lam,
          ∫ lam in Λ, cmfZ lam * R_app lam] := rfl

@[simp]
theorem paintFilmXYZ_apply
    (Λ : Set ℝ) (cmfX cmfY cmfZ : ℝ → ℝ) (ρ₀ ρ₁ : ℝ) (K S : ℝ → ℝ) (i : Fin 3) :
    paintFilmXYZ Λ cmfX cmfY cmfZ ρ₀ ρ₁ K S i =
      (![∫ lam in Λ,
          cmfX lam * saundersonReflectance ρ₀ ρ₁ (kubelkaMunkReflectance (K lam) (S lam)),
        ∫ lam in Λ,
          cmfY lam * saundersonReflectance ρ₀ ρ₁ (kubelkaMunkReflectance (K lam) (S lam)),
        ∫ lam in Λ,
          cmfZ lam * saundersonReflectance ρ₀ ρ₁ (kubelkaMunkReflectance (K lam) (S lam))] :
        Fin 3 → ℝ) i := rfl

/-- Core-shell design space `[1, 75] × [1, 250] ⊆ ℝ × ℝ` representing core radius `R ∈ [1, 75]`
and outer hematite shell thickness `d ∈ [1, 250]` (in nanometers). -/
@[expose] def coreShellDesignDomain : Set (ℝ × ℝ) :=
  Set.Icc (1 : ℝ) 75 ×ˢ Set.Icc (1 : ℝ) 250

theorem coreShellDesignDomain_def :
    coreShellDesignDomain = Set.Icc (1 : ℝ) 75 ×ˢ Set.Icc (1 : ℝ) 250 := rfl

@[simp]
theorem mem_coreShellDesignDomain_iff {u : ℝ × ℝ} :
    u ∈ coreShellDesignDomain ↔ u.1 ∈ Set.Icc (1 : ℝ) 75 ∧ u.2 ∈ Set.Icc (1 : ℝ) 250 :=
  Iff.rfl

/-- Distribution-averaged Kubelka-Munk coefficients `(K(u, λ), S(u, λ))` for radially symmetric
core-shell nanoparticles under manufacturing size distribution `μ_u` on `Ω`. -/
@[expose] noncomputable def coreShellAveragedKS
    (Ω : Set (ℝ × ℝ)) (μ_u : MeasureTheory.Measure (ℝ × ℝ))
    (abs sca geo : ℝ × ℝ → ℝ → ℝ) (lam : ℝ) : ℝ × ℝ :=
  (∫ p in Ω, abs p lam ∂μ_u,
   ∫ p in Ω, sca p lam * (1 - geo p lam) ∂μ_u)

theorem coreShellAveragedKS_def
    (Ω : Set (ℝ × ℝ)) (μ_u : MeasureTheory.Measure (ℝ × ℝ))
    (abs sca geo : ℝ × ℝ → ℝ → ℝ) (lam : ℝ) :
    coreShellAveragedKS Ω μ_u abs sca geo lam =
      (∫ p in Ω, abs p lam ∂μ_u,
       ∫ p in Ω, sca p lam * (1 - geo p lam) ∂μ_u) := rfl

@[simp]
theorem coreShellAveragedKS_apply
    (Ω : Set (ℝ × ℝ)) (μ_u : MeasureTheory.Measure (ℝ × ℝ))
    (abs sca geo : ℝ × ℝ → ℝ → ℝ) (lam : ℝ) :
    coreShellAveragedKS Ω μ_u abs sca geo lam =
      (∫ p in Ω, abs p lam ∂μ_u,
       ∫ p in Ω, sca p lam * (1 - geo p lam) ∂μ_u) := rfl

/-- Full core-shell paint-film objective `(1 / 20) * L(u) + (19 / 20) * a(u)` composed from
averaged Mie optical coefficients, Kubelka-Munk/Saunderson reflectance, spectral integration over
`Λ`, and the CIELAB transformation. -/
@[expose] noncomputable def coreShellFullObjective
    (Λ : Set ℝ) (cmfX cmfY cmfZ : ℝ → ℝ) (ρ₀ ρ₁ : ℝ)
    (Ω : Set (ℝ × ℝ)) (μ_u : ℝ × ℝ → MeasureTheory.Measure (ℝ × ℝ))
    (abs sca geo : ℝ × ℝ → ℝ → ℝ) (u : ℝ × ℝ) : ℝ :=
  coreShellColorObjective
    (xyzToLab
      (paintFilmXYZ Λ cmfX cmfY cmfZ ρ₀ ρ₁
        (fun lam ↦ (coreShellAveragedKS Ω (μ_u u) abs sca geo lam).1)
        (fun lam ↦ (coreShellAveragedKS Ω (μ_u u) abs sca geo lam).2)))

theorem coreShellFullObjective_def
    (Λ : Set ℝ) (cmfX cmfY cmfZ : ℝ → ℝ) (ρ₀ ρ₁ : ℝ)
    (Ω : Set (ℝ × ℝ)) (μ_u : ℝ × ℝ → MeasureTheory.Measure (ℝ × ℝ))
    (abs sca geo : ℝ × ℝ → ℝ → ℝ) (u : ℝ × ℝ) :
    coreShellFullObjective Λ cmfX cmfY cmfZ ρ₀ ρ₁ Ω μ_u abs sca geo u =
      coreShellColorObjective
        (xyzToLab
          (paintFilmXYZ Λ cmfX cmfY cmfZ ρ₀ ρ₁
            (fun lam ↦ (coreShellAveragedKS Ω (μ_u u) abs sca geo lam).1)
            (fun lam ↦ (coreShellAveragedKS Ω (μ_u u) abs sca geo lam).2))) := rfl

/-- Linear material-interpolation rule `(1 - t) * p_water + t * p_hematite` for intermediate
volume-fraction cells `t ∈ [0, 1]` in the discrete dipole approximation (DDA) model. -/
@[expose] def ddaInterpolateOptical (pWater pHematite t : ℝ) : ℝ :=
  (1 - t) * pWater + t * pHematite

theorem ddaInterpolateOptical_def (pWater pHematite t : ℝ) :
    ddaInterpolateOptical pWater pHematite t = (1 - t) * pWater + t * pHematite := rfl

@[simp]
theorem ddaInterpolateOptical_apply (pWater pHematite t : ℝ) :
    ddaInterpolateOptical pWater pHematite t = (1 - t) * pWater + t * pHematite := rfl

theorem ddaInterpolateOptical_zero (pWater pHematite : ℝ) :
    ddaInterpolateOptical pWater pHematite 0 = pWater := by
  simp [ddaInterpolateOptical_apply]

theorem ddaInterpolateOptical_one (pWater pHematite : ℝ) :
    ddaInterpolateOptical pWater pHematite 1 = pHematite := by
  simp [ddaInterpolateOptical_apply]

/-- DDA design box `[0, 1]^{n₀}` in `EuclideanSpace ℝ (Fin n₀)` representing relative hematite
volume fractions across `n₀` dipole cells. -/
@[expose] def ddaDesignDomain (n₀ : ℕ) : Set (EuclideanSpace ℝ (Fin n₀)) :=
  {u | ∀ i : Fin n₀, u i ∈ Set.Icc (0 : ℝ) 1}

theorem ddaDesignDomain_def (n₀ : ℕ) :
    ddaDesignDomain n₀ = {u | ∀ i : Fin n₀, u i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp]
theorem mem_ddaDesignDomain_iff {n₀ : ℕ} {u : EuclideanSpace ℝ (Fin n₀)} :
    u ∈ ddaDesignDomain n₀ ↔ ∀ i : Fin n₀, u i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Orientation-averaged Kubelka-Munk coefficients `(K(u, λ), S(u, λ))` for an arbitrary-shape
DDA nanoparticle averaged against the normalized uniform surface measure on `𝕊² ⊆ ℝ³`. -/
@[expose] noncomputable def ddaSphereAveragedKS {n₀ : ℕ}
    (abs sca geo :
      EuclideanSpace ℝ (Fin n₀) → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (u : EuclideanSpace ℝ (Fin n₀)) (lam : ℝ) : ℝ × ℝ :=
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  (∫ nu, abs u lam nu ∂σ,
   ∫ nu, sca u lam nu * (1 - geo u lam nu) ∂σ)

theorem ddaSphereAveragedKS_def {n₀ : ℕ}
    (abs sca geo :
      EuclideanSpace ℝ (Fin n₀) → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (u : EuclideanSpace ℝ (Fin n₀)) (lam : ℝ) :
    ddaSphereAveragedKS abs sca geo u lam =
      let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      (∫ nu, abs u lam nu ∂σ,
       ∫ nu, sca u lam nu * (1 - geo u lam nu) ∂σ) := rfl

/-- Full DDA paint-film objective `(1 / 2) * L(u) + (1 / 2) * a(u)` composed from
orientation-averaged DDA optical coefficients, Kubelka-Munk/Saunderson reflectance, spectral
integration over `Λ`, and the CIELAB transformation. -/
@[expose] noncomputable def ddaFullObjective {n₀ : ℕ}
    (Λ : Set ℝ) (cmfX cmfY cmfZ : ℝ → ℝ) (ρ₀ ρ₁ : ℝ)
    (abs sca geo :
      EuclideanSpace ℝ (Fin n₀) → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (u : EuclideanSpace ℝ (Fin n₀)) : ℝ :=
  ddaColorObjective
    (xyzToLab
      (paintFilmXYZ Λ cmfX cmfY cmfZ ρ₀ ρ₁
        (fun lam ↦ (ddaSphereAveragedKS abs sca geo u lam).1)
        (fun lam ↦ (ddaSphereAveragedKS abs sca geo u lam).2)))

theorem ddaFullObjective_def {n₀ : ℕ}
    (Λ : Set ℝ) (cmfX cmfY cmfZ : ℝ → ℝ) (ρ₀ ρ₁ : ℝ)
    (abs sca geo :
      EuclideanSpace ℝ (Fin n₀) → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (u : EuclideanSpace ℝ (Fin n₀)) :
    ddaFullObjective Λ cmfX cmfY cmfZ ρ₀ ρ₁ abs sca geo u =
      ddaColorObjective
        (xyzToLab
          (paintFilmXYZ Λ cmfX cmfY cmfZ ρ₀ ρ₁
            (fun lam ↦ (ddaSphereAveragedKS abs sca geo u lam).1)
            (fun lam ↦ (ddaSphereAveragedKS abs sca geo u lam).2))) := rfl

/-- Equal-mass quantile grid points `q_k = genInvCdf F (k / m)` (`0 ≤ k ≤ m`) used to partition
a univariate distribution into `m` intervals of probability mass `1 / m`. -/
@[expose] noncomputable def equalMassQuantileGrid (F : ℝ → ℝ) (m k : ℕ) : ℝ :=
  ProbabilityTheory.genInvCdf F ((k : ℝ) / (m : ℝ))

theorem equalMassQuantileGrid_def (F : ℝ → ℝ) (m k : ℕ) :
    equalMassQuantileGrid F m k = ProbabilityTheory.genInvCdf F ((k : ℝ) / (m : ℝ)) := rfl

/-- For a continuous cumulative distribution function `F` (`IsCdf F`) and `0 < k < m`, the `k`-th
quantile grid point `equalMassQuantileGrid F m k` satisfies `F (q_k) = k / m`. -/
theorem apply_equalMassQuantileGrid {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F)
    (hF_cont : Continuous F) {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    F (equalMassQuantileGrid F m k) = (k : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.zero_lt_of_lt hkm)
  have hu0 : 0 < (k : ℝ) / (m : ℝ) := div_pos (Nat.cast_pos.2 hk0) hm_pos
  have hu1 : (k : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).2 (Nat.cast_lt.2 hkm)
  exact hF.apply_genInvCdf hF_cont hu0 hu1

/-- For a continuous cumulative distribution function `F` (`IsCdf F`) and `1 ≤ k` with
`k + 1 < m`, the interior quantile cell `(q_k, q_{k+1}]` has probability mass `1 / m` under
the induced Stieltjes measure. -/
theorem measure_Ioc_equalMassQuantileGrid {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F)
    (hF_cont : Continuous F) {m k : ℕ} (hk0 : 0 < k) (hkm : k + 1 < m) :
    hF.toStieltjesFunction.measure.real
      (Set.Ioc (equalMassQuantileGrid F m k) (equalMassQuantileGrid F m (k + 1))) =
      1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hle : equalMassQuantileGrid F m k ≤ equalMassQuantileGrid F m (k + 1) := by
    refine hF.genInvCdf_mono (div_pos (Nat.cast_pos.2 hk0) hm_pos) ?_
      ((div_lt_one hm_pos).2 (Nat.cast_lt.2 hkm))
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ k)) hm_pos.le
  rw [MeasureTheory.Measure.real,
    hF.toStieltjesFunction.measure_Ioc (equalMassQuantileGrid F m k)
      (equalMassQuantileGrid F m (k + 1)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hF.toStieltjesFunction.mono hle)),
    hF.coe_toStieltjesFunction,
    apply_equalMassQuantileGrid hF hF_cont hk0 (by omega),
    apply_equalMassQuantileGrid hF hF_cont (by omega) hkm]
  push_cast
  ring

/-- Three-standard-deviation truncation interval `(μ - (3 / 10) * μ, μ + (3 / 10) * μ)` used
for manufacturing design distributions `N(μ, μ / 10)` in Section 2.6. -/
@[expose] noncomputable def threeSigmaInterval (mean : ℝ) : Set ℝ :=
  Set.Ioo (mean - (3 / 10 : ℝ) * mean) (mean + (3 / 10 : ℝ) * mean)

theorem threeSigmaInterval_def (mean : ℝ) :
    threeSigmaInterval mean =
      Set.Ioo (mean - (3 / 10 : ℝ) * mean) (mean + (3 / 10 : ℝ) * mean) := rfl

@[simp]
theorem mem_threeSigmaInterval_iff {mean x : ℝ} :
    x ∈ threeSigmaInterval mean ↔
      mean - (3 / 10 : ℝ) * mean < x ∧ x < mean + (3 / 10 : ℝ) * mean := Iff.rfl

theorem threeSigmaInterval_eq_Ioo_mul (mean : ℝ) :
    threeSigmaInterval mean = Set.Ioo ((7 / 10 : ℝ) * mean) ((13 / 10 : ℝ) * mean) := by
  ext x
  simp only [mem_threeSigmaInterval_iff, Set.mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

end Papers.arxiv_2303_12477
