module

public import Papers.arxiv_2312_08637.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-!
# Signed Measure Realization and Semigroup Closure of $\Theta$

This module formalizes Lemma `\ref{lem6}` (and its consequence that $\Theta$ is a convolution
semigroup) from Gennadiy Feldman, *Arithmetic of a certain semigroup of probability distributions
on the group $\mathbb{R} \times \mathbb{Z}(2)$* (`arXiv:2312.08637`).

## Main declarations

* `Papers.arxiv_2312_08637.thetaSignedMeasure`: explicit signed measure on `ℝ × ZMod 2` with
  characteristic function `thetaCharFun σ σ' β β' κ` for all `σ, σ' ≥ 0` and `β, β', κ ∈ ℝ`.
* `Papers.arxiv_2312_08637.zero_le_thetaSignedMeasure_iff_of_ne_zero`: characterization of
  nonnegativity of `thetaSignedMeasure` when `κ ≠ 0` by `Cond15_3 ∨ Cond15_4` (Lemma `\ref{lem6}`).
* `Papers.arxiv_2312_08637.zero_le_thetaSignedMeasure_iff`: complete characterization of
  nonnegativity of `thetaSignedMeasure` including `κ = 0` (`κ = 0 ∨ Cond15_3 ∨ Cond15_4`).
* `Papers.arxiv_2312_08637.exists_probMeasure_thetaCharFun`: existence of a probability measure in
  `Θ` realizing any parameter tuple satisfying `0 ≤ σ`, `0 ≤ σ'`, and `Cond15_3 ∨ Cond15_4`.
* `Papers.arxiv_2312_08637.InTheta.conv`: closure of `Θ` under convolution.
* `Papers.arxiv_2312_08637.inTheta_not_isGaussianConvZ2_iff`: characterization of
  `Θ \ (Γ(ℝ) * M¹(ℤ(2)))` via `Cond15_3`.

## Source correspondence

* `main.tex` (Section 2, lines 192–302):
  * Lemma `\ref{lem6}` (lines 192–295): `thetaSignedMeasure`,
    `charFunSignedRZ2_thetaSignedMeasure`, `zero_le_thetaSignedMeasure_iff_of_ne_zero`,
    `exists_probMeasure_thetaCharFun`, `inTheta_of_cond15_4_isGaussianConvZ2`.
  * Semigroup property of `\Theta` (lines 301–302): `InTheta.conv`, `InTheta.convolutionPower`.

## Formalization Notes

* In Lemma `\ref{lem6}` (`main.tex` lines 202–209), the statement
  omits the `κ = 0` branch when asserting that `μ` is a measure if and only if `(15.3)` or `(15.4)`
  holds; see `README.md#formalization-notes` for details and the formal counterexample.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Complex ENNReal NNReal Papers.arxiv_2312_08637

namespace Papers.arxiv_2312_08637

/-! ### Linearity of `charFunSignedRZ2` and construction of `thetaSignedMeasure` -/

/-- Characteristic function of the difference of two finite measures' signed measures. -/
theorem charFunSignedRZ2_toSignedMeasure_sub (μ ν : Measure (ℝ × ZMod 2))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : ℝ) (l : ZMod 2) :
    charFunSignedRZ2 (μ.toSignedMeasure - ν.toSignedMeasure) s l =
      charFunRZ2 μ s l - charFunRZ2 ν s l := by
  set d : SignedMeasure (ℝ × ZMod 2) := μ.toSignedMeasure - ν.toSignedMeasure
  set j := d.toJordanDecomposition
  have hj : j.posPart.toSignedMeasure = d + j.negPart.toSignedMeasure :=
    sub_eq_iff_eq_add.mp (SignedMeasure.toSignedMeasure_toJordanDecomposition d)
  have heq_signed : (j.posPart + ν).toSignedMeasure = (μ + j.negPart).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, hj]
    dsimp [d]
    abel
  have heq : j.posPart + ν = μ + j.negPart :=
    Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp heq_signed
  have hcf := congrArg (fun ρ ↦ charFunRZ2 ρ s l) heq
  rw [charFunRZ2_add, charFunRZ2_add] at hcf
  simp only [charFunSignedRZ2_def, d]
  linear_combination hcf

private lemma isFiniteMeasure_smul_of_ne_top (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (μ : Measure (ℝ × ZMod 2)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (c • μ) :=
  ⟨by simp [ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ Set.univ)]⟩

/-- Positive part in the explicit Jordan-difference construction of `thetaSignedMeasure`. -/
noncomputable def thetaPosMeasure (σ σ' β β' κ : ℝ) : Measure (ℝ × ZMod 2) :=
  ((1 / 2 : ℝ≥0∞) • gaussianEmbedded β σ) +
    ((1 / 2 : ℝ≥0∞) • (gaussianEmbedded β σ ∗ Measure.dirac (0, 1))) +
    (ENNReal.ofReal (max κ 0 / 2) • gaussianEmbedded β' σ') +
    (ENNReal.ofReal (max (-κ) 0 / 2) • (gaussianEmbedded β' σ' ∗ Measure.dirac (0, 1)))

/-- Negative part in the explicit Jordan-difference construction of `thetaSignedMeasure`. -/
noncomputable def thetaNegMeasure (_σ σ' _β β' κ : ℝ) : Measure (ℝ × ZMod 2) :=
  (ENNReal.ofReal (max (-κ) 0 / 2) • gaussianEmbedded β' σ') +
    (ENNReal.ofReal (max κ 0 / 2) • (gaussianEmbedded β' σ' ∗ Measure.dirac (0, 1)))

instance isFiniteMeasure_thetaPosMeasure (σ σ' β β' κ : ℝ) :
    IsFiniteMeasure (thetaPosMeasure σ σ' β β' κ) := by
  unfold thetaPosMeasure
  have := isFiniteMeasure_smul_of_ne_top (1 / 2 : ℝ≥0∞) (by simp) (gaussianEmbedded β σ)
  have := isFiniteMeasure_smul_of_ne_top (1 / 2 : ℝ≥0∞) (by simp)
    (gaussianEmbedded β σ ∗ Measure.dirac ((0 : ℝ), (1 : ZMod 2)))
  have := isFiniteMeasure_smul_of_ne_top (ENNReal.ofReal (max κ 0 / 2)) ENNReal.ofReal_ne_top
    (gaussianEmbedded β' σ')
  have := isFiniteMeasure_smul_of_ne_top (ENNReal.ofReal (max (-κ) 0 / 2)) ENNReal.ofReal_ne_top
    (gaussianEmbedded β' σ' ∗ Measure.dirac ((0 : ℝ), (1 : ZMod 2)))
  infer_instance

instance (σ σ' β β' κ : ℝ) : IsFiniteMeasure (thetaNegMeasure σ σ' β β' κ) := by
  unfold thetaNegMeasure
  have := isFiniteMeasure_smul_of_ne_top (ENNReal.ofReal (max (-κ) 0 / 2)) ENNReal.ofReal_ne_top
    (gaussianEmbedded β' σ')
  have := isFiniteMeasure_smul_of_ne_top (ENNReal.ofReal (max κ 0 / 2)) ENNReal.ofReal_ne_top
    (gaussianEmbedded β' σ' ∗ Measure.dirac ((0 : ℝ), (1 : ZMod 2)))
  infer_instance

/-- Explicit signed measure on `ℝ × ZMod 2` realizing `thetaCharFun σ σ' β β' κ`
(Lemma `\ref{lem6}`). -/
noncomputable def thetaSignedMeasure (σ σ' β β' κ : ℝ) : SignedMeasure (ℝ × ZMod 2) :=
  (thetaPosMeasure σ σ' β β' κ).toSignedMeasure - (thetaNegMeasure σ σ' β β' κ).toSignedMeasure

/-- Definitional unfolding of `thetaSignedMeasure`. -/
theorem thetaSignedMeasure_def (σ σ' β β' κ : ℝ) :
    thetaSignedMeasure σ σ' β β' κ =
      (thetaPosMeasure σ σ' β β' κ).toSignedMeasure -
        (thetaNegMeasure σ σ' β β' κ).toSignedMeasure :=
  rfl

/-- First part of Lemma `\ref{lem6}`: for `σ ≥ 0` and `σ' ≥ 0`, `thetaCharFun σ σ' β β' κ` is the
characteristic function of `thetaSignedMeasure σ σ' β β' κ`. -/
theorem charFunSignedRZ2_thetaSignedMeasure {σ σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (β β' κ s : ℝ) (l : ZMod 2) :
    charFunSignedRZ2 (thetaSignedMeasure σ σ' β β' κ) s l =
      thetaCharFun σ σ' β β' κ s l := by
  have := isFiniteMeasure_smul_of_ne_top (1 / 2 : ℝ≥0∞) (by simp) (gaussianEmbedded β σ)
  have := isFiniteMeasure_smul_of_ne_top (1 / 2 : ℝ≥0∞) (by simp)
    (gaussianEmbedded β σ ∗ Measure.dirac ((0 : ℝ), (1 : ZMod 2)))
  have := isFiniteMeasure_smul_of_ne_top (ENNReal.ofReal (max κ 0 / 2)) ENNReal.ofReal_ne_top
    (gaussianEmbedded β' σ')
  have := isFiniteMeasure_smul_of_ne_top (ENNReal.ofReal (max (-κ) 0 / 2)) ENNReal.ofReal_ne_top
    (gaussianEmbedded β' σ' ∗ Measure.dirac ((0 : ℝ), (1 : ZMod 2)))
  have := isFiniteMeasure_smul_of_ne_top (ENNReal.ofReal (max κ 0 / 2)) ENNReal.ofReal_ne_top
    (gaussianEmbedded β' σ' ∗ Measure.dirac ((0 : ℝ), (1 : ZMod 2)))
  have := isFiniteMeasure_smul_of_ne_top (ENNReal.ofReal (max (-κ) 0 / 2)) ENNReal.ofReal_ne_top
    (gaussianEmbedded β' σ')
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [thetaSignedMeasure, charFunSignedRZ2_toSignedMeasure_sub]
  unfold thetaPosMeasure thetaNegMeasure
  rw [charFunRZ2_add, charFunRZ2_add, charFunRZ2_add, charFunRZ2_add, hhalf]
  simp only [charFunRZ2_smul_ofReal _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    charFunRZ2_smul_ofReal _ (div_nonneg (le_max_right _ _) zero_le_two),
    charFunRZ2_conv, charFunRZ2_gaussianEmbedded β hσ, charFunRZ2_gaussianEmbedded β' hσ',
    charFunRZ2_dirac]
  have hmax : ((max κ 0 / 2 : ℝ) : ℂ) - ((max (-κ) 0 / 2 : ℝ) : ℂ) = (κ : ℂ) / 2 := by
    have hr : max κ 0 / 2 - max (-κ) 0 / 2 = κ / 2 := by
      rcases le_total 0 κ with hκ | hκ
      · simp [max_eq_left hκ, max_eq_right (neg_nonpos.mpr hκ)]
      · simp [max_eq_right hκ, max_eq_left (neg_nonneg.mpr hκ)]; ring
    exact_mod_cast hr
  rcases zmod2_cases l with rfl | rfl
  · simp only [charVal_zero_right, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      thetaCharFun_zero]
    push_cast
    ring
  · simp only [charVal_one_right, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      one_ne_zero, ↓reduceIte, mul_neg_one, thetaCharFun_one]
    calc ((1 / 2 : ℝ) : ℂ) *
            Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ)) +
          ((1 / 2 : ℝ) : ℂ) *
            -Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ)) +
          ((max κ 0 / 2 : ℝ) : ℂ) *
            Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ)) +
          ((max (-κ) 0 / 2 : ℝ) : ℂ) *
            -Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ)) -
          (((max (-κ) 0 / 2 : ℝ) : ℂ) *
              Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ)) +
            ((max κ 0 / 2 : ℝ) : ℂ) *
              -Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ)))
        = (((max κ 0 / 2 : ℝ) : ℂ) - ((max (-κ) 0 / 2 : ℝ) : ℂ)) * 2 *
            Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ)) := by ring
      _ = ((κ : ℂ) / 2) * 2 *
            Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ)) := by
          rw [hmax]
      _ = (κ : ℂ) * Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ)) := by
          ring

/-! ### Nonnegativity of `thetaSignedMeasure` on `ℝ`-slices -/

private theorem gaussianEmbedded_apply_prod (β σ : ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (k : ZMod 2) :
    gaussianEmbedded β σ (B ×ˢ ({k} : Set (ZMod 2))) =
      if k = 0 then gaussianRealParam β σ B else 0 := by
  have hm_embed : Measurable embedR := by
    rw [funext embedR_def]
    fun_prop
  rw [gaussianEmbedded_def, Measure.map_apply hm_embed (hB.prod MeasurableSet.of_discrete)]
  rcases zmod2_cases k with rfl | rfl
  · simp only [↓reduceIte]
    congr 1
    ext t
    simp [embedR_def]
  · simp only [one_ne_zero, ↓reduceIte]
    have hemp : embedR ⁻¹' (B ×ˢ ({1} : Set (ZMod 2))) = ∅ := by
      ext t
      simp [embedR_def]
    rw [hemp, measure_empty]

private theorem gaussianEmbedded_conv_dirac_apply_prod (β σ : ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (k : ZMod 2) :
    (gaussianEmbedded β σ ∗ Measure.dirac ((0 : ℝ), (1 : ZMod 2))) (B ×ˢ ({k} : Set (ZMod 2))) =
      if k = 1 then gaussianRealParam β σ B else 0 := by
  have hm_shift : Measurable (fun x : ℝ × ZMod 2 ↦ x + ((0 : ℝ), (1 : ZMod 2))) :=
    Measurable.prodMk (measurable_fst.add measurable_const)
      ((measurable_of_countable fun m : ZMod 2 ↦ m + 1).comp measurable_snd)
  rw [Measure.conv_dirac (gaussianEmbedded β σ) ((0 : ℝ), (1 : ZMod 2)),
    Measure.map_apply hm_shift (hB.prod MeasurableSet.of_discrete)]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases k with rfl | rfl
  · simp only [zero_ne_one, ↓reduceIte]
    have hpre : (fun x : ℝ × ZMod 2 ↦ x + (0, 1)) ⁻¹' (B ×ˢ ({0} : Set (ZMod 2))) =
        B ×ˢ ({1} : Set (ZMod 2)) := by
      ext ⟨t, m⟩
      rcases zmod2_cases m with rfl | rfl <;> simp [h11]
    rw [hpre, gaussianEmbedded_apply_prod β σ hB 1]
    simp
  · simp only [↓reduceIte]
    have hpre : (fun x : ℝ × ZMod 2 ↦ x + (0, 1)) ⁻¹' (B ×ˢ ({1} : Set (ZMod 2))) =
        B ×ˢ ({0} : Set (ZMod 2)) := by
      ext ⟨t, m⟩
      rcases zmod2_cases m with rfl | rfl <;> simp [h11]
    rw [hpre, gaussianEmbedded_apply_prod β σ hB 0]
    simp

private lemma thetaPosMeasure_apply_set (σ σ' β β' κ : ℝ) (S : Set (ℝ × ZMod 2)) :
    thetaPosMeasure σ σ' β β' κ S =
      (1 / 2 : ℝ≥0∞) * gaussianEmbedded β σ S +
      (1 / 2 : ℝ≥0∞) * (gaussianEmbedded β σ ∗ Measure.dirac ((0 : ℝ), (1 : ZMod 2))) S +
      ENNReal.ofReal (max κ 0 / 2) * gaussianEmbedded β' σ' S +
      ENNReal.ofReal (max (-κ) 0 / 2) *
        (gaussianEmbedded β' σ' ∗ Measure.dirac ((0 : ℝ), (1 : ZMod 2))) S :=
  rfl

private lemma thetaNegMeasure_apply_set (_σ σ' _β β' κ : ℝ) (S : Set (ℝ × ZMod 2)) :
    thetaNegMeasure _σ σ' _β β' κ S =
      ENNReal.ofReal (max (-κ) 0 / 2) * gaussianEmbedded β' σ' S +
      ENNReal.ofReal (max κ 0 / 2) *
        (gaussianEmbedded β' σ' ∗ Measure.dirac ((0 : ℝ), (1 : ZMod 2))) S :=
  rfl

private theorem thetaSignedMeasure_apply_prod (σ σ' β β' κ : ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (k : ZMod 2) :
    thetaSignedMeasure σ σ' β β' κ (B ×ˢ ({k} : Set (ZMod 2))) =
      (1 / 2) * (gaussianRealParam β σ).real B +
        (if k = 0 then 1 else -1) * (κ / 2) * (gaussianRealParam β' σ').real B := by
  have hm : MeasurableSet (B ×ˢ ({k} : Set (ZMod 2))) := hB.prod MeasurableSet.of_discrete
  rw [thetaSignedMeasure, sub_apply, Measure.toSignedMeasure_apply_measurable hm,
    Measure.toSignedMeasure_apply_measurable hm, measureReal_def, measureReal_def,
    thetaPosMeasure_apply_set, thetaNegMeasure_apply_set]
  simp only [gaussianEmbedded_apply_prod _ _ hB, gaussianEmbedded_conv_dirac_apply_prod _ _ hB]
  have hmax : max κ 0 / 2 - max (-κ) 0 / 2 = κ / 2 := by
    rcases le_total 0 κ with hκ | hκ
    · simp [max_eq_left hκ, max_eq_right (neg_nonpos.mpr hκ)]
    · simp [max_eq_right hκ, max_eq_left (neg_nonneg.mpr hκ)]; ring
  have h1 : (1 / 2 : ℝ≥0∞) * gaussianRealParam β σ B ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have h2 : ENNReal.ofReal (max κ 0 / 2) * gaussianRealParam β' σ' B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h3 : ENNReal.ofReal (max (-κ) 0 / 2) * gaussianRealParam β' σ' B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rcases zmod2_cases k with rfl | rfl
  · simp only [↓reduceIte, zero_ne_one, mul_zero, add_zero]
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (div_nonneg (le_max_right _ _) zero_le_two),
      ENNReal.toReal_ofReal (div_nonneg (le_max_right _ _) zero_le_two), measureReal_def]
    calc 1 / 2 * (gaussianRealParam β σ B).toReal +
          max κ 0 / 2 * (gaussianRealParam β' σ' B).toReal -
          max (-κ) 0 / 2 * (gaussianRealParam β' σ' B).toReal
        = 1 / 2 * (gaussianRealParam β σ B).toReal +
            (max κ 0 / 2 - max (-κ) 0 / 2) * (gaussianRealParam β' σ' B).toReal := by ring
      _ = 1 / 2 * (gaussianRealParam β σ B).toReal +
            1 * (κ / 2) * (gaussianRealParam β' σ' B).toReal := by rw [hmax]; ring
  · simp only [one_ne_zero, ↓reduceIte, mul_zero, add_zero, zero_add]
    rw [ENNReal.toReal_add h1 h3, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (div_nonneg (le_max_right _ _) zero_le_two),
      ENNReal.toReal_ofReal (div_nonneg (le_max_right _ _) zero_le_two), measureReal_def]
    calc 1 / 2 * (gaussianRealParam β σ B).toReal +
          max (-κ) 0 / 2 * (gaussianRealParam β' σ' B).toReal -
          max κ 0 / 2 * (gaussianRealParam β' σ' B).toReal
        = 1 / 2 * (gaussianRealParam β σ B).toReal -
            (max κ 0 / 2 - max (-κ) 0 / 2) * (gaussianRealParam β' σ' B).toReal := by ring
      _ = 1 / 2 * (gaussianRealParam β σ B).toReal +
            -1 * (κ / 2) * (gaussianRealParam β' σ' B).toReal := by rw [hmax]; ring

/-- `thetaSignedMeasure` is nonnegative on `ℝ × ZMod 2` if and only if
`|κ| * (gaussianRealParam β' σ').real B ≤ (gaussianRealParam β σ).real B` for every measurable
`B ⊆ ℝ`. -/
theorem zero_le_thetaSignedMeasure_iff_slice (σ σ' β β' κ : ℝ) :
    0 ≤ thetaSignedMeasure σ σ' β β' κ ↔
      ∀ B : Set ℝ, MeasurableSet B →
        |κ| * (gaussianRealParam β' σ').real B ≤ (gaussianRealParam β σ).real B := by
  rw [VectorMeasure.le_iff]
  constructor
  · intro h B hB
    have h0 := h (B ×ˢ ({0} : Set (ZMod 2))) (hB.prod MeasurableSet.of_discrete)
    have h1 := h (B ×ˢ ({1} : Set (ZMod 2))) (hB.prod MeasurableSet.of_discrete)
    rw [thetaSignedMeasure_apply_prod _ _ _ _ _ hB 0] at h0
    rw [thetaSignedMeasure_apply_prod _ _ _ _ _ hB 1] at h1
    simp only [zero_apply, ↓reduceIte, one_ne_zero] at h0 h1
    have hpos : 0 ≤ (gaussianRealParam β' σ').real B := measureReal_nonneg
    rcases le_total 0 κ with hκ | hκ
    · rw [abs_of_nonneg hκ]
      linarith
    · rw [abs_of_nonpos hκ]
      linarith
  · intro h S hS
    have huniv : S = (S ∩ ((Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2)))) ∪
        (S ∩ ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2)))) := by
      ext ⟨t, k⟩
      rcases zmod2_cases k with rfl | rfl <;> simp
    have hdisj : Disjoint (S ∩ ((Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2))))
        (S ∩ ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2)))) := by
      rw [Set.disjoint_left]
      rintro ⟨t, k⟩ ⟨_, _, hk0⟩ ⟨_, _, hk1⟩
      simp only [Set.mem_singleton_iff] at hk0 hk1
      rw [hk0] at hk1
      exact zero_ne_one hk1
    have hm0 : MeasurableSet (S ∩ ((Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2)))) :=
      hS.inter (MeasurableSet.univ.prod MeasurableSet.of_discrete)
    have hm1 : MeasurableSet (S ∩ ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2)))) :=
      hS.inter (MeasurableSet.univ.prod MeasurableSet.of_discrete)
    have hslice_eq (k : ZMod 2) :
        S ∩ ((Set.univ : Set ℝ) ×ˢ ({k} : Set (ZMod 2))) =
          {t : ℝ | (t, k) ∈ S} ×ˢ ({k} : Set (ZMod 2)) := by
      ext ⟨t, m⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, true_and]
      constructor
      · rintro ⟨htS, rfl⟩; exact ⟨htS, rfl⟩
      · rintro ⟨htS, rfl⟩; exact ⟨htS, rfl⟩
    have hB0 : MeasurableSet {t : ℝ | (t, (0 : ZMod 2)) ∈ S} :=
      (measurable_id.prodMk measurable_const) hS
    have hB1 : MeasurableSet {t : ℝ | (t, (1 : ZMod 2)) ∈ S} :=
      (measurable_id.prodMk measurable_const) hS
    rw [huniv, VectorMeasure.of_union (v := thetaSignedMeasure σ σ' β β' κ) hdisj hm0 hm1]
    rw [hslice_eq 0, hslice_eq 1,
      thetaSignedMeasure_apply_prod _ _ _ _ _ hB0 0,
      thetaSignedMeasure_apply_prod _ _ _ _ _ hB1 1]
    simp only [zero_apply, ↓reduceIte, one_ne_zero]
    have hbound0 := h _ hB0
    have hbound1 := h _ hB1
    have hnonneg0 : 0 ≤ (gaussianRealParam β' σ').real {t : ℝ | (t, (0 : ZMod 2)) ∈ S} :=
      measureReal_nonneg
    have hnonneg1 : 0 ≤ (gaussianRealParam β' σ').real {t : ℝ | (t, (1 : ZMod 2)) ∈ S} :=
      measureReal_nonneg
    have hκ0 : -κ * (gaussianRealParam β' σ').real {t : ℝ | (t, (0 : ZMod 2)) ∈ S} ≤
        |κ| * (gaussianRealParam β' σ').real {t : ℝ | (t, (0 : ZMod 2)) ∈ S} :=
      mul_le_mul_of_nonneg_right (neg_le_abs κ) hnonneg0
    have hκ1 : κ * (gaussianRealParam β' σ').real {t : ℝ | (t, (1 : ZMod 2)) ∈ S} ≤
        |κ| * (gaussianRealParam β' σ').real {t : ℝ | (t, (1 : ZMod 2)) ∈ S} :=
      mul_le_mul_of_nonneg_right (le_abs_self κ) hnonneg1
    linarith

/-! ### Gaussian density comparison on `ℝ` -/

private lemma twoMaxZeroNNReal_eq_zero_iff {σ : ℝ} (hσ : 0 ≤ σ) :
    twoMaxZeroNNReal σ = 0 ↔ σ = 0 := by
  constructor
  · intro h
    have h1 : (twoMaxZeroNNReal σ : ℝ) = 0 := congrArg NNReal.toReal h
    change 2 * max σ 0 = 0 at h1
    rw [max_eq_left hσ] at h1
    linarith
  · rintro rfl
    ext
    change 2 * max (0 : ℝ) 0 = 0
    simp

private lemma twoMaxZeroNNReal_ne_zero_iff {σ : ℝ} (hσ : 0 ≤ σ) :
    twoMaxZeroNNReal σ ≠ 0 ↔ 0 < σ := by
  rw [ne_eq, twoMaxZeroNNReal_eq_zero_iff hσ]
  exact ⟨fun h ↦ lt_of_le_of_ne hσ (Ne.symm h), fun h ↦ h.ne'⟩

private lemma gaussianPDFReal_twoMaxZero {σ : ℝ} (hσ : 0 < σ) (β t : ℝ) :
    gaussianPDFReal β (twoMaxZeroNNReal σ) t =
      (1 / (2 * Real.sqrt (Real.pi * σ))) * Real.exp (-((t - β) ^ 2 / (4 * σ))) := by
  have hv : ((twoMaxZeroNNReal σ : ℝ)) = 2 * σ := by
    change 2 * max σ 0 = 2 * σ
    rw [max_eq_left hσ.le]
  rw [gaussianPDFReal, hv]
  have hsqrt : Real.sqrt (2 * Real.pi * (2 * σ)) = 2 * Real.sqrt (Real.pi * σ) := by
    have heq : 2 * Real.pi * (2 * σ) = 2 ^ 2 * (Real.pi * σ) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  rw [hsqrt, one_div]
  exact congrArg (fun x ↦ (2 * Real.sqrt (Real.pi * σ))⁻¹ * Real.exp x) (by ring)

private lemma gaussian_slice_dominance_iff_density {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (β β' κ : ℝ) :
    (∀ B : Set ℝ, MeasurableSet B →
        |κ| * (gaussianRealParam β' σ').real B ≤ (gaussianRealParam β σ).real B) ↔
      ∀ t : ℝ, |κ| * gaussianPDFReal β' (twoMaxZeroNNReal σ') t ≤
        gaussianPDFReal β (twoMaxZeroNNReal σ) t := by
  have hv : twoMaxZeroNNReal σ ≠ 0 := (twoMaxZeroNNReal_ne_zero_iff hσ.le).mpr hσ
  have hv' : twoMaxZeroNNReal σ' ≠ 0 := (twoMaxZeroNNReal_ne_zero_iff hσ'.le).mpr hσ'
  constructor
  · intro h t₀
    by_contra! hgt
    set g : ℝ → ℝ := fun t ↦
      |κ| * gaussianPDFReal β' (twoMaxZeroNNReal σ') t -
        gaussianPDFReal β (twoMaxZeroNNReal σ) t
    have hg_cont : Continuous g := by
      unfold g gaussianPDFReal
      fun_prop
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g t₀ / 2)
      (half_pos (sub_pos.mpr hgt))
    set B : Set ℝ := Ioo (t₀ - δ) (t₀ + δ)
    have hB_meas : MeasurableSet B := measurableSet_Ioo
    have hB_dom := h B hB_meas
    rw [gaussianRealParam_def, gaussianRealParam_def, measureReal_def, measureReal_def,
      gaussianReal_apply_eq_integral β hv B, gaussianReal_apply_eq_integral β' hv' B,
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg _ _ x),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg _ _ x)] at hB_dom
    have hgt_on : ∀ t ∈ B, 0 < g t := by
      intro t ht
      rw [Set.mem_Ioo] at ht
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have happrox := hδ hdist
      rw [Real.dist_eq, abs_lt] at happrox
      have hg0 : g t₀ = |κ| * gaussianPDFReal β' (twoMaxZeroNNReal σ') t₀ -
          gaussianPDFReal β (twoMaxZeroNNReal σ) t₀ := rfl
      linarith
    have hint_diff : IntegrableOn g B volume :=
      ((integrable_gaussianPDFReal β' _).const_mul |κ| |>.sub
        (integrable_gaussianPDFReal β _)).integrableOn
    have hpos_int : 0 < ∫ t in B, g t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hB_meas fun t ht ↦ (hgt_on t ht).le) hint_diff]
      have hsub : B ⊆ Function.support g ∩ B := fun t ht ↦ ⟨(hgt_on t ht).ne', ht⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      simp [B, Real.volume_Ioo, hδ_pos]
    rw [integral_sub ((integrable_gaussianPDFReal β' _).const_mul |κ|).integrableOn
      (integrable_gaussianPDFReal β _).integrableOn, integral_const_mul] at hpos_int
    linarith
  · intro h B _
    rw [gaussianRealParam_def, gaussianRealParam_def, measureReal_def, measureReal_def,
      gaussianReal_apply_eq_integral β hv B, gaussianReal_apply_eq_integral β' hv' B,
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg _ _ x),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg _ _ x),
      ← integral_const_mul]
    exact setIntegral_mono_on ((integrable_gaussianPDFReal β' _).const_mul |κ|).integrableOn
      (integrable_gaussianPDFReal β _).integrableOn (by trivial) fun t _ ↦ h t

private lemma pointwise_gaussian_bound_iff {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (β β' κ : ℝ) (hκ : κ ≠ 0) :
    (∀ t : ℝ, |κ| * gaussianPDFReal β' (twoMaxZeroNNReal σ') t ≤
        gaussianPDFReal β (twoMaxZeroNNReal σ) t) ↔
      Cond15_3 σ σ' β β' κ ∨ Cond15_4 σ σ' β β' κ := by
  have hκ_pos : 0 < |κ| := abs_pos.mpr hκ
  have hpiσ : 0 < 2 * Real.sqrt (Real.pi * σ) :=
    mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hσ))
  have hpiσ' : 0 < 2 * Real.sqrt (Real.pi * σ') :=
    mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hσ'))
  have hratio : (2 * Real.sqrt (Real.pi * σ')) / (2 * Real.sqrt (Real.pi * σ)) =
      Real.sqrt (σ' / σ) := by
    rw [mul_div_mul_left _ _ two_ne_zero, ← Real.sqrt_div (mul_pos Real.pi_pos hσ').le,
      mul_div_mul_left _ _ Real.pi_pos.ne']
  have hrewrite :
      (∀ t : ℝ, |κ| * gaussianPDFReal β' (twoMaxZeroNNReal σ') t ≤
          gaussianPDFReal β (twoMaxZeroNNReal σ) t) ↔
        ∀ t : ℝ, |κ| ≤ Real.sqrt (σ' / σ) *
          Real.exp (-((t - β) ^ 2 / (4 * σ)) + (t - β') ^ 2 / (4 * σ')) := by
    refine forall_congr' fun t ↦ ?_
    rw [gaussianPDFReal_twoMaxZero hσ, gaussianPDFReal_twoMaxZero hσ']
    have hexp1 : 0 < Real.exp (-((t - β) ^ 2 / (4 * σ))) := Real.exp_pos _
    have hexp2 : 0 < Real.exp (-((t - β') ^ 2 / (4 * σ'))) := Real.exp_pos _
    constructor
    · intro h
      have h1 : |κ| * Real.exp (-((t - β') ^ 2 / (4 * σ'))) ≤
          Real.sqrt (σ' / σ) * Real.exp (-((t - β) ^ 2 / (4 * σ))) := by
        have h2 := mul_le_mul_of_nonneg_left h hpiσ'.le
        calc |κ| * Real.exp (-((t - β') ^ 2 / (4 * σ')))
            = (2 * Real.sqrt (Real.pi * σ')) *
                (|κ| * ((1 / (2 * Real.sqrt (Real.pi * σ'))) *
                  Real.exp (-((t - β') ^ 2 / (4 * σ'))))) := by field_simp
          _ ≤ (2 * Real.sqrt (Real.pi * σ')) *
                ((1 / (2 * Real.sqrt (Real.pi * σ))) *
                  Real.exp (-((t - β) ^ 2 / (4 * σ)))) := h2
          _ = Real.sqrt (σ' / σ) * Real.exp (-((t - β) ^ 2 / (4 * σ))) := by
              rw [← hratio]; field_simp
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((t - β') ^ 2 / (4 * σ'))).le
      calc |κ| = |κ| * (Real.exp (-((t - β') ^ 2 / (4 * σ'))) *
            Real.exp ((t - β') ^ 2 / (4 * σ'))) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = (|κ| * Real.exp (-((t - β') ^ 2 / (4 * σ')))) *
              Real.exp ((t - β') ^ 2 / (4 * σ')) := by ring
        _ ≤ (Real.sqrt (σ' / σ) * Real.exp (-((t - β) ^ 2 / (4 * σ)))) *
              Real.exp ((t - β') ^ 2 / (4 * σ')) := h3
        _ = Real.sqrt (σ' / σ) *
              Real.exp (-((t - β) ^ 2 / (4 * σ)) + (t - β') ^ 2 / (4 * σ')) := by
              rw [mul_assoc, ← Real.exp_add]
    · intro h
      have h1 := mul_le_mul_of_nonneg_right h hexp2.le
      have h2 : |κ| * Real.exp (-((t - β') ^ 2 / (4 * σ'))) ≤
          Real.sqrt (σ' / σ) * Real.exp (-((t - β) ^ 2 / (4 * σ))) := by
        calc |κ| * Real.exp (-((t - β') ^ 2 / (4 * σ')))
            ≤ (Real.sqrt (σ' / σ) *
                Real.exp (-((t - β) ^ 2 / (4 * σ)) + (t - β') ^ 2 / (4 * σ'))) *
                Real.exp (-((t - β') ^ 2 / (4 * σ'))) := h1
          _ = Real.sqrt (σ' / σ) *
                (Real.exp (-((t - β) ^ 2 / (4 * σ)) + (t - β') ^ 2 / (4 * σ')) *
                  Real.exp (-((t - β') ^ 2 / (4 * σ')))) := by ring
          _ = Real.sqrt (σ' / σ) * Real.exp (-((t - β) ^ 2 / (4 * σ))) := by
                rw [← Real.exp_add, add_neg_cancel_right]
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpiσ'.le)
      calc |κ| * ((1 / (2 * Real.sqrt (Real.pi * σ'))) *
            Real.exp (-((t - β') ^ 2 / (4 * σ'))))
          = (2 * Real.sqrt (Real.pi * σ'))⁻¹ *
              (|κ| * Real.exp (-((t - β') ^ 2 / (4 * σ')))) := by ring
        _ ≤ (2 * Real.sqrt (Real.pi * σ'))⁻¹ *
              (Real.sqrt (σ' / σ) * Real.exp (-((t - β) ^ 2 / (4 * σ)))) := h3
        _ = (1 / (2 * Real.sqrt (Real.pi * σ))) *
              Real.exp (-((t - β) ^ 2 / (4 * σ))) := by
              rw [← hratio]; field_simp
  have exists_exp_lt {ε : ℝ} (hε : 0 < ε) : ∃ L : ℝ, ∀ x ≤ L, Real.exp x < ε := by
    refine ⟨-(ε⁻¹), fun x hx ↦ ?_⟩
    have h1 : -x < Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h2 : ε⁻¹ < Real.exp (-x) := lt_of_le_of_lt (by linarith) h1
    rw [Real.exp_neg] at h2
    exact (inv_lt_inv₀ hε (Real.exp_pos x)).mp h2
  rw [hrewrite]
  constructor
  · intro hall
    by_cases hσeq : σ = σ'
    · subst hσeq
      right
      have hβ : β = β' := by
        by_contra hβ
        have hne : β - β' ≠ 0 := sub_ne_zero.mpr hβ
        have hlin (t : ℝ) :
            -((t - β) ^ 2 / (4 * σ)) + (t - β') ^ 2 / (4 * σ) =
              (2 * (β - β') * t + (β' ^ 2 - β ^ 2)) / (4 * σ) := by ring
        obtain ⟨L, hL⟩ := exists_exp_lt hκ_pos
        set y : ℝ := (4 * σ * L - (β' ^ 2 - β ^ 2)) / (2 * (β - β'))
        have hy_eq : -((y - β) ^ 2 / (4 * σ)) + (y - β') ^ 2 / (4 * σ) = L := by
          rw [hlin]
          dsimp [y]
          field_simp [hne, hσ.ne']
          ring
        have hbound := hall y
        rw [div_self hσ.ne', Real.sqrt_one, one_mul, hy_eq] at hbound
        linarith [hL L le_rfl]
      subst hβ
      have h0 := hall β
      rw [div_self hσ.ne', Real.sqrt_one, one_mul, sub_self] at h0
      refine ⟨rfl, rfl, ?_⟩
      simpa using h0
    · left
      have hdiff_ne : σ - σ' ≠ 0 := sub_ne_zero.mpr hσeq
      set t₀ : ℝ := (σ * β' - σ' * β) / (σ - σ')
      have hsq_id (t : ℝ) :
          -((t - β) ^ 2 / (4 * σ)) + (t - β') ^ 2 / (4 * σ') =
            ((σ - σ') * (t - t₀) ^ 2) / (4 * σ * σ') - (β - β') ^ 2 / (4 * (σ - σ')) := by
        dsimp [t₀]
        field_simp [hσ.ne', hσ'.ne', hdiff_ne]
        ring
      have hlt : σ' < σ := by
        by_contra! hle
        have hneg : σ - σ' < 0 := sub_neg.mpr (lt_of_le_of_ne hle hσeq)
        have hsqrt_pos : 0 < Real.sqrt (σ' / σ) := Real.sqrt_pos.mpr (div_pos hσ' hσ)
        obtain ⟨L, hL⟩ := exists_exp_lt (div_pos hκ_pos hsqrt_pos)
        set M : ℝ := max 1 ((4 * σ * σ' * (L + (β - β') ^ 2 / (4 * (σ - σ')))) / (σ - σ'))
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        set t : ℝ := t₀ + Real.sqrt M
        have hquad : ((σ - σ') * (t - t₀) ^ 2) / (4 * σ * σ') -
            (β - β') ^ 2 / (4 * (σ - σ')) ≤ L := by
          have ht : (t - t₀) ^ 2 = M := by
            dsimp [t]
            rw [add_sub_cancel_left, Real.sq_sqrt hM_pos.le]
          rw [ht]
          have hM_ge : (4 * σ * σ' * (L + (β - β') ^ 2 / (4 * (σ - σ')))) / (σ - σ') ≤ M :=
            le_max_right _ _
          have hmul := mul_le_mul_of_nonpos_left hM_ge hneg.le
          rw [mul_div_cancel₀ _ hdiff_ne] at hmul
          have hden : 0 < 4 * σ * σ' := by positivity
          rw [sub_le_iff_le_add, div_le_iff₀ hden]
          linarith
        have hbound := hall t
        rw [hsq_id] at hbound
        have hexp_le : Real.exp (((σ - σ') * (t - t₀) ^ 2) / (4 * σ * σ') -
            (β - β') ^ 2 / (4 * (σ - σ'))) ≤ Real.exp L := Real.exp_le_exp.mpr hquad
        have hltL := hL L le_rfl
        have hmul2 := mul_lt_mul_of_pos_left hltL hsqrt_pos
        rw [mul_div_cancel₀ _ hsqrt_pos.ne'] at hmul2
        have hmul3 := mul_le_mul_of_nonneg_left hexp_le hsqrt_pos.le
        linarith
      refine ⟨hσ', hlt, hκ_pos, ?_⟩
      have h0 := hall t₀
      rw [hsq_id t₀, sub_self] at h0
      simpa [sub_eq_add_neg] using h0
  · rintro (h15_3 | h15_4) t
    · obtain ⟨_, hlt, _, hle⟩ := h15_3
      have hdiff_ne : σ - σ' ≠ 0 := (sub_pos.mpr hlt).ne'
      set t₀ : ℝ := (σ * β' - σ' * β) / (σ - σ')
      have hsq_id :
          -((t - β) ^ 2 / (4 * σ)) + (t - β') ^ 2 / (4 * σ') =
            ((σ - σ') * (t - t₀) ^ 2) / (4 * σ * σ') - (β - β') ^ 2 / (4 * (σ - σ')) := by
        dsimp [t₀]
        field_simp [hσ.ne', hσ'.ne', hdiff_ne]
        ring
      have hquad_nonneg : 0 ≤ ((σ - σ') * (t - t₀) ^ 2) / (4 * σ * σ') := by
        have hnum : 0 ≤ (σ - σ') * (t - t₀) ^ 2 := mul_nonneg (sub_nonneg.mpr hlt.le) (sq_nonneg _)
        have hden : 0 < 4 * σ * σ' := by positivity
        exact div_nonneg hnum hden.le
      have hexp_mono : Real.exp (-((β - β') ^ 2 / (4 * (σ - σ')))) ≤
          Real.exp (-((t - β) ^ 2 / (4 * σ)) + (t - β') ^ 2 / (4 * σ')) := by
        rw [hsq_id]
        exact Real.exp_le_exp.mpr (by linarith)
      exact le_trans hle (mul_le_mul_of_nonneg_left hexp_mono (Real.sqrt_nonneg _))
    · obtain ⟨rfl, rfl, hκ_le⟩ := h15_4
      simp [div_self hσ.ne', hκ_le]

/-! ### Main equivalence of Lemma `\ref{lem6}` and semigroup closure of `Θ` -/

/-- Lemma `\ref{lem6}` (`\kappa \ne 0`): for `σ ≥ 0`, `σ' ≥ 0`, and `κ ≠ 0`, the signed measure
`thetaSignedMeasure σ σ' β β' κ` is a (nonnegative) measure if and only if `Cond15_3` or
`Cond15_4` holds. -/
theorem zero_le_thetaSignedMeasure_iff_of_ne_zero {σ σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (β β' κ : ℝ) (hκ : κ ≠ 0) :
    0 ≤ thetaSignedMeasure σ σ' β β' κ ↔ Cond15_3 σ σ' β β' κ ∨ Cond15_4 σ σ' β β' κ := by
  rw [zero_le_thetaSignedMeasure_iff_slice]
  have hκ_pos : 0 < |κ| := abs_pos.mpr hκ
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rcases eq_or_lt_of_le hσ' with rfl | hσ'_pos
    · have hv : twoMaxZeroNNReal 0 = 0 := (twoMaxZeroNNReal_eq_zero_iff le_rfl).mpr rfl
      simp only [gaussianRealParam_def, hv, gaussianReal_zero_var, cond15_3_def, cond15_4_def,
        lt_irrefl, false_and, false_or, true_and]
      constructor
      · intro h
        have hβ : β = β' := by
          by_contra hne
          have h1 := h {β'} (measurableSet_singleton β')
          have hdir1 : (Measure.dirac β).real {β'} = 0 := by
            simp [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton β'), Ne.symm hne]
          have hdir2 : (Measure.dirac β').real {β'} = 1 := by
            simp [measureReal_def]
          rw [hdir1, hdir2, mul_one] at h1
          linarith
        subst hβ
        have huniv := h Set.univ MeasurableSet.univ
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at huniv
        exact ⟨rfl, huniv⟩
      · rintro ⟨rfl, hκ_le⟩ B _
        have hnonneg : 0 ≤ (Measure.dirac β).real B := measureReal_nonneg
        calc |κ| * (Measure.dirac β).real B ≤ 1 * (Measure.dirac β).real B :=
              mul_le_mul_of_nonneg_right hκ_le hnonneg
          _ = (Measure.dirac β).real B := one_mul _
    · have hv0 : twoMaxZeroNNReal 0 = 0 := (twoMaxZeroNNReal_eq_zero_iff le_rfl).mpr rfl
      have hv' : twoMaxZeroNNReal σ' ≠ 0 := (twoMaxZeroNNReal_ne_zero_iff hσ').mpr hσ'_pos
      have := nullSingletonClass_gaussianReal (μ := β') hv'
      constructor
      · intro h
        have h1 := h ({β}ᶜ) (measurableSet_singleton β).compl
        rw [gaussianRealParam_def, gaussianRealParam_def, hv0, gaussianReal_zero_var] at h1
        have hdir : (Measure.dirac β).real ({β}ᶜ) = 0 := by
          simp [measureReal_def]
        have hg' : (gaussianReal β' (twoMaxZeroNNReal σ')).real ({β}ᶜ) = 1 := by
          have hsing : gaussianReal β' (twoMaxZeroNNReal σ') {β} = 0 := measure_singleton β
          rw [measureReal_def, measure_compl (measurableSet_singleton β) (measure_ne_top _ _),
            hsing, measure_univ, tsub_zero, ENNReal.toReal_one]
        rw [hdir, hg', mul_one] at h1
        linarith
      · rintro (h15_3 | h15_4)
        · linarith [h15_3.1, h15_3.2.1]
        · linarith [h15_4.1]
  · rcases eq_or_lt_of_le hσ' with rfl | hσ'_pos
    · have hv' : twoMaxZeroNNReal 0 = 0 := (twoMaxZeroNNReal_eq_zero_iff le_rfl).mpr rfl
      have hv : twoMaxZeroNNReal σ ≠ 0 := (twoMaxZeroNNReal_ne_zero_iff hσ).mpr hσ_pos
      have := nullSingletonClass_gaussianReal (μ := β) hv
      constructor
      · intro h
        have h1 := h {β'} (measurableSet_singleton β')
        rw [gaussianRealParam_def, gaussianRealParam_def, hv', gaussianReal_zero_var] at h1
        have hg : (gaussianReal β (twoMaxZeroNNReal σ)).real {β'} = 0 := by
          simp [measureReal_def]
        have hdir : (Measure.dirac β').real {β'} = 1 := by
          simp [measureReal_def]
        rw [hg, hdir, mul_one] at h1
        linarith
      · rintro (h15_3 | h15_4)
        · linarith [h15_3.1]
        · linarith [h15_4.1]
    · rw [gaussian_slice_dominance_iff_density hσ_pos hσ'_pos]
      exact pointwise_gaussian_bound_iff hσ_pos hσ'_pos β β' κ hκ

/-- Complete characterization of nonnegativity of `thetaSignedMeasure σ σ' β β' κ` for all
`σ ≥ 0`, `σ' ≥ 0`, and `β, β', κ ∈ ℝ` (including `κ = 0`). -/
theorem zero_le_thetaSignedMeasure_iff {σ σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (β β' κ : ℝ) :
    0 ≤ thetaSignedMeasure σ σ' β β' κ ↔
      κ = 0 ∨ Cond15_3 σ σ' β β' κ ∨ Cond15_4 σ σ' β β' κ := by
  by_cases hκ : κ = 0
  · subst hκ
    simp only [true_or, iff_true]
    rw [zero_le_thetaSignedMeasure_iff_slice]
    intro B _
    simp [measureReal_nonneg]
  · simp only [hκ, false_or]
    exact zero_le_thetaSignedMeasure_iff_of_ne_zero hσ hσ' β β' κ hκ

/-- Existence part of Lemma `\ref{lem6}`: any parameter tuple `(σ, σ', β, β', κ)` with `σ ≥ 0`,
`σ' ≥ 0`, and `Cond15_3 ∨ Cond15_4` is realized as the characteristic function of a probability
distribution `μ ∈ Θ`. -/
theorem exists_probMeasure_thetaCharFun {σ σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    {β β' κ : ℝ} (hcond : Cond15_3 σ σ' β β' κ ∨ Cond15_4 σ σ' β β' κ) :
    ∃ μ : Measure (ℝ × ZMod 2), IsProbabilityMeasure μ ∧
      ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l := by
  have hnonneg : 0 ≤ thetaSignedMeasure σ σ' β β' κ :=
    (zero_le_thetaSignedMeasure_iff hσ hσ' β β' κ).mpr (Or.inr hcond)
  have hres : 0 ≤[Set.univ] thetaSignedMeasure σ σ' β β' κ :=
    VectorMeasure.restrict_le_restrict_of_subset_le 0 _ fun B hB _ ↦ hnonneg B hB
  set μ : Measure (ℝ × ZMod 2) :=
    (thetaSignedMeasure σ σ' β β' κ).toMeasureOfZeroLE Set.univ MeasurableSet.univ hres
  have hto : μ.toSignedMeasure = thetaSignedMeasure σ σ' β β' κ :=
    SignedMeasure.toMeasureOfZeroLE_toSignedMeasure _ hres
  have hcf : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l := by
    intro s l
    rw [← charFunSignedRZ2_toSignedMeasure μ s l, hto,
      charFunSignedRZ2_thetaSignedMeasure hσ hσ' β β' κ s l]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have h0 := hcf 0 0
    rw [charFunRZ2_zero, thetaCharFun_zero] at h0
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, Complex.exp_zero, Complex.ofReal_eq_one] at h0
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h0
    exact h0
  exact ⟨μ, hprob, hcf⟩

/-- Last assertion of Lemma `\ref{lem6}`: if `0 ≤ σ`, `0 ≤ σ'`, `Cond15_4 σ σ' β β' κ` holds, and
`charFunRZ2 μ = thetaCharFun σ σ' β β' κ`, then `μ ∈ Γ(ℝ) * M¹(ℤ(2))`. -/
theorem inTheta_of_cond15_4_isGaussianConvZ2 {μ : Measure (ℝ × ZMod 2)} [IsProbabilityMeasure μ]
    {σ σ' β β' κ : ℝ} (hσ : 0 ≤ σ) (h15_4 : Cond15_4 σ σ' β β' κ)
    (hcf : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l) :
    IsGaussianConvZ2 μ := by
  obtain ⟨rfl, rfl, hκ⟩ := h15_4
  exact (isGaussianConvZ2_iff μ).mpr ⟨inferInstance, σ, β, κ, hσ, hκ, hcf⟩

/-! ### Semigroup closure of `Θ` under convolution -/

/-- Convolution of two distributions in `Θ` belongs to `Θ` (lines 301–302). -/
theorem InTheta.conv {μ₁ μ₂ : Measure (ℝ × ZMod 2)} (h₁ : InTheta μ₁) (h₂ : InTheta μ₂) :
    InTheta (μ₁ ∗ μ₂) := by
  obtain ⟨hprob₁, σ₁, σ₁', β₁, β₁', κ₁, hσ₁, hσ₁', hcond₁, hcf₁⟩ := h₁
  obtain ⟨hprob₂, σ₂, σ₂', β₂, β₂', κ₂, hσ₂, hσ₂', hcond₂, hcf₂⟩ := h₂
  have hprob : IsProbabilityMeasure (μ₁ ∗ μ₂) := inferInstance
  have hcf_prod : ∀ (s : ℝ) (l : ZMod 2),
      charFunRZ2 (μ₁ ∗ μ₂) s l =
        thetaCharFun (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂) s l := by
    intro s l
    rw [charFunRZ2_conv, hcf₁ s l, hcf₂ s l, thetaCharFun_mul]
  have hnonneg :
      0 ≤ thetaSignedMeasure (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂) := by
    have hsame :
        (μ₁ ∗ μ₂).toSignedMeasure =
          thetaSignedMeasure (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂) := by
      have heq_meas :
          (μ₁ ∗ μ₂) + thetaNegMeasure (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂) =
            thetaPosMeasure (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂) := by
        refine ext_of_charFunRZ2 fun s l ↦ ?_
        rw [charFunRZ2_add, hcf_prod s l]
        have hsub := charFunSignedRZ2_thetaSignedMeasure (add_nonneg hσ₁ hσ₂)
          (add_nonneg hσ₁' hσ₂') (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂) s l
        rw [thetaSignedMeasure_def, charFunSignedRZ2_toSignedMeasure_sub] at hsub
        rw [← hsub]
        ring
      have hsm :
          ((μ₁ ∗ μ₂) + thetaNegMeasure (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂')
            (κ₁ * κ₂)).toSignedMeasure =
            (thetaPosMeasure (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂')
              (κ₁ * κ₂)).toSignedMeasure := by
        congr 1
      rw [Measure.toSignedMeasure_add] at hsm
      rw [thetaSignedMeasure_def]
      exact eq_sub_of_add_eq hsm
    rw [← hsame]
    exact Measure.zero_le_toSignedMeasure (μ₁ ∗ μ₂)
  rcases (zero_le_thetaSignedMeasure_iff (add_nonneg hσ₁ hσ₂) (add_nonneg hσ₁' hσ₂')
      (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂)).mp hnonneg with hκ0 | h15_3 | h15_4
  · refine ⟨hprob, σ₁ + σ₂, σ₁ + σ₂, β₁ + β₂, β₁ + β₂, 0,
      add_nonneg hσ₁ hσ₂, add_nonneg hσ₁ hσ₂, Or.inr ⟨rfl, rfl, by simp⟩, fun s l ↦ ?_⟩
    rw [hcf_prod s l, hκ0]
    rcases zmod2_cases l with rfl | rfl <;> simp
  · exact ⟨hprob, σ₁ + σ₂, σ₁' + σ₂', β₁ + β₂, β₁' + β₂', κ₁ * κ₂,
      add_nonneg hσ₁ hσ₂, add_nonneg hσ₁' hσ₂', Or.inl h15_3, hcf_prod⟩
  · exact ⟨hprob, σ₁ + σ₂, σ₁' + σ₂', β₁ + β₂, β₁' + β₂', κ₁ * κ₂,
      add_nonneg hσ₁ hσ₂, add_nonneg hσ₁' hσ₂', Or.inr h15_4, hcf_prod⟩

/-- Every `n`-th convolution power of a distribution in `Θ` belongs to `Θ`. -/
theorem InTheta.convolutionPower {μ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ) (n : ℕ) :
    InTheta (μ.convolutionPower n) := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero]
    refine ⟨inferInstance, 0, 0, 0, 0, 1, le_rfl, le_rfl, Or.inr ⟨rfl, rfl, by norm_num⟩, ?_⟩
    intro s l
    rw [charFunRZ2_dirac, charVal_zero]
    rcases zmod2_cases l with rfl | rfl <;> simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ]
    exact ih.conv hμ

private lemma norm_thetaCharFun_zero (σ σ' β β' κ s : ℝ) :
    ‖thetaCharFun σ σ' β β' κ s 0‖ = Real.exp (-σ * s ^ 2) := by
  rw [thetaCharFun_zero, Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

private lemma norm_thetaCharFun_one (σ σ' β β' κ s : ℝ) :
    ‖thetaCharFun σ σ' β β' κ s 1‖ = |κ| * Real.exp (-σ' * s ^ 2) := by
  rw [thetaCharFun_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

/-- Characterization of `μ ∈ Θ \ (Γ(ℝ) * M¹(ℤ(2)))` via strict condition `Cond15_3`. -/
theorem inTheta_not_isGaussianConvZ2_iff (μ : Measure (ℝ × ZMod 2)) :
    InTheta μ ∧ ¬ IsGaussianConvZ2 μ ↔
      IsProbabilityMeasure μ ∧
        ∃ (σ σ' β β' κ : ℝ), 0 ≤ σ ∧ 0 ≤ σ' ∧
          Cond15_3 σ σ' β β' κ ∧
          ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l := by
  constructor
  · rintro ⟨⟨hprob, σ, σ', β, β', κ, hσ, hσ', hcond, hcf⟩, hnot⟩
    rcases hcond with h15_3 | h15_4
    · exact ⟨hprob, σ, σ', β, β', κ, hσ, hσ', h15_3, hcf⟩
    · exact False.elim (hnot (inTheta_of_cond15_4_isGaussianConvZ2 hσ h15_4 hcf))
  · rintro ⟨hprob, σ, σ', β, β', κ, hσ, hσ', h15_3, hcf⟩
    refine ⟨⟨hprob, σ, σ', β, β', κ, hσ, hσ', Or.inl h15_3, hcf⟩, ?_⟩
    rintro ⟨β₀, σ₀, hσ₀, ω, hω, hμ_eq⟩
    obtain ⟨_, σ₁, β₁, κ₁, _, _, hcf₁⟩ :=
      (isGaussianConvZ2_iff μ).mp ⟨β₀, σ₀, hσ₀, ω, hω, hμ_eq⟩
    have hn0 := congrArg norm (hcf 1 0)
    have hn0' := congrArg norm (hcf₁ 1 0)
    rw [hn0, norm_thetaCharFun_zero, norm_thetaCharFun_zero] at hn0'
    have hσ_eq : σ = σ₁ := by
      have hexp0 := Real.exp_injective hn0'
      linarith
    have hn1 := congrArg norm (hcf 1 1)
    have hn1' := congrArg norm (hcf₁ 1 1)
    rw [hn1, norm_thetaCharFun_one, norm_thetaCharFun_one] at hn1'
    have hn2 := congrArg norm (hcf 2 1)
    have hn2' := congrArg norm (hcf₁ 2 1)
    rw [hn2, norm_thetaCharFun_one, norm_thetaCharFun_one] at hn2'
    have hκ_ne : |κ| ≠ 0 := h15_3.2.2.1.ne'
    have h1 : |κ| * Real.exp (-σ' * (1 : ℝ) ^ 2) ≠ 0 :=
      mul_ne_zero hκ_ne (Real.exp_ne_zero _)
    have hκ₁_ne : |κ₁| ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hn1'
      exact h1 hn1'
    have hratio_exp :
        Real.exp (-σ' * (2 : ℝ) ^ 2) / Real.exp (-σ' * (1 : ℝ) ^ 2) =
          Real.exp (-σ₁ * (2 : ℝ) ^ 2) / Real.exp (-σ₁ * (1 : ℝ) ^ 2) := by
      calc Real.exp (-σ' * (2 : ℝ) ^ 2) / Real.exp (-σ' * (1 : ℝ) ^ 2)
          = (|κ| * Real.exp (-σ' * (2 : ℝ) ^ 2)) / (|κ| * Real.exp (-σ' * (1 : ℝ) ^ 2)) := by
            rw [mul_div_mul_left _ _ hκ_ne]
        _ = (|κ₁| * Real.exp (-σ₁ * (2 : ℝ) ^ 2)) / (|κ₁| * Real.exp (-σ₁ * (1 : ℝ) ^ 2)) := by
            rw [hn2', hn1']
        _ = Real.exp (-σ₁ * (2 : ℝ) ^ 2) / Real.exp (-σ₁ * (1 : ℝ) ^ 2) := by
            rw [mul_div_mul_left _ _ hκ₁_ne]
    rw [← Real.exp_sub, ← Real.exp_sub] at hratio_exp
    have hexp_eq := Real.exp_injective hratio_exp
    linarith [h15_3.2.1]

end Papers.arxiv_2312_08637
