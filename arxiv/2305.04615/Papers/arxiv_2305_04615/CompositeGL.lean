module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junkai Zhang, Tharmalingam Ratnarajah,
   "Performance Analysis of In-Band-Full-Duplex Multi-Cell Wideband IAB Networks",
   arXiv:2305.04615 (v1), https://arxiv.org/abs/2305.04615, DOI:
   https://doi.org/10.1109/ACCESS.2024.3382719. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Composite Gamma–Lognormal Distribution and Gauss–Hermite Approximations

This module formalizes Appendix A (`\label{GL}`, Eqs. 28–29) and the incomplete-gamma expansion
used in Appendix D (Eq. 31) of `arXiv:2305.04615v1`.

## Main declarations

- `Papers.«arxiv-2305.04615».compositeGLMeasure`: exact probability measure of `Z = X * Y`
  where `X ~ Gamma(M, M)` (shape `M`, rate `M`, scale `1/M`) and `Y ~ ln N(μ̂, σ̂^2)` are
  independent (`TauCeti.Probability.gammaMeasure` and `TauCeti.Probability.logNormalMeasure`).
- `Papers.«arxiv-2305.04615».integral_compositeGLMeasure`: exact mean
  `E[Z] = exp (μ̂ + 0.5 * σ̂^2)` (`access.tex` Appendix A).
- `Papers.«arxiv-2305.04615».laplace_compositeGLMeasure`: exact Laplace transform
  `E[exp (-s * Z)] = ∫ y, (M / (s * exp y + M)) ^ M ∂N(μ̂, σ̂^2)(y)` for `s ≥ 0, M > 0`.
- `Papers.«arxiv-2305.04615».compositeGLCdfGH`, `compositeGLLaplaceGH`: `T`-point Gauss–Hermite
  quadrature approximations of the composite Gamma–Lognormal CDF (Eq. 28) and Laplace transform
  (Eq. 29).
- `Papers.«arxiv-2305.04615».one_sub_compositeGLCdfGH`: incomplete-gamma finite series identity
  used in Appendix D (`access.tex` Eq. 31).

## Source correspondence

- `access.tex` Appendix A (`\label{GL}`), Eqs. (28)–(29): composite Gamma–Lognormal mean, CDF,
  and Laplace transform.
- `access.tex` Appendix D (`\label{appB}`), Eq. (31) step `(b)`: incomplete gamma expansion.
-/

public section

namespace Papers.arxiv_2305_04615

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### Exact Composite Gamma–Lognormal Law and Moments (Appendix A) -/

/-- Exact distribution of the composite Gamma–Lognormal random variable `Z = X * Y`, where
`X ~ Gamma(M, M)` (shape `M`, scale `1 / M`) and `Y ~ ln N(μ̂, σ̂ ^ 2)` are independent
(`access.tex` Appendix A). -/
noncomputable def compositeGLMeasure (mShape muHat : ℝ) (vHat : ℝ≥0) : Measure ℝ :=
  ((gammaMeasure mShape mShape).prod
    (TauCeti.Probability.logNormalMeasure muHat vHat)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)

theorem compositeGLMeasure_def (mShape muHat : ℝ) (vHat : ℝ≥0) :
    compositeGLMeasure mShape muHat vHat =
      ((gammaMeasure mShape mShape).prod
        (TauCeti.Probability.logNormalMeasure muHat vHat)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  unfold compositeGLMeasure; rfl

/-- Exact expectation `E[Z] = exp (μ̂ + 0.5 * σ̂ ^ 2)` of the composite Gamma–Lognormal random
variable `Z = X * Y` when `M > 0` (`access.tex` Appendix A). -/
theorem integral_compositeGLMeasure {mShape : ℝ} (hm : 0 < mShape) (muHat : ℝ) (vHat : ℝ≥0) :
    ∫ z, z ∂compositeGLMeasure mShape muHat vHat = Real.exp (muHat + (vHat : ℝ) / 2) := by
  have : IsProbabilityMeasure (gammaMeasure mShape mShape) :=
    isProbabilityMeasure_gammaMeasure hm hm
  have h1 :
      ∫ z, z ∂((gammaMeasure mShape mShape).prod
        (TauCeti.Probability.logNormalMeasure muHat vHat)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
        ∫ p : ℝ × ℝ, id p.1 * id p.2 ∂(gammaMeasure mShape mShape).prod
          (TauCeti.Probability.logNormalMeasure muHat vHat) :=
    integral_map (by fun_prop) aestronglyMeasurable_id
  rw [compositeGLMeasure_def, h1, integral_prod_mul]
  simp only [id_eq]
  rw [TauCeti.Probability.integral_id_gammaMeasure hm hm,
    TauCeti.Probability.integral_id_logNormalMeasure, div_self hm.ne', one_mul]

/-- Exact Laplace transform of `Z = X * Y` for `s ≥ 0` and `M > 0`:
`E[exp (-s * Z)] = ∫ y, (M / (s * exp y + M)) ^ M ∂N(μ̂, σ̂ ^ 2)(y)`. -/
theorem laplace_compositeGLMeasure {mShape s : ℝ} (hm : 0 < mShape) (hs : 0 ≤ s)
    (muHat : ℝ) (vHat : ℝ≥0) :
    ∫ z, Real.exp (-s * z) ∂compositeGLMeasure mShape muHat vHat =
      ∫ y, (mShape / (s * Real.exp y + mShape)) ^ mShape ∂gaussianReal muHat vHat := by
  have : IsProbabilityMeasure (gammaMeasure mShape mShape) :=
    isProbabilityMeasure_gammaMeasure hm hm
  have hmeas_prod :
      Integrable (fun p : ℝ × ℝ ↦ Real.exp (-s * (p.1 * p.2)))
        ((gammaMeasure mShape mShape).prod
          (TauCeti.Probability.logNormalMeasure muHat vHat)) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    have hae_fst : ∀ᵐ p : ℝ × ℝ ∂(gammaMeasure mShape mShape).prod
        (TauCeti.Probability.logNormalMeasure muHat vHat), 0 < p.1 := by
      have hnull : (gammaMeasure mShape mShape) {x : ℝ | ¬ 0 < x} = 0 :=
        ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure mShape mShape)
      rw [ae_iff]
      have hsub : {p : ℝ × ℝ | ¬ 0 < p.1} = {x : ℝ | ¬ 0 < x} ×ˢ Set.univ := by
        ext p; simp
      rw [hsub, Measure.prod_prod, hnull, zero_mul]
    have hae_snd : ∀ᵐ p : ℝ × ℝ ∂(gammaMeasure mShape mShape).prod
        (TauCeti.Probability.logNormalMeasure muHat vHat), 0 < p.2 := by
      have hnull : (TauCeti.Probability.logNormalMeasure muHat vHat) {y : ℝ | ¬ 0 < y} = 0 :=
        ae_iff.mp (TauCeti.Probability.ae_pos_logNormalMeasure muHat vHat)
      rw [ae_iff]
      have hsub : {p : ℝ × ℝ | ¬ 0 < p.2} = Set.univ ×ˢ {y : ℝ | ¬ 0 < y} := by
        ext p; simp
      rw [hsub, Measure.prod_prod, hnull, mul_zero]
    filter_upwards [hae_fst, hae_snd] with p hp1 hp2
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    have hprod_nonneg : 0 ≤ p.1 * p.2 := mul_nonneg hp1.le hp2.le
    nlinarith
  have h1 :
      ∫ z, Real.exp (-s * z) ∂((gammaMeasure mShape mShape).prod
        (TauCeti.Probability.logNormalMeasure muHat vHat)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
        ∫ p : ℝ × ℝ, Real.exp (-s * (p.1 * p.2)) ∂(gammaMeasure mShape mShape).prod
          (TauCeti.Probability.logNormalMeasure muHat vHat) :=
    integral_map (by fun_prop) (by fun_prop)
  rw [compositeGLMeasure_def, h1, integral_prod_symm _ hmeas_prod]
  have h_inner : ∀ y ∈ Set.Ioi (0 : ℝ),
      (∫ x, Real.exp (-s * (x * y)) ∂gammaMeasure mShape mShape) =
        (mShape / (s * y + mShape)) ^ mShape := by
    intro y hy
    have hsy : -s * y < mShape := by
      have : 0 ≤ s * y := mul_nonneg hs hy.le
      linarith
    have hrewrite :
        (fun x : ℝ ↦ Real.exp (-s * (x * y))) = fun x : ℝ ↦ Real.exp ((-s * y) * x) := by
      ext x
      ring_nf
    rw [hrewrite]
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hm hm hsy
    rw [mgf] at hmgf
    simp only [id_eq] at hmgf
    rw [hmgf]
    have hbase : 1 - (-s * y) / mShape = (s * y + mShape) / mShape := by
      field_simp [hm.ne']
      ring
    have hpos_num : 0 < s * y + mShape := by
      have : 0 ≤ s * y := mul_nonneg hs hy.le
      linarith
    rw [hbase, Real.rpow_neg (div_nonneg hpos_num.le hm.le),
      ← Real.inv_rpow (div_nonneg hpos_num.le hm.le), inv_div]
  have hae_eq :
      (fun y : ℝ ↦ ∫ x, Real.exp (-s * (x * y)) ∂gammaMeasure mShape mShape)
        =ᵐ[TauCeti.Probability.logNormalMeasure muHat vHat]
      (fun y : ℝ ↦ (mShape / (s * y + mShape)) ^ mShape) := by
    filter_upwards [TauCeti.Probability.ae_pos_logNormalMeasure muHat vHat] with y hy
    exact h_inner y hy
  simp only
  rw [integral_congr_ae hae_eq, TauCeti.Probability.logNormalMeasure_map_exp]
  refine integral_map Real.measurable_exp.aemeasurable ?_
  have hmeas_fn : Measurable (fun a : ℝ ↦ (mShape / (s * a + mShape)) ^ mShape) := by
    fun_prop
  exact hmeas_fn.aestronglyMeasurable

/-! ### Gauss–Hermite Quadrature Approximations (Appendix A, Eqs. 28–29) -/

/-- `T`-point Gauss–Hermite quadrature approximation of the composite Gamma–Lognormal CDF
(`access.tex` Eq. 28), built on `TauCeti.lowerIncompleteGamma`. -/
noncomputable def compositeGLCdfGH (mShape muHat sigmaHat : ℝ) (tSamples : ℕ)
    (w nu : Fin tSamples → ℝ) (z : ℝ) : ℝ :=
  (1 / (Real.Gamma mShape * ∑ t : Fin tSamples, w t)) *
    ∑ t : Fin tSamples,
      w t * TauCeti.lowerIncompleteGamma mShape
        (z * mShape * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat)))

/-- `T`-point Gauss–Hermite quadrature approximation of the composite Gamma–Lognormal Laplace
transform `L_Z(s)` (`access.tex` Eq. 29). -/
noncomputable def compositeGLLaplaceGH (mShape muHat sigmaHat : ℝ) (tSamples : ℕ)
    (w nu : Fin tSamples → ℝ) (s : ℝ) : ℝ :=
  (1 / ∑ t : Fin tSamples, w t) *
    ∑ t : Fin tSamples,
      w t * mShape ^ mShape * Real.exp (-mShape * (Real.sqrt 2 * sigmaHat * nu t + muHat)) /
        (s + mShape * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) ^ mShape

theorem compositeGLCdfGH_def (mShape muHat sigmaHat : ℝ) (tSamples : ℕ)
    (w nu : Fin tSamples → ℝ) (z : ℝ) :
    compositeGLCdfGH mShape muHat sigmaHat tSamples w nu z =
      (1 / (Real.Gamma mShape * ∑ t : Fin tSamples, w t)) *
        ∑ t : Fin tSamples,
          w t * TauCeti.lowerIncompleteGamma mShape
            (z * mShape * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) := by
  unfold compositeGLCdfGH; rfl

theorem compositeGLLaplaceGH_def (mShape muHat sigmaHat : ℝ) (tSamples : ℕ)
    (w nu : Fin tSamples → ℝ) (s : ℝ) :
    compositeGLLaplaceGH mShape muHat sigmaHat tSamples w nu s =
      (1 / ∑ t : Fin tSamples, w t) *
        ∑ t : Fin tSamples,
          w t * mShape ^ mShape * Real.exp (-mShape * (Real.sqrt 2 * sigmaHat * nu t + muHat)) /
            (s + mShape * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) ^ mShape := by
  unfold compositeGLLaplaceGH; rfl

/-- At `z ≤ 0`, the Gauss–Hermite composite Gamma–Lognormal CDF vanishes (`F_Z(z) = 0`). -/
theorem compositeGLCdfGH_of_nonpos {mShape : ℝ} (hm : 0 < mShape) (muHat sigmaHat : ℝ)
    (tSamples : ℕ) (w nu : Fin tSamples → ℝ) {z : ℝ} (hz : z ≤ 0) :
    compositeGLCdfGH mShape muHat sigmaHat tSamples w nu z = 0 := by
  rw [compositeGLCdfGH_def]
  have hzero : ∀ t : Fin tSamples,
      TauCeti.lowerIncompleteGamma mShape
        (z * mShape * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) = 0 := by
    intro t
    apply TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right
    have hmul : 0 ≤ mShape * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat)) :=
      mul_nonneg hm.le (Real.exp_nonneg _)
    nlinarith
  simp_rw [hzero]
  simp

/-- At `s = 0` with `M > 0` and `∑ w_t ≠ 0`, the Gauss–Hermite Laplace transform gives `1`. -/
theorem compositeGLLaplaceGH_zero {mShape : ℝ} (hm : 0 < mShape) (muHat sigmaHat : ℝ)
    (tSamples : ℕ) {w : Fin tSamples → ℝ} (hw : ∑ t : Fin tSamples, w t ≠ 0)
    (nu : Fin tSamples → ℝ) :
    compositeGLLaplaceGH mShape muHat sigmaHat tSamples w nu 0 = 1 := by
  rw [compositeGLLaplaceGH_def]
  have hterm : ∀ t : Fin tSamples,
      w t * mShape ^ mShape * Real.exp (-mShape * (Real.sqrt 2 * sigmaHat * nu t + muHat)) /
        (0 + mShape * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) ^ mShape = w t := by
    intro t
    rw [zero_add, Real.mul_rpow hm.le (Real.exp_nonneg _), ← Real.exp_mul]
    have hexp :
        -(Real.sqrt 2 * sigmaHat * nu t + muHat) * mShape =
          -mShape * (Real.sqrt 2 * sigmaHat * nu t + muHat) := by ring
    rw [hexp]
    have h1 : mShape ^ mShape ≠ 0 := (Real.rpow_pos_of_pos hm mShape).ne'
    have h2 : Real.exp (-mShape * (Real.sqrt 2 * sigmaHat * nu t + muHat)) ≠ 0 :=
      Real.exp_ne_zero _
    field_simp [h1, h2]
  simp_rw [hterm]
  field_simp [hw]

/-- Positivity of the Gauss–Hermite Laplace transform for `s ≥ 0`, `M > 0`, `w_t > 0`, `T ≥ 1`. -/
theorem compositeGLLaplaceGH_pos {mShape s : ℝ} (hm : 0 < mShape) (hs : 0 ≤ s)
    (muHat sigmaHat : ℝ) {tSamples : ℕ} (ht : 0 < tSamples) {w : Fin tSamples → ℝ}
    (hw : ∀ t, 0 < w t) (nu : Fin tSamples → ℝ) :
    0 < compositeGLLaplaceGH mShape muHat sigmaHat tSamples w nu s := by
  rw [compositeGLLaplaceGH_def]
  have : Nonempty (Fin tSamples) := Fin.pos_iff_nonempty.mp ht
  have hwsum : 0 < ∑ t : Fin tSamples, w t :=
    Finset.sum_pos (fun t _ ↦ hw t) Finset.univ_nonempty
  refine mul_pos (one_div_pos.mpr hwsum) (Finset.sum_pos (fun t _ ↦ ?_) Finset.univ_nonempty)
  have hwt : 0 < w t := hw t
  have hmpow : 0 < mShape ^ mShape := Real.rpow_pos_of_pos hm mShape
  have hexp1 : 0 < Real.exp (-mShape * (Real.sqrt 2 * sigmaHat * nu t + muHat)) := Real.exp_pos _
  have hden : 0 < (s + mShape * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) ^ mShape := by
    apply Real.rpow_pos_of_pos
    positivity
  exact div_pos (mul_pos (mul_pos hwt hmpow) hexp1) hden

/-! ### Incomplete-Gamma Finite Series Identity (Appendix D, Eq. 31 Step `(b)`) -/

/-- Exact CCDF expansion `1 - F_Z^{GH}(z)` for integer Nakagami parameter `M ≥ 1` and `z ≥ 0`
(`access.tex` Eq. 31 step `(b)`, citing Gradshteyn & Ryzhik Eq. 8.4.8), proved via
`TauCeti.regularizedGamma_natCast`. -/
theorem one_sub_compositeGLCdfGH {mNat : ℕ} (hm : mNat ≠ 0) (muHat sigmaHat : ℝ)
    (tSamples : ℕ) {w : Fin tSamples → ℝ} (hw : ∑ t : Fin tSamples, w t ≠ 0)
    (nu : Fin tSamples → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    1 - compositeGLCdfGH (mNat : ℝ) muHat sigmaHat tSamples w nu z =
      (1 / ∑ t : Fin tSamples, w t) *
        ∑ t : Fin tSamples,
          w t *
            (Real.exp (-(z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat)))) *
              ∑ n ∈ Finset.range mNat,
                (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) ^ n /
                  (n.factorial : ℝ)) := by
  have hm_pos : (0 : ℝ) < (mNat : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hgam : Real.Gamma (mNat : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
  rw [compositeGLCdfGH_def]
  have hreg : ∀ t : Fin tSamples,
      TauCeti.lowerIncompleteGamma (mNat : ℝ)
        (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) /
          Real.Gamma (mNat : ℝ) =
        1 - Real.exp (-(z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat)))) *
          ∑ n ∈ Finset.range mNat,
            (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) ^ n /
              (n.factorial : ℝ) := by
    intro t
    rw [← TauCeti.regularizedGamma_eq_div]
    apply TauCeti.regularizedGamma_natCast hm
    positivity
  have hrewrite :
      (1 / (Real.Gamma (mNat : ℝ) * ∑ t : Fin tSamples, w t)) *
        ∑ t : Fin tSamples,
          w t * TauCeti.lowerIncompleteGamma (mNat : ℝ)
            (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) =
      (1 / ∑ t : Fin tSamples, w t) *
        ∑ t : Fin tSamples,
          w t * (TauCeti.lowerIncompleteGamma (mNat : ℝ)
            (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) /
              Real.Gamma (mNat : ℝ)) := by
    have hRHS :
        (∑ t : Fin tSamples,
          w t * (TauCeti.lowerIncompleteGamma (mNat : ℝ)
            (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) /
              Real.Gamma (mNat : ℝ))) =
          (∑ t : Fin tSamples,
            w t * TauCeti.lowerIncompleteGamma (mNat : ℝ)
              (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat)))) /
            Real.Gamma (mNat : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hRHS]
    ring
  rw [hrewrite]
  have hsum_reg :
      (∑ t : Fin tSamples,
        w t * (TauCeti.lowerIncompleteGamma (mNat : ℝ)
          (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) /
            Real.Gamma (mNat : ℝ))) =
      (∑ t : Fin tSamples, w t) -
        ∑ t : Fin tSamples,
          w t * (Real.exp (-(z * (mNat : ℝ) *
              Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat)))) *
            ∑ n ∈ Finset.range mNat,
              (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) ^ n /
                (n.factorial : ℝ)) := by
    calc
      (∑ t : Fin tSamples,
        w t * (TauCeti.lowerIncompleteGamma (mNat : ℝ)
          (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) /
            Real.Gamma (mNat : ℝ)))
        = ∑ t : Fin tSamples,
            (w t - w t * (Real.exp (-(z * (mNat : ℝ) *
                Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat)))) *
              ∑ n ∈ Finset.range mNat,
                (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) ^ n /
                  (n.factorial : ℝ))) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hreg t, mul_sub, mul_one]
      _ = (∑ t : Fin tSamples, w t) -
            ∑ t : Fin tSamples,
              w t * (Real.exp (-(z * (mNat : ℝ) *
                  Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat)))) *
                ∑ n ∈ Finset.range mNat,
                  (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) ^ n /
                    (n.factorial : ℝ)) := by
            rw [Finset.sum_sub_distrib]
  rw [hsum_reg]
  have h1 : (1 / ∑ t : Fin tSamples, w t) * ∑ t : Fin tSamples, w t = 1 :=
    one_div_mul_cancel hw
  calc
    1 - (1 / ∑ t : Fin tSamples, w t) *
        ((∑ t : Fin tSamples, w t) -
          ∑ t : Fin tSamples,
            w t * (Real.exp (-(z * (mNat : ℝ) *
                Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat)))) *
              ∑ n ∈ Finset.range mNat,
                (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) ^ n /
                  (n.factorial : ℝ)))
      = 1 - ((1 / ∑ t : Fin tSamples, w t) * (∑ t : Fin tSamples, w t) -
          (1 / ∑ t : Fin tSamples, w t) *
            ∑ t : Fin tSamples,
              w t * (Real.exp (-(z * (mNat : ℝ) *
                  Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat)))) *
                ∑ n ∈ Finset.range mNat,
                  (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) ^ n /
                    (n.factorial : ℝ))) := by ring
    _ = (1 / ∑ t : Fin tSamples, w t) *
          ∑ t : Fin tSamples,
            w t * (Real.exp (-(z * (mNat : ℝ) *
                Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat)))) *
              ∑ n ∈ Finset.range mNat,
                (z * (mNat : ℝ) * Real.exp (-(Real.sqrt 2 * sigmaHat * nu t + muHat))) ^ n /
                  (n.factorial : ℝ)) := by
        rw [h1]
        ring

end Papers.arxiv_2305_04615
