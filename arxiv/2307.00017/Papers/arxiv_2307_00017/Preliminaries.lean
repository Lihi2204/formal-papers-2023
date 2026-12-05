module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurycy Chwiłka, Jan Karbowski, "Explicit
   mutual information for simple networks and neurons with lognormal activities",
   arXiv:2307.00017 (v1), https://arxiv.org/abs/2307.00017, DOI:
   https://doi.org/10.1103/PhysRevE.109.014117. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Probability.Distributions.MultivariateLogNormal.Basic
public import TauCeti.Probability.Distributions.MultivariateLogNormal.Moments
public import TauCeti.Probability.Distributions.MultivariateLogNormal.PDF

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Preliminaries: Multivariate Lognormal Laws and Mutual Information

This module formalizes Section II (Preliminaries, Eqs. (1)–(8)) of Chwiłka and Karbowski
(`arXiv:2307.00017v1`) on top of canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Lognormal probability density (Eq. (1))**: `lognormalDensity`, its identification with
  `TauCeti.Probability.multivariateLogNormalPDFReal`, and its one-dimensional specialization.
- **Lognormal moments (Eq. (2))**: mean, variance, and covariance formulas for
  `TauCeti.Probability.multivariateLogNormalMeasure`.
- **Base-2 differential entropy (Eqs. (3)–(4))**: `diffEntropyBits` and the closed-form
  expression `lognormalDiffEntropyBits` for positive-definite log-covariance matrices.
- **Block covariance and mutual information (Eqs. (5)–(6))**: `blockCovMatrix`,
  `lognormalMutualInfo`, its derivation from marginal and joint differential entropies, and its
  equivalence with `InformationTheory.mutualInfoRV` divided by `Real.log 2`.
- **Schur-complement identities (Eqs. (7)–(8))**: block determinant factorizations, the three
  Schur-complement expressions for lognormal mutual information, and a concrete `2 × 2`
  positive-definite witness with positive mutual information.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2307_00017

/-! ### 1. Multivariate lognormal density -/

section Density

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multivariate lognormal probability density on `EuclideanSpace ℝ ι` with log-mean `m` and
log-covariance `S`, equal to the exponential quadratic form divided by
`√((2π)^N det S) ∏ᵢ xᵢ` on the positive orthant and `0` elsewhere. -/
def lognormalDensity (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  if ∀ i, 0 < x i then
    let lx : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ Real.log (x i))
    Real.exp (-(1 / 2 : ℝ) * ⟪lx - m, S⁻¹.toEuclideanLin (lx - m)⟫) /
      (Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * S.det) * ∏ i, x i)
  else 0

/-- Definitional unfolding of `lognormalDensity`. -/
theorem lognormalDensity_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    lognormalDensity m S x =
      if ∀ i, 0 < x i then
        let lx : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ Real.log (x i))
        Real.exp (-(1 / 2 : ℝ) * ⟪lx - m, S⁻¹.toEuclideanLin (lx - m)⟫) /
          (Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * S.det) * ∏ i, x i)
      else 0 := (rfl)

/-- On the positive orthant, `lognormalDensity` evaluates to the explicit exponential formula. -/
@[simp]
theorem lognormalDensity_of_pos (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x i) :
    lognormalDensity m S x =
      Real.exp (-(1 / 2 : ℝ) *
          ⟪WithLp.toLp 2 (fun i ↦ Real.log (x i)) - m,
            S⁻¹.toEuclideanLin (WithLp.toLp 2 (fun i ↦ Real.log (x i)) - m)⟫) /
        (Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * S.det) * ∏ i, x i) := by
  simp [lognormalDensity_def, hx]

/-- Outside the positive orthant, `lognormalDensity` vanishes. -/
@[simp]
theorem lognormalDensity_of_not_pos (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ¬ ∀ i, 0 < x i) :
    lognormalDensity m S x = 0 := by
  simp [lognormalDensity_def, hx]

/-- For every covariance matrix with `0 ≤ S.det`, `lognormalDensity` agrees everywhere with
`TauCeti.Probability.multivariateLogNormalPDFReal`. -/
theorem lognormalDensity_eq_multivariateLogNormalPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hdet : 0 ≤ S.det) (x : EuclideanSpace ℝ ι) :
    lognormalDensity m S x = TauCeti.Probability.multivariateLogNormalPDFReal m S x := by
  by_cases hx : ∀ i, 0 < x i
  · rw [lognormalDensity_of_pos m S hx,
      TauCeti.Probability.multivariateLogNormalPDFReal_of_pos m S hx,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    set lx : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ Real.log (x i))
    set q : ℝ := ⟪lx - m, S⁻¹.toEuclideanLin (lx - m)⟫
    have hpi_pow : 0 < (2 * Real.pi) ^ Fintype.card ι := by positivity
    have hpow1 : ((Fintype.card ι : ℝ) * (1 / 2 : ℝ)) = (Fintype.card ι : ℝ) / 2 := by ring
    have hpow2 : -(Fintype.card ι : ℝ) / 2 = -((Fintype.card ι : ℝ) / 2) := by ring
    have hpow3 : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
    have hexp : -(1 / 2 : ℝ) * q = -q / 2 := by ring
    rw [Real.sqrt_mul hpi_pow.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (2 * Real.pi), ← Real.rpow_mul (by positivity),
      hpow1, hpow2, hpow3, hexp, div_eq_mul_inv, mul_inv, mul_inv,
      ← Real.rpow_neg (by positivity), ← Real.rpow_neg hdet]
    ring
  · rw [lognormalDensity_of_not_pos m S hx,
      TauCeti.Probability.multivariateLogNormalPDFReal_of_not_pos m S hx]

/-- Specialization of `lognormalDensity` to dimension `N = 1` (`ι = Fin 1`). -/
theorem lognormalDensity_fin_one (m : EuclideanSpace ℝ (Fin 1))
    (S : Matrix (Fin 1) (Fin 1) ℝ) {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    lognormalDensity m S x =
      Real.exp (-(Real.log (x 0) - m 0) ^ 2 / (2 * S 0 0)) /
        (Real.sqrt (2 * Real.pi * S 0 0) * x 0) := by
  have hx' : ∀ i : Fin 1, 0 < x i := fun i ↦ by fin_cases i; exact hx
  have hquad :
      ⟪WithLp.toLp 2 (fun i : Fin 1 ↦ Real.log (x i)) - m,
        S⁻¹.toEuclideanLin (WithLp.toLp 2 (fun i : Fin 1 ↦ Real.log (x i)) - m)⟫ =
      (Real.log (x 0) - m 0) ^ 2 / S 0 0 := by
    simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.inv_def,
      Matrix.adjugate_fin_one, Matrix.det_fin_one, Ring.inverse_eq_inv', Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial]
    ring
  rw [lognormalDensity_of_pos m S hx', hquad]
  simp only [Fintype.card_fin, pow_one, Matrix.det_fin_one, Finset.univ_unique,
    Fin.default_eq_zero, Finset.prod_singleton]
  congr 1
  congr 1
  ring

/-- One-dimensional lognormal density parameterized by log-mean `μ` and log-standard-deviation
`σ`. -/
theorem lognormalDensity_fin_one_sq (m : EuclideanSpace ℝ (Fin 1))
    (S : Matrix (Fin 1) (Fin 1) ℝ) {μ σ : ℝ} (hm : m 0 = μ) (hS : S 0 0 = σ ^ 2)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    lognormalDensity m S x =
      Real.exp (-(Real.log (x 0) - μ) ^ 2 / (2 * σ ^ 2)) /
        (Real.sqrt (2 * Real.pi * σ ^ 2) * x 0) := by
  rw [lognormalDensity_fin_one m S hx, hm, hS]

end Density

/-! ### 2. Moments of multivariate lognormal distributions -/

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate mean of a multivariate lognormal law:
`∫ x, x i ∂μ = exp (m i + S i i / 2)`. -/
theorem lognormal_mean_eq (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i : ι) :
    ∫ x, x i ∂TauCeti.Probability.multivariateLogNormalMeasure m S =
      Real.exp (m i + S i i / 2) :=
  TauCeti.Probability.integral_eval_multivariateLogNormalMeasure m hS i

/-- Coordinate variance of a multivariate lognormal law:
`Var[x i; μ] = (exp (S i i) - 1) * (∫ x, x i ∂μ)^2`. -/
theorem lognormal_var_eq (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i : ι) :
    Var[fun x ↦ x i; TauCeti.Probability.multivariateLogNormalMeasure m S] =
      (Real.exp (S i i) - 1) *
        (∫ x, x i ∂TauCeti.Probability.multivariateLogNormalMeasure m S) ^ 2 := by
  rw [← covariance_self
      (TauCeti.Probability.memLp_two_eval_multivariateLogNormalMeasure m S i).aemeasurable,
    TauCeti.Probability.covariance_eval_multivariateLogNormalMeasure m hS i i,
    lognormal_mean_eq m hS i, sq, ← Real.exp_add]
  have hsum : (m i + S i i / 2) + (m i + S i i / 2) = m i + m i + (S i i + S i i) / 2 := by
    ring
  rw [hsum]
  ring

/-- Coordinate covariance of a multivariate lognormal law:
`cov[x i, x j; μ] = (exp (S i j) - 1) * (∫ x, x i ∂μ) * (∫ x, x j ∂μ)`. -/
theorem lognormal_cov_eq (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i j : ι) :
    cov[fun x ↦ x i, fun x ↦ x j; TauCeti.Probability.multivariateLogNormalMeasure m S] =
      (Real.exp (S i j) - 1) *
        (∫ x, x i ∂TauCeti.Probability.multivariateLogNormalMeasure m S) *
        (∫ x, x j ∂TauCeti.Probability.multivariateLogNormalMeasure m S) := by
  rw [TauCeti.Probability.covariance_eval_multivariateLogNormalMeasure m hS i j,
    lognormal_mean_eq m hS i, lognormal_mean_eq m hS j, mul_assoc, ← Real.exp_add]
  have hsum : (m i + S i i / 2) + (m j + S j j / 2) = m i + m j + (S i i + S j j) / 2 := by
    ring
  rw [hsum]
  ring

/-- Mean of the coordinatewise logarithm under a multivariate lognormal law:
`∫ x, Real.log (x i) ∂μ = m i`. -/
theorem integral_log_eval_multivariateLogNormalMeasure (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (i : ι) :
    ∫ x, Real.log (x i) ∂TauCeti.Probability.multivariateLogNormalMeasure m S = m i := by
  have hint := integral_map
    (μ := TauCeti.Probability.multivariateLogNormalMeasure m S)
    (φ := fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (fun j ↦ Real.log (x j)))
    (f := fun z : EuclideanSpace ℝ ι ↦ z i) (by fun_prop) (by fun_prop)
  rw [TauCeti.Probability.map_log_multivariateLogNormalMeasure m S,
    TauCeti.Probability.integral_eval_multivariateGaussian m S i] at hint
  exact hint.symm

end Moments

/-! ### 3. Base-2 differential entropy of lognormal vectors -/

section Entropy

variable {ι : Type*} [Fintype ι]

/-- Differential entropy measured in bits (base-2 logarithms) on `EuclideanSpace ℝ ι`. -/
def diffEntropyBits (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  (InformationTheory.multivariateDiffEntropy μ).toReal / Real.log 2

/-- Definitional unfolding of `diffEntropyBits`. -/
theorem diffEntropyBits_def (μ : Measure (EuclideanSpace ℝ ι)) :
    diffEntropyBits μ = (InformationTheory.multivariateDiffEntropy μ).toReal / Real.log 2 :=
  (rfl)

/-- Closed-form differential entropy in bits of a multivariate lognormal distribution with
log-mean `m` and positive-definite log-covariance `S`. -/
def lognormalDiffEntropyBits [DecidableEq ι] (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : ℝ :=
  ((1 / 2 : ℝ) * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) + ∑ i, m i) /
    Real.log 2

/-- Definitional unfolding of `lognormalDiffEntropyBits`. -/
theorem lognormalDiffEntropyBits_def [DecidableEq ι] (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    lognormalDiffEntropyBits m S =
      ((1 / 2 : ℝ) * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) + ∑ i, m i) /
        Real.log 2 := (rfl)

private lemma integrable_log_multivariateGaussianPDFReal [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun z ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S z))
      (multivariateGaussian m S) ∧
    ∫ z, Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S z)
        ∂multivariateGaussian m S =
      -((1 / 2 : ℝ) * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det)) := by
  have hdet : 0 < S.det := hS.det_pos
  have hac : multivariateGaussian m S ≪ (volume : Measure (EuclideanSpace ℝ ι)) :=
    InformationTheory.multivariateGaussian_absolutelyContinuous_volume m hS
  let _ := Measure.haveLebesgueDecomposition_of_sigmaFinite
    (multivariateGaussian m S) (volume : Measure (EuclideanSpace ℝ ι))
  have hrn := TauCeti.Probability.rnDeriv_multivariateGaussian hS m
  have hform : (fun z : EuclideanSpace ℝ ι ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S z)) =
      fun z ↦ -⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫ / 2 +
        (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) +
          -(1 : ℝ) / 2 * Real.log S.det) := funext fun z ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    have hp1 : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
    have hp2 : 0 < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet _
    rw [Real.log_mul (mul_pos hp1 hp2).ne' (Real.exp_pos _).ne',
      Real.log_mul hp1.ne' hp2.ne', Real.log_rpow (by positivity),
      Real.log_rpow hdet, Real.log_exp]
    ring
  have hint_quad : Integrable (fun z : EuclideanSpace ℝ ι ↦
      -⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫ / 2) (multivariateGaussian m S) :=
    (InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      (P := multivariateGaussian m S) IsGaussian.memLp_two_id S⁻¹ m).neg.div_const 2
  have hint_log : Integrable (fun z : EuclideanSpace ℝ ι ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S z))
      (multivariateGaussian m S) := by
    rw [hform]
    exact hint_quad.add (integrable_const _)
  have hint_vol : Integrable (fun z : EuclideanSpace ℝ ι ↦
      ((multivariateGaussian m S).rnDeriv volume z).toReal *
        Real.log ((multivariateGaussian m S).rnDeriv volume z).toReal) volume := by
    have hmul : Integrable (fun z : EuclideanSpace ℝ ι ↦
        ((multivariateGaussian m S).rnDeriv volume z).toReal *
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S z)) volume :=
      (integrable_rnDeriv_smul_iff hac).mpr hint_log
    refine hmul.congr ?_
    filter_upwards [hrn] with z hz
    rw [hz, TauCeti.Probability.toReal_multivariateGaussianPDF]
  have hent := InformationTheory.relDiffEntropy_of_integrable hac hint_vol
  have hent_val := InformationTheory.multivariateDiffEntropy_multivariateGaussian_eq_half_log m hS
  rw [InformationTheory.multivariateDiffEntropy_def, hent, EReal.coe_eq_coe_iff] at hent_val
  have h_eq : ∫ z, Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S z)
      ∂multivariateGaussian m S =
      ∫ z, ((multivariateGaussian m S).rnDeriv volume z).toReal *
        Real.log ((multivariateGaussian m S).rnDeriv volume z).toReal ∂volume := by
    have hsmul : (fun z : EuclideanSpace ℝ ι ↦
        ((multivariateGaussian m S).rnDeriv volume z).toReal *
          Real.log ((multivariateGaussian m S).rnDeriv volume z).toReal) =
        fun z ↦ ((multivariateGaussian m S).rnDeriv volume z).toReal •
          Real.log ((multivariateGaussian m S).rnDeriv volume z).toReal :=
      funext fun _ ↦ smul_eq_mul _ _
    rw [hsmul, integral_rnDeriv_smul hac]
    refine integral_congr_ae (hac.ae_le ?_)
    filter_upwards [hrn] with z hz
    rw [hz, TauCeti.Probability.toReal_multivariateGaussianPDF]
  refine ⟨hint_log, ?_⟩
  rw [h_eq]
  linarith

/-- Closed-form base-2 differential entropy of a nondegenerate multivariate lognormal law. -/
theorem diffEntropyBits_multivariateLogNormal [DecidableEq ι] (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    diffEntropyBits (TauCeti.Probability.multivariateLogNormalMeasure m S) =
      lognormalDiffEntropyBits m S := by
  set μ := TauCeti.Probability.multivariateLogNormalMeasure m S
  set γ := multivariateGaussian m S
  let expVec : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun z ↦ WithLp.toLp 2 (fun i ↦ Real.exp (z i))
  let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hexp_meas : Measurable expVec := by fun_prop
  have hac : μ ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
    rw [show μ = volume.withDensity (TauCeti.Probability.multivariateLogNormalPDF m S) from
      TauCeti.Probability.multivariateLogNormalMeasure_eq_withDensity m hS]
    exact withDensity_absolutelyContinuous _ _
  let _ := Measure.haveLebesgueDecomposition_of_sigmaFinite
    μ (volume : Measure (EuclideanSpace ℝ ι))
  have hrn := TauCeti.Probability.rnDeriv_multivariateLogNormalMeasure m hS
  have hsum_inner : ∀ z : EuclideanSpace ℝ ι, ∑ i, z i = ⟪ones, z⟫ := fun z ↦ by
    simp [ones, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hlog_comp : (fun z : EuclideanSpace ℝ ι ↦
      Real.log (TauCeti.Probability.multivariateLogNormalPDFReal m S (expVec z))) =
      fun z ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S z) -
        ⟪ones, z⟫ := funext fun z ↦ by
    rw [TauCeti.Probability.multivariateLogNormalPDFReal_of_pos m S
      (fun i ↦ Real.exp_pos (z i)), ← hsum_inner z]
    have hlog_id : WithLp.toLp 2 (fun i ↦ Real.log (expVec z i)) = z := by
      ext i
      simp [expVec]
    rw [hlog_id, ← Real.exp_sum,
      Real.log_div (TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos m z).ne'
        (Real.exp_pos _).ne',
      Real.log_exp]
  obtain ⟨hint_g, hint_g_val⟩ := integrable_log_multivariateGaussianPDFReal m hS
  have hint_id : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) γ :=
    (IsGaussian.memLp_two_id (μ := γ)).integrable one_le_two
  have hint_sum : Integrable (fun z : EuclideanSpace ℝ ι ↦ ⟪ones, z⟫) γ :=
    (innerSL ℝ ones).integrable_comp hint_id
  have hint_comp : Integrable (fun z : EuclideanSpace ℝ ι ↦
      Real.log (TauCeti.Probability.multivariateLogNormalPDFReal m S (expVec z))) γ := by
    rw [hlog_comp]
    exact hint_g.sub hint_sum
  have hint_log_μ : Integrable (fun x : EuclideanSpace ℝ ι ↦
      Real.log (TauCeti.Probability.multivariateLogNormalPDFReal m S x)) μ := by
    rw [show μ = γ.map expVec from TauCeti.Probability.multivariateLogNormalMeasure_def m S]
    exact (integrable_map_measure
      ((TauCeti.Probability.measurable_multivariateLogNormalPDFReal m S).log.aestronglyMeasurable)
      hexp_meas.aemeasurable).mpr hint_comp
  have hint_vol : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal) volume := by
    have hmul : Integrable (fun x : EuclideanSpace ℝ ι ↦
        (μ.rnDeriv volume x).toReal *
          Real.log (TauCeti.Probability.multivariateLogNormalPDFReal m S x)) volume :=
      (integrable_rnDeriv_smul_iff hac).mpr hint_log_μ
    refine hmul.congr ?_
    filter_upwards [hrn] with x hx
    rw [hx, TauCeti.Probability.toReal_multivariateLogNormalPDF]
  have hent := InformationTheory.relDiffEntropy_of_integrable hac hint_vol
  have hinner_int : ∫ z, ⟪ones, z⟫ ∂γ = ⟪ones, ∫ z, z ∂γ⟫ :=
    ContinuousLinearMap.integral_comp_comm (innerSL ℝ ones) hint_id
  have hint_log_val : ∫ x, Real.log (TauCeti.Probability.multivariateLogNormalPDFReal m S x) ∂μ =
      -((1 / 2 : ℝ) * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) +
        ∑ i, m i) := by
    rw [show μ = γ.map expVec from TauCeti.Probability.multivariateLogNormalMeasure_def m S,
      integral_map hexp_meas.aemeasurable
        (TauCeti.Probability.measurable_multivariateLogNormalPDFReal m S).log.aestronglyMeasurable,
      hlog_comp, integral_sub hint_g hint_sum, hint_g_val, hinner_int,
      ProbabilityTheory.integral_id_multivariateGaussian, ← hsum_inner m]
    ring
  have hint_rn_val : ∫ x, (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal
      ∂volume =
      -((1 / 2 : ℝ) * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) +
        ∑ i, m i) := by
    have hsmul : (fun x : EuclideanSpace ℝ ι ↦
        (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal) =
        fun x ↦ (μ.rnDeriv volume x).toReal • Real.log (μ.rnDeriv volume x).toReal :=
      funext fun _ ↦ smul_eq_mul _ _
    rw [hsmul, integral_rnDeriv_smul hac, ← hint_log_val]
    refine integral_congr_ae (hac.ae_le ?_)
    filter_upwards [hrn] with x hx
    rw [hx, TauCeti.Probability.toReal_multivariateLogNormalPDF]
  rw [diffEntropyBits_def, lognormalDiffEntropyBits_def,
    InformationTheory.multivariateDiffEntropy_def, hent, EReal.toReal_coe, hint_rn_val,
    neg_neg]

end Entropy

/-! ### 4. Block covariance matrix and mutual information -/

section MutualInfo

variable {ιX ιY : Type*}

/-- Block covariance matrix `[[SX, CXY], [CXYᵀ, SY]]` on `ιX ⊕ ιY`. -/
def blockCovMatrix (SX : Matrix ιX ιX ℝ) (CXY : Matrix ιX ιY ℝ) (SY : Matrix ιY ιY ℝ) :
    Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ :=
  Matrix.fromBlocks SX CXY CXYᵀ SY

/-- Definitional unfolding of `blockCovMatrix`. -/
theorem blockCovMatrix_def (SX : Matrix ιX ιX ℝ) (CXY : Matrix ιX ιY ℝ)
    (SY : Matrix ιY ιY ℝ) :
    blockCovMatrix SX CXY SY = Matrix.fromBlocks SX CXY CXYᵀ SY := (rfl)

@[simp]
theorem blockCovMatrix_apply_inl_inl (SX : Matrix ιX ιX ℝ) (CXY : Matrix ιX ιY ℝ)
    (SY : Matrix ιY ιY ℝ) (i j : ιX) :
    blockCovMatrix SX CXY SY (Sum.inl i) (Sum.inl j) = SX i j := by
  simp [blockCovMatrix_def]

@[simp]
theorem blockCovMatrix_apply_inl_inr (SX : Matrix ιX ιX ℝ) (CXY : Matrix ιX ιY ℝ)
    (SY : Matrix ιY ιY ℝ) (i : ιX) (j : ιY) :
    blockCovMatrix SX CXY SY (Sum.inl i) (Sum.inr j) = CXY i j := by
  simp [blockCovMatrix_def]

@[simp]
theorem blockCovMatrix_apply_inr_inl (SX : Matrix ιX ιX ℝ) (CXY : Matrix ιX ιY ℝ)
    (SY : Matrix ιY ιY ℝ) (i : ιY) (j : ιX) :
    blockCovMatrix SX CXY SY (Sum.inr i) (Sum.inl j) = CXY j i := by
  simp [blockCovMatrix_def]

@[simp]
theorem blockCovMatrix_apply_inr_inr (SX : Matrix ιX ιX ℝ) (CXY : Matrix ιX ιY ℝ)
    (SY : Matrix ιY ιY ℝ) (i j : ιY) :
    blockCovMatrix SX CXY SY (Sum.inr i) (Sum.inr j) = SY i j := by
  simp [blockCovMatrix_def]

/-- Mutual information (in bits) of jointly lognormal vectors with marginal log-covariances
`SX`, `SY` and joint log-covariance `SXY`. -/
def lognormalMutualInfo [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    (SX : Matrix ιX ιX ℝ) (SY : Matrix ιY ιY ℝ)
    (SXY : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) * Real.log ((SX.det * SY.det) / SXY.det)

/-- Definitional unfolding of `lognormalMutualInfo`. -/
theorem lognormalMutualInfo_def [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    (SX : Matrix ιX ιX ℝ) (SY : Matrix ιY ιY ℝ)
    (SXY : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    lognormalMutualInfo SX SY SXY =
      (1 / (2 * Real.log 2)) * Real.log ((SX.det * SY.det) / SXY.det) := (rfl)

/-- Derivation of `lognormalMutualInfo` from marginal minus joint base-2 differential
entropies. -/
theorem lognormalMutualInfo_eq_diffEntropyBits_sub
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY) (mXY : EuclideanSpace ℝ (ιX ⊕ ιY))
    (hmX : ∀ i, mXY (Sum.inl i) = mX i) (hmY : ∀ j, mXY (Sum.inr j) = mY j)
    {SX : Matrix ιX ιX ℝ} {SY : Matrix ιY ιY ℝ} {SXY : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ}
    (hX : SX.PosDef) (hY : SY.PosDef) (hXY : SXY.PosDef) :
    diffEntropyBits (TauCeti.Probability.multivariateLogNormalMeasure mX SX) +
      diffEntropyBits (TauCeti.Probability.multivariateLogNormalMeasure mY SY) -
      diffEntropyBits (TauCeti.Probability.multivariateLogNormalMeasure mXY SXY) =
        lognormalMutualInfo SX SY SXY := by
  rw [diffEntropyBits_multivariateLogNormal mX hX,
    diffEntropyBits_multivariateLogNormal mY hY,
    diffEntropyBits_multivariateLogNormal mXY hXY,
    lognormalDiffEntropyBits_def, lognormalDiffEntropyBits_def,
    lognormalDiffEntropyBits_def, lognormalMutualInfo_def]
  have hsum_m : ∑ u : ιX ⊕ ιY, mXY u = (∑ i, mX i) + ∑ j, mY j := by
    rw [Fintype.sum_sum_type]
    simp [hmX, hmY]
  have hdetX : 0 < SX.det := hX.det_pos
  have hdetY : 0 < SY.det := hY.det_pos
  have hdetXY : 0 < SXY.det := hXY.det_pos
  set c : ℝ := 2 * Real.pi * Real.exp 1
  have hc_pos : 0 < c := by positivity
  have hcard : c ^ Fintype.card (ιX ⊕ ιY) = c ^ Fintype.card ιX * c ^ Fintype.card ιY := by
    rw [Fintype.card_sum, pow_add]
  have hlog_comb :
      Real.log (c ^ Fintype.card ιX * SX.det) +
        Real.log (c ^ Fintype.card ιY * SY.det) -
        Real.log (c ^ Fintype.card (ιX ⊕ ιY) * SXY.det) =
      Real.log ((SX.det * SY.det) / SXY.det) := by
    rw [← Real.log_mul (mul_pos (pow_pos hc_pos _) hdetX).ne'
          (mul_pos (pow_pos hc_pos _) hdetY).ne',
      ← Real.log_div
          (mul_pos (mul_pos (pow_pos hc_pos _) hdetX)
            (mul_pos (pow_pos hc_pos _) hdetY)).ne'
          (mul_pos (pow_pos hc_pos _) hdetXY).ne',
      hcard]
    congr 1
    have hcX : c ^ Fintype.card ιX ≠ 0 := pow_ne_zero _ hc_pos.ne'
    have hcY : c ^ Fintype.card ιY ≠ 0 := pow_ne_zero _ hc_pos.ne'
    field_simp [hcX, hcY]
  rw [hsum_m]
  have h_arith :
      ((1 / 2 : ℝ) * Real.log (c ^ Fintype.card ιX * SX.det) + ∑ i, mX i) / Real.log 2 +
        ((1 / 2 : ℝ) * Real.log (c ^ Fintype.card ιY * SY.det) + ∑ j, mY j) / Real.log 2 -
        ((1 / 2 : ℝ) * Real.log (c ^ Fintype.card (ιX ⊕ ιY) * SXY.det) +
          ((∑ i, mX i) + ∑ j, mY j)) / Real.log 2 =
      (1 / (2 * Real.log 2)) *
        (Real.log (c ^ Fintype.card ιX * SX.det) +
          Real.log (c ^ Fintype.card ιY * SY.det) -
          Real.log (c ^ Fintype.card (ιX ⊕ ιY) * SXY.det)) := by
    ring
  rw [h_arith, hlog_comb]

private lemma klDiv_map_left_inverse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : α → β} {g : β → α} (hf : Measurable f) (hg : Measurable g)
    (hgf : g ∘ f = id) :
    InformationTheory.klDiv (P.map f) (Q.map f) = InformationTheory.klDiv P Q := by
  refine le_antisymm (InformationTheory.klDiv_map_le P Q hf) ?_
  have h := InformationTheory.klDiv_map_le (P.map f) (Q.map f) hg
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, hgf, Measure.map_id, Measure.map_id] at h

private lemma posDef_fromBlocks_zero_of_posDef [Finite ιX] [Finite ιY]
    {SX : Matrix ιX ιX ℝ} {SY : Matrix ιY ιY ℝ}
    (hX : SX.PosDef) (hY : SY.PosDef) :
    (blockCovMatrix SX 0 SY).PosDef := by
  cases nonempty_fintype ιX
  cases nonempty_fintype ιY
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext (i | j) (k | l) <;> simp only [blockCovMatrix_def, Matrix.conjTranspose_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.transpose_apply, star_zero]
    · exact hX.isHermitian.apply i k
    · exact hY.isHermitian.apply j l
  · have hquad : star v ⬝ᵥ (blockCovMatrix SX 0 SY).mulVec v =
        star (v ∘ Sum.inl) ⬝ᵥ SX.mulVec (v ∘ Sum.inl) +
          star (v ∘ Sum.inr) ⬝ᵥ SY.mulVec (v ∘ Sum.inr) := by
      simp [blockCovMatrix_def, dotProduct, Fintype.sum_sum_type, Matrix.mulVec,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    rw [hquad]
    have hnonnegX : 0 ≤ star (v ∘ Sum.inl) ⬝ᵥ SX.mulVec (v ∘ Sum.inl) :=
      hX.posSemidef.dotProduct_mulVec_nonneg _
    have hnonnegY : 0 ≤ star (v ∘ Sum.inr) ⬝ᵥ SY.mulVec (v ∘ Sum.inr) :=
      hY.posSemidef.dotProduct_mulVec_nonneg _
    have hne : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hv
      ext (i | j)
      · exact congrFun hcon.1 i
      · exact congrFun hcon.2 j
    rcases hne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (hX.dotProduct_mulVec_pos h1) hnonnegY
    · exact add_pos_of_nonneg_of_pos hnonnegX (hY.dotProduct_mulVec_pos h2)

/-- Equivalence between `InformationTheory.mutualInfoRV` divided by `Real.log 2` and
`lognormalMutualInfo` for jointly lognormal random vectors. -/
theorem toReal_mutualInfoRV_multivariateLogNormal_div_log_two
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    (mXY : EuclideanSpace ℝ (ιX ⊕ ιY))
    {SX : Matrix ιX ιX ℝ} {CXY : Matrix ιX ιY ℝ} {SY : Matrix ιY ιY ℝ}
    (hX : SX.PosDef) (hY : SY.PosDef)
    (hXY : (blockCovMatrix SX CXY SY).PosDef) :
    (InformationTheory.mutualInfoRV
        (fun x : EuclideanSpace ℝ (ιX ⊕ ιY) ↦ WithLp.toLp 2 (fun i ↦ x (Sum.inl i)))
        (fun x : EuclideanSpace ℝ (ιX ⊕ ιY) ↦ WithLp.toLp 2 (fun j ↦ x (Sum.inr j)))
        (TauCeti.Probability.multivariateLogNormalMeasure mXY
          (blockCovMatrix SX CXY SY))).toReal / Real.log 2 =
      lognormalMutualInfo SX SY (blockCovMatrix SX CXY SY) := by
  set SXY := blockCovMatrix SX CXY SY
  set μXY := TauCeti.Probability.multivariateLogNormalMeasure mXY SXY
  set γXY := multivariateGaussian mXY SXY
  let mX : EuclideanSpace ℝ ιX := WithLp.toLp 2 (fun i ↦ mXY (Sum.inl i))
  let mY : EuclideanSpace ℝ ιY := WithLp.toLp 2 (fun j ↦ mXY (Sum.inr j))
  let projX : EuclideanSpace ℝ (ιX ⊕ ιY) → EuclideanSpace ℝ ιX :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ x (Sum.inl i))
  let projY : EuclideanSpace ℝ (ιX ⊕ ιY) → EuclideanSpace ℝ ιY :=
    fun x ↦ WithLp.toLp 2 (fun j ↦ x (Sum.inr j))
  let split : EuclideanSpace ℝ (ιX ⊕ ιY) → EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY :=
    fun x ↦ (projX x, projY x)
  let join : EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY → EuclideanSpace ℝ (ιX ⊕ ιY) :=
    fun p ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ p.1 i) (fun j ↦ p.2 j))
  let expProd : EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY →
      EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY :=
    fun p ↦ (WithLp.toLp 2 (fun i ↦ Real.exp (p.1 i)),
      WithLp.toLp 2 (fun j ↦ Real.exp (p.2 j)))
  let logProd : EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY →
      EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY :=
    fun p ↦ (WithLp.toLp 2 (fun i ↦ Real.log (p.1 i)),
      WithLp.toLp 2 (fun j ↦ Real.log (p.2 j)))
  have hsplit_meas : Measurable split := (by fun_prop : Measurable projX).prodMk (by fun_prop)
  have hjoin_pi : Measurable (fun p : EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
      Sum.elim (fun i ↦ p.1 i) (fun j ↦ p.2 j)) :=
    measurable_pi_iff.mpr fun u ↦ by
      rcases u with i | j
      · simp only [Sum.elim_inl]
        fun_prop
      · simp only [Sum.elim_inr]
        fun_prop
  have hjoin_meas : Measurable join :=
    (by fun_prop : Measurable (WithLp.toLp 2 :
      (ιX ⊕ ιY → ℝ) → EuclideanSpace ℝ (ιX ⊕ ιY))).comp hjoin_pi
  have hexp_meas : Measurable expProd := by fun_prop
  have hlog_meas : Measurable logProd := by fun_prop
  have hjoin_split : join ∘ split = id := funext fun x ↦ by
    ext (i | j) <;> simp [join, split, projX, projY]
  have hlog_exp : logProd ∘ expProd = id := funext fun p ↦ by
    ext i <;> simp [logProd, expProd]
  have hsubX : SXY.submatrix Sum.inl Sum.inl = SX := rfl
  have hsubY : SXY.submatrix Sum.inr Sum.inr = SY := rfl
  have hγX : γXY.map projX = multivariateGaussian mX SX := by
    have h := TauCeti.Probability.map_comp_multivariateGaussian mXY hXY.posSemidef Sum.inl
    rwa [hsubX] at h
  have hγY : γXY.map projY = multivariateGaussian mY SY := by
    have h := TauCeti.Probability.map_comp_multivariateGaussian mXY hXY.posSemidef Sum.inr
    rwa [hsubY] at h
  have hμ_split : μXY.map split = (γXY.map split).map expProd := by
    rw [show μXY = γXY.map (fun z ↦ WithLp.toLp 2 (fun u ↦ Real.exp (z u))) from
        TauCeti.Probability.multivariateLogNormalMeasure_def mXY SXY,
      Measure.map_map hsplit_meas (by fun_prop), Measure.map_map hexp_meas hsplit_meas]
    rfl
  have hμX : (μXY.map split).fst =
      (multivariateGaussian mX SX).map (fun a ↦ WithLp.toLp 2 (fun i ↦ Real.exp (a i))) := by
    rw [Measure.fst, Measure.map_map measurable_fst hsplit_meas]
    change μXY.map projX = _
    rw [show μXY = γXY.map (fun z ↦ WithLp.toLp 2 (fun u ↦ Real.exp (z u))) from
        TauCeti.Probability.multivariateLogNormalMeasure_def mXY SXY,
      Measure.map_map (by fun_prop) (by fun_prop), ← hγX,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hμY : (μXY.map split).snd =
      (multivariateGaussian mY SY).map (fun b ↦ WithLp.toLp 2 (fun j ↦ Real.exp (b j))) := by
    rw [Measure.snd, Measure.map_map measurable_snd hsplit_meas]
    change μXY.map projY = _
    rw [show μXY = γXY.map (fun z ↦ WithLp.toLp 2 (fun u ↦ Real.exp (z u))) from
        TauCeti.Probability.multivariateLogNormalMeasure_def mXY SXY,
      Measure.map_map (by fun_prop) (by fun_prop), ← hγY,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  set SDiag := blockCovMatrix SX 0 SY
  set γDiag := multivariateGaussian mXY SDiag
  have hDiag_pd : SDiag.PosDef := posDef_fromBlocks_zero_of_posDef hX hY
  have hγDiagX : γDiag.map projX = multivariateGaussian mX SX :=
    TauCeti.Probability.map_comp_multivariateGaussian mXY hDiag_pd.posSemidef Sum.inl
  have hγDiagY : γDiag.map projY = multivariateGaussian mY SY :=
    TauCeti.Probability.map_comp_multivariateGaussian mXY hDiag_pd.posSemidef Sum.inr
  have hindep : IndepFun projX projY γDiag :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff mXY hDiag_pd.posSemidef).mpr
      rfl
  have hγDiag_split : γDiag.map split =
      (multivariateGaussian mX SX).prod (multivariateGaussian mY SY) := by
    rw [← hγDiagX, ← hγDiagY]
    exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (by fun_prop : Measurable projX).aemeasurable
      (by fun_prop : Measurable projY).aemeasurable).mp hindep
  have hprod_eq : (μXY.map split).fst.prod (μXY.map split).snd = (γDiag.map split).map expProd := by
    rw [hμX, hμY, hγDiag_split,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    rfl
  have hkl : InformationTheory.mutualInfoRV projX projY μXY =
      InformationTheory.klDiv γXY γDiag := by
    rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def]
    change InformationTheory.klDiv (μXY.map split)
      ((μXY.map split).fst.prod (μXY.map split).snd) = _
    rw [hprod_eq, hμ_split,
      klDiv_map_left_inverse (γXY.map split) (γDiag.map split) hexp_meas hlog_meas hlog_exp,
      klDiv_map_left_inverse γXY γDiag hsplit_meas hjoin_meas hjoin_split]
  have htoReal := InformationTheory.toReal_klDiv_multivariateGaussian_same_mean mXY hXY hDiag_pd
  have hdet_diag : SDiag.det = SX.det * SY.det := by
    rw [show SDiag = Matrix.fromBlocks SX 0 0 SY from rfl, Matrix.det_fromBlocks_zero₁₂]
  have hunitX : IsUnit SX := by
    let := SX.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hX.det_pos.ne')
    exact isUnit_of_invertible SX
  have hunitY : IsUnit SY := by
    let := SY.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hY.det_pos.ne')
    exact isUnit_of_invertible SY
  have hinv_diag : SDiag⁻¹ = Matrix.fromBlocks SX⁻¹ 0 0 SY⁻¹ := by
    rw [show SDiag = Matrix.fromBlocks SX 0 0 SY from rfl,
      Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff SX 0 SY (iff_of_true hunitX hunitY)]
    simp
  have htrace : (SDiag⁻¹ * SXY).trace = (Fintype.card (ιX ⊕ ιY) : ℝ) := by
    rw [hinv_diag, show SXY = Matrix.fromBlocks SX CXY CXYᵀ SY from rfl,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_mul, add_zero, zero_add]
    change (SX⁻¹ * SX).trace + (SY⁻¹ * SY).trace = _
    rw [Matrix.nonsing_inv_mul SX (isUnit_iff_ne_zero.mpr hX.det_pos.ne'),
      Matrix.nonsing_inv_mul SY (isUnit_iff_ne_zero.mpr hY.det_pos.ne'),
      Matrix.trace_one, Matrix.trace_one, Fintype.card_sum, Nat.cast_add]
  rw [hkl, htoReal, hdet_diag, htrace, sub_add_cancel, lognormalMutualInfo_def]
  ring

end MutualInfo

/-! ### 5. Schur determinant and Schur-complement mutual information identities -/

section Schur

variable {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]

/-- First Schur determinant identity:
`det (blockCovMatrix SX CXY SY) = det SX * det (SY - CXYᵀ * SX⁻¹ * CXY)`. -/
theorem det_blockCovMatrix_eq_schur₁
    {SX : Matrix ιX ιX ℝ} (hX : SX.PosDef)
    (CXY : Matrix ιX ιY ℝ) (SY : Matrix ιY ιY ℝ) :
    (blockCovMatrix SX CXY SY).det =
      SX.det * (SY - CXYᵀ * SX⁻¹ * CXY).det := by
  have hunitX : IsUnit SX.det := isUnit_iff_ne_zero.mpr hX.det_pos.ne'
  let : Invertible SX := SX.invertibleOfIsUnitDet hunitX
  rw [blockCovMatrix_def, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- Second Schur determinant identity:
`det (blockCovMatrix SX CXY SY) = det SY * det (SX - CXY * SY⁻¹ * CXYᵀ)`. -/
theorem det_blockCovMatrix_eq_schur₂
    (SX : Matrix ιX ιX ℝ) (CXY : Matrix ιX ιY ℝ)
    {SY : Matrix ιY ιY ℝ} (hY : SY.PosDef) :
    (blockCovMatrix SX CXY SY).det =
      SY.det * (SX - CXY * SY⁻¹ * CXYᵀ).det := by
  have hunitY : IsUnit SY.det := isUnit_iff_ne_zero.mpr hY.det_pos.ne'
  let : Invertible SY := SY.invertibleOfIsUnitDet hunitY
  rw [blockCovMatrix_def, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]

/-- First Schur-complement form of lognormal mutual information. -/
theorem lognormalMutualInfo_eq_schur₁
    {SX : Matrix ιX ιX ℝ} (hX : SX.PosDef)
    (CXY : Matrix ιX ιY ℝ) (SY : Matrix ιY ιY ℝ) :
    lognormalMutualInfo SX SY (blockCovMatrix SX CXY SY) =
      (1 / Real.log 4) * Real.log (SY.det / (SY - CXYᵀ * SX⁻¹ * CXY).det) := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [lognormalMutualInfo_def, det_blockCovMatrix_eq_schur₁ hX CXY SY, hlog4,
    mul_div_mul_left _ _ hX.det_pos.ne']

/-- Second Schur-complement form of lognormal mutual information. -/
theorem lognormalMutualInfo_eq_schur₂
    (SX : Matrix ιX ιX ℝ) (CXY : Matrix ιX ιY ℝ)
    {SY : Matrix ιY ιY ℝ} (hY : SY.PosDef) :
    lognormalMutualInfo SX SY (blockCovMatrix SX CXY SY) =
      (1 / Real.log 4) * Real.log (SX.det / (SX - CXY * SY⁻¹ * CXYᵀ).det) := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [lognormalMutualInfo_def, det_blockCovMatrix_eq_schur₂ SX CXY hY, hlog4,
    mul_comm SY.det, mul_div_mul_right _ _ hY.det_pos.ne']

/-- Third (normalized) Schur-complement form of lognormal mutual information. -/
theorem lognormalMutualInfo_eq_schur_inv
    {SX : Matrix ιX ιX ℝ} (hX : SX.PosDef)
    (CXY : Matrix ιX ιY ℝ)
    {SY : Matrix ιY ιY ℝ} (hY : SY.PosDef) :
    lognormalMutualInfo SX SY (blockCovMatrix SX CXY SY) =
      (1 / Real.log 4) * Real.log (1 / (1 - SX⁻¹ * CXY * SY⁻¹ * CXYᵀ).det) := by
  have hunitX : IsUnit SX.det := isUnit_iff_ne_zero.mpr hX.det_pos.ne'
  have hfac : SX - CXY * SY⁻¹ * CXYᵀ =
      SX * (1 - SX⁻¹ * CXY * SY⁻¹ * CXYᵀ) := by
    simp only [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv SX hunitX, Matrix.one_mul]
  rw [lognormalMutualInfo_eq_schur₂ SX CXY hY, hfac, Matrix.det_mul,
    div_mul_eq_div_div, div_self hX.det_pos.ne']

end Schur

/-! ### 6. Domain-authentic non-vacuity witness -/

section Witness

private def witnessSigmaX : Matrix (Fin 1) (Fin 1) ℝ := 1

private def witnessSigmaY : Matrix (Fin 1) (Fin 1) ℝ := 1

private def witnessCovXY : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

private lemma witnessSigmaX_posDef : witnessSigmaX.PosDef := Matrix.PosDef.one

private lemma witnessSigmaY_posDef : witnessSigmaY.PosDef := Matrix.PosDef.one

private lemma witnessBlock_posDef :
    (blockCovMatrix witnessSigmaX witnessCovXY witnessSigmaY).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext (i | i) (k | k) <;> fin_cases i <;> fin_cases k <;>
      simp [blockCovMatrix_def, witnessSigmaX, witnessSigmaY, witnessCovXY]
  · set a : ℝ := v (Sum.inl 0)
    set b : ℝ := v (Sum.inr 0)
    have hquad : star v ⬝ᵥ (blockCovMatrix witnessSigmaX witnessCovXY witnessSigmaY).mulVec v =
        (a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2 := by
      simp [a, b, blockCovMatrix_def, witnessSigmaX, witnessSigmaY, witnessCovXY,
        dotProduct, Fintype.sum_sum_type, Matrix.mulVec,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      ring
    rw [hquad]
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hv
      ext (i | i) <;> fin_cases i
      · exact hcon.1
      · exact hcon.2
    rcases hab with ha | hb
    · by_cases hb0 : b = 0
      · rw [hb0]
        simp only [zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero]
        positivity
      · positivity
    · positivity

/-- Concrete non-vacuity witness: a symmetric positive-definite block covariance matrix on
`Fin 1 ⊕ Fin 1` with unit marginal log-variances and cross-covariance `1 / 2` has strictly
positive mutual information `(1 / (2 * log 2)) * log (4 / 3)`. -/
theorem exists_posDef_blockCovMatrix_mutualInfo_pos :
    ∃ (SX : Matrix (Fin 1) (Fin 1) ℝ) (CXY : Matrix (Fin 1) (Fin 1) ℝ)
      (SY : Matrix (Fin 1) (Fin 1) ℝ),
      SX.PosDef ∧ SY.PosDef ∧ (blockCovMatrix SX CXY SY).PosDef ∧
      0 < lognormalMutualInfo SX SY (blockCovMatrix SX CXY SY) := by
  refine ⟨witnessSigmaX, witnessCovXY, witnessSigmaY,
    witnessSigmaX_posDef, witnessSigmaY_posDef, witnessBlock_posDef, ?_⟩
  rw [lognormalMutualInfo_eq_schur₁ witnessSigmaX_posDef witnessCovXY witnessSigmaY]
  have hdetY : witnessSigmaY.det = 1 := Matrix.det_one
  have hschur : (witnessSigmaY - witnessCovXYᵀ * witnessSigmaX⁻¹ * witnessCovXY).det = 3 / 4 := by
    simp [witnessSigmaX, witnessSigmaY, witnessCovXY, Matrix.mul_apply, Function.swap]
    norm_num
  rw [hdetY, hschur]
  have hdiv : (1 : ℝ) / (3 / 4) = 4 / 3 := by norm_num
  rw [hdiv]
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  positivity

end Witness

end Papers.arxiv_2307_00017
