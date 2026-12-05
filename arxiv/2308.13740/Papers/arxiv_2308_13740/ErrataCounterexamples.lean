module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian-Qian Zhou, Han Zhao, Ze-Chun Hu,
   Renming Song, "Some new results on Gaussian product inequalities", arXiv:2308.13740,
   https://arxiv.org/abs/2308.13740, DOI: https://doi.org/10.1016/j.jmaa.2023.127907. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Moments.GaussianProductBivariate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexamples for Compiled-Source Discrepancies in `arXiv:2308.13740`

This module constructs explicit counterexamples on canonical centered multivariate Gaussian
measures `ProbabilityTheory.multivariateGaussian 0 Σ` with positive definite covariance matrices
`Σ`, verified unconditionally under standard Lean axioms, for three printed inequalities in
`main.tex` (`arXiv:2308.13740`):

1. **Proposition 1.7 (`\label{th-5}`, eq. `(1.15)`, `main.tex:217-228`, `778-780`)**: The lower
   bound omits the exponent `α₃ / 2` on `det(Σ) / (1 - a²)`. For `prop17CounterexampleCov`
   (entries `1` on diagonal, `1/2` at `(0, 2)` and `(2, 0)`, `0` elsewhere) and
   `(α₁, α₂, α₃) = (9/10, 1/2, 4)`, the printed
   bound strictly exceeds the joint expectation (`3600/1600 > 2901/1600`), whereas the repaired
   factor `(det(Σ) / (1 - a²)) ^ (α₃ / 2)` yields `2700/1600 ≤ 2901/1600`.
2. **Remark 1.2(ii) (`main.tex:158-160`)**: The lower bound omits the exponent `α₂ / 2` on
   `1 - ρ₁₂²`. For `remark12CounterexampleCov` (diagonal `1`, off-diagonal `1/2`) and
   `(α₁, α₂) = (-9/10, 4)`, the printed bound
   strictly fails (`3600/1600 > 2901/1600`), whereas `(1 - ρ₁₂²) ^ (α₂ / 2)` holds.
3. **Remark 1.4(ii) (eq. `(1.12)`, `main.tex:178-183`)**: The printed right-hand side omits both
   the exponent `αₙ` on `|Xₙ|` and a variance-normalization assumption (`Σ_{j,j} = 1` or factor
   `σ_j^{α_j}`). Two independent bivariate Gaussian witnesses (`Σ = I₂` and `Σ = 4 • I₂`) exhibit
   strict failure of each aspect separately.

Every witness verifies `IsProbabilityMeasure`, `HasGaussianLaw`, zero mean, positive definiteness
of `Σ`, exact coordinate covariances, and explicit `Integrable` proofs for every expectation
appearing in the inequality.

## Main declarations

- `Papers.arxiv_2308_13740.prop17CounterexampleCov`, `prop17CounterexampleCov_posDef`,
  `prop17CounterexampleCov_det`
- `Papers.arxiv_2308_13740.remark12CounterexampleCov`, `remark12CounterexampleCov_posDef`,
  `remark12CounterexampleCov_det`
- `Papers.arxiv_2308_13740.counterexample_prop_1_7`, `counterexample_prop_1_7_repaired_holds`
- `Papers.arxiv_2308_13740.counterexample_remark_1_2_ii`,
  `counterexample_remark_1_2_ii_repaired_holds`
- `Papers.arxiv_2308_13740.counterexample_remark_1_4_ii_missing_exponent`,
  `Papers.arxiv_2308_13740.counterexample_remark_1_4_ii_unnormalized_variance`
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory WithLp
open scoped BigOperators NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2308_13740

/-! ### 1. Positive Definite Witness Covariance Matrices -/

/-- Bivariate correlation matrix with diagonal `1` and off-diagonal `1/2` used for the
Remark 1.2(ii) witness. -/
noncomputable def remark12CounterexampleCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 1]]

/-- Unfolding identity for `remark12CounterexampleCov`. -/
theorem remark12CounterexampleCov_def :
    remark12CounterexampleCov = Matrix.of ![![1, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 1]] := rfl

/-- `remark12CounterexampleCov` is symmetric positive definite. -/
theorem remark12CounterexampleCov_posDef : remark12CounterexampleCov.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [remark12CounterexampleCov]
  · have hq : star x ⬝ᵥ (remark12CounterexampleCov *ᵥ x) =
        (x 0 + x 1 / 2) ^ 2 + (3 / 4 : ℝ) * (x 1) ^ 2 := by
      simp [remark12CounterexampleCov, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    by_contra hle
    push Not at hle
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 1)]
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1 / 2), h1]
    exact hx (by ext i; fin_cases i <;> assumption)

/-- Determinant of `remark12CounterexampleCov` equals `3 / 4`. -/
theorem remark12CounterexampleCov_det : remark12CounterexampleCov.det = 3 / 4 := by
  rw [remark12CounterexampleCov_def, Matrix.det_fin_two]
  norm_num

/-- Trivariate correlation matrix (`a = 0`, `b = 1/2`, `c = 0`) used for the
Proposition 1.7 witness. -/
noncomputable def prop17CounterexampleCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, (1 / 2 : ℝ)], ![0, 1, 0], ![(1 / 2 : ℝ), 0, 1]]

/-- Unfolding identity for `prop17CounterexampleCov`. -/
theorem prop17CounterexampleCov_def :
    prop17CounterexampleCov =
      Matrix.of ![![1, 0, (1 / 2 : ℝ)], ![0, 1, 0], ![(1 / 2 : ℝ), 0, 1]] := rfl

/-- `prop17CounterexampleCov` is symmetric positive definite. -/
theorem prop17CounterexampleCov_posDef : prop17CounterexampleCov.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [prop17CounterexampleCov]
  · have hq : star x ⬝ᵥ (prop17CounterexampleCov *ᵥ x) =
        (x 0 + x 2 / 2) ^ 2 + (x 1) ^ 2 + (3 / 4 : ℝ) * (x 2) ^ 2 := by
      simp [prop17CounterexampleCov, dotProduct, mulVec, Fin.sum_univ_three]
      ring
    rw [hq]
    by_contra hle
    push Not at hle
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 2 / 2), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 2 / 2), sq_nonneg (x 1), h2]
    have h0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 2 / 2), h1, h2]
    exact hx (by ext i; fin_cases i <;> assumption)

/-- Determinant of `prop17CounterexampleCov` equals `3 / 4`. -/
theorem prop17CounterexampleCov_det : prop17CounterexampleCov.det = 3 / 4 := by
  rw [prop17CounterexampleCov_def, Matrix.det_fin_three]
  norm_num

/-! ### 2. Standard Gaussian Moments and Exact Bivariate / Trivariate Integrals -/

private noncomputable abbrev γ₁ : Measure ℝ := gaussianReal 0 1

private noncomputable abbrev γ₂ : Measure (ℝ × ℝ) := γ₁.prod γ₁

private noncomputable abbrev γ₃ : Measure ((ℝ × ℝ) × ℝ) := γ₂.prod γ₁

private theorem integral_abs_rpow_add_two_γ₁ {p : ℝ} (hp : -1 < p) :
    ∫ x : ℝ, |x| ^ (p + 2) ∂γ₁ = (p + 1) * ∫ x : ℝ, |x| ^ p ∂γ₁ := by
  have hp2 : -1 < p + 2 := by linarith
  rw [integral_abs_rpow_gaussianReal one_ne_zero hp2,
    integral_abs_rpow_gaussianReal one_ne_zero hp]
  have hpos : 0 < (p + 1) / 2 := by linarith
  have hgam : Real.Gamma ((p + 2 + 1) / 2) = ((p + 1) / 2) * Real.Gamma ((p + 1) / 2) := by
    rw [show (p + 2 + 1) / 2 = (p + 1) / 2 + 1 by ring, Real.Gamma_add_one hpos.ne']
  have hpow : (2 * ((1 : ℝ≥0) : ℝ)) ^ ((p + 2) / 2) =
      (2 * ((1 : ℝ≥0) : ℝ)) ^ (p / 2) * 2 := by
    rw [show (p + 2) / 2 = p / 2 + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
    norm_num
  rw [hgam, hpow]
  ring

private theorem integral_pow_two_γ₁ : ∫ x : ℝ, x ^ 2 ∂γ₁ = 1 := by
  simpa [γ₁] using TauCeti.Probability.integral_sq_gaussianReal 0 1

private theorem integral_pow_four_γ₁ : ∫ x : ℝ, x ^ 4 ∂γ₁ = 3 := by
  simpa [γ₁] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

private theorem integral_pow_one_γ₁ : ∫ x : ℝ, x ∂γ₁ = 0 := by
  simp [γ₁]

private theorem integral_pow_three_γ₁ : ∫ x : ℝ, x ^ 3 ∂γ₁ = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  simpa [γ₁, centralMoment, integral_id_gaussianReal] using h

private theorem integral_abs_rpow_two_γ₁ : ∫ x : ℝ, |x| ^ (2 : ℝ) ∂γ₁ = 1 := by
  have hpt : (fun x : ℝ ↦ |x| ^ (2 : ℝ)) = fun x : ℝ ↦ x ^ 2 := by
    ext x; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hpt, integral_pow_two_γ₁]

private theorem integral_abs_rpow_four_γ₁ : ∫ x : ℝ, |x| ^ (4 : ℝ) ∂γ₁ = 3 := by
  have hpt : (fun x : ℝ ↦ |x| ^ (4 : ℝ)) = fun x : ℝ ↦ x ^ 4 := by
    ext x
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [hpt, integral_pow_four_γ₁]

private theorem integral_abs_γ₁ : ∫ x : ℝ, |x| ∂γ₁ = √(2 / Real.pi) := by
  have h := integral_abs_rpow_gaussianReal (v := 1) one_ne_zero (α := 1) (by norm_num)
  simp only [Real.rpow_one, NNReal.coe_one, mul_one] at h
  rw [h, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, mul_one,
    Real.sqrt_div (by positivity), ← Real.sqrt_eq_rpow]

private theorem integrable_pow_γ₁ (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) γ₁ := by
  have hdom : Integrable (fun x : ℝ ↦ |x| ^ (k : ℝ)) γ₁ :=
    integrable_abs_rpow_gaussianReal_of_neg_one_lt one_ne_zero
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine hdom.mono' (aestronglyMeasurable_id.pow _) (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Real.norm_eq_abs, Real.rpow_natCast]

private theorem integral_cexp_lin_γ₂ (a b : ℝ) :
    ∫ p : ℝ × ℝ, Complex.exp (((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I) ∂γ₂ =
      Complex.exp (- (((a ^ 2 + b ^ 2 : ℝ) : ℂ) / 2)) := by
  have hc (r : ℝ) : ∫ x : ℝ, Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I) ∂γ₁ =
      Complex.exp (- ((r : ℂ) ^ 2 / 2)) := by
    have h := charFun_gaussianReal (μ := 0) (v := 1) r
    rw [charFun_apply_real] at h; simpa [γ₁] using h
  have heq : (fun p : ℝ × ℝ ↦ Complex.exp (((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I)) =
      fun p : ℝ × ℝ ↦ Complex.exp ((a : ℂ) * (p.1 : ℂ) * Complex.I) *
        Complex.exp ((b : ℂ) * (p.2 : ℂ) * Complex.I) := by
    ext p; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpm := integral_prod_mul (L := ℂ) (μ := γ₁) (ν := γ₁)
    (fun u : ℝ ↦ Complex.exp ((a : ℂ) * (u : ℂ) * Complex.I))
    (fun v : ℝ ↦ Complex.exp ((b : ℂ) * (v : ℂ) * Complex.I))
  rw [heq]
  change ∫ p : ℝ × ℝ, Complex.exp ((a : ℂ) * (p.1 : ℂ) * Complex.I) *
    Complex.exp ((b : ℂ) * (p.2 : ℂ) * Complex.I) ∂γ₁.prod γ₁ = _
  rw [hpm, hc a, hc b, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem integral_cexp_lin_γ₃ (a b c : ℝ) :
    ∫ q : (ℝ × ℝ) × ℝ,
        Complex.exp (((a * q.1.1 + b * q.1.2 + c * q.2 : ℝ) : ℂ) * Complex.I) ∂γ₃ =
      Complex.exp (- (((a ^ 2 + b ^ 2 + c ^ 2 : ℝ) : ℂ) / 2)) := by
  have hc : ∫ x : ℝ, Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I) ∂γ₁ =
      Complex.exp (- ((c : ℂ) ^ 2 / 2)) := by
    have h := charFun_gaussianReal (μ := 0) (v := 1) c
    rw [charFun_apply_real] at h; simpa [γ₁] using h
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦
        Complex.exp (((a * q.1.1 + b * q.1.2 + c * q.2 : ℝ) : ℂ) * Complex.I)) =
      fun q : (ℝ × ℝ) × ℝ ↦
        Complex.exp (((a * q.1.1 + b * q.1.2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((c : ℂ) * (q.2 : ℂ) * Complex.I) := by
    ext q; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpm := integral_prod_mul (L := ℂ) (μ := γ₂) (ν := γ₁)
    (fun p : ℝ × ℝ ↦ Complex.exp (((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I))
    (fun w : ℝ ↦ Complex.exp ((c : ℂ) * (w : ℂ) * Complex.I))
  rw [heq]
  change ∫ q : (ℝ × ℝ) × ℝ, Complex.exp (((a * q.1.1 + b * q.1.2 : ℝ) : ℂ) * Complex.I) *
    Complex.exp ((c : ℂ) * (q.2 : ℂ) * Complex.I) ∂γ₂.prod γ₁ = _
  rw [hpm, integral_cexp_lin_γ₂ a b, hc, ← Complex.exp_add]
  congr 1; push_cast; ring

private noncomputable def mapCov2 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, (1 / 2 : ℝ) * p.1 + (√3 / 2) * p.2]

private noncomputable def mapCov3 (q : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q.1.1, q.2, (1 / 2 : ℝ) * q.1.1 + (√3 / 2) * q.1.2]

private theorem continuous_mapCov2 : Continuous mapCov2 := by
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> fun_prop

private theorem continuous_mapCov3 : Continuous mapCov3 := by
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> fun_prop

private theorem law_cov2 : multivariateGaussian 0 remark12CounterexampleCov = γ₂.map mapCov2 := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_multivariateGaussian remark12CounterexampleCov_posDef.posSemidef t, charFun_apply,
    integral_map continuous_mapCov2.measurable.aemeasurable (by fun_prop)]
  have hinner (p : ℝ × ℝ) :
      ⟪mapCov2 p, t⟫ = (t 0 + (1 / 2 : ℝ) * t 1) * p.1 + ((√3 / 2) * t 1) * p.2 := by
    simp only [mapCov2, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [hinner]
  rw [integral_cexp_lin_γ₂]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 4
  simp only [remark12CounterexampleCov, dotProduct, mulVec, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hsq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private theorem law_cov3 : multivariateGaussian 0 prop17CounterexampleCov = γ₃.map mapCov3 := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_multivariateGaussian prop17CounterexampleCov_posDef.posSemidef t, charFun_apply,
    integral_map continuous_mapCov3.measurable.aemeasurable (by fun_prop)]
  have hinner (q : (ℝ × ℝ) × ℝ) :
      ⟪mapCov3 q, t⟫ = (t 0 + (1 / 2 : ℝ) * t 2) * q.1.1 +
        ((√3 / 2) * t 2) * q.1.2 + t 1 * q.2 := by
    simp only [mapCov3, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  simp_rw [hinner]
  rw [integral_cexp_lin_γ₃]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 4
  simp [prop17CounterexampleCov, dotProduct, mulVec, Fin.sum_univ_three]
  have hsq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private theorem measurable_eval_abs_rpow {n : ℕ} (i : Fin n) (α : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ |x i| ^ α) :=
  (continuous_abs.comp (EuclideanSpace.proj i).continuous).measurable.pow_const α

private theorem integrable_eval_abs_rpow_multivariateGaussian {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (i : Fin n) {α : ℝ} (hα : -1 < α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ |x i| ^ α) (multivariateGaussian 0 S) := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS.posSemidef (i := i)
  have hmap := hmp.map_eq
  simp only [PiLp.zero_apply] at hmap
  have hdiag : 0 < S i i := by
    have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 (x := Pi.single i 1)
      (by intro h; have := congrFun h i; simp at this)
    simpa [dotProduct, mulVec, Pi.single_apply] using hq
  have hv : (S i i).toNNReal ≠ 0 := by
    intro hz
    have h0 : ((S i i).toNNReal : ℝ) = 0 := congrArg NNReal.toReal hz
    rw [Real.coe_toNNReal _ hdiag.le] at h0
    linarith
  have hi := integrable_abs_rpow_gaussianReal_of_neg_one_lt hv hα
  rw [← hmap] at hi
  have hmeas_eval : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have hmeas_f : Measurable (fun y : ℝ ↦ |y| ^ α) := continuous_abs.measurable.pow_const α
  exact (integrable_map_measure hmeas_f.aestronglyMeasurable hmeas_eval.aemeasurable).mp hi

private theorem integral_eval_abs_rpow_multivariateGaussian_unit {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {i : Fin n} (hii : S i i = 1) (α : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin n), |x i| ^ α ∂multivariateGaussian 0 S =
      ∫ u : ℝ, |u| ^ α ∂γ₁ := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
  have hmap := hmp.map_eq
  simp only [PiLp.zero_apply] at hmap
  have hmeas_eval : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have hmeas_f : Measurable (fun y : ℝ ↦ |y| ^ α) := continuous_abs.measurable.pow_const α
  have h1 := integral_map (μ := multivariateGaussian 0 S) hmeas_eval.aemeasurable
    hmeas_f.aestronglyMeasurable
  rw [hmap, hii, Real.toNNReal_one] at h1
  exact h1.symm

private theorem bivariate_integrable_and_integral :
    Integrable (fun p : ℝ × ℝ ↦
      |p.1| ^ (-(9 / 10 : ℝ)) * |(1 / 2 : ℝ) * p.1 + (√3 / 2) * p.2| ^ (4 : ℝ)) γ₂ ∧
    ∫ p : ℝ × ℝ,
        |p.1| ^ (-(9 / 10 : ℝ)) * |(1 / 2 : ℝ) * p.1 + (√3 / 2) * p.2| ^ (4 : ℝ) ∂γ₂ =
      (2901 / 1600 : ℝ) * ∫ u : ℝ, |u| ^ (-(9 / 10 : ℝ)) ∂γ₁ := by
  have hpow4 (y : ℝ) : |y| ^ (4 : ℝ) = y ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hmul_pow (k : ℕ) (hk : 0 < k) (u : ℝ) :
      |(|u| ^ (-(9 / 10 : ℝ)) * u ^ k)| = |u| ^ (-(9 / 10 : ℝ) + (k : ℝ)) := by
    by_cases hu : u = 0
    · subst hu
      have hne : -(9 / 10 : ℝ) + (k : ℝ) ≠ 0 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      simp [Real.zero_rpow hne, zero_pow hk.ne']
    · have hpos : 0 < |u| := abs_pos.mpr hu
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _), abs_pow,
        Real.rpow_add hpos, Real.rpow_natCast]
  have hmul_even (k : ℕ) (hk : 0 < k) (u : ℝ) :
      |u| ^ (-(9 / 10 : ℝ)) * u ^ (2 * k) = |u| ^ (-(9 / 10 : ℝ) + (2 * k : ℝ)) := by
    have hnn : 0 ≤ |u| ^ (-(9 / 10 : ℝ)) * u ^ (2 * k) := by
      have h1 : 0 ≤ u ^ (2 * k) := by rw [pow_mul]; positivity
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg u) _) h1
    rw [← abs_of_nonneg hnn]
    simpa [Nat.cast_mul] using hmul_pow (2 * k) (by omega) u
  have hsplit (p : ℝ × ℝ) :
      |p.1| ^ (-(9 / 10 : ℝ)) * |(1 / 2 : ℝ) * p.1 + (√3 / 2) * p.2| ^ (4 : ℝ) =
      (1 / 16 : ℝ) * (|p.1| ^ (31 / 10 : ℝ) * (1 : ℝ)) +
      (√3 / 4) * ((|p.1| ^ (-(9 / 10 : ℝ)) * p.1 ^ 3) * p.2) +
      (9 / 8 : ℝ) * (|p.1| ^ (11 / 10 : ℝ) * p.2 ^ 2) +
      (3 * √3 / 4) * ((|p.1| ^ (-(9 / 10 : ℝ)) * p.1) * p.2 ^ 3) +
      (9 / 16 : ℝ) * (|p.1| ^ (-(9 / 10 : ℝ)) * p.2 ^ 4) := by
    rw [hpow4]
    have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h4 : |p.1| ^ (-(9 / 10 : ℝ)) * p.1 ^ 4 = |p.1| ^ (31 / 10 : ℝ) := by
      have h := hmul_even 2 (by norm_num) p.1
      norm_num at h; exact h
    have h2 : |p.1| ^ (-(9 / 10 : ℝ)) * p.1 ^ 2 = |p.1| ^ (11 / 10 : ℝ) := by
      have h := hmul_even 1 (by norm_num) p.1
      norm_num at h; exact h
    rw [← h4, ← h2]
    have hexp : ((1 / 2 : ℝ) * p.1 + (√3 / 2) * p.2) ^ 4 =
        (1 / 16 : ℝ) * p.1 ^ 4 + (√3 / 4) * p.1 ^ 3 * p.2 + (9 / 8 : ℝ) * p.1 ^ 2 * p.2 ^ 2 +
        (3 * √3 / 4) * p.1 * p.2 ^ 3 + (9 / 16 : ℝ) * p.2 ^ 4 := by
      have hsq3' : √(3 : ℝ) ^ 3 = 3 * √3 := by rw [pow_succ, hsq3]
      have hsq3'' : √(3 : ℝ) ^ 4 = 9 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq3]; norm_num
      ring_nf; rw [hsq3, hsq3', hsq3'']; ring
    rw [hexp]; ring
  have hint_u3 : Integrable (fun u : ℝ ↦ |u| ^ (-(9 / 10 : ℝ)) * u ^ 3) γ₁ := by
    have hdom := integrable_abs_rpow_gaussianReal_of_neg_one_lt (v := 1) one_ne_zero
      (α := 21 / 10) (by norm_num)
    have hmeas : Measurable (fun u : ℝ ↦ |u| ^ (-(9 / 10 : ℝ)) * u ^ 3) :=
      (continuous_abs.measurable.pow_const _).mul (measurable_id.pow_const 3)
    refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, hmul_pow 3 (by norm_num) u]
    norm_num
  have hint_u1 : Integrable (fun u : ℝ ↦ |u| ^ (-(9 / 10 : ℝ)) * u) γ₁ := by
    have hdom := integrable_abs_rpow_gaussianReal_of_neg_one_lt (v := 1) one_ne_zero
      (α := 1 / 10) (by norm_num)
    have hmeas : Measurable (fun u : ℝ ↦ |u| ^ (-(9 / 10 : ℝ)) * u) :=
      (continuous_abs.measurable.pow_const _).mul measurable_id
    refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    have h := hmul_pow 1 (by norm_num) u
    norm_num at h
    rw [Real.norm_eq_abs, abs_mul, h]
  have ht0 : Integrable (fun p : ℝ × ℝ ↦ (1 / 16 : ℝ) * (|p.1| ^ (31 / 10 : ℝ) * (1 : ℝ))) γ₂ :=
    ((integrable_abs_rpow_gaussianReal_of_neg_one_lt one_ne_zero (by norm_num)).mul_prod
      (integrable_const (1 : ℝ))).const_mul _
  have ht1 : Integrable (fun p : ℝ × ℝ ↦
      (√3 / 4) * ((|p.1| ^ (-(9 / 10 : ℝ)) * p.1 ^ 3) * p.2)) γ₂ :=
    (hint_u3.mul_prod (by simpa using integrable_pow_γ₁ 1)).const_mul _
  have ht2 : Integrable (fun p : ℝ × ℝ ↦ (9 / 8 : ℝ) * (|p.1| ^ (11 / 10 : ℝ) * p.2 ^ 2)) γ₂ :=
    ((integrable_abs_rpow_gaussianReal_of_neg_one_lt one_ne_zero (by norm_num)).mul_prod
      (integrable_pow_γ₁ 2)).const_mul _
  have ht3 : Integrable (fun p : ℝ × ℝ ↦
      (3 * √3 / 4) * ((|p.1| ^ (-(9 / 10 : ℝ)) * p.1) * p.2 ^ 3)) γ₂ :=
    (hint_u1.mul_prod (integrable_pow_γ₁ 3)).const_mul _
  have ht4 : Integrable (fun p : ℝ × ℝ ↦
      (9 / 16 : ℝ) * (|p.1| ^ (-(9 / 10 : ℝ)) * p.2 ^ 4)) γ₂ :=
    ((integrable_abs_rpow_gaussianReal_of_neg_one_lt one_ne_zero (by norm_num)).mul_prod
      (integrable_pow_γ₁ 4)).const_mul _
  have hsum01 : Integrable (fun p : ℝ × ℝ ↦
      (1 / 16 : ℝ) * (|p.1| ^ (31 / 10 : ℝ) * (1 : ℝ)) +
      (√3 / 4) * ((|p.1| ^ (-(9 / 10 : ℝ)) * p.1 ^ 3) * p.2)) γ₂ := ht0.add ht1
  have hsum012 : Integrable (fun p : ℝ × ℝ ↦
      (1 / 16 : ℝ) * (|p.1| ^ (31 / 10 : ℝ) * (1 : ℝ)) +
      (√3 / 4) * ((|p.1| ^ (-(9 / 10 : ℝ)) * p.1 ^ 3) * p.2) +
      (9 / 8 : ℝ) * (|p.1| ^ (11 / 10 : ℝ) * p.2 ^ 2)) γ₂ := hsum01.add ht2
  have hsum0123 : Integrable (fun p : ℝ × ℝ ↦
      (1 / 16 : ℝ) * (|p.1| ^ (31 / 10 : ℝ) * (1 : ℝ)) +
      (√3 / 4) * ((|p.1| ^ (-(9 / 10 : ℝ)) * p.1 ^ 3) * p.2) +
      (9 / 8 : ℝ) * (|p.1| ^ (11 / 10 : ℝ) * p.2 ^ 2) +
      (3 * √3 / 4) * ((|p.1| ^ (-(9 / 10 : ℝ)) * p.1) * p.2 ^ 3)) γ₂ := hsum012.add ht3
  have hsum_int : Integrable (fun p : ℝ × ℝ ↦
      (1 / 16 : ℝ) * (|p.1| ^ (31 / 10 : ℝ) * (1 : ℝ)) +
      (√3 / 4) * ((|p.1| ^ (-(9 / 10 : ℝ)) * p.1 ^ 3) * p.2) +
      (9 / 8 : ℝ) * (|p.1| ^ (11 / 10 : ℝ) * p.2 ^ 2) +
      (3 * √3 / 4) * ((|p.1| ^ (-(9 / 10 : ℝ)) * p.1) * p.2 ^ 3) +
      (9 / 16 : ℝ) * (|p.1| ^ (-(9 / 10 : ℝ)) * p.2 ^ 4)) γ₂ := hsum0123.add ht4
  refine ⟨by rw [funext hsplit]; exact hsum_int, ?_⟩
  rw [funext hsplit, integral_add hsum0123 ht4, integral_add hsum012 ht3,
    integral_add hsum01 ht2, integral_add ht0 ht1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
  have hpm (f g : ℝ → ℝ) : ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂γ₂ = (∫ u, f u ∂γ₁) * ∫ v, g v ∂γ₁ :=
    integral_prod_mul (L := ℝ) (μ := γ₁) (ν := γ₁) f g
  rw [hpm (fun u ↦ |u| ^ (31 / 10 : ℝ)) (fun _ ↦ (1 : ℝ)),
    hpm (fun u ↦ |u| ^ (-(9 / 10 : ℝ)) * u ^ 3) (fun v ↦ v),
    hpm (fun u ↦ |u| ^ (11 / 10 : ℝ)) (fun v ↦ v ^ 2),
    hpm (fun u ↦ |u| ^ (-(9 / 10 : ℝ)) * u) (fun v ↦ v ^ 3),
    hpm (fun u ↦ |u| ^ (-(9 / 10 : ℝ))) (fun v ↦ v ^ 4)]
  rw [integral_const, probReal_univ, one_smul, integral_pow_one_γ₁, integral_pow_two_γ₁,
    integral_pow_three_γ₁, integral_pow_four_γ₁]
  have h11 : ∫ u : ℝ, |u| ^ (11 / 10 : ℝ) ∂γ₁ =
      (1 / 10 : ℝ) * ∫ u : ℝ, |u| ^ (-(9 / 10 : ℝ)) ∂γ₁ := by
    have h := integral_abs_rpow_add_two_γ₁ (p := -(9 / 10 : ℝ)) (by norm_num)
    norm_num at h; exact h
  have h31 : ∫ u : ℝ, |u| ^ (31 / 10 : ℝ) ∂γ₁ =
      (21 / 10 : ℝ) * ∫ u : ℝ, |u| ^ (11 / 10 : ℝ) ∂γ₁ := by
    have h := integral_abs_rpow_add_two_γ₁ (p := 11 / 10) (by norm_num)
    norm_num at h; exact h
  rw [h31, h11]
  ring

private theorem bivariate_cov2_integrable_and_integral :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      |x 0| ^ (-(9 / 10 : ℝ)) * |x 1| ^ (4 : ℝ))
      (multivariateGaussian 0 remark12CounterexampleCov) ∧
    ∫ x : EuclideanSpace ℝ (Fin 2),
        |x 0| ^ (-(9 / 10 : ℝ)) * |x 1| ^ (4 : ℝ)
        ∂multivariateGaussian 0 remark12CounterexampleCov =
      (2901 / 1600 : ℝ) * ∫ u : ℝ, |u| ^ (-(9 / 10 : ℝ)) ∂γ₁ := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      |x 0| ^ (-(9 / 10 : ℝ)) * |x 1| ^ (4 : ℝ)) :=
    (measurable_eval_abs_rpow (0 : Fin 2) _).mul (measurable_eval_abs_rpow (1 : Fin 2) _)
  obtain ⟨hint2, hval2⟩ := bivariate_integrable_and_integral
  rw [law_cov2]
  refine ⟨(integrable_map_measure hmeas.aestronglyMeasurable
    continuous_mapCov2.measurable.aemeasurable).mpr
      (by simpa [Function.comp_def, mapCov2] using hint2), ?_⟩
  rw [integral_map continuous_mapCov2.measurable.aemeasurable hmeas.aestronglyMeasurable]
  simpa [mapCov2] using hval2

private theorem trivariate_cov3_integrable_and_integral :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      |x 0| ^ (-(9 / 10 : ℝ)) * |x 1| ^ (-(1 / 2 : ℝ)) * |x 2| ^ (4 : ℝ))
      (multivariateGaussian 0 prop17CounterexampleCov) ∧
    ∫ x : EuclideanSpace ℝ (Fin 3),
        |x 0| ^ (-(9 / 10 : ℝ)) * |x 1| ^ (-(1 / 2 : ℝ)) * |x 2| ^ (4 : ℝ)
        ∂multivariateGaussian 0 prop17CounterexampleCov =
      (2901 / 1600 : ℝ) * (∫ u : ℝ, |u| ^ (-(9 / 10 : ℝ)) ∂γ₁) *
        (∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂γ₁) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      |x 0| ^ (-(9 / 10 : ℝ)) * |x 1| ^ (-(1 / 2 : ℝ)) * |x 2| ^ (4 : ℝ)) :=
    ((measurable_eval_abs_rpow (0 : Fin 3) _).mul
      (measurable_eval_abs_rpow (1 : Fin 3) _)).mul (measurable_eval_abs_rpow (2 : Fin 3) _)
  obtain ⟨hint2, hval2⟩ := bivariate_integrable_and_integral
  have hint_mid : Integrable (fun v : ℝ ↦ |v| ^ (-(1 / 2 : ℝ))) γ₁ :=
    integrable_abs_rpow_gaussianReal_of_neg_one_lt one_ne_zero (by norm_num)
  have hprod_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      (|q.1.1| ^ (-(9 / 10 : ℝ)) * |(1 / 2 : ℝ) * q.1.1 + (√3 / 2) * q.1.2| ^ (4 : ℝ)) *
      |q.2| ^ (-(1 / 2 : ℝ))) γ₃ := hint2.mul_prod hint_mid
  have hcomp_eq : (fun q : (ℝ × ℝ) × ℝ ↦
      |mapCov3 q 0| ^ (-(9 / 10 : ℝ)) * |mapCov3 q 1| ^ (-(1 / 2 : ℝ)) *
        |mapCov3 q 2| ^ (4 : ℝ)) =
      fun q : (ℝ × ℝ) × ℝ ↦
        (|q.1.1| ^ (-(9 / 10 : ℝ)) * |(1 / 2 : ℝ) * q.1.1 + (√3 / 2) * q.1.2| ^ (4 : ℝ)) *
        |q.2| ^ (-(1 / 2 : ℝ)) := by
    ext q; simp only [mapCov3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  rw [law_cov3]
  refine ⟨(integrable_map_measure hmeas.aestronglyMeasurable
    continuous_mapCov3.measurable.aemeasurable).mpr
      (by rw [Function.comp_def, hcomp_eq]; exact hprod_int), ?_⟩
  rw [integral_map continuous_mapCov3.measurable.aemeasurable hmeas.aestronglyMeasurable,
    hcomp_eq]
  have hpm := integral_prod_mul (L := ℝ) (μ := γ₂) (ν := γ₁)
    (fun p : ℝ × ℝ ↦ |p.1| ^ (-(9 / 10 : ℝ)) * |(1 / 2 : ℝ) * p.1 + (√3 / 2) * p.2| ^ (4 : ℝ))
    (fun v : ℝ ↦ |v| ^ (-(1 / 2 : ℝ)))
  change ∫ q : (ℝ × ℝ) × ℝ,
    (|q.1.1| ^ (-(9 / 10 : ℝ)) * |(1 / 2 : ℝ) * q.1.1 + (√3 / 2) * q.1.2| ^ (4 : ℝ)) *
    |q.2| ^ (-(1 / 2 : ℝ)) ∂γ₂.prod γ₁ = _
  rw [hpm, hval2]

/-! ### 3. Counterexample 1: Proposition 1.7 (`\label{th-5}`, eq. `(1.15)`) -/

/-- Counterexample to the printed lower bound of Proposition 1.7 (`\label{th-5}`, eq. `(1.15)` in
`main.tex`). On the canonical centered trivariate Gaussian measure
`multivariateGaussian 0 prop17CounterexampleCov` with `(α₁, α₂, α₃) = (9/10, 1/2, 4)`, every
standing and local hypothesis holds (including integrability of all four expectations), while the
printed lower bound strictly exceeds the joint expectation (`3600/1600 > 2901/1600`). -/
theorem counterexample_prop_1_7 :
    let P : Measure (EuclideanSpace ℝ (Fin 3)) :=
      multivariateGaussian 0 prop17CounterexampleCov
    let X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := id
    IsProbabilityMeasure P ∧
    HasGaussianLaw X P ∧
    (∫ ω, X ω ∂P = 0) ∧
    prop17CounterexampleCov.PosDef ∧
    (∀ i j : Fin 3, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = prop17CounterexampleCov i j) ∧
    (prop17CounterexampleCov 0 0 = 1 ∧ prop17CounterexampleCov 1 1 = 1 ∧
      prop17CounterexampleCov 2 2 = 1) ∧
    ((9 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (0 : ℝ) < 4) ∧
    Integrable (fun ω ↦ |X ω 0| ^ (-(9 / 10 : ℝ))) P ∧
    Integrable (fun ω ↦ |X ω 1| ^ (-(1 / 2 : ℝ))) P ∧
    Integrable (fun ω ↦ |X ω 2| ^ (4 : ℝ)) P ∧
    Integrable (fun ω ↦ |X ω 0| ^ (-(9 / 10 : ℝ)) * |X ω 1| ^ (-(1 / 2 : ℝ)) *
      |X ω 2| ^ (4 : ℝ)) P ∧
    (∫ ω, |X ω 0| ^ (-(9 / 10 : ℝ)) * |X ω 1| ^ (-(1 / 2 : ℝ)) * |X ω 2| ^ (4 : ℝ) ∂P <
      (prop17CounterexampleCov.det / (1 - (prop17CounterexampleCov 0 1) ^ 2)) *
      (∫ ω, |X ω 0| ^ (-(9 / 10 : ℝ)) ∂P) *
      (∫ ω, |X ω 1| ^ (-(1 / 2 : ℝ)) ∂P) *
      (∫ ω, |X ω 2| ^ (4 : ℝ) ∂P)) := by
  dsimp only
  have hS := prop17CounterexampleCov_posDef
  obtain ⟨hint3, hval3⟩ := trivariate_cov3_integrable_and_integral
  refine ⟨inferInstance, IsGaussian.hasGaussianLaw_id, integral_id_multivariateGaussian, hS,
    fun i j ↦ covariance_eval_multivariateGaussian hS.posSemidef i j,
    ⟨by simp [prop17CounterexampleCov], by simp [prop17CounterexampleCov],
      by simp [prop17CounterexampleCov]⟩,
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
    integrable_eval_abs_rpow_multivariateGaussian hS 0 (by norm_num),
    integrable_eval_abs_rpow_multivariateGaussian hS 1 (by norm_num),
    integrable_eval_abs_rpow_multivariateGaussian hS 2 (by norm_num),
    hint3, ?_⟩
  simp only [id_eq]
  rw [hval3,
    integral_eval_abs_rpow_multivariateGaussian_unit hS.posSemidef
      (by simp [prop17CounterexampleCov]) (-(9 / 10 : ℝ)),
    integral_eval_abs_rpow_multivariateGaussian_unit hS.posSemidef
      (by simp [prop17CounterexampleCov]) (-(1 / 2 : ℝ)),
    integral_eval_abs_rpow_multivariateGaussian_unit hS.posSemidef
      (by simp [prop17CounterexampleCov]) (4 : ℝ),
    integral_abs_rpow_four_γ₁, prop17CounterexampleCov_det]
  have h01 : prop17CounterexampleCov 0 1 = 0 := by simp [prop17CounterexampleCov]
  rw [h01]
  have hp1 : 0 < ∫ u : ℝ, |u| ^ (-(9 / 10 : ℝ)) ∂γ₁ :=
    integral_abs_rpow_gaussianReal_pos one_ne_zero (by norm_num)
  have hp2 : 0 < ∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂γ₁ :=
    integral_abs_rpow_gaussianReal_pos one_ne_zero (by norm_num)
  nlinarith [mul_pos hp1 hp2]

/-- Verification that the repaired lower bound of Proposition 1.7, with exponent `α₃ / 2 = 2` on
`det(Σ) / (1 - a²)`, holds on the `prop17CounterexampleCov` witness (`2700/1600 ≤ 2901/1600`). -/
theorem counterexample_prop_1_7_repaired_holds :
    let P : Measure (EuclideanSpace ℝ (Fin 3)) :=
      multivariateGaussian 0 prop17CounterexampleCov
    let X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := id
    (prop17CounterexampleCov.det / (1 - (prop17CounterexampleCov 0 1) ^ 2)) ^ ((4 : ℝ) / 2) *
      (∫ ω, |X ω 0| ^ (-(9 / 10 : ℝ)) ∂P) *
      (∫ ω, |X ω 1| ^ (-(1 / 2 : ℝ)) ∂P) *
      (∫ ω, |X ω 2| ^ (4 : ℝ) ∂P) ≤
    ∫ ω, |X ω 0| ^ (-(9 / 10 : ℝ)) * |X ω 1| ^ (-(1 / 2 : ℝ)) * |X ω 2| ^ (4 : ℝ) ∂P := by
  dsimp only
  simp only [id_eq]
  have hS := prop17CounterexampleCov_posDef.posSemidef
  rw [trivariate_cov3_integrable_and_integral.2,
    integral_eval_abs_rpow_multivariateGaussian_unit hS
      (by simp [prop17CounterexampleCov]) (-(9 / 10 : ℝ)),
    integral_eval_abs_rpow_multivariateGaussian_unit hS
      (by simp [prop17CounterexampleCov]) (-(1 / 2 : ℝ)),
    integral_eval_abs_rpow_multivariateGaussian_unit hS
      (by simp [prop17CounterexampleCov]) (4 : ℝ),
    integral_abs_rpow_four_γ₁, prop17CounterexampleCov_det]
  have h01 : prop17CounterexampleCov 0 1 = 0 := by simp [prop17CounterexampleCov]
  rw [h01, show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp1 : 0 < ∫ u : ℝ, |u| ^ (-(9 / 10 : ℝ)) ∂γ₁ :=
    integral_abs_rpow_gaussianReal_pos one_ne_zero (by norm_num)
  have hp2 : 0 < ∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂γ₁ :=
    integral_abs_rpow_gaussianReal_pos one_ne_zero (by norm_num)
  nlinarith [mul_pos hp1 hp2]

/-! ### 4. Counterexample 2: Remark 1.2(ii) -/

/-- Counterexample to the printed lower bound of Remark 1.2(ii) (`main.tex:158-160`). On
`multivariateGaussian 0 remark12CounterexampleCov` (`ρ₁₂ = 1/2`) with `α₁ = -9/10` and `α₂ = 4`,
every hypothesis holds (including integrability of all three expectations), while the printed
factor `1 - ρ₁₂²` strictly exceeds the true ratio (`3600/1600 > 2901/1600`). -/
theorem counterexample_remark_1_2_ii :
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian 0 remark12CounterexampleCov
    let X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    IsProbabilityMeasure P ∧
    HasGaussianLaw X P ∧
    (∫ ω, X ω ∂P = 0) ∧
    remark12CounterexampleCov.PosDef ∧
    (∀ i j : Fin 2, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = remark12CounterexampleCov i j) ∧
    (remark12CounterexampleCov 0 0 = 1 ∧ remark12CounterexampleCov 1 1 = 1) ∧
    (-(9 / 10 : ℝ) ∈ Set.Ioo (-1 : ℝ) 0 ∧ (0 : ℝ) < 4) ∧
    Integrable (fun ω ↦ |X ω 0| ^ (-(9 / 10 : ℝ))) P ∧
    Integrable (fun ω ↦ |X ω 1| ^ (4 : ℝ)) P ∧
    Integrable (fun ω ↦ |X ω 0| ^ (-(9 / 10 : ℝ)) * |X ω 1| ^ (4 : ℝ)) P ∧
    (∫ ω, |X ω 0| ^ (-(9 / 10 : ℝ)) * |X ω 1| ^ (4 : ℝ) ∂P <
      (1 - (remark12CounterexampleCov 0 1) ^ 2) *
      (∫ ω, |X ω 0| ^ (-(9 / 10 : ℝ)) ∂P) *
      (∫ ω, |X ω 1| ^ (4 : ℝ) ∂P)) := by
  dsimp only
  have hS := remark12CounterexampleCov_posDef
  obtain ⟨hint2, hval2⟩ := bivariate_cov2_integrable_and_integral
  refine ⟨inferInstance, IsGaussian.hasGaussianLaw_id, integral_id_multivariateGaussian, hS,
    fun i j ↦ covariance_eval_multivariateGaussian hS.posSemidef i j,
    ⟨by simp [remark12CounterexampleCov], by simp [remark12CounterexampleCov]⟩,
    ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩,
    integrable_eval_abs_rpow_multivariateGaussian hS 0 (by norm_num),
    integrable_eval_abs_rpow_multivariateGaussian hS 1 (by norm_num),
    hint2, ?_⟩
  simp only [id_eq]
  rw [hval2,
    integral_eval_abs_rpow_multivariateGaussian_unit hS.posSemidef
      (by simp [remark12CounterexampleCov]) (-(9 / 10 : ℝ)),
    integral_eval_abs_rpow_multivariateGaussian_unit hS.posSemidef
      (by simp [remark12CounterexampleCov]) (4 : ℝ),
    integral_abs_rpow_four_γ₁]
  have h01 : remark12CounterexampleCov 0 1 = 1 / 2 := by simp [remark12CounterexampleCov]
  rw [h01]
  have hp1 : 0 < ∫ u : ℝ, |u| ^ (-(9 / 10 : ℝ)) ∂γ₁ :=
    integral_abs_rpow_gaussianReal_pos one_ne_zero (by norm_num)
  nlinarith

/-- Verification that the repaired lower bound of Remark 1.2(ii), with exponent `α₂ / 2 = 2` on
`1 - ρ₁₂²`, holds on the `remark12CounterexampleCov` witness (`2700/1600 ≤ 2901/1600`). -/
theorem counterexample_remark_1_2_ii_repaired_holds :
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian 0 remark12CounterexampleCov
    let X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    (1 - (remark12CounterexampleCov 0 1) ^ 2) ^ ((4 : ℝ) / 2) *
      (∫ ω, |X ω 0| ^ (-(9 / 10 : ℝ)) ∂P) *
      (∫ ω, |X ω 1| ^ (4 : ℝ) ∂P) ≤
    ∫ ω, |X ω 0| ^ (-(9 / 10 : ℝ)) * |X ω 1| ^ (4 : ℝ) ∂P := by
  dsimp only
  simp only [id_eq]
  have hS := remark12CounterexampleCov_posDef.posSemidef
  rw [bivariate_cov2_integrable_and_integral.2,
    integral_eval_abs_rpow_multivariateGaussian_unit hS
      (by simp [remark12CounterexampleCov]) (-(9 / 10 : ℝ)),
    integral_eval_abs_rpow_multivariateGaussian_unit hS
      (by simp [remark12CounterexampleCov]) (4 : ℝ),
    integral_abs_rpow_four_γ₁]
  have h01 : remark12CounterexampleCov 0 1 = 1 / 2 := by simp [remark12CounterexampleCov]
  rw [h01, show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp1 : 0 < ∫ u : ℝ, |u| ^ (-(9 / 10 : ℝ)) ∂γ₁ :=
    integral_abs_rpow_gaussianReal_pos one_ne_zero (by norm_num)
  nlinarith

/-! ### 5. Counterexample 3: Remark 1.4(ii) (eq. `(1.12)`) -/

private theorem law_scaled_eye2 {s : ℝ} (hs : 0 < s) :
    multivariateGaussian 0 ((s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      γ₂.map (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![s * p.1, s * p.2]) := by
  have hS : ((s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hcont : Continuous (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![s * p.1, s * p.2]) := by
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> fun_prop
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_multivariateGaussian hS.posSemidef t, charFun_apply,
    integral_map hcont.measurable.aemeasurable (by fun_prop)]
  have hinner (p : ℝ × ℝ) :
      ⟪WithLp.toLp 2 ![s * p.1, s * p.2], t⟫ = (s * t 0) * p.1 + (s * t 1) * p.2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [hinner]
  rw [integral_cexp_lin_γ₂]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 4
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  norm_num; ring

private theorem scaled_eye2_prod_integrable_and_integral {s : ℝ} (hs : 0 < s)
    {α₁ α₂ : ℝ} (hα₁ : -1 < α₁) (hα₂ : -1 < α₂) :
    let P := multivariateGaussian 0 ((s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ α₁ * |x 1| ^ α₂) P ∧
    ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂ ∂P =
      (∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ ∂P) *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂P) := by
  dsimp only
  have hcont : Continuous (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![s * p.1, s * p.2]) := by
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> fun_prop
  have hmeas_prod : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ α₁ * |x 1| ^ α₂) :=
    (measurable_eval_abs_rpow (0 : Fin 2) _).mul (measurable_eval_abs_rpow (1 : Fin 2) _)
  have hmeas0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ α₁) :=
    measurable_eval_abs_rpow (0 : Fin 2) _
  have hmeas1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1| ^ α₂) :=
    measurable_eval_abs_rpow (1 : Fin 2) _
  have hscale (α : ℝ) (hα : -1 < α) : Integrable (fun u : ℝ ↦ |s * u| ^ α) γ₁ := by
    have hEq : (fun u : ℝ ↦ |s * u| ^ α) = fun u : ℝ ↦ s ^ α * |u| ^ α := by
      ext u; rw [abs_mul, abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg u)]
    rw [hEq]
    exact (integrable_abs_rpow_gaussianReal_of_neg_one_lt one_ne_zero hα).const_mul _
  rw [law_scaled_eye2 hs]
  refine ⟨(integrable_map_measure hmeas_prod.aestronglyMeasurable
    hcont.measurable.aemeasurable).mpr (by
      simpa [Function.comp_def] using (hscale α₁ hα₁).mul_prod (hscale α₂ hα₂)), ?_⟩
  rw [integral_map hcont.measurable.aemeasurable hmeas_prod.aestronglyMeasurable,
    integral_map hcont.measurable.aemeasurable hmeas0.aestronglyMeasurable,
    integral_map hcont.measurable.aemeasurable hmeas1.aestronglyMeasurable]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpm1 := integral_prod_mul (L := ℝ) (μ := γ₁) (ν := γ₁)
    (fun u : ℝ ↦ |s * u| ^ α₁) (fun v : ℝ ↦ |s * v| ^ α₂)
  have hpm2 := integral_prod_mul (L := ℝ) (μ := γ₁) (ν := γ₁)
    (fun u : ℝ ↦ |s * u| ^ α₁) (fun _ : ℝ ↦ (1 : ℝ))
  have hpm3 := integral_prod_mul (L := ℝ) (μ := γ₁) (ν := γ₁)
    (fun _ : ℝ ↦ (1 : ℝ)) (fun v : ℝ ↦ |s * v| ^ α₂)
  simp only [mul_one, one_mul, integral_const, probReal_univ, one_smul] at hpm2 hpm3
  change ∫ p : ℝ × ℝ, |s * p.1| ^ α₁ * |s * p.2| ^ α₂ ∂γ₁.prod γ₁ =
    (∫ p : ℝ × ℝ, |s * p.1| ^ α₁ ∂γ₁.prod γ₁) * ∫ p : ℝ × ℝ, |s * p.2| ^ α₂ ∂γ₁.prod γ₁
  rw [hpm1, hpm2, hpm3]

/-- Counterexample to the printed inequality of Remark 1.4(ii) (eq. `(1.12)`, `main.tex:178-183`)
exhibiting the missing exponent `α₂` on `|X₂|`: on standard bivariate Gaussian `Σ = I₂`, `M = I₂`,
with `α₁ = 1/2` and `α₂ = 2`, the printed upper bound is `√(2/π)` times the left-hand side. -/
theorem counterexample_remark_1_4_ii_missing_exponent :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S
    let X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    IsProbabilityMeasure P ∧
    HasGaussianLaw X P ∧
    (∫ ω, X ω ∂P = 0) ∧
    S.PosDef ∧
    (M 0 1 = 0 ∧ M * Mᵀ = S) ∧
    (∀ i j : Fin 2, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = S i j) ∧
    ((1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (0 : ℝ) < 2) ∧
    Integrable (fun ω ↦ |X ω 0| ^ (-(1 / 2 : ℝ))) P ∧
    Integrable (fun ω ↦ |X ω 1|) P ∧
    Integrable (fun ω ↦ |X ω 0| ^ (-(1 / 2 : ℝ)) * |X ω 1| ^ (2 : ℝ)) P ∧
    (((1 / M 0 0) ^ (1 / 2 : ℝ)) *
      (∫ ω, |X ω 0| ^ (-(1 / 2 : ℝ)) ∂P) * (∫ ω, |X ω 1| ∂P) <
      ∫ ω, |X ω 0| ^ (-(1 / 2 : ℝ)) * |X ω 1| ^ (2 : ℝ) ∂P) := by
  dsimp only
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have h1s : ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by simp
  have hprod := scaled_eye2_prod_integrable_and_integral (s := 1) one_pos
    (α₁ := -(1 / 2 : ℝ)) (α₂ := 2) (by norm_num) (by norm_num)
  rw [h1s] at hprod
  refine ⟨inferInstance, IsGaussian.hasGaussianLaw_id, integral_id_multivariateGaussian, hS,
    ⟨by simp, by simp⟩,
    fun i j ↦ covariance_eval_multivariateGaussian hS.posSemidef i j,
    ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩,
    integrable_eval_abs_rpow_multivariateGaussian hS 0 (by norm_num),
    by simpa [Real.rpow_one] using
      integrable_eval_abs_rpow_multivariateGaussian hS 1 (α := 1) (by norm_num),
    hprod.1, ?_⟩
  simp only [id_eq]
  rw [hprod.2]
  have hM00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by simp
  rw [hM00, div_one, Real.one_rpow, one_mul]
  have h0 : ∫ ω : EuclideanSpace ℝ (Fin 2), |ω 0| ^ (-(1 / 2 : ℝ)) ∂multivariateGaussian 0 1 =
      ∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂γ₁ :=
    integral_eval_abs_rpow_multivariateGaussian_unit hS.posSemidef (by simp) _
  have h1 : ∫ ω : EuclideanSpace ℝ (Fin 2), |ω 1| ∂multivariateGaussian 0 1 = √(2 / Real.pi) := by
    have := integral_eval_abs_rpow_multivariateGaussian_unit hS.posSemidef
      (i := 1) (by simp) (1 : ℝ)
    simpa [Real.rpow_one, integral_abs_γ₁] using this
  have h2 : ∫ ω : EuclideanSpace ℝ (Fin 2), |ω 1| ^ (2 : ℝ) ∂multivariateGaussian 0 1 = 1 := by
    rw [integral_eval_abs_rpow_multivariateGaussian_unit hS.posSemidef (by simp),
      integral_abs_rpow_two_γ₁]
  rw [h0, h1, h2, mul_one]
  have hp : 0 < ∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂γ₁ :=
    integral_abs_rpow_gaussianReal_pos one_ne_zero (by norm_num)
  have hlt : √(2 / Real.pi) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  exact mul_lt_of_lt_one_right hp hlt

/-- Counterexample to Remark 1.4(ii) (eq. `(1.12)`, `main.tex:178-183`) even after restoring the
exponent `α₂` on `|X₂|`, exhibiting the missing variance-normalization assumption: for
`Σ = 4 • I₂`, `M = 2 • I₂` (`M * Mᵀ = Σ`, `M 0 0 = 2`), and `(α₁, α₂) = (1/2, 2)`, the printed
factor `(1 / M 0 0) ^ (1/2) = 2 ^ (-1/2) < 1` strictly underestimates the joint expectation. -/
theorem counterexample_remark_1_4_ii_unnormalized_variance :
    let S : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let M : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S
    let X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    IsProbabilityMeasure P ∧
    HasGaussianLaw X P ∧
    (∫ ω, X ω ∂P = 0) ∧
    S.PosDef ∧
    (M 0 1 = 0 ∧ M * Mᵀ = S) ∧
    (∀ i j : Fin 2, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = S i j) ∧
    ((1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (0 : ℝ) < 2) ∧
    Integrable (fun ω ↦ |X ω 0| ^ (-(1 / 2 : ℝ))) P ∧
    Integrable (fun ω ↦ |X ω 1| ^ (2 : ℝ)) P ∧
    Integrable (fun ω ↦ |X ω 0| ^ (-(1 / 2 : ℝ)) * |X ω 1| ^ (2 : ℝ)) P ∧
    (((1 / M 0 0) ^ (1 / 2 : ℝ)) *
      (∫ ω, |X ω 0| ^ (-(1 / 2 : ℝ)) ∂P) * (∫ ω, |X ω 1| ^ (2 : ℝ) ∂P) <
      ∫ ω, |X ω 0| ^ (-(1 / 2 : ℝ)) * |X ω 1| ^ (2 : ℝ) ∂P) := by
  dsimp only
  have hS : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have h4s : ((2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by norm_num
  have hprod := scaled_eye2_prod_integrable_and_integral (s := 2) (by norm_num)
    (α₁ := -(1 / 2 : ℝ)) (α₂ := 2) (by norm_num) (by norm_num)
  rw [h4s] at hprod
  refine ⟨inferInstance, IsGaussian.hasGaussianLaw_id, integral_id_multivariateGaussian, hS,
    ⟨by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num⟩,
    fun i j ↦ covariance_eval_multivariateGaussian hS.posSemidef i j,
    ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩,
    integrable_eval_abs_rpow_multivariateGaussian hS 0 (by norm_num),
    integrable_eval_abs_rpow_multivariateGaussian hS 1 (by norm_num),
    hprod.1, ?_⟩
  simp only [id_eq]
  rw [hprod.2]
  have hM00 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = 2 := by simp
  rw [hM00]
  have hpos_marg (i : Fin 2) {α : ℝ} (hα : -1 < α) :
      0 < ∫ ω : EuclideanSpace ℝ (Fin 2), |ω i| ^ α
        ∂multivariateGaussian 0 ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS.posSemidef (i := i)
    have hmap := hmp.map_eq
    simp only [PiLp.zero_apply] at hmap
    have hmeas_eval : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
      (EuclideanSpace.proj i).continuous.measurable
    have hmeas_f : Measurable (fun y : ℝ ↦ |y| ^ α) := continuous_abs.measurable.pow_const α
    have h1 := integral_map (μ := multivariateGaussian 0 ((4 : ℝ) • 1)) hmeas_eval.aemeasurable
      hmeas_f.aestronglyMeasurable
    rw [hmap] at h1
    rw [← h1]
    have hdiag : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i i = 4 := by
      fin_cases i <;> simp
    rw [hdiag]
    exact integral_abs_rpow_gaussianReal_pos (by norm_num) hα
  have hp0 := hpos_marg 0 (α := -(1 / 2 : ℝ)) (by norm_num)
  have hp1 := hpos_marg 1 (α := 2) (by norm_num)
  have hlt : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  rw [mul_assoc]
  exact mul_lt_of_lt_one_left (mul_pos hp0 hp1) hlt

end Papers.arxiv_2308_13740
