module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Tariq Osman, "Bounds
   for smooth theta sums with rational parameters", arXiv:2306.11119v2,
   https://arxiv.org/abs/2306.11119v2, DOI: https://doi.org/10.1016/j.jnt.2024.10.002. Original
   paper copyright (c) 2023 Francesco Cellarosi, Tariq Osman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Papers.arxiv_2306_11119.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Gaussian Cut-off, Classical Jacobi Theta Function, and Zeta Constants

This module develops the concrete 1D Gaussian and Riemann zeta analytical ingredients from
Sections 4.3 and 5.1 of Cellarosi and Osman's paper *Bounds for Smooth Theta Sums with Rational
Parameters* (`arXiv:2306.11119`):

- The 1D Gaussian cut-off `gaussian1D` (`f(w) = exp(-π w₀²)`), the rotational invariance of the
  modulus of its Shale–Weil transform `‖phiTransform φ gaussian1D w‖`, and the exact closed-form
  evaluation of its regularity norm `kappaNorm η gaussian1D` in both regimes `η ≤ 2π` and
  `η ≥ 2π`.
- The exact identification of `thetaMod gaussian1D` and its Schrödinger-shifted horocycle variant
  with Mathlib's two-variable Jacobi theta function `jacobiTheta₂`.
- The explicit 1D Riemann zeta bound `oneDim_theta_series_le_zeta` for the lattice tail series and
  the attainment and positivity of the optimized constant `jacobiThetaMinConst m` on `(1, 4/3)`.

## Main declarations

- `gaussian1D`, `gaussian1D_def`, `norm_phiTransform_gaussian1D`.
- `isRegularCutoff_gaussian1D`, `kappaNorm_gaussian1D_of_le_two_pi`,
  `kappaNorm_gaussian1D_of_ge_two_pi`.
- `thetaMod_gaussian1D_eq_jacobiTheta₂`, `thetaMod_shift_gaussian1D_eq_jacobiTheta₂`.
- `oneDim_theta_series_le_zeta`, `jacobiThetaConst`, `jacobiThetaConst_def`,
  `jacobiThetaMinConst`, `jacobiThetaMinConst_def`, `jacobiThetaMinConst_le`,
  `jacobiThetaMinConst_attained`, `jacobiThetaMinConst_pos`.

## Source correspondence

- `study-of-the-orbits.tex`:
  `\eqref{eq:k=1_constant}` (1D Riemann zeta series bound).
- `theta-function-bounds.tex`:
  `\eqref{statement-thm-bound-theta3-implied-constant}`, `\eqref{phi-transform-gaussian}`,
  `\eqref{formula-kappa-eta-gaussian}`.
-/

@[expose] public section

namespace Papers.arxiv_2306_11119

open Complex Real MeasureTheory Set Filter UpperHalfPlane
open scoped Real Topology RealInnerProductSpace

/-! ### Internal 1D Euclidean Bridges -/

private noncomputable def equiv1D : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma equiv1D_apply_zero (t : ℝ) : equiv1D t 0 = t := rfl

private lemma measurePreserving_equiv1D :
    MeasurePreserving equiv1D volume volume := by
  unfold equiv1D
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma integral_euclidean1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : EuclideanSpace ℝ (Fin 1) → E) :
    ∫ v : EuclideanSpace ℝ (Fin 1), g v = ∫ t : ℝ, g (equiv1D t) :=
  (measurePreserving_equiv1D.integral_comp equiv1D.measurableEmbedding g).symm

private lemma norm_sq_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private lemma norm_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by rw [norm_sq_fin1, sq_abs]
  nlinarith [norm_nonneg v, abs_nonneg (v 0)]

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : inner ℝ u v = u 0 * v 0 := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

/-! ### Section 1: 1D Gaussian Cut-off and Rotational Invariance -/

/-- The standard 1D Gaussian cut-off function `f(w) = exp(-π w₀²)`. -/
noncomputable def gaussian1D (w : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  ((Real.exp (-Real.pi * (w 0) ^ 2) : ℝ) : ℂ)

/-- Unfolding identity for `gaussian1D`. -/
theorem gaussian1D_def (w : EuclideanSpace ℝ (Fin 1)) :
    gaussian1D w = ((Real.exp (-Real.pi * (w 0) ^ 2) : ℝ) : ℂ) := rfl

@[simp]
private lemma gaussian1D_neg (w : EuclideanSpace ℝ (Fin 1)) :
    gaussian1D (-w) = gaussian1D w := by
  simp [gaussian1D]

@[simp]
private lemma norm_gaussian1D (w : EuclideanSpace ℝ (Fin 1)) :
    ‖gaussian1D w‖ = Real.exp (-Real.pi * (w 0) ^ 2) := by
  rw [gaussian1D, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma continuous_gaussian1D : Continuous gaussian1D := by
  unfold gaussian1D
  have h0 : Continuous fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 := PiLp.continuous_apply 2 _ 0
  fun_prop

/-- Rotational invariance in modulus of the Shale–Weil transform of `gaussian1D`:
`‖f_φ(w)‖ = exp(-π w₀²)` for all `φ ∈ ℝ` and `w ∈ ℝ¹`. -/
theorem norm_phiTransform_gaussian1D (φ : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    ‖phiTransform φ gaussian1D w‖ = Real.exp (-Real.pi * (w 0) ^ 2) := by
  rw [phiTransform_def]
  by_cases hsin : Real.sin φ = 0
  · simp only [hsin, ↓reduceIte]
    split_ifs <;> simp
  · simp only [hsin, ↓reduceIte, Nat.cast_one]
    rw [integral_euclidean1D]
    set s := Real.sin φ
    set c₀ := Real.cos φ
    set u := w 0
    set b : ℂ := -(Real.pi : ℂ) + (Real.pi : ℂ) * ((c₀ / s : ℝ) : ℂ) * Complex.I
    set c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * ((u / s : ℝ) : ℂ)
    set d : ℂ := (Real.pi : ℂ) * Complex.I * ((u ^ 2 * (c₀ / s) : ℝ) : ℂ)
    have hb_re : b.re < 0 := by
      have : b.re = -Real.pi := by simp [b]
      linarith [Real.pi_pos]
    have hb_ne : b ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hb_re
      exact lt_irrefl 0 hb_re
    have hintegrand :
        (fun t : ℝ ↦
          eChar (((1 / 2) * (‖w‖ ^ 2 + ‖equiv1D t‖ ^ 2) * c₀ - inner ℝ w (equiv1D t)) / s) *
            gaussian1D (equiv1D t)) =
        fun t : ℝ ↦ Complex.exp (b * (t : ℂ) ^ 2 + c * (t : ℂ) + d) := by
      ext t
      rw [eChar_def, gaussian1D_def, Complex.ofReal_exp, ← Complex.exp_add,
        norm_sq_fin1 w, norm_sq_fin1 (equiv1D t), inner_fin1 w (equiv1D t), equiv1D_apply_zero]
      congr 1
      simp only [b, c, d, u]
      push_cast
      field_simp [hsin]
      ring
    rw [hintegrand, integral_cexp_quadratic hb_re c d]
    have hsc_c : (c₀ : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq φ
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    have hexp_arg : d - c ^ 2 / (4 * b) = -(Real.pi : ℂ) * (u : ℂ) ^ 2 := by
      have hmul : (d + (Real.pi : ℂ) * (u : ℂ) ^ 2) * (4 * b) = c ^ 2 := by
        simp only [b, c, d]
        push_cast
        field_simp [hs_c]
        ring_nf
        rw [Complex.I_sq]
        linear_combination -4 * (u : ℂ) ^ 2 * hsc_c
      field_simp [hb_ne]
      linear_combination hmul
    have hnorm_neg_b : ‖-b‖ = Real.pi / |s| := by
      have hsq : ‖-b‖ ^ 2 = (Real.pi / |s|) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_neg, Complex.normSq_apply]
        have hbre : b.re = -Real.pi := by simp [b]
        have hbim : b.im = Real.pi * (c₀ / s) := by simp [b]
        rw [hbre, hbim, div_pow, sq_abs]
        have hsc : c₀ ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
        field_simp [hsin]
        linear_combination hsc
      have hpos : 0 ≤ Real.pi / |s| := div_nonneg Real.pi_pos.le (abs_nonneg s)
      nlinarith [norm_nonneg (-b)]
    have hnorm_div : ‖(Real.pi : ℂ) / -b‖ = |s| := by
      rw [norm_div, Complex.norm_of_nonneg Real.pi_pos.le, hnorm_neg_b,
        div_div_cancel₀ Real.pi_pos.ne']
    have hcpow : ‖((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ)‖ = |s| ^ ((1 : ℝ) / 2) := by
      rw [show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_real, hnorm_div]
    have hexp_norm : ‖Complex.exp (d - c ^ 2 / (4 * b))‖ = Real.exp (-Real.pi * u ^ 2) := by
      rw [hexp_arg, show -(Real.pi : ℂ) * (u : ℂ) ^ 2 = ((-Real.pi * u ^ 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hs_pos : 0 < |s| := abs_pos.mpr hsin
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _), hcpow, hexp_norm, ← mul_assoc,
      ← Real.rpow_add hs_pos, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring, Real.rpow_zero,
      one_mul]

/-! ### Section 2: Exact `κ_η` Regularity Norm of `gaussian1D` -/

private lemma gaussian_weight_le_one {η t : ℝ} (h0 : 0 ≤ η) (h2 : η ≤ 2 * Real.pi) (ht : 0 ≤ t) :
    (1 + t) ^ (η / 2) * Real.exp (-Real.pi * t) ≤ 1 := by
  have h1t : 0 < 1 + t := by linarith
  rw [Real.rpow_def_of_pos h1t, ← Real.exp_add]
  conv_rhs => rw [← Real.exp_zero]
  rw [Real.exp_le_exp]
  have hlog : Real.log (1 + t) ≤ t := by
    linarith [Real.log_le_sub_one_of_pos h1t]
  have hlog_nonneg : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  nlinarith

private lemma gaussian_weight_le_high {η t : ℝ} (h : 2 * Real.pi ≤ η) (ht : 0 ≤ t) :
    (1 + t) ^ (η / 2) * Real.exp (-Real.pi * t) ≤
      Real.exp Real.pi * (η / (2 * Real.pi)) ^ (η / 2) * Real.exp (-η / 2) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hη : 0 < η := lt_of_lt_of_le hpi h
  have h1t : 0 < 1 + t := by linarith
  have hrat : 0 < η / (2 * Real.pi) := div_pos hη hpi
  have hu : 0 < (2 * Real.pi / η) * (1 + t) := by positivity
  have hlog_u := Real.log_le_sub_one_of_pos hu
  have hmul : (Real.log ((2 * Real.pi / η) * (1 + t))) * (η / 2) ≤
      Real.pi * (1 + t) - η / 2 := by
    have hstep := mul_le_mul_of_nonneg_right hlog_u (show 0 ≤ η / 2 by positivity)
    have hrhs : ((2 * Real.pi / η) * (1 + t) - 1) * (η / 2) = Real.pi * (1 + t) - η / 2 := by
      field_simp [hη.ne']
    linarith
  rw [Real.log_mul (by positivity) h1t.ne', Real.log_div hpi.ne' hη.ne'] at hmul
  have hlog_rat : Real.log (η / (2 * Real.pi)) = Real.log η - Real.log (2 * Real.pi) :=
    Real.log_div hη.ne' hpi.ne'
  rw [Real.rpow_def_of_pos h1t, Real.rpow_def_of_pos hrat, hlog_rat,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- For every `η ≥ 0`, `gaussian1D` belongs to the regular cut-off space `S_η(ℝ¹)`. -/
theorem isRegularCutoff_gaussian1D {η : ℝ} (hη : 0 ≤ η) :
    IsRegularCutoff η gaussian1D := by
  rw [isRegularCutoff_iff]
  refine ⟨continuous_gaussian1D, ?_⟩
  rcases le_total η (2 * Real.pi) with h2 | h2
  · refine ⟨1, ?_⟩
    rintro _ ⟨⟨w, φ⟩, rfl⟩
    rw [kappaWeight_def, norm_phiTransform_gaussian1D, norm_sq_fin1]
    exact gaussian_weight_le_one hη h2 (sq_nonneg (w 0))
  · refine ⟨Real.exp Real.pi * (η / (2 * Real.pi)) ^ (η / 2) * Real.exp (-η / 2), ?_⟩
    rintro _ ⟨⟨w, φ⟩, rfl⟩
    rw [kappaWeight_def, norm_phiTransform_gaussian1D, norm_sq_fin1]
    exact gaussian_weight_le_high h2 (sq_nonneg (w 0))

/-- Exact evaluation `κ_η(gaussian1D) = 1` for `0 ≤ η ≤ 2π`. -/
theorem kappaNorm_gaussian1D_of_le_two_pi {η : ℝ} (h0 : 0 ≤ η) (h2 : η ≤ 2 * Real.pi) :
    kappaNorm η gaussian1D = 1 := by
  apply le_antisymm
  · refine kappaNorm_le_of_forall fun w φ ↦ ?_
    rw [norm_phiTransform_gaussian1D, norm_sq_fin1]
    exact gaussian_weight_le_one h0 h2 (sq_nonneg (w 0))
  · have hle := kappaWeight_le_kappaNorm (isRegularCutoff_gaussian1D h0) 0 0
    simpa [norm_phiTransform_gaussian1D] using hle

/-- Exact evaluation `κ_η(gaussian1D) = e^π (η / (2π))^{η/2} e^{-η/2}` for `η ≥ 2π`. -/
theorem kappaNorm_gaussian1D_of_ge_two_pi {η : ℝ} (h : 2 * Real.pi ≤ η) :
    kappaNorm η gaussian1D =
      Real.exp Real.pi * (η / (2 * Real.pi)) ^ (η / 2) * Real.exp (-η / 2) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have h0 : 0 ≤ η := le_trans hpi.le h
  apply le_antisymm
  · refine kappaNorm_le_of_forall fun w φ ↦ ?_
    rw [norm_phiTransform_gaussian1D, norm_sq_fin1]
    exact gaussian_weight_le_high h (sq_nonneg (w 0))
  · have hsub : 0 ≤ η / (2 * Real.pi) - 1 := by
      rw [sub_nonneg, one_le_div hpi]
      exact h
    let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.sqrt (η / (2 * Real.pi) - 1)]
    have hw₀_sq : (w₀ 0) ^ 2 = η / (2 * Real.pi) - 1 := Real.sq_sqrt hsub
    have hle := kappaWeight_le_kappaNorm (isRegularCutoff_gaussian1D h0) w₀ 0
    rw [norm_phiTransform_gaussian1D, norm_sq_fin1, hw₀_sq] at hle
    have h1 : 1 + (η / (2 * Real.pi) - 1) = η / (2 * Real.pi) := by ring
    have h2 : -Real.pi * (η / (2 * Real.pi) - 1) = Real.pi + (-η / 2) := by
      field_simp [Real.pi_pos.ne']
      ring
    rw [h1, h2, Real.exp_add] at hle
    linarith

/-! ### Section 3: Identification with Mathlib's Two-Variable Jacobi Theta Function -/

/-- Exact relation between the 1D Jacobi theta modulus `thetaMod gaussian1D` and Mathlib's
two-variable Jacobi theta function `jacobiTheta₂`. -/
theorem thetaMod_gaussian1D_eq_jacobiTheta₂ (x : ℝ) {y : ℝ} (hy : 0 < y) (ξ₁ : ℝ) :
    thetaMod gaussian1D ⟨⟨x, y⟩, hy⟩ 0 (WithLp.toLp 2 ![ξ₁], 0) =
      y ^ ((1 : ℝ) / 4) * ‖jacobiTheta₂ (ξ₁ : ℂ) ((x : ℂ) + Complex.I * y)‖ := by
  have hz_re : (⟨⟨x, y⟩, hy⟩ : ℍ).re = x := rfl
  have hz_im : (⟨⟨x, y⟩, hy⟩ : ℍ).im = y := rfl
  rw [thetaMod_def, hz_re, hz_im]
  simp only [Nat.cast_one, phiTransform_zero, sub_zero]
  congr 2
  rw [jacobiTheta₂, ← (Equiv.funUnique (Fin 1) ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hn0 : Equiv.funUnique (Fin 1) ℤ n = n 0 := rfl
  have hsmul : ((Real.sqrt y • intVec n) 0) ^ 2 = y * (n 0 : ℝ) ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, intVec_apply, mul_pow, Real.sq_sqrt hy.le]
  rw [hn0, jacobiTheta₂_term, gaussian1D_def, hsmul, eChar_def, Complex.ofReal_exp,
    ← Complex.exp_add, norm_sq_fin1, inner_fin1]
  congr 1
  simp only [intVec_apply, Matrix.cons_val_zero]
  push_cast
  have hIsq : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(Real.pi : ℂ) * (n 0 : ℂ) ^ 2 * (y : ℂ) * hIsq

/-- Exact relation between the Schrödinger-shifted Gaussian theta modulus and `jacobiTheta₂`
at `z = α + β x` and `τ = x + i ε`. -/
theorem thetaMod_shift_gaussian1D_eq_jacobiTheta₂ (x : ℝ) {ε : ℝ} (hε : 0 < ε) (α β : ℝ) :
    thetaMod (schrodingerOp ⟨0, Real.sqrt ε • WithLp.toLp 2 ![β], 0⟩ gaussian1D)
      ⟨⟨x, ε⟩, hε⟩ 0 (WithLp.toLp 2 ![α], -WithLp.toLp 2 ![β]) =
      ε ^ ((1 : ℝ) / 4) * ‖jacobiTheta₂ ((α + β * x : ℝ) : ℂ) ((x : ℂ) + Complex.I * ε)‖ := by
  have hz_re : (⟨⟨x, ε⟩, hε⟩ : ℍ).re = x := rfl
  have hz_im : (⟨⟨x, ε⟩, hε⟩ : ℍ).im = ε := rfl
  rw [← thetaMod_gaussian1D_eq_jacobiTheta₂ x hε (α + β * x), thetaMod_def, thetaMod_def, hz_re,
    hz_im]
  simp only [Nat.cast_one, phiTransform_zero, schrodingerOp_xi₂, sub_neg_eq_add, sub_zero]
  congr 1
  have hpull :
      (∑' n : Fin 1 → ℤ,
        gaussian1D (Real.sqrt ε • (intVec n + WithLp.toLp 2 ![β]) -
          Real.sqrt ε • WithLp.toLp 2 ![β]) *
          eChar ((1 / 2) * ‖intVec n + WithLp.toLp 2 ![β]‖ ^ 2 * x +
            inner ℝ (intVec n) (WithLp.toLp 2 ![α]))) =
      eChar ((1 / 2) * β ^ 2 * x) *
        (∑' n : Fin 1 → ℤ,
          gaussian1D (Real.sqrt ε • intVec n) *
            eChar ((1 / 2) * ‖intVec n‖ ^ 2 * x +
              inner ℝ (intVec n) (WithLp.toLp 2 ![α + β * x]))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [smul_add, add_sub_cancel_right]
    rw [show eChar ((1 / 2) * β ^ 2 * x) *
        (gaussian1D (Real.sqrt ε • intVec n) *
          eChar ((1 / 2) * ‖intVec n‖ ^ 2 * x +
            inner ℝ (intVec n) (WithLp.toLp 2 ![α + β * x]))) =
        gaussian1D (Real.sqrt ε • intVec n) *
          (eChar ((1 / 2) * β ^ 2 * x) *
            eChar ((1 / 2) * ‖intVec n‖ ^ 2 * x +
              inner ℝ (intVec n) (WithLp.toLp 2 ![α + β * x]))) by ring,
      ← eChar_add]
    congr 2
    rw [norm_sq_fin1, norm_sq_fin1, inner_fin1, inner_fin1]
    simp only [PiLp.add_apply, intVec_apply, Matrix.cons_val_zero]
    ring
  rw [hpull, norm_mul, norm_eChar, one_mul]

/-! ### Section 4: 1D Riemann Zeta Tail Bound and Implied-Constant Optimization -/

private lemma summable_one_add_rpow_neg {η : ℝ} (hη : 1 < η) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-η) := by
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-η) :=
    Real.summable_nat_rpow.mpr (by linarith)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1

private lemma re_riemannZeta_eq_tsum {η : ℝ} (hη : 1 < η) :
    (riemannZeta (η : ℂ)).re = ∑' k : ℕ, ((k : ℝ) + 1) ^ (-η) := by
  have hre : 1 < (η : ℂ).re := by simpa using hη
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hre
  have hterm : (fun k : ℕ ↦ (1 : ℂ) / ((k : ℂ) + 1) ^ (η : ℂ)) =
      fun k : ℕ ↦ ((((k : ℝ) + 1) ^ (-η) : ℝ) : ℂ) := by
    ext k
    have hk : 0 < (k : ℝ) + 1 := by positivity
    rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hk.le, one_div, ← Complex.ofReal_inv, Real.rpow_neg hk.le]
  rw [hterm, ← Complex.ofReal_tsum] at hzeta
  rw [hzeta, Complex.ofReal_re]

private lemma riemannZeta_re_pos {η : ℝ} (hη : 1 < η) :
    0 < (riemannZeta (η : ℂ)).re := by
  rw [re_riemannZeta_eq_tsum hη, (summable_one_add_rpow_neg hη).tsum_eq_zero_add]
  have h0 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
  rw [h0, Real.one_rpow]
  have hnn : 0 ≤ ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) ^ (-η) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  linarith

private lemma tsum_shifted_half_eq_zeta {η : ℝ} (hη : 1 < η) :
    (∑' k : ℕ, ((k : ℝ) + 1 - 1 / 2) ^ (-η)) =
      ((2 : ℝ) ^ η - 1) * (riemannZeta (η : ℂ)).re := by
  let g : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-η)
  have hsum : Summable g := summable_one_add_rpow_neg hη
  have heven : Summable fun k : ℕ ↦ g (2 * k) :=
    hsum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hodd : Summable fun k : ℕ ↦ g (2 * k + 1) :=
    hsum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hsplit : (∑' k, g (2 * k)) + ∑' k, g (2 * k + 1) = ∑' n, g n :=
    tsum_even_add_odd heven hodd
  have hodd_eq : (∑' k : ℕ, g (2 * k + 1)) = (2 : ℝ) ^ (-η) * ∑' n : ℕ, g n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk : 0 ≤ (k : ℝ) + 1 := by positivity
    dsimp only [g]
    rw [show ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) by push_cast; ring,
      Real.mul_rpow zero_le_two hk]
  have hrewrite :
      (∑' k : ℕ, ((k : ℝ) + 1 - 1 / 2) ^ (-η)) = (2 : ℝ) ^ η * ∑' k : ℕ, g (2 * k) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk : 0 < 2 * (k : ℝ) + 1 := by positivity
    dsimp only [g]
    rw [show (k : ℝ) + 1 - 1 / 2 = (2 * (k : ℝ) + 1) / 2 by ring,
      Real.div_rpow hk.le zero_le_two, div_eq_mul_inv,
      ← Real.rpow_neg zero_le_two, neg_neg, mul_comm,
      show 2 * (k : ℝ) + 1 = ((2 * k : ℕ) : ℝ) + 1 by push_cast; ring]
  rw [hrewrite, re_riemannZeta_eq_tsum hη]
  change (2 : ℝ) ^ η * ∑' k : ℕ, g (2 * k) = ((2 : ℝ) ^ η - 1) * ∑' n : ℕ, g n
  have h2pow : (2 : ℝ) ^ η * (2 : ℝ) ^ (-η) = 1 := by
    rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
  have hodd_sum : (∑' k : ℕ, g (2 * k)) = (1 - (2 : ℝ) ^ (-η)) * ∑' n : ℕ, g n := by
    linarith [hsplit, hodd_eq]
  rw [hodd_sum, ← mul_assoc]
  congr 1
  linear_combination -h2pow

private lemma zero_term_bound {η y θ : ℝ} {m : ℕ}
    (hη : 1 < η) (hy : (1 / 2 : ℝ) ≤ y) (hm : 0 < m)
    (hθ : (1 : ℝ) / (2 * m) ≤ θ) :
    y ^ ((1 : ℝ) / 4) * (1 + θ ^ 2 * y) ^ (-(η / 2)) ≤
      (2 : ℝ) ^ ((2 * η - 1) / 4) * (2 * (m : ℝ)) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m_pos : 0 < 2 * (m : ℝ) := by positivity
  have hθ_pos : 0 < θ := lt_of_lt_of_le (div_pos one_pos h2m_pos) hθ
  have hy_pos : 0 < y := by linarith
  set t := θ ^ 2 * y
  have ht_pos : 0 < t := by positivity
  have hy_eq : y ^ ((1 : ℝ) / 4) = θ ^ (-(1 : ℝ) / 2) * t ^ ((1 : ℝ) / 4) := by
    rw [show t = θ ^ 2 * y from rfl, Real.mul_rpow (sq_nonneg θ) hy_pos.le,
      ← Real.rpow_natCast θ 2, ← Real.rpow_mul hθ_pos.le, ← mul_assoc,
      ← Real.rpow_add hθ_pos]
    norm_num
  have ht_le : t ^ ((1 : ℝ) / 4) * (1 + t) ^ (-(η / 2)) ≤ 1 := by
    have h1 : t ^ ((1 : ℝ) / 4) ≤ (1 + t) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow ht_pos.le (by linarith) (by norm_num)
    have h2 : (1 + t) ^ ((1 : ℝ) / 4) * (1 + t) ^ (-(η / 2)) ≤ 1 := by
      rw [← Real.rpow_add (by linarith : 0 < 1 + t)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)) h2
  have hθ_rpow : θ ^ (-(1 : ℝ) / 2) ≤ 2 * (m : ℝ) := by
    have h1 : θ ^ (-(1 : ℝ) / 2) ≤ ((1 : ℝ) / (2 * m)) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (div_pos one_pos h2m_pos) hθ (by norm_num)
    have h2 : ((1 : ℝ) / (2 * m)) ^ (-(1 : ℝ) / 2) = (2 * (m : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [one_div, Real.inv_rpow h2m_pos.le, ← Real.rpow_neg h2m_pos.le]
      congr 1; norm_num
    have h3 : (2 * (m : ℝ)) ^ ((1 : ℝ) / 2) ≤ (2 * (m : ℝ)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h3
    linarith
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  calc y ^ ((1 : ℝ) / 4) * (1 + θ ^ 2 * y) ^ (-(η / 2))
      = θ ^ (-(1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4) * (1 + t) ^ (-(η / 2))) := by
          rw [hy_eq, mul_assoc]
    _ ≤ θ ^ (-(1 : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left ht_le (Real.rpow_nonneg hθ_pos.le _)
    _ ≤ 2 * (m : ℝ) := by linarith
    _ ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) * (2 * (m : ℝ)) := by nlinarith

private lemma tail_term_bound {η y u : ℝ} (hη : 1 < η) (hy : (1 / 2 : ℝ) ≤ y) (hu : 0 < |u|) :
    y ^ ((1 : ℝ) / 4) * (1 + u ^ 2 * y) ^ (-(η / 2)) ≤
      (2 : ℝ) ^ ((2 * η - 1) / 4) * |u| ^ (-η) := by
  have hy_pos : 0 < y := by linarith
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hu)
  have h1 : (1 + u ^ 2 * y) ^ (-(η / 2)) ≤ (u ^ 2 * y) ^ (-(η / 2)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hu2_pos hy_pos) (by linarith) (by linarith)
  have h2 : (u ^ 2 * y) ^ (-(η / 2)) = |u| ^ (-η) * y ^ (-(η / 2)) := by
    rw [← sq_abs u, Real.mul_rpow (sq_nonneg |u|) hy_pos.le, ← Real.rpow_natCast |u| 2,
      ← Real.rpow_mul hu.le]
    congr 2; push_cast; ring
  have hy_comb : y ^ ((1 : ℝ) / 4) * y ^ (-(η / 2)) ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) := by
    rw [← Real.rpow_add hy_pos, show (1 : ℝ) / 4 + -(η / 2) = -((2 * η - 1) / 4) by ring]
    calc y ^ (-((2 * η - 1) / 4))
        ≤ (1 / 2 : ℝ) ^ (-((2 * η - 1) / 4)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hy (by linarith)
      _ = (2 : ℝ) ^ ((2 * η - 1) / 4) := by
          rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
  calc y ^ ((1 : ℝ) / 4) * (1 + u ^ 2 * y) ^ (-(η / 2))
      ≤ y ^ ((1 : ℝ) / 4) * (|u| ^ (-η) * y ^ (-(η / 2))) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy_pos.le _)
    _ = (y ^ ((1 : ℝ) / 4) * y ^ (-(η / 2))) * |u| ^ (-η) := by ring
    _ ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) * |u| ^ (-η) :=
          mul_le_mul_of_nonneg_right hy_comb (Real.rpow_nonneg hu.le _)

private lemma shift_pos_abs_ge (k : ℕ) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    (k : ℝ) + 1 - 1 / 2 ≤ |(((k + 1 : ℤ) : ℝ)) + δ| := by
  have htri := abs_sub_abs_le_abs_sub ((k : ℝ) + 1) (-δ)
  rw [abs_of_pos (by positivity : 0 < (k : ℝ) + 1), abs_neg, sub_neg_eq_add] at htri
  push_cast
  linarith

private lemma shift_neg_abs_ge (k : ℕ) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    (k : ℝ) + 1 - 1 / 2 ≤ |((-((k : ℤ) + 1) : ℤ) : ℝ) + δ| := by
  have htri := abs_sub_abs_le_abs_sub ((k : ℝ) + 1) δ
  rw [abs_of_pos (by positivity : 0 < (k : ℝ) + 1)] at htri
  have heq : |((-((k : ℤ) + 1) : ℤ) : ℝ) + δ| = |(k : ℝ) + 1 - δ| := by
    rw [← abs_neg]; push_cast; ring_nf
  linarith

/-- Explicit 1D Riemann zeta bound for the lattice tail series when `distToInt ![ξ₂] ≥ 1 / (2m)`
and `y ≥ 1 / 2`. -/
theorem oneDim_theta_series_le_zeta {η y ξ₂ : ℝ} {m : ℕ}
    (hη : 1 < η) (hy : (1 / 2 : ℝ) ≤ y) (hm : 0 < m)
    (hdist : (1 : ℝ) / (2 * m) ≤ distToInt (WithLp.toLp 2 ![ξ₂])) :
    y ^ ((1 : ℝ) / 4) *
      (∑' n : Fin 1 → ℤ, (1 + ‖intVec n - WithLp.toLp 2 ![ξ₂]‖ ^ 2 * y) ^ (-(η / 2))) ≤
      (2 : ℝ) ^ ((2 * η - 1) / 4) *
        (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) := by
  set v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![ξ₂]
  set n₀ : ℤ := round ξ₂
  set δ : ℝ := (n₀ : ℝ) - ξ₂
  set θ : ℝ := |δ|
  have hθ_eq : distToInt v = θ := by
    rw [distToInt_eq_round, norm_fin1]
    simp [v, roundVec_apply, n₀, δ, θ]
  have hθ_lo : (1 : ℝ) / (2 * m) ≤ θ := by rwa [← hθ_eq]
  have hθ_hi : θ ≤ 1 / 2 := by
    have h := abs_sub_round ξ₂
    rwa [abs_sub_comm] at h
  have hθ_nonneg : 0 ≤ θ := abs_nonneg δ
  let F : ℤ → ℝ := fun j ↦
    y ^ ((1 : ℝ) / 4) * (1 + ((j : ℝ) + δ) ^ 2 * y) ^ (-(η / 2))
  have hreindex :
      y ^ ((1 : ℝ) / 4) * (∑' n : Fin 1 → ℤ, (1 + ‖intVec n - v‖ ^ 2 * y) ^ (-(η / 2))) =
        ∑' j : ℤ, F j := by
    rw [← tsum_mul_left]
    conv_rhs => rw [← (Equiv.subRight n₀).tsum_eq, ← (Equiv.funUnique (Fin 1) ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hn0 : Equiv.funUnique (Fin 1) ℤ n = n 0 := rfl
    have hsub : Equiv.subRight n₀ (n 0) = n 0 - n₀ := rfl
    rw [hn0, hsub, norm_sq_fin1]
    dsimp only [F, δ, v]
    simp only [PiLp.sub_apply, intVec_apply, Matrix.cons_val_zero]
    push_cast
    ring_nf
  rw [hreindex]
  let g : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-η)
  have hg_sum : Summable g := summable_one_add_rpow_neg hη
  have hMaj_base : Summable fun k : ℕ ↦ ((k : ℝ) + 1 - 1 / 2) ^ (-η) := by
    have heven : Summable fun k : ℕ ↦ g (2 * k) :=
      hg_sum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    refine (heven.mul_left ((2 : ℝ) ^ η)).congr fun k ↦ ?_
    dsimp only [g]
    have hk : 0 < 2 * (k : ℝ) + 1 := by positivity
    rw [show (k : ℝ) + 1 - 1 / 2 = (2 * (k : ℝ) + 1) / 2 by ring,
      Real.div_rpow hk.le zero_le_two, div_eq_mul_inv,
      ← Real.rpow_neg zero_le_two, neg_neg, mul_comm,
      show 2 * (k : ℝ) + 1 = ((2 * k : ℕ) : ℝ) + 1 by push_cast; ring]
  have hMaj_sum : Summable fun k : ℕ ↦
      (2 : ℝ) ^ ((2 * η - 1) / 4) * (((k : ℝ) + 1 - 1 / 2) ^ (-η)) :=
    hMaj_base.mul_left _
  have hF_pos_sum : Summable fun k : ℕ ↦ F (k + 1) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hMaj_sum
    have hk_abs := shift_pos_abs_ge k hθ_hi
    have hpos : 0 < (k : ℝ) + 1 - 1 / 2 := by linarith
    exact (tail_term_bound hη hy (lt_of_lt_of_le hpos hk_abs)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hk_abs (by linarith))
        (by positivity))
  have hF_neg_sum : Summable fun k : ℕ ↦ F (-((k : ℤ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hMaj_sum
    have hk_abs := shift_neg_abs_ge k hθ_hi
    have hpos : 0 < (k : ℝ) + 1 - 1 / 2 := by linarith
    exact (tail_term_bound hη hy (lt_of_lt_of_le hpos hk_abs)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hk_abs (by linarith))
        (by positivity))
  rw [tsum_of_add_one_of_neg_add_one hF_pos_sum hF_neg_sum]
  have hF0 : F 0 ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) * (2 * (m : ℝ)) := by
    have h0sq : ((0 : ℝ) + δ) ^ 2 = θ ^ 2 := by simp [θ, sq_abs]
    dsimp only [F]
    push_cast
    rw [h0sq]
    exact zero_term_bound hη hy hm hθ_lo
  have hpair :
      (∑' k : ℕ, F (k + 1)) + (∑' k : ℕ, F (-((k : ℤ) + 1))) ≤
        (2 : ℝ) ^ ((2 * η - 1) / 4) *
          (2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) := by
    rw [← Summable.tsum_add hF_pos_sum hF_neg_sum]
    have hMaj2 : Summable fun k : ℕ ↦
        (2 : ℝ) ^ ((2 * η - 1) / 4) *
          (((k : ℝ) + 1 - 1 / 2) ^ (-η) + ((k : ℝ) + 1) ^ (-η)) :=
      (hMaj_base.add hg_sum).mul_left _
    have hle_sum :
        (∑' k : ℕ, (F (k + 1) + F (-((k : ℤ) + 1)))) ≤
          ∑' k : ℕ, (2 : ℝ) ^ ((2 * η - 1) / 4) *
            (((k : ℝ) + 1 - 1 / 2) ^ (-η) + ((k : ℝ) + 1) ^ (-η)) := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) (hF_pos_sum.add hF_neg_sum) hMaj2
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have hpair_abs :
          |(((k + 1 : ℤ) : ℝ)) + δ| ^ (-η) + |((-((k : ℤ) + 1) : ℤ) : ℝ) + δ| ^ (-η) =
            ((k : ℝ) + 1 - θ) ^ (-η) + ((k : ℝ) + 1 + θ) ^ (-η) := by
        rcases le_or_gt 0 δ with hδ | hδ
        · have hθd : θ = δ := abs_of_nonneg hδ
          have ha1 : |(((k + 1 : ℤ) : ℝ)) + δ| = (k : ℝ) + 1 + θ := by
            rw [hθd]; push_cast; exact abs_of_pos (by linarith)
          have ha2 : |((-((k : ℤ) + 1) : ℤ) : ℝ) + δ| = (k : ℝ) + 1 - θ := by
            rw [← abs_neg, hθd]; push_cast
            rw [show -(-((k : ℝ) + 1) + δ) = (k : ℝ) + 1 - δ by ring]
            exact abs_of_pos (by linarith)
          rw [ha1, ha2, add_comm]
        · have hθd : θ = -δ := abs_of_neg hδ
          have ha1 : |(((k + 1 : ℤ) : ℝ)) + δ| = (k : ℝ) + 1 - θ := by
            rw [hθd]; push_cast
            rw [show (k : ℝ) + 1 - -δ = (k : ℝ) + 1 + δ by ring]
            exact abs_of_pos (by linarith)
          have ha2 : |((-((k : ℤ) + 1) : ℤ) : ℝ) + δ| = (k : ℝ) + 1 + θ := by
            rw [← abs_neg, hθd]; push_cast
            rw [show -(-((k : ℝ) + 1) + δ) = (k : ℝ) + 1 + -δ by ring]
            exact abs_of_pos (by linarith)
          rw [ha1, ha2]
      have hpos : 0 < (k : ℝ) + 1 - 1 / 2 := by linarith
      have hb1 : F (k + 1) ≤
          (2 : ℝ) ^ ((2 * η - 1) / 4) * |(((k + 1 : ℤ) : ℝ)) + δ| ^ (-η) :=
        tail_term_bound hη hy (lt_of_lt_of_le hpos (shift_pos_abs_ge k hθ_hi))
      have hb2 : F (-((k : ℤ) + 1)) ≤
          (2 : ℝ) ^ ((2 * η - 1) / 4) * |((-((k : ℤ) + 1) : ℤ) : ℝ) + δ| ^ (-η) :=
        tail_term_bound hη hy (lt_of_lt_of_le hpos (shift_neg_abs_ge k hθ_hi))
      have hm1 : ((k : ℝ) + 1 - θ) ^ (-η) ≤ ((k : ℝ) + 1 - 1 / 2) ^ (-η) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      have hm2 : ((k : ℝ) + 1 + θ) ^ (-η) ≤ ((k : ℝ) + 1) ^ (-η) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      calc F (k + 1) + F (-((k : ℤ) + 1))
          ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) *
              (|(((k + 1 : ℤ) : ℝ)) + δ| ^ (-η) +
                |((-((k : ℤ) + 1) : ℤ) : ℝ) + δ| ^ (-η)) := by linarith
        _ = (2 : ℝ) ^ ((2 * η - 1) / 4) *
              (((k : ℝ) + 1 - θ) ^ (-η) + ((k : ℝ) + 1 + θ) ^ (-η)) := by rw [hpair_abs]
        _ ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) *
              (((k : ℝ) + 1 - 1 / 2) ^ (-η) + ((k : ℝ) + 1) ^ (-η)) :=
            mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (by positivity)
    refine hle_sum.trans ?_
    rw [tsum_mul_left, Summable.tsum_add hMaj_base hg_sum,
      tsum_shifted_half_eq_zeta hη, ← re_riemannZeta_eq_tsum hη]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2η : (2 : ℝ) < (2 : ℝ) ^ η := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hη
    have hzeta_pos : 0 < (riemannZeta (η : ℂ)).re := riemannZeta_re_pos hη
    nlinarith
  linarith

/-- Explicit constant function `h(m, η) = 2^{-1/4} 6^η (2m + 2 ζ(η) (2^η - 1))` appearing in
the uniform Jacobi theta bound. -/
noncomputable def jacobiThetaConst (m : ℕ) (η : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (6 : ℝ) ^ η *
    (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1))

/-- Unfolding identity for `jacobiThetaConst`. -/
theorem jacobiThetaConst_def (m : ℕ) (η : ℝ) :
    jacobiThetaConst m η =
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (6 : ℝ) ^ η *
        (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) := rfl

/-- Optimized constant `inf_{1 < η < 4/3} jacobiThetaConst m η` for the classical Jacobi theta
bound. -/
noncomputable def jacobiThetaMinConst (m : ℕ) : ℝ :=
  sInf (jacobiThetaConst m '' Set.Ioo (1 : ℝ) (4 / 3))

/-- Unfolding identity for `jacobiThetaMinConst`. -/
theorem jacobiThetaMinConst_def (m : ℕ) :
    jacobiThetaMinConst m = sInf (jacobiThetaConst m '' Set.Ioo (1 : ℝ) (4 / 3)) := rfl

private lemma jacobiThetaConst_pos_of_gt_one (m : ℕ) {η : ℝ} (hη : 1 < η) :
    0 < jacobiThetaConst m η := by
  rw [jacobiThetaConst_def]
  have h2η : (1 : ℝ) < (2 : ℝ) ^ η - 1 := by
    have : (2 : ℝ) < (2 : ℝ) ^ η := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hη
    linarith
  have hzeta := riemannZeta_re_pos hη
  have hpar : 0 < 2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  positivity

/-- Every parameter `η ∈ (1, 4/3)` upper-bounds `jacobiThetaMinConst m`. -/
theorem jacobiThetaMinConst_le {m : ℕ} {η : ℝ} (hη : η ∈ Set.Ioo (1 : ℝ) (4 / 3)) :
    jacobiThetaMinConst m ≤ jacobiThetaConst m η := by
  rw [jacobiThetaMinConst_def]
  refine csInf_le ⟨0, ?_⟩ ⟨η, hη, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (jacobiThetaConst_pos_of_gt_one m ht.1).le

private lemma continuousOn_jacobiThetaConst (m : ℕ) :
    ContinuousOn (jacobiThetaConst m) (Set.Ioi 1) := by
  intro η hη
  have hne : (η : ℂ) ≠ 1 := by
    intro h1
    have : η = 1 := by simpa using congrArg Complex.re h1
    linarith [Set.mem_Ioi.mp hη]
  have hzeta : ContinuousAt (fun t : ℝ ↦ (riemannZeta (t : ℂ)).re) η :=
    Complex.continuous_re.continuousAt.comp
      ((differentiableAt_riemannZeta hne).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  have hconst : ContinuousAt (jacobiThetaConst m) η := by
    unfold jacobiThetaConst
    refine ContinuousAt.mul ?_ ?_
    · exact continuousAt_const.mul (continuousAt_const.rpow continuousAt_id (Or.inl (by norm_num)))
    · refine continuousAt_const.add ((continuousAt_const.mul hzeta).mul ?_)
      exact (continuousAt_const.rpow continuousAt_id (Or.inl (by norm_num))).sub continuousAt_const
  exact hconst.continuousWithinAt

private lemma nonneg_of_hasDerivAt_nonneg (f f' : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) (h0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 b, HasDerivAt f (f' t) t) (hnn : ∀ t ∈ Set.Icc 0 b, 0 ≤ f' t) :
    ∀ t ∈ Set.Icc 0 b, 0 ≤ f t := by
  have hm : MonotoneOn f (Set.Icc 0 b) := monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t (interior_subset ht)).deriv]; exact hnn t (interior_subset ht))
  exact fun t ht ↦ h0 ▸ hm ⟨le_rfl, hb⟩ ht ht.1

private lemma midpoint_rpow_le {s a : ℝ} (hs : 1 < s) (ha : 1 ≤ a) :
    a ^ (-s) ≤ ((a - 1 / 2) ^ (1 - s) - (a + 1 / 2) ^ (1 - s)) / (s - 1) := by
  let φ : ℝ → ℝ := fun u ↦ (a - u) ^ (-s) + (a + u) ^ (-s) - 2 * a ^ (-s)
  let φ' : ℝ → ℝ := fun u ↦ s * (a - u) ^ (-s - 1) - s * (a + u) ^ (-s - 1)
  have hφ0 : φ 0 = 0 := by simp [φ]; ring
  have hφ : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ φ u := by
    refine nonneg_of_hasDerivAt_nonneg φ φ' (by norm_num) hφ0 (fun u hu ↦ ?_) fun u hu ↦ ?_
    · have hd1 : HasDerivAt (fun y ↦ (a - y) ^ (-s)) ((0 - 1) * (-s) * (a - u) ^ (-s - 1)) u :=
        ((hasDerivAt_const u a).sub (hasDerivAt_id u)).rpow_const (p := -s)
          (Or.inl (show a - u ≠ 0 by linarith [hu.2]))
      have hd2 : HasDerivAt (fun y ↦ (a + y) ^ (-s)) ((0 + 1) * (-s) * (a + u) ^ (-s - 1)) u :=
        ((hasDerivAt_const u a).add (hasDerivAt_id u)).rpow_const (p := -s)
          (Or.inl (show a + u ≠ 0 by linarith [hu.1]))
      exact ((hd1.add hd2).sub_const (2 * a ^ (-s))).congr_deriv (by dsimp only [φ']; ring)
    · dsimp only [φ']
      have hle : (a + u) ^ (-s - 1) ≤ (a - u) ^ (-s - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hu.2]) (by linarith [hu.1]) (by linarith)
      nlinarith
  let Φ : ℝ → ℝ := fun u ↦
    ((a - u) ^ (1 - s) - (a + u) ^ (1 - s)) / (s - 1) - 2 * u * a ^ (-s)
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦ : 0 ≤ Φ (1 / 2) := by
    refine nonneg_of_hasDerivAt_nonneg Φ φ (by norm_num) hΦ0 (fun u hu ↦ ?_) hφ
      (1 / 2) ⟨by norm_num, le_rfl⟩
    have hs1 : s - 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun y ↦ (a - y) ^ (1 - s))
        ((0 - 1) * (1 - s) * (a - u) ^ (1 - s - 1)) u :=
      ((hasDerivAt_const u a).sub (hasDerivAt_id u)).rpow_const (p := 1 - s)
        (Or.inl (show a - u ≠ 0 by linarith [hu.2]))
    have hd2 : HasDerivAt (fun y ↦ (a + y) ^ (1 - s))
        ((0 + 1) * (1 - s) * (a + u) ^ (1 - s - 1)) u :=
      ((hasDerivAt_const u a).add (hasDerivAt_id u)).rpow_const (p := 1 - s)
        (Or.inl (show a + u ≠ 0 by linarith [hu.1]))
    have hd_lin : HasDerivAt (fun u ↦ 2 * u * a ^ (-s)) (2 * a ^ (-s)) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).mul_const (a ^ (-s))
    refine (((hd1.sub hd2).div_const (s - 1)).sub hd_lin).congr_deriv ?_
    dsimp only [φ]
    rw [show 1 - s - 1 = -s by ring]; field_simp [hs1]; ring
  dsimp only [Φ] at hΦ; linarith

private lemma trapezoid_rpow_ge {s a : ℝ} (hs : 1 < s) (ha : 0 < a) :
    (a ^ (1 - s) - (a + 1) ^ (1 - s)) / (s - 1) ≤ (1 / 2) * (a ^ (-s) + (a + 1) ^ (-s)) := by
  let K : ℝ → ℝ := fun t ↦ a ^ (-s) - (a + t) ^ (-s) - s * t * (a + t) ^ (-s - 1)
  let K' : ℝ → ℝ := fun t ↦ s * (s + 1) * t * (a + t) ^ (-s - 2)
  have hK0 : K 0 = 0 := by simp [K]
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ K t := by
    refine nonneg_of_hasDerivAt_nonneg K K' zero_le_one hK0 (fun t ht ↦ ?_) fun t ht ↦ ?_
    · have hat : a + t ≠ 0 := by linarith [ht.1]
      have hd1 : HasDerivAt (fun y ↦ (a + y) ^ (-s)) ((0 + 1) * (-s) * (a + t) ^ (-s - 1)) t :=
        ((hasDerivAt_const t a).add (hasDerivAt_id t)).rpow_const (p := -s) (Or.inl hat)
      have hd2 : HasDerivAt (fun y ↦ (a + y) ^ (-s - 1))
          ((0 + 1) * (-s - 1) * (a + t) ^ (-s - 1 - 1)) t :=
        ((hasDerivAt_const t a).add (hasDerivAt_id t)).rpow_const (p := -s - 1) (Or.inl hat)
      have hst : HasDerivAt (fun t ↦ s * t) s t := by simpa using (hasDerivAt_id t).const_mul s
      refine (((hasDerivAt_const t (a ^ (-s))).sub hd1).sub (hst.mul hd2)).congr_deriv ?_
      dsimp only [K']
      rw [show -s - 1 - 1 = -s - 2 by ring]; ring
    · dsimp only [K']
      have hat : 0 < a + t := by linarith [ht.1]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) ht.1)
        (Real.rpow_nonneg hat.le _)
  let J : ℝ → ℝ := fun t ↦
    (t / 2) * (a ^ (-s) + (a + t) ^ (-s)) - (a ^ (1 - s) - (a + t) ^ (1 - s)) / (s - 1)
  let J' : ℝ → ℝ := fun t ↦ (1 / 2) * K t
  have hJ0 : J 0 = 0 := by simp [J]
  have hJ : 0 ≤ J 1 := by
    refine nonneg_of_hasDerivAt_nonneg J J' zero_le_one hJ0 (fun t ht ↦ ?_)
      (fun t ht ↦ mul_nonneg (by norm_num) (hK t ht)) 1 ⟨zero_le_one, le_rfl⟩
    have hat : a + t ≠ 0 := by linarith [ht.1]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun y ↦ (a + y) ^ (-s)) ((0 + 1) * (-s) * (a + t) ^ (-s - 1)) t :=
      ((hasDerivAt_const t a).add (hasDerivAt_id t)).rpow_const (p := -s) (Or.inl hat)
    have hd2 : HasDerivAt (fun y ↦ (a + y) ^ (1 - s))
        ((0 + 1) * (1 - s) * (a + t) ^ (1 - s - 1)) t :=
      ((hasDerivAt_const t a).add (hasDerivAt_id t)).rpow_const (p := 1 - s) (Or.inl hat)
    have ht2 : HasDerivAt (fun t ↦ t / 2) (1 / 2) t := by simpa using (hasDerivAt_id t).div_const 2
    refine ((ht2.mul ((hasDerivAt_const t (a ^ (-s))).add hd1)).sub
      (((hasDerivAt_const t (a ^ (1 - s))).sub hd2).div_const (s - 1))).congr_deriv ?_
    dsimp only [J', K]
    simp only [Pi.add_apply]
    rw [show 1 - s - 1 = -s by ring]; field_simp [hs1]; ring
  dsimp only [J] at hJ; linarith

private lemma re_riemannZeta_upper_bound {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re ≤ 1 + (2 : ℝ) ^ (-s) + (5 / 2 : ℝ) ^ (1 - s) / (s - 1) := by
  have hsum := summable_one_add_rpow_neg hs
  rw [re_riemannZeta_eq_tsum hs, ← hsum.sum_add_tsum_nat_add 2]
  have hsum2 : ∑ i ∈ Finset.range 2, ((i : ℝ) + 1) ^ (-s) = 1 + (2 : ℝ) ^ (-s) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  rw [hsum2, add_le_add_iff_left]
  have htail : Summable fun i : ℕ ↦ (((i + 2 : ℕ) : ℝ) + 1) ^ (-s) :=
    (summable_nat_add_iff 2).mpr hsum
  refine htail.tsum_le_of_sum_range_le fun N ↦ ?_
  have htel : ∑ i ∈ Finset.range N,
        ((((i : ℝ) + 5 / 2) ^ (1 - s) - (((i + 1 : ℕ) : ℝ) + 5 / 2) ^ (1 - s)) / (s - 1)) =
      ((5 / 2 : ℝ) ^ (1 - s) - ((N : ℝ) + 5 / 2) ^ (1 - s)) / (s - 1) := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hle : ∑ i ∈ Finset.range N, (((i + 2 : ℕ) : ℝ) + 1) ^ (-s) ≤
      ∑ i ∈ Finset.range N,
        ((((i : ℝ) + 5 / 2) ^ (1 - s) - (((i + 1 : ℕ) : ℝ) + 5 / 2) ^ (1 - s)) / (s - 1)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : (((i + 2 : ℕ) : ℝ) + 1) = (i : ℝ) + 3 := by push_cast; ring
    have hm := midpoint_rpow_le hs (a := (i : ℝ) + 3) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    have h1 : (i : ℝ) + 3 - 1 / 2 = (i : ℝ) + 5 / 2 := by ring
    have h2 : (i : ℝ) + 3 + 1 / 2 = ((i + 1 : ℕ) : ℝ) + 5 / 2 := by push_cast; ring
    rwa [hi, ← h1, ← h2]
  rw [htel] at hle
  have hpos : 0 ≤ ((N : ℝ) + 5 / 2) ^ (1 - s) / (s - 1) :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
  linarith [hle, sub_div ((5 / 2 : ℝ) ^ (1 - s)) (((N : ℝ) + 5 / 2) ^ (1 - s)) (s - 1)]

private lemma re_riemannZeta_lower_bound {s : ℝ} (hs : 1 < s) :
    1 + (1 / 2) * (2 : ℝ) ^ (-s) + (2 : ℝ) ^ (1 - s) / (s - 1) ≤ (riemannZeta (s : ℂ)).re := by
  have hsum := summable_one_add_rpow_neg hs
  suffices h : (2 : ℝ) ^ (1 - s) / (s - 1) ≤
      (∑' k : ℕ, ((k : ℝ) + 1) ^ (-s)) - 1 - (1 / 2) * (2 : ℝ) ^ (-s) by
    rw [re_riemannZeta_eq_tsum hs]; linarith
  have htend : Tendsto (fun N : ℕ ↦ ((2 : ℝ) ^ (1 - s) - ((N : ℝ) + 2) ^ (1 - s)) / (s - 1))
      atTop (𝓝 ((2 : ℝ) ^ (1 - s) / (s - 1))) := by
    have h0 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2) ^ (1 - s)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (show 0 < s - 1 by linarith)).comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).congr
        fun n ↦ by simp [neg_sub]
    simpa using (tendsto_const_nhds.sub h0).div_const (s - 1)
  refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  have htel : ((2 : ℝ) ^ (1 - s) - ((N : ℝ) + 2) ^ (1 - s)) / (s - 1) =
      ∑ i ∈ Finset.range N,
        ((((i : ℝ) + 2) ^ (1 - s) - (((i + 1 : ℕ) : ℝ) + 2) ^ (1 - s)) / (s - 1)) := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring
  have htrap : ∑ i ∈ Finset.range N,
        ((((i : ℝ) + 2) ^ (1 - s) - (((i + 1 : ℕ) : ℝ) + 2) ^ (1 - s)) / (s - 1)) ≤
      ∑ i ∈ Finset.range N,
        (1 / 2) * (((i : ℝ) + 2) ^ (-s) + (((i + 1 : ℕ) : ℝ) + 2) ^ (-s)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : (((i + 1 : ℕ) : ℝ) + 2) = (i : ℝ) + 2 + 1 := by push_cast; ring
    rw [hi]
    exact trapezoid_rpow_ge hs (a := (i : ℝ) + 2) (by positivity)
  have hfin_eq :
      (1 : ℝ) + (1 / 2) * (2 : ℝ) ^ (-s) +
        ∑ i ∈ Finset.range N,
          (1 / 2) * (((i : ℝ) + 2) ^ (-s) + (((i + 1 : ℕ) : ℝ) + 2) ^ (-s)) =
        (∑ k ∈ Finset.range (N + 2), ((k : ℝ) + 1) ^ (-s)) -
          (1 / 2) * ((N : ℝ) + 2) ^ (-s) := by
    clear htel htrap
    induction N with
    | zero =>
      rw [Finset.sum_range_zero, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num; ring
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (n + 2)]
      have heq1 : (((n + 1 : ℕ) : ℝ) + 2) = (n : ℝ) + 3 := by push_cast; ring
      have heq2 : (((n + 2 : ℕ) : ℝ) + 1) = (n : ℝ) + 3 := by push_cast; ring
      rw [heq1, heq2] at *
      linarith
  have hpart : ∑ k ∈ Finset.range (N + 2), ((k : ℝ) + 1) ^ (-s) ≤
      ∑' k : ℕ, ((k : ℝ) + 1) ^ (-s) :=
    hsum.sum_le_tsum (Finset.range (N + 2)) fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hrem_nn : 0 ≤ (1 / 2) * ((N : ℝ) + 2) ^ (-s) := by positivity
  linarith

private lemma rpow_inv_nat_lt {x b : ℝ} {n : ℕ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hn : 0 < n)
    (h : x < b ^ n) : x ^ ((n : ℝ)⁻¹) < b := by
  by_contra! hle
  have hpow : b ^ n ≤ (x ^ ((n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ hb hle n
  rw [← Real.rpow_natCast (x ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul hx,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one] at hpow
  linarith

private lemma lt_rpow_inv_nat {a x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 0 < n)
    (h : a ^ n < x) : a < x ^ ((n : ℝ)⁻¹) := by
  by_contra! hle
  have hpow : (x ^ ((n : ℝ)⁻¹)) ^ n ≤ a ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hx _) hle n
  rw [← Real.rpow_natCast (x ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul hx,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one] at hpow
  linarith

private lemma jacobiThetaConst_five_fourths_lt_four_thirds {m : ℕ} (hm : 0 < m) :
    jacobiThetaConst m (5 / 4) < jacobiThetaConst m (4 / 3) := by
  have h2_14_lo : (59 / 50 : ℝ) < (2 : ℝ) ^ ((4 : ℝ)⁻¹) :=
    lt_rpow_inv_nat zero_le_two (by decide) (by norm_num)
  have h2_14_hi : (2 : ℝ) ^ ((4 : ℝ)⁻¹) < 119 / 100 :=
    rpow_inv_nat_lt zero_le_two (by norm_num) (by decide) (by norm_num)
  have h25_14_hi : (2 / 5 : ℝ) ^ ((4 : ℝ)⁻¹) < 4 / 5 :=
    rpow_inv_nat_lt (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h2_13_lo : (5 / 4 : ℝ) < (2 : ℝ) ^ ((3 : ℝ)⁻¹) :=
    lt_rpow_inv_nat zero_le_two (by decide) (by norm_num)
  have h2_13_hi : (2 : ℝ) ^ ((3 : ℝ)⁻¹) < 63 / 50 :=
    rpow_inv_nat_lt zero_le_two (by norm_num) (by decide) (by norm_num)
  have h6_112_lo : (29 / 25 : ℝ) < (6 : ℝ) ^ ((12 : ℝ)⁻¹) :=
    lt_rpow_inv_nat (by norm_num) (by decide) (by norm_num)
  have h2_m54 : (2 : ℝ) ^ (-(5 / 4 : ℝ)) < (1 / 2) * (50 / 59) := by
    have heq : (2 : ℝ) ^ (-(5 / 4 : ℝ)) = (1 / 2) * ((2 : ℝ) ^ ((4 : ℝ)⁻¹))⁻¹ := by
      rw [← Real.rpow_neg zero_le_two, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_add zero_lt_two]
      congr 1; norm_num
    rw [heq]
    have hinv : ((2 : ℝ) ^ ((4 : ℝ)⁻¹))⁻¹ < (59 / 50 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) h2_14_lo
    linarith [show (59 / 50 : ℝ)⁻¹ = 50 / 59 by norm_num]
  have h52_m14 : (5 / 2 : ℝ) ^ (1 - (5 / 4 : ℝ)) < 4 / 5 := by
    have heq : (5 / 2 : ℝ) ^ (1 - (5 / 4 : ℝ)) = (2 / 5 : ℝ) ^ ((4 : ℝ)⁻¹) := by
      rw [show 1 - (5 / 4 : ℝ) = -(4 : ℝ)⁻¹ by norm_num, Real.rpow_neg (by norm_num),
        ← Real.inv_rpow (by norm_num), show (5 / 2 : ℝ)⁻¹ = 2 / 5 by norm_num]
    rwa [heq]
  have h2_54 : (2 : ℝ) ^ (5 / 4 : ℝ) < 2 * (119 / 100) := by
    have heq : (2 : ℝ) ^ (5 / 4 : ℝ) = 2 * (2 : ℝ) ^ ((4 : ℝ)⁻¹) := by
      conv_lhs => rw [show (5 / 4 : ℝ) = 1 + (4 : ℝ)⁻¹ by norm_num,
        Real.rpow_add zero_lt_two, Real.rpow_one]
    linarith
  have hzeta_54 : (riemannZeta ((5 / 4 : ℝ) : ℂ)).re ≤ 1 + (1 / 2) * (50 / 59) + 4 * (4 / 5) := by
    have hub := re_riemannZeta_upper_bound (s := 5 / 4) (by norm_num)
    have hdiv : (5 / 2 : ℝ) ^ (1 - (5 / 4 : ℝ)) / ((5 / 4 : ℝ) - 1) =
        4 * (5 / 2 : ℝ) ^ (1 - (5 / 4 : ℝ)) := by ring
    linarith
  have h2_m13 : (50 / 63 : ℝ) < (2 : ℝ) ^ (-(3 : ℝ)⁻¹) := by
    rw [Real.rpow_neg zero_le_two]
    have hinv : (63 / 50 : ℝ)⁻¹ < ((2 : ℝ) ^ ((3 : ℝ)⁻¹))⁻¹ :=
      inv_strictAnti₀ (by positivity) h2_13_hi
    linarith [show (63 / 50 : ℝ)⁻¹ = 50 / 63 by norm_num]
  have h2_m43 : (1 / 2 : ℝ) * (50 / 63) < (2 : ℝ) ^ (-(4 / 3 : ℝ)) := by
    have heq : (2 : ℝ) ^ (-(4 / 3 : ℝ)) = (1 / 2) * (2 : ℝ) ^ (-(3 : ℝ)⁻¹) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]
      congr 1; norm_num
    linarith
  have h2_43 : 2 * (5 / 4 : ℝ) < (2 : ℝ) ^ (4 / 3 : ℝ) := by
    have heq : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * (2 : ℝ) ^ ((3 : ℝ)⁻¹) := by
      conv_lhs => rw [show (4 / 3 : ℝ) = 1 + (3 : ℝ)⁻¹ by norm_num,
        Real.rpow_add zero_lt_two, Real.rpow_one]
    linarith
  have hzeta_43 : 1 + (13 / 4) * (50 / 63 : ℝ) ≤ (riemannZeta ((4 / 3 : ℝ) : ℂ)).re := by
    have hlb := re_riemannZeta_lower_bound (s := 4 / 3) (by norm_num)
    have hdiv : (2 : ℝ) ^ (1 - (4 / 3 : ℝ)) / ((4 / 3 : ℝ) - 1) =
        3 * (2 : ℝ) ^ (-(3 : ℝ)⁻¹) := by
      rw [show 1 - (4 / 3 : ℝ) = -(3 : ℝ)⁻¹ by norm_num]; ring
    linarith
  have hbase : (6 : ℝ) ^ (5 / 4 : ℝ) *
      (2 + 2 * (riemannZeta ((5 / 4 : ℝ) : ℂ)).re * ((2 : ℝ) ^ (5 / 4 : ℝ) - 1)) <
      (6 : ℝ) ^ (4 / 3 : ℝ) *
        (2 + 2 * (riemannZeta ((4 / 3 : ℝ) : ℂ)).re * ((2 : ℝ) ^ (4 / 3 : ℝ) - 1)) := by
    have h6eq : (6 : ℝ) ^ (4 / 3 : ℝ) = (6 : ℝ) ^ (5 / 4 : ℝ) * (6 : ℝ) ^ ((12 : ℝ)⁻¹) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; norm_num
    have h6pos : (0 : ℝ) < (6 : ℝ) ^ (5 / 4 : ℝ) := by positivity
    rw [h6eq, mul_assoc ((6 : ℝ) ^ (5 / 4 : ℝ))]
    refine mul_lt_mul_of_pos_left ?_ h6pos
    have hz54_nn : 0 ≤ (riemannZeta ((5 / 4 : ℝ) : ℂ)).re :=
      (riemannZeta_re_pos (η := 5 / 4) (by norm_num)).le
    have h254_nn : 0 ≤ (2 : ℝ) ^ (5 / 4 : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (5 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      linarith
    have hlhs : 2 + 2 * (riemannZeta ((5 / 4 : ℝ) : ℂ)).re * ((2 : ℝ) ^ (5 / 4 : ℝ) - 1) ≤
        2 + 2 * (1 + (1 / 2) * (50 / 59) + 4 * (4 / 5)) * (2 * (119 / 100) - 1) := by
      nlinarith
    have hrhs1 : 2 + 2 * (1 + (13 / 4) * (50 / 63 : ℝ)) * (2 * (5 / 4) - 1) ≤
        2 + 2 * (riemannZeta ((4 / 3 : ℝ) : ℂ)).re * ((2 : ℝ) ^ (4 / 3 : ℝ) - 1) := by
      nlinarith
    have hrhs2 : (29 / 25 : ℝ) * (2 + 2 * (1 + (13 / 4) * (50 / 63 : ℝ)) * (2 * (5 / 4) - 1)) <
        (6 : ℝ) ^ ((12 : ℝ)⁻¹) *
          (2 + 2 * (riemannZeta ((4 / 3 : ℝ) : ℂ)).re * ((2 : ℝ) ^ (4 / 3 : ℝ) - 1)) := by
      nlinarith
    have hnum : 2 + 2 * (1 + (1 / 2) * (50 / 59 : ℝ) + 4 * (4 / 5)) * (2 * (119 / 100) - 1) <
        (29 / 25) * (2 + 2 * (1 + (13 / 4) * (50 / 63)) * (2 * (5 / 4) - 1)) := by norm_num
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  rw [jacobiThetaConst_def, jacobiThetaConst_def,
    mul_assoc ((2 : ℝ) ^ (-(1 / 4 : ℝ))), mul_assoc ((2 : ℝ) ^ (-(1 / 4 : ℝ)))]
  refine mul_lt_mul_of_pos_left ?_ h2pos
  have hm1 : (0 : ℝ) ≤ 2 * ((m : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h6_lt : (6 : ℝ) ^ (5 / 4 : ℝ) ≤ (6 : ℝ) ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hextra : (6 : ℝ) ^ (5 / 4 : ℝ) * (2 * ((m : ℝ) - 1)) ≤
      (6 : ℝ) ^ (4 / 3 : ℝ) * (2 * ((m : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_right h6_lt hm1
  linarith

/-- For every `m ≥ 1`, `jacobiThetaConst m` attains its infimum `jacobiThetaMinConst m` at an
interior point `η ∈ (1, 4/3)`. -/
theorem jacobiThetaMinConst_attained {m : ℕ} (hm : 0 < m) :
    ∃ η ∈ Set.Ioo (1 : ℝ) (4 / 3), jacobiThetaConst m η = jacobiThetaMinConst m := by
  set M₀ : ℝ := max 1 (jacobiThetaConst m (5 / 4))
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  set δ : ℝ := min (5 / 4) (1 + 1 / M₀)
  have hδ_gt1 : 1 < δ := by
    simp only [δ, lt_min_iff]
    exact ⟨by norm_num, lt_add_of_pos_right 1 (by positivity)⟩
  have hδ_le : δ ≤ 5 / 4 := min_le_left _ _
  have hδ_lt43 : δ < 4 / 3 := lt_of_le_of_lt hδ_le (by norm_num)
  have hnear1 : ∀ η ∈ Set.Ioo 1 δ, jacobiThetaConst m (5 / 4) < jacobiThetaConst m η := by
    intro η hη
    have hη1_pos : 0 < η - 1 := sub_pos.mpr hη.1
    have hη_lt_inv : η - 1 < 1 / M₀ := by
      have : η < 1 + 1 / M₀ := lt_of_lt_of_le hη.2 (min_le_right _ _)
      linarith
    have hM₀_lt : M₀ < 1 / (η - 1) := by
      rwa [lt_div_iff₀ hη1_pos, mul_comm, ← lt_div_iff₀ hM₀_pos]
    have hη_lt2 : η < 2 := lt_trans hη.2 (lt_trans hδ_lt43 (by norm_num))
    have h2_1mη : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 - η) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hzeta_lo : (1 / 2 : ℝ) / (η - 1) ≤ (riemannZeta (η : ℂ)).re := by
      have hlb := re_riemannZeta_lower_bound hη.1
      have hdiv : (1 / 2 : ℝ) / (η - 1) ≤ (2 : ℝ) ^ (1 - η) / (η - 1) :=
        div_le_div_of_nonneg_right h2_1mη hη1_pos.le
      have h2mη_nn : 0 ≤ (1 / 2) * (2 : ℝ) ^ (-η) := by positivity
      linarith
    have h2η_sub1 : 1 ≤ (2 : ℝ) ^ η - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ η := by
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hη.1.le
      linarith
    have h6η : (6 : ℝ) ≤ (6 : ℝ) ^ η := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) hη.1.le
    have h2_m14 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have hprod_ge : 1 / (η - 1) ≤ 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1) := by
      have h1 : 1 / (η - 1) ≤ 2 * (riemannZeta (η : ℂ)).re := by
        calc 1 / (η - 1) = 2 * ((1 / 2 : ℝ) / (η - 1)) := by ring
          _ ≤ 2 * (riemannZeta (η : ℂ)).re := mul_le_mul_of_nonneg_left hzeta_lo zero_le_two
      nlinarith [riemannZeta_re_pos hη.1]
    have hconst_ge : 3 * (1 / (η - 1)) ≤ jacobiThetaConst m η := by
      rw [jacobiThetaConst_def]
      have hpre : (3 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (6 : ℝ) ^ η := by nlinarith
      have hpar : 1 / (η - 1) ≤
          2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1) := by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [div_pos one_pos hη1_pos]
    have hc54_le : jacobiThetaConst m (5 / 4) ≤ M₀ := le_max_right _ _
    linarith [div_pos one_pos hη1_pos]
  have hcomp : IsCompact (Set.Icc δ (4 / 3)) := isCompact_Icc
  have hne : (Set.Icc δ (4 / 3)).Nonempty := ⟨δ, left_mem_Icc.mpr hδ_lt43.le⟩
  have hcont : ContinuousOn (jacobiThetaConst m) (Set.Icc δ (4 / 3)) :=
    (continuousOn_jacobiThetaConst m).mono fun t ht ↦ lt_of_lt_of_le hδ_gt1 ht.1
  obtain ⟨η₀, hη₀_mem, hη₀_min⟩ := hcomp.exists_isMinOn hne hcont
  have h54_mem : (5 / 4 : ℝ) ∈ Set.Icc δ (4 / 3) := ⟨hδ_le, by norm_num⟩
  have hle_54 : jacobiThetaConst m η₀ ≤ jacobiThetaConst m (5 / 4) := hη₀_min h54_mem
  have h54_lt_43 := jacobiThetaConst_five_fourths_lt_four_thirds hm
  have hη₀_ne_43 : η₀ ≠ 4 / 3 := by
    rintro rfl
    linarith
  have hη₀_ioo : η₀ ∈ Set.Ioo (1 : ℝ) (4 / 3) :=
    ⟨lt_of_lt_of_le hδ_gt1 hη₀_mem.1, lt_of_le_of_ne hη₀_mem.2 hη₀_ne_43⟩
  refine ⟨η₀, hη₀_ioo, le_antisymm ?_ (jacobiThetaMinConst_le hη₀_ioo)⟩
  rw [jacobiThetaMinConst_def]
  refine le_csInf ⟨jacobiThetaConst m η₀, η₀, hη₀_ioo, rfl⟩ ?_
  rintro _ ⟨η, hη, rfl⟩
  rcases lt_or_ge η δ with hlt | hge
  · exact le_trans hle_54 (hnear1 η ⟨hη.1, hlt⟩).le
  · exact hη₀_min ⟨hge, hη.2.le⟩

/-- Positivity `0 < jacobiThetaMinConst m` for every `m ≥ 1`. -/
theorem jacobiThetaMinConst_pos {m : ℕ} (hm : 0 < m) :
    0 < jacobiThetaMinConst m := by
  obtain ⟨η, hη, hmin⟩ := jacobiThetaMinConst_attained hm
  rw [← hmin]
  exact jacobiThetaConst_pos_of_gt_one m hη.1

end Papers.arxiv_2306_11119
