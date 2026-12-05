module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, I. A. Limar, "Asymptotic
   analysis in multivariate worst case approximation with Gaussian kernels", arXiv:2306.14239
   (v1), https://arxiv.org/abs/2306.14239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Papers.arxiv_2306_14239.Constants
public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Gaussian RKHS Kernel, Mercer Eigen-Expansion, and Hermite Basis

This module formalizes the univariate and multivariate Gaussian reproducing kernel `gaussKernel`,
its spectral eigenvalues (`gaussEigenval1D`, `gaussEigenval`), eigenfunctions (`gaussEigenfun1D`,
`gaussEigenfun`), the Mehler–Mercer bilinear expansions, positive semidefiniteness of kernel Gram
matrices, the probability Gaussian measure `gaussianMeasure d` and space `GaussianL2 d`, and the
complete Hermite-type `HilbertBasis` `gaussL2Basis d γ` on `GaussianL2 d`.

## Main declarations

- `Papers.«arxiv-2306.14239».scaleParam`: the spectral scaling factor `(1 + 4 * γ ^ 2) ^ (1 / 4)`.
- `Papers.«arxiv-2306.14239».physHermite`: the physicists' Hermite polynomial `H_n(x)`.
- `Papers.«arxiv-2306.14239».gaussEigenval1D`, `Papers.«arxiv-2306.14239».gaussEigenfun1D`:
  univariate eigenvalues and eigenfunctions of the Gaussian integral operator.
- `Papers.«arxiv-2306.14239».gaussEigenval`, `Papers.«arxiv-2306.14239».gaussEigenfun`: `d`-variate
  tensor eigenvalues and eigenfunctions indexed by `Fin d → ℕ`.
- `Papers.«arxiv-2306.14239».gaussKernel1D`, `Papers.«arxiv-2306.14239».gaussKernel`: univariate
  and `d`-variate Gaussian kernels `exp (-γ² ‖t - s‖²)`.
- `Papers.«arxiv-2306.14239».hasSum_gaussEigenfun1D_mul`,
  `Papers.«arxiv-2306.14239».hasSum_gaussEigenfun_mul`: Mehler–Mercer bilinear expansions.
- `Papers.«arxiv-2306.14239».posSemidef_gaussKernel1D`,
  `Papers.«arxiv-2306.14239».posSemidef_gaussKernel`: positive semidefiniteness of finite kernel
  Gram matrices.
- `Papers.«arxiv-2306.14239».gaussianWeight1D`, `Papers.«arxiv-2306.14239».gaussianWeight`,
  `Papers.«arxiv-2306.14239».gaussianMeasure1D`, `Papers.«arxiv-2306.14239».gaussianMeasure`,
  `Papers.«arxiv-2306.14239».GaussianL2`: the weighted Gaussian `L²` probability measure and space.
- `Papers.«arxiv-2306.14239».gaussL2Basis1D`, `Papers.«arxiv-2306.14239».gaussL2Basis`: complete
  Hermite `HilbertBasis` on `Lp ℝ 2 gaussianMeasure1D` and `GaussianL2 d`.

## Source correspondence

- `main.tex` (`arXiv:2306.14239v1`):
  - Section 1 (`\label{kernel-eqnarray}`, line 110): `gaussKernel1D`, `gaussKernel`.
  - Section 1 (lines 116–120): `gaussianWeight1D`, `gaussianWeight`, `gaussianMeasure1D`,
    `gaussianMeasure`, `GaussianL2`.
  - Section 1 (`\label{onedim-eigenvalue-eqnarray}`, lines 162–173): `gaussEigenval1D`,
    `gaussEigenfun1D`, `scaleParam`, `physHermite`.
  - Section 1 (lines 174–183): `gaussEigenval`, `gaussEigenfun`, `hasSum_gaussEigenval1D`,
    `hasSum_gaussEigenval`.
-/

public section

namespace Papers.arxiv_2306_14239

open MeasureTheory Filter

open scoped ENNReal NNReal

/-! ## Spectral scaling parameter and algebraic identities -/

/-- The spectral scaling parameter `(1 + 4 * γ ^ 2) ^ (1 / 4)` appearing in the univariate
Gaussian kernel eigenfunctions. -/
noncomputable def scaleParam (γ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (1 + 4 * γ ^ 2))

/-- Defining equation for `scaleParam`. -/
lemma scaleParam_def (γ : ℝ) :
    scaleParam γ = Real.sqrt (Real.sqrt (1 + 4 * γ ^ 2)) :=
  scaleParam.eq_1 γ

/-- For every `γ : ℝ`, `0 < scaleParam γ`. -/
theorem scaleParam_pos (γ : ℝ) : 0 < scaleParam γ := by
  rw [scaleParam_def]
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- The square of `scaleParam γ` is `√(1 + 4 * γ ^ 2)`. -/
theorem scaleParam_sq (γ : ℝ) : scaleParam γ ^ 2 = Real.sqrt (1 + 4 * γ ^ 2) := by
  rw [scaleParam_def, Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- The fourth power of `scaleParam γ` is `1 + 4 * γ ^ 2`. -/
theorem scaleParam_pow_four (γ : ℝ) : scaleParam γ ^ 4 = 1 + 4 * γ ^ 2 := by
  calc
    scaleParam γ ^ 4 = (scaleParam γ ^ 2) ^ 2 := by ring
    _ = Real.sqrt (1 + 4 * γ ^ 2) ^ 2 := by rw [scaleParam_sq]
    _ = 1 + 4 * γ ^ 2 := Real.sq_sqrt (by positivity)

/-- Cayley-type identity `(1 + omega γ) / (1 - omega γ) = scaleParam γ ^ 2`. -/
theorem one_add_omega_div_one_sub_omega (γ : ℝ) :
    (1 + omega γ) / (1 - omega γ) = scaleParam γ ^ 2 := by
  set R : ℝ := Real.sqrt (1 + 4 * γ ^ 2) with hR_def
  have hR2 : R ^ 2 = 1 + 4 * γ ^ 2 := Real.sq_sqrt (by positivity)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 1 + 2 * γ ^ 2 + R := by positivity
  rw [scaleParam_sq, omega_def, ← hR_def]
  have hsub : 1 + 2 * γ ^ 2 + R - 2 * γ ^ 2 ≠ 0 := by linarith
  field_simp [hden.ne', hsub]
  ring_nf
  rw [hR2]
  ring

/-- Identity `omega γ / (1 - omega γ) ^ 2 = γ ^ 2` relating `omega` to the kernel scale. -/
theorem omega_div_one_sub_omega_sq (γ : ℝ) : omega γ / (1 - omega γ) ^ 2 = γ ^ 2 := by
  set R : ℝ := Real.sqrt (1 + 4 * γ ^ 2) with hR_def
  have hR2 : R ^ 2 = 1 + 4 * γ ^ 2 := Real.sq_sqrt (by positivity)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 1 + 2 * γ ^ 2 + R := by positivity
  have hsub : 1 + 2 * γ ^ 2 + R - 2 * γ ^ 2 ≠ 0 := by linarith
  rw [omega_def, ← hR_def]
  field_simp [hden.ne', hsub]
  ring_nf
  rw [hR2]
  ring

/-- Identity `2 * γ ^ 2 / (1 + √(1 + 4 * γ ^ 2)) = (scaleParam γ ^ 2 - 1) / 2`. -/
theorem two_mul_sq_div_one_add_sqrt (γ : ℝ) :
    2 * γ ^ 2 / (1 + Real.sqrt (1 + 4 * γ ^ 2)) = (scaleParam γ ^ 2 - 1) / 2 := by
  set R : ℝ := Real.sqrt (1 + 4 * γ ^ 2) with hR_def
  have hR2 : R ^ 2 = 1 + 4 * γ ^ 2 := Real.sq_sqrt (by positivity)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  rw [scaleParam_sq, ← hR_def, div_eq_div_iff (by positivity) two_ne_zero]
  ring_nf
  rw [hR2]
  ring

/-! ## Physicists' Hermite polynomials -/

/-- The physicists' Hermite polynomial `H_n(x) = (-1)^n exp(x^2) d^n/dx^n exp(-x^2)`, scaled from
the probabilists' Hermite polynomial `Polynomial.hermite n`. -/
noncomputable def physHermite (n : ℕ) : Polynomial ℝ :=
  Polynomial.C (Real.sqrt 2 ^ n) *
    ((TauCeti.hermiteℝ n).comp (Polynomial.C (Real.sqrt 2) * Polynomial.X))

/-- Defining equation for `physHermite`. -/
lemma physHermite_def (n : ℕ) :
    physHermite n =
      Polynomial.C (Real.sqrt 2 ^ n) *
        ((TauCeti.hermiteℝ n).comp (Polynomial.C (Real.sqrt 2) * Polynomial.X)) :=
  physHermite.eq_1 n

/-- Pointwise evaluation of `physHermite n` in terms of `Polynomial.hermite n`. -/
theorem physHermite_eval_eq (n : ℕ) (x : ℝ) :
    (physHermite n).eval x =
      Real.sqrt 2 ^ n * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) := by
  rw [physHermite_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, TauCeti.eval_hermiteℝ, mul_comm x]

private lemma iterate_deriv_gaussian_sq (n : ℕ) :
    ∀ x : ℝ, deriv^[n] (fun y : ℝ ↦ Real.exp (-(y ^ 2))) x =
      Real.sqrt 2 ^ n * deriv^[n] (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2))) (x * Real.sqrt 2) := by
  induction n with
  | zero =>
    intro x
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  | succ n ih =>
    intro x
    have hf_eq : deriv^[n] (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2))) = fun z : ℝ ↦
        (-1 : ℝ) ^ n * Polynomial.aeval z (Polynomial.hermite n) * Real.exp (-(z ^ 2 / 2)) :=
      funext (Polynomial.deriv_gaussian_eq_hermite_mul_gaussian n)
    have hf_diff : DifferentiableAt ℝ (deriv^[n] (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2))))
        (x * Real.sqrt 2) := by
      rw [hf_eq]
      exact ((differentiableAt_const _).mul
        (Polynomial.differentiable_aeval _).differentiableAt).mul
        ((differentiableAt_id.pow 2 |>.div_const 2 |>.neg).exp)
    have hlin : HasDerivAt (fun y : ℝ ↦ y * Real.sqrt 2) (Real.sqrt 2) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.sqrt 2)
    have hcomp : HasDerivAt (fun y : ℝ ↦
          Real.sqrt 2 ^ n * deriv^[n] (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2))) (y * Real.sqrt 2))
        (Real.sqrt 2 ^ n *
          (deriv (deriv^[n] (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2)))) (x * Real.sqrt 2) *
            Real.sqrt 2)) x :=
      (hf_diff.hasDerivAt.comp x hlin).const_mul _
    rw [Function.iterate_succ_apply', funext ih, hcomp.deriv, Function.iterate_succ_apply']
    ring

/-- Rodrigues formula for the physicists' Hermite polynomial `physHermite n`:
`H_n(x) = (-1)^n exp(x^2) d^n/dx^n exp(-x^2)`. -/
theorem physHermite_eval_eq_deriv_gaussian (n : ℕ) (x : ℝ) :
    (physHermite n).eval x =
      (-1 : ℝ) ^ n * Real.exp (x ^ 2) * (deriv^[n] (fun y : ℝ ↦ Real.exp (-(y ^ 2))) x) := by
  rw [physHermite_eval_eq, iterate_deriv_gaussian_sq,
    Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  have hexp : Real.exp (x ^ 2) * Real.exp (-((x * Real.sqrt 2) ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    convert Real.exp_zero using 2
    ring
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    simp
  calc
    Real.sqrt 2 ^ n * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            (Real.exp (x ^ 2) * Real.exp (-((x * Real.sqrt 2) ^ 2 / 2))) *
            (Real.sqrt 2 ^ n * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n)) := by
          rw [hsign, hexp, one_mul, one_mul]
    _ = (-1 : ℝ) ^ n * Real.exp (x ^ 2) *
          (Real.sqrt 2 ^ n *
            ((-1 : ℝ) ^ n * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) *
              Real.exp (-((x * Real.sqrt 2) ^ 2 / 2)))) := by
          ring

/-! ## Univariate and multivariate eigenvalues and eigenfunctions -/

/-- The `k`-th (0-based) eigenvalue `(1 - ω) * ω ^ k` of the 1D Gaussian kernel integral
operator. -/
noncomputable def gaussEigenval1D (γ : ℝ) (k : ℕ) : ℝ :=
  (1 - omega γ) * omega γ ^ k

/-- Defining equation for `gaussEigenval1D`. -/
lemma gaussEigenval1D_def (γ : ℝ) (k : ℕ) :
    gaussEigenval1D γ k = (1 - omega γ) * omega γ ^ k :=
  gaussEigenval1D.eq_1 γ k

/-- For `γ > 0`, every univariate eigenvalue `gaussEigenval1D γ k` is strictly positive. -/
theorem gaussEigenval1D_pos {γ : ℝ} (hγ : 0 < γ) (k : ℕ) : 0 < gaussEigenval1D γ k := by
  rw [gaussEigenval1D_def]
  exact mul_pos (one_sub_omega_pos γ) (pow_pos (omega_pos hγ) k)

/-- For every real `γ`, `gaussEigenval1D γ k` is nonnegative. -/
theorem gaussEigenval1D_nonneg (γ : ℝ) (k : ℕ) : 0 ≤ gaussEigenval1D γ k := by
  rw [gaussEigenval1D_def]
  have hω : 0 ≤ omega γ := by
    rw [omega_def]
    positivity
  exact mul_nonneg (one_sub_omega_pos γ).le (pow_nonneg hω k)

/-- For `γ > 0`, every univariate eigenvalue `gaussEigenval1D γ k` is strictly less than `1`. -/
theorem gaussEigenval1D_lt_one {γ : ℝ} (hγ : 0 < γ) (k : ℕ) : gaussEigenval1D γ k < 1 := by
  rw [gaussEigenval1D_def]
  calc
    (1 - omega γ) * omega γ ^ k ≤ (1 - omega γ) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (omega_pos hγ).le (omega_lt_one γ).le)
        (one_sub_omega_pos γ).le
    _ < 1 := by linarith [omega_pos hγ]

/-- For `γ > 0`, `gaussEigenval1D γ k ∈ Set.Ioo 0 1`. -/
theorem gaussEigenval1D_mem_Ioo {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    gaussEigenval1D γ k ∈ Set.Ioo 0 1 :=
  ⟨gaussEigenval1D_pos hγ k, gaussEigenval1D_lt_one hγ k⟩

/-- The univariate eigenvalues `gaussEigenval1D γ` are non-increasing in `k`. -/
theorem gaussEigenval1D_antitone (γ : ℝ) : Antitone (gaussEigenval1D γ) := by
  intro m n hmn
  rw [gaussEigenval1D_def, gaussEigenval1D_def]
  have hω0 : 0 ≤ omega γ := by
    rw [omega_def]
    positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hω0 (omega_lt_one γ).le hmn)
    (one_sub_omega_pos γ).le

/-- For `γ > 0`, the univariate eigenvalues sum to `1`. -/
theorem hasSum_gaussEigenval1D {γ : ℝ} (hγ : 0 < γ) : HasSum (gaussEigenval1D γ) 1 := by
  have hgeom : HasSum (fun k : ℕ ↦ omega γ ^ k) (1 - omega γ)⁻¹ :=
    hasSum_geometric_of_lt_one (omega_pos hγ).le (omega_lt_one γ)
  have hmul := hgeom.mul_left (1 - omega γ)
  rw [mul_inv_cancel₀ (one_sub_omega_pos γ).ne'] at hmul
  exact hmul.congr_fun fun k ↦ (gaussEigenval1D_def γ k).symm

/-- The `k`-th (0-based) orthonormal eigenfunction of the 1D Gaussian kernel integral operator. -/
noncomputable def gaussEigenfun1D (γ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (scaleParam γ / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
    Real.exp (-(2 * γ ^ 2 * t ^ 2 / (1 + Real.sqrt (1 + 4 * γ ^ 2)))) *
    (physHermite k).eval (scaleParam γ * t)

/-- Defining equation for `gaussEigenfun1D`. -/
lemma gaussEigenfun1D_def (γ : ℝ) (k : ℕ) (t : ℝ) :
    gaussEigenfun1D γ k t =
      Real.sqrt (scaleParam γ / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
        Real.exp (-(2 * γ ^ 2 * t ^ 2 / (1 + Real.sqrt (1 + 4 * γ ^ 2)))) *
        (physHermite k).eval (scaleParam γ * t) :=
  gaussEigenfun1D.eq_1 γ k t

/-- Expresses `gaussEigenfun1D` in terms of `TauCeti.hermiteFunction`:
`gaussEigenfun1D γ k t = √(scaleParam γ) * √(√π) * exp (t^2 / 2) * ψ_k(scaleParam γ * t)`. -/
theorem gaussEigenfun1D_eq_hermiteFunction (γ : ℝ) (k : ℕ) (t : ℝ) :
    gaussEigenfun1D γ k t =
      Real.sqrt (scaleParam γ) * Real.sqrt (Real.sqrt Real.pi) * Real.exp (t ^ 2 / 2) *
        TauCeti.hermiteFunction k (scaleParam γ * t) := by
  set a : ℝ := scaleParam γ
  have ha : 0 < a := scaleParam_pos γ
  have h2pow : Real.sqrt ((2 : ℝ) ^ k) = Real.sqrt 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpre : Real.sqrt (a / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * Real.sqrt 2 ^ k =
      Real.sqrt a * Real.sqrt (Real.sqrt Real.pi) /
        Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) := by
    rw [Real.sqrt_div ha.le, Real.sqrt_mul h2k_pos.le, h2pow, Real.sqrt_mul hfac_pos.le]
    have h2ne : Real.sqrt 2 ^ k ≠ 0 := pow_ne_zero k (Real.sqrt_pos.mpr two_pos).ne'
    have hfacne : Real.sqrt (k.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfac_pos).ne'
    have hpine : Real.sqrt (Real.sqrt Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    field_simp [h2ne, hfacne, hpine]
  have hexp : Real.exp (-(2 * γ ^ 2 * t ^ 2 / (1 + Real.sqrt (1 + 4 * γ ^ 2)))) =
      Real.exp (t ^ 2 / 2) * Real.exp (-((a * t) ^ 2 / 2)) := by
    have hcoeff : 2 * γ ^ 2 * t ^ 2 / (1 + Real.sqrt (1 + 4 * γ ^ 2)) =
        (a ^ 2 - 1) / 2 * t ^ 2 := by
      rw [show 2 * γ ^ 2 * t ^ 2 / (1 + Real.sqrt (1 + 4 * γ ^ 2)) =
        (2 * γ ^ 2 / (1 + Real.sqrt (1 + 4 * γ ^ 2))) * t ^ 2 by ring,
        two_mul_sq_div_one_add_sqrt γ]
    rw [hcoeff, ← Real.exp_add]
    congr 1
    ring
  rw [gaussEigenfun1D_def, physHermite_eval_eq, TauCeti.hermiteFunction_def]
  calc
    Real.sqrt (a / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
        Real.exp (-(2 * γ ^ 2 * t ^ 2 / (1 + Real.sqrt (1 + 4 * γ ^ 2)))) *
        (Real.sqrt 2 ^ k * Polynomial.aeval (a * t * Real.sqrt 2) (Polynomial.hermite k))
        = (Real.sqrt (a / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * Real.sqrt 2 ^ k) *
            Real.exp (-(2 * γ ^ 2 * t ^ 2 / (1 + Real.sqrt (1 + 4 * γ ^ 2)))) *
            Polynomial.aeval (a * t * Real.sqrt 2) (Polynomial.hermite k) := by ring
    _ = (Real.sqrt a * Real.sqrt (Real.sqrt Real.pi) /
            Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi)) *
          (Real.exp (t ^ 2 / 2) * Real.exp (-((a * t) ^ 2 / 2))) *
          Polynomial.aeval (a * t * Real.sqrt 2) (Polynomial.hermite k) := by rw [hpre, hexp]
    _ = Real.sqrt a * Real.sqrt (Real.sqrt Real.pi) * Real.exp (t ^ 2 / 2) *
          (Polynomial.aeval (a * t * Real.sqrt 2) (Polynomial.hermite k) *
            Real.exp (-((a * t) ^ 2 / 2)) / Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi)) := by
          ring

/-- Every univariate eigenfunction `gaussEigenfun1D γ k` is continuous. -/
theorem continuous_gaussEigenfun1D (γ : ℝ) (k : ℕ) : Continuous (gaussEigenfun1D γ k) := by
  rw [show gaussEigenfun1D γ k = fun t : ℝ ↦
      Real.sqrt (scaleParam γ / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
        Real.exp (-(2 * γ ^ 2 * t ^ 2 / (1 + Real.sqrt (1 + 4 * γ ^ 2)))) *
        (physHermite k).eval (scaleParam γ * t) from funext (gaussEigenfun1D_def γ k)]
  exact (continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_id.pow 2)).div_const _).neg)).mul
    ((physHermite k).continuous.comp (continuous_const.mul continuous_id))

/-- The `k`-th eigenvalue `∏ j, gaussEigenval1D γ (k j)` of the `d`-variate Gaussian kernel
integral operator. -/
noncomputable def gaussEigenval (d : ℕ) (γ : ℝ) (k : Fin d → ℕ) : ℝ :=
  ∏ j, gaussEigenval1D γ (k j)

/-- Defining equation for `gaussEigenval`. -/
lemma gaussEigenval_def (d : ℕ) (γ : ℝ) (k : Fin d → ℕ) :
    gaussEigenval d γ k = ∏ j, gaussEigenval1D γ (k j) :=
  gaussEigenval.eq_1 d γ k

/-- For `γ > 0`, every `d`-variate eigenvalue `gaussEigenval d γ k` is strictly positive. -/
theorem gaussEigenval_pos {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (k : Fin d → ℕ) :
    0 < gaussEigenval d γ k := by
  rw [gaussEigenval_def]
  exact Finset.prod_pos fun j _ ↦ gaussEigenval1D_pos hγ (k j)

/-- For every real `γ`, `gaussEigenval d γ k` is nonnegative. -/
theorem gaussEigenval_nonneg {d : ℕ} (γ : ℝ) (k : Fin d → ℕ) :
    0 ≤ gaussEigenval d γ k := by
  rw [gaussEigenval_def]
  exact Finset.prod_nonneg fun j _ ↦ gaussEigenval1D_nonneg γ (k j)

/-- Every `d`-variate eigenvalue is bounded above by the leading eigenvalue
`gaussEigenval d γ 0`. -/
theorem gaussEigenval_le_zero {d : ℕ} (γ : ℝ) (k : Fin d → ℕ) :
    gaussEigenval d γ k ≤ gaussEigenval d γ 0 := by
  rw [gaussEigenval_def, gaussEigenval_def]
  exact Finset.prod_le_prod₀ (fun j _ ↦ gaussEigenval1D_nonneg γ (k j))
    fun j _ ↦ gaussEigenval1D_antitone γ (Nat.zero_le (k j))

/-- The leading `d`-variate eigenvalue is `(1 - omega γ) ^ d`. -/
theorem gaussEigenval_zero_eq (d : ℕ) (γ : ℝ) :
    gaussEigenval d γ 0 = (1 - omega γ) ^ d := by
  simp [gaussEigenval_def, gaussEigenval1D_def]

/-- Every `d`-variate eigenvalue satisfies `gaussEigenval d γ k ≤ 1`. -/
theorem gaussEigenval_le_one {d : ℕ} (γ : ℝ) (k : Fin d → ℕ) :
    gaussEigenval d γ k ≤ 1 := by
  refine (gaussEigenval_le_zero γ k).trans ?_
  rw [gaussEigenval_zero_eq]
  exact pow_le_one₀ (one_sub_omega_pos γ).le (sub_le_self 1 (by rw [omega_def]; positivity))

/-- For `d > 0` and `γ > 0`, every `d`-variate eigenvalue is strictly less than `1`. -/
theorem gaussEigenval_lt_one {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (k : Fin d → ℕ) :
    gaussEigenval d γ k < 1 := by
  refine (gaussEigenval_le_zero γ k).trans_lt ?_
  rw [gaussEigenval_zero_eq]
  exact pow_lt_one₀ (one_sub_omega_pos γ).le (sub_lt_self 1 (omega_pos hγ)) hd.ne'

/-- For `d > 0` and `γ > 0`, `gaussEigenval d γ k ∈ Set.Ioo 0 1`. -/
theorem gaussEigenval_mem_Ioo {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) (k : Fin d → ℕ) :
    gaussEigenval d γ k ∈ Set.Ioo 0 1 :=
  ⟨gaussEigenval_pos hγ k, gaussEigenval_lt_one hd hγ k⟩

/-- For `γ > 0` and every `d : ℕ`, the `d`-variate eigenvalues sum to `1`. -/
theorem hasSum_gaussEigenval (d : ℕ) {γ : ℝ} (hγ : 0 < γ) : HasSum (gaussEigenval d γ) 1 := by
  induction d with
  | zero =>
    have hfun : gaussEigenval 0 γ = fun _ ↦ 1 := by
      funext k
      simp [gaussEigenval_def]
    rw [hfun]
    simp
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℕ)).hasSum_iff]
    have hfac : (gaussEigenval (d + 1) γ ∘ ⇑(Fin.consEquiv fun _ : Fin (d + 1) ↦ ℕ)) =
        fun p : ℕ × (Fin d → ℕ) ↦ gaussEigenval1D γ p.1 * gaussEigenval d γ p.2 := by
      ext ⟨k₀, k'⟩
      simp [Fin.consEquiv_apply, gaussEigenval_def, Fin.prod_univ_succ]
    rw [hfac]
    have h1 := hasSum_gaussEigenval1D hγ
    have hsumm : Summable fun p : ℕ × (Fin d → ℕ) ↦
        gaussEigenval1D γ p.1 * gaussEigenval d γ p.2 :=
      h1.summable.mul_of_nonneg ih.summable
        (gaussEigenval1D_nonneg γ) (gaussEigenval_nonneg γ)
    simpa using h1.mul ih hsumm

/-- The `k`-th orthonormal eigenfunction `∏ j, gaussEigenfun1D γ (k j) (t j)` of the `d`-variate
Gaussian kernel integral operator. -/
noncomputable def gaussEigenfun (d : ℕ) (γ : ℝ) (k : Fin d → ℕ) (t : Fin d → ℝ) : ℝ :=
  ∏ j, gaussEigenfun1D γ (k j) (t j)

/-- Defining equation for `gaussEigenfun`. -/
lemma gaussEigenfun_def (d : ℕ) (γ : ℝ) (k : Fin d → ℕ) (t : Fin d → ℝ) :
    gaussEigenfun d γ k t = ∏ j, gaussEigenfun1D γ (k j) (t j) :=
  gaussEigenfun.eq_1 d γ k t

/-- Every `d`-variate eigenfunction `gaussEigenfun d γ k` is continuous. -/
theorem continuous_gaussEigenfun (d : ℕ) (γ : ℝ) (k : Fin d → ℕ) :
    Continuous (gaussEigenfun d γ k) := by
  rw [show gaussEigenfun d γ k = fun t : Fin d → ℝ ↦ ∏ j, gaussEigenfun1D γ (k j) (t j) from
    funext (gaussEigenfun_def d γ k)]
  exact continuous_finsetProd _ fun j _ ↦
    (continuous_gaussEigenfun1D γ (k j)).comp (continuous_apply j)

/-! ## Univariate and multivariate Gaussian kernels -/

/-- The univariate squared-exponential Gaussian kernel `exp (-γ² (t - s)²)`. -/
noncomputable def gaussKernel1D (γ : ℝ) (t s : ℝ) : ℝ :=
  Real.exp (-(γ ^ 2 * (t - s) ^ 2))

/-- Defining equation for `gaussKernel1D`. -/
lemma gaussKernel1D_def (γ t s : ℝ) :
    gaussKernel1D γ t s = Real.exp (-(γ ^ 2 * (t - s) ^ 2)) :=
  gaussKernel1D.eq_1 γ t s

/-- Symmetry of the univariate Gaussian kernel. -/
theorem gaussKernel1D_symm (γ t s : ℝ) : gaussKernel1D γ t s = gaussKernel1D γ s t := by
  simp only [gaussKernel1D_def]
  congr 2
  ring

/-- Positivity of the univariate Gaussian kernel. -/
theorem gaussKernel1D_pos (γ t s : ℝ) : 0 < gaussKernel1D γ t s := by
  rw [gaussKernel1D_def]
  exact Real.exp_pos _

/-- Upper bound `gaussKernel1D γ t s ≤ 1`. -/
theorem gaussKernel1D_le_one (γ t s : ℝ) : gaussKernel1D γ t s ≤ 1 := by
  rw [gaussKernel1D_def, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

/-- Diagonal value `gaussKernel1D γ t t = 1`. -/
@[simp]
theorem gaussKernel1D_diag (γ t : ℝ) : gaussKernel1D γ t t = 1 := by
  simp [gaussKernel1D_def]

/-- Joint continuity of the univariate Gaussian kernel. -/
theorem continuous_gaussKernel1D (γ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ gaussKernel1D γ p.1 p.2) := by
  simp_rw [gaussKernel1D_def]
  fun_prop

/-- The `d`-variate squared-exponential Gaussian kernel `∏ j, exp (-γ² (t_j - s_j)²)`. -/
noncomputable def gaussKernel (d : ℕ) (γ : ℝ) (t s : Fin d → ℝ) : ℝ :=
  ∏ j, Real.exp (-(γ ^ 2 * (t j - s j) ^ 2))

/-- Defining equation for `gaussKernel`. -/
lemma gaussKernel_def (d : ℕ) (γ : ℝ) (t s : Fin d → ℝ) :
    gaussKernel d γ t s = ∏ j, Real.exp (-(γ ^ 2 * (t j - s j) ^ 2)) :=
  gaussKernel.eq_1 d γ t s

/-- Symmetry of the `d`-variate Gaussian kernel. -/
theorem gaussKernel_symm {d : ℕ} (γ : ℝ) (t s : Fin d → ℝ) :
    gaussKernel d γ t s = gaussKernel d γ s t := by
  simp only [gaussKernel_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 2
  ring

/-- Positivity of the `d`-variate Gaussian kernel. -/
theorem gaussKernel_pos {d : ℕ} (γ : ℝ) (t s : Fin d → ℝ) : 0 < gaussKernel d γ t s := by
  rw [gaussKernel_def]
  exact Finset.prod_pos fun _ _ ↦ Real.exp_pos _

/-- Upper bound `gaussKernel d γ t s ≤ 1`. -/
theorem gaussKernel_le_one {d : ℕ} (γ : ℝ) (t s : Fin d → ℝ) : gaussKernel d γ t s ≤ 1 := by
  rw [gaussKernel_def]
  exact Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun _ _ ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

/-- Diagonal value `gaussKernel d γ t t = 1`. -/
@[simp]
theorem gaussKernel_diag {d : ℕ} (γ : ℝ) (t : Fin d → ℝ) : gaussKernel d γ t t = 1 := by
  simp [gaussKernel_def]

/-- Joint continuity of the `d`-variate Gaussian kernel. -/
theorem continuous_gaussKernel (d : ℕ) (γ : ℝ) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ gaussKernel d γ p.1 p.2) := by
  simp_rw [gaussKernel_def]
  exact continuous_finsetProd _ fun j _ ↦ Real.continuous_exp.comp
    (continuous_const.mul (((continuous_apply j).comp continuous_fst |>.sub
      ((continuous_apply j).comp continuous_snd)).pow 2)).neg

private lemma gaussKernel_abs (d : ℕ) (γ : ℝ) (t s : Fin d → ℝ) :
    gaussKernel d |γ| t s = gaussKernel d γ t s := by
  simp [gaussKernel_def, sq_abs]

/-! ## Mehler–Mercer bilinear expansions -/

/-- **1D Mehler–Mercer bilinear expansion**: for `γ > 0`, the Mercer series
`∑' k, gaussEigenval1D γ k * gaussEigenfun1D γ k t * gaussEigenfun1D γ k s` converges to
`gaussKernel1D γ t s`. -/
theorem hasSum_gaussEigenfun1D_mul {γ : ℝ} (hγ : 0 < γ) (t s : ℝ) :
    HasSum
      (fun k : ℕ ↦ gaussEigenval1D γ k * gaussEigenfun1D γ k t * gaussEigenfun1D γ k s)
      (gaussKernel1D γ t s) := by
  set ω : ℝ := omega γ
  set a : ℝ := scaleParam γ
  have hω_pos : 0 < ω := omega_pos hγ
  have hω_lt : ω < 1 := omega_lt_one γ
  have hω_abs : |ω| < 1 := abs_lt.mpr ⟨by linarith, hω_lt⟩
  have h1ω_pos : 0 < 1 - ω := one_sub_omega_pos γ
  have h1ω2_pos : 0 < 1 - ω ^ 2 := by
    have : ω ^ 2 < 1 := by nlinarith
    linarith
  have ha_pos : 0 < a := scaleParam_pos γ
  have ha2 : a ^ 2 = (1 + ω) / (1 - ω) := (one_add_omega_div_one_sub_omega γ).symm
  have hpref : (1 - ω) * a * Real.sqrt Real.pi * (1 / Real.sqrt (Real.pi * (1 - ω ^ 2))) = 1 := by
    have hsq : ((1 - ω) * a) ^ 2 = 1 - ω ^ 2 := by
      rw [mul_pow, ha2]
      field_simp [h1ω_pos.ne']
      ring
    have hsqrt : Real.sqrt (1 - ω ^ 2) = (1 - ω) * a := by
      rw [← hsq, Real.sqrt_sq (mul_nonneg h1ω_pos.le ha_pos.le)]
    rw [Real.sqrt_mul Real.pi_pos.le, hsqrt]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi_ne, h1ω_pos.ne', ha_pos.ne']
  have hexp_eq :
      (t ^ 2 + s ^ 2) / 2 +
        -(((1 + ω ^ 2) * ((a * t) ^ 2 + (a * s) ^ 2) - 4 * ω * (a * t) * (a * s)) /
          (2 * (1 - ω ^ 2))) = -(γ ^ 2 * (t - s) ^ 2) := by
    have hγ2 : ω / (1 - ω) ^ 2 = γ ^ 2 := omega_div_one_sub_omega_sq γ
    rw [← hγ2]
    have h1ωa : 1 + ω ≠ 0 := by linarith
    have h1ω2_fac : 1 - ω ^ 2 = (1 - ω) * (1 + ω) := by ring
    rw [show (a * t) ^ 2 + (a * s) ^ 2 = a ^ 2 * (t ^ 2 + s ^ 2) by ring,
      show 4 * ω * (a * t) * (a * s) = 4 * ω * a ^ 2 * (t * s) by ring,
      ha2, h1ω2_fac]
    field_simp [h1ω_pos.ne', h1ωa]
    ring
  have hmehler := (Real.hasSum_hermiteFunction_bilinear hω_abs (a * t) (a * s)).mul_left
    ((1 - ω) * a * Real.sqrt Real.pi * Real.exp ((t ^ 2 + s ^ 2) / 2))
  have hrhs : (1 - ω) * a * Real.sqrt Real.pi * Real.exp ((t ^ 2 + s ^ 2) / 2) *
      Real.mehlerKernel ω (a * t) (a * s) = gaussKernel1D γ t s := by
    rw [Real.mehlerKernel_def, gaussKernel1D_def]
    calc
      (1 - ω) * a * Real.sqrt Real.pi * Real.exp ((t ^ 2 + s ^ 2) / 2) *
          (1 / Real.sqrt (Real.pi * (1 - ω ^ 2)) *
            Real.exp (-(((1 + ω ^ 2) * ((a * t) ^ 2 + (a * s) ^ 2) -
              4 * ω * (a * t) * (a * s)) / (2 * (1 - ω ^ 2)))))
          = ((1 - ω) * a * Real.sqrt Real.pi * (1 / Real.sqrt (Real.pi * (1 - ω ^ 2)))) *
              (Real.exp ((t ^ 2 + s ^ 2) / 2) *
                Real.exp (-(((1 + ω ^ 2) * ((a * t) ^ 2 + (a * s) ^ 2) -
                  4 * ω * (a * t) * (a * s)) / (2 * (1 - ω ^ 2))))) := by ring
      _ = 1 * Real.exp (-(γ ^ 2 * (t - s) ^ 2)) := by rw [hpref, ← Real.exp_add, hexp_eq]
      _ = Real.exp (-(γ ^ 2 * (t - s) ^ 2)) := one_mul _
  rw [hrhs] at hmehler
  refine hmehler.congr_fun fun k ↦ ?_
  rw [gaussEigenval1D_def, gaussEigenfun1D_eq_hermiteFunction γ k t,
    gaussEigenfun1D_eq_hermiteFunction γ k s]
  have hsqrt_pi : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi) =
      Real.sqrt Real.pi := Real.mul_self_sqrt (Real.sqrt_nonneg Real.pi)
  have hsqrt_a : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha_pos.le
  have hexp_ts : Real.exp (t ^ 2 / 2) * Real.exp (s ^ 2 / 2) =
      Real.exp ((t ^ 2 + s ^ 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hkey :
      (1 - ω) * a * Real.sqrt Real.pi * Real.exp ((t ^ 2 + s ^ 2) / 2) *
          (ω ^ k * TauCeti.hermiteFunction k (a * t) * TauCeti.hermiteFunction k (a * s)) =
        (1 - ω) * ω ^ k *
          (Real.sqrt a * Real.sqrt (Real.sqrt Real.pi) * Real.exp (t ^ 2 / 2) *
            TauCeti.hermiteFunction k (a * t)) *
          (Real.sqrt a * Real.sqrt (Real.sqrt Real.pi) * Real.exp (s ^ 2 / 2) *
            TauCeti.hermiteFunction k (a * s)) := by
    calc
      (1 - ω) * a * Real.sqrt Real.pi * Real.exp ((t ^ 2 + s ^ 2) / 2) *
          (ω ^ k * TauCeti.hermiteFunction k (a * t) * TauCeti.hermiteFunction k (a * s))
          = (1 - ω) * ω ^ k * (Real.sqrt a * Real.sqrt a) *
              (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi)) *
              (Real.exp (t ^ 2 / 2) * Real.exp (s ^ 2 / 2)) *
              TauCeti.hermiteFunction k (a * t) * TauCeti.hermiteFunction k (a * s) := by
            rw [hsqrt_a, hsqrt_pi, hexp_ts]
            ring
      _ = (1 - ω) * ω ^ k *
            (Real.sqrt a * Real.sqrt (Real.sqrt Real.pi) * Real.exp (t ^ 2 / 2) *
              TauCeti.hermiteFunction k (a * t)) *
            (Real.sqrt a * Real.sqrt (Real.sqrt Real.pi) * Real.exp (s ^ 2 / 2) *
              TauCeti.hermiteFunction k (a * s)) := by ring
  dsimp only [ω, a] at hkey
  exact hkey.symm

/-- Summability of the 1D Mercer bilinear series. -/
theorem summable_gaussEigenfun1D_mul {γ : ℝ} (hγ : 0 < γ) (t s : ℝ) :
    Summable fun k : ℕ ↦ gaussEigenval1D γ k * gaussEigenfun1D γ k t * gaussEigenfun1D γ k s :=
  (hasSum_gaussEigenfun1D_mul hγ t s).summable

/-- Absolute summability of the 1D Mercer bilinear series. -/
theorem summable_norm_gaussEigenfun1D_mul {γ : ℝ} (hγ : 0 < γ) (t s : ℝ) :
    Summable fun k : ℕ ↦ ‖gaussEigenval1D γ k * gaussEigenfun1D γ k t * gaussEigenfun1D γ k s‖ := by
  have hsum_dom : Summable fun k : ℕ ↦
      (gaussEigenval1D γ k * gaussEigenfun1D γ k t * gaussEigenfun1D γ k t +
        gaussEigenval1D γ k * gaussEigenfun1D γ k s * gaussEigenfun1D γ k s) / 2 :=
    ((summable_gaussEigenfun1D_mul hγ t t).add (summable_gaussEigenfun1D_mul hγ s s)).div_const 2
  refine hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hev : 0 ≤ gaussEigenval1D γ k := gaussEigenval1D_nonneg γ k
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hev, mul_assoc]
  have hsq : 2 * (|gaussEigenfun1D γ k t| * |gaussEigenfun1D γ k s|) ≤
      gaussEigenfun1D γ k t * gaussEigenfun1D γ k t +
        gaussEigenfun1D γ k s * gaussEigenfun1D γ k s := by
    have hnonneg : 0 ≤ (|gaussEigenfun1D γ k t| - |gaussEigenfun1D γ k s|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (gaussEigenfun1D γ k t), sq_abs (gaussEigenfun1D γ k s)]
  nlinarith

private lemma hasSum_and_summable_norm_gaussEigenfun_mul (d : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (t s : Fin d → ℝ) :
    HasSum (fun k : Fin d → ℕ ↦ gaussEigenval d γ k * gaussEigenfun d γ k t * gaussEigenfun d γ k s)
        (gaussKernel d γ t s) ∧
      Summable (fun k : Fin d → ℕ ↦
        ‖gaussEigenval d γ k * gaussEigenfun d γ k t * gaussEigenfun d γ k s‖) := by
  induction d with
  | zero =>
    have hfun : (fun k : Fin 0 → ℕ ↦
          gaussEigenval 0 γ k * gaussEigenfun 0 γ k t * gaussEigenfun 0 γ k s) = fun _ ↦ 1 := by
      funext k
      simp [gaussEigenval_def, gaussEigenfun_def]
    have hfun_norm : (fun k : Fin 0 → ℕ ↦
          ‖gaussEigenval 0 γ k * gaussEigenfun 0 γ k t * gaussEigenfun 0 γ k s‖) = fun _ ↦ 1 := by
      funext k
      simp [gaussEigenval_def, gaussEigenfun_def]
    have hker : gaussKernel 0 γ t s = 1 := by simp [gaussKernel_def]
    rw [hfun, hfun_norm, hker]
    exact ⟨by simp, (hasSum_fintype (fun _ : Fin 0 → ℕ ↦ (1 : ℝ))).summable⟩
  | succ d ih =>
    obtain ⟨ih_sum, ih_norm⟩ := ih (Fin.tail t) (Fin.tail s)
    have h1_sum := hasSum_gaussEigenfun1D_mul hγ (t 0) (s 0)
    have h1_norm := summable_norm_gaussEigenfun1D_mul hγ (t 0) (s 0)
    have hfac : ((fun k : Fin (d + 1) → ℕ ↦
          gaussEigenval (d + 1) γ k * gaussEigenfun (d + 1) γ k t * gaussEigenfun (d + 1) γ k s) ∘
          ⇑(Fin.consEquiv fun _ : Fin (d + 1) ↦ ℕ)) =
        fun p : ℕ × (Fin d → ℕ) ↦
          (gaussEigenval1D γ p.1 * gaussEigenfun1D γ p.1 (t 0) * gaussEigenfun1D γ p.1 (s 0)) *
            (gaussEigenval d γ p.2 * gaussEigenfun d γ p.2 (Fin.tail t) *
              gaussEigenfun d γ p.2 (Fin.tail s)) := by
      ext ⟨k₀, k'⟩
      simp only [Function.comp_apply, Fin.consEquiv_apply, gaussEigenval_def, gaussEigenfun_def,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
      ring
    have hfac_norm : ((fun k : Fin (d + 1) → ℕ ↦
          ‖gaussEigenval (d + 1) γ k * gaussEigenfun (d + 1) γ k t *
            gaussEigenfun (d + 1) γ k s‖) ∘
          ⇑(Fin.consEquiv fun _ : Fin (d + 1) ↦ ℕ)) =
        fun p : ℕ × (Fin d → ℕ) ↦
          ‖(gaussEigenval1D γ p.1 * gaussEigenfun1D γ p.1 (t 0) * gaussEigenfun1D γ p.1 (s 0)) *
            (gaussEigenval d γ p.2 * gaussEigenfun d γ p.2 (Fin.tail t) *
              gaussEigenfun d γ p.2 (Fin.tail s))‖ := by
      ext p
      exact congrArg norm (congrFun hfac p)
    have hker_split : gaussKernel (d + 1) γ t s =
        gaussKernel1D γ (t 0) (s 0) * gaussKernel d γ (Fin.tail t) (Fin.tail s) := by
      simp [gaussKernel_def, gaussKernel1D_def, Fin.prod_univ_succ, Fin.tail]
    have hsumm_prod : Summable fun p : ℕ × (Fin d → ℕ) ↦
        (gaussEigenval1D γ p.1 * gaussEigenfun1D γ p.1 (t 0) * gaussEigenfun1D γ p.1 (s 0)) *
          (gaussEigenval d γ p.2 * gaussEigenfun d γ p.2 (Fin.tail t) *
            gaussEigenfun d γ p.2 (Fin.tail s)) :=
      summable_mul_of_summable_norm h1_norm ih_norm
    refine ⟨?_, ?_⟩
    · rw [← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℕ)).hasSum_iff, hker_split, hfac]
      exact h1_sum.mul ih_sum hsumm_prod
    · rw [← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℕ)).summable_iff, hfac_norm]
      exact h1_norm.mul_norm ih_norm

/-- **`d`-D Mehler–Mercer bilinear expansion**: for `γ > 0` and all `d : ℕ`, the tensor
eigenfunction series converges to `gaussKernel d γ t s`. -/
theorem hasSum_gaussEigenfun_mul {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (t s : Fin d → ℝ) :
    HasSum
      (fun k : Fin d → ℕ ↦ gaussEigenval d γ k * gaussEigenfun d γ k t * gaussEigenfun d γ k s)
      (gaussKernel d γ t s) :=
  (hasSum_and_summable_norm_gaussEigenfun_mul d hγ t s).1

/-- Summability of the `d`-D Mercer bilinear series. -/
theorem summable_gaussEigenfun_mul {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (t s : Fin d → ℝ) :
    Summable fun k : Fin d → ℕ ↦
      gaussEigenval d γ k * gaussEigenfun d γ k t * gaussEigenfun d γ k s :=
  (hasSum_gaussEigenfun_mul hγ t s).summable

/-- Absolute summability of the `d`-D Mercer bilinear series. -/
theorem summable_norm_gaussEigenfun_mul {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (t s : Fin d → ℝ) :
    Summable fun k : Fin d → ℕ ↦
      ‖gaussEigenval d γ k * gaussEigenfun d γ k t * gaussEigenfun d γ k s‖ :=
  (hasSum_and_summable_norm_gaussEigenfun_mul d hγ t s).2

/-! ## Positive semidefiniteness of Gaussian kernel Gram matrices -/

/-- For every `d n : ℕ`, `γ : ℝ`, and sample points `x : Fin n → Fin d → ℝ`, the Gaussian
kernel Gram matrix is positive semidefinite. -/
theorem posSemidef_gaussKernel {d n : ℕ} (γ : ℝ) (x : Fin n → Fin d → ℝ) :
    Matrix.PosSemidef (Matrix.of fun i j ↦ gaussKernel d γ (x i) (x j)) := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    simp [gaussKernel_symm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply]
    have hquad : ∑ i : Fin n, v i * ∑ j : Fin n, gaussKernel d γ (x i) (x j) * v j =
        ∑ i : Fin n, ∑ j : Fin n, v i * gaussKernel d γ (x i) (x j) * v j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]
    rcases eq_or_ne γ 0 with rfl | hγ_ne
    · have h1 : ∀ i j : Fin n, gaussKernel d 0 (x i) (x j) = 1 := fun i j ↦ by
        simp [gaussKernel_def]
      have hsq : ∑ i : Fin n, ∑ j : Fin n, v i * gaussKernel d 0 (x i) (x j) * v j =
          (∑ i : Fin n, v i) ^ 2 := by
        simp_rw [h1, mul_one, sq, Finset.sum_mul, Finset.mul_sum]
      rw [hsq]
      exact sq_nonneg _
    · have hγ_abs : 0 < |γ| := abs_pos.mpr hγ_ne
      have hterm : ∀ i j : Fin n,
          HasSum (fun k : Fin d → ℕ ↦
              gaussEigenval d |γ| k * (v i * gaussEigenfun d |γ| k (x i)) *
                (v j * gaussEigenfun d |γ| k (x j)))
            (v i * gaussKernel d γ (x i) (x j) * v j) := fun i j ↦ by
        rw [← gaussKernel_abs d γ (x i) (x j)]
        have h := ((hasSum_gaussEigenfun_mul hγ_abs (x i) (x j)).mul_left (v i)).mul_right (v j)
        refine h.congr_fun fun k ↦ by ring
      have hsum := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦
        hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j
      refine hsum.nonneg fun k ↦ ?_
      have hfac : ∑ i : Fin n, ∑ j : Fin n,
            gaussEigenval d |γ| k * (v i * gaussEigenfun d |γ| k (x i)) *
              (v j * gaussEigenfun d |γ| k (x j)) =
          gaussEigenval d |γ| k * (∑ i : Fin n, v i * gaussEigenfun d |γ| k (x i)) ^ 2 := by
        calc
          ∑ i : Fin n, ∑ j : Fin n,
              gaussEigenval d |γ| k * (v i * gaussEigenfun d |γ| k (x i)) *
                (v j * gaussEigenfun d |γ| k (x j))
              = ∑ i : Fin n, gaussEigenval d |γ| k * ((v i * gaussEigenfun d |γ| k (x i)) *
                  ∑ j : Fin n, (v j * gaussEigenfun d |γ| k (x j))) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = gaussEigenval d |γ| k * (∑ i : Fin n, v i * gaussEigenfun d |γ| k (x i)) ^ 2 := by
                rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [hfac]
      exact mul_nonneg (gaussEigenval_nonneg |γ| k) (sq_nonneg _)

/-- For every `n : ℕ`, `γ : ℝ`, and sample points `x : Fin n → ℝ`, the univariate Gaussian
kernel Gram matrix is positive semidefinite. -/
theorem posSemidef_gaussKernel1D {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) :
    Matrix.PosSemidef (Matrix.of fun i j ↦ gaussKernel1D γ (x i) (x j)) := by
  simpa [gaussKernel_def, gaussKernel1D_def] using
    posSemidef_gaussKernel (d := 1) γ (fun i _ ↦ x i)

/-! ## Weighted Gaussian measure, `GaussianL2`, and Hermite Hilbert basis -/

/-- The 1D Gaussian probability density `x ↦ exp (-x²) / √π` with respect to Lebesgue measure. -/
noncomputable def gaussianWeight1D (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2)) / Real.sqrt Real.pi

/-- Defining equation for `gaussianWeight1D`. -/
lemma gaussianWeight1D_def (x : ℝ) :
    gaussianWeight1D x = Real.exp (-(x ^ 2)) / Real.sqrt Real.pi :=
  gaussianWeight1D.eq_1 x

/-- Positivity of `gaussianWeight1D`. -/
theorem gaussianWeight1D_pos (x : ℝ) : 0 < gaussianWeight1D x := by
  rw [gaussianWeight1D_def]
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos)

/-- Continuity of `gaussianWeight1D`. -/
theorem continuous_gaussianWeight1D : Continuous gaussianWeight1D := by
  rw [show gaussianWeight1D = fun x : ℝ ↦ Real.exp (-(x ^ 2)) / Real.sqrt Real.pi from
    funext gaussianWeight1D_def]
  fun_prop

private lemma integrable_gaussianWeight1D : Integrable gaussianWeight1D := by
  have h : gaussianWeight1D = fun x : ℝ ↦ Real.exp (-1 * x ^ 2) / Real.sqrt Real.pi := by
    funext x
    rw [gaussianWeight1D_def]
    ring_nf
  rw [h]
  exact (integrable_exp_neg_mul_sq one_pos).div_const _

private lemma integral_gaussianWeight1D : ∫ x : ℝ, gaussianWeight1D x = 1 := by
  have h : (fun x : ℝ ↦ Real.exp (-(x ^ 2))) = fun x : ℝ ↦ Real.exp (-1 * x ^ 2) := by
    funext x
    ring_nf
  simp_rw [gaussianWeight1D_def, div_eq_mul_inv, integral_mul_const, h, integral_gaussian (1 : ℝ)]
  rw [div_one, mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- The `d`-variate Gaussian probability density `x ↦ ∏ j, exp (-x_j²) / √π`. -/
noncomputable def gaussianWeight (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ j, gaussianWeight1D (x j)

/-- Defining equation for `gaussianWeight`. -/
lemma gaussianWeight_def (d : ℕ) (x : Fin d → ℝ) :
    gaussianWeight d x = ∏ j, gaussianWeight1D (x j) :=
  gaussianWeight.eq_1 d x

/-- Positivity of `gaussianWeight`. -/
theorem gaussianWeight_pos (d : ℕ) (x : Fin d → ℝ) : 0 < gaussianWeight d x := by
  rw [gaussianWeight_def]
  exact Finset.prod_pos fun j _ ↦ gaussianWeight1D_pos (x j)

/-- Continuity of `gaussianWeight d`. -/
theorem continuous_gaussianWeight (d : ℕ) : Continuous (gaussianWeight d) := by
  rw [show gaussianWeight d = fun x : Fin d → ℝ ↦ ∏ j, gaussianWeight1D (x j) from
    funext (gaussianWeight_def d)]
  exact continuous_finsetProd _ fun j _ ↦
    continuous_gaussianWeight1D.comp (continuous_apply j)

/-- The 1D Gaussian probability measure `volume.withDensity (ENNReal.ofReal ∘ gaussianWeight1D)`. -/
noncomputable def gaussianMeasure1D : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (gaussianWeight1D x)

/-- Defining equation for `gaussianMeasure1D`. -/
lemma gaussianMeasure1D_def :
    gaussianMeasure1D = volume.withDensity fun x ↦ ENNReal.ofReal (gaussianWeight1D x) :=
  gaussianMeasure1D.eq_1

/-- `gaussianMeasure1D` is a probability measure. -/
instance isProbabilityMeasure_gaussianMeasure1D : IsProbabilityMeasure gaussianMeasure1D := by
  refine ⟨?_⟩
  rw [gaussianMeasure1D_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_gaussianWeight1D
      (.of_forall fun x ↦ (gaussianWeight1D_pos x).le),
    integral_gaussianWeight1D, ENNReal.ofReal_one]

/-- The `d`-variate Gaussian probability measure `Measure.pi fun _ : Fin d ↦ gaussianMeasure1D`. -/
noncomputable def gaussianMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianMeasure1D

/-- Defining equation for `gaussianMeasure`. -/
lemma gaussianMeasure_def (d : ℕ) :
    gaussianMeasure d = Measure.pi fun _ : Fin d ↦ gaussianMeasure1D :=
  gaussianMeasure.eq_1 d

/-- `gaussianMeasure d` is a probability measure. -/
instance isProbabilityMeasure_gaussianMeasure (d : ℕ) :
    IsProbabilityMeasure (gaussianMeasure d) := by
  rw [gaussianMeasure_def]
  infer_instance

/-- Expresses `gaussianMeasure d` as Lebesgue product measure weighted by `gaussianWeight d`. -/
theorem gaussianMeasure_eq_withDensity (d : ℕ) :
    gaussianMeasure d =
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).withDensity
        fun x ↦ ENNReal.ofReal (gaussianWeight d x) := by
  rw [gaussianMeasure_def]
  simp_rw [gaussianMeasure1D_def]
  rw [TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ))
    (fun _ ↦ continuous_gaussianWeight1D.measurable.ennreal_ofReal)]
  congr 1
  funext x
  rw [gaussianWeight_def, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (gaussianWeight1D_pos (x j)).le]

/-- Integration against `gaussianMeasure1D` as a Lebesgue integral weighted by
`gaussianWeight1D`. -/
theorem integral_gaussianMeasure1D_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x, f x ∂gaussianMeasure1D = ∫ x, gaussianWeight1D x • f x := by
  rw [gaussianMeasure1D_def,
    integral_withDensity_eq_integral_toReal_smul
      continuous_gaussianWeight1D.measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianWeight1D_pos x).le]

/-- Integration against `gaussianMeasure d` as a product-Lebesgue integral weighted by
`gaussianWeight d`. -/
theorem integral_gaussianMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (f : (Fin d → ℝ) → E) :
    ∫ x, f x ∂gaussianMeasure d =
      ∫ x, gaussianWeight d x • f x ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := by
  rw [gaussianMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_gaussianWeight d).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianWeight_pos d x).le]

/-- The weighted Gaussian `L²` space `L²(ℝ^d, gaussianMeasure d)`. -/
abbrev GaussianL2 (d : ℕ) : Type :=
  Lp ℝ 2 (gaussianMeasure d)

private lemma memLp_scale_mul_left {a : ℝ} (ha : 0 < a) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ Real.sqrt a * f (a * x)) 2 volume := by
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ a * x) volume volume := by
    simpa only [smul_eq_mul] using Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne'
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.sqrt a * f (a * x)) volume :=
    aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hqmp)
  rw [memLp_two_iff_integrable_sq hm]
  have hsq : (fun x : ℝ ↦ (Real.sqrt a * f (a * x)) ^ 2) = fun x : ℝ ↦ a * (f (a * x) ^ 2) := by
    funext x
    rw [mul_pow, Real.sq_sqrt ha.le]
  rw [hsq]
  exact ((Lp.memLp f).integrable_sq.comp_mul_left' ha.ne').const_mul a

private noncomputable def scaleL2Fun {a : ℝ} (ha : 0 < a) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_scale_mul_left ha f).toLp _

private lemma coeFn_scaleL2Fun {a : ℝ} (ha : 0 < a) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(scaleL2Fun ha f) =ᵐ[volume] fun x : ℝ ↦ Real.sqrt a * f (a * x) :=
  MemLp.coeFn_toLp _

private noncomputable def scaleL2Isometry {a : ℝ} (ha : 0 < a) :
    Lp ℝ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) where
  toFun := scaleL2Fun ha
  invFun := scaleL2Fun (inv_pos.mpr ha)
  map_add' f₁ f₂ := by
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ a * x) volume volume := by
      simpa only [smul_eq_mul] using
        Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne'
    refine Lp.ext ?_
    filter_upwards [coeFn_scaleL2Fun ha (f₁ + f₂), coeFn_scaleL2Fun ha f₁,
      coeFn_scaleL2Fun ha f₂, Lp.coeFn_add (scaleL2Fun ha f₁) (scaleL2Fun ha f₂),
      hqmp.ae_eq_comp (Lp.coeFn_add f₁ f₂)] with x h12 h1 h2 hadd hfadd
    simp only [Function.comp_apply] at hfadd
    rw [h12, hadd, Pi.add_apply, h1, h2, hfadd, Pi.add_apply, mul_add]
  map_smul' c f := by
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ a * x) volume volume := by
      simpa only [smul_eq_mul] using
        Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne'
    refine Lp.ext ?_
    filter_upwards [coeFn_scaleL2Fun ha (c • f), coeFn_scaleL2Fun ha f,
      Lp.coeFn_smul c (scaleL2Fun ha f), hqmp.ae_eq_comp (Lp.coeFn_smul c f)]
      with x hcf hf hsmul hfsmul
    simp only [Function.comp_apply] at hfsmul
    rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, hfsmul, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  left_inv f := by
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ a⁻¹ * x) volume volume := by
      simpa only [smul_eq_mul] using
        Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_pos.mpr ha).ne'
    refine Lp.ext ?_
    filter_upwards [coeFn_scaleL2Fun (inv_pos.mpr ha) (scaleL2Fun ha f),
      hqmp.ae_eq_comp (coeFn_scaleL2Fun ha f)] with x hinv hscale
    simp only [Function.comp_apply] at hscale
    rw [hinv, hscale, show a * (a⁻¹ * x) = x by field_simp [ha.ne']]
    rw [← mul_assoc, ← Real.sqrt_mul (inv_pos.mpr ha).le, inv_mul_cancel₀ ha.ne', Real.sqrt_one,
      one_mul]
  right_inv f := by
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ a * x) volume volume := by
      simpa only [smul_eq_mul] using
        Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne'
    refine Lp.ext ?_
    filter_upwards [coeFn_scaleL2Fun ha (scaleL2Fun (inv_pos.mpr ha) f),
      hqmp.ae_eq_comp (coeFn_scaleL2Fun (inv_pos.mpr ha) f)] with x hfwd hinv
    simp only [Function.comp_apply] at hinv
    rw [hfwd, hinv, show a⁻¹ * (a * x) = x by field_simp [ha.ne']]
    rw [← mul_assoc, ← Real.sqrt_mul ha.le, mul_inv_cancel₀ ha.ne', Real.sqrt_one, one_mul]
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖scaleL2Fun ha f‖ ^ 2 = ‖f‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    have hint : (∫ x : ℝ, inner ℝ (scaleL2Fun ha f x) (scaleL2Fun ha f x)) =
        ∫ x : ℝ, a * (f (a * x) * f (a * x)) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_scaleL2Fun ha f] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt ha.le]
      ring
    have hrhs : (∫ y : ℝ, inner ℝ (f y) (f y)) = ∫ y : ℝ, f y * f y := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
    rw [hint, hrhs, integral_const_mul, Measure.integral_comp_mul_left (fun y ↦ f y * f y) a,
      smul_eq_mul, abs_of_pos (inv_pos.mpr ha)]
    field_simp [ha.ne']

private lemma coeFn_scaleL2Isometry {a : ℝ} (ha : 0 < a) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(scaleL2Isometry ha f) =ᵐ[volume] fun x : ℝ ↦ Real.sqrt a * f (a * x) :=
  coeFn_scaleL2Fun ha f

/-- Complete orthonormal Hermite-type `HilbertBasis` on `Lp ℝ 2 gaussianMeasure1D`. -/
noncomputable def gaussL2Basis1D (γ : ℝ) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 gaussianMeasure1D) :=
  ((TauCeti.hermiteHilbertBasis ℝ).mapₗᵢ (scaleL2Isometry (scaleParam_pos γ))).mapₗᵢ
    ((TauCeti.weightL2Isometry ℝ volume gaussianWeight1D
      (.of_forall gaussianWeight1D_pos) continuous_gaussianWeight1D.aemeasurable).symm.trans
      (by rw [gaussianMeasure1D_def]; exact LinearIsometryEquiv.refl ℝ _))

/-- Almost-everywhere identification of `gaussL2Basis1D γ k` with `gaussEigenfun1D γ k`. -/
theorem coeFn_gaussL2Basis1D (γ : ℝ) (k : ℕ) :
    ⇑(gaussL2Basis1D γ k) =ᵐ[gaussianMeasure1D] gaussEigenfun1D γ k := by
  have hwpos : ∀ᵐ x ∂(volume : Measure ℝ), 0 < gaussianWeight1D x :=
    .of_forall gaussianWeight1D_pos
  have hwm : AEMeasurable gaussianWeight1D volume := continuous_gaussianWeight1D.aemeasurable
  have hac : gaussianMeasure1D ≪ volume := by
    rw [gaussianMeasure1D_def]
    exact withDensity_absolutelyContinuous _ _
  have h1 : gaussL2Basis1D γ k =
      (TauCeti.weightL2Isometry ℝ volume gaussianWeight1D hwpos hwm).symm
        (scaleL2Isometry (scaleParam_pos γ) (TauCeti.hermiteHilbertBasis ℝ k)) := by
    rw [gaussL2Basis1D, HilbertBasis.mapₗᵢ_apply, HilbertBasis.mapₗᵢ_apply]
    rfl
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ scaleParam γ * x) volume volume := by
    simpa only [smul_eq_mul] using
      Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (scaleParam_pos γ).ne'
  have hherm : ⇑(TauCeti.hermiteHilbertBasis ℝ k) =ᵐ[volume] TauCeti.hermiteFunction k := by
    rw [TauCeti.coe_hermiteHilbertBasis]
    exact TauCeti.coeFn_hermiteFunctionLp_real k
  have hweight : ∀ t : ℝ,
      (Real.sqrt (gaussianWeight1D t))⁻¹ =
        Real.sqrt (Real.sqrt Real.pi) * Real.exp (t ^ 2 / 2) := fun t ↦ by
    rw [gaussianWeight1D_def, Real.sqrt_div (Real.exp_pos _).le]
    have hexp : Real.sqrt (Real.exp (-(t ^ 2))) = Real.exp (-(t ^ 2 / 2)) := by
      have hsp : -(t ^ 2) = -(t ^ 2 / 2) + -(t ^ 2 / 2) := by ring
      rw [hsp, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [hexp, inv_div, div_eq_mul_inv, Real.exp_neg, inv_inv, mul_comm]
  rw [h1]
  have hae_vol :
      ⇑((TauCeti.weightL2Isometry ℝ volume gaussianWeight1D hwpos hwm).symm
          (scaleL2Isometry (scaleParam_pos γ) (TauCeti.hermiteHilbertBasis ℝ k))) =ᵐ[volume]
        gaussEigenfun1D γ k := by
    filter_upwards [TauCeti.coeFn_weightL2Isometry_symm ℝ volume gaussianWeight1D hwpos hwm
        (scaleL2Isometry (scaleParam_pos γ) (TauCeti.hermiteHilbertBasis ℝ k)),
      coeFn_scaleL2Isometry (scaleParam_pos γ) (TauCeti.hermiteHilbertBasis ℝ k),
      hqmp.ae_eq_comp hherm] with t ht1 ht2 ht3
    simp only [Function.comp_apply] at ht3
    rw [ht1, smul_eq_mul, ht2, ht3, hweight t, gaussEigenfun1D_eq_hermiteFunction γ k t]
    ring
  exact hae_vol.filter_mono hac.ae_le

/-- Every univariate eigenfunction `gaussEigenfun1D γ k` belongs to `L²(gaussianMeasure1D)`. -/
theorem gaussEigenfun1D_memLp (γ : ℝ) (k : ℕ) :
    MemLp (gaussEigenfun1D γ k) 2 gaussianMeasure1D :=
  (Lp.memLp (gaussL2Basis1D γ k)).ae_eq (coeFn_gaussL2Basis1D γ k)

/-- The `Lp` representative of `gaussEigenfun1D γ k` is the `k`-th vector of `gaussL2Basis1D γ`. -/
theorem toLp_gaussEigenfun1D (γ : ℝ) (k : ℕ) :
    (gaussEigenfun1D_memLp γ k).toLp (gaussEigenfun1D γ k) = gaussL2Basis1D γ k :=
  Lp.ext ((gaussEigenfun1D_memLp γ k).coeFn_toLp.trans (coeFn_gaussL2Basis1D γ k).symm)

/-- Complete orthonormal Hermite-type `HilbertBasis` on `GaussianL2 d`. -/
noncomputable def gaussL2Basis (d : ℕ) (γ : ℝ) :
    HilbertBasis (Fin d → ℕ) ℝ (GaussianL2 d) :=
  TauCeti.piHilbertBasis fun _ : Fin d ↦ gaussL2Basis1D γ

/-- Almost-everywhere identification of `gaussL2Basis d γ k` with `gaussEigenfun d γ k`. -/
theorem coeFn_gaussL2Basis (d : ℕ) (γ : ℝ) (k : Fin d → ℕ) :
    ⇑(gaussL2Basis d γ k) =ᵐ[gaussianMeasure d] gaussEigenfun d γ k := by
  have hpi : ⇑(gaussL2Basis d γ k) =ᵐ[gaussianMeasure d]
      fun x : Fin d → ℝ ↦ ∏ j, (gaussL2Basis1D γ (k j)) (x j) :=
    TauCeti.coeFn_piHilbertBasis (fun _ : Fin d ↦ gaussL2Basis1D γ) k
  have hcoord : ∀ᵐ x : Fin d → ℝ ∂gaussianMeasure d,
      ∀ j : Fin d, (gaussL2Basis1D γ (k j)) (x j) = gaussEigenfun1D γ (k j) (x j) := by
    rw [ae_all_iff]
    intro j
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin d ↦ gaussianMeasure1D) j).ae_eq_comp (coeFn_gaussL2Basis1D γ (k j))
  filter_upwards [hpi, hcoord] with x hx hxj
  rw [hx, gaussEigenfun_def]
  exact Finset.prod_congr rfl fun j _ ↦ hxj j

/-- Every `d`-variate eigenfunction `gaussEigenfun d γ k` belongs to `L²(gaussianMeasure d)`. -/
theorem gaussEigenfun_memLp (d : ℕ) (γ : ℝ) (k : Fin d → ℕ) :
    MemLp (gaussEigenfun d γ k) 2 (gaussianMeasure d) :=
  (Lp.memLp (gaussL2Basis d γ k)).ae_eq (coeFn_gaussL2Basis d γ k)

/-- The `Lp` representative of `gaussEigenfun d γ k` is the `k`-th vector of `gaussL2Basis d γ`. -/
theorem toLp_gaussEigenfun (d : ℕ) (γ : ℝ) (k : Fin d → ℕ) :
    (gaussEigenfun_memLp d γ k).toLp (gaussEigenfun d γ k) = gaussL2Basis d γ k :=
  Lp.ext ((gaussEigenfun_memLp d γ k).coeFn_toLp.trans (coeFn_gaussL2Basis d γ k).symm)

end Papers.arxiv_2306_14239
