module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrian Agustin and Xavier Mestre, "Near-Field Beamfocusing with Polarized Antennas",
arXiv:2311.18334 (v1), https://arxiv.org/abs/2311.18334. Original paper copyright (c) 2023
Adrian Agustin and Xavier Mestre, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_18334.ApproxEigenvalues
public import Papers.arxiv_2311_18334.SystemModel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuum Integral Approximations and Riemann-Sum Limits for Polarized ULA Gramians

This module formalizes the continuum integral derivations and asymptotic Riemann-sum convergence
theorems underlying Lemmas III.1–III.3 of Agustin and Mestre, *Near-Field Beamfocusing with
Polarized Antennas* (`arXiv:2311.18334v1`, 2023), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.18334».antiderivBeta0`–`Papers.«arxiv-2311.18334».antiderivBeta4`,
  `hasDerivAt_antiderivBeta0`–`hasDerivAt_antiderivBeta4`, `integral_inv_one_add_sq`,
  `integral_inv_one_add_sq_sq`, `integral_inv_one_add_sq_cube`, `integral_sq_div_one_add_sq_sq`,
  `integral_sq_div_one_add_sq_cube`: closed-form antiderivatives and symmetric definite integrals
  for the five distance-power integrands.
* `Papers.«arxiv-2311.18334».approxBeta0`–`Papers.«arxiv-2311.18334».approxBeta4`,
  `approxEig3x3First_eq_of_approxBeta`–`approxEig2x2Second_eq_of_approxBeta`: continuum integral
  approximations of $\beta_0, \dots, \beta_4$ and algebraic derivations of the approximated
  eigenvalues in Lemmas III.1–III.3.
* `Papers.«arxiv-2311.18334».tendsto_riemannSum_seq`: general-sequence Riemann-sum convergence for
  any continuous function $f : \mathbb{R} \to \mathbb{R}$ as $M \to \infty$ with
  $M \Delta_T(M) \to L$.
* `Papers.«arxiv-2311.18334».tendsto_gramian3x3Diag_sub_approxEig3x3Vec_seq`,
  `tendsto_gramian3x2Diag_sub_approxEig3x2Vec_seq`,
  `tendsto_gramian2x2Diag_sub_approxEig2x2Vec_seq`,
  `tendsto_gramian3x3Diag_div_approxEig3x3Vec_seq`,
  `tendsto_gramian3x2Diag_div_approxEig3x2Vec_seq`,
  `tendsto_gramian2x2Diag_div_approxEig2x2Vec_seq`: normalized-difference and relative-ratio
  convergence of the $(3, 3)$, $(3, 2)$, and $(2, 2)$ Gramian eigenvalues to their continuum
  approximations for general sequences $M \Delta_T(M) \to \epsilon D$, together with fixed-aperture
  specializations (`Δ_T M = ε * D / M`).

## Source correspondence

* `lm:tripole_tripole` -> `approxBeta0`, `approxBeta1`, `approxEig3x3First_eq_of_approxBeta`–
  `approxEig3x3Third_eq_of_approxBeta`, `tendsto_gramian3x3Diag_sub_approxEig3x3Vec_seq`,
  `tendsto_gramian3x3Diag_div_approxEig3x3Vec_seq`
* `lm:tripole_dipole` -> `approxBeta2`, `approxBeta3`, `approxBeta4`,
  `approxEig3x2First_eq_of_approxBeta`–`approxEig3x2Third_eq_of_approxBeta`,
  `tendsto_gramian3x2Diag_sub_approxEig3x2Vec_seq`,
  `tendsto_gramian3x2Diag_div_approxEig3x2Vec_seq`
* `lm:dipole_dipole` -> `approxEig2x2First_eq_of_approxBeta`,
  `approxEig2x2Second_eq_of_approxBeta`, `tendsto_gramian2x2Diag_sub_approxEig2x2Vec_seq`,
  `tendsto_gramian2x2Diag_div_approxEig2x2Vec_seq`
-/

public section

namespace Papers.arxiv_2311_18334

open scoped BigOperators

/-! ### Continuum antiderivatives and definite integrals -/

/-- Antiderivative $F_0(x) = \frac{1}{2}\left(\arctan x + \frac{x}{1 + x^2}\right)$ of
$\frac{1}{(1 + x^2)^2}$. -/
noncomputable def antiderivBeta0 (x : ℝ) : ℝ :=
  (1 / 2) * (Real.arctan x + x / (1 + x ^ 2))

/-- Antiderivative $F_1(x) = \frac{1}{2}\left(\arctan x - \frac{x}{1 + x^2}\right)$ of
$\frac{x^2}{(1 + x^2)^2}$. -/
noncomputable def antiderivBeta1 (x : ℝ) : ℝ :=
  (1 / 2) * (Real.arctan x - x / (1 + x ^ 2))

/-- Antiderivative $F_2(x) = \arctan x$ of $\frac{1}{1 + x^2}$. -/
noncomputable def antiderivBeta2 (x : ℝ) : ℝ :=
  Real.arctan x

/-- Antiderivative $F_3(x) = \frac{3}{8}\arctan x + \frac{x(3x^2 + 5)}{8(1 + x^2)^2}$ of
$\frac{1}{(1 + x^2)^3}$. -/
noncomputable def antiderivBeta3 (x : ℝ) : ℝ :=
  (3 / 8) * Real.arctan x + x * (3 * x ^ 2 + 5) / (8 * (1 + x ^ 2) ^ 2)

/-- Antiderivative $F_4(x) = \frac{1}{8}\arctan x + \frac{x(x^2 - 1)}{8(1 + x^2)^2}$ of
$\frac{x^2}{(1 + x^2)^3}$. -/
noncomputable def antiderivBeta4 (x : ℝ) : ℝ :=
  (1 / 8) * Real.arctan x + x * (x ^ 2 - 1) / (8 * (1 + x ^ 2) ^ 2)

lemma antiderivBeta0_def (x : ℝ) :
    antiderivBeta0 x = (1 / 2) * (Real.arctan x + x / (1 + x ^ 2)) := by rfl

lemma antiderivBeta1_def (x : ℝ) :
    antiderivBeta1 x = (1 / 2) * (Real.arctan x - x / (1 + x ^ 2)) := by rfl

lemma antiderivBeta2_def (x : ℝ) : antiderivBeta2 x = Real.arctan x := by rfl

lemma antiderivBeta3_def (x : ℝ) :
    antiderivBeta3 x = (3 / 8) * Real.arctan x + x * (3 * x ^ 2 + 5) / (8 * (1 + x ^ 2) ^ 2) := by
  rfl

lemma antiderivBeta4_def (x : ℝ) :
    antiderivBeta4 x = (1 / 8) * Real.arctan x + x * (x ^ 2 - 1) / (8 * (1 + x ^ 2) ^ 2) := by
  rfl

@[simp] lemma antiderivBeta0_zero : antiderivBeta0 0 = 0 := by simp [antiderivBeta0]
@[simp] lemma antiderivBeta1_zero : antiderivBeta1 0 = 0 := by simp [antiderivBeta1]
@[simp] lemma antiderivBeta2_zero : antiderivBeta2 0 = 0 := by simp [antiderivBeta2]
@[simp] lemma antiderivBeta3_zero : antiderivBeta3 0 = 0 := by simp [antiderivBeta3]
@[simp] lemma antiderivBeta4_zero : antiderivBeta4 0 = 0 := by simp [antiderivBeta4]

@[simp] lemma antiderivBeta0_neg (x : ℝ) : antiderivBeta0 (-x) = -antiderivBeta0 x := by
  simp only [antiderivBeta0_def, Real.arctan_neg, even_two.neg_pow]; ring

@[simp] lemma antiderivBeta1_neg (x : ℝ) : antiderivBeta1 (-x) = -antiderivBeta1 x := by
  simp only [antiderivBeta1_def, Real.arctan_neg, even_two.neg_pow]; ring

@[simp] lemma antiderivBeta2_neg (x : ℝ) : antiderivBeta2 (-x) = -antiderivBeta2 x := by
  simp [antiderivBeta2_def]

@[simp] lemma antiderivBeta3_neg (x : ℝ) : antiderivBeta3 (-x) = -antiderivBeta3 x := by
  simp only [antiderivBeta3_def, Real.arctan_neg, even_two.neg_pow]; ring

@[simp] lemma antiderivBeta4_neg (x : ℝ) : antiderivBeta4 (-x) = -antiderivBeta4 x := by
  simp only [antiderivBeta4_def, Real.arctan_neg, even_two.neg_pow]; ring

private lemma hasDerivAt_one_add_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x :=
  (((hasDerivAt_id' x).pow 2).const_add 1).congr_deriv (by ring)

private lemma hasDerivAt_id_div_one_add_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2)) ((1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
  have h1 : 1 + x ^ 2 ≠ 0 := by positivity
  exact ((hasDerivAt_id' x).div (hasDerivAt_one_add_sq x) h1).congr_deriv (by ring)

private lemma hasDerivAt_eight_mul_one_add_sq_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 8 * (1 + t ^ 2) ^ 2) (32 * x * (1 + x ^ 2)) x :=
  (((hasDerivAt_one_add_sq x).pow 2).const_mul 8).congr_deriv (by ring)

/-- Derivative identity $F_0'(x) = \frac{1}{(1 + x^2)^2}$. -/
theorem hasDerivAt_antiderivBeta0 (x : ℝ) :
    HasDerivAt antiderivBeta0 (1 / (1 + x ^ 2) ^ 2) x := by
  have h1 : 1 + x ^ 2 ≠ 0 := by positivity
  refine (((Real.hasDerivAt_arctan x).add (hasDerivAt_id_div_one_add_sq x)).const_mul
    (1 / 2)).congr_deriv ?_
  field_simp [h1]; ring

/-- Derivative identity $F_1'(x) = \frac{x^2}{(1 + x^2)^2}$. -/
theorem hasDerivAt_antiderivBeta1 (x : ℝ) :
    HasDerivAt antiderivBeta1 (x ^ 2 / (1 + x ^ 2) ^ 2) x := by
  have h1 : 1 + x ^ 2 ≠ 0 := by positivity
  refine (((Real.hasDerivAt_arctan x).sub (hasDerivAt_id_div_one_add_sq x)).const_mul
    (1 / 2)).congr_deriv ?_
  field_simp [h1]; ring

/-- Derivative identity $F_2'(x) = \frac{1}{1 + x^2}$. -/
theorem hasDerivAt_antiderivBeta2 (x : ℝ) :
    HasDerivAt antiderivBeta2 (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan x

/-- Derivative identity $F_3'(x) = \frac{1}{(1 + x^2)^3}$. -/
theorem hasDerivAt_antiderivBeta3 (x : ℝ) :
    HasDerivAt antiderivBeta3 (1 / (1 + x ^ 2) ^ 3) x := by
  have h1 : 1 + x ^ 2 ≠ 0 := by positivity
  have h8 : 8 * (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  have hq : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 + 5) (6 * x) x :=
    ((((hasDerivAt_id' x).pow 2).const_mul 3).add_const 5).congr_deriv (by ring)
  have hnum : HasDerivAt (fun t : ℝ ↦ t * (3 * t ^ 2 + 5)) (9 * x ^ 2 + 5) x :=
    ((hasDerivAt_id' x).mul hq).congr_deriv (by ring)
  have hrat := hnum.div (hasDerivAt_eight_mul_one_add_sq_sq x) h8
  refine (((Real.hasDerivAt_arctan x).const_mul (3 / 8)).add hrat).congr_deriv ?_
  field_simp [h1]; ring

/-- Derivative identity $F_4'(x) = \frac{x^2}{(1 + x^2)^3}$. -/
theorem hasDerivAt_antiderivBeta4 (x : ℝ) :
    HasDerivAt antiderivBeta4 (x ^ 2 / (1 + x ^ 2) ^ 3) x := by
  have h1 : 1 + x ^ 2 ≠ 0 := by positivity
  have h8 : 8 * (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x :=
    (((hasDerivAt_id' x).pow 2).sub_const 1).congr_deriv (by ring)
  have hnum : HasDerivAt (fun t : ℝ ↦ t * (t ^ 2 - 1)) (3 * x ^ 2 - 1) x :=
    ((hasDerivAt_id' x).mul hq).congr_deriv (by ring)
  have hrat := hnum.div (hasDerivAt_eight_mul_one_add_sq_sq x) h8
  refine (((Real.hasDerivAt_arctan x).const_mul (1 / 8)).add hrat).congr_deriv ?_
  field_simp [h1]; ring

/-- Definite integral $\int_{-\epsilon}^{\epsilon} \frac{1}{1 + x^2}\,dx = 2\arctan(\epsilon)$. -/
theorem integral_inv_one_add_sq (ε : ℝ) :
    (∫ x in -ε..ε, 1 / (1 + x ^ 2)) = 2 * Real.arctan ε := by
  have hcont : Continuous (fun x : ℝ ↦ 1 / (1 + x ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x ↦ by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_antiderivBeta2 x) (hcont.intervalIntegrable (-ε) ε),
    antiderivBeta2_neg, antiderivBeta2_def]
  ring

/-- Definite integral $\int_{-\epsilon}^{\epsilon} \frac{1}{(1 + x^2)^2}\,dx =
\arctan(\epsilon) + \frac{\epsilon}{1 + \epsilon^2}$. -/
theorem integral_inv_one_add_sq_sq (ε : ℝ) :
    (∫ x in -ε..ε, 1 / (1 + x ^ 2) ^ 2) = Real.arctan ε + ε / (1 + ε ^ 2) := by
  have hcont : Continuous (fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2) :=
    continuous_const.div ((continuous_const.add (continuous_id.pow 2)).pow 2)
      (fun x ↦ by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_antiderivBeta0 x) (hcont.intervalIntegrable (-ε) ε),
    antiderivBeta0_neg, antiderivBeta0_def]
  ring

/-- Definite integral $\int_{-\epsilon}^{\epsilon} \frac{x^2}{(1 + x^2)^2}\,dx =
\arctan(\epsilon) - \frac{\epsilon}{1 + \epsilon^2}$. -/
theorem integral_sq_div_one_add_sq_sq (ε : ℝ) :
    (∫ x in -ε..ε, x ^ 2 / (1 + x ^ 2) ^ 2) = Real.arctan ε - ε / (1 + ε ^ 2) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2) ^ 2) :=
    (continuous_id.pow 2).div ((continuous_const.add (continuous_id.pow 2)).pow 2)
      (fun x ↦ by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_antiderivBeta1 x) (hcont.intervalIntegrable (-ε) ε),
    antiderivBeta1_neg, antiderivBeta1_def]
  ring

/-- Definite integral $\int_{-\epsilon}^{\epsilon} \frac{1}{(1 + x^2)^3}\,dx =
\frac{1}{4}\left(3\arctan(\epsilon) +
\frac{\epsilon(3\epsilon^2 + 5)}{(1 + \epsilon^2)^2}\right)$. -/
theorem integral_inv_one_add_sq_cube (ε : ℝ) :
    (∫ x in -ε..ε, 1 / (1 + x ^ 2) ^ 3) =
      (1 / 4) * (3 * Real.arctan ε + ε * (3 * ε ^ 2 + 5) / (1 + ε ^ 2) ^ 2) := by
  have hcont : Continuous (fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 3) :=
    continuous_const.div ((continuous_const.add (continuous_id.pow 2)).pow 3)
      (fun x ↦ by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_antiderivBeta3 x) (hcont.intervalIntegrable (-ε) ε),
    antiderivBeta3_neg, antiderivBeta3_def, ← div_div]
  ring

/-- Definite integral $\int_{-\epsilon}^{\epsilon} \frac{x^2}{(1 + x^2)^3}\,dx =
\frac{1}{4}\left(\arctan(\epsilon) +
\frac{\epsilon(\epsilon^2 - 1)}{(1 + \epsilon^2)^2}\right)$. -/
theorem integral_sq_div_one_add_sq_cube (ε : ℝ) :
    (∫ x in -ε..ε, x ^ 2 / (1 + x ^ 2) ^ 3) =
      (1 / 4) * (Real.arctan ε + ε * (ε ^ 2 - 1) / (1 + ε ^ 2) ^ 2) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2) ^ 3) :=
    (continuous_id.pow 2).div ((continuous_const.add (continuous_id.pow 2)).pow 3)
      (fun x ↦ by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_antiderivBeta4 x) (hcont.intervalIntegrable (-ε) ε),
    antiderivBeta4_neg, antiderivBeta4_def, ← div_div]
  ring

/-! ### Continuum approximations of $\beta_0, \dots, \beta_4$ and algebraic eigenvalue formulas -/

/-- Continuum integral approximation of $\beta_0(\omega)$:
$\frac{\omega}{D^4}\left(\arctan\left(\frac{M}{\omega}\right) +
\frac{M\omega}{M^2 + \omega^2}\right)$. -/
noncomputable def approxBeta0 (M : ℕ) (D ω : ℝ) : ℝ :=
  (ω / D ^ 4) * (Real.arctan ((M : ℝ) / ω) + (M : ℝ) * ω / ((M : ℝ) ^ 2 + ω ^ 2))

/-- Continuum integral approximation of $\beta_1(\omega)$:
$\frac{\omega^3}{D^4}\left(\arctan\left(\frac{M}{\omega}\right) -
\frac{M\omega}{M^2 + \omega^2}\right)$. -/
noncomputable def approxBeta1 (M : ℕ) (D ω : ℝ) : ℝ :=
  (ω ^ 3 / D ^ 4) * (Real.arctan ((M : ℝ) / ω) - (M : ℝ) * ω / ((M : ℝ) ^ 2 + ω ^ 2))

/-- Continuum integral approximation of $\beta_2(\omega)$:
$\frac{2\omega}{D^2}\arctan\left(\frac{M}{\omega}\right)$. -/
noncomputable def approxBeta2 (M : ℕ) (D ω : ℝ) : ℝ :=
  (2 * ω / D ^ 2) * Real.arctan ((M : ℝ) / ω)

/-- Continuum integral approximation of $\beta_3(\omega)$:
$\frac{\omega}{4D^6}\left(3\arctan\left(\frac{M}{\omega}\right) +
\frac{M\omega(3M^2 + 5\omega^2)}{(M^2 + \omega^2)^2}\right)$. -/
noncomputable def approxBeta3 (M : ℕ) (D ω : ℝ) : ℝ :=
  (ω / (4 * D ^ 6)) *
    (3 * Real.arctan ((M : ℝ) / ω) +
      (M : ℝ) * ω * (3 * (M : ℝ) ^ 2 + 5 * ω ^ 2) / ((M : ℝ) ^ 2 + ω ^ 2) ^ 2)

/-- Continuum integral approximation of $\beta_4(\omega)$:
$\frac{\omega^3}{4D^6}\left(\arctan\left(\frac{M}{\omega}\right) +
\frac{M\omega(M^2 - \omega^2)}{(M^2 + \omega^2)^2}\right)$. -/
noncomputable def approxBeta4 (M : ℕ) (D ω : ℝ) : ℝ :=
  (ω ^ 3 / (4 * D ^ 6)) *
    (Real.arctan ((M : ℝ) / ω) +
      (M : ℝ) * ω * ((M : ℝ) ^ 2 - ω ^ 2) / ((M : ℝ) ^ 2 + ω ^ 2) ^ 2)

lemma approxBeta0_def (M : ℕ) (D ω : ℝ) :
    approxBeta0 M D ω =
      (ω / D ^ 4) * (Real.arctan ((M : ℝ) / ω) + (M : ℝ) * ω / ((M : ℝ) ^ 2 + ω ^ 2)) := by rfl

lemma approxBeta1_def (M : ℕ) (D ω : ℝ) :
    approxBeta1 M D ω =
      (ω ^ 3 / D ^ 4) * (Real.arctan ((M : ℝ) / ω) - (M : ℝ) * ω / ((M : ℝ) ^ 2 + ω ^ 2)) := by
  rfl

lemma approxBeta2_def (M : ℕ) (D ω : ℝ) :
    approxBeta2 M D ω = (2 * ω / D ^ 2) * Real.arctan ((M : ℝ) / ω) := by rfl

lemma approxBeta3_def (M : ℕ) (D ω : ℝ) :
    approxBeta3 M D ω =
      (ω / (4 * D ^ 6)) *
        (3 * Real.arctan ((M : ℝ) / ω) +
          (M : ℝ) * ω * (3 * (M : ℝ) ^ 2 + 5 * ω ^ 2) / ((M : ℝ) ^ 2 + ω ^ 2) ^ 2) := by rfl

lemma approxBeta4_def (M : ℕ) (D ω : ℝ) :
    approxBeta4 M D ω =
      (ω ^ 3 / (4 * D ^ 6)) *
        (Real.arctan ((M : ℝ) / ω) +
          (M : ℝ) * ω * ((M : ℝ) ^ 2 - ω ^ 2) / ((M : ℝ) ^ 2 + ω ^ 2) ^ 2) := by rfl

/-- Integral representation of `approxBeta0` over $[-M/\omega, M/\omega]$. -/
theorem approxBeta0_eq_integral (M : ℕ) (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    approxBeta0 M D ω =
      (ω / D ^ 4) * ∫ x in -((M : ℝ) / ω)..((M : ℝ) / ω), 1 / (1 + x ^ 2) ^ 2 := by
  rw [integral_inv_one_add_sq_sq, approxBeta0_def]
  have h1 : 1 + ((M : ℝ) / ω) ^ 2 ≠ 0 := by positivity
  have h2 : (M : ℝ) ^ 2 + ω ^ 2 ≠ 0 := by have := sq_pos_of_ne_zero hω; positivity
  congr 1; field_simp [hω, h1, h2]; ring

/-- Integral representation of `approxBeta1` over $[-M/\omega, M/\omega]$. -/
theorem approxBeta1_eq_integral (M : ℕ) (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    approxBeta1 M D ω =
      (ω ^ 3 / D ^ 4) * ∫ x in -((M : ℝ) / ω)..((M : ℝ) / ω), x ^ 2 / (1 + x ^ 2) ^ 2 := by
  rw [integral_sq_div_one_add_sq_sq, approxBeta1_def]
  have h1 : 1 + ((M : ℝ) / ω) ^ 2 ≠ 0 := by positivity
  have h2 : (M : ℝ) ^ 2 + ω ^ 2 ≠ 0 := by have := sq_pos_of_ne_zero hω; positivity
  congr 1; field_simp [hω, h1, h2]; ring

/-- Integral representation of `approxBeta2` over $[-M/\omega, M/\omega]$. -/
theorem approxBeta2_eq_integral (M : ℕ) (D ω : ℝ) :
    approxBeta2 M D ω =
      (ω / D ^ 2) * ∫ x in -((M : ℝ) / ω)..((M : ℝ) / ω), 1 / (1 + x ^ 2) := by
  rw [integral_inv_one_add_sq, approxBeta2_def]; ring

/-- Integral representation of `approxBeta3` over $[-M/\omega, M/\omega]$. -/
theorem approxBeta3_eq_integral (M : ℕ) (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    approxBeta3 M D ω =
      (ω / D ^ 6) * ∫ x in -((M : ℝ) / ω)..((M : ℝ) / ω), 1 / (1 + x ^ 2) ^ 3 := by
  rw [integral_inv_one_add_sq_cube, approxBeta3_def]
  have h1 : 1 + ((M : ℝ) / ω) ^ 2 ≠ 0 := by positivity
  have h2 : (M : ℝ) ^ 2 + ω ^ 2 ≠ 0 := by have := sq_pos_of_ne_zero hω; positivity
  field_simp [hω, h1, h2]; ring

/-- Integral representation of `approxBeta4` over $[-M/\omega, M/\omega]$. -/
theorem approxBeta4_eq_integral (M : ℕ) (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    approxBeta4 M D ω =
      (ω ^ 3 / D ^ 6) * ∫ x in -((M : ℝ) / ω)..((M : ℝ) / ω), x ^ 2 / (1 + x ^ 2) ^ 3 := by
  rw [integral_sq_div_one_add_sq_cube, approxBeta4_def]
  have h1 : 1 + ((M : ℝ) / ω) ^ 2 ≠ 0 := by positivity
  have h2 : (M : ℝ) ^ 2 + ω ^ 2 ≠ 0 := by have := sq_pos_of_ne_zero hω; positivity
  field_simp [hω, h1, h2]; ring

/-- Algebraic derivation of $\lambda_1^{3 \times 3}(\epsilon)$ from `approxBeta0` and
`approxBeta1` with $\Delta_T = D / \omega$ and $\epsilon = M / \omega$. -/
theorem approxEig3x3First_eq_of_approxBeta (η lam : ℝ) {M : ℕ} (hM : M ≠ 0)
    (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (η / (2 * lam)) ^ 2 * (D ^ 2 * approxBeta0 M D ω + (D / ω) ^ 2 * approxBeta1 M D ω) =
      approxEig3x3First η lam M D ((M : ℝ) / ω) := by
  rw [approxBeta0_def, approxBeta1_def, approxEig3x3First_def]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hsum : (M : ℝ) ^ 2 + ω ^ 2 ≠ 0 := by have := sq_pos_of_ne_zero hω; positivity
  by_cases hD : D = 0
  · subst hD; simp
  · field_simp [hM', hω, hD, hsum]; ring

/-- Algebraic derivation of $\lambda_2^{3 \times 3}(\epsilon)$ from `approxBeta0` with
$\epsilon = M / \omega$. -/
theorem approxEig3x3Second_eq_of_approxBeta (η lam : ℝ) {M : ℕ} (hM : M ≠ 0)
    (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (η / (2 * lam)) ^ 2 * (D ^ 2 * approxBeta0 M D ω) =
      approxEig3x3Second η lam M D ((M : ℝ) / ω) := by
  rw [approxBeta0_def, approxEig3x3Second_def]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hsum : (M : ℝ) ^ 2 + ω ^ 2 ≠ 0 := by have := sq_pos_of_ne_zero hω; positivity
  have h1 : ((M : ℝ) / ω) ^ 2 + 1 ≠ 0 := by positivity
  by_cases hD : D = 0
  · subst hD; simp
  · field_simp [hM', hω, hD, hsum, h1]

/-- Algebraic derivation of $\lambda_3^{3 \times 3}(\epsilon)$ from `approxBeta1` with
$\Delta_T = D / \omega$ and $\epsilon = M / \omega$. -/
theorem approxEig3x3Third_eq_of_approxBeta (η lam : ℝ) {M : ℕ} (hM : M ≠ 0)
    (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (η / (2 * lam)) ^ 2 * ((D / ω) ^ 2 * approxBeta1 M D ω) =
      approxEig3x3Third η lam M D ((M : ℝ) / ω) := by
  rw [approxBeta1_def, approxEig3x3Third_def]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hsum : (M : ℝ) ^ 2 + ω ^ 2 ≠ 0 := by have := sq_pos_of_ne_zero hω; positivity
  have h1 : ((M : ℝ) / ω) ^ 2 + 1 ≠ 0 := by positivity
  by_cases hD : D = 0
  · subst hD; simp
  · field_simp [hM', hω, hD, hsum, h1]

/-- Algebraic derivation of $\lambda_1^{3 \times 2}(\epsilon)$ from `approxBeta2` with
$\epsilon = M / \omega$. -/
theorem approxEig3x2First_eq_of_approxBeta (η lam : ℝ) {M : ℕ} (hM : M ≠ 0)
    (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (η / (2 * lam)) ^ 2 * approxBeta2 M D ω =
      approxEig3x2First η lam M D ((M : ℝ) / ω) := by
  rw [approxBeta2_def, approxEig3x2First_def]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  by_cases hD : D = 0
  · subst hD; simp
  · field_simp [hM', hω, hD]

/-- Algebraic derivation of $\lambda_2^{3 \times 2}(\epsilon)$ from `approxBeta3` with
$\epsilon = M / \omega$. -/
theorem approxEig3x2Second_eq_of_approxBeta (η lam : ℝ) {M : ℕ} (hM : M ≠ 0)
    (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (η / (2 * lam)) ^ 2 * (D ^ 4 * approxBeta3 M D ω) =
      approxEig3x2Second η lam M D ((M : ℝ) / ω) := by
  rw [approxBeta3_def, approxEig3x2Second_def]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hsum : (M : ℝ) ^ 2 + ω ^ 2 ≠ 0 := by have := sq_pos_of_ne_zero hω; positivity
  have h1 : ((M : ℝ) / ω) ^ 2 + 1 ≠ 0 := by positivity
  by_cases hD : D = 0
  · subst hD; simp
  · field_simp [hM', hω, hD, hsum, h1]

/-- Algebraic derivation of $\lambda_3^{3 \times 2}(\epsilon)$ from `approxBeta4` with
$\Delta_T = D / \omega$ and $\epsilon = M / \omega$. -/
theorem approxEig3x2Third_eq_of_approxBeta (η lam : ℝ) {M : ℕ} (hM : M ≠ 0)
    (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (η / (2 * lam)) ^ 2 * (D ^ 2 * (D / ω) ^ 2 * approxBeta4 M D ω) =
      approxEig3x2Third η lam M D ((M : ℝ) / ω) := by
  rw [approxBeta4_def, approxEig3x2Third_def]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hsum : (M : ℝ) ^ 2 + ω ^ 2 ≠ 0 := by have := sq_pos_of_ne_zero hω; positivity
  have h1 : ((M : ℝ) / ω) ^ 2 + 1 ≠ 0 := by positivity
  by_cases hD : D = 0
  · subst hD; simp
  · field_simp [hM', hω, hD, hsum, h1]

/-- Algebraic derivation of $\lambda_1^{2 \times 2}(\epsilon)$ from `approxBeta2` with
$\epsilon = M / \omega$. -/
theorem approxEig2x2First_eq_of_approxBeta (η lam : ℝ) {M : ℕ} (hM : M ≠ 0)
    (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (η / (2 * lam)) ^ 2 * approxBeta2 M D ω =
      approxEig2x2First η lam M D ((M : ℝ) / ω) := by
  rw [← approxEig3x2First_eq_approxEig2x2First]
  exact approxEig3x2First_eq_of_approxBeta η lam hM D hω

/-- Algebraic derivation of $\lambda_2^{2 \times 2}(\epsilon)$ from `approxBeta3` with
$\epsilon = M / \omega$. -/
theorem approxEig2x2Second_eq_of_approxBeta (η lam : ℝ) {M : ℕ} (hM : M ≠ 0)
    (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (η / (2 * lam)) ^ 2 * (D ^ 4 * approxBeta3 M D ω) =
      approxEig2x2Second η lam M D ((M : ℝ) / ω) := by
  rw [← approxEig3x2Second_eq_approxEig2x2Second]
  exact approxEig3x2Second_eq_of_approxBeta η lam hM D hω

/-! ### General-sequence Riemann-sum convergence -/

private lemma sum_ulaIndexSet_eq_sum_range (M : ℕ) (g : ℤ → ℝ) :
    ∑ m ∈ ulaIndexSet M, g m =
      ∑ k ∈ Finset.range (2 * M + 1), g ((k : ℤ) - (M : ℤ)) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - (M : ℤ))
    (fun k hk ↦ ?_) (fun a _ b _ h ↦ by omega) (fun m hm ↦ ?_) (fun k _ ↦ rfl)
  · rw [Finset.mem_range] at hk; rw [mem_ulaIndexSet]; omega
  · rw [mem_ulaIndexSet] at hm
    exact ⟨(m + (M : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩

private lemma tendsto_ula_riemann_sum_continuous {f : ℝ → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun M : ℕ ↦ (ε / (M : ℝ)) * ∑ m ∈ ulaIndexSet M, f ((m : ℝ) * ε / (M : ℝ)))
      Filter.atTop (nhds (∫ x in -ε..ε, f x)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have huc : UniformContinuousOn f (Set.Icc (-ε) ε) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (η / (4 * ε)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (ε / δ) (2 * ε * |f ε| / η)))
  refine ⟨N, fun M hM ↦ ?_⟩
  have hM_gt : max 1 (max (ε / δ) (2 * ε * |f ε| / η)) < (M : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr hM)
  have hM_gt_one : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hM_pos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans hM_gt_one
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  set h : ℝ := ε / (M : ℝ)
  have hh_pos : 0 < h := div_pos hε hM_pos
  have hh_lt_δ : h < δ := by
    have h1 : ε / δ < (M : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hM_gt
    exact (div_lt_iff₀ hM_pos).mpr (by rwa [div_lt_iff₀ hδ_pos, mul_comm] at h1)
  have hh_end : h * |f ε| < η / 2 := by
    have h1 : 2 * ε * |f ε| / η < (M : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM_gt
    have h2 : 2 * ε * |f ε| < (M : ℝ) * η := (div_lt_iff₀ hη).mp h1
    have h3 : (ε / (M : ℝ)) * |f ε| * (2 * (M : ℝ)) = 2 * ε * |f ε| := by
      field_simp [hM_ne]
    nlinarith [h2, h3]
  let a : ℕ → ℝ := fun k ↦ (((k : ℤ) - (M : ℤ) : ℤ) : ℝ) * ε / (M : ℝ)
  have ha_succ : ∀ k : ℕ, a (k + 1) = a k + h := fun k ↦ by
    dsimp [a, h]; push_cast; ring
  have ha_zero : a 0 = -ε := by dsimp [a]; push_cast; field_simp [hM_ne]; ring
  have ha_twoM : a (2 * M) = ε := by dsimp [a]; push_cast; field_simp [hM_ne]; ring
  have ha_mem : ∀ k ≤ 2 * M, a k ∈ Set.Icc (-ε) ε := fun k hk ↦ by
    have hk' : (k : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hk
    have hlow : -(M : ℝ) ≤ ((k : ℤ) - (M : ℤ) : ℤ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hhigh : (((k : ℤ) - (M : ℤ) : ℤ) : ℝ) ≤ (M : ℝ) := by push_cast; linarith
    constructor
    · dsimp [a]
      rw [le_div_iff₀ hM_pos]
      nlinarith
    · dsimp [a]
      rw [div_le_iff₀ hM_pos]
      nlinarith
  have h_sum_split :
      (ε / (M : ℝ)) * ∑ m ∈ ulaIndexSet M, f ((m : ℝ) * ε / (M : ℝ)) =
        (∑ k ∈ Finset.range (2 * M), h * f (a k)) + h * f ε := by
    rw [sum_ulaIndexSet_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ rfl) ?_
    congr 1
    have h2M : ((2 * M : ℕ) : ℤ) - (M : ℤ) = (M : ℤ) := by omega
    rw [h2M, Int.cast_natCast, mul_div_cancel_left₀ ε hM_ne]
  have h_int_split :
      (∫ x in -ε..ε, f x) = ∑ k ∈ Finset.range (2 * M), ∫ x in a k..a (k + 1), f x := by
    rw [← ha_zero, ← ha_twoM]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hf.intervalIntegrable (a k) (a (k + 1)))).symm
  have h_sub_bound : ∀ k ∈ Finset.range (2 * M),
      |h * f (a k) - ∫ x in a k..a (k + 1), f x| ≤ (η / (4 * ε)) * h := by
    intro k hk
    have hk_lt : k < 2 * M := Finset.mem_range.mp hk
    have hak_mem : a k ∈ Set.Icc (-ε) ε := ha_mem k hk_lt.le
    have hak1_mem : a (k + 1) ∈ Set.Icc (-ε) ε := ha_mem (k + 1) hk_lt
    have hconst : h * f (a k) = ∫ _ in a k..a (k + 1), f (a k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, ha_succ k, add_sub_cancel_left]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hf.intervalIntegrable (a k) (a (k + 1))), ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
      (C := η / (4 * ε)) (f := fun x ↦ f (a k) - f x) fun x hx ↦ ?_
    · simpa [ha_succ k, abs_of_pos hh_pos] using hle
    · rw [Set.uIoc_of_le (by rw [ha_succ k]; linarith)] at hx
      have hx_mem : x ∈ Set.Icc (-ε) ε := ⟨hak_mem.1.trans hx.1.le, hx.2.trans hak1_mem.2⟩
      have hdist : dist (a k) x < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.1), neg_sub]
        have : x - a k ≤ h := by linarith [hx.2, ha_succ k]
        exact this.trans_lt hh_lt_δ
      have hfdist := hδ (a k) hak_mem x hx_mem hdist
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact hfdist.le
  rw [Real.dist_eq, h_sum_split, h_int_split]
  have h_diff_eq :
      ((∑ k ∈ Finset.range (2 * M), h * f (a k)) + h * f ε) -
          ∑ k ∈ Finset.range (2 * M), ∫ x in a k..a (k + 1), f x =
        (∑ k ∈ Finset.range (2 * M), (h * f (a k) - ∫ x in a k..a (k + 1), f x)) + h * f ε := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  rw [h_diff_eq]
  have h_sum_le :
      |∑ k ∈ Finset.range (2 * M), (h * f (a k) - ∫ x in a k..a (k + 1), f x)| ≤ η / 2 := by
    calc |∑ k ∈ Finset.range (2 * M), (h * f (a k) - ∫ x in a k..a (k + 1), f x)|
        ≤ ∑ k ∈ Finset.range (2 * M), |h * f (a k) - ∫ x in a k..a (k + 1), f x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (2 * M), (η / (4 * ε)) * h :=
          Finset.sum_le_sum h_sub_bound
      _ = (2 * (M : ℝ)) * ((η / (4 * ε)) * h) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      _ = η / 2 := by dsimp [h]; field_simp [hM_ne, hε.ne']; ring
  calc |(∑ k ∈ Finset.range (2 * M), (h * f (a k) - ∫ x in a k..a (k + 1), f x)) + h * f ε|
      ≤ |∑ k ∈ Finset.range (2 * M), (h * f (a k) - ∫ x in a k..a (k + 1), f x)| +
          |h * f ε| := abs_add_le _ _
    _ = |∑ k ∈ Finset.range (2 * M), (h * f (a k) - ∫ x in a k..a (k + 1), f x)| +
          h * |f ε| := by rw [abs_mul, abs_of_pos hh_pos]
    _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt h_sum_le hh_end
    _ = η := by ring

/-- General-sequence Riemann-sum convergence over the symmetric ULA index set $\{-M, \dots, M\}$:
for any continuous function $f : \mathbb{R} \to \mathbb{R}$, positive $L, D > 0$, and any sequence
$\Delta_T : \mathbb{N} \to \mathbb{R}$ satisfying $M \Delta_T(M) \to L$ as $M \to \infty$,
$$\frac{1}{M} \sum_{m=-M}^{M} f\!\left(\frac{m \Delta_T(M)}{D}\right)
\longrightarrow \frac{1}{L / D} \int_{-L/D}^{L/D} f(x)\,dx.$$ -/
theorem tendsto_riemannSum_seq {f : ℝ → ℝ} (hf : Continuous f) {L D : ℝ}
    (hL : 0 < L) (hD : 0 < D) {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (1 / (M : ℝ)) * ∑ m ∈ ulaIndexSet M, f ((m : ℝ) * Δ_T M / D))
      Filter.atTop (nhds ((1 / (L / D)) * ∫ x in -(L / D)..(L / D), f x)) := by
  set ε : ℝ := L / D
  have hε : 0 < ε := div_pos hL hD
  have h_eps_tend : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M / D) Filter.atTop (nhds ε) :=
    hΔ.div_const D
  have h_fixed :
      Filter.Tendsto
        (fun M : ℕ ↦ (1 / (M : ℝ)) * ∑ m ∈ ulaIndexSet M, f ((m : ℝ) * ε / (M : ℝ)))
        Filter.atTop (nhds ((1 / ε) * ∫ x in -ε..ε, f x)) := by
    refine ((tendsto_ula_riemann_sum_continuous hf hε).const_mul (1 / ε)).congr fun M ↦ ?_
    field_simp [hε.ne']
  have h_pert :
      Filter.Tendsto
        (fun M : ℕ ↦
          (1 / (M : ℝ)) * ∑ m ∈ ulaIndexSet M,
            (f ((m : ℝ) * Δ_T M / D) - f ((m : ℝ) * ε / (M : ℝ))))
        Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have huc : UniformContinuousOn f (Set.Icc (-(ε + 1)) (ε + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuousOn_iff.mp huc (η / 4) (by positivity)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h_eps_tend (min 1 δ) (lt_min zero_lt_one hδ_pos)
    refine ⟨max 1 N₀, fun M hM ↦ ?_⟩
    have hM1 : 1 ≤ M := (le_max_left 1 N₀).trans hM
    have hMN₀ : N₀ ≤ M := (le_max_right 1 N₀).trans hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    set εM : ℝ := (M : ℝ) * Δ_T M / D
    have hεM_dist : |εM - ε| < min 1 δ := by
      simpa [εM, Real.dist_eq] using hN₀ M hMN₀
    have hεM_lt_one : |εM - ε| < 1 := lt_of_lt_of_le hεM_dist (min_le_left _ _)
    have hεM_lt_δ : |εM - ε| < δ := lt_of_lt_of_le hεM_dist (min_le_right _ _)
    have hεM_abs : |εM| ≤ ε + 1 := by
      have h1 : |εM| - |ε| ≤ |εM - ε| := abs_sub_abs_le_abs_sub εM ε
      rw [abs_of_pos hε] at h1
      linarith
    have hterm : ∀ m ∈ ulaIndexSet M,
        |f ((m : ℝ) * Δ_T M / D) - f ((m : ℝ) * ε / (M : ℝ))| ≤ η / 4 := by
      intro m hm
      rw [mem_ulaIndexSet] at hm
      have hm_abs : |(m : ℝ)| ≤ (M : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
      have hq_abs : |(m : ℝ) / (M : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]; exact hm_abs
      have hx_eq : (m : ℝ) * Δ_T M / D = ((m : ℝ) / (M : ℝ)) * εM := by
        dsimp [εM]; field_simp [hM_ne, hD.ne']
      have hy_eq : (m : ℝ) * ε / (M : ℝ) = ((m : ℝ) / (M : ℝ)) * ε := by ring
      have hx_mem : (m : ℝ) * Δ_T M / D ∈ Set.Icc (-(ε + 1)) (ε + 1) := by
        rw [hx_eq]
        refine abs_le.mp ?_
        rw [abs_mul]
        calc |(m : ℝ) / (M : ℝ)| * |εM| ≤ 1 * (ε + 1) :=
              mul_le_mul hq_abs hεM_abs (abs_nonneg _) zero_le_one
          _ = ε + 1 := one_mul _
      have hy_mem : (m : ℝ) * ε / (M : ℝ) ∈ Set.Icc (-(ε + 1)) (ε + 1) := by
        rw [hy_eq]
        refine abs_le.mp ?_
        rw [abs_mul, abs_of_pos hε]
        calc |(m : ℝ) / (M : ℝ)| * ε ≤ 1 * ε :=
              mul_le_mul_of_nonneg_right hq_abs hε.le
          _ ≤ ε + 1 := by linarith
      have hdist : dist ((m : ℝ) * Δ_T M / D) ((m : ℝ) * ε / (M : ℝ)) < δ := by
        rw [Real.dist_eq, hx_eq, hy_eq, ← mul_sub, abs_mul]
        calc |(m : ℝ) / (M : ℝ)| * |εM - ε| ≤ 1 * |εM - ε| :=
              mul_le_mul_of_nonneg_right hq_abs (abs_nonneg _)
          _ = |εM - ε| := one_mul _
          _ < δ := hεM_lt_δ
      have hlt : |f ((m : ℝ) * Δ_T M / D) - f ((m : ℝ) * ε / (M : ℝ))| < η / 4 := by
        simpa [Real.dist_eq] using hδ _ hx_mem _ hy_mem hdist
      exact hlt.le
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (one_div_pos.mpr hM_pos)]
    have hsum_le :
        |∑ m ∈ ulaIndexSet M, (f ((m : ℝ) * Δ_T M / D) - f ((m : ℝ) * ε / (M : ℝ)))| ≤
          (2 * (M : ℝ) + 1) * (η / 4) := by
      calc |∑ m ∈ ulaIndexSet M, (f ((m : ℝ) * Δ_T M / D) - f ((m : ℝ) * ε / (M : ℝ)))|
          ≤ ∑ m ∈ ulaIndexSet M, |f ((m : ℝ) * Δ_T M / D) - f ((m : ℝ) * ε / (M : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ ulaIndexSet M, (η / 4) := Finset.sum_le_sum hterm
        _ = (2 * (M : ℝ) + 1) * (η / 4) := by
            rw [Finset.sum_const, card_ulaIndexSet, nsmul_eq_mul]
            push_cast; ring
    have hmul_le :
        (1 / (M : ℝ)) * ((2 * (M : ℝ) + 1) * (η / 4)) ≤ 3 * (η / 4) := by
      have h1 : (1 / (M : ℝ)) * (2 * (M : ℝ) + 1) = 2 + 1 / (M : ℝ) := by
        field_simp [hM_ne]
      have h2 : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ hM_ge_one hM_pos.le
      calc (1 / (M : ℝ)) * ((2 * (M : ℝ) + 1) * (η / 4))
          = ((1 / (M : ℝ)) * (2 * (M : ℝ) + 1)) * (η / 4) := by ring
        _ = (2 + 1 / (M : ℝ)) * (η / 4) := by rw [h1]
        _ ≤ 3 * (η / 4) := by nlinarith
    calc (1 / (M : ℝ)) *
          |∑ m ∈ ulaIndexSet M, (f ((m : ℝ) * Δ_T M / D) - f ((m : ℝ) * ε / (M : ℝ)))|
        ≤ (1 / (M : ℝ)) * ((2 * (M : ℝ) + 1) * (η / 4)) :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hM_pos.le)
      _ ≤ 3 * (η / 4) := hmul_le
      _ < η := by linarith
  have h_sum := h_fixed.add h_pert
  rw [add_zero] at h_sum
  refine h_sum.congr fun M ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-! ### General-sequence convergence of $\beta_0, \dots, \beta_4$ -/

/-- General-sequence Riemann-sum convergence for $\beta_0$: as $M \to \infty$ with
$M \Delta_T(M) \to \epsilon D$ ($\epsilon > 0$, $D > 0$),
$\frac{\epsilon D^4}{M} \beta_0(M, \Delta_T(M), D) \to \arctan(\epsilon) +
\frac{\epsilon}{1 + \epsilon^2}$. -/
theorem tendsto_scaled_beta0_seq {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D))) :
    Filter.Tendsto
      (fun M : ℕ ↦ (ε * D ^ 4 / (M : ℝ)) * beta0 M (Δ_T M) D)
      Filter.atTop (nhds (Real.arctan ε + ε / (1 + ε ^ 2))) := by
  have hcont : Continuous (fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2) :=
    continuous_const.div ((continuous_const.add (continuous_id.pow 2)).pow 2)
      (fun x ↦ by positivity)
  have h := (tendsto_riemannSum_seq hcont (mul_pos hε hD) hD hΔ).const_mul ε
  have hlim :
      ε * ((1 / (ε * D / D)) * ∫ x in -(ε * D / D)..(ε * D / D), 1 / (1 + x ^ 2) ^ 2) =
        Real.arctan ε + ε / (1 + ε ^ 2) := by
    rw [mul_div_cancel_right₀ ε hD.ne', integral_inv_one_add_sq_sq]
    field_simp [hε.ne']
  rw [hlim] at h
  refine h.congr fun M ↦ ?_
  rw [beta0_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : 1 + ((m : ℝ) * Δ_T M / D) ^ 2 ≠ 0 := by positivity
  have h2 : D ^ 2 + (m : ℝ) ^ 2 * (Δ_T M) ^ 2 ≠ 0 := by positivity
  field_simp [hD.ne', h1, h2]

/-- General-sequence Riemann-sum convergence for $\beta_1$: as $M \to \infty$ with
$M \Delta_T(M) \to \epsilon D$ ($\epsilon > 0$, $D > 0$),
$\frac{\epsilon D^2 \Delta_T(M)^2}{M} \beta_1(M, \Delta_T(M), D) \to \arctan(\epsilon) -
\frac{\epsilon}{1 + \epsilon^2}$. -/
theorem tendsto_scaled_beta1_seq {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D))) :
    Filter.Tendsto
      (fun M : ℕ ↦ (ε * D ^ 2 * (Δ_T M) ^ 2 / (M : ℝ)) * beta1 M (Δ_T M) D)
      Filter.atTop (nhds (Real.arctan ε - ε / (1 + ε ^ 2))) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2) ^ 2) :=
    (continuous_id.pow 2).div ((continuous_const.add (continuous_id.pow 2)).pow 2)
      (fun x ↦ by positivity)
  have h := (tendsto_riemannSum_seq hcont (mul_pos hε hD) hD hΔ).const_mul ε
  have hlim :
      ε * ((1 / (ε * D / D)) * ∫ x in -(ε * D / D)..(ε * D / D), x ^ 2 / (1 + x ^ 2) ^ 2) =
        Real.arctan ε - ε / (1 + ε ^ 2) := by
    rw [mul_div_cancel_right₀ ε hD.ne', integral_sq_div_one_add_sq_sq]
    field_simp [hε.ne']
  rw [hlim] at h
  refine h.congr fun M ↦ ?_
  rw [beta1_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : 1 + ((m : ℝ) * Δ_T M / D) ^ 2 ≠ 0 := by positivity
  have h2 : D ^ 2 + (m : ℝ) ^ 2 * (Δ_T M) ^ 2 ≠ 0 := by positivity
  field_simp [hD.ne', h1, h2]

/-- General-sequence Riemann-sum convergence for $\beta_2$: as $M \to \infty$ with
$M \Delta_T(M) \to \epsilon D$ ($\epsilon > 0$, $D > 0$),
$\frac{\epsilon D^2}{M} \beta_2(M, \Delta_T(M), D) \to 2\arctan(\epsilon)$. -/
theorem tendsto_scaled_beta2_seq {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D))) :
    Filter.Tendsto
      (fun M : ℕ ↦ (ε * D ^ 2 / (M : ℝ)) * beta2 M (Δ_T M) D)
      Filter.atTop (nhds (2 * Real.arctan ε)) := by
  have hcont : Continuous (fun x : ℝ ↦ 1 / (1 + x ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x ↦ by positivity)
  have h := (tendsto_riemannSum_seq hcont (mul_pos hε hD) hD hΔ).const_mul ε
  have hlim :
      ε * ((1 / (ε * D / D)) * ∫ x in -(ε * D / D)..(ε * D / D), 1 / (1 + x ^ 2)) =
        2 * Real.arctan ε := by
    rw [mul_div_cancel_right₀ ε hD.ne', integral_inv_one_add_sq]
    field_simp [hε.ne']
  rw [hlim] at h
  refine h.congr fun M ↦ ?_
  rw [beta2_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : 1 + ((m : ℝ) * Δ_T M / D) ^ 2 ≠ 0 := by positivity
  have h2 : D ^ 2 + (m : ℝ) ^ 2 * (Δ_T M) ^ 2 ≠ 0 := by positivity
  field_simp [hD.ne', h1, h2]

/-- General-sequence Riemann-sum convergence for $\beta_3$: as $M \to \infty$ with
$M \Delta_T(M) \to \epsilon D$ ($\epsilon > 0$, $D > 0$),
$\frac{\epsilon D^6}{M} \beta_3(M, \Delta_T(M), D) \to \frac{1}{4}\left(3\arctan(\epsilon) +
\frac{\epsilon(3\epsilon^2 + 5)}{(1 + \epsilon^2)^2}\right)$. -/
theorem tendsto_scaled_beta3_seq {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D))) :
    Filter.Tendsto
      (fun M : ℕ ↦ (ε * D ^ 6 / (M : ℝ)) * beta3 M (Δ_T M) D)
      Filter.atTop
      (nhds ((1 / 4) * (3 * Real.arctan ε + ε * (3 * ε ^ 2 + 5) / (1 + ε ^ 2) ^ 2))) := by
  have hcont : Continuous (fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 3) :=
    continuous_const.div ((continuous_const.add (continuous_id.pow 2)).pow 3)
      (fun x ↦ by positivity)
  have h := (tendsto_riemannSum_seq hcont (mul_pos hε hD) hD hΔ).const_mul ε
  have hlim :
      ε * ((1 / (ε * D / D)) * ∫ x in -(ε * D / D)..(ε * D / D), 1 / (1 + x ^ 2) ^ 3) =
        (1 / 4) * (3 * Real.arctan ε + ε * (3 * ε ^ 2 + 5) / (1 + ε ^ 2) ^ 2) := by
    rw [mul_div_cancel_right₀ ε hD.ne', integral_inv_one_add_sq_cube]
    field_simp [hε.ne']
  rw [hlim] at h
  refine h.congr fun M ↦ ?_
  rw [beta3_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : 1 + ((m : ℝ) * Δ_T M / D) ^ 2 ≠ 0 := by positivity
  have h2 : D ^ 2 + (m : ℝ) ^ 2 * (Δ_T M) ^ 2 ≠ 0 := by positivity
  field_simp [hD.ne', h1, h2]

/-- General-sequence Riemann-sum convergence for $\beta_4$: as $M \to \infty$ with
$M \Delta_T(M) \to \epsilon D$ ($\epsilon > 0$, $D > 0$),
$\frac{\epsilon D^4 \Delta_T(M)^2}{M} \beta_4(M, \Delta_T(M), D) \to
\frac{1}{4}\left(\arctan(\epsilon) + \frac{\epsilon(\epsilon^2 - 1)}{(1 + \epsilon^2)^2}\right)$. -/
theorem tendsto_scaled_beta4_seq {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D))) :
    Filter.Tendsto
      (fun M : ℕ ↦ (ε * D ^ 4 * (Δ_T M) ^ 2 / (M : ℝ)) * beta4 M (Δ_T M) D)
      Filter.atTop
      (nhds ((1 / 4) * (Real.arctan ε + ε * (ε ^ 2 - 1) / (1 + ε ^ 2) ^ 2))) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2) ^ 3) :=
    (continuous_id.pow 2).div ((continuous_const.add (continuous_id.pow 2)).pow 3)
      (fun x ↦ by positivity)
  have h := (tendsto_riemannSum_seq hcont (mul_pos hε hD) hD hΔ).const_mul ε
  have hlim :
      ε * ((1 / (ε * D / D)) * ∫ x in -(ε * D / D)..(ε * D / D), x ^ 2 / (1 + x ^ 2) ^ 3) =
        (1 / 4) * (Real.arctan ε + ε * (ε ^ 2 - 1) / (1 + ε ^ 2) ^ 2) := by
    rw [mul_div_cancel_right₀ ε hD.ne', integral_sq_div_one_add_sq_cube]
    field_simp [hε.ne']
  rw [hlim] at h
  refine h.congr fun M ↦ ?_
  rw [beta4_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : 1 + ((m : ℝ) * Δ_T M / D) ^ 2 ≠ 0 := by positivity
  have h2 : D ^ 2 + (m : ℝ) ^ 2 * (Δ_T M) ^ 2 ≠ 0 := by positivity
  field_simp [hD.ne', h1, h2]

private lemma tendsto_mul_fixed_spacing (D ε : ℝ) :
    Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * (ε * D / (M : ℝ))) Filter.atTop (nhds (ε * D)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hM']

/-- Fixed-aperture Riemann-sum convergence for $\beta_0$ with $\Delta_T(M) = \epsilon D / M$. -/
theorem tendsto_scaled_beta0 {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    Filter.Tendsto
      (fun M : ℕ ↦ (ε * D ^ 4 / (M : ℝ)) * beta0 M (ε * D / (M : ℝ)) D)
      Filter.atTop (nhds (Real.arctan ε + ε / (1 + ε ^ 2))) :=
  tendsto_scaled_beta0_seq hD hε (tendsto_mul_fixed_spacing D ε)

/-- Fixed-aperture Riemann-sum convergence for $\beta_1$ with $\Delta_T(M) = \epsilon D / M$. -/
theorem tendsto_scaled_beta1 {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    Filter.Tendsto
      (fun M : ℕ ↦ (ε ^ 3 * D ^ 4 / (M : ℝ) ^ 3) * beta1 M (ε * D / (M : ℝ)) D)
      Filter.atTop (nhds (Real.arctan ε - ε / (1 + ε ^ 2))) := by
  refine (tendsto_scaled_beta1_seq hD hε (tendsto_mul_fixed_spacing D ε)).congr fun M ↦ ?_
  ring

/-- Fixed-aperture Riemann-sum convergence for $\beta_2$ with $\Delta_T(M) = \epsilon D / M$. -/
theorem tendsto_scaled_beta2 {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    Filter.Tendsto
      (fun M : ℕ ↦ (ε * D ^ 2 / (M : ℝ)) * beta2 M (ε * D / (M : ℝ)) D)
      Filter.atTop (nhds (2 * Real.arctan ε)) :=
  tendsto_scaled_beta2_seq hD hε (tendsto_mul_fixed_spacing D ε)

/-- Fixed-aperture Riemann-sum convergence for $\beta_3$ with $\Delta_T(M) = \epsilon D / M$. -/
theorem tendsto_scaled_beta3 {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    Filter.Tendsto
      (fun M : ℕ ↦ (ε * D ^ 6 / (M : ℝ)) * beta3 M (ε * D / (M : ℝ)) D)
      Filter.atTop
      (nhds ((1 / 4) * (3 * Real.arctan ε + ε * (3 * ε ^ 2 + 5) / (1 + ε ^ 2) ^ 2))) :=
  tendsto_scaled_beta3_seq hD hε (tendsto_mul_fixed_spacing D ε)

/-- Fixed-aperture Riemann-sum convergence for $\beta_4$ with $\Delta_T(M) = \epsilon D / M$. -/
theorem tendsto_scaled_beta4 {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    Filter.Tendsto
      (fun M : ℕ ↦ (ε ^ 3 * D ^ 6 / (M : ℝ) ^ 3) * beta4 M (ε * D / (M : ℝ)) D)
      Filter.atTop
      (nhds ((1 / 4) * (Real.arctan ε + ε * (ε ^ 2 - 1) / (1 + ε ^ 2) ^ 2))) := by
  refine (tendsto_scaled_beta4_seq hD hε (tendsto_mul_fixed_spacing D ε)).congr fun M ↦ ?_
  ring

/-! ### Asymptotic eigenvalue convergence (Lemmas III.1, III.2, and III.3) -/

private lemma approxEig3x3Vec_eq_mul_one (η lam : ℝ) (M : ℕ) (D ε : ℝ) (i : Fin 3) :
    approxEig3x3Vec η lam M D ε i = (M : ℝ) * approxEig3x3Vec η lam 1 D ε i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      approxEig3x3Vec_zero, approxEig3x3Vec_one, approxEig3x3Vec_two,
      approxEig3x3First_def, approxEig3x3Second_def, approxEig3x3Third_def, Nat.cast_one] <;>
    ring

private lemma approxEig3x2Vec_eq_mul_one (η lam : ℝ) (M : ℕ) (D ε : ℝ) (i : Fin 3) :
    approxEig3x2Vec η lam M D ε i = (M : ℝ) * approxEig3x2Vec η lam 1 D ε i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      approxEig3x2Vec_zero, approxEig3x2Vec_one, approxEig3x2Vec_two,
      approxEig3x2First_def, approxEig3x2Second_def, approxEig3x2Third_def, Nat.cast_one] <;>
    ring

private lemma approxEig2x2Vec_eq_mul_one (η lam : ℝ) (M : ℕ) (D ε : ℝ) (i : Fin 2) :
    approxEig2x2Vec η lam M D ε i = (M : ℝ) * approxEig2x2Vec η lam 1 D ε i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, approxEig2x2Vec_zero, approxEig2x2Vec_one,
      approxEig2x2First_def, approxEig2x2Second_def, Nat.cast_one] <;>
    ring

private lemma approxEig3x3Vec_one_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (i : Fin 3) :
    0 < approxEig3x3Vec η lam 1 D ε i := by
  fin_cases i
  · simp only [Fin.zero_eta, approxEig3x3Vec_zero]
    exact approxEig3x3First_pos hη hlam le_rfl hD hε
  · simp only [Fin.mk_one, approxEig3x3Vec_one]
    exact approxEig3x3Second_pos hη hlam le_rfl hD hε
  · simp only [Fin.reduceFinMk, approxEig3x3Vec_two]
    exact approxEig3x3Third_pos hη hlam le_rfl hD hε

private lemma approxEig3x2Vec_one_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (i : Fin 3) :
    0 < approxEig3x2Vec η lam 1 D ε i := by
  fin_cases i
  · simp only [Fin.zero_eta, approxEig3x2Vec_zero]
    exact approxEig3x2First_pos hη hlam le_rfl hD hε
  · simp only [Fin.mk_one, approxEig3x2Vec_one]
    exact approxEig3x2Second_pos hη hlam le_rfl hD hε
  · simp only [Fin.reduceFinMk, approxEig3x2Vec_two]
    exact approxEig3x2Third_pos hη hlam le_rfl hD hε

private lemma approxEig2x2Vec_one_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (i : Fin 2) :
    0 < approxEig2x2Vec η lam 1 D ε i := by
  fin_cases i
  · simp only [Fin.zero_eta, approxEig2x2Vec_zero]
    exact approxEig2x2First_pos hη hlam le_rfl hD hε
  · simp only [Fin.mk_one, approxEig2x2Vec_one]
    exact approxEig2x2Second_pos hη hlam le_rfl hD hε

private lemma tendsto_inv_mul_sub_of_tendsto {g a : ℕ → ℝ} {c : ℝ}
    (hg : Filter.Tendsto (fun M : ℕ ↦ (1 / (M : ℝ)) * g M) Filter.atTop (nhds c))
    (ha : ∀ M : ℕ, a M = (M : ℝ) * c) :
    Filter.Tendsto (fun M : ℕ ↦ (1 / (M : ℝ)) * (g M - a M)) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun M : ℕ ↦ (1 / (M : ℝ)) * g M - c) Filter.atTop (nhds 0) := by
    simpa using hg.sub_const c
  refine h0.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ha M]; field_simp [hM']

private lemma tendsto_div_of_tendsto {g a : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hg : Filter.Tendsto (fun M : ℕ ↦ (1 / (M : ℝ)) * g M) Filter.atTop (nhds c))
    (ha : ∀ M : ℕ, a M = (M : ℝ) * c) :
    Filter.Tendsto (fun M : ℕ ↦ g M / a M) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun M : ℕ ↦ ((1 / (M : ℝ)) * g M) / c) Filter.atTop (nhds 1) := by
    simpa [div_self hc] using hg.div_const c
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ha M]; field_simp [hM', hc]

/-- Per-element limit of the $(3, 3)$ Gramian eigenvalues: as $M \to \infty$ with
$M \Delta_T(M) \to \epsilon D$, $\frac{1}{M} \lambda_{i+1}(\mathbf{W}^{3 \times 3})$ converges
to the unit-scaled continuum eigenvalue approximation. -/
theorem tendsto_inv_mul_gramian3x3Diag_seq (η lam : ℝ) {D ε : ℝ}
    (hD : 0 < D) (hε : 0 < ε) {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D)))
    (i : Fin 3) :
    Filter.Tendsto
      (fun M : ℕ ↦ (1 / (M : ℝ)) * gramian3x3Diag M η lam (Δ_T M) D i)
      Filter.atTop (nhds (approxEig3x3Vec η lam 1 D ε i)) := by
  have hD_ne : D ≠ 0 := hD.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have h1 : 1 + ε ^ 2 ≠ 0 := by positivity
  have h1' : ε ^ 2 + 1 ≠ 0 := by positivity
  fin_cases i
  · simp only [Fin.zero_eta, gramian3x3Diag_zero, approxEig3x3Vec_zero, approxEig3x3First_def,
      Nat.cast_one]
    have hlim :
        ((η / (2 * lam)) ^ 2 / (ε * D ^ 2)) *
            ((Real.arctan ε + ε / (1 + ε ^ 2)) + (Real.arctan ε - ε / (1 + ε ^ 2))) =
          (η / (2 * lam)) ^ 2 * (2 * 1 / D ^ 2) * (Real.arctan ε / ε) := by
      field_simp [hD_ne, hε_ne]; ring
    rw [← hlim]
    refine (((tendsto_scaled_beta0_seq hD hε hΔ).add
      (tendsto_scaled_beta1_seq hD hε hΔ)).const_mul ((η / (2 * lam)) ^ 2 / (ε * D ^ 2))).congr
      fun M ↦ ?_
    field_simp [hD_ne, hε_ne]
  · simp only [Fin.mk_one, gramian3x3Diag_one, approxEig3x3Vec_one, approxEig3x3Second_def,
      Nat.cast_one]
    have hlim :
        ((η / (2 * lam)) ^ 2 / (ε * D ^ 2)) * (Real.arctan ε + ε / (1 + ε ^ 2)) =
          (η / (2 * lam)) ^ 2 * (1 / D ^ 2) * (Real.arctan ε / ε + 1 / (ε ^ 2 + 1)) := by
      field_simp [hD_ne, hε_ne, h1, h1']; ring
    rw [← hlim]
    refine ((tendsto_scaled_beta0_seq hD hε hΔ).const_mul
      ((η / (2 * lam)) ^ 2 / (ε * D ^ 2))).congr fun M ↦ ?_
    field_simp [hD_ne, hε_ne]
  · simp only [Fin.reduceFinMk, gramian3x3Diag_two, approxEig3x3Vec_two, approxEig3x3Third_def,
      Nat.cast_one]
    have hlim :
        ((η / (2 * lam)) ^ 2 / (ε * D ^ 2)) * (Real.arctan ε - ε / (1 + ε ^ 2)) =
          (η / (2 * lam)) ^ 2 * (1 / D ^ 2) * (Real.arctan ε / ε - 1 / (ε ^ 2 + 1)) := by
      field_simp [hD_ne, hε_ne, h1, h1']; ring
    rw [← hlim]
    refine ((tendsto_scaled_beta1_seq hD hε hΔ).const_mul
      ((η / (2 * lam)) ^ 2 / (ε * D ^ 2))).congr fun M ↦ ?_
    field_simp [hD_ne, hε_ne]

/-- Per-element limit of the $(3, 2)$ Gramian eigenvalues: as $M \to \infty$ with
$M \Delta_T(M) \to \epsilon D$, $\frac{1}{M} \lambda_{i+1}(\mathbf{W}^{3 \times 2})$ converges
to the unit-scaled continuum eigenvalue approximation. -/
theorem tendsto_inv_mul_gramian3x2Diag_seq (η lam : ℝ) {D ε : ℝ}
    (hD : 0 < D) (hε : 0 < ε) {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D)))
    (i : Fin 3) :
    Filter.Tendsto
      (fun M : ℕ ↦ (1 / (M : ℝ)) * gramian3x2Diag M η lam (Δ_T M) D i)
      Filter.atTop (nhds (approxEig3x2Vec η lam 1 D ε i)) := by
  have hD_ne : D ≠ 0 := hD.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have h1 : 1 + ε ^ 2 ≠ 0 := by positivity
  have h1' : ε ^ 2 + 1 ≠ 0 := by positivity
  fin_cases i
  · simp only [Fin.zero_eta, gramian3x2Diag_zero, approxEig3x2Vec_zero, approxEig3x2First_def,
      Nat.cast_one]
    have hlim :
        ((η / (2 * lam)) ^ 2 / (ε * D ^ 2)) * (2 * Real.arctan ε) =
          (η / (2 * lam)) ^ 2 * (2 * 1 / D ^ 2) * (Real.arctan ε / ε) := by
      field_simp [hD_ne, hε_ne]
    rw [← hlim]
    refine ((tendsto_scaled_beta2_seq hD hε hΔ).const_mul
      ((η / (2 * lam)) ^ 2 / (ε * D ^ 2))).congr fun M ↦ ?_
    field_simp [hD_ne, hε_ne]
  · simp only [Fin.mk_one, gramian3x2Diag_one, approxEig3x2Vec_one, approxEig3x2Second_def,
      Nat.cast_one]
    have hlim :
        ((η / (2 * lam)) ^ 2 / (ε * D ^ 2)) *
            ((1 / 4) * (3 * Real.arctan ε + ε * (3 * ε ^ 2 + 5) / (1 + ε ^ 2) ^ 2)) =
          (η / (2 * lam)) ^ 2 * (1 / (4 * D ^ 2)) *
            (3 * Real.arctan ε / ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2) := by
      field_simp [hD_ne, hε_ne, h1, h1']; ring
    rw [← hlim]
    refine ((tendsto_scaled_beta3_seq hD hε hΔ).const_mul
      ((η / (2 * lam)) ^ 2 / (ε * D ^ 2))).congr fun M ↦ ?_
    field_simp [hD_ne, hε_ne]
  · simp only [Fin.reduceFinMk, gramian3x2Diag_two, approxEig3x2Vec_two, approxEig3x2Third_def,
      Nat.cast_one]
    have hlim :
        ((η / (2 * lam)) ^ 2 / (ε * D ^ 2)) *
            ((1 / 4) * (Real.arctan ε + ε * (ε ^ 2 - 1) / (1 + ε ^ 2) ^ 2)) =
          (η / (2 * lam)) ^ 2 * (1 / (4 * D ^ 2)) *
            (Real.arctan ε / ε + (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2) := by
      field_simp [hD_ne, hε_ne, h1, h1']; ring
    rw [← hlim]
    refine ((tendsto_scaled_beta4_seq hD hε hΔ).const_mul
      ((η / (2 * lam)) ^ 2 / (ε * D ^ 2))).congr fun M ↦ ?_
    field_simp [hD_ne, hε_ne]

/-- Per-element limit of the $(2, 2)$ Gramian eigenvalues: as $M \to \infty$ with
$M \Delta_T(M) \to \epsilon D$, $\frac{1}{M} \lambda_{i+1}(\mathbf{W}^{2 \times 2})$ converges
to the unit-scaled continuum eigenvalue approximation. -/
theorem tendsto_inv_mul_gramian2x2Diag_seq (η lam : ℝ) {D ε : ℝ}
    (hD : 0 < D) (hε : 0 < ε) {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D)))
    (i : Fin 2) :
    Filter.Tendsto
      (fun M : ℕ ↦ (1 / (M : ℝ)) * gramian2x2Diag M η lam (Δ_T M) D i)
      Filter.atTop (nhds (approxEig2x2Vec η lam 1 D ε i)) := by
  fin_cases i
  · simpa [gramian2x2Diag_zero, approxEig2x2Vec_zero, ← approxEig3x2First_eq_approxEig2x2First]
      using tendsto_inv_mul_gramian3x2Diag_seq η lam hD hε hΔ 0
  · simpa [gramian2x2Diag_one, approxEig2x2Vec_one, ← approxEig3x2Second_eq_approxEig2x2Second]
      using tendsto_inv_mul_gramian3x2Diag_seq η lam hD hε hΔ 1

/-- Normalized-difference convergence of Lemma III.1 for general sequences: as $M \to \infty$ with
$M \Delta_T(M) \to \epsilon D$,
$\frac{1}{M} (\lambda_{i+1}(\mathbf{W}^{3 \times 3}) - \lambda_{i+1}^{3 \times 3}(\epsilon))
\to 0$. -/
theorem tendsto_gramian3x3Diag_sub_approxEig3x3Vec_seq (η lam : ℝ) {D ε : ℝ}
    (hD : 0 < D) (hε : 0 < ε) {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D)))
    (i : Fin 3) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (1 / (M : ℝ)) *
          (gramian3x3Diag M η lam (Δ_T M) D i - approxEig3x3Vec η lam M D ε i))
      Filter.atTop (nhds 0) :=
  tendsto_inv_mul_sub_of_tendsto (tendsto_inv_mul_gramian3x3Diag_seq η lam hD hε hΔ i)
    (fun M ↦ approxEig3x3Vec_eq_mul_one η lam M D ε i)

/-- Normalized-difference convergence of Lemma III.2 for general sequences: as $M \to \infty$ with
$M \Delta_T(M) \to \epsilon D$,
$\frac{1}{M} (\lambda_{i+1}(\mathbf{W}^{3 \times 2}) - \lambda_{i+1}^{3 \times 2}(\epsilon))
\to 0$. -/
theorem tendsto_gramian3x2Diag_sub_approxEig3x2Vec_seq (η lam : ℝ) {D ε : ℝ}
    (hD : 0 < D) (hε : 0 < ε) {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D)))
    (i : Fin 3) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (1 / (M : ℝ)) *
          (gramian3x2Diag M η lam (Δ_T M) D i - approxEig3x2Vec η lam M D ε i))
      Filter.atTop (nhds 0) :=
  tendsto_inv_mul_sub_of_tendsto (tendsto_inv_mul_gramian3x2Diag_seq η lam hD hε hΔ i)
    (fun M ↦ approxEig3x2Vec_eq_mul_one η lam M D ε i)

/-- Normalized-difference convergence of Lemma III.3 for general sequences: as $M \to \infty$ with
$M \Delta_T(M) \to \epsilon D$,
$\frac{1}{M} (\lambda_{i+1}(\mathbf{W}^{2 \times 2}) - \lambda_{i+1}^{2 \times 2}(\epsilon))
\to 0$. -/
theorem tendsto_gramian2x2Diag_sub_approxEig2x2Vec_seq (η lam : ℝ) {D ε : ℝ}
    (hD : 0 < D) (hε : 0 < ε) {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D)))
    (i : Fin 2) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (1 / (M : ℝ)) *
          (gramian2x2Diag M η lam (Δ_T M) D i - approxEig2x2Vec η lam M D ε i))
      Filter.atTop (nhds 0) :=
  tendsto_inv_mul_sub_of_tendsto (tendsto_inv_mul_gramian2x2Diag_seq η lam hD hε hΔ i)
    (fun M ↦ approxEig2x2Vec_eq_mul_one η lam M D ε i)

/-- Relative-ratio convergence of Lemma III.1 for general sequences: when $\eta, \lambda \ne 0$,
$D, \epsilon > 0$, and $M \Delta_T(M) \to \epsilon D$,
$\lambda_{i+1}(\mathbf{W}^{3 \times 3}) / \lambda_{i+1}^{3 \times 3}(\epsilon) \to 1$. -/
theorem tendsto_gramian3x3Diag_div_approxEig3x3Vec_seq {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D)))
    (i : Fin 3) :
    Filter.Tendsto
      (fun M : ℕ ↦ gramian3x3Diag M η lam (Δ_T M) D i / approxEig3x3Vec η lam M D ε i)
      Filter.atTop (nhds 1) :=
  tendsto_div_of_tendsto (approxEig3x3Vec_one_pos hη hlam hD hε i).ne'
    (tendsto_inv_mul_gramian3x3Diag_seq η lam hD hε hΔ i)
    (fun M ↦ approxEig3x3Vec_eq_mul_one η lam M D ε i)

/-- Relative-ratio convergence of Lemma III.2 for general sequences: when $\eta, \lambda \ne 0$,
$D, \epsilon > 0$, and $M \Delta_T(M) \to \epsilon D$,
$\lambda_{i+1}(\mathbf{W}^{3 \times 2}) / \lambda_{i+1}^{3 \times 2}(\epsilon) \to 1$. -/
theorem tendsto_gramian3x2Diag_div_approxEig3x2Vec_seq {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D)))
    (i : Fin 3) :
    Filter.Tendsto
      (fun M : ℕ ↦ gramian3x2Diag M η lam (Δ_T M) D i / approxEig3x2Vec η lam M D ε i)
      Filter.atTop (nhds 1) :=
  tendsto_div_of_tendsto (approxEig3x2Vec_one_pos hη hlam hD hε i).ne'
    (tendsto_inv_mul_gramian3x2Diag_seq η lam hD hε hΔ i)
    (fun M ↦ approxEig3x2Vec_eq_mul_one η lam M D ε i)

/-- Relative-ratio convergence of Lemma III.3 for general sequences: when $\eta, \lambda \ne 0$,
$D, \epsilon > 0$, and $M \Delta_T(M) \to \epsilon D$,
$\lambda_{i+1}(\mathbf{W}^{2 \times 2}) / \lambda_{i+1}^{2 \times 2}(\epsilon) \to 1$. -/
theorem tendsto_gramian2x2Diag_div_approxEig2x2Vec_seq {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D)))
    (i : Fin 2) :
    Filter.Tendsto
      (fun M : ℕ ↦ gramian2x2Diag M η lam (Δ_T M) D i / approxEig2x2Vec η lam M D ε i)
      Filter.atTop (nhds 1) :=
  tendsto_div_of_tendsto (approxEig2x2Vec_one_pos hη hlam hD hε i).ne'
    (tendsto_inv_mul_gramian2x2Diag_seq η lam hD hε hΔ i)
    (fun M ↦ approxEig2x2Vec_eq_mul_one η lam M D ε i)

/-! ### Fixed-aperture specializations ($\Delta_T(M) = \epsilon D / M$) -/

/-- Fixed-aperture normalized-difference convergence for the $(3, 3)$ Gramian eigenvalues. -/
theorem tendsto_gramian3x3Diag_sub_approxEig3x3Vec (η lam : ℝ) {D ε : ℝ}
    (hD : 0 < D) (hε : 0 < ε) (i : Fin 3) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (1 / (M : ℝ)) *
          (gramian3x3Diag M η lam (ε * D / (M : ℝ)) D i - approxEig3x3Vec η lam M D ε i))
      Filter.atTop (nhds 0) :=
  tendsto_gramian3x3Diag_sub_approxEig3x3Vec_seq η lam hD hε (tendsto_mul_fixed_spacing D ε) i

/-- Fixed-aperture normalized-difference convergence for the $(3, 2)$ Gramian eigenvalues. -/
theorem tendsto_gramian3x2Diag_sub_approxEig3x2Vec (η lam : ℝ) {D ε : ℝ}
    (hD : 0 < D) (hε : 0 < ε) (i : Fin 3) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (1 / (M : ℝ)) *
          (gramian3x2Diag M η lam (ε * D / (M : ℝ)) D i - approxEig3x2Vec η lam M D ε i))
      Filter.atTop (nhds 0) :=
  tendsto_gramian3x2Diag_sub_approxEig3x2Vec_seq η lam hD hε (tendsto_mul_fixed_spacing D ε) i

/-- Fixed-aperture normalized-difference convergence for the $(2, 2)$ Gramian eigenvalues. -/
theorem tendsto_gramian2x2Diag_sub_approxEig2x2Vec (η lam : ℝ) {D ε : ℝ}
    (hD : 0 < D) (hε : 0 < ε) (i : Fin 2) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (1 / (M : ℝ)) *
          (gramian2x2Diag M η lam (ε * D / (M : ℝ)) D i - approxEig2x2Vec η lam M D ε i))
      Filter.atTop (nhds 0) :=
  tendsto_gramian2x2Diag_sub_approxEig2x2Vec_seq η lam hD hε (tendsto_mul_fixed_spacing D ε) i

/-- Fixed-aperture relative-ratio convergence for the $(3, 3)$ Gramian eigenvalues. -/
theorem tendsto_gramian3x3Diag_div_approxEig3x3Vec {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (i : Fin 3) :
    Filter.Tendsto
      (fun M : ℕ ↦ gramian3x3Diag M η lam (ε * D / (M : ℝ)) D i / approxEig3x3Vec η lam M D ε i)
      Filter.atTop (nhds 1) :=
  tendsto_gramian3x3Diag_div_approxEig3x3Vec_seq hη hlam hD hε (tendsto_mul_fixed_spacing D ε) i

/-- Fixed-aperture relative-ratio convergence for the $(3, 2)$ Gramian eigenvalues. -/
theorem tendsto_gramian3x2Diag_div_approxEig3x2Vec {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (i : Fin 3) :
    Filter.Tendsto
      (fun M : ℕ ↦ gramian3x2Diag M η lam (ε * D / (M : ℝ)) D i / approxEig3x2Vec η lam M D ε i)
      Filter.atTop (nhds 1) :=
  tendsto_gramian3x2Diag_div_approxEig3x2Vec_seq hη hlam hD hε (tendsto_mul_fixed_spacing D ε) i

/-- Fixed-aperture relative-ratio convergence for the $(2, 2)$ Gramian eigenvalues. -/
theorem tendsto_gramian2x2Diag_div_approxEig2x2Vec {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (i : Fin 2) :
    Filter.Tendsto
      (fun M : ℕ ↦ gramian2x2Diag M η lam (ε * D / (M : ℝ)) D i / approxEig2x2Vec η lam M D ε i)
      Filter.atTop (nhds 1) :=
  tendsto_gramian2x2Diag_div_approxEig2x2Vec_seq hη hlam hD hε (tendsto_mul_fixed_spacing D ε) i

end Papers.arxiv_2311_18334

end
