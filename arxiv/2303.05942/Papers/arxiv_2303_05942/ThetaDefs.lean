module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jacobi Theta Functions: Series Definitions, Lattice Bridges, and Addition Identities

Section 2 definitions of the four Jacobi theta functions $\theta_1, \theta_2, \theta_3, \theta_4$
in both nome coordinates $(z, q)$ (`theta1`–`theta4`) and lattice coordinates $(z \mid \tau)$
(`theta1Tau`–`theta4Tau`), together with their trigonometric cosine/sine series forms,
real-axis specializations (`theta2Real`, `theta3Real`, `theta4Real`) bridged to `Real.jacobiTheta₃`,
`Real.jacobiTheta₄`, and `Real.gaussianLatticeSum`, bridges to Mathlib's `jacobiTheta₂`, Lawden's
product identity (\ref{Lawden19}), and Landen's nome-squaring identity (\cite[20.7.12]{NIST}).

## Main declarations

* `Papers.«arxiv-2303.05942».theta1`, `theta2`, `theta3`, `theta4`: Jacobi theta functions in
  $(z, q)$.
* `Papers.«arxiv-2303.05942».theta1Tau`, `theta2Tau`, `theta3Tau`, `theta4Tau`,
  `theta1DerivTau`: lattice-parameter Jacobi theta functions $\theta_j(z \mid \tau)$ and the
  $z$-derivative $\theta_1'(z \mid \tau)$.
* `Papers.«arxiv-2303.05942».theta2Real`, `theta3Real`, `theta4Real`: positive-imaginary-axis
  real theta values $\theta_j(0, e^{-\pi c})$.
* `Papers.«arxiv-2303.05942».theta1_eq_two_tsum_sin`, `theta2_eq_two_tsum_cos`,
  `theta3_eq_one_add_two_tsum_cos`, `theta3_eq_tsum_cos`, `theta4_eq_one_add_two_tsum_cos`,
  `theta4_eq_tsum_cos`: trigonometric series forms from Section 2.
* `Papers.«arxiv-2303.05942».summable_theta3_term`, `summable_theta1_term`,
  `summable_theta2_term`, `summable_theta4_term`: absolute summability of the defining series.
* `Papers.«arxiv-2303.05942».theta1Tau_eq_jacobiTheta₂`–`theta4Tau_eq_jacobiTheta₂`: bridges to
  Mathlib's two-variable `jacobiTheta₂`.
* `Papers.«arxiv-2303.05942».theta3Tau_mul_theta3Tau_eq_lawden`,
  `Papers.«arxiv-2303.05942».theta3_mul_theta3_eq_lawden`,
  `Papers.«arxiv-2303.05942».theta2Tau_double_mul_theta3Tau_double_eq_landen`,
  `Papers.«arxiv-2303.05942».theta2_sq_mul_theta3_sq_landen`: Lawden's addition identity
  (\ref{Lawden19}) and Landen's product identity (\cite[20.7.12]{NIST}).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.05942`, Section 2,
lines 172–248; plus Lawden (\ref{Lawden19}) at line 1663 and NIST 20.7.12 at lines 1462, 1528).

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Complex Real Filter Topology
open scoped Real

namespace Papers.arxiv_2303_05942

/-! ### 1. Complex Series Definitions in $(z, q)$ and $(z \mid \tau)$ -/

/-- Jacobi theta function $\theta_1(z, q) =
\sum_{n \in \mathbb{Z}} (-1)^{n - 1/2} q^{(n + 1/2)^2} e^{i(2n+1)z}$. -/
def theta1 (z q : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ ((n : ℂ) - 1 / 2) * q ^ (((n : ℂ) + 1 / 2) ^ 2) *
    Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z)

/-- Unapplied definitional unfolding of `theta1`. -/
theorem theta1_def :
    theta1 = fun z q : ℂ ↦
      ∑' n : ℤ, (-1 : ℂ) ^ ((n : ℂ) - 1 / 2) * q ^ (((n : ℂ) + 1 / 2) ^ 2) *
        Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z) := by rfl

/-- Evaluation of `theta1 z q`. -/
@[simp] theorem theta1_apply (z q : ℂ) :
    theta1 z q =
      ∑' n : ℤ, (-1 : ℂ) ^ ((n : ℂ) - 1 / 2) * q ^ (((n : ℂ) + 1 / 2) ^ 2) *
        Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z) := by rfl

/-- Jacobi theta function $\theta_2(z, q) =
\sum_{n \in \mathbb{Z}} q^{(n + 1/2)^2} e^{i(2n+1)z}$. -/
def theta2 (z q : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ (((n : ℂ) + 1 / 2) ^ 2) * Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z)

/-- Unapplied definitional unfolding of `theta2`. -/
theorem theta2_def :
    theta2 = fun z q : ℂ ↦
      ∑' n : ℤ, q ^ (((n : ℂ) + 1 / 2) ^ 2) * Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z) := by
  rfl

/-- Evaluation of `theta2 z q`. -/
@[simp] theorem theta2_apply (z q : ℂ) :
    theta2 z q =
      ∑' n : ℤ, q ^ (((n : ℂ) + 1 / 2) ^ 2) * Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z) := by
  rfl

/-- Jacobi theta function $\theta_3(z, q) = \sum_{n \in \mathbb{Z}} q^{n^2} e^{2inz}$. -/
def theta3 (z q : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ (n ^ 2).natAbs * Complex.exp (2 * Complex.I * (n : ℂ) * z)

/-- Unapplied definitional unfolding of `theta3`. -/
theorem theta3_def :
    theta3 = fun z q : ℂ ↦
      ∑' n : ℤ, q ^ (n ^ 2).natAbs * Complex.exp (2 * Complex.I * (n : ℂ) * z) := by rfl

/-- Evaluation of `theta3 z q`. -/
@[simp] theorem theta3_apply (z q : ℂ) :
    theta3 z q =
      ∑' n : ℤ, q ^ (n ^ 2).natAbs * Complex.exp (2 * Complex.I * (n : ℂ) * z) := by rfl

/-- Jacobi theta function $\theta_4(z, q) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n^2} e^{2inz}$. -/
def theta4 (z q : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2).natAbs * Complex.exp (2 * Complex.I * (n : ℂ) * z)

/-- Unapplied definitional unfolding of `theta4`. -/
theorem theta4_def :
    theta4 = fun z q : ℂ ↦
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2).natAbs * Complex.exp (2 * Complex.I * (n : ℂ) * z) := by
  rfl

/-- Evaluation of `theta4 z q`. -/
@[simp] theorem theta4_apply (z q : ℂ) :
    theta4 z q =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2).natAbs * Complex.exp (2 * Complex.I * (n : ℂ) * z) := by
  rfl

/-- Lattice-parameter Jacobi theta function $\theta_1(z \mid \tau)$ with $q = e^{i\pi\tau}$ and
$q^{1/4} := e^{i\pi\tau/4}$. -/
def theta1Tau (z τ : ℂ) : ℂ :=
  -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4) *
    ∑' n : ℤ, (-1 : ℂ) ^ n *
      Complex.exp (Real.pi * Complex.I * (n * (n + 1) : ℤ) * τ +
        Complex.I * (2 * (n : ℂ) + 1) * z)

/-- Unapplied definitional unfolding of `theta1Tau`. -/
theorem theta1Tau_def :
    theta1Tau = fun z τ : ℂ ↦
      -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4) *
        ∑' n : ℤ, (-1 : ℂ) ^ n *
          Complex.exp (Real.pi * Complex.I * (n * (n + 1) : ℤ) * τ +
            Complex.I * (2 * (n : ℂ) + 1) * z) := by rfl

/-- Evaluation of `theta1Tau z τ`. -/
@[simp] theorem theta1Tau_apply (z τ : ℂ) :
    theta1Tau z τ =
      -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4) *
        ∑' n : ℤ, (-1 : ℂ) ^ n *
          Complex.exp (Real.pi * Complex.I * (n * (n + 1) : ℤ) * τ +
            Complex.I * (2 * (n : ℂ) + 1) * z) := by rfl

/-- Lattice-parameter Jacobi theta function $\theta_2(z \mid \tau)$ with $q = e^{i\pi\tau}$ and
$q^{1/4} := e^{i\pi\tau/4}$. -/
def theta2Tau (z τ : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * τ / 4) *
    ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (n * (n + 1) : ℤ) * τ +
      Complex.I * (2 * (n : ℂ) + 1) * z)

/-- Unapplied definitional unfolding of `theta2Tau`. -/
theorem theta2Tau_def :
    theta2Tau = fun z τ : ℂ ↦
      Complex.exp (Real.pi * Complex.I * τ / 4) *
        ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (n * (n + 1) : ℤ) * τ +
          Complex.I * (2 * (n : ℂ) + 1) * z) := by rfl

/-- Evaluation of `theta2Tau z τ`. -/
@[simp] theorem theta2Tau_apply (z τ : ℂ) :
    theta2Tau z τ =
      Complex.exp (Real.pi * Complex.I * τ / 4) *
        ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (n * (n + 1) : ℤ) * τ +
          Complex.I * (2 * (n : ℂ) + 1) * z) := by rfl

/-- Lattice-parameter Jacobi theta function $\theta_3(z \mid \tau) = \theta_3(z, e^{i\pi\tau})$. -/
def theta3Tau (z τ : ℂ) : ℂ :=
  theta3 z (Complex.exp (Real.pi * Complex.I * τ))

/-- Unapplied definitional unfolding of `theta3Tau`. -/
theorem theta3Tau_def :
    theta3Tau = fun z τ : ℂ ↦ theta3 z (Complex.exp (Real.pi * Complex.I * τ)) := by rfl

/-- Evaluation of `theta3Tau`. -/
@[simp] theorem theta3Tau_apply (z τ : ℂ) :
    theta3Tau z τ = theta3 z (Complex.exp (Real.pi * Complex.I * τ)) := by rfl

/-- Lattice-parameter Jacobi theta function $\theta_4(z \mid \tau) = \theta_4(z, e^{i\pi\tau})$. -/
def theta4Tau (z τ : ℂ) : ℂ :=
  theta4 z (Complex.exp (Real.pi * Complex.I * τ))

/-- Unapplied definitional unfolding of `theta4Tau`. -/
theorem theta4Tau_def :
    theta4Tau = fun z τ : ℂ ↦ theta4 z (Complex.exp (Real.pi * Complex.I * τ)) := by rfl

/-- Evaluation of `theta4Tau`. -/
@[simp] theorem theta4Tau_apply (z τ : ℂ) :
    theta4Tau z τ = theta4 z (Complex.exp (Real.pi * Complex.I * τ)) := by rfl

/-- Derivative $\theta_1'(z \mid \tau) := \frac{\partial}{\partial z} \theta_1(z \mid \tau)$. -/
def theta1DerivTau (z τ : ℂ) : ℂ :=
  deriv (fun w : ℂ ↦ theta1Tau w τ) z

/-- Unapplied definitional unfolding of `theta1DerivTau`. -/
theorem theta1DerivTau_def :
    theta1DerivTau = fun z τ : ℂ ↦ deriv (fun w : ℂ ↦ theta1Tau w τ) z := by rfl

/-- Evaluation of `theta1DerivTau z τ`. -/
@[simp] theorem theta1DerivTau_apply (z τ : ℂ) :
    theta1DerivTau z τ = deriv (fun w : ℂ ↦ theta1Tau w τ) z := by rfl

/-- Real positive-imaginary-axis theta value $\theta_2(0, e^{-\pi c})$. -/
def theta2Real (c : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-c * Real.pi * ((n : ℝ) + 1 / 2) ^ 2)

/-- Unapplied definitional unfolding of `theta2Real`. -/
theorem theta2Real_def :
    theta2Real = fun c : ℝ ↦ ∑' n : ℤ, Real.exp (-c * Real.pi * ((n : ℝ) + 1 / 2) ^ 2) := by rfl

/-- Evaluation of `theta2Real c`. -/
@[simp] theorem theta2Real_apply (c : ℝ) :
    theta2Real c = ∑' n : ℤ, Real.exp (-c * Real.pi * ((n : ℝ) + 1 / 2) ^ 2) := by rfl

/-- Real positive-imaginary-axis theta value $\theta_3(0, e^{-\pi c})$, identified with
`Real.jacobiTheta₃ c`. -/
def theta3Real (c : ℝ) : ℝ := Real.jacobiTheta₃ c

/-- Unapplied definitional unfolding of `theta3Real`. -/
theorem theta3Real_def : theta3Real = Real.jacobiTheta₃ := by rfl

/-- Evaluation of `theta3Real`. -/
@[simp] theorem theta3Real_apply (c : ℝ) : theta3Real c = Real.jacobiTheta₃ c := by rfl

/-- Real positive-imaginary-axis theta value $\theta_4(0, e^{-\pi c})$, identified with
`Real.jacobiTheta₄ c`. -/
def theta4Real (c : ℝ) : ℝ := Real.jacobiTheta₄ c

/-- Unapplied definitional unfolding of `theta4Real`. -/
theorem theta4Real_def : theta4Real = Real.jacobiTheta₄ := by rfl

/-- Evaluation of `theta4Real`. -/
@[simp] theorem theta4Real_apply (c : ℝ) : theta4Real c = Real.jacobiTheta₄ c := by rfl

/-! ### 2. Exponent Algebra and Absolute Summability -/

private lemma int_mul_add_one_nonneg (n : ℤ) : 0 ≤ n * (n + 1) := by
  rcases le_total 0 n with hn | hn
  · positivity
  · have : n + 1 ≤ 0 ∨ n = 0 := by omega
    rcases this with h1 | rfl
    · exact mul_nonneg_of_nonpos_of_nonpos hn h1
    · simp

private lemma natAbs_mul_add_one_eq (n : ℤ) :
    ((n * (n + 1)).natAbs : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
  have h : ((n * (n + 1)).natAbs : ℤ) = n * (n + 1) :=
    Int.natAbs_of_nonneg (int_mul_add_one_nonneg n)
  have h' := congrArg (Int.cast (R := ℂ)) h
  simpa using h'

private lemma natAbs_mul_add_one_real (n : ℤ) :
    ((n * (n + 1)).natAbs : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
  have h : ((n * (n + 1)).natAbs : ℤ) = n * (n + 1) :=
    Int.natAbs_of_nonneg (int_mul_add_one_nonneg n)
  have h' := congrArg (Int.cast (R := ℝ)) h
  simpa using h'

private lemma natAbs_sq_eq (n : ℤ) : (n ^ 2).natAbs = n.natAbs ^ 2 :=
  Int.natAbs_pow n 2

private lemma natAbs_sq_cast_real (n : ℤ) : ((n ^ 2).natAbs : ℝ) = (n : ℝ) ^ 2 := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (sq_nonneg n), Int.cast_pow]

private lemma natAbs_sq_cast_complex (n : ℤ) : ((n ^ 2).natAbs : ℂ) = (n : ℂ) ^ 2 := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (sq_nonneg n), Int.cast_pow]

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma neg_one_cpow_int_sub_half (n : ℤ) :
    (-1 : ℂ) ^ ((n : ℂ) - 1 / 2) = (-1 : ℂ) ^ n * (-Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
  rw [show (Real.pi : ℂ) * Complex.I * ((n : ℂ) - 1 / 2) =
      (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + (-(Real.pi / 2 : ℂ) * Complex.I) by ring]
  rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [show -(Real.pi / 2 : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

private lemma cpow_add_half_sq (q : ℂ) (n : ℤ) :
    q ^ (((n : ℂ) + 1 / 2) ^ 2) = q ^ (1 / 4 : ℂ) * q ^ (n * (n + 1)).natAbs := by
  by_cases hq : q = 0
  · subst hq
    have h1 : (((n : ℂ) + 1 / 2) ^ 2) ≠ 0 := by
      rw [ne_eq, sq_eq_zero_iff]
      intro h
      have hre : ((n : ℂ) + 1 / 2).re = 0 := congrArg Complex.re h
      have hre' : (n : ℝ) + 1 / 2 = 0 := by simpa using hre
      have hz : (2 * n + 1 : ℤ) = 0 := by
        exact_mod_cast (by linarith : (2 * (n : ℝ) + 1 = 0))
      omega
    have h2 : (1 / 4 : ℂ) ≠ 0 := by norm_num
    rw [Complex.zero_cpow h1, Complex.zero_cpow h2, zero_mul]
  · rw [show ((n : ℂ) + 1 / 2) ^ 2 = (1 / 4 : ℂ) + ((n * (n + 1)).natAbs : ℂ) by
      rw [natAbs_mul_add_one_eq]; ring]
    rw [Complex.cpow_add _ _ hq, Complex.cpow_natCast]

private lemma real_pow_eq_exp_nat_mul_log {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x ^ k = Real.exp ((k : ℝ) * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

private lemma summable_norm_theta3_core (q : ℂ) (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun n : ℤ ↦ ‖q‖ ^ (n.natAbs ^ 2) * ‖Complex.exp (2 * Complex.I * (n : ℂ) * z)‖ := by
  by_cases hq0 : ‖q‖ = 0
  · have hq' : q = 0 := norm_eq_zero.mp hq0
    subst hq'
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn0))]
  · have hqpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)
    set T : ℝ := -(Real.log ‖q‖) / Real.pi
    have hT : 0 < T := div_pos (neg_pos.mpr (Real.log_neg hqpos hq)) Real.pi_pos
    set S : ℝ := |z.im| / Real.pi
    refine (summable_pow_mul_jacobiTheta₂_term_bound S hT 0).of_nonneg_of_le
      (fun n ↦ mul_nonneg (pow_nonneg (norm_nonneg q) _) (norm_nonneg _)) fun n ↦ ?_
    rw [pow_zero, one_mul]
    have hexp_norm : ‖Complex.exp (2 * Complex.I * (n : ℂ) * z)‖ =
        Real.exp (-2 * (n : ℝ) * z.im) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
    rw [hexp_norm, real_pow_eq_exp_nat_mul_log hqpos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; simp [sq_abs]
    rw [hsq]
    have habs : -(2 * S * |(n : ℝ)|) ≤ 2 * (n : ℝ) * z.im / Real.pi := by
      have h1 : |2 * (n : ℝ) * z.im / Real.pi| = 2 * S * |(n : ℝ)| := by
        simp only [S, abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos]
        ring
      linarith [neg_abs_le (2 * (n : ℝ) * z.im / Real.pi)]
    have hkey : (n : ℝ) ^ 2 * Real.log ‖q‖ + -2 * (n : ℝ) * z.im =
        -Real.pi * (-(Real.log ‖q‖) / Real.pi * (n : ℝ) ^ 2 +
          2 * (n : ℝ) * z.im / Real.pi) := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [hkey]
    refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr Real.pi_pos.le)
    simp only [T, Int.cast_abs]
    linarith

private lemma summable_norm_theta2_core (q : ℂ) (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun n : ℤ ↦
      ‖q ^ (n * (n + 1)).natAbs * Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z)‖ := by
  by_cases hq0 : ‖q‖ = 0
  · have hq' : q = 0 := norm_eq_zero.mp hq0
    subst hq'
    refine summable_of_ne_finset_zero (s := {0, -1}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 ∧ n ≠ -1 := by simpa using hn
    have hmul : (n * (n + 1)).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact mul_ne_zero hn0.1 (by omega)
    simp [zero_pow hmul]
  · have hqpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)
    set T : ℝ := -(Real.log ‖q‖) / Real.pi
    have hT : 0 < T := div_pos (neg_pos.mpr (Real.log_neg hqpos hq)) Real.pi_pos
    set S : ℝ := (|Real.log ‖q‖| / 2 + |z.im|) / Real.pi
    refine ((summable_pow_mul_jacobiTheta₂_term_bound S hT 0).mul_left
      (Real.exp |z.im|)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [pow_zero, one_mul, norm_mul, norm_pow, Complex.norm_exp,
      real_pow_eq_exp_nat_mul_log hqpos, ← Real.exp_add, natAbs_mul_add_one_real, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have him : (Complex.I * (2 * (n : ℂ) + 1) * z).re = -(2 * (n : ℝ) + 1) * z.im := by
      simp [Complex.mul_re]
      ring
    rw [him, Int.cast_abs]
    have h1 : (n : ℝ) * Real.log ‖q‖ ≤ |Real.log ‖q‖| * |(n : ℝ)| := by
      simpa [abs_mul, mul_comm] using le_abs_self ((n : ℝ) * Real.log ‖q‖)
    have h2 : -2 * (n : ℝ) * z.im ≤ 2 * |z.im| * |(n : ℝ)| := by
      have := le_abs_self (-2 * (n : ℝ) * z.im)
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)] at this
      linarith
    have h3 : -z.im ≤ |z.im| := neg_le_abs z.im
    have hpi : -Real.pi * (T * (n : ℝ) ^ 2 - 2 * S * |(n : ℝ)|) =
        (n : ℝ) ^ 2 * Real.log ‖q‖ + 2 * (|Real.log ‖q‖| / 2 + |z.im|) * |(n : ℝ)| := by
      simp only [T, S]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hpi]
    linarith

/-- Absolute summability of the series defining `theta3 z q` for `‖q‖ < 1`. -/
theorem summable_theta3_term (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ q ^ (n ^ 2).natAbs * Complex.exp (2 * Complex.I * (n : ℂ) * z) :=
  Summable.of_norm <| (summable_norm_theta3_core q hq z).congr fun n ↦ by
    rw [norm_mul, norm_pow, natAbs_sq_eq]

/-- Absolute summability of the series defining `theta4 z q` for `‖q‖ < 1`. -/
theorem summable_theta4_term (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * q ^ (n ^ 2).natAbs * Complex.exp (2 * Complex.I * (n : ℂ) * z) := by
  refine Summable.of_norm <| (summable_norm_theta3_core q hq z).of_norm_bounded fun n ↦ ?_
  simp only [norm_norm, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow,
    natAbs_sq_eq, le_rfl]

/-- Absolute summability of the series defining `theta2 z q` for `‖q‖ < 1`. -/
theorem summable_theta2_term (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦
      q ^ (((n : ℂ) + 1 / 2) ^ 2) * Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z) := by
  refine Summable.of_norm <|
    ((summable_norm_theta2_core q hq z).mul_left ‖q ^ (1 / 4 : ℂ)‖).congr fun n ↦ ?_
  simp only [cpow_add_half_sq, mul_assoc, norm_mul]

/-- Absolute summability of the series defining `theta1 z q` for `‖q‖ < 1`. -/
theorem summable_theta1_term (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦
      (-1 : ℂ) ^ ((n : ℂ) - 1 / 2) * q ^ (((n : ℂ) + 1 / 2) ^ 2) *
        Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z) := by
  refine Summable.of_norm <|
    ((summable_norm_theta2_core q hq z).mul_left ‖q ^ (1 / 4 : ℂ)‖).congr fun n ↦ ?_
  rw [neg_one_cpow_int_sub_half, cpow_add_half_sq]
  simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_I]
  ring

private lemma norm_exp_pi_I_tau_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (Real.pi * Complex.I * τ)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : (Real.pi * Complex.I * τ).re = -Real.pi * τ.im := by
    simp [Complex.mul_re]
  rw [hre]
  nlinarith [Real.pi_pos]

/-- Summability of the defining series of `theta2Tau` for `0 < τ.im`. -/
theorem summable_theta2Tau_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦
      Complex.exp (Real.pi * Complex.I * (n * (n + 1) : ℤ) * τ +
        Complex.I * (2 * (n : ℂ) + 1) * z) := by
  refine (summable_norm_theta2_core (Complex.exp (Real.pi * Complex.I * τ))
    (norm_exp_pi_I_tau_lt_one hτ) z).of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_nat_mul, Complex.norm_exp, ← Real.exp_add, natAbs_mul_add_one_real]
  refine le_of_eq (congrArg Real.exp ?_)
  simp [Complex.mul_re, Complex.add_re]
  ring

/-- Summability of the defining series of `theta1Tau` for `0 < τ.im`. -/
theorem summable_theta1Tau_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * Complex.exp (Real.pi * Complex.I * (n * (n + 1) : ℤ) * τ +
        Complex.I * (2 * (n : ℂ) + 1) * z) := by
  refine ((summable_theta2Tau_term z hτ).norm).of_norm_bounded fun n ↦ ?_
  simp

/-! ### 3. Section 2 Trigonometric Series Representations -/

private def intEquivBoolProdNat : Bool × ℕ ≃ ℤ where
  toFun
    | (true, n) => Int.ofNat n
    | (false, n) => Int.negSucc n
  invFun
    | Int.ofNat n => (true, n)
    | Int.negSucc n => (false, n)
  left_inv x := by rcases x with ⟨b, n⟩; cases b <;> rfl
  right_inv n := by cases n <;> rfl

private lemma tsum_bool_prod_split {α κ : Type*} {e : Bool × α ≃ κ} {f : κ → ℂ}
    (hf : Summable f) :
    ∑' k : κ, f k = (∑' a : α, f (e (true, a))) + ∑' a : α, f (e (false, a)) := by
  have he : Summable (fun p : Bool × α ↦ f (e p)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, he.tsum_prod' (fun _ ↦ (he.comp_injective (Prod.mk_right_injective _)))]
  simp [tsum_fintype]

private lemma tsum_int_eq_tsum_nat_add_neg {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = ∑' n : ℕ, (f n + f (-((n + 1 : ℤ)))) := by
  rw [tsum_bool_prod_split (e := intEquivBoolProdNat) hf]
  have hs1 : Summable (fun n : ℕ ↦ f n) := hf.comp_injective Nat.cast_injective
  have hs2 : Summable (fun n : ℕ ↦ f (-((n + 1 : ℤ)))) :=
    hf.comp_injective fun a b h ↦ by omega
  simp only [intEquivBoolProdNat, Equiv.coe_fn_mk, Int.ofNat_eq_natCast, Int.negSucc_eq]
  rw [← hs1.tsum_add hs2]

private lemma tsum_int_eq_zero_add_pair {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + ∑' n : ℕ, (f (n + 1) + f (-((n + 1 : ℤ)))) := by
  have hs1 : Summable (fun n : ℕ ↦ f n) := hf.comp_injective Nat.cast_injective
  have hs2 : Summable (fun n : ℕ ↦ f (-((n + 1 : ℤ)))) :=
    hf.comp_injective fun a b h ↦ by omega
  have h0 : ∑' n : ℤ, f n = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-((n + 1 : ℤ))) := by
    have h1 := tsum_int_eq_tsum_nat_add_neg hf
    rwa [hs1.tsum_add hs2] at h1
  have hs1' : Summable (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) :=
    hs1.comp_injective Nat.succ_injective
  rw [h0, hs1.tsum_eq_zero_add, add_assoc, ← hs1'.tsum_add hs2]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]

private lemma natAbs_int_add_one_sq (n : ℕ) : (((n : ℤ) + 1) ^ 2).natAbs = (n + 1) ^ 2 := by
  zify
  rw [abs_of_nonneg (sq_nonneg _)]

private lemma natAbs_neg_int_add_one_sq' (n : ℕ) :
    (((-((n + 1 : ℤ))) : ℤ) ^ 2).natAbs = (n + 1) ^ 2 := by
  zify
  rw [abs_of_nonneg (sq_nonneg _)]
  ring

/-- Sine-series form of $\theta_1(z, q)$:
$\theta_1(z, q) = 2 \sum_{n=0}^\infty (-1)^n q^{(n+1/2)^2} \sin((2n+1)z)$ for `‖q‖ < 1`. -/
theorem theta1_eq_two_tsum_sin (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    theta1 z q =
      2 * ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (((n : ℂ) + 1 / 2) ^ 2) *
        Complex.sin (((2 * n + 1 : ℕ) : ℂ) * z) := by
  rw [theta1_apply, tsum_int_eq_tsum_nat_add_neg (summable_theta1_term z hq), ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h1 : (-1 : ℂ) ^ (((-((n + 1 : ℤ)) : ℤ) : ℂ) - 1 / 2) = (-1 : ℂ) ^ n * Complex.I := by
    rw [neg_one_cpow_int_sub_half]
    rw [show -((n + 1 : ℤ)) = -(n + 1 : ℤ) by rfl, neg_one_zpow_neg, zpow_add₀ (by norm_num),
      zpow_one, zpow_natCast]
    ring
  have h2 : (-1 : ℂ) ^ (((n : ℤ) : ℂ) - 1 / 2) = (-1 : ℂ) ^ n * (-Complex.I) := by
    simpa using neg_one_cpow_int_sub_half (n : ℤ)
  rw [h2, h1]
  have hpow : (((-((n + 1 : ℤ)) : ℤ) : ℂ) + 1 / 2) ^ 2 = ((n : ℂ) + 1 / 2) ^ 2 := by
    push_cast; ring
  rw [hpow, Complex.sin]
  have hexp : (2 * (((-((n + 1 : ℤ)) : ℤ) : ℂ)) + 1) = -(2 * (n : ℂ) + 1) := by
    push_cast; ring
  rw [hexp]
  push_cast
  ring_nf

/-- Cosine-series form of $\theta_2(z, q)$:
$\theta_2(z, q) = 2 \sum_{n=0}^\infty q^{(n+1/2)^2} \cos((2n+1)z)$ for `‖q‖ < 1`. -/
theorem theta2_eq_two_tsum_cos (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    theta2 z q =
      2 * ∑' n : ℕ, q ^ (((n : ℂ) + 1 / 2) ^ 2) *
        Complex.cos (((2 * n + 1 : ℕ) : ℂ) * z) := by
  rw [theta2_apply, tsum_int_eq_tsum_nat_add_neg (summable_theta2_term z hq), ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hpow : (((-((n + 1 : ℤ)) : ℤ) : ℂ) + 1 / 2) ^ 2 = ((n : ℂ) + 1 / 2) ^ 2 := by
    push_cast; ring
  rw [hpow, Complex.cos]
  have hexp : 2 * (((-((n + 1 : ℤ)) : ℤ) : ℂ)) + 1 = -(2 * (n : ℂ) + 1) := by
    push_cast; ring
  rw [hexp]
  push_cast
  ring_nf

/-- One-sided cosine-series form of $\theta_3(z, q)$:
$\theta_3(z, q) = 1 + 2 \sum_{n=1}^\infty q^{n^2} \cos(2nz)$ for `‖q‖ < 1`. -/
theorem theta3_eq_one_add_two_tsum_cos (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    theta3 z q =
      1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) * Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * z) := by
  rw [theta3_apply, tsum_int_eq_zero_add_pair (summable_theta3_term z hq), ← tsum_mul_left]
  have h0 : q ^ ((0 : ℤ) ^ 2).natAbs * Complex.exp (2 * Complex.I * ((0 : ℤ) : ℂ) * z) = 1 := by
    simp
  rw [h0]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [natAbs_int_add_one_sq, natAbs_neg_int_add_one_sq', Complex.cos]
  push_cast
  ring_nf

/-- Two-sided cosine-series form of $\theta_3(z, q)$:
$\theta_3(z, q) = \sum_{n \in \mathbb{Z}} q^{n^2} \cos(2nz)$ for `‖q‖ < 1`. -/
theorem theta3_eq_tsum_cos (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    theta3 z q = ∑' n : ℤ, q ^ (n ^ 2).natAbs * Complex.cos (2 * (n : ℂ) * z) := by
  have hcos : Summable fun n : ℤ ↦ q ^ (n ^ 2).natAbs * Complex.cos (2 * (n : ℂ) * z) := by
    have h1 := summable_theta3_term z hq
    have h2 := summable_theta3_term (-z) hq
    have heq : (fun n : ℤ ↦ q ^ (n ^ 2).natAbs * Complex.cos (2 * (n : ℂ) * z)) =
        fun n : ℤ ↦ (q ^ (n ^ 2).natAbs * Complex.exp (2 * Complex.I * (n : ℂ) * z) +
          q ^ (n ^ 2).natAbs * Complex.exp (2 * Complex.I * (n : ℂ) * (-z))) / 2 := by
      ext n; rw [Complex.cos]; ring_nf
    rw [heq]; exact (h1.add h2).div_const 2
  rw [theta3_eq_one_add_two_tsum_cos z hq, tsum_int_eq_zero_add_pair hcos, ← tsum_mul_left]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Int.natAbs_zero, pow_zero, mul_zero, zero_mul, Complex.cos_zero, mul_one,
    Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [natAbs_int_add_one_sq, natAbs_neg_int_add_one_sq',
    show 2 * -((n : ℂ) + 1) * z = -(2 * ((n : ℂ) + 1) * z) by ring, Complex.cos_neg]
  push_cast
  ring_nf

/-- One-sided cosine-series form of $\theta_4(z, q)$:
$\theta_4(z, q) = 1 + 2 \sum_{n=1}^\infty (-1)^n q^{n^2} \cos(2nz)$ for `‖q‖ < 1`. -/
theorem theta4_eq_one_add_two_tsum_cos (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    theta4 z q =
      1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2) *
        Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * z) := by
  rw [theta4_apply, tsum_int_eq_zero_add_pair (summable_theta4_term z hq), ← tsum_mul_left]
  have h0 : (-1 : ℂ) ^ (0 : ℤ) * q ^ ((0 : ℤ) ^ 2).natAbs *
      Complex.exp (2 * Complex.I * ((0 : ℤ) : ℂ) * z) = 1 := by simp
  rw [h0]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hneg : (-1 : ℂ) ^ (-((n + 1 : ℤ) : ℤ)) = (-1 : ℂ) ^ (n + 1) := by
    rw [neg_one_zpow_neg, show ((n + 1 : ℤ) : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hpos : (-1 : ℂ) ^ ((n + 1 : ℤ) : ℤ) = (-1 : ℂ) ^ (n + 1) := by
    rw [show ((n + 1 : ℤ) : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [natAbs_int_add_one_sq, natAbs_neg_int_add_one_sq', hpos, hneg, Complex.cos]
  push_cast
  ring_nf

/-- Two-sided cosine-series form of $\theta_4(z, q)$:
$\theta_4(z, q) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n^2} \cos(2nz)$ for `‖q‖ < 1`. -/
theorem theta4_eq_tsum_cos (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    theta4 z q =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2).natAbs * Complex.cos (2 * (n : ℂ) * z) := by
  have hcos :
      Summable fun n : ℤ ↦
        (-1 : ℂ) ^ n * q ^ (n ^ 2).natAbs * Complex.cos (2 * (n : ℂ) * z) := by
    have h1 := summable_theta4_term z hq
    have h2 := summable_theta4_term (-z) hq
    have heq :
        (fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n ^ 2).natAbs * Complex.cos (2 * (n : ℂ) * z)) =
        fun n : ℤ ↦
          ((-1 : ℂ) ^ n * q ^ (n ^ 2).natAbs * Complex.exp (2 * Complex.I * (n : ℂ) * z) +
            (-1 : ℂ) ^ n * q ^ (n ^ 2).natAbs *
              Complex.exp (2 * Complex.I * (n : ℂ) * (-z))) / 2 := by
      ext n; rw [Complex.cos]; ring_nf
    rw [heq]; exact (h1.add h2).div_const 2
  rw [theta4_eq_one_add_two_tsum_cos z hq, tsum_int_eq_zero_add_pair hcos, ← tsum_mul_left]
  simp only [Int.cast_zero, zpow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Int.natAbs_zero, pow_zero, mul_zero, zero_mul, Complex.cos_zero, mul_one,
    Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hneg : (-1 : ℂ) ^ (-((n + 1 : ℤ) : ℤ)) = (-1 : ℂ) ^ (n + 1) := by
    rw [neg_one_zpow_neg, show ((n + 1 : ℤ) : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hpos : (-1 : ℂ) ^ ((n + 1 : ℤ) : ℤ) = (-1 : ℂ) ^ (n + 1) := by
    rw [show ((n + 1 : ℤ) : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [natAbs_int_add_one_sq, natAbs_neg_int_add_one_sq', hpos, hneg,
    show 2 * -((n : ℂ) + 1) * z = -(2 * ((n : ℂ) + 1) * z) by ring, Complex.cos_neg]
  push_cast
  ring_nf

/-! ### 4. Lattice Bridges (`jacobiTheta₂`, `theta1`–`theta4`) and Parity -/

/-- Bridge $\theta_3(z \mid \tau) = \mathrm{jacobiTheta}_2(z / \pi, \tau)$ for all
$z, \tau \in \mathbb{C}$. -/
theorem theta3Tau_eq_jacobiTheta₂ (z τ : ℂ) :
    theta3Tau z τ = jacobiTheta₂ (z / Real.pi) τ := by
  rw [theta3Tau_apply, theta3_apply, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_nat_mul, ← Complex.exp_add, natAbs_sq_cast_complex]
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

/-- Bridge $\theta_4(z \mid \tau) = \mathrm{jacobiTheta}_2(z / \pi + 1 / 2, \tau)$ for all
$z, \tau \in \mathbb{C}$. -/
theorem theta4Tau_eq_jacobiTheta₂ (z τ : ℂ) :
    theta4Tau z τ = jacobiTheta₂ (z / Real.pi + 1 / 2) τ := by
  rw [theta4Tau_apply, theta4_apply, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_nat_mul]
  have hneg : (-1 : ℂ) ^ n = Complex.exp (n * ((Real.pi : ℂ) * Complex.I)) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hneg, ← Complex.exp_add, ← Complex.exp_add, natAbs_sq_cast_complex]
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

/-- Bridge $\theta_2(z \mid \tau) = e^{i\pi\tau/4 + i z}\,\mathrm{jacobiTheta}_2(z/\pi + \tau/2,
\tau)$. -/
theorem theta2Tau_eq_jacobiTheta₂ (z τ : ℂ) :
    theta2Tau z τ =
      Complex.exp (Real.pi * Complex.I * τ / 4 + Complex.I * z) *
        jacobiTheta₂ (z / Real.pi + τ / 2) τ := by
  rw [theta2Tau_apply, jacobiTheta₂, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp [Real.pi_ne_zero]
  push_cast
  ring

/-- Bridge $\theta_1(z \mid \tau) = -i e^{i\pi\tau/4 + i z}\,
\mathrm{jacobiTheta}_2(z/\pi + \tau/2 + 1/2, \tau)$. -/
theorem theta1Tau_eq_jacobiTheta₂ (z τ : ℂ) :
    theta1Tau z τ =
      -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Complex.I * z) *
        jacobiTheta₂ (z / Real.pi + τ / 2 + 1 / 2) τ := by
  rw [theta1Tau_apply, jacobiTheta₂, mul_assoc (-Complex.I), ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term]
  have hneg : (-1 : ℂ) ^ n = Complex.exp (n * ((Real.pi : ℂ) * Complex.I)) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hneg]
  trans -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 +
      (n : ℂ) * (Real.pi * Complex.I) +
      (Real.pi * Complex.I * ((n * (n + 1) : ℤ) : ℂ) * τ + Complex.I * (2 * (n : ℂ) + 1) * z))
  · simp only [← Complex.exp_add, mul_assoc, add_assoc]
  · trans -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Complex.I * z +
        (2 * Real.pi * Complex.I * (n : ℂ) * (z / Real.pi + τ / 2 + 1 / 2) +
          Real.pi * Complex.I * (n : ℂ) ^ 2 * τ))
    · congr 2
      field_simp [Real.pi_ne_zero]
      push_cast
      ring
    · simp only [← Complex.exp_add, mul_assoc]

/-- Equality $\theta_1(z \mid \tau) = \theta_1(z, e^{i\pi\tau})$ on the vertical strip
`-1 < τ.re ∧ τ.re < 1` (avoiding the branch cut of $q^{1/4}$). -/
theorem theta1Tau_eq_theta1 (z : ℂ) {τ : ℂ} (hre1 : -1 < τ.re) (hre2 : τ.re < 1) :
    theta1Tau z τ = theta1 z (Complex.exp (Real.pi * Complex.I * τ)) := by
  have hlog : Complex.log (Complex.exp (Real.pi * Complex.I * τ)) = Real.pi * Complex.I * τ := by
    refine Complex.log_exp ?_ ?_
    · have him : (Real.pi * Complex.I * τ).im = Real.pi * τ.re := by simp [Complex.mul_im]
      rw [him]; nlinarith [Real.pi_pos]
    · have him : (Real.pi * Complex.I * τ).im = Real.pi * τ.re := by simp [Complex.mul_im]
      rw [him]; nlinarith [Real.pi_pos]
  have hquarter :
      (Complex.exp (Real.pi * Complex.I * τ)) ^ (1 / 4 : ℂ) =
        Complex.exp (Real.pi * Complex.I * τ / 4) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog]
    congr 1; ring
  rw [theta1Tau_apply, theta1_apply, mul_assoc (-Complex.I), ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [neg_one_cpow_int_sub_half, cpow_add_half_sq, hquarter, ← Complex.exp_nat_mul,
    ← Complex.exp_add, natAbs_mul_add_one_eq]
  rw [show -Complex.I * (Complex.exp (Real.pi * Complex.I * τ / 4) *
      ((-1 : ℂ) ^ n * Complex.exp (Real.pi * Complex.I * ((n * (n + 1) : ℤ) : ℂ) * τ +
        Complex.I * (2 * (n : ℂ) + 1) * z))) =
      (-1 : ℂ) ^ n * (-Complex.I) * (Complex.exp (Real.pi * Complex.I * τ / 4) *
        Complex.exp (Real.pi * Complex.I * ((n * (n + 1) : ℤ) : ℂ) * τ +
          Complex.I * (2 * (n : ℂ) + 1) * z)) by ring]
  rw [mul_assoc ((-1 : ℂ) ^ n * -Complex.I), ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Equality $\theta_2(z \mid \tau) = \theta_2(z, e^{i\pi\tau})$ on `-1 < τ.re ∧ τ.re < 1`. -/
theorem theta2Tau_eq_theta2 (z : ℂ) {τ : ℂ} (hre1 : -1 < τ.re) (hre2 : τ.re < 1) :
    theta2Tau z τ = theta2 z (Complex.exp (Real.pi * Complex.I * τ)) := by
  have hlog : Complex.log (Complex.exp (Real.pi * Complex.I * τ)) = Real.pi * Complex.I * τ := by
    refine Complex.log_exp ?_ ?_
    · have him : (Real.pi * Complex.I * τ).im = Real.pi * τ.re := by simp [Complex.mul_im]
      rw [him]; nlinarith [Real.pi_pos]
    · have him : (Real.pi * Complex.I * τ).im = Real.pi * τ.re := by simp [Complex.mul_im]
      rw [him]; nlinarith [Real.pi_pos]
  have hquarter :
      (Complex.exp (Real.pi * Complex.I * τ)) ^ (1 / 4 : ℂ) =
        Complex.exp (Real.pi * Complex.I * τ / 4) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog]
    congr 1; ring
  rw [theta2Tau_apply, theta2_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [cpow_add_half_sq, hquarter, ← Complex.exp_nat_mul, ← Complex.exp_add, natAbs_mul_add_one_eq]
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Differentiability of `z ↦ theta1Tau z τ` for `0 < τ.im` and `jacobiTheta₂` derivative
identity. -/
theorem hasDerivAt_theta1Tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun w : ℂ ↦ theta1Tau w τ)
      (-Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Complex.I * z) *
        (Complex.I * jacobiTheta₂ (z / Real.pi + τ / 2 + 1 / 2) τ +
          jacobiTheta₂' (z / Real.pi + τ / 2 + 1 / 2) τ / Real.pi)) z := by
  have heq : (fun w : ℂ ↦ theta1Tau w τ) = fun w : ℂ ↦
      (-Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Complex.I * w)) *
        jacobiTheta₂ (w / Real.pi + τ / 2 + 1 / 2) τ := by
    ext w; exact theta1Tau_eq_jacobiTheta₂ w τ
  rw [heq]
  have hd1 : HasDerivAt (fun w : ℂ ↦ -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 +
      Complex.I * w))
      (-Complex.I * (Complex.exp (Real.pi * Complex.I * τ / 4 + Complex.I * z) * Complex.I)) z := by
    refine HasDerivAt.const_mul (-Complex.I) ?_
    refine HasDerivAt.cexp ?_
    simpa using (hasDerivAt_id z).const_mul Complex.I |>.const_add (Real.pi * Complex.I * τ / 4)
  have hd2 : HasDerivAt (fun w : ℂ ↦ jacobiTheta₂ (w / Real.pi + τ / 2 + 1 / 2) τ)
      (jacobiTheta₂' (z / Real.pi + τ / 2 + 1 / 2) τ * (Real.pi : ℂ)⁻¹) z := by
    have hg := hasDerivAt_jacobiTheta₂_fst (z / Real.pi + τ / 2 + 1 / 2) hτ
    have hl : HasDerivAt (fun w : ℂ ↦ w / Real.pi + τ / 2 + 1 / 2) (Real.pi : ℂ)⁻¹ z := by
      simpa using (((hasDerivAt_id z).div_const (Real.pi : ℂ)).add_const (τ / 2)).add_const
        (1 / 2)
    exact hg.comp z hl
  convert hd1.mul hd2 using 1
  ring

/-- `theta1DerivTau` formula in terms of `jacobiTheta₂` and `jacobiTheta₂'`. -/
theorem theta1DerivTau_eq_jacobiTheta₂ (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1DerivTau z τ =
      -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Complex.I * z) *
        (Complex.I * jacobiTheta₂ (z / Real.pi + τ / 2 + 1 / 2) τ +
          jacobiTheta₂' (z / Real.pi + τ / 2 + 1 / 2) τ / Real.pi) :=
  (hasDerivAt_theta1Tau z hτ).deriv

/-- $\theta_1(0 \mid \tau) = 0$ for `0 < τ.im`. -/
theorem theta1Tau_zero {τ : ℂ} (hτ : 0 < τ.im) : theta1Tau 0 τ = 0 := by
  rw [theta1Tau_apply, tsum_int_eq_tsum_nat_add_neg (summable_theta1Tau_term 0 hτ)]
  trans (-Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4) * 0)
  · congr 1
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    have hneg : (-1 : ℂ) ^ (-((n + 1 : ℤ))) = -((-1 : ℂ) ^ (n : ℤ)) := by
      rw [neg_one_zpow_neg, zpow_add₀ (by norm_num), zpow_one]
      ring
    have hmul : (-((n + 1 : ℤ)) * (-((n + 1 : ℤ)) + 1) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
      ring
    simp only [mul_zero, add_zero, hneg, hmul]
    ring
  · simp

/-- Oddness $\theta_1(-z, q) = -\theta_1(z, q)$. -/
theorem theta1_neg (z q : ℂ) : theta1 (-z) q = -theta1 z q := by
  rw [theta1_apply, theta1_apply, ← tsum_neg]
  let e : ℤ ≃ ℤ :=
    ⟨fun n ↦ -n - 1, fun n ↦ -n - 1, fun n ↦ by dsimp only; omega, fun n ↦ by dsimp only; omega⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have hneg1 : (-1 : ℂ) ^ (((-n - 1 : ℤ) : ℂ) - 1 / 2) = -((-1 : ℂ) ^ ((n : ℂ) - 1 / 2)) := by
    rw [neg_one_cpow_int_sub_half, neg_one_cpow_int_sub_half,
      show (-n - 1 : ℤ) = -(n + 1 : ℤ) by ring, neg_one_zpow_neg, zpow_add₀ (by norm_num),
      zpow_one]
    ring
  have hpow : (((-n - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 = ((n : ℂ) + 1 / 2) ^ 2 := by
    push_cast; ring
  have hexp : Complex.I * (2 * ((-n - 1 : ℤ) : ℂ) + 1) * (-z) =
      Complex.I * (2 * (n : ℂ) + 1) * z := by
    push_cast; ring
  rw [hneg1, hpow, hexp]
  ring

/-- Vanishing $\theta_1(0, q) = 0$. -/
theorem theta1_zero (q : ℂ) : theta1 0 q = 0 := by
  have h := theta1_neg 0 q
  simp only [neg_zero] at h
  have h2 : (2 : ℂ) * theta1 0 q = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Evenness $\theta_2(-z, q) = \theta_2(z, q)$. -/
theorem theta2_neg (z q : ℂ) : theta2 (-z) q = theta2 z q := by
  rw [theta2_apply, theta2_apply]
  let e : ℤ ≃ ℤ :=
    ⟨fun n ↦ -n - 1, fun n ↦ -n - 1, fun n ↦ by dsimp only; omega, fun n ↦ by dsimp only; omega⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have hpow : (((-n - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 = ((n : ℂ) + 1 / 2) ^ 2 := by
    push_cast; ring
  have hexp : Complex.I * (2 * ((-n - 1 : ℤ) : ℂ) + 1) * (-z) =
      Complex.I * (2 * (n : ℂ) + 1) * z := by
    push_cast; ring
  rw [hpow, hexp]

/-- Evenness $\theta_3(-z, q) = \theta_3(z, q)$. -/
theorem theta3_neg (z q : ℂ) : theta3 (-z) q = theta3 z q := by
  rw [theta3_apply, theta3_apply, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, neg_sq, Int.cast_neg]
  ring_nf

/-- Evenness $\theta_4(-z, q) = \theta_4(z, q)$. -/
theorem theta4_neg (z q : ℂ) : theta4 (-z) q = theta4 z q := by
  rw [theta4_apply, theta4_apply, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, neg_sq, Int.cast_neg]
  rw [neg_one_zpow_neg]
  ring_nf

/-- Shift identity $\theta_3(z + \pi/2, q) = \theta_4(z, q)$. -/
theorem theta3_add_pi_div_two (z q : ℂ) : theta3 (z + Real.pi / 2) q = theta4 z q := by
  rw [theta3_apply, theta4_apply]
  refine tsum_congr fun n ↦ ?_
  rw [show 2 * Complex.I * (n : ℂ) * (z + Real.pi / 2) =
      (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + 2 * Complex.I * (n : ℂ) * z by ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  ring

/-! ### 5. Real Axis Specializations and Bridges -/

/-- For $c > 0$, `theta2Real c` equals `Real.gaussianLatticeSum (-1/2) (1 / √(2πc))`. -/
theorem theta2Real_eq_gaussianLatticeSum {c : ℝ} (hc : 0 < c) :
    theta2Real c = Real.gaussianLatticeSum (-1 / 2) (1 / Real.sqrt (2 * Real.pi * c)) := by
  rw [theta2Real_def, Real.gaussianLatticeSum_def]
  refine tsum_congr fun n ↦ ?_
  have hpos : 0 < 2 * Real.pi * c := by positivity
  rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  congr 1
  field_simp [Real.pi_ne_zero, hc.ne']
  ring

/-- For $c > 0$, `(theta2Real c : ℂ) = theta2 0 (Real.exp (-π * c))`. -/
theorem ofReal_theta2Real {c : ℝ} (_hc : 0 < c) :
    (theta2Real c : ℂ) = theta2 0 (Real.exp (-Real.pi * c)) := by
  rw [theta2Real_def, Complex.ofReal_tsum, theta2_apply]
  refine tsum_congr fun n ↦ ?_
  have hpos : 0 < Real.exp (-Real.pi * c) := Real.exp_pos _
  rw [mul_zero, Complex.exp_zero, mul_one,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, Real.log_exp, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- For $c > 0$, `theta2Real c > 0`. -/
theorem theta2Real_pos {c : ℝ} (hc : 0 < c) : 0 < theta2Real c := by
  rw [theta2Real_eq_gaussianLatticeSum hc]
  exact Real.gaussianLatticeSum_pos (-1 / 2) (by positivity)

/-- For all $c \in \mathbb{R}$, `(theta3Real c : ℂ) = theta3 0 (Real.exp (-π * c))`. -/
theorem ofReal_theta3Real (c : ℝ) :
    (theta3Real c : ℂ) = theta3 0 (Real.exp (-Real.pi * c)) := by
  rw [theta3Real_apply, Real.jacobiTheta₃_def, Complex.ofReal_tsum, theta3_apply]
  refine tsum_congr fun n ↦ ?_
  rw [mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_exp, Complex.ofReal_exp,
    ← Complex.exp_nat_mul, natAbs_sq_cast_complex]
  congr 1
  push_cast
  ring

/-- For $c > 0$, `theta3Real c > 0`. -/
theorem theta3Real_pos {c : ℝ} (hc : 0 < c) : 0 < theta3Real c :=
  Real.jacobiTheta₃_pos hc

/-- For $c > 0$, `theta3Real c = Real.gaussianLatticeSum 0 (1 / √(2πc))`. -/
theorem theta3Real_eq_gaussianLatticeSum {c : ℝ} (hc : 0 < c) :
    theta3Real c = Real.gaussianLatticeSum 0 (1 / Real.sqrt (2 * Real.pi * c)) := by
  rw [theta3Real_apply, Real.jacobiTheta₃_def, Real.gaussianLatticeSum_def]
  refine tsum_congr fun n ↦ ?_
  have hpos : 0 < 2 * Real.pi * c := by positivity
  rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  congr 1
  field_simp [Real.pi_ne_zero, hc.ne']
  ring

/-- For all $c \in \mathbb{R}$, `(theta4Real c : ℂ) = theta4 0 (Real.exp (-π * c))`. -/
theorem ofReal_theta4Real (c : ℝ) :
    (theta4Real c : ℂ) = theta4 0 (Real.exp (-Real.pi * c)) := by
  rw [theta4Real_apply, Real.jacobiTheta₄_def, Complex.ofReal_tsum, theta4_apply]
  refine tsum_congr fun n ↦ ?_
  rw [mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_zpow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_exp,
    ← Complex.exp_nat_mul, natAbs_sq_cast_complex]
  congr 2
  push_cast
  ring

/-- For $c > 0$, `theta4Real c > 0`. -/
theorem theta4Real_pos {c : ℝ} (hc : 0 < c) : 0 < theta4Real c :=
  Real.jacobiTheta₄_pos hc

/-! ### 6. Lawden Addition Identity (\ref{Lawden19}) and Landen Identity (\cite[20.7.12]{NIST}) -/

private def sumEquivBoolProd (α : Type*) : Bool × α ≃ α ⊕ α where
  toFun
    | (true, a) => Sum.inl a
    | (false, a) => Sum.inr a
  invFun
    | Sum.inl a => (true, a)
    | Sum.inr a => (false, a)
  left_inv
    | (true, _) => rfl
    | (false, _) => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

private def intProdEvenOddEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (p, k) => (p + k, p - k)
    | Sum.inr (p, k) => (p + k + 1, p - k)
  invFun
    | (m, n) =>
      if (m + n) % 2 = 0 then Sum.inl ((m + n) / 2, (m - n) / 2)
      else Sum.inr ((m + n - 1) / 2, (m - n - 1) / 2)
  left_inv x := by
    rcases x with ⟨p, k⟩ | ⟨p, k⟩ <;> dsimp only <;> split_ifs <;>
      first | omega | (congr 1; simp only [Prod.mk.injEq]; omega)
  right_inv x := by
    rcases x with ⟨m, n⟩; dsimp only
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega

private def intProdLandenEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (p, k) => (p + k, p - k)
    | Sum.inr (p, k) => (p + k, p - k - 1)
  invFun
    | (m, n) =>
      if (m + n) % 2 = 0 then Sum.inl ((m + n) / 2, (m - n) / 2)
      else Sum.inr ((m + n + 1) / 2, (m - n - 1) / 2)
  left_inv x := by
    rcases x with ⟨p, k⟩ | ⟨p, k⟩ <;> dsimp only <;> split_ifs <;>
      first | omega | (congr 1; simp only [Prod.mk.injEq]; omega)
  right_inv x := by
    rcases x with ⟨m, n⟩; dsimp only
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- Lawden's theta addition identity in lattice coordinates (`0 < τ.im`):
$\theta_3(x \mid \tau)\theta_3(y \mid \tau) =
\theta_3(x+y \mid 2\tau)\theta_3(x-y \mid 2\tau) +
\theta_2(x+y \mid 2\tau)\theta_2(x-y \mid 2\tau)$. -/
theorem theta3Tau_mul_theta3Tau_eq_lawden (x y : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3Tau x τ * theta3Tau y τ =
      theta3Tau (x + y) (2 * τ) * theta3Tau (x - y) (2 * τ) +
        theta2Tau (x + y) (2 * τ) * theta2Tau (x - y) (2 * τ) := by
  have hq : ‖Complex.exp (Real.pi * Complex.I * τ)‖ < 1 := norm_exp_pi_I_tau_lt_one hτ
  have hτ2 : 0 < (2 * τ).im := by simp [Complex.mul_im]; linarith
  have hx := (summable_theta3_term x hq).norm
  have hy := (summable_theta3_term y hq).norm
  have hprod :
      (∑' m : ℤ, (Complex.exp (Real.pi * Complex.I * τ)) ^ (m ^ 2).natAbs *
          Complex.exp (2 * Complex.I * (m : ℂ) * x)) *
        (∑' n : ℤ, (Complex.exp (Real.pi * Complex.I * τ)) ^ (n ^ 2).natAbs *
          Complex.exp (2 * Complex.I * (n : ℂ) * y)) =
        ∑' p : ℤ × ℤ,
          Complex.exp (Real.pi * Complex.I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ +
            2 * Complex.I * (p.1 : ℂ) * x + 2 * Complex.I * (p.2 : ℂ) * y) := by
    rw [tsum_mul_tsum_of_summable_norm hx hy]
    refine tsum_congr fun p ↦ ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, natAbs_sq_cast_complex,
      natAbs_sq_cast_complex, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [theta3Tau_apply, theta3_apply, theta3Tau_apply, theta3_apply, hprod]
  set F : ℤ × ℤ → ℂ := fun p ↦
    Complex.exp (Real.pi * Complex.I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ +
      2 * Complex.I * (p.1 : ℂ) * x + 2 * Complex.I * (p.2 : ℂ) * y)
  have hF_sum : Summable F := by
    refine ((summable_mul_of_summable_norm hx hy).congr fun p ↦ ?_)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, natAbs_sq_cast_complex,
      natAbs_sq_cast_complex, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hsplit : ∑' p : ℤ × ℤ, F p =
      (∑' p : ℤ × ℤ, F (p.1 + p.2, p.1 - p.2)) +
        ∑' p : ℤ × ℤ, F (p.1 + p.2 + 1, p.1 - p.2) := by
    rw [← intProdEvenOddEquiv.tsum_eq F,
      tsum_bool_prod_split (e := sumEquivBoolProd (ℤ × ℤ))
        (f := fun q ↦ F (intProdEvenOddEquiv q))
        (intProdEvenOddEquiv.summable_iff.mpr hF_sum)]
    rfl
  rw [hsplit]
  congr 1
  · have hq2 := norm_exp_pi_I_tau_lt_one hτ2
    have h3a := (summable_theta3_term (x + y) hq2).norm
    have h3b := (summable_theta3_term (x - y) hq2).norm
    rw [theta3Tau_apply, theta3_apply, theta3Tau_apply, theta3_apply,
      tsum_mul_tsum_of_summable_norm h3a h3b]
    refine tsum_congr fun p ↦ ?_
    simp only [F]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, natAbs_sq_cast_complex,
      natAbs_sq_cast_complex, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have h2a := (summable_theta2Tau_term (x + y) hτ2).norm
    have h2b := (summable_theta2Tau_term (x - y) hτ2).norm
    rw [theta2Tau_apply, theta2Tau_apply]
    rw [mul_mul_mul_comm, ← Complex.exp_add,
      show Real.pi * Complex.I * (2 * τ) / 4 + Real.pi * Complex.I * (2 * τ) / 4 =
        Real.pi * Complex.I * τ by ring]
    rw [tsum_mul_tsum_of_summable_norm h2a h2b, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    simp only [F]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Lawden's product identity for nonnegative real nomes $q \in [0, 1)$:
$\theta_3(x, q)\theta_3(y, q) =
\theta_3(x+y, q^2)\theta_3(x-y, q^2) + \theta_2(x+y, q^2)\theta_2(x-y, q^2)$. -/
theorem theta3_mul_theta3_eq_lawden (x y : ℂ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    theta3 x q * theta3 y q =
      theta3 (x + y) ((q : ℂ) ^ 2) * theta3 (x - y) ((q : ℂ) ^ 2) +
        theta2 (x + y) ((q : ℂ) ^ 2) * theta2 (x - y) ((q : ℂ) ^ 2) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · have h30 (w : ℂ) : theta3 w (0 : ℂ) = 1 := by
      rw [theta3_apply, tsum_eq_single (0 : ℤ)]
      · simp
      · intro n hn
        rw [zero_pow (Int.natAbs_ne_zero.mpr (pow_ne_zero 2 hn)), zero_mul]
    have h20 (w : ℂ) : theta2 w (0 : ℂ) = 0 := by
      rw [theta2_apply]
      refine (tsum_congr fun n ↦ ?_).trans tsum_zero
      rw [cpow_add_half_sq, Complex.zero_cpow (by norm_num), zero_mul, zero_mul]
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      h30, h20]
    norm_num
  · set c : ℝ := -Real.log q / Real.pi
    have hc : 0 < c := div_pos (neg_pos.mpr (Real.log_neg hqpos hq1)) Real.pi_pos
    set τ : ℂ := Complex.I * c
    have hτ : 0 < τ.im := by simpa [τ] using hc
    have hq_exp : Complex.exp (Real.pi * Complex.I * τ) = (q : ℂ) := by
      rw [show Real.pi * Complex.I * τ = ((Real.log q : ℝ) : ℂ) by
        simp only [τ, c]; push_cast; field_simp [Real.pi_ne_zero]; rw [Complex.I_sq]; ring]
      rw [← Complex.ofReal_exp, Real.exp_log hqpos]
    have hq2_exp : Complex.exp (Real.pi * Complex.I * (2 * τ)) = (q : ℂ) ^ 2 := by
      rw [show Real.pi * Complex.I * (2 * τ) = ((2 : ℕ) : ℂ) * (Real.pi * Complex.I * τ) by
        push_cast; ring, Complex.exp_nat_mul, hq_exp]
    have hre1 : -1 < (2 * τ).re := by simp [τ]
    have hre2 : (2 * τ).re < 1 := by simp [τ]
    have h := theta3Tau_mul_theta3Tau_eq_lawden x y hτ
    rwa [theta3Tau_apply, theta3Tau_apply, theta3Tau_apply, theta3Tau_apply, hq_exp,
      theta2Tau_eq_theta2 (x + y) hre1 hre2, theta2Tau_eq_theta2 (x - y) hre1 hre2,
      hq2_exp] at h

/-- Landen's nome-squaring identity in lattice coordinates (`0 < τ.im`):
$\theta_2(z \mid 2\tau)\theta_3(z \mid 2\tau) = \frac{1}{2}\theta_2(z \mid \tau)\theta_2(0 \mid
\tau)$. -/
theorem theta2Tau_double_mul_theta3Tau_double_eq_landen (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2Tau z (2 * τ) * theta3Tau z (2 * τ) =
      (1 / 2 : ℂ) * (theta2Tau z τ * theta2Tau 0 τ) := by
  have hτ2 : 0 < (2 * τ).im := by simp [Complex.mul_im]; linarith
  have hq2 := norm_exp_pi_I_tau_lt_one hτ2
  have hz := (summable_theta2Tau_term z hτ).norm
  have h0 := (summable_theta2Tau_term 0 hτ).norm
  have hrhs :
      theta2Tau z τ * theta2Tau 0 τ =
        Complex.exp (Real.pi * Complex.I * τ / 2) *
          ∑' p : ℤ × ℤ,
            Complex.exp (Real.pi * Complex.I * ((p.1 * (p.1 + 1) + p.2 * (p.2 + 1) : ℤ) : ℂ) * τ +
              Complex.I * (2 * (p.1 : ℂ) + 1) * z) := by
    rw [theta2Tau_apply, theta2Tau_apply, mul_mul_mul_comm, ← Complex.exp_add,
      show Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * τ / 4 =
        Real.pi * Complex.I * τ / 2 by ring]
    congr 1
    rw [tsum_mul_tsum_of_summable_norm hz h0]
    refine tsum_congr fun p ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  set G : ℤ × ℤ → ℂ := fun p ↦
    Complex.exp (Real.pi * Complex.I * ((p.1 * (p.1 + 1) + p.2 * (p.2 + 1) : ℤ) : ℂ) * τ +
      Complex.I * (2 * (p.1 : ℂ) + 1) * z)
  have hG_sum : Summable G := by
    refine (summable_mul_of_summable_norm hz h0).congr fun p ↦ ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsplit : ∑' p : ℤ × ℤ, G p =
      (∑' p : ℤ × ℤ, G (p.1 + p.2, p.1 - p.2)) +
        ∑' p : ℤ × ℤ, G (p.1 + p.2, p.1 - p.2 - 1) := by
    rw [← intProdLandenEquiv.tsum_eq G,
      tsum_bool_prod_split (e := sumEquivBoolProd (ℤ × ℤ))
        (f := fun q ↦ G (intProdLandenEquiv q))
        (intProdLandenEquiv.summable_iff.mpr hG_sum)]
    rfl
  have hlhs_prod :
      theta2Tau z (2 * τ) * theta3Tau z (2 * τ) =
        Complex.exp (Real.pi * Complex.I * τ / 2) *
          ∑' p : ℤ × ℤ,
            Complex.exp (Real.pi * Complex.I * ((p.1 * (p.1 + 1) + p.2 ^ 2 : ℤ) : ℂ) * (2 * τ) +
              Complex.I * ((2 * (p.1 : ℂ) + 1) + 2 * (p.2 : ℂ)) * z) := by
    rw [theta2Tau_apply, theta3Tau_apply, theta3_apply, mul_assoc,
      tsum_mul_tsum_of_summable_norm (summable_theta2Tau_term z hτ2).norm
        (summable_theta3_term z hq2).norm]
    congr 1
    · congr 1; ring
    · refine tsum_congr fun p ↦ ?_
      rw [← Complex.exp_nat_mul, natAbs_sq_cast_complex, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
  have hterm1 :
      (∑' p : ℤ × ℤ, G (p.1 + p.2, p.1 - p.2)) =
        ∑' p : ℤ × ℤ,
          Complex.exp (Real.pi * Complex.I * ((p.1 * (p.1 + 1) + p.2 ^ 2 : ℤ) : ℂ) * (2 * τ) +
            Complex.I * ((2 * (p.1 : ℂ) + 1) + 2 * (p.2 : ℂ)) * z) := by
    refine tsum_congr fun p ↦ ?_
    simp only [G]
    congr 1
    push_cast
    ring
  have hterm2 :
      (∑' p : ℤ × ℤ, G (p.1 + p.2, p.1 - p.2 - 1)) =
        ∑' p : ℤ × ℤ,
          Complex.exp (Real.pi * Complex.I * ((p.2 * (p.2 + 1) + p.1 ^ 2 : ℤ) : ℂ) * (2 * τ) +
            Complex.I * ((2 * (p.2 : ℂ) + 1) + 2 * (p.1 : ℂ)) * z) := by
    refine tsum_congr fun p ↦ ?_
    simp only [G]
    congr 1
    push_cast
    ring
  have hswap :
      (∑' p : ℤ × ℤ,
        Complex.exp (Real.pi * Complex.I * ((p.2 * (p.2 + 1) + p.1 ^ 2 : ℤ) : ℂ) * (2 * τ) +
          Complex.I * ((2 * (p.2 : ℂ) + 1) + 2 * (p.1 : ℂ)) * z)) =
        ∑' p : ℤ × ℤ,
          Complex.exp (Real.pi * Complex.I * ((p.1 * (p.1 + 1) + p.2 ^ 2 : ℤ) : ℂ) * (2 * τ) +
            Complex.I * ((2 * (p.1 : ℂ) + 1) + 2 * (p.2 : ℂ)) * z) :=
    (Equiv.prodComm ℤ ℤ).tsum_eq (fun p : ℤ × ℤ ↦
      Complex.exp (Real.pi * Complex.I * ((p.1 * (p.1 + 1) + p.2 ^ 2 : ℤ) : ℂ) * (2 * τ) +
        Complex.I * ((2 * (p.1 : ℂ) + 1) + 2 * (p.2 : ℂ)) * z))
  rw [hrhs, hsplit, hterm1, hterm2, hswap, hlhs_prod]
  ring

/-- Landen's nome-squaring identity for nonnegative real nomes $q \in [0, 1)$:
$\theta_2(z, q^2)\theta_3(z, q^2) = \frac{1}{2}\theta_2(z, q)\theta_2(0, q)$. -/
theorem theta2_sq_mul_theta3_sq_landen (z : ℂ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    theta2 z ((q : ℂ) ^ 2) * theta3 z ((q : ℂ) ^ 2) =
      (1 / 2 : ℂ) * (theta2 z q * theta2 0 q) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · have h20 (w : ℂ) : theta2 w (0 : ℂ) = 0 := by
      rw [theta2_apply]
      refine (tsum_congr fun n ↦ ?_).trans tsum_zero
      rw [cpow_add_half_sq, Complex.zero_cpow (by norm_num), zero_mul, zero_mul]
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      h20, zero_mul, mul_zero]
  · set c : ℝ := -Real.log q / Real.pi
    have hc : 0 < c := div_pos (neg_pos.mpr (Real.log_neg hqpos hq1)) Real.pi_pos
    set τ : ℂ := Complex.I * c
    have hτ : 0 < τ.im := by simpa [τ] using hc
    have hq_exp : Complex.exp (Real.pi * Complex.I * τ) = (q : ℂ) := by
      rw [show Real.pi * Complex.I * τ = ((Real.log q : ℝ) : ℂ) by
        simp only [τ, c]; push_cast; field_simp [Real.pi_ne_zero]; rw [Complex.I_sq]; ring]
      rw [← Complex.ofReal_exp, Real.exp_log hqpos]
    have hq2_exp : Complex.exp (Real.pi * Complex.I * (2 * τ)) = (q : ℂ) ^ 2 := by
      rw [show Real.pi * Complex.I * (2 * τ) = ((2 : ℕ) : ℂ) * (Real.pi * Complex.I * τ) by
        push_cast; ring, Complex.exp_nat_mul, hq_exp]
    have hre1 : -1 < τ.re := by simp [τ]
    have hre2 : τ.re < 1 := by simp [τ]
    have hre1' : -1 < (2 * τ).re := by simp [τ]
    have hre2' : (2 * τ).re < 1 := by simp [τ]
    have h := theta2Tau_double_mul_theta3Tau_double_eq_landen z hτ
    rwa [theta2Tau_eq_theta2 z hre1' hre2', theta3Tau_apply, hq2_exp,
      theta2Tau_eq_theta2 z hre1 hre2, theta2Tau_eq_theta2 0 hre1 hre2, hq_exp] at h

end Papers.arxiv_2303_05942
