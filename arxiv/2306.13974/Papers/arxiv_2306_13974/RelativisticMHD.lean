module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, T. Raja Sekhar, "On a
   degenerate boundary value problem to relativistic magnetohydrodynamics with a general
   pressure law", arXiv:2306.13974, https://arxiv.org/abs/2306.13974. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Steady Isentropic Irrotational Relativistic Magnetohydrodynamics

This module formalizes the thermodynamic framework, steady conservation laws, Bernoulli's law,
the limit-speed lemma, the quasilinear reduction, and the Newtonian limit for two-dimensional
steady isentropic irrotational relativistic magnetohydrodynamics (RMHD) with a perpendicular
frozen-in magnetic field and a general convex pressure law, following Barthwal and Raja Sekhar
(`arXiv:2306.13974v1`).

## Main declarations

* `lorentzFactor`: normalized Lorentz factor `(1 - q^2)^(-1/2)` with positivity, square
  identities, derivative `hasDerivAt_lorentzFactor`, and smoothness `contDiffOn_lorentzFactor`.
* `EquationOfState`, `baryonDensityOf`, `baryonDensity`, `enthalpy`, `magneticPressure`,
  `totalPressure`, `totalEnthalpy`, `magnetoAcousticSpeedSq`, `magnetoAcousticSpeed`,
  `fastMagnetosonicSpeedSq`, `fastMagnetosonicSpeed`, `bernoulliQuantity`: thermodynamic carriers
  and differential identities (`hasDerivAt_baryonDensity`, `hasDerivAt_deriv_baryonDensity`,
  `hasDerivAt_enthalpy_div_baryonDensity`, `hasDerivAt_magneticPressure`,
  `hasDerivAt_totalPressure`, `hasDerivAt_totalEnthalpy_div_baryonDensity`,
  `hasDerivAt_magnetoAcousticSpeedSq`).
* `IsSteadyIrrotationalRMHD`, `bernoulli_matrix_det`, `partialFst_bernoulliQuantity_eq_zero`,
  `partialSnd_bernoulliQuantity_eq_zero`, `bernoulliQuantity_eq_const_on_rect`: steady system and
  Bernoulli's law on open convex rectangles.
* `exists_limitSpeed_of_bernoulli`: strict monotonicity of the specific total enthalpy and
  existence, uniqueness, bound, and zero-density limit of the limit speed.
* `momentum_nonconservative_eq`, `velocity_dot_momentum_eq`, `exact_continuity_enthalpy_eq`,
  `quasilinear_fastMagnetosonic_eq`, `quasilinear_eq_of_kappa_zero`: exact reduction of the
  conservative steady RMHD system to nonconservative and quasilinear form.
* `tendsto_lorentzFactor_c`, `tendsto_relativistic_enthalpy_ratio`, `tendsto_newtonian_fluxes`,
  `tendsto_newtonian_euler_fluxes`: Newtonian limit (`c → ∞`) to 2D steady magnetogasdynamics and
  Euler fluxes.
* `quadraticEOS`, `baryonDensity_quadraticEOS`, `quadraticEOS_magnetized`, `quadraticEOS_euler`,
  `isSteadyIrrotationalRMHD_uniform_witness`: concrete magnetized and unmagnetized equation-of-state
  instantiations and uniform-flow non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2306.13974v1`):
  * Section 1 (`\eqref{eq: 1.1}`, `\eqref{1.5}`): `EquationOfState`, `lorentzFactor`,
    `totalPressure`, `totalEnthalpy`, `IsSteadyIrrotationalRMHD`.
  * Section 2 (`\eqref{eq: 2.1}`–`\eqref{eq: 2.11}`): `baryonDensity`,
    `hasDerivAt_baryonDensity`, `hasDerivAt_deriv_baryonDensity`,
    `hasDerivAt_enthalpy_div_baryonDensity`, `hasDerivAt_magneticPressure`,
    `hasDerivAt_totalEnthalpy_div_baryonDensity`, `bernoulli_matrix_det`,
    `partialFst_bernoulliQuantity_eq_zero`, `partialSnd_bernoulliQuantity_eq_zero`,
    `bernoulliQuantity_eq_const_on_rect`.
  * Section 2 (`Lemma 2.1`, lines 253–262): `exists_limitSpeed_of_bernoulli`.
  * Section 2 (`\eqref{eq: 2.13}`–`\eqref{eq: 2.16}`): `exact_continuity_enthalpy_eq`,
    `momentum_nonconservative_eq`, `velocity_dot_momentum_eq`, `quasilinear_fastMagnetosonic_eq`,
    `quasilinear_eq_of_kappa_zero`.
  * Section 5 (`Remark 5.1`, lines 1060–1070): `tendsto_lorentzFactor_c`,
    `tendsto_relativistic_enthalpy_ratio`, `tendsto_newtonian_fluxes`,
    `tendsto_newtonian_euler_fluxes`.

## Formalization Notes

* For nonzero magnetic constant `κ₀ ≠ 0`, the exact continuity identity derived from
  `\eqref{eq: 1.1}` is `i * ((γ u)_x + (γ v)_y) = -(γ u ρ_x + γ v ρ_y)` rather than having
  coefficient `i + κ₀^2 n^2` as written in `\eqref{eq: 2.13}`; combining this with
  `\eqref{eq: 2.15}` yields `\eqref{eq: 2.16}` with the fast magnetosonic speed
  `c_f = √((i p'(ρ) + κ₀^2 n^2) / (i + κ₀^2 n^2))` rather than `w = √(p'(ρ) + κ₀^2 n^2 / i)`.
  Both speeds coincide when `κ₀ = 0` (`quasilinear_eq_of_kappa_zero`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Normalized Lorentz Factor -/

/-- Normalized Lorentz factor `γ(q) = (1 - q^2)^(-1/2)` with the speed of light normalized to `1`.
Takes the totalized fallback value `0` outside `|q| < 1`. -/
def lorentzFactor (q : ℝ) : ℝ := (Real.sqrt (1 - q ^ 2))⁻¹

/-- Definitional unfolding of `lorentzFactor`. -/
theorem lorentzFactor_def (q : ℝ) : lorentzFactor q = (Real.sqrt (1 - q ^ 2))⁻¹ := rfl

@[simp] theorem lorentzFactor_zero : lorentzFactor 0 = 1 := by simp [lorentzFactor_def]
@[simp] theorem lorentzFactor_neg (q : ℝ) : lorentzFactor (-q) = lorentzFactor q := by
  simp [lorentzFactor_def]

/-- Evaluating `lorentzFactor` at `√(u^2 + v^2)` eliminates the inner square root. -/
theorem lorentzFactor_sqrt_sq_add_sq (u v : ℝ) :
    lorentzFactor (Real.sqrt (u ^ 2 + v ^ 2)) = (Real.sqrt (1 - (u ^ 2 + v ^ 2)))⁻¹ := by
  rw [lorentzFactor_def, Real.sq_sqrt (by positivity)]

/-- The Lorentz factor is strictly positive for subluminal speeds `q^2 < 1`. -/
theorem lorentzFactor_pos {q : ℝ} (hq : q ^ 2 < 1) : 0 < lorentzFactor q :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))

/-- The Lorentz factor is at least `1` for subluminal speeds `q^2 < 1`. -/
theorem lorentzFactor_ge_one {q : ℝ} (hq : q ^ 2 < 1) : 1 ≤ lorentzFactor q := by
  rw [lorentzFactor_def]
  exact (one_le_inv₀ (Real.sqrt_pos.mpr (by linarith))).mpr
    (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg q]))

/-- Squared Lorentz factor identity `γ(q)^2 = (1 - q^2)⁻¹` for `q^2 < 1`. -/
theorem lorentzFactor_sq {q : ℝ} (hq : q ^ 2 < 1) : lorentzFactor q ^ 2 = (1 - q ^ 2)⁻¹ := by
  rw [lorentzFactor_def, inv_pow, Real.sq_sqrt (by linarith)]

/-- Multiplicative identity `γ(q)^2 * (1 - q^2) = 1` for `q^2 < 1`. -/
theorem lorentzFactor_sq_mul_sub {q : ℝ} (hq : q ^ 2 < 1) :
    lorentzFactor q ^ 2 * (1 - q ^ 2) = 1 := by
  rw [lorentzFactor_sq hq, inv_mul_cancel₀ (by linarith)]

/-- Relativistic identity `γ(q)^2 - 1 = γ(q)^2 * q^2` for `q^2 < 1`. -/
theorem lorentzFactor_sq_sub_one {q : ℝ} (hq : q ^ 2 < 1) :
    lorentzFactor q ^ 2 - 1 = lorentzFactor q ^ 2 * q ^ 2 := by
  linarith [lorentzFactor_sq_mul_sub hq]

/-- Derivative of the Lorentz factor: `γ'(q) = γ(q)^3 * q` for `q^2 < 1`. -/
theorem hasDerivAt_lorentzFactor {q : ℝ} (hq : q ^ 2 < 1) :
    HasDerivAt lorentzFactor (lorentzFactor q ^ 3 * q) q := by
  have hpos : 0 < 1 - q ^ 2 := by linarith
  have hs : Real.sqrt (1 - q ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - (2 : ℕ) * q ^ (2 - 1)) q :=
    (hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_pow 2 q)
  refine ((h1.sqrt (ne_of_gt hpos)).fun_inv hs).congr_deriv ?_
  rw [lorentzFactor_def]
  field_simp [hs]
  ring

/-- The Lorentz factor is smooth (`C^∞`) on `(-1, 1)`. -/
theorem contDiffOn_lorentzFactor : ContDiffOn ℝ ∞ lorentzFactor (Set.Ioo (-1 : ℝ) 1) := by
  have hsub : ContDiffOn ℝ ∞ (fun q : ℝ ↦ 1 - q ^ 2) (Set.Ioo (-1 : ℝ) 1) :=
    contDiffOn_const.sub (contDiffOn_id.pow 2)
  exact (hsub.sqrt fun q hq ↦ by nlinarith [hq.1, hq.2]).inv fun q hq ↦
    ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hq.1, hq.2]))

/-! ### 2. Equation of State and Thermodynamic Quantities -/

/-- Proper baryon number density `n(ρ) = n₀ * exp (∫ s in ρ₀..ρ, (s + p s)⁻¹)` determined by a
pressure law `p` and reference state `(ρ₀, n₀)`. -/
def baryonDensityOf (p : ℝ → ℝ) (ρ₀ n₀ ρ : ℝ) : ℝ :=
  n₀ * Real.exp (∫ s in ρ₀..ρ, (s + p s)⁻¹)

/-- Definitional unfolding of `baryonDensityOf`. -/
theorem baryonDensityOf_def (p : ℝ → ℝ) (ρ₀ n₀ ρ : ℝ) :
    baryonDensityOf p ρ₀ n₀ ρ = n₀ * Real.exp (∫ s in ρ₀..ρ, (s + p s)⁻¹) := rfl

@[simp] theorem baryonDensityOf_self (p : ℝ → ℝ) (ρ₀ n₀ : ℝ) :
    baryonDensityOf p ρ₀ n₀ ρ₀ = n₀ := by simp [baryonDensityOf_def]

/-- Thermodynamic equation of state for two-dimensional steady isentropic relativistic MHD with a
perpendicular frozen-in magnetic field `H / (n γ) = κ₀` and a general `C⁴` convex pressure law
`p(ρ)` on `(0, ρMax)` satisfying subluminal magneto-acoustic speed squared `w^2 < 1`. -/
@[ext]
structure EquationOfState where
  /-- Gas pressure `p(ρ)` as a function of total mass-energy density `ρ`. -/
  p : ℝ → ℝ
  /-- Upper bound `ρMax` of the admissible mass-energy density interval `(0, ρMax)`. -/
  ρMax : ℝ
  /-- Positivity of `ρMax`. -/
  hρMax : 0 < ρMax
  /-- Reference mass-energy density `ρ₀ ∈ (0, ρMax)`. -/
  ρ₀ : ℝ
  /-- Positivity of the reference mass-energy density `ρ₀`. -/
  hρ₀_pos : 0 < ρ₀
  /-- Strict upper bound `ρ₀ < ρMax`. -/
  hρ₀_lt : ρ₀ < ρMax
  /-- Reference proper baryon number density `n₀ = n(ρ₀) > 0`. -/
  n₀ : ℝ
  /-- Positivity of the reference baryon number density `n₀`. -/
  hn₀_pos : 0 < n₀
  /-- Frozen-in magnetic constant `κ₀ = H / (n γ)`. -/
  κ₀ : ℝ
  /-- Average rest mass `m > 0` per baryon particle. -/
  m : ℝ
  /-- Positivity of the average rest mass `m`. -/
  hm_pos : 0 < m
  /-- `C⁴` regularity of the pressure law on `(0, ρMax)`. -/
  p_contDiff : ContDiffOn ℝ 4 p (Set.Ioo 0 ρMax)
  /-- Strict positivity of gas pressure on `(0, ρMax)`. -/
  p_pos : ∀ ρ ∈ Set.Ioo 0 ρMax, 0 < p ρ
  /-- Strict positivity of `p'(ρ)` on `(0, ρMax)`. -/
  p_deriv_pos : ∀ ρ ∈ Set.Ioo 0 ρMax, 0 < deriv p ρ
  /-- Strict convexity `p''(ρ) > 0` on `(0, ρMax)`. -/
  p_deriv2_pos : ∀ ρ ∈ Set.Ioo 0 ρMax, 0 < deriv (deriv p) ρ
  /-- Subluminal magneto-acoustic speed squared `p'(ρ) + κ₀^2 n(ρ)^2 / (ρ + p(ρ)) < 1`. -/
  soundSpeed_sq_lt_one : ∀ ρ ∈ Set.Ioo 0 ρMax,
    deriv p ρ + κ₀ ^ 2 * baryonDensityOf p ρ₀ n₀ ρ ^ 2 / (ρ + p ρ) < 1

/-- Proper baryon number density `n(ρ)` associated with `eos`. -/
def baryonDensity (eos : EquationOfState) (ρ : ℝ) : ℝ :=
  baryonDensityOf eos.p eos.ρ₀ eos.n₀ ρ

/-- Gas enthalpy per unit volume `i(ρ) = ρ + p(ρ)`. -/
def enthalpy (eos : EquationOfState) (ρ : ℝ) : ℝ := ρ + eos.p ρ

/-- Magnetic pressure `p_m(ρ) = (1/2) κ₀^2 n(ρ)^2` under the frozen-in condition `H = κ₀ n γ`. -/
def magneticPressure (eos : EquationOfState) (ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2

/-- Total pressure `p^tot(ρ) = p(ρ) + p_m(ρ)`. -/
def totalPressure (eos : EquationOfState) (ρ : ℝ) : ℝ :=
  eos.p ρ + magneticPressure eos ρ

/-- Total magneto-fluid enthalpy `i(ρ) + κ₀^2 n(ρ)^2 = ρ + p(ρ) + H^2 / γ^2`. -/
def totalEnthalpy (eos : EquationOfState) (ρ : ℝ) : ℝ :=
  enthalpy eos ρ + eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2

/-- Magneto-acoustic speed squared `w^2(ρ) = p'(ρ) + κ₀^2 n(ρ)^2 / (ρ + p(ρ))`. -/
def magnetoAcousticSpeedSq (eos : EquationOfState) (ρ : ℝ) : ℝ :=
  deriv eos.p ρ + eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2 / enthalpy eos ρ

/-- Magneto-acoustic speed `w(ρ) = √(w^2(ρ))`. -/
def magnetoAcousticSpeed (eos : EquationOfState) (ρ : ℝ) : ℝ :=
  Real.sqrt (magnetoAcousticSpeedSq eos ρ)

/-- Fast magnetosonic speed squared `c_f^2(ρ) = (i p'(ρ) + κ₀^2 n(ρ)^2) / (i + κ₀^2 n(ρ)^2)`
arising from the exact quasilinear reduction of the steady relativistic MHD system. -/
def fastMagnetosonicSpeedSq (eos : EquationOfState) (ρ : ℝ) : ℝ :=
  (enthalpy eos ρ * deriv eos.p ρ + eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2) /
    totalEnthalpy eos ρ

/-- Fast magnetosonic speed `c_f(ρ) = √(c_f^2(ρ))`. -/
def fastMagnetosonicSpeed (eos : EquationOfState) (ρ : ℝ) : ℝ :=
  Real.sqrt (fastMagnetosonicSpeedSq eos ρ)

/-- Relativistic Bernoulli invariant `γ(q) * (i(ρ) + κ₀^2 n(ρ)^2) / n(ρ)`. -/
def bernoulliQuantity (eos : EquationOfState) (ρ q : ℝ) : ℝ :=
  lorentzFactor q * totalEnthalpy eos ρ / baryonDensity eos ρ

/-- Definitional unfolding of `baryonDensity`. -/
theorem baryonDensity_def (eos : EquationOfState) (ρ : ℝ) :
    baryonDensity eos ρ = eos.n₀ * Real.exp (∫ s in eos.ρ₀..ρ, (s + eos.p s)⁻¹) := rfl
/-- Definitional unfolding of `enthalpy`. -/
theorem enthalpy_def (eos : EquationOfState) (ρ : ℝ) : enthalpy eos ρ = ρ + eos.p ρ := rfl
/-- Definitional unfolding of `magneticPressure`. -/
theorem magneticPressure_def (eos : EquationOfState) (ρ : ℝ) :
    magneticPressure eos ρ = (1 / 2 : ℝ) * eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2 := rfl
/-- Definitional unfolding of `totalPressure`. -/
theorem totalPressure_def (eos : EquationOfState) (ρ : ℝ) :
    totalPressure eos ρ = eos.p ρ + magneticPressure eos ρ := rfl
/-- Definitional unfolding of `totalEnthalpy`. -/
theorem totalEnthalpy_def (eos : EquationOfState) (ρ : ℝ) :
    totalEnthalpy eos ρ = enthalpy eos ρ + eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2 := rfl
/-- Definitional unfolding of `magnetoAcousticSpeedSq`. -/
theorem magnetoAcousticSpeedSq_def (eos : EquationOfState) (ρ : ℝ) :
    magnetoAcousticSpeedSq eos ρ =
      deriv eos.p ρ + eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2 / enthalpy eos ρ := rfl
/-- Definitional unfolding of `magnetoAcousticSpeed`. -/
theorem magnetoAcousticSpeed_def (eos : EquationOfState) (ρ : ℝ) :
    magnetoAcousticSpeed eos ρ = Real.sqrt (magnetoAcousticSpeedSq eos ρ) := rfl
/-- Definitional unfolding of `fastMagnetosonicSpeedSq`. -/
theorem fastMagnetosonicSpeedSq_def (eos : EquationOfState) (ρ : ℝ) :
    fastMagnetosonicSpeedSq eos ρ =
      (enthalpy eos ρ * deriv eos.p ρ + eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2) /
        totalEnthalpy eos ρ := rfl
/-- Definitional unfolding of `fastMagnetosonicSpeed`. -/
theorem fastMagnetosonicSpeed_def (eos : EquationOfState) (ρ : ℝ) :
    fastMagnetosonicSpeed eos ρ = Real.sqrt (fastMagnetosonicSpeedSq eos ρ) := rfl
/-- Definitional unfolding of `bernoulliQuantity`. -/
theorem bernoulliQuantity_def (eos : EquationOfState) (ρ q : ℝ) :
    bernoulliQuantity eos ρ q =
      lorentzFactor q * totalEnthalpy eos ρ / baryonDensity eos ρ := rfl

@[simp] theorem baryonDensity_at_base (eos : EquationOfState) :
    baryonDensity eos eos.ρ₀ = eos.n₀ := baryonDensityOf_self eos.p eos.ρ₀ eos.n₀

/-- Proper baryon number density is strictly positive everywhere. -/
theorem baryonDensity_pos (eos : EquationOfState) (ρ : ℝ) : 0 < baryonDensity eos ρ :=
  mul_pos eos.hn₀_pos (Real.exp_pos _)

/-- Gas enthalpy is strictly positive on `(0, ρMax)`. -/
theorem enthalpy_pos (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    0 < enthalpy eos ρ := add_pos hρ.1 (eos.p_pos ρ hρ)

/-- Magnetic pressure is nonnegative. -/
theorem magneticPressure_nonneg (eos : EquationOfState) (ρ : ℝ) : 0 ≤ magneticPressure eos ρ := by
  rw [magneticPressure_def]; positivity

/-- Total pressure is strictly positive on `(0, ρMax)`. -/
theorem totalPressure_pos (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    0 < totalPressure eos ρ :=
  add_pos_of_pos_of_nonneg (eos.p_pos ρ hρ) (magneticPressure_nonneg eos ρ)

/-- Total enthalpy is strictly positive on `(0, ρMax)`. -/
theorem totalEnthalpy_pos (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    0 < totalEnthalpy eos ρ :=
  add_pos_of_pos_of_nonneg (enthalpy_pos eos hρ) (by positivity)

/-- The Bernoulli quantity is strictly positive for admissible density and subluminal speed. -/
theorem bernoulliQuantity_pos (eos : EquationOfState) {ρ q : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) (hq : q ^ 2 < 1) : 0 < bernoulliQuantity eos ρ q :=
  div_pos (mul_pos (lorentzFactor_pos hq) (totalEnthalpy_pos eos hρ)) (baryonDensity_pos eos ρ)

private lemma hasDerivAt_p (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    HasDerivAt eos.p (deriv eos.p ρ) ρ :=
  ((eos.p_contDiff.contDiffAt (isOpen_Ioo.mem_nhds hρ)).differentiableAt (by norm_num)).hasDerivAt

private lemma contDiffOn_inv_enthalpy (eos : EquationOfState) :
    ContDiffOn ℝ 4 (fun s ↦ (s + eos.p s)⁻¹) (Set.Ioo 0 eos.ρMax) :=
  (contDiffOn_id.add eos.p_contDiff).inv fun _ hs ↦ ne_of_gt (enthalpy_pos eos hs)

private lemma hasDerivAt_logBaryonIntegral (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    HasDerivAt (fun x ↦ ∫ s in eos.ρ₀..x, (s + eos.p s)⁻¹) (enthalpy eos ρ)⁻¹ ρ := by
  have hcont := (contDiffOn_inv_enthalpy eos).continuousOn
  have hρ₀ : eos.ρ₀ ∈ Set.Ioo 0 eos.ρMax := ⟨eos.hρ₀_pos, eos.hρ₀_lt⟩
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.mono ((convex_Ioo 0 eos.ρMax).ordConnected.uIcc_subset hρ₀ hρ)).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo ρ hρ)
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hρ))

/-- First derivative of the baryon number density: `n'(ρ) = n(ρ) / (ρ + p(ρ))`. -/
theorem hasDerivAt_baryonDensity (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    HasDerivAt (baryonDensity eos) (baryonDensity eos ρ / enthalpy eos ρ) ρ := by
  refine (((hasDerivAt_logBaryonIntegral eos hρ).exp).const_mul eos.n₀).congr_deriv ?_
  rw [baryonDensity_def]; ring

/-- Formula for `deriv (baryonDensity eos) ρ` on `(0, ρMax)`. -/
theorem deriv_baryonDensity (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    deriv (baryonDensity eos) ρ = baryonDensity eos ρ / enthalpy eos ρ :=
  (hasDerivAt_baryonDensity eos hρ).deriv

/-- Strict positivity of `n'(ρ)` on `(0, ρMax)`. -/
theorem deriv_baryonDensity_pos (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    0 < deriv (baryonDensity eos) ρ := by
  rw [deriv_baryonDensity eos hρ]
  exact div_pos (baryonDensity_pos eos ρ) (enthalpy_pos eos hρ)

/-- `C⁴` regularity of the baryon number density `n(ρ)` on `(0, ρMax)`. -/
theorem contDiffOn_baryonDensity (eos : EquationOfState) :
    ContDiffOn ℝ 4 (baryonDensity eos) (Set.Ioo 0 eos.ρMax) := by
  have hint_cd : ContDiffOn ℝ 4 (fun x ↦ ∫ s in eos.ρ₀..x, (s + eos.p s)⁻¹)
      (Set.Ioo 0 eos.ρMax) := by
    rw [show (4 : WithTop ℕ∞) = 3 + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun x hx ↦ (hasDerivAt_logBaryonIntegral eos hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h,
      ((contDiffOn_inv_enthalpy eos).of_le (by norm_num)).congr fun x hx ↦
        (hasDerivAt_logBaryonIntegral eos hx).deriv⟩
  exact contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn hint_cd)

/-- Strict monotonicity of the baryon number density `n(ρ)` on `(0, ρMax)`. -/
theorem strictMonoOn_baryonDensity (eos : EquationOfState) :
    StrictMonoOn (baryonDensity eos) (Set.Ioo 0 eos.ρMax) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 eos.ρMax)
    (contDiffOn_baryonDensity eos).continuousOn
    (fun _ hρ ↦ deriv_baryonDensity_pos eos (interior_Ioo.subset hρ))

/-- Second derivative of the baryon number density: `n''(ρ) = -p'(ρ) n(ρ) / (ρ + p(ρ))^2`. -/
theorem hasDerivAt_deriv_baryonDensity (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    HasDerivAt (deriv (baryonDensity eos))
      (-deriv eos.p ρ * baryonDensity eos ρ / enthalpy eos ρ ^ 2) ρ := by
  have heq : deriv (baryonDensity eos) =ᶠ[𝓝 ρ] fun s ↦ baryonDensity eos s / enthalpy eos s := by
    filter_upwards [isOpen_Ioo.mem_nhds hρ] with s hs; exact deriv_baryonDensity eos hs
  have hi : HasDerivAt (enthalpy eos) (1 + deriv eos.p ρ) ρ :=
    (hasDerivAt_id ρ).add (hasDerivAt_p eos hρ)
  have hi_ne : enthalpy eos ρ ≠ 0 := ne_of_gt (enthalpy_pos eos hρ)
  refine (((hasDerivAt_baryonDensity eos hρ).div hi hi_ne).congr_of_eventuallyEq
    heq).congr_deriv ?_
  field_simp [hi_ne]; ring

/-- Strict concavity of the baryon number density: `n''(ρ) < 0` on `(0, ρMax)`. -/
theorem deriv_deriv_baryonDensity_neg (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : deriv (deriv (baryonDensity eos)) ρ < 0 := by
  rw [(hasDerivAt_deriv_baryonDensity eos hρ).deriv, neg_mul, neg_div]
  exact neg_lt_zero.mpr (div_pos (mul_pos (eos.p_deriv_pos ρ hρ) (baryonDensity_pos eos ρ))
    (sq_pos_of_pos (enthalpy_pos eos hρ)))

/-- Gas sound speed squared satisfies `p'(ρ) < 1` on `(0, ρMax)`. -/
theorem p_deriv_lt_one (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    deriv eos.p ρ < 1 := by
  have hlt : deriv eos.p ρ + eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2 / enthalpy eos ρ < 1 :=
    eos.soundSpeed_sq_lt_one ρ hρ
  have hnonneg : 0 ≤ eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2 / enthalpy eos ρ :=
    div_nonneg (by positivity) (enthalpy_pos eos hρ).le
  linarith

/-- Strict positivity of `w^2(ρ)` on `(0, ρMax)`. -/
theorem magnetoAcousticSpeedSq_pos (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : 0 < magnetoAcousticSpeedSq eos ρ :=
  add_pos_of_pos_of_nonneg (eos.p_deriv_pos ρ hρ)
    (div_nonneg (by positivity) (enthalpy_pos eos hρ).le)

/-- Subluminality `w^2(ρ) < 1` on `(0, ρMax)`. -/
theorem magnetoAcousticSpeedSq_lt_one (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : magnetoAcousticSpeedSq eos ρ < 1 :=
  eos.soundSpeed_sq_lt_one ρ hρ

/-- Strict positivity of `w(ρ)` on `(0, ρMax)`. -/
theorem magnetoAcousticSpeed_pos (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : 0 < magnetoAcousticSpeed eos ρ :=
  Real.sqrt_pos.mpr (magnetoAcousticSpeedSq_pos eos hρ)

/-- Subluminality `w(ρ) < 1` on `(0, ρMax)`. -/
theorem magnetoAcousticSpeed_lt_one (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : magnetoAcousticSpeed eos ρ < 1 := by
  rw [magnetoAcousticSpeed_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (magnetoAcousticSpeedSq_pos eos hρ).le
    (magnetoAcousticSpeedSq_lt_one eos hρ)

/-- Square of the magneto-acoustic speed: `w(ρ)^2 = w^2(ρ)` on `(0, ρMax)`. -/
theorem magnetoAcousticSpeed_sq (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : magnetoAcousticSpeed eos ρ ^ 2 = magnetoAcousticSpeedSq eos ρ :=
  Real.sq_sqrt (magnetoAcousticSpeedSq_pos eos hρ).le

/-- Exact proportionality `i(ρ) w^2(ρ) = (i(ρ) + κ₀^2 n(ρ)^2) c_f^2(ρ)`. -/
theorem enthalpy_mul_magnetoAcousticSpeedSq (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    enthalpy eos ρ * magnetoAcousticSpeedSq eos ρ =
      totalEnthalpy eos ρ * fastMagnetosonicSpeedSq eos ρ := by
  have hi : enthalpy eos ρ ≠ 0 := ne_of_gt (enthalpy_pos eos hρ)
  have hI : totalEnthalpy eos ρ ≠ 0 := ne_of_gt (totalEnthalpy_pos eos hρ)
  rw [magnetoAcousticSpeedSq_def, fastMagnetosonicSpeedSq_def]
  field_simp [hi, hI]

/-- Strict positivity of `c_f^2(ρ)` on `(0, ρMax)`. -/
theorem fastMagnetosonicSpeedSq_pos (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : 0 < fastMagnetosonicSpeedSq eos ρ :=
  div_pos (add_pos_of_pos_of_nonneg (mul_pos (enthalpy_pos eos hρ) (eos.p_deriv_pos ρ hρ))
    (by positivity)) (totalEnthalpy_pos eos hρ)

/-- Subluminality `c_f^2(ρ) < 1` on `(0, ρMax)`. -/
theorem fastMagnetosonicSpeedSq_lt_one (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : fastMagnetosonicSpeedSq eos ρ < 1 := by
  rw [fastMagnetosonicSpeedSq_def, div_lt_one (totalEnthalpy_pos eos hρ), totalEnthalpy_def]
  nlinarith [p_deriv_lt_one eos hρ, enthalpy_pos eos hρ]

/-- Strict positivity of `c_f(ρ)` on `(0, ρMax)`. -/
theorem fastMagnetosonicSpeed_pos (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : 0 < fastMagnetosonicSpeed eos ρ :=
  Real.sqrt_pos.mpr (fastMagnetosonicSpeedSq_pos eos hρ)

/-- Subluminality `c_f(ρ) < 1` on `(0, ρMax)`. -/
theorem fastMagnetosonicSpeed_lt_one (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : fastMagnetosonicSpeed eos ρ < 1 := by
  rw [fastMagnetosonicSpeed_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (fastMagnetosonicSpeedSq_pos eos hρ).le
    (fastMagnetosonicSpeedSq_lt_one eos hρ)

/-- Square of the fast magnetosonic speed: `c_f(ρ)^2 = c_f^2(ρ)` on `(0, ρMax)`. -/
theorem fastMagnetosonicSpeed_sq (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    fastMagnetosonicSpeed eos ρ ^ 2 = fastMagnetosonicSpeedSq eos ρ :=
  Real.sq_sqrt (fastMagnetosonicSpeedSq_pos eos hρ).le

/-- In the unmagnetized limit `κ₀ = 0`, `c_f^2` coincides with `w^2`. -/
theorem fastMagnetosonicSpeedSq_eq_magnetoAcousticSpeedSq_of_kappa_zero
    {eos : EquationOfState} (hκ : eos.κ₀ = 0) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    fastMagnetosonicSpeedSq eos ρ = magnetoAcousticSpeedSq eos ρ := by
  have hi : enthalpy eos ρ ≠ 0 := ne_of_gt (enthalpy_pos eos hρ)
  rw [fastMagnetosonicSpeedSq_def, magnetoAcousticSpeedSq_def, totalEnthalpy_def, hκ]
  field_simp [hi]
  ring

/-- In the unmagnetized limit `κ₀ = 0`, `c_f` coincides with `w`. -/
theorem fastMagnetosonicSpeed_eq_magnetoAcousticSpeed_of_kappa_zero
    {eos : EquationOfState} (hκ : eos.κ₀ = 0) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    fastMagnetosonicSpeed eos ρ = magnetoAcousticSpeed eos ρ := by
  rw [fastMagnetosonicSpeed_def, magnetoAcousticSpeed_def,
    fastMagnetosonicSpeedSq_eq_magnetoAcousticSpeedSq_of_kappa_zero hκ hρ]

/-! ### 3. Thermodynamic Differential Identities -/

/-- `C⁴` regularity of `enthalpy eos` on `(0, ρMax)`. -/
theorem contDiffOn_enthalpy (eos : EquationOfState) :
    ContDiffOn ℝ 4 (enthalpy eos) (Set.Ioo 0 eos.ρMax) := contDiffOn_id.add eos.p_contDiff

/-- `C⁴` regularity of `totalPressure eos` on `(0, ρMax)`. -/
theorem contDiffOn_totalPressure (eos : EquationOfState) :
    ContDiffOn ℝ 4 (totalPressure eos) (Set.Ioo 0 eos.ρMax) :=
  eos.p_contDiff.add (contDiffOn_const.mul ((contDiffOn_baryonDensity eos).pow 2))

/-- `C⁴` regularity of `totalEnthalpy eos` on `(0, ρMax)`. -/
theorem contDiffOn_totalEnthalpy (eos : EquationOfState) :
    ContDiffOn ℝ 4 (totalEnthalpy eos) (Set.Ioo 0 eos.ρMax) :=
  (contDiffOn_enthalpy eos).add (contDiffOn_const.mul ((contDiffOn_baryonDensity eos).pow 2))

/-- `C⁴` regularity of specific total enthalpy `(i(ρ) + κ₀^2 n(ρ)^2) / n(ρ)` on `(0, ρMax)`. -/
theorem contDiffOn_totalEnthalpy_div_baryonDensity (eos : EquationOfState) :
    ContDiffOn ℝ 4 (fun ρ ↦ totalEnthalpy eos ρ / baryonDensity eos ρ) (Set.Ioo 0 eos.ρMax) :=
  (contDiffOn_totalEnthalpy eos).div (contDiffOn_baryonDensity eos)
    fun ρ _ ↦ ne_of_gt (baryonDensity_pos eos ρ)

/-- Isentropic first law of thermodynamics: `d/dρ (i(ρ) / n(ρ)) = p'(ρ) / n(ρ)`. -/
theorem hasDerivAt_enthalpy_div_baryonDensity (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    HasDerivAt (fun s ↦ enthalpy eos s / baryonDensity eos s)
      (deriv eos.p ρ / baryonDensity eos ρ) ρ := by
  have hi : HasDerivAt (enthalpy eos) (1 + deriv eos.p ρ) ρ :=
    (hasDerivAt_id ρ).add (hasDerivAt_p eos hρ)
  have hn_ne : baryonDensity eos ρ ≠ 0 := ne_of_gt (baryonDensity_pos eos ρ)
  have hi_ne : enthalpy eos ρ ≠ 0 := ne_of_gt (enthalpy_pos eos hρ)
  refine (hi.div (hasDerivAt_baryonDensity eos hρ) hn_ne).congr_deriv ?_
  field_simp [hn_ne, hi_ne]; ring

/-- Derivative of magnetic pressure: `d/dρ p_m(ρ) = κ₀^2 n(ρ)^2 / i(ρ)`. -/
theorem hasDerivAt_magneticPressure (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    HasDerivAt (magneticPressure eos)
      (eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2 / enthalpy eos ρ) ρ := by
  have hi_ne : enthalpy eos ρ ≠ 0 := ne_of_gt (enthalpy_pos eos hρ)
  refine (((hasDerivAt_baryonDensity eos hρ).fun_pow 2).const_mul
    ((1 / 2 : ℝ) * eos.κ₀ ^ 2)).congr_deriv ?_
  field_simp [hi_ne]; ring

/-- Derivative of total pressure: `d/dρ p^tot(ρ) = w^2(ρ)`. -/
theorem hasDerivAt_totalPressure (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    HasDerivAt (totalPressure eos) (magnetoAcousticSpeedSq eos ρ) ρ :=
  (hasDerivAt_p eos hρ).add (hasDerivAt_magneticPressure eos hρ)

/-- Specific total enthalpy thermodynamic identity:
`d/dρ ((i(ρ) + κ₀^2 n(ρ)^2) / n(ρ)) = w^2(ρ) / n(ρ)`. -/
theorem hasDerivAt_totalEnthalpy_div_baryonDensity (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    HasDerivAt (fun s ↦ totalEnthalpy eos s / baryonDensity eos s)
      (magnetoAcousticSpeedSq eos ρ / baryonDensity eos ρ) ρ := by
  have hsplit : (fun s ↦ totalEnthalpy eos s / baryonDensity eos s) =
      fun s ↦ enthalpy eos s / baryonDensity eos s + eos.κ₀ ^ 2 * baryonDensity eos s := by
    ext s; rw [totalEnthalpy_def]; field_simp [ne_of_gt (baryonDensity_pos eos s)]
  rw [hsplit]
  refine ((hasDerivAt_enthalpy_div_baryonDensity eos hρ).add
    ((hasDerivAt_baryonDensity eos hρ).const_mul (eos.κ₀ ^ 2))).congr_deriv ?_
  rw [magnetoAcousticSpeedSq_def]
  field_simp [ne_of_gt (baryonDensity_pos eos ρ), ne_of_gt (enthalpy_pos eos hρ)]

/-- Derivative of the magneto-acoustic speed squared:
`d/dρ (w^2(ρ)) = p''(ρ) + κ₀^2 n(ρ)^2 (1 - p'(ρ)) / i(ρ)^2`. -/
theorem hasDerivAt_magnetoAcousticSpeedSq (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    HasDerivAt (magnetoAcousticSpeedSq eos)
      (deriv (deriv eos.p) ρ +
        eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2 * (1 - deriv eos.p ρ) / enthalpy eos ρ ^ 2) ρ := by
  have hp' : HasDerivAt (deriv eos.p) (deriv (deriv eos.p) ρ) ρ :=
    (((eos.p_contDiff.deriv_of_isOpen isOpen_Ioo (m := 3) (by norm_num)).contDiffAt
      (isOpen_Ioo.mem_nhds hρ)).differentiableAt (by norm_num)).hasDerivAt
  have hi : HasDerivAt (enthalpy eos) (1 + deriv eos.p ρ) ρ :=
    (hasDerivAt_id ρ).add (hasDerivAt_p eos hρ)
  have hi_ne : enthalpy eos ρ ≠ 0 := ne_of_gt (enthalpy_pos eos hρ)
  have hquot := (((hasDerivAt_baryonDensity eos hρ).fun_pow 2).const_mul (eos.κ₀ ^ 2)).div hi hi_ne
  refine (hp'.add hquot).congr_deriv ?_
  field_simp [hi_ne]; ring

/-! ### 4. Steady Isentropic Irrotational RMHD System and Bernoulli's Law -/

/-- A `C¹` steady, isentropic, irrotational two-dimensional relativistic magnetohydrodynamics
solution `(ρ, u, v)` on a planar domain `Ω` under equation of state `eos`, satisfying
irrotationality (`u_y = v_x`), mass conservation, and `x`- and `y`-momentum conservation. -/
structure IsSteadyIrrotationalRMHD (eos : EquationOfState) (Ω : Set (ℝ × ℝ))
    (ρ u v : ℝ × ℝ → ℝ) : Prop where
  /-- `C¹` regularity of mass-energy density `ρ` on `Ω`. -/
  contDiffOn_ρ : ContDiffOn ℝ 1 ρ Ω
  /-- `C¹` regularity of horizontal velocity `u` on `Ω`. -/
  contDiffOn_u : ContDiffOn ℝ 1 u Ω
  /-- `C¹` regularity of vertical velocity `v` on `Ω`. -/
  contDiffOn_v : ContDiffOn ℝ 1 v Ω
  /-- Density stays in the admissible thermodynamic range `(0, ρMax)`. -/
  ρ_mem : ∀ p ∈ Ω, ρ p ∈ Set.Ioo 0 eos.ρMax
  /-- Velocity is nonzero and strictly subluminal: `0 < u^2 + v^2 < 1`. -/
  speed_sq_mem : ∀ p ∈ Ω, 0 < u p ^ 2 + v p ^ 2 ∧ u p ^ 2 + v p ^ 2 < 1
  /-- Irrotationality condition `u_y = v_x`. -/
  irrotational : ∀ p ∈ Ω, partialSnd u p = partialFst v p
  /-- Conservation of baryon mass: `(n γ u)_x + (n γ v)_y = 0`. -/
  mass_conservation : ∀ p ∈ Ω,
    partialFst (fun x ↦ baryonDensity eos (ρ x) *
        lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) * u x) p +
      partialSnd (fun x ↦ baryonDensity eos (ρ x) *
        lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) * v x) p = 0
  /-- Conservation of `x`-momentum. -/
  momentum_x : ∀ p ∈ Ω,
    partialFst (fun x ↦ totalEnthalpy eos (ρ x) *
        lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * u x ^ 2 +
        totalPressure eos (ρ x)) p +
      partialSnd (fun x ↦ totalEnthalpy eos (ρ x) *
        lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * u x * v x) p = 0
  /-- Conservation of `y`-momentum. -/
  momentum_y : ∀ p ∈ Ω,
    partialFst (fun x ↦ totalEnthalpy eos (ρ x) *
        lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * u x * v x) p +
      partialSnd (fun x ↦ totalEnthalpy eos (ρ x) *
        lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * v x ^ 2 +
        totalPressure eos (ρ x)) p = 0

private lemma contDiffOn_gammaField {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v) :
    ContDiffOn ℝ 1 (fun x ↦ lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2))) Ω := by
  have heq : (fun x ↦ lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2))) =
      fun x ↦ (Real.sqrt (1 - (u x ^ 2 + v x ^ 2)))⁻¹ := by
    ext x; exact lorentzFactor_sqrt_sq_add_sq (u x) (v x)
  rw [heq]
  have hsub : ContDiffOn ℝ 1 (fun x ↦ 1 - (u x ^ 2 + v x ^ 2)) Ω :=
    contDiffOn_const.sub ((hsol.contDiffOn_u.pow 2).add (hsol.contDiffOn_v.pow 2))
  exact (hsub.sqrt fun x hx ↦ by linarith [(hsol.speed_sq_mem x hx).2]).inv fun x hx ↦
    ne_of_gt (Real.sqrt_pos.mpr (by linarith [(hsol.speed_sq_mem x hx).2]))

private lemma contDiffOn_bernoulliField {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v) :
    ContDiffOn ℝ 1
      (fun x ↦ bernoulliQuantity eos (ρ x) (Real.sqrt (u x ^ 2 + v x ^ 2))) Ω := by
  have heq : (fun x ↦ bernoulliQuantity eos (ρ x) (Real.sqrt (u x ^ 2 + v x ^ 2))) =
      fun x ↦ lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) *
        (totalEnthalpy eos (ρ x) / baryonDensity eos (ρ x)) := by
    ext x; rw [bernoulliQuantity_def, mul_div_assoc]
  rw [heq]
  exact (contDiffOn_gammaField hsol).mul
    (((contDiffOn_totalEnthalpy_div_baryonDensity eos).of_le (by norm_num)).comp
      hsol.contDiffOn_ρ hsol.ρ_mem)

private lemma hasDerivAt_gammaSlice {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hq : a t ^ 2 + b t ^ 2 < 1) :
    HasDerivAt (fun s ↦ lorentzFactor (Real.sqrt (a s ^ 2 + b s ^ 2)))
      (lorentzFactor (Real.sqrt (a t ^ 2 + b t ^ 2)) ^ 3 * (a t * a' + b t * b')) t := by
  have heq : (fun s ↦ lorentzFactor (Real.sqrt (a s ^ 2 + b s ^ 2))) =
      fun s ↦ (Real.sqrt (1 - (a s ^ 2 + b s ^ 2)))⁻¹ := by
    ext s; exact lorentzFactor_sqrt_sq_add_sq (a s) (b s)
  rw [heq]
  have hpos : 0 < 1 - (a t ^ 2 + b t ^ 2) := by linarith
  have hs : Real.sqrt (1 - (a t ^ 2 + b t ^ 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsub : HasDerivAt (fun s ↦ 1 - (a s ^ 2 + b s ^ 2))
      (0 - ((2 : ℕ) * a t ^ (2 - 1) * a' + (2 : ℕ) * b t ^ (2 - 1) * b')) t :=
    (hasDerivAt_const t (1 : ℝ)).sub ((ha.fun_pow 2).add (hb.fun_pow 2))
  refine ((hsub.sqrt (ne_of_gt hpos)).fun_inv hs).congr_deriv ?_
  rw [lorentzFactor_sqrt_sq_add_sq]
  field_simp [hs]; ring

private lemma partialFst_gammaField {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (fun x ↦ lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2))) p =
      lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2)) ^ 3 *
        (u p * partialFst u p + v p * partialFst v p) :=
  (hasDerivAt_gammaSlice (hsol.contDiffOn_u.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    (hsol.contDiffOn_v.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    (hsol.speed_sq_mem p hp).2).deriv

private lemma partialSnd_gammaField {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (fun x ↦ lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2))) p =
      lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2)) ^ 3 *
        (u p * partialSnd u p + v p * partialSnd v p) :=
  (hasDerivAt_gammaSlice (hsol.contDiffOn_u.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
    (hsol.contDiffOn_v.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
    (hsol.speed_sq_mem p hp).2).deriv

private lemma momentum_x_expanded {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let γ := lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2))
    let n := baryonDensity eos (ρ p)
    let B := fun x ↦ bernoulliQuantity eos (ρ x) (Real.sqrt (u x ^ 2 + v x ^ 2))
    n * γ * u p ^ 2 * partialFst B p + n * γ * u p * v p * partialSnd B p +
      totalEnthalpy eos (ρ p) * γ ^ 2 * u p * partialFst u p +
      totalEnthalpy eos (ρ p) * γ ^ 2 * v p * partialSnd u p +
      partialFst (fun x ↦ totalPressure eos (ρ x)) p = 0 := by
  set B := fun x ↦ bernoulliQuantity eos (ρ x) (Real.sqrt (u x ^ 2 + v x ^ 2))
  set Fx := fun x ↦ baryonDensity eos (ρ x) *
    lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) * u x
  set Fy := fun x ↦ baryonDensity eos (ρ x) *
    lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) * v x
  have hn_cd : ContDiffOn ℝ 1 (fun x ↦ baryonDensity eos (ρ x)) Ω :=
    ((contDiffOn_baryonDensity eos).of_le (by norm_num)).comp hsol.contDiffOn_ρ hsol.ρ_mem
  have hFx_cd : ContDiffOn ℝ 1 Fx Ω :=
    (hn_cd.mul (contDiffOn_gammaField hsol)).mul hsol.contDiffOn_u
  have hFy_cd : ContDiffOn ℝ 1 Fy Ω :=
    (hn_cd.mul (contDiffOn_gammaField hsol)).mul hsol.contDiffOn_v
  have hB_cd := contDiffOn_bernoulliField hsol
  have hBu_cd := hB_cd.mul hsol.contDiffOn_u
  have hP_cd : ContDiffOn ℝ 1 (fun x ↦ totalPressure eos (ρ x)) Ω :=
    ((contDiffOn_totalPressure eos).of_le (by norm_num)).comp hsol.contDiffOn_ρ hsol.ρ_mem
  have hm1 : (fun x ↦ totalEnthalpy eos (ρ x) *
      lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * u x ^ 2 + totalPressure eos (ρ x)) =
      fun x ↦ Fx x * (B x * u x) + totalPressure eos (ρ x) := by
    ext x; simp only [Fx, B, bernoulliQuantity_def]
    field_simp [ne_of_gt (baryonDensity_pos eos (ρ x))]
  have hm2 : (fun x ↦ totalEnthalpy eos (ρ x) *
      lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * u x * v x) =
      fun x ↦ Fy x * (B x * u x) := by
    ext x; simp only [Fy, B, bernoulliQuantity_def]
    field_simp [ne_of_gt (baryonDensity_pos eos (ρ x))]
  have hmom := hsol.momentum_x p hp
  rw [hm1, hm2, (hFx_cd.mul hBu_cd).partialFst_add hP_cd hΩ hp,
    hFx_cd.partialFst_mul hBu_cd hΩ hp, hFy_cd.partialSnd_mul hBu_cd hΩ hp,
    hB_cd.partialFst_mul hsol.contDiffOn_u hΩ hp,
    hB_cd.partialSnd_mul hsol.contDiffOn_u hΩ hp] at hmom
  have hBval : B p * baryonDensity eos (ρ p) =
      lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2)) * totalEnthalpy eos (ρ p) :=
    div_mul_cancel₀ _ (ne_of_gt (baryonDensity_pos eos (ρ p)))
  dsimp only [Fx, Fy] at hmom ⊢
  linear_combination hmom - (B p * u p) * hsol.mass_conservation p hp -
    (lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2)) *
      (u p * partialFst u p + v p * partialSnd u p)) * hBval

private lemma momentum_y_expanded {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let γ := lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2))
    let n := baryonDensity eos (ρ p)
    let B := fun x ↦ bernoulliQuantity eos (ρ x) (Real.sqrt (u x ^ 2 + v x ^ 2))
    n * γ * u p * v p * partialFst B p + n * γ * v p ^ 2 * partialSnd B p +
      totalEnthalpy eos (ρ p) * γ ^ 2 * u p * partialFst v p +
      totalEnthalpy eos (ρ p) * γ ^ 2 * v p * partialSnd v p +
      partialSnd (fun x ↦ totalPressure eos (ρ x)) p = 0 := by
  set B := fun x ↦ bernoulliQuantity eos (ρ x) (Real.sqrt (u x ^ 2 + v x ^ 2))
  set Fx := fun x ↦ baryonDensity eos (ρ x) *
    lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) * u x
  set Fy := fun x ↦ baryonDensity eos (ρ x) *
    lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) * v x
  have hn_cd : ContDiffOn ℝ 1 (fun x ↦ baryonDensity eos (ρ x)) Ω :=
    ((contDiffOn_baryonDensity eos).of_le (by norm_num)).comp hsol.contDiffOn_ρ hsol.ρ_mem
  have hFx_cd : ContDiffOn ℝ 1 Fx Ω :=
    (hn_cd.mul (contDiffOn_gammaField hsol)).mul hsol.contDiffOn_u
  have hFy_cd : ContDiffOn ℝ 1 Fy Ω :=
    (hn_cd.mul (contDiffOn_gammaField hsol)).mul hsol.contDiffOn_v
  have hB_cd := contDiffOn_bernoulliField hsol
  have hBv_cd := hB_cd.mul hsol.contDiffOn_v
  have hP_cd : ContDiffOn ℝ 1 (fun x ↦ totalPressure eos (ρ x)) Ω :=
    ((contDiffOn_totalPressure eos).of_le (by norm_num)).comp hsol.contDiffOn_ρ hsol.ρ_mem
  have hm1 : (fun x ↦ totalEnthalpy eos (ρ x) *
      lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * u x * v x) =
      fun x ↦ Fx x * (B x * v x) := by
    ext x; simp only [Fx, B, bernoulliQuantity_def]
    field_simp [ne_of_gt (baryonDensity_pos eos (ρ x))]
  have hm2 : (fun x ↦ totalEnthalpy eos (ρ x) *
      lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * v x ^ 2 + totalPressure eos (ρ x)) =
      fun x ↦ Fy x * (B x * v x) + totalPressure eos (ρ x) := by
    ext x; simp only [Fy, B, bernoulliQuantity_def]
    field_simp [ne_of_gt (baryonDensity_pos eos (ρ x))]
  have hmom := hsol.momentum_y p hp
  rw [hm1, hm2, (hFy_cd.mul hBv_cd).partialSnd_add hP_cd hΩ hp,
    hFx_cd.partialFst_mul hBv_cd hΩ hp, hFy_cd.partialSnd_mul hBv_cd hΩ hp,
    hB_cd.partialFst_mul hsol.contDiffOn_v hΩ hp,
    hB_cd.partialSnd_mul hsol.contDiffOn_v hΩ hp] at hmom
  have hBval : B p * baryonDensity eos (ρ p) =
      lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2)) * totalEnthalpy eos (ρ p) :=
    div_mul_cancel₀ _ (ne_of_gt (baryonDensity_pos eos (ρ p)))
  dsimp only [Fx, Fy] at hmom ⊢
  linear_combination hmom - (B p * v p) * hsol.mass_conservation p hp -
    (lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2)) *
      (u p * partialFst v p + v p * partialSnd v p)) * hBval

/-- Nonsingularity of the `2 × 2` coefficient matrix in the irrotational Bernoulli gradient system:
`(1 + γ^2 u^2)(1 + γ^2 v^2) - (γ^2 u v)^2 = γ^2 > 0`. -/
theorem bernoulli_matrix_det (u v : ℝ) (hq : u ^ 2 + v ^ 2 < 1) :
    let γ := lorentzFactor (Real.sqrt (u ^ 2 + v ^ 2))
    (1 + γ ^ 2 * u ^ 2) * (1 + γ ^ 2 * v ^ 2) - (γ ^ 2 * u * v) ^ 2 = γ ^ 2 ∧ 0 < γ ^ 2 := by
  have hsq : (Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 < 1 := by rwa [Real.sq_sqrt (by positivity)]
  have hγmul : lorentzFactor (Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 * (1 - (u ^ 2 + v ^ 2)) = 1 := by
    simpa [Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + v ^ 2)] using lorentzFactor_sq_mul_sub hsq
  exact ⟨by linarith [hγmul], sq_pos_of_pos (lorentzFactor_pos hsq)⟩

private lemma bernoulli_gradient_system {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let γ := lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2))
    let B := fun x ↦ bernoulliQuantity eos (ρ x) (Real.sqrt (u x ^ 2 + v x ^ 2))
    (1 + γ ^ 2 * u p ^ 2) * partialFst B p + (γ ^ 2 * u p * v p) * partialSnd B p = 0 ∧
    (γ ^ 2 * u p * v p) * partialFst B p + (1 + γ ^ 2 * v p ^ 2) * partialSnd B p = 0 := by
  set γ := lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2))
  set n := baryonDensity eos (ρ p)
  set B := fun x ↦ bernoulliQuantity eos (ρ x) (Real.sqrt (u x ^ 2 + v x ^ 2))
  have hn_ne : n ≠ 0 := ne_of_gt (baryonDensity_pos eos (ρ p))
  have hBsplit : B = fun x ↦ lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) *
      (totalEnthalpy eos (ρ x) / baryonDensity eos (ρ x)) := by
    ext x; simp only [B, bernoulliQuantity_def, mul_div_assoc]
  have hH_cd : ContDiffOn ℝ 1 (fun x ↦ totalEnthalpy eos (ρ x) / baryonDensity eos (ρ x)) Ω :=
    ((contDiffOn_totalEnthalpy_div_baryonDensity eos).of_le (by norm_num)).comp
      hsol.contDiffOn_ρ hsol.ρ_mem
  have hPx : partialFst (fun x ↦ totalPressure eos (ρ x)) p =
      magnetoAcousticSpeedSq eos (ρ p) * partialFst ρ p := by
    rw [partialFst_comp_scalar (hasDerivAt_totalPressure eos (hsol.ρ_mem p hp)).differentiableAt
      (hsol.contDiffOn_ρ.differentiableAt_fst hΩ le_rfl hp),
      (hasDerivAt_totalPressure eos (hsol.ρ_mem p hp)).deriv]
  have hPy : partialSnd (fun x ↦ totalPressure eos (ρ x)) p =
      magnetoAcousticSpeedSq eos (ρ p) * partialSnd ρ p := by
    rw [partialSnd_comp_scalar (hasDerivAt_totalPressure eos (hsol.ρ_mem p hp)).differentiableAt
      (hsol.contDiffOn_ρ.differentiableAt_snd hΩ le_rfl hp),
      (hasDerivAt_totalPressure eos (hsol.ρ_mem p hp)).deriv]
  have hmx := momentum_x_expanded hΩ hsol hp
  have hmy := momentum_y_expanded hΩ hsol hp
  rw [hPx] at hmx; rw [hPy] at hmy
  constructor
  · have hBx : n * partialFst B p =
        γ ^ 3 * totalEnthalpy eos (ρ p) * (u p * partialFst u p + v p * partialFst v p) +
        γ * magnetoAcousticSpeedSq eos (ρ p) * partialFst ρ p := by
      have h1 : partialFst B p =
          γ ^ 3 * (u p * partialFst u p + v p * partialFst v p) * (totalEnthalpy eos (ρ p) / n) +
          γ * (magnetoAcousticSpeedSq eos (ρ p) / n * partialFst ρ p) := by
        rw [hBsplit, (contDiffOn_gammaField hsol).partialFst_mul hH_cd hΩ hp,
          partialFst_gammaField hΩ hsol hp,
          partialFst_comp_scalar
            (hasDerivAt_totalEnthalpy_div_baryonDensity eos (hsol.ρ_mem p hp)).differentiableAt
            (hsol.contDiffOn_ρ.differentiableAt_fst hΩ le_rfl hp),
          (hasDerivAt_totalEnthalpy_div_baryonDensity eos (hsol.ρ_mem p hp)).deriv]
      rw [h1]; field_simp [hn_ne]
    have hscaled : n * ((1 + γ ^ 2 * u p ^ 2) * partialFst B p +
        (γ ^ 2 * u p * v p) * partialSnd B p) = 0 := by
      linear_combination γ * hmx + hBx -
        (γ ^ 3 * totalEnthalpy eos (ρ p) * v p) * hsol.irrotational p hp
    exact (mul_eq_zero.mp hscaled).resolve_left hn_ne
  · have hBy : n * partialSnd B p =
        γ ^ 3 * totalEnthalpy eos (ρ p) * (u p * partialSnd u p + v p * partialSnd v p) +
        γ * magnetoAcousticSpeedSq eos (ρ p) * partialSnd ρ p := by
      have h1 : partialSnd B p =
          γ ^ 3 * (u p * partialSnd u p + v p * partialSnd v p) * (totalEnthalpy eos (ρ p) / n) +
          γ * (magnetoAcousticSpeedSq eos (ρ p) / n * partialSnd ρ p) := by
        rw [hBsplit, (contDiffOn_gammaField hsol).partialSnd_mul hH_cd hΩ hp,
          partialSnd_gammaField hΩ hsol hp,
          partialSnd_comp_scalar
            (hasDerivAt_totalEnthalpy_div_baryonDensity eos (hsol.ρ_mem p hp)).differentiableAt
            (hsol.contDiffOn_ρ.differentiableAt_snd hΩ le_rfl hp),
          (hasDerivAt_totalEnthalpy_div_baryonDensity eos (hsol.ρ_mem p hp)).deriv]
      rw [h1]; field_simp [hn_ne]
    have hscaled : n * ((γ ^ 2 * u p * v p) * partialFst B p +
        (1 + γ ^ 2 * v p ^ 2) * partialSnd B p) = 0 := by
      linear_combination γ * hmy + hBy +
        (γ ^ 3 * totalEnthalpy eos (ρ p) * u p) * hsol.irrotational p hp
    exact (mul_eq_zero.mp hscaled).resolve_left hn_ne

/-- First partial derivative of the Bernoulli quantity vanishes on an open domain for any steady
isentropic irrotational RMHD solution. -/
theorem partialFst_bernoulliQuantity_eq_zero {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (fun x ↦ bernoulliQuantity eos (ρ x) (Real.sqrt (u x ^ 2 + v x ^ 2))) p = 0 := by
  obtain ⟨h1, h2⟩ := bernoulli_gradient_system hΩ hsol hp
  obtain ⟨hdet, hdet_pos⟩ := bernoulli_matrix_det (u p) (v p) (hsol.speed_sq_mem p hp).2
  set γ := lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2))
  set Bx := partialFst (fun x ↦ bernoulliQuantity eos (ρ x) (Real.sqrt (u x ^ 2 + v x ^ 2))) p
  have hmul : γ ^ 2 * Bx = 0 := by
    linear_combination (1 + γ ^ 2 * v p ^ 2) * h1 - (γ ^ 2 * u p * v p) * h2 - Bx * hdet
  exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hdet_pos)

/-- Second partial derivative of the Bernoulli quantity vanishes on an open domain for any steady
isentropic irrotational RMHD solution. -/
theorem partialSnd_bernoulliQuantity_eq_zero {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (fun x ↦ bernoulliQuantity eos (ρ x) (Real.sqrt (u x ^ 2 + v x ^ 2))) p = 0 := by
  obtain ⟨h1, h2⟩ := bernoulli_gradient_system hΩ hsol hp
  obtain ⟨hdet, hdet_pos⟩ := bernoulli_matrix_det (u p) (v p) (hsol.speed_sq_mem p hp).2
  set γ := lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2))
  set By := partialSnd (fun x ↦ bernoulliQuantity eos (ρ x) (Real.sqrt (u x ^ 2 + v x ^ 2))) p
  have hmul : γ ^ 2 * By = 0 := by
    linear_combination (1 + γ ^ 2 * u p ^ 2) * h2 - (γ ^ 2 * u p * v p) * h1 - By * hdet
  exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hdet_pos)

/-- **Bernoulli's law** for steady isentropic irrotational relativistic MHD: on any open convex
rectangle `I ×ˢ J`, the Bernoulli quantity `γ (i + κ₀^2 n^2) / n` is constant. -/
theorem bernoulliQuantity_eq_const_on_rect {eos : EquationOfState} {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {ρ u v : ℝ × ℝ → ℝ} (hsol : IsSteadyIrrotationalRMHD eos (I ×ˢ J) ρ u v)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ I ×ˢ J) (hp₂ : p₂ ∈ I ×ˢ J) :
    bernoulliQuantity eos (ρ p₁) (Real.sqrt (u p₁ ^ 2 + v p₁ ^ 2)) =
      bernoulliQuantity eos (ρ p₂) (Real.sqrt (u p₂ ^ 2 + v p₂ ^ 2)) :=
  eq_const_of_partialFst_partialSnd_eq_zero hI hIc hJ hJc (contDiffOn_bernoulliField hsol)
    (fun _ hp ↦ partialFst_bernoulliQuantity_eq_zero (hI.prod hJ) hsol hp)
    (fun _ hp ↦ partialSnd_bernoulliQuantity_eq_zero (hI.prod hJ) hsol hp) hp₁ hp₂

/-! ### 5. Limit Speed from Bernoulli's Law -/

/-- Existence, uniqueness, strict upper bound, and zero-density limit of the relativistic limit
speed `qHat ∈ (0, 1)` determined by Bernoulli's law `γ(q) (m n + e(n) + p(n) + κ₀^2 n^2) / n = C`
with `C > m > 0`. -/
theorem exists_limitSpeed_of_bernoulli {m C κ₀ : ℝ} {p p' e : ℝ → ℝ}
    (hm : 0 < m) (hC : m < C)
    (hp : ∀ n > 0, HasDerivAt p (p' n) n ∧ 0 < p' n)
    (hthermo : ∀ n > 0, HasDerivAt (fun s ↦ (m * s + e s + p s) / s) (p' n / n) n)
    (hep_pos : ∀ n > 0, 0 < e n + p n)
    (hep_lim : Tendsto (fun n ↦ (e n + p n) / n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    (∀ n > 0, HasDerivAt (fun s ↦ (m * s + e s + p s + κ₀ ^ 2 * s ^ 2) / s)
        (deriv (fun s ↦ p s + (1 / 2 : ℝ) * κ₀ ^ 2 * s ^ 2) n / n) n) ∧
    StrictMonoOn (fun n ↦ (m * n + e n + p n + κ₀ ^ 2 * n ^ 2) / n) (Set.Ioi 0) ∧
    ∃! qHat, qHat ∈ Set.Ioo (0 : ℝ) 1 ∧
      lorentzFactor qHat * m = C ∧
      (∀ n > 0, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        lorentzFactor q * ((m * n + e n + p n + κ₀ ^ 2 * n ^ 2) / n) = C → q < qHat) ∧
      Tendsto
        (fun n ↦ Real.sqrt (1 - ((m * n + e n + p n + κ₀ ^ 2 * n ^ 2) / (C * n)) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds qHat) := by
  set h : ℝ → ℝ := fun n ↦ (m * n + e n + p n + κ₀ ^ 2 * n ^ 2) / n
  have hptot : ∀ n > 0,
      HasDerivAt (fun s ↦ p s + (1 / 2 : ℝ) * κ₀ ^ 2 * s ^ 2) (p' n + κ₀ ^ 2 * n) n := by
    intro n hn
    refine ((hp n hn).1.add ((hasDerivAt_pow 2 n).const_mul ((1 / 2 : ℝ) * κ₀ ^ 2))).congr_deriv ?_
    ring
  have hderiv : ∀ n > 0, HasDerivAt h
      (deriv (fun s ↦ p s + (1 / 2 : ℝ) * κ₀ ^ 2 * s ^ 2) n / n) n := by
    intro n hn
    have heq : h =ᶠ[𝓝 n] fun s ↦ (m * s + e s + p s) / s + κ₀ ^ 2 * s := by
      filter_upwards [isOpen_Ioi.mem_nhds hn] with s hs
      dsimp only [h]; field_simp [ne_of_gt hs]
    have hlin : HasDerivAt (fun s ↦ κ₀ ^ 2 * s) (κ₀ ^ 2) n := by
      simpa using (hasDerivAt_id n).const_mul (κ₀ ^ 2)
    refine (((hthermo n hn).add hlin).congr_of_eventuallyEq heq).congr_deriv ?_
    rw [(hptot n hn).deriv]; field_simp [ne_of_gt hn]
  have hmono : StrictMonoOn h (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun n hn ↦ (hderiv n hn).continuousAt.continuousWithinAt) fun n hn ↦ by
      have hn' : (0 : ℝ) < n := interior_Ioi.subset hn
      rw [(hderiv n hn').deriv, (hptot n hn').deriv]
      exact div_pos (add_pos_of_pos_of_nonneg (hp n hn').2 (by positivity)) hn'
  refine ⟨hderiv, hmono, ?_⟩
  set qHat : ℝ := Real.sqrt (1 - (m / C) ^ 2)
  have hC_pos : 0 < C := lt_trans hm hC
  have hmC_lt : m / C < 1 := (div_lt_one hC_pos).mpr hC
  have hmC_pos : 0 < m / C := div_pos hm hC_pos
  have hrad_pos : 0 < 1 - (m / C) ^ 2 := by nlinarith
  have hqHat_mem : qHat ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hrad_pos, by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hrad_pos.le (by nlinarith)⟩
  have hqHat_bern : lorentzFactor qHat * m = C := by
    rw [lorentzFactor_def, Real.sq_sqrt hrad_pos.le, sub_sub_cancel, Real.sqrt_sq hmC_pos.le,
      inv_div]
    field_simp [ne_of_gt hm]
  have hbound : ∀ n > 0, ∀ q ∈ Set.Ioo (0 : ℝ) 1, lorentzFactor q * h n = C → q < qHat := by
    intro n hn q hq hbern
    have hh_gt : m < h n := by
      have hrew : h n = m + (e n + p n) / n + κ₀ ^ 2 * n := by
        dsimp only [h]; field_simp [ne_of_gt hn]; ring
      rw [hrew]
      have h1 : 0 < (e n + p n) / n := div_pos (hep_pos n hn) hn
      have h2 : 0 ≤ κ₀ ^ 2 * n := by positivity
      linarith
    have hq_sq : q ^ 2 < 1 := by nlinarith [hq.1, hq.2]
    have hγ_lt : lorentzFactor q < lorentzFactor qHat := by
      have hmul : lorentzFactor q * m < lorentzFactor qHat * m := by
        calc lorentzFactor q * m < lorentzFactor q * h n :=
              mul_lt_mul_of_pos_left hh_gt (lorentzFactor_pos hq_sq)
          _ = C := hbern
          _ = lorentzFactor qHat * m := hqHat_bern.symm
      exact lt_of_mul_lt_mul_right hmul hm.le
    rw [lorentzFactor_def, lorentzFactor_def,
      inv_lt_inv₀ (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_pos.mpr (by nlinarith [hqHat_mem.1, hqHat_mem.2]))] at hγ_lt
    have hsq_lt : 1 - qHat ^ 2 < 1 - q ^ 2 := by
      by_contra hle; push Not at hle; exact (Real.sqrt_le_sqrt hle).not_gt hγ_lt
    nlinarith [hq.1, hqHat_mem.1]
  have hlim : Tendsto
      (fun n ↦ Real.sqrt (1 - ((m * n + e n + p n + κ₀ ^ 2 * n ^ 2) / (C * n)) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds qHat) := by
    have hκ : Tendsto (fun n : ℝ ↦ κ₀ ^ 2 * n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := κ₀ ^ 2)).mul
        ((tendsto_id : Tendsto (fun n : ℝ ↦ n) (nhds 0) (nhds 0)).mono_left nhdsWithin_le_nhds)
    have hh_lim : Tendsto (fun n ↦ m + (e n + p n) / n + κ₀ ^ 2 * n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds m) := by
      simpa using ((tendsto_const_nhds.add hep_lim).add hκ)
    have hinner : Tendsto (fun n ↦ Real.sqrt (1 - ((m + (e n + p n) / n + κ₀ ^ 2 * n) / C) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds qHat) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub ((hh_lim.div_const C).pow 2))
    refine hinner.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with n hn
    congr 2; field_simp [ne_of_gt (Set.mem_Ioi.mp hn), ne_of_gt hC_pos]; ring
  refine ⟨qHat, ⟨hqHat_mem, hqHat_bern, hbound, hlim⟩, ?_⟩
  rintro q' ⟨hq'_mem, hq'_bern, -, -⟩
  have hγ_eq : lorentzFactor q' = lorentzFactor qHat :=
    mul_right_cancel₀ (ne_of_gt hm) (hq'_bern.trans hqHat_bern.symm)
  have hinv : (1 - q' ^ 2)⁻¹ = (1 - qHat ^ 2)⁻¹ := by
    rw [← lorentzFactor_sq (by nlinarith [hq'_mem.1, hq'_mem.2]),
      ← lorentzFactor_sq (by nlinarith [hqHat_mem.1, hqHat_mem.2]), hγ_eq]
  have hsub := inv_injective hinv
  nlinarith [hq'_mem.1, hqHat_mem.1]

/-! ### 6. Exact Reduction to Nonconservative and Quasilinear Form -/

/-- Exact nonconservative momentum equations derived from the steady isentropic irrotational RMHD
system using mass conservation and Bernoulli's law. -/
theorem momentum_nonconservative_eq {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let γ := lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2))
    totalEnthalpy eos (ρ p) * γ ^ 2 * u p * partialFst u p +
      totalEnthalpy eos (ρ p) * γ ^ 2 * v p * partialSnd u p +
      partialFst (fun x ↦ totalPressure eos (ρ x)) p = 0 ∧
    totalEnthalpy eos (ρ p) * γ ^ 2 * u p * partialFst v p +
      totalEnthalpy eos (ρ p) * γ ^ 2 * v p * partialSnd v p +
      partialSnd (fun x ↦ totalPressure eos (ρ x)) p = 0 := by
  have hBx := partialFst_bernoulliQuantity_eq_zero hΩ hsol hp
  have hBy := partialSnd_bernoulliQuantity_eq_zero hΩ hsol hp
  have hmx := momentum_x_expanded hΩ hsol hp
  have hmy := momentum_y_expanded hΩ hsol hp
  exact ⟨by linear_combination hmx -
      (baryonDensity eos (ρ p) * lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2)) * u p ^ 2) * hBx -
      (baryonDensity eos (ρ p) * lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2)) * u p * v p) * hBy,
    by linear_combination hmy -
      (baryonDensity eos (ρ p) * lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2)) * u p * v p) * hBx -
      (baryonDensity eos (ρ p) * lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2)) * v p ^ 2) * hBy⟩

/-- Contraction of the nonconservative momentum equations with `(γ u, γ v)`. -/
theorem velocity_dot_momentum_eq {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let γ := lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2))
    totalEnthalpy eos (ρ p) * γ ^ 3 *
        (u p ^ 2 * partialFst u p + u p * v p * (partialSnd u p + partialFst v p) +
          v p ^ 2 * partialSnd v p) =
      -magnetoAcousticSpeedSq eos (ρ p) *
        (γ * u p * partialFst ρ p + γ * v p * partialSnd ρ p) := by
  obtain ⟨hmx, hmy⟩ := momentum_nonconservative_eq hΩ hsol hp
  have hPx : partialFst (fun x ↦ totalPressure eos (ρ x)) p =
      magnetoAcousticSpeedSq eos (ρ p) * partialFst ρ p := by
    rw [partialFst_comp_scalar (hasDerivAt_totalPressure eos (hsol.ρ_mem p hp)).differentiableAt
      (hsol.contDiffOn_ρ.differentiableAt_fst hΩ le_rfl hp),
      (hasDerivAt_totalPressure eos (hsol.ρ_mem p hp)).deriv]
  have hPy : partialSnd (fun x ↦ totalPressure eos (ρ x)) p =
      magnetoAcousticSpeedSq eos (ρ p) * partialSnd ρ p := by
    rw [partialSnd_comp_scalar (hasDerivAt_totalPressure eos (hsol.ρ_mem p hp)).differentiableAt
      (hsol.contDiffOn_ρ.differentiableAt_snd hΩ le_rfl hp),
      (hasDerivAt_totalPressure eos (hsol.ρ_mem p hp)).deriv]
  rw [hPx] at hmx; rw [hPy] at hmy
  set γ := lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2))
  linear_combination (γ * u p) * hmx + (γ * v p) * hmy

/-- Exact continuity–enthalpy identity derived directly from baryon mass conservation
`(n γ u)_x + (n γ v)_y = 0` and `n'(ρ) = n(ρ) / i(ρ)`:
`i(ρ) * ((γ u)_x + (γ v)_y) = -(γ u ρ_x + γ v ρ_y)`. -/
theorem exact_continuity_enthalpy_eq {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let γ := fun x ↦ lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2))
    enthalpy eos (ρ p) *
        (partialFst (fun x ↦ γ x * u x) p + partialSnd (fun x ↦ γ x * v x) p) =
      -(γ p * u p * partialFst ρ p + γ p * v p * partialSnd ρ p) := by
  set γ := fun x ↦ lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2))
  have hn_cd : ContDiffOn ℝ 1 (fun x ↦ baryonDensity eos (ρ x)) Ω :=
    ((contDiffOn_baryonDensity eos).of_le (by norm_num)).comp hsol.contDiffOn_ρ hsol.ρ_mem
  have hmass := hsol.mass_conservation p hp
  have hrew1 : (fun x ↦ baryonDensity eos (ρ x) * γ x * u x) =
      fun x ↦ baryonDensity eos (ρ x) * (γ x * u x) := by ext x; ring
  have hrew2 : (fun x ↦ baryonDensity eos (ρ x) * γ x * v x) =
      fun x ↦ baryonDensity eos (ρ x) * (γ x * v x) := by ext x; ring
  rw [hrew1, hrew2,
    hn_cd.partialFst_mul ((contDiffOn_gammaField hsol).mul hsol.contDiffOn_u) hΩ hp,
    hn_cd.partialSnd_mul ((contDiffOn_gammaField hsol).mul hsol.contDiffOn_v) hΩ hp,
    partialFst_comp_scalar (hasDerivAt_baryonDensity eos (hsol.ρ_mem p hp)).differentiableAt
      (hsol.contDiffOn_ρ.differentiableAt_fst hΩ le_rfl hp),
    partialSnd_comp_scalar (hasDerivAt_baryonDensity eos (hsol.ρ_mem p hp)).differentiableAt
      (hsol.contDiffOn_ρ.differentiableAt_snd hΩ le_rfl hp),
    (hasDerivAt_baryonDensity eos (hsol.ρ_mem p hp)).deriv] at hmass
  have hi_ne : enthalpy eos (ρ p) ≠ 0 := ne_of_gt (enthalpy_pos eos (hsol.ρ_mem p hp))
  have hscaled : baryonDensity eos (ρ p) *
      (enthalpy eos (ρ p) *
        (partialFst (fun x ↦ γ x * u x) p + partialSnd (fun x ↦ γ x * v x) p) +
        (γ p * u p * partialFst ρ p + γ p * v p * partialSnd ρ p)) = 0 := by
    have hmul : enthalpy eos (ρ p) * (baryonDensity eos (ρ p) / enthalpy eos (ρ p)) =
        baryonDensity eos (ρ p) := mul_div_cancel₀ _ hi_ne
    linear_combination enthalpy eos (ρ p) * hmass -
      (partialFst ρ p * (γ p * u p) + partialSnd ρ p * (γ p * v p)) * hmul
  linarith [(mul_eq_zero.mp hscaled).resolve_left (ne_of_gt (baryonDensity_pos eos (ρ p)))]

/-- Exact quasilinear velocity equation for steady isentropic irrotational relativistic MHD
expressed with the fast magnetosonic speed `c_f = fastMagnetosonicSpeed eos (ρ p)`. -/
theorem quasilinear_fastMagnetosonic_eq {eos : EquationOfState} {Ω : Set (ℝ × ℝ)}
    {ρ u v : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let γ := lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2))
    let cf := fastMagnetosonicSpeed eos (ρ p)
    let M₁ := γ * u p / (cf * lorentzFactor cf)
    let M₂ := γ * v p / (cf * lorentzFactor cf)
    (M₁ ^ 2 - 1) * partialFst u p + M₁ * M₂ * (partialFst v p + partialSnd u p) +
      (M₂ ^ 2 - 1) * partialSnd v p = 0 := by
  set γf := fun x ↦ lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2))
  set γ := γf p
  set cf := fastMagnetosonicSpeed eos (ρ p)
  set cfSq := fastMagnetosonicSpeedSq eos (ρ p)
  have hρp := hsol.ρ_mem p hp
  have hsq : (Real.sqrt (u p ^ 2 + v p ^ 2)) ^ 2 < 1 := by
    rw [Real.sq_sqrt (by positivity)]; exact (hsol.speed_sq_mem p hp).2
  have hcf_sq : cf ^ 2 = cfSq := fastMagnetosonicSpeed_sq eos hρp
  have hcf_lt : cf ^ 2 < 1 := hcf_sq.symm ▸ fastMagnetosonicSpeedSq_lt_one eos hρp
  have hγcf_sq : lorentzFactor cf ^ 2 = (1 - cfSq)⁻¹ := by rw [lorentzFactor_sq hcf_lt, hcf_sq]
  have hdiv_exp : partialFst (fun x ↦ γf x * u x) p + partialSnd (fun x ↦ γf x * v x) p =
      γ ^ 3 * (u p ^ 2 * partialFst u p + u p * v p * (partialFst v p + partialSnd u p) +
        v p ^ 2 * partialSnd v p) + γ * (partialFst u p + partialSnd v p) := by
    rw [(contDiffOn_gammaField hsol).partialFst_mul hsol.contDiffOn_u hΩ hp,
      (contDiffOn_gammaField hsol).partialSnd_mul hsol.contDiffOn_v hΩ hp,
      partialFst_gammaField hΩ hsol hp, partialSnd_gammaField hΩ hsol hp]
    ring
  have hcomb : totalEnthalpy eos (ρ p) *
      (γ ^ 3 * (u p ^ 2 * partialFst u p + u p * v p * (partialSnd u p + partialFst v p) +
          v p ^ 2 * partialSnd v p) -
        cfSq * (partialFst (fun x ↦ γf x * u x) p + partialSnd (fun x ↦ γf x * v x) p)) = 0 := by
    linear_combination velocity_dot_momentum_eq hΩ hsol hp -
      magnetoAcousticSpeedSq eos (ρ p) * exact_continuity_enthalpy_eq hΩ hsol hp +
      (partialFst (fun x ↦ γf x * u x) p + partialSnd (fun x ↦ γf x * v x) p) *
        enthalpy_mul_magnetoAcousticSpeedSq eos hρp
  have hred := (mul_eq_zero.mp hcomb).resolve_left (ne_of_gt (totalEnthalpy_pos eos hρp))
  rw [hdiv_exp] at hred
  have hcore : (1 - cfSq) * γ ^ 2 *
        (u p ^ 2 * partialFst u p + u p * v p * (partialFst v p + partialSnd u p) +
          v p ^ 2 * partialSnd v p) - cfSq * (partialFst u p + partialSnd v p) = 0 :=
    (mul_eq_zero.mp (by linear_combination hred : γ * _ = 0)).resolve_left
      (ne_of_gt (lorentzFactor_pos hsq))
  have hcfSq_ne : cfSq ≠ 0 := ne_of_gt (fastMagnetosonicSpeedSq_pos eos hρp)
  have h1m_ne : 1 - cfSq ≠ 0 := by linarith [fastMagnetosonicSpeedSq_lt_one eos hρp]
  have hM1 : (γ * u p / (cf * lorentzFactor cf)) ^ 2 = γ ^ 2 * u p ^ 2 * (1 - cfSq) / cfSq := by
    rw [div_pow, mul_pow, mul_pow, hcf_sq, hγcf_sq]; field_simp [hcfSq_ne, h1m_ne]
  have hM2 : (γ * v p / (cf * lorentzFactor cf)) ^ 2 = γ ^ 2 * v p ^ 2 * (1 - cfSq) / cfSq := by
    rw [div_pow, mul_pow, mul_pow, hcf_sq, hγcf_sq]; field_simp [hcfSq_ne, h1m_ne]
  have hM12 : (γ * u p / (cf * lorentzFactor cf)) * (γ * v p / (cf * lorentzFactor cf)) =
      γ ^ 2 * u p * v p * (1 - cfSq) / cfSq := by
    have hmul : (cf * lorentzFactor cf) * (cf * lorentzFactor cf) = cfSq * (1 - cfSq)⁻¹ := by
      calc (cf * lorentzFactor cf) * (cf * lorentzFactor cf) =
            cf ^ 2 * lorentzFactor cf ^ 2 := by ring
        _ = cfSq * (1 - cfSq)⁻¹ := by rw [hcf_sq, hγcf_sq]
    rw [div_mul_div_comm, hmul]; field_simp [hcfSq_ne, h1m_ne]
  dsimp only
  rw [hM1, hM2, hM12]
  field_simp [hcfSq_ne]
  linear_combination hcore

/-- Unmagnetized specialization (`κ₀ = 0`): the exact quasilinear equation holds verbatim with the
magneto-acoustic speed `w = magnetoAcousticSpeed eos (ρ p)`. -/
theorem quasilinear_eq_of_kappa_zero {eos : EquationOfState} (hκ : eos.κ₀ = 0)
    {Ω : Set (ℝ × ℝ)} {ρ u v : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω)
    (hsol : IsSteadyIrrotationalRMHD eos Ω ρ u v) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let γ := lorentzFactor (Real.sqrt (u p ^ 2 + v p ^ 2))
    let w := magnetoAcousticSpeed eos (ρ p)
    let M₁ := γ * u p / (w * lorentzFactor w)
    let M₂ := γ * v p / (w * lorentzFactor w)
    (M₁ ^ 2 - 1) * partialFst u p + M₁ * M₂ * (partialFst v p + partialSnd u p) +
      (M₂ ^ 2 - 1) * partialSnd v p = 0 := by
  have h := quasilinear_fastMagnetosonic_eq hΩ hsol hp
  rwa [fastMagnetosonicSpeed_eq_magnetoAcousticSpeed_of_kappa_zero hκ (hsol.ρ_mem p hp)] at h

/-! ### 7. Newtonian Limit (`c → ∞`) -/

/-- In the Newtonian limit `c → ∞`, the Lorentz factor `(1 - (q/c)^2)^(-1/2)` converges to `1`. -/
theorem tendsto_lorentzFactor_c (q : ℝ) :
    Tendsto (fun c : ℝ ↦ lorentzFactor (q / c)) atTop (nhds 1) := by
  have hcont : ContinuousAt lorentzFactor 0 :=
    contDiffOn_lorentzFactor.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds (by constructor <;> norm_num))
  simpa [Function.comp_def, lorentzFactor_zero] using
    hcont.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_id)

/-- Restoring the speed of light `c`, the normalized relativistic total enthalpy
`(ρ c^2 + e + p + κ₀^2 ρ^2) / c^2` converges to the rest-mass density `ρ` as `c → ∞`. -/
theorem tendsto_relativistic_enthalpy_ratio (ρ e p κ₀ : ℝ) :
    Tendsto (fun c : ℝ ↦ (ρ * c ^ 2 + e + p + κ₀ ^ 2 * ρ ^ 2) / c ^ 2) atTop (nhds ρ) := by
  have hrem : Tendsto (fun c : ℝ ↦ (e + p + κ₀ ^ 2 * ρ ^ 2) / c ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id)
  have hsum : Tendsto (fun c : ℝ ↦ ρ + (e + p + κ₀ ^ 2 * ρ ^ 2) / c ^ 2) atTop (nhds ρ) := by
    simpa using tendsto_const_nhds.add hrem
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  field_simp [ne_of_gt hc]; ring

/-- In the Newtonian limit `c → ∞`, the relativistic mass and momentum fluxes converge to the
two-dimensional steady magnetogasdynamics fluxes `ρ u`, `ρ v`, `ρ u^2 + p + (1/2) κ₀^2 ρ^2`,
`ρ u v`, and `ρ v^2 + p + (1/2) κ₀^2 ρ^2`. -/
theorem tendsto_newtonian_fluxes (ρ e p κ₀ u v : ℝ) :
    let q := Real.sqrt (u ^ 2 + v ^ 2)
    let eff := fun c : ℝ ↦
      ((ρ * c ^ 2 + e + p + κ₀ ^ 2 * ρ ^ 2) / c ^ 2) * lorentzFactor (q / c) ^ 2
    Tendsto (fun c : ℝ ↦ ρ * lorentzFactor (q / c) * u) atTop (nhds (ρ * u)) ∧
    Tendsto (fun c : ℝ ↦ ρ * lorentzFactor (q / c) * v) atTop (nhds (ρ * v)) ∧
    Tendsto (fun c : ℝ ↦ eff c * u ^ 2 + p + (1 / 2 : ℝ) * κ₀ ^ 2 * ρ ^ 2) atTop
      (nhds (ρ * u ^ 2 + p + (1 / 2 : ℝ) * κ₀ ^ 2 * ρ ^ 2)) ∧
    Tendsto (fun c : ℝ ↦ eff c * u * v) atTop (nhds (ρ * u * v)) ∧
    Tendsto (fun c : ℝ ↦ eff c * v ^ 2 + p + (1 / 2 : ℝ) * κ₀ ^ 2 * ρ ^ 2) atTop
      (nhds (ρ * v ^ 2 + p + (1 / 2 : ℝ) * κ₀ ^ 2 * ρ ^ 2)) := by
  set q := Real.sqrt (u ^ 2 + v ^ 2)
  have hγ := tendsto_lorentzFactor_c q
  have heff : Tendsto (fun c : ℝ ↦
      ((ρ * c ^ 2 + e + p + κ₀ ^ 2 * ρ ^ 2) / c ^ 2) * lorentzFactor (q / c) ^ 2)
      atTop (nhds ρ) := by
    simpa using (tendsto_relativistic_enthalpy_ratio ρ e p κ₀).mul (hγ.pow 2)
  exact ⟨by simpa using (tendsto_const_nhds.mul hγ).mul_const u,
    by simpa using (tendsto_const_nhds.mul hγ).mul_const v,
    ((heff.mul_const (u ^ 2)).add tendsto_const_nhds).add tendsto_const_nhds,
    (heff.mul_const u).mul_const v,
    ((heff.mul_const (v ^ 2)).add tendsto_const_nhds).add tendsto_const_nhds⟩

/-- Unmagnetized (`κ₀ = 0`) Newtonian limit recovering the two-dimensional steady Euler fluxes. -/
theorem tendsto_newtonian_euler_fluxes (ρ e p u v : ℝ) :
    let q := Real.sqrt (u ^ 2 + v ^ 2)
    let eff := fun c : ℝ ↦ ((ρ * c ^ 2 + e + p) / c ^ 2) * lorentzFactor (q / c) ^ 2
    Tendsto (fun c : ℝ ↦ eff c * u ^ 2 + p) atTop (nhds (ρ * u ^ 2 + p)) ∧
    Tendsto (fun c : ℝ ↦ eff c * u * v) atTop (nhds (ρ * u * v)) ∧
    Tendsto (fun c : ℝ ↦ eff c * v ^ 2 + p) atTop (nhds (ρ * v ^ 2 + p)) := by
  obtain ⟨-, -, hx, hxy, hy⟩ := tendsto_newtonian_fluxes ρ e p 0 u v
  refine ⟨?_, ?_, ?_⟩
  · simpa using hx
  · simpa using hxy
  · simpa using hy

/-! ### 8. Concrete Quadratic Equation of State and Non-Vacuity Witnesses -/

private lemma hasDerivAt_quadraticP (ρ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 5 : ℝ) * s ^ 2) ((2 / 5 : ℝ) * ρ) ρ := by
  convert (hasDerivAt_pow 2 ρ).const_mul (1 / 5 : ℝ) using 1; ring

/-- Closed-form baryon density for the quadratic pressure law `p(ρ) = (1/5) ρ^2` anchored at
`(ρ₀, n₀) = (1/2, 1)`: `n(ρ) = 11 ρ / (5 + ρ)` for all `ρ > 0`. -/
theorem baryonDensityOf_quadratic {ρ : ℝ} (hρ : 0 < ρ) :
    baryonDensityOf (fun s : ℝ ↦ (1 / 5 : ℝ) * s ^ 2) (1 / 2) 1 ρ = 11 * ρ / (5 + ρ) := by
  rw [baryonDensityOf_def, one_mul]
  have hint : ∫ s in (1 / 2 : ℝ)..ρ, (s + (1 / 5 : ℝ) * s ^ 2)⁻¹ =
      (Real.log ρ - Real.log (5 + ρ)) -
        (Real.log (1 / 2 : ℝ) - Real.log (5 + (1 / 2 : ℝ))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ Real.log s - Real.log (5 + s)) ?_ ?_
    · intro s hs
      have hs_pos : 0 < s := by
        rcases Set.mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hs5 : 5 + s ≠ 0 := by linarith
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (5 + t)) (5 + s)⁻¹ s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log hs5).comp s
          ((hasDerivAt_const s (5 : ℝ)).add (hasDerivAt_id s))
      refine ((Real.hasDerivAt_log (ne_of_gt hs_pos)).sub h2).congr_deriv ?_
      field_simp [ne_of_gt hs_pos, hs5, show s + (1 / 5 : ℝ) * s ^ 2 ≠ 0 by nlinarith]
      ring
    · have hcont : ContinuousOn (fun s : ℝ ↦ (s + (1 / 5 : ℝ) * s ^ 2)⁻¹) (Set.uIcc (1 / 2) ρ) :=
        (continuousOn_id.add (continuousOn_const.mul (continuousOn_id.pow 2))).inv₀ fun s hs ↦ by
          change s + (1 / 5 : ℝ) * s ^ 2 ≠ 0
          rcases Set.mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nlinarith
      exact hcont.intervalIntegrable
  rw [hint, Real.exp_sub, Real.exp_sub, Real.exp_sub,
    Real.exp_log hρ, Real.exp_log (by linarith : (0 : ℝ) < 5 + ρ),
    Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2),
    Real.exp_log (by norm_num : (0 : ℝ) < 5 + 1 / 2)]
  field_simp [show (5 + ρ) ≠ 0 by linarith]; ring

/-- Concrete non-degenerate quadratic equation of state `p(ρ) = (1/5) ρ^2` on `(0, 1)` with
reference state `(ρ₀, n₀) = (1/2, 1)`, rest mass `m = 1`, and magnetic constant `κ₀` satisfying
`κ₀^2 ≤ 1/10`. -/
def quadraticEOS (κ₀ : ℝ) (hκ : κ₀ ^ 2 ≤ 1 / 10) : EquationOfState where
  p := fun ρ ↦ (1 / 5 : ℝ) * ρ ^ 2
  ρMax := 1
  hρMax := by norm_num
  ρ₀ := 1 / 2
  hρ₀_pos := by norm_num
  hρ₀_lt := by norm_num
  n₀ := 1
  hn₀_pos := by norm_num
  κ₀ := κ₀
  m := 1
  hm_pos := by norm_num
  p_contDiff := by exact (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn
  p_pos := fun _ hρ ↦ by nlinarith [hρ.1]
  p_deriv_pos := fun ρ hρ ↦ by rw [(hasDerivAt_quadraticP ρ).deriv]; linarith [hρ.1]
  p_deriv2_pos := fun ρ _ ↦ by
    have hderiv : deriv (fun s : ℝ ↦ (1 / 5 : ℝ) * s ^ 2) = fun s : ℝ ↦ (2 / 5 : ℝ) * s := by
      ext s; exact (hasDerivAt_quadraticP s).deriv
    rw [hderiv, (by simpa using (hasDerivAt_id ρ).const_mul (2 / 5 : ℝ) :
      HasDerivAt (fun s : ℝ ↦ (2 / 5 : ℝ) * s) (2 / 5 : ℝ) ρ).deriv]
    norm_num
  soundSpeed_sq_lt_one := fun ρ hρ ↦ by
    rw [(hasDerivAt_quadraticP ρ).deriv, baryonDensityOf_quadratic hρ.1]
    have h5ρ : 0 < 5 + ρ := by linarith [hρ.1]
    have hmag_eq : (11 * ρ / (5 + ρ)) ^ 2 / (ρ + (1 / 5 : ℝ) * ρ ^ 2) =
        605 * ρ / (5 + ρ) ^ 3 := by
      rw [show ρ + (1 / 5 : ℝ) * ρ ^ 2 = ρ * (5 + ρ) / 5 by ring]
      field_simp [ne_of_gt hρ.1, ne_of_gt h5ρ]; ring
    rw [mul_div_assoc, hmag_eq]
    have h5cube : (125 : ℝ) < (5 + ρ) ^ 3 := by nlinarith [hρ.1]
    have hfrac : 605 * ρ / (5 + ρ) ^ 3 < 5 := by
      rw [div_lt_iff₀ (pow_pos h5ρ 3)]; nlinarith [hρ.2, h5cube]
    have hmag_le : κ₀ ^ 2 * (605 * ρ / (5 + ρ) ^ 3) ≤ 1 / 2 := by
      calc κ₀ ^ 2 * (605 * ρ / (5 + ρ) ^ 3) ≤ (1 / 10 : ℝ) * 5 :=
            mul_le_mul hκ hfrac.le (div_nonneg (by nlinarith [hρ.1]) (pow_pos h5ρ 3).le)
              (by norm_num)
        _ = 1 / 2 := by norm_num
    linarith [hρ.2]

@[simp] theorem quadraticEOS_p (κ₀ : ℝ) (hκ : κ₀ ^ 2 ≤ 1 / 10) :
    (quadraticEOS κ₀ hκ).p = fun ρ ↦ (1 / 5 : ℝ) * ρ ^ 2 := rfl
@[simp] theorem quadraticEOS_ρMax (κ₀ : ℝ) (hκ : κ₀ ^ 2 ≤ 1 / 10) :
    (quadraticEOS κ₀ hκ).ρMax = 1 := rfl
@[simp] theorem quadraticEOS_ρ₀ (κ₀ : ℝ) (hκ : κ₀ ^ 2 ≤ 1 / 10) :
    (quadraticEOS κ₀ hκ).ρ₀ = 1 / 2 := rfl
@[simp] theorem quadraticEOS_n₀ (κ₀ : ℝ) (hκ : κ₀ ^ 2 ≤ 1 / 10) :
    (quadraticEOS κ₀ hκ).n₀ = 1 := rfl
@[simp] theorem quadraticEOS_κ₀ (κ₀ : ℝ) (hκ : κ₀ ^ 2 ≤ 1 / 10) :
    (quadraticEOS κ₀ hκ).κ₀ = κ₀ := rfl
@[simp] theorem quadraticEOS_m (κ₀ : ℝ) (hκ : κ₀ ^ 2 ≤ 1 / 10) :
    (quadraticEOS κ₀ hκ).m = 1 := rfl

/-- Closed-form baryon density for `quadraticEOS`: `n(ρ) = 11 ρ / (5 + ρ)` for `ρ > 0`. -/
theorem baryonDensity_quadraticEOS (κ₀ : ℝ) (hκ : κ₀ ^ 2 ≤ 1 / 10) {ρ : ℝ} (hρ : 0 < ρ) :
    baryonDensity (quadraticEOS κ₀ hκ) ρ = 11 * ρ / (5 + ρ) := by
  rw [baryonDensity, quadraticEOS_p, quadraticEOS_ρ₀, quadraticEOS_n₀]
  exact baryonDensityOf_quadratic hρ

/-- Concrete magnetized equation of state with `κ₀ = 1/5 ≠ 0`. -/
def quadraticEOS_magnetized : EquationOfState :=
  quadraticEOS (1 / 5) (by norm_num)

/-- Definitional unfolding of `quadraticEOS_magnetized`. -/
theorem quadraticEOS_magnetized_def :
    quadraticEOS_magnetized = quadraticEOS (1 / 5) (by norm_num) := rfl

/-- Concrete unmagnetized (relativistic Euler) equation of state with `κ₀ = 0`. -/
def quadraticEOS_euler : EquationOfState :=
  quadraticEOS 0 (by norm_num)

/-- Definitional unfolding of `quadraticEOS_euler`. -/
theorem quadraticEOS_euler_def :
    quadraticEOS_euler = quadraticEOS 0 (by norm_num) := rfl

/-- Non-vacuity witness: a uniform subluminal flow on `(0, 1) × (0, 1)` satisfies
`IsSteadyIrrotationalRMHD` under the magnetized equation of state `quadraticEOS_magnetized`. -/
theorem isSteadyIrrotationalRMHD_uniform_witness :
    IsSteadyIrrotationalRMHD quadraticEOS_magnetized
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ 0) := by
  refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _; rw [quadraticEOS_magnetized, quadraticEOS_ρMax]; constructor <;> norm_num
  · intro _ _; constructor <;> norm_num
  · intro _ _; simp
  · intro _ _; simp
  · intro _ _; simp
  · intro _ _; simp

end Papers.arxiv_2306_13974
