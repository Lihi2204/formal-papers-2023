module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Papers.arxiv_2305_00497.Basic
public import Papers.arxiv_2305_00497.OscillonGaussian

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Mode Gaussian Oscillon Lagrangian, Bifurcation Radius, and Pair-Creation Threshold

This module formalizes the single-mode effective reduction, Lindstedt–Poincaré frequency shift,
effective-potential bifurcation analysis, and pair-creation threshold in Section 6
(`\label{oscillon}`, lines 580–656) of S. Navarro-Obregón, L. M. Nieto, and J. M. Queiruga,
*Inclusion of radiation in the CCM approach of the $\phi^4$ model* (`arXiv:2305.00497v1`,
Phys. Rev. E 108, 044216 (2023)), covering Eqs. `(6.22)–(6.24)` and surrounding prose claims:

- Effective potential `gaussianEffectivePot` (`U_R(a)`), single-mode Gaussian effective Lagrangian
  `(6.24)` (`gaussianOscillonLagrangian`), exact spatial field-theory reduction
  (`integral_phi4LagrangianDensity_gaussianOscillon`), and variational Euler–Lagrange equation.
- Lindstedt–Poincaré secular elimination `(6.22)` (`gaussianFreqZero`, `gaussianFreqCoeff2`,
  `gaussianFreqApprox`) and critical amplitude `(6.23)` (`gaussianCriticalAmp`).
- Exact bifurcation radius `gaussianBifurcationRadius = √(2 + 3√2 / 2)` (`2.03 < R_crit < 2.031`),
  necessary and sufficient characterization of a positive local minimum, and a standard-axioms
  counterexample at `R = 5 / 2 < 2.6` refuting the prose threshold `R < 2.6` at lines 613 and 638.
- Pair-creation energy threshold `2 * phi4StaticEnergy kink = 8 / 3` (`2 M_K` at line 624) and
  exact static energy evaluation `phi4StaticEnergy (gaussianOscillonAnsatz a R)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open scoped Topology

/-! ## Private Calculus and Gaussian Integral Helpers -/

private lemma six_mul_sqrt_two_div_three : 6 * Real.sqrt (2 / 3) = 2 * Real.sqrt 6 := by
  have h : Real.sqrt (2 / 3) = Real.sqrt 6 / 3 := by
    rw [show (2 / 3 : ℝ) = 6 / 3 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h]; ring

private lemma differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    DifferentiableAt ℝ (deriv f) t := by
  simpa [derivWithin_univ] using (hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero

private lemma integrable_pow_mul_exp_neg {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m * Real.exp (-b * x ^ 2)) := by
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have heq : (fun x : ℝ ↦ x ^ m * Real.exp (-b * x ^ 2)) =
      fun x : ℝ ↦ x ^ m * gaussianInternalMode 0 x (Real.sqrt b)⁻¹ := by
    ext x
    rw [gaussianInternalMode_zero, div_inv_eq_mul, mul_pow, Real.sq_sqrt hb.le, mul_comm (x ^ 2)]
    ring_nf
  rw [heq]
  exact integrable_pow_mul_gaussianInternalMode 0 m (inv_ne_zero hsb)

private lemma integral_sq_mul_exp_neg {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = 1 / (2 * b) * Real.sqrt (Real.pi / b) := by
  let v : ℝ → ℝ := fun x ↦ -(1 / (2 * b)) * Real.exp (-b * x ^ 2)
  have hdv : ∀ x : ℝ, HasDerivAt v (x * Real.exp (-b * x ^ 2)) x := fun x ↦ by
    refine (((hasDerivAt_pow 2 x).const_mul (-b)).exp.const_mul (-(1 / (2 * b)))).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    field_simp [hb.ne']
  have huv' : Integrable ((fun x : ℝ ↦ x) * fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) := by
    simpa [Pi.mul_def, pow_two, mul_assoc] using integrable_pow_mul_exp_neg hb 2
  have hu'v : Integrable ((fun _ : ℝ ↦ (1 : ℝ)) * v) := by
    simpa [Pi.mul_def, v] using (integrable_exp_neg_mul_sq hb).const_mul (-(1 / (2 * b)))
  have huv : Integrable ((fun x : ℝ ↦ x) * v) := by
    simpa [Pi.mul_def, v, mul_left_comm, mul_assoc] using
      (integrable_mul_exp_neg_mul_sq hb).const_mul (-(1 / (2 * b)))
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x ↦ x) (u' := fun _ ↦ 1) (v := v) (v' := fun x ↦ x * Real.exp (-b * x ^ 2))
    (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ hdv x) huv' hu'v huv
  rw [show (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) = ∫ x : ℝ, x * (x * Real.exp (-b * x ^ 2)) from
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring),
    hibp, show (∫ x : ℝ, (1 : ℝ) * v x) = -(1 / (2 * b)) * Real.sqrt (Real.pi / b) by
      simp only [one_mul, v, integral_const_mul, integral_gaussian]]
  ring

private lemma integral_exp_neg_div_sq {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m) :
    ∫ x : ℝ, Real.exp (-(m : ℝ) * (x / R) ^ 2) = R * Real.sqrt (Real.pi / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [show (fun x : ℝ ↦ Real.exp (-(m : ℝ) * (x / R) ^ 2)) =
      fun x : ℝ ↦ Real.exp (-((m : ℝ) / R ^ 2) * x ^ 2) from
      funext fun x ↦ by congr 1; field_simp [hR.ne'],
    integral_gaussian, show Real.pi / ((m : ℝ) / R ^ 2) = R ^ 2 * (Real.pi / m) by
      field_simp [hR.ne', hm_pos.ne'], Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]

/-! ## Section 1: Single-Mode Gaussian Lagrangian `(6.24)`, Reduction & EOM -/

/-- Effective potential `U_R(a)` of the single-mode Gaussian oscillon `(6.24)`. -/
noncomputable def gaussianEffectivePot (R a : ℝ) : ℝ :=
  (4 * R ^ 2 + 1) / (2 * R ^ 2) * a ^ 2 - 2 * Real.sqrt (2 / 3) * a ^ 3 +
    a ^ 4 / (2 * Real.sqrt 2)

theorem gaussianEffectivePot_def : gaussianEffectivePot = fun R a ↦
    (4 * R ^ 2 + 1) / (2 * R ^ 2) * a ^ 2 - 2 * Real.sqrt (2 / 3) * a ^ 3 +
      a ^ 4 / (2 * Real.sqrt 2) := by rfl

@[simp] theorem gaussianEffectivePot_apply (R a : ℝ) : gaussianEffectivePot R a =
    (4 * R ^ 2 + 1) / (2 * R ^ 2) * a ^ 2 - 2 * Real.sqrt (2 / 3) * a ^ 3 +
      a ^ 4 / (2 * Real.sqrt 2) := by rfl

/-- Single-mode Gaussian oscillon effective Lagrangian `(6.24)`:
`L^o = √(π/2) R (1/2 ȧ^2 - (4 R^2 + 1)/(2 R^2) a^2 + 2√(2/3) a^3 - a^4/(2√2))`. -/
noncomputable def gaussianOscillonLagrangian (R a aDot : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) * R * (1 / 2 * aDot ^ 2 -
    (4 * R ^ 2 + 1) / (2 * R ^ 2) * a ^ 2 + 2 * Real.sqrt (2 / 3) * a ^ 3 -
    a ^ 4 / (2 * Real.sqrt 2))

theorem gaussianOscillonLagrangian_def : gaussianOscillonLagrangian = fun R a aDot ↦
    Real.sqrt (Real.pi / 2) * R * (1 / 2 * aDot ^ 2 -
      (4 * R ^ 2 + 1) / (2 * R ^ 2) * a ^ 2 + 2 * Real.sqrt (2 / 3) * a ^ 3 -
      a ^ 4 / (2 * Real.sqrt 2)) := by rfl

@[simp] theorem gaussianOscillonLagrangian_apply (R a aDot : ℝ) :
    gaussianOscillonLagrangian R a aDot = Real.sqrt (Real.pi / 2) * R * (1 / 2 * aDot ^ 2 -
      (4 * R ^ 2 + 1) / (2 * R ^ 2) * a ^ 2 + 2 * Real.sqrt (2 / 3) * a ^ 3 -
      a ^ 4 / (2 * Real.sqrt 2)) := by rfl

theorem gaussianOscillonLagrangian_eq_effectivePot (R a aDot : ℝ) :
    gaussianOscillonLagrangian R a aDot =
      Real.sqrt (Real.pi / 2) * R * (1 / 2 * aDot ^ 2 - gaussianEffectivePot R a) := by
  simp only [gaussianOscillonLagrangian_apply, gaussianEffectivePot_apply]; ring

/-- Total effective energy of the single-mode Gaussian oscillon `(6.24)`. -/
noncomputable def gaussianOscillonEnergy (R a aDot : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) * R * (1 / 2 * aDot ^ 2 + gaussianEffectivePot R a)

theorem gaussianOscillonEnergy_def : gaussianOscillonEnergy = fun R a aDot ↦
    Real.sqrt (Real.pi / 2) * R * (1 / 2 * aDot ^ 2 + gaussianEffectivePot R a) := by rfl

@[simp] theorem gaussianOscillonEnergy_apply (R a aDot : ℝ) :
    gaussianOscillonEnergy R a aDot =
      Real.sqrt (Real.pi / 2) * R * (1 / 2 * aDot ^ 2 + gaussianEffectivePot R a) := by rfl

/-- Exact field-theory spatial reduction `(6.24)`: substituting `gaussianOscillonAnsatz (a s) R`
into `phi4LagrangianDensity` and integrating over `x ∈ ℝ` yields `gaussianOscillonLagrangian`. -/
theorem integral_phi4LagrangianDensity_gaussianOscillon {R : ℝ} (hR : 0 < R) {a : ℝ → ℝ}
    {t : ℝ} (ha : DifferentiableAt ℝ a t) :
    ∫ x : ℝ, phi4LagrangianDensity (fun y s ↦ gaussianOscillonAnsatz (a s) R y) x t =
      gaussianOscillonLagrangian R (a t) (deriv a t) := by
  have hdt : ∀ x : ℝ, deriv (fun s ↦ gaussianOscillonAnsatz (a s) R x) t =
      deriv a t * Real.exp (-(x / R) ^ 2) := fun x ↦ by
    rw [show (fun s ↦ gaussianOscillonAnsatz (a s) R x) =
        fun s ↦ -1 + a s * Real.exp (-(x / R) ^ 2) from
      funext fun s ↦ gaussianOscillonAnsatz_apply (a s) R x]
    exact ((ha.hasDerivAt.mul_const (Real.exp (-(x / R) ^ 2))).const_add (-1)).deriv
  have hdx : ∀ x : ℝ, deriv (fun y ↦ gaussianOscillonAnsatz (a t) R y) x =
      a t * (-2 * x / R ^ 2 * Real.exp (-(x / R) ^ 2)) := fun x ↦ by
    have hsq : HasDerivAt (fun y : ℝ ↦ -(y / R) ^ 2) (-2 * x / R ^ 2) x := by
      refine (((hasDerivAt_id x).div_const R).fun_pow 2).fun_neg.congr_deriv ?_
      simp only [id_eq, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      field_simp [hR.ne']
    rw [show (fun y ↦ gaussianOscillonAnsatz (a t) R y) =
        fun y ↦ -1 + a t * Real.exp (-(y / R) ^ 2) from
      funext fun y ↦ gaussianOscillonAnsatz_apply (a t) R y]
    exact ((hsq.exp.const_mul (a t)).const_add (-1)).congr_deriv (by ring) |>.deriv
  let b₂ := 2 / R ^ 2; let b₃ := 3 / R ^ 2; let b₄ := 4 / R ^ 2
  have hb₂ : 0 < b₂ := by positivity
  have hb₃ : 0 < b₃ := by positivity
  have hb₄ : 0 < b₄ := by positivity
  have hexp : ∀ (m : ℕ) (x : ℝ), -(m : ℝ) * (x / R) ^ 2 = -((m : ℝ) / R ^ 2) * x ^ 2 :=
    fun m x ↦ by field_simp [hR.ne']
  let c₁ := 1 / 2 * deriv a t ^ 2 - 2 * a t ^ 2; let c₂ := -(2 * a t ^ 2 / R ^ 4)
  let c₃ := 2 * a t ^ 3; let c₄ := -(1 / 2 * a t ^ 4)
  let f₁ : ℝ → ℝ := fun x ↦ c₁ * Real.exp (-2 * (x / R) ^ 2)
  let f₂ : ℝ → ℝ := fun x ↦ c₂ * (x ^ 2 * Real.exp (-2 * (x / R) ^ 2))
  let f₃ : ℝ → ℝ := fun x ↦ c₃ * Real.exp (-3 * (x / R) ^ 2)
  let f₄ : ℝ → ℝ := fun x ↦ c₄ * Real.exp (-4 * (x / R) ^ 2)
  have hpt : (fun x : ℝ ↦ phi4LagrangianDensity (fun y s ↦ gaussianOscillonAnsatz (a s) R y) x t) =
      fun x : ℝ ↦ f₁ x + f₂ x + f₃ x + f₄ x := funext fun x ↦ by
    rw [phi4LagrangianDensity_apply, hdt x, hdx x, gaussianOscillonAnsatz_apply]
    have h2 : Real.exp (-(x / R) ^ 2) ^ 2 = Real.exp (-2 * (x / R) ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (-(x / R) ^ 2) ^ 3 = Real.exp (-3 * (x / R) ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h4 : Real.exp (-(x / R) ^ 2) ^ 4 = Real.exp (-4 * (x / R) ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp only [f₁, f₂, f₃, f₄, ← h2, ← h3, ← h4, c₁, c₂, c₃, c₄]; ring
  have hi₁ : Integrable f₁ := by
    simpa [f₁, show ∀ x : ℝ, -2 * (x / R) ^ 2 = -b₂ * x ^ 2 from fun x ↦ by
      simpa using hexp 2 x] using (integrable_exp_neg_mul_sq hb₂).const_mul c₁
  have hi₂ : Integrable f₂ := by
    simpa [f₂, show ∀ x : ℝ, -2 * (x / R) ^ 2 = -b₂ * x ^ 2 from fun x ↦ by
      simpa using hexp 2 x] using (integrable_pow_mul_exp_neg hb₂ 2).const_mul c₂
  have hi₃ : Integrable f₃ := by
    simpa [f₃, show ∀ x : ℝ, -3 * (x / R) ^ 2 = -b₃ * x ^ 2 from fun x ↦ by
      simpa using hexp 3 x] using (integrable_exp_neg_mul_sq hb₃).const_mul c₃
  have hi₄ : Integrable f₄ := by
    simpa [f₄, show ∀ x : ℝ, -4 * (x / R) ^ 2 = -b₄ * x ^ 2 from fun x ↦ by
      simpa using hexp 4 x] using (integrable_exp_neg_mul_sq hb₄).const_mul c₄
  have hI₂ : ∫ x : ℝ, Real.exp (-2 * (x / R) ^ 2) = R * Real.sqrt (Real.pi / 2) := by
    simpa using integral_exp_neg_div_sq hR (m := 2) (by decide)
  have hIx₂ : ∫ x : ℝ, x ^ 2 * Real.exp (-2 * (x / R) ^ 2) =
      R ^ 3 / 4 * Real.sqrt (Real.pi / 2) := by
    simp_rw [show ∀ x : ℝ, -2 * (x / R) ^ 2 = -b₂ * x ^ 2 from fun x ↦ by simpa using hexp 2 x]
    rw [integral_sq_mul_exp_neg hb₂, show Real.sqrt (Real.pi / b₂) = R * Real.sqrt (Real.pi / 2) by
      rw [show Real.pi / b₂ = R ^ 2 * (Real.pi / 2) by simp only [b₂]; field_simp [hR.ne'],
        Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]]
    simp only [b₂]; field_simp [hR.ne']; ring
  have hI₃ : ∫ x : ℝ, Real.exp (-3 * (x / R) ^ 2) =
      R * Real.sqrt (Real.pi / 2) * Real.sqrt (2 / 3) := by
    rw [show (∫ x : ℝ, Real.exp (-3 * (x / R) ^ 2)) = R * Real.sqrt (Real.pi / 3) by
        simpa using integral_exp_neg_div_sq hR (m := 3) (by decide),
      show Real.pi / 3 = (Real.pi / 2) * (2 / 3) by ring, Real.sqrt_mul (by positivity), mul_assoc]
  have hI₄ : ∫ x : ℝ, Real.exp (-4 * (x / R) ^ 2) = R * Real.sqrt (Real.pi / 2) / Real.sqrt 2 := by
    rw [show (∫ x : ℝ, Real.exp (-4 * (x / R) ^ 2)) = R * Real.sqrt (Real.pi / 4) by
        simpa using integral_exp_neg_div_sq hR (m := 4) (by decide),
      show Real.pi / 4 = (Real.pi / 2) / 2 by ring, Real.sqrt_div (by positivity), mul_div_assoc]
  rw [hpt,
    integral_add (f := fun x ↦ f₁ x + f₂ x + f₃ x) (g := f₄) ((hi₁.add hi₂).add hi₃) hi₄,
    integral_add (f := fun x ↦ f₁ x + f₂ x) (g := f₃) (hi₁.add hi₂) hi₃,
    integral_add (f := f₁) (g := f₂) hi₁ hi₂]
  simp only [f₁, f₂, f₃, f₄, integral_const_mul, hI₂, hIx₂, hI₃, hI₄,
    gaussianOscillonLagrangian_apply, c₁, c₂, c₃, c₄]
  field_simp [hR.ne', (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]; ring

/-- Euler–Lagrange expression of the single-mode Gaussian Lagrangian `(6.24)`. -/
theorem eulerLagrange1D_gaussianOscillonLagrangian {R : ℝ} (hR : 0 < R) {a : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 2 a t) :
    TauCeti.eulerLagrange1D (fun (v, q, _) ↦ gaussianOscillonLagrangian R q v) a t =
      Real.sqrt (Real.pi / 2) * R *
        (deriv (deriv a) t + (4 + 1 / R ^ 2) * a t -
          6 * Real.sqrt (2 / 3) * a t ^ 2 + Real.sqrt 2 * a t ^ 3) := by
  let L : ℝ × ℝ × ℝ → ℝ := fun (v, q, _) ↦ gaussianOscillonLagrangian R q v
  let c := Real.sqrt (Real.pi / 2) * R
  have hvel : ∀ v q s : ℝ, TauCeti.lagrangianVelDeriv L v q s = c * v := fun v q s ↦ by
    rw [TauCeti.lagrangianVelDeriv_def, show (fun w : ℝ ↦ L (w, q, s)) = fun w : ℝ ↦
        c * (1 / 2 * w ^ 2) + c * (-(4 * R ^ 2 + 1) / (2 * R ^ 2) * q ^ 2 +
          2 * Real.sqrt (2 / 3) * q ^ 3 - q ^ 4 / (2 * Real.sqrt 2)) from funext fun w ↦ by
      simp only [L, c, gaussianOscillonLagrangian_apply]; ring]
    exact ((((hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)).const_mul c).add_const _).congr_deriv
      (by ring) |>.deriv
  have hmom : HasDerivAt (TauCeti.lagrangianMomentum L a) (c * deriv (deriv a) t) t := by
    rw [show TauCeti.lagrangianMomentum L a = fun s ↦ c * deriv a s from
      funext fun s ↦ by rw [TauCeti.lagrangianMomentum_def, hvel]]
    exact (differentiableAt_deriv_of_contDiffAt ha).hasDerivAt.const_mul c
  have hpos : TauCeti.lagrangianPosDeriv L (deriv a t) (a t) t =
      c * (-(4 + 1 / R ^ 2) * a t + 6 * Real.sqrt (2 / 3) * a t ^ 2 - Real.sqrt 2 * a t ^ 3) := by
    rw [TauCeti.lagrangianPosDeriv_def, show (fun q : ℝ ↦ L (deriv a t, q, t)) = fun q : ℝ ↦
        c * (1 / 2 * deriv a t ^ 2) - c * ((4 * R ^ 2 + 1) / (2 * R ^ 2) * q ^ 2) +
          c * (2 * Real.sqrt (2 / 3) * q ^ 3) - c * (q ^ 4 / (2 * Real.sqrt 2)) from
        funext fun q ↦ by
      simp only [L, c, gaussianOscillonLagrangian_apply]; ring]
    have hd1 := ((hasDerivAt_pow 2 (a t)).const_mul ((4 * R ^ 2 + 1) / (2 * R ^ 2))).const_mul c
    have hd2 := ((hasDerivAt_pow 3 (a t)).const_mul (2 * Real.sqrt (2 / 3))).const_mul c
    have hd3 := ((hasDerivAt_pow 4 (a t)).div_const (2 * Real.sqrt 2)).const_mul c
    refine ((((hasDerivAt_const (a t) _).sub hd1).add hd2).sub hd3).congr_deriv ?_ |>.deriv
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hR.ne', (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
    ring_nf; rw [h2]; ring
  rw [TauCeti.eulerLagrange1D_def, hmom.deriv, hpos]; dsimp only [c]; ring

theorem eulerLagrange1D_gaussianOscillonLagrangian_eq_zero_iff {R : ℝ} (hR : 0 < R) {a : ℝ → ℝ}
    {t : ℝ} (ha : ContDiffAt ℝ 2 a t) :
    TauCeti.eulerLagrange1D (fun (v, q, _) ↦ gaussianOscillonLagrangian R q v) a t = 0 ↔
      deriv (deriv a) t + (4 + 1 / R ^ 2) * a t -
        6 * Real.sqrt (2 / 3) * a t ^ 2 + Real.sqrt 2 * a t ^ 3 = 0 := by
  rw [eulerLagrange1D_gaussianOscillonLagrangian hR ha, mul_eq_zero]
  have hc : Real.sqrt (Real.pi / 2) * R ≠ 0 :=
    mul_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)) hR.ne'
  exact ⟨fun h ↦ h.resolve_left hc, fun h ↦ Or.inr h⟩

/-! ## Section 2: Lindstedt–Poincaré Frequency `(6.22)` and Critical Amplitude `(6.23)` -/

/-- Linear natural frequency `ω₀(R) = √(4 + 1 / R^2)` of the Gaussian oscillon. -/
noncomputable def gaussianFreqZero (R : ℝ) : ℝ := Real.sqrt (4 + 1 / R ^ 2)

theorem gaussianFreqZero_def : gaussianFreqZero = fun R ↦ Real.sqrt (4 + 1 / R ^ 2) := by rfl

@[simp] theorem gaussianFreqZero_apply (R : ℝ) :
    gaussianFreqZero R = Real.sqrt (4 + 1 / R ^ 2) := by rfl

theorem gaussianFreqZero_sq {R : ℝ} (hR : R ≠ 0) : gaussianFreqZero R ^ 2 = 4 + 1 / R ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem two_lt_gaussianFreqZero {R : ℝ} (hR : R ≠ 0) : 2 < gaussianFreqZero R := by
  rw [gaussianFreqZero_apply, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : 0 < 1 / R ^ 2 := by positivity
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

theorem gaussianFreqZero_pos {R : ℝ} (hR : R ≠ 0) : 0 < gaussianFreqZero R :=
  (by norm_num : (0 : ℝ) < 2).trans (two_lt_gaussianFreqZero hR)

/-- Second-order Lindstedt–Poincaré frequency coefficient `(3√2 ω₀^2 - 80) / (8 ω₀^3)` `(6.22)`. -/
noncomputable def gaussianFreqCoeff2 (R : ℝ) : ℝ :=
  (3 * Real.sqrt 2 * gaussianFreqZero R ^ 2 - 80) / (8 * gaussianFreqZero R ^ 3)

theorem gaussianFreqCoeff2_def : gaussianFreqCoeff2 = fun R ↦
    (3 * Real.sqrt 2 * gaussianFreqZero R ^ 2 - 80) / (8 * gaussianFreqZero R ^ 3) := by rfl

@[simp] theorem gaussianFreqCoeff2_apply (R : ℝ) : gaussianFreqCoeff2 R =
    (3 * Real.sqrt 2 * gaussianFreqZero R ^ 2 - 80) / (8 * gaussianFreqZero R ^ 3) := by rfl

/-- Nonlinear Lindstedt–Poincaré oscillon frequency `(6.22)`: `ω(R, a₀) = ω₀ + a₀^2 ω₂`. -/
noncomputable def gaussianFreqApprox (R a₀ : ℝ) : ℝ :=
  gaussianFreqZero R + a₀ ^ 2 * gaussianFreqCoeff2 R

theorem gaussianFreqApprox_def :
    gaussianFreqApprox = fun R a₀ ↦ gaussianFreqZero R + a₀ ^ 2 * gaussianFreqCoeff2 R := by rfl

@[simp] theorem gaussianFreqApprox_apply (R a₀ : ℝ) :
    gaussianFreqApprox R a₀ = gaussianFreqZero R + a₀ ^ 2 * gaussianFreqCoeff2 R := by rfl

private lemma intervalIntegral_cos_mul_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * τ) = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hF : ∀ τ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ ↦ Real.sin ((k : ℝ) * s) / (k : ℝ)) (Real.cos ((k : ℝ) * τ)) τ :=
    fun τ _ ↦ (((Real.hasDerivAt_sin ((k : ℝ) * τ)).comp τ
      (by simpa using (hasDerivAt_id τ).const_mul (k : ℝ))).div_const (k : ℝ)).congr_deriv (by
      field_simp [hk_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
    show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]
  simp

private lemma intervalIntegral_cos_sq :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos τ ^ 2 = Real.pi := by
  rw [show (fun τ : ℝ ↦ Real.cos τ ^ 2) = fun τ : ℝ ↦ 1 / 2 + 1 / 2 * Real.cos (2 * τ) from
      funext fun τ ↦ by rw [Real.cos_two_mul]; ring,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    show ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * τ) = 0 by
      simpa using intervalIntegral_cos_mul_eq_zero (k := 2) (by decide)]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]; ring

private lemma intervalIntegral_cos_pow_four :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos τ ^ 4 = 3 * Real.pi / 4 := by
  have hfn : (fun τ : ℝ ↦ Real.cos τ ^ 4) =
      fun τ : ℝ ↦ (3 / 8 : ℝ) + 1 / 2 * Real.cos (2 * τ) + 1 / 8 * Real.cos (4 * τ) :=
    funext fun τ ↦ by
      rw [show Real.cos (4 * τ) = 2 * Real.cos (2 * τ) ^ 2 - 1 by
          rw [show (4 : ℝ) * τ = 2 * (2 * τ) by ring, Real.cos_two_mul], Real.cos_two_mul]; ring
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (3 / 8 : ℝ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun τ : ℝ ↦ 1 / 2 * Real.cos (2 * τ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hi3 : IntervalIntegrable (fun τ : ℝ ↦ 1 / 8 * Real.cos (4 * τ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [hfn, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    show ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * τ) = 0 by
      simpa using intervalIntegral_cos_mul_eq_zero (k := 2) (by decide),
    show ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (4 * τ) = 0 by
      simpa using intervalIntegral_cos_mul_eq_zero (k := 4) (by decide)]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]; ring

private lemma intervalIntegral_cos_sq_mul_cos_two :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos τ ^ 2 * Real.cos (2 * τ) = Real.pi / 2 := by
  rw [show (fun τ : ℝ ↦ Real.cos τ ^ 2 * Real.cos (2 * τ)) =
      fun τ : ℝ ↦ 2 * Real.cos τ ^ 4 - Real.cos τ ^ 2 from
      funext fun τ ↦ by rw [Real.cos_two_mul]; ring,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral_cos_pow_four, intervalIntegral_cos_sq]
  ring

/-- Second-order Lindstedt–Poincaré equation `ω₀^2 (a₂'' + a₂) - 2√6 a₁^2 = 0` for
`a₁(τ) = a₀ cos τ` and `a₂(τ) = (√6 a₀^2 / ω₀^2) (1 - 1/3 cos(2τ))`. -/
theorem gaussian_lindstedt_order2 {R : ℝ} (hR : R ≠ 0) (a₀ τ : ℝ) :
    let ω₀ := gaussianFreqZero R
    let a₁ : ℝ → ℝ := fun s ↦ a₀ * Real.cos s
    let a₂ : ℝ → ℝ := fun s ↦ Real.sqrt 6 * a₀ ^ 2 / ω₀ ^ 2 * (1 - 1 / 3 * Real.cos (2 * s))
    ω₀ ^ 2 * (deriv (deriv a₂) τ + a₂ τ) - 2 * Real.sqrt 6 * a₁ τ ^ 2 = 0 := by
  intro ω₀ a₁ a₂
  have hω₀ : ω₀ ≠ 0 := (gaussianFreqZero_pos hR).ne'
  let c := Real.sqrt 6 * a₀ ^ 2 / ω₀ ^ 2
  have hd1 : deriv a₂ = fun s : ℝ ↦ c * (2 / 3 * Real.sin (2 * s)) := funext fun s ↦
    (((hasDerivAt_const s (1 : ℝ)).sub (((Real.hasDerivAt_cos (2 * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul 2)).const_mul (1 / 3 : ℝ))).const_mul
      c).congr_deriv (by ring) |>.deriv
  have hd2 : deriv (deriv a₂) τ = c * (4 / 3 * Real.cos (2 * τ)) := by
    rw [hd1]
    exact ((((Real.hasDerivAt_sin (2 * τ)).comp τ
      (by simpa using (hasDerivAt_id τ).const_mul 2)).const_mul (2 / 3 : ℝ)).const_mul
      c).congr_deriv (by ring) |>.deriv
  rw [hd2]; simp only [a₁, a₂, c, Real.cos_two_mul]; field_simp [hω₀]; ring

/-- Exact `cos τ` Fourier projection of the third-order Lindstedt–Poincaré residual `(6.22)`. -/
theorem gaussian_lindstedt_secular_projection {R : ℝ} (hR : R ≠ 0) (a₀ ω₂ : ℝ) :
    let ω₀ := gaussianFreqZero R
    let a₁ : ℝ → ℝ := fun s ↦ a₀ * Real.cos s
    let a₂ : ℝ → ℝ := fun s ↦ Real.sqrt 6 * a₀ ^ 2 / ω₀ ^ 2 * (1 - 1 / 3 * Real.cos (2 * s))
    (1 / Real.pi) * ∫ τ in (0 : ℝ)..(2 * Real.pi),
        (2 * ω₀ * ω₂ * deriv (deriv a₁) τ - 4 * Real.sqrt 6 * a₁ τ * a₂ τ +
          Real.sqrt 2 * a₁ τ ^ 3) * Real.cos τ =
      a₀ * (-2 * ω₀ * ω₂ + a₀ ^ 2 * ((3 * Real.sqrt 2 * ω₀ ^ 2 - 80) / (4 * ω₀ ^ 2))) := by
  intro ω₀ a₁ a₂
  have ha₁_d2 : ∀ τ : ℝ, deriv (deriv a₁) τ = -a₀ * Real.cos τ := fun τ ↦ by
    rw [show deriv a₁ = fun s : ℝ ↦ -a₀ * Real.sin s from funext fun s ↦
      ((Real.hasDerivAt_cos s).const_mul a₀).congr_deriv (by ring) |>.deriv]
    exact ((Real.hasDerivAt_sin τ).const_mul (-a₀)).congr_deriv (by ring) |>.deriv
  let k₁ := -2 * ω₀ * ω₂ * a₀ - 4 * Real.sqrt 6 * (Real.sqrt 6 * a₀ ^ 3 / ω₀ ^ 2)
  let k₂ := 4 * Real.sqrt 6 * (Real.sqrt 6 * a₀ ^ 3 / (3 * ω₀ ^ 2))
  let k₃ := Real.sqrt 2 * a₀ ^ 3
  have hi1 : IntervalIntegrable (fun τ : ℝ ↦ k₁ * Real.cos τ ^ 2) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun τ : ℝ ↦ k₂ * (Real.cos τ ^ 2 * Real.cos (2 * τ)))
      volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hi3 : IntervalIntegrable (fun τ : ℝ ↦ k₃ * Real.cos τ ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [show (fun τ : ℝ ↦ (2 * ω₀ * ω₂ * deriv (deriv a₁) τ - 4 * Real.sqrt 6 * a₁ τ * a₂ τ +
        Real.sqrt 2 * a₁ τ ^ 3) * Real.cos τ) = fun τ : ℝ ↦ k₁ * Real.cos τ ^ 2 +
        k₂ * (Real.cos τ ^ 2 * Real.cos (2 * τ)) + k₃ * Real.cos τ ^ 4 from funext fun τ ↦ by
      rw [ha₁_d2 τ]; simp only [a₁, a₂, k₁, k₂, k₃]; ring,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_cos_sq,
    intervalIntegral_cos_sq_mul_cos_two, intervalIntegral_cos_pow_four]
  simp only [k₁, k₂, k₃]
  have hω₀ : ω₀ ≠ 0 := (gaussianFreqZero_pos hR).ne'
  field_simp [Real.pi_ne_zero, hω₀]
  rw [Real.sq_sqrt (by norm_num)]; ring

/-- Rigorous secular elimination theorem `(6.22)`: for `a₀ ≠ 0`, the `cos τ` projection vanishes
iff `ω₂ = a₀^2 * gaussianFreqCoeff2 R`. -/
theorem gaussian_lindstedt_secular_eq_zero_iff {R : ℝ} (hR : R ≠ 0) {a₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (ω₂ : ℝ) :
    let ω₀ := gaussianFreqZero R
    let a₁ : ℝ → ℝ := fun s ↦ a₀ * Real.cos s
    let a₂ : ℝ → ℝ := fun s ↦ Real.sqrt 6 * a₀ ^ 2 / ω₀ ^ 2 * (1 - 1 / 3 * Real.cos (2 * s))
    (1 / Real.pi) * ∫ τ in (0 : ℝ)..(2 * Real.pi),
        (2 * ω₀ * ω₂ * deriv (deriv a₁) τ - 4 * Real.sqrt 6 * a₁ τ * a₂ τ +
          Real.sqrt 2 * a₁ τ ^ 3) * Real.cos τ = 0 ↔
      ω₂ = a₀ ^ 2 * gaussianFreqCoeff2 R := by
  intro ω₀ a₁ a₂
  rw [gaussian_lindstedt_secular_projection hR a₀ ω₂, mul_eq_zero]
  simp only [ha₀, false_or, gaussianFreqCoeff2_apply]
  have hω : gaussianFreqZero R ≠ 0 := (gaussianFreqZero_pos hR).ne'
  constructor <;> intro h
  · have h' : 2 * gaussianFreqZero R * ω₂ =
        a₀ ^ 2 * ((3 * Real.sqrt 2 * gaussianFreqZero R ^ 2 - 80) /
          (4 * gaussianFreqZero R ^ 2)) := by linarith
    calc ω₂ = (2 * gaussianFreqZero R * ω₂) / (2 * gaussianFreqZero R) := by field_simp [hω]
      _ = _ := by rw [h']; field_simp [hω]; ring
  · rw [h]; field_simp [hω]; ring

/-- Critical amplitude `(6.23)` for oscillon formation:
`a₀^critical(R) = √(2 / 191 * (20 + 3 √2)) / R`. -/
noncomputable def gaussianCriticalAmp (R : ℝ) : ℝ :=
  Real.sqrt (2 / 191 * (20 + 3 * Real.sqrt 2)) / R

theorem gaussianCriticalAmp_def :
    gaussianCriticalAmp = fun R ↦ Real.sqrt (2 / 191 * (20 + 3 * Real.sqrt 2)) / R := by rfl

@[simp] theorem gaussianCriticalAmp_apply (R : ℝ) :
    gaussianCriticalAmp R = Real.sqrt (2 / 191 * (20 + 3 * Real.sqrt 2)) / R := by rfl

theorem gaussianCriticalAmp_pos {R : ℝ} (hR : 0 < R) : 0 < gaussianCriticalAmp R := by
  rw [gaussianCriticalAmp_apply]; positivity

/-- Rationalization identity underlying `(6.23)`:
`4 / (20 - 3√2) = 2 / 191 * (20 + 3√2)`. -/
theorem four_div_twenty_sub_three_sqrt_two :
    4 / (20 - 3 * Real.sqrt 2) = 2 / 191 * (20 + 3 * Real.sqrt 2) := by
  have hne : 20 - 3 * Real.sqrt 2 ≠ 0 := by
    have hsq : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hne]; ring_nf; rw [h2]; norm_num

/-- First-order mass-threshold relation `(6.23)`: substituting `ω₀ ≈ 2 + 1/(4R^2)` and
`ω₂(ω₀ ≈ 2) = a₀^2 (12√2 - 80)/64` into `ω₀ + ω₂ = 2` holds (for `R > 0, a₀ ≥ 0`) iff
`a₀ = gaussianCriticalAmp R`. -/
theorem gaussianCriticalAmp_iff_approx_threshold {R a₀ : ℝ} (hR : 0 < R) (ha₀ : 0 ≤ a₀) :
    (2 + 1 / (4 * R ^ 2)) +
        a₀ ^ 2 * ((3 * Real.sqrt 2 * (2 : ℝ) ^ 2 - 80) / (8 * (2 : ℝ) ^ 3)) = 2 ↔
      a₀ = gaussianCriticalAmp R := by
  have hne : 20 - 3 * Real.sqrt 2 ≠ 0 := by
    have hsq : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith
  rw [gaussianCriticalAmp_apply]
  have hsq_eq : (2 + 1 / (4 * R ^ 2)) +
      a₀ ^ 2 * ((3 * Real.sqrt 2 * (2 : ℝ) ^ 2 - 80) / (8 * (2 : ℝ) ^ 3)) = 2 ↔
      a₀ ^ 2 = (2 / 191 * (20 + 3 * Real.sqrt 2)) / R ^ 2 := by
    rw [← four_div_twenty_sub_three_sqrt_two]
    constructor <;> intro h
    · have hmul : a₀ ^ 2 * (20 - 3 * Real.sqrt 2) = 4 / R ^ 2 := by ring_nf at h ⊢; linarith
      calc a₀ ^ 2 = (a₀ ^ 2 * (20 - 3 * Real.sqrt 2)) / (20 - 3 * Real.sqrt 2) := by
            field_simp [hne]
        _ = 4 / (20 - 3 * Real.sqrt 2) / R ^ 2 := by rw [hmul]; ring
    · rw [h]; field_simp [hR.ne', hne]; ring
  rw [hsq_eq, ← sq_eq_sq₀ ha₀ (by positivity), div_pow, Real.sq_sqrt (by positivity)]

/-! ## Section 3: Effective Potential Bifurcation and `R < 2.6` Counterexample -/

/-- Exact bifurcation radius `R_crit = √(2 + 3√2 / 2) ≈ 2.0301` above which `gaussianEffectivePot R`
develops a positive local minimum. -/
noncomputable def gaussianBifurcationRadius : ℝ := Real.sqrt (2 + 3 * Real.sqrt 2 / 2)

theorem gaussianBifurcationRadius_def :
    gaussianBifurcationRadius = Real.sqrt (2 + 3 * Real.sqrt 2 / 2) := by rfl

theorem gaussianBifurcationRadius_pos : 0 < gaussianBifurcationRadius := by
  rw [gaussianBifurcationRadius_def]; positivity

theorem gaussianBifurcationRadius_sq :
    gaussianBifurcationRadius ^ 2 = 2 + 3 * Real.sqrt 2 / 2 := Real.sq_sqrt (by positivity)

/-- Rigorous numerical enclosure `2.03 < gaussianBifurcationRadius < 2.031`. -/
theorem gaussianBifurcationRadius_bounds :
    2.03 < gaussianBifurcationRadius ∧ gaussianBifurcationRadius < 2.031 := by
  have hs_lo : 1.4142 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs_hi : Real.sqrt 2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [gaussianBifurcationRadius_def]
  exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩

theorem hasDerivAt_gaussianEffectivePot {R : ℝ} (hR : R ≠ 0) (a : ℝ) :
    HasDerivAt (gaussianEffectivePot R)
      (a * (4 + 1 / R ^ 2 - 2 * Real.sqrt 6 * a + Real.sqrt 2 * a ^ 2)) a := by
  have hd1 := (hasDerivAt_pow 2 a).const_mul ((4 * R ^ 2 + 1) / (2 * R ^ 2))
  have hd2 := (hasDerivAt_pow 3 a).const_mul (2 * Real.sqrt (2 / 3))
  have hd3 := (hasDerivAt_pow 4 a).div_const (2 * Real.sqrt 2)
  refine ((hd1.sub hd2).add hd3).congr_deriv ?_
  have h6 := six_mul_sqrt_two_div_three
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hR, (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
  linear_combination -2 * R ^ 2 * a ^ 2 * Real.sqrt 2 * h6 - 2 * R ^ 2 * a ^ 3 * h2

theorem deriv_gaussianEffectivePot {R : ℝ} (hR : R ≠ 0) (a : ℝ) :
    deriv (gaussianEffectivePot R) a =
      a * (4 + 1 / R ^ 2 - 2 * Real.sqrt 6 * a + Real.sqrt 2 * a ^ 2) :=
  (hasDerivAt_gaussianEffectivePot hR a).deriv

theorem hasDerivAt_deriv_gaussianEffectivePot {R : ℝ} (hR : R ≠ 0) (a : ℝ) :
    HasDerivAt (deriv (gaussianEffectivePot R))
      (4 + 1 / R ^ 2 - 4 * Real.sqrt 6 * a + 3 * Real.sqrt 2 * a ^ 2) a := by
  rw [show deriv (gaussianEffectivePot R) = fun x : ℝ ↦
      (4 + 1 / R ^ 2) * x - 2 * Real.sqrt 6 * x ^ 2 + Real.sqrt 2 * x ^ 3 from
    funext fun x ↦ by rw [deriv_gaussianEffectivePot hR x]; ring]
  exact (((((hasDerivAt_id a).const_mul (4 + 1 / R ^ 2)).sub
    ((hasDerivAt_pow 2 a).const_mul (2 * Real.sqrt 6))).add
    ((hasDerivAt_pow 3 a).const_mul (Real.sqrt 2)))).congr_deriv (by ring)

theorem deriv_deriv_gaussianEffectivePot {R : ℝ} (hR : R ≠ 0) (a : ℝ) :
    deriv (deriv (gaussianEffectivePot R)) a =
      4 + 1 / R ^ 2 - 4 * Real.sqrt 6 * a + 3 * Real.sqrt 2 * a ^ 2 :=
  (hasDerivAt_deriv_gaussianEffectivePot hR a).deriv

private lemma gaussian_bifurcation_discriminant_iff {R : ℝ} (hR : 0 < R) :
    0 < 6 - 4 * Real.sqrt 2 - Real.sqrt 2 / R ^ 2 ↔ gaussianBifurcationRadius < R := by
  have hprod : (6 - 4 * Real.sqrt 2) * (2 + 3 * Real.sqrt 2 / 2) = Real.sqrt 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination -6 * h2
  have h64 : 0 < 6 - 4 * Real.sqrt 2 := by
    have hs : Real.sqrt 2 < 1.5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith
  have hiff : gaussianBifurcationRadius ^ 2 < R ^ 2 ↔ gaussianBifurcationRadius < R :=
    ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 hR.le h,
      fun h ↦ pow_lt_pow_left₀ h gaussianBifurcationRadius_pos.le (by decide)⟩
  rw [← hiff, gaussianBifurcationRadius_sq, sub_pos, div_lt_iff₀ (sq_pos_of_pos hR)]
  conv_lhs => lhs; rw [← hprod]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left h h64.le, fun h ↦ mul_lt_mul_of_pos_left h h64⟩

private lemma gaussian_quad_complete_square {R : ℝ} (hR : R ≠ 0) (a : ℝ) :
    Real.sqrt 2 * (4 + 1 / R ^ 2 - 2 * Real.sqrt 6 * a + Real.sqrt 2 * a ^ 2) =
      (Real.sqrt 2 * a - Real.sqrt 6) ^ 2 - (6 - 4 * Real.sqrt 2 - Real.sqrt 2 / R ^ 2) := by
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  field_simp [hR]; ring_nf; rw [h2sq, h6sq]; ring

/-- Exact bifurcation characterization for `gaussianEffectivePot`: for `R > 0`, a positive local
minimum exists on `(0, ∞)` iff `gaussianBifurcationRadius < R`. -/
theorem gaussianEffectivePot_exists_pos_localMin_iff {R : ℝ} (hR : 0 < R) :
    (∃ a : ℝ, 0 < a ∧ deriv (gaussianEffectivePot R) a = 0 ∧
        0 < deriv (deriv (gaussianEffectivePot R)) a) ↔
      gaussianBifurcationRadius < R := by
  rw [← gaussian_bifurcation_discriminant_iff hR]
  let D := 6 - 4 * Real.sqrt 2 - Real.sqrt 2 / R ^ 2
  constructor
  · rintro ⟨a, ha_pos, hd1, hd2⟩
    rw [deriv_gaussianEffectivePot hR.ne', mul_eq_zero] at hd1
    have hq0 := hd1.resolve_left ha_pos.ne'
    have hd_eq : (Real.sqrt 2 * a - Real.sqrt 6) ^ 2 = D := by
      have h := gaussian_quad_complete_square hR.ne' a; rw [hq0, mul_zero] at h; linarith
    rw [deriv_deriv_gaussianEffectivePot hR.ne'] at hd2
    have h2' : 0 < a * (2 * Real.sqrt 2 * a - 2 * Real.sqrt 6) := by linarith [hq0, hd2]
    have hne0 : Real.sqrt 2 * a - Real.sqrt 6 ≠ 0 := fun hz ↦ by
      have h0 : 2 * Real.sqrt 2 * a - 2 * Real.sqrt 6 = 0 := by linarith
      rw [h0, mul_zero] at h2'; exact lt_irrefl 0 h2'
    linarith [hd_eq, sq_pos_of_ne_zero hne0]
  · intro hD
    let a := (Real.sqrt 6 + Real.sqrt D) / Real.sqrt 2
    have hlin : Real.sqrt 2 * a - Real.sqrt 6 = Real.sqrt D := by
      dsimp only [a]; rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]; ring
    have hq0 : 4 + 1 / R ^ 2 - 2 * Real.sqrt 6 * a + Real.sqrt 2 * a ^ 2 = 0 := by
      have h := gaussian_quad_complete_square hR.ne' a
      rw [hlin, Real.sq_sqrt hD.le, sub_self, mul_eq_zero] at h
      exact h.resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
    refine ⟨a, by positivity, by rw [deriv_gaussianEffectivePot hR.ne', hq0, mul_zero], ?_⟩
    rw [deriv_deriv_gaussianEffectivePot hR.ne', show 4 + 1 / R ^ 2 - 4 * Real.sqrt 6 * a +
        3 * Real.sqrt 2 * a ^ 2 = (4 + 1 / R ^ 2 - 2 * Real.sqrt 6 * a + Real.sqrt 2 * a ^ 2) +
        2 * a * (Real.sqrt 2 * a - Real.sqrt 6) by ring, hq0, zero_add, hlin]
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr hD)

private lemma strictLocalMin_of_radius_gt {R : ℝ} (hR : 0 < R)
    (hgt : gaussianBifurcationRadius < R) :
    ∃ a_min : ℝ, 0 < a_min ∧ deriv (gaussianEffectivePot R) a_min = 0 ∧
      0 < deriv (deriv (gaussianEffectivePot R)) a_min ∧
      ∃ δ > 0, ∀ a : ℝ, a ≠ a_min → |a - a_min| < δ →
        gaussianEffectivePot R a_min < gaussianEffectivePot R a := by
  let D := 6 - 4 * Real.sqrt 2 - Real.sqrt 2 / R ^ 2
  have hD : 0 < D := (gaussian_bifurcation_discriminant_iff hR).mpr hgt
  let sD := Real.sqrt D
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD
  have hsD_sq : sD ^ 2 = D := Real.sq_sqrt hD.le
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  let a_minus := (Real.sqrt 6 - sD) / Real.sqrt 2
  let a_plus := (Real.sqrt 6 + sD) / Real.sqrt 2
  have hsD_lt : sD < Real.sqrt 6 := (Real.sqrt_lt' (by positivity)).mpr (by
    have hs1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hdiv : 0 < Real.sqrt 2 / R ^ 2 := by positivity
    rw [Real.sq_sqrt (by norm_num)]; dsimp only [D]; linarith)
  have ha_m_pos : 0 < a_minus := div_pos (by linarith) (Real.sqrt_pos.mpr (by norm_num))
  have ha_p_pos : 0 < a_plus := by positivity
  have hm_lt_p : a_minus < a_plus := by dsimp only [a_minus, a_plus]; gcongr; linarith
  have hfac : ∀ a : ℝ,
      deriv (gaussianEffectivePot R) a = Real.sqrt 2 * a * (a - a_minus) * (a - a_plus) := by
    intro a; rw [deriv_gaussianEffectivePot hR.ne']
    have hq_eq : 4 + 1 / R ^ 2 - 2 * Real.sqrt 6 * a + Real.sqrt 2 * a ^ 2 =
        Real.sqrt 2 * (a - a_minus) * (a - a_plus) := by
      apply mul_left_cancel₀ hs2_ne
      rw [gaussian_quad_complete_square hR.ne' a]
      change (Real.sqrt 2 * a - Real.sqrt 6) ^ 2 - D =
        Real.sqrt 2 * (Real.sqrt 2 * (a - a_minus) * (a - a_plus))
      dsimp only [a_minus, a_plus]
      rw [← hsD_sq]
      field_simp [hs2_ne]; ring
    rw [hq_eq]; ring
  have hc_pot : Continuous (gaussianEffectivePot R) := by rw [gaussianEffectivePot_def]; fun_prop
  have hanti : StrictAntiOn (gaussianEffectivePot R) (Icc a_minus a_plus) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a_minus a_plus) hc_pot.continuousOn fun a ha ↦ ?_
    rw [interior_Icc] at ha; rw [hfac a]
    have h1 : 0 < Real.sqrt 2 * a * (a - a_minus) :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (lt_trans ha_m_pos ha.1))
        (sub_pos.mpr ha.1)
    nlinarith [sub_neg.mpr ha.2]
  have hmono : StrictMonoOn (gaussianEffectivePot R) (Ici a_plus) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici a_plus) hc_pot.continuousOn fun a ha ↦ ?_
    rw [interior_Ici] at ha; rw [hfac a]
    have ha0 := lt_trans ha_p_pos ha; have hm := sub_pos.mpr (lt_trans hm_lt_p ha)
    have hp := sub_pos.mpr ha; positivity
  refine ⟨a_plus, ha_p_pos, by rw [hfac, sub_self, mul_zero], ?_,
    a_plus - a_minus, sub_pos.mpr hm_lt_p, fun a hne habs ↦ ?_⟩
  · have h0 : deriv (gaussianEffectivePot R) a_plus = 0 := by rw [hfac, sub_self, mul_zero]
    rw [deriv_gaussianEffectivePot hR.ne', mul_eq_zero] at h0
    have hq0 := h0.resolve_left ha_p_pos.ne'
    have hap : Real.sqrt 2 * a_plus - Real.sqrt 6 = sD := by
      dsimp only [a_plus]; rw [mul_div_cancel₀ _ hs2_ne]; ring
    rw [deriv_deriv_gaussianEffectivePot hR.ne', show 4 + 1 / R ^ 2 - 4 * Real.sqrt 6 * a_plus +
        3 * Real.sqrt 2 * a_plus ^ 2 = (4 + 1 / R ^ 2 - 2 * Real.sqrt 6 * a_plus +
        Real.sqrt 2 * a_plus ^ 2) + 2 * a_plus * (Real.sqrt 2 * a_plus - Real.sqrt 6) by ring,
      hq0, zero_add, hap]; positivity
  · rw [abs_sub_lt_iff] at habs
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · exact hanti ⟨by linarith, hlt.le⟩ ⟨hm_lt_p.le, le_rfl⟩ hlt
    · exact hmono le_rfl hgt'.le hgt'

/-- Standard-axioms counterexample at `R = 5 / 2 < 2.6` refuting the paper's prose claim
(lines 613, 638) that for `R < 2.6` the effective potential has only a local minimum at `a = 0`. -/
theorem gaussianEffectivePot_counterexample_five_halves :
    let R : ℝ := 5 / 2
    0 < R ∧ R < 2.6 ∧ ∃ a_min : ℝ,
      0 < a_min ∧ deriv (gaussianEffectivePot R) a_min = 0 ∧
      0 < deriv (deriv (gaussianEffectivePot R)) a_min ∧
      (∃ δ > 0, ∀ a : ℝ, a ≠ a_min → |a - a_min| < δ →
        gaussianEffectivePot R a_min < gaussianEffectivePot R a) := by
  intro R
  exact ⟨by norm_num [R], by norm_num [R],
    strictLocalMin_of_radius_gt (by norm_num [R])
      (lt_trans gaussianBifurcationRadius_bounds.2 (by norm_num [R]))⟩

theorem not_gaussianEffectivePot_unique_localMin_below_26 :
    ¬ (∀ R : ℝ, 0 < R → R < 2.6 → ∀ a : ℝ, 0 < a →
      ¬ (deriv (gaussianEffectivePot R) a = 0 ∧
        0 < deriv (deriv (gaussianEffectivePot R)) a)) := by
  intro h
  obtain ⟨hpos, hlt, a_min, ha_pos, hd1, hd2, _⟩ := gaussianEffectivePot_counterexample_five_halves
  exact h (5 / 2) hpos hlt a_min ha_pos ⟨hd1, hd2⟩

/-! ## Section 4: Static Energy of the Gaussian Ansatz and `K K̄` Pair-Creation Threshold -/

/-- Exact static energy of the single-mode Gaussian ansatz `gaussianOscillonAnsatz a R`
(`R > 0`). -/
theorem phi4StaticEnergy_gaussianOscillonAnsatz {R : ℝ} (hR : 0 < R) (a : ℝ) :
    phi4StaticEnergy (gaussianOscillonAnsatz a R) =
      Real.sqrt (Real.pi / 2) * R * gaussianEffectivePot R a := by
  have hlag := integral_phi4LagrangianDensity_gaussianOscillon hR (a := fun _ ↦ a) (t := 0)
    (differentiableAt_const a)
  have hstat : (fun x : ℝ ↦ phi4LagrangianDensity
      (fun y s ↦ gaussianOscillonAnsatz ((fun _ : ℝ ↦ a) s) R y) x 0) =
      fun x : ℝ ↦ -phi4StaticEnergyDensity (gaussianOscillonAnsatz a R) x :=
    funext fun x ↦ phi4LagrangianDensity_static (gaussianOscillonAnsatz a R) x 0
  rw [hstat, integral_neg, ← phi4StaticEnergy_apply,
    show deriv (fun _ : ℝ ↦ a) 0 = 0 from deriv_const 0 a,
    gaussianOscillonLagrangian_eq_effectivePot] at hlag
  linarith

/-- Conservation of `gaussianOscillonEnergy` along `C²` solutions of the effective EOM
`(6.24)`. -/
theorem hasDerivAt_gaussianOscillonEnergy_zero {R : ℝ} (hR : 0 < R) {a : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 2 a t)
    (heom : deriv (deriv a) t + (4 + 1 / R ^ 2) * a t -
      6 * Real.sqrt (2 / 3) * a t ^ 2 + Real.sqrt 2 * a t ^ 3 = 0) :
    HasDerivAt (fun s ↦ gaussianOscillonEnergy R (a s) (deriv a s)) 0 t := by
  have ha1 : HasDerivAt a (deriv a t) t := (ha.differentiableAt (by decide)).hasDerivAt
  have ha2 : HasDerivAt (deriv a) (deriv (deriv a) t) t :=
    (differentiableAt_deriv_of_contDiffAt ha).hasDerivAt
  have hpot : HasDerivAt (fun s ↦ gaussianEffectivePot R (a s))
      (a t * (4 + 1 / R ^ 2 - 2 * Real.sqrt 6 * a t + Real.sqrt 2 * a t ^ 2) *
        deriv a t) t :=
    (hasDerivAt_gaussianEffectivePot hR.ne' (a t)).comp t ha1
  have hkin : HasDerivAt (fun s ↦ 1 / 2 * deriv a s ^ 2) (deriv a t * deriv (deriv a) t) t :=
    ((ha2.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by
      simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
  have htot := (hkin.add hpot).const_mul (Real.sqrt (Real.pi / 2) * R)
  refine htot.congr_deriv ?_
  have h6 := six_mul_sqrt_two_div_three
  linear_combination Real.sqrt (Real.pi / 2) * R * deriv a t * (heom + a t ^ 2 * h6)

/-- Kink–antikink pair-creation energy threshold `2 M_K = 8 / 3` (Section 6, line 624). -/
theorem phi4StaticEnergy_pair_threshold : 2 * phi4StaticEnergy kink = 8 / 3 := by
  rw [phi4StaticEnergy_kink]; norm_num

/-- Total static energy `M_K + M_{K̄} = 8 / 3` of a separated kink–antikink pair. -/
theorem phi4StaticEnergy_kink_antikink_sum (x₀ y₀ : ℝ) :
    phi4StaticEnergy (kinkProfile x₀) + phi4StaticEnergy (antikinkProfile y₀) = 8 / 3 := by
  rw [phi4StaticEnergy_kinkProfile, phi4StaticEnergy_antikinkProfile]; norm_num

theorem two_mul_phi4StaticEnergy_kink_lt_gaussianOscillon_iff {R : ℝ} (hR : 0 < R) (a : ℝ) :
    2 * phi4StaticEnergy kink < phi4StaticEnergy (gaussianOscillonAnsatz a R) ↔
      8 / 3 < Real.sqrt (Real.pi / 2) * R * gaussianEffectivePot R a := by
  rw [phi4StaticEnergy_pair_threshold, phi4StaticEnergy_gaussianOscillonAnsatz hR a]

/-- At `R = 4, a = 2` (the upper-minimum regime of Fig. 9 / Section 6), the static energy of the
Gaussian ansatz exceeds the `K K̄` pair-creation threshold `2 M_K = 8 / 3`. -/
theorem two_mul_phi4StaticEnergy_kink_lt_gaussianOscillon_four_two :
    2 * phi4StaticEnergy kink < phi4StaticEnergy (gaussianOscillonAnsatz 2 4) := by
  rw [two_mul_phi4StaticEnergy_kink_lt_gaussianOscillon_iff (by norm_num : (0 : ℝ) < 4)]
  have hsqrt2 : 1.414 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt23 : Real.sqrt (2 / 3) < 0.82 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrtpi : 1.25 < Real.sqrt (Real.pi / 2) := by
    refine (Real.lt_sqrt (by norm_num)).mpr ?_
    linarith [Real.pi_gt_d2]
  have hU : 0.66 < gaussianEffectivePot 4 2 := by
    rw [gaussianEffectivePot_apply]
    have hdiv : (2 : ℝ) ^ 4 / (2 * Real.sqrt 2) = 4 * Real.sqrt 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [(Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]; linarith [h2]
    have hcoef : (4 * (4 : ℝ) ^ 2 + 1) / (2 * (4 : ℝ) ^ 2) * (2 : ℝ) ^ 2 = 65 / 8 := by norm_num
    have hpow3 : (2 : ℝ) ^ 3 = 8 := by norm_num
    rw [hdiv, hcoef, hpow3]
    linarith
  have hmul : 1.25 * 4 * 0.66 < Real.sqrt (Real.pi / 2) * 4 * gaussianEffectivePot 4 2 := by
    nlinarith
  linarith

end Papers.arxiv_2305_00497
