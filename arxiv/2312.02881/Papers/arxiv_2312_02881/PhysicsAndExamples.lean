module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Vladimir Zeitlin, "Divergence-Free Flux Globalization Based Well-Balanced
   Path-Conservative Central-Upwind Schemes for Rotating Shallow Water Magnetohydrodynamics",
   arXiv:2312.02881 (v1), https://arxiv.org/abs/2312.02881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02881.Defs
public import Papers.arxiv_2312_02881.GoverningEquations
public import Papers.arxiv_2312_02881.FluxGlobalization
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MRSW Energy Conservation, Geostrophic Balances, Polar Vortices, and Benchmark States

Physical reductions, Hamiltonian energy conservation, geostrophic and magneto-geostrophic
balances, nonconservative polar MRSW vortex equations, and analytical benchmark states in Section
4 of Chertock, Kurganov, Redle, and Zeitlin (`arXiv:2312.02881v1`), under standard Lean axioms.
Source: `main-v.tex`, lines 1171–1791; see
`README.md#formalization-notes` for
`(4.1)` (`\label{energy1}`, `exists_geostrophic_printedEnergyFlux1D_discrepancy`) and `(4.6)`
(`\label{2Dpolar}`, `printedPolarMRSW_uniform_flow_false`, `printedPolarMRSW_uniform_mag_false`).
-/

public section
namespace Papers.arxiv_2312_02881
open scoped ContDiff

private theorem hasDerivAt_sq_local {f : ℝ → ℝ} {df x : ℝ} (hf : HasDerivAt f df x) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f x * df) x := by
  rw [show 2 * f x * df = 2 * f x ^ (2 - 1) * df by ring]; exact hf.fun_pow 2
private theorem hasDerivAt_exp_neg_sq (y : ℝ) :
    HasDerivAt (fun η ↦ Real.exp (-η ^ 2)) (-2 * y * Real.exp (-y ^ 2)) y := by
  have h1 : HasDerivAt (fun η : ℝ ↦ -η ^ 2) (-2 * y) y :=
    ((hasDerivAt_sq_local (hasDerivAt_id y)).fun_neg).congr_deriv (by simp)
  exact h1.exp.congr_deriv (by ring)

/-! ### Section 4.1.1: 1-D Four-Variable Reduction, Energy Conservation, and Balances -/
/-- Reduced four-equation 1-D MRSW PDE system on $(h, u, v, a)$ under $h b = C$. -/
def IsReducedMRSW1DFourEq (g C : ℝ) (f Z : ℝ → ℝ) (h u v a : ℝ → ℝ → ℝ) : Prop := ∀ t y : ℝ,
  deriv (h · y) t + deriv (fun η ↦ h t η * v t η) y = 0 ∧
  deriv (fun τ ↦ h τ y * u τ y) t +
    deriv (fun η ↦ h t η * u t η * v t η - C * a t η) y = f y * h t y * v t y ∧
  deriv (fun τ ↦ h τ y * v τ y) t +
    deriv (fun η ↦ h t η * v t η ^ 2 + g / 2 * h t η ^ 2 - C ^ 2 / h t η) y =
    -f y * h t y * u t y - g * h t y * deriv Z y ∧
  deriv (fun τ ↦ h τ y * a τ y) t + deriv (fun η ↦ h t η * a t η * v t η - C * u t η) y = 0
/-- Pointwise characterization of `IsReducedMRSW1DFourEq`. -/
@[simp, grind =] theorem isReducedMRSW1DFourEq_iff (g C : ℝ) (f Z : ℝ → ℝ)
    (h u v a : ℝ → ℝ → ℝ) : IsReducedMRSW1DFourEq g C f Z h u v a ↔ ∀ t y : ℝ,
  deriv (h · y) t + deriv (fun η ↦ h t η * v t η) y = 0 ∧
  deriv (fun τ ↦ h τ y * u τ y) t +
    deriv (fun η ↦ h t η * u t η * v t η - C * a t η) y = f y * h t y * v t y ∧
  deriv (fun τ ↦ h τ y * v τ y) t +
    deriv (fun η ↦ h t η * v t η ^ 2 + g / 2 * h t η ^ 2 - C ^ 2 / h t η) y =
    -f y * h t y * u t y - g * h t y * deriv Z y ∧
  deriv (fun τ ↦ h τ y * a τ y) t + deriv (fun η ↦ h t η * a t η * v t η - C * u t η) y = 0 := by
  rfl
/-- Eliminating $b = C / h$ when $h \neq 0$ reduces `IsMRSW1DSolution` to
`IsReducedMRSW1DFourEq`. -/
theorem isMRSW1DSolution_elim_magB_iff (g C : ℝ) (f Z : ℝ → ℝ) (h u v a : ℝ → ℝ → ℝ)
    (hh : ∀ t y : ℝ, h t y ≠ 0) :
    IsMRSW1DSolution g f Z h u v a (fun t y ↦ C / h t y) ↔
      IsReducedMRSW1DFourEq g C f Z h u v a := by
  simp only [isMRSW1DSolution_iff, isReducedMRSW1DFourEq_iff]
  refine forall_congr' fun t ↦ forall_congr' fun y ↦ ?_
  have hhb : (fun η ↦ h t η * (C / h t η)) = fun _ ↦ C := funext fun η ↦ mul_div_cancel₀ C (hh t η)
  have hf1 : (fun η ↦ h t η * u t η * v t η - h t η * a t η * (C / h t η)) =
      fun η ↦ h t η * u t η * v t η - C * a t η := by ext η; have := hh t η; field_simp
  have hf2 : (fun η ↦ h t η * v t η ^ 2 + g / 2 * h t η ^ 2 - h t η * (C / h t η) ^ 2) =
      fun η ↦ h t η * v t η ^ 2 + g / 2 * h t η ^ 2 - C ^ 2 / h t η := by
    ext η; have := hh t η; field_simp
  have hf3 : (fun η ↦ h t η * a t η * v t η - h t η * (C / h t η) * u t η) =
      fun η ↦ h t η * a t η * v t η - C * u t η := by ext η; have := hh t η; field_simp
  rw [hhb, hf1, hf2, hf3, deriv_const]; simp
/-- For $b \equiv 0$, `IsMRSW1DSolution` decouples into 1-D RSW and passive advection of $h a$. -/
theorem isMRSW1DSolution_zero_magB_iff (g : ℝ) (f Z : ℝ → ℝ) (h u v a : ℝ → ℝ → ℝ) :
    IsMRSW1DSolution g f Z h u v a 0 ↔ ∀ t y : ℝ,
      deriv (h · y) t + deriv (fun η ↦ h t η * v t η) y = 0 ∧
      deriv (fun τ ↦ h τ y * u τ y) t + deriv (fun η ↦ h t η * u t η * v t η) y =
        f y * h t y * v t y ∧
      deriv (fun τ ↦ h τ y * v τ y) t + deriv (fun η ↦ h t η * v t η ^ 2 + g / 2 * h t η ^ 2) y =
        -f y * h t y * u t y - g * h t y * deriv Z y ∧
      deriv (fun τ ↦ h τ y * a τ y) t + deriv (fun η ↦ h t η * a t η * v t η) y = 0 := by
  simp [isMRSW1DSolution_iff]
/-- Differentiable solutions of `IsMRSW1DSolution` with $b \equiv 0$ and $h \neq 0$ satisfy
$a_t + v a_y = 0$. -/
theorem IsMRSW1DSolution.passive_advection_magA {g : ℝ} {f Z : ℝ → ℝ} {h u v a : ℝ → ℝ → ℝ}
    (hSol : IsMRSW1DSolution g f Z h u v a 0) {t y : ℝ} (hh0 : h t y ≠ 0)
    (hh_t : DifferentiableAt ℝ (h · y) t) (ha_t : DifferentiableAt ℝ (a · y) t)
    (hh_y : DifferentiableAt ℝ (h t ·) y) (hv_y : DifferentiableAt ℝ (v t ·) y)
    (ha_y : DifferentiableAt ℝ (a t ·) y) :
    deriv (a · y) t + v t y * deriv (a t ·) y = 0 := by
  have h1D := (isMRSW1DSolution_zero_magB_iff g f Z h u v a).mp hSol t y
  have eMass := h1D.1; have eAdv := h1D.2.2.2
  rw [(hh_y.hasDerivAt.fun_mul hv_y.hasDerivAt).deriv] at eMass
  rw [(hh_t.hasDerivAt.fun_mul ha_t.hasDerivAt).deriv,
    ((hh_y.hasDerivAt.fun_mul ha_y.hasDerivAt).fun_mul hv_y.hasDerivAt).deriv] at eAdv
  have hmul : h t y * (deriv (a · y) t + v t y * deriv (a t ·) y) = 0 := by
    linear_combination eAdv - a t y * eMass
  exact (mul_eq_zero.mp hmul).resolve_left hh0
/-- Hamiltonian energy density $h (u^2 + v^2 + a^2 + b^2) / 2 + g h (h / 2 + Z)$ of 1-D MRSW. -/
noncomputable def energyDensity1D (g Z h u v a b : ℝ) : ℝ :=
  h * (u ^ 2 + v ^ 2 + a ^ 2 + b ^ 2) / 2 + g * h * (h / 2 + Z)
/-- Function-level unfolding of `energyDensity1D`. -/
theorem energyDensity1D_def (g : ℝ) : energyDensity1D g = fun Z h u v a b ↦
    h * (u ^ 2 + v ^ 2 + a ^ 2 + b ^ 2) / 2 + g * h * (h / 2 + Z) := by rfl
/-- Pointwise evaluation of `energyDensity1D`. -/
@[simp, grind =] theorem energyDensity1D_apply (g Z h u v a b : ℝ) : energyDensity1D g Z h u v a b =
    h * (u ^ 2 + v ^ 2 + a ^ 2 + b ^ 2) / 2 + g * h * (h / 2 + Z) := by rfl
/-- Meridional energy flux $h v ((u^2 + v^2 + a^2 + b^2) / 2 + g (h + Z)) - h b (a u + b v)$. -/
noncomputable def energyFlux1D (g Z h u v a b : ℝ) : ℝ :=
  h * v * ((u ^ 2 + v ^ 2 + a ^ 2 + b ^ 2) / 2 + g * (h + Z)) - h * b * (a * u + b * v)
/-- Function-level unfolding of `energyFlux1D`. -/
theorem energyFlux1D_def (g : ℝ) : energyFlux1D g = fun Z h u v a b ↦
    h * v * ((u ^ 2 + v ^ 2 + a ^ 2 + b ^ 2) / 2 + g * (h + Z)) - h * b * (a * u + b * v) := by rfl
/-- Pointwise evaluation of `energyFlux1D`. -/
@[simp, grind =] theorem energyFlux1D_apply (g Z h u v a b : ℝ) : energyFlux1D g Z h u v a b =
    h * v * ((u ^ 2 + v ^ 2 + a ^ 2 + b ^ 2) / 2 + g * (h + Z)) - h * b * (a * u + b * v) := by rfl
/-- Exact energy conservation $\partial_t \mathcal{E} + \partial_y \mathcal{G} = 0$ for smooth
solutions of `IsMRSW1DSolution` satisfying $\partial_t (h b) = 0$ over stationary topography $Z$. -/
theorem IsMRSW1DSolution.energy_conservation {g : ℝ} {f Z : ℝ → ℝ} {h u v a b : ℝ → ℝ → ℝ}
    (hSol : IsMRSW1DSolution g f Z h u v a b)
    (hbt : ∀ t y : ℝ, deriv (fun τ ↦ h τ y * b τ y) t = 0) {t y : ℝ}
    (hh_t : DifferentiableAt ℝ (h · y) t) (hu_t : DifferentiableAt ℝ (u · y) t)
    (hv_t : DifferentiableAt ℝ (v · y) t) (ha_t : DifferentiableAt ℝ (a · y) t)
    (hb_t : DifferentiableAt ℝ (b · y) t) (hh_y : DifferentiableAt ℝ (h t ·) y)
    (hu_y : DifferentiableAt ℝ (u t ·) y) (hv_y : DifferentiableAt ℝ (v t ·) y)
    (ha_y : DifferentiableAt ℝ (a t ·) y) (hb_y : DifferentiableAt ℝ (b t ·) y)
    (hZ_y : DifferentiableAt ℝ Z y) :
    deriv (fun τ ↦ energyDensity1D g (Z y) (h τ y) (u τ y) (v τ y) (a τ y) (b τ y)) t +
      deriv (fun η ↦ energyFlux1D g (Z η) (h t η) (u t η) (v t η) (a t η) (b t η)) y = 0 := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := (isMRSW1DSolution_iff g f Z h u v a b).mp hSol t y
  have e5 := hbt t y
  rw [(hh_y.hasDerivAt.fun_mul hv_y.hasDerivAt).deriv] at e0
  rw [(hh_t.hasDerivAt.fun_mul hu_t.hasDerivAt).deriv,
    (((hh_y.hasDerivAt.fun_mul hu_y.hasDerivAt).fun_mul hv_y.hasDerivAt).fun_sub
      ((hh_y.hasDerivAt.fun_mul ha_y.hasDerivAt).fun_mul hb_y.hasDerivAt)).deriv] at e1
  rw [(hh_t.hasDerivAt.fun_mul hv_t.hasDerivAt).deriv,
    (((hh_y.hasDerivAt.fun_mul (hasDerivAt_sq_local hv_y.hasDerivAt)).fun_add
      ((hasDerivAt_sq_local hh_y.hasDerivAt).const_mul (g / 2))).fun_sub
        (hh_y.hasDerivAt.fun_mul (hasDerivAt_sq_local hb_y.hasDerivAt))).deriv] at e2
  rw [(hh_t.hasDerivAt.fun_mul ha_t.hasDerivAt).deriv,
    (((hh_y.hasDerivAt.fun_mul ha_y.hasDerivAt).fun_mul hv_y.hasDerivAt).fun_sub
      ((hh_y.hasDerivAt.fun_mul hb_y.hasDerivAt).fun_mul hu_y.hasDerivAt)).deriv] at e3
  rw [(hh_y.hasDerivAt.fun_mul hb_y.hasDerivAt).deriv] at e4
  rw [(hh_t.hasDerivAt.fun_mul hb_t.hasDerivAt).deriv] at e5
  have hKE_t := (((hasDerivAt_sq_local hu_t.hasDerivAt).fun_add
    (hasDerivAt_sq_local hv_t.hasDerivAt)).fun_add
    (hasDerivAt_sq_local ha_t.hasDerivAt)).fun_add (hasDerivAt_sq_local hb_t.hasDerivAt)
  have hKE_y := (((hasDerivAt_sq_local hu_y.hasDerivAt).fun_add
    (hasDerivAt_sq_local hv_y.hasDerivAt)).fun_add
    (hasDerivAt_sq_local ha_y.hasDerivAt)).fun_add (hasDerivAt_sq_local hb_y.hasDerivAt)
  have hE := ((hh_t.hasDerivAt.fun_mul hKE_t).div_const 2).fun_add
    ((hh_t.hasDerivAt.const_mul g).fun_mul ((hh_t.hasDerivAt.div_const 2).add_const (Z y)))
  have hF := (((hh_y.hasDerivAt.fun_mul hv_y.hasDerivAt).fun_mul
    ((hKE_y.div_const 2).fun_add ((hh_y.hasDerivAt.fun_add hZ_y.hasDerivAt).const_mul g))).fun_sub
    ((hh_y.hasDerivAt.fun_mul hb_y.hasDerivAt).fun_mul
      ((ha_y.hasDerivAt.fun_mul hu_y.hasDerivAt).fun_add
        (hb_y.hasDerivAt.fun_mul hv_y.hasDerivAt))))
  simp only [energyDensity1D_apply, energyFlux1D_apply]; rw [hE.deriv, hF.deriv]
  linear_combination
    ((g * h t y + g * Z y) - (u t y ^ 2 + v t y ^ 2 + a t y ^ 2 + b t y ^ 2) / 2) * e0 +
      u t y * e1 + v t y * e2 + a t y * e3 + (a t y * u t y + b t y * v t y) * e4 + b t y * e5
/-- Exact energy conservation for differentiable solutions of `IsPowellMRSW1DVectorSolution` with
$h \neq 0$ and $\partial_y (h b) = 0$. -/
theorem IsPowellMRSW1DVectorSolution.energy_conservation {g : ℝ} {f Z : ℝ → ℝ}
    {h u v a b : ℝ → ℝ → ℝ} (hVec : IsPowellMRSW1DVectorSolution g f Z
      (fun t y ↦ mrswState (h t y) (u t y) (v t y) (a t y) (b t y)))
    (hh0 : ∀ t y : ℝ, h t y ≠ 0) (hby : ∀ t y : ℝ, deriv (fun η ↦ h t η * b t η) y = 0) {t y : ℝ}
    (hh_t : DifferentiableAt ℝ (h · y) t) (hu_t : DifferentiableAt ℝ (u · y) t)
    (hv_t : DifferentiableAt ℝ (v · y) t) (ha_t : DifferentiableAt ℝ (a · y) t)
    (hb_t : DifferentiableAt ℝ (b · y) t) (hh_y : DifferentiableAt ℝ (h t ·) y)
    (hu_y : DifferentiableAt ℝ (u t ·) y) (hv_y : DifferentiableAt ℝ (v t ·) y)
    (ha_y : DifferentiableAt ℝ (a t ·) y) (hb_y : DifferentiableAt ℝ (b t ·) y)
    (hZ_y : DifferentiableAt ℝ Z y) :
    deriv (fun τ ↦ energyDensity1D g (Z y) (h τ y) (u τ y) (v τ y) (a τ y) (b τ y)) t +
      deriv (fun η ↦ energyFlux1D g (Z η) (h t η) (u t η) (v t η) (a t η) (b t η)) y = 0 := by
  have hPow := (isPowellMRSW1DVectorSolution_mrswState_iff g f Z h u v a b hh0).mp hVec
  obtain ⟨hCons, hbt⟩ := (isPowellMRSW1DSolution_iff_isMRSW1DSolution_of_deriv_y_eq_zero
    g f Z h u v a b hby).mp hPow
  exact hCons.energy_conservation hbt hh_t hu_t hv_t ha_t hb_t hh_y hu_y hv_y ha_y hb_y hZ_y
/-- Literal printed 1-D energy flux omitting the factor $h v$ before $g (h + Z)$. -/
noncomputable def printedEnergyFlux1D (g Z h u v a b : ℝ) : ℝ :=
  h * v * (u ^ 2 + v ^ 2 + a ^ 2 + b ^ 2) / 2 + g * (h + Z) - h * b * (a * u + b * v)
/-- Function-level unfolding of `printedEnergyFlux1D`. -/
theorem printedEnergyFlux1D_def (g : ℝ) : printedEnergyFlux1D g = fun Z h u v a b ↦
    h * v * (u ^ 2 + v ^ 2 + a ^ 2 + b ^ 2) / 2 + g * (h + Z) - h * b * (a * u + b * v) := by rfl
/-- Pointwise evaluation of `printedEnergyFlux1D`. -/
@[simp, grind =] theorem printedEnergyFlux1D_apply (g Z h u v a b : ℝ) :
    printedEnergyFlux1D g Z h u v a b =
      h * v * (u ^ 2 + v ^ 2 + a ^ 2 + b ^ 2) / 2 + g * (h + Z) - h * b * (a * u + b * v) := by rfl
/-- Smooth positive-depth geostrophic solution ($h(y) = 2 + e^{-y^2}$, $u(y) = 2 y e^{-y^2}$)
satisfying true energy conservation while `printedEnergyFlux1D` fails at $y = 1$. -/
theorem exists_geostrophic_printedEnergyFlux1D_discrepancy :
    ∃ (h u : ℝ → ℝ → ℝ), (∀ t y : ℝ, 0 < h t y) ∧
      IsMRSW1DSolution 1 (fun _ ↦ 1) (fun _ ↦ 0) h u 0 0 0 ∧
      (∀ t y : ℝ, deriv (fun τ ↦ h τ y * (0 : ℝ)) t = 0) ∧
      deriv (fun τ ↦ energyDensity1D 1 0 (h τ 1) (u τ 1) 0 0 0) 0 +
        deriv (fun η ↦ energyFlux1D 1 0 (h 0 η) (u 0 η) 0 0 0) 1 = 0 ∧
      deriv (fun τ ↦ energyDensity1D 1 0 (h τ 1) (u τ 1) 0 0 0) 0 +
        deriv (fun η ↦ printedEnergyFlux1D 1 0 (h 0 η) (u 0 η) 0 0 0) 1 ≠ 0 := by
  let h : ℝ → ℝ → ℝ := fun _ y ↦ 2 + Real.exp (-y ^ 2)
  let u : ℝ → ℝ → ℝ := fun _ y ↦ 2 * y * Real.exp (-y ^ 2)
  have hdh (y : ℝ) : HasDerivAt (fun η ↦ 2 + Real.exp (-η ^ 2)) (-2 * y * Real.exp (-y ^ 2)) y := by
    simpa using (hasDerivAt_exp_neg_sq y).const_add 2
  refine ⟨h, u, fun _ y ↦ by dsimp [h]; positivity, ?_, fun _ _ ↦ by simp, by simp [h, u], ?_⟩
  · rw [isMRSW1DSolution_iff]; intro _ y
    have hmom := (hasDerivAt_sq_local (hdh y)).const_mul ((1 : ℝ) / 2)
    refine ⟨by simp [h], by simp [h, u], ?_, by simp, by simp⟩
    simp only [Pi.zero_apply, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero,
      deriv_const, h, u]
    rw [hmom.deriv]; ring
  · have hp : (fun η ↦ printedEnergyFlux1D 1 0 (h 0 η) (u 0 η) 0 0 0) =
        fun η ↦ 2 + Real.exp (-η ^ 2) := by ext η; simp [h]
    rw [show (fun τ ↦ energyDensity1D 1 0 (h τ 1) (u τ 1) 0 0 0) =
        fun _ ↦ energyDensity1D 1 0 (h 0 1) (u 0 1) 0 0 0 by rfl, deriv_const, zero_add, hp,
      (hdh 1).deriv]
    linarith [Real.exp_pos (-1 ^ 2)]
/-- One-dimensional geostrophic balance $f u = -g h_y$ with $v = a = b = 0$. -/
def IsGeostrophic1D (g : ℝ) (f h u v a b : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, f y * u y = -g * deriv h y ∧ v y = 0 ∧ a y = 0 ∧ b y = 0
/-- Pointwise characterization of `IsGeostrophic1D`. -/
@[simp, grind =] theorem isGeostrophic1D_iff (g : ℝ) (f h u v a b : ℝ → ℝ) :
    IsGeostrophic1D g f h u v a b ↔
      ∀ y : ℝ, f y * u y = -g * deriv h y ∧ v y = 0 ∧ a y = 0 ∧ b y = 0 := by rfl
/-- Differentiable stationary `IsGeostrophic1D` profiles over flat topography solve
`IsMRSW1DSolution`. -/
theorem IsGeostrophic1D.isMRSW1DSolution {g : ℝ} {f Z h u v a b : ℝ → ℝ}
    (hGeo : IsGeostrophic1D g f h u v a b) (hh : Differentiable ℝ h)
    (hdZ : ∀ y : ℝ, deriv Z y = 0) :
    IsMRSW1DSolution g f Z (fun _ ↦ h) (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ a) (fun _ ↦ b) := by
  have hG := (isGeostrophic1D_iff g f h u v a b).mp hGeo
  have hv0 : v = 0 := funext fun η ↦ (hG η).2.1
  have ha0 : a = 0 := funext fun η ↦ (hG η).2.2.1
  have hb0 : b = 0 := funext fun η ↦ (hG η).2.2.2
  subst hv0 ha0 hb0; rw [isMRSW1DSolution_iff]; intro _ y
  have hmom := ((hasDerivAt_sq_local (hh y).hasDerivAt).const_mul (g / 2)).deriv
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simp only [Pi.zero_apply, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero,
    deriv_const, hdZ y]
  rw [hmom]; linear_combination h y * (hG y).1
/-- One-dimensional magneto-geostrophic balance $f u = -g h_y + b b_y$. -/
def IsMagnetoGeostrophic1D (g : ℝ) (f h u b : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, f y * u y = -g * deriv h y + b y * deriv b y
/-- Pointwise characterization of `IsMagnetoGeostrophic1D`. -/
@[simp, grind =] theorem isMagnetoGeostrophic1D_iff (g : ℝ) (f h u b : ℝ → ℝ) :
    IsMagnetoGeostrophic1D g f h u b ↔ ∀ y : ℝ, f y * u y = -g * deriv h y + b y * deriv b y := by
  rfl
/-- Stationary meridional momentum equivalence with `IsMagnetoGeostrophic1D` when $v \equiv 0$,
$Z_y \equiv 0$, $(h b)_y \equiv 0$, and $h(y) \neq 0$. -/
theorem stationary_meridionalMom_iff_isMagnetoGeostrophic1D (g : ℝ) {f Z h u b : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hb : Differentiable ℝ b) (hh0 : ∀ y : ℝ, h y ≠ 0)
    (hdZ : ∀ y : ℝ, deriv Z y = 0) (hhb : ∀ y : ℝ, deriv (fun η ↦ h η * b η) y = 0) :
    (∀ y : ℝ, deriv (fun _ : ℝ ↦ h y * (0 : ℝ)) 0 +
        deriv (fun η ↦ h η * (0 : ℝ) ^ 2 + g / 2 * h η ^ 2 - h η * b η ^ 2) y =
      -f y * h y * u y - g * h y * deriv Z y) ↔ IsMagnetoGeostrophic1D g f h u b := by
  rw [isMagnetoGeostrophic1D_iff]; refine forall_congr' fun y ↦ ?_
  have hd_hb := ((hh y).hasDerivAt.fun_mul (hb y).hasDerivAt).deriv; rw [hhb y] at hd_hb
  have hd_flux := (((hasDerivAt_sq_local (hh y).hasDerivAt).const_mul (g / 2)).fun_sub
    ((hh y).hasDerivAt.fun_mul (hasDerivAt_sq_local (hb y).hasDerivAt))).deriv
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, deriv_const, hdZ y, sub_zero]
  rw [hd_flux]; constructor
  · intro heq
    have hmul : h y * (f y * u y - (-g * deriv h y + b y * deriv b y)) = 0 := by
      linear_combination heq - b y * hd_hb
    linarith [(mul_eq_zero.mp hmul).resolve_left (hh0 y)]
  · intro hmg; linear_combination h y * hmg + b y * hd_hb
/-- Dimensionless Rossby number $\mathrm{Ro} = \mathfrak{U} / (f \mathfrak{L})$. -/
noncomputable def rossbyNumber (U f L : ℝ) : ℝ := U / (f * L)
/-- Function-level unfolding of `rossbyNumber`. -/
theorem rossbyNumber_def (U f : ℝ) : rossbyNumber U f = fun L ↦ U / (f * L) := by rfl
/-- Pointwise evaluation of `rossbyNumber`. -/
@[simp, grind =] theorem rossbyNumber_apply (U f L : ℝ) : rossbyNumber U f L = U / (f * L) := by rfl
/-- Dimensionless magnetic Rossby number $\mathrm{Ro}_m = \mathfrak{B} / (f \mathfrak{L})$. -/
noncomputable def magneticRossbyNumber (B f L : ℝ) : ℝ := B / (f * L)
/-- Function-level unfolding of `magneticRossbyNumber`. -/
theorem magneticRossbyNumber_def (B f : ℝ) : magneticRossbyNumber B f = fun L ↦ B / (f * L) := by
  rfl
/-- Pointwise evaluation of `magneticRossbyNumber`. -/
@[simp, grind =] theorem magneticRossbyNumber_apply (B f L : ℝ) :
    magneticRossbyNumber B f L = B / (f * L) := by rfl
/-- Inertial period $T_f = 2 \pi / f$ associated with Coriolis parameter $f$. -/
noncomputable def inertialPeriod (f : ℝ) : ℝ := 2 * Real.pi / f
/-- Function-level unfolding of `inertialPeriod`. -/
theorem inertialPeriod_def : inertialPeriod = fun f ↦ 2 * Real.pi / f := by rfl
/-- Pointwise evaluation of `inertialPeriod`. -/
@[simp, grind =] theorem inertialPeriod_apply (f : ℝ) : inertialPeriod f = 2 * Real.pi / f := by rfl
/-- Time-averaged 1-D magneto-geostrophic balance over $[2 T_f, T]$. -/
def IsTimeAvgMagnetoGeostrophic1D (g T : ℝ) (f : ℝ → ℝ) (h u b : ℝ → ℝ → ℝ) : Prop := ∀ y : ℝ,
  1 / (T - 2 * inertialPeriod (f y)) *
    (∫ t in (2 * inertialPeriod (f y))..T, (g * deriv (h t ·) y - b t y * deriv (b t ·) y)) =
  -(1 / (T - 2 * inertialPeriod (f y)) * (∫ t in (2 * inertialPeriod (f y))..T, f y * u t y))
/-- Pointwise characterization of `IsTimeAvgMagnetoGeostrophic1D`. -/
@[simp, grind =] theorem isTimeAvgMagnetoGeostrophic1D_iff (g T : ℝ) (f : ℝ → ℝ)
    (h u b : ℝ → ℝ → ℝ) : IsTimeAvgMagnetoGeostrophic1D g T f h u b ↔ ∀ y : ℝ,
  1 / (T - 2 * inertialPeriod (f y)) *
    (∫ t in (2 * inertialPeriod (f y))..T, (g * deriv (h t ·) y - b t y * deriv (b t ·) y)) =
  -(1 / (T - 2 * inertialPeriod (f y)) * (∫ t in (2 * inertialPeriod (f y))..T, f y * u t y)) := by
  rfl
/-- Every stationary `IsMagnetoGeostrophic1D` profile satisfies `IsTimeAvgMagnetoGeostrophic1D`. -/
theorem IsMagnetoGeostrophic1D.isTimeAvgMagnetoGeostrophic1D {g : ℝ} {f h u b : ℝ → ℝ}
    (hMG : IsMagnetoGeostrophic1D g f h u b) (T : ℝ) :
    IsTimeAvgMagnetoGeostrophic1D g T f (fun _ ↦ h) (fun _ ↦ u) (fun _ ↦ b) := by
  rw [isTimeAvgMagnetoGeostrophic1D_iff]; intro y
  have hpt : g * deriv h y - b y * deriv b y = -(f y * u y) := by
    linarith [(isMagnetoGeostrophic1D_iff g f h u b).mp hMG y]
  simp [hpt, intervalIntegral.integral_const]
/-- Inertial oscillations $(A \cos(f_c t), -A \sin(f_c t))$ solve $u' = f_c v$, $v' = -f_c u$,
average to zero over $[2 T_f, (m + 2) T_f]$, and preserve `IsTimeAvgMagnetoGeostrophic1D`. -/
theorem timeAvg_inertialOscillation_superposition {g fc : ℝ} (hfc : fc ≠ 0) {h b uEq A : ℝ → ℝ}
    (hMG : IsMagnetoGeostrophic1D g (fun _ ↦ fc) h uEq b) (m : ℕ) :
    (∀ y t : ℝ,
      deriv (fun τ ↦ A y * Real.cos (fc * τ)) t = fc * (-A y * Real.sin (fc * t)) ∧
      deriv (fun τ ↦ -A y * Real.sin (fc * τ)) t = -fc * (A y * Real.cos (fc * t))) ∧
    (∀ y : ℝ, ∫ t in (2 * inertialPeriod fc)..((m + 2 : ℝ) * inertialPeriod fc),
      fc * (A y * Real.cos (fc * t)) = 0) ∧
    IsTimeAvgMagnetoGeostrophic1D g ((m + 2 : ℝ) * inertialPeriod fc) (fun _ ↦ fc)
      (fun _ ↦ h) (fun t y ↦ uEq y + A y * Real.cos (fc * t)) (fun _ ↦ b) := by
  have hint (y : ℝ) : IntervalIntegrable (fun t ↦ fc * (A y * Real.cos (fc * t)))
      MeasureTheory.volume (2 * inertialPeriod fc) ((m + 2 : ℝ) * inertialPeriod fc) :=
    (by fun_prop : Continuous fun t ↦ fc * (A y * Real.cos (fc * t))).intervalIntegrable _ _
  have hosc (y t : ℝ) :
      HasDerivAt (fun τ ↦ A y * Real.sin (fc * τ)) (fc * (A y * Real.cos (fc * t))) t ∧
      HasDerivAt (fun τ ↦ A y * Real.cos (fc * τ)) (fc * (-A y * Real.sin (fc * t))) t ∧
      HasDerivAt (fun τ ↦ -A y * Real.sin (fc * τ)) (-fc * (A y * Real.cos (fc * t))) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ fc * τ) fc t := by
      simpa using (hasDerivAt_id t).const_mul fc
    exact ⟨(hlin.sin.const_mul (A y)).congr_deriv (by ring),
      (hlin.cos.const_mul (A y)).congr_deriv (by ring),
      (hlin.sin.const_mul (-A y)).congr_deriv (by ring)⟩
  have hint_zero (y : ℝ) : ∫ t in (2 * inertialPeriod fc)..((m + 2 : ℝ) * inertialPeriod fc),
      fc * (A y * Real.cos (fc * t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hosc y t).1) (hint y)]
    simp only [inertialPeriod_apply]
    have ha1 : fc * ((m + 2 : ℝ) * (2 * Real.pi / fc)) = ((2 * (m + 2) : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp [hfc]
    have ha2 : fc * (2 * (2 * Real.pi / fc)) = ((4 : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp [hfc]; norm_num
    rw [ha1, ha2, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, sub_self]
  refine ⟨fun y t ↦ ⟨(hosc y t).2.1.deriv, (hosc y t).2.2.deriv⟩, hint_zero, ?_⟩
  rw [isTimeAvgMagnetoGeostrophic1D_iff]; intro y
  have hadd : (fun t ↦ fc * (uEq y + A y * Real.cos (fc * t))) =
      fun t ↦ fc * uEq y + fc * (A y * Real.cos (fc * t)) := by ext t; ring
  rw [hadd, intervalIntegral.integral_add intervalIntegrable_const (hint y), hint_zero y, add_zero]
  exact (isTimeAvgMagnetoGeostrophic1D_iff g ((m + 2 : ℝ) * inertialPeriod fc)
    (fun _ ↦ fc) (fun _ ↦ h) (fun _ ↦ uEq) (fun _ ↦ b)).mp
    (hMG.isTimeAvgMagnetoGeostrophic1D ((m + 2 : ℝ) * inertialPeriod fc)) y
/-- Experimental Runge convergence rate $\log_2 (e_{\mathrm{coarse}} / e_{\mathrm{fine}})$. -/
noncomputable def rungeRate (errCoarse errFine : ℝ) : ℝ := Real.logb 2 (errCoarse / errFine)
/-- Function-level unfolding of `rungeRate`. -/
theorem rungeRate_def : rungeRate = fun eC eF ↦ Real.logb 2 (eC / eF) := by rfl
/-- Pointwise evaluation of `rungeRate`. -/
@[simp, grind =] theorem rungeRate_apply (eC eF : ℝ) : rungeRate eC eF = Real.logb 2 (eC / eF) := by
  rfl
/-- Exact recovery of asymptotic order $p$ by `rungeRate` on power-law error $C h^p$
($C, h > 0$). -/
theorem rungeRate_power_law {C h : ℝ} (hC : 0 < C) (hh : 0 < h) (p : ℝ) :
    rungeRate (C * (2 * h) ^ p) (C * h ^ p) = p := by
  rw [rungeRate_apply, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hh.le]
  have hhp : h ^ p ≠ 0 := (Real.rpow_pos_of_pos hh p).ne'
  have hdiv : C * (2 ^ p * h ^ p) / (C * h ^ p) = (2 : ℝ) ^ p := by field_simp [hC.ne', hhp]
  rw [hdiv, Real.logb, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel_right₀ p (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-! ### Section 4.2.1: Nonconservative Polar MRSW, Radial Magnetic Impossibility, and Vortices -/
/-- Polar material derivative $\partial_t \varphi + u_r \partial_r \varphi +
(u_\theta / r) \partial_\theta \varphi$. -/
noncomputable def matDerivPolar (ur uθ φ : ℝ → ℝ → ℝ → ℝ) (t r θ : ℝ) : ℝ :=
  deriv (φ · r θ) t + ur t r θ * deriv (φ t · θ) r + uθ t r θ / r * deriv (φ t r ·) θ
/-- Function-level unfolding of `matDerivPolar`. -/
theorem matDerivPolar_def (ur uθ φ : ℝ → ℝ → ℝ → ℝ) : matDerivPolar ur uθ φ = fun t r θ ↦
    deriv (φ · r θ) t + ur t r θ * deriv (φ t · θ) r + uθ t r θ / r * deriv (φ t r ·) θ := by rfl
/-- Pointwise evaluation of `matDerivPolar`. -/
@[simp, grind =] theorem matDerivPolar_apply (ur uθ φ : ℝ → ℝ → ℝ → ℝ) (t r θ : ℝ) :
    matDerivPolar ur uθ φ t r θ =
      deriv (φ · r θ) t + ur t r θ * deriv (φ t · θ) r + uθ t r θ / r * deriv (φ t r ·) θ := by rfl
/-- True nonconservative 2-D polar MRSW PDE system on $r > 0$. -/
def IsPolarMRSWSolution (g : ℝ) (f : ℝ → ℝ) (Z : ℝ → ℝ → ℝ)
    (h ur uθ br bθ : ℝ → ℝ → ℝ → ℝ) : Prop := ∀ t r θ : ℝ, 0 < r →
  deriv (h · r θ) t + deriv (fun ρ ↦ h t ρ θ * ur t ρ θ) r +
    1 / r * deriv (fun φ ↦ h t r φ * uθ t r φ) θ + h t r θ * ur t r θ / r = 0 ∧
  matDerivPolar ur uθ ur t r θ - uθ t r θ ^ 2 / r - f (r * Real.sin θ) * uθ t r θ =
    -g * deriv (fun ρ ↦ h t ρ θ + Z ρ θ) r + br t r θ * deriv (br t · θ) r +
      bθ t r θ / r * deriv (br t r ·) θ - bθ t r θ ^ 2 / r ∧
  matDerivPolar ur uθ uθ t r θ + ur t r θ * uθ t r θ / r + f (r * Real.sin θ) * ur t r θ =
    -g * (1 / r) * deriv (fun φ ↦ h t r φ + Z r φ) θ + br t r θ * deriv (bθ t · θ) r +
      bθ t r θ / r * deriv (bθ t r ·) θ + br t r θ * bθ t r θ / r ∧
  matDerivPolar ur uθ br t r θ - br t r θ * deriv (ur t · θ) r -
    bθ t r θ / r * deriv (ur t r ·) θ = 0 ∧
  matDerivPolar ur uθ bθ t r θ - br t r θ * deriv (uθ t · θ) r -
    bθ t r θ / r * deriv (uθ t r ·) θ + 1 / r * (br t r θ * uθ t r θ - bθ t r θ * ur t r θ) = 0 ∧
  deriv (fun ρ ↦ h t ρ θ * br t ρ θ) r + 1 / r * deriv (fun φ ↦ h t r φ * bθ t r φ) θ +
    h t r θ * br t r θ / r = 0
/-- Pointwise characterization of `IsPolarMRSWSolution`. -/
@[simp, grind =] theorem isPolarMRSWSolution_iff (g : ℝ) (f : ℝ → ℝ) (Z : ℝ → ℝ → ℝ)
    (h ur uθ br bθ : ℝ → ℝ → ℝ → ℝ) :
    IsPolarMRSWSolution g f Z h ur uθ br bθ ↔ ∀ t r θ : ℝ, 0 < r →
  deriv (h · r θ) t + deriv (fun ρ ↦ h t ρ θ * ur t ρ θ) r +
    1 / r * deriv (fun φ ↦ h t r φ * uθ t r φ) θ + h t r θ * ur t r θ / r = 0 ∧
  matDerivPolar ur uθ ur t r θ - uθ t r θ ^ 2 / r - f (r * Real.sin θ) * uθ t r θ =
    -g * deriv (fun ρ ↦ h t ρ θ + Z ρ θ) r + br t r θ * deriv (br t · θ) r +
      bθ t r θ / r * deriv (br t r ·) θ - bθ t r θ ^ 2 / r ∧
  matDerivPolar ur uθ uθ t r θ + ur t r θ * uθ t r θ / r + f (r * Real.sin θ) * ur t r θ =
    -g * (1 / r) * deriv (fun φ ↦ h t r φ + Z r φ) θ + br t r θ * deriv (bθ t · θ) r +
      bθ t r θ / r * deriv (bθ t r ·) θ + br t r θ * bθ t r θ / r ∧
  matDerivPolar ur uθ br t r θ - br t r θ * deriv (ur t · θ) r -
    bθ t r θ / r * deriv (ur t r ·) θ = 0 ∧
  matDerivPolar ur uθ bθ t r θ - br t r θ * deriv (uθ t · θ) r -
    bθ t r θ / r * deriv (uθ t r ·) θ + 1 / r * (br t r θ * uθ t r θ - bθ t r θ * ur t r θ) = 0 ∧
  deriv (fun ρ ↦ h t ρ θ * br t ρ θ) r + 1 / r * deriv (fun φ ↦ h t r φ * bθ t r φ) θ +
    h t r θ * br t r θ / r = 0 := by rfl
/-- Literal printed polar MRSW system containing $\frac{1}{r}\partial_\theta (h u_r)$ in mass
conservation and omitting $\frac{1}{r}$ before $b_\theta \partial_\theta$. -/
def IsPrintedPolarMRSW (g : ℝ) (f : ℝ → ℝ) (Z : ℝ → ℝ → ℝ)
    (h ur uθ br bθ : ℝ → ℝ → ℝ → ℝ) : Prop := ∀ t r θ : ℝ, 0 < r →
  deriv (h · r θ) t + deriv (fun ρ ↦ h t ρ θ * ur t ρ θ) r +
    1 / r * deriv (fun φ ↦ h t r φ * ur t r φ) θ + h t r θ * ur t r θ / r = 0 ∧
  matDerivPolar ur uθ ur t r θ - uθ t r θ ^ 2 / r - f (r * Real.sin θ) * uθ t r θ =
    -g * deriv (fun ρ ↦ h t ρ θ + Z ρ θ) r + br t r θ * deriv (br t · θ) r +
      bθ t r θ * deriv (br t r ·) θ - bθ t r θ ^ 2 / r ∧
  matDerivPolar ur uθ uθ t r θ + ur t r θ * uθ t r θ / r + f (r * Real.sin θ) * ur t r θ =
    -g * (1 / r) * deriv (fun φ ↦ h t r φ + Z r φ) θ + br t r θ * deriv (bθ t · θ) r +
      bθ t r θ * deriv (bθ t r ·) θ + br t r θ * bθ t r θ / r ∧
  matDerivPolar ur uθ br t r θ - br t r θ * deriv (ur t · θ) r -
    bθ t r θ * deriv (ur t r ·) θ = 0 ∧
  matDerivPolar ur uθ bθ t r θ - br t r θ * deriv (uθ t · θ) r -
    bθ t r θ * deriv (uθ t r ·) θ + 1 / r * (br t r θ * uθ t r θ - bθ t r θ * ur t r θ) = 0 ∧
  deriv (fun ρ ↦ h t ρ θ * br t ρ θ) r + 1 / r * deriv (fun φ ↦ h t r φ * bθ t r φ) θ +
    h t r θ * br t r θ / r = 0
/-- Pointwise characterization of `IsPrintedPolarMRSW`. -/
@[simp, grind =] theorem isPrintedPolarMRSW_iff (g : ℝ) (f : ℝ → ℝ) (Z : ℝ → ℝ → ℝ)
    (h ur uθ br bθ : ℝ → ℝ → ℝ → ℝ) :
    IsPrintedPolarMRSW g f Z h ur uθ br bθ ↔ ∀ t r θ : ℝ, 0 < r →
  deriv (h · r θ) t + deriv (fun ρ ↦ h t ρ θ * ur t ρ θ) r +
    1 / r * deriv (fun φ ↦ h t r φ * ur t r φ) θ + h t r θ * ur t r θ / r = 0 ∧
  matDerivPolar ur uθ ur t r θ - uθ t r θ ^ 2 / r - f (r * Real.sin θ) * uθ t r θ =
    -g * deriv (fun ρ ↦ h t ρ θ + Z ρ θ) r + br t r θ * deriv (br t · θ) r +
      bθ t r θ * deriv (br t r ·) θ - bθ t r θ ^ 2 / r ∧
  matDerivPolar ur uθ uθ t r θ + ur t r θ * uθ t r θ / r + f (r * Real.sin θ) * ur t r θ =
    -g * (1 / r) * deriv (fun φ ↦ h t r φ + Z r φ) θ + br t r θ * deriv (bθ t · θ) r +
      bθ t r θ * deriv (bθ t r ·) θ + br t r θ * bθ t r θ / r ∧
  matDerivPolar ur uθ br t r θ - br t r θ * deriv (ur t · θ) r -
    bθ t r θ * deriv (ur t r ·) θ = 0 ∧
  matDerivPolar ur uθ bθ t r θ - br t r θ * deriv (uθ t · θ) r -
    bθ t r θ * deriv (uθ t r ·) θ + 1 / r * (br t r θ * uθ t r θ - bθ t r θ * ur t r θ) = 0 ∧
  deriv (fun ρ ↦ h t ρ θ * br t ρ θ) r + 1 / r * deriv (fun φ ↦ h t r φ * bθ t r φ) θ +
    h t r θ * br t r θ / r = 0 := by rfl
/-- Equivalence of `IsPolarMRSWSolution` and `IsPrintedPolarMRSW` on axisymmetric fields. -/
theorem isPolarMRSWSolution_axisymmetric_iff_printed (g : ℝ) (f : ℝ → ℝ) (Z : ℝ → ℝ)
    (h ur uθ br bθ : ℝ → ℝ → ℝ) :
    IsPolarMRSWSolution g f (fun r _ ↦ Z r) (fun t r _ ↦ h t r) (fun t r _ ↦ ur t r)
        (fun t r _ ↦ uθ t r) (fun t r _ ↦ br t r) (fun t r _ ↦ bθ t r) ↔
      IsPrintedPolarMRSW g f (fun r _ ↦ Z r) (fun t r _ ↦ h t r) (fun t r _ ↦ ur t r)
        (fun t r _ ↦ uθ t r) (fun t r _ ↦ br t r) (fun t r _ ↦ bθ t r) := by
  simp [isPolarMRSWSolution_iff, isPrintedPolarMRSW_iff]
/-- Uniform steady zonal flow ($h \equiv 1$, $u \equiv 1$) satisfies `IsMRSW2DConsSolution` and
`IsPolarMRSWSolution` on $r > 0$, while refuting `IsPrintedPolarMRSW` at $(r, \theta) = (1, 0)$. -/
theorem printedPolarMRSW_uniform_flow_false :
    IsMRSW2DConsSolution 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0 0 0 ∧
    IsPolarMRSWSolution 1 (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ 1)
      (fun _ _ θ ↦ Real.cos θ) (fun _ _ θ ↦ -Real.sin θ) 0 0 ∧
    ¬ IsPrintedPolarMRSW 1 (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ 1)
      (fun _ _ θ ↦ Real.cos θ) (fun _ _ θ ↦ -Real.sin θ) 0 0 := by
  have hd_neg_sin : ∀ θ : ℝ, deriv (fun φ ↦ -Real.sin φ) θ = -Real.cos θ := fun θ ↦
    (Real.hasDerivAt_sin θ).fun_neg.deriv
  refine ⟨by simp [isMRSW2DConsSolution_iff], ?_, ?_⟩
  · rw [isPolarMRSWSolution_iff]; intro _ r θ hr
    simp only [matDerivPolar_apply, Pi.zero_apply, mul_zero, one_mul, add_zero, sub_zero,
      zero_div, zero_pow (by decide : 2 ≠ 0), deriv_const, Real.deriv_cos, hd_neg_sin]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try field_simp [hr.ne']) <;> (try ring); trivial
  · rw [isPrintedPolarMRSW_iff]; intro hPr
    have hmass := (hPr 0 1 0 zero_lt_one).1
    simp only [one_mul, deriv_const, Real.deriv_cos, Real.sin_zero, Real.cos_zero] at hmass
    norm_num at hmass
/-- Uniform rest-state magnetic field ($h \equiv 1$, $a \equiv 1$) satisfies `IsMRSW2DConsSolution`
and `IsPolarMRSWSolution`, while refuting `IsPrintedPolarMRSW` at $(r, \theta) = (2, \pi / 4)$. -/
theorem printedPolarMRSW_uniform_mag_false :
    IsMRSW2DConsSolution 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 1) 0 0 (fun _ _ ↦ 1) 0 ∧
    IsPolarMRSWSolution 1 (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ 1) 0 0
      (fun _ _ θ ↦ Real.cos θ) (fun _ _ θ ↦ -Real.sin θ) ∧
    ¬ IsPrintedPolarMRSW 1 (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ 1) 0 0
      (fun _ _ θ ↦ Real.cos θ) (fun _ _ θ ↦ -Real.sin θ) := by
  have hd_neg_sin : ∀ θ : ℝ, deriv (fun φ ↦ -Real.sin φ) θ = -Real.cos θ := fun θ ↦
    (Real.hasDerivAt_sin θ).fun_neg.deriv
  refine ⟨by simp [isMRSW2DConsSolution_iff], ?_, ?_⟩
  · rw [isPolarMRSWSolution_iff]; intro _ r θ hr
    simp only [matDerivPolar_apply, Pi.zero_apply, mul_zero, one_mul, add_zero, sub_zero,
      zero_div, zero_pow (by decide : 2 ≠ 0), deriv_const, Real.deriv_cos, hd_neg_sin]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try field_simp [hr.ne']) <;> (try ring); trivial
  · rw [isPrintedPolarMRSW_iff]; intro hPr
    have hrmom := (hPr 0 2 (Real.pi / 4) (by norm_num)).2.1
    simp only [matDerivPolar_apply, Pi.zero_apply, mul_zero, add_zero, sub_zero, zero_div,
      zero_pow (by decide : 2 ≠ 0), deriv_const, Real.deriv_cos, Real.sin_pi_div_four] at hrmom
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hbad : (0 : ℝ) = 1 / 4 := by linear_combination hrmom + (1 / 8 : ℝ) * hsq
    norm_num at hbad
/-- Impossibility of a nonzero purely radial magnetic field ($b_\theta = 0$) satisfying polar
divergence-free condition on $(0, \infty)$ with $\lim_{\rho \to 0^+} \rho h b_r = 0$ and
$h \neq 0$. -/
theorem eq_zero_of_polar_divFree_radial {h br : ℝ → ℝ → ℝ} {θ : ℝ}
    (hd : DifferentiableOn ℝ (fun ρ ↦ h ρ θ * br ρ θ) (Set.Ioi 0))
    (hdiv : ∀ r : ℝ, 0 < r → deriv (fun ρ ↦ h ρ θ * br ρ θ) r + h r θ * br r θ / r = 0)
    (hlim : Filter.Tendsto (fun ρ ↦ ρ * (h ρ θ * br ρ θ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    {r : ℝ} (hr : 0 < r) (hh : h r θ ≠ 0) : br r θ = 0 := by
  let Φ : ℝ → ℝ := fun ρ ↦ h ρ θ * br ρ θ
  have hderiv (ρ : ℝ) (hρ : 0 < ρ) : HasDerivAt (fun s ↦ s * Φ s) 0 ρ := by
    have hΦ := (hd.differentiableAt (isOpen_Ioi.mem_nhds hρ)).hasDerivAt
    have eq := hdiv ρ hρ; change deriv Φ ρ + Φ ρ / ρ = 0 at eq
    refine ((hasDerivAt_id ρ).fun_mul hΦ).congr_deriv ?_
    simp only [id_eq, one_mul]; field_simp [hρ.ne'] at eq; linear_combination eq
  have hconst : ∀ s ∈ Set.Ioo 0 r, s * Φ s = r * Φ r := fun s hs ↦ by
    have hsub : Set.Icc s r ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le hs.1 hx.1
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (fun ρ ↦ ρ * Φ ρ) (fun _ ↦ 0) hs.2
      (continuousOn_id.mul (hd.continuousOn.mono hsub)) fun ρ hρ ↦ hderiv ρ (lt_trans hs.1 hρ.1)
    rw [eq_comm, div_eq_iff (sub_ne_zero.mpr hs.2.ne')] at hc; linarith
  have hev : (fun ρ ↦ ρ * Φ ρ) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ r * Φ r :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hr) hconst
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
  have hr0 : r * Φ r = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hr0).resolve_left hr.ne')).resolve_left hh
/-- Nonsingular corollary of `eq_zero_of_polar_divFree_radial` when $h b_r$ is right-continuous at
$\rho = 0$. -/
theorem eq_zero_of_polar_divFree_radial_of_continuousWithinAt {h br : ℝ → ℝ → ℝ} {θ : ℝ}
    (hd : DifferentiableOn ℝ (fun ρ ↦ h ρ θ * br ρ θ) (Set.Ioi 0))
    (hdiv : ∀ r : ℝ, 0 < r → deriv (fun ρ ↦ h ρ θ * br ρ θ) r + h r θ * br r θ / r = 0)
    (hcont0 : ContinuousWithinAt (fun ρ ↦ h ρ θ * br ρ θ) (Set.Ioi 0) 0)
    {r : ℝ} (hr : 0 < r) (hh : h r θ ≠ 0) : br r θ = 0 := by
  have hlim : Filter.Tendsto (fun ρ ↦ ρ * (h ρ θ * br ρ θ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * (h 0 θ * br 0 θ))) :=
    ((continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := 0)).mul hcont0).tendsto
  rw [zero_mul] at hlim; exact eq_zero_of_polar_divFree_radial hd hdiv hlim hr hh
/-- Axisymmetric magneto-cyclo-geostrophic vortex balance on $r > 0$:
$v_\theta(r)^2 / r + f_c v_\theta(r) = g \partial_r(h(r) + Z(r)) + b_\theta(r)^2 / r$. -/
def IsMagnetoCycloGeostrophic (fc g : ℝ) (h Z vθ bθ : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → vθ r ^ 2 / r + fc * vθ r = g * deriv (fun ρ ↦ h ρ + Z ρ) r + bθ r ^ 2 / r
/-- Pointwise characterization of `IsMagnetoCycloGeostrophic`. -/
@[simp, grind =] theorem isMagnetoCycloGeostrophic_iff (fc g : ℝ) (h Z vθ bθ : ℝ → ℝ) :
    IsMagnetoCycloGeostrophic fc g h Z vθ bθ ↔ ∀ r : ℝ, 0 < r →
      vθ r ^ 2 / r + fc * vθ r = g * deriv (fun ρ ↦ h ρ + Z ρ) r + bθ r ^ 2 / r := by rfl
/-- On the $f$-plane ($f \equiv f_c$), a stationary axisymmetric state with $u_r = b_r = 0$
satisfies `IsPolarMRSWSolution` on $r > 0$ if and only if `IsMagnetoCycloGeostrophic` holds. -/
theorem axisymmetric_isPolarMRSWSolution_iff_isMagnetoCycloGeostrophic (fc g : ℝ)
    (h Z vθ bθ : ℝ → ℝ) :
    IsPolarMRSWSolution g (fun _ ↦ fc) (fun r _ ↦ Z r) (fun _ r _ ↦ h r) 0
        (fun _ r _ ↦ vθ r) 0 (fun _ r _ ↦ bθ r) ↔
      IsMagnetoCycloGeostrophic fc g h Z vθ bθ := by
  rw [isPolarMRSWSolution_iff, isMagnetoCycloGeostrophic_iff]; constructor
  · intro hPol r hr
    have hrmom := (hPol 0 r 0 hr).2.1
    simp only [matDerivPolar_apply, Pi.zero_apply, mul_zero, add_zero, deriv_const] at hrmom
    linarith
  · intro hMCG _ r _ hr
    have hrmom := hMCG r hr
    refine ⟨by simp, ?_, by simp, by simp, by simp, by simp⟩
    simp only [matDerivPolar_apply, Pi.zero_apply, mul_zero, add_zero, deriv_const]; linarith
/-- Beta-plane destruction of non-trivial axisymmetric magneto-cyclo-geostrophic vortices when
$\beta \neq 0$ at $r > 0$. -/
theorem betaPlane_destroys_axisymmetric_magnetoCycloGeostrophic {fc β g r : ℝ} (hβ : β ≠ 0)
    (hr : 0 < r) {h Z vθ bθ : ℝ → ℝ}
    (hbal : ∀ θ : ℝ, vθ r ^ 2 / r + coriolisBetaPlane fc β (r * Real.sin θ) * vθ r =
      g * deriv (fun ρ ↦ h ρ + Z ρ) r + bθ r ^ 2 / r) : vθ r = 0 := by
  have h0 := hbal 0; have hpi := hbal (Real.pi / 2)
  simp only [coriolisBetaPlane_apply, Real.sin_zero, Real.sin_pi_div_two, mul_zero, mul_one,
    add_zero] at h0 hpi
  have hprod : β * (r * vθ r) = 0 := by linear_combination hpi - h0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hβ)).resolve_left hr.ne'

/-! ### Section 4.1 & 4.2: Analytical Properties of Numerical Examples 1–8 -/
/-- Exact equilibrium velocity and magnetic profiles and cubic depth-equation coefficient
$((h v)^2 - (h b)^2) / 2 = -35 / 8$ for $f \equiv 1$ and $f(y) = y / 10$. -/
theorem example1_and_example2_steady_profiles :
    ((1 / 2 : ℝ) ^ 2 - 3 ^ 2) / 2 = -35 / 8 ∧
    (∀ y : ℝ, equilProfileU1D (1 / 2) 3 1 0 (3 / 10) y = -1 / 35 * y + 3 / 10) ∧
    (∀ y : ℝ, equilProfileA1D (1 / 2) 3 1 0 2 y = -6 / 35 * y + 2) ∧
    (∀ y : ℝ, equilProfileU1D (1 / 2) 3 0 (1 / 10) (3 / 10) y = -1 / 700 * y ^ 2 + 3 / 10) ∧
    (∀ y : ℝ, equilProfileA1D (1 / 2) 3 0 (1 / 10) 2 y = -3 / 350 * y ^ 2 + 2) := by
  refine ⟨by norm_num, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩ <;>
    simp only [equilProfileU1D_apply, equilProfileA1D_apply] <;> ring
/-- Sub-unity ($\mathrm{Ro} = \mathrm{Ro}_m = 1 / 10 < 1$) versus super-unity
($\mathrm{Ro} = \mathrm{Ro}_m = 11 / 10 > 1$) Rossby and magnetic Rossby regimes. -/
theorem example3_and_example4_rossby_regimes :
    rossbyNumber (1 / 10) 1 1 = 1 / 10 ∧ rossbyNumber (1 / 10) 1 1 < 1 ∧
    magneticRossbyNumber (1 / 10) 1 1 = 1 / 10 ∧ magneticRossbyNumber (1 / 10) 1 1 < 1 ∧
    rossbyNumber (11 / 10) 1 1 = 11 / 10 ∧ 1 < rossbyNumber (11 / 10) 1 1 ∧
    magneticRossbyNumber (11 / 10) 1 1 = 11 / 10 ∧ 1 < magneticRossbyNumber (11 / 10) 1 1 := by
  simp only [rossbyNumber_apply, magneticRossbyNumber_apply]; norm_num
/-- Closed-form analytical steady fluid depth
$6 - \frac{1}{2} e^{-y^2} - \frac{1}{80}(y^2 - \widehat{y}^2)$ for the quasi-1-D moving-water
equilibrium with $u \equiv 1 / 4$, $v = b = 0$, $a \equiv 3$, $f(y) = y / 10$, $E^y \equiv 6$. -/
noncomputable def example5Depth (yHat : ℝ) (p : ℝ × ℝ) : ℝ :=
  6 - 1 / 2 * Real.exp (-p.2 ^ 2) - 1 / 80 * (p.2 ^ 2 - yHat ^ 2)
/-- Function-level unfolding of `example5Depth`. -/
theorem example5Depth_def (yHat : ℝ) : example5Depth yHat = fun p ↦
    6 - 1 / 2 * Real.exp (-p.2 ^ 2) - 1 / 80 * (p.2 ^ 2 - yHat ^ 2) := by rfl
/-- Pointwise evaluation of `example5Depth`. -/
@[simp, grind =] theorem example5Depth_apply (yHat : ℝ) (p : ℝ × ℝ) : example5Depth yHat p =
    6 - 1 / 2 * Real.exp (-p.2 ^ 2) - 1 / 80 * (p.2 ^ 2 - yHat ^ 2) := by rfl
/-- Equilibrium energy $E^y \equiv 6$, positivity on $y \in [-10, 10]$ at $\widehat{y} = -10$,
`IsQuasi1DSteadyX` membership, and exact `IsMRSW2DConsSolution` satisfaction for `example5Depth`. -/
theorem example5Depth_steady_properties (xHat yHat : ℝ) :
    (∀ p : ℝ × ℝ, contEquilEnergy2DY 1 yHat (coriolisBetaPlane 0 (1 / 10))
      (fun q ↦ 1 / 2 * Real.exp (-q.2 ^ 2)) (example5Depth yHat) (fun _ ↦ 1 / 4) 0 0 p = 6) ∧
    (∀ p : ℝ × ℝ, p.2 ∈ Set.Icc (-10 : ℝ) 10 → 0 < example5Depth (-10) p) ∧
    IsQuasi1DSteadyX 1 xHat yHat (coriolisBetaPlane 0 (1 / 10))
      (fun q ↦ 1 / 2 * Real.exp (-q.2 ^ 2)) (example5Depth yHat)
      (fun _ ↦ 1 / 4) 0 (fun _ ↦ 3) 0 ∧
    IsMRSW2DConsSolution 1 (coriolisBetaPlane 0 (1 / 10))
      (fun q ↦ 1 / 2 * Real.exp (-q.2 ^ 2)) (fun _ ↦ example5Depth yHat)
      (fun _ _ ↦ 1 / 4) 0 (fun _ _ ↦ 3) 0 := by
  let f5 := coriolisBetaPlane 0 (1 / 10)
  let Z5 : ℝ × ℝ → ℝ := fun q ↦ 1 / 2 * Real.exp (-q.2 ^ 2)
  have hEy (p : ℝ × ℝ) : contEquilEnergy2DY 1 yHat f5 Z5 (example5Depth yHat)
      (fun _ ↦ 1 / 4) 0 0 p = 6 := by
    have hint : ∫ η in yHat..p.2, f5 η * (1 / 4 : ℝ) = 1 / 80 * p.2 ^ 2 - 1 / 80 * yHat ^ 2 := by
      simp only [f5, coriolisBetaPlane_apply]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun η ↦ 1 / 80 * η ^ 2)
        (fun η _ ↦ ?_) ((by fun_prop : Continuous fun η : ℝ ↦
          (0 + 1 / 10 * η) * (1 / 4)).intervalIntegrable _ _)
      exact ((hasDerivAt_sq_local (hasDerivAt_id η)).const_mul ((1 : ℝ) / 80)).congr_deriv
        (by simp; ring)
    simp only [contEquilEnergy2DY_apply, example5Depth_apply, Pi.zero_apply, hint, Z5]; ring
  refine ⟨hEy, fun p hp ↦ ?_, ?_, ?_⟩
  · rw [example5Depth_apply]
    have hsq : p.2 ^ 2 ≤ 100 := by nlinarith [hp.1, hp.2]
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -p.2 ^ 2 ≤ 0)]
  · rw [isQuasi1DSteadyX_iff]
    refine ⟨fun _ _ ↦ by simp, fun _ ↦ rfl, fun _ _ ↦ by simp, fun _ ↦ rfl, ?_, fun x y ↦ ?_⟩
    · intro x y
      have hEx_const : (fun ξ ↦ contEquilEnergy2DX 1 xHat f5 Z5 (example5Depth yHat)
          (fun _ ↦ 1 / 4) 0 (fun _ ↦ 3) (ξ, y)) =
          fun _ ↦ (1 / 4 : ℝ) ^ 2 / 2 + 1 * (example5Depth yHat (0, y) + Z5 (0, y)) - 3 ^ 2 / 2 :=
        funext fun ξ ↦ by simp [contEquilEnergy2DX_apply, Z5]
      rw [hEx_const, deriv_const]
    · rw [show (fun η ↦ contEquilEnergy2DY 1 yHat f5 Z5 (example5Depth yHat)
          (fun _ ↦ 1 / 4) 0 0 (x, η)) = fun _ ↦ 6 from funext fun η ↦ hEy (x, η), deriv_const]
  · rw [isMRSW2DConsSolution_iff]; intro _ x y
    have hdZ := (hasDerivAt_exp_neg_sq y).const_mul ((1 : ℝ) / 2)
    have hq := ((hasDerivAt_sq_local (hasDerivAt_id y)).sub_const
      (yHat ^ 2)).const_mul ((1 : ℝ) / 80)
    have hdh := ((hasDerivAt_const y (6 : ℝ)).fun_sub hdZ).fun_sub hq
    have hmom := (hasDerivAt_sq_local hdh).const_mul ((1 : ℝ) / 2)
    refine ⟨by simp, by simp, ?_, by simp, by simp, by simp⟩
    simp only [Pi.zero_apply, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero,
      coriolisBetaPlane_apply, deriv_const]
    rw [show (fun η ↦ (1 : ℝ) / 2 * example5Depth yHat (x, η) ^ 2) =
      fun η ↦ (1 : ℝ) / 2 * (6 - (1 : ℝ) / 2 * Real.exp (-η ^ 2) -
        (1 : ℝ) / 80 * (id η ^ 2 - yHat ^ 2)) ^ 2 by ext η; simp, hmom.deriv, hdZ.deriv]
    simp only [id_eq, example5Depth_apply]; ring
/-- Divergence-free circular magnetic anomaly $a(x, y) = 2 y e^{-(x^2 + y^2)}$,
$b(x, y) = -2 x e^{-(x^2 + y^2)}$ with unit depth $h \equiv 1$ and $x a + y b = 0$. -/
theorem example6_circular_anomaly_divFree (x y : ℝ) :
    let a : ℝ × ℝ → ℝ := fun p ↦ 2 * p.2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))
    let b : ℝ × ℝ → ℝ := fun p ↦ -2 * p.1 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))
    x * a (x, y) + y * b (x, y) = 0 ∧
      deriv (fun ξ ↦ 1 * a (ξ, y)) x + deriv (fun η ↦ 1 * b (x, η)) y = 0 := by
  intro a b
  have hda := ((((hasDerivAt_sq_local (hasDerivAt_id x)).add_const (y ^ 2)).fun_neg).exp).const_mul
    (2 * y)
  have hdb := ((((hasDerivAt_sq_local (hasDerivAt_id y)).const_add (x ^ 2)).fun_neg).exp).const_mul
    (-2 * x)
  refine ⟨by dsimp [a, b]; ring, ?_⟩
  rw [show (fun ξ ↦ 1 * a (ξ, y)) = fun ξ ↦ (2 * y) * Real.exp (-(id ξ ^ 2 + y ^ 2)) by
      ext ξ; simp [a],
    show (fun η ↦ 1 * b (x, η)) = fun η ↦ (-2 * x) * Real.exp (-(x ^ 2 + id η ^ 2)) by
      ext η; simp [b], hda.deriv, hdb.deriv]
  simp only [id_eq]; ring
/-- Gaussian axisymmetric topography $Z(r) = \frac{1}{20} e^{-r^2}$. -/
noncomputable def example7Topography (r : ℝ) : ℝ := 1 / 20 * Real.exp (-r ^ 2)
/-- Function-level unfolding of `example7Topography`. -/
theorem example7Topography_def : example7Topography = fun r ↦ 1 / 20 * Real.exp (-r ^ 2) := by rfl
/-- Pointwise evaluation of `example7Topography`. -/
@[simp, grind =] theorem example7Topography_apply (r : ℝ) :
    example7Topography r = 1 / 20 * Real.exp (-r ^ 2) := by rfl
/-- Smooth real azimuthal velocity profile $V(r) = r (-1 + \sqrt{1 - \frac{1}{10} e^{-r^2}})$
solving the cyclo-geostrophic quadratic balance on $r > 0$. -/
noncomputable def example7VortexVel (r : ℝ) : ℝ :=
  r * (-1 + Real.sqrt (1 - 1 / 10 * Real.exp (-r ^ 2)))
/-- Function-level unfolding of `example7VortexVel`. -/
theorem example7VortexVel_def : example7VortexVel = fun r ↦
    r * (-1 + Real.sqrt (1 - 1 / 10 * Real.exp (-r ^ 2))) := by rfl
/-- Pointwise evaluation of `example7VortexVel`. -/
@[simp, grind =] theorem example7VortexVel_apply (r : ℝ) :
    example7VortexVel r = r * (-1 + Real.sqrt (1 - 1 / 10 * Real.exp (-r ^ 2))) := by rfl
/-- Strict positivity of the cyclo-geostrophic discriminant $4 - \frac{2}{5} e^{-r^2} > 0$, global
$C^\infty$ smoothness of `example7VortexVel`, and `IsMagnetoCycloGeostrophic` balance on $r > 0$. -/
theorem example7Vortex_discriminant_and_balance :
    (∀ r : ℝ, 0 < r →
      (2 : ℝ) ^ 2 + 4 * 1 * deriv (fun ρ ↦ 1 + example7Topography ρ) r / r =
        4 - 2 / 5 * Real.exp (-r ^ 2) ∧
      0 < (2 : ℝ) ^ 2 + 4 * 1 * deriv (fun ρ ↦ 1 + example7Topography ρ) r / r) ∧
    ContDiff ℝ ∞ example7VortexVel ∧
    IsMagnetoCycloGeostrophic 2 1 (fun _ ↦ 1) example7Topography example7VortexVel 0 := by
  have hdZ (r : ℝ) : deriv (fun ρ ↦ 1 + example7Topography ρ) r =
      -1 / 10 * r * Real.exp (-r ^ 2) := by
    simp only [example7Topography_apply]
    rw [(((hasDerivAt_exp_neg_sq r).const_mul ((1 : ℝ) / 20)).const_add 1).deriv]; ring
  have hrad_pos (r : ℝ) : 0 < 1 - 1 / 10 * Real.exp (-r ^ 2) := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -r ^ 2 ≤ 0)]
  refine ⟨fun r hr ↦ ?_, ?_, ?_⟩
  · rw [hdZ r]
    have hdisc : (2 : ℝ) ^ 2 + 4 * 1 * (-1 / 10 * r * Real.exp (-r ^ 2)) / r =
        4 - 2 / 5 * Real.exp (-r ^ 2) := by field_simp [hr.ne']; ring
    rw [hdisc]; exact ⟨rfl, by linarith [hrad_pos r]⟩
  · rw [example7VortexVel_def]
    refine contDiff_id.mul (contDiff_const.add (ContDiff.sqrt ?_ fun r ↦ (hrad_pos r).ne'))
    exact contDiff_const.sub (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.pow 2).neg))
  · rw [isMagnetoCycloGeostrophic_iff]; intro r hr; rw [hdZ r]
    simp only [example7VortexVel_apply, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), zero_div,
      add_zero, one_mul]
    have hsq := Real.sq_sqrt (hrad_pos r).le
    generalize Real.sqrt (1 - 1 / 10 * Real.exp (-r ^ 2)) = S at hsq ⊢
    field_simp [hr.ne']; linear_combination 10 * hsq
/-- Gaussian hump $h(x, y) = 1 + e^{-(x^2 + y^2)} > 1$ with $a(x, y) = 1 / h(x, y)$ and $b \equiv 0$
satisfies $(h a)_x + (h b)_y = 0$ on $\mathbb{R}^2$. -/
theorem example8_const_magFlux_divFree (x y : ℝ) :
    let h : ℝ × ℝ → ℝ := fun p ↦ 1 + Real.exp (-(p.1 ^ 2 + p.2 ^ 2))
    let a : ℝ × ℝ → ℝ := fun p ↦ 1 / h p
    1 < h (x, y) ∧
      deriv (fun ξ ↦ h (ξ, y) * a (ξ, y)) x + deriv (fun η ↦ h (x, η) * (0 : ℝ)) y = 0 := by
  intro h a
  have hh_pos : ∀ p : ℝ × ℝ, 1 < h p := fun p ↦ by
    dsimp [h]; linarith [Real.exp_pos (-(p.1 ^ 2 + p.2 ^ 2))]
  have hha : (fun ξ ↦ h (ξ, y) * a (ξ, y)) = fun _ ↦ 1 := by
    ext ξ; have hne : h (ξ, y) ≠ 0 := by linarith [hh_pos (ξ, y)]
    dsimp [a]; field_simp [hne]
  exact ⟨hh_pos (x, y), by simp [hha]⟩

end Papers.arxiv_2312_02881
