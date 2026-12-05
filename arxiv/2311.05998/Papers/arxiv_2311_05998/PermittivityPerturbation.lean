module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Alexopoulos, Bryn Davies,
   "Topologically protected modes in dispersive materials: the case of undamped systems",
   arXiv:2311.05998, https://arxiv.org/abs/2311.05998. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2311_05998.Defs
public import Papers.arxiv_2311_05998.TransferAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Permittivity Perturbations, Impedance Monotonicity, and Mode Convergence

This module formalizes Section 6.1.1, Theorem 6.1, Lemma 6.2, and Appendix A.2
(`\label{app:monotonicity}`, subsection 2) of Alexopoulos and Davies (`arXiv:2311.05998`):

1. **Symmetry preservation & reciprocal derivative limits**: preservation of unit-cell mirror
symmetry
   (`perturbedPermittivity_isSymmetricCellFn`), derivative and `δ → 0` limit of `1 / (ε + δ f)`
   (`hasDerivAt_inv_perturbedPermittivity`, `tendsto_deriv_inv_perturbedPermittivity`).
2. **Frequency decrease of perturbed impedances (`\label{thm:pertZ:decrease}`, Appendix A.2)**:
   perturbed Wronskian identities (`perturbedWronskian`, `hasDerivAt_perturbedWronskian`,
   `hasDerivAt_perturbedImpedancePlus_eq_integral`,
   `hasDerivAt_perturbedImpedanceMinus_eq_integral`), finite-`δ` negative derivatives and
   end-to-end strict anti-monotonicity from the perturbed Helmholtz PDE
   (`hasDerivAt_perturbedImpedancePlus_neg`, `hasDerivAt_perturbedImpedanceMinus_neg`,
   `strictAntiOn_perturbedImpedancePlus`, `strictAntiOn_perturbedImpedanceMinus`,
   `perturbedImpedancePlus_strictAntiOn_of_helmholtz`,
   `perturbedImpedanceMinus_strictAntiOn_of_helmholtz`), and strictly negative `δ → 0⁺` asymptotic
   derivative limits (`tendsto_deriv_perturbedImpedancePlus_lt_zero`,
   `tendsto_deriv_perturbedImpedanceMinus_lt_zero`,
   `tendsto_deriv_perturbedImpedancePlus_lt_zero_of_helmholtz`,
   `tendsto_deriv_perturbedImpedanceMinus_lt_zero_of_helmholtz`).
3. **Convergence of permittivity-perturbed interface modes**:
   root convergence (`tendsto_root_of_strictAntiOn_zero`), forward/backward transfer-matrix
   state propagation (`tendsto_propagateForward`, `tendsto_propagateBackward`), eigenfrequency and
   cell-boundary mode convergence (`tendsto_perm_perturbed_mode`), and spatial interior segment
   convergence (`tendsto_perm_perturbed_flux_state`, `tendsto_perm_perturbed_mode_in_segment`).
4. **Non-vacuity witnesses**: explicit dispersive real-analytic witnesses inhabiting
   `perturbedImpedancePlus_strictAntiOn_of_helmholtz` and `tendsto_perm_perturbed_mode`.

## Main definitions

* `Papers.arxiv_2311_05998.perturbedWronskian`

## Main results

* `Papers.arxiv_2311_05998.perturbedPermittivity_isSymmetricCellFn`
* `Papers.arxiv_2311_05998.hasDerivAt_inv_perturbedPermittivity`
* `Papers.arxiv_2311_05998.tendsto_deriv_inv_perturbedPermittivity`
* `Papers.arxiv_2311_05998.hasDerivAt_perturbedWronskian`
* `Papers.arxiv_2311_05998.hasDerivAt_perturbedImpedancePlus_neg`
* `Papers.arxiv_2311_05998.hasDerivAt_perturbedImpedanceMinus_neg`
* `Papers.arxiv_2311_05998.strictAntiOn_perturbedImpedancePlus`
* `Papers.arxiv_2311_05998.strictAntiOn_perturbedImpedanceMinus`
* `Papers.arxiv_2311_05998.perturbedImpedancePlus_strictAntiOn_of_helmholtz`
* `Papers.arxiv_2311_05998.perturbedImpedanceMinus_strictAntiOn_of_helmholtz`
* `Papers.arxiv_2311_05998.tendsto_deriv_perturbedImpedancePlus_lt_zero`
* `Papers.arxiv_2311_05998.tendsto_deriv_perturbedImpedanceMinus_lt_zero`
* `Papers.arxiv_2311_05998.tendsto_deriv_perturbedImpedancePlus_lt_zero_of_helmholtz`
* `Papers.arxiv_2311_05998.tendsto_deriv_perturbedImpedanceMinus_lt_zero_of_helmholtz`
* `Papers.arxiv_2311_05998.tendsto_root_of_strictAntiOn_zero`
* `Papers.arxiv_2311_05998.tendsto_propagateForward`
* `Papers.arxiv_2311_05998.tendsto_propagateBackward`
* `Papers.arxiv_2311_05998.tendsto_perm_perturbed_mode`
* `Papers.arxiv_2311_05998.tendsto_perm_perturbed_flux_state`
* `Papers.arxiv_2311_05998.tendsto_perm_perturbed_mode_in_segment`
* `Papers.arxiv_2311_05998.nonvacuity_perturbedImpedancePlus_strictAntiOn_of_helmholtz`
* `Papers.arxiv_2311_05998.nonvacuity_tendsto_perm_perturbed_mode`

## References

- `main.tex`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_05998

/-! ### Section 6.1.1: Permittivity Perturbations and Derivative Bounds -/

/-- Permittivity perturbations `ε̃(x, ω) = ε(x, ω) + δ f(x, ω)` preserve mirror symmetry
across the unit cell whenever `ε(·, ω)` and `f(·, ω)` are mirror-symmetric. -/
theorem perturbedPermittivity_isSymmetricCellFn {ε f : ℝ → ℝ → ℝ} (δ ω : ℝ)
    (hε : IsSymmetricCellFn (fun x ↦ ε x ω)) (hf : IsSymmetricCellFn (fun x ↦ f x ω)) :
    IsSymmetricCellFn (fun x ↦ perturbedPermittivity ε f δ x ω) := by
  rw [isSymmetricCellFn_iff] at hε hf ⊢
  intro x
  simp [perturbedPermittivity_apply, hε x, hf x]

/-- Frequency derivative of the reciprocal perturbed permittivity `Ẽ(x, ω) = 1 / ε̃(x, ω)`:
`∂_ω (1 / (ε + δ f)) = -(∂_ω ε + δ ∂_ω f) / (ε + δ f)^2`. -/
theorem hasDerivAt_inv_perturbedPermittivity {ε f : ℝ → ℝ → ℝ} {δ x ω dε df : ℝ}
    (hε : HasDerivAt (ε x) dε ω) (hf : HasDerivAt (f x) df ω)
    (hne : perturbedPermittivity ε f δ x ω ≠ 0) :
    HasDerivAt (fun w ↦ 1 / perturbedPermittivity ε f δ x w)
      (-(dε + δ * df) / perturbedPermittivity ε f δ x ω ^ 2) ω := by
  have hsum : HasDerivAt (fun w ↦ perturbedPermittivity ε f δ x w) (dε + δ * df) ω := by
    simp_rw [perturbedPermittivity_apply]
    exact hε.fun_add (hf.const_mul δ)
  simp_rw [one_div]
  exact hsum.fun_inv hne

/-- As `δ → 0`, the frequency derivative `∂_ω (1 / (ε + δ f))` converges to
`-∂_ω ε / ε^2 ≤ 0` whenever `ε(x, ω) ≠ 0` and `∂_ω ε(x, ω) ≥ 0`. -/
theorem tendsto_deriv_inv_perturbedPermittivity {ε f : ℝ → ℝ → ℝ} {x ω dε df : ℝ}
    (hε_ne : ε x ω ≠ 0) (hdε : 0 ≤ dε) :
    Tendsto (fun δ ↦ -(dε + δ * df) / perturbedPermittivity ε f δ x ω ^ 2)
      (𝓝 0) (𝓝 (-dε / ε x ω ^ 2)) ∧ -dε / ε x ω ^ 2 ≤ 0 := by
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdε) (sq_nonneg _)⟩
  have hnum : Tendsto (fun δ : ℝ ↦ -(dε + δ * df)) (𝓝 0) (𝓝 (-dε)) := by
    have hcont : Continuous (fun δ : ℝ ↦ -(dε + δ * df)) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hden : Tendsto (fun δ ↦ perturbedPermittivity ε f δ x ω ^ 2) (𝓝 0) (𝓝 (ε x ω ^ 2)) := by
    have hcont : Continuous (fun δ ↦ (ε x ω + δ * f x ω) ^ 2) := by fun_prop
    simpa [perturbedPermittivity_apply] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  exact hnum.div hden (pow_ne_zero 2 hε_ne)

/-! ### Perturbed Wronskian and Impedance Monotonicity -/

/-- Perturbed dispersive Wronskian:
`𝒲̃(x) := Ẽ(x) u'(x) ϕ(x) - u(x) ((∂_ω Ẽ)(x) u'(x) + Ẽ(x) ϕ'(x))`. -/
def perturbedWronskian (E_tilde dE_tilde u u' ϕ ϕ' : ℝ → ℝ) (x : ℝ) : ℝ :=
  E_tilde x * u' x * ϕ x - u x * (dE_tilde x * u' x + E_tilde x * ϕ' x)

/-- Definitional unfolding of `perturbedWronskian`. -/
theorem perturbedWronskian_def (E_tilde dE_tilde u u' ϕ ϕ' : ℝ → ℝ) :
    perturbedWronskian E_tilde dE_tilde u u' ϕ ϕ' =
      fun x ↦ E_tilde x * u' x * ϕ x - u x * (dE_tilde x * u' x + E_tilde x * ϕ' x) := by
  ext x; unfold perturbedWronskian; rfl

/-- Pointwise evaluation of `perturbedWronskian`. -/
@[simp, grind =]
theorem perturbedWronskian_apply (E_tilde dE_tilde u u' ϕ ϕ' : ℝ → ℝ) (x : ℝ) :
    perturbedWronskian E_tilde dE_tilde u u' ϕ ϕ' x =
      E_tilde x * u' x * ϕ x - u x * (dE_tilde x * u' x + E_tilde x * ϕ' x) := by
  unfold perturbedWronskian; rfl

/-- Spatial derivative identity for the perturbed Wronskian:
`𝒲̃'(x) = 2 μ₀ ω u(x)^2 - u'(x)^2 (∂_ω Ẽ)(x)`. -/
theorem hasDerivAt_perturbedWronskian {E_tilde dE_tilde u u' ϕ ϕ' : ℝ → ℝ} {μ₀ ω x : ℝ}
    (hu : HasDerivAt u (u' x) x) (hϕ : HasDerivAt ϕ (ϕ' x) x)
    (hhelm : HasDerivAt (fun y ↦ E_tilde y * u' y) (-μ₀ * ω ^ 2 * u x) x)
    (hhelm_deriv : HasDerivAt (fun y ↦ dE_tilde y * u' y + E_tilde y * ϕ' y)
      (-2 * μ₀ * ω * u x - μ₀ * ω ^ 2 * ϕ x) x) :
    HasDerivAt (perturbedWronskian E_tilde dE_tilde u u' ϕ ϕ')
      (2 * μ₀ * ω * u x ^ 2 - u' x ^ 2 * dE_tilde x) x := by
  have h1 := hhelm.mul hϕ
  have h2 := hu.mul hhelm_deriv
  rw [perturbedWronskian_def]
  convert h1.sub h2 using 1
  ring

/-- Evaluation of `perturbedImpedancePlus` at `x₀ = 0` when `u` and `u'` are continuous at `0`. -/
theorem perturbedImpedancePlus_eq_div_of_continuousAt (ε₁ f₁ : ℝ → ℝ) (δ : ℝ) (u u' : ℝ → ℝ)
    (ω : ℝ) (hu : ContinuousAt u 0) (hu' : ContinuousAt u' 0) :
    perturbedImpedancePlus ε₁ f₁ δ u u' 0 ω = u 0 / ((1 / (ε₁ ω + δ * f₁ ω)) * u' 0) := by
  rw [perturbedImpedancePlus_def, surfaceImpedancePlus_def,
    ConservationLaw.rightLimit_eq_of_continuousAt hu,
    ConservationLaw.rightLimit_eq_of_continuousAt hu']

/-- Evaluation of `perturbedImpedanceMinus` at `x₀ = 0` when `u` and `u'` are continuous at `0`. -/
theorem perturbedImpedanceMinus_eq_neg_div_of_continuousAt (ε₁ f₁ : ℝ → ℝ) (δ : ℝ) (u u' : ℝ → ℝ)
    (ω : ℝ) (hu : ContinuousAt u 0) (hu' : ContinuousAt u' 0) :
    perturbedImpedanceMinus ε₁ f₁ δ u u' 0 ω = -(u 0 / ((1 / (ε₁ ω + δ * f₁ ω)) * u' 0)) := by
  rw [perturbedImpedanceMinus_def, surfaceImpedanceMinus_def,
    ConservationLaw.leftLimit_eq_of_continuousAt hu,
    ConservationLaw.leftLimit_eq_of_continuousAt hu']

/-- Integral representation of `dZ̃⁺/dω(ω)` via half-line integration of the perturbed Wronskian
on `[0, +∞)`. -/
theorem hasDerivAt_perturbedImpedancePlus_eq_integral (ε₁ f₁ : ℝ → ℝ) (δ : ℝ)
    (u u' : ℝ → ℝ → ℝ) (E_tilde dE_tilde ϕ ϕ' : ℝ → ℝ) (μ₀ ω : ℝ)
    (heq : ∀ᶠ w in 𝓝 ω,
      perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w =
        u 0 w / ((1 / (ε₁ w + δ * f₁ w)) * u' 0 w))
    (hE0 : E_tilde 0 = 1 / (ε₁ ω + δ * f₁ ω)) (hden_ne : (1 / (ε₁ ω + δ * f₁ ω)) * u' 0 ω ≠ 0)
    (hnum : HasDerivAt (fun w ↦ u 0 w) (ϕ 0) ω)
    (hden : HasDerivAt (fun w ↦ (1 / (ε₁ w + δ * f₁ w)) * u' 0 w)
      (dE_tilde 0 * u' 0 ω + (1 / (ε₁ ω + δ * f₁ ω)) * ϕ' 0) ω)
    (hW_deriv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ')
        (2 * μ₀ * ω * u x ω ^ 2 - u' x ω ^ 2 * dE_tilde x) x)
    (hW_cont : ContinuousWithinAt
      (perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ') (Ici 0) 0)
    (hW_tendsto : Tendsto
      (perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ') atTop (𝓝 0))
    (hu_int : IntegrableOn (fun x ↦ u x ω ^ 2) (Ioi 0))
    (hdE_int : IntegrableOn (fun x ↦ u' x ω ^ 2 * dE_tilde x) (Ioi 0)) :
    HasDerivAt (fun w ↦ perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w)
      ((-2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u x ω ^ 2) +
          ∫ x in Ioi (0 : ℝ), u' x ω ^ 2 * dE_tilde x) /
        ((1 / (ε₁ ω + δ * f₁ ω)) * u' 0 ω) ^ 2) ω := by
  have hW_int := (hu_int.const_mul (2 * μ₀ * ω)).sub hdE_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hW_cont hW_deriv hW_int hW_tendsto
  have hsplit : ∫ x in Ioi (0 : ℝ), (2 * μ₀ * ω * u x ω ^ 2 - u' x ω ^ 2 * dE_tilde x) =
      2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u x ω ^ 2) -
        ∫ x in Ioi (0 : ℝ), u' x ω ^ 2 * dE_tilde x := by
    rw [integral_sub (hu_int.const_mul (2 * μ₀ * ω)) hdE_int, integral_const_mul]
  have hW0 : perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ' 0 =
      -2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u x ω ^ 2) +
        ∫ x in Ioi (0 : ℝ), u' x ω ^ 2 * dE_tilde x := by linarith
  have hquot := hnum.div hden hden_ne
  have hnum_eq : ϕ 0 * ((1 / (ε₁ ω + δ * f₁ ω)) * u' 0 ω) -
      u 0 ω * (dE_tilde 0 * u' 0 ω + (1 / (ε₁ ω + δ * f₁ ω)) * ϕ' 0) =
      -2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u x ω ^ 2) +
        ∫ x in Ioi (0 : ℝ), u' x ω ^ 2 * dE_tilde x := by
    rw [← hW0, perturbedWronskian_apply, hE0]; ring
  rw [hnum_eq] at hquot
  exact hquot.congr_of_eventuallyEq heq

/-- Integral representation of `dZ̃⁻/dω(ω)` via half-line integration of the perturbed Wronskian
on `(-∞, 0]`. -/
theorem hasDerivAt_perturbedImpedanceMinus_eq_integral (ε₁ f₁ : ℝ → ℝ) (δ : ℝ)
    (u u' : ℝ → ℝ → ℝ) (E_tilde dE_tilde ϕ ϕ' : ℝ → ℝ) (μ₀ ω : ℝ)
    (heq : ∀ᶠ w in 𝓝 ω,
      perturbedImpedanceMinus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w =
        -(u 0 w / ((1 / (ε₁ w + δ * f₁ w)) * u' 0 w)))
    (hE0 : E_tilde 0 = 1 / (ε₁ ω + δ * f₁ ω)) (hden_ne : (1 / (ε₁ ω + δ * f₁ ω)) * u' 0 ω ≠ 0)
    (hnum : HasDerivAt (fun w ↦ u 0 w) (ϕ 0) ω)
    (hden : HasDerivAt (fun w ↦ (1 / (ε₁ w + δ * f₁ w)) * u' 0 w)
      (dE_tilde 0 * u' 0 ω + (1 / (ε₁ ω + δ * f₁ ω)) * ϕ' 0) ω)
    (hW_deriv : ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ')
        (2 * μ₀ * ω * u x ω ^ 2 - u' x ω ^ 2 * dE_tilde x) x)
    (hW_cont : ContinuousWithinAt
      (perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ') (Iic 0) 0)
    (hW_tendsto : Tendsto
      (perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ') atBot (𝓝 0))
    (hu_int : IntegrableOn (fun x ↦ u x ω ^ 2) (Iic 0))
    (hdE_int : IntegrableOn (fun x ↦ u' x ω ^ 2 * dE_tilde x) (Iic 0)) :
    HasDerivAt (fun w ↦ perturbedImpedanceMinus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w)
      ((-2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u x ω ^ 2) +
          ∫ x in Iic (0 : ℝ), u' x ω ^ 2 * dE_tilde x) /
        ((1 / (ε₁ ω + δ * f₁ ω)) * u' 0 ω) ^ 2) ω := by
  have hW_int := (hu_int.const_mul (2 * μ₀ * ω)).sub hdE_int
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto hW_cont hW_deriv hW_int hW_tendsto
  have hsplit : ∫ x in Iic (0 : ℝ), (2 * μ₀ * ω * u x ω ^ 2 - u' x ω ^ 2 * dE_tilde x) =
      2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u x ω ^ 2) -
        ∫ x in Iic (0 : ℝ), u' x ω ^ 2 * dE_tilde x := by
    rw [integral_sub (hu_int.const_mul (2 * μ₀ * ω)) hdE_int, integral_const_mul]
  have hW0 : perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ' 0 =
      2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u x ω ^ 2) -
        ∫ x in Iic (0 : ℝ), u' x ω ^ 2 * dE_tilde x := by linarith
  have hquot := (hnum.div hden hden_ne).neg
  have hnum_eq : -(ϕ 0 * ((1 / (ε₁ ω + δ * f₁ ω)) * u' 0 ω) -
      u 0 ω * (dE_tilde 0 * u' 0 ω + (1 / (ε₁ ω + δ * f₁ ω)) * ϕ' 0)) =
      -2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u x ω ^ 2) +
        ∫ x in Iic (0 : ℝ), u' x ω ^ 2 * dE_tilde x := by
    have hW0_eval : perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ' 0 =
        (1 / (ε₁ ω + δ * f₁ ω)) * u' 0 ω * ϕ 0 -
          u 0 ω * (dE_tilde 0 * u' 0 ω + (1 / (ε₁ ω + δ * f₁ ω)) * ϕ' 0) := by
      rw [perturbedWronskian_apply, hE0]
    linarith
  refine (hquot.congr_deriv ?_).congr_of_eventuallyEq heq
  rw [← hnum_eq, neg_div]

/-- Finite-`δ` negative frequency derivative of `Z̃⁺`:
when `∂_ω Ẽ ≤ 0` on `(0, +∞)`, `dZ̃⁺/dω(ω) < 0`. -/
theorem hasDerivAt_perturbedImpedancePlus_neg (ε₁ f₁ : ℝ → ℝ) (δ : ℝ)
    (u u' : ℝ → ℝ → ℝ) (E_tilde dE_tilde ϕ ϕ' : ℝ → ℝ) (μ₀ ω : ℝ)
    (heq : ∀ᶠ w in 𝓝 ω,
      perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w =
        u 0 w / ((1 / (ε₁ w + δ * f₁ w)) * u' 0 w))
    (hE0 : E_tilde 0 = 1 / (ε₁ ω + δ * f₁ ω)) (hden_ne : (1 / (ε₁ ω + δ * f₁ ω)) * u' 0 ω ≠ 0)
    (hnum : HasDerivAt (fun w ↦ u 0 w) (ϕ 0) ω)
    (hden : HasDerivAt (fun w ↦ (1 / (ε₁ w + δ * f₁ w)) * u' 0 w)
      (dE_tilde 0 * u' 0 ω + (1 / (ε₁ ω + δ * f₁ ω)) * ϕ' 0) ω)
    (hW_deriv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ')
        (2 * μ₀ * ω * u x ω ^ 2 - u' x ω ^ 2 * dE_tilde x) x)
    (hW_cont : ContinuousWithinAt
      (perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ') (Ici 0) 0)
    (hW_tendsto : Tendsto
      (perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ') atTop (𝓝 0))
    (hμ₀ : 0 < μ₀) (hω : 0 < ω) (hu_int : IntegrableOn (fun x ↦ u x ω ^ 2) (Ioi 0))
    (hu_pos : 0 < ∫ x in Ioi (0 : ℝ), u x ω ^ 2)
    (hdE_int : IntegrableOn (fun x ↦ u' x ω ^ 2 * dE_tilde x) (Ioi 0))
    (hdE_nonpos : ∀ x ∈ Ioi (0 : ℝ), dE_tilde x ≤ 0) :
    ∃ dZp : ℝ,
      HasDerivAt (fun w ↦ perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w)
        dZp ω ∧ dZp < 0 := by
  refine ⟨_, hasDerivAt_perturbedImpedancePlus_eq_integral ε₁ f₁ δ u u' E_tilde dE_tilde ϕ ϕ'
    μ₀ ω heq hE0 hden_ne hnum hden hW_deriv hW_cont hW_tendsto hu_int hdE_int, ?_⟩
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hden_ne)
  have hterm1 : 0 < 2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u x ω ^ 2) := by positivity
  have hterm2 : ∫ x in Ioi (0 : ℝ), u' x ω ^ 2 * dE_tilde x ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioi fun x hx ↦
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hdE_nonpos x hx)
  linarith

/-- Finite-`δ` negative frequency derivative of `Z̃⁻`:
when `∂_ω Ẽ ≤ 0` on `(-∞, 0]`, `dZ̃⁻/dω(ω) < 0`. -/
theorem hasDerivAt_perturbedImpedanceMinus_neg (ε₁ f₁ : ℝ → ℝ) (δ : ℝ)
    (u u' : ℝ → ℝ → ℝ) (E_tilde dE_tilde ϕ ϕ' : ℝ → ℝ) (μ₀ ω : ℝ)
    (heq : ∀ᶠ w in 𝓝 ω,
      perturbedImpedanceMinus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w =
        -(u 0 w / ((1 / (ε₁ w + δ * f₁ w)) * u' 0 w)))
    (hE0 : E_tilde 0 = 1 / (ε₁ ω + δ * f₁ ω)) (hden_ne : (1 / (ε₁ ω + δ * f₁ ω)) * u' 0 ω ≠ 0)
    (hnum : HasDerivAt (fun w ↦ u 0 w) (ϕ 0) ω)
    (hden : HasDerivAt (fun w ↦ (1 / (ε₁ w + δ * f₁ w)) * u' 0 w)
      (dE_tilde 0 * u' 0 ω + (1 / (ε₁ ω + δ * f₁ ω)) * ϕ' 0) ω)
    (hW_deriv : ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ')
        (2 * μ₀ * ω * u x ω ^ 2 - u' x ω ^ 2 * dE_tilde x) x)
    (hW_cont : ContinuousWithinAt
      (perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ') (Iic 0) 0)
    (hW_tendsto : Tendsto
      (perturbedWronskian E_tilde dE_tilde (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ') atBot (𝓝 0))
    (hμ₀ : 0 < μ₀) (hω : 0 < ω) (hu_int : IntegrableOn (fun x ↦ u x ω ^ 2) (Iic 0))
    (hu_pos : 0 < ∫ x in Iic (0 : ℝ), u x ω ^ 2)
    (hdE_int : IntegrableOn (fun x ↦ u' x ω ^ 2 * dE_tilde x) (Iic 0))
    (hdE_nonpos : ∀ x ∈ Iic (0 : ℝ), dE_tilde x ≤ 0) :
    ∃ dZm : ℝ,
      HasDerivAt (fun w ↦ perturbedImpedanceMinus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w)
        dZm ω ∧ dZm < 0 := by
  refine ⟨_, hasDerivAt_perturbedImpedanceMinus_eq_integral ε₁ f₁ δ u u' E_tilde dE_tilde ϕ ϕ'
    μ₀ ω heq hE0 hden_ne hnum hden hW_deriv hW_cont hW_tendsto hu_int hdE_int, ?_⟩
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hden_ne)
  have hterm1 : 0 < 2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u x ω ^ 2) := by positivity
  have hterm2 : ∫ x in Iic (0 : ℝ), u' x ω ^ 2 * dE_tilde x ≤ 0 :=
    setIntegral_nonpos measurableSet_Iic fun x hx ↦
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hdE_nonpos x hx)
  linarith

/-- Strict anti-monotonicity of `Z̃⁺` on a convex band-gap interval `A` from negative frequency
derivatives. -/
theorem strictAntiOn_perturbedImpedancePlus (ε₁ f₁ : ℝ → ℝ) (δ : ℝ)
    (u u' : ℝ → ℝ → ℝ) (A : Set ℝ) (hA : Convex ℝ A)
    (hcont : ContinuousOn
      (fun w ↦ perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w) A)
    (hderiv : ∀ ω ∈ interior A, ∃ dZp : ℝ,
      HasDerivAt (fun w ↦ perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w)
        dZp ω ∧ dZp < 0) :
    StrictAntiOn
      (fun w ↦ perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w) A := by
  refine strictAntiOn_of_deriv_neg hA hcont fun ω hω ↦ ?_
  obtain ⟨dZp, hd, hd_neg⟩ := hderiv ω hω
  rwa [hd.deriv]

/-- Strict anti-monotonicity of `Z̃⁻` on a convex band-gap interval `A` from negative frequency
derivatives. -/
theorem strictAntiOn_perturbedImpedanceMinus (ε₁ f₁ : ℝ → ℝ) (δ : ℝ)
    (u u' : ℝ → ℝ → ℝ) (A : Set ℝ) (hA : Convex ℝ A)
    (hcont : ContinuousOn
      (fun w ↦ perturbedImpedanceMinus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w) A)
    (hderiv : ∀ ω ∈ interior A, ∃ dZm : ℝ,
      HasDerivAt (fun w ↦ perturbedImpedanceMinus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w)
        dZm ω ∧ dZm < 0) :
    StrictAntiOn
      (fun w ↦ perturbedImpedanceMinus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w) A := by
  refine strictAntiOn_of_deriv_neg hA hcont fun ω hω ↦ ?_
  obtain ⟨dZm, hd, hd_neg⟩ := hderiv ω hω
  rwa [hd.deriv]

private theorem hasDerivAt_interface_flux_denom {ε f dε df : ℝ → ℝ → ℝ} {ε₁ f₁ : ℝ → ℝ}
    {δ ω : ℝ} {u' ϕ' : ℝ → ℝ → ℝ}
    (hε_match : ∀ᶠ w in 𝓝 ω, ε 0 w = ε₁ w) (hf_match : ∀ᶠ w in 𝓝 ω, f 0 w = f₁ w)
    (hε_deriv : HasDerivAt (ε 0) (dε 0 ω) ω) (hf_deriv : HasDerivAt (f 0) (df 0 ω) ω)
    (hε_ne : perturbedPermittivity ε f δ 0 ω ≠ 0)
    (hu'_deriv : HasDerivAt (fun w ↦ u' 0 w) (ϕ' 0 ω) ω) :
    HasDerivAt (fun w ↦ (1 / (ε₁ w + δ * f₁ w)) * u' 0 w)
      ((-(dε 0 ω + δ * df 0 ω) / perturbedPermittivity ε f δ 0 ω ^ 2) * u' 0 ω +
        (1 / (ε₁ ω + δ * f₁ ω)) * ϕ' 0 ω) ω := by
  have hinv_tilde := hasDerivAt_inv_perturbedPermittivity (δ := δ) hε_deriv hf_deriv hε_ne
  have hinv_eq : ∀ᶠ w in 𝓝 ω, 1 / perturbedPermittivity ε f δ 0 w = 1 / (ε₁ w + δ * f₁ w) := by
    filter_upwards [hε_match, hf_match] with w hwε hwf
    rw [perturbedPermittivity_apply, hwε, hwf]
  have hinv₁ := hinv_tilde.congr_of_eventuallyEq (hinv_eq.mono fun _ h ↦ h.symm)
  exact hinv₁.fun_mul hu'_deriv

private theorem continuousOn_interface_quot {ε₁ f₁ : ℝ → ℝ} {δ : ℝ} {u u' : ℝ → ℝ → ℝ}
    {A : Set ℝ} (hu0 : ContinuousOn (fun w ↦ u 0 w) A) (hu'0 : ContinuousOn (fun w ↦ u' 0 w) A)
    (hε₁ : ContinuousOn ε₁ A) (hf₁ : ContinuousOn f₁ A)
    (hε₁_ne : ∀ w ∈ A, ε₁ w + δ * f₁ w ≠ 0) (hu'0_ne : ∀ w ∈ A, u' 0 w ≠ 0) :
    ContinuousOn (fun w ↦ u 0 w / ((1 / (ε₁ w + δ * f₁ w)) * u' 0 w)) A :=
  hu0.div (((continuousOn_const.div (hε₁.add (hf₁.const_mul δ)) hε₁_ne)).mul hu'0) fun w hw ↦
    mul_ne_zero (one_div_ne_zero (hε₁_ne w hw)) (hu'0_ne w hw)

/-- End-to-end strict anti-monotonicity of `Z̃⁺` on a convex interval `A`, derived from the
perturbed Helmholtz PDE, its frequency-differentiated equation, `∂_ω ε + δ ∂_ω f ≥ 0`, asymptotic
decay of `𝒲̃` at `+∞`, `0 < ∫_0^∞ u^2 < ∞`, and boundary continuity at `0`. -/
theorem perturbedImpedancePlus_strictAntiOn_of_helmholtz
    (ε f dε df : ℝ → ℝ → ℝ) (ε₁ f₁ : ℝ → ℝ) (δ : ℝ) (u u' ϕ ϕ' : ℝ → ℝ → ℝ) (μ₀ : ℝ)
    (A : Set ℝ) (hA : Convex ℝ A) (hμ₀ : 0 < μ₀) (hω_pos : ∀ ω ∈ interior A, 0 < ω)
    (hu_cont_x : ∀ w ∈ A, ContinuousAt (fun x ↦ u x w) 0)
    (hu'_cont_x : ∀ w ∈ A, ContinuousAt (fun x ↦ u' x w) 0)
    (hu0_cont_w : ContinuousOn (fun w ↦ u 0 w) A)
    (hu'0_cont_w : ContinuousOn (fun w ↦ u' 0 w) A)
    (hε₁_cont : ContinuousOn ε₁ A) (hf₁_cont : ContinuousOn f₁ A)
    (hε₁_ne : ∀ w ∈ A, ε₁ w + δ * f₁ w ≠ 0) (hu'0_ne : ∀ w ∈ A, u' 0 w ≠ 0)
    (hε_match : ∀ w ∈ A, ε 0 w = ε₁ w) (hf_match : ∀ w ∈ A, f 0 w = f₁ w)
    (hε_deriv : ∀ ω ∈ interior A, ∀ x ∈ Ici (0 : ℝ), HasDerivAt (ε x) (dε x ω) ω)
    (hf_deriv : ∀ ω ∈ interior A, ∀ x ∈ Ici (0 : ℝ), HasDerivAt (f x) (df x ω) ω)
    (hε_tilde_ne : ∀ ω ∈ interior A, ∀ x ∈ Ici (0 : ℝ), perturbedPermittivity ε f δ x ω ≠ 0)
    (hdε_nonneg : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ dε x ω + δ * df x ω)
    (hu_deriv_w : ∀ ω ∈ interior A, ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun w ↦ u x w) (ϕ x ω) ω)
    (hu'_deriv_w : ∀ ω ∈ interior A, ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun w ↦ u' x w) (ϕ' x ω) ω)
    (hu_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y ↦ u y ω) (u' x ω) x)
    (hϕ_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y ↦ ϕ y ω) (ϕ' x ω) x)
    (hhelm : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ (1 / perturbedPermittivity ε f δ y ω) * u' y ω) (-μ₀ * ω ^ 2 * u x ω) x)
    (hhelm_deriv : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ (-(dε y ω + δ * df y ω) / perturbedPermittivity ε f δ y ω ^ 2) *
          u' y ω + (1 / perturbedPermittivity ε f δ y ω) * ϕ' y ω)
        (-2 * μ₀ * ω * u x ω - μ₀ * ω ^ 2 * ϕ x ω) x)
    (hW_cont : ∀ ω ∈ interior A, ContinuousWithinAt
      (perturbedWronskian (fun y ↦ 1 / perturbedPermittivity ε f δ y ω)
        (fun y ↦ -(dε y ω + δ * df y ω) / perturbedPermittivity ε f δ y ω ^ 2)
        (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) (Ici 0) 0)
    (hW_tendsto : ∀ ω ∈ interior A, Tendsto
      (perturbedWronskian (fun y ↦ 1 / perturbedPermittivity ε f δ y ω)
        (fun y ↦ -(dε y ω + δ * df y ω) / perturbedPermittivity ε f δ y ω ^ 2)
        (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) atTop (𝓝 0))
    (hu_int : ∀ ω ∈ interior A, IntegrableOn (fun x ↦ u x ω ^ 2) (Ioi 0))
    (hu_pos : ∀ ω ∈ interior A, 0 < ∫ x in Ioi (0 : ℝ), u x ω ^ 2)
    (hdE_int : ∀ ω ∈ interior A, IntegrableOn
      (fun x ↦ u' x ω ^ 2 * (-(dε x ω + δ * df x ω) / perturbedPermittivity ε f δ x ω ^ 2))
      (Ioi 0)) :
    StrictAntiOn
      (fun w ↦ perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w) A := by
  refine strictAntiOn_perturbedImpedancePlus ε₁ f₁ δ u u' A hA ?_ ?_
  · refine (continuousOn_interface_quot hu0_cont_w hu'0_cont_w hε₁_cont hf₁_cont hε₁_ne
      hu'0_ne).congr fun w hw ↦ ?_
    exact perturbedImpedancePlus_eq_div_of_continuousAt ε₁ f₁ δ _ _ w
      (hu_cont_x w hw) (hu'_cont_x w hw)
  · intro ω hω
    have hωA := interior_subset hω
    have hnhds := mem_interior_iff_mem_nhds.mp hω
    have heq : ∀ᶠ w in 𝓝 ω,
        perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w =
          u 0 w / ((1 / (ε₁ w + δ * f₁ w)) * u' 0 w) := by
      filter_upwards [hnhds] with w hw
      exact perturbedImpedancePlus_eq_div_of_continuousAt ε₁ f₁ δ _ _ w
        (hu_cont_x w hw) (hu'_cont_x w hw)
    have hE0 : 1 / perturbedPermittivity ε f δ 0 ω = 1 / (ε₁ ω + δ * f₁ ω) := by
      rw [perturbedPermittivity_apply, hε_match ω hωA, hf_match ω hωA]
    have hden_ne := mul_ne_zero (one_div_ne_zero (hε₁_ne ω hωA)) (hu'0_ne ω hωA)
    have hden := hasDerivAt_interface_flux_denom
      (Eventually.mono hnhds hε_match) (Eventually.mono hnhds hf_match)
      (hε_deriv ω hω 0 (mem_Ici.mpr le_rfl)) (hf_deriv ω hω 0 (mem_Ici.mpr le_rfl))
      (hε_tilde_ne ω hω 0 (mem_Ici.mpr le_rfl)) (hu'_deriv_w ω hω 0 (mem_Ici.mpr le_rfl))
    refine hasDerivAt_perturbedImpedancePlus_neg ε₁ f₁ δ u u' _ _ _ _ μ₀ ω heq hE0 hden_ne
      (hu_deriv_w ω hω 0 (mem_Ici.mpr le_rfl)) hden ?_ (hW_cont ω hω) (hW_tendsto ω hω) hμ₀
      (hω_pos ω hω) (hu_int ω hω) (hu_pos ω hω) (hdE_int ω hω) ?_
    · exact fun x hx ↦ hasDerivAt_perturbedWronskian (hu_deriv_x ω hω x hx)
        (hϕ_deriv_x ω hω x hx) (hhelm ω hω x hx) (hhelm_deriv ω hω x hx)
    · exact fun x hx ↦ div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hdε_nonneg ω hω x hx)) (sq_nonneg _)

/-- End-to-end strict anti-monotonicity of `Z̃⁻` on a convex interval `A`, derived from the
perturbed Helmholtz PDE, its frequency-differentiated equation, `∂_ω ε + δ ∂_ω f ≥ 0`, asymptotic
decay of `𝒲̃` at `-∞`, `0 < ∫_{-∞}^0 u^2 < ∞`, and boundary continuity at `0`. -/
theorem perturbedImpedanceMinus_strictAntiOn_of_helmholtz
    (ε f dε df : ℝ → ℝ → ℝ) (ε₁ f₁ : ℝ → ℝ) (δ : ℝ) (u u' ϕ ϕ' : ℝ → ℝ → ℝ) (μ₀ : ℝ)
    (A : Set ℝ) (hA : Convex ℝ A) (hμ₀ : 0 < μ₀) (hω_pos : ∀ ω ∈ interior A, 0 < ω)
    (hu_cont_x : ∀ w ∈ A, ContinuousAt (fun x ↦ u x w) 0)
    (hu'_cont_x : ∀ w ∈ A, ContinuousAt (fun x ↦ u' x w) 0)
    (hu0_cont_w : ContinuousOn (fun w ↦ u 0 w) A)
    (hu'0_cont_w : ContinuousOn (fun w ↦ u' 0 w) A)
    (hε₁_cont : ContinuousOn ε₁ A) (hf₁_cont : ContinuousOn f₁ A)
    (hε₁_ne : ∀ w ∈ A, ε₁ w + δ * f₁ w ≠ 0) (hu'0_ne : ∀ w ∈ A, u' 0 w ≠ 0)
    (hε_match : ∀ w ∈ A, ε 0 w = ε₁ w) (hf_match : ∀ w ∈ A, f 0 w = f₁ w)
    (hε_deriv : ∀ ω ∈ interior A, ∀ x ∈ Iic (0 : ℝ), HasDerivAt (ε x) (dε x ω) ω)
    (hf_deriv : ∀ ω ∈ interior A, ∀ x ∈ Iic (0 : ℝ), HasDerivAt (f x) (df x ω) ω)
    (hε_tilde_ne : ∀ ω ∈ interior A, ∀ x ∈ Iic (0 : ℝ), perturbedPermittivity ε f δ x ω ≠ 0)
    (hdε_nonneg : ∀ ω ∈ interior A, ∀ x ∈ Iic (0 : ℝ), 0 ≤ dε x ω + δ * df x ω)
    (hu_deriv_w : ∀ ω ∈ interior A, ∀ x ∈ Iic (0 : ℝ), HasDerivAt (fun w ↦ u x w) (ϕ x ω) ω)
    (hu'_deriv_w : ∀ ω ∈ interior A, ∀ x ∈ Iic (0 : ℝ), HasDerivAt (fun w ↦ u' x w) (ϕ' x ω) ω)
    (hu_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ), HasDerivAt (fun y ↦ u y ω) (u' x ω) x)
    (hϕ_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ), HasDerivAt (fun y ↦ ϕ y ω) (ϕ' x ω) x)
    (hhelm : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (fun y ↦ (1 / perturbedPermittivity ε f δ y ω) * u' y ω) (-μ₀ * ω ^ 2 * u x ω) x)
    (hhelm_deriv : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (fun y ↦ (-(dε y ω + δ * df y ω) / perturbedPermittivity ε f δ y ω ^ 2) *
          u' y ω + (1 / perturbedPermittivity ε f δ y ω) * ϕ' y ω)
        (-2 * μ₀ * ω * u x ω - μ₀ * ω ^ 2 * ϕ x ω) x)
    (hW_cont : ∀ ω ∈ interior A, ContinuousWithinAt
      (perturbedWronskian (fun y ↦ 1 / perturbedPermittivity ε f δ y ω)
        (fun y ↦ -(dε y ω + δ * df y ω) / perturbedPermittivity ε f δ y ω ^ 2)
        (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) (Iic 0) 0)
    (hW_tendsto : ∀ ω ∈ interior A, Tendsto
      (perturbedWronskian (fun y ↦ 1 / perturbedPermittivity ε f δ y ω)
        (fun y ↦ -(dε y ω + δ * df y ω) / perturbedPermittivity ε f δ y ω ^ 2)
        (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) atBot (𝓝 0))
    (hu_int : ∀ ω ∈ interior A, IntegrableOn (fun x ↦ u x ω ^ 2) (Iic 0))
    (hu_pos : ∀ ω ∈ interior A, 0 < ∫ x in Iic (0 : ℝ), u x ω ^ 2)
    (hdE_int : ∀ ω ∈ interior A, IntegrableOn
      (fun x ↦ u' x ω ^ 2 * (-(dε x ω + δ * df x ω) / perturbedPermittivity ε f δ x ω ^ 2))
      (Iic 0)) :
    StrictAntiOn
      (fun w ↦ perturbedImpedanceMinus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w) A := by
  refine strictAntiOn_perturbedImpedanceMinus ε₁ f₁ δ u u' A hA ?_ ?_
  · refine (continuousOn_interface_quot hu0_cont_w hu'0_cont_w hε₁_cont hf₁_cont hε₁_ne
      hu'0_ne).neg.congr fun w hw ↦ ?_
    exact perturbedImpedanceMinus_eq_neg_div_of_continuousAt ε₁ f₁ δ _ _ w
      (hu_cont_x w hw) (hu'_cont_x w hw)
  · intro ω hω
    have hωA := interior_subset hω
    have hnhds := mem_interior_iff_mem_nhds.mp hω
    have heq : ∀ᶠ w in 𝓝 ω,
        perturbedImpedanceMinus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w =
          -(u 0 w / ((1 / (ε₁ w + δ * f₁ w)) * u' 0 w)) := by
      filter_upwards [hnhds] with w hw
      exact perturbedImpedanceMinus_eq_neg_div_of_continuousAt ε₁ f₁ δ _ _ w
        (hu_cont_x w hw) (hu'_cont_x w hw)
    have hE0 : 1 / perturbedPermittivity ε f δ 0 ω = 1 / (ε₁ ω + δ * f₁ ω) := by
      rw [perturbedPermittivity_apply, hε_match ω hωA, hf_match ω hωA]
    have hden_ne := mul_ne_zero (one_div_ne_zero (hε₁_ne ω hωA)) (hu'0_ne ω hωA)
    have hden := hasDerivAt_interface_flux_denom
      (Eventually.mono hnhds hε_match) (Eventually.mono hnhds hf_match)
      (hε_deriv ω hω 0 (mem_Iic.mpr le_rfl)) (hf_deriv ω hω 0 (mem_Iic.mpr le_rfl))
      (hε_tilde_ne ω hω 0 (mem_Iic.mpr le_rfl)) (hu'_deriv_w ω hω 0 (mem_Iic.mpr le_rfl))
    refine hasDerivAt_perturbedImpedanceMinus_neg ε₁ f₁ δ u u' _ _ _ _ μ₀ ω heq hE0 hden_ne
      (hu_deriv_w ω hω 0 (mem_Iic.mpr le_rfl)) hden ?_ (hW_cont ω hω) (hW_tendsto ω hω) hμ₀
      (hω_pos ω hω) (hu_int ω hω) (hu_pos ω hω) (hdE_int ω hω) ?_
    · exact fun x hx ↦ hasDerivAt_perturbedWronskian (hu_deriv_x ω hω x hx)
        (hϕ_deriv_x ω hω x hx) (hhelm ω hω x hx) (hhelm_deriv ω hω x hx)
    · exact fun x hx ↦ div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hdε_nonneg ω hω x hx)) (sq_nonneg _)

private theorem tendsto_deriv_perturbedImpedance_aux (s : Set ℝ) (hs : MeasurableSet s)
    (ε₁ f₁ : ℝ → ℝ) (u_pert u'_pert : ℝ → ℝ → ℝ → ℝ) (dZp : ℝ → ℝ)
    (dE_pert : ℝ → ℝ → ℝ) (u₀ u'₀ dE₀ : ℝ → ℝ) (μ₀ ω : ℝ)
    (hformula : ∀ᶠ δ in 𝓝[>] (0 : ℝ), dZp δ =
      (-2 * μ₀ * ω * (∫ x in s, u_pert δ x ω ^ 2) +
          ∫ x in s, u'_pert δ x ω ^ 2 * dE_pert δ x) /
        ((1 / (ε₁ ω + δ * f₁ ω)) * u'_pert δ 0 ω) ^ 2)
    (hu_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ u_pert δ x ω ^ 2) (volume.restrict s))
    (hu_lim : ∀ᵐ x ∂(volume.restrict s),
      Tendsto (fun δ ↦ u_pert δ x ω ^ 2) (𝓝[>] 0) (𝓝 (u₀ x ^ 2)))
    (g₁ : ℝ → ℝ) (hg₁_int : IntegrableOn g₁ s)
    (hu_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(volume.restrict s), ‖u_pert δ x ω ^ 2‖ ≤ g₁ x)
    (hdE_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ u'_pert δ x ω ^ 2 * dE_pert δ x) (volume.restrict s))
    (hdE_lim : ∀ᵐ x ∂(volume.restrict s),
      Tendsto (fun δ ↦ u'_pert δ x ω ^ 2 * dE_pert δ x) (𝓝[>] 0) (𝓝 (u'₀ x ^ 2 * dE₀ x)))
    (g₂ : ℝ → ℝ) (hg₂_int : IntegrableOn g₂ s)
    (hdE_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(volume.restrict s),
      ‖u'_pert δ x ω ^ 2 * dE_pert δ x‖ ≤ g₂ x)
    (hu'0_lim : Tendsto (fun δ ↦ u'_pert δ 0 ω) (𝓝[>] 0) (𝓝 (u'₀ 0)))
    (hden₀_ne : (1 / ε₁ ω) * u'₀ 0 ≠ 0) (hμ₀ : 0 < μ₀) (hω : 0 < ω)
    (hu₀_pos : 0 < ∫ x in s, u₀ x ^ 2) (hdE₀_nonpos : ∀ x ∈ s, dE₀ x ≤ 0) :
    Tendsto dZp (𝓝[>] 0) (𝓝 ((-2 * μ₀ * ω * (∫ x in s, u₀ x ^ 2) +
        ∫ x in s, u'₀ x ^ 2 * dE₀ x) / ((1 / ε₁ ω) * u'₀ 0) ^ 2)) ∧
      (-2 * μ₀ * ω * (∫ x in s, u₀ x ^ 2) + ∫ x in s, u'₀ x ^ 2 * dE₀ x) /
        ((1 / ε₁ ω) * u'₀ 0) ^ 2 < 0 ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), dZp δ < 0 := by
  have hlim_u := tendsto_integral_filter_of_dominated_convergence
    g₁ hu_meas hu_bound hg₁_int hu_lim
  have hlim_dE := tendsto_integral_filter_of_dominated_convergence
    g₂ hdE_meas hdE_bound hg₂_int hdE_lim
  have hlim_num := (hlim_u.const_mul (-2 * μ₀ * ω)).add hlim_dE
  have hε₁_ne : ε₁ ω ≠ 0 := fun h0 ↦ hden₀_ne (by simp [h0])
  have hlim_eps : Tendsto (fun δ : ℝ ↦ 1 / (ε₁ ω + δ * f₁ ω)) (𝓝[>] 0) (𝓝 (1 / ε₁ ω)) := by
    have hcont : Continuous (fun δ : ℝ ↦ ε₁ ω + δ * f₁ ω) := by fun_prop
    have hlin : Tendsto (fun δ : ℝ ↦ ε₁ ω + δ * f₁ ω) (𝓝[>] 0) (𝓝 (ε₁ ω)) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [one_div] using hlin.inv₀ hε₁_ne
  have hlim_den := ((hlim_eps.mul hu'0_lim).pow 2)
  have hlim_dZp := (hlim_num.div hlim_den (pow_ne_zero 2 hden₀_ne)).congr'
    (hformula.mono fun _ h ↦ h.symm)
  have hlim_neg : (-2 * μ₀ * ω * (∫ x in s, u₀ x ^ 2) +
      ∫ x in s, u'₀ x ^ 2 * dE₀ x) / ((1 / ε₁ ω) * u'₀ 0) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hden₀_ne)
    have hterm1 : 0 < 2 * μ₀ * ω * (∫ x in s, u₀ x ^ 2) := by positivity
    have hterm2 : ∫ x in s, u'₀ x ^ 2 * dE₀ x ≤ 0 :=
      setIntegral_nonpos hs fun x hx ↦
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hdE₀_nonpos x hx)
    linarith
  exact ⟨hlim_dZp, hlim_neg, hlim_dZp.eventually_lt_const hlim_neg⟩

/-- Asymptotic `δ → 0⁺` derivative limit for `Z̃⁺`: as `δ → 0⁺`, `dZ̃⁺_δ/dω(ω)` converges to
`(-2 μ₀ ω ∫_0^∞ u₀^2 + ∫_0^∞ (u'₀)^2 ∂_ω E₀) / (E₀(0) u'₀(0))^2 < 0`, even when `∂_ω ε ≥ 0` is
only non-strict and `∂_ω f` may be negative. -/
theorem tendsto_deriv_perturbedImpedancePlus_lt_zero (ε₁ f₁ : ℝ → ℝ)
    (u_pert u'_pert : ℝ → ℝ → ℝ → ℝ) (dZp : ℝ → ℝ) (dE_pert : ℝ → ℝ → ℝ)
    (u₀ u'₀ dE₀ : ℝ → ℝ) (μ₀ ω : ℝ)
    (hderiv : ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasDerivAt
      (fun w ↦ perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u_pert δ x w) (fun x ↦ u'_pert δ x w) 0 w)
      (dZp δ) ω ∧ dZp δ = (-2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u_pert δ x ω ^ 2) +
        ∫ x in Ioi (0 : ℝ), u'_pert δ x ω ^ 2 * dE_pert δ x) /
      ((1 / (ε₁ ω + δ * f₁ ω)) * u'_pert δ 0 ω) ^ 2)
    (hu_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ u_pert δ x ω ^ 2) (volume.restrict (Ioi 0)))
    (hu_lim : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      Tendsto (fun δ ↦ u_pert δ x ω ^ 2) (𝓝[>] 0) (𝓝 (u₀ x ^ 2)))
    (g₁ : ℝ → ℝ) (hg₁_int : IntegrableOn g₁ (Ioi 0))
    (hu_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      ‖u_pert δ x ω ^ 2‖ ≤ g₁ x)
    (hdE_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ u'_pert δ x ω ^ 2 * dE_pert δ x) (volume.restrict (Ioi 0)))
    (hdE_lim : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      Tendsto (fun δ ↦ u'_pert δ x ω ^ 2 * dE_pert δ x) (𝓝[>] 0) (𝓝 (u'₀ x ^ 2 * dE₀ x)))
    (g₂ : ℝ → ℝ) (hg₂_int : IntegrableOn g₂ (Ioi 0))
    (hdE_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      ‖u'_pert δ x ω ^ 2 * dE_pert δ x‖ ≤ g₂ x)
    (hu'0_lim : Tendsto (fun δ ↦ u'_pert δ 0 ω) (𝓝[>] 0) (𝓝 (u'₀ 0)))
    (hden₀_ne : (1 / ε₁ ω) * u'₀ 0 ≠ 0) (hμ₀ : 0 < μ₀) (hω : 0 < ω)
    (hu₀_pos : 0 < ∫ x in Ioi (0 : ℝ), u₀ x ^ 2) (hdE₀_nonpos : ∀ x ∈ Ioi (0 : ℝ), dE₀ x ≤ 0) :
    Tendsto dZp (𝓝[>] 0) (𝓝 ((-2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u₀ x ^ 2) +
        ∫ x in Ioi (0 : ℝ), u'₀ x ^ 2 * dE₀ x) / ((1 / ε₁ ω) * u'₀ 0) ^ 2)) ∧
      (-2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u₀ x ^ 2) +
        ∫ x in Ioi (0 : ℝ), u'₀ x ^ 2 * dE₀ x) / ((1 / ε₁ ω) * u'₀ 0) ^ 2 < 0 ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), dZp δ < 0 :=
  tendsto_deriv_perturbedImpedance_aux (Ioi 0) measurableSet_Ioi ε₁ f₁ u_pert u'_pert dZp
    dE_pert u₀ u'₀ dE₀ μ₀ ω (hderiv.mono fun _ h ↦ h.2) hu_meas hu_lim g₁ hg₁_int hu_bound
    hdE_meas hdE_lim g₂ hg₂_int hdE_bound hu'0_lim hden₀_ne hμ₀ hω hu₀_pos hdE₀_nonpos

/-- Asymptotic `δ → 0⁺` derivative limit for `Z̃⁻` on `(-∞, 0]`:
`lim_{δ → 0⁺} dZ̃⁻_δ/dω(ω) < 0`. -/
theorem tendsto_deriv_perturbedImpedanceMinus_lt_zero (ε₁ f₁ : ℝ → ℝ)
    (u_pert u'_pert : ℝ → ℝ → ℝ → ℝ) (dZm : ℝ → ℝ) (dE_pert : ℝ → ℝ → ℝ)
    (u₀ u'₀ dE₀ : ℝ → ℝ) (μ₀ ω : ℝ)
    (hderiv : ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasDerivAt
      (fun w ↦ perturbedImpedanceMinus ε₁ f₁ δ (fun x ↦ u_pert δ x w) (fun x ↦ u'_pert δ x w) 0 w)
      (dZm δ) ω ∧ dZm δ = (-2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u_pert δ x ω ^ 2) +
        ∫ x in Iic (0 : ℝ), u'_pert δ x ω ^ 2 * dE_pert δ x) /
      ((1 / (ε₁ ω + δ * f₁ ω)) * u'_pert δ 0 ω) ^ 2)
    (hu_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ u_pert δ x ω ^ 2) (volume.restrict (Iic 0)))
    (hu_lim : ∀ᵐ x ∂(volume.restrict (Iic 0)),
      Tendsto (fun δ ↦ u_pert δ x ω ^ 2) (𝓝[>] 0) (𝓝 (u₀ x ^ 2)))
    (g₁ : ℝ → ℝ) (hg₁_int : IntegrableOn g₁ (Iic 0))
    (hu_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(volume.restrict (Iic 0)),
      ‖u_pert δ x ω ^ 2‖ ≤ g₁ x)
    (hdE_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ u'_pert δ x ω ^ 2 * dE_pert δ x) (volume.restrict (Iic 0)))
    (hdE_lim : ∀ᵐ x ∂(volume.restrict (Iic 0)),
      Tendsto (fun δ ↦ u'_pert δ x ω ^ 2 * dE_pert δ x) (𝓝[>] 0) (𝓝 (u'₀ x ^ 2 * dE₀ x)))
    (g₂ : ℝ → ℝ) (hg₂_int : IntegrableOn g₂ (Iic 0))
    (hdE_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(volume.restrict (Iic 0)),
      ‖u'_pert δ x ω ^ 2 * dE_pert δ x‖ ≤ g₂ x)
    (hu'0_lim : Tendsto (fun δ ↦ u'_pert δ 0 ω) (𝓝[>] 0) (𝓝 (u'₀ 0)))
    (hden₀_ne : (1 / ε₁ ω) * u'₀ 0 ≠ 0) (hμ₀ : 0 < μ₀) (hω : 0 < ω)
    (hu₀_pos : 0 < ∫ x in Iic (0 : ℝ), u₀ x ^ 2) (hdE₀_nonpos : ∀ x ∈ Iic (0 : ℝ), dE₀ x ≤ 0) :
    Tendsto dZm (𝓝[>] 0) (𝓝 ((-2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u₀ x ^ 2) +
        ∫ x in Iic (0 : ℝ), u'₀ x ^ 2 * dE₀ x) / ((1 / ε₁ ω) * u'₀ 0) ^ 2)) ∧
      (-2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u₀ x ^ 2) +
        ∫ x in Iic (0 : ℝ), u'₀ x ^ 2 * dE₀ x) / ((1 / ε₁ ω) * u'₀ 0) ^ 2 < 0 ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), dZm δ < 0 :=
  tendsto_deriv_perturbedImpedance_aux (Iic 0) measurableSet_Iic ε₁ f₁ u_pert u'_pert dZm
    dE_pert u₀ u'₀ dE₀ μ₀ ω (hderiv.mono fun _ h ↦ h.2) hu_meas hu_lim g₁ hg₁_int hu_bound
    hdE_meas hdE_lim g₂ hg₂_int hdE_bound hu'0_lim hden₀_ne hμ₀ hω hu₀_pos hdE₀_nonpos

/-- End-to-end asymptotic `δ → 0⁺` derivative limit for `Z̃⁺` derived directly from the
perturbed Helmholtz PDE, its frequency-differentiated equation, `0 ≤ ∂_ω ε(x, ω)`, asymptotic
decay of `𝒲̃` as `x → +∞`, and dominated convergence. -/
theorem tendsto_deriv_perturbedImpedancePlus_lt_zero_of_helmholtz
    (ε f : ℝ → ℝ → ℝ) (dε df : ℝ → ℝ) (ε₁ f₁ : ℝ → ℝ)
    (u_pert u'_pert : ℝ → ℝ → ℝ → ℝ) (ϕ_pert ϕ'_pert : ℝ → ℝ → ℝ)
    (u₀ u'₀ : ℝ → ℝ) (μ₀ ω : ℝ) (hμ₀ : 0 < μ₀) (hω : 0 < ω)
    (hu_cont_x : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 ω, ContinuousAt (fun x ↦ u_pert δ x w) 0)
    (hu'_cont_x : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 ω, ContinuousAt (fun x ↦ u'_pert δ x w) 0)
    (hε_match : ∀ᶠ w in 𝓝 ω, ε 0 w = ε₁ w) (hf_match : ∀ᶠ w in 𝓝 ω, f 0 w = f₁ w)
    (hε_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (ε x) (dε x) ω)
    (hf_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (f x) (df x) ω)
    (hε_ne : ∀ x ∈ Ici (0 : ℝ), ε x ω ≠ 0) (hdε_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ dε x)
    (hε_tilde_ne : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ici (0 : ℝ), perturbedPermittivity ε f δ x ω ≠ 0)
    (hu_deriv_w : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun w ↦ u_pert δ x w) (ϕ_pert δ x) ω)
    (hu'_deriv_w : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun w ↦ u'_pert δ x w) (ϕ'_pert δ x) ω)
    (hu_deriv_x : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ u_pert δ y ω) (u'_pert δ x ω) x)
    (hϕ_deriv_x : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ ϕ_pert δ y) (ϕ'_pert δ x) x)
    (hhelm : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ (1 / perturbedPermittivity ε f δ y ω) * u'_pert δ y ω)
        (-μ₀ * ω ^ 2 * u_pert δ x ω) x)
    (hhelm_deriv : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ (-(dε y + δ * df y) / perturbedPermittivity ε f δ y ω ^ 2) *
          u'_pert δ y ω + (1 / perturbedPermittivity ε f δ y ω) * ϕ'_pert δ y)
        (-2 * μ₀ * ω * u_pert δ x ω - μ₀ * ω ^ 2 * ϕ_pert δ x) x)
    (hW_cont : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ContinuousWithinAt
      (perturbedWronskian (fun y ↦ 1 / perturbedPermittivity ε f δ y ω)
        (fun y ↦ -(dε y + δ * df y) / perturbedPermittivity ε f δ y ω ^ 2)
        (fun y ↦ u_pert δ y ω) (fun y ↦ u'_pert δ y ω) (ϕ_pert δ) (ϕ'_pert δ)) (Ici 0) 0)
    (hW_tendsto : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Tendsto
      (perturbedWronskian (fun y ↦ 1 / perturbedPermittivity ε f δ y ω)
        (fun y ↦ -(dε y + δ * df y) / perturbedPermittivity ε f δ y ω ^ 2)
        (fun y ↦ u_pert δ y ω) (fun y ↦ u'_pert δ y ω) (ϕ_pert δ) (ϕ'_pert δ)) atTop (𝓝 0))
    (hu_int : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IntegrableOn (fun x ↦ u_pert δ x ω ^ 2) (Ioi 0))
    (hdE_int : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IntegrableOn
      (fun x ↦ u'_pert δ x ω ^ 2 * (-(dε x + δ * df x) / perturbedPermittivity ε f δ x ω ^ 2))
      (Ioi 0))
    (hu_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ u_pert δ x ω ^ 2) (volume.restrict (Ioi 0)))
    (hu_lim : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      Tendsto (fun δ ↦ u_pert δ x ω) (𝓝[>] 0) (𝓝 (u₀ x)))
    (g₁ : ℝ → ℝ) (hg₁_int : IntegrableOn g₁ (Ioi 0))
    (hu_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      ‖u_pert δ x ω ^ 2‖ ≤ g₁ x)
    (hdE_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ u'_pert δ x ω ^ 2 * (-(dε x + δ * df x) / perturbedPermittivity ε f δ x ω ^ 2))
      (volume.restrict (Ioi 0)))
    (hu'_lim : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      Tendsto (fun δ ↦ u'_pert δ x ω) (𝓝[>] 0) (𝓝 (u'₀ x)))
    (g₂ : ℝ → ℝ) (hg₂_int : IntegrableOn g₂ (Ioi 0))
    (hdE_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      ‖u'_pert δ x ω ^ 2 * (-(dε x + δ * df x) / perturbedPermittivity ε f δ x ω ^ 2)‖ ≤ g₂ x)
    (hu'0_lim : Tendsto (fun δ ↦ u'_pert δ 0 ω) (𝓝[>] 0) (𝓝 (u'₀ 0)))
    (hu'0_ne : u'₀ 0 ≠ 0) (hu₀_pos : 0 < ∫ x in Ioi (0 : ℝ), u₀ x ^ 2) :
    Tendsto (fun δ ↦ deriv (fun w ↦ perturbedImpedancePlus ε₁ f₁ δ
        (fun x ↦ u_pert δ x w) (fun x ↦ u'_pert δ x w) 0 w) ω) (𝓝[>] 0)
      (𝓝 ((-2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u₀ x ^ 2) +
          ∫ x in Ioi (0 : ℝ), u'₀ x ^ 2 * (-dε x / ε x ω ^ 2)) / ((1 / ε₁ ω) * u'₀ 0) ^ 2)) ∧
    (-2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u₀ x ^ 2) +
        ∫ x in Ioi (0 : ℝ), u'₀ x ^ 2 * (-dε x / ε x ω ^ 2)) / ((1 / ε₁ ω) * u'₀ 0) ^ 2 < 0 ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ dZp : ℝ, HasDerivAt
      (fun w ↦ perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u_pert δ x w) (fun x ↦ u'_pert δ x w) 0 w)
      dZp ω ∧ dZp < 0 := by
  let dE_pert : ℝ → ℝ → ℝ := fun δ x ↦ -(dε x + δ * df x) / perturbedPermittivity ε f δ x ω ^ 2
  let dZp : ℝ → ℝ := fun δ ↦ (-2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u_pert δ x ω ^ 2) +
      ∫ x in Ioi (0 : ℝ), u'_pert δ x ω ^ 2 * dE_pert δ x) /
    ((1 / (ε₁ ω + δ * f₁ ω)) * u'_pert δ 0 ω) ^ 2
  have hε₁_ne : ε₁ ω ≠ 0 := hε_match.self_of_nhds ▸ hε_ne 0 (mem_Ici.mpr le_rfl)
  have hden₀_ne : (1 / ε₁ ω) * u'₀ 0 ≠ 0 := mul_ne_zero (one_div_ne_zero hε₁_ne) hu'0_ne
  have heps_ne : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ε₁ ω + δ * f₁ ω ≠ 0 := by
    have hcont : Continuous (fun δ : ℝ ↦ ε₁ ω + δ * f₁ ω) := by fun_prop
    have hlim : Tendsto (fun δ : ℝ ↦ ε₁ ω + δ * f₁ ω) (𝓝[>] 0) (𝓝 (ε₁ ω)) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.eventually_ne hε₁_ne
  have hderiv_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasDerivAt (fun w ↦ perturbedImpedancePlus ε₁ f₁ δ
        (fun x ↦ u_pert δ x w) (fun x ↦ u'_pert δ x w) 0 w) (dZp δ) ω ∧
      dZp δ = (-2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u_pert δ x ω ^ 2) +
          ∫ x in Ioi (0 : ℝ), u'_pert δ x ω ^ 2 * dE_pert δ x) /
        ((1 / (ε₁ ω + δ * f₁ ω)) * u'_pert δ 0 ω) ^ 2 := by
    filter_upwards [hu_cont_x, hu'_cont_x, hε_tilde_ne, hu_deriv_w, hu'_deriv_w,
      hu_deriv_x, hϕ_deriv_x, hhelm, hhelm_deriv, hW_cont, hW_tendsto,
      hu_int, hdE_int, heps_ne, hu'0_lim.eventually_ne hu'0_ne] with
      δ huc hu'c hεne hudw hu'dw hudx hϕdx hh hhd hWc hWt hui hdEi heps hu'0ne
    refine ⟨?_, rfl⟩
    have heq : ∀ᶠ w in 𝓝 ω, perturbedImpedancePlus ε₁ f₁ δ
        (fun x ↦ u_pert δ x w) (fun x ↦ u'_pert δ x w) 0 w =
        u_pert δ 0 w / ((1 / (ε₁ w + δ * f₁ w)) * u'_pert δ 0 w) := by
      filter_upwards [huc, hu'c] with w hwu hwu'
      exact perturbedImpedancePlus_eq_div_of_continuousAt ε₁ f₁ δ _ _ w hwu hwu'
    have hE0 : 1 / perturbedPermittivity ε f δ 0 ω = 1 / (ε₁ ω + δ * f₁ ω) := by
      rw [perturbedPermittivity_apply, hε_match.self_of_nhds, hf_match.self_of_nhds]
    have hden := hasDerivAt_interface_flux_denom
      (dε := fun x _ ↦ dε x) (df := fun x _ ↦ df x) (u' := u'_pert δ)
      (ϕ' := fun x _ ↦ ϕ'_pert δ x) hε_match hf_match
      (hε_deriv 0 (mem_Ici.mpr le_rfl)) (hf_deriv 0 (mem_Ici.mpr le_rfl))
      (hεne 0 (mem_Ici.mpr le_rfl)) (hu'dw 0 (mem_Ici.mpr le_rfl))
    refine hasDerivAt_perturbedImpedancePlus_eq_integral ε₁ f₁ δ (u_pert δ) (u'_pert δ)
      (fun y ↦ 1 / perturbedPermittivity ε f δ y ω) (dE_pert δ) (ϕ_pert δ) (ϕ'_pert δ)
      μ₀ ω heq hE0 (mul_ne_zero (one_div_ne_zero heps) hu'0ne) (hudw 0 (mem_Ici.mpr le_rfl)) hden
      (fun x hx ↦ hasDerivAt_perturbedWronskian (hudx x hx) (hϕdx x hx) (hh x hx) (hhd x hx))
      hWc hWt hui hdEi
  have hdE_lim : ∀ᵐ x ∂(volume.restrict (Ioi 0)), Tendsto
      (fun δ ↦ u'_pert δ x ω ^ 2 * dE_pert δ x) (𝓝[>] 0)
      (𝓝 (u'₀ x ^ 2 * (-dε x / ε x ω ^ 2))) := by
    filter_upwards [hu'_lim, ae_restrict_mem measurableSet_Ioi] with x hxu' hx
    have hinv_t := (@tendsto_deriv_inv_perturbedPermittivity ε f x ω (dε x) (df x)
      (hε_ne x (le_of_lt hx)) (hdε_nonneg x hx)).1.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact (hxu'.pow 2).mul hinv_t
  obtain ⟨hlim, hneg, hev_neg⟩ := tendsto_deriv_perturbedImpedancePlus_lt_zero ε₁ f₁
    u_pert u'_pert dZp dE_pert u₀ u'₀ (fun x ↦ -dε x / ε x ω ^ 2) μ₀ ω hderiv_ev hu_meas
    (hu_lim.mono fun x hx ↦ hx.pow 2) g₁ hg₁_int hu_bound hdE_meas hdE_lim g₂ hg₂_int
    hdE_bound hu'0_lim hden₀_ne hμ₀ hω hu₀_pos fun x hx ↦
    (@tendsto_deriv_inv_perturbedPermittivity ε f x ω (dε x) (df x)
      (hε_ne x (le_of_lt hx)) (hdε_nonneg x hx)).2
  refine ⟨hlim.congr' (hderiv_ev.mono fun δ hδ ↦ hδ.1.deriv.symm), hneg, ?_⟩
  filter_upwards [hderiv_ev, hev_neg] with δ hδ hlt
  exact ⟨dZp δ, hδ.1, hlt⟩

/-- End-to-end asymptotic `δ → 0⁺` derivative limit for `Z̃⁻` derived directly from the
perturbed Helmholtz PDE, its frequency-differentiated equation, `0 ≤ ∂_ω ε(x, ω)`, asymptotic
decay of `𝒲̃` as `x → -∞`, and dominated convergence. -/
theorem tendsto_deriv_perturbedImpedanceMinus_lt_zero_of_helmholtz
    (ε f : ℝ → ℝ → ℝ) (dε df : ℝ → ℝ) (ε₁ f₁ : ℝ → ℝ)
    (u_pert u'_pert : ℝ → ℝ → ℝ → ℝ) (ϕ_pert ϕ'_pert : ℝ → ℝ → ℝ)
    (u₀ u'₀ : ℝ → ℝ) (μ₀ ω : ℝ) (hμ₀ : 0 < μ₀) (hω : 0 < ω)
    (hu_cont_x : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 ω, ContinuousAt (fun x ↦ u_pert δ x w) 0)
    (hu'_cont_x : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 ω, ContinuousAt (fun x ↦ u'_pert δ x w) 0)
    (hε_match : ∀ᶠ w in 𝓝 ω, ε 0 w = ε₁ w) (hf_match : ∀ᶠ w in 𝓝 ω, f 0 w = f₁ w)
    (hε_deriv : ∀ x ∈ Iic (0 : ℝ), HasDerivAt (ε x) (dε x) ω)
    (hf_deriv : ∀ x ∈ Iic (0 : ℝ), HasDerivAt (f x) (df x) ω)
    (hε_ne : ∀ x ∈ Iic (0 : ℝ), ε x ω ≠ 0) (hdε_nonneg : ∀ x ∈ Iic (0 : ℝ), 0 ≤ dε x)
    (hε_tilde_ne : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Iic (0 : ℝ), perturbedPermittivity ε f δ x ω ≠ 0)
    (hu_deriv_w : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Iic (0 : ℝ),
      HasDerivAt (fun w ↦ u_pert δ x w) (ϕ_pert δ x) ω)
    (hu'_deriv_w : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Iic (0 : ℝ),
      HasDerivAt (fun w ↦ u'_pert δ x w) (ϕ'_pert δ x) ω)
    (hu_deriv_x : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (fun y ↦ u_pert δ y ω) (u'_pert δ x ω) x)
    (hϕ_deriv_x : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (fun y ↦ ϕ_pert δ y) (ϕ'_pert δ x) x)
    (hhelm : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (fun y ↦ (1 / perturbedPermittivity ε f δ y ω) * u'_pert δ y ω)
        (-μ₀ * ω ^ 2 * u_pert δ x ω) x)
    (hhelm_deriv : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (fun y ↦ (-(dε y + δ * df y) / perturbedPermittivity ε f δ y ω ^ 2) *
          u'_pert δ y ω + (1 / perturbedPermittivity ε f δ y ω) * ϕ'_pert δ y)
        (-2 * μ₀ * ω * u_pert δ x ω - μ₀ * ω ^ 2 * ϕ_pert δ x) x)
    (hW_cont : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ContinuousWithinAt
      (perturbedWronskian (fun y ↦ 1 / perturbedPermittivity ε f δ y ω)
        (fun y ↦ -(dε y + δ * df y) / perturbedPermittivity ε f δ y ω ^ 2)
        (fun y ↦ u_pert δ y ω) (fun y ↦ u'_pert δ y ω) (ϕ_pert δ) (ϕ'_pert δ)) (Iic 0) 0)
    (hW_tendsto : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Tendsto
      (perturbedWronskian (fun y ↦ 1 / perturbedPermittivity ε f δ y ω)
        (fun y ↦ -(dε y + δ * df y) / perturbedPermittivity ε f δ y ω ^ 2)
        (fun y ↦ u_pert δ y ω) (fun y ↦ u'_pert δ y ω) (ϕ_pert δ) (ϕ'_pert δ)) atBot (𝓝 0))
    (hu_int : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IntegrableOn (fun x ↦ u_pert δ x ω ^ 2) (Iic 0))
    (hdE_int : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IntegrableOn
      (fun x ↦ u'_pert δ x ω ^ 2 * (-(dε x + δ * df x) / perturbedPermittivity ε f δ x ω ^ 2))
      (Iic 0))
    (hu_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ u_pert δ x ω ^ 2) (volume.restrict (Iic 0)))
    (hu_lim : ∀ᵐ x ∂(volume.restrict (Iic 0)),
      Tendsto (fun δ ↦ u_pert δ x ω) (𝓝[>] 0) (𝓝 (u₀ x)))
    (g₁ : ℝ → ℝ) (hg₁_int : IntegrableOn g₁ (Iic 0))
    (hu_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(volume.restrict (Iic 0)),
      ‖u_pert δ x ω ^ 2‖ ≤ g₁ x)
    (hdE_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ u'_pert δ x ω ^ 2 * (-(dε x + δ * df x) / perturbedPermittivity ε f δ x ω ^ 2))
      (volume.restrict (Iic 0)))
    (hu'_lim : ∀ᵐ x ∂(volume.restrict (Iic 0)),
      Tendsto (fun δ ↦ u'_pert δ x ω) (𝓝[>] 0) (𝓝 (u'₀ x)))
    (g₂ : ℝ → ℝ) (hg₂_int : IntegrableOn g₂ (Iic 0))
    (hdE_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(volume.restrict (Iic 0)),
      ‖u'_pert δ x ω ^ 2 * (-(dε x + δ * df x) / perturbedPermittivity ε f δ x ω ^ 2)‖ ≤ g₂ x)
    (hu'0_lim : Tendsto (fun δ ↦ u'_pert δ 0 ω) (𝓝[>] 0) (𝓝 (u'₀ 0)))
    (hu'0_ne : u'₀ 0 ≠ 0) (hu₀_pos : 0 < ∫ x in Iic (0 : ℝ), u₀ x ^ 2) :
    Tendsto (fun δ ↦ deriv (fun w ↦ perturbedImpedanceMinus ε₁ f₁ δ
        (fun x ↦ u_pert δ x w) (fun x ↦ u'_pert δ x w) 0 w) ω) (𝓝[>] 0)
      (𝓝 ((-2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u₀ x ^ 2) +
          ∫ x in Iic (0 : ℝ), u'₀ x ^ 2 * (-dε x / ε x ω ^ 2)) / ((1 / ε₁ ω) * u'₀ 0) ^ 2)) ∧
    (-2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u₀ x ^ 2) +
        ∫ x in Iic (0 : ℝ), u'₀ x ^ 2 * (-dε x / ε x ω ^ 2)) / ((1 / ε₁ ω) * u'₀ 0) ^ 2 < 0 ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ dZm : ℝ, HasDerivAt
      (fun w ↦ perturbedImpedanceMinus ε₁ f₁ δ
        (fun x ↦ u_pert δ x w) (fun x ↦ u'_pert δ x w) 0 w)
      dZm ω ∧ dZm < 0 := by
  let dE_pert : ℝ → ℝ → ℝ := fun δ x ↦ -(dε x + δ * df x) / perturbedPermittivity ε f δ x ω ^ 2
  let dZm : ℝ → ℝ := fun δ ↦ (-2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u_pert δ x ω ^ 2) +
      ∫ x in Iic (0 : ℝ), u'_pert δ x ω ^ 2 * dE_pert δ x) /
    ((1 / (ε₁ ω + δ * f₁ ω)) * u'_pert δ 0 ω) ^ 2
  have hε₁_ne : ε₁ ω ≠ 0 := hε_match.self_of_nhds ▸ hε_ne 0 (mem_Iic.mpr le_rfl)
  have hden₀_ne : (1 / ε₁ ω) * u'₀ 0 ≠ 0 := mul_ne_zero (one_div_ne_zero hε₁_ne) hu'0_ne
  have heps_ne : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ε₁ ω + δ * f₁ ω ≠ 0 := by
    have hcont : Continuous (fun δ : ℝ ↦ ε₁ ω + δ * f₁ ω) := by fun_prop
    have hlim : Tendsto (fun δ : ℝ ↦ ε₁ ω + δ * f₁ ω) (𝓝[>] 0) (𝓝 (ε₁ ω)) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.eventually_ne hε₁_ne
  have hderiv_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasDerivAt (fun w ↦ perturbedImpedanceMinus ε₁ f₁ δ
        (fun x ↦ u_pert δ x w) (fun x ↦ u'_pert δ x w) 0 w) (dZm δ) ω ∧
      dZm δ = (-2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u_pert δ x ω ^ 2) +
          ∫ x in Iic (0 : ℝ), u'_pert δ x ω ^ 2 * dE_pert δ x) /
        ((1 / (ε₁ ω + δ * f₁ ω)) * u'_pert δ 0 ω) ^ 2 := by
    filter_upwards [hu_cont_x, hu'_cont_x, hε_tilde_ne, hu_deriv_w, hu'_deriv_w,
      hu_deriv_x, hϕ_deriv_x, hhelm, hhelm_deriv, hW_cont, hW_tendsto,
      hu_int, hdE_int, heps_ne, hu'0_lim.eventually_ne hu'0_ne] with
      δ huc hu'c hεne hudw hu'dw hudx hϕdx hh hhd hWc hWt hui hdEi heps hu'0ne
    refine ⟨?_, rfl⟩
    have heq : ∀ᶠ w in 𝓝 ω, perturbedImpedanceMinus ε₁ f₁ δ
        (fun x ↦ u_pert δ x w) (fun x ↦ u'_pert δ x w) 0 w =
        -(u_pert δ 0 w / ((1 / (ε₁ w + δ * f₁ w)) * u'_pert δ 0 w)) := by
      filter_upwards [huc, hu'c] with w hwu hwu'
      exact perturbedImpedanceMinus_eq_neg_div_of_continuousAt ε₁ f₁ δ _ _ w hwu hwu'
    have hE0 : 1 / perturbedPermittivity ε f δ 0 ω = 1 / (ε₁ ω + δ * f₁ ω) := by
      rw [perturbedPermittivity_apply, hε_match.self_of_nhds, hf_match.self_of_nhds]
    have hden := hasDerivAt_interface_flux_denom
      (dε := fun x _ ↦ dε x) (df := fun x _ ↦ df x) (u' := u'_pert δ)
      (ϕ' := fun x _ ↦ ϕ'_pert δ x) hε_match hf_match
      (hε_deriv 0 (mem_Iic.mpr le_rfl)) (hf_deriv 0 (mem_Iic.mpr le_rfl))
      (hεne 0 (mem_Iic.mpr le_rfl)) (hu'dw 0 (mem_Iic.mpr le_rfl))
    refine hasDerivAt_perturbedImpedanceMinus_eq_integral ε₁ f₁ δ (u_pert δ) (u'_pert δ)
      (fun y ↦ 1 / perturbedPermittivity ε f δ y ω) (dE_pert δ) (ϕ_pert δ) (ϕ'_pert δ)
      μ₀ ω heq hE0 (mul_ne_zero (one_div_ne_zero heps) hu'0ne) (hudw 0 (mem_Iic.mpr le_rfl)) hden
      (fun x hx ↦ hasDerivAt_perturbedWronskian (hudx x hx) (hϕdx x hx) (hh x hx) (hhd x hx))
      hWc hWt hui hdEi
  have hdE_lim : ∀ᵐ x ∂(volume.restrict (Iic 0)), Tendsto
      (fun δ ↦ u'_pert δ x ω ^ 2 * dE_pert δ x) (𝓝[>] 0)
      (𝓝 (u'₀ x ^ 2 * (-dε x / ε x ω ^ 2))) := by
    filter_upwards [hu'_lim, ae_restrict_mem measurableSet_Iic] with x hxu' hx
    have hinv_t := (@tendsto_deriv_inv_perturbedPermittivity ε f x ω (dε x) (df x)
      (hε_ne x hx) (hdε_nonneg x hx)).1.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact (hxu'.pow 2).mul hinv_t
  obtain ⟨hlim, hneg, hev_neg⟩ := tendsto_deriv_perturbedImpedanceMinus_lt_zero ε₁ f₁
    u_pert u'_pert dZm dE_pert u₀ u'₀ (fun x ↦ -dε x / ε x ω ^ 2) μ₀ ω hderiv_ev hu_meas
    (hu_lim.mono fun x hx ↦ hx.pow 2) g₁ hg₁_int hu_bound hdE_meas hdE_lim g₂ hg₂_int
    hdE_bound hu'0_lim hden₀_ne hμ₀ hω hu₀_pos fun x hx ↦
    (@tendsto_deriv_inv_perturbedPermittivity ε f x ω (dε x) (df x)
      (hε_ne x hx) (hdε_nonneg x hx)).2
  refine ⟨hlim.congr' (hderiv_ev.mono fun δ hδ ↦ hδ.1.deriv.symm), hneg, ?_⟩
  filter_upwards [hderiv_ev, hev_neg] with δ hδ hlt
  exact ⟨dZm δ, hδ.1, hlt⟩

/-! ### Root and Interface-Mode Convergence -/

/-- Root convergence for strictly anti-monotone impedance matching conditions: if `F` is jointly
continuous on `I × [a, b]` with `I ∈ 𝓝[≥] 0`, `F 0` is strictly anti-monotone on `[a, b]` with
unique interior root `ω₀ ∈ (a, b)`, and `ω_pert δ ∈ [a, b]` solves `F δ (ω_pert δ) = 0` near
`δ = 0⁺`, then `ω_pert δ → ω₀` as `δ → 0⁺`. -/
theorem tendsto_root_of_strictAntiOn_zero {F : ℝ → ℝ → ℝ} {I : Set ℝ} {a b ω₀ : ℝ}
    {ω_pert : ℝ → ℝ} (hI : I ∈ 𝓝[≥] (0 : ℝ))
    (hF_cont : ContinuousOn (Function.uncurry F) (I ×ˢ Icc a b))
    (hF0_anti : StrictAntiOn (F 0) (Icc a b)) (hω₀_mem : ω₀ ∈ Ioo a b) (hF0_zero : F 0 ω₀ = 0)
    (hω_mem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ω_pert δ ∈ Icc a b)
    (hF_zero : ∀ᶠ δ in 𝓝[>] (0 : ℝ), F δ (ω_pert δ) = 0) :
    Tendsto ω_pert (𝓝[>] 0) (𝓝 ω₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨haω₀, hω₀b⟩ := hω₀_mem
  set ε₁ : ℝ := min (ε / 2) (min ((ω₀ - a) / 2) ((b - ω₀) / 2))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (half_pos hε) (lt_min (half_pos (sub_pos.mpr haω₀)) (half_pos (sub_pos.mpr hω₀b)))
  have hε₁_lt_ε : ε₁ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have h0I : (0 : ℝ) ∈ I := mem_of_mem_nhdsWithin (mem_Ici.mpr le_rfl) hI
  set K₁ : Set ℝ := Icc a (ω₀ - ε₁)
  set K₂ : Set ℝ := Icc (ω₀ + ε₁) b
  have hK₁_sub : K₁ ⊆ Icc a b := Icc_subset_Icc_right (by linarith)
  have hK₂_sub : K₂ ⊆ Icc a b := Icc_subset_Icc_left (by linarith)
  have hpos_on_K₁ : ∀ ω ∈ K₁, 0 < F 0 ω := fun ω hω ↦ by
    calc (0 : ℝ) = F 0 ω₀ := hF0_zero.symm
      _ < F 0 ω := hF0_anti (hK₁_sub hω) ⟨haω₀.le, hω₀b.le⟩ (lt_of_le_of_lt hω.2 (by linarith))
  have hneg_on_K₂ : ∀ ω ∈ K₂, F 0 ω < 0 := fun ω hω ↦ by
    calc F 0 ω < F 0 ω₀ :=
        hF0_anti ⟨haω₀.le, hω₀b.le⟩ (hK₂_sub hω) (lt_of_lt_of_le (by linarith) hω.1)
      _ = 0 := hF0_zero
  have htube₁ : ∃ U₁ ∈ 𝓝[I] (0 : ℝ), ∀ δ ∈ U₁, ∀ ω ∈ K₁, 0 < F δ ω := by
    have hopen₁ : (Function.uncurry F) ⁻¹' Ioi 0 ∈ 𝓝ˢ[I ×ˢ K₁] (({0} : Set ℝ) ×ˢ K₁) := by
      rw [mem_nhdsSetWithin_iff_forall]
      rintro ⟨d, ω⟩ ⟨hd, hω⟩
      simp only [mem_singleton_iff] at hd; subst hd
      exact ((hF_cont (0, ω) ⟨h0I, hK₁_sub hω⟩).mono
        (prod_mono_right hK₁_sub)).preimage_mem_nhdsWithin (Ioi_mem_nhds (hpos_on_K₁ ω hω))
    obtain ⟨U₁, hU₁, hsub₁⟩ := generalized_tube_lemma_left isCompact_singleton isCompact_Icc hopen₁
    rw [nhdsSetWithin_singleton] at hU₁
    exact ⟨U₁, hU₁, fun δ hδ ω hω ↦ show 0 < F δ ω from hsub₁ (mk_mem_prod hδ hω)⟩
  have htube₂ : ∃ U₂ ∈ 𝓝[I] (0 : ℝ), ∀ δ ∈ U₂, ∀ ω ∈ K₂, F δ ω < 0 := by
    have hopen₂ : (Function.uncurry F) ⁻¹' Iio 0 ∈ 𝓝ˢ[I ×ˢ K₂] (({0} : Set ℝ) ×ˢ K₂) := by
      rw [mem_nhdsSetWithin_iff_forall]
      rintro ⟨d, ω⟩ ⟨hd, hω⟩
      simp only [mem_singleton_iff] at hd; subst hd
      exact ((hF_cont (0, ω) ⟨h0I, hK₂_sub hω⟩).mono
        (prod_mono_right hK₂_sub)).preimage_mem_nhdsWithin (Iio_mem_nhds (hneg_on_K₂ ω hω))
    obtain ⟨U₂, hU₂, hsub₂⟩ := generalized_tube_lemma_left isCompact_singleton isCompact_Icc hopen₂
    rw [nhdsSetWithin_singleton] at hU₂
    exact ⟨U₂, hU₂, fun δ hδ ω hω ↦ show F δ ω < 0 from hsub₂ (mk_mem_prod hδ hω)⟩
  obtain ⟨U₁, hU₁, hF_pos₁⟩ := htube₁
  obtain ⟨U₂, hU₂, hF_neg₂⟩ := htube₂
  have hnhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[I] 0 :=
    le_inf nhdsWithin_le_nhds
      (le_trans (nhdsWithin_mono 0 Ioi_subset_Ici_self) (le_principal_iff.mpr hI))
  filter_upwards [hnhds_le hU₁, hnhds_le hU₂, hω_mem, hF_zero] with δ hδ₁ hδ₂ hmem hzero
  have hgt : ω₀ - ε₁ < ω_pert δ := by
    by_contra! hle
    exact ne_of_gt (hF_pos₁ δ hδ₁ (ω_pert δ) ⟨hmem.1, hle⟩) hzero
  have hlt : ω_pert δ < ω₀ + ε₁ := by
    by_contra! hge
    exact ne_of_lt (hF_neg₂ δ hδ₂ (ω_pert δ) ⟨hge, hmem.2⟩) hzero
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private theorem tendsto_mat2_mulVec {α : Type*} {l : Filter α}
    {M : α → Matrix (Fin 2) (Fin 2) ℝ} {M₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {v : α → Fin 2 → ℝ} {v₀ : Fin 2 → ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a ↦ M a *ᵥ v a) l (𝓝 (M₀ *ᵥ v₀)) := by
  rw [tendsto_pi_nhds] at hv ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i)) 0).mul (hv 0)).add
    (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i)) 1).mul (hv 1))

private theorem tendsto_mat2_mul {α : Type*} {l : Filter α}
    {A B : α → Matrix (Fin 2) (Fin 2) ℝ} {A₀ B₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun a ↦ A a * B a) l (𝓝 (A₀ * B₀)) :=
  hA.mul hB

/-- Convergence of forward transfer-matrix states `y_δ(n) → y(n)` for every `n : ℕ` whenever
each segment transfer matrix `M_i(δ) → M_i(0)` and initial data `y_δ(0) → y(0)`. -/
theorem tendsto_propagateForward {α : Type*} {l : Filter α}
    {M : α → ℕ → Matrix (Fin 2) (Fin 2) ℝ} {M₀ : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {y₀ : α → Fin 2 → ℝ} {y₀_lim : Fin 2 → ℝ}
    (hM : ∀ i : ℕ, Tendsto (fun a ↦ M a i) l (𝓝 (M₀ i)))
    (hy₀ : Tendsto y₀ l (𝓝 y₀_lim)) (n : ℕ) :
    Tendsto (fun a ↦ propagateForward (M a) (y₀ a) n) l (𝓝 (propagateForward M₀ y₀_lim n)) := by
  induction n with
  | zero => simpa using hy₀
  | succ n ih => simp_rw [propagateForward_succ]; exact tendsto_mat2_mulVec (hM n) ih

/-- Convergence of backward transfer-matrix states `y_δ(-n) → y(-n)` for every `n : ℕ` whenever
each segment transfer matrix `M_i(δ) → M_i(0)` and initial data `y_δ(0) → y(0)`. -/
theorem tendsto_propagateBackward {α : Type*} {l : Filter α}
    {M : α → ℕ → Matrix (Fin 2) (Fin 2) ℝ} {M₀ : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {y₀ : α → Fin 2 → ℝ} {y₀_lim : Fin 2 → ℝ}
    (hM : ∀ i : ℕ, Tendsto (fun a ↦ M a i) l (𝓝 (M₀ i)))
    (hy₀ : Tendsto y₀ l (𝓝 y₀_lim)) (n : ℕ) :
    Tendsto (fun a ↦ propagateBackward (M a) (y₀ a) n) l (𝓝 (propagateBackward M₀ y₀_lim n)) := by
  induction n with
  | zero => simpa using hy₀
  | succ n ih =>
    simp_rw [propagateBackward_succ]
    exact tendsto_mat2_mulVec
      (tendsto_mat2_mul (tendsto_mat2_mul tendsto_const_nhds (hM n)) tendsto_const_nhds) ih

/-- Under permittivity perturbations, if the matching condition `F(δ, ω) := Z̃⁻_δ(ω) + Z̃⁺_δ(ω)`
is jointly continuous with `F(0, ·)` strictly decreasing and vanishing at `ω₀ ∈ (a, b)`, and the
perturbed segment matrices and initial data depend continuously on `(δ, ω)`, then as `δ → 0⁺`
the perturbed eigenfrequency `ω_δ → ω₀` and the propagated interface mode states converge
(`lim_{δ → 0} u_δ = u`) on both half-lines. -/
theorem tendsto_perm_perturbed_mode {F : ℝ → ℝ → ℝ} {I : Set ℝ} {a b ω₀ : ℝ} {ω_pert : ℝ → ℝ}
    {M_right M_left : ℝ → ℝ → ℕ → Matrix (Fin 2) (Fin 2) ℝ} {y₀ : ℝ → ℝ → Fin 2 → ℝ}
    (hI : I ∈ 𝓝[≥] (0 : ℝ)) (hF_cont : ContinuousOn (Function.uncurry F) (I ×ˢ Icc a b))
    (hF0_anti : StrictAntiOn (F 0) (Icc a b)) (hω₀_mem : ω₀ ∈ Ioo a b) (hF0_zero : F 0 ω₀ = 0)
    (hω_mem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ω_pert δ ∈ Icc a b)
    (hF_zero : ∀ᶠ δ in 𝓝[>] (0 : ℝ), F δ (ω_pert δ) = 0)
    (hMR_cont : ∀ i : ℕ, ContinuousAt (fun p : ℝ × ℝ ↦ M_right p.1 p.2 i) (0, ω₀))
    (hML_cont : ∀ i : ℕ, ContinuousAt (fun p : ℝ × ℝ ↦ M_left p.1 p.2 i) (0, ω₀))
    (hy₀_cont : ContinuousAt (fun p : ℝ × ℝ ↦ y₀ p.1 p.2) (0, ω₀)) :
    Tendsto ω_pert (𝓝[>] 0) (𝓝 ω₀) ∧
      (∀ n : ℕ, Tendsto
        (fun δ ↦ propagateForward (M_right δ (ω_pert δ)) (y₀ δ (ω_pert δ)) n)
        (𝓝[>] 0) (𝓝 (propagateForward (M_right 0 ω₀) (y₀ 0 ω₀) n))) ∧
      (∀ n : ℕ, Tendsto
        (fun δ ↦ propagateBackward (M_left δ (ω_pert δ)) (y₀ δ (ω_pert δ)) n)
        (𝓝[>] 0) (𝓝 (propagateBackward (M_left 0 ω₀) (y₀ 0 ω₀) n))) := by
  have hω := tendsto_root_of_strictAntiOn_zero hI hF_cont hF0_anti hω₀_mem hF0_zero hω_mem hF_zero
  have hpair : Tendsto (fun δ : ℝ ↦ (δ, ω_pert δ)) (𝓝[>] 0) (𝓝 (0, ω₀)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hω
  exact ⟨hω,
    fun n ↦ tendsto_propagateForward (fun i ↦ (hMR_cont i).tendsto.comp hpair)
      (hy₀_cont.tendsto.comp hpair) n,
    fun n ↦ tendsto_propagateBackward (fun i ↦ (hML_cont i).tendsto.comp hpair)
      (hy₀_cont.tendsto.comp hpair) n⟩

/-! ### Spatial Interior Segment Convergence -/

/-- Spatial interior segment convergence of flux-coordinate transfer states: inside any homogeneous
segment of length `x`, if `ε_pert → ε₀ ≠ 0`, `k_pert → k₀ ≠ 0`, and initial flux states
`y₀ → y₀_lim`, then
`fluxSegmentMatrix x (ε_pert a) (k_pert a) *ᵥ y₀ a → fluxSegmentMatrix x ε₀ k₀ *ᵥ y₀_lim`. -/
theorem tendsto_perm_perturbed_flux_state {α : Type*} {l : Filter α} (x : ℝ)
    {ε_pert k_pert : α → ℝ} {y₀ : α → Fin 2 → ℝ} {ε₀ k₀ : ℝ} {y₀_lim : Fin 2 → ℝ}
    (hε₀ : ε₀ ≠ 0) (hk₀ : k₀ ≠ 0) (hε : Tendsto ε_pert l (𝓝 ε₀))
    (hk : Tendsto k_pert l (𝓝 k₀)) (hy₀ : Tendsto y₀ l (𝓝 y₀_lim)) :
    Tendsto (fun a ↦ fluxSegmentMatrix x (ε_pert a) (k_pert a) *ᵥ y₀ a) l
      (𝓝 (fluxSegmentMatrix x ε₀ k₀ *ᵥ y₀_lim)) :=
  tendsto_mat2_mulVec ((continuousAt_fluxSegmentMatrix x hε₀ hk₀).tendsto.comp
    (hε.prodMk_nhds hk)) hy₀

/-- Specialization of `tendsto_perm_perturbed_flux_state` along `ω_pert δ → ω₀`: if the boundary
flux state at `x₀` converges as `δ → 0⁺` and `u_δ, u_0` solve the homogeneous Helmholtz ODE on
`[x₀, x₁]`, then `u_δ(x) → u_0(x)` and `u'_δ(x) → u'_0(x)` pointwise at every `x ∈ [x₀, x₁]`. -/
theorem tendsto_perm_perturbed_mode_in_segment {x₀ x₁ ω₀ : ℝ} {ω_pert : ℝ → ℝ}
    {ε_seg k_seg u_pert u'_pert : ℝ → ℝ → ℝ} {u₀ u'₀ : ℝ → ℝ}
    (hω : Tendsto ω_pert (𝓝[>] 0) (𝓝 ω₀))
    (hε_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ε_seg p.1 p.2) (0, ω₀))
    (hk_cont : ContinuousAt (fun p : ℝ × ℝ ↦ k_seg p.1 p.2) (0, ω₀))
    (hε₀ : ε_seg 0 ω₀ ≠ 0) (hk₀ : k_seg 0 ω₀ ≠ 0)
    (hode_pert : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ε_seg δ (ω_pert δ) ≠ 0 ∧ k_seg δ (ω_pert δ) ≠ 0 ∧
      ∀ x ∈ Icc x₀ x₁, HasDerivAt (u_pert δ) (u'_pert δ x) x ∧
        HasDerivAt (u'_pert δ) (-k_seg δ (ω_pert δ) ^ 2 * u_pert δ x) x)
    (hode₀ : ∀ x ∈ Icc x₀ x₁, HasDerivAt u₀ (u'₀ x) x ∧ HasDerivAt u'₀ (-k_seg 0 ω₀ ^ 2 * u₀ x) x)
    (hy₀ : Tendsto (fun δ ↦ ![u_pert δ x₀, (1 / ε_seg δ (ω_pert δ)) * u'_pert δ x₀])
      (𝓝[>] 0) (𝓝 ![u₀ x₀, (1 / ε_seg 0 ω₀) * u'₀ x₀])) :
    ∀ x ∈ Icc x₀ x₁, Tendsto (fun δ ↦ u_pert δ x) (𝓝[>] 0) (𝓝 (u₀ x)) ∧
      Tendsto (fun δ ↦ u'_pert δ x) (𝓝[>] 0) (𝓝 (u'₀ x)) := by
  intro x hx
  have hpair : Tendsto (fun δ : ℝ ↦ (δ, ω_pert δ)) (𝓝[>] 0) (𝓝 (0, ω₀)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hω
  have hε_lim := hε_cont.tendsto.comp hpair
  have hk_lim := hk_cont.tendsto.comp hpair
  have hstate := tendsto_perm_perturbed_flux_state (x - x₀) hε₀ hk₀ hε_lim hk_lim hy₀
  have hsub : Icc x₀ x ⊆ Icc x₀ x₁ := Icc_subset_Icc_right hx.2
  have heq_pert : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      fluxSegmentMatrix (x - x₀) (ε_seg δ (ω_pert δ)) (k_seg δ (ω_pert δ)) *ᵥ
          ![u_pert δ x₀, (1 / ε_seg δ (ω_pert δ)) * u'_pert δ x₀] =
        ![u_pert δ x, (1 / ε_seg δ (ω_pert δ)) * u'_pert δ x] := by
    filter_upwards [hode_pert] with δ ⟨hεδ, hkδ, hodeδ⟩
    exact fluxSegmentMatrix_mulVec_ode_of_secondOrder hx.1 hεδ hkδ fun t ht ↦ hodeδ t (hsub ht)
  rw [fluxSegmentMatrix_mulVec_ode_of_secondOrder hx.1 hε₀ hk₀
    fun t ht ↦ hode₀ t (hsub ht)] at hstate
  have hflux_lim := hstate.congr' heq_pert
  refine ⟨by simpa using (tendsto_pi_nhds.mp hflux_lim) 0, ?_⟩
  have hflux1_lim : Tendsto (fun δ ↦ (1 / ε_seg δ (ω_pert δ)) * u'_pert δ x)
      (𝓝[>] 0) (𝓝 ((1 / ε_seg 0 ω₀) * u'₀ x)) := by
    simpa using (tendsto_pi_nhds.mp hflux_lim) 1
  have hmul := hε_lim.mul hflux1_lim
  have hlim_eq : ε_seg 0 ω₀ * ((1 / ε_seg 0 ω₀) * u'₀ x) = u'₀ x := by field_simp [hε₀]
  rw [hlim_eq] at hmul
  refine hmul.congr' ?_
  filter_upwards [hode_pert] with δ ⟨hεδ, _, _⟩
  dsimp only [Function.comp_apply]
  field_simp [hεδ]

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `perturbedImpedancePlus_strictAntiOn_of_helmholtz`: on `A = [1/2, 2]`
with `μ₀ = 1`, `0 ≤ δ`, dispersive permittivity `ε₁(w) = -(w + 1)^2 / w^2`, monotonicity-preserving
perturbation `f₁(w) = -1 / w^2`, and decaying Helmholtz solution `u(x, w) = exp(-κ_δ(w) x)` where
`κ_δ(w) = √((w + 1)^2 + δ)`, every hypothesis of `perturbedImpedancePlus_strictAntiOn_of_helmholtz`
holds jointly and `Z̃⁺_δ(w) = √((w + 1)^2 + δ) / w^2` is strictly anti-monotone on `[1/2, 2]`. -/
theorem nonvacuity_perturbedImpedancePlus_strictAntiOn_of_helmholtz {δ : ℝ} (hδ : 0 ≤ δ) :
    let ε₁ : ℝ → ℝ := fun w ↦ -(w + 1) ^ 2 / w ^ 2
    let f₁ : ℝ → ℝ := fun w ↦ -1 / w ^ 2
    let κ : ℝ → ℝ := fun w ↦ Real.sqrt ((w + 1) ^ 2 + δ)
    let u : ℝ → ℝ → ℝ := fun x w ↦ Real.exp (-κ w * x)
    let u' : ℝ → ℝ → ℝ := fun x w ↦ -κ w * Real.exp (-κ w * x)
    StrictAntiOn (fun w ↦ perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w)
      (Icc (1 / 2) 2) ∧ ∀ w ∈ Icc (1 / 2 : ℝ) 2,
        perturbedImpedancePlus ε₁ f₁ δ (fun x ↦ u x w) (fun x ↦ u' x w) 0 w = κ w / w ^ 2 := by
  intro ε₁ f₁ κ u u'
  let ε : ℝ → ℝ → ℝ := fun _ w ↦ ε₁ w
  let f : ℝ → ℝ → ℝ := fun _ w ↦ f₁ w
  let dε : ℝ → ℝ → ℝ := fun _ w ↦ 2 * (w + 1) / w ^ 3
  let df : ℝ → ℝ → ℝ := fun _ w ↦ 2 / w ^ 3
  let ϕ : ℝ → ℝ → ℝ := fun x w ↦ -((w + 1) / κ w) * x * Real.exp (-κ w * x)
  let ϕ' : ℝ → ℝ → ℝ := fun x w ↦ (-((w + 1) / κ w) + (w + 1) * x) * Real.exp (-κ w * x)
  have hw_pos : ∀ w ∈ Icc (1 / 2 : ℝ) 2, (0 : ℝ) < w := fun w hw ↦ by linarith [hw.1]
  have hκ_pos : ∀ w ∈ Icc (1 / 2 : ℝ) 2, 0 < κ w := fun w hw ↦
    Real.sqrt_pos.mpr (by nlinarith [hw.1, hδ])
  have hκ_sq : ∀ w : ℝ, κ w ^ 2 = (w + 1) ^ 2 + δ := fun w ↦ Real.sq_sqrt (by positivity)
  have hκ_deriv : ∀ w ∈ Icc (1 / 2 : ℝ) 2, HasDerivAt κ ((w + 1) / κ w) w := fun w hw ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2 + δ) (2 * (w + 1)) w :=
      ((((hasDerivAt_id w).add_const (1 : ℝ)).fun_pow 2).add_const δ).congr_deriv
        (by dsimp; ring)
    convert h1.sqrt (by nlinarith [hw.1, hδ] : (w + 1) ^ 2 + δ ≠ 0) using 1
    dsimp [κ]; field_simp [ne_of_gt (hκ_pos w hw)]
  have hε_eq : ∀ w : ℝ, ε₁ w + δ * f₁ w = -(κ w ^ 2) / w ^ 2 := fun w ↦ by
    simp only [ε₁, f₁, hκ_sq]; ring
  have hε_ne : ∀ w ∈ Icc (1 / 2 : ℝ) 2, ε₁ w + δ * f₁ w ≠ 0 := fun w hw ↦ by
    rw [hε_eq w]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt (hκ_pos w hw))))
      (pow_ne_zero 2 (ne_of_gt (hw_pos w hw)))
  have hanti := perturbedImpedancePlus_strictAntiOn_of_helmholtz ε f dε df ε₁ f₁ δ u u' ϕ ϕ' 1
    (Icc (1 / 2) 2) (convex_Icc _ _) zero_lt_one (fun w hw ↦ hw_pos w (interior_subset hw))
    (fun w _ ↦ by dsimp [u]; fun_prop) (fun w _ ↦ by dsimp [u']; fun_prop)
    (by simp only [u, mul_zero, Real.exp_zero]; exact continuousOn_const)
    (by simpa [u'] using (show ContinuousOn κ (Icc (1 / 2) 2) by dsimp [κ]; fun_prop).neg)
    (by
      dsimp [ε₁]
      exact fun w hw ↦ ContinuousAt.continuousWithinAt
        (by fun_prop (disch := exact pow_ne_zero 2 (ne_of_gt (hw_pos w hw)))))
    (by
      dsimp [f₁]
      exact fun w hw ↦ ContinuousAt.continuousWithinAt
        (by fun_prop (disch := exact pow_ne_zero 2 (ne_of_gt (hw_pos w hw)))))
    hε_ne
    (fun w hw ↦ mul_ne_zero (neg_ne_zero.mpr (ne_of_gt (hκ_pos w hw))) (Real.exp_ne_zero _))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun ω hω _ _ ↦ by
      have hωne := ne_of_gt (hw_pos ω (interior_subset hω))
      have h1 : HasDerivAt (fun t : ℝ ↦ -((t + 1) ^ 2)) (-(2 * (ω + 1))) ω :=
        ((((hasDerivAt_id ω).add_const (1 : ℝ)).fun_pow 2).neg).congr_deriv (by dsimp; ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ω) ω :=
        (hasDerivAt_pow 2 ω).congr_deriv (by ring)
      exact (h1.fun_div h2 (pow_ne_zero 2 hωne)).congr_deriv
        (by dsimp [dε]; field_simp [hωne]; ring))
    (fun ω hω _ _ ↦ by
      have hωne := ne_of_gt (hw_pos ω (interior_subset hω))
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ω) ω := by
        convert hasDerivAt_pow 2 ω using 1; ring
      convert (hasDerivAt_const ω (-1 : ℝ)).div h2 (pow_ne_zero 2 hωne) using 1
      dsimp [df]; field_simp [hωne]; ring)
    (fun ω hω _ _ ↦ by rw [perturbedPermittivity_apply]; exact hε_ne ω (interior_subset hω))
    (fun ω hω _ _ ↦ by
      have hw := interior_subset hω
      have hω3 : 0 < ω ^ 3 := pow_pos (hw_pos ω hw) 3
      exact add_nonneg (div_nonneg (by linarith [hw.1]) hω3.le)
        (mul_nonneg hδ (div_nonneg zero_le_two hω3.le)))
    (fun ω hω x _ ↦ by
      have harg : HasDerivAt (fun w ↦ -κ w * x) (-((ω + 1) / κ ω) * x) ω :=
        (hκ_deriv ω (interior_subset hω)).neg.mul_const x
      convert harg.exp using 1; dsimp [ϕ]; ring)
    (fun ω hω x _ ↦ by
      have hw := interior_subset hω
      have hκne := ne_of_gt (hκ_pos ω hw)
      have harg : HasDerivAt (fun w ↦ -κ w * x) (-((ω + 1) / κ ω) * x) ω :=
        (hκ_deriv ω hw).neg.mul_const x
      convert ((hκ_deriv ω hw).neg.mul harg.exp) using 1
      dsimp [ϕ']; field_simp [hκne])
    (fun ω _ x _ ↦ by
      have harg : HasDerivAt (fun y ↦ -κ ω * y) (-κ ω) x := by
        simpa using (hasDerivAt_id x).const_mul (-κ ω)
      convert harg.exp using 1; dsimp [u']; ring)
    (fun ω hω x _ ↦ by
      have hκne := ne_of_gt (hκ_pos ω (interior_subset hω))
      have harg : HasDerivAt (fun y ↦ -κ ω * y) (-κ ω) x := by
        simpa using (hasDerivAt_id x).const_mul (-κ ω)
      have hlin : HasDerivAt (fun y : ℝ ↦ -((ω + 1) / κ ω) * y) (-((ω + 1) / κ ω)) x := by
        simpa using (hasDerivAt_id x).const_mul (-((ω + 1) / κ ω))
      convert hlin.fun_mul harg.exp using 1; dsimp [ϕ']; field_simp [hκne])
    (fun ω hω x _ ↦ by
      have hw := interior_subset hω
      have hκne := ne_of_gt (hκ_pos ω hw)
      have hωne := ne_of_gt (hw_pos ω hw)
      have hE : ∀ y, 1 / perturbedPermittivity ε f δ y ω = -(ω ^ 2 / κ ω ^ 2) := fun y ↦ by
        rw [perturbedPermittivity_apply]; dsimp [ε, f]; rw [hε_eq ω]; field_simp [hκne, hωne]
      simp_rw [hE]
      have harg : HasDerivAt (fun y ↦ -κ ω * y) (-κ ω) x := by
        simpa using (hasDerivAt_id x).const_mul (-κ ω)
      convert (harg.exp.const_mul (-κ ω)).const_mul (-(ω ^ 2 / κ ω ^ 2)) using 1
      dsimp [u]; field_simp [hκne])
    (fun ω hω x _ ↦ by
      have hw := interior_subset hω
      have hκne := ne_of_gt (hκ_pos ω hw)
      have hωne := ne_of_gt (hw_pos ω hw)
      let A₀ := (2 * ω * (ω + 1 + δ) + ω ^ 2 * (ω + 1)) / κ ω ^ 3
      let B₀ := -(ω ^ 2 * (ω + 1) / κ ω ^ 2)
      have hsimp : ∀ y, (-(dε y ω + δ * df y ω) / perturbedPermittivity ε f δ y ω ^ 2) *
            u' y ω + (1 / perturbedPermittivity ε f δ y ω) * ϕ' y ω =
          (A₀ + B₀ * y) * Real.exp (-κ ω * y) := fun y ↦ by
        rw [perturbedPermittivity_apply]; dsimp [A₀, B₀, ε, f, dε, df, u', ϕ']
        rw [hε_eq ω]; field_simp [hκne, hωne]; ring
      simp_rw [hsimp]
      have harg : HasDerivAt (fun y ↦ -κ ω * y) (-κ ω) x := by
        simpa using (hasDerivAt_id x).const_mul (-κ ω)
      have hlin : HasDerivAt (fun y : ℝ ↦ A₀ + B₀ * y) B₀ x := by
        simpa using ((hasDerivAt_id x).const_mul B₀).const_add A₀
      convert hlin.mul harg.exp using 1
      dsimp [A₀, B₀, u, ϕ]; field_simp [hκne]; linear_combination (-2) * hκ_sq ω)
    (fun ω hω ↦ by
      have hcont : Continuous (perturbedWronskian (fun y ↦ 1 / perturbedPermittivity ε f δ y ω)
          (fun y ↦ -(dε y ω + δ * df y ω) / perturbedPermittivity ε f δ y ω ^ 2)
          (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) := by
        simp_rw [perturbedWronskian_def, perturbedPermittivity_apply]
        dsimp [ε, f, dε, df, u, u', ϕ, ϕ']; fun_prop
      exact hcont.continuousAt.continuousWithinAt)
    (fun ω hω ↦ by
      have hw := interior_subset hω
      have hκne := ne_of_gt (hκ_pos ω hw)
      have hωne := ne_of_gt (hw_pos ω hw)
      let A₀ := (2 * ω * (ω + 1 + δ) + ω ^ 2 * (ω + 1)) / κ ω ^ 3
      have hW_eq : ∀ x, perturbedWronskian (fun y ↦ 1 / perturbedPermittivity ε f δ y ω)
          (fun y ↦ -(dε y ω + δ * df y ω) / perturbedPermittivity ε f δ y ω ^ 2)
          (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω) x =
          -A₀ * Real.exp (-(2 * κ ω * x)) := fun x ↦ by
        rw [perturbedWronskian_apply, perturbedPermittivity_apply]
        dsimp [A₀, ε, f, dε, df, u, u', ϕ, ϕ']
        rw [hε_eq ω, show -(2 * κ ω * x) = -κ ω * x + -κ ω * x by ring, Real.exp_add]
        field_simp [hκne, hωne]; ring
      rw [funext hW_eq]
      have h2κ : 0 < 2 * κ ω := mul_pos two_pos (hκ_pos ω hw)
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop h2κ)).const_mul (-A₀))
    (fun ω hω ↦ by
      have h2κ : -2 * κ ω < 0 := by linarith [hκ_pos ω (interior_subset hω)]
      exact MeasureTheory.IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi h2κ 0)
        (fun x _ ↦ by dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring) measurableSet_Ioi)
    (fun ω hω ↦ by
      have h2κ : -2 * κ ω < 0 := by linarith [hκ_pos ω (interior_subset hω)]
      have heq : (∫ x in Ioi (0 : ℝ), u x ω ^ 2) = ∫ x in Ioi (0 : ℝ), Real.exp (-2 * κ ω * x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
          dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [heq, integral_exp_mul_Ioi h2κ 0]; simp only [mul_zero, Real.exp_zero]
      exact div_pos_of_neg_of_neg (by norm_num) h2κ)
    (fun ω hω ↦ by
      have hw := interior_subset hω
      have h2κ : -2 * κ ω < 0 := by linarith [hκ_pos ω hw]
      let c := κ ω ^ 2 * (-(dε 0 ω + δ * df 0 ω) / perturbedPermittivity ε f δ 0 ω ^ 2)
      exact MeasureTheory.IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi h2κ 0).const_mul c)
        (fun x _ ↦ by
          dsimp [c, u', ε, f, dε, df]
          simp only [perturbedPermittivity_apply]
          have hsq : (Real.exp (-κ ω * x)) ^ 2 = Real.exp (-2 * κ ω * x) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [mul_pow, hsq]; ring)
        measurableSet_Ioi)
  refine ⟨hanti, fun w hw ↦ ?_⟩
  rw [perturbedImpedancePlus_eq_div_of_continuousAt ε₁ f₁ δ _ _ w
    (by dsimp [u]; fun_prop) (by dsimp [u']; fun_prop)]
  dsimp [u, u']; simp only [mul_zero, Real.exp_zero, mul_one]; rw [hε_eq w]
  field_simp [ne_of_gt (hκ_pos w hw), ne_of_gt (hw_pos w hw)]

/-- Non-vacuity witness for `tendsto_perm_perturbed_mode`: with `Z̃⁺_δ(w) = √((w + 1)^2 + δ) / w^2`,
`Z̃⁻_δ(w) = -2 w`, and matching condition `F(δ, w) = Z̃⁻_δ(w) + Z̃⁺_δ(w)` vanishing at `ω₀ = 1`,
every hypothesis of `tendsto_perm_perturbed_mode` is satisfied, yielding `ω_pert δ → 1`. -/
theorem nonvacuity_tendsto_perm_perturbed_mode :
    let Zp : ℝ → ℝ → ℝ := fun δ w ↦ Real.sqrt ((w + 1) ^ 2 + δ) / w ^ 2
    let Zm : ℝ → ℝ → ℝ := fun _ w ↦ -2 * w
    let F : ℝ → ℝ → ℝ := fun δ w ↦ Zm δ w + Zp δ w
    ∃ ω_pert : ℝ → ℝ,
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), ω_pert δ ∈ Icc (1 / 2 : ℝ) 2 ∧ F δ (ω_pert δ) = 0) ∧
      Tendsto ω_pert (𝓝[>] 0) (𝓝 1) := by
  intro Zp Zm F
  let ε₁ : ℝ → ℝ := fun w ↦ -(w + 1) ^ 2 / w ^ 2
  let f₁ : ℝ → ℝ := fun w ↦ -1 / w ^ 2
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE zero_lt_one
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc (1 / 2) 2) :=
    fun ⟨d, w⟩ ⟨_, hw⟩ ↦ ContinuousAt.continuousWithinAt
      (show ContinuousAt (fun p : ℝ × ℝ ↦
        -2 * p.2 + Real.sqrt ((p.2 + 1) ^ 2 + p.1) / p.2 ^ 2) (d, w) by
        fun_prop (disch := exact pow_ne_zero 2 (by linarith [hw.1])))
  have hF0_anti : StrictAntiOn (F 0) (Icc (1 / 2) 2) := fun w₁ hw₁ w₂ hw₂ hlt ↦ by
    have h1 : 0 < w₁ := by linarith [hw₁.1]
    have h2 : 0 < w₂ := by linarith [hw₂.1]
    have hZ : ∀ w : ℝ, 0 < w → Zp 0 w = 1 / w + 1 / w ^ 2 := fun w hw ↦ by
      dsimp [Zp]; rw [add_zero, Real.sqrt_sq (by linarith)]; field_simp [ne_of_gt hw]
    dsimp [F, Zm]; rw [hZ w₁ h1, hZ w₂ h2]
    have hi1 := one_div_lt_one_div_of_lt h1 hlt
    have hi2 := one_div_lt_one_div_of_lt (sq_pos_of_pos h1) (sq_lt_sq' (by linarith) hlt)
    linarith
  have hF0_zero : F 0 1 = 0 := by
    dsimp [F, Zm, Zp]
    rw [show ((1 : ℝ) + 1) ^ 2 + 0 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hex_root : ∀ δ ∈ Icc (0 : ℝ) 1, ∃ w ∈ Icc (1 / 2 : ℝ) 2, F δ w = 0 := fun δ hδ ↦ by
    have hleft : 0 ≤ F δ (1 / 2) := by
      dsimp [F, Zm, Zp]
      have hsq : (3 / 2 : ℝ) ≤ Real.sqrt ((1 / 2 + 1) ^ 2 + δ) :=
        Real.le_sqrt_of_sq_le (by linarith [hδ.1])
      have hdiv : (3 / 2 : ℝ) / (1 / 2 : ℝ) ^ 2 ≤ Real.sqrt ((1 / 2 + 1) ^ 2 + δ) / (1 / 2) ^ 2 :=
        div_le_div_of_nonneg_right hsq (by norm_num)
      linarith
    have hright : F δ 2 ≤ 0 := by
      dsimp [F, Zm, Zp]
      have hsq : Real.sqrt ((2 + 1 : ℝ) ^ 2 + δ) ≤ 4 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by linarith [hδ.2]⟩
      have hdiv : Real.sqrt ((2 + 1 : ℝ) ^ 2 + δ) / 2 ^ 2 ≤ 4 / 2 ^ 2 :=
        div_le_div_of_nonneg_right hsq (by norm_num)
      linarith
    have hcontδ : ContinuousOn (F δ) (Icc (1 / 2) 2) :=
      hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hδ, hx⟩
    exact intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 2) hcontδ ⟨hright, hleft⟩
  classical
  let ω_pert : ℝ → ℝ := fun δ ↦
    if h : δ ∈ Icc (0 : ℝ) 1 then (hex_root δ h).choose else 1
  have hω_mem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ω_pert δ ∈ Icc (1 / 2 : ℝ) 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hmem := Ioo_subset_Icc_self hδ
    dsimp [ω_pert]; rw [dite_eq_left hmem]; exact (hex_root δ hmem).choose_spec.1
  have hF_zero : ∀ᶠ δ in 𝓝[>] (0 : ℝ), F δ (ω_pert δ) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hmem := Ioo_subset_Icc_self hδ
    dsimp [ω_pert]; rw [dite_eq_left hmem]; exact (hex_root δ hmem).choose_spec.2
  let M : ℝ → ℝ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun δ w _ ↦
    fluxSegmentMatrix 1 (ε₁ w + δ * f₁ w) w
  let y₀ : ℝ → ℝ → Fin 2 → ℝ := fun δ w ↦
    ![1, -(1 / (ε₁ w + δ * f₁ w)) * Real.sqrt ((w + 1) ^ 2 + δ)]
  have hε₀ : ε₁ 1 + 0 * f₁ 1 ≠ 0 := by dsimp [ε₁, f₁]; norm_num
  have hp_cont : ContinuousAt (fun p : ℝ × ℝ ↦ (ε₁ p.2 + p.1 * f₁ p.2, p.2)) (0, 1) :=
    ContinuousAt.prodMk (by dsimp [ε₁, f₁]; fun_prop (disch := norm_num)) continuousAt_snd
  have hMR_cont : ∀ i : ℕ, ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2 i) (0, 1) := fun _ ↦
    (continuousAt_fluxSegmentMatrix 1 hε₀ one_ne_zero).comp_of_eq hp_cont rfl
  have hy₀_cont : ContinuousAt (fun p : ℝ × ℝ ↦ y₀ p.1 p.2) (0, 1) := by
    rw [continuousAt_pi]; intro i
    fin_cases i
    · dsimp [y₀]; exact continuousAt_const
    · dsimp [y₀, ε₁, f₁]; fun_prop (disch := norm_num)
  obtain ⟨hω, _, _⟩ := tendsto_perm_perturbed_mode hI hF_cont hF0_anti ⟨by norm_num, by norm_num⟩
    hF0_zero hω_mem hF_zero hMR_cont hMR_cont hy₀_cont
  exact ⟨ω_pert, hω_mem.and hF_zero, hω⟩

end Papers.arxiv_2311_05998
