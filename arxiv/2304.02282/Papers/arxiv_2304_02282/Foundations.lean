module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Danil V. Davydov,
   Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov, Mikhail E. Smorkalov, "About
   optimal loss function for training physics-informed neural networks under respecting
   causality", arXiv:2304.02282, https://arxiv.org/abs/2304.02282, DOI:
   https://doi.org/10.1134/S106456242460194X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.Leibniz
public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Papers.arxiv_2304_02282.Mollifiers

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Optimal PINN Loss Foundations, Distributional Time Extension, and Space-Time Forcing

Lean 4 formalization (under standard Lean axioms) of evolution PDE residuals, discrete and
continuous composite PINN losses, distributional time-domain and spatio-temporal extensions,
Cauchy-regularized MSE and MAE losses, relative $L^2$ error, and logarithmic loss equivalence in
Vasiliy A. Es'kin, Danil V. Davydov, Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov,
and Mikhail E. Smorkalov, *About optimal loss function for training physics-informed neural
networks under respecting causality* (`arXiv:2304.02282v1`).

## Main declarations

* **Composite PINN losses**: `Papers.arxiv_2304_02282.timeDeriv`,
  `Papers.arxiv_2304_02282.pdeResidual`, `Papers.arxiv_2304_02282.compositePINNLoss`,
  `Papers.arxiv_2304_02282.compositePINNLoss_eq_zero_iff`,
  `Papers.arxiv_2304_02282.continuousICLoss`, `Papers.arxiv_2304_02282.continuousBCLoss`,
  `Papers.arxiv_2304_02282.continuousResidualLoss`,
  `Papers.arxiv_2304_02282.continuousCompositePINNLoss`,
  `Papers.arxiv_2304_02282.continuousCompositePINNLoss_eq_zero_iff`,
  `Papers.arxiv_2304_02282.isMinOn_continuousCompositePINNLoss_of_exact`.
* **Time-domain reformulation**: `Papers.arxiv_2304_02282.timeExtended`,
  `Papers.arxiv_2304_02282.lineDerivOp_timeExtended_ofFun`,
  `Papers.arxiv_2304_02282.timeReformulatedResidualDist`,
  `Papers.arxiv_2304_02282.timeExtended_distributional_sol_iff`,
  `Papers.arxiv_2304_02282.timeExtended_spatialOp_distributional_sol_iff`.
* **Regularized MSE & MAE losses**: `Papers.arxiv_2304_02282.continuousReformulatedLoss`,
  `Papers.arxiv_2304_02282.continuousReformulatedLoss_step_size`,
  `Papers.arxiv_2304_02282.continuousMAELoss`,
  `Papers.arxiv_2304_02282.discreteReformulatedLoss`,
  `Papers.arxiv_2304_02282.discreteReformulatedLoss_eq_zero_iff`,
  `Papers.arxiv_2304_02282.discreteMAELoss`.
* **Space-time extension, erratum, & metrics**: `Papers.arxiv_2304_02282.spatialExtended`,
  `Papers.arxiv_2304_02282.spaceTimeExtended`, `Papers.arxiv_2304_02282.IsLocalOperator`,
  `Papers.arxiv_2304_02282.repairedSpaceTimeResidual`,
  `Papers.arxiv_2304_02282.printedSpaceTimeResidual`,
  `Papers.arxiv_2304_02282.eq28_printed_forcing_counterexample`,
  `Papers.arxiv_2304_02282.isMinOn_log_comp_iff`, `Papers.arxiv_2304_02282.eq61RelL2Error`,
  `Papers.arxiv_2304_02282.eq61_relL2Error_eq_relativeL2Error`,
  `Papers.arxiv_2304_02282.eq61RelL2Error_eq_zero_iff`.

## Source correspondence

* `Eskin_PINN_2023.tex` (`\label{eq14}`, `\label{eq69}` re-exported from `Mollifiers`):
  * `\label{eq1}`–`\label{eq9}`: `timeDeriv`, `pdeResidual`, `compositePINNLoss`,
    `compositePINNLoss_eq_zero_iff`, `isMinOn_compositePINNLoss_of_exact`,
    `isMinOn_compositePINNLoss_param_of_exact`.
  * `\label{eq10}`–`\label{eq12}`: `continuousICLoss`, `continuousBCLoss`,
    `continuousResidualLoss`, `continuousCompositePINNLoss`,
    `continuousCompositePINNLoss_eq_zero_iff`, `isMinOn_continuousCompositePINNLoss_of_exact`.
  * `\label{eq13}`, `\label{eq15}`–`\label{eq19}`: `timeExtended`, `lineDerivOp_timeExtended_ofFun`,
    `timeReformulatedResidualDist`, `timeExtended_distributional_sol_iff`,
    `timeExtended_spatialOp_distributional_sol_iff`.
  * `\label{eq21}`, `\label{eq23}`–`\label{eq25}`, `\label{eq52}`:
    `sq_add_le_sq_add_two_mul_abs_add_sq`, `continuousReformulatedLoss`,
    `continuousReformulatedLoss_of_ne_zero`, `continuousReformulatedLoss_step_size`,
    `discreteReformulatedLoss`, `continuousMAELoss`, `discreteMAELoss`.
  * `\label{eq26}`–`\label{eq30}`: `spatialExtended`, `spaceTimeExtended`, `IsLocalOperator`,
    `repairedSpaceTimeForcing`, `repairedSpaceTimeResidual`, `printedSpaceTimeForcing`,
    `printedSpaceTimeResidual`, `eq28_printed_forcing_counterexample`.
  * `\label{eq61}`, `\label{eq63}`: `eq61RelL2Error`, `eq61_relL2Error_eq_relativeL2Error`,
    `eq61RelL2Error_eq_zero_iff`, `isMinOn_log_comp_iff`.

## Formalization Notes

* **Eqs. (28)–(29) boundary-forcing sign discrepancy (`\label{eq28}`–`\label{eq29}`, lines 326–327
  and 335–336)**: printed `N[f₁] χ(x - X₁) + N[f₂] χ(X₂ - x)` reverses the exterior Heaviside
  arguments relative to `f₁'(t) χ(X₁ - x) + f₂'(t) χ(x - X₂)`, giving nonzero exterior residuals
  when `N[f₁] ≠ N[f₂]` (`eq28_printed_forcing_counterexample`).
-/

public section
noncomputable section
namespace Papers.arxiv_2304_02282

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology

/-! ### 1. PDE Residual and Discrete/Continuous Composite PINN Losses -/

section ResidualAndDiscreteComposite
variable {X Y B_sp : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup B_sp]
  {ι_ic ι_bc ι_r : Type*} [Fintype ι_ic] [Fintype ι_bc] [Fintype ι_r]

/-- Pointwise temporal derivative `∂_t u(t, x)` of a time-dependent field `u`. -/
def timeDeriv (u : ℝ → X → Y) (t : ℝ) (x : X) : Y := deriv (fun s ↦ u s x) t
/-- Definitional expansion of `timeDeriv`. -/
theorem timeDeriv_def (u : ℝ → X → Y) (t : ℝ) (x : X) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t := by rfl
/-- Pointwise evaluation of `timeDeriv`. -/
@[simp, grind =] theorem timeDeriv_apply (u : ℝ → X → Y) (t : ℝ) (x : X) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t := by rfl

/-- Evolution PDE residual `u_t(t, x) + N[u](t, x)`. -/
def pdeResidual (N : (ℝ → X → Y) → ℝ → X → Y) (u : ℝ → X → Y) (t : ℝ) (x : X) : Y :=
  timeDeriv u t x + N u t x
/-- Definitional expansion of `pdeResidual`. -/
theorem pdeResidual_def (N : (ℝ → X → Y) → ℝ → X → Y) (u : ℝ → X → Y) (t : ℝ) (x : X) :
    pdeResidual N u t x = timeDeriv u t x + N u t x := by rfl
/-- Vanishing of `pdeResidual` is equivalent to `timeDeriv u t x + N u t x = 0`. -/
theorem pdeResidual_eq_zero_iff (N : (ℝ → X → Y) → ℝ → X → Y) (u : ℝ → X → Y) (t : ℝ) (x : X) :
    pdeResidual N u t x = 0 ↔ timeDeriv u t x + N u t x = 0 := by exact Iff.rfl

/-- Compatibility between `pdeResidual` and `NeuralNetwork.physicsResidual`. -/
theorem pdeResidual_eq_physicsResidual (N : (ℝ → X → Y) → ℝ → X → Y) (u : ℝ → X → Y)
    (t : ℝ) (x : X) :
    pdeResidual N u t x = NeuralNetwork.physicsResidual
      (fun (v : ℝ × X → Y) (p : ℝ × X) ↦ pdeResidual N (Function.curry v) p.1 p.2)
      (fun _ ↦ 0) (Function.uncurry u) (t, x) := by
  rw [NeuralNetwork.physicsResidual_apply, sub_zero]; rfl

/-- Composite discrete PINN collocation loss over initial, boundary, and interior point sets. -/
def compositePINNLoss (lam_ic lam_bc lam_r : ℝ)
    (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (B : (ℝ → X → Y) → ℝ → X → B_sp)
    (pts_ic : ι_ic → X) (pts_bc : ι_bc → ℝ × X) (pts_r : ι_r → ℝ × X) (u : ℝ → X → Y) : ℝ :=
  lam_ic * NeuralNetwork.boundaryLoss (fun (v : ℝ × X → Y) (p : ℝ × X) ↦ v (0, p.2))
      (fun p ↦ g p.2) (fun i ↦ (0, pts_ic i)) (Function.uncurry u) +
    lam_bc * NeuralNetwork.boundaryLoss
      (fun (v : ℝ × X → Y) (p : ℝ × X) ↦ B (Function.curry v) p.1 p.2)
      (fun _ ↦ 0) pts_bc (Function.uncurry u) +
    lam_r * NeuralNetwork.physicsLoss
      (fun (v : ℝ × X → Y) (p : ℝ × X) ↦ pdeResidual N (Function.curry v) p.1 p.2)
      (fun _ ↦ 0) pts_r (Function.uncurry u)

section API
variable (lam_ic lam_bc lam_r : ℝ) (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y)
  (B : (ℝ → X → Y) → ℝ → X → B_sp) (pts_ic : ι_ic → X) (pts_bc : ι_bc → ℝ × X)
  (pts_r : ι_r → ℝ × X) (u : ℝ → X → Y)

/-- Definitional expansion of `compositePINNLoss`. -/
theorem compositePINNLoss_def :
    compositePINNLoss lam_ic lam_bc lam_r N g B pts_ic pts_bc pts_r u =
      lam_ic * NeuralNetwork.boundaryLoss (fun (v : ℝ × X → Y) (p : ℝ × X) ↦ v (0, p.2))
          (fun p ↦ g p.2) (fun i ↦ (0, pts_ic i)) (Function.uncurry u) +
        lam_bc * NeuralNetwork.boundaryLoss
          (fun (v : ℝ × X → Y) (p : ℝ × X) ↦ B (Function.curry v) p.1 p.2)
          (fun _ ↦ 0) pts_bc (Function.uncurry u) +
        lam_r * NeuralNetwork.physicsLoss
          (fun (v : ℝ × X → Y) (p : ℝ × X) ↦ pdeResidual N (Function.curry v) p.1 p.2)
          (fun _ ↦ 0) pts_r (Function.uncurry u) := by rfl

/-- Explicit finite-sum representation of `compositePINNLoss`. -/
theorem compositePINNLoss_eq_sum :
    compositePINNLoss lam_ic lam_bc lam_r N g B pts_ic pts_bc pts_r u =
      lam_ic * ((∑ i : ι_ic, ‖u 0 (pts_ic i) - g (pts_ic i)‖ ^ 2) / (Fintype.card ι_ic : ℝ)) +
        lam_bc * ((∑ i : ι_bc, ‖B u (pts_bc i).1 (pts_bc i).2‖ ^ 2) / (Fintype.card ι_bc : ℝ)) +
        lam_r * ((∑ i : ι_r, ‖pdeResidual N u (pts_r i).1 (pts_r i).2‖ ^ 2) /
          (Fintype.card ι_r : ℝ)) := by
  rw [compositePINNLoss_def, NeuralNetwork.boundaryLoss_def, NeuralNetwork.boundaryLoss_def,
    NeuralNetwork.physicsLoss_def]; simp [NeuralNetwork.physicsResidual_apply]

/-- Decomposition of `compositePINNLoss` via `NeuralNetwork.pinnLoss`. -/
theorem compositePINNLoss_eq_add_pinnLoss :
    compositePINNLoss lam_ic lam_bc lam_r N g B pts_ic pts_bc pts_r u =
      lam_ic * NeuralNetwork.boundaryLoss (fun (v : ℝ × X → Y) (p : ℝ × X) ↦ v (0, p.2))
          (fun p ↦ g p.2) (fun i ↦ (0, pts_ic i)) (Function.uncurry u) +
        NeuralNetwork.pinnLoss lam_r lam_bc
          (fun (v : ℝ × X → Y) (p : ℝ × X) ↦ pdeResidual N (Function.curry v) p.1 p.2)
          (fun _ ↦ 0) (fun (v : ℝ × X → Y) (p : ℝ × X) ↦ B (Function.curry v) p.1 p.2)
          (fun _ ↦ 0) pts_r pts_bc (Function.uncurry u) := by
  rw [compositePINNLoss_def, NeuralNetwork.pinnLoss_def]; ring
end API

/-- Nonnegativity of `compositePINNLoss` for nonnegative penalty weights. -/
theorem compositePINNLoss_nonneg {lam_ic lam_bc lam_r : ℝ}
    (hic : 0 ≤ lam_ic) (hbc : 0 ≤ lam_bc) (hr : 0 ≤ lam_r)
    (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (B : (ℝ → X → Y) → ℝ → X → B_sp)
    (pts_ic : ι_ic → X) (pts_bc : ι_bc → ℝ × X) (pts_r : ι_r → ℝ × X) (u : ℝ → X → Y) :
    0 ≤ compositePINNLoss lam_ic lam_bc lam_r N g B pts_ic pts_bc pts_r u := by
  rw [compositePINNLoss_eq_add_pinnLoss]
  exact add_nonneg (mul_nonneg hic (NeuralNetwork.boundaryLoss_nonneg _ _ _ _))
    (NeuralNetwork.pinnLoss_nonneg hr hbc _ _ _ _ _ _ _)

/-- Exact-zero characterization of `compositePINNLoss` on nonempty grids with positive weights. -/
theorem compositePINNLoss_eq_zero_iff {B' : Type*} [NormedAddCommGroup B']
    [Nonempty ι_ic] [Nonempty ι_bc] [Nonempty ι_r]
    {lam_ic lam_bc lam_r : ℝ} (hic : 0 < lam_ic) (hbc : 0 < lam_bc) (hr : 0 < lam_r)
    (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (B : (ℝ → X → Y) → ℝ → X → B')
    (pts_ic : ι_ic → X) (pts_bc : ι_bc → ℝ × X) (pts_r : ι_r → ℝ × X) (u : ℝ → X → Y) :
    compositePINNLoss lam_ic lam_bc lam_r N g B pts_ic pts_bc pts_r u = 0 ↔
      (∀ i, u 0 (pts_ic i) = g (pts_ic i)) ∧ (∀ j, B u (pts_bc j).1 (pts_bc j).2 = 0) ∧
      (∀ k, pdeResidual N u (pts_r k).1 (pts_r k).2 = 0) := by
  rw [compositePINNLoss_eq_add_pinnLoss,
    add_eq_zero_iff_of_nonneg (mul_nonneg hic.le (NeuralNetwork.boundaryLoss_nonneg _ _ _ _))
      (NeuralNetwork.pinnLoss_nonneg hr.le hbc.le _ _ _ _ _ _ _),
    mul_eq_zero, or_iff_right hic.ne',
    NeuralNetwork.boundaryLoss_eq_zero_iff, NeuralNetwork.pinnLoss_eq_zero_iff hr hbc]
  simp only [Function.uncurry_apply_pair, Function.curry_uncurry]; tauto

/-- Global optimality of an exact collocation solution for `compositePINNLoss`. -/
theorem isMinOn_compositePINNLoss_of_exact {lam_ic lam_bc lam_r : ℝ}
    (hic : 0 ≤ lam_ic) (hbc : 0 ≤ lam_bc) (hr : 0 ≤ lam_r)
    (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (B : (ℝ → X → Y) → ℝ → X → B_sp)
    (pts_ic : ι_ic → X) (pts_bc : ι_bc → ℝ × X) (pts_r : ι_r → ℝ × X) {u : ℝ → X → Y}
    (hu_ic : ∀ i, u 0 (pts_ic i) = g (pts_ic i)) (hu_bc : ∀ j, B u (pts_bc j).1 (pts_bc j).2 = 0)
    (hu_r : ∀ k, pdeResidual N u (pts_r k).1 (pts_r k).2 = 0) :
    IsMinOn (compositePINNLoss lam_ic lam_bc lam_r N g B pts_ic pts_bc pts_r) Set.univ u := by
  intro v _
  have hu0 : compositePINNLoss lam_ic lam_bc lam_r N g B pts_ic pts_bc pts_r u = 0 := by
    rw [compositePINNLoss_eq_sum]; simp [hu_ic, hu_bc, hu_r]
  rw [hu0]; exact compositePINNLoss_nonneg hic hbc hr N g B pts_ic pts_bc pts_r v

/-- Parameter-space global optimality for a parameterized network family `net θ`. -/
theorem isMinOn_compositePINNLoss_param_of_exact {Θ : Type*} {S : Set Θ} {θ₀ : Θ}
    {lam_ic lam_bc lam_r : ℝ} (hic : 0 ≤ lam_ic) (hbc : 0 ≤ lam_bc) (hr : 0 ≤ lam_r)
    (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (B : (ℝ → X → Y) → ℝ → X → B_sp)
    (pts_ic : ι_ic → X) (pts_bc : ι_bc → ℝ × X) (pts_r : ι_r → ℝ × X) (net : Θ → ℝ → X → Y)
    (hu_ic : ∀ i, net θ₀ 0 (pts_ic i) = g (pts_ic i))
    (hu_bc : ∀ j, B (net θ₀) (pts_bc j).1 (pts_bc j).2 = 0)
    (hu_r : ∀ k, pdeResidual N (net θ₀) (pts_r k).1 (pts_r k).2 = 0) :
    IsMinOn (fun θ ↦ compositePINNLoss lam_ic lam_bc lam_r N g B pts_ic pts_bc pts_r (net θ))
      S θ₀ :=
  fun θ _ ↦ isMinOn_compositePINNLoss_of_exact hic hbc hr N g B pts_ic pts_bc pts_r
    hu_ic hu_bc hu_r (Set.mem_univ (net θ))
end ResidualAndDiscreteComposite

section ContinuousICBC
/-- Continuous volume-normalized initial-condition $L^2$ loss over `Ω`. -/
def continuousICLoss {X Y : Type*} [MeasurableSpace X] [SeminormedAddCommGroup Y]
    (μ : Measure X) (Ω : Set X) (g : X → Y) (u : ℝ → X → Y) : ℝ :=
  (μ.real Ω)⁻¹ * ∫ x in Ω, ‖u 0 x - g x‖ ^ 2 ∂μ
/-- Definitional expansion of `continuousICLoss`. -/
theorem continuousICLoss_def {X Y : Type*} [MeasurableSpace X] [SeminormedAddCommGroup Y]
    (μ : Measure X) (Ω : Set X) (g : X → Y) (u : ℝ → X → Y) :
    continuousICLoss μ Ω g u = (μ.real Ω)⁻¹ * ∫ x in Ω, ‖u 0 x - g x‖ ^ 2 ∂μ := by rfl
/-- Nonnegativity of `continuousICLoss`. -/
theorem continuousICLoss_nonneg {X Y : Type*} [MeasurableSpace X] [SeminormedAddCommGroup Y]
    (μ : Measure X) (Ω : Set X) (g : X → Y) (u : ℝ → X → Y) : 0 ≤ continuousICLoss μ Ω g u :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Exact-zero characterization of `continuousICLoss` on nonempty finite-measure open `Ω`. -/
theorem continuousICLoss_eq_zero_iff {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup Y] {μ : Measure X} [μ.IsOpenPosMeasure]
    {Ω : Set X} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_fin : μ Ω ≠ ⊤)
    {g : X → Y} {u : ℝ → X → Y} (hcont : ContinuousOn (fun x ↦ u 0 x - g x) Ω)
    (hint : IntegrableOn (fun x ↦ ‖u 0 x - g x‖ ^ 2) Ω μ) :
    continuousICLoss μ Ω g u = 0 ↔ ∀ x ∈ Ω, u 0 x = g x := by
  have hvol : 0 < μ.real Ω := ENNReal.toReal_pos (hΩ.measure_ne_zero μ hΩ_ne) hΩ_fin
  rw [continuousICLoss_def, mul_eq_zero, or_iff_right (inv_ne_zero hvol.ne')]
  refine ⟨fun h0 x hx ↦ ?_, fun h ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
    simp [h x hx]⟩
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp h0
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (Measure.eqOn_open_of_ae_eq hae hΩ (hcont.norm.pow 2) continuousOn_const hx)))

/-- Continuous time-averaged boundary-condition $L^2$ loss at boundary point `x_bc`. -/
def continuousBCLoss {X Y B_sp : Type*} [SeminormedAddCommGroup B_sp]
    (T : ℝ) (B : (ℝ → X → Y) → ℝ → X → B_sp) (x_bc : X) (u : ℝ → X → Y) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, ‖B u t x_bc‖ ^ 2
/-- Definitional expansion of `continuousBCLoss`. -/
theorem continuousBCLoss_def {X Y B_sp : Type*} [SeminormedAddCommGroup B_sp]
    (T : ℝ) (B : (ℝ → X → Y) → ℝ → X → B_sp) (x_bc : X) (u : ℝ → X → Y) :
    continuousBCLoss T B x_bc u = T⁻¹ * ∫ t in (0 : ℝ)..T, ‖B u t x_bc‖ ^ 2 := by rfl
/-- Nonnegativity of `continuousBCLoss` whenever `0 ≤ T`. -/
theorem continuousBCLoss_nonneg {X Y B_sp : Type*} [SeminormedAddCommGroup B_sp] {T : ℝ}
    (hT : 0 ≤ T) (B : (ℝ → X → Y) → ℝ → X → B_sp) (x_bc : X) (u : ℝ → X → Y) :
    0 ≤ continuousBCLoss T B x_bc u :=
  mul_nonneg (inv_nonneg.mpr hT) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

/-- Exact-zero characterization of `continuousBCLoss` on `[0, T]` when `0 < T`. -/
theorem continuousBCLoss_eq_zero_iff {X Y B_sp : Type*} [NormedAddCommGroup B_sp] {T : ℝ}
    (hT : 0 < T) {B : (ℝ → X → Y) → ℝ → X → B_sp} {x_bc : X} {u : ℝ → X → Y}
    (hcont : ContinuousOn (fun t ↦ B u t x_bc) (Set.Icc 0 T)) :
    continuousBCLoss T B x_bc u = 0 ↔ ∀ t ∈ Set.Icc 0 T, B u t x_bc = 0 := by
  have hsq : ContinuousOn (fun t ↦ ‖B u t x_bc‖ ^ 2) (Set.Icc 0 T) := hcont.norm.pow 2
  rw [continuousBCLoss_def, mul_eq_zero, or_iff_right (inv_ne_zero hT.ne'),
    intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (hsq.intervalIntegrable_of_Icc hT.le)]
  refine ⟨fun hae t ht ↦ ?_, fun h ↦ ?_⟩
  · have heq_oo := Measure.eqOn_open_of_ae_eq
      (ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl) hae) isOpen_Ioo
      (hsq.mono Set.Ioo_subset_Icc_self) continuousOn_const
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (heq_oo.of_subset_closure hsq continuousOn_const Set.Ioo_subset_Icc_self
        (closure_Ioo hT.ne).ge ht))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [h t (Set.Ioc_subset_Icc_self ht)]
end ContinuousICBC

section ContinuousComposite
variable {X Y B_sp : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup B_sp]

/-- Continuous space-time normalized PDE residual $L^2$ loss over `[0, T] × Ω`. -/
def continuousResidualLoss (μ : Measure X) (Ω : Set X) (T : ℝ)
    (N : (ℝ → X → Y) → ℝ → X → Y) (u : ℝ → X → Y) : ℝ :=
  T⁻¹ * (μ.real Ω)⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x in Ω, ‖pdeResidual N u t x‖ ^ 2 ∂μ
/-- Definitional expansion of `continuousResidualLoss`. -/
theorem continuousResidualLoss_def (μ : Measure X) (Ω : Set X) (T : ℝ)
    (N : (ℝ → X → Y) → ℝ → X → Y) (u : ℝ → X → Y) :
    continuousResidualLoss μ Ω T N u =
      T⁻¹ * (μ.real Ω)⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x in Ω, ‖pdeResidual N u t x‖ ^ 2 ∂μ := by rfl

/-- Continuous composite PINN loss combining initial, boundary, and residual integral losses. -/
def continuousCompositePINNLoss (lam_ic lam_bc lam_r : ℝ)
    (μ : Measure X) (Ω : Set X) (T : ℝ) (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y)
    (B : (ℝ → X → Y) → ℝ → X → B_sp) (x_bc : X) (u : ℝ → X → Y) : ℝ :=
  lam_ic * continuousICLoss μ Ω g u + lam_bc * continuousBCLoss T B x_bc u +
    lam_r * continuousResidualLoss μ Ω T N u
/-- Definitional expansion of `continuousCompositePINNLoss`. -/
theorem continuousCompositePINNLoss_def (lam_ic lam_bc lam_r : ℝ)
    (μ : Measure X) (Ω : Set X) (T : ℝ) (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y)
    (B : (ℝ → X → Y) → ℝ → X → B_sp) (x_bc : X) (u : ℝ → X → Y) :
    continuousCompositePINNLoss lam_ic lam_bc lam_r μ Ω T N g B x_bc u =
      lam_ic * continuousICLoss μ Ω g u + lam_bc * continuousBCLoss T B x_bc u +
        lam_r * continuousResidualLoss μ Ω T N u := by rfl

/-- Nonnegativity of `continuousResidualLoss` whenever `0 ≤ T`. -/
theorem continuousResidualLoss_nonneg (μ : Measure X) (Ω : Set X) {T : ℝ} (hT : 0 ≤ T)
    (N : (ℝ → X → Y) → ℝ → X → Y) (u : ℝ → X → Y) : 0 ≤ continuousResidualLoss μ Ω T N u :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr hT) (inv_nonneg.mpr ENNReal.toReal_nonneg))
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Nonnegativity of `continuousCompositePINNLoss` for nonnegative weights and `0 ≤ T`. -/
theorem continuousCompositePINNLoss_nonneg {lam_ic lam_bc lam_r T : ℝ}
    (hic : 0 ≤ lam_ic) (hbc : 0 ≤ lam_bc) (hr : 0 ≤ lam_r) (hT : 0 ≤ T)
    (μ : Measure X) (Ω : Set X) (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y)
    (B : (ℝ → X → Y) → ℝ → X → B_sp) (x_bc : X) (u : ℝ → X → Y) :
    0 ≤ continuousCompositePINNLoss lam_ic lam_bc lam_r μ Ω T N g B x_bc u :=
  add_nonneg (add_nonneg (mul_nonneg hic (continuousICLoss_nonneg μ Ω g u))
    (mul_nonneg hbc (continuousBCLoss_nonneg hT B x_bc u)))
    (mul_nonneg hr (continuousResidualLoss_nonneg μ Ω hT N u))

/-- Exact-zero characterization of `continuousResidualLoss` on `[0, T] × Ω`. -/
theorem continuousResidualLoss_eq_zero_iff [TopologicalSpace X] {μ : Measure X}
    [μ.IsOpenPosMeasure] {Ω : Set X} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_fin : μ Ω ≠ ⊤)
    {T : ℝ} (hT : 0 < T) {N : (ℝ → X → Y) → ℝ → X → Y} {u : ℝ → X → Y}
    (hcont : ContinuousOn (Function.uncurry (pdeResidual N u)) (Set.Icc 0 T ×ˢ Ω))
    (hint_x : ∀ t ∈ Set.Ioo 0 T, IntegrableOn (fun x ↦ ‖pdeResidual N u t x‖ ^ 2) Ω μ)
    (hint_t : IntervalIntegrable (fun t ↦ ∫ x in Ω, ‖pdeResidual N u t x‖ ^ 2 ∂μ) volume 0 T) :
    continuousResidualLoss μ Ω T N u = 0 ↔
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, pdeResidual N u t x = 0 := by
  have hvol : 0 < μ.real Ω := ENNReal.toReal_pos (hΩ.measure_ne_zero μ hΩ_ne) hΩ_fin
  have hpref : T⁻¹ * (μ.real Ω)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hT.ne') (inv_ne_zero hvol.ne')
  rw [continuousResidualLoss_def, mul_eq_zero, or_iff_right hpref,
    intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hint_t]
  refine ⟨fun hae t ht x hx ↦ ?_, fun h ↦ ?_⟩
  · have hae_oo := ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl) hae
    have hae_pt : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), ∀ y ∈ Ω, pdeResidual N u s y = 0 := by
      filter_upwards [hae_oo, ae_restrict_mem measurableSet_Ioo] with s hs0 hs_mem y hy
      have hy_cont : ContinuousOn (fun z ↦ ‖pdeResidual N u s z‖ ^ 2) Ω :=
        (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun z hz ↦ ⟨Set.Ioo_subset_Icc_self hs_mem, hz⟩).norm.pow 2
      have hae_y := (setIntegral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (hint_x s hs_mem)).mp hs0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        (Measure.eqOn_open_of_ae_eq hae_y hΩ hy_cont continuousOn_const hy))
    have ht_cont : ContinuousOn (fun s ↦ pdeResidual N u s x) (Set.Icc 0 T) :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, hx⟩
    exact (Measure.eqOn_open_of_ae_eq (hae_pt.mono fun s hs ↦ hs x hx) isOpen_Ioo
      (ht_cont.mono Set.Ioo_subset_Icc_self) continuousOn_const).of_subset_closure ht_cont
      continuousOn_const Set.Ioo_subset_Icc_self (closure_Ioo hT.ne).ge ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp [h t (Set.Ioc_subset_Icc_self ht) x hx]

/-- Exact-zero characterization of `continuousCompositePINNLoss` under positive weights. -/
theorem continuousCompositePINNLoss_eq_zero_iff {B' : Type*} [NormedAddCommGroup B']
    [TopologicalSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {Ω : Set X} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_fin : μ Ω ≠ ⊤)
    {lam_ic lam_bc lam_r T : ℝ} (hic : 0 < lam_ic) (hbc : 0 < lam_bc) (hr : 0 < lam_r)
    (hT : 0 < T) {N : (ℝ → X → Y) → ℝ → X → Y} {g : X → Y}
    {B : (ℝ → X → Y) → ℝ → X → B'} {x_bc : X} {u : ℝ → X → Y}
    (hcont_ic : ContinuousOn (fun x ↦ u 0 x - g x) Ω)
    (hint_ic : IntegrableOn (fun x ↦ ‖u 0 x - g x‖ ^ 2) Ω μ)
    (hcont_bc : ContinuousOn (fun t ↦ B u t x_bc) (Set.Icc 0 T))
    (hcont_r : ContinuousOn (Function.uncurry (pdeResidual N u)) (Set.Icc 0 T ×ˢ Ω))
    (hint_rx : ∀ t ∈ Set.Ioo 0 T, IntegrableOn (fun x ↦ ‖pdeResidual N u t x‖ ^ 2) Ω μ)
    (hint_rt : IntervalIntegrable (fun t ↦ ∫ x in Ω, ‖pdeResidual N u t x‖ ^ 2 ∂μ) volume 0 T) :
    continuousCompositePINNLoss lam_ic lam_bc lam_r μ Ω T N g B x_bc u = 0 ↔
      (∀ x ∈ Ω, u 0 x = g x) ∧ (∀ t ∈ Set.Icc 0 T, B u t x_bc = 0) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, pdeResidual N u t x = 0) := by
  have h1 := mul_nonneg hic.le (continuousICLoss_nonneg μ Ω g u)
  have h2 := mul_nonneg hbc.le (continuousBCLoss_nonneg hT.le B x_bc u)
  have h3 := mul_nonneg hr.le (continuousResidualLoss_nonneg μ Ω hT.le N u)
  rw [continuousCompositePINNLoss_def, add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3,
    add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, or_iff_right hic.ne',
    mul_eq_zero, or_iff_right hbc.ne', mul_eq_zero, or_iff_right hr.ne',
    continuousICLoss_eq_zero_iff hΩ hΩ_ne hΩ_fin hcont_ic hint_ic,
    continuousBCLoss_eq_zero_iff hT hcont_bc,
    continuousResidualLoss_eq_zero_iff hΩ hΩ_ne hΩ_fin hT hcont_r hint_rx hint_rt, and_assoc]

/-- Global optimality of an exact solution for `continuousCompositePINNLoss`. -/
theorem isMinOn_continuousCompositePINNLoss_of_exact {lam_ic lam_bc lam_r T : ℝ}
    (hic : 0 ≤ lam_ic) (hbc : 0 ≤ lam_bc) (hr : 0 ≤ lam_r) (hT : 0 ≤ T)
    (μ : Measure X) (Ω : Set X) (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y)
    (B : (ℝ → X → Y) → ℝ → X → B_sp) (x_bc : X) {u : ℝ → X → Y}
    (hu_ic : ∀ x ∈ Ω, u 0 x = g x) (hu_bc : ∀ t ∈ Set.Icc 0 T, B u t x_bc = 0)
    (hu_r : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, pdeResidual N u t x = 0) :
    IsMinOn (continuousCompositePINNLoss lam_ic lam_bc lam_r μ Ω T N g B x_bc) Set.univ u := by
  intro v _
  have hic0 : continuousICLoss μ Ω g u = 0 := by
    rw [continuousICLoss_def,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hu_ic x hx], mul_zero]
  have hbc0 : continuousBCLoss T B x_bc u = 0 := by
    rw [continuousBCLoss_def, intervalIntegral.integral_of_le hT,
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        simp [hu_bc t (Set.Ioc_subset_Icc_self ht)], mul_zero]
  have hr0 : continuousResidualLoss μ Ω T N u = 0 := by
    rw [continuousResidualLoss_def, intervalIntegral.integral_of_le hT,
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          simp [hu_r t (Set.Ioc_subset_Icc_self ht) x hx], mul_zero]
  rw [continuousCompositePINNLoss_def, hic0, hbc0, hr0]; simp only [mul_zero, add_zero]
  exact continuousCompositePINNLoss_nonneg hic hbc hr hT μ Ω N g B x_bc v
end ContinuousComposite

/-! ### 2. Time-Domain Extension and Distributional Reformulation -/

section TimeExt
variable {X Y : Type*} [AddCommMonoid Y] [Module ℝ Y]

/-- Time-extended field `heavisideStep (-t) • g x + heavisideStep t • u t x`. -/
def timeExtended (u : ℝ → X → Y) (g : X → Y) (t : ℝ) (x : X) : Y :=
  heavisideStep (-t) • g x + heavisideStep t • u t x
/-- Definitional expansion of `timeExtended`. -/
theorem timeExtended_def (u : ℝ → X → Y) (g : X → Y) (t : ℝ) (x : X) :
    timeExtended u g t x = heavisideStep (-t) • g x + heavisideStep t • u t x := by rfl
/-- On negative times `t < 0`, `timeExtended u g t x = g x`. -/
@[simp] theorem timeExtended_of_neg (u : ℝ → X → Y) (g : X → Y) {t : ℝ} (ht : t < 0) (x : X) :
    timeExtended u g t x = g x := by
  rw [timeExtended_def, heavisideStep_of_pos (neg_pos.mpr ht), heavisideStep_of_neg ht]; simp
/-- On positive times `0 < t`, `timeExtended u g t x = u t x`. -/
@[simp] theorem timeExtended_of_pos (u : ℝ → X → Y) (g : X → Y) {t : ℝ} (ht : 0 < t) (x : X) :
    timeExtended u g t x = u t x := by
  rw [timeExtended_def, heavisideStep_of_neg (neg_lt_zero.mpr ht), heavisideStep_of_pos ht]; simp
/-- At `t = 0`, `timeExtended u g 0 x = (1 / 2 : ℝ) • (g x + u 0 x)`. -/
@[simp] theorem timeExtended_zero (u : ℝ → X → Y) (g : X → Y) (x : X) :
    timeExtended u g 0 x = (1 / 2 : ℝ) • (g x + u 0 x) := by
  rw [timeExtended_def, neg_zero, heavisideStep_zero, smul_add]
/-- When `u 0 x = g x`, `timeExtended u g 0 x = g x`. -/
theorem timeExtended_zero_of_ic {u : ℝ → X → Y} {g : X → Y} {x : X} (hic : u 0 x = g x) :
    timeExtended u g 0 x = g x := by
  rw [timeExtended_zero, hic, ← two_smul ℝ (g x), smul_smul]; norm_num
end TimeExt

private lemma locallyIntegrableOn_ite_pos {h : ℝ → ℝ} (hc : Continuous h) :
    LocallyIntegrableOn (fun t : ℝ ↦ if 0 < t then h t else 0) (⊤ : Opens ℝ) volume := by
  rw [Opens.coe_top, locallyIntegrableOn_univ]
  refine hc.norm.locallyIntegrable.mono
    (Measurable.ite measurableSet_Ioi hc.measurable measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]; split_ifs <;> simp

private lemma ofFun_mul_heaviside_eq_ite {h : ℝ → ℝ} :
    Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ h t * heavisideStep t) volume ⊤ =
      Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ if 0 < t then h t else 0) volume ⊤ := by
  refine Distribution.ofFun_congr_ae ?_
  filter_upwards [ae_restrict_of_ae heavisideStep_ae_eq_indicator_Ioi] with t ht
  by_cases hpos : 0 < t <;> simp [ht, hpos]

/-- Distributional time-derivative jump identity:
`∂_1 (ofFun U) = ofFun (fun t ↦ if 0 < t then deriv u t else 0) + (u 0 - g) • delta 0`. -/
theorem lineDerivOp_timeExtended_ofFun {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (g : ℝ) :
    ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ)
        (fun t ↦ heavisideStep (-t) * g + heavisideStep t * u t) volume ⊤) =
      Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ if 0 < t then deriv u t else 0) volume ⊤ +
        (u 0 - g) • Distribution.delta (0 : ℝ) := by
  have hU_loc := locallyIntegrableOn_heaviside_comb (continuous_const (y := g)) hu.continuous
  have hdu_loc := locallyIntegrableOn_ite_pos (hu.continuous_deriv le_rfl)
  ext φ
  rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.ofFun_apply hU_loc,
    add_apply, smul_apply, Distribution.ofFun_apply hdu_loc, Distribution.delta_apply]
  have hderiv_φ := TestFunction.lineDerivOp_one_apply_eq_deriv φ
  have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hint_full : Integrable (fun t : ℝ ↦ deriv φ t *
      (heavisideStep (-t) * g + heavisideStep t * u t)) volume :=
    ((∂_{(1 : ℝ)} φ).integrable_smul hU_loc).congr (Eventually.of_forall fun t ↦ by
      dsimp only; rw [smul_eq_mul, hderiv_φ])
  have hsplit := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint_full
  rw [Set.compl_Ioi] at hsplit
  have hIic : ∫ t in Set.Iic (0 : ℝ), deriv φ t *
      (heavisideStep (-t) * g + heavisideStep t * u t) = g * φ 0 := by
    have hcongr : (fun t : ℝ ↦ deriv φ t * (heavisideStep (-t) * g + heavisideStep t * u t)) =ᵐ[
        volume.restrict (Set.Iic (0 : ℝ))] fun t : ℝ ↦ g * deriv φ t := by
      filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ t : ℝ ∂volume, t ≠ 0),
        ae_restrict_mem measurableSet_Iic] with t ht0 ht_le
      have hlt := lt_of_le_of_ne ht_le ht0
      rw [heavisideStep_of_pos (neg_pos.mpr hlt), heavisideStep_of_neg hlt]; ring
    rw [integral_congr_ae hcongr, integral_const_mul,
      HasCompactSupport.integral_Iic_deriv_eq hφ1 φ.hasCompactSupport 0]
  have hprod_int1 : IntegrableOn (fun t : ℝ ↦ deriv φ t * u t) (Set.Ioi 0) :=
    ((hφ1.continuous_deriv le_rfl).mul hu.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.deriv.mul_right |>.integrableOn
  have hprod_int2 : IntegrableOn (fun t : ℝ ↦ φ t * deriv u t) (Set.Ioi 0) :=
    (φ.continuous.mul (hu.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right |>.integrableOn
  have hIoi_ibp := HasCompactSupport.integral_Ioi_deriv_eq
    (hφ1.mul hu) φ.hasCompactSupport.mul_right 0
  rw [show deriv (fun x ↦ φ x * u x) = fun t ↦ deriv φ t * u t + φ t * deriv u t from
    funext fun t ↦ deriv_mul (hφ1.differentiable one_ne_zero t) (hu.differentiable one_ne_zero t),
    integral_add hprod_int1 hprod_int2] at hIoi_ibp
  have hIoi : ∫ t in Set.Ioi (0 : ℝ), deriv φ t *
      (heavisideStep (-t) * g + heavisideStep t * u t) =
      -(φ 0 * u 0) - ∫ t in Set.Ioi (0 : ℝ), φ t * deriv u t := by
    have hcongr : (fun t : ℝ ↦ deriv φ t * (heavisideStep (-t) * g + heavisideStep t * u t)) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ ↦ deriv φ t * u t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [heavisideStep_of_neg (neg_lt_zero.mpr ht), heavisideStep_of_pos ht]; ring
    rw [integral_congr_ae hcongr]; linarith
  have hdu_int : ∫ t : ℝ, φ t • (if 0 < t then deriv u t else 0) =
      ∫ t in Set.Ioi (0 : ℝ), φ t * deriv u t := by
    rw [show (fun t : ℝ ↦ φ t • (if 0 < t then deriv u t else 0)) =
      Set.indicator (Set.Ioi (0 : ℝ)) (fun t ↦ φ t * deriv u t) from
      funext fun t ↦ by by_cases ht : 0 < t <;> simp [ht], integral_indicator measurableSet_Ioi]
  have hlhs_congr : (fun t : ℝ ↦ (∂_{(1 : ℝ)} φ) t •
      (heavisideStep (-t) * g + heavisideStep t * u t)) =
      fun t : ℝ ↦ deriv φ t * (heavisideStep (-t) * g + heavisideStep t * u t) :=
    funext fun t ↦ by rw [smul_eq_mul, hderiv_φ]
  rw [hlhs_congr, ← hsplit, hIoi, hIic, hdu_int, smul_eq_mul]; ring

/-- Smooth Leibniz derivation of `(u - g) • heavisideDist`. -/
theorem lineDerivOp_smulLeftCLM_heavisideDist {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (g : ℝ) :
    ∂_{(1 : ℝ)} (Distribution.smulLeftCLM (hu.sub (contDiff_const (c := g))) heavisideDist) =
      Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ if 0 < t then deriv u t else 0) volume ⊤ +
        (u 0 - g) • Distribution.delta (0 : ℝ) := by
  have hsub_deriv : Distribution.lineDerivFun (1 : ℝ) (fun t ↦ u t - g) = deriv u := by
    rw [Distribution.lineDerivFun_one_eq_deriv]; ext t; exact deriv_sub_const g
  rw [Distribution.lineDerivOp_smulLeftCLM (hu.sub (contDiff_const (c := g))) heavisideDist 1,
    lineDerivOp_heavisideDist, Distribution.smulLeftCLM_delta, heavisideDist_def,
    Distribution.smulLeftCLM_ofFun _ locallyIntegrableOn_heavisideStep]
  congr 1; refine Distribution.ofFun_congr_ae ?_
  filter_upwards [ae_restrict_of_ae heavisideStep_ae_eq_indicator_Ioi] with t ht
  rw [smul_eq_mul, hsub_deriv, ht]; by_cases hpos : 0 < t <;> simp [hpos]

/-- Distributional reformulated temporal PDE residual. -/
def timeReformulatedResidualDist (u : ℝ → ℝ) (g : ℝ) (n_u : ℝ → ℝ) (n_g : ℝ) :
    𝓓'((⊤ : Opens ℝ), ℝ) :=
  ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ)
      (fun t ↦ heavisideStep (-t) * g + heavisideStep t * u t) volume ⊤) +
    Distribution.ofFun (⊤ : Opens ℝ)
      (fun t ↦ n_g * heavisideStep (-t) + n_u t * heavisideStep t) volume ⊤ -
    Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ n_g * heavisideStep (-t)) volume ⊤
/-- Definitional expansion of `timeReformulatedResidualDist`. -/
theorem timeReformulatedResidualDist_def (u : ℝ → ℝ) (g : ℝ) (n_u : ℝ → ℝ) (n_g : ℝ) :
    timeReformulatedResidualDist u g n_u n_g =
      ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ)
          (fun t ↦ heavisideStep (-t) * g + heavisideStep t * u t) volume ⊤) +
        Distribution.ofFun (⊤ : Opens ℝ)
          (fun t ↦ n_g * heavisideStep (-t) + n_u t * heavisideStep t) volume ⊤ -
        Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ n_g * heavisideStep (-t)) volume ⊤ := by rfl

/-- Expansion of `timeReformulatedResidualDist` into its regular residual and Dirac jump. -/
theorem timeReformulatedResidualDist_eq {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (g : ℝ)
    {n_u : ℝ → ℝ} (hn : Continuous n_u) (n_g : ℝ) :
    timeReformulatedResidualDist u g n_u n_g =
      Distribution.ofFun (⊤ : Opens ℝ)
          (fun t ↦ if 0 < t then deriv u t + n_u t else 0) volume ⊤ +
        (u 0 - g) • Distribution.delta (0 : ℝ) := by
  have h1 : LocallyIntegrableOn (fun t ↦ n_g * heavisideStep (-t)) (⊤ : Opens ℝ) volume := by
    simpa [mul_comm] using
      locallyIntegrableOn_heaviside_comb (continuous_const (y := n_g)) continuous_zero
  have h2 : LocallyIntegrableOn (fun t ↦ n_u t * heavisideStep t) (⊤ : Opens ℝ) volume := by
    simpa [mul_comm] using locallyIntegrableOn_heaviside_comb continuous_zero hn
  have hcombine :
      Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ if 0 < t then deriv u t else 0) volume ⊤ +
          Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ if 0 < t then n_u t else 0) volume ⊤ =
        Distribution.ofFun (⊤ : Opens ℝ)
          (fun t ↦ if 0 < t then deriv u t + n_u t else 0) volume ⊤ := by
    rw [← Distribution.ofFun_add (locallyIntegrableOn_ite_pos (hu.continuous_deriv le_rfl))
      (locallyIntegrableOn_ite_pos hn)]
    congr 1; ext t; by_cases ht : 0 < t <;> simp [ht]
  rw [timeReformulatedResidualDist_def, lineDerivOp_timeExtended_ofFun hu g,
    show (fun t ↦ n_g * heavisideStep (-t) + n_u t * heavisideStep t) =
      (fun t ↦ n_g * heavisideStep (-t)) + (fun t ↦ n_u t * heavisideStep t) from rfl,
    Distribution.ofFun_add h1 h2, add_sub_assoc, add_assoc, add_sub_cancel_left,
    ofFun_mul_heaviside_eq_ite, ← hcombine]
  abel

/-- `timeReformulatedResidualDist` vanishes iff `u'(t) + n_u(t) = 0` on `[0, ∞)` and `u 0 = g`. -/
theorem timeExtended_distributional_sol_iff {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (g : ℝ)
    {n_u : ℝ → ℝ} (hn : Continuous n_u) (n_g : ℝ) :
    timeReformulatedResidualDist u g n_u n_g = 0 ↔
      (∀ t ≥ 0, deriv u t + n_u t = 0) ∧ u 0 = g := by
  rw [timeReformulatedResidualDist_eq hu g hn n_g]
  constructor
  · intro hR
    have hcont : Continuous (fun t ↦ deriv u t + n_u t) := (hu.continuous_deriv le_rfl).add hn
    have hloc_top := locallyIntegrableOn_ite_pos hcont
    have hae : ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioi (0 : ℝ) →
        (if 0 < t then deriv u t + n_u t else 0) = 0 := by
      refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hloc_top.mono_set (Set.subset_univ _)) fun ψ hψ hψc hψs ↦ ?_
      let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨ψ, hψ, hψc, fun _ _ ↦ trivial⟩
      have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ (hψs hmem).ne' rfl
      have heval := DFunLike.congr_fun hR φ
      rw [add_apply, smul_apply, Distribution.delta_apply, hφ0, smul_zero, add_zero, zero_apply,
        Distribution.ofFun_apply hloc_top] at heval
      exact heval
    have hae_Ioi : (fun t ↦ deriv u t + n_u t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 :=
      (ae_restrict_iff' measurableSet_Ioi).mpr
        (hae.mono fun t ht htIoi ↦ by simpa [Set.mem_Ioi.mp htIoi] using ht htIoi)
    have hIci : EqOn (fun t ↦ deriv u t + n_u t) 0 (Set.Ici (0 : ℝ)) := by
      rw [← closure_Ioi (0 : ℝ)]
      exact (Measure.eqOn_open_of_ae_eq hae_Ioi isOpen_Ioi hcont.continuousOn
        continuousOn_const).closure hcont continuous_const
    have hzero_fun : (fun t : ℝ ↦ if 0 < t then deriv u t + n_u t else 0) = 0 := by
      ext t; by_cases ht : 0 < t; · simp [ht, show deriv u t + n_u t = 0 from hIci ht.le]
      · simp [ht]
    rw [hzero_fun, Distribution.ofFun_zero, zero_add] at hR
    have hcoef := (smul_eq_zero.mp hR).resolve_right (Distribution.delta_ne_zero_of_mem trivial)
    exact ⟨fun t ht ↦ hIci ht, sub_eq_zero.mp hcoef⟩
  · rintro ⟨hode, hic⟩
    have hzero_fun : (fun t : ℝ ↦ if 0 < t then deriv u t + n_u t else 0) = 0 := by
      ext t; by_cases ht : 0 < t; · simp [ht, hode t ht.le]
      · simp [ht]
    rw [hzero_fun, Distribution.ofFun_zero, hic, sub_self, zero_smul, add_zero]

/-- Direct nonlinear spatial-operator distributional characterization: for any spatial operator
`N_x : (X → ℝ) → X → ℝ`, field `u : ℝ → X → ℝ`, initial datum `g : X → ℝ`, and point `x : X`,
when `t ↦ u t x` is `C^1` and `t ↦ N_x (u t) x` is continuous, the distributional equation
`∂_t U + N_x[U] - N_x[g] χ(-t) = 0` at `x` holds iff `u_t(t, x) + N_x[u(t)](x) = 0` for all
`t ≥ 0` and `u(0, x) = g(x)`. -/
theorem timeExtended_spatialOp_distributional_sol_iff {X : Type*}
    (N_x : (X → ℝ) → X → ℝ) (u : ℝ → X → ℝ) (g : X → ℝ) (x : X)
    (hu : ContDiff ℝ 1 (fun t ↦ u t x)) (hn : Continuous (fun t ↦ N_x (u t) x)) :
    ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ timeExtended u g t x) volume ⊤) +
        Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ N_x (timeExtended u g t) x) volume ⊤ -
        Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ N_x g x * heavisideStep (-t)) volume ⊤ = 0 ↔
      (∀ t ≥ 0, deriv (fun s ↦ u s x) t + N_x (u t) x = 0) ∧ u 0 x = g x := by
  have hNx_ae : Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ N_x (timeExtended u g t) x) volume ⊤ =
      Distribution.ofFun (⊤ : Opens ℝ)
        (fun t ↦ N_x g x * heavisideStep (-t) + N_x (u t) x * heavisideStep t) volume ⊤ := by
    refine Distribution.ofFun_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ t : ℝ ∂volume, t ≠ 0)] with t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [show timeExtended u g t = g from funext fun y ↦ timeExtended_of_neg u g hlt y,
        heavisideStep_of_pos (neg_pos.mpr hlt), heavisideStep_of_neg hlt]; ring
    · rw [show timeExtended u g t = u t from funext fun y ↦ timeExtended_of_pos u g hgt y,
        heavisideStep_of_neg (neg_lt_zero.mpr hgt), heavisideStep_of_pos hgt]; ring
  rw [hNx_ae]
  exact timeExtended_distributional_sol_iff hu (g x) hn (N_x g x)

/-! ### 3. Continuous and Discrete Regularized MSE & MAE Losses -/

section ContinuousReformulated
variable {X Y : Type*} [MeasurableSpace X] [SeminormedAddCommGroup Y]

/-- Continuous Cauchy-regularized single-term MSE loss with regularization width `σ`. -/
def continuousReformulatedLoss (μ : Measure X) (Ω : Set X) (T σ : ℝ)
    (R : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (u : ℝ → X → Y) : ℝ :=
  T⁻¹ * (μ.real Ω)⁻¹ * (∫ t in (0 : ℝ)..T, ∫ x in Ω, ‖R u t x‖ ^ 2 ∂μ) +
    T⁻¹ * (μ.real Ω)⁻¹ * (2 * ∫ x in Ω, ‖R u 0 x‖ * ‖u 0 x - g x‖ ∂μ +
      cauchyKernelUnnorm σ 0 * ∫ x in Ω, ‖u 0 x - g x‖ ^ 2 ∂μ)
/-- Definitional expansion of `continuousReformulatedLoss`. -/
theorem continuousReformulatedLoss_def (μ : Measure X) (Ω : Set X) (T σ : ℝ)
    (R : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (u : ℝ → X → Y) :
    continuousReformulatedLoss μ Ω T σ R g u =
      T⁻¹ * (μ.real Ω)⁻¹ * (∫ t in (0 : ℝ)..T, ∫ x in Ω, ‖R u t x‖ ^ 2 ∂μ) +
        T⁻¹ * (μ.real Ω)⁻¹ * (2 * ∫ x in Ω, ‖R u 0 x‖ * ‖u 0 x - g x‖ ∂μ +
          cauchyKernelUnnorm σ 0 * ∫ x in Ω, ‖u 0 x - g x‖ ^ 2 ∂μ) := by rfl

/-- Nonnegativity of `continuousReformulatedLoss` whenever `0 ≤ T` and `0 ≤ σ`. -/
theorem continuousReformulatedLoss_nonneg (μ : Measure X) (Ω : Set X) {T σ : ℝ}
    (hT : 0 ≤ T) (hσ : 0 ≤ σ) (R : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (u : ℝ → X → Y) :
    0 ≤ continuousReformulatedLoss μ Ω T σ R g u := by
  have hpref : 0 ≤ T⁻¹ * (μ.real Ω)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hT) (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hcauchy : 0 ≤ cauchyKernelUnnorm σ 0 := by
    rw [cauchyKernelUnnorm_def]; exact div_nonneg hσ (by positivity)
  rw [continuousReformulatedLoss_def]
  exact add_nonneg (mul_nonneg hpref (intervalIntegral.integral_nonneg hT fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg hpref (add_nonneg
      (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (mul_nonneg hcauchy (integral_nonneg fun _ ↦ sq_nonneg _))))

/-- For `σ ≠ 0`, `cauchyKernelUnnorm σ 0` in `continuousReformulatedLoss` evaluates to `σ⁻¹`. -/
theorem continuousReformulatedLoss_of_ne_zero (μ : Measure X) (Ω : Set X) (T : ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) (R : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (u : ℝ → X → Y) :
    continuousReformulatedLoss μ Ω T σ R g u =
      T⁻¹ * (μ.real Ω)⁻¹ * (∫ t in (0 : ℝ)..T, ∫ x in Ω, ‖R u t x‖ ^ 2 ∂μ) +
        T⁻¹ * (μ.real Ω)⁻¹ * (2 * ∫ x in Ω, ‖R u 0 x‖ * ‖u 0 x - g x‖ ∂μ +
          σ⁻¹ * ∫ x in Ω, ‖u 0 x - g x‖ ^ 2 ∂μ) := by
  rw [continuousReformulatedLoss_def, cauchyKernelUnnorm_zero hσ]

/-- Specialization of `continuousReformulatedLoss` at step width `σ = T / N_t`. -/
theorem continuousReformulatedLoss_step_size (μ : Measure X) (Ω : Set X) {T : ℝ} (hT : T ≠ 0)
    {N_t : ℕ} (hNt : N_t ≠ 0) (R : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (u : ℝ → X → Y) :
    continuousReformulatedLoss μ Ω T (T / (N_t : ℝ)) R g u =
      T⁻¹ * (μ.real Ω)⁻¹ * (∫ t in (0 : ℝ)..T, ∫ x in Ω, ‖R u t x‖ ^ 2 ∂μ) +
        T⁻¹ * (μ.real Ω)⁻¹ * (2 * ∫ x in Ω, ‖R u 0 x‖ * ‖u 0 x - g x‖ ∂μ +
          ((N_t : ℝ) / T) * ∫ x in Ω, ‖u 0 x - g x‖ ^ 2 ∂μ) := by
  rw [continuousReformulatedLoss_of_ne_zero μ Ω T (div_ne_zero hT (Nat.cast_ne_zero.mpr hNt)),
    inv_div]
end ContinuousReformulated

section ContinuousMAE
variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Continuous integral MAE loss over `[0, T] × Ω` and the initial slice `t = 0`. -/
def continuousMAELoss (μ : Measure X) (Ω : Set X) (T : ℝ)
    (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (u : ℝ → X → Y) : ℝ :=
  T⁻¹ * (μ.real Ω)⁻¹ *
    ((∫ t in (0 : ℝ)..T, ∫ x in Ω, ‖pdeResidual N u t x‖ ∂μ) + ∫ x in Ω, ‖u 0 x - g x‖ ∂μ)
/-- Definitional expansion of `continuousMAELoss`. -/
theorem continuousMAELoss_def (μ : Measure X) (Ω : Set X) (T : ℝ)
    (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (u : ℝ → X → Y) :
    continuousMAELoss μ Ω T N g u = T⁻¹ * (μ.real Ω)⁻¹ *
      ((∫ t in (0 : ℝ)..T, ∫ x in Ω, ‖pdeResidual N u t x‖ ∂μ) +
        ∫ x in Ω, ‖u 0 x - g x‖ ∂μ) := by rfl
/-- Nonnegativity of `continuousMAELoss` whenever `0 ≤ T`. -/
theorem continuousMAELoss_nonneg (μ : Measure X) (Ω : Set X) {T : ℝ} (hT : 0 ≤ T)
    (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y) (u : ℝ → X → Y) :
    0 ≤ continuousMAELoss μ Ω T N g u :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr hT) (inv_nonneg.mpr ENNReal.toReal_nonneg))
    (add_nonneg (intervalIntegral.integral_nonneg hT fun _ _ ↦ integral_nonneg fun _ ↦
      norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
end ContinuousMAE

section DiscreteRegularizedLoss
variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι_x : Type*} [Fintype ι_x]

/-- Discrete regularized single-term MSE loss over time nodes `t` and spatial mesh `x_grid`. -/
def discreteReformulatedLoss (N_t : ℕ) (T : ℝ) (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y)
    (t : Fin (N_t + 1) → ℝ) (x_grid : ι_x → X) (u : ℝ → X → Y) : ℝ :=
  ((N_t : ℝ) * (Fintype.card ι_x : ℝ))⁻¹ *
      ∑ i : Fin (N_t + 1), ∑ n : ι_x, ‖pdeResidual N u (t i) (x_grid n)‖ ^ 2 +
    (T * (Fintype.card ι_x : ℝ))⁻¹ *
      (2 * ∑ n : ι_x, ‖pdeResidual N u (t 0) (x_grid n)‖ * ‖u (t 0) (x_grid n) - g (x_grid n)‖ +
        ((N_t : ℝ) / T) * ∑ n : ι_x, ‖u (t 0) (x_grid n) - g (x_grid n)‖ ^ 2)

/-- Discrete MAE loss over time nodes `t` and spatial mesh `x_grid`. -/
def discreteMAELoss (N_t : ℕ) (T : ℝ) (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y)
    (t : Fin (N_t + 1) → ℝ) (x_grid : ι_x → X) (u : ℝ → X → Y) : ℝ :=
  ((N_t : ℝ) * (Fintype.card ι_x : ℝ))⁻¹ *
      ∑ i : Fin (N_t + 1), ∑ n : ι_x, ‖pdeResidual N u (t i) (x_grid n)‖ +
    (T * (Fintype.card ι_x : ℝ))⁻¹ * ∑ n : ι_x, ‖u (t 0) (x_grid n) - g (x_grid n)‖

section Defs
variable (N_t : ℕ) (T : ℝ) (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y)
  (t : Fin (N_t + 1) → ℝ) (x_grid : ι_x → X) (u : ℝ → X → Y)
/-- Definitional expansion of `discreteReformulatedLoss`. -/
theorem discreteReformulatedLoss_def :
    discreteReformulatedLoss N_t T N g t x_grid u =
      ((N_t : ℝ) * (Fintype.card ι_x : ℝ))⁻¹ *
          ∑ i : Fin (N_t + 1), ∑ n : ι_x, ‖pdeResidual N u (t i) (x_grid n)‖ ^ 2 +
        (T * (Fintype.card ι_x : ℝ))⁻¹ *
          (2 * ∑ n : ι_x,
              ‖pdeResidual N u (t 0) (x_grid n)‖ * ‖u (t 0) (x_grid n) - g (x_grid n)‖ +
            ((N_t : ℝ) / T) * ∑ n : ι_x, ‖u (t 0) (x_grid n) - g (x_grid n)‖ ^ 2) := by rfl
/-- Definitional expansion of `discreteMAELoss`. -/
theorem discreteMAELoss_def :
    discreteMAELoss N_t T N g t x_grid u =
      ((N_t : ℝ) * (Fintype.card ι_x : ℝ))⁻¹ *
          ∑ i : Fin (N_t + 1), ∑ n : ι_x, ‖pdeResidual N u (t i) (x_grid n)‖ +
        (T * (Fintype.card ι_x : ℝ))⁻¹ * ∑ n : ι_x, ‖u (t 0) (x_grid n) - g (x_grid n)‖ := by rfl
end Defs

/-- Nonnegativity of `discreteReformulatedLoss` whenever `0 ≤ T`. -/
theorem discreteReformulatedLoss_nonneg (N_t : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y)
    (t : Fin (N_t + 1) → ℝ) (x_grid : ι_x → X) (u : ℝ → X → Y) :
    0 ≤ discreteReformulatedLoss N_t T N g t x_grid u := by
  rw [discreteReformulatedLoss_def]; positivity

/-- Nonnegativity of `discreteMAELoss` whenever `0 ≤ T`. -/
theorem discreteMAELoss_nonneg (N_t : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y)
    (t : Fin (N_t + 1) → ℝ) (x_grid : ι_x → X) (u : ℝ → X → Y) :
    0 ≤ discreteMAELoss N_t T N g t x_grid u := by
  rw [discreteMAELoss_def]; positivity

private lemma double_sum_nonneg_eq_zero {α β : Type*} [Fintype α] [Fintype β] {f : α → β → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (h : ∑ a : α, ∑ b : β, f a b = 0) (a : α) (b : β) : f a b = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hf x y] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hf a y).mp
    (h a (Finset.mem_univ a)) b (Finset.mem_univ b)

/-- Exact-zero characterization of `discreteReformulatedLoss` on a nonempty spatial mesh. -/
theorem discreteReformulatedLoss_eq_zero_iff {N_t : ℕ} (hNt : 0 < N_t) {T : ℝ} (hT : 0 < T)
    [Nonempty ι_x] (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y)
    (t : Fin (N_t + 1) → ℝ) (x_grid : ι_x → X) (u : ℝ → X → Y) :
    discreteReformulatedLoss N_t T N g t x_grid u = 0 ↔
      (∀ i : Fin (N_t + 1), ∀ n : ι_x, pdeResidual N u (t i) (x_grid n) = 0) ∧
        (∀ n : ι_x, u (t 0) (x_grid n) = g (x_grid n)) := by
  have hcard : (0 : ℝ) < (Fintype.card ι_x : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNtR : (0 : ℝ) < (N_t : ℝ) := Nat.cast_pos.mpr hNt
  rw [discreteReformulatedLoss_def, add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    mul_eq_zero, or_iff_right (show ((N_t : ℝ) * (Fintype.card ι_x : ℝ))⁻¹ ≠ 0 by positivity),
    mul_eq_zero, or_iff_right (show (T * (Fintype.card ι_x : ℝ))⁻¹ ≠ 0 by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    mul_eq_zero, or_iff_right two_ne_zero,
    mul_eq_zero, or_iff_right (show (N_t : ℝ) / T ≠ 0 by positivity)]
  refine ⟨fun ⟨hres, _, hic⟩ ↦ ?_, fun ⟨hres, hic⟩ ↦ by simp [hres, hic]⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hic
  exact ⟨fun i n ↦ by simpa using double_sum_nonneg_eq_zero (fun _ _ ↦ sq_nonneg _) hres i n,
    fun n ↦ by simpa [sub_eq_zero] using hic n (Finset.mem_univ n)⟩

/-- Exact-zero characterization of `discreteMAELoss` on a nonempty spatial mesh. -/
theorem discreteMAELoss_eq_zero_iff {N_t : ℕ} (hNt : 0 < N_t) {T : ℝ} (hT : 0 < T)
    [Nonempty ι_x] (N : (ℝ → X → Y) → ℝ → X → Y) (g : X → Y)
    (t : Fin (N_t + 1) → ℝ) (x_grid : ι_x → X) (u : ℝ → X → Y) :
    discreteMAELoss N_t T N g t x_grid u = 0 ↔
      (∀ i : Fin (N_t + 1), ∀ n : ι_x, pdeResidual N u (t i) (x_grid n) = 0) ∧
        (∀ n : ι_x, u (t 0) (x_grid n) = g (x_grid n)) := by
  have hcard : (0 : ℝ) < (Fintype.card ι_x : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNtR : (0 : ℝ) < (N_t : ℝ) := Nat.cast_pos.mpr hNt
  rw [discreteMAELoss_def, add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    mul_eq_zero, or_iff_right (show ((N_t : ℝ) * (Fintype.card ι_x : ℝ))⁻¹ ≠ 0 by positivity),
    mul_eq_zero, or_iff_right (show (T * (Fintype.card ι_x : ℝ))⁻¹ ≠ 0 by positivity)]
  refine ⟨fun ⟨hres, hic⟩ ↦ ?_, fun ⟨hres, hic⟩ ↦ by simp [hres, hic]⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _] at hic
  exact ⟨fun i n ↦ by simpa using double_sum_nonneg_eq_zero (fun _ _ ↦ norm_nonneg _) hres i n,
    fun n ↦ by simpa [sub_eq_zero] using hic n (Finset.mem_univ n)⟩
end DiscreteRegularizedLoss

/-- Cross-term squared-sum majorization `|a + b| ^ 2 ≤ |a| ^ 2 + 2 * |a * b| + |b| ^ 2`. -/
theorem sq_add_le_sq_add_two_mul_abs_add_sq (a b : ℝ) :
    |a + b| ^ 2 ≤ |a| ^ 2 + 2 * |a * b| + |b| ^ 2 := by
  rw [sq_abs, sq_abs, sq_abs]
  linarith [le_abs_self (a * b), show (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 by ring]

/-! ### 4. Space-Time Extension and Boundary-Forcing Sign Discrepancy -/

section Extensions
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Spatially extended field equal to `u` on `(X₁, X₂)` and boundary data `f₁`, `f₂` outside. -/
def spatialExtended (u : ℝ → ℝ → Y) (f₁ f₂ : ℝ → Y) (X₁ X₂ t x : ℝ) : Y :=
  (heavisideStep (x - X₁) - heavisideStep (x - X₂)) • u t x +
    heavisideStep (X₁ - x) • f₁ t + heavisideStep (x - X₂) • f₂ t
/-- Space-time extended field extending `u` from `(0, ∞) × (X₁, X₂)` to `ℝ × ℝ`. -/
def spaceTimeExtended (u : ℝ → ℝ → Y) (g : ℝ → Y) (f₁ f₂ : ℝ → Y) (X₁ X₂ t x : ℝ) : Y :=
  heavisideStep (-t) • g x +
    heavisideStep t • (heavisideStep (x - X₁) - heavisideStep (x - X₂)) • u t x +
    heavisideStep t • (heavisideStep (X₁ - x) • f₁ t + heavisideStep (x - X₂) • f₂ t)

section API
variable (u : ℝ → ℝ → Y) (g f₁ f₂ : ℝ → Y) (X₁ X₂ : ℝ)
/-- Definitional expansion of `spatialExtended`. -/
theorem spatialExtended_def (t x : ℝ) :
    spatialExtended u f₁ f₂ X₁ X₂ t x =
      (heavisideStep (x - X₁) - heavisideStep (x - X₂)) • u t x +
        heavisideStep (X₁ - x) • f₁ t + heavisideStep (x - X₂) • f₂ t := by rfl
/-- Definitional expansion of `spaceTimeExtended`. -/
theorem spaceTimeExtended_def (t x : ℝ) :
    spaceTimeExtended u g f₁ f₂ X₁ X₂ t x =
      heavisideStep (-t) • g x +
        heavisideStep t • (heavisideStep (x - X₁) - heavisideStep (x - X₂)) • u t x +
        heavisideStep t • (heavisideStep (X₁ - x) • f₁ t + heavisideStep (x - X₂) • f₂ t) := by rfl
/-- Decomposition `spaceTimeExtended = timeExtended (spatialExtended ...)`. -/
theorem spaceTimeExtended_eq_timeExtended_spatialExtended (t x : ℝ) :
    spaceTimeExtended u g f₁ f₂ X₁ X₂ t x =
      timeExtended (fun s y ↦ spatialExtended u f₁ f₂ X₁ X₂ s y) g t x := by
  rw [spaceTimeExtended_def, timeExtended_def, spatialExtended_def]; simp only [smul_add, add_assoc]
/-- Left exterior value of `spatialExtended`: for `x < X₁ < X₂`, it equals `f₁ t`. -/
@[simp] theorem spatialExtended_of_lt_left {X₁ X₂ : ℝ} (hX : X₁ < X₂) (t : ℝ) {x : ℝ}
    (hx : x < X₁) : spatialExtended u f₁ f₂ X₁ X₂ t x = f₁ t := by
  rw [spatialExtended_def, heavisideStep_of_neg (sub_neg.mpr hx),
    heavisideStep_of_neg (sub_neg.mpr (hx.trans hX)), heavisideStep_of_pos (sub_pos.mpr hx)]; simp
/-- Interior value of `spatialExtended`: for `X₁ < x < X₂`, it equals `u t x`. -/
@[simp] theorem spatialExtended_of_mem_Ioo (t : ℝ) {X₁ X₂ x : ℝ} (hx₁ : X₁ < x) (hx₂ : x < X₂) :
    spatialExtended u f₁ f₂ X₁ X₂ t x = u t x := by
  rw [spatialExtended_def, heavisideStep_of_pos (sub_pos.mpr hx₁),
    heavisideStep_of_neg (sub_neg.mpr hx₂), heavisideStep_of_neg (sub_neg.mpr hx₁)]; simp
/-- Right exterior value of `spatialExtended`: for `X₁ < X₂ < x`, it equals `f₂ t`. -/
@[simp] theorem spatialExtended_of_gt_right {X₁ X₂ : ℝ} (hX : X₁ < X₂) (t : ℝ) {x : ℝ}
    (hx : X₂ < x) : spatialExtended u f₁ f₂ X₁ X₂ t x = f₂ t := by
  rw [spatialExtended_def, heavisideStep_of_pos (sub_pos.mpr (hX.trans hx)),
    heavisideStep_of_pos (sub_pos.mpr hx), heavisideStep_of_neg (sub_neg.mpr (hX.trans hx))]; simp
/-- For `t < 0`, `spaceTimeExtended` equals the initial datum `g x`. -/
@[simp] theorem spaceTimeExtended_of_neg {t : ℝ} (ht : t < 0) (x : ℝ) :
    spaceTimeExtended u g f₁ f₂ X₁ X₂ t x = g x := by
  rw [spaceTimeExtended_eq_timeExtended_spatialExtended, timeExtended_of_neg _ _ ht]
/-- For `0 < t`, `spaceTimeExtended` equals `spatialExtended u f₁ f₂ X₁ X₂ t x`. -/
@[simp] theorem spaceTimeExtended_of_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    spaceTimeExtended u g f₁ f₂ X₁ X₂ t x = spatialExtended u f₁ f₂ X₁ X₂ t x := by
  rw [spaceTimeExtended_eq_timeExtended_spatialExtended, timeExtended_of_pos _ _ ht]
/-- For `0 < t` and `x < X₁ < X₂`, `spaceTimeExtended` equals `f₁ t`. -/
theorem spaceTimeExtended_of_pos_lt_left {X₁ X₂ : ℝ} (hX : X₁ < X₂) {t x : ℝ}
    (ht : 0 < t) (hx : x < X₁) : spaceTimeExtended u g f₁ f₂ X₁ X₂ t x = f₁ t := by
  rw [spaceTimeExtended_of_pos _ _ _ _ _ _ ht, spatialExtended_of_lt_left _ _ _ hX t hx]
/-- For `0 < t` and `X₁ < x < X₂`, `spaceTimeExtended` equals `u t x`. -/
theorem spaceTimeExtended_of_pos_mem_Ioo {X₁ X₂ t x : ℝ} (ht : 0 < t) (hx₁ : X₁ < x)
    (hx₂ : x < X₂) : spaceTimeExtended u g f₁ f₂ X₁ X₂ t x = u t x := by
  rw [spaceTimeExtended_of_pos _ _ _ _ _ _ ht, spatialExtended_of_mem_Ioo _ _ _ t hx₁ hx₂]
/-- For `0 < t` and `X₁ < X₂ < x`, `spaceTimeExtended` equals `f₂ t`. -/
theorem spaceTimeExtended_of_pos_gt_right {X₁ X₂ : ℝ} (hX : X₁ < X₂) {t x : ℝ}
    (ht : 0 < t) (hx : X₂ < x) : spaceTimeExtended u g f₁ f₂ X₁ X₂ t x = f₂ t := by
  rw [spaceTimeExtended_of_pos _ _ _ _ _ _ ht, spatialExtended_of_gt_right _ _ _ hX t hx]
end API
end Extensions

/-- Locality of `N : (ℝ → ℝ → Y) → ℝ → ℝ → Y` on germs at `(t, x)`. -/
def IsLocalOperator {Y : Type*} (N : (ℝ → ℝ → Y) → ℝ → ℝ → Y) : Prop :=
  ∀ ⦃v₁ v₂ : ℝ → ℝ → Y⦄ {t x : ℝ},
    (Function.uncurry v₁) =ᶠ[𝓝 (t, x)] (Function.uncurry v₂) → N v₁ t x = N v₂ t x
/-- Definitional expansion of `IsLocalOperator`. -/
theorem isLocalOperator_def {Y : Type*} (N : (ℝ → ℝ → Y) → ℝ → ℝ → Y) :
    IsLocalOperator N = ∀ ⦃v₁ v₂ : ℝ → ℝ → Y⦄ {t x : ℝ},
      (Function.uncurry v₁) =ᶠ[𝓝 (t, x)] (Function.uncurry v₂) → N v₁ t x = N v₂ t x := by rfl
/-- Logical characterization of `IsLocalOperator`. -/
@[simp, grind =] theorem isLocalOperator_iff {Y : Type*} (N : (ℝ → ℝ → Y) → ℝ → ℝ → Y) :
    IsLocalOperator N ↔ ∀ ⦃v₁ v₂ : ℝ → ℝ → Y⦄ {t x : ℝ},
      (Function.uncurry v₁) =ᶠ[𝓝 (t, x)] (Function.uncurry v₂) → N v₁ t x = N v₂ t x := by
  exact Iff.rfl

section ForcingAndErratum
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Repaired space-time forcing term with exterior indicators `χ(X₁ - x)` and `χ(x - X₂)`. -/
def repairedSpaceTimeForcing (N : (ℝ → ℝ → Y) → ℝ → ℝ → Y)
    (g f₁ f₂ : ℝ → Y) (X₁ X₂ t x : ℝ) : Y :=
  heavisideStep (-t) • N (fun _ y ↦ g y) t x +
    heavisideStep t • (heavisideStep (X₁ - x) • deriv f₁ t + heavisideStep (x - X₂) • deriv f₂ t) +
    heavisideStep t • (heavisideStep (X₁ - x) • N (fun s _ ↦ f₁ s) t x +
      heavisideStep (x - X₂) • N (fun s _ ↦ f₂ s) t x)
/-- Space-time residual formed using `repairedSpaceTimeForcing`. -/
def repairedSpaceTimeResidual (N : (ℝ → ℝ → Y) → ℝ → ℝ → Y)
    (u : ℝ → ℝ → Y) (g f₁ f₂ : ℝ → Y) (X₁ X₂ t x : ℝ) : Y :=
  pdeResidual N (spaceTimeExtended u g f₁ f₂ X₁ X₂) t x -
    repairedSpaceTimeForcing N g f₁ f₂ X₁ X₂ t x
/-- Printed space-time forcing term with reversed indicators `χ(x - X₁)` and `χ(X₂ - x)`. -/
def printedSpaceTimeForcing (N : (ℝ → ℝ → Y) → ℝ → ℝ → Y)
    (g f₁ f₂ : ℝ → Y) (X₁ X₂ t x : ℝ) : Y :=
  heavisideStep (-t) • N (fun _ y ↦ g y) t x +
    heavisideStep t • (heavisideStep (X₁ - x) • deriv f₁ t + heavisideStep (x - X₂) • deriv f₂ t) +
    heavisideStep t • (heavisideStep (x - X₁) • N (fun s _ ↦ f₁ s) t x +
      heavisideStep (X₂ - x) • N (fun s _ ↦ f₂ s) t x)
/-- Space-time residual formed using `printedSpaceTimeForcing`. -/
def printedSpaceTimeResidual (N : (ℝ → ℝ → Y) → ℝ → ℝ → Y)
    (u : ℝ → ℝ → Y) (g f₁ f₂ : ℝ → Y) (X₁ X₂ t x : ℝ) : Y :=
  pdeResidual N (spaceTimeExtended u g f₁ f₂ X₁ X₂) t x -
    printedSpaceTimeForcing N g f₁ f₂ X₁ X₂ t x

section Defs
variable (N : (ℝ → ℝ → Y) → ℝ → ℝ → Y) (g f₁ f₂ : ℝ → Y) (X₁ X₂ t x : ℝ)
/-- Definitional expansion of `repairedSpaceTimeForcing`. -/
theorem repairedSpaceTimeForcing_def :
    repairedSpaceTimeForcing N g f₁ f₂ X₁ X₂ t x =
      heavisideStep (-t) • N (fun _ y ↦ g y) t x +
        heavisideStep t •
          (heavisideStep (X₁ - x) • deriv f₁ t + heavisideStep (x - X₂) • deriv f₂ t) +
        heavisideStep t • (heavisideStep (X₁ - x) • N (fun s _ ↦ f₁ s) t x +
          heavisideStep (x - X₂) • N (fun s _ ↦ f₂ s) t x) := by rfl
/-- Definitional expansion of `repairedSpaceTimeResidual`. -/
theorem repairedSpaceTimeResidual_def (u : ℝ → ℝ → Y) :
    repairedSpaceTimeResidual N u g f₁ f₂ X₁ X₂ t x =
      pdeResidual N (spaceTimeExtended u g f₁ f₂ X₁ X₂) t x -
        repairedSpaceTimeForcing N g f₁ f₂ X₁ X₂ t x := by rfl
/-- Definitional expansion of `printedSpaceTimeForcing`. -/
theorem printedSpaceTimeForcing_def :
    printedSpaceTimeForcing N g f₁ f₂ X₁ X₂ t x =
      heavisideStep (-t) • N (fun _ y ↦ g y) t x +
        heavisideStep t •
          (heavisideStep (X₁ - x) • deriv f₁ t + heavisideStep (x - X₂) • deriv f₂ t) +
        heavisideStep t • (heavisideStep (x - X₁) • N (fun s _ ↦ f₁ s) t x +
          heavisideStep (X₂ - x) • N (fun s _ ↦ f₂ s) t x) := by rfl
/-- Definitional expansion of `printedSpaceTimeResidual`. -/
theorem printedSpaceTimeResidual_def (u : ℝ → ℝ → Y) :
    printedSpaceTimeResidual N u g f₁ f₂ X₁ X₂ t x =
      pdeResidual N (spaceTimeExtended u g f₁ f₂ X₁ X₂) t x -
        printedSpaceTimeForcing N g f₁ f₂ X₁ X₂ t x := by rfl
end Defs

/-- Local agreement of `spaceTimeExtended` with `v` on `S_t ×ˢ S_x` transfers `pdeResidual N`. -/
theorem pdeResidual_spaceTimeExtended_of_nhds {N : (ℝ → ℝ → Y) → ℝ → ℝ → Y}
    (hN : IsLocalOperator N) {u : ℝ → ℝ → Y} {g f₁ f₂ : ℝ → Y} {X₁ X₂ t x : ℝ}
    {v : ℝ → ℝ → Y} {S_t S_x : Set ℝ} (hSt : IsOpen S_t) (hSx : IsOpen S_x)
    (htS : t ∈ S_t) (hxS : x ∈ S_x)
    (heq : ∀ s ∈ S_t, ∀ y ∈ S_x, spaceTimeExtended u g f₁ f₂ X₁ X₂ s y = v s y) :
    pdeResidual N (spaceTimeExtended u g f₁ f₂ X₁ X₂) t x = pdeResidual N v t x := by
  have huv : Function.uncurry (spaceTimeExtended u g f₁ f₂ X₁ X₂) =ᶠ[𝓝 (t, x)]
      Function.uncurry v := by
    filter_upwards [(hSt.prod hSx).mem_nhds ⟨htS, hxS⟩] with ⟨s, y⟩ ⟨hs, hy⟩; exact heq s hs y hy
  have hts : (fun s ↦ spaceTimeExtended u g f₁ f₂ X₁ X₂ s x) =ᶠ[𝓝 t] fun s ↦ v s x := by
    filter_upwards [hSt.mem_nhds htS] with s hs; exact heq s hs x hxS
  rw [pdeResidual_def, pdeResidual_def, timeDeriv_def, timeDeriv_def, hts.deriv_eq, hN huv]

/-- Exact cancellation of `repairedSpaceTimeResidual` for all `t < 0` and `x : ℝ`. -/
theorem repairedSpaceTimeResidual_of_neg {N : (ℝ → ℝ → Y) → ℝ → ℝ → Y} (hN : IsLocalOperator N)
    (u : ℝ → ℝ → Y) (g f₁ f₂ : ℝ → Y) (X₁ X₂ : ℝ) {t : ℝ} (ht : t < 0) (x : ℝ) :
    repairedSpaceTimeResidual N u g f₁ f₂ X₁ X₂ t x = 0 := by
  have hres := pdeResidual_spaceTimeExtended_of_nhds hN isOpen_Iio isOpen_univ ht trivial
    (x := x) (v := fun _ y ↦ g y) fun s hs y _ ↦ spaceTimeExtended_of_neg u g f₁ f₂ X₁ X₂ hs y
  rw [repairedSpaceTimeResidual_def, hres, pdeResidual_def, timeDeriv_def, deriv_const, zero_add,
    repairedSpaceTimeForcing_def, heavisideStep_of_pos (neg_pos.mpr ht), heavisideStep_of_neg ht]
  simp

/-- Cancellation of `repairedSpaceTimeResidual` in the left exterior `0 < t`, `x < X₁ < X₂`. -/
theorem repairedSpaceTimeResidual_of_pos_lt_left {N : (ℝ → ℝ → Y) → ℝ → ℝ → Y}
    (hN : IsLocalOperator N) (u : ℝ → ℝ → Y) (g f₁ f₂ : ℝ → Y)
    {X₁ X₂ : ℝ} (hX : X₁ < X₂) {t x : ℝ} (ht : 0 < t) (hx : x < X₁) :
    repairedSpaceTimeResidual N u g f₁ f₂ X₁ X₂ t x = 0 := by
  have hres := pdeResidual_spaceTimeExtended_of_nhds hN isOpen_Ioi isOpen_Iio ht hx
    (v := fun s _ ↦ f₁ s) fun s hs _ hy ↦ spaceTimeExtended_of_pos_lt_left u g f₁ f₂ hX hs hy
  rw [repairedSpaceTimeResidual_def, hres, pdeResidual_def, timeDeriv_def,
    repairedSpaceTimeForcing_def, heavisideStep_of_neg (neg_lt_zero.mpr ht),
    heavisideStep_of_pos ht, heavisideStep_of_pos (sub_pos.mpr hx),
    heavisideStep_of_neg (sub_neg.mpr (hx.trans hX))]; simp

/-- Cancellation of `repairedSpaceTimeResidual` in the right exterior `0 < t`, `X₁ < X₂ < x`. -/
theorem repairedSpaceTimeResidual_of_pos_gt_right {N : (ℝ → ℝ → Y) → ℝ → ℝ → Y}
    (hN : IsLocalOperator N) (u : ℝ → ℝ → Y) (g f₁ f₂ : ℝ → Y)
    {X₁ X₂ : ℝ} (hX : X₁ < X₂) {t x : ℝ} (ht : 0 < t) (hx : X₂ < x) :
    repairedSpaceTimeResidual N u g f₁ f₂ X₁ X₂ t x = 0 := by
  have hres := pdeResidual_spaceTimeExtended_of_nhds hN isOpen_Ioi isOpen_Ioi ht hx
    (v := fun s _ ↦ f₂ s) fun s hs _ hy ↦ spaceTimeExtended_of_pos_gt_right u g f₁ f₂ hX hs hy
  rw [repairedSpaceTimeResidual_def, hres, pdeResidual_def, timeDeriv_def,
    repairedSpaceTimeForcing_def, heavisideStep_of_neg (neg_lt_zero.mpr ht),
    heavisideStep_of_pos ht, heavisideStep_of_neg (sub_neg.mpr (hX.trans hx)),
    heavisideStep_of_pos (sub_pos.mpr hx)]; simp

/-- In the interior `0 < t`, `X₁ < x < X₂`, `repairedSpaceTimeResidual` recovers `pdeResidual`. -/
theorem repairedSpaceTimeResidual_of_pos_mem_Ioo {N : (ℝ → ℝ → Y) → ℝ → ℝ → Y}
    (hN : IsLocalOperator N) (u : ℝ → ℝ → Y) (g f₁ f₂ : ℝ → Y)
    {X₁ X₂ t x : ℝ} (ht : 0 < t) (hx₁ : X₁ < x) (hx₂ : x < X₂) :
    repairedSpaceTimeResidual N u g f₁ f₂ X₁ X₂ t x = pdeResidual N u t x := by
  have hres := pdeResidual_spaceTimeExtended_of_nhds hN isOpen_Ioi isOpen_Ioo ht ⟨hx₁, hx₂⟩
    (v := u) fun s hs _ hy ↦ spaceTimeExtended_of_pos_mem_Ioo u g f₁ f₂ hs hy.1 hy.2
  rw [repairedSpaceTimeResidual_def, hres, repairedSpaceTimeForcing_def,
    heavisideStep_of_neg (neg_lt_zero.mpr ht), heavisideStep_of_pos ht,
    heavisideStep_of_neg (sub_neg.mpr hx₁), heavisideStep_of_neg (sub_neg.mpr hx₂)]; simp

/-- Counterexample showing `printedSpaceTimeResidual` evaluates to `2 ≠ 0` outside `[X₁, X₂]`
while `repairedSpaceTimeResidual` vanishes. -/
theorem eq28_printed_forcing_counterexample :
    let X₁ : ℝ := 0; let X₂ : ℝ := 1
    let N : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun v t x ↦ v t x
    let f₁ : ℝ → ℝ := fun _ ↦ 2; let f₂ : ℝ → ℝ := fun _ ↦ 0
    let u : ℝ → ℝ → ℝ := fun _ x ↦ 2 * (1 - x); let g : ℝ → ℝ := fun x ↦ 2 * (1 - x)
    IsLocalOperator N ∧ X₁ < X₂ ∧
      (∀ t, u t X₁ = f₁ t) ∧ (∀ t, u t X₂ = f₂ t) ∧ (∀ x, u 0 x = g x) ∧
      (0 : ℝ) < 1 ∧ (-1 : ℝ) ∉ Set.Icc X₁ X₂ ∧
      printedSpaceTimeResidual N u g f₁ f₂ X₁ X₂ 1 (-1) = 2 ∧
      printedSpaceTimeResidual N u g f₁ f₂ X₁ X₂ 1 (-1) ≠ 0 ∧
      repairedSpaceTimeResidual N u g f₁ f₂ X₁ X₂ 1 (-1) = 0 := by
  intro X₁ X₂ N f₁ f₂ u g
  have hloc : IsLocalOperator N := fun _ _ _ _ h ↦ h.eq_of_nhds
  have hres := pdeResidual_spaceTimeExtended_of_nhds hloc isOpen_Ioi isOpen_Iio
    zero_lt_one (by norm_num [X₁] : (-1 : ℝ) < X₁) (u := u) (g := g) (f₁ := f₁) (f₂ := f₂)
    (X₁ := X₁) (X₂ := X₂) (x := (-1 : ℝ)) (v := fun s _ ↦ f₁ s)
    fun s hs _ hy ↦ spaceTimeExtended_of_pos_lt_left u g f₁ f₂ (by norm_num [X₁, X₂]) hs hy
  have hprint : printedSpaceTimeResidual N u g f₁ f₂ X₁ X₂ 1 (-1) = 2 := by
    rw [printedSpaceTimeResidual_def, hres, pdeResidual_def, timeDeriv_def,
      printedSpaceTimeForcing_def]; simp [X₁, X₂, N, f₁, f₂]
  refine ⟨hloc, by norm_num, fun _ ↦ by ring, fun _ ↦ by ring, fun _ ↦ rfl, zero_lt_one,
    by simp [X₁, X₂], hprint, by rw [hprint]; norm_num,
    repairedSpaceTimeResidual_of_pos_lt_left hloc u g f₁ f₂ (by norm_num) zero_lt_one (by norm_num)⟩
end ForcingAndErratum

/-! ### 5. Logarithmic Loss Equivalence, Relative L2 Error, and Non-Vacuity Witnesses -/

/-- Logarithmic minimization equivalence for strictly positive objectives on `S`. -/
theorem isMinOn_log_comp_iff {Θ : Type*} {f : Θ → ℝ} {S : Set Θ} {θ₀ : Θ}
    (hθ : θ₀ ∈ S) (hf : ∀ θ ∈ S, 0 < f θ) :
    IsMinOn (Real.log ∘ f) S θ₀ ↔ IsMinOn f S θ₀ :=
  ⟨fun h _ hmem ↦ (Real.log_le_log_iff (hf θ₀ hθ) (hf _ hmem)).mp (h hmem),
    fun h _ hmem ↦ (Real.log_le_log_iff (hf θ₀ hθ) (hf _ hmem)).mpr (h hmem)⟩

/-- Relative discrete $L^2$ error `√(N_e⁻¹ ∑ (u_pred - u_ref)^2) * (√(N_e⁻¹ ∑ u_ref^2))⁻¹`. -/
def eq61RelL2Error {ι : Type*} [Fintype ι] (u_pred u_ref : ι → ℝ) : ℝ :=
  Real.sqrt (((Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, (u_pred i - u_ref i) ^ 2) *
    (Real.sqrt (((Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, (u_ref i) ^ 2))⁻¹
/-- Definitional expansion of `eq61RelL2Error`. -/
theorem eq61RelL2Error_def {ι : Type*} [Fintype ι] (u_pred u_ref : ι → ℝ) :
    eq61RelL2Error u_pred u_ref =
      Real.sqrt (((Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, (u_pred i - u_ref i) ^ 2) *
        (Real.sqrt (((Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, (u_ref i) ^ 2))⁻¹ := by rfl

/-- Agreement between `eq61RelL2Error` and `NumericalAnalysis.relativeL2Error` on nonempty grids. -/
theorem eq61_relL2Error_eq_relativeL2Error {ι : Type*} [Fintype ι] [Nonempty ι]
    (u_pred u_ref : ι → ℝ) :
    eq61RelL2Error u_pred u_ref = NumericalAnalysis.relativeL2Error u_ref u_pred := by
  rw [eq61RelL2Error_def, NumericalAnalysis.relativeL2Error_eq_rootMeanSquareError_div,
    NumericalAnalysis.rootMeanSquareError_def, NumericalAnalysis.rootMeanSquareError_def,
    div_eq_mul_inv]
  congr 1; · rw [mul_comm]; rfl
  · congr 1; rw [mul_comm]; simp [div_eq_mul_inv]

/-- Under `∃ i, u_ref i ≠ 0`, `eq61RelL2Error u_pred u_ref = 0` iff `u_pred = u_ref`. -/
theorem eq61RelL2Error_eq_zero_iff {ι : Type*} [Fintype ι] {u_pred u_ref : ι → ℝ}
    (href : ∃ i, u_ref i ≠ 0) :
    eq61RelL2Error u_pred u_ref = 0 ↔ u_pred = u_ref := by
  obtain ⟨i₀, hi₀⟩ := href
  have : Nonempty ι := ⟨i₀⟩
  rw [eq61_relL2Error_eq_relativeL2Error,
    NumericalAnalysis.relativeL2Error_eq_zero_iff fun h ↦ hi₀ (congrFun h i₀)]

/-- Non-vacuity witness separating an exact ODE/IC solution `exp (-t)` from `2 * exp (-t)`. -/
theorem exists_timeExtended_distributional_sol_and_ic_violation :
    let u_good : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let u_bad : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t)
    let N : (ℝ → Unit → ℝ) → ℝ → Unit → ℝ := fun v t x ↦ v t x
    let t_grid : Fin 2 → ℝ := fun i ↦ (i : ℝ); let x_grid : Unit → Unit := id
    timeReformulatedResidualDist u_good 1 u_good 1 = 0 ∧
      timeReformulatedResidualDist u_bad 1 u_bad 1 ≠ 0 ∧
      discreteReformulatedLoss 1 1 N (fun _ ↦ 1) t_grid x_grid (fun s _ ↦ u_good s) = 0 ∧
      IsMinOn (discreteReformulatedLoss 1 1 N (fun _ ↦ 1) t_grid x_grid)
        Set.univ (fun s _ ↦ u_good s) ∧
      0 < discreteReformulatedLoss 1 1 N (fun _ ↦ 1) t_grid x_grid (fun s _ ↦ u_bad s) := by
  intro u_good u_bad N t_grid x_grid
  have hgood_c1 : ContDiff ℝ 1 u_good := Real.contDiff_exp.comp contDiff_neg
  have hbad_c1 : ContDiff ℝ 1 u_bad := contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)
  have hgood_deriv : ∀ t : ℝ, deriv u_good t + u_good t = 0 := fun t ↦ by
    have hd : HasDerivAt u_good (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    rw [hd.deriv]; dsimp only [u_good]; ring
  have hdist_good : timeReformulatedResidualDist u_good 1 u_good 1 = 0 :=
    (timeExtended_distributional_sol_iff hgood_c1 1 hgood_c1.continuous 1).mpr
      ⟨fun t _ ↦ hgood_deriv t, by simp [u_good]⟩
  have hdist_bad : timeReformulatedResidualDist u_bad 1 u_bad 1 ≠ 0 := fun h0 ↦ by
    have hic := ((timeExtended_distributional_sol_iff hbad_c1 1 hbad_c1.continuous 1).mp h0).2
    norm_num [u_bad] at hic
  have hloss_good :
      discreteReformulatedLoss 1 1 N (fun _ ↦ 1) t_grid x_grid (fun s _ ↦ u_good s) = 0 :=
    (discreteReformulatedLoss_eq_zero_iff one_pos one_pos N (fun _ ↦ 1) t_grid x_grid _).mpr
      ⟨fun i _ ↦ by rw [pdeResidual_def, timeDeriv_def]; exact hgood_deriv (t_grid i),
        fun _ ↦ by norm_num [t_grid, u_good]⟩
  have hloss_bad :
      0 < discreteReformulatedLoss 1 1 N (fun _ ↦ 1) t_grid x_grid (fun s _ ↦ u_bad s) :=
    lt_of_le_of_ne (discreteReformulatedLoss_nonneg 1 zero_le_one N (fun _ ↦ 1) t_grid x_grid _)
      fun h0 ↦ by
        have hic := ((discreteReformulatedLoss_eq_zero_iff one_pos one_pos N (fun _ ↦ 1) t_grid
          x_grid (fun s _ ↦ u_bad s)).mp h0.symm).2 ()
        norm_num [t_grid, u_bad] at hic
  exact ⟨hdist_good, hdist_bad, hloss_good,
    fun v _ ↦ hloss_good ▸ discreteReformulatedLoss_nonneg 1 zero_le_one N _ t_grid x_grid v,
    hloss_bad⟩

/-- Concrete non-vacuity witness on `Fin 2` for `eq61RelL2Error` and `isMinOn_log_comp_iff`. -/
theorem exists_eq61_and_log_loss_witness :
    let u_ref : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
    let u_pred : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let f : ℝ → ℝ := fun θ ↦ θ ^ 2 + 1
    eq61RelL2Error u_pred u_ref = 1 / 2 ∧
      eq61RelL2Error u_pred u_ref = NumericalAnalysis.relativeL2Error u_ref u_pred ∧
      IsMinOn (Real.log ∘ f) Set.univ 0 := by
  intro u_ref u_pred f
  have hval : eq61RelL2Error u_pred u_ref = 1 / 2 := by
    rw [eq61RelL2Error_def, Fin.sum_univ_two]; norm_num [u_ref, u_pred]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  refine ⟨hval, eq61_relL2Error_eq_relativeL2Error u_pred u_ref,
    (isMinOn_log_comp_iff (Set.mem_univ (0 : ℝ)) fun θ _ ↦ by dsimp [f]; positivity).mpr
      fun θ _ ↦ by dsimp [f]; nlinarith [sq_nonneg θ]⟩

end Papers.arxiv_2304_02282
end
end
