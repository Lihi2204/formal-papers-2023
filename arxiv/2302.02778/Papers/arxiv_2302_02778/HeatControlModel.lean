module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Løvbak, Frédéric Blondeel, Adam Lee,
   Lander Vanroye, Andreas Van Barel, Giovanni Samaey, "Reversible random number generation for
   adjoint Monte Carlo simulation of the heat equation", arXiv:2302.02778,
   https://arxiv.org/abs/2302.02778, DOI: https://doi.org/10.1007/978-3-031-59762-6_22. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.HeatFlow
public import PaperLib.Probability.MonteCarlo.SampleAverage
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.Variance

/-!
# 1D Cooling Rod PDE, Discretization, Particle Binning, and Feynman–Kac Dynamics

This module formalizes the continuous and discrete 1D periodic rod-cooling PDE-constrained
optimization model, piecewise-constant spatial control discretization, particle binning estimator,
variance scaling, single-step trajectory bijection, and discrete-time Feynman–Kac exponential
weight representation from Emil Løvbak, Frédéric Blondeel, Adam Lee, Lander Vanroye, Andreas Van
Barel, and Giovanni Samaey, *Reversible random number generation for adjoint Monte Carlo
simulation of the heat equation* (`arXiv:2302.02778`). All theorems use standard Lean axioms.

## Main declarations

- `heatContinuousEnergy`, `heatContinuousObjective`, `IsCoolingHeatPDESolution`,
  `isHeatEquationSolution_of_isCoolingHeatPDESolution_zero`,
  `isCoolingHeatPDESolution_zero_of_isHeatEquationSolution`, `hasDerivAt_heatContinuousEnergy`,
  `heatContinuousEnergy_le_exp`, `integrableOn_heatContinuousEnergy`, and `sec4InitialTemp`:
  continuous periodic cooling heat equation, energy dissipation, decay, and initial profile.
- `cellIndicator`, `piecewiseControl`, `IsCellBoundary`, `exists_nhds_piecewiseControl_eq_const`,
  and `hasDerivAt_piecewiseControl_zero`: spatial cell indicators, partition of unity,
  piecewise-constant control evaluation, and zero derivative away from cell boundaries.
- `trapezoidTimeWeight`, `heatDiscreteObjective`, and `hasFDerivAt_heatDiscreteObjective`:
  trapezoid-rule discrete objective and exact joint Fréchet derivative.
- `binnedTemp`, `binnedObservable`, `sum_dx_mul_binnedTemp`, `integral_binnedTemp_eq`,
  `variance_binnedTemp_eq`, and `variance_binnedTemp_le`: particle binning estimator, mass
  conservation, unbiasedness, and $O(P^{-1})$ variance scaling via
  `ProbabilityTheory.saaIndexedObjective` and
  `TauCeti.Probability.variance_weighted_coordinate_sum`.
- `diffusionStep`, `weightUpdate`, `heatParticleStep`, `heatParticleStepEquiv`,
  `heatForwardPositions`, `heatForwardWeights`, `heatForwardWeights_eq_exp_sum`,
  `heatMultiStepEquiv`, `hasLaw_diffusionStep_gaussianReal`, and
  `exists_heatControl_decay_witness`: diffusion step, exponential reweighting, single-step and
  multi-step trajectory bijections, Feynman–Kac formula, Gaussian law, and cooling witness.

## Source correspondence

- Continuous 1D periodic cooling rod PDE, objective, and Section 4.2 initial temperature:
  Section 2.1, eqs. (11)--(13) (`Loevbak.tex`, lines 172--182) and Section 4.2 (`Loevbak.tex`,
  lines 461--463).
- Spatial cell indicators, piecewise-constant control, trapezoid-rule discrete objective, and
  zero interior spatial derivative away from cell interfaces: Section 2.1, eqs. (14)--(15) and
  line 251 (`Loevbak.tex`, lines 183--205, 251).
- Particle binning estimator and $O(P^{-1})$ Monte Carlo variance scaling: Section 1 and
  Section 2.1, eq. (15) (`Loevbak.tex`, lines 110, 190--205).
- Diffusion step, exponential weight update, trajectory bijection, and Feynman–Kac path formula:
  Section 2.1--2.2, eqs. (16)--(18) (`Loevbak.tex`, lines 206--221, 287).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02778

open MeasureTheory ProbabilityTheory Real Set
open scoped Interval Topology

/-! ### Continuous 1D Periodic Cooling Rod PDE and Energy Decay -/

/-- Instantaneous $L^2$ thermal energy $\frac{1}{2}\int_0^L \theta(x, t)^2\,\mathrm{d}x$ of the
1D cooling rod temperature profile `theta` at time `t`. -/
noncomputable def heatContinuousEnergy (L : ℝ) (theta : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (theta x t) ^ 2

/-- Unfolding identity for `heatContinuousEnergy`. -/
theorem heatContinuousEnergy_def (L : ℝ) (theta : ℝ → ℝ → ℝ) :
    heatContinuousEnergy L theta =
      fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (theta x t) ^ 2 := by rfl

/-- Pointwise evaluation formula for `heatContinuousEnergy`. -/
@[simp, grind =]
theorem heatContinuousEnergy_apply (L : ℝ) (theta : ℝ → ℝ → ℝ) (t : ℝ) :
    heatContinuousEnergy L theta t = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (theta x t) ^ 2 := by rfl

/-- Nonnegativity of `heatContinuousEnergy` for `0 ≤ L`. -/
theorem heatContinuousEnergy_nonneg {L : ℝ} (hL : 0 ≤ L) (theta : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ heatContinuousEnergy L theta t := by
  rw [heatContinuousEnergy_apply]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hL fun x _ ↦ sq_nonneg (theta x t))

/-- Continuous 1D rod-cooling objective
$\mathcal{J}(\theta, u) = \int_0^\infty \frac{1}{2}\int_0^L \theta(x, t)^2\,\mathrm{d}x
\,\mathrm{d}t + \nu \frac{1}{2}\int_0^L u(x)^2\,\mathrm{d}x$. -/
noncomputable def heatContinuousObjective (L nu : ℝ) (theta : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), heatContinuousEnergy L theta t) +
    nu * ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (u x) ^ 2)

/-- Unfolding identity for `heatContinuousObjective`. -/
theorem heatContinuousObjective_def (L nu : ℝ) (theta : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    heatContinuousObjective L nu theta u =
      (∫ t in Set.Ioi (0 : ℝ), heatContinuousEnergy L theta t) +
        nu * ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (u x) ^ 2) := by rfl

/-- Pointwise evaluation formula for `heatContinuousObjective`. -/
@[simp, grind =]
theorem heatContinuousObjective_apply (L nu : ℝ) (theta : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    heatContinuousObjective L nu theta u =
      (∫ t in Set.Ioi (0 : ℝ), heatContinuousEnergy L theta t) +
        nu * ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (u x) ^ 2) := by rfl

/-- Nonnegativity of `heatContinuousObjective` when `0 ≤ L` and `0 ≤ nu`. -/
theorem heatContinuousObjective_nonneg {L nu : ℝ} (hL : 0 ≤ L) (hnu : 0 ≤ nu)
    (theta : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    0 ≤ heatContinuousObjective L nu theta u := by
  rw [heatContinuousObjective_apply]
  refine add_nonneg (integral_nonneg fun t ↦ heatContinuousEnergy_nonneg hL theta t) ?_
  exact mul_nonneg hnu
    (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL fun x _ ↦ sq_nonneg (u x)))

/-- Classical periodic solution predicate for the 1D cooled heat equation
$\partial_t \theta(x, t) = \partial_{xx} \theta(x, t) - u(x)\theta(x, t)$ on
$[0, L] \times [0, \infty)$ with periodic temperature and flux boundary conditions
$\theta(0, t) = \theta(L, t)$ and $\partial_x \theta(0, t) = \partial_x \theta(L, t)$. -/
def IsCoolingHeatPDESolution (L : ℝ) (theta : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc (0 : ℝ) L,
    HasDerivAt (fun s ↦ theta x s)
      (deriv (deriv (fun y ↦ theta y t)) x - u x * theta x t) t ∧
    HasDerivAt (fun y ↦ theta y t) (deriv (fun y ↦ theta y t) x) x ∧
    HasDerivAt (deriv (fun y ↦ theta y t)) (deriv (deriv (fun y ↦ theta y t)) x) x) ∧
  (∀ t : ℝ, 0 ≤ t → theta 0 t = theta L t ∧
    deriv (fun y ↦ theta y t) 0 = deriv (fun y ↦ theta y t) L)

/-- Unfolding identity for `IsCoolingHeatPDESolution`. -/
theorem isCoolingHeatPDESolution_def (L : ℝ) (theta : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsCoolingHeatPDESolution L theta u =
      ((∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc (0 : ℝ) L,
        HasDerivAt (fun s ↦ theta x s)
          (deriv (deriv (fun y ↦ theta y t)) x - u x * theta x t) t ∧
        HasDerivAt (fun y ↦ theta y t) (deriv (fun y ↦ theta y t) x) x ∧
        HasDerivAt (deriv (fun y ↦ theta y t)) (deriv (deriv (fun y ↦ theta y t)) x) x) ∧
      (∀ t : ℝ, 0 ≤ t → theta 0 t = theta L t ∧
        deriv (fun y ↦ theta y t) 0 = deriv (fun y ↦ theta y t) L)) := by rfl

/-- Characterization of `IsCoolingHeatPDESolution`. -/
@[simp, grind =]
theorem isCoolingHeatPDESolution_iff {L : ℝ} {theta : ℝ → ℝ → ℝ} {u : ℝ → ℝ} :
    IsCoolingHeatPDESolution L theta u ↔
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc (0 : ℝ) L,
        HasDerivAt (fun s ↦ theta x s)
          (deriv (deriv (fun y ↦ theta y t)) x - u x * theta x t) t ∧
        HasDerivAt (fun y ↦ theta y t) (deriv (fun y ↦ theta y t) x) x ∧
        HasDerivAt (deriv (fun y ↦ theta y t)) (deriv (deriv (fun y ↦ theta y t)) x) x) ∧
      (∀ t : ℝ, 0 ≤ t → theta 0 t = theta L t ∧
        deriv (fun y ↦ theta y t) 0 = deriv (fun y ↦ theta y t) L) := by exact Iff.rfl

private lemma deriv_comp_sub_const (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun y ↦ f (y - c)) x = deriv f (x - c) := by
  have hrew : (fun y ↦ f (y - c)) = fun y ↦ f (y + (-c)) := by ext y; rw [sub_eq_add_neg]
  rw [hrew, deriv_comp_add_const, sub_eq_add_neg]

private lemma periodic_add_nsmul {f : ℝ → ℝ} {L : ℝ} (hper : ∀ x : ℝ, f (x + L) = f x)
    (n : ℕ) (x : ℝ) : f (x + (n : ℝ) * L) = f x := by
  induction n with
  | zero => simp
  | succ n ih =>
      push_cast
      have hadd : x + ((n : ℝ) + 1) * L = (x + (n : ℝ) * L) + L := by ring
      rw [hadd, hper, ih]

private lemma periodic_add_zsmul {f : ℝ → ℝ} {L : ℝ} (hper : ∀ x : ℝ, f (x + L) = f x)
    (k : ℤ) (x : ℝ) : f (x + (k : ℝ) * L) = f x := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact periodic_add_nsmul hper n x
  · push_cast
    have hx : x = (x + (-(n : ℝ)) * L) + (n : ℝ) * L := by ring
    conv_rhs => rw [hx]
    exact (periodic_add_nsmul hper n (x + (-(n : ℝ)) * L)).symm

/-- Uncooled 1D solutions coincide pointwise with `InformationTheory.IsHeatEquationSolution`
after swapping `(x, t)` to `(t, x)`. -/
theorem isHeatEquationSolution_iff_deriv_deriv (theta : ℝ → ℝ → ℝ) :
    InformationTheory.IsHeatEquationSolution (fun t x : ℝ ↦ theta x t) ↔
      ∀ t > 0, ∀ x : ℝ,
        HasDerivAt (fun s ↦ theta x s) (deriv (deriv (fun y ↦ theta y t)) x) t := by
  simp only [InformationTheory.isHeatEquationSolution_iff,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_zero]

/-- An uncooled (`u = 0`) periodic solution of `IsCoolingHeatPDESolution` that extends
`L`-periodically in space solves `InformationTheory.IsHeatEquationSolution` on `ℝ`. -/
theorem isHeatEquationSolution_of_isCoolingHeatPDESolution_zero {L : ℝ} (hL : 0 < L)
    {theta : ℝ → ℝ → ℝ} (hsol : IsCoolingHeatPDESolution L theta 0)
    (hper : ∀ t > 0, ∀ x : ℝ, theta (x + L) t = theta x t) :
    InformationTheory.IsHeatEquationSolution (fun t x : ℝ ↦ theta x t) := by
  rw [isHeatEquationSolution_iff_deriv_deriv]
  intro t ht x
  let k : ℤ := ⌊x / L⌋
  let y : ℝ := x - (k : ℝ) * L
  have hy_mem : y ∈ Set.Icc (0 : ℝ) L := by
    have h1 : (k : ℝ) * L ≤ x := (le_div_iff₀ hL).mp (Int.floor_le (x / L))
    have h2 : x < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / L))
    exact ⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩
  have hshift_eq (s : ℝ) (hs : 0 < s) : theta x s = theta y s := by
    have hx : x = y + (k : ℝ) * L := by dsimp only [y]; ring
    rw [hx]
    exact periodic_add_zsmul (f := fun z ↦ theta z s) (hper s hs) k y
  have hfun_slice : (fun z ↦ theta z t) = fun z ↦ theta (z - (k : ℝ) * L) t := by
    ext z
    have hz : z - (k : ℝ) * L = z + ((-k : ℤ) : ℝ) * L := by push_cast; ring
    have hper_z := periodic_add_zsmul (f := fun w ↦ theta w t) (hper t ht) (-k) z
    rw [← hz] at hper_z
    exact hper_z.symm
  have hd_eq : deriv (deriv (fun z ↦ theta z t)) x = deriv (deriv (fun z ↦ theta z t)) y := by
    have hd1 :
        deriv (fun z ↦ theta z t) = fun z ↦ deriv (fun w ↦ theta w t) (z - (k : ℝ) * L) := by
      ext z
      conv_lhs => rw [hfun_slice]
      exact deriv_comp_sub_const (fun w ↦ theta w t) ((k : ℝ) * L) z
    conv_lhs => rw [hd1]
    exact deriv_comp_sub_const (deriv (fun w ↦ theta w t)) ((k : ℝ) * L) x
  have h_pde := ((isCoolingHeatPDESolution_iff.mp hsol).1 t ht.le y hy_mem).1
  simp only [Pi.zero_apply, zero_mul, sub_zero] at h_pde
  rw [← hd_eq] at h_pde
  have hev : (fun s ↦ theta x s) =ᶠ[𝓝 t] fun s ↦ theta y s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hshift_eq s hs
  exact h_pde.congr_of_eventuallyEq hev

/-- Conversely, a global solution to `InformationTheory.IsHeatEquationSolution` that satisfies the
uncooled heat equation at `t = 0`, spatial twice-differentiability on `[0, L]`, and periodic
boundary conditions satisfies `IsCoolingHeatPDESolution L theta 0`. -/
theorem isCoolingHeatPDESolution_zero_of_isHeatEquationSolution {L : ℝ} {theta : ℝ → ℝ → ℝ}
    (hheat : InformationTheory.IsHeatEquationSolution (fun t x : ℝ ↦ theta x t))
    (hinit : ∀ x ∈ Set.Icc (0 : ℝ) L,
      HasDerivAt (fun s ↦ theta x s) (deriv (deriv (fun y ↦ theta y 0)) x) 0)
    (hdiff : ∀ t ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (fun y ↦ theta y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ theta y t)) x)
    (hbc : ∀ t ≥ 0, theta 0 t = theta L t ∧
      deriv (fun y ↦ theta y t) 0 = deriv (fun y ↦ theta y t) L) :
    IsCoolingHeatPDESolution L theta 0 := by
  rw [isCoolingHeatPDESolution_iff]
  refine ⟨fun t ht x hx ↦ ⟨?_, (hdiff t ht x hx).1.hasDerivAt,
    (hdiff t ht x hx).2.hasDerivAt⟩, hbc⟩
  simp only [Pi.zero_apply, zero_mul, sub_zero]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hinit x hx
  · exact (isHeatEquationSolution_iff_deriv_deriv theta).mp hheat t ht_pos x

/-- Continuity of `heatContinuousEnergy L theta` on `Set.Ici 0` when `(t, x) ↦ theta x t` is
continuous on `Set.Ici 0 ×ˢ Set.Icc 0 L`. -/
theorem continuousOn_heatContinuousEnergy {L : ℝ} (hL : 0 ≤ L) {theta : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ theta p.2 p.1) (Set.Ici 0 ×ˢ Set.Icc 0 L)) :
    ContinuousOn (heatContinuousEnergy L theta) (Set.Ici 0) := by
  intro t₀ ht₀
  have ht₀_ge : 0 ≤ t₀ := Set.mem_Ici.mp ht₀
  have hcompact : IsCompact (Set.Icc (0 : ℝ) (t₀ + 1) ×ˢ Set.Icc (0 : ℝ) L) :=
    isCompact_Icc.prod isCompact_Icc
  have hsq_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (theta p.2 p.1) ^ 2)
      (Set.Icc (0 : ℝ) (t₀ + 1) ×ˢ Set.Icc (0 : ℝ) L) :=
    (hcont.mono (Set.prod_mono Set.Icc_subset_Ici_self Subset.rfl)).pow 2
  have hne : (Set.Icc (0 : ℝ) (t₀ + 1) ×ˢ Set.Icc (0 : ℝ) L).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, by linarith⟩, ⟨le_rfl, hL⟩⟩
  obtain ⟨p_max, _, hp_max⟩ := hcompact.exists_isMaxOn hne hsq_cont
  let M : ℝ := (theta p_max.2 p_max.1) ^ 2
  have hcont_Icc : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..L, (theta x t) ^ 2)
      (Set.Icc (0 : ℝ) (t₀ + 1)) := by
    have heq : (fun t ↦ ∫ x in (0 : ℝ)..L, (theta x t) ^ 2) =
        fun t ↦ ∫ x in Set.Ioc 0 L, (theta x t) ^ 2 :=
      funext fun t ↦ intervalIntegral.integral_of_le hL
    rw [heq]
    refine continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
    · intro t ht
      have hcx : ContinuousOn (fun x ↦ (theta x t) ^ 2) (Set.Icc 0 L) :=
        hsq_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht, hx⟩
      exact (hcx.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hp_max (show (t, x) ∈ Set.Icc (0 : ℝ) (t₀ + 1) ×ˢ Set.Icc (0 : ℝ) L from
        ⟨ht, Set.Ioc_subset_Icc_self hx⟩)
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := by finiteness)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hsq_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, Set.Ioc_subset_Icc_self hx⟩
  have hcw : ContinuousWithinAt (fun t ↦ ∫ x in (0 : ℝ)..L, (theta x t) ^ 2)
      (Set.Ici (0 : ℝ)) t₀ := by
    rw [← continuousWithinAt_inter'
      (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t₀ < t₀ + 1)))]
    exact (hcont_Icc t₀ ⟨ht₀_ge, by linarith⟩).mono fun _ hx ↦ ⟨hx.1, le_of_lt hx.2⟩
  simpa [heatContinuousEnergy_def] using hcw.const_mul (1 / 2 : ℝ)

/-- Energy dissipation identity for `IsCoolingHeatPDESolution`: for `0 ≤ L` and `0 < t₀`,
$\frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{1}{2}\int_0^L \theta(x, t)^2\,\mathrm{d}x\right)
= -\int_0^L (\partial_x \theta(x, t_0))^2\,\mathrm{d}x -
\int_0^L u(x)\theta(x, t_0)^2\,\mathrm{d}x$, proved by differentiating under the integral sign
and integrating by parts with periodic boundary conditions. -/
theorem hasDerivAt_heatContinuousEnergy {L : ℝ} (hL : 0 ≤ L)
    {theta : ℝ → ℝ → ℝ} {u : ℝ → ℝ} (hsol : IsCoolingHeatPDESolution L theta u)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {U : Set ℝ} (hU_nhds : U ∈ 𝓝 t₀) (hU_sub : U ⊆ Set.Ici 0)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ theta p.2 p.1) (U ×ˢ Set.Icc 0 L))
    (hcont_dt : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ theta p.2 s) p.1)
      (U ×ˢ Set.Icc 0 L))
    (hint_xx : IntervalIntegrable (deriv (deriv (fun y ↦ theta y t₀))) volume 0 L)
    (hint_u : IntervalIntegrable u volume 0 L) :
    HasDerivAt (heatContinuousEnergy L theta)
      (-(∫ x in (0 : ℝ)..L, (deriv (fun y ↦ theta y t₀) x) ^ 2) -
        ∫ x in (0 : ℝ)..L, u x * (theta x t₀) ^ 2) t₀ := by
  have huIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  have hF₁ : ContinuousOn (Function.uncurry fun t x ↦ (theta x t) ^ 2) (U ×ˢ [[(0 : ℝ), L]]) :=
    huIcc ▸ hcont.pow 2
  have hderiv_sq_pt (t : ℝ) (ht : t ∈ U) (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
      HasDerivAt (fun s ↦ (theta x s) ^ 2) (2 * theta x t * deriv (fun s ↦ theta x s) t) t := by
    have hdt := ((isCoolingHeatPDESolution_iff.mp hsol).1 t (hU_sub ht) x hx).1
    have hdt' : HasDerivAt (fun s ↦ theta x s) (deriv (fun s ↦ theta x s) t) t := by
      rw [hdt.deriv]; exact hdt
    convert hdt'.pow 2 using 1; simp [pow_one]
  have hF₂ : ∀ x ∈ [[(0 : ℝ), L]], DifferentiableOn ℝ (fun t ↦ (theta x t) ^ 2) U :=
    fun x hx t ht ↦ (hderiv_sq_pt t ht x (huIcc ▸ hx)).differentiableAt.differentiableWithinAt
  have hF₃ : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ (theta p.2 s) ^ 2) p.1) (U ×ˢ [[(0 : ℝ), L]]) := by
    rw [huIcc]
    have hcongr : Set.EqOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ (theta p.2 s) ^ 2) p.1)
        (fun p : ℝ × ℝ ↦ (2 * theta p.2 p.1 * deriv (fun s ↦ theta p.2 s) p.1) •
          ContinuousLinearMap.id ℝ ℝ) (U ×ˢ Set.Icc 0 L) := by
      intro p hp; dsimp only
      rw [(hasDerivAt_iff_hasFDerivAt.mp (hderiv_sq_pt p.1 hp.1 p.2 hp.2)).fderiv]
      refine ContinuousLinearMap.ext fun v ↦ ?_; simp [mul_comm]
    exact (((continuousOn_const.mul hcont).mul hcont_dt).smul continuousOn_const).congr hcongr
  have hparam := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℝ) (μ := volume) hU_nhds hF₁ hF₂ hF₃
  have ht₀_mem : t₀ ∈ U := mem_of_mem_nhds hU_nhds
  have hint_fderiv_Ioc : IntegrableOn
      (fun x ↦ fderiv ℝ (fun s ↦ (theta x s) ^ 2) t₀) (Set.Ioc 0 L) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp (ContinuousOn.intervalIntegrable
      (hF₃.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht₀_mem, hx⟩))
  have hparam_deriv : HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..L, (theta x t) ^ 2)
      ((∫ x in (0 : ℝ)..L, fderiv ℝ (fun s ↦ (theta x s) ^ 2) t₀) 1) t₀ := by
    refine hasDerivAt_iff_hasFDerivAt.mpr ?_
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ
        ((∫ x in (0 : ℝ)..L, fderiv ℝ (fun s ↦ (theta x s) ^ 2) t₀) 1) =
        ∫ x in (0 : ℝ)..L, fderiv ℝ (fun s ↦ (theta x s) ^ 2) t₀ := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [ContinuousLinearMap.toSpanSingleton_apply, ← map_smul, smul_eq_mul, mul_one]
    rwa [hclm]
  have heval : (∫ x in (0 : ℝ)..L, fderiv ℝ (fun s ↦ (theta x s) ^ 2) t₀) 1 =
      ∫ x in (0 : ℝ)..L, 2 * theta x t₀ * deriv (fun s ↦ theta x s) t₀ := by
    rw [intervalIntegral.integral_of_le hL, ContinuousLinearMap.integral_apply hint_fderiv_Ioc 1,
      ← intervalIntegral.integral_of_le hL]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [(hasDerivAt_iff_hasFDerivAt.mp (hderiv_sq_pt t₀ ht₀_mem x (huIcc ▸ hx))).fderiv]
    simp [mul_comm]
  have hderiv_half : HasDerivAt (heatContinuousEnergy L theta)
      ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, 2 * theta x t₀ * deriv (fun s ↦ theta x s) t₀) t₀ := by
    have hcm := hparam_deriv.const_mul (1 / 2 : ℝ); rw [heval] at hcm
    simpa [heatContinuousEnergy_def] using hcm
  have htheta_hd : ∀ x ∈ [[(0 : ℝ), L]],
      HasDerivAt (fun y ↦ theta y t₀) (deriv (fun y ↦ theta y t₀) x) x := fun x hx ↦
    ((isCoolingHeatPDESolution_iff.mp hsol).1 t₀ ht₀.le x (huIcc ▸ hx)).2.1
  have hdtheta_hd : ∀ x ∈ [[(0 : ℝ), L]],
      HasDerivAt (deriv (fun y ↦ theta y t₀)) (deriv (deriv (fun y ↦ theta y t₀)) x) x :=
    fun x hx ↦ ((isCoolingHeatPDESolution_iff.mp hsol).1 t₀ ht₀.le x (huIcc ▸ hx)).2.2
  have hcont_theta : ContinuousOn (fun x ↦ theta x t₀) [[(0 : ℝ), L]] := huIcc ▸
    hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht₀_mem, hx⟩
  have hint_dx : IntervalIntegrable (deriv (fun y ↦ theta y t₀)) volume 0 L :=
    ContinuousOn.intervalIntegrable fun x hx ↦ (hdtheta_hd x hx).continuousAt.continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    htheta_hd hdtheta_hd hint_dx hint_xx
  have hbc := (isCoolingHeatPDESolution_iff.mp hsol).2 t₀ ht₀.le
  rw [hbc.1, hbc.2, sub_self, zero_sub] at hibp
  have hint_term1 : IntervalIntegrable
      (fun x ↦ theta x t₀ * deriv (deriv (fun y ↦ theta y t₀)) x) volume 0 L := by
    simpa [mul_comm] using hint_xx.mul_continuousOn hcont_theta
  have hint_term2 : IntervalIntegrable (fun x ↦ u x * (theta x t₀) ^ 2) volume 0 L :=
    hint_u.mul_continuousOn (hcont_theta.pow 2)
  have hcongr_pde :
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, 2 * theta x t₀ * deriv (fun s ↦ theta x s) t₀ =
        -(∫ x in (0 : ℝ)..L, (deriv (fun y ↦ theta y t₀) x) ^ 2) -
          ∫ x in (0 : ℝ)..L, u x * (theta x t₀) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hrewrite :
        (∫ x in (0 : ℝ)..L, (1 / 2 : ℝ) * (2 * theta x t₀ * deriv (fun s ↦ theta x s) t₀)) =
          ∫ x in (0 : ℝ)..L,
            (theta x t₀ * deriv (deriv (fun y ↦ theta y t₀)) x - u x * (theta x t₀) ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [((isCoolingHeatPDESolution_iff.mp hsol).1 t₀ ht₀.le x (huIcc ▸ hx)).1.deriv]; ring
    rw [hrewrite, intervalIntegral.integral_sub hint_term1 hint_term2, hibp]
    have hsq : (fun x ↦ deriv (fun y ↦ theta y t₀) x * deriv (fun y ↦ theta y t₀) x) =
        fun x ↦ (deriv (fun y ↦ theta y t₀) x) ^ 2 := funext fun x ↦ (sq _).symm
    rw [hsq]
  rwa [hcongr_pde] at hderiv_half

/-- Exponential energy decay for `IsCoolingHeatPDESolution`: if `∀ x ∈ Set.Icc 0 L, u_min ≤ u x`,
then `heatContinuousEnergy L theta t ≤ exp (-2 * u_min * t) * heatContinuousEnergy L theta 0` for
all `0 ≤ t`. -/
theorem heatContinuousEnergy_le_exp {L u_min : ℝ} (hL : 0 ≤ L)
    {theta : ℝ → ℝ → ℝ} {u : ℝ → ℝ} (hsol : IsCoolingHeatPDESolution L theta u)
    (hu_lower : ∀ x ∈ Set.Icc (0 : ℝ) L, u_min ≤ u x)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ theta p.2 p.1) (Set.Ici 0 ×ˢ Set.Icc 0 L))
    (hcont_dt : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ theta p.2 s) p.1)
      (Set.Ioi 0 ×ˢ Set.Icc 0 L))
    (hint_xx : ∀ t > 0, IntervalIntegrable (deriv (deriv (fun y ↦ theta y t))) volume 0 L)
    (hint_u : IntervalIntegrable u volume 0 L)
    {t : ℝ} (ht : 0 ≤ t) :
    heatContinuousEnergy L theta t ≤
      Real.exp (-2 * u_min * t) * heatContinuousEnergy L theta 0 := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (2 * u_min * s) * heatContinuousEnergy L theta s
  have hcont_φ : ContinuousOn φ (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_heatContinuousEnergy hL hcont)
  have hderiv_pt (s : ℝ) (hs : 0 < s) :
      HasDerivAt φ (Real.exp (2 * u_min * s) * (2 * u_min * heatContinuousEnergy L theta s +
        (-(∫ x in (0 : ℝ)..L, (deriv (fun y ↦ theta y s) x) ^ 2) -
          ∫ x in (0 : ℝ)..L, u x * (theta x s) ^ 2))) s := by
    have hE_deriv := hasDerivAt_heatContinuousEnergy hL hsol hs (Ioi_mem_nhds hs)
      Set.Ioi_subset_Ici_self (hcont.mono (Set.prod_mono Set.Ioi_subset_Ici_self Subset.rfl))
      hcont_dt (hint_xx s hs) hint_u
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * u_min * r) (2 * u_min) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * u_min)
    convert hlin.exp.mul hE_deriv using 1; ring
  have hantitone : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont_φ ?_ ?_
    · intro s hs; rw [interior_Ici] at hs
      exact (hderiv_pt s hs).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Ici] at hs; rw [(hderiv_pt s hs).deriv]
      have hgrad_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (deriv (fun y ↦ theta y s) x) ^ 2 :=
        intervalIntegral.integral_nonneg hL fun x _ ↦ sq_nonneg _
      have htheta_cont : ContinuousOn (fun x ↦ (theta x s) ^ 2) [[(0 : ℝ), L]] := by
        rw [Set.uIcc_of_le hL]
        exact (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨hs.le, hx⟩).pow 2
      have hmono : ∫ x in (0 : ℝ)..L, u_min * (theta x s) ^ 2 ≤
          ∫ x in (0 : ℝ)..L, u x * (theta x s) ^ 2 := by
        refine intervalIntegral.integral_mono_on hL
          (htheta_cont.intervalIntegrable.const_mul u_min)
          (hint_u.mul_continuousOn htheta_cont) fun x hx ↦
            mul_le_mul_of_nonneg_right (hu_lower x hx) (sq_nonneg _)
      rw [intervalIntegral.integral_const_mul] at hmono
      have hsum_nonpos :
          2 * u_min * heatContinuousEnergy L theta s +
            (-(∫ x in (0 : ℝ)..L, (deriv (fun y ↦ theta y s) x) ^ 2) -
              ∫ x in (0 : ℝ)..L, u x * (theta x s) ^ 2) ≤ 0 := by
        rw [heatContinuousEnergy_apply]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsum_nonpos
  have hle0 := hantitone (by simp) ht ht
  dsimp only [φ] at hle0
  simp only [mul_zero, Real.exp_zero, one_mul] at hle0
  calc
    heatContinuousEnergy L theta t = Real.exp (-2 * u_min * t) *
        (Real.exp (2 * u_min * t) * heatContinuousEnergy L theta t) := by
      rw [← mul_assoc, ← Real.exp_add, show -2 * u_min * t + 2 * u_min * t = 0 by ring,
        Real.exp_zero, one_mul]
    _ ≤ Real.exp (-2 * u_min * t) * heatContinuousEnergy L theta 0 :=
      mul_le_mul_of_nonneg_left hle0 (Real.exp_pos _).le

/-- When `0 < u_min` and `∀ x ∈ [0, L], u_min ≤ u x`, `heatContinuousEnergy L theta` is integrable
on `Set.Ioi 0`, guaranteeing finiteness of `heatContinuousObjective`. -/
theorem integrableOn_heatContinuousEnergy {L u_min : ℝ} (hL : 0 ≤ L) (hu_min : 0 < u_min)
    {theta : ℝ → ℝ → ℝ} {u : ℝ → ℝ} (hsol : IsCoolingHeatPDESolution L theta u)
    (hu_lower : ∀ x ∈ Set.Icc (0 : ℝ) L, u_min ≤ u x)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ theta p.2 p.1) (Set.Ici 0 ×ˢ Set.Icc 0 L))
    (hcont_dt : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ theta p.2 s) p.1)
      (Set.Ioi 0 ×ˢ Set.Icc 0 L))
    (hint_xx : ∀ t > 0, IntervalIntegrable (deriv (deriv (fun y ↦ theta y t))) volume 0 L)
    (hint_u : IntervalIntegrable u volume 0 L) :
    IntegrableOn (heatContinuousEnergy L theta) (Set.Ioi 0) volume := by
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp ((-2 * u_min) * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hmeas : AEStronglyMeasurable (heatContinuousEnergy L theta)
      (volume.restrict (Set.Ioi 0)) :=
    ((continuousOn_heatContinuousEnergy hL hcont).mono
      Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine (hexp_int.const_mul (heatContinuousEnergy L theta 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hnonneg := heatContinuousEnergy_nonneg hL theta t
  have hdecay := heatContinuousEnergy_le_exp hL hsol hu_lower hcont hcont_dt hint_xx hint_u ht.le
  rw [Real.norm_of_nonneg hnonneg]; linarith

/-- Explicit upper bound $\int_0^\infty E(t)\,\mathrm{d}t \le E(0) / (2 u_{\min})$ on the total
thermal energy integral under uniform positive cooling `u_min > 0`. -/
theorem integral_heatContinuousEnergy_le {L u_min : ℝ} (hL : 0 ≤ L) (hu_min : 0 < u_min)
    {theta : ℝ → ℝ → ℝ} {u : ℝ → ℝ} (hsol : IsCoolingHeatPDESolution L theta u)
    (hu_lower : ∀ x ∈ Set.Icc (0 : ℝ) L, u_min ≤ u x)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ theta p.2 p.1) (Set.Ici 0 ×ˢ Set.Icc 0 L))
    (hcont_dt : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ theta p.2 s) p.1)
      (Set.Ioi 0 ×ˢ Set.Icc 0 L))
    (hint_xx : ∀ t > 0, IntervalIntegrable (deriv (deriv (fun y ↦ theta y t))) volume 0 L)
    (hint_u : IntervalIntegrable u volume 0 L) :
    ∫ t in Set.Ioi (0 : ℝ), heatContinuousEnergy L theta t ≤
      heatContinuousEnergy L theta 0 / (2 * u_min) := by
  have hint_lhs :=
    integrableOn_heatContinuousEnergy hL hu_min hsol hu_lower hcont hcont_dt hint_xx hint_u
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * u_min * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hmono :
      ∫ t in Set.Ioi (0 : ℝ), heatContinuousEnergy L theta t ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * u_min * t) * heatContinuousEnergy L theta 0 :=
    setIntegral_mono_on hint_lhs (hexp_int.mul_const _) measurableSet_Ioi fun t ht ↦
      heatContinuousEnergy_le_exp hL hsol hu_lower hcont hcont_dt hint_xx hint_u
        (Set.mem_Ioi.mp ht).le
  have hexp_val : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * u_min * t) = (2 * u_min)⁻¹ := by
    have heq := integral_exp_mul_Ioi (a := -2 * u_min) (by linarith) 0
    simp only [mul_zero, Real.exp_zero] at heq
    rw [heq]; field_simp [hu_min.ne']
  rw [integral_mul_const, hexp_val] at hmono
  rwa [div_eq_mul_inv, mul_comm]

/-- Section 4.2 periodic initial temperature profile
$\theta_0(x) = 50 \sin(8 \pi x / 10) + 90$ on $[0, 10]$. -/
noncomputable def sec4InitialTemp (x : ℝ) : ℝ := 50 * Real.sin (8 * Real.pi * x / 10) + 90

/-- Unfolding identity for `sec4InitialTemp`. -/
theorem sec4InitialTemp_def :
    sec4InitialTemp = fun x ↦ 50 * Real.sin (8 * Real.pi * x / 10) + 90 := by rfl

/-- Pointwise evaluation formula for `sec4InitialTemp`. -/
@[simp, grind =]
theorem sec4InitialTemp_apply (x : ℝ) :
    sec4InitialTemp x = 50 * Real.sin (8 * Real.pi * x / 10) + 90 := by rfl

/-- Pointwise bounds `40 ≤ sec4InitialTemp x ≤ 140`. -/
theorem sec4InitialTemp_bounds (x : ℝ) :
    40 ≤ sec4InitialTemp x ∧ sec4InitialTemp x ≤ 140 := by
  rw [sec4InitialTemp_apply]
  constructor <;> linarith [Real.neg_one_le_sin (8 * Real.pi * x / 10),
    Real.sin_le_one (8 * Real.pi * x / 10)]

/-- Boundary periodicity of `sec4InitialTemp` on `[0, 10]`. -/
theorem sec4InitialTemp_periodic : sec4InitialTemp 0 = sec4InitialTemp 10 := by
  rw [sec4InitialTemp_apply, sec4InitialTemp_apply]
  rw [show 8 * Real.pi * (0 : ℝ) / 10 = 0 by ring,
    show 8 * Real.pi * (10 : ℝ) / 10 = ((8 : ℕ) : ℝ) * Real.pi by norm_num,
    Real.sin_zero, Real.sin_nat_mul_pi]

/-- Exact spatial integral `∫ x in 0..10, sec4InitialTemp x = 900`. -/
theorem integral_sec4InitialTemp : ∫ x in (0 : ℝ)..10, sec4InitialTemp x = 900 := by
  let F : ℝ → ℝ := fun x ↦ -(50 * 10 / (8 * Real.pi)) * Real.cos (8 * Real.pi * x / 10) + 90 * x
  have hderiv : ∀ x ∈ [[(0 : ℝ), 10]], HasDerivAt F (sec4InitialTemp x) x := by
    intro x _
    have harg : HasDerivAt (fun y : ℝ ↦ 8 * Real.pi * y / 10) (8 * Real.pi / 10) x := by
      have heq : (fun y : ℝ ↦ 8 * Real.pi * y / 10) = fun y ↦ (8 * Real.pi / 10) * y :=
        funext fun y ↦ by ring
      rw [heq]; simpa using (hasDerivAt_id x).const_mul (8 * Real.pi / 10)
    have hmul := (harg.cos).const_mul (-(50 * 10 / (8 * Real.pi)))
    have hlin : HasDerivAt (fun y : ℝ ↦ 90 * y) 90 x := by
      simpa using (hasDerivAt_id x).const_mul (90 : ℝ)
    convert hmul.add hlin using 1
    rw [sec4InitialTemp_apply]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]
  have hint : IntervalIntegrable sec4InitialTemp volume 0 10 :=
    ((continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).div_const 10))).add
      continuous_const).intervalIntegrable 0 10
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [show 8 * Real.pi * (0 : ℝ) / 10 = 0 by ring,
    show 8 * Real.pi * (10 : ℝ) / 10 = ((8 : ℕ) : ℝ) * Real.pi by norm_num,
    Real.cos_zero, Real.cos_nat_mul_pi]; norm_num

/-- Normalization of the Section 4.2 initial particle sampling density
$\theta_0(x) / \int_0^{10} \theta_0(y)\,\mathrm{d}y$ on $[0, 10]$. -/
theorem sec4InitialDensity_normalized :
    0 < ∫ x in (0 : ℝ)..10, sec4InitialTemp x ∧
      ∫ x in (0 : ℝ)..10,
        sec4InitialTemp x / (∫ y in (0 : ℝ)..10, sec4InitialTemp y) = 1 := by
  rw [integral_sec4InitialTemp]
  refine ⟨by norm_num, ?_⟩
  rw [intervalIntegral.integral_div, integral_sec4InitialTemp]; norm_num

/-! ### Spatial Cell Indicators and Piecewise-Constant Control -/

/-- Half-open spatial cell indicator
$\mathcal{I}_n(x) = \mathbf{1}_{[n\,\Delta x, (n+1)\,\Delta x)}(x)$
for cell index `n : ℕ` and cell width `dx : ℝ`. -/
noncomputable def cellIndicator (dx : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if (n : ℝ) * dx ≤ x ∧ x < ((n : ℝ) + 1) * dx then 1 else 0

/-- Unfolding identity for `cellIndicator`. -/
theorem cellIndicator_def (dx : ℝ) (n : ℕ) : cellIndicator dx n =
    fun x ↦ if (n : ℝ) * dx ≤ x ∧ x < ((n : ℝ) + 1) * dx then 1 else 0 := by rfl

/-- Pointwise evaluation formula for `cellIndicator`. -/
@[simp, grind =]
theorem cellIndicator_apply (dx : ℝ) (n : ℕ) (x : ℝ) : cellIndicator dx n x =
    if (n : ℝ) * dx ≤ x ∧ x < ((n : ℝ) + 1) * dx then 1 else 0 := by rfl

/-- Evaluation of `cellIndicator` inside the cell `[n * dx, (n + 1) * dx)`. -/
theorem cellIndicator_of_mem {dx : ℝ} {n : ℕ} {x : ℝ}
    (hlo : (n : ℝ) * dx ≤ x) (hhi : x < ((n : ℝ) + 1) * dx) : cellIndicator dx n x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlo, hhi⟩ h

/-- Evaluation of `cellIndicator` outside the cell `[n * dx, (n + 1) * dx)`. -/
theorem cellIndicator_of_not_mem {dx : ℝ} {n : ℕ} {x : ℝ}
    (h : ¬ ((n : ℝ) * dx ≤ x ∧ x < ((n : ℝ) + 1) * dx)) : cellIndicator dx n x = 0 :=
  ite_eq_right_iff.mpr fun hmem ↦ absurd hmem h

/-- Characterization of when `cellIndicator dx n x = 1`. -/
theorem cellIndicator_eq_one_iff {dx : ℝ} {n : ℕ} {x : ℝ} :
    cellIndicator dx n x = 1 ↔ (n : ℝ) * dx ≤ x ∧ x < ((n : ℝ) + 1) * dx := by
  rw [cellIndicator_apply]; split_ifs with h <;> simp [h]

/-- Characterization of when `cellIndicator dx n x = 0`. -/
theorem cellIndicator_eq_zero_iff {dx : ℝ} {n : ℕ} {x : ℝ} :
    cellIndicator dx n x = 0 ↔ ¬ ((n : ℝ) * dx ≤ x ∧ x < ((n : ℝ) + 1) * dx) := by
  rw [cellIndicator_apply]; split_ifs with h <;> simp [h]

/-- Lower bound `0 ≤ cellIndicator dx n x`. -/
theorem cellIndicator_nonneg (dx : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ cellIndicator dx n x := by
  rw [cellIndicator_apply]; split_ifs <;> norm_num

/-- Upper bound `cellIndicator dx n x ≤ 1`. -/
theorem cellIndicator_le_one (dx : ℝ) (n : ℕ) (x : ℝ) : cellIndicator dx n x ≤ 1 := by
  rw [cellIndicator_apply]; split_ifs <;> norm_num

/-- Idempotence `(cellIndicator dx n x) ^ 2 = cellIndicator dx n x`. -/
theorem cellIndicator_sq (dx : ℝ) (n : ℕ) (x : ℝ) :
    (cellIndicator dx n x) ^ 2 = cellIndicator dx n x := by
  rw [cellIndicator_apply]; split_ifs <;> norm_num

/-- Disjointness of distinct half-open spatial cells `[n₁ * dx, (n₁ + 1) * dx)` and
`[n₂ * dx, (n₂ + 1) * dx)`. -/
theorem cellIndicator_mul_of_ne (dx : ℝ) {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) (x : ℝ) :
    cellIndicator dx n₁ x * cellIndicator dx n₂ x = 0 := by
  rw [cellIndicator_apply, cellIndicator_apply]
  split_ifs with h₁ h₂
  · exfalso
    have hdx : 0 < dx := by nlinarith [h₁.1, h₁.2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((n₁ : ℝ) + 1) ≤ (n₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [h₁.2, h₂.1, mul_le_mul_of_nonneg_right hle hdx.le]
    · have hle : ((n₂ : ℝ) + 1) ≤ (n₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [h₂.2, h₁.1, mul_le_mul_of_nonneg_right hle hdx.le]
  all_goals ring

/-- Partition of unity: on `[0, N * dx)` with `0 < dx`, the cell indicators sum to `1`. -/
theorem sum_cellIndicator_eq_one {N : ℕ} {dx x : ℝ} (hdx : 0 < dx)
    (hx0 : 0 ≤ x) (hxN : x < (N : ℝ) * dx) :
    ∑ n : Fin N, cellIndicator dx n.1 x = 1 := by
  let k : ℕ := Nat.floor (x / dx)
  have hk_lt : k < N := (Nat.floor_lt (div_nonneg hx0 hdx.le)).mpr ((div_lt_iff₀ hdx).mpr hxN)
  have hk_lo : (k : ℝ) * dx ≤ x := (le_div_iff₀ hdx).mp (Nat.floor_le (div_nonneg hx0 hdx.le))
  have hk_hi : x < ((k : ℝ) + 1) * dx := (div_lt_iff₀ hdx).mp (Nat.lt_floor_add_one (x / dx))
  let kf : Fin N := ⟨k, hk_lt⟩
  rw [Finset.sum_eq_single kf]
  · exact cellIndicator_of_mem hk_lo hk_hi
  · intro m _ hm
    have hdisj := cellIndicator_mul_of_ne dx (fun heq ↦ hm (Fin.ext heq)) x
    rwa [cellIndicator_of_mem hk_lo hk_hi, mul_one] at hdisj
  · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ kf))

/-- Outside `[0, N * dx)` (with `0 ≤ dx`), all cell indicators vanish and sum to `0`. -/
theorem sum_cellIndicator_eq_zero_of_not_mem {N : ℕ} {dx x : ℝ} (hdx : 0 ≤ dx)
    (hx : ¬ (0 ≤ x ∧ x < (N : ℝ) * dx)) :
    ∑ n : Fin N, cellIndicator dx n.1 x = 0 := by
  refine Finset.sum_eq_zero fun n _ ↦ cellIndicator_of_not_mem fun ⟨hlo, hhi⟩ ↦ hx ?_
  have hle : ((n.1 : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.2
  exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hdx) hlo,
    lt_of_lt_of_le hhi (mul_le_mul_of_nonneg_right hle hdx)⟩

/-- Piecewise-constant spatial cooling rate $\hat{u}(x) = \sum_{n} \mathcal{I}_n(x) \hat{u}_n$. -/
noncomputable def piecewiseControl (dx : ℝ) {N : ℕ} (u : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ n : Fin N, cellIndicator dx n.1 x * u n

/-- Unfolding identity for `piecewiseControl`. -/
theorem piecewiseControl_def (dx : ℝ) {N : ℕ} (u : Fin N → ℝ) :
    piecewiseControl dx u = fun x ↦ ∑ n : Fin N, cellIndicator dx n.1 x * u n := by rfl

/-- Pointwise evaluation formula for `piecewiseControl`. -/
@[simp, grind =]
theorem piecewiseControl_apply (dx : ℝ) {N : ℕ} (u : Fin N → ℝ) (x : ℝ) :
    piecewiseControl dx u x = ∑ n : Fin N, cellIndicator dx n.1 x * u n := by rfl

/-- Evaluation of `piecewiseControl` inside cell `n`. -/
theorem piecewiseControl_eq_of_mem {dx : ℝ} {N : ℕ} (u : Fin N → ℝ) (n : Fin N) {x : ℝ}
    (hlo : (n.1 : ℝ) * dx ≤ x) (hhi : x < ((n.1 : ℝ) + 1) * dx) :
    piecewiseControl dx u x = u n := by
  rw [piecewiseControl_apply, Finset.sum_eq_single n]
  · rw [cellIndicator_of_mem hlo hhi, one_mul]
  · intro m _ hm
    have hdisj := cellIndicator_mul_of_ne dx (fun heq ↦ hm (Fin.ext heq)) x
    rw [cellIndicator_of_mem hlo hhi, mul_one] at hdisj
    rw [hdisj, zero_mul]
  · intro hn_mem; exact False.elim (hn_mem (Finset.mem_univ n))

/-- Evaluation of `piecewiseControl` outside `[0, N * dx)`. -/
theorem piecewiseControl_eq_zero_of_not_mem {dx : ℝ} (hdx : 0 ≤ dx) {N : ℕ}
    (u : Fin N → ℝ) {x : ℝ} (hx : ¬ (0 ≤ x ∧ x < (N : ℝ) * dx)) :
    piecewiseControl dx u x = 0 := by
  rw [piecewiseControl_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hzero : cellIndicator dx n.1 x = 0 := by
    refine cellIndicator_of_not_mem fun ⟨hlo, hhi⟩ ↦ hx ?_
    have hle : ((n.1 : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.2
    exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hdx) hlo,
      lt_of_lt_of_le hhi (mul_le_mul_of_nonneg_right hle hdx)⟩
  rw [hzero, zero_mul]

/-- Lower bound on `piecewiseControl` over `[0, N * dx)` from componentwise bounds on `u`. -/
theorem piecewiseControl_lower_bound {dx : ℝ} (hdx : 0 < dx) {N : ℕ}
    {u : Fin N → ℝ} {u_min : ℝ} (hu : ∀ n : Fin N, u_min ≤ u n)
    {x : ℝ} (hx0 : 0 ≤ x) (hxN : x < (N : ℝ) * dx) :
    u_min ≤ piecewiseControl dx u x := by
  rw [piecewiseControl_apply]
  calc
    u_min = (∑ n : Fin N, cellIndicator dx n.1 x) * u_min := by
      rw [sum_cellIndicator_eq_one hdx hx0 hxN, one_mul]
    _ = ∑ n : Fin N, cellIndicator dx n.1 x * u_min := Finset.sum_mul _ _ _
    _ ≤ ∑ n : Fin N, cellIndicator dx n.1 x * u n :=
      Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hu n) (cellIndicator_nonneg dx n.1 x)

/-- Predicate identifying the grid cell boundary points $x = k\,\Delta x$ ($0 \le k \le N$). -/
def IsCellBoundary (dx : ℝ) (N : ℕ) (x : ℝ) : Prop := ∃ k : ℕ, k ≤ N ∧ x = (k : ℝ) * dx

/-- Unfolding identity for `IsCellBoundary`. -/
theorem isCellBoundary_def (dx : ℝ) (N : ℕ) (x : ℝ) :
    IsCellBoundary dx N x = (∃ k : ℕ, k ≤ N ∧ x = (k : ℝ) * dx) := by rfl

/-- Characterization of `IsCellBoundary`. -/
@[simp, grind =]
theorem isCellBoundary_iff {dx : ℝ} {N : ℕ} {x : ℝ} :
    IsCellBoundary dx N x ↔ ∃ k : ℕ, k ≤ N ∧ x = (k : ℝ) * dx := by exact Iff.rfl

/-- Local constancy of `cellIndicator dx n` away from the two endpoints `n * dx` and
`(n + 1) * dx`. -/
theorem exists_nhds_cellIndicator_eq_const (dx : ℝ) (n : ℕ) {x : ℝ}
    (hlo : x ≠ (n : ℝ) * dx) (hhi : x ≠ ((n : ℝ) + 1) * dx) :
    ∃ s ∈ 𝓝 x, ∃ c : ℝ, ∀ y ∈ s, cellIndicator dx n y = c := by
  rcases lt_or_gt_of_ne hlo with hlt_lo | hgt_lo
  · exact ⟨Set.Iio ((n : ℝ) * dx), Iio_mem_nhds hlt_lo, 0, fun y hy ↦
      cellIndicator_of_not_mem fun hmem ↦ absurd hmem.1 (not_le_of_gt hy)⟩
  · rcases lt_or_gt_of_ne hhi with hlt_hi | hgt_hi
    · exact ⟨Set.Ioo ((n : ℝ) * dx) (((n : ℝ) + 1) * dx), Ioo_mem_nhds hgt_lo hlt_hi, 1,
        fun y hy ↦ cellIndicator_of_mem hy.1.le hy.2⟩
    · exact ⟨Set.Ioi (((n : ℝ) + 1) * dx), Ioi_mem_nhds hgt_hi, 0, fun y hy ↦
        cellIndicator_of_not_mem fun hmem ↦ absurd hmem.2 (not_lt_of_gt hy)⟩

/-- Zero derivative of `cellIndicator dx n` away from the cell endpoints `n * dx` and
`(n + 1) * dx`. -/
theorem hasDerivAt_cellIndicator_zero (dx : ℝ) (n : ℕ) {x : ℝ}
    (hlo : x ≠ (n : ℝ) * dx) (hhi : x ≠ ((n : ℝ) + 1) * dx) :
    HasDerivAt (cellIndicator dx n) 0 x := by
  obtain ⟨s, hs, c, hc⟩ := exists_nhds_cellIndicator_eq_const dx n hlo hhi
  exact (hasDerivAt_const x c).congr_of_eventuallyEq (Filter.eventually_of_mem hs hc)

/-- Local constancy of `piecewiseControl dx u` away from cell boundaries
`IsCellBoundary dx N x`. -/
theorem exists_nhds_piecewiseControl_eq_const {dx : ℝ} (hdx : 0 < dx) {N : ℕ}
    (u : Fin N → ℝ) {x : ℝ} (hx : ¬ IsCellBoundary dx N x) :
    ∃ s ∈ 𝓝 x, ∃ c : ℝ, ∀ y ∈ s, piecewiseControl dx u y = c := by
  have hx0_ne : x ≠ 0 := fun heq ↦ hx ⟨0, Nat.zero_le N, by simp [heq]⟩
  have hxN_ne : x ≠ (N : ℝ) * dx := fun heq ↦ hx ⟨N, le_rfl, heq⟩
  rcases lt_or_gt_of_ne hx0_ne with hx_neg | hx_pos
  · exact ⟨Set.Iio 0, Iio_mem_nhds hx_neg, 0, fun y hy ↦
      piecewiseControl_eq_zero_of_not_mem hdx.le u fun h ↦ absurd h.1 (not_le_of_gt hy)⟩
  · rcases lt_or_gt_of_ne hxN_ne with hx_lt | hx_gt
    · let k : ℕ := Nat.floor (x / dx)
      have hk_lt : k < N :=
        (Nat.floor_lt (div_nonneg hx_pos.le hdx.le)).mpr ((div_lt_iff₀ hdx).mpr hx_lt)
      have hk_lo_le : (k : ℝ) * dx ≤ x :=
        (le_div_iff₀ hdx).mp (Nat.floor_le (div_nonneg hx_pos.le hdx.le))
      have hk_lo : (k : ℝ) * dx < x :=
        lt_of_le_of_ne hk_lo_le (Ne.symm fun heq ↦ hx ⟨k, hk_lt.le, heq⟩)
      have hk_hi : x < ((k : ℝ) + 1) * dx := (div_lt_iff₀ hdx).mp (Nat.lt_floor_add_one (x / dx))
      let kf : Fin N := ⟨k, hk_lt⟩
      exact ⟨Set.Ioo ((k : ℝ) * dx) (((k : ℝ) + 1) * dx), Ioo_mem_nhds hk_lo hk_hi, u kf,
        fun y hy ↦ piecewiseControl_eq_of_mem u kf hy.1.le hy.2⟩
    · exact ⟨Set.Ioi ((N : ℝ) * dx), Ioi_mem_nhds hx_gt, 0, fun y hy ↦
        piecewiseControl_eq_zero_of_not_mem hdx.le u fun h ↦ absurd h.2 (not_lt_of_gt hy)⟩

/-- Zero derivative of `piecewiseControl dx u` away from cell boundaries `IsCellBoundary dx N x`,
justifying the zero bottom-left block of the heat-step Jacobian in the adjoint system. -/
theorem hasDerivAt_piecewiseControl_zero {dx : ℝ} (hdx : 0 < dx) {N : ℕ}
    (u : Fin N → ℝ) {x : ℝ} (hx : ¬ IsCellBoundary dx N x) :
    HasDerivAt (piecewiseControl dx u) 0 x := by
  obtain ⟨s, hs, c, hc⟩ := exists_nhds_piecewiseControl_eq_const hdx u hx
  exact (hasDerivAt_const x c).congr_of_eventuallyEq (Filter.eventually_of_mem hs hc)

/-! ### Trapezoid-Rule Discrete Objective and Joint Fréchet Derivative -/

/-- Trapezoid quadrature weight: `1 / 2` at the endpoint time indices `τ = 0` and `τ = T`,
and `1` at interior time indices. -/
noncomputable def trapezoidTimeWeight (T : ℕ) (τ : Fin (T + 1)) : ℝ :=
  if τ.1 = 0 ∨ τ.1 = T then 1 / 2 else 1

/-- Unfolding identity for `trapezoidTimeWeight`. -/
theorem trapezoidTimeWeight_def (T : ℕ) :
    trapezoidTimeWeight T = fun τ ↦ if τ.1 = 0 ∨ τ.1 = T then 1 / 2 else 1 := by rfl

/-- Pointwise evaluation formula for `trapezoidTimeWeight`. -/
@[simp, grind =]
theorem trapezoidTimeWeight_apply (T : ℕ) (τ : Fin (T + 1)) :
    trapezoidTimeWeight T τ = if τ.1 = 0 ∨ τ.1 = T then 1 / 2 else 1 := by rfl

/-- Endpoint evaluation of `trapezoidTimeWeight` at `τ = 0`. -/
theorem trapezoidTimeWeight_zero (T : ℕ) : trapezoidTimeWeight T 0 = 1 / 2 :=
  ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h

/-- Endpoint evaluation of `trapezoidTimeWeight` at `τ = Fin.last T`. -/
theorem trapezoidTimeWeight_last (T : ℕ) : trapezoidTimeWeight T (Fin.last T) = 1 / 2 :=
  ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h

/-- Interior evaluation of `trapezoidTimeWeight` for `0 < τ.1` and `τ.1 < T`. -/
theorem trapezoidTimeWeight_interior {T : ℕ} {τ : Fin (T + 1)}
    (h0 : 0 < τ.1) (hT : τ.1 < T) : trapezoidTimeWeight T τ = 1 :=
  ite_eq_right_iff.mpr fun h ↦ by rcases h with heq | heq <;> omega

/-- Positivity of `trapezoidTimeWeight`. -/
theorem trapezoidTimeWeight_pos (T : ℕ) (τ : Fin (T + 1)) : 0 < trapezoidTimeWeight T τ := by
  rw [trapezoidTimeWeight_apply]; split_ifs <;> norm_num

/-- Nonnegativity of `trapezoidTimeWeight`. -/
theorem trapezoidTimeWeight_nonneg (T : ℕ) (τ : Fin (T + 1)) : 0 ≤ trapezoidTimeWeight T τ :=
  (trapezoidTimeWeight_pos T τ).le

/-- Upper bound `trapezoidTimeWeight T τ ≤ 1`. -/
theorem trapezoidTimeWeight_le_one (T : ℕ) (τ : Fin (T + 1)) : trapezoidTimeWeight T τ ≤ 1 := by
  rw [trapezoidTimeWeight_apply]; split_ifs <;> norm_num

/-- Time-and-space discretized trapezoid-rule objective
$\hat{\mathcal{J}}(\hat{\theta}, \hat{u}) = \Delta t \sum_{\tau=0}^T'' \Delta x \frac{1}{2}
\hat{\theta}_\tau^\top \hat{\theta}_\tau + \nu \Delta x \frac{1}{2} \hat{u}^\top \hat{u}$. -/
noncomputable def heatDiscreteObjective {T N : ℕ} (dx dt nu : ℝ)
    (theta : Fin (T + 1) → Fin N → ℝ) (u : Fin N → ℝ) : ℝ :=
  dt * (∑ τ : Fin (T + 1), trapezoidTimeWeight T τ *
    (dx * (1 / 2 : ℝ) * ∑ n : Fin N, (theta τ n) ^ 2)) +
    nu * dx * (1 / 2 : ℝ) * ∑ n : Fin N, (u n) ^ 2

/-- Unfolding identity for `heatDiscreteObjective`. -/
theorem heatDiscreteObjective_def {T N : ℕ} (dx dt nu : ℝ) :
    heatDiscreteObjective (T := T) (N := N) dx dt nu = fun theta u ↦
      dt * (∑ τ : Fin (T + 1), trapezoidTimeWeight T τ *
        (dx * (1 / 2 : ℝ) * ∑ n : Fin N, (theta τ n) ^ 2)) +
        nu * dx * (1 / 2 : ℝ) * ∑ n : Fin N, (u n) ^ 2 := by rfl

/-- Pointwise evaluation formula for `heatDiscreteObjective`. -/
@[simp, grind =]
theorem heatDiscreteObjective_apply {T N : ℕ} (dx dt nu : ℝ)
    (theta : Fin (T + 1) → Fin N → ℝ) (u : Fin N → ℝ) :
    heatDiscreteObjective dx dt nu theta u =
      dt * (∑ τ : Fin (T + 1), trapezoidTimeWeight T τ *
        (dx * (1 / 2 : ℝ) * ∑ n : Fin N, (theta τ n) ^ 2)) +
        nu * dx * (1 / 2 : ℝ) * ∑ n : Fin N, (u n) ^ 2 := by rfl

/-- Nonnegativity of `heatDiscreteObjective` for `0 ≤ dx`, `0 ≤ dt`, and `0 ≤ nu`. -/
theorem heatDiscreteObjective_nonneg {T N : ℕ} {dx dt nu : ℝ}
    (hdx : 0 ≤ dx) (hdt : 0 ≤ dt) (hnu : 0 ≤ nu)
    (theta : Fin (T + 1) → Fin N → ℝ) (u : Fin N → ℝ) :
    0 ≤ heatDiscreteObjective dx dt nu theta u := by
  rw [heatDiscreteObjective_apply]
  refine add_nonneg (mul_nonneg hdt (Finset.sum_nonneg fun τ _ ↦ ?_)) ?_
  · exact mul_nonneg (trapezoidTimeWeight_nonneg T τ)
      (mul_nonneg (mul_nonneg hdx (by positivity)) (Finset.sum_nonneg fun n _ ↦ sq_nonneg _))
  · exact mul_nonneg (mul_nonneg (mul_nonneg hnu hdx) (by positivity))
      (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)

/-- Continuous linear map representing the partial Fréchet derivative of
`heatDiscreteObjective dx dt nu` with respect to the state grid `theta`. -/
noncomputable def heatDiscreteObjectiveThetaDeriv {T N : ℕ} (dx dt : ℝ)
    (theta : Fin (T + 1) → Fin N → ℝ) : (Fin (T + 1) → Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ τ : Fin (T + 1), ∑ n : Fin N,
    (dt * trapezoidTimeWeight T τ * dx * theta τ n) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (T + 1) ↦ Fin N → ℝ) τ))

/-- Unfolding identity for `heatDiscreteObjectiveThetaDeriv`. -/
theorem heatDiscreteObjectiveThetaDeriv_def {T N : ℕ} (dx dt : ℝ) :
    heatDiscreteObjectiveThetaDeriv (T := T) (N := N) dx dt = fun theta ↦
      ∑ τ : Fin (T + 1), ∑ n : Fin N,
        (dt * trapezoidTimeWeight T τ * dx * theta τ n) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n).comp
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin (T + 1) ↦ Fin N → ℝ) τ)) := by rfl

/-- Pointwise evaluation formula for `heatDiscreteObjectiveThetaDeriv`. -/
@[simp, grind =]
theorem heatDiscreteObjectiveThetaDeriv_apply {T N : ℕ} (dx dt : ℝ)
    (theta dtheta : Fin (T + 1) → Fin N → ℝ) :
    heatDiscreteObjectiveThetaDeriv dx dt theta dtheta =
      ∑ τ : Fin (T + 1), ∑ n : Fin N,
        dt * trapezoidTimeWeight T τ * dx * theta τ n * dtheta τ n := by
  rw [heatDiscreteObjectiveThetaDeriv_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc]

/-- Continuous linear map representing the partial Fréchet derivative of
`heatDiscreteObjective dx dt nu` with respect to the control vector `u`. -/
noncomputable def heatDiscreteObjectiveUDeriv {N : ℕ} (dx nu : ℝ) (u : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ n : Fin N, (nu * dx * u n) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n

/-- Unfolding identity for `heatDiscreteObjectiveUDeriv`. -/
theorem heatDiscreteObjectiveUDeriv_def {N : ℕ} (dx nu : ℝ) :
    heatDiscreteObjectiveUDeriv (N := N) dx nu = fun u ↦
      ∑ n : Fin N, (nu * dx * u n) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n := by rfl

/-- Pointwise evaluation formula for `heatDiscreteObjectiveUDeriv`. -/
@[simp, grind =]
theorem heatDiscreteObjectiveUDeriv_apply {N : ℕ} (dx nu : ℝ) (u du : Fin N → ℝ) :
    heatDiscreteObjectiveUDeriv dx nu u du = ∑ n : Fin N, nu * dx * u n * du n := by
  rw [heatDiscreteObjectiveUDeriv_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc]

private lemma hasFDerivAt_clm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun z : E ↦ (L z) ^ 2) ((2 * L x) • L) x := by
  have hsq : HasFDerivAt (fun z : E ↦ L z * L z) (L x • L + L x • L) x :=
    L.hasFDerivAt.mul L.hasFDerivAt
  have hfn : (fun z : E ↦ L z * L z) = fun z ↦ (L z) ^ 2 := funext fun z ↦ (sq _).symm
  have hmap : L x • L + L x • L = (2 * L x) • L := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rwa [hfn, hmap] at hsq

/-- Joint Fréchet derivative of `Function.uncurry (heatDiscreteObjective dx dt nu)` with respect
to `(theta, u)`. -/
theorem hasFDerivAt_heatDiscreteObjective {T N : ℕ} (dx dt nu : ℝ)
    (theta : Fin (T + 1) → Fin N → ℝ) (u : Fin N → ℝ) :
    HasFDerivAt (Function.uncurry (heatDiscreteObjective (T := T) (N := N) dx dt nu))
      ((heatDiscreteObjectiveThetaDeriv dx dt theta).coprod
        (heatDiscreteObjectiveUDeriv dx nu u)) (theta, u) := by
  let Θ := Fin (T + 1) → Fin N → ℝ
  let U := Fin N → ℝ
  let fst := ContinuousLinearMap.fst ℝ Θ U
  let snd := ContinuousLinearMap.snd ℝ Θ U
  let projT (τ : Fin (T + 1)) (n : Fin N) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (T + 1) ↦ U) τ)).comp fst
  let projU (n : Fin N) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n).comp snd
  have hinner : ∀ τ : Fin (T + 1),
      HasFDerivAt
        (fun z : Θ × U ↦
          trapezoidTimeWeight T τ * (dx * (1 / 2 : ℝ) * ∑ n : Fin N, (z.1 τ n) ^ 2))
        ((trapezoidTimeWeight T τ * (dx * (1 / 2 : ℝ))) •
          ∑ n : Fin N, (2 * theta τ n) • projT τ n) (theta, u) := by
    intro τ
    have hsum : HasFDerivAt (fun z : Θ × U ↦ ∑ n : Fin N, (z.1 τ n) ^ 2)
        (∑ n : Fin N, (2 * theta τ n) • projT τ n) (theta, u) :=
      HasFDerivAt.fun_sum fun n _ ↦ hasFDerivAt_clm_sq (projT τ n) (theta, u)
    have hsc := hsum.const_mul (trapezoidTimeWeight T τ * (dx * (1 / 2 : ℝ)))
    have hfn : (fun z : Θ × U ↦
        trapezoidTimeWeight T τ * (dx * (1 / 2 : ℝ)) * ∑ n : Fin N, (z.1 τ n) ^ 2) =
        fun z ↦ trapezoidTimeWeight T τ * (dx * (1 / 2 : ℝ) * ∑ n : Fin N, (z.1 τ n) ^ 2) :=
      funext fun z ↦ by ring
    rwa [hfn] at hsc
  have hpart1 : HasFDerivAt
      (fun z : Θ × U ↦ dt * ∑ τ : Fin (T + 1),
        trapezoidTimeWeight T τ * (dx * (1 / 2 : ℝ) * ∑ n : Fin N, (z.1 τ n) ^ 2))
      ((heatDiscreteObjectiveThetaDeriv dx dt theta).comp fst) (theta, u) := by
    have hsum_t : HasFDerivAt
        (fun z : Θ × U ↦ ∑ τ : Fin (T + 1),
          trapezoidTimeWeight T τ * (dx * (1 / 2 : ℝ) * ∑ n : Fin N, (z.1 τ n) ^ 2))
        (∑ τ : Fin (T + 1), (trapezoidTimeWeight T τ * (dx * (1 / 2 : ℝ))) •
          ∑ n : Fin N, (2 * theta τ n) • projT τ n) (theta, u) :=
      HasFDerivAt.fun_sum fun τ _ ↦ hinner τ
    have hsc := hsum_t.const_mul dt
    have hmap : dt • (∑ τ : Fin (T + 1), (trapezoidTimeWeight T τ * (dx * (1 / 2 : ℝ))) •
        ∑ n : Fin N, (2 * theta τ n) • projT τ n) =
        (heatDiscreteObjectiveThetaDeriv dx dt theta).comp fst := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.proj_apply, smul_eq_mul, heatDiscreteObjectiveThetaDeriv_apply,
        Finset.mul_sum, fst, projT]
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_; ring
    rwa [hmap] at hsc
  have hpart2 : HasFDerivAt
      (fun z : Θ × U ↦ nu * dx * (1 / 2 : ℝ) * ∑ n : Fin N, (z.2 n) ^ 2)
      ((heatDiscreteObjectiveUDeriv dx nu u).comp snd) (theta, u) := by
    have hsum_u : HasFDerivAt (fun z : Θ × U ↦ ∑ n : Fin N, (z.2 n) ^ 2)
        (∑ n : Fin N, (2 * u n) • projU n) (theta, u) :=
      HasFDerivAt.fun_sum fun n _ ↦ hasFDerivAt_clm_sq (projU n) (theta, u)
    have hsc := hsum_u.const_mul (nu * dx * (1 / 2 : ℝ))
    have hmap : (nu * dx * (1 / 2 : ℝ)) • (∑ n : Fin N, (2 * u n) • projU n) =
        (heatDiscreteObjectiveUDeriv dx nu u).comp snd := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, smul_eq_mul, heatDiscreteObjectiveUDeriv_apply,
        Finset.mul_sum, snd, projU]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
    rwa [hmap] at hsc
  have hadd := hpart1.add hpart2
  have hfn : ((fun z : Θ × U ↦ dt * ∑ τ : Fin (T + 1), trapezoidTimeWeight T τ *
        (dx * (1 / 2 : ℝ) * ∑ n : Fin N, (z.1 τ n) ^ 2)) +
        fun z ↦ nu * dx * (1 / 2 : ℝ) * ∑ n : Fin N, (z.2 n) ^ 2) =
      Function.uncurry (heatDiscreteObjective (T := T) (N := N) dx dt nu) :=
    funext fun z ↦ by simp only [Pi.add_apply, Function.uncurry, heatDiscreteObjective_apply]
  have hmap : (heatDiscreteObjectiveThetaDeriv dx dt theta).comp fst +
        (heatDiscreteObjectiveUDeriv dx nu u).comp snd =
      (heatDiscreteObjectiveThetaDeriv dx dt theta).coprod
        (heatDiscreteObjectiveUDeriv dx nu u) := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp only [add_apply, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', fst, snd]
  rwa [hfn, hmap] at hadd

/-- Partial Fréchet derivative of `heatDiscreteObjective` with respect to `theta`. -/
theorem hasFDerivAt_heatDiscreteObjective_theta {T N : ℕ} (dx dt nu : ℝ)
    (theta : Fin (T + 1) → Fin N → ℝ) (u : Fin N → ℝ) :
    HasFDerivAt (fun th ↦ heatDiscreteObjective dx dt nu th u)
      (heatDiscreteObjectiveThetaDeriv dx dt theta) theta := by
  have hpair : HasFDerivAt (fun th : Fin (T + 1) → Fin N → ℝ ↦ (th, u))
      ((ContinuousLinearMap.id ℝ _).prod 0) theta :=
    (hasFDerivAt_id theta).prodMk (hasFDerivAt_const u theta)
  have hcomp := (hasFDerivAt_heatDiscreteObjective dx dt nu theta u).comp theta hpair
  have hmap : ((heatDiscreteObjectiveThetaDeriv dx dt theta).coprod
        (heatDiscreteObjectiveUDeriv dx nu u)).comp
        ((ContinuousLinearMap.id ℝ (Fin (T + 1) → Fin N → ℝ)).prod 0) =
      heatDiscreteObjectiveThetaDeriv dx dt theta := by ext dth; simp
  rwa [hmap] at hcomp

/-- Partial Fréchet derivative of `heatDiscreteObjective` with respect to `u`. -/
theorem hasFDerivAt_heatDiscreteObjective_u {T N : ℕ} (dx dt nu : ℝ)
    (theta : Fin (T + 1) → Fin N → ℝ) (u : Fin N → ℝ) :
    HasFDerivAt (fun v ↦ heatDiscreteObjective dx dt nu theta v)
      (heatDiscreteObjectiveUDeriv dx nu u) u := by
  have hpair : HasFDerivAt (fun v : Fin N → ℝ ↦ (theta, v))
      ((0 : (Fin N → ℝ) →L[ℝ] (Fin (T + 1) → Fin N → ℝ)).prod
        (ContinuousLinearMap.id ℝ _)) u :=
    (hasFDerivAt_const theta u).prodMk (hasFDerivAt_id u)
  have hcomp := (hasFDerivAt_heatDiscreteObjective dx dt nu theta u).comp u hpair
  have hmap : ((heatDiscreteObjectiveThetaDeriv dx dt theta).coprod
        (heatDiscreteObjectiveUDeriv dx nu u)).comp
        ((0 : (Fin N → ℝ) →L[ℝ] (Fin (T + 1) → Fin N → ℝ)).prod
          (ContinuousLinearMap.id ℝ _)) =
      heatDiscreteObjectiveUDeriv dx nu u := by ext du; simp
  rwa [hmap] at hcomp

/-! ### Particle Binning Estimator and `O(P⁻¹)` Monte Carlo Variance Scaling -/

/-- Particle binning temperature estimator
$\hat{\Theta}_{n} = \sum_{p=1}^P \frac{1}{\Delta x}\mathcal{I}_n(X_p) W_p$ in spatial cell `n`. -/
noncomputable def binnedTemp {P : ℕ} (dx : ℝ) (X W : Fin P → ℝ) (n : ℕ) : ℝ :=
  ∑ p : Fin P, (1 / dx) * cellIndicator dx n (X p) * W p

/-- Unfolding identity for `binnedTemp`. -/
theorem binnedTemp_def {P : ℕ} (dx : ℝ) (X W : Fin P → ℝ) :
    binnedTemp dx X W = fun n ↦ ∑ p : Fin P, (1 / dx) * cellIndicator dx n (X p) * W p := by rfl

/-- Pointwise evaluation formula for `binnedTemp`. -/
@[simp, grind =]
theorem binnedTemp_apply {P : ℕ} (dx : ℝ) (X W : Fin P → ℝ) (n : ℕ) :
    binnedTemp dx X W n = ∑ p : Fin P, (1 / dx) * cellIndicator dx n (X p) * W p := by rfl

/-- Single-particle cell-binning observable $(x, w) \mapsto \frac{1}{\Delta x}\mathcal{I}_n(x) w$
for particle position `x` and unnormalized particle weight `w`. -/
noncomputable def binnedObservable (dx : ℝ) (n : ℕ) (xw : ℝ × ℝ) : ℝ :=
  (1 / dx) * cellIndicator dx n xw.1 * xw.2

/-- Unfolding identity for `binnedObservable`. -/
theorem binnedObservable_def (dx : ℝ) (n : ℕ) :
    binnedObservable dx n = fun xw ↦ (1 / dx) * cellIndicator dx n xw.1 * xw.2 := by rfl

/-- Pointwise evaluation formula for `binnedObservable`. -/
@[simp, grind =]
theorem binnedObservable_apply (dx : ℝ) (n : ℕ) (xw : ℝ × ℝ) :
    binnedObservable dx n xw = (1 / dx) * cellIndicator dx n xw.1 * xw.2 := by rfl

/-- Total-mass conservation for particle binning: when `0 < dx` and every particle lies in
`[0, N * dx)`, the Riemann cell sum `∑ n : Fin N, dx * binnedTemp dx X W n.1` equals the total
particle weight `∑ p : Fin P, W p`. -/
theorem sum_dx_mul_binnedTemp {P N : ℕ} {dx : ℝ} (hdx : 0 < dx)
    (X W : Fin P → ℝ) (hX : ∀ p : Fin P, 0 ≤ X p ∧ X p < (N : ℝ) * dx) :
    ∑ n : Fin N, dx * binnedTemp dx X W n.1 = ∑ p : Fin P, W p := by
  simp_rw [binnedTemp_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hrewrite : (∑ n : Fin N, dx * ((1 / dx) * cellIndicator dx n.1 (X p) * W p)) =
      (∑ n : Fin N, cellIndicator dx n.1 (X p)) * W p := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by field_simp [hdx.ne']
  rw [hrewrite, sum_cellIndicator_eq_one hdx (hX p).1 (hX p).2, one_mul]

/-- Exact bridge between the normalized-weight particle binning estimator and
`ProbabilityTheory.saaIndexedObjective`. -/
theorem binnedTemp_eq_saaIndexedObjective {P : ℕ} (dx : ℝ) (xw : Fin P → ℝ × ℝ) (n : ℕ) :
    binnedTemp dx (fun p ↦ (xw p).1) (fun p ↦ (xw p).2 / (P : ℝ)) n =
      ProbabilityTheory.saaIndexedObjective (fun m z ↦ binnedObservable dx m z) xw n := by
  rw [binnedTemp_apply, ProbabilityTheory.saaIndexedObjective_apply, Fintype.card_fin,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [binnedObservable_apply]; ring

/-- Linearity of expectation for general weighted particle binning `binnedTemp`. -/
theorem integral_binnedTemp_eq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℕ} (dx : ℝ) (X W : Fin P → Ω → ℝ) (n : ℕ)
    (hint : ∀ p : Fin P, Integrable (fun ω ↦ (1 / dx) * cellIndicator dx n (X p ω) * W p ω) μ) :
    ∫ ω, binnedTemp dx (fun p ↦ X p ω) (fun p ↦ W p ω) n ∂μ =
      ∑ p : Fin P, ∫ ω, (1 / dx) * cellIndicator dx n (X p ω) * W p ω ∂μ := by
  simp_rw [binnedTemp_apply]
  exact integral_finsetSum Finset.univ fun p _ ↦ hint p

/-- Exact unbiasedness of the `P`-particle binning estimator when particles `(X_p, W_p)` have
normalized weight `W_p / P` and common cell expectation `target n`. -/
theorem integral_binnedTemp_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℕ} (hP : 0 < P) (dx : ℝ) (xw : Fin P → Ω → ℝ × ℝ) (target : ℕ → ℝ) (n : ℕ)
    (hint : ∀ p : Fin P, Integrable (fun ω ↦ binnedObservable dx n (xw p ω)) μ)
    (hmean : ∀ p : Fin P, ∫ ω, binnedObservable dx n (xw p ω) ∂μ = target n) :
    ∫ ω, binnedTemp dx (fun p ↦ (xw p ω).1) (fun p ↦ (xw p ω).2 / (P : ℝ)) n ∂μ =
      target n := by
  have : Nonempty (Fin P) := ⟨⟨0, hP⟩⟩
  simp_rw [binnedTemp_eq_saaIndexedObjective]
  exact ProbabilityTheory.integral_saaIndexedObjective_eq hint hmean

/-- Variance decomposition for independent particle contributions via
`TauCeti.Probability.variance_weighted_coordinate_sum`. -/
theorem variance_binnedTemp_weighted_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℕ} (dx : ℝ) (X W : Fin P → Ω → ℝ) (n : ℕ)
    (hL2 : ∀ p : Fin P, MemLp (fun ω ↦ cellIndicator dx n (X p ω) * W p ω) 2 μ)
    (hindep : Pairwise fun p q ↦
      (fun ω ↦ cellIndicator dx n (X p ω) * W p ω) ⟂ᵢ[μ]
        (fun ω ↦ cellIndicator dx n (X q ω) * W q ω)) :
    Var[fun ω ↦ binnedTemp dx (fun p ↦ X p ω) (fun p ↦ W p ω) n; μ] =
      ∑ p : Fin P, (1 / dx) ^ 2 * Var[fun ω ↦ cellIndicator dx n (X p ω) * W p ω; μ] := by
  simp_rw [binnedTemp_apply, mul_assoc]
  exact TauCeti.Probability.variance_weighted_coordinate_sum (fun _ : Fin P ↦ (1 / dx)) hL2 hindep

/-- Exact $O(P^{-1})$ Monte Carlo variance scaling $\mathrm{Var}(\hat{\Theta}_n) = \sigma^2 / P$
for pairwise independent particle trajectories with normalized weights `W_p / P` and common
per-particle variance `σSq`. -/
theorem variance_binnedTemp_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℕ} (hP : 0 < P) (dx : ℝ) (xw : Fin P → Ω → ℝ × ℝ) {n : ℕ} {σSq : ℝ}
    (hL2 : ∀ p : Fin P, MemLp (fun ω ↦ binnedObservable dx n (xw p ω)) 2 μ)
    (hindep : Pairwise fun p q ↦
      (fun ω ↦ binnedObservable dx n (xw p ω)) ⟂ᵢ[μ]
        (fun ω ↦ binnedObservable dx n (xw q ω)))
    (hvar : ∀ p : Fin P, Var[fun ω ↦ binnedObservable dx n (xw p ω); μ] = σSq) :
    Var[fun ω ↦ binnedTemp dx (fun p ↦ (xw p ω).1) (fun p ↦ (xw p ω).2 / (P : ℝ)) n; μ] =
      σSq / P := by
  have : Nonempty (Fin P) := ⟨⟨0, hP⟩⟩
  simp_rw [binnedTemp_eq_saaIndexedObjective]
  simpa [Fintype.card_fin] using ProbabilityTheory.variance_saaIndexedObjective_eq hL2 hindep hvar

/-- Upper bound $\mathrm{Var}(\hat{\Theta}_n) \le \sigma^2 / P$ when each particle contribution
has variance at most `σSq`. -/
theorem variance_binnedTemp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℕ} (hP : 0 < P) (dx : ℝ) (xw : Fin P → Ω → ℝ × ℝ) {n : ℕ} {σSq : ℝ}
    (hL2 : ∀ p : Fin P, MemLp (fun ω ↦ binnedObservable dx n (xw p ω)) 2 μ)
    (hindep : Pairwise fun p q ↦
      (fun ω ↦ binnedObservable dx n (xw p ω)) ⟂ᵢ[μ]
        (fun ω ↦ binnedObservable dx n (xw q ω)))
    (hvar : ∀ p : Fin P, Var[fun ω ↦ binnedObservable dx n (xw p ω); μ] ≤ σSq) :
    Var[fun ω ↦ binnedTemp dx (fun p ↦ (xw p ω).1) (fun p ↦ (xw p ω).2 / (P : ℝ)) n; μ] ≤
      σSq / P := by
  have : Nonempty (Fin P) := ⟨⟨0, hP⟩⟩
  simp_rw [binnedTemp_eq_saaIndexedObjective]
  simpa [Fintype.card_fin] using ProbabilityTheory.variance_saaIndexedObjective_le hL2 hindep hvar

/-! ### Diffusion Step, Reweighting, Trajectory Bijection, and Feynman–Kac Formula -/

/-- Brownian diffusion position update
$X_{p,\tau+1} = X_{p,\tau} + \sqrt{2\,\Delta t}\,\xi_{p,\tau}$. -/
noncomputable def diffusionStep (dt x xi : ℝ) : ℝ := x + Real.sqrt (2 * dt) * xi

/-- Unfolding identity for `diffusionStep`. -/
theorem diffusionStep_def (dt : ℝ) :
    diffusionStep dt = fun x xi ↦ x + Real.sqrt (2 * dt) * xi := by rfl

/-- Pointwise evaluation formula for `diffusionStep`. -/
@[simp, grind =]
theorem diffusionStep_apply (dt x xi : ℝ) :
    diffusionStep dt x xi = x + Real.sqrt (2 * dt) * xi := by rfl

/-- Bundled spatial diffusion bijection `x ↦ x + √(2 * dt) * xi` for fixed `dt, xi`. -/
noncomputable def diffusionStepEquiv (dt xi : ℝ) : ℝ ≃ ℝ :=
  Equiv.addRight (Real.sqrt (2 * dt) * xi)

/-- Forward evaluation of `diffusionStepEquiv`. -/
@[simp, grind =]
theorem diffusionStepEquiv_apply (dt xi x : ℝ) :
    diffusionStepEquiv dt xi x = diffusionStep dt x xi := by rfl

/-- Inverse evaluation of `diffusionStepEquiv`. -/
@[simp, grind =]
theorem diffusionStepEquiv_symm_apply (dt xi x_next : ℝ) :
    (diffusionStepEquiv dt xi).symm x_next = x_next - Real.sqrt (2 * dt) * xi :=
  sub_eq_add_neg x_next (Real.sqrt (2 * dt) * xi)

/-- Exponential cooling weight update
$W_{p,\tau+1} = W_{p,\tau}\exp(-\Delta t\,u(X_{p,\tau+1}))$. -/
noncomputable def weightUpdate (dt : ℝ) (u_fn : ℝ → ℝ) (x_next w : ℝ) : ℝ :=
  w * Real.exp (-dt * u_fn x_next)

/-- Unfolding identity for `weightUpdate`. -/
theorem weightUpdate_def (dt : ℝ) (u_fn : ℝ → ℝ) :
    weightUpdate dt u_fn = fun x_next w ↦ w * Real.exp (-dt * u_fn x_next) := by rfl

/-- Pointwise evaluation formula for `weightUpdate`. -/
@[simp, grind =]
theorem weightUpdate_apply (dt : ℝ) (u_fn : ℝ → ℝ) (x_next w : ℝ) :
    weightUpdate dt u_fn x_next w = w * Real.exp (-dt * u_fn x_next) := by rfl

/-- Exact algebraic inversion of `weightUpdate`. -/
theorem weightUpdate_reverse (dt : ℝ) (u_fn : ℝ → ℝ) (x_next w : ℝ) :
    weightUpdate dt u_fn x_next w * Real.exp (dt * u_fn x_next) = w := by
  rw [weightUpdate_apply, mul_assoc, ← Real.exp_add]; simp

/-- Combined single-step particle transition $(X_\tau, W_\tau) \mapsto (X_{\tau+1}, W_{\tau+1})$
for time step `dt`, cooling profile `u_fn`, and standard normal increment `xi`. -/
noncomputable def heatParticleStep (dt : ℝ) (u_fn : ℝ → ℝ) (xi : ℝ) (xw : ℝ × ℝ) : ℝ × ℝ :=
  (diffusionStep dt xw.1 xi, weightUpdate dt u_fn (diffusionStep dt xw.1 xi) xw.2)

/-- Unfolding identity for `heatParticleStep`. -/
theorem heatParticleStep_def (dt : ℝ) (u_fn : ℝ → ℝ) (xi : ℝ) :
    heatParticleStep dt u_fn xi = fun xw ↦
      (diffusionStep dt xw.1 xi, weightUpdate dt u_fn (diffusionStep dt xw.1 xi) xw.2) := by rfl

/-- Pointwise evaluation formula for `heatParticleStep`. -/
@[simp, grind =]
theorem heatParticleStep_apply (dt : ℝ) (u_fn : ℝ → ℝ) (xi : ℝ) (xw : ℝ × ℝ) :
    heatParticleStep dt u_fn xi xw =
      (diffusionStep dt xw.1 xi, weightUpdate dt u_fn (diffusionStep dt xw.1 xi) xw.2) := by rfl

/-- Exact single-step forward/backward bijection `(X_τ, W_τ) ≃ (X_{τ+1}, W_{τ+1})` for an
increment `xi`, showing particle states are algebraically reversible without path storage. -/
noncomputable def heatParticleStepEquiv (dt : ℝ) (u_fn : ℝ → ℝ) (xi : ℝ) :
    (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := heatParticleStep dt u_fn xi
  invFun := fun xw_next ↦
    (xw_next.1 - Real.sqrt (2 * dt) * xi, xw_next.2 * Real.exp (dt * u_fn xw_next.1))
  left_inv xw := by
    ext
    · simp [heatParticleStep_apply, diffusionStep_apply]
    · simp [heatParticleStep_apply, weightUpdate_apply, mul_assoc, ← Real.exp_add]
  right_inv xw_next := by
    ext
    · simp [heatParticleStep_apply, diffusionStep_apply]
    · simp only [heatParticleStep_apply, diffusionStep_apply, weightUpdate_apply, sub_add_cancel]
      rw [mul_assoc, ← Real.exp_add]; simp

/-- Forward evaluation of `heatParticleStepEquiv`. -/
@[simp, grind =]
theorem heatParticleStepEquiv_apply (dt : ℝ) (u_fn : ℝ → ℝ) (xi : ℝ) (xw : ℝ × ℝ) :
    heatParticleStepEquiv dt u_fn xi xw = heatParticleStep dt u_fn xi xw := by rfl

/-- Inverse evaluation of `heatParticleStepEquiv`. -/
@[simp, grind =]
theorem heatParticleStepEquiv_symm_apply (dt : ℝ) (u_fn : ℝ → ℝ) (xi : ℝ) (xw_next : ℝ × ℝ) :
    (heatParticleStepEquiv dt u_fn xi).symm xw_next =
      (xw_next.1 - Real.sqrt (2 * dt) * xi, xw_next.2 * Real.exp (dt * u_fn xw_next.1)) := by rfl

/-- Recursive forward particle position trajectory $X_\tau$ driven by increments `xi : ℕ → ℝ`. -/
noncomputable def heatForwardPositions (dt x₀ : ℝ) (xi : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | τ + 1 => diffusionStep dt (heatForwardPositions dt x₀ xi τ) (xi τ)

/-- Initial position of `heatForwardPositions`. -/
@[simp, grind =]
theorem heatForwardPositions_zero (dt x₀ : ℝ) (xi : ℕ → ℝ) :
    heatForwardPositions dt x₀ xi 0 = x₀ := by rfl

/-- Recursive step of `heatForwardPositions`. -/
@[simp, grind =]
theorem heatForwardPositions_succ (dt x₀ : ℝ) (xi : ℕ → ℝ) (τ : ℕ) :
    heatForwardPositions dt x₀ xi (τ + 1) =
      diffusionStep dt (heatForwardPositions dt x₀ xi τ) (xi τ) := by rfl

/-- Closed-form sum representation of `heatForwardPositions`. -/
theorem heatForwardPositions_eq_add_sum (dt x₀ : ℝ) (xi : ℕ → ℝ) (τ : ℕ) :
    heatForwardPositions dt x₀ xi τ = x₀ + Real.sqrt (2 * dt) * ∑ k : Fin τ, xi k.1 := by
  induction τ with
  | zero => simp
  | succ τ ih =>
      rw [heatForwardPositions_succ, diffusionStep_apply, ih, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; ring

/-- Recursive forward particle weight trajectory $W_\tau$ driven by increments `xi : ℕ → ℝ`. -/
noncomputable def heatForwardWeights (dt : ℝ) (u_fn : ℝ → ℝ) (x₀ w₀ : ℝ) (xi : ℕ → ℝ) : ℕ → ℝ
  | 0 => w₀
  | τ + 1 => weightUpdate dt u_fn (heatForwardPositions dt x₀ xi (τ + 1))
      (heatForwardWeights dt u_fn x₀ w₀ xi τ)

/-- Initial weight of `heatForwardWeights`. -/
@[simp, grind =]
theorem heatForwardWeights_zero (dt : ℝ) (u_fn : ℝ → ℝ) (x₀ w₀ : ℝ) (xi : ℕ → ℝ) :
    heatForwardWeights dt u_fn x₀ w₀ xi 0 = w₀ := by rfl

/-- Recursive step of `heatForwardWeights`. -/
@[simp, grind =]
theorem heatForwardWeights_succ (dt : ℝ) (u_fn : ℝ → ℝ) (x₀ w₀ : ℝ) (xi : ℕ → ℝ) (τ : ℕ) :
    heatForwardWeights dt u_fn x₀ w₀ xi (τ + 1) =
      weightUpdate dt u_fn (heatForwardPositions dt x₀ xi (τ + 1))
        (heatForwardWeights dt u_fn x₀ w₀ xi τ) := by rfl

/-- Discrete-time Feynman–Kac exponential-sum formula
$W_\tau = W_0 \exp\!\left(-\Delta t \sum_{k=0}^{\tau-1} u(X_{k+1})\right)$. -/
theorem heatForwardWeights_eq_exp_sum (dt : ℝ) (u_fn : ℝ → ℝ) (x₀ w₀ : ℝ) (xi : ℕ → ℝ) (τ : ℕ) :
    heatForwardWeights dt u_fn x₀ w₀ xi τ =
      w₀ * Real.exp (-dt * ∑ k : Fin τ, u_fn (heatForwardPositions dt x₀ xi (k.1 + 1))) := by
  induction τ with
  | zero => simp
  | succ τ ih =>
      rw [heatForwardWeights_succ, weightUpdate_apply, ih, mul_assoc, ← Real.exp_add,
        Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; congr 2; ring

/-- One-step coupling of `heatForwardPositions` and `heatForwardWeights` via
`heatParticleStep`. -/
theorem heatForwardState_succ (dt : ℝ) (u_fn : ℝ → ℝ) (x₀ w₀ : ℝ) (xi : ℕ → ℝ) (τ : ℕ) :
    (heatForwardPositions dt x₀ xi (τ + 1), heatForwardWeights dt u_fn x₀ w₀ xi (τ + 1)) =
      heatParticleStep dt u_fn (xi τ)
        (heatForwardPositions dt x₀ xi τ, heatForwardWeights dt u_fn x₀ w₀ xi τ) := by
  simp [heatParticleStep_apply]

/-- Iterated `T`-step trajectory bijection mapping initial state `(X₀, W₀)` to final state
`(X_T, W_T)` along increments `xi : Fin T → ℝ`. -/
noncomputable def heatMultiStepEquiv (dt : ℝ) (u_fn : ℝ → ℝ) :
    ∀ {T : ℕ}, (Fin T → ℝ) → (ℝ × ℝ) ≃ (ℝ × ℝ)
  | 0, _ => Equiv.refl (ℝ × ℝ)
  | T + 1, xi =>
      (heatMultiStepEquiv dt u_fn (fun k : Fin T ↦ xi k.castSucc)).trans
        (heatParticleStepEquiv dt u_fn (xi (Fin.last T)))

/-- Evaluation of `heatMultiStepEquiv` at `T = 0`. -/
@[simp, grind =]
theorem heatMultiStepEquiv_zero (dt : ℝ) (u_fn : ℝ → ℝ) (xi : Fin 0 → ℝ) (xw : ℝ × ℝ) :
    heatMultiStepEquiv dt u_fn xi xw = xw := by rfl

/-- Recursive decomposition of `heatMultiStepEquiv` at `T + 1`. -/
@[simp, grind =]
theorem heatMultiStepEquiv_succ (dt : ℝ) (u_fn : ℝ → ℝ) {T : ℕ} (xi : Fin (T + 1) → ℝ)
    (xw : ℝ × ℝ) :
    heatMultiStepEquiv dt u_fn xi xw =
      heatParticleStepEquiv dt u_fn (xi (Fin.last T))
        (heatMultiStepEquiv dt u_fn (fun k : Fin T ↦ xi k.castSucc) xw) := by rfl

/-- Agreement between `heatMultiStepEquiv` and the forward recursive trajectory at step `T`. -/
theorem heatMultiStepEquiv_eq_forwardState (dt : ℝ) (u_fn : ℝ → ℝ) (x₀ w₀ : ℝ) (xi : ℕ → ℝ) :
    ∀ T : ℕ, heatMultiStepEquiv dt u_fn (fun k : Fin T ↦ xi k.1) (x₀, w₀) =
      (heatForwardPositions dt x₀ xi T, heatForwardWeights dt u_fn x₀ w₀ xi T)
  | 0 => by rfl
  | T + 1 => by
      have ih := heatMultiStepEquiv_eq_forwardState dt u_fn x₀ w₀ xi T
      rw [heatMultiStepEquiv_succ, Fin.val_last]
      simp_rw [Fin.val_castSucc]
      rw [ih, heatParticleStepEquiv_apply, ← heatForwardState_succ]

/-- Pushing forward the standard normal measure `gaussianReal 0 1` by `diffusionStep dt x`
for `0 ≤ dt` yields `gaussianReal x ⟨2 * dt, by linarith⟩`. -/
theorem map_diffusionStep_gaussianReal {dt : ℝ} (hdt : 0 ≤ dt) (x : ℝ) :
    (gaussianReal 0 1).map (diffusionStep dt x) = gaussianReal x ⟨2 * dt, by linarith⟩ := by
  have hcomp : diffusionStep dt x = (fun z ↦ x + z) ∘ (fun xi ↦ Real.sqrt (2 * dt) * xi) :=
    funext fun xi ↦ by simp [diffusionStep_apply]
  rw [hcomp, ← Measure.map_map (measurable_const_add x)
    (measurable_const_mul (Real.sqrt (2 * dt))),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · simp
  · ext; simp only [NNReal.coe_mk, mul_one]; exact Real.sq_sqrt (by linarith)

/-- Law of a single diffusion step `diffusionStep dt x` under `gaussianReal 0 1` (`0 ≤ dt`). -/
theorem hasLaw_diffusionStep_gaussianReal {dt : ℝ} (hdt : 0 ≤ dt) (x : ℝ) :
    HasLaw (diffusionStep dt x) (gaussianReal x ⟨2 * dt, by linarith⟩) (gaussianReal 0 1) :=
  ⟨((measurable_const_add x).comp (measurable_const_mul (Real.sqrt (2 * dt)))).aemeasurable,
    map_diffusionStep_gaussianReal hdt x⟩

/-- If a random variable `xi` has standard normal law `gaussianReal 0 1`, then
`diffusionStep dt x (xi ω)` has Gaussian law `gaussianReal x ⟨2 * dt, by linarith⟩`. -/
theorem hasLaw_diffusionStep_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xi : Ω → ℝ} (hxi : HasLaw xi (gaussianReal 0 1) P) {dt : ℝ} (hdt : 0 ≤ dt) (x : ℝ) :
    HasLaw (fun ω ↦ diffusionStep dt x (xi ω)) (gaussianReal x ⟨2 * dt, by linarith⟩) P :=
  (hasLaw_diffusionStep_gaussianReal hdt x).comp hxi

/-- Non-degenerate periodic cooling witness on `[0, 10]` with positive cooling rate `u(x) = 1`:
the spatially and temporally non-constant positive profile
$\theta(x, t) = 2 e^{-t} + e^{-(1 + (\pi/5)^2) t} \cos(\pi x / 5)$ satisfies
`IsCoolingHeatPDESolution 10 theta (fun _ ↦ 1)`, exact energy dissipation, exponential decay
`heatContinuousEnergy 10 theta t ≤ exp (-2 * t) * heatContinuousEnergy 10 theta 0`, global
integrability on `Set.Ioi 0`, and agreement of `heatForwardWeights` with continuous decay. -/
theorem exists_heatControl_decay_witness :
    ∃ (theta : ℝ → ℝ → ℝ) (u : ℝ → ℝ),
      IsCoolingHeatPDESolution 10 theta u ∧
      (∀ x : ℝ, ∀ t ≥ 0, 0 < theta x t) ∧
      theta 0 0 ≠ theta 5 0 ∧
      theta 0 0 ≠ theta 0 1 ∧
      (∀ t₀ > 0, HasDerivAt (heatContinuousEnergy 10 theta)
        (-(∫ x in (0 : ℝ)..10, (deriv (fun y ↦ theta y t₀) x) ^ 2) -
          ∫ x in (0 : ℝ)..10, u x * (theta x t₀) ^ 2) t₀) ∧
      (∀ t ≥ 0, heatContinuousEnergy 10 theta t ≤
        Real.exp (-2 * (1 : ℝ) * t) * heatContinuousEnergy 10 theta 0) ∧
      IntegrableOn (heatContinuousEnergy 10 theta) (Set.Ioi 0) volume ∧
      (∀ dt x₀ w₀ (xi : ℕ → ℝ) (τ : ℕ),
        heatForwardWeights dt u x₀ w₀ xi τ = w₀ * Real.exp (-((τ : ℝ) * dt))) := by
  let lam : ℝ := 1 + (Real.pi / 5) ^ 2
  let theta : ℝ → ℝ → ℝ :=
    fun x t ↦ 2 * Real.exp (-t) + Real.exp (-lam * t) * Real.cos (Real.pi * x / 5)
  let u : ℝ → ℝ := fun _ ↦ 1
  have harg_x (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.pi * y / 5) (Real.pi / 5) x := by
    rw [show (fun y : ℝ ↦ Real.pi * y / 5) = fun y ↦ (Real.pi / 5) * y from funext fun y ↦ by ring]
    simpa using (hasDerivAt_id x).const_mul (Real.pi / 5)
  have hderiv_x (x t : ℝ) : HasDerivAt (fun y ↦ theta y t)
      (-(Real.pi / 5) * Real.exp (-lam * t) * Real.sin (Real.pi * x / 5)) x := by
    convert (((harg_x x).cos).const_mul (Real.exp (-lam * t))).const_add (2 * Real.exp (-t))
      using 1; ring
  have hderiv_x_fun (t : ℝ) : deriv (fun y ↦ theta y t) =
      fun x ↦ -(Real.pi / 5) * Real.exp (-lam * t) * Real.sin (Real.pi * x / 5) :=
    funext fun x ↦ (hderiv_x x t).deriv
  have hderiv_xx (x t : ℝ) : HasDerivAt (deriv (fun y ↦ theta y t))
      (-((Real.pi / 5) ^ 2) * Real.exp (-lam * t) * Real.cos (Real.pi * x / 5)) x := by
    rw [hderiv_x_fun t]
    convert ((harg_x x).sin).const_mul (-(Real.pi / 5) * Real.exp (-lam * t)) using 1; ring
  have hderiv_xx_fun (t : ℝ) : deriv (deriv (fun y ↦ theta y t)) =
      fun x ↦ -((Real.pi / 5) ^ 2) * Real.exp (-lam * t) * Real.cos (Real.pi * x / 5) :=
    funext fun x ↦ (hderiv_xx x t).deriv
  have hderiv_t (x t : ℝ) : HasDerivAt (fun s ↦ theta x s)
      (-2 * Real.exp (-t) - lam * Real.exp (-lam * t) * Real.cos (Real.pi * x / 5)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    convert (((hasDerivAt_id t).neg.exp.const_mul (2 : ℝ)).add
      (hlin.exp.mul_const (Real.cos (Real.pi * x / 5)))) using 1
    · ext s; dsimp only [theta, Pi.add_apply, Pi.neg_apply, id_eq]
    · dsimp only [Pi.neg_apply, id_eq]; ring
  have hsol : IsCoolingHeatPDESolution 10 theta u := by
    rw [isCoolingHeatPDESolution_iff]
    refine ⟨fun t _ x _ ↦ ⟨?_, ?_, ?_⟩, fun t _ ↦ ⟨?_, ?_⟩⟩
    · convert hderiv_t x t using 1; rw [hderiv_xx_fun t]; dsimp only [theta, u, lam]; ring
    · rw [hderiv_x_fun t]; exact hderiv_x x t
    · rw [hderiv_xx_fun t]; exact hderiv_xx x t
    · dsimp only [theta]; rw [show Real.pi * (0 : ℝ) / 5 = 0 by ring,
        show Real.pi * (10 : ℝ) / 5 = 2 * Real.pi by ring, Real.cos_zero, Real.cos_two_pi]
    · rw [hderiv_x_fun t]; dsimp only; rw [show Real.pi * (0 : ℝ) / 5 = 0 by ring,
        show Real.pi * (10 : ℝ) / 5 = 2 * Real.pi by ring, Real.sin_zero, Real.sin_two_pi]
  have hcont_theta : Continuous (fun p : ℝ × ℝ ↦ theta p.2 p.1) :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_fst.neg)).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).div_const 5)))
  have hcont_dt : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ theta p.2 s) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ theta p.2 s) p.1) = fun p : ℝ × ℝ ↦
        -2 * Real.exp (-p.1) - lam * Real.exp (-lam * p.1) * Real.cos (Real.pi * p.2 / 5) from
      funext fun p ↦ (hderiv_t p.2 p.1).deriv]
    exact (continuous_const.mul (Real.continuous_exp.comp continuous_fst.neg)).sub
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
        (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).div_const 5)))
  have hint_xx (t : ℝ) : IntervalIntegrable (deriv (deriv (fun y ↦ theta y t))) volume 0 10 := by
    rw [hderiv_xx_fun t]
    exact (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const 5))).intervalIntegrable 0 10
  refine ⟨theta, u, hsol, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t ht; dsimp only [theta]
    have h1 : 1 ≤ lam := by dsimp only [lam]; linarith [sq_nonneg (Real.pi / 5)]
    have hexp_le : Real.exp (-lam * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
    have hmul : -Real.exp (-lam * t) ≤ Real.exp (-lam * t) * Real.cos (Real.pi * x / 5) := by
      nlinarith [Real.exp_pos (-lam * t), Real.neg_one_le_cos (Real.pi * x / 5)]
    linarith [Real.exp_pos (-t)]
  · dsimp only [theta]; rw [show Real.pi * (5 : ℝ) / 5 = Real.pi by ring]; simp; norm_num
  · dsimp only [theta]; have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, Real.cos_zero, mul_one]
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num),
      Real.exp_lt_one_iff.mpr (show -lam < 0 by linarith)]
  · exact fun t₀ ht₀ ↦ hasDerivAt_heatContinuousEnergy (by norm_num) hsol ht₀ (Ioi_mem_nhds ht₀)
      Set.Ioi_subset_Ici_self hcont_theta.continuousOn hcont_dt.continuousOn (hint_xx t₀)
      intervalIntegrable_const
  · exact fun t ht ↦ heatContinuousEnergy_le_exp (u_min := (1 : ℝ)) (by norm_num) hsol
      (fun _ _ ↦ le_rfl) hcont_theta.continuousOn hcont_dt.continuousOn (fun s _ ↦ hint_xx s)
      intervalIntegrable_const ht
  · exact integrableOn_heatContinuousEnergy (by norm_num) one_pos hsol (fun _ _ ↦ le_rfl)
      hcont_theta.continuousOn hcont_dt.continuousOn (fun s _ ↦ hint_xx s) intervalIntegrable_const
  · intro dt x₀ w₀ xi τ; rw [heatForwardWeights_eq_exp_sum]
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    congr 2; ring

end Papers.arxiv_2302_02778
