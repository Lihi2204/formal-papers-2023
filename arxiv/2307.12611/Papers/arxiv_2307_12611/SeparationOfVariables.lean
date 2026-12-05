module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rodrigo López Pouso,
"Fourier series for nonperiodic functions",
arXiv:2307.12611 (v1), https://arxiv.org/abs/2307.12611.
Original paper copyright (c) 2023 Rodrigo López Pouso, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, definitions, and proofs translated
and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Antiperiodic Heat Equation and Separation of Variables

Formalizes the antiperiodic heat initial-boundary value problem on `[-\pi, \pi] \times [0, \infty)`,
its homogenization reduction, uniqueness via the energy method, separation of variables, complete
eigenvalue and eigenmode classification for the antiperiodic Sturm--Liouville problem, basic
separated modes, and counterexamples witnessing two typographical discrepancies in Section 3 of
Rodrigo López Pouso, *Fourier series for nonperiodic functions* (`arXiv:2307.12611v1`).

## Main declarations

* `FourierSeries.rodDomain`, `FourierSeries.rodInterior`: closed rod domain
  `[-\pi, \pi] \times [0, \infty)` and open interior `(-\pi, \pi) \times (0, \infty)`.
* `FourierSeries.IsHeatAntiperiodicSolution`, `FourierSeries.IsHomogHeatAntiperiodicSolution`,
  `FourierSeries.IsLiteralHeatFluxAtZeroSolution`: inhomogeneous, homogeneous, and literal `t = 0`
  flux antiperiodic heat-equation IBVP predicates on genuine differential carriers.
* `FourierSeries.isHeatAntiperiodicSolution_add_one_iff`: homogenization equivalence `u = v + 1`.
* `FourierSeries.IsHeatAntiperiodicSolution.contDiffOn_initial`,
  `FourierSeries.IsHeatAntiperiodicSolution.initial_sum`,
  `FourierSeries.IsHeatAntiperiodicSolution.initial_derivWithin_sum`: initial-data compatibility.
* `FourierSeries.IsHomogHeatAntiperiodicSolution.eq_zero`,
  `FourierSeries.IsHeatAntiperiodicSolution.unique`: energy-method uniqueness for `0 < k`.
* `FourierSeries.truncatedHeatKernel`, `FourierSeries.literalFluxCounterexample`,
  `FourierSeries.exists_ne_isLiteralHeatFluxAtZeroSolution`: heat-kernel counterexample refuting
  uniqueness when endpoint flux balance is imposed only at `t = 0`.
* `FourierSeries.IsSpatialEigenmode`, `FourierSeries.spatialCosMode`,
  `FourierSeries.spatialSinMode`, `FourierSeries.temporalMode`: antiperiodic spatial eigenmode
  predicate and separated modes `X_n`, `\tilde{X}_n`, `T_n`.
* `FourierSeries.IsSpatialEigenmode.eq_zero_of_nonneg`,
  `FourierSeries.contDiffOn_and_second_deriv_eq_iff`,
  `FourierSeries.exists_nontrivial_isSpatialEigenmode_iff`,
  `FourierSeries.isSpatialEigenmode_neg_sq_iff`: ODE general solution and eigenvalue classification.
* `FourierSeries.separation_of_variables_ode`, `FourierSeries.literal_temporal_ode_fails_heat_eq`,
  `FourierSeries.isHomogHeatAntiperiodicSolution_temporalMode_mul_spatialCosMode`,
  `FourierSeries.isHomogHeatAntiperiodicSolution_temporalMode_mul_spatialSinMode`: separation ODE
  deduction, diffusivity-factor discrepancy witness, and basic separated solutions.

## Source correspondence

In `Fourier_antiperiodic-arxiv.tex` (Section 3, lines 351--419):
* `\label{edp}`, `\label{b2}` (Equations 3.1--3.4):
  `FourierSeries.IsHeatAntiperiodicSolution`, `FourierSeries.IsHeatAntiperiodicSolution.unique`.
* `\label{solu}`, `\label{b22}` (Equations 3.5--3.9):
  `FourierSeries.IsHomogHeatAntiperiodicSolution`,
  `FourierSeries.isHeatAntiperiodicSolution_add_one_iff`.
* `\label{x}`, `\label{solgral}` (Equations 3.10--3.12):
  `FourierSeries.IsSpatialEigenmode`, `FourierSeries.exists_nontrivial_isSpatialEigenmode_iff`,
  `FourierSeries.spatialCosMode`, `FourierSeries.spatialSinMode`, `FourierSeries.temporalMode`,
  `FourierSeries.separation_of_variables_ode`.

## Formalization Notes

* Equations (3.4) (`\label{b2}`, line 363) and (3.9) (`\label{b22}`, line 390) write
  `u_x(-\pi, 0) + u_x(\pi, 0) = 0, t \ge 0` (and `v_x(-\pi, 0) + v_x(\pi, 0) = 0, t \ge 0`),
  evaluating the spatial derivative at `0` rather than `t`; uniqueness fails under flux imposed
  only at `t = 0` (`FourierSeries.exists_ne_isLiteralHeatFluxAtZeroSolution`), whereas imposing it
  for all `t \ge 0` restores uniqueness (`FourierSeries.IsHeatAntiperiodicSolution.unique`).
* Equation (3.11) (`\label{t}`, line 402) writes `T'(t) = \lambda T(t)` rather than
  `T'(t) = k \lambda T(t)` before restoring `k` in `T_n(t) = e^{-(n + 1/2)^2 k t}` on line 418
  (`FourierSeries.literal_temporal_ode_fails_heat_eq`).
-/

@[expose] public section

noncomputable section

open scoped Real Topology intervalIntegral
open Filter MeasureTheory Set

namespace Papers.arxiv_2307_12611.FourierSeries

/-! ### 1. Domains, Boundary Derivatives, and Heat IBVP Predicates -/

/-- Closed space-time domain `[-\pi, \pi] \times [0, \infty)` of the thin rod. -/
def rodDomain : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Ici 0
lemma rodDomain_def : rodDomain = Set.Icc (-Real.pi) Real.pi ×ˢ Set.Ici 0 := rfl
@[simp, grind =] lemma mem_rodDomain {p : ℝ × ℝ} :
    p ∈ rodDomain ↔ p.1 ∈ Set.Icc (-Real.pi) Real.pi ∧ 0 ≤ p.2 := Iff.rfl

/-- Open space-time interior `(-\pi, \pi) \times (0, \infty)` of the thin rod. -/
def rodInterior : Set (ℝ × ℝ) := Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi 0
lemma rodInterior_def : rodInterior = Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi 0 := rfl
@[simp, grind =] lemma mem_rodInterior {p : ℝ × ℝ} :
    p ∈ rodInterior ↔ p.1 ∈ Set.Ioo (-Real.pi) Real.pi ∧ 0 < p.2 := Iff.rfl
/-- The open space-time interior is contained in the closed space-time domain. -/
lemma rodInterior_subset_rodDomain : rodInterior ⊆ rodDomain :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioi_subset_Ici_self

private lemma isOpen_rodInterior : IsOpen rodInterior := isOpen_Ioo.prod isOpen_Ioi
private lemma neg_pi_lt_pi : -Real.pi < Real.pi := neg_lt_self Real.pi_pos
private lemma uniqueDiffOn_rodIcc : UniqueDiffOn ℝ (Set.Icc (-Real.pi) Real.pi) :=
  uniqueDiffOn_Icc neg_pi_lt_pi
private lemma uniqueDiffOn_rodDomain : UniqueDiffOn ℝ rodDomain :=
  uniqueDiffOn_rodIcc.prod (uniqueDiffOn_Ici 0)
private lemma neg_pi_mem_rodIcc : -Real.pi ∈ Set.Icc (-Real.pi) Real.pi := ⟨le_rfl, neg_pi_lt_pi.le⟩
private lemma pi_mem_rodIcc : Real.pi ∈ Set.Icc (-Real.pi) Real.pi := ⟨neg_pi_lt_pi.le, le_rfl⟩

/-- On `[-\pi, \pi]`, `derivWithin` agrees with `deriv` whenever `g` is differentiable at `x`. -/
lemma derivWithin_Icc_neg_pi_pi_eq_deriv {g : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hg : DifferentiableAt ℝ g x) :
    derivWithin g (Set.Icc (-Real.pi) Real.pi) x = deriv g x :=
  hg.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_rodIcc x hx)

/-- On `[-\pi, \pi]`, the intrinsic spatial derivative of `u(\cdot, t)` agrees with `deriv`
whenever `x \mapsto u x t` is differentiable at `x`. -/
lemma derivWithin_spatial_eq_deriv {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    derivWithin (fun y ↦ u y t) (Set.Icc (-Real.pi) Real.pi) x = deriv (fun y ↦ u y t) x :=
  derivWithin_Icc_neg_pi_pi_eq_deriv hx hu

/-- Classical solution predicate for the inhomogeneous antiperiodic heat problem on
`[-\pi, \pi] \times [0, \infty)` with diffusivity `k` and initial data `f`. -/
structure IsHeatAntiperiodicSolution (k : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- Joint `C^1` regularity up to `[-\pi, \pi] \times [0, \infty)`. -/
  contDiffOn_domain : ContDiffOn ℝ 1 (Function.uncurry u) rodDomain
  /-- Joint `C^2` regularity on `(-\pi, \pi) \times (0, \infty)`. -/
  contDiffOn_interior : ContDiffOn ℝ 2 (Function.uncurry u) rodInterior
  /-- Heat equation `u_t - k u_{xx} = 0` on `(-\pi, \pi) \times (0, \infty)`. -/
  heat_eq : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, ∀ t > 0,
    deriv (fun s ↦ u x s) t - k * deriv (deriv (fun y ↦ u y t)) x = 0
  /-- Initial temperature profile `u(x, 0) = f(x)` on `[-\pi, \pi]`. -/
  init_eq : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, u x 0 = f x
  /-- Inhomogeneous endpoint temperature sum `u(-\pi, t) + u(\pi, t) = 2` for all `t \ge 0`. -/
  boundary_sum : ∀ t ≥ 0, u (-Real.pi) t + u Real.pi t = 2
  /-- Antiperiodic endpoint heat-flux balance `u_x(-\pi, t) + u_x(\pi, t) = 0` for all `t \ge 0`. -/
  flux_sum : ∀ t ≥ 0,
    derivWithin (fun x ↦ u x t) (Set.Icc (-Real.pi) Real.pi) (-Real.pi) +
      derivWithin (fun x ↦ u x t) (Set.Icc (-Real.pi) Real.pi) Real.pi = 0

@[simp, grind =]
theorem isHeatAntiperiodicSolution_iff {k : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsHeatAntiperiodicSolution k f u ↔
      ContDiffOn ℝ 1 (Function.uncurry u) rodDomain ∧
      ContDiffOn ℝ 2 (Function.uncurry u) rodInterior ∧
      (∀ x ∈ Set.Ioo (-Real.pi) Real.pi, ∀ t > 0,
        deriv (fun s ↦ u x s) t - k * deriv (deriv (fun y ↦ u y t)) x = 0) ∧
      (∀ x ∈ Set.Icc (-Real.pi) Real.pi, u x 0 = f x) ∧
      (∀ t ≥ 0, u (-Real.pi) t + u Real.pi t = 2) ∧
      ∀ t ≥ 0, derivWithin (fun x ↦ u x t) (Set.Icc (-Real.pi) Real.pi) (-Real.pi) +
        derivWithin (fun x ↦ u x t) (Set.Icc (-Real.pi) Real.pi) Real.pi = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Solution predicate corresponding to the literal printed flux condition
`u_x(-\pi, 0) + u_x(\pi, 0) = 0` (imposed only at `t = 0`). -/
structure IsLiteralHeatFluxAtZeroSolution (k : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- Joint `C^1` regularity on `[-\pi, \pi] \times [0, \infty)`. -/
  contDiffOn_domain : ContDiffOn ℝ 1 (Function.uncurry u) rodDomain
  /-- Joint `C^2` regularity on `(-\pi, \pi) \times (0, \infty)`. -/
  contDiffOn_interior : ContDiffOn ℝ 2 (Function.uncurry u) rodInterior
  /-- Heat equation `u_t - k u_{xx} = 0` on `(-\pi, \pi) \times (0, \infty)`. -/
  heat_eq : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, ∀ t > 0,
    deriv (fun s ↦ u x s) t - k * deriv (deriv (fun y ↦ u y t)) x = 0
  /-- Initial temperature profile `u(x, 0) = f(x)` on `[-\pi, \pi]`. -/
  init_eq : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, u x 0 = f x
  /-- Inhomogeneous endpoint temperature sum `u(-\pi, t) + u(\pi, t) = 2` for all `t \ge 0`. -/
  boundary_sum : ∀ t ≥ 0, u (-Real.pi) t + u Real.pi t = 2
  /-- Endpoint spatial-derivative balance imposed only at `t = 0`. -/
  flux_at_zero : derivWithin (fun x ↦ u x 0) (Set.Icc (-Real.pi) Real.pi) (-Real.pi) +
    derivWithin (fun x ↦ u x 0) (Set.Icc (-Real.pi) Real.pi) Real.pi = 0

@[simp, grind =]
theorem isLiteralHeatFluxAtZeroSolution_iff {k : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsLiteralHeatFluxAtZeroSolution k f u ↔
      ContDiffOn ℝ 1 (Function.uncurry u) rodDomain ∧
      ContDiffOn ℝ 2 (Function.uncurry u) rodInterior ∧
      (∀ x ∈ Set.Ioo (-Real.pi) Real.pi, ∀ t > 0,
        deriv (fun s ↦ u x s) t - k * deriv (deriv (fun y ↦ u y t)) x = 0) ∧
      (∀ x ∈ Set.Icc (-Real.pi) Real.pi, u x 0 = f x) ∧
      (∀ t ≥ 0, u (-Real.pi) t + u Real.pi t = 2) ∧
      derivWithin (fun x ↦ u x 0) (Set.Icc (-Real.pi) Real.pi) (-Real.pi) +
        derivWithin (fun x ↦ u x 0) (Set.Icc (-Real.pi) Real.pi) Real.pi = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Every solution of the repaired antiperiodic heat IBVP also satisfies the literal `t = 0` flux
problem. -/
theorem IsHeatAntiperiodicSolution.isLiteralHeatFluxAtZeroSolution
    {k : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsHeatAntiperiodicSolution k f u) :
    IsLiteralHeatFluxAtZeroSolution k f u := ⟨hu.1, hu.2, hu.3, hu.4, hu.5, hu.6 0 le_rfl⟩

/-- Classical solution predicate for the homogeneous antiperiodic heat problem on
`[-\pi, \pi] \times [0, \infty)` with diffusivity `k` and initial data `g`. -/
structure IsHomogHeatAntiperiodicSolution (k : ℝ) (g : ℝ → ℝ) (v : ℝ → ℝ → ℝ) : Prop where
  /-- Joint `C^1` regularity up to `[-\pi, \pi] \times [0, \infty)`. -/
  contDiffOn_domain : ContDiffOn ℝ 1 (Function.uncurry v) rodDomain
  /-- Joint `C^2` regularity on `(-\pi, \pi) \times (0, \infty)`. -/
  contDiffOn_interior : ContDiffOn ℝ 2 (Function.uncurry v) rodInterior
  /-- Heat equation `v_t - k v_{xx} = 0` on `(-\pi, \pi) \times (0, \infty)`. -/
  heat_eq : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, ∀ t > 0,
    deriv (fun s ↦ v x s) t - k * deriv (deriv (fun y ↦ v y t)) x = 0
  /-- Initial condition `v(x, 0) = g(x)` on `[-\pi, \pi]`. -/
  init_eq : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, v x 0 = g x
  /-- Homogeneous antiperiodic endpoint condition `v(-\pi, t) + v(\pi, t) = 0` for `t \ge 0`. -/
  boundary_sum : ∀ t ≥ 0, v (-Real.pi) t + v Real.pi t = 0
  /-- Antiperiodic endpoint flux condition `v_x(-\pi, t) + v_x(\pi, t) = 0` for `t \ge 0`. -/
  flux_sum : ∀ t ≥ 0, derivWithin (fun x ↦ v x t) (Set.Icc (-Real.pi) Real.pi) (-Real.pi) +
    derivWithin (fun x ↦ v x t) (Set.Icc (-Real.pi) Real.pi) Real.pi = 0

@[simp, grind =]
theorem isHomogHeatAntiperiodicSolution_iff {k : ℝ} {g : ℝ → ℝ} {v : ℝ → ℝ → ℝ} :
    IsHomogHeatAntiperiodicSolution k g v ↔
      ContDiffOn ℝ 1 (Function.uncurry v) rodDomain ∧
      ContDiffOn ℝ 2 (Function.uncurry v) rodInterior ∧
      (∀ x ∈ Set.Ioo (-Real.pi) Real.pi, ∀ t > 0,
        deriv (fun s ↦ v x s) t - k * deriv (deriv (fun y ↦ v y t)) x = 0) ∧
      (∀ x ∈ Set.Icc (-Real.pi) Real.pi, v x 0 = g x) ∧
      (∀ t ≥ 0, v (-Real.pi) t + v Real.pi t = 0) ∧
      ∀ t ≥ 0, derivWithin (fun x ↦ v x t) (Set.Icc (-Real.pi) Real.pi) (-Real.pi) +
        derivWithin (fun x ↦ v x t) (Set.Icc (-Real.pi) Real.pi) Real.pi = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-! ### 2. Homogenization Equivalence and Compatibility Conditions -/

/-- Homogenization shift equivalence: `u(x, t) = v(x, t) + 1` solves the inhomogeneous antiperiodic
heat IBVP with initial data `f` iff `v` solves the homogeneous IBVP with initial data `f - 1`. -/
theorem isHeatAntiperiodicSolution_add_one_iff {k : ℝ} {f : ℝ → ℝ} {v : ℝ → ℝ → ℝ} :
    IsHeatAntiperiodicSolution k f (fun x t ↦ v x t + 1) ↔
      IsHomogHeatAntiperiodicSolution k (fun x ↦ f x - 1) v := by
  have hunc : Function.uncurry (fun x t ↦ v x t + (1 : ℝ)) = fun p ↦ Function.uncurry v p + 1 := rfl
  refine ⟨fun hu ↦ ⟨by
      simpa [hunc] using hu.contDiffOn_domain.sub (contDiffOn_const (c := (1 : ℝ))),
    by simpa [hunc] using hu.contDiffOn_interior.sub (contDiffOn_const (c := (1 : ℝ))),
    fun x hx t ht ↦ by simpa [deriv_add_const, deriv_add_const'] using hu.heat_eq x hx t ht,
    fun x hx ↦ by linarith [hu.init_eq x hx], fun t ht ↦ by linarith [hu.boundary_sum t ht],
    fun t ht ↦ by simpa [derivWithin_add_const] using hu.flux_sum t ht⟩,
    fun hv ↦ ⟨by rw [hunc]; exact hv.contDiffOn_domain.add contDiffOn_const,
    by rw [hunc]; exact hv.contDiffOn_interior.add contDiffOn_const,
    fun x hx t ht ↦ by simpa [deriv_add_const, deriv_add_const'] using hv.heat_eq x hx t ht,
    fun x hx ↦ by linarith [hv.init_eq x hx], fun t ht ↦ by linarith [hv.boundary_sum t ht],
    fun t ht ↦ by simpa [derivWithin_add_const] using hv.flux_sum t ht⟩⟩

/-- Dual homogenization equivalence for `v(x, t) = u(x, t) - 1`. -/
theorem isHomogHeatAntiperiodicSolution_sub_one_iff {k : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsHomogHeatAntiperiodicSolution k (fun x ↦ f x - 1) (fun x t ↦ u x t - 1) ↔
      IsHeatAntiperiodicSolution k f u := by
  rw [← isHeatAntiperiodicSolution_add_one_iff]; simp

private lemma contDiffOn_spatial_slice {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) rodDomain) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffOn ℝ 1 (fun x ↦ u x t) (Set.Icc (-Real.pi) Real.pi) :=
  hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ hx ↦ ⟨hx, ht⟩ : MapsTo (fun x : ℝ ↦ (x, t)) (Set.Icc (-Real.pi) Real.pi) rodDomain)

/-- Any classical solution of the inhomogeneous antiperiodic heat IBVP forces `f` to be `C^1`. -/
theorem IsHeatAntiperiodicSolution.contDiffOn_initial {k : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsHeatAntiperiodicSolution k f u) : ContDiffOn ℝ 1 f (Set.Icc (-Real.pi) Real.pi) :=
  (contDiffOn_spatial_slice hu.contDiffOn_domain le_rfl).congr fun x hx ↦ (hu.init_eq x hx).symm

/-- Any classical solution of the inhomogeneous IBVP forces `f(-\pi) + f(\pi) = 2`. -/
theorem IsHeatAntiperiodicSolution.initial_sum {k : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsHeatAntiperiodicSolution k f u) : f (-Real.pi) + f Real.pi = 2 := by
  rw [← hu.init_eq (-Real.pi) neg_pi_mem_rodIcc, ← hu.init_eq Real.pi pi_mem_rodIcc]
  exact hu.boundary_sum 0 le_rfl

/-- Any classical solution of the inhomogeneous IBVP forces `f'(-\pi) + f'(\pi) = 0`. -/
theorem IsHeatAntiperiodicSolution.initial_derivWithin_sum {k : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsHeatAntiperiodicSolution k f u) :
    derivWithin f (Set.Icc (-Real.pi) Real.pi) (-Real.pi) +
      derivWithin f (Set.Icc (-Real.pi) Real.pi) Real.pi = 0 := by
  have heq : EqOn f (fun x ↦ u x 0) (Set.Icc (-Real.pi) Real.pi) :=
    fun x hx ↦ (hu.init_eq x hx).symm
  rw [derivWithin_congr heq (heq neg_pi_mem_rodIcc), derivWithin_congr heq (heq pi_mem_rodIcc)]
  exact hu.flux_sum 0 le_rfl

/-- Compatibility conditions forced on `g` by the homogeneous antiperiodic heat IBVP. -/
theorem IsHomogHeatAntiperiodicSolution.initial_compatibility {k : ℝ} {g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsHomogHeatAntiperiodicSolution k g v) :
    ContDiffOn ℝ 1 g (Set.Icc (-Real.pi) Real.pi) ∧ g (-Real.pi) + g Real.pi = 0 ∧
      derivWithin g (Set.Icc (-Real.pi) Real.pi) (-Real.pi) +
        derivWithin g (Set.Icc (-Real.pi) Real.pi) Real.pi = 0 := by
  have heq : EqOn g (fun x ↦ v x 0) (Set.Icc (-Real.pi) Real.pi) :=
    fun x hx ↦ (hv.init_eq x hx).symm
  refine ⟨(contDiffOn_spatial_slice hv.contDiffOn_domain le_rfl).congr heq, ?_, ?_⟩
  · rw [← hv.init_eq (-Real.pi) neg_pi_mem_rodIcc, ← hv.init_eq Real.pi pi_mem_rodIcc]
    exact hv.boundary_sum 0 le_rfl
  · rw [derivWithin_congr heq (heq neg_pi_mem_rodIcc), derivWithin_congr heq (heq pi_mem_rodIcc)]
    exact hv.flux_sum 0 le_rfl

/-! ### 3. Energy-Method Uniqueness Theorem -/

private lemma eq_zero_of_continuousOn_of_nonneg_of_integral_le_zero {a b : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn g (Set.Icc a b))
    (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ g x) (hint : ∫ x in a..b, g x ≤ 0) :
    ∀ x ∈ Set.Icc a b, g x = 0 := fun x hx ↦ by
  by_contra hne
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    continuousOn_const hcont (fun y hy ↦ hnonneg y (Set.Ioc_subset_Icc_self hy))
    ⟨x, hx, lt_of_le_of_ne (hnonneg x hx) (Ne.symm hne)⟩
  simp only [intervalIntegral.integral_zero] at hlt; linarith

private lemma contDiffOn_spatial_oo {v : ℝ → ℝ → ℝ}
    (hv2 : ContDiffOn ℝ 2 (Function.uncurry v) rodInterior) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 2 (fun y ↦ v y t) (Set.Ioo (-Real.pi) Real.pi) :=
  hv2.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ hx ↦ ⟨hx, Set.mem_Ioi.mpr ht⟩ :
      MapsTo (fun y : ℝ ↦ (y, t)) (Set.Ioo (-Real.pi) Real.pi) rodInterior)

private lemma contDiffAt_temporal_interior {v : ℝ → ℝ → ℝ}
    (hv2 : ContDiffOn ℝ 2 (Function.uncurry v) rodInterior)
    {x t : ℝ} (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) (ht : 0 < t) :
    ContDiffAt ℝ 2 (fun s ↦ v x s) t :=
  (hv2.contDiffAt (isOpen_rodInterior.mem_nhds ⟨hx, Set.mem_Ioi.mpr ht⟩)).comp t
    (contDiffAt_const.prodMk contDiffAt_id)

/-- Subtracting two inhomogeneous antiperiodic heat solutions produces a homogeneous antiperiodic
heat solution for the difference of their initial profiles. -/
theorem IsHeatAntiperiodicSolution.sub {k : ℝ} {f₁ f₂ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsHeatAntiperiodicSolution k f₁ u₁) (hu₂ : IsHeatAntiperiodicSolution k f₂ u₂) :
    IsHomogHeatAntiperiodicSolution k (fun x ↦ f₁ x - f₂ x) (fun x t ↦ u₁ x t - u₂ x t) := by
  have hunc : Function.uncurry (fun x t ↦ u₁ x t - u₂ x t) =
      Function.uncurry u₁ - Function.uncurry u₂ := rfl
  refine ⟨by rw [hunc]; exact hu₁.contDiffOn_domain.sub hu₂.contDiffOn_domain,
    by rw [hunc]; exact hu₁.contDiffOn_interior.sub hu₂.contDiffOn_interior, ?_,
    fun x hx ↦ by rw [hu₁.init_eq x hx, hu₂.init_eq x hx],
    fun t ht ↦ by linarith [hu₁.boundary_sum t ht, hu₂.boundary_sum t ht], ?_⟩
  · intro x hx t ht
    have hdt₁ := (contDiffAt_temporal_interior hu₁.contDiffOn_interior hx ht).differentiableAt
      two_ne_zero
    have hdt₂ := (contDiffAt_temporal_interior hu₂.contDiffOn_interior hx ht).differentiableAt
      two_ne_zero
    have hs₁ := contDiffOn_spatial_oo hu₁.contDiffOn_interior ht
    have hs₂ := contDiffOn_spatial_oo hu₂.contDiffOn_interior ht
    have hd1 : deriv (fun y ↦ u₁ y t - u₂ y t) =ᶠ[𝓝 x]
        fun y ↦ deriv (fun z ↦ u₁ z t) y - deriv (fun z ↦ u₂ z t) y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact deriv_fun_sub ((hs₁.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt two_ne_zero)
        ((hs₂.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt two_ne_zero)
    have hdd₁ := ((hs₁.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl).contDiffAt
      (isOpen_Ioo.mem_nhds hx)).differentiableAt one_ne_zero
    have hdd₂ := ((hs₂.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl).contDiffAt
      (isOpen_Ioo.mem_nhds hx)).differentiableAt one_ne_zero
    rw [deriv_fun_sub hdt₁ hdt₂, hd1.deriv_eq, deriv_fun_sub hdd₁ hdd₂]
    linarith [hu₁.heat_eq x hx t ht, hu₂.heat_eq x hx t ht]
  · intro t ht
    have hc₁ := (contDiffOn_spatial_slice hu₁.contDiffOn_domain ht).differentiableOn one_ne_zero
    have hc₂ := (contDiffOn_spatial_slice hu₂.contDiffOn_domain ht).differentiableOn one_ne_zero
    rw [derivWithin_fun_sub (hc₁ _ neg_pi_mem_rodIcc) (hc₂ _ neg_pi_mem_rodIcc),
      derivWithin_fun_sub (hc₁ _ pi_mem_rodIcc) (hc₂ _ pi_mem_rodIcc)]
    linarith [hu₁.flux_sum t ht, hu₂.flux_sum t ht]

private lemma derivWithin_spatial_eq_fderivWithin {v : ℝ → ℝ → ℝ}
    (hv1 : ContDiffOn ℝ 1 (Function.uncurry v) rodDomain)
    {x t : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (ht : 0 ≤ t) :
    derivWithin (fun y ↦ v y t) (Set.Icc (-Real.pi) Real.pi) x =
      fderivWithin ℝ (Function.uncurry v) rodDomain (x, t) (1, 0) := by
  have hdiff := (hv1.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
  have hemb : HasDerivWithinAt (fun y : ℝ ↦ (y, t)) (1, 0) (Set.Icc (-Real.pi) Real.pi) x :=
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ ↦ (y, t)) (Set.Icc (-Real.pi) Real.pi) rodDomain :=
    fun _ hy ↦ ⟨hy, ht⟩
  exact (hdiff.comp_hasDerivWithinAt x hemb hmaps).derivWithin (uniqueDiffOn_rodIcc x hx)

private lemma continuousOn_derivWithin_spatial {v : ℝ → ℝ → ℝ}
    (hv1 : ContDiffOn ℝ 1 (Function.uncurry v) rodDomain) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ v y p.2) (Set.Icc (-Real.pi) Real.pi) p.1)
      rodDomain := by
  have hf := hv1.continuousOn_fderivWithin uniqueDiffOn_rodDomain le_rfl
  exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn hf).congr
    fun p hp ↦ derivWithin_spatial_eq_fderivWithin hv1 hp.1 hp.2

private lemma integral_split_three {g : ℝ → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    (hg : ContinuousOn g (Set.Icc (-Real.pi) Real.pi)) :
    (∫ x in (-Real.pi)..Real.pi, g x) =
      (∫ x in (-Real.pi)..(-Real.pi + δ), g x) +
        (∫ x in (-Real.pi + δ)..(Real.pi - δ), g x) +
        (∫ x in (Real.pi - δ)..Real.pi, g x) := by
  have hi : IntervalIntegrable g volume (-Real.pi) Real.pi :=
    hg.intervalIntegrable_of_Icc neg_pi_lt_pi.le
  have hsub : ∀ p q : ℝ, p ≤ q → -Real.pi ≤ p → q ≤ Real.pi →
      IntervalIntegrable g volume p q := by
    intro p q hpq hp hq; refine hi.mono_set ?_
    rw [Set.uIcc_of_le hpq, Set.uIcc_of_le neg_pi_lt_pi.le]
    exact fun x hx ↦ ⟨hp.trans hx.1, hx.2.trans hq⟩
  rw [intervalIntegral.integral_add_adjacent_intervals
      (hsub (-Real.pi) (-Real.pi + δ) (by linarith) le_rfl (by linarith))
      (hsub (-Real.pi + δ) (Real.pi - δ) (by linarith) (by linarith) (by linarith)),
    intervalIntegral.integral_add_adjacent_intervals
      (hsub (-Real.pi) (Real.pi - δ) (by linarith) le_rfl (by linarith))
      (hsub (Real.pi - δ) Real.pi (by linarith) (by linarith) le_rfl)]

private lemma truncated_energy_sub_le {k : ℝ} {g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hk : 0 < k) (hv : IsHomogHeatAntiperiodicSolution k g v)
    {δ t₁ t₂ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    (∫ x in (-Real.pi + δ)..(Real.pi - δ), (v x t₂) ^ 2) -
        (∫ x in (-Real.pi + δ)..(Real.pi - δ), (v x t₁) ^ 2) ≤
      2 * k * ∫ t in t₁..t₂,
        (v (Real.pi - δ) t *
            derivWithin (fun y ↦ v y t) (Set.Icc (-Real.pi) Real.pi) (Real.pi - δ) -
          v (-Real.pi + δ) t *
            derivWithin (fun y ↦ v y t) (Set.Icc (-Real.pi) Real.pi) (-Real.pi + δ)) := by
  set a := -Real.pi + δ; set b := Real.pi - δ
  have hab : a < b := by linarith
  have hsubIcc : Set.Icc a b ⊆ Set.Ioo (-Real.pi) Real.pi :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have huIcc : uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  set E : ℝ → ℝ := fun t ↦ ∫ x in a..b, (v x t) ^ 2
  set B : ℝ → ℝ := fun t ↦
    v b t * derivWithin (fun y ↦ v y t) (Set.Icc (-Real.pi) Real.pi) b -
      v a t * derivWithin (fun y ↦ v y t) (Set.Icc (-Real.pi) Real.pi) a
  have hsq : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ (v x s) ^ 2)
      (Set.Ioi (0 : ℝ) ×ˢ uIcc a b) :=
    ((hv.contDiffOn_interior.of_le one_le_two).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun p hp ↦ ⟨hsubIcc (huIcc ▸ hp.2), hp.1⟩ :
        MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1)) (Set.Ioi (0 : ℝ) ×ˢ uIcc a b) rodInterior)).pow 2
  have hE_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt E (∫ x in a..b, 2 * v x t * deriv (fun s ↦ v x s) t) t := by
    intro t ht
    have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (Ioi_mem_nhds ht) hsq
    have h1 : ∀ x ∈ Set.Icc a b, HasDerivAt (fun s ↦ (v x s) ^ 2)
        (2 * v x t * deriv (fun s ↦ v x s) t) t := fun x hx ↦ by
      have hd := ((contDiffAt_temporal_interior hv.contDiffOn_interior (hsubIcc hx)
        ht).differentiableAt two_ne_zero).hasDerivAt
      convert hd.mul hd using 1; · ext s; exact sq (v x s)
      · ring
    have hfd_cont : ContinuousOn (fun x ↦ fderiv ℝ (fun s ↦ (v x s) ^ 2) t) (Set.Icc a b) := by
      have heq_clm : EqOn (fun x ↦ fderiv ℝ (fun s ↦ (v x s) ^ 2) t)
          (fun x ↦ (2 * v x t * deriv (fun s ↦ v x s) t) • ContinuousLinearMap.id ℝ ℝ)
          (Set.Icc a b) := fun x hx ↦
        ContinuousLinearMap.ext fun r ↦ by simp [(h1 x hx).hasFDerivAt.fderiv, mul_comm]
      refine ContinuousOn.congr ?_ heq_clm
      have hmaps_x : MapsTo (fun x : ℝ ↦ (x, t)) (Set.Icc a b) rodInterior :=
        fun x hx ↦ ⟨hsubIcc hx, Set.mem_Ioi.mp ht⟩
      have hv_x := hv.contDiffOn_interior.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn hmaps_x
      have hfd_int := (hv.contDiffOn_interior.fderiv_of_isOpen isOpen_rodInterior
        (m := 1) le_rfl).continuousOn
      have hvt_x : ContinuousOn (fun x ↦ deriv (fun s ↦ v x s) t) (Set.Icc a b) :=
        ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp_continuousOn
          (hfd_int.comp (continuous_id.prodMk continuous_const).continuousOn hmaps_x)).congr
          fun x hx ↦ (((hv.contDiffOn_interior.contDiffAt (isOpen_rodInterior.mem_nhds
            (hmaps_x hx))).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv
      exact ((continuousOn_const.mul hv_x).mul hvt_x).smul continuousOn_const
    have happly : (∫ x in a..b, fderiv ℝ (fun s ↦ (v x s) ^ 2) t) 1 =
        ∫ x in a..b, 2 * v x t * deriv (fun s ↦ v x s) t := by
      rw [ContinuousLinearMap.intervalIntegral_apply (μ := volume)
        (hfd_cont.intervalIntegrable_of_Icc hab.le) 1]
      exact intervalIntegral.integral_congr fun x hx ↦ by
        simp [(h1 x (huIcc ▸ hx)).hasFDerivAt.fderiv]
    simpa [happly] using hfd.hasDerivAt
  have hE_le : ∀ t ∈ Set.Icc t₁ t₂,
      (∫ x in a..b, 2 * v x t * deriv (fun s ↦ v x s) t) ≤ 2 * k * B t := by
    intro t ht; have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht.1
    have hs2 := contDiffOn_spatial_oo hv.contDiffOn_interior ht0
    have hs1 := hs2.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl
    set vx : ℝ → ℝ := deriv (fun y ↦ v y t); set vxx : ℝ → ℝ := deriv vx
    have hv_has : ∀ x ∈ uIcc a b, HasDerivAt (fun y ↦ v y t) (vx x) x := by
      rw [huIcc]; exact fun x hx ↦
        ((hs2.contDiffAt (isOpen_Ioo.mem_nhds (hsubIcc hx))).differentiableAt
          two_ne_zero).hasDerivAt
    have hvx_has : ∀ x ∈ uIcc a b, HasDerivAt vx (vxx x) x := by
      rw [huIcc]; exact fun x hx ↦
        ((hs1.contDiffAt (isOpen_Ioo.mem_nhds (hsubIcc hx))).differentiableAt
          one_ne_zero).hasDerivAt
    have hv_cont := hs2.continuousOn.mono hsubIcc
    have hvx_cont := hs1.continuousOn.mono hsubIcc
    have hvxx_cont : ContinuousOn vxx (Set.Icc a b) :=
      (hs1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsubIcc
    have hibp := intervalIntegral.integral_deriv_mul_eq_sub hv_has hvx_has
      (hvx_cont.intervalIntegrable_of_Icc hab.le) (hvxx_cont.intervalIntegrable_of_Icc hab.le)
    have hpde : EqOn (fun x ↦ 2 * v x t * deriv (fun s ↦ v x s) t)
        (fun x ↦ 2 * k * (vx x * vx x + v x t * vxx x) - 2 * k * vx x ^ 2) (uIcc a b) := by
      rw [huIcc]; intro x hx; dsimp only
      rw [sub_eq_zero.mp (hv.heat_eq x (hsubIcc hx) t ht0)]; ring
    have hi1 : IntervalIntegrable (fun x ↦ 2 * k * (vx x * vx x + v x t * vxx x)) volume a b :=
      (continuousOn_const.mul ((hvx_cont.mul hvx_cont).add
        (hv_cont.mul hvxx_cont))).intervalIntegrable_of_Icc hab.le
    have hi2 : IntervalIntegrable (fun x ↦ 2 * k * vx x ^ 2) volume a b :=
      (continuousOn_const.mul (hvx_cont.pow 2)).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_congr hpde, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, hibp]
    have hnonneg : 0 ≤ ∫ x in a..b, 2 * k * vx x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun x _ ↦ by positivity
    have hdb := derivWithin_spatial_eq_deriv (Set.Ioo_subset_Icc_self (hsubIcc ⟨hab.le, le_rfl⟩))
      ((hs2.contDiffAt (isOpen_Ioo.mem_nhds (hsubIcc ⟨hab.le, le_rfl⟩))).differentiableAt
        two_ne_zero)
    have hda := derivWithin_spatial_eq_deriv (Set.Ioo_subset_Icc_self (hsubIcc ⟨le_rfl, hab.le⟩))
      ((hs2.contDiffAt (isOpen_Ioo.mem_nhds (hsubIcc ⟨le_rfl, hab.le⟩))).differentiableAt
        two_ne_zero)
    have hba : v b t * vx b - v a t * vx a = B t := by simp only [B, vx, hdb, hda]
    rw [hba]; linarith
  have hB_cont : ContinuousOn B (Set.Icc t₁ t₂) := by
    have hm_b : MapsTo (fun t : ℝ ↦ (b, t)) (Set.Icc t₁ t₂) rodDomain :=
      fun t ht ↦ ⟨Set.Ioo_subset_Icc_self (hsubIcc ⟨hab.le, le_rfl⟩), (lt_of_lt_of_le ht₁ ht.1).le⟩
    have hm_a : MapsTo (fun t : ℝ ↦ (a, t)) (Set.Icc t₁ t₂) rodDomain :=
      fun t ht ↦ ⟨Set.Ioo_subset_Icc_self (hsubIcc ⟨le_rfl, hab.le⟩), (lt_of_lt_of_le ht₁ ht.1).le⟩
    have hv_dom := hv.contDiffOn_domain.continuousOn
    have hvx_dom := continuousOn_derivWithin_spatial hv.contDiffOn_domain
    exact ((hv_dom.comp (continuous_const.prodMk continuous_id).continuousOn hm_b).mul
      (hvx_dom.comp (continuous_const.prodMk continuous_id).continuousOn hm_b)).sub
      ((hv_dom.comp (continuous_const.prodMk continuous_id).continuousOn hm_a).mul
      (hvx_dom.comp (continuous_const.prodMk continuous_id).continuousOn hm_a))
  have hE'_cont : ContinuousOn (fun t ↦ ∫ x in a..b, 2 * v x t * deriv (fun s ↦ v x s) t)
      (Set.Icc t₁ t₂) :=
    (((hsq.parametric_intervalIntegral isOpen_Ioi).continuousOn_deriv_of_isOpen isOpen_Ioi
      le_rfl).congr (fun s hs ↦ (hE_deriv s hs).deriv.symm)).mono
      fun s hs ↦ lt_of_lt_of_le ht₁ hs.1
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hE_deriv t (by rw [Set.uIcc_of_le ht₁₂] at ht; exact lt_of_lt_of_le ht₁ ht.1))
      (hE'_cont.intervalIntegrable_of_Icc ht₁₂), ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on ht₁₂ (hE'_cont.intervalIntegrable_of_Icc ht₁₂)
    ((continuousOn_const.mul hB_cont).intervalIntegrable_of_Icc ht₁₂) hE_le

private lemma integral_le_length_mul {a b C : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hC : ∀ x ∈ Set.Icc a b, f x ≤ C) :
    (∫ x in a..b, f x) ≤ (b - a) * C := by
  simpa using intervalIntegral.integral_mono_on (μ := volume) hab
    (hf.intervalIntegrable_of_Icc hab) intervalIntegrable_const hC

/-- Energy-method uniqueness for the homogeneous antiperiodic heat IBVP: for `0 < k`, if the
initial data `g` vanishes on `[-\pi, \pi]`, then `v(x, t) = 0` for all
`(x, t) \in [-\pi, \pi] \times [0, \infty)`. -/
theorem IsHomogHeatAntiperiodicSolution.eq_zero {k : ℝ} {g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hk : 0 < k) (hv : IsHomogHeatAntiperiodicSolution k g v)
    (hg : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, g x = 0) :
    ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ∀ t ≥ 0, v x t = 0 := by
  intro x₀ hx₀ t₂ ht₂
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
  · rw [hv.init_eq x₀ hx₀, hg x₀ hx₀]
  have hpi : 0 < Real.pi := Real.pi_pos
  set K : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc 0 t₂
  have hv2_contK : ContinuousOn (fun p : ℝ × ℝ ↦ (v p.1 p.2) ^ 2) K :=
    (hv.contDiffOn_domain.continuousOn.mono
      (Set.prod_mono Subset.rfl fun _ (ht : _ ∈ Set.Icc 0 t₂) ↦ ht.1)).pow 2
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hv2_contK
  have hM0 : 0 ≤ M := (sq_nonneg _).trans
    (by simpa using hM (0, 0) ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, ht₂_pos.le⟩⟩)
  have hslice_cont : ∀ {t : ℝ}, 0 ≤ t → t ≤ t₂ →
      ContinuousOn (fun x ↦ (v x t) ^ 2) (Set.Icc (-Real.pi) Real.pi) := fun {t} ht0 htt ↦
    hv2_contK.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx ↦ ⟨hx, ⟨ht0, htt⟩⟩ : MapsTo (fun x : ℝ ↦ (x, t)) (Set.Icc (-Real.pi) Real.pi) K)
  have hE_mono : ∀ t₁, 0 < t₁ → t₁ ≤ t₂ →
      (∫ x in (-Real.pi)..Real.pi, (v x t₂) ^ 2) ≤ ∫ x in (-Real.pi)..Real.pi, (v x t₁) ^ 2 := by
    intro t₁ ht₁ ht₁₂
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    set G : ℝ × ℝ → ℝ := fun q ↦
      v (Real.pi - q.1) q.2 *
          derivWithin (fun y ↦ v y q.2) (Set.Icc (-Real.pi) Real.pi) (Real.pi - q.1) -
        v (-Real.pi + q.1) q.2 *
          derivWithin (fun y ↦ v y q.2) (Set.Icc (-Real.pi) Real.pi) (-Real.pi + q.1)
    set Q : Set (ℝ × ℝ) := Set.Icc 0 (Real.pi / 2) ×ˢ Set.Icc t₁ t₂
    have hG_cont : ContinuousOn G Q := by
      have hm1 : MapsTo (fun q : ℝ × ℝ ↦ (Real.pi - q.1, q.2)) Q rodDomain := fun q hq ↦
        ⟨⟨by linarith [hq.1.1, hq.1.2], by linarith [hq.1.1]⟩, (lt_of_lt_of_le ht₁ hq.2.1).le⟩
      have hm2 : MapsTo (fun q : ℝ × ℝ ↦ (-Real.pi + q.1, q.2)) Q rodDomain := fun q hq ↦
        ⟨⟨by linarith [hq.1.1], by linarith [hq.1.1, hq.1.2]⟩, (lt_of_lt_of_le ht₁ hq.2.1).le⟩
      have hv_dom := hv.contDiffOn_domain.continuousOn
      have hvx_dom := continuousOn_derivWithin_spatial hv.contDiffOn_domain
      have hc1 : Continuous fun q : ℝ × ℝ ↦ (Real.pi - q.1, q.2) :=
        (continuous_const.sub continuous_fst).prodMk continuous_snd
      have hc2 : Continuous fun q : ℝ × ℝ ↦ (-Real.pi + q.1, q.2) :=
        (continuous_const.add continuous_fst).prodMk continuous_snd
      exact ((hv_dom.comp hc1.continuousOn hm1).mul (hvx_dom.comp hc1.continuousOn hm1)).sub
        ((hv_dom.comp hc2.continuousOn hm2).mul (hvx_dom.comp hc2.continuousOn hm2))
    have hG_zero : ∀ t ∈ Set.Icc t₁ t₂, G (0, t) = 0 := by
      intro t ht; have ht0 : 0 ≤ t := (lt_of_lt_of_le ht₁ ht.1).le
      dsimp only [G]; simp only [sub_zero, add_zero]
      have hv_eq : v (-Real.pi) t = -v Real.pi t := by linarith [hv.boundary_sum t ht0]
      have hvx_eq : derivWithin (fun y ↦ v y t) (Set.Icc (-Real.pi) Real.pi) (-Real.pi) =
          -derivWithin (fun y ↦ v y t) (Set.Icc (-Real.pi) Real.pi) Real.pi := by
        linarith [hv.flux_sum t ht0]
      rw [hv_eq, hvx_eq]; ring
    set ε₁ := η / (4 * k * (t₂ - t₁ + 1))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont)
      ε₁ (div_pos hη (by nlinarith))
    set δ := min (Real.pi / 4) (min (δ₁ / 2) (η / (4 * (M + 1))))
    have hδ_pos : 0 < δ :=
      lt_min (by positivity) (lt_min (by positivity) (div_pos hη (by positivity)))
    have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_left _ _
    have hδ_lt_pi : δ < Real.pi := by linarith
    have hδ_lt_δ₁ : δ < δ₁ :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
    have hδ_le_M : δ ≤ η / (4 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have htrunc := truncated_energy_sub_le hk hv hδ_pos hδ_lt_pi ht₁ ht₁₂
    have hG_int_cont : ContinuousOn (fun t ↦ G (δ, t)) (Set.Icc t₁ t₂) :=
      hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ⟨⟨hδ_pos.le, by linarith⟩, ht⟩ : MapsTo (fun t : ℝ ↦ (δ, t)) (Set.Icc t₁ t₂) Q)
    have hB_bound : (∫ t in t₁..t₂, G (δ, t)) ≤ (t₂ - t₁) * ε₁ :=
      integral_le_length_mul ht₁₂ hG_int_cont fun t ht ↦ by
        have hd : dist (δ, t) (0, t) < δ₁ := by
          simp [Prod.dist_eq, abs_of_pos hδ_pos, hδ_lt_δ₁, hδ₁_pos]
        have hlt := hδ₁ (δ, t) ⟨⟨hδ_pos.le, by linarith⟩, ht⟩
          (0, t) ⟨⟨le_rfl, by positivity⟩, ht⟩ hd
        rw [Real.dist_eq, hG_zero t ht, sub_zero] at hlt; exact (le_abs_self _).trans hlt.le
    have hv_t2_cont := hslice_cont ht₂_pos.le le_rfl
    have hsplit2 := integral_split_three hδ_pos hδ_lt_pi hv_t2_cont
    have hsplit1 : (∫ x in (-Real.pi + δ)..(Real.pi - δ), (v x t₁) ^ 2) ≤
        ∫ x in (-Real.pi)..Real.pi, (v x t₁) ^ 2 := by
      have heq1 := integral_split_three hδ_pos hδ_lt_pi (hslice_cont ht₁.le ht₁₂)
      have hL := intervalIntegral.integral_nonneg (μ := volume)
        (by linarith : -Real.pi ≤ -Real.pi + δ) fun x _ ↦ sq_nonneg (v x t₁)
      have hR := intervalIntegral.integral_nonneg (μ := volume)
        (by linarith : Real.pi - δ ≤ Real.pi) fun x _ ↦ sq_nonneg (v x t₁)
      linarith
    have hsubL : Set.Icc (-Real.pi) (-Real.pi + δ) ⊆ Set.Icc (-Real.pi) Real.pi :=
      fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    have hsubR : Set.Icc (Real.pi - δ) Real.pi ⊆ Set.Icc (-Real.pi) Real.pi :=
      fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
    have hM_x : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, (v x t₂) ^ 2 ≤ M := fun x hx ↦ by
      have hb := hM (x, t₂) ⟨hx, ⟨ht₂_pos.le, le_rfl⟩⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (v x t₂))] at hb
    have htailL : (∫ x in (-Real.pi)..(-Real.pi + δ), (v x t₂) ^ 2) ≤ δ * M := by
      simpa using integral_le_length_mul (by linarith) (hv_t2_cont.mono hsubL)
        fun x hx ↦ hM_x x (hsubL hx)
    have htailR : (∫ x in (Real.pi - δ)..Real.pi, (v x t₂) ^ 2) ≤ δ * M := by
      simpa using integral_le_length_mul (by linarith) (hv_t2_cont.mono hsubR)
        fun x hx ↦ hM_x x (hsubR hx)
    have h1 : 2 * δ * M ≤ η / 2 := by
      have hmul : 2 * δ * (M + 1) ≤ η / 2 :=
        (show 2 * δ * (M + 1) ≤ 2 * (η / (4 * (M + 1))) * (M + 1) by gcongr).trans_eq
          (by field_simp; ring)
      nlinarith
    have h2 : 2 * k * (∫ t in t₁..t₂, G (δ, t)) < η / 2 := by
      have hε₁_pos : 0 < ε₁ := div_pos hη (by nlinarith)
      calc 2 * k * (∫ t in t₁..t₂, G (δ, t)) ≤ 2 * k * ((t₂ - t₁) * ε₁) := by gcongr
        _ < 2 * k * ((t₂ - t₁ + 1) * ε₁) := by nlinarith
        _ = η / 2 := by dsimp only [ε₁]; field_simp; ring
    linarith
  have hE_le_zero : ∫ x in (-Real.pi)..Real.pi, (v x t₂) ^ 2 ≤ 0 := by
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    set ε := η / (4 * Real.pi)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hv2_contK)
      ε (div_pos hη (by positivity))
    set t₁ := min t₂ (δ₀ / 2)
    have ht₁_pos : 0 < t₁ := lt_min ht₂_pos (half_pos hδ₀_pos)
    have ht₁₂ : t₁ ≤ t₂ := min_le_left _ _
    have ht₁_lt : t₁ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀_pos)
    have hm := integral_le_length_mul neg_pi_lt_pi.le (hslice_cont ht₁_pos.le ht₁₂) fun x hx ↦ by
      have hd : dist (x, t₁) (x, 0) < δ₀ := by
        simp [Prod.dist_eq, abs_of_pos ht₁_pos, ht₁_lt, hδ₀_pos]
      have hlt := hδ₀ (x, t₁) ⟨hx, ⟨ht₁_pos.le, ht₁₂⟩⟩ (x, 0) ⟨hx, ⟨le_rfl, ht₂_pos.le⟩⟩ hd
      rw [Real.dist_eq, hv.init_eq x hx, hg x hx, zero_pow two_ne_zero, sub_zero,
        abs_of_nonneg (sq_nonneg (v x t₁))] at hlt; exact hlt.le
    have hcalc : (Real.pi - -Real.pi) * ε = η / 2 := by dsimp only [ε]; field_simp; ring
    linarith [hE_mono t₁ ht₁_pos ht₁₂]
  exact sq_eq_zero_iff.mp (eq_zero_of_continuousOn_of_nonneg_of_integral_le_zero neg_pi_lt_pi
    (hslice_cont ht₂_pos.le le_rfl) (fun _ _ ↦ sq_nonneg _) hE_le_zero x₀ hx₀)

/-- Energy-method uniqueness theorem for the inhomogeneous antiperiodic heat IBVP (`0 < k`). -/
theorem IsHeatAntiperiodicSolution.unique {k : ℝ} {f : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hk : 0 < k) (hu₁ : IsHeatAntiperiodicSolution k f u₁)
    (hu₂ : IsHeatAntiperiodicSolution k f u₂) :
    ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ∀ t ≥ 0, u₁ x t = u₂ x t := fun x hx t ht ↦
  sub_eq_zero.mp ((hu₁.sub hu₂).eq_zero hk (fun y _ ↦ sub_self (f y)) x hx t ht)

/-! ### 4. Counterexample to Uniqueness Under Flux Imposed Only at `t = 0` -/

/-- One-dimensional unnormalized Gaussian heat kernel truncated by `0` for `t \le 0`. -/
def truncatedHeatKernel (z t : ℝ) : ℝ :=
  if 0 < t then (1 / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t)) else 0

lemma truncatedHeatKernel_def (z t : ℝ) :
    truncatedHeatKernel z t =
      if 0 < t then (1 / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t)) else 0 := rfl

@[simp, grind =] lemma truncatedHeatKernel_of_le_zero (z : ℝ) {t : ℝ} (ht : t ≤ 0) :
    truncatedHeatKernel z t = 0 := by
  simp only [truncatedHeatKernel_def, not_lt_of_ge ht, ↓reduceIte]

lemma truncatedHeatKernel_of_pos (z : ℝ) {t : ℝ} (ht : 0 < t) :
    truncatedHeatKernel z t = (1 / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t)) := by
  simp only [truncatedHeatKernel_def, ht, ↓reduceIte]

@[simp, grind =] lemma truncatedHeatKernel_neg_left (z t : ℝ) :
    truncatedHeatKernel (-z) t = truncatedHeatKernel z t := by simp [truncatedHeatKernel_def]

/-- Explicit non-constant heat solution `u_2(x, t) = 1 + H(x - 2\pi, t) - H(x + 2\pi, t)` matching
`u_1(x, t) = 1` at `t = 0` and satisfying `u_2(-\pi, t) + u_2(\pi, t) = 2` for all `t \ge 0` and
`(u_2)_x(-\pi, 0) + (u_2)_x(\pi, 0) = 0`. -/
def literalFluxCounterexample (x t : ℝ) : ℝ :=
  1 + truncatedHeatKernel (x - 2 * Real.pi) t - truncatedHeatKernel (x + 2 * Real.pi) t

lemma literalFluxCounterexample_def (x t : ℝ) :
    literalFluxCounterexample x t =
      1 + truncatedHeatKernel (x - 2 * Real.pi) t - truncatedHeatKernel (x + 2 * Real.pi) t := rfl

@[simp, grind =] lemma literalFluxCounterexample_zero_right (x : ℝ) :
    literalFluxCounterexample x 0 = 1 := by simp [literalFluxCounterexample_def]

private def posHeatKernel (p : ℝ × ℝ) : ℝ :=
  (1 / Real.sqrt p.2) * Real.exp (-p.1 ^ 2 / (4 * p.2))

private lemma contDiffAt_posHeatKernel {p : ℝ × ℝ} (hp : 0 < p.2) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n posHeatKernel p :=
  (contDiffAt_const.div (contDiffAt_snd.sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne').mul
    ((contDiffAt_fst.pow 2).neg.div (contDiffAt_const.mul contDiffAt_snd) (by positivity)).exp

private lemma exp_neg_sq_div_four_le {z t : ℝ} (hz : z ≠ 0) (ht : 0 < t) :
    Real.exp (-z ^ 2 / (4 * t)) ≤ 6144 * t ^ 4 / z ^ 8 := by
  have h4 := Real.pow_div_factorial_le_exp (z ^ 2 / (4 * t)) (by positivity) 4
  rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at h4
  rw [neg_div, Real.exp_neg]
  exact (inv_anti₀ (by positivity) h4).trans_eq (by field_simp; ring)

private lemma hasDerivAt_posHeatKernel_fst (z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ posHeatKernel (x, t))
      ((-z / (2 * t * Real.sqrt t)) * Real.exp (-z ^ 2 / (4 * t))) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (4 * t)) (-2 * z / (4 * t)) z := by
    convert ((hasDerivAt_pow 2 z).neg).div_const (4 * t) using 1; ring
  have hsqrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  exact (h1.exp.const_mul (1 / Real.sqrt t)).congr_deriv (by field_simp; ring)

private lemma hasDerivAt_posHeatKernel_snd (z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ posHeatKernel (z, s))
      ((-1 / (2 * t * Real.sqrt t) + z ^ 2 / (4 * t ^ 2 * Real.sqrt t)) *
        Real.exp (-z ^ 2 / (4 * t))) t := by
  have ht_ne : t ≠ 0 := ht.ne'
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hd_inv : HasDerivAt (fun s : ℝ ↦ 1 / Real.sqrt s)
      (-(1 / (2 * Real.sqrt t)) / (Real.sqrt t) ^ 2) t := by
    convert (Real.hasDerivAt_sqrt ht_ne).inv hsqrt_ne using 1; ext s; exact one_div (Real.sqrt s)
  have hd_arg : HasDerivAt (fun s : ℝ ↦ -z ^ 2 / (4 * s)) ((-z ^ 2 / 4) * -(t ^ 2)⁻¹) t := by
    convert (hasDerivAt_inv ht_ne).const_mul (-z ^ 2 / 4) using 1; ext s; ring
  exact (hd_inv.mul hd_arg.exp).congr_deriv (by rw [Real.sq_sqrt ht.le]; field_simp)

private lemma posHeatKernel_heat_eq (z : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ posHeatKernel (z, s)) t =
      deriv (deriv (fun x ↦ posHeatKernel (x, t))) z := by
  rw [(hasDerivAt_posHeatKernel_snd z ht).deriv,
    show deriv (fun x ↦ posHeatKernel (x, t)) =
        fun x ↦ (-x / (2 * t * Real.sqrt t)) * Real.exp (-x ^ 2 / (4 * t)) from
      funext fun x ↦ (hasDerivAt_posHeatKernel_fst x ht).deriv]
  have hd_lin : HasDerivAt (fun x : ℝ ↦ -x / (2 * t * Real.sqrt t))
      (-1 / (2 * t * Real.sqrt t)) z :=
    ((hasDerivAt_id z).neg.div_const (2 * t * Real.sqrt t)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (4 * t)) (-2 * z / (4 * t)) z := by
    convert ((hasDerivAt_pow 2 z).neg).div_const (4 * t) using 1; ring
  rw [deriv_fun_mul hd_lin.differentiableAt h1.exp.differentiableAt, hd_lin.deriv, h1.exp.deriv]
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp

private lemma hasFDerivAt_truncatedHeatKernel_zero {z₀ : ℝ} (hz₀ : z₀ ≠ 0) :
    HasFDerivAt (Function.uncurry truncatedHeatKernel) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (z₀, 0) := by
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
  set c := |z₀| / 2; have hc : 0 < c := half_pos (abs_pos.mpr hz₀)
  set C := 6144 / c ^ 8; have hC : 0 < C := by positivity
  set δ := min c (min 1 (ε / C))
  filter_upwards [Metric.ball_mem_nhds (z₀, (0 : ℝ))
    (lt_min hc (lt_min one_pos (div_pos hε hC)))] with ⟨z, t⟩ hp
  simp only [Function.uncurry_apply_pair, truncatedHeatKernel_of_le_zero _ le_rfl, sub_zero,
    zero_apply, Real.norm_eq_abs]
  rcases le_or_gt t 0 with ht | ht
  · rw [truncatedHeatKernel_of_le_zero z ht, abs_zero]; exact mul_nonneg hε.le (norm_nonneg _)
  · have hdist : ‖(z, t) - (z₀, 0)‖ < δ := dist_eq_norm (z, t) (z₀, 0) ▸ Metric.mem_ball.mp hp
    have hc_le : c ≤ |z| := by
      have hz_dist : |z - z₀| < c :=
        lt_of_le_of_lt (norm_fst_le ((z, t) - (z₀, 0))) (hdist.trans_le (min_le_left _ _))
      have htri : |z₀| ≤ |z - z₀| + |z| := by simpa [abs_sub_comm] using abs_sub_le z₀ z 0
      linarith [show |z₀| = 2 * c by ring]
    have hz_ne : z ≠ 0 := abs_pos.mp (lt_of_lt_of_le hc hc_le)
    have ht_norm : t ≤ ‖(z, t) - (z₀, 0)‖ := by
      have hsnd := norm_snd_le ((z, t) - (z₀, 0))
      rwa [Prod.snd_sub, sub_zero, Real.norm_eq_abs, abs_of_pos ht] at hsnd
    have ht_le1 : t ≤ 1 :=
      (ht_norm.trans hdist.le).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsqrt_ge : t ≤ Real.sqrt t := by
      nlinarith [Real.mul_self_sqrt ht.le, Real.sqrt_pos.mpr ht, Real.sqrt_le_one.mpr ht_le1]
    have hinv_sqrt : 1 / Real.sqrt t ≤ 1 / t := one_div_le_one_div_of_le ht hsqrt_ge
    have hexp := exp_neg_sq_div_four_le hz_ne ht
    have hc8 : c ^ 8 ≤ z ^ 8 := by
      rw [← Even.pow_abs (by decide : Even 8) z]; exact pow_le_pow_left₀ hc.le hc_le 8
    rw [truncatedHeatKernel_of_pos z ht, abs_of_nonneg (by positivity)]
    have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht_le1)]
    have hbound1 : (1 / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t)) ≤ (C * t) * t := by
      calc (1 / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t))
          ≤ (1 / t) * (6144 * t ^ 4 / z ^ 8) := by gcongr
        _ = (6144 / z ^ 8) * t ^ 3 := by field_simp
        _ ≤ C * t ^ 2 := by dsimp only [C]; gcongr
        _ = (C * t) * t := by ring
    have hCt : C * t ≤ ε := by
      have hlt : t < ε / C :=
        lt_of_le_of_lt ht_norm (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      linarith [(lt_div_iff₀ hC).mp hlt]
    exact hbound1.trans (mul_le_mul hCt ht_norm ht.le hε.le)

private lemma contDiffOn_truncatedHeatKernel_ne_zero :
    ContDiffOn ℝ 1 (Function.uncurry truncatedHeatKernel) {p : ℝ × ℝ | p.1 ≠ 0} := by
  set U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage continuous_fst
  have heq_pos : ∀ p, 0 < p.2 → Function.uncurry truncatedHeatKernel =ᶠ[𝓝 p] posHeatKernel :=
    fun p hp ↦ by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp] with q hq
      exact truncatedHeatKernel_of_pos q.1 hq
  have heq_neg : ∀ p, p.2 < 0 → Function.uncurry truncatedHeatKernel =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    fun p hp ↦ by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp] with q hq
      exact truncatedHeatKernel_of_le_zero q.1 hq.le
  have hdiff : ∀ p ∈ U, DifferentiableAt ℝ (Function.uncurry truncatedHeatKernel) p := by
    rintro ⟨z, t⟩ hz
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (heq_neg (z, t) ht)
    · exact (hasFDerivAt_truncatedHeatKernel_zero hz).differentiableAt
    · exact ((contDiffAt_posHeatKernel (p := (z, t)) ht 1).differentiableAt
        one_ne_zero).congr_of_eventuallyEq (heq_pos (z, t) ht)
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : ℕ)) hU).mpr
    ⟨fun p hp ↦ (hdiff p hp).differentiableWithinAt, fun h ↦ by simp at h, contDiffOn_zero.mpr ?_⟩
  rintro ⟨z₀, t₀⟩ hp₀; refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
  · refine (continuousAt_const (y := (0 : (ℝ × ℝ) →L[ℝ] ℝ))).congr ?_
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds ht₀] with q hq
    rw [(heq_neg q hq).fderiv_eq]; simp
  · rw [ContinuousAt, (hasFDerivAt_truncatedHeatKernel_zero hp₀).fderiv, Metric.tendsto_nhds]
    intro ε hε
    set c := |z₀| / 2; have hc : 0 < c := half_pos (abs_pos.mpr hp₀)
    set M := 6144 * (3 * c + 1 + 9 * c ^ 2) / c ^ 8; set δ := min c (min 1 (ε / (M + 1)))
    have hδ : 0 < δ := lt_min hc (lt_min one_pos (div_pos hε (by positivity)))
    filter_upwards [Metric.ball_mem_nhds (z₀, (0 : ℝ)) hδ] with ⟨z, t⟩ hq
    rw [dist_zero_right]
    have hdist : ‖(z, t) - (z₀, 0)‖ < δ := dist_eq_norm (z, t) (z₀, 0) ▸ Metric.mem_ball.mp hq
    have hz_dist : |z - z₀| < c :=
      lt_of_le_of_lt (norm_fst_le ((z, t) - (z₀, 0))) (hdist.trans_le (min_le_left _ _))
    have hc_le : c ≤ |z| := by
      have htri : |z₀| ≤ |z - z₀| + |z| := by simpa [abs_sub_comm] using abs_sub_le z₀ z 0
      linarith [show |z₀| = 2 * c by ring]
    have hz_le : |z| ≤ 3 * c := by
      have htri : |z| ≤ |z - z₀| + |z₀| := by simpa using abs_sub_le z z₀ 0
      linarith [show |z₀| = 2 * c by ring]
    have hz_ne : z ≠ 0 := abs_pos.mp (lt_of_lt_of_le hc hc_le)
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [(heq_neg (z, t) ht).fderiv_eq]; simp [hε]
    · rw [(hasFDerivAt_truncatedHeatKernel_zero hz_ne).fderiv]; simp [hε]
    · rw [(heq_pos (z, t) ht).fderiv_eq]
      have ht_norm : t ≤ ‖(z, t) - (z₀, 0)‖ := by
        have hsnd := norm_snd_le ((z, t) - (z₀, 0))
        rwa [Prod.snd_sub, sub_zero, Real.norm_eq_abs, abs_of_pos ht] at hsnd
      have ht_le1 : t ≤ 1 :=
        (ht_norm.trans hdist.le).trans ((min_le_right _ _).trans (min_le_left _ _))
      have ht_lt_div : t < ε / (M + 1) :=
        lt_of_le_of_lt ht_norm (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      set L := fderiv ℝ posHeatKernel (z, t)
      have hdiff_zt :=
        ((contDiffAt_posHeatKernel (p := (z, t)) ht 1).differentiableAt one_ne_zero).hasFDerivAt
      have hL10 : L (1, 0) = (-z / (2 * t * Real.sqrt t)) * Real.exp (-z ^ 2 / (4 * t)) := by
        rw [← (hdiff_zt.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z t))).deriv]
        exact (hasDerivAt_posHeatKernel_fst z ht).deriv
      have hL01 : L (0, 1) = (-1 / (2 * t * Real.sqrt t) + z ^ 2 / (4 * t ^ 2 * Real.sqrt t)) *
          Real.exp (-z ^ 2 / (4 * t)) := by
        rw [← (hdiff_zt.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))).deriv]
        exact (hasDerivAt_posHeatKernel_snd z ht).deriv
      have hop : ‖L‖ ≤ |L (1, 0)| + |L (0, 1)| := by
        refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v ↦ ?_
        have hv_decomp : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        have hLv : L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
          conv_lhs => rw [hv_decomp]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rw [hLv, Real.norm_eq_abs]
        calc |v.1 * L (1, 0) + v.2 * L (0, 1)|
            ≤ |v.1| * |L (1, 0)| + |v.2| * |L (0, 1)| := by
              simpa [abs_mul] using abs_add_le (v.1 * L (1, 0)) (v.2 * L (0, 1))
          _ ≤ ‖v‖ * |L (1, 0)| + ‖v‖ * |L (0, 1)| :=
              add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le v) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (norm_snd_le v) (abs_nonneg _))
          _ = (|L (1, 0)| + |L (0, 1)|) * ‖v‖ := by ring
      have hsqrt_ge : t ≤ Real.sqrt t := by
        nlinarith [Real.mul_self_sqrt ht.le, Real.sqrt_pos.mpr ht, Real.sqrt_le_one.mpr ht_le1]
      have ht3_le2 : t ^ 3 ≤ t ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht_le1)]
      have hd1 : 1 / (2 * t * Real.sqrt t) ≤ 1 / t ^ 3 := one_div_le_one_div_of_le (by positivity)
        (by
          have ht2s : t ^ 2 ≤ t * Real.sqrt t :=
            (sq t).trans_le (mul_le_mul_of_nonneg_left hsqrt_ge ht.le)
          linarith [mul_pos ht (Real.sqrt_pos.mpr ht)])
      have hd2 : 1 / (4 * t ^ 2 * Real.sqrt t) ≤ 1 / t ^ 3 :=
        one_div_le_one_div_of_le (by positivity) (by
          have ht3 : t ^ 3 ≤ t ^ 2 * Real.sqrt t :=
            (show t ^ 3 = t ^ 2 * t by ring).trans_le
              (mul_le_mul_of_nonneg_left hsqrt_ge (sq_nonneg t))
          linarith [mul_pos (sq_pos_of_pos ht) (Real.sqrt_pos.mpr ht)])
      have hexp := exp_neg_sq_div_four_le hz_ne ht
      have hc8 : c ^ 8 ≤ z ^ 8 := by
        rw [← Even.pow_abs (by decide : Even 8) z]; exact pow_le_pow_left₀ hc.le hc_le 8
      have hz2 : z ^ 2 ≤ 9 * c ^ 2 := by
        linarith [sq_abs z, pow_le_pow_left₀ (abs_nonneg z) hz_le 2]
      have hsum_le : |L (1, 0)| + |L (0, 1)| ≤ M * t := by
        rw [hL10, hL01, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have ha1 : |-z / (2 * t * Real.sqrt t)| ≤ 3 * c * (1 / t ^ 3) := by
          rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * t * Real.sqrt t),
            div_eq_mul_one_div]
          exact mul_le_mul hz_le hd1 (by positivity) (by positivity)
        have hb1 : |-1 / (2 * t * Real.sqrt t)| ≤ 1 / t ^ 3 := by
          simpa [abs_div, abs_of_pos (by positivity : 0 < 2 * t * Real.sqrt t)] using hd1
        have hb2 : |z ^ 2 / (4 * t ^ 2 * Real.sqrt t)| ≤ 9 * c ^ 2 * (1 / t ^ 3) := by
          rw [abs_of_nonneg (by positivity : 0 ≤ z ^ 2 / (4 * t ^ 2 * Real.sqrt t)),
            div_eq_mul_one_div]
          exact mul_le_mul hz2 hd2 (by positivity) (by positivity)
        have ha2 : |-1 / (2 * t * Real.sqrt t) + z ^ 2 / (4 * t ^ 2 * Real.sqrt t)| ≤
            (1 + 9 * c ^ 2) * (1 / t ^ 3) := by
          linarith [abs_add_le (-1 / (2 * t * Real.sqrt t)) (z ^ 2 / (4 * t ^ 2 * Real.sqrt t))]
        calc |-z / (2 * t * Real.sqrt t)| * Real.exp (-z ^ 2 / (4 * t)) +
              |-1 / (2 * t * Real.sqrt t) + z ^ 2 / (4 * t ^ 2 * Real.sqrt t)| *
                Real.exp (-z ^ 2 / (4 * t))
            ≤ ((3 * c + 1 + 9 * c ^ 2) * (1 / t ^ 3)) * (6144 * t ^ 4 / z ^ 8) := by
              rw [← add_mul]
              exact mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
          _ = (6144 * (3 * c + 1 + 9 * c ^ 2) / z ^ 8) * t := by field_simp
          _ ≤ M * t := by dsimp only [M]; gcongr
      have hMt_lt : M * t < ε := by
        nlinarith [(lt_div_iff₀ (by positivity : 0 < M + 1)).mp ht_lt_div, show 0 ≤ M by positivity]
      exact lt_of_le_of_lt (hop.trans hsum_le) hMt_lt
  · refine (((contDiffAt_posHeatKernel (p := (z₀, t₀)) ht₀ 2).fderiv_right
      (m := 1) le_rfl).continuousAt).congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht₀] with q hq
    exact (heq_pos q hq).fderiv_eq.symm

/-- `literalFluxCounterexample` solves the `k = 1`, `f = 1` heat IBVP when the endpoint flux sum is
imposed literally only at `t = 0`. -/
theorem isLiteralHeatFluxAtZeroSolution_literalFluxCounterexample :
    IsLiteralHeatFluxAtZeroSolution 1 (fun _ ↦ 1) literalFluxCounterexample := by
  have hm_sub : MapsTo (fun p : ℝ × ℝ ↦ (p.1 - 2 * Real.pi, p.2)) rodDomain
      {q : ℝ × ℝ | q.1 ≠ 0} := fun p hp ↦ by dsimp; linarith [hp.1.2, Real.pi_pos]
  have hm_add : MapsTo (fun p : ℝ × ℝ ↦ (p.1 + 2 * Real.pi, p.2)) rodDomain
      {q : ℝ × ℝ | q.1 ≠ 0} := fun p hp ↦ by dsimp; linarith [hp.1.1, Real.pi_pos]
  have hunc : Function.uncurry literalFluxCounterexample =
      fun p : ℝ × ℝ ↦ 1 + Function.uncurry truncatedHeatKernel (p.1 - 2 * Real.pi, p.2) -
        Function.uncurry truncatedHeatKernel (p.1 + 2 * Real.pi, p.2) := rfl
  refine ⟨?_, ?_, ?_, fun x _ ↦ literalFluxCounterexample_zero_right x, ?_, ?_⟩
  · rw [hunc]
    exact (contDiffOn_const.add (contDiffOn_truncatedHeatKernel_ne_zero.comp
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn hm_sub)).sub
      (contDiffOn_truncatedHeatKernel_ne_zero.comp
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn hm_add)
  · rw [hunc]; intro p hp
    have hshift : ∀ c : ℝ, ContDiffAt ℝ 2
        (fun q : ℝ × ℝ ↦ Function.uncurry truncatedHeatKernel (q.1 + c, q.2)) p := fun c ↦ by
      have hc : ContDiffAt ℝ 2 (posHeatKernel ∘ fun q : ℝ × ℝ ↦ (q.1 + c, q.2)) p :=
        (contDiffAt_posHeatKernel (p := (p.1 + c, p.2)) hp.2 2).comp p
          ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp.2] with q hq
      exact truncatedHeatKernel_of_pos _ hq
    simpa [sub_eq_add_neg] using
      ((contDiffAt_const.add (hshift (-2 * Real.pi))).sub (hshift (2 * Real.pi))).contDiffWithinAt
  · intro x _ t ht
    have heq_s : (fun s ↦ literalFluxCounterexample x s) =ᶠ[𝓝 t]
        fun s ↦ 1 + posHeatKernel (x - 2 * Real.pi, s) - posHeatKernel (x + 2 * Real.pi, s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [literalFluxCounterexample_def, truncatedHeatKernel_of_pos _ hs, posHeatKernel]
    have heq_y : (fun y ↦ literalFluxCounterexample y t) =
        fun y ↦ 1 + posHeatKernel (y + (-2 * Real.pi), t) -
          posHeatKernel (y + 2 * Real.pi, t) := by
      ext y; simp [literalFluxCounterexample_def, truncatedHeatKernel_of_pos _ ht, posHeatKernel,
        sub_eq_add_neg]
    rw [heq_s.deriv_eq, heq_y]
    have hd_t1 := (hasDerivAt_posHeatKernel_snd (x - 2 * Real.pi) ht).differentiableAt.hasDerivAt
    have hd_t2 := (hasDerivAt_posHeatKernel_snd (x + 2 * Real.pi) ht).differentiableAt.hasDerivAt
    have hdt : deriv (fun s ↦ 1 + posHeatKernel (x - 2 * Real.pi, s) -
        posHeatKernel (x + 2 * Real.pi, s)) t =
        deriv (fun s ↦ posHeatKernel (x - 2 * Real.pi, s)) t -
          deriv (fun s ↦ posHeatKernel (x + 2 * Real.pi, s)) t := by
      simpa using (((hasDerivAt_const t (1 : ℝ)).fun_add hd_t1).fun_sub hd_t2).deriv
    have hdy1 : (deriv fun y ↦ 1 + posHeatKernel (y + -2 * Real.pi, t) -
        posHeatKernel (y + 2 * Real.pi, t)) =
        fun y ↦ deriv (fun z ↦ posHeatKernel (z, t)) (y + -2 * Real.pi) -
          deriv (fun z ↦ posHeatKernel (z, t)) (y + 2 * Real.pi) := funext fun y ↦ by
      simpa using (((hasDerivAt_const y (1 : ℝ)).fun_add
        ((hasDerivAt_posHeatKernel_fst (y + -2 * Real.pi) ht).differentiableAt.hasDerivAt
          |>.comp_add_const y (-2 * Real.pi))).fun_sub
        ((hasDerivAt_posHeatKernel_fst (y + 2 * Real.pi) ht).differentiableAt.hasDerivAt
          |>.comp_add_const y (2 * Real.pi))).deriv
    have hc2 : ContDiff ℝ 2 (fun w ↦ posHeatKernel (w, t)) :=
      contDiff_iff_contDiffAt.mpr fun z ↦
        (contDiffAt_posHeatKernel (p := (z, t)) ht 2).comp z
          (contDiffAt_id.prodMk contDiffAt_const)
    have hc_inner : ContDiff ℝ 1 (deriv fun w ↦ posHeatKernel (w, t)) :=
      (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hc2 |>.2.2
    rw [hdt, hdy1, (((hc_inner.differentiable one_ne_zero (x + -2 * Real.pi)).hasDerivAt
        |>.comp_add_const x (-2 * Real.pi)).fun_sub
      ((hc_inner.differentiable one_ne_zero (x + 2 * Real.pi)).hasDerivAt
        |>.comp_add_const x (2 * Real.pi))).deriv,
      show x + -2 * Real.pi = x - 2 * Real.pi by ring,
      posHeatKernel_heat_eq (x - 2 * Real.pi) ht, posHeatKernel_heat_eq (x + 2 * Real.pi) ht]; ring
  · intro t _; simp only [literalFluxCounterexample_def]
    rw [show -Real.pi - 2 * Real.pi = -(Real.pi + 2 * Real.pi) by ring,
      show Real.pi - 2 * Real.pi = -(-Real.pi + 2 * Real.pi) by ring,
      truncatedHeatKernel_neg_left, truncatedHeatKernel_neg_left]; ring
  · simp [literalFluxCounterexample_zero_right]

/-- Uniqueness fails under the literal `t = 0` flux condition: for `k = 1` and `f = 1`, `u_1 = 1`
and `literalFluxCounterexample` both satisfy `IsLiteralHeatFluxAtZeroSolution 1 (fun _ ↦ 1)` yet
disagree at `(\pi / 2, 1)`. -/
theorem exists_ne_isLiteralHeatFluxAtZeroSolution :
    (0 < (1 : ℝ)) ∧ ContDiffOn ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-Real.pi) Real.pi) ∧
      (∀ x ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ (1 : ℝ)) ∧ ((1 : ℝ) + 1 = 2) ∧
      (derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-Real.pi) Real.pi) (-Real.pi) +
        derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-Real.pi) Real.pi) Real.pi = 0) ∧
      IsLiteralHeatFluxAtZeroSolution 1 (fun _ ↦ 1) (fun _ _ ↦ 1) ∧
      IsLiteralHeatFluxAtZeroSolution 1 (fun _ ↦ 1) literalFluxCounterexample ∧
      (Real.pi / 2 ∈ Set.Icc (-Real.pi) Real.pi ∧ (0 : ℝ) ≤ 1 ∧
        (1 : ℝ) ≠ literalFluxCounterexample (Real.pi / 2) 1) := by
  refine ⟨one_pos, contDiffOn_const, fun _ _ ↦ zero_le_one, by norm_num, by simp,
    ⟨contDiffOn_const, contDiffOn_const, fun _ _ _ _ ↦ by simp, fun _ _ ↦ rfl,
      fun _ _ ↦ by norm_num, by simp⟩,
    isLiteralHeatFluxAtZeroSolution_literalFluxCounterexample,
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, zero_le_one, ?_⟩⟩
  rw [literalFluxCounterexample_def, truncatedHeatKernel_of_pos _ one_pos,
    truncatedHeatKernel_of_pos _ one_pos, Real.sqrt_one]
  linarith [Real.exp_lt_exp.mpr (show -(Real.pi / 2 + 2 * Real.pi) ^ 2 / (4 * 1) <
    -(Real.pi / 2 - 2 * Real.pi) ^ 2 / (4 * 1) by nlinarith [sq_pos_of_pos Real.pi_pos])]

/-! ### 5. Separation of Variables and Antiperiodic Eigenvalue Classification -/

/-- Spatial eigenmode predicate on `[-\pi, \pi]` for the antiperiodic Sturm--Liouville problem
`X''(x) = \mu X(x)` with `X(-\pi) = -X(\pi)` and `X'(-\pi) = -X'(\pi)`. -/
structure IsSpatialEigenmode (μ : ℝ) (X : ℝ → ℝ) : Prop where
  /-- `C^2` regularity on `[-\pi, \pi]`. -/
  contDiffOn : ContDiffOn ℝ 2 X (Set.Icc (-Real.pi) Real.pi)
  /-- Second-order ODE `X''(x) = \mu X(x)` on `(-\pi, \pi)`. -/
  ode_eq : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, deriv (deriv X) x = μ * X x
  /-- Antiperiodic Dirichlet relation `X(-\pi) = -X(\pi)`. -/
  boundary_antiperiodic : X (-Real.pi) = -X Real.pi
  /-- Antiperiodic derivative relation `X'(-\pi) = -X'(\pi)` intrinsic to `[-\pi, \pi]`. -/
  deriv_antiperiodic : derivWithin X (Set.Icc (-Real.pi) Real.pi) (-Real.pi) =
    -derivWithin X (Set.Icc (-Real.pi) Real.pi) Real.pi

@[simp, grind =] theorem isSpatialEigenmode_iff {μ : ℝ} {X : ℝ → ℝ} :
    IsSpatialEigenmode μ X ↔ ContDiffOn ℝ 2 X (Set.Icc (-Real.pi) Real.pi) ∧
      (∀ x ∈ Set.Ioo (-Real.pi) Real.pi, deriv (deriv X) x = μ * X x) ∧ X (-Real.pi) = -X Real.pi ∧
      derivWithin X (Set.Icc (-Real.pi) Real.pi) (-Real.pi) =
        -derivWithin X (Set.Icc (-Real.pi) Real.pi) Real.pi :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

private lemma eq_zero_on_Icc_of_eq_zero_on_Ioo {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) (h0 : ∀ x ∈ Set.Ioo a b, g x = 0) :
    ∀ x ∈ Set.Icc a b, g x = 0 := fun x hx ↦
  have : (𝓝[Set.Ioo a b] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hab.ne])
  tendsto_nhds_unique ((hg x hx).mono Set.Ioo_subset_Icc_self)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (h0 y hy).symm))

/-- For `\mu \ge 0`, the antiperiodic Sturm--Liouville problem `X'' = \mu X` on `[-\pi, \pi]` has
only the zero solution. -/
theorem IsSpatialEigenmode.eq_zero_of_nonneg {μ : ℝ} {X : ℝ → ℝ}
    (hμ : 0 ≤ μ) (hX : IsSpatialEigenmode μ X) :
    ∀ x ∈ Set.Icc (-Real.pi) Real.pi, X x = 0 := by
  set X₁ : ℝ → ℝ := derivWithin X (Set.Icc (-Real.pi) Real.pi)
  have hX_cont := hX.contDiffOn.continuousOn
  have hX₁_cont := (hX.contDiffOn.derivWithin uniqueDiffOn_rodIcc (m := 1) le_rfl).continuousOn
  have hX_oo := hX.contDiffOn.mono Set.Ioo_subset_Icc_self
  have hX₁_oo := hX_oo.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl
  have hX_deriv_oo : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt X (X₁ x) x := fun x hx ↦ by
    have hd := (hX_oo.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt two_ne_zero
    have hdh := hd.hasDerivAt
    rwa [← derivWithin_Icc_neg_pi_pi_eq_deriv (Set.Ioo_subset_Icc_self hx) hd] at hdh
  have hX₁_deriv_oo : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt X₁ (μ * X x) x := fun x hx ↦ by
    rw [← hX.ode_eq x hx]
    refine (((hX₁_oo.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
      one_ne_zero).hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact derivWithin_Icc_neg_pi_pi_eq_deriv (Set.Ioo_subset_Icc_self hy)
      ((hX_oo.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt two_ne_zero)
  have huIcc : uIcc (-Real.pi) Real.pi = Set.Icc (-Real.pi) Real.pi :=
    Set.uIcc_of_le neg_pi_lt_pi.le
  have hmin_max : Set.Ioo (min (-Real.pi) Real.pi) (max (-Real.pi) Real.pi) =
      Set.Ioo (-Real.pi) Real.pi := by
    rw [min_eq_left neg_pi_lt_pi.le, max_eq_right neg_pi_lt_pi.le]
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (u := X) (v := X₁) (u' := X₁) (v' := fun x ↦ μ * X x)
    (by rwa [huIcc]) (by rwa [huIcc]) (by rwa [hmin_max]) (by rwa [hmin_max])
    (hX₁_cont.intervalIntegrable_of_Icc neg_pi_lt_pi.le)
    ((continuousOn_const.mul hX_cont).intervalIntegrable_of_Icc neg_pi_lt_pi.le)
  have hrhs0 : X Real.pi * X₁ Real.pi - X (-Real.pi) * X₁ (-Real.pi) = 0 := by
    have hb2 : X₁ (-Real.pi) = -X₁ Real.pi := hX.deriv_antiperiodic
    rw [hX.boundary_antiperiodic, hb2]; ring
  rw [hrhs0] at hibp
  have hnn : ∀ x : ℝ, 0 ≤ X x * (μ * X x) := fun x ↦ by
    rw [show X x * (μ * X x) = μ * (X x * X x) by ring]; exact mul_nonneg hμ (mul_self_nonneg _)
  have hsum0 := eq_zero_of_continuousOn_of_nonneg_of_integral_le_zero
    (g := fun x ↦ X₁ x * X₁ x + X x * (μ * X x)) neg_pi_lt_pi
    ((hX₁_cont.mul hX₁_cont).add (hX_cont.mul (continuousOn_const.mul hX_cont)))
    (fun x _ ↦ add_nonneg (mul_self_nonneg _) (hnn x)) hibp.le
  have hX₁_zero : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, deriv X x = 0 := fun x hx ↦ by
    rw [(hX_deriv_oo x hx).deriv]
    exact mul_self_eq_zero.mp (le_antisymm
      (by linarith [hsum0 x (Set.Ioo_subset_Icc_self hx), hnn x]) (mul_self_nonneg _))
  have hconst_oo : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, X x = X 0 := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hX_deriv_oo y hy).differentiableAt.differentiableWithinAt) hX₁_zero hx
      ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have hconst_Icc := eq_zero_on_Icc_of_eq_zero_on_Ioo (g := fun x ↦ X x - X 0) neg_pi_lt_pi
    (hX_cont.sub continuousOn_const) fun x hx ↦ sub_eq_zero.mpr (hconst_oo x hx)
  have hX0 : X 0 = 0 := by
    linarith [hconst_Icc Real.pi pi_mem_rodIcc, hconst_Icc (-Real.pi) neg_pi_mem_rodIcc,
      hX.boundary_antiperiodic]
  exact fun x hx ↦ by linarith [hconst_Icc x hx]

private lemma hasDerivAt_trigLinearComb (A B ω x : ℝ) :
    HasDerivAt (fun y ↦ A * Real.cos (ω * y) + B * Real.sin (ω * y))
      (-A * ω * Real.sin (ω * x) + B * ω * Real.cos (ω * x)) x :=
  ((((Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).const_mul
    A).congr_deriv (by ring)).add
    ((((Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).const_mul
      B).congr_deriv (by ring))

private lemma second_deriv_trigLinearComb (A B ω x : ℝ) :
    deriv (deriv fun y ↦ A * Real.cos (ω * y) + B * Real.sin (ω * y)) x =
      -ω ^ 2 * (A * Real.cos (ω * x) + B * Real.sin (ω * x)) := by
  rw [show (deriv fun y ↦ A * Real.cos (ω * y) + B * Real.sin (ω * y)) =
      fun y ↦ -A * ω * Real.sin (ω * y) + B * ω * Real.cos (ω * y) from
    funext fun y ↦ (hasDerivAt_trigLinearComb A B ω y).deriv]
  have hs : HasDerivAt (fun y ↦ -A * ω * Real.sin (ω * y)) (-A * ω ^ 2 * Real.cos (ω * x)) x :=
    (((Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).const_mul
      (-A * ω)).congr_deriv (by ring)
  have hc : HasDerivAt (fun y ↦ B * ω * Real.cos (ω * y)) (-B * ω ^ 2 * Real.sin (ω * x)) x :=
    (((Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).const_mul
      (B * ω)).congr_deriv (by ring)
  rw [deriv_fun_add hs.differentiableAt hc.differentiableAt, hs.deriv, hc.deriv]; ring

/-- General solution of `X''(x) = \mu X(x)` on `[-\pi, \pi]` for `\mu < 0`. -/
theorem contDiffOn_and_second_deriv_eq_iff {μ : ℝ} {X : ℝ → ℝ} (hμ : μ < 0) :
    (ContDiffOn ℝ 2 X (Set.Icc (-Real.pi) Real.pi) ∧
      ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, deriv (deriv X) x = μ * X x) ↔
      ∃ A B : ℝ, ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
        X x = A * Real.cos (Real.sqrt (-μ) * x) + B * Real.sin (Real.sqrt (-μ) * x) := by
  set ω := Real.sqrt (-μ); have hneg_pos : 0 < -μ := neg_pos.mpr hμ
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr hneg_pos).ne'
  have hω_sq : ω ^ 2 = -μ := Real.sq_sqrt hneg_pos.le
  constructor
  · rintro ⟨hXc2, hode⟩
    have hX_oo := hXc2.mono Set.Ioo_subset_Icc_self
    have hX₁_oo := hX_oo.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl
    set P : ℝ → ℝ := fun x ↦ X x * Real.cos (ω * x) - (deriv X x / ω) * Real.sin (ω * x)
    set Q : ℝ → ℝ := fun x ↦ X x * Real.sin (ω * x) + (deriv X x / ω) * Real.cos (ω * x)
    have hPQ_deriv : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt P 0 x ∧ HasDerivAt Q 0 x := by
      intro x hx
      have hdX := ((hX_oo.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
        two_ne_zero).hasDerivAt
      have hddX : HasDerivAt (deriv X) (μ * X x) x := by
        rw [← hode x hx]
        exact ((hX₁_oo.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
          one_ne_zero).hasDerivAt
      have hdcos : HasDerivAt (fun y ↦ Real.cos (ω * y)) (-Real.sin (ω * x) * ω) x :=
        ((Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)
      have hdsin : HasDerivAt (fun y ↦ Real.sin (ω * y)) (Real.cos (ω * x) * ω) x :=
        ((Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)
      have hμω : μ = -ω ^ 2 := by linarith [hω_sq]
      exact ⟨((hdX.mul hdcos).sub ((hddX.div_const ω).mul hdsin)).congr_deriv
          (by rw [hμω]; field_simp; ring),
        ((hdX.mul hdsin).add ((hddX.div_const ω).mul hdcos)).congr_deriv
          (by rw [hμω]; field_simp; ring)⟩
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
    have hP_const : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, P x = P 0 := fun x hx ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy ↦ (hPQ_deriv y hy).1.differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hPQ_deriv y hy).1.deriv) hx h0_mem
    have hQ_const : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, Q x = Q 0 := fun x hx ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy ↦ (hPQ_deriv y hy).2.differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hPQ_deriv y hy).2.deriv) hx h0_mem
    refine ⟨P 0, Q 0, fun x hx ↦ sub_eq_zero.mp ?_⟩
    refine eq_zero_on_Icc_of_eq_zero_on_Ioo
      (g := fun y ↦ X y - (P 0 * Real.cos (ω * y) + Q 0 * Real.sin (ω * y))) neg_pi_lt_pi
      (hXc2.continuousOn.sub (((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
        continuous_id))).add (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))))).continuousOn)
      (fun y hy ↦ ?_) x hx
    rw [← hP_const y hy, ← hQ_const y hy]; dsimp only [P, Q]
    calc X y - ((X y * Real.cos (ω * y) - deriv X y / ω * Real.sin (ω * y)) * Real.cos (ω * y) +
          (X y * Real.sin (ω * y) + deriv X y / ω * Real.cos (ω * y)) * Real.sin (ω * y))
        = X y * (1 - (Real.cos (ω * y) ^ 2 + Real.sin (ω * y) ^ 2)) := by ring
      _ = 0 := by rw [Real.cos_sq_add_sin_sq, sub_self, mul_zero]
  · rintro ⟨A, B, hAB⟩
    have hFc2 : ContDiff ℝ 2 (fun x ↦ A * Real.cos (ω * x) + B * Real.sin (ω * x)) :=
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    refine ⟨hFc2.contDiffOn.congr hAB, fun x hx ↦ ?_⟩
    have heq1 : X =ᶠ[𝓝 x] fun y ↦ A * Real.cos (ω * y) + B * Real.sin (ω * y) := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using hAB y hy
    rw [heq1.deriv.deriv_eq, second_deriv_trigLinearComb A B ω x, hω_sq, neg_neg,
      ← hAB x (Set.Ioo_subset_Icc_self hx)]

/-- Antiperiodic endpoint value characterization for
`X(x) = A \cos(\sqrt{-\mu} x) + B \sin(\sqrt{-\mu} x)`. -/
theorem trigLinearComb_antiperiodic_iff (A B μ : ℝ) :
    (let X := fun x ↦ A * Real.cos (Real.sqrt (-μ) * x) + B * Real.sin (Real.sqrt (-μ) * x);
      X (-Real.pi) = -X Real.pi) ↔
      2 * A * Real.cos (Real.sqrt (-μ) * Real.pi) = 0 := by
  dsimp only; rw [mul_neg, Real.cos_neg, Real.sin_neg]; constructor <;> intro h <;> linarith

/-- Antiperiodic endpoint derivative characterization for
`X(x) = A \cos(\sqrt{-\mu} x) + B \sin(\sqrt{-\mu} x)` when `\mu < 0`. -/
theorem trigLinearComb_deriv_antiperiodic_iff {μ : ℝ} (hμ : μ < 0) (A B : ℝ) :
    (let X := fun x ↦ A * Real.cos (Real.sqrt (-μ) * x) + B * Real.sin (Real.sqrt (-μ) * x);
      deriv X (-Real.pi) = -deriv X Real.pi) ↔
      2 * B * Real.cos (Real.sqrt (-μ) * Real.pi) = 0 := by
  dsimp only; set ω := Real.sqrt (-μ)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  rw [(hasDerivAt_trigLinearComb A B ω (-Real.pi)).deriv,
    (hasDerivAt_trigLinearComb A B ω Real.pi).deriv, mul_neg, Real.sin_neg, Real.cos_neg]
  refine ⟨fun h ↦ (mul_eq_zero.mp (show ω * (2 * B * Real.cos (ω * Real.pi)) = 0 by
      linarith)).resolve_left hω_pos.ne', fun h ↦ ?_⟩
  have h0 : ω * (2 * B * Real.cos (ω * Real.pi)) = 0 := by rw [h, mul_zero]
  linarith

/-- For `\mu < 0`, `\cos(\sqrt{-\mu} \pi) = 0` iff `\mu = -(n + 1/2)^2` for some `n : ℕ`. -/
theorem cos_sqrt_neg_mul_pi_eq_zero_iff {μ : ℝ} (hμ : μ < 0) :
    Real.cos (Real.sqrt (-μ) * Real.pi) = 0 ↔ ∃ n : ℕ, μ = -((n : ℝ) + 1 / 2) ^ 2 := by
  rw [Real.cos_eq_zero_iff]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hneg_pos : 0 < -μ := neg_pos.mpr hμ
  have hsqrt_pos : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr hneg_pos
  constructor
  · rintro ⟨k, hk⟩
    have hsqrt_eq : Real.sqrt (-μ) = (2 * (k : ℝ) + 1) / 2 := mul_right_cancel₀ hpi_ne (by linarith)
    have hk_int : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast (show 0 < 2 * (k : ℝ) + 1 by linarith)
    refine ⟨k.toNat, ?_⟩
    have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hcast, show ((k : ℝ) + 1 / 2) = (2 * (k : ℝ) + 1) / 2 by ring, ← hsqrt_eq]
    linarith [Real.sq_sqrt hneg_pos.le]
  · rintro ⟨n, rfl⟩
    exact ⟨(n : ℤ), by rw [neg_neg, Real.sqrt_sq (by positivity)]; push_cast; ring⟩

/-- Antiperiodic spatial cosine eigenmode `X_n(x) = \cos(n x + x / 2)` on `[-\pi, \pi]`. -/
def spatialCosMode (n : ℕ) (x : ℝ) : ℝ := Real.cos ((n : ℝ) * x + x / 2)

lemma spatialCosMode_def (n : ℕ) (x : ℝ) :
    spatialCosMode n x = Real.cos ((n : ℝ) * x + x / 2) := rfl

@[simp, grind =] lemma spatialCosMode_zero_right (n : ℕ) : spatialCosMode n 0 = 1 := by
  simp [spatialCosMode_def]

/-- Antiperiodic spatial sine eigenmode `\tilde{X}_n(x) = \sin(n x + x / 2)` on `[-\pi, \pi]`. -/
def spatialSinMode (n : ℕ) (x : ℝ) : ℝ := Real.sin ((n : ℝ) * x + x / 2)

lemma spatialSinMode_def (n : ℕ) (x : ℝ) :
    spatialSinMode n x = Real.sin ((n : ℝ) * x + x / 2) := rfl

@[simp, grind =] lemma spatialSinMode_zero_right (n : ℕ) : spatialSinMode n 0 = 0 := by
  simp [spatialSinMode_def]

private lemma arg_eq_freq_mul (n : ℕ) (x : ℝ) :
    (n : ℝ) * x + x / 2 = ((n : ℝ) + 1 / 2) * x := by ring

private lemma isSpatialEigenmode_linearComb_of_eqOn (n : ℕ) (A B : ℝ) {X : ℝ → ℝ}
    (hAB : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      X x = A * spatialCosMode n x + B * spatialSinMode n x) :
    IsSpatialEigenmode (-((n : ℝ) + 1 / 2) ^ 2) X := by
  set ω : ℝ := (n : ℝ) + 1 / 2
  have hμ : -ω ^ 2 < 0 := by nlinarith [show 0 < ω by positivity]
  have hsqrt : Real.sqrt (- -ω ^ 2) = ω := by rw [neg_neg]; exact Real.sqrt_sq (by positivity)
  have hcos0 : Real.cos (ω * Real.pi) = 0 := by
    rw [← hsqrt]; exact (cos_sqrt_neg_mul_pi_eq_zero_iff hμ).mpr ⟨n, rfl⟩
  set F : ℝ → ℝ := fun x ↦
    A * Real.cos (Real.sqrt (- -ω ^ 2) * x) + B * Real.sin (Real.sqrt (- -ω ^ 2) * x)
  have hXF : EqOn X F (Set.Icc (-Real.pi) Real.pi) := fun x hx ↦ by
    rw [hAB x hx, spatialCosMode_def, spatialSinMode_def, arg_eq_freq_mul]
    simp only [F, hsqrt]; rfl
  have hode := (contDiffOn_and_second_deriv_eq_iff (X := X) hμ).mpr ⟨A, B, fun x hx ↦ hXF hx⟩
  have hF_diff : Differentiable ℝ F :=
    fun x ↦ (hasDerivAt_trigLinearComb A B (Real.sqrt (- -ω ^ 2)) x).differentiableAt
  refine ⟨hode.1, hode.2, ?_, ?_⟩
  · rw [hXF neg_pi_mem_rodIcc, hXF pi_mem_rodIcc]
    exact (trigLinearComb_antiperiodic_iff A B (-ω ^ 2)).mpr (by rw [hsqrt, hcos0, mul_zero])
  · rw [derivWithin_congr hXF (hXF neg_pi_mem_rodIcc), derivWithin_congr hXF (hXF pi_mem_rodIcc),
      derivWithin_Icc_neg_pi_pi_eq_deriv neg_pi_mem_rodIcc (hF_diff _),
      derivWithin_Icc_neg_pi_pi_eq_deriv pi_mem_rodIcc (hF_diff _)]
    exact (trigLinearComb_deriv_antiperiodic_iff hμ A B).mpr (by rw [hsqrt, hcos0, mul_zero])

/-- `X_n(x) = \cos(n x + x / 2)` is an antiperiodic spatial eigenmode of `-(n + 1/2)^2`. -/
theorem isSpatialEigenmode_spatialCosMode (n : ℕ) :
    IsSpatialEigenmode (-((n : ℝ) + 1 / 2) ^ 2) (spatialCosMode n) :=
  isSpatialEigenmode_linearComb_of_eqOn n 1 0 fun _ _ ↦ by simp

/-- `\tilde{X}_n(x) = \sin(n x + x / 2)` is an antiperiodic spatial eigenmode of `-(n + 1/2)^2`. -/
theorem isSpatialEigenmode_spatialSinMode (n : ℕ) :
    IsSpatialEigenmode (-((n : ℝ) + 1 / 2) ^ 2) (spatialSinMode n) :=
  isSpatialEigenmode_linearComb_of_eqOn n 0 1 fun _ _ ↦ by simp

/-- At `x = \pi`, `\tilde{X}_n(\pi) = (-1)^n \ne 0`. -/
lemma spatialSinMode_pi (n : ℕ) : spatialSinMode n Real.pi = (-1 : ℝ) ^ n := by
  rw [spatialSinMode_def, show (n : ℝ) * Real.pi + Real.pi / 2 = Real.pi / 2 + n * Real.pi by ring,
    Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]

/-- `X_n` and `\tilde{X}_n` are linearly independent on `[-\pi, \pi]`. -/
theorem spatialModes_linearIndependent_on_Icc (n : ℕ) (A B : ℝ) :
    (∀ x ∈ Set.Icc (-Real.pi) Real.pi, A * spatialCosMode n x + B * spatialSinMode n x = 0) ↔
      A = 0 ∧ B = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ _ _ ↦ by simp [hA, hB]⟩
  have h0 := h 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  simp only [spatialCosMode_zero_right, spatialSinMode_zero_right, mul_one, mul_zero,
    add_zero] at h0
  have hpi := h Real.pi pi_mem_rodIcc; rw [h0, zero_mul, zero_add, spatialSinMode_pi] at hpi
  exact ⟨h0, (mul_eq_zero.mp hpi).resolve_right (pow_ne_zero n (by norm_num))⟩

/-- Complete eigenvalue classification: `\mu` admits a nontrivial antiperiodic spatial eigenmode
on `[-\pi, \pi]` iff `\mu = -(n + 1/2)^2` for some `n : ℕ`. -/
theorem exists_nontrivial_isSpatialEigenmode_iff {μ : ℝ} :
    (∃ X, IsSpatialEigenmode μ X ∧ ∃ x ∈ Set.Icc (-Real.pi) Real.pi, X x ≠ 0) ↔
      ∃ n : ℕ, μ = -((n : ℝ) + 1 / 2) ^ 2 := by
  refine ⟨fun ⟨X, hX, x₀, hx₀, hne⟩ ↦ ?_, fun ⟨n, hμ⟩ ↦ hμ ▸ ⟨spatialCosMode n,
    isSpatialEigenmode_spatialCosMode n, 0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, by simp⟩⟩
  have hμ : μ < 0 := by by_contra hge; exact hne (hX.eq_zero_of_nonneg (not_lt.mp hge) x₀ hx₀)
  obtain ⟨A, B, hAB⟩ := (contDiffOn_and_second_deriv_eq_iff hμ).mp ⟨hX.contDiffOn, hX.ode_eq⟩
  set F := fun x ↦ A * Real.cos (Real.sqrt (-μ) * x) + B * Real.sin (Real.sqrt (-μ) * x)
  have hF_anti : F (-Real.pi) = -F Real.pi := by
    have h1 := hAB (-Real.pi) neg_pi_mem_rodIcc; have h2 := hAB Real.pi pi_mem_rodIcc
    dsimp only [F]; linarith [hX.boundary_antiperiodic]
  have hF_diff : Differentiable ℝ F :=
    fun x ↦ (hasDerivAt_trigLinearComb A B (Real.sqrt (-μ)) x).differentiableAt
  have hF_d_anti : deriv F (-Real.pi) = -deriv F Real.pi := by
    rw [← derivWithin_Icc_neg_pi_pi_eq_deriv neg_pi_mem_rodIcc (hF_diff _),
      ← derivWithin_Icc_neg_pi_pi_eq_deriv pi_mem_rodIcc (hF_diff _),
      ← derivWithin_congr hAB (hAB _ neg_pi_mem_rodIcc),
      ← derivWithin_congr hAB (hAB _ pi_mem_rodIcc)]
    exact hX.deriv_antiperiodic
  have hA_cos := (trigLinearComb_antiperiodic_iff A B μ).mp hF_anti
  have hB_cos := (trigLinearComb_deriv_antiperiodic_iff hμ A B).mp hF_d_anti
  refine (cos_sqrt_neg_mul_pi_eq_zero_iff hμ).mp ?_
  by_contra hcos_ne
  have hA0 : A = 0 := (mul_eq_zero.mp (show (2 * Real.cos (Real.sqrt (-μ) * Real.pi)) * A = 0 by
    linarith)).resolve_left (mul_ne_zero two_ne_zero hcos_ne)
  have hB0 : B = 0 := (mul_eq_zero.mp (show (2 * Real.cos (Real.sqrt (-μ) * Real.pi)) * B = 0 by
    linarith)).resolve_left (mul_ne_zero two_ne_zero hcos_ne)
  have hX0 := hAB x₀ hx₀; rw [hA0, hB0, zero_mul, zero_mul, add_zero] at hX0; exact hne hX0

/-- Complete description of the `\lambda_n = -(n + 1/2)^2` eigenspace on `[-\pi, \pi]`. -/
theorem isSpatialEigenmode_neg_sq_iff (n : ℕ) {X : ℝ → ℝ} :
    IsSpatialEigenmode (-((n : ℝ) + 1 / 2) ^ 2) X ↔
      ∃ A B : ℝ, ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
        X x = A * spatialCosMode n x + B * spatialSinMode n x := by
  set ω : ℝ := (n : ℝ) + 1 / 2; have hω : 0 < ω := by positivity
  have hμ : -ω ^ 2 < 0 := by nlinarith
  have hsqrt : Real.sqrt (- -ω ^ 2) = ω := by rw [neg_neg]; exact Real.sqrt_sq hω.le
  refine ⟨fun hX ↦ ?_, fun ⟨A, B, hAB⟩ ↦ isSpatialEigenmode_linearComb_of_eqOn n A B hAB⟩
  obtain ⟨A, B, hAB⟩ := (contDiffOn_and_second_deriv_eq_iff hμ).mp ⟨hX.contDiffOn, hX.ode_eq⟩
  exact ⟨A, B, fun x hx ↦ by
    rw [hAB x hx, hsqrt, spatialCosMode_def, spatialSinMode_def, arg_eq_freq_mul]⟩

/-! ### 6. Temporal Equation, Separation ODE Deduction, and Separated Solutions -/

/-- Temporal exponential decay factor `T_n(t) = \exp(-(n + 1/2)^2 k t)`. -/
def temporalMode (k : ℝ) (n : ℕ) (t : ℝ) : ℝ := Real.exp (-((n : ℝ) + 1 / 2) ^ 2 * k * t)

lemma temporalMode_def (k : ℝ) (n : ℕ) (t : ℝ) :
    temporalMode k n t = Real.exp (-((n : ℝ) + 1 / 2) ^ 2 * k * t) := rfl

@[simp, grind =] lemma temporalMode_zero_right (k : ℝ) (n : ℕ) : temporalMode k n 0 = 1 := by
  simp [temporalMode_def]

/-- `temporalMode k n` has derivative `-(n + 1/2)^2 k T_n(t)` at every `t : \mathbb{R}`. -/
lemma hasDerivAt_temporalMode (k : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (temporalMode k n) ((k * -((n : ℝ) + 1 / 2) ^ 2) * temporalMode k n t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (-((n : ℝ) + 1 / 2) ^ 2 * k) * s)
      ((-((n : ℝ) + 1 / 2) ^ 2 * k) * 1) t :=
    (hasDerivAt_id t).const_mul (-((n : ℝ) + 1 / 2) ^ 2 * k)
  exact h1.exp.congr_deriv (by rw [temporalMode_def]; ring)

/-- `temporalMode k n` solves the repaired temporal ODE `T'(t) = (k \lambda_n) T(t)`. -/
lemma deriv_temporalMode (k : ℝ) (n : ℕ) (t : ℝ) :
    deriv (temporalMode k n) t = (k * -((n : ℝ) + 1 / 2) ^ 2) * temporalMode k n t :=
  (hasDerivAt_temporalMode k n t).deriv

/-- Separation of variables for `v(x, t) = X(x) T(t)` on `(-\pi, \pi) \times (0, \infty)`: if
`v_t - k v_{xx} = 0` (`k \ne 0`) and `X(x_0) \ne 0`, `T(t_0) \ne 0`, then there exists `\mu` such
that `X''(x) = \mu X(x)` on `(-\pi, \pi)` and `T'(t) = (k \mu) T(t)` on `(0, \infty)`. -/
theorem separation_of_variables_ode {k : ℝ} {X T : ℝ → ℝ} {x₀ t₀ : ℝ}
    (hk : k ≠ 0) (hx₀ : x₀ ∈ Set.Ioo (-Real.pi) Real.pi) (ht₀ : 0 < t₀)
    (hX₀ : X x₀ ≠ 0) (hT₀ : T t₀ ≠ 0)
    (hpde : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, ∀ t > 0,
      deriv (fun s ↦ X x * T s) t - k * deriv (deriv (fun y ↦ X y * T t)) x = 0) :
    ∃ μ : ℝ, (∀ x ∈ Set.Ioo (-Real.pi) Real.pi, deriv (deriv X) x = μ * X x) ∧
      ∀ t > 0, deriv T t = (k * μ) * T t := by
  have hpde' : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, ∀ t > 0,
      X x * deriv T t = k * deriv (deriv X) x * T t := fun x hx t ht ↦ by
    have h := hpde x hx t ht
    rw [deriv_const_mul_field (X x),
      show (deriv fun y ↦ X y * T t) = fun y ↦ deriv X y * T t from
        funext fun _ ↦ deriv_mul_const_field (T t),
      deriv_mul_const_field (T t)] at h; linarith
  refine ⟨deriv (deriv X) x₀ / X x₀, fun x hx ↦ ?_,
    fun t ht ↦ mul_left_cancel₀ hX₀ (by rw [hpde' x₀ hx₀ t ht]; field_simp)⟩
  have hdT₀ : deriv T t₀ = k * (deriv (deriv X) x₀ / X x₀) * T t₀ :=
    mul_left_cancel₀ hX₀ (by rw [hpde' x₀ hx₀ t₀ ht₀]; field_simp)
  have hx_eq := hpde' x hx t₀ ht₀; rw [hdT₀] at hx_eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show k * T t₀ * (deriv (deriv X) x - (deriv (deriv X) x₀ / X x₀) * X x) = 0 by
      linarith)).resolve_left (mul_ne_zero hk hT₀))

/-- Every separated product `(x, t) \mapsto T_n(t) X(x)` formed from `temporalMode k n` and an
eigenmode `X` of `\lambda_n = -(n + 1/2)^2` solves the homogeneous antiperiodic heat IBVP. -/
theorem IsSpatialEigenmode.isHomogHeatAntiperiodicSolution_temporalMode_mul
    (k : ℝ) {n : ℕ} {X : ℝ → ℝ} (hX : IsSpatialEigenmode (-((n : ℝ) + 1 / 2) ^ 2) X) :
    IsHomogHeatAntiperiodicSolution k X (fun x t ↦ temporalMode k n t * X x) := by
  have hX_dom : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ X p.1) rodDomain :=
    hX.contDiffOn.comp contDiff_fst.contDiffOn
      (fun _ hp ↦ hp.1 : MapsTo Prod.fst rodDomain (Set.Icc (-Real.pi) Real.pi))
  have hT_dom : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ temporalMode k n p.2) rodDomain :=
    (((contDiff_const.mul contDiff_id).exp).comp contDiff_snd).contDiffOn
  have hunc : Function.uncurry (fun x t ↦ temporalMode k n t * X x) =
      fun p : ℝ × ℝ ↦ temporalMode k n p.2 * X p.1 := rfl
  refine ⟨by rw [hunc]; exact (hT_dom.mul hX_dom).of_le one_le_two,
    by rw [hunc]; exact (hT_dom.mul hX_dom).mono rodInterior_subset_rodDomain,
    ?_, fun _ _ ↦ by simp, fun _ _ ↦ by rw [hX.boundary_antiperiodic]; ring,
    fun _ _ ↦ by rw [derivWithin_const_mul_field, derivWithin_const_mul_field,
      hX.deriv_antiperiodic]; ring⟩
  intro x hx t _
  rw [deriv_mul_const_field (X x), deriv_temporalMode,
    show (deriv fun y ↦ temporalMode k n t * X y) = fun y ↦ temporalMode k n t * deriv X y from
      funext fun _ ↦ deriv_const_mul_field _,
    deriv_const_mul_field, hX.ode_eq x hx]; ring

/-- Basic cosine separated mode `(x, t) \mapsto T_n(t) X_n(x)` solves the homogeneous IBVP. -/
theorem isHomogHeatAntiperiodicSolution_temporalMode_mul_spatialCosMode (k : ℝ) (n : ℕ) :
    IsHomogHeatAntiperiodicSolution k (spatialCosMode n)
      (fun x t ↦ temporalMode k n t * spatialCosMode n x) :=
  (isSpatialEigenmode_spatialCosMode n).isHomogHeatAntiperiodicSolution_temporalMode_mul k

/-- Basic sine separated mode `(x, t) \mapsto T_n(t) \tilde{X}_n(x)` solves the homogeneous IBVP. -/
theorem isHomogHeatAntiperiodicSolution_temporalMode_mul_spatialSinMode (k : ℝ) (n : ℕ) :
    IsHomogHeatAntiperiodicSolution k (spatialSinMode n)
      (fun x t ↦ temporalMode k n t * spatialSinMode n x) :=
  (isSpatialEigenmode_spatialSinMode n).isHomogHeatAntiperiodicSolution_temporalMode_mul k

/-- Discrepancy witness for the omitted diffusivity factor `k` in printed `T'(t) = \lambda T(t)`. -/
theorem literal_temporal_ode_fails_heat_eq :
    (0 < (2 : ℝ)) ∧ ((0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi) ∧ (0 < (1 : ℝ)) ∧
      deriv (fun s : ℝ ↦ Real.exp (-((0 : ℝ) + 1 / 2) ^ 2 * s) * spatialCosMode 0 0) 1 -
          2 * deriv (deriv fun y : ℝ ↦
            Real.exp (-((0 : ℝ) + 1 / 2) ^ 2 * 1) * spatialCosMode 0 y) 0 ≠ 0 ∧
      IsHomogHeatAntiperiodicSolution 2 (spatialCosMode 0)
        (fun x t ↦ temporalMode 2 0 t * spatialCosMode 0 x) := by
  refine ⟨two_pos, ⟨by linarith [Real.pi_pos], Real.pi_pos⟩, one_pos, ?_,
    isHomogHeatAntiperiodicSolution_temporalMode_mul_spatialCosMode 2 0⟩
  have harg : -((0 : ℝ) + 1 / 2) ^ 2 = -(1 / 4 : ℝ) := by norm_num
  rw [harg, spatialCosMode_zero_right]
  have h1 : HasDerivAt (fun s : ℝ ↦ (-(1 / 4 : ℝ)) * s) ((-(1 / 4 : ℝ)) * 1) 1 :=
    (hasDerivAt_id (1 : ℝ)).const_mul (-(1 / 4 : ℝ))
  have hd_exp : deriv (fun s : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * s) * 1) 1 =
      -(1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := by
    simp only [mul_one]; rw [h1.exp.deriv, mul_one]; ring
  have hd_cos : deriv (deriv fun y : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * 1) * spatialCosMode 0 y) 0 =
      -(1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := by
    rw [show (deriv fun y : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * 1) * spatialCosMode 0 y) =
          fun y ↦ Real.exp (-(1 / 4 : ℝ) * 1) * deriv (spatialCosMode 0) y from
        funext fun _ ↦ deriv_const_mul_field _,
      deriv_const_mul_field,
      (isSpatialEigenmode_spatialCosMode 0).ode_eq 0 ⟨by linarith [Real.pi_pos], Real.pi_pos⟩,
      spatialCosMode_zero_right]
    simp only [Nat.cast_zero, mul_one]; rw [harg]; ring
  rw [hd_exp, hd_cos]; linarith [Real.exp_pos (-(1 / 4 : ℝ))]
end Papers.arxiv_2307_12611.FourierSeries
end
end
