module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Benchmark PDEs, Eigenvalue Problems, and Spectral Erratum

This module formalizes the exact analytical PDE benchmarks, uniqueness results, Dirichlet cube
spectrum, and non-self-adjoint Fokker--Planck eigenvalue analysis on `EuclideanSpace ℝ (Fin d)`
under standard Lean axioms.

## Main declarations

* **Linear Poisson--Boltzmann benchmarks**: `pbeCosineSolution`, `contDiff_pbeCosineSolution`,
  `gradient_pbeCosineSolution`, `laplacian_pbeCosineSolution`, `pbeCosineSolution_linearPBE`,
  `pbeCosineSolution_axisSlice`, `pbeCosineSolution_diagSlice`, `pbeCosineSolution_d20_cube`,
  and `pbeCosineSolution_d100_ball`.
* **Nonlinear Debye--Hückel Poisson--Boltzmann benchmark and uniqueness**:
  `nonlinearPBESolution`, `nonlinearPBESource`, `contDiff_nonlinearPBESolution`,
  `gradient_nonlinearPBESolution`, `laplacian_nonlinearPBESolution`, `nonlinearPBESolution_pde`,
  `nonlinearPBESolution_eq_on_frontier`, `nonlinearPBESolution_d10_benchmark`, and
  `nonlinearPBE_unique_on_bounded_open`.
* **Cube Dirichlet Laplacian eigenvalue problem and erratum witness**: `openSymmetricCube`,
  `openUnitCube`, `cubeSineMode`, `cubeCosineGroundState`, `laplacian_cubeSineMode`,
  `laplacian_cubeCosineGroundState`, `le_cubeDirichletGroundEigenvalue`,
  `le_unitCubeDirichletGroundEigenvalue`, and `erratum_cube_dirichlet_lowest_eigenvalue_d10`.
* **Non-self-adjoint Fokker--Planck eigenvalue problem and decay mollifier**: `fokkerPlanckEigOp`,
  `fokkerPlanckExpandedOp`, `fokkerPlanckEigOp_eq_expanded`, `fokkerPlanckGroundState`,
  `fokkerPlanckEigOp_groundState`, `fokkerPlanckExpandedOp_eq_mul_iff`, `quadraticPotential`,
  `fokkerPlanckEigOp_not_symmetric_quadraticPotential`, `fokkerPlanckMollifier`,
  `tendsto_fokkerPlanckMollifier_mul_of_bounded`, and
  `contDiff_and_tendsto_mollified_ann_tanh`.

## Source correspondence

Corresponds to `arXiv:2311.09456v2`, `DeepMartDirichlet.tex`, Section 5:

* Section 5.1 (`\label{PBEsol}`, eqs. (5.1)--(5.2)): `pbeCosineSolution`,
  `laplacian_pbeCosineSolution`, `pbeCosineSolution_linearPBE`, `pbeCosineSolution_d20_cube`,
  `pbeCosineSolution_d100_ball`, and coordinate-axis / main-diagonal slices.
* Section 5.1 (`\label{nonlinPBsinh}`, eqs. (5.8)--(5.12)): `nonlinearPBESolution`,
  `nonlinearPBESource`, `nonlinearPBESolution_pde`, `nonlinearPBESolution_eq_on_frontier`,
  `nonlinearPBESolution_d10_benchmark`, and `nonlinearPBE_unique_on_bounded_open`.
* Section 5.2.1 (eqs. (5.16)--(5.19)): `openSymmetricCube`, `openUnitCube`, `cubeSineMode`,
  `cubeCosineGroundState`, `le_cubeDirichletGroundEigenvalue`,
  `le_unitCubeDirichletGroundEigenvalue`, and `erratum_cube_dirichlet_lowest_eigenvalue_d10`.
* Section 5.2.2 (`\label{FokkerPlanckOriginal}`,
  eqs. (5.20)--(5.23)): `fokkerPlanckEigOp`, `fokkerPlanckExpandedOp`, `fokkerPlanckGroundState`,
  `fokkerPlanckExpandedOp_eq_mul_iff`, `quadraticPotential`,
  `fokkerPlanckEigOp_not_symmetric_quadraticPotential`, and `fokkerPlanckMollifier`.

## Formalization Notes

In `arXiv:2311.09456v2`, `DeepMartDirichlet.tex` Section 5.2.1 (eqs. (5.16)--(5.19)), the
Dirichlet Laplacian eigenvalue problem is posed on the symmetric cube $D = [-L, L]^d$ ($d = 10$,
$L = 1$), and eqs. (5.18)--(5.19) present $u(x) = \prod_{i=1}^d \sin(\pi x_i / L)$ with
$\lambda_1 = d (\pi / L)^2 = 10\pi^2$ as the lowest eigenvalue. On $[-L, L]^d$ of side length
$2L$, that sine product vanishes along the coordinate hyperplanes $x_i = 0$ and is a
sign-changing excited Dirichlet eigenfunction (corresponding to the ground state on $[0, L]^d$).
The sharp lowest Dirichlet eigenvalue on $[-L, L]^d$ is $d (\pi / (2L))^2 = (5/2)\pi^2 <
10\pi^2$, attained by the strictly positive ground state $\prod_{i=1}^d \cos(\pi x_i / (2L))$,
as formalized in `le_cubeDirichletGroundEigenvalue` and
`erratum_cube_dirichlet_lowest_eigenvalue_d10`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_09456

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

/-! ### Linear Poisson--Boltzmann Dirichlet BVP Benchmarks -/

section LinearPBE

/-- Exact multi-dimensional trigonometric solution
`u(x) = ∑ i, Real.cos (ω * x i)` to the linear Poisson--Boltzmann equation
`Δ u + c u = (c - ω ^ 2) u` on `EuclideanSpace ℝ (Fin d)`. -/
def pbeCosineSolution (d : ℕ) (ω : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, Real.cos (ω * x i)

/-- Function-level unfolding of `pbeCosineSolution`. -/
theorem pbeCosineSolution_def (d : ℕ) (ω : ℝ) :
    pbeCosineSolution d ω = fun x ↦ ∑ i : Fin d, Real.cos (ω * x i) := (rfl)

/-- Pointwise evaluation of `pbeCosineSolution`. -/
@[simp, grind =]
theorem pbeCosineSolution_apply (d : ℕ) (ω : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pbeCosineSolution d ω x = ∑ i : Fin d, Real.cos (ω * x i) := (rfl)

/-- At the origin, `pbeCosineSolution d ω 0 = d`. -/
theorem pbeCosineSolution_zero (d : ℕ) (ω : ℝ) :
    pbeCosineSolution d ω 0 = (d : ℝ) := by
  simp [pbeCosineSolution_apply]

/-- `pbeCosineSolution d ω` is globally smooth (`C^∞`). -/
theorem contDiff_pbeCosineSolution (d : ℕ) (ω : ℝ) :
    ContDiff ℝ ⊤ (pbeCosineSolution d ω) := by
  rw [pbeCosineSolution_def]
  exact ContDiff.sum fun i _ ↦ Real.contDiff_cos.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)

private lemma hasFDerivAt_pbeCosineSolution (d : ℕ) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (pbeCosineSolution d ω)
      (∑ i : Fin d, (-ω * Real.sin (ω * x i)) •
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
  have hterm : ∀ i : Fin d,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (ω * y i))
        ((-ω * Real.sin (ω * x i)) •
          (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := fun i ↦ by
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t))
        (-ω * Real.sin (ω * x i)) (x i) :=
      ((Real.hasDerivAt_cos (ω * x i)).comp (x i)
        (by simpa using (hasDerivAt_id' (x i)).const_mul ω)).congr_deriv (by ring)
    exact hcos.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hfun : (∑ i : Fin d, fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (ω * y i)) =
      pbeCosineSolution d ω := by
    ext y; simp
  rw [← hfun]
  exact HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦ hterm i

private lemma fderiv_pbeCosineSolution_single (d : ℕ) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (pbeCosineSolution d ω) x (EuclideanSpace.single i 1) =
      -ω * Real.sin (ω * x i) := by
  rw [(hasFDerivAt_pbeCosineSolution d ω x).fderiv, sum_apply]
  have hterm : ∀ j : Fin d,
      ((-ω * Real.sin (ω * x j)) •
        (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
          (EuclideanSpace.single i (1 : ℝ)) =
        if j = i then -ω * Real.sin (ω * x j) else 0 := fun j ↦ by
    rw [smul_apply, smul_eq_mul]
    change (-ω * Real.sin (ω * x j)) * ((EuclideanSpace.single i (1 : ℝ)) j) = _
    simp [PiLp.single_apply, eq_comm]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp

/-- Exact coordinatewise gradient of `pbeCosineSolution d ω`:
`(gradient (pbeCosineSolution d ω) x) i = -ω * Real.sin (ω * x i)`. -/
theorem gradient_pbeCosineSolution (d : ℕ) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (gradient (pbeCosineSolution d ω) x) i = -ω * Real.sin (ω * x i) := by
  have hinner : ⟪gradient (pbeCosineSolution d ω) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      (gradient (pbeCosineSolution d ω) x) i := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [← hinner, inner_gradient_left, fderiv_pbeCosineSolution_single]

/-- Exact pointwise Laplacian of `pbeCosineSolution d ω`:
`Δ (pbeCosineSolution d ω) x = -ω ^ 2 * pbeCosineSolution d ω x`. -/
theorem laplacian_pbeCosineSolution (d : ℕ) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (pbeCosineSolution d ω) x = -ω ^ 2 * pbeCosineSolution d ω x := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ (pbeCosineSolution d ω)) x :=
    ((contDiff_pbeCosineSolution d ω).fderiv_right (m := 1) (by simp)).differentiable
      one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hdf2]
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (pbeCosineSolution d ω) y (e i)) x (e i) =
        -ω ^ 2 * Real.cos (ω * x i) := fun i ↦ by
    let g : ℝ → ℝ := fun t ↦ -ω * Real.sin (ω * t)
    have hfun : (fun y ↦ fderiv ℝ (pbeCosineSolution d ω) y (e i)) =
        g ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) := by
      ext y
      simp only [e, EuclideanSpace.basisFun_apply]
      exact fderiv_pbeCosineSolution_single d ω y i
    have hd : HasDerivAt g (-ω ^ 2 * Real.cos (ω * x i)) (x i) :=
      (((Real.hasDerivAt_sin (ω * x i)).comp (x i)
        (by simpa using (hasDerivAt_id' (x i)).const_mul ω)).const_mul (-ω)).congr_deriv
        (by ring)
    have hf := hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    rw [hfun, hf.fderiv, smul_apply, smul_eq_mul]
    change (-ω ^ 2 * Real.cos (ω * x i)) * ((e i) i) = -ω ^ 2 * Real.cos (ω * x i)
    simp [e, EuclideanSpace.basisFun_apply]
  simp_rw [hterm, ← Finset.mul_sum, pbeCosineSolution_apply]

/-- Linear Poisson--Boltzmann PDE identity satisfied by `pbeCosineSolution d ω`:
`Δ u(x) + c u(x) = (c - ω ^ 2) u(x)`. -/
theorem pbeCosineSolution_linearPBE (d : ℕ) (ω c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (pbeCosineSolution d ω) x + c * pbeCosineSolution d ω x =
      (c - ω ^ 2) * pbeCosineSolution d ω x := by
  rw [laplacian_pbeCosineSolution]; ring

/-- The coordinate-axis direction `e₀ = (1, 0, ..., 0)` and the normalized main-diagonal
direction `d^{-1/2} (1, ..., 1)` both have unit Euclidean norm for `1 ≤ d`. -/
theorem norm_axisDir_and_diagDir {d : ℕ} (hd : 1 ≤ d) :
    ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 ∧
      ‖(1 / Real.sqrt d) • ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨by simp, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)‖ = Real.sqrt d := by
    have hcoord : ∀ j : Fin d,
        (∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) j = 1 := fun j ↦ by simp
    rw [EuclideanSpace.norm_eq]
    simp [hcoord]
  rw [hsum, one_div, inv_mul_cancel₀ (Real.sqrt_pos.mpr hdpos).ne']

/-- Coordinate-axis slice formula for `pbeCosineSolution` when `1 ≤ d`:
`u(t e₀) = cos (ω t) + (d - 1)`. -/
theorem pbeCosineSolution_axisSlice {d : ℕ} (hd : 1 ≤ d) (ω t : ℝ) :
    pbeCosineSolution d ω (t • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) =
      Real.cos (ω * t) + ((d : ℝ) - 1) := by
  let i₀ : Fin d := ⟨0, hd⟩
  rw [pbeCosineSolution_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have h0 : (t • EuclideanSpace.single i₀ (1 : ℝ)) i₀ = t := by simp
  have hother : ∀ i ∈ Finset.univ.erase i₀,
      Real.cos (ω * (t • EuclideanSpace.single i₀ (1 : ℝ)) i) = 1 := fun i hi ↦ by
    simp [Finset.ne_of_mem_erase hi]
  rw [h0, Finset.sum_congr rfl hother, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_sub hd, Nat.cast_one]

/-- Main-diagonal slice formula for `pbeCosineSolution`:
`u((t / √d) • (1, ..., 1)) = d cos (ω t / √d)`. -/
theorem pbeCosineSolution_diagSlice (d : ℕ) (ω t : ℝ) :
    pbeCosineSolution d ω ((t / Real.sqrt d) • ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) =
      (d : ℝ) * Real.cos (ω * t / Real.sqrt d) := by
  have hterm : ∀ j : Fin d,
      Real.cos (ω * ((t / Real.sqrt d) • ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) j) =
        Real.cos (ω * t / Real.sqrt d) := fun j ↦ by
    have hcoord : (∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) j = 1 := by simp
    simp only [PiLp.smul_apply, smul_eq_mul, hcoord, mul_one]
    ring_nf
  rw [pbeCosineSolution_apply, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Twenty-dimensional cube benchmark instantiation for the linear Poisson--Boltzmann equation
with `c = -1`, `ω = 2` on `[-1, 1] ^ 20`, including exact source `-5 ∑ cos (2 x_i)` and exact
axis and diagonal slice formulas. -/
theorem pbeCosineSolution_d20_cube (x : EuclideanSpace ℝ (Fin 20)) (t : ℝ) :
    (Δ (pbeCosineSolution 20 2) x + (-1) * pbeCosineSolution 20 2 x =
        -5 * pbeCosineSolution 20 2 x) ∧
      pbeCosineSolution 20 2 0 = 20 ∧
      pbeCosineSolution 20 2 (t • EuclideanSpace.single (⟨0, by decide⟩ : Fin 20) (1 : ℝ)) =
        Real.cos (2 * t) + 19 ∧
      pbeCosineSolution 20 2
          ((t / Real.sqrt 20) • ∑ i : Fin 20, EuclideanSpace.single i (1 : ℝ)) =
        20 * Real.cos (2 * t / Real.sqrt 20) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := pbeCosineSolution_linearPBE 20 2 (-1) x; linarith
  · norm_num [pbeCosineSolution_zero]
  · rw [pbeCosineSolution_axisSlice (d := 20) (by decide) 2 t]; norm_num
  · rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, pbeCosineSolution_diagSlice]

/-- Hundred-dimensional unit-ball benchmark instantiation for the linear Poisson--Boltzmann
equation with `c = -1`, `ω = 2` on `B(0, 1) ⊂ ℝ ^ 100`, including exact source
`-5 ∑ cos (2 x_i)` and exact axis and diagonal slice formulas. -/
theorem pbeCosineSolution_d100_ball (x : EuclideanSpace ℝ (Fin 100)) (t : ℝ) :
    (x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 100)) 1 →
        Δ (pbeCosineSolution 100 2) x + (-1) * pbeCosineSolution 100 2 x =
          -5 * pbeCosineSolution 100 2 x) ∧
      pbeCosineSolution 100 2 0 = 100 ∧
      pbeCosineSolution 100 2 (t • EuclideanSpace.single (⟨0, by decide⟩ : Fin 100) (1 : ℝ)) =
        Real.cos (2 * t) + 99 ∧
      pbeCosineSolution 100 2
          ((t / Real.sqrt 100) • ∑ i : Fin 100, EuclideanSpace.single i (1 : ℝ)) =
        100 * Real.cos (t / 5) := by
  refine ⟨fun _ ↦ ?_, ?_, ?_, ?_⟩
  · have h := pbeCosineSolution_linearPBE 100 2 (-1) x; linarith
  · norm_num [pbeCosineSolution_zero]
  · rw [pbeCosineSolution_axisSlice (d := 100) (by decide) 2 t]; norm_num
  · rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, pbeCosineSolution_diagSlice]
    have hsq : Real.sqrt ((100 : ℕ) : ℝ) = 10 := by
      rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    congr 2; ring

end LinearPBE

/-! ### Nonlinear Debye--Hückel Poisson--Boltzmann BVP and Uniqueness -/

section NonlinearPBE

/-- Exact quadratic solution `u(x) = α ‖x‖ ^ 2` to the nonlinear Debye--Hückel
Poisson--Boltzmann Dirichlet problem. -/
def nonlinearPBESolution (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := α * ‖x‖ ^ 2

/-- Function-level unfolding of `nonlinearPBESolution`. -/
theorem nonlinearPBESolution_def (d : ℕ) (α : ℝ) :
    nonlinearPBESolution d α = fun x ↦ α * ‖x‖ ^ 2 := (rfl)

/-- Pointwise evaluation of `nonlinearPBESolution`. -/
@[simp, grind =]
theorem nonlinearPBESolution_apply (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlinearPBESolution d α x = α * ‖x‖ ^ 2 := (rfl)

/-- Coordinate sum-of-squares expansion of `nonlinearPBESolution`:
`nonlinearPBESolution d α x = α * ∑ i, (x i) ^ 2`. -/
theorem nonlinearPBESolution_eq_sum_sq (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlinearPBESolution d α x = α * ∑ i : Fin d, (x i) ^ 2 := by
  rw [nonlinearPBESolution_apply, EuclideanSpace.real_norm_sq_eq]

/-- Source term `f(x) = -2 α d + sinh (α ‖x‖ ^ 2)` for the nonlinear Debye--Hückel
Poisson--Boltzmann equation `-Δ u + sinh u = f`. -/
def nonlinearPBESource (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -2 * α * (d : ℝ) + Real.sinh (α * ‖x‖ ^ 2)

/-- Function-level unfolding of `nonlinearPBESource`. -/
theorem nonlinearPBESource_def (d : ℕ) (α : ℝ) :
    nonlinearPBESource d α = fun x ↦ -2 * α * (d : ℝ) + Real.sinh (α * ‖x‖ ^ 2) := (rfl)

/-- Pointwise evaluation of `nonlinearPBESource`. -/
@[simp, grind =]
theorem nonlinearPBESource_apply (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlinearPBESource d α x = -2 * α * (d : ℝ) + Real.sinh (α * ‖x‖ ^ 2) := (rfl)

/-- Coordinate sum-of-squares expansion of `nonlinearPBESource`. -/
theorem nonlinearPBESource_eq_sum_sq (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlinearPBESource d α x = -2 * α * (d : ℝ) + Real.sinh (α * ∑ i : Fin d, (x i) ^ 2) := by
  rw [nonlinearPBESource_apply, EuclideanSpace.real_norm_sq_eq]

/-- `nonlinearPBESolution d α` is globally smooth (`C^∞`). -/
theorem contDiff_nonlinearPBESolution (d : ℕ) (α : ℝ) :
    ContDiff ℝ ⊤ (nonlinearPBESolution d α) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

/-- Exact gradient of `nonlinearPBESolution d α`: `∇ (α ‖·‖ ^ 2) x = (2 * α) • x`. -/
theorem gradient_nonlinearPBESolution (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (nonlinearPBESolution d α) x = (2 * α) • x := by
  have hfun : nonlinearPBESolution d α =
      fun y : EuclideanSpace ℝ (Fin d) ↦ (2 * α) / 2 * ‖y‖ ^ 2 + 0 := by
    ext y; simp only [nonlinearPBESolution_apply]; ring
  rw [hfun]
  exact TauCeti.gradient_mul_norm_sq_add (2 * α) 0 x

/-- Exact Laplacian of `nonlinearPBESolution d α`: `Δ (α ‖·‖ ^ 2) x = 2 α d`. -/
theorem laplacian_nonlinearPBESolution (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (nonlinearPBESolution d α) x = 2 * α * (d : ℝ) := by
  have hsmul : nonlinearPBESolution d α = α • fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 := rfl
  rw [hsmul, laplacian_smul α (contDiff_norm_sq ℝ).contDiffAt, TauCeti.laplacian_norm_sq,
    finrank_euclideanSpace_fin, smul_eq_mul]; ring

/-- `nonlinearPBESolution d α` satisfies the nonlinear Debye--Hückel Poisson--Boltzmann PDE
`-Δ u + sinh u = f` everywhere on `ℝ ^ d`. -/
theorem nonlinearPBESolution_pde (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    -Δ (nonlinearPBESolution d α) x + Real.sinh (nonlinearPBESolution d α x) =
      nonlinearPBESource d α x := by
  rw [laplacian_nonlinearPBESolution, nonlinearPBESolution_apply, nonlinearPBESource_apply]; ring

/-- In positive dimension `1 ≤ d` and positive radius `0 < L`, the frontier of the closed ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) L` equals the nonempty sphere `Metric.sphere 0 L`.
-/
theorem frontier_closedBall_zero_eq_sphere {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) L) = Metric.sphere 0 L ∧
      (frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) L)).Nonempty := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨0, EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1,
    fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h; simp at h0⟩⟩
  rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin d)) hL.ne']
  exact ⟨rfl, NormedSpace.sphere_nonempty.mpr hL.le⟩

/-- On the boundary sphere `frontier (Metric.closedBall 0 L)` (`0 < L`, `1 ≤ d`),
`nonlinearPBESolution d α` takes the constant Dirichlet value `α * L ^ 2`. -/
theorem nonlinearPBESolution_eq_on_frontier {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (α : ℝ) :
    ∀ x ∈ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) L),
      nonlinearPBESolution d α x = α * L ^ 2 := by
  intro x hx
  rw [(frontier_closedBall_zero_eq_sphere hd hL).1, mem_sphere_zero_iff_norm] at hx
  rw [nonlinearPBESolution_apply, hx]

/-- Ten-dimensional unit-ball benchmark instantiation (`d = 10`, `L = 1`, `α = 2`) for the
nonlinear Debye--Hückel Poisson--Boltzmann BVP. -/
theorem nonlinearPBESolution_d10_benchmark (x : EuclideanSpace ℝ (Fin 10)) (t : ℝ) :
    (-Δ (nonlinearPBESolution 10 2) x + Real.sinh (nonlinearPBESolution 10 2 x) =
        -40 + Real.sinh (2 * ‖x‖ ^ 2)) ∧
      (x ∈ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) 1) →
        nonlinearPBESolution 10 2 x = 2) ∧
      nonlinearPBESolution 10 2 (t • EuclideanSpace.single (⟨0, by decide⟩ : Fin 10) (1 : ℝ)) =
        2 * t ^ 2 ∧
      nonlinearPBESolution 10 2 (t • ∑ i : Fin 10, EuclideanSpace.single i (1 : ℝ)) =
        20 * t ^ 2 := by
  refine ⟨?_, fun hx ↦ ?_, ?_, ?_⟩
  · rw [nonlinearPBESolution_pde, nonlinearPBESource_apply]; norm_num
  · simpa using nonlinearPBESolution_eq_on_frontier (d := 10) (by decide) one_pos 2 x hx
  · rw [nonlinearPBESolution_apply, norm_smul, Real.norm_eq_abs, PiLp.norm_single]; simp [sq_abs]
  · rw [nonlinearPBESolution_eq_sum_sq]
    have hcoord : ∀ j : Fin 10, (t • ∑ i : Fin 10, EuclideanSpace.single i (1 : ℝ)) j = t :=
      fun j ↦ by simp
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j]]; simp; ring

private lemma le_on_closure_of_nonlinearPBE {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_open : IsOpen D) (hD_bdd : IsBounded D)
    {u₁ u₂ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁_cont : ContinuousOn u₁ (closure D)) (hu₂_cont : ContinuousOn u₂ (closure D))
    (hu₁_c2 : ContDiffOn ℝ 2 u₁ D) (hu₂_c2 : ContDiffOn ℝ 2 u₂ D)
    (hbdry : ∀ x ∈ frontier D, u₁ x ≤ u₂ x)
    (hpde₁ : ∀ x ∈ D, -Δ u₁ x + Real.sinh (u₁ x) = f x)
    (hpde₂ : ∀ x ∈ D, -Δ u₂ x + Real.sinh (u₂ x) = f x) :
    ∀ x ∈ closure D, u₁ x ≤ u₂ x := by
  intro y hy
  by_contra! hlt
  let w : EuclideanSpace ℝ (Fin d) → ℝ := u₁ - u₂
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ :=
    hD_bdd.isCompact_closure.exists_isMaxOn ⟨y, hy⟩ (hu₁_cont.sub hu₂_cont)
  have hw_pos : 0 < w x₀ := lt_of_lt_of_le (sub_pos.mpr hlt) (hx₀_max hy)
  have hx₀_not_fr : x₀ ∉ frontier D := fun hfr ↦ by
    have hle : w x₀ ≤ 0 := sub_nonpos.mpr (hbdry x₀ hfr); linarith
  have hx₀_in_D : x₀ ∈ D := by
    rw [hD_open.frontier_eq] at hx₀_not_fr
    exact by_contra fun hnot ↦ hx₀_not_fr ⟨hx₀_cl, hnot⟩
  have hD_nhds : D ∈ 𝓝 x₀ := hD_open.mem_nhds hx₀_in_D
  have hloc : IsLocalMax w x₀ :=
    Filter.mem_of_superset hD_nhds fun z hz ↦ hx₀_max (subset_closure hz)
  have hu₁_cd : ContDiffAt ℝ 2 u₁ x₀ := hu₁_c2.contDiffAt hD_nhds
  have hu₂_cd : ContDiffAt ℝ 2 u₂ x₀ := hu₂_c2.contDiffAt hD_nhds
  have hw_lap : Δ w x₀ ≤ 0 := TauCeti.laplacian_nonpos_of_isLocalMax (hu₁_cd.sub hu₂_cd) hloc
  rw [hu₁_cd.laplacian_sub hu₂_cd] at hw_lap
  have hpde_eq : -Δ u₁ x₀ + Real.sinh (u₁ x₀) = -Δ u₂ x₀ + Real.sinh (u₂ x₀) :=
    (hpde₁ x₀ hx₀_in_D).trans (hpde₂ x₀ hx₀_in_D).symm
  have hsinh_le : Real.sinh (u₁ x₀) ≤ Real.sinh (u₂ x₀) := by linarith
  exact (Real.sinh_strictMono (sub_pos.mp hw_pos)).not_ge hsinh_le

/-- **Classical uniqueness theorem for the nonlinear Debye--Hückel Poisson--Boltzmann BVP.**
On any bounded open domain `D ⊆ EuclideanSpace ℝ (Fin d)`, if `u₁, u₂ ∈ C(closure D)` are `C^2`
on `D`, agree on `frontier D`, and both solve `-Δ u + sinh u = f` on `D`, then `u₁ = u₂`
throughout `closure D`. -/
theorem nonlinearPBE_unique_on_bounded_open {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_open : IsOpen D) (hD_bdd : IsBounded D)
    {u₁ u₂ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁_cont : ContinuousOn u₁ (closure D)) (hu₂_cont : ContinuousOn u₂ (closure D))
    (hu₁_c2 : ContDiffOn ℝ 2 u₁ D) (hu₂_c2 : ContDiffOn ℝ 2 u₂ D)
    (hbdry : ∀ x ∈ frontier D, u₁ x = u₂ x)
    (hpde₁ : ∀ x ∈ D, -Δ u₁ x + Real.sinh (u₁ x) = f x)
    (hpde₂ : ∀ x ∈ D, -Δ u₂ x + Real.sinh (u₂ x) = f x) :
    ∀ x ∈ closure D, u₁ x = u₂ x :=
  fun x hx ↦ le_antisymm
    (le_on_closure_of_nonlinearPBE hD_open hD_bdd hu₁_cont hu₂_cont hu₁_c2 hu₂_c2
      (fun y hy ↦ (hbdry y hy).le) hpde₁ hpde₂ x hx)
    (le_on_closure_of_nonlinearPBE hD_open hD_bdd hu₂_cont hu₁_cont hu₂_c2 hu₁_c2
      (fun y hy ↦ (hbdry y hy).symm.le) hpde₂ hpde₁ x hx)

/-- Uniqueness of the benchmark solution `nonlinearPBESolution d α` on the closed ball
`Metric.closedBall 0 L` (`0 < L`) among all classical `C(closedBall) ∩ C^2(ball)` solutions. -/
theorem nonlinearPBESolution_unique_on_closedBall {d : ℕ} {L : ℝ} (hL : 0 < L) (α : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall 0 L))
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.ball 0 L))
    (hbdry : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) L, u x = α * L ^ 2)
    (hpde : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) L,
      -Δ u x + Real.sinh (u x) = nonlinearPBESource d α x) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) L,
      u x = nonlinearPBESolution d α x := by
  have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) L) = Metric.closedBall 0 L :=
    closure_ball 0 hL.ne'
  have hfr : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) L) = Metric.sphere 0 L :=
    frontier_ball 0 hL.ne'
  have hsol_cont : ContinuousOn (nonlinearPBESolution d α)
      (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) L)) :=
    (contDiff_nonlinearPBESolution d α).continuous.continuousOn
  have hsol_c2 : ContDiffOn ℝ 2 (nonlinearPBESolution d α) (Metric.ball 0 L) :=
    (contDiff_nonlinearPBESolution d α).contDiffOn.of_le le_top
  intro x hx
  refine nonlinearPBE_unique_on_bounded_open isOpen_ball isBounded_ball
    (hcl ▸ hu_cont) hsol_cont hu_c2 hsol_c2 (fun y hy ↦ ?_) hpde
    (fun y _ ↦ nonlinearPBESolution_pde d α y) x (hcl ▸ hx)
  rw [hfr, mem_sphere_zero_iff_norm] at hy
  rw [hbdry y (by simpa [mem_sphere_zero_iff_norm] using hy), nonlinearPBESolution_apply, hy]

end NonlinearPBE

/-! ### Cube Dirichlet Laplacian Eigenvalue Problem and Spectral Erratum -/

section CubeDirichletSpectrum

/-- The open symmetric cube `(-L, L) ^ d` in `EuclideanSpace ℝ (Fin d)`. -/
def openSymmetricCube (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.PDE.openBox (fun _ : Fin d ↦ -L) (fun _ ↦ L) : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional expansion of `openSymmetricCube`. -/
theorem openSymmetricCube_def (d : ℕ) (L : ℝ) : openSymmetricCube d L =
    (TauCeti.PDE.openBox (fun _ : Fin d ↦ -L) (fun _ ↦ L) :
      Set (EuclideanSpace ℝ (Fin d))) := (rfl)

/-- Membership characterization of `openSymmetricCube d L`. -/
@[simp, grind =]
theorem mem_openSymmetricCube_iff (d : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ openSymmetricCube d L ↔ ∀ i : Fin d, -L < x i ∧ x i < L :=
  TauCeti.PDE.mem_openBox_iff _ _ x

/-- The open positive cube `(0, L) ^ d` in `EuclideanSpace ℝ (Fin d)`. -/
def openUnitCube (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ L) : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional expansion of `openUnitCube`. -/
theorem openUnitCube_def (d : ℕ) (L : ℝ) : openUnitCube d L =
    (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ L) :
      Set (EuclideanSpace ℝ (Fin d))) := (rfl)

/-- Membership characterization of `openUnitCube d L`. -/
@[simp, grind =]
theorem mem_openUnitCube_iff (d : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ openUnitCube d L ↔ ∀ i : Fin d, 0 < x i ∧ x i < L :=
  TauCeti.PDE.mem_openBox_iff _ _ x

/-- Product sine mode `∏ i, Real.sin (π * x i / L)` on `EuclideanSpace ℝ (Fin d)`.
This is the positive Dirichlet ground state on `(0, L) ^ d`, and a sign-changing excited mode
on `(-L, L) ^ d`. -/
def cubeSineMode (d : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, Real.sin (Real.pi * x i / L)

/-- Function-level unfolding of `cubeSineMode`. -/
theorem cubeSineMode_def (d : ℕ) (L : ℝ) :
    cubeSineMode d L = fun x ↦ ∏ i : Fin d, Real.sin (Real.pi * x i / L) := (rfl)

/-- Pointwise evaluation of `cubeSineMode`. -/
@[simp, grind =]
theorem cubeSineMode_apply (d : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cubeSineMode d L x = ∏ i : Fin d, Real.sin (Real.pi * x i / L) := (rfl)

/-- Product cosine mode `∏ i, Real.cos (π * x i / (2 * L))` on `EuclideanSpace ℝ (Fin d)`.
This is the strictly positive Dirichlet ground-state eigenfunction on `(-L, L) ^ d`. -/
def cubeCosineGroundState (d : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, Real.cos (Real.pi * x i / (2 * L))

/-- Function-level unfolding of `cubeCosineGroundState`. -/
theorem cubeCosineGroundState_def (d : ℕ) (L : ℝ) :
    cubeCosineGroundState d L = fun x ↦ ∏ i : Fin d, Real.cos (Real.pi * x i / (2 * L)) := (rfl)

/-- Pointwise evaluation of `cubeCosineGroundState`. -/
@[simp, grind =]
theorem cubeCosineGroundState_apply (d : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cubeCosineGroundState d L x = ∏ i : Fin d, Real.cos (Real.pi * x i / (2 * L)) := (rfl)

private lemma cubeSineMode_eq_boxSineMode (d : ℕ) (L : ℝ) :
    cubeSineMode d L = TauCeti.PDE.boxSineMode (fun _ ↦ 0) (fun _ ↦ L) (fun _ ↦ 1) := by
  ext x; simp [cubeSineMode_apply, TauCeti.PDE.boxSineMode_apply]

private lemma cubeCosineGroundState_eq_boxSineMode (d : ℕ) {L : ℝ} (hL : L ≠ 0) :
    cubeCosineGroundState d L =
      TauCeti.PDE.boxSineMode (fun _ ↦ -L) (fun _ ↦ L) (fun _ ↦ 1) := by
  ext x
  simp only [cubeCosineGroundState_apply, TauCeti.PDE.boxSineMode_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have harg : ((1 : ℕ) : ℝ) * Real.pi * (x i - -L) / (L - -L) =
      Real.pi * x i / (2 * L) + Real.pi / 2 := by
    field_simp [hL]; ring
  rw [harg, Real.sin_add_pi_div_two]

/-- `cubeSineMode d L` is globally smooth (`C^∞`). -/
theorem contDiff_cubeSineMode (d : ℕ) (L : ℝ) : ContDiff ℝ ⊤ (cubeSineMode d L) := by
  rw [cubeSineMode_eq_boxSineMode]; exact TauCeti.PDE.contDiff_boxSineMode _ _ _

/-- `cubeCosineGroundState d L` is globally smooth (`C^∞`). -/
theorem contDiff_cubeCosineGroundState (d : ℕ) (L : ℝ) :
    ContDiff ℝ ⊤ (cubeCosineGroundState d L) := by
  rw [cubeCosineGroundState_def]
  exact contDiff_prod fun i _ ↦ Real.contDiff_cos.comp
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).div_const (2 * L))

/-- `cubeSineMode d L` vanishes identically on `frontier (openSymmetricCube d L)` when `0 < L`. -/
theorem cubeSineMode_eq_zero_on_frontier (d : ℕ) {L : ℝ} (hL : 0 < L) :
    ∀ x ∈ frontier (openSymmetricCube d L), cubeSineMode d L x = 0 := by
  intro x hx
  rw [openSymmetricCube_def] at hx
  obtain ⟨i, hxi | hxi⟩ := TauCeti.PDE.mem_frontier_openBox_exists_eq (fun _ ↦ -L) (fun _ ↦ L) hx
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hxi, mul_neg, neg_div, mul_div_cancel_right₀ _ hL.ne', Real.sin_neg, Real.sin_pi, neg_zero]
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hxi, mul_div_cancel_right₀ _ hL.ne', Real.sin_pi]

/-- `cubeSineMode d L` vanishes identically on `frontier (openUnitCube d L)` when `0 < L`. -/
theorem cubeSineMode_eq_zero_on_unitCube_frontier (d : ℕ) {L : ℝ} (hL : 0 < L) :
    ∀ x ∈ frontier (openUnitCube d L), cubeSineMode d L x = 0 := by
  intro x hx
  rw [openUnitCube_def] at hx
  rw [cubeSineMode_eq_boxSineMode]
  exact TauCeti.PDE.boxSineMode_eq_zero_on_frontier (fun _ ↦ hL) (fun _ ↦ 1) hx

/-- `cubeCosineGroundState d L` vanishes identically on `frontier (openSymmetricCube d L)` when
`0 < L`. -/
theorem cubeCosineGroundState_eq_zero_on_frontier (d : ℕ) {L : ℝ} (hL : 0 < L) :
    ∀ x ∈ frontier (openSymmetricCube d L), cubeCosineGroundState d L x = 0 := by
  intro x hx
  rw [openSymmetricCube_def] at hx
  rw [cubeCosineGroundState_eq_boxSineMode d hL.ne']
  exact TauCeti.PDE.boxSineMode_eq_zero_on_frontier (fun _ ↦ by linarith) (fun _ ↦ 1) hx

/-- At the origin, `cubeSineMode d L 0 = 0` whenever `1 ≤ d`, whereas
`cubeCosineGroundState d L 0 = 1`. -/
theorem cubeSineMode_zero_and_cubeCosineGroundState_zero {d : ℕ} (hd : 1 ≤ d) (L : ℝ) :
    cubeSineMode d L 0 = 0 ∧ cubeCosineGroundState d L 0 = 1 :=
  ⟨Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (by simp),
    by simp [cubeCosineGroundState_apply]⟩

/-- `cubeCosineGroundState d L` is strictly positive throughout `openSymmetricCube d L` for
`0 < L`. -/
theorem cubeCosineGroundState_pos (d : ℕ) {L : ℝ} (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openSymmetricCube d L) :
    0 < cubeCosineGroundState d L x := by
  rw [mem_openSymmetricCube_iff] at hx
  rw [cubeCosineGroundState_apply]
  refine Finset.prod_pos fun i _ ↦ Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have : -(Real.pi / 2) = Real.pi * (-L) / (2 * L) := by field_simp [hL.ne']
    rw [this]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hx i).1 Real.pi_pos) (by positivity)
  · have : Real.pi / 2 = Real.pi * L / (2 * L) := by field_simp [hL.ne']
    rw [this]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hx i).2 Real.pi_pos) (by positivity)

/-- On `openSymmetricCube d L` (`0 < L`), `cubeSineMode d L` is nonzero at `(L / 2, ..., L / 2)`
(and also belongs to `openUnitCube d L`), and for `1 ≤ d` it changes sign on
`openSymmetricCube d L`. -/
theorem cubeSineMode_ne_zero_and_sign_change {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    let xPlus : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ L / 2)
    let xMinus : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ if i = ⟨0, hd⟩ then -(L / 2) else L / 2)
    xPlus ∈ openSymmetricCube d L ∧ xPlus ∈ openUnitCube d L ∧ cubeSineMode d L xPlus = 1 ∧
      xMinus ∈ openSymmetricCube d L ∧ cubeSineMode d L xMinus = -1 := by
  intro xPlus xMinus
  have hxP_sym : xPlus ∈ openSymmetricCube d L := (mem_openSymmetricCube_iff d L xPlus).2 fun _ ↦ by
    change -L < L / 2 ∧ L / 2 < L; constructor <;> linarith
  have hxP_unit : xPlus ∈ openUnitCube d L := (mem_openUnitCube_iff d L xPlus).2 fun _ ↦ by
    change 0 < L / 2 ∧ L / 2 < L; constructor <;> linarith
  have hxP_val : cubeSineMode d L xPlus = 1 := by
    rw [cubeSineMode_apply]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    change Real.sin (Real.pi * (L / 2) / L) = 1
    rw [show Real.pi * (L / 2) / L = Real.pi / 2 by field_simp [hL.ne'], Real.sin_pi_div_two]
  have hxM_sym : xMinus ∈ openSymmetricCube d L :=
    (mem_openSymmetricCube_iff d L xMinus).2 fun i ↦ by
      change -L < (if i = ⟨0, hd⟩ then -(L / 2) else L / 2) ∧
        (if i = ⟨0, hd⟩ then -(L / 2) else L / 2) < L
      split_ifs <;> constructor <;> linarith
  have hxM_val : cubeSineMode d L xMinus = -1 := by
    let i₀ : Fin d := ⟨0, hd⟩
    rw [cubeSineMode_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have h0 : Real.sin (Real.pi * xMinus i₀ / L) = -1 := by
      change Real.sin (Real.pi * (if i₀ = i₀ then -(L / 2) else L / 2) / L) = -1
      rw [ite_eq_left rfl, show Real.pi * (-(L / 2)) / L = -(Real.pi / 2) by field_simp [hL.ne'],
        Real.sin_neg, Real.sin_pi_div_two]
    have hrest : ∀ i ∈ Finset.univ.erase i₀, Real.sin (Real.pi * xMinus i / L) = 1 := fun i hi ↦ by
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      change Real.sin (Real.pi * (if i = i₀ then -(L / 2) else L / 2) / L) = 1
      rw [ite_eq_right hne, show Real.pi * (L / 2) / L = Real.pi / 2 by field_simp [hL.ne'],
        Real.sin_pi_div_two]
    rw [h0, Finset.prod_eq_one hrest, mul_one]
  exact ⟨hxP_sym, hxP_unit, hxP_val, hxM_sym, hxM_val⟩

/-- Both `cubeSineMode d L` and `cubeCosineGroundState d L` are non-identically zero on
`openSymmetricCube d L` for `0 < L`. -/
theorem cubeModes_nonvanishing (d : ℕ) {L : ℝ} (hL : 0 < L) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ openSymmetricCube d L ∧
      cubeCosineGroundState d L 0 = 1 ∧
      (WithLp.toLp 2 (fun _ : Fin d ↦ L / 2)) ∈ openSymmetricCube d L ∧
      cubeSineMode d L (WithLp.toLp 2 (fun _ : Fin d ↦ L / 2)) = 1 := by
  refine ⟨(mem_openSymmetricCube_iff d L 0).2 fun _ ↦ ⟨neg_lt_zero.mpr hL, hL⟩,
    by simp [cubeCosineGroundState_apply],
    (mem_openSymmetricCube_iff d L _).2 fun _ ↦ ⟨by linarith, by linarith⟩, ?_⟩
  rw [cubeSineMode_apply]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  change Real.sin (Real.pi * (L / 2) / L) = 1
  rw [show Real.pi * (L / 2) / L = Real.pi / 2 by field_simp [hL.ne'], Real.sin_pi_div_two]

/-- Exact eigenvalue identity for `cubeSineMode d L`:
`-Δ (cubeSineMode d L) x = d * (π / L) ^ 2 * cubeSineMode d L x` everywhere. -/
theorem laplacian_cubeSineMode (d : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    -Δ (cubeSineMode d L) x = (d : ℝ) * (Real.pi / L) ^ 2 * cubeSineMode d L x := by
  rw [cubeSineMode_eq_boxSineMode, TauCeti.PDE.laplacian_boxSineMode]
  simp only [Nat.cast_one, one_mul, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Exact eigenvalue identity for `cubeCosineGroundState d L` (`L ≠ 0`):
`-Δ (cubeCosineGroundState d L) x = d * (π / (2 * L)) ^ 2 * cubeCosineGroundState d L x`
everywhere. -/
theorem laplacian_cubeCosineGroundState (d : ℕ) {L : ℝ} (hL : L ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    -Δ (cubeCosineGroundState d L) x =
      (d : ℝ) * (Real.pi / (2 * L)) ^ 2 * cubeCosineGroundState d L x := by
  rw [cubeCosineGroundState_eq_boxSineMode d hL, TauCeti.PDE.laplacian_boxSineMode]
  simp only [Nat.cast_one, one_mul, sub_neg_eq_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show L + L = 2 * L by ring]
  ring

/-- The ground eigenvalue `d * (π / (2 * L)) ^ 2` on `(-L, L) ^ d` equals one quarter of
`d * (π / L) ^ 2`, and is strictly smaller whenever `1 ≤ d` and `0 < L`. -/
theorem cubeDirichletGroundEigenvalue_lt {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    (d : ℝ) * (Real.pi / (2 * L)) ^ 2 = (1 / 4 : ℝ) * ((d : ℝ) * (Real.pi / L) ^ 2) ∧
      (d : ℝ) * (Real.pi / (2 * L)) ^ 2 < (d : ℝ) * (Real.pi / L) ^ 2 := by
  have heq : (d : ℝ) * (Real.pi / (2 * L)) ^ 2 = (1 / 4 : ℝ) * ((d : ℝ) * (Real.pi / L) ^ 2) := by
    ring
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpos : 0 < (d : ℝ) * (Real.pi / L) ^ 2 := by positivity
  exact ⟨heq, by linarith⟩

private lemma le_boxDirichletEigenvalue_of_classical {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {lam : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u (TauCeti.PDE.openBox a b))
    (huc : ContinuousOn u (closure (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (hu0 : ∀ x ∈ frontier (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d))), u x = 0)
    (hune : ∃ x ∈ (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d))), u x ≠ 0)
    (hlap : ∀ x ∈ (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d))), -Δ u x = lam * u x) :
    ∑ i : Fin d, (Real.pi / (b i - a i)) ^ 2 ≤ lam := by
  let Ω := TauCeti.PDE.openBox a b
  have hΔ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), Δ u x = -lam * u x := fun x hx ↦ by
    linarith [hlap x hx]
  obtain ⟨U, hUval, hUeq⟩ := TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
    (mu := volume) (TauCeti.PDE.isBounded_openBox a b) hu huc hu0 hΔ
  obtain ⟨x₀, hx₀, hux₀⟩ := hune
  have hUne : U ≠ 0 := by
    intro hU0
    have hval0 : TauCeti.W1p.value (U : TauCeti.W1p volume Ω 2) = 0 := by
      rw [← TauCeti.W1p0.valueL_apply, hU0, map_zero]
    have hae0 : u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
      filter_upwards [hUval,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x h1 h2
      rw [← h1, hval0, h2]
    exact hux₀ (Measure.eqOn_open_of_ae_eq (μ := volume) hae0 Ω.isOpen
      (huc.mono subset_closure) continuousOn_const hx₀)
  exact (TauCeti.PDE.isLeast_isDirichletEigenvalue_laplacian_openBox hab).2
    ((TauCeti.PDE.isDirichletEigenvalue_iff _).2 ⟨U, hUne, hUeq⟩)

/-- **Sharp spectral lower bound on `(-L, L) ^ d` (for classical `C^2(int) ∩ C(closure)` pairs).**
Every classical Dirichlet eigenpair `(lam, u)` on `openSymmetricCube d L` (`0 < L`) satisfies
`d * (π / (2 * L)) ^ 2 ≤ lam`. -/
theorem le_cubeDirichletGroundEigenvalue_of_contDiffOn {d : ℕ} {L : ℝ} (hL : 0 < L)
    {lam : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u (openSymmetricCube d L))
    (huc : ContinuousOn u (closure (openSymmetricCube d L)))
    (hu0 : ∀ x ∈ frontier (openSymmetricCube d L), u x = 0)
    (hune : ∃ x ∈ openSymmetricCube d L, u x ≠ 0)
    (hlap : ∀ x ∈ openSymmetricCube d L, -Δ u x = lam * u x) :
    (d : ℝ) * (Real.pi / (2 * L)) ^ 2 ≤ lam := by
  rw [openSymmetricCube_def] at hu huc hu0 hune hlap
  have hle := le_boxDirichletEigenvalue_of_classical
    (a := fun _ : Fin d ↦ -L) (b := fun _ ↦ L) (fun _ ↦ by linarith)
    hu huc hu0 hune hlap
  simpa [sub_neg_eq_add, show L + L = 2 * L by ring] using hle

/-- **Sharp spectral lower bound on `(-L, L) ^ d`.** Every classical `C^2` Dirichlet eigenpair
`(lam, u)` on `openSymmetricCube d L` (`0 < L`) satisfies `d * (π / (2 * L)) ^ 2 ≤ lam`. -/
theorem le_cubeDirichletGroundEigenvalue {d : ℕ} {L : ℝ} (hL : 0 < L)
    {lam : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hu0 : ∀ x ∈ frontier (openSymmetricCube d L), u x = 0)
    (hune : ∃ x ∈ openSymmetricCube d L, u x ≠ 0)
    (hlap : ∀ x ∈ openSymmetricCube d L, -Δ u x = lam * u x) :
    (d : ℝ) * (Real.pi / (2 * L)) ^ 2 ≤ lam :=
  le_cubeDirichletGroundEigenvalue_of_contDiffOn hL hu.contDiffOn
    hu.continuous.continuousOn hu0 hune hlap

/-- **Sharp spectral lower bound on `(0, L) ^ d`.** Every classical `C^2` Dirichlet eigenpair
`(lam, u)` on `openUnitCube d L` (`0 < L`) satisfies `d * (π / L) ^ 2 ≤ lam`. -/
theorem le_unitCubeDirichletGroundEigenvalue {d : ℕ} {L : ℝ} (hL : 0 < L)
    {lam : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hu0 : ∀ x ∈ frontier (openUnitCube d L), u x = 0)
    (hune : ∃ x ∈ openUnitCube d L, u x ≠ 0)
    (hlap : ∀ x ∈ openUnitCube d L, -Δ u x = lam * u x) :
    (d : ℝ) * (Real.pi / L) ^ 2 ≤ lam := by
  rw [openUnitCube_def] at hu0 hune hlap
  have hle := le_boxDirichletEigenvalue_of_classical
    (a := fun _ : Fin d ↦ (0 : ℝ)) (b := fun _ ↦ L) (fun _ ↦ hL)
    hu.contDiffOn hu.continuous.continuousOn hu0 hune hlap
  simpa using hle

/-- **Counterexample on the 10-dimensional symmetric cube `[-1, 1] ^ 10` (`d = 10`, `L = 1`)**:
`cubeCosineGroundState 10 1` is a smooth, strictly positive Dirichlet eigenfunction on
`openSymmetricCube 10 1` with eigenvalue `(5 / 2 : ℝ) * π ^ 2 < 10 * π ^ 2`, and `(5 / 2) * π ^ 2`
is the sharp lower bound over all classical `C^2` Dirichlet eigenpairs on `[-1, 1] ^ 10`. -/
theorem erratum_cube_dirichlet_lowest_eigenvalue_d10 :
    ContDiff ℝ ⊤ (cubeCosineGroundState 10 1) ∧
      (∀ x ∈ frontier (openSymmetricCube 10 1), cubeCosineGroundState 10 1 x = 0) ∧
      (∀ x ∈ openSymmetricCube 10 1, 0 < cubeCosineGroundState 10 1 x) ∧
      cubeCosineGroundState 10 1 0 = 1 ∧
      (∀ x, -Δ (cubeCosineGroundState 10 1) x =
        ((5 / 2 : ℝ) * Real.pi ^ 2) * cubeCosineGroundState 10 1 x) ∧
      (5 / 2 : ℝ) * Real.pi ^ 2 < 10 * Real.pi ^ 2 ∧
      (∀ (lam : ℝ) (u : EuclideanSpace ℝ (Fin 10) → ℝ), ContDiff ℝ 2 u →
        (∀ x ∈ frontier (openSymmetricCube 10 1), u x = 0) →
        (∃ x ∈ openSymmetricCube 10 1, u x ≠ 0) →
        (∀ x ∈ openSymmetricCube 10 1, -Δ u x = lam * u x) →
        (5 / 2 : ℝ) * Real.pi ^ 2 ≤ lam) := by
  have hpi : (5 / 2 : ℝ) * Real.pi ^ 2 = (10 : ℕ) * (Real.pi / (2 * 1)) ^ 2 := by ring
  refine ⟨contDiff_cubeCosineGroundState 10 1,
    cubeCosineGroundState_eq_zero_on_frontier 10 one_pos,
    fun x hx ↦ cubeCosineGroundState_pos 10 one_pos hx,
    by simp [cubeCosineGroundState_apply],
    fun x ↦ ?_, ?_, fun lam u hu hu0 hune hlap ↦ ?_⟩
  · simpa [hpi] using laplacian_cubeCosineGroundState 10 one_ne_zero x
  · have hlt := (cubeDirichletGroundEigenvalue_lt (d := 10) (by decide) one_pos).2
    linarith
  · rw [hpi]
    exact le_cubeDirichletGroundEigenvalue one_pos hu hu0 hune hlap

end CubeDirichletSpectrum

/-! ### Non-Self-Adjoint Fokker--Planck Eigenvalue Problem and Decay Mollifier -/

section FokkerPlanck

/-- Fokker--Planck eigenvalue operator in divergence form:
`L' ψ(x) = -Δ ψ(x) - ∇ · (ψ ∇ W)(x) + c ψ(x)`. -/
def fokkerPlanckEigOp {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Δ ψ x - MeasureTheory.fderivDivergence (fun y ↦ ψ y • gradient W y) x + c * ψ x

/-- Definitional expansion of `fokkerPlanckEigOp`. -/
theorem fokkerPlanckEigOp_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fokkerPlanckEigOp W c ψ =
      fun x ↦ -Δ ψ x - MeasureTheory.fderivDivergence (fun y ↦ ψ y • gradient W y) x +
        c * ψ x := (rfl)

/-- Pointwise evaluation of `fokkerPlanckEigOp`. -/
@[simp, grind =]
theorem fokkerPlanckEigOp_apply {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckEigOp W c ψ x =
      -Δ ψ x - MeasureTheory.fderivDivergence (fun y ↦ ψ y • gradient W y) x + c * ψ x := (rfl)

/-- Expanded Fokker--Planck eigenvalue operator:
`-Δ ψ(x) - ⟪∇ W(x), ∇ ψ(x)⟫ - Δ W(x) ψ(x) + c ψ(x)`. -/
def fokkerPlanckExpandedOp {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Δ ψ x - ⟪gradient W x, gradient ψ x⟫_ℝ - Δ W x * ψ x + c * ψ x

/-- Definitional expansion of `fokkerPlanckExpandedOp`. -/
theorem fokkerPlanckExpandedOp_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fokkerPlanckExpandedOp W c ψ =
      fun x ↦ -Δ ψ x - ⟪gradient W x, gradient ψ x⟫_ℝ - Δ W x * ψ x + c * ψ x := (rfl)

/-- Pointwise evaluation of `fokkerPlanckExpandedOp`. -/
@[simp, grind =]
theorem fokkerPlanckExpandedOp_apply {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckExpandedOp W c ψ x =
      -Δ ψ x - ⟪gradient W x, gradient ψ x⟫_ℝ - Δ W x * ψ x + c * ψ x := (rfl)

/-- Equivalence between divergence-form `fokkerPlanckEigOp` and expanded form
`fokkerPlanckExpandedOp` for `W ∈ C^2` and `ψ ∈ C^1`. -/
theorem fokkerPlanckEigOp_eq_expanded {d : ℕ} {W ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hW : ContDiff ℝ 2 W) (hψ : ContDiff ℝ 1 ψ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckEigOp W c ψ x = fokkerPlanckExpandedOp W c ψ x := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hW_grad : ContDiff ℝ 1 (gradient W) := hW.gradient_right (m := 1) (by norm_num)
  have hW_fderiv2 : DifferentiableAt ℝ (fderiv ℝ W) x :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hdiv_prod :
      MeasureTheory.fderivDivergence (fun y ↦ ψ y • gradient W y) x =
        ⟪gradient W x, gradient ψ x⟫_ℝ + Δ W x * ψ x := by
    rw [MeasureTheory.fderivDivergence_apply]
    have hterm : ∀ j : Fin d,
        fderiv ℝ (fun y ↦ (ψ y • gradient W y) j) x (EuclideanSpace.single j 1) =
          gradient W x j * gradient ψ x j +
            ψ x * fderiv ℝ (fun y ↦ fderiv ℝ W y (e j)) x (e j) := fun j ↦ by
      let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hψd : DifferentiableAt ℝ ψ x := hψ.differentiable one_ne_zero x
      have hWjd : DifferentiableAt ℝ (fun y ↦ gradient W y j) x :=
        (pj.contDiff.comp hW_grad).differentiable one_ne_zero x
      have hmul := fderiv_mul hψd hWjd
      have hfun_eq : (fun y ↦ (ψ y • gradient W y) j) = ψ * (fun y ↦ gradient W y j) := by
        ext y; simp
      have hgrad_eq : (fun y ↦ gradient W y j) = fun y ↦ fderiv ℝ W y (e j) := by
        ext y
        have hi : ⟪gradient W y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = gradient W y j := by
          rw [EuclideanSpace.inner_single_right]; simp
        rw [← hi, inner_gradient_left]
        simp [e, EuclideanSpace.basisFun_apply]
      have hψ_single : fderiv ℝ ψ x (EuclideanSpace.single j 1) = gradient ψ x j := by
        rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
      rw [hfun_eq, hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        hψ_single, hgrad_eq]
      simp only [e, EuclideanSpace.basisFun_apply]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hW_fderiv2]
    have hinner : ∑ j : Fin d, gradient W x j * gradient ψ x j =
        ⟪gradient W x, gradient ψ x⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [mul_comm]
    rw [hinner]; ring
  rw [fokkerPlanckEigOp_apply, fokkerPlanckExpandedOp_apply, hdiv_prod]; ring

/-- Canonical Fokker--Planck ground state `ψ(x) = exp (-W(x))`. -/
def fokkerPlanckGroundState {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-W x)

/-- Function-level unfolding of `fokkerPlanckGroundState`. -/
theorem fokkerPlanckGroundState_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ) :
    fokkerPlanckGroundState W = fun x ↦ Real.exp (-W x) := (rfl)

/-- Pointwise evaluation of `fokkerPlanckGroundState`. -/
@[simp, grind =]
theorem fokkerPlanckGroundState_apply {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckGroundState W x = Real.exp (-W x) := (rfl)

/-- `fokkerPlanckGroundState W` inherits `ContDiff ℝ k` regularity from `W`. -/
theorem contDiff_fokkerPlanckGroundState {d : ℕ} {k : WithTop ℕ∞}
    {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW : ContDiff ℝ k W) :
    ContDiff ℝ k (fokkerPlanckGroundState W) :=
  Real.contDiff_exp.comp hW.neg

/-- `fokkerPlanckGroundState W` is strictly positive everywhere. -/
theorem fokkerPlanckGroundState_pos {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < fokkerPlanckGroundState W x :=
  Real.exp_pos _

private lemma hasDerivAt_exp_neg_mul (b s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-b * t)) (-b * Real.exp (-b * s)) s :=
  ((Real.hasDerivAt_exp (-b * s)).comp s
    (((hasDerivAt_id' s).const_mul (-b)).congr_deriv (mul_one (-b)))).congr_deriv (by ring)

private lemma deriv_exp_neg_mul (b s : ℝ) :
    deriv (fun t : ℝ ↦ Real.exp (-b * t)) s = -b * Real.exp (-b * s) :=
  (hasDerivAt_exp_neg_mul b s).deriv

private lemma deriv_deriv_exp_neg_mul (b s : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.exp (-b * t))) s = b ^ 2 * Real.exp (-b * s) := by
  rw [show deriv (fun t : ℝ ↦ Real.exp (-b * t)) = fun t ↦ -b * Real.exp (-b * t) from
    funext (deriv_exp_neg_mul b)]
  exact ((hasDerivAt_exp_neg_mul b s).const_mul (-b)).congr_deriv (by ring) |>.deriv

/-- Gradient of `fokkerPlanckGroundState W` when `W` is differentiable at `x`:
`∇ (exp (-W)) x = -exp (-W x) • ∇ W x`. -/
theorem gradient_fokkerPlanckGroundState {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hW : DifferentiableAt ℝ W x) :
    gradient (fokkerPlanckGroundState W) x = -(fokkerPlanckGroundState W x) • gradient W x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-W x)) (W x) := by
    simpa using hasDerivAt_exp_neg_mul 1 (W x)
  exact (hd.comp_hasGradientAt (g := W) hW.hasGradientAt).gradient

/-- Laplacian of `fokkerPlanckGroundState W` for `W ∈ C^2`:
`Δ (exp (-W)) x = exp (-W x) * ‖∇ W x‖ ^ 2 - exp (-W x) * Δ W x`. -/
theorem laplacian_fokkerPlanckGroundState {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    (hW : ContDiff ℝ 2 W) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fokkerPlanckGroundState W) x =
      fokkerPlanckGroundState W x * ‖gradient W x‖ ^ 2 -
        fokkerPlanckGroundState W x * Δ W x := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-1 * t)
  have hF : ContDiff ℝ 2 F := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hcomp := (hF.contDiffAt (x := W x)).laplacian_comp (hW.contDiffAt (x := x))
  have hFW : fokkerPlanckGroundState W = F ∘ W := by ext y; simp [F]
  rw [hFW, hcomp, deriv_deriv_exp_neg_mul 1 (W x), deriv_exp_neg_mul 1 (W x)]
  dsimp only [F]; simp; ring

/-- For any `W ∈ C^2`, `fokkerPlanckGroundState W` is an eigenfunction of `fokkerPlanckExpandedOp`
with eigenvalue `λ = c`. -/
theorem fokkerPlanckExpandedOp_groundState {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    (hW : ContDiff ℝ 2 W) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckExpandedOp W c (fokkerPlanckGroundState W) x =
      c * fokkerPlanckGroundState W x := by
  rw [fokkerPlanckExpandedOp_apply, laplacian_fokkerPlanckGroundState hW x,
    gradient_fokkerPlanckGroundState (hW.differentiable (by norm_num) x),
    inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- For any `W ∈ C^2`, `fokkerPlanckGroundState W` is an eigenfunction of `fokkerPlanckEigOp`
with eigenvalue `λ = c`. -/
theorem fokkerPlanckEigOp_groundState {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    (hW : ContDiff ℝ 2 W) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckEigOp W c (fokkerPlanckGroundState W) x =
      c * fokkerPlanckGroundState W x := by
  have hψ : ContDiff ℝ 1 (fokkerPlanckGroundState W) :=
    contDiff_fokkerPlanckGroundState (hW.of_le (by norm_num))
  rw [fokkerPlanckEigOp_eq_expanded hW hψ c x, fokkerPlanckExpandedOp_groundState hW c x]

/-- Equivalence between the Fokker--Planck eigenvalue equation `L' ψ = λ ψ` and its SDE
generator form `(1/2) Δ ψ + (1/2) ⟪∇ W, ∇ ψ⟫ = -((1/2) Δ W - (1/2) c + (1/2) λ) ψ`. -/
theorem fokkerPlanckExpandedOp_eq_mul_iff {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (c lam : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckExpandedOp W c ψ x = lam * ψ x ↔
      (1 / 2 : ℝ) * Δ ψ x + (1 / 2 : ℝ) * ⟪gradient W x, gradient ψ x⟫_ℝ =
        -((1 / 2 : ℝ) * Δ W x - (1 / 2 : ℝ) * c + (1 / 2 : ℝ) * lam) * ψ x := by
  rw [fokkerPlanckExpandedOp_apply]
  constructor <;> intro h <;> linarith

/-- Quadratic confining potential `W(x) = ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin d)`. -/
def quadraticPotential (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ 2

/-- Function-level unfolding of `quadraticPotential`. -/
theorem quadraticPotential_def (d : ℕ) :
    quadraticPotential d = fun x ↦ ‖x‖ ^ 2 := (rfl)

/-- Pointwise evaluation of `quadraticPotential`. -/
@[simp, grind =]
theorem quadraticPotential_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    quadraticPotential d x = ‖x‖ ^ 2 := (rfl)

/-- `quadraticPotential d` is globally smooth (`C^∞`). -/
theorem contDiff_quadraticPotential (d : ℕ) :
    ContDiff ℝ ⊤ (quadraticPotential d) :=
  contDiff_norm_sq ℝ

/-- Exact gradient of `quadraticPotential d`: `∇ W(x) = 2 • x`. -/
theorem gradient_quadraticPotential (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (quadraticPotential d) x = (2 : ℝ) • x := by
  simpa [quadraticPotential_def] using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x

/-- Exact Laplacian of `quadraticPotential d`: `Δ W(x) = 2 d`. -/
theorem laplacian_quadraticPotential (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (quadraticPotential d) x = 2 * (d : ℝ) := by
  simp [quadraticPotential_def]

/-- Decay at infinity of `fokkerPlanckGroundState (quadraticPotential d)` (`e ^ (-‖x‖ ^ 2) → 0`).
-/
theorem tendsto_fokkerPlanckGroundState_quadraticPotential (d : ℕ) :
    Tendsto (fokkerPlanckGroundState (quadraticPotential d))
      (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have hnorm_sq : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (Filter.cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
  simpa [fokkerPlanckGroundState_def, quadraticPotential_def, Function.comp_def] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hnorm_sq

private lemma exp_neg_mul_norm_sq_eq_prod {d : ℕ} (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-b * ‖x‖ ^ 2) = ∏ i : Fin d, Real.exp (-b * (x i) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]

private lemma integrable_prod_euclideanSpace {d : ℕ} (g : Fin d → ℝ → ℝ)
    (hg : ∀ i, Integrable (g i)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, g i (x i)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  exact (hmp.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).2 (Integrable.fintype_prod hg)

private lemma integral_prod_euclideanSpace {d : ℕ} (g : Fin d → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), ∏ i : Fin d, g i (x i) =
      ∏ i : Fin d, ∫ t : ℝ, g i t := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  change ∫ x : EuclideanSpace ℝ (Fin d),
      (fun y : Fin d → ℝ ↦ ∏ i : Fin d, g i (y i))
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) =
    ∏ i : Fin d, ∫ t : ℝ, g i t
  rw [hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun y : Fin d → ℝ ↦ ∏ i : Fin d, g i (y i)), integral_fintype_prod_volume_eq_prod g]

private lemma integrable_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- For every `b > 0`, `x ↦ Real.exp (-b * ‖x‖ ^ 2)` is integrable on `EuclideanSpace ℝ (Fin d)`.
-/
theorem integrable_exp_neg_mul_norm_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖x‖ ^ 2)) := by
  simp_rw [exp_neg_mul_norm_sq_eq_prod]
  exact integrable_prod_euclideanSpace _ fun _ ↦ integrable_exp_neg_mul_sq hb

/-- `fokkerPlanckGroundState (quadraticPotential d)` is integrable and square-integrable
(`MemLp ... 2`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_and_memLp_fokkerPlanckGroundState_quadraticPotential (d : ℕ) :
    Integrable (fokkerPlanckGroundState (quadraticPotential d)) ∧
      MemLp (fokkerPlanckGroundState (quadraticPotential d)) 2 volume := by
  have hfun : fokkerPlanckGroundState (quadraticPotential d) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-1 * ‖x‖ ^ 2) := by
    ext x; simp [fokkerPlanckGroundState_apply, quadraticPotential_apply]
  rw [hfun]
  refine ⟨integrable_exp_neg_mul_norm_sq d one_pos, ?_⟩
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  have hsq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.exp (-1 * ‖x‖ ^ 2)) ^ 2) =
      fun x ↦ Real.exp (-2 * ‖x‖ ^ 2) := by
    ext x; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hsq]
  exact integrable_exp_neg_mul_norm_sq d two_pos

/-- Action of `fokkerPlanckEigOp (quadraticPotential d) c` on `φ₂(x) = Real.exp (-2 * ‖x‖ ^ 2)`:
`L' φ₂(x) = (2 * d - 8 * ‖x‖ ^ 2 + c) * φ₂(x)`. -/
theorem fokkerPlanckEigOp_quadraticPotential_exp_two (d : ℕ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckEigOp (quadraticPotential d) c
        (fun y ↦ Real.exp (-2 * ‖y‖ ^ 2)) x =
      (2 * (d : ℝ) - 8 * ‖x‖ ^ 2 + c) * Real.exp (-2 * ‖x‖ ^ 2) := by
  let φ₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-2 * ‖y‖ ^ 2)
  have hW : ContDiff ℝ 2 (quadraticPotential d) := (contDiff_quadraticPotential d).of_le le_top
  have hφ₂_sm : ContDiff ℝ ⊤ φ₂ :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
  rw [fokkerPlanckEigOp_eq_expanded hW (hφ₂_sm.of_le le_top) c x, fokkerPlanckExpandedOp_apply]
  have hρ : ContDiff ℝ 2 (fun s : ℝ ↦ Real.exp (-2 * s)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hΔφ₂ : Δ φ₂ x = 16 * ‖x‖ ^ 2 * Real.exp (-2 * ‖x‖ ^ 2) -
      4 * (d : ℝ) * Real.exp (-2 * ‖x‖ ^ 2) := by
    have hcomp := hρ.laplacian_comp_norm_sq x
    change Δ φ₂ x = _ at hcomp
    rw [hcomp, deriv_deriv_exp_neg_mul 2 (‖x‖ ^ 2), deriv_exp_neg_mul 2 (‖x‖ ^ 2),
      finrank_euclideanSpace_fin]
    ring
  have hgradφ₂ : gradient φ₂ x = (-4 * Real.exp (-2 * ‖x‖ ^ 2)) • x := by
    have hgn : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x
    have hc := ((hasDerivAt_exp_neg_mul 2 (‖x‖ ^ 2)).comp_hasGradientAt
      (g := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) hgn).gradient
    change gradient φ₂ x = _ at hc
    rw [hc, smul_smul]; congr 1; ring
  rw [hΔφ₂, gradient_quadraticPotential, laplacian_quadraticPotential, hgradφ₂,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [conj_trivial, φ₂]; ring

private lemma integrable_coord_sq_mul_exp_neg_three_norm_sq (d : ℕ) (j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (x j) ^ 2 * Real.exp (-3 * ‖x‖ ^ 2)) := by
  have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j) ^ 2 * Real.exp (-3 * ‖x‖ ^ 2)) =
      fun x ↦ ∏ i : Fin d,
        (if i = j then (x i) ^ 2 * Real.exp (-3 * (x i) ^ 2)
          else Real.exp (-3 * (x i) ^ 2)) := by
    ext x
    rw [exp_neg_mul_norm_sq_eq_prod 3 x, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin d)) _ (Finset.mem_univ j)]
    simp only [↓reduceIte, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i hi ↦ (ite_eq_right (Finset.ne_of_mem_erase hi)).symm
  rw [hrew]
  refine integrable_prod_euclideanSpace
    (fun i t ↦ if i = j then t ^ 2 * Real.exp (-3 * t ^ 2) else Real.exp (-3 * t ^ 2))
    fun i ↦ ?_
  by_cases hij : i = j
  · subst hij
    simpa only [↓reduceIte, Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (b := 3) (by norm_num) (s := 2) (by norm_num)
  · simp only [hij, ↓reduceIte]
    exact integrable_exp_neg_mul_sq (b := 3) (by norm_num)

private lemma integral_sq_mul_exp_neg_three_real :
    ∫ t : ℝ, t ^ 2 * Real.exp (-3 * t ^ 2) =
      (1 / 6 : ℝ) * ∫ t : ℝ, Real.exp (-3 * t ^ 2) := by
  let u : ℝ → ℝ := id
  let u' : ℝ → ℝ := fun _ ↦ 1
  let v : ℝ → ℝ := fun t ↦ -(1 / 6 : ℝ) * Real.exp (-3 * t ^ 2)
  let v' : ℝ → ℝ := fun t ↦ t * Real.exp (-3 * t ^ 2)
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ ↦ hasDerivAt_id x
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := fun x _ ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ -3 * t ^ 2) (-6 * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (-3 : ℝ)) using 1; ring
    have hd := ((Real.hasDerivAt_exp (-3 * x ^ 2)).comp x hpow).const_mul (-(1 / 6 : ℝ))
    refine hd.congr_deriv ?_; dsimp [v']; ring
  have huv' : Integrable (u * v') := by
    rw [show u * v' = fun t : ℝ ↦ t ^ (2 : ℝ) * Real.exp (-3 * t ^ 2) by
      ext t; dsimp [u, v']; rw [Real.rpow_two]; ring]
    exact integrable_rpow_mul_exp_neg_mul_sq (b := 3) (by norm_num) (s := 2) (by norm_num)
  have hu'v : Integrable (u' * v) := by
    rw [show u' * v = fun t : ℝ ↦ -(1 / 6 : ℝ) * Real.exp (-3 * t ^ 2) by
      ext t; dsimp [u', v]; ring]
    exact (integrable_exp_neg_mul_sq (b := 3) (by norm_num)).const_mul _
  have huv : Integrable (u * v) := by
    rw [show u * v = fun t : ℝ ↦ -(1 / 6 : ℝ) * (t * Real.exp (-3 * t ^ 2)) by
      ext t; dsimp [u, v]; ring]
    exact (integrable_mul_exp_neg_mul_sq (b := 3) (by norm_num)).const_mul _
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  rw [show (fun t : ℝ ↦ u t * v' t) = fun t ↦ t ^ 2 * Real.exp (-3 * t ^ 2) by
      ext t; dsimp [u, v']; ring,
    show (fun t : ℝ ↦ u' t * v t) = fun t ↦ -(1 / 6 : ℝ) * Real.exp (-3 * t ^ 2) by
      ext t; dsimp [u', v]; ring,
    integral_const_mul] at hibp
  linarith

/-- **Explicit $L^2(\mathbb{R}^d)$ non-self-adjointness witness for the Fokker--Planck operator.**
For `1 ≤ d`, every `c : ℝ`, `φ₁ = fokkerPlanckGroundState (quadraticPotential d)`, and
`φ₂(x) = exp (-2 ‖x‖ ^ 2)`, both `L' φ₁ · φ₂` and `φ₁ · L' φ₂` are integrable on
`EuclideanSpace ℝ (Fin d)`, yet `∫ L' φ₁ · φ₂ ≠ ∫ φ₁ · L' φ₂`. -/
theorem fokkerPlanckEigOp_not_symmetric_quadraticPotential {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    let W := quadraticPotential d
    let φ₁ := fokkerPlanckGroundState W
    let φ₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-2 * ‖x‖ ^ 2)
    Integrable (fun x ↦ fokkerPlanckEigOp W c φ₁ x * φ₂ x) ∧
      Integrable (fun x ↦ φ₁ x * fokkerPlanckEigOp W c φ₂ x) ∧
      ∫ x, fokkerPlanckEigOp W c φ₁ x * φ₂ x ≠
        ∫ x, φ₁ x * fokkerPlanckEigOp W c φ₂ x := by
  intro W φ₁ φ₂
  have hW : ContDiff ℝ 2 W := (contDiff_quadraticPotential d).of_le le_top
  have hφ₁_eq : ∀ x, fokkerPlanckEigOp W c φ₁ x * φ₂ x =
      c * Real.exp (-3 * ‖x‖ ^ 2) := fun x ↦ by
    rw [fokkerPlanckEigOp_groundState hW c x]
    dsimp [φ₁, φ₂, W, fokkerPlanckGroundState, quadraticPotential]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hφ₂_eq : ∀ x, φ₁ x * fokkerPlanckEigOp W c φ₂ x =
      (2 * (d : ℝ) + c) * Real.exp (-3 * ‖x‖ ^ 2) -
        8 * ∑ j : Fin d, (x j) ^ 2 * Real.exp (-3 * ‖x‖ ^ 2) := fun x ↦ by
    rw [fokkerPlanckEigOp_quadraticPotential_exp_two d c x]
    dsimp [φ₁, φ₂, W, fokkerPlanckGroundState, quadraticPotential]
    have hexp : Real.exp (-‖x‖ ^ 2) * Real.exp (-2 * ‖x‖ ^ 2) = Real.exp (-3 * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul_sum : 8 * ∑ j : Fin d, (x j) ^ 2 * Real.exp (-3 * ‖x‖ ^ 2) =
        8 * (∑ j : Fin d, (x j) ^ 2) * Real.exp (-3 * ‖x‖ ^ 2) := by
      calc 8 * ∑ j : Fin d, (x j) ^ 2 * Real.exp (-3 * ‖x‖ ^ 2)
          = ∑ j : Fin d, 8 * ((x j) ^ 2 * Real.exp (-3 * ‖x‖ ^ 2)) := Finset.mul_sum _ _ _
        _ = ∑ j : Fin d, (8 * (x j) ^ 2) * Real.exp (-3 * ‖x‖ ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (8 * ∑ j : Fin d, (x j) ^ 2) * Real.exp (-3 * ‖x‖ ^ 2) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hmul_sum, ← EuclideanSpace.real_norm_sq_eq, ← hexp]; ring
  have hint_exp3 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-3 * ‖x‖ ^ 2)) :=
    integrable_exp_neg_mul_norm_sq d (by norm_num)
  have hint1 : Integrable (fun x ↦ fokkerPlanckEigOp W c φ₁ x * φ₂ x) := by
    simp_rw [hφ₁_eq]; exact hint_exp3.const_mul c
  have hint_sum : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      8 * ∑ j : Fin d, (x j) ^ 2 * Real.exp (-3 * ‖x‖ ^ 2)) :=
    (integrable_sum_finset Finset.univ fun j _ ↦
      integrable_coord_sq_mul_exp_neg_three_norm_sq d j).const_mul 8
  have hint2 : Integrable (fun x ↦ φ₁ x * fokkerPlanckEigOp W c φ₂ x) := by
    simp_rw [hφ₂_eq]
    exact (hint_exp3.const_mul (2 * (d : ℝ) + c)).sub hint_sum
  refine ⟨hint1, hint2, ?_⟩
  have hLHS : ∫ x, fokkerPlanckEigOp W c φ₁ x * φ₂ x =
      c * (∫ t : ℝ, Real.exp (-3 * t ^ 2)) ^ d := by
    simp_rw [hφ₁_eq, integral_const_mul, exp_neg_mul_norm_sq_eq_prod 3]
    rw [integral_prod_euclideanSpace (fun _ t ↦ Real.exp (-3 * t ^ 2)),
      Finset.prod_const, Finset.card_fin]
  have hcoord_int : ∀ j : Fin d,
      ∫ x : EuclideanSpace ℝ (Fin d), (x j) ^ 2 * Real.exp (-3 * ‖x‖ ^ 2) =
        (1 / 6 : ℝ) * (∫ t : ℝ, Real.exp (-3 * t ^ 2)) ^ d := fun j ↦ by
    have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j) ^ 2 * Real.exp (-3 * ‖x‖ ^ 2)) =
        fun x ↦ ∏ i : Fin d,
          (if i = j then (x i) ^ 2 * Real.exp (-3 * (x i) ^ 2)
            else Real.exp (-3 * (x i) ^ 2)) := by
      ext x
      rw [exp_neg_mul_norm_sq_eq_prod 3 x, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ : Finset (Fin d)) _ (Finset.mem_univ j)]
      simp only [↓reduceIte, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun i hi ↦ (ite_eq_right (Finset.ne_of_mem_erase hi)).symm
    rw [hrew, integral_prod_euclideanSpace
        (fun i t ↦ if i = j then t ^ 2 * Real.exp (-3 * t ^ 2) else Real.exp (-3 * t ^ 2)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrest : ∀ i ∈ Finset.univ.erase j,
        (∫ t : ℝ, if i = j then t ^ 2 * Real.exp (-3 * t ^ 2) else Real.exp (-3 * t ^ 2)) =
          ∫ t : ℝ, Real.exp (-3 * t ^ 2) := fun i hi ↦ by
      simp [Finset.ne_of_mem_erase hi]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      integral_sq_mul_exp_neg_three_real, mul_assoc, ← pow_succ']
    congr 2; omega
  have hRHS : ∫ x, φ₁ x * fokkerPlanckEigOp W c φ₂ x =
      (2 * (d : ℝ) / 3 + c) * (∫ t : ℝ, Real.exp (-3 * t ^ 2)) ^ d := by
    simp_rw [hφ₂_eq]
    rw [integral_sub (hint_exp3.const_mul _) hint_sum, integral_const_mul, integral_const_mul,
      integral_sum_finset Finset.univ fun j _ ↦ integrable_coord_sq_mul_exp_neg_three_norm_sq d j]
    have hexp_int : ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-3 * ‖x‖ ^ 2) =
        (∫ t : ℝ, Real.exp (-3 * t ^ 2)) ^ d := by
      simp_rw [exp_neg_mul_norm_sq_eq_prod 3]
      rw [integral_prod_euclideanSpace (fun _ t ↦ Real.exp (-3 * t ^ 2)),
        Finset.prod_const, Finset.card_fin]
    rw [hexp_int]
    simp_rw [hcoord_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h1D_pos : 0 < ∫ t : ℝ, Real.exp (-3 * t ^ 2) :=
    integral_pos_of_integrable_nonneg_ne_zero (f := fun t : ℝ ↦ Real.exp (-3 * t ^ 2))
      (x := 0) (by fun_prop) (integrable_exp_neg_mul_sq (b := 3) (by norm_num))
      (fun t ↦ (Real.exp_pos _).le) (by simp)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsub : (∫ x, φ₁ x * fokkerPlanckEigOp W c φ₂ x) -
      (∫ x, fokkerPlanckEigOp W c φ₁ x * φ₂ x) =
      (2 * (d : ℝ) / 3) * (∫ t : ℝ, Real.exp (-3 * t ^ 2)) ^ d := by
    rw [hRHS, hLHS]; ring
  have hpos_diff : 0 < (∫ x, φ₁ x * fokkerPlanckEigOp W c φ₂ x) -
      (∫ x, fokkerPlanckEigOp W c φ₁ x * φ₂ x) :=
    hsub ▸ mul_pos (by positivity) (pow_pos h1D_pos d)
  intro heq
  linarith

/-- Decay mollifier `ρ(x) = 1 / (1 + (‖x‖ / α) ^ 2)` used to enforce zero boundary behavior at
infinity for neural-network eigenfunction approximations. -/
def fokkerPlanckMollifier (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / (1 + (‖x‖ / α) ^ 2)

/-- Function-level unfolding of `fokkerPlanckMollifier`. -/
theorem fokkerPlanckMollifier_def (d : ℕ) (α : ℝ) :
    fokkerPlanckMollifier d α = fun x ↦ 1 / (1 + (‖x‖ / α) ^ 2) := (rfl)

/-- Pointwise evaluation of `fokkerPlanckMollifier`. -/
@[simp, grind =]
theorem fokkerPlanckMollifier_apply (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckMollifier d α x = 1 / (1 + (‖x‖ / α) ^ 2) := (rfl)

/-- At the origin, `fokkerPlanckMollifier d α 0 = 1`. -/
theorem fokkerPlanckMollifier_zero (d : ℕ) (α : ℝ) :
    fokkerPlanckMollifier d α 0 = 1 := by
  simp [fokkerPlanckMollifier_apply]

/-- `fokkerPlanckMollifier d α` is globally smooth (`C^∞`) for every `α : ℝ`. -/
theorem contDiff_fokkerPlanckMollifier (d : ℕ) (α : ℝ) :
    ContDiff ℝ ⊤ (fokkerPlanckMollifier d α) := by
  have hrew : fokkerPlanckMollifier d α =
      fun x : EuclideanSpace ℝ (Fin d) ↦ 1 / (1 + ‖x‖ ^ 2 / α ^ 2) := by
    ext x; rw [fokkerPlanckMollifier_apply, div_pow]
  rw [hrew]
  refine contDiff_const.div
    (contDiff_const.add ((contDiff_norm_sq ℝ).div_const (α ^ 2))) fun x ↦ ?_
  have hpos : 0 < 1 + ‖x‖ ^ 2 / α ^ 2 := by positivity
  exact hpos.ne'

/-- `fokkerPlanckMollifier d α x` satisfies `0 < ρ(x) ≤ 1` everywhere. -/
theorem fokkerPlanckMollifier_pos_and_le_one (d : ℕ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < fokkerPlanckMollifier d α x ∧ fokkerPlanckMollifier d α x ≤ 1 := by
  rw [fokkerPlanckMollifier_apply]
  have hden : 1 ≤ 1 + (‖x‖ / α) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  exact ⟨by positivity, div_le_one_of_le₀ hden (by positivity)⟩

/-- Decay at infinity of `fokkerPlanckMollifier d α` along `Filter.cocompact` for `α ≠ 0`. -/
theorem tendsto_fokkerPlanckMollifier (d : ℕ) {α : ℝ} (hα : α ≠ 0) :
    Tendsto (fokkerPlanckMollifier d α)
      (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have hden : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + (‖x‖ / α) ^ 2)
      (Filter.cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
    have hdiv : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ / |α|)
        (Filter.cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
      tendsto_norm_cocompact_atTop.atTop_div_const (abs_pos.mpr hα)
    have hsq : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ / α) ^ 2)
        (Filter.cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ / α) ^ 2) = fun x ↦ (‖x‖ / |α|) ^ 2 by
        ext x; rw [div_pow, div_pow, sq_abs]]
      exact (tendsto_pow_atTop two_ne_zero).comp hdiv
    exact tendsto_const_nhds.add_atTop hsq
  simpa [fokkerPlanckMollifier_def, one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp hden

/-- Parameter benchmark instantiation `α = 5 / 11` for `fokkerPlanckMollifier`:
`ρ(x) = 1 / (1 + (11 ‖x‖ / 5) ^ 2)` is `C^∞`, maps `0 ↦ 1`, takes values in `(0, 1]`, and decays
to `0` at infinity. -/
theorem fokkerPlanckMollifier_benchmark_alpha (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckMollifier d (5 / 11) x = 1 / (1 + (11 * ‖x‖ / 5) ^ 2) ∧
      ContDiff ℝ ⊤ (fokkerPlanckMollifier d (5 / 11)) ∧
      fokkerPlanckMollifier d (5 / 11) 0 = 1 ∧
      0 < fokkerPlanckMollifier d (5 / 11) x ∧
      fokkerPlanckMollifier d (5 / 11) x ≤ 1 ∧
      Tendsto (fokkerPlanckMollifier d (5 / 11))
        (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  refine ⟨?_, contDiff_fokkerPlanckMollifier d (5 / 11), fokkerPlanckMollifier_zero d (5 / 11),
    (fokkerPlanckMollifier_pos_and_le_one d (5 / 11) x).1,
    (fokkerPlanckMollifier_pos_and_le_one d (5 / 11) x).2,
    tendsto_fokkerPlanckMollifier d (by norm_num)⟩
  rw [fokkerPlanckMollifier_apply]; congr 3; ring

/-- Multiplying any globally bounded function `u_tilde` by `fokkerPlanckMollifier d α` (`α ≠ 0`)
produces a function tending to `0` along `Filter.cocompact`. -/
theorem tendsto_fokkerPlanckMollifier_mul_of_bounded (d : ℕ) {α : ℝ} (hα : α ≠ 0)
    {u_tilde : EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : ∃ M : ℝ, ∀ x, |u_tilde x| ≤ M) :
    Tendsto (fun x ↦ fokkerPlanckMollifier d α x * u_tilde x)
      (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  have hρ := tendsto_fokkerPlanckMollifier d hα
  have hlo : Tendsto (fun x ↦ -M * fokkerPlanckMollifier d α x)
      (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    simpa using hρ.const_mul (-M)
  have hhi : Tendsto (fun x ↦ M * fokkerPlanckMollifier d α x)
      (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    simpa using hρ.const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun x ↦ ?_) (fun x ↦ ?_)
  · have hpos := (fokkerPlanckMollifier_pos_and_le_one d α x).1.le
    have hneg : -M ≤ u_tilde x := (abs_le.mp (hM x)).1
    nlinarith
  · have hpos := (fokkerPlanckMollifier_pos_and_le_one d α x).1.le
    have hup : u_tilde x ≤ M := (abs_le.mp (hM x)).2
    nlinarith

private lemma bounded_annChain_realize_of_hiddenLength_pos {a : ℝ → ℝ}
    (ha : ∃ B : ℝ, ∀ t, |a t| ≤ B) :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n), 1 ≤ c.hiddenLength →
      ∃ M : ℝ, ∀ x i, |c.realize a x i| ≤ M := by
  obtain ⟨B, hB⟩ := ha
  intro m n c hc
  induction c with
  | single L => simp at hc
  | cons head tail ih =>
    cases tail with
    | single L =>
      refine ⟨∑ i : Fin _, ((∑ j : Fin _, |L.weight i j| * B) + |L.bias i|), fun x i ↦ ?_⟩
      change |(L.eval (NeuralNetwork.multidimAct a (head.eval x))) i| ≤ _
      rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec]
      have hterm : |∑ j : Fin _, L.weight i j * NeuralNetwork.multidimAct a (head.eval x) j| ≤
          ∑ j : Fin _, |L.weight i j| * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
      have hle_i : |(∑ j : Fin _, L.weight i j * NeuralNetwork.multidimAct a (head.eval x) j) +
          L.bias i| ≤ (∑ j : Fin _, |L.weight i j| * B) + |L.bias i| :=
        (abs_add_le _ _).trans (add_le_add hterm le_rfl)
      exact hle_i.trans (Finset.single_le_sum (f := fun k : Fin _ ↦
          (∑ j : Fin _, |L.weight k j| * B) + |L.bias k|)
        (fun k _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
          ((abs_nonneg _).trans (hB 0))) (abs_nonneg _)) (Finset.mem_univ i))
    | cons h2 t2 =>
      obtain ⟨M, hM⟩ := ih (by simpa using t2.one_le_length)
      exact ⟨M, fun x i ↦ hM (NeuralNetwork.multidimAct a (head.eval x)) i⟩

/-- Every `Real.tanh`-activated neural network `Φ` with at least one hidden layer
(`1 ≤ Φ.hiddenLength`) defines a globally bounded scalar realization on `EuclideanSpace ℝ (Fin d)`.
-/
theorem bounded_realizeEuclidScalar_tanh (Φ : NeuralNetwork.ANN)
    (hh : 1 ≤ Φ.hiddenLength) {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
      |Φ.realizeEuclidScalar Real.tanh hin hout x| ≤ M := by
  have htanh : ∃ B : ℝ, ∀ t, |Real.tanh t| ≤ B := ⟨1, fun t ↦ by
    have hmem : Real.tanh t ∈ Ioo (-1 : ℝ) 1 := Real.tanh_bijOn.mapsTo (Set.mem_univ t)
    exact abs_le.mpr ⟨hmem.1.le, hmem.2.le⟩⟩
  obtain ⟨M, hM⟩ := bounded_annChain_realize_of_hiddenLength_pos htanh Φ.chain hh
  refine ⟨M, fun x ↦ ?_⟩
  change |Φ.chain.realize Real.tanh (NeuralNetwork.castVec hin x.ofLp) (Fin.cast hout.symm 0)| ≤ M
  exact hM _ _

/-- Any mollified `Real.tanh`-activated neural network ansatz
`x ↦ fokkerPlanckMollifier d α x * Φ.realizeEuclidScalar Real.tanh hin hout x` with `α ≠ 0` and
at least one hidden layer (`1 ≤ Φ.hiddenLength`) is globally smooth (`C^∞`) and decays to `0` at
infinity. -/
theorem contDiff_and_tendsto_mollified_ann_tanh (d : ℕ) {α : ℝ} (hα : α ≠ 0)
    (Φ : NeuralNetwork.ANN) (hh : 1 ≤ Φ.hiddenLength)
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ContDiff ℝ ⊤ (fun x ↦ fokkerPlanckMollifier d α x *
        Φ.realizeEuclidScalar Real.tanh hin hout x) ∧
      Tendsto (fun x ↦ fokkerPlanckMollifier d α x *
          Φ.realizeEuclidScalar Real.tanh hin hout x)
        (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
  ⟨(contDiff_fokkerPlanckMollifier d α).mul
      (Φ.contDiff_realizeEuclidScalar_tanh hin hout),
    tendsto_fokkerPlanckMollifier_mul_of_bounded d hα
      (bounded_realizeEuclidScalar_tanh Φ hh hin hout)⟩

end FokkerPlanck

end Papers.arxiv_2311_09456

end
