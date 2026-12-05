module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christian Helanow and Josefin Ahlkrona,
"Theoretical results on a block preconditioner used in ice-sheet modeling: eigenvalue bounds for
singular power-law fluids", arXiv:2307.14688 (v1), https://arxiv.org/abs/2307.14688. Original
paper copyright (c) 2023 Christian Helanow and Josefin Ahlkrona, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2307_14688.StrainInequalities

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Concrete 2D Conforming Mixed Finite Element Space on the Unit Disk and Belenki Benchmark Fields

Constructs a concrete, non-degenerate two-dimensional conforming mixed finite-element pair
`(V_h, Q_h)` on the open unit disk `unitDisk2D = B(0, 1) ⊆ ℝ²` (`d = 2`), together with the
low-regularity two-dimensional manufactured velocity and pressure fields of Section 5.1.1, proved
in Lean with standard axioms:

1. **Domain and radial bump (`unitDisk2D`, `diskRadialBump`)**: the bounded finite-measure planar
   disk `B(0, 1) ⊆ ℝ²` and a radial test function `diskRadialBump ∈ 𝓓(unitDisk2D, ℝ)` equal to `1`
   on `closedBall 0 (1 / 2)`, supported in `ball 0 (3 / 4)`, with strictly positive integral.
2. **Conforming 3-mode velocity element (`diskVelSubmodule`, `diskVelBasis`, `diskVortexMode`)**:
   a 3-dimensional subspace `V_h ⊆ H¹₀(unitDisk2D; ℝ²)` spanned by two coordinate bump modes and a
   divergence-free rotational vortex bubble `diskVortexMode`, satisfying `HasBoundedStrain` on all
   of `V_h` and admitting `diskVelWitness` with positive `L^∞` strain norm and spatially
   non-constant squared strain rate (zero a.e. on `B(0, 1 / 2)`, positive `L²` norm on `B(0, 1)`).
3. **Conforming 2-mode zero-mean pressure element (`diskPressSubmodule`, `diskPressBasis`,
   `diskCouplingMatrix`)**: a 2-dimensional subspace `Q_h ⊆ L²₀(unitDisk2D)` spanned by `x ↦ x₀`
   and `x ↦ x₁`, whose coupling matrix `B_{i,j} = -(∇ · φ_j, ψ_i)_{unitDisk2D}` equals
   `[I, 0, 0; 0, I, 0]` (`I = ∫ diskRadialBump > 0`) and has full row rank.
4. **Manufactured power-law fields (`belenkiVelocity`, `belenkiRotationalVelocity`,
   `belenkiPressure`)**: radial homogeneity, norm identities, differentiability away from `0`,
   classical divergence/trace formula and square and disk non-solenoidality witnesses for
   `belenkiVelocity`, and exact solenoidality away from `0` for `belenkiRotationalVelocity`.

## Main declarations

* Unit disk and radial bump: `Papers.«arxiv-2307.14688».unitDisk2D`,
  `Papers.«arxiv-2307.14688».diskRadialBump`,
  `Papers.«arxiv-2307.14688».diskRadialBump_eq_one_of_mem_closedBall`,
  `Papers.«arxiv-2307.14688».diskRadialBump_zero`,
  `Papers.«arxiv-2307.14688».integral_diskRadialBump_pos`.
* Discrete velocity element (`dim V_h = 3`): `Papers.«arxiv-2307.14688».diskVelMode0`,
  `Papers.«arxiv-2307.14688».diskVelMode1`, `Papers.«arxiv-2307.14688».diskVortexMode`,
  `Papers.«arxiv-2307.14688».sobolevDivH10L_diskVortexMode`,
  `Papers.«arxiv-2307.14688».diskVelModes`, `Papers.«arxiv-2307.14688».diskVelSubmodule`,
  `Papers.«arxiv-2307.14688».diskVelBasis`, `Papers.«arxiv-2307.14688».finrank_diskVelSubmodule`,
  `Papers.«arxiv-2307.14688».diskVelSubmodule_hasBoundedStrain`,
  `Papers.«arxiv-2307.14688».diskVelWitness`,
  `Papers.«arxiv-2307.14688».strainLInftyNorm_diskVelWitness_pos`,
  `Papers.«arxiv-2307.14688».ae_strainNormSq_diskVelWitness_eq_zero_on_innerBall`,
  `Papers.«arxiv-2307.14688».not_ae_const_strainNormSq_diskVelWitness`.
* Discrete pressure element (`dim Q_h = 2`) and coupling matrix:
  `Papers.«arxiv-2307.14688».diskPressModes`, `Papers.«arxiv-2307.14688».diskPressSubmodule`,
  `Papers.«arxiv-2307.14688».diskPressSubmodule_le_zeroMean`,
  `Papers.«arxiv-2307.14688».diskPressBasis`,
  `Papers.«arxiv-2307.14688».finrank_diskPressSubmodule`,
  `Papers.«arxiv-2307.14688».diskCouplingMatrix`,
  `Papers.«arxiv-2307.14688».hasFullRowRank_diskCouplingMatrix`,
  `Papers.«arxiv-2307.14688».exists_diskVelSubmodule_pairing_ne_zero`.
* Manufactured power-law fields: `Papers.«arxiv-2307.14688».belenkiVelocity`,
  `Papers.«arxiv-2307.14688».belenkiPressure`, `Papers.«arxiv-2307.14688».belenkiVelocity_smul`,
  `Papers.«arxiv-2307.14688».belenkiPressure_smul`,
  `Papers.«arxiv-2307.14688».norm_belenkiVelocity`,
  `Papers.«arxiv-2307.14688».differentiableAt_belenkiVelocity`,
  `Papers.«arxiv-2307.14688».differentiableAt_belenkiPressure`,
  `Papers.«arxiv-2307.14688».trace_fderiv_belenkiVelocity`,
  `Papers.«arxiv-2307.14688».trace_fderiv_belenkiVelocity_one`,
  `Papers.«arxiv-2307.14688».exists_mem_unitDisk2D_trace_fderiv_belenkiVelocity_ne_zero`,
  `Papers.«arxiv-2307.14688».exists_mem_belenkiSquare_trace_fderiv_belenkiVelocity_ne_zero`,
  `Papers.«arxiv-2307.14688».belenkiRotationalVelocity`,
  `Papers.«arxiv-2307.14688».belenkiRotationalVelocity_smul`,
  `Papers.«arxiv-2307.14688».norm_belenkiRotationalVelocity`,
  `Papers.«arxiv-2307.14688».differentiableAt_belenkiRotationalVelocity`,
  `Papers.«arxiv-2307.14688».trace_fderiv_belenkiRotationalVelocity`.

## Source correspondence

Formalizes `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`):
* Section 2.3 (`\label{eq:discretization}`, `\label{eq:lbb}`, `\label{eq:linearsystem}`,
  `\label{eq:Amatrix}`, lines 217--256) and Section 4 (`\label{ass:strainrate}`,
  `\label{prop:mainprop}`, lines 338--418): concrete `d = 2` conforming Galerkin realization
  `(diskVelSubmodule, diskPressSubmodule)` with `dim V_h = 3 > dim Q_h = 2 > 1`, zero-mean
  pressures `diskPressSubmodule_le_zeroMean`, bounded strain `diskVelSubmodule_hasBoundedStrain`,
  spatially variable strain rate on `diskVelWitness`, and `hasFullRowRank_diskCouplingMatrix`.
* Section 5.1.1 (`\label{eq:belenkisolution}`, lines 518--526): `belenkiVelocity`,
  `belenkiPressure`, `belenkiVelocity_smul`, `belenkiPressure_smul`, `norm_belenkiVelocity`,
  `differentiableAt_belenkiVelocity`, `trace_fderiv_belenkiVelocity`,
  `exists_mem_belenkiSquare_trace_fderiv_belenkiVelocity_ne_zero`, `belenkiRotationalVelocity`,
  `belenkiRotationalVelocity_smul`, `norm_belenkiRotationalVelocity`,
  `differentiableAt_belenkiRotationalVelocity`, `trace_fderiv_belenkiRotationalVelocity`.

## Formalization notes

* Section 5.1.1 (`arXiv:2307.14688v1`, equation (22), lines 519--525):
  the displayed manufactured velocity field `u = |(x, y)|^{a - 1} (x, -y)ᵀ` on `[-1, 1]²` is
  described as a solution inserted into the incompressible `p`-Stokes system (line 150, which
  imposes `∇ · u = 0` in `Ω`). Away from `0`, the classical divergence of
  `|(x, y)|^{a - 1} (x, -y)ᵀ` is `(a - 1) |(x, y)|^{a - 3} (x² - y²)`
  (`trace_fderiv_belenkiVelocity`), which vanishes for `a = 1`
  (`trace_fderiv_belenkiVelocity_one`) but is nonzero on `(-1, 1)²` (and on `unitDisk2D`) off
  `|x| = |y|` whenever `a ≠ 1`, including `a = 1.01`
  (`exists_mem_belenkiSquare_trace_fderiv_belenkiVelocity_ne_zero`,
  `exists_mem_unitDisk2D_trace_fderiv_belenkiVelocity_ne_zero`). The rotational field
  `u = |(x, y)|^{a - 1} (y, -x)ᵀ` of Belenki et al. (2012), formalized as
  `belenkiRotationalVelocity`, has classical divergence `0` everywhere away from `0` for all
  exponents `a : ℝ` (`trace_fderiv_belenkiRotationalVelocity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14688

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace TauCeti
  TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv
  Matrix NNReal TestFunction

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 1: Open Unit Disk in `ℝ²` and Smooth Radial Bump Test Function -/

section UnitDiskAndBump

/-- The open unit disk `B(0, 1) ⊆ ℝ²` in two spatial dimensions. -/
def unitDisk2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
theorem unitDisk2D_def :
    unitDisk2D = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ := by rfl
@[simp, grind =] theorem coe_unitDisk2D :
    (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  by rfl

/-- The open unit disk `unitDisk2D` is bounded in `ℝ²`. -/
theorem isBounded_unitDisk2D : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball

/-- The open unit disk `unitDisk2D` has strictly positive Lebesgue measure. -/
theorem measure_unitDisk2D_pos : 0 < volume (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩

/-- The open unit disk `unitDisk2D` has finite Lebesgue measure. -/
theorem measure_unitDisk2D_lt_top : volume (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
  Metric.isBounded_ball.measure_lt_top

/-- Lebesgue measure restricted to `unitDisk2D` is a finite measure. -/
instance instIsFiniteMeasureRestrictUnitDisk2D :
    IsFiniteMeasure (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨by simpa using measure_unitDisk2D_lt_top⟩

private def coordCLM2D (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (β := fun _ : Fin 2 ↦ ℝ) i
@[simp] private theorem coordCLM2D_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordCLM2D i x = x i := rfl
private theorem norm_sq_eq_add_sq_2D (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private def bumpArg2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (9 - 16 * (x 0 ^ 2 + x 1 ^ 2)) / 5
private theorem contDiff_bumpArg2D : ContDiff ℝ ∞ bumpArg2D := by
  unfold bumpArg2D
  exact (contDiff_const.sub (contDiff_const.mul
    (((coordCLM2D 0).contDiff.pow 2).add ((coordCLM2D 1).contDiff.pow 2)))).div_const 5

private theorem hasFDerivAt_bumpArg2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt bumpArg2D
      (((-32 / 5 : ℝ) * x 0) • coordCLM2D 0 + ((-32 / 5 : ℝ) * x 1) • coordCLM2D 1) x := by
  have heq : bumpArg2D = fun y ↦ (1 / 5 : ℝ) * (9 - 16 * (y 0 ^ 2 + y 1 ^ 2)) := by
    ext y; unfold bumpArg2D; ring
  rw [heq]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
      ((2 * x 0) • coordCLM2D 0) x := by
    simpa [pow_one, mul_comm] using (coordCLM2D 0).hasFDerivAt.pow 2
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
      ((2 * x 1) • coordCLM2D 1) x := by
    simpa [pow_one, mul_comm] using (coordCLM2D 1).hasFDerivAt.pow 2
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • coordCLM2D 0 + (2 * x 1) • coordCLM2D 1) x := h0.add h1
  refine (((hasFDerivAt_const (9 : ℝ) x).sub (hsum.const_mul 16)).const_mul
    (1 / 5 : ℝ)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, sub_apply, zero_apply, coordCLM2D_apply, smul_eq_mul]
  ring

private def diskRadialBumpFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (bumpArg2D x)
private theorem support_diskRadialBumpFun_subset :
    Function.support diskRadialBumpFun ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) := by
  intro x hx; rw [Function.mem_support] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have hsq : (9 / 16 : ℝ) < x 0 ^ 2 + x 1 ^ 2 := by
    rw [← norm_sq_eq_add_sq_2D]; nlinarith [norm_nonneg x]
  exact hx (Real.smoothTransition.zero_of_nonpos (by unfold bumpArg2D; linarith))
private theorem tsupport_diskRadialBumpFun_subset_closedBall :
    tsupport diskRadialBumpFun ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) :=
  closure_minimal support_diskRadialBumpFun_subset Metric.isClosed_closedBall

/-- Smooth radial cutoff test function `b ∈ 𝓓(unitDisk2D, ℝ)` defined by
`b(x) = smoothTransition ((9 - 16 (x₀² + x₁²)) / 5)`, taking values in `[0, 1]`, equal to `1` on
`closedBall 0 (1 / 2)`, and supported inside `closedBall 0 (3 / 4) ⊆ unitDisk2D`. -/
def diskRadialBump : 𝓓(unitDisk2D, ℝ) :=
  ⟨diskRadialBumpFun, Real.smoothTransition.contDiff.comp contDiff_bumpArg2D,
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4))
      (isClosed_tsupport diskRadialBumpFun) tsupport_diskRadialBumpFun_subset_closedBall,
    by
      rw [coe_unitDisk2D]
      exact tsupport_diskRadialBumpFun_subset_closedBall.trans
        (Metric.closedBall_subset_ball (by norm_num))⟩

/-- Underlying function specification of `diskRadialBump`. -/
theorem coe_diskRadialBump :
    (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun x ↦ Real.smoothTransition ((9 - 16 * (x 0 ^ 2 + x 1 ^ 2)) / 5) := by rfl
@[simp, grind =] theorem diskRadialBump_apply (x : EuclideanSpace ℝ (Fin 2)) :
    diskRadialBump x = Real.smoothTransition ((9 - 16 * (x 0 ^ 2 + x 1 ^ 2)) / 5) := by rfl

/-- Pointwise nonnegativity `0 ≤ diskRadialBump x`. -/
theorem diskRadialBump_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ diskRadialBump x :=
  Real.smoothTransition.nonneg _

/-- Pointwise upper bound `diskRadialBump x ≤ 1`. -/
theorem diskRadialBump_le_one (x : EuclideanSpace ℝ (Fin 2)) : diskRadialBump x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- On the inner closed disk `closedBall 0 (1 / 2)`, `diskRadialBump` is identically `1`. -/
theorem diskRadialBump_eq_one_of_mem_closedBall {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :
    diskRadialBump x = 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 4 := by rw [← norm_sq_eq_add_sq_2D]; nlinarith [norm_nonneg x]
  rw [diskRadialBump_apply]; exact Real.smoothTransition.one_of_one_le (by linarith)

/-- At the origin `0 ∈ unitDisk2D`, `diskRadialBump` evaluates to `1`. -/
theorem diskRadialBump_zero : diskRadialBump 0 = 1 :=
  diskRadialBump_eq_one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))

private theorem fderiv_diskRadialBump_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ) x v =
      (-32 / 5 : ℝ) * deriv Real.smoothTransition (bumpArg2D x) * (x 0 * v 0 + x 1 * v 1) := by
  have hsm : DifferentiableAt ℝ Real.smoothTransition (bumpArg2D x) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (bumpArg2D x)
  have hfd : fderiv ℝ (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ) x =
      deriv Real.smoothTransition (bumpArg2D x) •
        (((-32 / 5 : ℝ) * x 0) • coordCLM2D 0 + ((-32 / 5 : ℝ) * x 1) • coordCLM2D 1) :=
    (hsm.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_bumpArg2D x)).fderiv
  rw [hfd]; simp only [smul_apply, add_apply, coordCLM2D_apply, smul_eq_mul]; ring

/-- The Lebesgue integral of `diskRadialBump` over `ℝ²` is strictly positive. -/
theorem integral_diskRadialBump_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), diskRadialBump x := by
  have hint : Integrable (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ) volume :=
    diskRadialBump.contDiff.continuous.integrable_of_hasCompactSupport
      diskRadialBump.hasCompactSupport
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
  have hB_pos : 0 < volume B :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hB_real_pos : 0 < (volume B).toReal :=
    ENNReal.toReal_pos hB_pos.ne' Metric.isBounded_ball.measure_lt_top.ne
  have hsub := setIntegral_le_integral hint (s := B)
    (Filter.Eventually.of_forall diskRadialBump_nonneg)
  have hcongr : EqOn (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ) (fun _ ↦ (1 : ℝ)) B :=
    fun x hx ↦ diskRadialBump_eq_one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hcongr, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def] at hsub
  linarith

end UnitDiskAndBump

/-! ### Section 2: Conforming 3-Mode Velocity Subspace `diskVelSubmodule` (`dim V_h = 3`) -/

section VelocityElement

private theorem testFunction_zero_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (0 : 𝓓(unitDisk2D, ℝ)) x = 0 := rfl
private theorem testFunction_add_apply (f g : 𝓓(unitDisk2D, ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    (f + g) x = f x + g x := rfl
private theorem testFunction_smul_apply (c : ℝ) (f : 𝓓(unitDisk2D, ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) : (c • f) x = c * f x := rfl
private def liftTestFunction2D (φ : Fin 2 → 𝓓(unitDisk2D, ℝ)) : SobolevH10Vec unitDisk2D :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    ⟨W1p.ofTestFunctionₗ volume unitDisk2D 2 (φ i), W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ i)⟩
@[simp] private theorem coe_liftTestFunction2D_apply (φ : Fin 2 → 𝓓(unitDisk2D, ℝ)) (i : Fin 2) :
    ((liftTestFunction2D φ i : W1p0 volume unitDisk2D 2) : W1p volume unitDisk2D 2) =
      W1p.ofTestFunctionₗ volume unitDisk2D 2 (φ i) := rfl

private theorem w1pPartialDerivL_ofTestFunction_unitDisk2D_ae
    (j : Fin 2) (φ : 𝓓(unitDisk2D, ℝ)) :
    ∀ᵐ x ∂volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      w1pPartialDerivL j (W1p.ofTestFunctionₗ volume unitDisk2D 2 φ) x =
        (∂_{EuclideanSpace.single j (1 : ℝ)} φ : 𝓓(unitDisk2D, ℝ)) x := by
  let ej : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j (1 : ℝ)
  filter_upwards [w1pPartialDerivL_apply_ae j (W1p.ofTestFunctionₗ volume unitDisk2D 2 φ),
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := unitDisk2D) 2 φ] with x hx1 hx2
  rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2]
  have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ L ej)
    (toDual_gradient (f := (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) (x := x))
  have hgrad : ⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x, ej⟫_ℝ =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ej := by
    simpa only [InnerProductSpace.toDual_apply_apply] using h
  rw [hgrad, ← TestFunction.lineDerivOp_apply_eq_fderiv]

private theorem hasBoundedStrain_liftTestFunction2D (φ : Fin 2 → 𝓓(unitDisk2D, ℝ)) :
    HasBoundedStrain (sobolevH10VecInclL (liftTestFunction2D φ)) := by
  let μ := volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
  rw [hasBoundedStrain_iff_forall_entry]; intro i j
  let p₁ := w1pPartialDerivL j (W1p.ofTestFunctionₗ volume unitDisk2D 2 (φ i))
  let p₂ := w1pPartialDerivL i (W1p.ofTestFunctionₗ volume unitDisk2D 2 (φ j))
  have hstrain : sobolevSymmStrainL (sobolevH10VecInclL (liftTestFunction2D φ)) i j =
      (1 / 2 : ℝ) • (p₁ + p₂) := by
    rw [sobolevSymmStrainL_apply, sobolevH10VecInclL_apply, sobolevH10VecInclL_apply]; rfl
  rw [hstrain]
  have hmem_part (a b : Fin 2) :
      MemLp (fun x ↦ w1pPartialDerivL b (W1p.ofTestFunctionₗ volume unitDisk2D 2 (φ a)) x) ⊤ μ := by
    let ψ : 𝓓(unitDisk2D, ℝ) := ∂_{EuclideanSpace.single b (1 : ℝ)} (φ a)
    obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
    exact (MemLp.of_bound ψ.contDiff.continuous.aestronglyMeasurable C
      (Filter.Eventually.of_forall hC)).ae_eq
      ((w1pPartialDerivL_ofTestFunction_unitDisk2D_ae b (φ a)).mono fun _ hx ↦ hx.symm)
  have hsum : MemLp (fun x ↦ (1 / 2 : ℝ) * (p₁ x + p₂ x)) ⊤ μ :=
    ((hmem_part i j).add (hmem_part j i)).const_smul (1 / 2 : ℝ)
  refine hsum.ae_eq ?_
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (p₁ + p₂), Lp.coeFn_add p₁ p₂] with x hsm hadd
  rw [hsm, Pi.smul_apply, hadd, Pi.add_apply, smul_eq_mul]

private def vortexComp0 : 𝓓(unitDisk2D, ℝ) :=
  ⟨fun x ↦ -x 1 * diskRadialBump x, (coordCLM2D 1).contDiff.neg.mul diskRadialBump.contDiff,
    diskRadialBump.hasCompactSupport.mul_left,
    Set.Subset.trans (tsupport_mul_subset_right (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 1)
      (g := (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ))) diskRadialBump.tsupport_subset⟩
private def vortexComp1 : 𝓓(unitDisk2D, ℝ) :=
  ⟨fun x ↦ x 0 * diskRadialBump x, (coordCLM2D 0).contDiff.mul diskRadialBump.contDiff,
    diskRadialBump.hasCompactSupport.mul_left,
    Set.Subset.trans (tsupport_mul_subset_right (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (g := (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ))) diskRadialBump.tsupport_subset⟩
@[simp] private theorem vortexComp0_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vortexComp0 x = -x 1 * diskRadialBump x := rfl
@[simp] private theorem vortexComp1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vortexComp1 x = x 0 * diskRadialBump x := rfl

private theorem lineDeriv_vortex_sum_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} vortexComp0 : 𝓓(unitDisk2D, ℝ)) x +
      (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} vortexComp1 : 𝓓(unitDisk2D, ℝ)) x = 0 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, TestFunction.lineDerivOp_apply_eq_fderiv]
  have hb : DifferentiableAt ℝ (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ) x :=
    diskRadialBump.contDiff.differentiable (by simp) x
  have hd0 : HasFDerivAt (vortexComp0 : EuclideanSpace ℝ (Fin 2) → ℝ)
      ((-diskRadialBump x) • coordCLM2D 1 +
        (-x 1) • fderiv ℝ (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ) x) x := by
    refine (((coordCLM2D 1).hasFDerivAt.neg).mul hb.hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, neg_apply, Pi.neg_apply, coordCLM2D_apply, smul_eq_mul]; ring
  have hd1 : HasFDerivAt (vortexComp1 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (diskRadialBump x • coordCLM2D 0 +
        x 0 • fderiv ℝ (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ) x) x := by
    refine ((coordCLM2D 0).hasFDerivAt.mul hb.hasFDerivAt).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, coordCLM2D_apply, smul_eq_mul]; ring
  rw [hd0.fderiv, hd1.fderiv]
  simp only [add_apply, smul_apply, coordCLM2D_apply, smul_eq_mul, fderiv_diskRadialBump_apply]
  have he0 : e0 0 = 1 ∧ e0 1 = 0 ∧ e1 0 = 0 ∧ e1 1 = 1 := by simp [e0, e1]
  rw [he0.1, he0.2.1, he0.2.2.1, he0.2.2.2]; ring

/-- First coordinate velocity bump mode `(diskRadialBump, 0) ∈ H¹₀(unitDisk2D; ℝ²)`. -/
def diskVelMode0 : SobolevH10Vec unitDisk2D := liftTestFunction2D ![diskRadialBump, 0]
theorem diskVelMode0_def :
    diskVelMode0 = WithLp.toLp 2 fun i : Fin 2 ↦
      ⟨W1p.ofTestFunctionₗ volume unitDisk2D 2 (![diskRadialBump, 0] i),
        W1p.ofTestFunctionₗ_mem_w1p0Submodule (![diskRadialBump, 0] i)⟩ := by rfl

/-- Second coordinate velocity bump mode `(0, diskRadialBump) ∈ H¹₀(unitDisk2D; ℝ²)`. -/
def diskVelMode1 : SobolevH10Vec unitDisk2D := liftTestFunction2D ![0, diskRadialBump]
theorem diskVelMode1_def :
    diskVelMode1 = WithLp.toLp 2 fun i : Fin 2 ↦
      ⟨W1p.ofTestFunctionₗ volume unitDisk2D 2 (![0, diskRadialBump] i),
        W1p.ofTestFunctionₗ_mem_w1p0Submodule (![0, diskRadialBump] i)⟩ := by rfl

/-- Rotational divergence-free vortex bubble mode
`x ↦ (-x₁ diskRadialBump x, x₀ diskRadialBump x)` in `H¹₀(unitDisk2D; ℝ²)`. -/
def diskVortexMode : SobolevH10Vec unitDisk2D := liftTestFunction2D ![vortexComp0, vortexComp1]

/-- Almost everywhere on `unitDisk2D`, `diskVortexMode` evaluates to
`(-x₁ diskRadialBump x, x₀ diskRadialBump x)`. -/
theorem value_diskVortexMode_ae :
    (W1p.value ((diskVortexMode 0 : W1p0 volume unitDisk2D 2) : W1p volume unitDisk2D 2) =ᵐ[
      volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ -x 1 * diskRadialBump x) ∧
    (W1p.value ((diskVortexMode 1 : W1p0 volume unitDisk2D 2) : W1p volume unitDisk2D 2) =ᵐ[
      volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ x 0 * diskRadialBump x) :=
  ⟨W1p.value_ofTestFunctionₗ_ae vortexComp0, W1p.value_ofTestFunctionₗ_ae vortexComp1⟩

/-- The rotational vortex bubble `diskVortexMode` is strictly divergence-free in
`L²(unitDisk2D)`. -/
theorem sobolevDivH10L_diskVortexMode : sobolevDivH10L diskVortexMode = 0 := by
  rw [sobolevDivH10L_apply, sobolevDivL_apply, Fin.sum_univ_two]; apply Lp.ext
  let d0 := w1pPartialDerivL (0 : Fin 2) (sobolevH10VecInclL diskVortexMode 0)
  let d1 := w1pPartialDerivL (1 : Fin 2) (sobolevH10VecInclL diskVortexMode 1)
  have hd0 : d0 = w1pPartialDerivL 0 (W1p.ofTestFunctionₗ volume unitDisk2D 2 vortexComp0) := by
    simp [d0, diskVortexMode]
  have hd1 : d1 = w1pPartialDerivL 1 (W1p.ofTestFunctionₗ volume unitDisk2D 2 vortexComp1) := by
    simp [d1, diskVortexMode]
  filter_upwards [Lp.coeFn_add d0 d1,
    Lp.coeFn_zero ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))),
    hd0 ▸ w1pPartialDerivL_ofTestFunction_unitDisk2D_ae 0 vortexComp0,
    hd1 ▸ w1pPartialDerivL_ofTestFunction_unitDisk2D_ae 1 vortexComp1] with x hadd hzero hx0 hx1
  change (d0 + d1) x = _
  rw [hadd, Pi.add_apply, hzero, Pi.zero_apply, hx0, hx1]; exact lineDeriv_vortex_sum_eq_zero x

private theorem quarterZero_mem_innerClosedBall :
    (WithLp.toLp 2 ![1 / 4, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x₀‖ ^ 2 = 1 / 16 := by rw [norm_sq_eq_add_sq_2D]; simp [x₀]; norm_num
  nlinarith [norm_nonneg x₀]

/-- The rotational vortex bubble `diskVortexMode` is nonzero in `H¹₀(unitDisk2D; ℝ²)`. -/
theorem diskVortexMode_ne_zero : diskVortexMode ≠ 0 := by
  intro h0
  have h1 : ((diskVortexMode 1 : W1p0 volume unitDisk2D 2) : W1p volume unitDisk2D 2) = 0 := by
    rw [h0]; rfl
  rw [diskVortexMode, coe_liftTestFunction2D_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    ← map_zero (W1p.ofTestFunctionₗ volume unitDisk2D 2)] at h1
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  have heval := congrArg (fun f : 𝓓(unitDisk2D, ℝ) ↦ f x₀) (W1p.ofTestFunctionₗ_injective h1)
  rw [vortexComp1_apply, testFunction_zero_apply,
    diskRadialBump_eq_one_of_mem_closedBall quarterZero_mem_innerClosedBall, mul_one] at heval
  have hx₀_0 : x₀ 0 = 1 / 4 := rfl
  linarith

/-- Indexed family of the three velocity basis modes `![diskVelMode0, diskVelMode1,
diskVortexMode]` in `H¹₀(unitDisk2D; ℝ²)`. -/
def diskVelModes : Fin 3 → SobolevH10Vec unitDisk2D := ![diskVelMode0, diskVelMode1, diskVortexMode]
theorem diskVelModes_def : diskVelModes = ![diskVelMode0, diskVelMode1, diskVortexMode] := by rfl
@[simp, grind =] theorem diskVelModes_zero : diskVelModes 0 = diskVelMode0 := by rfl
@[simp, grind =] theorem diskVelModes_one : diskVelModes 1 = diskVelMode1 := by rfl
@[simp, grind =] theorem diskVelModes_two : diskVelModes 2 = diskVortexMode := by rfl

private theorem map_linComb_left_eq_zero {D W : Type*} [AddCommMonoid D] [Module ℝ D]
    [AddCommMonoid W] [Module ℝ W] (L : D →ₗ[ℝ] W) (c0 c1 c2 : ℝ) (f g : D)
    (h : c0 • L f + c1 • L 0 + c2 • L g = 0) : L (c0 • f + c2 • g) = L 0 := by
  rw [L.map_add, L.map_smul, L.map_smul, L.map_zero]
  simpa only [L.map_zero, smul_zero, add_zero] using h
private theorem map_linComb_mid_eq_zero {D W : Type*} [AddCommMonoid D] [Module ℝ D]
    [AddCommMonoid W] [Module ℝ W] (L : D →ₗ[ℝ] W) (c0 c1 c2 : ℝ) (f g : D)
    (h : c0 • L 0 + c1 • L f + c2 • L g = 0) : L (c1 • f + c2 • g) = L 0 := by
  rw [L.map_add, L.map_smul, L.map_smul, L.map_zero]
  simpa only [L.map_zero, smul_zero, zero_add] using h

/-- The three velocity modes `diskVelModes` are linearly independent over `ℝ` in
`H¹₀(unitDisk2D; ℝ²)`. -/
theorem linearIndependent_diskVelModes : LinearIndependent ℝ diskVelModes := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc3 : c 0 • diskVelMode0 + c 1 • diskVelMode1 + c 2 • diskVortexMode = 0 :=
    (Fin.sum_univ_three (fun j : Fin 3 ↦ c j • diskVelModes j)).symm.trans hc
  have hf0 := W1p.ofTestFunctionₗ_injective <|
    map_linComb_left_eq_zero (W1p.ofTestFunctionₗ volume unitDisk2D 2)
      (c 0) (c 1) (c 2) diskRadialBump vortexComp0
      (congrArg (fun u : SobolevH10Vec unitDisk2D ↦
        ((u 0 : W1p0 volume unitDisk2D 2) : W1p volume unitDisk2D 2)) hc3)
  have hf1 := W1p.ofTestFunctionₗ_injective <|
    map_linComb_mid_eq_zero (W1p.ofTestFunctionₗ volume unitDisk2D 2)
      (c 0) (c 1) (c 2) diskRadialBump vortexComp1
      (congrArg (fun u : SobolevH10Vec unitDisk2D ↦
        ((u 1 : W1p0 volume unitDisk2D 2) : W1p volume unitDisk2D 2)) hc3)
  have hc0 : c 0 = 0 := by
    have hev := congrArg (fun f : 𝓓(unitDisk2D, ℝ) ↦ f 0) hf0
    rw [testFunction_add_apply, testFunction_smul_apply, testFunction_smul_apply,
      testFunction_zero_apply, diskRadialBump_zero, vortexComp0_apply] at hev
    have hz : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    rw [hz] at hev; linarith
  have hc1 : c 1 = 0 := by
    have hev := congrArg (fun f : 𝓓(unitDisk2D, ℝ) ↦ f 0) hf1
    rw [testFunction_add_apply, testFunction_smul_apply, testFunction_smul_apply,
      testFunction_zero_apply, diskRadialBump_zero, vortexComp1_apply] at hev
    have hz : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    rw [hz] at hev; linarith
  have hc2 : c 2 = 0 := by
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
    have hev := congrArg (fun f : 𝓓(unitDisk2D, ℝ) ↦ f x₀) hf1
    rw [testFunction_add_apply, testFunction_smul_apply, testFunction_smul_apply,
      testFunction_zero_apply, vortexComp1_apply,
      diskRadialBump_eq_one_of_mem_closedBall quarterZero_mem_innerClosedBall, hc1] at hev
    have hx₀_0 : x₀ 0 = 1 / 4 := rfl
    rw [hx₀_0] at hev; linarith
  intro j; fin_cases j
  · exact hc0
  · exact hc1
  · exact hc2

/-- The 3-dimensional conforming finite-element velocity subspace `V_h ⊆ H¹₀(unitDisk2D; ℝ²)`
spanned by `diskVelModes`. -/
@[expose] def diskVelSubmodule : Submodule ℝ (SobolevH10Vec unitDisk2D) :=
  Submodule.span ℝ (Set.range diskVelModes)
theorem diskVelSubmodule_def :
    diskVelSubmodule = Submodule.span ℝ (Set.range diskVelModes) := by rfl

/-- Every velocity basis mode `diskVelModes j` belongs to `diskVelSubmodule`. -/
theorem diskVelModes_mem_diskVelSubmodule (j : Fin 3) : diskVelModes j ∈ diskVelSubmodule :=
  Submodule.subset_span ⟨j, rfl⟩

/-- The divergence-free rotational vortex bubble `diskVortexMode` belongs to `diskVelSubmodule`. -/
theorem diskVortexMode_mem_diskVelSubmodule : diskVortexMode ∈ diskVelSubmodule :=
  diskVelModes_mem_diskVelSubmodule 2

/-- Explicit `Fin 3`-indexed basis of `diskVelSubmodule`. -/
def diskVelBasis : Module.Basis (Fin 3) ℝ diskVelSubmodule :=
  Module.Basis.span linearIndependent_diskVelModes
theorem diskVelBasis_def : diskVelBasis = Module.Basis.span linearIndependent_diskVelModes := by rfl
@[simp, grind =] theorem coe_diskVelBasis (j : Fin 3) :
    (diskVelBasis j : SobolevH10Vec unitDisk2D) = diskVelModes j :=
  Module.Basis.coe_span_apply linearIndependent_diskVelModes j

/-- Finite-dimensionality of the conforming velocity subspace `diskVelSubmodule`. -/
instance instFiniteDimensionalDiskVelSubmodule : FiniteDimensional ℝ diskVelSubmodule :=
  Module.Finite.of_basis diskVelBasis

@[simp] theorem finrank_diskVelSubmodule : Module.finrank ℝ diskVelSubmodule = 3 := by
  rw [Module.finrank_eq_card_basis diskVelBasis, Fintype.card_fin]

/-- Every discrete velocity field `u ∈ diskVelSubmodule` satisfies bounded strain regularity
`HasBoundedStrain (sobolevH10VecInclL u)` on `unitDisk2D`. -/
theorem diskVelSubmodule_hasBoundedStrain :
    ∀ u ∈ diskVelSubmodule, HasBoundedStrain (sobolevH10VecInclL u) := by
  let S : Submodule ℝ (SobolevH10Vec unitDisk2D) :=
    { carrier := {u | HasBoundedStrain (sobolevH10VecInclL u)}
      add_mem' := fun {u v} hu hv ↦ by
        change HasBoundedStrain (sobolevH10VecInclL (u + v)); rw [map_add]; exact hu.add hv
      zero_mem' := by
        change HasBoundedStrain (sobolevH10VecInclL 0); rw [map_zero]; exact HasBoundedStrain.zero
      smul_mem' := fun c {u} hu ↦ by
        change HasBoundedStrain (sobolevH10VecInclL (c • u)); rw [map_smul]; exact hu.smul c }
  have hle : diskVelSubmodule ≤ S := by
    rw [diskVelSubmodule_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩; fin_cases j
    · exact hasBoundedStrain_liftTestFunction2D ![diskRadialBump, 0]
    · exact hasBoundedStrain_liftTestFunction2D ![0, diskRadialBump]
    · exact hasBoundedStrain_liftTestFunction2D ![vortexComp0, vortexComp1]
  exact fun u hu ↦ hle hu

/-- Subtype form of `diskVelSubmodule_hasBoundedStrain` for elements `u : diskVelSubmodule`. -/
theorem hasBoundedStrain_coe_diskVelSubmodule (u : diskVelSubmodule) :
    HasBoundedStrain (sobolevH10VecInclL (u : SobolevH10Vec unitDisk2D)) :=
  diskVelSubmodule_hasBoundedStrain (u : SobolevH10Vec unitDisk2D) u.2

/-- Nonzero discrete velocity witness `diskVelBasis 0 ∈ diskVelSubmodule` exhibiting positive
`L^∞` strain norm and spatially non-constant strain rate on `unitDisk2D`. -/
def diskVelWitness : diskVelSubmodule := diskVelBasis 0
theorem diskVelWitness_def : diskVelWitness = diskVelBasis 0 := by rfl
@[simp, grind =] theorem coe_diskVelWitness :
    (diskVelWitness : SobolevH10Vec unitDisk2D) = diskVelMode0 := by
  rw [diskVelWitness_def, coe_diskVelBasis, diskVelModes_zero]

/-- `diskVelWitness` is nonzero in `diskVelSubmodule`. -/
theorem diskVelWitness_ne_zero : diskVelWitness ≠ 0 := by
  rw [diskVelWitness_def]; exact diskVelBasis.ne_zero 0

/-- Coerced to `SobolevH10Vec unitDisk2D`, `diskVelWitness` is nonzero. -/
theorem coe_diskVelWitness_ne_zero : (diskVelWitness : SobolevH10Vec unitDisk2D) ≠ 0 :=
  Subtype.coe_ne_coe.mpr diskVelWitness_ne_zero

/-- `diskVelWitness` has essentially bounded strain rate on `unitDisk2D`. -/
theorem hasBoundedStrain_diskVelWitness :
    HasBoundedStrain (sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D)) :=
  hasBoundedStrain_coe_diskVelSubmodule diskVelWitness

/-- The `L²(unitDisk2D)` symmetric strain norm of `diskVelWitness` is strictly positive. -/
theorem norm_symmStrain_diskVelWitness_pos :
    0 < ‖sobolevSymmStrainL (sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D))‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ coe_diskVelWitness_ne_zero ?_
  exact eq_zero_of_sobolevSymmStrainL_eq_zero isBounded_unitDisk2D (norm_eq_zero.mp h0.symm)

/-- The integral of `strainNormSq` for `diskVelWitness` over `unitDisk2D` is strictly positive. -/
theorem integral_strainNormSq_diskVelWitness_pos :
    0 < ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      strainNormSq (sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D)) x := by
  rw [integral_strainNormSq_eq_norm_sq]; exact sq_pos_of_pos norm_symmStrain_diskVelWitness_pos

/-- The essential-supremum strain norm `strainLInftyNorm` of `diskVelWitness` is strictly
positive. -/
theorem strainLInftyNorm_diskVelWitness_pos :
    0 < strainLInftyNorm (sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D)) := by
  let u := sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D)
  by_contra hnot; push Not at hnot
  have hzero : strainLInftyNorm u = 0 := le_antisymm hnot (strainLInftyNorm_nonneg u)
  have hae_eq : strainNormSq u =ᵐ[volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hasBoundedStrain_diskVelWitness.ae_strainNormSq_le] with x hx
    change strainNormSq u x ≤ strainLInftyNorm u ^ 2 at hx
    rw [hzero, zero_pow two_ne_zero] at hx; exact le_antisymm hx (strainNormSq_nonneg u x)
  have hint0 : ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), strainNormSq u x = 0 := by
    rw [integral_congr_ae hae_eq, setIntegral_const, smul_zero]
  exact integral_strainNormSq_diskVelWitness_pos.ne' hint0

/-- On the inner disk `B(0, 1 / 2) ⊆ unitDisk2D`, the squared Frobenius strain rate of
`diskVelWitness` vanishes almost everywhere because `diskRadialBump ≡ 1` on `B(0, 1 / 2)`. -/
theorem ae_strainNormSq_diskVelWitness_eq_zero_on_innerBall :
    ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)),
      strainNormSq (sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D)) x = 0 := by
  let φ : Fin 2 → 𝓓(unitDisk2D, ℝ) := ![diskRadialBump, 0]
  let u : SobolevH1Vec unitDisk2D := sobolevH10VecInclL (liftTestFunction2D φ)
  have hu_eq : sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D) = u := by
    rw [coe_diskVelWitness]; rfl
  rw [hu_eq]
  have hentry_ae (i j : Fin 2) :
      ∀ᵐ x ∂volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
        sobolevSymmStrainL u i j x = (1 / 2 : ℝ) *
          ((∂_{EuclideanSpace.single j (1 : ℝ)} (φ i) : 𝓓(unitDisk2D, ℝ)) x +
            (∂_{EuclideanSpace.single i (1 : ℝ)} (φ j) : 𝓓(unitDisk2D, ℝ)) x) := by
    rw [sobolevSymmStrainL_apply]
    let p₁ := w1pPartialDerivL j (u i); let p₂ := w1pPartialDerivL i (u j)
    have hp₁ : p₁ = w1pPartialDerivL j (W1p.ofTestFunctionₗ volume unitDisk2D 2 (φ i)) := by
      simp [p₁, u]
    have hp₂ : p₂ = w1pPartialDerivL i (W1p.ofTestFunctionₗ volume unitDisk2D 2 (φ j)) := by
      simp [p₂, u]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (p₁ + p₂), Lp.coeFn_add p₁ p₂,
      hp₁ ▸ w1pPartialDerivL_ofTestFunction_unitDisk2D_ae j (φ i),
      hp₂ ▸ w1pPartialDerivL_ofTestFunction_unitDisk2D_ae i (φ j)] with x hsm hadd hx1 hx2
    change ((1 / 2 : ℝ) • (p₁ + p₂)) x = _
    rw [hsm, Pi.smul_apply, hadd, Pi.add_apply, smul_eq_mul, hx1, hx2]
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆
      (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_unitDisk2D]; exact Metric.ball_subset_ball (by norm_num)
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
      (ae_all_iff.2 fun i ↦ ae_all_iff.2 (hentry_ae i)),
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hx_ball
  have hfd_bump : fderiv ℝ (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
    have hev : (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
      exact diskRadialBump_eq_one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    rw [hev.fderiv_eq, (hasFDerivAt_const (1 : ℝ) x).fderiv]
  have hpart_zero (a b : Fin 2) :
      (∂_{EuclideanSpace.single b (1 : ℝ)} (φ a) : 𝓓(unitDisk2D, ℝ)) x = 0 := by
    rw [TestFunction.lineDerivOp_apply_eq_fderiv]; fin_cases a
    · change fderiv ℝ (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ) x _ = 0
      rw [hfd_bump, zero_apply]
    · change fderiv ℝ ((0 : 𝓓(unitDisk2D, ℝ)) : EuclideanSpace ℝ (Fin 2) → ℝ) x _ = 0
      have h0 : ((0 : 𝓓(unitDisk2D, ℝ)) : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ 0 := rfl
      rw [h0, (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply]
  rw [strainNormSq_apply]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hx i j, hpart_zero i j, hpart_zero j i, add_zero, mul_zero, zero_pow two_ne_zero]

/-- The squared Frobenius strain rate `strainNormSq` of `diskVelWitness` belongs to
`L²(unitDisk2D)`. -/
theorem memLp_two_strainNormSq_diskVelWitness :
    MemLp (strainNormSq (sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D))) 2
      (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let u := sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D)
  refine MemLp.of_bound (aestronglyMeasurable_strainNormSq u) (strainLInftyNorm u ^ 2) ?_
  filter_upwards [hasBoundedStrain_diskVelWitness.ae_strainNormSq_le] with x hx
  rw [Real.norm_of_nonneg (strainNormSq_nonneg u x)]; exact hx

/-- The extended `L²(unitDisk2D)` norm of `strainNormSq` for `diskVelWitness` is strictly
positive. -/
theorem eLpNorm_two_strainNormSq_diskVelWitness_pos :
    0 < eLpNorm (strainNormSq (sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D))) 2
      (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let u := sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D)
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hae0 : strainNormSq u =ᵐ[volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))] 0 :=
    (eLpNorm_eq_zero_iff (by norm_num)).mp h0
  have hint0 : ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), strainNormSq u x = 0 := by
    rw [integral_congr_ae hae0]; simp
  exact integral_strainNormSq_diskVelWitness_pos.ne' hint0

/-- The squared Frobenius strain rate `strainNormSq` of `diskVelWitness` is not almost-everywhere
constant on `unitDisk2D`, ensuring genuinely spatially variable regularized power-law viscosity
whenever `p < 2`. -/
theorem not_ae_const_strainNormSq_diskVelWitness :
    ¬ ∃ c : ℝ,
      strainNormSq (sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D)) =ᵐ[
        volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  let u := sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D)
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
  have hsub : B ⊆ (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_unitDisk2D]; exact Metric.ball_subset_ball (by norm_num)
  have hB_pos : 0 < volume B :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hneBot : (ae (volume.restrict B)).NeBot := by
    rw [ae_neBot]; intro h0
    exact hB_pos.ne' (by simpa using congrArg (fun μ : Measure _ ↦ μ Set.univ) h0)
  have hboth : ∀ᵐ x ∂volume.restrict B, (0 : ℝ) = c := by
    filter_upwards [ae_strainNormSq_diskVelWitness_eq_zero_on_innerBall,
      ae_mono (Measure.restrict_mono hsub le_rfl) hc] with x hx0 hxc
    exact hx0.symm.trans hxc
  obtain ⟨_, rfl⟩ := hboth.exists
  have hint0 : ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), strainNormSq u x = 0 := by
    rw [integral_congr_ae hc, setIntegral_const, smul_zero]
  exact integral_strainNormSq_diskVelWitness_pos.ne' hint0

end VelocityElement

/-! ### Section 3: Conforming 2-Mode Zero-Mean Pressure Subspace `diskPressSubmodule` and
Full-Row-Rank Coupling Matrix `diskCouplingMatrix` -/

section PressureAndCoupling

/-- Each Euclidean coordinate `x ↦ x i` belongs to `L²(unitDisk2D)`. -/
theorem memLp_coord_unitDisk2D (i : Fin 2) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) 2
      (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine MemLp.of_bound (coordCLM2D i).continuous.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem unitDisk2D.isOpen.measurableSet] with x hx
  rw [coe_unitDisk2D, Metric.mem_ball, dist_zero_right] at hx
  exact (PiLp.norm_apply_le x i).trans hx.le

/-- The two linear coordinate pressure modes `x ↦ x₀` and `x ↦ x₁` in `L²(unitDisk2D)`. -/
def diskPressModes (i : Fin 2) :
    Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (memLp_coord_unitDisk2D i).toLp (fun x ↦ x i)
theorem diskPressModes_def (i : Fin 2) :
    diskPressModes i = (memLp_coord_unitDisk2D i).toLp (fun x ↦ x i) := by rfl

/-- Almost everywhere on `unitDisk2D`, `diskPressModes i` evaluates to `x i`. -/
theorem coeFn_diskPressModes (i : Fin 2) :
    (diskPressModes i : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ x i :=
  (memLp_coord_unitDisk2D i).coeFn_toLp

/-- Each linear coordinate pressure mode `diskPressModes i` has vanishing integral over
`unitDisk2D` by central inversion symmetry `x ↦ -x`, and therefore belongs to
`l2ZeroMeanSubmodule unitDisk2D`. -/
theorem diskPressModes_mem_l2ZeroMeanSubmodule (i : Fin 2) :
    diskPressModes i ∈ l2ZeroMeanSubmodule unitDisk2D := by
  rw [mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top measure_unitDisk2D_lt_top,
    integral_congr_ae (coeFn_diskPressModes i), coe_unitDisk2D]
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let negEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.neg ℝ
  have hpre : negEquiv ⁻¹' B = B := by ext x; simp [B, negEquiv]
  have hmp := MeasurePreserving.setIntegral_preimage_emb
    negEquiv.measurePreserving negEquiv.toHomeomorph.measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) B
  rw [hpre] at hmp
  have hneg_fun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (negEquiv x) i) = fun x ↦ -(x i) := rfl
  have hneg : ∫ x in B, (negEquiv x) i = -∫ x in B, x i := by
    rw [hneg_fun]; exact integral_neg (μ := volume.restrict B) (fun x ↦ x i)
  linarith

private theorem sobolevDivH10L_diskVelModes_castSucc (k : Fin 2) :
    sobolevDivH10L (diskVelModes k.castSucc) =
      w1pPartialDerivL k (W1p.ofTestFunctionₗ volume unitDisk2D 2 diskRadialBump) := by
  rw [sobolevDivH10L_apply, sobolevDivL_apply, Fin.sum_univ_two]; fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, diskVelModes_zero,
      sobolevH10VecInclL_apply, diskVelMode0, coe_liftTestFunction2D_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_zero, add_zero]
  · simp only [Fin.mk_one, Fin.isValue, Fin.castSucc_one, diskVelModes_one,
      sobolevH10VecInclL_apply, diskVelMode1, coe_liftTestFunction2D_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_zero, zero_add]

/-- Exact integration-by-parts evaluation of the divergence–pressure pairing on the first two
velocity modes: `-(∇ · φ_k, ψ_i)_{unitDisk2D} = δ_{i,k} ∫_{ℝ²} diskRadialBump`. -/
theorem neg_inner_sobolevDivH10L_diskVelModes_castSucc (k i : Fin 2) :
    -⟪sobolevDivH10L (diskVelModes k.castSucc), diskPressModes i⟫_ℝ =
      if i = k then (∫ x : EuclideanSpace ℝ (Fin 2), diskRadialBump x) else 0 := by
  let ek : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single k (1 : ℝ)
  rw [sobolevDivH10L_diskVelModes_castSucc, L2.inner_def]
  have hcongr :
      ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
        inner ℝ (w1pPartialDerivL k (W1p.ofTestFunctionₗ volume unitDisk2D 2 diskRadialBump) x)
          (diskPressModes i x) =
      ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
        (∂_{ek} diskRadialBump : 𝓓(unitDisk2D, ℝ)) x * x i := by
    refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_ofTestFunction_unitDisk2D_ae k diskRadialBump,
      coeFn_diskPressModes i] with x hx1 hx2
    rw [hx1, hx2, Real.inner_apply]
  have hset :
      ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
        (∂_{ek} diskRadialBump : 𝓓(unitDisk2D, ℝ)) x * x i =
      ∫ x, lineDeriv ℝ (diskRadialBump : EuclideanSpace ℝ (Fin 2) → ℝ) x ek • x i := by
    simpa only [smul_eq_mul, TestFunction.lineDerivOp_apply] using
      setIntegral_smul_eq_integral_smul (μ := volume)
        (w := fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) (∂_{ek} diskRadialBump)
  have hweak : HasWeakLineDerivOn volume unitDisk2D
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) (fun _ ↦ ek i) ek :=
    hasWeakLineDerivOn_of_hasLineDerivAt
      (((coordCLM2D i).continuous.locallyIntegrable).locallyIntegrableOn _)
      (locallyIntegrableOn_const (ek i))
      fun x _ ↦ (coordCLM2D i).hasFDerivAt.hasLineDerivAt ek
  rw [hcongr, hset, hweak.integral_lineDeriv_smul_eq_neg_integral_smul diskRadialBump, neg_neg]
  simp_rw [smul_eq_mul, mul_comm _ (ek i), integral_const_mul]
  have hek : ek i = if i = k then (1 : ℝ) else 0 := by simp [ek, PiLp.single_apply, eq_comm]
  rw [hek]; split_ifs <;> simp

/-- The divergence-free vortex bubble `diskVortexMode` has zero divergence–pressure pairing against
every pressure mode `diskPressModes i`. -/
theorem neg_inner_sobolevDivH10L_diskVortexMode (i : Fin 2) :
    -⟪sobolevDivH10L diskVortexMode, diskPressModes i⟫_ℝ = 0 := by
  rw [sobolevDivH10L_diskVortexMode, inner_zero_left, neg_zero]

/-- The two linear coordinate pressure modes `diskPressModes` are linearly independent over `ℝ` in
`L²(unitDisk2D)`. -/
theorem linearIndependent_diskPressModes : LinearIndependent ℝ diskPressModes := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hpair :
      -⟪sobolevDivH10L (diskVelModes k.castSucc), ∑ i : Fin 2, c i • diskPressModes i⟫_ℝ = 0 := by
    rw [hc, inner_zero_right, neg_zero]
  rw [inner_sum, ← Finset.sum_neg_distrib] at hpair
  have hterm :
      (∑ i : Fin 2, -⟪sobolevDivH10L (diskVelModes k.castSucc), c i • diskPressModes i⟫_ℝ) =
        ∑ i : Fin 2,
          if i = k then c i * (∫ x : EuclideanSpace ℝ (Fin 2), diskRadialBump x) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, ← mul_neg, neg_inner_sobolevDivH10L_diskVelModes_castSucc]
    split_ifs <;> ring
  rw [hterm, Finset.sum_ite_eq' Finset.univ k] at hpair
  simp only [Finset.mem_univ, ↓reduceIte] at hpair
  exact (mul_eq_zero.mp hpair).resolve_right integral_diskRadialBump_pos.ne'

/-- The 2-dimensional conforming pressure subspace `Q_h ⊆ L²(unitDisk2D)` spanned by
`diskPressModes`. -/
@[expose] def diskPressSubmodule :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))) :=
  Submodule.span ℝ (Set.range diskPressModes)
theorem diskPressSubmodule_def :
    diskPressSubmodule = Submodule.span ℝ (Set.range diskPressModes) := by rfl

/-- Every pressure basis mode `diskPressModes i` belongs to `diskPressSubmodule`. -/
theorem diskPressModes_mem_diskPressSubmodule (i : Fin 2) :
    diskPressModes i ∈ diskPressSubmodule :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Conforming zero-mean inclusion `diskPressSubmodule ≤ l2ZeroMeanSubmodule unitDisk2D`. -/
theorem diskPressSubmodule_le_zeroMean :
    diskPressSubmodule ≤ l2ZeroMeanSubmodule unitDisk2D := by
  rw [diskPressSubmodule_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩; exact diskPressModes_mem_l2ZeroMeanSubmodule i

/-- Explicit `Fin 2`-indexed basis of `diskPressSubmodule`. -/
def diskPressBasis : Module.Basis (Fin 2) ℝ diskPressSubmodule :=
  Module.Basis.span linearIndependent_diskPressModes
theorem diskPressBasis_def :
    diskPressBasis = Module.Basis.span linearIndependent_diskPressModes := by rfl
@[simp, grind =] theorem coe_diskPressBasis (i : Fin 2) :
    (diskPressBasis i : Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))) =
      diskPressModes i :=
  Module.Basis.coe_span_apply linearIndependent_diskPressModes i

/-- Finite-dimensionality of the conforming pressure subspace `diskPressSubmodule`. -/
instance instFiniteDimensionalDiskPressSubmodule : FiniteDimensional ℝ diskPressSubmodule :=
  Module.Finite.of_basis diskPressBasis

@[simp] theorem finrank_diskPressSubmodule : Module.finrank ℝ diskPressSubmodule = 2 := by
  rw [Module.finrank_eq_card_basis diskPressBasis, Fintype.card_fin]

/-- Discrete divergence–pressure coupling matrix `B : Matrix (Fin 2) (Fin 3) ℝ` for
`(diskVelBasis, diskPressBasis)`, with entries
`B_{i,j} = -⟪sobolevDivH10L (diskVelBasis j), diskPressBasis i⟫_ℝ`. -/
def diskCouplingMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    -⟪sobolevDivH10L (diskVelBasis j : SobolevH10Vec unitDisk2D),
      (diskPressBasis i :
        Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))⟫_ℝ
theorem diskCouplingMatrix_def :
    diskCouplingMatrix = Matrix.of fun i j ↦
      -⟪sobolevDivH10L (diskVelBasis j : SobolevH10Vec unitDisk2D),
        (diskPressBasis i :
          Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))⟫_ℝ := by rfl
@[simp, grind =] theorem diskCouplingMatrix_apply (i : Fin 2) (j : Fin 3) :
    diskCouplingMatrix i j =
      -⟪sobolevDivH10L (diskVelBasis j : SobolevH10Vec unitDisk2D),
        (diskPressBasis i :
          Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))⟫_ℝ := by rfl

private theorem neg_inner_congr {V H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : V → H) {v₁ v₂ : V} {p₁ p₂ : H} (hv : v₁ = v₂) (hp : p₁ = p₂) :
    -⟪D v₁, p₁⟫_ℝ = -⟪D v₂, p₂⟫_ℝ := by rw [hv, hp]
private theorem diskCouplingMatrix_eq_neg_inner_modes (i : Fin 2) (j : Fin 3) :
    diskCouplingMatrix i j = -⟪sobolevDivH10L (diskVelModes j), diskPressModes i⟫_ℝ :=
  (diskCouplingMatrix_apply i j).trans
    (neg_inner_congr (sobolevDivH10L (Ω := unitDisk2D)) (coe_diskVelBasis j) (coe_diskPressBasis i))

/-- Explicit entry formula on the first two columns `k.castSucc` (`k : Fin 2`) of
`diskCouplingMatrix`. -/
theorem diskCouplingMatrix_castSucc (i k : Fin 2) :
    diskCouplingMatrix i k.castSucc =
      if i = k then (∫ x : EuclideanSpace ℝ (Fin 2), diskRadialBump x) else 0 := by
  rw [diskCouplingMatrix_eq_neg_inner_modes]
  exact neg_inner_sobolevDivH10L_diskVelModes_castSucc k i

/-- The third column of `diskCouplingMatrix` vanishes identically because `diskVortexMode` is
divergence-free. -/
theorem diskCouplingMatrix_two (i : Fin 2) : diskCouplingMatrix i 2 = 0 := by
  rw [diskCouplingMatrix_eq_neg_inner_modes, diskVelModes_two,
    neg_inner_sobolevDivH10L_diskVortexMode]

/-- The `2 × 3` discrete coupling matrix `diskCouplingMatrix` has full row rank over `ℝ`. -/
theorem hasFullRowRank_diskCouplingMatrix : diskCouplingMatrix.HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec]; intro y
  let I : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), diskRadialBump x
  have hI : I ≠ 0 := integral_diskRadialBump_pos.ne'
  refine ⟨![y 0 / I, y 1 / I, 0], ?_⟩
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  rw [h0, h1, diskCouplingMatrix_castSucc, diskCouplingMatrix_castSucc, diskCouplingMatrix_two]
  change (if i = 0 then I else 0) * (y 0 / I) +
    (if i = 1 then I else 0) * (y 1 / I) + 0 * 0 = y i
  fin_cases i
  · have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, h01, zero_mul, add_zero]
    exact mul_div_cancel₀ (y 0) hI
  · have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [Fin.mk_one, Fin.isValue, h10, ↓reduceIte, zero_mul, zero_add, add_zero]
    exact mul_div_cancel₀ (y 1) hI

private theorem neg_inner_eq_transpose_mulVec_of_sum {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (B : Matrix (Fin 2) (Fin 3) ℝ) (d q p0 p1 : H)
    (c : Fin 2 → ℝ) (j : Fin 3) (hq : q = c 0 • p0 + c 1 • p1)
    (hB0 : B 0 j = -⟪d, p0⟫_ℝ) (hB1 : B 1 j = -⟪d, p1⟫_ℝ) :
    -⟪d, q⟫_ℝ = (Bᵀ *ᵥ c) j := by
  rw [hq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.transpose_apply, hB0, hB1]
  ring

/-- Inf–sup non-degeneracy of `(diskVelSubmodule, diskPressSubmodule)`: every nonzero discrete
pressure `q ∈ diskPressSubmodule` has nonzero divergence pairing with some discrete velocity field
`u ∈ diskVelSubmodule`. -/
theorem exists_diskVelSubmodule_pairing_ne_zero
    {q : Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))}
    (hq_mem : q ∈ diskPressSubmodule) (hq_ne : q ≠ 0) :
    ∃ u ∈ diskVelSubmodule, u ≠ 0 ∧ -⟪sobolevDivH10L u, q⟫_ℝ ≠ 0 := by
  let q_sub : diskPressSubmodule := ⟨q, hq_mem⟩
  have hq_sub_ne : q_sub ≠ 0 := Subtype.coe_ne_coe.mp hq_ne
  let c : Fin 2 → ℝ := diskPressBasis.equivFun q_sub
  have hc_ne : c ≠ 0 := fun h0 ↦ hq_sub_ne (diskPressBasis.equivFun.map_eq_zero_iff.mp h0)
  have hmul_ne : diskCouplingMatrixᵀ *ᵥ c ≠ 0 :=
    mt (hasFullRowRank_diskCouplingMatrix.transpose_mulVec_eq_zero_iff).mp hc_ne
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, (diskCouplingMatrixᵀ *ᵥ c) j ≠ 0 := Function.ne_iff.mp hmul_ne
  refine ⟨diskVelModes j, diskVelModes_mem_diskVelSubmodule j, ?_, ?_⟩
  · have hcoe : (diskVelBasis j : SobolevH10Vec unitDisk2D) = diskVelModes j := coe_diskVelBasis j
    rw [← hcoe]; exact Subtype.coe_ne_coe.mpr (diskVelBasis.ne_zero j)
  · have hq_sum : q = c 0 • diskPressModes 0 + c 1 • diskPressModes 1 := by
      have hsub : q_sub = c 0 • diskPressBasis 0 + c 1 • diskPressBasis 1 := by
        simpa only [Fin.sum_univ_two] using (diskPressBasis.sum_equivFun q_sub).symm
      have hval : q = ((c 0 • diskPressBasis 0 + c 1 • diskPressBasis 1 : diskPressSubmodule) :
          Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))) :=
        congrArg Subtype.val hsub
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
        coe_diskPressBasis, coe_diskPressBasis] at hval
      exact hval
    have hval := neg_inner_eq_transpose_mulVec_of_sum diskCouplingMatrix
      (sobolevDivH10L (diskVelModes j)) q (diskPressModes 0) (diskPressModes 1) c j hq_sum
      (diskCouplingMatrix_eq_neg_inner_modes 0 j) (diskCouplingMatrix_eq_neg_inner_modes 1 j)
    exact fun h0 ↦ hj (hval.symm.trans h0)

/-- Non-trivial discrete divergence-free kernel in `diskVelSubmodule`, witnessed by
`diskVortexMode`. -/
theorem exists_diskVelSubmodule_div_eq_zero :
    ∃ u ∈ diskVelSubmodule, u ≠ 0 ∧ sobolevDivH10L u = 0 :=
  ⟨diskVortexMode, diskVortexMode_mem_diskVelSubmodule, diskVortexMode_ne_zero,
    sobolevDivH10L_diskVortexMode⟩

end PressureAndCoupling

/-! ### Section 4: Manufactured Power-Law Benchmark Fields
(`belenkiVelocity`, `belenkiRotationalVelocity`, `belenkiPressure`) -/

section BelenkiBenchmark

/-- Two-dimensional manufactured velocity field `u(x) = ‖x‖^{a - 1} • (x₀, -x₁)` of
Section 5.1.1. -/
def belenkiVelocity (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖x‖ ^ (a - 1) • WithLp.toLp 2 ![x 0, -x 1]
theorem belenkiVelocity_def (a : ℝ) :
    belenkiVelocity a = fun x ↦ ‖x‖ ^ (a - 1) • WithLp.toLp 2 ![x 0, -x 1] := by rfl
@[simp, grind =] theorem belenkiVelocity_apply (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    belenkiVelocity a x = ‖x‖ ^ (a - 1) • WithLp.toLp 2 ![x 0, -x 1] := by rfl

/-- Two-dimensional manufactured pressure field `π(x) = ‖x‖^b` of Section 5.1.1. -/
def belenkiPressure (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ b
theorem belenkiPressure_def (b : ℝ) : belenkiPressure b = fun x ↦ ‖x‖ ^ b := by rfl
@[simp, grind =] theorem belenkiPressure_apply (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    belenkiPressure b x = ‖x‖ ^ b := by rfl

private def reflCLM2D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (coordCLM2D 0).smulRight (EuclideanSpace.single 0 1) -
    (coordCLM2D 1).smulRight (EuclideanSpace.single 1 1)
private theorem reflCLM2D_eq_toLp (x : EuclideanSpace ℝ (Fin 2)) :
    reflCLM2D x = WithLp.toLp 2 ![x 0, -x 1] := by ext i; fin_cases i <;> simp [reflCLM2D]
private theorem norm_reflCLM2D (x : EuclideanSpace ℝ (Fin 2)) : ‖reflCLM2D x‖ = ‖x‖ := by
  refine le_antisymm
    (le_of_sq_le_sq (by rw [norm_sq_eq_add_sq_2D, norm_sq_eq_add_sq_2D, reflCLM2D_eq_toLp]; simp)
      (norm_nonneg x))
    (le_of_sq_le_sq (by rw [norm_sq_eq_add_sq_2D, norm_sq_eq_add_sq_2D, reflCLM2D_eq_toLp]; simp)
      (norm_nonneg (reflCLM2D x)))

/-- Positive radial homogeneity `belenkiVelocity a (r • x) = r^a • belenkiVelocity a x` for
`0 < r`. -/
theorem belenkiVelocity_smul {r : ℝ} (hr : 0 < r) (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    belenkiVelocity a (r • x) = r ^ a • belenkiVelocity a x := by
  simp only [belenkiVelocity_apply, ← reflCLM2D_eq_toLp]
  rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg x),
    map_smul, smul_smul, smul_smul]
  congr 1
  calc r ^ (a - 1) * ‖x‖ ^ (a - 1) * r
      = (r ^ (a - 1) * r ^ (1 : ℝ)) * ‖x‖ ^ (a - 1) := by rw [Real.rpow_one]; ring
    _ = r ^ a * ‖x‖ ^ (a - 1) := by rw [← Real.rpow_add hr, sub_add_cancel]

/-- Positive radial homogeneity `belenkiPressure b (r • x) = r^b * belenkiPressure b x` for
`0 < r`. -/
theorem belenkiPressure_smul {r : ℝ} (hr : 0 < r) (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    belenkiPressure b (r • x) = r ^ b * belenkiPressure b x := by
  rw [belenkiPressure_apply, belenkiPressure_apply, norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg x)]

/-- Euclidean norm identity `‖belenkiVelocity a x‖ = ‖x‖^a` whenever `x ≠ 0` or `a ≠ 0`. -/
theorem norm_belenkiVelocity {a : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (h : x ≠ 0 ∨ a ≠ 0) :
    ‖belenkiVelocity a x‖ = ‖x‖ ^ a := by
  rw [belenkiVelocity_apply, ← reflCLM2D_eq_toLp, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), norm_reflCLM2D]
  rcases eq_or_ne x 0 with rfl | hx
  · rcases h with hx0 | ha0
    · exact (hx0 rfl).elim
    · rw [norm_zero, mul_zero, Real.zero_rpow ha0]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    calc ‖x‖ ^ (a - 1) * ‖x‖
        = ‖x‖ ^ (a - 1) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖x‖ ^ a := by rw [← Real.rpow_add hpos, sub_add_cancel]

/-- Euclidean norm identity `‖belenkiVelocity a x‖ = ‖x‖^a` away from the origin (`x ≠ 0`). -/
theorem norm_belenkiVelocity_of_ne_zero (a : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖belenkiVelocity a x‖ = ‖x‖ ^ a :=
  norm_belenkiVelocity (Or.inl hx)

/-- Euclidean norm identity `‖belenkiVelocity a x‖ = ‖x‖^a` everywhere on `ℝ²` when `0 < a`. -/
theorem norm_belenkiVelocity_of_pos {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖belenkiVelocity a x‖ = ‖x‖ ^ a :=
  norm_belenkiVelocity (Or.inr ha.ne')

private theorem hasFDerivAt_norm_rpow_2D (p : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ p)
      ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ p) = fun y ↦ (‖y‖ ^ 2) ^ (p / 2) := by
    ext y; rw [(Real.rpow_natCast ‖y‖ 2).symm, ← Real.rpow_mul (norm_nonneg y)]; congr 1; ring
  rw [heq]
  have hdr : HasDerivAt (fun s : ℝ ↦ s ^ (p / 2))
      ((p / 2) * (‖x‖ ^ 2) ^ (p / 2 - 1)) (‖x‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  refine (hdr.comp_hasFDerivAt x (hasFDerivAt_id x).norm_sq).congr_fderiv ?_
  have hrpow : (‖x‖ ^ 2) ^ (p / 2 - 1) = ‖x‖ ^ (p - 2) := by
    rw [(Real.rpow_natCast ‖x‖ 2).symm, ← Real.rpow_mul (norm_nonneg x)]; congr 1; ring
  ext v
  simp only [smul_apply, comp_id, id_eq, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, smul_eq_mul, hrpow]; ring

private theorem hasFDerivAt_belenkiVelocity (a : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (belenkiVelocity a)
      (‖x‖ ^ (a - 1) • reflCLM2D +
        (((a - 1) * ‖x‖ ^ (a - 3)) • innerSL ℝ x).smulRight (reflCLM2D x)) x := by
  have hfun : belenkiVelocity a = fun y ↦ ‖y‖ ^ (a - 1) • reflCLM2D y := by
    ext y i; rw [belenkiVelocity_apply, ← reflCLM2D_eq_toLp]
  rw [hfun]
  have hexp : a - 1 - 2 = a - 3 := by ring
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (a - 1))
      (((a - 1) * ‖x‖ ^ (a - 3)) • innerSL ℝ x) x := by
    simpa only [hexp] using hasFDerivAt_norm_rpow_2D (a - 1) hx
  exact hpow.smul reflCLM2D.hasFDerivAt

/-- Classical Fréchet differentiability of `belenkiVelocity a` at every nonzero point `x ≠ 0`. -/
theorem differentiableAt_belenkiVelocity (a : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    DifferentiableAt ℝ (belenkiVelocity a) x :=
  (hasFDerivAt_belenkiVelocity a hx).differentiableAt

/-- Classical Fréchet differentiability of `belenkiPressure b` at every nonzero point `x ≠ 0`. -/
theorem differentiableAt_belenkiPressure (b : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    DifferentiableAt ℝ (belenkiPressure b) x :=
  (hasFDerivAt_norm_rpow_2D b hx).differentiableAt

/-- Sum of diagonal Jacobian entries `∂₀ u₀(x) + ∂₁ u₁(x)` of `belenkiVelocity a` away from `0`. -/
theorem sum_diag_fderiv_belenkiVelocity (a : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (∑ i : Fin 2, fderiv ℝ (belenkiVelocity a) x (EuclideanSpace.single i (1 : ℝ)) i) =
      (a - 1) * ‖x‖ ^ (a - 3) * (x 0 ^ 2 - x 1 ^ 2) := by
  rw [(hasFDerivAt_belenkiVelocity a hx).fderiv, Fin.sum_univ_two]
  simp only [add_apply, smul_apply, smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hr : reflCLM2D (EuclideanSpace.single 0 1) 0 = 1 ∧
      reflCLM2D (EuclideanSpace.single 1 1) 1 = -1 ∧
      reflCLM2D x 0 = x 0 ∧ reflCLM2D x 1 = -x 1 := by simp [reflCLM2D]
  rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]; ring

/-- Exact classical divergence / Fréchet-derivative trace formula
`tr(Df(x)) = (a - 1) * ‖x‖^(a - 3) * (x₀² - x₁²)` for `belenkiVelocity a` at every `x ≠ 0`. -/
theorem trace_fderiv_belenkiVelocity (a : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (fderiv ℝ (belenkiVelocity a) x).toLinearMap =
      (a - 1) * ‖x‖ ^ (a - 3) * (x 0 ^ 2 - x 1 ^ 2) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  have hsum :
      (∑ i : Fin 2, ⟪EuclideanSpace.basisFun (Fin 2) ℝ i,
        (fderiv ℝ (belenkiVelocity a) x).toLinearMap (EuclideanSpace.basisFun (Fin 2) ℝ i)⟫_ℝ) =
      ∑ i : Fin 2, fderiv ℝ (belenkiVelocity a) x (EuclideanSpace.single i (1 : ℝ)) i :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [hsum]; exact sum_diag_fderiv_belenkiVelocity a hx

/-- At exponent `a = 1`, `belenkiVelocity 1` has identically zero classical divergence away from
the origin. -/
@[simp] theorem trace_fderiv_belenkiVelocity_one {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (fderiv ℝ (belenkiVelocity 1) x).toLinearMap = 0 := by
  rw [trace_fderiv_belenkiVelocity 1 hx]; ring

private theorem halfZero_trace_fderiv_belenkiVelocity_spec {a : ℝ} (ha : a ≠ 1) :
    ‖(WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 ∧
      (WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (fderiv ℝ (belenkiVelocity a)
          (WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2))).toLinearMap ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hx₀_0 : x₀ 0 = 1 / 2 := rfl
  have hx₀_1 : x₀ 1 = 0 := rfl
  have hnorm_sq : ‖x₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [norm_sq_eq_add_sq_2D, hx₀_0, hx₀_1]; ring
  have hnorm : ‖x₀‖ = 1 / 2 := by nlinarith [norm_nonneg x₀]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨hnorm, hx₀_ne, ?_⟩
  rw [trace_fderiv_belenkiVelocity a hx₀_ne, hnorm, hx₀_0, hx₀_1]
  have hrpow_pos : 0 < (1 / 2 : ℝ) ^ (a - 3) := Real.rpow_pos_of_pos (by norm_num) (a - 3)
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha) hrpow_pos.ne') (by norm_num)

/-- Whenever `a ≠ 1`, there exists an interior point `x ∈ unitDisk2D` with `x ≠ 0` at which the
classical divergence `tr(Df(x))` of `belenkiVelocity a` is nonzero. -/
theorem exists_mem_unitDisk2D_trace_fderiv_belenkiVelocity_ne_zero {a : ℝ} (ha : a ≠ 1) :
    ∃ x ∈ (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      x ≠ 0 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (fderiv ℝ (belenkiVelocity a) x).toLinearMap ≠ 0 := by
  obtain ⟨hnorm, hx₀_ne, htr⟩ := halfZero_trace_fderiv_belenkiVelocity_spec ha
  refine ⟨WithLp.toLp 2 ![1 / 2, 0], ?_, hx₀_ne, htr⟩
  rw [coe_unitDisk2D, Metric.mem_ball, dist_zero_right, hnorm]; norm_num

/-- Whenever `a ≠ 1`, there exists a nonzero point `x` in the open square `(-1, 1) × (-1, 1) ⊆ ℝ²`
at which the classical divergence `tr(Df(x))` of `belenkiVelocity a` is nonzero. -/
theorem exists_mem_belenkiSquare_trace_fderiv_belenkiVelocity_ne_zero {a : ℝ} (ha : a ≠ 1) :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      (x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1) ∧
      x ≠ 0 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (fderiv ℝ (belenkiVelocity a) x).toLinearMap ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hx₀_0 : x₀ 0 = 1 / 2 := rfl
  have hx₀_1 : x₀ 1 = 0 := rfl
  exact ⟨x₀,
    ⟨by rw [hx₀_0]; constructor <;> norm_num, by rw [hx₀_1]; constructor <;> norm_num⟩,
    (halfZero_trace_fderiv_belenkiVelocity_spec ha).2⟩

/-- Solenoidal two-dimensional rotational velocity field `u(x) = ‖x‖^{a - 1} • (x₁, -x₀)` of
Belenki et al. (2012). -/
def belenkiRotationalVelocity (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖x‖ ^ (a - 1) • WithLp.toLp 2 ![x 1, -x 0]
theorem belenkiRotationalVelocity_def (a : ℝ) :
    belenkiRotationalVelocity a = fun x ↦ ‖x‖ ^ (a - 1) • WithLp.toLp 2 ![x 1, -x 0] := by rfl
@[simp, grind =] theorem belenkiRotationalVelocity_apply (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    belenkiRotationalVelocity a x = ‖x‖ ^ (a - 1) • WithLp.toLp 2 ![x 1, -x 0] := by rfl

private def rotCLM2D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (coordCLM2D 1).smulRight (EuclideanSpace.single 0 1) -
    (coordCLM2D 0).smulRight (EuclideanSpace.single 1 1)
private theorem rotCLM2D_eq_toLp (x : EuclideanSpace ℝ (Fin 2)) :
    rotCLM2D x = WithLp.toLp 2 ![x 1, -x 0] := by ext i; fin_cases i <;> simp [rotCLM2D]
private theorem norm_rotCLM2D (x : EuclideanSpace ℝ (Fin 2)) : ‖rotCLM2D x‖ = ‖x‖ := by
  have h0 : rotCLM2D x 0 = x 1 := by simp [rotCLM2D]
  have h1 : rotCLM2D x 1 = -x 0 := by simp [rotCLM2D]
  have hsq : ‖rotCLM2D x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_add_sq_2D, norm_sq_eq_add_sq_2D, h0, h1]; ring
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg x))
    (le_of_sq_le_sq hsq.ge (norm_nonneg (rotCLM2D x)))

/-- Positive radial homogeneity
`belenkiRotationalVelocity a (r • x) = r^a • belenkiRotationalVelocity a x` for `0 < r`. -/
theorem belenkiRotationalVelocity_smul {r : ℝ} (hr : 0 < r) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    belenkiRotationalVelocity a (r • x) = r ^ a • belenkiRotationalVelocity a x := by
  simp only [belenkiRotationalVelocity_apply, ← rotCLM2D_eq_toLp]
  rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg x),
    map_smul, smul_smul, smul_smul]
  congr 1
  calc r ^ (a - 1) * ‖x‖ ^ (a - 1) * r
      = (r ^ (a - 1) * r ^ (1 : ℝ)) * ‖x‖ ^ (a - 1) := by rw [Real.rpow_one]; ring
    _ = r ^ a * ‖x‖ ^ (a - 1) := by rw [← Real.rpow_add hr, sub_add_cancel]

/-- Euclidean norm identity `‖belenkiRotationalVelocity a x‖ = ‖x‖^a` whenever `x ≠ 0` or
`a ≠ 0`. -/
theorem norm_belenkiRotationalVelocity {a : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h : x ≠ 0 ∨ a ≠ 0) :
    ‖belenkiRotationalVelocity a x‖ = ‖x‖ ^ a := by
  rw [belenkiRotationalVelocity_apply, ← rotCLM2D_eq_toLp, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), norm_rotCLM2D]
  rcases eq_or_ne x 0 with rfl | hx
  · rcases h with hx0 | ha0
    · exact (hx0 rfl).elim
    · rw [norm_zero, mul_zero, Real.zero_rpow ha0]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    calc ‖x‖ ^ (a - 1) * ‖x‖
        = ‖x‖ ^ (a - 1) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖x‖ ^ a := by rw [← Real.rpow_add hpos, sub_add_cancel]

private theorem hasFDerivAt_belenkiRotationalVelocity (a : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) :
    HasFDerivAt (belenkiRotationalVelocity a)
      (‖x‖ ^ (a - 1) • rotCLM2D +
        (((a - 1) * ‖x‖ ^ (a - 3)) • innerSL ℝ x).smulRight (rotCLM2D x)) x := by
  have hfun : belenkiRotationalVelocity a = fun y ↦ ‖y‖ ^ (a - 1) • rotCLM2D y := by
    ext y i; rw [belenkiRotationalVelocity_apply, ← rotCLM2D_eq_toLp]
  rw [hfun]
  have hexp : a - 1 - 2 = a - 3 := by ring
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (a - 1))
      (((a - 1) * ‖x‖ ^ (a - 3)) • innerSL ℝ x) x := by
    simpa only [hexp] using hasFDerivAt_norm_rpow_2D (a - 1) hx
  exact hpow.smul rotCLM2D.hasFDerivAt

/-- Classical Fréchet differentiability of `belenkiRotationalVelocity a` at every nonzero point
`x ≠ 0`. -/
theorem differentiableAt_belenkiRotationalVelocity (a : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) :
    DifferentiableAt ℝ (belenkiRotationalVelocity a) x :=
  (hasFDerivAt_belenkiRotationalVelocity a hx).differentiableAt

/-- Away from the origin (`x ≠ 0`), the rotational velocity field `belenkiRotationalVelocity a` is
classically divergence-free (`tr(Df(x)) = 0`) for every exponent `a : ℝ`. -/
theorem trace_fderiv_belenkiRotationalVelocity (a : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (fderiv ℝ (belenkiRotationalVelocity a) x).toLinearMap = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  have hsum :
      (∑ i : Fin 2, ⟪EuclideanSpace.basisFun (Fin 2) ℝ i,
        (fderiv ℝ (belenkiRotationalVelocity a) x).toLinearMap
          (EuclideanSpace.basisFun (Fin 2) ℝ i)⟫_ℝ) =
      ∑ i : Fin 2, fderiv ℝ (belenkiRotationalVelocity a) x (EuclideanSpace.single i (1 : ℝ)) i :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [hsum, (hasFDerivAt_belenkiRotationalVelocity a hx).fderiv, Fin.sum_univ_two]
  simp only [add_apply, smul_apply, smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hr : rotCLM2D (EuclideanSpace.single 0 1) 0 = 0 ∧
      rotCLM2D (EuclideanSpace.single 1 1) 1 = 0 ∧
      rotCLM2D x 0 = x 1 ∧ rotCLM2D x 1 = -x 0 := by simp [rotCLM2D]
  rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]; ring

end BelenkiBenchmark

end Papers.arxiv_2307_14688
