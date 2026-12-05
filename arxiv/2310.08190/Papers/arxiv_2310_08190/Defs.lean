module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Rouleux, "Tunneling for a
   semi-classical magnetic Schrödinger operator with symmetries", arXiv:2310.08190 (v1),
   https://arxiv.org/abs/2310.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Core Definitions for Semi-Classical Magnetic Schrödinger Operators

This module defines the magnetic momentum operator, complex Laplacian, semi-classical magnetic
Schrödinger operator, $U(1)$ quantum current, and standing domain, well, eikonal, ground-state,
and current-phase orthogonality predicates for `Papers/arxiv_2310_08190/` (arXiv:2310.08190 (v1)),
verified under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2310_08190.magMomentum`, `complexLaplacian`, `magSchrodingerOp`: semi-classical
  magnetic momentum, Euclidean complex Laplacian, and magnetic Schrödinger operator.
* `Papers.arxiv_2310_08190.quantumCurrent`: $U(1)$ quantum current $J_u$.
* `Papers.arxiv_2310_08190.agmonSublevelSet`, `agmonPathLength`, `IsEikonalSubsolution`,
  `IsExactAgmonDistanceAt`, `IsNonDegenerateWell`, `IsNonDegenerateMagneticWell`,
  `IsNormalizedDirichletGroundState`, `IsNormalizedWholeSpaceGroundState`,
  `SolvesCurrentPhaseOrthogonality`: standing predicates and Agmon-distance characterization.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08190

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section MagneticOperators

variable {d : ℕ}

/-- Semi-classical magnetic momentum $(h D_x - \mu A(x)) u$ at $x \in \mathbb{R}^d$, where
$D_x = -i \nabla_x$. -/
def magMomentum (h μ : ℝ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j ↦
    (-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
      ((μ * A x j : ℝ) : ℂ) * u x

/-- Function-level unfolding of `magMomentum`. -/
theorem magMomentum_def (h μ : ℝ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    magMomentum h μ A u = fun x ↦ WithLp.toLp 2 fun j ↦
      (-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
        ((μ * A x j : ℝ) : ℂ) * u x := by rfl

/-- Pointwise evaluation of `magMomentum`. -/
@[simp] theorem magMomentum_apply (h μ : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    magMomentum h μ A u x = WithLp.toLp 2 fun j ↦
      (-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
        ((μ * A x j : ℝ) : ℂ) * u x := by rfl

/-- Squared Euclidean norm of the magnetic momentum vector. -/
theorem norm_sq_magMomentum (h μ : ℝ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖magMomentum h μ A u x‖ ^ 2 = ∑ j : Fin d,
      ‖(-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
        ((μ * A x j : ℝ) : ℂ) * u x‖ ^ 2 := by
  rw [magMomentum_apply, EuclideanSpace.norm_sq_eq]

/-- Additivity of `magMomentum` for differentiable functions at `x`. -/
theorem magMomentum_add (h μ : ℝ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    magMomentum h μ A (u₁ + u₂) x = magMomentum h μ A u₁ x + magMomentum h μ A u₂ x := by
  ext j
  simp only [magMomentum_apply, PiLp.add_apply, Pi.add_apply, fderiv_add hu₁ hu₂,
    add_apply, WithLp.ofLp_toLp]
  ring

/-- Complex scalar homogeneity of `magMomentum`. -/
theorem magMomentum_const_smul (h μ : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℂ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    magMomentum h μ A (c • u) x = c • magMomentum h μ A u x := by
  ext j
  simp only [magMomentum_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
    fderiv_const_smul_field, smul_apply, WithLp.ofLp_toLp]
  ring

/-- Simplification of `magMomentum` when the magnetic vector potential vanishes. -/
theorem magMomentum_zero_A (h μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    magMomentum h μ 0 u x = WithLp.toLp 2 fun j ↦
      (-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) := by
  ext j; simp [magMomentum_apply]

/-- Euclidean Laplacian on complex-valued functions on $\mathbb{R}^d$. -/
def complexLaplacian (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Laplacian.laplacian u x

/-- Function-level unfolding of `complexLaplacian`. -/
theorem complexLaplacian_def (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    complexLaplacian u = Laplacian.laplacian u := by rfl

/-- Pointwise evaluation of `complexLaplacian`. -/
@[simp] theorem complexLaplacian_apply (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexLaplacian u x = Laplacian.laplacian u x := by rfl

/-- Coordinate second-derivative representation of `complexLaplacian` for $C^2$ functions. -/
theorem complexLaplacian_eq_sum_fderiv {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    complexLaplacian u x = ∑ j : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
  rw [complexLaplacian_apply, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
    hfd.hasFDerivAt
  have hcomp_eq : fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x =
      (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).comp
        (fderiv ℝ (fderiv ℝ u) x) := by
    simpa [Function.comp_def, ContinuousLinearMap.apply_apply] using hcomp.fderiv
  rw [EuclideanSpace.basisFun_apply, ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, hcomp_eq]
  rfl

/-- Semi-classical magnetic Schrödinger operator
$P_A(x, h D_x) u = (h D_x - \mu A(x))^2 u + V(x) u$. -/
def magSchrodingerOp (h μ : ℝ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (∑ j : Fin d, ((-Complex.I * (h : ℂ)) *
      fderiv ℝ (fun y ↦ magMomentum h μ A u y j) x (EuclideanSpace.single j 1) -
    ((μ * A x j : ℝ) : ℂ) * magMomentum h μ A u x j)) + (V x : ℂ) * u x

/-- Function-level unfolding of `magSchrodingerOp`. -/
theorem magSchrodingerOp_def (h μ : ℝ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    magSchrodingerOp h μ A V u = fun x ↦ (∑ j : Fin d, ((-Complex.I * (h : ℂ)) *
        fderiv ℝ (fun y ↦ magMomentum h μ A u y j) x (EuclideanSpace.single j 1) -
      ((μ * A x j : ℝ) : ℂ) * magMomentum h μ A u x j)) + (V x : ℂ) * u x := by rfl

/-- Pointwise evaluation of `magSchrodingerOp`. -/
@[simp] theorem magSchrodingerOp_apply (h μ : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    magSchrodingerOp h μ A V u x = (∑ j : Fin d, ((-Complex.I * (h : ℂ)) *
        fderiv ℝ (fun y ↦ magMomentum h μ A u y j) x (EuclideanSpace.single j 1) -
      ((μ * A x j : ℝ) : ℂ) * magMomentum h μ A u x j)) + (V x : ℂ) * u x := by rfl

private lemma fderiv_magMomentum_coord (h μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hA : ContDiffAt ℝ 1 A x) (j : Fin d) :
    fderiv ℝ (fun y ↦ magMomentum h μ A u y j) x (EuclideanSpace.single j 1) =
      (-Complex.I * (h : ℂ)) * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single j 1) -
        (((μ * A x j : ℝ) : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) +
          u x * ((μ : ℂ) * (fderiv ℝ (fun y ↦ A y j) x (EuclideanSpace.single j 1) : ℂ))) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  let ev := ContinuousLinearMap.apply ℝ ℂ e
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hAj : DifferentiableAt ℝ (fun y ↦ A y j) x :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt.comp x
      (hA.differentiableAt (by simp))
  have h1_base : HasFDerivAt (fun y ↦ fderiv ℝ u y e) (ev.comp (fderiv ℝ (fderiv ℝ u) x)) x := by
    simpa [Function.comp_def, ContinuousLinearMap.apply_apply, ev] using
      (ev.hasFDerivAt.comp x hfd.hasFDerivAt)
  have h2a : HasFDerivAt (fun y ↦ ((μ * A y j : ℝ) : ℂ))
      ((μ : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ A y j) x))) x := by
    simpa [Complex.ofRealCLM_apply, mul_comm] using
      (Complex.ofRealCLM.hasFDerivAt.comp x hAj.hasFDerivAt).const_mul (μ : ℂ)
  have hsub :
      HasFDerivAt
        (fun y ↦ (-Complex.I * (h : ℂ)) * fderiv ℝ u y e - ((μ * A y j : ℝ) : ℂ) * u y) _ x :=
    (h1_base.const_mul (-Complex.I * (h : ℂ))).sub (h2a.mul hu1.hasFDerivAt)
  have hfun : (fun y ↦ magMomentum h μ A u y j) =
      (fun y ↦ (-Complex.I * (h : ℂ)) * fderiv ℝ u y e - ((μ * A y j : ℝ) : ℂ) * u y) := rfl
  rw [hfun, hsub.fderiv, h1_base.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Complex.ofRealCLM_apply, ev, e]

/-- Expanded coordinate formula for the magnetic Schrödinger operator $P_A(x, h D_x) u$. -/
theorem magSchrodingerOp_eq_expanded (h μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hA : ContDiffAt ℝ 1 A x) :
    magSchrodingerOp h μ A V u x =
      -((h : ℂ) ^ 2) * complexLaplacian u x +
        2 * Complex.I * (h : ℂ) * (μ : ℂ) *
          (∑ j : Fin d, (A x j : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1)) +
        (Complex.I * (h : ℂ) * (μ : ℂ) * (fderivDivergence A x : ℂ) +
          ((μ : ℂ) ^ 2 * (‖A x‖ ^ 2 : ℂ) + (V x : ℂ))) * u x := by
  have hterm : ∀ j : Fin d,
      (-Complex.I * (h : ℂ)) *
          fderiv ℝ (fun y ↦ magMomentum h μ A u y j) x (EuclideanSpace.single j 1) -
        ((μ * A x j : ℝ) : ℂ) * magMomentum h μ A u x j =
      -((h : ℂ) ^ 2) * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single j 1) +
        2 * Complex.I * (h : ℂ) * (μ : ℂ) *
          ((A x j : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1)) +
        Complex.I * (h : ℂ) * (μ : ℂ) *
          (fderiv ℝ (fun y ↦ A y j) x (EuclideanSpace.single j 1) : ℂ) * u x +
        (μ : ℂ) ^ 2 * (A x j : ℂ) ^ 2 * u x := by
    intro j
    rw [fderiv_magMomentum_coord h μ hu hA j, magMomentum_apply]
    push_cast
    linear_combination (h : ℂ) ^ 2 * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single j 1) * Complex.I_sq
  have hAnorm : (‖A x‖ : ℂ) ^ 2 = ∑ j : Fin d, (A x j : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]; push_cast; rfl
  rw [magSchrodingerOp_apply, Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [complexLaplacian_eq_sum_fderiv hu, MeasureTheory.fderivDivergence_apply, hAnorm]
  push_cast; ring

/-- When $A = 0$, the magnetic Schrödinger operator reduces to $-h^2 \Delta u + V u$. -/
theorem magSchrodingerOp_zero_A (h μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) :
    magSchrodingerOp h μ 0 V u x =
      -((h : ℂ) ^ 2) * complexLaplacian u x + (V x : ℂ) * u x := by
  have hA : ContDiffAt ℝ 1 (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x :=
    contDiffAt_const
  rw [magSchrodingerOp_eq_expanded h μ V hu hA]
  simp [MeasureTheory.fderivDivergence_apply]

end MagneticOperators

section QuantumCurrent

variable {d : ℕ}

/-- $U(1)$ quantum current $J_u(x)$ with $j$-th component
$2\,\mathrm{Im}(\partial_j u(x)\,\overline{u(x)})$. -/
def quantumCurrent (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦
    2 * (fderiv ℝ u x (EuclideanSpace.single j 1) * starRingEnd ℂ (u x)).im

/-- Function-level unfolding of `quantumCurrent`. -/
theorem quantumCurrent_def (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    quantumCurrent u = fun x ↦ WithLp.toLp 2 fun j ↦
      2 * (fderiv ℝ u x (EuclideanSpace.single j 1) * starRingEnd ℂ (u x)).im := by rfl

/-- Pointwise evaluation of `quantumCurrent`. -/
@[simp] theorem quantumCurrent_apply (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quantumCurrent u x = WithLp.toLp 2 fun j ↦
      2 * (fderiv ℝ u x (EuclideanSpace.single j 1) * starRingEnd ℂ (u x)).im := by rfl

/-- Equivalent expression $J_u(x)_j = -i(\partial_j u(x)\overline{u(x)} -
\partial_j \overline{u}(x) u(x))$ for differentiable functions. -/
theorem quantumCurrent_eq_neg_I_mul {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (j : Fin d) :
    (quantumCurrent u x j : ℂ) =
      -Complex.I * (fderiv ℝ u x (EuclideanSpace.single j 1) * starRingEnd ℂ (u x) -
        fderiv ℝ (fun y ↦ starRingEnd ℂ (u y)) x (EuclideanSpace.single j 1) * u x) := by
  have hstar : fderiv ℝ (fun y ↦ starRingEnd ℂ (u y)) x (EuclideanSpace.single j 1) =
      starRingEnd ℂ (fderiv ℝ u x (EuclideanSpace.single j 1)) := by
    have h1 := hu.hasFDerivAt.star.fderiv
    change fderiv ℝ (fun y ↦ star (u y)) x (EuclideanSpace.single j 1) =
      star (fderiv ℝ u x (EuclideanSpace.single j 1))
    rw [h1]; rfl
  rw [hstar, quantumCurrent_apply]
  apply Complex.ext
  · simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

/-- Polar-form identity for the quantum current: if $u(y) = r(y) e^{i\theta(y)}$, then
$J_u(x) = |u(x)|^2 \nabla (2 \theta)(x)$. -/
theorem quantumCurrent_polar {r θ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : u = fun y ↦ (r y : ℂ) * Complex.exp (Complex.I * (θ y : ℂ)))
    (hr : DifferentiableAt ℝ r x) (hθ : DifferentiableAt ℝ θ x) :
    quantumCurrent u x = (‖u x‖ ^ 2) • gradient (fun y ↦ 2 * θ y) x := by
  subst hu
  have hr_c : HasFDerivAt (fun y ↦ (r y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ r x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hr.hasFDerivAt
  have hexp : HasFDerivAt (fun y ↦ Complex.exp (Complex.I * (θ y : ℂ)))
      (Complex.exp (Complex.I * (θ x : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ θ x)))) x :=
    (Complex.hasDerivAt_exp (Complex.I * (θ x : ℂ))).comp_hasFDerivAt x
      ((Complex.ofRealCLM.hasFDerivAt.comp x hθ.hasFDerivAt).const_mul Complex.I)
  have hu_deriv :
      HasFDerivAt (fun y ↦ (r y : ℂ) * Complex.exp (Complex.I * (θ y : ℂ))) _ x :=
    hr_c.mul hexp
  have hnorm : ‖(r x : ℂ) * Complex.exp (Complex.I * (θ x : ℂ))‖ ^ 2 = r x ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  ext j
  simp only [quantumCurrent_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  have hgrad : gradient (fun y ↦ 2 * θ y) x j = 2 * fderiv ℝ θ x (EuclideanSpace.single j 1) := by
    have hinner : ⟪gradient (fun y ↦ 2 * θ y) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        gradient (fun y ↦ 2 * θ y) x j := by rw [EuclideanSpace.inner_single_right]; simp
    rw [← hinner, inner_gradient_left, fderiv_const_mul hθ (2 : ℝ), smul_apply, smul_eq_mul]
  rw [hnorm, hgrad, hu_deriv.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, map_mul, Complex.conj_ofReal]
  have hexp_conj : starRingEnd ℂ (Complex.exp (Complex.I * (θ x : ℂ))) =
      Complex.exp (-Complex.I * (θ x : ℂ)) := by rw [← Complex.exp_conj]; simp [mul_comm]
  have hexp_cancel :
      Complex.exp (Complex.I * (θ x : ℂ)) * Complex.exp (-Complex.I * (θ x : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hexp_conj]
  have hprod :
      ((r x : ℂ) * (Complex.exp (Complex.I * (θ x : ℂ)) *
          (Complex.I * (fderiv ℝ θ x (EuclideanSpace.single j 1) : ℂ))) +
        Complex.exp (Complex.I * (θ x : ℂ)) * (fderiv ℝ r x (EuclideanSpace.single j 1) : ℂ)) *
        ((r x : ℂ) * Complex.exp (-Complex.I * (θ x : ℂ))) =
      ((r x ^ 2 * fderiv ℝ θ x (EuclideanSpace.single j 1) : ℝ) : ℂ) * Complex.I +
        ((r x * fderiv ℝ r x (EuclideanSpace.single j 1) : ℝ) : ℂ) := by
    push_cast
    linear_combination ((r x : ℂ) ^ 2 * Complex.I *
        (fderiv ℝ θ x (EuclideanSpace.single j 1) : ℂ) +
      (r x : ℂ) * (fderiv ℝ r x (EuclideanSpace.single j 1) : ℂ)) * hexp_cancel
  rw [hprod]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Factorization of the quantum current under a real scalar factor $u = u_0 v$. -/
theorem quantumCurrent_mul_real {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu₀ : DifferentiableAt ℝ u₀ x) (hv : DifferentiableAt ℝ v x) :
    quantumCurrent (fun y ↦ (u₀ y : ℂ) * v y) x = (u₀ x ^ 2) • quantumCurrent v x := by
  have hmul : HasFDerivAt (fun y ↦ (u₀ y : ℂ) * v y) _ x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hu₀.hasFDerivAt).mul hv.hasFDerivAt
  ext j
  simp only [quantumCurrent_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  have hterm :
      ((u₀ x : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
        v x * (fderiv ℝ u₀ x (EuclideanSpace.single j 1) : ℂ)) *
        ((u₀ x : ℂ) * starRingEnd ℂ (v x)) =
      ((u₀ x ^ 2 : ℝ) : ℂ) * (fderiv ℝ v x (EuclideanSpace.single j 1) * starRingEnd ℂ (v x)) +
        ((u₀ x * fderiv ℝ u₀ x (EuclideanSpace.single j 1) * Complex.normSq (v x) : ℝ) : ℂ) := by
    have hvc : v x * starRingEnd ℂ (v x) = (Complex.normSq (v x) : ℂ) := Complex.mul_conj (v x)
    push_cast; linear_combination u₀ x * fderiv ℝ u₀ x (EuclideanSpace.single j 1) * hvc
  rw [hterm]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The quantum current of a real-valued function vanishes identically. -/
theorem quantumCurrent_real_eq_zero {r : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : u = fun y ↦ (r y : ℂ)) (hr : DifferentiableAt ℝ r x) :
    quantumCurrent u x = 0 := by
  subst hu
  have hr_c : HasFDerivAt (fun y ↦ (r y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ r x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hr.hasFDerivAt
  ext j
  simp only [quantumCurrent_apply, PiLp.zero_apply, WithLp.ofLp_toLp, hr_c.fderiv]
  simp

end QuantumCurrent

section StandingPredicates

variable {d : ℕ}

/-- Sublevel well $\{x \in M \mid W(x) \le 0\}$ associated with a weight potential $W$. -/
def agmonSublevelSet (M : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ M | W x ≤ 0}

/-- Unfolding of `agmonSublevelSet`. -/
theorem agmonSublevelSet_def (M : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → ℝ) : agmonSublevelSet M W = {x ∈ M | W x ≤ 0} := by rfl

/-- Membership characterization for `agmonSublevelSet`. -/
@[simp] theorem mem_agmonSublevelSet {M : Set (EuclideanSpace ℝ (Fin d))}
    {W : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ agmonSublevelSet M W ↔ x ∈ M ∧ W x ≤ 0 := by rfl

/-- Predicate stating that $\Phi$ is a non-negative Lipschitz subsolution to the eikonal
inequality $|\nabla \Phi|^2 \le W_+$ on $M$, continuous on $\overline{M}$ and vanishing on the
sublevel well $\{x \in M \mid W(x) \le 0\}$. -/
def IsEikonalSubsolution (M : Set (EuclideanSpace ℝ (Fin d)))
    (W Φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∃ K : ℝ≥0, LipschitzOnWith K Φ M) ∧ ContinuousOn Φ (closure M) ∧ (∀ x ∈ M, 0 ≤ Φ x) ∧
    (∀ x ∈ agmonSublevelSet M W, Φ x = 0) ∧
    (∀ᵐ x ∂MeasureTheory.volume.restrict M, ‖gradient Φ x‖ ^ 2 ≤ max (W x) 0)

/-- Unfolding of `IsEikonalSubsolution`. -/
theorem isEikonalSubsolution_def (M : Set (EuclideanSpace ℝ (Fin d)))
    (W Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsEikonalSubsolution M W Φ =
      ((∃ K : ℝ≥0, LipschitzOnWith K Φ M) ∧ ContinuousOn Φ (closure M) ∧ (∀ x ∈ M, 0 ≤ Φ x) ∧
        (∀ x ∈ agmonSublevelSet M W, Φ x = 0) ∧
        (∀ᵐ x ∂MeasureTheory.volume.restrict M, ‖gradient Φ x‖ ^ 2 ≤ max (W x) 0)) := by rfl

/-- Characterization of `IsEikonalSubsolution`. -/
theorem isEikonalSubsolution_iff {M : Set (EuclideanSpace ℝ (Fin d))}
    {W Φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsEikonalSubsolution M W Φ ↔
      (∃ K : ℝ≥0, LipschitzOnWith K Φ M) ∧ ContinuousOn Φ (closure M) ∧ (∀ x ∈ M, 0 ≤ Φ x) ∧
        (∀ x ∈ agmonSublevelSet M W, Φ x = 0) ∧
        (∀ᵐ x ∂MeasureTheory.volume.restrict M, ‖gradient Φ x‖ ^ 2 ≤ max (W x) 0) := by rfl

/-- Predicate stating that $x_0 \in M$ is a non-degenerate minimum (potential well) at energy $0$
for a smooth scalar potential $V$. -/
def IsNonDegenerateWell (M : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ContDiff ℝ ∞ V ∧ (∀ x ∈ M, 0 ≤ V x) ∧ x₀ ∈ M ∧ V x₀ = 0 ∧
    (∀ x ∈ M, V x = 0 → x = x₀) ∧ gradient V x₀ = 0 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ ξ : EuclideanSpace ℝ (Fin d), c * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V) x₀ ξ, ξ⟫_ℝ

/-- Unfolding of `IsNonDegenerateWell`. -/
theorem isNonDegenerateWell_def (M : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsNonDegenerateWell M V x₀ =
      (ContDiff ℝ ∞ V ∧ (∀ x ∈ M, 0 ≤ V x) ∧ x₀ ∈ M ∧ V x₀ = 0 ∧
        (∀ x ∈ M, V x = 0 → x = x₀) ∧ gradient V x₀ = 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ ξ,
          c * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V) x₀ ξ, ξ⟫_ℝ) := by rfl

/-- Characterization of `IsNonDegenerateWell`. -/
theorem isNonDegenerateWell_iff {M : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} :
    IsNonDegenerateWell M V x₀ ↔
      ContDiff ℝ ∞ V ∧ (∀ x ∈ M, 0 ≤ V x) ∧ x₀ ∈ M ∧ V x₀ = 0 ∧
        (∀ x ∈ M, V x = 0 → x = x₀) ∧ gradient V x₀ = 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ ξ,
          c * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V) x₀ ξ, ξ⟫_ℝ := by rfl

/-- Predicate stating that $(x_0, 0)$ is a non-degenerate magnetic well for $(V, A, \mu)$. -/
def IsNonDegenerateMagneticWell (M : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsNonDegenerateWell M V x₀ ∧ ContDiff ℝ ∞ A ∧ A x₀ = 0 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x ξ : EuclideanSpace ℝ (Fin d),
      c * (‖x‖ ^ 2 + ‖ξ‖ ^ 2) ≤
        ‖ξ - μ • fderiv ℝ A x₀ x‖ ^ 2 + ⟪fderiv ℝ (gradient V) x₀ x, x⟫_ℝ

/-- Unfolding of `IsNonDegenerateMagneticWell`. -/
theorem isNonDegenerateMagneticWell_def (M : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsNonDegenerateMagneticWell M V A μ x₀ =
      (IsNonDegenerateWell M V x₀ ∧ ContDiff ℝ ∞ A ∧ A x₀ = 0 ∧
        ∃ c : ℝ, 0 < c ∧ ∀ x ξ : EuclideanSpace ℝ (Fin d), c * (‖x‖ ^ 2 + ‖ξ‖ ^ 2) ≤
          ‖ξ - μ • fderiv ℝ A x₀ x‖ ^ 2 + ⟪fderiv ℝ (gradient V) x₀ x, x⟫_ℝ) := by rfl

/-- Characterization of `IsNonDegenerateMagneticWell`. -/
theorem isNonDegenerateMagneticWell_iff {M : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} :
    IsNonDegenerateMagneticWell M V A μ x₀ ↔
      IsNonDegenerateWell M V x₀ ∧ ContDiff ℝ ∞ A ∧ A x₀ = 0 ∧
        ∃ c : ℝ, 0 < c ∧ ∀ x ξ : EuclideanSpace ℝ (Fin d), c * (‖x‖ ^ 2 + ‖ξ‖ ^ 2) ≤
          ‖ξ - μ • fderiv ℝ A x₀ x‖ ^ 2 + ⟪fderiv ℝ (gradient V) x₀ x, x⟫_ℝ := by rfl

/-- Predicate stating that `(lam, u)` is a normalized non-degenerate Dirichlet ground state of
`magSchrodingerOp h μ A V` on $M$. -/
def IsNormalizedDirichletGroundState (M : Set (EuclideanSpace ℝ (Fin d))) (h μ : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∃ U, IsOpen U ∧ closure M ⊆ U ∧ ContDiffOn ℝ 2 u U) ∧ (∀ x ∈ frontier M, u x = 0) ∧
    (∫ x in M, ‖u x‖ ^ 2 = 1) ∧ (∀ x ∈ M, magSchrodingerOp h μ A V u x = (lam : ℂ) * u x) ∧
    (∀ w : EuclideanSpace ℝ (Fin d) → ℂ, (∃ U, IsOpen U ∧ closure M ⊆ U ∧ ContDiffOn ℝ 2 w U) →
      (∀ x ∈ frontier M, w x = 0) → (∫ x in M, ‖w x‖ ^ 2 = 1) →
      lam ≤ (∫ x in M, (magSchrodingerOp h μ A V w x * starRingEnd ℂ (w x)).re) ∧
        ((∫ x in M, (magSchrodingerOp h μ A V w x * starRingEnd ℂ (w x)).re) = lam →
          ∃ c : ℂ, ∀ x ∈ M, w x = c * u x))

/-- Unfolding of `IsNormalizedDirichletGroundState`. -/
theorem isNormalizedDirichletGroundState_def (M : Set (EuclideanSpace ℝ (Fin d))) (h μ : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsNormalizedDirichletGroundState M h μ A V lam u =
      ((∃ U, IsOpen U ∧ closure M ⊆ U ∧ ContDiffOn ℝ 2 u U) ∧ (∀ x ∈ frontier M, u x = 0) ∧
        (∫ x in M, ‖u x‖ ^ 2 = 1) ∧ (∀ x ∈ M, magSchrodingerOp h μ A V u x = (lam : ℂ) * u x) ∧
        (∀ w : EuclideanSpace ℝ (Fin d) → ℂ,
          (∃ U, IsOpen U ∧ closure M ⊆ U ∧ ContDiffOn ℝ 2 w U) → (∀ x ∈ frontier M, w x = 0) →
          (∫ x in M, ‖w x‖ ^ 2 = 1) →
          lam ≤ (∫ x in M, (magSchrodingerOp h μ A V w x * starRingEnd ℂ (w x)).re) ∧
            ((∫ x in M, (magSchrodingerOp h μ A V w x * starRingEnd ℂ (w x)).re) = lam →
              ∃ c : ℂ, ∀ x ∈ M, w x = c * u x))) := by rfl

/-- Characterization of `IsNormalizedDirichletGroundState`. -/
theorem isNormalizedDirichletGroundState_iff {M : Set (EuclideanSpace ℝ (Fin d))} {h μ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsNormalizedDirichletGroundState M h μ A V lam u ↔
      (∃ U, IsOpen U ∧ closure M ⊆ U ∧ ContDiffOn ℝ 2 u U) ∧ (∀ x ∈ frontier M, u x = 0) ∧
        (∫ x in M, ‖u x‖ ^ 2 = 1) ∧ (∀ x ∈ M, magSchrodingerOp h μ A V u x = (lam : ℂ) * u x) ∧
        (∀ w : EuclideanSpace ℝ (Fin d) → ℂ,
          (∃ U, IsOpen U ∧ closure M ⊆ U ∧ ContDiffOn ℝ 2 w U) → (∀ x ∈ frontier M, w x = 0) →
          (∫ x in M, ‖w x‖ ^ 2 = 1) →
          lam ≤ (∫ x in M, (magSchrodingerOp h μ A V w x * starRingEnd ℂ (w x)).re) ∧
            ((∫ x in M, (magSchrodingerOp h μ A V w x * starRingEnd ℂ (w x)).re) = lam →
              ∃ c : ℂ, ∀ x ∈ M, w x = c * u x)) := by rfl

/-- Predicate stating that `(lam, u)` is a normalized non-degenerate whole-space ground state of
`magSchrodingerOp h μ A V` on $L^2(\mathbb{R}^d)$. -/
def IsNormalizedWholeSpaceGroundState (h μ : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ContDiff ℝ ∞ u ∧ Integrable (fun x ↦ ‖u x‖ ^ 2) ∧ (∫ x, ‖u x‖ ^ 2 = 1) ∧
    (∀ x, magSchrodingerOp h μ A V u x = (lam : ℂ) * u x) ∧
    (∀ w : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ 2 w → Integrable (fun x ↦ ‖w x‖ ^ 2) →
      Integrable (fun x ↦ ‖magMomentum h μ A w x‖ ^ 2) → Integrable (fun x ↦ V x * ‖w x‖ ^ 2) →
      lam * (∫ x, ‖w x‖ ^ 2) ≤ (∫ x, (‖magMomentum h μ A w x‖ ^ 2 + V x * ‖w x‖ ^ 2)) ∧
        ((∫ x, (‖magMomentum h μ A w x‖ ^ 2 + V x * ‖w x‖ ^ 2)) = lam * (∫ x, ‖w x‖ ^ 2) →
          ∃ c : ℂ, ∀ x, w x = c * u x))

/-- Unfolding of `IsNormalizedWholeSpaceGroundState`. -/
theorem isNormalizedWholeSpaceGroundState_def (h μ : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsNormalizedWholeSpaceGroundState h μ A V lam u =
      (ContDiff ℝ ∞ u ∧ Integrable (fun x ↦ ‖u x‖ ^ 2) ∧ (∫ x, ‖u x‖ ^ 2 = 1) ∧
        (∀ x, magSchrodingerOp h μ A V u x = (lam : ℂ) * u x) ∧
        (∀ w : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ 2 w →
          Integrable (fun x ↦ ‖w x‖ ^ 2) →
          Integrable (fun x ↦ ‖magMomentum h μ A w x‖ ^ 2) →
          Integrable (fun x ↦ V x * ‖w x‖ ^ 2) →
          lam * (∫ x, ‖w x‖ ^ 2) ≤ (∫ x, (‖magMomentum h μ A w x‖ ^ 2 + V x * ‖w x‖ ^ 2)) ∧
            ((∫ x, (‖magMomentum h μ A w x‖ ^ 2 + V x * ‖w x‖ ^ 2)) = lam * (∫ x, ‖w x‖ ^ 2) →
              ∃ c : ℂ, ∀ x, w x = c * u x))) := by rfl

/-- Characterization of `IsNormalizedWholeSpaceGroundState`. -/
theorem isNormalizedWholeSpaceGroundState_iff {h μ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsNormalizedWholeSpaceGroundState h μ A V lam u ↔
      ContDiff ℝ ∞ u ∧ Integrable (fun x ↦ ‖u x‖ ^ 2) ∧ (∫ x, ‖u x‖ ^ 2 = 1) ∧
        (∀ x, magSchrodingerOp h μ A V u x = (lam : ℂ) * u x) ∧
        (∀ w : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ 2 w →
          Integrable (fun x ↦ ‖w x‖ ^ 2) →
          Integrable (fun x ↦ ‖magMomentum h μ A w x‖ ^ 2) →
          Integrable (fun x ↦ V x * ‖w x‖ ^ 2) →
          lam * (∫ x, ‖w x‖ ^ 2) ≤ (∫ x, (‖magMomentum h μ A w x‖ ^ 2 + V x * ‖w x‖ ^ 2)) ∧
            ((∫ x, (‖magMomentum h μ A w x‖ ^ 2 + V x * ‖w x‖ ^ 2)) = lam * (∫ x, ‖w x‖ ^ 2) →
              ∃ c : ℂ, ∀ x, w x = c * u x)) := by rfl

/-- Orthogonality of the quantum current $J_v$ to $2 \nabla \Phi_I - A$ on $M$. -/
def SolvesCurrentPhaseOrthogonality (M : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d) → ℂ) (Φ_I : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ M, ⟪quantumCurrent v x, (2 : ℝ) • gradient Φ_I x - A x⟫_ℝ = 0

/-- Unfolding of `SolvesCurrentPhaseOrthogonality`. -/
theorem solvesCurrentPhaseOrthogonality_def (M : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d) → ℂ) (Φ_I : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesCurrentPhaseOrthogonality M A v Φ_I =
      (∀ x ∈ M, ⟪quantumCurrent v x, (2 : ℝ) • gradient Φ_I x - A x⟫_ℝ = 0) := by rfl

/-- Characterization of `SolvesCurrentPhaseOrthogonality`. -/
theorem solvesCurrentPhaseOrthogonality_iff {M : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d) → ℂ} {Φ_I : EuclideanSpace ℝ (Fin d) → ℝ} :
    SolvesCurrentPhaseOrthogonality M A v Φ_I ↔
      ∀ x ∈ M, ⟪quantumCurrent v x, (2 : ℝ) • gradient Φ_I x - A x⟫_ℝ = 0 := by rfl

/-- Agmon-metric path length $\int_0^1 \sqrt{W_+(\gamma(t))}\,\|\gamma'(t)\|\,dt$ along a
curve $\gamma \colon [0, 1] \to \mathbb{R}^d$ for a scalar weight potential $W$. -/
def agmonPathLength (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (max (W (γ t)) 0) * ‖deriv γ t‖

/-- Function-level unfolding of `agmonPathLength`. -/
theorem agmonPathLength_def (W : EuclideanSpace ℝ (Fin d) → ℝ) :
    agmonPathLength W = fun γ : ℝ → EuclideanSpace ℝ (Fin d) ↦
      ∫ t in (0 : ℝ)..1, Real.sqrt (max (W (γ t)) 0) * ‖deriv γ t‖ := by rfl

/-- Pointwise evaluation of `agmonPathLength`. -/
@[simp] theorem agmonPathLength_apply (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    agmonPathLength W γ =
      ∫ t in (0 : ℝ)..1, Real.sqrt (max (W (γ t)) 0) * ‖deriv γ t‖ := by rfl

/-- Predicate stating that $\Phi(x)$ equals the Agmon distance $d_W(x, U_W)$ on $M$: it bounds
every $C^1$ path inside $M$ from the sublevel well $U_W = \{y \in M \mid W(y) \le 0\}$ to $x$,
and is approximated arbitrarily closely by $C^1$ paths in $M$. -/
def IsExactAgmonDistanceAt (M : Set (EuclideanSpace ℝ (Fin d)))
    (W Φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ γ : ℝ → EuclideanSpace ℝ (Fin d),
    (∃ U, IsOpen U ∧ Set.Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ 1 γ U) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ M) → γ 0 ∈ agmonSublevelSet M W → γ 1 = x →
    Φ x ≤ agmonPathLength W γ) ∧
  (∀ ε > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
    (∃ U, IsOpen U ∧ Set.Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ 1 γ U) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ M) ∧ γ 0 ∈ agmonSublevelSet M W ∧ γ 1 = x ∧
    agmonPathLength W γ < Φ x + ε)

/-- Unfolding of `IsExactAgmonDistanceAt`. -/
theorem isExactAgmonDistanceAt_def (M : Set (EuclideanSpace ℝ (Fin d)))
    (W Φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsExactAgmonDistanceAt M W Φ x =
      ((∀ γ : ℝ → EuclideanSpace ℝ (Fin d),
          (∃ U, IsOpen U ∧ Set.Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ 1 γ U) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ M) → γ 0 ∈ agmonSublevelSet M W → γ 1 = x →
          Φ x ≤ agmonPathLength W γ) ∧
        (∀ ε > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
          (∃ U, IsOpen U ∧ Set.Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ 1 γ U) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ M) ∧ γ 0 ∈ agmonSublevelSet M W ∧ γ 1 = x ∧
          agmonPathLength W γ < Φ x + ε)) := by rfl

/-- Characterization of `IsExactAgmonDistanceAt`. -/
theorem isExactAgmonDistanceAt_iff {M : Set (EuclideanSpace ℝ (Fin d))}
    {W Φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsExactAgmonDistanceAt M W Φ x ↔
      (∀ γ : ℝ → EuclideanSpace ℝ (Fin d),
        (∃ U, IsOpen U ∧ Set.Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ 1 γ U) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ M) → γ 0 ∈ agmonSublevelSet M W → γ 1 = x →
        Φ x ≤ agmonPathLength W γ) ∧
      (∀ ε > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
        (∃ U, IsOpen U ∧ Set.Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ 1 γ U) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ M) ∧ γ 0 ∈ agmonSublevelSet M W ∧ γ 1 = x ∧
        agmonPathLength W γ < Φ x + ε) := by rfl

end StandingPredicates

end Papers.arxiv_2310_08190
