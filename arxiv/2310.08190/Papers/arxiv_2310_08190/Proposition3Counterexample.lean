module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Rouleux, "Tunneling for a
   semi-classical magnetic Schr\"odinger operator with symmetries", arXiv:2310.08190 (v1),
   https://arxiv.org/abs/2310.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08190.Defs
public import Papers.arxiv_2310_08190.Example9

import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2310_08190.AgmonIdentities
import Papers.arxiv_2310_08190.LavineOCarroll
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Counterexample Construction for Proposition 3

This module constructs the unit-disk counterexample data and establishes the Dirichlet ground
state `prop3U0` used to witness all standing hypotheses and refute Proposition 3 (`\label{7}`,
`JPCS_QTS12_Rouleux.tex`, lines 312–322) of Michel Rouleux, *Tunneling for a semi-classical
magnetic Schrödinger operator with symmetries* (`arXiv:2310.08190v1`), verified under standard
Lean axioms.

* **Explicit unit-disk data**: On $M = B(0, 1) \subset \mathbb{R}^2$ with harmonic potential
  $V(x) = \|x\|^2$, define the normalized radial function
  $u_0(x) = C_0 (1 - \|x\|^2) e^{-\|x\|^2 / 2}$ (`prop3U0`), the exact radial vector potential
  $A(x) = 16\pi x$ (`prop3A`), unitary gauge factor $v(x) = e^{i 8\pi \|x\|^2}$ (`prop3WavePhase`),
  $u_A(x) = u_0(x) v(x)$ (`prop3UA`), and imaginary phase $\Phi_I(x) = 4\pi \|x\|^2$
  (`prop3PhaseI`).
* **Dirichlet ground state**: `prop3_u0_groundState` proves that `(6, prop3U0)` is a normalized
  non-degenerate Dirichlet ground state of $P_0 = -\Delta + \|x\|^2$ on $B(0, 1)$, using a
  boundary-vanishing Lavine–O'Carroll factorization limit as the radius approaches $1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08190

open Filter MeasureTheory Metric Set
open PaperLib.MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev ej (j : Fin 2) : R2 := EuclideanSpace.single j 1
private abbrev pR (j : Fin 2) : R2 →L[ℝ] ℝ := EuclideanSpace.proj j

section CounterexampleData

private def prop3G (x : R2) : ℝ := (1 - ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)

private def prop3I0 : ℝ := ∫ x in Metric.ball (0 : R2) 1, prop3G x ^ 2

/-- Normalization constant for the unit-disk Dirichlet ground state `prop3U0`. -/
def prop3U0NormConst : ℝ := (Real.sqrt prop3I0)⁻¹

/-- Unfolding of `prop3U0NormConst`. -/
theorem prop3U0NormConst_def :
    prop3U0NormConst =
      (Real.sqrt (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((1 - ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) ^ 2))⁻¹ := by rfl

/-- Real positive Dirichlet ground state $u_0(x) = C_0 (1 - \|x\|^2) e^{-\|x\|^2 / 2}$ on the
unit disk $B(0, 1) \subset \mathbb{R}^2$. -/
def prop3U0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  prop3U0NormConst * ((1 - ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2))

/-- Function-level unfolding of `prop3U0`. -/
theorem prop3U0_def :
    prop3U0 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      prop3U0NormConst * ((1 - ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by rfl

/-- Pointwise evaluation of `prop3U0`. -/
@[simp] theorem prop3U0_apply (x : EuclideanSpace ℝ (Fin 2)) :
    prop3U0 x = prop3U0NormConst * ((1 - ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by rfl

/-- Exact radial vector potential $A(x) = 16\pi x = \nabla(8\pi \|x\|^2)$ on $\mathbb{R}^2$. -/
def prop3A (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (16 * Real.pi : ℝ) • x

/-- Function-level unfolding of `prop3A`. -/
theorem prop3A_def :
    prop3A = fun x : EuclideanSpace ℝ (Fin 2) ↦ (16 * Real.pi : ℝ) • x := by rfl

/-- Pointwise evaluation of `prop3A`. -/
@[simp] theorem prop3A_apply (x : EuclideanSpace ℝ (Fin 2)) :
    prop3A x = (16 * Real.pi : ℝ) • x := by rfl

/-- Unitary gauge factor $v(x) = e^{i 8\pi \|x\|^2}$ on $\mathbb{R}^2$. -/
def prop3WavePhase (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * ((8 * Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ))

/-- Function-level unfolding of `prop3WavePhase`. -/
theorem prop3WavePhase_def :
    prop3WavePhase = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * ((8 * Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `prop3WavePhase`. -/
@[simp] theorem prop3WavePhase_apply (x : EuclideanSpace ℝ (Fin 2)) :
    prop3WavePhase x = Complex.exp (Complex.I * ((8 * Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ)) := by rfl

/-- Magnetic Dirichlet ground state $u_A(x) = u_0(x) e^{i 8\pi \|x\|^2}$ on $B(0, 1)$. -/
def prop3UA (x : EuclideanSpace ℝ (Fin 2)) : ℂ := (prop3U0 x : ℂ) * prop3WavePhase x

/-- Function-level unfolding of `prop3UA`. -/
theorem prop3UA_def :
    prop3UA = fun x : EuclideanSpace ℝ (Fin 2) ↦ (prop3U0 x : ℂ) * prop3WavePhase x := by rfl

/-- Pointwise evaluation of `prop3UA`. -/
@[simp] theorem prop3UA_apply (x : EuclideanSpace ℝ (Fin 2)) :
    prop3UA x = (prop3U0 x : ℂ) * prop3WavePhase x := by rfl

/-- Imaginary Lipschitz phase $\Phi_I(x) = 4\pi \|x\|^2$ solving Eq. `(8)` everywhere for
`prop3A` and `prop3WavePhase`, with $e^{2 i \Phi_I(x)} = 1$ on $\partial B(0, 1/2)$. -/
def prop3PhaseI (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (4 * Real.pi : ℝ) * ‖x‖ ^ 2

/-- Function-level unfolding of `prop3PhaseI`. -/
theorem prop3PhaseI_def :
    prop3PhaseI = fun x : EuclideanSpace ℝ (Fin 2) ↦ (4 * Real.pi : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Pointwise evaluation of `prop3PhaseI`. -/
@[simp] theorem prop3PhaseI_apply (x : EuclideanSpace ℝ (Fin 2)) :
    prop3PhaseI x = (4 * Real.pi : ℝ) * ‖x‖ ^ 2 := by rfl

end CounterexampleData

section UnitDiskGroundState

private lemma norm_sq_r2 (x : R2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma prop3G_contDiff : ContDiff ℝ ∞ prop3G :=
  (contDiff_const.sub (contDiff_norm_sq ℝ)).mul
    (((contDiff_norm_sq ℝ).neg.div_const 2).exp)

private lemma prop3I0_pos : 0 < prop3I0 := by
  have hc : Continuous fun x : R2 ↦ prop3G x ^ 2 := prop3G_contDiff.continuous.pow 2
  have hint : IntegrableOn (fun x : R2 ↦ prop3G x ^ 2) (ball 0 1) volume :=
    (hc.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : R2) 1)).mono_set ball_subset_closedBall
  let cmin : ℝ := ((3 / 4 : ℝ) * Real.exp (-1 / 8)) ^ 2
  have hcmin : 0 < cmin := by positivity
  have hsub : ball (0 : R2) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hpt : ∀ x ∈ ball (0 : R2) (1 / 2), cmin ≤ prop3G x ^ 2 := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx
    have h1 : (3 / 4 : ℝ) ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have h2 : Real.exp (-1 / 8) ≤ Real.exp (-‖x‖ ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])
    have h3 : (3 / 4 : ℝ) * Real.exp (-1 / 8) ≤ prop3G x := by
      dsimp only [prop3G]; exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    have h3nn : 0 ≤ (3 / 4 : ℝ) * Real.exp (-1 / 8) := by positivity
    exact (sq_le_sq₀ h3nn (h3nn.trans h3)).mpr h3
  have hlt_top : volume (ball (0 : R2) (1 / 2)) < ⊤ := measure_ball_lt_top
  have hvol_pos : 0 < volume.real (ball (0 : R2) (1 / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' hlt_top.ne
  have hle1 : volume.real (ball (0 : R2) (1 / 2)) * cmin ≤
      ∫ x in ball (0 : R2) (1 / 2), prop3G x ^ 2 := by
    have hcon := setIntegral_mono_on (integrableOn_const hlt_top.ne)
      (hint.mono_set hsub) measurableSet_ball hpt
    rwa [setIntegral_const, smul_eq_mul] at hcon
  have hle2 : ∫ x in ball (0 : R2) (1 / 2), prop3G x ^ 2 ≤ prop3I0 :=
    setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub)
  exact lt_of_lt_of_le (mul_pos hvol_pos hcmin) (hle1.trans hle2)

/-- Positivity of `prop3U0NormConst`. -/
theorem prop3U0NormConst_pos : 0 < prop3U0NormConst :=
  inv_pos.mpr (Real.sqrt_pos.mpr prop3I0_pos)

private lemma prop3U0NormConst_sq_mul : prop3U0NormConst ^ 2 * prop3I0 = 1 := by
  rw [prop3U0NormConst, inv_pow, Real.sq_sqrt prop3I0_pos.le]
  exact inv_mul_cancel₀ prop3I0_pos.ne'

/-- Smoothness of `prop3U0` on $\mathbb{R}^2$. -/
theorem prop3U0_contDiff : ContDiff ℝ ∞ prop3U0 :=
  contDiff_const.mul prop3G_contDiff

/-- Positivity of `prop3U0` on the open unit disk $B(0, 1)$. -/
theorem prop3U0_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) : 0 < prop3U0 x := by
  rw [mem_ball_zero_iff] at hx
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  exact mul_pos prop3U0NormConst_pos (mul_pos h1 (Real.exp_pos _))

/-- Boundary vanishing of `prop3U0` on $\partial B(0, 1)$. -/
theorem prop3U0_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) : prop3U0 x = 0 := by
  rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hx
  simp [prop3U0_apply, hx]

/-- $L^2(B(0, 1))$ normalization of `prop3U0`. -/
theorem prop3U0_norm_sq_integral :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖(prop3U0 x : ℂ)‖ ^ 2 = 1 := by
  have hpt : ∀ x : R2, ‖(prop3U0 x : ℂ)‖ ^ 2 = prop3U0NormConst ^ 2 * prop3G x ^ 2 := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, prop3U0_apply, mul_pow]; rfl
  simp_rw [hpt, integral_const_mul]
  exact prop3U0NormConst_sq_mul

private lemma fderiv_prop3G (x : R2) :
    fderiv ℝ prop3G x = ((‖x‖ ^ 2 - 3) * Real.exp (-‖x‖ ^ 2 / 2)) • innerSL ℝ x := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h1 : HasFDerivAt (fun y : R2 ↦ 1 - ‖y‖ ^ 2) ((-2 : ℝ) • innerSL ℝ x) x :=
    (hn.neg.const_add 1).congr_fderiv
      (by ext z; simp only [neg_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring)
  have h2 : HasFDerivAt (fun y : R2 ↦ Real.exp (-‖y‖ ^ 2 / 2))
      ((-Real.exp (-‖x‖ ^ 2 / 2)) • innerSL ℝ x) x := by
    have harg : HasFDerivAt (fun y : R2 ↦ -‖y‖ ^ 2 / 2) ((-1 : ℝ) • innerSL ℝ x) x :=
      ((hn.const_mul (-1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by ring)).congr_fderiv
        (by ext z; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring)
    exact harg.exp.congr_fderiv
      (by ext z; simp only [smul_apply, smul_eq_mul]; ring)
  rw [show prop3G = fun y ↦ (1 - ‖y‖ ^ 2) * Real.exp (-‖y‖ ^ 2 / 2) from rfl,
    (h1.fun_mul h2).fderiv]
  ext z; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma fderiv_prop3U0 (x : R2) :
    fderiv ℝ prop3U0 x =
      (prop3U0NormConst * ((‖x‖ ^ 2 - 3) * Real.exp (-‖x‖ ^ 2 / 2))) • innerSL ℝ x := by
  change fderiv ℝ (fun y ↦ prop3U0NormConst * prop3G y) x = _
  rw [fderiv_const_mul (prop3G_contDiff.differentiable (by simp) x), fderiv_prop3G, smul_smul]

private lemma prop3U0_pde (x : R2) :
    -(∑ j : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ prop3U0 y (ej j)) x (ej j)) +
        ‖x‖ ^ 2 * prop3U0 x = 6 * prop3U0 x := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h1 : HasFDerivAt (fun y : R2 ↦ ‖y‖ ^ 2 - 3) ((2 : ℝ) • innerSL ℝ x) x :=
    (hn.sub_const 3).congr_fderiv
      (by ext z; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat])
  have h2 : HasFDerivAt (fun y : R2 ↦ Real.exp (-‖y‖ ^ 2 / 2))
      ((-Real.exp (-‖x‖ ^ 2 / 2)) • innerSL ℝ x) x := by
    have harg : HasFDerivAt (fun y : R2 ↦ -‖y‖ ^ 2 / 2) ((-1 : ℝ) • innerSL ℝ x) x :=
      ((hn.const_mul (-1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by ring)).congr_fderiv
        (by ext z; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring)
    exact harg.exp.congr_fderiv (by ext z; simp only [smul_apply, smul_eq_mul]; ring)
  have hterm (j : Fin 2) :
      fderiv ℝ (fun y ↦ fderiv ℝ prop3U0 y (ej j)) x (ej j) =
        prop3U0NormConst *
          ((2 * x j ^ 2 - (‖x‖ ^ 2 - 3) * x j ^ 2 + (‖x‖ ^ 2 - 3)) * Real.exp (-‖x‖ ^ 2 / 2)) := by
    have heq : (fun y : R2 ↦ fderiv ℝ prop3U0 y (ej j)) = fun y ↦
        prop3U0NormConst * (((‖y‖ ^ 2 - 3) * Real.exp (-‖y‖ ^ 2 / 2)) * (pR j) y) :=
      funext fun y ↦ by
        rw [fderiv_prop3U0, smul_apply, smul_eq_mul, innerSL_apply_apply,
          EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_assoc]; rfl
    have hprod := ((h1.fun_mul h2).fun_mul (pR j).hasFDerivAt).const_mul prop3U0NormConst
    rw [heq]
    change fderiv ℝ (fun y ↦ prop3U0NormConst *
      (((‖y‖ ^ 2 - 3) * Real.exp (-‖y‖ ^ 2 / 2)) * (pR j) y)) x (ej j) = _
    rw [hprod.fderiv]
    have hejj : (ej j) j = 1 := by simp [ej]
    simp only [smul_apply, add_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul, hejj]
    ring
  rw [Fin.sum_univ_two, hterm 0, hterm 1, prop3U0_apply]
  have hn2 := norm_sq_r2 x
  linear_combination (prop3U0NormConst * Real.exp (-‖x‖ ^ 2 / 2) * (5 - ‖x‖ ^ 2)) * hn2

/-- Pointwise eigenfunction equation $(-\Delta + \|x\|^2) u_0 = 6 u_0$ on $\mathbb{R}^2$. -/
theorem prop3U0_eigen (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    magSchrodingerOp 1 μ 0 example9V (fun y ↦ (prop3U0 y : ℂ)) x = (6 : ℂ) * (prop3U0 x : ℂ) := by
  have hu0_c : ContDiff ℝ ∞ fun y : R2 ↦ (prop3U0 y : ℂ) :=
    Complex.ofRealCLM.contDiff.comp prop3U0_contDiff
  rw [magSchrodingerOp_zero_A 1 μ example9V ((hu0_c.of_le (by simp)).contDiffAt),
    complexLaplacian_eq_sum_fderiv ((hu0_c.of_le (by simp)).contDiffAt)]
  have hfd_re (y : R2) (j : Fin 2) :
      fderiv ℝ (fun z ↦ (prop3U0 z : ℂ)) y (ej j) =
        ((fderiv ℝ prop3U0 y (ej j) : ℝ) : ℂ) := by
    have hcd : HasFDerivAt (fun z ↦ (prop3U0 z : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ prop3U0 y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y (prop3U0_contDiff.differentiable (by simp) y).hasFDerivAt
    rw [hcd.fderiv]; rfl
  have h2 (j : Fin 2) :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (prop3U0 z : ℂ)) y (ej j)) x (ej j) =
        ((fderiv ℝ (fun y ↦ fderiv ℝ prop3U0 y (ej j)) x (ej j) : ℝ) : ℂ) := by
    have heq : (fun y ↦ fderiv ℝ (fun z ↦ (prop3U0 z : ℂ)) y (ej j)) =
        fun y ↦ ((fderiv ℝ prop3U0 y (ej j) : ℝ) : ℂ) := funext fun y ↦ hfd_re y j
    have hdj : DifferentiableAt ℝ (fun y ↦ fderiv ℝ prop3U0 y (ej j)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ (ej j)).contDiff.comp
        (prop3U0_contDiff.fderiv_right (m := 1) (by simp))).differentiable one_ne_zero x
    have hcd : HasFDerivAt (fun y ↦ ((fderiv ℝ prop3U0 y (ej j) : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ fderiv ℝ prop3U0 y (ej j)) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hdj.hasFDerivAt
    rw [heq, hcd.fderiv]; rfl
  simp_rw [h2, ← Complex.ofReal_sum, example9V_apply, Complex.ofReal_one, one_pow, neg_one_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  exact_mod_cast prop3U0_pde x

private lemma gradient_prop3U0_div (x : R2) (hx : x ∈ ball (0 : R2) 1) :
    (prop3U0 x)⁻¹ • gradient prop3U0 x = ((‖x‖ ^ 2 - 3) / (1 - ‖x‖ ^ 2)) • x := by
  have hx1 : 1 - ‖x‖ ^ 2 ≠ 0 := by
    rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  have hgrad : gradient prop3U0 x =
      (prop3U0NormConst * ((‖x‖ ^ 2 - 3) * Real.exp (-‖x‖ ^ 2 / 2))) • x := by
    rw [gradient, fderiv_prop3U0, map_smul,
      show innerSL ℝ x = InnerProductSpace.toDual ℝ R2 x from rfl,
      (InnerProductSpace.toDual ℝ R2).symm_apply_apply]
  rw [hgrad, smul_smul, prop3U0_apply]
  congr 1
  have hc0 : prop3U0NormConst ≠ 0 := prop3U0NormConst_pos.ne'
  have he0 : Real.exp (-‖x‖ ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hc0, he0, hx1]

private lemma tendsto_setIntegral_ball_one {F : R2 → ℝ} (hF : ContinuousOn F (closedBall 0 1)) :
    Tendsto (fun R : ℝ ↦ ∫ x in ball (0 : R2) R, F x) (𝓝[<] 1)
      (𝓝 (∫ x in ball (0 : R2) 1, F x)) := by
  have hR (R : ℝ) : ∫ x in ball (0 : R2) R, F x = ∫ x, (ball (0 : R2) R).indicator F x :=
    (integral_indicator measurableSet_ball).symm
  simp_rw [hR]
  have hint1 : Integrable (fun x : R2 ↦ (ball (0 : R2) 1).indicator F x) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((hF.integrableOn_compact
        (isCompact_closedBall (0 : R2) 1)).mono_set ball_subset_closedBall)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖(ball (0 : R2) 1).indicator F x‖) ?_ ?_ hint1.norm ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
    refine (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr ?_
    exact (hF.mono ((ball_subset_closedBall (x := (0 : R2)) (ε := R)).trans
      (closedBall_subset_closedBall hR.2.le))).aestronglyMeasurable measurableSet_ball
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
    refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ ball (0 : R2) R
    · rw [indicator_of_mem hx, indicator_of_mem (ball_subset_ball hR.2.le hx)]
    · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
  · refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ ball (0 : R2) 1
    · rw [mem_ball_zero_iff] at hx
      rw [indicator_of_mem (mem_ball_zero_iff.mpr hx)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hx] with R hR
      rw [indicator_of_mem (mem_ball_zero_iff.mpr hR.1)]
    · rw [mem_ball_zero_iff, not_lt] at hx
      rw [indicator_of_notMem (mem_ball_zero_iff.not.mpr (not_lt.mpr hx))]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
      rw [indicator_of_notMem (mem_ball_zero_iff.not.mpr (not_lt.mpr (hR.2.le.trans hx)))]

private lemma continuousOn_magSchrodingerOp_zero {U : Set R2} (hU : IsOpen U) {w : R2 → ℂ}
    (hw : ContDiffOn ℝ 2 w U) :
    ContinuousOn (fun x ↦ (magSchrodingerOp 1 1 0 example9V w x * starRingEnd ℂ (w x)).re) U := by
  have hlap_cd (j : Fin 2) : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ w y (ej j)) U :=
    (IsOpen.contDiffOn_iff hU).mpr fun x hx ↦
      ((hw.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const
  have hlap_c : ContinuousOn (complexLaplacian w) U := by
    refine ContinuousOn.congr ?_ fun x hx ↦
      complexLaplacian_eq_sum_fderiv (hw.contDiffAt (hU.mem_nhds hx))
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (show ContinuousOn (fderiv ℝ fun y ↦ fderiv ℝ w y (ej j)) U from fun x hx ↦
        (((hlap_cd j).contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 0)
          (by simp)).continuousAt.continuousWithinAt).clm_apply continuousOn_const
  have hop_c : ContinuousOn (magSchrodingerOp 1 1 0 example9V w) U := by
    refine ContinuousOn.congr ?_ fun x hx ↦ by
      rw [magSchrodingerOp_zero_A 1 1 example9V (hw.contDiffAt (hU.mem_nhds hx)), example9V_apply]
    exact (continuousOn_const.mul hlap_c).add
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuous_norm.pow 2).continuousOn).mul hw.continuousOn)
  exact Complex.continuous_re.comp_continuousOn
    (hop_c.mul (Complex.conjCLE.continuous.comp_continuousOn hw.continuousOn))

private lemma shiftedMagMomentum_zero_eq_zero_of_ball {w : R2 → ℂ} {Uw : Set R2} (hUw : IsOpen Uw)
    (hsub : closedBall (0 : R2) 1 ⊆ Uw) (hw : ContDiffOn ℝ 2 w Uw)
    (hw_bdry : ∀ x ∈ frontier (ball (0 : R2) 1), w x = 0) :
    (6 : ℝ) ≤ (∫ x in ball (0 : R2) 1,
        (magSchrodingerOp 1 1 0 example9V w x * starRingEnd ℂ (w x)).re) +
      6 * (1 - ∫ x in ball (0 : R2) 1, ‖w x‖ ^ 2) ∧
    (∀ ρ ∈ Ioo (0 : ℝ) 1,
      (∫ x in ball (0 : R2) ρ,
        ‖shiftedMagMomentum 1 1 0 (fun y ↦ (prop3U0 y)⁻¹ • gradient prop3U0 y) w x‖ ^ 2) ≤
      (∫ x in ball (0 : R2) 1,
        (magSchrodingerOp 1 1 0 example9V w x * starRingEnd ℂ (w x)).re) -
        6 * ∫ x in ball (0 : R2) 1, ‖w x‖ ^ 2) := by
  let f : R2 → R2 := fun y ↦ (prop3U0 y)⁻¹ • gradient prop3U0 y
  have hf_cd : ContDiffOn ℝ 1 f (ball 0 1) :=
    contDiffOn_logDeriv isOpen_ball (prop3U0_contDiff.contDiffOn.of_le (by simp))
      fun x hx ↦ (prop3U0_pos hx).ne'
  have hUw_diff : ∀ z ∈ closedBall (0 : R2) 1, DifferentiableAt ℝ w z := fun z hz ↦
    (hw.contDiffAt (hUw.mem_nhds (hsub hz))).differentiableAt (by norm_num)
  have hfd_w_cont : ContinuousOn (fderiv ℝ w) (closedBall (0 : R2) 1) := fun z hz ↦
    (((hw.contDiffAt (hUw.mem_nhds (hsub hz))).fderiv_right (m := 1)
      (by norm_num)).continuousAt).continuousWithinAt
  obtain ⟨Bdw, hBdw⟩ :=
    (isCompact_closedBall (0 : R2) 1).exists_bound_of_continuousOn hfd_w_cont
  let Mdw : ℝ := max Bdw 0
  have hMdw0 : 0 ≤ Mdw := le_max_right _ _
  have hMdw : ∀ z ∈ closedBall (0 : R2) 1, ‖fderiv ℝ w z‖ ≤ Mdw :=
    fun z hz ↦ (hBdw z hz).trans (le_max_left _ _)
  have hw_lip_bdry : ∀ {R : ℝ}, R ∈ Ioo (0 : ℝ) 1 → ∀ x ∈ sphere (0 : R2) R,
      ‖w x‖ ≤ Mdw * (1 - R) := by
    intro R hR x hx
    rw [mem_sphere_zero_iff_norm] at hx
    let y : R2 := R⁻¹ • x
    have hy_norm : ‖y‖ = 1 := by
      dsimp only [y]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.1.le), hx,
        inv_mul_cancel₀ hR.1.ne']
    have hy_fr : y ∈ frontier (ball (0 : R2) 1) := by
      rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]; exact hy_norm
    have hwy : w y = 0 := hw_bdry y hy_fr
    have hx_cl : x ∈ closedBall (0 : R2) 1 := mem_closedBall_zero_iff.mpr (hx ▸ hR.2.le)
    have hy_cl : y ∈ closedBall (0 : R2) 1 := mem_closedBall_zero_iff.mpr hy_norm.le
    have hdiff_in : ∀ z ∈ closedBall (0 : R2) 1, HasFDerivWithinAt w (fderiv ℝ w z)
        (closedBall (0 : R2) 1) z := fun z hz ↦ (hUw_diff z hz).hasFDerivAt.hasFDerivWithinAt
    have hmvt := (convex_closedBall (0 : R2) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hdiff_in hMdw hy_cl hx_cl
    have hxy : x - y = (1 - R⁻¹) • x := by
      dsimp only [y]; rw [sub_smul, one_smul]
    have hdist : ‖x - y‖ = 1 - R := by
      have h1R : 1 ≤ R⁻¹ := by
        nlinarith [inv_mul_cancel₀ hR.1.ne', inv_nonneg.mpr hR.1.le, hR.2]
      rw [hxy, norm_smul, hx, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h1R),
        neg_sub, sub_mul, inv_mul_cancel₀ hR.1.ne', one_mul]
    simpa only [hwy, sub_zero, hdist] using hmvt
  have hsphere_le : ∀ {R : ℝ}, R ∈ Ioo (0 : ℝ) 1 →
      (ballGaussGreenBundle 2 0 R).boundaryMeasure.real (frontier (ball (0 : R2) R)) ≤
        (2 * volume (ball (0 : R2) 1)).toReal := by
    intro R hR
    have hfr : frontier (ball (0 : R2) R) = sphere (0 : R2) R := frontier_ball 0 hR.1.ne'
    rw [Measure.real_def, ballGaussGreenBundle_boundaryMeasure,
      Measure.restrict_apply_self, hfr]
    have hsp := TauCeti.euclideanHausdorffMeasure_sphere (0 : R2) hR.1
    rw [finrank_euclideanSpace_fin] at hsp
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one] at hsp
    rw [hsp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.1.le]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg hR.2.le
  let Cvol : ℝ := (2 * volume (ball (0 : R2) 1)).toReal
  have hCvol0 : 0 ≤ Cvol := ENNReal.toReal_nonneg
  have hkey (R : ℝ) (hR : R ∈ Ioo (0 : ℝ) 1) :
      (∫ x in ball (0 : R2) R,
        ‖shiftedMagMomentum 1 1 0 f w x‖ ^ 2) ≤
      (∫ x in ball (0 : R2) R,
        (magSchrodingerOp 1 1 0 example9V w x * starRingEnd ℂ (w x)).re) -
        6 * (∫ x in ball (0 : R2) R, ‖w x‖ ^ 2) +
        (Mdw ^ 2 * (1 - R) * Cvol + Mdw ^ 2 * (3 * (1 - R)) * Cvol) := by
    have hD := isGaussGreenBoundaryDomain_ball (n := 2) (by norm_num) (0 : R2) hR.1
    have hR1 : closedBall (0 : R2) R ⊆ ball (0 : R2) 1 := closedBall_subset_ball hR.2
    have hR_Uw : closedBall (0 : R2) R ⊆ Uw := hR1.trans (ball_subset_closedBall.trans hsub)
    have hU_int : closure (ball (0 : R2) R) ⊆ ball (0 : R2) 1 ∩ Uw := by
      rw [closure_ball 0 hR.1.ne']; exact subset_inter hR1 hR_Uw
    have hV_c : ContinuousOn example9V (ball (0 : R2) 1 ∩ Uw) := by
      rw [example9V_def]
      exact (contDiff_norm_sq ℝ : ContDiff ℝ ∞ fun x : R2 ↦ ‖x‖ ^ 2).continuous.continuousOn
    have hcor := agmon_identity_cor2 hD isOpen_ball isBounded_ball (isOpen_ball.inter hUw) hU_int
      one_ne_zero 1 (contDiffOn_const : ContDiffOn ℝ 1 (0 : R2 → R2) _)
      hV_c (LipschitzWith.const (0 : ℝ)).lipschitzOnWith (hw.mono inter_subset_right)
    have hA_int : IntegrableOn (fun _ : R2 ↦ ‖(0 : R2)‖ ^ 2) (ball 0 R) volume := by
      simp only [norm_zero, zero_pow two_ne_zero]; exact integrableOn_zero
    have hloc := lavine_ocarroll_domain hD isOpen_ball isBounded_ball (isOpen_ball.inter hUw)
      hU_int 1 1 aestronglyMeasurable_const hA_int (hf_cd.mono inter_subset_left)
      ((hw.of_le (by norm_num)).mono inter_subset_right)
    have hlog_eq : EqOn (fun x ↦ (fderivDivergence f x + ‖f x‖ ^ 2) * ‖w x‖ ^ 2)
        (fun x ↦ (example9V x - 6) * ‖w x‖ ^ 2) (ball 0 R) := fun x hx ↦ by
      have hx1 : x ∈ ball (0 : R2) 1 := hR1 (ball_subset_closedBall hx)
      have hld := logDeriv_potential_identity (isOpen_ball : IsOpen (ball (0 : R2) 1)) 1 6
        (prop3U0_contDiff.contDiffOn.of_le (by simp)) hx1 (prop3U0_pos hx1).ne'
        (prop3U0_eigen 0 x)
      dsimp only at hld ⊢
      rw [one_pow, one_mul] at hld
      rw [hld]
    have hw_int : IntegrableOn (fun x ↦ ‖w x‖ ^ 2) (ball 0 R) volume :=
      (((hw.continuousOn.mono hR_Uw).norm.pow 2).integrableOn_compact
        (isCompact_closedBall (0 : R2) R)).mono_set ball_subset_closedBall
    have hV_c2 : ContinuousOn example9V (closedBall (0 : R2) R) := by
      rw [example9V_def]
      exact (contDiff_norm_sq ℝ : ContDiff ℝ ∞ fun x : R2 ↦ ‖x‖ ^ 2).continuous.continuousOn
    have hV_int : IntegrableOn (fun x ↦ example9V x * ‖w x‖ ^ 2) (ball 0 R) volume :=
      ((hV_c2.mul ((hw.continuousOn.mono hR_Uw).norm.pow 2)).integrableOn_compact
        (isCompact_closedBall (0 : R2) R)).mono_set ball_subset_closedBall
    have hpot_int :
        ∫ x in ball (0 : R2) R, (fderivDivergence f x + ‖f x‖ ^ 2) * ‖w x‖ ^ 2 =
        (∫ x in ball (0 : R2) R, example9V x * ‖w x‖ ^ 2) -
          6 * ∫ x in ball (0 : R2) R, ‖w x‖ ^ 2 := by
      rw [setIntegral_congr_fun measurableSet_ball hlog_eq]
      have hsub_pt : (fun x ↦ (example9V x - 6) * ‖w x‖ ^ 2) =
          fun x ↦ example9V x * ‖w x‖ ^ 2 - 6 * ‖w x‖ ^ 2 := funext fun x ↦ by ring
      rw [hsub_pt, integral_sub hV_int (hw_int.const_mul 6), integral_const_mul]
    simp only [zero_div, Real.exp_zero, Complex.ofReal_one, one_mul, mul_zero,
      gradient_fun_const, norm_zero, zero_pow two_ne_zero, sub_zero, one_pow] at hcor hloc
    have hfr : frontier (ball (0 : R2) R) = sphere (0 : R2) R := frontier_ball 0 hR.1.ne'
    have : IsFiniteMeasure (ballGaussGreenBundle 2 0 R).boundaryMeasure :=
      (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.1
    have hbd1 : |∫ x in frontier (ball (0 : R2) R),
        (starRingEnd ℂ (w x) * fderiv ℝ w x
          ((ballGaussGreenBundle 2 0 R).outwardNormal x)).re
        ∂(ballGaussGreenBundle 2 0 R).boundaryMeasure| ≤ Mdw ^ 2 * (1 - R) * Cvol := by
      have hcongr : EqOn (fun x ↦ (starRingEnd ℂ (w x) * fderiv ℝ w x
          ((ballGaussGreenBundle 2 0 R).outwardNormal x)).re)
          (fun x ↦ (starRingEnd ℂ (w x) * fderiv ℝ w x (R⁻¹ • x)).re)
          (frontier (ball (0 : R2) R)) := fun x hx ↦ by
        dsimp only
        rw [ballGaussGreenBundle_outwardNormal_eq_inv_radius_smul (by norm_num) 0 hR.1 hx,
          sub_zero]
      rw [setIntegral_congr_fun isClosed_frontier.measurableSet hcongr, ← Real.norm_eq_abs]
      have hint_b : IntegrableOn
          (fun x ↦ ‖(starRingEnd ℂ (w x) * fderiv ℝ w x (R⁻¹ • x)).re‖)
          (frontier (ball (0 : R2) R)) (ballGaussGreenBundle 2 0 R).boundaryMeasure := by
        have hc_b : ContinuousOn
            (fun x ↦ ‖(starRingEnd ℂ (w x) * fderiv ℝ w x (R⁻¹ • x)).re‖)
            (frontier (ball (0 : R2) R)) := by
          rw [hfr]
          have hsub_s : sphere (0 : R2) R ⊆ closedBall (0 : R2) 1 :=
            sphere_subset_closedBall.trans (closedBall_subset_closedBall hR.2.le)
          exact (Complex.continuous_re.comp_continuousOn
            ((Complex.conjCLE.continuous.comp_continuousOn
              (hw.continuousOn.mono (hsub_s.trans hsub))).mul
              ((hfd_w_cont.mono hsub_s).clm_apply
                (((continuous_const : Continuous fun _ : R2 ↦ R⁻¹).smul
                  continuous_id).continuousOn)))).norm
        exact hc_b.integrableOn_compact (hfr ▸ isCompact_sphere 0 R)
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt_b : ∀ x ∈ frontier (ball (0 : R2) R),
          ‖(starRingEnd ℂ (w x) * fderiv ℝ w x (R⁻¹ • x)).re‖ ≤ Mdw ^ 2 * (1 - R) := by
        intro x hx
        have hxs : x ∈ sphere (0 : R2) R := hfr ▸ hx
        have hx_norm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hxs
        have hx_cl : x ∈ closedBall (0 : R2) 1 :=
          mem_closedBall_zero_iff.mpr (hx_norm ▸ hR.2.le)
        have h1 : ‖(starRingEnd ℂ (w x) * fderiv ℝ w x (R⁻¹ • x)).re‖ ≤
            ‖w x‖ * ‖fderiv ℝ w x (R⁻¹ • x)‖ := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_conj]
        have h2 : ‖fderiv ℝ w x (R⁻¹ • x)‖ ≤ Mdw := by
          refine ((fderiv ℝ w x).le_opNorm _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.1.le), hx_norm,
            inv_mul_cancel₀ hR.1.ne', mul_one]
          exact hMdw x hx_cl
        calc ‖(starRingEnd ℂ (w x) * fderiv ℝ w x (R⁻¹ • x)).re‖
            ≤ ‖w x‖ * ‖fderiv ℝ w x (R⁻¹ • x)‖ := h1
          _ ≤ (Mdw * (1 - R)) * Mdw :=
              mul_le_mul (hw_lip_bdry hR x hxs) h2 (norm_nonneg _)
                (mul_nonneg hMdw0 (sub_nonneg.mpr hR.2.le))
          _ = Mdw ^ 2 * (1 - R) := by ring
      have hmono := setIntegral_mono_on hint_b integrableOn_const isClosed_frontier.measurableSet
        hpt_b
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
      exact hmono.trans
        (mul_le_mul_of_nonneg_left (hsphere_le hR)
          (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hR.2.le)))
    have hbd2 : |∫ x in frontier (ball (0 : R2) R),
        ‖w x‖ ^ 2 * ⟪f x, (ballGaussGreenBundle 2 0 R).outwardNormal x⟫_ℝ
        ∂(ballGaussGreenBundle 2 0 R).boundaryMeasure| ≤ Mdw ^ 2 * (3 * (1 - R)) * Cvol := by
      have hcongr : EqOn (fun x ↦ ‖w x‖ ^ 2 * ⟪f x, (ballGaussGreenBundle 2 0 R).outwardNormal x⟫_ℝ)
          (fun x ↦ ‖w x‖ ^ 2 * ⟪((‖x‖ ^ 2 - 3) / (1 - ‖x‖ ^ 2)) • x, R⁻¹ • x⟫_ℝ)
          (frontier (ball (0 : R2) R)) := fun x hx ↦ by
        have hx_cl : x ∈ closedBall (0 : R2) R := by
          rw [← closure_ball (0 : R2) hR.1.ne']; exact frontier_subset_closure hx
        have hx1 : x ∈ ball (0 : R2) 1 := hR1 hx_cl
        dsimp only [f]
        rw [ballGaussGreenBundle_outwardNormal_eq_inv_radius_smul (by norm_num) 0 hR.1 hx,
          sub_zero, gradient_prop3U0_div x hx1]
      rw [setIntegral_congr_fun isClosed_frontier.measurableSet hcongr, ← Real.norm_eq_abs]
      have hint_b : IntegrableOn
          (fun x ↦ ‖‖w x‖ ^ 2 * ⟪((‖x‖ ^ 2 - 3) / (1 - ‖x‖ ^ 2)) • x, R⁻¹ • x⟫_ℝ‖)
          (frontier (ball (0 : R2) R)) (ballGaussGreenBundle 2 0 R).boundaryMeasure := by
        have hc_b : ContinuousOn
            (fun x ↦ ‖‖w x‖ ^ 2 * ⟪((‖x‖ ^ 2 - 3) / (1 - ‖x‖ ^ 2)) • x, R⁻¹ • x⟫_ℝ‖)
            (frontier (ball (0 : R2) R)) := by
          rw [hfr]
          have hsub_s : sphere (0 : R2) R ⊆ closedBall (0 : R2) 1 :=
            sphere_subset_closedBall.trans (closedBall_subset_closedBall hR.2.le)
          refine (((((hw.continuousOn.mono (hsub_s.trans hsub)).norm.pow 2).mul
            continuousOn_const).norm : ContinuousOn
            (fun x ↦ ‖‖w x‖ ^ 2 * (((R ^ 2 - 3) / (1 - R ^ 2)) * R)‖) (sphere 0 R)).congr
            fun x hx ↦ ?_)
          have hx_norm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
          have h_in : ⟪((‖x‖ ^ 2 - 3) / (1 - ‖x‖ ^ 2)) • x, R⁻¹ • x⟫_ℝ =
              ((R ^ 2 - 3) / (1 - R ^ 2)) * R := by
            rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hx_norm]
            field_simp [hR.1.ne']
          dsimp only; rw [h_in]; rfl
        exact hc_b.integrableOn_compact (hfr ▸ isCompact_sphere 0 R)
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt_b : ∀ x ∈ frontier (ball (0 : R2) R),
          ‖‖w x‖ ^ 2 * ⟪((‖x‖ ^ 2 - 3) / (1 - ‖x‖ ^ 2)) • x, R⁻¹ • x⟫_ℝ‖ ≤
            Mdw ^ 2 * (3 * (1 - R)) := by
        intro x hx
        have hxs : x ∈ sphere (0 : R2) R := hfr ▸ hx
        have hx_norm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hxs
        have h1mR : 0 < 1 - R := sub_pos.mpr hR.2
        have h1mR2 : 1 - R ≤ 1 - R ^ 2 := by nlinarith [hR.1]
        have h_in_eq : ⟪((‖x‖ ^ 2 - 3) / (1 - ‖x‖ ^ 2)) • x, R⁻¹ • x⟫_ℝ =
            ((R ^ 2 - 3) / (1 - R ^ 2)) * R := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hx_norm]
          field_simp [hR.1.ne']
        rw [h_in_eq, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul,
          abs_of_pos hR.1, show |(R ^ 2 - 3) / (1 - R ^ 2)| = (3 - R ^ 2) / (1 - R ^ 2) by
            rw [abs_div, abs_of_neg (by nlinarith [hR.2]), abs_of_pos (by nlinarith [hR.1, hR.2]),
              neg_sub]]
        have hq0 : 0 ≤ (3 - R ^ 2) / (1 - R ^ 2) :=
          div_nonneg (by nlinarith [hR.2]) (by nlinarith [hR.1, hR.2])
        have hfrac : (3 - R ^ 2) / (1 - R ^ 2) ≤ 3 / (1 - R) :=
          div_le_div₀ (by positivity) (by linarith [sq_nonneg R]) h1mR h1mR2
        have h_bd : ((3 - R ^ 2) / (1 - R ^ 2)) * R ≤ 3 / (1 - R) :=
          (mul_le_of_le_one_right hq0 hR.2.le).trans hfrac
        have hw2 : ‖w x‖ ^ 2 ≤ Mdw ^ 2 * (1 - R) ^ 2 := by
          calc ‖w x‖ ^ 2 ≤ (Mdw * (1 - R)) ^ 2 :=
                (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMdw0 h1mR.le)).mpr (hw_lip_bdry hR x hxs)
            _ = Mdw ^ 2 * (1 - R) ^ 2 := by ring
        calc ‖w x‖ ^ 2 * (((3 - R ^ 2) / (1 - R ^ 2)) * R)
            ≤ (Mdw ^ 2 * (1 - R) ^ 2) * (3 / (1 - R)) :=
              mul_le_mul hw2 h_bd (mul_nonneg hq0 hR.1.le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = Mdw ^ 2 * (3 * (1 - R)) := by field_simp [h1mR.ne']
      have hmono := setIntegral_mono_on hint_b integrableOn_const isClosed_frontier.measurableSet
        hpt_b
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
      exact hmono.trans
        (mul_le_mul_of_nonneg_left (hsphere_le hR)
          (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr hR.2.le))))
    have hbd1' := (le_abs_self _).trans hbd1
    have hbd2' := (neg_le_abs _).trans hbd2
    have hcor' : (∫ x in ball (0 : R2) R, ‖magMomentum 1 1 0 w x‖ ^ 2) +
        ∫ x in ball (0 : R2) R, example9V x * ‖w x‖ ^ 2 =
        (∫ x in ball (0 : R2) R,
          (magSchrodingerOp 1 1 0 example9V w x * starRingEnd ℂ (w x)).re) +
        ∫ x in frontier (ball (0 : R2) R), (starRingEnd ℂ (w x) *
          fderiv ℝ w x ((ballGaussGreenBundle 2 0 R).outwardNormal x)).re
          ∂(ballGaussGreenBundle 2 0 R).boundaryMeasure := hcor
    have hloc' : (∫ x in ball (0 : R2) R, ‖shiftedMagMomentum 1 1 0 f w x‖ ^ 2) =
        ((∫ x in ball (0 : R2) R, ‖magMomentum 1 1 0 w x‖ ^ 2) +
          ∫ x in ball (0 : R2) R, (fderivDivergence f x + ‖f x‖ ^ 2) * ‖w x‖ ^ 2) -
        ∫ x in frontier (ball (0 : R2) R),
          ‖w x‖ ^ 2 * ⟪f x, (ballGaussGreenBundle 2 0 R).outwardNormal x⟫_ℝ
          ∂(ballGaussGreenBundle 2 0 R).boundaryMeasure := hloc.2.2.2
    linarith [hloc', hcor', hpot_int]
  have hrhs_tend : Tendsto (fun R : ℝ ↦
      (∫ x in ball (0 : R2) R,
        (magSchrodingerOp 1 1 0 example9V w x * starRingEnd ℂ (w x)).re) -
        6 * (∫ x in ball (0 : R2) R, ‖w x‖ ^ 2) +
        (Mdw ^ 2 * (1 - R) * Cvol + Mdw ^ 2 * (3 * (1 - R)) * Cvol))
      (𝓝[<] 1)
      (𝓝 ((∫ x in ball (0 : R2) 1,
        (magSchrodingerOp 1 1 0 example9V w x * starRingEnd ℂ (w x)).re) -
        6 * (∫ x in ball (0 : R2) 1, ‖w x‖ ^ 2))) := by
    have h1 := tendsto_setIntegral_ball_one
      ((continuousOn_magSchrodingerOp_zero hUw hw).mono hsub)
    have h2 := tendsto_setIntegral_ball_one ((hw.continuousOn.mono hsub).norm.pow 2)
    have h3 : Tendsto (fun R : ℝ ↦ Mdw ^ 2 * (1 - R) * Cvol + Mdw ^ 2 * (3 * (1 - R)) * Cvol)
        (𝓝[<] 1) (𝓝 0) := by
      have hid : Tendsto (fun R : ℝ ↦ R) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hsub1 : Tendsto (fun R : ℝ ↦ 1 - R) (𝓝[<] 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub hid
      rw [sub_self] at hsub1
      have h0 : Tendsto (fun R : ℝ ↦ Mdw ^ 2 * (1 - R) * Cvol + Mdw ^ 2 * (3 * (1 - R)) * Cvol)
          (𝓝[<] 1) (𝓝 (Mdw ^ 2 * 0 * Cvol + Mdw ^ 2 * (3 * 0) * Cvol)) :=
        ((tendsto_const_nhds.mul hsub1).mul tendsto_const_nhds).add
          ((tendsto_const_nhds.mul (tendsto_const_nhds.mul hsub1)).mul tendsto_const_nhds)
      simpa only [mul_zero, zero_mul, add_zero] using h0
    have hres := (h1.sub (h2.const_mul (6 : ℝ))).add h3
    simpa only [Pi.pow_apply, add_zero] using hres
  have hrho : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      (∫ x in ball (0 : R2) ρ,
        ‖shiftedMagMomentum 1 1 0 f w x‖ ^ 2) ≤
      (∫ x in ball (0 : R2) 1,
        (magSchrodingerOp 1 1 0 example9V w x * starRingEnd ℂ (w x)).re) -
        6 * ∫ x in ball (0 : R2) 1, ‖w x‖ ^ 2 := by
    intro ρ hρ
    refine ge_of_tendsto hrhs_tend ?_
    filter_upwards [Ioo_mem_nhdsLT hρ.2] with R hR
    have hR_mem : R ∈ Ioo (0 : ℝ) 1 := ⟨hρ.1.trans hR.1, hR.2⟩
    have hD_R := isGaussGreenBoundaryDomain_ball (n := 2) (by norm_num) (0 : R2) hR_mem.1
    have hR1 : closedBall (0 : R2) R ⊆ ball (0 : R2) 1 := closedBall_subset_ball hR_mem.2
    have hU_int : closure (ball (0 : R2) R) ⊆ ball (0 : R2) 1 ∩ Uw := by
      rw [closure_ball 0 hR_mem.1.ne']
      exact subset_inter hR1 (hR1.trans (ball_subset_closedBall.trans hsub))
    have hA_int : IntegrableOn (fun _ : R2 ↦ ‖(0 : R2)‖ ^ 2) (ball 0 R) volume := by
      simp only [norm_zero, zero_pow two_ne_zero]; exact integrableOn_zero
    have hs_int := (lavine_ocarroll_domain hD_R isOpen_ball isBounded_ball (isOpen_ball.inter hUw)
      hU_int 1 1 aestronglyMeasurable_const hA_int (hf_cd.mono inter_subset_left)
      ((hw.of_le (by norm_num)).mono inter_subset_right)).1
    have hmono := setIntegral_mono_set hs_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (ball_subset_ball hR.1.le))
    exact hmono.trans (hkey R hR_mem)
  have hnn : 0 ≤ ∫ x in ball (0 : R2) (1 / 2),
      ‖shiftedMagMomentum 1 1 0 f w x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hineq := hnn.trans (hrho (1 / 2) ⟨by norm_num, by norm_num⟩)
  exact ⟨by linarith, hrho⟩

/-- For $M = B(0, 1) \subset \mathbb{R}^2$, `(6, prop3U0)` is a normalized non-degenerate
Dirichlet ground state of $P_0 = -\Delta + \|x\|^2$. -/
theorem prop3_u0_groundState :
    IsNormalizedDirichletGroundState (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 1 0
      example9V 6 (fun x ↦ (prop3U0 x : ℂ)) := by
  rw [isNormalizedDirichletGroundState_iff]
  have hu0_c : ContDiff ℝ ∞ fun y : R2 ↦ (prop3U0 y : ℂ) :=
    Complex.ofRealCLM.contDiff.comp prop3U0_contDiff
  refine ⟨⟨univ, isOpen_univ, subset_univ _, hu0_c.contDiffOn.of_le (by simp)⟩,
    fun x hx ↦ by rw [prop3U0_zero hx, Complex.ofReal_zero], prop3U0_norm_sq_integral,
    fun x _ ↦ prop3U0_eigen 1 x, fun w hw_reg hw_bdry hw_norm ↦ ?_⟩
  rcases hw_reg with ⟨Uw, hUw, hsub, hw⟩
  have hsub_cl : closedBall (0 : R2) 1 ⊆ Uw := by
    rwa [← closure_ball (0 : R2) one_ne_zero]
  obtain ⟨hge, hrho⟩ := shiftedMagMomentum_zero_eq_zero_of_ball hUw hsub_cl hw hw_bdry
  rw [hw_norm, sub_self, mul_zero, add_zero] at hge
  refine ⟨hge, fun heq ↦ ?_⟩
  let f : R2 → R2 := fun y ↦ (prop3U0 y)⁻¹ • gradient prop3U0 y
  let v : R2 → ℂ := fun y ↦ w y / (prop3U0 y : ℂ)
  have hv_cd : ContDiffOn ℝ 1 v (ball (0 : R2) 1) := by
    have hinv_r : ContDiffOn ℝ 1 (fun y : R2 ↦ (prop3U0 y)⁻¹) (ball 0 1) :=
      (prop3U0_contDiff.contDiffOn.of_le (by simp)).inv fun x hx ↦ (prop3U0_pos hx).ne'
    have hdiv : ContDiffOn ℝ 1 (fun y : R2 ↦ (((prop3U0 y)⁻¹ : ℝ) : ℂ)) (ball 0 1) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hinv_r
    exact (((hw.of_le (by norm_num)).mono (ball_subset_closedBall.trans hsub_cl)).mul hdiv).congr
      fun x _ ↦ by dsimp only [v]; rw [div_eq_mul_inv, Complex.ofReal_inv]
  have hs_cont : ContinuousOn (fun x ↦ ‖shiftedMagMomentum 1 1 0 f w x‖ ^ 2)
      (ball (0 : R2) 1) := by
    have hsm_cont (j : Fin 2) : ContinuousOn
        (fun x ↦ (-Complex.I * (1 : ℂ)) * fderiv ℝ w x (ej j) - 0 +
          Complex.I * (1 : ℂ) * (f x j : ℂ) * w x) (ball 0 1) := by
      have hf_c : ContinuousOn f (ball 0 1) :=
        (contDiffOn_logDeriv isOpen_ball (prop3U0_contDiff.contDiffOn.of_le (by simp))
          fun x hx ↦ (prop3U0_pos hx).ne').continuousOn
      have hfd_c : ContinuousOn (fderiv ℝ w) (ball 0 1) := fun x hx ↦
        (((hw.contDiffAt (hUw.mem_nhds (hsub_cl (ball_subset_closedBall hx)))).fderiv_right
          (m := 1) (by norm_num)).continuousAt).continuousWithinAt
      exact ((continuousOn_const.mul (hfd_c.clm_apply continuousOn_const)).sub
        continuousOn_const).add ((continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((pR j).continuous.comp_continuousOn hf_c))).mul
        (hw.continuousOn.mono (ball_subset_closedBall.trans hsub_cl)))
    have hnorm : EqOn (fun x ↦ ‖shiftedMagMomentum 1 1 0 f w x‖ ^ 2)
        (fun x ↦ ∑ j : Fin 2, ‖(-Complex.I * (1 : ℂ)) * fderiv ℝ w x (ej j) - 0 +
          Complex.I * (1 : ℂ) * (f x j : ℂ) * w x‖ ^ 2) (ball 0 1) := by
      intro x _; dsimp only
      rw [shiftedMagMomentum_apply, EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_toLp, magMomentum_apply, Pi.zero_apply, PiLp.zero_apply, mul_zero,
        Complex.ofReal_zero, zero_mul, Complex.ofReal_one]
    exact (continuousOn_finsetSum Finset.univ fun j _ ↦ (hsm_cont j).norm.pow 2).congr hnorm
  have hsm_zero : ∀ x ∈ ball (0 : R2) 1, shiftedMagMomentum 1 1 0 f w x = 0 := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    let ρ : ℝ := (‖x‖ + 1) / 2
    have hρ : ρ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp only [ρ]; linarith [norm_nonneg x], by dsimp only [ρ]; linarith⟩
    have hx_ρ : x ∈ ball (0 : R2) ρ := mem_ball_zero_iff.mpr (by dsimp only [ρ]; linarith)
    have hle0 := hrho ρ hρ
    rw [heq, hw_norm, mul_one, sub_self] at hle0
    have hs_int : IntegrableOn (fun y ↦ ‖shiftedMagMomentum 1 1 0 f w y‖ ^ 2)
        (ball (0 : R2) ρ) volume :=
      ((hs_cont.mono (closedBall_subset_ball hρ.2)).integrableOn_compact
        (isCompact_closedBall (0 : R2) ρ)).mono_set ball_subset_closedBall
    have hzero_int : ∫ y in ball (0 : R2) ρ, ‖shiftedMagMomentum 1 1 0 f w y‖ ^ 2 = 0 :=
      le_antisymm hle0 (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae_zero : (fun y ↦ ‖shiftedMagMomentum 1 1 0 f w y‖ ^ 2) =ᵐ[volume.restrict
        (ball (0 : R2) ρ)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hs_int).1 hzero_int
    have heq_open := Measure.eqOn_open_of_ae_eq hae_zero isOpen_ball
      (hs_cont.mono (ball_subset_ball hρ.2.le)) continuousOn_const
    have hx0 := heq_open hx_ρ
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hx0)
  have hfd_v_zero : ∀ x ∈ ball (0 : R2) 1, fderivWithin ℝ v (ball (0 : R2) 1) x = 0 := by
    intro x hx
    have hu0_ne : (prop3U0 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (prop3U0_pos hx).ne'
    have hu0_d : DifferentiableAt ℝ prop3U0 x := prop3U0_contDiff.differentiable (by simp) x
    have hw_d : DifferentiableAt ℝ w x :=
      (hw.contDiffAt (hUw.mem_nhds (hsub_cl (ball_subset_closedBall hx)))).differentiableAt
        (by norm_num)
    rw [fderivWithin_of_isOpen isOpen_ball hx]
    have hsm_j (j : Fin 2) : (-Complex.I) * fderiv ℝ w x (ej j) +
        Complex.I * (f x j : ℂ) * w x = 0 := by
      have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z j) (hsm_zero x hx)
      simpa [shiftedMagMomentum_apply, magMomentum_apply] using h0
    have hfd_j (j : Fin 2) : fderiv ℝ v x (ej j) = 0 := by
      have hu0_cd : HasFDerivAt (fun y ↦ (prop3U0 y : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ prop3U0 x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x hu0_d.hasFDerivAt
      have hv_d : DifferentiableAt ℝ v x :=
        ((hv_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero)
      have hprod_ev : (fun y ↦ (prop3U0 y : ℂ) * v y) =ᶠ[𝓝 x] w := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        have hy_ne : (prop3U0 y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (prop3U0_pos hy).ne'
        dsimp only [v]; exact mul_div_cancel₀ _ hy_ne
      have hprod_fd := (hu0_cd.fun_mul hv_d.hasFDerivAt).congr_of_eventuallyEq hprod_ev.symm
      have hw_j : fderiv ℝ w x (ej j) =
          (prop3U0 x : ℂ) * fderiv ℝ v x (ej j) +
            (fderiv ℝ prop3U0 x (ej j) : ℂ) * v x := by
        rw [hprod_fd.fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          Complex.ofRealCLM_apply, smul_eq_mul]
        ring
      have hgrad_j : fderiv ℝ prop3U0 x (ej j) = prop3U0 x * f x j := by
        dsimp only [f]
        rw [PiLp.smul_apply, smul_eq_mul, ← inner_gradient_left,
          EuclideanSpace.inner_single_right, conj_trivial, one_mul,
          mul_inv_cancel_left₀ (prop3U0_pos hx).ne']
      have hvx : (prop3U0 x : ℂ) * (f x j : ℂ) * v x = (f x j : ℂ) * w x := by
        dsimp only [v]; field_simp [hu0_ne]
      have h0' : (-Complex.I) * (prop3U0 x : ℂ) * fderiv ℝ v x (ej j) = 0 := by
        have h1 := hsm_j j
        rw [hw_j, hgrad_j] at h1
        push_cast at h1
        rw [mul_assoc (prop3U0 x : ℂ) ((f x j : ℂ)) (v x),
          ← mul_assoc (prop3U0 x : ℂ) ((f x j : ℂ)) (v x), hvx] at h1
        linear_combination h1
      exact (mul_eq_zero.mp h0').resolve_left
        (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu0_ne)
    ext z
    have hdecomp : z = z 0 • ej 0 + z 1 • ej 1 := by
      ext j; fin_cases j <;> simp [ej]
    conv_lhs => rw [hdecomp]
    simp [map_add, map_smul, hfd_j 0, hfd_j 1]
  refine ⟨v 0, fun x hx ↦ ?_⟩
  have hconst := (convex_ball (0 : R2) 1).is_const_of_fderivWithin_eq_zero
    (hv_cd.differentiableOn one_ne_zero) hfd_v_zero hx (mem_ball_self zero_lt_one)
  have hu0_ne : (prop3U0 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (prop3U0_pos hx).ne'
  dsimp only [v] at hconst ⊢
  rw [← hconst, div_mul_cancel₀ _ hu0_ne]

end UnitDiskGroundState

end Papers.arxiv_2310_08190

end
