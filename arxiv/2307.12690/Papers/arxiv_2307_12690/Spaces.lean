module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Keddi, Aicha Nemsi, Abdelfeteh Fareh,
   "On the stability of a double porous elastic system with visco-porous dampings",
   arXiv:2307.12690, https://arxiv.org/abs/2307.12690. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2307_12690.Params
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Sobolev Function Spaces, Wirtinger–Poincaré Bounds, and Mean-Zero ODE Reduction

This module sets up the canonical Sobolev function spaces on `(0, π)` for the one-dimensional
double-porous elastic system of `arXiv:2307.12690` (Section 2), together with their
Wirtinger–Poincaré inequalities, integration-by-parts identities, one-dimensional elliptic
regularity, explicit trigonometric eigenmodes, and the $4 \times 4$ matrix-exponential reduction
to zero-mean porous variables.

## Main declarations

* `omegaPi`, `L2Pi`, `H1Pi`, `H10Pi`, `H2Pi`: canonical `L²(0, π)`, `H¹(0, π)`, `H¹₀(0, π)`, and
  `H²(0, π)` spaces built on `TauCeti.W1p`, `TauCeti.W1p0`, and `TauCeti.Wkp`.
* `l2StarSubmodule`, `L2StarPi`, `h1StarSubmodule`, `H1StarPi`, `projectMeanZeroH1`: the closed
  zero-mean subspaces $L_*^2(0, \pi)$ and $H_*^1(0, \pi)$ of Section 2 and the zero-mean
  projection $\widetilde{\varphi}(x) = \varphi^*(x) - \frac{1}{\pi} \int_0^\pi \varphi^*(y)\,dy$.
* `integral_sq_le_deriv_sq_of_H10`, `integral_sq_le_deriv_sq_of_H1Star`: sharp 1D
  Wirtinger–Poincaré bounds on `(0, π)` with optimal constant `1`.
* `h2DirichletSubmodule`, `H2DirichletPi`, `h2StarSubmodule`, `H2StarPi`: the operator-domain
  spaces $H^2(0, \pi) \cap H_0^1(0, π)$ and $H_*^2(0, \pi)$ with homogeneous Neumann boundary
  conditions $\varphi'(0) = \varphi'(\pi) = 0$.
* `exists_H2Pi_of_weak_poisson` and `mem_h2StarSubmodule_of_weak_neumann`: one-dimensional
  elliptic regularity and extraction of homogeneous Neumann boundary values on `(0, π)`.
* `sinMode` and `cosMode`: explicit Dirichlet and zero-mean Neumann eigenmodes $\sin(nx)$ and
  $\cos(nx)$ ($n \ge 1$) in `H2DirichletPi` and `H2StarPi`.
* `meanOdeMatrix`, `meanOdeEvolution`, `hasDerivAt_meanOdeEvolution`: the $4 \times 4$ linear ODE
  governing spatial averages.

## Source correspondence

* `main.tex` (`arXiv:2307.12690`):
  - Section 2 (`\label{X}`, lines 373–569) — `L2StarPi`, `H1StarPi`,
    `H2DirichletPi`, `H2StarPi`, `meanOdeMatrix`, `meanOdeEvolution`.
  - Section 2 (`\label{d}`, lines 739–817) — `projectMeanZeroH1`,
    `exists_H2Pi_of_weak_poisson`, `mem_h2StarSubmodule_of_weak_neumann`.
  - Section 4 (lines 1286–1308) — `sinMode`, `cosMode`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_12690

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-- The open spatial domain `(0, π) ⊂ ℝ`. -/
abbrev omegaPi : Opens ℝ := ⟨Ioo 0 Real.pi, isOpen_Ioo⟩

/-- Canonical `L²(0, π)` Hilbert space. -/
abbrev L2Pi := Lp ℝ 2 (volume.restrict (omegaPi : Set ℝ))

/-- Canonical first-order Sobolev Hilbert space `H¹(0, π) = W^{1,2}(0, π)`. -/
abbrev H1Pi := TauCeti.W1p volume omegaPi 2

/-- Canonical zero-boundary Sobolev Hilbert space `H¹₀(0, π) = W^{1,2}_0(0, π)`. -/
abbrev H10Pi := TauCeti.W1p0 volume omegaPi 2

/-- Canonical second-order Sobolev space `H²(0, π) = W^{2,2}(0, π)`. -/
abbrev H2Pi := TauCeti.Wkp volume omegaPi 2 2

local instance instIsFiniteMeasureOmegaPi :
    IsFiniteMeasure (volume.restrict (omegaPi : Set ℝ)) :=
  ⟨by simp⟩

/-- Value projection `H¹(0, π) →L[ℝ] L²(0, π)`. -/
def h1ValL : H1Pi →L[ℝ] L2Pi := TauCeti.W1p.valueL

/-- Weak derivative projection `H¹(0, π) →L[ℝ] L²(0, π)`. -/
def h1DerivL : H1Pi →L[ℝ] L2Pi := TauCeti.W1p.gradientL

/-- Value projection `H¹₀(0, π) →L[ℝ] L²(0, π)`. -/
def h10ValL : H10Pi →L[ℝ] L2Pi := TauCeti.W1p0.valueL

/-- Weak derivative projection `H¹₀(0, π) →L[ℝ] L²(0, π)`. -/
def h10DerivL : H10Pi →L[ℝ] L2Pi :=
  h1DerivL.comp (TauCeti.w1p0Submodule volume omegaPi 2).toSubmodule.subtypeL

/-- Lower-order projection `H²(0, π) →L[ℝ] H¹(0, π)`. -/
def h2LowerL : H2Pi →L[ℝ] H1Pi := TauCeti.Wkp.lowerOrderL 1

/-- First-order weak derivative `H²(0, π) →L[ℝ] H¹(0, π)`. -/
def h2Deriv1W1pL : H2Pi →L[ℝ] H1Pi := TauCeti.Wkp.derivW1pL 0 Real.pi 2

/-- Second-order weak derivative `H²(0, π) →L[ℝ] L²(0, π)`. -/
def h2Deriv2L : H2Pi →L[ℝ] L2Pi := h1DerivL.comp h2Deriv1W1pL

theorem h1ValL_apply (u : H1Pi) : h1ValL u = TauCeti.W1p.value u :=
  TauCeti.W1p.valueL_apply u

theorem h1DerivL_apply (u : H1Pi) : h1DerivL u = TauCeti.W1p.gradient u :=
  TauCeti.W1p.gradientL_apply u

theorem h10ValL_apply (u : H10Pi) : h10ValL u = h1ValL (u : H1Pi) :=
  (TauCeti.W1p0.valueL_apply u).trans (TauCeti.W1p.valueL_apply (u : H1Pi)).symm

theorem h10DerivL_apply (u : H10Pi) : h10DerivL u = h1DerivL (u : H1Pi) := (rfl)

theorem h2LowerL_apply (u : H2Pi) : h2LowerL u = TauCeti.Wkp.lowerOrder 1 u :=
  TauCeti.Wkp.lowerOrderL_apply 1 u

theorem h2Deriv2L_apply (u : H2Pi) : h2Deriv2L u = h1DerivL (h2Deriv1W1pL u) := (rfl)

/-- Bridge between interval integrals `∫ x in 0..π, f x` and restricted set integrals on
`omegaPi`. -/
theorem intervalIntegral_pi_eq_setIntegral (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..Real.pi, f x = ∫ x in (omegaPi : Set ℝ), f x := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  rfl

/-- `L²(0, π)` inner product written as an interval integral on `(0, π)`. -/
theorem inner_L2Pi_eq_integral (f g : L2Pi) :
    ⟪f, g⟫_ℝ = ∫ x in (0 : ℝ)..Real.pi, f x * g x := by
  rw [intervalIntegral_pi_eq_setIntegral, L2.inner_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  simp [mul_comm]

/-- Squared `L²(0, π)` norm written as an interval integral on `(0, π)`. -/
theorem norm_L2Pi_sq_eq_integral (f : L2Pi) :
    ‖f‖ ^ 2 = ∫ x in (0 : ℝ)..Real.pi, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_L2Pi_eq_integral]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

private lemma intervalIntegrable_sq_of_mem_L2Pi (f : L2Pi) :
    IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 Real.pi := by
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2 ?_
  have h := (Lp.memLp f).integrable_mul (Lp.memLp f)
  simp only [sq]
  exact h

/-- Squared `H¹(0, π)` norm decomposed into value and derivative integrals on `(0, π)`. -/
theorem norm_H1Pi_sq_eq_integral (u : H1Pi) :
    ‖u‖ ^ 2 = ∫ x in (0 : ℝ)..Real.pi, (h1ValL u x ^ 2 + h1DerivL u x ^ 2) := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u,
    ← h1ValL_apply, ← h1DerivL_apply, norm_L2Pi_sq_eq_integral, norm_L2Pi_sq_eq_integral,
    ← intervalIntegral.integral_add (intervalIntegrable_sq_of_mem_L2Pi _)
      (intervalIntegrable_sq_of_mem_L2Pi _)]

/-- Continuous linear functional `f ↦ ∫₀^π f(x) dx` on `L²(0, π)`. -/
def integralL2PiL : L2Pi →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x in (0 : ℝ)..Real.pi, f x
      map_add' := fun f g ↦ by
        simp only [intervalIntegral_pi_eq_setIntegral]
        have hf : IntegrableOn f (omegaPi : Set ℝ) volume :=
          (Lp.memLp f).integrable one_le_two
        have hg : IntegrableOn g (omegaPi : Set ℝ) volume :=
          (Lp.memLp g).integrable one_le_two
        rw [← MeasureTheory.integral_add hf hg]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        exact hx
      map_smul' := fun c f ↦ by
        simp only [intervalIntegral_pi_eq_setIntegral, RingHom.id_apply, smul_eq_mul,
          ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        exact hx }
    ‖Lp.const 2 (volume.restrict (omegaPi : Set ℝ)) (1 : ℝ)‖
    (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, intervalIntegral_pi_eq_setIntegral,
        Real.norm_eq_abs]
      have hinner : ⟪Lp.const 2 (volume.restrict (omegaPi : Set ℝ)) (1 : ℝ), f⟫_ℝ =
          ∫ x in (omegaPi : Set ℝ), f x := by
        rw [L2.inner_def]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (omegaPi : Set ℝ)) (1 : ℝ)]
          with x hx
        simp only [hx, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one]
      rw [← hinner]
      exact abs_real_inner_le_norm _ f)

theorem integralL2PiL_apply (f : L2Pi) :
    integralL2PiL f = ∫ x in (0 : ℝ)..Real.pi, f x := (rfl)

/-- Closed zero-mean submodule `L²_*(0, π) = {φ ∈ L²(0, π) : ∫₀^π φ(x) dx = 0}`. -/
def l2StarSubmodule : Submodule ℝ L2Pi :=
  LinearMap.ker integralL2PiL.toLinearMap

/-- Canonical zero-mean `L²_*(0, π)` Hilbert space. -/
abbrev L2StarPi := l2StarSubmodule

theorem isClosed_l2StarSubmodule : IsClosed (l2StarSubmodule : Set L2Pi) :=
  integralL2PiL.isClosed_ker

instance instCompleteSpaceL2StarPi : CompleteSpace L2StarPi :=
  isClosed_l2StarSubmodule.completeSpace_coe

@[simp]
theorem mem_l2StarSubmodule_iff (f : L2Pi) :
    f ∈ l2StarSubmodule ↔ ∫ x in (0 : ℝ)..Real.pi, f x = 0 := Iff.rfl

/-- Continuous linear functional `u ↦ ∫₀^π u(x) dx` on `H¹(0, π)`. -/
def integralH1PiL : H1Pi →L[ℝ] ℝ :=
  integralL2PiL.comp h1ValL

theorem integralH1PiL_apply (u : H1Pi) :
    integralH1PiL u = ∫ x in (0 : ℝ)..Real.pi, h1ValL u x := (rfl)

/-- Closed zero-mean submodule `H¹_*(0, π) = {φ ∈ H¹(0, π) : ∫₀^π φ(x) dx = 0}`. -/
def h1StarSubmodule : Submodule ℝ H1Pi :=
  LinearMap.ker integralH1PiL.toLinearMap

/-- Canonical zero-mean `H¹_*(0, π)` Hilbert space. -/
abbrev H1StarPi := h1StarSubmodule

theorem isClosed_h1StarSubmodule : IsClosed (h1StarSubmodule : Set H1Pi) :=
  integralH1PiL.isClosed_ker

instance instCompleteSpaceH1StarPi : CompleteSpace H1StarPi :=
  isClosed_h1StarSubmodule.completeSpace_coe

@[simp]
theorem mem_h1StarSubmodule_iff (u : H1Pi) :
    u ∈ h1StarSubmodule ↔ ∫ x in (0 : ℝ)..Real.pi, h1ValL u x = 0 := Iff.rfl

/-- Value projection `H¹_*(0, π) →L[ℝ] L²_*(0, π)`. -/
def h1StarValL : H1StarPi →L[ℝ] L2StarPi :=
  (h1ValL.comp h1StarSubmodule.subtypeL).codRestrict l2StarSubmodule fun u ↦ u.2

/-- Weak derivative projection `H¹_*(0, π) →L[ℝ] L²(0, π)`. -/
def h1StarDerivL : H1StarPi →L[ℝ] L2Pi :=
  h1DerivL.comp h1StarSubmodule.subtypeL

theorem h1StarValL_coe (u : H1StarPi) : (h1StarValL u : L2Pi) = h1ValL (u : H1Pi) := (rfl)

theorem h1StarDerivL_apply (u : H1StarPi) : h1StarDerivL u = h1DerivL (u : H1Pi) := (rfl)

/-- Integral of the constant `1` on `(0, π)` is `π`. -/
theorem integralH1PiL_const_one :
    integralH1PiL (TauCeti.W1p.const 1 : H1Pi) = Real.pi := by
  rw [integralH1PiL_apply, intervalIntegral_pi_eq_setIntegral, h1ValL_apply,
    TauCeti.W1p.value_const]
  have hae := Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (omegaPi : Set ℝ)) (1 : ℝ)
  rw [MeasureTheory.integral_congr_ae hae]
  simp [Real.pi_pos.le]

/-- Zero-mean projection `φ* ↦ φ* - (1/π) ∫₀^π φ*` from `H¹(0, π)` onto `H¹_*(0, π)`. -/
def projectMeanZeroH1 (u : H1Pi) : H1StarPi :=
  ⟨u - ((1 / Real.pi) * integralH1PiL u) • TauCeti.W1p.const 1, by
    rw [mem_h1StarSubmodule_iff, ← integralH1PiL_apply, map_sub, map_smul,
      integralH1PiL_const_one, smul_eq_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring⟩

/-- Subtracting a spatial constant preserves the weak derivative on `(0, π)`. -/
theorem h1DerivL_projectMeanZeroH1 (u : H1Pi) :
    h1DerivL (projectMeanZeroH1 u : H1Pi) = h1DerivL u := by
  change h1DerivL (u - ((1 / Real.pi) * integralH1PiL u) • TauCeti.W1p.const 1) = h1DerivL u
  simp only [map_sub, map_smul, h1DerivL_apply,
    TauCeti.W1p.gradient_const (mu := volume) (Omega := omegaPi) (p := 2) (1 : ℝ),
    smul_zero, sub_zero]

/-- Sharp 1D Dirichlet Wirtinger–Poincaré inequality on `(0, π)`:
`∫₀^π u(x)² dx ≤ ∫₀^π u'(x)² dx` for `u ∈ H¹₀(0, π)`. -/
theorem integral_sq_le_deriv_sq_of_H10 (u : H10Pi) :
    ∫ x in (0 : ℝ)..Real.pi, h10ValL u x ^ 2 ≤ ∫ x in (0 : ℝ)..Real.pi, h10DerivL u x ^ 2 := by
  have htrace := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule Real.pi_pos u.2
  have hw := TauCeti.W1p.integral_value_sq_le_wirtinger Real.pi_pos (u : H1Pi) htrace
  have hconst : ((Real.pi - 0) / Real.pi) ^ 2 = 1 := by
    rw [sub_zero, div_self Real.pi_ne_zero, one_pow]
  rw [hconst, one_mul] at hw
  simpa only [h10ValL_apply, h10DerivL_apply, h1ValL_apply, h1DerivL_apply] using hw

/-- Sharp 1D zero-mean Neumann Wirtinger–Poincaré inequality on `(0, π)`:
`∫₀^π φ(x)² dx ≤ ∫₀^π φ'(x)² dx` for `φ ∈ H¹_*(0, π)`. -/
theorem integral_sq_le_deriv_sq_of_H1Star (φ : H1StarPi) :
    ∫ x in (0 : ℝ)..Real.pi, h1ValL (φ : H1Pi) x ^ 2 ≤
      ∫ x in (0 : ℝ)..Real.pi, h1DerivL (φ : H1Pi) x ^ 2 := by
  have hmem : ∫ x in (0 : ℝ)..Real.pi, h1ValL (φ : H1Pi) x = 0 := φ.2
  have hint : ∫ x in (0 : ℝ)..Real.pi, (TauCeti.W1p.value (φ : H1Pi) : ℝ → ℝ) x =
      (Real.pi - 0) * 0 := by
    rw [← h1ValL_apply, hmem, mul_zero]
  have hw :=
    TauCeti.W1p.integral_sub_const_sq_le_wirtinger_of_integral_eq Real.pi_pos (φ : H1Pi) hint
  have hconst : ((Real.pi - 0) / Real.pi) ^ 2 = 1 := by
    rw [sub_zero, div_self Real.pi_ne_zero, one_pow]
  rw [hconst, one_mul] at hw
  simp only [sub_zero] at hw
  simpa only [h1ValL_apply, h1DerivL_apply] using hw

/-- Norm bound `‖u‖_{H¹}² ≤ 2 ∫₀^π u'(x)² dx` on `H¹₀(0, π)`. -/
theorem norm_H10_sq_le_two_mul_deriv_sq (u : H10Pi) :
    ‖u‖ ^ 2 ≤ 2 * ∫ x in (0 : ℝ)..Real.pi, h10DerivL u x ^ 2 := by
  have hnorm : ‖u‖ ^ 2 = ‖(u : H1Pi)‖ ^ 2 := rfl
  rw [hnorm, norm_H1Pi_sq_eq_integral,
    intervalIntegral.integral_add (intervalIntegrable_sq_of_mem_L2Pi _)
      (intervalIntegrable_sq_of_mem_L2Pi _)]
  have hw := integral_sq_le_deriv_sq_of_H10 u
  simp only [h10ValL_apply, h10DerivL_apply] at hw ⊢
  linarith only [hw]

/-- Norm bound `‖φ‖_{H¹}² ≤ 2 ∫₀^π φ'(x)² dx` on `H¹_*(0, π)`. -/
theorem norm_H1Star_sq_le_two_mul_deriv_sq (φ : H1StarPi) :
    ‖φ‖ ^ 2 ≤ 2 * ∫ x in (0 : ℝ)..Real.pi, h1DerivL (φ : H1Pi) x ^ 2 := by
  have hnorm : ‖φ‖ ^ 2 = ‖(φ : H1Pi)‖ ^ 2 := rfl
  rw [hnorm, norm_H1Pi_sq_eq_integral,
    intervalIntegral.integral_add (intervalIntegrable_sq_of_mem_L2Pi _)
      (intervalIntegrable_sq_of_mem_L2Pi _)]
  have hw := integral_sq_le_deriv_sq_of_H1Star φ
  linarith only [hw]

/-- General Sobolev integration by parts on `(0, π)` with endpoint trace boundary terms. -/
theorem integral_H1_mul_deriv_eq_trace_sub (u v : H1Pi) :
    ∫ x in (0 : ℝ)..Real.pi, h1ValL u x * h1DerivL v x =
      (TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos u).2 *
          (TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos v).2 -
        (TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos u).1 *
          (TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos v).1 -
        ∫ x in (0 : ℝ)..Real.pi, h1DerivL u x * h1ValL v x := by
  have hibp :=
    TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub (p := 2) (q := 2)
      Real.pi_pos u v
  have hlhs : ∫ x in (0 : ℝ)..Real.pi, h1ValL u x * h1DerivL v x =
      ∫ x in (0 : ℝ)..Real.pi,
        TauCeti.W1p.intervalRepresentativeL (p := 2) Real.pi_pos u
            (projIcc 0 Real.pi Real.pi_pos.le x) *
          TauCeti.W1p.gradient v x := by
    rw [intervalIntegral_pi_eq_setIntegral, intervalIntegral_pi_eq_setIntegral]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) Real.pi_pos u]
      with x hx
    rw [h1ValL_apply, h1DerivL_apply, hx]
  have hrhs : ∫ x in (0 : ℝ)..Real.pi, h1DerivL u x * h1ValL v x =
      ∫ x in (0 : ℝ)..Real.pi,
        TauCeti.W1p.gradient u x *
          TauCeti.W1p.intervalRepresentativeL (p := 2) Real.pi_pos v
            (projIcc 0 Real.pi Real.pi_pos.le x) := by
    rw [intervalIntegral_pi_eq_setIntegral, intervalIntegral_pi_eq_setIntegral]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) Real.pi_pos v]
      with x hx
    rw [h1ValL_apply, h1DerivL_apply, hx]
  rw [hlhs, hrhs, hibp]

/-- Integration by parts on `(0, π)` when the first factor belongs to `H¹₀(0, π)`. -/
theorem integral_H10_mul_deriv_eq_neg (u : H10Pi) (v : H1Pi) :
    ∫ x in (0 : ℝ)..Real.pi, h10ValL u x * h1DerivL v x =
      -∫ x in (0 : ℝ)..Real.pi, h10DerivL u x * h1ValL v x := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule Real.pi_pos u.2
  have hibp := integral_H1_mul_deriv_eq_trace_sub (u : H1Pi) v
  rw [htr] at hibp
  simpa only [h10ValL_apply, h10DerivL_apply, Prod.fst_zero, Prod.snd_zero,
    zero_mul, sub_self, zero_sub] using hibp

/-- Integration by parts on `(0, π)` when the second factor belongs to `H¹₀(0, π)`. -/
theorem integral_H1_mul_H10_deriv_eq_neg (u : H1Pi) (v : H10Pi) :
    ∫ x in (0 : ℝ)..Real.pi, h1ValL u x * h10DerivL v x =
      -∫ x in (0 : ℝ)..Real.pi, h1DerivL u x * h10ValL v x := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule Real.pi_pos v.2
  have hibp := integral_H1_mul_deriv_eq_trace_sub u (v : H1Pi)
  rw [htr] at hibp
  simpa only [h10ValL_apply, h10DerivL_apply, Prod.fst_zero, Prod.snd_zero,
    mul_zero, sub_self, zero_sub] using hibp

/-- Submodule `H²(0, π) ∩ H¹₀(0, π)` for the elastic displacement domain. -/
def h2DirichletSubmodule : Submodule ℝ H2Pi :=
  (TauCeti.w1p0Submodule volume omegaPi 2).toSubmodule.comap h2LowerL.toLinearMap

/-- Canonical elastic operator-domain space `H²(0, π) ∩ H¹₀(0, π)`. -/
abbrev H2DirichletPi := h2DirichletSubmodule

/-- Endpoint trace of the weak first derivative on `[0, π]` for `u ∈ H²(0, π)`. -/
def neumannTraceL : H2Pi →L[ℝ] ℝ × ℝ :=
  (TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos).comp h2Deriv1W1pL

/-- Submodule `H²_*(0, π) = {φ ∈ H²(0, π) ∩ H¹_*(0, π) : φ'(0) = φ'(π) = 0}`. -/
def h2StarSubmodule : Submodule ℝ H2Pi :=
  (h1StarSubmodule.comap h2LowerL.toLinearMap) ⊓ LinearMap.ker neumannTraceL.toLinearMap

/-- Canonical porous operator-domain space `H²_*(0, π)`. -/
abbrev H2StarPi := h2StarSubmodule

theorem mem_h2DirichletSubmodule_iff (u : H2Pi) :
    u ∈ h2DirichletSubmodule ↔ h2LowerL u ∈ TauCeti.w1p0Submodule volume omegaPi 2 := Iff.rfl

theorem mem_h2StarSubmodule_iff (φ : H2Pi) :
    φ ∈ h2StarSubmodule ↔ h2LowerL φ ∈ h1StarSubmodule ∧ neumannTraceL φ = 0 :=
  Submodule.mem_inf

/-- The `L²(0, π)` value of `h2LowerL w` equals `TauCeti.Wkp.value 2 w`. -/
theorem h1ValL_h2LowerL (w : H2Pi) :
    h1ValL (h2LowerL w) = TauCeti.Wkp.value 2 w := by
  rw [h1ValL_apply]
  change TauCeti.W1p.value (TauCeti.Wkp.lowerOrderL 1 w) = TauCeti.Wkp.value 2 w
  rw [TauCeti.Wkp.lowerOrderL_apply 1 w, TauCeti.Wkp.value_lowerOrder_one w]

/-- The `L²(0, π)` weak derivative of `h2LowerL w` equals `W1p.gradient (Wkp.lowerOrder 1 w)`. -/
theorem h1DerivL_h2LowerL (w : H2Pi) :
    h1DerivL (h2LowerL w) = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) := by
  rw [h1DerivL_apply]
  change TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrderL 1 w) =
    TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w)
  rw [TauCeti.Wkp.lowerOrderL_apply 1 w]

/-- Almost everywhere on `(0, π)`, `h2Deriv2L w` equals `x ↦ Wkp.iteratedGradient 1 w x 1`. -/
theorem h2Deriv2L_ae (w : H2Pi) :
    (h2Deriv2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1 := by
  rw [h2Deriv2L_apply, h1DerivL_apply]
  exact TauCeti.Wkp.gradient_derivW1pL_ae (a := 0) (b := Real.pi) (p := 2) w

/-- The first-derivative Sobolev value of `u ∈ H²(0, π)` equals `h1DerivL (h2LowerL u)`. -/
theorem h1ValL_h2Deriv1W1pL (u : H2Pi) :
    h1ValL (h2Deriv1W1pL u) = h1DerivL (h2LowerL u) := by
  rw [h1ValL_apply, h1DerivL_h2LowerL]
  exact TauCeti.Wkp.value_derivW1pL u

/-- Second-order integration by parts `∫₀^π u'' v = - ∫₀^π u' v'` for `u ∈ H²(0, π)` and
`v ∈ H¹₀(0, π)`. -/
theorem integral_H2_deriv2_mul_H10_eq_neg (u : H2Pi) (v : H10Pi) :
    ∫ x in (0 : ℝ)..Real.pi, h2Deriv2L u x * h10ValL v x =
      -∫ x in (0 : ℝ)..Real.pi, h1DerivL (h2LowerL u) x * h10DerivL v x := by
  have hibp := integral_H1_mul_H10_deriv_eq_neg (h2Deriv1W1pL u) v
  rw [h1ValL_h2Deriv1W1pL u] at hibp
  have hcomm : ∫ x in (0 : ℝ)..Real.pi, h2Deriv2L u x * h10ValL v x =
      ∫ x in (0 : ℝ)..Real.pi, h1DerivL (h2Deriv1W1pL u) x * h10ValL v x := rfl
  rw [hcomm]
  linarith only [hibp]

/-- Second-order integration by parts `∫₀^π φ'' v = - ∫₀^π φ' v'` for `φ ∈ H²_*(0, π)` and
`v ∈ H¹(0, π)`. -/
theorem integral_H2Star_deriv2_mul_H1_eq_neg (φ : H2StarPi) (v : H1Pi) :
    ∫ x in (0 : ℝ)..Real.pi, h2Deriv2L (φ : H2Pi) x * h1ValL v x =
      -∫ x in (0 : ℝ)..Real.pi, h1DerivL (h2LowerL (φ : H2Pi)) x * h1DerivL v x := by
  have htr : TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos (h2Deriv1W1pL (φ : H2Pi)) = (0, 0) :=
    (Submodule.mem_inf.mp φ.2).2
  have hibp := integral_H1_mul_deriv_eq_trace_sub (h2Deriv1W1pL (φ : H2Pi)) v
  rw [htr, h1ValL_h2Deriv1W1pL (φ : H2Pi)] at hibp
  simp only [zero_mul, sub_self, zero_sub] at hibp
  have hcomm : ∫ x in (0 : ℝ)..Real.pi, h2Deriv2L (φ : H2Pi) x * h1ValL v x =
      ∫ x in (0 : ℝ)..Real.pi, h1DerivL (h2Deriv1W1pL (φ : H2Pi)) x * h1ValL v x := rfl
  rw [hcomm]
  linarith only [hibp]

/-- Endpoint trace of the constant Sobolev function `W1p.const c` on `(0, π)` is `(c, c)`. -/
theorem intervalTraceL_w1p_const (c : ℝ) :
    TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos
      (TauCeti.W1p.const c : H1Pi) = (c, c) := by
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalRepresentativeL_const]
  rfl

/-- One-dimensional elliptic regularity on `(0, π)`: if `u ∈ H¹(0, π)` and `f ∈ L²(0, π)` satisfy
`∫₀^π u' v' = - ∫₀^π f v` for every `v ∈ H¹₀(0, π)`, then `u ∈ H²(0, π)` with `u'' = f`. -/
theorem exists_H2Pi_of_weak_poisson (u : H1Pi) (f : L2Pi)
    (hweak : ∀ v : H10Pi,
      ∫ x in (0 : ℝ)..Real.pi, h1DerivL u x * h10DerivL v x =
        -∫ x in (0 : ℝ)..Real.pi, f x * h10ValL v x) :
    ∃ w : H2Pi, h2LowerL w = u ∧ h2Deriv2L w = f := by
  have hd₂ : TauCeti.HasWeakLineDerivOn volume omegaPi (h1DerivL u : ℝ → ℝ) (f : ℝ → ℝ) 1 := by
    have hdu_int : IntegrableOn (h1DerivL u : ℝ → ℝ) (omegaPi : Set ℝ) volume :=
      (Lp.memLp (h1DerivL u)).integrable one_le_two
    have hf_int : IntegrableOn (f : ℝ → ℝ) (omegaPi : Set ℝ) volume :=
      (Lp.memLp f).integrable one_le_two
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, hdu_int.locallyIntegrableOn, hf_int.locallyIntegrableOn, fun φ ↦ ?_⟩
    let v : H10Pi :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume omegaPi 2 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hv_eq := hweak v
    rw [intervalIntegral_pi_eq_setIntegral, intervalIntegral_pi_eq_setIntegral] at hv_eq
    have hlhs : ∫ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (h1DerivL u : ℝ → ℝ) x =
        ∫ x in (omegaPi : Set ℝ), h1DerivL u x * h10DerivL v x := by
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := omegaPi)
        (2 : ℝ≥0∞) φ] with x hx
      have hderiv : h10DerivL v x =
          TauCeti.gradientTestFunctionLp (mu := volume) (2 : ℝ≥0∞) φ x := by
        rw [h10DerivL_apply, h1DerivL_apply]
        exact congrArg (fun g : L2Pi ↦ g x) (TauCeti.W1p.gradient_ofTestFunctionₗ φ)
      have hld : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = _root_.gradient (φ : ℝ → ℝ) x := by
        have h1 : ⟪_root_.gradient (φ : ℝ → ℝ) x, (1 : ℝ)⟫_ℝ =
            fderiv ℝ (φ : ℝ → ℝ) x 1 := InnerProductSpace.toDual_symm_apply
        rw [RCLike.inner_apply, conj_trivial, one_mul] at h1
        have h2 : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = fderiv ℝ (φ : ℝ → ℝ) x 1 :=
          (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        exact h2.trans h1.symm
      rw [hderiv, hx, hld, smul_eq_mul, mul_comm]
    have hrhs : ∫ x : ℝ, (φ : ℝ → ℝ) x • (f : ℝ → ℝ) x =
        ∫ x in (omegaPi : Set ℝ), f x * h10ValL v x := by
      rw [← TauCeti.setIntegral_smul_eq_integral_smul]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := omegaPi)
        (2 : ℝ≥0∞) φ] with x hx
      have hval : h10ValL v x = TauCeti.testFunctionLp (mu := volume) (2 : ℝ≥0∞) φ x := by
        rw [h10ValL_apply, h1ValL_apply]
        exact congrArg (fun g : L2Pi ↦ g x) (TauCeti.W1p.value_ofTestFunctionₗ φ)
      rw [hval, hx, smul_eq_mul, mul_comm]
    rw [hlhs, hrhs, hv_eq]
  have hd₁ :
      TauCeti.HasWeakLineDerivOn volume omegaPi (h1ValL u : ℝ → ℝ) (h1DerivL u : ℝ → ℝ) 1 := by
    have h0 := (TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
    rw [h1ValL_apply, h1DerivL_apply]
    refine h0.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
    simp
  obtain ⟨w, hw0, _, hw2⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn
    (Lp.memLp (h1ValL u)) (Lp.memLp (h1DerivL u)) (Lp.memLp f) hd₁ hd₂
  refine ⟨w, ?_, ?_⟩
  · apply TauCeti.W1p.ext_value
    apply Lp.ext
    rw [← h1ValL_apply, h1ValL_h2LowerL w]
    rw [h1ValL_apply] at hw0
    exact hw0
  · apply Lp.ext
    exact (h2Deriv2L_ae w).trans hw2

private lemma memLp_continuousOn_Icc_pi {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 Real.pi)) :
    MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

private lemma exists_sinMode_H2Pi (n : ℕ) :
    ∃ w : H2Pi,
      (h1ValL (h2LowerL w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (fun x ↦ Real.sin ((n : ℝ) * x)) ∧
      (h1DerivL (h2LowerL w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (fun x ↦ (n : ℝ) * Real.cos ((n : ℝ) * x)) ∧
      (h2Deriv2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (fun x ↦ -((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x)) := by
  let f : ℝ → ℝ := fun x ↦ Real.sin ((n : ℝ) * x)
  have hf : ContDiff ℝ 2 f := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hderiv : deriv f = fun x ↦ (n : ℝ) * Real.cos ((n : ℝ) * x) := by
    ext x
    dsimp only [f]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * t))
        (Real.cos ((n : ℝ) * x) * ((n : ℝ) * 1)) x :=
      (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (n : ℝ))
    rw [hd.deriv]
    ring
  have hderiv2 : iteratedDeriv 2 f = fun x ↦ -((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x) := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    have hd : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.cos ((n : ℝ) * t))
        ((n : ℝ) * (-Real.sin ((n : ℝ) * x) * ((n : ℝ) * 1))) x :=
      ((Real.hasDerivAt_cos ((n : ℝ) * x)).comp x
        ((hasDerivAt_id x).const_mul (n : ℝ))).const_mul (n : ℝ)
    rw [hd.deriv]
    ring
  have h0 : MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) :=
    memLp_continuousOn_Icc_pi hf.continuous.continuousOn
  have h1 : MemLp (deriv f) 2 (volume.restrict (Ioo 0 Real.pi)) := by
    rw [hderiv]
    exact memLp_continuousOn_Icc_pi
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have h2 : MemLp (iteratedDeriv 2 f) 2 (volume.restrict (Ioo 0 Real.pi)) := by
    rw [hderiv2]
    exact memLp_continuousOn_Icc_pi
      (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
  obtain ⟨w, hw0, hw1, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hf.contDiffOn h0 h1 h2
  rw [hderiv] at hw1
  rw [hderiv2] at hw2
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [h1ValL_h2LowerL w]
    exact hw0
  · rw [h1DerivL_h2LowerL w]
    exact hw1
  · exact (h2Deriv2L_ae w).trans hw2

/-- Explicit Dirichlet eigenmode `x ↦ sin(n x)` in `H²(0, π) ∩ H¹₀(0, π)` (`n : ℕ`). -/
def sinMode (n : ℕ) : H2DirichletPi :=
  let w : H2Pi := (exists_sinMode_H2Pi n).choose
  ⟨w, by
    change h2LowerL w ∈ TauCeti.w1p0Submodule volume omegaPi 2
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2)
      ENNReal.coe_ne_top Real.pi_pos]
    let g : C(Icc 0 Real.pi, ℝ) :=
      ⟨fun t ↦ Real.sin ((n : ℝ) * t.1),
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp continuous_subtype_val⟩
    have hrep : TauCeti.W1p.intervalRepresentativeL (p := 2) Real.pi_pos (h2LowerL w) = g := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff Real.pi_pos _ g).2
      have hval := (exists_sinMode_H2Pi n).choose_spec.1
      rw [h1ValL_apply] at hval
      filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hmem
      simpa only [g, ContinuousMap.coe_mk,
        projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hmem)] using hx
    rw [TauCeti.W1p.intervalTraceL_apply, hrep]
    ext <;> simp [g, Real.sin_nat_mul_pi]⟩

theorem sinMode_val_ae (n : ℕ) :
    (h1ValL (h2LowerL (sinMode n : H2Pi)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ Real.sin ((n : ℝ) * x) :=
  (exists_sinMode_H2Pi n).choose_spec.1

theorem sinMode_deriv_ae (n : ℕ) :
    (h1DerivL (h2LowerL (sinMode n : H2Pi)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ (n : ℝ) * Real.cos ((n : ℝ) * x) :=
  (exists_sinMode_H2Pi n).choose_spec.2.1

theorem sinMode_deriv2_ae (n : ℕ) :
    (h2Deriv2L (sinMode n : H2Pi) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ -((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x) :=
  (exists_sinMode_H2Pi n).choose_spec.2.2

/-- Integral `∫₀^π sin(x) dx = 2`. -/
theorem integral_sin_pi : ∫ x in (0 : ℝ)..Real.pi, Real.sin x = 2 := by
  rw [integral_sin]
  norm_num

private lemma exists_cosMode_H2Pi (n : ℕ) :
    ∃ w : H2Pi,
      (h1ValL (h2LowerL w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (fun x ↦ Real.cos ((n : ℝ) * x)) ∧
      (h1DerivL (h2LowerL w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (fun x ↦ -(n : ℝ) * Real.sin ((n : ℝ) * x)) ∧
      (h2Deriv2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (fun x ↦ -((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x)) := by
  let f : ℝ → ℝ := fun x ↦ Real.cos ((n : ℝ) * x)
  have hf : ContDiff ℝ 2 f := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hderiv : deriv f = fun x ↦ -(n : ℝ) * Real.sin ((n : ℝ) * x) := by
    ext x
    dsimp only [f]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.cos ((n : ℝ) * t))
        (-Real.sin ((n : ℝ) * x) * ((n : ℝ) * 1)) x :=
      (Real.hasDerivAt_cos ((n : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (n : ℝ))
    rw [hd.deriv]
    ring
  have hderiv2 : iteratedDeriv 2 f = fun x ↦ -((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x) := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    have hd : HasDerivAt (fun t : ℝ ↦ -(n : ℝ) * Real.sin ((n : ℝ) * t))
        (-(n : ℝ) * (Real.cos ((n : ℝ) * x) * ((n : ℝ) * 1))) x :=
      ((Real.hasDerivAt_sin ((n : ℝ) * x)).comp x
        ((hasDerivAt_id x).const_mul (n : ℝ))).const_mul (-(n : ℝ))
    rw [hd.deriv]
    ring
  have h0 : MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) :=
    memLp_continuousOn_Icc_pi hf.continuous.continuousOn
  have h1 : MemLp (deriv f) 2 (volume.restrict (Ioo 0 Real.pi)) := by
    rw [hderiv]
    exact memLp_continuousOn_Icc_pi
      (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
  have h2 : MemLp (iteratedDeriv 2 f) 2 (volume.restrict (Ioo 0 Real.pi)) := by
    rw [hderiv2]
    exact memLp_continuousOn_Icc_pi
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  obtain ⟨w, hw0, hw1, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hf.contDiffOn h0 h1 h2
  rw [hderiv] at hw1
  rw [hderiv2] at hw2
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [h1ValL_h2LowerL w]
    exact hw0
  · rw [h1DerivL_h2LowerL w]
    exact hw1
  · exact (h2Deriv2L_ae w).trans hw2

/-- Explicit zero-mean Neumann eigenmode `x ↦ cos(n x)` in `H²_*(0, π)` for `n ≥ 1`. -/
def cosMode (n : ℕ) (hn : 1 ≤ n) : H2StarPi :=
  let w : H2Pi := (exists_cosMode_H2Pi n).choose
  ⟨w, Submodule.mem_inf.mpr ⟨by
    change h2LowerL w ∈ h1StarSubmodule
    rw [mem_h1StarSubmodule_iff, intervalIntegral_pi_eq_setIntegral]
    change ∫ x in Ioo 0 Real.pi, h1ValL (h2LowerL (exists_cosMode_H2Pi n).choose) x = 0
    rw [MeasureTheory.integral_congr_ae (exists_cosMode_H2Pi n).choose_spec.1,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprim : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * x)) x := by
      intro x _
      have hd : HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * t) / (n : ℝ))
          (Real.cos ((n : ℝ) * x) * ((n : ℝ) * 1) / (n : ℝ)) x :=
        ((Real.hasDerivAt_sin ((n : ℝ) * x)).comp x
          ((hasDerivAt_id x).const_mul (n : ℝ))).div_const (n : ℝ)
      convert hd using 1
      field_simp
    have hcont : IntervalIntegrable (fun x : ℝ ↦ Real.cos ((n : ℝ) * x)) volume 0 Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
    rw [integral_eq_sub_of_hasDerivAt hprim hcont]
    simp [Real.sin_nat_mul_pi], by
    change neumannTraceL w = 0
    rw [neumannTraceL, ContinuousLinearMap.comp_apply]
    let g : C(Icc 0 Real.pi, ℝ) :=
      ⟨fun t ↦ -(n : ℝ) * Real.sin ((n : ℝ) * t.1),
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).comp continuous_subtype_val⟩
    have hrep : TauCeti.W1p.intervalRepresentativeL (p := 2) Real.pi_pos (h2Deriv1W1pL w) = g := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff Real.pi_pos _ g).2
      have hval := h1ValL_h2Deriv1W1pL w
      rw [h1ValL_apply, h1DerivL_apply] at hval
      have hder := (exists_cosMode_H2Pi n).choose_spec.2.1
      rw [h1DerivL_apply] at hder
      rw [hval]
      filter_upwards [hder, ae_restrict_mem measurableSet_Ioo] with x hx2 hmem
      change (TauCeti.W1p.gradient (h2LowerL (exists_cosMode_H2Pi n).choose)) x =
        g (projIcc 0 Real.pi Real.pi_pos.le x)
      rw [hx2]
      simp only [g, ContinuousMap.coe_mk,
        projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hmem)]
    rw [TauCeti.W1p.intervalTraceL_apply, hrep]
    ext <;> simp [g, Real.sin_nat_mul_pi]⟩⟩

theorem cosMode_val_ae (n : ℕ) (hn : 1 ≤ n) :
    (h1ValL (h2LowerL (cosMode n hn : H2Pi)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ Real.cos ((n : ℝ) * x) :=
  (exists_cosMode_H2Pi n).choose_spec.1

theorem cosMode_deriv_ae (n : ℕ) (hn : 1 ≤ n) :
    (h1DerivL (h2LowerL (cosMode n hn : H2Pi)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ -(n : ℝ) * Real.sin ((n : ℝ) * x) :=
  (exists_cosMode_H2Pi n).choose_spec.2.1

theorem cosMode_deriv2_ae (n : ℕ) (hn : 1 ≤ n) :
    (h2Deriv2L (cosMode n hn : H2Pi) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ -((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x) :=
  (exists_cosMode_H2Pi n).choose_spec.2.2

/-- Elliptic regularity and homogeneous Neumann boundary condition extraction on `H¹_*(0, π)`:
if `Φ ∈ H¹_*(0, π)` and `G ∈ L²_*(0, π)` satisfy
`∫₀^π Φ' φ' = - ∫₀^π G φ` for every `φ ∈ H¹_*(0, π)`, then `Φ` lifts to `w ∈ H²_*(0, π)` with
`w'' = G`. -/
theorem mem_h2StarSubmodule_of_weak_neumann (Φ : H1StarPi) (G : L2StarPi)
    (hweak : ∀ φ : H1StarPi,
      ∫ x in (0 : ℝ)..Real.pi, h1DerivL (Φ : H1Pi) x * h1DerivL (φ : H1Pi) x =
        -∫ x in (0 : ℝ)..Real.pi, (G : L2Pi) x * h1ValL (φ : H1Pi) x) :
    ∃ w : H2StarPi, h2LowerL (w : H2Pi) = (Φ : H1Pi) ∧ h2Deriv2L (w : H2Pi) = (G : L2Pi) := by
  have hweak0 : ∀ v : H10Pi,
      ∫ x in (0 : ℝ)..Real.pi, h1DerivL (Φ : H1Pi) x * h10DerivL v x =
        -∫ x in (0 : ℝ)..Real.pi, (G : L2Pi) x * h10ValL v x := by
    intro v
    let φ : H1StarPi := projectMeanZeroH1 (v : H1Pi)
    have h1 := hweak φ
    rw [h1DerivL_projectMeanZeroH1 (v : H1Pi)] at h1
    have hmeanG : ∫ x in (0 : ℝ)..Real.pi, (G : L2Pi) x = 0 := G.2
    have hval_eq : ∫ x in (0 : ℝ)..Real.pi, (G : L2Pi) x * h1ValL (φ : H1Pi) x =
        ∫ x in (0 : ℝ)..Real.pi, (G : L2Pi) x * h10ValL v x := by
      set c : ℝ := (1 / Real.pi) * integralH1PiL (v : H1Pi)
      have hsub : h1ValL (φ : H1Pi) =
          h1ValL (v : H1Pi) - c • Lp.const 2 (volume.restrict (omegaPi : Set ℝ)) (1 : ℝ) := by
        change h1ValL ((v : H1Pi) - c • TauCeti.W1p.const 1) = _
        rw [map_sub, map_smul, h1ValL_apply, h1ValL_apply, TauCeti.W1p.value_const]
      have hae : ∀ᵐ x ∂volume.restrict (omegaPi : Set ℝ),
          (G : L2Pi) x * h1ValL (φ : H1Pi) x = (G : L2Pi) x * h10ValL v x - c * (G : L2Pi) x := by
        rw [hsub]
        filter_upwards [Lp.coeFn_sub (h1ValL (v : H1Pi))
            (c • Lp.const 2 (volume.restrict (omegaPi : Set ℝ)) (1 : ℝ)),
          Lp.coeFn_smul c (Lp.const 2 (volume.restrict (omegaPi : Set ℝ)) (1 : ℝ)),
          Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (omegaPi : Set ℝ)) (1 : ℝ)]
          with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply, hx3, Function.const_apply,
          smul_eq_mul, mul_one, h10ValL_apply]
        ring
      have hint1 : IntegrableOn (fun x ↦ (G : L2Pi) x * h10ValL v x) (omegaPi : Set ℝ) volume := by
        have h := (Lp.memLp (G : L2Pi)).integrable_mul (Lp.memLp (h10ValL v))
        exact h
      have hint2 : IntegrableOn (fun x ↦ c * (G : L2Pi) x) (omegaPi : Set ℝ) volume :=
        ((Lp.memLp (G : L2Pi)).integrable one_le_two).const_mul c
      rw [intervalIntegral_pi_eq_setIntegral, intervalIntegral_pi_eq_setIntegral,
        MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_sub hint1 hint2,
        MeasureTheory.integral_const_mul, ← intervalIntegral_pi_eq_setIntegral (G : L2Pi),
        hmeanG, mul_zero, sub_zero]
    rw [hval_eq] at h1
    simpa only [h10DerivL_apply] using h1
  obtain ⟨w, hw_low, hw_d2⟩ := exists_H2Pi_of_weak_poisson (Φ : H1Pi) (G : L2Pi) hweak0
  have htr_zero : ∀ φ : H1StarPi,
      (neumannTraceL w).2 * (TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos (φ : H1Pi)).2 -
        (neumannTraceL w).1 *
          (TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos (φ : H1Pi)).1 = 0 := by
    intro φ
    have hibp := integral_H1_mul_deriv_eq_trace_sub (h2Deriv1W1pL w) (φ : H1Pi)
    rw [h1ValL_h2Deriv1W1pL w, hw_low] at hibp
    have hd2_eq : ∫ x in (0 : ℝ)..Real.pi, h1DerivL (h2Deriv1W1pL w) x * h1ValL (φ : H1Pi) x =
        ∫ x in (0 : ℝ)..Real.pi, (G : L2Pi) x * h1ValL (φ : H1Pi) x := by
      rw [← h2Deriv2L_apply, hw_d2]
    rw [hd2_eq, hweak φ] at hibp
    change -∫ x in (0 : ℝ)..Real.pi, (G : L2Pi) x * h1ValL (φ : H1Pi) x =
      (neumannTraceL w).2 * (TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos (φ : H1Pi)).2 -
        (neumannTraceL w).1 * (TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos (φ : H1Pi)).1 -
        ∫ x in (0 : ℝ)..Real.pi, (G : L2Pi) x * h1ValL (φ : H1Pi) x at hibp
    linarith only [hibp]
  have heq12 : (neumannTraceL w).1 = (neumannTraceL w).2 := by
    let u₁ : H1Pi := h2LowerL (sinMode 1 : H2Pi)
    let φ₁ : H1StarPi := projectMeanZeroH1 u₁
    have htr_u₁ : TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos u₁ = (0, 0) :=
      TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule Real.pi_pos (sinMode 1).2
    have htr_φ₁ : TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos (φ₁ : H1Pi) =
        (-((1 / Real.pi) * integralH1PiL u₁), -((1 / Real.pi) * integralH1PiL u₁)) := by
      change TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos
        (u₁ - ((1 / Real.pi) * integralH1PiL u₁) • TauCeti.W1p.const 1) = _
      rw [map_sub, map_smul, htr_u₁, intervalTraceL_w1p_const]
      ext <;> simp
    have htest1 := htr_zero φ₁
    rw [htr_φ₁] at htest1
    have hint_u₁ : integralH1PiL u₁ = 2 := by
      rw [integralH1PiL_apply, intervalIntegral_pi_eq_setIntegral]
      change ∫ x in (Ioo 0 Real.pi), h1ValL (h2LowerL (sinMode 1 : H2Pi)) x = 2
      rw [MeasureTheory.integral_congr_ae (sinMode_val_ae 1)]
      have hint_set : ∫ x in (Ioo 0 Real.pi), Real.sin ((1 : ℕ) * x) =
          ∫ x in (0 : ℝ)..Real.pi, Real.sin x := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
        simp
      rw [hint_set, integral_sin_pi]
    rw [hint_u₁] at htest1
    have hc_ne : (1 / Real.pi) * (2 : ℝ) ≠ 0 := by positivity [Real.pi_pos]
    have hdiff : ((1 / Real.pi) * 2) * ((neumannTraceL w).1 - (neumannTraceL w).2) = 0 := by
      linarith only [htest1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc_ne)
  have htr_both : neumannTraceL w = (0, 0) := by
    let w₂ : H1Pi := TauCeti.W1p.intervalLiftL (p := 2) 0 Real.pi (-1, 1)
    let φ₂ : H1StarPi := projectMeanZeroH1 w₂
    have htr_w₂ : TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos w₂ = (-1, 1) :=
      TauCeti.W1p.intervalTraceL_intervalLiftL Real.pi_pos (-1, 1)
    set c₂ : ℝ := (1 / Real.pi) * integralH1PiL w₂
    have htr_φ₂ : TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos (φ₂ : H1Pi) =
        (-1 - c₂, 1 - c₂) := by
      change TauCeti.W1p.intervalTraceL (p := 2) Real.pi_pos
        (w₂ - c₂ • TauCeti.W1p.const 1) = _
      rw [map_sub, map_smul, htr_w₂, intervalTraceL_w1p_const]
      ext <;> simp [sub_eq_add_neg]
    have htest2 := htr_zero φ₂
    rw [htr_φ₂, ← heq12] at htest2
    have h1_zero : (neumannTraceL w).1 = 0 := by linarith only [htest2]
    exact Prod.ext h1_zero (heq12.symm.trans h1_zero)
  refine ⟨⟨w, Submodule.mem_inf.mpr ⟨?_, htr_both⟩⟩, hw_low, hw_d2⟩
  change h2LowerL w ∈ h1StarSubmodule
  rw [hw_low]
  exact Φ.2

/-- The $4 \times 4$ coefficient matrix `M` governing the spatial averages
`X(t) = (∫₀^π φ, ∫₀^π φ_t, ∫₀^π ψ, ∫₀^π ψ_t)ᵀ` (`\label{X1}`, lines 400–410). -/
def meanOdeMatrix (p : DoublePorousParams) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 1, 0, 0],
      ![-p.alpha1 / p.kappa1, -p.tau1 / p.kappa1, -p.alpha3 / p.kappa1, -p.tau2 / p.kappa1],
      ![0, 0, 0, 1],
      ![-p.alpha3 / p.kappa2, -p.tau3 / p.kappa2, -p.alpha2 / p.kappa2, -p.tau4 / p.kappa2] ]

/-- Matrix-exponential solution `X(t) = exp(t M) X₀` of the $4 \times 4$ spatial-average ODE
(`X_t = M X`, `X(0) = X₀`, lines 419–428). -/
def meanOdeEvolution (p : DoublePorousParams) (X₀ : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  (NormedSpace.exp (t • meanOdeMatrix p)).mulVec X₀

@[simp]
theorem meanOdeEvolution_zero (p : DoublePorousParams) (X₀ : Fin 4 → ℝ) :
    meanOdeEvolution p X₀ 0 = X₀ := by
  simp [meanOdeEvolution]

/-- Zero-mean initial data (`X₀ = 0`) yield identically zero spatial averages `X(t) = 0` for all
`t ∈ ℝ`, justifying the reduction to `H¹_*(0, π)` and `L²_*(0, π)` (lines 439–446). -/
theorem meanOdeEvolution_of_initial_zero (p : DoublePorousParams) (t : ℝ) :
    meanOdeEvolution p 0 t = 0 := by
  simp [meanOdeEvolution]

/-- `meanOdeEvolution p X₀` solves `X'(t) = M X(t)` for every `t ∈ ℝ`. -/
theorem hasDerivAt_meanOdeEvolution (p : DoublePorousParams) (X₀ : Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt (meanOdeEvolution p X₀) ((meanOdeMatrix p).mulVec (meanOdeEvolution p X₀ t)) t := by
  have hexp := _root_.hasDerivAt_exp_smul_const' (meanOdeMatrix p) t
  let evalX₀ : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun A ↦ A.mulVec X₀
      map_add' := fun A B ↦ Matrix.add_mulVec A B X₀
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A X₀ }
  have hlin : evalX₀ (meanOdeMatrix p * NormedSpace.exp (t • meanOdeMatrix p)) =
      (meanOdeMatrix p).mulVec (meanOdeEvolution p X₀ t) := by
    simp [evalX₀, meanOdeEvolution, Matrix.mulVec_mulVec]
  rw [← hlin]
  exact evalX₀.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hexp

end Papers.arxiv_2307_12690

end
