module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemdar Hasanov, Onur Baysal, Alexandre
   Kawano, "Reconstruction of shear force in Atomic Force Microscopy from measured displacement
   of the cone-shaped cantilever tip", arXiv:2306.03037 (v1), https://arxiv.org/abs/2306.03037.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Damped Euler-Bernoulli Cantilever Beam Model for AFM Shear Force Reconstruction

Formalizes the mathematical model of cone-shaped cantilever tip-sample processing in Atomic
Force Microscopy (AFM) governed by the damped Euler-Bernoulli beam initial-boundary value
problem with viscous and Kelvin-Voigt damping and two coupled Neumann inputs, together with
the canonical Sobolev function spaces, physical stability constants, auxiliary trace
inequalities, and weak solution framework.

## Main declarations

* `Papers.arxiv_2306_03037.CantileverBeam`: physical and geometric parameters of the damped
  Euler-Bernoulli cantilever beam satisfying the basic boundedness and ellipticity conditions.
* `Papers.arxiv_2306_03037.H1Time`, `Papers.arxiv_2306_03037.H1ZeroTime`,
  `Papers.arxiv_2306_03037.admissibleForces`: temporal Sobolev space $H^1(0, T)$,
  causal subspace $\{g \in H^1(0, T) : g(0) = 0\}$, and admissible shear force ball
  $\mathcal{G}$.
* `Papers.arxiv_2306_03037.H2Space`, `Papers.arxiv_2306_03037.V2Beam`: spatial Sobolev
  space $H^2(0, \ell)$ and clamped-free energy space $\mathcal{V}^2(0, \ell)$.
* `Papers.arxiv_2306_03037.CantileverBeam.tipMomentCoeff`,
  `Papers.arxiv_2306_03037.CantileverBeam.constC0Sq`,
  `Papers.arxiv_2306_03037.CantileverBeam.constC1Sq`,
  `Papers.arxiv_2306_03037.CantileverBeam.constC2Sq`,
  `Papers.arxiv_2306_03037.CantileverBeam.constC3Sq`,
  `Papers.arxiv_2306_03037.CantileverBeam.lipschitzConstL0`: explicit constants governing
  the a priori estimates, trace inequalities, and Lipschitz modulus.
* `Papers.arxiv_2306_03037.V2Beam.tipDisp_sq_le`,
  `Papers.arxiv_2306_03037.V2Beam.tipSlope_sq_le`,
  `Papers.arxiv_2306_03037.H1ZeroTime.eval_sq_le`: auxiliary one-dimensional Sobolev
  trace inequalities.

## Source correspondence

* `AH-OB-AK-AFM2023.tex` (`arXiv:2306.03037v1`):
  * Equations `\label{1-3}`–`\label{1-4}` (Section 2): `CantileverBeam`, `H1ZeroTime`,
    `admissibleForces`.
  * Equation `\label{12}` (Section 3): `CantileverBeam.tipMomentCoeff`, `constC0Sq`,
    `constCeSq`, `constC1Sq`, `constC2Sq`, `constC3Sq`, `lipschitzConstL0`.
  * Equation `\label{13}` (Section 3): `V2Beam.tipDisp_sq_le`, `V2Beam.tipSlope_sq_le`,
    `H1ZeroTime.eval_sq_le`.

## Formalization Notes

* Line 197 defines $\mathcal{V}^2(0, \ell) := \{v \in H^2(0, \ell) : v(0) = v(\ell) = 0\}$, a
  typographical slip for the clamped-free boundary conditions $v(0) = v'(0) = 0$ used in
  `\label{1-1}` (line 139) and `\label{13}` (line 245); `V2Beam` uses $v(0) = v'(0) = 0$.
* Line 134 writes $M(t) := -2h\cos\theta\,g(t)/\pi$ in prose, whereas the abstract, and
  `\label{28}` use
  $M(t) = (2h\cos\theta/\pi)\,g(t)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_03037

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Real Topology

/-! ### 1. Canonical Function Spaces on `(0, ℓ)` and `(0, T)` -/

section FunctionSpaces

/-- Canonical `L²(0, T)` Hilbert space on the observation interval `(0, T)`. -/
abbrev L2Time (T : ℝ) : Type :=
  MeasureTheory.Lp ℝ 2 (volume.restrict (Ioo 0 T))

/-- Canonical `L²(0, ℓ)` Hilbert space on the beam interval `(0, ℓ)`. -/
abbrev L2Space (ℓ : ℝ) : Type :=
  MeasureTheory.Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))

/-- Canonical first-order Hilbert Sobolev space `H¹(0, T) = W^{1,2}(0, T)`. -/
abbrev H1Time (T : ℝ) : Type :=
  TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2

/-- Canonical second-order Hilbert Sobolev space `H²(0, ℓ) = W^{2,2}(0, ℓ)`. -/
abbrev H2Space (ℓ : ℝ) : Type :=
  TauCeti.Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2

/-- Continuous linear point-evaluation functional `u ↦ u(x)` on `H¹(a, b)`. -/
def intervalEvalL {a b : ℝ} (hab : a < b) (x : Icc a b) :
    TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  let rep : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] C(Icc a b, ℝ) :=
    TauCeti.W1p.intervalRepresentativeL hab
  (ContinuousMap.evalCLM ℝ x).comp rep

theorem intervalEvalL_apply {a b : ℝ} (hab : a < b) (x : Icc a b)
    (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    intervalEvalL hab x u = TauCeti.W1p.intervalRepresentativeL (p := 2) hab u x := rfl

/-- The closed subspace `H¹_{{0}}(0, T) = {g ∈ H¹(0, T) : g(0) = 0}` of causal shear forces. -/
def h1ZeroTimeSubmodule {T : ℝ} (hT : 0 < T) : ClosedSubmodule ℝ (H1Time T) :=
  (⊥ : ClosedSubmodule ℝ ℝ).comap (intervalEvalL hT ⟨0, left_mem_Icc.2 hT.le⟩)

/-- Carrier type for the Hilbert subspace `{g ∈ H¹(0, T) : g(0) = 0}`. -/
abbrev H1ZeroTime (T : ℝ) (hT : 0 < T) : Type :=
  (h1ZeroTimeSubmodule hT).toSubmodule

/-- Continuous representative of `g ∈ H¹_{{0}}(0, T)` evaluated at `t ∈ [0, T]`. -/
def H1ZeroTime.eval {T : ℝ} {hT : 0 < T} (g : H1ZeroTime T hT) (t : Icc 0 T) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL hT (g : H1Time T) t

theorem H1ZeroTime.eval_def {T : ℝ} {hT : 0 < T} (g : H1ZeroTime T hT) (t : Icc 0 T) :
    g.eval t = TauCeti.W1p.intervalRepresentativeL hT (g : H1Time T) t := rfl

@[simp]
theorem H1ZeroTime.eval_zero_fn {T : ℝ} {hT : 0 < T} (t : Icc 0 T) :
    (0 : H1ZeroTime T hT).eval t = 0 := by
  simp [H1ZeroTime.eval]

@[simp]
theorem H1ZeroTime.eval_add {T : ℝ} {hT : 0 < T} (g₁ g₂ : H1ZeroTime T hT) (t : Icc 0 T) :
    (g₁ + g₂).eval t = g₁.eval t + g₂.eval t := by
  simp [H1ZeroTime.eval]

@[simp]
theorem H1ZeroTime.eval_smul {T : ℝ} {hT : 0 < T} (c : ℝ) (g : H1ZeroTime T hT) (t : Icc 0 T) :
    (c • g).eval t = c * g.eval t := by
  simp [H1ZeroTime.eval]

/-- Pointwise evaluation of `H1ZeroTime.eval` at `0` vanishes. -/
@[simp]
theorem H1ZeroTime.eval_zero {T : ℝ} {hT : 0 < T} (g : H1ZeroTime T hT) :
    g.eval ⟨0, left_mem_Icc.2 hT.le⟩ = 0 := by
  have hg : (g : H1Time T) ∈ (h1ZeroTimeSubmodule hT : Set (H1Time T)) := g.2
  unfold h1ZeroTimeSubmodule at hg
  simpa [ClosedSubmodule.mem_comap, ClosedSubmodule.coe_bot, H1ZeroTime.eval, intervalEvalL_apply]
    using hg

/-- Weak derivative `g' ∈ L²(0, T)` of `g ∈ H¹_{{0}}(0, T)`. -/
def H1ZeroTime.deriv {T : ℝ} {hT : 0 < T} (g : H1ZeroTime T hT) : L2Time T :=
  TauCeti.W1p.gradient (g : H1Time T)

theorem H1ZeroTime.deriv_def {T : ℝ} {hT : 0 < T} (g : H1ZeroTime T hT) :
    g.deriv = TauCeti.W1p.gradient (g : H1Time T) := rfl

/-- Continuous linear map sending `g ∈ H¹_{{0}}(0, T)` to its weak derivative `g' ∈ L²(0, T)`. -/
def H1ZeroTime.derivL {T : ℝ} (hT : 0 < T) : H1ZeroTime T hT →L[ℝ] L2Time T :=
  (TauCeti.W1p.gradientL).comp (h1ZeroTimeSubmodule hT).toSubmodule.subtypeL

/-- Continuous linear embedding `H¹_{{0}}(0, T) →L[ℝ] L²(0, T)`. -/
def H1ZeroTime.toL2L {T : ℝ} (hT : 0 < T) : H1ZeroTime T hT →L[ℝ] L2Time T :=
  (TauCeti.W1p.valueL).comp (h1ZeroTimeSubmodule hT).toSubmodule.subtypeL

/-- The set of admissible shear forces
`𝒢 = {g ∈ H¹(0, T) : g(0) = 0 ∧ ‖g‖_{H¹(0, T)} ≤ C_g}`. -/
def admissibleForces (T : ℝ) (hT : 0 < T) (C_g : ℝ) : Set (H1ZeroTime T hT) :=
  Metric.closedBall 0 C_g

/-- Membership characterization for `admissibleForces`. -/
@[simp]
theorem mem_admissibleForces_iff {T : ℝ} {hT : 0 < T} {C_g : ℝ} {g : H1ZeroTime T hT} :
    g ∈ admissibleForces T hT C_g ↔ ‖g‖ ≤ C_g := by
  simp [admissibleForces, dist_zero_right]

/-- Zero belongs to `admissibleForces` whenever `0 ≤ C_g`. -/
theorem zero_mem_admissibleForces {T : ℝ} {hT : 0 < T} {C_g : ℝ} (hC : 0 ≤ C_g) :
    (0 : H1ZeroTime T hT) ∈ admissibleForces T hT C_g := by
  simp [hC]

/-- The clamped-free beam energy space `𝒱²(0, ℓ) = {v ∈ H²(0, ℓ) : v(0) = 0 ∧ v'(0) = 0}`. -/
def v2BeamSubmodule {ℓ : ℝ} (hℓ : 0 < ℓ) : ClosedSubmodule ℝ (H2Space ℓ) :=
  ((⊥ : ClosedSubmodule ℝ ℝ).comap
      ((intervalEvalL hℓ ⟨0, left_mem_Icc.2 hℓ.le⟩).comp (TauCeti.Wkp.firstOrderL 1))) ⊓
    ((⊥ : ClosedSubmodule ℝ ℝ).comap
      ((intervalEvalL hℓ ⟨0, left_mem_Icc.2 hℓ.le⟩).comp (TauCeti.Wkp.derivW1pL 0 ℓ 2)))

/-- Carrier type for the clamped-free beam space `𝒱²(0, ℓ)`. -/
abbrev V2Beam (ℓ : ℝ) (hℓ : 0 < ℓ) : Type :=
  (v2BeamSubmodule hℓ).toSubmodule

/-- Continuous spatial deflection `v(x)` for `v ∈ 𝒱²(0, ℓ)` and `x ∈ [0, ℓ]`. -/
def V2Beam.eval {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) (x : Icc 0 ℓ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL hℓ (TauCeti.Wkp.firstOrderL 1 (v : H2Space ℓ)) x

theorem V2Beam.eval_def {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) (x : Icc 0 ℓ) :
    v.eval x =
      TauCeti.W1p.intervalRepresentativeL hℓ (TauCeti.Wkp.firstOrderL 1 (v : H2Space ℓ)) x := rfl

@[simp]
theorem V2Beam.eval_zero_fn {ℓ : ℝ} {hℓ : 0 < ℓ} (x : Icc 0 ℓ) :
    (0 : V2Beam ℓ hℓ).eval x = 0 := by
  simp [V2Beam.eval]

theorem V2Beam.eval_smul {ℓ : ℝ} {hℓ : 0 < ℓ} (c : ℝ) (v : V2Beam ℓ hℓ) (x : Icc 0 ℓ) :
    (c • v).eval x = c * v.eval x := by
  simp [V2Beam.eval]

/-- Continuous spatial slope `v'(x)` for `v ∈ 𝒱²(0, ℓ)` and `x ∈ [0, ℓ]`. -/
def V2Beam.slope {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) (x : Icc 0 ℓ) : ℝ :=
  TauCeti.Wkp.derivIntervalRepresentativeL hℓ (v : H2Space ℓ) x

theorem V2Beam.slope_def {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) (x : Icc 0 ℓ) :
    v.slope x = TauCeti.Wkp.derivIntervalRepresentativeL hℓ (v : H2Space ℓ) x := rfl

/-- Weak second spatial derivative `v'' ∈ L²(0, ℓ)` for `v ∈ 𝒱²(0, ℓ)`. -/
def V2Beam.curvature {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) : L2Space ℓ :=
  TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 ℓ 2 (v : H2Space ℓ))

theorem V2Beam.curvature_def {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) :
    v.curvature = TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 ℓ 2 (v : H2Space ℓ)) := rfl

/-- Tip deflection `v(ℓ)` at the free cantilever end `x = ℓ`. -/
def V2Beam.tipDisp {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) : ℝ :=
  v.eval ⟨ℓ, right_mem_Icc.2 hℓ.le⟩

theorem V2Beam.tipDisp_def {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) :
    v.tipDisp = v.eval ⟨ℓ, right_mem_Icc.2 hℓ.le⟩ := rfl

/-- Tip slope `v'(ℓ)` at the free cantilever end `x = ℓ`. -/
def V2Beam.tipSlope {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) : ℝ :=
  v.slope ⟨ℓ, right_mem_Icc.2 hℓ.le⟩

theorem V2Beam.tipSlope_def {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) :
    v.tipSlope = v.slope ⟨ℓ, right_mem_Icc.2 hℓ.le⟩ := rfl

@[simp]
theorem V2Beam.eval_zero {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) :
    v.eval ⟨0, left_mem_Icc.2 hℓ.le⟩ = 0 := by
  have hv : (v : H2Space ℓ) ∈ (v2BeamSubmodule hℓ).toSubmodule := v.2
  exact (Submodule.mem_bot ℝ).1 hv.1

@[simp]
theorem V2Beam.slope_zero {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) :
    v.slope ⟨0, left_mem_Icc.2 hℓ.le⟩ = 0 := by
  have hv : (v : H2Space ℓ) ∈ (v2BeamSubmodule hℓ).toSubmodule := v.2
  rw [V2Beam.slope, TauCeti.Wkp.derivIntervalRepresentativeL_def]
  exact (Submodule.mem_bot ℝ).1 hv.2

@[simp]
theorem V2Beam.tipDisp_zero {ℓ : ℝ} {hℓ : 0 < ℓ} :
    (0 : V2Beam ℓ hℓ).tipDisp = 0 := by
  simp [V2Beam.tipDisp, V2Beam.eval]

theorem V2Beam.tipDisp_add {ℓ : ℝ} {hℓ : 0 < ℓ} (u v : V2Beam ℓ hℓ) :
    (u + v).tipDisp = u.tipDisp + v.tipDisp := by
  simp [V2Beam.tipDisp, V2Beam.eval]

theorem V2Beam.tipDisp_smul {ℓ : ℝ} {hℓ : 0 < ℓ} (c : ℝ) (v : V2Beam ℓ hℓ) :
    (c • v).tipDisp = c * v.tipDisp := by
  simp [V2Beam.tipDisp, V2Beam.eval]

@[simp]
theorem V2Beam.tipSlope_zero {ℓ : ℝ} {hℓ : 0 < ℓ} :
    (0 : V2Beam ℓ hℓ).tipSlope = 0 := by
  simp [V2Beam.tipSlope, V2Beam.slope]

theorem V2Beam.tipSlope_add {ℓ : ℝ} {hℓ : 0 < ℓ} (u v : V2Beam ℓ hℓ) :
    (u + v).tipSlope = u.tipSlope + v.tipSlope := by
  simp [V2Beam.tipSlope, V2Beam.slope]

theorem V2Beam.tipSlope_smul {ℓ : ℝ} {hℓ : 0 < ℓ} (c : ℝ) (v : V2Beam ℓ hℓ) :
    (c • v).tipSlope = c * v.tipSlope := by
  simp [V2Beam.tipSlope, V2Beam.slope]

end FunctionSpaces

/-! ### 2. Auxiliary One-Dimensional Sobolev Inequalities -/

section AuxiliaryInequalities

private lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  set Iff := ∫ x in a..b, f x ^ 2
  set Igg := ∫ x in a..b, g x ^ 2
  set Ifg := ∫ x in a..b, f x * g x
  have hff_nn : 0 ≤ Iff := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hgg_nn : 0 ≤ Igg := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ c d : ℝ,
      0 ≤ c ^ 2 * Iff + 2 * c * d * Ifg + d ^ 2 * Igg := by
    intro c d
    have h1 : IntervalIntegrable (fun x ↦ c ^ 2 * f x ^ 2) volume a b := hf2.const_mul _
    have h2 : IntervalIntegrable (fun x ↦ 2 * c * d * (f x * g x)) volume a b := hfg.const_mul _
    have h3 : IntervalIntegrable (fun x ↦ d ^ 2 * g x ^ 2) volume a b := hg2.const_mul _
    have hexp : ∫ x in a..b, (c * f x + d * g x) ^ 2 =
        c ^ 2 * Iff + 2 * c * d * Ifg + d ^ 2 * Igg := by
      have hfn : (fun x ↦ (c * f x + d * g x) ^ 2) =
          fun x ↦ (c ^ 2 * f x ^ 2 + 2 * c * d * (f x * g x)) + d ^ 2 * g x ^ 2 := by
        ext x
        ring
      rw [hfn, intervalIntegral.integral_add (h1.add h2) h3,
        intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [← hexp]
    exact intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hgg_nn with hgg0 | hgg_pos
  · have h0 := hquad (-Ifg) (Iff + 1)
    rw [← hgg0] at h0
    nlinarith [sq_nonneg Ifg]
  · have h0 := hquad Igg (-Ifg)
    have hfac : Igg ^ 2 * Iff + 2 * Igg * (-Ifg) * Ifg + (-Ifg) ^ 2 * Igg =
        Igg * (Iff * Igg - Ifg ^ 2) := by ring
    rw [hfac] at h0
    have hsub : 0 ≤ Iff * Igg - Ifg ^ 2 := nonneg_of_mul_nonneg_right h0 hgg_pos
    linarith

private lemma integrableOn_lp_sq {a b : ℝ}
    (f : MeasureTheory.Lp ℝ 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun x ↦ f x ^ 2) (Ioo a b) volume := by
  have h : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict (Ioo a b)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f)
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h

/-- Integral representation `v'(x) = ∫_0^x v''(s) ds` for `v ∈ 𝒱²(0, ℓ)` and `x ∈ [0, ℓ]`. -/
theorem V2Beam.slope_eq_integral_curvature {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ)
    (x : Icc 0 ℓ) :
    v.slope x = ∫ s in (0 : ℝ)..x.1, v.curvature s := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2) hℓ
    (TauCeti.Wkp.derivW1pL 0 ℓ 2 (v : H2Space ℓ)) ⟨0, left_mem_Icc.2 hℓ.le⟩ x
  rw [← TauCeti.Wkp.derivIntervalRepresentativeL_def] at hftc
  have h0 : v.slope ⟨0, left_mem_Icc.2 hℓ.le⟩ = 0 := v.slope_zero
  change ∫ s in (0 : ℝ)..x.1, v.curvature s = v.slope x - v.slope ⟨0, left_mem_Icc.2 hℓ.le⟩ at hftc
  linarith

/-- Second-order Cauchy-Schwarz inequality (`\label{13}`, second bound):
`(v'(ℓ))² ≤ ℓ * ∫ x in 0..ℓ, (v''(x))²` for `v ∈ 𝒱²(0, ℓ)`. -/
theorem V2Beam.tipSlope_sq_le {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) :
    v.tipSlope ^ 2 ≤ ℓ * ∫ x in (0 : ℝ)..ℓ, v.curvature x ^ 2 := by
  have hrep := v.slope_eq_integral_curvature ⟨ℓ, right_mem_Icc.2 hℓ.le⟩
  dsimp only at hrep
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ) ^ 2) volume 0 ℓ := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ v.curvature s ^ 2) volume 0 ℓ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le).2 (integrableOn_lp_sq v.curvature)
  have hint12 : IntervalIntegrable (fun s : ℝ ↦ (1 : ℝ) * v.curvature s) volume 0 ℓ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le]
    have hm : IntegrableOn (fun s : ℝ ↦ v.curvature s) (Ioo 0 ℓ) volume :=
      (Lp.memLp v.curvature).integrable one_le_two
    simpa only [one_mul] using hm
  have hcs := intervalIntegral_mul_sq_le hℓ.le hint1 hint2 hint12
  simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    at hcs
  change v.slope ⟨ℓ, right_mem_Icc.2 hℓ.le⟩ ^ 2 ≤ _
  rw [hrep]
  exact hcs

/-- Integration-by-parts representation `v(ℓ) = ∫_0^ℓ (ℓ - x) v''(x) dx` for `v ∈ 𝒱²(0, ℓ)`. -/
theorem V2Beam.tipDisp_eq_integral_curvature {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) :
    v.tipDisp = ∫ x in (0 : ℝ)..ℓ, (ℓ - x) * v.curvature x := by
  let u1 : H1Time ℓ := TauCeti.Wkp.firstOrderL 1 (v : H2Space ℓ)
  let w1 : H1Time ℓ := TauCeti.Wkp.derivW1pL 0 ℓ 2 (v : H2Space ℓ)
  have hu0 : TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ u1 ⟨0, left_mem_Icc.2 hℓ.le⟩ = 0 :=
    v.eval_zero
  have huℓ :
      TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ u1 ⟨ℓ, right_mem_Icc.2 hℓ.le⟩ = v.tipDisp :=
    rfl
  have hw0 : TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ w1 ⟨0, left_mem_Icc.2 hℓ.le⟩ = 0 := by
    rw [← TauCeti.Wkp.derivIntervalRepresentativeL_def]
    exact v.slope_zero
  have hwℓ :
      TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ w1 ⟨ℓ, right_mem_Icc.2 hℓ.le⟩ =
        v.tipSlope := by
    rw [← TauCeti.Wkp.derivIntervalRepresentativeL_def]
    rfl
  have hgrad_ae : (TauCeti.W1p.gradient u1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun x ↦ TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ w1 (projIcc 0 ℓ hℓ.le x) := by
    have hu1_eq : u1 = TauCeti.Wkp.lowerOrder 1 (v : H2Space ℓ) := by
      dsimp only [u1]
      rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.firstOrder_zero]
    rw [hu1_eq]
    have h := TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL (p := 2) hℓ
      (v : H2Space ℓ)
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def] at h
    exact h
  have hvℓ_eq : v.tipDisp = ∫ x in Ioo (0 : ℝ) ℓ,
      TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ w1 (projIcc 0 ℓ hℓ.le x) := by
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2) hℓ u1
      ⟨0, left_mem_Icc.2 hℓ.le⟩ ⟨ℓ, right_mem_Icc.2 hℓ.le⟩
    rw [huℓ, hu0, sub_zero, intervalIntegral.integral_of_le hℓ.le] at hftc
    rw [integral_Ioc_eq_integral_Ioo] at hftc
    rw [← hftc]
    exact integral_congr_ae hgrad_ae
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo 0 ℓ, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    ⟨by simp⟩
  let c1 : H1Time ℓ := TauCeti.W1p.const (Omega := ⟨Ioo 0 ℓ, isOpen_Ioo⟩) (p := 2) 1
  let coord : H1Time ℓ := TauCeti.W1p.intervalCoord (a := 0) (b := ℓ) (p := 2)
  let lin : H1Time ℓ := ℓ • c1 - coord
  have hlin_rep : ∀ x : Icc 0 ℓ,
      TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ lin x = ℓ - x.1 := by
    intro x
    simp only [lin, map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) hℓ 1,
      TauCeti.W1p.intervalRepresentativeL_intervalCoord (p := 2) hℓ x]
    simp
  have hlin_grad : (TauCeti.W1p.gradient lin : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun _ ↦ (-1 : ℝ) := by
    have h1 : TauCeti.W1p.gradient (ℓ • c1) = 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradient_const, smul_zero]
    have hgrad_eq : TauCeti.W1p.gradient lin = -(TauCeti.W1p.gradient coord) := by
      dsimp only [lin]
      rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply, h1, zero_sub]
    rw [hgrad_eq]
    filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient coord),
      TauCeti.W1p.gradient_intervalCoord (a := 0) (b := ℓ) (p := 2)] with x hx hcoord
    rw [hx, Pi.neg_apply, hcoord]
  have hibp_lin := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    (p := 2) (q := 2) hℓ lin w1
  simp only [TauCeti.W1p.intervalTraceL_apply, hlin_rep ⟨ℓ, right_mem_Icc.2 hℓ.le⟩,
    hlin_rep ⟨0, left_mem_Icc.2 hℓ.le⟩, hwℓ, hw0, sub_self, zero_mul, sub_zero, mul_zero,
    intervalIntegral.integral_of_le hℓ.le] at hibp_lin
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp_lin
  have hlhs : ∫ x in Ioo (0 : ℝ) ℓ,
      TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ lin (projIcc 0 ℓ hℓ.le x) *
        (TauCeti.W1p.gradient w1 : ℝ → ℝ) x =
      ∫ x in Ioo (0 : ℝ) ℓ, (ℓ - x) * v.curvature x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [hlin_rep (projIcc 0 ℓ hℓ.le x), projIcc_of_mem hℓ.le (Ioo_subset_Icc_self hx)]
    rfl
  have hrhs : ∫ x in Ioo (0 : ℝ) ℓ,
      (TauCeti.W1p.gradient lin : ℝ → ℝ) x *
        TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ w1 (projIcc 0 ℓ hℓ.le x) =
      -∫ x in Ioo (0 : ℝ) ℓ,
        TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ w1 (projIcc 0 ℓ hℓ.le x) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hlin_grad] with x hx
    rw [hx]
    ring
  rw [hlhs, hrhs] at hibp_lin
  rw [intervalIntegral.integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
  linarith [hvℓ_eq, hibp_lin]

/-- Tip deflection bound (`\label{13}`, first bound):
`(v(ℓ))² ≤ (ℓ³ / 3) * ∫ x in 0..ℓ, (v''(x))²` for `v ∈ 𝒱²(0, ℓ)`. -/
theorem V2Beam.tipDisp_sq_le {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) :
    v.tipDisp ^ 2 ≤ (ℓ ^ 3 / 3) * ∫ x in (0 : ℝ)..ℓ, v.curvature x ^ 2 := by
  rw [v.tipDisp_eq_integral_curvature]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (ℓ - x) ^ 2) volume 0 ℓ :=
    ((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 ℓ
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ v.curvature x ^ 2) volume 0 ℓ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le).2 (integrableOn_lp_sq v.curvature)
  have hint12 : IntervalIntegrable (fun x : ℝ ↦ (ℓ - x) * v.curvature x) volume 0 ℓ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le]
    refine ((Lp.memLp v.curvature).integrable one_le_two).bdd_mul (c := ℓ)
      (continuous_const.sub continuous_id).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hx.2.le)]
    linarith [hx.1]
  have hcs := intervalIntegral_mul_sq_le hℓ.le hint1 hint2 hint12
  have hpoly : ∫ x in (0 : ℝ)..ℓ, (ℓ - x) ^ 2 = ℓ ^ 3 / 3 := by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) ℓ,
        HasDerivAt (fun t : ℝ ↦ -(ℓ - t) ^ 3 / 3) ((ℓ - x) ^ 2) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ ↦ ℓ - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub ℓ
      have hd2 : HasDerivAt (fun t : ℝ ↦ -(ℓ - t) ^ 3 / 3)
          (-(3 * (ℓ - x) ^ 2 * (-1)) / 3) x :=
        ((hd1.pow 3).neg).div_const 3
      refine hd2.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1]
    ring
  rwa [hpoly] at hcs

/-- Combined tip deflection and slope bound for `v ∈ 𝒱²(0, ℓ)`:
`(v(ℓ))² + (v'(ℓ))² ≤ (ℓ + ℓ³ / 3) * ∫ x in 0..ℓ, (v''(x))²`. -/
theorem V2Beam.tipDisp_sq_add_tipSlope_sq_le {ℓ : ℝ} {hℓ : 0 < ℓ} (v : V2Beam ℓ hℓ) :
    v.tipDisp ^ 2 + v.tipSlope ^ 2 ≤
      (ℓ + ℓ ^ 3 / 3) * ∫ x in (0 : ℝ)..ℓ, v.curvature x ^ 2 := by
  linarith [v.tipDisp_sq_le, v.tipSlope_sq_le]

/-- Causal `H¹(0, T)` pointwise bound (`\label{13}`, third/fourth bounds):
`(g(t))² ≤ T * ∫ τ in 0..T, (g'(τ))²` for `g ∈ H¹_{{0}}(0, T)` and `t ∈ [0, T]`. -/
theorem H1ZeroTime.eval_sq_le {T : ℝ} {hT : 0 < T} (g : H1ZeroTime T hT) (t : Icc 0 T) :
    g.eval t ^ 2 ≤ T * ∫ τ in (0 : ℝ)..T, g.deriv τ ^ 2 := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2) hT
    (g : H1Time T) ⟨0, left_mem_Icc.2 hT.le⟩ t
  have h0 : g.eval ⟨0, left_mem_Icc.2 hT.le⟩ = 0 := g.eval_zero
  change ∫ τ in (0 : ℝ)..t.1, g.deriv τ = g.eval t - g.eval ⟨0, left_mem_Icc.2 hT.le⟩ at hftc
  have hgt : g.eval t = ∫ τ in (0 : ℝ)..t.1, g.deriv τ := by linarith
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ) ^ 2) volume 0 t.1 := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun τ : ℝ ↦ g.deriv τ ^ 2) volume 0 t.1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1]
    exact (integrableOn_lp_sq g.deriv).mono_set (Ioo_subset_Ioo_right t.2.2)
  have hint12 : IntervalIntegrable (fun τ : ℝ ↦ (1 : ℝ) * g.deriv τ) volume 0 t.1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1]
    have hm : IntegrableOn (fun τ : ℝ ↦ g.deriv τ) (Ioo 0 T) volume :=
      (Lp.memLp g.deriv).integrable one_le_two
    simpa only [one_mul] using hm.mono_set (Ioo_subset_Ioo_right t.2.2)
  have hcs := intervalIntegral_mul_sq_le t.2.1 hint1 hint2 hint12
  simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    at hcs
  have hmono : ∫ τ in (0 : ℝ)..t.1, g.deriv τ ^ 2 ≤ ∫ τ in (0 : ℝ)..T, g.deriv τ ^ 2 := by
    rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set (integrableOn_lp_sq g.deriv)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hmem ↦ Ioo_subset_Ioo_right t.2.2 hmem)
  rw [hgt]
  calc
    (∫ τ in (0 : ℝ)..t.1, g.deriv τ) ^ 2 ≤ t.1 * ∫ τ in (0 : ℝ)..t.1, g.deriv τ ^ 2 := hcs
    _ ≤ T * ∫ τ in (0 : ℝ)..T, g.deriv τ ^ 2 :=
      mul_le_mul t.2.2 hmono (intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ sq_nonneg _) hT.le

end AuxiliaryInequalities

/-! ### 3. Cantilever Beam Parameters and Explicit Stability Constants
-/

section BeamParameters

/-- Physical and geometric specification of the damped Euler-Bernoulli cantilever beam
with cone-shaped tip satisfying the basic conditions. -/
structure CantileverBeam where
  /-- Length `ℓ > 0` of the cantilever beam. -/
  ℓ : ℝ
  hℓ : 0 < ℓ
  /-- Observation horizon `T > 0`. -/
  T : ℝ
  hT : 0 < T
  /-- Cone-shaped cantilever tip length `h > 0`. -/
  h : ℝ
  hh : 0 < h
  /-- Half-conic angle `θ` of the cantilever tip. -/
  θ : ℝ
  /-- Lower positive bound `0 < ρ₀` for linear mass density `ρ_A`. -/
  ρ₀ : ℝ
  /-- Upper positive bound `ρ₀ ≤ ρ₁` for linear mass density `ρ_A`. -/
  ρ₁ : ℝ
  hρ₀ : 0 < ρ₀
  hρ₀₁ : ρ₀ ≤ ρ₁
  /-- Lower bound `0 ≤ μ₀` for external viscous damping `μ`. -/
  μ₀ : ℝ
  /-- Upper bound `μ₀ ≤ μ₁` for external viscous damping `μ`. -/
  μ₁ : ℝ
  hμ₀ : 0 ≤ μ₀
  hμ₀₁ : μ₀ ≤ μ₁
  /-- Lower positive bound `0 < r₀` for flexural rigidity `r = E I`. -/
  r₀ : ℝ
  /-- Upper positive bound `r₀ ≤ r₁` for flexural rigidity `r = E I`. -/
  r₁ : ℝ
  hr₀ : 0 < r₀
  hr₀₁ : r₀ ≤ r₁
  /-- Lower positive bound `0 < κ₀` for Kelvin-Voigt damping `κ = c_d I`. -/
  κ₀ : ℝ
  /-- Upper positive bound `κ₀ ≤ κ₁` for Kelvin-Voigt damping `κ = c_d I`. -/
  κ₁ : ℝ
  hκ₀ : 0 < κ₀
  hκ₀₁ : κ₀ ≤ κ₁
  /-- Linear mass density `ρ_A ∈ L∞(0, ℓ)`. -/
  ρA : ℝ → ℝ
  hρA_meas : AEStronglyMeasurable ρA (volume.restrict (Ioo 0 ℓ))
  hρA_bounds : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρA x ∧ ρA x ≤ ρ₁
  /-- External viscous damping coefficient `μ ∈ L∞(0, ℓ)`. -/
  μ : ℝ → ℝ
  hμ_meas : AEStronglyMeasurable μ (volume.restrict (Ioo 0 ℓ))
  hμ_bounds : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ₀ ≤ μ x ∧ μ x ≤ μ₁
  /-- Flexural rigidity `r ∈ L∞(0, ℓ)`. -/
  r : ℝ → ℝ
  hr_meas : AEStronglyMeasurable r (volume.restrict (Ioo 0 ℓ))
  hr_bounds : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ r x ∧ r x ≤ r₁
  /-- Internal Kelvin-Voigt damping coefficient `κ ∈ L∞(0, ℓ)`. -/
  κ : ℝ → ℝ
  hκ_meas : AEStronglyMeasurable κ (volume.restrict (Ioo 0 ℓ))
  hκ_bounds : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), κ₀ ≤ κ x ∧ κ x ≤ κ₁

namespace CantileverBeam

variable (beam : CantileverBeam)

/-- Geometric tip moment coupling factor `C_θ = (2 h cos θ) / π` relating the bending
moment `M(t) = C_θ g(t)` to the transverse shear force `g(t)`. -/
def tipMomentCoeff : ℝ :=
  2 * beam.h * Real.cos beam.θ / Real.pi

theorem tipMomentCoeff_def : beam.tipMomentCoeff = 2 * beam.h * Real.cos beam.θ / Real.pi := rfl

/-- Squared tip moment coupling constant `C_θ² = ((2 h cos θ) / π)²`. -/
def tipMomentCoeffSq : ℝ :=
  beam.tipMomentCoeff ^ 2

theorem tipMomentCoeffSq_def : beam.tipMomentCoeffSq = beam.tipMomentCoeff ^ 2 := rfl

/-- Effective geometric length `ℓ̂ = ℓ + ℓ³ / 3`. -/
def effectiveLength : ℝ :=
  beam.ℓ + beam.ℓ ^ 3 / 3

theorem effectiveLength_def : beam.effectiveLength = beam.ℓ + beam.ℓ ^ 3 / 3 := rfl

/-- Energy constant `C_0² = 4 ℓ̂ (1 + T) / r₀²`. -/
def constC0Sq : ℝ :=
  4 * beam.effectiveLength * (1 + beam.T) / beam.r₀ ^ 2

theorem constC0Sq_def :
    beam.constC0Sq = 4 * beam.effectiveLength * (1 + beam.T) / beam.r₀ ^ 2 := rfl

/-- Exponential Grönwall factor `C_e² = exp(T)`. -/
def constCeSq : ℝ :=
  Real.exp beam.T

theorem constCeSq_def : beam.constCeSq = Real.exp beam.T := rfl

/-- First a priori constant `C_1² = C_0² (1 + C_θ²) C_e²`. -/
def constC1Sq : ℝ :=
  beam.constC0Sq * (1 + beam.tipMomentCoeffSq) * beam.constCeSq

theorem constC1Sq_def :
    beam.constC1Sq = beam.constC0Sq * (1 + beam.tipMomentCoeffSq) * beam.constCeSq := rfl

/-- Second a priori constant `C_2² = C_0² (1 + C_θ²) (1 + C_e²)`. -/
def constC2Sq : ℝ :=
  beam.constC0Sq * (1 + beam.tipMomentCoeffSq) * (1 + beam.constCeSq)

theorem constC2Sq_def :
    beam.constC2Sq = beam.constC0Sq * (1 + beam.tipMomentCoeffSq) * (1 + beam.constCeSq) := rfl

/-- Trace constant `C_3² = (ℓ³ / 3) (C_1² + (r₀ / (4 κ₀)) C_2²)`. -/
def constC3Sq : ℝ :=
  (beam.ℓ ^ 3 / 3) * (beam.constC1Sq + (beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq)

theorem constC3Sq_def :
    beam.constC3Sq =
      (beam.ℓ ^ 3 / 3) * (beam.constC1Sq + (beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq) := rfl

/-- Lipschitz constant `L_0 = √(ℓ³ / 3) * √(C_1²)` of the Neumann-to-Dirichlet operator. -/
def lipschitzConstL0 : ℝ :=
  Real.sqrt (beam.ℓ ^ 3 / 3) * Real.sqrt beam.constC1Sq

theorem lipschitzConstL0_def :
    beam.lipschitzConstL0 = Real.sqrt (beam.ℓ ^ 3 / 3) * Real.sqrt beam.constC1Sq := rfl

theorem effectiveLength_pos : 0 < beam.effectiveLength := by
  unfold effectiveLength
  have := beam.hℓ
  positivity

theorem tipMomentCoeffSq_nonneg : 0 ≤ beam.tipMomentCoeffSq :=
  sq_nonneg _

theorem constC0Sq_pos : 0 < beam.constC0Sq := by
  unfold constC0Sq
  have h1 := beam.effectiveLength_pos
  have h2 := beam.hT
  have h3 := beam.hr₀
  positivity

theorem constCeSq_pos : 0 < beam.constCeSq :=
  Real.exp_pos _

theorem constC1Sq_pos : 0 < beam.constC1Sq := by
  unfold constC1Sq
  have h0 := beam.constC0Sq_pos
  have hθ := beam.tipMomentCoeffSq_nonneg
  have he := beam.constCeSq_pos
  positivity

theorem constC2Sq_pos : 0 < beam.constC2Sq := by
  unfold constC2Sq
  have h0 := beam.constC0Sq_pos
  have hθ := beam.tipMomentCoeffSq_nonneg
  have he := beam.constCeSq_pos
  positivity

theorem constC1Sq_le_constC2Sq : beam.constC1Sq ≤ beam.constC2Sq := by
  unfold constC1Sq constC2Sq
  have h0 : 0 ≤ beam.constC0Sq * (1 + beam.tipMomentCoeffSq) := by
    have := beam.constC0Sq_pos
    have := beam.tipMomentCoeffSq_nonneg
    positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem constC3Sq_pos : 0 < beam.constC3Sq := by
  unfold constC3Sq
  have hℓ := beam.hℓ
  have h1 := beam.constC1Sq_pos
  have h2 := beam.constC2Sq_pos
  have hr := beam.hr₀
  have hκ := beam.hκ₀
  positivity

theorem lipschitzConstL0_pos : 0 < beam.lipschitzConstL0 := by
  unfold lipschitzConstL0
  have hℓ := beam.hℓ
  have h1 := beam.constC1Sq_pos
  positivity

theorem lipschitzConstL0_sq : beam.lipschitzConstL0 ^ 2 = (beam.ℓ ^ 3 / 3) * beam.constC1Sq := by
  unfold lipschitzConstL0
  have hℓ := beam.hℓ
  have h1 := beam.constC1Sq_pos
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h1.le]

end CantileverBeam

end BeamParameters

end Papers.arxiv_2306_03037
