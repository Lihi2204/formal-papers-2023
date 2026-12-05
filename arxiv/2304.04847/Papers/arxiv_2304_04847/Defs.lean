module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, "Existence of Traveling in
   a Nicholson Blowfies Model with Delayed Diffusion Term", arXiv:2304.04847,
   https://arxiv.org/abs/2304.04847v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions for the Delayed-Diffusion Nicholson Blowflies Traveling-Wave Model

Canonical function-space carriers, parameter bundles, monotonicity hypotheses, reaction
functionals, upper/lower solutions, quasi-upper/quasi-lower solutions, and traveling-wave
profiles for the Nicholson blowflies model with discrete delays in both diffusion and birth
terms (`arXiv:2304.04847`).

## Main declarations

- `Params`, `Params.r₁`, `Params.r₂`, `Params.Uₑ`: standing model parameters and equilibria.
- `params_nonempty`: concrete intended-domain witness inhabiting `Params`.
- `IsBC2`, `HasWeakSecondDeriv`: $BC^2(\mathbb{R},\mathbb{R})$ and $C^1$ bounded functions with
  weak second derivative in $L^1_{\mathrm{loc}} \cap L^\infty$.
- `nicholsonF`, `rescaledReaction`, `SatisfiesH1`, `SatisfiesH2`: reaction functional and
  monotone conditions `(H1)` and `(H2)`.
- `IsUpperSolution`, `IsLowerSolution`, `IsQuasiUpperSolution`, `IsQuasiLowerSolution`:
  classical and quasi-solutions for the delayed traveling-wave equation.
- `IsTravelingWave`, `GammaProfile`: monotone traveling-wave solution connecting $0$ and $U_e$.

## Source correspondence

- Standing model, equilibria, wave transform, and `(H1)`–`(H2)`:
  `main.tex` lines 135–186.
- Upper and lower solutions (`BC²`): `main.tex` lines 188–204.
- Quasi-upper and quasi-lower solutions: `main.tex` lines 205–210.

## Formalization Notes

None in the definitions themselves; minor source typos (`\hat K` for `\hat U_e` in `(H1)`,
`f^c` vs `f_c`, `\varphi \le \phi` in `(H2)`, and `D = 1` in the Nicholson specialization)
are resolved cleanly.
-/

namespace Papers.arxiv_2304_04847

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

/-- Standing parameters for the Nicholson blowflies PDE with delayed diffusion `τ₁` and
maturation delay `τ₂`, wave speed `c > 0`, and `1 < p / δ ≤ exp 1`. -/
structure Params where
  /-- Maturation / birth impact coefficient $p > 0$. -/
  p : ℝ
  /-- Death rate $\delta > 0$. -/
  δ : ℝ
  /-- Exponential crowding coefficient $a > 0$. -/
  a : ℝ
  /-- Traveling wave speed $c > 0$. -/
  c : ℝ
  /-- Diffusion time delay $\tau_1 > 0$. -/
  τ₁ : ℝ
  /-- Birth reaction time delay $\tau_2 > 0$. -/
  τ₂ : ℝ
  hp : 0 < p
  hδ : 0 < δ
  ha : 0 < a
  hc : 0 < c
  hτ₁ : 0 < τ₁
  hτ₂ : 0 < τ₂
  h_ratio_gt : 1 < p / δ
  h_ratio_le : p / δ ≤ Real.exp 1

namespace Params

/-- Delayed diffusion shift `r₁ = c * τ₁`. -/
def r₁ (P : Params) : ℝ := P.c * P.τ₁

/-- Delayed reaction shift `r₂ = c * τ₂`. -/
def r₂ (P : Params) : ℝ := P.c * P.τ₂

/-- Positive equilibrium `U_e = (1 / a) * log (p / δ)`. -/
noncomputable def Uₑ (P : Params) : ℝ := (1 / P.a) * Real.log (P.p / P.δ)

theorem r₁_def (P : Params) : P.r₁ = P.c * P.τ₁ := rfl

theorem r₂_def (P : Params) : P.r₂ = P.c * P.τ₂ := rfl

theorem Uₑ_def (P : Params) : P.Uₑ = (1 / P.a) * Real.log (P.p / P.δ) := rfl

@[simp]
theorem r₁_pos (P : Params) : 0 < P.r₁ := mul_pos P.hc P.hτ₁

@[simp]
theorem r₂_pos (P : Params) : 0 < P.r₂ := mul_pos P.hc P.hτ₂

@[simp]
theorem δ_lt_p (P : Params) : P.δ < P.p := (one_lt_div P.hδ).mp P.h_ratio_gt

@[simp]
theorem Uₑ_pos (P : Params) : 0 < P.Uₑ := by
  rw [Uₑ_def]
  exact mul_pos (one_div_pos.mpr P.ha) (Real.log_pos P.h_ratio_gt)

theorem Uₑ_le_inv_a (P : Params) : P.Uₑ ≤ 1 / P.a := by
  rw [Uₑ_def]
  have hlog : Real.log (P.p / P.δ) ≤ 1 := by
    calc Real.log (P.p / P.δ)
        ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (lt_trans zero_lt_one P.h_ratio_gt) P.h_ratio_le
      _ = 1 := Real.log_exp 1
  exact mul_le_of_le_one_right (one_div_pos.mpr P.ha).le hlog

@[simp]
theorem a_mul_Uₑ_eq (P : Params) : P.a * P.Uₑ = Real.log (P.p / P.δ) := by
  rw [Uₑ_def]
  have ha0 : P.a ≠ 0 := P.ha.ne'
  field_simp [ha0]

theorem exp_neg_a_mul_Uₑ (P : Params) :
    Real.exp (-P.a * P.Uₑ) = P.δ / P.p := by
  have h1 : -P.a * P.Uₑ = -Real.log (P.p / P.δ) := by
    calc -P.a * P.Uₑ = -(P.a * P.Uₑ) := by ring
      _ = -Real.log (P.p / P.δ) := by rw [a_mul_Uₑ_eq]
  rw [h1, Real.exp_neg, Real.exp_log (lt_trans zero_lt_one P.h_ratio_gt), inv_div]

theorem reaction_at_Uₑ (P : Params) :
    P.p * P.Uₑ * Real.exp (-P.a * P.Uₑ) - P.δ * P.Uₑ = 0 := by
  rw [exp_neg_a_mul_Uₑ]
  have hp0 : P.p ≠ 0 := P.hp.ne'
  field_simp [hp0]
  ring

end Params

/-- Concrete non-vacuity witness showing `Params` is inhabited on genuine parameters
(`p = 2, δ = 1, a = log 2, c = 3, τ₁ = 1/300, τ₂ = 1/300`, giving `U_e = 1`). -/
noncomputable def sampleParams : Params where
  p := 2
  δ := 1
  a := Real.log 2
  c := 3
  τ₁ := 1 / 300
  τ₂ := 1 / 300
  hp := by positivity
  hδ := by positivity
  ha := Real.log_pos one_lt_two
  hc := by positivity
  hτ₁ := by positivity
  hτ₂ := by positivity
  h_ratio_gt := by norm_num
  h_ratio_le := by
    have h := Real.add_one_lt_exp one_ne_zero
    linarith

theorem params_nonempty : Nonempty Params := ⟨sampleParams⟩

/-- Natural order on `BoundedContinuousFunction ℝ ℝ` (`f ≤ g` iff `∀ t, f t ≤ g t`). -/
def bcLe (f g : BoundedContinuousFunction ℝ ℝ) : Prop := ∀ t : ℝ, f t ≤ g t

theorem bcLe_def (f g : BoundedContinuousFunction ℝ ℝ) :
    bcLe f g = ∀ t : ℝ, f t ≤ g t := rfl

@[simp]
theorem bcLe_iff {f g : BoundedContinuousFunction ℝ ℝ} :
    bcLe f g ↔ ∀ t : ℝ, f t ≤ g t := Iff.rfl

/-- Strict pointwise order from Section 2 (`f(t) ≤ g(t)` and `f(t) ≠ g(t)` for all `t`). -/
def bcStrongLt (f g : BoundedContinuousFunction ℝ ℝ) : Prop :=
  ∀ t : ℝ, f t ≤ g t ∧ f t ≠ g t

theorem bcStrongLt_def (f g : BoundedContinuousFunction ℝ ℝ) :
    bcStrongLt f g = ∀ t : ℝ, f t ≤ g t ∧ f t ≠ g t := rfl

@[simp]
theorem bcStrongLt_iff {f g : BoundedContinuousFunction ℝ ℝ} :
    bcStrongLt f g ↔ ∀ t : ℝ, f t ≤ g t ∧ f t ≠ g t := Iff.rfl

/-- Space $BC^2(\mathbb{R},\mathbb{R})$ of $C^2$ functions whose values and first two
derivatives are globally bounded on $\mathbb{R}$. -/
def IsBC2 (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧
    (∃ C₀ : ℝ, ∀ t : ℝ, |φ t| ≤ C₀) ∧
    (∃ C₁ : ℝ, ∀ t : ℝ, |deriv φ t| ≤ C₁) ∧
    (∃ C₂ : ℝ, ∀ t : ℝ, |deriv (deriv φ) t| ≤ C₂)

theorem isBC2_def (φ : ℝ → ℝ) :
    IsBC2 φ =
      (ContDiff ℝ 2 φ ∧
        (∃ C₀ : ℝ, ∀ t : ℝ, |φ t| ≤ C₀) ∧
        (∃ C₁ : ℝ, ∀ t : ℝ, |deriv φ t| ≤ C₁) ∧
        (∃ C₂ : ℝ, ∀ t : ℝ, |deriv (deriv φ) t| ≤ C₂)) := rfl

@[simp]
theorem isBC2_iff {φ : ℝ → ℝ} :
    IsBC2 φ ↔
      ContDiff ℝ 2 φ ∧
        (∃ C₀ : ℝ, ∀ t : ℝ, |φ t| ≤ C₀) ∧
        (∃ C₁ : ℝ, ∀ t : ℝ, |deriv φ t| ≤ C₁) ∧
        (∃ C₂ : ℝ, ∀ t : ℝ, |deriv (deriv φ) t| ≤ C₂) := Iff.rfl

/-- Bundle a bounded continuous function on `ℝ` into `BoundedContinuousFunction ℝ ℝ`. -/
noncomputable def toBCF {φ : ℝ → ℝ} (hc : Continuous φ) (C : ℝ)
    (hC : ∀ t : ℝ, |φ t| ≤ C) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨φ, hc⟩ (2 * max C 0) fun x y ↦ by
    have hx := le_trans (hC x) (le_max_left C 0)
    have hy := le_trans (hC y) (le_max_left C 0)
    rw [Real.dist_eq]
    calc |φ x - φ y| ≤ |φ x| + |φ y| := abs_sub _ _
      _ ≤ 2 * max C 0 := by linarith

@[simp]
theorem toBCF_apply {φ : ℝ → ℝ} (hc : Continuous φ) (C : ℝ)
    (hC : ∀ t : ℝ, |φ t| ≤ C) (t : ℝ) : toBCF hc C hC t = φ t := by
  simp [toBCF]

/-- Predicate for `φ ∈ C¹(ℝ, ℝ)` with `φ` and `φ'` bounded and `φ'' ∈ L¹_loc ∩ L^∞` a weak
(distributional/FTC) second derivative of `φ`. -/
def HasWeakSecondDeriv (φ φ'' : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧
    (∃ C₀ : ℝ, ∀ t : ℝ, |φ t| ≤ C₀) ∧
    (∃ C₁ : ℝ, ∀ t : ℝ, |deriv φ t| ≤ C₁) ∧
    LocallyIntegrable φ'' volume ∧
    (∃ M : ℝ, ∀ᵐ t ∂volume, |φ'' t| ≤ M) ∧
    (∀ a b : ℝ, a ≤ b → deriv φ b - deriv φ a = ∫ t in a..b, φ'' t)

theorem hasWeakSecondDeriv_def (φ φ'' : ℝ → ℝ) :
    HasWeakSecondDeriv φ φ'' =
      (ContDiff ℝ 1 φ ∧
        (∃ C₀ : ℝ, ∀ t : ℝ, |φ t| ≤ C₀) ∧
        (∃ C₁ : ℝ, ∀ t : ℝ, |deriv φ t| ≤ C₁) ∧
        LocallyIntegrable φ'' volume ∧
        (∃ M : ℝ, ∀ᵐ t ∂volume, |φ'' t| ≤ M) ∧
        (∀ a b : ℝ, a ≤ b → deriv φ b - deriv φ a = ∫ t in a..b, φ'' t)) := rfl

@[simp]
theorem hasWeakSecondDeriv_iff {φ φ'' : ℝ → ℝ} :
    HasWeakSecondDeriv φ φ'' ↔
      ContDiff ℝ 1 φ ∧
        (∃ C₀ : ℝ, ∀ t : ℝ, |φ t| ≤ C₀) ∧
        (∃ C₁ : ℝ, ∀ t : ℝ, |deriv φ t| ≤ C₁) ∧
        LocallyIntegrable φ'' volume ∧
        (∃ M : ℝ, ∀ᵐ t ∂volume, |φ'' t| ≤ M) ∧
        (∀ a b : ℝ, a ≤ b → deriv φ b - deriv φ a = ∫ t in a..b, φ'' t) := Iff.rfl

/-- Any $BC^2$ function satisfies `HasWeakSecondDeriv φ (deriv (deriv φ))`. -/
theorem IsBC2.hasWeakSecondDeriv {φ : ℝ → ℝ} (hφ : IsBC2 φ) :
    HasWeakSecondDeriv φ (deriv (deriv φ)) := by
  rcases hφ with ⟨hc2, hb0, hb1, hb2⟩
  have hc1 : ContDiff ℝ 1 φ := hc2.of_le (by norm_num)
  have hd_cont : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp hc2).2.2
  have hdd_cont : Continuous (deriv (deriv φ)) :=
    hd_cont.continuous_deriv (by norm_num)
  refine ⟨hc1, hb0, hb1, hdd_cont.locallyIntegrable, ?_, ?_⟩
  · rcases hb2 with ⟨M, hM⟩
    exact ⟨M, Eventually.of_forall hM⟩
  · intro a b _
    have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt (deriv φ) (deriv (deriv φ) x) x := fun x _ ↦
      (hd_cont.differentiable (by norm_num) x).hasDerivAt
    have hint : IntervalIntegrable (deriv (deriv φ)) volume a b :=
      hdd_cont.intervalIntegrable a b
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- Canonical history space $C([-\tau, 0], \mathbb{R})$. -/
abbrev DelayHistory (τ : ℝ) := C(Icc (-τ) 0, ℝ)

/-- History segment `φ_t(θ) = φ(t + θ)` for `θ ∈ [-τ, 0]`. -/
def historySlice {τ : ℝ} (φ : ℝ → ℝ) (hφ : Continuous φ) (t : ℝ) : DelayHistory τ where
  toFun θ := φ (t + θ.1)
  continuous_toFun := hφ.comp (continuous_const.add continuous_subtype_val)

@[simp]
theorem historySlice_apply {τ : ℝ} (φ : ℝ → ℝ) (hφ : Continuous φ) (t : ℝ)
    (θ : Icc (-τ) 0) : historySlice φ hφ t θ = φ (t + θ.1) := rfl

/-- Time-rescaled reaction functional $f_c(\psi) = f(\psi^c)$ with $\psi^c(\theta) = \psi(c\theta)$.
-/
def rescaledReaction {c τ₂ : ℝ} (hc : 0 ≤ c) (f : DelayHistory τ₂ → ℝ)
    (ψ : DelayHistory (c * τ₂)) : ℝ :=
  f ⟨fun θ ↦ ψ ⟨c * θ.1, by
      constructor
      · have h1 := θ.2.1
        calc -(c * τ₂) = c * (-τ₂) := by ring
          _ ≤ c * θ.1 := mul_le_mul_of_nonneg_left h1 hc
      · exact mul_nonpos_of_nonneg_of_nonpos hc θ.2.2⟩,
    ψ.continuous.comp (Continuous.subtype_mk
      (continuous_const.mul continuous_subtype_val) _)⟩

@[simp]
theorem rescaledReaction_historySlice {c τ₂ : ℝ} (hc : 0 ≤ c)
    (f : DelayHistory τ₂ → ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) (s : ℝ) :
    rescaledReaction hc f (historySlice φ hφ s) =
      f ⟨fun θ ↦ φ (s + c * θ.1),
        hφ.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩ := by
  rfl

/-- Nicholson blowflies reaction functional
$f(\psi) = -\delta \psi(0) + p \psi(-\tau_2) e^{-a\psi(-\tau_2)}$. -/
noncomputable def nicholsonF (p δ a τ₂ : ℝ) (hτ₂ : 0 ≤ τ₂) (ψ : DelayHistory τ₂) : ℝ :=
  -δ * ψ ⟨0, by linarith, le_rfl⟩ +
    p * ψ ⟨-τ₂, le_rfl, by linarith⟩ * Real.exp (-a * ψ ⟨-τ₂, le_rfl, by linarith⟩)

theorem nicholsonF_def (p δ a τ₂ : ℝ) (hτ₂ : 0 ≤ τ₂) :
    nicholsonF p δ a τ₂ hτ₂ = fun ψ ↦
      -δ * ψ ⟨0, by linarith, le_rfl⟩ +
        p * ψ ⟨-τ₂, le_rfl, by linarith⟩ * Real.exp (-a * ψ ⟨-τ₂, le_rfl, by linarith⟩) := rfl

@[simp]
theorem nicholsonF_apply (p δ a τ₂ : ℝ) (hτ₂ : 0 ≤ τ₂) (ψ : DelayHistory τ₂) :
    nicholsonF p δ a τ₂ hτ₂ ψ =
      -δ * ψ ⟨0, by linarith, le_rfl⟩ +
        p * ψ ⟨-τ₂, le_rfl, by linarith⟩ *
          Real.exp (-a * ψ ⟨-τ₂, le_rfl, by linarith⟩) := rfl

theorem nicholsonFc_historySlice (P : Params) (φ : ℝ → ℝ) (hφ : Continuous φ) (s : ℝ) :
    rescaledReaction P.hc.le (nicholsonF P.p P.δ P.a P.τ₂ P.hτ₂.le) (historySlice φ hφ s) =
      -P.δ * φ s + P.p * φ (s - P.r₂) * Real.exp (-P.a * φ (s - P.r₂)) := by
  simp only [rescaledReaction_historySlice, nicholsonF_apply, ContinuousMap.coe_mk, Params.r₂_def]
  ring_nf

/-- Monotonicity condition `(H1)`: $f(\hat 0) = 0$ and $f(\hat U_e) = 0$. -/
def SatisfiesH1 {τ₂ : ℝ} (Uₑ : ℝ) (f : DelayHistory τ₂ → ℝ) : Prop :=
  f (ContinuousMap.const _ 0) = 0 ∧ f (ContinuousMap.const _ Uₑ) = 0

theorem satisfiesH1_def {τ₂ : ℝ} (Uₑ : ℝ) (f : DelayHistory τ₂ → ℝ) :
    SatisfiesH1 Uₑ f =
      (f (ContinuousMap.const _ 0) = 0 ∧ f (ContinuousMap.const _ Uₑ) = 0) := rfl

@[simp]
theorem satisfiesH1_iff {τ₂ : ℝ} {Uₑ : ℝ} {f : DelayHistory τ₂ → ℝ} :
    SatisfiesH1 Uₑ f ↔
      f (ContinuousMap.const _ 0) = 0 ∧ f (ContinuousMap.const _ Uₑ) = 0 := Iff.rfl

/-- Monotonicity condition `(H2)`: there exists `β > 0` such that
`f(φ) - f(ψ) + β (φ(0) - ψ(0)) ≥ 0` for `0 ≤ ψ ≤ φ ≤ U_e`. -/
def SatisfiesH2 {τ₂ : ℝ} (hτ₂ : 0 ≤ τ₂) (Uₑ : ℝ) (f : DelayHistory τ₂ → ℝ) : Prop :=
  ∃ β : ℝ, 0 < β ∧ ∀ φ ψ : DelayHistory τ₂,
    (∀ θ : Icc (-τ₂) 0, 0 ≤ ψ θ ∧ ψ θ ≤ φ θ ∧ φ θ ≤ Uₑ) →
    0 ≤ f φ - f ψ + β * (φ ⟨0, by linarith, le_rfl⟩ - ψ ⟨0, by linarith, le_rfl⟩)

theorem satisfiesH2_def {τ₂ : ℝ} (hτ₂ : 0 ≤ τ₂) (Uₑ : ℝ) (f : DelayHistory τ₂ → ℝ) :
    SatisfiesH2 hτ₂ Uₑ f =
      (∃ β : ℝ, 0 < β ∧ ∀ φ ψ : DelayHistory τ₂,
        (∀ θ : Icc (-τ₂) 0, 0 ≤ ψ θ ∧ ψ θ ≤ φ θ ∧ φ θ ≤ Uₑ) →
        0 ≤ f φ - f ψ + β * (φ ⟨0, by linarith, le_rfl⟩ - ψ ⟨0, by linarith, le_rfl⟩)) := rfl

@[simp]
theorem satisfiesH2_iff {τ₂ : ℝ} (hτ₂ : 0 ≤ τ₂) (Uₑ : ℝ) (f : DelayHistory τ₂ → ℝ) :
    SatisfiesH2 hτ₂ Uₑ f ↔
      ∃ β : ℝ, 0 < β ∧ ∀ φ ψ : DelayHistory τ₂,
        (∀ θ : Icc (-τ₂) 0, 0 ≤ ψ θ ∧ ψ θ ≤ φ θ ∧ φ θ ≤ Uₑ) →
        0 ≤ f φ - f ψ + β * (φ ⟨0, by linarith, le_rfl⟩ - ψ ⟨0, by linarith, le_rfl⟩) := Iff.rfl

/-- The birth function `u ↦ p * u * exp (-a * u)` is monotone on `[0, 1 / a]`. -/
theorem birth_monotoneOn (p a : ℝ) (hp : 0 ≤ p) (ha : 0 < a) :
    MonotoneOn (fun u : ℝ ↦ p * u * Real.exp (-a * u)) (Icc 0 (1 / a)) := by
  have hdiff : ∀ x ∈ Ioo 0 (1 / a),
      HasDerivAt (fun u ↦ p * u * Real.exp (-a * u))
        (p * (1 - a * x) * Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u ↦ p * u) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have h2 : HasDerivAt (fun u ↦ Real.exp (-a * u)) (-a * Real.exp (-a * x)) x := by
      have hexp := ((hasDerivAt_id x).const_mul (-a)).exp
      simpa [id, mul_comm] using hexp
    convert h1.mul h2 using 1
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / a))
  · fun_prop
  · intro x _
    exact (DifferentiableAt.mul (differentiableAt_const p |>.mul differentiableAt_id)
      (differentiableAt_id.const_mul (-a) |>.exp)).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hdiff x hx).deriv]
    have h1ax : 0 ≤ 1 - a * x := by
      have : a * x < a * (1 / a) := mul_lt_mul_of_pos_left hx.2 ha
      rw [mul_one_div_cancel ha.ne'] at this
      linarith
    exact mul_nonneg (mul_nonneg hp h1ax) (Real.exp_pos _).le

/-- The Nicholson blowflies reaction satisfies `(H1)`. -/
theorem nicholsonF_satisfiesH1 (P : Params) :
    SatisfiesH1 P.Uₑ (nicholsonF P.p P.δ P.a P.τ₂ P.hτ₂.le) := by
  constructor
  · simp [nicholsonF]
  · simp only [nicholsonF_apply, ContinuousMap.const_apply]
    have h := P.reaction_at_Uₑ
    linarith

/-- The Nicholson blowflies reaction satisfies `(H2)` for any `β ≥ δ`. -/
theorem nicholsonF_satisfiesH2_of_le (P : Params) {β : ℝ} (hδβ : P.δ ≤ β)
    (φ ψ : DelayHistory P.τ₂)
    (hord : ∀ θ : Icc (-P.τ₂) 0, 0 ≤ ψ θ ∧ ψ θ ≤ φ θ ∧ φ θ ≤ P.Uₑ) :
    0 ≤ nicholsonF P.p P.δ P.a P.τ₂ P.hτ₂.le φ -
      nicholsonF P.p P.δ P.a P.τ₂ P.hτ₂.le ψ +
      β * (φ ⟨0, by linarith [P.hτ₂], le_rfl⟩ - ψ ⟨0, by linarith [P.hτ₂], le_rfl⟩) := by
  have hmono := birth_monotoneOn P.p P.a P.hp.le P.ha
  set θ0 : Icc (-P.τ₂) 0 := ⟨0, by linarith [P.hτ₂], le_rfl⟩
  set θτ : Icc (-P.τ₂) 0 := ⟨-P.τ₂, le_rfl, by linarith [P.hτ₂]⟩
  have h0 := hord θ0
  have hτ := hord θτ
  have hψ_mem : ψ θτ ∈ Icc 0 (1 / P.a) :=
    ⟨hτ.1, le_trans (le_trans hτ.2.1 hτ.2.2) P.Uₑ_le_inv_a⟩
  have hφ_mem : φ θτ ∈ Icc 0 (1 / P.a) :=
    ⟨le_trans hτ.1 hτ.2.1, le_trans hτ.2.2 P.Uₑ_le_inv_a⟩
  have hbirth : P.p * ψ θτ * Real.exp (-P.a * ψ θτ) ≤
      P.p * φ θτ * Real.exp (-P.a * φ θτ) := hmono hψ_mem hφ_mem hτ.2.1
  have hlin : 0 ≤ (β - P.δ) * (φ θ0 - ψ θ0) :=
    mul_nonneg (sub_nonneg.mpr hδβ) (sub_nonneg.mpr h0.2.1)
  simp only [nicholsonF_apply]
  linarith

/-- The Nicholson blowflies reaction satisfies `(H2)` (taking `β = δ > 0`). -/
theorem nicholsonF_satisfiesH2 (P : Params) :
    SatisfiesH2 P.hτ₂.le P.Uₑ (nicholsonF P.p P.δ P.a P.τ₂ P.hτ₂.le) :=
  ⟨P.δ, P.hδ, fun φ ψ hord ↦ nicholsonF_satisfiesH2_of_le P le_rfl φ ψ hord⟩

/-- Wave differential expression `D φ''(t) - c φ'(t + r₁) + f_c(φ_{t + r₁})` evaluated
pointwise for a given second-derivative value `d2`. -/
noncomputable def delayWaveEval (D c τ₁ τ₂ : ℝ) (hc : 0 < c)
    (f : DelayHistory τ₂ → ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) (d2 t : ℝ) : ℝ :=
  D * d2 - c * deriv φ (t + c * τ₁) +
    rescaledReaction hc.le f (historySlice φ hφ (t + c * τ₁))

theorem delayWaveEval_def (D c τ₁ τ₂ : ℝ) (hc : 0 < c)
    (f : DelayHistory τ₂ → ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) (d2 t : ℝ) :
    delayWaveEval D c τ₁ τ₂ hc f φ hφ d2 t =
      D * d2 - c * deriv φ (t + c * τ₁) +
        rescaledReaction hc.le f (historySlice φ hφ (t + c * τ₁)) := rfl

@[simp]
theorem delayWaveEval_apply (D c τ₁ τ₂ : ℝ) (hc : 0 < c)
    (f : DelayHistory τ₂ → ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) (d2 t : ℝ) :
    delayWaveEval D c τ₁ τ₂ hc f φ hφ d2 t =
      D * d2 - c * deriv φ (t + c * τ₁) +
        rescaledReaction hc.le f (historySlice φ hφ (t + c * τ₁)) := rfl

/-- Specialization of the wave differential operator to the Nicholson blowflies model
(Eq. `(WaveA)` / `(Wave1)`):
`d2 - c φ'(t + r₁) - δ φ(t + r₁) + p φ(t + r₁ - r₂) exp(-a φ(t + r₁ - r₂))`. -/
noncomputable def nicholsonWaveEval (P : Params) (φ : ℝ → ℝ) (d2 t : ℝ) : ℝ :=
  d2 - P.c * deriv φ (t + P.r₁) - P.δ * φ (t + P.r₁) +
    P.p * φ (t + (P.r₁ - P.r₂)) * Real.exp (-P.a * φ (t + (P.r₁ - P.r₂)))

theorem nicholsonWaveEval_def (P : Params) (φ : ℝ → ℝ) (d2 t : ℝ) :
    nicholsonWaveEval P φ d2 t =
      d2 - P.c * deriv φ (t + P.r₁) - P.δ * φ (t + P.r₁) +
        P.p * φ (t + (P.r₁ - P.r₂)) * Real.exp (-P.a * φ (t + (P.r₁ - P.r₂))) := rfl

@[simp]
theorem nicholsonWaveEval_apply (P : Params) (φ : ℝ → ℝ) (d2 t : ℝ) :
    nicholsonWaveEval P φ d2 t =
      d2 - P.c * deriv φ (t + P.r₁) - P.δ * φ (t + P.r₁) +
        P.p * φ (t + (P.r₁ - P.r₂)) * Real.exp (-P.a * φ (t + (P.r₁ - P.r₂))) := rfl

theorem delayWaveEval_nicholson_eq (P : Params) (φ : ℝ → ℝ) (hφ : Continuous φ) (d2 t : ℝ) :
    delayWaveEval 1 P.c P.τ₁ P.τ₂ P.hc
      (nicholsonF P.p P.δ P.a P.τ₂ P.hτ₂.le) φ hφ d2 t =
      nicholsonWaveEval P φ d2 t := by
  simp only [delayWaveEval_apply, nicholsonWaveEval_apply, one_mul]
  rw [nicholsonFc_historySlice, ← Params.r₁_def]
  have hsub : t + P.r₁ - P.r₂ = t + (P.r₁ - P.r₂) := by ring
  rw [hsub]
  ring

/-- Shifted Nicholson reaction functional
`H(φ)(t) = p φ(t + r₁ - r₂) exp(-a φ(t + r₁ - r₂)) + β φ(t + r₁)` from Eq. `(Wave1)`. -/
noncomputable def nicholsonH (P : Params) (β : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  P.p * φ (t + (P.r₁ - P.r₂)) * Real.exp (-P.a * φ (t + (P.r₁ - P.r₂))) +
    β * φ (t + P.r₁)

theorem nicholsonH_def (P : Params) (β : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    nicholsonH P β φ t =
      P.p * φ (t + (P.r₁ - P.r₂)) * Real.exp (-P.a * φ (t + (P.r₁ - P.r₂))) +
        β * φ (t + P.r₁) := rfl

@[simp]
theorem nicholsonH_apply (P : Params) (β : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    nicholsonH P β φ t =
      P.p * φ (t + (P.r₁ - P.r₂)) * Real.exp (-P.a * φ (t + (P.r₁ - P.r₂))) +
        β * φ (t + P.r₁) := rfl

theorem nicholsonWaveEval_eq_linear_add_H (P : Params) (β : ℝ) (φ : ℝ → ℝ) (d2 t : ℝ) :
    nicholsonWaveEval P φ d2 t =
      d2 - P.c * deriv φ (t + P.r₁) - (P.δ + β) * φ (t + P.r₁) + nicholsonH P β φ t := by
  simp only [nicholsonWaveEval_apply, nicholsonH_apply]
  ring

/-- Definition 3.1: Classical $BC^2$ upper solution for the delayed traveling-wave equation. -/
def IsUpperSolution (D c τ₁ τ₂ : ℝ) (hc : 0 < c) (f : DelayHistory τ₂ → ℝ)
    (φ : ℝ → ℝ) : Prop :=
  IsBC2 φ ∧ ∀ hφ : Continuous φ, ∀ t : ℝ,
    delayWaveEval D c τ₁ τ₂ hc f φ hφ (deriv (deriv φ) t) t ≤ 0

theorem isUpperSolution_def (D c τ₁ τ₂ : ℝ) (hc : 0 < c) (f : DelayHistory τ₂ → ℝ)
    (φ : ℝ → ℝ) :
    IsUpperSolution D c τ₁ τ₂ hc f φ =
      (IsBC2 φ ∧ ∀ hφ : Continuous φ, ∀ t : ℝ,
        delayWaveEval D c τ₁ τ₂ hc f φ hφ (deriv (deriv φ) t) t ≤ 0) := rfl

@[simp]
theorem isUpperSolution_iff {D c τ₁ τ₂ : ℝ} {hc : 0 < c} {f : DelayHistory τ₂ → ℝ}
    {φ : ℝ → ℝ} :
    IsUpperSolution D c τ₁ τ₂ hc f φ ↔
      IsBC2 φ ∧ ∀ hφ : Continuous φ, ∀ t : ℝ,
        delayWaveEval D c τ₁ τ₂ hc f φ hφ (deriv (deriv φ) t) t ≤ 0 := Iff.rfl

/-- Definition 3.1: Classical $BC^2$ lower solution for the delayed traveling-wave equation. -/
def IsLowerSolution (D c τ₁ τ₂ : ℝ) (hc : 0 < c) (f : DelayHistory τ₂ → ℝ)
    (φ : ℝ → ℝ) : Prop :=
  IsBC2 φ ∧ ∀ hφ : Continuous φ, ∀ t : ℝ,
    0 ≤ delayWaveEval D c τ₁ τ₂ hc f φ hφ (deriv (deriv φ) t) t

theorem isLowerSolution_def (D c τ₁ τ₂ : ℝ) (hc : 0 < c) (f : DelayHistory τ₂ → ℝ)
    (φ : ℝ → ℝ) :
    IsLowerSolution D c τ₁ τ₂ hc f φ =
      (IsBC2 φ ∧ ∀ hφ : Continuous φ, ∀ t : ℝ,
        0 ≤ delayWaveEval D c τ₁ τ₂ hc f φ hφ (deriv (deriv φ) t) t) := rfl

@[simp]
theorem isLowerSolution_iff {D c τ₁ τ₂ : ℝ} {hc : 0 < c} {f : DelayHistory τ₂ → ℝ}
    {φ : ℝ → ℝ} :
    IsLowerSolution D c τ₁ τ₂ hc f φ ↔
      IsBC2 φ ∧ ∀ hφ : Continuous φ, ∀ t : ℝ,
        0 ≤ delayWaveEval D c τ₁ τ₂ hc f φ hφ (deriv (deriv φ) t) t := Iff.rfl

/-- Definition 3.2: Quasi-upper solution ($\varphi \in C^1$, $\varphi, \varphi'$ bounded,
$\varphi'' \in L^1_{\mathrm{loc}} \cap L^\infty$, inequality a.e. on $\mathbb{R}$). -/
def IsQuasiUpperSolution (D c τ₁ τ₂ : ℝ) (hc : 0 < c) (f : DelayHistory τ₂ → ℝ)
    (φ : ℝ → ℝ) : Prop :=
  ∃ φ'' : ℝ → ℝ, HasWeakSecondDeriv φ φ'' ∧ ∀ hφ : Continuous φ,
    ∀ᵐ t ∂volume, delayWaveEval D c τ₁ τ₂ hc f φ hφ (φ'' t) t ≤ 0

theorem isQuasiUpperSolution_def (D c τ₁ τ₂ : ℝ) (hc : 0 < c) (f : DelayHistory τ₂ → ℝ)
    (φ : ℝ → ℝ) :
    IsQuasiUpperSolution D c τ₁ τ₂ hc f φ =
      (∃ φ'' : ℝ → ℝ, HasWeakSecondDeriv φ φ'' ∧ ∀ hφ : Continuous φ,
        ∀ᵐ t ∂volume, delayWaveEval D c τ₁ τ₂ hc f φ hφ (φ'' t) t ≤ 0) := rfl

@[simp]
theorem isQuasiUpperSolution_iff {D c τ₁ τ₂ : ℝ} {hc : 0 < c} {f : DelayHistory τ₂ → ℝ}
    {φ : ℝ → ℝ} :
    IsQuasiUpperSolution D c τ₁ τ₂ hc f φ ↔
      ∃ φ'' : ℝ → ℝ, HasWeakSecondDeriv φ φ'' ∧ ∀ hφ : Continuous φ,
        ∀ᵐ t ∂volume, delayWaveEval D c τ₁ τ₂ hc f φ hφ (φ'' t) t ≤ 0 := Iff.rfl

/-- Definition 3.2: Quasi-lower solution ($\varphi \in C^1$, $\varphi, \varphi'$ bounded,
$\varphi'' \in L^1_{\mathrm{loc}} \cap L^\infty$, inequality a.e. on $\mathbb{R}$). -/
def IsQuasiLowerSolution (D c τ₁ τ₂ : ℝ) (hc : 0 < c) (f : DelayHistory τ₂ → ℝ)
    (φ : ℝ → ℝ) : Prop :=
  ∃ φ'' : ℝ → ℝ, HasWeakSecondDeriv φ φ'' ∧ ∀ hφ : Continuous φ,
    ∀ᵐ t ∂volume, 0 ≤ delayWaveEval D c τ₁ τ₂ hc f φ hφ (φ'' t) t

theorem isQuasiLowerSolution_def (D c τ₁ τ₂ : ℝ) (hc : 0 < c) (f : DelayHistory τ₂ → ℝ)
    (φ : ℝ → ℝ) :
    IsQuasiLowerSolution D c τ₁ τ₂ hc f φ =
      (∃ φ'' : ℝ → ℝ, HasWeakSecondDeriv φ φ'' ∧ ∀ hφ : Continuous φ,
        ∀ᵐ t ∂volume, 0 ≤ delayWaveEval D c τ₁ τ₂ hc f φ hφ (φ'' t) t) := rfl

@[simp]
theorem isQuasiLowerSolution_iff {D c τ₁ τ₂ : ℝ} {hc : 0 < c} {f : DelayHistory τ₂ → ℝ}
    {φ : ℝ → ℝ} :
    IsQuasiLowerSolution D c τ₁ τ₂ hc f φ ↔
      ∃ φ'' : ℝ → ℝ, HasWeakSecondDeriv φ φ'' ∧ ∀ hφ : Continuous φ,
        ∀ᵐ t ∂volume, 0 ≤ delayWaveEval D c τ₁ τ₂ hc f φ hφ (φ'' t) t := Iff.rfl

/-- Classical $BC^2$ upper solution specialized to the Nicholson wave equation. -/
def IsWaveUpperSolution (P : Params) (φ : ℝ → ℝ) : Prop :=
  IsUpperSolution 1 P.c P.τ₁ P.τ₂ P.hc (nicholsonF P.p P.δ P.a P.τ₂ P.hτ₂.le) φ

/-- Classical $BC^2$ lower solution specialized to the Nicholson wave equation. -/
def IsWaveLowerSolution (P : Params) (φ : ℝ → ℝ) : Prop :=
  IsLowerSolution 1 P.c P.τ₁ P.τ₂ P.hc (nicholsonF P.p P.δ P.a P.τ₂ P.hτ₂.le) φ

/-- Quasi-upper solution specialized to the Nicholson wave equation. -/
def IsWaveQuasiUpperSolution (P : Params) (φ : ℝ → ℝ) : Prop :=
  IsQuasiUpperSolution 1 P.c P.τ₁ P.τ₂ P.hc (nicholsonF P.p P.δ P.a P.τ₂ P.hτ₂.le) φ

/-- Quasi-lower solution specialized to the Nicholson wave equation. -/
def IsWaveQuasiLowerSolution (P : Params) (φ : ℝ → ℝ) : Prop :=
  IsQuasiLowerSolution 1 P.c P.τ₁ P.τ₂ P.hc (nicholsonF P.p P.δ P.a P.τ₂ P.hτ₂.le) φ

@[simp]
theorem isWaveUpperSolution_iff {P : Params} {φ : ℝ → ℝ} :
    IsWaveUpperSolution P φ ↔
      IsBC2 φ ∧ ∀ t : ℝ, nicholsonWaveEval P φ (deriv (deriv φ) t) t ≤ 0 := by
  rw [IsWaveUpperSolution, isUpperSolution_iff]
  constructor
  · rintro ⟨hbc2, h⟩
    refine ⟨hbc2, fun t ↦ ?_⟩
    have hc := hbc2.1.continuous
    have ht := h hc t
    rw [delayWaveEval_nicholson_eq] at ht
    exact ht
  · rintro ⟨hbc2, h⟩
    refine ⟨hbc2, fun hc t ↦ ?_⟩
    rw [delayWaveEval_nicholson_eq]
    exact h t

@[simp]
theorem isWaveLowerSolution_iff {P : Params} {φ : ℝ → ℝ} :
    IsWaveLowerSolution P φ ↔
      IsBC2 φ ∧ ∀ t : ℝ, 0 ≤ nicholsonWaveEval P φ (deriv (deriv φ) t) t := by
  rw [IsWaveLowerSolution, isLowerSolution_iff]
  constructor
  · rintro ⟨hbc2, h⟩
    refine ⟨hbc2, fun t ↦ ?_⟩
    have hc := hbc2.1.continuous
    have ht := h hc t
    rw [delayWaveEval_nicholson_eq] at ht
    exact ht
  · rintro ⟨hbc2, h⟩
    refine ⟨hbc2, fun hc t ↦ ?_⟩
    rw [delayWaveEval_nicholson_eq]
    exact h t

@[simp]
theorem isWaveQuasiUpperSolution_iff {P : Params} {φ : ℝ → ℝ} :
    IsWaveQuasiUpperSolution P φ ↔
      ∃ φ'' : ℝ → ℝ, HasWeakSecondDeriv φ φ'' ∧
        ∀ᵐ t ∂volume, nicholsonWaveEval P φ (φ'' t) t ≤ 0 := by
  rw [IsWaveQuasiUpperSolution, isQuasiUpperSolution_iff]
  constructor
  · rintro ⟨φ'', hw, h⟩
    refine ⟨φ'', hw, ?_⟩
    have hc := hw.1.continuous
    filter_upwards [h hc] with t ht
    rw [delayWaveEval_nicholson_eq] at ht
    exact ht
  · rintro ⟨φ'', hw, h⟩
    refine ⟨φ'', hw, fun hc ↦ ?_⟩
    filter_upwards [h] with t ht
    rw [delayWaveEval_nicholson_eq]
    exact ht

@[simp]
theorem isWaveQuasiLowerSolution_iff {P : Params} {φ : ℝ → ℝ} :
    IsWaveQuasiLowerSolution P φ ↔
      ∃ φ'' : ℝ → ℝ, HasWeakSecondDeriv φ φ'' ∧
        ∀ᵐ t ∂volume, 0 ≤ nicholsonWaveEval P φ (φ'' t) t := by
  rw [IsWaveQuasiLowerSolution, isQuasiLowerSolution_iff]
  constructor
  · rintro ⟨φ'', hw, h⟩
    refine ⟨φ'', hw, ?_⟩
    have hc := hw.1.continuous
    filter_upwards [h hc] with t ht
    rw [delayWaveEval_nicholson_eq] at ht
    exact ht
  · rintro ⟨φ'', hw, h⟩
    refine ⟨φ'', hw, fun hc ↦ ?_⟩
    filter_upwards [h] with t ht
    rw [delayWaveEval_nicholson_eq]
    exact ht

/-- Every $BC^2$ upper solution is a quasi-upper solution. -/
theorem IsUpperSolution.toQuasi {D c τ₁ τ₂ : ℝ} {hc : 0 < c}
    {f : DelayHistory τ₂ → ℝ} {φ : ℝ → ℝ} (hφ : IsUpperSolution D c τ₁ τ₂ hc f φ) :
    IsQuasiUpperSolution D c τ₁ τ₂ hc f φ :=
  ⟨deriv (deriv φ), hφ.1.hasWeakSecondDeriv, fun hcont ↦
    Eventually.of_forall (hφ.2 hcont)⟩

/-- Every $BC^2$ lower solution is a quasi-lower solution. -/
theorem IsLowerSolution.toQuasi {D c τ₁ τ₂ : ℝ} {hc : 0 < c}
    {f : DelayHistory τ₂ → ℝ} {φ : ℝ → ℝ} (hφ : IsLowerSolution D c τ₁ τ₂ hc f φ) :
    IsQuasiLowerSolution D c τ₁ τ₂ hc f φ :=
  ⟨deriv (deriv φ), hφ.1.hasWeakSecondDeriv, fun hcont ↦
    Eventually.of_forall (hφ.2 hcont)⟩

/-- Monotone traveling wave solution of Eq. `(Wave1)` connecting $U_0 = 0$ and $U_e$. -/
def IsTravelingWave (P : Params) (φ : ℝ → ℝ) : Prop :=
  IsBC2 φ ∧
    (∀ t : ℝ, nicholsonWaveEval P φ (deriv (deriv φ) t) t = 0) ∧
    Monotone φ ∧
    (∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.Uₑ) ∧
    Tendsto φ atBot (𝓝 0) ∧
    Tendsto φ atTop (𝓝 P.Uₑ)

theorem isTravelingWave_def (P : Params) (φ : ℝ → ℝ) :
    IsTravelingWave P φ =
      (IsBC2 φ ∧
        (∀ t : ℝ, nicholsonWaveEval P φ (deriv (deriv φ) t) t = 0) ∧
        Monotone φ ∧
        (∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.Uₑ) ∧
        Tendsto φ atBot (𝓝 0) ∧
        Tendsto φ atTop (𝓝 P.Uₑ)) := rfl

@[simp]
theorem isTravelingWave_iff {P : Params} {φ : ℝ → ℝ} :
    IsTravelingWave P φ ↔
      IsBC2 φ ∧
        (∀ t : ℝ, nicholsonWaveEval P φ (deriv (deriv φ) t) t = 0) ∧
        Monotone φ ∧
        (∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.Uₑ) ∧
        Tendsto φ atBot (𝓝 0) ∧
        Tendsto φ atTop (𝓝 P.Uₑ) := Iff.rfl

/-- Canonical profile set $\Gamma$ used in Theorem 3.5: bounded continuous nondecreasing
functions in $[0, U_e]$ connecting $0$ at $-\infty$ and $U_e$ at $+\infty$. -/
def GammaProfile (P : Params) : Set (ℝ → ℝ) :=
  {φ : ℝ → ℝ | Continuous φ ∧ Monotone φ ∧ (∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.Uₑ) ∧
    Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 P.Uₑ)}

theorem gammaProfile_def (P : Params) :
    GammaProfile P =
      {φ : ℝ → ℝ | Continuous φ ∧ Monotone φ ∧ (∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.Uₑ) ∧
        Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 P.Uₑ)} := rfl

@[simp]
theorem mem_gammaProfile_iff {P : Params} {φ : ℝ → ℝ} :
    φ ∈ GammaProfile P ↔
      Continuous φ ∧ Monotone φ ∧ (∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.Uₑ) ∧
        Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 P.Uₑ) := Iff.rfl

/-- Helper: a `C¹` bounded function with bounded piecewise-continuous `φ''` avoiding a single
breakpoint `t₀` satisfies `HasWeakSecondDeriv φ φ''`. -/
theorem hasWeakSecondDeriv_of_one_break {φ φ'' : ℝ → ℝ} (t₀ : ℝ)
    (hc1 : ContDiff ℝ 1 φ)
    (hb0 : ∃ C₀ : ℝ, ∀ t : ℝ, |φ t| ≤ C₀)
    (hb1 : ∃ C₁ : ℝ, ∀ t : ℝ, |deriv φ t| ≤ C₁)
    (h_cont_left : ContinuousOn φ'' (Iic t₀))
    (h_cont_right : ContinuousOn φ'' (Ici t₀))
    (h_bdd : ∃ M : ℝ, ∀ t : ℝ, t ≠ t₀ → |φ'' t| ≤ M)
    (h_deriv_ne : ∀ t : ℝ, t ≠ t₀ → HasDerivAt (deriv φ) (φ'' t) t) :
    HasWeakSecondDeriv φ φ'' := by
  rcases h_bdd with ⟨M, hM⟩
  have hM_ae : ∀ᵐ t ∂volume, |φ'' t| ≤ M := by
    have hne : ∀ᵐ t ∂volume, t ≠ t₀ := by
      rw [ae_iff]
      simp
    exact hne.mono fun t ht ↦ hM t ht
  have hint_iv : ∀ a b : ℝ, a ≤ b → IntervalIntegrable φ'' volume a b := by
    intro a b hab
    by_cases ht_left : b ≤ t₀
    · exact ContinuousOn.intervalIntegrable_of_Icc hab
        (h_cont_left.mono fun _ (ht : _ ∈ Icc a b) ↦ le_trans ht.2 ht_left)
    · by_cases ht_right : t₀ ≤ a
      · exact ContinuousOn.intervalIntegrable_of_Icc hab
          (h_cont_right.mono fun _ (ht : _ ∈ Icc a b) ↦ le_trans ht_right ht.1)
      · have h_at : a < t₀ := not_le.mp ht_right
        have h_tb : t₀ < b := not_le.mp ht_left
        have h1 : IntervalIntegrable φ'' volume a t₀ :=
          ContinuousOn.intervalIntegrable_of_Icc h_at.le
            (h_cont_left.mono fun _ (ht : _ ∈ Icc a t₀) ↦ ht.2)
        have h2 : IntervalIntegrable φ'' volume t₀ b :=
          ContinuousOn.intervalIntegrable_of_Icc h_tb.le
            (h_cont_right.mono fun _ (ht : _ ∈ Icc t₀ b) ↦ ht.1)
        exact h1.trans h2
  have hloc : LocallyIntegrable φ'' volume := by
    intro x
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    exact (hint_iv (x - 1) (x + 1) (by linarith)).1.mono_set Ioo_subset_Ioc_self
  have hftc : ∀ a b : ℝ, a ≤ b → deriv φ b - deriv φ a = ∫ t in a..b, φ'' t := by
    intro a b hab
    have hd_cont : Continuous (deriv φ) := hc1.continuous_deriv le_rfl
    have h_no_break : ∀ u v : ℝ, u ≤ v → (∀ t ∈ Ioo u v, t ≠ t₀) →
        deriv φ v - deriv φ u = ∫ t in u..v, φ'' t := by
      intro u v huv hne
      have hd_on : ∀ t ∈ Ioo u v, HasDerivAt (deriv φ) (φ'' t) t :=
        fun t ht ↦ h_deriv_ne t (hne t ht)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hd_cont.continuousOn
        hd_on (hint_iv u v huv)).symm
    by_cases h_mem : t₀ ∈ Ioo a b
    · have h1 := h_no_break a t₀ h_mem.1.le (fun t ht h ↦ by linarith [ht.2])
      have h2 := h_no_break t₀ b h_mem.2.le (fun t ht h ↦ by linarith [ht.1])
      have hi1 := hint_iv a t₀ h_mem.1.le
      have hi2 := hint_iv t₀ b h_mem.2.le
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ← h1, ← h2]
      ring
    · refine h_no_break a b hab fun t ht h ↦ h_mem (h ▸ ht)
  exact ⟨hc1, hb0, hb1, hloc, ⟨M, hM_ae⟩, hftc⟩

end

end Papers.arxiv_2304_04847
