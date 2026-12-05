module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Sourdis, "Uniqueness for the
   Dafermos regularization viscous wave fan profiles for Riemann solutions of scalar hyperbolic
   conservation laws", arXiv:2303.06713, https://arxiv.org/abs/2303.06713. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_06713/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.ODE.ScalarLinear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dafermos Regularization Profiles: Core Definitions, Monotonicity, and Uniqueness

This module formalizes the core definitions, monotonicity dichotomy, tail decay, uniqueness,
and invariance remarks for viscous wave fan profiles of the Dafermos regularization of scalar
hyperbolic conservation laws in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2303_06713.IsDafermosProfile`, `IsDafermosProfileOn`,
  `IsBurgersDafermosProfile`, `SatisfiesViscousWaveFanCriterion`: core profile and selection
  predicates.
* `Papers.arxiv_2303_06713.deriv_eq_deriv_zero_mul_exp_of_isDafermosProfile`,
  `isDafermosProfile_const_of_eq`, `strictMono_of_isDafermosProfile_lt`,
  `strictAnti_of_isDafermosProfile_gt`: integrating factor and strict monotonicity dichotomy.
* `Papers.arxiv_2303_06713.tendsto_deriv_atTop_zero`, `tendsto_deriv_atBot_zero`,
  `tendsto_mul_sub_atTop_zero`, `tendsto_mul_sub_atBot_zero`: exponential tail decay.
* `Papers.arxiv_2303_06713.eq_of_isDafermosProfile`: uniqueness of Dafermos viscous wave
  fan profiles.
* `Papers.arxiv_2303_06713.unique_ae_of_satisfiesViscousWaveFanCriterion`: almost-everywhere
  uniqueness under the viscous wave fan profile criterion.
* `Papers.arxiv_2303_06713.eq_of_isDafermosProfileOn_convexNear`,
  `eq_of_isDafermosProfileOn_concaveOn`, `burgers_ode_translate`: sliding uniqueness near
  endpoints, concave-flux uniqueness, and Burgers shift invariance.

## Source correspondence

* `main.tex`: ODE `\eqref{eqEq}`, Theorem `\ref{thmMain}`,
  Corollary `\ref{cor}`, Remark `\ref{remconvex}`, Remark `\ref{rem2222}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06713

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

/-! ### Core predicates and APIs -/

/-- A classical `C^2` self-similar viscous wave fan profile `u : ℝ → ℝ` for the Dafermos
regularization `ε u'' = (f'(u) - ξ) u'` with far-field states `u(-∞) = uL` and
`u(+∞) = uR`. -/
@[expose] def IsDafermosProfile (f : ℝ → ℝ) (ε uL uR : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
    (∀ ξ : ℝ, ε * iteratedDeriv 2 u ξ = (deriv f (u ξ) - ξ) * deriv u ξ) ∧
    Tendsto u atBot (𝓝 uL) ∧ Tendsto u atTop (𝓝 uR)

/-- Definition lemma for `IsDafermosProfile`. -/
@[simp, grind =]
theorem isDafermosProfile_def (f : ℝ → ℝ) (ε uL uR : ℝ) (u : ℝ → ℝ) :
    IsDafermosProfile f ε uL uR u ↔
      ContDiff ℝ 2 u ∧
        (∀ ξ : ℝ, ε * iteratedDeriv 2 u ξ = (deriv f (u ξ) - ξ) * deriv u ξ) ∧
        Tendsto u atBot (𝓝 uL) ∧ Tendsto u atTop (𝓝 uR) :=
  Iff.rfl

/-- A classical `C^2` Dafermos profile taking values strictly inside the open interval between
`uL` and `uR`, suited for fluxes `f` differentiable only on `(min uL uR, max uL uR)`. -/
@[expose] def IsDafermosProfileOn (f : ℝ → ℝ) (ε uL uR : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
    (∀ ξ : ℝ, ε * iteratedDeriv 2 u ξ = (deriv f (u ξ) - ξ) * deriv u ξ) ∧
    Tendsto u atBot (𝓝 uL) ∧ Tendsto u atTop (𝓝 uR) ∧
    (∀ ξ : ℝ, u ξ ∈ Set.Ioo (min uL uR) (max uL uR))

/-- Definition lemma for `IsDafermosProfileOn`. -/
@[simp, grind =]
theorem isDafermosProfileOn_def (f : ℝ → ℝ) (ε uL uR : ℝ) (u : ℝ → ℝ) :
    IsDafermosProfileOn f ε uL uR u ↔
      ContDiff ℝ 2 u ∧
        (∀ ξ : ℝ, ε * iteratedDeriv 2 u ξ = (deriv f (u ξ) - ξ) * deriv u ξ) ∧
        Tendsto u atBot (𝓝 uL) ∧ Tendsto u atTop (𝓝 uR) ∧
        (∀ ξ : ℝ, u ξ ∈ Set.Ioo (min uL uR) (max uL uR)) :=
  Iff.rfl

/-- Equivalence relating `IsDafermosProfileOn` to `IsDafermosProfile` plus range inclusion. -/
theorem isDafermosProfileOn_iff (f : ℝ → ℝ) (ε uL uR : ℝ) (u : ℝ → ℝ) :
    IsDafermosProfileOn f ε uL uR u ↔
      IsDafermosProfile f ε uL uR u ∧ ∀ ξ : ℝ, u ξ ∈ Set.Ioo (min uL uR) (max uL uR) := by
  simp only [isDafermosProfileOn_def, isDafermosProfile_def, and_assoc]

/-- A classical `C^2` Dafermos profile for the inviscid Burgers flux `f(u) = u ^ 2 / 2`,
satisfying `ε u'' = (u - ξ) u'` with far-field states `u(-∞) = uL` and `u(+∞) = uR`. -/
@[expose] def IsBurgersDafermosProfile (ε uL uR : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
    (∀ ξ : ℝ, ε * iteratedDeriv 2 u ξ = (u ξ - ξ) * deriv u ξ) ∧
    Tendsto u atBot (𝓝 uL) ∧ Tendsto u atTop (𝓝 uR)

/-- Definition lemma for `IsBurgersDafermosProfile`. -/
@[simp, grind =]
theorem isBurgersDafermosProfile_def (ε uL uR : ℝ) (u : ℝ → ℝ) :
    IsBurgersDafermosProfile ε uL uR u ↔
      ContDiff ℝ 2 u ∧
        (∀ ξ : ℝ, ε * iteratedDeriv 2 u ξ = (u ξ - ξ) * deriv u ξ) ∧
        Tendsto u atBot (𝓝 uL) ∧ Tendsto u atTop (𝓝 uR) :=
  Iff.rfl

/-- Characterization of `IsBurgersDafermosProfile` as `IsDafermosProfile` for `y ↦ y ^ 2 / 2`. -/
theorem isBurgersDafermosProfile_iff (ε uL uR : ℝ) (u : ℝ → ℝ) :
    IsBurgersDafermosProfile ε uL uR u ↔
      IsDafermosProfile (fun y ↦ y ^ 2 / 2) ε uL uR u := by
  have hderiv : ∀ y : ℝ, deriv (fun z : ℝ ↦ z ^ 2 / 2) y = y := by
    intro y
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
      simpa using ((hasDerivAt_pow 2 y).div_const 2)
    exact hd.deriv
  simp [isBurgersDafermosProfile_def, isDafermosProfile_def, hderiv]

/-- A locally integrable Riemann profile `uStar` satisfies the viscous wave fan profile criterion
for flux `f` and states `uL, uR` when there exists a family of Dafermos profiles `u ε` (`ε > 0`)
converging to `uStar` in `L¹_loc(ℝ)` as `ε → 0⁺`. -/
@[expose] def SatisfiesViscousWaveFanCriterion (f : ℝ → ℝ) (uL uR : ℝ) (uStar : ℝ → ℝ) : Prop :=
  LocallyIntegrable uStar volume ∧
    ∃ u : ℝ → ℝ → ℝ, (∀ ε, 0 < ε → IsDafermosProfile f ε uL uR (u ε)) ∧
      ∀ a b : ℝ, a ≤ b →
        Tendsto (fun ε ↦ ∫ ξ in a..b, |u ε ξ - uStar ξ|) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)

/-- Definition lemma for `SatisfiesViscousWaveFanCriterion`. -/
@[simp, grind =]
theorem satisfiesViscousWaveFanCriterion_def (f : ℝ → ℝ) (uL uR : ℝ) (uStar : ℝ → ℝ) :
    SatisfiesViscousWaveFanCriterion f uL uR uStar ↔
      LocallyIntegrable uStar volume ∧
        ∃ u : ℝ → ℝ → ℝ, (∀ ε, 0 < ε → IsDafermosProfile f ε uL uR (u ε)) ∧
          ∀ a b : ℝ, a ≤ b →
            Tendsto (fun ε ↦ ∫ ξ in a..b, |u ε ξ - uStar ξ|) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
  Iff.rfl

/-! ### Integrating factor and monotonicity dichotomy -/

private theorem contDiff_one_deriv_of_contDiff_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (deriv u) := by
  have h : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) u := hu
  exact (contDiff_succ_iff_deriv.mp h).2.2

private theorem hasDerivAt_deriv_iteratedDeriv_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (ξ : ℝ) :
    HasDerivAt (deriv u) (iteratedDeriv 2 u ξ) ξ := by
  have hd : DifferentiableAt ℝ (deriv u) ξ :=
    (contDiff_one_deriv_of_contDiff_two hu).differentiable one_ne_zero ξ
  have heq : iteratedDeriv 2 u ξ = deriv (deriv u) ξ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [heq]
  exact hd.hasDerivAt

private theorem deriv_eq_deriv_mul_exp_of_ode {f u : ℝ → ℝ} {ε : ℝ}
    (hu : ContDiff ℝ 2 u) (hε : 0 < ε)
    (hcont : Continuous (fun τ ↦ deriv f (u τ)))
    (hode : ∀ τ : ℝ, ε * iteratedDeriv 2 u τ = (deriv f (u τ) - τ) * deriv u τ)
    (s ξ : ℝ) :
    deriv u ξ = deriv u s * Real.exp (∫ τ in s..ξ, (deriv f (u τ) - τ) / ε) := by
  have hg : Continuous (fun τ ↦ (deriv f (u τ) - τ) / ε) :=
    (hcont.sub continuous_id).div_const ε
  have hP : ∀ τ ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (deriv u) (((deriv f (u τ) - τ) / ε) • deriv u τ) Set.univ τ := by
    intro τ _
    refine (hasDerivAt_deriv_iteratedDeriv_two hu τ).hasDerivWithinAt.congr_deriv ?_
    rw [smul_eq_mul, div_mul_eq_mul_div, ← hode τ, mul_div_cancel_left₀ _ hε.ne']
  have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ
    hg.continuousOn hP (mem_univ s) (mem_univ ξ)
  simpa [smul_eq_mul, mul_comm] using heq

/-- Integrating factor formula for `deriv u` of a `IsDafermosProfile` solution when `f ∈ C^1`. -/
theorem deriv_eq_deriv_zero_mul_exp_of_isDafermosProfile {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hu : IsDafermosProfile f ε uL uR u) (ξ : ℝ) :
    deriv u ξ = deriv u 0 * Real.exp (∫ s in (0 : ℝ)..ξ, (deriv f (u s) - s) / ε) := by
  have hf' : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  exact deriv_eq_deriv_mul_exp_of_ode hu.1 hε (hf'.comp hu.1.continuous) hu.2.1 0 ξ

/-- Integrating factor formula for `deriv u` of a `IsDafermosProfileOn` solution when `f'` is
continuous on `(min uL uR, max uL uR)`. -/
theorem deriv_eq_deriv_zero_mul_exp_of_isDafermosProfileOn {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf' : ContinuousOn (deriv f) (Set.Ioo (min uL uR) (max uL uR))) (hε : 0 < ε)
    (hu : IsDafermosProfileOn f ε uL uR u) (ξ : ℝ) :
    deriv u ξ = deriv u 0 * Real.exp (∫ s in (0 : ℝ)..ξ, (deriv f (u s) - s) / ε) := by
  have hcont : Continuous (fun τ ↦ deriv f (u τ)) :=
    hf'.comp_continuous hu.1.continuous hu.2.2.2.2
  exact deriv_eq_deriv_mul_exp_of_ode hu.1 hε hcont hu.2.1 0 ξ

private theorem le_of_strictMono_tendsto_atBot {u : ℝ → ℝ} {uL : ℝ}
    (hmono : StrictMono u) (hbot : Tendsto u atBot (𝓝 uL)) (ξ : ℝ) :
    uL < u ξ := by
  have hle : uL ≤ u (ξ - 1) := by
    refine le_of_tendsto hbot ?_
    filter_upwards [eventually_le_atBot (ξ - 1)] with x hx
    exact hmono.monotone hx
  exact hle.trans_lt (hmono (sub_one_lt ξ))

private theorem lt_of_strictMono_tendsto_atTop {u : ℝ → ℝ} {uR : ℝ}
    (hmono : StrictMono u) (htop : Tendsto u atTop (𝓝 uR)) (ξ : ℝ) :
    u ξ < uR := by
  have hle : u (ξ + 1) ≤ uR := by
    refine ge_of_tendsto htop ?_
    filter_upwards [eventually_ge_atTop (ξ + 1)] with x hx
    exact hmono.monotone hx
  exact (hmono (lt_add_one ξ)).trans_le hle

private theorem lt_of_strictAnti_tendsto_atBot {u : ℝ → ℝ} {uL : ℝ}
    (hanti : StrictAnti u) (hbot : Tendsto u atBot (𝓝 uL)) (ξ : ℝ) :
    u ξ < uL := by
  have hle : u (ξ - 1) ≤ uL := by
    refine ge_of_tendsto hbot ?_
    filter_upwards [eventually_le_atBot (ξ - 1)] with x hx
    exact hanti.antitone hx
  exact (hanti (sub_one_lt ξ)).trans_le hle

private theorem gt_of_strictAnti_tendsto_atTop {u : ℝ → ℝ} {uR : ℝ}
    (hanti : StrictAnti u) (htop : Tendsto u atTop (𝓝 uR)) (ξ : ℝ) :
    uR < u ξ := by
  have hle : uR ≤ u (ξ + 1) := by
    refine le_of_tendsto htop ?_
    filter_upwards [eventually_ge_atTop (ξ + 1)] with x hx
    exact hanti.antitone hx
  exact hle.trans_lt (hanti (lt_add_one ξ))

private theorem monotonicity_trichotomy_of_exp {u : ℝ → ℝ} {uL uR : ℝ}
    (hu_diff : Differentiable ℝ u)
    (hbot : Tendsto u atBot (𝓝 uL)) (htop : Tendsto u atTop (𝓝 uR))
    (hexp : ∃ g : ℝ → ℝ, ∀ ξ : ℝ, deriv u ξ = deriv u 0 * Real.exp (g ξ)) :
    (uL = uR ∧ ∀ ξ, u ξ = uL) ∨
      (uL < uR ∧ (∀ ξ, 0 < deriv u ξ) ∧ StrictMono u ∧ ∀ ξ, u ξ ∈ Set.Ioo uL uR) ∨
      (uR < uL ∧ (∀ ξ, deriv u ξ < 0) ∧ StrictAnti u ∧ ∀ ξ, u ξ ∈ Set.Ioo uR uL) := by
  obtain ⟨g, hg⟩ := hexp
  rcases lt_trichotomy (deriv u 0) 0 with hneg | hzero | hpos
  · right; right
    have hd : ∀ ξ, deriv u ξ < 0 := fun ξ ↦ by
      rw [hg ξ]
      exact mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
    have hanti : StrictAnti u := strictAnti_of_deriv_neg hd
    have hmem : ∀ ξ, u ξ ∈ Set.Ioo uR uL := fun ξ ↦
      ⟨gt_of_strictAnti_tendsto_atTop hanti htop ξ, lt_of_strictAnti_tendsto_atBot hanti hbot ξ⟩
    exact ⟨(hmem 0).1.trans (hmem 0).2, hd, hanti, hmem⟩
  · left
    have hd : ∀ ξ, deriv u ξ = 0 := fun ξ ↦ by rw [hg ξ, hzero, zero_mul]
    have hconst : ∀ ξ, u ξ = u 0 := fun ξ ↦ is_const_of_deriv_eq_zero hu_diff hd ξ 0
    have h0L : u 0 = uL :=
      tendsto_nhds_unique (tendsto_const_nhds.congr (fun ξ ↦ (hconst ξ).symm)) hbot
    have h0R : u 0 = uR :=
      tendsto_nhds_unique (tendsto_const_nhds.congr (fun ξ ↦ (hconst ξ).symm)) htop
    exact ⟨h0L.symm.trans h0R, fun ξ ↦ (hconst ξ).trans h0L⟩
  · right; left
    have hd : ∀ ξ, 0 < deriv u ξ := fun ξ ↦ by
      rw [hg ξ]
      exact mul_pos hpos (Real.exp_pos _)
    have hmono : StrictMono u := strictMono_of_deriv_pos hd
    have hmem : ∀ ξ, u ξ ∈ Set.Ioo uL uR := fun ξ ↦
      ⟨le_of_strictMono_tendsto_atBot hmono hbot ξ, lt_of_strictMono_tendsto_atTop hmono htop ξ⟩
    exact ⟨(hmem 0).1.trans (hmem 0).2, hd, hmono, hmem⟩

private theorem isDafermosProfile_trichotomy {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hu : IsDafermosProfile f ε uL uR u) :
    (uL = uR ∧ ∀ ξ, u ξ = uL) ∨
      (uL < uR ∧ (∀ ξ, 0 < deriv u ξ) ∧ StrictMono u ∧ ∀ ξ, u ξ ∈ Set.Ioo uL uR) ∨
      (uR < uL ∧ (∀ ξ, deriv u ξ < 0) ∧ StrictAnti u ∧ ∀ ξ, u ξ ∈ Set.Ioo uR uL) :=
  monotonicity_trichotomy_of_exp (hu.1.differentiable (by norm_num)) hu.2.2.1 hu.2.2.2
    ⟨fun ξ ↦ ∫ s in (0 : ℝ)..ξ, (deriv f (u s) - s) / ε,
      deriv_eq_deriv_zero_mul_exp_of_isDafermosProfile hf hε hu⟩

/-- If `uL = uR`, any `IsDafermosProfile` solution with `f ∈ C^1` and `ε > 0` is constant. -/
theorem isDafermosProfile_const_of_eq {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (heq : uL = uR) (hu : IsDafermosProfile f ε uL uR u) :
    ∀ ξ : ℝ, u ξ = uL := by
  rcases isDafermosProfile_trichotomy hf hε hu with
    ⟨_, h⟩ | ⟨hlt, _⟩ | ⟨hgt, _⟩
  · exact h
  · exact absurd heq hlt.ne
  · exact absurd heq hgt.ne'

/-- If `uL < uR`, any `IsDafermosProfile` solution with `f ∈ C^1` and `ε > 0` has strictly
positive derivative everywhere. -/
theorem deriv_pos_of_isDafermosProfile_lt {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hlt : uL < uR) (hu : IsDafermosProfile f ε uL uR u) :
    ∀ ξ : ℝ, 0 < deriv u ξ := by
  rcases isDafermosProfile_trichotomy hf hε hu with
    ⟨heq, _⟩ | ⟨_, h, _⟩ | ⟨hgt, _⟩
  · exact absurd heq hlt.ne
  · exact h
  · exact absurd (hlt.trans hgt) (lt_irrefl _)

/-- If `uL < uR`, any `IsDafermosProfile` solution with `f ∈ C^1` and `ε > 0` is strictly
increasing. -/
theorem strictMono_of_isDafermosProfile_lt {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hlt : uL < uR) (hu : IsDafermosProfile f ε uL uR u) :
    StrictMono u :=
  strictMono_of_deriv_pos (deriv_pos_of_isDafermosProfile_lt hf hε hlt hu)

/-- If `uL < uR`, any `IsDafermosProfile` solution with `f ∈ C^1` and `ε > 0` maps `ℝ` into
`(uL, uR)`. -/
theorem range_subset_Ioo_of_lt {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hlt : uL < uR) (hu : IsDafermosProfile f ε uL uR u) :
    ∀ ξ : ℝ, u ξ ∈ Set.Ioo uL uR := by
  rcases isDafermosProfile_trichotomy hf hε hu with
    ⟨heq, _⟩ | ⟨_, _, _, h⟩ | ⟨hgt, _⟩
  · exact absurd heq hlt.ne
  · exact h
  · exact absurd (hlt.trans hgt) (lt_irrefl _)

/-- If `uR < uL`, any `IsDafermosProfile` solution with `f ∈ C^1` and `ε > 0` has strictly
negative derivative everywhere. -/
theorem deriv_neg_of_isDafermosProfile_gt {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hgt : uR < uL) (hu : IsDafermosProfile f ε uL uR u) :
    ∀ ξ : ℝ, deriv u ξ < 0 := by
  rcases isDafermosProfile_trichotomy hf hε hu with
    ⟨heq, _⟩ | ⟨hlt, _⟩ | ⟨_, h, _⟩
  · exact absurd heq hgt.ne'
  · exact absurd (hlt.trans hgt) (lt_irrefl _)
  · exact h

/-- If `uR < uL`, any `IsDafermosProfile` solution with `f ∈ C^1` and `ε > 0` is strictly
decreasing. -/
theorem strictAnti_of_isDafermosProfile_gt {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hgt : uR < uL) (hu : IsDafermosProfile f ε uL uR u) :
    StrictAnti u :=
  strictAnti_of_deriv_neg (deriv_neg_of_isDafermosProfile_gt hf hε hgt hu)

/-- If `uR < uL`, any `IsDafermosProfile` solution with `f ∈ C^1` and `ε > 0` maps `ℝ` into
`(uR, uL)`. -/
theorem range_subset_Ioo_of_gt {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hgt : uR < uL) (hu : IsDafermosProfile f ε uL uR u) :
    ∀ ξ : ℝ, u ξ ∈ Set.Ioo uR uL := by
  rcases isDafermosProfile_trichotomy hf hε hu with
    ⟨heq, _⟩ | ⟨hlt, _⟩ | ⟨_, _, _, h⟩
  · exact absurd heq hgt.ne'
  · exact absurd (hlt.trans hgt) (lt_irrefl _)
  · exact h

/-- Every `IsDafermosProfile` solution with `f ∈ C^1` and `ε > 0` remains inside the closed
interval `[min uL uR, max uL uR]`. -/
theorem mem_Icc_min_max_of_isDafermosProfile {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hu : IsDafermosProfile f ε uL uR u) (ξ : ℝ) :
    u ξ ∈ Set.Icc (min uL uR) (max uL uR) := by
  rcases lt_trichotomy uL uR with hlt | heq | hgt
  · have h := range_subset_Ioo_of_lt hf hε hlt hu ξ
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact Ioo_subset_Icc_self h
  · subst heq
    rw [isDafermosProfile_const_of_eq hf hε rfl hu ξ, min_self, max_self]
    exact ⟨le_rfl, le_rfl⟩
  · have h := range_subset_Ioo_of_gt hf hε hgt hu ξ
    rw [min_eq_right hgt.le, max_eq_left hgt.le]
    exact Ioo_subset_Icc_self h

/-- If `uL < uR` and `f'` is continuous on `(uL, uR)`, any `IsDafermosProfileOn` solution with
`ε > 0` has strictly positive derivative everywhere. -/
theorem deriv_pos_of_isDafermosProfileOn_lt {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf' : ContinuousOn (deriv f) (Set.Ioo uL uR)) (hε : 0 < ε) (hlt : uL < uR)
    (hu : IsDafermosProfileOn f ε uL uR u) :
    ∀ ξ : ℝ, 0 < deriv u ξ := by
  have hf'' : ContinuousOn (deriv f) (Set.Ioo (min uL uR) (max uL uR)) := by
    simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hf'
  have htri := monotonicity_trichotomy_of_exp (hu.1.differentiable (by norm_num))
    hu.2.2.1 hu.2.2.2.1
    ⟨fun ξ ↦ ∫ s in (0 : ℝ)..ξ, (deriv f (u s) - s) / ε,
      deriv_eq_deriv_zero_mul_exp_of_isDafermosProfileOn hf'' hε hu⟩
  rcases htri with ⟨heq, _⟩ | ⟨_, h, _⟩ | ⟨hgt, _⟩
  · exact absurd heq hlt.ne
  · exact h
  · exact absurd (hlt.trans hgt) (lt_irrefl _)

/-- If `uL < uR` and `f'` is continuous on `(uL, uR)`, any `IsDafermosProfileOn` solution with
`ε > 0` is strictly increasing. -/
theorem strictMono_of_isDafermosProfileOn_lt {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf' : ContinuousOn (deriv f) (Set.Ioo uL uR)) (hε : 0 < ε) (hlt : uL < uR)
    (hu : IsDafermosProfileOn f ε uL uR u) :
    StrictMono u :=
  strictMono_of_deriv_pos (deriv_pos_of_isDafermosProfileOn_lt hf' hε hlt hu)

/-- If `uR < uL` and `f'` is continuous on `(uR, uL)`, any `IsDafermosProfileOn` solution with
`ε > 0` has strictly negative derivative everywhere. -/
theorem deriv_neg_of_isDafermosProfileOn_gt {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf' : ContinuousOn (deriv f) (Set.Ioo uR uL)) (hε : 0 < ε) (hgt : uR < uL)
    (hu : IsDafermosProfileOn f ε uL uR u) :
    ∀ ξ : ℝ, deriv u ξ < 0 := by
  have hf'' : ContinuousOn (deriv f) (Set.Ioo (min uL uR) (max uL uR)) := by
    simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hf'
  have htri := monotonicity_trichotomy_of_exp (hu.1.differentiable (by norm_num))
    hu.2.2.1 hu.2.2.2.1
    ⟨fun ξ ↦ ∫ s in (0 : ℝ)..ξ, (deriv f (u s) - s) / ε,
      deriv_eq_deriv_zero_mul_exp_of_isDafermosProfileOn hf'' hε hu⟩
  rcases htri with ⟨heq, _⟩ | ⟨hlt, _⟩ | ⟨_, h, _⟩
  · exact absurd heq hgt.ne'
  · exact absurd (hlt.trans hgt) (lt_irrefl _)
  · exact h

/-- If `uR < uL` and `f'` is continuous on `(uR, uL)`, any `IsDafermosProfileOn` solution with
`ε > 0` is strictly decreasing. -/
theorem strictAnti_of_isDafermosProfileOn_gt {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf' : ContinuousOn (deriv f) (Set.Ioo uR uL)) (hε : 0 < ε) (hgt : uR < uL)
    (hu : IsDafermosProfileOn f ε uL uR u) :
    StrictAnti u :=
  strictAnti_of_deriv_neg (deriv_neg_of_isDafermosProfileOn_gt hf' hε hgt hu)

/-! ### Exponential tail decay -/

private theorem exists_deriv_bound_of_isDafermosProfile {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hu : IsDafermosProfile f ε uL uR u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, |deriv f (u s)| ≤ B := by
  have hf' : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf'.continuousOn : ContinuousOn (deriv f) (Set.Icc (min uL uR) (max uL uR)))
  refine ⟨max C 0, le_max_right _ _, fun s ↦ ?_⟩
  have hm := mem_Icc_min_max_of_isDafermosProfile hf hε hu s
  exact (hC (u s) hm).trans (le_max_left _ _)

private theorem abs_deriv_le_exp_atTop {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hu : IsDafermosProfile f ε uL uR u) :
    ∃ S₀ : ℝ, ∀ ξ : ℝ, S₀ ≤ ξ →
      |deriv u ξ| ≤ |deriv u S₀| * Real.exp (-(ξ - S₀) / ε) := by
  obtain ⟨B, _, hB⟩ := exists_deriv_bound_of_isDafermosProfile hf hε hu
  refine ⟨B + 1, fun ξ hξ ↦ ?_⟩
  have hf' : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  have hcont : Continuous (fun τ ↦ (deriv f (u τ) - τ) / ε) :=
    ((hf'.comp hu.1.continuous).sub continuous_id).div_const ε
  have hform := deriv_eq_deriv_mul_exp_of_ode hu.1 hε (hf'.comp hu.1.continuous) hu.2.1 (B + 1) ξ
  have hint : ∫ τ in (B + 1)..ξ, (deriv f (u τ) - τ) / ε ≤ -(ξ - (B + 1)) / ε := by
    have hle : ∫ τ in (B + 1)..ξ, (deriv f (u τ) - τ) / ε ≤
        ∫ τ in (B + 1)..ξ, (-1 : ℝ) / ε := by
      refine intervalIntegral.integral_mono_on hξ (hcont.intervalIntegrable (B + 1) ξ)
        intervalIntegrable_const fun τ hτ ↦ ?_
      refine div_le_div_of_nonneg_right ?_ hε.le
      have h1 : deriv f (u τ) ≤ B := le_trans (le_abs_self _) (hB τ)
      linarith [hτ.1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    refine hle.trans_eq ?_
    ring
  rw [hform, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint) (abs_nonneg _)

private theorem abs_deriv_le_exp_atBot {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hu : IsDafermosProfile f ε uL uR u) :
    ∃ S₁ : ℝ, ∀ ξ : ℝ, ξ ≤ S₁ →
      |deriv u ξ| ≤ |deriv u S₁| * Real.exp ((ξ - S₁) / ε) := by
  obtain ⟨B, _, hB⟩ := exists_deriv_bound_of_isDafermosProfile hf hε hu
  refine ⟨-(B + 1), fun ξ hξ ↦ ?_⟩
  have hf' : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  have hcont : Continuous (fun τ ↦ (deriv f (u τ) - τ) / ε) :=
    ((hf'.comp hu.1.continuous).sub continuous_id).div_const ε
  have hform := deriv_eq_deriv_mul_exp_of_ode hu.1 hε (hf'.comp hu.1.continuous) hu.2.1 (-(B + 1)) ξ
  have hint : ∫ τ in (-(B + 1))..ξ, (deriv f (u τ) - τ) / ε ≤ (ξ - -(B + 1)) / ε := by
    rw [intervalIntegral.integral_symm ξ (-(B + 1)), neg_le]
    have hle : ∫ τ in ξ..(-(B + 1)), (1 : ℝ) / ε ≤
        ∫ τ in ξ..(-(B + 1)), (deriv f (u τ) - τ) / ε := by
      refine intervalIntegral.integral_mono_on hξ intervalIntegrable_const
        (hcont.intervalIntegrable ξ (-(B + 1))) fun τ hτ ↦ ?_
      refine div_le_div_of_nonneg_right ?_ hε.le
      have h1 : -B ≤ deriv f (u τ) := neg_le_of_abs_le (hB τ)
      linarith [hτ.2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    refine le_trans ?_ hle
    ring_nf
    rfl
  rw [hform, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint) (abs_nonneg _)

private theorem tendsto_exp_neg_sub_div_atTop {S₀ ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ξ : ℝ ↦ Real.exp (-(ξ - S₀) / ε)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun ξ : ℝ ↦ -(ξ - S₀) / ε) atTop atBot := by
    have h1 : Tendsto (fun ξ : ℝ ↦ ξ - S₀) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun ξ : ℝ ↦ -(ξ - S₀)) atTop atBot := tendsto_neg_atTop_atBot.comp h1
    exact (h2.atBot_mul_const (inv_pos.mpr hε)).congr (fun ξ ↦ by simp [div_eq_mul_inv])
  exact Real.tendsto_exp_atBot.comp hlin

private theorem tendsto_exp_sub_div_atBot {S₁ ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ξ : ℝ ↦ Real.exp ((ξ - S₁) / ε)) atBot (𝓝 0) := by
  have hlin : Tendsto (fun ξ : ℝ ↦ (ξ - S₁) / ε) atBot atBot := by
    have h1 : Tendsto (fun ξ : ℝ ↦ ξ - S₁) atBot atBot :=
      tendsto_id.atBot_add tendsto_const_nhds
    exact (h1.atBot_mul_const (inv_pos.mpr hε)).congr (fun ξ ↦ by simp [div_eq_mul_inv])
  exact Real.tendsto_exp_atBot.comp hlin

/-- The derivative of a `IsDafermosProfile` solution with `f ∈ C^1` and `ε > 0` tends to `0`
as `ξ → +∞`. -/
theorem tendsto_deriv_atTop_zero {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hu : IsDafermosProfile f ε uL uR u) :
    Tendsto (deriv u) atTop (𝓝 0) := by
  obtain ⟨S₀, hS₀⟩ := abs_deriv_le_exp_atTop hf hε hu
  have hzero : Tendsto (fun ξ ↦ |deriv u S₀| * Real.exp (-(ξ - S₀) / ε)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_exp_neg_sub_div_atTop (S₀ := S₀) hε)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hzero (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop S₀] with ξ hξ
  simpa only [Real.norm_eq_abs] using hS₀ ξ hξ

/-- The derivative of a `IsDafermosProfile` solution with `f ∈ C^1` and `ε > 0` tends to `0`
as `ξ → -∞`. -/
theorem tendsto_deriv_atBot_zero {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hu : IsDafermosProfile f ε uL uR u) :
    Tendsto (deriv u) atBot (𝓝 0) := by
  obtain ⟨S₁, hS₁⟩ := abs_deriv_le_exp_atBot hf hε hu
  have hzero : Tendsto (fun ξ ↦ |deriv u S₁| * Real.exp ((ξ - S₁) / ε)) atBot (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_exp_sub_div_atBot (S₁ := S₁) hε)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hzero (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_le_atBot S₁] with ξ hξ
  simpa only [Real.norm_eq_abs] using hS₁ ξ hξ

private theorem intervalIntegral_exp_neg_sub_div {S₀ ε a b : ℝ} (hε : 0 < ε) :
    ∫ s in a..b, Real.exp (-(s - S₀) / ε) =
      ε * (Real.exp (-(a - S₀) / ε) - Real.exp (-(b - S₀) / ε)) := by
  let F : ℝ → ℝ := fun s ↦ -ε * Real.exp (-(s - S₀) / ε)
  have hF : ∀ s ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-(s - S₀) / ε)) s := by
    intro s _
    have hlin : HasDerivAt (fun t ↦ -(t - S₀) / ε) (-1 / ε) s := by
      simpa using (((hasDerivAt_id s).sub_const S₀).neg.div_const ε)
    convert (hlin.exp.const_mul (-ε)) using 1
    field_simp [hε.ne']
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-(s - S₀) / ε)) volume a b :=
    (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).neg).div_const ε)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F]
  ring

private theorem intervalIntegral_exp_sub_div {S₁ ε a b : ℝ} (hε : 0 < ε) :
    ∫ s in a..b, Real.exp ((s - S₁) / ε) =
      ε * (Real.exp ((b - S₁) / ε) - Real.exp ((a - S₁) / ε)) := by
  let F : ℝ → ℝ := fun s ↦ ε * Real.exp ((s - S₁) / ε)
  have hF : ∀ s ∈ Set.uIcc a b, HasDerivAt F (Real.exp ((s - S₁) / ε)) s := by
    intro s _
    have hlin : HasDerivAt (fun t ↦ (t - S₁) / ε) (1 / ε) s := by
      simpa using (((hasDerivAt_id s).sub_const S₁).div_const ε)
    convert (hlin.exp.const_mul ε) using 1
    field_simp [hε.ne']
  have hint : IntervalIntegrable (fun s ↦ Real.exp ((s - S₁) / ε)) volume a b :=
    (Real.continuous_exp.comp
      ((continuous_id.sub continuous_const).div_const ε)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F]
  ring

/-- `ξ * (u ξ - uR)` tends to `0` as `ξ → +∞` for any `IsDafermosProfile` solution with
`f ∈ C^1` and `ε > 0`. -/
theorem tendsto_mul_sub_atTop_zero {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hu : IsDafermosProfile f ε uL uR u) :
    Tendsto (fun ξ ↦ ξ * (u ξ - uR)) atTop (𝓝 0) := by
  obtain ⟨S₀, hS₀⟩ := abs_deriv_le_exp_atTop hf hε hu
  have hu_deriv_cont : Continuous (deriv u) :=
    (contDiff_one_deriv_of_contDiff_two hu.1).continuous
  have hu_diff : ∀ s : ℝ, HasDerivAt u (deriv u s) s :=
    fun s ↦ (hu.1.differentiable (by norm_num) s).hasDerivAt
  have hbound : ∀ ξ : ℝ, S₀ ≤ ξ →
      |u ξ - uR| ≤ |deriv u S₀| * ε * Real.exp (-(ξ - S₀) / ε) := by
    intro ξ hξ
    have hle_b : ∀ b : ℝ, ξ ≤ b →
        |u b - u ξ| ≤ |deriv u S₀| * ε * Real.exp (-(ξ - S₀) / ε) := by
      intro b hxb
      have hftc : u b - u ξ = ∫ s in ξ..b, deriv u s := by
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hu_diff s)
          (hu_deriv_cont.intervalIntegrable ξ b)
      have h1 : |u b - u ξ| ≤ ∫ s in ξ..b, |deriv u s| := by
        rw [hftc]
        exact intervalIntegral.abs_integral_le_integral_abs hxb
      have h2 : ∫ s in ξ..b, |deriv u s| ≤
          ∫ s in ξ..b, |deriv u S₀| * Real.exp (-(s - S₀) / ε) := by
        refine intervalIntegral.integral_mono_on hxb
          (hu_deriv_cont.abs.intervalIntegrable ξ b) ?_ fun s hs ↦ hS₀ s (hξ.trans hs.1)
        exact (continuous_const.mul (Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).neg).div_const ε))).intervalIntegrable ξ b
      rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_neg_sub_div hε] at h2
      have h3 : |deriv u S₀| * (ε * (Real.exp (-(ξ - S₀) / ε) - Real.exp (-(b - S₀) / ε))) ≤
          |deriv u S₀| * ε * Real.exp (-(ξ - S₀) / ε) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) hε.le
      exact h1.trans (h2.trans h3)
    have htend : Tendsto (fun b ↦ |u b - u ξ|) atTop (𝓝 |u ξ - uR|) := by
      rw [abs_sub_comm (u ξ) uR]
      exact (hu.2.2.2.sub_const (u ξ)).abs
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop ξ] with b hxb
    exact hle_b b hxb
  have hlim_xe : Tendsto (fun ξ : ℝ ↦ ξ * Real.exp (-(ξ - S₀) / ε)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun ξ : ℝ ↦ (ξ / ε) * Real.exp (-(ξ / ε))) atTop (𝓝 0) := by
      have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa only [pow_one, Function.comp_def] using
        hbase.comp ((tendsto_id.atTop_mul_const (inv_pos.mpr hε)).congr
          fun ξ ↦ by simp [div_eq_mul_inv])
    have h2 : Tendsto (fun ξ : ℝ ↦ ε * Real.exp (S₀ / ε) * ((ξ / ε) * Real.exp (-(ξ / ε))))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul h1
    refine h2.congr' (Eventually.of_forall fun ξ ↦ ?_)
    have hexp : Real.exp (S₀ / ε) * Real.exp (-(ξ / ε)) = Real.exp (-(ξ - S₀) / ε) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      ε * Real.exp (S₀ / ε) * ((ξ / ε) * Real.exp (-(ξ / ε)))
          = (ε * (ξ / ε)) * (Real.exp (S₀ / ε) * Real.exp (-(ξ / ε))) := by ring
      _ = ξ * Real.exp (-(ξ - S₀) / ε) := by rw [mul_div_cancel₀ _ hε.ne', hexp]
  have hzero : Tendsto (fun ξ : ℝ ↦ (|deriv u S₀| * ε) * (ξ * Real.exp (-(ξ - S₀) / ε)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlim_xe
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hzero (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop (max S₀ 0)] with ξ hξ
  have hξS₀ : S₀ ≤ ξ := (le_max_left _ _).trans hξ
  have hξ0 : 0 ≤ ξ := (le_max_right _ _).trans hξ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hξ0]
  calc
    ξ * |u ξ - uR| ≤ ξ * (|deriv u S₀| * ε * Real.exp (-(ξ - S₀) / ε)) :=
      mul_le_mul_of_nonneg_left (hbound ξ hξS₀) hξ0
    _ = |deriv u S₀| * ε * (ξ * Real.exp (-(ξ - S₀) / ε)) := by ring

/-- `ξ * (u ξ - uL)` tends to `0` as `ξ → -∞` for any `IsDafermosProfile` solution with
`f ∈ C^1` and `ε > 0`. -/
theorem tendsto_mul_sub_atBot_zero {f u : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hu : IsDafermosProfile f ε uL uR u) :
    Tendsto (fun ξ ↦ ξ * (u ξ - uL)) atBot (𝓝 0) := by
  obtain ⟨S₁, hS₁⟩ := abs_deriv_le_exp_atBot hf hε hu
  have hu_deriv_cont : Continuous (deriv u) :=
    (contDiff_one_deriv_of_contDiff_two hu.1).continuous
  have hu_diff : ∀ s : ℝ, HasDerivAt u (deriv u s) s :=
    fun s ↦ (hu.1.differentiable (by norm_num) s).hasDerivAt
  have hbound : ∀ ξ : ℝ, ξ ≤ S₁ →
      |u ξ - uL| ≤ |deriv u S₁| * ε * Real.exp ((ξ - S₁) / ε) := by
    intro ξ hξ
    have hle_a : ∀ a : ℝ, a ≤ ξ →
        |u ξ - u a| ≤ |deriv u S₁| * ε * Real.exp ((ξ - S₁) / ε) := by
      intro a hax
      have hftc : u ξ - u a = ∫ s in a..ξ, deriv u s := by
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hu_diff s)
          (hu_deriv_cont.intervalIntegrable a ξ)
      have h1 : |u ξ - u a| ≤ ∫ s in a..ξ, |deriv u s| := by
        rw [hftc]
        exact intervalIntegral.abs_integral_le_integral_abs hax
      have h2 : ∫ s in a..ξ, |deriv u s| ≤
          ∫ s in a..ξ, |deriv u S₁| * Real.exp ((s - S₁) / ε) := by
        refine intervalIntegral.integral_mono_on hax
          (hu_deriv_cont.abs.intervalIntegrable a ξ) ?_ fun s hs ↦ hS₁ s (hs.2.trans hξ)
        exact (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_id.sub continuous_const).div_const ε))).intervalIntegrable a ξ
      rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_sub_div hε] at h2
      have h3 : |deriv u S₁| * (ε * (Real.exp ((ξ - S₁) / ε) - Real.exp ((a - S₁) / ε))) ≤
          |deriv u S₁| * ε * Real.exp ((ξ - S₁) / ε) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) hε.le
      exact h1.trans (h2.trans h3)
    have htend : Tendsto (fun a ↦ |u ξ - u a|) atBot (𝓝 |u ξ - uL|) :=
      (tendsto_const_nhds.sub hu.2.2.1).abs
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_le_atBot ξ] with a hax
    exact hle_a a hax
  have hlim_xe : Tendsto (fun ξ : ℝ ↦ (-ξ) * Real.exp ((ξ - S₁) / ε)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (t / ε) * Real.exp (-(t / ε))) atTop (𝓝 0) := by
      have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa only [pow_one, Function.comp_def] using
        hbase.comp ((tendsto_id.atTop_mul_const (inv_pos.mpr hε)).congr
          fun t ↦ by simp [div_eq_mul_inv])
    have h2 : Tendsto (fun ξ : ℝ ↦ ε * Real.exp (-S₁ / ε) * (((-ξ) / ε) * Real.exp (-((-ξ) / ε))))
        atBot (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (h1.comp tendsto_neg_atBot_atTop)
    refine h2.congr' (Eventually.of_forall fun ξ ↦ ?_)
    have hexp : Real.exp (-S₁ / ε) * Real.exp (-((-ξ) / ε)) = Real.exp ((ξ - S₁) / ε) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      ε * Real.exp (-S₁ / ε) * (((-ξ) / ε) * Real.exp (-((-ξ) / ε)))
          = (ε * ((-ξ) / ε)) * (Real.exp (-S₁ / ε) * Real.exp (-((-ξ) / ε))) := by ring
      _ = (-ξ) * Real.exp ((ξ - S₁) / ε) := by rw [mul_div_cancel₀ _ hε.ne', hexp]
  have hzero : Tendsto (fun ξ : ℝ ↦ (|deriv u S₁| * ε) * ((-ξ) * Real.exp ((ξ - S₁) / ε)))
      atBot (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlim_xe
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hzero (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_le_atBot (min S₁ 0)] with ξ hξ
  have hξS₁ : ξ ≤ S₁ := hξ.trans (min_le_left _ _)
  have hξ0 : ξ ≤ 0 := hξ.trans (min_le_right _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hξ0]
  calc
    (-ξ) * |u ξ - uL| ≤ (-ξ) * (|deriv u S₁| * ε * Real.exp ((ξ - S₁) / ε)) :=
      mul_le_mul_of_nonneg_left (hbound ξ hξS₁) (neg_nonneg.mpr hξ0)
    _ = |deriv u S₁| * ε * ((-ξ) * Real.exp ((ξ - S₁) / ε)) := by ring

/-! ### Uniqueness of Dafermos profiles -/

private theorem deriv_sub_nonneg_right {w : ℝ → ℝ} {a ξ₀ : ℝ}
    (ha : a < ξ₀) (hw : DifferentiableAt ℝ w a)
    (hw_eq : w a = 0) (hw_pos : ∀ x ∈ Set.Ioc a ξ₀, 0 < w x) :
    0 ≤ deriv w a := by
  have hslope : Tendsto (fun x ↦ (w x - w a) / (x - a)) (nhdsWithin a (Set.Ioi a))
      (𝓝 (deriv w a)) := by
    refine (hw.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)).congr fun x ↦ ?_
    rw [slope_def_field]
  refine ge_of_tendsto hslope ?_
  have hmem : Set.Ioc a ξ₀ ∈ nhdsWithin a (Set.Ioi a) :=
    Ioc_mem_nhdsGT ha
  filter_upwards [hmem] with x hx
  rw [hw_eq, sub_zero]
  exact div_nonneg (hw_pos x hx).le (sub_pos.mpr hx.1).le

private theorem deriv_sub_nonpos_left {w : ℝ → ℝ} {ξ₀ b : ℝ}
    (hb : ξ₀ < b) (hw : DifferentiableAt ℝ w b)
    (hw_eq : w b = 0) (hw_pos : ∀ x ∈ Set.Ico ξ₀ b, 0 < w x) :
    deriv w b ≤ 0 := by
  have hslope : Tendsto (fun x ↦ (w x - w b) / (x - b)) (nhdsWithin b (Set.Iio b))
      (𝓝 (deriv w b)) := by
    refine (hw.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)).congr fun x ↦ ?_
    rw [slope_def_field]
  refine le_of_tendsto hslope ?_
  have hmem : Set.Ico ξ₀ b ∈ nhdsWithin b (Set.Iio b) :=
    Ico_mem_nhdsLT hb
  filter_upwards [hmem] with x hx
  rw [hw_eq, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hw_pos x hx).le (sub_neg.mpr hx.2).le

private theorem ivt_pos_on_Ioc {w : ℝ → ℝ} {a ξ₀ : ℝ}
    (hw_cont : Continuous w) (hw_pos : 0 < w ξ₀)
    (hw_ne : ∀ x ∈ Set.Ioc a ξ₀, w x ≠ 0) :
    ∀ x ∈ Set.Ioc a ξ₀, 0 < w x := by
  intro x hx
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with hz | hneg
  · exact hw_ne x hx hz
  · have hx_lt : x < ξ₀ := lt_of_le_of_ne hx.2 fun h ↦ by
      rw [h] at hneg
      linarith
    obtain ⟨c, hc, hwc⟩ := intermediate_value_Icc hx_lt.le hw_cont.continuousOn
      ⟨hneg.le, hw_pos.le⟩
    exact hw_ne c ⟨hx.1.trans_le hc.1, hc.2⟩ hwc

private theorem ivt_pos_on_Iic {w : ℝ → ℝ} {ξ₀ : ℝ}
    (hw_cont : Continuous w) (hw_pos : 0 < w ξ₀)
    (hw_ne : ∀ x ≤ ξ₀, w x ≠ 0) :
    ∀ x ≤ ξ₀, 0 < w x := by
  intro x hx
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with hz | hneg
  · exact hw_ne x hx hz
  · obtain ⟨c, hc, hwc⟩ := intermediate_value_Icc hx hw_cont.continuousOn ⟨hneg.le, hw_pos.le⟩
    exact hw_ne c hc.2 hwc

private theorem ivt_pos_on_Ico {w : ℝ → ℝ} {ξ₀ b : ℝ}
    (hw_cont : Continuous w) (hw_pos : 0 < w ξ₀)
    (hw_ne : ∀ x ∈ Set.Ico ξ₀ b, w x ≠ 0) :
    ∀ x ∈ Set.Ico ξ₀ b, 0 < w x := by
  intro x hx
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with hz | hneg
  · exact hw_ne x hx hz
  · obtain ⟨c, hc, hwc⟩ := intermediate_value_Icc hx.1 hw_cont.neg.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (-w ξ₀) (-w x) from
        ⟨neg_nonpos.mpr hw_pos.le, neg_nonneg.mpr hneg.le⟩)
    exact hw_ne c ⟨hc.1, hc.2.trans_lt hx.2⟩ (neg_eq_zero.mp hwc)

private theorem ivt_pos_on_Ici {w : ℝ → ℝ} {ξ₀ : ℝ}
    (hw_cont : Continuous w) (hw_pos : 0 < w ξ₀)
    (hw_ne : ∀ x ≥ ξ₀, w x ≠ 0) :
    ∀ x ≥ ξ₀, 0 < w x := by
  intro x hx
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with hz | hneg
  · exact hw_ne x hx hz
  · obtain ⟨c, hc, hwc⟩ := intermediate_value_Icc hx hw_cont.neg.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (-w ξ₀) (-w x) from
        ⟨neg_nonpos.mpr hw_pos.le, neg_nonneg.mpr hneg.le⟩)
    exact hw_ne c hc.1 (neg_eq_zero.mp hwc)

/-- Uniqueness of classical Dafermos profiles (`IsDafermosProfile`) for `f ∈ C^1` and `ε > 0`.
The proof integrates the difference of the two equations via the first-integral functional
`F(ξ) = ε (u'(ξ) - v'(ξ)) - (f(u(ξ)) - f(v(ξ))) + ξ (u(ξ) - v(ξ))`, whose derivative is
`u(ξ) - v(ξ)` and whose limits at `±∞` vanish by exponential tail decay. -/
theorem eq_of_isDafermosProfile {f u v : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε)
    (hu : IsDafermosProfile f ε uL uR u) (hv : IsDafermosProfile f ε uL uR v) :
    u = v := by
  by_contra hne
  have hne_pt : ∃ ξ₀ : ℝ, u ξ₀ ≠ v ξ₀ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  suffices hle : ∀ u₁ v₁ : ℝ → ℝ,
      IsDafermosProfile f ε uL uR u₁ → IsDafermosProfile f ε uL uR v₁ →
      ¬ ∃ ξ₀ : ℝ, v₁ ξ₀ < u₁ ξ₀ by
    obtain ⟨ξ₀, hξ₀⟩ := hne_pt
    rcases lt_or_gt_of_ne hξ₀ with hlt | hgt
    · exact hle v u hv hu ⟨ξ₀, hlt⟩
    · exact hle u v hu hv ⟨ξ₀, hgt⟩
  clear hne hne_pt u v hu hv
  intro u v hu hv ⟨ξ₀, hξ₀⟩
  let F : ℝ → ℝ := fun ξ ↦
    ε * (deriv u ξ - deriv v ξ) - (f (u ξ) - f (v ξ)) + ξ * (u ξ - v ξ)
  have hF_deriv : ∀ ξ : ℝ, HasDerivAt F (u ξ - v ξ) ξ := by
    intro ξ
    have hu1 : HasDerivAt u (deriv u ξ) ξ := (hu.1.differentiable (by norm_num) ξ).hasDerivAt
    have hv1 : HasDerivAt v (deriv v ξ) ξ := (hv.1.differentiable (by norm_num) ξ).hasDerivAt
    have hu2 : HasDerivAt (deriv u) (iteratedDeriv 2 u ξ) ξ :=
      hasDerivAt_deriv_iteratedDeriv_two hu.1 ξ
    have hv2 : HasDerivAt (deriv v) (iteratedDeriv 2 v ξ) ξ :=
      hasDerivAt_deriv_iteratedDeriv_two hv.1 ξ
    have hfu : HasDerivAt f (deriv f (u ξ)) (u ξ) :=
      (hf.differentiable one_ne_zero (u ξ)).hasDerivAt
    have hfv : HasDerivAt f (deriv f (v ξ)) (v ξ) :=
      (hf.differentiable one_ne_zero (v ξ)).hasDerivAt
    have h1 := (hu2.sub hv2).const_mul ε
    have h2 := (hfu.comp ξ hu1).sub (hfv.comp ξ hv1)
    have h3 := (hasDerivAt_id ξ).mul (hu1.sub hv1)
    refine (((h1.sub h2).add h3).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · dsimp [F]
    · simp only [Pi.sub_apply, id_eq, one_mul]
      rw [mul_sub, hu.2.1 ξ, hv.2.1 ξ]
      ring
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun ξ ↦ (hF_deriv ξ).continuousAt
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have heq : F = fun ξ ↦ ε * (deriv u ξ - deriv v ξ) - (f (u ξ) - f (v ξ)) +
        (ξ * (u ξ - uR) - ξ * (v ξ - uR)) := funext fun ξ ↦ by dsimp [F]; ring
    rw [heq]
    have h1 : Tendsto (fun ξ ↦ ε * (deriv u ξ - deriv v ξ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_deriv_atTop_zero hf hε hu).sub (tendsto_deriv_atTop_zero hf hε hv))
    have h2 : Tendsto (fun ξ ↦ f (u ξ) - f (v ξ)) atTop (𝓝 0) := by
      simpa [sub_self] using (hf.continuous.continuousAt.tendsto.comp hu.2.2.2).sub
        (hf.continuous.continuousAt.tendsto.comp hv.2.2.2)
    have h3 : Tendsto (fun ξ ↦ ξ * (u ξ - uR) - ξ * (v ξ - uR)) atTop (𝓝 0) := by
      simpa using (tendsto_mul_sub_atTop_zero hf hε hu).sub (tendsto_mul_sub_atTop_zero hf hε hv)
    simpa using (h1.sub h2).add h3
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have heq : F = fun ξ ↦ ε * (deriv u ξ - deriv v ξ) - (f (u ξ) - f (v ξ)) +
        (ξ * (u ξ - uL) - ξ * (v ξ - uL)) := funext fun ξ ↦ by dsimp [F]; ring
    rw [heq]
    have h1 : Tendsto (fun ξ ↦ ε * (deriv u ξ - deriv v ξ)) atBot (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_deriv_atBot_zero hf hε hu).sub (tendsto_deriv_atBot_zero hf hε hv))
    have h2 : Tendsto (fun ξ ↦ f (u ξ) - f (v ξ)) atBot (𝓝 0) := by
      simpa [sub_self] using (hf.continuous.continuousAt.tendsto.comp hu.2.2.1).sub
        (hf.continuous.continuousAt.tendsto.comp hv.2.2.1)
    have h3 : Tendsto (fun ξ ↦ ξ * (u ξ - uL) - ξ * (v ξ - uL)) atBot (𝓝 0) := by
      simpa using (tendsto_mul_sub_atBot_zero hf hε hu).sub (tendsto_mul_sub_atBot_zero hf hε hv)
    simpa using (h1.sub h2).add h3
  have hw_cont : Continuous (fun ξ ↦ u ξ - v ξ) := hu.1.continuous.sub hv.1.continuous
  have hw_diff : Differentiable ℝ (fun ξ ↦ u ξ - v ξ) :=
    (hu.1.differentiable (by norm_num)).sub (hv.1.differentiable (by norm_num))
  have hw_pos0 : 0 < u ξ₀ - v ξ₀ := sub_pos.mpr hξ₀
  have hleft : 0 < F ξ₀ := by
    let A : Set ℝ := {x : ℝ | x ≤ ξ₀ ∧ u x = v x}
    by_cases hA : A.Nonempty
    · have hA_closed : IsClosed A :=
        isClosed_Iic.inter (isClosed_eq hu.1.continuous hv.1.continuous)
      have ha_mem : sSup A ∈ A := hA_closed.csSup_mem hA ⟨ξ₀, fun _ hx ↦ hx.1⟩
      set a := sSup A
      have ha_lt : a < ξ₀ := lt_of_le_of_ne ha_mem.1 fun h ↦ by
        rw [h] at ha_mem
        linarith [ha_mem.2]
      have hne_a : ∀ x ∈ Set.Ioc a ξ₀, u x - v x ≠ 0 := fun x hx hxz ↦ by
        have hxA : x ∈ A := ⟨hx.2, sub_eq_zero.mp hxz⟩
        have hle : x ≤ a := le_csSup ⟨ξ₀, fun _ hy ↦ hy.1⟩ hxA
        linarith [hx.1]
      have hpos_a : ∀ x ∈ Set.Ioc a ξ₀, 0 < u x - v x :=
        ivt_pos_on_Ioc hw_cont hw_pos0 hne_a
      have hFa : 0 ≤ F a := by
        have hd0 : 0 ≤ deriv (fun x ↦ u x - v x) a :=
          deriv_sub_nonneg_right ha_lt (hw_diff a) (sub_eq_zero.mpr ha_mem.2) hpos_a
        have hduv : deriv (fun x ↦ u x - v x) a = deriv u a - deriv v a :=
          deriv_sub (hu.1.differentiable (by norm_num) a) (hv.1.differentiable (by norm_num) a)
        have hFa_eq : F a = ε * (deriv u a - deriv v a) := by
          simp [F, ha_mem.2]
        rw [hFa_eq, ← hduv]
        exact mul_nonneg hε.le hd0
      have hF_mono : StrictMonoOn F (Set.Icc a ξ₀) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a ξ₀) hF_cont.continuousOn
          (fun x _ ↦ (hF_deriv x).hasDerivWithinAt) fun x hx ↦ ?_
        rw [interior_Icc] at hx
        exact hpos_a x ⟨hx.1, hx.2.le⟩
      exact hFa.trans_lt (hF_mono (left_mem_Icc.mpr ha_lt.le) (right_mem_Icc.mpr ha_lt.le) ha_lt)
    · have hne_all : ∀ x ≤ ξ₀, u x - v x ≠ 0 := fun x hx hxz ↦
        hA ⟨x, hx, sub_eq_zero.mp hxz⟩
      have hpos_all : ∀ x ≤ ξ₀, 0 < u x - v x :=
        ivt_pos_on_Iic hw_cont hw_pos0 hne_all
      have hF_mono : StrictMonoOn F (Set.Iic ξ₀) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic ξ₀) hF_cont.continuousOn
          (fun x _ ↦ (hF_deriv x).hasDerivWithinAt) fun x hx ↦ ?_
        rw [interior_Iic] at hx
        exact hpos_all x hx.le
      have hF1 : 0 ≤ F (ξ₀ - 1) := by
        refine le_of_tendsto hF_bot ?_
        filter_upwards [eventually_le_atBot (ξ₀ - 1)] with y hy
        exact hF_mono.monotoneOn (hy.trans (sub_one_lt ξ₀).le) (sub_one_lt ξ₀).le hy
      exact hF1.trans_lt (hF_mono (sub_one_lt ξ₀).le le_rfl (sub_one_lt ξ₀))
  have hright : F ξ₀ < 0 := by
    let B : Set ℝ := {x : ℝ | ξ₀ ≤ x ∧ u x = v x}
    by_cases hB : B.Nonempty
    · have hB_closed : IsClosed B :=
        isClosed_Ici.inter (isClosed_eq hu.1.continuous hv.1.continuous)
      have hb_mem : sInf B ∈ B := hB_closed.csInf_mem hB ⟨ξ₀, fun _ hx ↦ hx.1⟩
      set b := sInf B
      have hb_gt : ξ₀ < b := lt_of_le_of_ne hb_mem.1 fun h ↦ by
        rw [← h] at hb_mem
        linarith [hb_mem.2]
      have hne_b : ∀ x ∈ Set.Ico ξ₀ b, u x - v x ≠ 0 := fun x hx hxz ↦ by
        have hxB : x ∈ B := ⟨hx.1, sub_eq_zero.mp hxz⟩
        have hle : b ≤ x := csInf_le ⟨ξ₀, fun _ hy ↦ hy.1⟩ hxB
        linarith [hx.2]
      have hpos_b : ∀ x ∈ Set.Ico ξ₀ b, 0 < u x - v x :=
        ivt_pos_on_Ico hw_cont hw_pos0 hne_b
      have hFb : F b ≤ 0 := by
        have hd0 : deriv (fun x ↦ u x - v x) b ≤ 0 :=
          deriv_sub_nonpos_left hb_gt (hw_diff b) (sub_eq_zero.mpr hb_mem.2) hpos_b
        have hduv : deriv (fun x ↦ u x - v x) b = deriv u b - deriv v b :=
          deriv_sub (hu.1.differentiable (by norm_num) b) (hv.1.differentiable (by norm_num) b)
        have hFb_eq : F b = ε * (deriv u b - deriv v b) := by
          simp [F, hb_mem.2]
        rw [hFb_eq, ← hduv]
        exact mul_nonpos_of_nonneg_of_nonpos hε.le hd0
      have hF_mono : StrictMonoOn F (Set.Icc ξ₀ b) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ξ₀ b) hF_cont.continuousOn
          (fun x _ ↦ (hF_deriv x).hasDerivWithinAt) fun x hx ↦ ?_
        rw [interior_Icc] at hx
        exact hpos_b x ⟨hx.1.le, hx.2⟩
      exact (hF_mono (left_mem_Icc.mpr hb_gt.le) (right_mem_Icc.mpr hb_gt.le) hb_gt).trans_le hFb
    · have hne_all : ∀ x ≥ ξ₀, u x - v x ≠ 0 := fun x hx hxz ↦
        hB ⟨x, hx, sub_eq_zero.mp hxz⟩
      have hpos_all : ∀ x ≥ ξ₀, 0 < u x - v x :=
        ivt_pos_on_Ici hw_cont hw_pos0 hne_all
      have hF_mono : StrictMonoOn F (Set.Ici ξ₀) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici ξ₀) hF_cont.continuousOn
          (fun x _ ↦ (hF_deriv x).hasDerivWithinAt) fun x hx ↦ ?_
        rw [interior_Ici] at hx
        exact hpos_all x hx.le
      have hF1 : F (ξ₀ + 1) ≤ 0 := by
        refine ge_of_tendsto hF_top ?_
        filter_upwards [eventually_ge_atTop (ξ₀ + 1)] with y hy
        exact hF_mono.monotoneOn (lt_add_one ξ₀).le (le_trans (lt_add_one ξ₀).le hy) hy
      exact (hF_mono le_rfl (lt_add_one ξ₀).le (lt_add_one ξ₀)).trans_le hF1
  linarith

/-! ### Corollary: uniqueness under the viscous wave fan profile criterion -/

/-- Almost-everywhere uniqueness of Riemann profiles satisfying the viscous wave fan profile
criterion for `f ∈ C^1`. -/
theorem unique_ae_of_satisfiesViscousWaveFanCriterion {f u₁ u₂ : ℝ → ℝ} {uL uR : ℝ}
    (hf : ContDiff ℝ 1 f)
    (h₁ : SatisfiesViscousWaveFanCriterion f uL uR u₁)
    (h₂ : SatisfiesViscousWaveFanCriterion f uL uR u₂) :
    u₁ =ᵐ[volume] u₂ := by
  rcases h₁ with ⟨hloc₁, w₁, hw₁_sol, hw₁_lim⟩
  rcases h₂ with ⟨hloc₂, w₂, hw₂_sol, hw₂_lim⟩
  have hae_Ioc : ∀ a b : ℝ, a ≤ b → u₁ =ᵐ[volume.restrict (Set.Ioc a b)] u₂ := by
    intro a b hab
    have hint₁ : IntegrableOn u₁ (Set.Ioc a b) volume :=
      (hloc₁.integrableOn_isCompact isCompact_uIcc).mono_set
        (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self)
    have hint₂ : IntegrableOn u₂ (Set.Ioc a b) volume :=
      (hloc₂.integrableOn_isCompact isCompact_uIcc).mono_set
        (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self)
    have hint_diff : IntervalIntegrable (fun ξ ↦ |u₁ ξ - u₂ ξ|) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hint₁.sub hint₂).abs
    have hle_zero : ∫ ξ in a..b, |u₁ ξ - u₂ ξ| ≤ 0 := by
      have hlim : Tendsto (fun ε ↦ (∫ ξ in a..b, |w₁ ε ξ - u₁ ξ|) +
          ∫ ξ in a..b, |w₂ ε ξ - u₂ ξ|) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa using (hw₁_lim a b hab).add (hw₂_lim a b hab)
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have heq : w₁ ε = w₂ ε :=
        eq_of_isDafermosProfile hf hε (hw₁_sol ε hε) (hw₂_sol ε hε)
      have hint_w : IntegrableOn (w₁ ε) (Set.Ioc a b) volume :=
        (hw₁_sol ε hε).1.continuous.integrableOn_Ioc
      have hint_w1 : IntervalIntegrable (fun ξ ↦ |w₁ ε ξ - u₁ ξ|) volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hint_w.sub hint₁).abs
      have hint_w2 : IntervalIntegrable (fun ξ ↦ |w₂ ε ξ - u₂ ξ|) volume a b := by
        rw [← heq]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hint_w.sub hint₂).abs
      calc
        ∫ ξ in a..b, |u₁ ξ - u₂ ξ|
            ≤ ∫ ξ in a..b, (|w₁ ε ξ - u₁ ξ| + |w₂ ε ξ - u₂ ξ|) := by
          refine intervalIntegral.integral_mono_on hab hint_diff (hint_w1.add hint_w2)
            fun ξ _ ↦ ?_
          rw [← heq]
          calc
            |u₁ ξ - u₂ ξ| = |(u₁ ξ - w₁ ε ξ) + (w₁ ε ξ - u₂ ξ)| := by ring_nf
            _ ≤ |u₁ ξ - w₁ ε ξ| + |w₁ ε ξ - u₂ ξ| := abs_add_le _ _
            _ = |w₁ ε ξ - u₁ ξ| + |w₁ ε ξ - u₂ ξ| := by rw [abs_sub_comm]
        _ = (∫ ξ in a..b, |w₁ ε ξ - u₁ ξ|) + ∫ ξ in a..b, |w₂ ε ξ - u₂ ξ| :=
          intervalIntegral.integral_add hint_w1 hint_w2
    have hnonneg : 0 ≤ ∫ ξ in a..b, |u₁ ξ - u₂ ξ| :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
    have hzero : ∫ ξ in Set.Ioc a b, |u₁ ξ - u₂ ξ| = 0 := by
      rw [← intervalIntegral.integral_of_le hab]
      exact le_antisymm hle_zero hnonneg
    have hint_abs : IntegrableOn (fun ξ ↦ |u₁ ξ - u₂ ξ|) (Set.Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint_diff
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hint_abs).mp hzero
    filter_upwards [hae0] with ξ hξ
    exact sub_eq_zero.mp (abs_eq_zero.mp hξ)
  rw [EventuallyEq, ae_iff]
  have hcov : {ξ : ℝ | ¬ u₁ ξ = u₂ ξ} ⊆ ⋃ n : ℕ, (Set.Ioc (-(n : ℝ)) n ∩ {ξ | ¬ u₁ ξ = u₂ ξ}) := by
    intro ξ hξ
    obtain ⟨n, hn⟩ := exists_nat_gt |ξ|
    refine mem_iUnion.mpr ⟨n, ⟨?_, ?_⟩, hξ⟩
    · linarith [neg_abs_le ξ]
    · exact (le_abs_self ξ).trans_lt hn |>.le
  refine measure_mono_null hcov (measure_iUnion_null fun n ↦ ?_)
  have hn := hae_Ioc (-(n : ℝ)) n (by linarith)
  rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hn
  rwa [inter_comm]

/-! ### Remark 1: convexity near endpoints and concave-flux uniqueness -/

private theorem iteratedDeriv_two_nonneg_of_isLocalMin {ψ : ℝ → ℝ} {ξ₀ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hmin : IsLocalMin ψ ξ₀) :
    0 ≤ iteratedDeriv 2 ψ ξ₀ := by
  by_contra hlt
  push Not at hlt
  have hderiv0 : deriv ψ ξ₀ = 0 := hmin.deriv_eq_zero
  have hd2 := hasDerivAt_deriv_iteratedDeriv_two hψ ξ₀
  have hslope : Tendsto (fun x ↦ (deriv ψ x - deriv ψ ξ₀) / (x - ξ₀))
      (nhdsWithin ξ₀ (Set.Ioi ξ₀)) (𝓝 (iteratedDeriv 2 ψ ξ₀)) := by
    refine (hd2.tendsto_slope.mono_left (nhdsGT_le_nhdsNE ξ₀)).congr fun x ↦ ?_
    rw [slope_def_field]
  have hev_neg : ∀ᶠ x in nhdsWithin ξ₀ (Set.Ioi ξ₀),
      (deriv ψ x - deriv ψ ξ₀) / (x - ξ₀) < 0 :=
    hslope.eventually (gt_mem_nhds hlt)
  obtain ⟨r, hr_pos, hr_mem⟩ := Metric.eventually_nhds_iff.mp hmin
  obtain ⟨s, hs_pos, hs_mem⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_neg)
  let δ := min r s / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hr_pos hs_pos)
  have hneg_on : ∀ x ∈ Set.Ioc ξ₀ (ξ₀ + δ), deriv ψ x < 0 := by
    intro x hx
    have hlt_s : dist x ξ₀ < s := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      have hle_δ : x - ξ₀ ≤ δ := by linarith [hx.2]
      dsimp [δ] at hle_δ
      linarith [min_le_right r s, hs_pos]
    have hq := hs_mem hlt_s hx.1
    rw [hderiv0, sub_zero] at hq
    exact (div_neg_iff.mp hq).elim
      (fun h ↦ absurd (sub_pos.mpr hx.1) h.2.not_gt) (fun h ↦ h.1)
  have hcont_ψ : ContinuousOn ψ (Set.Icc ξ₀ (ξ₀ + δ)) := hψ.continuous.continuousOn
  have hdiff_ψ : ∀ x ∈ Set.Ioo ξ₀ (ξ₀ + δ), HasDerivAt ψ (deriv ψ x) x :=
    fun x _ ↦ (hψ.differentiable (by norm_num) x).hasDerivAt
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) (lt_add_of_pos_right ξ₀ hδ_pos)
    hcont_ψ hdiff_ψ
  have hc_neg : deriv ψ c < 0 := hneg_on c ⟨hc.1, hc.2.le⟩
  have hψ_lt : ψ (ξ₀ + δ) < ψ ξ₀ := by
    have hnum : ψ (ξ₀ + δ) - ψ ξ₀ = deriv ψ c * ((ξ₀ + δ) - ξ₀) := by
      rw [hmv, div_mul_cancel₀ _ (sub_ne_zero.mpr (lt_add_of_pos_right ξ₀ hδ_pos).ne')]
    linarith [mul_neg_of_neg_of_pos hc_neg (by linarith : 0 < (ξ₀ + δ) - ξ₀)]
  have hmem_ball : dist (ξ₀ + δ) ξ₀ < r := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    dsimp [δ]
    linarith [min_le_left r s, hr_pos]
  exact absurd (hr_mem hmem_ball) hψ_lt.not_ge

private theorem sliding_deriv_f_lt_at_localMin {f u v : ℝ → ℝ} {ε lam ξ₀ : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hv_pos : 0 < deriv v ξ₀)
    (hu_ode : ∀ ξ, ε * iteratedDeriv 2 u ξ = (deriv f (u ξ) - ξ) * deriv u ξ)
    (hv_ode : ∀ ξ, ε * iteratedDeriv 2 v ξ = (deriv f (v ξ) - ξ) * deriv v ξ)
    (hmin : IsLocalMin (fun ξ ↦ u (ξ + lam) - v ξ) ξ₀) :
    deriv f (v ξ₀) < deriv f (u (ξ₀ + lam)) := by
  let ψ : ℝ → ℝ := fun ξ ↦ u (ξ + lam) - v ξ
  have hu_shift : ContDiff ℝ 2 (fun ξ ↦ u (ξ + lam)) :=
    hu.comp (contDiff_id.add contDiff_const)
  have hψ_c2 : ContDiff ℝ 2 ψ := hu_shift.sub hv
  have hd1 : deriv ψ ξ₀ = 0 := hmin.deriv_eq_zero
  have hd2 : 0 ≤ iteratedDeriv 2 ψ ξ₀ := iteratedDeriv_two_nonneg_of_isLocalMin hψ_c2 hmin
  have hd_shift1 : deriv (fun ξ ↦ u (ξ + lam)) ξ₀ = deriv u (ξ₀ + lam) := by
    rw [deriv_comp_add_const]
  have hd_shift2 : iteratedDeriv 2 (fun ξ ↦ u (ξ + lam)) ξ₀ = iteratedDeriv 2 u (ξ₀ + lam) := by
    rw [iteratedDeriv_comp_add_const]
  have hd1_eq : deriv u (ξ₀ + lam) = deriv v ξ₀ := by
    have hsub : deriv ψ ξ₀ = deriv (fun ξ ↦ u (ξ + lam)) ξ₀ - deriv v ξ₀ :=
      deriv_sub (hu_shift.differentiable (by norm_num) ξ₀) (hv.differentiable (by norm_num) ξ₀)
    rw [hd1, hd_shift1] at hsub
    linarith
  have hd2_eq : iteratedDeriv 2 ψ ξ₀ = iteratedDeriv 2 u (ξ₀ + lam) - iteratedDeriv 2 v ξ₀ := by
    rw [show ψ = (fun ξ ↦ u (ξ + lam)) - v from rfl,
      iteratedDeriv_sub hu_shift.contDiffAt hv.contDiffAt, hd_shift2]
  have hineq1 : 0 ≤ ε * iteratedDeriv 2 ψ ξ₀ := mul_nonneg hε.le hd2
  have hineq2 : ε * iteratedDeriv 2 ψ ξ₀ =
      ((deriv f (u (ξ₀ + lam)) - (ξ₀ + lam)) * deriv u (ξ₀ + lam)) -
        (deriv f (v ξ₀) - ξ₀) * deriv v ξ₀ := by
    rw [hd2_eq, mul_sub, hu_ode (ξ₀ + lam), hv_ode ξ₀]
  have hineq3 : ((deriv f (u (ξ₀ + lam)) - (ξ₀ + lam)) * deriv u (ξ₀ + lam)) -
      (deriv f (v ξ₀) - ξ₀) * deriv v ξ₀ <
      (deriv f (u (ξ₀ + lam)) - deriv f (v ξ₀)) * deriv v ξ₀ := by
    rw [hd1_eq]
    nlinarith
  have hprod : 0 < (deriv f (u (ξ₀ + lam)) - deriv f (v ξ₀)) * deriv v ξ₀ :=
    lt_of_le_of_lt hineq1 (hineq2 ▸ hineq3)
  exact sub_pos.mp (pos_of_mul_pos_left hprod hv_pos.le)

private theorem exists_localMin_neg_of_tendsto_zero {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ)
    (hψ_bot : Tendsto ψ atBot (𝓝 0)) (hψ_top : Tendsto ψ atTop (𝓝 0))
    {ξ₁ : ℝ} (hξ₁ : ψ ξ₁ < 0) :
    ∃ ξ₀ : ℝ, IsLocalMin ψ ξ₀ ∧ ψ ξ₀ < 0 := by
  have hhalf : ψ ξ₁ / 2 < 0 := by linarith
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.mp (hψ_bot.eventually (lt_mem_nhds hhalf))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hψ_top.eventually (lt_mem_nhds hhalf))
  let R := max (max (-R₁) R₂) (|ξ₁| + 1)
  have hR_le : -R ≤ R := by
    linarith [abs_nonneg ξ₁, le_max_right (max (-R₁) R₂) (|ξ₁| + 1)]
  obtain ⟨ξ₀, _, hmin_on⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR_le)
    hψ_cont.continuousOn
  have hξ₁_in : ξ₁ ∈ Set.Icc (-R) R :=
    ⟨by linarith [neg_abs_le ξ₁, le_max_right (max (-R₁) R₂) (|ξ₁| + 1)],
     by linarith [le_abs_self ξ₁, le_max_right (max (-R₁) R₂) (|ξ₁| + 1)]⟩
  have hξ₀_lt : ψ ξ₀ < 0 := (hmin_on hξ₁_in).trans_lt hξ₁
  have hglobal : IsMinOn ψ Set.univ ξ₀ := by
    intro x _
    by_cases hx : x ∈ Set.Icc (-R) R
    · exact hmin_on hx
    · have hx_out : x < -R ∨ R < x := by
        by_contra hn
        push Not at hn
        exact hx ⟨hn.1, hn.2⟩
      rcases hx_out with hxl | hxr
      · have h1 := hR₁ x
          (by linarith [le_max_left (-R₁) R₂, le_max_left (max (-R₁) R₂) (|ξ₁| + 1)])
        exact (hmin_on hξ₁_in).trans (by linarith [hξ₁, h1])
      · have h2 := hR₂ x
          (by linarith [le_max_right (-R₁) R₂, le_max_left (max (-R₁) R₂) (|ξ₁| + 1)])
        exact (hmin_on hξ₁_in).trans (by linarith [hξ₁, h2])
  exact ⟨ξ₀, hglobal.isLocalMin Filter.univ_mem, hξ₀_lt⟩

/-- Uniqueness of `IsDafermosProfileOn` solutions for `uL < uR` when `f'` is continuous on
`(uL, uR)` and monotone on neighborhoods of `uL` and `uR`. -/
theorem eq_of_isDafermosProfileOn_monotoneDerivNear {f u v : ℝ → ℝ} {ε uL uR δ : ℝ}
    (hε : 0 < ε) (hlt : uL < uR) (hδ : 0 < δ)
    (hf' : ContinuousOn (deriv f) (Set.Ioo uL uR))
    (hmonoL : MonotoneOn (deriv f) (Set.Ioo uL (min uR (uL + δ))))
    (hmonoR : MonotoneOn (deriv f) (Set.Ioo (max uL (uR - δ)) uR))
    (hu : IsDafermosProfileOn f ε uL uR u) (hv : IsDafermosProfileOn f ε uL uR v) :
    u = v := by
  suffices hle : ∀ u₁ v₁ : ℝ → ℝ,
      IsDafermosProfileOn f ε uL uR u₁ → IsDafermosProfileOn f ε uL uR v₁ →
      ∀ ξ : ℝ, v₁ ξ ≤ u₁ ξ by
    exact funext fun ξ ↦ le_antisymm (hle v u hv hu ξ) (hle u v hu hv ξ)
  clear u v hu hv
  intro u v hu hv
  have hu_mono : StrictMono u := strictMono_of_isDafermosProfileOn_lt hf' hε hlt hu
  have hv_pos : ∀ ξ, 0 < deriv v ξ := deriv_pos_of_isDafermosProfileOn_lt hf' hε hlt hv
  have hu_mem : ∀ ξ, u ξ ∈ Set.Ioo uL uR := by
    simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hu.2.2.2.2
  have hv_mem : ∀ ξ, v ξ ∈ Set.Ioo uL uR := by
    simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hv.2.2.2.2
  have hL_lt : uL < min uR (uL + δ) := lt_min hlt (lt_add_of_pos_right uL hδ)
  have hR_lt : max uL (uR - δ) < uR := max_lt hlt (sub_lt_self uR hδ)
  obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp (hv.2.2.1.eventually (gt_mem_nhds hL_lt))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    ((hu.2.2.2.1.eventually (lt_mem_nhds hR_lt)).and (hv.2.2.2.1.eventually (lt_mem_nhds hR_lt)))
  let M : ℝ := max (max (-M₁) M₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hleft_M : ∀ ξ ≤ -M, v ξ < min uR (uL + δ) := fun ξ hξ ↦
    hM₁ ξ (by linarith [le_max_left (-M₁) M₂, le_max_left (max (-M₁) M₂) 1])
  have hright_M : ∀ ξ ≥ M, max uL (uR - δ) < u ξ ∧ max uL (uR - δ) < v ξ := fun ξ hξ ↦
    hM₂ ξ (by linarith [le_max_right (-M₁) M₂, le_max_left (max (-M₁) M₂) 1])
  have h_extend : ∀ lam : ℝ, 0 < lam →
      (∀ ξ ∈ Set.Icc (-M) M, 0 < u (ξ + lam) - v ξ) →
      ∀ ξ : ℝ, 0 < u (ξ + lam) - v ξ := by
    intro lam hlam hIcc
    let ψ : ℝ → ℝ := fun ξ ↦ u (ξ + lam) - v ξ
    have hψ_cont : Continuous ψ :=
      (hu.1.continuous.comp (continuous_id.add continuous_const)).sub hv.1.continuous
    have hψ_top : Tendsto ψ atTop (𝓝 0) := by
      simpa [sub_self] using (hu.2.2.2.1.comp
        (tendsto_id.atTop_add tendsto_const_nhds)).sub hv.2.2.2.1
    have hψ_bot : Tendsto ψ atBot (𝓝 0) := by
      simpa [sub_self] using (hu.2.2.1.comp
        (tendsto_id.atBot_add tendsto_const_nhds)).sub hv.2.2.1
    have hno_min : ∀ ξ₀ : ℝ, IsLocalMin ψ ξ₀ → ¬ ψ ξ₀ ≤ 0 := by
      intro ξ₀ hmin hle0
      have hderiv_lt : deriv f (v ξ₀) < deriv f (u (ξ₀ + lam)) :=
        sliding_deriv_f_lt_at_localMin hε hlam hu.1 hv.1 (hv_pos ξ₀) hu.2.1 hv.2.1 hmin
      have hle_uv : u (ξ₀ + lam) ≤ v ξ₀ := sub_nonpos.mp hle0
      have hnot_Icc : ξ₀ ∉ Set.Icc (-M) M := fun hm ↦ (hIcc ξ₀ hm).not_ge hle0
      rcases lt_or_ge ξ₀ (-M) with hltM | hgeM
      · have hv_in : v ξ₀ ∈ Set.Ioo uL (min uR (uL + δ)) :=
          ⟨(hv_mem ξ₀).1, hleft_M ξ₀ hltM.le⟩
        have hu_in : u (ξ₀ + lam) ∈ Set.Ioo uL (min uR (uL + δ)) :=
          ⟨(hu_mem (ξ₀ + lam)).1, hle_uv.trans_lt hv_in.2⟩
        exact absurd (hmonoL hu_in hv_in hle_uv) hderiv_lt.not_ge
      · have hgtM : M < ξ₀ := by
          by_contra hleM
          exact hnot_Icc ⟨hgeM, le_of_not_gt hleM⟩
        have hR := hright_M ξ₀ hgtM.le
        have hv_in : v ξ₀ ∈ Set.Ioo (max uL (uR - δ)) uR := ⟨hR.2, (hv_mem ξ₀).2⟩
        have hu_in : u (ξ₀ + lam) ∈ Set.Ioo (max uL (uR - δ)) uR :=
          ⟨hR.1.trans (hu_mono (by linarith : ξ₀ < ξ₀ + lam)), (hu_mem (ξ₀ + lam)).2⟩
        exact absurd (hmonoR hu_in hv_in hle_uv) hderiv_lt.not_ge
    by_contra hnot
    push Not at hnot
    obtain ⟨ξ₁, hξ₁⟩ := hnot
    rcases eq_or_lt_of_le hξ₁ with hzero | hneg
    · by_cases hneg_ex : ∃ ξ₂ : ℝ, ψ ξ₂ < 0
      · obtain ⟨ξ₂, hξ₂⟩ := hneg_ex
        obtain ⟨ξ₀, hmin₀, hlt₀⟩ :=
          exists_localMin_neg_of_tendsto_zero hψ_cont hψ_bot hψ_top hξ₂
        exact hno_min ξ₀ hmin₀ hlt₀.le
      · push Not at hneg_ex
        have hglobal1 : IsMinOn ψ Set.univ ξ₁ := fun x _ ↦ by
          change ψ ξ₁ ≤ ψ x
          dsimp [ψ] at hzero ⊢
          rw [hzero]
          exact hneg_ex x
        exact hno_min ξ₁ (hglobal1.isLocalMin Filter.univ_mem) hξ₁
    · obtain ⟨ξ₀, hmin₀, hlt₀⟩ :=
        exists_localMin_neg_of_tendsto_zero hψ_cont hψ_bot hψ_top hneg
      exact hno_min ξ₀ hmin₀ hlt₀.le
  have hvM_lt : v M < uR := (hv_mem M).2
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hu.2.2.2.1.eventually (lt_mem_nhds hvM_lt))
  let Lam := max (L + M) 1
  have hLam_pos : 0 < Lam := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hLam_Icc : ∀ ξ ∈ Set.Icc (-M) M, 0 < u (ξ + Lam) - v ξ := by
    intro ξ hξ
    have hv_le : v ξ ≤ v M := (strictMono_of_isDafermosProfileOn_lt hf' hε hlt hv).monotone hξ.2
    have hu_ge : u (-M + Lam) ≤ u (ξ + Lam) := hu_mono.monotone (by linarith [hξ.1])
    have huL_gt : v M < u (-M + Lam) := hL (-M + Lam) (by linarith [le_max_left (L + M) 1])
    linarith
  have hLam_all : ∀ ξ : ℝ, 0 < u (ξ + Lam) - v ξ := h_extend Lam hLam_pos hLam_Icc
  let S : Set ℝ := {lam : ℝ | lam ∈ Set.Ioc 0 Lam ∧ ∀ ξ : ℝ, v ξ ≤ u (ξ + lam)}
  have hS_ne : S.Nonempty := ⟨Lam, ⟨hLam_pos, le_rfl⟩, fun ξ ↦ (sub_pos.mp (hLam_all ξ)).le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1.le⟩
  let lam0 := sInf S
  have hlam0_nonneg : 0 ≤ lam0 := le_csInf hS_ne fun _ h ↦ h.1.1.le
  have hlam0_le : ∀ ξ : ℝ, v ξ ≤ u (ξ + lam0) := by
    obtain ⟨seq, _, hseq_lim, hseq_mem⟩ := exists_seq_tendsto_sInf hS_ne hS_bdd
    intro ξ
    have htend : Tendsto (fun n : ℕ ↦ u (ξ + seq n)) atTop (𝓝 (u (ξ + lam0))) :=
      (hu.1.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.add hseq_lim))
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ (hseq_mem n).2 ξ)
  have hlam0_eq : lam0 = 0 := by
    by_contra hne0
    have hlam0_pos : 0 < lam0 := lt_of_le_of_ne hlam0_nonneg (Ne.symm hne0)
    let ψ₀ : ℝ → ℝ := fun ξ ↦ u (ξ + lam0) - v ξ
    have hψ₀_cont : Continuous ψ₀ :=
      (hu.1.continuous.comp (continuous_id.add continuous_const)).sub hv.1.continuous
    obtain ⟨ξ₀, _, hξ₀_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by linarith [hM_pos] : -M ≤ M)) hψ₀_cont.continuousOn
    have hξ₀_nonneg : 0 ≤ ψ₀ ξ₀ := sub_nonneg.mpr (hlam0_le ξ₀)
    rcases eq_or_lt_of_le hξ₀_nonneg with hzero | hpos
    · have hglobal : IsMinOn ψ₀ Set.univ ξ₀ := fun ξ _ ↦ by
        change ψ₀ ξ₀ ≤ ψ₀ ξ
        rw [← hzero]
        exact sub_nonneg.mpr (hlam0_le ξ)
      have hlt_deriv := sliding_deriv_f_lt_at_localMin hε hlam0_pos hu.1 hv.1 (hv_pos ξ₀)
        hu.2.1 hv.2.1 (hglobal.isLocalMin Filter.univ_mem)
      have heq_uv : u (ξ₀ + lam0) = v ξ₀ := sub_eq_zero.mp hzero.symm
      rw [heq_uv] at hlt_deriv
      exact (lt_irrefl _ hlt_deriv)
    · have huc : UniformContinuousOn u (Set.Icc (-M) (M + lam0)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hu.1.continuous.continuousOn
      obtain ⟨d, hd_pos, hd⟩ := Metric.uniformContinuousOn_iff.mp huc (ψ₀ ξ₀ / 2) (half_pos hpos)
      let δ' : ℝ := min (lam0 / 2) (d / 2)
      have hδ'_pos : 0 < δ' := lt_min (half_pos hlam0_pos) (half_pos hd_pos)
      let lam' : ℝ := lam0 - δ'
      have hlam'_pos : 0 < lam' := by linarith [min_le_left (lam0 / 2) (d / 2)]
      have hlam'_lt : lam' < lam0 := by linarith
      have hlam'_le_Lam : lam' ≤ Lam := by
        have hlam0_le_Lam : lam0 ≤ Lam := csInf_le hS_bdd ⟨⟨hLam_pos, le_rfl⟩,
          fun ξ ↦ (sub_pos.mp (hLam_all ξ)).le⟩
        linarith
      have hIcc' : ∀ ξ ∈ Set.Icc (-M) M, 0 < u (ξ + lam') - v ξ := by
        intro ξ hξ
        have hm1 : ξ + lam' ∈ Set.Icc (-M) (M + lam0) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        have hm2 : ξ + lam0 ∈ Set.Icc (-M) (M + lam0) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        have hdist : dist (ξ + lam') (ξ + lam0) < d := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          linarith [min_le_right (lam0 / 2) (d / 2)]
        have hud := hd (ξ + lam') hm1 (ξ + lam0) hm2 hdist
        rw [Real.dist_eq, abs_lt] at hud
        have hψ₀_ge : ψ₀ ξ₀ ≤ u (ξ + lam0) - v ξ := hξ₀_min hξ
        linarith [hud.1]
      have hall' : ∀ ξ : ℝ, 0 < u (ξ + lam') - v ξ := h_extend lam' hlam'_pos hIcc'
      have hlam'_mem : lam' ∈ S := ⟨⟨hlam'_pos, hlam'_le_Lam⟩, fun ξ ↦ (sub_pos.mp (hall' ξ)).le⟩
      exact absurd (csInf_le hS_bdd hlam'_mem) hlam'_lt.not_ge
  intro ξ
  simpa [hlam0_eq] using hlam0_le ξ

/-- Uniqueness of `IsDafermosProfileOn` solutions for `uL < uR` when `f` is `C^1` on `(uL, uR)`
and convex on neighborhoods of `uL` and `uR`. -/
theorem eq_of_isDafermosProfileOn_convexNear {f u v : ℝ → ℝ} {ε uL uR δ : ℝ}
    (hε : 0 < ε) (hlt : uL < uR) (hδ : 0 < δ)
    (hf' : ContinuousOn (deriv f) (Set.Ioo uL uR))
    (hf_deriv : ∀ y ∈ Set.Ioo uL uR, HasDerivAt f (deriv f y) y)
    (hconvL : ConvexOn ℝ (Set.Ioo uL (min uR (uL + δ))) f)
    (hconvR : ConvexOn ℝ (Set.Ioo (max uL (uR - δ)) uR) f)
    (hu : IsDafermosProfileOn f ε uL uR u) (hv : IsDafermosProfileOn f ε uL uR v) :
    u = v := by
  have hmonoL : MonotoneOn (deriv f) (Set.Ioo uL (min uR (uL + δ))) :=
    hconvL.monotoneOn_deriv fun y hy ↦
      (hf_deriv y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩).differentiableAt
  have hmonoR : MonotoneOn (deriv f) (Set.Ioo (max uL (uR - δ)) uR) :=
    hconvR.monotoneOn_deriv fun y hy ↦
      (hf_deriv y ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩).differentiableAt
  exact eq_of_isDafermosProfileOn_monotoneDerivNear hε hlt hδ hf' hmonoL hmonoR hu hv

/-- Uniqueness of `IsDafermosProfileOn` solutions for `uR < uL` when `f'` is continuous and
antitone on `(uR, uL)`. -/
theorem eq_of_isDafermosProfileOn_antitoneDeriv {f u v : ℝ → ℝ} {ε uL uR : ℝ}
    (hε : 0 < ε) (hgt : uR < uL)
    (hf' : ContinuousOn (deriv f) (Set.Ioo uR uL))
    (hanti : AntitoneOn (deriv f) (Set.Ioo uR uL))
    (hu : IsDafermosProfileOn f ε uL uR u) (hv : IsDafermosProfileOn f ε uL uR v) :
    u = v := by
  suffices hle : ∀ u₁ v₁ : ℝ → ℝ,
      IsDafermosProfileOn f ε uL uR u₁ → IsDafermosProfileOn f ε uL uR v₁ →
      ∀ ξ : ℝ, u₁ ξ ≤ v₁ ξ by
    exact funext fun ξ ↦ le_antisymm (hle u v hu hv ξ) (hle v u hv hu ξ)
  clear u v hu hv
  intro u v hu hv
  by_contra hnot
  push Not at hnot
  obtain ⟨ξ₁, hξ₁⟩ := hnot
  have hu_mem : ∀ ξ, u ξ ∈ Set.Ioo uR uL := by
    simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hu.2.2.2.2
  have hv_mem : ∀ ξ, v ξ ∈ Set.Ioo uR uL := by
    simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hv.2.2.2.2
  have hv_neg : ∀ ξ, deriv v ξ < 0 := deriv_neg_of_isDafermosProfileOn_gt hf' hε hgt hv
  let ψ : ℝ → ℝ := fun ξ ↦ u ξ - v ξ
  have hψ_c2 : ContDiff ℝ 2 ψ := hu.1.sub hv.1
  have hψ_bot : Tendsto ψ atBot (𝓝 0) := by
    simpa [sub_self] using hu.2.2.1.sub hv.2.2.1
  have hψ_top : Tendsto ψ atTop (𝓝 0) := by
    simpa [sub_self] using hu.2.2.2.1.sub hv.2.2.2.1
  obtain ⟨ξ₀, hmin₀, hneg₀⟩ := exists_localMin_neg_of_tendsto_zero (ψ := fun x ↦ -ψ x)
    hψ_c2.continuous.neg (by simpa using hψ_bot.neg) (by simpa using hψ_top.neg)
    (by simpa [ψ] using sub_pos.mpr hξ₁)
  have hψ₀_pos : 0 < ψ ξ₀ := neg_lt_zero.mp hneg₀
  have hdψ₀ : deriv ψ ξ₀ = 0 := by
    have h0 : deriv (-ψ) ξ₀ = 0 := hmin₀.deriv_eq_zero
    rw [deriv.neg] at h0; linarith
  let g : ℝ → ℝ := fun s ↦ (deriv f (u s) - s) / ε
  have hg_cont : Continuous g :=
    ((hf'.comp_continuous hu.1.continuous hu_mem).sub continuous_id).div_const ε
  let E : ℝ → ℝ := fun ξ ↦ Real.exp (-(∫ s in ξ₀..ξ, g s))
  let W : ℝ → ℝ := fun ξ ↦ E ξ * deriv ψ ξ
  have hW_deriv : ∀ ξ : ℝ,
      HasDerivAt W (E ξ / ε * ((deriv f (u ξ) - deriv f (v ξ)) * deriv v ξ)) ξ := by
    intro ξ
    have hint_d : HasDerivAt (fun x ↦ ∫ s in ξ₀..x, g s) (g ξ) ξ :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable ξ₀ ξ)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hE_d : HasDerivAt E (-g ξ * E ξ) ξ := by simpa [E, mul_comm] using hint_d.neg.exp
    have hdψ_eq : deriv ψ ξ = deriv u ξ - deriv v ξ :=
      deriv_sub (hu.1.differentiable (by norm_num) ξ) (hv.1.differentiable (by norm_num) ξ)
    have hd2ψ_eq : iteratedDeriv 2 ψ ξ = iteratedDeriv 2 u ξ - iteratedDeriv 2 v ξ :=
      iteratedDeriv_sub hu.1.contDiffAt hv.1.contDiffAt
    refine (hE_d.mul (hasDerivAt_deriv_iteratedDeriv_two hψ_c2 ξ)).congr_deriv ?_
    have hε0 : ε ≠ 0 := hε.ne'
    dsimp [g]; rw [hdψ_eq, hd2ψ_eq]; field_simp [hε0]
    linear_combination E ξ * hu.2.1 ξ - E ξ * hv.2.1 ξ
  have hW_diff : Differentiable ℝ W := fun ξ ↦ (hW_deriv ξ).differentiableAt
  have hψ_mono : ∀ D : Set ℝ, Convex ℝ D → ξ₀ ∈ D → (∀ x ∈ D, ξ₀ ≤ x) →
      (∀ x ∈ interior D, 0 ≤ ψ x) → MonotoneOn ψ D := by
    intro D hD hξ₀ hge hpos
    have hW_mono : MonotoneOn W D := monotoneOn_of_deriv_nonneg hD hW_diff.continuous.continuousOn
      hW_diff.differentiableOn fun x hx ↦ by
        rw [(hW_deriv x).deriv]
        have hdf := hanti (hv_mem x) (hu_mem x) (sub_nonneg.mp (hpos x hx))
        exact mul_nonneg (div_nonneg (Real.exp_pos _).le hε.le)
          (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hdf) (hv_neg x).le)
    refine monotoneOn_of_deriv_nonneg hD hψ_c2.continuous.continuousOn
      (hψ_c2.differentiable (by norm_num)).differentiableOn fun x hx ↦ ?_
    have hWx : 0 ≤ W x := by
      simpa [W, hdψ₀] using hW_mono hξ₀ (interior_subset hx) (hge x (interior_subset hx))
    exact nonneg_of_mul_nonneg_right hWx (Real.exp_pos _)
  let B : Set ℝ := Set.Ici ξ₀ ∩ {x : ℝ | ψ x ≤ 0}
  by_cases hB : B.Nonempty
  · have hB_closed : IsClosed B :=
      isClosed_Ici.inter (isClosed_le hψ_c2.continuous continuous_const)
    have hB_bdd : BddBelow B := ⟨ξ₀, fun _ hx ↦ hx.1⟩
    let b := sInf B
    have hb : b ∈ B := hB_closed.csInf_mem hB hB_bdd
    have hmono : MonotoneOn ψ (Set.Icc ξ₀ b) :=
      hψ_mono (Set.Icc ξ₀ b) (convex_Icc ξ₀ b) ⟨le_rfl, hb.1⟩ (fun _ hx ↦ hx.1) fun x hx ↦ by
        rw [interior_Icc] at hx
        by_contra hlt; push Not at hlt
        exact (csInf_le hB_bdd ⟨hx.1.le, hlt.le⟩).not_gt hx.2
    have hb_le : ψ b ≤ 0 := hb.2
    linarith [hmono ⟨le_rfl, hb.1⟩ ⟨hb.1, le_rfl⟩ hb.1]
  · have hmono : MonotoneOn ψ (Set.Ici ξ₀) :=
      hψ_mono (Set.Ici ξ₀) (convex_Ici ξ₀) le_rfl (fun _ hx ↦ hx) fun x hx ↦ by
        by_contra hlt; push Not at hlt
        exact hB ⟨x, interior_subset hx, hlt.le⟩
    have hle0 : ψ ξ₀ ≤ 0 := ge_of_tendsto hψ_top <|
      (eventually_ge_atTop ξ₀).mono fun x hx ↦ hmono le_rfl hx hx
    linarith

/-- Uniqueness of `IsDafermosProfileOn` solutions for `uR < uL` when `f` is `C^1` and concave on
`(uR, uL)`. -/
theorem eq_of_isDafermosProfileOn_concaveOn {f u v : ℝ → ℝ} {ε uL uR : ℝ}
    (hε : 0 < ε) (hgt : uR < uL)
    (hf' : ContinuousOn (deriv f) (Set.Ioo uR uL))
    (hf_deriv : ∀ y ∈ Set.Ioo uR uL, HasDerivAt f (deriv f y) y)
    (hconc : ConcaveOn ℝ (Set.Ioo uR uL) f)
    (hu : IsDafermosProfileOn f ε uL uR u) (hv : IsDafermosProfileOn f ε uL uR v) :
    u = v := by
  have hmono_neg : MonotoneOn (deriv (-f)) (Set.Ioo uR uL) :=
    hconc.neg.monotoneOn_deriv fun y hy ↦ (hf_deriv y hy).differentiableAt.neg
  have hanti : AntitoneOn (deriv f) (Set.Ioo uR uL) := fun x hx y hy hxy ↦ by
    have hle := hmono_neg hx hy hxy
    rw [deriv.neg, deriv.neg] at hle
    linarith
  exact eq_of_isDafermosProfileOn_antitoneDeriv hε hgt hf' hanti hu hv

/-! ### Remark 3: shift invariance of the Burgers Dafermos ODE -/

/-- The translated profile `ξ ↦ u (ξ - lam) + lam` preserves `C^2` regularity. -/
theorem contDiff_burgers_translate {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (lam : ℝ) :
    ContDiff ℝ 2 (fun ξ ↦ u (ξ - lam) + lam) :=
  (hu.comp (contDiff_id.sub contDiff_const)).add contDiff_const

/-- Shift invariance of the Burgers Dafermos ODE: if `u` solves
`ε u''(ξ) = (u(ξ) - ξ) u'(ξ)`, then `ξ ↦ u (ξ - lam) + lam` solves the same ODE. -/
theorem burgers_ode_translate {u : ℝ → ℝ} {ε : ℝ}
    (hode : ∀ ξ : ℝ, ε * iteratedDeriv 2 u ξ = (u ξ - ξ) * deriv u ξ)
    (lam : ℝ) :
    ∀ ξ : ℝ,
      ε * iteratedDeriv 2 (fun t ↦ u (t - lam) + lam) ξ =
        ((u (ξ - lam) + lam) - ξ) * deriv (fun t ↦ u (t - lam) + lam) ξ := by
  intro ξ
  have hd1 : deriv (fun t ↦ u (t - lam) + lam) ξ = deriv u (ξ - lam) := by
    rw [deriv_add_const, deriv_comp_sub_const]
  have hd2 : iteratedDeriv 2 (fun t ↦ u (t - lam) + lam) ξ = iteratedDeriv 2 u (ξ - lam) := by
    have heq : (fun t ↦ u (t - lam) + lam) = (fun t ↦ lam + u (t - lam)) :=
      funext fun _ ↦ add_comm _ _
    rw [heq, iteratedDeriv_const_add (n := 2) (by norm_num), iteratedDeriv_comp_sub_const]
  rw [hd1, hd2, hode (ξ - lam)]
  ring

end Papers.arxiv_2303_06713
