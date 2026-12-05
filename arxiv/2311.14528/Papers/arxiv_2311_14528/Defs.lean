module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.BoundedVariation.TotalVariation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Core Definitions and Lemma 3.1 for `arXiv:2311.14528`

This module formalizes the mathematical setup of Colombo–Crippa–Marconi–Spinolo
(`arXiv:2311.14528v1`, `JEDP20.tex`):

* Rescaled convolution kernel `\eta_\varepsilon` (`\eqref{e:nlc}`) and nonlocal averaged density
  `w_\varepsilon = u_\varepsilon * \eta_\varepsilon` (`\eqref{e:w}`).
* Admissibility assumptions on velocity `V` (`\eqref{e:V}`), initial datum `u_0` (`\eqref{e:u0}`
  together with finite total variation), and kernel `\eta` (`\eqref{e:eta}` and convexity
  `\eqref{eqn:convex}`), plus the regular-data assumptions (`\eqref{e:hpkernel}` and
  `\eqref{e:hpdato}`).
* Weak (distributional) solutions of the nonlocal LWR Cauchy problem (`\eqref{e:nlc}`),
  characteristic flow lines `X_\varepsilon` (`\eqref{e:X}`), and truncated total variation
  `\mathrm{TotVar}_N` (`\eqref{e:TVN}`).
* `Lemma 3.1` (`\label{l:fg}`): equality of derivatives at a contact point of two Lipschitz
  functions with `f \le g`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution ENNReal Topology

/-! ### Rescaled Kernel and Nonlocal Convolution (`\eqref{e:nlc}`, `\eqref{e:w}`) -/

section KernelAndConv

/-- Rescaled nonlocal kernel $\eta_\varepsilon(x) := \frac{1}{\varepsilon}\eta(x/\varepsilon)$
from `\eqref{e:nlc}`. -/
def nonlocalKernel (ε : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / ε) * η (x / ε)

/-- Definitional unfolding of `nonlocalKernel`. -/
theorem nonlocalKernel_def (ε : ℝ) (η : ℝ → ℝ) :
    nonlocalKernel ε η = fun x ↦ (1 / ε) * η (x / ε) := by rfl

/-- Evaluation formula for `nonlocalKernel`. -/
@[simp]
theorem nonlocalKernel_apply (ε : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    nonlocalKernel ε η x = (1 / ε) * η (x / ε) := by rfl

/-- Nonlocal convolution
$w(x) := (u * \eta_\varepsilon)(x) = \int_{\mathbb{R}} \eta_\varepsilon(x - y) u(y)\,dy$
from `\eqref{e:w}`. -/
def nonlocalConv (ε : ℝ) (η u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, nonlocalKernel ε η (x - y) * u y

/-- Definitional unfolding of `nonlocalConv`. -/
theorem nonlocalConv_def (ε : ℝ) (η u : ℝ → ℝ) :
    nonlocalConv ε η u = fun x ↦ ∫ y : ℝ, nonlocalKernel ε η (x - y) * u y := by rfl

/-- Evaluation formula for `nonlocalConv`. -/
@[simp]
theorem nonlocalConv_apply (ε : ℝ) (η u : ℝ → ℝ) (x : ℝ) :
    nonlocalConv ε η u x = ∫ y : ℝ, nonlocalKernel ε η (x - y) * u y := by rfl

/-- `nonlocalConv ε η u` coincides with Mathlib's canonical convolution
`nonlocalKernel ε η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u`. -/
theorem nonlocalConv_eq_convolution (ε : ℝ) (η u : ℝ → ℝ) (x : ℝ) :
    nonlocalConv ε η u x =
      (nonlocalKernel ε η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x := by
  simp only [nonlocalConv_apply, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun y ↦ nonlocalKernel ε η y * u (x - y)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp [sub_sub_cancel]

/-- When `tsupport η ⊆ Iic 0` and `0 < ε`, `nonlocalConv ε η u x` reduces to the look-ahead
integral `\frac{1}{\varepsilon} \int_x^{+\infty} \eta((x - y)/\varepsilon) u(y)\,dy`
(`\eqref{e:w}`). -/
theorem nonlocalConv_eq_setIntegral_Ioi {ε : ℝ} (hε : 0 < ε) {η : ℝ → ℝ}
    (hsupp : tsupport η ⊆ Iic 0) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalConv ε η u x = ∫ y in Ioi x, (1 / ε) * η ((x - y) / ε) * u y := by
  rw [nonlocalConv_apply, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x := ae_iff.mpr (by simp)
  filter_upwards [hne] with y hy
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hnot : (x - y) / ε ∉ tsupport η := fun hm ↦ by
      have hle : (x - y) / ε ≤ 0 := hsupp hm
      have hpos : 0 < (x - y) / ε := div_pos (sub_pos.mpr hlt) hε
      linarith
    have hzero : η ((x - y) / ε) = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [Set.indicator_of_notMem (notMem_Ioi.mpr hlt.le), nonlocalKernel_apply, hzero]
  · simp [Set.indicator_of_mem (mem_Ioi.mpr hgt), nonlocalKernel_apply]

end KernelAndConv

/-! ### Standing Hypotheses (`\eqref{e:V}`, `\eqref{e:u0}`, `\eqref{e:eta}`, `\eqref{eqn:convex}`)
-/

section Hypotheses

/-- Velocity hypothesis `\eqref{e:V}`: `V` is globally Lipschitz and non-increasing (`V' ≤ 0`). -/
def IsAdmissibleVelocity (V : ℝ → ℝ) : Prop :=
  (∃ K : NNReal, LipschitzWith K V) ∧ Antitone V

/-- Definitional unfolding of `IsAdmissibleVelocity`. -/
theorem isAdmissibleVelocity_def (V : ℝ → ℝ) :
    IsAdmissibleVelocity V = ((∃ K : NNReal, LipschitzWith K V) ∧ Antitone V) := by rfl

/-- Equivalence characterization of `IsAdmissibleVelocity`. -/
@[simp]
theorem isAdmissibleVelocity_iff {V : ℝ → ℝ} :
    IsAdmissibleVelocity V ↔ (∃ K : NNReal, LipschitzWith K V) ∧ Antitone V := by rfl

theorem IsAdmissibleVelocity.exists_lipschitzWith {V : ℝ → ℝ} (h : IsAdmissibleVelocity V) :
    ∃ K : NNReal, LipschitzWith K V := h.1

theorem IsAdmissibleVelocity.antitone {V : ℝ → ℝ} (h : IsAdmissibleVelocity V) :
    Antitone V := h.2

/-- Equivalent `a.e.` derivative formulation of `\eqref{e:V}`: a Lipschitz function with
`deriv V ≤ 0` almost everywhere is antitone. -/
theorem isAdmissibleVelocity_of_ae_deriv_nonpos {V : ℝ → ℝ} {K : NNReal}
    (hLip : LipschitzWith K V) (hderiv : ∀ᵐ x ∂volume, deriv V x ≤ 0) :
    IsAdmissibleVelocity V := by
  refine ⟨⟨K, hLip⟩, fun a b hab ↦ ?_⟩
  have hAC : AbsolutelyContinuousOnInterval V a b :=
    (hLip.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have hFTC := hAC.integral_deriv_eq_sub
  have hint : IntervalIntegrable (deriv V) volume a b := hAC.intervalIntegrable_deriv
  have hle : ∫ x in a..b, deriv V x ≤ ∫ _ in a..b, (0 : ℝ) :=
    intervalIntegral.integral_mono_ae hab hint intervalIntegrable_const hderiv
  simp only [intervalIntegral.integral_zero] at hle
  linarith

/-- Initial datum hypothesis `\eqref{e:u0}` together with finite total variation (`\label{t:main}`):
`u₀` is measurable, takes values in `[0, 1]` a.e., and has finite whole-line distributional
total variation `TauCeti.totalVariationOn volume ⊤ u₀ < ⊤`. -/
def IsAdmissibleDatum (u₀ : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u₀ volume ∧
    (∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1) ∧
    TauCeti.totalVariationOn volume ⊤ u₀ < ⊤

/-- Definitional unfolding of `IsAdmissibleDatum`. -/
theorem isAdmissibleDatum_def (u₀ : ℝ → ℝ) :
    IsAdmissibleDatum u₀ =
      (AEStronglyMeasurable u₀ volume ∧
        (∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1) ∧
        TauCeti.totalVariationOn volume ⊤ u₀ < ⊤) := by rfl

/-- Equivalence characterization of `IsAdmissibleDatum`. -/
@[simp]
theorem isAdmissibleDatum_iff {u₀ : ℝ → ℝ} :
    IsAdmissibleDatum u₀ ↔
      AEStronglyMeasurable u₀ volume ∧
        (∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1) ∧
        TauCeti.totalVariationOn volume ⊤ u₀ < ⊤ := by rfl

theorem IsAdmissibleDatum.aestronglyMeasurable {u₀ : ℝ → ℝ} (h : IsAdmissibleDatum u₀) :
    AEStronglyMeasurable u₀ volume := h.1

theorem IsAdmissibleDatum.ae_bounds {u₀ : ℝ → ℝ} (h : IsAdmissibleDatum u₀) :
    ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1 := h.2.1

theorem IsAdmissibleDatum.totalVariation_lt_top {u₀ : ℝ → ℝ} (h : IsAdmissibleDatum u₀) :
    TauCeti.totalVariationOn volume ⊤ u₀ < ⊤ := h.2.2

/-- An admissible datum belongs to `L^∞(ℝ)`. -/
theorem IsAdmissibleDatum.memLp_top {u₀ : ℝ → ℝ} (h : IsAdmissibleDatum u₀) :
    MemLp u₀ ⊤ volume :=
  memLp_top_of_bound h.1 1 (by
    filter_upwards [h.2.1] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith)

/-- Look-ahead anisotropic kernel hypothesis `\eqref{e:eta}`: `η ∈ L¹(ℝ) ∩ L^∞(ℝ)`, `η ≥ 0`,
`∫ η = 1`, `supp η ⊆ (-∞, 0]`, and `η` is non-decreasing on `(-∞, 0)`. -/
def IsAdmissibleKernel (η : ℝ → ℝ) : Prop :=
  Integrable η volume ∧ MemLp η ⊤ volume ∧ (∀ x : ℝ, 0 ≤ η x) ∧
    ∫ x : ℝ, η x = 1 ∧ tsupport η ⊆ Iic 0 ∧ MonotoneOn η (Iio 0)

/-- Definitional unfolding of `IsAdmissibleKernel`. -/
theorem isAdmissibleKernel_def (η : ℝ → ℝ) :
    IsAdmissibleKernel η =
      (Integrable η volume ∧ MemLp η ⊤ volume ∧ (∀ x : ℝ, 0 ≤ η x) ∧
        ∫ x : ℝ, η x = 1 ∧ tsupport η ⊆ Iic 0 ∧ MonotoneOn η (Iio 0)) := by rfl

/-- Equivalence characterization of `IsAdmissibleKernel`. -/
@[simp]
theorem isAdmissibleKernel_iff {η : ℝ → ℝ} :
    IsAdmissibleKernel η ↔
      Integrable η volume ∧ MemLp η ⊤ volume ∧ (∀ x : ℝ, 0 ≤ η x) ∧
        ∫ x : ℝ, η x = 1 ∧ tsupport η ⊆ Iic 0 ∧ MonotoneOn η (Iio 0) := by rfl

theorem IsAdmissibleKernel.integrable {η : ℝ → ℝ} (h : IsAdmissibleKernel η) :
    Integrable η volume := h.1

theorem IsAdmissibleKernel.memLp_top {η : ℝ → ℝ} (h : IsAdmissibleKernel η) :
    MemLp η ⊤ volume := h.2.1

theorem IsAdmissibleKernel.nonneg {η : ℝ → ℝ} (h : IsAdmissibleKernel η) (x : ℝ) :
    0 ≤ η x := h.2.2.1 x

theorem IsAdmissibleKernel.integral_eq_one {η : ℝ → ℝ} (h : IsAdmissibleKernel η) :
    ∫ x : ℝ, η x = 1 := h.2.2.2.1

theorem IsAdmissibleKernel.tsupport_subset {η : ℝ → ℝ} (h : IsAdmissibleKernel η) :
    tsupport η ⊆ Iic 0 := h.2.2.2.2.1

theorem IsAdmissibleKernel.monotoneOn {η : ℝ → ℝ} (h : IsAdmissibleKernel η) :
    MonotoneOn η (Iio 0) := h.2.2.2.2.2

/-- Kernel convexity assumption `\eqref{eqn:convex}` on `(-∞, 0)`. -/
def IsConvexKernel (η : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Iio 0) η

/-- Definitional unfolding of `IsConvexKernel`. -/
theorem isConvexKernel_def (η : ℝ → ℝ) :
    IsConvexKernel η = ConvexOn ℝ (Iio 0) η := by rfl

/-- Equivalence characterization of `IsConvexKernel`. -/
@[simp]
theorem isConvexKernel_iff {η : ℝ → ℝ} :
    IsConvexKernel η ↔ ConvexOn ℝ (Iio 0) η := by rfl

theorem IsConvexKernel.convexOn {η : ℝ → ℝ} (h : IsConvexKernel η) :
    ConvexOn ℝ (Iio 0) η := h

/-- Regular kernel hypothesis `\eqref{e:hpkernel}`: `η ∈ C²((-∞, 0))` and `η'' ∈ L¹((-∞, 0))`. -/
def IsRegularKernel (η : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 η (Iio 0) ∧ IntegrableOn (fun x ↦ deriv (deriv η) x) (Iio 0) volume

/-- Definitional unfolding of `IsRegularKernel`. -/
theorem isRegularKernel_def (η : ℝ → ℝ) :
    IsRegularKernel η =
      (ContDiffOn ℝ 2 η (Iio 0) ∧ IntegrableOn (fun x ↦ deriv (deriv η) x) (Iio 0) volume) := by
  rfl

/-- Equivalence characterization of `IsRegularKernel`. -/
@[simp]
theorem isRegularKernel_iff {η : ℝ → ℝ} :
    IsRegularKernel η ↔
      ContDiffOn ℝ 2 η (Iio 0) ∧ IntegrableOn (fun x ↦ deriv (deriv η) x) (Iio 0) volume := by
  rfl

theorem IsRegularKernel.contDiffOn {η : ℝ → ℝ} (h : IsRegularKernel η) :
    ContDiffOn ℝ 2 η (Iio 0) := h.1

theorem IsRegularKernel.integrableOn_second_deriv {η : ℝ → ℝ} (h : IsRegularKernel η) :
    IntegrableOn (fun x ↦ deriv (deriv η) x) (Iio 0) volume := h.2

/-- Regular initial datum hypothesis `\eqref{e:hpdato}`: `u₀` is globally Lipschitz and equals a
constant `uPlus` on `[R, ∞)`. -/
def IsRegularDatum (u₀ : ℝ → ℝ) (uPlus R : ℝ) : Prop :=
  0 < R ∧ (∃ K : NNReal, LipschitzWith K u₀) ∧ ∀ x : ℝ, R ≤ x → u₀ x = uPlus

/-- Definitional unfolding of `IsRegularDatum`. -/
theorem isRegularDatum_def (u₀ : ℝ → ℝ) (uPlus R : ℝ) :
    IsRegularDatum u₀ uPlus R =
      (0 < R ∧ (∃ K : NNReal, LipschitzWith K u₀) ∧ ∀ x : ℝ, R ≤ x → u₀ x = uPlus) := by rfl

/-- Equivalence characterization of `IsRegularDatum`. -/
@[simp]
theorem isRegularDatum_iff {u₀ : ℝ → ℝ} {uPlus R : ℝ} :
    IsRegularDatum u₀ uPlus R ↔
      0 < R ∧ (∃ K : NNReal, LipschitzWith K u₀) ∧ ∀ x : ℝ, R ≤ x → u₀ x = uPlus := by rfl

theorem IsRegularDatum.pos_radius {u₀ : ℝ → ℝ} {uPlus R : ℝ} (h : IsRegularDatum u₀ uPlus R) :
    0 < R := h.1

theorem IsRegularDatum.exists_lipschitzWith {u₀ : ℝ → ℝ} {uPlus R : ℝ}
    (h : IsRegularDatum u₀ uPlus R) : ∃ K : NNReal, LipschitzWith K u₀ := h.2.1

theorem IsRegularDatum.eq_const_of_le {u₀ : ℝ → ℝ} {uPlus R : ℝ}
    (h : IsRegularDatum u₀ uPlus R) {x : ℝ} (hx : R ≤ x) : u₀ x = uPlus := h.2.2 x hx

end Hypotheses

/-! ### Weak Solutions, Characteristics, and Truncated Total Variation -/

section WeakSolutionAndFlows

/-- Weak (distributional) solution on `[0, ∞) × ℝ` of the nonlocal Cauchy problem `\eqref{e:nlc}`
$\partial_t u_\varepsilon + \partial_x[V(u_\varepsilon * \eta_\varepsilon) u_\varepsilon] = 0$
with initial datum `u₀`. -/
def IsWeakNonlocalLwrSolution (ε : ℝ) (V η u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) ∧
    (∀ T : ℝ, 0 < T → ∃ M : ℝ,
      ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), |u p.1 p.2| ≤ M) ∧
    (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
          (deriv (fun s ↦ φ (s, x)) t +
            V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) +
        ∫ x : ℝ, u₀ x * φ (0, x) = 0)

/-- Definitional unfolding of `IsWeakNonlocalLwrSolution`. -/
theorem isWeakNonlocalLwrSolution_def (ε : ℝ) (V η u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsWeakNonlocalLwrSolution ε V η u₀ u =
      (AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) ∧
        (∀ T : ℝ, 0 < T → ∃ M : ℝ,
          ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), |u p.1 p.2| ≤ M) ∧
        (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
              (deriv (fun s ↦ φ (s, x)) t +
                V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) +
            ∫ x : ℝ, u₀ x * φ (0, x) = 0)) := by rfl

/-- Equivalence characterization of `IsWeakNonlocalLwrSolution`. -/
@[simp]
theorem isWeakNonlocalLwrSolution_iff {ε : ℝ} {V η u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsWeakNonlocalLwrSolution ε V η u₀ u ↔
      AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) ∧
        (∀ T : ℝ, 0 < T → ∃ M : ℝ,
          ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), |u p.1 p.2| ≤ M) ∧
        (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
              (deriv (fun s ↦ φ (s, x)) t +
                V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) +
            ∫ x : ℝ, u₀ x * φ (0, x) = 0) := by rfl

theorem IsWeakNonlocalLwrSolution.aestronglyMeasurable {ε : ℝ} {V η u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsWeakNonlocalLwrSolution ε V η u₀ u) :
    AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) := h.1

theorem IsWeakNonlocalLwrSolution.bounded_on {ε : ℝ} {V η u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsWeakNonlocalLwrSolution ε V η u₀ u) {T : ℝ} (hT : 0 < T) :
    ∃ M : ℝ, ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), |u p.1 p.2| ≤ M := h.2.1 T hT

theorem IsWeakNonlocalLwrSolution.weak_eq {ε : ℝ} {V η u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsWeakNonlocalLwrSolution ε V η u₀ u) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
        (deriv (fun s ↦ φ (s, x)) t +
          V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) +
      ∫ x : ℝ, u₀ x * φ (0, x) = 0 := h.2.2 φ hφ hsupp

/-- Characteristic line `X_ε(t, x, s)` solving the Cauchy problem `\eqref{e:X}`:
$\frac{d}{dt} X_\varepsilon(t, x, s) = V(w(t, X_\varepsilon(t, x, s)))$,
$X_\varepsilon(s, x, s) = x$, backed by `ODE.nonautFlowGlobal`. -/
def charLine (V : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t x s : ℝ) : ℝ :=
  ODE.nonautFlowGlobal (fun τ y ↦ V (w τ y)) s x t

/-- Definitional unfolding of `charLine`. -/
theorem charLine_def (V : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t x s : ℝ) :
    charLine V w t x s = ODE.nonautFlowGlobal (fun τ y ↦ V (w τ y)) s x t := by rfl

/-- Evaluation formula for `charLine`. -/
@[simp]
theorem charLine_apply (V : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t x s : ℝ) :
    charLine V w t x s = ODE.nonautFlowGlobal (fun τ y ↦ V (w τ y)) s x t := by rfl

/-- At `t = s`, `charLine V w s x s = x`. -/
theorem charLine_self (V : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s x : ℝ) :
    charLine V w s x s = x := by
  rw [charLine_apply, ODE.nonautFlowGlobal_init]

/-- Sum defining `\mathrm{TotVar}_N` (`\eqref{e:TVN}`) on an `N`-point tuple `x : Fin N → ℝ`. -/
def gridVariation (uMinus : ℝ) (w : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  if h : 0 < N then
    |w (x ⟨0, h⟩) - uMinus| +
      ∑ i : Fin (N - 1), |w (x ⟨i.1 + 1, by omega⟩) - w (x ⟨i.1, by omega⟩)|
  else 0

/-- Admissibility condition for a grid `x : Fin N → ℝ` in `\eqref{e:TVN}`: `0 < N`, `x` is
non-decreasing, `a ≤ x 0`, and `x (N - 1) = b`. -/
def IsTruncGrid (a b : ℝ) {N : ℕ} (x : Fin N → ℝ) : Prop :=
  ∃ h : 0 < N, Monotone x ∧ a ≤ x ⟨0, h⟩ ∧ x ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ = b

/-- Truncated total variation `\mathrm{TotVar}_N` on `[a, b]` from `\eqref{e:TVN}`
(where `a = X_ε(t, -N, 0)` and `b = N + V(u_+) t`). -/
def truncTotVar (uMinus : ℝ) (w : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ x : Fin N → ℝ, IsTruncGrid a b x ∧ gridVariation uMinus w x = v }

/-- Definitional unfolding of `gridVariation`. -/
theorem gridVariation_def (uMinus : ℝ) (w : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) :
    gridVariation uMinus w x =
      if h : 0 < N then
        |w (x ⟨0, h⟩) - uMinus| +
          ∑ i : Fin (N - 1), |w (x ⟨i.1 + 1, by omega⟩) - w (x ⟨i.1, by omega⟩)|
      else 0 := by rfl

/-- Evaluation formula for `gridVariation` when `0 < N`. -/
theorem gridVariation_of_pos (uMinus : ℝ) (w : ℝ → ℝ) {N : ℕ} (h : 0 < N) (x : Fin N → ℝ) :
    gridVariation uMinus w x =
      |w (x ⟨0, h⟩) - uMinus| +
        ∑ i : Fin (N - 1), |w (x ⟨i.1 + 1, by omega⟩) - w (x ⟨i.1, by omega⟩)| := by
  simp only [gridVariation_def, h, ↓reduceDIte]

/-- Characterization of `IsTruncGrid`. -/
@[simp]
theorem isTruncGrid_iff {a b : ℝ} {N : ℕ} {x : Fin N → ℝ} :
    IsTruncGrid a b x ↔
      ∃ h : 0 < N, Monotone x ∧ a ≤ x ⟨0, h⟩ ∧ x ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ = b := by
  rfl

/-- Definitional unfolding of `truncTotVar`. -/
theorem truncTotVar_def (uMinus : ℝ) (w : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    truncTotVar uMinus w a b N =
      sSup { v : ℝ | ∃ x : Fin N → ℝ, IsTruncGrid a b x ∧ gridVariation uMinus w x = v } := by
  rfl

end WeakSolutionAndFlows

/-! ### Lemma 3.1 (`\label{l:fg}`) -/

section Lemma31

/-- **Lemma 3.1** (`\label{l:fg}` in `JEDP20.tex`): let `I ⊆ ℝ` be an open interval and
`f, g : ℝ → ℝ` be two Lipschitz continuous functions on `I` such that `f ≤ g` on `I`. If `f` and
`g` are both differentiable at `t₀ ∈ I` and `f t₀ = g t₀`, then `deriv f t₀ = deriv g t₀`. -/
theorem lemma_3_1_deriv_eq_of_le {I : Set ℝ} (hI : IsOpen I) {f g : ℝ → ℝ}
    {Kf Kg : NNReal} (_hfLip : LipschitzOnWith Kf f I) (_hgLip : LipschitzOnWith Kg g I)
    (hle : ∀ t ∈ I, f t ≤ g t) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hfDiff : DifferentiableAt ℝ f t₀) (hgDiff : DifferentiableAt ℝ g t₀)
    (heq : f t₀ = g t₀) :
    deriv f t₀ = deriv g t₀ := by
  have hmax : IsLocalMax (fun t ↦ f t - g t) t₀ := by
    refine Filter.eventually_of_mem (hI.mem_nhds ht₀) fun t ht ↦ ?_
    linarith [hle t ht, heq]
  have hzero : deriv (fun t ↦ f t - g t) t₀ = 0 := hmax.deriv_eq_zero
  rw [deriv_fun_sub hfDiff hgDiff, sub_eq_zero] at hzero
  exact hzero

/-- Derivative-value variant of Lemma 3.1 phrased directly with `HasDerivAt`. -/
theorem lemma_3_1_hasDerivAt_eq_of_le {I : Set ℝ} (hI : IsOpen I) {f g : ℝ → ℝ}
    (hle : ∀ t ∈ I, f t ≤ g t) {t₀ f' g' : ℝ} (ht₀ : t₀ ∈ I)
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) (heq : f t₀ = g t₀) :
    f' = g' := by
  have hmax : IsLocalMax (fun t ↦ f t - g t) t₀ := by
    refine Filter.eventually_of_mem (hI.mem_nhds ht₀) fun t ht ↦ ?_
    linarith [hle t ht, heq]
  have hsub : HasDerivAt (fun t ↦ f t - g t) (f' - g') t₀ := hf.sub hg
  have hzero : f' - g' = 0 := by
    rw [← hsub.deriv]
    exact hmax.deriv_eq_zero
  linarith

end Lemma31

end Papers.arxiv_2311_14528
