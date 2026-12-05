module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Vito Difonzo, Luciano Lopez, Sabrina
   Francesca Pellegrino, "Physics Informed Neural Networks for an Inverse Problem in Peridynamic
   Models", arXiv:2312.11316, https://arxiv.org/abs/2312.11316. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear Peridynamic Wave Model and Kernel Properties

This module formalizes the one-dimensional linear microelastic peridynamic operator, kernel
admissibility conditions, convolution reformulation, Fourier dispersion relation, energy
identities, and uniform spatial grid interaction bounds from Difonzo, Lopez, and Pellegrino
(`arXiv:2312.11316`).

## Main declarations

- `peridynamicOp`: The nonlocal integral operator
  `u ↦ (x ↦ ∫ y, C |x - y| * (u x - u y))`.
- `IsPeridynamicSolution` and `IsPeridynamicWaveSolution`: Second-order in time peridynamic
  evolution equations corresponding to the literal sign in the preprint and the physical
  sign-repaired wave equation, respectively.
- `IsEvenKernel`, `IsDispersiveKernel`, `HasAsymptoticDecay`, `HasFiniteHorizon`,
  `IsAdmissibleMicromodulus`: Structural and analytical hypotheses on the micromodulus kernel
  `C`.
- `hasAsymptoticDecay_of_hasFiniteHorizon` and
  `exists_isAdmissibleMicromodulus_not_hasFiniteHorizon`: Proof that finite horizon implies
  asymptotic decay at `±∞`, together with an explicit admissible rational kernel witnessing that
  the converse fails.
- `peridynamicOp_eq_setIntegral_ball`, `peridynamicOp_eq_intervalIntegral`, `peridynamicOp_const`,
  `peridynamicOp_eq_sub_convolution`: Localization to `Metric.ball x δ` and `(x - δ)..(x + δ)`,
  vanishing on constants, and representation via `MeasureTheory.convolution`.
- `isDispersiveKernel_of_nonneg_of_continuousAt_pos`: Sufficient condition for dispersion of
  nonnegative integrable kernels positive and continuous at a point.
- `peridynamicOp_cos`, `peridynamicOp_sin`, `dispersionFreq`,
  `isPeridynamicWaveSolution_standingWave`, `not_isPeridynamicSolution_standingWave`: Action on
  trigonometric modes, dispersion relation, standing-wave solution of the sign-repaired wave
  equation, and refutation of standing waves for the literal preprint sign.
- `integral_peridynamicOp_eq_zero`, `integral_mul_peridynamicOp_eq_energy`,
  `integral_mul_peridynamicOp_nonneg`: Total force balance and nonlocal Dirichlet energy identity.
- `uniformGrid_dist_lt_iff_int`, `uniformGrid_dist_lt_iff_nat`: Index interaction bounds for
  uniform spatial discretizations.

## Source correspondence

Formalized from `peridynamicPinn.tex` (`arXiv:2312.11316`):
- Section 1, `\eqref{eq:periPDE}`: `peridynamicOp`, `IsPeridynamicSolution`.
- Section 1, `\eqref{eq:Ceven}`: `IsEvenKernel`.
- Section 1, `\eqref{eq:integral_assump}`: `IsDispersiveKernel`.
- Section 1, `\eqref{eq:Climit}`: `HasAsymptoticDecay`.
- Section 1, `\eqref{eq:periPDEsupport}`: `HasFiniteHorizon`, `peridynamicOp_eq_setIntegral_ball`,
  `peridynamicOp_eq_intervalIntegral`, `hasAsymptoticDecay_of_hasFiniteHorizon`.
- Section 4 (convolution reformulation, uniform spatial discretization, and continuous Fourier
  analysis): `peridynamicOp_eq_sub_convolution`, `uniformGrid_dist_lt_iff_int`,
  `uniformGrid_dist_lt_iff_nat`, `peridynamicOp_cos`, `peridynamicOp_sin`, `dispersionFreq`,
  `isPeridynamicWaveSolution_standingWave`.

## Formalization notes

1. **Sign of the nonlocal integral in `\eqref{eq:periPDE}` (`peridynamicPinn.tex`, Section 1,
   line 189)**: The preprint writes
   `∂_{tt} θ(x, t) = ∫_ℝ C(|x - y|) [θ(x, t) - θ(y, t)] dy`
   for a nonnegative even kernel `C ≥ 0` satisfying `\eqref{eq:integral_assump}` and states that
   as `δ → 0` this reduces to the wave equation `∂_{tt} θ - ∂_{xx} θ = 0` with dispersive
   oscillatory solutions. However, for `C ≥ 0`, the operator
   `(L_C u)(x) := ∫_ℝ C(|x - y|) [u(x) - u(y)] dy` (`peridynamicOp C u x`) is positive
   semidefinite (`integral_mul_peridynamicOp_nonneg`), satisfies
   `L_C (cos (k * ·)) x = +ω(k)^2 cos (k * x)` (`peridynamicOp_cos`), and reduces as `δ → 0` to
   `-∂_{xx} u`. Consequently, `∂_{tt} θ = +L_C θ` (`IsPeridynamicSolution`) reduces to the
   elliptic equation `∂_{tt} θ + ∂_{xx} θ = 0` and admits no dispersive standing-wave solutions
   `cos (k * x) * cos (ω(k) * t)` (`not_isPeridynamicSolution_standingWave`). The physical
   peridynamic wave equation carries the opposite sign on the integral,
   `∂_{tt} θ(x, t) = ∫_ℝ C(|x - y|) [θ(y, t) - θ(x, t)] dy = -(L_C θ(·, t))(x)`
   (`IsPeridynamicWaveSolution`), for which `cos (k * x) * cos (ω(k) * t)` is an exact solution
   (`isPeridynamicWaveSolution_standingWave`).
2. **Implication direction between finite horizon `\eqref{eq:periPDEsupport}` and asymptotic decay
   `\eqref{eq:Climit}` (`peridynamicPinn.tex`, Section 1, lines 220–225)**: After introducing
   compact support `[-δ, δ]` for `C` in `\eqref{eq:periPDEsupport}`, the preprint remarks that
   *"such condition is less restrictive than `\eqref{eq:Climit}`"*. In fact, finite horizon is
   strictly *more* restrictive: every finite-horizon kernel satisfies `lim_{ξ → ±∞} C(ξ) = 0`
   (`hasAsymptoticDecay_of_hasFiniteHorizon`), whereas strictly positive integrable kernels such as
   `C(ξ) = (1 + ξ^2)⁻¹` satisfy all admissibility conditions including `\eqref{eq:Climit}` without
   having finite horizon for any `δ > 0` (`exists_isAdmissibleMicromodulus_not_hasFiniteHorizon`).
-/

@[expose] public section

namespace Papers.arxiv_2312_11316

open MeasureTheory Filter Topology

/-! ### Nonlocal Peridynamic Operator and Kernel Predicates -/

/-- The one-dimensional linear peridynamic integral operator associated with micromodulus `C`,
mapping a displacement field `u : ℝ → ℝ` to `x ↦ ∫ y, C |x - y| * (u x - u y)`. -/
noncomputable def peridynamicOp (C : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, C |x - y| * (u x - u y)

/-- Definitional unfolding lemma for `peridynamicOp`. -/
theorem peridynamicOp_def (C : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    peridynamicOp C u x = ∫ y, C |x - y| * (u x - u y) :=
  rfl

/-- Evaluation rule for `peridynamicOp`. -/
@[simp, grind =]
theorem peridynamicOp_apply (C : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    peridynamicOp C u x = ∫ y, C |x - y| * (u x - u y) :=
  rfl

/-- Predicate stating that `θ : ℝ → ℝ → ℝ` is twice continuously differentiable in time and
satisfies `∂_{tt} θ(x, t) = peridynamicOp C (θ · t) x`. -/
def IsPeridynamicSolution (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, ContDiff ℝ 2 fun t ↦ θ x t) ∧
    ∀ x t : ℝ, iteratedDeriv 2 (fun τ ↦ θ x τ) t = peridynamicOp C (fun y ↦ θ y t) x

/-- Definitional equivalence for `IsPeridynamicSolution`. -/
theorem isPeridynamicSolution_def (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) :
    IsPeridynamicSolution C θ ↔
      (∀ x : ℝ, ContDiff ℝ 2 fun t ↦ θ x t) ∧
        ∀ x t : ℝ, iteratedDeriv 2 (fun τ ↦ θ x τ) t = peridynamicOp C (fun y ↦ θ y t) x :=
  Iff.rfl

/-- Simp equivalence for `IsPeridynamicSolution`. -/
@[simp, grind =]
theorem isPeridynamicSolution_iff (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) :
    IsPeridynamicSolution C θ ↔
      (∀ x : ℝ, ContDiff ℝ 2 fun t ↦ θ x t) ∧
        ∀ x t : ℝ, iteratedDeriv 2 (fun τ ↦ θ x τ) t = peridynamicOp C (fun y ↦ θ y t) x :=
  Iff.rfl

/-- Predicate stating that `θ : ℝ → ℝ → ℝ` is twice continuously differentiable in time and
satisfies the physical peridynamic wave equation
`∂_{tt} θ(x, t) = -peridynamicOp C (θ · t) x = ∫ y, C |x - y| * (θ y t - θ x t)`. -/
def IsPeridynamicWaveSolution (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, ContDiff ℝ 2 fun t ↦ θ x t) ∧
    ∀ x t : ℝ, iteratedDeriv 2 (fun τ ↦ θ x τ) t = -peridynamicOp C (fun y ↦ θ y t) x

/-- Definitional equivalence for `IsPeridynamicWaveSolution`. -/
theorem isPeridynamicWaveSolution_def (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) :
    IsPeridynamicWaveSolution C θ ↔
      (∀ x : ℝ, ContDiff ℝ 2 fun t ↦ θ x t) ∧
        ∀ x t : ℝ, iteratedDeriv 2 (fun τ ↦ θ x τ) t = -peridynamicOp C (fun y ↦ θ y t) x :=
  Iff.rfl

/-- Simp equivalence for `IsPeridynamicWaveSolution`. -/
@[simp, grind =]
theorem isPeridynamicWaveSolution_iff (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) :
    IsPeridynamicWaveSolution C θ ↔
      (∀ x : ℝ, ContDiff ℝ 2 fun t ↦ θ x t) ∧
        ∀ x t : ℝ, iteratedDeriv 2 (fun τ ↦ θ x τ) t = -peridynamicOp C (fun y ↦ θ y t) x :=
  Iff.rfl

/-- Symmetry condition requiring the micromodulus kernel `C : ℝ → ℝ` to be an even function. -/
def IsEvenKernel (C : ℝ → ℝ) : Prop :=
  Function.Even C

/-- Definitional equivalence for `IsEvenKernel`. -/
theorem isEvenKernel_def (C : ℝ → ℝ) :
    IsEvenKernel C ↔ Function.Even C :=
  Iff.rfl

/-- Simp equivalence for `IsEvenKernel`. -/
@[simp, grind =]
theorem isEvenKernel_iff (C : ℝ → ℝ) :
    IsEvenKernel C ↔ Function.Even C :=
  Iff.rfl

/-- An even kernel satisfies `C |ξ| = C ξ` for every `ξ : ℝ`. -/
theorem IsEvenKernel.apply_abs {C : ℝ → ℝ} (hC : IsEvenKernel C) (ξ : ℝ) :
    C |ξ| = C ξ := by
  rcases le_total 0 ξ with hξ | hξ
  · rw [abs_of_nonneg hξ]
  · rw [abs_of_nonpos hξ, hC ξ]

/-- Dispersive positivity condition `0 < ∫ ξ, (1 - Real.cos (k * ξ)) * C ξ` for every nonzero
wavenumber `k : ℝ`. -/
def IsDispersiveKernel (C : ℝ → ℝ) : Prop :=
  ∀ k : ℝ, k ≠ 0 → 0 < ∫ ξ, (1 - Real.cos (k * ξ)) * C ξ

/-- Definitional equivalence for `IsDispersiveKernel`. -/
theorem isDispersiveKernel_def (C : ℝ → ℝ) :
    IsDispersiveKernel C ↔ ∀ k : ℝ, k ≠ 0 → 0 < ∫ ξ, (1 - Real.cos (k * ξ)) * C ξ :=
  Iff.rfl

/-- Simp equivalence for `IsDispersiveKernel`. -/
@[simp, grind =]
theorem isDispersiveKernel_iff (C : ℝ → ℝ) :
    IsDispersiveKernel C ↔ ∀ k : ℝ, k ≠ 0 → 0 < ∫ ξ, (1 - Real.cos (k * ξ)) * C ξ :=
  Iff.rfl

/-- Asymptotic decay of the micromodulus kernel `C` to `0` as `ξ → ±∞`. -/
def HasAsymptoticDecay (C : ℝ → ℝ) : Prop :=
  Filter.Tendsto C Filter.atTop (nhds 0) ∧ Filter.Tendsto C Filter.atBot (nhds 0)

/-- Definitional equivalence for `HasAsymptoticDecay`. -/
theorem hasAsymptoticDecay_def (C : ℝ → ℝ) :
    HasAsymptoticDecay C ↔
      Filter.Tendsto C Filter.atTop (nhds 0) ∧ Filter.Tendsto C Filter.atBot (nhds 0) :=
  Iff.rfl

/-- Simp equivalence for `HasAsymptoticDecay`. -/
@[simp, grind =]
theorem hasAsymptoticDecay_iff (C : ℝ → ℝ) :
    HasAsymptoticDecay C ↔
      Filter.Tendsto C Filter.atTop (nhds 0) ∧ Filter.Tendsto C Filter.atBot (nhds 0) :=
  Iff.rfl

/-- Finite-horizon condition with positive interaction radius `δ > 0`: `C ξ = 0` whenever
`δ < |ξ|`. -/
def HasFiniteHorizon (C : ℝ → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ ξ : ℝ, δ < |ξ| → C ξ = 0

/-- Definitional equivalence for `HasFiniteHorizon`. -/
theorem hasFiniteHorizon_def (C : ℝ → ℝ) (δ : ℝ) :
    HasFiniteHorizon C δ ↔ 0 < δ ∧ ∀ ξ : ℝ, δ < |ξ| → C ξ = 0 :=
  Iff.rfl

/-- Simp equivalence for `HasFiniteHorizon`. -/
@[simp, grind =]
theorem hasFiniteHorizon_iff (C : ℝ → ℝ) (δ : ℝ) :
    HasFiniteHorizon C δ ↔ 0 < δ ∧ ∀ ξ : ℝ, δ < |ξ| → C ξ = 0 :=
  Iff.rfl

/-- Full admissibility bundle for a one-dimensional peridynamic micromodulus kernel `C`:
integrability, nonnegativity, evenness, dispersivity, and asymptotic decay at `±∞`. -/
def IsAdmissibleMicromodulus (C : ℝ → ℝ) : Prop :=
  MeasureTheory.Integrable C ∧ (∀ ξ : ℝ, 0 ≤ C ξ) ∧ IsEvenKernel C ∧
    IsDispersiveKernel C ∧ HasAsymptoticDecay C

/-- Definitional equivalence for `IsAdmissibleMicromodulus`. -/
theorem isAdmissibleMicromodulus_def (C : ℝ → ℝ) :
    IsAdmissibleMicromodulus C ↔
      MeasureTheory.Integrable C ∧ (∀ ξ : ℝ, 0 ≤ C ξ) ∧ IsEvenKernel C ∧
        IsDispersiveKernel C ∧ HasAsymptoticDecay C :=
  Iff.rfl

/-- Simp equivalence for `IsAdmissibleMicromodulus`. -/
@[simp, grind =]
theorem isAdmissibleMicromodulus_iff (C : ℝ → ℝ) :
    IsAdmissibleMicromodulus C ↔
      MeasureTheory.Integrable C ∧ (∀ ξ : ℝ, 0 ≤ C ξ) ∧ IsEvenKernel C ∧
        IsDispersiveKernel C ∧ HasAsymptoticDecay C :=
  Iff.rfl

/-! ### Finite Horizon, Localization, and Convolution Reformulation -/

/-- Any kernel with finite horizon `δ > 0` decays to `0` as `ξ → ±∞`. -/
theorem hasAsymptoticDecay_of_hasFiniteHorizon {C : ℝ → ℝ} {δ : ℝ}
    (hδ : HasFiniteHorizon C δ) : HasAsymptoticDecay C := by
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (δ + 1)] with ξ hξ
    symm
    exact hδ.2 ξ (lt_of_lt_of_le (lt_add_one δ) (hξ.trans (le_abs_self ξ)))
  · filter_upwards [Filter.eventually_le_atBot (-(δ + 1))] with ξ hξ
    symm
    exact hδ.2 ξ (lt_of_lt_of_le (lt_add_one δ) (by linarith [neg_le_abs ξ]))

/-- Under a finite horizon `δ`, the peridynamic operator localizes to the open ball
`Metric.ball x δ`. -/
theorem peridynamicOp_eq_setIntegral_ball {C : ℝ → ℝ} {δ : ℝ}
    (hδ : HasFiniteHorizon C δ) (u : ℝ → ℝ) (x : ℝ) :
    peridynamicOp C u x = ∫ y in Metric.ball x δ, C |x - y| * (u x - u y) := by
  rw [peridynamicOp_apply, ← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
  refine MeasureTheory.integral_congr_ae ?_
  have hzero : ∀ᵐ y : ℝ, y ∉ ({x - δ, x + δ} : Set ℝ) := by
    rw [MeasureTheory.ae_iff]
    have hset : {y : ℝ | ¬ y ∉ ({x - δ, x + δ} : Set ℝ)} = ({x - δ, x + δ} : Set ℝ) := by
      ext y
      rw [Set.mem_ofPred_eq, not_not]
    rw [hset]
    exact (Set.Finite.insert (x - δ) (Set.finite_singleton (x + δ))).measure_zero _
  filter_upwards [hzero] with y hy
  by_cases hball : y ∈ Metric.ball x δ
  · exact (Set.indicator_of_mem hball (fun y ↦ C |x - y| * (u x - u y))).symm
  · rw [Set.indicator_of_notMem hball]
    have hle : δ ≤ |x - y| := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm, not_lt] using hball
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      apply hy
      rcases abs_eq (le_of_lt hδ.1) |>.mp heq.symm with hsub | hsub
      · left; linarith
      · right; exact Set.mem_singleton_iff.mpr (by linarith)
    · rw [hδ.2 |x - y| (by simpa [abs_abs] using hlt), zero_mul]

/-- Under a finite horizon `δ`, the peridynamic operator equals the interval integral over
`(x - δ)..(x + δ)`. -/
theorem peridynamicOp_eq_intervalIntegral {C : ℝ → ℝ} {δ : ℝ}
    (hδ : HasFiniteHorizon C δ) (u : ℝ → ℝ) (x : ℝ) :
    peridynamicOp C u x = ∫ y in (x - δ)..(x + δ), C |x - y| * (u x - u y) := by
  rw [peridynamicOp_eq_setIntegral_ball hδ,
    intervalIntegral.integral_of_le (by linarith [hδ.1]),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← Real.ball_eq_Ioo]

/-- The peridynamic operator vanishes identically on constant displacement fields. -/
theorem peridynamicOp_const (C : ℝ → ℝ) (c x : ℝ) :
    peridynamicOp C (fun _ ↦ c) x = 0 := by
  simp [peridynamicOp_apply]

/-- For an integrable even kernel `C` and displacement `u` such that `y ↦ C |x - y| * u y` is
integrable, the peridynamic operator splits as `u x * ∫ ξ, C ξ - (C ⋆ u) x`. -/
theorem peridynamicOp_eq_sub_convolution {C u : ℝ → ℝ} (hC : MeasureTheory.Integrable C)
    (hEven : IsEvenKernel C) {x : ℝ}
    (hCu : MeasureTheory.Integrable (fun y ↦ C |x - y| * u y)) :
    peridynamicOp C u x =
      u x * (∫ ξ, C ξ) - (MeasureTheory.convolution C u (ContinuousLinearMap.mul ℝ ℝ)) x := by
  have h1 : MeasureTheory.Integrable (fun y ↦ C |x - y| * u x) := by
    simp_rw [hEven.apply_abs]
    exact (hC.comp_sub_left x).mul_const (u x)
  have hsub : peridynamicOp C u x =
      (∫ y, C |x - y| * u x) - ∫ y, C |x - y| * u y := by
    rw [peridynamicOp_apply, ← MeasureTheory.integral_sub h1 hCu]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  rw [hsub]
  have hconv : (MeasureTheory.convolution C u (ContinuousLinearMap.mul ℝ ℝ)) x =
      ∫ y, C |x - y| * u y := by
    rw [MeasureTheory.convolution_mul_swap]
    simp_rw [hEven.apply_abs]
  rw [hconv]
  congr 1
  simp_rw [hEven.apply_abs]
  rw [MeasureTheory.integral_mul_const, integral_sub_left_eq_self C MeasureTheory.volume x,
    mul_comm]

/-- For integrable `C` and `u` with `C` even, the convolution decomposition
`peridynamicOp C u x = u x * ∫ ξ, C ξ - (C ⋆ u) x` holds for almost every `x : ℝ`. -/
theorem peridynamicOp_ae_eq_sub_convolution {C u : ℝ → ℝ} (hC : MeasureTheory.Integrable C)
    (hu : MeasureTheory.Integrable u) (hEven : IsEvenKernel C) :
    ∀ᵐ x : ℝ, peridynamicOp C u x =
      u x * (∫ ξ, C ξ) - (MeasureTheory.convolution C u (ContinuousLinearMap.mul ℝ ℝ)) x := by
  filter_upwards [hu.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hC] with x hx
  have hCu : MeasureTheory.Integrable (fun y ↦ C |x - y| * u y) := by
    refine hx.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [ContinuousLinearMap.mul_apply', hEven.apply_abs, mul_comm]
  exact peridynamicOp_eq_sub_convolution hC hEven hCu

/-! ### Dispersivity, Trigonometric Modes, and Standing Waves -/

private lemma integrable_one_sub_cos_mul {C : ℝ → ℝ} (hC : MeasureTheory.Integrable C) (k : ℝ) :
    MeasureTheory.Integrable (fun ξ ↦ (1 - Real.cos (k * ξ)) * C ξ) := by
  refine hC.bdd_mul (c := 2) ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
  · exact (continuous_const.sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    calc |1 - Real.cos (k * ξ)| ≤ |1| + |Real.cos (k * ξ)| := abs_sub 1 (Real.cos (k * ξ))
      _ ≤ 1 + 1 := by simp [Real.abs_cos_le_one]
      _ = 2 := by norm_num

private lemma integrable_sin_mul {C : ℝ → ℝ} (hC : MeasureTheory.Integrable C) (k : ℝ) :
    MeasureTheory.Integrable (fun ξ ↦ Real.sin (k * ξ) * C ξ) := by
  refine hC.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one (k * ξ)

private lemma integral_sin_mul_even_eq_zero {C : ℝ → ℝ} (hEven : IsEvenKernel C) (k : ℝ) :
    ∫ ξ, Real.sin (k * ξ) * C ξ = 0 := by
  have hneg : ∫ ξ, Real.sin (k * (-ξ)) * C (-ξ) = ∫ ξ, Real.sin (k * ξ) * C ξ :=
    integral_neg_eq_self (fun ξ ↦ Real.sin (k * ξ) * C ξ) MeasureTheory.volume
  have hneg2 : ∫ ξ, Real.sin (k * (-ξ)) * C (-ξ) = -∫ ξ, Real.sin (k * ξ) * C ξ := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [mul_neg, Real.sin_neg, hEven ξ]
    ring
  linarith

/-- Any nonnegative integrable kernel that is continuous and strictly positive at some point `ξ₀`
is dispersive. -/
theorem isDispersiveKernel_of_nonneg_of_continuousAt_pos {C : ℝ → ℝ}
    (hC : MeasureTheory.Integrable C) (hnn : ∀ ξ : ℝ, 0 ≤ C ξ)
    {ξ₀ : ℝ} (hcont : ContinuousAt C ξ₀) (hpos : 0 < C ξ₀) :
    IsDispersiveKernel C := by
  intro k hk
  let g : ℝ → ℝ := fun ξ ↦ (1 - Real.cos (k * ξ)) * C ξ
  have hg_int : MeasureTheory.Integrable g := integrable_one_sub_cos_mul hC k
  have hg_nn : ∀ ξ, 0 ≤ g ξ :=
    fun ξ ↦ mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hnn ξ)
  obtain ⟨r, hr, hr_ball⟩ := Metric.tendsto_nhds_nhds.mp hcont (C ξ₀ / 2) (half_pos hpos)
  have hC_lower : ∀ ξ ∈ Metric.ball ξ₀ r, C ξ₀ / 2 ≤ C ξ := by
    intro ξ hξ
    have hdist : dist (C ξ) (C ξ₀) < C ξ₀ / 2 := hr_ball hξ
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  let s : Set ℝ := Metric.ball ξ₀ r
  let h : ℝ → ℝ := fun ξ ↦ (1 - Real.cos (k * ξ)) * (C ξ₀ / 2)
  have hh_cont : Continuous h :=
    (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      continuous_const
  have hh_nn : ∀ ξ, 0 ≤ h ξ :=
    fun ξ ↦ mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by linarith)
  have hh_int : MeasureTheory.IntegrableOn h s := by
    refine MeasureTheory.IntegrableOn.of_bound MeasureTheory.measure_ball_lt_top
      hh_cont.aestronglyMeasurable.restrict (C ξ₀) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (hh_nn ξ)]
    have hcos : 1 - Real.cos (k * ξ) ≤ 2 := by linarith [Real.neg_one_le_cos (k * ξ)]
    calc (1 - Real.cos (k * ξ)) * (C ξ₀ / 2) ≤ 2 * (C ξ₀ / 2) :=
          mul_le_mul_of_nonneg_right hcos (by linarith)
      _ = C ξ₀ := by ring
  have hex : ∃ ξ₁ ∈ s, 0 < h ξ₁ := by
    by_cases hcos1 : Real.cos (k * ξ₀) = 1
    · let δ₁ : ℝ := min (r / 2) (Real.pi / (2 * |k|))
      have hk_pos : 0 < |k| := abs_pos.mpr hk
      have hδ₁_pos : 0 < δ₁ :=
        lt_min (half_pos hr) (div_pos Real.pi_pos (mul_pos (by norm_num) hk_pos))
      refine ⟨ξ₀ + δ₁, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ₁_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
      · have hsin0 : Real.sin (k * ξ₀) = 0 := by
          have hsq := Real.sin_sq_add_cos_sq (k * ξ₀)
          rw [hcos1, one_pow, add_eq_right] at hsq
          exact sq_eq_zero_iff.mp hsq
        have hcos_eq : Real.cos (k * (ξ₀ + δ₁)) = Real.cos |k * δ₁| := by
          rw [mul_add, Real.cos_add, hcos1, hsin0, one_mul, zero_mul, sub_zero, Real.cos_abs]
        have habs_pos : 0 < |k * δ₁| := by
          rw [abs_mul, abs_of_pos hδ₁_pos]
          exact mul_pos hk_pos hδ₁_pos
        have habs_le : |k * δ₁| ≤ Real.pi := by
          rw [abs_mul, abs_of_pos hδ₁_pos]
          calc |k| * δ₁ ≤ |k| * (Real.pi / (2 * |k|)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hk_pos.le
            _ = Real.pi / 2 := by field_simp
            _ ≤ Real.pi := half_le_self Real.pi_pos.le
        have hcos_lt : Real.cos (k * (ξ₀ + δ₁)) < 1 := by
          rw [hcos_eq, ← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨habs_pos.le, habs_le⟩ habs_pos
        exact mul_pos (sub_pos.mpr hcos_lt) (half_pos hpos)
    · refine ⟨ξ₀, Metric.mem_ball_self hr, ?_⟩
      exact mul_pos (sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) hcos1)) (half_pos hpos)
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_pos⟩ := hex
  have hh_pos : 0 < ∫ ξ in s, h ξ := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hh_nn) hh_int]
    refine IsOpen.measure_pos MeasureTheory.volume
      ((isOpen_compl_singleton.preimage hh_cont).inter Metric.isOpen_ball) ⟨ξ₁, ?_, hξ₁_mem⟩
    simp only [Function.mem_support, ne_eq]
    exact ne_of_gt hξ₁_pos
  have h_le : ∫ ξ in s, h ξ ≤ ∫ ξ in s, g ξ := by
    refine MeasureTheory.setIntegral_mono_on hh_int hg_int.integrableOn
      Metric.isOpen_ball.measurableSet fun ξ hξ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hC_lower ξ hξ) (sub_nonneg.mpr (Real.cos_le_one _))
  have hg_le : ∫ ξ in s, g ξ ≤ ∫ ξ, g ξ :=
    MeasureTheory.setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nn)
  linarith

/-- Action of the peridynamic operator on cosine modes `y ↦ Real.cos (k * y)` for an integrable
even kernel `C`. -/
theorem peridynamicOp_cos {C : ℝ → ℝ} (hC : MeasureTheory.Integrable C)
    (hEven : IsEvenKernel C) (k x : ℝ) :
    peridynamicOp C (fun y ↦ Real.cos (k * y)) x =
      (∫ ξ, (1 - Real.cos (k * ξ)) * C ξ) * Real.cos (k * x) := by
  have hsub : peridynamicOp C (fun y ↦ Real.cos (k * y)) x =
      ∫ ξ, C ξ * (Real.cos (k * x) - Real.cos (k * (x - ξ))) := by
    rw [peridynamicOp_apply]
    have h1 : (∫ y, C |x - y| * (Real.cos (k * x) - Real.cos (k * y))) =
        ∫ y, C |x - y| * (Real.cos (k * x) - Real.cos (k * (x - (x - y)))) := by
      simp_rw [sub_sub_cancel]
    rw [h1, integral_sub_left_eq_self
      (fun ξ ↦ C |ξ| * (Real.cos (k * x) - Real.cos (k * (x - ξ)))) MeasureTheory.volume x]
    simp_rw [hEven.apply_abs]
  have hid : ∀ ξ : ℝ, C ξ * (Real.cos (k * x) - Real.cos (k * (x - ξ))) =
      ((1 - Real.cos (k * ξ)) * C ξ) * Real.cos (k * x) -
        (Real.sin (k * ξ) * C ξ) * Real.sin (k * x) := by
    intro ξ
    rw [mul_sub k x ξ, Real.cos_sub]
    ring
  rw [hsub]
  simp_rw [hid]
  rw [MeasureTheory.integral_sub
    ((integrable_one_sub_cos_mul hC k).mul_const (Real.cos (k * x)))
    ((integrable_sin_mul hC k).mul_const (Real.sin (k * x))),
    MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const,
    integral_sin_mul_even_eq_zero hEven k]
  ring

/-- Action of the peridynamic operator on sine modes `y ↦ Real.sin (k * y)` for an integrable
even kernel `C`. -/
theorem peridynamicOp_sin {C : ℝ → ℝ} (hC : MeasureTheory.Integrable C)
    (hEven : IsEvenKernel C) (k x : ℝ) :
    peridynamicOp C (fun y ↦ Real.sin (k * y)) x =
      (∫ ξ, (1 - Real.cos (k * ξ)) * C ξ) * Real.sin (k * x) := by
  have hsub : peridynamicOp C (fun y ↦ Real.sin (k * y)) x =
      ∫ ξ, C ξ * (Real.sin (k * x) - Real.sin (k * (x - ξ))) := by
    rw [peridynamicOp_apply]
    have h1 : (∫ y, C |x - y| * (Real.sin (k * x) - Real.sin (k * y))) =
        ∫ y, C |x - y| * (Real.sin (k * x) - Real.sin (k * (x - (x - y)))) := by
      simp_rw [sub_sub_cancel]
    rw [h1, integral_sub_left_eq_self
      (fun ξ ↦ C |ξ| * (Real.sin (k * x) - Real.sin (k * (x - ξ)))) MeasureTheory.volume x]
    simp_rw [hEven.apply_abs]
  have hid : ∀ ξ : ℝ, C ξ * (Real.sin (k * x) - Real.sin (k * (x - ξ))) =
      ((1 - Real.cos (k * ξ)) * C ξ) * Real.sin (k * x) +
        (Real.sin (k * ξ) * C ξ) * Real.cos (k * x) := by
    intro ξ
    rw [mul_sub k x ξ, Real.sin_sub]
    ring
  rw [hsub]
  simp_rw [hid]
  rw [MeasureTheory.integral_add
    ((integrable_one_sub_cos_mul hC k).mul_const (Real.sin (k * x)))
    ((integrable_sin_mul hC k).mul_const (Real.cos (k * x))),
    MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const,
    integral_sin_mul_even_eq_zero hEven k]
  ring

/-- Action of the negated peridynamic operator `-peridynamicOp C` on cosine modes. -/
theorem neg_peridynamicOp_cos {C : ℝ → ℝ} (hC : MeasureTheory.Integrable C)
    (hEven : IsEvenKernel C) (k x : ℝ) :
    -peridynamicOp C (fun y ↦ Real.cos (k * y)) x =
      -(∫ ξ, (1 - Real.cos (k * ξ)) * C ξ) * Real.cos (k * x) := by
  rw [peridynamicOp_cos hC hEven, neg_mul]

/-- Action of the negated peridynamic operator `-peridynamicOp C` on sine modes. -/
theorem neg_peridynamicOp_sin {C : ℝ → ℝ} (hC : MeasureTheory.Integrable C)
    (hEven : IsEvenKernel C) (k x : ℝ) :
    -peridynamicOp C (fun y ↦ Real.sin (k * y)) x =
      -(∫ ξ, (1 - Real.cos (k * ξ)) * C ξ) * Real.sin (k * x) := by
  rw [peridynamicOp_sin hC hEven, neg_mul]

/-- The peridynamic dispersion frequency `ω(k) = √(∫ ξ, (1 - Real.cos (k * ξ)) * C ξ)` at
wavenumber `k`. -/
noncomputable def dispersionFreq (C : ℝ → ℝ) (k : ℝ) : ℝ :=
  Real.sqrt (∫ ξ, (1 - Real.cos (k * ξ)) * C ξ)

/-- Definitional unfolding lemma for `dispersionFreq`. -/
theorem dispersionFreq_def (C : ℝ → ℝ) (k : ℝ) :
    dispersionFreq C k = Real.sqrt (∫ ξ, (1 - Real.cos (k * ξ)) * C ξ) :=
  rfl

/-- Evaluation rule for `dispersionFreq`. -/
@[simp, grind =]
theorem dispersionFreq_apply (C : ℝ → ℝ) (k : ℝ) :
    dispersionFreq C k = Real.sqrt (∫ ξ, (1 - Real.cos (k * ξ)) * C ξ) :=
  rfl

/-- For a nonnegative kernel `C`, the squared dispersion frequency equals
`∫ ξ, (1 - Real.cos (k * ξ)) * C ξ`. -/
theorem dispersionFreq_sq {C : ℝ → ℝ} (hnn : ∀ ξ : ℝ, 0 ≤ C ξ) (k : ℝ) :
    dispersionFreq C k ^ 2 = ∫ ξ, (1 - Real.cos (k * ξ)) * C ξ := by
  rw [dispersionFreq_apply, Real.sq_sqrt]
  exact MeasureTheory.integral_nonneg fun ξ ↦
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hnn ξ)

/-- For a dispersive kernel `C` and nonzero wavenumber `k`, the squared dispersion frequency
equals `∫ ξ, (1 - Real.cos (k * ξ)) * C ξ`. -/
theorem dispersionFreq_sq_of_isDispersiveKernel {C : ℝ → ℝ}
    (hDisp : IsDispersiveKernel C) {k : ℝ} (hk : k ≠ 0) :
    dispersionFreq C k ^ 2 = ∫ ξ, (1 - Real.cos (k * ξ)) * C ξ :=
  Real.sq_sqrt (le_of_lt (hDisp k hk))

/-- For a dispersive kernel `C` and nonzero wavenumber `k`, the dispersion frequency is strictly
positive. -/
theorem dispersionFreq_pos {C : ℝ → ℝ} (hDisp : IsDispersiveKernel C)
    {k : ℝ} (hk : k ≠ 0) :
    0 < dispersionFreq C k :=
  Real.sqrt_pos.mpr (hDisp k hk)

/-- Second time derivative of a standing-wave mode `τ ↦ Real.cos (k * x) * Real.cos (ω * τ)`. -/
theorem iteratedDeriv_two_standingWave (k ω x t : ℝ) :
    iteratedDeriv 2 (fun τ ↦ Real.cos (k * x) * Real.cos (ω * τ)) t =
      -ω ^ 2 * (Real.cos (k * x) * Real.cos (ω * t)) := by
  rw [iteratedDeriv_const_mul_field (Real.cos (k * x)) (fun τ ↦ Real.cos (ω * τ))]
  have hcomp : iteratedDeriv 2 (fun τ ↦ Real.cos (ω * τ)) t = ω ^ 2 * (-Real.cos (ω * t)) := by
    rw [iteratedDeriv_comp_const_mul Real.contDiff_cos ω]
    simp only [iteratedDeriv_succ', iteratedDeriv_zero, Real.deriv_cos', deriv.fun_neg,
      Real.deriv_sin]
  rw [hcomp]
  ring

/-- For an integrable even dispersive kernel `C` and `k ≠ 0`, the standing wave
`fun x t ↦ Real.cos (k * x) * Real.cos (dispersionFreq C k * t)` solves the sign-repaired
peridynamic wave equation `IsPeridynamicWaveSolution`. -/
theorem isPeridynamicWaveSolution_standingWave {C : ℝ → ℝ}
    (hC : MeasureTheory.Integrable C) (hEven : IsEvenKernel C)
    (hDisp : IsDispersiveKernel C) {k : ℝ} (hk : k ≠ 0) :
    IsPeridynamicWaveSolution C
      (fun x t ↦ Real.cos (k * x) * Real.cos (dispersionFreq C k * t)) := by
  refine ⟨fun x ↦ contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)),
    fun x t ↦ ?_⟩
  rw [iteratedDeriv_two_standingWave, dispersionFreq_sq_of_isDispersiveKernel hDisp hk]
  have hop : peridynamicOp C (fun y ↦ Real.cos (k * y) * Real.cos (dispersionFreq C k * t)) x =
      peridynamicOp C (fun y ↦ Real.cos (k * y)) x * Real.cos (dispersionFreq C k * t) := by
    simp_rw [peridynamicOp_apply, ← sub_mul, ← mul_assoc]
    exact MeasureTheory.integral_mul_const _ _
  rw [hop, peridynamicOp_cos hC hEven k x]
  ring

/-- For an integrable even dispersive kernel `C` and `k ≠ 0`, the standing wave
`fun x t ↦ Real.cos (k * x) * Real.cos (dispersionFreq C k * t)` does *not* satisfy the literal
sign of `IsPeridynamicSolution` (witnessing the sign erratum in the preprint's PDE). -/
theorem not_isPeridynamicSolution_standingWave {C : ℝ → ℝ}
    (hC : MeasureTheory.Integrable C) (hEven : IsEvenKernel C)
    (hDisp : IsDispersiveKernel C) {k : ℝ} (hk : k ≠ 0) :
    ¬ IsPeridynamicSolution C
      (fun x t ↦ Real.cos (k * x) * Real.cos (dispersionFreq C k * t)) := by
  intro hSol
  have hWave := (isPeridynamicWaveSolution_standingWave hC hEven hDisp hk).2 0 0
  have hLit := hSol.2 0 0
  have hOp : peridynamicOp C (fun y ↦ Real.cos (k * y) * Real.cos (dispersionFreq C k * 0)) 0 =
      ∫ ξ, (1 - Real.cos (k * ξ)) * C ξ := by
    simp only [mul_zero, Real.cos_zero, mul_one]
    rw [peridynamicOp_cos hC hEven k 0, mul_zero, Real.cos_zero, mul_one]
  rw [hOp] at hWave hLit
  have hpos := hDisp k hk
  linarith

/-- Explicit witness of an admissible micromodulus kernel `C ξ = (1 + ξ ^ 2)⁻¹` that does not
have finite horizon for any `δ > 0`, refuting the preprint's remark that finite horizon is less
restrictive than asymptotic decay at `±∞`. -/
theorem exists_isAdmissibleMicromodulus_not_hasFiniteHorizon :
    ∃ C : ℝ → ℝ, IsAdmissibleMicromodulus C ∧ ∀ δ : ℝ, ¬ HasFiniteHorizon C δ := by
  let C : ℝ → ℝ := fun ξ ↦ (1 + ξ ^ 2)⁻¹
  have hC : MeasureTheory.Integrable C := integrable_inv_one_add_sq
  have hnn : ∀ ξ : ℝ, 0 ≤ C ξ := fun ξ ↦ inv_nonneg.mpr (by positivity)
  have hEven : IsEvenKernel C := fun ξ ↦ by simp [C]
  have hCont0 : ContinuousAt C 0 := by
    change ContinuousAt (fun ξ : ℝ ↦ (1 + ξ ^ 2)⁻¹) 0
    fun_prop (disch := norm_num)
  have hDisp : IsDispersiveKernel C :=
    isDispersiveKernel_of_nonneg_of_continuousAt_pos hC hnn (ξ₀ := 0) hCont0 (by norm_num)
  have hTop : Filter.Tendsto C Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num)))
  have hBot : Filter.Tendsto C Filter.atBot (nhds 0) := by
    have hcomp : C = C ∘ Neg.neg := by
      ext ξ
      simp [C]
    rw [hcomp]
    exact hTop.comp Filter.tendsto_neg_atBot_atTop
  refine ⟨C, ⟨hC, hnn, hEven, hDisp, ⟨hTop, hBot⟩⟩, fun δ hδ ↦ ?_⟩
  let ξ : ℝ := max δ 1 + 1
  have hξ_pos : 0 < ξ := by positivity
  have hδ_lt : δ < |ξ| := by
    rw [abs_of_pos hξ_pos]
    exact lt_of_le_of_lt (le_max_left δ 1) (lt_add_one _)
  have hzero : C ξ = 0 := hδ.2 ξ hδ_lt
  have hpos : 0 < C ξ := by positivity
  linarith

/-- Explicit witness of an admissible micromodulus kernel `C ξ = (1 + ξ ^ 2)⁻¹` for which the
standing wave `fun x t ↦ Real.cos (k * x) * Real.cos (dispersionFreq C k * t)` (with `k ≠ 0`)
solves `IsPeridynamicWaveSolution` but refutes `IsPeridynamicSolution`. -/
theorem exists_isAdmissibleMicromodulus_not_isPeridynamicSolution_standingWave
    {k : ℝ} (hk : k ≠ 0) :
    ∃ C : ℝ → ℝ, IsAdmissibleMicromodulus C ∧
      IsPeridynamicWaveSolution C
        (fun x t ↦ Real.cos (k * x) * Real.cos (dispersionFreq C k * t)) ∧
      ¬ IsPeridynamicSolution C
        (fun x t ↦ Real.cos (k * x) * Real.cos (dispersionFreq C k * t)) := by
  obtain ⟨C, hAdm, _⟩ := exists_isAdmissibleMicromodulus_not_hasFiniteHorizon
  exact ⟨C, hAdm,
    isPeridynamicWaveSolution_standingWave hAdm.1 hAdm.2.2.1 hAdm.2.2.2.1 hk,
    not_isPeridynamicSolution_standingWave hAdm.1 hAdm.2.2.1 hAdm.2.2.2.1 hk⟩

/-! ### Conservation and Nonlocal Dirichlet Energy Identities -/

/-- Total integral of `peridynamicOp C u` vanishes by antisymmetry of `(x, y) ↦ C |x - y| *
(u x - u y)`. -/
theorem integral_peridynamicOp_eq_zero {C u : ℝ → ℝ}
    (hF : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ C |p.1 - p.2| * (u p.1 - u p.2))) :
    ∫ x, peridynamicOp C u x = 0 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ C |p.1 - p.2| * (u p.1 - u p.2)
  have hprod : ∫ p : ℝ × ℝ, F p = ∫ x, peridynamicOp C u x :=
    MeasureTheory.integral_prod F hF
  have hswap : ∫ p : ℝ × ℝ, F (p.2, p.1) = ∫ p : ℝ × ℝ, F p :=
    MeasureTheory.integral_prod_swap F
  have hneg : ∫ p : ℝ × ℝ, F (p.2, p.1) = -∫ p : ℝ × ℝ, F p := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [F]
    rw [abs_sub_comm p.2 p.1]
    ring
  linarith

/-- Nonlocal Dirichlet energy identity for `peridynamicOp`:
`∫ x, u x * peridynamicOp C u x = (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, C |p.1 - p.2| * (u p.1 - u p.2) ^ 2`.
-/
theorem integral_mul_peridynamicOp_eq_energy {C u : ℝ → ℝ}
    (h1 : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ C |p.1 - p.2| * u p.1 ^ 2))
    (h2 : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ C |p.1 - p.2| * (u p.1 * u p.2))) :
    ∫ x, u x * peridynamicOp C u x =
      (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, C |p.1 - p.2| * (u p.1 - u p.2) ^ 2 := by
  let G : ℝ × ℝ → ℝ := fun p ↦ C |p.1 - p.2| * (u p.1 * (u p.1 - u p.2))
  have hG : MeasureTheory.Integrable G := by
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [G]
    ring
  have hG_swap : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ G (p.2, p.1)) := hG.swap
  have hprod : ∫ p : ℝ × ℝ, G p = ∫ x, ∫ y, G (x, y) :=
    MeasureTheory.integral_prod G hG
  have hlhs : ∫ x, u x * peridynamicOp C u x = ∫ p : ℝ × ℝ, G p := by
    rw [hprod]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [peridynamicOp_apply, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp [G]
    ring
  have hadd : (∫ p : ℝ × ℝ, G p) + (∫ p : ℝ × ℝ, G (p.2, p.1)) =
      ∫ p : ℝ × ℝ, (G p + G (p.2, p.1)) :=
    (MeasureTheory.integral_add hG hG_swap).symm
  have hsum : (∫ p : ℝ × ℝ, G p) + (∫ p : ℝ × ℝ, G (p.2, p.1)) =
      ∫ p : ℝ × ℝ, C |p.1 - p.2| * (u p.1 - u p.2) ^ 2 := by
    rw [hadd]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [G]
    rw [abs_sub_comm p.2 p.1]
    ring
  have hswap : ∫ p : ℝ × ℝ, G (p.2, p.1) = ∫ p : ℝ × ℝ, G p :=
    MeasureTheory.integral_prod_swap G
  linarith

/-- Nonnegativity of the nonlocal quadratic form `∫ x, u x * peridynamicOp C u x` for nonnegative
kernels `C ≥ 0`. -/
theorem integral_mul_peridynamicOp_nonneg {C u : ℝ → ℝ}
    (h1 : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ C |p.1 - p.2| * u p.1 ^ 2))
    (h2 : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ C |p.1 - p.2| * (u p.1 * u p.2)))
    (hnn : ∀ ξ : ℝ, 0 ≤ C ξ) :
    0 ≤ ∫ x, u x * peridynamicOp C u x := by
  rw [integral_mul_peridynamicOp_eq_energy h1 h2]
  exact mul_nonneg (by norm_num)
    (MeasureTheory.integral_nonneg fun p ↦ mul_nonneg (hnn _) (sq_nonneg _))

private lemma quasiMeasurePreserving_abs :
    MeasureTheory.QuasiMeasurePreserving (abs : ℝ → ℝ)
      MeasureTheory.volume MeasureTheory.volume := by
  refine ⟨continuous_abs.aemeasurable,
    MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [MeasureTheory.Measure.map_apply continuous_abs.measurable hs]
  have hsub : (abs : ℝ → ℝ) ⁻¹' s ⊆ s ∪ (Neg.neg : ℝ → ℝ) ⁻¹' s := by
    intro x hx
    rcases le_total 0 x with h | h
    · left; simpa [abs_of_nonneg h] using hx
    · right; simpa [abs_of_nonpos h] using hx
  refine measure_mono_null hsub (measure_union_null h0 ?_)
  have hmp : MeasureTheory.volume ((Neg.neg : ℝ → ℝ) ⁻¹' s) = MeasureTheory.volume s :=
    (Measure.measurePreserving_neg _).measure_preimage hs.nullMeasurableSet
  exact hmp.trans h0

/-- Nonlocal energy identity deduced from product integrability of
`C |x - y| * (u x ^ 2 + u y ^ 2)` and a.e. strong measurability of `C` and `u`. -/
theorem integral_mul_peridynamicOp_eq_energy_of_sum_sq {C u : ℝ → ℝ}
    (hC_meas : MeasureTheory.AEStronglyMeasurable C MeasureTheory.volume)
    (hu_meas : MeasureTheory.AEStronglyMeasurable u MeasureTheory.volume)
    (hInt : MeasureTheory.Integrable
      (fun p : ℝ × ℝ ↦ C |p.1 - p.2| * (u p.1 ^ 2 + u p.2 ^ 2))) :
    ∫ x, u x * peridynamicOp C u x =
      (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, C |p.1 - p.2| * (u p.1 - u p.2) ^ 2 := by
  have hC_prod : MeasureTheory.AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ C |p.1 - p.2|) MeasureTheory.volume := by
    have hqmp : MeasureTheory.QuasiMeasurePreserving
        (fun p : ℝ × ℝ ↦ p.1 - p.2) MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.quasiMeasurePreserving_sub_of_right_invariant
        MeasureTheory.volume MeasureTheory.volume
    exact hC_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_abs.comp hqmp)
  have hu1 : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1) MeasureTheory.volume :=
    hu_meas.comp_fst
  have hu2 : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.2) MeasureTheory.volume :=
    hu_meas.comp_snd
  have h1 : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ C |p.1 - p.2| * u p.1 ^ 2) := by
    refine hInt.mono (hC_prod.mul (hu1.pow 2)) (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_sq]
    have hle : u p.1 ^ 2 ≤ |u p.1 ^ 2 + u p.2 ^ 2| := by
      rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      linarith [sq_nonneg (u p.2)]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have h2 : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ C |p.1 - p.2| * (u p.1 * u p.2)) := by
    refine hInt.mono (hC_prod.mul (hu1.mul hu2)) (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    have hsq1 : |u p.1| ^ 2 = u p.1 ^ 2 := sq_abs _
    have hsq2 : |u p.2| ^ 2 = u p.2 ^ 2 := sq_abs _
    have habs : |u p.1 ^ 2 + u p.2 ^ 2| = u p.1 ^ 2 + u p.2 ^ 2 :=
      abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hle : |u p.1| * |u p.2| ≤ |u p.1 ^ 2 + u p.2 ^ 2| := by
      rw [habs]
      nlinarith [sq_nonneg (|u p.1| - |u p.2|)]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  exact integral_mul_peridynamicOp_eq_energy h1 h2

/-- Negative-definite energy identity for the sign-repaired wave operator `-peridynamicOp C`. -/
theorem integral_mul_neg_peridynamicOp_eq_neg_energy {C u : ℝ → ℝ}
    (h1 : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ C |p.1 - p.2| * u p.1 ^ 2))
    (h2 : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ C |p.1 - p.2| * (u p.1 * u p.2))) :
    ∫ x, u x * (-peridynamicOp C u x) =
      -(1 / 2 : ℝ) * ∫ p : ℝ × ℝ, C |p.1 - p.2| * (u p.1 - u p.2) ^ 2 := by
  simp_rw [mul_neg, MeasureTheory.integral_neg, integral_mul_peridynamicOp_eq_energy h1 h2, neg_mul]

/-- Nonpositivity of the sign-repaired wave operator quadratic form for nonnegative kernels
`C ≥ 0`. -/
theorem integral_mul_neg_peridynamicOp_nonpos {C u : ℝ → ℝ}
    (h1 : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ C |p.1 - p.2| * u p.1 ^ 2))
    (h2 : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ C |p.1 - p.2| * (u p.1 * u p.2)))
    (hnn : ∀ ξ : ℝ, 0 ≤ C ξ) :
    ∫ x, u x * (-peridynamicOp C u x) ≤ 0 := by
  simp_rw [mul_neg, MeasureTheory.integral_neg, neg_nonpos]
  exact integral_mul_peridynamicOp_nonneg h1 h2 hnn

/-! ### Uniform Spatial Grid Discretization Bounds -/

/-- On a uniform spatial grid with stepsize `0 < h`, two integer grid nodes `i * h` and `j * h`
lie within horizon `δ` if and only if `(|i - j| : ℝ) < δ / h`. -/
theorem uniformGrid_dist_lt_iff_int {h δ : ℝ} (hh : 0 < h) (i j : ℤ) :
    |(i : ℝ) * h - (j : ℝ) * h| < δ ↔ ((|i - j| : ℤ) : ℝ) < δ / h := by
  have heq : |(i : ℝ) * h - (j : ℝ) * h| = ((|i - j| : ℤ) : ℝ) * h := by
    rw [← sub_mul, abs_mul, abs_of_pos hh]
    push_cast
    rfl
  rw [heq, lt_div_iff₀ hh]

/-- On a uniform spatial grid with stepsize `0 < h`, two natural-number grid nodes `i * h` and
`j * h` lie within horizon `δ` if and only if `|(i : ℝ) - (j : ℝ)| < δ / h`. -/
theorem uniformGrid_dist_lt_iff_nat {h δ : ℝ} (hh : 0 < h) (i j : ℕ) :
    |(i : ℝ) * h - (j : ℝ) * h| < δ ↔ |(i : ℝ) - (j : ℝ)| < δ / h := by
  have heq : |(i : ℝ) * h - (j : ℝ) * h| = |(i : ℝ) - (j : ℝ)| * h := by
    rw [← sub_mul, abs_mul, abs_of_pos hh]
  rw [heq, lt_div_iff₀ hh]

/-- Variant of `uniformGrid_dist_lt_iff_nat` expressing the index distance via `Int.natAbs`. -/
theorem uniformGrid_dist_lt_iff_natAbs {h δ : ℝ} (hh : 0 < h) (i j : ℕ) :
    |(i : ℝ) * h - (j : ℝ) * h| < δ ↔ ((Int.natAbs ((i : ℤ) - j) : ℕ) : ℝ) < δ / h := by
  rw [uniformGrid_dist_lt_iff_nat hh i j]
  have habs : ((Int.natAbs ((i : ℤ) - j) : ℕ) : ℝ) = |(i : ℝ) - (j : ℝ)| := by
    rw [← Int.cast_natCast (Int.natAbs ((i : ℤ) - j)), Nat.cast_natAbs]
    push_cast
    rfl
  rw [habs]

end Papers.arxiv_2312_11316
