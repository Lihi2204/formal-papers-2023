module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.DiffusionKernels
public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_12911.Problem
public import Papers.arxiv_2305_12911.ShortTimeBoundaryApprox
public import Papers.arxiv_2305_12911.ShortTimeDomain

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduced-System Time-Domain Traces and Short-Time Error Bounds

Formalization under standard Lean axioms of the exact reduced-system time-domain boundary
traces, their operational Laplace transforms, and rigorous time-domain short-time error bounds
across Cases 1--4 in Section 5 of Kwassi Anani's paper on reaction--diffusion
problems on bounded intervals.

## Main declarations

* `Papers.arxiv_2305_12911.reducedTimeUL1`,
  `Papers.arxiv_2305_12911.reducedTimeUL2`,
  `Papers.arxiv_2305_12911.reducedTimeUxL1`,
  `Papers.arxiv_2305_12911.reducedTimeUxL2`,
  `Papers.arxiv_2305_12911.reducedTimeUxL1_dirichlet`,
  `Papers.arxiv_2305_12911.reducedTimeUxL2_dirichlet`: exact reduced-system time-domain
  boundary value and flux traces via `LaplaceTransform.robinResolventKernel` and
  `LaplaceTransform.dirichletFluxKernel`, with `_def`, `@[simp]`, and exact
  `realLaplaceTransform` operational matching theorems.
* `Papers.arxiv_2305_12911.exists_abs_reducedTimeUL1_sub_le`,
  `Papers.arxiv_2305_12911.exists_abs_reducedTimeUL2_sub_le`,
  `Papers.arxiv_2305_12911.exists_abs_reducedTimeUxL1_sub_le`,
  `Papers.arxiv_2305_12911.exists_abs_reducedTimeUxL2_sub_le`,
  `Papers.arxiv_2305_12911.exists_abs_reducedTimeUxL1_dirichlet_sub_le`,
  `Papers.arxiv_2305_12911.exists_abs_reducedTimeUxL2_dirichlet_sub_le`: sharp $O(t^2)$
  (Robin) and $O(t^{3/2})$ (Dirichlet flux) and uniform $O(\Delta t)$ short-time boundary
  approximation error bounds.
* `Papers.arxiv_2305_12911.timeDomainApprox_case1_error_bound` through
  `Papers.arxiv_2305_12911.timeDomainApprox_case4_error_bound`: packaged time-domain
  short-time boundary error bounds across Cases 1--4.

## Source correspondence

* Compiled `template.tex`, Section 5 (`\label{sec:5}`,
  reduced-system time-domain boundary traces and Cases 1--4 error bounds), `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Filter MeasureTheory Set

/-! ### Exact Reduced-System Time-Domain Traces -/

/-- Exact reduced-system time-domain left-boundary value $u_{\mathrm{red}}(l_1, t)$ when
$\beta_1 \ne 0$, expressed via `LaplaceTransform.robinResolventKernel`. -/
def reducedTimeUL1 (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  MeasureTheory.posConvolution
      (fun τ ↦ -(a / β₁) * (Real.exp (-b * τ) *
        LaplaceTransform.robinResolventKernel (a * α₁ / β₁) τ))
      g₁ (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
    MeasureTheory.posConvolution
      (fun τ ↦ 2 * (a * α₁ / β₁) * (Real.exp (-b * τ) *
        LaplaceTransform.robinResolventKernel (a * α₁ / β₁) τ))
      rl1 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t + 2 * rl1 t

theorem reducedTimeUL1_def (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) :
    reducedTimeUL1 a b α₁ β₁ g₁ rl1 t =
      MeasureTheory.posConvolution
          (fun τ ↦ -(a / β₁) * (Real.exp (-b * τ) *
            LaplaceTransform.robinResolventKernel (a * α₁ / β₁) τ))
          g₁ (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution
          (fun τ ↦ 2 * (a * α₁ / β₁) * (Real.exp (-b * τ) *
            LaplaceTransform.robinResolventKernel (a * α₁ / β₁) τ))
          rl1 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t + 2 * rl1 t := rfl

@[simp] theorem reducedTimeUL1_of_nonpos (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    reducedTimeUL1 a b α₁ β₁ g₁ rl1 t = 2 * rl1 t := by
  simp [reducedTimeUL1_def, MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht]

theorem reducedTimeUL1_zero_t (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) :
    reducedTimeUL1 a b α₁ β₁ g₁ rl1 0 = 2 * rl1 0 :=
  reducedTimeUL1_of_nonpos a b α₁ β₁ g₁ rl1 le_rfl

@[simp] theorem reducedTimeUL1_zero_a (b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) :
    reducedTimeUL1 0 b α₁ β₁ g₁ rl1 t = 2 * rl1 t := by
  simp [reducedTimeUL1_def, posConvolution_zero_left]

@[simp] theorem reducedTimeUL1_zero_beta (a b α₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) :
    reducedTimeUL1 a b α₁ 0 g₁ rl1 t = 2 * rl1 t := by
  simp [reducedTimeUL1_def, posConvolution_zero_left]

/-- Exact reduced-system time-domain right-boundary value $u_{\mathrm{red}}(l_2, t)$ when
$\beta_2 \ne 0$, expressed via `LaplaceTransform.robinResolventKernel`. -/
def reducedTimeUL2 (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  MeasureTheory.posConvolution
      (fun τ ↦ (a / β₂) * (Real.exp (-b * τ) *
        LaplaceTransform.robinResolventKernel (-(a * α₂ / β₂)) τ))
      g₂ (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
    MeasureTheory.posConvolution
      (fun τ ↦ -2 * (α₂ * a / β₂) * (Real.exp (-b * τ) *
        LaplaceTransform.robinResolventKernel (-(a * α₂ / β₂)) τ))
      rl2 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t + 2 * rl2 t

theorem reducedTimeUL2_def (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) :
    reducedTimeUL2 a b α₂ β₂ g₂ rl2 t =
      MeasureTheory.posConvolution
          (fun τ ↦ (a / β₂) * (Real.exp (-b * τ) *
            LaplaceTransform.robinResolventKernel (-(a * α₂ / β₂)) τ))
          g₂ (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution
          (fun τ ↦ -2 * (α₂ * a / β₂) * (Real.exp (-b * τ) *
            LaplaceTransform.robinResolventKernel (-(a * α₂ / β₂)) τ))
          rl2 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t + 2 * rl2 t := rfl

@[simp] theorem reducedTimeUL2_of_nonpos (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    reducedTimeUL2 a b α₂ β₂ g₂ rl2 t = 2 * rl2 t := by
  simp [reducedTimeUL2_def, MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht]

theorem reducedTimeUL2_zero_t (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) :
    reducedTimeUL2 a b α₂ β₂ g₂ rl2 0 = 2 * rl2 0 :=
  reducedTimeUL2_of_nonpos a b α₂ β₂ g₂ rl2 le_rfl

@[simp] theorem reducedTimeUL2_zero_a (b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) :
    reducedTimeUL2 0 b α₂ β₂ g₂ rl2 t = 2 * rl2 t := by
  simp [reducedTimeUL2_def, posConvolution_zero_left]

@[simp] theorem reducedTimeUL2_zero_beta (a b α₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) :
    reducedTimeUL2 a b α₂ 0 g₂ rl2 t = 2 * rl2 t := by
  simp [reducedTimeUL2_def, posConvolution_zero_left]

/-- Exact reduced-system time-domain left-boundary flux $u_{x,\mathrm{red}}(l_1, t)$ when
$\beta_1 \ne 0$, expressed via `LaplaceTransform.robinResolventKernel`. -/
def reducedTimeUxL1 (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  β₁⁻¹ * g₁ t +
    MeasureTheory.posConvolution
      (fun τ ↦ (a * α₁ / β₁ ^ 2) * (Real.exp (-b * τ) *
        LaplaceTransform.robinResolventKernel (a * α₁ / β₁) τ))
      g₁ (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
    MeasureTheory.posConvolution
      (fun τ ↦ -2 * (α₁ ^ 2 * a / β₁ ^ 2) * (Real.exp (-b * τ) *
        LaplaceTransform.robinResolventKernel (a * α₁ / β₁) τ))
      rl1 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t - 2 * (α₁ / β₁) * rl1 t

theorem reducedTimeUxL1_def (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) :
    reducedTimeUxL1 a b α₁ β₁ g₁ rl1 t =
      β₁⁻¹ * g₁ t +
        MeasureTheory.posConvolution
          (fun τ ↦ (a * α₁ / β₁ ^ 2) * (Real.exp (-b * τ) *
            LaplaceTransform.robinResolventKernel (a * α₁ / β₁) τ))
          g₁ (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution
          (fun τ ↦ -2 * (α₁ ^ 2 * a / β₁ ^ 2) * (Real.exp (-b * τ) *
            LaplaceTransform.robinResolventKernel (a * α₁ / β₁) τ))
          rl1 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
        2 * (α₁ / β₁) * rl1 t := rfl

@[simp] theorem reducedTimeUxL1_of_nonpos (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    reducedTimeUxL1 a b α₁ β₁ g₁ rl1 t = β₁⁻¹ * g₁ t - 2 * (α₁ / β₁) * rl1 t := by
  simp [reducedTimeUxL1_def, MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht]

theorem reducedTimeUxL1_zero_t (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) :
    reducedTimeUxL1 a b α₁ β₁ g₁ rl1 0 = β₁⁻¹ * g₁ 0 - 2 * (α₁ / β₁) * rl1 0 :=
  reducedTimeUxL1_of_nonpos a b α₁ β₁ g₁ rl1 le_rfl

@[simp] theorem reducedTimeUxL1_zero_a (b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) :
    reducedTimeUxL1 0 b α₁ β₁ g₁ rl1 t = β₁⁻¹ * g₁ t - 2 * (α₁ / β₁) * rl1 t := by
  simp [reducedTimeUxL1_def, posConvolution_zero_left]

@[simp] theorem reducedTimeUxL1_zero_beta (a b α₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) :
    reducedTimeUxL1 a b α₁ 0 g₁ rl1 t = 0 := by
  simp [reducedTimeUxL1_def, posConvolution_zero_left]

/-- Exact reduced-system time-domain right-boundary flux $u_{x,\mathrm{red}}(l_2, t)$ when
$\beta_2 \ne 0$, expressed via `LaplaceTransform.robinResolventKernel`. -/
def reducedTimeUxL2 (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  β₂⁻¹ * g₂ t +
    MeasureTheory.posConvolution
      (fun τ ↦ -(α₂ * a / β₂ ^ 2) * (Real.exp (-b * τ) *
        LaplaceTransform.robinResolventKernel (-(a * α₂ / β₂)) τ))
      g₂ (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
    MeasureTheory.posConvolution
      (fun τ ↦ 2 * (α₂ ^ 2 * a / β₂ ^ 2) * (Real.exp (-b * τ) *
        LaplaceTransform.robinResolventKernel (-(a * α₂ / β₂)) τ))
      rl2 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t - 2 * (α₂ / β₂) * rl2 t

theorem reducedTimeUxL2_def (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) :
    reducedTimeUxL2 a b α₂ β₂ g₂ rl2 t =
      β₂⁻¹ * g₂ t +
        MeasureTheory.posConvolution
          (fun τ ↦ -(α₂ * a / β₂ ^ 2) * (Real.exp (-b * τ) *
            LaplaceTransform.robinResolventKernel (-(a * α₂ / β₂)) τ))
          g₂ (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution
          (fun τ ↦ 2 * (α₂ ^ 2 * a / β₂ ^ 2) * (Real.exp (-b * τ) *
            LaplaceTransform.robinResolventKernel (-(a * α₂ / β₂)) τ))
          rl2 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
        2 * (α₂ / β₂) * rl2 t := rfl

@[simp] theorem reducedTimeUxL2_of_nonpos (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    reducedTimeUxL2 a b α₂ β₂ g₂ rl2 t = β₂⁻¹ * g₂ t - 2 * (α₂ / β₂) * rl2 t := by
  simp [reducedTimeUxL2_def, MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht]

theorem reducedTimeUxL2_zero_t (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) :
    reducedTimeUxL2 a b α₂ β₂ g₂ rl2 0 = β₂⁻¹ * g₂ 0 - 2 * (α₂ / β₂) * rl2 0 :=
  reducedTimeUxL2_of_nonpos a b α₂ β₂ g₂ rl2 le_rfl

@[simp] theorem reducedTimeUxL2_zero_a (b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) :
    reducedTimeUxL2 0 b α₂ β₂ g₂ rl2 t = β₂⁻¹ * g₂ t - 2 * (α₂ / β₂) * rl2 t := by
  simp [reducedTimeUxL2_def, posConvolution_zero_left]

@[simp] theorem reducedTimeUxL2_zero_beta (a b α₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) :
    reducedTimeUxL2 a b α₂ 0 g₂ rl2 t = 0 := by
  simp [reducedTimeUxL2_def, posConvolution_zero_left]

/-- Exact reduced-system time-domain left-boundary Dirichlet flux $u_{x,\mathrm{red}}(l_1, t)$
when $\beta_1 = 0$, expressed via `LaplaceTransform.dirichletFluxKernel`. -/
def reducedTimeUxL1_dirichlet (a b α₁ : ℝ) (g₁ g₁' rl1 rl1' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / a) * (-(g₁ 0 / α₁) + 2 * rl1 0) * LaplaceTransform.dirichletFluxKernel b t +
    (1 / a) * MeasureTheory.posConvolution (LaplaceTransform.dirichletFluxKernel b)
      (fun τ ↦ -(g₁' τ / α₁) + 2 * rl1' τ)
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t

theorem reducedTimeUxL1_dirichlet_def (a b α₁ : ℝ) (g₁ g₁' rl1 rl1' : ℝ → ℝ) (t : ℝ) :
    reducedTimeUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' t =
      (1 / a) * (-(g₁ 0 / α₁) + 2 * rl1 0) * LaplaceTransform.dirichletFluxKernel b t +
        (1 / a) * MeasureTheory.posConvolution (LaplaceTransform.dirichletFluxKernel b)
          (fun τ ↦ -(g₁' τ / α₁) + 2 * rl1' τ)
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t := rfl

@[simp] theorem reducedTimeUxL1_dirichlet_of_nonpos (a b α₁ : ℝ) (g₁ g₁' rl1 rl1' : ℝ → ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    reducedTimeUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' t = 0 := by
  simp [reducedTimeUxL1_dirichlet_def, ht,
    MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht]

theorem reducedTimeUxL1_dirichlet_zero_t (a b α₁ : ℝ) (g₁ g₁' rl1 rl1' : ℝ → ℝ) :
    reducedTimeUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' 0 = 0 :=
  reducedTimeUxL1_dirichlet_of_nonpos a b α₁ g₁ g₁' rl1 rl1' le_rfl

@[simp] theorem reducedTimeUxL1_dirichlet_zero_a (b α₁ : ℝ) (g₁ g₁' rl1 rl1' : ℝ → ℝ) (t : ℝ) :
    reducedTimeUxL1_dirichlet 0 b α₁ g₁ g₁' rl1 rl1' t = 0 := by
  simp [reducedTimeUxL1_dirichlet_def]

/-- Exact reduced-system time-domain right-boundary Dirichlet flux $u_{x,\mathrm{red}}(l_2, t)$
when $\beta_2 = 0$, expressed via `LaplaceTransform.dirichletFluxKernel`. -/
def reducedTimeUxL2_dirichlet (a b α₂ : ℝ) (g₂ g₂' rl2 rl2' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / a) * (g₂ 0 / α₂ - 2 * rl2 0) * LaplaceTransform.dirichletFluxKernel b t +
    (1 / a) * MeasureTheory.posConvolution (LaplaceTransform.dirichletFluxKernel b)
      (fun τ ↦ g₂' τ / α₂ - 2 * rl2' τ)
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t

theorem reducedTimeUxL2_dirichlet_def (a b α₂ : ℝ) (g₂ g₂' rl2 rl2' : ℝ → ℝ) (t : ℝ) :
    reducedTimeUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' t =
      (1 / a) * (g₂ 0 / α₂ - 2 * rl2 0) * LaplaceTransform.dirichletFluxKernel b t +
        (1 / a) * MeasureTheory.posConvolution (LaplaceTransform.dirichletFluxKernel b)
          (fun τ ↦ g₂' τ / α₂ - 2 * rl2' τ)
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t := rfl

@[simp] theorem reducedTimeUxL2_dirichlet_of_nonpos (a b α₂ : ℝ) (g₂ g₂' rl2 rl2' : ℝ → ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    reducedTimeUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' t = 0 := by
  simp [reducedTimeUxL2_dirichlet_def, ht,
    MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht]

theorem reducedTimeUxL2_dirichlet_zero_t (a b α₂ : ℝ) (g₂ g₂' rl2 rl2' : ℝ → ℝ) :
    reducedTimeUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' 0 = 0 :=
  reducedTimeUxL2_dirichlet_of_nonpos a b α₂ g₂ g₂' rl2 rl2' le_rfl

@[simp] theorem reducedTimeUxL2_dirichlet_zero_a (b α₂ : ℝ) (g₂ g₂' rl2 rl2' : ℝ → ℝ) (t : ℝ) :
    reducedTimeUxL2_dirichlet 0 b α₂ g₂ g₂' rl2 rl2' t = 0 := by
  simp [reducedTimeUxL2_dirichlet_def]

/-! #### Operational Laplace Matching for Reduced-System Time-Domain Traces -/

private lemma scaled_robinKernel_spec (c b κ p : ℝ) (hκ : κ ^ 2 < b + p) :
    (AEStronglyMeasurable
        (fun τ : ℝ ↦ c * (Real.exp (-b * τ) * LaplaceTransform.robinResolventKernel κ τ))
        (volume.restrict (Ioi 0)) ∧
      IntegrableOn
        (fun τ : ℝ ↦ Real.exp (-p * τ) *
          (c * (Real.exp (-b * τ) * LaplaceTransform.robinResolventKernel κ τ)))
        (Ioi 0)) ∧
    LaplaceTransform.realLaplaceTransform
      (fun τ : ℝ ↦ c * (Real.exp (-b * τ) * LaplaceTransform.robinResolventKernel κ τ)) p =
      c * (Real.sqrt (b + p) - κ)⁻¹ := by
  have hm : Measurable fun τ : ℝ ↦ c * (Real.exp (-b * τ) *
      ((Real.sqrt (Real.pi * τ))⁻¹ +
        κ * Real.exp (κ ^ 2 * τ) * TauCeti.Real.erfc (-κ * Real.sqrt τ))) :=
    measurable_const.mul ((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).mul
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv.add
        ((measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id))).mul
          (TauCeti.Real.continuous_erfc.measurable.comp
            (measurable_const.mul Real.continuous_sqrt.measurable)))))
  refine ⟨⟨hm.aestronglyMeasurable.congr (Eventually.of_forall fun τ ↦ by
      dsimp only; rw [LaplaceTransform.robinResolventKernel_def]),
    integrableOn_exp_neg_mul_const_mul
      (LaplaceTransform.integrableOn_exp_neg_mul_robinResolventKernel hκ)⟩, ?_⟩
  rw [LaplaceTransform.realLaplaceTransform_const_mul,
    LaplaceTransform.realLaplaceTransform_exp_neg_mul_robinResolventKernel hκ]

private lemma aestronglyMeasurable_dirichletFluxKernel (b : ℝ) :
    AEStronglyMeasurable (LaplaceTransform.dirichletFluxKernel b) (volume.restrict (Ioi 0)) := by
  let g : ℝ → ℝ := fun τ ↦ (Real.sqrt (Real.pi * τ))⁻¹ * Real.exp (-b * τ)
  have hg_int : ∀ t : ℝ, IntervalIntegrable g volume 0 t := fun t ↦ by
    refine ((intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ))
      (by norm_num)).continuousOn_mul (by fun_prop : Continuous fun τ : ℝ ↦
        (Real.sqrt Real.pi)⁻¹ * Real.exp (-b * τ)).continuousOn).congr fun τ hτ ↦ ?_
    rcases le_total 0 t with ht | ht
    · rw [uIoc_of_le ht] at hτ
      have hτ_pos : 0 < τ := (mem_Ioc.mp hτ).1
      dsimp only [g]
      rw [Real.sqrt_mul Real.pi_pos.le τ, Real.sqrt_eq_rpow τ, Real.rpow_neg hτ_pos.le]; ring
    · rw [uIoc_of_ge ht] at hτ
      have hτ_le : τ ≤ 0 := (mem_Ioc.mp hτ).2
      have hrpow0 : τ ^ (-(1 / 2 : ℝ)) = 0 := by
        rcases eq_or_lt_of_le hτ_le with rfl | hτ_neg
        · exact Real.zero_rpow (by norm_num)
        · rw [Real.rpow_def_of_neg hτ_neg, show -(1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) by ring,
            Real.cos_neg, Real.cos_pi_div_two, mul_zero]
      dsimp only [g]
      rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hτ_le),
        hrpow0]; ring
  have hg_nn : ∀ τ : ℝ, 0 ≤ g τ := fun τ ↦ by
    dsimp only [g]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  let J : ℝ → ℝ := fun t ↦ if 0 ≤ t then ∫ τ in (0 : ℝ)..t, g τ else 0
  have hJ_mono : Monotone J := fun t₁ t₂ h12 ↦ by
    dsimp only [J]
    split_ifs with h1 h2 h2
    · linarith [intervalIntegral.integral_interval_sub_left (hg_int t₂) (hg_int t₁),
        intervalIntegral.integral_nonneg (μ := volume) h12 fun τ _ ↦ hg_nn τ]
    · exact absurd (h1.trans h12) h2
    · exact intervalIntegral.integral_nonneg h2 fun τ _ ↦ hg_nn τ
    · exact le_rfl
  have h1_meas : Measurable g :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  exact ((h1_meas.aestronglyMeasurable.restrict).add
    (((measurable_const (a := b)).mul
      hJ_mono.measurable).aestronglyMeasurable.restrict)).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      dsimp only [Pi.add_apply, Pi.mul_apply, J]; rw [LaplaceTransform.dirichletFluxKernel_def]
      split_ifs with h0
      · rfl
      · exact absurd (mem_Ioi.mp ht).le h0)

private lemma robin_denom_ne_zero {κ b p : ℝ} (hκ : κ ^ 2 < b + p) :
    Real.sqrt (b + p) - κ ≠ 0 := fun h ↦ by
  have hsq : Real.sqrt (b + p) = κ := sub_eq_zero.mp h
  have hle : (0 : ℝ) ≤ b + p := (sq_nonneg κ).trans hκ.le
  rw [← hsq, Real.sq_sqrt hle] at hκ
  exact lt_irrefl _ hκ

private lemma robin_scaled_denom_ne_zero {a α β b p : ℝ} (hβ : β ≠ 0)
    (hκ : (a * α / β) ^ 2 < b + p) :
    β * Real.sqrt (b + p) - a * α ≠ 0 := fun h ↦
  robin_denom_ne_zero hκ (by
    rw [sub_eq_zero, eq_div_iff hβ, mul_comm]
    exact sub_eq_zero.mp h)

private lemma robin_scaled_denom_add_ne_zero {a α β b p : ℝ} (hβ : β ≠ 0)
    (hκ : (a * α / β) ^ 2 < b + p) :
    a * α + β * Real.sqrt (b + p) ≠ 0 := fun h ↦ by
  have hκ' : (-(a * α / β)) ^ 2 < b + p := by simpa only [neg_sq] using hκ
  refine robin_denom_ne_zero hκ' ?_
  rw [sub_neg_eq_add, add_eq_zero_iff_eq_neg, ← neg_div, eq_div_iff hβ, mul_comm,
    ← add_eq_zero_iff_eq_neg, add_comm]
  exact h

/-- Operational Laplace transform of `reducedTimeUL1` for $\beta_1 \ne 0$. -/
theorem realLaplaceTransform_reducedTimeUL1 (a b α₁ β₁ : ℝ) (hβ₁ : β₁ ≠ 0)
    {g₁ rl1 : ℝ → ℝ} {p : ℝ} (hκ : (a * α₁ / β₁) ^ 2 < b + p)
    (hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Ioi 0)))
    (hrl1_meas : AEStronglyMeasurable rl1 (volume.restrict (Ioi 0)))
    (hg₁_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g₁ t) (Ioi 0))
    (hrl1_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * rl1 t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (reducedTimeUL1 a b α₁ β₁ g₁ rl1) p =
      (-a / (β₁ * Real.sqrt (b + p) - a * α₁)) * LaplaceTransform.realLaplaceTransform g₁ p +
        (2 * Real.sqrt (b + p) * β₁ / (β₁ * Real.sqrt (b + p) - a * α₁)) *
          LaplaceTransform.realLaplaceTransform rl1 p := by
  obtain ⟨hk1, hl1⟩ := scaled_robinKernel_spec (-(a / β₁)) b (a * α₁ / β₁) p hκ
  obtain ⟨hk2, hl2⟩ := scaled_robinKernel_spec (2 * (a * α₁ / β₁)) b (a * α₁ / β₁) p hκ
  rw [show reducedTimeUL1 a b α₁ β₁ g₁ rl1 = _ from funext (reducedTimeUL1_def a b α₁ β₁ g₁ rl1),
    realLaplaceTransform_robin_value_combo hk1 hk2 hg₁_meas hrl1_meas hg₁_int hrl1_int, hl1, hl2]
  field_simp [hβ₁, robin_scaled_denom_ne_zero hβ₁ hκ]; ring

/-- Operational Laplace transform of `reducedTimeUL2` for $\beta_2 \ne 0$. -/
theorem realLaplaceTransform_reducedTimeUL2 (a b α₂ β₂ : ℝ) (hβ₂ : β₂ ≠ 0)
    {g₂ rl2 : ℝ → ℝ} {p : ℝ} (hκ : (a * α₂ / β₂) ^ 2 < b + p)
    (hg₂_meas : AEStronglyMeasurable g₂ (volume.restrict (Ioi 0)))
    (hrl2_meas : AEStronglyMeasurable rl2 (volume.restrict (Ioi 0)))
    (hg₂_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g₂ t) (Ioi 0))
    (hrl2_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * rl2 t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (reducedTimeUL2 a b α₂ β₂ g₂ rl2) p =
      (a / (β₂ * Real.sqrt (b + p) + α₂ * a)) * LaplaceTransform.realLaplaceTransform g₂ p +
        (2 * Real.sqrt (b + p) * β₂ / (β₂ * Real.sqrt (b + p) + α₂ * a)) *
          LaplaceTransform.realLaplaceTransform rl2 p := by
  have hκ' : (-(a * α₂ / β₂)) ^ 2 < b + p := by simpa only [neg_sq] using hκ
  obtain ⟨hk1, hl1⟩ := scaled_robinKernel_spec (a / β₂) b (-(a * α₂ / β₂)) p hκ'
  obtain ⟨hk2, hl2⟩ := scaled_robinKernel_spec (-2 * (α₂ * a / β₂)) b (-(a * α₂ / β₂)) p hκ'
  rw [show reducedTimeUL2 a b α₂ β₂ g₂ rl2 = _ from funext (reducedTimeUL2_def a b α₂ β₂ g₂ rl2),
    realLaplaceTransform_robin_value_combo hk1 hk2 hg₂_meas hrl2_meas hg₂_int hrl2_int, hl1, hl2]
  have hden : β₂ * Real.sqrt (b + p) + a * α₂ ≠ 0 := by
    rw [add_comm]; exact robin_scaled_denom_add_ne_zero hβ₂ hκ
  simp only [sub_neg_eq_add, mul_comm α₂ a]
  rw [show Real.sqrt (b + p) + a * α₂ / β₂ = (β₂ * Real.sqrt (b + p) + a * α₂) / β₂ by
    field_simp [hβ₂]]
  field_simp [hβ₂, hden]; ring

/-- Operational Laplace transform of `reducedTimeUxL1` for $\beta_1 \ne 0$. -/
theorem realLaplaceTransform_reducedTimeUxL1 (a b α₁ β₁ : ℝ) (hβ₁ : β₁ ≠ 0)
    {g₁ rl1 : ℝ → ℝ} {p : ℝ} (hκ : (a * α₁ / β₁) ^ 2 < b + p)
    (hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Ioi 0)))
    (hrl1_meas : AEStronglyMeasurable rl1 (volume.restrict (Ioi 0)))
    (hg₁_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g₁ t) (Ioi 0))
    (hrl1_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * rl1 t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (reducedTimeUxL1 a b α₁ β₁ g₁ rl1) p =
      (Real.sqrt (b + p) / (β₁ * Real.sqrt (b + p) - a * α₁)) *
          LaplaceTransform.realLaplaceTransform g₁ p +
        (-2 * α₁ * Real.sqrt (b + p) / (β₁ * Real.sqrt (b + p) - a * α₁)) *
          LaplaceTransform.realLaplaceTransform rl1 p := by
  obtain ⟨hk1, hl1⟩ := scaled_robinKernel_spec (a * α₁ / β₁ ^ 2) b (a * α₁ / β₁) p hκ
  obtain ⟨hk2, hl2⟩ :=
    scaled_robinKernel_spec (-2 * (α₁ ^ 2 * a / β₁ ^ 2)) b (a * α₁ / β₁) p hκ
  rw [show reducedTimeUxL1 a b α₁ β₁ g₁ rl1 = _ from
      funext (reducedTimeUxL1_def a b α₁ β₁ g₁ rl1),
    realLaplaceTransform_robin_flux_combo hk1 hk2 hg₁_meas hrl1_meas hg₁_int hrl1_int, hl1, hl2]
  field_simp [hβ₁, robin_scaled_denom_ne_zero hβ₁ hκ]; ring

/-- Operational Laplace transform of `reducedTimeUxL2` for $\beta_2 \ne 0$. -/
theorem realLaplaceTransform_reducedTimeUxL2 (a b α₂ β₂ : ℝ) (hβ₂ : β₂ ≠ 0)
    {g₂ rl2 : ℝ → ℝ} {p : ℝ} (hκ : (a * α₂ / β₂) ^ 2 < b + p)
    (hg₂_meas : AEStronglyMeasurable g₂ (volume.restrict (Ioi 0)))
    (hrl2_meas : AEStronglyMeasurable rl2 (volume.restrict (Ioi 0)))
    (hg₂_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g₂ t) (Ioi 0))
    (hrl2_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * rl2 t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (reducedTimeUxL2 a b α₂ β₂ g₂ rl2) p =
      (Real.sqrt (b + p) / (β₂ * Real.sqrt (b + p) + α₂ * a)) *
          LaplaceTransform.realLaplaceTransform g₂ p +
        (-2 * α₂ * Real.sqrt (b + p) / (β₂ * Real.sqrt (b + p) + α₂ * a)) *
          LaplaceTransform.realLaplaceTransform rl2 p := by
  have hκ' : (-(a * α₂ / β₂)) ^ 2 < b + p := by simpa only [neg_sq] using hκ
  obtain ⟨hk1, hl1⟩ := scaled_robinKernel_spec (-(α₂ * a / β₂ ^ 2)) b (-(a * α₂ / β₂)) p hκ'
  obtain ⟨hk2, hl2⟩ :=
    scaled_robinKernel_spec (2 * (α₂ ^ 2 * a / β₂ ^ 2)) b (-(a * α₂ / β₂)) p hκ'
  rw [show reducedTimeUxL2 a b α₂ β₂ g₂ rl2 = _ from
      funext (reducedTimeUxL2_def a b α₂ β₂ g₂ rl2),
    realLaplaceTransform_robin_flux_combo hk1 hk2 hg₂_meas hrl2_meas hg₂_int hrl2_int, hl1, hl2]
  have hden : β₂ * Real.sqrt (b + p) + a * α₂ ≠ 0 := by
    rw [add_comm]; exact robin_scaled_denom_add_ne_zero hβ₂ hκ
  simp only [sub_neg_eq_add, mul_comm α₂ a]
  rw [show Real.sqrt (b + p) + a * α₂ / β₂ = (β₂ * Real.sqrt (b + p) + a * α₂) / β₂ by
    field_simp [hβ₂]]
  field_simp [hβ₂, hden]; ring

/-- Operational Laplace transform of `reducedTimeUxL1_dirichlet` ($\beta_1 = 0$). -/
theorem realLaplaceTransform_reducedTimeUxL1_dirichlet (a b α₁ : ℝ)
    (ha : a ≠ 0) (hα₁ : α₁ ≠ 0) {g₁ g₁' rl1 rl1' : ℝ → ℝ} {p : ℝ}
    (hp : 0 < p) (hbp : 0 < b + p)
    (hg₁_meas : AEStronglyMeasurable g₁' (volume.restrict (Ioi 0)))
    (hg₁_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g₁' volume 0 t)
    (hg₁_ev : IntegrableOn (fun t ↦ Real.exp (-p * t) * g₁' t) (Ioi 0))
    (hg₁_ftc : ∀ t > (0 : ℝ), g₁ t = g₁ 0 + ∫ τ in (0 : ℝ)..t, g₁' τ)
    (hr₁_meas : AEStronglyMeasurable rl1' (volume.restrict (Ioi 0)))
    (hr₁_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable rl1' volume 0 t)
    (hr₁_ev : IntegrableOn (fun t ↦ Real.exp (-p * t) * rl1' t) (Ioi 0))
    (hr₁_ftc : ∀ t > (0 : ℝ), rl1 t = rl1 0 + ∫ τ in (0 : ℝ)..t, rl1' τ) :
    LaplaceTransform.realLaplaceTransform
      (reducedTimeUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1') p =
      (Real.sqrt (b + p) / a) *
        (2 * LaplaceTransform.realLaplaceTransform rl1 p -
          LaplaceTransform.realLaplaceTransform g₁ p / α₁) := by
  obtain ⟨hh_meas, hh_int, hh_lap⟩ :=
    dirichlet_combo_laplace (c₁ := -α₁⁻¹) (c₂ := 2) hg₁_meas hr₁_meas hg₁_ev hr₁_ev
  have hg_lap := LaplaceTransform.realLaplaceTransform_add_intervalIntegral
    (c₀ := g₁ 0) hg₁_meas hg₁_int hg₁_ev hp hg₁_ftc
  have hr_lap := LaplaceTransform.realLaplaceTransform_add_intervalIntegral
    (c₀ := rl1 0) hr₁_meas hr₁_int hr₁_ev hp hr₁_ftc
  rw [show reducedTimeUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' = fun t ↦
      (1 / a) * (-(g₁ 0 / α₁) + 2 * rl1 0) * LaplaceTransform.dirichletFluxKernel b t +
        (1 / a) * MeasureTheory.posConvolution (LaplaceTransform.dirichletFluxKernel b)
          (fun τ ↦ -α₁⁻¹ * g₁' τ + 2 * rl1' τ)
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t from
      funext fun t ↦ by
        rw [reducedTimeUxL1_dirichlet_def,
          show (fun τ ↦ -(g₁' τ / α₁) + 2 * rl1' τ) =
            (fun τ ↦ -α₁⁻¹ * g₁' τ + 2 * rl1' τ) from
            funext fun τ ↦ by simp only [div_eq_inv_mul]; ring],
    realLaplaceTransform_dirichlet_flux_combo (1 / a) (-(g₁ 0 / α₁) + 2 * rl1 0)
      (aestronglyMeasurable_dirichletFluxKernel b) hh_meas
      (LaplaceTransform.integrableOn_exp_neg_mul_dirichletFluxKernel hp hbp) hh_int,
    LaplaceTransform.realLaplaceTransform_dirichletFluxKernel hp hbp, hh_lap, hg_lap.2, hr_lap.2]
  field_simp [ha, hα₁, hp.ne']; ring

/-- Operational Laplace transform of `reducedTimeUxL2_dirichlet` ($\beta_2 = 0$). -/
theorem realLaplaceTransform_reducedTimeUxL2_dirichlet (a b α₂ : ℝ)
    (ha : a ≠ 0) (hα₂ : α₂ ≠ 0) {g₂ g₂' rl2 rl2' : ℝ → ℝ} {p : ℝ}
    (hp : 0 < p) (hbp : 0 < b + p)
    (hg₂_meas : AEStronglyMeasurable g₂' (volume.restrict (Ioi 0)))
    (hg₂_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g₂' volume 0 t)
    (hg₂_ev : IntegrableOn (fun t ↦ Real.exp (-p * t) * g₂' t) (Ioi 0))
    (hg₂_ftc : ∀ t > (0 : ℝ), g₂ t = g₂ 0 + ∫ τ in (0 : ℝ)..t, g₂' τ)
    (hr₂_meas : AEStronglyMeasurable rl2' (volume.restrict (Ioi 0)))
    (hr₂_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable rl2' volume 0 t)
    (hr₂_ev : IntegrableOn (fun t ↦ Real.exp (-p * t) * rl2' t) (Ioi 0))
    (hr₂_ftc : ∀ t > (0 : ℝ), rl2 t = rl2 0 + ∫ τ in (0 : ℝ)..t, rl2' τ) :
    LaplaceTransform.realLaplaceTransform
      (reducedTimeUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2') p =
      (Real.sqrt (b + p) / a) *
        (LaplaceTransform.realLaplaceTransform g₂ p / α₂ -
          2 * LaplaceTransform.realLaplaceTransform rl2 p) := by
  obtain ⟨hh_meas, hh_int, hh_lap⟩ :=
    dirichlet_combo_laplace (c₁ := α₂⁻¹) (c₂ := -2) hg₂_meas hr₂_meas hg₂_ev hr₂_ev
  have hg_lap := LaplaceTransform.realLaplaceTransform_add_intervalIntegral
    (c₀ := g₂ 0) hg₂_meas hg₂_int hg₂_ev hp hg₂_ftc
  have hr_lap := LaplaceTransform.realLaplaceTransform_add_intervalIntegral
    (c₀ := rl2 0) hr₂_meas hr₂_int hr₂_ev hp hr₂_ftc
  rw [show reducedTimeUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' = fun t ↦
      (1 / a) * (g₂ 0 / α₂ - 2 * rl2 0) * LaplaceTransform.dirichletFluxKernel b t +
        (1 / a) * MeasureTheory.posConvolution (LaplaceTransform.dirichletFluxKernel b)
          (fun τ ↦ α₂⁻¹ * g₂' τ + -2 * rl2' τ)
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t from
      funext fun t ↦ by
        rw [reducedTimeUxL2_dirichlet_def,
          show (fun τ ↦ g₂' τ / α₂ - 2 * rl2' τ) =
            (fun τ ↦ α₂⁻¹ * g₂' τ + -2 * rl2' τ) from
            funext fun τ ↦ by simp only [div_eq_inv_mul]; ring],
    realLaplaceTransform_dirichlet_flux_combo (1 / a) (g₂ 0 / α₂ - 2 * rl2 0)
      (aestronglyMeasurable_dirichletFluxKernel b) hh_meas
      (LaplaceTransform.integrableOn_exp_neg_mul_dirichletFluxKernel hp hbp) hh_int,
    LaplaceTransform.realLaplaceTransform_dirichletFluxKernel hp hbp, hh_lap, hg_lap.2, hr_lap.2]
  field_simp [ha, hα₂, hp.ne']; ring

/-! #### Rigorous Time-Domain Short-Time Error Bounds Across Cases 1--4 -/

private lemma abs_posConvolution_kernel_sub_le
    {k k₀ g : ℝ → ℝ} {α T₀ C M : ℝ} (hα : 0 ≤ α) (hT₀ : 0 < T₀)
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ioi 0)))
    (hk₀_meas : AEStronglyMeasurable k₀ (volume.restrict (Ioi 0)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T₀)))
    (hk_bound : ∀ τ ∈ Ioc (0 : ℝ) (T₀ + 1), |k τ - k₀ τ| ≤ C * τ ^ α)
    (hg_bound : ∀ s ∈ Icc (0 : ℝ) T₀, |g s| ≤ M)
    {Δt : ℝ} (hΔt : Δt ∈ Ioc (0 : ℝ) T₀) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) Δt) :
    |MeasureTheory.posConvolution k g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
      MeasureTheory.posConvolution k₀ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t| ≤
      (C * max M 0 / (α + 1)) * t ^ (α + 1) ∧
    |MeasureTheory.posConvolution k g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
      MeasureTheory.posConvolution k₀ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t| ≤
      (C * max M 0 / (α + 1)) * Δt ^ (α + 1) := by
  let gIcc : ℝ → ℝ := (Icc (0 : ℝ) T₀).indicator g
  have hae : (Ioo (0 : ℝ) T₀).indicator g =ᵐ[volume] gIcc := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (measure_singleton 0) (measure_singleton T₀))
    by_contra hnot
    simp only [mem_union, mem_singleton_iff, not_or] at hnot
    apply hx
    by_cases hx0 : 0 < x <;> by_cases hxT : x < T₀
    · simp [gIcc, show x ∈ Ioo 0 T₀ from ⟨hx0, hxT⟩,
        show x ∈ Icc 0 T₀ from ⟨hx0.le, hxT.le⟩]
    · simp [gIcc, show x ∉ Ioo 0 T₀ from fun h ↦ hxT h.2,
        show x ∉ Icc 0 T₀ from fun h ↦ hxT (lt_of_le_of_ne h.2 hnot.2)]
    · simp [gIcc, show x ∉ Ioo 0 T₀ from fun h ↦ hx0 h.1,
        show x ∉ Icc 0 T₀ from fun h ↦ hx0 (lt_of_le_of_ne h.1 (Ne.symm hnot.1))]
    · simp [gIcc, show x ∉ Ioo 0 T₀ from fun h ↦ hx0 h.1,
        show x ∉ Icc 0 T₀ from fun h ↦ hx0 (lt_of_le_of_ne h.1 (Ne.symm hnot.1))]
  have hgIcc_meas : AEStronglyMeasurable gIcc (volume.restrict (Ioo 0 (T₀ + 1))) :=
    (((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hg_meas).congr hae).restrict
  have hgIcc_bound : ∀ s ∈ Icc (0 : ℝ) (T₀ + 1), |gIcc s| ≤ max M 0 := fun s _ ↦ by
    dsimp only [gIcc]; rw [Set.indicator_apply]
    split_ifs with hs
    · exact (hg_bound s hs).trans (le_max_left M 0)
    · simp
  have hconv_eq : ∀ f : ℝ → ℝ,
      MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t =
        MeasureTheory.posConvolution f gIcc
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t :=
    fun f ↦ by
      rw [MeasureTheory.posConvolution_mul_apply_of_pos _ _ ht.1,
        MeasureTheory.posConvolution_mul_apply_of_pos _ _ ht.1]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht.1.le] at hτ
      have hmem : t - τ ∈ Icc (0 : ℝ) T₀ := ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1, ht.2, hΔt.2]⟩
      dsimp only [gIcc]
      rw [Set.indicator_of_mem hmem]
  rw [hconv_eq k, hconv_eq k₀]
  have h1 := LaplaceTransform.abs_posConvolution_sub_le_of_rpow hα (by linarith)
    (hk_meas.mono_set Ioo_subset_Ioi_self) (hk₀_meas.mono_set Ioo_subset_Ioi_self)
    hgIcc_meas (fun τ hτ ↦ hk_bound τ (Ioo_subset_Ioc_self hτ)) hgIcc_bound
    ⟨ht.1, by linarith [ht.2, hΔt.2]⟩
  refine ⟨h1, ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · exact h1
  · exact LaplaceTransform.abs_posConvolution_sub_le_of_rpow_horizon hα hΔt.1
      (hk_meas.mono_set Ioo_subset_Ioi_self) (hk₀_meas.mono_set Ioo_subset_Ioi_self)
      (hgIcc_meas.mono_set (Ioo_subset_Ioo_right (by linarith [hΔt.2])))
      (fun τ hτ ↦ hk_bound τ ⟨hτ.1, by linarith [hτ.2, hΔt.2]⟩)
      (fun s hs ↦ hgIcc_bound s ⟨hs.1, by linarith [hs.2, hΔt.2]⟩) ⟨ht.1, ht_lt⟩

private lemma exists_abs_robin_conv_sub_le (c κ b T₀ : ℝ) {M : ℝ} (k₀ g : ℝ → ℝ) (hT₀ : 0 < T₀)
    (hk₀_meas : AEStronglyMeasurable k₀ (volume.restrict (Ioi 0)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T₀)))
    (hg_bound : ∀ s ∈ Icc (0 : ℝ) T₀, |g s| ≤ M)
    (hk_eq : ∀ τ : ℝ, 0 < τ →
      k₀ τ = c * ((Real.sqrt (Real.pi * τ))⁻¹ + κ +
        (2 * κ ^ 2 - b) * Real.sqrt (τ / Real.pi))) :
    ∃ A ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      |MeasureTheory.posConvolution
          (fun τ ↦ c * (Real.exp (-b * τ) * LaplaceTransform.robinResolventKernel κ τ))
          g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
        MeasureTheory.posConvolution k₀ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t| ≤
        A * t ^ 2 := by
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ :=
    LaplaceTransform.abs_exp_neg_mul_robinResolventKernel_sub_le κ b (T₀ + 1)
  let A : ℝ := |c| * C₀ * max M 0 / 2
  refine ⟨A, by positivity, fun Δt hΔt t ht ↦ ?_⟩
  have hk_bound : ∀ τ ∈ Ioc (0 : ℝ) (T₀ + 1),
      |c * (Real.exp (-b * τ) * LaplaceTransform.robinResolventKernel κ τ) - k₀ τ| ≤
        (|c| * C₀) * τ ^ (1 : ℝ) := fun τ hτ ↦ by
    rw [hk_eq τ hτ.1, ← mul_sub, abs_mul, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left (hC₀ τ hτ) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm
  have hconv := (abs_posConvolution_kernel_sub_le zero_le_one hT₀
    (scaled_robinKernel_spec c b κ (κ ^ 2 + |b| + 1) (by linarith [neg_abs_le b])).1.1
    hk₀_meas hg_meas hk_bound hg_bound hΔt ht).1
  refine hconv.trans_eq ?_
  rw [show (1 : ℝ) + 1 = (2 : ℝ) by norm_num, Real.rpow_two]

private lemma exists_abs_robin_pair_sub_le (c₁ c₂ κ b T₀ : ℝ) {M₁ M₂ : ℝ} (k₀₁ k₀₂ g r : ℝ → ℝ)
    (hT₀ : 0 < T₀)
    (hk₀₁_meas : AEStronglyMeasurable k₀₁ (volume.restrict (Ioi 0)))
    (hk₀₂_meas : AEStronglyMeasurable k₀₂ (volume.restrict (Ioi 0)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T₀)))
    (hg_bound : ∀ s ∈ Icc (0 : ℝ) T₀, |g s| ≤ M₁)
    (hr_meas : AEStronglyMeasurable r (volume.restrict (Ioo 0 T₀)))
    (hr_bound : ∀ s ∈ Icc (0 : ℝ) T₀, |r s| ≤ M₂)
    (hk₁_eq : ∀ τ : ℝ, 0 < τ →
      k₀₁ τ = c₁ * ((Real.sqrt (Real.pi * τ))⁻¹ + κ +
        (2 * κ ^ 2 - b) * Real.sqrt (τ / Real.pi)))
    (hk₂_eq : ∀ τ : ℝ, 0 < τ →
      k₀₂ τ = c₂ * ((Real.sqrt (Real.pi * τ))⁻¹ + κ +
        (2 * κ ^ 2 - b) * Real.sqrt (τ / Real.pi))) :
    ∃ C ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      |(MeasureTheory.posConvolution
          (fun τ ↦ c₁ * (Real.exp (-b * τ) * LaplaceTransform.robinResolventKernel κ τ))
          g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
        MeasureTheory.posConvolution k₀₁ g
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) +
       (MeasureTheory.posConvolution
          (fun τ ↦ c₂ * (Real.exp (-b * τ) * LaplaceTransform.robinResolventKernel κ τ))
          r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
        MeasureTheory.posConvolution k₀₂ r
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t)| ≤
        C * t ^ 2 ∧
      |(MeasureTheory.posConvolution
          (fun τ ↦ c₁ * (Real.exp (-b * τ) * LaplaceTransform.robinResolventKernel κ τ))
          g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
        MeasureTheory.posConvolution k₀₁ g
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) +
       (MeasureTheory.posConvolution
          (fun τ ↦ c₂ * (Real.exp (-b * τ) * LaplaceTransform.robinResolventKernel κ τ))
          r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
        MeasureTheory.posConvolution k₀₂ r
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t)| ≤
        C * Δt := by
  obtain ⟨A₁, hA₁_nonneg, hA₁⟩ :=
    exists_abs_robin_conv_sub_le c₁ κ b T₀ k₀₁ g hT₀ hk₀₁_meas hg_meas hg_bound hk₁_eq
  obtain ⟨A₂, hA₂_nonneg, hA₂⟩ :=
    exists_abs_robin_conv_sub_le c₂ κ b T₀ k₀₂ r hT₀ hk₀₂_meas hr_meas hr_bound hk₂_eq
  let C : ℝ := max (A₁ + A₂) ((A₁ + A₂) * T₀)
  refine ⟨C, le_trans (add_nonneg hA₁_nonneg hA₂_nonneg) (le_max_left _ _), fun Δt hΔt t ht ↦ ?_⟩
  have hpt :
      |(MeasureTheory.posConvolution
          (fun τ ↦ c₁ * (Real.exp (-b * τ) * LaplaceTransform.robinResolventKernel κ τ))
          g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
        MeasureTheory.posConvolution k₀₁ g
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) +
       (MeasureTheory.posConvolution
          (fun τ ↦ c₂ * (Real.exp (-b * τ) * LaplaceTransform.robinResolventKernel κ τ))
          r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
        MeasureTheory.posConvolution k₀₂ r
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t)| ≤ (A₁ + A₂) * t ^ 2 := by
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ A₁ * t ^ 2 + A₂ * t ^ 2 := add_le_add (hA₁ Δt hΔt t ht) (hA₂ Δt hΔt t ht)
      _ = (A₁ + A₂) * t ^ 2 := by ring
  have ht_sq : t ^ 2 ≤ T₀ * Δt := by nlinarith [ht.1, ht.2, hΔt.2]
  refine ⟨hpt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t)), ?_⟩
  calc _ ≤ (A₁ + A₂) * t ^ 2 := hpt
    _ ≤ (A₁ + A₂) * (T₀ * Δt) :=
      mul_le_mul_of_nonneg_left ht_sq (add_nonneg hA₁_nonneg hA₂_nonneg)
    _ = ((A₁ + A₂) * T₀) * Δt := by ring
    _ ≤ C * Δt := mul_le_mul_of_nonneg_right (le_max_right _ _) hΔt.1.le

private lemma aestronglyMeasurable_of_threeTerm_eq {k : ℝ → ℝ} (c₁ c₂ c₃ : ℝ)
    (hk : ∀ t, k t = c₁ / Real.sqrt (Real.pi * t) + c₂ + 2 * c₃ * Real.sqrt (t / Real.pi)) :
    AEStronglyMeasurable k (volume.restrict (Ioi 0)) :=
  (aestronglyMeasurable_threeTerm c₁ c₂ c₃).congr (Eventually.of_forall fun t ↦ (hk t).symm)

/-- Sharp $O(t^2)$ and uniform $O(\Delta t)$ short-time error bound for `timeApproxUL1` relative
to `reducedTimeUL1` when $\beta_1 \ne 0$. -/
theorem exists_abs_reducedTimeUL1_sub_le (a b α₁ β₁ T₀ : ℝ) (hβ₁ : β₁ ≠ 0) (hT₀ : 0 < T₀)
    {g₁ rl1 : ℝ → ℝ}
    (hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Ioo 0 T₀)))
    (hg₁_bdd : ∃ M₁, ∀ s ∈ Icc (0 : ℝ) T₀, |g₁ s| ≤ M₁)
    (hrl1_meas : AEStronglyMeasurable rl1 (volume.restrict (Ioo 0 T₀)))
    (hrl1_bdd : ∃ M₂, ∀ s ∈ Icc (0 : ℝ) T₀, |rl1 s| ≤ M₂) :
    ∃ C ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      |reducedTimeUL1 a b α₁ β₁ g₁ rl1 t - timeApproxUL1 a b α₁ β₁ g₁ rl1 t| ≤ C * t ^ 2 ∧
      |reducedTimeUL1 a b α₁ β₁ g₁ rl1 t - timeApproxUL1 a b α₁ β₁ g₁ rl1 t| ≤ C * Δt := by
  obtain ⟨M₁, hM₁⟩ := hg₁_bdd
  obtain ⟨M₂, hM₂⟩ := hrl1_bdd
  obtain ⟨C, hC_nonneg, hC⟩ := exists_abs_robin_pair_sub_le
    (-(a / β₁)) (2 * (a * α₁ / β₁)) (a * α₁ / β₁) b T₀
    (timeKernelU1L1 a b α₁ β₁) (timeKernelU2L1 a b α₁ β₁) g₁ rl1 hT₀
    (aestronglyMeasurable_of_threeTerm_eq (-(a / β₁)) (-(a ^ 2 * α₁ / β₁ ^ 2))
      (((-2 * a ^ 2 * α₁ ^ 2 + b * β₁ ^ 2) * a / β₁ ^ 3) / 2)
      (fun t ↦ by rw [timeKernelU1L1_def]; ring))
    (aestronglyMeasurable_of_threeTerm_eq (2 * (a * α₁ / β₁)) (2 * (a ^ 2 * α₁ ^ 2 / β₁ ^ 2))
      (a * α₁ * (2 * a ^ 2 * α₁ ^ 2 - b * β₁ ^ 2) / β₁ ^ 3)
      (fun t ↦ by rw [timeKernelU2L1_def]; ring))
    hg₁_meas hM₁ hrl1_meas hM₂
    (fun τ _ ↦ by
      rw [timeKernelU1L1_def]; simp only [div_eq_mul_inv, mul_inv]
      generalize (Real.sqrt (Real.pi * τ))⁻¹ = s; generalize Real.sqrt (τ / Real.pi) = r
      field_simp [hβ₁]; ring)
    (fun τ _ ↦ by
      rw [timeKernelU2L1_def]; simp only [div_eq_mul_inv, mul_inv]
      generalize (Real.sqrt (Real.pi * τ))⁻¹ = s; generalize Real.sqrt (τ / Real.pi) = r
      field_simp [hβ₁])
  refine ⟨C, hC_nonneg, fun Δt hΔt t ht ↦ ?_⟩
  rw [reducedTimeUL1_def, timeApproxUL1_def]
  have hsub : ∀ x y u v z : ℝ, (x + y + z) - (u + v + z) = (x - u) + (y - v) :=
    fun _ _ _ _ _ ↦ by ring
  rw [hsub]; exact hC Δt hΔt t ht

/-- Sharp $O(t^2)$ and uniform $O(\Delta t)$ short-time error bound for `timeApproxUL2` relative
to `reducedTimeUL2` when $\beta_2 \ne 0$. -/
theorem exists_abs_reducedTimeUL2_sub_le (a b α₂ β₂ T₀ : ℝ) (hβ₂ : β₂ ≠ 0) (hT₀ : 0 < T₀)
    {g₂ rl2 : ℝ → ℝ}
    (hg₂_meas : AEStronglyMeasurable g₂ (volume.restrict (Ioo 0 T₀)))
    (hg₂_bdd : ∃ M₁, ∀ s ∈ Icc (0 : ℝ) T₀, |g₂ s| ≤ M₁)
    (hrl2_meas : AEStronglyMeasurable rl2 (volume.restrict (Ioo 0 T₀)))
    (hrl2_bdd : ∃ M₂, ∀ s ∈ Icc (0 : ℝ) T₀, |rl2 s| ≤ M₂) :
    ∃ C ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      |reducedTimeUL2 a b α₂ β₂ g₂ rl2 t - timeApproxUL2 a b α₂ β₂ g₂ rl2 t| ≤ C * t ^ 2 ∧
      |reducedTimeUL2 a b α₂ β₂ g₂ rl2 t - timeApproxUL2 a b α₂ β₂ g₂ rl2 t| ≤ C * Δt := by
  obtain ⟨M₁, hM₁⟩ := hg₂_bdd
  obtain ⟨M₂, hM₂⟩ := hrl2_bdd
  obtain ⟨C, hC_nonneg, hC⟩ := exists_abs_robin_pair_sub_le
    (a / β₂) (-2 * (α₂ * a / β₂)) (-(a * α₂ / β₂)) b T₀
    (timeKernelU1L2 a b α₂ β₂) (timeKernelU2L2 a b α₂ β₂) g₂ rl2 hT₀
    (aestronglyMeasurable_of_threeTerm_eq (a / β₂) (-(a ^ 2 * α₂ / β₂ ^ 2))
      ((a * (2 * a ^ 2 * α₂ ^ 2 - b * β₂ ^ 2) / β₂ ^ 3) / 2)
      (fun t ↦ by rw [timeKernelU1L2_def]; ring))
    (aestronglyMeasurable_of_threeTerm_eq (-2 * (α₂ * a / β₂)) (2 * (a ^ 2 * α₂ ^ 2 / β₂ ^ 2))
      ((-2 * a ^ 2 * α₂ ^ 2 + b * β₂ ^ 2) * α₂ * a / β₂ ^ 3)
      (fun t ↦ by rw [timeKernelU2L2_def]; ring))
    hg₂_meas hM₁ hrl2_meas hM₂
    (fun τ _ ↦ by
      rw [timeKernelU1L2_def]; simp only [div_eq_mul_inv, mul_inv]
      generalize (Real.sqrt (Real.pi * τ))⁻¹ = s; generalize Real.sqrt (τ / Real.pi) = r
      field_simp [hβ₂]; ring)
    (fun τ _ ↦ by
      rw [timeKernelU2L2_def]; simp only [div_eq_mul_inv, mul_inv]
      generalize (Real.sqrt (Real.pi * τ))⁻¹ = s; generalize Real.sqrt (τ / Real.pi) = r
      field_simp [hβ₂]; ring)
  refine ⟨C, hC_nonneg, fun Δt hΔt t ht ↦ ?_⟩
  rw [reducedTimeUL2_def, timeApproxUL2_def]
  have hsub : ∀ x y u v z : ℝ, (x + y + z) - (u + v + z) = (x - u) + (y - v) :=
    fun _ _ _ _ _ ↦ by ring
  rw [hsub]; exact hC Δt hΔt t ht

/-- Sharp $O(t^2)$ and uniform $O(\Delta t)$ short-time error bound for `timeApproxUxL1` relative
to `reducedTimeUxL1` when $\beta_1 \ne 0$. -/
theorem exists_abs_reducedTimeUxL1_sub_le (a b α₁ β₁ T₀ : ℝ) (hβ₁ : β₁ ≠ 0) (hT₀ : 0 < T₀)
    {g₁ rl1 : ℝ → ℝ}
    (hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Ioo 0 T₀)))
    (hg₁_bdd : ∃ M₁, ∀ s ∈ Icc (0 : ℝ) T₀, |g₁ s| ≤ M₁)
    (hrl1_meas : AEStronglyMeasurable rl1 (volume.restrict (Ioo 0 T₀)))
    (hrl1_bdd : ∃ M₂, ∀ s ∈ Icc (0 : ℝ) T₀, |rl1 s| ≤ M₂) :
    ∃ C ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      |reducedTimeUxL1 a b α₁ β₁ g₁ rl1 t - timeApproxUxL1 a b α₁ β₁ g₁ rl1 t| ≤ C * t ^ 2 ∧
      |reducedTimeUxL1 a b α₁ β₁ g₁ rl1 t - timeApproxUxL1 a b α₁ β₁ g₁ rl1 t| ≤ C * Δt := by
  obtain ⟨M₁, hM₁⟩ := hg₁_bdd
  obtain ⟨M₂, hM₂⟩ := hrl1_bdd
  obtain ⟨C, hC_nonneg, hC⟩ := exists_abs_robin_pair_sub_le
    (a * α₁ / β₁ ^ 2) (-2 * (α₁ ^ 2 * a / β₁ ^ 2)) (a * α₁ / β₁) b T₀
    (timeKernelUx1L1 a b α₁ β₁) (timeKernelUx2L1 a b α₁ β₁) g₁ rl1 hT₀
    (aestronglyMeasurable_of_threeTerm_eq (a * α₁ / β₁ ^ 2) (a ^ 2 * α₁ ^ 2 / β₁ ^ 3)
      ((a * α₁ * (2 * a ^ 2 * α₁ ^ 2 - b * β₁ ^ 2) / β₁ ^ 4) / 2)
      (fun t ↦ by rw [timeKernelUx1L1_def]; ring))
    (aestronglyMeasurable_of_threeTerm_eq
      (-2 * (α₁ ^ 2 * a / β₁ ^ 2)) (-2 * (α₁ ^ 3 * a ^ 2 / β₁ ^ 3))
      ((-2 * a ^ 2 * α₁ ^ 2 + b * β₁ ^ 2) * α₁ ^ 2 * a / β₁ ^ 4)
      (fun t ↦ by rw [timeKernelUx2L1_def]; ring))
    hg₁_meas hM₁ hrl1_meas hM₂
    (fun τ _ ↦ by
      rw [timeKernelUx1L1_def]; simp only [div_eq_mul_inv, mul_inv]
      generalize (Real.sqrt (Real.pi * τ))⁻¹ = s; generalize Real.sqrt (τ / Real.pi) = r
      field_simp [hβ₁])
    (fun τ _ ↦ by
      rw [timeKernelUx2L1_def]; simp only [div_eq_mul_inv, mul_inv]
      generalize (Real.sqrt (Real.pi * τ))⁻¹ = s; generalize Real.sqrt (τ / Real.pi) = r
      field_simp [hβ₁]; ring)
  refine ⟨C, hC_nonneg, fun Δt hΔt t ht ↦ ?_⟩
  rw [reducedTimeUxL1_def, timeApproxUxL1_def]
  have hsub : ∀ w x y u v z : ℝ, (w + x + y - z) - (w + u + v - z) = (x - u) + (y - v) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hsub]; exact hC Δt hΔt t ht

/-- Sharp $O(t^2)$ and uniform $O(\Delta t)$ short-time error bound for `timeApproxUxL2` relative
to `reducedTimeUxL2` when $\beta_2 \ne 0$. -/
theorem exists_abs_reducedTimeUxL2_sub_le (a b α₂ β₂ T₀ : ℝ) (hβ₂ : β₂ ≠ 0) (hT₀ : 0 < T₀)
    {g₂ rl2 : ℝ → ℝ}
    (hg₂_meas : AEStronglyMeasurable g₂ (volume.restrict (Ioo 0 T₀)))
    (hg₂_bdd : ∃ M₁, ∀ s ∈ Icc (0 : ℝ) T₀, |g₂ s| ≤ M₁)
    (hrl2_meas : AEStronglyMeasurable rl2 (volume.restrict (Ioo 0 T₀)))
    (hrl2_bdd : ∃ M₂, ∀ s ∈ Icc (0 : ℝ) T₀, |rl2 s| ≤ M₂) :
    ∃ C ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      |reducedTimeUxL2 a b α₂ β₂ g₂ rl2 t - timeApproxUxL2 a b α₂ β₂ g₂ rl2 t| ≤ C * t ^ 2 ∧
      |reducedTimeUxL2 a b α₂ β₂ g₂ rl2 t - timeApproxUxL2 a b α₂ β₂ g₂ rl2 t| ≤ C * Δt := by
  obtain ⟨M₁, hM₁⟩ := hg₂_bdd
  obtain ⟨M₂, hM₂⟩ := hrl2_bdd
  obtain ⟨C, hC_nonneg, hC⟩ := exists_abs_robin_pair_sub_le
    (-(α₂ * a / β₂ ^ 2)) (2 * (α₂ ^ 2 * a / β₂ ^ 2)) (-(a * α₂ / β₂)) b T₀
    (timeKernelUx1L2 a b α₂ β₂) (timeKernelUx2L2 a b α₂ β₂) g₂ rl2 hT₀
    (aestronglyMeasurable_of_threeTerm_eq (-(α₂ * a / β₂ ^ 2)) (a ^ 2 * α₂ ^ 2 / β₂ ^ 3)
      (((-2 * a ^ 2 * α₂ ^ 2 + b * β₂ ^ 2) * α₂ * a / β₂ ^ 4) / 2)
      (fun t ↦ by rw [timeKernelUx1L2_def]; ring))
    (aestronglyMeasurable_of_threeTerm_eq
      (2 * (α₂ ^ 2 * a / β₂ ^ 2)) (-2 * (α₂ ^ 3 * a ^ 2 / β₂ ^ 3))
      (α₂ ^ 2 * a * (2 * a ^ 2 * α₂ ^ 2 - b * β₂ ^ 2) / β₂ ^ 4)
      (fun t ↦ by rw [timeKernelUx2L2_def]; ring))
    hg₂_meas hM₁ hrl2_meas hM₂
    (fun τ _ ↦ by
      rw [timeKernelUx1L2_def]; simp only [div_eq_mul_inv, mul_inv]
      generalize (Real.sqrt (Real.pi * τ))⁻¹ = s; generalize Real.sqrt (τ / Real.pi) = r
      field_simp [hβ₂]; ring)
    (fun τ _ ↦ by
      rw [timeKernelUx2L2_def]; simp only [div_eq_mul_inv, mul_inv]
      generalize (Real.sqrt (Real.pi * τ))⁻¹ = s; generalize Real.sqrt (τ / Real.pi) = r
      field_simp [hβ₂]; ring)
  refine ⟨C, hC_nonneg, fun Δt hΔt t ht ↦ ?_⟩
  rw [reducedTimeUxL2_def, timeApproxUxL2_def]
  have hsub : ∀ w x y u v z : ℝ, (w + x + y - z) - (w + u + v - z) = (x - u) + (y - v) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hsub]; exact hC Δt hΔt t ht

private lemma aestronglyMeasurable_timeKernelUxL2 (b : ℝ) :
    AEStronglyMeasurable (timeKernelUxL2 b) (volume.restrict (Ioi 0)) := by
  have hm : Measurable (timeKernelUxL2 b) := by
    rw [show timeKernelUxL2 b = fun t ↦ (b * t + 1) / Real.sqrt (Real.pi * t) from
      funext (timeKernelUxL2_def b)]
    exact ((measurable_const.mul measurable_id).add measurable_const).div
      (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id))
  exact hm.aestronglyMeasurable

private lemma exists_abs_dirichlet_flux_sub_le (a b T₀ c₀ : ℝ) (ha : a ≠ 0) (hT₀ : 0 < T₀)
    {h : ℝ → ℝ} (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T₀)))
    (hh_bdd : ∃ M, ∀ s ∈ Icc (0 : ℝ) T₀, |h s| ≤ M) :
    ∃ C ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      |((1 / a) * c₀ * LaplaceTransform.dirichletFluxKernel b t +
          (1 / a) * MeasureTheory.posConvolution (LaplaceTransform.dirichletFluxKernel b) h
            (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) -
        ((1 / a) * c₀ * timeKernelUxL2 b t +
          (1 / a) * MeasureTheory.posConvolution (timeKernelUxL2 b) h
            (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t)| ≤ C * t ^ (3 / 2 : ℝ) ∧
      |((1 / a) * c₀ * LaplaceTransform.dirichletFluxKernel b t +
          (1 / a) * MeasureTheory.posConvolution (LaplaceTransform.dirichletFluxKernel b) h
            (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) -
        ((1 / a) * c₀ * timeKernelUxL2 b t +
          (1 / a) * MeasureTheory.posConvolution (timeKernelUxL2 b) h
            (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t)| ≤ C * Δt := by
  obtain ⟨M, hM⟩ := hh_bdd
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := LaplaceTransform.abs_dirichletFluxKernel_sub_le b (T₀ + 1)
  have hk_bound : ∀ τ ∈ Ioc (0 : ℝ) (T₀ + 1),
      |LaplaceTransform.dirichletFluxKernel b τ - timeKernelUxL2 b τ| ≤ C₀ * τ ^ (3 / 2 : ℝ) :=
    fun τ hτ ↦ by rw [timeKernelUxL2_def]; exact hC₀ τ hτ
  let A₁ : ℝ := |c₀ / a| * C₀
  let A₂ : ℝ := |a|⁻¹ * (C₀ * max M 0 / (3 / 2 + 1))
  let C : ℝ := max (A₁ + A₂ * T₀) ((A₁ + A₂ * T₀) * Real.sqrt T₀)
  have hA12_nonneg : 0 ≤ A₁ + A₂ * T₀ := by positivity
  refine ⟨C, le_trans hA12_nonneg (le_max_left _ _), fun Δt hΔt t ht ↦ ?_⟩
  have hconv := (abs_posConvolution_kernel_sub_le (by norm_num : (0 : ℝ) ≤ 3 / 2) hT₀
    (aestronglyMeasurable_dirichletFluxKernel b) (aestronglyMeasurable_timeKernelUxL2 b)
    hh_meas hk_bound hM hΔt ht).1
  have hterm1 : |(1 / a) * c₀ * (LaplaceTransform.dirichletFluxKernel b t - timeKernelUxL2 b t)| ≤
      A₁ * t ^ (3 / 2 : ℝ) := by
    rw [show (1 / a) * c₀ = c₀ / a by field_simp [ha], abs_mul]
    exact (mul_le_mul_of_nonneg_left (hk_bound t ⟨ht.1, by linarith [ht.2, hΔt.2]⟩)
      (abs_nonneg (c₀ / a))).trans_eq (by dsimp only [A₁]; ring)
  have hterm2 : |(1 / a) *
      (MeasureTheory.posConvolution (LaplaceTransform.dirichletFluxKernel b) h
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
      MeasureTheory.posConvolution (timeKernelUxL2 b) h
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t)| ≤ A₂ * t ^ (5 / 2 : ℝ) := by
    rw [abs_mul, abs_div, abs_one, one_div]
    refine (mul_le_mul_of_nonneg_left hconv (inv_nonneg.mpr (abs_nonneg a))).trans_eq ?_
    rw [show (3 / 2 : ℝ) + 1 = (5 / 2 : ℝ) by norm_num]; dsimp only [A₂]; ring
  have hp52 : t ^ (5 / 2 : ℝ) = t ^ (3 / 2 : ℝ) * t := by
    rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.rpow_add ht.1, Real.rpow_one]
  have hp32 : t ^ (3 / 2 : ℝ) = Real.sqrt t * t := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add ht.1, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have h_tT : A₂ * (t ^ (3 / 2 : ℝ) * t) ≤ A₂ * (t ^ (3 / 2 : ℝ) * T₀) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ht.2.trans hΔt.2) (Real.rpow_nonneg ht.1.le _)) (by positivity)
  have hpt : |((1 / a) * c₀ * LaplaceTransform.dirichletFluxKernel b t +
        (1 / a) * MeasureTheory.posConvolution (LaplaceTransform.dirichletFluxKernel b) h
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) -
      ((1 / a) * c₀ * timeKernelUxL2 b t +
        (1 / a) * MeasureTheory.posConvolution (timeKernelUxL2 b) h
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t)| ≤
      (A₁ + A₂ * T₀) * t ^ (3 / 2 : ℝ) := by
    rw [show ((1 / a) * c₀ * LaplaceTransform.dirichletFluxKernel b t +
          (1 / a) * MeasureTheory.posConvolution (LaplaceTransform.dirichletFluxKernel b) h
            (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) -
        ((1 / a) * c₀ * timeKernelUxL2 b t +
          (1 / a) * MeasureTheory.posConvolution (timeKernelUxL2 b) h
            (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) =
        (1 / a) * c₀ * (LaplaceTransform.dirichletFluxKernel b t - timeKernelUxL2 b t) +
        (1 / a) * (MeasureTheory.posConvolution (LaplaceTransform.dirichletFluxKernel b) h
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
          MeasureTheory.posConvolution (timeKernelUxL2 b) h
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) by ring]
    calc _ ≤ A₁ * t ^ (3 / 2 : ℝ) + A₂ * t ^ (5 / 2 : ℝ) :=
          (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ = A₁ * t ^ (3 / 2 : ℝ) + A₂ * (t ^ (3 / 2 : ℝ) * t) := by rw [hp52]
      _ ≤ A₁ * t ^ (3 / 2 : ℝ) + A₂ * (t ^ (3 / 2 : ℝ) * T₀) := add_le_add le_rfl h_tT
      _ = (A₁ + A₂ * T₀) * t ^ (3 / 2 : ℝ) := by ring
  refine ⟨hpt.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.1.le _)), ?_⟩
  have h_prod : Real.sqrt t * t ≤ Real.sqrt T₀ * Δt :=
    mul_le_mul (Real.sqrt_le_sqrt (ht.2.trans hΔt.2)) ht.2 ht.1.le (Real.sqrt_nonneg T₀)
  calc _ ≤ (A₁ + A₂ * T₀) * t ^ (3 / 2 : ℝ) := hpt
    _ = (A₁ + A₂ * T₀) * (Real.sqrt t * t) := by rw [hp32]
    _ ≤ (A₁ + A₂ * T₀) * (Real.sqrt T₀ * Δt) := mul_le_mul_of_nonneg_left h_prod hA12_nonneg
    _ = ((A₁ + A₂ * T₀) * Real.sqrt T₀) * Δt := by ring
    _ ≤ C * Δt := mul_le_mul_of_nonneg_right (le_max_right _ _) hΔt.1.le

/-- Sharp $O(t^{3/2})$ and uniform $O(\Delta t)$ short-time error bound for
`timeApproxUxL1_dirichlet` relative to `reducedTimeUxL1_dirichlet` ($\beta_1 = 0$). -/
theorem exists_abs_reducedTimeUxL1_dirichlet_sub_le (a b α₁ T₀ : ℝ)
    (ha : a ≠ 0) (hα₁ : α₁ ≠ 0) (hT₀ : 0 < T₀) {g₁ g₁' rl1 rl1' : ℝ → ℝ}
    (hg₁'_meas : AEStronglyMeasurable g₁' (volume.restrict (Ioo 0 T₀)))
    (hg₁'_bdd : ∃ M₁, ∀ s ∈ Icc (0 : ℝ) T₀, |g₁' s| ≤ M₁)
    (hrl1'_meas : AEStronglyMeasurable rl1' (volume.restrict (Ioo 0 T₀)))
    (hrl1'_bdd : ∃ M₂, ∀ s ∈ Icc (0 : ℝ) T₀, |rl1' s| ≤ M₂) :
    ∃ C ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      |reducedTimeUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' t -
        timeApproxUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' t| ≤ C * t ^ (3 / 2 : ℝ) ∧
      |reducedTimeUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' t -
        timeApproxUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' t| ≤ C * Δt := by
  obtain ⟨M₁, hM₁⟩ := hg₁'_bdd
  obtain ⟨M₂, hM₂⟩ := hrl1'_bdd
  let h : ℝ → ℝ := fun τ ↦ -(g₁' τ / α₁) + 2 * rl1' τ
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T₀)) :=
    (hg₁'_meas.const_mul α₁⁻¹).neg.add (hrl1'_meas.const_mul 2) |>.congr
      (Eventually.of_forall fun τ ↦ by dsimp only [Pi.add_apply, Pi.neg_apply, h]; ring)
  have hh_bdd : ∃ M, ∀ s ∈ Icc (0 : ℝ) T₀, |h s| ≤ M :=
    ⟨M₁ / |α₁| + 2 * M₂, fun s hs ↦ by
      dsimp only [h]
      calc |-(g₁' s / α₁) + 2 * rl1' s| ≤ |g₁' s| / |α₁| + 2 * |rl1' s| := by
            simpa only [abs_neg, abs_div, abs_mul, abs_two] using
              abs_add_le (-(g₁' s / α₁)) (2 * rl1' s)
        _ ≤ M₁ / |α₁| + 2 * M₂ := add_le_add
            (div_le_div_of_nonneg_right (hM₁ s hs) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hM₂ s hs) zero_le_two)⟩
  obtain ⟨C, hC_nonneg, hC⟩ :=
    exists_abs_dirichlet_flux_sub_le a b T₀ (-(g₁ 0 / α₁) + 2 * rl1 0) ha hT₀ hh_meas hh_bdd
  refine ⟨C, hC_nonneg, fun Δt hΔt t ht ↦ ?_⟩
  have hα₁_pos : 0 < |α₁| := abs_pos.mpr hα₁
  rw [reducedTimeUxL1_dirichlet_def, timeApproxUxL1_dirichlet_def,
    show timeKernelUxL1 b = timeKernelUxL2 b from funext (timeKernelUxL1_eq_timeKernelUxL2 b)]
  exact hC Δt hΔt t ht

/-- Sharp $O(t^{3/2})$ and uniform $O(\Delta t)$ short-time error bound for
`timeApproxUxL2_dirichlet` relative to `reducedTimeUxL2_dirichlet` ($\beta_2 = 0$). -/
theorem exists_abs_reducedTimeUxL2_dirichlet_sub_le (a b α₂ T₀ : ℝ)
    (ha : a ≠ 0) (hα₂ : α₂ ≠ 0) (hT₀ : 0 < T₀) {g₂ g₂' rl2 rl2' : ℝ → ℝ}
    (hg₂'_meas : AEStronglyMeasurable g₂' (volume.restrict (Ioo 0 T₀)))
    (hg₂'_bdd : ∃ M₁, ∀ s ∈ Icc (0 : ℝ) T₀, |g₂' s| ≤ M₁)
    (hrl2'_meas : AEStronglyMeasurable rl2' (volume.restrict (Ioo 0 T₀)))
    (hrl2'_bdd : ∃ M₂, ∀ s ∈ Icc (0 : ℝ) T₀, |rl2' s| ≤ M₂) :
    ∃ C ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      |reducedTimeUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' t -
        timeApproxUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' t| ≤ C * t ^ (3 / 2 : ℝ) ∧
      |reducedTimeUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' t -
        timeApproxUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' t| ≤ C * Δt := by
  obtain ⟨M₁, hM₁⟩ := hg₂'_bdd
  obtain ⟨M₂, hM₂⟩ := hrl2'_bdd
  let h : ℝ → ℝ := fun τ ↦ g₂' τ / α₂ - 2 * rl2' τ
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T₀)) :=
    (hg₂'_meas.const_mul α₂⁻¹).sub (hrl2'_meas.const_mul 2) |>.congr
      (Eventually.of_forall fun τ ↦ by dsimp only [Pi.sub_apply, h]; ring)
  have hh_bdd : ∃ M, ∀ s ∈ Icc (0 : ℝ) T₀, |h s| ≤ M :=
    ⟨M₁ / |α₂| + 2 * M₂, fun s hs ↦ by
      dsimp only [h]
      calc |g₂' s / α₂ - 2 * rl2' s| ≤ |g₂' s| / |α₂| + 2 * |rl2' s| := by
            simpa only [abs_div, abs_mul, abs_two] using abs_sub (g₂' s / α₂) (2 * rl2' s)
        _ ≤ M₁ / |α₂| + 2 * M₂ := add_le_add
            (div_le_div_of_nonneg_right (hM₁ s hs) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hM₂ s hs) zero_le_two)⟩
  obtain ⟨C, hC_nonneg, hC⟩ :=
    exists_abs_dirichlet_flux_sub_le a b T₀ (g₂ 0 / α₂ - 2 * rl2 0) ha hT₀ hh_meas hh_bdd
  refine ⟨C, hC_nonneg, fun Δt hΔt t ht ↦ ?_⟩
  have hα₂_pos : 0 < |α₂| := abs_pos.mpr hα₂
  rw [reducedTimeUxL2_dirichlet_def, timeApproxUxL2_dirichlet_def]
  exact hC Δt hΔt t ht

private lemma abs_le_mul_of_le {x a b t : ℝ} (hx : |x| ≤ a * t) (hab : a ≤ b) (ht : 0 ≤ t) :
    |x| ≤ b * t := hx.trans (mul_le_mul_of_nonneg_right hab ht)

/-- Combined Case 1 ($\beta_1 \beta_2 \ne 0$) time-domain boundary short-time error bound. -/
theorem timeDomainApprox_case1_error_bound (P : ReactionDiffusionParams)
    (hβ₁ : P.β₁ ≠ 0) (hβ₂ : P.β₂ ≠ 0) {T₀ : ℝ} (hT₀ : 0 < T₀) {g₁ rl1 g₂ rl2 : ℝ → ℝ}
    (hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Ioo 0 T₀)))
    (hg₁_bdd : ∃ M₁, ∀ s ∈ Icc (0 : ℝ) T₀, |g₁ s| ≤ M₁)
    (hrl1_meas : AEStronglyMeasurable rl1 (volume.restrict (Ioo 0 T₀)))
    (hrl1_bdd : ∃ M₂, ∀ s ∈ Icc (0 : ℝ) T₀, |rl1 s| ≤ M₂)
    (hg₂_meas : AEStronglyMeasurable g₂ (volume.restrict (Ioo 0 T₀)))
    (hg₂_bdd : ∃ M₃, ∀ s ∈ Icc (0 : ℝ) T₀, |g₂ s| ≤ M₃)
    (hrl2_meas : AEStronglyMeasurable rl2 (volume.restrict (Ioo 0 T₀)))
    (hrl2_bdd : ∃ M₄, ∀ s ∈ Icc (0 : ℝ) T₀, |rl2 s| ≤ M₄) :
    ∃ C ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      (|reducedTimeUL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t -
          timeApproxUL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t| ≤ C * t ^ 2 ∧
        |reducedTimeUL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t -
          timeApproxUL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t| ≤ C * Δt) ∧
      (|reducedTimeUxL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t -
          timeApproxUxL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t| ≤ C * t ^ 2 ∧
        |reducedTimeUxL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t -
          timeApproxUxL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t| ≤ C * Δt) ∧
      (|reducedTimeUL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t -
          timeApproxUL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t| ≤ C * t ^ 2 ∧
        |reducedTimeUL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t -
          timeApproxUL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t| ≤ C * Δt) ∧
      (|reducedTimeUxL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t -
          timeApproxUxL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t| ≤ C * t ^ 2 ∧
        |reducedTimeUxL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t -
          timeApproxUxL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t| ≤ C * Δt) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_reducedTimeUL1_sub_le P.a P.b P.α₁ P.β₁ T₀ hβ₁ hT₀
    hg₁_meas hg₁_bdd hrl1_meas hrl1_bdd
  obtain ⟨C₂, _, h2⟩ := exists_abs_reducedTimeUxL1_sub_le P.a P.b P.α₁ P.β₁ T₀ hβ₁ hT₀
    hg₁_meas hg₁_bdd hrl1_meas hrl1_bdd
  obtain ⟨C₃, _, h3⟩ := exists_abs_reducedTimeUL2_sub_le P.a P.b P.α₂ P.β₂ T₀ hβ₂ hT₀
    hg₂_meas hg₂_bdd hrl2_meas hrl2_bdd
  obtain ⟨C₄, _, h4⟩ := exists_abs_reducedTimeUxL2_sub_le P.a P.b P.α₂ P.β₂ T₀ hβ₂ hT₀
    hg₂_meas hg₂_bdd hrl2_meas hrl2_bdd
  let C : ℝ := max (max C₁ C₂) (max C₃ C₄)
  have h12 : C₁ ≤ C ∧ C₂ ≤ C := ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _)⟩
  have h34 : C₃ ≤ C ∧ C₄ ≤ C := ⟨(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨C, le_trans hC₁ h12.1, fun Δt hΔt t ht ↦ ?_⟩
  exact ⟨⟨abs_le_mul_of_le (h1 Δt hΔt t ht).1 h12.1 (sq_nonneg t),
      abs_le_mul_of_le (h1 Δt hΔt t ht).2 h12.1 hΔt.1.le⟩,
    ⟨abs_le_mul_of_le (h2 Δt hΔt t ht).1 h12.2 (sq_nonneg t),
      abs_le_mul_of_le (h2 Δt hΔt t ht).2 h12.2 hΔt.1.le⟩,
    ⟨abs_le_mul_of_le (h3 Δt hΔt t ht).1 h34.1 (sq_nonneg t),
      abs_le_mul_of_le (h3 Δt hΔt t ht).2 h34.1 hΔt.1.le⟩,
    ⟨abs_le_mul_of_le (h4 Δt hΔt t ht).1 h34.2 (sq_nonneg t),
      abs_le_mul_of_le (h4 Δt hΔt t ht).2 h34.2 hΔt.1.le⟩⟩

/-- Combined Case 2 ($\beta_1 \ne 0$, $\beta_2 = 0$) time-domain boundary short-time error
bound. -/
theorem timeDomainApprox_case2_error_bound (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ ≠ 0) (hβ₂ : P.β₂ = 0) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {g₁ rl1 g₂ g₂' rl2 rl2' : ℝ → ℝ}
    (hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Ioo 0 T₀)))
    (hg₁_bdd : ∃ M₁, ∀ s ∈ Icc (0 : ℝ) T₀, |g₁ s| ≤ M₁)
    (hrl1_meas : AEStronglyMeasurable rl1 (volume.restrict (Ioo 0 T₀)))
    (hrl1_bdd : ∃ M₂, ∀ s ∈ Icc (0 : ℝ) T₀, |rl1 s| ≤ M₂)
    (hg₂'_meas : AEStronglyMeasurable g₂' (volume.restrict (Ioo 0 T₀)))
    (hg₂'_bdd : ∃ M₃, ∀ s ∈ Icc (0 : ℝ) T₀, |g₂' s| ≤ M₃)
    (hrl2'_meas : AEStronglyMeasurable rl2' (volume.restrict (Ioo 0 T₀)))
    (hrl2'_bdd : ∃ M₄, ∀ s ∈ Icc (0 : ℝ) T₀, |rl2' s| ≤ M₄) :
    ∃ C ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      (|reducedTimeUL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t -
          timeApproxUL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t| ≤ C * t ^ 2 ∧
        |reducedTimeUL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t -
          timeApproxUL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t| ≤ C * Δt) ∧
      (|reducedTimeUxL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t -
          timeApproxUxL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t| ≤ C * t ^ 2 ∧
        |reducedTimeUxL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t -
          timeApproxUxL1 P.a P.b P.α₁ P.β₁ g₁ rl1 t| ≤ C * Δt) ∧
      (timeApproxUL2_dirichlet P.α₂ g₂ t = g₂ t / P.α₂) ∧
      (|reducedTimeUxL2_dirichlet P.a P.b P.α₂ g₂ g₂' rl2 rl2' t -
          timeApproxUxL2_dirichlet P.a P.b P.α₂ g₂ g₂' rl2 rl2' t| ≤ C * t ^ (3 / 2 : ℝ) ∧
        |reducedTimeUxL2_dirichlet P.a P.b P.α₂ g₂ g₂' rl2 rl2' t -
          timeApproxUxL2_dirichlet P.a P.b P.α₂ g₂ g₂' rl2 rl2' t| ≤ C * Δt) := by
  have hα₂ : P.α₂ ≠ 0 := fun h0 ↦ hP.right_nondeg (by rw [h0, hβ₂]; norm_num)
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_reducedTimeUL1_sub_le P.a P.b P.α₁ P.β₁ T₀ hβ₁ hT₀
    hg₁_meas hg₁_bdd hrl1_meas hrl1_bdd
  obtain ⟨C₂, _, h2⟩ := exists_abs_reducedTimeUxL1_sub_le P.a P.b P.α₁ P.β₁ T₀ hβ₁ hT₀
    hg₁_meas hg₁_bdd hrl1_meas hrl1_bdd
  obtain ⟨C₃, _, h3⟩ := exists_abs_reducedTimeUxL2_dirichlet_sub_le P.a P.b P.α₂ T₀
    hP.a_pos.ne' hα₂ hT₀ hg₂'_meas hg₂'_bdd hrl2'_meas hrl2'_bdd
  let C : ℝ := max (max C₁ C₂) C₃
  have h12 : C₁ ≤ C ∧ C₂ ≤ C := ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _)⟩
  refine ⟨C, le_trans hC₁ h12.1, fun Δt hΔt t ht ↦ ?_⟩
  exact ⟨⟨abs_le_mul_of_le (h1 Δt hΔt t ht).1 h12.1 (sq_nonneg t),
      abs_le_mul_of_le (h1 Δt hΔt t ht).2 h12.1 hΔt.1.le⟩,
    ⟨abs_le_mul_of_le (h2 Δt hΔt t ht).1 h12.2 (sq_nonneg t),
      abs_le_mul_of_le (h2 Δt hΔt t ht).2 h12.2 hΔt.1.le⟩,
    rfl,
    ⟨abs_le_mul_of_le (h3 Δt hΔt t ht).1 (le_max_right _ _) (Real.rpow_nonneg ht.1.le _),
      abs_le_mul_of_le (h3 Δt hΔt t ht).2 (le_max_right _ _) hΔt.1.le⟩⟩

/-- Combined Case 3 ($\beta_1 = 0$, $\beta_2 \ne 0$) time-domain boundary short-time error
bound. -/
theorem timeDomainApprox_case3_error_bound (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ = 0) (hβ₂ : P.β₂ ≠ 0) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {g₁ g₁' rl1 rl1' g₂ rl2 : ℝ → ℝ}
    (hg₁'_meas : AEStronglyMeasurable g₁' (volume.restrict (Ioo 0 T₀)))
    (hg₁'_bdd : ∃ M₁, ∀ s ∈ Icc (0 : ℝ) T₀, |g₁' s| ≤ M₁)
    (hrl1'_meas : AEStronglyMeasurable rl1' (volume.restrict (Ioo 0 T₀)))
    (hrl1'_bdd : ∃ M₂, ∀ s ∈ Icc (0 : ℝ) T₀, |rl1' s| ≤ M₂)
    (hg₂_meas : AEStronglyMeasurable g₂ (volume.restrict (Ioo 0 T₀)))
    (hg₂_bdd : ∃ M₃, ∀ s ∈ Icc (0 : ℝ) T₀, |g₂ s| ≤ M₃)
    (hrl2_meas : AEStronglyMeasurable rl2 (volume.restrict (Ioo 0 T₀)))
    (hrl2_bdd : ∃ M₄, ∀ s ∈ Icc (0 : ℝ) T₀, |rl2 s| ≤ M₄) :
    ∃ C ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      (timeApproxUL1_dirichlet P.α₁ g₁ t = g₁ t / P.α₁) ∧
      (|reducedTimeUxL1_dirichlet P.a P.b P.α₁ g₁ g₁' rl1 rl1' t -
          timeApproxUxL1_dirichlet P.a P.b P.α₁ g₁ g₁' rl1 rl1' t| ≤ C * t ^ (3 / 2 : ℝ) ∧
        |reducedTimeUxL1_dirichlet P.a P.b P.α₁ g₁ g₁' rl1 rl1' t -
          timeApproxUxL1_dirichlet P.a P.b P.α₁ g₁ g₁' rl1 rl1' t| ≤ C * Δt) ∧
      (|reducedTimeUL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t -
          timeApproxUL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t| ≤ C * t ^ 2 ∧
        |reducedTimeUL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t -
          timeApproxUL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t| ≤ C * Δt) ∧
      (|reducedTimeUxL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t -
          timeApproxUxL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t| ≤ C * t ^ 2 ∧
        |reducedTimeUxL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t -
          timeApproxUxL2 P.a P.b P.α₂ P.β₂ g₂ rl2 t| ≤ C * Δt) := by
  have hα₁ : P.α₁ ≠ 0 := fun h0 ↦ hP.left_nondeg (by rw [h0, hβ₁]; norm_num)
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_reducedTimeUxL1_dirichlet_sub_le P.a P.b P.α₁ T₀
    hP.a_pos.ne' hα₁ hT₀ hg₁'_meas hg₁'_bdd hrl1'_meas hrl1'_bdd
  obtain ⟨C₂, _, h2⟩ := exists_abs_reducedTimeUL2_sub_le P.a P.b P.α₂ P.β₂ T₀ hβ₂ hT₀
    hg₂_meas hg₂_bdd hrl2_meas hrl2_bdd
  obtain ⟨C₃, _, h3⟩ := exists_abs_reducedTimeUxL2_sub_le P.a P.b P.α₂ P.β₂ T₀ hβ₂ hT₀
    hg₂_meas hg₂_bdd hrl2_meas hrl2_bdd
  let C : ℝ := max C₁ (max C₂ C₃)
  have h23 : C₂ ≤ C ∧ C₃ ≤ C := ⟨(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨C, le_trans hC₁ (le_max_left _ _), fun Δt hΔt t ht ↦ ?_⟩
  exact ⟨rfl,
    ⟨abs_le_mul_of_le (h1 Δt hΔt t ht).1 (le_max_left _ _) (Real.rpow_nonneg ht.1.le _),
      abs_le_mul_of_le (h1 Δt hΔt t ht).2 (le_max_left _ _) hΔt.1.le⟩,
    ⟨abs_le_mul_of_le (h2 Δt hΔt t ht).1 h23.1 (sq_nonneg t),
      abs_le_mul_of_le (h2 Δt hΔt t ht).2 h23.1 hΔt.1.le⟩,
    ⟨abs_le_mul_of_le (h3 Δt hΔt t ht).1 h23.2 (sq_nonneg t),
      abs_le_mul_of_le (h3 Δt hΔt t ht).2 h23.2 hΔt.1.le⟩⟩

/-- Combined Case 4 ($\beta_1 = 0$, $\beta_2 = 0$) time-domain boundary short-time error bound. -/
theorem timeDomainApprox_case4_error_bound (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ = 0) (hβ₂ : P.β₂ = 0) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {g₁ g₁' rl1 rl1' g₂ g₂' rl2 rl2' : ℝ → ℝ}
    (hg₁'_meas : AEStronglyMeasurable g₁' (volume.restrict (Ioo 0 T₀)))
    (hg₁'_bdd : ∃ M₁, ∀ s ∈ Icc (0 : ℝ) T₀, |g₁' s| ≤ M₁)
    (hrl1'_meas : AEStronglyMeasurable rl1' (volume.restrict (Ioo 0 T₀)))
    (hrl1'_bdd : ∃ M₂, ∀ s ∈ Icc (0 : ℝ) T₀, |rl1' s| ≤ M₂)
    (hg₂'_meas : AEStronglyMeasurable g₂' (volume.restrict (Ioo 0 T₀)))
    (hg₂'_bdd : ∃ M₃, ∀ s ∈ Icc (0 : ℝ) T₀, |g₂' s| ≤ M₃)
    (hrl2'_meas : AEStronglyMeasurable rl2' (volume.restrict (Ioo 0 T₀)))
    (hrl2'_bdd : ∃ M₄, ∀ s ∈ Icc (0 : ℝ) T₀, |rl2' s| ≤ M₄) :
    ∃ C ≥ 0, ∀ Δt ∈ Ioc (0 : ℝ) T₀, ∀ t ∈ Ioc (0 : ℝ) Δt,
      (timeApproxUL1_dirichlet P.α₁ g₁ t = g₁ t / P.α₁) ∧
      (|reducedTimeUxL1_dirichlet P.a P.b P.α₁ g₁ g₁' rl1 rl1' t -
          timeApproxUxL1_dirichlet P.a P.b P.α₁ g₁ g₁' rl1 rl1' t| ≤ C * t ^ (3 / 2 : ℝ) ∧
        |reducedTimeUxL1_dirichlet P.a P.b P.α₁ g₁ g₁' rl1 rl1' t -
          timeApproxUxL1_dirichlet P.a P.b P.α₁ g₁ g₁' rl1 rl1' t| ≤ C * Δt) ∧
      (timeApproxUL2_dirichlet P.α₂ g₂ t = g₂ t / P.α₂) ∧
      (|reducedTimeUxL2_dirichlet P.a P.b P.α₂ g₂ g₂' rl2 rl2' t -
          timeApproxUxL2_dirichlet P.a P.b P.α₂ g₂ g₂' rl2 rl2' t| ≤ C * t ^ (3 / 2 : ℝ) ∧
        |reducedTimeUxL2_dirichlet P.a P.b P.α₂ g₂ g₂' rl2 rl2' t -
          timeApproxUxL2_dirichlet P.a P.b P.α₂ g₂ g₂' rl2 rl2' t| ≤ C * Δt) := by
  have hα₁ : P.α₁ ≠ 0 := fun h0 ↦ hP.left_nondeg (by rw [h0, hβ₁]; norm_num)
  have hα₂ : P.α₂ ≠ 0 := fun h0 ↦ hP.right_nondeg (by rw [h0, hβ₂]; norm_num)
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_reducedTimeUxL1_dirichlet_sub_le P.a P.b P.α₁ T₀
    hP.a_pos.ne' hα₁ hT₀ hg₁'_meas hg₁'_bdd hrl1'_meas hrl1'_bdd
  obtain ⟨C₂, _, h2⟩ := exists_abs_reducedTimeUxL2_dirichlet_sub_le P.a P.b P.α₂ T₀
    hP.a_pos.ne' hα₂ hT₀ hg₂'_meas hg₂'_bdd hrl2'_meas hrl2'_bdd
  let C : ℝ := max C₁ C₂
  refine ⟨C, le_trans hC₁ (le_max_left _ _), fun Δt hΔt t ht ↦ ?_⟩
  exact ⟨rfl,
    ⟨abs_le_mul_of_le (h1 Δt hΔt t ht).1 (le_max_left _ _) (Real.rpow_nonneg ht.1.le _),
      abs_le_mul_of_le (h1 Δt hΔt t ht).2 (le_max_left _ _) hΔt.1.le⟩,
    rfl,
    ⟨abs_le_mul_of_le (h2 Δt hΔt t ht).1 (le_max_right _ _) (Real.rpow_nonneg ht.1.le _),
      abs_le_mul_of_le (h2 Δt hΔt t ht).2 (le_max_right _ _) hΔt.1.le⟩⟩

end Papers.arxiv_2305_12911
