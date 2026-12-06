/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Coale, Dmitriy Y. Anistratov, "A
   Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and
   POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation",
   arXiv:2308.15375, https://arxiv.org/abs/2308.15375, DOI:
   https://doi.org/10.1016/j.jcp.2024.113044. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues

/-!
# Spatial Operators, Planckian Laws, and Fleck–Cummings Opacity

Foundational continuous radiative-transfer primitives for Joseph M. Coale and Dmitriy Y.
Anistratov, *A Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment
Equations and POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation*
(`arXiv:2308.15375v1`, Sections 2 and 9.1):

1. **Spatial differential operators on `ℝ³`**: directional streaming derivative `advectiveDeriv`
   ($\mathbf{\Omega} \cdot \nabla u$), vector divergence `spatialDiv`
   ($\nabla \cdot \mathbf{F}$, via `TauCeti.PDE.spatialDiv`), and row-wise matrix divergence
   `tensorSpatialDiv` ($\nabla \cdot \mathbf{T}$, via `TauCeti.PDE.divMatrix`), together with
   linearity, Leibniz product/quotient rules, logarithmic chain rule, and coordinate expansions.
2. **Planckian radiation laws and exact Stefan–Boltzmann theorem**: spectral Planckian distribution
   `planckSpectral`, multigroup Planckian integral `planckGroup`, radiation energy density constant
   `radiationConst` ($a_R = \frac{8 \pi^5 k_B^4}{15 h^3 c^3}$), strict positivity and temperature
   monotonicity, frequency-group partition additivity, and the exact improper integral identity
   $$\int_{(0, \infty)} B(\nu, T)\,d\nu = \frac{c\,a_R}{4\pi}\,T^4.$$
3. **Fleck–Cummings spectral opacity and linear material energy**: `fleckCummingsOpacity`
   ($\varkappa(\nu, T) = \frac{27}{\nu^3}(1 - e^{-\nu / T})$) and `fleckCummingsEnergy`
   ($\varepsilon(T) = c_v T$), proving strict positivity and strict decrease in both temperature
   and photon frequency.

## Main declarations

- Differential operators: `Papers.arxiv_2308_15375.advectiveDeriv`,
  `Papers.arxiv_2308_15375.spatialDiv`,
  `Papers.arxiv_2308_15375.tensorSpatialDiv`, `Papers.arxiv_2308_15375.advectiveDeriv_mul`,
  `Papers.arxiv_2308_15375.advectiveDeriv_log`,
  `Papers.arxiv_2308_15375.advectiveDeriv_eq_sum_coord`.
- Planckian & Stefan–Boltzmann theory: `Papers.arxiv_2308_15375.planckSpectral`,
  `Papers.arxiv_2308_15375.planckGroup`, `Papers.arxiv_2308_15375.radiationConst`,
  `Papers.arxiv_2308_15375.planckSpectral_pos`,
  `Papers.arxiv_2308_15375.planckSpectral_strictMono_temp`,
  `Papers.arxiv_2308_15375.integrableOn_Ioi_planckSpectral`,
  `Papers.arxiv_2308_15375.planckGroup_pos`,
  `Papers.arxiv_2308_15375.planckGroup_adjacent_add`,
  `Papers.arxiv_2308_15375.sum_planckGroup_eq`,
  `Papers.arxiv_2308_15375.integral_Ioi_planckSpectral_eq_stefanBoltzmann`,
  `Papers.arxiv_2308_15375.four_pi_mul_integral_Ioi_planckSpectral`.
- Fleck–Cummings model: `Papers.arxiv_2308_15375.fleckCummingsOpacity`,
  `Papers.arxiv_2308_15375.fleckCummingsEnergy`,
  `Papers.arxiv_2308_15375.fleckCummingsOpacity_pos`,
  `Papers.arxiv_2308_15375.fleckCummingsOpacity_strictAnti_temp`,
  `Papers.arxiv_2308_15375.fleckCummingsOpacity_strictAnti_freq`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
  - Section 2 (lines 283–328): Eq. (6) (`planckSpectral`,
    `planckGroup`, `radiationConst`, `integral_Ioi_planckSpectral_eq_stefanBoltzmann`), spatial
    streaming and divergence operators (`advectiveDeriv`, `spatialDiv`, `tensorSpatialDiv`).
  - Section 9.1 (lines 1398–1413): Eq. (105)
    (`fleckCummingsOpacity`, `fleckCummingsEnergy`, `fleckCummingsOpacity_pos`,
    `fleckCummingsOpacity_strictAnti_temp`, `fleckCummingsOpacity_strictAnti_freq`).

## Source notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15375

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Interval

/-! ### 1. Spatial differential operators on `EuclideanSpace ℝ (Fin 3)` -/

section DifferentialOperators

/-- Spatial advective (streaming) derivative `Ω · ∇u(r)` of `u : ℝ³ → ℝ` at `r` along a unit
direction `Ω ∈ S²`. -/
def advectiveDeriv (u : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (Ω : KineticTransport.UnitSphere 3) : ℝ :=
  fderiv ℝ u r Ω.1

/-- Unfolding lemma for `advectiveDeriv`. -/
theorem advectiveDeriv_def (u : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (Ω : KineticTransport.UnitSphere 3) :
    advectiveDeriv u r Ω = fderiv ℝ u r Ω.1 := by rfl

@[simp, grind =]
theorem advectiveDeriv_zero (r : EuclideanSpace ℝ (Fin 3)) (Ω : KineticTransport.UnitSphere 3) :
    advectiveDeriv (fun _ ↦ 0) r Ω = 0 := by
  simp [advectiveDeriv_def]

theorem advectiveDeriv_const (a : ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (Ω : KineticTransport.UnitSphere 3) :
    advectiveDeriv (fun _ ↦ a) r Ω = 0 := by
  simp [advectiveDeriv_def, fderiv_const_apply]

theorem advectiveDeriv_neg (u : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (Ω : KineticTransport.UnitSphere 3) :
    advectiveDeriv (fun x ↦ -u x) r Ω = -advectiveDeriv u r Ω := by
  simp [advectiveDeriv_def]

theorem advectiveDeriv_const_mul (a : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (Ω : KineticTransport.UnitSphere 3) :
    advectiveDeriv (fun x ↦ a * u x) r Ω = a * advectiveDeriv u r Ω := by
  rw [advectiveDeriv_def, advectiveDeriv_def]
  have h : (fun x ↦ a * u x) = a • u := rfl
  rw [h, fderiv_const_smul_field]
  simp [smul_eq_mul]

/-- Linearity of `advectiveDeriv` under addition for differentiable scalar fields. -/
theorem advectiveDeriv_add {u v : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r)
    (Ω : KineticTransport.UnitSphere 3) :
    advectiveDeriv (fun x ↦ u x + v x) r Ω = advectiveDeriv u r Ω + advectiveDeriv v r Ω := by
  rw [advectiveDeriv_def, advectiveDeriv_def, advectiveDeriv_def, fderiv_fun_add hu hv]
  rfl

/-- Linearity of `advectiveDeriv` under subtraction for differentiable scalar fields. -/
theorem advectiveDeriv_sub {u v : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r)
    (Ω : KineticTransport.UnitSphere 3) :
    advectiveDeriv (fun x ↦ u x - v x) r Ω = advectiveDeriv u r Ω - advectiveDeriv v r Ω := by
  rw [advectiveDeriv_def, advectiveDeriv_def, advectiveDeriv_def, fderiv_fun_sub hu hv]
  rfl

/-- Leibniz product rule for `advectiveDeriv`. -/
theorem advectiveDeriv_mul {u v : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r)
    (Ω : KineticTransport.UnitSphere 3) :
    advectiveDeriv (fun x ↦ u x * v x) r Ω =
      advectiveDeriv u r Ω * v r + u r * advectiveDeriv v r Ω := by
  rw [advectiveDeriv_def, advectiveDeriv_def, advectiveDeriv_def, fderiv_fun_mul hu hv]
  simp [smul_eq_mul, mul_comm, add_comm]

/-- Quotient rule for `advectiveDeriv` at points where the denominator is nonzero. -/
theorem advectiveDeriv_div {u v : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r) (hv0 : v r ≠ 0)
    (Ω : KineticTransport.UnitSphere 3) :
    advectiveDeriv (fun x ↦ u x / v x) r Ω =
      (advectiveDeriv u r Ω * v r - u r * advectiveDeriv v r Ω) / (v r) ^ 2 := by
  have hinv : HasFDerivAt (fun x ↦ (v x)⁻¹) (-((v r) ^ 2)⁻¹ • fderiv ℝ v r) r := by
    have h1 := (hasDerivAt_inv hv0).comp_hasFDerivAt r hv.hasFDerivAt
    simpa [Function.comp_def, sq] using h1
  have hdiv : HasFDerivAt (fun x ↦ u x / v x)
      (u r • (-((v r) ^ 2)⁻¹ • fderiv ℝ v r) + (v r)⁻¹ • fderiv ℝ u r) r := by
    simpa only [div_eq_mul_inv] using hu.hasFDerivAt.fun_mul hinv
  rw [advectiveDeriv_def, advectiveDeriv_def, advectiveDeriv_def, hdiv.fderiv]
  simp [smul_eq_mul]
  field_simp
  ring

/-- Logarithmic chain rule `Ω · ∇(ln u)(r) = (Ω · ∇u(r)) / u(r)` for differentiable scalar fields
with `u r ≠ 0`. -/
theorem advectiveDeriv_log {u : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u r) (hu0 : u r ≠ 0) (Ω : KineticTransport.UnitSphere 3) :
    advectiveDeriv (fun x ↦ Real.log (u x)) r Ω = advectiveDeriv u r Ω / u r := by
  rw [advectiveDeriv_def, advectiveDeriv_def, (hu.hasFDerivAt.log hu0).fderiv]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Coordinate expansion `Ω · ∇u(r) = ∑_γ Ω_γ ∂_{x_γ} u(r)`. -/
theorem advectiveDeriv_eq_sum_coord {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (Ω : KineticTransport.UnitSphere 3) :
    advectiveDeriv u r Ω =
      ∑ γ : Fin 3, Ω.1.ofLp γ * fderiv ℝ u r (EuclideanSpace.single γ 1) := by
  have hΩ : Ω.1 = ∑ γ : Fin 3, Ω.1.ofLp γ • EuclideanSpace.single γ (1 : ℝ) := by
    ext γ
    simp [Finset.sum_apply, Pi.single_apply]
  rw [advectiveDeriv_def]
  conv_lhs => rw [hΩ]
  simp [map_sum, map_smul, smul_eq_mul]

/-- Spatial divergence `∇ · F(r) = ∑_γ ∂_{x_γ} F_γ(r)` of a vector field on `ℝ³`. -/
abbrev spatialDiv (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  PaperLib.Analysis.PDE.spatialDiv F r

/-- Unfolding lemma for `spatialDiv`. -/
theorem spatialDiv_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv F r =
      ∑ γ : Fin 3, fderiv ℝ (fun x ↦ (F x).ofLp γ) r (EuclideanSpace.single γ 1) := rfl

theorem spatialDiv_zero (r : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (fun _ ↦ 0) r = 0 := by
  simp [spatialDiv_def]

theorem spatialDiv_const (v : EuclideanSpace ℝ (Fin 3)) (r : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (fun _ ↦ v) r = 0 := by
  simp [spatialDiv_def]

theorem spatialDiv_neg (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (fun x ↦ -F x) r = -spatialDiv F r := by
  simp [PaperLib.Analysis.PDE.spatialDiv_apply, PaperLib.Analysis.PDE.partialDeriv_neg,
    Finset.sum_neg_distrib]

theorem spatialDiv_smul (a : ℝ) (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (fun x ↦ a • F x) r = a * spatialDiv F r := by
  simp only [spatialDiv_def, PiLp.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have h : (fun x ↦ a • (F x).ofLp γ) = a • fun x ↦ (F x).ofLp γ := rfl
  rw [h, fderiv_const_smul_field]
  simp [smul_eq_mul]

/-- Additivity of `spatialDiv` for differentiable vector fields. -/
theorem spatialDiv_add {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F r) (hG : DifferentiableAt ℝ G r) :
    spatialDiv (fun x ↦ F x + G x) r = spatialDiv F r + spatialDiv G r := by
  change PaperLib.Analysis.PDE.spatialDiv (F + G) r =
    PaperLib.Analysis.PDE.spatialDiv F r + PaperLib.Analysis.PDE.spatialDiv G r
  rw [PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv (hF.add hG),
    PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv hF,
    PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv hG, fderiv_add hF hG]
  exact map_add _ _ _

/-- Subtractivity of `spatialDiv` for differentiable vector fields. -/
theorem spatialDiv_sub {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F r) (hG : DifferentiableAt ℝ G r) :
    spatialDiv (fun x ↦ F x - G x) r = spatialDiv F r - spatialDiv G r := by
  change PaperLib.Analysis.PDE.spatialDiv (F - G) r =
    PaperLib.Analysis.PDE.spatialDiv F r - PaperLib.Analysis.PDE.spatialDiv G r
  rw [PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv (hF.sub hG),
    PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv hF,
    PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv hG, fderiv_sub hF hG]
  exact map_sub _ _ _

/-- Finite-sum linearity of `spatialDiv` across frequency groups. -/
theorem spatialDiv_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) r) :
    spatialDiv (fun x ↦ ∑ i ∈ s, F i x) r = ∑ i ∈ s, spatialDiv (F i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spatialDiv_zero]
  | insert a s ha ih =>
    have haF : DifferentiableAt ℝ (F a) r := hF a (Finset.mem_insert_self a s)
    have hsF : DifferentiableAt ℝ (fun x ↦ ∑ i ∈ s, F i x) r :=
      DifferentiableAt.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [spatialDiv_add haF hsF, ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

/-- Row-wise spatial divergence `(∇ · T)(r)` of a `3 × 3` tensor field on `ℝ³`, with coordinates
`(∇ · T)_α = ∑_β ∂_{x_β} T_{αβ}`. -/
abbrev tensorSpatialDiv (T : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  PaperLib.Analysis.PDE.divMatrix T r

/-- Unfolding lemma for `tensorSpatialDiv`. -/
theorem tensorSpatialDiv_def (T : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    tensorSpatialDiv T r =
      WithLp.toLp 2
        (fun α ↦ ∑ β : Fin 3, fderiv ℝ (fun x ↦ T x α β) r (EuclideanSpace.single β 1)) := rfl

/-- Coordinate formula for `tensorSpatialDiv`. -/
theorem tensorSpatialDiv_ofLp (T : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (α : Fin 3) :
    (tensorSpatialDiv T r).ofLp α =
      ∑ β : Fin 3, fderiv ℝ (fun x ↦ T x α β) r (EuclideanSpace.single β 1) := rfl

theorem tensorSpatialDiv_zero (r : EuclideanSpace ℝ (Fin 3)) :
    tensorSpatialDiv (fun _ ↦ 0) r = 0 := by
  ext α
  simp

theorem tensorSpatialDiv_const (M : Matrix (Fin 3) (Fin 3) ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    tensorSpatialDiv (fun _ ↦ M) r = 0 := by
  ext α
  simp

theorem tensorSpatialDiv_neg (T : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    tensorSpatialDiv (fun x ↦ -T x) r = -tensorSpatialDiv T r := by
  ext α
  simp [PaperLib.Analysis.PDE.partialDeriv_neg, Finset.sum_neg_distrib]

theorem tensorSpatialDiv_smul (a : ℝ) (T : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    tensorSpatialDiv (fun x ↦ a • T x) r = a • tensorSpatialDiv T r := by
  ext α
  simp only [tensorSpatialDiv_ofLp, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have h : (fun x ↦ a * T x α β) = a • fun x ↦ T x α β := rfl
  rw [h, fderiv_const_smul_field]
  simp [smul_eq_mul]

/-- Additivity of `tensorSpatialDiv` for entrywise differentiable tensor fields. -/
theorem tensorSpatialDiv_add {T S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {r : EuclideanSpace ℝ (Fin 3)}
    (hT : ∀ α β, DifferentiableAt ℝ (fun x ↦ T x α β) r)
    (hS : ∀ α β, DifferentiableAt ℝ (fun x ↦ S x α β) r) :
    tensorSpatialDiv (fun x ↦ T x + S x) r = tensorSpatialDiv T r + tensorSpatialDiv S r := by
  ext α
  simp only [PaperLib.Analysis.PDE.divMatrix_apply, Matrix.add_apply, PiLp.add_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ ↦
    PaperLib.Analysis.PDE.partialDeriv_add β (hT α β) (hS α β)

/-- Subtractivity of `tensorSpatialDiv` for entrywise differentiable tensor fields. -/
theorem tensorSpatialDiv_sub {T S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {r : EuclideanSpace ℝ (Fin 3)}
    (hT : ∀ α β, DifferentiableAt ℝ (fun x ↦ T x α β) r)
    (hS : ∀ α β, DifferentiableAt ℝ (fun x ↦ S x α β) r) :
    tensorSpatialDiv (fun x ↦ T x - S x) r = tensorSpatialDiv T r - tensorSpatialDiv S r := by
  ext α
  simp only [PaperLib.Analysis.PDE.divMatrix_apply, Matrix.sub_apply, PiLp.sub_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ ↦
    PaperLib.Analysis.PDE.partialDeriv_sub β (hT α β) (hS α β)

/-- Finite-sum linearity of `tensorSpatialDiv` across frequency groups. -/
theorem tensorSpatialDiv_finset_sum {ι : Type*} (s : Finset ι)
    {T : ι → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hT : ∀ i ∈ s, ∀ α β, DifferentiableAt ℝ (fun x ↦ T i x α β) r) :
    tensorSpatialDiv (fun x ↦ ∑ i ∈ s, T i x) r = ∑ i ∈ s, tensorSpatialDiv (T i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorSpatialDiv_zero]
  | insert a s ha ih =>
    have haT : ∀ α β, DifferentiableAt ℝ (fun x ↦ T a x α β) r :=
      hT a (Finset.mem_insert_self a s)
    have hsT : ∀ α β, DifferentiableAt ℝ (fun x ↦ (∑ i ∈ s, T i x) α β) r := fun α β ↦ by
      have hsum : (fun x ↦ (∑ i ∈ s, T i x) α β) = fun x ↦ ∑ i ∈ s, T i x α β := by
        ext x; simp [Matrix.sum_apply]
      rw [hsum]
      exact DifferentiableAt.fun_sum fun i hi ↦ hT i (Finset.mem_insert_of_mem hi) α β
    simp only [Finset.sum_insert ha]
    rw [tensorSpatialDiv_add haT hsT, ih (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))]

end DifferentialOperators

/-! ### 2. Planckian distribution, radiation constant, and exact Stefan–Boltzmann law -/

section Planckian

/-- Spectral Planckian radiation intensity
`B(ν, T) = (2h / c²) ν³ / (exp(hν / (k_B T)) - 1)`. -/
def planckSpectral (h c kB T ν : ℝ) : ℝ :=
  (2 * h / c ^ 2) * (ν ^ 3 / (Real.exp (h * ν / (kB * T)) - 1))

/-- Unfolding lemma for `planckSpectral`. -/
theorem planckSpectral_def (h c kB T ν : ℝ) :
    planckSpectral h c kB T ν =
      (2 * h / c ^ 2) * (ν ^ 3 / (Real.exp (h * ν / (kB * T)) - 1)) := by rfl

/-- Multigroup Planckian function
`B_g(T) = (2h / c²) ∫_{ν_lo}^{ν_hi} ν³ / (exp(hν / (k_B T)) - 1) dν`. -/
def planckGroup (h c kB ν_lo ν_hi T : ℝ) : ℝ :=
  (2 * h / c ^ 2) * ∫ ν in Set.Ioc ν_lo ν_hi, ν ^ 3 / (Real.exp (h * ν / (kB * T)) - 1)

/-- Unfolding lemma for `planckGroup`. -/
theorem planckGroup_def (h c kB ν_lo ν_hi T : ℝ) :
    planckGroup h c kB ν_lo ν_hi T =
      (2 * h / c ^ 2) * ∫ ν in Set.Ioc ν_lo ν_hi, ν ^ 3 / (Real.exp (h * ν / (kB * T)) - 1) := by
  rfl

/-- Bridge expressing `planckGroup` as an interval integral `∫ ν in ν_lo..ν_hi` for
`ν_lo ≤ ν_hi`. -/
theorem planckGroup_eq_intervalIntegral {h c kB ν_lo ν_hi T : ℝ} (hle : ν_lo ≤ ν_hi) :
    planckGroup h c kB ν_lo ν_hi T =
      (2 * h / c ^ 2) * ∫ ν in ν_lo..ν_hi, ν ^ 3 / (Real.exp (h * ν / (kB * T)) - 1) := by
  rw [planckGroup_def, intervalIntegral.integral_of_le hle]

/-- `planckGroup` equals the set integral of `planckSpectral` over `Set.Ioc ν_lo ν_hi`. -/
theorem planckGroup_eq_setIntegral_planckSpectral (h c kB ν_lo ν_hi T : ℝ) :
    planckGroup h c kB ν_lo ν_hi T =
      ∫ ν in Set.Ioc ν_lo ν_hi, planckSpectral h c kB T ν := by
  simp_rw [planckGroup_def, planckSpectral_def, MeasureTheory.integral_const_mul]

@[simp, grind =]
theorem planckGroup_self (h c kB ν T : ℝ) : planckGroup h c kB ν ν T = 0 := by
  simp [planckGroup_def]

/-- Radiation energy density constant `a_R = 8 π⁵ k_B⁴ / (15 h³ c³)`. -/
def radiationConst (h c kB : ℝ) : ℝ :=
  8 * Real.pi ^ 5 * kB ^ 4 / (15 * h ^ 3 * c ^ 3)

/-- Unfolding lemma for `radiationConst`. -/
theorem radiationConst_def (h c kB : ℝ) :
    radiationConst h c kB = 8 * Real.pi ^ 5 * kB ^ 4 / (15 * h ^ 3 * c ^ 3) := by rfl

/-- Strict positivity of the radiation constant `a_R` for positive physical constants. -/
theorem radiationConst_pos {h c kB : ℝ} (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) :
    0 < radiationConst h c kB := by
  rw [radiationConst_def]
  positivity

/-- Strict positivity of `planckSpectral h c kB T ν` for positive physical constants, temperature,
and photon frequency. -/
theorem planckSpectral_pos {h c kB T ν : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) (hT : 0 < T) (hν : 0 < ν) :
    0 < planckSpectral h c kB T ν := by
  rw [planckSpectral_def]
  have hexp : 0 < Real.exp (h * ν / (kB * T)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  positivity

/-- Strict monotonicity of `planckSpectral` with respect to temperature `T > 0` at any fixed photon
frequency `ν > 0`. -/
theorem planckSpectral_strictMono_temp {h c kB T₁ T₂ ν : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) (hν : 0 < ν) (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    planckSpectral h c kB T₁ ν < planckSpectral h c kB T₂ ν := by
  have hT₂ : 0 < T₂ := hT₁.trans hT
  have harg : h * ν / (kB * T₂) < h * ν / (kB * T₁) :=
    div_lt_div_of_pos_left (mul_pos hh hν) (mul_pos hkB hT₁) (mul_lt_mul_of_pos_left hT hkB)
  have hden₂ : 0 < Real.exp (h * ν / (kB * T₂)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hden : Real.exp (h * ν / (kB * T₂)) - 1 < Real.exp (h * ν / (kB * T₁)) - 1 :=
    sub_lt_sub_right (Real.exp_lt_exp.mpr harg) 1
  rw [planckSpectral_def, planckSpectral_def]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left (pow_pos hν 3) hden₂ hden) (by positivity)

private def cubicExpAntideriv (m x : ℝ) : ℝ :=
  -(x ^ 3 / m + 3 * x ^ 2 / m ^ 2 + 6 * x / m ^ 3 + 6 / m ^ 4) * Real.exp (-m * x)

private lemma hasDerivAt_cubicExpAntideriv {m : ℝ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (cubicExpAntideriv m) (x ^ 3 * Real.exp (-m * x)) x := by
  have hm0 : m ≠ 0 := hm.ne'
  have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / m) (3 * x ^ 2 / m) x := by
    simpa [Nat.reduceSub] using (hasDerivAt_pow 3 x).div_const m
  have hp2 : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2 / m ^ 2) (6 * x / m ^ 2) x := by
    convert ((hasDerivAt_pow 2 x).const_mul 3).div_const (m ^ 2) using 1
    ring
  have hp3 : HasDerivAt (fun y : ℝ ↦ 6 * y / m ^ 3) (6 / m ^ 3) x := by
    simpa using ((hasDerivAt_id x).const_mul 6).div_const (m ^ 3)
  have hp4 : HasDerivAt (fun _ : ℝ ↦ 6 / m ^ 4) 0 x := hasDerivAt_const x (6 / m ^ 4)
  have hpoly : HasDerivAt
      (fun y : ℝ ↦ -(y ^ 3 / m + 3 * y ^ 2 / m ^ 2 + 6 * y / m ^ 3 + 6 / m ^ 4))
      (-(3 * x ^ 2 / m + 6 * x / m ^ 2 + 6 / m ^ 3 + 0)) x :=
    (((hp1.add hp2).add hp3).add hp4).neg
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-m * y)) (Real.exp (-m * x) * (-m)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ -m * y) (-m) x := by
      simpa using (hasDerivAt_id x).const_mul (-m)
    exact (Real.hasDerivAt_exp (-m * x)).comp x hlin
  have hprod := hpoly.fun_mul hexp
  have hfun : (fun y : ℝ ↦
      -(y ^ 3 / m + 3 * y ^ 2 / m ^ 2 + 6 * y / m ^ 3 + 6 / m ^ 4) * Real.exp (-m * y)) =
      cubicExpAntideriv m := rfl
  rw [hfun] at hprod
  convert hprod using 1
  field_simp
  ring

private lemma tendsto_pow_mul_exp_neg_mul {m : ℝ} (hm : 0 < m) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-m * x)) atTop (𝓝 0) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hscale : Tendsto (fun x : ℝ ↦ (m * x) ^ k * Real.exp (-(m * x))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (Filter.tendsto_id.const_mul_atTop hm)
  have hconst : Tendsto (fun x : ℝ ↦ (m ^ k)⁻¹ * ((m * x) ^ k * Real.exp (-(m * x))))
      atTop (𝓝 ((m ^ k)⁻¹ * 0)) := hscale.const_mul (m ^ k)⁻¹
  rw [mul_zero] at hconst
  refine hconst.congr fun x ↦ ?_
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hm0), one_mul, neg_mul]

private lemma tendsto_cubicExpAntideriv_atTop {m : ℝ} (hm : 0 < m) :
    Tendsto (cubicExpAntideriv m) atTop (𝓝 0) := by
  have h3 := (tendsto_pow_mul_exp_neg_mul hm 3).const_mul (-m⁻¹)
  have h2 := (tendsto_pow_mul_exp_neg_mul hm 2).const_mul (-(3 / m ^ 2))
  have h1 := (tendsto_pow_mul_exp_neg_mul hm 1).const_mul (-(6 / m ^ 3))
  have h0 := (tendsto_pow_mul_exp_neg_mul hm 0).const_mul (-(6 / m ^ 4))
  have hsum := ((h3.add h2).add h1).add h0
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr fun x ↦ ?_
  simp only [cubicExpAntideriv, pow_one, pow_zero]
  ring

private lemma integrableOn_Ioi_cubic_mul_exp {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun x : ℝ ↦ x ^ 3 * Real.exp (-m * x)) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_cubicExpAntideriv hm x)
    (fun _ hx ↦ mul_nonneg (pow_nonneg hx.out.le 3) (Real.exp_nonneg _))
    (tendsto_cubicExpAntideriv_atTop hm)

private lemma integral_Ioi_cubic_mul_exp {m : ℝ} (hm : 0 < m) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 3 * Real.exp (-m * x) = 6 / m ^ 4 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ hasDerivAt_cubicExpAntideriv hm x)
    (fun _ hx ↦ mul_nonneg (pow_nonneg hx.out.le 3) (Real.exp_nonneg _))
    (tendsto_cubicExpAntideriv_atTop hm)]
  simp [cubicExpAntideriv]

private lemma hasSum_six_div_succ_pow_four :
    HasSum (fun n : ℕ ↦ 6 / ((n : ℝ) + 1) ^ 4) (Real.pi ^ 4 / 15) := by
  have hshift : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
    simpa using h
  have hmul : HasSum (fun n : ℕ ↦ (6 : ℝ) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4))
      (6 * (Real.pi ^ 4 / 90)) := hshift.mul_left 6
  have hfun : (fun n : ℕ ↦ (6 : ℝ) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4)) =
      fun n : ℕ ↦ 6 / ((n : ℝ) + 1) ^ 4 := by
    ext n; push_cast; ring
  have hrhs : (6 : ℝ) * (Real.pi ^ 4 / 90) = Real.pi ^ 4 / 15 := by ring
  rwa [← hfun, ← hrhs]

private lemma hasSum_cubic_exp_series {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ x ^ 3 * Real.exp (-(((n : ℝ) + 1) * x)))
      (x ^ 3 / (Real.exp x - 1)) := by
  have hr_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hgeom : HasSum (fun n : ℕ ↦ (Real.exp (-x)) ^ n) (1 - Real.exp (-x))⁻¹ :=
    hasSum_geometric_of_lt_one (Real.exp_nonneg _) hr_lt
  have hmul := hgeom.mul_left (x ^ 3 * Real.exp (-x))
  convert hmul using 1
  · ext n
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    ring
  · have hexp_ne : Real.exp x ≠ 0 := Real.exp_ne_zero x
    have h1_ne : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
    have h2_ne : 1 - Real.exp (-x) ≠ 0 := (sub_pos.mpr hr_lt).ne'
    rw [mul_assoc, div_eq_mul_inv]
    congr 1
    rw [Real.exp_neg]
    field_simp

private lemma measurable_planckKernel :
    Measurable (fun x : ℝ ↦ x ^ 3 / (Real.exp x - 1)) :=
  (measurable_id.pow_const 3).div ((Real.measurable_exp).sub measurable_const)

private lemma integral_Ioi_planckKernel_eq_pi_pow_four_div_fifteen :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 3 / (Real.exp x - 1) = Real.pi ^ 4 / 15 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℕ → ℝ → ℝ := fun n x ↦ x ^ 3 * Real.exp (-(((n : ℝ) + 1) * x))
  have hF_fun : ∀ n : ℕ, F n = fun x : ℝ ↦ x ^ 3 * Real.exp (-((n : ℝ) + 1) * x) := fun n ↦ by
    ext x
    change x ^ 3 * Real.exp (-(((n : ℝ) + 1) * x)) = x ^ 3 * Real.exp (-((n : ℝ) + 1) * x)
    rw [neg_mul]
  have hF_int : ∀ n, Integrable (F n) μ := fun n ↦ by
    rw [hF_fun n]
    exact integrableOn_Ioi_cubic_mul_exp (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  have hF_eval : ∀ n : ℕ, ∫ x, F n x ∂μ = 6 / ((n : ℝ) + 1) ^ 4 := fun n ↦ by
    rw [hF_fun n]
    exact integral_Ioi_cubic_mul_exp (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  have hF_norm_eq : ∀ n : ℕ, ∫ x, ‖F n x‖ ∂μ = 6 / ((n : ℝ) + 1) ^ 4 := fun n ↦ by
    have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ F n x := fun x hx ↦
      mul_nonneg (pow_nonneg hx.out.le 3) (Real.exp_nonneg _)
    calc ∫ x, ‖F n x‖ ∂μ
        = ∫ x, F n x ∂μ := integral_congr_ae
          ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
            by simp only [Real.norm_of_nonneg (hnn x hx)])
      _ = 6 / ((n : ℝ) + 1) ^ 4 := hF_eval n
  have hF_sum : Summable fun n ↦ ∫ x, ‖F n x‖ ∂μ := by
    simp_rw [hF_norm_eq]
    exact hasSum_six_div_succ_pow_four.summable
  have hhas : HasSum (fun n ↦ ∫ x, F n x ∂μ) (∫ x, (∑' n, F n x) ∂μ) :=
    hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hlim : (fun n : ℕ ↦ ∫ x, F n x ∂μ) = fun n : ℕ ↦ 6 / ((n : ℝ) + 1) ^ 4 :=
    funext hF_eval
  have htsum_eq : ∫ x, (∑' n, F n x) ∂μ = Real.pi ^ 4 / 15 := by
    rw [hlim] at hhas
    exact hhas.unique hasSum_six_div_succ_pow_four
  have hae : (fun x : ℝ ↦ ∑' n, F n x) =ᵐ[μ] fun x : ℝ ↦ x ^ 3 / (Real.exp x - 1) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hasSum_cubic_exp_series hx.out).tsum_eq
  calc ∫ x in Set.Ioi (0 : ℝ), x ^ 3 / (Real.exp x - 1)
      = ∫ x, (∑' n, F n x) ∂μ := integral_congr_ae hae.symm
    _ = Real.pi ^ 4 / 15 := htsum_eq

private lemma integrableOn_Ioi_planckKernel :
    IntegrableOn (fun x : ℝ ↦ x ^ 3 / (Real.exp x - 1)) (Set.Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℕ → ℝ → ℝ := fun n x ↦ x ^ 3 * Real.exp (-(((n : ℝ) + 1) * x))
  have hF_fun : ∀ n : ℕ, F n = fun x : ℝ ↦ x ^ 3 * Real.exp (-((n : ℝ) + 1) * x) := fun n ↦ by
    ext x
    change x ^ 3 * Real.exp (-(((n : ℝ) + 1) * x)) = x ^ 3 * Real.exp (-((n : ℝ) + 1) * x)
    rw [neg_mul]
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ := fun n ↦
    ((continuous_pow 3).mul (Real.continuous_exp.comp
      ((continuous_const_mul _).neg))).continuousOn.aestronglyMeasurable measurableSet_Ioi
  have hF_int : ∀ n, Integrable (F n) μ := fun n ↦ by
    rw [hF_fun n]
    exact integrableOn_Ioi_cubic_mul_exp (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  have hF_eval : ∀ n : ℕ, ∫ x, F n x ∂μ = 6 / ((n : ℝ) + 1) ^ 4 := fun n ↦ by
    rw [hF_fun n]
    exact integral_Ioi_cubic_mul_exp (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  have hF_norm_eq : ∀ n : ℕ, ∫ x, ‖F n x‖ ∂μ = 6 / ((n : ℝ) + 1) ^ 4 := fun n ↦ by
    have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ F n x := fun x hx ↦
      mul_nonneg (pow_nonneg hx.out.le 3) (Real.exp_nonneg _)
    calc ∫ x, ‖F n x‖ ∂μ
        = ∫ x, F n x ∂μ := integral_congr_ae
          ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
            by simp only [Real.norm_of_nonneg (hnn x hx)])
      _ = 6 / ((n : ℝ) + 1) ^ 4 := hF_eval n
  have hlint : ∫⁻ x, ‖x ^ 3 / (Real.exp x - 1)‖ₑ ∂μ < ∞ := by
    have hae : (fun x : ℝ ↦ ‖x ^ 3 / (Real.exp x - 1)‖ₑ) =ᵐ[μ]
        fun x : ℝ ↦ ∑' n, ‖F n x‖ₑ := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_
      dsimp only
      have hF0 : ∀ n, 0 ≤ F n x := fun n ↦
        mul_nonneg (pow_nonneg hx.out.le 3) (Real.exp_nonneg _)
      have htsum_val : x ^ 3 / (Real.exp x - 1) = ∑' n, F n x :=
        (hasSum_cubic_exp_series hx.out).tsum_eq.symm
      rw [htsum_val]
      have hsumm : Summable fun n ↦ ‖F n x‖₊ := by
        rw [← NNReal.summable_coe]
        refine (hasSum_cubic_exp_series hx.out).summable.congr fun n ↦ ?_
        rw [coe_nnNorm, Real.norm_of_nonneg (hF0 n)]
      have htsum0 : 0 ≤ ∑' n, F n x := tsum_nonneg hF0
      have heq_nn : (∑' n, (‖F n x‖₊ : ℝ)) = ∑' n, F n x := by
        refine tsum_congr fun n ↦ ?_
        rw [coe_nnNorm, Real.norm_of_nonneg (hF0 n)]
      have heq_coe : ((∑' n, ‖F n x‖₊ : ℝ≥0) : ℝ) = ∑' n, F n x := by
        rw [NNReal.coe_tsum, heq_nn]
      have henorm : ‖∑' n, F n x‖ₑ = (∑' n, ‖F n x‖₊ : ℝ≥0) := by
        rw [Real.eNorm_of_nonneg htsum0, ← heq_coe, ENNReal.ofReal_coe_nnreal]
      rw [henorm, ENNReal.coe_tsum hsumm]
      refine tsum_congr fun n ↦ ?_
      rw [Real.eNorm_of_nonneg (hF0 n), Real.nnNorm_of_nonneg (hF0 n),
        ENNReal.ofReal_eq_coe_nnreal (hF0 n)]
    rw [lintegral_congr_ae hae, lintegral_tsum fun n ↦ (hF_meas n).eNorm]
    have hEq : (fun n : ℕ ↦ ∫⁻ x, ‖F n x‖ₑ ∂μ) =
        fun n : ℕ ↦ ENNReal.ofReal (6 / ((n : ℝ) + 1) ^ 4) := by
      ext n
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int n), hF_norm_eq n]
    rw [hEq, lt_top_iff_ne_top]
    let gNN : ℕ → ℝ≥0 := fun n ↦ ⟨6 / ((n : ℝ) + 1) ^ 4, by positivity⟩
    have hsumm_nn : Summable gNN := by
      rw [← NNReal.summable_coe]
      exact hasSum_six_div_succ_pow_four.summable
    have htop := ENNReal.tsum_coe_ne_top_iff_summable.mpr hsumm_nn
    have hcoe_eq : (fun n : ℕ ↦ (gNN n : ℝ≥0∞)) =
        fun n : ℕ ↦ ENNReal.ofReal (6 / ((n : ℝ) + 1) ^ 4) := by
      ext n
      change (gNN n : ℝ≥0∞) = ENNReal.ofReal (gNN n : ℝ)
      rw [ENNReal.ofReal_coe_nnreal]
    rwa [hcoe_eq] at htop
  exact ⟨measurable_planckKernel.aestronglyMeasurable, hlint⟩

/-- Integrability of `planckSpectral h c kB T` on `(0, ∞)` for positive physical constants and
temperature. -/
theorem integrableOn_Ioi_planckSpectral {h c kB T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) (hT : 0 < T) :
    IntegrableOn (planckSpectral h c kB T) (Set.Ioi 0) := by
  let b : ℝ := h / (kB * T)
  have hb : 0 < b := by positivity
  have hcomp : IntegrableOn (fun ν : ℝ ↦ (b * ν) ^ 3 / (Real.exp (b * ν) - 1)) (Set.Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ x ^ 3 / (Real.exp x - 1)) 0 hb, mul_zero]
    exact integrableOn_Ioi_planckKernel
  have hscale : planckSpectral h c kB T =
      fun ν ↦ ((2 * h / c ^ 2) / b ^ 3) * ((b * ν) ^ 3 / (Real.exp (b * ν) - 1)) := by
    ext ν
    rw [planckSpectral_def]
    have hb0 : b ≠ 0 := hb.ne'
    have hc0 : c ≠ 0 := hc.ne'
    simp only [b]
    field_simp
  rw [hscale]
  exact hcomp.const_mul ((2 * h / c ^ 2) / b ^ 3)

private lemma integrableOn_Ioc_planckKernel {h c kB ν_lo ν_hi T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) (hT : 0 < T) (hlo : 0 ≤ ν_lo) :
    IntegrableOn (fun ν ↦ ν ^ 3 / (Real.exp (h * ν / (kB * T)) - 1)) (Set.Ioc ν_lo ν_hi) := by
  have hint : IntegrableOn (fun ν ↦ (2 * h / c ^ 2)⁻¹ * planckSpectral h c kB T ν) (Set.Ioi 0) :=
    (integrableOn_Ioi_planckSpectral hh hc hkB hT).const_mul _
  have hmono : IntegrableOn (fun ν ↦ (2 * h / c ^ 2)⁻¹ * planckSpectral h c kB T ν)
      (Set.Ioc ν_lo ν_hi) :=
    hint.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hlo))
  refine hmono.congr_fun (fun ν _ ↦ ?_) measurableSet_Ioc
  dsimp only
  have hc0 : c ≠ 0 := hc.ne'
  have hh0 : h ≠ 0 := hh.ne'
  rw [planckSpectral_def]
  field_simp

/-- Strict positivity of the group Planckian `planckGroup` on any nonempty positive frequency
band `0 ≤ ν_lo < ν_hi`. -/
theorem planckGroup_pos {h c kB ν_lo ν_hi T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) (hT : 0 < T)
    (hlo : 0 ≤ ν_lo) (hlt : ν_lo < ν_hi) :
    0 < planckGroup h c kB ν_lo ν_hi T := by
  rw [planckGroup_eq_setIntegral_planckSpectral]
  have hint : IntegrableOn (planckSpectral h c kB T) (Set.Ioc ν_lo ν_hi) :=
    (integrableOn_Ioi_planckSpectral hh hc hkB hT).mono_set
      (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hlo))
  refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hint |>.mpr ?_
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun ν hν ↦ ?_
    exact (planckSpectral_pos hh hc hkB hT (hlo.trans_lt hν.1)).le
  · have hsub : Set.Ioo ν_lo ν_hi ⊆
        Function.support (planckSpectral h c kB T) ∩ Set.Ioc ν_lo ν_hi := by
      intro ν hν
      refine ⟨?_, hν.1, hν.2.le⟩
      exact (planckSpectral_pos hh hc hkB hT (hlo.trans_lt hν.1)).ne'
    have hne : (Set.Ioo ν_lo ν_hi).Nonempty := ⟨(ν_lo + ν_hi) / 2, by linarith, by linarith⟩
    exact (isOpen_Ioo.measure_pos volume hne).trans_le (measure_mono hsub)

/-- Additivity of `planckGroup` across two adjacent frequency bands `[ν₀, ν₁]` and `[ν₁, ν₂]`
with `0 ≤ ν₀ ≤ ν₁ ≤ ν₂`. -/
theorem planckGroup_adjacent_add {h c kB ν₀ ν₁ ν₂ T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) (hT : 0 < T)
    (h0 : 0 ≤ ν₀) (h01 : ν₀ ≤ ν₁) (h12 : ν₁ ≤ ν₂) :
    planckGroup h c kB ν₀ ν₁ T + planckGroup h c kB ν₁ ν₂ T =
      planckGroup h c kB ν₀ ν₂ T := by
  rw [planckGroup_eq_intervalIntegral h01, planckGroup_eq_intervalIntegral h12,
    planckGroup_eq_intervalIntegral (h01.trans h12), ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mpr
      (integrableOn_Ioc_planckKernel hh hc hkB hT h0)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mpr
      (integrableOn_Ioc_planckKernel hh hc hkB hT (h0.trans h01))

/-- Telescoping partition additivity of `planckGroup` across a monotone frequency grid
`0 ≤ ν 0 ≤ ν 1 ≤ ... ≤ ν G`. -/
theorem sum_planckGroup_eq {h c kB T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) (hT : 0 < T)
    (G : ℕ) (ν : ℕ → ℝ) (h0 : 0 ≤ ν 0) (hmono : ∀ g, g < G → ν g ≤ ν (g + 1)) :
    ∑ g ∈ Finset.range G, planckGroup h c kB (ν g) (ν (g + 1)) T =
      planckGroup h c kB (ν 0) (ν G) T := by
  induction G with
  | zero => simp
  | succ G ih =>
    have h0G : ν 0 ≤ ν G := by
      clear ih
      induction G with
      | zero => exact le_rfl
      | succ k ihk =>
        exact (ihk (fun g hg ↦ hmono g (Nat.lt_succ_of_lt hg))).trans
          (hmono k (Nat.lt_succ_of_lt (Nat.lt_succ_self k)))
    rw [Finset.sum_range_succ, ih (fun g hg ↦ hmono g (Nat.lt_succ_of_lt hg)),
      planckGroup_adjacent_add hh hc hkB hT h0 h0G (hmono G (Nat.lt_succ_self G))]

/-- **Exact Stefan–Boltzmann law**: integrating the spectral Planckian intensity `B(ν, T)` over
all positive frequencies `(0, ∞)` yields
`∫_{0}^{∞} B(ν, T) dν = (c * a_R / (4π)) * T⁴`. -/
theorem integral_Ioi_planckSpectral_eq_stefanBoltzmann {h c kB T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) (hT : 0 < T) :
    ∫ ν in Set.Ioi (0 : ℝ), planckSpectral h c kB T ν =
      (c * radiationConst h c kB / (4 * Real.pi)) * T ^ 4 := by
  let b : ℝ := h / (kB * T)
  have hb : 0 < b := by positivity
  have hscale : planckSpectral h c kB T =
      fun ν ↦ ((2 * h / c ^ 2) / b ^ 3) * ((b * ν) ^ 3 / (Real.exp (b * ν) - 1)) := by
    ext ν
    rw [planckSpectral_def]
    have hb0 : b ≠ 0 := hb.ne'
    have hc0 : c ≠ 0 := hc.ne'
    simp only [b]
    field_simp
  rw [hscale, MeasureTheory.integral_const_mul,
    integral_comp_mul_left_Ioi (fun x : ℝ ↦ x ^ 3 / (Real.exp x - 1)) 0 hb,
    mul_zero, smul_eq_mul, integral_Ioi_planckKernel_eq_pi_pow_four_div_fifteen]
  rw [radiationConst_def]
  have hh0 : h ≠ 0 := hh.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hkB0 : kB ≠ 0 := hkB.ne'
  have hT0 : T ≠ 0 := hT.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [b]
  field_simp
  ring

/-- Stefan–Boltzmann law in integrated-intensity form `4π ∫₀^∞ B(ν, T) dν = c a_R T⁴`. -/
theorem four_pi_mul_integral_Ioi_planckSpectral {h c kB T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) (hT : 0 < T) :
    4 * Real.pi * ∫ ν in Set.Ioi (0 : ℝ), planckSpectral h c kB T ν =
      c * radiationConst h c kB * T ^ 4 := by
  rw [integral_Ioi_planckSpectral_eq_stefanBoltzmann hh hc hkB hT]
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end Planckian

/-! ### 3. Fleck–Cummings spectral opacity and material energy -/

section FleckCummings

/-- Fleck–Cummings spectral absorption opacity `ϰ(ν, T) = (27 / ν³)(1 - exp(-ν / T))`. -/
def fleckCummingsOpacity (ν T : ℝ) : ℝ :=
  (27 / ν ^ 3) * (1 - Real.exp (-ν / T))

/-- Unfolding lemma for `fleckCummingsOpacity`. -/
theorem fleckCummingsOpacity_def (ν T : ℝ) :
    fleckCummingsOpacity ν T = (27 / ν ^ 3) * (1 - Real.exp (-ν / T)) := by rfl

/-- Linear Fleck–Cummings material internal energy density `ε(T) = c_v T`. -/
def fleckCummingsEnergy (cv T : ℝ) : ℝ := cv * T

/-- Unfolding lemma for `fleckCummingsEnergy`. -/
theorem fleckCummingsEnergy_def (cv T : ℝ) :
    fleckCummingsEnergy cv T = cv * T := by rfl

/-- Derivative of `T ↦ fleckCummingsEnergy cv T` equals the heat capacity `cv`. -/
theorem deriv_fleckCummingsEnergy (cv T : ℝ) :
    deriv (fleckCummingsEnergy cv) T = cv := by
  have hfun : fleckCummingsEnergy cv = fun y : ℝ ↦ cv * y := rfl
  have h : HasDerivAt (fun y : ℝ ↦ cv * y) cv T := by
    simpa using (hasDerivAt_id T).const_mul cv
  rw [hfun]
  exact h.deriv

/-- Strict positivity of the Fleck–Cummings opacity for `0 < ν` and `0 < T`. -/
theorem fleckCummingsOpacity_pos {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    0 < fleckCummingsOpacity ν T := by
  rw [fleckCummingsOpacity_def]
  have hfactor : 0 < 1 - Real.exp (-ν / T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hν) hT))
  positivity

/-- Strict decrease of the Fleck–Cummings opacity in material temperature `T > 0` for fixed
frequency `ν > 0`. -/
theorem fleckCummingsOpacity_strictAnti_temp {ν T₁ T₂ : ℝ}
    (hν : 0 < ν) (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    fleckCummingsOpacity ν T₂ < fleckCummingsOpacity ν T₁ := by
  have hT₂ : 0 < T₂ := hT₁.trans hT
  have hdiv : ν / T₂ < ν / T₁ := div_lt_div_of_pos_left hν hT₁ hT
  have hneg : -ν / T₁ < -ν / T₂ := by
    rw [neg_div, neg_div]
    exact neg_lt_neg hdiv
  have hexp : Real.exp (-ν / T₁) < Real.exp (-ν / T₂) := Real.exp_lt_exp.mpr hneg
  rw [fleckCummingsOpacity_def, fleckCummingsOpacity_def]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hexp 1) (by positivity)

private lemma strictAntiOn_one_sub_exp_neg_div_cube :
    StrictAntiOn (fun x : ℝ ↦ (1 - Real.exp (-x)) / x ^ 3) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun x ↦ (1 - Real.exp (-x)) / x ^ 3
  let g' : ℝ → ℝ := fun x ↦ (Real.exp (-x) * (x + 3) - 3) / x ^ 4
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · refine ContinuousOn.div
      (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
      (continuousOn_pow 3) (fun x hx ↦ pow_ne_zero 3 hx.out.ne')
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hx.out
    have hnum : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) (Real.exp (-x)) x := by
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
        (hasDerivAt_id x).neg.exp
      have hsub := (hasDerivAt_const x (1 : ℝ)).fun_sub hexp
      convert hsub using 1
      ring
    have hden : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
      simpa [Nat.reduceSub] using hasDerivAt_pow 3 x
    have hdiv : HasDerivAt g (g' x) x := by
      convert hnum.fun_div hden (pow_ne_zero 3 hx0.ne') using 1
      have hxne : x ≠ 0 := hx0.ne'
      dsimp [g']
      field_simp
      ring
    rw [hdiv.deriv]
    have hexp_gt : x + 3 < 3 * Real.exp x := by
      have hlin := Real.add_one_lt_exp hx0.ne'
      linarith
    have hmul_lt : Real.exp (-x) * (x + 3) < 3 := by
      have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
      calc Real.exp (-x) * (x + 3)
          < Real.exp (-x) * (3 * Real.exp x) := mul_lt_mul_of_pos_left hexp_gt hpos
        _ = 3 * (Real.exp (-x) * Real.exp x) := by ring
        _ = 3 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hmul_lt) (pow_pos hx0 4)

/-- Strict decrease of the Fleck–Cummings opacity in photon frequency `ν > 0` for fixed
temperature `T > 0`. -/
theorem fleckCummingsOpacity_strictAnti_freq {ν₁ ν₂ T : ℝ}
    (hT : 0 < T) (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂) :
    fleckCummingsOpacity ν₂ T < fleckCummingsOpacity ν₁ T := by
  have hx₁ : 0 < ν₁ / T := div_pos hν₁ hT
  have hx₂ : 0 < ν₂ / T := div_pos (hν₁.trans hν) hT
  have hxlt : ν₁ / T < ν₂ / T := div_lt_div_of_pos_right hν hT
  have hanti := strictAntiOn_one_sub_exp_neg_div_cube hx₁ hx₂ hxlt
  have hid (ν : ℝ) : fleckCummingsOpacity ν T =
      (27 / T ^ 3) * ((1 - Real.exp (-(ν / T))) / (ν / T) ^ 3) := by
    rw [fleckCummingsOpacity_def]
    have hT0 : T ≠ 0 := hT.ne'
    rw [neg_div]
    field_simp
  rw [hid ν₁, hid ν₂]
  exact mul_lt_mul_of_pos_left hanti (by positivity)

end FleckCummings

attribute [nolint defsWithUnderscore] advectiveDeriv spatialDiv tensorSpatialDiv planckSpectral
  planckGroup radiationConst fleckCummingsOpacity fleckCummingsEnergy

end Papers.arxiv_2308_15375
