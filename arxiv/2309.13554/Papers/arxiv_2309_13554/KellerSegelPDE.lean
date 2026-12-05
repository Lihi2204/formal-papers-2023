/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang, "A
   Novel Stochastic Interacting Particle-Field Algorithm for 3D Parabolic-Parabolic Keller-Segel
   Chemotaxis System", arXiv:2309.13554, https://arxiv.org/abs/2309.13554, DOI:
   https://doi.org/10.1007/s10915-025-02816-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Parabolic-Parabolic Keller-Segel PDE, Mass Conservation, and Classical Witnesses

Continuous partial differential equation formulation for the chemotaxis Keller-Segel (KS) system
in general finite-dimensional Euclidean spaces, divergence and flux identities, total-mass
conservation, and explicit classical smooth solution witnesses.

## Main declarations

* `Papers.«arxiv-2309.13554».ksFlux`: the chemotactic particle flux
  $\mu \nabla \rho - \chi \rho \nabla c$.
* `Papers.«arxiv-2309.13554».IsClassicalKellerSegelOn`: classical solution predicate for the
  fully parabolic ($\varepsilon > 0$) and parabolic-elliptic ($\varepsilon = 0$) Keller-Segel
  system.
* `Papers.«arxiv-2309.13554».pointwiseDiv_gradient_eq_laplacian`,
  `Papers.«arxiv-2309.13554».pointwiseDiv_smul_eq`,
  `Papers.«arxiv-2309.13554».pointwiseDiv_smul_gradient_eq`,
  `Papers.«arxiv-2309.13554».pointwiseDiv_ksFlux_eq`: divergence-gradient and expanded chemotaxis
  flux identities in arbitrary finite dimension.
* `Papers.«arxiv-2309.13554».integral_pointwiseDiv_eq_zero_of_hasCompactSupport`,
  `Papers.«arxiv-2309.13554».integral_pointwiseDiv_eq_zero_of_integrable`,
  `Papers.«arxiv-2309.13554».integral_pointwiseDiv_ksFlux_eq_zero`,
  `Papers.«arxiv-2309.13554».integral_pointwiseDiv_ksFlux_eq_zero_of_integrable`,
  `Papers.«arxiv-2309.13554».hasDerivAt_integral_density_eq_zero`,
  `Papers.«arxiv-2309.13554».integral_density_eq_const`: whole-space divergence vanishing and
  conservation of total active particle mass.
* `Papers.«arxiv-2309.13554».coupledHeatDensity`,
  `Papers.«arxiv-2309.13554».coupledHeatConc`,
  `Papers.«arxiv-2309.13554».isClassicalKellerSegelOn_coupled_heat_positive`,
  `Papers.«arxiv-2309.13554».isClassicalKellerSegelOn_const_balance`,
  `Papers.«arxiv-2309.13554».isClassicalKellerSegelOn_example1_heat_decay`,
  `Papers.«arxiv-2309.13554».isClassicalKellerSegelOn_liouville2D`,
  `Papers.«arxiv-2309.13554».integral_liouville2D_density`: non-vacuity solution witnesses
  including the positive Gaussian coupled heat-decay profile with positive conserved mass,
  spatially uniform balance, 3D heat-kernel decay, and the exact $8\pi$-mass 2D stationary
  Liouville profile.

## Source correspondence

* `arXiv:2309.13554` (`TDKS-JSC-Final.tex`): Eq. (1) (lines 48-51) and
  Eqs. (2)–(3) (lines 132-136): `ksFlux`, `IsClassicalKellerSegelOn`,
  mass conservation, and classical witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_13554

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Keller-Segel Flux and Classical PDE Solutions -/

section GeneralPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Keller-Segel particle flux $\mu \nabla \rho - \chi \rho \nabla c$ at a point `x`. -/
def ksFlux (μ χ : ℝ) (ρ c : E → ℝ) (x : E) : E :=
  μ • ∇ ρ x - χ • (ρ x • ∇ c x)

/-- Defining formula for `ksFlux`. -/
@[simp, grind =]
theorem ksFlux_def (μ χ : ℝ) (ρ c : E → ℝ) (x : E) :
    ksFlux μ χ ρ c x = μ • ∇ ρ x - χ • (ρ x • ∇ c x) := by
  rw [ksFlux]

/-- Classical solution predicate for the Keller-Segel chemotaxis PDE system
$\partial_t \rho = \nabla \cdot (\mu \nabla \rho - \chi \rho \nabla c)$ and
$\varepsilon \partial_t c = \Delta c - k^2 c + \rho$ on time set `I` and spatial domain `Ω`. -/
def IsClassicalKellerSegelOn (I : Set ℝ) (Ω : Set E) (μ χ ε k : ℝ) (ρ c : ℝ → E → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    ContDiffAt ℝ 2 (ρ t) x ∧
    ContDiffAt ℝ 2 (c t) x ∧
    HasDerivAt (fun s ↦ ρ s x) (pointwiseDiv (ksFlux μ χ (ρ t) (c t)) x) t ∧
    ∃ c' : ℝ, HasDerivAt (fun s ↦ c s x) c' t ∧ ε * c' = Δ (c t) x - k ^ 2 * c t x + ρ t x

/-- Defining characterization of `IsClassicalKellerSegelOn`. -/
theorem isClassicalKellerSegelOn_def (I : Set ℝ) (Ω : Set E) (μ χ ε k : ℝ)
    (ρ c : ℝ → E → ℝ) :
    IsClassicalKellerSegelOn I Ω μ χ ε k ρ c ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        ContDiffAt ℝ 2 (ρ t) x ∧
        ContDiffAt ℝ 2 (c t) x ∧
        HasDerivAt (fun s ↦ ρ s x) (pointwiseDiv (ksFlux μ χ (ρ t) (c t)) x) t ∧
        ∃ c' : ℝ, HasDerivAt (fun s ↦ c s x) c' t ∧
          ε * c' = Δ (c t) x - k ^ 2 * c t x + ρ t x := by
  rw [IsClassicalKellerSegelOn]

private lemma differentiableAt_gradient_of_contDiffAt {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (∇ u) x :=
  (hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero

private lemma fderiv_gradient_apply_inner {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (v : E) :
    ⟪v, fderiv ℝ (∇ u) x v⟫_ℝ = fderiv ℝ (fderiv ℝ u) x v v := by
  have hu' : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcomp : fderiv ℝ (∇ u) x =
      (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ u) x) :=
    ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
      x hu'.hasFDerivAt).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]
  change ⟪v, (toDual ℝ E).symm (fderiv ℝ (fderiv ℝ u) x v)⟫_ℝ = fderiv ℝ (fderiv ℝ u) x v v
  rw [real_inner_comm, toDual_symm_apply]

/-- For a twice continuously differentiable scalar function `u`, the pointwise divergence of its
gradient equals its Laplacian $\nabla \cdot (\nabla u) = \Delta u$. -/
theorem pointwiseDiv_gradient_eq_laplacian {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    pointwiseDiv (∇ u) x = Δ u x := by
  rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E),
    laplacian_eq_traceL, traceL_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact fderiv_gradient_apply_inner hu (stdOrthonormalBasis ℝ E i)

omit [FiniteDimensional ℝ E] in
private lemma pointwiseDiv_sub_of_differentiableAt {u v : E → E} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    pointwiseDiv (fun y ↦ u y - v y) x = pointwiseDiv u x - pointwiseDiv v x := by
  have hd : fderiv ℝ (fun y ↦ u y - v y) x = fderiv ℝ u x - fderiv ℝ v x :=
    (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv
  rw [pointwiseDiv_apply, pointwiseDiv_apply, pointwiseDiv_apply, hd]
  simp

omit [FiniteDimensional ℝ E] in
private lemma pointwiseDiv_const_smul_of_differentiableAt (a : ℝ) {u : E → E} {x : E}
    (hu : DifferentiableAt ℝ u x) :
    pointwiseDiv (fun y ↦ a • u y) x = a * pointwiseDiv u x := by
  have hd : fderiv ℝ (fun y ↦ a • u y) x = a • fderiv ℝ u x :=
    (hu.hasFDerivAt.const_smul a).fderiv
  rw [pointwiseDiv_apply, pointwiseDiv_apply, hd]
  simp [smul_eq_mul]

/-- Divergence product rule $\nabla \cdot (\varphi v) = \langle \nabla \varphi, v \rangle +
\varphi \nabla \cdot v$. -/
theorem pointwiseDiv_smul_eq {φ : E → ℝ} {v : E → E} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hv : DifferentiableAt ℝ v x) :
    pointwiseDiv (fun y ↦ φ y • v y) x = ⟪∇ φ x, v x⟫_ℝ + φ x * pointwiseDiv v x := by
  let b := stdOrthonormalBasis ℝ E
  rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ b, pointwiseDiv_apply,
    LinearMap.trace_eq_sum_inner _ b]
  have hd : fderiv ℝ (fun y ↦ φ y • v y) x =
      φ x • fderiv ℝ v x + (fderiv ℝ φ x).smulRight (v x) :=
    (hφ.hasFDerivAt.smul hv.hasFDerivAt).fderiv
  have hsum : ∀ i, ⟪b i, (fderiv ℝ (fun y ↦ φ y • v y) x) (b i)⟫_ℝ =
      fderiv ℝ φ x (b i) * ⟪b i, v x⟫_ℝ + φ x * ⟪b i, fderiv ℝ v x (b i)⟫_ℝ := fun i ↦ by
    rw [hd, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
      inner_smul_right, inner_smul_right, real_inner_comm (v x) (b i)]
    ring
  simp_rw [ContinuousLinearMap.coe_coe, hsum]
  rw [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [← b.sum_inner_mul_inner (∇ φ x) (v x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_gradient_left]

/-- Expanded product formula for the divergence of the chemotactic term
$\nabla \cdot (f \nabla g) = \langle \nabla f, \nabla g \rangle + f \Delta g$. -/
theorem pointwiseDiv_smul_gradient_eq {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    pointwiseDiv (fun y ↦ f y • ∇ g y) x = ⟪∇ f x, ∇ g x⟫_ℝ + f x * Δ g x := by
  rw [pointwiseDiv_smul_eq (hf.differentiableAt two_ne_zero)
    (differentiableAt_gradient_of_contDiffAt hg), pointwiseDiv_gradient_eq_laplacian hg]

/-- Expanded identity for the divergence of the Keller-Segel flux:
$\nabla \cdot (\mu \nabla \rho - \chi \rho \nabla c) =
\mu \Delta \rho - \chi (\langle \nabla \rho, \nabla c \rangle + \rho \Delta c)$. -/
theorem pointwiseDiv_ksFlux_eq {μ χ : ℝ} {ρ c : E → ℝ} {x : E}
    (hρ : ContDiffAt ℝ 2 ρ x) (hc : ContDiffAt ℝ 2 c x) :
    pointwiseDiv (ksFlux μ χ ρ c) x =
      μ * Δ ρ x - χ * (⟪∇ ρ x, ∇ c x⟫_ℝ + ρ x * Δ c x) := by
  have h1 : DifferentiableAt ℝ (fun y ↦ μ • ∇ ρ y) x :=
    (differentiableAt_gradient_of_contDiffAt hρ).const_smul μ
  have h2 : DifferentiableAt ℝ (fun y ↦ χ • (ρ y • ∇ c y)) x :=
    ((hρ.differentiableAt two_ne_zero).smul
      (differentiableAt_gradient_of_contDiffAt hc)).const_smul χ
  have hfun : ksFlux μ χ ρ c = fun y ↦ μ • ∇ ρ y - χ • (ρ y • ∇ c y) :=
    funext fun y ↦ ksFlux_def μ χ ρ c y
  rw [hfun, pointwiseDiv_sub_of_differentiableAt h1 h2,
    pointwiseDiv_const_smul_of_differentiableAt μ (differentiableAt_gradient_of_contDiffAt hρ),
    pointwiseDiv_const_smul_of_differentiableAt (u := fun y ↦ ρ y • ∇ c y) χ
      ((hρ.differentiableAt two_ne_zero).smul (differentiableAt_gradient_of_contDiffAt hc)),
    pointwiseDiv_gradient_eq_laplacian hρ, pointwiseDiv_smul_gradient_eq hρ hc]

private lemma hasCompactSupport_ksFlux (μ χ : ℝ) {ρ c : E → ℝ} (hsupp : HasCompactSupport ρ) :
    HasCompactSupport (ksFlux μ χ ρ c) :=
  hsupp.mono_of_forall_gradient fun x hx hgx ↦ by simp [ksFlux_def, hx, hgx]

private lemma contDiff_ksFlux (μ χ : ℝ) {ρ c : E → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hc : ContDiff ℝ 2 c) : ContDiff ℝ 1 (ksFlux μ χ ρ c) := by
  have hfun : ksFlux μ χ ρ c = fun x ↦ μ • ∇ ρ x - χ • (ρ x • ∇ c x) :=
    funext fun x ↦ ksFlux_def μ χ ρ c x
  rw [hfun]
  exact ((hρ.gradient_right (m := 1) le_rfl).const_smul μ).sub
    (((hρ.of_le one_le_two).smul (hc.gradient_right (m := 1) le_rfl)).const_smul χ)

/-- If `ρ` is supported inside `closedBall 0 R`, then `ksFlux μ χ ρ c` is also supported inside
`closedBall 0 R`. -/
theorem support_ksFlux_subset (μ χ : ℝ) {ρ c : E → ℝ} {R : ℝ}
    (hR : Function.support ρ ⊆ closedBall (0 : E) R) :
    Function.support (ksFlux μ χ ρ c) ⊆ closedBall (0 : E) R := by
  intro x hx
  by_contra hxn
  have hzero : ρ =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hxn] with y hy
    exact Function.notMem_support.mp fun h ↦ hy (hR h)
  have hρx : ρ x = 0 := hzero.eq_of_nhds
  have hgx : ∇ ρ x = 0 := by rw [gradient, hzero.fderiv_eq]; simp
  exact hx (by simp [ksFlux_def, hρx, hgx])

/-- Continuity of `pointwiseDiv (ksFlux μ χ ρ c)` for globally $C^2$ fields `ρ` and `c`. -/
theorem continuous_pointwiseDiv_ksFlux (μ χ : ℝ) {ρ c : E → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hc : ContDiff ℝ 2 c) :
    Continuous (pointwiseDiv (ksFlux μ χ ρ c)) := by
  have heq : pointwiseDiv (ksFlux μ χ ρ c) =
      fun x ↦ μ * Δ ρ x - χ * (⟪∇ ρ x, ∇ c x⟫_ℝ + ρ x * Δ c x) :=
    funext fun x ↦ pointwiseDiv_ksFlux_eq hρ.contDiffAt hc.contDiffAt
  rw [heq]
  exact (continuous_const.mul hρ.continuous_laplacian).sub
    (continuous_const.mul (((hρ.continuous_gradient two_ne_zero).inner
      (hc.continuous_gradient two_ne_zero)).add (hρ.continuous.mul hc.continuous_laplacian)))

/-! ### Mass Conservation -/

section MassConservation

variable [MeasurableSpace E] [BorelSpace E]

/-- For a compactly supported $C^1$ vector field `w`, the integral of `pointwiseDiv w` over all
of space vanishes. -/
theorem integral_pointwiseDiv_eq_zero_of_hasCompactSupport {w : E → E} (hw : ContDiff ℝ 1 w)
    (hc : HasCompactSupport w) : ∫ x : E, pointwiseDiv w x = 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hint : ∀ i, Integrable (fun x : E ↦ ⟪b i, fderiv ℝ w x (b i)⟫_ℝ) volume := fun i ↦ by
    have hcont : Continuous fun x : E ↦ ⟪b i, fderiv ℝ w x (b i)⟫_ℝ :=
      continuous_const.inner ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hsupp : HasCompactSupport fun x : E ↦ ⟪b i, fderiv ℝ w x (b i)⟫_ℝ :=
      (hc.fderiv ℝ).mono' fun x hx ↦
        by_contra fun hn ↦ hx (by simp [image_eq_zero_of_notMem_tsupport hn])
    exact hcont.integrable_of_hasCompactSupport hsupp
  simp_rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ b, ContinuousLinearMap.coe_coe]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcomm : ∀ x : E, ⟪b i, fderiv ℝ w x (b i)⟫_ℝ =
      fderiv ℝ (fun y : E ↦ ⟪b i, w y⟫_ℝ) x (b i) := fun x ↦ by
    have hd : HasFDerivAt (fun y : E ↦ ⟪b i, w y⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ w x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x ((hw.differentiable one_ne_zero x).hasFDerivAt)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  simp_rw [hcomm]
  exact integral_fderiv_apply_eq_zero_of_hasCompactSupport
    ((innerSL ℝ (b i)).contDiff.comp hw)
    (hc.mono' fun x hx ↦ by_contra fun hn ↦ hx (by simp [image_eq_zero_of_notMem_tsupport hn]))
    (b i)

/-- Whole-space divergence theorem: for a globally $C^1$ vector field `w` such that both `w` and
`pointwiseDiv w` are integrable over `E`, the integral of `pointwiseDiv w` vanishes. -/
theorem integral_pointwiseDiv_eq_zero_of_integrable {w : E → E} (hw : ContDiff ℝ 1 w)
    (hwi : Integrable w volume) (hdiv : Integrable (pointwiseDiv w) volume) :
    ∫ x : E, pointwiseDiv w x = 0 := by
  obtain ⟨C, hC⟩ := TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR : ∀ n, 0 < R n := fun n ↦ by dsimp [R]; positivity
  choose χ hχ_cd hχ_cs hχ1 _ hχ_fd _ hχ_Icc using fun n ↦ hC (R n) (hR n)
  let F : ℕ → E → ℝ := fun n x ↦ pointwiseDiv (fun y ↦ χ n y • w y) x
  have hF_eq : ∀ n x, F n x = ⟪∇ (χ n) x, w x⟫_ℝ + χ n x * pointwiseDiv w x := fun n x ↦
    pointwiseDiv_smul_eq (((hχ_cd n).of_le (by simp)).differentiable one_ne_zero x)
      (hw.differentiable one_ne_zero x)
  have hF_int_zero : ∀ n, ∫ x : E, F n x = 0 := fun n ↦ by
    refine integral_pointwiseDiv_eq_zero_of_hasCompactSupport
      (((hχ_cd n).of_le (by simp)).smul hw) ?_
    exact (hχ_cs n).mono' fun x hx ↦
      by_contra fun hn ↦ hx (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n ↦ by
    rw [funext (hF_eq n)]
    have hgrad_c : Continuous (∇ (χ n)) :=
      ((hχ_cd n).of_le (m := 1) (by simp)).continuous_gradient one_ne_zero
    exact (hgrad_c.inner hw.continuous).aestronglyMeasurable.add
      ((hχ_cd n).continuous.aestronglyMeasurable.mul hdiv.aestronglyMeasurable)
  let bound : E → ℝ := fun x ↦ max C 0 * ‖w x‖ + ‖pointwiseDiv w x‖
  have hbound_int : Integrable bound volume := (hwi.norm.const_mul (max C 0)).add hdiv.norm
  have hF_le : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := fun n ↦ ae_of_all _ fun x ↦ by
    rw [hF_eq n x]
    have hRn1 : 1 ≤ R n := by dsimp [R]; linarith
    have hgn : ‖∇ (χ n) x‖ ≤ max C 0 := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact (hχ_fd n x).trans ((div_le_div_of_nonneg_right (le_max_left C 0) (hR n).le).trans
        (div_le_self (le_max_right C 0) hRn1))
    have hχn : ‖χ n x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hχ_Icc n x).1]
      exact (hχ_Icc n x).2
    calc ‖⟪∇ (χ n) x, w x⟫_ℝ + χ n x * pointwiseDiv w x‖
        ≤ ‖⟪∇ (χ n) x, w x⟫_ℝ‖ + ‖χ n x * pointwiseDiv w x‖ := norm_add_le _ _
      _ ≤ ‖∇ (χ n) x‖ * ‖w x‖ + ‖χ n x‖ * ‖pointwiseDiv w x‖ := by
          gcongr
          · exact norm_inner_le_norm _ _
          · exact le_of_eq (norm_mul _ _)
      _ ≤ max C 0 * ‖w x‖ + 1 * ‖pointwiseDiv w x‖ := by gcongr
      _ = bound x := by dsimp [bound]; ring
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F n x) atTop (𝓝 (pointwiseDiv w x)) :=
    ae_of_all _ fun x ↦ by
      refine tendsto_const_nhds.congr' ?_
      have h_atTop : Tendsto R atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      filter_upwards [h_atTop.eventually_gt_atTop ‖x‖] with n hn
      have hev : (fun y ↦ χ n y • w y) =ᶠ[𝓝 x] w := by
        filter_upwards [hχ1 n x hn] with y hy
        simp [hy]
      dsimp only [F]
      rw [pointwiseDiv_apply, pointwiseDiv_apply, hev.fderiv_eq]
  have h_tendsto :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_le hF_lim
  simp_rw [hF_int_zero] at h_tendsto
  exact tendsto_nhds_unique h_tendsto tendsto_const_nhds

/-- The divergence of the Keller-Segel flux integrates to zero whenever `ρ` has compact support
and `ρ, c` are globally $C^2$. -/
theorem integral_pointwiseDiv_ksFlux_eq_zero (μ χ : ℝ) {ρ c : E → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hc : ContDiff ℝ 2 c) (hsupp : HasCompactSupport ρ) :
    ∫ x : E, pointwiseDiv (ksFlux μ χ ρ c) x = 0 :=
  integral_pointwiseDiv_eq_zero_of_hasCompactSupport (contDiff_ksFlux μ χ hρ hc)
    (hasCompactSupport_ksFlux μ χ hsupp)

/-- Whole-space vanishing of the integrated Keller-Segel flux divergence when `ρ, c` are globally
$C^2$ and both the flux and its divergence are integrable over `E`. -/
theorem integral_pointwiseDiv_ksFlux_eq_zero_of_integrable (μ χ : ℝ) {ρ c : E → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hc : ContDiff ℝ 2 c)
    (hflux : Integrable (ksFlux μ χ ρ c) volume)
    (hdiv : Integrable (pointwiseDiv (ksFlux μ χ ρ c)) volume) :
    ∫ x : E, pointwiseDiv (ksFlux μ χ ρ c) x = 0 :=
  integral_pointwiseDiv_eq_zero_of_integrable (contDiff_ksFlux μ χ hρ hc) hflux hdiv

/-- Conservation of total particle mass: $\frac{d}{dt}\int_E \rho(t, x)\, dx = 0$ for classical
whole-space Keller-Segel solutions with integrable density, integrable flux, and locally dominated
flux divergence. -/
theorem hasDerivAt_integral_density_eq_zero {I : Set ℝ} {μ χ ε k : ℝ} {ρ c : ℝ → E → ℝ}
    {t₀ : ℝ} {bound : E → ℝ} (δ : ℝ) (hδ : 0 < δ) (hsub : Metric.ball t₀ δ ⊆ I)
    (hKS : IsClassicalKellerSegelOn I Set.univ μ χ ε k ρ c)
    (hC2 : ∀ t ∈ Metric.ball t₀ δ, ContDiff ℝ 2 (ρ t) ∧ ContDiff ℝ 2 (c t))
    (hρ_int : Integrable (ρ t₀) volume)
    (hflux_int : Integrable (ksFlux μ χ (ρ t₀) (c t₀)) volume)
    (hbound_int : Integrable bound volume)
    (hbound : ∀ t ∈ Metric.ball t₀ δ, ∀ x : E,
      ‖pointwiseDiv (ksFlux μ χ (ρ t) (c t)) x‖ ≤ bound x) :
    HasDerivAt (fun t ↦ ∫ x : E, ρ t x) 0 t₀ := by
  have hmem : Metric.ball t₀ δ ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hδ
  have ht₀ : t₀ ∈ Metric.ball t₀ δ := Metric.mem_ball_self hδ
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (ρ t) volume :=
    Filter.Eventually.mono hmem fun t ht ↦ (hC2 t ht).1.continuous.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (pointwiseDiv (ksFlux μ χ (ρ t₀) (c t₀))) volume :=
    (continuous_pointwiseDiv_ksFlux μ χ (hC2 t₀ ht₀).1 (hC2 t₀ ht₀).2).aestronglyMeasurable
  have h_le : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball t₀ δ,
      ‖pointwiseDiv (ksFlux μ χ (ρ t) (c t)) x‖ ≤ bound x :=
    ae_of_all _ fun x t ht ↦ hbound t ht x
  have h_diff : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball t₀ δ,
      HasDerivAt (fun s ↦ ρ s x) (pointwiseDiv (ksFlux μ χ (ρ t) (c t)) x) t :=
    ae_of_all _ fun x t ht ↦ (hKS t (hsub ht) x (mem_univ x)).2.2.1
  have hdiv_int : Integrable (pointwiseDiv (ksFlux μ χ (ρ t₀) (c t₀))) volume :=
    hbound_int.mono' hF'_meas (ae_of_all _ fun x ↦ hbound t₀ ht₀ x)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hmem hF_meas hρ_int hF'_meas
    h_le hbound_int h_diff).2
  rwa [integral_pointwiseDiv_ksFlux_eq_zero_of_integrable μ χ (hC2 t₀ ht₀).1 (hC2 t₀ ht₀).2
    hflux_int hdiv_int] at hres

private lemma eq_of_hasDerivAt_zero_on_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt f 0 t) : f b = f a := by
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hderiv t (uIcc_of_le hab ▸ ht)) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hI
  linarith

/-- End-to-end whole-space mass conservation $\int_E \rho(b, x)\, dx = \int_E \rho(a, x)\, dx$
for classical Keller-Segel solutions on `[a, b]` satisfying local $C^2$ regularity, integrable
density and flux, and locally dominated flux divergence. -/
theorem integral_density_eq_const {I : Set ℝ} {μ χ ε k : ℝ} {ρ c : ℝ → E → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hKS : IsClassicalKellerSegelOn I Set.univ μ χ ε k ρ c)
    (hloc : ∀ t ∈ Icc a b, ∃ (δ : ℝ) (bound : E → ℝ), 0 < δ ∧ Metric.ball t δ ⊆ I ∧
      (∀ s ∈ Metric.ball t δ, ContDiff ℝ 2 (ρ s) ∧ ContDiff ℝ 2 (c s)) ∧
      Integrable (ρ t) volume ∧ Integrable (ksFlux μ χ (ρ t) (c t)) volume ∧
      Integrable bound volume ∧
      ∀ s ∈ Metric.ball t δ, ∀ x : E,
        ‖pointwiseDiv (ksFlux μ χ (ρ s) (c s)) x‖ ≤ bound x) :
    ∫ x : E, ρ b x = ∫ x : E, ρ a x := by
  refine eq_of_hasDerivAt_zero_on_Icc (f := fun s ↦ ∫ x : E, ρ s x) hab fun t ht ↦ ?_
  obtain ⟨δ, bound, hδ, hsub, hC2, hρ_int, hflux_int, hbound_int, hbound⟩ := hloc t ht
  exact hasDerivAt_integral_density_eq_zero δ hδ hsub hKS hC2 hρ_int hflux_int hbound_int hbound

end MassConservation

/-! ### Explicit Classical Keller-Segel Witnesses (Non-Vacuity) -/

section Witnesses

/-- Positive Gaussian density profile $\rho(t, x) = M_0 G_{t / \varepsilon}(x)$ for the coupled
parabolic heat-decay witness. -/
def coupledHeatDensity (ε M₀ : ℝ) (t : ℝ) (x : E) : ℝ :=
  M₀ * heatKernel (t / ε) x

omit [FiniteDimensional ℝ E] in
/-- Unapplied defining formula for `coupledHeatDensity`. -/
theorem coupledHeatDensity_def (ε M₀ : ℝ) :
    coupledHeatDensity (E := E) ε M₀ = fun t x ↦ M₀ * heatKernel (t / ε) x :=
  funext fun _ ↦ funext fun _ ↦ by rw [coupledHeatDensity]

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation formula for `coupledHeatDensity`. -/
@[simp, grind =]
theorem coupledHeatDensity_apply (ε M₀ : ℝ) (t : ℝ) (x : E) :
    coupledHeatDensity ε M₀ t x = M₀ * heatKernel (t / ε) x := by
  rw [coupledHeatDensity]

/-- Coupled Gaussian chemical concentration profile
$c(t, x) = \left(\frac{M_0}{k^2} + \left(\alpha_0 - \frac{M_0}{k^2}\right)
e^{-(k^2 / \varepsilon) t}\right) G_{t / \varepsilon}(x)$. -/
def coupledHeatConc (ε k M₀ α₀ : ℝ) (t : ℝ) (x : E) : ℝ :=
  (M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t)) * heatKernel (t / ε) x

omit [FiniteDimensional ℝ E] in
/-- Unapplied defining formula for `coupledHeatConc`. -/
theorem coupledHeatConc_def (ε k M₀ α₀ : ℝ) :
    coupledHeatConc (E := E) ε k M₀ α₀ = fun t x ↦
      (M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t)) * heatKernel (t / ε) x :=
  funext fun _ ↦ funext fun _ ↦ by rw [coupledHeatConc]

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation formula for `coupledHeatConc`. -/
@[simp, grind =]
theorem coupledHeatConc_apply (ε k M₀ α₀ : ℝ) (t : ℝ) (x : E) :
    coupledHeatConc ε k M₀ α₀ t x =
      (M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t)) * heatKernel (t / ε) x := by
  rw [coupledHeatConc]

private lemma gradient_heatKernel_origin {τ : ℝ} (hτ : 0 < τ) (x : E) :
    ∇ (heatKernel τ : E → ℝ) x = -(2 * τ)⁻¹ • (heatKernel τ x • x) := by
  set c₀ : ℝ := (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let φ : ℝ → ℝ := fun r ↦ c₀ * Real.exp (-r / (4 * τ))
  have hcomp : (heatKernel τ : E → ℝ) = φ ∘ fun z : E ↦ ‖z - 0‖ ^ 2 :=
    funext fun z ↦ by dsimp only [φ, c₀, Function.comp_def]; rw [sub_zero, heatKernel_apply]
  have hdφ : HasDerivAt φ (-(4 * τ)⁻¹ * heatKernel τ x) (‖x - 0‖ ^ 2) := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -r / (4 * τ)) (-(4 * τ)⁻¹) (‖x - 0‖ ^ 2) := by
      simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id (‖x - 0‖ ^ 2)).neg.div_const (4 * τ)
    refine (hlin.exp.const_mul c₀).congr_deriv ?_
    rw [sub_zero, heatKernel_apply]; dsimp only [c₀]; ring
  have hgrad := HasDerivAt.comp_hasGradientAt (g := fun z : E ↦ ‖z - 0‖ ^ 2) hdφ
    (TauCeti.hasGradientAt_norm_sq_sub 0 x)
  conv_lhs => rw [hcomp]
  rw [hgrad.gradient, sub_zero, smul_smul, neg_smul, smul_smul, ← neg_smul]
  congr 1
  field_simp [hτ.ne']
  ring

private lemma integrable_gradient_heatKernel [MeasurableSpace E] [BorelSpace E] {τ : ℝ}
    (hτ : 0 < τ) : Integrable (∇ (heatKernel τ : E → ℝ)) volume := by
  have hmeas : AEStronglyMeasurable (∇ (heatKernel τ : E → ℝ)) volume :=
    ((contDiff_heatKernel τ (k := 1)).continuous_gradient one_ne_zero).aestronglyMeasurable
  refine ((TauCeti.integrable_norm_rpow_mul_heatKernel hτ zero_le_one).const_mul
    (2 * τ)⁻¹).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [gradient_heatKernel_origin hτ x, neg_smul, norm_neg, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (heatKernel_pos hτ x).le,
    Real.rpow_one]
  exact le_of_eq (by ring)

private lemma exists_integrable_bounds_heatKernel_Icc [MeasurableSpace E] [BorelSpace E]
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (h₁₂ : τ₁ ≤ τ₂) :
    ∃ bound_K bound_Δ : E → ℝ,
      Integrable bound_K volume ∧ Integrable bound_Δ volume ∧
      ∀ τ ∈ Icc τ₁ τ₂, ∀ x : E,
        heatKernel τ x ≤ bound_K x ∧ ‖Δ (heatKernel τ : E → ℝ) x‖ ≤ bound_Δ x := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ h₁₂
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set K₀ : ℝ := (τ₂ / τ₁) ^ (d / 2)
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  let bound_K : E → ℝ := fun x ↦ K₀ * heatKernel τ₂ x
  let bound_Δ : E → ℝ := fun x ↦
    (K₀ / (4 * τ₁ ^ 2)) * (‖x‖ ^ (2 : ℝ) * heatKernel τ₂ x) +
      (K₀ * d / (2 * τ₁)) * heatKernel τ₂ x
  have hbK_int : Integrable bound_K volume := (TauCeti.integrable_heatKernel hτ₂).const_mul K₀
  have hbΔ_int : Integrable bound_Δ volume :=
    ((TauCeti.integrable_norm_rpow_mul_heatKernel hτ₂ zero_le_two).const_mul
      (K₀ / (4 * τ₁ ^ 2))).add ((TauCeti.integrable_heatKernel hτ₂).const_mul (K₀ * d / (2 * τ₁)))
  refine ⟨bound_K, bound_Δ, hbK_int, hbΔ_int, fun τ hτ x ↦ ?_⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτ₁ hτ.1
  have hK_le : heatKernel τ x ≤ bound_K x := by
    have h1 := TauCeti.heatKernel_le_mul_heatKernel hτ_pos hτ.2 x
    have h2 : (τ₂ / τ) ^ (d / 2) ≤ K₀ :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hτ₂.le hτ₁ hτ.1) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (heatKernel_pos hτ₂ x).le)
  refine ⟨hK_le, ?_⟩
  rw [TauCeti.laplacian_heatKernel τ x, norm_mul, Real.norm_of_nonneg (heatKernel_pos hτ_pos x).le]
  have hsub_le : ‖‖x‖ ^ 2 / (4 * τ ^ 2) - d / (2 * τ)‖ ≤ ‖x‖ ^ 2 / (4 * τ₁ ^ 2) + d / (2 * τ₁) := by
    have hd_nn : 0 ≤ d := by dsimp [d]; positivity
    calc ‖‖x‖ ^ 2 / (4 * τ ^ 2) - d / (2 * τ)‖
        ≤ ‖‖x‖ ^ 2 / (4 * τ ^ 2)‖ + ‖d / (2 * τ)‖ := norm_sub_le _ _
      _ = ‖x‖ ^ 2 / (4 * τ ^ 2) + d / (2 * τ) := by
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖x‖ ^ 2 / (4 * τ₁ ^ 2) + d / (2 * τ₁) := by
          gcongr
          · exact hτ.1
          · exact hτ.1
  calc ‖‖x‖ ^ 2 / (4 * τ ^ 2) - d / (2 * τ)‖ * heatKernel τ x
      ≤ (‖x‖ ^ 2 / (4 * τ₁ ^ 2) + d / (2 * τ₁)) * bound_K x :=
        mul_le_mul hsub_le hK_le (heatKernel_pos hτ_pos x).le (by positivity)
    _ = bound_Δ x := by
        change (‖x‖ ^ 2 / (4 * τ₁ ^ 2) + d / (2 * τ₁)) * (K₀ * heatKernel τ₂ x) =
          (K₀ / (4 * τ₁ ^ 2)) * (‖x‖ ^ (2 : ℝ) * heatKernel τ₂ x) +
            (K₀ * d / (2 * τ₁)) * heatKernel τ₂ x
        rw [Real.rpow_two]
        ring

/-- Local $C^2$ regularity, whole-space integrability, and uniform integrable domination of both
the Keller-Segel flux divergence and concentration PDE right-hand side for the coupled Gaussian
heat-decay profiles on any compact time interval `[a, b] ⊆ (0, ∞)`. -/
theorem coupledHeat_local_bounds [MeasurableSpace E] [BorelSpace E] {ε k M₀ α₀ a b : ℝ}
    (hε : 0 < ε) (hM₀ : 0 < M₀) (ha : 0 < a) (hab : a ≤ b) :
    ∀ t ∈ Icc a b, ∃ (δ : ℝ) (bound_ρ bound_c : E → ℝ),
      0 < δ ∧ Metric.ball t δ ⊆ Ioi (0 : ℝ) ∧
      (∀ s ∈ Metric.ball t δ, ContDiff ℝ 2 (coupledHeatDensity (E := E) ε M₀ s) ∧
        ContDiff ℝ 2 (coupledHeatConc (E := E) ε k M₀ α₀ s)) ∧
      Integrable (coupledHeatDensity (E := E) ε M₀ t) volume ∧
      Integrable (ksFlux ε⁻¹ 0 (coupledHeatDensity (E := E) ε M₀ t)
        (coupledHeatConc (E := E) ε k M₀ α₀ t)) volume ∧
      Integrable (coupledHeatConc (E := E) ε k M₀ α₀ t) volume ∧
      Integrable (∇ (coupledHeatConc (E := E) ε k M₀ α₀ t)) volume ∧
      Integrable (Δ (coupledHeatConc (E := E) ε k M₀ α₀ t)) volume ∧
      Integrable bound_ρ volume ∧ Integrable bound_c volume ∧
      (∀ s ∈ Metric.ball t δ, ∀ x : E,
        ‖pointwiseDiv (ksFlux ε⁻¹ 0 (coupledHeatDensity (E := E) ε M₀ s)
          (coupledHeatConc (E := E) ε k M₀ α₀ s)) x‖ ≤ bound_ρ x) ∧
      (∀ s ∈ Metric.ball t δ, ∀ x : E,
        ‖Δ (coupledHeatConc (E := E) ε k M₀ α₀ s) x - k ^ 2 * coupledHeatConc ε k M₀ α₀ s x +
          coupledHeatDensity ε M₀ s x‖ ≤ bound_c x) := by
  have hρ_smul : ∀ s, coupledHeatDensity (E := E) ε M₀ s =
      M₀ • (heatKernel (s / ε) : E → ℝ) :=
    fun s ↦ funext fun x ↦ coupledHeatDensity_apply ε M₀ s x
  have hc_smul : ∀ s, coupledHeatConc (E := E) ε k M₀ α₀ s =
      (M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * s)) •
        (heatKernel (s / ε) : E → ℝ) :=
    fun s ↦ funext fun x ↦ coupledHeatConc_apply ε k M₀ α₀ s x
  intro t ht
  have hδ : 0 < a / 2 := half_pos ha
  set τ₁ : ℝ := (a / 2) / ε
  set τ₂ : ℝ := (b + a / 2) / ε
  have hτ₁ : 0 < τ₁ := div_pos hδ hε
  have h₁₂ : τ₁ ≤ τ₂ := div_le_div_of_nonneg_right (by linarith) hε.le
  obtain ⟨bound_K, bound_Δ, hbK_int, hbΔ_int, hbKΔ⟩ :=
    exists_integrable_bounds_heatKernel_Icc (E := E) hτ₁ h₁₂
  set C_A : ℝ := |M₀ / k ^ 2| + |α₀ - M₀ / k ^ 2|
  have hCA_nn : 0 ≤ C_A := by dsimp [C_A]; positivity
  have hA_le : ∀ s : ℝ, 0 ≤ s →
      |M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * s)| ≤ C_A := fun s hs ↦ by
    have hexp : Real.exp (-(k ^ 2 / ε) * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg (sq_nonneg k) hε.le)) hs)
    calc |M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * s)|
        ≤ |M₀ / k ^ 2| + |(α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * s)| := abs_add_le _ _
      _ = |M₀ / k ^ 2| + |α₀ - M₀ / k ^ 2| * Real.exp (-(k ^ 2 / ε) * s) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |M₀ / k ^ 2| + |α₀ - M₀ / k ^ 2| * 1 := by gcongr
      _ = C_A := by dsimp [C_A]; ring
  let bound_ρ : E → ℝ := fun x ↦ (ε⁻¹ * M₀) * bound_Δ x
  let bound_c : E → ℝ := fun x ↦ C_A * bound_Δ x + (k ^ 2 * C_A + M₀) * bound_K x
  have hsub : Metric.ball t (a / 2) ⊆ Ioi (0 : ℝ) := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact mem_Ioi.mpr (by linarith [ht.1])
  have hτ_mem : ∀ s ∈ Metric.ball t (a / 2), s / ε ∈ Icc τ₁ τ₂ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨div_le_div_of_nonneg_right (by linarith [ht.1]) hε.le,
      div_le_div_of_nonneg_right (by linarith [ht.2]) hε.le⟩
  have ht_pos : 0 < t / ε := div_pos (lt_of_lt_of_le ha ht.1) hε
  set At : ℝ := M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t)
  have hflux_eq : ksFlux ε⁻¹ 0 (coupledHeatDensity (E := E) ε M₀ t)
      (coupledHeatConc (E := E) ε k M₀ α₀ t) =
      fun x ↦ (ε⁻¹ * M₀) • ∇ (heatKernel (t / ε) : E → ℝ) x := funext fun x ↦ by
    rw [ksFlux_def, zero_smul, sub_zero, hρ_smul t, TauCeti.gradient_const_smul,
      starRingEnd_apply, star_trivial, smul_smul]
  have hgrad_c_eq : ∇ (coupledHeatConc (E := E) ε k M₀ α₀ t) =
      fun x ↦ At • ∇ (heatKernel (t / ε) : E → ℝ) x := funext fun x ↦ by
    rw [hc_smul t, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
  have hΔ_c_eq : Δ (coupledHeatConc (E := E) ε k M₀ α₀ t) =
      fun x ↦ At * Δ (heatKernel (t / ε) : E → ℝ) x := funext fun x ↦ by
    rw [hc_smul t]
    exact laplacian_smul At (contDiff_heatKernel (t / ε) (k := 2)).contDiffAt
  have hΔ_K_int : Integrable (Δ (heatKernel (t / ε) : E → ℝ)) volume :=
    hbΔ_int.mono' (contDiff_heatKernel (t / ε) (k := 2)).continuous_laplacian.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (hbKΔ (t / ε) (hτ_mem t (Metric.mem_ball_self hδ)) x).2)
  refine ⟨a / 2, bound_ρ, bound_c, hδ, hsub, ?_, ?_, ?_, ?_, ?_, ?_,
    hbΔ_int.const_mul (ε⁻¹ * M₀),
    (hbΔ_int.const_mul C_A).add (hbK_int.const_mul (k ^ 2 * C_A + M₀)), ?_, ?_⟩
  · intro s _
    rw [hρ_smul s, hc_smul s]
    exact ⟨(contDiff_heatKernel (s / ε)).const_smul M₀,
      (contDiff_heatKernel (s / ε)).const_smul
        (M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * s))⟩
  · rw [hρ_smul t]
    exact (TauCeti.integrable_heatKernel ht_pos).const_mul M₀
  · rw [hflux_eq]
    exact (integrable_gradient_heatKernel ht_pos).smul (ε⁻¹ * M₀)
  · rw [hc_smul t]
    exact (TauCeti.integrable_heatKernel ht_pos).const_mul At
  · rw [hgrad_c_eq]
    exact (integrable_gradient_heatKernel ht_pos).smul At
  · rw [hΔ_c_eq]
    exact hΔ_K_int.const_mul At
  · intro s hs x
    have hρ_cd : ContDiffAt ℝ 2 (coupledHeatDensity (E := E) ε M₀ s) x := by
      rw [hρ_smul s]
      exact ((contDiff_heatKernel (s / ε) (k := 2)).const_smul M₀).contDiffAt
    have hc_cd : ContDiffAt ℝ 2 (coupledHeatConc (E := E) ε k M₀ α₀ s) x := by
      rw [hc_smul s]
      exact ((contDiff_heatKernel (s / ε) (k := 2)).const_smul
        (M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * s))).contDiffAt
    rw [pointwiseDiv_ksFlux_eq hρ_cd hc_cd, zero_mul, sub_zero]
    have hΔρ : Δ (coupledHeatDensity (E := E) ε M₀ s) x =
        M₀ * Δ (heatKernel (s / ε) : E → ℝ) x := by
      rw [hρ_smul s]
      exact laplacian_smul M₀ (contDiff_heatKernel (s / ε) (k := 2)).contDiffAt
    rw [hΔρ, ← mul_assoc, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hbKΔ (s / ε) (hτ_mem s hs) x).2 (by positivity)
  · intro s hs x
    have hs_pos : 0 < s := hsub hs
    set As : ℝ := M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * s)
    have hΔc : Δ (coupledHeatConc (E := E) ε k M₀ α₀ s) x =
        As * Δ (heatKernel (s / ε) : E → ℝ) x := by
      rw [hc_smul s]
      exact laplacian_smul As (contDiff_heatKernel (s / ε) (k := 2)).contDiffAt
    rw [hΔc, coupledHeatConc_apply, coupledHeatDensity_apply]
    have hAs : ‖As‖ ≤ C_A := by rw [Real.norm_eq_abs]; exact hA_le s hs_pos.le
    have hKs_nn : 0 ≤ heatKernel (s / ε) x := (heatKernel_pos (div_pos hs_pos hε) x).le
    obtain ⟨hbK, hbΔ⟩ := hbKΔ (s / ε) (hτ_mem s hs) x
    calc ‖As * Δ (heatKernel (s / ε) : E → ℝ) x - k ^ 2 * (As * heatKernel (s / ε) x) +
            M₀ * heatKernel (s / ε) x‖
        = ‖As * Δ (heatKernel (s / ε) : E → ℝ) x +
            (-k ^ 2 * As + M₀) * heatKernel (s / ε) x‖ := by ring_nf
      _ ≤ ‖As * Δ (heatKernel (s / ε) : E → ℝ) x‖ +
            ‖(-k ^ 2 * As + M₀) * heatKernel (s / ε) x‖ := norm_add_le _ _
      _ = ‖As‖ * ‖Δ (heatKernel (s / ε) : E → ℝ) x‖ +
            ‖-k ^ 2 * As + M₀‖ * heatKernel (s / ε) x := by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hKs_nn]
      _ ≤ C_A * bound_Δ x + (k ^ 2 * C_A + M₀) * bound_K x := by
          have hcoef : ‖-k ^ 2 * As + M₀‖ ≤ k ^ 2 * C_A + M₀ := by
            calc ‖-k ^ 2 * As + M₀‖ ≤ ‖-k ^ 2 * As‖ + ‖M₀‖ := norm_add_le _ _
              _ = k ^ 2 * ‖As‖ + M₀ := by
                  rw [norm_mul, norm_neg, Real.norm_of_nonneg (sq_nonneg k),
                    Real.norm_of_nonneg hM₀.le]
              _ ≤ k ^ 2 * C_A + M₀ := by gcongr
          gcongr

/-- Strictly positive, spatially non-constant whole-space classical Keller-Segel witness with
positive conserved mass $M_0 > 0$ on $(0, \infty) \times E$:
$\rho(t, x) = M_0 G_{t / \varepsilon}(x)$ and
$c(t, x) = \left(\frac{M_0}{k^2} + \left(\alpha_0 - \frac{M_0}{k^2}\right)
e^{-(k^2 / \varepsilon) t}\right) G_{t / \varepsilon}(x)$ solve the parabolic-parabolic system for
$\mu = \varepsilon^{-1}, \chi = 0, \varepsilon > 0, k \neq 0$, satisfy all whole-space hypotheses
of `hasDerivAt_integral_density_eq_zero` and `integral_density_eq_const` on every compact
`[a, b] ⊆ (0, ∞)`, and conserve total mass $\int_E \rho(t, x)\, dx = M_0$. -/
theorem isClassicalKellerSegelOn_coupled_heat_positive [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {ε k M₀ : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (hM₀ : 0 < M₀) (α₀ : ℝ) :
    IsClassicalKellerSegelOn (Ioi (0 : ℝ)) Set.univ ε⁻¹ 0 ε k
      (coupledHeatDensity (E := E) ε M₀) (coupledHeatConc (E := E) ε k M₀ α₀) ∧
    (∀ t > 0, (∀ x : E, 0 < coupledHeatDensity ε M₀ t x) ∧
      (∃ x y : E, coupledHeatDensity ε M₀ t x ≠ coupledHeatDensity ε M₀ t y) ∧
      ∫ x : E, coupledHeatDensity ε M₀ t x = M₀) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b →
      (∀ t ∈ Icc a b, ∃ (δ : ℝ) (bound : E → ℝ), 0 < δ ∧ Metric.ball t δ ⊆ Ioi (0 : ℝ) ∧
        (∀ s ∈ Metric.ball t δ, ContDiff ℝ 2 (coupledHeatDensity (E := E) ε M₀ s) ∧
          ContDiff ℝ 2 (coupledHeatConc (E := E) ε k M₀ α₀ s)) ∧
        Integrable (coupledHeatDensity (E := E) ε M₀ t) volume ∧
        Integrable (ksFlux ε⁻¹ 0 (coupledHeatDensity (E := E) ε M₀ t)
          (coupledHeatConc (E := E) ε k M₀ α₀ t)) volume ∧
        Integrable bound volume ∧
        ∀ s ∈ Metric.ball t δ, ∀ x : E,
          ‖pointwiseDiv (ksFlux ε⁻¹ 0 (coupledHeatDensity ε M₀ s)
            (coupledHeatConc ε k M₀ α₀ s)) x‖ ≤ bound x) ∧
      (∀ t ∈ Icc a b, HasDerivAt (fun s ↦ ∫ x : E, coupledHeatDensity (E := E) ε M₀ s x) 0 t) ∧
      ∫ x : E, coupledHeatDensity (E := E) ε M₀ b x =
        ∫ x : E, coupledHeatDensity (E := E) ε M₀ a x) := by
  have hρ_smul : ∀ s, coupledHeatDensity (E := E) ε M₀ s =
      M₀ • (heatKernel (s / ε) : E → ℝ) :=
    fun s ↦ funext fun x ↦ coupledHeatDensity_apply ε M₀ s x
  have hc_smul : ∀ s, coupledHeatConc (E := E) ε k M₀ α₀ s =
      (M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * s)) •
        (heatKernel (s / ε) : E → ℝ) :=
    fun s ↦ funext fun x ↦ coupledHeatConc_apply ε k M₀ α₀ s x
  have hKS : IsClassicalKellerSegelOn (Ioi (0 : ℝ)) Set.univ ε⁻¹ 0 ε k
      (coupledHeatDensity (E := E) ε M₀) (coupledHeatConc (E := E) ε k M₀ α₀) := by
    intro t ht x _
    have ht_pos : 0 < t := ht
    have hτ_pos : 0 < t / ε := div_pos ht_pos hε
    have hK_cd : ContDiff ℝ 2 (heatKernel (t / ε) : E → ℝ) := contDiff_heatKernel (t / ε)
    have hρ_cd : ContDiff ℝ 2 (coupledHeatDensity (E := E) ε M₀ t) := by
      rw [hρ_smul t]; exact hK_cd.const_smul M₀
    have hc_cd : ContDiff ℝ 2 (coupledHeatConc (E := E) ε k M₀ α₀ t) := by
      rw [hc_smul t]
      exact hK_cd.const_smul (M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t))
    have hd_K : HasDerivAt (fun s ↦ heatKernel (s / ε) x)
        (ε⁻¹ * Δ (heatKernel (t / ε) : E → ℝ) x) t := by
      have hk_d := (hasDerivAt_heatKernel hτ_pos x).comp t ((hasDerivAt_id t).div_const ε)
      simpa [Function.comp_def, mul_comm] using hk_d
    refine ⟨hρ_cd.contDiffAt, hc_cd.contDiffAt, ?_, ?_⟩
    · simp_rw [coupledHeatDensity_apply]
      rw [pointwiseDiv_ksFlux_eq hρ_cd.contDiffAt hc_cd.contDiffAt, zero_mul, sub_zero]
      have hΔρ : Δ (coupledHeatDensity (E := E) ε M₀ t) x =
          M₀ * Δ (heatKernel (t / ε) : E → ℝ) x := by
        rw [hρ_smul t]; exact laplacian_smul M₀ hK_cd.contDiffAt
      rw [hΔρ]
      exact (hd_K.const_mul M₀).congr_deriv (by ring)
    · simp_rw [coupledHeatConc_apply]
      have hd_exp : HasDerivAt (fun s ↦ Real.exp (-(k ^ 2 / ε) * s))
          (-(k ^ 2 / ε) * Real.exp (-(k ^ 2 / ε) * t)) t :=
        ((hasDerivAt_id t).const_mul (-(k ^ 2 / ε))).exp.congr_deriv
          (by simp only [id_eq]; ring)
      have hd_A : HasDerivAt
          (fun s ↦ M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * s))
          ((α₀ - M₀ / k ^ 2) * (-(k ^ 2 / ε) * Real.exp (-(k ^ 2 / ε) * t))) t :=
        (hd_exp.const_mul (α₀ - M₀ / k ^ 2)).const_add (M₀ / k ^ 2)
      refine ⟨_, hd_A.mul hd_K, ?_⟩
      have hΔc : Δ (coupledHeatConc (E := E) ε k M₀ α₀ t) x =
          (M₀ / k ^ 2 + (α₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t)) *
            Δ (heatKernel (t / ε) : E → ℝ) x := by
        rw [hc_smul t]; exact laplacian_smul _ hK_cd.contDiffAt
      rw [hΔc, coupledHeatDensity_apply]
      have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
      field_simp [hε.ne', hk2]
      ring
  refine ⟨hKS, fun t ht ↦ ?_, fun a b ha hab ↦ ?_⟩
  · have hτ : 0 < t / ε := div_pos ht hε
    refine ⟨fun x ↦ by rw [coupledHeatDensity_apply]; exact mul_pos hM₀ (heatKernel_pos hτ x),
      ?_, ?_⟩
    · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
      refine ⟨x₀, 0, ?_⟩
      rw [coupledHeatDensity_apply, coupledHeatDensity_apply, heatKernel_apply, heatKernel_apply]
      intro heq
      have hpos_pre : 0 < (4 * Real.pi * (t / ε)) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
        positivity
      have hexp_eq : Real.exp (-‖x₀‖ ^ 2 / (4 * (t / ε))) =
          Real.exp (-‖(0 : E)‖ ^ 2 / (4 * (t / ε))) :=
        mul_left_cancel₀ hpos_pre.ne' (mul_left_cancel₀ hM₀.ne' (by linarith))
      have harg := Real.exp_injective hexp_eq
      rw [norm_zero, zero_pow two_ne_zero, neg_zero, zero_div] at harg
      have hnx : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
      have hneg : -‖x₀‖ ^ 2 / (4 * (t / ε)) < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hnx) (by positivity)
      linarith
    · simp_rw [coupledHeatDensity_apply]
      rw [integral_const_mul, TauCeti.integral_heatKernel hτ, mul_one]
  · have hloc_full := coupledHeat_local_bounds (E := E) (k := k) (α₀ := α₀) hε hM₀ ha hab
    have hloc_ρ : ∀ t ∈ Icc a b, ∃ (δ : ℝ) (bound : E → ℝ), 0 < δ ∧
        Metric.ball t δ ⊆ Ioi (0 : ℝ) ∧
        (∀ s ∈ Metric.ball t δ, ContDiff ℝ 2 (coupledHeatDensity (E := E) ε M₀ s) ∧
          ContDiff ℝ 2 (coupledHeatConc (E := E) ε k M₀ α₀ s)) ∧
        Integrable (coupledHeatDensity (E := E) ε M₀ t) volume ∧
        Integrable (ksFlux ε⁻¹ 0 (coupledHeatDensity (E := E) ε M₀ t)
          (coupledHeatConc (E := E) ε k M₀ α₀ t)) volume ∧
        Integrable bound volume ∧
        ∀ s ∈ Metric.ball t δ, ∀ x : E,
          ‖pointwiseDiv (ksFlux ε⁻¹ 0 (coupledHeatDensity ε M₀ s)
            (coupledHeatConc ε k M₀ α₀ s)) x‖ ≤ bound x := fun t ht ↦ by
      obtain ⟨δ, bound_ρ, _, hδ, hsub, hC2, hρ_int, hflux_int, _, _, _, hbρ_int, _, hbρ, _⟩ :=
        hloc_full t ht
      exact ⟨δ, bound_ρ, hδ, hsub, hC2, hρ_int, hflux_int, hbρ_int, hbρ⟩
    refine ⟨hloc_ρ, fun t ht ↦ ?_, integral_density_eq_const hab hKS hloc_ρ⟩
    obtain ⟨δ, bound, hδ, hsub, hC2, hρ_int, hflux_int, hb_int, hb⟩ := hloc_ρ t ht
    exact hasDerivAt_integral_density_eq_zero δ hδ hsub hKS hC2 hρ_int hflux_int hb_int hb


/-- Stationary/time-dependent spatially constant Keller-Segel witness on any finite-dimensional
real inner product space for arbitrary nonzero parameters ($\mu, \chi, \varepsilon, k$). -/
theorem isClassicalKellerSegelOn_const_balance (μ χ ε k M₀ c₀ : ℝ) (hk : k ≠ 0) (hε : ε ≠ 0) :
    IsClassicalKellerSegelOn Set.univ (Set.univ : Set E) μ χ ε k
      (fun _ _ ↦ M₀)
      (fun t _ ↦ M₀ / k ^ 2 + (c₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t)) := by
  intro t _ x _
  refine ⟨contDiffAt_const, contDiffAt_const, ?_, ?_⟩
  · have hflux : ksFlux μ χ (fun _ : E ↦ M₀)
        (fun _ : E ↦ M₀ / k ^ 2 + (c₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t)) =
        fun _ ↦ 0 := funext fun y ↦ by simp [ksFlux_def, gradient]
    rw [hflux, show (fun _ : E ↦ (0 : E)) = 0 from rfl, pointwiseDiv_zero]
    exact hasDerivAt_const t M₀
  · set c' := -(k ^ 2 / ε) * ((c₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t))
    refine ⟨c', ?_, ?_⟩
    · have hexp : HasDerivAt (fun s ↦ Real.exp (-(k ^ 2 / ε) * s))
          (-(k ^ 2 / ε) * Real.exp (-(k ^ 2 / ε) * t)) t :=
        ((hasDerivAt_id t).const_mul (-(k ^ 2 / ε))).exp.congr_deriv
          (by simp only [id_eq]; ring)
      exact ((hexp.const_mul (c₀ - M₀ / k ^ 2)).const_add (M₀ / k ^ 2)).congr_deriv (by
        dsimp only [c']; ring)
    · have hΔ : Δ (fun _ : E ↦ M₀ / k ^ 2 + (c₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t)) x =
          0 := by simp [laplacian_const]
      rw [hΔ]
      dsimp only [c']
      field_simp [hk, hε]
      ring

/-- Spatially non-constant 3D time-dependent heat-decay solution witness under parameters
`μ = 1, χ = 1, ε = 10⁻⁴, k = 10⁻¹` on `(0, ∞) × ℝ³`. -/
theorem isClassicalKellerSegelOn_example1_heat_decay :
    IsClassicalKellerSegelOn (Ioi (0 : ℝ)) Set.univ (1 : ℝ) 1 (1e-4 : ℝ) (1e-1 : ℝ)
      (fun _ _ ↦ 0)
      (fun t (x : EuclideanSpace ℝ (Fin 3)) ↦ Real.exp (-((1e-1 : ℝ) ^ 2 / 1e-4) * t) *
        heatKernel (t / 1e-4 : ℝ) x) := by
  intro t ht x _
  set ε : ℝ := 1e-4
  set k : ℝ := 1e-1
  have hε : 0 < ε := by norm_num [ε]
  have ht_pos : 0 < t := ht
  have hK_cd : ContDiff ℝ 2 (heatKernel (t / ε) : EuclideanSpace ℝ (Fin 3) → ℝ) :=
    contDiff_heatKernel (t / ε)
  have hc_cd : ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-(k ^ 2 / ε) * t) * heatKernel (t / ε) y :=
    contDiff_const.mul hK_cd
  refine ⟨contDiffAt_const, hc_cd.contDiffAt, ?_, ?_⟩
  · have hflux : ksFlux (1 : ℝ) 1 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ 0)
        (fun y ↦ Real.exp (-(k ^ 2 / ε) * t) * heatKernel (t / ε) y) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [ksFlux_def, gradient]
    rw [hflux, show (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3))) = 0
        from rfl, pointwiseDiv_zero]
    exact hasDerivAt_const t 0
  · have hd_exp : HasDerivAt (fun s ↦ Real.exp (-(k ^ 2 / ε) * s))
        (-(k ^ 2 / ε) * Real.exp (-(k ^ 2 / ε) * t)) t :=
      ((hasDerivAt_id t).const_mul (-(k ^ 2 / ε))).exp.congr_deriv
        (by simp only [id_eq]; ring)
    have hd_K : HasDerivAt (fun s ↦ heatKernel (s / ε) x)
        (ε⁻¹ * Δ (heatKernel (t / ε) : EuclideanSpace ℝ (Fin 3) → ℝ) x) t := by
      have hk_d := (hasDerivAt_heatKernel (div_pos ht_pos hε) x).comp t
        ((hasDerivAt_id t).div_const ε)
      simpa [Function.comp_def, mul_comm] using hk_d
    refine ⟨_, hd_exp.mul hd_K, ?_⟩
    have hΔ : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (-(k ^ 2 / ε) * t) * heatKernel (t / ε) y) x =
        Real.exp (-(k ^ 2 / ε) * t) * Δ (heatKernel (t / ε) : EuclideanSpace ℝ (Fin 3) → ℝ) x :=
      laplacian_smul (Real.exp (-(k ^ 2 / ε) * t)) hK_cd.contDiffAt
    rw [hΔ]
    field_simp [hε.ne']
    ring

/-- Explicit 2D critical-mass ($8\pi$) stationary positive Liouville profile solving the
Keller-Segel system (`μ = χ = 1, k = 0`) globally for every $\varepsilon \ge 0$. -/
theorem isClassicalKellerSegelOn_liouville2D (ε : ℝ) :
    IsClassicalKellerSegelOn Set.univ Set.univ (1 : ℝ) 1 ε 0
      (fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ 8 / (1 + ‖x‖ ^ 2) ^ 2)
      (fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ -2 * Real.log (1 + ‖x‖ ^ 2)) := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 8 / (1 + ‖x‖ ^ 2) ^ 2
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -2 * Real.log (1 + ‖x‖ ^ 2)
  have h1pos : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < 1 + ‖x‖ ^ 2 := fun x ↦ by positivity
  have hu_cd : ContDiff ℝ 2 u :=
    contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2) fun x ↦
      pow_ne_zero 2 (h1pos x).ne'
  have hc_cd : ContDiff ℝ 2 c :=
    contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun x ↦ (h1pos x).ne')
  have hgrad_c : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ c x = (-4 / (1 + ‖x‖ ^ 2)) • x := fun x ↦ by
    have hlog := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)).log (h1pos x).ne'
    have hcd : HasFDerivAt c ((-4 / (1 + ‖x‖ ^ 2)) • innerSL ℝ x) x :=
      (hlog.const_mul (-2 : ℝ)).congr_fderiv (by
        ext v
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
        ring)
    have hto : toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((-4 / (1 + ‖x‖ ^ 2)) • x) =
        (-4 / (1 + ‖x‖ ^ 2)) • innerSL ℝ x := by
      ext v
      simp only [toDual_apply_apply, smul_apply, innerSL_apply_apply,
        real_inner_smul_left, smul_eq_mul]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hto ▸ hcd)).gradient
  have hgrad_u : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ u x = u x • ∇ c x := fun x ↦ by
    have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖y‖ ^ 2) ^ 2) _ x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)).pow 2
    have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((1 + ‖y‖ ^ 2) ^ 2)⁻¹) _ x :=
      (hasDerivAt_inv (pow_ne_zero 2 (h1pos x).ne')).comp_hasFDerivAt x hpow
    have hud : HasFDerivAt u ((u x * (-4 / (1 + ‖x‖ ^ 2))) • innerSL ℝ x) x :=
      (hinv.const_mul (8 : ℝ)).congr_fderiv (by
        ext v
        have hp : 1 + ‖x‖ ^ 2 ≠ 0 := (h1pos x).ne'
        simp only [u, smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
          Nat.reduceSub, pow_one]
        field_simp [hp]
        ring)
    have hto : toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((u x * (-4 / (1 + ‖x‖ ^ 2))) • x) =
        (u x * (-4 / (1 + ‖x‖ ^ 2))) • innerSL ℝ x := by
      ext v
      simp only [toDual_apply_apply, smul_apply, innerSL_apply_apply,
        real_inner_smul_left, smul_eq_mul]
    have hgu : ∇ u x = (u x * (-4 / (1 + ‖x‖ ^ 2))) • x :=
      (hasGradientAt_iff_hasFDerivAt.mpr (hto ▸ hud)).gradient
    rw [hgu, hgrad_c, smul_smul]
  have hΔc : ∀ x : EuclideanSpace ℝ (Fin 2), Δ c x = -u x := fun x ↦ by
    let φ : ℝ → ℝ := fun r ↦ -2 * Real.log (1 + r)
    have hr0 : -1 < ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    have hφ_cd : ContDiffAt ℝ 2 φ (‖x‖ ^ 2) :=
      contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).log (by dsimp; linarith))
    have hc_comp : c = φ ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 := rfl
    have hderiv1 : deriv φ (‖x‖ ^ 2) = -2 / (1 + ‖x‖ ^ 2) := by
      have hd : HasDerivAt φ (-2 / (1 + ‖x‖ ^ 2)) (‖x‖ ^ 2) :=
        ((((hasDerivAt_id (‖x‖ ^ 2)).const_add 1).log (h1pos x).ne').const_mul
          (-2 : ℝ)).congr_deriv (by simp only [id_eq]; ring)
      exact hd.deriv
    have hderiv2 : deriv (deriv φ) (‖x‖ ^ 2) = 2 / (1 + ‖x‖ ^ 2) ^ 2 := by
      have hev : deriv φ =ᶠ[𝓝 (‖x‖ ^ 2)] fun r ↦ -2 * (1 + r)⁻¹ := by
        filter_upwards [isOpen_Ioi.eventually_mem hr0] with r hr
        have hposr : 1 + r ≠ 0 := by linarith [mem_Ioi.mp hr]
        have hd : HasDerivAt φ (-2 * (1 + r)⁻¹) r :=
          ((((hasDerivAt_id r).const_add 1).log hposr).const_mul (-2 : ℝ)).congr_deriv
            (by simp only [id_eq]; ring)
        exact hd.deriv
      have hd2 : HasDerivAt (fun r : ℝ ↦ -2 * (1 + r)⁻¹) (2 / (1 + ‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) :=
        ((((hasDerivAt_id (‖x‖ ^ 2)).const_add 1).inv (h1pos x).ne').const_mul
          (-2 : ℝ)).congr_deriv (by simp only [id_eq]; ring)
      rw [hev.deriv_eq, hd2.deriv]
    have hgrad_norm : ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
      have hg : ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
        simpa using gradient_mul_norm_sq_add (2 : ℝ) 0 x
      rw [hg, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]
      ring
    have hΔ_sq : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = 4 := by
      rw [laplacian_norm_sq, finrank_euclideanSpace_fin]
      norm_num
    rw [hc_comp, hφ_cd.laplacian_comp (q := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      (contDiff_norm_sq (n := 2) ℝ).contDiffAt, hderiv2, hderiv1, hgrad_norm, hΔ_sq]
    have hp : 1 + ‖x‖ ^ 2 ≠ 0 := (h1pos x).ne'
    dsimp only [u]
    field_simp [hp]
    ring
  intro t _ x _
  refine ⟨hu_cd.contDiffAt, hc_cd.contDiffAt, ?_, ⟨0, hasDerivAt_const t (c x), ?_⟩⟩
  · have hflux : ksFlux (1 : ℝ) 1 u c = fun _ ↦ 0 := funext fun y ↦ by
      simp [ksFlux_def, hgrad_u y]
    rw [hflux, show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) = 0
        from rfl, pointwiseDiv_zero]
    exact hasDerivAt_const t (u x)
  · rw [hΔc x]
    ring

/-- The 2D stationary Liouville density $\rho(x) = 8 / (1 + \|x\|^2)^2$ has exact total mass
$8\pi$ on $\mathbb{R}^2$. -/
theorem integral_liouville2D_density :
    (∫ x : EuclideanSpace ℝ (Fin 2), 8 / (1 + ‖x‖ ^ 2) ^ 2) = 8 * Real.pi := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 8 / (1 + ‖x‖ ^ 2) ^ 2
  have hfin2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hsphere : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [TauCeti.toSphere_volume_apply_univ, hfin2]
    norm_num [Real.Gamma_one]
  have hsphere_real : ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ).toReal =
      2 * Real.pi := by
    rw [hsphere, ENNReal.toReal_ofReal (by positivity)]
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r * (8 / (1 + r ^ 2) ^ 2)) (Ioi 0) volume ∧
      (∫ r in Ioi (0 : ℝ), r * (8 / (1 + r ^ 2) ^ 2)) = 4 := by
    have hd : ∀ r ∈ Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -(4 / (1 + s ^ 2))) (r * (8 / (1 + r ^ 2) ^ 2)) r := by
      intro r _
      have hpos : 1 + r ^ 2 ≠ 0 := by nlinarith [sq_nonneg r]
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * r) r := by
        simpa using ((hasDerivAt_pow 2 r).const_add (1 : ℝ))
      have heq : (fun s : ℝ ↦ -(4 / (1 + s ^ 2))) = fun s ↦ -(4 * (1 + s ^ 2)⁻¹) :=
        funext fun s ↦ by ring
      rw [heq]
      refine ((h1.inv hpos).const_mul (4 : ℝ)).neg.congr_deriv ?_
      field_simp [hpos]; ring
    have hlim : Tendsto (fun s : ℝ ↦ -(4 / (1 + s ^ 2))) atTop (𝓝 0) := by
      have hden : Tendsto (fun s : ℝ ↦ 1 + s ^ 2) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).div_atTop hden |>.neg
    have hint_neg : IntegrableOn (fun r : ℝ ↦ r * (8 / (1 + r ^ 2) ^ 2)) (Ioi 0) volume := by
      have hc01 : Continuous fun r : ℝ ↦ r * (8 / (1 + r ^ 2) ^ 2) :=
        continuous_id.mul (continuous_const.div ((continuous_const.add (continuous_id.pow 2)).pow 2)
          fun r ↦ pow_ne_zero 2 (by positivity))
      have h01 : IntegrableOn (fun r : ℝ ↦ r * (8 / (1 + r ^ 2) ^ 2)) (Ioc 0 1) volume :=
        hc01.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have h1i : IntegrableOn (fun r : ℝ ↦ r * (8 / (1 + r ^ 2) ^ 2)) (Ioi 1) volume := by
        refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul
          8).mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := zero_lt_one.trans hr
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : r ^ 2 ≤ 1 + r ^ 2 := by linarith
        calc r * (8 / (1 + r ^ 2) ^ 2) ≤ r * (8 / (r ^ 2) ^ 2) := by
              gcongr
          _ = 8 * r ^ (-3 : ℝ) := by
              rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, rpow_neg hr0.le, rpow_natCast]
              field_simp [hr0.ne']
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact h01.union h1i
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_neg hlim
    norm_num at hval
    exact ⟨hint_neg, hval⟩
  have hf_int : Integrable f volume := by
    have hmeas : AEStronglyMeasurable f volume := by fun_prop
    have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (f x) < ⊤ := by
      rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (by fun_prop)]
      have hinner : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 - 1)) * ENNReal.ofReal (f (r • (u : _)))) =
            ENNReal.ofReal 4 := fun u ↦ by
        have heq : ∀ r ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (2 - 1)) * ENNReal.ofReal (f (r • (u : _))) =
              ENNReal.ofReal (r * (8 / (1 + r ^ 2) ^ 2)) := fun r hr ↦ by
          have hr0 : 0 < r := mem_Ioi.mp hr
          rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one, ← ENNReal.ofReal_mul hr0.le]
          dsimp only [f]
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
        rw [setLIntegral_congr_fun measurableSet_Ioi heq,
          ← ofReal_integral_eq_lintegral_ofReal hrad_int.1
            (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
              mul_nonneg (mem_Ioi.mp hr).le (by positivity)),
          hrad_int.2]
      simp_rw [hfin2, hinner, lintegral_const, hsphere]
      rw [← ENNReal.ofReal_mul (p := 4) (by norm_num)]
      exact ENNReal.ofReal_lt_top
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ by dsimp [f]; positivity)]
    exact hlint
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere f hf_int, hfin2]
  have heq : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (2 - 1) • ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f (r • (u : _))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
        (2 * Real.pi) * (r * (8 / (1 + r ^ 2) ^ 2)) := fun r hr ↦ by
    have hconst : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        f (r • (u : _)) = 8 / (1 + r ^ 2) ^ 2 := fun u ↦ by
      simp [f, norm_smul, norm_eq_of_mem_sphere u, Real.norm_of_nonneg hr.le]
    simp_rw [hconst, integral_const, Measure.real_def, hsphere_real, smul_eq_mul,
      show (2 - 1 : ℕ) = 1 by rfl, pow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hrad_int.2]
  ring

/-- Non-vacuity witness for whole-space mass conservation with strictly positive chemotactic
sensitivity ($\mu = 1, \chi = 1$): the strictly positive, spatially non-constant $8\pi$-mass 2D
Liouville solution satisfies every whole-space regularity, integrability, and domination hypothesis
of `hasDerivAt_integral_density_eq_zero` and `integral_density_eq_const`. -/
theorem liouville2D_mass_conservation_witness (ε : ℝ) {a b : ℝ} (hab : a ≤ b) :
    let ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ 8 / (1 + ‖x‖ ^ 2) ^ 2
    let c : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ -2 * Real.log (1 + ‖x‖ ^ 2)
    IsClassicalKellerSegelOn Set.univ Set.univ (1 : ℝ) 1 ε 0 ρ c ∧
    (∀ t x, 0 < ρ t x) ∧
    (∀ t, ∫ x : EuclideanSpace ℝ (Fin 2), ρ t x = 8 * Real.pi) ∧
    (∀ t ∈ Icc a b, ∃ (δ : ℝ) (bound : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < δ ∧ Metric.ball t δ ⊆ Set.univ ∧
      (∀ s ∈ Metric.ball t δ, ContDiff ℝ 2 (ρ s) ∧ ContDiff ℝ 2 (c s)) ∧
      Integrable (ρ t) volume ∧ Integrable (ksFlux 1 1 (ρ t) (c t)) volume ∧
      Integrable bound volume ∧
      ∀ s ∈ Metric.ball t δ, ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖pointwiseDiv (ksFlux 1 1 (ρ s) (c s)) x‖ ≤ bound x) ∧
    (∀ t ∈ Icc a b, HasDerivAt (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin 2), ρ s x) 0 t) ∧
    ∫ x : EuclideanSpace ℝ (Fin 2), ρ b x = ∫ x : EuclideanSpace ℝ (Fin 2), ρ a x := by
  dsimp only
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 8 / (1 + ‖x‖ ^ 2) ^ 2
  let c₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -2 * Real.log (1 + ‖x‖ ^ 2)
  have h1pos : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < 1 + ‖x‖ ^ 2 := fun x ↦ by positivity
  have hu_cd : ContDiff ℝ 2 u :=
    contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2) fun x ↦
      pow_ne_zero 2 (h1pos x).ne'
  have hc_cd : ContDiff ℝ 2 c₀ :=
    contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun x ↦ (h1pos x).ne')
  have hu_int : Integrable u volume := by
    refine Integrable.of_integral_ne_zero ?_
    rw [show (∫ x, u x) = 8 * Real.pi from integral_liouville2D_density]
    positivity
  have hgrad_c : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ c₀ x = (-4 / (1 + ‖x‖ ^ 2)) • x := fun x ↦ by
    have hlog := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)).log (h1pos x).ne'
    have hcd : HasFDerivAt c₀ ((-4 / (1 + ‖x‖ ^ 2)) • innerSL ℝ x) x :=
      (hlog.const_mul (-2 : ℝ)).congr_fderiv (by
        ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]; ring)
    have hto : toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((-4 / (1 + ‖x‖ ^ 2)) • x) =
        (-4 / (1 + ‖x‖ ^ 2)) • innerSL ℝ x := by
      ext v; simp [toDual_apply_apply, smul_apply, innerSL_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hto ▸ hcd)).gradient
  have hgrad_u : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ u x = u x • ∇ c₀ x := fun x ↦ by
    have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖y‖ ^ 2) ^ 2) _ x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)).pow 2
    have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((1 + ‖y‖ ^ 2) ^ 2)⁻¹) _ x :=
      (hasDerivAt_inv (pow_ne_zero 2 (h1pos x).ne')).comp_hasFDerivAt x hpow
    have hud : HasFDerivAt u ((u x * (-4 / (1 + ‖x‖ ^ 2))) • innerSL ℝ x) x :=
      (hinv.const_mul (8 : ℝ)).congr_fderiv (by
        ext v; have hp : 1 + ‖x‖ ^ 2 ≠ 0 := (h1pos x).ne'
        simp only [u, smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
          Nat.reduceSub, pow_one]
        field_simp [hp]; ring)
    have hto : toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((u x * (-4 / (1 + ‖x‖ ^ 2))) • x) =
        (u x * (-4 / (1 + ‖x‖ ^ 2))) • innerSL ℝ x := by
      ext v; simp [toDual_apply_apply, smul_apply, innerSL_apply_apply]
    rw [(hasGradientAt_iff_hasFDerivAt.mpr (hto ▸ hud)).gradient, hgrad_c, smul_smul]
  have hflux_zero : ksFlux 1 1 u c₀ = 0 := funext fun x ↦ by simp [ksFlux_def, hgrad_u x]
  have hdiv_zero : ∀ x : EuclideanSpace ℝ (Fin 2), pointwiseDiv (ksFlux 1 1 u c₀) x = 0 :=
    fun x ↦ by rw [hflux_zero, pointwiseDiv_zero]
  have hKS := isClassicalKellerSegelOn_liouville2D ε
  have hloc : ∀ t ∈ Icc a b, ∃ (δ : ℝ) (bound : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < δ ∧ Metric.ball t δ ⊆ Set.univ ∧
      (∀ s ∈ Metric.ball t δ, ContDiff ℝ 2 u ∧ ContDiff ℝ 2 c₀) ∧
      Integrable u volume ∧ Integrable (ksFlux 1 1 u c₀) volume ∧
      Integrable bound volume ∧
      ∀ s ∈ Metric.ball t δ, ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖pointwiseDiv (ksFlux 1 1 u c₀) x‖ ≤ bound x := fun _ _ ↦
    ⟨1, 0, zero_lt_one, subset_univ _, fun _ _ ↦ ⟨hu_cd, hc_cd⟩, hu_int,
      hflux_zero ▸ integrable_zero _ _ _, integrable_zero _ _ _,
      fun _ _ x ↦ by rw [hdiv_zero x, norm_zero]; rfl⟩
  refine ⟨hKS, fun _ x ↦ by positivity, fun _ ↦ integral_liouville2D_density, hloc,
    fun t ht ↦ ?_, integral_density_eq_const hab hKS hloc⟩
  obtain ⟨δ, bound, hδ, hsub, hC2, hρ_i, hfl_i, hb_i, hb⟩ := hloc t ht
  exact hasDerivAt_integral_density_eq_zero δ hδ hsub hKS hC2 hρ_i hfl_i hb_i hb

end Witnesses

end GeneralPDE

end Papers.arxiv_2309_13554
