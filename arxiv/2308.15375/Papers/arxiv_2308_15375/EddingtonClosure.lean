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

public import PaperLib.Analysis.KineticTransport.HalfSpaceReflection
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2308_15375.NormalizedTransport

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Multigroup Radiation Moments, Eddington Tensor Closure, and Stage-1 Quasidiffusion

Formalization under standard Lean axioms of Stage 1 of the multilevel moment hierarchy from
Joseph M. Coale and Dmitriy Y. Anistratov, *A Reduced-Order Model for Nonlinear Radiative Transfer
Problems Based on Moment Equations and POD-Petrov-Galerkin Projection of the Normalized Boltzmann
Transport Equation* (`arXiv:2308.15375v1`, Section 4, lines 378–456):

1. **Multigroup Radiation Moments & Closures**: radiation energy density `radEnergyDensity` ($E_g$),
   radiation flux `radFlux` ($\mathbf{F}_g$), Eddington moment operator `eddingtonOp`
   ($\mathcal{H}$) and Eddington tensor `eddingtonTensor` ($\boldsymbol{\mathfrak{f}}_g$), boundary
   factor operator `boundaryFactorOp` ($\mathcal{B}$) and boundary factor `boundaryFactor`
   ($\beta_g$), and incoming boundary half-range flux `inflowHalfFlux` ($F_g^{\mathrm{in}}$).
2. **Linearity, NBTE Closure & Structural/Asymptotic Laws**: exact linear representations
   $\boldsymbol{\mathfrak{f}}_g = \mathcal{H}\bar{I}_g$ and $\beta_g = \mathcal{B}\bar{I}_g$,
   symmetry, positive semidefiniteness, and unit trace of $\boldsymbol{\mathfrak{f}}_g$, flux
   limiting $\|\mathbf{F}_g\| \le c E_g$, unit-interval bounds $0 \le \beta_g \le 1$, isotropic
   closure $\mathcal{H}((4\pi)^{-1}) = \frac{1}{3}\mathbf{I}$, Fick's diffusion law in the
   quasistatic isotropic regime, and the exact Miften–Larsen boundary identity
   $\mathbf{n}_\Gamma \cdot \mathbf{F}_g = c \beta_g E_g + 2 F_g^{\mathrm{in}}$.
3. **Exact Stage-1 Multigroup LOQD Derivation**: classical PDE, boundary, and initial condition
   predicates `SatisfiesMultigroupLOQD`, `SatisfiesMultigroupLOQDBC`, and
   `SatisfiesMultigroupLOQDIC`, together with the exact angular-moment projection theorem
   `satisfiesMultigroupLOQD_of_satisfiesMultigroupBTE` proved by differentiating under the
   spherical surface integral on `UnitSphere 3`.

## Main declarations

- Moments & closure operators: `Papers.arxiv_2308_15375.radEnergyDensity`,
  `Papers.arxiv_2308_15375.radFlux`,
  `Papers.arxiv_2308_15375.eddingtonOp`, `Papers.arxiv_2308_15375.eddingtonTensor`,
  `Papers.arxiv_2308_15375.boundaryFactorOp`, `Papers.arxiv_2308_15375.boundaryFactor`,
  `Papers.arxiv_2308_15375.inflowHalfFlux`, `Papers.arxiv_2308_15375.isotropicShape`.
- Structural, asymptotic & boundary theorems:
  `Papers.arxiv_2308_15375.zerothMoment_eq_mul_radEnergyDensity`,
  `Papers.arxiv_2308_15375.radFlux_ofLp`,
  `Papers.arxiv_2308_15375.norm_radFlux_le_mul_radEnergyDensity`,
  `Papers.arxiv_2308_15375.eddingtonTensor_eq_eddingtonOp_normalizedIntensity`,
  `Papers.arxiv_2308_15375.isSymm_eddingtonOp`,
  `Papers.arxiv_2308_15375.posSemidef_eddingtonOp`,
  `Papers.arxiv_2308_15375.trace_eddingtonOp_eq_integral`,
  `Papers.arxiv_2308_15375.trace_eddingtonTensor_eq_one`,
  `Papers.arxiv_2308_15375.eddingtonOp_isotropicShape`,
  `Papers.arxiv_2308_15375.boundaryFactor_nonneg`,
  `Papers.arxiv_2308_15375.boundaryFactor_le_one`,
  `Papers.arxiv_2308_15375.inner_radFlux_eq_miftenLarsen`.
- Stage-1 LOQD PDE system & exact derivation:
  `Papers.arxiv_2308_15375.SatisfiesMultigroupLOQD`,
  `Papers.arxiv_2308_15375.SatisfiesMultigroupLOQDBC`,
  `Papers.arxiv_2308_15375.SatisfiesMultigroupLOQDIC`,
  `Papers.arxiv_2308_15375.ficks_law_of_quasistatic_isotropic`,
  `Papers.arxiv_2308_15375.satisfiesMultigroupLOQD_of_satisfiesMultigroupBTE`,
  `Papers.arxiv_2308_15375.satisfiesMultigroupLOQDBC_of_miftenLarsen`,
  `Papers.arxiv_2308_15375.satisfiesMultigroupLOQDIC_of_satisfiesBTEIC`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
  - Section 4 (lines 384–456): Eq. (15), Eq. (15b)
    (`radEnergyDensity`, `radFlux`, `eddingtonTensor`, `SatisfiesMultigroupLOQD`,
    `satisfiesMultigroupLOQD_of_satisfiesMultigroupBTE`,
    `ficks_law_of_quasistatic_isotropic`), Eq. (19) (`eddingtonOp`,
    `eddingtonTensor_eq_eddingtonOp_normalizedIntensity`, `isSymm_eddingtonOp`,
    `posSemidef_eddingtonOp`, `trace_eddingtonTensor_eq_one`, `eddingtonOp_isotropicShape`),
    Eq. (22) (`boundaryFactorOp`, `boundaryFactor`, `inflowHalfFlux`,
    `inner_radFlux_eq_miftenLarsen`, `SatisfiesMultigroupLOQDBC`, `SatisfiesMultigroupLOQDIC`,
    `satisfiesMultigroupLOQDBC_of_miftenLarsen`, `satisfiesMultigroupLOQDIC_of_satisfiesBTEIC`).

## Source notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15375

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Multigroup radiation moments, Eddington tensor, and Miften–Larsen boundary closure -/

section MomentsAndClosures

private lemma sphereMeasure_three_univ_real :
    (KineticTransport.sphereMeasure 3).real Set.univ = 4 * Real.pi := by
  rw [← KineticTransport.sphereArea_def, KineticTransport.sphereArea_three]

private lemma integrable_of_continuous_unitSphere3 {E : Type*} [NormedAddCommGroup E]
    {f : KineticTransport.UnitSphere 3 → E} (hf : Continuous f) :
    Integrable f (KineticTransport.sphereMeasure 3) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_coord_unitSphere3 (α : Fin 3) :
    Continuous (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp α) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) α).comp continuous_subtype_val

private lemma abs_coord_le_one (Ω : KineticTransport.UnitSphere 3) (α : Fin 3) :
    |Ω.1.ofLp α| ≤ 1 := by
  have h1 : ‖Ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp Ω.2
  exact (PiLp.norm_apply_le Ω.1 α).trans_eq h1

private lemma sum_coord_sq_eq_one (Ω : KineticTransport.UnitSphere 3) :
    ∑ α : Fin 3, Ω.1.ofLp α ^ 2 = 1 := by
  have h1 : ‖Ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp Ω.2
  have h2 : ⟪Ω.1, Ω.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  rw [PiLp.inner_apply] at h2
  simpa [sq] using h2

private lemma integrable_smul_unitSphere3 {φ : KineticTransport.UnitSphere 3 → ℝ}
    (hφ : Integrable φ (KineticTransport.sphereMeasure 3)) :
    Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ φ Ω • Ω.1)
      (KineticTransport.sphereMeasure 3) :=
  hφ.norm.mono' (hφ.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
    (ae_of_all _ fun Ω ↦ by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp Ω.2, mul_one])

private lemma integrable_coord_mul_unitSphere3 {φ : KineticTransport.UnitSphere 3 → ℝ}
    (hφ : Integrable φ (KineticTransport.sphereMeasure 3)) (α : Fin 3) :
    Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp α * φ Ω)
      (KineticTransport.sphereMeasure 3) :=
  hφ.norm.mono'
    ((continuous_coord_unitSphere3 α).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
    (ae_of_all _ fun Ω ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_coord_le_one Ω α) (norm_nonneg _)).trans_eq
        (one_mul _))

private lemma integrable_coord_coord_mul_unitSphere3 {φ : KineticTransport.UnitSphere 3 → ℝ}
    (hφ : Integrable φ (KineticTransport.sphereMeasure 3)) (α β : Fin 3) :
    Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp α * Ω.1.ofLp β * φ Ω)
      (KineticTransport.sphereMeasure 3) := by
  have hβ := integrable_coord_mul_unitSphere3 hφ β
  simpa only [mul_assoc] using integrable_coord_mul_unitSphere3 hβ α

private lemma integrable_inner_mul_unitSphere3 (v : EuclideanSpace ℝ (Fin 3))
    {φ : KineticTransport.UnitSphere 3 → ℝ}
    (hφ : Integrable φ (KineticTransport.sphereMeasure 3)) :
    Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ ⟪v, Ω.1⟫_ℝ * φ Ω)
      (KineticTransport.sphereMeasure 3) :=
  (hφ.norm.const_mul ‖v‖).mono'
    ((continuous_const.inner continuous_subtype_val).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable)
    (ae_of_all _ fun Ω ↦ by
      rw [norm_mul]
      have hle : ‖⟪v, Ω.1⟫_ℝ‖ ≤ ‖v‖ :=
        (norm_inner_le_norm v Ω.1).trans_eq (by rw [mem_sphere_zero_iff_norm.mp Ω.2, mul_one])
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private lemma integrable_abs_inner_mul_unitSphere3 (v : EuclideanSpace ℝ (Fin 3))
    {φ : KineticTransport.UnitSphere 3 → ℝ}
    (hφ : Integrable φ (KineticTransport.sphereMeasure 3)) :
    Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ |⟪v, Ω.1⟫_ℝ| * φ Ω)
      (KineticTransport.sphereMeasure 3) :=
  (hφ.norm.const_mul ‖v‖).mono'
    ((continuous_const.inner continuous_subtype_val).abs.aestronglyMeasurable.mul
      hφ.aestronglyMeasurable)
    (ae_of_all _ fun Ω ↦ by
      rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _)]
      have hle : |⟪v, Ω.1⟫_ℝ| ≤ ‖v‖ :=
        (abs_real_inner_le_norm v Ω.1).trans_eq (by rw [mem_sphere_zero_iff_norm.mp Ω.2, mul_one])
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Multigroup radiation energy density `E_g(r, t) = (1 / c) ∫_{S²} I_g(r, Ω, t) dΩ`
(Section 4, line 401). -/
def radEnergyDensity (c : ℝ)
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (1 / c) * ∫ Ω, I_g r Ω t ∂(KineticTransport.sphereMeasure 3)

/-- Unfolding lemma for `radEnergyDensity`. -/
theorem radEnergyDensity_def (c : ℝ)
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    radEnergyDensity c I_g r t =
      (1 / c) * ∫ Ω, I_g r Ω t ∂(KineticTransport.sphereMeasure 3) := by rfl

/-- `radEnergyDensity` equals `(1 / c)` times `zerothMoment`. -/
theorem radEnergyDensity_eq_inv_mul_zerothMoment (c : ℝ)
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    radEnergyDensity c I_g r t = (1 / c) * zerothMoment I_g r t := by
  rw [radEnergyDensity_def, zerothMoment_def]

/-- Exact relation `ϕ_g(r, t) = c E_g(r, t)` between the zeroth angular moment and the radiation
energy density when `c ≠ 0` (Section 4, line 413). -/
theorem zerothMoment_eq_mul_radEnergyDensity {c : ℝ} (hc : c ≠ 0)
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    zerothMoment I_g r t = c * radEnergyDensity c I_g r t := by
  rw [radEnergyDensity_eq_inv_mul_zerothMoment, ← mul_assoc, mul_one_div_cancel hc, one_mul]

/-- Nonnegativity of `radEnergyDensity` for nonnegative light speed and intensity. -/
theorem radEnergyDensity_nonneg {c : ℝ}
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hc : 0 ≤ c)
    (hI : ∀ Ω, 0 ≤ I_g r Ω t) :
    0 ≤ radEnergyDensity c I_g r t := by
  rw [radEnergyDensity_def]
  exact mul_nonneg (one_div_nonneg.mpr hc) (integral_nonneg hI)

/-- Strict positivity of `radEnergyDensity` when `0 < c` and `0 < zerothMoment I_g r t`. -/
theorem radEnergyDensity_pos {c : ℝ}
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hc : 0 < c)
    (hφ : 0 < zerothMoment I_g r t) :
    0 < radEnergyDensity c I_g r t := by
  rw [radEnergyDensity_eq_inv_mul_zerothMoment]
  positivity

/-- Multigroup radiation flux vector `F_g(r, t) = ∫_{S²} I_g(r, Ω, t) • Ω dΩ`
(Section 4, line 401). -/
def radFlux (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∫ Ω, I_g r Ω t • Ω.1 ∂(KineticTransport.sphereMeasure 3)

/-- Unfolding lemma for `radFlux`. -/
theorem radFlux_def (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    radFlux I_g r t = ∫ Ω, I_g r Ω t • Ω.1 ∂(KineticTransport.sphereMeasure 3) := by rfl

/-- Coordinate evaluation formula `(radFlux I_g r t)_α = ∫_{S²} Ω_α I_g(r, Ω, t) dΩ` for
integrable angular intensity. -/
theorem radFlux_ofLp {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hint : Integrable (fun Ω ↦ I_g r Ω t) (KineticTransport.sphereMeasure 3)) (α : Fin 3) :
    (radFlux I_g r t).ofLp α =
      ∫ Ω, Ω.1.ofLp α * I_g r Ω t ∂(KineticTransport.sphereMeasure 3) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) α
  have hcomm := L.integral_comp_comm (integrable_smul_unitSphere3 hint)
  rw [radFlux_def]
  exact hcomm.symm.trans (integral_congr_ae (ae_of_all _ fun Ω ↦ by
    dsimp [L]
    ring))

/-- Directional projection `⟪v, radFlux I_g r t⟫ = ∫_{S²} ⟪v, Ω⟫ I_g(r, Ω, t) dΩ` for integrable
angular intensity. -/
theorem inner_radFlux_eq_integral (v : EuclideanSpace ℝ (Fin 3))
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hint : Integrable (fun Ω ↦ I_g r Ω t) (KineticTransport.sphereMeasure 3)) :
    ⟪v, radFlux I_g r t⟫_ℝ =
      ∫ Ω, ⟪v, Ω.1⟫_ℝ * I_g r Ω t ∂(KineticTransport.sphereMeasure 3) := by
  rw [radFlux_def, ← integral_inner (integrable_smul_unitSphere3 hint)]
  exact integral_congr_ae (ae_of_all _ fun Ω ↦ by
    dsimp only
    rw [inner_smul_right, mul_comm])

/-- Flux-limiting bound `‖F_g(r, t)‖ ≤ c E_g(r, t)` for nonnegative angular intensity and
`0 < c`. -/
theorem norm_radFlux_le_mul_radEnergyDensity {c : ℝ}
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hc : 0 < c)
    (hI_nn : ∀ Ω, 0 ≤ I_g r Ω t) :
    ‖radFlux I_g r t‖ ≤ c * radEnergyDensity c I_g r t := by
  rw [← zerothMoment_eq_mul_radEnergyDensity hc.ne', radFlux_def, zerothMoment_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun Ω ↦ by
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (hI_nn Ω), mem_sphere_zero_iff_norm.mp Ω.2, mul_one]))

/-- Linear Eddington second-moment operator `(ℋ ψ)_{αβ} = ∫_{S²} Ω_α Ω_β ψ(Ω) dΩ`
(Eq. (19), Section 4, line 425). -/
def eddingtonOp (ψ : KineticTransport.UnitSphere 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun α β ↦
    ∫ Ω, Ω.1.ofLp α * Ω.1.ofLp β * ψ Ω ∂(KineticTransport.sphereMeasure 3)

/-- Unfolding lemma for `eddingtonOp`. -/
theorem eddingtonOp_def (ψ : KineticTransport.UnitSphere 3 → ℝ) :
    eddingtonOp ψ = Matrix.of fun α β ↦
      ∫ Ω, Ω.1.ofLp α * Ω.1.ofLp β * ψ Ω ∂(KineticTransport.sphereMeasure 3) := by rfl

@[simp, grind =]
theorem eddingtonOp_apply (ψ : KineticTransport.UnitSphere 3 → ℝ) (α β : Fin 3) :
    eddingtonOp ψ α β =
      ∫ Ω, Ω.1.ofLp α * Ω.1.ofLp β * ψ Ω ∂(KineticTransport.sphereMeasure 3) := by rfl

@[simp, grind =]
theorem eddingtonOp_zero : eddingtonOp (fun _ ↦ 0) = 0 := by
  ext α β
  simp [eddingtonOp_apply]

/-- Homogeneity of `eddingtonOp` under scalar multiplication. -/
theorem eddingtonOp_smul (a : ℝ) (ψ : KineticTransport.UnitSphere 3 → ℝ) :
    eddingtonOp (fun Ω ↦ a * ψ Ω) = a • eddingtonOp ψ := by
  ext α β
  simp only [eddingtonOp_apply, Matrix.smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Additivity of `eddingtonOp` for integrable angular functions. -/
theorem eddingtonOp_add {φ ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hφ : Integrable φ (KineticTransport.sphereMeasure 3))
    (hψ : Integrable ψ (KineticTransport.sphereMeasure 3)) :
    eddingtonOp (fun Ω ↦ φ Ω + ψ Ω) = eddingtonOp φ + eddingtonOp ψ := by
  ext α β
  simp only [eddingtonOp_apply, Matrix.add_apply, mul_add]
  exact integral_add (integrable_coord_coord_mul_unitSphere3 hφ α β)
    (integrable_coord_coord_mul_unitSphere3 hψ α β)

/-- Finite linear superposition law for `eddingtonOp`, underpinning low-rank POD expansions of the
Eddington tensor. -/
theorem eddingtonOp_finset_sum {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    {u : ι → KineticTransport.UnitSphere 3 → ℝ}
    (hu : ∀ i ∈ s, Integrable (u i) (KineticTransport.sphereMeasure 3)) :
    eddingtonOp (fun Ω ↦ ∑ i ∈ s, lam i * u i Ω) =
      ∑ i ∈ s, lam i • eddingtonOp (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (fun Ω ↦ lam a * u a Ω) (KineticTransport.sphereMeasure 3) :=
      (hu a (Finset.mem_insert_self a s)).const_mul (lam a)
    have hs_int : Integrable (fun Ω ↦ ∑ i ∈ s, lam i * u i Ω)
        (KineticTransport.sphereMeasure 3) :=
      integrable_finsetSum s fun i hi ↦
        (hu i (Finset.mem_insert_of_mem hi)).const_mul (lam i)
    simp_rw [Finset.sum_insert ha]
    rw [eddingtonOp_add ha_int hs_int, eddingtonOp_smul,
      ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))]

/-- Multigroup Eddington (quasidiffusion) tensor
`f_g(r, t) = (∫_{S²} I_g dΩ)⁻¹ ∫_{S²} (Ω ⊗ Ω) I_g dΩ` (Section 4, line 404). -/
def eddingtonTensor
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (zerothMoment I_g r t)⁻¹ • eddingtonOp (fun Ω ↦ I_g r Ω t)

/-- Unfolding lemma for `eddingtonTensor`. -/
theorem eddingtonTensor_def
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    eddingtonTensor I_g r t =
      (zerothMoment I_g r t)⁻¹ • eddingtonOp (fun Ω ↦ I_g r Ω t) := by rfl

@[simp, grind =]
theorem eddingtonTensor_apply
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (α β : Fin 3) :
    eddingtonTensor I_g r t α β =
      (zerothMoment I_g r t)⁻¹ *
        ∫ Ω, Ω.1.ofLp α * Ω.1.ofLp β * I_g r Ω t ∂(KineticTransport.sphereMeasure 3) := by rfl

/-- Exact linear closure representation `f_g(r, t) = ℋ(Ī_g(r, ·, t))` in terms of the normalized
intensity `Ī_g` (Section 4, line 420). -/
theorem eddingtonTensor_eq_eddingtonOp_normalizedIntensity
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    eddingtonTensor I_g r t = eddingtonOp (fun Ω ↦ normalizedIntensity I_g r Ω t) := by
  ext α β
  simp only [eddingtonTensor_apply, eddingtonOp_apply, normalizedIntensity_def, div_eq_mul_inv]
  have h : (fun Ω : KineticTransport.UnitSphere 3 ↦
      Ω.1.ofLp α * Ω.1.ofLp β * (I_g r Ω t * (zerothMoment I_g r t)⁻¹)) =
      fun Ω ↦ (zerothMoment I_g r t)⁻¹ * (Ω.1.ofLp α * Ω.1.ofLp β * I_g r Ω t) := by
    ext Ω; ring
  rw [h, integral_const_mul]

/-- Exact reconstruction `E_g(r, t) • f_g(r, t) = (1 / c) • ℋ(I_g(r, ·, t))` of the radiation
pressure tensor whenever `zerothMoment I_g r t ≠ 0`. -/
theorem radEnergyDensity_smul_eddingtonTensor {c : ℝ}
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hφ : zerothMoment I_g r t ≠ 0) :
    radEnergyDensity c I_g r t • eddingtonTensor I_g r t =
      (1 / c) • eddingtonOp (fun Ω ↦ I_g r Ω t) := by
  rw [radEnergyDensity_eq_inv_mul_zerothMoment, eddingtonTensor_def, smul_smul,
    mul_assoc, mul_inv_cancel₀ hφ, mul_one]

/-- Symmetry `(ℋ ψ)ᵀ = ℋ ψ` of the Eddington moment operator for any angular function `ψ`. -/
theorem isSymm_eddingtonOp (ψ : KineticTransport.UnitSphere 3 → ℝ) :
    (eddingtonOp ψ).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, eddingtonOp_apply]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Symmetry `f_g(r, t)ᵀ = f_g(r, t)` of the Eddington tensor. -/
theorem isSymm_eddingtonTensor
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (eddingtonTensor I_g r t).IsSymm := by
  rw [eddingtonTensor_eq_eddingtonOp_normalizedIntensity]
  exact isSymm_eddingtonOp _

/-- Positive semidefiniteness of `eddingtonOp ψ` for nonnegative integrable `ψ`. -/
theorem posSemidef_eddingtonOp {ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hψ_nn : ∀ Ω, 0 ≤ ψ Ω)
    (hψ_int : Integrable ψ (KineticTransport.sphereMeasure 3)) :
    (eddingtonOp ψ).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_eddingtonOp ψ
  · simp only [Finsupp.sum, star_trivial, eddingtonOp_apply]
    have hpull : (∑ i ∈ x.support, ∑ j ∈ x.support,
        x i * (∫ Ω, Ω.1.ofLp i * Ω.1.ofLp j * ψ Ω ∂(KineticTransport.sphereMeasure 3)) * x j) =
        ∫ Ω, (∑ i ∈ x.support, x i * Ω.1.ofLp i) ^ 2 * ψ Ω ∂(KineticTransport.sphereMeasure 3) := by
      have hterm : ∀ i j : Fin 3,
          x i * (∫ Ω, Ω.1.ofLp i * Ω.1.ofLp j * ψ Ω ∂(KineticTransport.sphereMeasure 3)) * x j =
            ∫ Ω, x i * x j * (Ω.1.ofLp i * Ω.1.ofLp j * ψ Ω)
              ∂(KineticTransport.sphereMeasure 3) := fun i j ↦ by
        rw [mul_comm (x i * _) (x j), ← mul_assoc, mul_comm (x j) (x i), ← integral_const_mul]
      simp_rw [hterm]
      have hint_ij : ∀ i j : Fin 3,
          Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦
            x i * x j * (Ω.1.ofLp i * Ω.1.ofLp j * ψ Ω))
            (KineticTransport.sphereMeasure 3) :=
        fun i j ↦ (integrable_coord_coord_mul_unitSphere3 hψ_int i j).const_mul (x i * x j)
      have hsum1 : ∀ i : Fin 3,
          (∑ j ∈ x.support, ∫ Ω, x i * x j * (Ω.1.ofLp i * Ω.1.ofLp j * ψ Ω)
            ∂(KineticTransport.sphereMeasure 3)) =
          ∫ Ω, (∑ j ∈ x.support, x i * x j * (Ω.1.ofLp i * Ω.1.ofLp j * ψ Ω))
            ∂(KineticTransport.sphereMeasure 3) :=
        fun i ↦ (integral_finsetSum x.support fun j _ ↦ hint_ij i j).symm
      simp_rw [hsum1]
      rw [← integral_finsetSum x.support fun i _ ↦
        integrable_finsetSum x.support fun j _ ↦ hint_ij i j]
      refine integral_congr_ae (ae_of_all _ fun Ω ↦ ?_)
      dsimp only
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hpull]
    exact integral_nonneg fun Ω ↦ mul_nonneg (sq_nonneg _) (hψ_nn Ω)

private lemma posSemidef_smul_real {n : Type*} {M : Matrix n n ℝ} (hM : M.PosSemidef)
    {a : ℝ} (ha : 0 ≤ a) : (a • M).PosSemidef := by
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.1], fun x ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (a • M) i j * xj) =
      a * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact mul_nonneg ha (hM.2 x)

/-- Positive semidefiniteness of `eddingtonTensor I_g r t` for nonnegative integrable angular
intensity. -/
theorem posSemidef_eddingtonTensor
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hI_nn : ∀ Ω, 0 ≤ I_g r Ω t)
    (hint : Integrable (fun Ω ↦ I_g r Ω t) (KineticTransport.sphereMeasure 3)) :
    (eddingtonTensor I_g r t).PosSemidef := by
  rw [eddingtonTensor_def]
  have hφ_nn : 0 ≤ zerothMoment I_g r t := by
    rw [zerothMoment_def]
    exact integral_nonneg hI_nn
  exact posSemidef_smul_real (posSemidef_eddingtonOp hI_nn hint) (inv_nonneg.mpr hφ_nn)

/-- Exact trace identity `tr(ℋ ψ) = ∫_{S²} ψ(Ω) dΩ` for integrable `ψ` on `S²`. -/
theorem trace_eddingtonOp_eq_integral {ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hψ : Integrable ψ (KineticTransport.sphereMeasure 3)) :
    (eddingtonOp ψ).trace = ∫ Ω, ψ Ω ∂(KineticTransport.sphereMeasure 3) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, eddingtonOp_apply]
  rw [← integral_finsetSum Finset.univ fun α _ ↦
    integrable_coord_coord_mul_unitSphere3 hψ α α]
  refine integral_congr_ae (ae_of_all _ fun Ω ↦ ?_)
  dsimp only
  have hfactor : (∑ x : Fin 3, Ω.1.ofLp x * Ω.1.ofLp x * ψ Ω) =
      (∑ x : Fin 3, Ω.1.ofLp x ^ 2) * ψ Ω := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor, sum_coord_sq_eq_one Ω, one_mul]

/-- Unit-trace conservation `tr(f_g(r, t)) = 1` for integrable intensity with nonzero zeroth
moment. -/
theorem trace_eddingtonTensor_eq_one
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hint : Integrable (fun Ω ↦ I_g r Ω t) (KineticTransport.sphereMeasure 3))
    (hφ : zerothMoment I_g r t ≠ 0) :
    (eddingtonTensor I_g r t).trace = 1 := by
  rw [eddingtonTensor_def, Matrix.trace_smul, trace_eddingtonOp_eq_integral hint,
    ← zerothMoment_def, smul_eq_mul, inv_mul_cancel₀ hφ]

/-- Normalized isotropic angular shape function `ψ_iso(Ω) = (4π)⁻¹` on `S²`. -/
def isotropicShape : KineticTransport.UnitSphere 3 → ℝ := fun _ ↦ (4 * Real.pi)⁻¹

/-- Unfolding lemma for `isotropicShape`. -/
theorem isotropicShape_def :
    isotropicShape = fun _ : KineticTransport.UnitSphere 3 ↦ (4 * Real.pi)⁻¹ := by rfl

@[simp, grind =]
theorem isotropicShape_apply (Ω : KineticTransport.UnitSphere 3) :
    isotropicShape Ω = (4 * Real.pi)⁻¹ := by rfl

/-- `isotropicShape` has unit integral over `S²`. -/
theorem integral_isotropicShape :
    ∫ Ω, isotropicShape Ω ∂(KineticTransport.sphereMeasure 3) = 1 := by
  rw [isotropicShape_def, integral_const, smul_eq_mul, sphereMeasure_three_univ_real,
    mul_inv_cancel₀ (by positivity)]

/-- Action of `eddingtonOp` on a constant angular function `a`:
`ℋ(a) = ((4π / 3) * a) • I₃`. -/
theorem eddingtonOp_const (a : ℝ) :
    eddingtonOp (fun _ ↦ a) = ((4 * Real.pi / 3) * a) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext α β
  rw [eddingtonOp_apply, integral_mul_const,
    KineticTransport.integral_sphere_coord_mul_coord (by omega : 1 ≤ 3) α β,
    KineticTransport.sphereArea_three, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Isotropic Eddington closure: `ℋ(ψ_iso) = (1 / 3) • I₃`. -/
theorem eddingtonOp_isotropicShape :
    eddingtonOp isotropicShape = (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [isotropicShape_def, eddingtonOp_const]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- An angularly isotropic radiation intensity `I_g(r, Ω, t) = a(r, t)` with `a(r, t) ≠ 0` has
isotropic Eddington tensor `f_g(r, t) = (1 / 3) • I₃`. -/
theorem eddingtonTensor_isotropic {a : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ha : a r t ≠ 0) :
    eddingtonTensor (fun x _ s ↦ a x s) r t = (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hφ : zerothMoment (fun x _ s ↦ a x s) r t = 4 * Real.pi * a r t := by
    rw [zerothMoment_def, integral_const, smul_eq_mul, sphereMeasure_three_univ_real]
  rw [eddingtonTensor_def, hφ, eddingtonOp_const (a r t), smul_smul]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Boundary factor integral operator `ℬ(n_Γ)(ψ) = ∫_{S²} |⟪n_Γ, Ω⟫| ψ(Ω) dΩ`
(Eq. (22), Section 4, line 444). -/
def boundaryFactorOp (n_Γ : EuclideanSpace ℝ (Fin 3))
    (ψ : KineticTransport.UnitSphere 3 → ℝ) : ℝ :=
  ∫ Ω, |⟪n_Γ, Ω.1⟫_ℝ| * ψ Ω ∂(KineticTransport.sphereMeasure 3)

/-- Unfolding lemma for `boundaryFactorOp`. -/
theorem boundaryFactorOp_def (n_Γ : EuclideanSpace ℝ (Fin 3))
    (ψ : KineticTransport.UnitSphere 3 → ℝ) :
    boundaryFactorOp n_Γ ψ =
      ∫ Ω, |⟪n_Γ, Ω.1⟫_ℝ| * ψ Ω ∂(KineticTransport.sphereMeasure 3) := by rfl

@[simp, grind =]
theorem boundaryFactorOp_zero (n_Γ : EuclideanSpace ℝ (Fin 3)) :
    boundaryFactorOp n_Γ (fun _ ↦ 0) = 0 := by
  simp [boundaryFactorOp_def]

/-- Homogeneity of `boundaryFactorOp` under scalar multiplication. -/
theorem boundaryFactorOp_smul (n_Γ : EuclideanSpace ℝ (Fin 3)) (a : ℝ)
    (ψ : KineticTransport.UnitSphere 3 → ℝ) :
    boundaryFactorOp n_Γ (fun Ω ↦ a * ψ Ω) = a * boundaryFactorOp n_Γ ψ := by
  simp only [boundaryFactorOp_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Additivity of `boundaryFactorOp` for integrable angular functions. -/
theorem boundaryFactorOp_add (n_Γ : EuclideanSpace ℝ (Fin 3))
    {φ ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hφ : Integrable φ (KineticTransport.sphereMeasure 3))
    (hψ : Integrable ψ (KineticTransport.sphereMeasure 3)) :
    boundaryFactorOp n_Γ (fun Ω ↦ φ Ω + ψ Ω) =
      boundaryFactorOp n_Γ φ + boundaryFactorOp n_Γ ψ := by
  simp only [boundaryFactorOp_def, mul_add]
  exact integral_add (integrable_abs_inner_mul_unitSphere3 n_Γ hφ)
    (integrable_abs_inner_mul_unitSphere3 n_Γ hψ)

/-- Finite linear superposition law for `boundaryFactorOp`, underpinning low-rank POD expansions
of the boundary factor. -/
theorem boundaryFactorOp_finset_sum (n_Γ : EuclideanSpace ℝ (Fin 3)) {ι : Type*}
    (s : Finset ι) (lam : ι → ℝ) {u : ι → KineticTransport.UnitSphere 3 → ℝ}
    (hu : ∀ i ∈ s, Integrable (u i) (KineticTransport.sphereMeasure 3)) :
    boundaryFactorOp n_Γ (fun Ω ↦ ∑ i ∈ s, lam i * u i Ω) =
      ∑ i ∈ s, lam i * boundaryFactorOp n_Γ (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (fun Ω ↦ lam a * u a Ω) (KineticTransport.sphereMeasure 3) :=
      (hu a (Finset.mem_insert_self a s)).const_mul (lam a)
    have hs_int : Integrable (fun Ω ↦ ∑ i ∈ s, lam i * u i Ω)
        (KineticTransport.sphereMeasure 3) :=
      integrable_finsetSum s fun i hi ↦
        (hu i (Finset.mem_insert_of_mem hi)).const_mul (lam i)
    simp_rw [Finset.sum_insert ha]
    rw [boundaryFactorOp_add n_Γ ha_int hs_int, boundaryFactorOp_smul,
      ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))]

/-- Nonnegativity of `boundaryFactorOp` on nonnegative angular functions. -/
theorem boundaryFactorOp_nonneg (n_Γ : EuclideanSpace ℝ (Fin 3))
    {ψ : KineticTransport.UnitSphere 3 → ℝ} (hψ : ∀ Ω, 0 ≤ ψ Ω) :
    0 ≤ boundaryFactorOp n_Γ ψ := by
  rw [boundaryFactorOp_def]
  exact integral_nonneg fun Ω ↦ mul_nonneg (abs_nonneg _) (hψ Ω)

/-- Upper bound `ℬ(n_Γ)(ψ) ≤ ∫_{S²} ψ dΩ` when `‖n_Γ‖ ≤ 1` and `ψ ≥ 0` is integrable. -/
theorem boundaryFactorOp_le_integral {n_Γ : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n_Γ‖ ≤ 1) {ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hψ_nn : ∀ Ω, 0 ≤ ψ Ω)
    (hψ_int : Integrable ψ (KineticTransport.sphereMeasure 3)) :
    boundaryFactorOp n_Γ ψ ≤ ∫ Ω, ψ Ω ∂(KineticTransport.sphereMeasure 3) := by
  rw [boundaryFactorOp_def]
  refine integral_mono (integrable_abs_inner_mul_unitSphere3 n_Γ hψ_int) hψ_int fun Ω ↦ ?_
  have habs : |⟪n_Γ, Ω.1⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm n_Γ Ω.1).trans
      (by rw [mem_sphere_zero_iff_norm.mp Ω.2, mul_one]; exact hn)
  exact (mul_le_mul_of_nonneg_right habs (hψ_nn Ω)).trans_eq (one_mul _)

/-- Multigroup Miften–Larsen boundary factor `β_g(r, t) = ℬ(n_Γ)(Ī_g(r, ·, t))`
(Section 4, line 440). -/
def boundaryFactor (n_Γ : EuclideanSpace ℝ (Fin 3))
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  boundaryFactorOp n_Γ (fun Ω ↦ normalizedIntensity I_g r Ω t)

/-- Unfolding lemma for `boundaryFactor`. -/
theorem boundaryFactor_def (n_Γ : EuclideanSpace ℝ (Fin 3))
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    boundaryFactor n_Γ I_g r t =
      boundaryFactorOp n_Γ (fun Ω ↦ normalizedIntensity I_g r Ω t) := by rfl

/-- Nonnegativity `0 ≤ β_g(r, t)` for nonnegative angular intensity `I_g`. -/
theorem boundaryFactor_nonneg (n_Γ : EuclideanSpace ℝ (Fin 3))
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hI : ∀ Ω, 0 ≤ I_g r Ω t) :
    0 ≤ boundaryFactor n_Γ I_g r t := by
  rw [boundaryFactor_def]
  have hφ : 0 ≤ zerothMoment I_g r t := by rw [zerothMoment_def]; exact integral_nonneg hI
  exact boundaryFactorOp_nonneg n_Γ fun Ω ↦ normalizedIntensity_nonneg (hI Ω) hφ

/-- Upper bound `β_g(r, t) ≤ 1` for `‖n_Γ‖ ≤ 1`, nonnegative integrable `I_g`, and nonzero zeroth
moment. -/
theorem boundaryFactor_le_one {n_Γ : EuclideanSpace ℝ (Fin 3)} (hn : ‖n_Γ‖ ≤ 1)
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hI_nn : ∀ Ω, 0 ≤ I_g r Ω t)
    (hint : Integrable (fun Ω ↦ I_g r Ω t) (KineticTransport.sphereMeasure 3))
    (hφ : zerothMoment I_g r t ≠ 0) :
    boundaryFactor n_Γ I_g r t ≤ 1 := by
  rw [boundaryFactor_def]
  have hφ_nn : 0 ≤ zerothMoment I_g r t := by rw [zerothMoment_def]; exact integral_nonneg hI_nn
  have hnorm_int : Integrable (fun Ω ↦ normalizedIntensity I_g r Ω t)
      (KineticTransport.sphereMeasure 3) := by
    simp_rw [normalizedIntensity_def]
    exact hint.div_const _
  exact (boundaryFactorOp_le_integral hn
    (fun Ω ↦ normalizedIntensity_nonneg (hI_nn Ω) hφ_nn) hnorm_int).trans_eq
    (integral_normalizedIntensity_eq_one hφ)

/-- Incoming boundary half-range normal flux
`F_g^{in}(r, t) = ∫_{⟪Ω, n_Γ⟫ < 0} ⟪n_Γ, Ω⟫ I_g(r, Ω, t) dΩ`
(Section 4, line 454). -/
def inflowHalfFlux (n_Γ : EuclideanSpace ℝ (Fin 3))
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∫ Ω : KineticTransport.outgoingHemisphere n_Γ,
    ⟪n_Γ, Ω.1.1⟫_ℝ * I_g r Ω.1 t ∂(KineticTransport.outgoingMeasure n_Γ)

/-- Unfolding lemma for `inflowHalfFlux`. -/
theorem inflowHalfFlux_def (n_Γ : EuclideanSpace ℝ (Fin 3))
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    inflowHalfFlux n_Γ I_g r t =
      ∫ Ω : KineticTransport.outgoingHemisphere n_Γ,
        ⟪n_Γ, Ω.1.1⟫_ℝ * I_g r Ω.1 t ∂(KineticTransport.outgoingMeasure n_Γ) := by rfl

/-- On any boundary point where the BTE inflow boundary condition `SatisfiesBTEInflowBC` holds,
`inflowHalfFlux` of the solution `I` agrees with `inflowHalfFlux` of the prescribed incoming data
`Iin`. -/
theorem inflowHalfFlux_eq_of_satisfiesBTEInflowBC {G : ℕ}
    {I Iin : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {dGamma : Set (EuclideanSpace ℝ (Fin 3))}
    {nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {tEnd : ℝ}
    (hbc : SatisfiesBTEInflowBC I Iin dGamma nGamma tEnd)
    (g : Fin G) {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ dGamma)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) tEnd) :
    inflowHalfFlux (nGamma r) (I g) r t = inflowHalfFlux (nGamma r) (Iin g) r t := by
  rw [inflowHalfFlux_def, inflowHalfFlux_def]
  refine integral_congr_ae (ae_of_all _ fun Ω ↦ ?_)
  dsimp only
  rw [(satisfiesBTEInflowBC_iff I Iin dGamma nGamma tEnd).mp hbc g r hr Ω.1
    (KineticTransport.mem_outgoingHemisphere_iff.mp Ω.2) t ht]

/-- **Exact Miften–Larsen Boundary Identity** (Section 4, line 435):
for any nonzero outward normal `n_Γ ≠ 0`, `c ≠ 0`, integrable angular intensity `I_g(r, ·, t)`,
and nonzero zeroth moment `ϕ_g(r, t) ≠ 0`,
`⟪n_Γ, F_g(r, t)⟫ = c β_g(r, t) E_g(r, t) + 2 F_g^{in}(r, t)`. -/
theorem inner_radFlux_eq_miftenLarsen {n_Γ : EuclideanSpace ℝ (Fin 3)} (hn : n_Γ ≠ 0)
    {c : ℝ} (hc : c ≠ 0)
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hint : Integrable (fun Ω ↦ I_g r Ω t) (KineticTransport.sphereMeasure 3))
    (hφ : zerothMoment I_g r t ≠ 0) :
    ⟪n_Γ, radFlux I_g r t⟫_ℝ =
      c * boundaryFactor n_Γ I_g r t * radEnergyDensity c I_g r t +
        2 * inflowHalfFlux n_Γ I_g r t := by
  have hflux := inner_radFlux_eq_integral n_Γ hint
  have hbetaE : c * boundaryFactor n_Γ I_g r t * radEnergyDensity c I_g r t =
      ∫ Ω, |⟪n_Γ, Ω.1⟫_ℝ| * I_g r Ω t ∂(KineticTransport.sphereMeasure 3) := by
    rw [boundaryFactor_def, boundaryFactorOp_def, radEnergyDensity_eq_inv_mul_zerothMoment]
    have hpull : ∫ Ω, |⟪n_Γ, Ω.1⟫_ℝ| * normalizedIntensity I_g r Ω t
        ∂(KineticTransport.sphereMeasure 3) =
        (∫ Ω, |⟪n_Γ, Ω.1⟫_ℝ| * I_g r Ω t ∂(KineticTransport.sphereMeasure 3)) /
          zerothMoment I_g r t := by
      simp_rw [normalizedIntensity_def, ← mul_div_assoc]
      exact integral_div _ _
    rw [hpull]
    field_simp
  have hsplit_flux := KineticTransport.integral_sphere_eq_add_hemispheres hn
    (integrable_inner_mul_unitSphere3 n_Γ hint)
  have hsplit_abs := KineticTransport.integral_sphere_eq_add_hemispheres hn
    (integrable_abs_inner_mul_unitSphere3 n_Γ hint)
  have hin_eq : ∫ Ω : KineticTransport.incomingHemisphere n_Γ,
      |⟪n_Γ, Ω.1.1⟫_ℝ| * I_g r Ω.1 t ∂(KineticTransport.incomingMeasure n_Γ) =
      ∫ Ω : KineticTransport.incomingHemisphere n_Γ,
        ⟪n_Γ, Ω.1.1⟫_ℝ * I_g r Ω.1 t ∂(KineticTransport.incomingMeasure n_Γ) := by
    refine integral_congr_ae (ae_of_all _ fun Ω ↦ ?_)
    dsimp only
    have hpos : 0 < ⟪n_Γ, Ω.1.1⟫_ℝ := by
      rw [real_inner_comm]
      exact KineticTransport.mem_incomingHemisphere_iff.mp Ω.2
    rw [abs_of_pos hpos]
  have hout_eq : ∫ Ω : KineticTransport.outgoingHemisphere n_Γ,
      |⟪n_Γ, Ω.1.1⟫_ℝ| * I_g r Ω.1 t ∂(KineticTransport.outgoingMeasure n_Γ) =
      -inflowHalfFlux n_Γ I_g r t := by
    rw [inflowHalfFlux_def, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun Ω ↦ ?_)
    dsimp only
    have hneg : ⟪n_Γ, Ω.1.1⟫_ℝ < 0 := by
      rw [real_inner_comm]
      exact KineticTransport.mem_outgoingHemisphere_iff.mp Ω.2
    rw [abs_of_neg hneg, neg_mul]
  rw [hflux, hbetaE, hsplit_flux, hsplit_abs, hin_eq, hout_eq, inflowHalfFlux_def]
  ring

end MomentsAndClosures

/-! ### 2. Stage-1 multigroup LOQD equations, Fick's law, and exact angular projection -/

section MultigroupLOQD

/-- Classical PDE predicate for the Stage-1 multigroup low-order quasidiffusion (LOQD) moment
system:
- Energy balance: `∂_t E_g + ∇ · F_g + c ϰ_g(T) E_g = 4π ϰ_g(T) B_g(T)`
- Momentum balance: `(1 / c) ∂_t F_g + c ∇ · (E_g • f_g) + ϰ_g(T) F_g = 0`. -/
def SatisfiesMultigroupLOQD {G : ℕ} (c : ℝ)
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (f : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) : Prop :=
  ∀ g : Fin G, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
    deriv (fun s ↦ E g r s) t +
      spatialDiv (fun x ↦ F g x t) r +
      c * ϰ g (T r t) * E g r t =
      4 * Real.pi * ϰ g (T r t) * B g (T r t) ∧
    (1 / c) • deriv (fun s ↦ F g r s) t +
      c • tensorSpatialDiv (fun x ↦ E g x t • f g x t) r +
      ϰ g (T r t) • F g r t = 0

/-- Unfolding lemma for `SatisfiesMultigroupLOQD`. -/
theorem satisfiesMultigroupLOQD_def {G : ℕ} (c : ℝ)
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (f : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesMultigroupLOQD c E F f T ϰ B D tEnd ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        deriv (fun s ↦ E g r s) t +
          spatialDiv (fun x ↦ F g x t) r +
          c * ϰ g (T r t) * E g r t =
          4 * Real.pi * ϰ g (T r t) * B g (T r t) ∧
        (1 / c) • deriv (fun s ↦ F g r s) t +
          c • tensorSpatialDiv (fun x ↦ E g x t • f g x t) r +
          ϰ g (T r t) • F g r t = 0 := Iff.rfl

@[simp, grind =]
theorem satisfiesMultigroupLOQD_iff {G : ℕ} (c : ℝ)
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (f : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesMultigroupLOQD c E F f T ϰ B D tEnd ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        deriv (fun s ↦ E g r s) t +
          spatialDiv (fun x ↦ F g x t) r +
          c * ϰ g (T r t) * E g r t =
          4 * Real.pi * ϰ g (T r t) * B g (T r t) ∧
        (1 / c) • deriv (fun s ↦ F g r s) t +
          c • tensorSpatialDiv (fun x ↦ E g x t • f g x t) r +
          ϰ g (T r t) • F g r t = 0 := Iff.rfl

/-- Miften–Larsen boundary condition for the Stage-1 multigroup LOQD equations
(Section 4, line 435): `⟪n_Γ(r), F_g(r, t)⟫ = c β_g(r, t) E_g(r, t) + 2 F_g^{in}(r, t)` on
`∂Γ × [0, tEnd]`. -/
def SatisfiesMultigroupLOQDBC {G : ℕ} (c : ℝ)
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (β fluxIn : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ) : Prop :=
  ∀ g : Fin G, ∀ r ∈ dGamma, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
    ⟪nGamma r, F g r t⟫_ℝ = c * β g r t * E g r t + 2 * fluxIn g r t

/-- Unfolding lemma for `SatisfiesMultigroupLOQDBC`. -/
theorem satisfiesMultigroupLOQDBC_def {G : ℕ} (c : ℝ)
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (β fluxIn : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ) :
    SatisfiesMultigroupLOQDBC c E F β fluxIn dGamma nGamma tEnd ↔
      ∀ g : Fin G, ∀ r ∈ dGamma, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        ⟪nGamma r, F g r t⟫_ℝ = c * β g r t * E g r t + 2 * fluxIn g r t := Iff.rfl

@[simp, grind =]
theorem satisfiesMultigroupLOQDBC_iff {G : ℕ} (c : ℝ)
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (β fluxIn : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ) :
    SatisfiesMultigroupLOQDBC c E F β fluxIn dGamma nGamma tEnd ↔
      ∀ g : Fin G, ∀ r ∈ dGamma, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        ⟪nGamma r, F g r t⟫_ℝ = c * β g r t * E g r t + 2 * fluxIn g r t := Iff.rfl

/-- Initial condition for the Stage-1 multigroup LOQD equations (Section 4, line 450):
`E_g(r, 0) = E_g⁰(r)` and `F_g(r, 0) = F_g⁰(r)` on `D`. -/
def SatisfiesMultigroupLOQDIC {G : ℕ}
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E0 : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ)
    (F0 : Fin G → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ g : Fin G, ∀ r ∈ D, E g r 0 = E0 g r ∧ F g r 0 = F0 g r

/-- Unfolding lemma for `SatisfiesMultigroupLOQDIC`. -/
theorem satisfiesMultigroupLOQDIC_def {G : ℕ}
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E0 : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ)
    (F0 : Fin G → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesMultigroupLOQDIC E F E0 F0 D ↔
      ∀ g : Fin G, ∀ r ∈ D, E g r 0 = E0 g r ∧ F g r 0 = F0 g r := Iff.rfl

@[simp, grind =]
theorem satisfiesMultigroupLOQDIC_iff {G : ℕ}
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E0 : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ)
    (F0 : Fin G → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesMultigroupLOQDIC E F E0 F0 D ↔
      ∀ g : Fin G, ∀ r ∈ D, E g r 0 = E0 g r ∧ F g r 0 = F0 g r := Iff.rfl

/-- **Asymptotic Fick's Diffusion Law**: in the quasistatic (`∂_t F_g(r, t) = 0`) and locally
isotropic (`f_g(·, t) = (1 / 3) • I₃` near `r`) regime with `ϰ_g(T(r, t)) ≠ 0`, the multigroup
LOQD momentum equation reduces to Fick's law
`F_g(r, t) = -(c / (3 * ϰ_g(T(r, t)))) • gradient (fun x ↦ E_g x t) r`. -/
theorem ficks_law_of_quasistatic_isotropic {G : ℕ} {c : ℝ}
    {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {f : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {ϰ B : Fin G → ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))} {tEnd : ℝ}
    (hloqd : SatisfiesMultigroupLOQD c E F f T ϰ B D tEnd)
    {g : Fin G} {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) tEnd)
    (hqs : deriv (fun s ↦ F g r s) t = 0)
    (hiso : (fun x ↦ f g x t) =ᶠ[𝓝 r] fun _ ↦ (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hϰ : ϰ g (T r t) ≠ 0) :
    F g r t = -(c / (3 * ϰ g (T r t))) • gradient (fun x ↦ E g x t) r := by
  have hmbal := ((satisfiesMultigroupLOQD_iff c E F f T ϰ B D tEnd).mp hloqd g r hr t ht).2
  rw [hqs, smul_zero, zero_add] at hmbal
  have hdiv : tensorSpatialDiv (fun x ↦ E g x t • f g x t) r =
      (1 / 3 : ℝ) • gradient (fun x ↦ E g x t) r := by
    ext α
    rw [tensorSpatialDiv_ofLp, PiLp.smul_apply, smul_eq_mul]
    have hentry : ∀ β : Fin 3,
        fderiv ℝ (fun x ↦ (E g x t • f g x t) α β) r (EuclideanSpace.single β 1) =
          if α = β then (1 / 3 : ℝ) * fderiv ℝ (fun x ↦ E g x t) r (EuclideanSpace.single α 1)
          else 0 := fun β ↦ by
      have heq : (fun x ↦ (E g x t • f g x t) α β) =ᶠ[𝓝 r]
          fun x ↦ E g x t * ((1 / 3 : ℝ) * if α = β then (1 : ℝ) else 0) :=
        hiso.mono fun x hx ↦ by
          dsimp only at hx ⊢
          rw [Matrix.smul_apply, hx, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
      rw [heq.fderiv_eq]
      split_ifs with hαβ
      · subst hαβ
        have hmul : (fun x ↦ E g x t * ((1 / 3 : ℝ) * 1)) =
            (1 / 3 : ℝ) • fun x ↦ E g x t := by ext x; simp [smul_eq_mul, mul_comm]
        rw [hmul, fderiv_const_smul_field]
        simp [smul_eq_mul]
      · simp
    simp_rw [hentry]
    rw [Finset.sum_ite_eq Finset.univ α]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hgrad : (gradient (fun x ↦ E g x t) r).ofLp α =
        fderiv ℝ (fun x ↦ E g x t) r (EuclideanSpace.single α 1) := by
      have hd := DFunLike.congr_fun
        (toDual_gradient (𝕜 := ℝ) (f := fun x ↦ E g x t) (x := r)) (EuclideanSpace.single α 1)
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right] at hd
      simpa only [starRingEnd_apply, star_trivial, one_mul] using hd
    rw [hgrad]
  rw [hdiv, smul_smul] at hmbal
  ext α
  have hα := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp α) hmbal
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hα ⊢
  field_simp at hα ⊢
  linarith

private lemma exists_ball_norm_le_of_continuousAt_compact
    {X : Type*} [PseudoMetricSpace X] {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E : Type*} [SeminormedAddCommGroup E] {F : X × K → E} {x₀ : X}
    (hF : ∀ k : K, ContinuousAt F (x₀, k)) :
    ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Metric.ball x₀ δ, ∀ k : K, ‖F (x, k)‖ ≤ M := by
  have hnhds : ∀ k : K,
      ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 k, U ×ˢ V ⊆ {p : X × K | ‖F p‖ < ‖F (x₀, k)‖ + 1} := fun k ↦ by
    have hmem : {p : X × K | ‖F p‖ < ‖F (x₀, k)‖ + 1} ∈ 𝓝 (x₀, k) :=
      (hF k).norm (Iio_mem_nhds (lt_add_one _))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    exact hmem
  choose U hU V hV hUV using hnhds
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover V hV
  have hU_inter : (⋂ k ∈ t, U k) ∈ 𝓝 x₀ := by
    clear ht
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact Filter.inter_mem (hU a) ih
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_inter
  refine ⟨δ, hδ, ∑ k ∈ t, (‖F (x₀, k)‖ + 1),
    Finset.sum_nonneg fun k _ ↦ by positivity, fun x hx k ↦ ?_⟩
  have hk : k ∈ ⋃ i ∈ t, V i := by rw [ht]; exact Set.mem_univ k
  rcases Set.mem_iUnion₂.mp hk with ⟨i, hi, hki⟩
  have hxi : x ∈ U i := Set.mem_iInter₂.mp (hball hx) i hi
  have hlt : ‖F (x, k)‖ < ‖F (x₀, i)‖ + 1 := hUV i ⟨hxi, hki⟩
  exact hlt.le.trans (Finset.single_le_sum (f := fun j ↦ ‖F (x₀, j)‖ + 1)
    (fun j _ ↦ by positivity) hi)

private lemma hasDerivAt_integral_unitSphere3
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → KineticTransport.UnitSphere 3 → E} {t : ℝ}
    (hf_cont : ∀ᶠ s in 𝓝 t, Continuous (f s))
    (hf_deriv : ∀ᶠ s in 𝓝 t, ∀ Ω, HasDerivAt (fun τ ↦ f τ Ω) (f' s Ω) s)
    (hdf_cont : ∀ Ω,
      ContinuousAt (fun p : ℝ × KineticTransport.UnitSphere 3 ↦ f' p.1 p.2) (t, Ω)) :
    HasDerivAt (fun s ↦ ∫ Ω, f s Ω ∂(KineticTransport.sphereMeasure 3))
      (∫ Ω, f' t Ω ∂(KineticTransport.sphereMeasure 3)) t := by
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (hf_cont.and hf_deriv)
  obtain ⟨δ₂, hδ₂, M, _, hM⟩ := exists_ball_norm_le_of_continuousAt_compact hdf_cont
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hf_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) (KineticTransport.sphereMeasure 3) :=
    hf_cont.mono fun _ hs ↦ hs.aestronglyMeasurable
  have hf_int : Integrable (f t) (KineticTransport.sphereMeasure 3) :=
    integrable_of_continuous_unitSphere3 (hf_cont.self_of_nhds)
  have hdf_t_cont : Continuous (f' t) :=
    continuous_iff_continuousAt.mpr fun Ω ↦
      (hdf_cont Ω).comp (Continuous.prodMk_right t).continuousAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := f') (Metric.ball_mem_nhds t hδ)
    hf_meas hf_int hdf_t_cont.aestronglyMeasurable
    (bound := fun _ ↦ M) ?_ (integrable_const M) ?_).2
  · exact ae_of_all _ fun Ω s hs ↦
      hM s (Metric.ball_subset_ball (min_le_right _ _) hs) Ω
  · refine ae_of_all _ fun Ω s hs ↦ ?_
    have hd : dist s t < δ₁ := (Metric.mem_ball.mp hs).trans_le (min_le_left _ _)
    exact (hball₁ hd).2 Ω

private lemma hasFDerivAt_integral_unitSphere3
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → E}
    {f' : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] E)}
    {r : EuclideanSpace ℝ (Fin 3)}
    (hf_cont : ∀ᶠ x in 𝓝 r, Continuous (f x))
    (hf_deriv : ∀ᶠ x in 𝓝 r, ∀ Ω, HasFDerivAt (fun y ↦ f y Ω) (f' x Ω) x)
    (hdf_cont : ∀ Ω,
      ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦ f' p.1 p.2)
        (r, Ω)) :
    HasFDerivAt (fun x ↦ ∫ Ω, f x Ω ∂(KineticTransport.sphereMeasure 3))
      (∫ Ω, f' r Ω ∂(KineticTransport.sphereMeasure 3)) r := by
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (hf_cont.and hf_deriv)
  obtain ⟨δ₂, hδ₂, M, _, hM⟩ := exists_ball_norm_le_of_continuousAt_compact hdf_cont
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hf_meas : ∀ᶠ x in 𝓝 r, AEStronglyMeasurable (f x) (KineticTransport.sphereMeasure 3) :=
    hf_cont.mono fun _ hx ↦ hx.aestronglyMeasurable
  have hf_int : Integrable (f r) (KineticTransport.sphereMeasure 3) :=
    integrable_of_continuous_unitSphere3 (hf_cont.self_of_nhds)
  have hdf_r_cont : Continuous (f' r) :=
    continuous_iff_continuousAt.mpr fun Ω ↦
      (hdf_cont Ω).comp (Continuous.prodMk_right r).continuousAt
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := f') (Metric.ball_mem_nhds r hδ)
    hf_meas hf_int hdf_r_cont.aestronglyMeasurable
    (bound := fun _ ↦ M) ?_ (integrable_const M) ?_
  · exact ae_of_all _ fun Ω x hx ↦
      hM x (Metric.ball_subset_ball (min_le_right _ _) hx) Ω
  · refine ae_of_all _ fun Ω x hx ↦ ?_
    have hd : dist x r < δ₁ := (Metric.mem_ball.mp hx).trans_le (min_le_left _ _)
    exact (hball₁ hd).2 Ω

private lemma fderiv_integral_weight_mul_unitSphere3
    {w : KineticTransport.UnitSphere 3 → ℝ} (hw : Continuous w)
    {u : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)}
    (hu_cont : ∀ᶠ x in 𝓝 r, Continuous (fun Ω ↦ u x Ω))
    (hu_diff : ∀ᶠ x in 𝓝 r, ∀ Ω, DifferentiableAt ℝ (fun y ↦ u y Ω) x)
    (hdu_cont : ∀ Ω, ContinuousAt
      (fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
        fderiv ℝ (fun y ↦ u y p.2) p.1) (r, Ω))
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun x ↦ ∫ Ω, w Ω * u x Ω ∂(KineticTransport.sphereMeasure 3)) r v =
      ∫ Ω, w Ω * fderiv ℝ (fun y ↦ u y Ω) r v ∂(KineticTransport.sphereMeasure 3) := by
  have hfw : HasFDerivAt
      (fun x ↦ ∫ Ω, w Ω * u x Ω ∂(KineticTransport.sphereMeasure 3))
      (∫ Ω, w Ω • fderiv ℝ (fun y ↦ u y Ω) r ∂(KineticTransport.sphereMeasure 3)) r :=
    hasFDerivAt_integral_unitSphere3
      (f' := fun x Ω ↦ w Ω • fderiv ℝ (fun y ↦ u y Ω) x)
      (hu_cont.mono fun _ hx ↦ hw.mul hx)
      (hu_diff.mono fun _ hx Ω ↦ (hx Ω).hasFDerivAt.const_mul (w Ω))
      (fun Ω ↦ (hw.comp continuous_snd).continuousAt.smul (hdu_cont Ω))
  rw [hfw.fderiv]
  let ev : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hdu_r : Continuous (fun Ω ↦ fderiv ℝ (fun y ↦ u y Ω) r) :=
    continuous_iff_continuousAt.mpr fun Ω ↦
      (hdu_cont Ω).comp (Continuous.prodMk_right r).continuousAt
  have hint : Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ w Ω • fderiv ℝ (fun y ↦ u y Ω) r)
      (KineticTransport.sphereMeasure 3) :=
    integrable_of_continuous_unitSphere3 (f := fun Ω ↦ w Ω • fderiv ℝ (fun y ↦ u y Ω) r)
      (hw.smul hdu_r)
  change ev (∫ Ω, w Ω • fderiv ℝ (fun y ↦ u y Ω) r ∂(KineticTransport.sphereMeasure 3)) = _
  rw [← ev.integral_comp_comm hint]
  exact integral_congr_ae (ae_of_all _ fun Ω ↦ by dsimp [ev]; simp [smul_eq_mul])

/-- **Exact Stage-1 Multigroup LOQD Derivation**: any classical solution `I` of
`SatisfiesMultigroupBTE` with `c ≠ 0`, non-vanishing zeroth angular moment
`zerothMoment (I g) r t ≠ 0`, and locally continuous first partial derivatives in time and space
satisfies `SatisfiesMultigroupLOQD` with exact Eddington tensor closure `eddingtonTensor (I g)`. -/
theorem satisfiesMultigroupLOQD_of_satisfiesMultigroupBTE {G : ℕ} {c : ℝ} (hc : c ≠ 0)
    {I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {ϰ B : Fin G → ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))} {tEnd : ℝ}
    (hbte : SatisfiesMultigroupBTE c I T ϰ B D tEnd)
    (hφ : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, zerothMoment (I g) r t ≠ 0)
    (hI_cont_t : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      ∀ᶠ s in 𝓝 t, Continuous (fun Ω ↦ I g r Ω s))
    (hI_diff_t : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      ∀ᶠ s in 𝓝 t, ∀ Ω, DifferentiableAt ℝ (fun τ ↦ I g r Ω τ) s)
    (hdt_cont : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, ∀ Ω,
      ContinuousAt (fun p : ℝ × KineticTransport.UnitSphere 3 ↦ deriv (fun τ ↦ I g r p.2 τ) p.1)
        (t, Ω))
    (hI_cont_r : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      ∀ᶠ x in 𝓝 r, Continuous (fun Ω ↦ I g x Ω t))
    (hI_diff_r : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      ∀ᶠ x in 𝓝 r, ∀ Ω, DifferentiableAt ℝ (fun y ↦ I g y Ω t) x)
    (hdr_cont : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, ∀ Ω,
      ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
          fderiv ℝ (fun y ↦ I g y p.2 t) p.1)
        (r, Ω)) :
    SatisfiesMultigroupLOQD c
      (fun g ↦ radEnergyDensity c (I g))
      (fun g ↦ radFlux (I g))
      (fun g ↦ eddingtonTensor (I g))
      T ϰ B D tEnd := by
  rw [satisfiesMultigroupLOQD_iff]
  intro g r hr t ht
  have hI_rt_cont : Continuous (fun Ω ↦ I g r Ω t) := (hI_cont_t g r hr t ht).self_of_nhds
  have hI_rt_int : Integrable (fun Ω ↦ I g r Ω t) (KineticTransport.sphereMeasure 3) :=
    integrable_of_continuous_unitSphere3 hI_rt_cont
  have hdt_rt_cont : Continuous (fun Ω ↦ deriv (fun τ ↦ I g r Ω τ) t) :=
    continuous_iff_continuousAt.mpr fun Ω ↦
      (hdt_cont g r hr t ht Ω).comp (Continuous.prodMk_right t).continuousAt
  have hdt_rt_int : Integrable (fun Ω ↦ deriv (fun τ ↦ I g r Ω τ) t)
      (KineticTransport.sphereMeasure 3) :=
    integrable_of_continuous_unitSphere3 hdt_rt_cont
  have hdr_rt_cont : Continuous (fun Ω ↦ fderiv ℝ (fun y ↦ I g y Ω t) r) :=
    continuous_iff_continuousAt.mpr fun Ω ↦
      (hdr_cont g r hr t ht Ω).comp (Continuous.prodMk_right r).continuousAt
  have hadv_cont : Continuous (fun Ω ↦ advectiveDeriv (fun y ↦ I g y Ω t) r Ω) := by
    simpa only [advectiveDeriv_def] using Continuous.clm_apply hdr_rt_cont continuous_subtype_val
  have hadv_int : Integrable (fun Ω ↦ advectiveDeriv (fun y ↦ I g y Ω t) r Ω)
      (KineticTransport.sphereMeasure 3) :=
    integrable_of_continuous_unitSphere3 hadv_cont
  have hφ_fderiv : HasFDerivAt (fun x ↦ zerothMoment (I g) x t)
      (∫ Ω, fderiv ℝ (fun y ↦ I g y Ω t) r ∂(KineticTransport.sphereMeasure 3)) r := by
    simpa only [zerothMoment_def] using hasFDerivAt_integral_unitSphere3
      (f' := fun x Ω ↦ fderiv ℝ (fun y ↦ I g y Ω t) x)
      (hI_cont_r g r hr t ht)
      ((hI_diff_r g r hr t ht).mono fun _ hx Ω ↦ (hx Ω).hasFDerivAt)
      (hdr_cont g r hr t ht)
  have hφ_nhds : ∀ᶠ x in 𝓝 r, zerothMoment (I g) x t ≠ 0 :=
    hφ_fderiv.continuousAt.eventually_ne (hφ g r hr t ht)
  constructor
  · have hE_deriv : deriv (fun s ↦ radEnergyDensity c (I g) r s) t =
        ∫ Ω, (1 / c) * deriv (fun τ ↦ I g r Ω τ) t ∂(KineticTransport.sphereMeasure 3) := by
      have hd := (hasDerivAt_integral_unitSphere3
        (f' := fun s Ω ↦ deriv (fun τ ↦ I g r Ω τ) s)
        (hI_cont_t g r hr t ht)
        ((hI_diff_t g r hr t ht).mono fun _ hs Ω ↦ (hs Ω).hasDerivAt)
        (hdt_cont g r hr t ht)).const_mul (1 / c)
      have hfun : (fun s ↦ (1 / c) * ∫ Ω, I g r Ω s ∂(KineticTransport.sphereMeasure 3)) =
          fun s ↦ radEnergyDensity c (I g) r s := by rfl
      rw [← hfun, hd.deriv, integral_const_mul]
    have hF_div : spatialDiv (fun x ↦ radFlux (I g) x t) r =
        ∫ Ω, advectiveDeriv (fun x ↦ I g x Ω t) r Ω ∂(KineticTransport.sphereMeasure 3) := by
      rw [spatialDiv_def]
      have hcoord : ∀ γ : Fin 3,
          fderiv ℝ (fun x ↦ (radFlux (I g) x t).ofLp γ) r (EuclideanSpace.single γ 1) =
            ∫ Ω, Ω.1.ofLp γ * fderiv ℝ (fun y ↦ I g y Ω t) r (EuclideanSpace.single γ 1)
              ∂(KineticTransport.sphereMeasure 3) := fun γ ↦ by
        have heq : (fun x ↦ (radFlux (I g) x t).ofLp γ) =ᶠ[𝓝 r]
            fun x ↦ ∫ Ω, Ω.1.ofLp γ * I g x Ω t ∂(KineticTransport.sphereMeasure 3) :=
          (hI_cont_r g r hr t ht).mono fun x hx ↦
            radFlux_ofLp (integrable_of_continuous_unitSphere3 hx) γ
        rw [heq.fderiv_eq]
        exact fderiv_integral_weight_mul_unitSphere3 (continuous_coord_unitSphere3 γ)
          (hI_cont_r g r hr t ht) (hI_diff_r g r hr t ht) (hdr_cont g r hr t ht)
          (EuclideanSpace.single γ 1)
      simp_rw [hcoord]
      rw [← integral_finsetSum Finset.univ fun γ _ ↦
        integrable_coord_mul_unitSphere3
          (integrable_of_continuous_unitSphere3
            (Continuous.clm_apply hdr_rt_cont continuous_const)) γ]
      refine integral_congr_ae (ae_of_all _ fun Ω ↦ ?_)
      dsimp only
      exact (advectiveDeriv_eq_sum_coord Ω).symm
    have hE_abs : c * ϰ g (T r t) * radEnergyDensity c (I g) r t =
        ∫ Ω, ϰ g (T r t) * I g r Ω t ∂(KineticTransport.sphereMeasure 3) := by
      rw [radEnergyDensity_def]
      have hcancel : c * ϰ g (T r t) * ((1 / c) * ∫ Ω, I g r Ω t
          ∂(KineticTransport.sphereMeasure 3)) =
          ϰ g (T r t) * ∫ Ω, I g r Ω t ∂(KineticTransport.sphereMeasure 3) := by
        field_simp
      rw [hcancel, integral_const_mul]
    rw [hE_deriv, hF_div, hE_abs,
      ← integral_add (hdt_rt_int.const_mul (1 / c)) hadv_int,
      ← integral_add ((hdt_rt_int.const_mul (1 / c)).fun_add hadv_int)
        (hI_rt_int.const_mul (ϰ g (T r t)))]
    have hbte_int : ∫ Ω, ((1 / c) * deriv (fun τ ↦ I g r Ω τ) t +
        advectiveDeriv (fun x ↦ I g x Ω t) r Ω + ϰ g (T r t) * I g r Ω t)
        ∂(KineticTransport.sphereMeasure 3) =
        ∫ _ : KineticTransport.UnitSphere 3, ϰ g (T r t) * B g (T r t)
          ∂(KineticTransport.sphereMeasure 3) :=
      integral_congr_ae (ae_of_all _ fun Ω ↦
        (satisfiesMultigroupBTE_iff c I T ϰ B D tEnd).mp hbte g r hr Ω t ht)
    rw [hbte_int, integral_const, smul_eq_mul, sphereMeasure_three_univ_real]
    ring
  · have hF_deriv : deriv (fun s ↦ radFlux (I g) r s) t =
        ∫ Ω, deriv (fun τ ↦ I g r Ω τ) t • Ω.1 ∂(KineticTransport.sphereMeasure 3) := by
      have hd : HasDerivAt (fun s ↦ ∫ Ω, I g r Ω s • Ω.1 ∂(KineticTransport.sphereMeasure 3))
          (∫ Ω, deriv (fun τ ↦ I g r Ω τ) t • Ω.1 ∂(KineticTransport.sphereMeasure 3)) t :=
        hasDerivAt_integral_unitSphere3
          (f := fun s Ω ↦ I g r Ω s • Ω.1)
          (f' := fun s Ω ↦ deriv (fun τ ↦ I g r Ω τ) s • Ω.1)
          ((hI_cont_t g r hr t ht).mono fun _ hs ↦ hs.smul continuous_subtype_val)
          ((hI_diff_t g r hr t ht).mono fun _ hs Ω ↦ (hs Ω).hasDerivAt.smul_const Ω.1)
          (fun Ω ↦ (hdt_cont g r hr t ht Ω).smul
            (continuous_subtype_val.comp continuous_snd).continuousAt)
      have hfun : (fun s ↦ ∫ Ω, I g r Ω s • Ω.1 ∂(KineticTransport.sphereMeasure 3)) =
          fun s ↦ radFlux (I g) r s := by rfl
      rw [← hfun, hd.deriv]
    ext α
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    have hterm1 : (1 / c) * (deriv (fun s ↦ radFlux (I g) r s) t).ofLp α =
        ∫ Ω, Ω.1.ofLp α * ((1 / c) * deriv (fun τ ↦ I g r Ω τ) t)
          ∂(KineticTransport.sphereMeasure 3) := by
      let Lα : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) α
      rw [hF_deriv]
      have hcomm := Lα.integral_comp_comm (integrable_smul_unitSphere3 hdt_rt_int)
      change (1 / c) * Lα (∫ Ω, deriv (fun τ ↦ I g r Ω τ) t • Ω.1
        ∂(KineticTransport.sphereMeasure 3)) = _
      rw [← hcomm, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun Ω ↦ by dsimp [Lα]; ring)
    have hterm2 : c * (tensorSpatialDiv
        (fun x ↦ radEnergyDensity c (I g) x t • eddingtonTensor (I g) x t) r).ofLp α =
        ∫ Ω, Ω.1.ofLp α * advectiveDeriv (fun x ↦ I g x Ω t) r Ω
          ∂(KineticTransport.sphereMeasure 3) := by
      rw [tensorSpatialDiv_ofLp, Finset.mul_sum]
      have hβ : ∀ β : Fin 3,
          c * fderiv ℝ (fun x ↦ (radEnergyDensity c (I g) x t • eddingtonTensor (I g) x t) α β)
            r (EuclideanSpace.single β 1) =
          ∫ Ω, Ω.1.ofLp α * Ω.1.ofLp β *
            fderiv ℝ (fun y ↦ I g y Ω t) r (EuclideanSpace.single β 1)
            ∂(KineticTransport.sphereMeasure 3) := fun β ↦ by
        have heq : (fun x ↦ (radEnergyDensity c (I g) x t • eddingtonTensor (I g) x t) α β) =ᶠ[𝓝 r]
            fun x ↦ (1 / c) * eddingtonOp (fun Ω ↦ I g x Ω t) α β :=
          hφ_nhds.mono fun x hx ↦ by
            dsimp only
            rw [radEnergyDensity_smul_eddingtonTensor hx, Matrix.smul_apply, smul_eq_mul]
        rw [heq.fderiv_eq]
        have hconst_smul : (fun x ↦ (1 / c) * eddingtonOp (fun Ω ↦ I g x Ω t) α β) =
            (1 / c) • fun x ↦ ∫ Ω, (Ω.1.ofLp α * Ω.1.ofLp β) * I g x Ω t
              ∂(KineticTransport.sphereMeasure 3) := by rfl
        rw [hconst_smul, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul,
          ← mul_assoc, mul_one_div_cancel hc, one_mul]
        exact fderiv_integral_weight_mul_unitSphere3
          ((continuous_coord_unitSphere3 α).mul (continuous_coord_unitSphere3 β))
          (hI_cont_r g r hr t ht) (hI_diff_r g r hr t ht) (hdr_cont g r hr t ht)
          (EuclideanSpace.single β 1)
      simp_rw [hβ]
      rw [← integral_finsetSum Finset.univ fun β _ ↦
        integrable_coord_coord_mul_unitSphere3
          (integrable_of_continuous_unitSphere3
            (Continuous.clm_apply hdr_rt_cont continuous_const)) α β]
      refine integral_congr_ae (ae_of_all _ fun Ω ↦ ?_)
      dsimp only
      rw [advectiveDeriv_eq_sum_coord Ω, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm3 : ϰ g (T r t) * (radFlux (I g) r t).ofLp α =
        ∫ Ω, Ω.1.ofLp α * (ϰ g (T r t) * I g r Ω t) ∂(KineticTransport.sphereMeasure 3) := by
      rw [radFlux_ofLp hI_rt_int α, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have hint1 : Integrable
        (fun Ω : KineticTransport.UnitSphere 3 ↦
          Ω.1.ofLp α * ((1 / c) * deriv (fun τ ↦ I g r Ω τ) t))
        (KineticTransport.sphereMeasure 3) :=
      integrable_coord_mul_unitSphere3 (hdt_rt_int.const_mul (1 / c)) α
    have hint2 : Integrable
        (fun Ω : KineticTransport.UnitSphere 3 ↦
          Ω.1.ofLp α * advectiveDeriv (fun x ↦ I g x Ω t) r Ω)
        (KineticTransport.sphereMeasure 3) :=
      integrable_coord_mul_unitSphere3 hadv_int α
    have hint3 : Integrable
        (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp α * (ϰ g (T r t) * I g r Ω t))
        (KineticTransport.sphereMeasure 3) :=
      integrable_coord_mul_unitSphere3 (hI_rt_int.const_mul (ϰ g (T r t))) α
    rw [hterm1, hterm2, hterm3, ← integral_add hint1 hint2,
      ← integral_add (hint1.fun_add hint2) hint3]
    have hbte_α : ∫ Ω, (Ω.1.ofLp α * ((1 / c) * deriv (fun τ ↦ I g r Ω τ) t) +
        Ω.1.ofLp α * advectiveDeriv (fun x ↦ I g x Ω t) r Ω +
        Ω.1.ofLp α * (ϰ g (T r t) * I g r Ω t)) ∂(KineticTransport.sphereMeasure 3) =
        ∫ Ω, Ω.1.ofLp α * (ϰ g (T r t) * B g (T r t))
          ∂(KineticTransport.sphereMeasure 3) := by
      refine integral_congr_ae (ae_of_all _ fun Ω ↦ ?_)
      dsimp only
      have h := (satisfiesMultigroupBTE_iff c I T ϰ B D tEnd).mp hbte g r hr Ω t ht
      calc Ω.1.ofLp α * ((1 / c) * deriv (fun τ ↦ I g r Ω τ) t) +
            Ω.1.ofLp α * advectiveDeriv (fun x ↦ I g x Ω t) r Ω +
            Ω.1.ofLp α * (ϰ g (T r t) * I g r Ω t)
          = Ω.1.ofLp α * ((1 / c) * deriv (fun τ ↦ I g r Ω τ) t +
              advectiveDeriv (fun x ↦ I g x Ω t) r Ω + ϰ g (T r t) * I g r Ω t) := by ring
        _ = Ω.1.ofLp α * (ϰ g (T r t) * B g (T r t)) := by rw [h]
    rw [hbte_α, integral_mul_const, KineticTransport.integral_sphere_coord_eq_zero α, zero_mul]

/-- Exact derivation of `SatisfiesMultigroupLOQDBC` from `SatisfiesBTEInflowBC` via the
Miften–Larsen identity. -/
theorem satisfiesMultigroupLOQDBC_of_miftenLarsen {G : ℕ} {c : ℝ} (hc : c ≠ 0)
    {I Iin : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {dGamma : Set (EuclideanSpace ℝ (Fin 3))}
    {nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {tEnd : ℝ}
    (hbc : SatisfiesBTEInflowBC I Iin dGamma nGamma tEnd)
    (hn : ∀ r ∈ dGamma, nGamma r ≠ 0)
    (hint : ∀ g, ∀ r ∈ dGamma, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      Integrable (fun Ω ↦ I g r Ω t) (KineticTransport.sphereMeasure 3))
    (hφ : ∀ g, ∀ r ∈ dGamma, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, zerothMoment (I g) r t ≠ 0) :
    SatisfiesMultigroupLOQDBC c
      (fun g ↦ radEnergyDensity c (I g))
      (fun g ↦ radFlux (I g))
      (fun g r t ↦ boundaryFactor (nGamma r) (I g) r t)
      (fun g r t ↦ inflowHalfFlux (nGamma r) (Iin g) r t)
      dGamma nGamma tEnd := by
  rw [satisfiesMultigroupLOQDBC_iff]
  intro g r hr t ht
  rw [← inflowHalfFlux_eq_of_satisfiesBTEInflowBC hbc g hr ht]
  exact inner_radFlux_eq_miftenLarsen (hn r hr) hc (hint g r hr t ht) (hφ g r hr t ht)

/-- Exact derivation of `SatisfiesMultigroupLOQDIC` from `SatisfiesBTEIC`. -/
theorem satisfiesMultigroupLOQDIC_of_satisfiesBTEIC {G : ℕ} (c : ℝ)
    {I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {I0 : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hic : SatisfiesBTEIC I I0 D) :
    SatisfiesMultigroupLOQDIC
      (fun g ↦ radEnergyDensity c (I g))
      (fun g ↦ radFlux (I g))
      (fun g r ↦ (1 / c) * ∫ Ω, I0 g r Ω ∂(KineticTransport.sphereMeasure 3))
      (fun g r ↦ ∫ Ω, I0 g r Ω • Ω.1 ∂(KineticTransport.sphereMeasure 3))
      D := by
  rw [satisfiesMultigroupLOQDIC_iff]
  intro g r hr
  have hfun : ∀ Ω, I g r Ω 0 = I0 g r Ω :=
    fun Ω ↦ (satisfiesBTEIC_iff I I0 D).mp hic g r hr Ω
  simp [radEnergyDensity_def, radFlux_def, hfun]

/-- Time differentiability of `radEnergyDensity` under locally continuous angular time
derivatives. -/
theorem differentiableAt_radEnergyDensity_time (c : ℝ)
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hI_cont_t : ∀ᶠ s in 𝓝 t, Continuous (fun Ω ↦ I_g r Ω s))
    (hI_diff_t : ∀ᶠ s in 𝓝 t, ∀ Ω, DifferentiableAt ℝ (fun τ ↦ I_g r Ω τ) s)
    (hdt_cont : ∀ Ω,
      ContinuousAt (fun p : ℝ × KineticTransport.UnitSphere 3 ↦ deriv (fun τ ↦ I_g r p.2 τ) p.1)
        (t, Ω)) :
    DifferentiableAt ℝ (fun s ↦ radEnergyDensity c I_g r s) t :=
  ((hasDerivAt_integral_unitSphere3
    (f' := fun s Ω ↦ deriv (fun τ ↦ I_g r Ω τ) s)
    hI_cont_t (hI_diff_t.mono fun _ hs Ω ↦ (hs Ω).hasDerivAt) hdt_cont).const_mul
    (1 / c)).differentiableAt

/-- Time differentiability of `radFlux` under locally continuous angular time derivatives. -/
theorem differentiableAt_radFlux_time
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hI_cont_t : ∀ᶠ s in 𝓝 t, Continuous (fun Ω ↦ I_g r Ω s))
    (hI_diff_t : ∀ᶠ s in 𝓝 t, ∀ Ω, DifferentiableAt ℝ (fun τ ↦ I_g r Ω τ) s)
    (hdt_cont : ∀ Ω,
      ContinuousAt (fun p : ℝ × KineticTransport.UnitSphere 3 ↦ deriv (fun τ ↦ I_g r p.2 τ) p.1)
        (t, Ω)) :
    DifferentiableAt ℝ (fun s ↦ radFlux I_g r s) t :=
  (hasDerivAt_integral_unitSphere3
    (f := fun s Ω ↦ I_g r Ω s • Ω.1)
    (f' := fun s Ω ↦ deriv (fun τ ↦ I_g r Ω τ) s • Ω.1)
    (hI_cont_t.mono fun _ hs ↦ hs.smul continuous_subtype_val)
    (hI_diff_t.mono fun _ hs Ω ↦ (hs Ω).hasDerivAt.smul_const Ω.1)
    (fun Ω ↦ (hdt_cont Ω).smul
      (continuous_subtype_val.comp continuous_snd).continuousAt)).differentiableAt

/-- Spatial continuity of `radEnergyDensity` under locally continuous spatial Fréchet
derivatives. -/
theorem continuousAt_radEnergyDensity_space (c : ℝ)
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hI_cont_r : ∀ᶠ x in 𝓝 r, Continuous (fun Ω ↦ I_g x Ω t))
    (hI_diff_r : ∀ᶠ x in 𝓝 r, ∀ Ω, DifferentiableAt ℝ (fun y ↦ I_g y Ω t) x)
    (hdr_cont : ∀ Ω,
      ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
          fderiv ℝ (fun y ↦ I_g y p.2 t) p.1)
        (r, Ω)) :
    ContinuousAt (fun x ↦ radEnergyDensity c I_g x t) r :=
  ((hasFDerivAt_integral_unitSphere3
    (f' := fun x Ω ↦ fderiv ℝ (fun y ↦ I_g y Ω t) x)
    hI_cont_r (hI_diff_r.mono fun _ hx Ω ↦ (hx Ω).hasFDerivAt) hdr_cont).const_mul
    (1 / c)).continuousAt

/-- Spatial differentiability of `radFlux` under locally continuous spatial Fréchet
derivatives. -/
theorem differentiableAt_radFlux_space
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hI_cont_r : ∀ᶠ x in 𝓝 r, Continuous (fun Ω ↦ I_g x Ω t))
    (hI_diff_r : ∀ᶠ x in 𝓝 r, ∀ Ω, DifferentiableAt ℝ (fun y ↦ I_g y Ω t) x)
    (hdr_cont : ∀ Ω,
      ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
          fderiv ℝ (fun y ↦ I_g y p.2 t) p.1)
        (r, Ω)) :
    DifferentiableAt ℝ (fun x ↦ radFlux I_g x t) r := by
  have hcoord : ∀ γ : Fin 3, DifferentiableAt ℝ (fun x ↦ (radFlux I_g x t).ofLp γ) r := fun γ ↦ by
    have heq : (fun x ↦ (radFlux I_g x t).ofLp γ) =ᶠ[𝓝 r]
        fun x ↦ ∫ Ω, Ω.1.ofLp γ * I_g x Ω t ∂(KineticTransport.sphereMeasure 3) :=
      hI_cont_r.mono fun x hx ↦ radFlux_ofLp (integrable_of_continuous_unitSphere3 hx) γ
    have hf : DifferentiableAt ℝ
        (fun x ↦ ∫ Ω, Ω.1.ofLp γ * I_g x Ω t ∂(KineticTransport.sphereMeasure 3)) r :=
      (hasFDerivAt_integral_unitSphere3
        (f' := fun x Ω ↦ Ω.1.ofLp γ • fderiv ℝ (fun y ↦ I_g y Ω t) x)
        (hI_cont_r.mono fun _ hx ↦ (continuous_coord_unitSphere3 γ).mul hx)
        (hI_diff_r.mono fun _ hx Ω ↦ (hx Ω).hasFDerivAt.const_mul (Ω.1.ofLp γ))
        (fun Ω ↦ ((continuous_coord_unitSphere3 γ).comp continuous_snd).continuousAt.smul
          (hdr_cont Ω))).differentiableAt
    exact hf.congr_of_eventuallyEq heq
  have hsum : (fun x ↦ radFlux I_g x t) =
      fun x ↦ ∑ γ : Fin 3, (radFlux I_g x t).ofLp γ • EuclideanSpace.single γ (1 : ℝ) := by
    ext x γ
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact DifferentiableAt.fun_sum fun γ _ ↦ (hcoord γ).smul_const _

/-- Spatial differentiability of each entry `x ↦ E_g(x, t) * f_g(x, t) α β` of the radiation
pressure tensor when `zerothMoment I_g r t ≠ 0`. -/
theorem differentiableAt_radPressureEntry_space (c : ℝ)
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hφ : zerothMoment I_g r t ≠ 0)
    (hI_cont_r : ∀ᶠ x in 𝓝 r, Continuous (fun Ω ↦ I_g x Ω t))
    (hI_diff_r : ∀ᶠ x in 𝓝 r, ∀ Ω, DifferentiableAt ℝ (fun y ↦ I_g y Ω t) x)
    (hdr_cont : ∀ Ω,
      ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
          fderiv ℝ (fun y ↦ I_g y p.2 t) p.1)
        (r, Ω))
    (α β : Fin 3) :
    DifferentiableAt ℝ
      (fun x ↦ radEnergyDensity c I_g x t * eddingtonTensor I_g x t α β) r := by
  have hφ_cont : ContinuousAt (fun x ↦ zerothMoment I_g x t) r := by
    simpa only [zerothMoment_def] using (hasFDerivAt_integral_unitSphere3
      (f' := fun x Ω ↦ fderiv ℝ (fun y ↦ I_g y Ω t) x)
      hI_cont_r (hI_diff_r.mono fun _ hx Ω ↦ (hx Ω).hasFDerivAt) hdr_cont).continuousAt
  have heq : (fun x ↦ radEnergyDensity c I_g x t * eddingtonTensor I_g x t α β) =ᶠ[𝓝 r]
      fun x ↦ (1 / c) * ∫ Ω, (Ω.1.ofLp α * Ω.1.ofLp β) * I_g x Ω t
        ∂(KineticTransport.sphereMeasure 3) :=
    (hφ_cont.eventually_ne hφ).mono fun x hx ↦ by
      dsimp only
      have hm := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M α β)
        (radEnergyDensity_smul_eddingtonTensor (c := c) hx)
      simpa only [Matrix.smul_apply, smul_eq_mul, eddingtonOp_apply] using hm
  have hf : DifferentiableAt ℝ
      (fun x ↦ (1 / c) * ∫ Ω, (Ω.1.ofLp α * Ω.1.ofLp β) * I_g x Ω t
        ∂(KineticTransport.sphereMeasure 3)) r :=
    ((hasFDerivAt_integral_unitSphere3
      (f' := fun x Ω ↦ (Ω.1.ofLp α * Ω.1.ofLp β) • fderiv ℝ (fun y ↦ I_g y Ω t) x)
      (hI_cont_r.mono fun _ hx ↦
        ((continuous_coord_unitSphere3 α).mul (continuous_coord_unitSphere3 β)).mul hx)
      (hI_diff_r.mono fun _ hx Ω ↦
        (hx Ω).hasFDerivAt.const_mul (Ω.1.ofLp α * Ω.1.ofLp β))
      (fun Ω ↦ (((continuous_coord_unitSphere3 α).mul (continuous_coord_unitSphere3 β)).comp
        continuous_snd).continuousAt.smul (hdr_cont Ω))).const_mul (1 / c)).differentiableAt
  exact hf.congr_of_eventuallyEq heq

end MultigroupLOQD

attribute [nolint defsWithUnderscore] radEnergyDensity radFlux eddingtonOp eddingtonTensor
  isotropicShape boundaryFactorOp boundaryFactor inflowHalfFlux SatisfiesMultigroupLOQD
  SatisfiesMultigroupLOQDBC SatisfiesMultigroupLOQDIC

end Papers.arxiv_2308_15375
