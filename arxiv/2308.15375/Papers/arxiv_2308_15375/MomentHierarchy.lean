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

public import Papers.arxiv_2308_15375.EddingtonClosure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Effective Grey Quasidiffusion and Operator-Form Moment Hierarchy

Formalization under standard Lean axioms of Stage 2 and the complete multilevel moment hierarchy
from Joseph M. Coale and Dmitriy Y. Anistratov, *A Reduced-Order Model for Nonlinear Radiative
Transfer Problems Based on Moment Equations and POD-Petrov-Galerkin Projection of the Normalized
Boltzmann Transport Equation* (`arXiv:2308.15375v1`, Section 4, lines 457–576):

1. **Stage-2 Spectrum-Integrated Moments & Effective Grey Closures**: total radiation energy
   density `totalRadEnergy` ($E = \sum_g E_g$), total radiation flux `totalRadFlux`
   ($\mathbf{F} = \sum_g \mathbf{F}_g$), spectrum-averaged Eddington tensor `greyEddingtonTensor`
   ($\langle \boldsymbol{\mathfrak{f}} \rangle_E$), energy- and Planck-weighted grey opacities
   `greyOpacityE` ($\langle \varkappa \rangle_E$) and `greyOpacityB`
   ($\langle \varkappa \rangle_B$), directional flux-weighted opacity components and diagonal
   tensor `greyOpacityFluxComp` ($\langle \varkappa \rangle_{F_\gamma}$) and `greyOpacityFluxDiag`
   ($\langle \mathbf{K} \rangle_F$), compensation vector `greyCompensationVec`
   ($\bar{\boldsymbol{\eta}}$), and effective grey boundary factor `greyBoundaryFactor`
   ($\langle \beta \rangle_E$).
2. **Effective Grey LOQD, Effective Grey MEB & Structure Preservation**: PDE, boundary, and initial
   condition predicates `SatisfiesEffectiveGreyLOQD`, `SatisfiesEffectiveGreyBC`,
   `SatisfiesEffectiveGreyIC`, and `SatisfiesEffectiveGreyMEB`, exact Stage-2 frequency-summation
   theorems from `SatisfiesMultigroupLOQD`, `SatisfiesMultigroupLOQDBC`, and `SatisfiesMEB`,
   preservation of symmetry, positive semidefiniteness, unit trace, opacity extremal bounds, and
   grey-medium reduction ($\langle \mathbf{K} \rangle_F = \varkappa_0 \mathbf{I}$,
   $\bar{\boldsymbol{\eta}} = \mathbf{0}$), plus the exact total energy conservation law
   $\partial_t \varepsilon(T) + \partial_t E + \nabla \cdot \mathbf{F} = 0$.
3. **Multilevel Operator-Form Hierarchy**: operator-form state and operators `loqdMomentState`,
   `multigroupLOQDOp`, `multigroupLOQDSource`, `effectiveGreyLOQDOp`, `effectiveGreyLOQDSource`,
   `effectiveGreyMEBOp`, `effectiveGreyMEBSource` with two-way PDE equivalences (an explicit
   non-constant two-group witness is verified in `Papers.arxiv_2308_15375.MomentWitness`).

## Main declarations

- Effective grey moments & closures: `Papers.arxiv_2308_15375.totalRadEnergy`,
  `Papers.arxiv_2308_15375.totalRadFlux`, `Papers.arxiv_2308_15375.greyEddingtonTensor`,
  `Papers.arxiv_2308_15375.greyOpacityE`, `Papers.arxiv_2308_15375.greyOpacityB`,
  `Papers.arxiv_2308_15375.greyOpacityFluxComp`, `Papers.arxiv_2308_15375.greyOpacityFluxDiag`,
  `Papers.arxiv_2308_15375.greyCompensationVec`, `Papers.arxiv_2308_15375.greyBoundaryFactor`,
  `Papers.arxiv_2308_15375.totalInflowHalfFlux`.
- Effective grey PDEs, summation & conservation theorems:
  `Papers.arxiv_2308_15375.SatisfiesEffectiveGreyLOQD`,
  `Papers.arxiv_2308_15375.SatisfiesEffectiveGreyBC`,
  `Papers.arxiv_2308_15375.SatisfiesEffectiveGreyIC`,
  `Papers.arxiv_2308_15375.SatisfiesEffectiveGreyMEB`,
  `Papers.arxiv_2308_15375.satisfiesEffectiveGreyLOQD_of_satisfiesMultigroupLOQD`,
  `Papers.arxiv_2308_15375.satisfiesEffectiveGreyLOQD_of_satisfiesMultigroupBTE`,
  `Papers.arxiv_2308_15375.satisfiesEffectiveGreyBC_of_satisfiesMultigroupLOQDBC`,
  `Papers.arxiv_2308_15375.satisfiesEffectiveGreyIC_of_satisfiesMultigroupLOQDIC`,
  `Papers.arxiv_2308_15375.satisfiesEffectiveGreyMEB_of_satisfiesMEB`,
  `Papers.arxiv_2308_15375.total_energy_conservation_of_effectiveGrey`.
- Structure preservation and operator hierarchy:
  `Papers.arxiv_2308_15375.isSymm_greyEddingtonTensor`,
  `Papers.arxiv_2308_15375.posSemidef_greyEddingtonTensor`,
  `Papers.arxiv_2308_15375.trace_greyEddingtonTensor_eq_one`,
  `Papers.arxiv_2308_15375.inf'_le_greyOpacityE_and_le_sup'`,
  `Papers.arxiv_2308_15375.greyOpacityFluxDiag_eq_smul_one_of_const`,
  `Papers.arxiv_2308_15375.greyCompensationVec_eq_zero_of_const`,
  `Papers.arxiv_2308_15375.loqdMomentState`, `Papers.arxiv_2308_15375.multigroupLOQDOp`,
  `Papers.arxiv_2308_15375.multigroupLOQDSource`, `Papers.arxiv_2308_15375.effectiveGreyLOQDOp`,
  `Papers.arxiv_2308_15375.effectiveGreyLOQDSource`,
  `Papers.arxiv_2308_15375.effectiveGreyMEBOp`,
  `Papers.arxiv_2308_15375.effectiveGreyMEBSource`,
  `Papers.arxiv_2308_15375.satisfiesMultigroupLOQD_iff_operator_form`,
  `Papers.arxiv_2308_15375.satisfiesEffectiveGreyLOQD_iff_operator_form`,
  `Papers.arxiv_2308_15375.satisfiesEffectiveGreyMEB_iff_operator_form`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
  - Section 4 (lines 457–576): Eq. (25), Eq. (25b)
    (`totalRadEnergy`, `totalRadFlux`, `greyEddingtonTensor`, `greyOpacityE`, `greyOpacityB`,
    `greyOpacityFluxComp`, `greyOpacityFluxDiag`, `greyCompensationVec`, `greyBoundaryFactor`,
    `SatisfiesEffectiveGreyLOQD`, `SatisfiesEffectiveGreyBC`, `SatisfiesEffectiveGreyIC`,
    `satisfiesEffectiveGreyLOQD_of_satisfiesMultigroupLOQD`), Eq. (34)
    (`SatisfiesEffectiveGreyMEB`, `satisfiesEffectiveGreyMEB_of_satisfiesMEB`,
    `total_energy_conservation_of_effectiveGrey`), Eq. (37)–Eq. (38)
    (`loqdMomentState`, `multigroupLOQDOp`, `multigroupLOQDSource`,
    `satisfiesMultigroupLOQD_iff_operator_form`), Eq. (39)–Eq. (40)
    (`effectiveGreyLOQDOp`, `effectiveGreyLOQDSource`,
    `satisfiesEffectiveGreyLOQD_iff_operator_form`),
    Eq. (41)–Eq. (42) (`effectiveGreyMEBOp`,
    `effectiveGreyMEBSource`, `satisfiesEffectiveGreyMEB_iff_operator_form`).

## Source notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15375

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Stage-2 spectrum-integrated moments and effective grey closure quantities -/

section EffectiveGreyClosures

/-- Total spectrum-integrated radiation energy density `E(r, t) = ∑_g E_g(r, t)`
(Section 4, line 478). -/
def totalRadEnergy {G : ℕ} (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∑ g : Fin G, E g r t

/-- Unfolding lemma for `totalRadEnergy`. -/
theorem totalRadEnergy_def {G : ℕ} (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    totalRadEnergy E r t = ∑ g : Fin G, E g r t := by rfl

/-- Nonnegativity of `totalRadEnergy` when all group energy densities are nonnegative. -/
theorem totalRadEnergy_nonneg {G : ℕ} {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hE : ∀ g, 0 ≤ E g r t) :
    0 ≤ totalRadEnergy E r t := by
  rw [totalRadEnergy_def]; exact Finset.sum_nonneg fun g _ ↦ hE g

/-- Strict positivity of `totalRadEnergy` for `[NeZero G]` when all group energy densities are
strictly positive. -/
theorem totalRadEnergy_pos {G : ℕ} [NeZero G] {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hE : ∀ g, 0 < E g r t) :
    0 < totalRadEnergy E r t := by
  rw [totalRadEnergy_def]; exact Finset.sum_pos (fun g _ ↦ hE g) Finset.univ_nonempty

/-- Total spectrum-integrated radiation flux `F(r, t) = ∑_g F_g(r, t)` (Section 4, line 478). -/
def totalRadFlux {G : ℕ} (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∑ g : Fin G, F g r t

/-- Unfolding lemma for `totalRadFlux`. -/
theorem totalRadFlux_def {G : ℕ}
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    totalRadFlux F r t = ∑ g : Fin G, F g r t := by rfl

/-- Spectrum-averaged Eddington tensor `⟨f⟩_E = (∑_g E_g)⁻¹ • ∑_g E_g • f_g`
(Section 4, line 481). -/
def greyEddingtonTensor {G : ℕ} (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (f : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (totalRadEnergy E r t)⁻¹ • ∑ g : Fin G, E g r t • f g r t

/-- Unfolding lemma for `greyEddingtonTensor`. -/
theorem greyEddingtonTensor_def {G : ℕ} (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (f : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    greyEddingtonTensor E f r t =
      (totalRadEnergy E r t)⁻¹ • ∑ g : Fin G, E g r t • f g r t := by rfl

/-- Exact pressure-sum identity `E(r, t) • ⟨f⟩_E(r, t) = ∑_g E_g(r, t) • f_g(r, t)` whenever
`totalRadEnergy E r t ≠ 0`. -/
theorem totalRadEnergy_smul_greyEddingtonTensor {G : ℕ}
    {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {f : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hE : totalRadEnergy E r t ≠ 0) :
    totalRadEnergy E r t • greyEddingtonTensor E f r t = ∑ g : Fin G, E g r t • f g r t := by
  rw [greyEddingtonTensor_def, smul_inv_smul₀ hE]

/-- Energy-weighted effective grey opacity
`⟨ϰ⟩_E(r, t) = (∑_g ϰ_g(T(r, t)) E_g(r, t)) / ∑_g E_g(r, t)` (Section 4, line 486). -/
def greyOpacityE {G : ℕ} (ϰ : Fin G → ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (∑ g : Fin G, ϰ g (T r t) * E g r t) / totalRadEnergy E r t

/-- Unfolding lemma for `greyOpacityE`. -/
theorem greyOpacityE_def {G : ℕ} (ϰ : Fin G → ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    greyOpacityE ϰ T E r t = (∑ g : Fin G, ϰ g (T r t) * E g r t) / totalRadEnergy E r t := by rfl

/-- Exact absorption-sum identity `⟨ϰ⟩_E * E = ∑_g ϰ_g(T) E_g` when `totalRadEnergy E r t ≠ 0`. -/
theorem greyOpacityE_mul_totalRadEnergy {G : ℕ} {ϰ : Fin G → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hE : totalRadEnergy E r t ≠ 0) :
    greyOpacityE ϰ T E r t * totalRadEnergy E r t = ∑ g : Fin G, ϰ g (T r t) * E g r t := by
  rw [greyOpacityE_def, div_mul_cancel₀ _ hE]

/-- Planck-weighted effective grey opacity
`⟨ϰ⟩_B(r, t) = (∑_g ϰ_g(T(r, t)) B_g(T(r, t))) / ∑_g B_g(T(r, t))` (Section 4, line 487). -/
def greyOpacityB {G : ℕ} (ϰ B : Fin G → ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (∑ g : Fin G, ϰ g (T r t) * B g (T r t)) / ∑ g : Fin G, B g (T r t)

/-- Unfolding lemma for `greyOpacityB`. -/
theorem greyOpacityB_def {G : ℕ} (ϰ B : Fin G → ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    greyOpacityB ϰ B T r t =
      (∑ g : Fin G, ϰ g (T r t) * B g (T r t)) / ∑ g : Fin G, B g (T r t) := by rfl

/-- Exact emission-sum identity `⟨ϰ⟩_B * ∑_g B_g(T) = ∑_g ϰ_g(T) B_g(T)` when
`∑_g B_g(T(r, t)) ≠ 0`. -/
theorem greyOpacityB_mul_sum_planck {G : ℕ} {ϰ B : Fin G → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hB : ∑ g : Fin G, B g (T r t) ≠ 0) :
    greyOpacityB ϰ B T r t * ∑ g : Fin G, B g (T r t) = ∑ g : Fin G, ϰ g (T r t) * B g (T r t) := by
  rw [greyOpacityB_def, div_mul_cancel₀ _ hB]

/-- Directional flux-weighted grey opacity component
`⟨ϰ⟩_{F_γ} = (∑_g ϰ_g(T) |F_{γ, g}|) / ∑_g |F_{γ, g}|` (Section 4, line 488). -/
def greyOpacityFluxComp {G : ℕ} (ϰ : Fin G → ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (γ : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (∑ g : Fin G, ϰ g (T r t) * |(F g r t).ofLp γ|) / ∑ g : Fin G, |(F g r t).ofLp γ|

/-- Unfolding lemma for `greyOpacityFluxComp`. -/
theorem greyOpacityFluxComp_def {G : ℕ} (ϰ : Fin G → ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (γ : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    greyOpacityFluxComp ϰ T F γ r t =
      (∑ g : Fin G, ϰ g (T r t) * |(F g r t).ofLp γ|) / ∑ g : Fin G, |(F g r t).ofLp γ| := by rfl

/-- Diagonal flux-weighted grey opacity tensor `⟨K⟩_F = diag(⟨ϰ⟩_{F_0}, ⟨ϰ⟩_{F_1}, ⟨ϰ⟩_{F_2})`
(Section 4, line 491). -/
def greyOpacityFluxDiag {G : ℕ} (ϰ : Fin G → ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun γ ↦ greyOpacityFluxComp ϰ T F γ r t

/-- Unfolding lemma for `greyOpacityFluxDiag`. -/
theorem greyOpacityFluxDiag_def {G : ℕ} (ϰ : Fin G → ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    greyOpacityFluxDiag ϰ T F r t = Matrix.diagonal fun γ ↦ greyOpacityFluxComp ϰ T F γ r t := by
  rfl

/-- Effective grey momentum compensation vector
`η̄ = (∑_g E_g)⁻¹ • ∑_g (ϰ_g(T) F_g - ⟨K⟩_F F_g)` (Section 4, line 499). -/
def greyCompensationVec {G : ℕ} (ϰ : Fin G → ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (totalRadEnergy E r t)⁻¹ • ∑ g : Fin G,
    (ϰ g (T r t) • F g r t - WithLp.toLp 2 ((greyOpacityFluxDiag ϰ T F r t).mulVec (F g r t).ofLp))

/-- Unfolding lemma for `greyCompensationVec`. -/
theorem greyCompensationVec_def {G : ℕ} (ϰ : Fin G → ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    greyCompensationVec ϰ T E F r t = (totalRadEnergy E r t)⁻¹ • ∑ g : Fin G,
      (ϰ g (T r t) • F g r t -
        WithLp.toLp 2 ((greyOpacityFluxDiag ϰ T F r t).mulVec (F g r t).ofLp)) := by rfl

private lemma ofLp_finset_sum {ι : Type*} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin 3)) (γ : Fin 3) :
    (∑ i ∈ s, u i).ofLp γ = ∑ i ∈ s, (u i).ofLp γ :=
  map_sum (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) γ (𝕜 := ℝ)) u s

/-- Exact flux-attenuation reconstruction `⟨K⟩_F F + E • η̄ = ∑_g ϰ_g(T) • F_g` whenever
`totalRadEnergy E r t ≠ 0`. -/
theorem greyOpacityFluxDiag_mul_add_compensation {G : ℕ} {ϰ : Fin G → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hE : totalRadEnergy E r t ≠ 0) :
    WithLp.toLp 2 ((greyOpacityFluxDiag ϰ T F r t).mulVec (totalRadFlux F r t).ofLp) +
        totalRadEnergy E r t • greyCompensationVec ϰ T E F r t =
      ∑ g : Fin G, ϰ g (T r t) • F g r t := by
  rw [greyCompensationVec_def, smul_inv_smul₀ hE]
  ext γ
  rw [PiLp.add_apply, totalRadFlux_def, ofLp_finset_sum, ofLp_finset_sum]
  change (greyOpacityFluxDiag ϰ T F r t).mulVec (∑ i, F i r t).ofLp γ +
      ∑ i, (ϰ i (T r t) • F i r t -
        WithLp.toLp 2 ((greyOpacityFluxDiag ϰ T F r t).mulVec (F i r t).ofLp)).ofLp γ =
    ∑ i, (ϰ i (T r t) • F i r t).ofLp γ
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, greyOpacityFluxDiag_def,
    Matrix.mulVec_diagonal, ofLp_finset_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Energy-weighted effective grey boundary factor
`⟨β⟩_E(r, t) = (∑_g β_g(r, t) E_g(r, t)) / ∑_g E_g(r, t)` (Section 4, line 509). -/
def greyBoundaryFactor {G : ℕ} (β E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (∑ g : Fin G, β g r t * E g r t) / totalRadEnergy E r t

/-- Unfolding lemma for `greyBoundaryFactor`. -/
theorem greyBoundaryFactor_def {G : ℕ} (β E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    greyBoundaryFactor β E r t = (∑ g : Fin G, β g r t * E g r t) / totalRadEnergy E r t := by rfl

/-- Exact boundary-sum identity `⟨β⟩_E * E = ∑_g β_g E_g` when `totalRadEnergy E r t ≠ 0`. -/
theorem greyBoundaryFactor_mul_totalRadEnergy {G : ℕ}
    {β E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hE : totalRadEnergy E r t ≠ 0) :
    greyBoundaryFactor β E r t * totalRadEnergy E r t = ∑ g : Fin G, β g r t * E g r t := by
  rw [greyBoundaryFactor_def, div_mul_cancel₀ _ hE]

/-- Total spectrum-integrated incoming boundary half-range flux `F^{in}(r, t) = ∑_g F_g^{in}(r, t)`
(Section 4, line 517). -/
def totalInflowHalfFlux {G : ℕ} (fluxIn : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∑ g : Fin G, fluxIn g r t

/-- Unfolding lemma for `totalInflowHalfFlux`. -/
theorem totalInflowHalfFlux_def {G : ℕ} (fluxIn : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    totalInflowHalfFlux fluxIn r t = ∑ g : Fin G, fluxIn g r t := by rfl

end EffectiveGreyClosures

/-! ### 2. Structure preservation and grey-medium reduction laws -/

section StructurePreservation

/-- `greyEddingtonTensor` preserves matrix symmetry whenever all group Eddington tensors are
symmetric. -/
theorem isSymm_greyEddingtonTensor {G : ℕ} {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {f : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : ∀ g, (f g r t).IsSymm) :
    (greyEddingtonTensor E f r t).IsSymm := by
  ext α β
  simp only [greyEddingtonTensor_def, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hg := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M α β) (hf g)
  simpa only [Matrix.transpose_apply] using congrArg (E g r t * ·) hg

private lemma posSemidef_smul_real_grey {n : Type*} {M : Matrix n n ℝ} (hM : M.PosSemidef)
    {a : ℝ} (ha : 0 ≤ a) : (a • M).PosSemidef := by
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.1], fun x ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (a • M) i j * xj) =
      a * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; exact mul_nonneg ha (hM.2 x)

/-- `greyEddingtonTensor` preserves positive semidefiniteness when `E_g ≥ 0` and each `f_g` is
positive semidefinite. -/
theorem posSemidef_greyEddingtonTensor {G : ℕ} {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {f : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hE : ∀ g, 0 ≤ E g r t) (hf : ∀ g, (f g r t).PosSemidef) :
    (greyEddingtonTensor E f r t).PosSemidef := by
  rw [greyEddingtonTensor_def]
  exact posSemidef_smul_real_grey
    (Matrix.posSemidef_sum Finset.univ fun g _ ↦ posSemidef_smul_real_grey (hf g) (hE g))
    (inv_nonneg.mpr (totalRadEnergy_nonneg hE))

/-- `greyEddingtonTensor` preserves unit trace `tr(⟨f⟩_E) = 1` when every group Eddington tensor
has unit trace and `totalRadEnergy E r t ≠ 0`. -/
theorem trace_greyEddingtonTensor_eq_one {G : ℕ} {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {f : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (htrace : ∀ g, (f g r t).trace = 1) (hE : totalRadEnergy E r t ≠ 0) :
    (greyEddingtonTensor E f r t).trace = 1 := by
  rw [greyEddingtonTensor_def, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have hsum : (∑ g : Fin G, (E g r t • f g r t).trace) = totalRadEnergy E r t := by
    rw [totalRadEnergy_def]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Matrix.trace_smul, htrace g, smul_eq_mul, mul_one]
  rw [hsum, inv_mul_cancel₀ hE]

/-- Lower bound `m ≤ ⟨ϰ⟩_E` when `m ≤ ϰ_g(T)`, `0 ≤ E_g`, and `0 < totalRadEnergy E r t`. -/
theorem le_greyOpacityE_of_forall_le {G : ℕ} {ϰ : Fin G → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t m : ℝ}
    (hm : ∀ g, m ≤ ϰ g (T r t)) (hE_nn : ∀ g, 0 ≤ E g r t) (hEtot : 0 < totalRadEnergy E r t) :
    m ≤ greyOpacityE ϰ T E r t := by
  rw [greyOpacityE_def, le_div_iff₀ hEtot, totalRadEnergy_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (hm g) (hE_nn g)

/-- Upper bound `⟨ϰ⟩_E ≤ M` when `ϰ_g(T) ≤ M`, `0 ≤ E_g`, and `0 < totalRadEnergy E r t`. -/
theorem greyOpacityE_le_of_forall_le {G : ℕ} {ϰ : Fin G → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t M : ℝ}
    (hM : ∀ g, ϰ g (T r t) ≤ M) (hE_nn : ∀ g, 0 ≤ E g r t) (hEtot : 0 < totalRadEnergy E r t) :
    greyOpacityE ϰ T E r t ≤ M := by
  rw [greyOpacityE_def, div_le_iff₀ hEtot, totalRadEnergy_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (hM g) (hE_nn g)

/-- Extremal convex-combination bounds `min_g ϰ_g(T) ≤ ⟨ϰ⟩_E ≤ max_g ϰ_g(T)` for `[NeZero G]`,
`0 ≤ E_g`, and `0 < totalRadEnergy E r t`. -/
theorem inf'_le_greyOpacityE_and_le_sup' {G : ℕ} [NeZero G] {ϰ : Fin G → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hE_nn : ∀ g, 0 ≤ E g r t) (hEtot : 0 < totalRadEnergy E r t) :
    Finset.univ.inf' Finset.univ_nonempty (fun g ↦ ϰ g (T r t)) ≤ greyOpacityE ϰ T E r t ∧
      greyOpacityE ϰ T E r t ≤ Finset.univ.sup' Finset.univ_nonempty (fun g ↦ ϰ g (T r t)) :=
  ⟨le_greyOpacityE_of_forall_le
      (fun g ↦ Finset.inf'_le (fun i ↦ ϰ i (T r t)) (Finset.mem_univ g)) hE_nn hEtot,
    greyOpacityE_le_of_forall_le
      (fun g ↦ Finset.le_sup' (fun i ↦ ϰ i (T r t)) (Finset.mem_univ g)) hE_nn hEtot⟩

/-- Unit-interval preservation `0 ≤ ⟨β⟩_E ≤ 1` when `0 ≤ E_g`, `0 < totalRadEnergy E r t`, and
`0 ≤ β_g ≤ 1` for all groups. -/
theorem greyBoundaryFactor_nonneg_and_le_one {G : ℕ}
    {β E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hE_nn : ∀ g, 0 ≤ E g r t) (hEtot : 0 < totalRadEnergy E r t)
    (hβ0 : ∀ g, 0 ≤ β g r t) (hβ1 : ∀ g, β g r t ≤ 1) :
    0 ≤ greyBoundaryFactor β E r t ∧ greyBoundaryFactor β E r t ≤ 1 := by
  rw [greyBoundaryFactor_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hβ0 g) (hE_nn g)) hEtot.le, ?_⟩
  rw [div_le_one hEtot, totalRadEnergy_def]
  exact Finset.sum_le_sum fun g _ ↦
    (mul_le_mul_of_nonneg_right (hβ1 g) (hE_nn g)).trans_eq (one_mul _)

/-- In a frequency-independent (grey) medium `∀ g, ϰ_g(T) = ϰ₀` with `totalRadEnergy E r t ≠ 0`,
`⟨ϰ⟩_E = ϰ₀`. -/
theorem greyOpacityE_eq_of_const {G : ℕ} {ϰ : Fin G → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t ϰ₀ : ℝ}
    (hϰ : ∀ g, ϰ g (T r t) = ϰ₀) (hE : totalRadEnergy E r t ≠ 0) :
    greyOpacityE ϰ T E r t = ϰ₀ := by
  rw [greyOpacityE_def]
  simp_rw [hϰ, ← Finset.mul_sum, ← totalRadEnergy_def, mul_div_cancel_right₀ _ hE]

/-- In a frequency-independent (grey) medium `∀ g, ϰ_g(T) = ϰ₀` with `∑_g B_g(T) ≠ 0`,
`⟨ϰ⟩_B = ϰ₀`. -/
theorem greyOpacityB_eq_of_const {G : ℕ} {ϰ B : Fin G → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {r : EuclideanSpace ℝ (Fin 3)} {t ϰ₀ : ℝ}
    (hϰ : ∀ g, ϰ g (T r t) = ϰ₀) (hB : ∑ g : Fin G, B g (T r t) ≠ 0) :
    greyOpacityB ϰ B T r t = ϰ₀ := by
  rw [greyOpacityB_def]; simp_rw [hϰ, ← Finset.mul_sum, mul_div_cancel_right₀ _ hB]

/-- In a frequency-independent (grey) medium `∀ g, ϰ_g(T) = ϰ₀` with non-vanishing componentwise
absolute flux sums `∑_g |F_{γ, g}| ≠ 0`, `⟨K⟩_F = ϰ₀ • I₃`. -/
theorem greyOpacityFluxDiag_eq_smul_one_of_const {G : ℕ} {ϰ : Fin G → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} {t ϰ₀ : ℝ}
    (hϰ : ∀ g, ϰ g (T r t) = ϰ₀) (hF : ∀ γ : Fin 3, ∑ g : Fin G, |(F g r t).ofLp γ| ≠ 0) :
    greyOpacityFluxDiag ϰ T F r t = ϰ₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext α β
  rw [greyOpacityFluxDiag_def, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs with hαβ
  · subst hαβ
    rw [greyOpacityFluxComp_def]
    simp_rw [hϰ, ← Finset.mul_sum, mul_div_cancel_right₀ _ (hF α), mul_one]
  · ring

/-- In a frequency-independent (grey) medium `∀ g, ϰ_g(T) = ϰ₀`, the compensation vector
`greyCompensationVec` vanishes identically (even at flux zeros). -/
theorem greyCompensationVec_eq_zero_of_const {G : ℕ} {ϰ : Fin G → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} {t ϰ₀ : ℝ} (hϰ : ∀ g, ϰ g (T r t) = ϰ₀) :
    greyCompensationVec ϰ T E F r t = 0 := by
  rw [greyCompensationVec_def]
  ext γ
  rw [PiLp.smul_apply, ofLp_finset_sum, PiLp.zero_apply, smul_eq_mul]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, greyOpacityFluxDiag_def,
    Matrix.mulVec_diagonal]
  by_cases hsum : ∑ g : Fin G, |(F g r t).ofLp γ| = 0
  · have hall : ∀ g : Fin G, (F g r t).ofLp γ = 0 := fun g ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg ((F i r t).ofLp γ))).mp
        hsum g (Finset.mem_univ g)
      exact abs_eq_zero.mp h0
    simp [hall]
  · have hcomp : greyOpacityFluxComp ϰ T F γ r t = ϰ₀ := by
      rw [greyOpacityFluxComp_def]
      simp_rw [hϰ, ← Finset.mul_sum, mul_div_cancel_right₀ _ hsum]
    simp_rw [hϰ, hcomp, sub_self, Finset.sum_const_zero, mul_zero]

end StructurePreservation

/-! ### 3. Effective grey LOQD, grey MEB, summation theorems, and operator hierarchy -/

section EffectiveGreySystem

/-- Classical PDE predicate for the Stage-2 effective grey LOQD system:
- Energy balance: `∂_t E + ∇ · F + c ⟨ϰ⟩_E E = c ⟨ϰ⟩_B a_R T⁴`
- Momentum balance: `(1 / c) ∂_t F + c ∇ · (E • ⟨f⟩_E) + ⟨K⟩_F F + E • η̄ = 0`. -/
def SatisfiesEffectiveGreyLOQD (c aR : ℝ)
    (eTot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fTot : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (fGrey : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (opacE opacB : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (opacFlux : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (etaBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) : Prop :=
  ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
    deriv (fun s ↦ eTot r s) t + spatialDiv (fun x ↦ fTot x t) r +
        c * opacE r t * eTot r t = c * opacB r t * aR * (T r t) ^ 4 ∧
    (1 / c) • deriv (fun s ↦ fTot r s) t +
        c • tensorSpatialDiv (fun x ↦ eTot x t • fGrey x t) r +
        WithLp.toLp 2 ((opacFlux r t).mulVec (fTot r t).ofLp) +
        eTot r t • etaBar r t = 0

/-- Unfolding lemma for `SatisfiesEffectiveGreyLOQD`. -/
theorem satisfiesEffectiveGreyLOQD_def (c aR : ℝ)
    (eTot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fTot : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (fGrey : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (opacE opacB : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (opacFlux : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (etaBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesEffectiveGreyLOQD c aR eTot fTot fGrey opacE opacB opacFlux etaBar T D tEnd ↔
      ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        deriv (fun s ↦ eTot r s) t + spatialDiv (fun x ↦ fTot x t) r +
            c * opacE r t * eTot r t = c * opacB r t * aR * (T r t) ^ 4 ∧
        (1 / c) • deriv (fun s ↦ fTot r s) t +
            c • tensorSpatialDiv (fun x ↦ eTot x t • fGrey x t) r +
            WithLp.toLp 2 ((opacFlux r t).mulVec (fTot r t).ofLp) +
            eTot r t • etaBar r t = 0 := Iff.rfl

@[simp, grind =]
theorem satisfiesEffectiveGreyLOQD_iff (c aR : ℝ)
    (eTot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fTot : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (fGrey : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (opacE opacB : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (opacFlux : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (etaBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesEffectiveGreyLOQD c aR eTot fTot fGrey opacE opacB opacFlux etaBar T D tEnd ↔
      ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        deriv (fun s ↦ eTot r s) t + spatialDiv (fun x ↦ fTot x t) r +
            c * opacE r t * eTot r t = c * opacB r t * aR * (T r t) ^ 4 ∧
        (1 / c) • deriv (fun s ↦ fTot r s) t +
            c • tensorSpatialDiv (fun x ↦ eTot x t • fGrey x t) r +
            WithLp.toLp 2 ((opacFlux r t).mulVec (fTot r t).ofLp) +
            eTot r t • etaBar r t = 0 := Iff.rfl

/-- Effective grey Miften–Larsen boundary condition (Section 4, line 504):
`⟪n_Γ(r), F(r, t)⟫ = c ⟨β⟩_E(r, t) E(r, t) + 2 F^{in}(r, t)` on `∂Γ × [0, tEnd]`. -/
def SatisfiesEffectiveGreyBC (c : ℝ) (eTot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fTot : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (betaGrey fluxInTot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ) : Prop :=
  ∀ r ∈ dGamma, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
    ⟪nGamma r, fTot r t⟫_ℝ = c * betaGrey r t * eTot r t + 2 * fluxInTot r t

/-- Unfolding lemma for `SatisfiesEffectiveGreyBC`. -/
theorem satisfiesEffectiveGreyBC_def (c : ℝ) (eTot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fTot : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (betaGrey fluxInTot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ) :
    SatisfiesEffectiveGreyBC c eTot fTot betaGrey fluxInTot dGamma nGamma tEnd ↔
      ∀ r ∈ dGamma, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        ⟪nGamma r, fTot r t⟫_ℝ = c * betaGrey r t * eTot r t + 2 * fluxInTot r t := Iff.rfl

@[simp, grind =]
theorem satisfiesEffectiveGreyBC_iff (c : ℝ) (eTot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fTot : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (betaGrey fluxInTot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ) :
    SatisfiesEffectiveGreyBC c eTot fTot betaGrey fluxInTot dGamma nGamma tEnd ↔
      ∀ r ∈ dGamma, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        ⟪nGamma r, fTot r t⟫_ℝ = c * betaGrey r t * eTot r t + 2 * fluxInTot r t := Iff.rfl

/-- Initial condition for the effective grey LOQD system (Section 4, line 513):
`E(r, 0) = E⁰(r)` and `F(r, 0) = F⁰(r)` on `D`. -/
def SatisfiesEffectiveGreyIC (eTot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fTot : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (e0 : EuclideanSpace ℝ (Fin 3) → ℝ)
    (f0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ r ∈ D, eTot r 0 = e0 r ∧ fTot r 0 = f0 r

/-- Unfolding lemma for `SatisfiesEffectiveGreyIC`. -/
theorem satisfiesEffectiveGreyIC_def (eTot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fTot : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (e0 : EuclideanSpace ℝ (Fin 3) → ℝ)
    (f0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesEffectiveGreyIC eTot fTot e0 f0 D ↔
      ∀ r ∈ D, eTot r 0 = e0 r ∧ fTot r 0 = f0 r := Iff.rfl

@[simp, grind =]
theorem satisfiesEffectiveGreyIC_iff (eTot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fTot : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (e0 : EuclideanSpace ℝ (Fin 3) → ℝ)
    (f0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesEffectiveGreyIC eTot fTot e0 f0 D ↔
      ∀ r ∈ D, eTot r 0 = e0 r ∧ fTot r 0 = f0 r := Iff.rfl

/-- Effective grey material energy balance (MEB) equation (Eq. (34), Section 4,
line 523): `∂_t ε(T(r, t)) = c (⟨ϰ⟩_E E - ⟨ϰ⟩_B a_R T⁴)`. -/
def SatisfiesEffectiveGreyMEB (c aR : ℝ) (eTot opacE opacB : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (ε : ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) : Prop :=
  ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
    deriv (fun s ↦ ε (T r s)) t = c * (opacE r t * eTot r t - opacB r t * aR * (T r t) ^ 4)

/-- Unfolding lemma for `SatisfiesEffectiveGreyMEB`. -/
theorem satisfiesEffectiveGreyMEB_def (c aR : ℝ)
    (eTot opacE opacB : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (ε : ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesEffectiveGreyMEB c aR eTot opacE opacB T ε D tEnd ↔
      ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        deriv (fun s ↦ ε (T r s)) t =
          c * (opacE r t * eTot r t - opacB r t * aR * (T r t) ^ 4) := Iff.rfl

@[simp, grind =]
theorem satisfiesEffectiveGreyMEB_iff (c aR : ℝ)
    (eTot opacE opacB : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (ε : ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesEffectiveGreyMEB c aR eTot opacE opacB T ε D tEnd ↔
      ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        deriv (fun s ↦ ε (T r s)) t =
          c * (opacE r t * eTot r t - opacB r t * aR * (T r t) ^ 4) := Iff.rfl

private lemma hasDerivAt_finset_sum_at {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {t : ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) :
    HasDerivAt (fun τ ↦ ∑ i ∈ s, f i τ) (∑ i ∈ s, deriv (f i) t) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : E)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).hasDerivAt.fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Exact Stage-2 Frequency-Summation Theorem**:
summing `SatisfiesMultigroupLOQD` across all frequency groups `g : Fin G` yields
`SatisfiesEffectiveGreyLOQD` under locally non-vanishing total radiation energy, non-vanishing
Planckian sum `∑_g B_g(T) ≠ 0`, and full-spectrum Stefan–Boltzmann normalization
`4π ∑_g B_g(T) = c a_R T⁴`. -/
theorem satisfiesEffectiveGreyLOQD_of_satisfiesMultigroupLOQD {G : ℕ} {c aR : ℝ}
    {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {f : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {ϰ B : Fin G → ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))} {tEnd : ℝ}
    (hloqd : SatisfiesMultigroupLOQD c E F f T ϰ B D tEnd)
    (hE_diff_t : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, DifferentiableAt ℝ (fun s ↦ E g r s) t)
    (hF_diff_t : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, DifferentiableAt ℝ (fun s ↦ F g r s) t)
    (hF_diff_r : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, DifferentiableAt ℝ (fun x ↦ F g x t) r)
    (hEf_diff_r : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, ∀ α β,
      DifferentiableAt ℝ (fun x ↦ E g x t * f g x t α β) r)
    (hEtot_ne : ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, ∀ᶠ x in 𝓝 r, totalRadEnergy E x t ≠ 0)
    (hB_sum_ne : ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, ∑ g : Fin G, B g (T r t) ≠ 0)
    (hPlanck_sum : ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      4 * Real.pi * ∑ g : Fin G, B g (T r t) = c * aR * (T r t) ^ 4) :
    SatisfiesEffectiveGreyLOQD c aR (totalRadEnergy E) (totalRadFlux F)
      (greyEddingtonTensor E f) (greyOpacityE ϰ T E) (greyOpacityB ϰ B T)
      (greyOpacityFluxDiag ϰ T F) (greyCompensationVec ϰ T E F) T D tEnd := by
  rw [satisfiesEffectiveGreyLOQD_iff]
  intro r hr t ht
  have hEtot_rt : totalRadEnergy E r t ≠ 0 := (hEtot_ne r hr t ht).self_of_nhds
  constructor
  · have hdt : deriv (fun s ↦ totalRadEnergy E r s) t =
        ∑ g : Fin G, deriv (fun s ↦ E g r s) t := by
      have hd := hasDerivAt_finset_sum_at Finset.univ (f := fun g s ↦ E g r s)
        (fun g _ ↦ hE_diff_t g r hr t ht)
      have hfun : (fun s ↦ ∑ g : Fin G, E g r s) = fun s ↦ totalRadEnergy E r s :=
        funext fun s ↦ (totalRadEnergy_def E r s).symm
      rw [← hfun, hd.deriv]
    have hdiv : spatialDiv (fun x ↦ totalRadFlux F x t) r =
        ∑ g : Fin G, spatialDiv (fun x ↦ F g x t) r := by
      have hfun : (fun x ↦ totalRadFlux F x t) = fun x ↦ ∑ g : Fin G, F g x t :=
        funext fun x ↦ totalRadFlux_def F x t
      rw [hfun]; exact spatialDiv_finset_sum Finset.univ fun g _ ↦ hF_diff_r g r hr t ht
    have habs : c * greyOpacityE ϰ T E r t * totalRadEnergy E r t =
        ∑ g : Fin G, c * ϰ g (T r t) * E g r t := by
      rw [mul_assoc, greyOpacityE_mul_totalRadEnergy hEtot_rt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hemis : c * greyOpacityB ϰ B T r t * aR * (T r t) ^ 4 =
        ∑ g : Fin G, 4 * Real.pi * ϰ g (T r t) * B g (T r t) := by
      have hrearr : c * greyOpacityB ϰ B T r t * aR * (T r t) ^ 4 =
          greyOpacityB ϰ B T r t * (c * aR * (T r t) ^ 4) := by ring
      rw [hrearr, ← hPlanck_sum r hr t ht, ← mul_assoc, mul_comm (greyOpacityB ϰ B T r t) _,
        mul_assoc, greyOpacityB_mul_sum_planck (hB_sum_ne r hr t ht), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdt, hdiv, habs, hemis, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ ↦
      ((satisfiesMultigroupLOQD_iff c E F f T ϰ B D tEnd).mp hloqd g r hr t ht).1
  · have hdt : (1 / c) • deriv (fun s ↦ totalRadFlux F r s) t =
        ∑ g : Fin G, (1 / c) • deriv (fun s ↦ F g r s) t := by
      have hd := hasDerivAt_finset_sum_at Finset.univ (f := fun g s ↦ F g r s)
        (fun g _ ↦ hF_diff_t g r hr t ht)
      have hfun : (fun s ↦ ∑ g : Fin G, F g r s) = fun s ↦ totalRadFlux F r s :=
        funext fun s ↦ (totalRadFlux_def F r s).symm
      rw [← hfun, hd.deriv, Finset.smul_sum]
    have hdiv : c • tensorSpatialDiv
        (fun x ↦ totalRadEnergy E x t • greyEddingtonTensor E f x t) r =
        ∑ g : Fin G, c • tensorSpatialDiv (fun x ↦ E g x t • f g x t) r := by
      have hdiv_eq : tensorSpatialDiv
          (fun x ↦ totalRadEnergy E x t • greyEddingtonTensor E f x t) r =
          tensorSpatialDiv (fun x ↦ ∑ g : Fin G, E g x t • f g x t) r := by
        ext α
        rw [tensorSpatialDiv_ofLp, tensorSpatialDiv_ofLp]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have heq : (fun x ↦ (totalRadEnergy E x t • greyEddingtonTensor E f x t) α β) =ᶠ[𝓝 r]
            fun x ↦ (∑ g : Fin G, E g x t • f g x t) α β :=
          (hEtot_ne r hr t ht).mono fun x hx ↦
            congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M α β)
              (totalRadEnergy_smul_greyEddingtonTensor hx)
        rw [heq.fderiv_eq]
      rw [hdiv_eq, tensorSpatialDiv_finset_sum Finset.univ
        (fun g _ α β ↦ by simpa [Matrix.smul_apply, smul_eq_mul] using hEf_diff_r g r hr t ht α β),
        Finset.smul_sum]
    have hflux_comp := greyOpacityFluxDiag_mul_add_compensation (ϰ := ϰ) (T := T) (F := F) hEtot_rt
    rw [add_assoc ((1 / c) • deriv (fun s ↦ totalRadFlux F r s) t +
          c • tensorSpatialDiv (fun x ↦ totalRadEnergy E x t • greyEddingtonTensor E f x t) r),
      hflux_comp, hdt, hdiv, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hzero : ∀ g : Fin G,
        (1 / c) • deriv (fun s ↦ F g r s) t +
          c • tensorSpatialDiv (fun x ↦ E g x t • f g x t) r +
          ϰ g (T r t) • F g r t = 0 :=
      fun g ↦ ((satisfiesMultigroupLOQD_iff c E F f T ϰ B D tEnd).mp hloqd g r hr t ht).2
    simp_rw [hzero, Finset.sum_const_zero]

private lemma continuousAt_finset_sum_at {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {x₀ : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Two-stage end-to-end projection theorem: any classical solution `I` of `SatisfiesMultigroupBTE`
with `c ≠ 0`, non-vanishing group zeroth moments and total radiation energy, locally continuous
first partial derivatives in time and space, and Stefan–Boltzmann-normalized Planckians satisfies
`SatisfiesEffectiveGreyLOQD`. -/
theorem satisfiesEffectiveGreyLOQD_of_satisfiesMultigroupBTE {G : ℕ} {c aR : ℝ} (hc : c ≠ 0)
    {I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {ϰ B : Fin G → ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))} {tEnd : ℝ}
    (hbte : SatisfiesMultigroupBTE c I T ϰ B D tEnd)
    (hφ : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, zerothMoment (I g) r t ≠ 0)
    (hEtot : ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      totalRadEnergy (fun g ↦ radEnergyDensity c (I g)) r t ≠ 0)
    (hB_sum_ne : ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, ∑ g : Fin G, B g (T r t) ≠ 0)
    (hPlanck_sum : ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      4 * Real.pi * ∑ g : Fin G, B g (T r t) = c * aR * (T r t) ^ 4)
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
      ContinuousAt (fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
        fderiv ℝ (fun y ↦ I g y p.2 t) p.1) (r, Ω)) :
    SatisfiesEffectiveGreyLOQD c aR
      (totalRadEnergy (fun g ↦ radEnergyDensity c (I g)))
      (totalRadFlux (fun g ↦ radFlux (I g)))
      (greyEddingtonTensor (fun g ↦ radEnergyDensity c (I g)) (fun g ↦ eddingtonTensor (I g)))
      (greyOpacityE ϰ T (fun g ↦ radEnergyDensity c (I g))) (greyOpacityB ϰ B T)
      (greyOpacityFluxDiag ϰ T (fun g ↦ radFlux (I g)))
      (greyCompensationVec ϰ T (fun g ↦ radEnergyDensity c (I g)) (fun g ↦ radFlux (I g)))
      T D tEnd := by
  have hloqd := satisfiesMultigroupLOQD_of_satisfiesMultigroupBTE hc hbte hφ
    hI_cont_t hI_diff_t hdt_cont hI_cont_r hI_diff_r hdr_cont
  refine satisfiesEffectiveGreyLOQD_of_satisfiesMultigroupLOQD hloqd
    (fun g r hr t ht ↦ differentiableAt_radEnergyDensity_time c
      (hI_cont_t g r hr t ht) (hI_diff_t g r hr t ht) (hdt_cont g r hr t ht))
    (fun g r hr t ht ↦ differentiableAt_radFlux_time
      (hI_cont_t g r hr t ht) (hI_diff_t g r hr t ht) (hdt_cont g r hr t ht))
    (fun g r hr t ht ↦ differentiableAt_radFlux_space
      (hI_cont_r g r hr t ht) (hI_diff_r g r hr t ht) (hdr_cont g r hr t ht))
    (fun g r hr t ht α β ↦ differentiableAt_radPressureEntry_space c (hφ g r hr t ht)
      (hI_cont_r g r hr t ht) (hI_diff_r g r hr t ht) (hdr_cont g r hr t ht) α β)
    (fun r hr t ht ↦ ?_) hB_sum_ne hPlanck_sum
  have hcont_sum : ContinuousAt
      (fun x ↦ totalRadEnergy (fun g ↦ radEnergyDensity c (I g)) x t) r := by
    have hfun : (fun x ↦ totalRadEnergy (fun g ↦ radEnergyDensity c (I g)) x t) =
        fun x ↦ ∑ g : Fin G, radEnergyDensity c (I g) x t :=
      funext fun x ↦ totalRadEnergy_def _ x t
    rw [hfun]
    exact continuousAt_finset_sum_at Finset.univ fun g _ ↦ continuousAt_radEnergyDensity_space c
      (hI_cont_r g r hr t ht) (hI_diff_r g r hr t ht) (hdr_cont g r hr t ht)
  exact hcont_sum.eventually_ne (hEtot r hr t ht)

/-- Summing `SatisfiesMultigroupLOQDBC` across frequency groups yields `SatisfiesEffectiveGreyBC`
when `totalRadEnergy E r t ≠ 0` on `∂Γ × [0, tEnd]`. -/
theorem satisfiesEffectiveGreyBC_of_satisfiesMultigroupLOQDBC {G : ℕ} {c : ℝ}
    {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {β fluxIn : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {dGamma : Set (EuclideanSpace ℝ (Fin 3))}
    {nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {tEnd : ℝ}
    (hbc : SatisfiesMultigroupLOQDBC c E F β fluxIn dGamma nGamma tEnd)
    (hEtot : ∀ r ∈ dGamma, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, totalRadEnergy E r t ≠ 0) :
    SatisfiesEffectiveGreyBC c (totalRadEnergy E) (totalRadFlux F)
      (greyBoundaryFactor β E) (totalInflowHalfFlux fluxIn) dGamma nGamma tEnd := by
  rw [satisfiesEffectiveGreyBC_iff]
  intro r hr t ht
  rw [totalRadFlux_def, inner_sum, mul_assoc,
    greyBoundaryFactor_mul_totalRadEnergy (hEtot r hr t ht), totalInflowHalfFlux_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [(satisfiesMultigroupLOQDBC_iff c E F β fluxIn dGamma nGamma tEnd).mp hbc g r hr t ht,
    mul_assoc]

/-- Summing `SatisfiesMultigroupLOQDIC` across frequency groups yields
`SatisfiesEffectiveGreyIC`. -/
theorem satisfiesEffectiveGreyIC_of_satisfiesMultigroupLOQDIC {G : ℕ}
    {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {E0 : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ}
    {F0 : Fin G → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hic : SatisfiesMultigroupLOQDIC E F E0 F0 D) :
    SatisfiesEffectiveGreyIC (totalRadEnergy E) (totalRadFlux F)
      (fun r ↦ ∑ g : Fin G, E0 g r) (fun r ↦ ∑ g : Fin G, F0 g r) D := by
  rw [satisfiesEffectiveGreyIC_iff]
  intro r hr; rw [totalRadEnergy_def, totalRadFlux_def]
  exact ⟨Finset.sum_congr rfl fun g _ ↦
      ((satisfiesMultigroupLOQDIC_iff E F E0 F0 D).mp hic g r hr).1,
    Finset.sum_congr rfl fun g _ ↦
      ((satisfiesMultigroupLOQDIC_iff E F E0 F0 D).mp hic g r hr).2⟩

/-- Exact reformulation of `SatisfiesMEB` in effective grey form `SatisfiesEffectiveGreyMEB`
(Eq. (34), Section 4, line 523). -/
theorem satisfiesEffectiveGreyMEB_of_satisfiesMEB {G : ℕ} {c aR : ℝ} (hc : c ≠ 0)
    {I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {ε : ℝ → ℝ} {ϰ B : Fin G → ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))} {tEnd : ℝ}
    (hmeb : SatisfiesMEB I T ε ϰ B D tEnd)
    (hint : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      Integrable (fun Ω ↦ I g r Ω t) (KineticTransport.sphereMeasure 3))
    (hEtot : ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      totalRadEnergy (fun g ↦ radEnergyDensity c (I g)) r t ≠ 0)
    (hB_sum_ne : ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, ∑ g : Fin G, B g (T r t) ≠ 0)
    (hPlanck_sum : ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      4 * Real.pi * ∑ g : Fin G, B g (T r t) = c * aR * (T r t) ^ 4) :
    SatisfiesEffectiveGreyMEB c aR
      (totalRadEnergy (fun g ↦ radEnergyDensity c (I g)))
      (greyOpacityE ϰ T (fun g ↦ radEnergyDensity c (I g)))
      (greyOpacityB ϰ B T) T ε D tEnd := by
  rw [satisfiesEffectiveGreyMEB_iff]
  intro r hr t ht
  rw [satisfiesMEB_deriv_eq_sum_zerothMoment hmeb (fun g x hx s hs ↦ hint g x hx s hs) hr ht]
  have habs : c * (greyOpacityE ϰ T (fun g ↦ radEnergyDensity c (I g)) r t *
      totalRadEnergy (fun g ↦ radEnergyDensity c (I g)) r t) =
      ∑ g : Fin G, ϰ g (T r t) * zerothMoment (I g) r t := by
    rw [greyOpacityE_mul_totalRadEnergy (hEtot r hr t ht), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [zerothMoment_eq_mul_radEnergyDensity hc (I g) r t]; ring
  have hemis : c * (greyOpacityB ϰ B T r t * aR * (T r t) ^ 4) =
      ∑ g : Fin G, ϰ g (T r t) * (4 * Real.pi * B g (T r t)) := by
    have hrearr : c * (greyOpacityB ϰ B T r t * aR * (T r t) ^ 4) =
        greyOpacityB ϰ B T r t * (c * aR * (T r t) ^ 4) := by ring
    rw [hrearr, ← hPlanck_sum r hr t ht, ← mul_assoc, mul_comm (greyOpacityB ϰ B T r t) _,
      mul_assoc, greyOpacityB_mul_sum_planck (hB_sum_ne r hr t ht), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [mul_sub, habs, hemis, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Total Radiation–Matter Energy Conservation Law**: any coupled solution of
`SatisfiesEffectiveGreyLOQD` and `SatisfiesEffectiveGreyMEB` conserves total energy density:
`∂_t ε(T(r, t)) + ∂_t E(r, t) + ∇ · F(r, t) = 0`. -/
theorem total_energy_conservation_of_effectiveGrey {c aR : ℝ}
    {eTot opacE opacB T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {fTot etaBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {fGrey opacFlux : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {ε : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))} {tEnd : ℝ}
    (hloqd : SatisfiesEffectiveGreyLOQD c aR eTot fTot fGrey opacE opacB opacFlux etaBar T D tEnd)
    (hmeb : SatisfiesEffectiveGreyMEB c aR eTot opacE opacB T ε D tEnd)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ D) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) tEnd) :
    deriv (fun s ↦ ε (T r s)) t + deriv (fun s ↦ eTot r s) t +
      spatialDiv (fun x ↦ fTot x t) r = 0 := by
  have hebal := ((satisfiesEffectiveGreyLOQD_iff c aR eTot fTot fGrey opacE opacB opacFlux
    etaBar T D tEnd).mp hloqd r hr t ht).1
  have hm := (satisfiesEffectiveGreyMEB_iff c aR eTot opacE opacB T ε D tEnd).mp hmeb r hr t ht
  linarith

/-! #### Multilevel operator-form hierarchy (Eq. (37)–Eq. (42)) -/

/-- Paired energy-flux moment state vector `φ = (E, F) ∈ ℝ × ℝ³` for operator-form LOQD systems. -/
def loqdMomentState (eField : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fField : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (eField r t, fField r t)

/-- Unfolding lemma for `loqdMomentState`. -/
theorem loqdMomentState_def (eField : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fField : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    loqdMomentState eField fField r t = (eField r t, fField r t) := by rfl

/-- Spatial-absorption operator `ℳ_g[T, f_g] φ_g` in the operator form of the multigroup LOQD
equations. -/
def multigroupLOQDOp (c : ℝ) (ϰ_g : ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (f_g : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (φ_g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (spatialDiv (fun x ↦ (φ_g x t).2) r + c * ϰ_g (T r t) * (φ_g r t).1,
    c ^ 2 • tensorSpatialDiv (fun x ↦ (φ_g x t).1 • f_g x t) r +
      (c * ϰ_g (T r t)) • (φ_g r t).2)

/-- Unfolding lemma for `multigroupLOQDOp`. -/
theorem multigroupLOQDOp_def (c : ℝ) (ϰ_g : ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (f_g : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (φ_g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    multigroupLOQDOp c ϰ_g T f_g φ_g r t =
      (spatialDiv (fun x ↦ (φ_g x t).2) r + c * ϰ_g (T r t) * (φ_g r t).1,
        c ^ 2 • tensorSpatialDiv (fun x ↦ (φ_g x t).1 • f_g x t) r +
          (c * ϰ_g (T r t)) • (φ_g r t).2) := by rfl

/-- Planckian source vector `q_g[T] = (4π ϰ_g(T) B_g(T), 0)` in Eq. (37). -/
def multigroupLOQDSource (ϰ_g B_g : ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (4 * Real.pi * ϰ_g (T r t) * B_g (T r t), 0)

/-- Unfolding lemma for `multigroupLOQDSource`. -/
theorem multigroupLOQDSource_def (ϰ_g B_g : ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    multigroupLOQDSource ϰ_g B_g T r t = (4 * Real.pi * ϰ_g (T r t) * B_g (T r t), 0) := by rfl

/-- Two-way equivalence between `SatisfiesMultigroupLOQD` and the operator-form equation
`∂_t φ_g + ℳ_g φ_g = q_g` for `c ≠ 0` and time-differentiable moments. -/
theorem satisfiesMultigroupLOQD_iff_operator_form {G : ℕ} {c : ℝ} (hc : c ≠ 0)
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (F : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (f : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ)
    (hE_t : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, DifferentiableAt ℝ (fun s ↦ E g r s) t)
    (hF_t : ∀ g, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, DifferentiableAt ℝ (fun s ↦ F g r s) t) :
    SatisfiesMultigroupLOQD c E F f T ϰ B D tEnd ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        deriv (fun s ↦ loqdMomentState (E g) (F g) r s) t +
          multigroupLOQDOp c (ϰ g) T (f g) (loqdMomentState (E g) (F g)) r t =
          multigroupLOQDSource (ϰ g) (B g) T r t := by
  rw [satisfiesMultigroupLOQD_iff]
  refine ⟨fun h g r hr t ht ↦ ?_, fun h g r hr t ht ↦ ?_⟩
  · have hprod : deriv (fun s ↦ loqdMomentState (E g) (F g) r s) t =
        (deriv (fun s ↦ E g r s) t, deriv (fun s ↦ F g r s) t) :=
      ((hE_t g r hr t ht).hasDerivAt.prodMk (hF_t g r hr t ht).hasDerivAt).deriv
    rcases h g r hr t ht with ⟨he, hm⟩
    rw [hprod, multigroupLOQDOp_def, multigroupLOQDSource_def, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨by simpa only [loqdMomentState_def, add_assoc] using he, ?_⟩
    have hm_scaled := congrArg (c • ·) hm
    simp only [smul_add, smul_smul, smul_zero, mul_one_div_cancel hc, one_smul] at hm_scaled
    simpa only [loqdMomentState_def, sq, add_assoc] using hm_scaled
  · have hprod : deriv (fun s ↦ loqdMomentState (E g) (F g) r s) t =
        (deriv (fun s ↦ E g r s) t, deriv (fun s ↦ F g r s) t) :=
      ((hE_t g r hr t ht).hasDerivAt.prodMk (hF_t g r hr t ht).hasDerivAt).deriv
    have hgt := h g r hr t ht
    rw [hprod, multigroupLOQDOp_def, multigroupLOQDSource_def, Prod.mk_add_mk, Prod.mk.injEq]
      at hgt
    rcases hgt with ⟨he, hm⟩
    refine ⟨by simpa only [loqdMomentState_def, add_assoc] using he, ?_⟩
    have hm_scaled := congrArg ((1 / c) • ·) hm
    simp only [loqdMomentState_def, smul_add, smul_smul, smul_zero] at hm_scaled
    convert hm_scaled using 1
    ext α; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring

/-- Spatial-attenuation operator `ℳ̂ φ̂` in the operator form of the effective grey LOQD
equations. -/
def effectiveGreyLOQDOp (c : ℝ)
    (fGrey opacFlux : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (opacE : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (etaBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (φHat : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (spatialDiv (fun x ↦ (φHat x t).2) r + c * opacE r t * (φHat r t).1,
    c ^ 2 • tensorSpatialDiv (fun x ↦ (φHat x t).1 • fGrey x t) r +
      c • WithLp.toLp 2 ((opacFlux r t).mulVec (φHat r t).2.ofLp) +
      (c * (φHat r t).1) • etaBar r t)

/-- Unfolding lemma for `effectiveGreyLOQDOp`. -/
theorem effectiveGreyLOQDOp_def (c : ℝ)
    (fGrey opacFlux : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (opacE : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (etaBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (φHat : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    effectiveGreyLOQDOp c fGrey opacFlux opacE etaBar φHat r t =
      (spatialDiv (fun x ↦ (φHat x t).2) r + c * opacE r t * (φHat r t).1,
        c ^ 2 • tensorSpatialDiv (fun x ↦ (φHat x t).1 • fGrey x t) r +
          c • WithLp.toLp 2 ((opacFlux r t).mulVec (φHat r t).2.ofLp) +
          (c * (φHat r t).1) • etaBar r t) := by rfl

/-- Grey Stefan–Boltzmann source vector `q̂(T) = (c ⟨ϰ⟩_B a_R T⁴, 0)` in Eq. (39). -/
def effectiveGreyLOQDSource (c aR : ℝ) (opacB T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (c * opacB r t * aR * (T r t) ^ 4, 0)

/-- Unfolding lemma for `effectiveGreyLOQDSource`. -/
theorem effectiveGreyLOQDSource_def (c aR : ℝ) (opacB T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    effectiveGreyLOQDSource c aR opacB T r t = (c * opacB r t * aR * (T r t) ^ 4, 0) := by rfl

/-- Two-way equivalence between `SatisfiesEffectiveGreyLOQD` and the operator-form equation
`∂_t φ̂ + ℳ̂ φ̂ = q̂` for `c ≠ 0` and time-differentiable total moments. -/
theorem satisfiesEffectiveGreyLOQD_iff_operator_form {c aR : ℝ} (hc : c ≠ 0)
    (eTot opacE opacB T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fTot etaBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (fGrey opacFlux : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ)
    (hE_t : ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, DifferentiableAt ℝ (fun s ↦ eTot r s) t)
    (hF_t : ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd, DifferentiableAt ℝ (fun s ↦ fTot r s) t) :
    SatisfiesEffectiveGreyLOQD c aR eTot fTot fGrey opacE opacB opacFlux etaBar T D tEnd ↔
      ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        deriv (fun s ↦ loqdMomentState eTot fTot r s) t +
          effectiveGreyLOQDOp c fGrey opacFlux opacE etaBar (loqdMomentState eTot fTot) r t =
          effectiveGreyLOQDSource c aR opacB T r t := by
  rw [satisfiesEffectiveGreyLOQD_iff]
  refine ⟨fun h r hr t ht ↦ ?_, fun h r hr t ht ↦ ?_⟩
  · have hprod : deriv (fun s ↦ loqdMomentState eTot fTot r s) t =
        (deriv (fun s ↦ eTot r s) t, deriv (fun s ↦ fTot r s) t) :=
      ((hE_t r hr t ht).hasDerivAt.prodMk (hF_t r hr t ht).hasDerivAt).deriv
    rcases h r hr t ht with ⟨he, hm⟩
    rw [hprod, effectiveGreyLOQDOp_def, effectiveGreyLOQDSource_def, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨by simpa only [loqdMomentState_def, add_assoc] using he, ?_⟩
    have hm_scaled := congrArg (c • ·) hm
    simp only [smul_add, smul_smul, smul_zero, mul_one_div_cancel hc, one_smul] at hm_scaled
    simpa only [loqdMomentState_def, sq, add_assoc] using hm_scaled
  · have hprod : deriv (fun s ↦ loqdMomentState eTot fTot r s) t =
        (deriv (fun s ↦ eTot r s) t, deriv (fun s ↦ fTot r s) t) :=
      ((hE_t r hr t ht).hasDerivAt.prodMk (hF_t r hr t ht).hasDerivAt).deriv
    have hrt := h r hr t ht
    rw [hprod, effectiveGreyLOQDOp_def, effectiveGreyLOQDSource_def, Prod.mk_add_mk, Prod.mk.injEq]
      at hrt
    rcases hrt with ⟨he, hm⟩
    refine ⟨by simpa only [loqdMomentState_def, add_assoc] using he, ?_⟩
    have hm_scaled := congrArg ((1 / c) • ·) hm
    simp only [loqdMomentState_def, smul_add, smul_smul, smul_zero] at hm_scaled
    convert hm_scaled using 1
    ext α; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring

/-- Radiation-heating operator `𝒫 φ̂ = c ⟨ϰ⟩_E E` in Eq. (41). -/
def effectiveGreyMEBOp (c : ℝ) (opacE : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (φHat : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  c * opacE r t * (φHat r t).1

/-- Unfolding lemma for `effectiveGreyMEBOp`. -/
theorem effectiveGreyMEBOp_def (c : ℝ) (opacE : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (φHat : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    effectiveGreyMEBOp c opacE φHat r t = c * opacE r t * (φHat r t).1 := by rfl

/-- Thermal-emission sink `q̃(T) = -c ⟨ϰ⟩_B a_R T⁴` in Eq. (41). -/
def effectiveGreyMEBSource (c aR : ℝ) (opacB T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  -(c * opacB r t * aR * (T r t) ^ 4)

/-- Unfolding lemma for `effectiveGreyMEBSource`. -/
theorem effectiveGreyMEBSource_def (c aR : ℝ) (opacB T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    effectiveGreyMEBSource c aR opacB T r t = -(c * opacB r t * aR * (T r t) ^ 4) := by rfl

/-- Two-way equivalence between `SatisfiesEffectiveGreyMEB` and the operator-form equation
`∂_t ε(T) = 𝒫 φ̂ + q̃(T)`. -/
theorem satisfiesEffectiveGreyMEB_iff_operator_form (c aR : ℝ)
    (eTot opacE opacB T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (fTot : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ε : ℝ → ℝ) (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesEffectiveGreyMEB c aR eTot opacE opacB T ε D tEnd ↔
      ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        deriv (fun s ↦ ε (T r s)) t =
          effectiveGreyMEBOp c opacE (loqdMomentState eTot fTot) r t +
            effectiveGreyMEBSource c aR opacB T r t := by
  simp only [satisfiesEffectiveGreyMEB_iff, effectiveGreyMEBOp_def, effectiveGreyMEBSource_def,
    loqdMomentState_def]
  exact ⟨fun h r hr t ht ↦ by linarith [h r hr t ht], fun h r hr t ht ↦ by linarith [h r hr t ht]⟩

end EffectiveGreySystem

attribute [nolint defsWithUnderscore] totalRadEnergy totalRadFlux greyEddingtonTensor greyOpacityE
  greyOpacityB greyOpacityFluxComp greyOpacityFluxDiag greyCompensationVec greyBoundaryFactor
  totalInflowHalfFlux SatisfiesEffectiveGreyLOQD SatisfiesEffectiveGreyBC SatisfiesEffectiveGreyIC
  SatisfiesEffectiveGreyMEB loqdMomentState multigroupLOQDOp multigroupLOQDSource
  effectiveGreyLOQDOp effectiveGreyLOQDSource effectiveGreyMEBOp effectiveGreyMEBSource

end Papers.arxiv_2308_15375
