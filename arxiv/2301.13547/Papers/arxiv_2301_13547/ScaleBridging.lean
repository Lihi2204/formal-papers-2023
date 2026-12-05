module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. C. M. Rocha, P. Kerfriden, F. P. van
   der Meer, "Machine learning of evolving physics-based material models for multiscale solid
   mechanics", arXiv:2301.13547 (v1), https://arxiv.org/abs/2301.13547. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Poromechanics
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Order Computational Homogenization ($\mathrm{FE}^2$) and History-Dependent Constitutive Laws

Formalization of Section 2 of Rocha, Kerfriden, and van der Meer (`arXiv:2301.13547v1`), built over
`PaperLib.Analysis.Matrix.ContinuumStrain` and `PaperLib.Analysis.Elasticity.Poromechanics`:

1. **First-order two-scale displacement ansatz (`Papers.arxiv_2301_13547.microDisplacement`)**:
   $\mathbf{u}^\omega(\mathbf{x}^\omega) = \boldsymbol{\varepsilon}^\Omega \mathbf{x}^\omega +
   \widetilde{\mathbf{u}}(\mathbf{x}^\omega)$, with exact Fréchet derivative
   and linearized microscopic strain decomposition
   $\boldsymbol{\varepsilon}^\omega(\mathbf{x}^\omega) = \boldsymbol{\varepsilon}^\Omega +
   \boldsymbol{\varepsilon}(\nabla \widetilde{\mathbf{u}}(\mathbf{x}^\omega))$ for symmetric
   macroscopic strain $\boldsymbol{\varepsilon}^\Omega$.
2. **Microscopic and macroscopic small-strain equilibrium
   (`Papers.arxiv_2301_13547.SatisfiesSmallStrainEquilibrium`)**:
   $\nabla \cdot \boldsymbol{\sigma} = \mathbf{0}$ and
   $\boldsymbol{\varepsilon} = \frac{1}{2}(\nabla \mathbf{u} + (\nabla \mathbf{u})^\top)$ via
   `Elasticity.tensorDiv` and `Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)`.
3. **Volume-averaged stress and strain homogenization (`Papers.arxiv_2301_13547.volumeAverage`,
   `Papers.arxiv_2301_13547.matrixVolumeAverage`,
   `Papers.arxiv_2301_13547.homogenizedStress`)**:
   $\boldsymbol{\sigma}^\Omega =
   \frac{1}{|\omega|} \int_\omega \boldsymbol{\sigma}^\omega\,\mathrm{d}\omega$, proving
   preservation of symmetry, exact recovery of macroscopic strain
   under zero-mean strain fluctuation
   ($\int_\omega \boldsymbol{\varepsilon}(\nabla\widetilde{\mathbf{u}}) = 0$),
   and the **Hill–Mandel macrohomogeneity theorem**, proved as the classical continuum-mechanics
   consequence of `\label{EQfe2disp}`, microscopic equilibrium (lines 227–231), and
   `\label{EQfe2stress}` (not explicitly displayed as an equation in `paper.tex`): under
   microscopic equilibrium $\nabla \cdot \boldsymbol{\sigma}^\omega = \mathbf{0}$ and vanishing
   boundary power of fluctuations
   $\int_\omega \mathrm{div}(\boldsymbol{\sigma}^\omega \widetilde{\mathbf{u}}) = 0$, the
   volume-averaged microscopic stress power equals the macroscopic stress power
   $\frac{1}{|\omega|} \int_\omega
   \langle \boldsymbol{\sigma}^\omega, \boldsymbol{\varepsilon}^\omega \rangle_{\mathrm{F}}
   = \langle \boldsymbol{\sigma}^\Omega, \boldsymbol{\varepsilon}^\Omega \rangle_{\mathrm{F}}$,
   together with a non-degenerate 3D witness
   (`Papers.arxiv_2301_13547.exists_hill_mandel_witness`).
4. **History-dependent internal-variable constitutive operators
   (`Papers.arxiv_2301_13547.ConstitutiveModel`)**:
   $\boldsymbol{\alpha}_t =
   \mathcal{A}(\boldsymbol{\varepsilon}_t, \boldsymbol{\alpha}_{t-1}, \boldsymbol{\theta})$,
   $\boldsymbol{\sigma}_t =
   \mathcal{S}(\boldsymbol{\varepsilon}_t, \boldsymbol{\alpha}_t, \boldsymbol{\theta})$,
   multi-phase block concatenation (`ConstitutiveModel.prod`,
   `ConstitutiveModel.piModel`), trajectory unrolling (`ConstitutiveModel.unrollState`,
   `ConstitutiveModel.unrollStress`), and contrast between physical rest-invariance
   (`IsRestInvariant`) and non-stationary recurrent latent drift (Section 2.3).

## Main declarations

- `Papers.arxiv_2301_13547.microDisplacement`,
  `Papers.arxiv_2301_13547.deformationMatrix_microDisplacement`,
  `Papers.arxiv_2301_13547.smallStrainField`, `Papers.arxiv_2301_13547.microStrain`,
  `Papers.arxiv_2301_13547.microStrain_eq_add_fluctuation`,
  `Papers.arxiv_2301_13547.SatisfiesSmallStrainEquilibrium`.
- `Papers.arxiv_2301_13547.volumeAverage`, `Papers.arxiv_2301_13547.matrixVolumeAverage`,
  `Papers.arxiv_2301_13547.homogenizedStress`,
  `Papers.arxiv_2301_13547.isSymm_homogenizedStress`,
  `Papers.arxiv_2301_13547.volumeAverage_microStrain_eq_of_zero_fluctuation`,
  `Papers.arxiv_2301_13547.hill_mandel_macrohomogeneity`,
  `Papers.arxiv_2301_13547.exists_hill_mandel_witness`.
- `Papers.arxiv_2301_13547.ConstitutiveModel`, `Papers.arxiv_2301_13547.ConstitutiveModel.prod`,
  `Papers.arxiv_2301_13547.ConstitutiveModel.piModel`,
  `Papers.arxiv_2301_13547.ConstitutiveModel.unrollState`,
  `Papers.arxiv_2301_13547.ConstitutiveModel.unrollStress`,
  `Papers.arxiv_2301_13547.ConstitutiveModel.IsRestInvariant`,
  `Papers.arxiv_2301_13547.ConstitutiveModel.unrollStress_const_of_isRestInvariant`,
  `Papers.arxiv_2301_13547.exists_recurrent_rest_drift_witness`.

## Source correspondence

- `paper.tex`, Section 2:
  - Subsection 2.1 (`\label{SEfe2primer}`, lines 216–255): `\label{EQfe2disp}`, unnumbered micro
    and macro equilibrium equations (lines 227–231, 244–248); Hill–Mandel macrohomogeneity is
    derived as the classical continuum-mechanics consequence of these relations (not explicitly
    displayed in `paper.tex`).
  - Subsections 2.2–2.3 (`\label{SEfe2surrogates}`, lines 256–308):
    unrolled trajectory state space and rest-step stress invariance vs. recurrent latent drift.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_13547

open Elasticity Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace ENNReal

/-! ### 1. First-Order Two-Scale Kinematics and Small-Strain Equilibrium -/

section ScaleSeparation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First-order $\mathrm{FE}^2$ microscopic displacement ansatz:
$\mathbf{u}^\omega(\mathbf{x}^\omega) = \boldsymbol{\varepsilon}^\Omega \mathbf{x}^\omega +
\widetilde{\mathbf{u}}(\mathbf{x}^\omega)$. -/
noncomputable def microDisplacement (εMacro : Matrix ι ι ℝ)
    (uFluct : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  εMacro.toEuclideanLin x + uFluct x

theorem microDisplacement_def (εMacro : Matrix ι ι ℝ)
    (uFluct : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    microDisplacement εMacro uFluct x = εMacro.toEuclideanLin x + uFluct x := rfl

@[simp, grind =]
theorem microDisplacement_zero_fluctuation (εMacro : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    microDisplacement εMacro 0 x = εMacro.toEuclideanLin x := by
  simp [microDisplacement_def]

/-- Exact Jacobian (`Matrix.deformationMatrix`) of the microscopic displacement field:
$\nabla \mathbf{u}^\omega(\mathbf{x}) =
\boldsymbol{\varepsilon}^\Omega + \nabla \widetilde{\mathbf{u}}(\mathbf{x})$. -/
theorem deformationMatrix_microDisplacement (εMacro : Matrix ι ι ℝ)
    {uFluct : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hu : DifferentiableAt ℝ uFluct x) :
    Matrix.deformationMatrix (microDisplacement εMacro uFluct) x =
      εMacro + Matrix.deformationMatrix uFluct x := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ εMacro.toEuclideanLin y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) εMacro) x :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) εMacro).hasFDerivAt
  have hfluct : HasFDerivAt uFluct
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.deformationMatrix uFluct x)) x := by
    have hf := hu.hasFDerivAt
    have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.deformationMatrix uFluct x) =
        fderiv ℝ uFluct x := by
      ext v i
      change ((Matrix.deformationMatrix uFluct x).toEuclideanLin v) i = (fderiv ℝ uFluct x v) i
      rw [Matrix.deformationMatrix_mulVec]
    rwa [heq]
  have hsum : HasFDerivAt (microDisplacement εMacro uFluct)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (εMacro + Matrix.deformationMatrix uFluct x)) x := by
    have hmap :
        Matrix.toEuclideanCLM (𝕜 := ℝ) (εMacro + Matrix.deformationMatrix uFluct x) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) εMacro +
            Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.deformationMatrix uFluct x) :=
      map_add (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) _ _
    rw [hmap]
    exact hlin.add hfluct
  exact Matrix.deformationMatrix_eq_of_hasFDerivAt hsum

/-- Linearized small-strain field $\boldsymbol{\varepsilon}(\mathbf{u})(\mathbf{x}) =
\frac{1}{2}(\nabla \mathbf{u}(\mathbf{x}) + (\nabla \mathbf{u}(\mathbf{x}))^\top)$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def smallStrainField (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)

theorem smallStrainField_def (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    smallStrainField u x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := rfl

theorem isSymm_smallStrainField (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : (smallStrainField u x).IsSymm :=
  Matrix.isSymm_infinitesimalStrain _

/-- Microscopic strain field $\boldsymbol{\varepsilon}^\omega(\mathbf{x}^\omega)$ induced by
`microDisplacement εMacro uFluct`. -/
noncomputable def microStrain (εMacro : Matrix ι ι ℝ)
    (uFluct : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  smallStrainField (microDisplacement εMacro uFluct) x

theorem microStrain_def (εMacro : Matrix ι ι ℝ)
    (uFluct : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    microStrain εMacro uFluct x = smallStrainField (microDisplacement εMacro uFluct) x := rfl

/-- For a symmetric macroscopic strain $\boldsymbol{\varepsilon}^\Omega$, the microscopic strain
splits additively into $\boldsymbol{\varepsilon}^\Omega +
\boldsymbol{\varepsilon}(\nabla \widetilde{\mathbf{u}}(\mathbf{x}))$. -/
theorem microStrain_eq_add_fluctuation {εMacro : Matrix ι ι ℝ} (hε : εMacro.IsSymm)
    {uFluct : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hu : DifferentiableAt ℝ uFluct x) :
    microStrain εMacro uFluct x = εMacro + smallStrainField uFluct x := by
  rw [microStrain_def, smallStrainField_def, smallStrainField_def,
    deformationMatrix_microDisplacement εMacro hu, Matrix.infinitesimalStrain_add,
    Matrix.infinitesimalStrain_eq_self_of_isSymm hε]

/-- Strong small-strain static equilibrium on a domain `Ω`:
$\nabla \cdot \boldsymbol{\sigma} = \mathbf{0}$ and
$\boldsymbol{\varepsilon} = \frac{1}{2}(\nabla \mathbf{u} + (\nabla \mathbf{u})^\top)$
(Section 2.1, lines 227–231 and 244–248). -/
def SatisfiesSmallStrainEquilibrium (Ω : Set (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ε σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : Prop :=
  (∀ x ∈ Ω, Elasticity.tensorDiv σ x = 0) ∧
    (∀ x ∈ Ω, ε x = smallStrainField u x)

@[simp, grind =]
theorem satisfiesSmallStrainEquilibrium_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ε σ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} :
    SatisfiesSmallStrainEquilibrium Ω u ε σ ↔
      (∀ x ∈ Ω, Elasticity.tensorDiv σ x = 0) ∧
        (∀ x ∈ Ω, ε x = smallStrainField u x) := Iff.rfl

end ScaleSeparation

/-! ### 2. Volume-Averaged Homogenization and Hill–Mandel Macrohomogeneity -/

section VolumeAverageBasic

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Volume average $\frac{1}{\mu(\omega)} \int_\omega f\,\mathrm{d}\mu$ of a normed-space-valued
field over a microscopic RVE domain $\omega$. -/
noncomputable def volumeAverage (ω : Set X) (μ : Measure X) (f : X → E) : E :=
  (μ.real ω)⁻¹ • ∫ x in ω, f x ∂μ

theorem volumeAverage_def (ω : Set X) (μ : Measure X) (f : X → E) :
    volumeAverage ω μ f = (μ.real ω)⁻¹ • ∫ x in ω, f x ∂μ := rfl

/-- Volume average of a constant field on a domain of positive finite measure equals the
constant. -/
theorem volumeAverage_const [CompleteSpace E] {ω : Set X} {μ : Measure X}
    (hpos : 0 < μ.real ω) (c : E) :
    volumeAverage ω μ (fun _ ↦ c) = c := by
  rw [volumeAverage_def, MeasureTheory.setIntegral_const, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

/-- Entrywise volume average $\frac{1}{\mu(\omega)} \int_\omega A\,\mathrm{d}\mu$ of a
matrix-valued field over a microscopic RVE domain $\omega$, defined entrywise so `Matrix ι ι ℝ`
requires no global norm instance. -/
noncomputable def matrixVolumeAverage {ι : Type*} (ω : Set X) (μ : Measure X)
    (A : X → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ volumeAverage ω μ (fun x ↦ A x i j)

theorem matrixVolumeAverage_def {ι : Type*} (ω : Set X) (μ : Measure X)
    (A : X → Matrix ι ι ℝ) :
    matrixVolumeAverage ω μ A =
      Matrix.of fun i j ↦ volumeAverage ω μ (fun x ↦ A x i j) := rfl

@[simp, grind =]
theorem matrixVolumeAverage_apply {ι : Type*} (ω : Set X) (μ : Measure X)
    (A : X → Matrix ι ι ℝ) (i j : ι) :
    matrixVolumeAverage ω μ A i j = (μ.real ω)⁻¹ * ∫ x in ω, A x i j ∂μ := by
  simp [matrixVolumeAverage_def, volumeAverage_def, smul_eq_mul]

/-- Homogenized macroscopic stress:
$\boldsymbol{\sigma}^\Omega =
\frac{1}{|\omega|} \int_\omega \boldsymbol{\sigma}^\omega\,\mathrm{d}\omega$,
defined as `matrixVolumeAverage ω μ σMicro`. -/
noncomputable def homogenizedStress {ι : Type*} (ω : Set X) (μ : Measure X)
    (σMicro : X → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  matrixVolumeAverage ω μ σMicro

theorem homogenizedStress_def {ι : Type*} (ω : Set X) (μ : Measure X)
    (σMicro : X → Matrix ι ι ℝ) :
    homogenizedStress ω μ σMicro =
      Matrix.of fun i j ↦ volumeAverage ω μ (fun x ↦ σMicro x i j) := rfl

@[simp, grind =]
theorem homogenizedStress_apply {ι : Type*} (ω : Set X) (μ : Measure X)
    (σMicro : X → Matrix ι ι ℝ) (i j : ι) :
    homogenizedStress ω μ σMicro i j = (μ.real ω)⁻¹ * ∫ x in ω, σMicro x i j ∂μ := by
  simp [homogenizedStress, matrixVolumeAverage_apply]

/-- Homogenized stress of a spatially uniform microscopic stress `σ₀` on an RVE of positive finite
measure is `σ₀`. -/
theorem homogenizedStress_const {ι : Type*} {ω : Set X} {μ : Measure X}
    (hpos : 0 < μ.real ω) (σ₀ : Matrix ι ι ℝ) :
    homogenizedStress ω μ (fun _ ↦ σ₀) = σ₀ := by
  ext i j
  change volumeAverage ω μ (fun _ ↦ σ₀ i j) = σ₀ i j
  exact volumeAverage_const hpos (σ₀ i j)

/-- Pointwise symmetry of the microscopic stress implies symmetry of the homogenized macroscopic
stress. -/
theorem isSymm_homogenizedStress {ι : Type*} (ω : Set X) (μ : Measure X)
    {σMicro : X → Matrix ι ι ℝ} (hσ : ∀ x, (σMicro x).IsSymm) :
    (homogenizedStress ω μ σMicro).IsSymm := by
  ext i j
  simp only [transpose_apply, homogenizedStress_apply]
  have hfun : (fun x ↦ σMicro x j i) = fun x ↦ σMicro x i j :=
    funext fun x ↦ (hσ x).apply i j
  rw [hfun]

end VolumeAverageBasic

section Homogenization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Kinematic strain-averaging consistency: if the fluctuation strain has zero integral over `ω`
(as enforced by linear displacement or periodic RVE boundary conditions), then the volume-averaged
microscopic strain equals the prescribed symmetric macroscopic strain
$\boldsymbol{\varepsilon}^\Omega$. -/
theorem volumeAverage_microStrain_eq_of_zero_fluctuation
    {ω : Set (EuclideanSpace ℝ ι)} {μ : Measure (EuclideanSpace ℝ ι)}
    (hω : MeasurableSet ω) (hpos : 0 < μ.real ω) (hfin : μ ω ≠ ⊤)
    {εMacro : Matrix ι ι ℝ} (hε : εMacro.IsSymm)
    {uFluct : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ x ∈ ω, DifferentiableAt ℝ uFluct x)
    (hint : ∀ i j, IntegrableOn (fun x ↦ smallStrainField uFluct x i j) ω μ)
    (hzero : ∀ i j, ∫ x in ω, smallStrainField uFluct x i j ∂μ = 0) :
    matrixVolumeAverage ω μ (microStrain εMacro uFluct) = εMacro := by
  have : Fact (μ ω < ⊤) := ⟨lt_top_iff_ne_top.mpr hfin⟩
  ext i j
  rw [matrixVolumeAverage_apply]
  have hcongr :
      ∫ x in ω, microStrain εMacro uFluct x i j ∂μ =
        ∫ x in ω, (εMacro i j + smallStrainField uFluct x i j) ∂μ :=
    setIntegral_congr_fun hω fun x hx ↦ by
      rw [microStrain_eq_add_fluctuation hε (hu x hx), Matrix.add_apply]
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ ι ↦ εMacro i j) ω μ :=
    integrableOn_const hfin
  rw [hcongr, integral_add hconst_int (hint i j), setIntegral_const, smul_eq_mul, hzero i j,
    add_zero, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private lemma integrableOn_sum_aux {X α : Type*} [MeasurableSpace X] (s : Finset α)
    {ω : Set X} {μ : Measure X} {f : α → X → ℝ}
    (hf : ∀ a ∈ s, IntegrableOn (f a) ω μ) :
    IntegrableOn (fun x ↦ ∑ a ∈ s, f a x) ω μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma setIntegral_sum_aux {X α : Type*} [MeasurableSpace X] (s : Finset α)
    {ω : Set X} {μ : Measure X} {f : α → X → ℝ}
    (hf : ∀ a ∈ s, IntegrableOn (f a) ω μ) :
    (∫ x in ω, (∑ a ∈ s, f a x) ∂μ) = ∑ a ∈ s, ∫ x in ω, f a x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfn, integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_sum_aux s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb), Finset.sum_insert ha]

/-- **Hill–Mandel macrohomogeneity identity**, proved as the classical continuum-mechanics
consequence of `\label{EQfe2disp}`, microscopic equilibrium (lines 227–231), and
`\label{EQfe2stress}` (not explicitly displayed as an equation in `paper.tex`): if
$\boldsymbol{\sigma}^\omega$ is symmetric and satisfies
$\nabla \cdot \boldsymbol{\sigma}^\omega = \mathbf{0}$ on $\omega$, and the fluctuation boundary
work $\int_\omega \mathrm{div}(\boldsymbol{\sigma}^\omega \widetilde{\mathbf{u}}) = 0$
vanishes, then the volume-averaged microscopic stress–strain work equals the macroscopic pairing
$\langle \boldsymbol{\sigma}^\Omega, \boldsymbol{\varepsilon}^\Omega \rangle_{\mathrm{F}}$. -/
theorem hill_mandel_macrohomogeneity
    {ω : Set (EuclideanSpace ℝ ι)} {μ : Measure (EuclideanSpace ℝ ι)}
    (hω : MeasurableSet ω)
    {εMacro : Matrix ι ι ℝ} (hε : εMacro.IsSymm)
    {uFluct : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σMicro : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hσ_diff : ∀ x ∈ ω, ∀ i j, DifferentiableAt ℝ (fun y ↦ σMicro y i j) x)
    (hu_diff : ∀ x ∈ ω, DifferentiableAt ℝ uFluct x)
    (hσ_symm : ∀ x, (σMicro x).IsSymm)
    (heq : ∀ x ∈ ω, Elasticity.tensorDiv σMicro x = 0)
    (hσ_int : ∀ i j, IntegrableOn (fun x ↦ σMicro x i j) ω μ)
    (hpair_fluct :
      IntegrableOn (fun x ↦ ⟪σMicro x, smallStrainField uFluct x⟫_ℝ) ω μ)
    (hbdy :
      ∫ x in ω, Elasticity.vectorDiv (fun y ↦ (σMicro y).toEuclideanLin (uFluct y)) x ∂μ = 0) :
    volumeAverage ω μ (fun x ↦ ⟪σMicro x, microStrain εMacro uFluct x⟫_ℝ) =
      ⟪homogenizedStress ω μ σMicro, εMacro⟫_ℝ := by
  have hdiv_int : IntegrableOn (fun x ↦ ⟪Elasticity.tensorDiv σMicro x, uFluct x⟫_ℝ) ω μ := by
    have h0 : IntegrableOn (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) ω μ := integrableOn_zero
    exact h0.congr_fun (fun x hx ↦ by rw [heq x hx, inner_zero_left]) hω
  have hdiv_zero : ∫ x in ω, ⟪Elasticity.tensorDiv σMicro x, uFluct x⟫_ℝ ∂μ = 0 := by
    have hcongr :
        ∫ x in ω, ⟪Elasticity.tensorDiv σMicro x, uFluct x⟫_ℝ ∂μ =
          ∫ _ in ω, (0 : ℝ) ∂μ :=
      setIntegral_congr_fun hω fun x hx ↦ by rw [heq x hx, inner_zero_left]
    rw [hcongr, integral_zero]
  have hibp := Elasticity.integral_tensorDiv_inner_eq_infinitesimalStrain
    hω hσ_diff hu_diff hσ_symm hdiv_int hpair_fluct
  have hfluct_work : ∫ x in ω, ⟪σMicro x, smallStrainField uFluct x⟫_ℝ ∂μ = 0 := by
    change ∫ x in ω,
      ⟪σMicro x, Matrix.infinitesimalStrain (Matrix.deformationMatrix uFluct x)⟫_ℝ ∂μ = 0
    linarith [hibp, hdiv_zero, hbdy]
  have hmacro_int : IntegrableOn (fun x ↦ ⟪σMicro x, εMacro⟫_ℝ) ω μ := by
    have hfn : (fun x ↦ ⟪σMicro x, εMacro⟫_ℝ) =
        fun x ↦ ∑ i : ι, ∑ j : ι, σMicro x i j * εMacro i j :=
      funext fun x ↦ Matrix.frobenius_real_inner_eq_sum_mul _ _
    rw [hfn]
    exact integrableOn_sum_aux Finset.univ fun i _ ↦
      integrableOn_sum_aux Finset.univ fun j _ ↦ (hσ_int i j).mul_const (εMacro i j)
  have hsplit :
      ∫ x in ω, ⟪σMicro x, microStrain εMacro uFluct x⟫_ℝ ∂μ =
        (∫ x in ω, ⟪σMicro x, εMacro⟫_ℝ ∂μ) +
          ∫ x in ω, ⟪σMicro x, smallStrainField uFluct x⟫_ℝ ∂μ := by
    rw [← integral_add hmacro_int hpair_fluct]
    refine setIntegral_congr_fun hω fun x hx ↦ ?_
    rw [microStrain_eq_add_fluctuation hε (hu_diff x hx), inner_add_right]
  rw [volumeAverage_def, smul_eq_mul, hsplit, hfluct_work, add_zero]
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  have hsum_int :
      ∫ x in ω, ⟪σMicro x, εMacro⟫_ℝ ∂μ =
        ∑ i : ι, ∑ j : ι, (∫ x in ω, σMicro x i j ∂μ) * εMacro i j := by
    have hfn : (fun x ↦ ⟪σMicro x, εMacro⟫_ℝ) =
        fun x ↦ ∑ i : ι, ∑ j : ι, σMicro x i j * εMacro i j :=
      funext fun x ↦ Matrix.frobenius_real_inner_eq_sum_mul _ _
    rw [hfn]
    have h1 := setIntegral_sum_aux (Finset.univ : Finset ι)
      (f := fun i x ↦ ∑ j : ι, σMicro x i j * εMacro i j)
      (fun i _ ↦ integrableOn_sum_aux Finset.univ fun j _ ↦ (hσ_int i j).mul_const _)
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 := setIntegral_sum_aux (Finset.univ : Finset ι)
      (f := fun j x ↦ σMicro x i j * εMacro i j)
      (fun j _ ↦ (hσ_int i j).mul_const _)
    rw [h2]
    exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const (εMacro i j) _
  rw [hsum_int, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [homogenizedStress_apply]
  ring

end Homogenization

/-- Concrete non-degenerate 3D intended-domain witness verifying simultaneous satisfiability of
every hypothesis of `SatisfiesSmallStrainEquilibrium`,
`volumeAverage_microStrain_eq_of_zero_fluctuation`, and `hill_mandel_macrohomogeneity` on the unit
ball in `EuclideanSpace ℝ (Fin 3)` under Lebesgue measure with nonzero macroscopic stress power. -/
theorem exists_hill_mandel_witness :
    ∃ (ω : Set (EuclideanSpace ℝ (Fin 3)))
      (εMacro : Matrix (Fin 3) (Fin 3) ℝ)
      (uFluct : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (σMicro : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ),
      MeasurableSet ω ∧ 0 < volume.real ω ∧ volume ω ≠ ⊤ ∧
      εMacro ≠ 0 ∧ εMacro.IsSymm ∧
      SatisfiesSmallStrainEquilibrium ω (microDisplacement εMacro uFluct)
        (microStrain εMacro uFluct) σMicro ∧
      matrixVolumeAverage ω volume (microStrain εMacro uFluct) = εMacro ∧
      volumeAverage ω volume (fun x ↦ ⟪σMicro x, microStrain εMacro uFluct x⟫_ℝ) =
        ⟪homogenizedStress ω volume σMicro, εMacro⟫_ℝ ∧
      ⟪homogenizedStress ω volume σMicro, εMacro⟫_ℝ ≠ 0 := by
  let ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
  let εMacro : Matrix (Fin 3) (Fin 3) ℝ := 1
  let uFluct : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0, 0]
  let σMicro : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hω : MeasurableSet ω := Metric.isClosed_closedBall.measurableSet
  have hfin : volume ω ≠ ⊤ :=
    (MeasureTheory.measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1)).ne
  have hpos : 0 < volume.real ω := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one)
        (measure_mono Metric.ball_subset_closedBall)).ne' hfin
  have hε_ne : εMacro ≠ 0 := by
    intro h; simpa [εMacro] using congr_fun (congr_fun h 0) 0
  have hε_symm : εMacro.IsSymm := Matrix.isSymm_one
  have heq : ∀ x ∈ ω, Elasticity.tensorDiv σMicro x = 0 := fun x _ ↦ by
    ext i; simp [Elasticity.tensorDiv_apply, σMicro]
  have hsmall_zero : ∀ x, smallStrainField uFluct x = 0 := fun x ↦ by
    simp [smallStrainField_def, Matrix.deformationMatrix_def, uFluct, fderiv_const_apply,
      Matrix.infinitesimalStrain_zero]
  have havg_strain : matrixVolumeAverage ω volume (microStrain εMacro uFluct) = εMacro :=
    volumeAverage_microStrain_eq_of_zero_fluctuation hω hpos hfin hε_symm
      (fun _ _ ↦ differentiableAt_const _) (fun i j ↦ by simp [hsmall_zero])
      (fun i j ↦ by simp [hsmall_zero])
  have hbdy :
      ∫ x in ω, Elasticity.vectorDiv (fun y ↦ (σMicro y).toEuclideanLin (uFluct y)) x ∂volume =
        0 := by
    have hfn : ∀ x, Elasticity.vectorDiv (fun y ↦ (σMicro y).toEuclideanLin (uFluct y)) x = 0 :=
      fun x ↦ by
        simp [Elasticity.vectorDiv_def, Matrix.deformationMatrix_def, σMicro, uFluct,
          fderiv_const_apply]
    simp [hfn]
  have hhm :
      volumeAverage ω volume (fun x ↦ ⟪σMicro x, microStrain εMacro uFluct x⟫_ℝ) =
        ⟪homogenizedStress ω volume σMicro, εMacro⟫_ℝ :=
    hill_mandel_macrohomogeneity hω hε_symm (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun _ _ ↦ differentiableAt_const _) (fun _ ↦ Matrix.isSymm_one.smul (2 : ℝ)) heq
      (fun _ _ ↦ integrableOn_const hfin) (by simp [hsmall_zero]) hbdy
  have hpower_ne : ⟪homogenizedStress ω volume σMicro, εMacro⟫_ℝ ≠ 0 := by
    rw [homogenizedStress_const hpos ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)),
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp [εMacro, Fin.sum_univ_three]
    norm_num
  exact ⟨ω, εMacro, uFluct, σMicro, hω, hpos, hfin, hε_ne, hε_symm, ⟨heq, fun _ _ ↦ rfl⟩,
    havg_strain, hhm, hpower_ne⟩

/-! ### 3. Internal-Variable Constitutive Models and Trajectory Unrolling -/

section ConstitutiveModelSec

/-- General discrete-time physics-based constitutive update operator (`\label{EQgeneralmodel}` and
`\label{EQgeneralmodel2}`):
$\boldsymbol{\alpha}_t =
\mathcal{A}(\boldsymbol{\varepsilon}_t, \boldsymbol{\alpha}_{t-1}, \boldsymbol{\theta})$,
$\boldsymbol{\sigma}_t =
\mathcal{S}(\boldsymbol{\varepsilon}_t, \boldsymbol{\alpha}_t, \boldsymbol{\theta})$. -/
@[ext]
structure ConstitutiveModel (Strain Stress State Param : Type*) where
  /-- Internal-variable evolution operator $\mathcal{A}(\varepsilon_t, \alpha_{t-1}, \theta)$. -/
  updateState : Strain → State → Param → State
  /-- Stress evaluation operator $\mathcal{S}(\varepsilon_t, \alpha_t, \theta)$. -/
  evalStress : Strain → State → Param → Stress

/-- Prepend `k` constant steps of value `c` before `f : ℕ → α`. -/
def prependConst {α : Type*} (k : ℕ) (c : α) (f : ℕ → α) (t : ℕ) : α :=
  if t < k then c else f (t - k)

@[simp, grind =]
theorem prependConst_lt {α : Type*} (k : ℕ) (c : α) (f : ℕ → α) {t : ℕ} (ht : t < k) :
    prependConst k c f t = c := by
  simp [prependConst, ht]

@[simp, grind =]
theorem prependConst_add {α : Type*} (k : ℕ) (c : α) (f : ℕ → α) (t : ℕ) :
    prependConst k c f (k + t) = f t := by
  have hnot : ¬ k + t < k := by omega
  simp [prependConst, hnot]

namespace ConstitutiveModel

variable {Strain Stress State Param : Type*}

/-- One-step state-and-stress update $(\alpha_t, \sigma_t)$ of `M` at strain `ε`, previous state
`αOld`, and parameters `θ`. -/
def step (M : ConstitutiveModel Strain Stress State Param)
    (ε : Strain) (αOld : State) (θ : Param) : State × Stress :=
  let αNew := M.updateState ε αOld θ
  (αNew, M.evalStress ε αNew θ)

@[simp, grind =]
theorem step_fst (M : ConstitutiveModel Strain Stress State Param)
    (ε : Strain) (αOld : State) (θ : Param) :
    (M.step ε αOld θ).1 = M.updateState ε αOld θ := rfl

@[simp, grind =]
theorem step_snd (M : ConstitutiveModel Strain Stress State Param)
    (ε : Strain) (αOld : State) (θ : Param) :
    (M.step ε αOld θ).2 = M.evalStress ε (M.updateState ε αOld θ) θ := rfl

/-- Block-diagonal product of two constitutive models for distinct microscopic phases
(Section 2.1, line 241: $\mathcal{A}$ and $\mathcal{S}$ split into blocks with concatenated
internal variables $\boldsymbol{\alpha}^\omega$). -/
def prod {Strain₁ Stress₁ State₁ Param₁ Strain₂ Stress₂ State₂ Param₂ : Type*}
    (M₁ : ConstitutiveModel Strain₁ Stress₁ State₁ Param₁)
    (M₂ : ConstitutiveModel Strain₂ Stress₂ State₂ Param₂) :
    ConstitutiveModel (Strain₁ × Strain₂) (Stress₁ × Stress₂) (State₁ × State₂)
      (Param₁ × Param₂) where
  updateState ε α θ := (M₁.updateState ε.1 α.1 θ.1, M₂.updateState ε.2 α.2 θ.2)
  evalStress ε α θ := (M₁.evalStress ε.1 α.1 θ.1, M₂.evalStress ε.2 α.2 θ.2)

@[simp, grind =]
theorem prod_updateState {Strain₁ Stress₁ State₁ Param₁ Strain₂ Stress₂ State₂ Param₂ : Type*}
    (M₁ : ConstitutiveModel Strain₁ Stress₁ State₁ Param₁)
    (M₂ : ConstitutiveModel Strain₂ Stress₂ State₂ Param₂)
    (ε : Strain₁ × Strain₂) (α : State₁ × State₂) (θ : Param₁ × Param₂) :
    (M₁.prod M₂).updateState ε α θ =
      (M₁.updateState ε.1 α.1 θ.1, M₂.updateState ε.2 α.2 θ.2) := rfl

@[simp, grind =]
theorem prod_evalStress {Strain₁ Stress₁ State₁ Param₁ Strain₂ Stress₂ State₂ Param₂ : Type*}
    (M₁ : ConstitutiveModel Strain₁ Stress₁ State₁ Param₁)
    (M₂ : ConstitutiveModel Strain₂ Stress₂ State₂ Param₂)
    (ε : Strain₁ × Strain₂) (α : State₁ × State₂) (θ : Param₁ × Param₂) :
    (M₁.prod M₂).evalStress ε α θ =
      (M₁.evalStress ε.1 α.1 θ.1, M₂.evalStress ε.2 α.2 θ.2) := rfl

/-- Indexed multi-Gauss-point / multi-phase concatenation of constitutive models over a collection
of quadrature points `g : G` (`\label{EQgeneralmodel}`, line 241). -/
def piModel {G : Type*} {StrainG StressG StateG ParamG : G → Type*}
    (M : ∀ g : G, ConstitutiveModel (StrainG g) (StressG g) (StateG g) (ParamG g)) :
    ConstitutiveModel (∀ g, StrainG g) (∀ g, StressG g) (∀ g, StateG g) (∀ g, ParamG g) where
  updateState ε α θ g := (M g).updateState (ε g) (α g) (θ g)
  evalStress ε α θ g := (M g).evalStress (ε g) (α g) (θ g)

@[simp, grind =]
theorem piModel_updateState {G : Type*} {StrainG StressG StateG ParamG : G → Type*}
    (M : ∀ g : G, ConstitutiveModel (StrainG g) (StressG g) (StateG g) (ParamG g))
    (ε : ∀ g, StrainG g) (α : ∀ g, StateG g) (θ : ∀ g, ParamG g) (g : G) :
    (piModel M).updateState ε α θ g = (M g).updateState (ε g) (α g) (θ g) := rfl

@[simp, grind =]
theorem piModel_evalStress {G : Type*} {StrainG StressG StateG ParamG : G → Type*}
    (M : ∀ g : G, ConstitutiveModel (StrainG g) (StressG g) (StateG g) (ParamG g))
    (ε : ∀ g, StrainG g) (α : ∀ g, StateG g) (θ : ∀ g, ParamG g) (g : G) :
    (piModel M).evalStress ε α θ g = (M g).evalStress (ε g) (α g) (θ g) := rfl

/-- Unrolled internal state $\boldsymbol{\alpha}_t$ along a strain path `εPath : ℕ → Strain` and
parameter sequence `θPath : ℕ → Param` starting from initial internal state `α₀` at $t = 0$:
- `unrollState M α₀ εPath θPath 0 = α₀`
- `unrollState M α₀ εPath θPath (t + 1) = M.updateState (εPath t) (unrollState ... t) (θPath t)`.
Here step `t + 1` consumes `εPath t` and `θPath t` (matching `\label{EQgeneralmodel}` and
`\label{EQgeneralmodel2}`). -/
def unrollState (M : ConstitutiveModel Strain Stress State Param)
    (α₀ : State) (εPath : ℕ → Strain) (θPath : ℕ → Param) : ℕ → State
  | 0 => α₀
  | t + 1 => M.updateState (εPath t) (unrollState M α₀ εPath θPath t) (θPath t)

@[simp, grind =]
theorem unrollState_zero (M : ConstitutiveModel Strain Stress State Param)
    (α₀ : State) (εPath : ℕ → Strain) (θPath : ℕ → Param) :
    M.unrollState α₀ εPath θPath 0 = α₀ := rfl

@[simp, grind =]
theorem unrollState_succ (M : ConstitutiveModel Strain Stress State Param)
    (α₀ : State) (εPath : ℕ → Strain) (θPath : ℕ → Param) (t : ℕ) :
    M.unrollState α₀ εPath θPath (t + 1) =
      M.updateState (εPath t) (M.unrollState α₀ εPath θPath t) (θPath t) := rfl

/-- Unrolled stress $\boldsymbol{\sigma}_{t+1} = \mathcal{S}(\boldsymbol{\varepsilon}_t,
\boldsymbol{\alpha}_{t+1}, \boldsymbol{\theta}_t)$ at step `t` (0-indexed strain increment `t`
corresponding to $t \ge 1$ in `\label{EQgeneralmodel2}`). -/
def unrollStress (M : ConstitutiveModel Strain Stress State Param)
    (α₀ : State) (εPath : ℕ → Strain) (θPath : ℕ → Param) (t : ℕ) : Stress :=
  M.evalStress (εPath t) (M.unrollState α₀ εPath θPath (t + 1)) (θPath t)

theorem unrollStress_def (M : ConstitutiveModel Strain Stress State Param)
    (α₀ : State) (εPath : ℕ → Strain) (θPath : ℕ → Param) (t : ℕ) :
    M.unrollStress α₀ εPath θPath t =
      M.evalStress (εPath t) (M.unrollState α₀ εPath θPath (t + 1)) (θPath t) := rfl

/-- Physical rest-invariance property (Section 2.3, line 288): once `M.updateState ε α θ` has
equilibrated at `(ε, θ)` (idempotence `M.updateState ε (M.updateState ε α θ) θ =
M.updateState ε α θ`), holding deformation `ε` and material parameters `θ` constant leaves the
internal state unchanged. -/
def IsRestInvariant (M : ConstitutiveModel Strain Stress State Param) : Prop :=
  ∀ (ε : Strain) (α : State) (θ : Param),
    M.updateState ε (M.updateState ε α θ) θ = M.updateState ε α θ

@[simp, grind =]
theorem isRestInvariant_iff {M : ConstitutiveModel Strain Stress State Param} :
    M.IsRestInvariant ↔
      ∀ (ε : Strain) (α : State) (θ : Param),
        M.updateState ε (M.updateState ε α θ) θ = M.updateState ε α θ := Iff.rfl

/-- Under `IsRestInvariant`, holding deformation and parameters constant on `[t₀, t₀ + k]` keeps
both the internal state and the predicted stress strictly constant (`\label{FIlstmstop}` contrast,
Section 2.3, line 288). -/
theorem unrollStress_const_of_isRestInvariant
    {M : ConstitutiveModel Strain Stress State Param} (hM : M.IsRestInvariant)
    (α₀ : State) (εPath : ℕ → Strain) (θPath : ℕ → Param) (t₀ k : ℕ)
    (hε : ∀ j ≤ k, εPath (t₀ + j) = εPath t₀)
    (hθ : ∀ j ≤ k, θPath (t₀ + j) = θPath t₀) :
    M.unrollState α₀ εPath θPath (t₀ + k + 1) = M.unrollState α₀ εPath θPath (t₀ + 1) ∧
      M.unrollStress α₀ εPath θPath (t₀ + k) = M.unrollStress α₀ εPath θPath t₀ := by
  have hstate : ∀ j ≤ k,
      M.unrollState α₀ εPath θPath (t₀ + j + 1) = M.unrollState α₀ εPath θPath (t₀ + 1) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ k := Nat.le_of_succ_le hj
      have hidx : t₀ + (j + 1) + 1 = (t₀ + j + 1) + 1 := by omega
      have hidx2 : t₀ + j + 1 = t₀ + (j + 1) := by omega
      rw [hidx, unrollState_succ, ih hj', hidx2, hε (j + 1) hj, hθ (j + 1) hj, unrollState_succ,
        hM]
  refine ⟨hstate k le_rfl, ?_⟩
  rw [unrollStress_def, unrollStress_def, hstate k le_rfl, hε k le_rfl, hθ k le_rfl]

/-- During `k` initial equilibrium rest steps `M.updateState εRest α₀ θRest = α₀`, the
unrolled internal state remains at `α₀` for all `s ≤ k`. -/
theorem unrollState_prepend_rest_le (M : ConstitutiveModel Strain Stress State Param)
    (α₀ : State) (εRest : Strain) (θRest : Param) (εPath : ℕ → Strain) (θPath : ℕ → Param)
    (hRest : M.updateState εRest α₀ θRest = α₀) (k : ℕ) {s : ℕ} (hs : s ≤ k) :
    M.unrollState α₀ (prependConst k εRest εPath) (prependConst k θRest θPath) s = α₀ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hlt : s < k := hs
    rw [unrollState_succ, prependConst_lt k εRest εPath hlt,
      prependConst_lt k θRest θPath hlt, ih (Nat.le_of_succ_le hs), hRest]

/-- Prepending `k` equilibrium rest steps `(εRest, θRest)` leaves the subsequent internal-state
trajectory `M.unrollState α₀ εPath θPath t` unchanged (first half of `\label{FIlstmstop}`). -/
theorem unrollState_prepend_rest (M : ConstitutiveModel Strain Stress State Param)
    (α₀ : State) (εRest : Strain) (θRest : Param) (εPath : ℕ → Strain) (θPath : ℕ → Param)
    (hRest : M.updateState εRest α₀ θRest = α₀) (k t : ℕ) :
    M.unrollState α₀ (prependConst k εRest εPath) (prependConst k θRest θPath) (k + t) =
      M.unrollState α₀ εPath θPath t := by
  induction t with
  | zero =>
    rw [Nat.add_zero, unrollState_zero]
    exact M.unrollState_prepend_rest_le α₀ εRest θRest εPath θPath hRest k le_rfl
  | succ t ih =>
    rw [← Nat.add_assoc, unrollState_succ, ih, prependConst_add, prependConst_add,
      unrollState_succ]

/-- Prepending `k` equilibrium rest steps `(εRest, θRest)` leaves all subsequent predicted
stresses `M.unrollStress α₀ εPath θPath t` invariant (first half of `\label{FIlstmstop}`). -/
theorem unrollStress_prepend_rest (M : ConstitutiveModel Strain Stress State Param)
    (α₀ : State) (εRest : Strain) (θRest : Param) (εPath : ℕ → Strain) (θPath : ℕ → Param)
    (hRest : M.updateState εRest α₀ θRest = α₀) (k t : ℕ) :
    M.unrollStress α₀ (prependConst k εRest εPath) (prependConst k θRest θPath) (k + t) =
      M.unrollStress α₀ εPath θPath t := by
  rw [unrollStress_def, unrollStress_def, Nat.add_assoc,
    M.unrollState_prepend_rest α₀ εRest θRest εPath θPath hRest k (t + 1),
    prependConst_add, prependConst_add]

end ConstitutiveModel

/-- Explicit 1D recurrent-surrogate witness for initial rest steps (Section 2.3, first half of
`\label{FIlstmstop}`): prepending 5 zero-strain rest steps to the heuristic recurrent cell from
`exists_recurrent_rest_drift_witness` alters the predicted stress at loading onset (step `5` vs.
step `0`). -/
theorem exists_recurrent_initial_rest_drift_witness :
    ∃ (M : ConstitutiveModel ℝ ℝ ℝ Unit),
      ¬ M.IsRestInvariant ∧
      ∀ (εPath : ℕ → ℝ),
        M.unrollStress 0 (prependConst 5 0 εPath) (fun _ ↦ ()) 5 ≠
          M.unrollStress 0 εPath (fun _ ↦ ()) 0 := by
  let M : ConstitutiveModel ℝ ℝ ℝ Unit := ⟨fun _ α _ ↦ α + 1, fun ε α _ ↦ ε + α⟩
  refine ⟨M, ?_, fun εPath ↦ ?_⟩
  · intro h
    have h0 := h 0 0 ()
    simp [M] at h0
  · simp only [ConstitutiveModel.unrollStress, ConstitutiveModel.unrollState, prependConst, M]
    norm_num

end ConstitutiveModelSec

/-- Explicit 1D recurrent-surrogate witness (Section 2.3): a heuristic recurrent cell with nonzero
bias drift (`α_{t+1} = α_t + 1`) fails `IsRestInvariant` and changes stress even when held at
constant zero deformation $\varepsilon_t \equiv 0$. -/
theorem exists_recurrent_rest_drift_witness :
    ∃ (M : ConstitutiveModel ℝ ℝ ℝ Unit),
      ¬ M.IsRestInvariant ∧
      M.unrollStress 0 (fun _ ↦ 0) (fun _ ↦ ()) 5 ≠
        M.unrollStress 0 (fun _ ↦ 0) (fun _ ↦ ()) 0 := by
  let M : ConstitutiveModel ℝ ℝ ℝ Unit :=
    { updateState := fun _ α _ ↦ α + 1
      evalStress := fun ε α _ ↦ ε + α }
  refine ⟨M, ?_, ?_⟩
  · intro h
    have h0 := h 0 0 ()
    simp [M] at h0
  · simp only [ConstitutiveModel.unrollStress, ConstitutiveModel.unrollState, M]
    norm_num

end Papers.arxiv_2301_13547
