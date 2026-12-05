module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Tammaro, Hunter Angle, Edmund
   Mbadu, "Considering a superposition of classical reference frames", arXiv:2312.13540 (v1),
   https://arxiv.org/abs/2312.13540v1, DOI: https://doi.org/10.1063/5.0144924. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.VectorMeasure.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Papers.arxiv_2312_13540.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Three Classical Reference Frames in Superposition

Formalization of Section III (`\label{Three Observers}`, lines 126–178 of
`SuperpositionofReferenceFrames.tex`) of Elliott Tammaro, Hunter
Angle, and Edmund Mbadu, *"Considering a Superposition of Classical Reference Frames"*,
`arXiv:2312.13540v1` (*Journal of Mathematical Physics* 64(12), 2023), under standard Lean axioms.

## Source correspondence & Errata 2a/2b

- `\label{doubleintegral}`, `\label{theidentity}`: `compositionFiber`, `identityFiber`,
  `compositionFiberEquiv`, `bijOn_fst_compositionFiber`,
  `mem_compositionFiber_rigidEuclidean3_iff`, `mem_compositionFiber_so3_iff`.
- `\label{therule}` & closure: `composeFrames`, `composeFrames_apply`, `composeFrames_singleton`,
  `composeFrames_assoc`, `convDensity`, `integrable_convDensity`,
  `composeFrames_wavefunctionalOfDensity` (and `_so3`, `_so3_haar`), `composeFramesList`.
- `\label{singledelta1}`, `\label{Rightdelta}`: `composeFrames_deltaFrame`,
  `composeFrames_deltaFrame_apply_of_notMem`, `composeFrames_deltaFrame_singleton_of_ne`,
  `integral_composeFrames_deltaFrame_one`, `composeFrames_deltaFrame_univ`.
- `\label{OO'}`,
  `\label{theproductsum}`: `weightedTwoRotationSuperposition`,
  `prod_weightedTwoRotationSuperposition`, `composeFrames_weightedTwoRotationSuperposition`,
  `composeFrames_weightedTwoRotationSuperposition_coeff_eq`,
  `twoRotation_distinct_composed_witness`,
  `composeFrames_weightedTwoRotationSuperposition_sameAxis_sameAngle`,
  `twoRotation_collision_nonunique_coeff_witness`.
- `\label{theidentity}` & Errata 2a/2b: `IsIdentityFiberInverse`, `IsConvolutionInverse`,
  `isConvolutionInverse_smul_deltaFrame`,
  `identityFiberInverse_not_convolutionInverse_counterexample`,
  `twoRotation_pi_half_no_convolutionInverse`,
  `wavefunctionalOfDensity_no_inverse_of_measure_singleton_zero`,
  `wavefunctionalOfDensity_so3_no_inverse`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_13540

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Quaternion Real Topology
open scoped TauCeti.LinearIsometryEquivOperatorNorm AffineIsometryEquiv.OperatorNorm
open scoped MeasureTheory.VectorMeasure

/-! ### 1. Composition Fibers $\mathcal{S}_z$ and $\mathcal{S}_1$ -/

section CompositionFibers

/-- Composition fiber $\mathcal{S}_z = \{(g, h) \in G \times G \mid g \cdot h = z\}$ of pairs
of reference-frame transformations composing to `z`. -/
def compositionFiber {G : Type*} [Mul G] (z : G) : Set (G × G) := {p : G × G | p.1 * p.2 = z}

theorem compositionFiber_def {G : Type*} [Mul G] (z : G) :
    compositionFiber z = {p : G × G | p.1 * p.2 = z} := by rfl

@[simp, grind =] theorem mem_compositionFiber_iff {G : Type*} [Mul G] (z : G) (p : G × G) :
    p ∈ compositionFiber z ↔ p.1 * p.2 = z := Iff.rfl

/-- Measurability of the composition fiber `compositionFiber z` in `G × G`. -/
theorem measurableSet_compositionFiber {G : Type*} [Mul G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G] (z : G) :
    MeasurableSet (compositionFiber z) := (MeasurableSet.singleton z).preimage measurable_mul

/-- Identity composition fiber $\mathcal{S}_1 = \{(g, h) \in G \times G \mid g \cdot h = 1\}$. -/
def identityFiber {G : Type*} [Mul G] [One G] : Set (G × G) := compositionFiber 1

theorem identityFiber_def {G : Type*} [Mul G] [One G] :
    (identityFiber : Set (G × G)) = compositionFiber 1 := by rfl

@[simp, grind =] theorem mem_identityFiber_iff {G : Type*} [Mul G] [One G] (p : G × G) :
    p ∈ identityFiber ↔ p.1 * p.2 = 1 := Iff.rfl

/-- Measurability of the identity composition fiber `identityFiber` in `G × G`. -/
theorem measurableSet_identityFiber {G : Type*} [Mul G] [One G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G] :
    MeasurableSet (identityFiber : Set (G × G)) := measurableSet_compositionFiber 1

theorem mem_compositionFiber_group_iff {G : Type*} [Group G] (z g h : G) :
    (g, h) ∈ compositionFiber z ↔ h = g⁻¹ * z := by
  rw [mem_compositionFiber_iff]; exact eq_inv_mul_iff_mul_eq.symm

theorem mem_identityFiber_group_iff {G : Type*} [Group G] (g h : G) :
    (g, h) ∈ identityFiber ↔ h = g⁻¹ := by
  rw [identityFiber_def, mem_compositionFiber_group_iff, mul_one]

/-- Canonical bijection `G ≃ compositionFiber z` sending `g` to `(g, g⁻¹ * z)`. -/
def compositionFiberEquiv {G : Type*} [Group G] (z : G) : G ≃ compositionFiber z where
  toFun g := ⟨(g, g⁻¹ * z), by simp⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext rfl <|
    inv_mul_eq_of_eq_mul ((mem_compositionFiber_iff z p.1).mp p.2).symm

@[simp, grind =] theorem compositionFiberEquiv_apply_val {G : Type*} [Group G] (z g : G) :
    (compositionFiberEquiv z g : G × G) = (g, g⁻¹ * z) := by rfl

@[simp, grind =] theorem compositionFiberEquiv_symm_apply {G : Type*} [Group G] (z : G)
    (p : compositionFiber z) : (compositionFiberEquiv z).symm p = p.1.1 := by rfl

/-- First-coordinate projection maps `compositionFiber z` bijectively onto `Set.univ`. -/
theorem bijOn_fst_compositionFiber {G : Type*} [Group G] (z : G) :
    Set.BijOn Prod.fst (compositionFiber z) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, ?_, fun g _ ↦ ⟨(g, g⁻¹ * z), by simp, rfl⟩⟩
  rintro ⟨g₁, h₁⟩ hmem₁ ⟨g₂, h₂⟩ hmem₂ hfst; dsimp only at hfst; subst hfst
  rw [mem_compositionFiber_group_iff] at hmem₁ hmem₂; rw [hmem₁, hmem₂]

/-- Pointwise characterization of the composition fiber in `RigidEuclidean3` ($E(3)$). -/
theorem mem_compositionFiber_rigidEuclidean3_iff (k g h : RigidEuclidean3) :
    (g, h) ∈ compositionFiber k ↔ ∀ x : EuclideanSpace ℝ (Fin 3), g (h x) = k x := by
  rw [mem_compositionFiber_iff, DFunLike.ext_iff]; rfl

/-- Matrix-product characterization of the composition fiber in `SO(3)`. -/
theorem mem_compositionFiber_so3_iff (R'' R R' : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (R, R') ∈ compositionFiber R'' ↔
      (R : Matrix (Fin 3) (Fin 3) ℝ) * (R' : Matrix (Fin 3) (Fin 3) ℝ) =
        (R'' : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [mem_compositionFiber_iff, Subtype.ext_iff]; rfl

end CompositionFibers

/-! ### 2. Wavefunctional Composition Rule and Haar-Density Realization -/

section ComposeFrames

/-- Composition of two frame wavefunctionals $\Psi_{OO'}$ and $\Psi_{O'O''}$ via multiplicative
vector-measure convolution $\Psi_{OO''} = \Psi_{OO'} * \Psi_{O'O''}$. -/
def composeFrames {G : Type*} [Monoid G] [MeasurableSpace G]
    (Ψ₁ Ψ₂ : ComplexMeasure G) : ComplexMeasure G := Ψ₁ ∗ₘᵥ Ψ₂

theorem composeFrames_def {G : Type*} [Monoid G] [MeasurableSpace G] (Ψ₁ Ψ₂ : ComplexMeasure G) :
    composeFrames Ψ₁ Ψ₂ = Ψ₁ ∗ₘᵥ Ψ₂ := by rfl

/-- Measurable-set evaluation of `composeFrames Ψ₁ Ψ₂ S` by integrating `Ψ₂ ((x * ·) ⁻¹' S)`. -/
theorem composeFrames_apply {G : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Ψ₁ Ψ₂ : ComplexMeasure G) {S : Set G} (hS : MeasurableSet S) :
    composeFrames Ψ₁ Ψ₂ S =
      ∫ᵛ x, Ψ₂ ((fun y ↦ x * y) ⁻¹' S) ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ₁] := by
  rw [composeFrames_def, VectorMeasure.mconv_apply Ψ₁ Ψ₂ hS, ContinuousLinearMap.flip_mul]

/-- Symmetric measurable-set evaluation of `composeFrames Ψ₁ Ψ₂ S`. -/
theorem composeFrames_apply_symm {G : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Ψ₁ Ψ₂ : ComplexMeasure G) {S : Set G} (hS : MeasurableSet S) :
    composeFrames Ψ₁ Ψ₂ S =
      ∫ᵛ y, Ψ₁ ((fun x ↦ x * y) ⁻¹' S) ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ₂] := by
  rw [composeFrames_def, VectorMeasure.mconv_apply_symm Ψ₁ Ψ₂ hS]

/-- Evaluation of `(composeFrames Ψ₁ Ψ₂) {z}` directly as the product measure on the fiber
`compositionFiber z`. -/
theorem composeFrames_singleton_eq_prod_compositionFiber {G : Type*} [Monoid G]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]
    (Ψ₁ Ψ₂ : ComplexMeasure G) (z : G) :
    composeFrames Ψ₁ Ψ₂ {z} =
      (Ψ₁.prod Ψ₂ (ContinuousLinearMap.mul ℝ ℂ)) (compositionFiber z) := by
  rw [composeFrames_def, VectorMeasure.mconv_def,
    VectorMeasure.map_apply _ measurable_mul (MeasurableSet.singleton z)]; rfl

/-- Fiber-slice evaluation of `(composeFrames Ψ₁ Ψ₂) {z}` via `(g, g⁻¹ * z)`. -/
theorem composeFrames_singleton {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableSingletonClass G] (Ψ₁ Ψ₂ : ComplexMeasure G) (z : G) :
    composeFrames Ψ₁ Ψ₂ {z} =
      ∫ᵛ g, Ψ₂ {g⁻¹ * z} ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ₁] := by
  rw [composeFrames_apply Ψ₁ Ψ₂ (MeasurableSet.singleton z)]
  exact VectorMeasure.integral_congr_ae <| Filter.Eventually.of_forall fun g ↦
    congrArg Ψ₂ (by ext y; simp [eq_inv_mul_iff_mul_eq])

/-- Symmetric fiber-slice evaluation of `(composeFrames Ψ₁ Ψ₂) {z}` via `(z * h⁻¹, h)`. -/
theorem composeFrames_singleton_symm {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G] (Ψ₁ Ψ₂ : ComplexMeasure G) (z : G) :
    composeFrames Ψ₁ Ψ₂ {z} =
      ∫ᵛ h, Ψ₁ {z * h⁻¹} ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ₂] := by
  rw [composeFrames_apply_symm Ψ₁ Ψ₂ (MeasurableSet.singleton z)]
  exact VectorMeasure.integral_congr_ae <| Filter.Eventually.of_forall fun h ↦
    congrArg Ψ₁ (by ext g; simp [eq_mul_inv_iff_mul_eq])

@[simp] theorem zero_composeFrames {G : Type*} [Monoid G] [MeasurableSpace G]
    (Ψ : ComplexMeasure G) : composeFrames (0 : ComplexMeasure G) Ψ = 0 := by
  rw [composeFrames_def, VectorMeasure.zero_mconv]

@[simp] theorem composeFrames_zero {G : Type*} [Monoid G] [MeasurableSpace G]
    (Ψ : ComplexMeasure G) : composeFrames Ψ (0 : ComplexMeasure G) = 0 := by
  rw [composeFrames_def, VectorMeasure.mconv_zero]

/-- Right additivity `composeFrames Ψ₁ (Ψ₂ + Ψ₃) = composeFrames Ψ₁ Ψ₂ + composeFrames Ψ₁ Ψ₃`. -/
theorem composeFrames_add {G : Type*} [Monoid G] [MeasurableSpace G] (Ψ₁ Ψ₂ Ψ₃ : ComplexMeasure G) :
    composeFrames Ψ₁ (Ψ₂ + Ψ₃) = composeFrames Ψ₁ Ψ₂ + composeFrames Ψ₁ Ψ₃ := by
  rw [composeFrames_def, VectorMeasure.mconv_add, ← composeFrames_def, ← composeFrames_def]

/-- Left additivity `composeFrames (Ψ₁ + Ψ₂) Ψ₃ = composeFrames Ψ₁ Ψ₃ + composeFrames Ψ₂ Ψ₃`. -/
theorem add_composeFrames {G : Type*} [Monoid G] [MeasurableSpace G] (Ψ₁ Ψ₂ Ψ₃ : ComplexMeasure G) :
    composeFrames (Ψ₁ + Ψ₂) Ψ₃ = composeFrames Ψ₁ Ψ₃ + composeFrames Ψ₂ Ψ₃ := by
  rw [composeFrames_def, VectorMeasure.add_mconv, ← composeFrames_def, ← composeFrames_def]

@[simp] theorem neg_composeFrames {G : Type*} [Monoid G] [MeasurableSpace G]
    (Ψ₁ Ψ₂ : ComplexMeasure G) : composeFrames (-Ψ₁) Ψ₂ = -composeFrames Ψ₁ Ψ₂ := by
  rw [composeFrames_def, VectorMeasure.neg_mconv, ← composeFrames_def]

@[simp] theorem composeFrames_neg {G : Type*} [Monoid G] [MeasurableSpace G]
    (Ψ₁ Ψ₂ : ComplexMeasure G) : composeFrames Ψ₁ (-Ψ₂) = -composeFrames Ψ₁ Ψ₂ := by
  rw [composeFrames_def, VectorMeasure.mconv_neg, ← composeFrames_def]

/-- Left subtraction compatibility of `composeFrames`. -/
theorem sub_composeFrames {G : Type*} [Monoid G] [MeasurableSpace G] (Ψ₁ Ψ₂ Ψ₃ : ComplexMeasure G) :
    composeFrames (Ψ₁ - Ψ₂) Ψ₃ = composeFrames Ψ₁ Ψ₃ - composeFrames Ψ₂ Ψ₃ := by
  rw [composeFrames_def, VectorMeasure.sub_mconv, ← composeFrames_def, ← composeFrames_def]

/-- Right subtraction compatibility of `composeFrames`. -/
theorem composeFrames_sub {G : Type*} [Monoid G] [MeasurableSpace G] (Ψ₁ Ψ₂ Ψ₃ : ComplexMeasure G) :
    composeFrames Ψ₁ (Ψ₂ - Ψ₃) = composeFrames Ψ₁ Ψ₂ - composeFrames Ψ₁ Ψ₃ := by
  rw [composeFrames_def, VectorMeasure.mconv_sub, ← composeFrames_def, ← composeFrames_def]

/-- Left scalar equivariance `composeFrames (c • Ψ₁) Ψ₂ = c • composeFrames Ψ₁ Ψ₂`. -/
theorem composeFrames_smul_left {G 𝕜 : Type*} [Monoid G] [MeasurableSpace G] [Semiring 𝕜]
    [DistribMulAction 𝕜 ℂ] [ContinuousConstSMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ]
    (c : 𝕜) (Ψ₁ Ψ₂ : ComplexMeasure G) : composeFrames (c • Ψ₁) Ψ₂ = c • composeFrames Ψ₁ Ψ₂ := by
  rw [composeFrames_def, VectorMeasure.mconv_smul_left, ← composeFrames_def]

/-- Right scalar equivariance `composeFrames Ψ₁ (c • Ψ₂) = c • composeFrames Ψ₁ Ψ₂`. -/
theorem composeFrames_smul_right {G 𝕜 : Type*} [Monoid G] [MeasurableSpace G] [Semiring 𝕜]
    [DistribMulAction 𝕜 ℂ] [ContinuousConstSMul 𝕜 ℂ] [SMulCommClass 𝕜 ℂ ℂ]
    (c : 𝕜) (Ψ₁ Ψ₂ : ComplexMeasure G) : composeFrames Ψ₁ (c • Ψ₂) = c • composeFrames Ψ₁ Ψ₂ := by
  rw [composeFrames_def, VectorMeasure.mconv_smul_right, ← composeFrames_def]

/-- Associativity of wavefunctional composition across nested reference frames. -/
theorem composeFrames_assoc {G : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Ψ₁ Ψ₂ Ψ₃ : ComplexMeasure G) :
    composeFrames (composeFrames Ψ₁ Ψ₂) Ψ₃ = composeFrames Ψ₁ (composeFrames Ψ₂ Ψ₃) := by
  rw [composeFrames_def, composeFrames_def, composeFrames_def, composeFrames_def,
    VectorMeasure.mconv_assoc]

@[simp] theorem deltaFrame_one_composeFrames {G : Type*} [Monoid G] [MeasurableSpace G]
    [MeasurableMul₂ G] (Ψ : ComplexMeasure G) : composeFrames (deltaFrame 1) Ψ = Ψ := by
  rw [composeFrames_def, deltaFrame_def, VectorMeasure.dirac_one_mconv]

@[simp] theorem composeFrames_deltaFrame_one {G : Type*} [Monoid G] [MeasurableSpace G]
    [MeasurableMul₂ G] (Ψ : ComplexMeasure G) : composeFrames Ψ (deltaFrame 1) = Ψ := by
  rw [composeFrames_def, deltaFrame_def, VectorMeasure.mconv_dirac_one]

section HaarDensity

/-- Explicit convolution density `(convDensity μ f₁ f₂) z = ∫ g, f₁ g * f₂ (g⁻¹ * z) ∂μ`
parameterized over the composition fiber `g ↦ (g, g⁻¹ * z)`. -/
def convDensity {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) (f₁ f₂ : G → ℂ) (z : G) : ℂ := ∫ g, f₁ g * f₂ (g⁻¹ * z) ∂μ

theorem convDensity_def {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (f₁ f₂ : G → ℂ) (z : G) : convDensity μ f₁ f₂ z = ∫ g, f₁ g * f₂ (g⁻¹ * z) ∂μ := by rfl

@[simp, grind =] theorem convDensity_apply {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) (f₁ f₂ : G → ℂ) (z : G) :
    convDensity μ f₁ f₂ z = ∫ g, f₁ g * f₂ (g⁻¹ * z) ∂μ := by rfl

private lemma integrable_fiber_prod {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {f₁ f₂ : G → ℂ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) :
    Integrable (fun p : G × G ↦ f₁ p.1 * f₂ (p.1⁻¹ * p.2)) (μ.prod μ) := by
  have hmp := measurePreserving_prod_inv_mul μ μ
  have he : (MeasurableEquiv.shearMulRight G).symm = fun z : G × G ↦ (z.1, z.1⁻¹ * z.2) := rfl
  rw [← he] at hmp
  exact (hmp.integrable_comp_emb
    (MeasurableEquiv.shearMulRight G).symm.measurableEmbedding).2 (hf₁.mul_prod hf₂)

/-- Integrability of the convolution density `convDensity μ f₁ f₂` for `μ`-integrable `f₁, f₂`
under a left-invariant `SFinite` measure `μ`. -/
theorem integrable_convDensity {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {f₁ f₂ : G → ℂ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) :
    Integrable (convDensity μ f₁ f₂) μ := by
  rw [show convDensity μ f₁ f₂ = fun z ↦ ∫ g, f₁ g * f₂ (g⁻¹ * z) ∂μ from
    funext fun _ ↦ convDensity_def _ _ _ _]
  exact (integrable_fiber_prod hf₁ hf₂).integral_prod_right

/-- **Haar-density realization of wavefunctional composition**: composing two `μ`-integrable
density wavefunctionals under a left-invariant `SFinite` measure `μ` yields the density
wavefunctional with convolution density `convDensity μ f₁ f₂`. -/
theorem composeFrames_wavefunctionalOfDensity {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {f₁ f₂ : G → ℂ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) :
    composeFrames (wavefunctionalOfDensity μ f₁) (wavefunctionalOfDensity μ f₂) =
      wavefunctionalOfDensity μ (convDensity μ f₁ f₂) := by
  ext S hS
  rw [composeFrames_apply _ _ hS, wavefunctionalOfDensity_def, wavefunctionalOfDensity_def,
    VectorMeasure.integral_mul_withDensityᵥ hf₁,
    wavefunctionalOfDensity_apply (integrable_convDensity hf₁ hf₂) hS, ← integral_indicator hS]
  let GS : G × G → ℂ :=
    ((fun p : G × G ↦ p.1 * p.2) ⁻¹' S).indicator (fun p : G × G ↦ f₁ p.1 * f₂ p.2)
  let FS : G × G → ℂ :=
    (Prod.snd ⁻¹' S).indicator (fun p : G × G ↦ f₁ p.1 * f₂ (p.1⁻¹ * p.2))
  have hLHS : (∫ g, (μ.withDensityᵥ f₂) ((fun y ↦ g * y) ⁻¹' S) * f₁ g ∂μ) =
      ∫ p, GS p ∂(μ.prod μ) := by
    simp_rw [fun g : G ↦ show (μ.withDensityᵥ f₂) ((fun y ↦ g * y) ⁻¹' S) * f₁ g =
        ∫ y, GS (g, y) ∂μ from by
      rw [mul_comm, withDensityᵥ_apply hf₂ (hS.preimage (measurable_const_mul g)),
        ← integral_indicator (hS.preimage (measurable_const_mul g)), ← integral_const_mul]
      congr 1 with y; by_cases hy : g * y ∈ S <;> simp [GS, hy]]
    exact (integral_prod GS ((hf₁.mul_prod hf₂).indicator (hS.preimage measurable_mul))).symm
  have hRHS : (∫ z, S.indicator (convDensity μ f₁ f₂) z ∂μ) = ∫ p, FS p ∂(μ.prod μ) := by
    simp_rw [fun z : G ↦ show S.indicator (convDensity μ f₁ f₂) z = ∫ g, FS (g, z) ∂μ from by
      by_cases hz : z ∈ S <;> simp [FS, hz]]
    exact (integral_prod_symm FS
      ((integrable_fiber_prod hf₁ hf₂).indicator (hS.preimage measurable_snd))).symm
  rw [hLHS, hRHS]
  have hmp := measurePreserving_prod_mul μ μ
  have he : (fun z : G × G ↦ (z.1, z.1 * z.2)) = MeasurableEquiv.shearMulRight G := rfl
  have he_app : ∀ q : G × G, MeasurableEquiv.shearMulRight G q = (q.1, q.1 * q.2) := fun _ ↦ rfl
  rw [he] at hmp
  rw [← hmp.integral_comp (MeasurableEquiv.shearMulRight G).measurableEmbedding FS]
  congr 1 with p; rw [he_app p]; by_cases hp : p.1 * p.2 ∈ S <;> simp [GS, FS, hp]

/-- Specialization of `composeFrames_wavefunctionalOfDensity` to the normalized Haar probability
measure `Matrix.SpecialOrthogonalGroup.haarProbMeasure 3` on $SO(3)$. -/
theorem composeFrames_wavefunctionalOfDensity_so3
    {f₁ f₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ → ℂ}
    (hf₁ : Integrable f₁ (Matrix.SpecialOrthogonalGroup.haarProbMeasure 3))
    (hf₂ : Integrable f₂ (Matrix.SpecialOrthogonalGroup.haarProbMeasure 3)) :
    composeFrames (wavefunctionalOfDensity (Matrix.SpecialOrthogonalGroup.haarProbMeasure 3) f₁)
        (wavefunctionalOfDensity (Matrix.SpecialOrthogonalGroup.haarProbMeasure 3) f₂) =
      wavefunctionalOfDensity (Matrix.SpecialOrthogonalGroup.haarProbMeasure 3)
        (convDensity (Matrix.SpecialOrthogonalGroup.haarProbMeasure 3) f₁ f₂) :=
  composeFrames_wavefunctionalOfDensity hf₁ hf₂

/-- Specialization of `composeFrames_wavefunctionalOfDensity` to `Measure.haar` on $SO(3)$. -/
theorem composeFrames_wavefunctionalOfDensity_so3_haar
    {f₁ f₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ → ℂ}
    (hf₁ : Integrable f₁ (Measure.haar : Measure (Matrix.specialOrthogonalGroup (Fin 3) ℝ)))
    (hf₂ : Integrable f₂ (Measure.haar : Measure (Matrix.specialOrthogonalGroup (Fin 3) ℝ))) :
    composeFrames (wavefunctionalOfDensity Measure.haar f₁)
        (wavefunctionalOfDensity Measure.haar f₂) =
      wavefunctionalOfDensity Measure.haar (convDensity Measure.haar f₁ f₂) :=
  composeFrames_wavefunctionalOfDensity hf₁ hf₂

end HaarDensity

end ComposeFrames

/-! ### 3. Single-Delta Composition, Defining Delta Properties, and $n$-Fold Closure -/

section SingleDelta

variable {G : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul₂ G]

/-- Single-delta composition law: composing deterministic delta frames gives `deltaFrame (g₀ * g₁)`.
-/
@[simp] theorem composeFrames_deltaFrame (g₀ g₁ : G) :
    composeFrames (deltaFrame g₀) (deltaFrame g₁) = deltaFrame (g₀ * g₁) := by
  rw [composeFrames_def, deltaFrame_def, deltaFrame_def, VectorMeasure.dirac_mconv_dirac,
    mul_one, deltaFrame_def]

/-- Left composition with a deterministic delta frame pushes `Ψ` forward by `(g₀ * ·)`. -/
theorem composeFrames_deltaFrame_left (g₀ : G) (Ψ : ComplexMeasure G) :
    composeFrames (deltaFrame g₀) Ψ = Ψ.map (fun y ↦ g₀ * y) := by
  rw [composeFrames_def, deltaFrame_def, VectorMeasure.dirac_mconv]; ext s; simp

/-- Right composition with a deterministic delta frame pushes `Ψ` forward by `(· * g₁)`. -/
theorem composeFrames_deltaFrame_right (Ψ : ComplexMeasure G) (g₁ : G) :
    composeFrames Ψ (deltaFrame g₁) = Ψ.map (fun x ↦ x * g₁) := by
  rw [composeFrames_def, deltaFrame_def, VectorMeasure.mconv_dirac]; ext s; simp

/-- Vanishing of `composeFrames (deltaFrame g₀) (deltaFrame g₁)` on measurable sets excluding
`g₀ * g₁`. -/
theorem composeFrames_deltaFrame_apply_of_notMem {g₀ g₁ : G} {S : Set G}
    (hS : MeasurableSet S) (hnot : g₀ * g₁ ∉ S) :
    composeFrames (deltaFrame g₀) (deltaFrame g₁) S = 0 := by
  rw [composeFrames_deltaFrame, deltaFrame_apply _ hS, Set.indicator_of_notMem hnot]

/-- Singleton vanishing of `composeFrames (deltaFrame g₀) (deltaFrame g₁)` at `z ≠ g₀ * g₁`. -/
theorem composeFrames_deltaFrame_singleton_of_ne [MeasurableSingletonClass G]
    {g₀ g₁ z : G} (hz : z ≠ g₀ * g₁) :
    composeFrames (deltaFrame g₀) (deltaFrame g₁) {z} = 0 := by
  rw [composeFrames_deltaFrame, deltaFrame_singleton_of_ne hz]

/-- Unit singleton weight of `composeFrames (deltaFrame g₀) (deltaFrame g₁)` at `g₀ * g₁`. -/
theorem composeFrames_deltaFrame_singleton_self [MeasurableSingletonClass G] (g₀ g₁ : G) :
    composeFrames (deltaFrame g₀) (deltaFrame g₁) {g₀ * g₁} = 1 := by
  rw [composeFrames_deltaFrame, deltaFrame_singleton_self]

/-- Integration against `composeFrames (deltaFrame g₀) (deltaFrame g₁)` evaluates `f` at
`g₀ * g₁`. -/
theorem integral_composeFrames_deltaFrame (g₀ g₁ : G) {f : G → ℂ} (hf : StronglyMeasurable f) :
    ∫ᵛ z, f z ∂[ContinuousLinearMap.mul ℝ ℂ; composeFrames (deltaFrame g₀) (deltaFrame g₁)] =
      f (g₀ * g₁) := by
  rw [composeFrames_deltaFrame, deltaFrame_def, VectorMeasure.integral_dirac' hf]; simp

/-- Total integral of the constant `1` against `composeFrames (deltaFrame g₀) (deltaFrame g₁)`
equals `1`. -/
theorem integral_composeFrames_deltaFrame_one (g₀ g₁ : G) :
    ∫ᵛ _, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
        composeFrames (deltaFrame g₀) (deltaFrame g₁)] = 1 :=
  integral_composeFrames_deltaFrame g₀ g₁ stronglyMeasurable_const

/-- Total mass of `composeFrames (deltaFrame g₀) (deltaFrame g₁)` on `Set.univ` equals `1`. -/
theorem composeFrames_deltaFrame_univ (g₀ g₁ : G) :
    composeFrames (deltaFrame g₀) (deltaFrame g₁) Set.univ = 1 := by
  rw [composeFrames_deltaFrame, deltaFrame_apply _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply]

omit [MeasurableMul₂ G] in
/-- Iterated composition of a finite list of frame wavefunctionals ($n$-fold closure). -/
def composeFramesList (l : List (ComplexMeasure G)) : ComplexMeasure G :=
  l.foldr composeFrames (deltaFrame 1)

omit [MeasurableMul₂ G] in
theorem composeFramesList_def (l : List (ComplexMeasure G)) :
    composeFramesList l = l.foldr composeFrames (deltaFrame 1) := by rfl

omit [MeasurableMul₂ G] in
@[simp] theorem composeFramesList_nil :
    composeFramesList ([] : List (ComplexMeasure G)) = deltaFrame 1 := by rfl

omit [MeasurableMul₂ G] in
@[simp] theorem composeFramesList_cons (Ψ : ComplexMeasure G) (l : List (ComplexMeasure G)) :
    composeFramesList (Ψ :: l) = composeFrames Ψ (composeFramesList l) := by rfl

/-- Singleton reduction `composeFramesList [Ψ] = Ψ`. -/
theorem composeFramesList_singleton (Ψ : ComplexMeasure G) : composeFramesList [Ψ] = Ψ := by simp

/-- List-concatenation compatibility `composeFramesList (l₁ ++ l₂) =
composeFrames (composeFramesList l₁) (composeFramesList l₂)`. -/
theorem composeFramesList_append (l₁ l₂ : List (ComplexMeasure G)) :
    composeFramesList (l₁ ++ l₂) =
      composeFrames (composeFramesList l₁) (composeFramesList l₂) := by
  induction l₁ with | nil => simp | cons _ _ ih => simp [ih, composeFrames_assoc]

/-- Iterated composition of deterministic delta frames reduces to `deltaFrame l.prod`. -/
theorem composeFramesList_map_deltaFrame (l : List G) :
    composeFramesList (l.map deltaFrame) = deltaFrame l.prod := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

end SingleDelta

/-! ### 4. Composed Two-Rotation Superpositions -/

section TwoRotationComposition

/-- Complex-weighted superposition of two opposite-angle $SO(3)$ rotations
$A\,\delta(R - R(+\theta, \hat{\mathbf{n}})) + B\,\delta(R - R(-\theta, \hat{\mathbf{n}}))$. -/
def weightedTwoRotationSuperposition (A B : ℂ) (θ : ℝ)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ComplexMeasure (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  A • deltaFrame (so3AxisAngle θ n) + B • deltaFrame (so3AxisAngle (-θ) n)

theorem weightedTwoRotationSuperposition_def (A B : ℂ) (θ : ℝ)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    weightedTwoRotationSuperposition A B θ n =
      A • deltaFrame (so3AxisAngle θ n) + B • deltaFrame (so3AxisAngle (-θ) n) := by rfl

@[simp] theorem weightedTwoRotationSuperposition_one_one (θ : ℝ)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    weightedTwoRotationSuperposition 1 1 θ n = twoRotationSuperposition θ n := by
  rw [weightedTwoRotationSuperposition_def, one_smul, one_smul, twoRotationSuperposition_def]

@[simp] theorem weightedTwoRotationSuperposition_apply (A B : ℂ) (θ : ℝ)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {S : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)} (hS : MeasurableSet S) :
    weightedTwoRotationSuperposition A B θ n S =
      A * S.indicator 1 (so3AxisAngle θ n) + B * S.indicator 1 (so3AxisAngle (-θ) n) := by
  rw [weightedTwoRotationSuperposition_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, deltaFrame_apply _ hS, deltaFrame_apply _ hS, mul_comm A, mul_comm B]

/-- Expansion of the product vector measure of two weighted two-rotation superpositions on
$SO(3)$ as a four-term Dirac linear combination on $SO(3) \times SO(3)$. -/
theorem prod_weightedTwoRotationSuperposition (A₁ B₁ A₂ B₂ : ℂ) (θ γ : ℝ)
    (n₁ n₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (weightedTwoRotationSuperposition A₁ B₁ θ n₁).prod
        (weightedTwoRotationSuperposition A₂ B₂ γ n₂) (ContinuousLinearMap.mul ℝ ℂ) =
      (A₁ * A₂) • VectorMeasure.dirac (so3AxisAngle θ n₁, so3AxisAngle γ n₂) 1 +
      (A₁ * B₂) • VectorMeasure.dirac (so3AxisAngle θ n₁, so3AxisAngle (-γ) n₂) 1 +
      (B₁ * A₂) • VectorMeasure.dirac (so3AxisAngle (-θ) n₁, so3AxisAngle γ n₂) 1 +
      (B₁ * B₂) • VectorMeasure.dirac (so3AxisAngle (-θ) n₁, so3AxisAngle (-γ) n₂) 1 := by
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t hs ht ↦ ?_
  have hdirac : ∀ x y : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (VectorMeasure.dirac (x, y) (1 : ℂ)) (s ×ˢ t) = deltaFrame x s * deltaFrame y t :=
    fun x y ↦ by
      by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;>
        simp [deltaFrame_apply _ hs, deltaFrame_apply _ ht, hs.prod ht, hx, hy]
  simp only [weightedTwoRotationSuperposition_def, ContinuousLinearMap.mul_apply',
    add_apply, smul_apply, smul_eq_mul, hdirac]
  ring

/-- Unconditional 4-term composition formula for two weighted two-rotation superpositions on
$SO(3)$. -/
theorem composeFrames_weightedTwoRotationSuperposition (A₁ B₁ A₂ B₂ : ℂ) (θ γ : ℝ)
    (n₁ n₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    composeFrames (weightedTwoRotationSuperposition A₁ B₁ θ n₁)
        (weightedTwoRotationSuperposition A₂ B₂ γ n₂) =
      (A₁ * A₂) • deltaFrame (so3AxisAngle θ n₁ * so3AxisAngle γ n₂) +
      (A₁ * B₂) • deltaFrame (so3AxisAngle θ n₁ * so3AxisAngle (-γ) n₂) +
      (B₁ * A₂) • deltaFrame (so3AxisAngle (-θ) n₁ * so3AxisAngle γ n₂) +
      (B₁ * B₂) • deltaFrame (so3AxisAngle (-θ) n₁ * so3AxisAngle (-γ) n₂) := by
  simp only [weightedTwoRotationSuperposition_def, add_composeFrames, composeFrames_add,
    composeFrames_smul_left, composeFrames_smul_right, composeFrames_deltaFrame, smul_add,
    smul_smul]
  simp only [mul_comm A₂, mul_comm B₂, add_assoc]
  abel

/-- Unconditional four-term composition formula for two unit-weighted two-rotation superpositions
on $SO(3)$. -/
theorem composeFrames_twoRotationSuperposition (θ γ : ℝ)
    (n₁ n₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    composeFrames (twoRotationSuperposition θ n₁) (twoRotationSuperposition γ n₂) =
      deltaFrame (so3AxisAngle θ n₁ * so3AxisAngle γ n₂) +
      deltaFrame (so3AxisAngle θ n₁ * so3AxisAngle (-γ) n₂) +
      deltaFrame (so3AxisAngle (-θ) n₁ * so3AxisAngle γ n₂) +
      deltaFrame (so3AxisAngle (-θ) n₁ * so3AxisAngle (-γ) n₂) := by
  simpa using composeFrames_weightedTwoRotationSuperposition 1 1 1 1 θ γ n₁ n₂

private lemma four_deltaFrame_coeff_eq {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
    {g₁ g₂ g₃ g₄ : G} (hnd : [g₁, g₂, g₃, g₄].Nodup) {C D E F C' D' E' F' : ℂ}
    (heq : C • deltaFrame g₁ + D • deltaFrame g₂ + E • deltaFrame g₃ + F • deltaFrame g₄ =
      C' • deltaFrame g₁ + D' • deltaFrame g₂ + E' • deltaFrame g₃ + F' • deltaFrame g₄) :
    C = C' ∧ D = D' ∧ E = E' ∧ F = F' := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true,
    List.not_mem_nil, not_false_eq_true] at hnd
  rcases hnd with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  have hev := fun x ↦ congrArg (fun μ : ComplexMeasure G ↦ μ {x}) heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [add_apply, smul_apply, deltaFrame_singleton_self, deltaFrame_singleton_of_ne h12,
      deltaFrame_singleton_of_ne h13, deltaFrame_singleton_of_ne h14] using hev g₁
  · simpa [add_apply, smul_apply, deltaFrame_singleton_self,
      deltaFrame_singleton_of_ne (Ne.symm h12), deltaFrame_singleton_of_ne h23,
      deltaFrame_singleton_of_ne h24] using hev g₂
  · simpa [add_apply, smul_apply, deltaFrame_singleton_self,
      deltaFrame_singleton_of_ne (Ne.symm h13), deltaFrame_singleton_of_ne (Ne.symm h23),
      deltaFrame_singleton_of_ne h34] using hev g₃
  · simpa [add_apply, smul_apply, deltaFrame_singleton_self,
      deltaFrame_singleton_of_ne (Ne.symm h14), deltaFrame_singleton_of_ne (Ne.symm h24),
      deltaFrame_singleton_of_ne (Ne.symm h34)] using hev g₄

/-- **Coefficient-matching theorem**: when the four composite rotations are pairwise distinct,
comparing the composite wavefunctional with `C • δ₁ + D • δ₂ + E • δ₃ + F • δ₄` forces
`C = A₁ * A₂`, `D = A₁ * B₂`, `E = B₁ * A₂`, `F = B₁ * B₂`. -/
theorem composeFrames_weightedTwoRotationSuperposition_coeff_eq
    (A₁ B₁ A₂ B₂ C D E F : ℂ) (θ γ : ℝ)
    (n₁ n₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hnd : [so3AxisAngle θ n₁ * so3AxisAngle γ n₂,
      so3AxisAngle θ n₁ * so3AxisAngle (-γ) n₂,
      so3AxisAngle (-θ) n₁ * so3AxisAngle γ n₂,
      so3AxisAngle (-θ) n₁ * so3AxisAngle (-γ) n₂].Nodup)
    (hcmp :
      composeFrames (weightedTwoRotationSuperposition A₁ B₁ θ n₁)
          (weightedTwoRotationSuperposition A₂ B₂ γ n₂) =
        C • deltaFrame (so3AxisAngle θ n₁ * so3AxisAngle γ n₂) +
        D • deltaFrame (so3AxisAngle θ n₁ * so3AxisAngle (-γ) n₂) +
        E • deltaFrame (so3AxisAngle (-θ) n₁ * so3AxisAngle γ n₂) +
        F • deltaFrame (so3AxisAngle (-θ) n₁ * so3AxisAngle (-γ) n₂)) :
    C = A₁ * A₂ ∧ D = A₁ * B₂ ∧ E = B₁ * A₂ ∧ F = B₁ * B₂ := by
  rw [composeFrames_weightedTwoRotationSuperposition] at hcmp
  rcases four_deltaFrame_coeff_eq hnd hcmp with ⟨hC, hD, hE, hF⟩
  exact ⟨hC.symm, hD.symm, hE.symm, hF.symm⟩

private lemma so3AxisAngle_northPole_zero_zero (θ : ℝ) :
    (so3AxisAngle θ (Matrix.SpecialOrthogonalGroup.northPole 3) : Matrix (Fin 3) (Fin 3) ℝ) 0 0 =
      Real.cos θ := by
  rw [coe_so3AxisAngle, Quaternion.rotMatrix_zero_zero]
  simp only [Quaternion.axisAngle_re, Quaternion.axisAngle_imI, Quaternion.axisAngle_imJ,
    Quaternion.axisAngle_imK, Matrix.SpecialOrthogonalGroup.coe_northPole_apply]
  norm_num; have hcos2 := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hcos2; linarith [Real.sin_sq_add_cos_sq (θ / 2)]

private lemma so3AxisAngle_northPole_one_zero (θ : ℝ) :
    (so3AxisAngle θ (Matrix.SpecialOrthogonalGroup.northPole 3) : Matrix (Fin 3) (Fin 3) ℝ) 1 0 =
      Real.sin θ := by
  rw [coe_so3AxisAngle, Quaternion.rotMatrix_one_zero]
  simp only [Quaternion.axisAngle_re, Quaternion.axisAngle_imI, Quaternion.axisAngle_imJ,
    Quaternion.axisAngle_imK, Matrix.SpecialOrthogonalGroup.coe_northPole_apply]
  norm_num; have hsin2 := Real.sin_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hsin2; linarith

private lemma so3AxisAngle_northPole_eq_of_mem_Ioo {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Ioo (-Real.pi) Real.pi) (hθ₂ : θ₂ ∈ Set.Ioo (-Real.pi) Real.pi)
    (heq : so3AxisAngle θ₁ (Matrix.SpecialOrthogonalGroup.northPole 3) =
      so3AxisAngle θ₂ (Matrix.SpecialOrthogonalGroup.northPole 3)) : θ₁ = θ₂ := by
  have hcos : Real.cos θ₁ = Real.cos θ₂ := by
    simpa [so3AxisAngle_northPole_zero_zero] using congrArg
      (fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) 0 0) heq
  have hsin : Real.sin θ₁ = Real.sin θ₂ := by
    simpa [so3AxisAngle_northPole_one_zero] using congrArg
      (fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) 1 0) heq
  rcases abs_eq_abs.mp (Real.injOn_cos ⟨abs_nonneg _, abs_le.mpr ⟨hθ₁.1.le, hθ₁.2.le⟩⟩
      ⟨abs_nonneg _, abs_le.mpr ⟨hθ₂.1.le, hθ₂.2.le⟩⟩ (by simpa [Real.cos_abs] using hcos)) with
    h | h
  · exact h
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (by linarith [Real.sin_neg θ₂, h ▸ hsin])
    have hk0 : k = 0 := by
      have hk1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [hθ₂.1, Real.pi_pos]
      have hk2 : (k : ℝ) < 1 := by nlinarith [hθ₂.2, Real.pi_pos]
      have : (-1 : ℤ) < k ∧ k < 1 := ⟨Int.cast_lt.mp (by simpa using hk1),
        Int.cast_lt.mp (by simpa using hk2)⟩
      omega
    linarith [show θ₂ = 0 by rw [← hk, hk0, Int.cast_zero, zero_mul]]

/-- Non-vacuity witness: at `θ = π / 2`, `γ = π / 3` around `northPole 3`, the four composite
rotations are pairwise distinct. -/
theorem twoRotation_distinct_composed_witness :
    let n₀ := Matrix.SpecialOrthogonalGroup.northPole 3
    let θ := Real.pi / 2; let γ := Real.pi / 3
    [so3AxisAngle θ n₀ * so3AxisAngle γ n₀, so3AxisAngle θ n₀ * so3AxisAngle (-γ) n₀,
     so3AxisAngle (-θ) n₀ * so3AxisAngle γ n₀,
     so3AxisAngle (-θ) n₀ * so3AxisAngle (-γ) n₀].Nodup := by
  intro n₀ θ γ
  simp only [← so3AxisAngle_add, List.nodup_cons, List.mem_cons, not_or, List.nodup_nil,
    and_true, List.not_mem_nil, not_false_eq_true]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩ <;>
    have heq := so3AxisAngle_northPole_eq_of_mem_Ioo
      ⟨by simp only [θ, γ]; linarith [Real.pi_pos],
       by simp only [θ, γ]; linarith [Real.pi_pos]⟩
      ⟨by simp only [θ, γ]; linarith [Real.pi_pos],
       by simp only [θ, γ]; linarith [Real.pi_pos]⟩ h <;>
    simp only [θ, γ] at heq <;> linarith [Real.pi_pos]

/-- Coaxial four-term composition formula for two weighted two-rotation superpositions sharing a
common rotation axis `n`. -/
theorem composeFrames_weightedTwoRotationSuperposition_sameAxis (A₁ B₁ A₂ B₂ : ℂ)
    (θ γ : ℝ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    composeFrames (weightedTwoRotationSuperposition A₁ B₁ θ n)
        (weightedTwoRotationSuperposition A₂ B₂ γ n) =
      (A₁ * A₂) • deltaFrame (so3AxisAngle (θ + γ) n) +
      (A₁ * B₂) • deltaFrame (so3AxisAngle (θ - γ) n) +
      (B₁ * A₂) • deltaFrame (so3AxisAngle (γ - θ) n) +
      (B₁ * B₂) • deltaFrame (so3AxisAngle (-(θ + γ)) n) := by
  rw [composeFrames_weightedTwoRotationSuperposition]
  simp only [← so3AxisAngle_add, show θ + -γ = θ - γ by ring, show -θ + γ = γ - θ by ring,
    show -θ + -γ = -(θ + γ) by ring]

/-- Coaxial collision when `n₁ = n₂` and `θ = γ`: cross terms collide at `deltaFrame 1`. -/
theorem composeFrames_weightedTwoRotationSuperposition_sameAxis_sameAngle
    (A₁ B₁ A₂ B₂ : ℂ) (θ : ℝ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    composeFrames (weightedTwoRotationSuperposition A₁ B₁ θ n)
        (weightedTwoRotationSuperposition A₂ B₂ θ n) =
      (A₁ * A₂) • deltaFrame (so3AxisAngle (2 * θ) n) +
      (A₁ * B₂ + B₁ * A₂) • deltaFrame 1 +
      (B₁ * B₂) • deltaFrame (so3AxisAngle (-(2 * θ)) n) := by
  rw [composeFrames_weightedTwoRotationSuperposition_sameAxis, sub_self, so3AxisAngle_zero,
    show θ + θ = 2 * θ by ring, add_assoc ((A₁ * A₂) • _), ← add_smul]

/-- Coaxial same-angle collision witness showing that without distinctness of the four composite
rotations, matching coefficients against `C • δ₁ + D • δ₂ + E • δ₃ + F • δ₄` fails to enforce
`D = A₁ * B₂`. -/
theorem twoRotation_collision_nonunique_coeff_witness (θ : ℝ)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    composeFrames (weightedTwoRotationSuperposition 1 1 θ n)
        (weightedTwoRotationSuperposition 1 1 θ n) =
      (1 : ℂ) • deltaFrame (so3AxisAngle θ n * so3AxisAngle θ n) +
      (2 : ℂ) • deltaFrame (so3AxisAngle θ n * so3AxisAngle (-θ) n) +
      (0 : ℂ) • deltaFrame (so3AxisAngle (-θ) n * so3AxisAngle θ n) +
      (1 : ℂ) • deltaFrame (so3AxisAngle (-θ) n * so3AxisAngle (-θ) n) ∧
      (2 : ℂ) ≠ 1 * 1 := by
  refine ⟨?_, by norm_num⟩
  rw [composeFrames_weightedTwoRotationSuperposition_sameAxis_sameAngle]
  simp_rw [← so3AxisAngle_add]
  rw [show θ + θ = 2 * θ by ring, show θ + -θ = 0 by ring, show -θ + θ = 0 by ring,
    show -θ + -θ = -(2 * θ) by ring, so3AxisAngle_zero]
  simp only [one_mul, zero_smul, add_zero]; norm_num

end TwoRotationComposition

/-! ### 5. Inverse Wavefunctionals and Counterexamples -/

section InverseWavefunctionals

/-- Scalar identity-fiber inverse condition `(composeFrames Ψ Φ) {1} = 1`. -/
def IsIdentityFiberInverse {G : Type*} [Monoid G] [MeasurableSpace G]
    (Ψ Φ : ComplexMeasure G) : Prop := composeFrames Ψ Φ {1} = 1

theorem isIdentityFiberInverse_def {G : Type*} [Monoid G] [MeasurableSpace G]
    (Ψ Φ : ComplexMeasure G) : IsIdentityFiberInverse Ψ Φ ↔ composeFrames Ψ Φ {1} = 1 := by rfl

@[simp] theorem isIdentityFiberInverse_iff {G : Type*} [Monoid G] [MeasurableSpace G]
    (Ψ Φ : ComplexMeasure G) : IsIdentityFiberInverse Ψ Φ ↔ composeFrames Ψ Φ {1} = 1 := by rfl

theorem isIdentityFiberInverse_iff_prod_identityFiber {G : Type*} [Monoid G]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]
    (Ψ Φ : ComplexMeasure G) :
    IsIdentityFiberInverse Ψ Φ ↔
      (Ψ.prod Φ (ContinuousLinearMap.mul ℝ ℂ)) identityFiber = 1 := by
  rw [isIdentityFiberInverse_def, composeFrames_singleton_eq_prod_compositionFiber,
    identityFiber_def]

/-- Full two-sided convolution inverse condition `Ψ * Φ = δ₁` and `Φ * Ψ = δ₁`. -/
def IsConvolutionInverse {G : Type*} [Monoid G] [MeasurableSpace G]
    (Ψ Φ : ComplexMeasure G) : Prop :=
  composeFrames Ψ Φ = deltaFrame 1 ∧ composeFrames Φ Ψ = deltaFrame 1

theorem isConvolutionInverse_def {G : Type*} [Monoid G] [MeasurableSpace G]
    (Ψ Φ : ComplexMeasure G) : IsConvolutionInverse Ψ Φ ↔
      composeFrames Ψ Φ = deltaFrame 1 ∧ composeFrames Φ Ψ = deltaFrame 1 := by rfl

@[simp] theorem isConvolutionInverse_iff {G : Type*} [Monoid G] [MeasurableSpace G]
    (Ψ Φ : ComplexMeasure G) : IsConvolutionInverse Ψ Φ ↔
      composeFrames Ψ Φ = deltaFrame 1 ∧ composeFrames Φ Ψ = deltaFrame 1 := by rfl

/-- Every two-sided convolution inverse satisfies the weaker identity-fiber inverse condition
`IsIdentityFiberInverse Ψ Φ`. -/
theorem IsConvolutionInverse.isIdentityFiberInverse {G : Type*} [Monoid G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {Ψ Φ : ComplexMeasure G} (h : IsConvolutionInverse Ψ Φ) :
    IsIdentityFiberInverse Ψ Φ := by
  rw [isIdentityFiberInverse_def, h.1, deltaFrame_singleton_self]

/-- Deterministic frame transformations `c • deltaFrame g₀` (`c ≠ 0`) admit explicit two-sided
convolution inverses `c⁻¹ • deltaFrame g₀⁻¹`. -/
theorem isConvolutionInverse_smul_deltaFrame {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] {c : ℂ} (hc : c ≠ 0) (g₀ : G) :
    IsConvolutionInverse (c • deltaFrame g₀) (c⁻¹ • deltaFrame g₀⁻¹) := by
  rw [isConvolutionInverse_def]; constructor
  · rw [composeFrames_smul_left, composeFrames_smul_right, smul_smul, mul_inv_cancel₀ hc,
      one_smul, composeFrames_deltaFrame, mul_inv_cancel]
  · rw [composeFrames_smul_left, composeFrames_smul_right, smul_smul, inv_mul_cancel₀ hc,
      one_smul, composeFrames_deltaFrame, inv_mul_cancel]

private lemma so3AxisAngle_ne_one_of_cos_half_ne {θ : ℝ}
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (h1 : Real.cos (θ / 2) ≠ 1) (hm1 : Real.cos (θ / 2) ≠ -1) : so3AxisAngle θ n ≠ 1 := by
  intro h; rw [so3AxisAngle_def, Quaternion.toSO3Hom_eq_one_iff] at h
  rcases h with hpos | hneg
  · have hre := congrArg (fun q : unitary ℍ[ℝ] ↦ q.1.re) hpos
    simp only [Quaternion.axisAngle_re, OneMemClass.coe_one, QuaternionAlgebra.re_one] at hre
    exact h1 hre
  · have hval : Quaternion.axisAngle θ n.1.ofLp = (-1 : ℍ[ℝ]) := congrArg Subtype.val hneg
    have hre := congrArg QuaternionAlgebra.re hval
    simp only [Quaternion.axisAngle_re, QuaternionAlgebra.re_neg, QuaternionAlgebra.re_one] at hre
    exact hm1 hre

/-- **Erratum 2a Counterexample**: at `θ = π / 3` around `northPole 3`,
`Ψ = (1 / √2) • twoRotationSuperposition (π / 3) n₀` satisfies `IsIdentityFiberInverse Ψ Ψ`
yet assigns mass `1 / 2 ≠ 0` to `{so3AxisAngle (2 * π / 3) n₀}`, so `¬ IsConvolutionInverse Ψ Ψ`. -/
theorem identityFiberInverse_not_convolutionInverse_counterexample :
    let n₀ := Matrix.SpecialOrthogonalGroup.northPole 3
    let Ψ : ComplexMeasure (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (deltaFrame (so3AxisAngle (Real.pi / 3) n₀) +
        deltaFrame (so3AxisAngle (-(Real.pi / 3)) n₀))
    IsIdentityFiberInverse Ψ Ψ ∧
      composeFrames Ψ Ψ {so3AxisAngle (2 * Real.pi / 3) n₀} = 1 / 2 ∧
      composeFrames Ψ Ψ {so3AxisAngle (2 * Real.pi / 3) n₀} ≠ 0 ∧
      ¬ IsConvolutionInverse Ψ Ψ := by
  intro n₀ Ψ
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let R₁ := so3AxisAngle (2 * Real.pi / 3) n₀; let R₂ := so3AxisAngle (-(2 * Real.pi / 3)) n₀
  have hc2 : c * c = (1 / 2 : ℂ) := by
    dsimp [c]; rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hcomp : composeFrames Ψ Ψ =
      (1 / 2 : ℂ) • deltaFrame R₁ + (1 : ℂ) • deltaFrame 1 + (1 / 2 : ℂ) • deltaFrame R₂ := by
    rw [show Ψ = weightedTwoRotationSuperposition c c (Real.pi / 3) n₀ by
        simp [Ψ, c, weightedTwoRotationSuperposition_def, smul_add],
      composeFrames_weightedTwoRotationSuperposition_sameAxis_sameAngle]
    simp only [hc2, R₁, R₂, show 2 * (Real.pi / 3) = 2 * Real.pi / 3 by ring]; norm_num
  have hR₁_ne_one : R₁ ≠ 1 := so3AxisAngle_ne_one_of_cos_half_ne n₀
    (by rw [show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num)
    (by rw [show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num)
  have hR₂_ne_one : R₂ ≠ 1 := fun h ↦ hR₁_ne_one <| by
    rwa [show R₂ = R₁⁻¹ from so3AxisAngle_neg (2 * Real.pi / 3) n₀, inv_eq_one] at h
  have hR₁_ne_R₂ : R₁ ≠ R₂ := by
    rw [ne_eq, so3AxisAngle_pos_eq_neg_iff,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]; positivity
  have h_id : IsIdentityFiberInverse Ψ Ψ := by
    rw [isIdentityFiberInverse_def, hcomp, add_apply, add_apply, smul_apply, smul_apply,
      smul_apply, deltaFrame_singleton_of_ne hR₁_ne_one.symm, deltaFrame_singleton_self,
      deltaFrame_singleton_of_ne hR₂_ne_one.symm]; simp
  have h_half : composeFrames Ψ Ψ {R₁} = 1 / 2 := by
    rw [hcomp, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      deltaFrame_singleton_self, deltaFrame_singleton_of_ne hR₁_ne_one,
      deltaFrame_singleton_of_ne hR₁_ne_R₂]; simp
  refine ⟨h_id, h_half, by rw [h_half]; norm_num, fun hinv ↦ ?_⟩
  have h0 := congrArg (fun μ : ComplexMeasure (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ↦
    μ {R₁}) hinv.1
  rw [h_half, deltaFrame_singleton_of_ne hR₁_ne_one] at h0; norm_num at h0

/-- **Erratum 2b Disproof (Discrete zero-divisor obstruction)**: at `θ = π / 2` around
`northPole 3`, `Ψ = (1 / √2) • twoRotationSuperposition (π / 2) n₀` is annihilated on both sides by
`K = δ₁ - δ_{R(π, n₀)} ≠ 0`, so no `Φ` is a left or right convolution inverse of `Ψ`. -/
theorem twoRotation_pi_half_no_convolutionInverse :
    let n₀ := Matrix.SpecialOrthogonalGroup.northPole 3
    let Ψ : ComplexMeasure (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • twoRotationSuperposition (Real.pi / 2) n₀
    let K : ComplexMeasure (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
      deltaFrame 1 - deltaFrame (so3AxisAngle Real.pi n₀)
    K ≠ 0 ∧ composeFrames Ψ K = 0 ∧ composeFrames K Ψ = 0 ∧
      (∀ Φ, composeFrames Ψ Φ ≠ deltaFrame 1 ∧ composeFrames Φ Ψ ≠ deltaFrame 1) ∧
      ∀ Φ, ¬ IsConvolutionInverse Ψ Φ := by
  intro n₀ Ψ K
  have hpi : so3AxisAngle Real.pi n₀ ≠ 1 := twoRotationSuperposition_pi_counterexample.1
  have hK_ne : K ≠ 0 := fun hK0 ↦ by
    have hval := congrArg (fun μ : ComplexMeasure (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ↦
      μ {1}) hK0
    simp only [K, sub_apply, deltaFrame_singleton_self, deltaFrame_singleton_of_ne hpi.symm,
      FunLike.coe_zero, Pi.zero_apply] at hval; norm_num at hval
  have h1 : so3AxisAngle (Real.pi / 2) n₀ * so3AxisAngle Real.pi n₀ =
      so3AxisAngle (-(Real.pi / 2)) n₀ := by
    rw [← so3AxisAngle_add, show Real.pi / 2 + Real.pi = -(Real.pi / 2) + 2 * Real.pi by ring,
      so3AxisAngle_add, so3AxisAngle_two_pi, mul_one]
  have h2 : so3AxisAngle (-(Real.pi / 2)) n₀ * so3AxisAngle Real.pi n₀ =
      so3AxisAngle (Real.pi / 2) n₀ := by
    rw [← so3AxisAngle_add, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring]
  have h3 : so3AxisAngle Real.pi n₀ * so3AxisAngle (Real.pi / 2) n₀ =
      so3AxisAngle (-(Real.pi / 2)) n₀ := by
    rw [← so3AxisAngle_add, show Real.pi + Real.pi / 2 = -(Real.pi / 2) + 2 * Real.pi by ring,
      so3AxisAngle_add, so3AxisAngle_two_pi, mul_one]
  have h4 : so3AxisAngle Real.pi n₀ * so3AxisAngle (-(Real.pi / 2)) n₀ =
      so3AxisAngle (Real.pi / 2) n₀ := by
    rw [← so3AxisAngle_add, show Real.pi + -(Real.pi / 2) = Real.pi / 2 by ring]
  have hΨK : composeFrames Ψ K = 0 := by
    simp only [Ψ, K, twoRotationSuperposition_def, composeFrames_smul_left, add_composeFrames,
      composeFrames_sub, composeFrames_deltaFrame, mul_one, h1, h2]
    module
  have hKΨ : composeFrames K Ψ = 0 := by
    simp only [Ψ, K, twoRotationSuperposition_def, composeFrames_smul_right, sub_composeFrames,
      composeFrames_add, composeFrames_deltaFrame, one_mul, h3, h4]
    module
  have hno_lr : ∀ Φ, composeFrames Ψ Φ ≠ deltaFrame 1 ∧ composeFrames Φ Ψ ≠ deltaFrame 1 :=
    fun Φ ↦ ⟨fun hR ↦ hK_ne <| calc
        K = composeFrames K (deltaFrame 1) := (composeFrames_deltaFrame_one K).symm
        _ = composeFrames K (composeFrames Ψ Φ) := by rw [hR]
        _ = composeFrames (composeFrames K Ψ) Φ := (composeFrames_assoc K Ψ Φ).symm
        _ = 0 := by rw [hKΨ, zero_composeFrames],
      fun hL ↦ hK_ne <| calc
        K = composeFrames (deltaFrame 1) K := (deltaFrame_one_composeFrames K).symm
        _ = composeFrames (composeFrames Φ Ψ) K := by rw [hL]
        _ = composeFrames Φ (composeFrames Ψ K) := composeFrames_assoc Φ Ψ K
        _ = 0 := by rw [hΨK, composeFrames_zero]⟩
  exact ⟨hK_ne, hΨK, hKΨ, hno_lr, fun Φ hinv ↦ (hno_lr Φ).1 hinv.1⟩

/-- When `μ` assigns measure zero to every singleton, any composition involving
`wavefunctionalOfDensity μ f` vanishes on every singleton `{z}`. -/
theorem composeFrames_wavefunctionalOfDensity_singleton {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]
    {μ : Measure G} (hμ : ∀ x : G, μ {x} = 0) (f : G → ℂ) (Φ : ComplexMeasure G) (z : G) :
    composeFrames (wavefunctionalOfDensity μ f) Φ {z} = 0 ∧
      composeFrames Φ (wavefunctionalOfDensity μ f) {z} = 0 := by
  have hval : ∀ x : G, wavefunctionalOfDensity μ f {x} = 0 := fun x ↦ by
    by_cases hf : Integrable f μ
    · rw [wavefunctionalOfDensity_apply hf (MeasurableSet.singleton x),
        Measure.restrict_zero_set (hμ x), integral_zero_measure]
    · simp [wavefunctionalOfDensity_def, Measure.withDensityᵥ, hf]
  constructor
  · rw [composeFrames_singleton_symm]; simp_rw [hval]; exact VectorMeasure.integral_zero
  · rw [composeFrames_singleton]; simp_rw [hval]; exact VectorMeasure.integral_zero

/-- **Erratum 2b Disproof (Continuous density obstruction)**: under any atomless reference
measure `μ`, no density wavefunctional `wavefunctionalOfDensity μ f` admits an identity-fiber
inverse or a two-sided convolution inverse. -/
theorem wavefunctionalOfDensity_no_inverse_of_measure_singleton_zero {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]
    {μ : Measure G} (hμ : ∀ x : G, μ {x} = 0) (f : G → ℂ) (Φ : ComplexMeasure G) :
    composeFrames (wavefunctionalOfDensity μ f) Φ {1} = 0 ∧
      ¬ IsIdentityFiberInverse (wavefunctionalOfDensity μ f) Φ ∧
      ¬ IsIdentityFiberInverse Φ (wavefunctionalOfDensity μ f) ∧
      ¬ IsConvolutionInverse (wavefunctionalOfDensity μ f) Φ ∧
      ¬ IsConvolutionInverse Φ (wavefunctionalOfDensity μ f) := by
  obtain ⟨hL, hR⟩ := composeFrames_wavefunctionalOfDensity_singleton hμ f Φ 1
  refine ⟨hL, fun h ↦ zero_ne_one (by rwa [isIdentityFiberInverse_def, hL] at h),
    fun h ↦ zero_ne_one (by rwa [isIdentityFiberInverse_def, hR] at h),
    fun h ↦ zero_ne_one (by rw [← hL, h.1, deltaFrame_singleton_self]),
    fun h ↦ zero_ne_one (by rw [← hR, h.1, deltaFrame_singleton_self])⟩

/-- `Matrix.specialOrthogonalGroup (Fin 3) ℝ` ($SO(3)$) is infinite, witnessed by distinct
axis-angle rotations about `northPole 3`. -/
theorem infinite_so3 : Infinite (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ so3AxisAngle (Real.pi / (n + 2 : ℝ))
      (Matrix.SpecialOrthogonalGroup.northPole 3)) fun m n hmn ↦ ?_
  have hmem : ∀ k : ℕ, Real.pi / (k + 2 : ℝ) ∈ Set.Icc 0 Real.pi := fun k ↦
    ⟨div_nonneg Real.pi_pos.le (by positivity), div_le_self Real.pi_pos.le (by linarith)⟩
  have hcos : Real.cos (Real.pi / (m + 2 : ℝ)) = Real.cos (Real.pi / (n + 2 : ℝ)) := by
    simpa [so3AxisAngle_northPole_zero_zero] using congrArg
      (fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) 0 0) hmn
  have hinv : ((m + 2 : ℝ))⁻¹ = ((n + 2 : ℝ))⁻¹ := by
    simpa [div_eq_mul_inv, mul_comm, mul_assoc, Real.pi_ne_zero] using
      congrArg (· / Real.pi) (Real.injOn_cos (hmem m) (hmem n) hcos)
  exact Nat.cast_injective (by linarith [inv_injective hinv] : (m : ℝ) = (n : ℝ))

/-- Any finite left-invariant Borel measure on an infinite measurable group assigns measure zero
to every singleton. -/
theorem measure_singleton_eq_zero_of_infinite_isMulLeftInvariant {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableMul G] [Infinite G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] (x : G) : μ {x} = 0 := by
  have hconst : ∀ y : G, μ {y} = μ {x} := fun y ↦ by
    have hpre : (fun z : G ↦ (x * y⁻¹) * z) ⁻¹' {x} = {y} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
      have h' : x * (y⁻¹ * z) = x * 1 := by simpa [mul_assoc] using h
      exact (inv_mul_eq_one.mp (mul_left_cancel h')).symm
    rw [← hpre, measure_preimage_mul]
  by_contra hne
  have hpos : 0 < (μ {x}).toReal := ENNReal.toReal_pos hne (measure_ne_top μ {x})
  obtain ⟨N, hN⟩ := exists_nat_gt ((μ Set.univ).toReal / (μ {x}).toReal)
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq G N
  have hle : (μ (s : Set G)).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ _))
  rw [show μ (s : Set G) = (N : ℝ≥0∞) * μ {x} by rw [← sum_measure_singleton]; simp [hconst, hs],
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
  linarith [(div_lt_iff₀ hpos).mp hN]

/-- The normalized Haar probability measure on $SO(3)$ assigns measure zero to every singleton. -/
theorem haarProbMeasure_so3_singleton (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.SpecialOrthogonalGroup.haarProbMeasure 3 {R} = 0 :=
  let _ : Infinite (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := infinite_so3
  measure_singleton_eq_zero_of_infinite_isMulLeftInvariant _ R

/-- The Haar measure `Measure.haar` on $SO(3)$ assigns measure zero to every singleton. -/
theorem haar_so3_singleton (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (Measure.haar : Measure (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) {R} = 0 :=
  let _ : Infinite (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := infinite_so3
  measure_singleton_eq_zero_of_infinite_isMulLeftInvariant _ R

/-- **Erratum 2b Specialization to $SO(3)$**: no Haar-density wavefunctional on $SO(3)$ admits an
identity-fiber inverse or a convolution inverse. -/
theorem wavefunctionalOfDensity_so3_no_inverse
    (f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → ℂ)
    (Φ : ComplexMeasure (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    ¬ IsIdentityFiberInverse
        (wavefunctionalOfDensity (Matrix.SpecialOrthogonalGroup.haarProbMeasure 3) f) Φ ∧
      ¬ IsConvolutionInverse
        (wavefunctionalOfDensity (Matrix.SpecialOrthogonalGroup.haarProbMeasure 3) f) Φ ∧
      ¬ IsIdentityFiberInverse
        (wavefunctionalOfDensity (Measure.haar :
          Measure (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) f) Φ ∧
      ¬ IsConvolutionInverse
        (wavefunctionalOfDensity (Measure.haar :
          Measure (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) f) Φ := by
  have h1 := wavefunctionalOfDensity_no_inverse_of_measure_singleton_zero
    haarProbMeasure_so3_singleton f Φ
  have h2 := wavefunctionalOfDensity_no_inverse_of_measure_singleton_zero
    haar_so3_singleton f Φ
  exact ⟨h1.2.1, h1.2.2.2.1, h2.2.1, h2.2.2.2.1⟩

end InverseWavefunctionals

end Papers.arxiv_2312_13540
