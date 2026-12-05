module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhirayr Avetisyan, Abigail Brauer,
   Oderico-Benjamin Buran, Jimmy Morentin, Tianyi Wang, "Invariant Geometric Structures on
   Almost Abelian Lie Groups", arXiv:2308.09203, https://arxiv.org/abs/2308.09203. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.HermitianForm
public import PaperLib.Geometry.Complex.KahlerPotential
public import PaperLib.Geometry.Lie.LeftInvariantForm
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section

import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Sesquilinear Forms, Hermitian Metrics, Fundamental Forms, and Kähler Structures

Formalization under standard Lean axioms of smooth sesquilinear `(1, 0) ⊗ (0, 1)` forms,
Hermitian forms, Hermitian metrics, complexified Hermitian symmetry, fundamental `(1, 1)`-forms,
Kähler structures, and the canonical equivalence between `HermitianMetric` and
`TauCeti.SmoothTwoForm.IsHermitian` on arbitrary complex manifolds.

## Main declarations

* **General complex-manifold carriers**:
  `Papers.«arxiv-2308.09203».SesquilinearFormSection`,
  `Papers.«arxiv-2308.09203».HermitianFormSection`,
  `Papers.«arxiv-2308.09203».HermitianMetric`,
  `Papers.«arxiv-2308.09203».SesquilinearFormSection.mpullback`,
  `Papers.«arxiv-2308.09203».HermitianMetric.mpullback`,
  `Papers.«arxiv-2308.09203».HermitianMetric.IsLeftInvariant`,
  `Papers.«arxiv-2308.09203».HermitianMetric.IsRightInvariant`,
  `Papers.«arxiv-2308.09203».HermitianMetric.IsRightSubgroupInvariant`.
* **Complexified symmetry**:
  `Papers.«arxiv-2308.09203».SesquilinearFormSection.complexifiedEval`,
  `Papers.«arxiv-2308.09203».HermitianFormSection.complexifiedEval_symm`,
  `Papers.«arxiv-2308.09203».HermitianMetric.complexifiedEval_symm`.
* **Fundamental form and Kähler bridge**:
  `Papers.«arxiv-2308.09203».HermitianMetric.fundamentalForm`,
  `Papers.«arxiv-2308.09203».HermitianMetric.isHermitian_fundamentalForm`,
  `Papers.«arxiv-2308.09203».hermitianMetricOfSmoothTwoForm`,
  `Papers.«arxiv-2308.09203».hermitianMetricEquivSmoothTwoForm`,
  `Papers.«arxiv-2308.09203».HermitianMetric.IsKahler`,
  `Papers.«arxiv-2308.09203».HermitianMetric.isKahler_iff_isKahler_fundamentalForm`.

## Source correspondence

Corresponds to `arXiv:2308.09203v1`, Section 3 Part 3 (lines 469–510) and Section 4 Part 1
(lines 515–522):
* Hermitian forms and Hermitian metrics (`project_B-AMS.tex`, lines 469–473).
* Lemma (`project_B-AMS.tex`, lines 490–510): complexified Hermitian symmetry
  $h(V, W) = \overline{h(\overline{W}, \overline{V})}$ on $T_p^{(1,1)} G$.
* Definitions 4.1–4.2 (lines 515–522): fundamental form $\omega$ and Kähler
  structures ($d\omega = 0$).
-/

public section

open Bundle ContinuousLinearMap FiberBundle Function Manifold
open scoped ComplexConjugate ContDiff Manifold Matrix TensorProduct Topology
  TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2308_09203

private theorem isNormableSpace_tangentSpace {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (x : M) : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace 𝓘(ℝ, E)) x).isNormableSpace

attribute [local instance] isNormableSpace_tangentSpace

/-! ### 1. Smooth sesquilinear forms, Hermitian forms, and Hermitian metrics -/

/-- Smooth sesquilinear `(1, 0) ⊗ (0, 1)` form on a complex manifold `M` modelled on `𝓘(ℂ, E)`:
a smooth section of `Hom(TM, Hom(TM, ℂ))` that is `ℂ`-linear in its first tangent argument and
conjugate-linear in its second tangent argument with respect to `J_M`. -/
@[ext]
structure SesquilinearFormSection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] where
  /-- Underlying smooth real-bilinear `ℂ`-valued tangent bundle section. -/
  toSection :
    TauCeti.Manifold.BilinearSection 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) ℂ ∞
  /-- `ℂ`-linearity in the first slot: $h_x(J_x u, w) = i h_x(u, w)$. -/
  map_J_left' : ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
    toSection x (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u) w =
      Complex.I * toSection x u w
  /-- Conjugate-linearity in the second slot: $h_x(u, J_x w) = -i h_x(u, w)$. -/
  map_J_right' : ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
    toSection x u (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) =
      -Complex.I * toSection x u w

/-- Smooth Hermitian form on a complex manifold `M` modelled on `𝓘(ℂ, E)`: a nondegenerate smooth
sesquilinear `(1, 0) ⊗ (0, 1)` form with Hermitian symmetry $h_x(u, w) = \overline{h_x(w, u)}$. -/
@[ext]
structure HermitianFormSection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    extends SesquilinearFormSection E M where
  /-- Pointwise Hermitian symmetry $\overline{h_x(w, u)} = h_x(u, w)$. -/
  symm' : ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
    conj (toSesquilinearFormSection.toSection x w u) =
      toSesquilinearFormSection.toSection x u w
  /-- Pointwise nondegeneracy: if $h_x(u, w) = 0$ for all $w$, then $u = 0$. -/
  nondegenerate' : ∀ (x : M) (u : TangentSpace 𝓘(ℝ, E) x),
    (∀ w : TangentSpace 𝓘(ℝ, E) x, toSesquilinearFormSection.toSection x u w = 0) → u = 0

/-- Smooth Hermitian metric (Hermitian structure) on a complex manifold `M` modelled on `𝓘(ℂ, E)`:
a smooth sesquilinear `(1, 0) ⊗ (0, 1)` form with Hermitian symmetry that is strictly positive
definite at every point. -/
@[ext]
structure HermitianMetric (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    extends SesquilinearFormSection E M where
  /-- Pointwise Hermitian symmetry $\overline{h_x(w, u)} = h_x(u, w)$. -/
  symm' : ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
    conj (toSesquilinearFormSection.toSection x w u) =
      toSesquilinearFormSection.toSection x u w
  /-- Strict positive definiteness: $0 < \mathrm{Re}\, h_x(u, u)$ for every nonzero $u \in T_x M$.
  -/
  pos' : ∀ (x : M) (u : TangentSpace 𝓘(ℝ, E) x), u ≠ 0 →
    0 < (toSesquilinearFormSection.toSection x u u).re

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace SesquilinearFormSection

/-- Pointwise evaluation `h.eval x u w` of a smooth sesquilinear form on real tangent vectors. -/
def eval (h : SesquilinearFormSection E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) : ℂ :=
  h.toSection x u w

/-- Definitional unfolding of `SesquilinearFormSection.eval`. -/
theorem eval_def (h : SesquilinearFormSection E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) : h.eval x u w = h.toSection x u w := by rfl

@[simp, grind =]
theorem toSection_apply (h : SesquilinearFormSection E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) : h.toSection x u w = h.eval x u w := by rfl

/-- Pointwise extensionality for `SesquilinearFormSection`. -/
theorem ext_eval {h₁ h₂ : SesquilinearFormSection E M}
    (heq : ∀ x u w, h₁.eval x u w = h₂.eval x u w) : h₁ = h₂ := by
  ext x u w
  exact heq x u w

@[simp]
theorem eval_add_left (h : SesquilinearFormSection E M) (x : M)
    (u₁ u₂ w : TangentSpace 𝓘(ℝ, E) x) :
    h.eval x (u₁ + u₂) w = h.eval x u₁ w + h.eval x u₂ w := by
  simp [eval, -toSection_apply]

@[simp]
theorem eval_add_right (h : SesquilinearFormSection E M) (x : M)
    (u w₁ w₂ : TangentSpace 𝓘(ℝ, E) x) :
    h.eval x u (w₁ + w₂) = h.eval x u w₁ + h.eval x u w₂ := by
  simp [eval, -toSection_apply]

@[simp]
theorem eval_zero_left (h : SesquilinearFormSection E M) (x : M)
    (w : TangentSpace 𝓘(ℝ, E) x) : h.eval x 0 w = 0 := by
  simp [eval, -toSection_apply]

@[simp]
theorem eval_zero_right (h : SesquilinearFormSection E M) (x : M)
    (u : TangentSpace 𝓘(ℝ, E) x) : h.eval x u 0 = 0 := by
  simp [eval, -toSection_apply]

@[simp]
theorem eval_neg_left (h : SesquilinearFormSection E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) : h.eval x (-u) w = -h.eval x u w := by
  simp [eval, -toSection_apply]

@[simp]
theorem eval_neg_right (h : SesquilinearFormSection E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) : h.eval x u (-w) = -h.eval x u w := by
  simp [eval, -toSection_apply]

@[simp]
theorem eval_real_smul_left (h : SesquilinearFormSection E M) (x : M) (r : ℝ)
    (u w : TangentSpace 𝓘(ℝ, E) x) : h.eval x (r • u) w = (r : ℂ) * h.eval x u w := by
  simp [eval, -toSection_apply, Complex.real_smul]

@[simp]
theorem eval_real_smul_right (h : SesquilinearFormSection E M) (x : M) (r : ℝ)
    (u w : TangentSpace 𝓘(ℝ, E) x) : h.eval x u (r • w) = (r : ℂ) * h.eval x u w := by
  simp [eval, -toSection_apply, Complex.real_smul]

@[simp]
theorem eval_sum_left {ι : Type*} (h : SesquilinearFormSection E M) (x : M) (s : Finset ι)
    (f : ι → TangentSpace 𝓘(ℝ, E) x) (w : TangentSpace 𝓘(ℝ, E) x) :
    h.eval x (∑ i ∈ s, f i) w = ∑ i ∈ s, h.eval x (f i) w := by
  have hsum := map_sum (ContinuousLinearMap.flip (h.toSection x) w) f s
  simp only [ContinuousLinearMap.flip_apply, toSection_apply] at hsum
  exact hsum

@[simp]
theorem eval_sum_right {ι : Type*} (h : SesquilinearFormSection E M) (x : M)
    (u : TangentSpace 𝓘(ℝ, E) x) (s : Finset ι) (g : ι → TangentSpace 𝓘(ℝ, E) x) :
    h.eval x u (∑ j ∈ s, g j) = ∑ j ∈ s, h.eval x u (g j) := by
  have hsum := map_sum (h.toSection x u) g s
  simp only [toSection_apply] at hsum
  exact hsum

/-- `ℂ`-linearity in the first tangent argument with respect to `J_M`. -/
theorem eval_J_left (h : SesquilinearFormSection E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.eval x (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u) w =
      Complex.I * h.eval x u w :=
  h.map_J_left' x u w

/-- Conjugate-linearity in the second tangent argument with respect to `J_M`. -/
theorem eval_J_right (h : SesquilinearFormSection E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.eval x u (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) =
      -Complex.I * h.eval x u w :=
  h.map_J_right' x u w

/-- Every smooth sesquilinear `(1, 0) ⊗ (0, 1)` form is `J_M`-invariant:
$h_x(J_x u, J_x w) = h_x(u, w)$. -/
theorem eval_J_J (h : SesquilinearFormSection E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.eval x (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u)
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) =
      h.eval x u w := by
  rw [h.eval_J_left, h.eval_J_right]
  linear_combination -Complex.I_mul_I * h.eval x u w

/-- Canonical `ℂ`-bilinear extension of `h.eval x` to the complexified tangent space
`ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x`. -/
def complexifiedEval (h : SesquilinearFormSection E M) (x : M) :
    (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) →ₗ[ℂ] ℂ :=
  ({ toFun := fun u ↦ ((h.toSection x u).toLinearMap).liftBaseChange ℂ
     map_add' := fun u₁ u₂ ↦ by
       ext w
       simp
     map_smul' := fun r u ↦ by
       ext w
       simp [Complex.real_smul] } :
    TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ]
      ((ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) →ₗ[ℂ] ℂ)).liftBaseChange ℂ

@[simp, grind =]
theorem complexifiedEval_tmul (h : SesquilinearFormSection E M) (x : M) (a b : ℂ)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.complexifiedEval x (a ⊗ₜ[ℝ] u) (b ⊗ₜ[ℝ] w) = a * b * h.eval x u w := by
  simp only [complexifiedEval, LinearMap.liftBaseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, ContinuousLinearMap.coe_coe, toSection_apply, smul_eq_mul]
  ring

/-- `complexifiedEval` vanishes when its first argument lies in the `(0, 1)`-subspace. -/
@[simp]
theorem complexifiedEval_antiholomorphicPart_left (h : SesquilinearFormSection E M) (x : M)
    (u : TangentSpace 𝓘(ℝ, E) x) (Z : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    h.complexifiedEval x
        (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
          x).antiholomorphicPart u) Z = 0 := by
  have hJ :
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt x) u =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u :=
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt_apply x u
  refine TensorProduct.inductionOn Z ?_ ?_
  · intro b w
    rw [TauCeti.AlmostComplexStructure.antiholomorphicPart_apply, hJ]
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      complexifiedEval_tmul, eval_J_left, smul_eq_mul]
    linear_combination (2 : ℂ)⁻¹ * b * Complex.I_mul_I * h.eval x u w
  · intro z₁ z₂ hz₁ hz₂
    simp [hz₁, hz₂]

/-- `complexifiedEval` vanishes when its second argument lies in the `(1, 0)`-subspace. -/
@[simp]
theorem complexifiedEval_holomorphicPart_right (h : SesquilinearFormSection E M) (x : M)
    (Z : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) (w : TangentSpace 𝓘(ℝ, E) x) :
    h.complexifiedEval x Z
        (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
          x).holomorphicPart w) = 0 := by
  have hJ :
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt x) w =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w :=
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt_apply x w
  refine TensorProduct.inductionOn Z ?_ ?_
  · intro a u
    rw [TauCeti.AlmostComplexStructure.holomorphicPart_apply, hJ]
    simp only [map_smul, map_sub, smul_eq_mul, complexifiedEval_tmul, eval_J_right]
    linear_combination (2 : ℂ)⁻¹ * a * Complex.I_mul_I * h.eval x u w
  · intro z₁ z₂ hz₁ hz₂
    simp [hz₁, hz₂]

/-- Evaluating `complexifiedEval` on `(u^{(1,0)}, w^{(0,1)})` recovers `h.eval x u w`. -/
@[simp, grind =]
theorem complexifiedEval_holomorphicPart_antiholomorphicPart
    (h : SesquilinearFormSection E M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.complexifiedEval x
        (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
          x).holomorphicPart u)
        (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
          x).antiholomorphicPart w) = h.eval x u w := by
  have h₁ :=
    ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
      x).holomorphicPart_add_antiholomorphicPart u
  have h₂ :=
    ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
      x).holomorphicPart_add_antiholomorphicPart w
  have hexp : h.complexifiedEval x ((1 : ℂ) ⊗ₜ[ℝ] u) ((1 : ℂ) ⊗ₜ[ℝ] w) = h.eval x u w := by
    simp
  rw [← h₁, ← h₂] at hexp
  simpa only [map_add, LinearMap.add_apply, complexifiedEval_holomorphicPart_right,
    complexifiedEval_antiholomorphicPart_left, add_zero, zero_add] using hexp

private theorem contMDiffAt_mpullback_bilinear {E' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (b : TauCeti.Manifold.BilinearSection 𝓘(ℝ, E') E' (fun y : N ↦ TangentSpace 𝓘(ℝ, E') y) ℂ ∞)
    (x₀ : M) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℂ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℂ)
        (E := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℂ) x
        ((b (f x)).bilinearComp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x))) x₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hb := ((contMDiffAt_hom_bundle _).mp (b.contMDiff (f x₀))).2.comp x₀ hf.contMDiffAt
  have hdf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E') ∞
      (fun x : M ↦ inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E') id f
        (fun z ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f z) x₀ x) x₀ :=
    ContMDiffAt.mfderiv_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E')) (m := ∞) (n := ∞)
      hf.contMDiffAt (by simp)
  have hB1 : IsBoundedBilinearMap ℝ
      (fun p : (E' →L[ℝ] E' →L[ℝ] ℂ) × (E →L[ℝ] E') ↦ (p.1.comp p.2).flip) :=
    { add_left := fun _ _ _ ↦ by ext w u; simp
      smul_left := fun _ _ _ ↦ by ext w u; simp
      add_right := fun _ _ _ ↦ by ext w u; simp
      smul_right := fun _ _ _ ↦ by ext w u; simp
      bound := ⟨1, zero_lt_one, fun B L ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg zero_le_one (norm_nonneg B)) (norm_nonneg L)) fun w ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (norm_nonneg B)) (norm_nonneg L))
            (norm_nonneg w)) fun u ↦ ?_
        calc
          ‖B (L u) w‖ ≤ ‖B (L u)‖ * ‖w‖ := (B (L u)).le_opNorm w
          _ ≤ (‖B‖ * ‖L u‖) * ‖w‖ := by gcongr; exact B.le_opNorm (L u)
          _ ≤ (‖B‖ * (‖L‖ * ‖u‖)) * ‖w‖ := by gcongr; exact L.le_opNorm u
          _ = 1 * ‖B‖ * ‖L‖ * ‖w‖ * ‖u‖ := by ring⟩ }
  have hB2 : IsBoundedBilinearMap ℝ
      (fun p : (E' →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] E') ↦ (p.1.comp p.2).flip) :=
    { add_left := fun _ _ _ ↦ by ext u w; simp
      smul_left := fun _ _ _ ↦ by ext u w; simp
      add_right := fun _ _ _ ↦ by ext u w; simp
      smul_right := fun _ _ _ ↦ by ext u w; simp
      bound := ⟨1, zero_lt_one, fun B L ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg zero_le_one (norm_nonneg B)) (norm_nonneg L)) fun u ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (norm_nonneg B)) (norm_nonneg L))
            (norm_nonneg u)) fun w ↦ ?_
        calc
          ‖B (L w) u‖ ≤ ‖B (L w)‖ * ‖u‖ := (B (L w)).le_opNorm u
          _ ≤ (‖B‖ * ‖L w‖) * ‖u‖ := by gcongr; exact B.le_opNorm (L w)
          _ ≤ (‖B‖ * (‖L‖ * ‖w‖)) * ‖u‖ := by gcongr; exact L.le_opNorm w
          _ = 1 * ‖B‖ * ‖L‖ * ‖u‖ * ‖w‖ := by ring⟩ }
  have hstep1 := (hB1.contDiff (n := ∞)).comp_contMDiffAt (hb.prodMk_space hdf)
  have hstep2 := (hB2.contDiff (n := ∞)).comp_contMDiffAt (hstep1.prodMk_space hdf)
  refine hstep2.congr_of_eventuallyEq ?_
  have hU₁ := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀)
  have hU₂ := (hf x₀).continuousAt.preimage_mem_nhds
    ((trivializationAt E' (TangentSpace 𝓘(ℝ, E')) (f x₀)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E' (TangentSpace 𝓘(ℝ, E')) (f x₀)))
  filter_upwards [hU₁, hU₂] with y hy₁ (hy₂ : f y ∈ (trivializationAt E' _ (f x₀)).baseSet)
  ext u w
  rw [inCoordinates_apply_eq₂ (F₃ := ℂ) (E₃ := Bundle.Trivial M ℂ) hy₁ hy₁ (Set.mem_univ _)]
  simp only [Function.comp_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  rw [inCoordinates_apply_eq₂ (F₃ := ℂ) (E₃ := Bundle.Trivial N ℂ) hy₂ hy₂ (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, id_eq]
  simp only [← (trivializationAt E' (TangentSpace 𝓘(ℝ, E')) (f x₀)).symmL_apply (R := ℝ) hy₂,
    (trivializationAt E' (TangentSpace 𝓘(ℝ, E')) (f x₀)).symmL_continuousLinearMapAt hy₂,
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL_apply (R := ℝ) hy₁]

/-- Pullback `h.mpullback f hf` of a smooth sesquilinear `(1, 0) ⊗ (0, 1)` form along any smooth
holomorphic map `f : M → N`. -/
def mpullback {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    (f : M → N) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (h : SesquilinearFormSection E' N) : SesquilinearFormSection E M :=
  let hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by
    simpa only [modelWithCornersSelf_restrictScalars] using (hf.restrictScalars ℝ)
  { toSection := ⟨fun x ↦ (h.toSection (f x)).bilinearComp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x),
      contMDiffAt_mpullback_bilinear hfR h.toSection⟩
    map_J_left' := fun x u w ↦ by
      have hJ := TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
        (hf.mdifferentiable (by simp))
      have hcomm := (TauCeti.isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute u
      change h.eval (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x _) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w) =
        Complex.I * h.eval (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w)
      rw [hcomm, h.eval_J_left]
    map_J_right' := fun x u w ↦ by
      have hJ := TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
        (hf.mdifferentiable (by simp))
      have hcomm := (TauCeti.isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute w
      change h.eval (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x _) =
        -Complex.I * h.eval (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w)
      rw [hcomm, h.eval_J_right] }

@[simp, grind =]
theorem mpullback_eval {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    (f : M → N) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (h : SesquilinearFormSection E' N) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    (h.mpullback f hf).eval x u w =
      h.eval (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w) := by rfl

end SesquilinearFormSection

/-! ### 2. Complexified Hermitian symmetry (Section 3 Lemma, lines 490–510) -/

namespace HermitianFormSection

/-- Pointwise evaluation `h.eval x u w` of a `HermitianFormSection`. -/
def eval (h : HermitianFormSection E M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) : ℂ :=
  h.toSesquilinearFormSection.eval x u w

@[simp, grind =]
theorem eval_eq (h : HermitianFormSection E M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.toSesquilinearFormSection.eval x u w = h.eval x u w := by rfl

/-- Pointwise Hermitian symmetry $\overline{h_x(w, u)} = h_x(u, w)$. -/
theorem symm (h : HermitianFormSection E M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    conj (h.eval x w u) = h.eval x u w :=
  h.symm' x u w

/-- Pointwise nondegeneracy of a `HermitianFormSection`. -/
theorem nondegenerate (h : HermitianFormSection E M) (x : M) (u : TangentSpace 𝓘(ℝ, E) x)
    (hu : ∀ w, h.eval x u w = 0) : u = 0 :=
  h.nondegenerate' x u hu

/-- Complexified Hermitian symmetry on $T_x^{(1,1)} M = \mathbb{C} \otimes_{\mathbb{R}} T_x M$
(`project_B-AMS.tex`, lines 490–510): for every $V, W \in \mathbb{C} \otimes_{\mathbb{R}} T_x M$,
$h(V, W) = \overline{h(\overline{W}, \overline{V})}$, proved via the $(1, 0) \oplus (0, 1)$
decomposition $V = V_1 + V_2$, $W = W_1 + W_2$. -/
theorem complexifiedEval_symm (h : HermitianFormSection E M) (x : M)
    (V W : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    h.toSesquilinearFormSection.complexifiedEval x V W =
      conj (h.toSesquilinearFormSection.complexifiedEval x
        (TauCeti.tmulConj (TangentSpace 𝓘(ℝ, E) x) W)
        (TauCeti.tmulConj (TangentSpace 𝓘(ℝ, E) x) V)) := by
  have hcompl :=
    ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
      x).isCompl_eigenspace_baseChange_I_neg_I
  obtain ⟨V₁, hV₁, V₂, hV₂, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : V ∈ _)
  obtain ⟨W₁, hW₁, W₂, hW₂, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : W ∈ _)
  have hV₁' : V₁ ∈ LinearMap.range
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
        x).holomorphicPart := by
    rw [((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
      x).range_holomorphicPart]
    exact hV₁
  have hV₂' : V₂ ∈ LinearMap.range
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
        x).antiholomorphicPart := by
    rw [((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
      x).range_antiholomorphicPart]
    exact hV₂
  have hW₁' : W₁ ∈ LinearMap.range
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
        x).holomorphicPart := by
    rw [((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
      x).range_holomorphicPart]
    exact hW₁
  have hW₂' : W₂ ∈ LinearMap.range
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
        x).antiholomorphicPart := by
    rw [((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
      x).range_antiholomorphicPart]
    exact hW₂
  rcases hV₁' with ⟨v₁, rfl⟩
  rcases hV₂' with ⟨v₂, rfl⟩
  rcases hW₁' with ⟨w₁, rfl⟩
  rcases hW₂' with ⟨w₂, rfl⟩
  simp only [map_add, LinearMap.add_apply,
    TauCeti.AlmostComplexStructure.tmulConj_holomorphicPart,
    TauCeti.AlmostComplexStructure.tmulConj_antiholomorphicPart,
    SesquilinearFormSection.complexifiedEval_holomorphicPart_right,
    SesquilinearFormSection.complexifiedEval_antiholomorphicPart_left,
    SesquilinearFormSection.complexifiedEval_holomorphicPart_antiholomorphicPart,
    add_zero, zero_add, eval_eq]
  exact (h.symm x v₁ w₂).symm

end HermitianFormSection

/-! ### 3. Fundamental `(1, 1)`-forms, pullbacks, Kähler metrics, and `SmoothTwoForm` bridge -/

private def mapBilinearSectionCodomain {G₁ G₂ : Type*} [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] (L : G₁ →L[ℝ] G₂)
    (b : TauCeti.Manifold.BilinearSection 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) G₁ ∞) :
    TauCeti.Manifold.BilinearSection 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) G₂ ∞ :=
  ⟨fun x ↦ (ContinuousLinearMap.compL ℝ (TangentSpace 𝓘(ℝ, E) x) G₁ G₂ L).comp (b x),
    fun x₀ ↦ by
      rw [contMDiffAt_hom_bundle]
      have hb := (contMDiffAt_hom_bundle _).mp (b.contMDiff x₀)
      refine ⟨hb.1, ?_⟩
      let post : (E →L[ℝ] E →L[ℝ] G₁) →L[ℝ] (E →L[ℝ] E →L[ℝ] G₂) :=
        ContinuousLinearMap.compL ℝ E (E →L[ℝ] G₁) (E →L[ℝ] G₂)
          (ContinuousLinearMap.compL ℝ E G₁ G₂ L)
      refine ((post.contDiff (n := ∞)).comp_contMDiffAt hb.2).congr_of_eventuallyEq ?_
      filter_upwards [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀)] with y hy
      ext u w
      rw [inCoordinates_apply_eq₂ (F₃ := G₂) (E₃ := Bundle.Trivial M G₂) hy hy (Set.mem_univ _)]
      simp only [post, Function.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, Trivial.fiberBundle_trivializationAt']
      rw [inCoordinates_apply_eq₂ (F₃ := G₁) (E₃ := Bundle.Trivial M G₁) hy hy (Set.mem_univ _)]
      simp⟩

@[simp]
private theorem mapBilinearSectionCodomain_apply {G₁ G₂ : Type*} [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] (L : G₁ →L[ℝ] G₂)
    (b : TauCeti.Manifold.BilinearSection 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) G₁ ∞)
    (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    mapBilinearSectionCodomain L b x u w = L (b x u w) := rfl

/-- Left translation `(g * ·)` on a complex Lie group `G` is a complex `C^∞` local
diffeomorphism. -/
theorem isLocalDiffeomorph_mulLeft {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] (g : G) : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (g * ·) :=
  ({ toEquiv := Equiv.mulLeft g
     contMDiff_toFun := contMDiff_mul_left
     contMDiff_invFun := contMDiff_mul_left } : G ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ G).isLocalDiffeomorph

/-- Right translation `(· * g)` on a complex Lie group `G` is a complex `C^∞` local
diffeomorphism. -/
theorem isLocalDiffeomorph_mulRight {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] (g : G) : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (· * g) :=
  ({ toEquiv := Equiv.mulRight g
     contMDiff_toFun := contMDiff_mul_right
     contMDiff_invFun := contMDiff_mul_right } : G ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ G).isLocalDiffeomorph

/-- Group inversion `Inv.inv` on a complex Lie group `G` is a complex `C^∞` local
diffeomorphism. -/
theorem isLocalDiffeomorph_inv {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Inv.inv : G → G) :=
  ({ toEquiv := Equiv.inv G
     contMDiff_toFun := contMDiff_inv (I := 𝓘(ℂ, E)) (n := ∞)
     contMDiff_invFun := contMDiff_inv (I := 𝓘(ℂ, E)) (n := ∞) } :
    G ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ G).isLocalDiffeomorph

namespace HermitianMetric

/-- Pointwise evaluation `h.eval x u w` of a `HermitianMetric`. -/
def eval (h : HermitianMetric E M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) : ℂ :=
  h.toSesquilinearFormSection.eval x u w

/-- Definitional unfolding of `HermitianMetric.eval`. -/
theorem eval_def (h : HermitianMetric E M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.eval x u w = h.toSesquilinearFormSection.toSection x u w := by rfl

@[simp, grind =]
theorem toSesquilinear_eval (h : HermitianMetric E M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.toSesquilinearFormSection.eval x u w = h.eval x u w := by rfl

/-- Pointwise extensionality for `HermitianMetric`. -/
theorem ext_eval {h₁ h₂ : HermitianMetric E M}
    (heq : ∀ x u w, h₁.eval x u w = h₂.eval x u w) : h₁ = h₂ := by
  ext x u w
  exact heq x u w

/-- Pointwise Hermitian symmetry $\overline{h_x(w, u)} = h_x(u, w)$. -/
theorem symm (h : HermitianMetric E M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    conj (h.eval x w u) = h.eval x u w :=
  h.symm' x u w

/-- Strict positivity $0 < \mathrm{Re}\, h_x(u, u)$ on nonzero tangent vectors. -/
theorem pos (h : HermitianMetric E M) (x : M) {u : TangentSpace 𝓘(ℝ, E) x} (hu : u ≠ 0) :
    0 < (h.eval x u u).re :=
  h.pos' x u hu

@[simp]
theorem im_eval_self (h : HermitianMetric E M) (x : M) (u : TangentSpace 𝓘(ℝ, E) x) :
    (h.eval x u u).im = 0 :=
  Complex.conj_eq_iff_im.mp (h.symm x u u)

/-- Nonnegativity $0 \le \mathrm{Re}\, h_x(u, u)$ for every tangent vector $u$. -/
theorem eval_self_nonneg (h : HermitianMetric E M) (x : M) (u : TangentSpace 𝓘(ℝ, E) x) :
    0 ≤ (h.eval x u u).re := by
  by_cases hu : u = 0
  · subst hu; simp [eval]
  · exact (h.pos x hu).le

@[simp]
theorem eval_sum_left {ι : Type*} (h : HermitianMetric E M) (x : M) (s : Finset ι)
    (f : ι → TangentSpace 𝓘(ℝ, E) x) (w : TangentSpace 𝓘(ℝ, E) x) :
    h.eval x (∑ i ∈ s, f i) w = ∑ i ∈ s, h.eval x (f i) w :=
  h.toSesquilinearFormSection.eval_sum_left x s f w

@[simp]
theorem eval_sum_right {ι : Type*} (h : HermitianMetric E M) (x : M)
    (u : TangentSpace 𝓘(ℝ, E) x) (s : Finset ι) (g : ι → TangentSpace 𝓘(ℝ, E) x) :
    h.eval x u (∑ j ∈ s, g j) = ∑ j ∈ s, h.eval x u (g j) :=
  h.toSesquilinearFormSection.eval_sum_right x u s g

/-- `ℂ`-linearity in the first slot of `HermitianMetric.eval`. -/
theorem eval_J_left (h : HermitianMetric E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.eval x (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u) w =
      Complex.I * h.eval x u w :=
  h.toSesquilinearFormSection.eval_J_left x u w

/-- Conjugate-linearity in the second slot of `HermitianMetric.eval`. -/
theorem eval_J_right (h : HermitianMetric E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.eval x u (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) =
      -Complex.I * h.eval x u w :=
  h.toSesquilinearFormSection.eval_J_right x u w

/-- Every positive-definite `HermitianMetric` is nondegenerate and defines a
`HermitianFormSection`. -/
def toHermitianFormSection (h : HermitianMetric E M) : HermitianFormSection E M where
  toSesquilinearFormSection := h.toSesquilinearFormSection
  symm' := h.symm'
  nondegenerate' x u hu := by
    by_contra hne
    have hpos := h.pos x hne
    rw [eval, SesquilinearFormSection.eval_def, hu u, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

/-- Complexified Hermitian symmetry specialized to `HermitianMetric`. -/
theorem complexifiedEval_symm (h : HermitianMetric E M) (x : M)
    (V W : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    h.toSesquilinearFormSection.complexifiedEval x V W =
      conj (h.toSesquilinearFormSection.complexifiedEval x
        (TauCeti.tmulConj (TangentSpace 𝓘(ℝ, E) x) W)
        (TauCeti.tmulConj (TangentSpace 𝓘(ℝ, E) x) V)) :=
  h.toHermitianFormSection.complexifiedEval_symm x V W

/-- Pullback `h.mpullback f hf` of a `HermitianMetric` along any smooth local biholomorphism
`f : M → N`. -/
def mpullback {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    (f : M → N) (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (h : HermitianMetric E' N) : HermitianMetric E M where
  toSesquilinearFormSection := h.toSesquilinearFormSection.mpullback f hf.contMDiff
  symm' x u w := by
    simp only [SesquilinearFormSection.toSection_apply, SesquilinearFormSection.mpullback_eval,
      toSesquilinear_eval]
    exact h.symm (f x) _ _
  pos' x u hu := by
    have hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := hf.restrictScalars ℝ
    have hinj := (hfR.isInvertible_mfderiv (by simp) x).injective
    have hdu : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x u ≠ 0 :=
      fun h0 ↦ hu ((injective_iff_map_eq_zero _).mp hinj u h0)
    simpa only [SesquilinearFormSection.toSection_apply, SesquilinearFormSection.mpullback_eval,
      toSesquilinear_eval] using h.pos (f x) hdu

@[simp, grind =]
theorem mpullback_eval {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    (f : M → N) (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (h : HermitianMetric E' N) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    (h.mpullback f hf).eval x u w =
      h.eval (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w) := by rfl

/-- Fundamental real `2`-form $\omega = -\mathrm{Im}\, h = \frac{i}{2}(h - \overline{h})$ of a
Hermitian metric `h` (`project_B-AMS.tex`, Definition 4.1, lines 515–520). -/
def fundamentalForm (h : HermitianMetric E M) : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M :=
  let imSec :
      TauCeti.Manifold.BilinearSection 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) ℝ ∞ :=
    mapBilinearSectionCodomain Complex.imCLM h.toSection
  ⟨fun x ↦ (-((2⁻¹ : ℝ))) •
      TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ (imSec x),
    TauCeti.IsSmoothForm.mem_smoothBundleForms <| (TauCeti.isSmoothForm_def ∞ _).mpr fun x₀ ↦ by
      rw [contMDiffAt_continuousAlternatingMap_bundle]
      have hs := (contMDiffAt_hom_bundle _).mp (imSec.contMDiff x₀)
      refine ⟨contMDiffAt_id, ?_⟩
      let altL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) :=
        (-((2⁻¹ : ℝ))) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
      refine ((altL.contDiff (n := ∞)).comp_contMDiffAt hs.2).congr_of_eventuallyEq ?_
      filter_upwards [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀)] with y hy
      ext v
      have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
      rw [hv]
      simp only [altL, Function.comp_apply, smul_apply, ContinuousAlternatingMap.smul_apply,
        TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply,
        ContinuousAlternatingMap.inCoordinates,
        Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have hv' :
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y ∘ ![v 0, v 1] =
            ![(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y (v 0),
              (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y (v 1)] :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hv']
      have halt :
          ((TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ (imSec y))
            ![(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y (v 0),
              (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y (v 1)] : ℝ) =
            imSec y ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y (v 0))
              ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y (v 1)) -
            imSec y ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y (v 1))
              ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y (v 0)) :=
        TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply (E := E) (imSec y) _
      change (-(2⁻¹ : ℝ)) • ((TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ (imSec y))
        ![(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y (v 0),
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y (v 1)] : ℝ) = _
      rw [halt,
        inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hy hy (Set.mem_univ _),
        inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hy hy (Set.mem_univ _)]
      simp [Trivialization.symmL_apply _ hy]⟩

/-- Evaluation of `h.fundamentalForm` on tangent vectors `u, w` equals `-(h.eval x u w).im`. -/
@[grind =]
theorem fundamentalForm_eval₂ (h : HermitianMetric E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.fundamentalForm.eval₂ x u w = -(h.eval x u w).im := by
  rw [TauCeti.SmoothBundleForm.eval₂_apply]
  have halt :
      (TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
        (mapBilinearSectionCodomain Complex.imCLM h.toSection x)) ![u, w] =
        (h.eval x u w).im - (h.eval x w u).im :=
    TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply (E := E)
      (mapBilinearSectionCodomain Complex.imCLM h.toSection x) ![u, w]
  change (-(2⁻¹ : ℝ)) * (TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
      (mapBilinearSectionCodomain Complex.imCLM h.toSection x)) ![u, w] = -(h.eval x u w).im
  have hwu : (h.eval x w u).im = -(h.eval x u w).im := by
    have hs := congrArg Complex.im (h.symm x u w)
    rw [Complex.conj_im] at hs
    linarith
  rw [halt, hwu]
  ring

@[simp]
theorem fundamentalForm_apply_pair (h : HermitianMetric E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.fundamentalForm.1 x ![u, w] = -(h.eval x u w).im := by
  rw [← TauCeti.SmoothBundleForm.eval₂_apply, h.fundamentalForm_eval₂]

/-- Pullback commutes with `fundamentalForm`:
$(f^* h).\mathrm{fundamentalForm} = f^*(h.\mathrm{fundamentalForm})$. -/
@[simp]
theorem fundamentalForm_mpullback {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    (f : M → N) (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (h : HermitianMetric E' N) :
    (h.mpullback f hf).fundamentalForm =
      TauCeti.SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff h.fundamentalForm := by
  refine TauCeti.SmoothBundleForm.ext_eval₂ fun x u w ↦ ?_
  rw [fundamentalForm_eval₂, TauCeti.SmoothForm.eval₂_mpullback, fundamentalForm_eval₂,
    mpullback_eval]

/-- Complexified identity $\omega_{\mathbb{C}}(u, w) = \frac{i}{2}(h(u, w) - h(w, u))$
(`project_B-AMS.tex`, lines 541–550). -/
theorem mapCoeff_ofReal_fundamentalForm_apply (h : HermitianMetric E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM h.fundamentalForm).1 x ![u, w] =
      (Complex.I / 2) * (h.eval x u w - h.eval x w u) := by
  rw [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply,
    Complex.ofRealCLM_apply, h.fundamentalForm_apply_pair]
  have hs := (h.symm x w u).symm
  rw [hs]
  apply Complex.ext <;> simp; ring

/-- Polarization identity recovering `h.eval x u w` from `h.fundamentalForm`:
$h_x(u, w) = \omega_x(u, J_x w) - i \omega_x(u, w)$. -/
theorem eval_eq_fundamentalForm (h : HermitianMetric E M) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    h.eval x u w =
      (h.fundamentalForm.eval₂ x u
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) : ℂ) -
        Complex.I * (h.fundamentalForm.eval₂ x u w : ℂ) := by
  rw [h.fundamentalForm_eval₂, h.fundamentalForm_eval₂, h.eval_J_right]
  apply Complex.ext <;> simp

/-- `fundamentalForm` is injective on `HermitianMetric E M`. -/
theorem fundamentalForm_injective :
    Function.Injective (fundamentalForm (E := E) (M := M)) := by
  intro h₁ h₂ heq
  apply ext_eval
  intro x u w
  rw [h₁.eval_eq_fundamentalForm, h₂.eval_eq_fundamentalForm, heq]

/-- For every `h : HermitianMetric E M`, `h.fundamentalForm` satisfies
`TauCeti.SmoothTwoForm.IsHermitian E`. -/
theorem isHermitian_fundamentalForm (h : HermitianMetric E M) :
    h.fundamentalForm.IsHermitian E := by
  rw [TauCeti.SmoothTwoForm.isHermitian_iff]
  refine ⟨TauCeti.SmoothTwoForm.invariant_iff.mpr fun x u w ↦ ?_,
    TauCeti.SmoothTwoForm.tames_iff.mpr fun x u hu ↦ ?_⟩
  · rw [h.fundamentalForm_eval₂, h.fundamentalForm_eval₂]
    exact congrArg (fun z : ℂ ↦ -z.im) (h.toSesquilinearFormSection.eval_J_J x u w)
  · rw [h.fundamentalForm_eval₂, h.eval_J_right]
    simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      h.im_eval_self x u, mul_zero, zero_add, neg_one_mul, neg_neg]
    exact h.pos x hu

/-- Definition 4.2 (`project_B-AMS.tex`, lines 521–522): a Hermitian metric `h` is a **Kähler
metric** (Kähler structure) when its fundamental form `h.fundamentalForm` is `d`-closed. -/
def IsKahler (h : HermitianMetric E M) : Prop :=
  h.fundamentalForm.IsClosed

/-- Definitional unfolding of `HermitianMetric.IsKahler`. -/
theorem isKahler_def (h : HermitianMetric E M) :
    h.IsKahler ↔ h.fundamentalForm.IsClosed := Iff.rfl

@[simp, grind =]
theorem isKahler_iff (h : HermitianMetric E M) :
    h.IsKahler ↔ h.fundamentalForm.IsClosed := Iff.rfl

/-- Bridge between `HermitianMetric.IsKahler` and `TauCeti.SmoothTwoForm.IsKahler E`. -/
theorem isKahler_iff_isKahler_fundamentalForm (h : HermitianMetric E M) :
    h.IsKahler ↔ h.fundamentalForm.IsKahler E := by
  rw [TauCeti.SmoothTwoForm.isKahler_iff_isClosed_and_isHermitian, isKahler_iff]
  exact ⟨fun hc ↦ ⟨hc, h.isHermitian_fundamentalForm⟩, fun hc ↦ hc.1⟩

/-- Left-invariance of a `HermitianMetric` on a complex Lie group `G`: pullback along every left
translation `(g * ·)` fixes `h`. -/
def IsLeftInvariant {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] (h : HermitianMetric E G) : Prop :=
  ∀ g : G, h.mpullback (g * ·) (isLocalDiffeomorph_mulLeft g) = h

@[simp, grind =]
theorem isLeftInvariant_iff {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] {h : HermitianMetric E G} :
    h.IsLeftInvariant ↔
      ∀ g : G, h.mpullback (g * ·) (isLocalDiffeomorph_mulLeft g) = h := Iff.rfl

/-- `h : HermitianMetric E G` is left-invariant iff `h.fundamentalForm` is left-invariant. -/
theorem isLeftInvariant_iff_fundamentalForm {G : Type*} [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℂ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] (h : HermitianMetric E G) :
    h.IsLeftInvariant ↔ h.fundamentalForm.IsLeftInvariant := by
  rw [isLeftInvariant_iff, TauCeti.SmoothForm.isLeftInvariant_iff]
  refine forall_congr' fun g ↦ ?_
  rw [← fundamentalForm_injective.eq_iff, fundamentalForm_mpullback]

/-- Right-invariance of a `HermitianMetric` on a complex Lie group `G`: pullback along every right
translation `(· * g)` fixes `h`. -/
def IsRightInvariant {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] (h : HermitianMetric E G) : Prop :=
  ∀ g : G, h.mpullback (· * g) (isLocalDiffeomorph_mulRight g) = h

@[simp, grind =]
theorem isRightInvariant_iff {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] {h : HermitianMetric E G} :
    h.IsRightInvariant ↔
      ∀ g : G, h.mpullback (· * g) (isLocalDiffeomorph_mulRight g) = h := Iff.rfl

/-- Right-`Γ`-invariance of a `HermitianMetric` on a complex Lie group `G` for a subgroup
`Γ : Subgroup G`. -/
def IsRightSubgroupInvariant {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] (Γ : Subgroup G) (h : HermitianMetric E G) : Prop :=
  ∀ γ ∈ Γ, h.mpullback (· * γ) (isLocalDiffeomorph_mulRight γ) = h

@[simp, grind =]
theorem isRightSubgroupInvariant_iff {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] {Γ : Subgroup G} {h : HermitianMetric E G} :
    h.IsRightSubgroupInvariant Γ ↔
      ∀ γ ∈ Γ, h.mpullback (· * γ) (isLocalDiffeomorph_mulRight γ) = h := Iff.rfl

end HermitianMetric

private lemma eval₂_neg_J_left_of_isHermitian {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    σ.eval₂ x (-(TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u)) w =
      σ.eval₂ x u (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) := by
  have hinv := TauCeti.SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne
  have h1 := TauCeti.SmoothTwoForm.invariant_iff.mp hinv x u
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w)
  rw [(TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).apply_apply,
    TauCeti.SmoothBundleForm.eval₂_neg_right] at h1
  rw [TauCeti.SmoothBundleForm.eval₂_neg_left, h1]

/-- Construct a `HermitianMetric E M` from any `σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M` satisfying
`σ.IsHermitian E`, via $h_x(u, w) = \sigma_x(u, J_x w) - i \sigma_x(u, w)$. -/
def hermitianMetricOfSmoothTwoForm (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsHermitian E) : HermitianMetric E M :=
  let gR : TauCeti.Manifold.BilinearSection 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) ℝ ∞ :=
    σ.flatComp (-(TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M)).toEndomorphism
  let sR : TauCeti.Manifold.BilinearSection 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) ℝ ∞ :=
    ⟨σ.flat, σ.contMDiff_flat⟩
  let bC := mapBilinearSectionCodomain Complex.ofRealCLM gR -
    mapBilinearSectionCodomain (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I) sR
  have hbC : ∀ x u w,
      bC x u w =
        (σ.eval₂ x u (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) : ℂ) -
          Complex.I * (σ.eval₂ x u w : ℂ) := by
    intro x u w
    have hg : gR x u w =
        σ.eval₂ x u (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) := by
      simp only [gR, TauCeti.SmoothTwoForm.flatComp_apply, ContinuousLinearMap.comp_apply,
        TauCeti.SmoothTwoForm.flat_apply, TauCeti.SmoothAlmostComplexStructure.neg_toEndomorphism]
      exact eval₂_neg_J_left_of_isHermitian hσ x u w
    have hs : sR x u w = σ.eval₂ x u w := TauCeti.SmoothTwoForm.flat_apply σ x u w
    change (gR x u w : ℂ) - (sR x u w : ℝ) • Complex.I = _
    rw [hg, hs, Complex.real_smul, mul_comm]
  { toSesquilinearFormSection :=
      { toSection := bC
        map_J_left' := fun x u w ↦ by
          rw [hbC, hbC]
          have hinv := TauCeti.SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne
          have h₁ :
              σ.eval₂ x (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u)
                (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) =
                σ.eval₂ x u w :=
            TauCeti.SmoothTwoForm.invariant_iff.mp hinv x u w
          have h₂ :
              σ.eval₂ x (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u) w =
                -σ.eval₂ x u (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) := by
            have := eval₂_neg_J_left_of_isHermitian hσ x u w
            rw [TauCeti.SmoothBundleForm.eval₂_neg_left] at this
            linarith
          rw [h₁, h₂]
          apply Complex.ext <;> simp
        map_J_right' := fun x u w ↦ by
          rw [hbC, hbC,
            (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).apply_apply,
            TauCeti.SmoothBundleForm.eval₂_neg_right]
          apply Complex.ext <;> simp }
    symm' := fun x u w ↦ by
      rw [hbC, hbC]
      have hsym_g :
          σ.eval₂ x w (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u) =
            σ.eval₂ x u (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) := by
        rw [← eval₂_neg_J_left_of_isHermitian hσ x w u, TauCeti.SmoothBundleForm.eval₂_neg_left,
          TauCeti.SmoothBundleForm.eval₂_swap σ x u _]
      have hskew : σ.eval₂ x w u = -σ.eval₂ x u w :=
        TauCeti.SmoothBundleForm.eval₂_swap σ x w u
      rw [hsym_g, hskew]
      apply Complex.ext <;> simp
    pos' := fun x u hu ↦ by
      rw [hbC]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, zero_mul, mul_zero, sub_zero]
      exact TauCeti.SmoothTwoForm.tames_iff.mp hσ.tames x u hu }

@[simp]
theorem eval_hermitianMetricOfSmoothTwoForm (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsHermitian E) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    (hermitianMetricOfSmoothTwoForm σ hσ).eval x u w =
      (σ.eval₂ x u (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) : ℂ) -
        Complex.I * (σ.eval₂ x u w : ℂ) := by
  rw [HermitianMetric.eval_def]
  have hg :
      σ.flatComp
          (-(TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M)).toEndomorphism x u w =
        σ.eval₂ x u (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x w) := by
    simp only [TauCeti.SmoothTwoForm.flatComp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.SmoothTwoForm.flat_apply, TauCeti.SmoothAlmostComplexStructure.neg_toEndomorphism]
    exact eval₂_neg_J_left_of_isHermitian hσ x u w
  change ((σ.flatComp
      (-(TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M)).toEndomorphism x u w : ℝ) :
        ℂ) - (σ.flat x u w : ℝ) • Complex.I = _
  rw [hg, TauCeti.SmoothTwoForm.flat_apply, Complex.real_smul, mul_comm]

@[simp]
theorem fundamentalForm_hermitianMetricOfSmoothTwoForm (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsHermitian E) :
    (hermitianMetricOfSmoothTwoForm σ hσ).fundamentalForm = σ := by
  refine TauCeti.SmoothBundleForm.ext_eval₂ fun x u w ↦ ?_
  rw [HermitianMetric.fundamentalForm_eval₂, eval_hermitianMetricOfSmoothTwoForm]
  simp

@[simp]
theorem hermitianMetricOfSmoothTwoForm_fundamentalForm (h : HermitianMetric E M) :
    hermitianMetricOfSmoothTwoForm h.fundamentalForm h.isHermitian_fundamentalForm = h :=
  HermitianMetric.fundamentalForm_injective
    (fundamentalForm_hermitianMetricOfSmoothTwoForm _ _)

/-- Canonical bijection between `HermitianMetric E M` and
`{σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M // σ.IsHermitian E}` on any complex manifold `M`. -/
def hermitianMetricEquivSmoothTwoForm :
    HermitianMetric E M ≃ {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M // σ.IsHermitian E} where
  toFun h := ⟨h.fundamentalForm, h.isHermitian_fundamentalForm⟩
  invFun σ := hermitianMetricOfSmoothTwoForm σ.1 σ.2
  left_inv := hermitianMetricOfSmoothTwoForm_fundamentalForm
  right_inv σ := Subtype.ext (fundamentalForm_hermitianMetricOfSmoothTwoForm σ.1 σ.2)

end Papers.arxiv_2308_09203

end
