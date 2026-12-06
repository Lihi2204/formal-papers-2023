module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boumediene Hamzi, Marcus Hutter, Houman
   Owhadi, "Bridging Algorithmic Information Theory and Machine Learning: A New Approach to
   Kernel Learning", arXiv:2311.12624 (v1), https://arxiv.org/abs/2311.12624, DOI:
   https://doi.org/10.13140/RG.2.2.36344.01285 10.1016/j.physd.2024.134153. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Reproducing Kernel Hilbert Spaces (Appendix A)

Formalization of the classical reproducing kernel Hilbert space (RKHS) foundations from
Appendix A (`arXiv:2311.12624v1`), covering the classical definition of a real RKHS, the
equivalence with Mathlib's operator-valued `RKHS` typeclass, basic properties of reproducing
kernels (uniqueness, symmetry, positive semidefiniteness, and inner-product reproduction), the
Moore--Aronszajn existence theorem and Riesz-representation converse, and feature-space
realizations including infinite-dimensionality of feature spaces for strictly positive-definite
kernels (such as the Gaussian kernel on $\mathbb{R}^2$).

## Main declarations

* `Papers.arxiv_2311_12624.IsClassicalRKHS`: classical definition of a real reproducing kernel
  Hilbert space of functions on `X` with reproducing kernel `K : X → X → ℝ`.
* `Papers.arxiv_2311_12624.classicalKerFun`, `classicalKerFun_apply`,
  `classicalKerFun_unique`: canonical kernel section $K(x, \cdot)$ in `H`.
* `Papers.arxiv_2311_12624.isClassicalRKHS_of_rkhs`,
  `Papers.arxiv_2311_12624.exists_rkhs_of_isClassicalRKHS`,
  `Papers.arxiv_2311_12624.rkhs_of_isClassicalRKHS`,
  `Papers.arxiv_2311_12624.isClassicalRKHS_iff_exists_rkhs`: bidirectional equivalence between
  `IsClassicalRKHS H K` and Mathlib's `RKHS ℝ H X ℝ`.
* `Papers.arxiv_2311_12624.reproducingKernel_unique`, `reproducingKernel_symm`,
  `reproducingKernel_posSemidef`, `reproducingKernel_sum_nonneg`, `inner_classicalKerFun`,
  `prop1_reproducingKernel_properties`, `rkhs_norm_sq_eq_sSup`: uniqueness, symmetry, positive
  semidefiniteness, kernel inner-product identity, and variational RKHS norm formula.
* `Papers.arxiv_2311_12624.thm1_mooreAronszajn`,
  `Papers.arxiv_2311_12624.thm1_mooreAronszajn_of_quadraticForm`,
  `Papers.arxiv_2311_12624.thm1_converse_of_bounded_eval`: Moore--Aronszajn existence and
  bounded-evaluation converse.
* `Papers.arxiv_2311_12624.thm4_featureSpace_realization`,
  `Papers.arxiv_2311_12624.thm4_featureSpace_realization_of_posSemidef`,
  `Papers.arxiv_2311_12624.thm4_featureSpace_realization_continuous`,
  `Papers.arxiv_2311_12624.thm4_featureSpace_realization_on_subset`,
  `Papers.arxiv_2311_12624.thm4_continuous_featureSpace_realization_on_compact`,
  `Papers.arxiv_2311_12624.not_finiteDimensional_featureSpace_of_isStrictlyPosDef`: feature
  map and feature space realizations and infinite-dimensionality under strict positive
  definiteness.
* `Papers.arxiv_2311_12624.euclideanTwoInnerKernel`, `euclideanTwoInner_witness`,
  `Papers.arxiv_2311_12624.euclideanTwoGaussianKernel`,
  `Papers.arxiv_2311_12624.not_finiteDimensional_euclideanTwoGaussian_featureSpace`:
  concrete witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `main_accepted_29032024_arxiv.tex` (Appendix A and
  Section 2, line 150):
  - Definition A.1 (lines 434--453): `IsClassicalRKHS`, `classicalKerFun`,
    `isClassicalRKHS_of_rkhs`, `exists_rkhs_of_isClassicalRKHS`, `rkhs_of_isClassicalRKHS`,
    `isClassicalRKHS_iff_exists_rkhs`.
  - Proposition A.1 (lines 458--473): `reproducingKernel_unique`,
    `reproducingKernel_symm`, `reproducingKernel_posSemidef`, `reproducingKernel_sum_nonneg`,
    `inner_classicalKerFun`, `prop1_reproducingKernel_properties`.
  - Variational RKHS norm characterization (line 150): `rkhs_norm_sq_eq_sSup`.
  - Theorem A.1 (lines 484--491): `thm1_mooreAronszajn`,
    `thm1_mooreAronszajn_of_quadraticForm`, `thm1_converse_of_bounded_eval`.
  - Theorem A.2 and Footnote 4 (lines 499--504): `thm4_featureSpace_realization`,
    `thm4_featureSpace_realization_of_posSemidef`,
    `thm4_featureSpace_realization_continuous`, `thm4_featureSpace_realization_on_subset`,
    `thm4_continuous_featureSpace_realization_on_compact`,
    `not_finiteDimensional_featureSpace_of_isStrictlyPosDef`.

## Formalization Notes

None.
-/

public section

open InnerProductSpace Submodule
open scoped RealInnerProductSpace

namespace Papers.arxiv_2311_12624

universe u

/-! ### 1. Classical Reproducing Kernel Hilbert Spaces and Equivalence with `RKHS` -/

/-- Classical definition of a real reproducing kernel Hilbert space: a real Hilbert space `H` of
functions on `X` admitting `K : X → X → ℝ` such that each section `K x ·` belongs to `H`, the
span of `{K x · | x : X}` is dense in `H`, and point evaluation at `x` equals inner product
against `K x ·`. -/
structure IsClassicalRKHS (H : Type*) {X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] (K : X → X → ℝ) : Prop where
  /-- Every kernel section `y ↦ K x y` is represented by an element of `H`. -/
  kerFun_mem : ∀ x : X, ∃ k_x : H, ∀ y : X, k_x y = K x y
  /-- The linear span of the kernel sections is dense in `H`. -/
  dense_span :
    Submodule.topologicalClosure
      (Submodule.span ℝ {f : H | ∃ x : X, ∀ y : X, f y = K x y}) = ⊤
  /-- Reproducing property: point evaluation at `x` is inner product with `K x ·`. -/
  reproducing :
    ∀ (f : H) (x : X) (k_x : H), (∀ y : X, k_x y = K x y) → f x = ⟪f, k_x⟫_ℝ

/-- The canonical kernel section in `H` representing `y ↦ K x y`. -/
@[nolint defsWithUnderscore] noncomputable def classicalKerFun {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) (x : X) : H :=
  (hH.kerFun_mem x).choose

@[simp, grind =]
theorem classicalKerFun_apply {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) (x y : X) :
    classicalKerFun hH x y = K x y :=
  (hH.kerFun_mem x).choose_spec y

/-- Any element `k : H` agreeing pointwise with `K x ·` coincides with `classicalKerFun hH x`. -/
theorem classicalKerFun_unique {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K)
    {x : X} {k : H} (hk : ∀ y : X, k y = K x y) :
    k = classicalKerFun hH x :=
  DFunLike.ext k (classicalKerFun hH x) fun y ↦
    (hk y).trans (classicalKerFun_apply hH x y).symm

/-- Reproducing property expressed via `classicalKerFun`. -/
theorem reproducing_classicalKerFun {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) (f : H) (x : X) :
    f x = ⟪f, classicalKerFun hH x⟫_ℝ :=
  hH.reproducing f x (classicalKerFun hH x) (classicalKerFun_apply hH x)

@[simp]
theorem inner_classicalKerFun_right {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) (f : H) (x : X) :
    ⟪f, classicalKerFun hH x⟫_ℝ = f x :=
  (reproducing_classicalKerFun hH f x).symm

@[simp]
theorem inner_classicalKerFun_left {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) (x : X) (f : H) :
    ⟪classicalKerFun hH x, f⟫_ℝ = f x := by
  rw [real_inner_comm, inner_classicalKerFun_right hH]

/-- Addition in a classical RKHS acts pointwise on underlying functions. -/
theorem IsClassicalRKHS.add_apply {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) (f g : H) (x : X) :
    (f + g) x = f x + g x := by
  rw [reproducing_classicalKerFun hH (f + g) x, inner_add_left,
    inner_classicalKerFun_right, inner_classicalKerFun_right]

/-- Scalar multiplication in a classical RKHS acts pointwise on underlying functions. -/
theorem IsClassicalRKHS.smul_apply {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) (c : ℝ) (f : H) (x : X) :
    (c • f) x = c * f x := by
  rw [reproducing_classicalKerFun hH (c • f) x, inner_smul_left,
    RCLike.conj_to_real, inner_classicalKerFun_right]

/-- Pointwise evaluation in a classical RKHS is bounded by the norm of the kernel section. -/
theorem IsClassicalRKHS.abs_eval_le {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) (f : H) (x : X) :
    |f x| ≤ ‖classicalKerFun hH x‖ * ‖f‖ := by
  rw [reproducing_classicalKerFun hH f x, mul_comm]
  exact abs_real_inner_le_norm f (classicalKerFun hH x)

/-- Inner product of two kernel sections equals the kernel evaluation. -/
theorem inner_classicalKerFun {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) (x y : X) :
    ⟪classicalKerFun hH x, classicalKerFun hH y⟫_ℝ = K x y := by
  rw [inner_classicalKerFun_right hH, classicalKerFun_apply hH]

/-- A reproducing kernel is symmetric. -/
theorem reproducingKernel_symm {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) (x y : X) :
    K x y = K y x :=
  (inner_classicalKerFun hH x y).symm.trans
    ((real_inner_comm (classicalKerFun hH y) (classicalKerFun hH x)).trans
      (inner_classicalKerFun hH y x))

private lemma rkhs_kerFun_one_apply {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (x y : X) :
    RKHS.kerFun H x 1 y = RKHS.kernel H x y 1 := by
  rw [RKHS.kerFun_apply]
  have hadj : ((RKHS.kernel H y x).adjoint 1 : ℝ) = RKHS.kernel H x y 1 :=
    congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) ((RKHS.isHermitian_kernel H).apply x y)
  have hin := ContinuousLinearMap.adjoint_inner_right (RKHS.kernel H y x) (1 : ℝ) 1
  rw [hadj] at hin
  simp only [RCLike.inner_apply', RCLike.conj_to_real, one_mul, mul_one] at hin
  exact hin.symm

/-- Every real scalar `RKHS ℝ H X ℝ` satisfies `IsClassicalRKHS` with kernel
`fun x y ↦ RKHS.kernel H x y 1`. -/
theorem isClassicalRKHS_of_rkhs (H : Type*) {X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] :
    IsClassicalRKHS H (fun x y : X ↦ RKHS.kernel H x y 1) where
  kerFun_mem x := ⟨RKHS.kerFun H x 1, rkhs_kerFun_one_apply x⟩
  dense_span := by
    refine top_unique ?_
    rw [← RKHS.kerFun_dense H]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, v, rfl⟩
    have hsmul : RKHS.kerFun H x v = v • RKHS.kerFun H x 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rkhs_kerFun_one_apply x⟩)
  reproducing f x k_x hk := by
    have hkx : k_x = RKHS.kerFun H x 1 :=
      RKHS.ext fun y ↦ (hk y).trans (rkhs_kerFun_one_apply x y).symm
    rw [hkx, RKHS.inner_kerFun]
    simp

/-- Every real scalar `RKHS ℝ H X ℝ` whose kernel agrees with `K` satisfies
`IsClassicalRKHS H K`. -/
theorem isClassicalRKHS_of_rkhs_kernel_eq (H : Type*) {X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {K : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) :
    IsClassicalRKHS H K := by
  have heq : (fun x y : X ↦ RKHS.kernel H x y 1) = K := funext₂ hker
  exact heq ▸ isClassicalRKHS_of_rkhs H

/-- Every classical RKHS induces a Mathlib `RKHS ℝ H X ℝ` instance whose evaluation coercion
and reproducing kernel match those of `IsClassicalRKHS H K`. -/
theorem exists_rkhs_of_isClassicalRKHS {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) :
    ∃ inst : RKHS ℝ H X ℝ,
      (∀ (f : H) (x : X),
        @DFunLike.coe H X (fun _ ↦ ℝ)
          (@RKHS.instFunLike ℝ H X ℝ _ _ _ _ _ inst) f x = f x) ∧
      ∀ x y : X, @RKHS.kernel ℝ _ X ℝ _ _ H _ _ inst _ _ x y 1 = K x y := by
  let coeMap : H →L[ℝ] (X → ℝ) :=
    ContinuousLinearMap.pi fun x ↦ innerSL ℝ (classicalKerFun hH x)
  have hcoe_apply (f : H) (x : X) : coeMap f x = f x := by
    simp [coeMap]
  have hinj : Function.Injective coeMap := by
    intro f g hfg
    exact DFunLike.ext f g fun x ↦ by
      rw [← hcoe_apply f x, ← hcoe_apply g x, hfg]
  let inst : RKHS ℝ H X ℝ :=
    { coeCLM := coeMap
      coeCLM_injective := hinj }
  refine ⟨inst, hcoe_apply, fun x y ↦ ?_⟩
  have hkerFun (z : X) :
      @RKHS.kerFun ℝ _ X ℝ _ _ H _ _ inst _ _ z 1 = classicalKerFun hH z := by
    refine ext_inner_right ℝ fun f ↦ ?_
    rw [@RKHS.kerFun_inner ℝ _ X ℝ _ _ H _ _ inst _ _ z 1 f]
    simp only [RCLike.inner_apply', RCLike.conj_to_real, one_mul, inner_classicalKerFun_left]
    exact hcoe_apply f z
  have hki := @RKHS.kernel_inner ℝ _ X ℝ _ _ H _ _ inst _ _ x y 1 1
  simp only [hkerFun, RCLike.inner_apply', RCLike.conj_to_real, mul_one] at hki
  rw [hki, inner_classicalKerFun_left, classicalKerFun_apply]

/-- Nonempty subtype packaging the Mathlib `RKHS ℝ H X ℝ` instance induced by
`IsClassicalRKHS H K`. -/
theorem rkhs_of_isClassicalRKHS {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) :
    Nonempty
      { inst : RKHS ℝ H X ℝ //
        ∀ x y : X, @RKHS.kernel ℝ _ X ℝ _ _ H _ _ inst _ _ x y 1 = K x y } := by
  obtain ⟨inst, _, hker⟩ := exists_rkhs_of_isClassicalRKHS hH
  exact ⟨⟨inst, hker⟩⟩

/-- Bidirectional characterization: for a real Hilbert space `H` of functions on `X`,
`IsClassicalRKHS H K` holds if and only if `H` admits an `RKHS ℝ H X ℝ` structure whose
evaluation coercion agrees with `⇑·` and whose reproducing kernel equals `K`. -/
theorem isClassicalRKHS_iff_exists_rkhs {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] (K : X → X → ℝ) :
    IsClassicalRKHS H K ↔
      ∃ inst : RKHS ℝ H X ℝ,
        (∀ f : H, (@RKHS.coeCLM ℝ H X ℝ _ _ _ _ _ inst f : X → ℝ) = ⇑f) ∧
        ∀ x y : X, @RKHS.kernel ℝ _ X ℝ _ _ H _ _ inst _ _ x y 1 = K x y := by
  constructor
  · intro hH
    obtain ⟨inst, hcoe, hker⟩ := exists_rkhs_of_isClassicalRKHS hH
    exact ⟨inst, fun f ↦ funext (hcoe f), hker⟩
  · rintro ⟨inst, hcoe, hker⟩
    have hrkhs :
        @IsClassicalRKHS H X _ _ _ (@RKHS.instFunLike ℝ H X ℝ _ _ _ _ _ inst) K :=
      @isClassicalRKHS_of_rkhs_kernel_eq H X _ _ _ inst K hker
    have hcoe_pt : ∀ (f : H) (x : X),
        @DFunLike.coe H X (fun _ ↦ ℝ)
          (@RKHS.instFunLike ℝ H X ℝ _ _ _ _ _ inst) f x = f x :=
      fun f x ↦ congrFun (hcoe f) x
    refine ⟨fun x ↦ ?_, ?_, fun f x k_x hk ↦ ?_⟩
    · obtain ⟨k_x, hk_x⟩ :=
        @IsClassicalRKHS.kerFun_mem H X _ _ _
          (@RKHS.instFunLike ℝ H X ℝ _ _ _ _ _ inst) K hrkhs x
      exact ⟨k_x, fun y ↦ (hcoe_pt k_x y).symm.trans (hk_x y)⟩
    · have hset : {f : H | ∃ x : X, ∀ y : X, f y = K x y} =
          {f : H | ∃ x : X, ∀ y : X,
            @DFunLike.coe H X (fun _ ↦ ℝ)
              (@RKHS.instFunLike ℝ H X ℝ _ _ _ _ _ inst) f y = K x y} := by
        ext f
        simp only [Set.mem_ofPred_eq, hcoe_pt]
      rw [hset]
      exact @IsClassicalRKHS.dense_span H X _ _ _
        (@RKHS.instFunLike ℝ H X ℝ _ _ _ _ _ inst) K hrkhs
    · exact (hcoe_pt f x).symm.trans
        (@IsClassicalRKHS.reproducing H X _ _ _
          (@RKHS.instFunLike ℝ H X ℝ _ _ _ _ _ inst) K hrkhs f x k_x
          fun y ↦ (hcoe_pt k_x y).trans (hk y))

/-! ### 2. Properties of Reproducing Kernels (Proposition 1) -/

/-- The reproducing kernel of a classical RKHS `H` is unique. -/
theorem reproducingKernel_unique {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K₁ K₂ : X → X → ℝ}
    (h₁ : IsClassicalRKHS H K₁) (h₂ : IsClassicalRKHS H K₂) :
    K₁ = K₂ := by
  ext x y
  calc
    K₁ x y = classicalKerFun h₁ x y := (classicalKerFun_apply h₁ x y).symm
    _ = ⟪classicalKerFun h₁ x, classicalKerFun h₂ y⟫_ℝ :=
      reproducing_classicalKerFun h₂ (classicalKerFun h₁ x) y
    _ = classicalKerFun h₂ y x := inner_classicalKerFun_left h₁ x (classicalKerFun h₂ y)
    _ = K₂ y x := classicalKerFun_apply h₂ y x
    _ = K₂ x y := reproducingKernel_symm h₂ y x

/-- A reproducing kernel is positive semidefinite as an `X × X` matrix over `ℝ`. -/
theorem reproducingKernel_posSemidef {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) :
    Matrix.PosSemidef K :=
  TauCeti.posSemidef_of_inner_eq (inner_classicalKerFun hH)

/-- Explicit finite quadratic-form nonnegativity of a reproducing kernel. -/
theorem reproducingKernel_sum_nonneg {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K)
    (q : ℕ) (hq : 0 < q) (β : Fin q → ℝ) (x : Fin q → X) :
    0 ≤ ∑ i, ∑ j, β i * β j * K (x i) (x j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hsum :
      (∑ i, ∑ j, β i * β j * K (x i) (x j)) =
        ‖∑ i : Fin (m + 1), β i • classicalKerFun hH (x i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_classicalKerFun hH (x i) (x j)]
    ring
  rw [hsum]
  exact sq_nonneg _

/-- Combined statement of the four reproducing-kernel properties: uniqueness, symmetry,
positive semidefiniteness (both matrix and finite-sum forms), and inner-product reproduction. -/
theorem prop1_reproducingKernel_properties {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) :
    (∀ K' : X → X → ℝ, IsClassicalRKHS H K' → K' = K) ∧
    (∀ x y : X, K x y = K y x) ∧
    (Matrix.PosSemidef K ∧
      ∀ (q : ℕ), 0 < q → ∀ (β : Fin q → ℝ) (x : Fin q → X),
        0 ≤ ∑ i, ∑ j, β i * β j * K (x i) (x j)) ∧
    (∀ x y : X, ⟪classicalKerFun hH x, classicalKerFun hH y⟫_ℝ = K x y) :=
  ⟨fun _ h' ↦ reproducingKernel_unique h' hH,
    reproducingKernel_symm hH,
    ⟨reproducingKernel_posSemidef hH, reproducingKernel_sum_nonneg hH⟩,
    inner_classicalKerFun hH⟩

private lemma exists_fin_sum_classicalKerFun_of_mem_span {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) {w : H}
    (hw : w ∈ Submodule.span ℝ {f : H | ∃ x : X, ∀ y : X, f y = K x y}) :
    ∃ (q : ℕ) (c : Fin q → ℝ) (x : Fin q → X),
      w = ∑ i : Fin q, c i • classicalKerFun hH (x i) := by
  induction hw using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x₀, hx₀⟩ := hf
    exact ⟨1, fun _ ↦ 1, fun _ ↦ x₀, by
      simpa [one_smul] using classicalKerFun_unique hH hx₀⟩
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | add w₁ w₂ _ _ hw₁ hw₂ =>
    obtain ⟨q₁, c₁, x₁, rfl⟩ := hw₁
    obtain ⟨q₂, c₂, x₂, rfl⟩ := hw₂
    refine ⟨q₁ + q₂, Sum.elim c₁ c₂ ∘ finSumFinEquiv.symm,
      Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm, ?_⟩
    symm
    calc ∑ i : Fin (q₁ + q₂),
          (Sum.elim c₁ c₂ ∘ finSumFinEquiv.symm) i •
            classicalKerFun hH ((Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm) i)
        = ∑ s : Fin q₁ ⊕ Fin q₂,
            Sum.elim c₁ c₂ s • classicalKerFun hH (Sum.elim x₁ x₂ s) :=
          Equiv.sum_comp finSumFinEquiv.symm
            (fun s ↦ Sum.elim c₁ c₂ s • classicalKerFun hH (Sum.elim x₁ x₂ s))
      _ = ∑ i : Fin q₁, c₁ i • classicalKerFun hH (x₁ i) +
            ∑ j : Fin q₂, c₂ j • classicalKerFun hH (x₂ j) :=
          Fintype.sum_sum_type _
  | smul a w _ hw =>
    obtain ⟨q, c, x, rfl⟩ := hw
    exact ⟨q, a • c, x, by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]⟩

/-- **Variational RKHS Norm Formula**: in any classical reproducing kernel Hilbert space `H`
with reproducing kernel `K`, `‖u‖ ^ 2` equals the supremum of `(∑ i, c i * u (x i)) ^ 2 /
(∑ i, ∑ j, c i * c j * K (x i) (x j))` over finite linear combinations with positive quadratic
form. -/
theorem rkhs_norm_sq_eq_sSup {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] {K : X → X → ℝ} (hH : IsClassicalRKHS H K) (u : H) :
    ‖u‖ ^ 2 = sSup {r : ℝ | ∃ (q : ℕ) (c : Fin q → ℝ) (x : Fin q → X),
      0 < ∑ i, ∑ j, c i * c j * K (x i) (x j) ∧
      r = (∑ i, c i * u (x i)) ^ 2 / (∑ i, ∑ j, c i * c j * K (x i) (x j))} := by
  let S : Set ℝ := {r : ℝ | ∃ (q : ℕ) (c : Fin q → ℝ) (x : Fin q → X),
    0 < ∑ i, ∑ j, c i * c j * K (x i) (x j) ∧
    r = (∑ i, c i * u (x i)) ^ 2 / (∑ i, ∑ j, c i * c j * K (x i) (x j))}
  have hinner_eq : ∀ {q : ℕ} (c : Fin q → ℝ) (x : Fin q → X),
      ⟪u, ∑ i : Fin q, c i • classicalKerFun hH (x i)⟫_ℝ = ∑ i : Fin q, c i * u (x i) := by
    intro q c x
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, inner_classicalKerFun_right, mul_comm]
  have hnorm_eq : ∀ {q : ℕ} (c : Fin q → ℝ) (x : Fin q → X),
      ‖∑ i : Fin q, c i • classicalKerFun hH (x i)‖ ^ 2 =
        ∑ i : Fin q, ∑ j : Fin q, c i * c j * K (x i) (x j) := by
    intro q c x
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_classicalKerFun hH]
    ring
  have hS_ub : ∀ r ∈ S, r ≤ ‖u‖ ^ 2 := by
    rintro r ⟨q, c, x, hpos, rfl⟩
    let w : H := ∑ i : Fin q, c i • classicalKerFun hH (x i)
    have hw_pos : 0 < ‖w‖ ^ 2 := by simpa only [w, hnorm_eq c x] using hpos
    have hcs_sq : ⟪u, w⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
      have habs : |⟪u, w⟫_ℝ| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
      have hsq := sq_le_sq₀ (abs_nonneg ⟪u, w⟫_ℝ) (mul_nonneg (norm_nonneg u) (norm_nonneg w))
        |>.mpr habs
      simpa only [sq_abs, mul_pow] using hsq
    rw [← hinner_eq c x, ← hnorm_eq c x]
    exact (div_le_iff₀ hw_pos).mpr hcs_sq
  change ‖u‖ ^ 2 = sSup S
  by_cases hu : u = 0
  · subst hu
    have h0_eval : ∀ x : X, (0 : H) x = 0 := fun x ↦ by
      rw [reproducing_classicalKerFun hH 0 x, inner_zero_left]
    have hS_sub : ∀ r ∈ S, r = 0 := by
      rintro r ⟨q, c, x, _, rfl⟩
      simp [h0_eval]
    rw [norm_zero, zero_pow two_ne_zero]
    rcases S.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Real.sSup_empty]
    · obtain ⟨r₀, hr₀⟩ := hne
      have hr0_eq : r₀ = 0 := hS_sub r₀ hr₀
      exact le_antisymm (le_csSup ⟨0, fun r hr ↦ (hS_sub r hr).le⟩ (hr0_eq ▸ hr₀))
        (csSup_le ⟨r₀, hr₀⟩ fun r hr ↦ (hS_sub r hr).le)
  · have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_norm_pos
    have happrox : ∀ M < ‖u‖ ^ 2, ∃ r ∈ S, M < r := by
      intro M hM
      let ε : ℝ := ‖u‖ ^ 2 - max 0 M
      have hε_pos : 0 < ε := sub_pos.mpr (max_lt hu_sq_pos hM)
      let δ : ℝ := min (‖u‖ / 2) (Real.sqrt ε / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hu_norm_pos) (half_pos (Real.sqrt_pos.mpr hε_pos))
      have hu_clos : u ∈ closure
          (Submodule.span ℝ {f : H | ∃ x : X, ∀ y : X, f y = K x y} : Set H) := by
        have htop : u ∈ (⊤ : Submodule ℝ H) := Submodule.mem_top
        rw [← hH.dense_span] at htop
        exact htop
      obtain ⟨w, hw_mem, hdist⟩ := Metric.mem_closure_iff.mp hu_clos δ hδ_pos
      have hw_norm_sub : ‖u - w‖ < δ := by simpa only [dist_eq_norm] using hdist
      have hw_pos_norm : ‖u‖ / 2 < ‖w‖ := by
        have htri : ‖u‖ - ‖w‖ ≤ ‖u - w‖ := norm_sub_norm_le u w
        have hlt1 : ‖u - w‖ < ‖u‖ / 2 := lt_of_lt_of_le hw_norm_sub (min_le_left _ _)
        linarith
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans (half_pos hu_norm_pos) hw_pos_norm)
      have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
      obtain ⟨q, c, x, rfl⟩ := exists_fin_sum_classicalKerFun_of_mem_span hH hw_mem
      let w0 : H := ∑ i : Fin q, c i • classicalKerFun hH (x i)
      change w0 ≠ 0 at hw_ne
      change 0 < ‖w0‖ ^ 2 at hw_sq_pos
      change ‖u - w0‖ < δ at hw_norm_sub
      let α : ℝ := ⟪u, w0⟫_ℝ / ‖w0‖ ^ 2
      have horth : ⟪u - α • w0, (α - 1) • w0⟫_ℝ = 0 := by
        rw [inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq]
        have hmul : α * ‖w0‖ ^ 2 = ⟪u, w0⟫_ℝ := div_mul_cancel₀ _ hw_sq_pos.ne'
        rw [hmul, sub_self, mul_zero]
      have hdecomp : u - w0 = (u - α • w0) + (α - 1) • w0 := by
        rw [sub_smul, one_smul]
        abel
      have hpyth : ‖u - w0‖ ^ 2 = ‖u - α • w0‖ ^ 2 + ‖(α - 1) • w0‖ ^ 2 := by
        nth_rw 1 [hdecomp]
        rw [norm_add_sq_real, horth, mul_zero, add_zero]
      have hproj_sq : ‖u - α • w0‖ ^ 2 = ‖u‖ ^ 2 - ⟪u, w0⟫_ℝ ^ 2 / ‖w0‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs]
        dsimp only [α]
        field_simp [hw_sq_pos.ne']
        ring
      have hgap : ‖u‖ ^ 2 - ⟪u, w0⟫_ℝ ^ 2 / ‖w0‖ ^ 2 ≤ ‖u - w0‖ ^ 2 := by
        linarith [sq_nonneg ‖(α - 1) • w0‖]
      have hw0_sq_lt : ‖u - w0‖ ^ 2 < (Real.sqrt ε / 2) ^ 2 := by
        have hlt2 : ‖u - w0‖ < Real.sqrt ε / 2 := lt_of_lt_of_le hw_norm_sub (min_le_right _ _)
        exact sq_lt_sq' (by linarith [norm_nonneg (u - w0)]) hlt2
      have hsqrt_sq : (Real.sqrt ε / 2) ^ 2 = ε / 4 := by
        rw [div_pow, Real.sq_sqrt hε_pos.le]
        norm_num
      have hgt : M < ⟪u, w0⟫_ℝ ^ 2 / ‖w0‖ ^ 2 := by
        have hm_le : M ≤ max 0 M := le_max_right 0 M
        linarith
      refine ⟨(∑ i, c i * u (x i)) ^ 2 / (∑ i, ∑ j, c i * c j * K (x i) (x j)),
        ⟨q, c, x, hnorm_eq c x ▸ hw_sq_pos, rfl⟩, ?_⟩
      simpa only [← hinner_eq c x, ← hnorm_eq c x] using hgt
    obtain ⟨r₀, hr₀_mem, _⟩ := happrox 0 hu_sq_pos
    have hSne : S.Nonempty := ⟨r₀, hr₀_mem⟩
    have hbdd : BddAbove S := ⟨‖u‖ ^ 2, hS_ub⟩
    refine le_antisymm ?_ (csSup_le hSne hS_ub)
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr_mem, hr_gt⟩ := happrox (sSup S) hlt
    exact (lt_of_lt_of_le hr_gt (le_csSup hbdd hr_mem)).false

/-! ### 3. Moore--Aronszajn Existence and Riesz Converse (Theorem 1) -/

/-- **Moore--Aronszajn Existence Theorem**: every symmetric positive-semidefinite kernel
`K : X → X → ℝ` is the reproducing kernel of a real Hilbert space of functions on `X`. -/
theorem thm1_mooreAronszajn {X : Type u} (K : X → X → ℝ)
    (hsymm : ∀ x y : X, K x y = K y x) (hK : Matrix.PosSemidef K) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : FunLike H X ℝ),
      IsClassicalRKHS H K := by
  have hK' : Matrix.PosSemidef K :=
    TauCeti.posSemidef_iff_finite_sum.{0, u, 0}.mpr
      ⟨fun a b ↦ by simpa using hsymm a b, (TauCeti.posSemidef_iff_finite_sum.mp hK).2⟩
  let : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK'⟩
  let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  refine isClassicalRKHS_of_rkhs_kernel_eq H fun x y ↦ ?_
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp

/-- Quadratic-form version of the Moore--Aronszajn existence theorem. -/
theorem thm1_mooreAronszajn_of_quadraticForm {X : Type u} (K : X → X → ℝ)
    (hsymm : ∀ x y : X, K x y = K y x)
    (hpos : ∀ (q : ℕ), 0 < q → ∀ (β : Fin q → ℝ) (x : Fin q → X),
      0 ≤ ∑ i, ∑ j, β i * β j * K (x i) (x j)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : FunLike H X ℝ),
      IsClassicalRKHS H K := by
  have hK : Matrix.PosSemidef K := by
    refine TauCeti.posSemidef_iff_finite_sum.{0, u, 0}.mpr
      ⟨fun a b ↦ by simpa using hsymm a b, fun {ι} _ v c ↦ ?_⟩
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos_card
    · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
      simp
    · let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      have hfin := hpos (Fintype.card ι) hpos_card (fun i ↦ c (e i)) (fun i ↦ v (e i))
      refine hfin.trans_eq ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [star_trivial]
      ring
  exact thm1_mooreAronszajn K hsymm hK

/-- **Converse of Moore--Aronszajn**: if `H` is a real Hilbert space of functions on `X` (with
pointwise vector-space operations) such that point evaluation at every `x : X` is bounded, then
`H` admits a reproducing kernel `K : X → X → ℝ`. -/
theorem thm1_converse_of_bounded_eval {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FunLike H X ℝ] [IsAddApply H] [IsSMulApply ℝ H]
    (hbound : ∀ x : X, ∃ κ > 0, ∀ f : H, |f x| ≤ κ * ‖f‖) :
    ∃ K : X → X → ℝ, IsClassicalRKHS H K := by
  choose κ _ hκ using hbound
  let ev : X → (H →L[ℝ] ℝ) := fun x ↦
    LinearMap.mkContinuous
      { toFun := fun f ↦ f x
        map_add' := fun f g ↦ add_apply f g x
        map_smul' := fun c f ↦ smul_apply f c x }
      (κ x)
      (fun f ↦ by simpa [Real.norm_eq_abs] using hκ x f)
  let k : X → H := fun x ↦ (InnerProductSpace.toDual ℝ H).symm (ev x)
  have hk_inner (f : H) (x : X) : ⟪f, k x⟫_ℝ = f x := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl
  let K : X → X → ℝ := fun x y ↦ k x y
  refine ⟨K, ⟨fun x ↦ ⟨k x, fun _ ↦ rfl⟩, ?_, fun f x k_x hk ↦ ?_⟩⟩
  · refine Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_)
    refine DFunLike.ext f 0 fun x ↦ ?_
    have hmem : k x ∈ Submodule.span ℝ {g : H | ∃ x' : X, ∀ y : X, g y = K x' y} :=
      Submodule.subset_span ⟨x, fun _ ↦ rfl⟩
    have hfx : f x = 0 := by
      rw [← hk_inner f x, real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (subset_closure hmem) hf
    have h0x : (0 : H) x = 0 := by
      rw [← hk_inner (0 : H) x, inner_zero_left]
    exact hfx.trans h0x.symm
  · have hkx : k_x = k x := DFunLike.ext k_x (k x) hk
    rw [hkx, hk_inner]

/-! ### 4. Feature Space Realizations and Infinite-Dimensionality (Theorem 4 & Footnote 4) -/

/-- **Feature Space Realization**: for any symmetric positive-semidefinite kernel
`K : X → X → ℝ`, there exist a real Hilbert space `F` and a feature map `Φ : X → F` such that
`⟪Φ x, Φ y⟫_ℝ = K x y` for all `x, y : X`. -/
theorem thm4_featureSpace_realization {X : Type u} (K : X → X → ℝ)
    (hsymm : ∀ x y : X, K x y = K y x) (hK : Matrix.PosSemidef K) :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : CompleteSpace F) (Φ : X → F),
      ∀ x y : X, ⟪Φ x, Φ y⟫_ℝ = K x y := by
  obtain ⟨H, _, _, _, _, hH⟩ := thm1_mooreAronszajn K hsymm hK
  exact ⟨H, inferInstance, inferInstance, inferInstance, classicalKerFun hH,
    inner_classicalKerFun hH⟩

/-- Feature-space realization from `Matrix.PosSemidef K` alone via the canonical Kolmogorov
decomposition. -/
theorem thm4_featureSpace_realization_of_posSemidef {X : Type u} (K : X → X → ℝ)
    (hK : Matrix.PosSemidef K) :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : CompleteSpace F) (Φ : X → F),
      ∀ x y : X, ⟪Φ x, Φ y⟫_ℝ = K x y :=
  ⟨hK.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
    hK.kolmogorovFeature, hK.inner_kolmogorovFeature⟩

/-- **Continuous Feature Space Realization**: on a topological space (in particular a manifold)
`X`, if `K : X → X → ℝ` is symmetric, positive semidefinite, and jointly continuous, then there
exist a real Hilbert space `F` and a continuous feature map `Φ : X → F` realizing `K`. -/
theorem thm4_featureSpace_realization_continuous {X : Type u} [TopologicalSpace X]
    (K : X → X → ℝ) (hsymm : ∀ x y : X, K x y = K y x) (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : CompleteSpace F) (Φ : X → F),
      Continuous Φ ∧ ∀ x y : X, ⟪Φ x, Φ y⟫_ℝ = K x y := by
  refine ⟨hK.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
    hK.kolmogorovFeature, hK.continuous_kolmogorovFeature hKc, fun x y ↦ ?_⟩
  rw [real_inner_comm, hK.inner_kolmogorovFeature y x, hsymm y x]

/-- **Feature Space Realization on a Subset**: for a subset `C` of `X` and a symmetric
positive-semidefinite kernel `K` on `C`, there exist a real Hilbert space `F` and a feature map
`Φ : C → F` realizing `K`. -/
theorem thm4_featureSpace_realization_on_subset {X : Type u}
    {C : Set X} (K : X → X → ℝ)
    (hsymm : ∀ x ∈ C, ∀ y ∈ C, K x y = K y x)
    (hK : Matrix.PosSemidef (fun x y : C ↦ K x.1 y.1)) :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : CompleteSpace F) (Φ : C → F),
      ∀ x y : C, ⟪Φ x, Φ y⟫_ℝ = K x.1 y.1 :=
  thm4_featureSpace_realization (fun x y : C ↦ K x.1 y.1)
    (fun x y ↦ hsymm x.1 x.2 y.1 y.2) hK

/-- **Continuous Feature Space Realization on a Compact Domain**: when `K` is also jointly
continuous on `C ×ˢ C`, the feature map `Φ : C → F` is continuous with compact image. -/
theorem thm4_continuous_featureSpace_realization_on_compact {X : Type u} [TopologicalSpace X]
    {C : Set X} (hC : IsCompact C) (K : X → X → ℝ)
    (hsymm : ∀ x ∈ C, ∀ y ∈ C, K x y = K y x)
    (hK : Matrix.PosSemidef (fun x y : C ↦ K x.1 y.1))
    (hKc : ContinuousOn (Function.uncurry K) (C ×ˢ C)) :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : CompleteSpace F) (Φ : C → F),
      Continuous Φ ∧ IsCompact (Set.range Φ) ∧ ∀ x y : C, ⟪Φ x, Φ y⟫_ℝ = K x.1 y.1 := by
  have hcont_sub : Continuous (Function.uncurry fun x y : C ↦ K x.1 y.1) := by
    have heq : (Function.uncurry fun x y : C ↦ K x.1 y.1) =
        (Function.uncurry K) ∘ (fun p : C × C ↦ (p.1.1, p.2.1)) := rfl
    rw [heq]
    refine hKc.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val) ?_
    rintro ⟨x, y⟩
    exact ⟨x.2, y.2⟩
  obtain ⟨F, _, _, _, Φ, hΦ_cont, hΦ_inner⟩ :=
    thm4_featureSpace_realization_continuous (fun x y : C ↦ K x.1 y.1)
      (fun x y ↦ hsymm x.1 x.2 y.1 y.2) hK hcont_sub
  exact ⟨F, inferInstance, inferInstance, inferInstance, Φ, hΦ_cont,
    Set.image_univ ▸ (isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp hC)).image hΦ_cont,
    hΦ_inner⟩

/-- Feature vectors corresponding to pairwise distinct points under a strictly positive-definite
kernel are linearly independent. -/
theorem linearIndependent_of_inner_eq_isStrictlyPosDef {X F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : X → X → ℝ}
    (hK : Matrix.IsStrictlyPosDef K) {Φ : X → F}
    (hΦ : ∀ x y : X, ⟪Φ x, Φ y⟫_ℝ = K x y) {n : ℕ} {x : Fin n → X}
    (hx : Function.Injective x) :
    LinearIndependent ℝ (Φ ∘ x) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  by_contra hci
  have hc_ne : c ≠ 0 := fun h ↦ hci (congrFun h i)
  have hpos := (Matrix.isStrictlyPosDef_iff_sum_pos.mp hK).2 n x hx c hc_ne
  have hsum_zero : (∑ j : Fin n, c j • Φ (x j)) = 0 := by
    simpa only [Function.comp_apply] using hc
  have hzero : (∑ j, ∑ k, star (c j) * K (x j) (x k) * c k) = 0 := by
    calc
      (∑ j, ∑ k, star (c j) * K (x j) (x k) * c k)
          = ∑ j, ∑ k, ⟪c j • Φ (x j), c k • Φ (x k)⟫_ℝ := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, star_trivial,
              hΦ (x j) (x k)]
            ring
      _ = ⟪∑ j : Fin n, c j • Φ (x j), ∑ k : Fin n, c k • Φ (x k)⟫_ℝ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_sum]
      _ = 0 := by simp [hsum_zero]
  exact lt_irrefl (0 : ℝ) (hzero ▸ hpos)

/-- **Infinite-Dimensional Feature Space**: if `X` is infinite and `K : X → X → ℝ` is strictly
positive definite, then any Hilbert-space feature space `F` realizing `K` is
infinite-dimensional. -/
theorem not_finiteDimensional_featureSpace_of_isStrictlyPosDef {X F : Type*}
    [Infinite X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : X → X → ℝ} (hK : Matrix.IsStrictlyPosDef K) {Φ : X → F}
    (hΦ : ∀ x y : X, ⟪Φ x, Φ y⟫_ℝ = K x y) :
    ¬ FiniteDimensional ℝ F := by
  intro hfin
  let n : ℕ := Module.finrank ℝ F + 1
  let x : Fin n → X := fun i ↦ Infinite.natEmbedding X i.1
  have hx : Function.Injective x := (Infinite.natEmbedding X).injective.comp Fin.val_injective
  have hli : LinearIndependent ℝ (Φ ∘ x) :=
    linearIndependent_of_inner_eq_isStrictlyPosDef hK hΦ hx
  have hle : Fintype.card (Fin n) ≤ Module.finrank ℝ F := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  exact Nat.not_succ_le_self (Module.finrank ℝ F) hle

/-! ### 5. Concrete Non-Degenerate Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitnesses

scoped instance instIsAddApplyOfRKHS {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] : IsAddApply H where
  add_apply f g x := by simp

scoped instance instIsSMulApplyOfRKHS {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] : IsSMulApply ℝ H where
  smul_apply f r x := by simp

/-- The linear inner-product kernel on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def euclideanTwoInnerKernel
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪x, y⟫_ℝ

@[simp]
theorem euclideanTwoInnerKernel_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    euclideanTwoInnerKernel x y = ⟪x, y⟫_ℝ :=
  rfl

theorem euclideanTwoInnerKernel_symm (x y : EuclideanSpace ℝ (Fin 2)) :
    euclideanTwoInnerKernel x y = euclideanTwoInnerKernel y x := by
  rw [euclideanTwoInnerKernel_apply, euclideanTwoInnerKernel_apply, real_inner_comm]

theorem posSemidef_euclideanTwoInnerKernel :
    Matrix.PosSemidef euclideanTwoInnerKernel :=
  TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl

instance instFactPosSemidefEuclideanTwoInner :
    Fact (TauCeti.positiveDefiniteKernelOperator euclideanTwoInnerKernel).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator posSemidef_euclideanTwoInnerKernel⟩

/-- The canonical RKHS of functions on `EuclideanSpace ℝ (Fin 2)` associated to the linear
inner-product kernel. -/
@[nolint defsWithUnderscore] noncomputable abbrev EuclideanTwoInnerRKHS :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator euclideanTwoInnerKernel)

/-- `EuclideanTwoInnerRKHS` is a classical RKHS with reproducing kernel
`euclideanTwoInnerKernel`. -/
theorem isClassicalRKHS_euclideanTwoInnerRKHS :
    IsClassicalRKHS EuclideanTwoInnerRKHS euclideanTwoInnerKernel := by
  refine isClassicalRKHS_of_rkhs_kernel_eq EuclideanTwoInnerRKHS fun x y ↦ ?_
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp

/-- Combined concrete instantiation of `IsClassicalRKHS`, reproducing-kernel properties,
Moore--Aronszajn existence, the Riesz converse, and feature-space realization on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem euclideanTwoInner_witness :
    IsClassicalRKHS EuclideanTwoInnerRKHS euclideanTwoInnerKernel ∧
    (∀ (q : ℕ), 0 < q → ∀ (β : Fin q → ℝ) (x : Fin q → EuclideanSpace ℝ (Fin 2)),
      0 ≤ ∑ i, ∑ j, β i * β j * euclideanTwoInnerKernel (x i) (x j)) ∧
    (∃ K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsClassicalRKHS EuclideanTwoInnerRKHS K) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 2), ⟪id x, id y⟫_ℝ = euclideanTwoInnerKernel x y) := by
  have hH := isClassicalRKHS_euclideanTwoInnerRKHS
  refine ⟨hH, reproducingKernel_sum_nonneg hH, ?_, fun _ _ ↦ rfl⟩
  refine thm1_converse_of_bounded_eval fun x ↦ ⟨‖x‖ + 1, by positivity, fun f ↦ ?_⟩
  have hnorm : ‖classicalKerFun hH x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      inner_classicalKerFun hH x x, euclideanTwoInnerKernel_apply, real_inner_self_eq_norm_sq]
  calc
    |f x| ≤ ‖classicalKerFun hH x‖ * ‖f‖ := hH.abs_eval_le f x
    _ = ‖x‖ * ‖f‖ := by rw [hnorm]
    _ ≤ (‖x‖ + 1) * ‖f‖ := by gcongr; linarith

/-- The Gaussian radial basis kernel on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def euclideanTwoGaussianKernel
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / 2)

@[simp]
theorem euclideanTwoGaussianKernel_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    euclideanTwoGaussianKernel x y = Real.exp (-‖x - y‖ ^ 2 / 2) :=
  rfl

private theorem isOpenPosMeasure_gaussianReal_zero_one :
    (ProbabilityTheory.gaussianReal 0 1).IsOpenPosMeasure := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact (MeasureTheory.withDensity_absolutelyContinuous'
    (ProbabilityTheory.measurable_gaussianPDF 0 1).aemeasurable
    (Filter.Eventually.of_forall fun x ↦
      (ProbabilityTheory.gaussianPDF_pos 0 one_ne_zero x).ne')).isOpenPosMeasure

private theorem isOpenPosMeasure_stdGaussian_euclideanTwo :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).IsOpenPosMeasure := by
  have : (ProbabilityTheory.gaussianReal 0 1).IsOpenPosMeasure :=
    isOpenPosMeasure_gaussianReal_zero_one
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
  exact (by fun_prop :
    Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))).isOpenPosMeasure_map
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm.surjective

/-- The Gaussian radial basis kernel on `EuclideanSpace ℝ (Fin 2)` is strictly positive
definite. -/
theorem isStrictlyPosDef_euclideanTwoGaussianKernel :
    Matrix.IsStrictlyPosDef euclideanTwoGaussianKernel := by
  have : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).IsOpenPosMeasure :=
    isOpenPosMeasure_stdGaussian_euclideanTwo
  have hchar := TauCeti.isStrictlyPositiveDefiniteSub_charFun
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))
  rw [TauCeti.isStrictlyPositiveDefiniteSub_iff] at hchar
  have heq : (fun x y : EuclideanSpace ℝ (Fin 2) ↦
      MeasureTheory.charFun (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) (x - y)) =
      fun x y : EuclideanSpace ℝ (Fin 2) ↦ (euclideanTwoGaussianKernel x y : ℂ) := by
    ext x y
    rw [ProbabilityTheory.charFun_stdGaussian, euclideanTwoGaussianKernel_apply,
      Complex.ofReal_exp]
    simp [neg_div]
  rw [heq] at hchar
  exact (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ) (M := euclideanTwoGaussianKernel)).mp hchar

instance instFactPosSemidefEuclideanTwoGaussian :
    Fact (TauCeti.positiveDefiniteKernelOperator euclideanTwoGaussianKernel).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
    isStrictlyPosDef_euclideanTwoGaussianKernel.posSemidef⟩

/-- The canonical RKHS of functions on `EuclideanSpace ℝ (Fin 2)` associated to the Gaussian
kernel. -/
@[nolint defsWithUnderscore] noncomputable abbrev EuclideanTwoGaussianRKHS :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator euclideanTwoGaussianKernel)

/-- `EuclideanTwoGaussianRKHS` is a classical RKHS with reproducing kernel
`euclideanTwoGaussianKernel`. -/
theorem isClassicalRKHS_euclideanTwoGaussianRKHS :
    IsClassicalRKHS EuclideanTwoGaussianRKHS euclideanTwoGaussianKernel := by
  refine isClassicalRKHS_of_rkhs_kernel_eq EuclideanTwoGaussianRKHS fun x y ↦ ?_
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp

/-- Any feature space realizing the Gaussian kernel on `EuclideanSpace ℝ (Fin 2)` is
infinite-dimensional. -/
theorem not_finiteDimensional_euclideanTwoGaussian_featureSpace {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Φ : EuclideanSpace ℝ (Fin 2) → F}
    (hΦ : ∀ x y : EuclideanSpace ℝ (Fin 2), ⟪Φ x, Φ y⟫_ℝ = euclideanTwoGaussianKernel x y) :
    ¬ FiniteDimensional ℝ F :=
  not_finiteDimensional_featureSpace_of_isStrictlyPosDef
    isStrictlyPosDef_euclideanTwoGaussianKernel hΦ

end ConcreteWitnesses

end Papers.arxiv_2311_12624
