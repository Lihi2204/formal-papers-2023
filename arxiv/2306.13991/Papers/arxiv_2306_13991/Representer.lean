module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongrong Lin, Yingjia Yao, Yulan Liu,
   "Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss",
   arXiv:2306.13991 (v1), https://arxiv.org/abs/2306.13991. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace
import PaperLib.Analysis.PositiveDefinite.Aronszajn
import PaperLib.Analysis.PositiveDefinite.GaussianKernel

/-!
# Representer Theorem and Matrix Reformulations for $\ell_0$-Norm Hinge Loss KSVM

Formalization of Sections 1 and 2 of Rongrong Lin, Yingjia Yao, and Yulan Liu,
"Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss"
(`arXiv:2306.13991v1`, `L01KSVM_IEEE.tex`).

## Main declarations

* `Papers.arxiv_2306_13991.l01HingeLoss` and
  `Papers.arxiv_2306_13991.vecL01HingeLoss`: the scalar and vector $\ell_0$-norm hinge losses
  $\ell_{0/1}(t) = \|t_+\|_0$ and $L_{0/1}(\boldsymbol{u}) = \sum_{i=1}^m \ell_{0/1}(u_i)$,
  together with cardinality and lower semicontinuity properties.
* `Papers.arxiv_2306_13991.kernelMatrix` and
  `Papers.arxiv_2306_13991.featureGramMatrix`: kernel and feature-space Gram matrices,
  symmetry, and positive semidefiniteness.
* `Papers.arxiv_2306_13991.l0KsvmRisk`,
  `Papers.arxiv_2306_13991.l0KsvmMatrixObj`,
  `Papers.arxiv_2306_13991.L0KsvmSplitFeasible`, and
  `Papers.arxiv_2306_13991.l0KsvmSplitObj`: the Hilbert-space $\ell_0$-KSVM risk, its
  finite-dimensional kernel matrix objective, and its auxiliary-variable split reformulation.
* `Papers.arxiv_2306_13991.representer_theorem_l0Ksvm`: the Representer Theorem showing every
  global minimizer weight lies in the finite span of the sample feature vectors.
* `Papers.arxiv_2306_13991.isMin_l0KsvmRisk_iff_isMin_l0KsvmMatrixObj`,
  `Papers.arxiv_2306_13991.isMin_l0KsvmMatrixObj_iff_isMinOn_l0KsvmSplitObj`, and
  `Papers.arxiv_2306_13991.isLocalMin_l0KsvmMatrixObj_iff_isLocalMinOn_l0KsvmSplitObj`:
  global and local minimizer equivalences across the three formulations.
* `Papers.arxiv_2306_13991.posDef_kernelMatrix_of_isStrictlyPosDef`,
  `Papers.arxiv_2306_13991.exists_isMinOn_and_isCompact_l0KsvmMatrixObj`, and
  `Papers.arxiv_2306_13991.not_isCompact_l0KsvmMatrixObj_of_not_injective`: existence and
  compactness of the global solution set on $\mathbb{R}^m \times [-M, M]$ for strictly positive
  definite kernels `Matrix.IsStrictlyPosDef` on distinct sample points, together with the
  non-compactness counterexample for repeated sample points.

## Source correspondence

* `L01KSVM_IEEE.tex`:
  - Section 1 (Eq. (1.3)): `l01HingeLoss`, `l0KsvmRisk`.
  - Section 2 (Theorem 2.1): `representer_theorem_l0Ksvm`.
  - Section 2 (Eqs. (2.2)–(2.4)): `vecL01HingeLoss`,
    `kernelMatrix`, `featureGramMatrix`, `l0KsvmMatrixObj`, `L0KsvmSplitFeasible`,
    `l0KsvmSplitObj`, `isMin_l0KsvmRisk_iff_isMin_l0KsvmMatrixObj`,
    `isMin_l0KsvmMatrixObj_iff_isMinOn_l0KsvmSplitObj`,
    `isLocalMin_l0KsvmMatrixObj_iff_isLocalMinOn_l0KsvmSplitObj`.
  - Section 2 (Theorem 2.2): `posDef_kernelMatrix_of_isStrictlyPosDef`,
    `exists_isMinOn_and_isCompact_l0KsvmMatrixObj`,
    `not_isCompact_l0KsvmMatrixObj_of_not_injective`.

## Formalization Notes

* In `arXiv:2306.13991v1`, Section 2 (lines 733–762, Theorem 2.2) defines a strictly positive
  definite kernel without explicitly requiring the evaluation points $\boldsymbol{z}_1, \dots,
  \boldsymbol{z}_n$ to be distinct, and invokes $\lambda_{\min}(\boldsymbol{K}) > 0$ for the
  sample Gram matrix $\boldsymbol{K}$. When sample points coincide (`¬ Function.Injective x`),
  $\boldsymbol{K}$ is singular even for the Gaussian kernel `RKHS.expSqDistKernel 1`, and the
  solution set on $\mathbb{R}^m \times [-M, M]$ can contain an affine line and fail to be
  compact (`not_isCompact_l0KsvmMatrixObj_of_not_injective`). Accordingly,
  `exists_isMinOn_and_isCompact_l0KsvmMatrixObj` states the standard distinct-sample-points
  hypothesis `Function.Injective x` explicitly.
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Matrix Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2306_13991

/-! ### Scalar and vector $\ell_0$-norm hinge losses -/

section HingeLoss

/-- Scalar $\ell_0$-norm hinge loss $\ell_{0/1}(t) = \|t_+\|_0$, equal to `1` if `0 < t`
and `0` if `t ≤ 0`. -/
@[expose] def l01HingeLoss (t : ℝ) : ℝ :=
  if 0 < t then 1 else 0

/-- Definitional unfolding of `l01HingeLoss`. -/
theorem l01HingeLoss_def (t : ℝ) :
    l01HingeLoss t = if 0 < t then 1 else 0 :=
  rfl

/-- Evaluation of `l01HingeLoss` at a positive real number. -/
@[simp]
theorem l01HingeLoss_of_pos {t : ℝ} (ht : 0 < t) :
    l01HingeLoss t = 1 := by
  simp [l01HingeLoss, ht]

/-- Evaluation of `l01HingeLoss` at a nonpositive real number. -/
@[simp]
theorem l01HingeLoss_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    l01HingeLoss t = 0 := by
  simp [l01HingeLoss, ht]

/-- Evaluation of `l01HingeLoss` at `0`. -/
theorem l01HingeLoss_zero : l01HingeLoss 0 = 0 :=
  l01HingeLoss_of_nonpos le_rfl

/-- Evaluation of `l01HingeLoss` at `1`. -/
theorem l01HingeLoss_one : l01HingeLoss 1 = 1 :=
  l01HingeLoss_of_pos zero_lt_one

/-- Nonnegativity of `l01HingeLoss`. -/
@[simp]
theorem l01HingeLoss_nonneg (t : ℝ) : 0 ≤ l01HingeLoss t := by
  rw [l01HingeLoss_def]
  split_ifs <;> norm_num

/-- Upper bound `l01HingeLoss t ≤ 1`. -/
theorem l01HingeLoss_le_one (t : ℝ) : l01HingeLoss t ≤ 1 := by
  rw [l01HingeLoss_def]
  split_ifs <;> norm_num

/-- Characterization of when `l01HingeLoss t = 1`. -/
@[simp]
theorem l01HingeLoss_eq_one_iff {t : ℝ} : l01HingeLoss t = 1 ↔ 0 < t := by
  rw [l01HingeLoss_def]
  split_ifs with ht
  · simp [ht]
  · have ht' : t ≤ 0 := not_lt.mp ht
    simp [ht']

/-- Characterization of when `l01HingeLoss t = 0`. -/
@[simp]
theorem l01HingeLoss_eq_zero_iff {t : ℝ} : l01HingeLoss t = 0 ↔ t ≤ 0 := by
  rw [l01HingeLoss_def]
  split_ifs with ht
  · simp [ht]
  · have ht' : t ≤ 0 := not_lt.mp ht
    simp [ht']

/-- The scalar $\ell_0$-norm hinge loss `l01HingeLoss` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_l01HingeLoss : LowerSemicontinuous l01HingeLoss := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  by_cases hy0 : y < 0
  · have hpre : l01HingeLoss ⁻¹' Set.Ioi y = Set.univ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact hy0.trans_le (l01HingeLoss_nonneg t)
    rw [hpre]
    exact isOpen_univ
  · push Not at hy0
    by_cases hy1 : y < 1
    · have hpre : l01HingeLoss ⁻¹' Set.Ioi y = Set.Ioi 0 := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Ioi]
        by_cases ht : 0 < t
        · simp [ht, hy1]
        · have ht' : t ≤ 0 := not_lt.mp ht
          simp [ht', hy0.not_gt]
      rw [hpre]
      exact isOpen_Ioi
    · push Not at hy1
      have hpre : l01HingeLoss ⁻¹' Set.Ioi y = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (l01HingeLoss_le_one t).trans hy1
      rw [hpre]
      exact isOpen_empty

/-- Vector $\ell_0$-norm hinge loss $L_{0/1}(\boldsymbol{u}) = \sum_{i=1}^m \ell_{0/1}(u_i)$
on `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def vecL01HingeLoss {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i, l01HingeLoss (u i)

/-- Definitional unfolding of `vecL01HingeLoss`. -/
theorem vecL01HingeLoss_def {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    vecL01HingeLoss u = ∑ i, l01HingeLoss (u i) :=
  rfl

/-- Evaluation of `vecL01HingeLoss` at the zero vector. -/
@[simp]
theorem vecL01HingeLoss_zero {m : ℕ} :
    vecL01HingeLoss (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [vecL01HingeLoss]

/-- Nonnegativity of `vecL01HingeLoss`. -/
@[simp]
theorem vecL01HingeLoss_nonneg {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ vecL01HingeLoss u :=
  Finset.sum_nonneg fun _ _ ↦ l01HingeLoss_nonneg _

/-- Upper bound `vecL01HingeLoss u ≤ m` by the ambient dimension. -/
theorem vecL01HingeLoss_le_card {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    vecL01HingeLoss u ≤ m := by
  calc vecL01HingeLoss u
      = ∑ i : Fin m, l01HingeLoss (u i) := rfl
    _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ l01HingeLoss_le_one (u i)
    _ = m := by simp

/-- Combinatorial support count identity: `vecL01HingeLoss u` equals the number of strictly
positive coordinates of `u`. -/
theorem vecL01HingeLoss_eq_card_pos {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    vecL01HingeLoss u = ((Finset.univ.filter fun i : Fin m ↦ 0 < u i).card : ℝ) := by
  simp [vecL01HingeLoss, l01HingeLoss]

/-- The vector $\ell_0$-norm hinge loss `vecL01HingeLoss` is lower semicontinuous on
`EuclideanSpace ℝ (Fin m)`. -/
theorem lowerSemicontinuous_vecL01HingeLoss {m : ℕ} :
    LowerSemicontinuous (vecL01HingeLoss (m := m)) := by
  have heq : (vecL01HingeLoss (m := m)) = fun u ↦ ∑ i ∈ Finset.univ, l01HingeLoss (u i) := rfl
  rw [heq]
  refine lowerSemicontinuous_sum fun i _ ↦ ?_
  exact lowerSemicontinuous_l01HingeLoss.comp (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)

end HingeLoss

/-! ### Kernel matrices and feature-space Gram matrices -/

section KernelMatrices

/-- Kernel matrix `K(x_i, x_j)` evaluated on a sample tuple `x : Fin m → X`. -/
@[expose] def kernelMatrix {X : Type*} (K : X → X → ℝ) {m : ℕ} (x : Fin m → X) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ K (x i) (x j)

/-- Definitional unfolding of `kernelMatrix`. -/
theorem kernelMatrix_def {X : Type*} (K : X → X → ℝ) {m : ℕ} (x : Fin m → X) :
    kernelMatrix K x = Matrix.of fun i j ↦ K (x i) (x j) :=
  rfl

/-- Entrywise evaluation of `kernelMatrix`. -/
@[simp, grind =]
theorem kernelMatrix_apply {X : Type*} (K : X → X → ℝ) {m : ℕ} (x : Fin m → X) (i j : Fin m) :
    kernelMatrix K x i j = K (x i) (x j) :=
  rfl

/-- Symmetry of `kernelMatrix K x` for a symmetric kernel `K`. -/
theorem isSymm_kernelMatrix {X : Type*} {K : X → X → ℝ} (hK : ∀ z z', K z z' = K z' z)
    {m : ℕ} (x : Fin m → X) : (kernelMatrix K x).IsSymm := by
  ext i j
  simp [hK]

/-- Feature-space Gram matrix `⟪φ (x i), φ (x j)⟫_ℝ` associated with a feature map `φ : X → F`
and sample tuple `x : Fin m → X`. -/
@[expose] def featureGramMatrix {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}
    (φ : X → F) (x : Fin m → X) : Matrix (Fin m) (Fin m) ℝ :=
  kernelMatrix (fun z z' ↦ ⟪φ z, φ z'⟫_ℝ) x

/-- Definitional unfolding of `featureGramMatrix`. -/
theorem featureGramMatrix_def {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} (φ : X → F) (x : Fin m → X) :
    featureGramMatrix φ x = kernelMatrix (fun z z' ↦ ⟪φ z, φ z'⟫_ℝ) x :=
  rfl

/-- Entrywise evaluation of `featureGramMatrix`. -/
@[simp, grind =]
theorem featureGramMatrix_apply {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} (φ : X → F) (x : Fin m → X) (i j : Fin m) :
    featureGramMatrix φ x i j = ⟪φ (x i), φ (x j)⟫_ℝ :=
  rfl

/-- Symmetry of the feature Gram matrix `featureGramMatrix φ x`. -/
theorem isSymm_featureGramMatrix {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} (φ : X → F) (x : Fin m → X) :
    (featureGramMatrix φ x).IsSymm := by
  ext i j
  simp [real_inner_comm]

/-- Positive semidefiniteness of the feature Gram matrix `featureGramMatrix φ x`. -/
theorem posSemidef_featureGramMatrix {X F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {m : ℕ} (φ : X → F) (x : Fin m → X) :
    (featureGramMatrix φ x).PosSemidef :=
  TauCeti.posSemidef_of_inner_eq (Φ₀ := fun i ↦ φ (x i)) fun _ _ ↦ rfl

end KernelMatrices

/-! ### $\ell_0$-KSVM risk, matrix formulation, and split formulation -/

section Objectives

/-- Regularized empirical risk $\mathcal{R}(\boldsymbol{w}, b)$ for the kernel support vector
machine with $\ell_0$-norm hinge loss in a real Hilbert feature space `F`. -/
@[expose] def l0KsvmRisk {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}
    (φ : X → F) (x : Fin m → X) (y : Fin m → ℝ) (C : ℝ) (w : F) (b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i, l01HingeLoss (1 - y i * (⟪w, φ (x i)⟫_ℝ + b))

/-- Definitional unfolding of `l0KsvmRisk`. -/
theorem l0KsvmRisk_def {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}
    (φ : X → F) (x : Fin m → X) (y : Fin m → ℝ) (C : ℝ) (w : F) (b : ℝ) :
    l0KsvmRisk φ x y C w b =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i, l01HingeLoss (1 - y i * (⟪w, φ (x i)⟫_ℝ + b)) :=
  rfl

/-- Evaluation formula for `l0KsvmRisk`. -/
@[simp, grind =]
theorem l0KsvmRisk_apply {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}
    (φ : X → F) (x : Fin m → X) (y : Fin m → ℝ) (C : ℝ) (w : F) (b : ℝ) :
    l0KsvmRisk φ x y C w b =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i, l01HingeLoss (1 - y i * (⟪w, φ (x i)⟫_ℝ + b)) :=
  rfl

/-- Matrix-form objective function for the $\ell_0$-norm hinge loss kernel SVM in terms of the
kernel matrix `K`, coefficient vector `c`, and bias `b`. -/
@[expose] def l0KsvmMatrixObj {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (C : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ (K *ᵥ c.ofLp)) +
    C * vecL01HingeLoss (WithLp.toLp 2 fun i ↦ 1 - y i * (K *ᵥ c.ofLp) i - b * y i)

/-- Definitional unfolding of `l0KsvmMatrixObj`. -/
theorem l0KsvmMatrixObj_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (C : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    l0KsvmMatrixObj K y C c b =
      (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ (K *ᵥ c.ofLp)) +
        C * vecL01HingeLoss (WithLp.toLp 2 fun i ↦ 1 - y i * (K *ᵥ c.ofLp) i - b * y i) :=
  rfl

/-- Coordinate evaluation formula for `l0KsvmMatrixObj`. -/
@[simp, grind =]
theorem l0KsvmMatrixObj_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (C : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    l0KsvmMatrixObj K y C c b =
      (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ (K *ᵥ c.ofLp)) +
        C * ∑ i, l01HingeLoss (1 - y i * (K *ᵥ c.ofLp) i - b * y i) := by
  simp [l0KsvmMatrixObj, vecL01HingeLoss]

/-- Equality constraint $\boldsymbol{u} + \mathrm{diag}(\boldsymbol{y})\boldsymbol{K}\boldsymbol{c}
+ b\boldsymbol{y} = \mathbf{1}$ for the auxiliary-variable split reformulation of $\ell_0$-KSVM. -/
@[expose] def L0KsvmSplitFeasible {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (b : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ i, u i + y i * (K *ᵥ c.ofLp) i + b * y i = 1

/-- Definitional unfolding of `L0KsvmSplitFeasible`. -/
theorem L0KsvmSplitFeasible_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (b : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    L0KsvmSplitFeasible K y c b u ↔ ∀ i, u i + y i * (K *ᵥ c.ofLp) i + b * y i = 1 :=
  Iff.rfl

/-- Simp characterization of `L0KsvmSplitFeasible`. -/
@[simp, grind =]
theorem L0KsvmSplitFeasible_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {c : EuclideanSpace ℝ (Fin m)} {b : ℝ} {u : EuclideanSpace ℝ (Fin m)} :
    L0KsvmSplitFeasible K y c b u ↔ ∀ i, u i + y i * (K *ᵥ c.ofLp) i + b * y i = 1 :=
  Iff.rfl

/-- Objective function $\frac{1}{2}\boldsymbol{c}^\top\boldsymbol{K}\boldsymbol{c}
+ C L_{0/1}(\boldsymbol{u})$ for the auxiliary-variable split reformulation of $\ell_0$-KSVM. -/
@[expose] def l0KsvmSplitObj {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (C : ℝ)
    (c u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ (K *ᵥ c.ofLp)) + C * vecL01HingeLoss u

/-- Definitional unfolding of `l0KsvmSplitObj`. -/
theorem l0KsvmSplitObj_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (C : ℝ)
    (c u : EuclideanSpace ℝ (Fin m)) :
    l0KsvmSplitObj K C c u = (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ (K *ᵥ c.ofLp)) + C * vecL01HingeLoss u :=
  rfl

/-- Evaluation formula for `l0KsvmSplitObj`. -/
@[simp, grind =]
theorem l0KsvmSplitObj_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (C : ℝ)
    (c u : EuclideanSpace ℝ (Fin m)) :
    l0KsvmSplitObj K C c u = (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ (K *ᵥ c.ofLp)) + C * vecL01HingeLoss u :=
  rfl

end Objectives

/-! ### Representer theorem and reformulation equivalences -/

section RepresenterAndEquivalences

/-- Orthogonal decomposition identity for `l0KsvmRisk` onto the finite sample feature span. -/
private theorem l0KsvmRisk_starProjection_eq
    {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} (φ : X → F) (x : Fin m → X) (y : Fin m → ℝ) (C : ℝ) (w : F) (b : ℝ) :
    let V : Submodule ℝ F := Submodule.span ℝ (Set.range fun i : Fin m ↦ φ (x i))
    let _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    let wPar : F := V.starProjection w
    l0KsvmRisk φ x y C w b = l0KsvmRisk φ x y C wPar b + (1 / 2 : ℝ) * ‖w - wPar‖ ^ 2 := by
  intro V _ _ wPar
  set wPerp : F := w - wPar
  have hw_eq : w = wPar + wPerp := (add_sub_cancel wPar w).symm
  have hwPar_mem : wPar ∈ V := V.starProjection_apply_mem w
  have hinner_wPar : ⟪wPar, wPerp⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact V.starProjection_inner_eq_zero w wPar hwPar_mem
  have hnorm_sq : ‖w‖ ^ 2 = ‖wPar‖ ^ 2 + ‖wPerp‖ ^ 2 := by
    rw [hw_eq, norm_add_sq_real, hinner_wPar]
    ring
  have hinner_sample (i : Fin m) : ⟪w, φ (x i)⟫_ℝ = ⟪wPar, φ (x i)⟫_ℝ := by
    have hmem : φ (x i) ∈ V := Submodule.subset_span ⟨i, rfl⟩
    have horth : ⟪wPerp, φ (x i)⟫_ℝ = 0 := V.starProjection_inner_eq_zero w (φ (x i)) hmem
    rw [hw_eq, inner_add_left, horth, add_zero]
  simp only [l0KsvmRisk_apply, hnorm_sq, hinner_sample]
  ring

/-- Projecting the feature weight onto the finite sample feature span never increases
`l0KsvmRisk`. -/
private theorem l0KsvmRisk_starProjection_le
    {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} (φ : X → F) (x : Fin m → X) (y : Fin m → ℝ) (C : ℝ) (w : F) (b : ℝ) :
    let V : Submodule ℝ F := Submodule.span ℝ (Set.range fun i : Fin m ↦ φ (x i))
    let _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    l0KsvmRisk φ x y C (V.starProjection w) b ≤ l0KsvmRisk φ x y C w b := by
  intro V _ _
  rw [l0KsvmRisk_starProjection_eq φ x y C w b]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖w - V.starProjection w‖ ^ 2 := by positivity
  linarith

/-- **Representer Theorem for $\ell_0$-KSVM**: for any real inner-product feature space `F`
and global minimizer `(wStar, bStar)` of `l0KsvmRisk φ x y C`, the optimal weight vector `wStar`
lies in the linear span of the sample feature vectors `φ (x i)`. -/
theorem representer_theorem_l0Ksvm
    {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} (φ : X → F) (x : Fin m → X) (y : Fin m → ℝ) (C : ℝ)
    {wStar : F} {bStar : ℝ}
    (hmin : IsMinOn (fun p : F × ℝ ↦ l0KsvmRisk φ x y C p.1 p.2) Set.univ (wStar, bStar)) :
    ∃ c : EuclideanSpace ℝ (Fin m), wStar = ∑ i, c i • φ (x i) := by
  let V : Submodule ℝ F := Submodule.span ℝ (Set.range fun i : Fin m ↦ φ (x i))
  let _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let wPar : F := V.starProjection wStar
  have hdecom := l0KsvmRisk_starProjection_eq φ x y C wStar bStar
  have hle : l0KsvmRisk φ x y C wStar bStar ≤ l0KsvmRisk φ x y C wPar bStar :=
    hmin (Set.mem_univ (wPar, bStar))
  have hnorm_le : ‖wStar - wPar‖ ^ 2 ≤ 0 := by linarith
  have hnorm_zero : ‖wStar - wPar‖ = 0 := by nlinarith [norm_nonneg (wStar - wPar)]
  have hw_eq : wStar = wPar := sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  have hw_mem : wStar ∈ V := hw_eq ▸ V.starProjection_apply_mem wStar
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw_mem with ⟨c₀, hc₀⟩
  refine ⟨WithLp.toLp 2 c₀, ?_⟩
  simpa using hc₀.symm

/-- Exact evaluation identity linking the Hilbert-space risk `l0KsvmRisk` at a finite kernel
expansion `∑ i, c i • φ (x i)` with the matrix objective `l0KsvmMatrixObj`. -/
theorem l0KsvmRisk_sum_eq_l0KsvmMatrixObj
    {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} (φ : X → F) (x : Fin m → X) (y : Fin m → ℝ) (C : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    l0KsvmRisk φ x y C (∑ i, c i • φ (x i)) b =
      l0KsvmMatrixObj (featureGramMatrix φ x) y C c b := by
  set w : F := ∑ i, c i • φ (x i)
  have hnorm : ‖w‖ ^ 2 = c.ofLp ⬝ᵥ (featureGramMatrix φ x *ᵥ c.ofLp) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      conj_trivial, dotProduct, Matrix.mulVec, featureGramMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (φ (x j)) (φ (x i))]
    ring
  have hinner (i : Fin m) : ⟪w, φ (x i)⟫_ℝ = (featureGramMatrix φ x *ᵥ c.ofLp) i := by
    simp only [w, sum_inner, inner_smul_left, conj_trivial,
      Matrix.mulVec, dotProduct, featureGramMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm, mul_comm]
  rw [l0KsvmRisk_apply, l0KsvmMatrixObj_apply, hnorm]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hinner i]
  ring_nf

/-- Global minimizer equivalence between the feature-space $\ell_0$-KSVM risk `l0KsvmRisk` and
the finite-dimensional matrix objective `l0KsvmMatrixObj`. -/
theorem isMin_l0KsvmRisk_iff_isMin_l0KsvmMatrixObj
    {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} (φ : X → F) (x : Fin m → X) (y : Fin m → ℝ) (C : ℝ)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ) :
    IsMinOn (fun p : F × ℝ ↦ l0KsvmRisk φ x y C p.1 p.2) Set.univ
        (∑ i, cStar i • φ (x i), bStar) ↔
      IsMinOn (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦
          l0KsvmMatrixObj (featureGramMatrix φ x) y C q.1 q.2)
        Set.univ (cStar, bStar) := by
  constructor
  · intro hmin q _
    change l0KsvmMatrixObj (featureGramMatrix φ x) y C cStar bStar ≤
      l0KsvmMatrixObj (featureGramMatrix φ x) y C q.1 q.2
    rw [← l0KsvmRisk_sum_eq_l0KsvmMatrixObj, ← l0KsvmRisk_sum_eq_l0KsvmMatrixObj]
    exact hmin (Set.mem_univ (∑ i, q.1 i • φ (x i), q.2))
  · intro hmin p _
    change l0KsvmRisk φ x y C (∑ i, cStar i • φ (x i)) bStar ≤ l0KsvmRisk φ x y C p.1 p.2
    let V : Submodule ℝ F := Submodule.span ℝ (Set.range fun i : Fin m ↦ φ (x i))
    let _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp (V.starProjection_apply_mem p.1) with
      ⟨c₀, hc₀⟩
    let c : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 c₀
    have hc_eq : ∑ i, c i • φ (x i) = V.starProjection p.1 := by simpa [c] using hc₀
    calc l0KsvmRisk φ x y C (∑ i, cStar i • φ (x i)) bStar
        = l0KsvmMatrixObj (featureGramMatrix φ x) y C cStar bStar :=
          l0KsvmRisk_sum_eq_l0KsvmMatrixObj φ x y C cStar bStar
      _ ≤ l0KsvmMatrixObj (featureGramMatrix φ x) y C c p.2 :=
          hmin (Set.mem_univ (c, p.2))
      _ = l0KsvmRisk φ x y C (V.starProjection p.1) p.2 := by
          rw [← hc_eq, l0KsvmRisk_sum_eq_l0KsvmMatrixObj]
      _ ≤ l0KsvmRisk φ x y C p.1 p.2 :=
          l0KsvmRisk_starProjection_le φ x y C p.1 p.2

/-- Existential global minimizer equivalence between `l0KsvmRisk` and `l0KsvmMatrixObj`. -/
theorem isMin_l0KsvmRisk_iff_exists_isMin_l0KsvmMatrixObj
    {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} (φ : X → F) (x : Fin m → X) (y : Fin m → ℝ) (C : ℝ)
    (wStar : F) (bStar : ℝ) :
    IsMinOn (fun p : F × ℝ ↦ l0KsvmRisk φ x y C p.1 p.2) Set.univ (wStar, bStar) ↔
      ∃ cStar : EuclideanSpace ℝ (Fin m),
        wStar = ∑ i, cStar i • φ (x i) ∧
          IsMinOn (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦
              l0KsvmMatrixObj (featureGramMatrix φ x) y C q.1 q.2)
            Set.univ (cStar, bStar) := by
  constructor
  · intro hmin
    obtain ⟨cStar, hcStar⟩ := representer_theorem_l0Ksvm φ x y C hmin
    refine ⟨cStar, hcStar, ?_⟩
    rw [← isMin_l0KsvmRisk_iff_isMin_l0KsvmMatrixObj φ x y C cStar bStar, ← hcStar]
    exact hmin
  · rintro ⟨cStar, rfl, hmin⟩
    exact (isMin_l0KsvmRisk_iff_isMin_l0KsvmMatrixObj φ x y C cStar bStar).mpr hmin

private theorem continuous_mulVec_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Continuous fun c : EuclideanSpace ℝ (Fin m) ↦ (K *ᵥ c.ofLp) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j)

/-- Canonical embedding of `(c, b)` into the feasible manifold of the split formulation. -/
private def splitEmbed {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) :=
  (p.1, p.2, WithLp.toLp 2 fun i ↦ 1 - y i * (K *ᵥ p.1.ofLp) i - p.2 * y i)

private theorem splitEmbed_feasible {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    L0KsvmSplitFeasible K y (splitEmbed K y p).1 (splitEmbed K y p).2.1
      (splitEmbed K y p).2.2 := by
  intro i
  simp only [splitEmbed, PiLp.toLp_apply]
  ring

private theorem splitEmbed_eq_of_feasible {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {c : EuclideanSpace ℝ (Fin m)} {b : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hfeas : L0KsvmSplitFeasible K y c b u) :
    splitEmbed K y (c, b) = (c, b, u) := by
  ext i
  · rfl
  · rfl
  · simp only [splitEmbed, PiLp.toLp_apply]
    linarith [hfeas i]

private theorem l0KsvmSplitObj_splitEmbed {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C : ℝ) (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    l0KsvmSplitObj K C (splitEmbed K y p).1 (splitEmbed K y p).2.2 =
      l0KsvmMatrixObj K y C p.1 p.2 :=
  rfl

private theorem continuous_splitEmbed {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    Continuous (splitEmbed K y) := by
  refine continuous_fst.prodMk (continuous_snd.prodMk ?_)
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  exact (continuous_const.sub
    (continuous_const.mul ((continuous_mulVec_apply K i).comp continuous_fst))).sub
    (continuous_snd.mul continuous_const)

/-- Global minimizer equivalence between the matrix objective `l0KsvmMatrixObj` and the
equality-constrained split objective `l0KsvmSplitObj`. -/
theorem isMin_l0KsvmMatrixObj_iff_isMinOn_l0KsvmSplitObj
    {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (C : ℝ)
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ} {uStar : EuclideanSpace ℝ (Fin m)}
    (hfeas : L0KsvmSplitFeasible K y cStar bStar uStar) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ l0KsvmMatrixObj K y C p.1 p.2)
        Set.univ (cStar, bStar) ↔
      IsMinOn (fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
          l0KsvmSplitObj K C q.1 q.2.2)
        {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2} (cStar, bStar, uStar) := by
  have hstar : (cStar, bStar, uStar) = splitEmbed K y (cStar, bStar) :=
    (splitEmbed_eq_of_feasible hfeas).symm
  constructor
  · rintro hmin ⟨c, b, u⟩ hq
    change l0KsvmSplitObj K C (cStar, bStar, uStar).1 (cStar, bStar, uStar).2.2 ≤
      l0KsvmSplitObj K C (c, b, u).1 (c, b, u).2.2
    have hq_eq : (c, b, u) = splitEmbed K y (c, b) :=
      (splitEmbed_eq_of_feasible hq).symm
    rw [hstar, l0KsvmSplitObj_splitEmbed, hq_eq, l0KsvmSplitObj_splitEmbed]
    exact hmin (Set.mem_univ (c, b))
  · intro hmin p _
    change l0KsvmMatrixObj K y C cStar bStar ≤ l0KsvmMatrixObj K y C p.1 p.2
    rw [← l0KsvmSplitObj_splitEmbed K y C (cStar, bStar), ← hstar,
      ← l0KsvmSplitObj_splitEmbed K y C p]
    exact hmin (splitEmbed_feasible K y p)

/-- Local minimizer equivalence between the matrix objective `l0KsvmMatrixObj` and the
equality-constrained split objective `l0KsvmSplitObj`. -/
theorem isLocalMin_l0KsvmMatrixObj_iff_isLocalMinOn_l0KsvmSplitObj
    {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (C : ℝ)
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ} {uStar : EuclideanSpace ℝ (Fin m)}
    (hfeas : L0KsvmSplitFeasible K y cStar bStar uStar) :
    IsLocalMin (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ l0KsvmMatrixObj K y C p.1 p.2)
        (cStar, bStar) ↔
      IsLocalMinOn (fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
          l0KsvmSplitObj K C q.1 q.2.2)
        {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2} (cStar, bStar, uStar) := by
  let Ω : Set (EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m)) :=
    {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2}
  have hstar : (cStar, bStar, uStar) = splitEmbed K y (cStar, bStar) :=
    (splitEmbed_eq_of_feasible hfeas).symm
  constructor
  · intro hloc
    let π : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin m) × ℝ := fun q ↦ (q.1, q.2.1)
    have hπ : Continuous π := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have htend : Tendsto π (𝓝[Ω] (cStar, bStar, uStar)) (𝓝 (cStar, bStar)) :=
      hπ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine (htend.eventually hloc).mp ?_
    filter_upwards [self_mem_nhdsWithin] with ⟨c, b, u⟩ hq hle
    change l0KsvmSplitObj K C (cStar, bStar, uStar).1 (cStar, bStar, uStar).2.2 ≤
      l0KsvmSplitObj K C (c, b, u).1 (c, b, u).2.2
    have hq_eq : (c, b, u) = splitEmbed K y (c, b) :=
      (splitEmbed_eq_of_feasible hq).symm
    rw [hstar, l0KsvmSplitObj_splitEmbed, hq_eq, l0KsvmSplitObj_splitEmbed]
    exact hle
  · intro hloc
    have htend : Tendsto (splitEmbed K y) (𝓝 (cStar, bStar)) (𝓝[Ω] (cStar, bStar, uStar)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · rw [hstar]
        exact (continuous_splitEmbed K y).continuousAt.tendsto
      · exact Eventually.of_forall (splitEmbed_feasible K y)
    refine (htend.eventually hloc).mp ?_
    exact Eventually.of_forall fun p hle ↦ by
      change l0KsvmMatrixObj K y C cStar bStar ≤ l0KsvmMatrixObj K y C p.1 p.2
      rw [← l0KsvmSplitObj_splitEmbed K y C (cStar, bStar), ← hstar,
        ← l0KsvmSplitObj_splitEmbed K y C p]
      exact hle

/-- Existential global minimizer equivalence between `l0KsvmMatrixObj` and `l0KsvmSplitObj`. -/
theorem isMin_l0KsvmMatrixObj_iff_exists_isMinOn_l0KsvmSplitObj
    {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (C : ℝ)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ l0KsvmMatrixObj K y C p.1 p.2)
        Set.univ (cStar, bStar) ↔
      ∃ uStar : EuclideanSpace ℝ (Fin m),
        L0KsvmSplitFeasible K y cStar bStar uStar ∧
          IsMinOn (fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
              l0KsvmSplitObj K C q.1 q.2.2)
            {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2} (cStar, bStar, uStar) := by
  constructor
  · intro hmin
    refine ⟨(splitEmbed K y (cStar, bStar)).2.2, splitEmbed_feasible K y (cStar, bStar), ?_⟩
    exact (isMin_l0KsvmMatrixObj_iff_isMinOn_l0KsvmSplitObj K y C
      (splitEmbed_feasible K y (cStar, bStar))).mp hmin
  · rintro ⟨uStar, hfeas, hmin⟩
    exact (isMin_l0KsvmMatrixObj_iff_isMinOn_l0KsvmSplitObj K y C hfeas).mpr hmin

/-- Existential local minimizer equivalence between `l0KsvmMatrixObj` and `l0KsvmSplitObj`. -/
theorem isLocalMin_l0KsvmMatrixObj_iff_exists_isLocalMinOn_l0KsvmSplitObj
    {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (C : ℝ)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ) :
    IsLocalMin (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ l0KsvmMatrixObj K y C p.1 p.2)
        (cStar, bStar) ↔
      ∃ uStar : EuclideanSpace ℝ (Fin m),
        L0KsvmSplitFeasible K y cStar bStar uStar ∧
          IsLocalMinOn (fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
              l0KsvmSplitObj K C q.1 q.2.2)
            {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2} (cStar, bStar, uStar) := by
  constructor
  · intro hloc
    refine ⟨(splitEmbed K y (cStar, bStar)).2.2, splitEmbed_feasible K y (cStar, bStar), ?_⟩
    exact (isLocalMin_l0KsvmMatrixObj_iff_isLocalMinOn_l0KsvmSplitObj K y C
      (splitEmbed_feasible K y (cStar, bStar))).mp hloc
  · rintro ⟨uStar, hfeas, hloc⟩
    exact (isLocalMin_l0KsvmMatrixObj_iff_isLocalMinOn_l0KsvmSplitObj K y C hfeas).mpr hloc

end RepresenterAndEquivalences

/-! ### Strictly positive definite kernels and existence of solutions -/

section ExistenceAndCompactness

/-- Strict positive definiteness of `kernelMatrix K x` for any injective sample tuple `x` and
strictly positive definite kernel `hK : Matrix.IsStrictlyPosDef K`. -/
theorem posDef_kernelMatrix_of_isStrictlyPosDef {X : Type*} {K : X → X → ℝ}
    (hK : Matrix.IsStrictlyPosDef K) {m : ℕ} {x : Fin m → X} (hx : Function.Injective x) :
    (kernelMatrix K x).PosDef :=
  hK.posDef_submatrix hx

/-- Positive semidefiniteness of `kernelMatrix K x` for an arbitrary sample tuple `x` (possibly
with repeated points) under `hK : Matrix.IsStrictlyPosDef K`. -/
theorem posSemidef_kernelMatrix_of_isStrictlyPosDef {X : Type*} {K : X → X → ℝ}
    (hK : Matrix.IsStrictlyPosDef K) {m : ℕ} (x : Fin m → X) :
    (kernelMatrix K x).PosSemidef :=
  hK.posSemidef.submatrix x

/-- Quadratic coercivity on `EuclideanSpace ℝ (Fin m)` for a strictly positive definite matrix
when `0 < m`. -/
private theorem exists_pos_mul_norm_sq_le_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hm : 0 < m) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ c : EuclideanSpace ℝ (Fin m), lam * ‖c‖ ^ 2 ≤ c.ofLp ⬝ᵥ (A *ᵥ c.ofLp) := by
  let U : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
  have hU_comp : IsCompact U := isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1
  let i₀ : Fin m := ⟨0, hm⟩
  let e₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ i : Fin m, ‖(e₀ : Fin m → ℝ) i‖ ^ 2 = if i = i₀ then (1 : ℝ) else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp [e₀]
        · simp [e₀, hi]
      simp_rw [hterm]
      simp
    nlinarith [norm_nonneg e₀]
  have he₀_mem : e₀ ∈ U := by simpa [U, Metric.mem_sphere] using he₀_norm
  let q : EuclideanSpace ℝ (Fin m) → ℝ := fun v ↦ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)
  have hq_cont : Continuous q := by
    simp only [q, dotProduct]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).mul (continuous_mulVec_apply A i)
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hU_comp.exists_isMinOn ⟨e₀, he₀_mem⟩ hq_cont.continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [U, Metric.mem_sphere] using hv₀_mem
  have hv₀_ne : v₀.ofLp ≠ 0 := by
    intro h0
    have hv₀_zero : v₀ = 0 := (WithLp.ofLp_injective 2) h0
    rw [hv₀_zero, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
  have hlam_pos : 0 < q v₀ := hA.dotProduct_mulVec_pos hv₀_ne
  refine ⟨q v₀, hlam_pos, fun c ↦ ?_⟩
  by_cases hc : c = 0
  · simp [hc, q]
  · have hr_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let u : EuclideanSpace ℝ (Fin m) := ‖c‖⁻¹ • c
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    have hu_mem : u ∈ U := by simpa [U, Metric.mem_sphere] using hu_norm
    have hle : q v₀ ≤ q u := hv₀_min hu_mem
    have hqu : q u = (‖c‖ ^ 2)⁻¹ * q c := by
      simp only [q, u, dotProduct, Matrix.mulVec, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hqu] at hle
    have hsq_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos hr_pos
    have hmul := mul_le_mul_of_nonneg_left hle hsq_pos.le
    have hcancel : ‖c‖ ^ 2 * ((‖c‖ ^ 2)⁻¹ * q c) = q c := by
      rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]
    rw [hcancel, mul_comm] at hmul
    exact hmul

/-- Lower semicontinuity of the matrix objective `fun q ↦ l0KsvmMatrixObj K y C q.1 q.2`
when `0 ≤ C`. -/
private theorem lowerSemicontinuous_l0KsvmMatrixObj {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    LowerSemicontinuous (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ l0KsvmMatrixObj K y C q.1 q.2) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ l0KsvmMatrixObj K y C q.1 q.2) =
      fun q ↦ (1 / 2 : ℝ) * (q.1.ofLp ⬝ᵥ (K *ᵥ q.1.ofLp)) +
        C * ∑ i ∈ Finset.univ, l01HingeLoss (1 - y i * (K *ᵥ q.1.ofLp) i - q.2 * y i) := by
    ext q
    simp [l0KsvmMatrixObj_apply]
  rw [heq]
  have hquad : Continuous fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦
      (1 / 2 : ℝ) * (q.1.ofLp ⬝ᵥ (K *ᵥ q.1.ofLp)) := by
    simp only [dotProduct]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp continuous_fst).mul
      ((continuous_mulVec_apply K i).comp continuous_fst)
  have hsum : LowerSemicontinuous fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦
      ∑ i ∈ Finset.univ, l01HingeLoss (1 - y i * (K *ᵥ q.1.ofLp) i - q.2 * y i) := by
    refine lowerSemicontinuous_sum fun i _ ↦ ?_
    refine lowerSemicontinuous_l01HingeLoss.comp ?_
    exact (continuous_const.sub
      (continuous_const.mul ((continuous_mulVec_apply K i).comp continuous_fst))).sub
      (continuous_snd.mul continuous_const)
  have hhinge : LowerSemicontinuous fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦
      C * ∑ i ∈ Finset.univ, l01HingeLoss (1 - y i * (K *ᵥ q.1.ofLp) i - q.2 * y i) :=
    (continuous_const.mul continuous_id).comp_lowerSemicontinuous hsum
      (monotone_mul_left_of_nonneg hC)
  exact hquad.lowerSemicontinuous.add hhinge

/-- **Existence and compactness of optimal solutions for $\ell_0$-KSVM**: if `K` is a strictly
positive definite kernel (`Matrix.IsStrictlyPosDef K`), `x : Fin m → X` has distinct sample
points, `0 < C`, and `0 < M`, then the set of global minimizers of
`l0KsvmMatrixObj (kernelMatrix K x) y C` over `Set.univ ×ˢ Set.Icc (-M) M` is nonempty and
compact. -/
theorem exists_isMinOn_and_isCompact_l0KsvmMatrixObj
    {X : Type*} {K : X → X → ℝ} (hK : Matrix.IsStrictlyPosDef K)
    {m : ℕ} {x : Fin m → X} (hx : Function.Injective x)
    (y : Fin m → ℝ) {C M : ℝ} (hC : 0 < C) (hM : 0 < M) :
    ({p : EuclideanSpace ℝ (Fin m) × ℝ |
      p ∈ Set.univ ×ˢ Set.Icc (-M) M ∧
        IsMinOn (fun q ↦ l0KsvmMatrixObj (kernelMatrix K x) y C q.1 q.2)
          (Set.univ ×ˢ Set.Icc (-M) M) p}).Nonempty ∧
    IsCompact {p : EuclideanSpace ℝ (Fin m) × ℝ |
      p ∈ Set.univ ×ˢ Set.Icc (-M) M ∧
        IsMinOn (fun q ↦ l0KsvmMatrixObj (kernelMatrix K x) y C q.1 q.2)
          (Set.univ ×ˢ Set.Icc (-M) M) p} := by
  let Kmat : Matrix (Fin m) (Fin m) ℝ := kernelMatrix K x
  have hKpos : Kmat.PosDef := posDef_kernelMatrix_of_isStrictlyPosDef hK hx
  let Ω : Set (EuclideanSpace ℝ (Fin m) × ℝ) := Set.univ ×ˢ Set.Icc (-M) M
  let Ψ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ := fun q ↦ l0KsvmMatrixObj Kmat y C q.1 q.2
  let Sol : Set (EuclideanSpace ℝ (Fin m) × ℝ) := {p | p ∈ Ω ∧ IsMinOn Ψ Ω p}
  have hΩ_closed : IsClosed Ω := isClosed_univ.prod isClosed_Icc
  have hΨ_lsc : LowerSemicontinuous Ψ := lowerSemicontinuous_l0KsvmMatrixObj Kmat y hC.le
  have h0_mem : ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) ∈ Ω :=
    ⟨Set.mem_univ 0, ⟨by linarith, hM.le⟩⟩
  have hΨ0_le : Ψ (0, 0) ≤ C * m := by
    simp only [Ψ, l0KsvmMatrixObj_apply, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero,
      mul_zero, zero_add]
    have hsum_le : (∑ i : Fin m, l01HingeLoss (1 - y i * (0 : Fin m → ℝ) i - 0 * y i)) ≤
        (m : ℝ) := by
      calc (∑ i : Fin m, l01HingeLoss (1 - y i * (0 : Fin m → ℝ) i - 0 * y i))
          ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ l01HingeLoss_le_one _
        _ = m := by simp
    exact mul_le_mul_of_nonneg_left hsum_le hC.le
  let S : Set (EuclideanSpace ℝ (Fin m) × ℝ) := Ω ∩ (Ψ ⁻¹' Set.Iic (C * m))
  have hS_nonempty : S.Nonempty := ⟨(0, 0), ⟨h0_mem, hΨ0_le⟩⟩
  have hS_closed : IsClosed S := hΩ_closed.inter (hΨ_lsc.isClosed_preimage (C * m))
  have hS_bdd : ∃ R : ℝ, S ⊆ Metric.closedBall 0 R := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨M, fun p hp ↦ ?_⟩
      rcases hp with ⟨⟨_, hb⟩, _⟩
      have hp1 : p.1 = 0 := Subsingleton.elim p.1 0
      have hnorm1 : ‖p.1‖ ≤ M := by simpa [hp1] using hM.le
      have hnorm2 : ‖p.2‖ ≤ M := by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨hb.1, hb.2⟩
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le hnorm1 hnorm2
    · obtain ⟨lam, hlam, hcoerc⟩ := exists_pos_mul_norm_sq_le_of_posDef hKpos hm
      refine ⟨max M (Real.sqrt ((2 * (C * m)) / lam)), fun p hp ↦ ?_⟩
      rcases hp with ⟨⟨_, hb⟩, hΨp⟩
      have hnorm2 : ‖p.2‖ ≤ M := by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨hb.1, hb.2⟩
      have hhinge_nonneg : 0 ≤ C * ∑ i : Fin m,
          l01HingeLoss (1 - y i * (Kmat *ᵥ p.1.ofLp) i - p.2 * y i) :=
        mul_nonneg hC.le (Finset.sum_nonneg fun _ _ ↦ l01HingeLoss_nonneg _)
      have hquad_le : p.1.ofLp ⬝ᵥ (Kmat *ᵥ p.1.ofLp) ≤ 2 * (C * m) := by
        have h1 : (1 / 2 : ℝ) * (p.1.ofLp ⬝ᵥ (Kmat *ᵥ p.1.ofLp)) ≤ Ψ p := by
          dsimp only [Ψ]
          rw [l0KsvmMatrixObj_apply]
          linarith
        have h2 : Ψ p ≤ C * m := hΨp
        linarith
      have hsq_le : ‖p.1‖ ^ 2 ≤ (2 * (C * m)) / lam :=
        (le_div_iff₀ hlam).mpr (by linarith [hcoerc p.1])
      have hnorm1 : ‖p.1‖ ≤ Real.sqrt ((2 * (C * m)) / lam) :=
        Real.le_sqrt_of_sq_le hsq_le
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (hnorm1.trans (le_max_right _ _)) (hnorm2.trans (le_max_left _ _))
  obtain ⟨R, hS_sub⟩ := hS_bdd
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m) × ℝ) R).of_isClosed_subset hS_closed hS_sub
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ :=
    (hΨ_lsc.lowerSemicontinuousOn S).exists_isMinOn hS_nonempty hS_compact
  have hpStar_min_Ω : IsMinOn Ψ Ω pStar := by
    intro p hpΩ
    by_cases hpS : p ∈ S
    · exact hpStar_min hpS
    · have hlt : C * m < Ψ p := by
        by_contra hle
        push Not at hle
        exact hpS ⟨hpΩ, hle⟩
      exact hpStar_mem.2.trans hlt.le
  have hpStar_Sol : pStar ∈ Sol := ⟨hpStar_mem.1, hpStar_min_Ω⟩
  have hSol_sub : Sol ⊆ S := by
    intro p hp
    exact ⟨hp.1, (hp.2 h0_mem).trans hΨ0_le⟩
  have hSol_eq : Sol = Ω ∩ (Ψ ⁻¹' Set.Iic (Ψ pStar)) := by
    ext p
    simp only [Sol, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    refine ⟨fun ⟨hpΩ, hpmin⟩ ↦ ⟨hpΩ, hpmin hpStar_mem.1⟩, fun ⟨hpΩ, hle⟩ ↦ ⟨hpΩ, fun q hqΩ ↦ ?_⟩⟩
    exact hle.trans (hpStar_min_Ω hqΩ)
  have hSol_closed : IsClosed Sol := by
    rw [hSol_eq]
    exact hΩ_closed.inter (hΨ_lsc.isClosed_preimage (Ψ pStar))
  exact ⟨⟨pStar, hpStar_Sol⟩, hS_compact.of_isClosed_subset hSol_closed hSol_sub⟩

end ExistenceAndCompactness

/-! ### Benchmark sanity checks on finite-dimensional Euclidean spaces -/

section Witnesses

/-- Sanity check on `EuclideanSpace ℝ (Fin 2)`: the diagonal identity kernel
`(1 : Matrix (Fin 2) (Fin 2) ℝ)` is strictly positive definite, `vecL01HingeLoss` counts
positive coordinates on explicit sample vectors, and the solution set on `Set.univ ×ˢ [-1, 1]`
is nonempty and compact. -/
theorem exists_strictlyPosDefKernel_and_l01HingeLoss_witness :
    let K : Fin 2 → Fin 2 → ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Matrix.IsStrictlyPosDef K ∧
      vecL01HingeLoss (WithLp.toLp 2 (![(1 : ℝ), -2])) = 1 ∧
      ({p : EuclideanSpace ℝ (Fin 2) × ℝ |
        p ∈ Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 ∧
          IsMinOn (fun q ↦ l0KsvmMatrixObj (kernelMatrix K id) ![1, -1] 1 q.1 q.2)
            (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) p}).Nonempty := by
  intro K
  have hK : Matrix.IsStrictlyPosDef K := Matrix.isStrictlyPosDef_one
  refine ⟨hK, ?_, ?_⟩
  · rw [vecL01HingeLoss_def, Fin.sum_univ_two]
    norm_num [l01HingeLoss]
  · exact (exists_isMinOn_and_isCompact_l0KsvmMatrixObj hK Function.injective_id
      ![1, -1] zero_lt_one zero_lt_one).1

/-- Sanity check on `EuclideanSpace ℝ (Fin 3)` with a proper two-dimensional sample span:
verifies global minimizer attainment for `l0KsvmRisk` and invokes `representer_theorem_l0Ksvm`,
`isMin_l0KsvmRisk_iff_isMin_l0KsvmMatrixObj`, and
`isMin_l0KsvmMatrixObj_iff_isMinOn_l0KsvmSplitObj`. -/
theorem representer_and_equivalences_witness_finThree :
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ WithLp.toLp 2 (Pi.single i.castSucc (1 : ℝ))
    let y : Fin 2 → ℝ := ![1, -1]
    IsMinOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ l0KsvmRisk φ id y (1 / 4) p.1 p.2)
        Set.univ (0, 1) ∧
      (∃ c : EuclideanSpace ℝ (Fin 2), (0 : EuclideanSpace ℝ (Fin 3)) = ∑ i, c i • φ i) ∧
      IsMinOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          l0KsvmMatrixObj (featureGramMatrix φ id) y (1 / 4) q.1 q.2)
        Set.univ (0, 1) ∧
      IsMinOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
          l0KsvmSplitObj (featureGramMatrix φ id) (1 / 4) q.1 q.2.2)
        {q | L0KsvmSplitFeasible (featureGramMatrix φ id) y q.1 q.2.1 q.2.2}
        (0, 1, WithLp.toLp 2 ![0, 2]) := by
  intro φ y
  have hinner0 (w : EuclideanSpace ℝ (Fin 3)) : ⟪w, φ 0⟫_ℝ = w 0 := by
    simp [φ, PiLp.inner_apply]
  have hinner1 (w : EuclideanSpace ℝ (Fin 3)) : ⟪w, φ 1⟫_ℝ = w 1 := by
    simp [φ, PiLp.inner_apply]
  have hmin : IsMinOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      l0KsvmRisk φ id y (1 / 4) p.1 p.2) Set.univ (0, 1) := by
    rintro ⟨w, b⟩ _
    change l0KsvmRisk φ id y (1 / 4) 0 1 ≤ l0KsvmRisk φ id y (1 / 4) w b
    have h0_val : l0KsvmRisk φ id y (1 / 4) 0 1 = 1 / 4 := by
      rw [l0KsvmRisk_apply, Fin.sum_univ_two]
      simp [y, hinner0, hinner1]
    rw [h0_val, l0KsvmRisk_apply, Fin.sum_univ_two]
    dsimp only [y]
    simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, sub_neg_eq_add,
      hinner0, hinner1]
    have hnorm_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by positivity
    by_cases ht0 : 0 < 1 - (w 0 + b)
    · have h1 : (1 : ℝ) ≤ l01HingeLoss (1 - (w 0 + b)) + l01HingeLoss (1 + (w 1 + b)) := by
        rw [l01HingeLoss_of_pos ht0]
        linarith [l01HingeLoss_nonneg (1 + (w 1 + b))]
      linarith
    · by_cases ht1 : 0 < 1 + (w 1 + b)
      · have h1 : (1 : ℝ) ≤ l01HingeLoss (1 - (w 0 + b)) + l01HingeLoss (1 + (w 1 + b)) := by
          rw [l01HingeLoss_of_pos ht1]
          linarith [l01HingeLoss_nonneg (1 - (w 0 + b))]
        linarith
      · have hw0 : 1 - b ≤ w 0 := by linarith
        have hw1 : 1 + b ≤ -w 1 := by linarith
        have hnorm_sq : w 0 ^ 2 + w 1 ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg (w 2)]
        have hsq2 : (2 : ℝ) ≤ w 0 ^ 2 + w 1 ^ 2 := by
          by_cases hb1 : b ≤ 1 <;> by_cases hb2 : -1 ≤ b <;>
            nlinarith [sq_nonneg b, sq_nonneg (w 0), sq_nonneg (w 1)]
        have hloss_nonneg : 0 ≤ (1 / 4 : ℝ) *
            (l01HingeLoss (1 - (w 0 + b)) + l01HingeLoss (1 + (w 1 + b))) :=
          mul_nonneg (by norm_num) (add_nonneg (l01HingeLoss_nonneg _) (l01HingeLoss_nonneg _))
        linarith
  have hrep := representer_theorem_l0Ksvm φ id y (1 / 4) hmin
  have hmat : IsMinOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      l0KsvmMatrixObj (featureGramMatrix φ id) y (1 / 4) q.1 q.2) Set.univ (0, 1) := by
    rw [← isMin_l0KsvmRisk_iff_isMin_l0KsvmMatrixObj φ id y (1 / 4) 0 1]
    simpa using hmin
  have hfeas : L0KsvmSplitFeasible (featureGramMatrix φ id) y 0 1 (WithLp.toLp 2 ![0, 2]) := by
    intro i
    (fin_cases i <;> simp [y]); norm_num
  have hsplit := (isMin_l0KsvmMatrixObj_iff_isMinOn_l0KsvmSplitObj
    (featureGramMatrix φ id) y (1 / 4) hfeas).mp hmat
  exact ⟨hmin, hrep, hmat, hsplit⟩

/-- Counterexample showing that `Function.Injective x` is genuinely required in Theorem 2.2:
for the strictly positive definite Gaussian kernel `RKHS.expSqDistKernel 1` on
`EuclideanSpace ℝ (Fin 1)`, repeated sample points `x := fun _ : Fin 2 ↦ 0` produce a singular
Gram matrix and an unbounded (hence non-compact) global minimizer set on
`Set.univ ×ˢ Set.Icc (-1 : ℝ) 1`. -/
theorem not_isCompact_l0KsvmMatrixObj_of_not_injective :
    ∃ (K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (y : Fin 2 → ℝ) (C M : ℝ),
      Matrix.IsStrictlyPosDef K ∧ ¬ Function.Injective x ∧ 0 < C ∧ 0 < M ∧
      ({p : EuclideanSpace ℝ (Fin 2) × ℝ |
        p ∈ Set.univ ×ˢ Set.Icc (-M) M ∧
          IsMinOn (fun q ↦ l0KsvmMatrixObj (kernelMatrix K x) y C q.1 q.2)
            (Set.univ ×ˢ Set.Icc (-M) M) p}).Nonempty ∧
      ¬ IsCompact {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        p ∈ Set.univ ×ˢ Set.Icc (-M) M ∧
          IsMinOn (fun q ↦ l0KsvmMatrixObj (kernelMatrix K x) y C q.1 q.2)
            (Set.univ ×ˢ Set.Icc (-M) M) p} := by
  let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := RKHS.expSqDistKernel 1
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y : Fin 2 → ℝ := ![1, -1]
  let Sol : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    {p | p ∈ Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      IsMinOn (fun q ↦ l0KsvmMatrixObj (kernelMatrix K x) y 1 q.1 q.2)
        (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) p}
  have hK : Matrix.IsStrictlyPosDef K := RKHS.isStrictlyPosDef_expSqDistKernel zero_lt_one
  have hninj : ¬ Function.Injective x := fun h ↦ by
    have h01 : (0 : Fin 2) = 1 := h (rfl : x 0 = x 1)
    exact absurd h01 (by decide)
  have hKmat_entry : ∀ i j : Fin 2, kernelMatrix K x i j = 1 := fun i j ↦ by
    simp [kernelMatrix, K, x, RKHS.expSqDistKernel_self]
  have hmulVec : ∀ (c : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      (kernelMatrix K x *ᵥ c.ofLp) i = c 0 + c 1 := fun c i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hKmat_entry i 0, hKmat_entry i 1, one_mul, one_mul]
  have hquad : ∀ c : EuclideanSpace ℝ (Fin 2),
      c.ofLp ⬝ᵥ (kernelMatrix K x *ᵥ c.ofLp) = (c 0 + c 1) ^ 2 := fun c ↦ by
    simp only [dotProduct, Fin.sum_univ_two, hmulVec]
    ring
  have hobj_ge : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ,
      1 ≤ l0KsvmMatrixObj (kernelMatrix K x) y 1 q.1 q.2 := by
    intro q
    rw [l0KsvmMatrixObj_apply, hquad, Fin.sum_univ_two]
    simp only [hmulVec, y, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
      mul_one, mul_neg, sub_neg_eq_add]
    have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) * (q.1 0 + q.1 1) ^ 2 := by positivity
    have hloss_ge : 1 ≤ l01HingeLoss (1 - (q.1 0 + q.1 1) - q.2) +
        l01HingeLoss (1 + (q.1 0 + q.1 1) + q.2) := by
      by_cases hpos : 0 < 1 - (q.1 0 + q.1 1) - q.2
      · rw [l01HingeLoss_of_pos hpos]
        linarith [l01HingeLoss_nonneg (1 + (q.1 0 + q.1 1) + q.2)]
      · have hpos2 : 0 < 1 + (q.1 0 + q.1 1) + q.2 := by linarith
        rw [l01HingeLoss_of_pos hpos2]
        linarith [l01HingeLoss_nonneg (1 - (q.1 0 + q.1 1) - q.2)]
    linarith
  let p : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun t ↦ (WithLp.toLp 2 ![t, -t], 1)
  have hp_mem : ∀ t : ℝ, p t ∈ Sol := by
    intro t
    refine ⟨⟨Set.mem_univ _, by norm_num, le_rfl⟩, fun q _ ↦ ?_⟩
    have hpt_val : l0KsvmMatrixObj (kernelMatrix K x) y 1 (p t).1 (p t).2 = 1 := by
      rw [l0KsvmMatrixObj_apply, hquad, Fin.sum_univ_two]
      simp only [hmulVec, y, Matrix.cons_val_zero, Matrix.cons_val_one, p]
      rw [add_neg_cancel]
      norm_num [l01HingeLoss]
    exact le_trans hpt_val.le (hobj_ge q)
  refine ⟨K, x, y, 1, 1, hK, hninj, zero_lt_one, zero_lt_one, ⟨p 0, hp_mem 0⟩, fun hcomp ↦ ?_⟩
  obtain ⟨R, hsub⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ)
  let t : ℝ := max R 0 + 1
  have hmem_ball := hsub (hp_mem t)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem_ball
  have ht_le : t ≤ ‖p t‖ := by
    have h0 : t ≤ ‖(p t).1‖ := by
      have hcoord : |(p t).1 0| ≤ ‖(p t).1‖ := PiLp.norm_apply_le (p t).1 0
      have ht_pos : 0 ≤ t := by positivity
      have h0eq : (p t).1 0 = t := by simp [p]
      rwa [h0eq, abs_of_nonneg ht_pos] at hcoord
    exact h0.trans (le_max_left _ _)
  linarith [le_max_left R 0]

end Witnesses

end Papers.arxiv_2306_13991
