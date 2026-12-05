module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Vinas, Arash A. Amini, "Step and
   Smooth Decompositions as Topological Clustering", arXiv:2311.05756,
   https://arxiv.org/abs/2311.05756. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05756.Defs
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Analysis.PositiveDefinite.MercerSequence
public import PaperLib.Statistics.Clustering.GeneralizedVoronoi

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Kernel Metric and Alternating Minimization (AltMin) Algorithm

Formalizes the reproducing-kernel metric and alternating minimization (`AltMin`) estimation
procedure from *Step and Smooth Decompositions as Topological Clustering* (`arXiv:2311.05756`,
Section 3).

## Main declarations

* `kernelPseudoMetric`, `kernelPseudoMetric_dist_eq`, `rkhs_abs_sub_le_norm_mul_kernelDist`,
  `rkhs_mem_modulusClass`, `rkhs_mem_modulusClass_of_norm_le`, `kernelMetric`:
  induced RKHS feature-map pseudometric (and metric under feature injectivity), closed-form
  kernel distance formula, and Cauchy–Schwarz linear modulus membership.
* `altMinClusterObj`, `altMinSmoothObj`, `altMinJointObj`: cluster least-squares objective,
  KRR smooth-step objective (bridged to `RKHS.krrObjective`), and joint regularized objective
  (bridged to `recoveryObj`, `ProbabilityTheory.partitionWCSS`, and
  `ProbabilityTheory.indexedGenCVTEnergy`).
* `oneHotMatrix`, `normalizedGramMatrix`, `posDef_normalizedGramMatrix_add_smul`,
  `isUnit_normalizedGramMatrix_add_smul`, `eq_fhat_representer`, `eq_fhat_of_isMinOn`:
  one-hot label matrix, normalized Gram matrix `K_{ij} = \mathcal{K}(x_i, x_j) / n`,
  positive definiteness and invertibility of `K + \tau I_n`, and the KRR representer formula.
* `altMinSmoothStep`, `altMinLabelStep`, `altMinCentroidStep`, `altMinStep`,
  `altMinJointObj_descent`, `antitone_altMinJointObj_iterate`,
  `altMinJointObj_descent_of_isMinOn`:
  explicit KRR + Lloyd alternating minimization step and monotone objective descent.
* `exists_altMin_strictDescent_ofKernel_finTwo`:
  concrete non-vacuity witness on a 2-point `RKHS.OfKernel` verifying metric injectivity,
  `ModulusClass` membership, `PosDef` Gram resolvent, and strict two-stage descent.

## Source correspondence

* `arxiv.tex`:
  - `\label{ex:kernel_dist}` (`arxiv.tex:486-498`): `kernelPseudoMetric`,
    `kernelPseudoMetric_dist_eq`, `rkhs_abs_sub_le_norm_mul_kernelDist`, `rkhs_mem_modulusClass`,
    `rkhs_mem_modulusClass_of_norm_le`, `kernelMetric`.
  - `\label{opt:rep_opt}`, `\label{opt:km_opt}` (`arxiv.tex:500-505`): `altMinSmoothObj`,
    `altMinClusterObj`, `altMinJointObj`, `altMinSmoothStep`, `altMinLabelStep`,
    `altMinCentroidStep`, `altMinStep`, `altMinJointObj_descent`.
  - `\label{eq:fhat}` (`arxiv.tex:508-513`): `oneHotMatrix`, `normalizedGramMatrix`,
    `posDef_normalizedGramMatrix_add_smul`, `eq_fhat_representer`.

## Formalization Notes

* In `arxiv.tex:512`, the one-hot matrix dimension is written `\{0,1\}^{n \times L}`, matching
  `\{0,1\}^{n \times M}` (`Fin n → Fin M → ℝ`) in `\label{opt:km_opt}`.
-/

public section

namespace Papers.arxiv_2311_05756

open scoped BigOperators InnerProductSpace Matrix

section KernelMetric

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Every real scalar RKHS `RKHS ℝ H X ℝ` has a separable scalar-times-identity kernel with
scalar kernel `(x, y) ↦ RKHS.kernel H x y 1`. -/
theorem rkhs_isScalarIdKernel :
    RKHS.IsScalarIdKernel H (fun x y : X ↦ RKHS.kernel H x y 1) := by
  rw [RKHS.isScalarIdKernel_iff]
  intro x y
  refine ContinuousLinearMap.ext fun c ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  calc RKHS.kernel H x y c = RKHS.kernel H x y (c • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = c * RKHS.kernel H x y 1 := by rw [map_smul, smul_eq_mul]
    _ = RKHS.kernel H x y 1 * c := mul_comm _ _

private lemma opNorm_clm_real_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ →L[ℝ] E) : ‖T‖ = ‖T 1‖ := by
  refine le_antisymm ?_ (by simpa only [norm_one, mul_one] using T.le_opNorm (1 : ℝ))
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg (T 1)) fun r ↦ ?_
  have hr : T r = r • T 1 := by
    calc T r = T (r • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
      _ = r • T 1 := map_smul T r 1
  rw [hr, norm_smul, mul_comm]

/-- Kernel pseudometric $d_{\mathcal{K}}(x, x') = \|\mathcal{K}(x, \cdot) -
\mathcal{K}(x', \cdot)\|_{\mathbb{H}}$ induced on `X` by `x ↦ RKHS.kerFun H x 1`. -/
@[instance_reducible]
noncomputable def kernelPseudoMetric : PseudoMetricSpace X :=
  PseudoMetricSpace.induced (fun x : X ↦ RKHS.kerFun H x 1) inferInstance

/-- Norm expression for distances under `kernelPseudoMetric H`. -/
theorem kernelPseudoMetric_dist_eq_norm (x x' : X) :
    @dist X (kernelPseudoMetric H).toDist x x' =
      ‖RKHS.kerFun H x 1 - RKHS.kerFun H x' 1‖ := by
  change dist (RKHS.kerFun H x 1) (RKHS.kerFun H x' 1) = _
  exact dist_eq_norm _ _

/-- Closed-form kernel expression:
$d_{\mathcal{K}}(x, x') = \sqrt{\mathcal{K}(x, x) - 2\mathcal{K}(x, x') +
\mathcal{K}(x', x')}$. -/
theorem kernelPseudoMetric_dist_eq (x x' : X) :
    @dist X (kernelPseudoMetric H).toDist x x' =
      Real.sqrt (RKHS.kernel H x x 1 - 2 * RKHS.kernel H x x' 1 + RKHS.kernel H x' x' 1) := by
  rw [kernelPseudoMetric_dist_eq_norm]
  change ‖(RKHS.kerFun H x - RKHS.kerFun H x') 1‖ = _
  rw [← opNorm_clm_real_eq]
  exact (rkhs_isScalarIdKernel H).norm_kerFun_sub x x'

/-- Cauchy–Schwarz Lipschitz bound:
$|f(x) - f(x')| \le \|f\|_{\mathbb{H}} \, d_{\mathcal{K}}(x, x')$ for every `f : H`. -/
theorem rkhs_abs_sub_le_norm_mul_kernelDist (f : H) (x x' : X) :
    |f x - f x'| ≤ ‖f‖ * @dist X (kernelPseudoMetric H).toDist x x' := by
  rw [kernelPseudoMetric_dist_eq_norm]
  have hinner : f x - f x' = ⟪f, RKHS.kerFun H x 1 - RKHS.kerFun H x' 1⟫_ℝ := by
    rw [inner_sub_right, RKHS.inner_kerFun, RKHS.inner_kerFun, RCLike.inner_apply,
      conj_trivial, one_mul, RCLike.inner_apply, conj_trivial, one_mul]
  rw [hinner]
  exact abs_real_inner_le_norm f (RKHS.kerFun H x 1 - RKHS.kerFun H x' 1)

/-- Every `f : H` belongs to `ModulusClass X ℝ (fun t ↦ ‖f‖ * t)` under
`kernelPseudoMetric H`. -/
theorem rkhs_mem_modulusClass (f : H) :
    (f : X → ℝ) ∈ @ModulusClass X ℝ (kernelPseudoMetric H) _ (fun t ↦ ‖f‖ * t) := by
  rw [@mem_modulusClass_iff X ℝ (kernelPseudoMetric H) _]
  intro x x'
  simpa only [Real.norm_eq_abs] using rkhs_abs_sub_le_norm_mul_kernelDist H f x x'

/-- Any `f : H` with `‖f‖ ≤ R` belongs to `ModulusClass X ℝ (fun t ↦ R * t)` under
`kernelPseudoMetric H`. -/
theorem rkhs_mem_modulusClass_of_norm_le {R : ℝ} {f : H} (hf : ‖f‖ ≤ R) :
    (f : X → ℝ) ∈ @ModulusClass X ℝ (kernelPseudoMetric H) _ (fun t ↦ R * t) := by
  rw [@mem_modulusClass_iff X ℝ (kernelPseudoMetric H) _]
  intro x x'
  have h1 : ‖f x - f x'‖ ≤ ‖f‖ * @dist X (kernelPseudoMetric H).toDist x x' := by
    simpa only [Real.norm_eq_abs] using rkhs_abs_sub_le_norm_mul_kernelDist H f x x'
  exact h1.trans (mul_le_mul_of_nonneg_right hf (@dist_nonneg X (kernelPseudoMetric H) x x'))

/-- Kernel metric on `X` induced by `x ↦ RKHS.kerFun H x 1` when the feature map is injective. -/
@[instance_reducible]
noncomputable def kernelMetric
    (hinj : Function.Injective (fun x : X ↦ RKHS.kerFun H x 1)) : MetricSpace X :=
  MetricSpace.induced (fun x : X ↦ RKHS.kerFun H x 1) hinj inferInstance

/-- The underlying pseudometric space of `kernelMetric H hinj` agrees with
`kernelPseudoMetric H`. -/
theorem kernelMetric_toPseudoMetricSpace
    (hinj : Function.Injective (fun x : X ↦ RKHS.kerFun H x 1)) :
    (kernelMetric H hinj).toPseudoMetricSpace = kernelPseudoMetric H := by
  rfl

/-- Closed-form kernel distance under `kernelMetric H hinj`. -/
theorem kernelMetric_dist_eq
    (hinj : Function.Injective (fun x : X ↦ RKHS.kerFun H x 1)) (x x' : X) :
    @dist X (kernelMetric H hinj).toDist x x' =
      Real.sqrt (RKHS.kernel H x x 1 - 2 * RKHS.kernel H x x' 1 + RKHS.kernel H x' x' 1) :=
  kernelPseudoMetric_dist_eq H x x'

/-- Modulus-class membership with respect to `kernelMetric H hinj`. -/
theorem rkhs_mem_modulusClass_kernelMetric
    (hinj : Function.Injective (fun x : X ↦ RKHS.kerFun H x 1)) (f : H) :
    (f : X → ℝ) ∈
      @ModulusClass X ℝ (kernelMetric H hinj).toPseudoMetricSpace _ (fun t ↦ ‖f‖ * t) := by
  rw [kernelMetric_toPseudoMetricSpace H hinj]
  exact rkhs_mem_modulusClass H f

end KernelMetric

section AltMinObjectives

variable {X : Type*} {n M : ℕ}

/-- Clustering-step objective $\frac{1}{n} \sum_{i=1}^n (y_i - \mu_{z_i} - f(x_i))^2$ for
`\label{opt:km_opt}`. -/
noncomputable def altMinClusterObj (x : Fin n → X) (y : Fin n → ℝ) (f : X → ℝ)
    (μ : Fin M → ℝ) (z : Fin n → Fin M) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - μ (z i) - f (x i)) ^ 2

/-- Definitional unfolding of `altMinClusterObj`. -/
theorem altMinClusterObj_def (x : Fin n → X) (y : Fin n → ℝ) (f : X → ℝ) (μ : Fin M → ℝ) :
    altMinClusterObj x y f μ =
      fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - μ (z i) - f (x i)) ^ 2 := by
  rfl

/-- Evaluation formula for `altMinClusterObj`. -/
@[simp, grind =]
theorem altMinClusterObj_apply (x : Fin n → X) (y : Fin n → ℝ) (f : X → ℝ)
    (μ : Fin M → ℝ) (z : Fin n → Fin M) :
    altMinClusterObj x y f μ z = (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - μ (z i) - f (x i)) ^ 2 := by
  rfl

/-- Nonnegativity of `altMinClusterObj`. -/
theorem altMinClusterObj_nonneg (x : Fin n → X) (y : Fin n → ℝ) (f : X → ℝ)
    (μ : Fin M → ℝ) (z : Fin n → Fin M) : 0 ≤ altMinClusterObj x y f μ z := by
  rw [altMinClusterObj_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Bridge identifying `altMinClusterObj` with `recoveryObj`. -/
theorem altMinClusterObj_eq_recoveryObj (x : Fin n → X) (y : Fin n → ℝ) (f : X → ℝ)
    (μ : Fin M → ℝ) (z : Fin n → Fin M) :
    altMinClusterObj x y f μ z = recoveryObj x y f μ z := by
  rw [altMinClusterObj_apply, recoveryObj_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Bridge expressing `altMinClusterObj` via `ProbabilityTheory.partitionWCSS`. -/
theorem altMinClusterObj_eq_inv_mul_partitionWCSS (x : Fin n → X) (y : Fin n → ℝ) (f : X → ℝ)
    (μ : Fin M → ℝ) (z : Fin n → Fin M) :
    altMinClusterObj x y f μ z =
      (n : ℝ)⁻¹ *
        ProbabilityTheory.partitionWCSS Finset.univ (clusterSet z) (fun i ↦ y i - f (x i)) μ := by
  rw [altMinClusterObj_apply, ProbabilityTheory.partitionWCSS_apply]
  congr 1
  rw [(isClusterPartition_clusterSet z).sum_biUnion fun i ↦ (y i - μ (z i) - f (x i)) ^ 2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ProbabilityTheory.clusterWCSS_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [mem_clusterSet_iff.mp hi, Real.norm_eq_abs, sq_abs, sub_right_comm]

/-- Bridge expressing `altMinClusterObj` via `ProbabilityTheory.indexedGenCVTEnergy`. -/
theorem altMinClusterObj_eq_inv_mul_indexedGenCVTEnergy (x : Fin n → X) (y : Fin n → ℝ)
    (f : X → ℝ) (μ : Fin M → ℝ) (z : Fin n → Fin M) :
    altMinClusterObj x y f μ z =
      (n : ℝ)⁻¹ *
        ProbabilityTheory.indexedGenCVTEnergy (fun a b : ℝ ↦ ‖a - b‖ ^ 2)
          (fun i ↦ y i - f (x i)) z μ := by
  rw [altMinClusterObj_apply, ProbabilityTheory.indexedGenCVTEnergy_eq_sum_assign]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sub_right_comm]

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]

/-- Smooth-component KRR objective, defined via `RKHS.krrObjective`. -/
noncomputable def altMinSmoothObj (x : Fin n → X) (y : Fin n → ℝ) (μ : Fin M → ℝ)
    (z : Fin n → Fin M) (τ : ℝ) (f : H) : ℝ :=
  RKHS.krrObjective H x (fun i ↦ y i - μ (z i)) τ f

/-- Definitional unfolding of `altMinSmoothObj`. -/
theorem altMinSmoothObj_def (x : Fin n → X) (y : Fin n → ℝ) (μ : Fin M → ℝ)
    (z : Fin n → Fin M) (τ : ℝ) :
    altMinSmoothObj H x y μ z τ =
      fun f ↦ RKHS.krrObjective H x (fun i ↦ y i - μ (z i)) τ f := by
  rfl

/-- Evaluation formula for `altMinSmoothObj`. -/
@[simp, grind =]
theorem altMinSmoothObj_apply (x : Fin n → X) (y : Fin n → ℝ) (μ : Fin M → ℝ)
    (z : Fin n → Fin M) (τ : ℝ) (f : H) :
    altMinSmoothObj H x y μ z τ f = RKHS.krrObjective H x (fun i ↦ y i - μ (z i)) τ f := by
  rfl

/-- Joint regularized AltMin objective on `(f, μ, z)`. -/
noncomputable def altMinJointObj (x : Fin n → X) (y : Fin n → ℝ) (τ : ℝ) (f : H)
    (μ : Fin M → ℝ) (z : Fin n → Fin M) : ℝ :=
  altMinClusterObj x y f μ z + τ * ‖f‖ ^ 2

/-- Definitional unfolding of `altMinJointObj`. -/
theorem altMinJointObj_def (x : Fin n → X) (y : Fin n → ℝ) (τ : ℝ) (f : H)
    (μ : Fin M → ℝ) :
    altMinJointObj H x y τ f μ = fun z ↦ altMinClusterObj x y f μ z + τ * ‖f‖ ^ 2 := by
  rfl

/-- Evaluation formula for `altMinJointObj`. -/
@[simp, grind =]
theorem altMinJointObj_apply (x : Fin n → X) (y : Fin n → ℝ) (τ : ℝ) (f : H)
    (μ : Fin M → ℝ) (z : Fin n → Fin M) :
    altMinJointObj H x y τ f μ z = altMinClusterObj x y f μ z + τ * ‖f‖ ^ 2 := by
  rfl

/-- Bridge identifying `altMinJointObj` with `RKHS.krrObjective`. -/
theorem altMinJointObj_eq_krrObjective (x : Fin n → X) (y : Fin n → ℝ) (τ : ℝ) (f : H)
    (μ : Fin M → ℝ) (z : Fin n → Fin M) :
    altMinJointObj H x y τ f μ z = RKHS.krrObjective H x (fun i ↦ y i - μ (z i)) τ f := by
  rw [altMinJointObj_apply, altMinClusterObj_apply, RKHS.krrObjective_def]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sub_sq_comm]

/-- Bridge identifying `altMinJointObj` with `altMinSmoothObj`. -/
theorem altMinJointObj_eq_altMinSmoothObj (x : Fin n → X) (y : Fin n → ℝ) (τ : ℝ) (f : H)
    (μ : Fin M → ℝ) (z : Fin n → Fin M) :
    altMinJointObj H x y τ f μ z = altMinSmoothObj H x y μ z τ f := by
  rw [altMinSmoothObj_apply, altMinJointObj_eq_krrObjective]

/-- Bridge identifying `altMinJointObj` with `recoveryObj x y f μ z + τ * ‖f‖ ^ 2`. -/
theorem altMinJointObj_eq_recoveryObj_add (x : Fin n → X) (y : Fin n → ℝ) (τ : ℝ) (f : H)
    (μ : Fin M → ℝ) (z : Fin n → Fin M) :
    altMinJointObj H x y τ f μ z = recoveryObj x y f μ z + τ * ‖f‖ ^ 2 := by
  rw [altMinJointObj_apply, altMinClusterObj_eq_recoveryObj]

end AltMinObjectives

section RepresenterMatrix

/-- One-hot label encoding matrix $\widehat{Z} \in \{0, 1\}^{n \times M}$. -/
def oneHotMatrix {n M : ℕ} (z : Fin n → Fin M) : Matrix (Fin n) (Fin M) ℝ :=
  Matrix.of fun i k ↦ if z i = k then (1 : ℝ) else 0

/-- Definitional unfolding of `oneHotMatrix`. -/
theorem oneHotMatrix_def {n M : ℕ} (z : Fin n → Fin M) :
    oneHotMatrix z = Matrix.of fun i k ↦ if z i = k then (1 : ℝ) else 0 := by
  rfl

/-- Entry evaluation of `oneHotMatrix`. -/
@[simp, grind =]
theorem oneHotMatrix_apply {n M : ℕ} (z : Fin n → Fin M) (i : Fin n) (k : Fin M) :
    oneHotMatrix z i k = if z i = k then (1 : ℝ) else 0 := by
  rfl

/-- Multiplying `oneHotMatrix z` by a level vector `μ` yields `i ↦ μ (z i)`. -/
@[simp]
theorem oneHotMatrix_mulVec {n M : ℕ} (z : Fin n → Fin M) (μ : Fin M → ℝ) :
    oneHotMatrix z *ᵥ μ = fun i ↦ μ (z i) := by
  ext i
  simp [Matrix.mulVec, dotProduct, oneHotMatrix_apply]

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Normalized sample kernel Gram matrix $K_{ij} = \mathcal{K}(x_i, x_j) / n$. -/
noncomputable def normalizedGramMatrix {n : ℕ} (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  (n : ℝ)⁻¹ • RKHS.sampleGramMatrix H x

/-- Definitional unfolding of `normalizedGramMatrix`. -/
theorem normalizedGramMatrix_def {n : ℕ} (x : Fin n → X) :
    normalizedGramMatrix H x = (n : ℝ)⁻¹ • RKHS.sampleGramMatrix H x := by
  rfl

/-- Entry evaluation of `normalizedGramMatrix`. -/
@[simp, grind =]
theorem normalizedGramMatrix_apply {n : ℕ} (x : Fin n → X) (i j : Fin n) :
    normalizedGramMatrix H x i j = (n : ℝ)⁻¹ * RKHS.kernel H (x i) (x j) 1 := by
  rw [normalizedGramMatrix_def, Matrix.smul_apply, RKHS.sampleGramMatrix_apply, smul_eq_mul]

/-- Positive semidefiniteness of `normalizedGramMatrix`. -/
theorem normalizedGramMatrix_posSemidef {n : ℕ} (x : Fin n → X) :
    (normalizedGramMatrix H x).PosSemidef := by
  rw [normalizedGramMatrix_def]
  exact (RKHS.sampleGramMatrix_posSemidef H x).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- For `0 < τ`, `normalizedGramMatrix H x + τ • 1` is positive definite. -/
theorem posDef_normalizedGramMatrix_add_smul {n : ℕ} (x : Fin n → X) {τ : ℝ} (hτ : 0 < τ) :
    (normalizedGramMatrix H x + τ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (normalizedGramMatrix_posSemidef H x) (Matrix.PosDef.one.smul hτ)

/-- For `0 < τ`, `normalizedGramMatrix H x + τ • 1` is invertible (`IsUnit`). -/
theorem isUnit_normalizedGramMatrix_add_smul {n : ℕ} (x : Fin n → X) {τ : ℝ} (hτ : 0 < τ) :
    IsUnit (normalizedGramMatrix H x + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  (posDef_normalizedGramMatrix_add_smul H x hτ).isUnit

/-- Finite-sample representer formula: for `0 < n` (`[NeZero n]`) and
`0 < τ`, letting `r := y - oneHotMatrix zhat *ᵥ μhat` and
`αhat := (K + τ • 1)⁻¹ *ᵥ ((Real.sqrt n)⁻¹ • r)`, `RKHS.krrEstimator H x r hτ` equals
`(Real.sqrt n)⁻¹ • RKHS.kernelLinComb H x αhat` and minimizes `RKHS.krrObjective H x r τ`. -/
theorem eq_fhat_representer {n M : ℕ} [NeZero n] (x : Fin n → X) (y : Fin n → ℝ)
    (μhat : Fin M → ℝ) (zhat : Fin n → Fin M) {τ : ℝ} (hτ : 0 < τ) :
    let r : Fin n → ℝ := y - oneHotMatrix zhat *ᵥ μhat
    let αhat : Fin n → ℝ :=
      (normalizedGramMatrix H x + τ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        ((Real.sqrt (n : ℝ))⁻¹ • r)
    let fhat : H := (Real.sqrt (n : ℝ))⁻¹ • RKHS.kernelLinComb H x αhat
    RKHS.krrEstimator H x r hτ = fhat ∧
      IsMinOn (RKHS.krrObjective H x r τ) Set.univ fhat := by
  dsimp only
  set r : Fin n → ℝ := y - oneHotMatrix zhat *ᵥ μhat
  set G : Matrix (Fin n) (Fin n) ℝ :=
    normalizedGramMatrix H x + τ • (1 : Matrix (Fin n) (Fin n) ℝ)
  set αhat : Fin n → ℝ := G⁻¹ *ᵥ ((Real.sqrt (n : ℝ))⁻¹ • r)
  set fhat : H := (Real.sqrt (n : ℝ))⁻¹ • RKHS.kernelLinComb H x αhat
  have hdet : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (isUnit_normalizedGramMatrix_add_smul H x hτ)
  obtain ⟨γ, hγ_rep, hγ_sys⟩ :=
    RKHS.krrEstimator_scalarId_gram_representer H (rkhs_isScalarIdKernel H) x r hτ
  have hGγ : G *ᵥ γ = (n : ℝ)⁻¹ • r := by
    ext i
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
      Matrix.mulVec, dotProduct]
    have hsum : ∑ j : Fin n, normalizedGramMatrix H x i j * γ j =
        (n : ℝ)⁻¹ * ∑ j : Fin n, RKHS.kernel H (x i) (x j) 1 * γ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [normalizedGramMatrix_apply, mul_assoc]
    rw [hsum, Pi.smul_apply]
    simpa only [smul_eq_mul] using hγ_sys i
  set β : Fin n → ℝ := (Real.sqrt (n : ℝ))⁻¹ • αhat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hGβ : G *ᵥ β = (n : ℝ)⁻¹ • r := by
    calc G *ᵥ β = (Real.sqrt (n : ℝ))⁻¹ • (G *ᵥ (G⁻¹ *ᵥ ((Real.sqrt (n : ℝ))⁻¹ • r))) := by
          rw [Matrix.mulVec_smul]
      _ = (Real.sqrt (n : ℝ))⁻¹ • ((G * G⁻¹) *ᵥ ((Real.sqrt (n : ℝ))⁻¹ • r)) := by
          rw [Matrix.mulVec_mulVec]
      _ = (Real.sqrt (n : ℝ))⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ
            ((Real.sqrt (n : ℝ))⁻¹ • r)) := by
          rw [Matrix.mul_nonsing_inv G hdet]
      _ = ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) • r := by
          rw [Matrix.one_mulVec, smul_smul]
      _ = (n : ℝ)⁻¹ • r := by rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
  have hγβ : γ = β := by
    have hleft : G⁻¹ *ᵥ (G *ᵥ γ) = G⁻¹ *ᵥ (G *ᵥ β) := congrArg (G⁻¹ *ᵥ ·) (hGγ.trans hGβ.symm)
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdet,
      Matrix.one_mulVec, Matrix.one_mulVec] at hleft
  have hker_eq : RKHS.krrEstimator H x r hτ = fhat := by
    rw [hγ_rep, hγβ]
    have hlin : (∑ j : Fin n, RKHS.kerFun H (x j) (β j)) = RKHS.kernelLinComb H x β := by
      rw [RKHS.kernelLinComb_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_one (β j), ← smul_eq_mul, map_smul, smul_eq_mul, mul_one]
    rw [hlin]
    exact RKHS.kernelLinComb_smul H x (Real.sqrt (n : ℝ))⁻¹ αhat
  refine ⟨hker_eq, fun f _ ↦ ?_⟩
  rw [← hker_eq]
  exact (RKHS.isLeast_krrObjective H x r hτ).2 ⟨f, rfl⟩

/-- Uniqueness of the smooth-step representer minimizer. -/
theorem eq_fhat_of_isMinOn {n M : ℕ} [NeZero n] (x : Fin n → X) (y : Fin n → ℝ)
    (μhat : Fin M → ℝ) (zhat : Fin n → Fin M) {τ : ℝ} (hτ : 0 < τ) {f : H}
    (hmin : IsMinOn (altMinSmoothObj H x y μhat zhat τ) Set.univ f) :
    let r : Fin n → ℝ := y - oneHotMatrix zhat *ᵥ μhat
    let αhat : Fin n → ℝ :=
      (normalizedGramMatrix H x + τ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        ((Real.sqrt (n : ℝ))⁻¹ • r)
    f = (Real.sqrt (n : ℝ))⁻¹ • RKHS.kernelLinComb H x αhat := by
  have hr : y - oneHotMatrix zhat *ᵥ μhat = fun i ↦ y i - μhat (zhat i) := by ext i; simp
  have hmin_r : IsMinOn (RKHS.krrObjective H x (y - oneHotMatrix zhat *ᵥ μhat) τ) Set.univ f :=
    fun g _ ↦ by simpa only [altMinSmoothObj_apply, ← hr] using hmin (Set.mem_univ g)
  exact (RKHS.eq_krrEstimator_of_isMinOn H x _ hτ hmin_r).trans
    (eq_fhat_representer H x y μhat zhat hτ).1

end RepresenterMatrix

section AltMinAlgorithm

variable {X : Type*} {n M : ℕ}

/-- Smooth KRR update: minimizes `altMinSmoothObj` via
`RKHS.krrEstimator`. -/
noncomputable def altMinSmoothStep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x : Fin n → X) (y : Fin n → ℝ) (μ : Fin M → ℝ)
    (z : Fin n → Fin M) {τ : ℝ} (hτ : 0 < τ) : H :=
  RKHS.krrEstimator H x (fun i ↦ y i - μ (z i)) hτ

/-- Definitional unfolding of `altMinSmoothStep`. -/
theorem altMinSmoothStep_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x : Fin n → X) (y : Fin n → ℝ) (μ : Fin M → ℝ)
    (z : Fin n → Fin M) {τ : ℝ} (hτ : 0 < τ) :
    altMinSmoothStep H x y μ z hτ = RKHS.krrEstimator H x (fun i ↦ y i - μ (z i)) hτ := by
  rfl

/-- Voronoi label assignment update for fixed `f` and `μ`. -/
noncomputable def altMinLabelStep [NeZero M] (x : Fin n → X) (y : Fin n → ℝ) (f : X → ℝ)
    (μ : Fin M → ℝ) : Fin n → Fin M :=
  ProbabilityTheory.genVoronoiAssign (fun a b : ℝ ↦ ‖a - b‖ ^ 2) μ ∘ (fun i ↦ y i - f (x i))

/-- Definitional unfolding of `altMinLabelStep`. -/
theorem altMinLabelStep_def [NeZero M] (x : Fin n → X) (y : Fin n → ℝ) (f : X → ℝ)
    (μ : Fin M → ℝ) :
    altMinLabelStep x y f μ =
      ProbabilityTheory.genVoronoiAssign (fun a b : ℝ ↦ ‖a - b‖ ^ 2) μ ∘
        (fun i ↦ y i - f (x i)) := by
  rfl

/-- Empirical cluster-centroid update for fixed `f` and `z`. -/
noncomputable def altMinCentroidStep (x : Fin n → X) (y : Fin n → ℝ) (f : X → ℝ)
    (z : Fin n → Fin M) : Fin M → ℝ :=
  fun k ↦ (clusterSet z k).centroid ℝ (fun i ↦ y i - f (x i))

/-- Definitional unfolding of `altMinCentroidStep`. -/
theorem altMinCentroidStep_def (x : Fin n → X) (y : Fin n → ℝ) (f : X → ℝ)
    (z : Fin n → Fin M) :
    altMinCentroidStep x y f z =
      fun k ↦ (clusterSet z k).centroid ℝ (fun i ↦ y i - f (x i)) := by
  rfl

/-- One full AltMin step `(f, μ, z) ↦ (f⁺, μ⁺, z⁺)`: KRR update followed by Voronoi label
assignment and cluster-centroid recomputation. -/
noncomputable def altMinStep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] [NeZero M] (x : Fin n → X) (y : Fin n → ℝ) {τ : ℝ}
    (hτ : 0 < τ) (state : H × (Fin M → ℝ) × (Fin n → Fin M)) :
    H × (Fin M → ℝ) × (Fin n → Fin M) :=
  let f' := altMinSmoothStep H x y state.2.1 state.2.2 hτ
  let z' := altMinLabelStep x y f' state.2.1
  let μ' := altMinCentroidStep x y f' z'
  (f', μ', z')

/-- Definitional unfolding of `altMinStep`. -/
theorem altMinStep_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] [NeZero M] (x : Fin n → X) (y : Fin n → ℝ) {τ : ℝ}
    (hτ : 0 < τ) (state : H × (Fin M → ℝ) × (Fin n → Fin M)) :
    altMinStep H x y hτ state =
      let f' := altMinSmoothStep H x y state.2.1 state.2.2 hτ
      let z' := altMinLabelStep x y f' state.2.1
      let μ' := altMinCentroidStep x y f' z'
      (f', μ', z') := by
  rfl

/-- Smooth KRR update does not increase `altMinJointObj`. -/
theorem altMinJointObj_smoothStep_le (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (x : Fin n → X) (y : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (f : H) (μ : Fin M → ℝ) (z : Fin n → Fin M) :
    altMinJointObj H x y τ (altMinSmoothStep H x y μ z hτ) μ z ≤
      altMinJointObj H x y τ f μ z := by
  rw [altMinJointObj_eq_krrObjective, altMinJointObj_eq_krrObjective, altMinSmoothStep_def]
  exact (RKHS.isLeast_krrObjective H x (fun i ↦ y i - μ (z i)) hτ).2 ⟨f, rfl⟩

/-- One Lloyd step (`altMinLabelStep` + `altMinCentroidStep`) decreases `altMinClusterObj` via
`ProbabilityTheory.partitionWCSS_lloydStep_le`. -/
theorem altMinClusterObj_lloydStep_le [NeZero M] (x : Fin n → X) (y : Fin n → ℝ) (f : X → ℝ)
    (μ : Fin M → ℝ) (z : Fin n → Fin M) :
    let z' := altMinLabelStep x y f μ
    altMinClusterObj x y f (altMinCentroidStep x y f z') z' ≤ altMinClusterObj x y f μ z := by
  dsimp only
  set w : Fin n → ℝ := fun i ↦ y i - f (x i)
  set z' : Fin n → Fin M := altMinLabelStep x y f μ
  have hvor : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ k ∈ (Finset.univ : Finset (Fin M)),
      ‖w i - μ (z' i)‖ ≤ ‖w i - μ k‖ := fun i _ k _ ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (ProbabilityTheory.isGenVoronoiAssignment_comp_genVoronoiAssign
        (fun a b : ℝ ↦ ‖a - b‖ ^ 2) μ w i k)
  have hcluster_eq :
      clusterSet z' = ProbabilityTheory.voronoiCluster (Finset.univ : Finset (Fin n)) z' := by
    ext k i
    rw [mem_clusterSet_iff, ProbabilityTheory.mem_voronoiCluster_iff]
    exact ⟨fun hi ↦ ⟨Finset.mem_univ i, hi⟩, fun hi ↦ hi.2⟩
  have hlloyd := ProbabilityTheory.partitionWCSS_lloydStep_le (isClusterPartition_clusterSet z)
    (fun _ _ ↦ Finset.mem_univ _) w μ hvor
  rw [altMinClusterObj_eq_inv_mul_partitionWCSS, altMinClusterObj_eq_inv_mul_partitionWCSS]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  simpa only [← hcluster_eq, altMinCentroidStep_def] using hlloyd

/-- **AltMin one-step descent**: one smooth KRR update followed by one
Lloyd clustering update monotonically decreases `altMinJointObj`. -/
theorem altMinJointObj_descent (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] [NeZero M] (x : Fin n → X) (y : Fin n → ℝ) {τ : ℝ}
    (hτ : 0 < τ) (f : H) (μ : Fin M → ℝ) (z : Fin n → Fin M) :
    let next := altMinStep H x y hτ (f, μ, z)
    altMinJointObj H x y τ next.1 next.2.1 next.2.2 ≤ altMinJointObj H x y τ f μ z := by
  dsimp only
  set f' := altMinSmoothStep H x y μ z hτ
  have hstep1 := altMinJointObj_smoothStep_le H x y hτ f μ z
  have hstep2 : altMinJointObj H x y τ f'
      (altMinCentroidStep x y f' (altMinLabelStep x y f' μ)) (altMinLabelStep x y f' μ) ≤
      altMinJointObj H x y τ f' μ z := by
    rw [altMinJointObj_apply, altMinJointObj_apply]
    exact add_le_add (altMinClusterObj_lloydStep_le x y f' μ z) le_rfl
  exact hstep2.trans hstep1

/-- Iterating `altMinStep` yields an antitone sequence of `altMinJointObj` values. -/
theorem antitone_altMinJointObj_iterate (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [NeZero M] (x : Fin n → X)
    (y : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ) (init : H × (Fin M → ℝ) × (Fin n → Fin M)) :
    Antitone fun t : ℕ ↦
      let st := (altMinStep H x y hτ)^[t] init
      altMinJointObj H x y τ st.1 st.2.1 st.2.2 := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [Function.iterate_succ_apply']
  exact altMinJointObj_descent H x y hτ _ _ _

/-- Abstract AltMin one-step descent for any exact minimizer `f'` of `altMinSmoothObj` followed
by any clustering update reducing `altMinClusterObj`. -/
theorem altMinJointObj_descent_of_isMinOn (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (x : Fin n → X) (y : Fin n → ℝ) (τ : ℝ)
    {f f' : H} {μ μ' : Fin M → ℝ} {z z' : Fin n → Fin M}
    (hf' : IsMinOn (altMinSmoothObj H x y μ z τ) Set.univ f')
    (hkm : altMinClusterObj x y f' μ' z' ≤ altMinClusterObj x y f' μ z) :
    altMinJointObj H x y τ f' μ' z' ≤ altMinJointObj H x y τ f μ z := by
  have h1 : altMinJointObj H x y τ f' μ z ≤ altMinJointObj H x y τ f μ z := by
    rw [altMinJointObj_eq_altMinSmoothObj, altMinJointObj_eq_altMinSmoothObj]
    exact hf' (Set.mem_univ f)
  have h2 : altMinJointObj H x y τ f' μ' z' ≤ altMinJointObj H x y τ f' μ z := by
    rw [altMinJointObj_apply, altMinJointObj_apply]
    exact add_le_add hkm le_rfl
  exact h2.trans h1

end AltMinAlgorithm

section Witnesses

private noncomputable def finTwoIdKernel : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun i j : Fin 2 ↦ (if i = j then (1 : ℝ) else 0) • ContinuousLinearMap.id ℝ ℝ

private lemma posSemidef_finTwoIdKernel : finTwoIdKernel.PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · refine Matrix.ext fun i j ↦ ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    simp only [Matrix.conjTranspose_apply, finTwoIdKernel, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, one_smul, ContinuousLinearMap.star_eq_adjoint]
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp only [ContinuousLinearMap.id_apply]
    · simp [hij, Ne.symm hij]
  · simp only [finTwoIdKernel, Matrix.of_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, Finsupp.sum]
    have hterm : ∀ i ∈ vv.support,
        (∑ j ∈ vv.support, vv j * ((if j = i then (1 : ℝ) else 0) * vv i)) = vv i ^ 2 :=
      fun i hi ↦ by
        have hsum : (∑ j ∈ vv.support, vv j * ((if j = i then (1 : ℝ) else 0) * vv i)) =
            ∑ j ∈ vv.support, if j = i then vv j * vv i else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        rw [hsum, Finset.sum_ite_eq' vv.support i (fun j ↦ vv j * vv i), ite_eq_left hi, sq]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Concrete non-vacuity witness on a 2-point `RKHS.OfKernel`: verifies `kernelMetric`
injectivity, `dist 0 1 = √2`, `‖f₀‖ = 1`, `|f₀ 0 - f₀ 1| = 1`, `ModulusClass` membership,
`PosDef` Gram resolvent, and strict two-stage `altMinJointObj_descent` (`2 → 1 → 1 / 2`). -/
theorem exists_altMin_strictDescent_ofKernel_finTwo :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Fin 2) ℝ)
      (hinj : Function.Injective (fun x : Fin 2 ↦ RKHS.kerFun H x 1))
      (f₀ : H) (x : Fin 2 → Fin 2) (y : Fin 2 → ℝ) (hτ : (0 : ℝ) < 1 / 2)
      (μ₀ : Fin 2 → ℝ) (z₀ : Fin 2 → Fin 2),
      @dist (Fin 2) (kernelMetric H hinj).toDist 0 1 = Real.sqrt 2 ∧
      ‖f₀‖ = 1 ∧ |f₀ 0 - f₀ 1| = 1 ∧
      (f₀ : Fin 2 → ℝ) ∈ @ModulusClass (Fin 2) ℝ (kernelPseudoMetric H) _ (fun t ↦ ‖f₀‖ * t) ∧
      (normalizedGramMatrix H x + (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      let f₁ := altMinSmoothStep H x y μ₀ z₀ hτ
      let next := altMinStep H x y hτ (0, μ₀, z₀)
      next.1 = f₁ ∧
      altMinJointObj H x y (1 / 2) (0 : H) μ₀ z₀ = 2 ∧
      altMinJointObj H x y (1 / 2) f₁ μ₀ z₀ = 1 ∧
      altMinJointObj H x y (1 / 2) next.1 next.2.1 next.2.2 = 1 / 2 := by
  let _ : Fact finTwoIdKernel.PosSemidef := ⟨posSemidef_finTwoIdKernel⟩
  let H := RKHS.OfKernel finTwoIdKernel
  have hk : ∀ i j : Fin 2, RKHS.kernel H i j 1 = if i = j then (1 : ℝ) else 0 := fun i j ↦ by
    rw [RKHS.OfKernel.kernel_ofKernel]
    by_cases h : i = j <;> simp [finTwoIdKernel, h]
  have hinj : Function.Injective (fun x : Fin 2 ↦ RKHS.kerFun H x 1) := by
    intro a b hab
    have h0 := congrArg (fun g : H ↦ g a) hab
    rw [RKHS.kerFun_apply, RKHS.kerFun_apply, hk a a, hk a b, ite_eq_left rfl] at h0
    by_contra hne
    rw [ite_eq_right hne] at h0
    norm_num at h0
  let x : Fin 2 → Fin 2 := id
  let y : Fin 2 → ℝ := ![0, 2]
  let μ₀ : Fin 2 → ℝ := ![0, 3 / 2]
  let z₀ : Fin 2 → Fin 2 := ![0, 0]
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  have hposdef := posDef_normalizedGramMatrix_add_smul H x hτ
  let fcand : H := RKHS.kerFun H 1 1
  have hf_eval (i : Fin 2) : fcand i = if i = 1 then (1 : ℝ) else 0 := by
    rw [RKHS.kerFun_apply, hk i 1]
  have hf_norm_sq : ‖fcand‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, hf_eval 1, ite_eq_left rfl,
      RCLike.inner_apply, conj_trivial, one_mul]
  have hf_norm : ‖fcand‖ = 1 :=
    (sq_eq_one_iff.mp hf_norm_sq).resolve_right (by linarith [norm_nonneg fcand])
  have hf_abs_diff : |fcand 0 - fcand 1| = 1 := by
    rw [hf_eval 0, hf_eval 1]
    norm_num
  have hf₁_eq : altMinSmoothStep H x y μ₀ z₀ hτ = fcand := by
    rw [altMinSmoothStep_def]
    symm
    refine RKHS.eq_krrEstimator_of_normal_eq H x (fun i ↦ y i - μ₀ (z₀ i)) hτ ?_
    have hr0 : y 0 - μ₀ (z₀ 0) = 0 := by simp [y, μ₀, z₀]
    have hr1 : y 1 - μ₀ (z₀ 1) = 2 := by simp [y, μ₀, z₀]
    rw [RKHS.empiricalCovOp_apply, RKHS.empiricalRHS_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [x, id_eq, hf_eval 0, hf_eval 1, hr0, hr1]
    norm_num
    have hker2 : RKHS.kerFun H 1 (2 : ℝ) = (2 : ℝ) • fcand := by
      calc RKHS.kerFun H 1 (2 : ℝ) = RKHS.kerFun H 1 ((2 : ℝ) • (1 : ℝ)) := by norm_num
        _ = (2 : ℝ) • fcand := map_smul (RKHS.kerFun H 1) (2 : ℝ) 1
    rw [hker2]
    module
  have hdist : @dist (Fin 2) (kernelMetric H hinj).toDist 0 1 = Real.sqrt 2 := by
    rw [kernelMetric_dist_eq H hinj 0 1, hk 0 0, hk 0 1, hk 1 1]
    norm_num
  have hJ0 : altMinJointObj H x y (1 / 2) (0 : H) μ₀ z₀ = 2 := by
    rw [altMinJointObj_apply, altMinClusterObj_apply, Fin.sum_univ_two]
    simp [x, y, μ₀, z₀]
    norm_num
  have hJ1 : altMinJointObj H x y (1 / 2) (altMinSmoothStep H x y μ₀ z₀ hτ) μ₀ z₀ = 1 := by
    rw [hf₁_eq, altMinJointObj_apply, altMinClusterObj_apply, hf_norm_sq, Fin.sum_univ_two]
    simp only [x, id_eq, hf_eval 0, hf_eval 1]
    norm_num [y, μ₀, z₀]
  let z₁ := altMinLabelStep x y (altMinSmoothStep H x y μ₀ z₀ hτ) μ₀
  have hz₁_0 : z₁ 0 = 0 := by
    change ProbabilityTheory.genVoronoiAssign (fun a b : ℝ ↦ ‖a - b‖ ^ 2) μ₀
      (y 0 - altMinSmoothStep H x y μ₀ z₀ hτ (x 0)) = 0
    refine ProbabilityTheory.genVoronoiAssign_eq_of_strict _ _ fun k hk0 ↦ ?_
    fin_cases k
    · exact absurd rfl hk0
    · rw [hf₁_eq]; simp [x, y, μ₀, hf_eval 0]
  have hz₁_1 : z₁ 1 = 1 := by
    change ProbabilityTheory.genVoronoiAssign (fun a b : ℝ ↦ ‖a - b‖ ^ 2) μ₀
      (y 1 - altMinSmoothStep H x y μ₀ z₀ hτ (x 1)) = 1
    refine ProbabilityTheory.genVoronoiAssign_eq_of_strict _ _ fun k hk1 ↦ ?_
    fin_cases k
    · rw [hf₁_eq]; simp [x, y, μ₀, hf_eval 1]; norm_num
    · exact absurd rfl hk1
  let μ₁ := altMinCentroidStep x y (altMinSmoothStep H x y μ₀ z₀ hτ) z₁
  have hcluster0 : clusterSet z₁ 0 = {0} := by
    ext i; fin_cases i <;> simp [mem_clusterSet_iff, hz₁_0, hz₁_1]
  have hcluster1 : clusterSet z₁ 1 = {1} := by
    ext i; fin_cases i <;> simp [mem_clusterSet_iff, hz₁_0, hz₁_1]
  have hμ₁_0 : μ₁ 0 = 0 := by
    dsimp only [μ₁]
    rw [altMinCentroidStep_def]
    dsimp only
    rw [hcluster0, Finset.centroid_singleton, hf₁_eq]
    simp [x, y, hf_eval 0]
  have hμ₁_1 : μ₁ 1 = 1 := by
    dsimp only [μ₁]
    rw [altMinCentroidStep_def]
    dsimp only
    rw [hcluster1, Finset.centroid_singleton, hf₁_eq]
    simp [x, y, hf_eval 1]
    norm_num
  have hJ2 : altMinJointObj H x y (1 / 2) (altMinSmoothStep H x y μ₀ z₀ hτ) μ₁ z₁ = 1 / 2 := by
    rw [altMinJointObj_apply, altMinClusterObj_apply, hf₁_eq, hf_norm_sq, Fin.sum_univ_two]
    have hμ₁_0' : μ₁ (z₁ 0) = 0 := by rw [hz₁_0, hμ₁_0]
    have hμ₁_1' : μ₁ (z₁ 1) = 1 := by rw [hz₁_1, hμ₁_1]
    simp only [x, id_eq, hμ₁_0', hμ₁_1', hf_eval 0, hf_eval 1]
    norm_num [y]
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hinj, fcand, x, y,
    hτ, μ₀, z₀, hdist, hf_norm, hf_abs_diff, rkhs_mem_modulusClass H fcand, hposdef, rfl, hJ0,
    hJ1, ?_⟩
  simpa only [altMinStep_def] using hJ2

end Witnesses

end Papers.arxiv_2311_05756

end
