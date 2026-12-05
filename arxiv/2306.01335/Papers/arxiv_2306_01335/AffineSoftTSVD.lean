module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Arndt, Alexander Denker, Sören
   Dittmer, Nick Heilenkötter, Meira Iske, Tobias Kluth, Peter Maass, Judith Nickel, "Invertible
   residual networks in the context of regularization theory for linear inverse problems",
   arXiv:2306.01335, https://arxiv.org/abs/2306.01335, DOI:
   https://doi.org/10.1088/1361-6420/ad0660. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01335.ContractionRegularization

/-!
# Affine Linear Diagonal iResNet and Squared Soft TSVD Regularization

Formalizes Subsection 4.2 of Arndt–Denker–Dittmer–Heilenkötter–Iske–Kluth–Maass–Nickel
(*Invertible residual networks in the context of regularization theory for linear inverse
problems*, `arXiv:2306.01335`) under standard Lean axioms:

1. **Diagonal linear and affine architectures (`IsDiagLinearParam`, `IsDiagAffineParam`)**:
   operators `W` diagonal along an orthonormal family `v : ι → X` and bias vectors `b` in the
   closed span of `v`, with unconditional `HasSum` characterizations,
   `mem_closure_span_iff_hasSum`, and exact Lipschitz characterization
   `lipschitzWith_diagAffine_iff`.
2. **Dataset mean and optimal affine training (`datasetMeanCoord`, `diagAffineWeightOpt`,
   `diagAffineBiasVec`)**:
   empirical mean coordinates `datasetMeanCoord` (`summable_datasetMeanCoord_sq`), optimal
   weights `diagAffineWeightOpt` (`min (1 - σ j ^ 2) L`), optimal bias `diagAffineBiasVec`
   (`∑' j, (max 0 (1 - L - σ j ^ 2) * μ j) • v j`), unique global training optimality
   (`isMinOn_and_unique_diagAffine_approxTrainingLoss`), and identification with
   `spectralFilterWithBias` using `squaredSoftTSVDFilter` and `diagAffineReconstructBiasVec`.
3. **Spectral filter convergence**:
   piecewise continuity on `[0, ‖Atilde‖ ^ 2]` (`squaredSoftTSVDFilter_isPiecewiseContinuousOn`),
   pointwise convergence (`tendsto_squaredSoftTSVDFilter`), uniform stability
   (`mul_abs_squaredSoftTSVDFilter_le_one`), vanishing bias
   (`tendsto_norm_diagAffineReconstructBiasVec`), and convergence as `δ → 0⁺`
   (`tendsto_iResNetReconstruct_diagAffine_via_filter`).
4. **Local approximation property and `approxPropertySet = (ker Atilde)ᗮ`**:
   equivalence of tail-sum `=O[𝓝[>] 0]` forms (`tailSum_isBigO_nhdsGT_iff`), local approximation
   from tail-sum bounds (`hasLocalApproxProperty_diagAffine_of_tailSum`), Hölder source
   conditions (`hasLocalApproxProperty_diagAffine_of_rpow_source`), equality
   `approxPropertySet_diagAffine_eq_orthogonal_ker` under standard Lean axioms, and compact
   specialization `approxPropertySet_diagAffine_eq_orthogonal_ker_of_isCompact`.

## Main declarations

* `mem_closure_span_iff_hasSum`, `datasetMeanCoord`, `datasetMeanCoord_def`,
  `datasetMeanCoord_apply`, `summable_datasetMeanCoord_sq`.
* `IsDiagLinearParam`, `isDiagLinearParam_def`, `isDiagLinearParam_iff`,
  `isDiagLinearParam_iff_forall_hasSum`, `IsDiagAffineParam`, `isDiagAffineParam_def`,
  `isDiagAffineParam_iff`, `isDiagAffineParam_iff_exists_hasSum`,
  `lipschitzWith_diagAffine_iff`.
* `diagAffineWeightOpt`, `diagAffineWeightOpt_def`, `diagAffineWeightOpt_apply`,
  `diagAffineBiasCoordOpt`, `diagAffineBiasCoordOpt_def`, `diagAffineBiasCoordOpt_apply`,
  `summable_diagAffineBiasCoordOpt_sq`, `diagAffineBiasVec`, `diagAffineBiasVec_def`,
  `hasSum_diagAffineBiasVec`, `diagAffineBiasVec_mem_closure_span`, `inner_diagAffineBiasVec`,
  `diagAffineReconstructBiasVec`, `diagAffineReconstructBiasVec_def`,
  `hasSum_diagAffineReconstructBiasVec`.
* `squaredSoftTSVDFilter`, `squaredSoftTSVDFilter_def`, `squaredSoftTSVDFilter_apply`,
  `squaredSoftTSVDFilter_isPiecewiseContinuousOn`, `squaredSoftTSVDFilter_mul_sq`,
  `bddAbove_abs_diagAffineWeightOpt`, `abs_diagAffineWeightOpt_le`, `lipschitzWith_diagAffineOpt`,
  `isMinOn_and_unique_diagAffine_approxTrainingLoss`,
  `iResNetReconstruct_diagAffine_eq_spectralFilterWithBias`.
* `tendsto_squaredSoftTSVDFilter`, `mul_abs_squaredSoftTSVDFilter_le_one`,
  `tendsto_norm_diagAffineReconstructBiasVec`,
  `tendsto_iResNetReconstruct_diagAffine_via_filter`.
* `tailSum_isBigO_nhdsGT_iff`, `hasLocalApproxProperty_diagAffine_of_tailSum`,
  `bddAbove_abs_rpow_singularValue_sq`, `hasLocalApproxProperty_diagAffine_of_rpow_source`,
  `approxPropertySet_diagAffine_eq_orthogonal_ker`,
  `approxPropertySet_diagAffine_eq_orthogonal_ker_of_isCompact`.

## Source correspondence

Corresponds to `main_1.tex` (`arXiv:2306.01335`) Subsection 4.2:
- `\label{lem:squared_soft_TSVD}` (Lemma 4.2), `(4.4)`, `(4.5)`,
  `\label{eq:filter_affine_soft_TSVD}` (`(4.6)`): `IsDiagLinearParam`,
  `isDiagLinearParam_iff_forall_hasSum`, `mem_closure_span_iff_hasSum`, `IsDiagAffineParam`,
  `lipschitzWith_diagAffine_iff`, `datasetMeanCoord`, `summable_datasetMeanCoord_sq`,
  `diagAffineWeightOpt`, `diagAffineBiasCoordOpt`, `diagAffineBiasVec`,
  `diagAffineReconstructBiasVec`, `squaredSoftTSVDFilter`,
  `isMinOn_and_unique_diagAffine_approxTrainingLoss`,
  `iResNetReconstruct_diagAffine_eq_spectralFilterWithBias`.
- Remark 4.2: `squaredSoftTSVDFilter_mul_sq`.
- Corollary 4.1: `squaredSoftTSVDFilter_isPiecewiseContinuousOn`, `tendsto_squaredSoftTSVDFilter`,
  `mul_abs_squaredSoftTSVDFilter_le_one`, `tendsto_norm_diagAffineReconstructBiasVec`,
  `tendsto_iResNetReconstruct_diagAffine_via_filter`.
- `\label{lem:squared_soft_local_approx}` (Lemma 4.3) & `\label{eq:technical_source_condition}`
  (`(4.7)`): `tailSum_isBigO_nhdsGT_iff`, `hasLocalApproxProperty_diagAffine_of_tailSum`.
- `(4.14)`: `hasLocalApproxProperty_diagAffine_of_rpow_source`.
- `\label{corr:soft_TSVD_source_cond}` (Corollary 4.2):
  `approxPropertySet_diagAffine_eq_orthogonal_ker`,
  `approxPropertySet_diagAffine_eq_orthogonal_ker_of_isCompact`.

## Formalization Notes

* **Prose square typo in `Lemma 4.3`**:
  The final norm estimate `(4.13)` in the proof of Lemma 4.3 (`main_1.tex` line 965) writes
  `‖(Id - W - A) x†‖ + ‖b‖ = O((1 - L)^2 \tilde{ψ}(1 - L)^2)`, omitting the square root from
  the preceding squared-norm bounds; the unsquared norm rate is `O((1 - L) \tilde{ψ}(1 - L))`,
  matching the local approximation property `(3.1)`.
* **Generalization**: `Lemma 4.3`, `(4.14)`, and `Corollary 4.2` hold without an explicit
  `‖Atilde‖ ≤ 1` hypothesis (`HasLocalApproxProperty` requires no Lipschitz bound, and the
  diagonal weights remain bounded for any bounded operator `Atilde`).
-/

public section

namespace Papers.arxiv_2306_01335

open Filter Topology
open ContinuousLinearMap (adjoint_inner_left hasSum_spectralFilterOp inner_spectralDiagOp
  spectralFilterOp_def spectralFilterWithBias spectralFilterWithBias_apply)
open InnerProductSpace (hasSum_inner_smul_of_mem_closure_span hasSum_inner_sq_of_mem_closure_span
  hasSum_orthonormalDiagOp inner_orthonormalDiagOp norm_orthonormalDiagOp_le orthonormalDiagOp
  orthonormalDiagOp_adjoint orthonormalDiagOp_apply_mem_orthogonal
  orthonormalDiagOp_apply_orthonormal orthonormalDiagOp_congr summable_smul_orthonormal_iff)
open scoped InnerProductSpace NNReal

section AffineHelpers

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A vector `b : X` lies in the closed linear span of an orthonormal family `v : ι → X` if and
only if it admits an unconditional series expansion `HasSum (fun j ↦ c j • v j) b`. -/
theorem mem_closure_span_iff_hasSum [CompleteSpace X] {v : ι → X} (hv : Orthonormal ℝ v)
    (b : X) :
    b ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure ↔
      ∃ c : ι → ℝ, HasSum (fun j ↦ c j • v j) b := by
  constructor
  · intro hb
    exact ⟨fun j ↦ ⟪b, v j⟫_ℝ, hasSum_inner_smul_of_mem_closure_span hv hb⟩
  · rintro ⟨c, hc⟩
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hc ?_
    refine Eventually.of_forall fun s ↦ ?_
    exact Submodule.le_topologicalClosure _ <| Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Empirical mean coordinate `(N : ℝ)⁻¹ * ∑ i, ⟪xData i, v j⟫_ℝ` of a finite dataset along a
right singular vector `v j`. -/
noncomputable def datasetMeanCoord {N : ℕ} (xData : Fin N → X) (v : ι → X) (j : ι) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪xData i, v j⟫_ℝ

/-- Definitional formula for `datasetMeanCoord`. -/
theorem datasetMeanCoord_def {N : ℕ} (xData : Fin N → X) (v : ι → X) :
    datasetMeanCoord xData v = fun j ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪xData i, v j⟫_ℝ := by
  rfl

/-- Evaluation formula for `datasetMeanCoord`. -/
@[simp, grind =]
theorem datasetMeanCoord_apply {N : ℕ} (xData : Fin N → X) (v : ι → X) (j : ι) :
    datasetMeanCoord xData v j = (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪xData i, v j⟫_ℝ := by
  rfl

/-- The empirical mean coordinates `(datasetMeanCoord xData v j)` are square-summable for any
orthonormal family `v : ι → X`. -/
theorem summable_datasetMeanCoord_sq {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) :
    Summable fun j ↦ datasetMeanCoord xData v j ^ 2 := by
  let xmean : X := (N : ℝ)⁻¹ • ∑ i : Fin N, xData i
  have heq : (fun j ↦ datasetMeanCoord xData v j ^ 2) = fun j ↦ ⟪v j, xmean⟫_ℝ ^ 2 := by
    ext j
    rw [datasetMeanCoord_apply, real_inner_comm, real_inner_smul_left, sum_inner]
  rw [heq]
  simpa only [Real.norm_eq_abs, sq_abs] using hv.inner_products_summable xmean

end AffineHelpers

section DiagAffineDefs

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Predicate that a bounded linear operator `W : X →L[ℝ] X` is diagonal along an orthonormal
family `v : ι → X`, i.e., `W = orthonormalDiagOp hv w hw`. -/
def IsDiagLinearParam {v : ι → X} (hv : Orthonormal ℝ v) (W : X →L[ℝ] X) : Prop :=
  ∃ (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)),
    W = orthonormalDiagOp hv w hw

/-- Definitional equation for `IsDiagLinearParam`. -/
theorem isDiagLinearParam_def {v : ι → X} (hv : Orthonormal ℝ v) (W : X →L[ℝ] X) :
    IsDiagLinearParam hv W =
      (∃ (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)),
        W = orthonormalDiagOp hv w hw) := by
  rfl

/-- Logical characterization of `IsDiagLinearParam`. -/
@[simp, grind =]
theorem isDiagLinearParam_iff {v : ι → X} (hv : Orthonormal ℝ v) (W : X →L[ℝ] X) :
    IsDiagLinearParam hv W ↔
      ∃ (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)),
        W = orthonormalDiagOp hv w hw := by
  rfl

/-- Series characterization of `IsDiagLinearParam`: `W` is diagonal along `v` if and only if
`W x = ∑' j, (w j * ⟪x, v j⟫_ℝ) • v j` unconditionally for all `x : X`. -/
theorem isDiagLinearParam_iff_forall_hasSum {v : ι → X} (hv : Orthonormal ℝ v) (W : X →L[ℝ] X) :
    IsDiagLinearParam hv W ↔
      ∃ w : ι → ℝ, ∀ x : X, HasSum (fun j ↦ (w j * ⟪x, v j⟫_ℝ) • v j) (W x) := by
  classical
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hasSum_orthonormalDiagOp hv w hw⟩
  · rintro ⟨w, hsum⟩
    have hw_apply : ∀ j, W (v j) = w j • v j := fun j ↦ by
      have hj : HasSum (fun k ↦ if k = j then w j • v j else 0) (W (v j)) := by
        refine (hsum (v j)).congr_fun fun k ↦ ?_
        rcases eq_or_ne k j with rfl | hkj
        · simp [hv.norm_eq_one k]
        · simp [hkj, hv.inner_eq_zero (Ne.symm hkj)]
      exact hj.unique (hasSum_ite_eq j (w j • v j))
    have hw_bdd : BddAbove (Set.range fun j ↦ |w j|) := by
      refine ⟨‖W‖, ?_⟩
      rintro _ ⟨j, rfl⟩
      dsimp only
      calc
        |w j| = ‖w j • v j‖ := by
          rw [norm_smul, Real.norm_eq_abs, hv.norm_eq_one j, mul_one]
        _ = ‖W (v j)‖ := by rw [hw_apply j]
        _ ≤ ‖W‖ * ‖v j‖ := W.le_opNorm (v j)
        _ = ‖W‖ := by rw [hv.norm_eq_one j, mul_one]
    refine ⟨w, hw_bdd, ?_⟩
    ext x
    exact (hsum x).unique (hasSum_orthonormalDiagOp hv w hw_bdd x)

/-- Predicate that `(W, b) : (X →L[ℝ] X) × X` belongs to the affine linear diagonal parameter
class along `v : ι → X`: `W` is diagonal along `v` and `b` lies in the closed span of `v`. -/
def IsDiagAffineParam {v : ι → X} (hv : Orthonormal ℝ v) (W : X →L[ℝ] X) (b : X) : Prop :=
  IsDiagLinearParam hv W ∧ b ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure

/-- Definitional equation for `IsDiagAffineParam`. -/
theorem isDiagAffineParam_def {v : ι → X} (hv : Orthonormal ℝ v) (W : X →L[ℝ] X) (b : X) :
    IsDiagAffineParam hv W b =
      (IsDiagLinearParam hv W ∧ b ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure) := by
  rfl

/-- Logical characterization of `IsDiagAffineParam`. -/
@[simp, grind =]
theorem isDiagAffineParam_iff {v : ι → X} (hv : Orthonormal ℝ v) (W : X →L[ℝ] X) (b : X) :
    IsDiagAffineParam hv W b ↔
      IsDiagLinearParam hv W ∧ b ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
  rfl

/-- Series characterization of `IsDiagAffineParam`. -/
theorem isDiagAffineParam_iff_exists_hasSum {v : ι → X} (hv : Orthonormal ℝ v)
    (W : X →L[ℝ] X) (b : X) :
    IsDiagAffineParam hv W b ↔
      (∃ w : ι → ℝ, ∀ x : X, HasSum (fun j ↦ (w j * ⟪x, v j⟫_ℝ) • v j) (W x)) ∧
        (∃ c : ι → ℝ, HasSum (fun j ↦ c j • v j) b) := by
  rw [isDiagAffineParam_iff, isDiagLinearParam_iff_forall_hasSum hv,
    mem_closure_span_iff_hasSum hv]

/-- Exact Lipschitz characterization of an affine diagonal map
`x ↦ orthonormalDiagOp hv w hw x + b`: it is `L`-Lipschitz iff `|w j| ≤ L` for all `j`. -/
theorem lipschitzWith_diagAffine_iff {v : ι → X} (hv : Orthonormal ℝ v) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) (b : X) (L : ℝ≥0) :
    LipschitzWith L (fun x ↦ orthonormalDiagOp hv w hw x + b) ↔
      ∀ j, |w j| ≤ (L : ℝ) := by
  let W := orthonormalDiagOp hv w hw
  constructor
  · intro hLip j
    have hd := hLip.dist_le_mul (v j) 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero, hv.norm_eq_one j, mul_one,
      add_sub_add_right_eq_sub, map_zero, sub_zero,
      orthonormalDiagOp_apply_orthonormal hv w hw j,
      norm_smul, Real.norm_eq_abs, hv.norm_eq_one j, mul_one] at hd
    exact hd
  · intro hwL
    have hW : ‖W‖ ≤ (L : ℝ) := norm_orthonormalDiagOp_le hv w hw L.coe_nonneg hwL
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
    exact (W.le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))

/-- Optimal diagonal weight `min (1 - σ j ^ 2) L` for the affine linear diagonal network. -/
def diagAffineWeightOpt (σ : ι → ℝ) (L : ℝ) (j : ι) : ℝ :=
  min (1 - σ j ^ 2) L

/-- Definitional formula for `diagAffineWeightOpt`. -/
theorem diagAffineWeightOpt_def (σ : ι → ℝ) (L : ℝ) :
    diagAffineWeightOpt σ L = fun j ↦ min (1 - σ j ^ 2) L := by
  rfl

/-- Evaluation formula for `diagAffineWeightOpt`. -/
@[simp, grind =]
theorem diagAffineWeightOpt_apply (σ : ι → ℝ) (L : ℝ) (j : ι) :
    diagAffineWeightOpt σ L j = min (1 - σ j ^ 2) L := by
  rfl

/-- Optimal diagonal bias coordinate `max 0 (1 - L - σ j ^ 2) * μ j` for the affine linear
diagonal network. -/
def diagAffineBiasCoordOpt (σ : ι → ℝ) (L : ℝ) (μ : ι → ℝ) (j : ι) : ℝ :=
  max 0 (1 - L - σ j ^ 2) * μ j

/-- Definitional formula for `diagAffineBiasCoordOpt`. -/
theorem diagAffineBiasCoordOpt_def (σ : ι → ℝ) (L : ℝ) (μ : ι → ℝ) :
    diagAffineBiasCoordOpt σ L μ = fun j ↦ max 0 (1 - L - σ j ^ 2) * μ j := by
  rfl

/-- Evaluation formula for `diagAffineBiasCoordOpt`. -/
@[simp, grind =]
theorem diagAffineBiasCoordOpt_apply (σ : ι → ℝ) (L : ℝ) (μ : ι → ℝ) (j : ι) :
    diagAffineBiasCoordOpt σ L μ j = max 0 (1 - L - σ j ^ 2) * μ j := by
  rfl

/-- Square-summability of `diagAffineBiasCoordOpt σ L μ` whenever `μ` is square-summable. -/
theorem summable_diagAffineBiasCoordOpt_sq (σ : ι → ℝ) (L : ℝ) {μ : ι → ℝ}
    (hμ : Summable fun j ↦ μ j ^ 2) :
    Summable fun j ↦ diagAffineBiasCoordOpt σ L μ j ^ 2 := by
  refine (hμ.mul_left (max 0 (1 - L) ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
  rw [diagAffineBiasCoordOpt_apply, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : 0 ≤ max 0 (1 - L - σ j ^ 2) := le_max_left _ _
  have h2 : max 0 (1 - L - σ j ^ 2) ≤ max 0 (1 - L) :=
    max_le_max_left 0 (sub_le_self _ (sq_nonneg _))
  exact pow_le_pow_left₀ h1 h2 2

/-- Optimal bias vector `∑' j, (max 0 (1 - L - σ j ^ 2) * μ j) • v j` for the affine linear
diagonal network. -/
noncomputable def diagAffineBiasVec (v : ι → X) (σ : ι → ℝ) (L : ℝ) (μ : ι → ℝ) : X :=
  ∑' j, diagAffineBiasCoordOpt σ L μ j • v j

omit [CompleteSpace X] in
/-- Definitional formula for `diagAffineBiasVec`. -/
theorem diagAffineBiasVec_def (v : ι → X) (σ : ι → ℝ) (L : ℝ) (μ : ι → ℝ) :
    diagAffineBiasVec v σ L μ = ∑' j, diagAffineBiasCoordOpt σ L μ j • v j := by
  rfl

/-- Unconditional series expansion of `diagAffineBiasVec` when `v` is orthonormal and `μ` is
square-summable. -/
theorem hasSum_diagAffineBiasVec {v : ι → X} (hv : Orthonormal ℝ v) (σ : ι → ℝ) (L : ℝ)
    {μ : ι → ℝ} (hμ : Summable fun j ↦ μ j ^ 2) :
    HasSum (fun j ↦ diagAffineBiasCoordOpt σ L μ j • v j) (diagAffineBiasVec v σ L μ) :=
  ((summable_smul_orthonormal_iff hv _).mpr
    (summable_diagAffineBiasCoordOpt_sq σ L hμ)).hasSum

omit [CompleteSpace X] in
/-- `diagAffineBiasVec v σ L μ` lies in `(Submodule.span ℝ (Set.range v)).topologicalClosure`. -/
theorem diagAffineBiasVec_mem_closure_span (v : ι → X) (σ : ι → ℝ) (L : ℝ) (μ : ι → ℝ) :
    diagAffineBiasVec v σ L μ ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
  classical
  by_cases hs : Summable fun j ↦ diagAffineBiasCoordOpt σ L μ j • v j
  · refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hs.hasSum ?_
    exact Eventually.of_forall fun s ↦ Submodule.le_topologicalClosure _ <|
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [diagAffineBiasVec_def, tsum_eq_zero_of_not_summable hs]
    exact Submodule.zero_mem _

/-- Coordinate extraction `⟪diagAffineBiasVec v σ L μ, v j⟫_ℝ = diagAffineBiasCoordOpt σ L μ j`. -/
theorem inner_diagAffineBiasVec {v : ι → X} (hv : Orthonormal ℝ v) (σ : ι → ℝ) (L : ℝ)
    {μ : ι → ℝ} (hμ : Summable fun j ↦ μ j ^ 2) (j : ι) :
    ⟪diagAffineBiasVec v σ L μ, v j⟫_ℝ = diagAffineBiasCoordOpt σ L μ j := by
  classical
  have hsum : HasSum (fun k ↦ if k = j then diagAffineBiasCoordOpt σ L μ j else 0)
      ⟪v j, diagAffineBiasVec v σ L μ⟫_ℝ := by
    refine ((innerSL ℝ (v j)).hasSum (hasSum_diagAffineBiasVec hv σ L hμ)).congr_fun fun k ↦ ?_
    dsimp only [innerSL_apply_apply]
    rw [real_inner_smul_right]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hv.norm_eq_one k]
    · simp [hkj, hv.inner_eq_zero (Ne.symm hkj)]
  rw [real_inner_comm]
  exact ((hasSum_ite_eq j (diagAffineBiasCoordOpt σ L μ j)).unique hsum).symm

/-- Reconstructed spectral filter bias `bhat_L = (1 - L)⁻¹ • diagAffineBiasVec v σ L μ`. -/
noncomputable def diagAffineReconstructBiasVec (v : ι → X) (σ : ι → ℝ) (L : ℝ) (μ : ι → ℝ) : X :=
  (1 - L)⁻¹ • diagAffineBiasVec v σ L μ

omit [CompleteSpace X] in
/-- Definitional formula for `diagAffineReconstructBiasVec`. -/
theorem diagAffineReconstructBiasVec_def (v : ι → X) (σ : ι → ℝ) (L : ℝ) (μ : ι → ℝ) :
    diagAffineReconstructBiasVec v σ L μ = (1 - L)⁻¹ • diagAffineBiasVec v σ L μ := by
  rfl

/-- Unconditional series expansion of `diagAffineReconstructBiasVec` for any `L : ℝ`. -/
theorem hasSum_diagAffineReconstructBiasVec {v : ι → X} (hv : Orthonormal ℝ v) (σ : ι → ℝ)
    (L : ℝ) {μ : ι → ℝ} (hμ : Summable fun j ↦ μ j ^ 2) :
    HasSum
      (fun j ↦ (if σ j ^ 2 < 1 - L then ((1 - L - σ j ^ 2) / (1 - L)) * μ j else 0) • v j)
      (diagAffineReconstructBiasVec v σ L μ) := by
  rw [diagAffineReconstructBiasVec_def]
  refine ((hasSum_diagAffineBiasVec hv σ L hμ).const_smul (1 - L)⁻¹).congr_fun fun j ↦ ?_
  rw [smul_smul, diagAffineBiasCoordOpt_apply]
  congr 1
  by_cases hlt : σ j ^ 2 < 1 - L
  · simp only [hlt, ↓reduceIte, max_eq_right (sub_nonneg.mpr hlt.le)]
    rw [← mul_assoc, inv_mul_eq_div]
  · have hge : 1 - L - σ j ^ 2 ≤ 0 := sub_nonpos.mpr (not_lt.mp hlt)
    simp [hlt, max_eq_left hge]

/-- Squared soft TSVD filter `s ↦ (max s (1 - L))⁻¹`. -/
noncomputable def squaredSoftTSVDFilter (L s : ℝ) : ℝ :=
  (max s (1 - L))⁻¹

/-- Definitional formula for `squaredSoftTSVDFilter`. -/
theorem squaredSoftTSVDFilter_def (L : ℝ) :
    squaredSoftTSVDFilter L = fun s ↦ (max s (1 - L))⁻¹ := by
  rfl

/-- Evaluation formula for `squaredSoftTSVDFilter`. -/
@[simp, grind =]
theorem squaredSoftTSVDFilter_apply (L s : ℝ) :
    squaredSoftTSVDFilter L s = (max s (1 - L))⁻¹ := by
  rfl

omit [CompleteSpace X] [CompleteSpace Y] in
/-- For `L ∈ [0, 1)`, `squaredSoftTSVDFilter L` is continuous on `[0, ‖Atilde‖ ^ 2]` and hence
piecewise continuous there. -/
theorem squaredSoftTSVDFilter_isPiecewiseContinuousOn (Atilde : X →L[ℝ] Y) {L : ℝ}
    (hL : L ∈ Set.Ico (0 : ℝ) 1) :
    Real.IsPiecewiseContinuousOn 0 (‖Atilde‖ ^ 2) (squaredSoftTSVDFilter L) := by
  refine Real.IsPiecewiseContinuousOn.of_continuousOn ?_
  rw [squaredSoftTSVDFilter_def]
  refine continuousOn_inv₀.comp (continuous_id.max continuous_const).continuousOn fun s _ ↦ ?_
  have hden : 0 < max s (1 - L) := (sub_pos.mpr hL.2).trans_le (le_max_right s (1 - L))
  exact hden.ne'

/-- Squared soft TSVD effective filter `s * squaredSoftTSVDFilter L s` for `L < 1`: equals `1`
when `1 - L ≤ s` and `s / (1 - L)` when `s < 1 - L`. -/
theorem squaredSoftTSVDFilter_mul_sq {L : ℝ} (hL : L < 1) (s : ℝ) :
    s * squaredSoftTSVDFilter L s = if 1 - L ≤ s then 1 else s / (1 - L) := by
  have hpos : 0 < 1 - L := sub_pos.mpr hL
  rw [squaredSoftTSVDFilter_apply]
  by_cases hs : 1 - L ≤ s
  · have hs_pos : 0 < s := hpos.trans_le hs
    simp only [hs, ↓reduceIte, max_eq_left hs]
    exact mul_inv_cancel₀ hs_pos.ne'
  · have hs_lt : s < 1 - L := not_le.mp hs
    simp only [hs, ↓reduceIte, max_eq_right hs_lt.le, div_eq_mul_inv]

end DiagAffineDefs

section PrivateHelpers

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
private theorem eq_of_mem_orthogonal_ker_of_inner_eq
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    (hx₂ : x₂ ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    (hinner : ∀ j, ⟪x₁, v j⟫_ℝ = ⟪x₂, v j⟫_ℝ) : x₁ = x₂ := by
  have hx₁_mem : x₁ ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
    h.closure_span_right_eq_orthogonal_ker.symm ▸ hx₁
  have hx₂_mem : x₂ ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
    h.closure_span_right_eq_orthogonal_ker.symm ▸ hx₂
  have h1 := hasSum_inner_smul_of_mem_closure_span h.orthonormal_right hx₁_mem
  have h2 := hasSum_inner_smul_of_mem_closure_span h.orthonormal_right hx₂_mem
  exact h1.unique (h2.congr_fun fun j ↦ by rw [hinner j])

private theorem inner_gramOp_right {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (x : X) (j : ι) :
    ⟪gramOp Atilde x, v j⟫_ℝ = σ j ^ 2 * ⟪x, v j⟫_ℝ := by
  rw [gramOp_apply, adjoint_inner_left, h.apply_right j, real_inner_smul_right,
    h.inner_apply_left, ← mul_assoc, sq]

private theorem inner_adjoint_right {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (y : Y) (j : ι) :
    ⟪Atilde.adjoint y, v j⟫_ℝ = σ j * ⟪y, u j⟫_ℝ := by
  rw [adjoint_inner_left, h.apply_right j, real_inner_smul_right]

private theorem tendsto_one_sub_nhdsGE : Tendsto (fun L : ℝ ↦ 1 - L) (𝓝[<] 1) (𝓝[≥] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Tendsto (fun L : ℝ ↦ 1 - L) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_const.sub continuous_id).tendsto 1
    rw [sub_self] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun _ hL ↦ sub_nonneg.mpr (le_of_lt hL)

private theorem tendsto_one_sub_nhdsGT : Tendsto (fun L : ℝ ↦ 1 - L) (𝓝[<] 1) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_sub_nhdsGE.mono_right nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hL ↦ sub_pos.mpr hL⟩

private theorem summable_tail_ite_le (σ : ι → ℝ) {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j)
    (ha_sum : Summable a) (β : ℝ) :
    Summable fun j ↦ if σ j ^ 2 ≤ β then a j else 0 :=
  ha_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> simp [ha j])
    fun j ↦ by split_ifs <;> simp [ha j]

omit [CompleteSpace X] in
private theorem hasSum_norm_sq_orthonormal_series {v : ι → X} (hv : Orthonormal ℝ v)
    (c : ι → ℝ) {x : X} (hsum : HasSum (fun j ↦ c j • v j) x) :
    HasSum (fun j ↦ c j ^ 2) (‖x‖ ^ 2) := by
  have horth : Pairwise fun i j ↦ ⟪c i • v i, c j • v j⟫_ℝ = 0 := fun i j hij ↦ by
    simp [real_inner_smul_left, real_inner_smul_right, hv.inner_eq_zero hij]
  refine (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth hsum).congr_fun fun j ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, hv.norm_eq_one j, mul_one, sq_abs]

end PrivateHelpers

section AffineOptimality

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Optimal weights `diagAffineWeightOpt σ L` are uniformly bounded above in absolute value. -/
theorem bddAbove_abs_diagAffineWeightOpt {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (L : ℝ) :
    BddAbove (Set.range fun j ↦ |diagAffineWeightOpt σ L j|) := by
  obtain ⟨M, hM⟩ := h.bddAbove_abs_singularValue_sq
  refine ⟨1 + max M 0 + |L|, ?_⟩
  rintro _ ⟨j, rfl⟩
  dsimp only
  rw [diagAffineWeightOpt_apply]
  have hsq : σ j ^ 2 ≤ max M 0 := by
    have h0 := hM ⟨j, rfl⟩
    dsimp only at h0
    rw [abs_of_nonneg (sq_nonneg _)] at h0
    exact h0.trans (le_max_left M 0)
  have hsub : |1 - σ j ^ 2| ≤ 1 + max M 0 := by
    calc
      |1 - σ j ^ 2| ≤ |1| + |σ j ^ 2| := abs_sub _ _
      _ = 1 + σ j ^ 2 := by rw [abs_one, abs_of_nonneg (sq_nonneg _)]
      _ ≤ 1 + max M 0 := by linarith
  rcases le_total (1 - σ j ^ 2) L with hle | hle
  · rw [min_eq_left hle]
    exact hsub.trans (le_add_of_nonneg_right (abs_nonneg L))
  · rw [min_eq_right hle]
    linarith [le_abs_self L, le_max_right M 0]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Under `‖Atilde‖ ≤ 1` and `0 ≤ L`, `|diagAffineWeightOpt σ L j| ≤ L` for all `j`. -/
theorem abs_diagAffineWeightOpt_le {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L) (j : ι) :
    |diagAffineWeightOpt σ L j| ≤ L := by
  rw [diagAffineWeightOpt_apply]
  have h1 : 0 ≤ 1 - σ j ^ 2 := sub_nonneg.mpr (h.singularValue_sq_le_one hnorm j)
  rw [abs_of_nonneg (le_min h1 hL)]
  exact min_le_right _ _

omit [CompleteSpace Y] in
/-- Under `‖Atilde‖ ≤ 1` and `0 ≤ L`, the optimal affine diagonal network is `L`-Lipschitz. -/
theorem lipschitzWith_diagAffineOpt {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L) (b : X) :
    LipschitzWith L.toNNReal
      (fun x ↦ orthonormalDiagOp h.orthonormal_right
        (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L) x + b) := by
  rw [lipschitzWith_diagAffine_iff]
  intro j
  rw [Real.coe_toNNReal L hL]
  exact abs_diagAffineWeightOpt_le h hnorm hL j

private theorem hasSum_norm_sq_diagAffine_res {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) {b : X}
    (hb : b ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure) (x : X) :
    HasSum (fun j ↦ ((1 - w j - σ j ^ 2) * ⟪x, v j⟫_ℝ - ⟪b, v j⟫_ℝ) ^ 2)
      (‖iResNetPhi (fun z ↦ orthonormalDiagOp h.orthonormal_right w hw z + b) x -
          gramOp Atilde x‖ ^ 2 -
        ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection x‖ ^ 2) := by
  let K := (Submodule.span ℝ (Set.range v)).topologicalClosure
  let W := orthonormalDiagOp h.orthonormal_right w hw
  let r : X := K.starProjection x - W x - b - gramOp Atilde x
  have hK_orth : Kᗮ = LinearMap.ker (Atilde : X →ₗ[ℝ] Y) := by
    dsimp only [K]
    rw [← h.orthogonal_span_right,
      ← Submodule.orthogonal_orthogonal_eq_closure (Submodule.span ℝ (Set.range v)),
      Submodule.triorthogonal_eq_orthogonal]
  have hWx_mem : W x ∈ K :=
    (mem_closure_span_iff_hasSum h.orthonormal_right _).mpr
      ⟨fun j ↦ w j * ⟪x, v j⟫_ℝ, hasSum_orthonormalDiagOp _ w hw x⟩
  have hAx_mem : gramOp Atilde x ∈ K :=
    (mem_closure_span_iff_hasSum h.orthonormal_right _).mpr
      ⟨fun j ↦ σ j ^ 2 * ⟪x, v j⟫_ℝ, gramOp_def Atilde ▸ h.hasSum_gram_apply x⟩
  have hr_mem : r ∈ K :=
    K.sub_mem (K.sub_mem (K.sub_mem (K.starProjection_apply_mem x) hWx_mem) hb) hAx_mem
  have hproj_mem : (LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection x ∈ Kᗮ := by
    rw [hK_orth]
    exact Submodule.starProjection_apply_mem _ x
  have hsplit :
      iResNetPhi (fun z ↦ W z + b) x - gramOp Atilde x =
        (LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection x + r := by
    have hproj_eq :
        (LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection x = Kᗮ.starProjection x := by
      simp only [hK_orth]
    have hK_eq :
        (LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection x + K.starProjection x = x := by
      rw [hproj_eq, K.starProjection_orthogonal_val]
      abel
    rw [iResNetPhi_apply]
    dsimp only [r]
    nth_rw 1 [← hK_eq]
    abel
  have hinner0 : ⟪(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection x, r⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hproj_mem r hr_mem
  have hpyth :
      ‖iResNetPhi (fun z ↦ W z + b) x - gramOp Atilde x‖ ^ 2 =
        ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection x‖ ^ 2 + ‖r‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, hinner0]
    ring
  have hr_sub :
      ‖iResNetPhi (fun z ↦ W z + b) x - gramOp Atilde x‖ ^ 2 -
          ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection x‖ ^ 2 = ‖r‖ ^ 2 := by
    linarith
  rw [hr_sub]
  have hr_sum := hasSum_inner_sq_of_mem_closure_span h.orthonormal_right hr_mem
  refine hr_sum.congr_fun fun j ↦ ?_
  have hv_mem : v j ∈ K := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)
  have hr_coord : ⟪r, v j⟫_ℝ = (1 - w j - σ j ^ 2) * ⟪x, v j⟫_ℝ - ⟪b, v j⟫_ℝ := by
    dsimp only [r]
    rw [inner_sub_left, inner_sub_left, inner_sub_left,
      K.inner_starProjection_left_eq_right x (v j), K.starProjection_eq_self_iff.mpr hv_mem,
      inner_orthonormalDiagOp, inner_gramOp_right h]
    ring
  rw [hr_coord]

private theorem finset_sum_sq_sub_mean {N : ℕ} [NeZero N] (a : Fin N → ℝ) (α β : ℝ) :
    let μ := (N : ℝ)⁻¹ * ∑ i : Fin N, a i
    ∑ i : Fin N, (α * a i - β) ^ 2 =
      α ^ 2 * (∑ i : Fin N, (a i - μ) ^ 2) + (N : ℝ) * (α * μ - β) ^ 2 := by
  intro μ
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmean : ∑ i : Fin N, (a i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp only [μ]
    field_simp [hN_ne]
    ring
  calc
    ∑ i : Fin N, (α * a i - β) ^ 2
      = ∑ i : Fin N, (α ^ 2 * (a i - μ) ^ 2 + 2 * α * (α * μ - β) * (a i - μ) +
          (α * μ - β) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = α ^ 2 * ∑ i : Fin N, (a i - μ) ^ 2 +
          2 * α * (α * μ - β) * ∑ i : Fin N, (a i - μ) +
          (N : ℝ) * (α * μ - β) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = α ^ 2 * ∑ i : Fin N, (a i - μ) ^ 2 + (N : ℝ) * (α * μ - β) ^ 2 := by
        rw [hmean, mul_zero, add_zero]

private theorem one_sub_diagAffineWeightOpt_eq (σ L : ℝ) :
    1 - min (1 - σ ^ 2) L - σ ^ 2 = max 0 (1 - L - σ ^ 2) := by
  rcases le_total (1 - σ ^ 2) L with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith)]

private theorem sq_sub_diagAffineWeightOpt_le (t : ℝ) {L w : ℝ} (hw : w ≤ L) :
    (t - min t L) ^ 2 ≤ (t - w) ^ 2 ∧ ((t - w) ^ 2 ≤ (t - min t L) ^ 2 → w = min t L) := by
  rcases le_total t L with htL | hLt
  · rw [min_eq_left htL, sub_self, zero_pow two_ne_zero]
    exact ⟨sq_nonneg _, fun hle ↦ by
      have h0 : t - w = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      linarith⟩
  · rw [min_eq_right hLt]
    have hpos : 0 ≤ t - L := sub_nonneg.mpr hLt
    have hle : t - L ≤ t - w := sub_le_sub_left hw t
    refine ⟨pow_le_pow_left₀ hpos hle 2, fun hsq ↦ ?_⟩
    have hle' : t - w ≤ t - L :=
      (pow_le_pow_iff_left₀ (hpos.trans hle) hpos two_ne_zero).mp hsq
    linarith

private theorem diagAffine_approxTrainingLoss_hasSum {N : ℕ} [NeZero N]
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ)
    (xData : Fin N → X) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)) {b : X}
    (hb : b ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure) :
    let μ := datasetMeanCoord xData v
    let var : ι → ℝ := fun j ↦ ∑ i : Fin N, (⟪xData i, v j⟫_ℝ - μ j) ^ 2
    let kerTerm : ℝ :=
      ∑ i : Fin N, ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection (xData i)‖ ^ 2
    HasSum
      (fun j ↦ (1 - w j - σ j ^ 2) ^ 2 * var j +
        (N : ℝ) * ((1 - w j - σ j ^ 2) * μ j - ⟪b, v j⟫_ℝ) ^ 2)
      ((N : ℝ) * approxTrainingLoss Atilde
          (fun x ↦ orthonormalDiagOp h.orthonormal_right w hw x + b) xData -
        kerTerm) := by
  intro μ var kerTerm
  have hsum_i : ∀ i : Fin N,
      HasSum (fun j ↦ ((1 - w j - σ j ^ 2) * ⟪xData i, v j⟫_ℝ - ⟪b, v j⟫_ℝ) ^ 2)
        (‖iResNetPhi (fun z ↦ orthonormalDiagOp h.orthonormal_right w hw z + b)
            (xData i) - gramOp Atilde (xData i)‖ ^ 2 -
          ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection (xData i)‖ ^ 2) :=
    fun i ↦ hasSum_norm_sq_diagAffine_res h w hw hb (xData i)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have htot_eq :
      (∑ i : Fin N,
          (‖iResNetPhi
              (fun z ↦ orthonormalDiagOp h.orthonormal_right w hw z + b)
              (xData i) - gramOp Atilde (xData i)‖ ^ 2 -
            ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection (xData i)‖ ^ 2)) =
        (N : ℝ) * approxTrainingLoss Atilde
            (fun x ↦ orthonormalDiagOp h.orthonormal_right w hw x + b) xData -
          kerTerm := by
    rw [Finset.sum_sub_distrib, approxTrainingLoss_def, mul_inv_cancel_left₀ hN_ne]
  rw [← htot_eq]
  refine (hasSum_sum fun i _ ↦ hsum_i i).congr_fun fun j ↦ ?_
  exact (finset_sum_sq_sub_mean (fun i ↦ ⟪xData i, v j⟫_ℝ) (1 - w j - σ j ^ 2) ⟪b, v j⟫_ℝ).symm

/-- Optimal affine diagonal training: under `‖Atilde‖ ≤ 1`, `L ∈ [0, 1)`, `N ≠ 0`, and
non-constant coordinate samples `∀ j, ∃ i, ⟪xData i, v j⟫_ℝ ≠ datasetMeanCoord xData v j`,
`(WOpt, bOpt)` with `w_j = min (1 - σ_j^2) L` and `b_j = max 0 (1 - L - σ_j^2) * μ_j` is the
unique global minimizer of `approxTrainingLoss Atilde (fun x ↦ W x + b) xData` over
`IsDiagAffineParam h.orthonormal_right` subject to `LipschitzWith L.toNNReal`. -/
theorem isMinOn_and_unique_diagAffine_approxTrainingLoss {N : ℕ} [NeZero N]
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1)
    (xData : Fin N → X)
    (hdata : ∀ j, ∃ i : Fin N, ⟪xData i, v j⟫_ℝ ≠ datasetMeanCoord xData v j) :
    let WOpt := orthonormalDiagOp h.orthonormal_right
      (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L)
    let bOpt := diagAffineBiasVec v σ L (datasetMeanCoord xData v)
    let C : Set ((X →L[ℝ] X) × X) :=
      {p | IsDiagAffineParam h.orthonormal_right p.1 p.2 ∧
        LipschitzWith L.toNNReal (fun x ↦ p.1 x + p.2)}
    (WOpt, bOpt) ∈ C ∧
      IsMinOn (fun p ↦ approxTrainingLoss Atilde (fun x ↦ p.1 x + p.2) xData) C (WOpt, bOpt) ∧
      ∀ p ∈ C,
        approxTrainingLoss Atilde (fun x ↦ p.1 x + p.2) xData ≤
          approxTrainingLoss Atilde (fun x ↦ WOpt x + bOpt) xData → p = (WOpt, bOpt) := by
  classical
  intro WOpt bOpt C
  let μ := datasetMeanCoord xData v
  have hμ_sum : Summable fun j ↦ μ j ^ 2 :=
    summable_datasetMeanCoord_sq xData h.orthonormal_right
  have hbOpt_mem : bOpt ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
    diagAffineBiasVec_mem_closure_span v σ L μ
  have hOpt_mem : (WOpt, bOpt) ∈ C :=
    ⟨⟨⟨diagAffineWeightOpt σ L, bddAbove_abs_diagAffineWeightOpt h L, rfl⟩, hbOpt_mem⟩,
      lipschitzWith_diagAffineOpt h hnorm hL.1 bOpt⟩
  let kerTerm : ℝ :=
    ∑ i : Fin N, ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection (xData i)‖ ^ 2
  let var : ι → ℝ := fun j ↦ ∑ i : Fin N, (⟪xData i, v j⟫_ℝ - μ j) ^ 2
  have hvar_pos : ∀ j, 0 < var j := fun j ↦ by
    obtain ⟨i₀, hi₀⟩ := hdata j
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩
  have hOpt_hasSum :
      HasSum (fun j ↦ (1 - diagAffineWeightOpt σ L j - σ j ^ 2) ^ 2 * var j)
        ((N : ℝ) * approxTrainingLoss Atilde (fun x ↦ WOpt x + bOpt) xData - kerTerm) := by
    refine (diagAffine_approxTrainingLoss_hasSum h xData (diagAffineWeightOpt σ L)
      (bddAbove_abs_diagAffineWeightOpt h L) hbOpt_mem).congr_fun fun j ↦ ?_
    rw [inner_diagAffineBiasVec h.orthonormal_right σ L hμ_sum j, diagAffineBiasCoordOpt_apply,
      diagAffineWeightOpt_apply, one_sub_diagAffineWeightOpt_eq, sub_self, zero_pow two_ne_zero,
      mul_zero, add_zero]
  have hterm_le : ∀ (w : ι → ℝ) (hwL : ∀ j, |w j| ≤ L) (b : X) (j : ι),
      (1 - diagAffineWeightOpt σ L j - σ j ^ 2) ^ 2 * var j ≤
        (1 - w j - σ j ^ 2) ^ 2 * var j +
          (N : ℝ) * ((1 - w j - σ j ^ 2) * μ j - ⟪b, v j⟫_ℝ) ^ 2 := by
    intro w hwL b j
    have hsq := (sq_sub_diagAffineWeightOpt_le (1 - σ j ^ 2) ((le_abs_self (w j)).trans (hwL j))).1
    have h1 : (1 - diagAffineWeightOpt σ L j - σ j ^ 2) ^ 2 * var j ≤
        (1 - w j - σ j ^ 2) ^ 2 * var j := by
      rw [show (1 - diagAffineWeightOpt σ L j - σ j ^ 2) =
          (1 - σ j ^ 2) - min (1 - σ j ^ 2) L from by rw [diagAffineWeightOpt_apply]; ring,
        show (1 - w j - σ j ^ 2) = (1 - σ j ^ 2) - w j from by ring]
      exact mul_le_mul_of_nonneg_right hsq (hvar_pos j).le
    exact le_add_of_le_of_nonneg h1 (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hmin : IsMinOn (fun p ↦ approxTrainingLoss Atilde (fun x ↦ p.1 x + p.2) xData)
      C (WOpt, bOpt) := by
    rintro ⟨W, b⟩ ⟨⟨⟨w, hw, rfl⟩, hb⟩, hLip⟩
    have hwL : ∀ j, |w j| ≤ L := by
      simpa only [Real.coe_toNNReal L hL.1] using
        (lipschitzWith_diagAffine_iff h.orthonormal_right w hw b L.toNNReal).mp hLip
    have hle_sum := hasSum_le (hterm_le w hwL b) hOpt_hasSum
      (diagAffine_approxTrainingLoss_hasSum h xData w hw hb)
    exact le_of_mul_le_mul_left (by linarith) hN_pos
  refine ⟨hOpt_mem, hmin, ?_⟩
  rintro ⟨W, b⟩ ⟨⟨⟨w, hw, rfl⟩, hb⟩, hLip⟩ hle
  have hwL : ∀ j, |w j| ≤ L := by
    simpa only [Real.coe_toNNReal L hL.1] using
      (lipschitzWith_diagAffine_iff h.orthonormal_right w hw b L.toNNReal).mp hLip
  have hp_hasSum := diagAffine_approxTrainingLoss_hasSum h xData w hw hb
  have hsub_sum := hp_hasSum.summable.sub hOpt_hasSum.summable
  have hdiff_zero :
      ∑' j, ((1 - w j - σ j ^ 2) ^ 2 * var j +
          (N : ℝ) * ((1 - w j - σ j ^ 2) * μ j - ⟪b, v j⟫_ℝ) ^ 2 -
          (1 - diagAffineWeightOpt σ L j - σ j ^ 2) ^ 2 * var j) = 0 := by
    rw [hp_hasSum.summable.tsum_sub hOpt_hasSum.summable]
    have hsum_le :
        ∑' j, (1 - diagAffineWeightOpt σ L j - σ j ^ 2) ^ 2 * var j ≤
          ∑' j, ((1 - w j - σ j ^ 2) ^ 2 * var j +
            (N : ℝ) * ((1 - w j - σ j ^ 2) * μ j - ⟪b, v j⟫_ℝ) ^ 2) :=
      hOpt_hasSum.summable.tsum_le_tsum (hterm_le w hwL b) hp_hasSum.summable
    rw [hOpt_hasSum.tsum_eq, hp_hasSum.tsum_eq] at hsum_le ⊢
    nlinarith
  have heq_j : ∀ j,
      (1 - w j - σ j ^ 2) ^ 2 * var j +
          (N : ℝ) * ((1 - w j - σ j ^ 2) * μ j - ⟪b, v j⟫_ℝ) ^ 2 -
          (1 - diagAffineWeightOpt σ L j - σ j ^ 2) ^ 2 * var j = 0 := fun j ↦
    le_antisymm
      ((hsub_sum.le_tsum j fun k _ ↦ sub_nonneg.mpr (hterm_le w hwL b k)).trans_eq hdiff_zero)
      (sub_nonneg.mpr (hterm_le w hwL b j))
  have hw_eq : ∀ j, w j = diagAffineWeightOpt σ L j := fun j ↦ by
    have h0 := heq_j j
    have hb_nn : 0 ≤ (N : ℝ) * ((1 - w j - σ j ^ 2) * μ j - ⟪b, v j⟫_ℝ) ^ 2 :=
      mul_nonneg hN_pos.le (sq_nonneg _)
    have hle2 : (1 - w j - σ j ^ 2) ^ 2 ≤ (1 - diagAffineWeightOpt σ L j - σ j ^ 2) ^ 2 :=
      le_of_mul_le_mul_right (by linarith) (hvar_pos j)
    rw [show (1 - w j - σ j ^ 2) = (1 - σ j ^ 2) - w j from by ring,
      show (1 - diagAffineWeightOpt σ L j - σ j ^ 2) =
        (1 - σ j ^ 2) - min (1 - σ j ^ 2) L from by rw [diagAffineWeightOpt_apply]; ring] at hle2
    exact (sq_sub_diagAffineWeightOpt_le (1 - σ j ^ 2) ((le_abs_self (w j)).trans (hwL j))).2 hle2
  have hb_eq : ∀ j, ⟪b, v j⟫_ℝ = ⟪bOpt, v j⟫_ℝ := fun j ↦ by
    have h0 := heq_j j
    rw [hw_eq j] at h0
    have hb0 : (N : ℝ) * ((1 - diagAffineWeightOpt σ L j - σ j ^ 2) * μ j - ⟪b, v j⟫_ℝ) ^ 2 =
        0 := by linarith
    rw [mul_eq_zero, or_iff_right hN_pos.ne', sq_eq_zero_iff, sub_eq_zero] at hb0
    rw [inner_diagAffineBiasVec h.orthonormal_right σ L hμ_sum j, diagAffineBiasCoordOpt_apply,
      ← hb0, diagAffineWeightOpt_apply, one_sub_diagAffineWeightOpt_eq]
  ext x
  · rw [orthonormalDiagOp_congr h.orthonormal_right hw
      (bddAbove_abs_diagAffineWeightOpt h L) hw_eq]
  · exact eq_of_mem_orthogonal_ker_of_inner_eq h (h.closure_span_right_eq_orthogonal_ker ▸ hb)
      (h.closure_span_right_eq_orthogonal_ker ▸ hbOpt_mem) hb_eq

/-- Identification of the optimal affine diagonal iResNet reconstruction with the squared soft
TSVD spectral filter with bias `spectralFilterWithBias bhat_L h squaredSoftTSVDFilter y`. -/
theorem iResNetReconstruct_diagAffine_eq_spectralFilterWithBias
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1)
    {μ : ι → ℝ} (hμ : Summable fun j ↦ μ j ^ 2) (y : Y) :
    let WOpt := orthonormalDiagOp h.orthonormal_right
      (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L)
    let bOpt := diagAffineBiasVec v σ L μ
    let bhat := diagAffineReconstructBiasVec v σ L μ
    iResNetReconstruct Atilde (fun x ↦ WOpt x + bOpt) (Real.toNNReal_lt_one.mpr hL.2)
        (lipschitzWith_diagAffineOpt h hnorm hL.1 bOpt) y =
      spectralFilterWithBias bhat h (squaredSoftTSVDFilter L)
        (h.bddAbove_abs_mul_singularValue
          (h.isPiecewiseContinuousOn_bddAbove_abs
            (squaredSoftTSVDFilter_isPiecewiseContinuousOn Atilde hL))) y := by
  intro WOpt bOpt bhat
  let xbar := iResNetReconstruct Atilde (fun x ↦ WOpt x + bOpt) (Real.toNNReal_lt_one.mpr hL.2)
    (lipschitzWith_diagAffineOpt h hnorm hL.1 bOpt) y
  let hr := h.bddAbove_abs_mul_singularValue
    (h.isPiecewiseContinuousOn_bddAbove_abs
      (squaredSoftTSVDFilter_isPiecewiseContinuousOn Atilde hL))
  let xrhs := spectralFilterWithBias bhat h (squaredSoftTSVDFilter L) hr y
  have hxbar_eq : iResNetPhi (fun x ↦ WOpt x + bOpt) xbar = Atilde.adjoint y :=
    iResNetPhi_iResNetInv _ _ _ _
  have hbOpt_orth : bOpt ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ :=
    h.closure_span_right_eq_orthogonal_ker ▸ diagAffineBiasVec_mem_closure_span v σ L μ
  have hxbar_orth : xbar ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    have hk_orth : k ∈ (Submodule.span ℝ (Set.range v))ᗮ :=
      h.orthogonal_span_right.symm ▸ hk
    have hWk : WOpt k = 0 := orthonormalDiagOp_apply_mem_orthogonal
      h.orthonormal_right _ _ hk_orth
    have hW_k : ⟪WOpt xbar, k⟫_ℝ = 0 := by
      dsimp only [WOpt]
      rw [← orthonormalDiagOp_adjoint h.orthonormal_right, adjoint_inner_left]
      dsimp only [WOpt] at hWk
      rw [hWk, inner_zero_right]
    have hb_k : ⟪bOpt, k⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hbOpt_orth k hk
    have hadj_k : ⟪Atilde.adjoint y, k⟫_ℝ = 0 := by
      have hAk : Atilde k = 0 := hk
      rw [adjoint_inner_left, hAk, inner_zero_right]
    have hid := congrArg (fun z ↦ ⟪z, k⟫_ℝ) hxbar_eq
    rw [iResNetPhi_apply, inner_sub_left, inner_add_left, hW_k, hb_k, add_zero, sub_zero,
      hadj_k] at hid
    rw [real_inner_comm]
    exact hid
  have hxrhs_orth : xrhs ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
    rw [← h.closure_span_right_eq_orthogonal_ker]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (diagAffineBiasVec_mem_closure_span v σ L μ))
      ?_
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (hasSum_spectralFilterOp h _ hr y) ?_
    exact Eventually.of_forall fun s ↦ Submodule.le_topologicalClosure _ <|
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine eq_of_mem_orthogonal_ker_of_inner_eq h hxbar_orth hxrhs_orth fun j ↦ ?_
  have h1w : 1 - diagAffineWeightOpt σ L j = max (σ j ^ 2) (1 - L) := by
    rw [diagAffineWeightOpt_apply]
    rcases le_total (1 - σ j ^ 2) L with hle | hle
    · rw [min_eq_left hle, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right hle, max_eq_right (by linarith)]
  have hden_pos : 0 < max (σ j ^ 2) (1 - L) :=
    (sub_pos.mpr hL.2).trans_le (le_max_right _ _)
  have hxbar_j : max (σ j ^ 2) (1 - L) * ⟪xbar, v j⟫_ℝ =
      σ j * ⟪y, u j⟫_ℝ + diagAffineBiasCoordOpt σ L μ j := by
    have hid := congrArg (fun z ↦ ⟪z, v j⟫_ℝ) hxbar_eq
    rw [iResNetPhi_apply, inner_sub_left, inner_add_left, inner_orthonormalDiagOp,
      inner_diagAffineBiasVec h.orthonormal_right σ L hμ j,
      inner_adjoint_right h] at hid
    rw [← h1w]
    linarith
  have hxbar_coord : ⟪xbar, v j⟫_ℝ =
      squaredSoftTSVDFilter L (σ j ^ 2) * σ j * ⟪y, u j⟫_ℝ +
        (1 - L)⁻¹ * diagAffineBiasCoordOpt σ L μ j := by
    have hmul := congrArg (fun t ↦ (max (σ j ^ 2) (1 - L))⁻¹ * t) hxbar_j
    rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul, mul_add] at hmul
    rw [hmul, squaredSoftTSVDFilter_apply, mul_assoc]
    congr 1
    rw [diagAffineBiasCoordOpt_apply]
    by_cases hlt : σ j ^ 2 < 1 - L
    · rw [max_eq_right hlt.le]
    · have hge : 1 - L - σ j ^ 2 ≤ 0 := sub_nonpos.mpr (not_lt.mp hlt)
      simp [max_eq_left hge]
  have hxrhs_coord : ⟪xrhs, v j⟫_ℝ =
      squaredSoftTSVDFilter L (σ j ^ 2) * σ j * ⟪y, u j⟫_ℝ +
        (1 - L)⁻¹ * diagAffineBiasCoordOpt σ L μ j := by
    dsimp only [xrhs, bhat]
    rw [spectralFilterWithBias_apply, inner_add_left, diagAffineReconstructBiasVec_def,
      real_inner_smul_left, inner_diagAffineBiasVec h.orthonormal_right σ L hμ j,
      spectralFilterOp_def, inner_spectralDiagOp, add_comm]
  exact hxbar_coord.trans hxrhs_coord.symm

end AffineOptimality

section FilterConvergence

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Condition (i) of filter regularization for `squaredSoftTSVDFilter`: for every `s > 0`,
`squaredSoftTSVDFilter L s → s⁻¹` as `L → 1⁻`. -/
theorem tendsto_squaredSoftTSVDFilter {s : ℝ} (hs : 0 < s) :
    Tendsto (fun L ↦ squaredSoftTSVDFilter L s) (𝓝[<] 1) (𝓝 s⁻¹) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1 hs)] with L hL
  rw [squaredSoftTSVDFilter_apply, max_eq_left (by linarith [hL.1])]

/-- Condition (ii) of filter regularization for `squaredSoftTSVDFilter` with uniform constant
`C = 1`: for every `L < 1` and `s : ℝ`, `s * |squaredSoftTSVDFilter L s| ≤ 1`. -/
theorem mul_abs_squaredSoftTSVDFilter_le_one {L : ℝ} (hL : L < 1) (s : ℝ) :
    s * |squaredSoftTSVDFilter L s| ≤ 1 := by
  have hden : 0 < max s (1 - L) := (sub_pos.mpr hL).trans_le (le_max_right _ _)
  rw [squaredSoftTSVDFilter_apply, abs_of_pos (inv_pos.mpr hden), ← div_eq_mul_inv,
    div_le_one hden]
  exact le_max_left s (1 - L)

/-- Condition (iii) of filter regularization for the squared soft TSVD bias:
`‖diagAffineReconstructBiasVec v σ L μ‖ → 0` as `L → 1⁻` whenever `(σ_j)` is strictly positive,
`v` is orthonormal, and `μ` is square-summable. -/
theorem tendsto_norm_diagAffineReconstructBiasVec {v : ι → X} (hv : Orthonormal ℝ v)
    (σ : ι → ℝ) (hσ : ∀ j, 0 < σ j) {μ : ι → ℝ} (hμ : Summable fun j ↦ μ j ^ 2) :
    Tendsto (fun L ↦ ‖diagAffineReconstructBiasVec v σ L μ‖) (𝓝[<] 1) (𝓝 0) := by
  have htail_sq :
      Tendsto (fun L : ℝ ↦ ∑' j, if σ j ^ 2 ≤ 1 - L then μ j ^ 2 else 0) (𝓝[<] 1) (𝓝 0) :=
    (Real.tendsto_tsum_tail_nhdsWithin_zero σ (fun j ↦ μ j ^ 2) hσ
      (fun _ ↦ sq_nonneg _) hμ).comp tendsto_one_sub_nhdsGE
  have hnorm_sq : Tendsto (fun L ↦ ‖diagAffineReconstructBiasVec v σ L μ‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ htail_sq
    filter_upwards [eventually_nhdsWithin_of_forall fun _ hL ↦ hL] with L (hL : L < 1)
    have hsq := hasSum_norm_sq_orthonormal_series hv _
      (hasSum_diagAffineReconstructBiasVec hv σ L hμ)
    have htail_sum := summable_tail_ite_le σ (fun _ ↦ sq_nonneg _) hμ (1 - L)
    refine hasSum_le (fun j ↦ ?_) hsq (htail_sum.hasSum)
    by_cases hlt : σ j ^ 2 < 1 - L
    · simp only [hlt, ↓reduceIte, hlt.le]
      have hpos : 0 < 1 - L := sub_pos.mpr hL
      have hfac : ((1 - L - σ j ^ 2) / (1 - L)) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ (1 - L - σ j ^ 2) / (1 - L) :=
          div_nonneg (sub_nonneg.mpr hlt.le) hpos.le
        have h1 : (1 - L - σ j ^ 2) / (1 - L) ≤ 1 :=
          (div_le_one hpos).mpr (sub_le_self _ (sq_nonneg _))
        nlinarith
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hfac
    · simp only [hlt, ↓reduceIte, zero_pow two_ne_zero]
      split_ifs <;> simp [sq_nonneg]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Convergence of the optimal affine linear diagonal iResNet reconstruction as `δ → 0⁺` via
piecewise-continuous spectral filter theory. -/
theorem tendsto_iResNetReconstruct_diagAffine_via_filter
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1)
    {μ : ι → ℝ} (hμ : Summable fun j ↦ μ j ^ 2)
    {x : X} (hx : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    {yd : ℝ → Y} (hyd : ∀ δ > 0, ‖yd δ - Atilde x‖ ≤ δ)
    {L : ℝ → ℝ} (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1)
    (hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hL_param : Tendsto
      (fun δ ↦ δ * Real.sqrt (⨆ i, |squaredSoftTSVDFilter (L δ) (σ i ^ 2)|)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun δ ↦ if hδ : 0 < δ then
        iResNetReconstruct Atilde
          (fun z ↦ orthonormalDiagOp h.orthonormal_right
            (diagAffineWeightOpt σ (L δ)) (bddAbove_abs_diagAffineWeightOpt h (L δ)) z +
            diagAffineBiasVec v σ (L δ) μ)
          (Real.toNNReal_lt_one.mpr (hL_mem δ hδ).2)
          (lipschitzWith_diagAffineOpt h hnorm (hL_mem δ hδ).1 _) (yd δ)
      else x)
      (𝓝[>] 0) (𝓝 x) := by
  have hspec := h.tendsto_spectralFilterWithBias_of_piecewiseContinuous squaredSoftTSVDFilter
    (fun M ↦ diagAffineReconstructBiasVec v σ M μ)
    (fun M hM ↦ squaredSoftTSVDFilter_isPiecewiseContinuousOn Atilde hM)
    (fun j ↦ tendsto_squaredSoftTSVDFilter (sq_pos_of_pos (h.singularValue_pos j)))
    zero_le_one
    (fun M hM j ↦ mul_abs_squaredSoftTSVDFilter_le_one hM.2 (σ j ^ 2))
    (tendsto_norm_diagAffineReconstructBiasVec h.orthonormal_right σ h.singularValue_pos hμ)
    hx hyd hL_mem hL_lim hL_param
  refine hspec.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_forall fun _ hδ ↦ hδ] with δ (hδ : 0 < δ)
  simp only [dite_eq_left hδ]
  exact (iResNetReconstruct_diagAffine_eq_spectralFilterWithBias h
    hnorm (hL_mem δ hδ) hμ (yd δ)).symm

end FilterConvergence

section LocalApproxAffine

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Equivalence between the `=O[𝓝[>] 0]` tail-sum condition and the explicit threshold form
`∃ βbar ∈ Set.Ioc 0 1, ∃ C ≥ 0, ∀ β ∈ Set.Ioo 0 βbar, ...`. -/
theorem tailSum_isBigO_nhdsGT_iff (σ a : ι → ℝ) (ha : ∀ j, 0 ≤ a j) (ψ : ℝ → ℝ) :
    (fun β : ℝ ↦ ∑' j, if σ j ^ 2 ≤ β then a j else 0) =O[𝓝[>] 0] (fun β ↦ ψ β ^ 2) ↔
      ∃ βbar ∈ Set.Ioc (0 : ℝ) 1, ∃ C ≥ 0, ∀ β ∈ Set.Ioo 0 βbar,
        (∑' j, if σ j ^ 2 ≤ β then a j else 0) ≤ C * ψ β ^ 2 := by
  constructor
  · intro hO
    obtain ⟨C, hC⟩ := hO.bound
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
    obtain ⟨δ, hδ_pos, hδ⟩ := hC
    refine ⟨min δ 1, ⟨lt_min hδ_pos zero_lt_one, min_le_right _ _⟩, max C 0,
      le_max_right C 0, fun β hβ ↦ ?_⟩
    have hβ_dist : dist β 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hβ.1]
      exact hβ.2.trans_le (min_le_left δ 1)
    have hbound := hδ hβ_dist (Set.mem_Ioi.mpr hβ.1)
    have hT_nn : 0 ≤ ∑' j, if σ j ^ 2 ≤ β then a j else 0 :=
      tsum_nonneg fun j ↦ by split_ifs <;> simp [ha j]
    rw [Real.norm_eq_abs, abs_of_nonneg hT_nn, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
  · rintro ⟨βbar, hβbar, C, _, hC⟩
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Ioo_mem_nhdsGT hβbar.1] with β hβ
    have hT_nn : 0 ≤ ∑' j, if σ j ^ 2 ≤ β then a j else 0 :=
      tsum_nonneg fun j ↦ by split_ifs <;> simp [ha j]
    rw [Real.norm_eq_abs, abs_of_nonneg hT_nn, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hC β hβ

private theorem hasSum_max_zero_sub_sq_le_tail (σ a : ι → ℝ)
    (ha_sum : Summable (fun j ↦ a j ^ 2)) (L : ℝ) {M : ℝ}
    (hsum : HasSum (fun j ↦ (max 0 (1 - L - σ j ^ 2) * a j) ^ 2) M) :
    M ≤ (1 - L) ^ 2 * ∑' j, if σ j ^ 2 ≤ 1 - L then a j ^ 2 else 0 := by
  have htail := summable_tail_ite_le σ (fun _ ↦ sq_nonneg _) ha_sum (1 - L)
  refine hasSum_le (fun j ↦ ?_) hsum (htail.hasSum.mul_left ((1 - L) ^ 2))
  by_cases hj : σ j ^ 2 ≤ 1 - L
  · simp only [hj, ↓reduceIte, max_eq_right (sub_nonneg.mpr hj), mul_pow]
    have hle_1L : (1 - L - σ j ^ 2) ^ 2 ≤ (1 - L) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hj) (sub_le_self _ (sq_nonneg _)) 2
    exact mul_le_mul_of_nonneg_right hle_1L (sq_nonneg _)
  · have hneg : 1 - L - σ j ^ 2 ≤ 0 := sub_nonpos.mpr (not_le.mp hj).le
    simp [hj, max_eq_left hneg]

/-- Affine diagonal local approximation property: if `x† ∈ (ker Atilde)ᗮ` and the spectral tail
sum `∑_{σ_j^2 ≤ β} ⟪x†, v_j⟫^2` is `O(ψ(β)^2)` as `β → 0⁺` for an index function `ψ`, then
the optimal affine diagonal network satisfies `HasLocalApproxProperty Atilde` at `x†` for a
combined index function `ψtilde`. -/
theorem hasLocalApproxProperty_diagAffine_of_tailSum
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) {μ : ι → ℝ} (hμ : Summable fun j ↦ μ j ^ 2)
    {xdag : X} (hx : xdag ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    {ψ : ℝ → ℝ} (hψ : Real.IsIndexFunction ψ)
    (htail : (fun β : ℝ ↦ ∑' j, if σ j ^ 2 ≤ β then ⟪xdag, v j⟫_ℝ ^ 2 else 0) =O[𝓝[>] 0]
      (fun β ↦ ψ β ^ 2)) :
    ∃ ψtilde : ℝ → ℝ, HasLocalApproxProperty Atilde
      (fun L x ↦ orthonormalDiagOp h.orthonormal_right
        (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L) x +
        diagAffineBiasVec v σ L μ) ψtilde xdag := by
  classical
  obtain ⟨ψ₂, hψ₂, hdom₂⟩ := Real.exists_isIndexFunction_dominating_tailSum σ (fun j ↦ μ j ^ 2)
    h.singularValue_pos (fun _ ↦ sq_nonneg _) hμ
  let ψtilde : ℝ → ℝ := fun t ↦ max (ψ t) (ψ₂ t)
  have hψtilde : Real.IsIndexFunction ψtilde := hψ.max hψ₂
  obtain ⟨C₁, hC₁⟩ := htail.bound
  have hC₁_ev : ∀ᶠ L in 𝓝[<] 1,
      ∑' j, (if σ j ^ 2 ≤ 1 - L then ⟪xdag, v j⟫_ℝ ^ 2 else 0) ≤ max C₁ 0 * ψ (1 - L) ^ 2 := by
    filter_upwards [tendsto_one_sub_nhdsGT.eventually hC₁] with L hL
    have hnn : 0 ≤ ∑' j, if σ j ^ 2 ≤ 1 - L then ⟪xdag, v j⟫_ℝ ^ 2 else 0 :=
      tsum_nonneg fun j ↦ by split_ifs <;> simp [sq_nonneg]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hL
    exact hL.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (sq_nonneg _))
  have hx_mem : xdag ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
    h.closure_span_right_eq_orthogonal_ker.symm ▸ hx
  have hx_sum : Summable fun j ↦ ⟪xdag, v j⟫_ℝ ^ 2 :=
    (hasSum_inner_sq_of_mem_closure_span h.orthonormal_right hx_mem).summable
  have hproj0 : (LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection xdag = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (by simpa using hx)
  refine ⟨ψtilde, hψtilde, Asymptotics.IsBigO.of_bound (Real.sqrt (max C₁ 0) + 1) ?_⟩
  filter_upwards [hC₁_ev, eventually_nhdsWithin_of_forall fun _ hL ↦ hL] with L hL_tail (hL : L < 1)
  have h1L_pos : 0 < 1 - L := sub_pos.mpr hL
  let WOpt := orthonormalDiagOp h.orthonormal_right
    (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L)
  let bOpt := diagAffineBiasVec v σ L μ
  have hres_split :
      gramOp Atilde xdag - iResNetPhi (fun x ↦ WOpt x + bOpt) xdag =
        -(iResNetPhi (fun x ↦ WOpt x + 0) xdag - gramOp Atilde xdag) + bOpt := by
    rw [iResNetPhi_apply, iResNetPhi_apply, add_zero]
    abel
  have herr1_hasSum :
      HasSum (fun j ↦ (max 0 (1 - L - σ j ^ 2) * ⟪xdag, v j⟫_ℝ) ^ 2)
        (‖iResNetPhi (fun x ↦ WOpt x + 0) xdag - gramOp Atilde xdag‖ ^ 2) := by
    have h0 := hasSum_norm_sq_diagAffine_res h (diagAffineWeightOpt σ L)
      (bddAbove_abs_diagAffineWeightOpt h L) (Submodule.zero_mem _) xdag
    rw [hproj0, norm_zero, zero_pow two_ne_zero, sub_zero] at h0
    refine h0.congr_fun fun j ↦ ?_
    rw [inner_zero_left, sub_zero, diagAffineWeightOpt_apply, one_sub_diagAffineWeightOpt_eq]
  have herr1_sq :
      ‖iResNetPhi (fun x ↦ WOpt x + 0) xdag - gramOp Atilde xdag‖ ^ 2 ≤
        (Real.sqrt (max C₁ 0) * ((1 - L) * ψ (1 - L))) ^ 2 := by
    have hle_tail := hasSum_max_zero_sub_sq_le_tail σ (fun j ↦ ⟪xdag, v j⟫_ℝ) hx_sum L herr1_hasSum
    calc
      ‖iResNetPhi (fun x ↦ WOpt x + 0) xdag - gramOp Atilde xdag‖ ^ 2
        ≤ (1 - L) ^ 2 * ∑' j, if σ j ^ 2 ≤ 1 - L then ⟪xdag, v j⟫_ℝ ^ 2 else 0 := hle_tail
      _ ≤ (1 - L) ^ 2 * (max C₁ 0 * ψ (1 - L) ^ 2) :=
          mul_le_mul_of_nonneg_left hL_tail (sq_nonneg _)
      _ = (Real.sqrt (max C₁ 0) * ((1 - L) * ψ (1 - L))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_right C₁ 0)]
          ring
  have herr1_le :
      ‖iResNetPhi (fun x ↦ WOpt x + 0) xdag - gramOp Atilde xdag‖ ≤
        Real.sqrt (max C₁ 0) * ((1 - L) * ψ (1 - L)) :=
    (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg h1L_pos.le (hψ.nonneg h1L_pos.le)))
      two_ne_zero).mp herr1_sq
  have hb_hasSum : HasSum (fun j ↦ diagAffineBiasCoordOpt σ L μ j ^ 2) (‖bOpt‖ ^ 2) :=
    hasSum_norm_sq_orthonormal_series h.orthonormal_right _
      (hasSum_diagAffineBiasVec h.orthonormal_right σ L hμ)
  have hb_sq : ‖bOpt‖ ^ 2 ≤ ((1 - L) * ψ₂ (1 - L)) ^ 2 := by
    have hle_tail := hasSum_max_zero_sub_sq_le_tail σ μ hμ L
      (hb_hasSum.congr_fun fun j ↦ by rw [diagAffineBiasCoordOpt_apply])
    calc
      ‖bOpt‖ ^ 2 ≤ (1 - L) ^ 2 * ∑' j, if σ j ^ 2 ≤ 1 - L then μ j ^ 2 else 0 := hle_tail
      _ ≤ (1 - L) ^ 2 * ψ₂ (1 - L) ^ 2 :=
          mul_le_mul_of_nonneg_left (hdom₂ (1 - L) h1L_pos.le) (sq_nonneg _)
      _ = ((1 - L) * ψ₂ (1 - L)) ^ 2 := by rw [mul_pow]
  have hb_le : ‖bOpt‖ ≤ (1 - L) * ψ₂ (1 - L) :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg h1L_pos.le (hψ₂.nonneg h1L_pos.le))
      two_ne_zero).mp hb_sq
  have hpsi_pos : 0 ≤ (1 - L) * ψtilde (1 - L) :=
    mul_nonneg h1L_pos.le (hψtilde.nonneg h1L_pos.le)
  rw [Real.norm_eq_abs, abs_of_nonneg hpsi_pos, hres_split]
  calc
    ‖-(iResNetPhi (fun x ↦ WOpt x + 0) xdag - gramOp Atilde xdag) + bOpt‖
      ≤ ‖-(iResNetPhi (fun x ↦ WOpt x + 0) xdag - gramOp Atilde xdag)‖ + ‖bOpt‖ :=
        norm_add_le _ _
    _ = ‖iResNetPhi (fun x ↦ WOpt x + 0) xdag - gramOp Atilde xdag‖ + ‖bOpt‖ := by rw [norm_neg]
    _ ≤ Real.sqrt (max C₁ 0) * ((1 - L) * ψ (1 - L)) + (1 - L) * ψ₂ (1 - L) :=
        add_le_add herr1_le hb_le
    _ ≤ Real.sqrt (max C₁ 0) * ((1 - L) * ψtilde (1 - L)) + 1 * ((1 - L) * ψtilde (1 - L)) := by
        rw [one_mul]
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = (Real.sqrt (max C₁ 0) + 1) * ((1 - L) * ψtilde (1 - L)) := by ring

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Boundedness of `j ↦ |(σ j ^ 2) ^ μ|` for `0 ≤ μ`. -/
theorem bddAbove_abs_rpow_singularValue_sq {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {μ : ℝ} (hμ : 0 ≤ μ) :
    BddAbove (Set.range fun j ↦ |(σ j ^ 2) ^ μ|) := by
  refine ⟨(‖Atilde‖ ^ 2) ^ μ, ?_⟩
  rintro _ ⟨j, rfl⟩
  dsimp only
  rw [abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
  exact Real.rpow_le_rpow (sq_nonneg _)
    (pow_le_pow_left₀ (h.singularValue_nonneg j) (h.singularValue_le_opNorm j) 2) hμ

/-- Hölder source condition: any element `x† = (Atilde† ∘L Atilde)^μ w` (`0 < μ`, defined via
`orthonormalDiagOp`) satisfies the tail-sum bound with `ψ(β) = β^μ` and hence the affine
diagonal local approximation property. -/
theorem hasLocalApproxProperty_diagAffine_of_rpow_source
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) {ξ : ι → ℝ} (hξ : Summable fun j ↦ ξ j ^ 2)
    {μ : ℝ} (hμ : 0 < μ) (w : X) :
    let xdag := orthonormalDiagOp h.orthonormal_right
      (fun j ↦ (σ j ^ 2) ^ μ) (bddAbove_abs_rpow_singularValue_sq h hμ.le) w
    ((fun β : ℝ ↦ ∑' j, if σ j ^ 2 ≤ β then ⟪xdag, v j⟫_ℝ ^ 2 else 0) =O[𝓝[>] 0]
      (fun β ↦ (β ^ μ) ^ 2)) ∧
      ∃ ψtilde : ℝ → ℝ, HasLocalApproxProperty Atilde
        (fun L x ↦ orthonormalDiagOp h.orthonormal_right
          (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L) x +
          diagAffineBiasVec v σ L ξ) ψtilde xdag := by
  classical
  intro xdag
  have hxdag_orth : xdag ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
    rw [← h.closure_span_right_eq_orthogonal_ker,
      mem_closure_span_iff_hasSum h.orthonormal_right]
    exact ⟨fun j ↦ (σ j ^ 2) ^ μ * ⟪w, v j⟫_ℝ,
      hasSum_orthonormalDiagOp h.orthonormal_right _ _ w⟩
  have htail :
      (fun β : ℝ ↦ ∑' j, if σ j ^ 2 ≤ β then ⟪xdag, v j⟫_ℝ ^ 2 else 0) =O[𝓝[>] 0]
        (fun β ↦ (β ^ μ) ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (‖w‖ ^ 2) ?_
    filter_upwards [eventually_nhdsWithin_of_forall fun _ hβ ↦ hβ] with β (hβ : 0 < β)
    have hnn : 0 ≤ ∑' j, if σ j ^ 2 ≤ β then ⟪xdag, v j⟫_ℝ ^ 2 else 0 :=
      tsum_nonneg fun j ↦ by split_ifs <;> simp [sq_nonneg]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hw_sum : Summable fun j ↦ ⟪w, v j⟫_ℝ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
        h.orthonormal_right.inner_products_summable w
    have hxdag_sum : Summable fun j ↦ ⟪xdag, v j⟫_ℝ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
        h.orthonormal_right.inner_products_summable xdag
    have htail_sum := summable_tail_ite_le σ (fun _ ↦ sq_nonneg _) hxdag_sum β
    calc
      ∑' j, (if σ j ^ 2 ≤ β then ⟪xdag, v j⟫_ℝ ^ 2 else 0)
        ≤ ∑' j, (β ^ μ) ^ 2 * ⟪w, v j⟫_ℝ ^ 2 := by
          refine hasSum_le (fun j ↦ ?_) htail_sum.hasSum (hw_sum.mul_left ((β ^ μ) ^ 2)).hasSum
          by_cases hj : σ j ^ 2 ≤ β
          · simp only [hj, ↓reduceIte]
            rw [inner_orthonormalDiagOp, mul_pow]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (Real.rpow_nonneg (sq_nonneg _) _)
              (Real.rpow_le_rpow (sq_nonneg _) hj hμ.le) 2
          · simp only [hj, ↓reduceIte]
            exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = (β ^ μ) ^ 2 * ∑' j, ⟪w, v j⟫_ℝ ^ 2 := tsum_mul_left
      _ ≤ (β ^ μ) ^ 2 * ‖w‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
            h.orthonormal_right.tsum_inner_products_le w
      _ = ‖w‖ ^ 2 * (β ^ μ) ^ 2 := by ring
  exact ⟨htail, hasLocalApproxProperty_diagAffine_of_tailSum h hξ hxdag_orth
    (Real.isIndexFunction_rpow hμ) htail⟩

/-- Unconditional approximation property set for affine diagonal networks under standard Lean
axioms: for any SVD `(u, v, σ)` of `Atilde : X →L[ℝ] Y` and any `μ ∈ ℓ²(ι)`, the approximation
property set of the optimal affine diagonal network equals `(ker Atilde)ᗮ`. -/
theorem approxPropertySet_diagAffine_eq_orthogonal_ker
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) {μ : ι → ℝ} (hμ : Summable fun j ↦ μ j ^ 2) :
    approxPropertySet Atilde
      (fun L x ↦ orthonormalDiagOp h.orthonormal_right
        (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L) x +
        diagAffineBiasVec v σ L μ) =
      ((LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ : Set X) := by
  let f : ℝ → X → X := fun L x ↦ orthonormalDiagOp h.orthonormal_right
    (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L) x +
    diagAffineBiasVec v σ L μ
  refine Set.Subset.antisymm ?_ ?_
  · refine approxPropertySet_subset_orthogonal_ker_of_range Atilde f ?_
    refine Eventually.of_forall fun L x ↦ ?_
    rw [← h.closure_span_right_eq_orthogonal_ker]
    refine Submodule.add_mem _ ?_ (diagAffineBiasVec_mem_closure_span v σ L μ)
    rw [mem_closure_span_iff_hasSum h.orthonormal_right]
    exact ⟨fun j ↦ diagAffineWeightOpt σ L j * ⟪x, v j⟫_ℝ,
      hasSum_orthonormalDiagOp h.orthonormal_right _ _ x⟩
  · intro xdag hx
    rw [SetLike.mem_coe] at hx
    have hx_mem : xdag ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
      h.closure_span_right_eq_orthogonal_ker.symm ▸ hx
    have hx_sum : Summable fun j ↦ ⟪xdag, v j⟫_ℝ ^ 2 :=
      (hasSum_inner_sq_of_mem_closure_span h.orthonormal_right hx_mem).summable
    obtain ⟨ψ, hψ, hdom⟩ := Real.exists_isIndexFunction_dominating_tailSum σ
      (fun j ↦ ⟪xdag, v j⟫_ℝ ^ 2) h.singularValue_pos (fun _ ↦ sq_nonneg _) hx_sum
    have htail :
        (fun β : ℝ ↦ ∑' j, if σ j ^ 2 ≤ β then ⟪xdag, v j⟫_ℝ ^ 2 else 0) =O[𝓝[>] 0]
          (fun β ↦ ψ β ^ 2) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_nhdsWithin_of_forall fun _ hβ ↦ hβ] with β (hβ : 0 < β)
      have hnn : 0 ≤ ∑' j, if σ j ^ 2 ≤ β then ⟪xdag, v j⟫_ℝ ^ 2 else 0 :=
        tsum_nonneg fun j ↦ by split_ifs <;> simp [sq_nonneg]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        one_mul]
      exact hdom β hβ.le
    rw [mem_approxPropertySet_iff]
    exact hasLocalApproxProperty_diagAffine_of_tailSum h hμ hx hψ htail

/-- Compact specialization of the approximation property set: every compact operator `Atilde`
admits a countable SVD `(s, u, v, σ)` with `Tendsto σ cofinite (𝓝 0)` such that for every
`μ ∈ ℓ²(s)`, the approximation property set of the optimal affine diagonal network equals
`(ker Atilde)ᗮ`. -/
theorem approxPropertySet_diagAffine_eq_orthogonal_ker_of_isCompact
    {Atilde : X →L[ℝ] Y} (hcomp : IsCompactOperator Atilde) :
    ∃ (s : Set X) (_ : s.Countable) (u : s → Y) (σ : s → ℝ)
      (h : Atilde.IsSVD u ((↑) : s → X) σ),
      Tendsto σ cofinite (𝓝 0) ∧
      ∀ (μ : s → ℝ), Summable (fun j ↦ μ j ^ 2) →
        approxPropertySet Atilde
          (fun L x ↦ orthonormalDiagOp h.orthonormal_right
            (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L) x +
            diagAffineBiasVec ((↑) : s → X) σ L μ) =
          ((LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ : Set X) := by
  obtain ⟨s, hs, u, σ, h, htend⟩ := hcomp.exists_isSVD
  exact ⟨s, hs, u, σ, h, htend, fun μ hμ ↦ approxPropertySet_diagAffine_eq_orthogonal_ker h hμ⟩

end LocalApproxAffine

end Papers.arxiv_2306_01335

end
