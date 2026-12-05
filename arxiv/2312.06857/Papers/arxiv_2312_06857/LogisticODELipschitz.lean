module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Lukashevich, Ivan Tyukin, Nikolay
   Brilliantov, "Knowledge-Informed Neuro-Integrators for Aggregation Kinetics",
   arXiv:2312.06857 (v1), https://arxiv.org/abs/2312.06857. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2312_06857.LogisticODENet

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Euclidean Logistic ODE Parameterization, Lipschitz Constants, and Readout Sensitivity

This module formalizes the Euclidean parameter-space and state-space geometry, Lipschitz bounds,
and closed-form readout sensitivity for two-layer sigmoid neural networks represented as decoupled
logistic ODE systems in Appendix B of `arXiv:2312.06857v1`:

1. **Euclidean parameter and initial-state boxes**: `NNParamIdx`, `packNNParam`, coordinate
   projections `nnParamW₂`, `nnParamW₁`, `nnParamb₂`, `nnParamb₁`, exact squared-norm
   decomposition `norm_sub_nnParam_sq`, and closedness/boundedness/compactness of `nnParamBox`,
   `nnInitBox`, and `unitCubeEuclid`.
2. **Euclidean logistic ODE dynamics and readout**: `nnInitOfBias`, `logisticEuclidField`,
   `logisticEuclidTraj`, `logisticEuclidReadout`, invariance of `[0, 1]^{N₁}`, Fréchet/time
   differentiability, and exact coincidence with `logisticODEReadout`.
3. **Sharp and conservative Euclidean Lipschitz constants and sensitivity**: state and parameter
   Lipschitz bounds for `logisticEuclidField` (`a₂`, `a₂ √N₁`, `1 / 4`, `(1 / 4) √N₁`) and
   `logisticEuclidReadout` (`a₁ √N₁`, `√(N₁ + 1)`), together with the closed-form readout
   perturbation bound `abs_logisticODEReadout_sub_le`.

## Main declarations

* `Papers.arxiv_2312_06857.NNParamIdx`, `Papers.arxiv_2312_06857.packNNParam`,
  `Papers.arxiv_2312_06857.nnParamW₂`, `Papers.arxiv_2312_06857.nnParamW₁`,
  `Papers.arxiv_2312_06857.nnParamb₂`, `Papers.arxiv_2312_06857.nnParamb₁`,
  `Papers.arxiv_2312_06857.norm_sub_nnParam_sq`
* `Papers.arxiv_2312_06857.nnParamBox`, `Papers.arxiv_2312_06857.nnInitBox`,
  `Papers.arxiv_2312_06857.unitCubeEuclid`, `Papers.arxiv_2312_06857.nnInitOfBias`
* `Papers.arxiv_2312_06857.logisticEuclidField`, `Papers.arxiv_2312_06857.logisticEuclidTraj`,
  `Papers.arxiv_2312_06857.logisticEuclidReadout`
* `Papers.arxiv_2312_06857.norm_logisticEuclidField_sub_left_le`,
  `Papers.arxiv_2312_06857.norm_logisticEuclidField_sub_left_le_sqrt`,
  `Papers.arxiv_2312_06857.norm_logisticEuclidField_sub_right_le`,
  `Papers.arxiv_2312_06857.norm_logisticEuclidField_sub_right_le_sqrt`
* `Papers.arxiv_2312_06857.norm_logisticEuclidReadout_sub_left_le`,
  `Papers.arxiv_2312_06857.norm_logisticEuclidReadout_sub_right_le`,
  `Papers.arxiv_2312_06857.abs_logisticODEReadout_sub_le`

## Source correspondence

From `main.tex` (`arXiv:2312.06857v1`):

* Appendix B, `\label{cor:neural_net_error}` and `\eqref{eq:accuracy:neural_net}`: `NNParamIdx`,
  `packNNParam`, `nnParamW₂`, `nnParamW₁`, `nnParamb₂`, `nnParamb₁`, `norm_sub_nnParam_sq`,
  `nnParamBox`, `isClosed_nnParamBox`, `isBounded_nnParamBox`, `isCompact_nnParamBox`,
  `nonempty_nnParamBox`, `nnInitBox`, `isClosed_nnInitBox`, `isBounded_nnInitBox`,
  `nnInitBox_subset_Ioo`, `unitCubeEuclid`, `isClosed_unitCubeEuclid`, `isBounded_unitCubeEuclid`,
  `nnInitOfBias`, `nnInitOfBias_mem_nnInitBox`, `logisticEuclidField`, `logisticEuclidTraj`,
  `logisticEuclidReadout`, `logisticEuclidTraj_zero`, `logisticEuclidTraj_mem_unitCubeEuclid`,
  `hasDerivAt_logisticEuclidTraj`, `logisticEuclidReadout_traj_eq_logisticODEReadout`,
  `mul_one_sub_le_quarter`, `norm_logisticEuclidField_sub_left_le`,
  `norm_logisticEuclidField_sub_left_le_sqrt`, `norm_logisticEuclidField_sub_right_le`,
  `norm_logisticEuclidField_sub_right_le_sqrt`, `norm_logisticEuclidReadout_sub_left_le`,
  `norm_logisticEuclidReadout_sub_right_le`, `abs_logisticODEReadout_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06857

private lemma hasDerivAt_sigmoid_affine' (w b t : ℝ) :
    HasDerivAt (fun s ↦ Real.sigmoid (w * s + b))
      (w * Real.sigmoid (w * t + b) * (1 - Real.sigmoid (w * t + b))) t := by
  have hlin : HasDerivAt (fun s ↦ w * s + b) w t := by
    simpa using ((hasDerivAt_id t).const_mul w).add_const b
  convert (Real.hasDerivAt_sigmoid (w * t + b)).comp t hlin using 1
  · rfl
  · ring

/-- Index type `(Fin N₁ ⊕ Fin N₁) ⊕ (Unit ⊕ Fin N₁)` for parameter vectors `(W₂, W₁, b₂, b₁)`. -/
abbrev NNParamIdx (N₁ : ℕ) : Type := (Fin N₁ ⊕ Fin N₁) ⊕ (Unit ⊕ Fin N₁)

/-- Pack `(W₂, W₁, b₂, b₁)` into `EuclideanSpace ℝ (NNParamIdx N₁)`. -/
noncomputable def packNNParam {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ) (b₁ : Fin N₁ → ℝ) :
    EuclideanSpace ℝ (NNParamIdx N₁) :=
  WithLp.toLp 2 (Sum.elim (Sum.elim W₂ W₁) (Sum.elim (fun _ ↦ b₂) b₁))

/-- Extract the readout weight vector `W₂ : Fin N₁ → ℝ` from `θ`. -/
def nnParamW₂ {N₁ : ℕ} (θ : EuclideanSpace ℝ (NNParamIdx N₁)) (j : Fin N₁) : ℝ :=
  θ (Sum.inl (Sum.inl j))

/-- Extract the hidden weight vector `W₁ : Fin N₁ → ℝ` from `θ`. -/
def nnParamW₁ {N₁ : ℕ} (θ : EuclideanSpace ℝ (NNParamIdx N₁)) (j : Fin N₁) : ℝ :=
  θ (Sum.inl (Sum.inr j))

/-- Extract the scalar readout bias `b₂ : ℝ` from `θ`. -/
def nnParamb₂ {N₁ : ℕ} (θ : EuclideanSpace ℝ (NNParamIdx N₁)) : ℝ := θ (Sum.inr (Sum.inl ()))

/-- Extract the hidden bias vector `b₁ : Fin N₁ → ℝ` from `θ`. -/
def nnParamb₁ {N₁ : ℕ} (θ : EuclideanSpace ℝ (NNParamIdx N₁)) (j : Fin N₁) : ℝ :=
  θ (Sum.inr (Sum.inr j))

@[simp, grind =] lemma nnParamW₂_packNNParam {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ)
    (b₁ : Fin N₁ → ℝ) : nnParamW₂ (packNNParam W₂ W₁ b₂ b₁) = W₂ := by rfl
@[simp, grind =] lemma nnParamW₁_packNNParam {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ)
    (b₁ : Fin N₁ → ℝ) : nnParamW₁ (packNNParam W₂ W₁ b₂ b₁) = W₁ := by rfl
@[simp, grind =] lemma nnParamb₂_packNNParam {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ)
    (b₁ : Fin N₁ → ℝ) : nnParamb₂ (packNNParam W₂ W₁ b₂ b₁) = b₂ := by rfl
@[simp, grind =] lemma nnParamb₁_packNNParam {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ)
    (b₁ : Fin N₁ → ℝ) : nnParamb₁ (packNNParam W₂ W₁ b₂ b₁) = b₁ := by rfl

@[simp, grind =] lemma packNNParam_eta {N₁ : ℕ} (θ : EuclideanSpace ℝ (NNParamIdx N₁)) :
    packNNParam (nnParamW₂ θ) (nnParamW₁ θ) (nnParamb₂ θ) (nnParamb₁ θ) = θ := by
  ext idx; rcases idx with (j | j) | (_ | j) <;> rfl

/-- Exact Euclidean squared-norm decomposition of `θ - θ'` across `(W₂, W₁, b₂, b₁)`. -/
theorem norm_sub_nnParam_sq {N₁ : ℕ} (θ θ' : EuclideanSpace ℝ (NNParamIdx N₁)) :
    ‖θ - θ'‖ ^ 2 = (∑ j : Fin N₁, (nnParamW₂ θ j - nnParamW₂ θ' j) ^ 2) +
      (∑ j : Fin N₁, (nnParamW₁ θ j - nnParamW₁ θ' j) ^ 2) + (nnParamb₂ θ - nnParamb₂ θ') ^ 2 +
      (∑ j : Fin N₁, (nnParamb₁ θ j - nnParamb₁ θ' j) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, PiLp.sub_apply]
  dsimp [nnParamW₂, nnParamW₁, nnParamb₂, nnParamb₁]; ring

private lemma isClosed_euclidBox {ι : Type*} (lo hi : ι → ℝ) :
    IsClosed { x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (lo i) (hi i) } := by
  have heq : { x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (lo i) (hi i) } =
      ⋂ i, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Icc (lo i) (hi i) := by ext x; simp
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

private lemma isBounded_euclidBox {ι : Type*} [Finite ι] (lo hi : ι → ℝ) :
    Bornology.IsBounded { x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (lo i) (hi i) } := by
  cases nonempty_fintype ι
  let M : ι → ℝ := fun i ↦ max |lo i| |hi i|
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (∑ i : ι, M i ^ 2), fun x hx ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.real_norm_sq_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hlo : -M i ≤ x i :=
    (neg_le_neg ((le_abs_self (-lo i)).trans (by simp [M]))).trans (by simpa using (hx i).1)
  have hhi : x i ≤ M i := (hx i).2.trans ((le_abs_self (hi i)).trans (le_max_right _ _))
  exact sq_le_sq.mpr
    (by simpa [abs_of_nonneg (by positivity : 0 ≤ M i)] using abs_le.mpr ⟨hlo, hhi⟩)

/-- Hyperrectangular parameter box `[-a₁, a₁]^{N₁} × [-a₂, a₂]^{N₁} × [-a₃, a₃] × [-a₄, a₄]^{N₁}`
in `EuclideanSpace ℝ (NNParamIdx N₁)`. -/
def nnParamBox (N₁ : ℕ) (a₁ a₂ a₃ a₄ : ℝ) : Set (EuclideanSpace ℝ (NNParamIdx N₁)) :=
  { θ | (∀ j, nnParamW₂ θ j ∈ Set.Icc (-a₁) a₁) ∧ (∀ j, nnParamW₁ θ j ∈ Set.Icc (-a₂) a₂) ∧
        nnParamb₂ θ ∈ Set.Icc (-a₃) a₃ ∧ (∀ j, nnParamb₁ θ j ∈ Set.Icc (-a₄) a₄) }

@[simp, grind =] lemma mem_nnParamBox_iff {N₁ : ℕ} {a₁ a₂ a₃ a₄ : ℝ}
    {θ : EuclideanSpace ℝ (NNParamIdx N₁)} : θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄ ↔
      (∀ j, nnParamW₂ θ j ∈ Set.Icc (-a₁) a₁) ∧ (∀ j, nnParamW₁ θ j ∈ Set.Icc (-a₂) a₂) ∧
      nnParamb₂ θ ∈ Set.Icc (-a₃) a₃ ∧ (∀ j, nnParamb₁ θ j ∈ Set.Icc (-a₄) a₄) := by rfl

private lemma nnParamBox_eq_euclidBox (N₁ : ℕ) (a₁ a₂ a₃ a₄ : ℝ) :
    nnParamBox N₁ a₁ a₂ a₃ a₄ =
      { θ : EuclideanSpace ℝ (NNParamIdx N₁) | ∀ idx, θ idx ∈ Set.Icc
        (-(Sum.elim (Sum.elim (fun _ ↦ a₁) (fun _ ↦ a₂)) (Sum.elim (fun _ ↦ a₃) (fun _ ↦ a₄)) idx))
        (Sum.elim (Sum.elim (fun _ ↦ a₁) (fun _ ↦ a₂))
          (Sum.elim (fun _ ↦ a₃) (fun _ ↦ a₄)) idx) } := by
  ext θ
  simp only [mem_nnParamBox_iff, Set.mem_ofPred_eq, Sum.forall, Unique.forall_iff, Sum.elim_inl,
    Sum.elim_inr, nnParamW₂, nnParamW₁, nnParamb₂, nnParamb₁]
  tauto

/-- `nnParamBox N₁ a₁ a₂ a₃ a₄` is closed in `EuclideanSpace ℝ (NNParamIdx N₁)`. -/
theorem isClosed_nnParamBox (N₁ : ℕ) (a₁ a₂ a₃ a₄ : ℝ) : IsClosed (nnParamBox N₁ a₁ a₂ a₃ a₄) := by
  rw [nnParamBox_eq_euclidBox]; exact isClosed_euclidBox _ _

/-- `nnParamBox N₁ a₁ a₂ a₃ a₄` is bounded in `EuclideanSpace ℝ (NNParamIdx N₁)`. -/
theorem isBounded_nnParamBox (N₁ : ℕ) (a₁ a₂ a₃ a₄ : ℝ) :
    Bornology.IsBounded (nnParamBox N₁ a₁ a₂ a₃ a₄) := by
  rw [nnParamBox_eq_euclidBox]; exact isBounded_euclidBox _ _

/-- `nnParamBox N₁ a₁ a₂ a₃ a₄` is compact in `EuclideanSpace ℝ (NNParamIdx N₁)`. -/
theorem isCompact_nnParamBox (N₁ : ℕ) (a₁ a₂ a₃ a₄ : ℝ) : IsCompact (nnParamBox N₁ a₁ a₂ a₃ a₄) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_nnParamBox N₁ a₁ a₂ a₃ a₄) (isBounded_nnParamBox N₁ a₁ a₂ a₃ a₄)

/-- `nnParamBox N₁ a₁ a₂ a₃ a₄` is nonempty whenever `0 ≤ a₁, a₂, a₃, a₄`. -/
theorem nonempty_nnParamBox {N₁ : ℕ} {a₁ a₂ a₃ a₄ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) :
    (nnParamBox N₁ a₁ a₂ a₃ a₄).Nonempty :=
  ⟨0, by simp [nnParamW₂, nnParamW₁, nnParamb₂, nnParamb₁, ha₁, ha₂, ha₃, ha₄]⟩

/-- Initial-state box `[sigmoid (-a₄), sigmoid a₄]^{N₁}` in `EuclideanSpace ℝ (Fin N₁)`. -/
def nnInitBox (N₁ : ℕ) (a₄ : ℝ) : Set (EuclideanSpace ℝ (Fin N₁)) :=
  { x₀ | ∀ j, x₀ j ∈ Set.Icc (Real.sigmoid (-a₄)) (Real.sigmoid a₄) }

@[simp, grind =] lemma mem_nnInitBox_iff {N₁ : ℕ} {a₄ : ℝ} {x₀ : EuclideanSpace ℝ (Fin N₁)} :
    x₀ ∈ nnInitBox N₁ a₄ ↔ ∀ j, x₀ j ∈ Set.Icc (Real.sigmoid (-a₄)) (Real.sigmoid a₄) := by rfl

/-- Closed unit hypercube `[0, 1]^{N₁}` in `EuclideanSpace ℝ (Fin N₁)`. -/
def unitCubeEuclid (N₁ : ℕ) : Set (EuclideanSpace ℝ (Fin N₁)) :=
  { x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 }

@[simp, grind =] lemma mem_unitCubeEuclid_iff {N₁ : ℕ} {x : EuclideanSpace ℝ (Fin N₁)} :
    x ∈ unitCubeEuclid N₁ ↔ ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- `nnInitBox N₁ a₄` is closed in `EuclideanSpace ℝ (Fin N₁)`. -/
theorem isClosed_nnInitBox (N₁ : ℕ) (a₄ : ℝ) : IsClosed (nnInitBox N₁ a₄) := isClosed_euclidBox _ _

/-- `nnInitBox N₁ a₄` is bounded in `EuclideanSpace ℝ (Fin N₁)`. -/
theorem isBounded_nnInitBox (N₁ : ℕ) (a₄ : ℝ) : Bornology.IsBounded (nnInitBox N₁ a₄) :=
  isBounded_euclidBox _ _

/-- `unitCubeEuclid N₁` is closed in `EuclideanSpace ℝ (Fin N₁)`. -/
theorem isClosed_unitCubeEuclid (N₁ : ℕ) : IsClosed (unitCubeEuclid N₁) := isClosed_euclidBox _ _

/-- `unitCubeEuclid N₁` is bounded in `EuclideanSpace ℝ (Fin N₁)`. -/
theorem isBounded_unitCubeEuclid (N₁ : ℕ) : Bornology.IsBounded (unitCubeEuclid N₁) :=
  isBounded_euclidBox _ _

/-- Every coordinate of `x₀ ∈ nnInitBox N₁ a₄` lies strictly inside `(0, 1)`. -/
theorem nnInitBox_subset_Ioo {N₁ : ℕ} {a₄ : ℝ} {x₀ : EuclideanSpace ℝ (Fin N₁)}
    (hx₀ : x₀ ∈ nnInitBox N₁ a₄) (j : Fin N₁) : x₀ j ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(Real.sigmoid_pos (-a₄)).trans_le (hx₀ j).1, (hx₀ j).2.trans_lt (Real.sigmoid_lt_one a₄)⟩

/-- Initial-state map `b₁ ↦ (sigmoid (b₁ j))_j` in `EuclideanSpace ℝ (Fin N₁)`. -/
noncomputable def nnInitOfBias {N₁ : ℕ} (b₁ : Fin N₁ → ℝ) : EuclideanSpace ℝ (Fin N₁) :=
  WithLp.toLp 2 fun j ↦ Real.sigmoid (b₁ j)

@[simp, grind =] lemma nnInitOfBias_apply {N₁ : ℕ} (b₁ : Fin N₁ → ℝ) (j : Fin N₁) :
    nnInitOfBias b₁ j = Real.sigmoid (b₁ j) := by rfl

/-- Hidden biases `b₁ j ∈ [-a₄, a₄]` map into `nnInitBox N₁ a₄` under `nnInitOfBias`. -/
theorem nnInitOfBias_mem_nnInitBox {N₁ : ℕ} {a₄ : ℝ} {b₁ : Fin N₁ → ℝ}
    (hb₁ : ∀ j, b₁ j ∈ Set.Icc (-a₄) a₄) : nnInitOfBias b₁ ∈ nnInitBox N₁ a₄ :=
  fun j ↦ ⟨Real.sigmoid_le (hb₁ j).1, Real.sigmoid_le (hb₁ j).2⟩

/-- Euclidean vector field `f(x, θ)_j = W₁_j * x_j * (1 - x_j)` of the decoupled logistic ODE. -/
noncomputable def logisticEuclidField (N₁ : ℕ) (x : EuclideanSpace ℝ (Fin N₁))
    (θ : EuclideanSpace ℝ (NNParamIdx N₁)) : EuclideanSpace ℝ (Fin N₁) :=
  WithLp.toLp 2 fun j ↦ nnParamW₁ θ j * x j * (1 - x j)

@[simp, grind =] lemma logisticEuclidField_apply (N₁ : ℕ) (x : EuclideanSpace ℝ (Fin N₁))
    (θ : EuclideanSpace ℝ (NNParamIdx N₁)) (j : Fin N₁) :
    logisticEuclidField N₁ x θ j = nnParamW₁ θ j * x j * (1 - x j) := by rfl

/-- Closed-form Euclidean trajectory `t ↦ (sigmoid (W₁_j * t + logisticBias (x₀_j)))_j` indexed by
`Θ = (x₀, θ)` in the `L²`-product space. -/
noncomputable def logisticEuclidTraj (N₁ : ℕ)
    (Θ : WithLp 2 (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (NNParamIdx N₁)))
    (t : ℝ) : EuclideanSpace ℝ (Fin N₁) :=
  WithLp.toLp 2 fun j ↦ Real.sigmoid (nnParamW₁ Θ.ofLp.2 j * t + logisticBias (Θ.ofLp.1 j))

@[simp, grind =] lemma logisticEuclidTraj_apply (N₁ : ℕ)
    (Θ : WithLp 2 (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (NNParamIdx N₁))) (t : ℝ)
    (j : Fin N₁) : logisticEuclidTraj N₁ Θ t j =
      Real.sigmoid (nnParamW₁ Θ.ofLp.2 j * t + logisticBias (Θ.ofLp.1 j)) := by rfl

/-- Euclidean scalar linear readout `h(x, θ) = (∑ j, W₂_j * x_j + b₂)` in
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def logisticEuclidReadout (N₁ : ℕ) (x : EuclideanSpace ℝ (Fin N₁))
    (θ : EuclideanSpace ℝ (NNParamIdx N₁)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ ∑ j : Fin N₁, nnParamW₂ θ j * x j + nnParamb₂ θ

@[simp, grind =] lemma logisticEuclidReadout_apply (N₁ : ℕ) (x : EuclideanSpace ℝ (Fin N₁))
    (θ : EuclideanSpace ℝ (NNParamIdx N₁)) (i : Fin 1) :
    logisticEuclidReadout N₁ x θ i = ∑ j : Fin N₁, nnParamW₂ θ j * x j + nnParamb₂ θ := by rfl

/-- Initial-condition recovery `logisticEuclidTraj N₁ Θ 0 = Θ.ofLp.1` on `nnInitBox N₁ a₄`. -/
theorem logisticEuclidTraj_zero {N₁ : ℕ} {a₄ : ℝ}
    {Θ : WithLp 2 (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (NNParamIdx N₁))}
    (hΘ : Θ.ofLp.1 ∈ nnInitBox N₁ a₄) : logisticEuclidTraj N₁ Θ 0 = Θ.ofLp.1 := by
  ext j
  rw [logisticEuclidTraj_apply, mul_zero, zero_add]
  exact sigmoid_logisticBias (nnInitBox_subset_Ioo hΘ j)

/-- Invariance of `[0, 1]^{N₁}` along `logisticEuclidTraj` for all `t : ℝ`. -/
theorem logisticEuclidTraj_mem_unitCubeEuclid (N₁ : ℕ)
    (Θ : WithLp 2 (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (NNParamIdx N₁))) (t : ℝ) :
    logisticEuclidTraj N₁ Θ t ∈ unitCubeEuclid N₁ :=
  fun _ ↦ ⟨(Real.sigmoid_pos _).le, Real.sigmoid_le_one _⟩

/-- `logisticEuclidTraj N₁ Θ` solves `x'(t) = logisticEuclidField N₁ (x t) θ` for all `t : ℝ`. -/
theorem hasDerivAt_logisticEuclidTraj (N₁ : ℕ)
    (Θ : WithLp 2 (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (NNParamIdx N₁))) (t : ℝ) :
    HasDerivAt (logisticEuclidTraj N₁ Θ)
      (logisticEuclidField N₁ (logisticEuclidTraj N₁ Θ t) Θ.ofLp.2) t := by
  have hg : HasDerivAt
      (fun s (j : Fin N₁) ↦ Real.sigmoid (nnParamW₁ Θ.ofLp.2 j * s + logisticBias (Θ.ofLp.1 j)))
      (fun j : Fin N₁ ↦ nnParamW₁ Θ.ofLp.2 j * logisticEuclidTraj N₁ Θ t j *
        (1 - logisticEuclidTraj N₁ Θ t j)) t :=
    hasDerivAt_pi.mpr fun j ↦
      hasDerivAt_sigmoid_affine' (nnParamW₁ Θ.ofLp.2 j) (logisticBias (Θ.ofLp.1 j)) t
  exact (((EuclideanSpace.equiv (Fin N₁) ℝ).symm :
    (Fin N₁ → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N₁)).hasFDerivAt).comp_hasDerivAt t hg

/-- When `Θ.ofLp.1 = nnInitOfBias (nnParamb₁ Θ.ofLp.2)`, the Euclidean readout along
`logisticEuclidTraj` coincides with `logisticODEReadout`. -/
theorem logisticEuclidReadout_traj_eq_logisticODEReadout {N₁ : ℕ}
    {Θ : WithLp 2 (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (NNParamIdx N₁))}
    (hinit : Θ.ofLp.1 = nnInitOfBias (nnParamb₁ Θ.ofLp.2)) (t : ℝ) :
    logisticEuclidReadout N₁ (logisticEuclidTraj N₁ Θ t) Θ.ofLp.2 0 =
      logisticODEReadout (nnParamW₂ Θ.ofLp.2) (nnParamW₁ Θ.ofLp.2)
        (nnParamb₂ Θ.ofLp.2) (nnParamb₁ Θ.ofLp.2) t := by
  rw [logisticEuclidReadout_apply, logisticODEReadout_def]
  refine congrArg (· + nnParamb₂ Θ.ofLp.2) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hj : Θ.ofLp.1 j = Real.sigmoid (nnParamb₁ Θ.ofLp.2 j) := by rw [hinit, nnInitOfBias_apply]
  rw [logisticEuclidTraj_apply, hj, logisticBias_sigmoid]

private lemma sum_mul_sq_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (∑ i : ι, u i * v i) ^ 2 ≤ (∑ i : ι, u i ^ 2) * (∑ i : ι, v i ^ 2) := by
  let U : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  let V : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hcs := sq_le_sq₀ (abs_nonneg (inner ℝ V U))
    (mul_nonneg (norm_nonneg V) (norm_nonneg U)) |>.mpr (abs_real_inner_le_norm V U)
  rw [sq_abs, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    PiLp.inner_apply] at hcs
  simpa [U, V, mul_comm] using hcs

/-- Quadratic logistic factor bound `u * (1 - u) ≤ 1 / 4` for all `u : ℝ`. -/
theorem mul_one_sub_le_quarter (u : ℝ) : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]

/-- Sharp Euclidean state-Lipschitz bound `‖f(x, θ) - f(x', θ)‖ ≤ a₂ * ‖x - x'‖` on
`unitCubeEuclid N₁` for `θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄`. -/
theorem norm_logisticEuclidField_sub_left_le {N₁ : ℕ} {a₁ a₂ a₃ a₄ : ℝ} (ha₂ : 0 ≤ a₂)
    {x x' : EuclideanSpace ℝ (Fin N₁)} (hx : x ∈ unitCubeEuclid N₁)
    (hx' : x' ∈ unitCubeEuclid N₁) {θ : EuclideanSpace ℝ (NNParamIdx N₁)}
    (hθ : θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄) :
    ‖logisticEuclidField N₁ x θ - logisticEuclidField N₁ x' θ‖ ≤ a₂ * ‖x - x'‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha₂ (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hw : |nnParamW₁ θ j| ≤ a₂ := abs_le.mpr (hθ.2.1 j)
  have hmid : |1 - x j - x' j| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hx j).2, (hx' j).2], by linarith [(hx j).1, (hx' j).1]⟩
  have hcoord : |logisticEuclidField N₁ x θ j - logisticEuclidField N₁ x' θ j| ≤
      a₂ * |x j - x' j| := by
    rw [logisticEuclidField_apply, logisticEuclidField_apply,
      show nnParamW₁ θ j * x j * (1 - x j) - nnParamW₁ θ j * x' j * (1 - x' j) =
        (nnParamW₁ θ j * (1 - x j - x' j)) * (x j - x' j) by ring, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hw hmid (abs_nonneg _) ha₂).trans_eq (mul_one a₂)) (abs_nonneg _)
  simpa [PiLp.sub_apply, mul_pow, sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha₂ (abs_nonneg _))).mpr hcoord

/-- Euclidean state-Lipschitz bound with `L_x = a₂ * √N₁` on `unitCubeEuclid N₁` for `1 ≤ N₁`. -/
theorem norm_logisticEuclidField_sub_left_le_sqrt {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {a₁ a₂ a₃ a₄ : ℝ}
    (ha₂ : 0 ≤ a₂) {x x' : EuclideanSpace ℝ (Fin N₁)} (hx : x ∈ unitCubeEuclid N₁)
    (hx' : x' ∈ unitCubeEuclid N₁) {θ : EuclideanSpace ℝ (NNParamIdx N₁)}
    (hθ : θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄) :
    ‖logisticEuclidField N₁ x θ - logisticEuclidField N₁ x' θ‖ ≤
      (a₂ * Real.sqrt N₁) * ‖x - x'‖ :=
  (norm_logisticEuclidField_sub_left_le ha₂ hx hx' hθ).trans
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right ha₂ (Real.one_le_sqrt.mpr (by exact_mod_cast hN₁))) (norm_nonneg _))

/-- Sharp Euclidean parameter-Lipschitz bound `‖f(x, θ) - f(x, θ')‖ ≤ (1 / 4) * ‖θ - θ'‖` for
`x ∈ unitCubeEuclid N₁`. -/
theorem norm_logisticEuclidField_sub_right_le {N₁ : ℕ} {x : EuclideanSpace ℝ (Fin N₁)}
    (hx : x ∈ unitCubeEuclid N₁) (θ θ' : EuclideanSpace ℝ (NNParamIdx N₁)) :
    ‖logisticEuclidField N₁ x θ - logisticEuclidField N₁ x θ'‖ ≤ (1 / 4 : ℝ) * ‖θ - θ'‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ j : Fin N₁, ((logisticEuclidField N₁ x θ - logisticEuclidField N₁ x θ') j) ^ 2 ≤
      (1 / 4 : ℝ) ^ 2 * ∑ j : Fin N₁, (nnParamW₁ θ j - nnParamW₁ θ' j) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hq : (x j * (1 - x j)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      (sq_le_sq₀ (mul_nonneg (hx j).1 (sub_nonneg.mpr (hx j).2)) (by norm_num)).mpr
        (mul_one_sub_le_quarter (x j))
    rw [PiLp.sub_apply, logisticEuclidField_apply, logisticEuclidField_apply,
      show nnParamW₁ θ j * x j * (1 - x j) - nnParamW₁ θ' j * x j * (1 - x j) =
        (x j * (1 - x j)) * (nnParamW₁ θ j - nnParamW₁ θ' j) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [norm_sub_nnParam_sq]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      sq_nonneg (nnParamW₂ θ j - nnParamW₂ θ' j), sq_nonneg (nnParamb₂ θ - nnParamb₂ θ'),
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (nnParamb₁ θ j - nnParamb₁ θ' j)]

/-- Euclidean parameter-Lipschitz bound with `L_θ = (1 / 4) * √N₁` on `unitCubeEuclid N₁` for
`1 ≤ N₁`. -/
theorem norm_logisticEuclidField_sub_right_le_sqrt {N₁ : ℕ} (hN₁ : 1 ≤ N₁)
    {x : EuclideanSpace ℝ (Fin N₁)} (hx : x ∈ unitCubeEuclid N₁)
    (θ θ' : EuclideanSpace ℝ (NNParamIdx N₁)) :
    ‖logisticEuclidField N₁ x θ - logisticEuclidField N₁ x θ'‖ ≤
      ((1 / 4 : ℝ) * Real.sqrt N₁) * ‖θ - θ'‖ :=
  (norm_logisticEuclidField_sub_right_le hx θ θ').trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by norm_num) (Real.one_le_sqrt.mpr (by exact_mod_cast hN₁)))
    (norm_nonneg _))

/-- Euclidean readout state-Lipschitz bound `‖h(x, θ) - h(x', θ)‖ ≤ (a₁ * √N₁) * ‖x - x'‖` for
`θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄`. -/
theorem norm_logisticEuclidReadout_sub_left_le {N₁ : ℕ} {a₁ a₂ a₃ a₄ : ℝ} (ha₁ : 0 ≤ a₁)
    (x x' : EuclideanSpace ℝ (Fin N₁)) {θ : EuclideanSpace ℝ (NNParamIdx N₁)}
    (hθ : θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄) :
    ‖logisticEuclidReadout N₁ x θ - logisticEuclidReadout N₁ x' θ‖ ≤
      (a₁ * Real.sqrt N₁) * ‖x - x'‖ := by
  have hsub : (∑ j : Fin N₁, nnParamW₂ θ j * x j + nnParamb₂ θ) -
      (∑ j : Fin N₁, nnParamW₂ θ j * x' j + nnParamb₂ θ) =
      ∑ j : Fin N₁, nnParamW₂ θ j * (x j - x' j) := by
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg N₁), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    PiLp.sub_apply, logisticEuclidReadout_apply, logisticEuclidReadout_apply, hsub]
  refine (sum_mul_sq_le (nnParamW₂ θ) fun j ↦ x j - x' j).trans ?_
  have hnx : ∑ i : Fin N₁, (x i - x' i) ^ 2 = ‖x - x'‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq]
  rw [hnx]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    ∑ j : Fin N₁, nnParamW₂ θ j ^ 2 ≤ ∑ _j : Fin N₁, a₁ ^ 2 := Finset.sum_le_sum fun j _ ↦
      sq_le_sq.mpr (by simpa [abs_of_nonneg ha₁] using abs_le.mpr (hθ.1 j))
    _ = a₁ ^ 2 * (N₁ : ℝ) := by simp [mul_comm]

/-- Euclidean readout parameter-Lipschitz bound `‖h(x, θ) - h(x, θ')‖ ≤ √(N₁ + 1) * ‖θ - θ'‖` for
`x ∈ unitCubeEuclid N₁`. -/
theorem norm_logisticEuclidReadout_sub_right_le {N₁ : ℕ} {x : EuclideanSpace ℝ (Fin N₁)}
    (hx : x ∈ unitCubeEuclid N₁) (θ θ' : EuclideanSpace ℝ (NNParamIdx N₁)) :
    ‖logisticEuclidReadout N₁ x θ - logisticEuclidReadout N₁ x θ'‖ ≤
      Real.sqrt (N₁ + 1) * ‖θ - θ'‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, logisticEuclidReadout_apply,
    logisticEuclidReadout_apply]
  let u : Fin N₁ ⊕ Unit → ℝ :=
    Sum.elim (fun j ↦ nnParamW₂ θ j - nnParamW₂ θ' j) (fun _ ↦ nnParamb₂ θ - nnParamb₂ θ')
  let v : Fin N₁ ⊕ Unit → ℝ := Sum.elim (fun j ↦ x j) (fun _ ↦ 1)
  have hlin : (∑ j : Fin N₁, nnParamW₂ θ j * x j + nnParamb₂ θ) -
      (∑ j : Fin N₁, nnParamW₂ θ' j * x j + nnParamb₂ θ') =
      ∑ idx : Fin N₁ ⊕ Unit, u idx * v idx := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, u, v, Sum.elim_inl, Sum.elim_inr, mul_one]
    have hsum : ∑ j : Fin N₁, (nnParamW₂ θ j * x j - nnParamW₂ θ' j * x j) =
        ∑ j : Fin N₁, (nnParamW₂ θ j - nnParamW₂ θ' j) * x j :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hsum, Finset.sum_sub_distrib]; ring
  rw [hlin]; refine (sum_mul_sq_le u v).trans ?_
  have hu : ∑ idx : Fin N₁ ⊕ Unit, u idx ^ 2 ≤ ‖θ - θ'‖ ^ 2 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, u, Sum.elim_inl, Sum.elim_inr]
    rw [norm_sub_nnParam_sq]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
        sq_nonneg (nnParamW₁ θ j - nnParamW₁ θ' j),
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (nnParamb₁ θ j - nnParamb₁ θ' j)]
  have hv : ∑ idx : Fin N₁ ⊕ Unit, v idx ^ 2 ≤ (N₁ : ℝ) + 1 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, v, Sum.elim_inl, Sum.elim_inr, one_pow]
    have hsq : ∑ j : Fin N₁, x j ^ 2 ≤ ∑ _j : Fin N₁, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ by nlinarith [(hx j).1, (hx j).2]
    simpa using add_le_add_right hsq 1
  exact (mul_le_mul hu hv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).trans_eq
    (mul_comm _ _)

private lemma abs_sigmoid_sub_sigmoid_le (u v : ℝ) :
    |Real.sigmoid u - Real.sigmoid v| ≤ (1 / 4 : ℝ) * |u - v| := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (Real.hasDerivAt_sigmoid z).differentiableAt)
    (fun z _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.deriv_sigmoid_pos z)]
      linarith [Real.deriv_sigmoid_le_quarter z])
    (Set.mem_univ v) (Set.mem_univ u)

/-- Closed-form Euclidean parameter-sensitivity bound for `logisticODEReadout` on `Set.Icc 0 T`
when `1 ≤ N₁`, `0 < a₂`, and `θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄`. -/
theorem abs_logisticODEReadout_sub_le {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {a₁ a₂ a₃ a₄ T t : ℝ}
    (ha₂ : 0 < a₂) {θ : EuclideanSpace ℝ (NNParamIdx N₁)} (hθ : θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄)
    (θ' : EuclideanSpace ℝ (NNParamIdx N₁)) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |logisticODEReadout (nnParamW₂ θ) (nnParamW₁ θ) (nnParamb₂ θ) (nnParamb₁ θ) t -
      logisticODEReadout (nnParamW₂ θ') (nnParamW₁ θ') (nnParamb₂ θ') (nnParamb₁ θ') t| ≤
      (a₁ * Real.sqrt N₁ *
        (max a₂ (1 / 4) / a₂ * (Real.exp (a₂ * Real.sqrt N₁ * T) - 1) + 1) +
        Real.sqrt (N₁ + 1)) * ‖θ - θ'‖ := by
  have ha₁ : 0 ≤ a₁ := by have h0 := hθ.1 ⟨0, hN₁⟩; linarith [h0.1, h0.2]
  have hT : 0 ≤ T := ht.1.trans ht.2
  let x : EuclideanSpace ℝ (Fin N₁) :=
    WithLp.toLp 2 fun j ↦ Real.sigmoid (nnParamW₁ θ j * t + nnParamb₁ θ j)
  let x' : EuclideanSpace ℝ (Fin N₁) :=
    WithLp.toLp 2 fun j ↦ Real.sigmoid (nnParamW₁ θ' j * t + nnParamb₁ θ' j)
  have hx' : x' ∈ unitCubeEuclid N₁ := fun _ ↦ ⟨(Real.sigmoid_pos _).le, Real.sigmoid_le_one _⟩
  have hsplit :
      logisticODEReadout (nnParamW₂ θ) (nnParamW₁ θ) (nnParamb₂ θ) (nnParamb₁ θ) t -
        logisticODEReadout (nnParamW₂ θ') (nnParamW₁ θ') (nnParamb₂ θ') (nnParamb₁ θ') t =
      (logisticEuclidReadout N₁ x θ - logisticEuclidReadout N₁ x' θ) 0 +
        (logisticEuclidReadout N₁ x' θ - logisticEuclidReadout N₁ x' θ') 0 := by
    simp only [logisticODEReadout_def, PiLp.sub_apply, logisticEuclidReadout_apply]; linarith
  have hnorm_fin1 : ∀ v : EuclideanSpace ℝ (Fin 1), |v 0| = ‖v‖ := fun v ↦ by
    rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hp1 : |(logisticEuclidReadout N₁ x θ - logisticEuclidReadout N₁ x' θ) 0| ≤
      (a₁ * Real.sqrt N₁) * ‖x - x'‖ := by
    rw [hnorm_fin1]; exact norm_logisticEuclidReadout_sub_left_le ha₁ x x' hθ
  have hp2 : |(logisticEuclidReadout N₁ x' θ - logisticEuclidReadout N₁ x' θ') 0| ≤
      Real.sqrt (N₁ + 1) * ‖θ - θ'‖ := by
    rw [hnorm_fin1]; exact norm_logisticEuclidReadout_sub_right_le hx' θ θ'
  let C : ℝ := max a₂ (1 / 4) / a₂ * (Real.exp (a₂ * Real.sqrt N₁ * T) - 1)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt N₁ := Real.one_le_sqrt.mpr (by exact_mod_cast hN₁)
  have hexp : a₂ * Real.sqrt N₁ * T ≤ Real.exp (a₂ * Real.sqrt N₁ * T) - 1 := by
    linarith [Real.add_one_le_exp (a₂ * Real.sqrt N₁ * T)]
  have hC_ge : (1 / 4 : ℝ) * T ≤ C := calc
    (1 / 4 : ℝ) * T ≤ (1 / 4 : ℝ) * (Real.sqrt N₁ * T) := by nlinarith
    _ = ((1 / 4 : ℝ) / a₂) * (a₂ * Real.sqrt N₁ * T) := by field_simp [ha₂.ne']
    _ ≤ (max a₂ (1 / 4) / a₂) * (Real.exp (a₂ * Real.sqrt N₁ * T) - 1) :=
      mul_le_mul (div_le_div_of_nonneg_right (le_max_right a₂ (1 / 4)) ha₂.le) hexp
        (by positivity) (by positivity)
  have hx_diff : ‖x - x'‖ ≤ (C + 1) * ‖θ - θ'‖ := by
    have hC0 : 0 ≤ C := by linarith
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∑ j : Fin N₁, ((x - x') j) ^ 2 ≤ ((1 / 4 * T) ^ 2 + (1 / 4 : ℝ) ^ 2) *
        ∑ j : Fin N₁, ((nnParamW₁ θ j - nnParamW₁ θ' j) ^ 2 +
          (nnParamb₁ θ j - nnParamb₁ θ' j) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hmvt := abs_sigmoid_sub_sigmoid_le
        (nnParamW₁ θ j * t + nnParamb₁ θ j) (nnParamW₁ θ' j * t + nnParamb₁ θ' j)
      have harg : |(nnParamW₁ θ j * t + nnParamb₁ θ j) - (nnParamW₁ θ' j * t + nnParamb₁ θ' j)| ≤
          T * |nnParamW₁ θ j - nnParamW₁ θ' j| + |nnParamb₁ θ j - nnParamb₁ θ' j| := by
        rw [show (nnParamW₁ θ j * t + nnParamb₁ θ j) - (nnParamW₁ θ' j * t + nnParamb₁ θ' j) =
          (nnParamW₁ θ j - nnParamW₁ θ' j) * t + (nnParamb₁ θ j - nnParamb₁ θ' j) by ring]
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        rw [abs_mul, abs_of_nonneg ht.1, mul_comm]
        exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      have hs : |(x - x') j| ≤ (1 / 4 * T) * |nnParamW₁ θ j - nnParamW₁ θ' j| +
          (1 / 4 : ℝ) * |nnParamb₁ θ j - nnParamb₁ θ' j| := by dsimp [x, x']; linarith
      refine ((sq_abs ((x - x') j)).symm.trans_le
        ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hs)).trans ?_
      have hcs2 := sq_nonneg ((1 / 4 * T) * |nnParamb₁ θ j - nnParamb₁ θ' j| -
        (1 / 4 : ℝ) * |nnParamW₁ θ j - nnParamW₁ θ' j|)
      rw [← sq_abs (nnParamW₁ θ j - nnParamW₁ θ' j), ← sq_abs (nnParamb₁ θ j - nnParamb₁ θ' j)]
      nlinarith
    have hsub_sum : ∑ j : Fin N₁, ((nnParamW₁ θ j - nnParamW₁ θ' j) ^ 2 +
        (nnParamb₁ θ j - nnParamb₁ θ' j) ^ 2) ≤ ‖θ - θ'‖ ^ 2 := by
      rw [Finset.sum_add_distrib, norm_sub_nnParam_sq]
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
        sq_nonneg (nnParamW₂ θ j - nnParamW₂ θ' j), sq_nonneg (nnParamb₂ θ - nnParamb₂ θ')]
    exact hcoord.trans (mul_le_mul (by nlinarith) hsub_sum
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _))
  rw [hsplit]; refine (abs_add_le _ _).trans ?_
  have hp1' : |(logisticEuclidReadout N₁ x θ - logisticEuclidReadout N₁ x' θ) 0| ≤
      (a₁ * Real.sqrt N₁) * ((C + 1) * ‖θ - θ'‖) :=
    hp1.trans (mul_le_mul_of_nonneg_left hx_diff (by positivity))
  rw [← mul_assoc (a₁ * Real.sqrt N₁)] at hp1'
  linarith

end Papers.arxiv_2312_06857
