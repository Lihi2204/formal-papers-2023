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

public import PaperLib.Analysis.Approximation.BarronRidge
public import Papers.arxiv_2306_01335.AffineSoftTSVD
public import Papers.arxiv_2306_01335.DiagonalFilter

/-!
# Linear Diagonal iResNet with ReLU Activation

Formalizes Subsection 4.3 and Appendix A.3 of
Arndt–Denker–Dittmer–Heilenkötter–Iske–Kluth–Maass–Nickel (*Invertible residual networks in the
context of regularization theory for linear inverse problems*, `arXiv:2306.01335`) under
standard Lean axioms:

1. **Architecture and Lipschitz characterization (`reluDiagMap`, `reluLinearResidual`)**:
   componentwise ReLU map `reluDiagMap v`, shallow bias-free residual `reluLinearResidual v W`,
   diagonal operator representation, and exact Lipschitz equivalences `lipschitzWith_relu_mul_iff`
   and `lipschitzWith_reluLinearResidual_iff`.
2. **Training optimality, sharp uniqueness repair, and data-dependent filter**:
   coordinate series `reluLinear_approxTrainingLoss_hasSum`, unconditional global optimality
   `isMinOn_reluLinear_approxTrainingLoss` of `diagAffineWeightOpt σ L` under `‖Atilde‖ ≤ 1`,
   sharp uniqueness (`isMinOn_and_unique_reluLinear_approxTrainingLoss` and `< 1` corollary), and
   filter expansions via `reluDataDepFilter` and `dataDepFilterF`.
3. **Approximation property set and convergence**:
   exact characterization `approxPropertySet_reluLinearOpt_eq` (`x ∈ (ker Atilde)ᗮ` with
   `∀ j, σ j < 1 → 0 ≤ ⟪x, v j⟫_ℝ`), nonnegative-cone and compact specializations, genuine
   `harmonicSvdOp` counterexamples, and convergence `tendsto_iResNetReconstruct_reluLinearOpt`.

## Main declarations

* `reluDiagMap`, `reluDiagMap_def`, `reluDiagMap_apply`, `hasSum_reluDiagMap`,
  `lipschitzWith_reluDiagMap`, `reluLinearResidual`, `reluLinearResidual_def`,
  `reluLinearResidual_apply`, `reluLinearResidual_orthonormalDiagOp`,
  `lipschitzWith_relu_mul_iff`, `lipschitzWith_reluLinearResidual_iff`,
  `lipschitzWith_reluLinearOpt`.
* `reluLinear_approxTrainingLoss_hasSum`, `isMinOn_reluLinear_approxTrainingLoss`,
  `isMinOn_and_unique_reluLinear_approxTrainingLoss`,
  `isMinOn_and_unique_reluLinear_approxTrainingLoss_of_lt_one`,
  `not_unique_reluLinear_approxTrainingLoss_harmonicSvdOp`.
* `reluDataDepFilter`, `reluDataDepFilter_def`, `reluDataDepFilter_apply`,
  `sub_max_zero_mul_eq_min`, `iResNetInv_relu_diagAffineWeightOpt`,
  `hasSum_iResNetInv_reluLinearOpt`, `hasSum_iResNetReconstruct_reluLinearOpt`,
  `hasSum_iResNetReconstruct_reluLinearOpt_F`.
* `reluLinearResidual_opt_eq_diagOp`, `approxPropertySet_reluLinearOpt_eq`,
  `approxPropertySet_reluLinearOpt_eq_nonneg_cone`,
  `approxPropertySet_reluLinearOpt_of_isCompact`, `mem_approxPropertySet_neg_basis_harmonicSvdOp`,
  `tendsto_iResNetReconstruct_reluLinearOpt`.

## Source correspondence

Corresponds to `main_1.tex` (`arXiv:2306.01335`) Subsection 4.3
(lines 1024–1066) and Appendix A.3 (`\label{sec:proof_of_linear_with_relu}`, lines 2356–2409):
- `\label{lem:linear_with_relu}` (Lemma 4.4), `(4.16)`, and Appendix A.3: `reluDiagMap` through
  `hasSum_iResNetReconstruct_reluLinearOpt_F`.
- `(4.17)` (lines 1061–1065): `reluLinearResidual_opt_eq_diagOp` through
  `tendsto_iResNetReconstruct_reluLinearOpt`.

## Formalization Notes

* **Uniqueness at `σ_j = 1` in Lemma 4.4 (`\label{lem:linear_with_relu}`, `arXiv:2306.01335`)**:
  Under `‖Atilde‖ ≤ 1` (e.g. `‖Atilde‖ = 1`), `σ_j = 1` can occur while Appendix A.3 (line 2374)
  assumes `1 - σ_j^2 > 0`. If `σ_j = 1`, `0 < L < 1`, and `0 ≤ ⟪xData i, v j⟫_ℝ` for all `i`, any
  `w_j ∈ [-L, 0]` attains the global minimum
  (`not_unique_reluLinear_approxTrainingLoss_harmonicSvdOp`); uniqueness holds under
  `L = 0 ∨ ∀ j, σ j < 1 ∨ ∃ i, ⟪xData i, v j⟫_ℝ < 0`.
* **Unit singular value coordinates in `(4.17)` (`arXiv:2306.01335`, line 1063)**:
  When `σ_j = 1`, `diagAffineWeightOpt σ L j = 0` for `L ∈ [0, 1)`, imposing no sign constraint
  on `⟪x, v j⟫_ℝ` (`mem_approxPropertySet_neg_basis_harmonicSvdOp`); `(4.17)` holds verbatim when
  `∀ j, σ j < 1` (`approxPropertySet_reluLinearOpt_eq_nonneg_cone`).
-/

public section

namespace Papers.arxiv_2306_01335

open Filter Topology
open ContinuousLinearMap (harmonicSvdOp isCompactOperator_harmonicSvdOp_and_norm
  isSVD_harmonicSvdOp opNorm_le_bound)
open InnerProductSpace (hasSum_orthonormalDiagMap inner_orthonormalDiagMap inner_orthonormalDiagOp
  lipschitzWith_orthonormalDiagMap norm_sq_eq_starProjection_orthogonal_add_tsum_inner_sq
  orthonormalDiagMap orthonormalDiagMap_def orthonormalDiagOp orthonormalDiagOp_congr
  orthonormalDiagOp_eq_orthonormalDiagMap summable_orthonormalDiagMap_of_lipschitz)
open scoped InnerProductSpace NNReal

/-! ### 1. ReLU Diagonal Architecture and Lipschitz Characterization -/

section Architecture

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Diagonal ReLU activation map `x ↦ ∑' j, Real.relu ⟪x, v j⟫_ℝ • v j` along a family `v`. -/
noncomputable def reluDiagMap (v : ι → X) (x : X) : X :=
  orthonormalDiagMap v (fun _ ↦ Real.relu) x

/-- Definitional formula for `reluDiagMap`. -/
theorem reluDiagMap_def (v : ι → X) :
    reluDiagMap v = orthonormalDiagMap v (fun _ ↦ Real.relu) := by rfl

/-- Evaluation formula for `reluDiagMap`. -/
@[simp, grind =]
theorem reluDiagMap_apply (v : ι → X) (x : X) :
    reluDiagMap v x = orthonormalDiagMap v (fun _ ↦ Real.relu) x := by rfl

/-- Unconditional series expansion `∑' j, max 0 ⟪x, v j⟫_ℝ • v j` of `reluDiagMap v x`. -/
theorem hasSum_reluDiagMap [CompleteSpace X] {v : ι → X} (hv : Orthonormal ℝ v) (x : X) :
    HasSum (fun j ↦ max 0 ⟪x, v j⟫_ℝ • v j) (reluDiagMap v x) := by
  have hg0 : Summable fun _ : ι ↦ Real.relu 0 ^ 2 := by simp [Real.relu_zero]
  have hsum := hasSum_orthonormalDiagMap hv
    (summable_orthonormalDiagMap_of_lipschitz hv (fun _ ↦ Real.lipschitzWith_relu) hg0 x)
  rw [reluDiagMap_apply]
  exact hsum.congr_fun fun j ↦ by rw [Real.relu_def]

/-- `reluDiagMap v` is `1`-Lipschitz whenever `v : ι → X` is orthonormal. -/
theorem lipschitzWith_reluDiagMap [CompleteSpace X] {v : ι → X} (hv : Orthonormal ℝ v) :
    LipschitzWith 1 (reluDiagMap v) := by
  rw [reluDiagMap_def]
  exact lipschitzWith_orthonormalDiagMap hv (fun _ ↦ Real.lipschitzWith_relu)
    (by simp [Real.relu_zero])

/-- Bias-free shallow ReLU residual map `x ↦ reluDiagMap v (W x)` parameterized by `W`. -/
noncomputable def reluLinearResidual (v : ι → X) (W : X →L[ℝ] X) (x : X) : X :=
  reluDiagMap v (W x)

/-- Definitional formula for `reluLinearResidual`. -/
theorem reluLinearResidual_def (v : ι → X) (W : X →L[ℝ] X) :
    reluLinearResidual v W = fun x ↦ reluDiagMap v (W x) := by rfl

/-- Evaluation formula for `reluLinearResidual`. -/
@[simp, grind =]
theorem reluLinearResidual_apply (v : ι → X) (W : X →L[ℝ] X) (x : X) :
    reluLinearResidual v W x = reluDiagMap v (W x) := by rfl

/-- For `W = orthonormalDiagOp hv w hw`, `reluLinearResidual v W` coincides with
`orthonormalDiagMap v (fun j t ↦ Real.relu (w j * t))`. -/
theorem reluLinearResidual_orthonormalDiagOp [CompleteSpace X] {v : ι → X}
    (hv : Orthonormal ℝ v) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)) :
    reluLinearResidual v (orthonormalDiagOp hv w hw) =
      orthonormalDiagMap v (fun j t ↦ Real.relu (w j * t)) := by
  ext x
  rw [reluLinearResidual_apply, reluDiagMap_apply,
    congrFun (orthonormalDiagMap_def v (fun _ ↦ Real.relu)) _,
    congrFun (orthonormalDiagMap_def v (fun j t ↦ Real.relu (w j * t))) x]
  exact tsum_congr fun j ↦ by rw [inner_orthonormalDiagOp hv w hw x j]

/-- Exact scalar Lipschitz characterization: `t ↦ Real.relu (w * t)` is `L`-Lipschitz iff
`|w| ≤ L`. -/
theorem lipschitzWith_relu_mul_iff (w : ℝ) (L : ℝ≥0) :
    LipschitzWith L (fun t ↦ Real.relu (w * t)) ↔ |w| ≤ (L : ℝ) := by
  constructor
  · intro hLip
    rcases le_or_gt 0 w with hw | hw
    · simpa [Real.relu_of_nonneg hw, Real.relu_zero, Real.dist_eq, abs_of_nonneg hw] using
        hLip.dist_le_mul 1 0
    · have hneg : 0 ≤ -(w) := by linarith
      simpa [Real.relu_of_nonneg hneg, Real.relu_zero, Real.dist_eq, abs_of_neg hw] using
        hLip.dist_le_mul (-1) 0
  · intro hw
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact (Real.abs_relu_sub_relu_le _ _).trans <| by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)

/-- Exact operator Lipschitz characterization of `reluLinearResidual` at a diagonal operator. -/
theorem lipschitzWith_reluLinearResidual_iff [CompleteSpace X] {v : ι → X}
    (hv : Orthonormal ℝ v) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)) (L : ℝ≥0) :
    LipschitzWith L (reluLinearResidual v (orthonormalDiagOp hv w hw)) ↔
      ∀ j, |w j| ≤ (L : ℝ) := by
  rw [reluLinearResidual_orthonormalDiagOp hv w hw,
    lipschitzWith_orthonormalDiagMap_iff hv (by simp [Real.relu_zero])]
  exact forall_congr' fun j ↦ lipschitzWith_relu_mul_iff (w j) L

/-- Under `‖Atilde‖ ≤ 1` and `0 ≤ L`, the optimal ReLU diagonal residual map is `L`-Lipschitz. -/
theorem lipschitzWith_reluLinearOpt {Y : Type*} [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith L.toNNReal (reluLinearResidual v
      (orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ L)
        (bddAbove_abs_diagAffineWeightOpt h L))) := by
  rw [lipschitzWith_reluLinearResidual_iff]
  intro j; rw [Real.coe_toNNReal L hL]; exact abs_diagAffineWeightOpt_le h hnorm hL j

end Architecture

/-! ### 2. Training Optimality, Uniqueness Repair, and Data-Dependent Filter -/

section TrainingAndFilter

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem hasSum_norm_sq_reluLinear_res {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) (x : X) :
    let W := orthonormalDiagOp h.orthonormal_right w hw
    HasSum (fun j ↦ ((1 - σ j ^ 2) * ⟪x, v j⟫_ℝ - max 0 (w j * ⟪x, v j⟫_ℝ)) ^ 2)
      (‖iResNetPhi (reluLinearResidual v W) x - gramOp Atilde x‖ ^ 2 -
        ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection x‖ ^ 2) := by
  intro W
  let z := iResNetPhi (reluLinearResidual v W) x - gramOp Atilde x
  have hf_orth : reluLinearResidual v W x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ :=
    orthonormalDiagMap_mem_orthogonal_ker h (fun _ ↦ Real.relu) (W x)
  have hA_orth : gramOp Atilde x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ :=
    h.closure_span_right_eq_orthogonal_ker ▸
      (mem_closure_span_iff_hasSum h.orthonormal_right _).mpr
        ⟨fun j ↦ σ j ^ 2 * ⟪x, v j⟫_ℝ, gramOp_def Atilde ▸ h.hasSum_gram_apply x⟩
  have hpyth := norm_sq_eq_starProjection_orthogonal_add_tsum_inner_sq h.orthonormal_right z
  simp only [h.orthogonal_span_right, z, iResNetPhi_apply, map_sub,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hf_orth,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hA_orth, sub_zero] at hpyth
  rw [show ‖z‖ ^ 2 - ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection x‖ ^ 2 =
      ∑' j, ⟪z, v j⟫_ℝ ^ 2 by dsimp only [z]; rw [iResNetPhi_apply]; linarith]
  have hz_sum : Summable fun j ↦ ⟪z, v j⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
      h.orthonormal_right.inner_products_summable z
  have hg_sum := summable_orthonormalDiagMap_of_lipschitz h.orthonormal_right
    (fun _ ↦ Real.lipschitzWith_relu) (by simp [Real.relu_zero]) (W x)
  refine hz_sum.hasSum.congr_fun fun j ↦ ?_
  dsimp only [z]
  rw [inner_sub_left, iResNetPhi_apply, inner_sub_left, reluLinearResidual_apply,
    reluDiagMap_apply, inner_orthonormalDiagMap h.orthonormal_right hg_sum j,
    inner_orthonormalDiagOp h.orthonormal_right w hw x j, Real.relu_def, inner_gramOp_right h]
  ring

/-- Exact coordinate series expansion of `approxTrainingLoss` for a shallow ReLU diagonal
residual network. -/
theorem reluLinear_approxTrainingLoss_hasSum {N : ℕ} {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (xData : Fin N → X) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) :
    let W := orthonormalDiagOp h.orthonormal_right w hw
    HasSum (fun j ↦ ∑ i : Fin N,
        ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ - max 0 (w j * ⟪xData i, v j⟫_ℝ)) ^ 2)
      ((N : ℝ) * approxTrainingLoss Atilde (reluLinearResidual v W) xData -
        ∑ i : Fin N, ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection (xData i)‖ ^ 2) := by
  intro W
  have htot : (∑ i : Fin N, (‖iResNetPhi (reluLinearResidual v W) (xData i) -
        gramOp Atilde (xData i)‖ ^ 2 -
        ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection (xData i)‖ ^ 2)) =
      (N : ℝ) * approxTrainingLoss Atilde (reluLinearResidual v W) xData -
        ∑ i : Fin N, ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection (xData i)‖ ^ 2 := by
    rw [Finset.sum_sub_distrib, approxTrainingLoss_def]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hN)]
  rw [← htot]
  exact hasSum_sum fun i _ ↦ hasSum_norm_sq_reluLinear_res h w hw (xData i)

private theorem relu_coord_term_le_and_eq {t L w : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (hw : |w| ≤ L)
    (a : ℝ) :
    (t * a - max 0 (min t L * a)) ^ 2 ≤ (t * a - max 0 (w * a)) ^ 2 ∧
      ((t * a - max 0 (w * a)) ^ 2 ≤ (t * a - max 0 (min t L * a)) ^ 2 →
        (0 < a → max 0 w = min t L) ∧ (a < 0 → 0 ≤ w)) := by
  have hw_opt_nn : 0 ≤ min t L := le_min ht hL
  have hw_le_L : max 0 w ≤ L := max_le hL ((le_abs_self w).trans hw)
  rcases le_or_gt a 0 with ha | ha
  · have hopt0 : max 0 (min t L * a) = 0 :=
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos hw_opt_nn ha)
    have hp : 0 ≤ -(t * a) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht ha)
    have hq : 0 ≤ max 0 (w * a) := le_max_left _ _
    refine ⟨by rw [hopt0, sub_zero]; nlinarith,
      fun hrev ↦ ⟨fun hpos ↦ absurd hpos (not_lt.mpr ha), fun hneg ↦ ?_⟩⟩
    rw [hopt0, sub_zero] at hrev
    have hq0 : max 0 (w * a) = 0 := by nlinarith
    nlinarith [le_max_right 0 (w * a)]
  · have hopt_mul : max 0 (min t L * a) = min t L * a := max_eq_right (mul_nonneg hw_opt_nn ha.le)
    have hw_mul : max 0 (w * a) = max 0 w * a := by
      simpa only [Real.relu_def, mul_comm a] using Real.relu_smul_of_nonneg ha.le w
    have hbase : (t - min t L) ^ 2 ≤ (t - max 0 w) ^ 2 ∧
        ((t - max 0 w) ^ 2 ≤ (t - min t L) ^ 2 → max 0 w = min t L) := by
      rcases le_total t L with htL | hLt
      · rw [min_eq_left htL, sub_self, zero_pow two_ne_zero]
        exact ⟨sq_nonneg _, fun hle0 ↦ by
          linarith [sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))]⟩
      · rw [min_eq_right hLt]
        have hpos : 0 ≤ t - L := sub_nonneg.mpr hLt
        have hsub : t - L ≤ t - max 0 w := sub_le_sub_left hw_le_L t
        exact ⟨pow_le_pow_left₀ hpos hsub 2, fun hsq ↦ by
          linarith [(pow_le_pow_iff_left₀ (hpos.trans hsub) hpos two_ne_zero).mp hsq]⟩
    have hfac1 : (t * a - max 0 (min t L * a)) ^ 2 = (t - min t L) ^ 2 * a ^ 2 := by
      rw [hopt_mul]; ring
    have hfac2 : (t * a - max 0 (w * a)) ^ 2 = (t - max 0 w) ^ 2 * a ^ 2 := by rw [hw_mul]; ring
    refine ⟨by rw [hfac1, hfac2]; exact mul_le_mul_of_nonneg_right hbase.1 (sq_nonneg a),
      fun hrev ↦ ⟨fun _ ↦ ?_, fun hneg ↦ absurd ha (not_lt.mpr hneg.le)⟩⟩
    rw [hfac1, hfac2] at hrev
    exact hbase.2 (le_of_mul_le_mul_right hrev (sq_pos_of_pos ha))

/-- Unconditional global training optimality of `WOpt` with `w_j = min (1 - σ_j^2) L` for the
shallow ReLU diagonal residual network under `‖Atilde‖ ≤ 1` and `L ∈ [0, 1)`. -/
theorem isMinOn_reluLinear_approxTrainingLoss {N : ℕ} {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1)
    {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1) (xData : Fin N → X) :
    let WOpt := orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ L)
      (bddAbove_abs_diagAffineWeightOpt h L)
    let C := {W : X →L[ℝ] X | IsDiagLinearParam h.orthonormal_right W ∧
      LipschitzWith L.toNNReal (reluLinearResidual v W)}
    WOpt ∈ C ∧
      IsMinOn (fun W ↦ approxTrainingLoss Atilde (reluLinearResidual v W) xData) C WOpt := by
  intro WOpt C
  refine ⟨⟨(isDiagLinearParam_iff h.orthonormal_right WOpt).mpr ⟨diagAffineWeightOpt σ L,
      bddAbove_abs_diagAffineWeightOpt h L, rfl⟩, lipschitzWith_reluLinearOpt h hnorm hL.1⟩, ?_⟩
  rintro W ⟨hW, hLip⟩
  obtain ⟨w, hw, rfl⟩ := (isDiagLinearParam_iff h.orthonormal_right W).mp hW
  rcases eq_or_ne N 0 with rfl | hN
  · simp [approxTrainingLoss_def]
  · have hwL : ∀ j, |w j| ≤ L := by
      simpa only [Real.coe_toNNReal L hL.1] using
        (lipschitzWith_reluLinearResidual_iff h.orthonormal_right w hw L.toNNReal).mp hLip
    have hle_sum := hasSum_le
      (fun j ↦ Finset.sum_le_sum fun i _ ↦ by
        rw [diagAffineWeightOpt_apply]
        exact (relu_coord_term_le_and_eq
          (sub_nonneg.mpr (h.singularValue_sq_le_one hnorm j)) hL.1 (hwL j) _).1)
      (reluLinear_approxTrainingLoss_hasSum h xData (diagAffineWeightOpt σ L)
        (bddAbove_abs_diagAffineWeightOpt h L))
      (reluLinear_approxTrainingLoss_hasSum h xData w hw)
    exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))

private theorem eq_diagAffineWeightOpt_of_le_approxTrainingLoss {N : ℕ} [NeZero N]
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1)
    (xData : Fin N → X) (hpos : ∀ j, ∃ i : Fin N, 0 < ⟪xData i, v j⟫_ℝ)
    (huniq : L = 0 ∨ ∀ j, σ j < 1 ∨ ∃ i : Fin N, ⟪xData i, v j⟫_ℝ < 0)
    {W : X →L[ℝ] X}
    (hW : IsDiagLinearParam h.orthonormal_right W)
    (hLip : LipschitzWith L.toNNReal (reluLinearResidual v W))
    (hle : approxTrainingLoss Atilde (reluLinearResidual v W) xData ≤
      approxTrainingLoss Atilde (reluLinearResidual v (orthonormalDiagOp h.orthonormal_right
        (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L))) xData) :
    W = orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ L)
      (bddAbove_abs_diagAffineWeightOpt h L) := by
  obtain ⟨w, hw, rfl⟩ := (isDiagLinearParam_iff h.orthonormal_right W).mp hW
  have hwL : ∀ j, |w j| ≤ L := by
    simpa only [Real.coe_toNNReal L hL.1] using
      (lipschitzWith_reluLinearResidual_iff h.orthonormal_right w hw L.toNNReal).mp hLip
  have hOpt_sum := reluLinear_approxTrainingLoss_hasSum h xData (diagAffineWeightOpt σ L)
    (bddAbove_abs_diagAffineWeightOpt h L)
  have hW_sum := reluLinear_approxTrainingLoss_hasSum h xData w hw
  have hterm_le : ∀ j (i : Fin N),
      ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ -
          max 0 (diagAffineWeightOpt σ L j * ⟪xData i, v j⟫_ℝ)) ^ 2 ≤
        ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ - max 0 (w j * ⟪xData i, v j⟫_ℝ)) ^ 2 := fun j i ↦ by
    rw [diagAffineWeightOpt_apply]
    exact (relu_coord_term_le_and_eq
      (sub_nonneg.mpr (h.singularValue_sq_le_one hnorm j)) hL.1 (hwL j) _).1
  have hcoord_le : ∀ j, (∑ i : Fin N, ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ -
        max 0 (diagAffineWeightOpt σ L j * ⟪xData i, v j⟫_ℝ)) ^ 2) ≤
      ∑ i : Fin N, ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ - max 0 (w j * ⟪xData i, v j⟫_ℝ)) ^ 2 :=
    fun j ↦ Finset.sum_le_sum fun i _ ↦ hterm_le j i
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsub_sum := hW_sum.summable.sub hOpt_sum.summable
  have hdiff_zero : ∑' j, ((∑ i : Fin N, ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ -
        max 0 (w j * ⟪xData i, v j⟫_ℝ)) ^ 2) -
      ∑ i : Fin N, ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ -
        max 0 (diagAffineWeightOpt σ L j * ⟪xData i, v j⟫_ℝ)) ^ 2) = 0 := by
    rw [hW_sum.summable.tsum_sub hOpt_sum.summable]
    have hsum_le := hOpt_sum.summable.tsum_le_tsum hcoord_le hW_sum.summable
    rw [hOpt_sum.tsum_eq, hW_sum.tsum_eq] at hsum_le ⊢
    nlinarith
  refine orthonormalDiagOp_congr h.orthonormal_right hw
    (bddAbove_abs_diagAffineWeightOpt h L) fun j ↦ ?_
  have hj_zero : (∑ i : Fin N, ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ -
        max 0 (w j * ⟪xData i, v j⟫_ℝ)) ^ 2) -
      ∑ i : Fin N, ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ -
        max 0 (diagAffineWeightOpt σ L j * ⟪xData i, v j⟫_ℝ)) ^ 2 = 0 :=
    le_antisymm ((hsub_sum.le_tsum j fun k _ ↦ sub_nonneg.mpr (hcoord_le k)).trans_eq hdiff_zero)
      (sub_nonneg.mpr (hcoord_le j))
  have hall_eq : ∀ i : Fin N, ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ -
        max 0 (w j * ⟪xData i, v j⟫_ℝ)) ^ 2 ≤
      ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ -
        max 0 (diagAffineWeightOpt σ L j * ⟪xData i, v j⟫_ℝ)) ^ 2 := fun i ↦ by
    rw [← Finset.sum_sub_distrib] at hj_zero
    linarith [(Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ sub_nonneg.mpr (hterm_le j k))).mp hj_zero i (Finset.mem_univ i)]
  obtain ⟨i_pos, hi_pos⟩ := hpos j
  have hmax_eq : max 0 (w j) = diagAffineWeightOpt σ L j := by
    have heq := hall_eq i_pos
    rw [diagAffineWeightOpt_apply] at heq ⊢
    exact ((relu_coord_term_le_and_eq (sub_nonneg.mpr (h.singularValue_sq_le_one hnorm j))
      hL.1 (hwL j) _).2 heq).1 hi_pos
  rcases eq_or_lt_of_le hL.1 with rfl | hL_pos
  · rw [abs_nonpos_iff.mp (hwL j), diagAffineWeightOpt_apply,
      min_eq_right (sub_nonneg.mpr (h.singularValue_sq_le_one hnorm j))]
  · rcases huniq with rfl | huniq_j
    · linarith
    · rcases huniq_j j with hσ_lt | ⟨i_neg, hi_neg⟩
      · have hopt_pos : 0 < diagAffineWeightOpt σ L j := by
          rw [diagAffineWeightOpt_apply]
          exact lt_min (by nlinarith [h.singularValue_pos j]) hL_pos
        have hw_pos : 0 < w j := by
          by_contra hle0; rw [max_eq_left (not_lt.mp hle0)] at hmax_eq; linarith
        rwa [max_eq_right hw_pos.le] at hmax_eq
      · have heq := hall_eq i_neg; rw [diagAffineWeightOpt_apply] at heq
        rwa [max_eq_right (((relu_coord_term_le_and_eq
          (sub_nonneg.mpr (h.singularValue_sq_le_one hnorm j)) hL.1 (hwL j) _).2 heq).2 hi_neg)]
          at hmax_eq

/-- Repaired global optimality and uniqueness for the shallow ReLU diagonal residual network:
under `‖Atilde‖ ≤ 1`, `L ∈ [0, 1)`, `N ≠ 0`, `∀ j, ∃ i, 0 < ⟪xData i, v j⟫_ℝ`, and
`L = 0 ∨ ∀ j, σ j < 1 ∨ ∃ i, ⟪xData i, v j⟫_ℝ < 0`, `WOpt` is the unique global minimizer. -/
theorem isMinOn_and_unique_reluLinear_approxTrainingLoss {N : ℕ} [NeZero N]
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1)
    (xData : Fin N → X) (hpos : ∀ j, ∃ i : Fin N, 0 < ⟪xData i, v j⟫_ℝ)
    (huniq : L = 0 ∨ ∀ j, σ j < 1 ∨ ∃ i : Fin N, ⟪xData i, v j⟫_ℝ < 0) :
    let WOpt := orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ L)
      (bddAbove_abs_diagAffineWeightOpt h L)
    let C : Set (X →L[ℝ] X) :=
      {W | IsDiagLinearParam h.orthonormal_right W ∧
        LipschitzWith L.toNNReal (reluLinearResidual v W)}
    WOpt ∈ C ∧ IsMinOn (fun W ↦ approxTrainingLoss Atilde (reluLinearResidual v W) xData) C WOpt ∧
      ∀ W ∈ C, approxTrainingLoss Atilde (reluLinearResidual v W) xData ≤
        approxTrainingLoss Atilde (reluLinearResidual v WOpt) xData → W = WOpt := by
  obtain ⟨hmem, hmin⟩ := isMinOn_reluLinear_approxTrainingLoss h hnorm hL xData
  exact ⟨hmem, hmin, fun _ ⟨hW, hLip⟩ hle ↦
    eq_diagAffineWeightOpt_of_le_approxTrainingLoss h hnorm hL xData hpos huniq hW hLip hle⟩

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem opNorm_le_one_of_singularValue_le_one {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (hσ : ∀ j, σ j ≤ 1) : ‖Atilde‖ ≤ 1 := by
  refine opNorm_le_bound Atilde zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hx_sum : Summable fun j ↦ ⟪x, v j⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
      h.orthonormal_right.inner_products_summable x
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp <|
    (hasSum_le (fun j ↦ by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (by nlinarith [h.singularValue_nonneg j, hσ j] : σ j ^ 2 ≤ 1) (sq_nonneg _))
      (h.hasSum_apply_norm_sq x) hx_sum.hasSum).trans
      (by simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
        h.orthonormal_right.tsum_inner_products_le x)

/-- Clean uniqueness specialization when all singular values satisfy `σ j < 1`. -/
theorem isMinOn_and_unique_reluLinear_approxTrainingLoss_of_lt_one {N : ℕ} [NeZero N]
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hσ_lt : ∀ j, σ j < 1) {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1)
    (xData : Fin N → X) (hpos : ∀ j, ∃ i : Fin N, 0 < ⟪xData i, v j⟫_ℝ) :
    let WOpt := orthonormalDiagOp h.orthonormal_right
      (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L)
    let C := {W : X →L[ℝ] X | IsDiagLinearParam h.orthonormal_right W ∧
      LipschitzWith L.toNNReal (reluLinearResidual v W)}
    WOpt ∈ C ∧
      IsMinOn (fun W ↦ approxTrainingLoss Atilde (reluLinearResidual v W) xData) C WOpt ∧
      ∀ W ∈ C, approxTrainingLoss Atilde (reluLinearResidual v W) xData ≤
        approxTrainingLoss Atilde (reluLinearResidual v WOpt) xData → W = WOpt :=
  isMinOn_and_unique_reluLinear_approxTrainingLoss h
    (opNorm_le_one_of_singularValue_le_one h fun j ↦ (hσ_lt j).le) hL xData hpos
    (Or.inr fun j ↦ Or.inl (hσ_lt j))

/-- Genuine-carrier counterexample on `harmonicSvdOp` (`lp (fun _ : ℕ ↦ ℝ) 2`, compact with
`‖harmonicSvdOp‖ = 1`): for every `L ∈ (0, 1)`, there exist a strictly positive dataset and
`WAlt ≠ WOpt` in `C` attaining the exact same global minimum training loss as `WOpt`. -/
theorem not_unique_reluLinear_approxTrainingLoss_harmonicSvdOp {L : ℝ}
    (hL : L ∈ Set.Ioo (0 : ℝ) 1) :
    let h := isSVD_harmonicSvdOp
    let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := HilbertBasis.stdL2Basis
    let σ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let WOpt := orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ L)
      (bddAbove_abs_diagAffineWeightOpt h L)
    let C := {W : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 |
      IsDiagLinearParam h.orthonormal_right W ∧ LipschitzWith L.toNNReal (reluLinearResidual v W)}
    IsCompactOperator harmonicSvdOp ∧ ‖harmonicSvdOp‖ = 1 ∧
      ∃ xData : Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2, (∀ j : ℕ, ∃ i : Fin 1, 0 < ⟪xData i, v j⟫_ℝ) ∧
        ∃ WAlt ∈ C, WAlt ≠ WOpt ∧
          approxTrainingLoss harmonicSvdOp (reluLinearResidual v WAlt) xData =
            approxTrainingLoss harmonicSvdOp (reluLinearResidual v WOpt) xData := by
  intro h v σ WOpt C
  obtain ⟨hcomp, hnorm_eq⟩ := isCompactOperator_harmonicSvdOp_and_norm
  have hmem_lp : Memℓp (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) 2 := by
    refine memℓp_gen ((summable_geometric_of_lt_one (r := (4⁻¹ : ℝ))
      (by norm_num) (by norm_num)).congr fun n ↦ ?_)
    have hnn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n := by positivity
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg hnn, Real.rpow_two,
      ← pow_right_comm]
    norm_num
  let xPos : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ (2⁻¹ : ℝ) ^ n, hmem_lp⟩
  let xData : Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ ↦ xPos
  have hinner_v : ∀ (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ), ⟪x, v n⟫_ℝ = x n := fun x n ↦ by
    rw [real_inner_comm, ← HilbertBasis.repr_apply_apply, HilbertBasis.stdL2Basis_repr_apply]
  let wAlt : ℕ → ℝ := fun n ↦ if n = 0 then -L else diagAffineWeightOpt σ L n
  have hwAlt_le : ∀ n, |wAlt n| ≤ L := fun n ↦ by
    dsimp only [wAlt]; split_ifs
    · rw [abs_neg, abs_of_pos hL.1]
    · exact abs_diagAffineWeightOpt_le h hnorm_eq.le hL.1.le n
  have hwAlt_bdd : BddAbove (Set.range fun n ↦ |wAlt n|) :=
    ⟨L, by rintro _ ⟨n, rfl⟩; exact hwAlt_le n⟩
  let WAlt := orthonormalDiagOp h.orthonormal_right wAlt hwAlt_bdd
  have hWAlt_mem : WAlt ∈ C :=
    ⟨(isDiagLinearParam_iff h.orthonormal_right WAlt).mpr ⟨wAlt, hwAlt_bdd, rfl⟩,
      (lipschitzWith_reluLinearResidual_iff h.orthonormal_right wAlt hwAlt_bdd _).mpr fun n ↦ by
        rw [Real.coe_toNNReal L hL.1.le]; exact hwAlt_le n⟩
  have hne : WAlt ≠ WOpt := fun heq ↦ by
    have h0 : ⟪WAlt (v 0), v 0⟫_ℝ = ⟪WOpt (v 0), v 0⟫_ℝ := by rw [heq]
    dsimp only [WAlt, WOpt] at h0
    rw [inner_orthonormalDiagOp, inner_orthonormalDiagOp, real_inner_self_eq_norm_sq,
      h.orthonormal_right.norm_eq_one 0, one_pow, mul_one, mul_one] at h0
    dsimp only [wAlt, σ] at h0
    simp only [↓reduceIte, diagAffineWeightOpt_apply, CharP.cast_eq_zero, zero_add, inv_one,
      one_pow, sub_self, min_eq_left hL.1.le] at h0
    linarith [hL.1]
  have hres_eq : reluLinearResidual v WAlt xPos = reluLinearResidual v WOpt xPos := by
    rw [congrFun (reluLinearResidual_orthonormalDiagOp h.orthonormal_right wAlt hwAlt_bdd) xPos,
      congrFun (reluLinearResidual_orthonormalDiagOp h.orthonormal_right
        (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L)) xPos,
      congrFun (orthonormalDiagMap_def v _) xPos, congrFun (orthonormalDiagMap_def v _) xPos]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      have hx0 : (xPos 0 : ℝ) = 1 := by change (2⁻¹ : ℝ) ^ 0 = 1; norm_num
      simp [wAlt, σ, hinner_v, hx0, diagAffineWeightOpt_apply, min_eq_left hL.1.le,
        Real.relu_of_nonpos (neg_nonpos.mpr hL.1.le), Real.relu_zero]
    · simp [wAlt, hn]
  refine ⟨hcomp, hnorm_eq, xData,
    fun j ↦ ⟨0, by rw [hinner_v]; change 0 < (2⁻¹ : ℝ) ^ j; positivity⟩, WAlt, hWAlt_mem, hne, ?_⟩
  simp only [approxTrainingLoss_def, iResNetPhi_apply, xData, hres_eq]

/-- Data-dependent spectral filter `r_L(u, s)` for the shallow ReLU diagonal residual network. -/
noncomputable def reluDataDepFilter (L u s : ℝ) : ℝ :=
  if 0 ≤ s then squaredSoftTSVDFilter L u else 1

/-- Definitional formula for `reluDataDepFilter`. -/
theorem reluDataDepFilter_def (L : ℝ) :
    reluDataDepFilter L = fun u s ↦ if 0 ≤ s then squaredSoftTSVDFilter L u else 1 := by rfl

/-- Evaluation formula for `reluDataDepFilter`. -/
@[simp, grind =]
theorem reluDataDepFilter_apply (L u s : ℝ) :
    reluDataDepFilter L u s = if 0 ≤ s then squaredSoftTSVDFilter L u else 1 := by rfl

/-- Scalar identity rewriting `t - max 0 (w * t)` as `min t ((1 - w) * t)` for all `w, t : ℝ`. -/
theorem sub_max_zero_mul_eq_min (w t : ℝ) :
    t - max 0 (w * t) = min t ((1 - w) * t) := by
  rcases le_total 0 (w * t) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]; ring
  · rw [max_eq_left h, sub_zero, min_eq_left (by linarith)]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Scalar fixed-point inversion of the optimal ReLU coordinate subnetwork. -/
theorem iResNetInv_relu_diagAffineWeightOpt {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ}
    (hL : L ∈ Set.Ico (0 : ℝ) 1) (j : ι) (s : ℝ) :
    let g : ℝ → ℝ := fun t ↦ Real.relu (diagAffineWeightOpt σ L j * t)
    have hg : LipschitzWith L.toNNReal g := (lipschitzWith_relu_mul_iff _ _).mpr
      (by rw [Real.coe_toNNReal L hL.1]; exact abs_diagAffineWeightOpt_le h hnorm hL.1 j)
    iResNetInv g (Real.toNNReal_lt_one.mpr hL.2) hg s = reluDataDepFilter L (σ j ^ 2) s * s := by
  intro g hg
  let tCand := reluDataDepFilter L (σ j ^ 2) s * s
  have hw_nn : 0 ≤ diagAffineWeightOpt σ L j := by
    rw [diagAffineWeightOpt_apply]
    exact le_min (sub_nonneg.mpr (h.singularValue_sq_le_one hnorm j)) hL.1
  have h1w : 1 - diagAffineWeightOpt σ L j = max (σ j ^ 2) (1 - L) := by
    rw [diagAffineWeightOpt_apply]
    rcases le_total (1 - σ j ^ 2) L with hle | hle
    · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hle, max_eq_right (by linarith)]
  have hden_pos : 0 < max (σ j ^ 2) (1 - L) := (sub_pos.mpr hL.2).trans_le (le_max_right _ _)
  have hphi : iResNetPhi g tCand = s := by
    rw [iResNetPhi_apply]; dsimp only [g, tCand]; rw [reluDataDepFilter_apply]
    split_ifs with hs
    · rw [squaredSoftTSVDFilter_apply,
        Real.relu_of_nonneg (mul_nonneg hw_nn (mul_nonneg (inv_nonneg.mpr hden_pos.le) hs))]
      calc
        (max (σ j ^ 2) (1 - L))⁻¹ * s -
            diagAffineWeightOpt σ L j * ((max (σ j ^ 2) (1 - L))⁻¹ * s)
          = max (σ j ^ 2) (1 - L) * ((max (σ j ^ 2) (1 - L))⁻¹ * s) := by rw [← h1w]; ring
        _ = s := by rw [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul]
    · rw [one_mul,
        Real.relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hw_nn (not_le.mp hs).le), sub_zero]
  nth_rw 1 [← hphi]
  exact iResNetInv_iResNetPhi g (Real.toNNReal_lt_one.mpr hL.2) hg tCand

omit [InnerProductSpace ℝ X] in
private theorem iResNetInv_congr_fun {f₁ f₂ : X → X} (heq : f₁ = f₂) {L : ℝ≥0} (hL : L < 1)
    (hf₁ : LipschitzWith L f₁) (hf₂ : LipschitzWith L f₂) (z : X) :
    iResNetInv f₁ hL hf₁ z = iResNetInv f₂ hL hf₂ z := by subst heq; rfl

omit [CompleteSpace Y] in
/-- Hilbert-space data-dependent filter series for the inverse optimal ReLU iResNet on
`z ∈ (ker Atilde)ᗮ`. -/
theorem hasSum_iResNetInv_reluLinearOpt {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ}
    (hL : L ∈ Set.Ico (0 : ℝ) 1) {z : X} (hz : z ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) :
    let WOpt := orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ L)
      (bddAbove_abs_diagAffineWeightOpt h L)
    HasSum (fun j ↦ (reluDataDepFilter L (σ j ^ 2) ⟪z, v j⟫_ℝ * ⟪z, v j⟫_ℝ) • v j)
      (iResNetInv (reluLinearResidual v WOpt) (Real.toNNReal_lt_one.mpr hL.2)
        (lipschitzWith_reluLinearOpt h hnorm hL.1) z) := by
  intro WOpt
  let g : ι → ℝ → ℝ := fun j t ↦ Real.relu (diagAffineWeightOpt σ L j * t)
  have hg : ∀ j, LipschitzWith L.toNNReal (g j) := fun j ↦ (lipschitzWith_relu_mul_iff _ _).mpr
    (by rw [Real.coe_toNNReal L hL.1]; exact abs_diagAffineWeightOpt_le h hnorm hL.1 j)
  have heq := reluLinearResidual_orthonormalDiagOp h.orthonormal_right
    (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L)
  rw [iResNetInv_congr_fun heq (Real.toNNReal_lt_one.mpr hL.2)
    (lipschitzWith_reluLinearOpt h hnorm hL.1) (heq ▸ lipschitzWith_reluLinearOpt h hnorm hL.1) z]
  exact hasSum_iResNetInv_orthonormalDiagMap h.orthonormal_right (Real.toNNReal_lt_one.mpr hL.2)
    hg (fun j ↦ by simp [g, Real.relu_zero]) σ (reluDataDepFilter L)
    (iResNetInv_relu_diagAffineWeightOpt h hnorm hL)
    (h.closure_span_right_eq_orthogonal_ker.symm ▸ hz)

/-- Hilbert-space data-dependent filter series for `iResNetReconstruct` of the optimal ReLU
diagonal residual network at any `y : Y`. -/
theorem hasSum_iResNetReconstruct_reluLinearOpt {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ}
    (hL : L ∈ Set.Ico (0 : ℝ) 1) (y : Y) :
    let WOpt := orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ L)
      (bddAbove_abs_diagAffineWeightOpt h L)
    HasSum (fun j ↦ (reluDataDepFilter L (σ j ^ 2) (σ j * ⟪y, u j⟫_ℝ) * σ j * ⟪y, u j⟫_ℝ) • v j)
      (iResNetReconstruct Atilde (reluLinearResidual v WOpt) (Real.toNNReal_lt_one.mpr hL.2)
        (lipschitzWith_reluLinearOpt h hnorm hL.1) y) := by
  intro WOpt
  have hadj_orth : Atilde.adjoint y ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro k hk; rw [ContinuousLinearMap.adjoint_inner_left, show Atilde k = 0 from hk,
      inner_zero_right]
  refine (hasSum_iResNetInv_reluLinearOpt h hnorm hL hadj_orth).congr_fun fun j ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, h.apply_right j, real_inner_smul_right, mul_assoc]

/-- Original-problem generalized-inverse filter expansion of `iResNetReconstruct` for the optimal
ReLU diagonal residual network using `dataDepFilterF (reluDataDepFilter L)`. -/
theorem hasSum_iResNetReconstruct_reluLinearOpt_F {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ}
    (hL : L ∈ Set.Ico (0 : ℝ) 1) (y : Y) :
    let WOpt := orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ L)
      (bddAbove_abs_diagAffineWeightOpt h L)
    HasSum (fun j ↦
        (dataDepFilterF (reluDataDepFilter L) (σ j) ⟪y, u j⟫_ℝ * (σ j)⁻¹ * ⟪y, u j⟫_ℝ) • v j)
      (iResNetReconstruct Atilde (reluLinearResidual v WOpt) (Real.toNNReal_lt_one.mpr hL.2)
        (lipschitzWith_reluLinearOpt h hnorm hL.1) y) := by
  refine (hasSum_iResNetReconstruct_reluLinearOpt h hnorm hL y).congr_fun fun j ↦ ?_
  have hσ_ne : σ j ≠ 0 := (h.singularValue_pos j).ne'
  rw [dataDepFilterF_apply]; congr 1; field_simp [hσ_ne]

end TrainingAndFilter

/-! ### 3. Approximation Property Set and Convergence -/

section ApproxPropertyAndConvergence

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- Whenever `0 ≤ L`, `‖Atilde‖ ≤ 1`, and `∀ j, σ j < 1 → 0 ≤ ⟪x, v j⟫_ℝ`, the optimal ReLU
diagonal residual map at `x` agrees identically with the linear diagonal operator `WOpt L x`. -/
theorem reluLinearResidual_opt_eq_diagOp {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    {x : X} (hx : ∀ j, σ j < 1 → 0 ≤ ⟪x, v j⟫_ℝ) :
    reluLinearResidual v (orthonormalDiagOp h.orthonormal_right
        (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L)) x =
      orthonormalDiagOp h.orthonormal_right
        (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L) x := by
  rw [congrFun (reluLinearResidual_orthonormalDiagOp h.orthonormal_right _ _) x,
    orthonormalDiagOp_eq_orthonormalDiagMap,
    congrFun (orthonormalDiagMap_def v _) x, congrFun (orthonormalDiagMap_def v _) x]
  refine tsum_congr fun j ↦ ?_
  rcases lt_or_eq_of_le (h.singularValue_le_one hnorm j) with hlt | heq
  · have hw_nn : 0 ≤ diagAffineWeightOpt σ L j := by
      rw [diagAffineWeightOpt_apply]
      exact le_min (sub_nonneg.mpr (h.singularValue_sq_le_one hnorm j)) hL
    rw [Real.relu_of_nonneg (mul_nonneg hw_nn (hx j hlt))]
  · rw [diagAffineWeightOpt_apply, heq, one_pow, sub_self, min_eq_left hL, zero_mul,
      Real.relu_zero]

/-- Exact characterization of the approximation property set for the optimal ReLU diagonal
residual network under `‖Atilde‖ ≤ 1`. -/
theorem approxPropertySet_reluLinearOpt_eq {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) :
    approxPropertySet Atilde (fun L ↦ reluLinearResidual v
      (orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ L)
        (bddAbove_abs_diagAffineWeightOpt h L))) =
      {x : X | x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ ∧ ∀ j, σ j < 1 → 0 ≤ ⟪x, v j⟫_ℝ} := by
  let f : ℝ → X → X := fun L ↦ reluLinearResidual v (orthonormalDiagOp h.orthonormal_right
    (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L))
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have hx_orth : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ :=
      approxPropertySet_subset_orthogonal_ker_of_range Atilde f
        (Eventually.of_forall fun _ _ ↦ orthonormalDiagMap_mem_orthogonal_ker h _ _) hx
    refine ⟨hx_orth, fun j hσj ↦ ?_⟩
    by_contra hneg
    have hxj : ⟪x, v j⟫_ℝ < 0 := not_le.mp hneg
    obtain ⟨ψ, happrox⟩ := mem_approxPropertySet_iff.mp hx
    have hlim0 : Tendsto (fun M : ℝ ↦ ⟪v j, gramOp Atilde x - iResNetPhi (f M) x⟫_ℝ)
        (𝓝[<] 1) (𝓝 0) := by
      simpa only [Function.comp_def, innerSL_apply_apply, inner_zero_right] using
        ((innerSL ℝ (v j)).continuous.tendsto 0).comp happrox.tendsto_gramOp_sub
    have hconst_ev : (fun M : ℝ ↦ ⟪v j, gramOp Atilde x - iResNetPhi (f M) x⟫_ℝ) =ᶠ[𝓝[<] 1]
        fun _ ↦ (σ j ^ 2 - 1) * ⟪x, v j⟫_ℝ := by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with M hM
      let WM := orthonormalDiagOp h.orthonormal_right
        (diagAffineWeightOpt σ M) (bddAbove_abs_diagAffineWeightOpt h M)
      have hg_sum := summable_orthonormalDiagMap_of_lipschitz h.orthonormal_right
        (fun _ ↦ Real.lipschitzWith_relu) (by simp [Real.relu_zero]) (WM x)
      have hw_nn : 0 ≤ diagAffineWeightOpt σ M j := by
        rw [diagAffineWeightOpt_apply]
        exact le_min (sub_nonneg.mpr (h.singularValue_sq_le_one hnorm j)) hM.1
      have hf_coord : ⟪f M x, v j⟫_ℝ = 0 := by
        dsimp only [f]
        rw [reluLinearResidual_apply, reluDiagMap_apply,
          inner_orthonormalDiagMap h.orthonormal_right hg_sum j,
          inner_orthonormalDiagOp h.orthonormal_right _ _ x j,
          Real.relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hw_nn hxj.le)]
      rw [real_inner_comm, inner_sub_left, iResNetPhi_apply, inner_sub_left,
        inner_gramOp_right h, hf_coord, sub_zero]
      ring
    have hzero := tendsto_nhds_unique (tendsto_const_nhds.congr' hconst_ev.symm) hlim0
    exact hxj.ne ((mul_eq_zero.mp hzero).resolve_left (by nlinarith [h.singularValue_pos j]))
  · rintro x ⟨hx_orth, hx_cone⟩
    have hbias0 : ∀ L : ℝ, diagAffineBiasVec v σ L (fun _ : ι ↦ (0 : ℝ)) = 0 := fun L ↦ by
      rw [diagAffineBiasVec_def]; simp [diagAffineBiasCoordOpt_apply]
    have hx_aff : x ∈ approxPropertySet Atilde (fun L z ↦ orthonormalDiagOp h.orthonormal_right
        (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L) z +
        diagAffineBiasVec v σ L (fun _ : ι ↦ (0 : ℝ))) := by
      rw [approxPropertySet_diagAffine_eq_orthogonal_ker h
        (by simp : Summable fun _ : ι ↦ (0 : ℝ) ^ 2)]
      exact hx_orth
    obtain ⟨ψ, hψ, hO⟩ := mem_approxPropertySet_iff.mp hx_aff
    rw [mem_approxPropertySet_iff]
    refine ⟨ψ, hψ, hO.congr' ?_ EventuallyEq.rfl⟩
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with L hL
    rw [iResNetPhi_apply, iResNetPhi_apply, hbias0 L, add_zero,
      reluLinearResidual_opt_eq_diagOp h hnorm hL.1 hx_cone]

/-- Specialization of `approxPropertySet_reluLinearOpt_eq` when `∀ j, σ j < 1`: the approximation
property set equals `{x ∈ (ker Atilde)ᗮ | ∀ j, 0 ≤ ⟪x, v j⟫_ℝ}`. -/
theorem approxPropertySet_reluLinearOpt_eq_nonneg_cone {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (hσ_lt : ∀ j, σ j < 1) :
    approxPropertySet Atilde (fun L ↦ reluLinearResidual v (orthonormalDiagOp h.orthonormal_right
      (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L))) =
      {x : X | x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ ∧ ∀ j, 0 ≤ ⟪x, v j⟫_ℝ} := by
  rw [approxPropertySet_reluLinearOpt_eq h
    (opNorm_le_one_of_singularValue_le_one h fun j ↦ (hσ_lt j).le)]
  ext x; simp [hσ_lt]

/-- Compact-operator specialization under `‖Atilde‖ < 1`. -/
theorem approxPropertySet_reluLinearOpt_of_isCompact {Atilde : X →L[ℝ] Y}
    (hcomp : IsCompactOperator Atilde) (hnorm : ‖Atilde‖ < 1) :
    ∃ (s : Set X) (_ : s.Countable) (u : s → Y) (σ : s → ℝ)
      (h : Atilde.IsSVD u ((↑) : s → X) σ), Tendsto σ cofinite (𝓝 0) ∧
      approxPropertySet Atilde (fun L ↦ reluLinearResidual ((↑) : s → X)
        (orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ L)
          (bddAbove_abs_diagAffineWeightOpt h L))) =
        {x : X | x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ ∧ ∀ j : s, 0 ≤ ⟪x, (j : X)⟫_ℝ} := by
  obtain ⟨s, hs, u, σ, h, htend⟩ := hcomp.exists_isSVD
  exact ⟨s, hs, u, σ, h, htend, approxPropertySet_reluLinearOpt_eq_nonneg_cone h fun j ↦
    (h.singularValue_le_opNorm j).trans_lt hnorm⟩

/-- Genuine-carrier witness on `harmonicSvdOp` (`lp (fun _ : ℕ ↦ ℝ) 2`, compact with
`‖harmonicSvdOp‖ = 1`): `-HilbertBasis.stdL2Basis 0` lies in `approxPropertySet` even though
`⟪-HilbertBasis.stdL2Basis 0, HilbertBasis.stdL2Basis 0⟫_ℝ = -1 < 0`. -/
theorem mem_approxPropertySet_neg_basis_harmonicSvdOp :
    let h := isSVD_harmonicSvdOp
    let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := HilbertBasis.stdL2Basis
    let σ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let xNeg : lp (fun _ : ℕ ↦ ℝ) 2 := -v 0
    xNeg ∈ approxPropertySet harmonicSvdOp (fun L ↦ reluLinearResidual v
        (orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ L)
          (bddAbove_abs_diagAffineWeightOpt h L))) ∧ ⟪xNeg, v 0⟫_ℝ = -1 := by
  intro h v σ xNeg
  have hnorm : ‖harmonicSvdOp‖ ≤ 1 := isCompactOperator_harmonicSvdOp_and_norm.2.le
  have hx_orth : xNeg ∈ (LinearMap.ker
      (harmonicSvdOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))ᗮ := by
    rw [← h.closure_span_right_eq_orthogonal_ker]
    exact Submodule.neg_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, rfl⟩))
  have hx_cone : ∀ j : ℕ, σ j < 1 → 0 ≤ ⟪xNeg, v j⟫_ℝ := fun j hj ↦ by
    have hj0 : j ≠ 0 := by rintro rfl; dsimp only [σ] at hj; norm_num at hj
    dsimp only [xNeg]
    rw [inner_neg_left, h.orthonormal_right.inner_eq_zero hj0.symm, neg_zero]
  refine ⟨(approxPropertySet_reluLinearOpt_eq h hnorm).symm ▸ ⟨hx_orth, hx_cone⟩, ?_⟩
  dsimp only [xNeg]
  rw [inner_neg_left, real_inner_self_eq_norm_sq, h.orthonormal_right.norm_eq_one 0, one_pow]

/-- Convergence of the optimal ReLU diagonal iResNet reconstruction as `δ → 0⁺` for every
`xdag ∈ (ker Atilde)ᗮ` satisfying `∀ j, σ j < 1 → 0 ≤ ⟪xdag, v j⟫_ℝ`. -/
theorem tendsto_iResNetReconstruct_reluLinearOpt {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1)
    {xdag : X} (hx_orth : xdag ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    (hx_cone : ∀ j, σ j < 1 → 0 ≤ ⟪xdag, v j⟫_ℝ)
    {y : Y} (hx : Atilde xdag = y) {yd : ℝ → Y} (hyd : ∀ δ > 0, ‖yd δ - y‖ ≤ δ)
    {L : ℝ → ℝ} (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1)
    (hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hL_rate : Tendsto (fun δ ↦ δ / (1 - L δ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ ↦ if hδ : 0 < δ then
        iResNetReconstruct Atilde (reluLinearResidual v
            (orthonormalDiagOp h.orthonormal_right
              (diagAffineWeightOpt σ (L δ)) (bddAbove_abs_diagAffineWeightOpt h (L δ))))
          (Real.toNNReal_lt_one.mpr (hL_mem δ hδ).2)
          (lipschitzWith_reluLinearOpt h hnorm (hL_mem δ hδ).1) (yd δ)
      else xdag) (𝓝[>] 0) (𝓝 xdag) := by
  have hmem : xdag ∈ approxPropertySet Atilde (fun M ↦ reluLinearResidual v
      (orthonormalDiagOp h.orthonormal_right
        (diagAffineWeightOpt σ M) (bddAbove_abs_diagAffineWeightOpt h M))) := by
    rw [approxPropertySet_reluLinearOpt_eq h hnorm]; exact ⟨hx_orth, hx_cone⟩
  obtain ⟨ψ, happrox⟩ := mem_approxPropertySet_iff.mp hmem
  exact tendsto_iResNetReconstruct_of_hasLocalApproxProperty Atilde hx hyd
    (fun M hM ↦ lipschitzWith_reluLinearOpt h hnorm hM.1) happrox hL_mem hL_lim hL_rate

end ApproxPropertyAndConvergence

end Papers.arxiv_2306_01335

end
