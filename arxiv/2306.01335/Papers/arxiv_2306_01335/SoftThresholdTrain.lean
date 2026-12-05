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

public import Mathlib.Basic.Real.Sign
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2306_01335.AffineSoftTSVD
public import Papers.arxiv_2306_01335.DiagonalFilter

/-!
# Linear Diagonal iResNet with Soft-Thresholding Activation and Data-Dependent Filter

Formalizes Subsection 4.4 (before Lemma 4.6) and Appendices A.4–A.5 of
Arndt–Denker–Dittmer–Heilenkötter–Iske–Kluth–Maass–Nickel (*Invertible residual networks in the
context of regularization theory for linear inverse problems*, `arXiv:2306.01335`) under
standard Lean axioms.

## Source correspondence & errata

Corresponds to `main_1.tex` (`arXiv:2306.01335`) Subsection 4.4
(lines 1068–1144), Appendix A.4 (lines 2411–2530), and Appendix A.5 (lines 2532–2593):
`\label{lem:arch_soft_thresh}` (Lemma 4.5), `\label{eq:filter_soft_thresh}` (`(4.18)`), `(4.19)`,
and `\label{eq:SFS_plt_func}` (`(4.20)`). In Appendix A.4 (lines 2467–2470), reducing the
piecewise objective on `I_j(L) = {i | |x_j^{(i)}| > α_j / L}` to a single quadratic requires
`w_j ≥ α_j / |x_j^{(i)}|` across `I_j(L)` at `w_j = α_j / p_{L, j} + 1 - σ_j^2`; for `N ≥ 2` with
magnitudes unequal, `α_j > 0`, and `σ_j^2 > 1 - L`, `w_j` can fall below `α_j / |x_j^{(i)}|`
on smaller active samples. Global optimality holds under
`α_j = 0 ∨ σ_j^2 ≤ 1 - L ∨ ∀ i₁ i₂ ∈ I_j(L), |x_j^{(i₁)}| = |x_j^{(i₂)}|` (automatic for `N = 1`),
while `(4.18)` holds unconditionally for `WOpt`.
-/

public section

namespace Papers.arxiv_2306_01335

open ContinuousLinearMap (adjoint_inner_left)
open InnerProductSpace (hasSum_of_sub_orthonormalDiagMap_eq_of_mem_closure_span
  hasSum_orthonormalDiagMap inner_orthonormalDiagMap inner_orthonormalDiagOp
  lipschitzWith_orthonormalDiagMap norm_sq_eq_starProjection_orthogonal_add_tsum_inner_sq
  orthonormalDiagMap orthonormalDiagMap_def orthonormalDiagOp
  summable_orthonormalDiagMap_of_lipschitz)
open scoped InnerProductSpace NNReal

/-! ### 1. Soft-Thresholding Diagonal Map and Lipschitz Characterization -/

/-- Scalar soft thresholding equals `Real.sign t * max 0 (|t| - α)` when `0 ≤ α`. -/
theorem softThreshold_eq_sign_mul_max {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    Real.softThreshold α t = Real.sign t * max 0 (|t| - α) := by
  rcases le_or_gt |t| α with habs | habs
  · rw [Real.softThreshold_of_abs_le habs, max_eq_left (sub_nonpos.mpr habs), mul_zero]
  · rcases lt_abs.mp habs with ht | ht
    · rw [Real.softThreshold_of_ge hα ht.le, Real.sign_of_pos (hα.trans_lt ht),
        abs_of_pos (hα.trans_lt ht), max_eq_right (sub_nonneg.mpr ht.le), one_mul]
    · have ht0 : t < 0 := by linarith
      rw [Real.softThreshold_of_le_neg hα (by linarith), Real.sign_of_neg ht0, abs_of_neg ht0,
        max_eq_right (by linarith)]; ring

/-- For `0 ≤ α`, `t ↦ Real.softThreshold α (w * t)` is `L`-Lipschitz iff `|w| ≤ L`. -/
theorem lipschitzWith_softThreshold_mul_iff {α : ℝ} (hα : 0 ≤ α) (w : ℝ) (L : ℝ≥0) :
    LipschitzWith L (fun t ↦ Real.softThreshold α (w * t)) ↔ |w| ≤ (L : ℝ) := by
  refine ⟨fun hLip ↦ ?_, fun hw ↦ LipschitzWith.of_dist_le_mul fun s t ↦ ?_⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · simp only [abs_zero, NNReal.coe_nonneg]
    · have hd := hLip.dist_le_mul ((α + 2) / w) ((α + 1) / w)
      rw [Real.dist_eq, Real.dist_eq, mul_div_cancel₀ (α + 2) hw, mul_div_cancel₀ (α + 1) hw,
        Real.softThreshold_of_ge hα (by linarith), Real.softThreshold_of_ge hα (by linarith),
        show (α + 2) / w - (α + 1) / w = w⁻¹ by field_simp [hw]; ring, abs_inv,
        show |(α + 2 - α) - (α + 1 - α)| = 1 by ring_nf; norm_num] at hd
      simpa only [one_mul] using (le_mul_inv_iff₀ (abs_pos.mpr hw)).mp hd
  · rw [Real.dist_eq, Real.dist_eq]
    exact (Real.abs_softThreshold_sub_softThreshold_le hα _ _).trans
      (by rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg _))

private theorem summable_softThresh_zero {ι : Type*} {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) :
    Summable fun j ↦ Real.softThreshold (α j) 0 ^ 2 :=
  summable_zero.congr fun j ↦ by
    rw [Real.softThreshold_zero_right_of_nonneg (hα j), zero_pow two_ne_zero]

section SoftThreshResidual
variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Diagonal soft-thresholding map along `v : ι → X` with thresholds `α : ι → ℝ`. -/
noncomputable def softThreshDiagMap (v : ι → X) (α : ι → ℝ) (x : X) : X :=
  orthonormalDiagMap v (fun j ↦ Real.softThreshold (α j)) x
/-- Definitional formula for `softThreshDiagMap`. -/
theorem softThreshDiagMap_def (v : ι → X) (α : ι → ℝ) :
    softThreshDiagMap v α = orthonormalDiagMap v (fun j ↦ Real.softThreshold (α j)) := by rfl
/-- Evaluation formula for `softThreshDiagMap`. -/
@[simp, grind =] theorem softThreshDiagMap_apply (v : ι → X) (α : ι → ℝ) (x : X) :
    softThreshDiagMap v α x = orthonormalDiagMap v (fun j ↦ Real.softThreshold (α j)) x := by rfl
/-- Coordinate square-summability of `softThreshDiagMap` for `0 ≤ α j`. -/
theorem summable_softThreshDiagMap {v : ι → X} (hv : Orthonormal ℝ v) {α : ι → ℝ}
    (hα : ∀ j, 0 ≤ α j) (x : X) : Summable fun j ↦ Real.softThreshold (α j) ⟪x, v j⟫_ℝ ^ 2 :=
  summable_orthonormalDiagMap_of_lipschitz hv (fun j ↦ Real.lipschitzWith_softThreshold (hα j))
    (summable_softThresh_zero hα) x
/-- Linear residual mapping composed with diagonal soft thresholding: `x ↦ φ_α(W x)`. -/
noncomputable def softThreshLinearResidual (v : ι → X) (α : ι → ℝ) (W : X →L[ℝ] X) (x : X) : X :=
  softThreshDiagMap v α (W x)
/-- Definitional formula for `softThreshLinearResidual`. -/
theorem softThreshLinearResidual_def (v : ι → X) (α : ι → ℝ) (W : X →L[ℝ] X) :
    softThreshLinearResidual v α W = fun x ↦ softThreshDiagMap v α (W x) := by rfl
/-- Evaluation formula for `softThreshLinearResidual`. -/
@[simp, grind =] theorem softThreshLinearResidual_apply (v : ι → X) (α : ι → ℝ) (W : X →L[ℝ] X)
    (x : X) : softThreshLinearResidual v α W x = softThreshDiagMap v α (W x) := by rfl

section Complete
variable [CompleteSpace X]

/-- Unconditional series expansion of `softThreshDiagMap` for `0 ≤ α j`. -/
theorem hasSum_softThreshDiagMap {v : ι → X} (hv : Orthonormal ℝ v) {α : ι → ℝ}
    (hα : ∀ j, 0 ≤ α j) (x : X) :
    HasSum (fun j ↦ Real.softThreshold (α j) ⟪x, v j⟫_ℝ • v j) (softThreshDiagMap v α x) :=
  hasSum_orthonormalDiagMap hv (summable_softThreshDiagMap hv hα x)
/-- Coordinate evaluation of `softThreshDiagMap` along `v j` for `0 ≤ α j`. -/
theorem inner_softThreshDiagMap {v : ι → X} (hv : Orthonormal ℝ v) {α : ι → ℝ}
    (hα : ∀ j, 0 ≤ α j) (x : X) (j : ι) :
    ⟪softThreshDiagMap v α x, v j⟫_ℝ = Real.softThreshold (α j) ⟪x, v j⟫_ℝ :=
  inner_orthonormalDiagMap hv (summable_softThreshDiagMap hv hα x) j
/-- For `0 ≤ α j`, `softThreshDiagMap v α` is `1`-Lipschitz. -/
theorem lipschitzWith_softThreshDiagMap {v : ι → X} (hv : Orthonormal ℝ v) {α : ι → ℝ}
    (hα : ∀ j, 0 ≤ α j) : LipschitzWith 1 (softThreshDiagMap v α) := by
  rw [softThreshDiagMap_def]
  exact lipschitzWith_orthonormalDiagMap hv (fun j ↦ Real.lipschitzWith_softThreshold (hα j))
    (summable_softThresh_zero hα)
/-- Reduction of `softThreshLinearResidual` on `orthonormalDiagOp hv w hw`. -/
theorem softThreshLinearResidual_orthonormalDiagOp {v : ι → X} (hv : Orthonormal ℝ v)
    (α w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)) :
    softThreshLinearResidual v α (orthonormalDiagOp hv w hw) =
      orthonormalDiagMap v (fun j t ↦ Real.softThreshold (α j) (w j * t)) := by
  ext x; rw [softThreshLinearResidual_apply, softThreshDiagMap_apply, orthonormalDiagMap_def,
    orthonormalDiagMap_def]; dsimp only; congr 1; ext j; rw [inner_orthonormalDiagOp hv w hw x j]
/-- Unconditional series expansion of `softThreshLinearResidual` for diagonal `W`. -/
theorem hasSum_softThreshLinearResidual_orthonormalDiagOp {v : ι → X} (hv : Orthonormal ℝ v)
    {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|))
    (x : X) : HasSum (fun j ↦ Real.softThreshold (α j) (w j * ⟪x, v j⟫_ℝ) • v j)
      (softThreshLinearResidual v α (orthonormalDiagOp hv w hw) x) :=
  (hasSum_softThreshDiagMap hv hα (orthonormalDiagOp hv w hw x)).congr_fun fun j ↦ by
    rw [inner_orthonormalDiagOp hv w hw x j]
/-- `softThreshLinearResidual v α W` is `L`-Lipschitz iff `∀ j, |w j| ≤ L`. -/
theorem lipschitzWith_softThreshLinearResidual_iff {v : ι → X} (hv : Orthonormal ℝ v)
    {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|))
    (L : ℝ≥0) : LipschitzWith L (softThreshLinearResidual v α (orthonormalDiagOp hv w hw)) ↔
      ∀ j, |w j| ≤ (L : ℝ) := by
  let g : ι → ℝ → ℝ := fun j t ↦ Real.softThreshold (α j) (w j * t)
  have hg0 : Summable fun j ↦ g j 0 ^ 2 := by
    simpa only [g, mul_zero] using summable_softThresh_zero hα
  rw [softThreshLinearResidual_orthonormalDiagOp hv α w hw,
    lipschitzWith_orthonormalDiagMap_iff (g := g) hv hg0]
  exact forall_congr' fun j ↦ lipschitzWith_softThreshold_mul_iff (hα j) (w j) L

end Complete
end SoftThreshResidual

/-! ### 2. Active Sample Set, Active Ratio, and Candidate Weights -/

private theorem one_sub_min_eq_max (a u L : ℝ) : 1 - min (a + 1 - u) L = max (u - a) (1 - L) := by
  rcases le_total (a + 1 - u) L with hle | hle
  · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
  · rw [min_eq_right hle, max_eq_right (by linarith)]

/-- Candidate optimal diagonal weight `min (α j / pL j + 1 - σ j ^ 2) L`. -/
noncomputable def softThreshWeightOpt {ι : Type*} (σ α pL : ι → ℝ) (L : ℝ) (j : ι) : ℝ :=
  min (α j / pL j + 1 - σ j ^ 2) L
/-- Definitional formula for `softThreshWeightOpt`. -/
theorem softThreshWeightOpt_def {ι : Type*} (σ α pL : ι → ℝ) (L : ℝ) :
    softThreshWeightOpt σ α pL L = fun j ↦ min (α j / pL j + 1 - σ j ^ 2) L := by rfl
/-- Evaluation formula for `softThreshWeightOpt`. -/
@[simp, grind =] theorem softThreshWeightOpt_apply {ι : Type*} (σ α pL : ι → ℝ) (L : ℝ) (j : ι) :
    softThreshWeightOpt σ α pL L j = min (α j / pL j + 1 - σ j ^ 2) L := by rfl
/-- Identity `1 - softThreshWeightOpt σ α pL L j = max (σ j ^ 2 - α j / pL j) (1 - L)`. -/
theorem one_sub_softThreshWeightOpt {ι : Type*} (σ α pL : ι → ℝ) (L : ℝ) (j : ι) :
    1 - softThreshWeightOpt σ α pL L j = max (σ j ^ 2 - α j / pL j) (1 - L) := by
  rw [softThreshWeightOpt_apply, one_sub_min_eq_max]

section SoftThreshWeights
variable {ι X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Active training sample index set `{i : Fin N | α j / L < |⟪xData i, v j⟫_ℝ|}` at mode `j`. -/
noncomputable def softThreshActiveFinset {N : ℕ} (xData : Fin N → X) (v : ι → X)
    (α : ι → ℝ) (L : ℝ) (j : ι) : Finset (Fin N) := by
  classical exact Finset.univ.filter fun i ↦ α j / L < |⟪xData i, v j⟫_ℝ|
/-- Membership characterization for `softThreshActiveFinset`. -/
@[simp, grind =] theorem mem_softThreshActiveFinset_iff {N : ℕ} {xData : Fin N → X} {v : ι → X}
    {α : ι → ℝ} {L : ℝ} {j : ι} {i : Fin N} :
    i ∈ softThreshActiveFinset xData v α L j ↔ α j / L < |⟪xData i, v j⟫_ℝ| := by
  classical change i ∈ Finset.univ.filter (fun k ↦ α j / L < |⟪xData k, v j⟫_ℝ|) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
/-- Active contraharmonic coordinate ratio on `softThreshActiveFinset`. -/
noncomputable def softThreshActiveRatio {N : ℕ} (xData : Fin N → X) (v : ι → X)
    (α : ι → ℝ) (L : ℝ) (j : ι) : ℝ :=
  (∑ i ∈ softThreshActiveFinset xData v α L j, |⟪xData i, v j⟫_ℝ| ^ 2) /
    (∑ i ∈ softThreshActiveFinset xData v α L j, |⟪xData i, v j⟫_ℝ|)
/-- Definitional formula for `softThreshActiveRatio`. -/
theorem softThreshActiveRatio_def {N : ℕ} (xData : Fin N → X) (v : ι → X) (α : ι → ℝ) (L : ℝ) :
    softThreshActiveRatio xData v α L = fun j ↦
      (∑ i ∈ softThreshActiveFinset xData v α L j, |⟪xData i, v j⟫_ℝ| ^ 2) /
        (∑ i ∈ softThreshActiveFinset xData v α L j, |⟪xData i, v j⟫_ℝ|) := by rfl
/-- Evaluation formula for `softThreshActiveRatio`. -/
@[simp, grind =] theorem softThreshActiveRatio_apply {N : ℕ} (xData : Fin N → X) (v : ι → X)
    (α : ι → ℝ) (L : ℝ) (j : ι) : softThreshActiveRatio xData v α L j =
      (∑ i ∈ softThreshActiveFinset xData v α L j, |⟪xData i, v j⟫_ℝ| ^ 2) /
        (∑ i ∈ softThreshActiveFinset xData v α L j, |⟪xData i, v j⟫_ℝ|) := by rfl
/-- Nonnegativity of `softThreshActiveRatio` for arbitrary data and parameters. -/
theorem softThreshActiveRatio_nonneg {N : ℕ} (xData : Fin N → X) (v : ι → X)
    (α : ι → ℝ) (L : ℝ) (j : ι) : 0 ≤ softThreshActiveRatio xData v α L j :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- Strict active-threshold lower bound `α j / L < softThreshActiveRatio xData v α L j`. -/
theorem lt_softThreshActiveRatio {N : ℕ} {xData : Fin N → X} {v : ι → X} {α : ι → ℝ} {L : ℝ}
    {j : ι} (hL : 0 < L) (hα : 0 ≤ α j) (hact : ∃ i : Fin N, α j / L < |⟪xData i, v j⟫_ℝ|) :
    α j / L < softThreshActiveRatio xData v α L j := by
  let S := softThreshActiveFinset xData v α L j; obtain ⟨i₀, hi₀⟩ := hact
  have hne : S.Nonempty := ⟨i₀, mem_softThreshActiveFinset_iff.mpr hi₀⟩
  have hpos : ∀ i ∈ S, 0 < |⟪xData i, v j⟫_ℝ| := fun i hi ↦
    (div_nonneg hα hL.le).trans_lt (mem_softThreshActiveFinset_iff.mp hi)
  have hlt : ∑ i ∈ S, (α j / L) * |⟪xData i, v j⟫_ℝ| < ∑ i ∈ S, |⟪xData i, v j⟫_ℝ| ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ by
      rw [sq]; exact mul_lt_mul_of_pos_right (mem_softThreshActiveFinset_iff.mp hi) (hpos i hi)
  rw [← Finset.mul_sum] at hlt; rw [softThreshActiveRatio_apply]
  exact (lt_div_iff₀ (Finset.sum_pos hpos hne)).mpr hlt
/-- Positivity `0 < softThreshActiveRatio xData v α L j` under active sample existence. -/
theorem softThreshActiveRatio_pos {N : ℕ} {xData : Fin N → X} {v : ι → X} {α : ι → ℝ} {L : ℝ}
    {j : ι} (hL : 0 < L) (hα : 0 ≤ α j) (hact : ∃ i : Fin N, α j / L < |⟪xData i, v j⟫_ℝ|) :
    0 < softThreshActiveRatio xData v α L j :=
  (div_nonneg hα hL.le).trans_lt (lt_softThreshActiveRatio hL hα hact)
/-- Bound `α j / softThreshActiveRatio xData v α L j < L` under active sample existence. -/
theorem div_softThreshActiveRatio_lt {N : ℕ} {xData : Fin N → X} {v : ι → X} {α : ι → ℝ} {L : ℝ}
    {j : ι} (hL : 0 < L) (hα : 0 ≤ α j) (hact : ∃ i : Fin N, α j / L < |⟪xData i, v j⟫_ℝ|) :
    α j / softThreshActiveRatio xData v α L j < L := by
  rw [div_lt_iff₀ (softThreshActiveRatio_pos hL hα hact), mul_comm]
  exact (div_lt_iff₀ hL).mp (lt_softThreshActiveRatio hL hα hact)
/-- Uniform boundedness of `|softThreshWeightOpt σ α pL L j|` when `0 ≤ α j` and `0 ≤ pL j`. -/
theorem bddAbove_abs_softThreshWeightOpt {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ α pL : ι → ℝ} (h : Atilde.IsSVD u v σ) (hα : ∀ j, 0 ≤ α j) (hpL : ∀ j, 0 ≤ pL j)
    (L : ℝ) : BddAbove (Set.range fun j ↦ |softThreshWeightOpt σ α pL L j|) := by
  let c : ℝ := min (1 - ‖Atilde‖ ^ 2) L; refine ⟨max |c| |L|, ?_⟩
  rintro _ ⟨j, rfl⟩; dsimp only; rw [softThreshWeightOpt_apply, abs_le]
  have hσ := pow_le_pow_left₀ (h.singularValue_nonneg j) (h.singularValue_le_opNorm j) 2
  exact ⟨(by linarith [neg_abs_le c, le_max_left |c| |L|] : -max |c| |L| ≤ c).trans
      (min_le_min_right L (by linarith [div_nonneg (hα j) (hpL j)])),
    (min_le_right _ _).trans ((le_abs_self L).trans (le_max_right |c| |L|))⟩
/-- Bound `|softThreshWeightOpt σ α pL L j| ≤ L` under `‖Atilde‖ ≤ 1` and `0 ≤ L, α j, pL j`. -/
theorem abs_softThreshWeightOpt_le {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ α pL : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hα : ∀ j, 0 ≤ α j) (hpL : ∀ j, 0 ≤ pL j) (j : ι) :
    |softThreshWeightOpt σ α pL L j| ≤ L := by
  rw [softThreshWeightOpt_apply]
  have h1 : 0 ≤ 1 - σ j ^ 2 := sub_nonneg.mpr (h.singularValue_sq_le_one hnorm j)
  rw [abs_of_nonneg (le_min (by linarith [div_nonneg (hα j) (hpL j)]) hL)]; exact min_le_right _ _
/-- `softThreshLinearResidual v α WOpt` is `L`-Lipschitz under `‖Atilde‖ ≤ 1` and `0 ≤ L`. -/
theorem lipschitzWith_softThreshOpt [CompleteSpace X] {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ α pL : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ}
    (hL : 0 ≤ L) (hα : ∀ j, 0 ≤ α j) (hpL : ∀ j, 0 ≤ pL j) :
    LipschitzWith L.toNNReal (softThreshLinearResidual v α (orthonormalDiagOp h.orthonormal_right
      (softThreshWeightOpt σ α pL L) (bddAbove_abs_softThreshWeightOpt h hα hpL L))) := by
  rw [lipschitzWith_softThreshLinearResidual_iff h.orthonormal_right hα]
  intro j; rw [Real.coe_toNNReal L hL]; exact abs_softThreshWeightOpt_le h hnorm hL hα hpL j

end SoftThreshWeights

/-! ### 3. Loss Expansion, Non-Uniqueness at `σ_j = 1`, Repaired Optimality, and Filter -/

/-- Magnitude-sign reduction of the squared scalar soft-thresholding residual for `0 ≤ α`. -/
theorem sq_softThreshold_residual_eq_abs {α : ℝ} (hα : 0 ≤ α) (u w x : ℝ) :
    ((1 - u) * x - Real.softThreshold α (w * x)) ^ 2 =
      ((1 - u) * |x| - Real.sign w * max 0 (|w * x| - α)) ^ 2 := by
  have hsign : ∀ {y : ℝ}, 0 < y → Real.sign (w * y) = Real.sign w := fun {y} hy ↦ by
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hw hy), Real.sign_of_neg hw]
    · rw [zero_mul, Real.sign_zero]
    · rw [Real.sign_of_pos (mul_pos hw hy), Real.sign_of_pos hw]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hwx : w * x = -(w * (-x)) := by ring
    rw [abs_of_neg hx, show |w * x| = |w * (-x)| by rw [hwx, abs_neg], hwx,
      Real.softThreshold_neg, softThreshold_eq_sign_mul_max hα (w * (-x)),
      hsign (neg_pos.mpr hx)]; ring
  · rw [abs_zero, mul_zero, mul_zero, abs_zero, Real.softThreshold_zero_right_of_nonneg hα,
      max_eq_left (by linarith), mul_zero]
  · rw [abs_of_pos hx, softThreshold_eq_sign_mul_max hα (w * x), hsign hx]

private theorem sq_abs_max_le_sq_softThreshold {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) (w x : ℝ) :
    (c * |x| - max 0 (|w| * |x| - α)) ^ 2 ≤ (c * x - Real.softThreshold α (w * x)) ^ 2 := by
  have heq := sq_softThreshold_residual_eq_abs hα (1 - c) w x
  rw [sub_sub_cancel] at heq; rw [heq, abs_mul]
  have hu : 0 ≤ c * |x| := mul_nonneg hc (abs_nonneg x)
  have hm : 0 ≤ max 0 (|w| * |x| - α) := le_max_left 0 _
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · rw [Real.sign_of_neg hw]; nlinarith
  · rw [abs_zero, zero_mul, zero_sub, max_eq_left (by linarith), mul_zero]
  · rw [Real.sign_of_pos hw, one_mul]

/-- Data-dependent spectral filter function of the linear soft-thresholding iResNet. -/
noncomputable def softThreshDataDepFilter (L αVal pVal u s : ℝ) : ℝ :=
  if αVal < min (αVal / pVal + 1 - u) L * |s| then
    (max (u - αVal / pVal) (1 - L))⁻¹ * ((|s| - αVal) / |s|) else 1
/-- Definitional formula for `softThreshDataDepFilter`. -/
theorem softThreshDataDepFilter_def (L αVal pVal u : ℝ) :
    softThreshDataDepFilter L αVal pVal u = fun s ↦ if αVal < min (αVal / pVal + 1 - u) L * |s|
      then (max (u - αVal / pVal) (1 - L))⁻¹ * ((|s| - αVal) / |s|) else 1 := by rfl
/-- Evaluation formula for `softThreshDataDepFilter`. -/
@[simp, grind =] theorem softThreshDataDepFilter_apply (L αVal pVal u s : ℝ) :
    softThreshDataDepFilter L αVal pVal u s = if αVal < min (αVal / pVal + 1 - u) L * |s|
      then (max (u - αVal / pVal) (1 - L))⁻¹ * ((|s| - αVal) / |s|) else 1 := by rfl
/-- Positivity of `min (αVal / pVal + 1 - u) L` under `0 < L`, `u ≤ 1`, `0 ≤ αVal`, `0 < pVal`,
and `0 < αVal ∨ u < 1`. -/
theorem softThreshWeight_pos {L αVal pVal u : ℝ} (hL : 0 < L) (hu : u ≤ 1) (hα : 0 ≤ αVal)
    (hp : 0 < pVal) (hpos : 0 < αVal ∨ u < 1) : 0 < min (αVal / pVal + 1 - u) L :=
  lt_min (hpos.elim (fun h ↦ by linarith [div_pos h hp])
    fun _ ↦ by linarith [div_nonneg hα hp.le]) hL
/-- Division-by-weight form of `softThreshDataDepFilter` for positive candidate weight. -/
theorem softThreshDataDepFilter_eq_div_cond {L αVal pVal u : ℝ}
    (hw : 0 < min (αVal / pVal + 1 - u) L) (s : ℝ) :
    softThreshDataDepFilter L αVal pVal u s =
      if αVal / min (αVal / pVal + 1 - u) L < |s| then
        (max (u - αVal / pVal) (1 - L))⁻¹ * ((|s| - αVal) / |s|) else 1 := by
  simp only [softThreshDataDepFilter_apply, show (αVal < min (αVal / pVal + 1 - u) L * |s|) ↔
    (αVal / min (αVal / pVal + 1 - u) L < |s|) by rw [div_lt_iff₀ hw, mul_comm]]

/-- Exact scalar fixed-point inversion for `t ↦ Real.softThreshold αVal (wVal * t)`. -/
theorem iResNetInv_softThreshCoord_eq {L αVal pVal u : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1)
    (hα : 0 ≤ αVal) (hp : 0 ≤ pVal) (hu : u ≤ 1) {hLn : L.toNNReal < 1}
    (hg : LipschitzWith L.toNNReal
      (fun t ↦ Real.softThreshold αVal (min (αVal / pVal + 1 - u) L * t))) (s : ℝ) :
    iResNetInv (fun t ↦ Real.softThreshold αVal (min (αVal / pVal + 1 - u) L * t))
      hLn hg s = softThreshDataDepFilter L αVal pVal u s * s := by
  let wVal := min (αVal / pVal + 1 - u) L
  have hw_nn : 0 ≤ wVal := le_min (by linarith [div_nonneg hα hp]) hL.1
  have h1w : 1 - wVal = max (u - αVal / pVal) (1 - L) := one_sub_min_eq_max _ _ _
  have h1w_pos : 0 < 1 - wVal := by linarith [min_le_right (αVal / pVal + 1 - u) L, hL.2]
  have hnn : ∀ {t : ℝ}, 0 ≤ t → (softThreshDataDepFilter L αVal pVal u t * t) -
      Real.softThreshold αVal (wVal * (softThreshDataDepFilter L αVal pVal u t * t)) = t := by
    intro t ht; rw [softThreshDataDepFilter_apply, abs_of_nonneg ht]
    change (if αVal < wVal * t then _ else 1) * t - Real.softThreshold αVal (wVal * _) = t
    split_ifs with hgt
    · have ht_pos : 0 < t := pos_of_mul_pos_right (hα.trans_lt hgt) hw_nn
      rw [← h1w, show (1 - wVal)⁻¹ * ((t - αVal) / t) * t = (t - αVal) / (1 - wVal) by
        field_simp [ht_pos.ne', h1w_pos.ne'],
        Real.softThreshold_of_ge hα (by rw [← mul_div_assoc, le_div_iff₀ h1w_pos]; nlinarith)]
      field_simp [h1w_pos.ne']; ring
    · rw [one_mul, Real.softThreshold_of_abs_le (by
        rw [abs_of_nonneg (mul_nonneg hw_nn ht)]; exact not_lt.mp hgt), sub_zero]
  let xbar := softThreshDataDepFilter L αVal pVal u s * s
  suffices hsub : xbar - Real.softThreshold αVal (wVal * xbar) = s by
    nth_rw 1 [← hsub]; exact iResNetInv_sub _ hLn hg xbar
  rcases le_or_gt 0 s with hs | hs
  · exact hnn hs
  · have h := congrArg Neg.neg (hnn (neg_nonneg.mpr hs.le))
    rw [show softThreshDataDepFilter L αVal pVal u (-s) = softThreshDataDepFilter L αVal pVal u s
        by simp [softThreshDataDepFilter_apply], mul_neg, mul_neg, Real.softThreshold_neg] at h
    dsimp only [xbar]; linarith

section SoftThreshTrainingAndFilter
variable {ι X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Single-sample squared-norm coordinate expansion for `softThreshLinearResidual`. -/
theorem hasSum_norm_sq_softThreshLinear_res {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ α : ι → ℝ} (h : Atilde.IsSVD u v σ) (hα : ∀ j, 0 ≤ α j) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) (x : X) :
    HasSum
      (fun j ↦ ((1 - σ j ^ 2) * ⟪x, v j⟫_ℝ - Real.softThreshold (α j) (w j * ⟪x, v j⟫_ℝ)) ^ 2)
      (‖iResNetPhi (softThreshLinearResidual v α (orthonormalDiagOp h.orthonormal_right w hw)) x -
          gramOp Atilde x‖ ^ 2 -
        ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection x‖ ^ 2) := by
  let W := orthonormalDiagOp h.orthonormal_right w hw; let K := LinearMap.ker (Atilde : X →ₗ[ℝ] Y)
  let d : X := iResNetPhi (softThreshLinearResidual v α W) x - gramOp Atilde x
  have hpyth := norm_sq_eq_starProjection_orthogonal_add_tsum_inner_sq h.orthonormal_right d
  simp only [h.orthogonal_span_right] at hpyth
  have hg_orth : gramOp Atilde x ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal']; intro k hk
    rw [gramOp_apply, adjoint_inner_left, show Atilde k = 0 from hk, inner_zero_right]
  have hproj : K.starProjection d = K.starProjection x := by
    dsimp only [d]; rw [iResNetPhi_apply, map_sub, map_sub, softThreshLinearResidual_apply,
      softThreshDiagMap_apply, K.starProjection_apply_eq_zero_iff.mpr
        (orthonormalDiagMap_mem_orthogonal_ker h _ (W x)),
      K.starProjection_apply_eq_zero_iff.mpr hg_orth, sub_zero, sub_zero]
  rw [hproj] at hpyth
  rw [show ‖d‖ ^ 2 - ‖K.starProjection x‖ ^ 2 = ∑' j, ⟪d, v j⟫_ℝ ^ 2 by linarith]
  refine (((h.orthonormal_right.inner_products_summable d).congr fun j ↦ by
    simp only [Real.norm_eq_abs, sq_abs, real_inner_comm]).hasSum).congr_fun fun j ↦ ?_
  dsimp only [d]; rw [inner_sub_left, iResNetPhi_apply, inner_sub_left,
    softThreshLinearResidual_apply, inner_softThreshDiagMap h.orthonormal_right hα (W x) j,
    inner_orthonormalDiagOp h.orthonormal_right w hw x j, inner_gramOp_right h]; ring

/-- Coordinate series expansion of `approxTrainingLoss` for `softThreshLinearResidual`. -/
theorem hasSum_softThreshLinear_approxTrainingLoss {N : ℕ} [NeZero N]
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ α : ι → ℝ} (h : Atilde.IsSVD u v σ)
    (hα : ∀ j, 0 ≤ α j) (xData : Fin N → X) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) :
    HasSum (fun j ↦ ∑ i : Fin N, ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ -
        Real.softThreshold (α j) (w j * ⟪xData i, v j⟫_ℝ)) ^ 2)
      ((N : ℝ) * approxTrainingLoss Atilde
          (softThreshLinearResidual v α (orthonormalDiagOp h.orthonormal_right w hw)) xData -
        ∑ i : Fin N, ‖(LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection (xData i)‖ ^ 2) := by
  rw [approxTrainingLoss_def, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),
    ← Finset.sum_sub_distrib]
  exact hasSum_sum fun i _ ↦ hasSum_norm_sq_softThreshLinear_res h hα w hw (xData i)

omit [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- At `σ j₀ ^ 2 = 1`, any `w₀` with `|w₀| * |⟪xData i, v j₀⟫_ℝ| ≤ α j₀` gives zero loss at
mode `j₀`. -/
theorem softThreshCoordLoss_eq_zero_of_singularValue_sq_eq_one {N : ℕ} (xData : Fin N → X)
    (v : ι → X) (σ α : ι → ℝ) {j₀ : ι} (hσ : σ j₀ ^ 2 = 1) {w₀ : ℝ}
    (hw₀ : ∀ i : Fin N, |w₀| * |⟪xData i, v j₀⟫_ℝ| ≤ α j₀) :
    ∑ i : Fin N, ((1 - σ j₀ ^ 2) * ⟪xData i, v j₀⟫_ℝ -
      Real.softThreshold (α j₀) (w₀ * ⟪xData i, v j₀⟫_ℝ)) ^ 2 = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    rw [hσ, sub_self, zero_mul, Real.softThreshold_of_abs_le (by rw [abs_mul]; exact hw₀ i),
      sub_self, zero_pow two_ne_zero]

/-- At `σ j₀ = 1` with `0 < α j₀`, zeroing mode `j₀` gives `WAlt ≠ WOpt` with no larger loss. -/
theorem exists_ne_softThreshLinear_approxTrainingLoss_le_of_singularValue_eq_one
    {N : ℕ} [NeZero N] {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ α : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : 0 < L)
    (hα : ∀ j, 0 ≤ α j) (xData : Fin N → X) {j₀ : ι} (hσ : σ j₀ = 1) (hα₀ : 0 < α j₀)
    (hact₀ : ∃ i : Fin N, α j₀ / L < |⟪xData i, v j₀⟫_ℝ|) :
    let pL := softThreshActiveRatio xData v α L
    let WOpt := orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ α pL L)
      (bddAbove_abs_softThreshWeightOpt h hα (softThreshActiveRatio_nonneg xData v α L) L)
    ∃ WAlt : X →L[ℝ] X, IsDiagLinearParam h.orthonormal_right WAlt ∧
      LipschitzWith L.toNNReal (softThreshLinearResidual v α WAlt) ∧ WAlt ≠ WOpt ∧
      approxTrainingLoss Atilde (softThreshLinearResidual v α WAlt) xData ≤
        approxTrainingLoss Atilde (softThreshLinearResidual v α WOpt) xData := by
  classical
  intro pL WOpt; let hpL := softThreshActiveRatio_nonneg xData v α L
  let wAlt : ι → ℝ := fun j ↦ if j = j₀ then 0 else softThreshWeightOpt σ α pL L j
  have hwAlt_le : ∀ j, |wAlt j| ≤ L := fun j ↦ by
    dsimp only [wAlt]; split_ifs
    <;> [exact abs_zero.trans_le hL.le; exact abs_softThreshWeightOpt_le h hnorm hL.le hα hpL j]
  have hwAlt_bdd : BddAbove (Set.range fun j ↦ |wAlt j|) :=
    ⟨L, by rintro _ ⟨j, rfl⟩; exact hwAlt_le j⟩
  let WAlt := orthonormalDiagOp h.orthonormal_right wAlt hwAlt_bdd
  have hne : WAlt ≠ WOpt := fun heq ↦ by
    have hc := congrArg (fun T : X →L[ℝ] X ↦ ⟪T (v j₀), v j₀⟫_ℝ) heq
    dsimp only [WAlt, WOpt, wAlt] at hc
    rw [inner_orthonormalDiagOp, inner_orthonormalDiagOp, real_inner_self_eq_norm_sq,
      h.orthonormal_right.norm_eq_one j₀, one_pow, mul_one, mul_one,
      ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0, softThreshWeightOpt_apply, hσ, one_pow,
      add_sub_cancel_right] at hc
    linarith [lt_min (div_pos hα₀ (softThreshActiveRatio_pos hL (hα j₀) hact₀)) hL]
  have hle_tot := hasSum_le (fun j ↦ by
      dsimp only [wAlt]; split_ifs with hj
      · subst hj; rw [softThreshCoordLoss_eq_zero_of_singularValue_sq_eq_one xData v σ α
          (by rw [hσ, one_pow]) fun i ↦ by rw [abs_zero, zero_mul]; exact hα j]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · exact le_rfl)
    (hasSum_softThreshLinear_approxTrainingLoss h hα xData wAlt hwAlt_bdd)
    (hasSum_softThreshLinear_approxTrainingLoss h hα xData (softThreshWeightOpt σ α pL L)
      (bddAbove_abs_softThreshWeightOpt h hα hpL L))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  exact ⟨WAlt, (isDiagLinearParam_iff h.orthonormal_right WAlt).mpr ⟨wAlt, hwAlt_bdd, rfl⟩,
    (lipschitzWith_softThreshLinearResidual_iff h.orthonormal_right hα wAlt hwAlt_bdd
      L.toNNReal).mpr fun j ↦ by rw [Real.coe_toNNReal L hL.le]; exact hwAlt_le j,
    hne, by nlinarith⟩

omit [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
private theorem softThreshCoord_opt_le {N : ℕ} {xData : Fin N → X} {v : ι → X}
    {σ α : ι → ℝ} {L : ℝ} (hL : 0 < L) (hα : ∀ j, 0 ≤ α j) (hσ_sq : ∀ j, σ j ^ 2 ≤ 1)
    (hdata : ∀ j, ∃ i : Fin N, α j / L < |⟪xData i, v j⟫_ℝ|)
    (hmode : ∀ j, α j = 0 ∨ σ j ^ 2 ≤ 1 - L ∨
      ∀ i₁ ∈ softThreshActiveFinset xData v α L j,
        ∀ i₂ ∈ softThreshActiveFinset xData v α L j, |⟪xData i₁, v j⟫_ℝ| = |⟪xData i₂, v j⟫_ℝ|)
    {w : ℝ} (hw : |w| ≤ L) (j : ι) :
    let pL := softThreshActiveRatio xData v α L
    let wOpt := softThreshWeightOpt σ α pL L j
    (∑ i : Fin N, ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ -
        Real.softThreshold (α j) (wOpt * ⟪xData i, v j⟫_ℝ)) ^ 2) ≤
      ∑ i : Fin N, ((1 - σ j ^ 2) * ⟪xData i, v j⟫_ℝ -
        Real.softThreshold (α j) (w * ⟪xData i, v j⟫_ℝ)) ^ 2 := by
  classical
  intro pL wOpt; let c : ℝ := 1 - σ j ^ 2; have hc : 0 ≤ c := sub_nonneg.mpr (hσ_sq j)
  let a : Fin N → ℝ := fun i ↦ |⟪xData i, v j⟫_ℝ|
  have hp_pos : 0 < pL j := softThreshActiveRatio_pos hL (hα j) (hdata j)
  have hwOpt_nn : 0 ≤ wOpt := le_min (by linarith [div_nonneg (hα j) hp_pos.le]) hL.le
  have hred : ∀ i, (c * ⟪xData i, v j⟫_ℝ - Real.softThreshold (α j) (wOpt * ⟪xData i, v j⟫_ℝ)) ^ 2
      = (c * a i - max 0 (wOpt * a i - α j)) ^ 2 := fun i ↦ by
    have heq := sq_softThreshold_residual_eq_abs (hα j) (1 - c) wOpt ⟪xData i, v j⟫_ℝ
    rw [sub_sub_cancel] at heq; rw [heq, abs_mul, abs_of_nonneg hwOpt_nn]
    rcases eq_or_lt_of_le hwOpt_nn with hw0 | hw_pos
    · rw [← hw0, zero_mul, zero_sub, max_eq_left (by linarith [hα j]), mul_zero]
    · rw [Real.sign_of_pos hw_pos, one_mul]
  refine (Finset.sum_congr rfl fun i _ ↦ hred i).trans_le ((?_ :
    (∑ i, (c * a i - max 0 (wOpt * a i - α j)) ^ 2) ≤
      ∑ i, (c * a i - max 0 (|w| * a i - α j)) ^ 2).trans
    (Finset.sum_le_sum fun i _ ↦ sq_abs_max_le_sq_softThreshold (hα j) hc w ⟪xData i, v j⟫_ℝ))
  let S := softThreshActiveFinset xData v α L j
  have hinact : ∀ t ≤ L, ∀ i ∈ Finset.univ \ S, max 0 (t * a i - α j) = 0 := fun t htL i hi ↦ by
    rw [Finset.mem_sdiff, mem_softThreshActiveFinset_iff] at hi
    exact max_eq_left <| sub_nonpos.mpr <| (mul_le_mul htL (not_lt.mp hi.2) (abs_nonneg _)
      hL.le).trans_eq (mul_div_cancel₀ (α j) hL.ne')
  rw [← Finset.sum_sdiff (Finset.subset_univ S),
    ← Finset.sum_sdiff (s₁ := S) (Finset.subset_univ S)]
  refine add_le_add (Finset.sum_congr rfl fun i hi ↦ by
    rw [hinact wOpt (min_le_right _ _) i hi, hinact |w| hw i hi]).le ?_
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_act : α j / L < a i := mem_softThreshActiveFinset_iff.mp hi
  have ha_pos : 0 < a i := (div_nonneg (hα j) hL.le).trans_lt hi_act
  have hkey : α j / pL j = α j / a i ∨ L ≤ c := by
    rcases hmode j with hα0 | hσ_low | hunif
    · exact Or.inl (by simp only [hα0, zero_div])
    · exact Or.inr (by dsimp only [c]; linarith)
    · refine Or.inl (congrArg (α j / ·) ?_)
      dsimp only [pL, a]; rw [softThreshActiveRatio_apply,
        Finset.sum_congr rfl (fun k hk ↦ by rw [hunif k hk i hi]),
        Finset.sum_congr rfl (fun k hk ↦ hunif k hk i hi),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcard : (0 : ℝ) < (softThreshActiveFinset xData v α L j).card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
      dsimp only [a] at ha_pos; field_simp [hcard.ne', ha_pos.ne']
  dsimp only [wOpt]; rw [softThreshWeightOpt_apply, add_sub_assoc]
  change (c * a i - max 0 (min (α j / pL j + c) L * a i - α j)) ^ 2 ≤ _
  rcases lt_or_ge (α j / pL j + c) L with hlt | hge
  · have hq : α j / pL j = α j / a i :=
      hkey.resolve_right fun hLc ↦ not_le.mpr hlt (by linarith [div_nonneg (hα j) hp_pos.le])
    rw [min_eq_left hlt.le, hq, show (α j / a i + c) * a i - α j = c * a i by
        field_simp [ha_pos.ne']; ring,
      max_eq_right (mul_nonneg hc ha_pos.le), sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
  · rw [min_eq_right hge]
    have hL_ai : α j ≤ L * a i := by linarith [(div_lt_iff₀ hL).mp hi_act]
    have hcap : L * a i - α j ≤ c * a i := hkey.elim
      (fun hq ↦ by
        rw [hq] at hge
        have hr : (α j / a i + c) * a i = α j + c * a i := by field_simp [ha_pos.ne']
        linarith [mul_le_mul_of_nonneg_right hge ha_pos.le])
      fun hLc ↦ by linarith [mul_le_mul_of_nonneg_right hLc ha_pos.le, hα j]
    have hm : max 0 (|w| * a i - α j) ≤ L * a i - α j :=
      max_le (by linarith) (sub_le_sub_right (mul_le_mul_of_nonneg_right hw ha_pos.le) _)
    rw [max_eq_right (by linarith)]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- Repaired global training optimality of `WOpt` for `softThreshLinearResidual` over the
`L`-Lipschitz diagonal linear class under active coverage and per-mode active uniformity. -/
theorem isMinOn_softThreshLinear_approxTrainingLoss {N : ℕ} [NeZero N]
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ α : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : L ∈ Set.Ioo (0 : ℝ) 1)
    (hα : ∀ j, 0 ≤ α j) (xData : Fin N → X)
    (hdata : ∀ j, ∃ i : Fin N, α j / L < |⟪xData i, v j⟫_ℝ|)
    (hmode : ∀ j, α j = 0 ∨ σ j ^ 2 ≤ 1 - L ∨
      ∀ i₁ ∈ softThreshActiveFinset xData v α L j,
        ∀ i₂ ∈ softThreshActiveFinset xData v α L j, |⟪xData i₁, v j⟫_ℝ| = |⟪xData i₂, v j⟫_ℝ|) :
    let pL := softThreshActiveRatio xData v α L
    let WOpt := orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ α pL L)
      (bddAbove_abs_softThreshWeightOpt h hα (softThreshActiveRatio_nonneg xData v α L) L)
    let C : Set (X →L[ℝ] X) := {W | IsDiagLinearParam h.orthonormal_right W ∧
      LipschitzWith L.toNNReal (softThreshLinearResidual v α W)}
    WOpt ∈ C ∧ IsMinOn (fun W ↦ approxTrainingLoss Atilde (softThreshLinearResidual v α W) xData)
      C WOpt := by
  intro pL WOpt C; let hpL := softThreshActiveRatio_nonneg xData v α L
  refine ⟨⟨(isDiagLinearParam_iff h.orthonormal_right WOpt).mpr
      ⟨softThreshWeightOpt σ α pL L, bddAbove_abs_softThreshWeightOpt h hα hpL L, rfl⟩,
      lipschitzWith_softThreshOpt h hnorm hL.1.le hα hpL⟩, ?_⟩
  rw [isMinOn_iff]; rintro W ⟨hW_diag, hLip⟩
  obtain ⟨w, hw, rfl⟩ := (isDiagLinearParam_iff h.orthonormal_right W).mp hW_diag
  have hwL : ∀ j, |w j| ≤ L := fun j ↦ by
    have h0 := (lipschitzWith_softThreshLinearResidual_iff h.orthonormal_right hα w hw
      L.toNNReal).mp hLip j
    rwa [Real.coe_toNNReal L hL.1.le] at h0
  have hle_tot := hasSum_le (fun j ↦
      softThreshCoord_opt_le hL.1 hα (h.singularValue_sq_le_one hnorm) hdata hmode (hwL j) j)
    (hasSum_softThreshLinear_approxTrainingLoss h hα xData (softThreshWeightOpt σ α pL L)
      (bddAbove_abs_softThreshWeightOpt h hα hpL L))
    (hasSum_softThreshLinear_approxTrainingLoss h hα xData w hw)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  dsimp only [WOpt]; nlinarith

/-- Single-sample (`N = 1`) global training optimality for `softThreshLinearResidual`. -/
theorem isMinOn_softThreshLinear_approxTrainingLoss_single
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ α : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : L ∈ Set.Ioo (0 : ℝ) 1)
    (hα : ∀ j, 0 ≤ α j) (xData : Fin 1 → X) (hdata : ∀ j, α j / L < |⟪xData 0, v j⟫_ℝ|) :
    let pL := softThreshActiveRatio xData v α L
    let WOpt := orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ α pL L)
      (bddAbove_abs_softThreshWeightOpt h hα (softThreshActiveRatio_nonneg xData v α L) L)
    let C : Set (X →L[ℝ] X) := {W | IsDiagLinearParam h.orthonormal_right W ∧
      LipschitzWith L.toNNReal (softThreshLinearResidual v α W)}
    WOpt ∈ C ∧ IsMinOn (fun W ↦ approxTrainingLoss Atilde (softThreshLinearResidual v α W) xData)
      C WOpt :=
  isMinOn_softThreshLinear_approxTrainingLoss h hnorm hL hα xData (fun j ↦ ⟨0, hdata j⟩)
    (fun _ ↦ Or.inr <| Or.inr fun i₁ _ i₂ _ ↦ by rw [Subsingleton.elim i₁ i₂])

omit [CompleteSpace Y] in
/-- Unconditional mode-indexed data-dependent filter series for `iResNetInv` of `WOpt`. -/
theorem hasSum_iResNetInv_softThreshOpt {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ α pL : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1)
    {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1) (hα : ∀ j, 0 ≤ α j) (hpL : ∀ j, 0 ≤ pL j)
    {hLn : L.toNNReal < 1} {hf : LipschitzWith L.toNNReal (softThreshLinearResidual v α
      (orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ α pL L)
        (bddAbove_abs_softThreshWeightOpt h hα hpL L)))}
    {z : X} (hz : z ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) :
    HasSum (fun j ↦ (softThreshDataDepFilter L (α j) (pL j) (σ j ^ 2) ⟪z, v j⟫_ℝ * ⟪z, v j⟫_ℝ) •
        v j)
      (iResNetInv (softThreshLinearResidual v α (orthonormalDiagOp h.orthonormal_right
        (softThreshWeightOpt σ α pL L) (bddAbove_abs_softThreshWeightOpt h hα hpL L)))
        hLn hf z) := by
  let g : ι → ℝ → ℝ := fun j t ↦ Real.softThreshold (α j) (min (α j / pL j + 1 - σ j ^ 2) L * t)
  have hg : ∀ j, LipschitzWith L.toNNReal (g j) := fun j ↦ by
    rw [lipschitzWith_softThreshold_mul_iff (hα j) _ L.toNNReal, Real.coe_toNNReal L hL.1]
    exact abs_softThreshWeightOpt_le h hnorm hL.1 hα hpL j
  have hg0 : Summable fun j ↦ g j 0 ^ 2 := by
    simpa only [g, mul_zero] using summable_softThresh_zero hα
  have hdiag_eq := softThreshLinearResidual_orthonormalDiagOp h.orthonormal_right α
    (softThreshWeightOpt σ α pL L) (bddAbove_abs_softThreshWeightOpt h hα hpL L)
  let xbar := iResNetInv (orthonormalDiagMap v g) hLn
    (lipschitzWith_orthonormalDiagMap h.orthonormal_right hg hg0) z
  rw [show iResNetInv _ hLn hf z = xbar by congr 1]
  have hphi : xbar - orthonormalDiagMap v g xbar = z := by
    rw [← iResNetPhi_apply]; exact iResNetPhi_iResNetInv _ hLn _ z
  refine (hasSum_of_sub_orthonormalDiagMap_eq_of_mem_closure_span h.orthonormal_right
    (h.closure_span_right_eq_orthogonal_ker.symm ▸ hz) hphi).congr_fun fun j ↦ ?_
  rw [inner_iResNetInv_orthonormalDiagMap h.orthonormal_right hLn hg hg0 z j,
    iResNetInv_softThreshCoord_eq hL (hα j) (hpL j) (h.singularValue_sq_le_one hnorm j)
      (hg j) ⟪z, v j⟫_ℝ]

/-- Unconditional mode-indexed data-dependent filter series for `iResNetReconstruct` of `WOpt`. -/
theorem hasSum_iResNetReconstruct_softThreshOpt {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ α pL : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1)
    {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1) (hα : ∀ j, 0 ≤ α j) (hpL : ∀ j, 0 ≤ pL j)
    {hLn : L.toNNReal < 1} {hf : LipschitzWith L.toNNReal (softThreshLinearResidual v α
      (orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ α pL L)
        (bddAbove_abs_softThreshWeightOpt h hα hpL L)))} (y : Y) :
    HasSum (fun j ↦ (softThreshDataDepFilter L (α j) (pL j) (σ j ^ 2) (σ j * ⟪y, u j⟫_ℝ) *
        σ j * ⟪y, u j⟫_ℝ) • v j)
      (iResNetReconstruct Atilde (softThreshLinearResidual v α (orthonormalDiagOp
        h.orthonormal_right (softThreshWeightOpt σ α pL L)
        (bddAbove_abs_softThreshWeightOpt h hα hpL L))) hLn hf y) := by
  have hadj : Atilde.adjoint y ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
    rw [Submodule.mem_orthogonal']; intro k hk
    rw [adjoint_inner_left, show Atilde k = 0 from hk, inner_zero_right]
  have hbase := hasSum_iResNetInv_softThreshOpt h hnorm hL hα hpL (hLn := hLn) (hf := hf) hadj
  rw [← iResNetReconstruct_apply] at hbase
  exact hbase.congr_fun fun j ↦ by
    rw [adjoint_inner_left, h.apply_right j, real_inner_smul_right, mul_assoc]

omit [CompleteSpace Y] in
/-- Continuous-extension filter series for `iResNetInv` when `α j = αFn (σ j ^ 2)` and
`pL j = pLFn (σ j ^ 2)`. -/
theorem hasSum_iResNetInv_softThreshOpt_ext {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ α pL : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1)
    {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1) (hα : ∀ j, 0 ≤ α j) (hpL : ∀ j, 0 ≤ pL j)
    {αFn pLFn : ℝ → ℝ} (hαFn : ∀ j, α j = αFn (σ j ^ 2)) (hpLFn : ∀ j, pL j = pLFn (σ j ^ 2))
    {hLn : L.toNNReal < 1} {hf : LipschitzWith L.toNNReal (softThreshLinearResidual v α
      (orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ α pL L)
        (bddAbove_abs_softThreshWeightOpt h hα hpL L)))}
    {z : X} (hz : z ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) :
    let rL : ℝ → ℝ → ℝ := fun u s ↦ softThreshDataDepFilter L (αFn u) (pLFn u) u s
    HasSum (fun j ↦ (rL (σ j ^ 2) ⟪z, v j⟫_ℝ * ⟪z, v j⟫_ℝ) • v j)
      (iResNetInv (softThreshLinearResidual v α (orthonormalDiagOp h.orthonormal_right
        (softThreshWeightOpt σ α pL L) (bddAbove_abs_softThreshWeightOpt h hα hpL L)))
        hLn hf z) :=
  (hasSum_iResNetInv_softThreshOpt h hnorm hL hα hpL (hLn := hLn) (hf := hf) hz).congr_fun
    fun j ↦ by dsimp only; rw [← hαFn j, ← hpLFn j]

/-- Continuous-extension filter series for `iResNetReconstruct` and `dataDepFilterF`. -/
theorem hasSum_iResNetReconstruct_softThreshOpt_ext {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ α pL : ι → ℝ} (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1)
    {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1) (hα : ∀ j, 0 ≤ α j) (hpL : ∀ j, 0 ≤ pL j)
    {αFn pLFn : ℝ → ℝ} (hαFn : ∀ j, α j = αFn (σ j ^ 2)) (hpLFn : ∀ j, pL j = pLFn (σ j ^ 2))
    {hLn : L.toNNReal < 1} {hf : LipschitzWith L.toNNReal (softThreshLinearResidual v α
      (orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ α pL L)
        (bddAbove_abs_softThreshWeightOpt h hα hpL L)))} (y : Y) :
    let rL : ℝ → ℝ → ℝ := fun u s ↦ softThreshDataDepFilter L (αFn u) (pLFn u) u s
    let T := iResNetReconstruct Atilde (softThreshLinearResidual v α (orthonormalDiagOp
      h.orthonormal_right (softThreshWeightOpt σ α pL L)
      (bddAbove_abs_softThreshWeightOpt h hα hpL L))) hLn hf y
    HasSum (fun j ↦ (rL (σ j ^ 2) (σ j * ⟪y, u j⟫_ℝ) * σ j * ⟪y, u j⟫_ℝ) • v j) T ∧
      HasSum (fun j ↦ (dataDepFilterF rL (σ j) ⟪y, u j⟫_ℝ * (σ j)⁻¹ * ⟪y, u j⟫_ℝ) • v j) T := by
  intro rL T
  have h₁ : HasSum (fun j ↦ (rL (σ j ^ 2) (σ j * ⟪y, u j⟫_ℝ) * σ j * ⟪y, u j⟫_ℝ) • v j) T :=
    (hasSum_iResNetReconstruct_softThreshOpt h hnorm hL hα hpL
      (hLn := hLn) (hf := hf) y).congr_fun fun j ↦ by dsimp only [rL]; rw [← hαFn j, ← hpLFn j]
  refine ⟨h₁, h₁.congr_fun fun j ↦ ?_⟩
  rw [dataDepFilterF_apply, show σ j ^ 2 * rL (σ j ^ 2) (σ j * ⟪y, u j⟫_ℝ) * (σ j)⁻¹ =
      rL (σ j ^ 2) (σ j * ⟪y, u j⟫_ℝ) * σ j by field_simp [(h.singularValue_pos j).ne']]

end SoftThreshTrainingAndFilter

/-! ### 4. Boundary Continuity and Three-Piece Matched Evaluation -/

/-- At `|s| = αVal / min (αVal / pVal + 1 - u) L`, both filter branches evaluate to `1`. -/
theorem softThreshDataDepFilter_boundary_eq_one {L αVal pVal u s : ℝ}
    (hL0 : 0 < L) (hL1 : L < 1) (hα : 0 < αVal) (hp : 0 < pVal) (hu : u ≤ 1)
    (hs : |s| = αVal / min (αVal / pVal + 1 - u) L) :
    let wVal := min (αVal / pVal + 1 - u) L
    (max (u - αVal / pVal) (1 - L))⁻¹ * ((|s| - αVal) / |s|) =
        (1 - wVal) / max (u - αVal / pVal) (1 - L) ∧
      (1 - wVal) / max (u - αVal / pVal) (1 - L) = 1 ∧
      softThreshDataDepFilter L αVal pVal u s = 1 := by
  intro wVal
  have hw_pos : 0 < wVal := softThreshWeight_pos hL0 hu hα.le hp (Or.inl hα)
  have h1w : 1 - wVal = max (u - αVal / pVal) (1 - L) := one_sub_min_eq_max _ _ _
  have h1w_pos : 0 < 1 - wVal := by linarith [min_le_right (αVal / pVal + 1 - u) L]
  have hmul : wVal * |s| = αVal := by rw [hs, mul_div_cancel₀ αVal hw_pos.ne']
  have hs_ne : |s| ≠ 0 := by rw [hs]; exact (div_pos hα hw_pos).ne'
  refine ⟨by rw [sub_div, div_self hs_ne, ← hmul, mul_div_cancel_right₀ wVal hs_ne,
      inv_mul_eq_div], by rw [← h1w, div_self h1w_pos.ne'], ?_⟩
  dsimp only [wVal] at hmul; rw [softThreshDataDepFilter_apply, hmul]
  exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl αVal)

/-- Joint continuity of `softThreshDataDepFilter L (αFn u) (pLFn u) u s` on `[0, 1] × ℝ`. -/
theorem continuousOn_softThreshDataDepFilter_ext {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    {αFn pLFn : ℝ → ℝ} (hα_cont : ContinuousOn αFn (Set.Icc 0 1))
    (hp_cont : ContinuousOn pLFn (Set.Icc 0 1))
    (hact : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < αFn u ∧ αFn u < L * pLFn u) :
    ContinuousOn (fun q : ℝ × ℝ ↦ softThreshDataDepFilter L (αFn q.1) (pLFn q.1) q.1 q.2)
      (Set.Icc 0 1 ×ˢ Set.univ) := by
  have hp_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < pLFn u := fun u hu ↦
    pos_of_mul_pos_right ((hact u hu).1.trans (hact u hu).2) hL0.le
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.univ
  have hαS : ContinuousOn (fun q : ℝ × ℝ ↦ αFn q.1) S :=
    hα_cont.comp continuousOn_fst fun _ hq ↦ hq.1
  have hquot : ContinuousOn (fun q : ℝ × ℝ ↦ αFn q.1 / pLFn q.1) S :=
    hαS.div (hp_cont.comp continuousOn_fst fun _ hq ↦ hq.1) fun q hq ↦ (hp_pos q.1 hq.1).ne'
  let wFn : ℝ × ℝ → ℝ := fun q ↦ min (αFn q.1 / pLFn q.1 + 1 - q.1) L
  have hw_cont : ContinuousOn wFn S :=
    ((hquot.add continuousOn_const).sub continuousOn_fst).inf continuousOn_const
  have hw_pos : ∀ q ∈ S, 0 < wFn q := fun q hq ↦
    softThreshWeight_pos hL0 hq.1.2 (hact q.1 hq.1).1.le (hp_pos q.1 hq.1)
      (Or.inl (hact q.1 hq.1).1)
  let denFn : ℝ × ℝ → ℝ := fun q ↦ max (q.1 - αFn q.1 / pLFn q.1) (1 - L)
  have hden_cont : ContinuousOn denFn S := (continuousOn_fst.sub hquot).sup continuousOn_const
  let mFn : ℝ × ℝ → ℝ := fun q ↦ max |q.2| (αFn q.1 / wFn q)
  have hm_cont : ContinuousOn mFn S := ((continuous_abs.comp continuous_snd).continuousOn).sup
    (hαS.div hw_cont fun q hq ↦ (hw_pos q hq).ne')
  refine ((hden_cont.inv₀ fun _ _ ↦ (lt_of_lt_of_le (sub_pos.mpr hL1) (le_max_right _ _)).ne').mul
    ((hm_cont.sub hαS).div hm_cont fun q hq ↦
      (lt_of_lt_of_le (div_pos (hact q.1 hq.1).1 (hw_pos q hq)) (le_max_right _ _)).ne')).congr
    fun q hq ↦ ?_
  rw [softThreshDataDepFilter_eq_div_cond (hw_pos q hq) q.2]
  change (if αFn q.1 / wFn q < |q.2| then (denFn q)⁻¹ * ((|q.2| - αFn q.1) / |q.2|) else 1) = _
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.div_apply, Pi.sub_apply, mFn]
  split_ifs with hlt
  · rw [max_eq_left hlt.le]
  · rw [max_eq_right (not_lt.mp hlt)]
    have hpq := div_pos (hact q.1 hq.1).1 (hw_pos q hq)
    have hbd := softThreshDataDepFilter_boundary_eq_one hL0 hL1 (hact q.1 hq.1).1
      (hp_pos q.1 hq.1) hq.1.2 (s := αFn q.1 / wFn q) (abs_of_pos hpq)
    rw [abs_of_pos hpq] at hbd; exact (hbd.1.trans hbd.2.1).symm

/-- Strict kink ordering `αVal / (L * pVal) < αVal / pVal + 1 - L` for `0 < L < 1`, `0 < pVal`,
and `αVal < L * pVal`. -/
private theorem div_mul_lt_div_add_one_sub {L αVal pVal : ℝ}
    (hL0 : 0 < L) (hL1 : L < 1) (hp : 0 < pVal)
    (hact : αVal < L * pVal) : αVal / (L * pVal) < αVal / pVal + 1 - L := by
  have hdiff : (αVal / pVal + 1 - L) - αVal / (L * pVal) =
      (L * pVal - αVal) * (1 - L) / (L * pVal) := by field_simp [hL0.ne', hp.ne']; ring
  linarith [div_pos (mul_pos (sub_pos.mpr hact) (sub_pos.mpr hL1)) (mul_pos hL0 hp)]

/-- Three-piece evaluation of `softThreshDataDepFilter` at `s = ±(pVal * u)` on `[0, 1]`. -/
theorem softThreshDataDepFilter_apply_matched {L αVal pVal u s : ℝ}
    (hL0 : 0 < L) (hL1 : L < 1) (hα : 0 ≤ αVal) (hp : 0 < pVal)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hs : s = pVal * u ∨ s = -(pVal * u)) :
    softThreshDataDepFilter L αVal pVal u s =
      if u ≤ αVal / (L * pVal) then 1
      else if u ≤ αVal / pVal + 1 - L then (1 - L)⁻¹ * (1 - αVal / (pVal * u)) else u⁻¹ := by
  have hs_abs : |s| = pVal * u := by
    rcases hs with rfl | rfl <;> simp [abs_of_nonneg (mul_nonneg hp.le hu.1)]
  let wVal := min (αVal / pVal + 1 - u) L
  rw [softThreshDataDepFilter_apply, hs_abs]
  change (if αVal < wVal * (pVal * u) then
      (max (u - αVal / pVal) (1 - L))⁻¹ * ((pVal * u - αVal) / (pVal * u)) else 1) = _
  rcases le_or_gt u (αVal / (L * pVal)) with hk₁ | hk₁
  · have hle : wVal * (pVal * u) ≤ αVal :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hp.le hu.1)).trans
        (by linarith [(le_div_iff₀ (mul_pos hL0 hp)).mp hk₁])
    simp only [hk₁, not_lt.mpr hle, ↓reduceIte]
  · rcases le_or_gt u (αVal / pVal + 1 - L) with hk₂ | hk₂
    · have hw_eq : wVal = L := min_eq_right (by linarith)
      have hgt : αVal < wVal * (pVal * u) := by
        rw [hw_eq]; linarith [(div_lt_iff₀ (mul_pos hL0 hp)).mp hk₁]
      have hu_pos : 0 < u := (div_nonneg hα (mul_pos hL0 hp).le).trans_lt hk₁
      simp only [not_le.mpr hk₁, hk₂, hgt, ↓reduceIte, max_eq_right (by linarith :
        u - αVal / pVal ≤ 1 - L), sub_div, div_self (mul_pos hp hu_pos).ne']
    · have hw_eq : wVal = αVal / pVal + 1 - u := min_eq_left (by linarith)
      have hmax : max (u - αVal / pVal) (1 - L) = u - αVal / pVal := max_eq_left (by linarith)
      rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
      · have hmul : wVal * (pVal * 1) = αVal := by rw [hw_eq]; field_simp [hp.ne']; ring
        simp only [not_le.mpr hk₁, not_le.mpr hk₂, hmul, lt_irrefl, ↓reduceIte, inv_one]
      · have hu_pos : 0 < u := by linarith [div_nonneg hα hp.le]
        have hnum_pos : 0 < pVal * u - αVal := by
          linarith [(div_lt_iff₀ hp).mp (by linarith : αVal / pVal < u)]
        have hgt : αVal < wVal * (pVal * u) := by
          have hid : wVal * (pVal * u) - αVal = (1 - u) * (pVal * u - αVal) := by
            rw [hw_eq]; field_simp [hp.ne']; ring
          linarith [mul_pos (sub_pos.mpr hu_lt) hnum_pos]
        simp only [not_le.mpr hk₁, not_le.mpr hk₂, hgt, ↓reduceIte, hmax]
        rw [show u - αVal / pVal = (pVal * u - αVal) / pVal by field_simp [hp.ne']]
        field_simp [hp.ne', hu_pos.ne', hnum_pos.ne']

end Papers.arxiv_2306_01335
