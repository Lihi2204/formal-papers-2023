module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Xiaoming Yuan, Hangrui Yue,
"Accelerated primal-dual methods with enlarged step sizes and operator learning for nonsmooth
optimal control problems", arXiv:2307.00296 (v1), https://arxiv.org/abs/2307.00296v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2307_00296.PrimalDualEquivalence

/-!
# Enlarged Step-Size Bounds and Linearized ADMM Lyapunov Estimates

Step-size enlargement inequalities, self-adjoint metric operator $D$ and auxiliary parameter
$\sigma$, subproblem variational-inequality inner-product estimates, and strict Lyapunov energy
dissipation $E_{k+1} \le E_k - V_{k+1}$ for the linearized ADMM iteration (`ladmmIter`), proved
under standard Lean axioms:

- **Enlarged step-size bounds**: `enlargedStepFactor`, strict improvement
  `four_div_three_lt_enlargedStepFactor`, product-vs-reciprocal-norm equivalences
  (`stepSize_mul_lt_iff_lt_div`, `stepSize_mul_lt_of_lt_div`), enlargement implications
  (`stepSize_lt_four_div_three_of_lt_one`, `stepSize_lt_enlarged_of_lt_four_div_three`,
  `stepSize_div_lt_four_div_three_of_lt_one`, `stepSize_div_lt_enlarged_of_lt_four_div_three`),
  strict step-size enlargement existence (`exists_strictly_enlarged_stepSizes`), coercivity
  positivity (`ladmmMetricOp_coercivity_pos`), and explicit decay rate (`ladmmLyapunovDelta`).
- **Metric operator $D$ and parameter $\sigma$**: `ladmmMetricOp`, `ladmmSigma`, `ladmmMetricSq`,
  self-adjointness (`adjoint_ladmmMetricOp`, `inner_ladmmMetricOp_comm`), operator splitting
  (`id_sub_adjoint_comp_eq_ladmmMetricOp_sub`), and coercivity/positivity
  (`ladmmMetricSq_ge_mul_norm_sq`, `ladmmMetricSq_nonneg`, `ladmmMetricSq_pos_of_ne_zero`).
- **Convergence lemmas and Lyapunov decay**: `ladmmIter_vi_sum_ge`, `ladmmIter_inner_diff_ge`,
  `ladmmIter_two_inner_diff_ge`, `ladmmIter_vi_elim_y`,
  `ladmmIter_neg_inner_diff_ge_metric_succ`, `ladmmIter_neg_inner_diff_ge_metric`,
  `ladmmIter_neg_inner_diff_ge_quad`, `ladmmStepEnergy`, `ladmmEnergy`, `ladmmDissipation`,
  `ladmmMetricSq_coincidence`, `ladmmEnergy_succ_le`, and `exists_delta_ladmmEnergy_succ_le`.

## Main declarations

- `Papers.arxiv_2307_00296.enlargedStepFactor`,
  `Papers.arxiv_2307_00296.stepSize_mul_lt_iff_lt_div`,
  `Papers.arxiv_2307_00296.stepSize_mul_lt_of_lt_div`,
  `Papers.arxiv_2307_00296.exists_strictly_enlarged_stepSizes`,
  `Papers.arxiv_2307_00296.ladmmLyapunovDelta`.
- `Papers.arxiv_2307_00296.ladmmMetricOp`, `Papers.arxiv_2307_00296.ladmmSigma`,
  `Papers.arxiv_2307_00296.ladmmMetricSq`, `Papers.arxiv_2307_00296.adjoint_ladmmMetricOp`,
  `Papers.arxiv_2307_00296.id_sub_adjoint_comp_eq_ladmmMetricOp_sub`,
  `Papers.arxiv_2307_00296.ladmmMetricSq_ge_mul_norm_sq`.
- `Papers.arxiv_2307_00296.ladmmIter_inner_diff_ge`,
  `Papers.arxiv_2307_00296.ladmmIter_two_inner_diff_ge`,
  `Papers.arxiv_2307_00296.ladmmIter_vi_elim_y`,
  `Papers.arxiv_2307_00296.ladmmIter_neg_inner_diff_ge_metric_succ`,
  `Papers.arxiv_2307_00296.ladmmIter_neg_inner_diff_ge_metric`,
  `Papers.arxiv_2307_00296.ladmmIter_neg_inner_diff_ge_quad`.
- `Papers.arxiv_2307_00296.ladmmStepEnergy`, `Papers.arxiv_2307_00296.ladmmEnergy`,
  `Papers.arxiv_2307_00296.ladmmDissipation`, `Papers.arxiv_2307_00296.ladmmEnergy_succ_le`,
  `Papers.arxiv_2307_00296.exists_delta_ladmmEnergy_succ_le`.

## Source correspondence

Anchored to `PDOL_final_1.tex` (`arXiv:2307.00296v1`, lines
222–241 and 398–588): `\label{convergence_condition}`, `\label{s3}`–`\label{s5}`,
`\label{Dcoincidence}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_00296

open Filter Set Topology
open scoped NNReal InnerProductSpace

private lemma two_inner_sub_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c : H) : 2 * ⟪a - c, a - b⟫_ℝ = (‖a - c‖ ^ 2 - ‖b - c‖ ^ 2) + ‖a - b‖ ^ 2 := by
  have h : ‖b - c‖ ^ 2 = ‖(a - c) - (a - b)‖ ^ 2 := by congr 1; abel
  rw [h, norm_sub_sq_real (a - c) (a - b)]; ring

private lemma two_norm_sub_sq_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c : H) : 2 * ‖a - c‖ ^ 2 ≥ (‖a - c‖ ^ 2 - ‖b - c‖ ^ 2) + (1 / 2 : ℝ) * ‖a - b‖ ^ 2 := by
  have hsum : 0 ≤ ‖(a - c) + (b - c)‖ ^ 2 := sq_nonneg _
  have hdiff : ‖a - b‖ ^ 2 = ‖(a - c) - (b - c)‖ ^ 2 := by congr 1; abel
  rw [norm_add_sq_real (a - c) (b - c)] at hsum
  rw [hdiff, norm_sub_sq_real (a - c) (b - c)]; linarith

/-! ### Enlarged Step-Size Bounds and Explicit Dissipation Rate -/

section StepSizeBounds

/-- Enlarged step-size threshold factor $\frac{4 + 2\alpha r}{3}$ exploiting strong convexity. -/
noncomputable def enlargedStepFactor (α r : ℝ) : ℝ := (4 + 2 * α * r) / 3
theorem enlargedStepFactor_def (α r : ℝ) : enlargedStepFactor α r = (4 + 2 * α * r) / 3 := by rfl
@[simp, grind =] theorem enlargedStepFactor_apply (α r : ℝ) :
    enlargedStepFactor α r = (4 + 2 * α * r) / 3 := by rfl

private lemma one_lt_four_div_three : (1 : ℝ) < 4 / 3 := by norm_num

/-- Non-strict comparison $\frac{4}{3} \le \frac{4 + 2\alpha r}{3}$ for $\alpha, r \ge 0$. -/
theorem four_div_three_le_enlargedStepFactor {α r : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r) :
    (4 : ℝ) / 3 ≤ enlargedStepFactor α r := by
  rw [enlargedStepFactor_def]; linarith [mul_nonneg hα hr]

/-- Strict improvement $\frac{4}{3} < \frac{4 + 2\alpha r}{3}$ for $\alpha > 0$ and $r > 0$. -/
theorem four_div_three_lt_enlargedStepFactor {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    (4 : ℝ) / 3 < enlargedStepFactor α r := by
  rw [enlargedStepFactor_def]; linarith [mul_pos hα hr]

/-- Positivity of `enlargedStepFactor α r` when $\alpha \ge 0$ and $r \ge 0$. -/
theorem enlargedStepFactor_pos {α r : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r) :
    0 < enlargedStepFactor α r := by
  linarith [one_lt_four_div_three, four_div_three_le_enlargedStepFactor hα hr]

/-- Auxiliary positive parameter $\sigma = \frac{2 + 4\alpha r}{2 + \alpha r} s$. -/
noncomputable def ladmmSigma (α r s : ℝ) : ℝ := ((2 + 4 * α * r) / (2 + α * r)) * s
theorem ladmmSigma_def (α r s : ℝ) :
    ladmmSigma α r s = ((2 + 4 * α * r) / (2 + α * r)) * s := by rfl
@[simp, grind =] theorem ladmmSigma_apply (α r s : ℝ) :
    ladmmSigma α r s = ((2 + 4 * α * r) / (2 + α * r)) * s := by rfl

/-- Strict positivity of `ladmmSigma α r s` for $\alpha \ge 0$, $r > 0$, and $s > 0$. -/
theorem ladmmSigma_pos {α r s : ℝ} (hα : 0 ≤ α) (hr : 0 < r) (hs : 0 < s) :
    0 < ladmmSigma α r s := by
  rw [ladmmSigma_def]; have hαr := mul_nonneg hα hr.le
  exact mul_pos (div_pos (by linarith) (by linarith)) hs

/-- Nonnegativity of `ladmmSigma α r s` for $\alpha \ge 0$, $r \ge 0$, and $s \ge 0$. -/
theorem ladmmSigma_nonneg {α r s : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ ladmmSigma α r s := by
  rw [ladmmSigma_def]; have hαr := mul_nonneg hα hr
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hs

variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Equivalence between $r s \|S\|^2 < \frac{4 + 2\alpha r}{3}$ and
$r s < \frac{4 + 2\alpha r}{3} \cdot \frac{1}{\|S\|^2}$ when $S \ne 0$. -/
theorem stepSize_mul_lt_iff_lt_div {S : U →L[ℝ] Y} (hS : S ≠ 0) (α r s : ℝ) :
    r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3 ↔
      r * s < ((4 + 2 * α * r) / 3) * (1 / ‖S‖ ^ 2) := by
  rw [mul_one_div, lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hS))]

/-- Positive step sizes $r, s > 0$ satisfying
$r s < \frac{4 + 2\alpha r}{3} \cdot \frac{1}{\|S\|^2}$ force $S \ne 0$ and
$r s \|S\|^2 < \frac{4 + 2\alpha r}{3}$. -/
theorem stepSize_mul_lt_of_lt_div {S : U →L[ℝ] Y} {α r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s < ((4 + 2 * α * r) / 3) * (1 / ‖S‖ ^ 2)) :
    S ≠ 0 ∧ r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3 := by
  have hS : S ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hrs; norm_num at hrs; linarith [mul_pos hr hs]
  exact ⟨hS, (stepSize_mul_lt_iff_lt_div hS α r s).2 hrs⟩

/-- Classical condition $r s \|S\|^2 < 1$ implies $r s \|S\|^2 < \frac{4}{3}$. -/
theorem stepSize_lt_four_div_three_of_lt_one {S : U →L[ℝ] Y} {r s : ℝ}
    (h : r * s * ‖S‖ ^ 2 < 1) : r * s * ‖S‖ ^ 2 < 4 / 3 :=
  lt_trans h one_lt_four_div_three

/-- Generic convex condition $r s \|S\|^2 < \frac{4}{3}$ implies the enlarged bound
$r s \|S\|^2 < \frac{4 + 2\alpha r}{3}$ for $\alpha, r > 0$. -/
theorem stepSize_lt_enlarged_of_lt_four_div_three {S : U →L[ℝ] Y} {α r s : ℝ}
    (hα : 0 < α) (hr : 0 < r) (h : r * s * ‖S‖ ^ 2 < 4 / 3) :
    r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3 := by
  rw [← enlargedStepFactor_def]; exact lt_trans h (four_div_three_lt_enlargedStepFactor hα hr)

/-- Reciprocal-norm enlargement from $r s < \frac{1}{\|S\|^2}$ to
$r s < \frac{4}{3} \cdot \frac{1}{\|S\|^2}$ for $r, s > 0$. -/
theorem stepSize_div_lt_four_div_three_of_lt_one {S : U →L[ℝ] Y} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (h : r * s < 1 / ‖S‖ ^ 2) :
    r * s < (4 / 3) * (1 / ‖S‖ ^ 2) := by
  have hpos : 0 < 1 / ‖S‖ ^ 2 := lt_trans (mul_pos hr hs) h; linarith

/-- Reciprocal-norm enlargement from $r s < \frac{4}{3} \cdot \frac{1}{\|S\|^2}$ to
$r s < \frac{4 + 2\alpha r}{3} \cdot \frac{1}{\|S\|^2}$ for $\alpha, r, s > 0$. -/
theorem stepSize_div_lt_enlarged_of_lt_four_div_three {S : U →L[ℝ] Y} {α r s : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (h : r * s < (4 / 3) * (1 / ‖S‖ ^ 2)) :
    r * s < ((4 + 2 * α * r) / 3) * (1 / ‖S‖ ^ 2) := by
  have hinv_pos : 0 < 1 / ‖S‖ ^ 2 := by
    by_contra hle; push Not at hle
    linarith [mul_pos hr hs, mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 4 / 3) hle]
  exact lt_trans h (mul_lt_mul_of_pos_right (by linarith [mul_pos hα hr]) hinv_pos)

/-- Existence of strictly enlarged step sizes $r, s > 0$ strictly between
$\frac{4}{3} \cdot \frac{1}{\|S\|^2}$ and $\frac{4 + 2\alpha r}{3} \cdot \frac{1}{\|S\|^2}$
whenever $S \ne 0$ and $\alpha > 0$. -/
theorem exists_strictly_enlarged_stepSizes {S : U →L[ℝ] Y} (hS : S ≠ 0) {α : ℝ} (hα : 0 < α) :
    ∃ r > 0, ∃ s > 0, (4 / 3) * (1 / ‖S‖ ^ 2) < r * s ∧
      r * s < ((4 + 2 * α * r) / 3) * (1 / ‖S‖ ^ 2) := by
  have hinv : 0 < 1 / ‖S‖ ^ 2 := one_div_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hS))
  refine ⟨1, zero_lt_one, ((4 + α) / 3) * (1 / ‖S‖ ^ 2), mul_pos (by linarith) hinv, ?_, ?_⟩
  · rw [one_mul]; exact mul_lt_mul_of_pos_right (by linarith) hinv
  · rw [one_mul, mul_one]; exact mul_lt_mul_of_pos_right (by linarith) hinv

/-- Strict positivity of the coercivity constant $\frac{1}{r} - \frac{3 s \|S\|^2}{4 + 2\alpha r}$
under $r s \|S\|^2 < \frac{4 + 2\alpha r}{3}$. -/
theorem ladmmMetricOp_coercivity_pos (S : U →L[ℝ] Y) {α r s : ℝ} (hα : 0 ≤ α) (hr : 0 < r)
    (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3) :
    0 < 1 / r - 3 * s * ‖S‖ ^ 2 / (4 + 2 * α * r) := by
  rw [sub_pos, div_lt_div_iff₀ (by linarith [mul_nonneg hα hr.le]) hr]; linarith

/-- Explicit Lyapunov dissipation rate $\delta \in (0, \frac{1}{2s})$ witnessing strict energy
decay under $r s \|S\|^2 < \frac{4 + 2\alpha r}{3}$. -/
noncomputable def ladmmLyapunovDelta (S : U →L[ℝ] Y) (α r s : ℝ) : ℝ :=
  min (1 / (4 * s)) (((3 * α * r / 2) * (1 / r - 3 * s * ‖S‖ ^ 2 / (4 + 2 * α * r))) /
    (1 + s ^ 2 * ‖S‖ ^ 2 / 2))
theorem ladmmLyapunovDelta_def (S : U →L[ℝ] Y) (α r s : ℝ) :
    ladmmLyapunovDelta S α r s = min (1 / (4 * s))
      (((3 * α * r / 2) * (1 / r - 3 * s * ‖S‖ ^ 2 / (4 + 2 * α * r))) /
        (1 + s ^ 2 * ‖S‖ ^ 2 / 2)) := by rfl
@[simp, grind =] theorem ladmmLyapunovDelta_apply (S : U →L[ℝ] Y) (α r s : ℝ) :
    ladmmLyapunovDelta S α r s = min (1 / (4 * s))
      (((3 * α * r / 2) * (1 / r - 3 * s * ‖S‖ ^ 2 / (4 + 2 * α * r))) /
        (1 + s ^ 2 * ‖S‖ ^ 2 / 2)) := by rfl

/-- Strict positivity and $\frac{1}{2s}$ upper bound for `ladmmLyapunovDelta`. -/
theorem ladmmLyapunovDelta_mem_Ioo (S : U →L[ℝ] Y) {α r s : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3) :
    ladmmLyapunovDelta S α r s ∈ Set.Ioo 0 (1 / (2 * s)) := by
  rw [ladmmLyapunovDelta_def]; have hc := ladmmMetricOp_coercivity_pos S hα.le hr hrs
  refine ⟨lt_min (by positivity) (div_pos (mul_pos (by positivity) hc) (by positivity)),
    lt_of_le_of_lt (min_le_left _ _) (one_div_lt_one_div_of_lt (by positivity) (by linarith))⟩

end StepSizeBounds

/-! ### Self-Adjoint Metric Operator $D$, Quadratic Form $\|\cdot\|_D^2$, and Step Energy -/

section MetricOperator

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (S : U →L[ℝ] Y)

/-- Self-adjoint proximal metric operator
$D = \frac{1}{r} I - \frac{3 s}{4 + 2\alpha r} S^* S$ for linearized ADMM. -/
noncomputable def ladmmMetricOp (α r s : ℝ) : U →L[ℝ] U :=
  (1 / r) • ContinuousLinearMap.id ℝ U -
    (3 * s / (4 + 2 * α * r)) • (ContinuousLinearMap.adjoint S).comp S
theorem ladmmMetricOp_def (α r s : ℝ) :
    ladmmMetricOp S α r s = (1 / r) • ContinuousLinearMap.id ℝ U -
      (3 * s / (4 + 2 * α * r)) • (ContinuousLinearMap.adjoint S).comp S := by rfl
@[simp, grind =] theorem ladmmMetricOp_apply (α r s : ℝ) (v : U) :
    ladmmMetricOp S α r s v =
      (1 / r) • v - (3 * s / (4 + 2 * α * r)) • ContinuousLinearMap.adjoint S (S v) := by rfl

/-- Quadratic form $\|v\|_D^2 = \langle v, D v \rangle$ associated with `ladmmMetricOp`. -/
noncomputable def ladmmMetricSq (α r s : ℝ) (v : U) : ℝ := ⟪v, ladmmMetricOp S α r s v⟫_ℝ
theorem ladmmMetricSq_def (α r s : ℝ) (v : U) :
    ladmmMetricSq S α r s v = ⟪v, ladmmMetricOp S α r s v⟫_ℝ := by rfl

/-- Explicit norm expansion $\|v\|_D^2 = \frac{1}{r}\|v\|^2 - \frac{3s}{4 + 2\alpha r}\|S v\|^2$. -/
theorem ladmmMetricSq_eq (α r s : ℝ) (v : U) :
    ladmmMetricSq S α r s v = (1 / r) * ‖v‖ ^ 2 - (3 * s / (4 + 2 * α * r)) * ‖S v‖ ^ 2 := by
  rw [ladmmMetricSq_def, ladmmMetricOp_apply, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

@[simp, grind =] theorem ladmmMetricSq_zero (α r s : ℝ) : ladmmMetricSq S α r s 0 = 0 := by
  rw [ladmmMetricSq_def, map_zero, inner_zero_right]

/-- Self-adjointness of the metric operator `ladmmMetricOp`. -/
theorem adjoint_ladmmMetricOp (α r s : ℝ) :
    ContinuousLinearMap.adjoint (ladmmMetricOp S α r s) = ladmmMetricOp S α r s := by
  ext u; refine ext_inner_left ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ladmmMetricOp_apply, ladmmMetricOp_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]

/-- Symmetry of the bilinear form $\langle u, D v \rangle = \langle D u, v \rangle$. -/
theorem inner_ladmmMetricOp_comm (α r s : ℝ) (u v : U) :
    ⟪u, ladmmMetricOp S α r s v⟫_ℝ = ⟪ladmmMetricOp S α r s u, v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_ladmmMetricOp]

/-- Operator splitting $\frac{1}{r} I - s S^* S = D - \frac{1}{4}\sigma S^* S$ for $\alpha \ge 0$
and $r > 0$. -/
theorem id_sub_adjoint_comp_eq_ladmmMetricOp_sub {α r : ℝ} (hα : 0 ≤ α) (hr : 0 < r) (s : ℝ) :
    (1 / r) • ContinuousLinearMap.id ℝ U - s • (ContinuousLinearMap.adjoint S).comp S =
      ladmmMetricOp S α r s -
        ((1 / 4) * ladmmSigma α r s) • (ContinuousLinearMap.adjoint S).comp S := by
  have hαr : 0 ≤ α * r := mul_nonneg hα hr.le
  have hcoeff : s = 3 * s / (4 + 2 * α * r) + (1 / 4) * ladmmSigma α r s := by
    rw [ladmmSigma_def]; field_simp [show 4 + 2 * α * r ≠ 0 by linarith,
      show 2 + α * r ≠ 0 by linarith]; ring
  rw [ladmmMetricOp_def, sub_sub, ← add_smul, ← hcoeff]

/-- Lower bound $\|v\|_D^2 \ge \left(\frac{1}{r} - \frac{3 s \|S\|^2}{4 + 2\alpha r}\right)\|v\|^2$
for $\alpha \ge 0$, $r > 0$, and $s \ge 0$. -/
theorem ladmmMetricSq_ge_mul_norm_sq {α r s : ℝ} (hα : 0 ≤ α) (hr : 0 < r) (hs : 0 ≤ s) (v : U) :
    (1 / r - 3 * s * ‖S‖ ^ 2 / (4 + 2 * α * r)) * ‖v‖ ^ 2 ≤ ladmmMetricSq S α r s v := by
  have hden : 0 < 4 + 2 * α * r := by linarith [mul_nonneg hα hr.le]
  have hSv : ‖S v‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [S.le_opNorm v, norm_nonneg (S v), mul_nonneg (norm_nonneg S) (norm_nonneg v)]
  have hmul := mul_le_mul_of_nonneg_left hSv (div_nonneg (by linarith) hden.le :
    0 ≤ 3 * s / (4 + 2 * α * r))
  rw [ladmmMetricSq_eq]; linarith [show (3 * s / (4 + 2 * α * r)) * (‖S‖ ^ 2 * ‖v‖ ^ 2) =
    (3 * s * ‖S‖ ^ 2 / (4 + 2 * α * r)) * ‖v‖ ^ 2 by ring]

/-- Nonnegativity of $\|v\|_D^2$ under $r s \|S\|^2 \le \frac{4 + 2\alpha r}{3}$. -/
theorem ladmmMetricSq_nonneg {α r s : ℝ} (hα : 0 ≤ α) (hr : 0 < r) (hs : 0 ≤ s)
    (hrs : r * s * ‖S‖ ^ 2 ≤ (4 + 2 * α * r) / 3) (v : U) :
    0 ≤ ladmmMetricSq S α r s v := by
  have hc : 0 ≤ 1 / r - 3 * s * ‖S‖ ^ 2 / (4 + 2 * α * r) := by
    rw [sub_nonneg, div_le_div_iff₀ (by linarith [mul_nonneg hα hr.le]) hr]; linarith
  exact le_trans (mul_nonneg hc (sq_nonneg ‖v‖)) (ladmmMetricSq_ge_mul_norm_sq S hα hr hs v)

/-- Strict positivity of $\|v\|_D^2$ for $v \ne 0$ under $r s \|S\|^2 < \frac{4 + 2\alpha r}{3}$. -/
theorem ladmmMetricSq_pos_of_ne_zero {α r s : ℝ} (hα : 0 ≤ α) (hr : 0 < r) (hs : 0 ≤ s)
    (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3) {v : U} (hv : v ≠ 0) :
    0 < ladmmMetricSq S α r s v :=
  lt_of_lt_of_le (mul_pos (ladmmMetricOp_coercivity_pos S hα hr hrs)
    (sq_pos_of_pos (norm_pos_iff.mpr hv))) (ladmmMetricSq_ge_mul_norm_sq S hα hr hs v)

/-- Exact algebraic coincidence relating $\frac{3\alpha}{2}\|v\|^2 + (\frac{3s}{4 + 2\alpha r} -
\frac{1}{2}\sigma - \frac{1}{4}s)\|Sv\|^2$ to $\frac{3\alpha r}{2}\|v\|_D^2$. -/
theorem ladmmMetricSq_coincidence {α r : ℝ} (hα : 0 ≤ α) (hr : 0 < r) (s : ℝ) (v : U) :
    (3 * α / 2) * ‖v‖ ^ 2 +
        (3 * s / (4 + 2 * α * r) - (1 / 2) * ladmmSigma α r s - (1 / 4) * s) * ‖S v‖ ^ 2 =
      (3 * α * r / 2) * ladmmMetricSq S α r s v := by
  have hαr : 0 ≤ α * r := mul_nonneg hα hr.le
  rw [ladmmMetricSq_eq, ladmmSigma_def]
  field_simp [hr.ne', show 4 + 2 * α * r ≠ 0 by linarith, show 2 + α * r ≠ 0 by linarith]; ring

/-- Coercivity domination $\frac{3\alpha r}{2}\|v\|_D^2 - \frac{s^2 \delta}{2}\|Sv\|^2 \ge
\delta \|v\|^2$ for $\delta = \mathrm{ladmmLyapunovDelta}$. -/
theorem ladmmMetricSq_domination_of_lyapunovDelta {α r s : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3) (v : U) :
    (3 * α * r / 2) * ladmmMetricSq S α r s v -
        (s ^ 2 * ladmmLyapunovDelta S α r s / 2) * ‖S v‖ ^ 2 ≥
      ladmmLyapunovDelta S α r s * ‖v‖ ^ 2 := by
  set δ := ladmmLyapunovDelta S α r s
  have hδ_pos : 0 < δ := (ladmmLyapunovDelta_mem_Ioo S hα hr hs hrs).1
  have hδ_le : δ * (1 + s ^ 2 * ‖S‖ ^ 2 / 2) ≤
      (3 * α * r / 2) * (1 / r - 3 * s * ‖S‖ ^ 2 / (4 + 2 * α * r)) :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hD : (3 * α * r / 2) * (1 / r - 3 * s * ‖S‖ ^ 2 / (4 + 2 * α * r)) * ‖v‖ ^ 2 ≤
      (3 * α * r / 2) * ladmmMetricSq S α r s v := by
    nlinarith [ladmmMetricSq_ge_mul_norm_sq S hα.le hr hs.le v, mul_pos hα hr]
  have hSv : ‖S v‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [S.le_opNorm v, norm_nonneg (S v), mul_nonneg (norm_nonneg S) (norm_nonneg v)]
  linarith [mul_le_mul_of_nonneg_left hSv (by positivity : 0 ≤ s ^ 2 * δ / 2),
    mul_le_mul_of_nonneg_right hδ_le (sq_nonneg ‖v‖)]

/-- Single-step Lyapunov energy functional
$(\frac{1}{r} + \alpha)\|u - u^\star\|^2 + \frac{1}{s}\|\lambda - \lambda^\star\|^2 +
\frac{1}{2}\|u - u_{\mathrm{prev}}\|_D^2 + \frac{1}{8}\sigma\|S(u - u_{\mathrm{prev}})\|^2$. -/
noncomputable def ladmmStepEnergy (α r s : ℝ) (uStar : U) (lamStar : Y)
    (uPrev uCur : U) (lamCur : Y) : ℝ :=
  (1 / r + α) * ‖uCur - uStar‖ ^ 2 + (1 / s) * ‖lamCur - lamStar‖ ^ 2 +
    (1 / 2) * ladmmMetricSq S α r s (uCur - uPrev) +
    (1 / 8) * ladmmSigma α r s * ‖S (uCur - uPrev)‖ ^ 2
theorem ladmmStepEnergy_def (α r s : ℝ) (uStar : U) (lamStar : Y) (uPrev uCur : U) (lamCur : Y) :
    ladmmStepEnergy S α r s uStar lamStar uPrev uCur lamCur =
      (1 / r + α) * ‖uCur - uStar‖ ^ 2 + (1 / s) * ‖lamCur - lamStar‖ ^ 2 +
        (1 / 2) * ladmmMetricSq S α r s (uCur - uPrev) +
        (1 / 8) * ladmmSigma α r s * ‖S (uCur - uPrev)‖ ^ 2 := by rfl
@[simp, grind =] theorem ladmmStepEnergy_apply (α r s : ℝ) (uStar : U) (lamStar : Y)
    (uPrev uCur : U) (lamCur : Y) :
    ladmmStepEnergy S α r s uStar lamStar uPrev uCur lamCur =
      (1 / r + α) * ‖uCur - uStar‖ ^ 2 + (1 / s) * ‖lamCur - lamStar‖ ^ 2 +
        (1 / 2) * ladmmMetricSq S α r s (uCur - uPrev) +
        (1 / 8) * ladmmSigma α r s * ‖S (uCur - uPrev)‖ ^ 2 := by rfl

end MetricOperator

/-! ### Five Convergence Lemmas and Lyapunov Energy Decay -/

section LyapunovEstimates

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (S : U →L[ℝ] Y) (y_d : Y)

/-- Combined saddle-point and subproblem variational inequality lower bound in terms of the
auxiliary dual iterate $p^k = \lambda^k + s(Su^k - y^{k+1})$. -/
theorem ladmmIter_vi_sum_ge {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u0 : U) (y0 lam0 : Y)
    {uStar : U} {yStar lamStar : Y} (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar)
    (k : ℕ) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    let pk := cur.2.2 + s • (S cur.1 - next.2.1)
    (1 / r) * ⟪uStar - next.1, next.1 - cur.1⟫_ℝ +
      (1 / s) * ⟪lamStar - pk, next.2.2 - cur.2.2⟫_ℝ ≥ α * ‖next.1 - uStar‖ ^ 2 := by
  intro cur next pk
  obtain ⟨_, huStar_top, hvi_u, hvi_y, hvi_lam⟩ :=
    isControlVIPoint_iff.1 ((isControlSaddlePoint_iff_isControlVIPoint hα hθ_prop hθ_conv).1 hsad)
  have huNext_top := ladmmIter_theta_ne_top S y_d hα hθ_prop hθ_conv hθ_lsc hr s u0 y0 lam0 k
  have hy12 : 0 ≤ ⟪yStar - next.2.1, -pk + lamStar⟫_ℝ := by
    have hsum := add_nonneg (hvi_y next.2.1) (ladmmIter_vi_1 S y_d α θ r hs u0 y0 lam0 k yStar)
    have hrew : ⟪next.2.1 - yStar, yStar - y_d - lamStar⟫_ℝ +
        ⟪yStar - next.2.1, next.2.1 - y_d - pk⟫_ℝ =
        -‖yStar - next.2.1‖ ^ 2 + ⟪yStar - next.2.1, -pk + lamStar⟫_ℝ := by
      rw [show next.2.1 - yStar = -(yStar - next.2.1) by abel, inner_neg_left, neg_add_eq_sub,
        ← inner_sub_right, show next.2.1 - y_d - pk - (yStar - y_d - lamStar) =
          -(yStar - next.2.1) + (-pk + lamStar) by abel,
        inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖yStar - next.2.1‖]
  have hu12 : 0 ≤ -α * ‖next.1 - uStar‖ ^ 2 + ⟪S (uStar - next.1), pk - lamStar⟫_ℝ +
      (1 / r) * ⟪uStar - next.1, next.1 - cur.1⟫_ℝ := by
    have hsum := add_nonneg (hvi_u next.1 huNext_top)
      (ladmmIter_vi_2 S y_d hα hθ_prop hθ_conv hθ_lsc hr s u0 y0 lam0 k huStar_top)
    have hrew : ⟪next.1 - uStar, α • uStar + ContinuousLinearMap.adjoint S lamStar⟫_ℝ +
        ⟪uStar - next.1, α • next.1 + ContinuousLinearMap.adjoint S pk +
          (1 / r) • (next.1 - cur.1)⟫_ℝ =
        -α * ‖next.1 - uStar‖ ^ 2 + ⟪S (uStar - next.1), pk - lamStar⟫_ℝ +
          (1 / r) * ⟪uStar - next.1, next.1 - cur.1⟫_ℝ := by
      rw [show next.1 - uStar = -(uStar - next.1) by abel, norm_neg, inner_neg_left,
        neg_add_eq_sub, ← inner_sub_right,
        show α • next.1 + ContinuousLinearMap.adjoint S pk + (1 / r) • (next.1 - cur.1) -
            (α • uStar + ContinuousLinearMap.adjoint S lamStar) =
          -(α • (uStar - next.1)) + ContinuousLinearMap.adjoint S (pk - lamStar) +
            (1 / r) • (next.1 - cur.1) by rw [map_sub]; module,
        inner_add_right, inner_add_right, inner_neg_right, real_inner_smul_right,
        real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      ring
    linarith
  have hlam12 : 0 ≤ (1 / s) * ⟪lamStar - pk, next.2.2 - cur.2.2⟫_ℝ -
      ⟪lamStar - pk, S (next.1 - uStar)⟫_ℝ + ⟪lamStar - pk, next.2.1 - yStar⟫_ℝ := by
    have hsum := add_nonneg (hvi_lam pk) (ladmmIter_vi_3 S y_d α θ r hs u0 y0 lam0 k lamStar)
    have hrew : ⟪pk - lamStar, -S uStar + yStar⟫_ℝ +
        ⟪lamStar - pk, (1 / s) • (next.2.2 - cur.2.2) - (S next.1 - next.2.1)⟫_ℝ =
        (1 / s) * ⟪lamStar - pk, next.2.2 - cur.2.2⟫_ℝ -
          ⟪lamStar - pk, S (next.1 - uStar)⟫_ℝ + ⟪lamStar - pk, next.2.1 - yStar⟫_ℝ := by
      rw [show pk - lamStar = -(lamStar - pk) by abel, inner_neg_left, neg_add_eq_sub,
        ← inner_sub_right, show (1 / s) • (next.2.2 - cur.2.2) - (S next.1 - next.2.1) -
            (-S uStar + yStar) =
          (1 / s) • (next.2.2 - cur.2.2) - S (next.1 - uStar) + (next.2.1 - yStar) by
          rw [map_sub]; abel, inner_add_right, inner_sub_right, real_inner_smul_right]
    linarith
  have hc1 : ⟪yStar - next.2.1, -pk + lamStar⟫_ℝ + ⟪lamStar - pk, next.2.1 - yStar⟫_ℝ = 0 := by
    rw [show yStar - next.2.1 = -(next.2.1 - yStar) by abel,
      show -pk + lamStar = lamStar - pk by abel, inner_neg_left, real_inner_comm]; ring
  have hc2 : ⟪S (uStar - next.1), pk - lamStar⟫_ℝ - ⟪lamStar - pk, S (next.1 - uStar)⟫_ℝ = 0 := by
    rw [show uStar - next.1 = -(next.1 - uStar) by abel, map_neg,
      show pk - lamStar = -(lamStar - pk) by abel, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_comm]; ring
  linarith

/-- Cross inner-product lower bound for consecutive linearized ADMM iterates against a saddle
solution $(u^\star, y^\star, \lambda^\star)$. -/
theorem ladmmIter_inner_diff_ge {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u0 : U) (y0 lam0 : Y)
    {uStar : U} {yStar lamStar : Y} (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar)
    (k : ℕ) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    ⟪S (next.1 - cur.1), next.2.2 - cur.2.2⟫_ℝ ≥
      (1 / r) * ⟪next.1 - uStar, next.1 - cur.1⟫_ℝ +
        (1 / s) * ⟪next.2.2 - lamStar, next.2.2 - cur.2.2⟫_ℝ +
        α * ‖next.1 - uStar‖ ^ 2 := by
  intro cur next
  have hs2 := ladmmIter_vi_sum_ge S y_d hα hθ_prop hθ_conv hθ_lsc hr hs u0 y0 lam0 hsad k
  have hpk := ladmmIter_p_eq_lamNext_sub S y_d α θ r s u0 y0 lam0 k
  dsimp only at hs2 hpk
  rw [hpk, show lamStar - (next.2.2 - s • S (next.1 - cur.1)) =
      -(next.2.2 - lamStar) + s • S (next.1 - cur.1) by abel,
    show uStar - next.1 = -(next.1 - uStar) by abel,
    inner_neg_left, inner_add_left, inner_neg_left, real_inner_smul_left] at hs2
  have hs_cancel : (1 / s) * (s * ⟪S (next.1 - cur.1), next.2.2 - cur.2.2⟫_ℝ) =
      ⟪S (next.1 - cur.1), next.2.2 - cur.2.2⟫_ℝ := by field_simp [hs.ne']
  linarith

/-- Polarized two-step norm-difference lower bound on $2\langle S(u^{k+1} - u^k),
\lambda^{k+1} - \lambda^k\rangle$. -/
theorem ladmmIter_two_inner_diff_ge {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u0 : U) (y0 lam0 : Y)
    {uStar : U} {yStar lamStar : Y} (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar)
    (k : ℕ) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    2 * ⟪S (next.1 - cur.1), next.2.2 - cur.2.2⟫_ℝ ≥
      ((1 / r + α) * ‖next.1 - uStar‖ ^ 2 + (1 / s) * ‖next.2.2 - lamStar‖ ^ 2) -
        ((1 / r + α) * ‖cur.1 - uStar‖ ^ 2 + (1 / s) * ‖cur.2.2 - lamStar‖ ^ 2) +
        ((1 / r + α / 2) * ‖next.1 - cur.1‖ ^ 2 + (1 / s) * ‖next.2.2 - cur.2.2‖ ^ 2) := by
  intro cur next
  have hseq := ladmmIter_inner_diff_ge S y_d hα hθ_prop hθ_conv hθ_lsc hr hs u0 y0 lam0 hsad k
  dsimp only at hseq
  have hmul_r : (1 / r) * (2 * ⟪next.1 - uStar, next.1 - cur.1⟫_ℝ) =
      (1 / r) * ((‖next.1 - uStar‖ ^ 2 - ‖cur.1 - uStar‖ ^ 2) + ‖next.1 - cur.1‖ ^ 2) := by
    rw [two_inner_sub_eq next.1 cur.1 uStar]
  have hmul_s : (1 / s) * (2 * ⟪next.2.2 - lamStar, next.2.2 - cur.2.2⟫_ℝ) =
      (1 / s) * ((‖next.2.2 - lamStar‖ ^ 2 - ‖cur.2.2 - lamStar‖ ^ 2) +
        ‖next.2.2 - cur.2.2‖ ^ 2) := by rw [two_inner_sub_eq next.2.2 cur.2.2 lamStar]
  linarith [mul_le_mul_of_nonneg_left (two_norm_sub_sq_ge next.1 cur.1 uStar) hα]

/-- Primal subproblem variational inequality for `ladmmIter` after eliminating $y^{k+1}$ in favor
of $\lambda^{k+1}$ and $(\frac{1}{r} I - s S^* S)(u^{k+1} - u^k)$. -/
theorem ladmmIter_vi_elim_y {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r : ℝ} (hr : 0 < r) (s : ℝ) (u0 : U) (y0 lam0 : Y) (k : ℕ) {u : U} (hu : θ u ≠ ⊤) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    0 ≤ (θ u).toReal - (θ next.1).toReal +
      ⟪u - next.1, α • next.1 + ContinuousLinearMap.adjoint S next.2.2 +
        ((1 / r) • ContinuousLinearMap.id ℝ U -
          s • (ContinuousLinearMap.adjoint S).comp S) (next.1 - cur.1)⟫_ℝ := by
  intro cur next
  have hvi := ladmmIter_vi_org2 S y_d hα hθ_prop hθ_conv hθ_lsc hr s u0 y0 lam0 k hu
  have hpk := ladmmIter_p_eq_lamNext_sub S y_d α θ r s u0 y0 lam0 k
  dsimp only at hvi hpk
  rwa [hpk, map_sub, map_smul, show α • next.1 +
      (ContinuousLinearMap.adjoint S next.2.2 -
        s • ContinuousLinearMap.adjoint S (S (next.1 - cur.1))) + (1 / r) • (next.1 - cur.1) =
    α • next.1 + ContinuousLinearMap.adjoint S next.2.2 +
      ((1 / r) • ContinuousLinearMap.id ℝ U -
        s • (ContinuousLinearMap.adjoint S).comp S) (next.1 - cur.1) by
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
    abel] at hvi

/-- Three-point metric-norm lower bound on $-\langle S(u^{k+2} - u^{k+1}),
\lambda^{k+2} - \lambda^{k+1}\rangle$ for all $k \in \mathbb{N}$ without domain hypotheses on
$u^0$. -/
theorem ladmmIter_neg_inner_diff_ge_metric_succ {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s * ‖S‖ ^ 2 ≤ (4 + 2 * α * r) / 3) (u0 : U) (y0 lam0 : Y) (k : ℕ) :
    let prev := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 2);
    -⟪S (next.1 - cur.1), next.2.2 - cur.2.2⟫_ℝ ≥
      ((1 / 2) * ladmmMetricSq S α r s (next.1 - cur.1) +
          (1 / 8) * ladmmSigma α r s * ‖S (next.1 - cur.1)‖ ^ 2) +
        α * ‖next.1 - cur.1‖ ^ 2 -
        ((1 / 2) * ladmmMetricSq S α r s (cur.1 - prev.1) +
          (1 / 8) * ladmmSigma α r s * ‖S (cur.1 - prev.1)‖ ^ 2) -
        (1 / 2) * ladmmSigma α r s * ‖S (next.1 - cur.1)‖ ^ 2 := by
  intro prev cur next
  have hvi_next := ladmmIter_vi_elim_y S y_d hα hθ_prop hθ_conv hθ_lsc hr s u0 y0 lam0 (k + 1)
    (ladmmIter_theta_ne_top S y_d hα hθ_prop hθ_conv hθ_lsc hr s u0 y0 lam0 k)
  have hvi_cur := ladmmIter_vi_elim_y S y_d hα hθ_prop hθ_conv hθ_lsc hr s u0 y0 lam0 k
    (ladmmIter_theta_ne_top S y_d hα hθ_prop hθ_conv hθ_lsc hr s u0 y0 lam0 (k + 1))
  dsimp only at hvi_next hvi_cur
  set duNext : U := next.1 - cur.1; set duCur : U := cur.1 - prev.1
  set A : U →L[ℝ] U :=
    (1 / r) • ContinuousLinearMap.id ℝ U - s • (ContinuousLinearMap.adjoint S).comp S
  have hs6_raw : ⟪duNext, A (duNext - duCur)⟫_ℝ + α * ‖duNext‖ ^ 2 ≤
      -⟪S duNext, next.2.2 - cur.2.2⟫_ℝ := by
    have hsum := add_nonneg hvi_next hvi_cur
    have hrew : ⟪cur.1 - next.1, α • next.1 + ContinuousLinearMap.adjoint S next.2.2 + A duNext⟫_ℝ +
        ⟪next.1 - cur.1, α • cur.1 + ContinuousLinearMap.adjoint S cur.2.2 + A duCur⟫_ℝ =
        -α * ‖duNext‖ ^ 2 - ⟪S duNext, next.2.2 - cur.2.2⟫_ℝ - ⟪duNext, A (duNext - duCur)⟫_ℝ := by
      rw [show cur.1 - next.1 = -duNext by dsimp only [duNext]; abel,
        show next.1 - cur.1 = duNext by rfl, inner_neg_left, neg_add_eq_sub, ← inner_sub_right,
        show α • cur.1 + ContinuousLinearMap.adjoint S cur.2.2 + A duCur -
            (α • next.1 + ContinuousLinearMap.adjoint S next.2.2 + A duNext) =
          -(α • duNext) - ContinuousLinearMap.adjoint S (next.2.2 - cur.2.2) -
            A (duNext - duCur) by
          rw [(ContinuousLinearMap.adjoint S).map_sub next.2.2 cur.2.2, A.map_sub duNext duCur,
            show -(α • duNext) = α • cur.1 - α • next.1 by dsimp only [duNext]; module]; abel,
        inner_sub_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right]; ring
    linarith
  have hA_eq : A (duNext - duCur) = ladmmMetricOp S α r s (duNext - duCur) -
      ((1 / 4) * ladmmSigma α r s) • ContinuousLinearMap.adjoint S (S (duNext - duCur)) := by
    dsimp only [A]; rw [id_sub_adjoint_comp_eq_ladmmMetricOp_sub S hα hr s, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply]
  have hA_inner : ⟪duNext, A (duNext - duCur)⟫_ℝ =
      (ladmmMetricSq S α r s duNext - ⟪duNext, ladmmMetricOp S α r s duCur⟫_ℝ) +
        (-(1 / 4) * ladmmSigma α r s * ‖S duNext‖ ^ 2 +
          (1 / 4) * ladmmSigma α r s * ⟪S duNext, S duCur⟫_ℝ) := by
    rw [hA_eq, inner_sub_right, (ladmmMetricOp S α r s).map_sub duNext duCur, inner_sub_right,
      ← ladmmMetricSq_def, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      S.map_sub duNext duCur, inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have hD_cs : (1 / 2) * ladmmMetricSq S α r s duNext - (1 / 2) * ladmmMetricSq S α r s duCur ≤
      ladmmMetricSq S α r s duNext - ⟪duNext, ladmmMetricOp S α r s duCur⟫_ℝ := by
    have hD_nonneg := ladmmMetricSq_nonneg S hα hr hs.le hrs (duNext - duCur)
    have hD_expand : ladmmMetricSq S α r s (duNext - duCur) =
        ladmmMetricSq S α r s duNext - 2 * ⟪duNext, ladmmMetricOp S α r s duCur⟫_ℝ +
          ladmmMetricSq S α r s duCur := by
      rw [ladmmMetricSq_def, (ladmmMetricOp S α r s).map_sub duNext duCur, inner_sub_left,
        inner_sub_right, inner_sub_right, ← ladmmMetricSq_def, ← ladmmMetricSq_def,
        inner_ladmmMetricOp_comm S α r s duCur duNext, real_inner_comm]; ring
    linarith
  have hS_cs : -(3 / 8) * ladmmSigma α r s * ‖S duNext‖ ^ 2 -
      (1 / 8) * ladmmSigma α r s * ‖S duCur‖ ^ 2 ≤
      -(1 / 4) * ladmmSigma α r s * ‖S duNext‖ ^ 2 +
        (1 / 4) * ladmmSigma α r s * ⟪S duNext, S duCur⟫_ℝ := by
    have hsq : 0 ≤ (1 / 8) * ladmmSigma α r s * ‖S duNext + S duCur‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (ladmmSigma_pos hα hr hs).le) (sq_nonneg _)
    rw [norm_add_sq_real (S duNext) (S duCur)] at hsq; linarith
  linarith

/-- Three-point metric-norm lower bound on $-\langle S(u^{k+1} - u^k),
\lambda^{k+1} - \lambda^k\rangle$ for all $k \ge 1$. -/
theorem ladmmIter_neg_inner_diff_ge_metric {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s * ‖S‖ ^ 2 ≤ (4 + 2 * α * r) / 3) (u0 : U) (y0 lam0 : Y)
    {k : ℕ} (hk : 1 ≤ k) :
    let prev := ladmmIter S y_d α θ r s u0 y0 lam0 (k - 1)
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1);
    -⟪S (next.1 - cur.1), next.2.2 - cur.2.2⟫_ℝ ≥
      ((1 / 2) * ladmmMetricSq S α r s (next.1 - cur.1) +
          (1 / 8) * ladmmSigma α r s * ‖S (next.1 - cur.1)‖ ^ 2) +
        α * ‖next.1 - cur.1‖ ^ 2 -
        ((1 / 2) * ladmmMetricSq S α r s (cur.1 - prev.1) +
          (1 / 8) * ladmmSigma α r s * ‖S (cur.1 - prev.1)‖ ^ 2) -
        (1 / 2) * ladmmSigma α r s * ‖S (next.1 - cur.1)‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using
    ladmmIter_neg_inner_diff_ge_metric_succ S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs u0 y0 lam0 m

/-- Quadratic Young-type bound on $-\langle S(u^{k+1} - u^k), \lambda^{k+1} - \lambda^k\rangle$
parameterized by $\delta \in (0, \frac{1}{2s})$. -/
theorem ladmmIter_neg_inner_diff_ge_quad (α : ℝ) (θ : U → EReal) (r : ℝ) {s : ℝ} (hs : 0 < s)
    (u0 : U) (y0 lam0 : Y) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / (2 * s))) (k : ℕ) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1);
    -⟪S (next.1 - cur.1), next.2.2 - cur.2.2⟫_ℝ ≥
      -(1 / 4) * s * (1 + 2 * s * δ) * ‖S (next.1 - cur.1)‖ ^ 2 -
        (1 / s) * (1 - s * δ) * ‖next.2.2 - cur.2.2‖ ^ 2 := by
  intro cur next; obtain ⟨hδ_pos, hδ_lt⟩ := hδ
  have hsδ_lt : 2 * s * δ < 1 := by
    have h1 := mul_lt_mul_of_pos_left hδ_lt (by positivity : 0 < 2 * s)
    field_simp [hs.ne'] at h1; linarith
  have h1msδ : 0 < 1 - s * δ := by linarith [mul_pos hs hδ_pos]
  set x : Y := S (next.1 - cur.1); set y : Y := next.2.2 - cur.2.2
  have hsq : 0 ≤ ‖s • x - (2 * (1 - s * δ)) • y‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real (s • x) ((2 * (1 - s * δ)) • y), norm_smul, norm_smul,
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (1 - s * δ)),
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right] at hsq
  have h0 := div_nonneg hsq (by positivity : 0 ≤ 4 * s * (1 - s * δ))
  rw [show (s ^ 2 * ‖x‖ ^ 2 - 2 * (s * (2 * (1 - s * δ) * ⟪x, y⟫_ℝ)) +
        (2 * (1 - s * δ)) ^ 2 * ‖y‖ ^ 2) / (4 * s * (1 - s * δ)) =
      -⟪x, y⟫_ℝ + (s / (4 * (1 - s * δ))) * ‖x‖ ^ 2 + (1 / s) * (1 - s * δ) * ‖y‖ ^ 2 by
    field_simp [hs.ne', h1msδ.ne']; ring] at h0
  have hinv_le : 1 / (1 - s * δ) ≤ 1 + 2 * s * δ := by
    rw [div_le_iff₀ h1msδ]
    nlinarith [mul_pos (mul_pos hs hδ_pos) (show 0 < 1 - 2 * s * δ by linarith)]
  have hcoef_le : (s / (4 * (1 - s * δ))) * ‖x‖ ^ 2 ≤
      (1 / 4) * s * (1 + 2 * s * δ) * ‖x‖ ^ 2 := by
    rw [show s / (4 * (1 - s * δ)) = (1 / 4) * s * (1 / (1 - s * δ)) by field_simp [h1msδ.ne']]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (sq_nonneg ‖x‖)
  linarith only [h0, hcoef_le]

/-- Sequence Lyapunov energy $E_k$ along `ladmmIter`, defined on $k + 1$ via `(ad k, ad (k + 1))`
and initialized at $k = 0$ without unguarded index subtraction. -/
noncomputable def ladmmEnergy (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (y0 lam0 : Y)
    (uStar : U) (lamStar : Y) : ℕ → ℝ
  | 0 => (1 / r + α) * ‖u0 - uStar‖ ^ 2 + (1 / s) * ‖lam0 - lamStar‖ ^ 2
  | k + 1 => let ad := ladmmIter S y_d α θ r s u0 y0 lam0
    ladmmStepEnergy S α r s uStar lamStar (ad k).1 (ad (k + 1)).1 (ad (k + 1)).2.2
theorem ladmmEnergy_def (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (y0 lam0 : Y)
    (uStar : U) (lamStar : Y) (k : ℕ) :
    ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar k = match k with
      | 0 => (1 / r + α) * ‖u0 - uStar‖ ^ 2 + (1 / s) * ‖lam0 - lamStar‖ ^ 2
      | n + 1 => let ad := ladmmIter S y_d α θ r s u0 y0 lam0
        ladmmStepEnergy S α r s uStar lamStar (ad n).1 (ad (n + 1)).1 (ad (n + 1)).2.2 := by
  cases k <;> rfl
@[simp, grind =] theorem ladmmEnergy_zero (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (y0 lam0 : Y)
    (uStar : U) (lamStar : Y) : ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar 0 =
      (1 / r + α) * ‖u0 - uStar‖ ^ 2 + (1 / s) * ‖lam0 - lamStar‖ ^ 2 := by rfl
@[simp, grind =] theorem ladmmEnergy_succ (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (y0 lam0 : Y)
    (uStar : U) (lamStar : Y) (k : ℕ) :
    ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar (k + 1) = ladmmStepEnergy S α r s uStar
      lamStar (ladmmIter S y_d α θ r s u0 y0 lam0 k).1
      (ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)).1
      (ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)).2.2 := by rfl

/-- Guarded evaluation of `ladmmEnergy` for $k \ge 1$ in terms of iterates $k - 1$ and $k$. -/
theorem ladmmEnergy_of_one_le (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (y0 lam0 : Y)
    (uStar : U) (lamStar : Y) {k : ℕ} (hk : 1 ≤ k) :
    ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar k = ladmmStepEnergy S α r s uStar lamStar
      (ladmmIter S y_d α θ r s u0 y0 lam0 (k - 1)).1 (ladmmIter S y_d α θ r s u0 y0 lam0 k).1
      (ladmmIter S y_d α θ r s u0 y0 lam0 k).2.2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp

/-- Per-step Lyapunov dissipation
$V_{k+1} = \delta (\|u^{k+1} - u^k\|^2 + \|\lambda^{k+1} - \lambda^k\|^2)$. -/
noncomputable def ladmmDissipation (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (y0 lam0 : Y)
    (δ : ℝ) (k : ℕ) : ℝ :=
  let ad := ladmmIter S y_d α θ r s u0 y0 lam0
  δ * (‖(ad (k + 1)).1 - (ad k).1‖ ^ 2 + ‖(ad (k + 1)).2.2 - (ad k).2.2‖ ^ 2)
theorem ladmmDissipation_def (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (y0 lam0 : Y)
    (δ : ℝ) (k : ℕ) : ladmmDissipation S y_d α θ r s u0 y0 lam0 δ k =
      δ * (‖(ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)).1 -
          (ladmmIter S y_d α θ r s u0 y0 lam0 k).1‖ ^ 2 +
        ‖(ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)).2.2 -
          (ladmmIter S y_d α θ r s u0 y0 lam0 k).2.2‖ ^ 2) := by rfl
@[simp, grind =] theorem ladmmDissipation_apply (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U)
    (y0 lam0 : Y) (δ : ℝ) (k : ℕ) : ladmmDissipation S y_d α θ r s u0 y0 lam0 δ k =
      δ * (‖(ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)).1 -
          (ladmmIter S y_d α θ r s u0 y0 lam0 k).1‖ ^ 2 +
        ‖(ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)).2.2 -
          (ladmmIter S y_d α θ r s u0 y0 lam0 k).2.2‖ ^ 2) := by rfl

/-- Summed three-estimate energy inequality prior to choosing $\delta$. -/
theorem ladmmEnergy_diff_add_residual_nonpos {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 ≤ (4 + 2 * α * r) / 3)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / (2 * s))) {k : ℕ} (hk : 1 ≤ k) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    (ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar (k + 1) -
        ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar k) +
      (1 / r + 3 * α / 2) * ‖next.1 - cur.1‖ ^ 2 -
      (1 / 4) * (2 * ladmmSigma α r s + s * (1 + 2 * s * δ)) * ‖S (next.1 - cur.1)‖ ^ 2 +
      δ * ‖next.2.2 - cur.2.2‖ ^ 2 ≤ 0 := by
  intro cur next
  have h1 := ladmmIter_two_inner_diff_ge S y_d hα hθ_prop hθ_conv hθ_lsc hr hs u0 y0 lam0 hsad k
  have h2 :=
    ladmmIter_neg_inner_diff_ge_metric S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs u0 y0 lam0 hk
  have h3 := ladmmIter_neg_inner_diff_ge_quad S y_d α θ r hs u0 y0 lam0 hδ k
  dsimp only at h1 h2 h3
  rw [ladmmEnergy_succ, ladmmEnergy_of_one_le S y_d α θ r s u0 y0 lam0 uStar lamStar hk,
    ladmmStepEnergy_def, ladmmStepEnergy_def]
  have hdlam : (1 / s - (1 / s) * (1 - s * δ)) * ‖next.2.2 - cur.2.2‖ ^ 2 =
      δ * ‖next.2.2 - cur.2.2‖ ^ 2 := by congr 1; field_simp [hs.ne']; ring
  linarith

/-- Strict Lyapunov energy decay $E_{k+1} \le E_k - V_{k+1}$ for all $k \ge 1$ with explicit rate
`ladmmLyapunovDelta S α r s`. -/
theorem ladmmEnergy_succ_le {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) {k : ℕ} (hk : 1 ≤ k) :
    ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar (k + 1) ≤
      ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar k -
        ladmmDissipation S y_d α θ r s u0 y0 lam0 (ladmmLyapunovDelta S α r s) k := by
  set δ := ladmmLyapunovDelta S α r s
  have hleft0 := ladmmEnergy_diff_add_residual_nonpos S y_d hα.le hθ_prop hθ_conv hθ_lsc hr hs
    hrs.le u0 y0 lam0 hsad (ladmmLyapunovDelta_mem_Ioo S hα hr hs hrs) hk
  dsimp only at hleft0
  set du := (ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)).1 -
    (ladmmIter S y_d α θ r s u0 y0 lam0 k).1
  set dlam := (ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)).2.2 -
    (ladmmIter S y_d α θ r s u0 y0 lam0 k).2.2
  have hDefDx : 0 ≤ (1 / r) * ‖du‖ ^ 2 - (3 * s / (4 + 2 * α * r)) * ‖S du‖ ^ 2 := by
    rw [← ladmmMetricSq_eq]; exact ladmmMetricSq_nonneg S hα.le hr hs.le hrs.le du
  have hCoinc := ladmmMetricSq_coincidence S hα.le hr s du
  have hDom := ladmmMetricSq_domination_of_lyapunovDelta S hα hr hs hrs du
  rw [ladmmDissipation_def]; change _ ≤ _ - δ * (‖du‖ ^ 2 + ‖dlam‖ ^ 2); linarith

/-- Existential formulation of the Lyapunov decay estimate: there exists
$\delta \in (0, \frac{1}{2s})$ such that $E_{k+1} \le E_k - V_{k+1}$ for all $k \ge 1$. -/
theorem exists_delta_ladmmEnergy_succ_le {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) :
    ∃ δ ∈ Set.Ioo 0 (1 / (2 * s)), ∀ k : ℕ, 1 ≤ k →
      ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar (k + 1) ≤
        ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar k -
          ladmmDissipation S y_d α θ r s u0 y0 lam0 δ k :=
  ⟨ladmmLyapunovDelta S α r s, ladmmLyapunovDelta_mem_Ioo S hα hr hs hrs,
    fun _ hk ↦ ladmmEnergy_succ_le S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs u0 y0 lam0 hsad hk⟩

end LyapunovEstimates

end Papers.arxiv_2307_00296
