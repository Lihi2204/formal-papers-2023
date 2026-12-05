module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuji Nakatsukasa, Lloyd
   N. Trefethen, "AAA Rational Approximation on a Continuum", arXiv:2305.03677,
   https://arxiv.org/abs/2305.03677, DOI: https://doi.org/10.1137/23m1570508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Evaluation

/-!
# AAA-Lawson Minimax IRLS Iteration

This module formalizes the stacked `(n + m) × 2m` weighted AAA-Lawson least-squares problem,
unit-sphere minimizer extraction, guarded multiplicative IRLS weight updates, and multi-step
iteration from Driscoll, Nakatsukasa, and Trefethen (`arXiv:2305.03677`, Section 2 and `aaax.m`).

## Main declarations

* `Papers.arxiv_2305_03677.lawsonBasisMatrix`,
  `Papers.arxiv_2305_03677.lawsonWeightedMatrix`,
  `Papers.arxiv_2305_03677.lawsonMatrix`,
  `Papers.arxiv_2305_03677.norm_toLp_lawsonMatrix_mulVec_sq`,
  `Papers.arxiv_2305_03677.norm_toLp_lawsonMatrix_mulVec_sq_quot`.
* `Papers.arxiv_2305_03677.lawsonRawUpdate`,
  `Papers.arxiv_2305_03677.lawsonInfNorm`,
  `Papers.arxiv_2305_03677.lawsonWeightUpdate`,
  `Papers.arxiv_2305_03677.lawsonInfNorm_rawUpdate_pos`,
  `Papers.arxiv_2305_03677.lawsonWeightUpdate_nonneg`,
  `Papers.arxiv_2305_03677.lawsonWeightUpdate_le_one`,
  `Papers.arxiv_2305_03677.exists_lawsonWeightUpdate_eq_one`,
  `Papers.arxiv_2305_03677.lawsonWeightUpdate_smul_weights`,
  `Papers.arxiv_2305_03677.lawsonWeightUpdate_smul_values`.
* `Papers.arxiv_2305_03677.minLawsonResidual`,
  `Papers.arxiv_2305_03677.exists_unit_lawsonStepMinimizer`,
  `Papers.arxiv_2305_03677.lawsonStepMinimizer`,
  `Papers.arxiv_2305_03677.lawsonNumWeights`,
  `Papers.arxiv_2305_03677.lawsonDenomWeights`,
  `Papers.arxiv_2305_03677.lawsonStepEval`,
  `Papers.arxiv_2305_03677.lawsonStepEval_eq_div_barycentricDen`,
  `Papers.arxiv_2305_03677.lawsonStepEval_node`,
  `Papers.arxiv_2305_03677.minLawsonResidual_sq_eq`,
  `Papers.arxiv_2305_03677.minLawsonResidual_sq_eq_quot`,
  `Papers.arxiv_2305_03677.lawsonNextWeights`,
  `Papers.arxiv_2305_03677.lawsonIterWeights`,
  `Papers.arxiv_2305_03677.lawsonIterWeights_mem_Icc`,
  `Papers.arxiv_2305_03677.lawsonIter_step_spec`,
  `Papers.arxiv_2305_03677.lawsonIter_step_spec_quot`,
  `Papers.arxiv_2305_03677.lawsonStepEval_zero_weight_witness`,
  `Papers.arxiv_2305_03677.lawsonIter_step_witness`.

## Source correspondence

* `p.tex` (Section 2 lines 439--450) and
  `aaax.m` (lines 58--75): stacked AAA-Lawson weighted
  least-squares matrix, unit-sphere minimization, weight extraction `(a, -fmax * w)`, and
  multiplicative IRLS reweighting.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix PaperLib
open scoped Matrix Topology

namespace Papers.arxiv_2305_03677

section Lawson

/-- Stacked numerator-basis matrix `A = [C; I]` of size `(κ ⊕ ι) × ι`. -/
noncomputable def lawsonBasisMatrix {κ ι : Type*} [DecidableEq ι] (x : κ → ℝ) (s : ι → ℝ) :
    Matrix (κ ⊕ ι) ι ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl i => Matrix.cauchy x (-s) i j
    | Sum.inr k => if k = j then 1 else 0
/-- Definitional expansion of `Papers.arxiv_2305_03677.lawsonBasisMatrix`. -/
theorem lawsonBasisMatrix_def {κ ι : Type*} [DecidableEq ι] (x : κ → ℝ) (s : ι → ℝ) :
    lawsonBasisMatrix x s = Matrix.of fun r j ↦ match r with
      | Sum.inl i => Matrix.cauchy x (-s) i j
      | Sum.inr k => if k = j then 1 else 0 := rfl

/-- Stacked function-weighted matrix `B = [diag(F) * C; diag(fS)]`. -/
noncomputable def lawsonWeightedMatrix {κ ι : Type*} [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) : Matrix (κ ⊕ ι) ι ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl i => F i * Matrix.cauchy x (-s) i j
    | Sum.inr k => if k = j then fS k else 0
/-- Definitional expansion of `Papers.arxiv_2305_03677.lawsonWeightedMatrix`. -/
theorem lawsonWeightedMatrix_def {κ ι : Type*} [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) :
    lawsonWeightedMatrix x s F fS = Matrix.of fun r j ↦ match r with
      | Sum.inl i => F i * Matrix.cauchy x (-s) i j
      | Sum.inr k => if k = j then fS k else 0 := rfl

/-- Weighted `(κ ⊕ ι) × (ι ⊕ ι)` AAA-Lawson matrix `sqrt(wt) .* [A, B / fmax]`. -/
noncomputable def lawsonMatrix {κ ι : Type*} [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) : Matrix (κ ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.of fun r c ↦ Real.sqrt (wt r) * match c with
    | Sum.inl j => lawsonBasisMatrix x s r j
    | Sum.inr j => lawsonWeightedMatrix x s F fS r j / fmax
/-- Definitional expansion of `Papers.arxiv_2305_03677.lawsonMatrix`. -/
theorem lawsonMatrix_def {κ ι : Type*} [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) (wt : κ ⊕ ι → ℝ) (fmax : ℝ) :
    lawsonMatrix x s F fS wt fmax = Matrix.of fun r c ↦ Real.sqrt (wt r) * match c with
      | Sum.inl j => lawsonBasisMatrix x s r j
      | Sum.inr j => lawsonWeightedMatrix x s F fS r j / fmax := rfl

@[simp, grind =]
theorem lawsonBasisMatrix_inl {κ ι : Type*} [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (i : κ) (j : ι) :
    lawsonBasisMatrix x s (Sum.inl i) j = (x i - s j)⁻¹ := by
  simp only [lawsonBasisMatrix_def, Matrix.of_apply, Matrix.cauchy_apply, Pi.neg_apply,
    ← sub_eq_add_neg]

@[simp, grind =]
theorem lawsonBasisMatrix_inr {κ ι : Type*} [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (k j : ι) :
    lawsonBasisMatrix x s (Sum.inr k) j = if k = j then 1 else 0 := rfl

@[simp, grind =]
theorem lawsonWeightedMatrix_inl {κ ι : Type*} [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) (i : κ) (j : ι) :
    lawsonWeightedMatrix x s F fS (Sum.inl i) j = F i * (x i - s j)⁻¹ := by
  simp only [lawsonWeightedMatrix_def, Matrix.of_apply, Matrix.cauchy_apply, Pi.neg_apply,
    ← sub_eq_add_neg]

@[simp, grind =]
theorem lawsonWeightedMatrix_inr {κ ι : Type*} [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) (k j : ι) :
    lawsonWeightedMatrix x s F fS (Sum.inr k) j = if k = j then fS k else 0 := rfl

/-- Applying `lawsonBasisMatrix x s` evaluates `barycentricDen Finset.univ s v (x i)` on sample
rows. -/
@[simp, grind =]
theorem lawsonBasisMatrix_mulVec_inl {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : κ → ℝ) (s v : ι → ℝ) (i : κ) :
    (lawsonBasisMatrix x s *ᵥ v) (Sum.inl i) =
      NumericalAnalysis.barycentricDen Finset.univ s v (x i) := by
  rw [mulVec, dotProduct, NumericalAnalysis.barycentricDen_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [lawsonBasisMatrix_inl, inv_mul_eq_div]

@[simp, grind =]
theorem lawsonBasisMatrix_mulVec_inr {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : κ → ℝ) (s v : ι → ℝ) (k : ι) :
    (lawsonBasisMatrix x s *ᵥ v) (Sum.inr k) = v k := by
  rw [mulVec, dotProduct]; simp [lawsonBasisMatrix_inr]

/-- Sample-row action of `lawsonMatrix` on `Sum.elim a (fun j ↦ -fmax * w j)`. -/
theorem lawsonMatrix_mulVec_inl {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) (wt : κ ⊕ ι → ℝ) {fmax : ℝ}
    (hfmax : fmax ≠ 0) (a w : ι → ℝ) (i : κ) :
    (lawsonMatrix x s F fS wt fmax *ᵥ Sum.elim a (fun j ↦ -fmax * w j)) (Sum.inl i) =
      Real.sqrt (wt (Sum.inl i)) *
        (NumericalAnalysis.barycentricDen Finset.univ s a (x i) -
          F i * NumericalAnalysis.barycentricDen Finset.univ s w (x i)) := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type, NumericalAnalysis.barycentricDen_def,
    NumericalAnalysis.barycentricDen_def, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [lawsonMatrix_def, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, lawsonBasisMatrix_inl,
    lawsonWeightedMatrix_inl]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hfmax]; ring

/-- Support-row action of `lawsonMatrix` on `Sum.elim a (fun j ↦ -fmax * w j)`. -/
theorem lawsonMatrix_mulVec_inr {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) (wt : κ ⊕ ι → ℝ) {fmax : ℝ}
    (hfmax : fmax ≠ 0) (a w : ι → ℝ) (k : ι) :
    (lawsonMatrix x s F fS wt fmax *ᵥ Sum.elim a (fun j ↦ -fmax * w j)) (Sum.inr k) =
      Real.sqrt (wt (Sum.inr k)) * (a k - fS k * w k) := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [lawsonMatrix_def, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, lawsonBasisMatrix_inr,
    lawsonWeightedMatrix_inr, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, ite_div, zero_div,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp [hfmax]; ring

/-- **Exact squared weighted residual norm identity for AAA-Lawson (cleared form)**: unconditionally
for any weights `(a, w)`, the `lawsonMatrix` residual norm squared equals the weighted sum of
cleared sample errors and support errors. -/
theorem norm_toLp_lawsonMatrix_mulVec_sq {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) {wt : κ ⊕ ι → ℝ} (hwt : ∀ r, 0 ≤ wt r)
    {fmax : ℝ} (hfmax : fmax ≠ 0) (a w : ι → ℝ) :
    ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ Sum.elim a (fun j ↦ -fmax * w j))‖ ^ 2 =
      (∑ i : κ, wt (Sum.inl i) *
          (NumericalAnalysis.barycentricDen Finset.univ s a (x i) -
            F i * NumericalAnalysis.barycentricDen Finset.univ s w (x i)) ^ 2) +
        ∑ k : ι, wt (Sum.inr k) * (a k - fS k * w k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WithLp.ofLp_toLp, lawsonMatrix_mulVec_inl x s F fS wt hfmax a w i, Real.norm_eq_abs,
      sq_abs, mul_pow, Real.sq_sqrt (hwt (Sum.inl i))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [WithLp.ofLp_toLp, lawsonMatrix_mulVec_inr x s F fS wt hfmax a w k, Real.norm_eq_abs,
      sq_abs, mul_pow, Real.sq_sqrt (hwt (Sum.inr k))]

/-- Guarded quotient form of `norm_toLp_lawsonMatrix_mulVec_sq` when `s` is injective, sample
and support nodes are disjoint, and all weights and sample denominators are nonzero. -/
theorem norm_toLp_lawsonMatrix_mulVec_sq_quot {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {x : κ → ℝ} {s : ι → ℝ} (hs : Function.Injective s) (hxs : ∀ i j, x i ≠ s j)
    (F : κ → ℝ) (fS : ι → ℝ) {wt : κ ⊕ ι → ℝ} (hwt : ∀ r, 0 ≤ wt r)
    {fmax : ℝ} (hfmax : fmax ≠ 0) (a : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ j, w j ≠ 0) (hd : ∀ i, NumericalAnalysis.barycentricDen Finset.univ s w (x i) ≠ 0) :
    let r : ℝ → ℝ := NumericalAnalysis.barycentricPolyQuot Finset.univ s w (fun j ↦ a j / w j)
    ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ Sum.elim a (fun j ↦ -fmax * w j))‖ ^ 2 =
      (∑ i : κ, wt (Sum.inl i) *
          (NumericalAnalysis.barycentricDen Finset.univ s w (x i) * (r (x i) - F i)) ^ 2) +
        ∑ k : ι, wt (Sum.inr k) * (w k * (r (s k) - fS k)) ^ 2 := by
  dsimp only; rw [norm_toLp_lawsonMatrix_mulVec_sq x s F fS hwt hfmax a w]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2
    have hnum_eq :
        NumericalAnalysis.barycentricNum Finset.univ s w (fun j ↦ a j / w j) (x i) =
          NumericalAnalysis.barycentricDen Finset.univ s a (x i) := by
      rw [NumericalAnalysis.barycentricNum_def, NumericalAnalysis.barycentricDen_def]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_cancel₀ _ (hw j)]
    rw [NumericalAnalysis.barycentricPolyQuot_eq_barycentricQuot _ _
        (fun ⟨j, _, hj⟩ ↦ hxs i j hj.symm),
      NumericalAnalysis.barycentricQuot_def, hnum_eq]
    have hdi := hd i; field_simp [hdi]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2
    rw [NumericalAnalysis.barycentricPolyQuot_eval_node hs.injOn _ (Finset.mem_univ k) (hw k)]
    have hwk := hw k; field_simp [hwk]

/-- Unnormalized multiplicative Lawson weight update `wt k * |F k - R k|`. -/
def lawsonRawUpdate {τ : Type*} (wt F R : τ → ℝ) (k : τ) : ℝ := wt k * |F k - R k|
/-- Definitional expansion of `Papers.arxiv_2305_03677.lawsonRawUpdate`. -/
theorem lawsonRawUpdate_def {τ : Type*} (wt F R : τ → ℝ) (k : τ) :
    lawsonRawUpdate wt F R k = wt k * |F k - R k| := rfl

/-- Discrete `∞`-norm `max_k |v k|` on a nonempty finite index type `τ`. -/
noncomputable def lawsonInfNorm {τ : Type*} [Fintype τ] [Nonempty τ] (v : τ → ℝ) : ℝ :=
  (Finset.univ.image fun k : τ ↦ |v k|).max' (Finset.univ_nonempty.image _)
/-- Definitional expansion of `Papers.arxiv_2305_03677.lawsonInfNorm`. -/
theorem lawsonInfNorm_def {τ : Type*} [Fintype τ] [Nonempty τ] (v : τ → ℝ) :
    lawsonInfNorm v =
      (Finset.univ.image fun k : τ ↦ |v k|).max' (Finset.univ_nonempty.image _) := rfl

/-- Normalized multiplicative Lawson weight update `(wt .* |F - R|) / ‖wt .* |F - R|‖_∞`. -/
noncomputable def lawsonWeightUpdate {τ : Type*} [Fintype τ] [Nonempty τ]
    (wt F R : τ → ℝ) (k : τ) : ℝ :=
  lawsonRawUpdate wt F R k / lawsonInfNorm (lawsonRawUpdate wt F R)
/-- Definitional expansion of `Papers.arxiv_2305_03677.lawsonWeightUpdate`. -/
theorem lawsonWeightUpdate_def {τ : Type*} [Fintype τ] [Nonempty τ]
    (wt F R : τ → ℝ) (k : τ) :
    lawsonWeightUpdate wt F R k =
      lawsonRawUpdate wt F R k / lawsonInfNorm (lawsonRawUpdate wt F R) := rfl

/-- `lawsonInfNorm v` upper-bounds `|v k|` for every `k`. -/
theorem abs_le_lawsonInfNorm {τ : Type*} [Fintype τ] [Nonempty τ] (v : τ → ℝ) (k : τ) :
    |v k| ≤ lawsonInfNorm v := by
  rw [lawsonInfNorm_def]
  exact Finset.le_max' _ (|v k|) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)

/-- `lawsonInfNorm v` is nonnegative. -/
theorem lawsonInfNorm_nonneg {τ : Type*} [Fintype τ] [Nonempty τ] (v : τ → ℝ) :
    0 ≤ lawsonInfNorm v := by
  obtain ⟨k⟩ := ‹Nonempty τ›; exact (abs_nonneg _).trans (abs_le_lawsonInfNorm v k)

/-- If some node `k` has strictly positive weight `wt k > 0` and nonzero residual `F k ≠ R k`,
then `lawsonInfNorm (lawsonRawUpdate wt F R) > 0`. -/
theorem lawsonInfNorm_rawUpdate_pos {τ : Type*} [Fintype τ] [Nonempty τ]
    {wt F R : τ → ℝ} (k : τ) (hk : 0 < wt k) (hne : F k ≠ R k) :
    0 < lawsonInfNorm (lawsonRawUpdate wt F R) := by
  have hpos : 0 < lawsonRawUpdate wt F R k :=
    mul_pos hk (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hle := abs_le_lawsonInfNorm (lawsonRawUpdate wt F R) k
  rw [abs_of_pos hpos] at hle
  exact lt_of_lt_of_le hpos hle

/-- Positive homogeneity of `lawsonInfNorm`: `lawsonInfNorm (c • v) = |c| * lawsonInfNorm v`. -/
theorem lawsonInfNorm_smul {τ : Type*} [Fintype τ] [Nonempty τ] (c : ℝ) (v : τ → ℝ) :
    lawsonInfNorm (c • v) = |c| * lawsonInfNorm v := by
  refine le_antisymm ?_ ?_
  · rw [lawsonInfNorm_def]
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_lawsonInfNorm v k) (abs_nonneg c)
  · have hmem := Finset.max'_mem (Finset.univ.image fun k : τ ↦ |v k|)
      (Finset.univ_nonempty.image _)
    rcases Finset.mem_image.mp hmem with ⟨k, -, hk⟩
    rw [lawsonInfNorm_def, ← hk, ← abs_mul]; exact abs_le_lawsonInfNorm (c • v) k

/-- Nonnegativity of `lawsonWeightUpdate` whenever `wt` is nonnegative. -/
theorem lawsonWeightUpdate_nonneg {τ : Type*} [Fintype τ] [Nonempty τ]
    {wt : τ → ℝ} (hwt : ∀ j, 0 ≤ wt j) (F R : τ → ℝ) (k : τ) :
    0 ≤ lawsonWeightUpdate wt F R k := by
  rw [lawsonWeightUpdate_def]
  exact div_nonneg (mul_nonneg (hwt k) (abs_nonneg _)) (lawsonInfNorm_nonneg _)

/-- Upper bound `lawsonWeightUpdate wt F R k ≤ 1` when `wt` is nonnegative and the denominator
`lawsonInfNorm (lawsonRawUpdate wt F R)` is strictly positive. -/
theorem lawsonWeightUpdate_le_one {τ : Type*} [Fintype τ] [Nonempty τ]
    {wt : τ → ℝ} (hwt : ∀ j, 0 ≤ wt j) (F R : τ → ℝ)
    (hinf : 0 < lawsonInfNorm (lawsonRawUpdate wt F R)) (k : τ) :
    lawsonWeightUpdate wt F R k ≤ 1 := by
  rw [lawsonWeightUpdate_def, div_le_one hinf]
  have hraw_nonneg : 0 ≤ lawsonRawUpdate wt F R k := mul_nonneg (hwt k) (abs_nonneg _)
  rw [← abs_of_nonneg hraw_nonneg]
  exact abs_le_lawsonInfNorm _ k

/-- Some node attains weight `1` after `lawsonWeightUpdate` when `wt` is nonnegative and
`0 < lawsonInfNorm (lawsonRawUpdate wt F R)`. -/
theorem exists_lawsonWeightUpdate_eq_one {τ : Type*} [Fintype τ] [Nonempty τ]
    {wt : τ → ℝ} (hwt : ∀ j, 0 ≤ wt j) (F R : τ → ℝ)
    (hinf : 0 < lawsonInfNorm (lawsonRawUpdate wt F R)) :
    ∃ k : τ, lawsonWeightUpdate wt F R k = 1 := by
  have hmem := Finset.max'_mem (Finset.univ.image fun k : τ ↦ |lawsonRawUpdate wt F R k|)
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hmem with ⟨k, -, hk⟩
  have hraw_nonneg : 0 ≤ lawsonRawUpdate wt F R k := mul_nonneg (hwt k) (abs_nonneg _)
  rw [← lawsonInfNorm_def, abs_of_nonneg hraw_nonneg] at hk
  refine ⟨k, ?_⟩
  rw [lawsonWeightUpdate_def, hk, div_self hinf.ne']

/-- Positive-weight scale invariance of `lawsonWeightUpdate`. -/
theorem lawsonWeightUpdate_smul_weights {τ : Type*} [Fintype τ] [Nonempty τ]
    {c : ℝ} (hc : 0 < c) (wt F R : τ → ℝ) :
    lawsonWeightUpdate (c • wt) F R = lawsonWeightUpdate wt F R := by
  ext k
  have hraw : lawsonRawUpdate (c • wt) F R = c • lawsonRawUpdate wt F R := by
    ext j; simp [lawsonRawUpdate_def, mul_assoc]
  rw [lawsonWeightUpdate_def, lawsonWeightUpdate_def, hraw, lawsonInfNorm_smul, abs_of_pos hc,
    Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc.ne']

/-- Nonzero-value scale invariance of `lawsonWeightUpdate`. -/
theorem lawsonWeightUpdate_smul_values {τ : Type*} [Fintype τ] [Nonempty τ]
    {c : ℝ} (hc : c ≠ 0) (wt F R : τ → ℝ) :
    lawsonWeightUpdate wt (c • F) (c • R) = lawsonWeightUpdate wt F R := by
  ext k
  have hraw : lawsonRawUpdate wt (c • F) (c • R) = |c| • lawsonRawUpdate wt F R := by
    ext j; simp only [lawsonRawUpdate_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]; ring
  rw [lawsonWeightUpdate_def, lawsonWeightUpdate_def, hraw, lawsonInfNorm_smul, abs_abs,
    Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

private lemma sphere_sum_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] :
    (Metric.sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1).Nonempty := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  let u : EuclideanSpace ℝ (ι ⊕ ι) :=
    WithLp.toLp 2 (fun c : ι ⊕ ι ↦ if c = Sum.inl j₀ then (1 : ℝ) else 0)
  refine ⟨u, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : (∑ c : ι ⊕ ι, ‖u.ofLp c‖ ^ 2) = 1 := by
    have hterm : ∀ c : ι ⊕ ι, ‖u.ofLp c‖ ^ 2 = if c = Sum.inl j₀ then (1 : ℝ) else 0 :=
      fun c ↦ by dsimp only [u]; split_ifs <;> simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, Real.sqrt_one]

/-- Minimum weighted linearized residual `min_{‖u‖₂ = 1} ‖lawsonMatrix *ᵥ u‖₂` on the unit
sphere of `EuclideanSpace ℝ (ι ⊕ ι)`. -/
noncomputable def minLawsonResidual {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) (wt : κ ⊕ ι → ℝ) (fmax : ℝ) : ℝ :=
  sInf ((fun u : EuclideanSpace ℝ (ι ⊕ ι) ↦
    ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ u.ofLp)‖) ''
    Metric.sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1)

/-- Definitional expansion of `Papers.arxiv_2305_03677.minLawsonResidual`. -/
theorem minLawsonResidual_def {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) (wt : κ ⊕ ι → ℝ) (fmax : ℝ) :
    minLawsonResidual x s F fS wt fmax =
      sInf ((fun u : EuclideanSpace ℝ (ι ⊕ ι) ↦
        ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ u.ofLp)‖) ''
        Metric.sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1) := rfl

/-- Compact unit-sphere attainment for the AAA-Lawson weighted least-squares step. -/
theorem exists_unit_lawsonStepMinimizer {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) :
    ∃ uStar : EuclideanSpace ℝ (ι ⊕ ι),
      ‖uStar‖ = 1 ∧
      ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ uStar.ofLp)‖ =
        minLawsonResidual x s F fS wt fmax ∧
      ∀ u : EuclideanSpace ℝ (ι ⊕ ι), ‖u‖ = 1 →
        ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ uStar.ofLp)‖ ≤
          ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ u.ofLp)‖ := by
  let L := lawsonMatrix x s F fS wt fmax
  let φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ := fun u ↦ ‖WithLp.toLp 2 (L *ᵥ u.ofLp)‖
  have hcont : Continuous φ :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin L))
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1).exists_isMinOn
      sphere_sum_nonempty hcont.continuousOn
  have huStar_norm : ‖uStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using huStar_mem
  have hle_all : ∀ u : EuclideanSpace ℝ (ι ⊕ ι), ‖u‖ = 1 → φ uStar ≤ φ u := fun u hu ↦
    huStar_min (by simpa [Metric.mem_sphere, dist_zero_right] using hu)
  have hbdd : BddBelow (φ '' Metric.sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1) :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _⟩
  have heq : φ uStar = minLawsonResidual x s F fS wt fmax := by
    rw [minLawsonResidual_def]
    exact le_antisymm
      (le_csInf (sphere_sum_nonempty.image φ) (by
        rintro _ ⟨u, hu, rfl⟩
        exact hle_all u (by simpa [Metric.mem_sphere, dist_zero_right] using hu)))
      (csInf_le hbdd ⟨uStar, huStar_mem, rfl⟩)
  exact ⟨uStar, huStar_norm, heq, hle_all⟩

/-- Canonical unit-sphere minimizer of the weighted AAA-Lawson linear least-squares step. -/
noncomputable def lawsonStepMinimizer {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) : EuclideanSpace ℝ (ι ⊕ ι) :=
  (exists_unit_lawsonStepMinimizer x s F fS wt fmax).choose

/-- `lawsonStepMinimizer` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_lawsonStepMinimizer {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) :
    ‖lawsonStepMinimizer x s F fS wt fmax‖ = 1 :=
  (exists_unit_lawsonStepMinimizer x s F fS wt fmax).choose_spec.1

/-- `lawsonStepMinimizer` attains `minLawsonResidual`. -/
@[simp, grind =]
theorem norm_lawsonMatrix_mulVec_lawsonStepMinimizer {κ ι : Type*} [Fintype κ] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) :
    ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ
        (lawsonStepMinimizer x s F fS wt fmax).ofLp)‖ =
      minLawsonResidual x s F fS wt fmax :=
  (exists_unit_lawsonStepMinimizer x s F fS wt fmax).choose_spec.2.1

/-- Numerator-side weights `a j = u (Sum.inl j)` extracted from a Lawson vector `u`. -/
def lawsonNumWeights {ι : Type*} (u : EuclideanSpace ℝ (ι ⊕ ι)) (j : ι) : ℝ :=
  u.ofLp (Sum.inl j)

/-- Denominator-side barycentric weights `w j = -u (Sum.inr j) / fmax` extracted from a Lawson
vector `u`. -/
noncomputable def lawsonDenomWeights {ι : Type*} (fmax : ℝ) (u : EuclideanSpace ℝ (ι ⊕ ι))
    (j : ι) : ℝ :=
  -(u.ofLp (Sum.inr j)) / fmax

/-- Recombining `a = lawsonNumWeights u` and `b = -fmax * lawsonDenomWeights fmax u` recovers
`u.ofLp` whenever `fmax ≠ 0`. -/
theorem sum_elim_lawsonWeights_eq {ι : Type*} {fmax : ℝ} (hfmax : fmax ≠ 0)
    (u : EuclideanSpace ℝ (ι ⊕ ι)) :
    Sum.elim (lawsonNumWeights u) (fun j ↦ -fmax * lawsonDenomWeights fmax u j) = u.ofLp := by
  ext c; cases c with
  | inl j => rfl
  | inr j => simp only [Sum.elim_inr, lawsonDenomWeights]; field_simp [hfmax]

/-- Barycentric rational approximant produced by one AAA-Lawson weighted least-squares step,
computed as `(barycentricDenPoly Finset.univ s a).eval z / (barycentricDenPoly Finset.univ s
w).eval z`. Preserving zero-weight terms rather than pre-dividing `a j / w j` matches
`(A * a) ./ (A * w)` off support nodes and `a k / w k` at support nodes; at exact poles where
the denominator vanishes, Lean's `x / 0 = 0` matches zero-denominator totalization. -/
noncomputable def lawsonStepEval {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) (z : ℝ) : ℝ :=
  let u := lawsonStepMinimizer x s F fS wt fmax
  let a := lawsonNumWeights u
  let w := lawsonDenomWeights fmax u
  (NumericalAnalysis.barycentricDenPoly Finset.univ s a).eval z /
    (NumericalAnalysis.barycentricDenPoly Finset.univ s w).eval z

/-- Definitional expansion of `Papers.arxiv_2305_03677.lawsonStepEval`. -/
theorem lawsonStepEval_def {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) (wt : κ ⊕ ι → ℝ) (fmax z : ℝ) :
    lawsonStepEval x s F fS wt fmax z =
      let u := lawsonStepMinimizer x s F fS wt fmax
      let a := lawsonNumWeights u
      let w := lawsonDenomWeights fmax u
      (NumericalAnalysis.barycentricDenPoly Finset.univ s a).eval z /
        (NumericalAnalysis.barycentricDenPoly Finset.univ s w).eval z := rfl

/-- Off support nodes `∀ j, z ≠ s j`, `lawsonStepEval` equals the partial-fraction ratio
`barycentricDen Finset.univ s a z / barycentricDen Finset.univ s w z` unconditionally. -/
theorem lawsonStepEval_eq_div_barycentricDen {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) (wt : κ ⊕ ι → ℝ)
    (fmax z : ℝ) (hxs : ∀ j, z ≠ s j) :
    let u := lawsonStepMinimizer x s F fS wt fmax
    let a := lawsonNumWeights u
    let w := lawsonDenomWeights fmax u
    lawsonStepEval x s F fS wt fmax z =
      NumericalAnalysis.barycentricDen Finset.univ s a z /
        NumericalAnalysis.barycentricDen Finset.univ s w z := by
  have hz : z ∉ s '' ↑(Finset.univ : Finset ι) := fun ⟨j, _, hj⟩ ↦ hxs j hj.symm
  have hprod : (NumericalAnalysis.barycentricNodeProd Finset.univ s).eval z ≠ 0 :=
    NumericalAnalysis.barycentricNodeProd_eval_ne_zero hz
  rw [lawsonStepEval_def]
  dsimp only
  rw [NumericalAnalysis.barycentricDenPoly_eval_eq_mul _ hz,
    NumericalAnalysis.barycentricDenPoly_eval_eq_mul _ hz, mul_div_mul_left _ _ hprod]

/-- At any support node `s k` when `s` is injective, `lawsonStepEval` equals `a k / w k`
unconditionally (including `a k / 0 = 0` when `w k = 0`). -/
theorem lawsonStepEval_node {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (x : κ → ℝ) {s : ι → ℝ} (hs : Function.Injective s) (F : κ → ℝ) (fS : ι → ℝ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) (k : ι) :
    let u := lawsonStepMinimizer x s F fS wt fmax
    lawsonStepEval x s F fS wt fmax (s k) =
      lawsonNumWeights u k / lawsonDenomWeights fmax u k := by
  have hprod : (∏ j ∈ Finset.univ.erase k, (s k - s j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hs h).symm
  dsimp only
  rw [lawsonStepEval_def]
  dsimp only
  rw [NumericalAnalysis.barycentricDenPoly_eval_node s _ (Finset.mem_univ k),
    NumericalAnalysis.barycentricDenPoly_eval_node s _ (Finset.mem_univ k),
    mul_div_mul_right _ _ hprod]

/-- When all denominator weights `w j` are nonzero, `lawsonStepEval` agrees everywhere with
`barycentricPolyQuot Finset.univ s w (fun j ↦ a j / w j)`. -/
theorem lawsonStepEval_eq_barycentricPolyQuot {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) (wt : κ ⊕ ι → ℝ)
    (fmax : ℝ)
    (hw : ∀ j, lawsonDenomWeights fmax (lawsonStepMinimizer x s F fS wt fmax) j ≠ 0)
    (z : ℝ) :
    let u := lawsonStepMinimizer x s F fS wt fmax
    let a := lawsonNumWeights u
    let w := lawsonDenomWeights fmax u
    lawsonStepEval x s F fS wt fmax z =
      NumericalAnalysis.barycentricPolyQuot Finset.univ s w (fun j ↦ a j / w j) z := by
  dsimp only
  have hnum :
      NumericalAnalysis.barycentricNumPoly Finset.univ s
          (lawsonDenomWeights fmax (lawsonStepMinimizer x s F fS wt fmax))
          (fun j ↦ lawsonNumWeights (lawsonStepMinimizer x s F fS wt fmax) j /
            lawsonDenomWeights fmax (lawsonStepMinimizer x s F fS wt fmax) j) =
        NumericalAnalysis.barycentricDenPoly Finset.univ s
          (lawsonNumWeights (lawsonStepMinimizer x s F fS wt fmax)) := by
    rw [NumericalAnalysis.barycentricNumPoly_eq_barycentricDenPoly_mul]
    congr 1; ext j; exact mul_div_cancel₀ _ (hw j)
  rw [lawsonStepEval_def, NumericalAnalysis.barycentricPolyQuot_def, hnum]

/-- When `s` is injective and all denominator weights `w j` are nonzero, `lawsonStepEval` agrees
everywhere with node-guarded `barycentricReval Finset.univ s w (fun j ↦ a j / w j)`. -/
theorem lawsonStepEval_eq_barycentricReval {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (x : κ → ℝ) {s : ι → ℝ} (hs : Function.Injective s) (F : κ → ℝ) (fS : ι → ℝ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ)
    (hw : ∀ j, lawsonDenomWeights fmax (lawsonStepMinimizer x s F fS wt fmax) j ≠ 0)
    (z : ℝ) :
    let u := lawsonStepMinimizer x s F fS wt fmax
    let a := lawsonNumWeights u
    let w := lawsonDenomWeights fmax u
    lawsonStepEval x s F fS wt fmax z =
      NumericalAnalysis.barycentricReval Finset.univ s w (fun j ↦ a j / w j) z := by
  dsimp only
  rw [lawsonStepEval_eq_barycentricPolyQuot x s F fS wt fmax hw z,
    NumericalAnalysis.barycentricPolyQuot_eq_barycentricReval hs.injOn (fun j _ ↦ hw j)]

/-- Minimum Lawson residual squared equals the unconditional weighted cleared linearized residual
objective at the extracted `(a, w)` weights. -/
theorem minLawsonResidual_sq_eq {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) {wt : κ ⊕ ι → ℝ} (hwt : ∀ r, 0 ≤ wt r)
    {fmax : ℝ} (hfmax : fmax ≠ 0) :
    let u := lawsonStepMinimizer x s F fS wt fmax
    let a := lawsonNumWeights u
    let w := lawsonDenomWeights fmax u
    minLawsonResidual x s F fS wt fmax ^ 2 =
      (∑ i : κ, wt (Sum.inl i) *
          (NumericalAnalysis.barycentricDen Finset.univ s a (x i) -
            F i * NumericalAnalysis.barycentricDen Finset.univ s w (x i)) ^ 2) +
        ∑ k : ι, wt (Sum.inr k) * (a k - fS k * w k) ^ 2 := by
  dsimp only
  let u := lawsonStepMinimizer x s F fS wt fmax
  rw [← norm_lawsonMatrix_mulVec_lawsonStepMinimizer x s F fS wt fmax,
    ← sum_elim_lawsonWeights_eq hfmax u]
  exact norm_toLp_lawsonMatrix_mulVec_sq x s F fS hwt hfmax (lawsonNumWeights u)
    (lawsonDenomWeights fmax u)

/-- Guarded quotient form of `minLawsonResidual_sq_eq` when `s` is injective, sample and support
nodes are disjoint, and all denominator weights and sample denominators are nonzero. -/
theorem minLawsonResidual_sq_eq_quot {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {x : κ → ℝ} {s : ι → ℝ} (hs : Function.Injective s)
    (hxs : ∀ i j, x i ≠ s j) (F : κ → ℝ) (fS : ι → ℝ) {wt : κ ⊕ ι → ℝ}
    (hwt : ∀ r, 0 ≤ wt r) {fmax : ℝ} (hfmax : fmax ≠ 0)
    (hw : ∀ j, lawsonDenomWeights fmax (lawsonStepMinimizer x s F fS wt fmax) j ≠ 0)
    (hd : ∀ i, NumericalAnalysis.barycentricDen Finset.univ s
      (lawsonDenomWeights fmax (lawsonStepMinimizer x s F fS wt fmax)) (x i) ≠ 0) :
    let u := lawsonStepMinimizer x s F fS wt fmax
    let w := lawsonDenomWeights fmax u
    let r := lawsonStepEval x s F fS wt fmax
    minLawsonResidual x s F fS wt fmax ^ 2 =
      (∑ i : κ, wt (Sum.inl i) *
          (NumericalAnalysis.barycentricDen Finset.univ s w (x i) * (r (x i) - F i)) ^ 2) +
        ∑ k : ι, wt (Sum.inr k) * (w k * (r (s k) - fS k)) ^ 2 := by
  dsimp only; rw [minLawsonResidual_sq_eq x s F fS hwt hfmax]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2
    rw [lawsonStepEval_eq_div_barycentricDen x s F fS wt fmax (x i) (hxs i)]
    have hdi := hd i; field_simp [hdi]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2
    rw [lawsonStepEval_node x hs F fS wt fmax k]
    have hwk := hw k; field_simp [hwk]

/-- Guarded multiplicative IRLS weight step: uses `lawsonWeightUpdate` when the infinity norm is
positive, and keeps `wt` unchanged when all weighted residuals are zero. -/
noncomputable def lawsonNextWeights {τ : Type*} [Fintype τ] [Nonempty τ] (wt F R : τ → ℝ) :
    τ → ℝ :=
  if lawsonInfNorm (lawsonRawUpdate wt F R) = 0 then wt else lawsonWeightUpdate wt F R

/-- When `0 < lawsonInfNorm (lawsonRawUpdate wt F R)`, `lawsonNextWeights` coincides with
`lawsonWeightUpdate`. -/
theorem lawsonNextWeights_eq_lawsonWeightUpdate {τ : Type*} [Fintype τ] [Nonempty τ]
    {wt F R : τ → ℝ} (hinf : 0 < lawsonInfNorm (lawsonRawUpdate wt F R)) :
    lawsonNextWeights wt F R = lawsonWeightUpdate wt F R :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hinf.ne'

/-- `lawsonNextWeights` stays in `[0, 1]` whenever `wt` stays in `[0, 1]`. -/
theorem lawsonNextWeights_mem_Icc {τ : Type*} [Fintype τ] [Nonempty τ] {wt : τ → ℝ}
    (hwt : ∀ j, wt j ∈ Set.Icc (0 : ℝ) 1) (F R : τ → ℝ) (k : τ) :
    lawsonNextWeights wt F R k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [lawsonNextWeights]; split_ifs with h0
  · exact hwt k
  · have hpos := lt_of_le_of_ne (lawsonInfNorm_nonneg _) (Ne.symm h0)
    exact ⟨lawsonWeightUpdate_nonneg (fun j ↦ (hwt j).1) F R k,
      lawsonWeightUpdate_le_one (fun j ↦ (hwt j).1) F R hpos k⟩

/-- Multi-step AAA-Lawson weight sequence starting at unit weights `wt₀ = 1`. Each update
evaluates `lawsonStepEval` at `Sum.elim x s`; at exact poles where the cleared denominator
vanishes, Lean's totalized `x / 0 = 0` matches zero-denominator totalization. -/
noncomputable def lawsonIterWeights {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) (fmax : ℝ) :
    ℕ → (κ ⊕ ι → ℝ)
  | 0 => fun _ ↦ 1
  | n + 1 =>
    let wt := lawsonIterWeights x s F fS fmax n
    lawsonNextWeights wt (Sum.elim F fS)
      (fun r ↦ lawsonStepEval x s F fS wt fmax (Sum.elim x s r))

/-- At every Lawson iteration `n`, all node weights lie in `[0, 1]`. -/
theorem lawsonIterWeights_mem_Icc {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) (fmax : ℝ)
    (n : ℕ) (r : κ ⊕ ι) :
    lawsonIterWeights x s F fS fmax n r ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing r with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ k ih => exact lawsonNextWeights_mem_Icc ih _ _ r

/-- End-to-end unconditional AAA-Lawson step theorem: at step `n`, the extracted `(a, w)`
weights minimize the `lawsonIterWeights n`-weighted cleared linearized residual over unit vectors,
and if any positive-weight node has nonzero `lawsonStepEval` residual, `lawsonIterWeights (n + 1)`
updates strictly via `lawsonWeightUpdate`. -/
theorem lawsonIter_step_spec {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (x : κ → ℝ) (s : ι → ℝ) (F : κ → ℝ) (fS : ι → ℝ) {fmax : ℝ} (hfmax : fmax ≠ 0) (n : ℕ) :
    let wt := lawsonIterWeights x s F fS fmax n
    let u := lawsonStepMinimizer x s F fS wt fmax
    let a := lawsonNumWeights u
    let w := lawsonDenomWeights fmax u
    let r := lawsonStepEval x s F fS wt fmax
    minLawsonResidual x s F fS wt fmax ^ 2 =
      (∑ i : κ, wt (Sum.inl i) *
          (NumericalAnalysis.barycentricDen Finset.univ s a (x i) -
            F i * NumericalAnalysis.barycentricDen Finset.univ s w (x i)) ^ 2) +
        ∑ k : ι, wt (Sum.inr k) * (a k - fS k * w k) ^ 2 ∧
      (∀ idx : κ ⊕ ι, 0 < wt idx → Sum.elim F fS idx ≠ r (Sum.elim x s idx) →
        lawsonIterWeights x s F fS fmax (n + 1) =
          lawsonWeightUpdate wt (Sum.elim F fS) (fun z ↦ r (Sum.elim x s z))) := by
  intro wt u a w r
  refine ⟨minLawsonResidual_sq_eq x s F fS
      (fun idx ↦ (lawsonIterWeights_mem_Icc x s F fS fmax n idx).1) hfmax,
    fun idx hpos hne ↦ ?_⟩
  exact lawsonNextWeights_eq_lawsonWeightUpdate (lawsonInfNorm_rawUpdate_pos idx hpos hne)

/-- Guarded quotient form of `lawsonIter_step_spec` under node injectivity, disjointness, and
nonvanishing weights/denominators. -/
theorem lawsonIter_step_spec_quot {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {x : κ → ℝ} {s : ι → ℝ} (hs : Function.Injective s)
    (hxs : ∀ i j, x i ≠ s j) (F : κ → ℝ) (fS : ι → ℝ) {fmax : ℝ} (hfmax : fmax ≠ 0) (n : ℕ)
    (hw : ∀ j, lawsonDenomWeights fmax
      (lawsonStepMinimizer x s F fS (lawsonIterWeights x s F fS fmax n) fmax) j ≠ 0)
    (hd : ∀ i, NumericalAnalysis.barycentricDen Finset.univ s (lawsonDenomWeights fmax
      (lawsonStepMinimizer x s F fS (lawsonIterWeights x s F fS fmax n) fmax)) (x i) ≠ 0) :
    let wt := lawsonIterWeights x s F fS fmax n
    let r := lawsonStepEval x s F fS wt fmax
    let w := lawsonDenomWeights fmax (lawsonStepMinimizer x s F fS wt fmax)
    minLawsonResidual x s F fS wt fmax ^ 2 =
      (∑ i : κ, wt (Sum.inl i) *
          (NumericalAnalysis.barycentricDen Finset.univ s w (x i) * (r (x i) - F i)) ^ 2) +
        ∑ k : ι, wt (Sum.inr k) * (w k * (r (s k) - fS k)) ^ 2 ∧
      (∀ idx : κ ⊕ ι, 0 < wt idx → Sum.elim F fS idx ≠ r (Sum.elim x s idx) →
        lawsonIterWeights x s F fS fmax (n + 1) =
          lawsonWeightUpdate wt (Sum.elim F fS) (fun z ↦ r (Sum.elim x s z))) := by
  intro wt r w
  refine ⟨minLawsonResidual_sq_eq_quot hs hxs F fS
      (fun idx ↦ (lawsonIterWeights_mem_Icc x s F fS fmax n idx).1) hfmax hw hd,
    (lawsonIter_step_spec x s F fS hfmax n).2⟩

private lemma lawsonWitness_algebra {a₀ a₁ w₀ w₁ : ℝ}
    (hunit : a₀ ^ 2 + a₁ ^ 2 + w₀ ^ 2 + w₁ ^ 2 = 1)
    (hres :
      (2 * a₀ - (2 / 3) * a₁ + (12 / 25) * (2 * w₀ - (2 / 3) * w₁)) ^ 2 +
        (a₀ - a₁) ^ 2 +
        ((2 / 3) * a₀ - 2 * a₁ - (12 / 25) * ((2 / 3) * w₀ - 2 * w₁)) ^ 2 +
        (a₀ + w₀) ^ 2 + (a₁ - w₁) ^ 2 ≤ 8 / 5625) :
    w₀ ≠ 0 ∧
      w₁ ≠ 0 ∧
      2 * w₀ - (2 / 3) * w₁ ≠ 0 ∧
      w₀ - w₁ ≠ 0 ∧
      (2 / 3) * w₀ - 2 * w₁ ≠ 0 ∧
      0 < (2 * a₀ - (2 / 3) * a₁ + (12 / 25) * (2 * w₀ - (2 / 3) * w₁)) ^ 2 +
        (a₀ - a₁) ^ 2 +
        ((2 / 3) * a₀ - 2 * a₁ - (12 / 25) * ((2 / 3) * w₀ - 2 * w₁)) ^ 2 +
        (a₀ + w₀) ^ 2 + (a₁ - w₁) ^ 2 := by
  set r₀ : ℝ := 2 * a₀ - (2 / 3) * a₁ + (12 / 25) * (2 * w₀ - (2 / 3) * w₁)
  set r₁ : ℝ := a₀ - a₁
  set r₂ : ℝ := (2 / 3) * a₀ - 2 * a₁ - (12 / 25) * ((2 / 3) * w₀ - 2 * w₁)
  set r₃ : ℝ := a₀ + w₀
  set r₄ : ℝ := a₁ - w₁
  have hw_sum_eq : w₀ + w₁ = r₃ - r₁ - r₄ := by dsimp only [r₁, r₃, r₄]; ring
  have hw_sum_sq : (w₀ + w₁) ^ 2 ≤ 24 / 5625 := by
    rw [hw_sum_eq]
    nlinarith only [hres, sq_nonneg r₀, sq_nonneg r₂, sq_nonneg (r₃ + r₁), sq_nonneg (r₃ + r₄),
      sq_nonneg (r₁ - r₄)]
  have hw0_sq : 1 / 9 ≤ w₀ ^ 2 := by
    have h1 : a₀ ^ 2 ≤ 2 * r₃ ^ 2 + 2 * w₀ ^ 2 := by
      have : a₀ = r₃ - w₀ := by dsimp only [r₃]; ring
      rw [this]; nlinarith only [sq_nonneg (r₃ + w₀)]
    have h2 : a₁ ^ 2 ≤ 3 * r₃ ^ 2 + 3 * r₁ ^ 2 + 3 * w₀ ^ 2 := by
      have : a₁ = r₃ - r₁ - w₀ := by dsimp only [r₁, r₃]; ring
      rw [this]; nlinarith only [sq_nonneg (r₃ + r₁), sq_nonneg (r₃ + w₀), sq_nonneg (r₁ - w₀)]
    have h3 : w₁ ^ 2 ≤ 2 * (w₀ + w₁) ^ 2 + 2 * w₀ ^ 2 := by
      nlinarith only [sq_nonneg ((w₀ + w₁) + w₀)]
    linarith only [hunit, h1, h2, h3, hw_sum_sq, hres, sq_nonneg r₀, sq_nonneg r₁, sq_nonneg r₂,
      sq_nonneg r₄]
  have hw0 : w₀ ≠ 0 := fun h ↦ by rw [h] at hw0_sq; norm_num at hw0_sq
  have hw1 : w₁ ≠ 0 := fun h ↦ by rw [h, add_zero] at hw_sum_sq; linarith only [hw0_sq, hw_sum_sq]
  have hd0 : 2 * w₀ - (2 / 3) * w₁ ≠ 0 := fun h ↦ by
    have hrel : w₁ = 3 * w₀ := by linarith only [h]
    rw [hrel] at hw_sum_sq; nlinarith only [hw0_sq, hw_sum_sq]
  have hd1 : w₀ - w₁ ≠ 0 := fun h ↦ by
    have hrel : w₁ = w₀ := by linarith only [h]
    rw [hrel] at hw_sum_sq; nlinarith only [hw0_sq, hw_sum_sq]
  have hd2 : (2 / 3) * w₀ - 2 * w₁ ≠ 0 := fun h ↦ by
    have hrel : w₁ = (1 / 3) * w₀ := by linarith only [h]
    rw [hrel] at hw_sum_sq; nlinarith only [hw0_sq, hw_sum_sq]
  have hpos : 0 < r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 := by
    by_contra! hle
    have hr0 : r₀ = 0 := sq_eq_zero_iff.mp
      (by nlinarith only [hle, sq_nonneg r₀, sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃,
        sq_nonneg r₄])
    have hr1 : r₁ = 0 := sq_eq_zero_iff.mp
      (by nlinarith only [hle, sq_nonneg r₀, sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃,
        sq_nonneg r₄])
    have hr3 : r₃ = 0 := sq_eq_zero_iff.mp
      (by nlinarith only [hle, sq_nonneg r₀, sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃,
        sq_nonneg r₄])
    have hr4 : r₄ = 0 := sq_eq_zero_iff.mp
      (by nlinarith only [hle, sq_nonneg r₀, sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃,
        sq_nonneg r₄])
    dsimp only [r₀, r₁, r₃, r₄] at hr0 hr1 hr3 hr4
    exact hw0 (by linarith only [hr0, hr1, hr3, hr4])
  exact ⟨hw0, hw1, hd0, hd1, hd2, hpos⟩

/-- Zero-weight contrast witness: for `s = ![0, 1]`, `w = ![0, 1]`, `a = ![1, 1]` at `z = 2`,
the un-totalized cleared polynomial ratio equals `3 / 2` and agrees with
`barycentricDen Finset.univ s a 2 / barycentricDen Finset.univ s w 2`, whereas pre-dividing
`a j / w j` drops the `w 0 = 0` term via `1 / 0 = 0` and returns `1 ≠ 3 / 2`. -/
theorem lawsonStepEval_zero_weight_witness :
    let s : Fin 2 → ℝ := ![0, 1]
    let w : Fin 2 → ℝ := ![0, 1]
    let a : Fin 2 → ℝ := ![1, 1]
    (NumericalAnalysis.barycentricDenPoly Finset.univ s a).eval 2 /
        (NumericalAnalysis.barycentricDenPoly Finset.univ s w).eval 2 = 3 / 2 ∧
      (NumericalAnalysis.barycentricDenPoly Finset.univ s a).eval 2 /
          (NumericalAnalysis.barycentricDenPoly Finset.univ s w).eval 2 =
        NumericalAnalysis.barycentricDen Finset.univ s a 2 /
          NumericalAnalysis.barycentricDen Finset.univ s w 2 ∧
      NumericalAnalysis.barycentricPolyQuot Finset.univ s w (fun j ↦ a j / w j) 2 = 1 ∧
      NumericalAnalysis.barycentricPolyQuot Finset.univ s w (fun j ↦ a j / w j) 2 ≠ 3 / 2 := by
  intro s w a
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hdenA : (NumericalAnalysis.barycentricDenPoly Finset.univ s a).eval 2 = 3 := by
    rw [NumericalAnalysis.barycentricDenPoly_def, Polynomial.eval_finsetSum, Fin.sum_univ_two,
      he0, he1]; norm_num [s, a]
  have hdenW : (NumericalAnalysis.barycentricDenPoly Finset.univ s w).eval 2 = 2 := by
    rw [NumericalAnalysis.barycentricDenPoly_def, Polynomial.eval_finsetSum, Fin.sum_univ_two,
      he0, he1]; norm_num [s, w]
  have hsumA : NumericalAnalysis.barycentricDen Finset.univ s a 2 = 3 / 2 := by
    rw [NumericalAnalysis.barycentricDen_def, Fin.sum_univ_two]; norm_num [s, a]
  have hsumW : NumericalAnalysis.barycentricDen Finset.univ s w 2 = 1 := by
    rw [NumericalAnalysis.barycentricDen_def, Fin.sum_univ_two]; norm_num [s, w]
  have hquot :
      NumericalAnalysis.barycentricPolyQuot Finset.univ s w (fun j ↦ a j / w j) 2 = 1 := by
    rw [NumericalAnalysis.barycentricPolyQuot_def, NumericalAnalysis.barycentricNumPoly_def,
      Polynomial.eval_finsetSum, Fin.sum_univ_two, he0, he1, hdenW]
    norm_num [s, w, a]
  rw [hdenA, hdenW, hsumA, hsumW, hquot]; norm_num

/-- Concrete two-node, three-sample AAA-Lawson step on `[-1, 1]` sampling
`f(t) = (71 / 75) * t + (4 / 75) * t ^ 3`: verifies both the unconditional cleared residual
identity (`lawsonIter_step_spec`) and the guarded quotient assertion (`lawsonIter_step_spec_quot`)
together with nonzero weights/denominators and strict `lawsonWeightUpdate` progress. -/
theorem lawsonIter_step_witness :
    let s : Fin 2 → ℝ := ![-1, 1]
    let x : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]
    let fS : Fin 2 → ℝ := ![-1, 1]
    let F : Fin 3 → ℝ := ![-12 / 25, 0, 12 / 25]
    let fmax : ℝ := 1
    let wt := lawsonIterWeights x s F fS fmax 0
    let u := lawsonStepMinimizer x s F fS wt fmax
    let a := lawsonNumWeights u
    let w := lawsonDenomWeights fmax u
    let r := lawsonStepEval x s F fS wt fmax
    Function.Injective s ∧
      (∀ i j, x i ≠ s j) ∧
      fmax ≠ 0 ∧
      (∀ j, w j ≠ 0) ∧
      (∀ i, NumericalAnalysis.barycentricDen Finset.univ s w (x i) ≠ 0) ∧
      (∃ idx : Fin 3 ⊕ Fin 2, 0 < wt idx ∧ Sum.elim F fS idx ≠ r (Sum.elim x s idx)) ∧
      minLawsonResidual x s F fS wt fmax ^ 2 =
        (∑ i : Fin 3, wt (Sum.inl i) *
            (NumericalAnalysis.barycentricDen Finset.univ s a (x i) -
              F i * NumericalAnalysis.barycentricDen Finset.univ s w (x i)) ^ 2) +
          ∑ k : Fin 2, wt (Sum.inr k) * (a k - fS k * w k) ^ 2 ∧
      minLawsonResidual x s F fS wt fmax ^ 2 =
        (∑ i : Fin 3, wt (Sum.inl i) *
            (NumericalAnalysis.barycentricDen Finset.univ s w (x i) * (r (x i) - F i)) ^ 2) +
          ∑ k : Fin 2, wt (Sum.inr k) * (w k * (r (s k) - fS k)) ^ 2 ∧
      lawsonIterWeights x s F fS fmax 1 =
        lawsonWeightUpdate wt (Sum.elim F fS) (fun z ↦ r (Sum.elim x s z)) := by
  intro s x fS F fmax wt u a w r
  have hs : Function.Injective s := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | norm_num [s] at h
  have hxs : ∀ i j, x i ≠ s j := by
    intro i j h; fin_cases i <;> fin_cases j <;> norm_num [x, s] at h
  have hfmax : fmax ≠ 0 := by norm_num [fmax]
  have hwt_one : ∀ idx : Fin 3 ⊕ Fin 2, wt idx = 1 := fun _ ↦ rfl
  have hdenom0 : ∀ v : Fin 2 → ℝ,
      NumericalAnalysis.barycentricDen Finset.univ s v (x 0) = 2 * v 0 - (2 / 3) * v 1 := by
    intro v; rw [NumericalAnalysis.barycentricDen_def, Fin.sum_univ_two]; norm_num [x, s]; ring
  have hdenom1 : ∀ v : Fin 2 → ℝ,
      NumericalAnalysis.barycentricDen Finset.univ s v (x 1) = v 0 - v 1 := by
    intro v; rw [NumericalAnalysis.barycentricDen_def, Fin.sum_univ_two]; norm_num [x, s]; ring
  have hdenom2 : ∀ v : Fin 2 → ℝ,
      NumericalAnalysis.barycentricDen Finset.univ s v (x 2) = (2 / 3) * v 0 - 2 * v 1 := by
    intro v; rw [NumericalAnalysis.barycentricDen_def, Fin.sum_univ_two]; norm_num [x, s]; ring
  let aCand : Fin 2 → ℝ := ![-1 / 2, -1 / 2]
  let wCand : Fin 2 → ℝ := ![1 / 2, -1 / 2]
  let uCand : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    WithLp.toLp 2 (Sum.elim aCand (fun j ↦ -fmax * wCand j))
  have huCand_norm : ‖uCand‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [uCand, aCand, wCand, fmax]
  have huCand_res :
      ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ uCand.ofLp)‖ ^ 2 = 8 / 5625 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [uCand, lawsonMatrix_mulVec_inl x s F fS wt hfmax aCand wCand,
      lawsonMatrix_mulVec_inr x s F fS wt hfmax aCand wCand, hwt_one, Real.sqrt_one, one_mul,
      hdenom0, hdenom1, hdenom2, Real.norm_eq_abs, sq_abs]
    norm_num [aCand, wCand, F, fS]
  have hu_le_cand : ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ u.ofLp)‖ ≤
      ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ uCand.ofLp)‖ :=
    (exists_unit_lawsonStepMinimizer x s F fS wt fmax).choose_spec.2.2 uCand huCand_norm
  have hu_res_le :
      ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ u.ofLp)‖ ^ 2 ≤ 8 / 5625 := by
    rw [← huCand_res]; exact pow_le_pow_left₀ (norm_nonneg _) hu_le_cand 2
  have hu_eq : u.ofLp = Sum.elim a (fun j ↦ -fmax * w j) :=
    (sum_elim_lawsonWeights_eq hfmax u).symm
  have hunit : a 0 ^ 2 + a 1 ^ 2 + w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have hn : ‖u‖ ^ 2 = 1 := by simp [u]
    rw [EuclideanSpace.norm_sq_eq, hu_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_two] at hn
    simp only [Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs, fmax] at hn
    linear_combination hn
  have hres_eq : ‖WithLp.toLp 2 (lawsonMatrix x s F fS wt fmax *ᵥ u.ofLp)‖ ^ 2 =
      (2 * a 0 - (2 / 3) * a 1 + (12 / 25) * (2 * w 0 - (2 / 3) * w 1)) ^ 2 +
        (a 0 - a 1) ^ 2 +
        ((2 / 3) * a 0 - 2 * a 1 - (12 / 25) * ((2 / 3) * w 0 - 2 * w 1)) ^ 2 +
        (a 0 + w 0) ^ 2 + (a 1 - w 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hu_eq, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_two]
    simp only [lawsonMatrix_mulVec_inl x s F fS wt hfmax a w,
      lawsonMatrix_mulVec_inr x s F fS wt hfmax a w, hwt_one, Real.sqrt_one, one_mul,
      hdenom0, hdenom1, hdenom2, Real.norm_eq_abs, sq_abs]
    simp only [F, fS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [F, fS]; ring
  rcases lawsonWitness_algebra hunit (hres_eq ▸ hu_res_le) with
    ⟨hw0, hw1, hd0, hd1, hd2, hres_pos⟩
  have hw : ∀ j, w j ≠ 0 := fun j ↦ by fin_cases j <;> [exact hw0; exact hw1]
  have hd : ∀ i, NumericalAnalysis.barycentricDen Finset.univ s w (x i) ≠ 0 := fun i ↦ by
    fin_cases i
    · change NumericalAnalysis.barycentricDen Finset.univ s w (x 0) ≠ 0; rwa [hdenom0]
    · change NumericalAnalysis.barycentricDen Finset.univ s w (x 1) ≠ 0; rwa [hdenom1]
    · change NumericalAnalysis.barycentricDen Finset.univ s w (x 2) ≠ 0; rwa [hdenom2]
  have hspec_uncond := lawsonIter_step_spec x s F fS hfmax 0
  have hspec := lawsonIter_step_spec_quot hs hxs F fS hfmax 0 hw hd
  have htrig : ∃ idx : Fin 3 ⊕ Fin 2, 0 < wt idx ∧ Sum.elim F fS idx ≠ r (Sum.elim x s idx) := by
    by_contra! hall
    have hzero_i : ∀ i : Fin 3, lawsonStepEval x s F fS wt fmax (x i) - F i = 0 := fun i ↦
      sub_eq_zero.mpr (hall (Sum.inl i) (by rw [hwt_one]; exact zero_lt_one)).symm
    have hzero_k : ∀ k : Fin 2, lawsonStepEval x s F fS wt fmax (s k) - fS k = 0 := fun k ↦
      sub_eq_zero.mpr (hall (Sum.inr k) (by rw [hwt_one]; exact zero_lt_one)).symm
    have hmin_zero : minLawsonResidual x s F fS wt fmax ^ 2 = 0 := by
      rw [hspec.1]
      change (∑ i : Fin 3, wt (Sum.inl i) *
          (NumericalAnalysis.barycentricDen Finset.univ s w (x i) *
            (lawsonStepEval x s F fS wt fmax (x i) - F i)) ^ 2) +
        ∑ k : Fin 2, wt (Sum.inr k) *
          (w k * (lawsonStepEval x s F fS wt fmax (s k) - fS k)) ^ 2 = 0
      simp [hzero_i, hzero_k]
    rw [← norm_lawsonMatrix_mulVec_lawsonStepMinimizer x s F fS wt fmax, hres_eq] at hmin_zero
    exact hres_pos.ne' hmin_zero
  rcases htrig with ⟨idx, hwt_pos, hne⟩
  exact ⟨hs, hxs, hfmax, hw, hd, ⟨idx, hwt_pos, hne⟩, hspec_uncond.1, hspec.1,
    hspec.2 idx hwt_pos hne⟩

end Lawson

end Papers.arxiv_2305_03677
