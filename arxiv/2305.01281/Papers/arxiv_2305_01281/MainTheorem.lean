module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius-Constantin Dinu, Markus Holzleitner,
   Maximilian Beck, Hoan Duc Nguyen, Andrea Huber, Hamid Eghbal-zadeh, Bernhard A. Moser, Sergei
   Pereverzyev, Sepp Hochreiter, Werner Zellinger, "Addressing Parameter Choice Issues in
   Unsupervised Domain Adaptation by Aggregation", arXiv:2305.01281 (v1),
   https://arxiv.org/abs/2305.01281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01281.OperatorConcentration
public import Papers.arxiv_2305_01281.FunctionSpaces
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Target Excess-Risk Generalization Bound for Importance-Weighted Aggregation

Formalizes the main target excess-risk generalization bound (Theorem 1), its Neumann-series
matrix perturbation and RKHS excess-risk ingredients, the explicit `O(l^3)` model-count
refinement in Appendix A, and a concrete vector-valued domain-shifted witness from
`arXiv:2305.01281v1`:

- `euclideanMatCLM`, `norm_euclideanMatCLM_le_sqrt_sum_sq`, `norm_euclideanMatCLM_le_of_abs_le`,
  `norm_toLp_le_of_abs_le`, `empGramMatrix_entry_abs_le`, `inv_perturbation_bound`,
  `popGram_inv_norm_le_of_empGram`: Euclidean matrix operator norm bounds and Neumann-series
  inverse perturbation (`\label{eq:diff_bound}`–`\label{eq:G_inv_bound}`).
- `gram_and_rhs_norm_bounds_explicit`, `iwaWeights_sub_idealWeights_eq`,
  `iwaWeights_sub_idealWeights_eq_dual`, `iwaWeights_sub_idealWeights_norm_le`,
  `excessRisk_iwaAggregation_le`: high-probability Gram/right-hand-side norm bounds and
  deterministic weight and excess-risk decompositions (`\label{eq:g_diff_bound}`,
  `\label{eq:G_diff_bound}`, `\label{eq:c_diff}`, `\label{eq:final_bound}`,
  `\label{eq:G_diff_bound_with_l}`).
- `thm_main_log_two_div`, `thm_main_log_two_div_invertible`, `thm_main`, `thm_main_fixed_delta`,
  `thm_main_explicit_l_log_two_div`, `thm_main_explicit_l`: Theorem 1 (`\label{thm:main}`,
  `\label{eq:main_gen_bound}`) and its `O(l^3)` refinement.
- `exists_nontrivial_thm_main_witness`: genuine two-dimensional vector-valued domain-shifted
  non-vacuity witness on `[0, 1]` jointly satisfying all hypotheses of `thm_main_log_two_div`
  and `thm_main`.

## Source correspondence
- Section 3 (`\label{sec:theory}`): Theorem 1 (`\label{thm:main}`, `\label{eq:main_gen_bound}`).
- Appendix A (`\label{sec:method}`): Eqs.
  `\label{eq:g_diff_bound}`–`\label{eq:G_diff_bound_with_l}`, proof of Theorem 1, and
  `O(l^3)` model-count dependence analysis.

## Formalization notes
In Theorem 1 (`\label{thm:main}`, `\label{eq:main_gen_bound}`), the literal factor `log(1 / δ)`
vanishes as `δ → 1⁻`, and empirical Gram invertibility requires `m` to exceed a threshold scaling
with `log(2 / δ)` (or `log(1 / δ)` for `δ ∈ (0, 1 / 2]`). We establish the sharp `log(2 / δ)`
bound for all `δ ∈ (0, 1)` (`thm_main_log_two_div`), the literal `log(1 / δ)` bound for all
`δ ∈ (0, 1 / 2]` (`thm_main`), and the fixed-`δ` asymptotic form (`thm_main_fixed_delta`).
See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2305_01281

open MeasureTheory ProbabilityTheory ContinuousLinearMap Matrix TopologicalSpace
open scoped BigOperators InnerProductSpace ENNReal

public section

/-! ### Section 1: Euclidean Matrix Operator Norm and Neumann Perturbation -/

section EuclideanMatrixPerturbation

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin l)` induced by an `l × l` real matrix. -/
noncomputable def euclideanMatCLM {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

theorem euclideanMatCLM_def {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    euclideanMatCLM M = (Matrix.toEuclideanLin M).toContinuousLinearMap := by
  rw [euclideanMatCLM]

@[simp, grind =]
theorem euclideanMatCLM_apply {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ)
    (v : EuclideanSpace ℝ (Fin l)) :
    euclideanMatCLM M v = WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) := by
  rw [euclideanMatCLM_def, LinearMap.coe_toContinuousLinearMap']
  rfl

/-- The identity matrix induces the identity continuous linear operator on `EuclideanSpace`. -/
theorem euclideanMatCLM_one {l : ℕ} :
    euclideanMatCLM (1 : Matrix (Fin l) (Fin l) ℝ) = 1 := by
  ext v i
  simp

/-- `euclideanMatCLM` preserves matrix subtraction. -/
theorem euclideanMatCLM_sub {l : ℕ} (A B : Matrix (Fin l) (Fin l) ℝ) :
    euclideanMatCLM (A - B) = euclideanMatCLM A - euclideanMatCLM B := by
  ext v i
  simp [Matrix.sub_mulVec]

/-- `euclideanMatCLM` preserves matrix negation. -/
theorem euclideanMatCLM_neg {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    euclideanMatCLM (-M) = -euclideanMatCLM M := by
  ext v i
  simp [Matrix.neg_mulVec]

/-- `euclideanMatCLM` sends matrix multiplication to operator composition. -/
theorem euclideanMatCLM_mul {l : ℕ} (A B : Matrix (Fin l) (Fin l) ℝ) :
    euclideanMatCLM (A * B) = (euclideanMatCLM A).comp (euclideanMatCLM B) := by
  ext v i
  simp [Matrix.mulVec_mulVec]

/-- Operator norm of `euclideanMatCLM M` is bounded by the Frobenius norm of `M`. -/
theorem norm_euclideanMatCLM_le_sqrt_sum_sq {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    ‖euclideanMatCLM M‖ ≤ Real.sqrt (∑ i : Fin l, ∑ j : Fin l, (M i j) ^ 2) := by
  let F : ℝ := ∑ i : Fin l, ∑ j : Fin l, (M i j) ^ 2
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg F) fun v ↦ ?_
  have hv_sq : ∑ j : Fin l, (WithLp.ofLp v j) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hmv_sq : ‖euclideanMatCLM M v‖ ^ 2 ≤ F * ‖v‖ ^ 2 := by
    rw [euclideanMatCLM_apply, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    dsimp only [F]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, ← hv_sq]
    change (∑ j : Fin l, M i j * WithLp.ofLp v j) ^ 2 ≤ _
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ WithLp.ofLp v j)
  have hrhs_sq : (Real.sqrt F * ‖v‖) ^ 2 = F * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hF_nn]
  nlinarith [hmv_sq, hrhs_sq, norm_nonneg (euclideanMatCLM M v),
    mul_nonneg (Real.sqrt_nonneg F) (norm_nonneg v)]

/-- Uniform entrywise bound `|M i j| ≤ c` implies `‖euclideanMatCLM M‖ ≤ l * c`. -/
theorem norm_euclideanMatCLM_le_of_abs_le {l : ℕ} {M : Matrix (Fin l) (Fin l) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hM : ∀ i j : Fin l, |M i j| ≤ c) :
    ‖euclideanMatCLM M‖ ≤ (l : ℝ) * c := by
  have hsum : ∑ i : Fin l, ∑ j : Fin l, (M i j) ^ 2 ≤ ((l : ℝ) * c) ^ 2 := by
    calc
      ∑ i : Fin l, ∑ j : Fin l, (M i j) ^ 2
          ≤ ∑ _i : Fin l, ∑ _j : Fin l, c ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
      _ = ((l : ℝ) * c) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  exact (norm_euclideanMatCLM_le_sqrt_sum_sq M).trans
    ((Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg l) hc)))

/-- Uniform coordinate bound `|v i| ≤ c` implies `‖WithLp.toLp 2 v‖ ≤ √l * c`. -/
theorem norm_toLp_le_of_abs_le {l : ℕ} {v : Fin l → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ i : Fin l, |v i| ≤ c) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt l * c := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin l, ‖v i‖ ^ 2 ≤ (Real.sqrt l * c) ^ 2 := by
    calc
      ∑ i : Fin l, ‖v i‖ ^ 2 ≤ ∑ _i : Fin l, c ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (l : ℝ) * c ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Real.sqrt l * c) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg l)]
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg l) hc))

/-- Entrywise RKHS bound `|empGramMatrix (fun i z ↦ f i z) x' k u| ≤ κ * ‖f k‖ * ‖f u‖`
for any nonempty target sample `x' : Fin m → X`. -/
theorem empGramMatrix_entry_abs_le {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {l m : ℕ} (f : Fin l → H) (x' : Fin m → X) (hm : 1 ≤ m) (k u : Fin l) :
    |empGramMatrix (fun i z ↦ f i z) x' k u| ≤ κ * ‖f k‖ * ‖f u‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [empGramMatrix_apply, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
  have hsum :
      |∑ j : Fin m, ⟪f k (x' j), f u (x' j)⟫_ℝ| ≤ (m : ℝ) * (κ * ‖f k‖ * ‖f u‖) := by
    calc
      |∑ j : Fin m, ⟪f k (x' j), f u (x' j)⟫_ℝ|
          ≤ ∑ j : Fin m, |⟪f k (x' j), f u (x' j)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, (κ * ‖f k‖ * ‖f u‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rcases hH.pointwiseOp_norm_chain (x' j) with ⟨h1, h2, h3, _, _⟩
        have hTx_le : ‖pointwiseOp H (x' j)‖ ≤ κ := h1.trans (h2.trans_le h3)
        rw [← inner_pointwiseOp_eq H (x' j) (f k) (f u)]
        calc
          |⟪pointwiseOp H (x' j) (f k), f u⟫_ℝ|
              ≤ ‖pointwiseOp H (x' j) (f k)‖ * ‖f u‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖pointwiseOp H (x' j)‖ * ‖f k‖) * ‖f u‖ :=
            mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
          _ ≤ (κ * ‖f k‖) * ‖f u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hTx_le (norm_nonneg _)) (norm_nonneg _)
          _ = κ * ‖f k‖ * ‖f u‖ := by ring
      _ = (m : ℝ) * (κ * ‖f k‖ * ‖f u‖) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hm_pos.ne' _)

/-- **Neumann-series matrix inverse perturbation bound**: if `A` is nonsingular and
`‖A⁻¹‖ * ‖A - B‖ < 1` in Euclidean operator norm, then `B` is nonsingular and
`‖B⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖A - B‖)`. -/
theorem inv_perturbation_bound {l : ℕ} {A B : Matrix (Fin l) (Fin l) ℝ}
    (hA : IsUnit A.det)
    (hdiff : ‖euclideanMatCLM A⁻¹‖ * ‖euclideanMatCLM (A - B)‖ < 1) :
    IsUnit B.det ∧
      ‖euclideanMatCLM B⁻¹‖ ≤
        ‖euclideanMatCLM A⁻¹‖ / (1 - ‖euclideanMatCLM A⁻¹‖ * ‖euclideanMatCLM (A - B)‖) := by
  let Δ := euclideanMatCLM (A⁻¹ * (A - B))
  have hΔ_norm : ‖Δ‖ ≤ ‖euclideanMatCLM A⁻¹‖ * ‖euclideanMatCLM (A - B)‖ := by
    dsimp only [Δ]
    rw [euclideanMatCLM_mul]
    exact opNorm_comp_le _ _
  have hΔ_lt : ‖Δ‖ < 1 := hΔ_norm.trans_lt hdiff
  let U := Units.oneSub Δ hΔ_lt
  have h_one_sub : (1 : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l)) - Δ =
      euclideanMatCLM (A⁻¹ * B) := by
    dsimp only [Δ]
    rw [← euclideanMatCLM_one, ← euclideanMatCLM_sub]
    congr 1
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul A hA, sub_sub_cancel]
  have hB : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hv_lp : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin l)) ≠ 0 := fun h0 ↦
      hv_ne (congrArg WithLp.ofLp h0)
    have hABv : U.val (WithLp.toLp 2 v) = 0 := by
      rw [Units.val_oneSub, h_one_sub, euclideanMatCLM_mul, ContinuousLinearMap.comp_apply,
        euclideanMatCLM_apply B (WithLp.toLp 2 v), WithLp.ofLp_toLp, hBv, WithLp.toLp_zero,
        map_zero]
    have h_inv := congrArg (fun T : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) ↦
      T (WithLp.toLp 2 v)) U.inv_val
    simp only [mul_apply_eq_comp, one_apply_eq_self, hABv, map_zero] at h_inv
    exact hv_lp h_inv.symm
  refine ⟨hB, ?_⟩
  have hdenom_pos : 0 < 1 - ‖euclideanMatCLM A⁻¹‖ * ‖euclideanMatCLM (A - B)‖ :=
    sub_pos.mpr hdiff
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (norm_nonneg _) hdenom_pos.le) fun u ↦ ?_
  let v := euclideanMatCLM B⁻¹ u
  have hv_eq : (1 - Δ) v = euclideanMatCLM A⁻¹ u := by
    rw [h_one_sub]
    dsimp only [v]
    rw [← ContinuousLinearMap.comp_apply, ← euclideanMatCLM_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B hB, Matrix.mul_one]
  have hv_sub : v - Δ v = (1 - Δ) v := by simp
  have h_lower :
      (1 - ‖euclideanMatCLM A⁻¹‖ * ‖euclideanMatCLM (A - B)‖) * ‖v‖ ≤
        ‖euclideanMatCLM A⁻¹‖ * ‖u‖ := by
    calc
      (1 - ‖euclideanMatCLM A⁻¹‖ * ‖euclideanMatCLM (A - B)‖) * ‖v‖
          ≤ (1 - ‖Δ‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left hΔ_norm 1) (norm_nonneg v)
      _ = ‖v‖ - ‖Δ‖ * ‖v‖ := by ring
      _ ≤ ‖v‖ - ‖Δ v‖ := sub_le_sub_left (le_opNorm Δ v) ‖v‖
      _ ≤ ‖v - Δ v‖ := norm_sub_norm_le v (Δ v)
      _ = ‖euclideanMatCLM A⁻¹ u‖ := by rw [hv_sub, hv_eq]
      _ ≤ ‖euclideanMatCLM A⁻¹‖ * ‖u‖ := le_opNorm _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
  linarith [h_lower]

/-- Population Gram matrix inverse norm bound from an invertible empirical Gram matrix `G̃`
when `‖G̃⁻¹‖ * ‖G - G̃‖ < 1`. -/
theorem popGram_inv_norm_le_of_empGram {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {l m : ℕ}
    (qX : Measure X) (f : Fin l → X → Y) (x' : Fin m → X)
    (hG_emp : IsUnit (empGramMatrix f x').det)
    (hdiff : ‖euclideanMatCLM (empGramMatrix f x')⁻¹‖ *
      ‖euclideanMatCLM (popGramMatrix qX f - empGramMatrix f x')‖ < 1) :
    IsUnit (popGramMatrix qX f).det ∧
      ‖euclideanMatCLM (popGramMatrix qX f)⁻¹‖ ≤
        ‖euclideanMatCLM (empGramMatrix f x')⁻¹‖ /
          (1 - ‖euclideanMatCLM (empGramMatrix f x')⁻¹‖ *
            ‖euclideanMatCLM (popGramMatrix qX f - empGramMatrix f x')‖) := by
  have hnorm_symm :
      ‖euclideanMatCLM (empGramMatrix f x' - popGramMatrix qX f)‖ =
        ‖euclideanMatCLM (popGramMatrix qX f - empGramMatrix f x')‖ := by
    rw [← neg_sub, euclideanMatCLM_neg, norm_neg]
  obtain ⟨hdet, hbound⟩ := inv_perturbation_bound hG_emp (by rwa [hnorm_symm])
  rw [hnorm_symm] at hbound
  exact ⟨hdet, hbound⟩

end EuclideanMatrixPerturbation

/-! ### Section 2: High-Probability Gram/RHS Norms and Deterministic Risk/Weight Bounds -/

section DeterministicAndHighProbBounds

/-- Explicit high-probability Euclidean operator-norm and vector-norm bounds for `G - G̃` and
`ḡ - g̃` under `sampleMeasure p q n m`, with explicit dependence on the model count `l`. -/
theorem gram_and_rhs_norm_bounds_explicit {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} (f : Fin l → H) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : ∀ k : Fin l, ‖f k‖ ≤ γ)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ (sampleMeasure p q n m).real {ω |
      ‖euclideanMatCLM (popGramMatrix q.fst (fun i z ↦ f i z) -
          empGramMatrix (fun i z ↦ f i z) ω.2)‖ ≤
        (l : ℝ) * (2 * Real.sqrt 6 * κ * γ ^ 2) * Real.sqrt (Real.log (2 / δ)) / Real.sqrt m ∧
      ‖WithLp.toLp 2 (popRhsVector p.fst β (fun i z ↦ f i z) (sourceRegressionFn p) -
          empRhsVector (fun i z ↦ f i z) β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2))‖ ≤
        Real.sqrt l * (((2 * Real.sqrt 6 * κ + (Real.sqrt 2 + Real.sqrt 6) * κ * (B + 1)) *
            ‖fReg‖ + 2 * Real.sqrt 6 * y₀ * B * Real.sqrt κ) * γ) *
          Real.sqrt (Real.log (2 / δ)) * (1 / Real.sqrt n + 1 / Real.sqrt m)} := by
  have hκ_pos : 0 < κ := ((isRKHSModelSpace_iff H κ).mp hH).1
  refine (inner_agg_lem_explicit hH hy₀ hbl hcs hB hbdr f hγ₀ hγ hfReg hn hm hδ₀ hδ₁).trans
    (measureReal_mono ?_)
  rintro ω ⟨hG_ω, hR_ω⟩
  refine ⟨?_, ?_⟩
  · have h_entry (k u : Fin l) :
        |(popGramMatrix q.fst (fun i z ↦ f i z) - empGramMatrix (fun i z ↦ f i z) ω.2) k u| ≤
          (2 * Real.sqrt 6 * κ * γ ^ 2) * Real.sqrt (Real.log (2 / δ)) / Real.sqrt m := by
      rw [Matrix.sub_apply, hH.popGramMatrix_eq_inner_sqrt q.fst f k u, real_inner_comm]
      exact hG_ω k u
    exact (norm_euclideanMatCLM_le_of_abs_le (by positivity) h_entry).trans_eq (by ring)
  · have h_coord (k : Fin l) :
        |(popRhsVector p.fst β (fun i z ↦ f i z) (sourceRegressionFn p) -
            empRhsVector (fun i z ↦ f i z) β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2)) k| ≤
          (((2 * Real.sqrt 6 * κ + (Real.sqrt 2 + Real.sqrt 6) * κ * (B + 1)) * ‖fReg‖ +
              2 * Real.sqrt 6 * y₀ * B * Real.sqrt κ) * γ) *
            Real.sqrt (Real.log (2 / δ)) * (1 / Real.sqrt n + 1 / Real.sqrt m) := by
      rw [Pi.sub_apply, hH.popRhsVector_eq_inner_sqrt hcs hbdr f hfReg k]
      exact hR_ω k
    exact (norm_toLp_le_of_abs_le (by positivity) h_coord).trans_eq (by ring)

/-- Algebraic decomposition `c̃ - c* = G⁻¹ (g̃ - ḡ) + G⁻¹ (G - G̃) c̃` when both `G` and `G̃`
are nonsingular. -/
theorem iwaWeights_sub_idealWeights_eq {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {l m n : ℕ} (qX pX : Measure X) (β : X → ℝ) (f : Fin l → X → Y) (f_p : X → Y)
    (x : Fin n → X) (y : Fin n → Y) (x' : Fin m → X)
    (hG : IsUnit (popGramMatrix qX f).det)
    (hG_emp : IsUnit (empGramMatrix f x').det) :
    iwaWeights f β x y x' - idealWeights qX pX β f f_p =
      (popGramMatrix qX f)⁻¹ *ᵥ (empRhsVector f β x y - popRhsVector pX β f f_p) +
        (popGramMatrix qX f)⁻¹ *ᵥ
          ((popGramMatrix qX f - empGramMatrix f x') *ᵥ iwaWeights f β x y x') := by
  let G := popGramMatrix qX f
  let G_emp := empGramMatrix f x'
  let g_bar := popRhsVector pX β f f_p
  let g_emp := empRhsVector f β x y
  have h1 : G_emp *ᵥ (G_emp⁻¹ *ᵥ g_emp) = g_emp := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G_emp hG_emp, Matrix.one_mulVec]
  have h2 : G⁻¹ *ᵥ (G *ᵥ (G_emp⁻¹ *ᵥ g_emp)) = G_emp⁻¹ *ᵥ g_emp := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec]
  rw [iwaWeights_def, idealWeights_def]
  change G_emp⁻¹ *ᵥ g_emp - G⁻¹ *ᵥ g_bar =
    G⁻¹ *ᵥ (g_emp - g_bar) + G⁻¹ *ᵥ ((G - G_emp) *ᵥ (G_emp⁻¹ *ᵥ g_emp))
  rw [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_sub, h1, h2]
  abel

/-- Dual algebraic decomposition `c̃ - c* = G̃⁻¹ (g̃ - ḡ) + G̃⁻¹ (G - G̃) c*` expressing the weight
error in terms of the deterministic population weights `c*`. -/
theorem iwaWeights_sub_idealWeights_eq_dual {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {l m n : ℕ} (qX pX : Measure X) (β : X → ℝ) (f : Fin l → X → Y) (f_p : X → Y)
    (x : Fin n → X) (y : Fin n → Y) (x' : Fin m → X)
    (hG : IsUnit (popGramMatrix qX f).det)
    (hG_emp : IsUnit (empGramMatrix f x').det) :
    iwaWeights f β x y x' - idealWeights qX pX β f f_p =
      (empGramMatrix f x')⁻¹ *ᵥ (empRhsVector f β x y - popRhsVector pX β f f_p) +
        (empGramMatrix f x')⁻¹ *ᵥ
          ((popGramMatrix qX f - empGramMatrix f x') *ᵥ idealWeights qX pX β f f_p) := by
  let G := popGramMatrix qX f
  let G_emp := empGramMatrix f x'
  let g_bar := popRhsVector pX β f f_p
  let g_emp := empRhsVector f β x y
  have h1 : G *ᵥ (G⁻¹ *ᵥ g_bar) = g_bar := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG, Matrix.one_mulVec]
  have h2 : G_emp⁻¹ *ᵥ (G_emp *ᵥ (G⁻¹ *ᵥ g_bar)) = G⁻¹ *ᵥ g_bar := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G_emp hG_emp, Matrix.one_mulVec]
  rw [iwaWeights_def, idealWeights_def]
  change G_emp⁻¹ *ᵥ g_emp - G⁻¹ *ᵥ g_bar =
    G_emp⁻¹ *ᵥ (g_emp - g_bar) + G_emp⁻¹ *ᵥ ((G - G_emp) *ᵥ (G⁻¹ *ᵥ g_bar))
  rw [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_sub, h1, h2]
  abel

/-- Deterministic Euclidean norm bound on the weight error `c̃ - c*` when `G` and `G̃` are
nonsingular: `‖c̃ - c*‖ ≤ ‖G̃⁻¹‖ * (‖ḡ - g̃‖ + ‖G - G̃‖ * ‖c*‖)`. -/
theorem iwaWeights_sub_idealWeights_norm_le {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {l m n : ℕ} (qX pX : Measure X) (β : X → ℝ) (f : Fin l → X → Y) (f_p : X → Y)
    (x : Fin n → X) (y : Fin n → Y) (x' : Fin m → X)
    (hG : IsUnit (popGramMatrix qX f).det)
    (hG_emp : IsUnit (empGramMatrix f x').det) :
    ‖WithLp.toLp 2 (iwaWeights f β x y x' - idealWeights qX pX β f f_p)‖ ≤
      ‖euclideanMatCLM (empGramMatrix f x')⁻¹‖ *
        (‖WithLp.toLp 2 (popRhsVector pX β f f_p - empRhsVector f β x y)‖ +
          ‖euclideanMatCLM (popGramMatrix qX f - empGramMatrix f x')‖ *
            ‖WithLp.toLp 2 (idealWeights qX pX β f f_p)‖) := by
  let G := popGramMatrix qX f
  let G_emp := empGramMatrix f x'
  let g_bar := popRhsVector pX β f f_p
  let g_emp := empRhsVector f β x y
  let c_star := idealWeights qX pX β f f_p
  rw [iwaWeights_sub_idealWeights_eq_dual qX pX β f f_p x y x' hG hG_emp, ← Matrix.mulVec_add]
  have h_eq :
      WithLp.toLp 2 (G_emp⁻¹ *ᵥ ((g_emp - g_bar) + (G - G_emp) *ᵥ c_star)) =
        euclideanMatCLM G_emp⁻¹
          (WithLp.toLp 2 (g_emp - g_bar) +
            euclideanMatCLM (G - G_emp) (WithLp.toLp 2 c_star)) := by
    simp
  have hg_symm : ‖WithLp.toLp 2 (g_emp - g_bar)‖ = ‖WithLp.toLp 2 (g_bar - g_emp)‖ := by
    rw [← neg_sub g_bar g_emp, WithLp.toLp_neg, norm_neg]
  rw [h_eq]
  calc
    ‖euclideanMatCLM G_emp⁻¹
        (WithLp.toLp 2 (g_emp - g_bar) +
          euclideanMatCLM (G - G_emp) (WithLp.toLp 2 c_star))‖
        ≤ ‖euclideanMatCLM G_emp⁻¹‖ *
          ‖WithLp.toLp 2 (g_emp - g_bar) +
            euclideanMatCLM (G - G_emp) (WithLp.toLp 2 c_star)‖ := le_opNorm _ _
    _ ≤ ‖euclideanMatCLM G_emp⁻¹‖ *
          (‖WithLp.toLp 2 (g_emp - g_bar)‖ +
            ‖euclideanMatCLM (G - G_emp) (WithLp.toLp 2 c_star)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ ‖euclideanMatCLM G_emp⁻¹‖ *
          (‖WithLp.toLp 2 (g_bar - g_emp)‖ +
            ‖euclideanMatCLM (G - G_emp)‖ * ‖WithLp.toLp 2 c_star‖) := by
      rw [hg_symm]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_opNorm _ _)) (norm_nonneg _)

/-- Deterministic RKHS excess-risk comparison between any two linear aggregations `∑ k, c k • f k`
and `∑ k, c_star k • f k` with model norms bounded by `γ`. -/
theorem excessRisk_iwaAggregation_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {q : Measure (X × Y)} [IsProbabilityMeasure q]
    {y₀ : ℝ} (hbl_q : HasBoundedLabels q y₀)
    {l : ℕ} (f : Fin l → H) {γ : ℝ} (hγ : ∀ k : Fin l, ‖f k‖ ≤ γ)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    (c c_star : Fin l → ℝ) :
    targetRisk q (fun x ↦ ∑ k : Fin l, c k • f k x) - targetRisk q (targetRegressionFn q) ≤
      2 * (targetRisk q (fun x ↦ ∑ k : Fin l, c_star k • f k x) -
          targetRisk q (targetRegressionFn q)) +
        2 * ‖CFC.sqrt (popCovOp H q.fst)‖ ^ 2 * (l : ℝ) * γ ^ 2 *
          ‖WithLp.toLp 2 (c_star - c)‖ ^ 2 := by
  let f_c : H := ∑ k : Fin l, c k • f k
  let f_star : H := ∑ k : Fin l, c_star k • f k
  let R := CFC.sqrt (popCovOp H q.fst)
  have hf_lin (w : Fin l → ℝ) :
      (fun x ↦ ∑ k : Fin l, w k • f k x) = fun x ↦ (∑ k : Fin l, w k • f k : H) x := by
    ext x
    rw [← RKHS.coeCLM_apply (𝕜 := ℝ), map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Pi.smul_apply, RKHS.coeCLM_apply]
  rw [hf_lin c, hf_lin c_star,
    hH.targetRisk_sub_eq_norm_sqrt_popCovOp_sq hbl_q f_c hfReg,
    hH.targetRisk_sub_eq_norm_sqrt_popCovOp_sq hbl_q f_star hfReg]
  have h_split : R (f_c - fReg) = R (f_star - fReg) + R (f_c - f_star) := by
    rw [← map_add]
    congr 1
    abel
  have h_quad : ‖R (f_c - fReg)‖ ^ 2 ≤
      2 * ‖R (f_star - fReg)‖ ^ 2 + 2 * ‖R (f_c - f_star)‖ ^ 2 := by
    rw [h_split]
    have htri := norm_add_le (R (f_star - fReg)) (R (f_c - f_star))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖R (f_star - fReg)‖ - ‖R (f_c - f_star)‖)]
  have h_vec_diff : f_c - f_star = -∑ k : Fin l, (c_star - c) k • f k := by
    dsimp only [f_c, f_star]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.sub_apply, sub_smul, neg_sub]
  have h_diff_sum : R (f_c - f_star) = -∑ k : Fin l, (c_star - c) k • R (f k) := by
    rw [h_vec_diff, map_neg, map_sum]
    simp only [map_smul]
  have h_diff_norm : ‖R (f_c - f_star)‖ ≤ (‖R‖ * γ) * ∑ k : Fin l, |(c_star - c) k| := by
    rw [h_diff_sum, norm_neg, Finset.mul_sum]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hRk : ‖R (f k)‖ ≤ ‖R‖ * γ :=
      (le_opNorm R (f k)).trans (mul_le_mul_of_nonneg_left (hγ k) (norm_nonneg R))
    exact (mul_le_mul_of_nonneg_left hRk (abs_nonneg _)).trans_eq (mul_comm _ _)
  have h_cs : (∑ k : Fin l, |(c_star - c) k|) ^ 2 ≤
      (l : ℝ) * ‖WithLp.toLp 2 (c_star - c)‖ ^ 2 := by
    have h1 : (∑ k : Fin l, |(c_star - c) k|) ^ 2 ≤
        (l : ℝ) * ∑ k : Fin l, |(c_star - c) k| ^ 2 := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k : Fin l ↦ |(c_star - c) k|)
    have h2 : ∑ k : Fin l, |(c_star - c) k| ^ 2 = ‖WithLp.toLp 2 (c_star - c)‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp only [Real.norm_eq_abs]
    exact h1.trans_eq (by rw [h2])
  have h_diff_sq : ‖R (f_c - f_star)‖ ^ 2 ≤
      ‖R‖ ^ 2 * (l : ℝ) * γ ^ 2 * ‖WithLp.toLp 2 (c_star - c)‖ ^ 2 := by
    calc
      ‖R (f_c - f_star)‖ ^ 2
          ≤ ((‖R‖ * γ) * ∑ k : Fin l, |(c_star - c) k|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h_diff_norm 2
      _ = (‖R‖ ^ 2 * γ ^ 2) * (∑ k : Fin l, |(c_star - c) k|) ^ 2 := by ring
      _ ≤ (‖R‖ ^ 2 * γ ^ 2) * ((l : ℝ) * ‖WithLp.toLp 2 (c_star - c)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h_cs (by positivity)
      _ = ‖R‖ ^ 2 * (l : ℝ) * γ ^ 2 * ‖WithLp.toLp 2 (c_star - c)‖ ^ 2 := by ring
  dsimp only [R] at h_quad h_diff_sq
  linarith

end DeterministicAndHighProbBounds

/-! ### Section 3: Main Excess-Risk Generalization Bound and Explicit `l^3` Refinement -/

section MainGeneralizationBounds

private lemma log_two_div_le_two_mul_log_one_div' {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ ≤ 1 / 2) :
    Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
  have h2_le : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ₀]; linarith
  have h_sq : 2 / δ ≤ (1 / δ) ^ 2 := by rw [show 2 / δ = 2 * (1 / δ) by ring]; nlinarith
  exact (Real.log_le_log (by positivity) h_sq).trans_eq (by rw [Real.log_pow]; norm_num)

private lemma inv_sqrt_add_inv_sqrt_sq_le {n m : ℕ} (hn : 0 < (n : ℝ)) (hm : 0 < (m : ℝ)) :
    (1 / Real.sqrt n + 1 / Real.sqrt m) ^ 2 ≤ 2 * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
  have hquad : (1 / Real.sqrt n + 1 / Real.sqrt m) ^ 2 ≤
      2 * ((1 / Real.sqrt n) ^ 2 + (1 / Real.sqrt m) ^ 2) := by
    have hsq : 0 ≤ (1 / Real.sqrt n - 1 / Real.sqrt m) ^ 2 := sq_nonneg _
    linarith only [hsq]
  refine hquad.trans_eq ?_
  rw [one_div, one_div, inv_pow, inv_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hm.le]

private lemma thm_main_explicit_l_omega_step {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl_q : HasBoundedLabels q y₀)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    {γ c_inv R_c : ℝ} (hγ₀ : 0 ≤ γ) (hc_inv : 0 < c_inv) (hR_c : 0 ≤ R_c)
    {l n m : ℕ} (hl : 1 ≤ l) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (f : Fin l → H) (hγ : ∀ k : Fin l, ‖f k‖ ≤ γ)
    (hG : IsUnit (popGramMatrix q.fst (fun i z ↦ f i z)).det)
    (hG_inv : ‖euclideanMatCLM (popGramMatrix q.fst (fun i z ↦ f i z))⁻¹‖ ≤ c_inv)
    (hc_star : ‖WithLp.toLp 2 (idealWeights q.fst p.fst β (fun i z ↦ f i z)
      (sourceRegressionFn p))‖ ≤ R_c)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hm_large : (2 * c_inv * (2 * Real.sqrt 6 * κ * γ ^ 2) + 1) ^ 2 * (l : ℝ) ^ 2 *
      Real.log (2 / δ) ≤ m)
    (ω : (Fin n → X × Y) × (Fin m → X))
    (hG_diff : ‖euclideanMatCLM (popGramMatrix q.fst (fun i z ↦ f i z) -
        empGramMatrix (fun i z ↦ f i z) ω.2)‖ ≤
      (l : ℝ) * (2 * Real.sqrt 6 * κ * γ ^ 2) * Real.sqrt (Real.log (2 / δ)) / Real.sqrt m)
    (hg_diff : ‖WithLp.toLp 2 (popRhsVector p.fst β (fun i z ↦ f i z) (sourceRegressionFn p) -
        empRhsVector (fun i z ↦ f i z) β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2))‖ ≤
      Real.sqrt l * (((2 * Real.sqrt 6 * κ + (Real.sqrt 2 + Real.sqrt 6) * κ * (B + 1)) *
          ‖fReg‖ + 2 * Real.sqrt 6 * y₀ * B * Real.sqrt κ) * γ) *
        Real.sqrt (Real.log (2 / δ)) * (1 / Real.sqrt n + 1 / Real.sqrt m)) :
    IsUnit (empGramMatrix (fun i z ↦ f i z) ω.2).det ∧
    targetRisk q (iwaAggregation (fun i z ↦ f i z) β
        (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2) -
      targetRisk q (targetRegressionFn q) ≤
    2 * (targetRisk q (idealAggregation q.fst p.fst β (fun i z ↦ f i z)
          (sourceRegressionFn p)) -
        targetRisk q (targetRegressionFn q)) +
      (4 * κ * γ ^ 2 * (2 * c_inv *
          ((((2 * Real.sqrt 6 * κ + (Real.sqrt 2 + Real.sqrt 6) * κ * (B + 1)) * ‖fReg‖ +
            2 * Real.sqrt 6 * y₀ * B * Real.sqrt κ) * γ) +
          (2 * Real.sqrt 6 * κ * γ ^ 2) * R_c)) ^ 2 + 1) *
        (l : ℝ) ^ 3 * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
  have hκ_pos : 0 < κ := ((isRKHSModelSpace_iff H κ).mp hH).1
  have h_sqrt_cov : ‖CFC.sqrt (popCovOp H q.fst)‖ ^ 2 ≤ κ :=
    (pow_le_pow_left₀ (norm_nonneg _) (hH.popCovOp_norm_chain q.fst).2.2.2.2.2.2 2).trans_eq
      (Real.sq_sqrt hκ_pos.le)
  let cG : ℝ := 2 * Real.sqrt 6 * κ * γ ^ 2
  let cR : ℝ := ((2 * Real.sqrt 6 * κ + (Real.sqrt 2 + Real.sqrt 6) * κ * (B + 1)) * ‖fReg‖ +
    2 * Real.sqrt 6 * y₀ * B * Real.sqrt κ) * γ
  let K : ℝ := 2 * c_inv * (cR + cG * R_c)
  let C : ℝ := 4 * κ * γ ^ 2 * K ^ 2 + 1
  let fn : Fin l → X → Y := fun i z ↦ f i z
  let x : Fin n → X := fun i ↦ (ω.1 i).1
  let y : Fin n → Y := fun i ↦ (ω.1 i).2
  let L : ℝ := Real.sqrt (Real.log (2 / δ))
  let S : ℝ := 1 / Real.sqrt n + 1 / Real.sqrt m
  have hcG_nn : 0 ≤ cG := by positivity
  have hcR_nn : 0 ≤ cR := by positivity
  have hK_nn : 0 ≤ K :=
    mul_nonneg (mul_nonneg (by norm_num) hc_inv.le)
      (add_nonneg hcR_nn (mul_nonneg hcG_nn hR_c))
  have hlog_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos (by rw [lt_div_iff₀ hδ₀]; linarith only [hδ₁])
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  have hS_nn : 0 ≤ S := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hl_one : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hm_sq : ((2 * c_inv * cG + 1) * (l : ℝ) * L) ^ 2 ≤ m := by
    have hL2 : L ^ 2 = Real.log (2 / δ) := Real.sq_sqrt hlog_pos.le
    calc
      ((2 * c_inv * cG + 1) * (l : ℝ) * L) ^ 2
          = (2 * c_inv * cG + 1) ^ 2 * (l : ℝ) ^ 2 * L ^ 2 := by ring
      _ = (2 * c_inv * cG + 1) ^ 2 * (l : ℝ) ^ 2 * Real.log (2 / δ) := by rw [hL2]
      _ ≤ m := hm_large
  have hm_sqrt_le : (2 * c_inv * cG + 1) * (l : ℝ) * L ≤ Real.sqrt m :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hm_sq)
  have h_prod_half :
      ‖euclideanMatCLM (popGramMatrix q.fst fn)⁻¹‖ *
        ‖euclideanMatCLM (popGramMatrix q.fst fn - empGramMatrix fn ω.2)‖ ≤ 1 / 2 := by
    have h_step : c_inv * ((l : ℝ) * cG * L / Real.sqrt m) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hsqrt_m_pos]
      have hlL_nn : 0 ≤ (l : ℝ) * L := mul_nonneg (Nat.cast_nonneg l) hL_nn
      calc
        c_inv * ((l : ℝ) * cG * L) = (1 / 2 : ℝ) * (2 * c_inv * cG * ((l : ℝ) * L) + 0) := by ring
        _ ≤ (1 / 2 : ℝ) * (2 * c_inv * cG * ((l : ℝ) * L) + (l : ℝ) * L) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hlL_nn _) (by positivity)
        _ = (1 / 2 : ℝ) * ((2 * c_inv * cG + 1) * (l : ℝ) * L) := by ring
        _ ≤ (1 / 2 : ℝ) * Real.sqrt m := mul_le_mul_of_nonneg_left hm_sqrt_le (by positivity)
    exact (mul_le_mul hG_inv hG_diff (norm_nonneg _) hc_inv.le).trans h_step
  obtain ⟨hG_emp, hG_emp_inv_raw⟩ :=
    inv_perturbation_bound hG (h_prod_half.trans_lt (by norm_num))
  have hG_emp_inv : ‖euclideanMatCLM (empGramMatrix fn ω.2)⁻¹‖ ≤ 2 * c_inv := by
    have h_denom : 1 / 2 ≤
        1 - ‖euclideanMatCLM (popGramMatrix q.fst fn)⁻¹‖ *
          ‖euclideanMatCLM (popGramMatrix q.fst fn - empGramMatrix fn ω.2)‖ := by
      linarith only [h_prod_half]
    refine hG_emp_inv_raw.trans ?_
    rw [div_le_iff₀ (by linarith only [h_denom])]
    calc
      ‖euclideanMatCLM (popGramMatrix q.fst fn)⁻¹‖ ≤ c_inv := hG_inv
      _ = (2 * c_inv) * (1 / 2 : ℝ) := by ring
      _ ≤ (2 * c_inv) * (1 - ‖euclideanMatCLM (popGramMatrix q.fst fn)⁻¹‖ *
            ‖euclideanMatCLM (popGramMatrix q.fst fn - empGramMatrix fn ω.2)‖) :=
        mul_le_mul_of_nonneg_left h_denom (by positivity)
  refine ⟨hG_emp, ?_⟩
  have h_sqrt_l : Real.sqrt l ≤ (l : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg l, ?_⟩
    calc (l : ℝ) = (l : ℝ) * 1 := (mul_one _).symm
      _ ≤ (l : ℝ) * (l : ℝ) := mul_le_mul_of_nonneg_left hl_one (Nat.cast_nonneg l)
      _ = (l : ℝ) ^ 2 := (sq _).symm
  have h1m_le_S : 1 / Real.sqrt m ≤ S := by
    have h1n_nn : 0 ≤ 1 / Real.sqrt n := by positivity
    dsimp only [S]; linarith only [h1n_nn]
  have hG_diff_S :
      ‖euclideanMatCLM (popGramMatrix q.fst fn - empGramMatrix fn ω.2)‖ ≤ (l : ℝ) * cG * L * S := by
    have h1 : ‖euclideanMatCLM (popGramMatrix q.fst fn - empGramMatrix fn ω.2)‖ ≤
        (l : ℝ) * cG * L * (1 / Real.sqrt m) := by
      refine hG_diff.trans_eq ?_; ring
    exact h1.trans (mul_le_mul_of_nonneg_left h1m_le_S (by positivity))
  have h_wt :
      ‖WithLp.toLp 2 (idealWeights q.fst p.fst β fn (sourceRegressionFn p) -
          iwaWeights fn β x y ω.2)‖ ≤ K * (l : ℝ) * L * S := by
    rw [← neg_sub (iwaWeights fn β x y ω.2), WithLp.toLp_neg, norm_neg]
    calc
      ‖WithLp.toLp 2 (iwaWeights fn β x y ω.2 -
          idealWeights q.fst p.fst β fn (sourceRegressionFn p))‖
          ≤ ‖euclideanMatCLM (empGramMatrix fn ω.2)⁻¹‖ *
            (‖WithLp.toLp 2 (popRhsVector p.fst β fn (sourceRegressionFn p) -
                empRhsVector fn β x y)‖ +
              ‖euclideanMatCLM (popGramMatrix q.fst fn - empGramMatrix fn ω.2)‖ *
                ‖WithLp.toLp 2 (idealWeights q.fst p.fst β fn (sourceRegressionFn p))‖) :=
        iwaWeights_sub_idealWeights_norm_le q.fst p.fst β fn (sourceRegressionFn p) x y ω.2
          hG hG_emp
      _ ≤ (2 * c_inv) * ((Real.sqrt l * cR * L * S) + ((l : ℝ) * cG * L * S) * R_c) := by
        refine mul_le_mul hG_emp_inv (add_le_add hg_diff ?_) (by positivity) (by positivity)
        exact mul_le_mul hG_diff_S hc_star (norm_nonneg _) (by positivity)
      _ ≤ (2 * c_inv) * (((l : ℝ) * cR * L * S) + ((l : ℝ) * cG * L * S) * R_c) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_sqrt_l hcR_nn) hL_nn) hS_nn
      _ = K * (l : ℝ) * L * S := by dsimp only [K]; ring
  have hS_sq : S ^ 2 ≤ 2 * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) :=
    inv_sqrt_add_inv_sqrt_sq_le hn_pos hm_pos
  have h_wt_sq :
      ‖WithLp.toLp 2 (idealWeights q.fst p.fst β fn (sourceRegressionFn p) -
          iwaWeights fn β x y ω.2)‖ ^ 2 ≤
        2 * K ^ 2 * (l : ℝ) ^ 2 * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
    calc
      ‖WithLp.toLp 2 (idealWeights q.fst p.fst β fn (sourceRegressionFn p) -
          iwaWeights fn β x y ω.2)‖ ^ 2
          ≤ (K * (l : ℝ) * L * S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_wt 2
      _ = K ^ 2 * (l : ℝ) ^ 2 * Real.log (2 / δ) * S ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog_pos.le]
      _ ≤ K ^ 2 * (l : ℝ) ^ 2 * Real.log (2 / δ) * (2 * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hS_sq (by positivity)
      _ = 2 * K ^ 2 * (l : ℝ) ^ 2 * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) := by ring
  have h_excess := excessRisk_iwaAggregation_le hH hbl_q f hγ hfReg
    (iwaWeights fn β x y ω.2) (idealWeights q.fst p.fst β fn (sourceRegressionFn p))
  rw [← iwaAggregation_def, ← idealAggregation_def] at h_excess
  have h_err :
      2 * ‖CFC.sqrt (popCovOp H q.fst)‖ ^ 2 * (l : ℝ) * γ ^ 2 *
          ‖WithLp.toLp 2 (idealWeights q.fst p.fst β fn (sourceRegressionFn p) -
            iwaWeights fn β x y ω.2)‖ ^ 2 ≤
        C * (l : ℝ) ^ 3 * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
    calc
      2 * ‖CFC.sqrt (popCovOp H q.fst)‖ ^ 2 * (l : ℝ) * γ ^ 2 *
          ‖WithLp.toLp 2 (idealWeights q.fst p.fst β fn (sourceRegressionFn p) -
            iwaWeights fn β x y ω.2)‖ ^ 2
          ≤ 2 * κ * (l : ℝ) * γ ^ 2 *
            (2 * K ^ 2 * (l : ℝ) ^ 2 * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)) := by
        refine mul_le_mul ?_ h_wt_sq (sq_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_sqrt_cov (by positivity))
            (Nat.cast_nonneg l)) (sq_nonneg γ)
      _ = (4 * κ * γ ^ 2 * K ^ 2) * (l : ℝ) ^ 3 * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
        ring
      _ ≤ C * (l : ℝ) ^ 3 * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            hlog_pos.le) (by positivity)
        exact le_add_of_nonneg_right zero_le_one
  dsimp only [fn, x, y, C, K, cR, cG] at h_err
  exact h_excess.trans (add_le_add le_rfl h_err)

private lemma thm_main_explicit_l_invertible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    {γ c_inv R_c : ℝ} (hγ₀ : 0 ≤ γ) (hc_inv : 0 < c_inv) (hR_c : 0 ≤ R_c) :
    ∃ C > 0, ∃ M₀ > 0,
      ∀ (l : ℕ), 1 ≤ l →
      ∀ (f : Fin l → H),
        (∀ k : Fin l, ‖f k‖ ≤ γ) →
        IsUnit (popGramMatrix q.fst (fun i z ↦ f i z)).det →
        ‖euclideanMatCLM (popGramMatrix q.fst (fun i z ↦ f i z))⁻¹‖ ≤ c_inv →
        ‖WithLp.toLp 2 (idealWeights q.fst p.fst β (fun i z ↦ f i z)
          (sourceRegressionFn p))‖ ≤ R_c →
        ∀ (n : ℕ), n ≥ 1 → ∀ (m : ℕ), m ≥ 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
        M₀ * (l : ℝ) ^ 2 * Real.log (2 / δ) ≤ m →
        1 - δ ≤ (sampleMeasure p q n m).real {ω |
          IsUnit (empGramMatrix (fun i z ↦ f i z) ω.2).det ∧
          targetRisk q (iwaAggregation (fun i z ↦ f i z) β
              (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2) -
            targetRisk q (targetRegressionFn q) ≤
          2 * (targetRisk q (idealAggregation q.fst p.fst β (fun i z ↦ f i z)
                (sourceRegressionFn p)) -
              targetRisk q (targetRegressionFn q)) +
            C * (l : ℝ) ^ 3 * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)} := by
  have hκ_pos : 0 < κ := ((isRKHSModelSpace_iff H κ).mp hH).1
  have hbl_q : HasBoundedLabels q y₀ :=
    hbl.of_covariateShift_of_boundedDensityRatio hcs hbdr
  let M₀ : ℝ := (2 * c_inv * (2 * Real.sqrt 6 * κ * γ ^ 2) + 1) ^ 2
  let C : ℝ := 4 * κ * γ ^ 2 * (2 * c_inv *
    ((((2 * Real.sqrt 6 * κ + (Real.sqrt 2 + Real.sqrt 6) * κ * (B + 1)) * ‖fReg‖ +
      2 * Real.sqrt 6 * y₀ * B * Real.sqrt κ) * γ) +
    (2 * Real.sqrt 6 * κ * γ ^ 2) * R_c)) ^ 2 + 1
  refine ⟨C, by positivity, M₀, by positivity,
    fun l hl f hγ hG hG_inv hc_star n hn m hm δ hδ₀ hδ₁ hm_large ↦ ?_⟩
  refine (gram_and_rhs_norm_bounds_explicit hH hy₀ hbl hcs hB hbdr f hγ₀ hγ hfReg hn hm
    hδ₀ hδ₁.le).trans (measureReal_mono ?_)
  rintro ω ⟨hG_diff, hg_diff⟩
  exact thm_main_explicit_l_omega_step hH hy₀ hbl_q hB hfReg hγ₀ hc_inv hR_c hl hn hm f hγ hG
    hG_inv hc_star hδ₀ hδ₁ hm_large ω hG_diff hg_diff

/-- **Explicit `O(l^3)` excess-risk generalization bound (`log(2 / δ)` form for `δ ∈ (0, 1)`)**:
uniformly over all model counts `l ≥ 1` and families `f : Fin l → H` with uniformly bounded model
norms, population Gram inverse norm, and optimal weight norm, the excess risk of IWA is bounded by
twice the optimal aggregation excess risk plus `C * l^3 * log(2 / δ) * (n⁻¹ + m⁻¹)` whenever
`m ≥ M₀ * l^2 * log(2 / δ)`. -/
theorem thm_main_explicit_l_log_two_div {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    {γ c_inv R_c : ℝ} (hγ₀ : 0 ≤ γ) (hc_inv : 0 < c_inv) (hR_c : 0 ≤ R_c) :
    ∃ C > 0, ∃ M₀ > 0,
      ∀ (l : ℕ), 1 ≤ l →
      ∀ (f : Fin l → H),
        (∀ k : Fin l, ‖f k‖ ≤ γ) →
        IsUnit (popGramMatrix q.fst (fun i z ↦ f i z)).det →
        ‖euclideanMatCLM (popGramMatrix q.fst (fun i z ↦ f i z))⁻¹‖ ≤ c_inv →
        ‖WithLp.toLp 2 (idealWeights q.fst p.fst β (fun i z ↦ f i z)
          (sourceRegressionFn p))‖ ≤ R_c →
        ∀ (n : ℕ), n ≥ 1 → ∀ (m : ℕ), m ≥ 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
        M₀ * (l : ℝ) ^ 2 * Real.log (2 / δ) ≤ m →
        1 - δ ≤ (sampleMeasure p q n m).real {ω |
          targetRisk q (iwaAggregation (fun i z ↦ f i z) β
              (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2) -
            targetRisk q (targetRegressionFn q) ≤
          2 * (targetRisk q (idealAggregation q.fst p.fst β (fun i z ↦ f i z)
                (sourceRegressionFn p)) -
              targetRisk q (targetRegressionFn q)) +
            C * (l : ℝ) ^ 3 * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)} := by
  obtain ⟨C, hC, M₀, hM₀, hcore⟩ :=
    thm_main_explicit_l_invertible hH hy₀ hbl hcs hB hbdr hfReg hγ₀ hc_inv hR_c
  refine ⟨C, hC, M₀, hM₀, fun l hl f hγ hG hG_inv hc_star n hn m hm δ hδ₀ hδ₁ hm_large ↦ ?_⟩
  exact (hcore l hl f hγ hG hG_inv hc_star n hn m hm δ hδ₀ hδ₁ hm_large).trans
    (measureReal_mono fun _ hω ↦ hω.2)

private lemma thm_main_log_one_div_of_log_two_div {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {β : X → ℝ} {l n m : ℕ} (f : Fin l → X → Y)
    {C₀ M₀₀ δ : ℝ} (hC₀ : 0 ≤ C₀) (hM₀₀ : 0 ≤ M₀₀) (hδ₀ : 0 < δ) (hδ₂ : δ ≤ 1 / 2)
    (hm_large : (2 * M₀₀) * Real.log (1 / δ) ≤ m)
    (hcore : M₀₀ * Real.log (2 / δ) ≤ m →
      1 - δ ≤ (sampleMeasure p q n m).real {ω |
        targetRisk q (iwaAggregation f β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2) -
          targetRisk q (targetRegressionFn q) ≤
        2 * (targetRisk q (idealAggregation q.fst p.fst β f (sourceRegressionFn p)) -
            targetRisk q (targetRegressionFn q)) +
          C₀ * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)}) :
    1 - δ ≤ (sampleMeasure p q n m).real {ω |
      targetRisk q (iwaAggregation f β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2) -
        targetRisk q (targetRegressionFn q) ≤
      2 * (targetRisk q (idealAggregation q.fst p.fst β f (sourceRegressionFn p)) -
          targetRisk q (targetRegressionFn q)) +
        (2 * C₀) * Real.log (1 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)} := by
  have hlog := log_two_div_le_two_mul_log_one_div' hδ₀ hδ₂
  have hm_two : M₀₀ * Real.log (2 / δ) ≤ m :=
    (mul_le_mul_of_nonneg_left hlog hM₀₀).trans (by linarith only [hm_large])
  refine (hcore hm_two).trans (measureReal_mono fun ω hω ↦ ?_)
  have hterm : C₀ * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) ≤
      (2 * C₀) * Real.log (1 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC₀)
      (by positivity)).trans_eq (by ring)
  exact (Set.mem_ofPred.mp hω).trans (add_le_add le_rfl hterm)

/-- **Explicit `O(l^3)` excess-risk generalization bound (`log(1 / δ)` form for
`δ ∈ (0, 1 / 2]`)**: literal `log(1 / δ)` counterpart of `thm_main_explicit_l_log_two_div`. -/
theorem thm_main_explicit_l {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    {γ c_inv R_c : ℝ} (hγ₀ : 0 ≤ γ) (hc_inv : 0 < c_inv) (hR_c : 0 ≤ R_c) :
    ∃ C > 0, ∃ M₀ > 0,
      ∀ (l : ℕ), 1 ≤ l →
      ∀ (f : Fin l → H),
        (∀ k : Fin l, ‖f k‖ ≤ γ) →
        IsUnit (popGramMatrix q.fst (fun i z ↦ f i z)).det →
        ‖euclideanMatCLM (popGramMatrix q.fst (fun i z ↦ f i z))⁻¹‖ ≤ c_inv →
        ‖WithLp.toLp 2 (idealWeights q.fst p.fst β (fun i z ↦ f i z)
          (sourceRegressionFn p))‖ ≤ R_c →
        ∀ (n : ℕ), n ≥ 1 → ∀ (m : ℕ), m ≥ 1 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
        M₀ * (l : ℝ) ^ 2 * Real.log (1 / δ) ≤ m →
        1 - δ ≤ (sampleMeasure p q n m).real {ω |
          targetRisk q (iwaAggregation (fun i z ↦ f i z) β
              (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2) -
            targetRisk q (targetRegressionFn q) ≤
          2 * (targetRisk q (idealAggregation q.fst p.fst β (fun i z ↦ f i z)
                (sourceRegressionFn p)) -
              targetRisk q (targetRegressionFn q)) +
            C * (l : ℝ) ^ 3 * Real.log (1 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)} := by
  obtain ⟨C₀, hC₀, M₀₀, hM₀₀, hcore⟩ :=
    thm_main_explicit_l_log_two_div hH hy₀ hbl hcs hB hbdr hfReg hγ₀ hc_inv hR_c
  refine ⟨2 * C₀, by positivity, 2 * M₀₀, by positivity,
    fun l hl f hγ hG hG_inv hc_star n hn m hm δ hδ₀ hδ₂ hm_large ↦ ?_⟩
  have hstep := thm_main_log_one_div_of_log_two_div (p := p) (q := q) (β := β) (n := n) (m := m)
    (fun i z ↦ f i z) (C₀ := C₀ * (l : ℝ) ^ 3) (M₀₀ := M₀₀ * (l : ℝ) ^ 2)
    (by positivity) (by positivity) hδ₀ hδ₂ (by linarith only [hm_large])
    (fun hm_two ↦ by
      have hsub := hcore l hl f hγ hG hG_inv hc_star n hn m hm δ hδ₀ (by linarith only [hδ₂])
        (by linarith only [hm_two])
      simpa only [mul_assoc] using hsub)
  simpa only [mul_assoc] using hstep

/-- **Main excess-risk generalization bound with empirical Gram invertibility
(`log(2 / δ)` form for `δ ∈ (0, 1)`)**: on the `1 - δ` concentration event when
`m ≥ M₀ * log(2 / δ)`, the empirical Gram matrix `G̃` is invertible and the excess risk of IWA
is at most twice the optimal linear aggregation excess risk plus `C * log(2 / δ) * (n⁻¹ + m⁻¹)`. -/
theorem thm_main_log_two_div_invertible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} (f : Fin l → H)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    (hG : IsUnit (popGramMatrix q.fst (fun i z ↦ f i z)).det) :
    ∃ C > 0, ∃ M₀ > 0, ∀ (n : ℕ), n ≥ 1 → ∀ (m : ℕ), m ≥ 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      M₀ * Real.log (2 / δ) ≤ m →
      1 - δ ≤ (sampleMeasure p q n m).real {ω |
        IsUnit (empGramMatrix (fun i z ↦ f i z) ω.2).det ∧
        targetRisk q (iwaAggregation (fun i z ↦ f i z) β
            (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2) -
          targetRisk q (targetRegressionFn q) ≤
        2 * (targetRisk q (idealAggregation q.fst p.fst β (fun i z ↦ f i z)
              (sourceRegressionFn p)) -
            targetRisk q (targetRegressionFn q)) +
          C * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)} := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn m hm δ hδ₀ hδ₁ _ ↦ ?_⟩
    have hbl_q : HasBoundedLabels q y₀ :=
      hbl.of_covariateShift_of_boundedDensityRatio hcs hbdr
    have hlog_pos : 0 < Real.log (2 / δ) :=
      Real.log_pos (by rw [lt_div_iff₀ hδ₀]; linarith)
    have huniv : {ω : (Fin n → X × Y) × (Fin m → X) |
        IsUnit (empGramMatrix (fun i z ↦ f i z) ω.2).det ∧
        targetRisk q (iwaAggregation (fun i z ↦ f i z) β
            (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2) -
          targetRisk q (targetRegressionFn q) ≤
        2 * (targetRisk q (idealAggregation q.fst p.fst β (fun i z ↦ f i z)
              (sourceRegressionFn p)) -
            targetRisk q (targetRegressionFn q)) +
          1 * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨by simp, ?_⟩
      have h0 := excessRisk_iwaAggregation_le hH hbl_q f (γ := 0) (fun k ↦ Fin.elim0 k) hfReg
        (iwaWeights (fun i z ↦ f i z) β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2)
        (idealWeights q.fst p.fst β (fun i z ↦ f i z) (sourceRegressionFn p))
      rw [← iwaAggregation_def, ← idealAggregation_def] at h0
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h0
      have hpos : 0 ≤ 1 * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) :=
        mul_nonneg (mul_nonneg zero_le_one hlog_pos.le) (by positivity)
      linarith
    rw [huniv, probReal_univ]
    linarith
  · let γ : ℝ := ∑ k : Fin l, ‖f k‖
    have hγ₀ : 0 ≤ γ := Finset.sum_nonneg fun k _ ↦ norm_nonneg (f k)
    have hγ (k : Fin l) : ‖f k‖ ≤ γ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ k)
    let c_inv : ℝ := ‖euclideanMatCLM (popGramMatrix q.fst (fun i z ↦ f i z))⁻¹‖ + 1
    have hc_inv : 0 < c_inv := by positivity
    let R_c : ℝ := ‖WithLp.toLp 2 (idealWeights q.fst p.fst β (fun i z ↦ f i z)
      (sourceRegressionFn p))‖
    have hR_c : 0 ≤ R_c := norm_nonneg _
    obtain ⟨C₀, hC₀, M₀₀, hM₀₀, hcore⟩ :=
      thm_main_explicit_l_invertible hH hy₀ hbl hcs hB hbdr hfReg hγ₀ hc_inv hR_c
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    refine ⟨C₀ * (l : ℝ) ^ 3, by positivity, M₀₀ * (l : ℝ) ^ 2, by positivity,
      fun n hn m hm δ hδ₀ hδ₁ hm_large ↦ ?_⟩
    exact hcore l hl f hγ hG (by dsimp only [c_inv]; linarith) (le_refl R_c) n hn m hm δ hδ₀
      hδ₁ hm_large

/-- **Main excess-risk generalization bound (`log(2 / δ)` form for all `δ ∈ (0, 1)`)**:
under Hypothesis 1, bounded source labels, covariate shift, bounded density ratio, `fReg =ᵐ f_q`,
and nonsingular population Gram matrix `G`, there exist `C > 0` and `M₀ > 0` independent of
`n, m, δ` such that for all `n, m ≥ 1` and `δ ∈ (0, 1)` with `M₀ * log(2 / δ) ≤ m`, IWA satisfies
`R_q(f̃) - R_q(f_q) ≤ 2 (R_q(f*) - R_q(f_q)) + C * log(2 / δ) * (n⁻¹ + m⁻¹)` with probability at
least `1 - δ`. -/
theorem thm_main_log_two_div {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} (f : Fin l → H)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    (hG : IsUnit (popGramMatrix q.fst (fun i z ↦ f i z)).det) :
    ∃ C > 0, ∃ M₀ > 0, ∀ (n : ℕ), n ≥ 1 → ∀ (m : ℕ), m ≥ 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      M₀ * Real.log (2 / δ) ≤ m →
      1 - δ ≤ (sampleMeasure p q n m).real {ω |
        targetRisk q (iwaAggregation (fun i z ↦ f i z) β
            (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2) -
          targetRisk q (targetRegressionFn q) ≤
        2 * (targetRisk q (idealAggregation q.fst p.fst β (fun i z ↦ f i z)
              (sourceRegressionFn p)) -
            targetRisk q (targetRegressionFn q)) +
          C * Real.log (2 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)} := by
  obtain ⟨C, hC, M₀, hM₀, hinv⟩ :=
    thm_main_log_two_div_invertible hH hy₀ hbl hcs hB hbdr f hfReg hG
  exact ⟨C, hC, M₀, hM₀, fun n hn m hm δ hδ₀ hδ₁ hm_large ↦
    (hinv n hn m hm δ hδ₀ hδ₁ hm_large).trans (measureReal_mono fun _ hω ↦ hω.2)⟩

/-- **Main excess-risk generalization bound (`log(1 / δ)` form for all `δ ∈ (0, 1 / 2]`)**:
literal `log(1 / δ)` counterpart of `thm_main_log_two_div` valid for all `δ ∈ (0, 1 / 2]` whenever
`M₀ * log(1 / δ) ≤ m`. -/
theorem thm_main {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} (f : Fin l → H)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    (hG : IsUnit (popGramMatrix q.fst (fun i z ↦ f i z)).det) :
    ∃ C > 0, ∃ M₀ > 0, ∀ (n : ℕ), n ≥ 1 → ∀ (m : ℕ), m ≥ 1 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      M₀ * Real.log (1 / δ) ≤ m →
      1 - δ ≤ (sampleMeasure p q n m).real {ω |
        targetRisk q (iwaAggregation (fun i z ↦ f i z) β
            (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2) -
          targetRisk q (targetRegressionFn q) ≤
        2 * (targetRisk q (idealAggregation q.fst p.fst β (fun i z ↦ f i z)
              (sourceRegressionFn p)) -
            targetRisk q (targetRegressionFn q)) +
          C * Real.log (1 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)} := by
  obtain ⟨C₀, hC₀, M₀₀, hM₀₀, hcore⟩ :=
    thm_main_log_two_div hH hy₀ hbl hcs hB hbdr f hfReg hG
  refine ⟨2 * C₀, by positivity, 2 * M₀₀, by positivity,
    fun n hn m hm δ hδ₀ hδ₂ hm_large ↦ ?_⟩
  exact thm_main_log_one_div_of_log_two_div (fun i z ↦ f i z) hC₀.le hM₀₀.le hδ₀ hδ₂ hm_large
    fun hm_two ↦ hcore n hn m hm δ hδ₀ (by linarith only [hδ₂]) hm_two

/-- **Fixed-`δ` asymptotic excess-risk generalization bound (`δ ∈ (0, 1 / 2]`)**:
there exists `C > 0` independent of `n, m, δ` such that for each `δ ∈ (0, 1 / 2]`, there exists a
target-sample threshold `m₀ ≥ 1` above which the excess-risk bound holds for all `n ≥ 1` and
`m ≥ m₀`. -/
theorem thm_main_fixed_delta {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} (f : Fin l → H)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    (hG : IsUnit (popGramMatrix q.fst (fun i z ↦ f i z)).det) :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ m₀ ≥ 1, ∀ (n : ℕ), n ≥ 1 → ∀ (m : ℕ), m ≥ m₀ →
        1 - δ ≤ (sampleMeasure p q n m).real {ω |
          targetRisk q (iwaAggregation (fun i z ↦ f i z) β
              (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2) -
            targetRisk q (targetRegressionFn q) ≤
          2 * (targetRisk q (idealAggregation q.fst p.fst β (fun i z ↦ f i z)
                (sourceRegressionFn p)) -
              targetRisk q (targetRegressionFn q)) +
            C * Real.log (1 / δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)} := by
  obtain ⟨C, hC, M₀, _, hmain⟩ := thm_main hH hy₀ hbl hcs hB hbdr f hfReg hG
  refine ⟨C, hC, fun δ hδ₀ hδ₂ ↦ ?_⟩
  let m₀ : ℕ := max 1 ⌈M₀ * Real.log (1 / δ)⌉₊
  refine ⟨m₀, le_max_left _ _, fun n hn m hm₀ ↦ ?_⟩
  have hm_ge_one : 1 ≤ m := (le_max_left _ _).trans hm₀
  have hm_large : M₀ * Real.log (1 / δ) ≤ m := by
    calc
      M₀ * Real.log (1 / δ) ≤ (⌈M₀ * Real.log (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (m₀ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      _ ≤ (m : ℝ) := Nat.cast_le.mpr hm₀
  exact hmain n hn m hm_ge_one δ hδ₀ hδ₂ hm_large

end MainGeneralizationBounds

/-! ### Section 4: Vector-Valued Domain-Shifted Non-Vacuity Witness -/

section NonVacuityWitness

private lemma ae_of_two_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : ℝ≥0∞) (z₀ z₁ : α) {P : α → Prop} (h₀ : P z₀) (h₁ : P z₁) :
    ∀ᵐ z ∂(a • Measure.dirac z₀ + b • Measure.dirac z₁), P z := by
  rw [ae_iff]
  refine measure_mono_null (t := ({z₀, z₁} : Set α)ᶜ) ?_ ?_
  · intro z hz hmem
    rcases hmem with rfl | rfl
    · exact hz h₀
    · exact hz h₁
  · have hmeas : MeasurableSet (({z₀, z₁} : Set α)ᶜ) :=
      ((measurableSet_singleton z₀).union (measurableSet_singleton z₁)).compl
    simp [Measure.dirac_apply' _ hmeas]

private lemma fst_two_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a b : ℝ≥0∞) (x₀ x₁ : X) (v₀ v₁ : Y) :
    (a • Measure.dirac (x₀, v₀) + b • Measure.dirac (x₁, v₁)).fst =
      a • Measure.dirac x₀ + b • Measure.dirac x₁ := by
  rw [Measure.fst, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]

private lemma condKernel_two_dirac {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {x₀ x₁ : X} (hne : x₀ ≠ x₁) (v₀ v₁ : Y) {a b : ℝ≥0∞}
    (ha : a ≠ 0) (ha_top : a ≠ ∞) (hb : b ≠ 0) (hb_top : b ≠ ∞)
    [IsFiniteMeasure (a • Measure.dirac (x₀, v₀) + b • Measure.dirac (x₁, v₁))] :
    (a • Measure.dirac (x₀, v₀) + b • Measure.dirac (x₁, v₁)).condKernel x₀ =
        Measure.dirac v₀ ∧
      (a • Measure.dirac (x₀, v₀) + b • Measure.dirac (x₁, v₁)).condKernel x₁ =
        Measure.dirac v₁ := by
  let ρ := a • Measure.dirac (x₀, v₀) + b • Measure.dirac (x₁, v₁)
  have hfst_x₀ : ρ.fst {x₀} = a := by
    rw [fst_two_dirac]
    simp [Measure.dirac_apply' _ (measurableSet_singleton x₀), hne.symm]
  have hfst_x₁ : ρ.fst {x₁} = b := by
    rw [fst_two_dirac]
    simp [Measure.dirac_apply' _ (measurableSet_singleton x₁), hne]
  refine ⟨?_, ?_⟩ <;> ext s hs
  · rw [Measure.condKernel_apply_of_ne_zero (hfst_x₀.trans_ne ha) s, hfst_x₀]
    have hnot : (x₁, v₁) ∉ ({x₀} : Set X) ×ˢ s := fun h ↦ hne (Set.mem_singleton_iff.mp h.1).symm
    have hρ_prod : ρ ({x₀} ×ˢ s) = a * Measure.dirac v₀ s := by
      dsimp only [ρ]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' (x₀, v₀) ((measurableSet_singleton x₀).prod hs),
        Measure.dirac_apply' (x₁, v₁) ((measurableSet_singleton x₀).prod hs),
        Measure.dirac_apply' v₀ hs,
        Set.indicator_of_notMem hnot, mul_zero, add_zero]
      by_cases hv : v₀ ∈ s
      · have hmem : (x₀, v₀) ∈ ({x₀} : Set X) ×ˢ s := ⟨Set.mem_singleton x₀, hv⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hv]
        simp only [Pi.one_apply]
      · have hnmem : (x₀, v₀) ∉ ({x₀} : Set X) ×ˢ s := fun h ↦ hv h.2
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hv]
    rw [hρ_prod, ← mul_assoc, ENNReal.inv_mul_cancel ha ha_top, one_mul]
  · rw [Measure.condKernel_apply_of_ne_zero (hfst_x₁.trans_ne hb) s, hfst_x₁]
    have hnot : (x₀, v₀) ∉ ({x₁} : Set X) ×ˢ s := fun h ↦ hne (Set.mem_singleton_iff.mp h.1)
    have hρ_prod : ρ ({x₁} ×ˢ s) = b * Measure.dirac v₁ s := by
      dsimp only [ρ]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' (x₀, v₀) ((measurableSet_singleton x₁).prod hs),
        Measure.dirac_apply' (x₁, v₁) ((measurableSet_singleton x₁).prod hs),
        Measure.dirac_apply' v₁ hs,
        Set.indicator_of_notMem hnot, mul_zero, zero_add]
      by_cases hv : v₁ ∈ s
      · have hmem : (x₁, v₁) ∈ ({x₁} : Set X) ×ˢ s := ⟨Set.mem_singleton x₁, hv⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hv]
        simp only [Pi.one_apply]
      · have hnmem : (x₁, v₁) ∉ ({x₁} : Set X) ×ˢ s := fun h ↦ hv h.2
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hv]
    rw [hρ_prod, ← mul_assoc, ENNReal.inv_mul_cancel hb hb_top, one_mul]

/-- Genuine two-dimensional vector-valued (`Y = EuclideanSpace ℝ (Fin 2)`), multi-model (`l = 2`),
domain-shifted (`p.fst ≠ q.fst`, non-constant density ratio `β`) instance on `X = Set.Icc 0 1`
jointly inhabiting all hypotheses of `thm_main_log_two_div` and `thm_main`. -/
theorem exists_nontrivial_thm_main_witness :
    ∃ (p q : Measure (Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure p) (_ : IsProbabilityMeasure q)
      (β : Set.Icc (0 : ℝ) 1 → ℝ)
      (g : Fin 3 → Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2))
      (κ : ℝ)
      (f : Fin 2 → FiniteSpanRKHS g)
      (fReg : FiniteSpanRKHS g),
      p.fst ≠ q.fst ∧
      (∃ x₀ x₁ : Set.Icc (0 : ℝ) 1, β x₀ ≠ β x₁) ∧
      LinearIndependent ℝ f ∧
      IsRKHSModelSpace (FiniteSpanRKHS g) κ ∧
      HasBoundedLabels p 2 ∧
      HasCovariateShift p q ∧
      HasBoundedDensityRatio p q β 2 ∧
      (∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x) ∧
      IsUnit (popGramMatrix q.fst (fun i z ↦ f i z)).det := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by
    have hval := congrArg Subtype.val h
    norm_num [x₀, x₁] at hval
  let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hv₀_norm : ‖v₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hv₁_norm : ‖v₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  let w₂₃ : ℝ≥0∞ := ENNReal.ofReal (2 / 3 : ℝ)
  let w₁₃ : ℝ≥0∞ := ENNReal.ofReal (1 / 3 : ℝ)
  have hw₂₃_ne : w₂₃ ≠ 0 := by simp [w₂₃]
  have hw₁₃_ne : w₁₃ ≠ 0 := by simp [w₁₃]
  have hw_sum : w₂₃ + w₁₃ = 1 := by
    dsimp only [w₂₃, w₁₃]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  let p : Measure (Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 2)) :=
    w₂₃ • Measure.dirac (x₀, v₀) + w₁₃ • Measure.dirac (x₁, v₁)
  let q : Measure (Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 2)) :=
    w₁₃ • Measure.dirac (x₀, v₀) + w₂₃ • Measure.dirac (x₁, v₁)
  have hp : IsProbabilityMeasure p := ⟨by simp [p, hw_sum]⟩
  have hq : IsProbabilityMeasure q := ⟨by simp [q, add_comm w₁₃ w₂₃, hw_sum]⟩
  let β : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ (1 / 2 : ℝ) * (1 - (x : ℝ)) + 2 * (x : ℝ)
  let f_raw : Fin 2 → Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) :=
    ![fun x ↦ (1 - (x : ℝ)) • v₀, fun x ↦ (x : ℝ) • v₁]
  let fReg_raw : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (1 - (x : ℝ)) • v₀ + (x : ℝ) • v₁
  have hf_cont : ∀ k : Fin 2, Continuous (f_raw k) := by
    intro k
    fin_cases k
    · exact (continuous_const.sub continuous_subtype_val).smul continuous_const
    · exact continuous_subtype_val.smul continuous_const
  have hfReg_cont : Continuous fReg_raw :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hfReg_bdd : ∀ x : Set.Icc (0 : ℝ) 1, ‖fReg_raw x‖ ≤ 2 := fun x ↦ by
    rcases x.2 with ⟨hx0, hx1⟩
    calc
      ‖fReg_raw x‖ ≤ ‖(1 - (x : ℝ)) • v₀‖ + ‖(x : ℝ) • v₁‖ := norm_add_le _ _
      _ = |1 - (x : ℝ)| * 1 + |(x : ℝ)| * 1 := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hv₀_norm, hv₁_norm]
      _ ≤ 2 := by rw [abs_of_nonneg (by linarith), abs_of_nonneg hx0]; linarith
  obtain ⟨κ, _, hModel, ⟨f, hf_eval⟩, ⟨fReg, hfReg_eval⟩⟩ :=
    exists_rkhsModelSpace_of_continuous_models hf_cont (by positivity : (0 : ℝ) ≤ 2)
      hfReg_cont.stronglyMeasurable hfReg_bdd
  obtain ⟨hp₀, hp₁⟩ := condKernel_two_dirac hx₀₁ v₀ v₁ hw₂₃_ne ENNReal.ofReal_ne_top hw₁₃_ne
    ENNReal.ofReal_ne_top (a := w₂₃) (b := w₁₃)
  obtain ⟨hq₀, hq₁⟩ := condKernel_two_dirac hx₀₁ v₀ v₁ hw₁₃_ne ENNReal.ofReal_ne_top hw₂₃_ne
    ENNReal.ofReal_ne_top (a := w₁₃) (b := w₂₃)
  refine ⟨p, q, hp, hq, β, Fin.cons fReg_raw f_raw, κ, f, fReg,
    ?_, ⟨x₀, x₁, ?_⟩, ?_, hModel, ?_, ?_, ?_, ?_, ?_⟩
  · intro h_eq
    have hval := congrArg (fun μ : Measure (Set.Icc (0 : ℝ) 1) ↦ (μ {x₀}).toReal) h_eq
    have hne' : x₁ ∉ ({x₀} : Set (Set.Icc (0 : ℝ) 1)) := by
      rw [Set.mem_singleton_iff]; exact hx₀₁.symm
    simp only [p, q, fst_two_dirac, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' x₀ (measurableSet_singleton x₀),
      Measure.dirac_apply' x₁ (measurableSet_singleton x₀),
      Set.indicator_of_mem (Set.mem_singleton x₀),
      Set.indicator_of_notMem hne', Pi.one_apply, mul_one, mul_zero, add_zero, w₂₃, w₁₃] at hval
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hval
    norm_num at hval
  · norm_num [β, x₀, x₁]
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have eval_eq (x : Set.Icc (0 : ℝ) 1) :
        c 0 • f_raw 0 x + c 1 • f_raw 1 x = 0 := by
      have h0 : (∑ k : Fin 2, c k • f k : FiniteSpanRKHS (Fin.cons fReg_raw f_raw)) x = 0 := by
        rw [hc, ← RKHS.coeCLM_apply (𝕜 := ℝ), map_zero, Pi.zero_apply]
      rw [← RKHS.coeCLM_apply (𝕜 := ℝ), map_sum, Finset.sum_apply, Fin.sum_univ_two] at h0
      simpa only [map_smul, Pi.smul_apply, RKHS.coeCLM_apply, hf_eval] using h0
    fin_cases i
    · have h0 := eval_eq x₀
      have h0' : c 0 • v₀ = 0 := by
        simpa [f_raw, x₀] using h0
      exact (smul_eq_zero.mp h0').resolve_right fun hv ↦ by
        rw [hv, norm_zero] at hv₀_norm; norm_num at hv₀_norm
    · have h1 := eval_eq x₁
      have h1' : c 1 • v₁ = 0 := by
        simpa [f_raw, x₁] using h1
      exact (smul_eq_zero.mp h1').resolve_right fun hv ↦ by
        rw [hv, norm_zero] at hv₁_norm; norm_num at hv₁_norm
  · rw [hasBoundedLabels_iff]
    refine ae_of_two_dirac w₂₃ w₁₃ (x₀, v₀) (x₁, v₁) ?_ ?_
    · linarith [hv₀_norm]
    · linarith [hv₁_norm]
  · rw [hasCovariateShift_iff, fst_two_dirac]
    exact ae_of_two_dirac w₂₃ w₁₃ x₀ x₁ (hp₀.trans hq₀.symm) (hp₁.trans hq₁.symm)
  · rw [hasBoundedDensityRatio_iff]
    refine ⟨((continuous_const.mul (continuous_const.sub continuous_subtype_val)).add
        (continuous_const.mul continuous_subtype_val)).measurable,
      fun x ↦ by rcases x.2 with ⟨hx0, hx1⟩; dsimp only [β]; linarith,
      fun x ↦ by rcases x.2 with ⟨hx0, hx1⟩; dsimp only [β]; linarith, ?_⟩
    ext s hs
    have hmeas_φ : Measurable fun x : Set.Icc (0 : ℝ) 1 ↦ ENNReal.ofReal (β x) :=
      (((continuous_const.mul (continuous_const.sub continuous_subtype_val)).add
        (continuous_const.mul continuous_subtype_val)).measurable).ennreal_ofReal
    rw [withDensity_apply _ hs, fst_two_dirac, fst_two_dirac]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.restrict_add, Measure.restrict_smul,
      lintegral_add_measure, lintegral_smul_measure]
    have hd (z : Set.Icc (0 : ℝ) 1) :
        ∫⁻ x in s, ENNReal.ofReal (β x) ∂Measure.dirac z =
          ENNReal.ofReal (β z) * Measure.dirac z s := by
      rw [← lintegral_indicator hs, lintegral_dirac' _ (hmeas_φ.indicator hs)]
      by_cases hz : z ∈ s <;> simp [hz, Measure.dirac_apply' _ hs]
    rw [hd x₀, hd x₁, ← mul_assoc, ← mul_assoc]
    have hc₀ : w₂₃ * ENNReal.ofReal (β x₀) = w₁₃ := by
      dsimp only [w₂₃, w₁₃, β, x₀]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hc₁ : w₁₃ * ENNReal.ofReal (β x₁) = w₂₃ := by
      dsimp only [w₂₃, w₁₃, β, x₁]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [hc₀, hc₁]
  · rw [show q.fst = w₁₃ • Measure.dirac x₀ + w₂₃ • Measure.dirac x₁ from fst_two_dirac _ _ _ _ _ _]
    refine ae_of_two_dirac w₁₃ w₂₃ x₀ x₁ ?_ ?_
    · rw [hfReg_eval, targetRegressionFn_def, regressionFn_def, hq₀, integral_dirac]
      simp [fReg_raw, x₀]
    · rw [hfReg_eval, targetRegressionFn_def, regressionFn_def, hq₁, integral_dirac]
      simp [fReg_raw, x₁]
  · rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
    have hint (i j : Fin 2) :
        popGramMatrix q.fst (fun k z ↦ f k z) i j =
          (1 / 3 : ℝ) * ⟪f_raw i x₀, f_raw j x₀⟫_ℝ +
            (2 / 3 : ℝ) * ⟪f_raw i x₁, f_raw j x₁⟫_ℝ := by
      rw [popGramMatrix_apply]
      simp_rw [hf_eval]
      have hint₀ : Integrable (fun x ↦ ⟪f_raw i x, f_raw j x⟫_ℝ) (w₁₃ • Measure.dirac x₀) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hint₁ : Integrable (fun x ↦ ⟪f_raw i x, f_raw j x⟫_ℝ) (w₂₃ • Measure.dirac x₁) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [show q.fst = w₁₃ • Measure.dirac x₀ + w₂₃ • Measure.dirac x₁ from
          fst_two_dirac _ _ _ _ _ _,
        integral_add_measure hint₀ hint₁,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp only [w₁₃, w₂₃, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    rw [hint 0 0, hint 1 1, hint 0 1, hint 1 0]
    simp only [f_raw, x₀, x₁, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, sub_self,
      one_smul, zero_smul, inner_zero_left, inner_zero_right, real_inner_self_eq_norm_sq,
      hv₀_norm, hv₁_norm]
    norm_num

end NonVacuityWitness

end

end Papers.arxiv_2305_01281
