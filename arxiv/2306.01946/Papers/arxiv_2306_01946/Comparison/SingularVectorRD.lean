/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import Papers.arxiv_2306_01946.Comparison.LandweberAndEmbeddings
public import Papers.arxiv_2306_01946.RandomDescent.RefinedConvergence

/-!
# Random Descent Singular-Vector Convergence and Landweber Speed Comparison

Formalization of Theorem `\label{thm:conv-singvec-rd}` and the semiconvergence speed comparison
against Landweber iteration in Section 4 of `arXiv:2306.01946v2`:

1. **One-step and trajectory singular-vector recurrences**:
   exact one-step expectation formula `integral_inner_rdStep_sub_eq`, singular-triple recurrence
   `integral_inner_rdStep_sub_eq_svd` under `(rdPrecondMatrix A μ).toEuclideanLin u = μ_eig • u`,
   trajectory integrability (`integrable_norm_rdIter`, `integrable_inner_rdIter_sub`,
   `integrable_prod_inner_rdStep_sub`), full-trajectory closed form
   `integral_inner_rdIter_sub_eq` (both `σ ≠ 0` and nullspace `σ = 0`), and `exists_svd_fin`
   specialization.
2. **Semiconvergence speed comparison**: contraction factor comparison
   `(1 - μ_eig * σ ^ 2) ^ k ≤ (1 - ω * σ ^ 2) ^ k` and noise-amplification comparison
   `semiconvergence_comparison_of_le` when `0 ≤ ω ≤ μ_eig` and `μ_eig * σ ^ 2 ≤ 1`.

## Main declarations

- **Singular-vector convergence**: `integral_inner_rdStep_sub_eq`,
  `integral_inner_rdStep_sub_eq_svd`, `integrable_norm_rdIter`, `integrable_inner_rdIter_sub`,
  `integrable_prod_inner_rdStep_sub`, `integral_inner_rdIter_sub_succ_eq`,
  `integral_inner_rdIter_sub_eq`, `integral_inner_rdIter_sub_eq_of_sigma_eq_zero`,
  `exists_svd_fin_integral_inner_rdIter_sub_eq`.
- **Speed comparison**: `one_sub_mul_sq_pow_le_of_le`, `semiconvergence_comparison_of_le`.

## Source correspondence (`ip_article.tex`)

- Section `\label{sec:illposed}`: `\label{thm:conv-singvec-rd}` and speed comparison at lines
  1003 and 1084.

## Formalization Notes

- **Erratum 2 (`\label{thm:conv-singvec-rd}`, line 995)**: the source writes `A ∈ ℝ^{d × m}`
  (transposed dimensions), takes expectation only over the `k`-th step rather than the full joint
  trajectory `(X₀, …, X_{k-1})`, omits existence of `M = E[x xᵀ / ‖A x‖²]`, and omits eigenvector
  alignment `M u_i = μ_i u_i`. Repaired by stating `A : Matrix (Fin m) (Fin d) ℝ`, entrywise
  integrability `hM_int`, i.i.d. trajectory `(X, P)`, and
  `(rdPrecondMatrix A μ).toEuclideanLin u = μ_eig • u`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory Matrix Optimization ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

section RandomDescentSingularVector

private lemma inner_toEuclideanLin_eq_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Exact one-step singular-vector expectation identity in terms of `rdPrecondMatrix A μ` when
`M` exists entrywise (for arbitrary `b_tilde`, `v_hat`, `u`). -/
theorem integral_inner_rdStep_sub_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ]
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (v_hat u v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪rdStep A b_tilde v x - v_hat, u⟫_ℝ ∂μ =
      ⟪v - (rdPrecondMatrix A μ).toEuclideanLin
          (Aᵀ.toEuclideanLin (A.toEuclideanLin v - b_tilde)) - v_hat, u⟫_ℝ := by
  set y := Aᵀ.toEuclideanLin (A.toEuclideanLin v - b_tilde)
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ⟪rdStep A b_tilde v x - v_hat, u⟫_ℝ =
        ⟪v - v_hat, u⟫_ℝ - (⟪u, x⟫_ℝ * ⟪y, x⟫_ℝ / ‖A.toEuclideanLin x‖ ^ 2) := by
    rw [rdStep_def, rdStepsize_def, add_sub_right_comm, inner_add_left, inner_smul_left,
      inner_toEuclideanLin_eq_transpose]
    dsimp only [y]
    rw [real_inner_comm x u, starRingEnd_apply, star_trivial]
    ring
  simp_rw [hpt]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪u, x⟫_ℝ * ⟪y, x⟫_ℝ / ‖A.toEuclideanLin x‖ ^ 2) μ :=
    integrable_inner_mul_inner_div_toEuclideanLin_norm_sq A μ hM_int u y
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    ← inner_rdPrecondMatrix_eq A μ hM_int u y,
    real_inner_comm ((rdPrecondMatrix A μ).toEuclideanLin y) u, ← inner_sub_left]
  congr 1
  abel

/-- One-step singular-vector expectation recurrence for Random Descent: if `A v_hat = b`, `A u = σ •
w`, `(Aᵀ * A) u = σ ^ 2 • u`, and `M u = μ_eig • u`, then `E[⟪rdStep A (b + r) v X - v_hat, u⟫]
= (1 - μ_eig * σ ^ 2) * ⟪v - v_hat, u⟫ + μ_eig * σ * ⟪r, w⟫`. -/
theorem integral_inner_rdStep_sub_eq_svd {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    {b : EuclideanSpace ℝ (Fin m)} {v_hat : EuclideanSpace ℝ (Fin d)}
    (hb : A.toEuclideanLin v_hat = b)
    {u : EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin m)} {σ μ_eig : ℝ}
    (hAu : A.toEuclideanLin u = σ • w)
    (hATA : (Aᵀ * A).toEuclideanLin u = (σ ^ 2) • u)
    (hMu : (rdPrecondMatrix A μ).toEuclideanLin u = μ_eig • u)
    (r : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪rdStep A (b + r) v x - v_hat, u⟫_ℝ ∂μ =
      (1 - μ_eig * σ ^ 2) * ⟪v - v_hat, u⟫_ℝ + μ_eig * σ * ⟪r, w⟫_ℝ := by
  rw [integral_inner_rdStep_sub_eq A (b + r) μ hM_int v_hat u v]
  exact inner_svd_step_recurrence A (isSymm_rdPrecondMatrix A μ) hAu hATA hMu hb

/-- Integrability of `ω ↦ ‖rdIter A b v₀ X k ω‖` when `M` exists entrywise. -/
theorem integrable_norm_rdIter {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (k : ℕ) :
    Integrable (fun ω ↦ ‖rdIter A b v₀ X k ω‖) P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hsq := integrable_sq_rdIter_of_integrable A b v₀ hind hX hM_int k
  have hm := (aemeasurable_rdIter A b v₀ hX k).norm.aestronglyMeasurable
  refine (hsq.add (integrable_const (1 : ℝ))).mono' hm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (‖rdIter A b v₀ X k ω‖ - 1)]

/-- Integrability of `ω ↦ ⟪rdIter A b v₀ X k ω - v_hat, u⟫_ℝ` when `M` exists entrywise. -/
theorem integrable_inner_rdIter_sub {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (v₀ v_hat u : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (k : ℕ) :
    Integrable (fun ω ↦ ⟪rdIter A b v₀ X k ω - v_hat, u⟫_ℝ) P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hnorm := integrable_norm_rdIter A b v₀ hind hX hM_int k
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪rdIter A b v₀ X k ω - v_hat, u⟫_ℝ) P :=
    (((continuous_id.sub continuous_const).inner continuous_const).measurable.comp_aemeasurable
      (aemeasurable_rdIter A b v₀ hX k)).aestronglyMeasurable
  refine ((hnorm.add (integrable_const ‖v_hat‖)).const_mul ‖u‖).mono' hm
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪rdIter A b v₀ X k ω - v_hat, u⟫_ℝ|
      ≤ ‖rdIter A b v₀ X k ω - v_hat‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖rdIter A b v₀ X k ω‖ + ‖v_hat‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg u)
    _ = ‖u‖ * (‖rdIter A b v₀ X k ω‖ + ‖v_hat‖) := mul_comm _ _

private lemma norm_rdStep_sub_le_mul_g {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (v_hat v x : EuclideanSpace ℝ (Fin d)) :
    ‖rdStep A b_tilde v x - v_hat‖ ≤
      ((1 + ‖A‖) * ‖v‖ + (‖v_hat‖ + ‖b_tilde‖)) *
        (‖x‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2 + 1) := by
  set g : ℝ := ‖x‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2 + 1
  have hg1 : 1 ≤ g := le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hC_nn : 0 ≤ (1 + ‖A‖) * ‖v‖ + (‖v_hat‖ + ‖b_tilde‖) := by positivity
  by_cases hAx : A.toEuclideanLin x = 0
  · rw [show rdStep A b_tilde v x = v by simp [rdStep_def, rdStepsize_def, hAx]]
    calc ‖v - v_hat‖ ≤ ‖v‖ + ‖v_hat‖ := norm_sub_le _ _
      _ ≤ (1 + ‖A‖) * ‖v‖ + (‖v_hat‖ + ‖b_tilde‖) := by
          nlinarith [norm_nonneg A, norm_nonneg v, norm_nonneg b_tilde]
      _ ≤ ((1 + ‖A‖) * ‖v‖ + (‖v_hat‖ + ‖b_tilde‖)) * g := le_mul_of_one_le_right hC_nn hg1
  · have hAx_pos : 0 < ‖A.toEuclideanLin x‖ := norm_pos_iff.mpr hAx
    have hτ :
        |rdStepsize A b_tilde v x| ≤ ‖A.toEuclideanLin v - b_tilde‖ / ‖A.toEuclideanLin x‖ := by
      rw [rdStepsize_def, abs_neg, abs_div, abs_of_nonneg (sq_nonneg ‖A.toEuclideanLin x‖)]
      exact (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)).trans_eq
        (by field_simp [hAx_pos.ne'])
    have hsmul : ‖rdStepsize A b_tilde v x • x‖ ≤
        (‖A‖ * ‖v‖ + ‖b_tilde‖) * (‖x‖ / ‖A.toEuclideanLin x‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hres : ‖A.toEuclideanLin v - b_tilde‖ ≤ ‖A‖ * ‖v‖ + ‖b_tilde‖ :=
        (norm_sub_le _ _).trans (add_le_add (A.l2_opNorm_mulVec v) le_rfl)
      calc |rdStepsize A b_tilde v x| * ‖x‖
          ≤ (‖A.toEuclideanLin v - b_tilde‖ / ‖A.toEuclideanLin x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right hτ (norm_nonneg x)
        _ = ‖A.toEuclideanLin v - b_tilde‖ * (‖x‖ / ‖A.toEuclideanLin x‖) := by ring
        _ ≤ (‖A‖ * ‖v‖ + ‖b_tilde‖) * (‖x‖ / ‖A.toEuclideanLin x‖) :=
            mul_le_mul_of_nonneg_right hres (div_nonneg (norm_nonneg _) hAx_pos.le)
    have hdiv_g : ‖x‖ / ‖A.toEuclideanLin x‖ ≤ g := by
      have hsq_id : (‖x‖ / ‖A.toEuclideanLin x‖) ^ 2 + 1 = g := by
        dsimp only [g]; rw [div_pow]
      nlinarith [sq_nonneg (‖x‖ / ‖A.toEuclideanLin x‖ - 1)]
    have h1 : ‖v - v_hat‖ ≤ (‖v‖ + ‖v_hat‖) * g :=
      (norm_sub_le _ _).trans (le_mul_of_one_le_right (by positivity) hg1)
    have h2 : ‖rdStepsize A b_tilde v x • x‖ ≤ (‖A‖ * ‖v‖ + ‖b_tilde‖) * g :=
      hsmul.trans (mul_le_mul_of_nonneg_left hdiv_g (by positivity))
    calc ‖rdStep A b_tilde v x - v_hat‖
        = ‖(v - v_hat) + rdStepsize A b_tilde v x • x‖ := by rw [rdStep_def]; congr 1; abel
      _ ≤ ‖v - v_hat‖ + ‖rdStepsize A b_tilde v x • x‖ := norm_add_le _ _
      _ ≤ (‖v‖ + ‖v_hat‖) * g + (‖A‖ * ‖v‖ + ‖b_tilde‖) * g := add_le_add h1 h2
      _ = ((1 + ‖A‖) * ‖v‖ + (‖v_hat‖ + ‖b_tilde‖)) * g := by ring

/-- Product integrability of `(v, x) ↦ ⟪rdStep A b_tilde v x - v_hat, u⟫_ℝ` under
`(P.map (rdIter A b_tilde v₀ X k)).prod μ` via `integrable_prod_seqIter_of_mul_bound`. -/
theorem integrable_prod_inner_rdStep_sub {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b_tilde : EuclideanSpace ℝ (Fin m))
    (v₀ v_hat u : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (k : ℕ) :
    Integrable
      (Function.uncurry fun v x ↦ ⟪rdStep A b_tilde v x - v_hat, u⟫_ℝ)
      ((P.map (rdIter A b_tilde v₀ X k)).prod μ) := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ := (hX k).isProbabilityMeasure_iff.mp inferInstance
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2 + 1
  have hg_int : Integrable g μ := by
    have hpt (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2 =
        ∑ i : Fin d, x i * x i / ‖A.toEuclideanLin x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    exact ((by simp_rw [hpt]; exact integrable_finsetSum _ fun i _ ↦ hM_int i i :
      Integrable (fun x ↦ ‖x‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2) μ)).add (integrable_const (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v ↦ ((1 + ‖A‖) * ‖v‖ + (‖v_hat‖ + ‖b_tilde‖)) * ‖u‖
  have hf_meas : AEStronglyMeasurable f (P.map (rdIter A b_tilde v₀ X k)) :=
    (by fun_prop : Continuous f).aestronglyMeasurable
  have hf_int : Integrable (fun ω ↦ f (rdIter A b_tilde v₀ X k ω)) P :=
    (((integrable_norm_rdIter A b_tilde v₀ hind hX hM_int k).const_mul (1 + ‖A‖)).add
      (integrable_const (‖v_hat‖ + ‖b_tilde‖))).mul_const ‖u‖
  have hφ_meas : Measurable (Function.uncurry fun v x ↦ ⟪rdStep A b_tilde v x - v_hat, u⟫_ℝ) :=
    ((continuous_id.sub continuous_const).inner continuous_const).measurable.comp
      (measurable_rdStep A b_tilde)
  simp_rw [rdIter_def] at hf_meas hf_int ⊢
  refine integrable_prod_seqIter_of_mul_bound hX (fun _ ↦ measurable_rdStep A b_tilde) v₀ k
    hφ_meas.aestronglyMeasurable hf_meas hf_int hg_int fun v x ↦ ?_
  rw [Real.norm_eq_abs]
  calc |⟪rdStep A b_tilde v x - v_hat, u⟫_ℝ|
      ≤ ‖rdStep A b_tilde v x - v_hat‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ (((1 + ‖A‖) * ‖v‖ + (‖v_hat‖ + ‖b_tilde‖)) * g x) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (norm_rdStep_sub_le_mul_g A b_tilde v_hat v x) (norm_nonneg u)
    _ = f v * g x := by dsimp only [f]; ring

/-- One-step full-trajectory singular-vector expectation recurrence over `P` for Random Descent. -/
theorem integral_inner_rdIter_sub_succ_eq {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    {b : EuclideanSpace ℝ (Fin m)} {v_hat : EuclideanSpace ℝ (Fin d)}
    (hb : A.toEuclideanLin v_hat = b)
    {u : EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin m)} {σ μ_eig : ℝ}
    (hAu : A.toEuclideanLin u = σ • w)
    (hATA : (Aᵀ * A).toEuclideanLin u = (σ ^ 2) • u)
    (hMu : (rdPrecondMatrix A μ).toEuclideanLin u = μ_eig • u)
    (r : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∫ ω, ⟪rdIter A (b + r) v₀ X (k + 1) ω - v_hat, u⟫_ℝ ∂P =
      (1 - μ_eig * σ ^ 2) * ∫ ω, ⟪rdIter A (b + r) v₀ X k ω - v_hat, u⟫_ℝ ∂P +
        μ_eig * σ * ⟪r, w⟫_ℝ := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hprod := integrable_prod_inner_rdStep_sub A (b + r) v₀ v_hat u hind hX hM_int k
  have hdis : ∫ ω, ⟪rdIter A (b + r) v₀ X (k + 1) ω - v_hat, u⟫_ℝ ∂P =
      ∫ ω, ∫ x, ⟪rdStep A (b + r) (rdIter A (b + r) v₀ X k ω) x - v_hat, u⟫_ℝ ∂μ ∂P := by
    simp_rw [rdIter_def] at hprod ⊢
    simp_rw [seqIter_succ]
    exact integral_seqIter_step_eq hind hX (fun _ ↦ measurable_rdStep A (b + r)) v₀ k hprod
  rw [hdis]
  simp_rw [integral_inner_rdStep_sub_eq_svd A μ hM_int hb hAu hATA hMu r]
  have hint := integrable_inner_rdIter_sub A (b + r) v₀ v_hat u hind hX hM_int k
  rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]

/-- Singular-vector expectation recurrence: full-trajectory singular-vector expectation identity for
Random Descent with noisy right-hand side `b + r`, exact solution `A v_hat = b`, preconditioner
existence `hM_int`, nonzero singular value `σ ≠ 0`, and eigenvector alignment `(rdPrecondMatrix
A μ).toEuclideanLin u = μ_eig • u`. -/
theorem integral_inner_rdIter_sub_eq {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    {b : EuclideanSpace ℝ (Fin m)} {v_hat : EuclideanSpace ℝ (Fin d)}
    (hb : A.toEuclideanLin v_hat = b)
    {u : EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin m)} {σ μ_eig : ℝ}
    (hAu : A.toEuclideanLin u = σ • w)
    (hATA : (Aᵀ * A).toEuclideanLin u = (σ ^ 2) • u) (hσ : σ ≠ 0)
    (hMu : (rdPrecondMatrix A μ).toEuclideanLin u = μ_eig • u)
    (r : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∫ ω, ⟪rdIter A (b + r) v₀ X k ω - v_hat, u⟫_ℝ ∂P =
      (1 - μ_eig * σ ^ 2) ^ k * ⟪v₀ - v_hat, u⟫_ℝ +
        ((1 - (1 - μ_eig * σ ^ 2) ^ k) / σ) * ⟪r, w⟫_ℝ := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let seq : ℕ → ℝ := fun j ↦ ∫ ω, ⟪rdIter A (b + r) v₀ X j ω - v_hat, u⟫_ℝ ∂P
  have hstep (j : ℕ) : seq (j + 1) = (1 - μ_eig * σ ^ 2) * seq j + μ_eig * σ * ⟪r, w⟫_ℝ :=
    integral_inner_rdIter_sub_succ_eq A μ hind hX hM_int hb hAu hATA hMu r v₀ j
  have h0 : seq 0 = ⟪v₀ - v_hat, u⟫_ℝ := by simp [seq, rdIter_zero]
  simpa only [seq, h0] using svd_affine_recurrence_closed_form seq μ_eig σ ⟪r, w⟫_ℝ hσ hstep k

/-- Nullspace (`σ = 0`) branch: expected singular-mode projection stays invariant at `⟪v₀ - v_hat,
u⟫_ℝ` for all `k : ℕ`. -/
theorem integral_inner_rdIter_sub_eq_of_sigma_eq_zero {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    {b : EuclideanSpace ℝ (Fin m)} {v_hat : EuclideanSpace ℝ (Fin d)}
    (hb : A.toEuclideanLin v_hat = b)
    {u : EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin m)} {σ μ_eig : ℝ}
    (hAu : A.toEuclideanLin u = σ • w) (hATA : (Aᵀ * A).toEuclideanLin u = (σ ^ 2) • u)
    (hσ0 : σ = 0) (hMu : (rdPrecondMatrix A μ).toEuclideanLin u = μ_eig • u)
    (r : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∫ ω, ⟪rdIter A (b + r) v₀ X k ω - v_hat, u⟫_ℝ ∂P = ⟪v₀ - v_hat, u⟫_ℝ := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  induction k with
  | zero => simp [rdIter_zero]
  | succ k ih =>
      rw [integral_inner_rdIter_sub_succ_eq A μ hind hX hM_int hb hAu hATA hMu r v₀ k, hσ0]
      simpa using ih

/-- Specialization to the canonical singular bases from `exists_svd_fin A`, handling both positive
(`0 < σ i`) and zero (`σ i = 0`) singular modes. -/
theorem exists_svd_fin_integral_inner_rdIter_sub_eq {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    {b : EuclideanSpace ℝ (Fin m)} {v_hat : EuclideanSpace ℝ (Fin d)}
    (hb : A.toEuclideanLin v_hat = b)
    (r : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d)) :
    let σ := A.toEuclideanLin.singularValues
    ∃ (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (w : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))),
      (∀ i : Fin d, (Aᵀ * A).toEuclideanLin (u i) = (σ i ^ 2) • u i) ∧
      (∀ (i : Fin d) (j : Fin m) (μ_eig : ℝ), (i : ℕ) = j →
        (rdPrecondMatrix A μ).toEuclideanLin (u i) = μ_eig • u i →
        (0 < σ i → ∀ k : ℕ, ∫ ω, ⟪rdIter A (b + r) v₀ X k ω - v_hat, u i⟫_ℝ ∂P =
          (1 - μ_eig * σ i ^ 2) ^ k * ⟪v₀ - v_hat, u i⟫_ℝ +
            ((1 - (1 - μ_eig * σ i ^ 2) ^ k) / σ i) * ⟪r, w j⟫_ℝ) ∧
        (σ i = 0 → ∀ k : ℕ, ∫ ω, ⟪rdIter A (b + r) v₀ X k ω - v_hat, u i⟫_ℝ ∂P =
          ⟪v₀ - v_hat, u i⟫_ℝ)) := by
  dsimp only
  obtain ⟨u, w, _, _, _, hATA, _, hpair, _, _⟩ := exists_svd_fin A
  exact ⟨u, w, hATA, fun i j μ_eig hij hMu ↦
    ⟨fun hσ k ↦ integral_inner_rdIter_sub_eq A μ hind hX hM_int hb (hpair i j hij).1 (hATA i)
        hσ.ne' hMu r v₀ k,
      fun hσ0 k ↦ integral_inner_rdIter_sub_eq_of_sigma_eq_zero A μ hind hX hM_int hb
        (hpair i j hij).1 (hATA i) hσ0 hMu r v₀ k⟩⟩

/-- Semiconvergence contraction comparison:
when `ω ≤ μ_eig` and `μ_eig * σ ^ 2 ≤ 1`, the singular-mode contraction factor of Random
Descent satisfies `(1 - μ_eig * σ ^ 2) ^ k ≤ (1 - ω * σ ^ 2) ^ k`. -/
theorem one_sub_mul_sq_pow_le_of_le {ω μ_eig σ : ℝ} (hωμ : ω ≤ μ_eig)
    (hμσ : μ_eig * σ ^ 2 ≤ 1) (k : ℕ) :
    (1 - μ_eig * σ ^ 2) ^ k ≤ (1 - ω * σ ^ 2) ^ k := by
  have h1 : 0 ≤ 1 - μ_eig * σ ^ 2 := sub_nonneg.mpr hμσ
  have h2 : 1 - μ_eig * σ ^ 2 ≤ 1 - ω * σ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hωμ (sq_nonneg σ)]
  exact pow_le_pow_left₀ h1 h2 k

/-- Semiconvergence speed comparison:
when `0 ≤ ω ≤ μ_eig`, `μ_eig * σ ^ 2 ≤ 1`, and `0 < σ`, Random Descent has a larger frequency
factor `0 ≤ ω * σ ^ 2 ≤ μ_eig * σ ^ 2`, a smaller initial-error contraction factor
`(1 - μ_eig * σ ^ 2) ^ k ≤ (1 - ω * σ ^ 2) ^ k`, and a larger noise-amplification factor
`(1 - (1 - ω * σ ^ 2) ^ k) / σ ≤ (1 - (1 - μ_eig * σ ^ 2) ^ k) / σ`. -/
theorem semiconvergence_comparison_of_le {ω μ_eig σ : ℝ} (hω0 : 0 ≤ ω) (hωμ : ω ≤ μ_eig)
    (hμσ : μ_eig * σ ^ 2 ≤ 1) (hσ : 0 < σ) (k : ℕ) :
    0 ≤ ω * σ ^ 2 ∧ ω * σ ^ 2 ≤ μ_eig * σ ^ 2 ∧
      (1 - μ_eig * σ ^ 2) ^ k ≤ (1 - ω * σ ^ 2) ^ k ∧
      (1 - (1 - ω * σ ^ 2) ^ k) / σ ≤ (1 - (1 - μ_eig * σ ^ 2) ^ k) / σ := by
  have hpow := one_sub_mul_sq_pow_le_of_le hωμ hμσ k
  refine ⟨mul_nonneg hω0 (sq_nonneg σ), mul_le_mul_of_nonneg_right hωμ (sq_nonneg σ), hpow, ?_⟩
  exact div_le_div_of_nonneg_right (sub_le_sub_left hpow 1) hσ.le

end RandomDescentSingularVector

end Papers.arxiv_2306_01946

end

end
