module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Ataee Tarzanagh, Yingcong Li,
   Christos Thrampoulidis, Samet Oymak, "Transformers as Support Vector Machines",
   arXiv:2308.16898 (v3), https://arxiv.org/abs/2308.16898. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import Papers.arxiv_2308_16898.Defs

import PaperLib.Optimization.FirstOrder.Zoutendijk
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Softmax Jacobian, Attention Risk Gradients, and Smoothness Bounds

Formalization under standard Lean axioms of the softmax Jacobian estimates, exact gradients,
Lipschitz smoothness constants, simplex quadratic reduction bound, and nonconvex gradient descent
convergence properties for single-layer attention empirical risk minimization from Davoud Ataee
Tarzanagh, Yingcong Li, Christos Thrampoulidis, and Samet Oymak, *"Transformers as Support Vector
Machines"* (`arXiv:2308.16898v3`).

## Main declarations

- **Softmax Jacobian and Lipschitz bounds**: `softmaxJacobian`, `softmaxJacobian_def`,
  `softmaxJacobian_apply`, `softmaxJacobian_transpose`, `softmaxJacobian_frobenius_norm_le_one`,
  `norm_toLp_softmaxJacobian_mulVec_le`, `hasFDerivAt_pi_softmaxVec`, `differentiable_softmaxVec`,
  `hasFDerivAt_softmaxVec`, `differentiable_euclideanSoftmaxVec`, `norm_softmaxVec_sub_le`,
  `norm_softmaxJacobian_sub_le`.
- **Exact empirical risk gradients**: `empRiskWGrad`, `empRiskWGrad_def`,
  `hasGradientAt_empRiskW`, `differentiable_empRiskW`, `gradient_empRiskW`,
  `inner_gradient_empRiskW`, `differentiable_empRiskKQ_left`, `differentiable_empRiskKQ_right`,
  `gradient_empRiskKQ_left`, `gradient_empRiskKQ_right`.
- **Gradient Lipschitz constants**: `tokenScoreBound`, `tokenScoreBound_def`,
  `tokenScoreBound_nonneg`, `abs_tokenScore_le_tokenScoreBound`,
  `abs_tokenScore_attnOutput_le_tokenScoreBound`, `lipConstW`, `lipConstW_def`,
  `lipConstW_nonneg`, `norm_gradient_empRiskW_sub_le`, `exists_lipschitz_gradient_empRiskW`,
  `norm_gradient_empRiskKQ_left_sub_le`, `norm_gradient_empRiskKQ_right_sub_le`.
- **Simplex quadratic reduction**: `dotProduct_softmaxJacobian_mulVec`, `simplex_quad_reduce`,
  `lem_q_reduce`, `lem_q_reduce_signed`.
- **Smooth descent and gradient vanishing**: `sub_le_inner_add_half_mul_norm_sq`,
  `descent_step_le_of_lipschitz_gradient`, `empRiskW_gdIterateW_step`,
  `summable_sq_norm_gradient_gdIterateW`, `tendsto_sq_norm_gradient_gdIterateW`,
  `tendsto_gradient_gdIterateW_zero`.

## Source correspondence

- `sections/sa-gd-converge.tex`: Lemma 4 (`\label{lem:lip}`,
  `\eqref{eqn:lip:cons:erm}`: `lipConstW`, `norm_gradient_empRiskW_sub_le`,
  `norm_gradient_empRiskKQ_left_sub_le`, `norm_gradient_empRiskKQ_right_sub_le`).
- `supp/proof_convergence.tex`:
  - `\eqref{grad def}` (`empRiskWGrad`, `gradient_empRiskW`), `\eqref{eqn:der:soft}`
    (`softmaxJacobian`), `\eqref{eqn:sprime:bnorm}` (`softmaxJacobian_frobenius_norm_le_one`),
    `\eqref{eqn:soft:lipcons1}` (`norm_softmaxVec_sub_le`), `\eqref{eqn:soft:lipcons2}`
    (`norm_softmaxJacobian_sub_le`), `\eqref{eqn:obj:lipcons}` (`norm_gradient_empRiskW_sub_le`),
    `\eqref{grad def KQ}` (`gradient_empRiskKQ_left`, `gradient_empRiskKQ_right`), and
    `\eqref{eqn:objqk:lipcons}` (`norm_gradient_empRiskKQ_left_sub_le`,
    `norm_gradient_empRiskKQ_right_sub_le`).
  - Lemma 8 (`\label{lem:q_reduce}`, `supp/proof_convergence.tex:83-121`):
    `simplex_quad_reduce`, `lem_q_reduce`, `lem_q_reduce_signed`.
  - Lemma 9 (`\label{lem:grad:descent}`, `supp/proof_convergence.tex:132-143`):
    `empRiskW_gdIterateW_step`, `summable_sq_norm_gradient_gdIterateW`,
    `tendsto_sq_norm_gradient_gdIterateW`, `tendsto_gradient_gdIterateW_zero`.
  - `\eqref{eqn:grad:prod:p}` (`supp/proof_convergence.tex:162-177`): `inner_gradient_empRiskW`.

## Formalization Notes

1. **Factorized gradient Lipschitz constants (`sections/sa-gd-converge.tex`,
   `\eqref{eqn:lip:cons:erm}`; `supp/proof_convergence.tex`, `\eqref{eqn:objqk:lipcons}`)**:
   Using the spectral ($\ell^2 \to \ell^2$ operator) norm $\|\cdot\|$ (`Matrix.l2OpNorm`),
   Lemma 4 states that $\nabla_K \mathcal{L}(K, Q)$ and $\nabla_Q \mathcal{L}(K, Q)$ have
   Lipschitz constants $L_K = \|Q\| L_W$ and $L_Q = \|K\| L_W$. Because the logit perturbation
   $X_i K (Q - \dot{Q})^\top z_i$ already introduces one factor of $\|K\|$ inside the sum before
   multiplying by the outer factor $\|K\|$ in
   $\nabla_Q \mathcal{L}(K, Q) = (\nabla_W \mathcal{L}(K Q^\top))^\top K$, the true Lipschitz
   constants are quadratic in the fixed factor: $\|Q\|^2 L_W$ for
   $\nabla_K \mathcal{L}(\cdot, Q)$ and $\|K\|^2 L_W$ for $\nabla_Q \mathcal{L}(K, \cdot)$.
   Both `norm_gradient_empRiskKQ_left_sub_le` and `norm_gradient_empRiskKQ_right_sub_le`
   formalize these repaired spectral-norm constants.
-/

@[expose] public section

namespace Papers.arxiv_2308_16898

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Matrix and Vector Norm Helpers -/

section Helpers

private lemma norm_toLp_mulVec_le {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℝ) (x : q → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ := by
  have hcol : Matrix.replicateCol Unit (A *ᵥ x) = A * Matrix.replicateCol Unit x := by
    ext i ⟨⟩
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  calc ‖WithLp.toLp 2 (A *ᵥ x)‖
      = ‖Matrix.replicateCol Unit (A *ᵥ x)‖ := (Matrix.frobenius_norm_replicateCol _).symm
    _ = ‖A * Matrix.replicateCol Unit x‖ := by rw [hcol]
    _ ≤ ‖A‖ * ‖Matrix.replicateCol Unit x‖ := Matrix.frobenius_norm_mul A _
    _ = ‖A‖ * ‖WithLp.toLp 2 x‖ := by rw [Matrix.frobenius_norm_replicateCol]

private lemma norm_toLp_mulVec_le_l2OpNorm {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) (x : q → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ Matrix.l2OpNorm A * ‖WithLp.toLp 2 x‖ := by
  rw [Matrix.l2OpNorm_def]
  have hval : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := q)).trans
      LinearMap.toContinuousLinearMap A) (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_toLp]
  rw [← hval]
  exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := q)).trans
    LinearMap.toContinuousLinearMap A).le_opNorm (WithLp.toLp 2 x)

private lemma frobenius_norm_sq_eq_sum_cols {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) :
    ‖M‖ ^ 2 = ∑ j : q, ‖WithLp.toLp 2 (fun i : p ↦ M i j)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [sq]

private lemma frobenius_norm_mul_l2OpNorm_left {l m n : Type*} [Fintype l] [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    ‖A * B‖ ≤ Matrix.l2OpNorm A * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Matrix.l2OpNorm_nonneg A) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_cols (A * B), frobenius_norm_sq_eq_sum_cols B,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol : (fun i : l ↦ (A * B) i j) = A *ᵥ (fun k : m ↦ B k j) := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_mulVec_le_l2OpNorm A _) 2

private lemma frobenius_norm_mul_l2OpNorm_right {l m n : Type*} [Fintype l] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    ‖A * B‖ ≤ ‖A‖ * Matrix.l2OpNorm B := by
  classical
  calc ‖A * B‖ = ‖(A * B)ᵀ‖ := (Matrix.frobenius_norm_transpose (A * B)).symm
    _ = ‖Bᵀ * Aᵀ‖ := by rw [Matrix.transpose_mul]
    _ ≤ Matrix.l2OpNorm Bᵀ * ‖Aᵀ‖ := frobenius_norm_mul_l2OpNorm_left Bᵀ Aᵀ
    _ = ‖A‖ * Matrix.l2OpNorm B := by
      rw [Matrix.l2OpNorm_transpose, Matrix.frobenius_norm_transpose, mul_comm]

private lemma norm_vecMulVec {p q : Type*} [Fintype p] [Fintype q] (u : p → ℝ) (w : q → ℝ) :
    ‖Matrix.vecMulVec u w‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_toLp_smul_le {p : Type*} [Fintype p] (c : ℝ) (u : p → ℝ) :
    ‖WithLp.toLp 2 (c • u)‖ = |c| * ‖WithLp.toLp 2 u‖ := by
  change ‖c • WithLp.toLp 2 u‖ = |c| * ‖WithLp.toLp 2 u‖
  rw [norm_smul, Real.norm_eq_abs]

private lemma dotProduct_transpose_mulVec {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℝ) (w : p → ℝ) (x : q → ℝ) :
    (Aᵀ *ᵥ w) ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma score_eq_dotProduct_softmaxVec {T d : ℕ} (v : Fin d → ℝ) (y : ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    y * (v ⬝ᵥ attnOutput X W z) = (y • (X *ᵥ v)) ⬝ᵥ softmaxVec (attnLogits X W z) := by
  rw [attnOutput_def, attnProbs_def, dotProduct_comm v, ← dotProduct_transpose_mulVec,
    Matrix.transpose_transpose, smul_dotProduct, smul_eq_mul]

private lemma frobenius_inner_mul_transpose_right {d m : ℕ}
    (G : Matrix (Fin d) (Fin d) ℝ) (H Q : Matrix (Fin d) (Fin m) ℝ) :
    ⟪G, H * Qᵀ⟫_ℝ = ⟪G * Q, H⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobenius_inner_mul_transpose_left {d m : ℕ}
    (G : Matrix (Fin d) (Fin d) ℝ) (K H : Matrix (Fin d) (Fin m) ℝ) :
    ⟪G, K * Hᵀ⟫_ℝ = ⟪Gᵀ * K, H⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasGradientAt_of_hasFDerivAt_frobenius {p q : Type*} [Fintype p] [Fintype q]
    {f : Matrix p q ℝ → ℝ} {L : Matrix p q ℝ →L[ℝ] ℝ} {G x : Matrix p q ℝ}
    (hf : HasFDerivAt f L x) (hL : ∀ H : Matrix p q ℝ, L H = ⟪G, H⟫_ℝ) :
    HasGradientAt f G x := by
  rw [hasGradientAt_iff_isLittleO]
  have h1 := hasFDerivAt_iff_isLittleO.mp hf
  have hfun : (fun x' : Matrix p q ℝ ↦ f x' - f x - ⟪G, x' - x⟫_ℝ) =
      (fun x' : Matrix p q ℝ ↦ f x' - f x - L (x' - x)) := by
    ext x'; rw [hL]
  rwa [hfun]

end Helpers

/-! ### 1. Softmax Jacobian and Lipschitz Estimates -/

section SoftmaxJacobian

/-- Jacobian matrix $S'(h) = \mathrm{diag}(\mathbb{S}(h)) - \mathbb{S}(h)\mathbb{S}(h)^\top
\in \mathbb{R}^{T \times T}$ of the softmax map $h \mapsto \mathbb{S}(h)$. -/
noncomputable def softmaxJacobian {T : ℕ} (h : Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.diagonal (softmaxVec h) - Matrix.vecMulVec (softmaxVec h) (softmaxVec h)

lemma softmaxJacobian_def {T : ℕ} (h : Fin T → ℝ) :
    softmaxJacobian h =
      Matrix.diagonal (softmaxVec h) - Matrix.vecMulVec (softmaxVec h) (softmaxVec h) := rfl

@[simp, grind =]
lemma softmaxJacobian_apply {T : ℕ} (h : Fin T → ℝ) (t τ : Fin T) :
    softmaxJacobian h t τ =
      (if t = τ then softmaxVec h t else 0) - softmaxVec h t * softmaxVec h τ := by
  simp [softmaxJacobian_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- Symmetry of the softmax Jacobian matrix `softmaxJacobian h`. -/
theorem softmaxJacobian_transpose {T : ℕ} (h : Fin T → ℝ) :
    (softmaxJacobian h)ᵀ = softmaxJacobian h := by
  ext t τ
  by_cases hEq : t = τ
  · subst hEq; simp
  · simp [hEq, Ne.symm hEq, mul_comm]

private lemma norm_toLp_softmaxVec_le_one {T : ℕ} (hT : 0 < T) (h : Fin T → ℝ) :
    ‖WithLp.toLp 2 (softmaxVec h)‖ ≤ 1 := by
  refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  calc ∑ t : Fin T, softmaxVec h t * softmaxVec h t
      ≤ ∑ t : Fin T, softmaxVec h t := Finset.sum_le_sum fun t _ ↦
        mul_le_of_le_one_left (softmaxVec_nonneg h t) (softmaxVec_le_one h t)
    _ = 1 := sum_softmaxVec h hT

/-- The Frobenius norm of the softmax Jacobian is at most `1`: `‖softmaxJacobian h‖ ≤ 1`. -/
theorem softmaxJacobian_frobenius_norm_le_one {T : ℕ} (hT : 0 < T) (h : Fin T → ℝ) :
    ‖softmaxJacobian h‖ ≤ 1 := by
  let s : Fin T → ℝ := softmaxVec h
  have hs_nonneg : ∀ t : Fin T, 0 ≤ s t := softmaxVec_nonneg h
  have hs_le_one : ∀ t : Fin T, s t ≤ 1 := softmaxVec_le_one h
  have hs_sum : ∑ t : Fin T, s t = 1 := sum_softmaxVec h hT
  have hsq : ‖softmaxJacobian h‖ ^ 2 =
      ∑ t : Fin T, s t ^ 2 - 2 * ∑ t : Fin T, s t ^ 3 + (∑ t : Fin T, s t ^ 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hrow (t : Fin T) :
        ∑ τ : Fin T, softmaxJacobian h t τ * softmaxJacobian h t τ =
          (s t ^ 2 - 2 * s t ^ 3) + s t ^ 2 * ∑ τ : Fin T, s τ ^ 2 := by
      have hterm (τ : Fin T) :
          softmaxJacobian h t τ * softmaxJacobian h t τ =
            (if τ = t then s t ^ 2 - 2 * s t ^ 3 else 0) + s t ^ 2 * s τ ^ 2 := by
        by_cases hτ : τ = t
        · subst hτ; simp [s]; ring
        · have htτ : t ≠ τ := Ne.symm hτ
          simp [s, hτ, htτ]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.mul_sum]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sq (∑ t : Fin T, s t ^ 2)]
  have hcheb : (∑ t : Fin T, s t ^ 2) ^ 2 ≤ ∑ t : Fin T, s t ^ 3 := by
    have hnonneg : 0 ≤ ∑ t : Fin T, ∑ τ : Fin T, s t * s τ * (s t - s τ) ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun τ _ ↦
        mul_nonneg (mul_nonneg (hs_nonneg t) (hs_nonneg τ)) (sq_nonneg _)
    have hid : ∑ t : Fin T, ∑ τ : Fin T, s t * s τ * (s t - s τ) ^ 2 =
        2 * (∑ t : Fin T, s t ^ 3) - 2 * (∑ t : Fin T, s t ^ 2) ^ 2 := by
      have hexp (t τ : Fin T) :
          s t * s τ * (s t - s τ) ^ 2 =
            s t ^ 3 * s τ - 2 * (s t ^ 2 * s τ ^ 2) + s t * s τ ^ 3 := by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hs_sum, mul_one, one_mul, sq (∑ t : Fin T, s t ^ 2)]
      ring
    linarith
  have hle1 : ‖softmaxJacobian h‖ ^ 2 ≤ 1 := by
    have h1 : ∑ t : Fin T, s t ^ 2 - ∑ t : Fin T, s t ^ 3 ≤ ∑ t : Fin T, s t * (1 - s t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hst : s t ^ 2 ≤ s t := by nlinarith [hs_nonneg t, hs_le_one t]
      have hsub : 0 ≤ 1 - s t := sub_nonneg.mpr (hs_le_one t)
      nlinarith
    have h2 : ∑ t : Fin T, s t * (1 - s t) = 1 - ∑ t : Fin T, s t ^ 2 := by
      have hterm (t : Fin T) : s t * (1 - s t) = s t - s t ^ 2 := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, hs_sum]
    have h3 : 0 ≤ ∑ t : Fin T, s t ^ 2 := Finset.sum_nonneg fun t _ ↦ sq_nonneg (s t)
    linarith
  nlinarith [norm_nonneg (softmaxJacobian h)]

/-- Operator bound `‖WithLp.toLp 2 (softmaxJacobian h *ᵥ u)‖ ≤ ‖WithLp.toLp 2 u‖`. -/
theorem norm_toLp_softmaxJacobian_mulVec_le {T : ℕ} (hT : 0 < T) (h u : Fin T → ℝ) :
    ‖WithLp.toLp 2 (softmaxJacobian h *ᵥ u)‖ ≤ ‖WithLp.toLp 2 u‖ :=
  (norm_toLp_mulVec_le (softmaxJacobian h) u).trans
    (mul_le_of_le_one_left (norm_nonneg _) (softmaxJacobian_frobenius_norm_le_one hT h))

/-- Fréchet derivative of `softmaxVec` on `Fin T → ℝ`. -/
theorem hasFDerivAt_pi_softmaxVec {T : ℕ} (u : Fin T → ℝ) :
    HasFDerivAt softmaxVec (softmaxJacobian u).mulVecLin.toContinuousLinearMap u := by
  by_cases hT : 0 < T
  · let p : Fin T → (Fin T → ℝ) →L[ℝ] ℝ :=
      fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ ℝ) j
    let S : (Fin T → ℝ) → ℝ := fun w ↦ ∑ j : Fin T, Real.exp (w j)
    let S' : (Fin T → ℝ) →L[ℝ] ℝ := ∑ j ∈ Finset.univ, Real.exp (u j) • p j
    have hexp (j : Fin T) :
        HasFDerivAt (fun w : Fin T → ℝ ↦ Real.exp (w j)) (Real.exp (u j) • p j) u :=
      (p j).hasFDerivAt.exp
    have hS : HasFDerivAt S S' u := by
      have hsum_exp : HasFDerivAt (∑ j ∈ Finset.univ, fun w : Fin T → ℝ ↦ Real.exp (w j)) S' u :=
        HasFDerivAt.sum fun j _ ↦ hexp j
      have hSeq : (∑ j ∈ Finset.univ, fun w : Fin T → ℝ ↦ Real.exp (w j)) = S := by
        ext w; simp [S]
      rwa [hSeq] at hsum_exp
    have hS_ne : S u ≠ 0 :=
      (Finset.sum_exp_pos (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩) u).ne'
    have hinv : HasFDerivAt (fun w : Fin T → ℝ ↦ (S w)⁻¹) (-(S u ^ 2)⁻¹ • S') u :=
      (hasDerivAt_inv hS_ne).comp_hasFDerivAt u hS
    have hcoord (t : Fin T) :
        HasFDerivAt (fun w : Fin T → ℝ ↦ softmaxVec w t)
          (Real.exp (u t) • (-(S u ^ 2)⁻¹ • S') + (S u)⁻¹ • (Real.exp (u t) • p t)) u := by
      have hmul := (hexp t).mul hinv
      have hmul_eq : ((fun w : Fin T → ℝ ↦ Real.exp (w t)) * fun w ↦ (S w)⁻¹) =
          fun w ↦ softmaxVec w t := by
        ext w; simp [softmaxVec_apply, div_eq_mul_inv, S]
      rwa [hmul_eq] at hmul
    refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
    ext v t
    simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, sum_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, softmaxJacobian_apply,
      softmaxVec_apply, smul_eq_mul, p, S, S']
    simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hfactor :
        (∑ x : Fin T, (Real.exp (u t) / ∑ j : Fin T, Real.exp (u j)) *
          (Real.exp (u x) / ∑ j : Fin T, Real.exp (u j)) * v x) =
        (Real.exp (u t) * ((∑ j : Fin T, Real.exp (u j)) ^ 2)⁻¹) *
          ∑ x : Fin T, Real.exp (u x) * v x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [div_eq_mul_inv, sq, mul_inv]
      ring
    rw [hfactor, div_eq_mul_inv]
    ring
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst hT0
    have hfun : softmaxVec = fun _ : Fin 0 → ℝ ↦ (0 : Fin 0 → ℝ) := by
      ext w t; exact Fin.elim0 t
    have hlin : (softmaxJacobian u).mulVecLin.toContinuousLinearMap = 0 := by
      ext v t; exact Fin.elim0 t
    rw [hfun, hlin]
    exact hasFDerivAt_const (0 : Fin 0 → ℝ) u

/-- `softmaxVec` is Fréchet differentiable everywhere on `Fin T → ℝ`. -/
theorem differentiable_softmaxVec {T : ℕ} : Differentiable ℝ (softmaxVec (T := T)) :=
  fun u ↦ (hasFDerivAt_pi_softmaxVec u).differentiableAt

/-- Fréchet derivative of `softmaxVec` on `EuclideanSpace ℝ (Fin T)`. -/
theorem hasFDerivAt_softmaxVec {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) ↦ WithLp.toLp 2 (softmaxVec x.ofLp))
      (Matrix.toEuclideanLin (softmaxJacobian x.ofLp)).toContinuousLinearMap x := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T ↦ ℝ)
  have hcomp := e.symm.hasFDerivAt.comp x
    ((hasFDerivAt_pi_softmaxVec (e x)).comp x e.hasFDerivAt)
  refine hcomp.congr_fderiv ?_
  ext v
  rfl

/-- `softmaxVec` lifted to `EuclideanSpace ℝ (Fin T)` is Fréchet differentiable everywhere. -/
theorem differentiable_euclideanSoftmaxVec {T : ℕ} :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin T) ↦ WithLp.toLp 2 (softmaxVec x.ofLp)) :=
  fun x ↦ (hasFDerivAt_softmaxVec x).differentiableAt

/-- `1`-Lipschitz continuity of `softmaxVec` in the Euclidean `ℓ²` norm. -/
theorem norm_softmaxVec_sub_le {T : ℕ} (hT : 0 < T) (h₁ h₂ : Fin T → ℝ) :
    ‖WithLp.toLp 2 (softmaxVec h₁ - softmaxVec h₂)‖ ≤ ‖WithLp.toLp 2 (h₁ - h₂)‖ := by
  let F : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) :=
    fun x ↦ WithLp.toLp 2 (softmaxVec x.ofLp)
  have hbound : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin T))), ‖fderiv ℝ F x‖ ≤ 1 := by
    intro x _
    rw [(hasFDerivAt_softmaxVec x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    exact norm_toLp_softmaxJacobian_mulVec_le hT x.ofLp v.ofLp
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hasFDerivAt_softmaxVec x).differentiableAt) hbound convex_univ
    (Set.mem_univ (WithLp.toLp 2 h₂)) (Set.mem_univ (WithLp.toLp 2 h₁))
  dsimp only [F] at hmvt
  rw [one_mul] at hmvt
  exact hmvt

/-- `3`-Lipschitz continuity of `softmaxJacobian` from Euclidean `ℓ²` to Frobenius norm. -/
theorem norm_softmaxJacobian_sub_le {T : ℕ} (hT : 0 < T) (h₁ h₂ : Fin T → ℝ) :
    ‖softmaxJacobian h₁ - softmaxJacobian h₂‖ ≤ 3 * ‖WithLp.toLp 2 (h₁ - h₂)‖ := by
  let s₁ := softmaxVec h₁
  let s₂ := softmaxVec h₂
  have hsplit : softmaxJacobian h₁ - softmaxJacobian h₂ =
      Matrix.diagonal (s₁ - s₂) - Matrix.vecMulVec (s₁ - s₂) s₁ -
        Matrix.vecMulVec s₂ (s₁ - s₂) := by
    ext t τ
    by_cases hEq : t = τ
    · subst hEq; simp [s₁, s₂, Matrix.vecMulVec_apply, Pi.sub_apply]; ring
    · simp [s₁, s₂, hEq, Matrix.vecMulVec_apply, Pi.sub_apply]; ring
  have h1 : ‖Matrix.diagonal (s₁ - s₂)‖ = ‖WithLp.toLp 2 (s₁ - s₂)‖ :=
    Matrix.frobenius_norm_diagonal (s₁ - s₂)
  have h2 : ‖Matrix.vecMulVec (s₁ - s₂) s₁‖ ≤ ‖WithLp.toLp 2 (s₁ - s₂)‖ := by
    rw [norm_vecMulVec]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_toLp_softmaxVec_le_one hT h₁)
  have h3 : ‖Matrix.vecMulVec s₂ (s₁ - s₂)‖ ≤ ‖WithLp.toLp 2 (s₁ - s₂)‖ := by
    rw [norm_vecMulVec]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_toLp_softmaxVec_le_one hT h₂)
  have htri : ‖softmaxJacobian h₁ - softmaxJacobian h₂‖ ≤
      ‖Matrix.diagonal (s₁ - s₂)‖ + ‖Matrix.vecMulVec (s₁ - s₂) s₁‖ +
        ‖Matrix.vecMulVec s₂ (s₁ - s₂)‖ := by
    rw [hsplit]
    calc ‖Matrix.diagonal (s₁ - s₂) - Matrix.vecMulVec (s₁ - s₂) s₁ -
            Matrix.vecMulVec s₂ (s₁ - s₂)‖
        ≤ ‖Matrix.diagonal (s₁ - s₂) - Matrix.vecMulVec (s₁ - s₂) s₁‖ +
            ‖Matrix.vecMulVec s₂ (s₁ - s₂)‖ := norm_sub_le _ _
      _ ≤ ‖Matrix.diagonal (s₁ - s₂)‖ + ‖Matrix.vecMulVec (s₁ - s₂) s₁‖ +
            ‖Matrix.vecMulVec s₂ (s₁ - s₂)‖ :=
          add_le_add_left (norm_sub_le _ _) _
  have hlip := norm_softmaxVec_sub_le hT h₁ h₂
  linarith

end SoftmaxJacobian

/-! ### 2. Exact Gradients of `empRiskW` and `empRiskKQ` -/

section RiskGradients

/-- Exact Frobenius gradient $\nabla \mathcal{L}(W)$ of `empRiskW ℓ v Y X z` at `W`. -/
noncomputable def empRiskWGrad {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / (n : ℝ)) • ∑ i : Fin n,
    deriv ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W (z i))) •
      Matrix.vecMulVec
        ((X i)ᵀ *ᵥ (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v))))
        (z i)

lemma empRiskWGrad_def {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (W : Matrix (Fin d) (Fin d) ℝ) :
    empRiskWGrad ℓ v Y X z W =
      (1 / (n : ℝ)) • ∑ i : Fin n,
        deriv ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W (z i))) •
          Matrix.vecMulVec
            ((X i)ᵀ *ᵥ (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v))))
            (z i) := rfl

private lemma inner_empRiskWGrad {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (W V : Matrix (Fin d) (Fin d) ℝ) :
    ⟪empRiskWGrad ℓ v Y X z W, V⟫_ℝ =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))) *
          ((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ
            (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v)))) := by
  rw [empRiskWGrad_def, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, sum_inner]
  refine congrArg ((1 / (n : ℝ)) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
    ← dotProduct_mulVec_eq_frobenius_inner, dotProduct_transpose_mulVec]
  rfl

private noncomputable def empRiskWFDeriv {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  (1 / (n : ℝ)) • ∑ i : Fin n,
    deriv ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W (z i))) •
      ((LinearMap.toContinuousLinearMap
          { toFun := fun s : Fin T → ℝ ↦ (Y i • (X i *ᵥ v)) ⬝ᵥ s
            map_add' := fun s₁ s₂ ↦ dotProduct_add _ _ _
            map_smul' := fun c s ↦ by simp [dotProduct_smul] }).comp
        ((softmaxJacobian (attnLogits (X i) W (z i))).mulVecLin.toContinuousLinearMap.comp
          (LinearMap.toContinuousLinearMap
            { toFun := fun W' : Matrix (Fin d) (Fin d) ℝ ↦ attnLogits (X i) W' (z i)
              map_add' := fun W₁ W₂ ↦ by
                simp [attnLogits_def, Matrix.add_mulVec, Matrix.mulVec_add]
              map_smul' := fun c W' ↦ by
                simp [attnLogits_def, Matrix.smul_mulVec, Matrix.mulVec_smul] })))

private lemma empRiskWFDeriv_apply {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (W V : Matrix (Fin d) (Fin d) ℝ) :
    empRiskWFDeriv ℓ v Y X z W V = ⟪empRiskWGrad ℓ v Y X z W, V⟫_ℝ := by
  rw [inner_empRiskWGrad]
  simp only [empRiskWFDeriv, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, smul_eq_mul,
    tokenScore_apply, LinearMap.coe_mk, AddHom.coe_mk, attnLogits_def]
  refine congrArg ((1 / (n : ℝ)) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 1
  rw [dotProduct_comm (Y i • (X i *ᵥ v))]
  conv_lhs => rw [← softmaxJacobian_transpose (X i *ᵥ W *ᵥ z i)]
  exact (dotProduct_transpose_mulVec _ _ _).trans (dotProduct_comm _ _)

private lemma hasFDerivAt_empRiskW {n T d : ℕ} {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ)
    (v : Fin d → ℝ) (Y : Fin n → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (W : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt (empRiskW ℓ v Y X z) (empRiskWFDeriv ℓ v Y X z W) W := by
  have hterm (i : Fin n) :
      HasFDerivAt (fun W' : Matrix (Fin d) (Fin d) ℝ ↦ ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W' (z i))))
        (deriv ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W (z i))) •
          ((LinearMap.toContinuousLinearMap
              { toFun := fun s : Fin T → ℝ ↦ (Y i • (X i *ᵥ v)) ⬝ᵥ s
                map_add' := fun s₁ s₂ ↦ dotProduct_add _ _ _
                map_smul' := fun c s ↦ by simp [dotProduct_smul] }).comp
            ((softmaxJacobian (attnLogits (X i) W (z i))).mulVecLin.toContinuousLinearMap.comp
              (LinearMap.toContinuousLinearMap
                { toFun := fun W' : Matrix (Fin d) (Fin d) ℝ ↦ attnLogits (X i) W' (z i)
                  map_add' := fun W₁ W₂ ↦ by
                    simp [attnLogits_def, Matrix.add_mulVec, Matrix.mulVec_add]
                  map_smul' := fun c W' ↦ by
                    simp [attnLogits_def, Matrix.smul_mulVec, Matrix.mulVec_smul] })))) W := by
    let logitsLin : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin T → ℝ) :=
      { toFun := fun W' ↦ attnLogits (X i) W' (z i)
        map_add' := fun W₁ W₂ ↦ by simp [attnLogits_def, Matrix.add_mulVec, Matrix.mulVec_add]
        map_smul' := fun c W' ↦ by simp [attnLogits_def, Matrix.smul_mulVec, Matrix.mulVec_smul] }
    let scoreLin : (Fin T → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun s ↦ (Y i • (X i *ᵥ v)) ⬝ᵥ s
        map_add' := fun s₁ s₂ ↦ dotProduct_add _ _ _
        map_smul' := fun c s ↦ by simp [dotProduct_smul] }
    have h1 : HasFDerivAt (fun W' ↦ attnLogits (X i) W' (z i))
        logitsLin.toContinuousLinearMap W := logitsLin.toContinuousLinearMap.hasFDerivAt
    have h2 : HasFDerivAt (fun W' ↦ softmaxVec (attnLogits (X i) W' (z i)))
        ((softmaxJacobian (attnLogits (X i) W (z i))).mulVecLin.toContinuousLinearMap.comp
          logitsLin.toContinuousLinearMap) W :=
      (hasFDerivAt_pi_softmaxVec (attnLogits (X i) W (z i))).comp W h1
    have h3 : HasFDerivAt (fun W' ↦ (Y i • (X i *ᵥ v)) ⬝ᵥ softmaxVec (attnLogits (X i) W' (z i)))
        (scoreLin.toContinuousLinearMap.comp
          ((softmaxJacobian (attnLogits (X i) W (z i))).mulVecLin.toContinuousLinearMap.comp
            logitsLin.toContinuousLinearMap)) W :=
      scoreLin.toContinuousLinearMap.hasFDerivAt.comp W h2
    have h4 := (hℓ (Y i * (v ⬝ᵥ attnOutput (X i) W (z i)))).hasDerivAt.comp_hasFDerivAt_of_eq W
      h3 (score_eq_dotProduct_softmaxVec v (Y i) (X i) W (z i))
    have hfun : (ℓ ∘ fun W' : Matrix (Fin d) (Fin d) ℝ ↦
        (Y i • (X i *ᵥ v)) ⬝ᵥ softmaxVec (attnLogits (X i) W' (z i))) =
        fun W' ↦ ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W' (z i))) := by
      ext W'; exact congrArg ℓ (score_eq_dotProduct_softmaxVec v (Y i) (X i) W' (z i)).symm
    rwa [hfun] at h4
  have hsum0 :
      HasFDerivAt
        (∑ i ∈ Finset.univ,
          fun W' : Matrix (Fin d) (Fin d) ℝ ↦ ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W' (z i))))
        (∑ i ∈ Finset.univ,
          deriv ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W (z i))) •
            ((LinearMap.toContinuousLinearMap
                { toFun := fun s : Fin T → ℝ ↦ (Y i • (X i *ᵥ v)) ⬝ᵥ s
                  map_add' := fun s₁ s₂ ↦ dotProduct_add _ _ _
                  map_smul' := fun c s ↦ by simp [dotProduct_smul] }).comp
              ((softmaxJacobian (attnLogits (X i) W (z i))).mulVecLin.toContinuousLinearMap.comp
                (LinearMap.toContinuousLinearMap
                  { toFun := fun W' : Matrix (Fin d) (Fin d) ℝ ↦ attnLogits (X i) W' (z i)
                    map_add' := fun W₁ W₂ ↦ by
                      simp [attnLogits_def, Matrix.add_mulVec, Matrix.mulVec_add]
                    map_smul' := fun c W' ↦ by
                      simp [attnLogits_def, Matrix.smul_mulVec, Matrix.mulVec_smul] })))) W :=
    HasFDerivAt.sum fun i _ ↦ hterm i
  have hsum := hsum0.const_smul (1 / (n : ℝ))
  have hsum_fn :
      ((1 / (n : ℝ)) • ∑ i ∈ Finset.univ,
        fun W' : Matrix (Fin d) (Fin d) ℝ ↦ ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W' (z i)))) =
      empRiskW ℓ v Y X z := by
    ext W'
    simp [empRiskW_def, empRiskGen_def]
  rw [hsum_fn] at hsum
  exact hsum

/-- `empRiskW ℓ v Y X z` has Frobenius gradient `empRiskWGrad ℓ v Y X z W` at every `W`. -/
theorem hasGradientAt_empRiskW {n T d : ℕ} {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} (W : Matrix (Fin d) (Fin d) ℝ) :
    HasGradientAt (empRiskW ℓ v Y X z) (empRiskWGrad ℓ v Y X z W) W :=
  hasGradientAt_of_hasFDerivAt_frobenius (hasFDerivAt_empRiskW hℓ v Y X z W)
    (empRiskWFDeriv_apply ℓ v Y X z W)

/-- `empRiskW ℓ v Y X z` is Fréchet differentiable everywhere when `ℓ` is differentiable. -/
theorem differentiable_empRiskW {n T d : ℕ} {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} : Differentiable ℝ (empRiskW ℓ v Y X z) :=
  fun W ↦ (hasFDerivAt_empRiskW hℓ v Y X z W).differentiableAt

/-- Exact Frobenius gradient of `empRiskW ℓ v Y X z`. -/
theorem gradient_empRiskW {n T d : ℕ} {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} (W : Matrix (Fin d) (Fin d) ℝ) :
    gradient (empRiskW ℓ v Y X z) W = empRiskWGrad ℓ v Y X z W :=
  (hasGradientAt_empRiskW hℓ W).gradient

/-- Frobenius inner product of `gradient (empRiskW ℓ v Y X z) W` with a test matrix `V`. -/
theorem inner_gradient_empRiskW {n T d : ℕ} {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} (W V : Matrix (Fin d) (Fin d) ℝ) :
    ⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))) *
          ((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ
            (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v)))) := by
  rw [gradient_empRiskW hℓ W]
  exact inner_empRiskWGrad ℓ v Y X z W V

private lemma hasGradientAt_empRiskKQ_left {n T d m : ℕ} {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} (K Q : Matrix (Fin d) (Fin m) ℝ) :
    HasGradientAt (fun K' ↦ empRiskKQ ℓ v Y X z K' Q)
      (gradient (empRiskW ℓ v Y X z) (K * Qᵀ) * Q) K := by
  let mulQ : Matrix (Fin d) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun K' ↦ K' * Qᵀ
      map_add' := fun K₁ K₂ ↦ Matrix.add_mul K₁ K₂ Qᵀ
      map_smul' := fun c K' ↦ Matrix.smul_mul c K' Qᵀ }
  have hcomp : HasFDerivAt (fun K' ↦ empRiskKQ ℓ v Y X z K' Q)
      ((empRiskWFDeriv ℓ v Y X z (K * Qᵀ)).comp mulQ.toContinuousLinearMap) K :=
    (hasFDerivAt_empRiskW hℓ v Y X z (K * Qᵀ)).comp K mulQ.toContinuousLinearMap.hasFDerivAt
  refine hasGradientAt_of_hasFDerivAt_frobenius hcomp fun H ↦ ?_
  rw [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    empRiskWFDeriv_apply, ← gradient_empRiskW hℓ (K * Qᵀ)]
  exact frobenius_inner_mul_transpose_right _ H Q

/-- `K' ↦ empRiskKQ ℓ v Y X z K' Q` is Fréchet differentiable everywhere. -/
theorem differentiable_empRiskKQ_left {n T d m : ℕ} {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} (Q : Matrix (Fin d) (Fin m) ℝ) :
    Differentiable ℝ (fun K' ↦ empRiskKQ ℓ v Y X z K' Q) := by
  intro K
  let mulQ : Matrix (Fin d) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun K' ↦ K' * Qᵀ
      map_add' := fun K₁ K₂ ↦ Matrix.add_mul K₁ K₂ Qᵀ
      map_smul' := fun c K' ↦ Matrix.smul_mul c K' Qᵀ }
  exact ((hasFDerivAt_empRiskW hℓ v Y X z (K * Qᵀ)).comp K
    mulQ.toContinuousLinearMap.hasFDerivAt).differentiableAt

/-- Partial Frobenius gradient of `empRiskKQ ℓ v Y X z` with respect to `K`. -/
theorem gradient_empRiskKQ_left {n T d m : ℕ} {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} (K Q : Matrix (Fin d) (Fin m) ℝ) :
    gradient (fun K' ↦ empRiskKQ ℓ v Y X z K' Q) K =
      gradient (empRiskW ℓ v Y X z) (K * Qᵀ) * Q :=
  (hasGradientAt_empRiskKQ_left hℓ K Q).gradient

private lemma hasGradientAt_empRiskKQ_right {n T d m : ℕ} {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} (K Q : Matrix (Fin d) (Fin m) ℝ) :
    HasGradientAt (fun Q' ↦ empRiskKQ ℓ v Y X z K Q')
      ((gradient (empRiskW ℓ v Y X z) (K * Qᵀ))ᵀ * K) Q := by
  let mulK : Matrix (Fin d) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun Q' ↦ K * Q'ᵀ
      map_add' := fun Q₁ Q₂ ↦ by rw [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun c Q' ↦ by rw [Matrix.transpose_smul, Matrix.mul_smul, RingHom.id_apply] }
  have hcomp : HasFDerivAt (fun Q' ↦ empRiskKQ ℓ v Y X z K Q')
      ((empRiskWFDeriv ℓ v Y X z (K * Qᵀ)).comp mulK.toContinuousLinearMap) Q :=
    (hasFDerivAt_empRiskW hℓ v Y X z (K * Qᵀ)).comp Q mulK.toContinuousLinearMap.hasFDerivAt
  refine hasGradientAt_of_hasFDerivAt_frobenius hcomp fun H ↦ ?_
  rw [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    empRiskWFDeriv_apply, ← gradient_empRiskW hℓ (K * Qᵀ)]
  exact frobenius_inner_mul_transpose_left _ K H

/-- `Q' ↦ empRiskKQ ℓ v Y X z K Q'` is Fréchet differentiable everywhere. -/
theorem differentiable_empRiskKQ_right {n T d m : ℕ} {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} (K : Matrix (Fin d) (Fin m) ℝ) :
    Differentiable ℝ (fun Q' ↦ empRiskKQ ℓ v Y X z K Q') := by
  intro Q
  let mulK : Matrix (Fin d) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun Q' ↦ K * Q'ᵀ
      map_add' := fun Q₁ Q₂ ↦ by rw [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun c Q' ↦ by rw [Matrix.transpose_smul, Matrix.mul_smul, RingHom.id_apply] }
  exact ((hasFDerivAt_empRiskW hℓ v Y X z (K * Qᵀ)).comp Q
    mulK.toContinuousLinearMap.hasFDerivAt).differentiableAt

/-- Partial Frobenius gradient of `empRiskKQ ℓ v Y X z` with respect to `Q`. -/
theorem gradient_empRiskKQ_right {n T d m : ℕ} {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} (K Q : Matrix (Fin d) (Fin m) ℝ) :
    gradient (fun Q' ↦ empRiskKQ ℓ v Y X z K Q') Q =
      (gradient (empRiskW ℓ v Y X z) (K * Qᵀ))ᵀ * K :=
  (hasGradientAt_empRiskKQ_right hℓ K Q).gradient

end RiskGradients

/-! ### 3. Gradient Lipschitz Constants for `empRiskW` and `empRiskKQ` -/

section GradientLipschitz

/-- Uniform bound $R_\gamma = \sum_{i=1}^n \sum_{t=1}^T |\gamma_{it}|$ on token score
magnitudes across all sequences and tokens. -/
noncomputable def tokenScoreBound {n T d : ℕ} (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ t : Fin T, |tokenScore v (Y i) (X i t)|

lemma tokenScoreBound_def {n T d : ℕ} (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) :
    tokenScoreBound v Y X = ∑ i : Fin n, ∑ t : Fin T, |tokenScore v (Y i) (X i t)| := rfl

/-- `tokenScoreBound` is always nonnegative. -/
theorem tokenScoreBound_nonneg {n T d : ℕ} (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) : 0 ≤ tokenScoreBound v Y X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Every individual token score magnitude is bounded by `tokenScoreBound v Y X`. -/
theorem abs_tokenScore_le_tokenScoreBound {n T d : ℕ} (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (i : Fin n) (t : Fin T) :
    |tokenScore v (Y i) (X i t)| ≤ tokenScoreBound v Y X := by
  have h1 : |tokenScore v (Y i) (X i t)| ≤ ∑ τ : Fin T, |tokenScore v (Y i) (X i τ)| :=
    Finset.single_le_sum (f := fun τ ↦ |tokenScore v (Y i) (X i τ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
  have h2 : ∑ τ : Fin T, |tokenScore v (Y i) (X i τ)| ≤ tokenScoreBound v Y X :=
    Finset.single_le_sum (f := fun j ↦ ∑ τ : Fin T, |tokenScore v (Y j) (X j τ)|)
      (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

/-- Every attention-weighted token score lies in `Set.Icc (-tokenScoreBound v Y X)
(tokenScoreBound v Y X)`. -/
theorem abs_tokenScore_attnOutput_le_tokenScoreBound {n T d : ℕ} (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (i : Fin n)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    |tokenScore v (Y i) (attnOutput (X i) W (z i))| ≤ tokenScoreBound v Y X := by
  rw [tokenScore_attnOutput_eq_sum]
  have hsum_le : ∑ t : Fin T, attnProbs (X i) W (z i) t ≤ 1 := by
    by_cases hT : 0 < T
    · exact (sum_attnProbs (X i) W (z i) hT).le
    · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
      subst hT0; simp
  calc |∑ t : Fin T, attnProbs (X i) W (z i) t * tokenScore v (Y i) (X i t)|
      ≤ ∑ t : Fin T, |attnProbs (X i) W (z i) t * tokenScore v (Y i) (X i t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : Fin T, attnProbs (X i) W (z i) t * |tokenScore v (Y i) (X i t)| :=
        Finset.sum_congr rfl fun t _ ↦ by
          rw [abs_mul, abs_of_nonneg (attnProbs_nonneg (X i) W (z i) t)]
    _ ≤ ∑ t : Fin T, attnProbs (X i) W (z i) t * tokenScoreBound v Y X :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
          (abs_tokenScore_le_tokenScoreBound v Y X i t) (attnProbs_nonneg (X i) W (z i) t)
    _ = (∑ t : Fin T, attnProbs (X i) W (z i) t) * tokenScoreBound v Y X :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * tokenScoreBound v Y X :=
        mul_le_mul_of_nonneg_right hsum_le (tokenScoreBound_nonneg v Y X)
    _ = tokenScoreBound v Y X := one_mul _

/-- Lipschitz constant $L_W$ for $\nabla \mathcal{L}(W)$ using the spectral (Euclidean operator)
norm `Matrix.l2OpNorm (X i)` given local derivative bound `M₁` and derivative Lipschitz constant
`M₀`. -/
noncomputable def lipConstW {n T d : ℕ} (v : Fin d → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (M₁ M₀ : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 * Matrix.l2OpNorm (X i) ^ 3) *
      (M₀ * ‖WithLp.toLp 2 v‖ * Matrix.l2OpNorm (X i) + 3 * M₁)

lemma lipConstW_def {n T d : ℕ} (v : Fin d → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (M₁ M₀ : ℝ) :
    lipConstW v X z M₁ M₀ =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 * Matrix.l2OpNorm (X i) ^ 3) *
          (M₀ * ‖WithLp.toLp 2 v‖ * Matrix.l2OpNorm (X i) + 3 * M₁) := rfl

/-- `lipConstW` is nonnegative whenever `0 ≤ M₁` and `0 ≤ M₀`. -/
theorem lipConstW_nonneg {n T d : ℕ} (v : Fin d → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    {M₁ M₀ : ℝ} (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀) :
    0 ≤ lipConstW v X z M₁ M₀ := by
  rw [lipConstW_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  have hX := Matrix.l2OpNorm_nonneg (X i)
  positivity

/-- Frobenius Lipschitz continuity of `gradient (empRiskW ℓ v Y X z)` with spectral-norm constant
`lipConstW v X z M₁ M₀`. -/
theorem norm_gradient_empRiskW_sub_le {n T d : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : LossAssumptionRaw ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|)
    (W₁ W₂ : Matrix (Fin d) (Fin d) ℝ) :
    ‖gradient (empRiskW ℓ v Y X z) W₁ - gradient (empRiskW ℓ v Y X z) W₂‖ ≤
      lipConstW v X z M₁ M₀ * ‖W₁ - W₂‖ := by
  rw [gradient_empRiskW hℓ.1 W₁, gradient_empRiskW hℓ.1 W₂]
  by_cases hT : 0 < T
  · have hdiff : empRiskWGrad ℓ v Y X z W₁ - empRiskWGrad ℓ v Y X z W₂ =
        (1 / (n : ℝ)) • ∑ i : Fin n,
          (deriv ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W₁ (z i))) •
            Matrix.vecMulVec
              ((X i)ᵀ *ᵥ (softmaxJacobian (attnLogits (X i) W₁ (z i)) *ᵥ (Y i • (X i *ᵥ v))))
              (z i) -
           deriv ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W₂ (z i))) •
            Matrix.vecMulVec
              ((X i)ᵀ *ᵥ (softmaxJacobian (attnLogits (X i) W₂ (z i)) *ᵥ (Y i • (X i *ᵥ v))))
              (z i)) := by
      simp only [empRiskWGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hterm (i : Fin n) :
        ‖deriv ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W₁ (z i))) •
            Matrix.vecMulVec
              ((X i)ᵀ *ᵥ (softmaxJacobian (attnLogits (X i) W₁ (z i)) *ᵥ (Y i • (X i *ᵥ v))))
              (z i) -
           deriv ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W₂ (z i))) •
            Matrix.vecMulVec
              ((X i)ᵀ *ᵥ (softmaxJacobian (attnLogits (X i) W₂ (z i)) *ᵥ (Y i • (X i *ᵥ v))))
              (z i)‖ ≤
          (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 * Matrix.l2OpNorm (X i) ^ 3) *
            (M₀ * ‖WithLp.toLp 2 v‖ * Matrix.l2OpNorm (X i) + 3 * M₁) * ‖W₁ - W₂‖ := by
      let γ : Fin T → ℝ := Y i • (X i *ᵥ v)
      let h₁ : Fin T → ℝ := attnLogits (X i) W₁ (z i)
      let h₂ : Fin T → ℝ := attnLogits (X i) W₂ (z i)
      let S₁ : Matrix (Fin T) (Fin T) ℝ := softmaxJacobian h₁
      let S₂ : Matrix (Fin T) (Fin T) ℝ := softmaxJacobian h₂
      let u₁ : Fin d → ℝ := (X i)ᵀ *ᵥ (S₁ *ᵥ γ)
      let u₂ : Fin d → ℝ := (X i)ᵀ *ᵥ (S₂ *ᵥ γ)
      let c₁ : ℝ := deriv ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W₁ (z i)))
      let c₂ : ℝ := deriv ℓ (Y i * (v ⬝ᵥ attnOutput (X i) W₂ (z i)))
      have hX_nn : 0 ≤ Matrix.l2OpNorm (X i) := Matrix.l2OpNorm_nonneg (X i)
      have hγ_norm : ‖WithLp.toLp 2 γ‖ ≤ Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 v‖ := by
        calc ‖WithLp.toLp 2 (Y i • (X i *ᵥ v))‖
            = |Y i| * ‖WithLp.toLp 2 (X i *ᵥ v)‖ := norm_toLp_smul_le _ _
          _ = ‖WithLp.toLp 2 (X i *ᵥ v)‖ := by rw [hY.abs_eq_one i, one_mul]
          _ ≤ Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 v‖ := norm_toLp_mulVec_le_l2OpNorm (X i) v
      have hh_diff :
          ‖WithLp.toLp 2 (h₁ - h₂)‖ ≤
            Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 (z i)‖ * ‖W₁ - W₂‖ := by
        have hsub : h₁ - h₂ = X i *ᵥ ((W₁ - W₂) *ᵥ z i) := by
          simp only [h₁, h₂, attnLogits_def, Matrix.sub_mulVec, Matrix.mulVec_sub]
        rw [hsub]
        calc ‖WithLp.toLp 2 (X i *ᵥ ((W₁ - W₂) *ᵥ z i))‖
            ≤ Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 ((W₁ - W₂) *ᵥ z i)‖ :=
              norm_toLp_mulVec_le_l2OpNorm _ _
          _ ≤ Matrix.l2OpNorm (X i) * (‖W₁ - W₂‖ * ‖WithLp.toLp 2 (z i)‖) :=
              mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le _ _) hX_nn
          _ = Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 (z i)‖ * ‖W₁ - W₂‖ := by ring
      have hscore₁ : Y i * (v ⬝ᵥ attnOutput (X i) W₁ (z i)) ∈
          Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X) :=
        abs_le.mp (abs_tokenScore_attnOutput_le_tokenScoreBound v Y X z i W₁)
      have hscore₂ : Y i * (v ⬝ᵥ attnOutput (X i) W₂ (z i)) ∈
          Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X) :=
        abs_le.mp (abs_tokenScore_attnOutput_le_tokenScoreBound v Y X z i W₂)
      have hc₁ : |c₁| ≤ M₁ := hM₁ _ hscore₁
      have hc₁₂ : |c₁ - c₂| ≤
          M₀ * Matrix.l2OpNorm (X i) ^ 2 * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ *
            ‖W₁ - W₂‖ := by
        have hlip0 := hM₀ _ hscore₁ _ hscore₂
        have hsdiff : Y i * (v ⬝ᵥ attnOutput (X i) W₁ (z i)) -
            Y i * (v ⬝ᵥ attnOutput (X i) W₂ (z i)) =
            γ ⬝ᵥ (softmaxVec h₁ - softmaxVec h₂) := by
          rw [score_eq_dotProduct_softmaxVec, score_eq_dotProduct_softmaxVec, dotProduct_sub]
        have hcs : |γ ⬝ᵥ (softmaxVec h₁ - softmaxVec h₂)| ≤
            ‖WithLp.toLp 2 γ‖ * ‖WithLp.toLp 2 (softmaxVec h₁ - softmaxVec h₂)‖ := by
          have hin : γ ⬝ᵥ (softmaxVec h₁ - softmaxVec h₂) =
              @inner ℝ (EuclideanSpace ℝ (Fin T)) _
                (WithLp.toLp 2 γ) (WithLp.toLp 2 (softmaxVec h₁ - softmaxVec h₂)) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, mul_comm]
          rw [hin]
          exact abs_real_inner_le_norm _ _
        have hs_lip := norm_softmaxVec_sub_le hT h₁ h₂
        have hprod1 : ‖WithLp.toLp 2 γ‖ * ‖WithLp.toLp 2 (softmaxVec h₁ - softmaxVec h₂)‖ ≤
            (Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 v‖) *
              (Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 (z i)‖ * ‖W₁ - W₂‖) :=
          mul_le_mul hγ_norm (hs_lip.trans hh_diff) (norm_nonneg _)
            (mul_nonneg hX_nn (norm_nonneg _))
        rw [hsdiff] at hlip0
        calc |c₁ - c₂|
            ≤ M₀ * |γ ⬝ᵥ (softmaxVec h₁ - softmaxVec h₂)| := hlip0
          _ ≤ M₀ * ((Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 v‖) *
              (Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 (z i)‖ * ‖W₁ - W₂‖)) :=
              mul_le_mul_of_nonneg_left (hcs.trans hprod1) hM₀_nonneg
          _ = M₀ * Matrix.l2OpNorm (X i) ^ 2 * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ *
              ‖W₁ - W₂‖ := by ring
      have hu₂ : ‖WithLp.toLp 2 u₂‖ ≤ Matrix.l2OpNorm (X i) ^ 2 * ‖WithLp.toLp 2 v‖ := by
        calc ‖WithLp.toLp 2 ((X i)ᵀ *ᵥ (S₂ *ᵥ γ))‖
            ≤ Matrix.l2OpNorm (X i)ᵀ * ‖WithLp.toLp 2 (S₂ *ᵥ γ)‖ :=
              norm_toLp_mulVec_le_l2OpNorm _ _
          _ = Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 (S₂ *ᵥ γ)‖ := by
              rw [Matrix.l2OpNorm_transpose]
          _ ≤ Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 γ‖ :=
              mul_le_mul_of_nonneg_left (norm_toLp_softmaxJacobian_mulVec_le hT h₂ γ) hX_nn
          _ ≤ Matrix.l2OpNorm (X i) * (Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 v‖) :=
              mul_le_mul_of_nonneg_left hγ_norm hX_nn
          _ = Matrix.l2OpNorm (X i) ^ 2 * ‖WithLp.toLp 2 v‖ := by ring
      have hu₁₂ : ‖WithLp.toLp 2 (u₁ - u₂)‖ ≤
          3 * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ * Matrix.l2OpNorm (X i) ^ 3 *
            ‖W₁ - W₂‖ := by
        have husub : u₁ - u₂ = (X i)ᵀ *ᵥ ((S₁ - S₂) *ᵥ γ) := by
          simp only [u₁, u₂, Matrix.sub_mulVec, Matrix.mulVec_sub]
        rw [husub]
        calc ‖WithLp.toLp 2 ((X i)ᵀ *ᵥ ((S₁ - S₂) *ᵥ γ))‖
            ≤ Matrix.l2OpNorm (X i)ᵀ * ‖WithLp.toLp 2 ((S₁ - S₂) *ᵥ γ)‖ :=
              norm_toLp_mulVec_le_l2OpNorm _ _
          _ = Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 ((S₁ - S₂) *ᵥ γ)‖ := by
              rw [Matrix.l2OpNorm_transpose]
          _ ≤ Matrix.l2OpNorm (X i) * (‖S₁ - S₂‖ * ‖WithLp.toLp 2 γ‖) :=
              mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le _ _) hX_nn
          _ ≤ Matrix.l2OpNorm (X i) *
              ((3 * (Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 (z i)‖ * ‖W₁ - W₂‖)) *
              (Matrix.l2OpNorm (X i) * ‖WithLp.toLp 2 v‖)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul
                ((norm_softmaxJacobian_sub_le hT h₁ h₂).trans
                  (mul_le_mul_of_nonneg_left hh_diff (by norm_num)))
                hγ_norm (norm_nonneg _) (by positivity)) hX_nn
          _ = 3 * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ * Matrix.l2OpNorm (X i) ^ 3 *
              ‖W₁ - W₂‖ := by ring
      have hdecomp : c₁ • Matrix.vecMulVec u₁ (z i) - c₂ • Matrix.vecMulVec u₂ (z i) =
          (c₁ - c₂) • Matrix.vecMulVec u₂ (z i) + c₁ • Matrix.vecMulVec (u₁ - u₂) (z i) := by
        ext a b
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          Pi.sub_apply, smul_eq_mul]
        ring
      change ‖c₁ • Matrix.vecMulVec u₁ (z i) - c₂ • Matrix.vecMulVec u₂ (z i)‖ ≤ _
      rw [hdecomp]
      have ht1 : ‖(c₁ - c₂) • Matrix.vecMulVec u₂ (z i)‖ ≤
          (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 * Matrix.l2OpNorm (X i) ^ 3) *
            (M₀ * ‖WithLp.toLp 2 v‖ * Matrix.l2OpNorm (X i)) * ‖W₁ - W₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, norm_vecMulVec]
        calc |c₁ - c₂| * (‖WithLp.toLp 2 u₂‖ * ‖WithLp.toLp 2 (z i)‖)
            ≤ (M₀ * Matrix.l2OpNorm (X i) ^ 2 * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ *
                ‖W₁ - W₂‖) *
              ((Matrix.l2OpNorm (X i) ^ 2 * ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 (z i)‖) :=
              mul_le_mul hc₁₂ (mul_le_mul_of_nonneg_right hu₂ (norm_nonneg _))
                (by positivity) (by positivity)
          _ = (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 * Matrix.l2OpNorm (X i) ^ 3) *
              (M₀ * ‖WithLp.toLp 2 v‖ * Matrix.l2OpNorm (X i)) * ‖W₁ - W₂‖ := by ring
      have ht2 : ‖c₁ • Matrix.vecMulVec (u₁ - u₂) (z i)‖ ≤
          (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 * Matrix.l2OpNorm (X i) ^ 3) *
            (3 * M₁) * ‖W₁ - W₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, norm_vecMulVec]
        calc |c₁| * (‖WithLp.toLp 2 (u₁ - u₂)‖ * ‖WithLp.toLp 2 (z i)‖)
            ≤ M₁ * ((3 * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ * Matrix.l2OpNorm (X i) ^ 3 *
                ‖W₁ - W₂‖) * ‖WithLp.toLp 2 (z i)‖) :=
              mul_le_mul hc₁ (mul_le_mul_of_nonneg_right hu₁₂ (norm_nonneg _))
                (by positivity) hM₁_nonneg
          _ = (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 * Matrix.l2OpNorm (X i) ^ 3) *
              (3 * M₁) * ‖W₁ - W₂‖ := by ring
      calc ‖(c₁ - c₂) • Matrix.vecMulVec u₂ (z i) + c₁ • Matrix.vecMulVec (u₁ - u₂) (z i)‖
          ≤ ‖(c₁ - c₂) • Matrix.vecMulVec u₂ (z i)‖ + ‖c₁ • Matrix.vecMulVec (u₁ - u₂) (z i)‖ :=
            norm_add_le _ _
        _ ≤ (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 * Matrix.l2OpNorm (X i) ^ 3) *
              (M₀ * ‖WithLp.toLp 2 v‖ * Matrix.l2OpNorm (X i)) * ‖W₁ - W₂‖ +
            (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 * Matrix.l2OpNorm (X i) ^ 3) *
              (3 * M₁) * ‖W₁ - W₂‖ := add_le_add ht1 ht2
        _ = (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 * Matrix.l2OpNorm (X i) ^ 3) *
              (M₀ * ‖WithLp.toLp 2 v‖ * Matrix.l2OpNorm (X i) + 3 * M₁) * ‖W₁ - W₂‖ := by ring
    calc 1 / (n : ℝ) * ‖∑ i : Fin n, _‖
        ≤ 1 / (n : ℝ) * ∑ i : Fin n, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ 1 / (n : ℝ) * ∑ i : Fin n,
          (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 * Matrix.l2OpNorm (X i) ^ 3) *
            (M₀ * ‖WithLp.toLp 2 v‖ * Matrix.l2OpNorm (X i) + 3 * M₁) * ‖W₁ - W₂‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = lipConstW v X z M₁ M₀ * ‖W₁ - W₂‖ := by
          rw [lipConstW_def, ← Finset.sum_mul, mul_assoc]
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst hT0
    have hzero (W : Matrix (Fin d) (Fin d) ℝ) : empRiskWGrad ℓ v Y X z W = 0 := by
      ext a b
      simp [empRiskWGrad_def, dotProduct]
    rw [hzero W₁, hzero W₂, sub_self, norm_zero]
    exact mul_nonneg (lipConstW_nonneg v X z hM₁_nonneg hM₀_nonneg) (norm_nonneg _)

/-- Existential Lipschitz gradient guarantee for `empRiskW ℓ v Y X z` under `LossAssumptionRaw ℓ`
and `IsBinaryLabel Y`. -/
theorem exists_lipschitz_gradient_empRiskW {n T d : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : LossAssumptionRaw ℓ) (v : Fin d → ℝ) {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) :
    ∃ M₁ M₀ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₀ ∧
      ∀ W₁ W₂ : Matrix (Fin d) (Fin d) ℝ,
        ‖gradient (empRiskW ℓ v Y X z) W₁ - gradient (empRiskW ℓ v Y X z) W₂‖ ≤
          lipConstW v X z M₁ M₀ * ‖W₁ - W₂‖ := by
  obtain ⟨M₁, M₀, hM₁_nonneg, hM₀_nonneg, hM₁, hM₀⟩ :=
    hℓ.2.2 (-tokenScoreBound v Y X) (tokenScoreBound v Y X)
  exact ⟨M₁, M₀, hM₁_nonneg, hM₀_nonneg, fun W₁ W₂ ↦
    norm_gradient_empRiskW_sub_le hℓ hY hM₁_nonneg hM₀_nonneg hM₁ hM₀ W₁ W₂⟩

/-- Repaired Lipschitz bound for the left partial gradient `∇_K L(K, Q)` with spectral-norm factor
`Matrix.l2OpNorm Q ^ 2`. -/
theorem norm_gradient_empRiskKQ_left_sub_le {n T d m : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : LossAssumptionRaw ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|)
    (Q : Matrix (Fin d) (Fin m) ℝ) (K₁ K₂ : Matrix (Fin d) (Fin m) ℝ) :
    ‖gradient (fun K' ↦ empRiskKQ ℓ v Y X z K' Q) K₁ -
      gradient (fun K' ↦ empRiskKQ ℓ v Y X z K' Q) K₂‖ ≤
      (Matrix.l2OpNorm Q ^ 2 * lipConstW v X z M₁ M₀) * ‖K₁ - K₂‖ := by
  rw [gradient_empRiskKQ_left hℓ.1 K₁ Q, gradient_empRiskKQ_left hℓ.1 K₂ Q, ← Matrix.sub_mul]
  have h1 : ‖gradient (empRiskW ℓ v Y X z) (K₁ * Qᵀ) -
      gradient (empRiskW ℓ v Y X z) (K₂ * Qᵀ)‖ ≤
      lipConstW v X z M₁ M₀ * ‖K₁ * Qᵀ - K₂ * Qᵀ‖ :=
    norm_gradient_empRiskW_sub_le hℓ hY hM₁_nonneg hM₀_nonneg hM₁ hM₀ (K₁ * Qᵀ) (K₂ * Qᵀ)
  have h2 : ‖K₁ * Qᵀ - K₂ * Qᵀ‖ ≤ ‖K₁ - K₂‖ * Matrix.l2OpNorm Q := by
    rw [← Matrix.sub_mul]
    exact (frobenius_norm_mul_l2OpNorm_right (K₁ - K₂) Qᵀ).trans_eq
      (by rw [Matrix.l2OpNorm_transpose])
  have hL : 0 ≤ lipConstW v X z M₁ M₀ := lipConstW_nonneg v X z hM₁_nonneg hM₀_nonneg
  have hQ_nn : 0 ≤ Matrix.l2OpNorm Q := Matrix.l2OpNorm_nonneg Q
  calc ‖(gradient (empRiskW ℓ v Y X z) (K₁ * Qᵀ) -
          gradient (empRiskW ℓ v Y X z) (K₂ * Qᵀ)) * Q‖
      ≤ ‖gradient (empRiskW ℓ v Y X z) (K₁ * Qᵀ) -
          gradient (empRiskW ℓ v Y X z) (K₂ * Qᵀ)‖ * Matrix.l2OpNorm Q :=
        frobenius_norm_mul_l2OpNorm_right _ Q
    _ ≤ (lipConstW v X z M₁ M₀ * ‖K₁ * Qᵀ - K₂ * Qᵀ‖) * Matrix.l2OpNorm Q :=
        mul_le_mul_of_nonneg_right h1 hQ_nn
    _ ≤ (lipConstW v X z M₁ M₀ * (‖K₁ - K₂‖ * Matrix.l2OpNorm Q)) * Matrix.l2OpNorm Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hL) hQ_nn
    _ = (Matrix.l2OpNorm Q ^ 2 * lipConstW v X z M₁ M₀) * ‖K₁ - K₂‖ := by ring

/-- Repaired Lipschitz bound for the right partial gradient `∇_Q L(K, Q)` with spectral-norm factor
`Matrix.l2OpNorm K ^ 2`. -/
theorem norm_gradient_empRiskKQ_right_sub_le {n T d m : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : LossAssumptionRaw ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|)
    (K : Matrix (Fin d) (Fin m) ℝ) (Q₁ Q₂ : Matrix (Fin d) (Fin m) ℝ) :
    ‖gradient (fun Q' ↦ empRiskKQ ℓ v Y X z K Q') Q₁ -
      gradient (fun Q' ↦ empRiskKQ ℓ v Y X z K Q') Q₂‖ ≤
      (Matrix.l2OpNorm K ^ 2 * lipConstW v X z M₁ M₀) * ‖Q₁ - Q₂‖ := by
  rw [gradient_empRiskKQ_right hℓ.1 K Q₁, gradient_empRiskKQ_right hℓ.1 K Q₂,
    ← Matrix.sub_mul, ← Matrix.transpose_sub]
  have h1 : ‖gradient (empRiskW ℓ v Y X z) (K * Q₁ᵀ) -
      gradient (empRiskW ℓ v Y X z) (K * Q₂ᵀ)‖ ≤
      lipConstW v X z M₁ M₀ * ‖K * Q₁ᵀ - K * Q₂ᵀ‖ :=
    norm_gradient_empRiskW_sub_le hℓ hY hM₁_nonneg hM₀_nonneg hM₁ hM₀ (K * Q₁ᵀ) (K * Q₂ᵀ)
  have h2 : ‖K * Q₁ᵀ - K * Q₂ᵀ‖ ≤ Matrix.l2OpNorm K * ‖Q₁ - Q₂‖ := by
    rw [← Matrix.mul_sub, ← Matrix.transpose_sub]
    exact (frobenius_norm_mul_l2OpNorm_left K (Q₁ - Q₂)ᵀ).trans_eq
      (by rw [Matrix.frobenius_norm_transpose])
  have hL : 0 ≤ lipConstW v X z M₁ M₀ := lipConstW_nonneg v X z hM₁_nonneg hM₀_nonneg
  have hK_nn : 0 ≤ Matrix.l2OpNorm K := Matrix.l2OpNorm_nonneg K
  calc ‖(gradient (empRiskW ℓ v Y X z) (K * Q₁ᵀ) -
          gradient (empRiskW ℓ v Y X z) (K * Q₂ᵀ))ᵀ * K‖
      ≤ ‖(gradient (empRiskW ℓ v Y X z) (K * Q₁ᵀ) -
          gradient (empRiskW ℓ v Y X z) (K * Q₂ᵀ))ᵀ‖ * Matrix.l2OpNorm K :=
        frobenius_norm_mul_l2OpNorm_right _ K
    _ = ‖gradient (empRiskW ℓ v Y X z) (K * Q₁ᵀ) -
          gradient (empRiskW ℓ v Y X z) (K * Q₂ᵀ)‖ * Matrix.l2OpNorm K := by
        rw [Matrix.frobenius_norm_transpose]
    _ ≤ (lipConstW v X z M₁ M₀ * ‖K * Q₁ᵀ - K * Q₂ᵀ‖) * Matrix.l2OpNorm K :=
        mul_le_mul_of_nonneg_right h1 hK_nn
    _ ≤ (lipConstW v X z M₁ M₀ * (Matrix.l2OpNorm K * ‖Q₁ - Q₂‖)) * Matrix.l2OpNorm K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hL) hK_nn
    _ = (Matrix.l2OpNorm K ^ 2 * lipConstW v X z M₁ M₀) * ‖Q₁ - Q₂‖ := by ring

end GradientLipschitz

/-! ### 4. Simplex Quadratic Reduction -/

section SimplexQuadraticReduction

/-- Quadratic form expansion `a ⬝ᵥ (softmaxJacobian h *ᵥ γ) = aᵀ diag(s) γ - (aᵀ s)(sᵀ γ)`. -/
theorem dotProduct_softmaxJacobian_mulVec {T : ℕ} (h a γ : Fin T → ℝ) :
    a ⬝ᵥ (softmaxJacobian h *ᵥ γ) =
      a ⬝ᵥ (Matrix.diagonal (softmaxVec h) *ᵥ γ) -
        (a ⬝ᵥ softmaxVec h) * (softmaxVec h ⬝ᵥ γ) := by
  simp only [dotProduct, Matrix.mulVec, softmaxJacobian_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, mul_sub, Finset.sum_mul_sum]
  refine congrArg (fun x : ℝ ↦ (∑ t : Fin T, a t * (softmaxVec h t * γ t)) - x) ?_
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ ↦ by ring

/-- General simplex quadratic reduction bound isolating the reference coordinate `t₀`. -/
theorem simplex_quad_reduce {T : ℕ} (a γ s : Fin T → ℝ) (t₀ : Fin T) {Γ A : ℝ}
    (hs_nonneg : ∀ t : Fin T, 0 ≤ s t) (hs_sum : ∑ t : Fin T, s t = 1)
    (hγ : ∀ t τ : Fin T, |γ t - γ τ| ≤ Γ) (ha : ∀ t : Fin T, |a t| ≤ A) :
    |(a ⬝ᵥ (Matrix.diagonal s *ᵥ γ) - (a ⬝ᵥ s) * (s ⬝ᵥ γ)) -
      ∑ t ∈ Finset.univ.erase t₀, (a t₀ - a t) * s t * (γ t₀ - γ t)| ≤
      2 * Γ * A * (1 - s t₀) ^ 2 := by
  classical
  have hΓ_nonneg : 0 ≤ Γ := (abs_nonneg (γ t₀ - γ t₀)).trans (hγ t₀ t₀)
  have hA_nonneg : 0 ≤ A := (abs_nonneg (a t₀)).trans (ha t₀)
  have herase_sum : ∑ t ∈ Finset.univ.erase t₀, s t = 1 - s t₀ := by
    have hsplit := Finset.add_sum_erase Finset.univ s (Finset.mem_univ t₀)
    linarith
  have h1_sub_nonneg : 0 ≤ 1 - s t₀ := by
    rw [← herase_sum]
    exact Finset.sum_nonneg fun t _ ↦ hs_nonneg t
  let γ_bar : ℝ := s ⬝ᵥ γ
  have hγ_bar_diff : γ t₀ - γ_bar = ∑ t ∈ Finset.univ.erase t₀, s t * (γ t₀ - γ t) := by
    have h1 : γ t₀ - γ_bar = ∑ t : Fin T, s t * (γ t₀ - γ t) := by
      calc γ t₀ - γ_bar
          = (∑ t : Fin T, s t) * γ t₀ - ∑ t : Fin T, s t * γ t := by rw [hs_sum, one_mul]; rfl
        _ = ∑ t : Fin T, (s t * γ t₀ - s t * γ t) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        _ = ∑ t : Fin T, s t * (γ t₀ - γ t) := Finset.sum_congr rfl fun t _ ↦ by ring
    rw [h1, ← Finset.add_sum_erase Finset.univ (fun t ↦ s t * (γ t₀ - γ t)) (Finset.mem_univ t₀)]
    simp
  have hγ_bar_abs : |γ t₀ - γ_bar| ≤ Γ * (1 - s t₀) := by
    rw [hγ_bar_diff]
    calc |∑ t ∈ Finset.univ.erase t₀, s t * (γ t₀ - γ t)|
        ≤ ∑ t ∈ Finset.univ.erase t₀, |s t * (γ t₀ - γ t)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t ∈ Finset.univ.erase t₀, s t * |γ t₀ - γ t| :=
          Finset.sum_congr rfl fun t _ ↦ by rw [abs_mul, abs_of_nonneg (hs_nonneg t)]
      _ ≤ ∑ t ∈ Finset.univ.erase t₀, s t * Γ :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hγ t₀ t) (hs_nonneg t)
      _ = (∑ t ∈ Finset.univ.erase t₀, s t) * Γ := (Finset.sum_mul _ _ _).symm
      _ = Γ * (1 - s t₀) := by rw [herase_sum, mul_comm]
  have hquad_eq : a ⬝ᵥ (Matrix.diagonal s *ᵥ γ) - (a ⬝ᵥ s) * (s ⬝ᵥ γ) =
      ∑ t : Fin T, a t * s t * (γ t - γ_bar) := by
    have hdiag : a ⬝ᵥ (Matrix.diagonal s *ᵥ γ) = ∑ t : Fin T, a t * s t * γ t := by
      simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    have houter : (a ⬝ᵥ s) * (s ⬝ᵥ γ) = ∑ t : Fin T, a t * s t * γ_bar := by
      change (∑ t : Fin T, a t * s t) * γ_bar = _
      rw [Finset.sum_mul]
    rw [hdiag, houter, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hdiff_eq :
      (a ⬝ᵥ (Matrix.diagonal s *ᵥ γ) - (a ⬝ᵥ s) * (s ⬝ᵥ γ)) -
        ∑ t ∈ Finset.univ.erase t₀, (a t₀ - a t) * s t * (γ t₀ - γ t) =
      ∑ t ∈ Finset.univ.erase t₀,
        (-a t₀ * (1 - s t₀) * s t * (γ t₀ - γ t) + a t * s t * (γ t₀ - γ_bar)) := by
    conv_lhs =>
      rw [hquad_eq,
        ← Finset.add_sum_erase Finset.univ (fun t ↦ a t * s t * (γ t - γ_bar))
          (Finset.mem_univ t₀),
        hγ_bar_diff, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hdiff_eq]
  calc |∑ t ∈ Finset.univ.erase t₀,
          (-a t₀ * (1 - s t₀) * s t * (γ t₀ - γ t) + a t * s t * (γ t₀ - γ_bar))|
      ≤ ∑ t ∈ Finset.univ.erase t₀,
          |-a t₀ * (1 - s t₀) * s t * (γ t₀ - γ t) + a t * s t * (γ t₀ - γ_bar)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.univ.erase t₀, 2 * Γ * A * (1 - s t₀) * s t := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hst : 0 ≤ s t := hs_nonneg t
        have h1 : |-a t₀ * (1 - s t₀) * s t * (γ t₀ - γ t)| ≤ A * (1 - s t₀) * s t * Γ := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg h1_sub_nonneg,
            abs_of_nonneg hst]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (ha t₀) h1_sub_nonneg) hst)
            (hγ t₀ t) (abs_nonneg _) (by positivity)
        have h2 : |a t * s t * (γ t₀ - γ_bar)| ≤ A * s t * (Γ * (1 - s t₀)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hst]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (ha t) hst) hγ_bar_abs
            (abs_nonneg _) (by positivity)
        calc |-a t₀ * (1 - s t₀) * s t * (γ t₀ - γ t) + a t * s t * (γ t₀ - γ_bar)|
            ≤ |-a t₀ * (1 - s t₀) * s t * (γ t₀ - γ t)| + |a t * s t * (γ t₀ - γ_bar)| :=
              abs_add_le _ _
          _ ≤ A * (1 - s t₀) * s t * Γ + A * s t * (Γ * (1 - s t₀)) := add_le_add h1 h2
          _ = 2 * Γ * A * (1 - s t₀) * s t := by ring
    _ = 2 * Γ * A * (1 - s t₀) * ∑ t ∈ Finset.univ.erase t₀, s t :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * Γ * A * (1 - s t₀) ^ 2 := by rw [herase_sum]; ring

/-- Attention specialization of the simplex quadratic reduction bound with `γ = X *ᵥ v`. -/
theorem lem_q_reduce {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (W V : Matrix (Fin d) (Fin d) ℝ) (z v : Fin d → ℝ) (t₀ : Fin T) {Γ A : ℝ}
    (hΓ : ∀ t τ : Fin T, |(X *ᵥ v) t - (X *ᵥ v) τ| ≤ Γ)
    (hA : ∀ t : Fin T, |(X *ᵥ (V *ᵥ z)) t| ≤ A) :
    let a := X *ᵥ (V *ᵥ z)
    let s := attnProbs X W z
    let γ := X *ᵥ v
    |(a ⬝ᵥ (Matrix.diagonal s *ᵥ γ) - (a ⬝ᵥ s) * (s ⬝ᵥ γ)) -
      ∑ t ∈ Finset.univ.erase t₀, (a t₀ - a t) * s t * (γ t₀ - γ t)| ≤
      2 * Γ * A * (1 - s t₀) ^ 2 :=
  simplex_quad_reduce (X *ᵥ (V *ᵥ z)) (X *ᵥ v) (attnProbs X W z) t₀
    (attnProbs_nonneg X W z) (sum_attnProbs X W z t₀.pos) hΓ hA

/-- Signed attention specialization of the simplex quadratic reduction bound with
`γ = y • (X *ᵥ v)`. -/
theorem lem_q_reduce_signed {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (W V : Matrix (Fin d) (Fin d) ℝ) (z v : Fin d → ℝ) (y : ℝ) (t₀ : Fin T) {Γ A : ℝ}
    (hΓ : ∀ t τ : Fin T, |(y • (X *ᵥ v)) t - (y • (X *ᵥ v)) τ| ≤ Γ)
    (hA : ∀ t : Fin T, |(X *ᵥ (V *ᵥ z)) t| ≤ A) :
    let a := X *ᵥ (V *ᵥ z)
    let s := attnProbs X W z
    let γ := y • (X *ᵥ v)
    |(a ⬝ᵥ (Matrix.diagonal s *ᵥ γ) - (a ⬝ᵥ s) * (s ⬝ᵥ γ)) -
      ∑ t ∈ Finset.univ.erase t₀, (a t₀ - a t) * s t * (γ t₀ - γ t)| ≤
      2 * Γ * A * (1 - s t₀) ^ 2 :=
  simplex_quad_reduce (X *ᵥ (V *ᵥ z)) (y • (X *ᵥ v)) (attnProbs X W z) t₀
    (attnProbs_nonneg X W z) (sum_attnProbs X W z t₀.pos) hΓ hA

end SimplexQuadraticReduction

/-! ### 5. Smooth Nonconvex Descent and Gradient Vanishing -/

section SmoothDescent

/-- Quadratic upper bound for any `L`-smooth function on a real Hilbert space:
`f (x + d) ≤ f x + ⟪gradient f x, d⟫_ℝ + (L / 2) * ‖d‖ ^ 2`. -/
theorem sub_le_inner_add_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ}
    (hf : Differentiable ℝ f) (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (x d : E) :
    f (x + d) ≤ f x + ⟪gradient f x, d⟫_ℝ + (L / 2) * ‖d‖ ^ 2 := by
  have h := Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn
    convex_univ (fun z _ ↦ hf z) (fun u _ v _ ↦ hlip u v) (Set.mem_univ x) (Set.mem_univ (x + d))
  rw [add_sub_cancel_left] at h
  linarith

/-- One-step sufficient decrease for gradient descent on an `L`-smooth objective with step size
`0 ≤ η` satisfying `η * L ≤ 1`. -/
theorem descent_step_le_of_lipschitz_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L η : ℝ}
    (hf : Differentiable ℝ f) (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hη_nonneg : 0 ≤ η) (hηL : η * L ≤ 1) (x : E) :
    f (x - η • gradient f x) - f x ≤ -(η / 2) * ‖gradient f x‖ ^ 2 := by
  have hquad := sub_le_inner_add_half_mul_norm_sq hf hlip x ((-η) • gradient f x)
  rw [neg_smul, ← sub_eq_add_neg, inner_neg_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg hη_nonneg] at hquad
  have h1 : (L / 2) * (η * ‖gradient f x‖) ^ 2 = (η * L) * (η / 2) * ‖gradient f x‖ ^ 2 := by
    ring
  have h2 : (η * L) * (η / 2) * ‖gradient f x‖ ^ 2 ≤ 1 * (η / 2) * ‖gradient f x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hηL (by positivity)) (sq_nonneg _)
  linarith

private lemma descent_step_le_of_lipschitz_gradient_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L η : ℝ}
    (hf : Differentiable ℝ f) (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hη_nonneg : 0 ≤ η) (hηL : η * L ≤ 1) (x : E)
    (smulFn : ℝ → E → E) (hsmul : ∀ (c : ℝ) (u w : E), ⟪smulFn c u, w⟫_ℝ = c * ⟪u, w⟫_ℝ) :
    f (x - smulFn η (gradient f x)) - f x ≤ -(η / 2) * ‖gradient f x‖ ^ 2 := by
  have heq : smulFn η (gradient f x) = η • gradient f x := by
    apply ext_inner_right ℝ
    intro w
    rw [hsmul, inner_smul_left, RCLike.conj_to_real]
  rw [heq]
  exact descent_step_le_of_lipschitz_gradient hf hlip hη_nonneg hηL x

/-- Single-step objective decrease along `gdIterateW` when `0 < η` and `η * lipConstW ≤ 1`. -/
theorem empRiskW_gdIterateW_step {n T d : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : LossAssumptionRaw ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|)
    {η : ℝ} (hη_pos : 0 < η) (hη_step : η * lipConstW v X z M₁ M₀ ≤ 1)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ (k + 1)) -
      empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ k) ≤
      -(η / 2) * ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖ ^ 2 := by
  rw [gdIterateW_succ]
  exact descent_step_le_of_lipschitz_gradient_smul
    (fun W ↦ (hasGradientAt_empRiskW hℓ.1 W).differentiableAt)
    (norm_gradient_empRiskW_sub_le hℓ hY hM₁_nonneg hM₀_nonneg hM₁ hM₀)
    hη_pos.le hη_step (gdIterateW ℓ v Y X z η W₀ k)
    (fun c u ↦ c • u)
    (fun c u w ↦ by simpa only [RCLike.conj_to_real] using
      Matrix.frobenius_inner_smul_left (𝕜 := ℝ) c u w)

/-- Global lower bound on `empRiskW ℓ v Y X z W` from `StrictAnti ℓ` and `tokenScoreBound`. -/
theorem empRiskW_ge_score_bound {n T d : ℕ} {ℓ : ℝ → ℝ} (hℓ : StrictAnti ℓ)
    (v : Fin d → ℝ) (Y : Fin n → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (W : Matrix (Fin d) (Fin d) ℝ) :
    (1 / (n : ℝ)) * ∑ _i : Fin n, ℓ (tokenScoreBound v Y X) ≤ empRiskW ℓ v Y X z W := by
  rw [empRiskW_def, empRiskGen_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  have hle : tokenScore v (Y i) (attnOutput (X i) W (z i)) ≤ tokenScoreBound v Y X :=
    (le_abs_self _).trans (abs_tokenScore_attnOutput_le_tokenScoreBound v Y X z i W)
  exact hℓ.antitone hle

/-- Summability of squared gradient norms `‖∇ L(W(k))‖ ^ 2` along `gdIterateW`. -/
theorem summable_sq_norm_gradient_gdIterateW {n T d : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : LossAssumptionRaw ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|)
    {η : ℝ} (hη_pos : 0 < η) (hη_step : η * lipConstW v X z M₁ M₀ ≤ 1)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Summable (fun k ↦ ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖ ^ 2) := by
  let L_min : ℝ := (1 / (n : ℝ)) * ∑ _i : Fin n, ℓ (tokenScoreBound v Y X)
  have hη2 : 0 < η / 2 := half_pos hη_pos
  refine summable_of_sum_range_le (c := (empRiskW ℓ v Y X z W₀ - L_min) / (η / 2))
    (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hstep (k : ℕ) :
      (η / 2) * ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖ ^ 2 ≤
        empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ k) -
          empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ (k + 1)) := by
    have hk := empRiskW_gdIterateW_step hℓ hY hM₁_nonneg hM₀_nonneg hM₁ hM₀ hη_pos hη_step W₀ k
    calc (η / 2) * ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖ ^ 2
        = -(-(η / 2) * ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖ ^ 2) := by
          ring
      _ ≤ -(empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ (k + 1)) -
          empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ k)) := neg_le_neg hk
      _ = empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ k) -
          empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ (k + 1)) := by ring
  have htele : ∑ k ∈ Finset.range N,
      (η / 2) * ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖ ^ 2 ≤
      empRiskW ℓ v Y X z W₀ - empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ N) := by
    calc ∑ k ∈ Finset.range N,
          (η / 2) * ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖ ^ 2
        ≤ ∑ k ∈ Finset.range N,
          (empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ k) -
            empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = empRiskW ℓ v Y X z W₀ - empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ N) := by
          simpa using Finset.sum_range_sub'
            (fun k ↦ empRiskW ℓ v Y X z (gdIterateW ℓ v Y X z η W₀ k)) N
  have hlow := empRiskW_ge_score_bound hℓ.2.1 v Y X z (gdIterateW ℓ v Y X z η W₀ N)
  rw [← Finset.mul_sum] at htele
  exact (le_div_iff₀' hη2).mpr (htele.trans (sub_le_sub_left hlow _))

/-- Vanishing of squared gradient norms `‖∇ L(W(k))‖ ^ 2 → 0` along `gdIterateW`. -/
theorem tendsto_sq_norm_gradient_gdIterateW {n T d : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : LossAssumptionRaw ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|)
    {η : ℝ} (hη_pos : 0 < η) (hη_step : η * lipConstW v X z M₁ M₀ ≤ 1)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Filter.Tendsto
      (fun k ↦ ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖ ^ 2)
      Filter.atTop (nhds 0) :=
  (summable_sq_norm_gradient_gdIterateW hℓ hY hM₁_nonneg hM₀_nonneg
    hM₁ hM₀ hη_pos hη_step W₀).tendsto_atTop_zero

/-- Vanishing of the Frobenius gradient `∇ L(W(k)) → 0` along `gdIterateW`. -/
theorem tendsto_gradient_gdIterateW_zero {n T d : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : LossAssumptionRaw ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|)
    {η : ℝ} (hη_pos : 0 < η) (hη_step : η * lipConstW v X z M₁ M₀ ≤ 1)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Filter.Tendsto
      (fun k ↦ gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k))
      Filter.atTop (nhds 0) := by
  have hsq := tendsto_sq_norm_gradient_gdIterateW hℓ hY hM₁_nonneg hM₀_nonneg
    hM₁ hM₀ hη_pos hη_step W₀
  have hnorm : Filter.Tendsto
      (fun k ↦ ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖)
      Filter.atTop (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq
    have hfn : ((fun x : ℝ ↦ √x) ∘
        fun k ↦ ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖ ^ 2) =
        fun k ↦ ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖ :=
      funext fun k ↦ Real.sqrt_sq (norm_nonneg _)
    rwa [hfn, Real.sqrt_zero] at hcomp
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

end SmoothDescent

end Papers.arxiv_2308_16898
