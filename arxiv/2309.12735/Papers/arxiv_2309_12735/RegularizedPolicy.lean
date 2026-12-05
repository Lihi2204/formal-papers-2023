module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Crapis, Ciamac C. Moallemi, Shouqiao
   Wang, "Optimal Dynamic Fees for Blockchain Resources", arXiv:2309.12735v1,
   https://arxiv.org/abs/2309.12735v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12735.Model

/-!
# Dynamic Programming Cost-to-Go Recursion and Regularized Model Predictive Control Policy

Formalization of the one-step dynamic programming cost-to-go quadratic representation (Appendix A,
Lemma 1), backward Riccati recursion operators, regularized optimal price update rule and
finite-horizon aim-price expansion under deterministic price-sensitivity (Section 3.2, Theorem 2),
and certainty-equivalent model predictive control (MPC) sensitivity rollout from Crapis, Moallemi,
and Wang (2023), *Optimal Dynamic Fees for Blockchain Resources*.

The one-step Bellman/Riccati and finite-$N$ aim-price identities proved here serve as the algebraic
building blocks for the full $K$-step dynamic programming induction, the $K \to \infty$ Riccati
limit, and infinite-horizon Theorem 2 optimality in `RegularizedDP`, as well as the infinite
aim-price series, Eq. (8) matrix-product ordering, and $Z_s$ asymmetry analysis in
`AimPriceSeries`.

## Main declarations

- `Papers.arxiv_2309_12735.costToGoQuad`, `Papers.arxiv_2309_12735.lindyHessian`,
  `Papers.arxiv_2309_12735.lindyQStep`, `Papers.arxiv_2309_12735.lindyRStep`,
  `Papers.arxiv_2309_12735.lindyTauStep`, `Papers.arxiv_2309_12735.lindyHStep`: quadratic
  cost-to-go functional $J_{k,K}(p_k, a_{k+1}^d)$, regularized Bellman Hessian
  $\lambda I + Q_{k,K} + B_k^\top B_k$, and backward Riccati recursion operators for
  $(Q_{k-1,K}, R_{k-1,K}, \tau_{k-1,K}, H_{k-1,K})$ in Appendix A, Lemma 1.
- `Papers.arxiv_2309_12735.lindyBellmanOptPrice`, `Papers.arxiv_2309_12735.lindyBellmanObj`,
  `Papers.arxiv_2309_12735.lindyBellmanObj_eq_costToGoQuad_add_quad`,
  `Papers.arxiv_2309_12735.lindyBellmanObj_opt_le`,
  `Papers.arxiv_2309_12735.lindyBellmanObj_eq_opt_iff`,
  `Papers.arxiv_2309_12735.posSemidef_lindyQStep`,
  `Papers.arxiv_2309_12735.posDef_lindyQStep`: one-step conditional expected Bellman objective,
  unique minimizing price update $p_{s,K}^*$, exact completion-of-squares Bellman step supporting
  the full $K$-step DP induction in `RegularizedDP`, and propagation of positive semidefiniteness
  and positive definiteness under `lindyQStep`.
- `Papers.arxiv_2309_12735.lindyAimFromCoeffs`,
  `Papers.arxiv_2309_12735.lindyRegularizedUpdate`,
  `Papers.arxiv_2309_12735.lindyBellmanOptPrice_eq_lindyRegularizedUpdate`,
  `Papers.arxiv_2309_12735.inv_lindyQStep`, `Papers.arxiv_2309_12735.marketClearingPrice`,
  `Papers.arxiv_2309_12735.lindyWeightZ`,
  `Papers.arxiv_2309_12735.lindyAimFromCoeffs_eq_one_sub_weightZ_add`: one-step building blocks
  for Theorem 2 regularized price update rule Eq. (7), market-clearing price $\bar{p}_s$, weight
  matrix
  $Z_s = (Q_s + B_s^\top B_s)^{-1} Q_s$, and one-step aim-price recurrence.
- `Papers.arxiv_2309_12735.aimPrefixProd`, `Papers.arxiv_2309_12735.aimForwardProd`,
  `Papers.arxiv_2309_12735.sum_one_sub_mul_aimPrefixProd`,
  `Papers.arxiv_2309_12735.sum_aimForwardProd_mul_one_sub`,
  `Papers.arxiv_2309_12735.tendsto_sum_one_sub_mul_aimPrefixProd`,
  `Papers.arxiv_2309_12735.hasSum_one_sub_mul_aimPrefixProd`,
  `Papers.arxiv_2309_12735.tsum_one_sub_mul_aimPrefixProd`,
  `Papers.arxiv_2309_12735.aimPrice_finite_expansion`: finite-$N$ aim-price coefficient products,
  telescoping identities, and partial-sum limits serving as building blocks for the infinite
  aim-price series, Eq. (8) factor-ordering analysis, and $Z_s$ asymmetry study in
  `AimPriceSeries`.
- `Papers.arxiv_2309_12735.mpcSensitivityRollout`,
  `Papers.arxiv_2309_12735.exists_lindy_regularized_policy_witness_fin_two`: certainty-equivalent
  MPC price-sensitivity trajectory rollout and concrete 2-resource witness on `Fin 2`.

## Source correspondence

- Section 3.2 (`optimal-policy.tex`, lines 108–208):
  - Building blocks for Theorem 2 (, lines 148–166), Eq. (7), and finite-$N$ Eq. (8):
    `lindyRegularizedUpdate`,
    `lindyAimFromCoeffs`, `lindyBellmanOptPrice_eq_lindyRegularizedUpdate`, `lindyWeightZ`,
    `one_sub_lindyWeightZ`, `marketClearingPrice`, `marketClearingPrice_spec`,
    `lindyAimFromCoeffs_eq_one_sub_weightZ_add`, `aimPrefixProd`, `aimForwardProd`,
    `sum_one_sub_mul_aimPrefixProd`, `sum_aimForwardProd_mul_one_sub`,
    `tendsto_sum_one_sub_mul_aimPrefixProd`, `hasSum_one_sub_mul_aimPrefixProd`,
    `tsum_one_sub_mul_aimPrefixProd`, `aimPrice_finite_expansion` (extended to full $K$-step DP,
    Riccati $K \to \infty$ limit, and infinite-horizon optimality in `RegularizedDP`, and to the
    infinite aim-price series, Eq. (8) product-order comparison, and $Z_s$ asymmetry analysis in
    `AimPriceSeries`).
  - Model predictive control (`optimal-policy.tex` lines 189–203): `mpcSensitivityRollout`,
    `matVec_mpcSensitivityRollout_sub_mean`.
- Appendix A (`appendix-a-proofs.tex`, lines 21–88):
  - One-step recursion for Lemma 1 (, lines 29–58): `costToGoQuad`,
    `lindyHessian`, `lindyQStep`, `lindyRStep`, `lindyTauStep`, `lindyHStep`,
    `lindyBellmanOptPrice`, `lindyBellmanObj`, `lindyBellmanObj_eq_costToGoQuad_add_quad`,
    `lindyBellmanObj_eval_opt`, `lindyBellmanObj_opt_le`, `lindyBellmanObj_eq_opt_iff`,
    `posSemidef_lindyQStep`, `posDef_lindyQStep`.
  - One-step algebraic identities for the proof of Theorem 2 (`appendix-a-proofs.tex`
    lines 59–88): `lindyCostToGo_grad_eq`, `lindyBellmanOptPrice_eq_lindyRegularizedUpdate`,
    `inv_lindyQStep`, `lindyTauStep_sub_transpose_lindyRStep_mulVec`, `lindyAimFromCoeffs_step_eq`,
    `lindyAimFromCoeffs_eq_one_sub_weightZ_add`.
-/

public section

namespace Papers.arxiv_2309_12735

open Matrix MeasureTheory ProbabilityTheory

/-! ### Appendix A Lemma 1: Quadratic Cost-to-Go and Backward Riccati Operators -/

section DynamicProgrammingLemma1
variable {ι : Type*} [Fintype ι]

/-- Quadratic cost-to-go representation
$J_{k,K} = p_k^\top Q_{k,K} p_k - 2 \tau_{k,K}^\top p_k + 2 (a_{k+1}^d)^\top R_{k,K} p_k + H_{k,K}$
from Appendix A, Lemma 1 (, `appendix-a-proofs.tex` line 31). -/
def costToGoQuad (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (H : ℝ) (pk aNext : ι → ℝ) : ℝ :=
  pk ⬝ᵥ (Q *ᵥ pk) - 2 * (τ ⬝ᵥ pk) + 2 * (aNext ⬝ᵥ (R *ᵥ pk)) + H

/-- Definitional unfolding of `costToGoQuad Q R τ H pk aNext`. -/
lemma costToGoQuad_def (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (H : ℝ) (pk aNext : ι → ℝ) :
    costToGoQuad Q R τ H pk aNext =
      pk ⬝ᵥ (Q *ᵥ pk) - 2 * (τ ⬝ᵥ pk) + 2 * (aNext ⬝ᵥ (R *ᵥ pk)) + H := by rfl

/-- Terminal boundary condition $J_{K,K} = 0$ represented by zero coefficients
$Q_{K,K} = 0$, $R_{K,K} = 0$, $\tau_{K,K} = 0$, $H_{K,K} = 0$
(`appendix-a-proofs.tex` line 40). -/
@[simp, grind =] theorem costToGoQuad_zero_coeffs (pk aNext : ι → ℝ) :
    costToGoQuad (0 : Matrix ι ι ℝ) 0 0 0 pk aNext = 0 := by
  simp [costToGoQuad_def]

/-- Pointwise expansion of the single-block target deviation loss
$\|d_s + B_s p_s + \epsilon_s^y - t\|_2^2$ into a quadratic form in $p_s$, a cross term, and the
price-independent residual $\|d_s + \epsilon_s^y - t\|_2^2$
(`appendix-a-proofs.tex` line 46). -/
theorem targetStageLoss_observedDemand_quadForm
    (ds : ι → ℝ) (Bs : Matrix ι ι ℝ) (ps εy t : ι → ℝ) :
    targetStageLoss (observedDemand ds Bs ps εy) t =
      ps ⬝ᵥ ((Bsᵀ * Bs) *ᵥ ps) + 2 * ((ds + εy - t) ⬝ᵥ (Bs *ᵥ ps)) +
        vecNormSq (ds + εy - t) := by
  have hobs : observedDemand ds Bs ps εy - t = (ds + εy - t) + Bs *ᵥ ps := by
    rw [observedDemand_def]
    abel
  have hquad : (Bs *ᵥ ps) ⬝ᵥ (Bs *ᵥ ps) = ps ⬝ᵥ ((Bsᵀ * Bs) *ᵥ ps) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm]
  rw [targetStageLoss_def, hobs, vecNormSq_def, vecNormSq_def, add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_comm (Bs *ᵥ ps) (ds + εy - t), hquad]
  ring

private lemma dotProduct_mulVec_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]

variable [DecidableEq ι]

private lemma matrix_isUnit_of_mul_eq_one {A B : Matrix ι ι ℝ} (h : A * B = 1) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  have hdet := congr_arg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

/-- Regularized Bellman Hessian matrix
$\lambda I + Q_{k,K} + B_k^\top B_k \in \mathbb{R}^{\iota \times \iota}$
appearing in Lemma 1 (, `appendix-a-proofs.tex` lines 34–36, 49). -/
def lindyHessian (lam : ℝ) (Q B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  lam • (1 : Matrix ι ι ℝ) + Q + Bᵀ * B

/-- Definitional unfolding of `lindyHessian lam Q B`. -/
lemma lindyHessian_def (lam : ℝ) (Q B : Matrix ι ι ℝ) :
    lindyHessian lam Q B = lam • (1 : Matrix ι ι ℝ) + Q + Bᵀ * B := by rfl

/-- Entry `(i, j)` of `lindyHessian lam Q B`. -/
@[simp, grind =] lemma lindyHessian_apply (lam : ℝ) (Q B : Matrix ι ι ℝ) (i j : ι) :
    lindyHessian lam Q B i j = (lam • (1 : Matrix ι ι ℝ) + Q + Bᵀ * B) i j := by rfl

/-- Decomposition `lindyHessian lam Q B = lam • 1 + (Q + Bᵀ * B)`. -/
theorem lindyHessian_eq_smul_one_add (lam : ℝ) (Q B : Matrix ι ι ℝ) :
    lindyHessian lam Q B = lam • (1 : Matrix ι ι ℝ) + (Q + Bᵀ * B) := by
  rw [lindyHessian_def, add_assoc]

/-- Symmetry of `lindyHessian lam Q B` whenever $Q$ is symmetric. -/
theorem isSymm_lindyHessian (lam : ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (B : Matrix ι ι ℝ) :
    (lindyHessian lam Q B).IsSymm := by
  rw [lindyHessian_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, hQ.eq, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Positive definiteness of `lindyHessian lam Q B` when $\lambda > 0$ and $Q \succeq 0$. -/
theorem posDef_lindyHessian {lam : ℝ} (hlam : 0 < lam) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (B : Matrix ι ι ℝ) :
    (lindyHessian lam Q B).PosDef := by
  rw [lindyHessian_eq_smul_one_add]
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef
    (hQ.add (Matrix.posSemidef_conjTranspose_mul_self B))

/-- Invertibility (`IsUnit`) of `lindyHessian lam Q B` when $\lambda > 0$ and $Q \succeq 0$. -/
theorem isUnit_lindyHessian {lam : ℝ} (hlam : 0 < lam) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (B : Matrix ι ι ℝ) :
    IsUnit (lindyHessian lam Q B) :=
  (posDef_lindyHessian hlam hQ B).isUnit

/-- Backward Riccati step for the quadratic cost-to-go matrix
$Q_{k-1,K} = \lambda I - \lambda^2 (\lambda I + Q_{k,K} + B_k^\top B_k)^{-1}$
(Appendix A, Lemma 1, , `appendix-a-proofs.tex` lines 34, 54, 73). -/
noncomputable def lindyQStep (lam : ℝ) (Q B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  lam • (1 : Matrix ι ι ℝ) - (lam ^ 2) • (lindyHessian lam Q B)⁻¹

/-- Definitional unfolding of `lindyQStep lam Q B`. -/
lemma lindyQStep_def (lam : ℝ) (Q B : Matrix ι ι ℝ) :
    lindyQStep lam Q B =
      lam • (1 : Matrix ι ι ℝ) - (lam ^ 2) • (lindyHessian lam Q B)⁻¹ := by rfl

/-- Entry `(i, j)` of `lindyQStep lam Q B`. -/
@[simp, grind =] lemma lindyQStep_apply (lam : ℝ) (Q B : Matrix ι ι ℝ) (i j : ι) :
    lindyQStep lam Q B i j =
      (lam • (1 : Matrix ι ι ℝ) - (lam ^ 2) • (lindyHessian lam Q B)⁻¹) i j := by rfl

/-- Symmetry of `lindyQStep lam Q B` whenever $Q$ is symmetric. -/
theorem isSymm_lindyQStep (lam : ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (B : Matrix ι ι ℝ) :
    (lindyQStep lam Q B).IsSymm := by
  have hH : (lindyHessian lam Q B).IsSymm := isSymm_lindyHessian lam hQ B
  rw [lindyQStep_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, hH.eq]

/-- Right-inverse factorized form of `lindyQStep`:
$\lambda I - \lambda^2 (\lambda I + Q + B^\top B)^{-1} =
  \lambda (Q + B^\top B)(\lambda I + Q + B^\top B)^{-1}$. -/
theorem lindyQStep_eq_smul_mul_inv (lam : ℝ) {Q B : Matrix ι ι ℝ}
    (hH : IsUnit (lindyHessian lam Q B)) :
    lindyQStep lam Q B = lam • ((Q + Bᵀ * B) * (lindyHessian lam Q B)⁻¹) := by
  set H := lindyHessian lam Q B
  have hHinv : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((H.isUnit_iff_isUnit_det).mp hH)
  have hQB : Q + Bᵀ * B = H - lam • (1 : Matrix ι ι ℝ) := by
    dsimp only [H]
    rw [lindyHessian_eq_smul_one_add, add_sub_cancel_left]
  rw [hQB, Matrix.sub_mul, hHinv, Matrix.smul_mul, Matrix.one_mul, smul_sub,
    smul_smul, ← sq, lindyQStep_def]

/-- Left-inverse factorized form of `lindyQStep`:
$\lambda I - \lambda^2 (\lambda I + Q + B^\top B)^{-1} =
  \lambda (\lambda I + Q + B^\top B)^{-1}(Q + B^\top B)$. -/
theorem lindyQStep_eq_smul_inv_mul (lam : ℝ) {Q B : Matrix ι ι ℝ}
    (hH : IsUnit (lindyHessian lam Q B)) :
    lindyQStep lam Q B = lam • ((lindyHessian lam Q B)⁻¹ * (Q + Bᵀ * B)) := by
  set H := lindyHessian lam Q B
  have hHinv : H⁻¹ * H = 1 :=
    Matrix.nonsing_inv_mul H ((H.isUnit_iff_isUnit_det).mp hH)
  have hQB : Q + Bᵀ * B = H - lam • (1 : Matrix ι ι ℝ) := by
    dsimp only [H]
    rw [lindyHessian_eq_smul_one_add, add_sub_cancel_left]
  rw [hQB, Matrix.mul_sub, hHinv, Matrix.mul_smul, Matrix.mul_one, smul_sub,
    smul_smul, ← sq, lindyQStep_def]

/-- Backward recursion for the bilinear demand-price cost-to-go matrix $R_{k-1,K}$, defined via
$R_{k-1,K}^\top = \lambda (\lambda I + Q_{k,K} + B_k^\top B_k)^{-1} (B_k^\top + R_{k,K}^\top A^d)$
(Appendix A, Lemma 1, , `appendix-a-proofs.tex` lines 35, 55, 74). -/
noncomputable def lindyRStep (lam : ℝ) (Ad Q R B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (lam • (lindyHessian lam Q B)⁻¹ * (Bᵀ + Rᵀ * Ad))ᵀ

/-- Definitional unfolding of `lindyRStep lam Ad Q R B`. -/
lemma lindyRStep_def (lam : ℝ) (Ad Q R B : Matrix ι ι ℝ) :
    lindyRStep lam Ad Q R B =
      (lam • (lindyHessian lam Q B)⁻¹ * (Bᵀ + Rᵀ * Ad))ᵀ := by rfl

/-- Entry `(i, j)` of `lindyRStep lam Ad Q R B`. -/
@[simp, grind =] lemma lindyRStep_apply (lam : ℝ) (Ad Q R B : Matrix ι ι ℝ) (i j : ι) :
    lindyRStep lam Ad Q R B i j =
      (lam • (lindyHessian lam Q B)⁻¹ * (Bᵀ + Rᵀ * Ad)) j i := by rfl

/-- Transpose identity recovering the direct formula for $R_{k-1,K}^\top$ in Lemma 1
(`appendix-a-proofs.tex` lines 35, 55, 74). -/
@[simp] theorem transpose_lindyRStep (lam : ℝ) (Ad Q R B : Matrix ι ι ℝ) :
    (lindyRStep lam Ad Q R B)ᵀ =
      lam • (lindyHessian lam Q B)⁻¹ * (Bᵀ + Rᵀ * Ad) :=
  Matrix.transpose_transpose _

/-- Backward recursion for the linear cost-to-go vector
$\tau_{k-1,K} = \lambda (\lambda I + Q_{k,K} + B_k^\top B_k)^{-1}
  (B_k^\top t + \tau_{k,K} - R_{k,K}^\top (I - A^d)\mu^d)$
(Appendix A, Lemma 1, , `appendix-a-proofs.tex` lines 36, 56, 75). -/
noncomputable def lindyTauStep
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (B : Matrix ι ι ℝ) : ι → ℝ :=
  (lam • (lindyHessian lam Q B)⁻¹) *ᵥ (Bᵀ *ᵥ t + τ - Rᵀ *ᵥ ((1 - Ad) *ᵥ μd))

/-- Definitional unfolding of `lindyTauStep lam Ad μd t Q R τ B`. -/
lemma lindyTauStep_def
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (B : Matrix ι ι ℝ) :
    lindyTauStep lam Ad μd t Q R τ B =
      (lam • (lindyHessian lam Q B)⁻¹) *ᵥ (Bᵀ *ᵥ t + τ - Rᵀ *ᵥ ((1 - Ad) *ᵥ μd)) := by rfl

/-- Coordinate `i` of `lindyTauStep lam Ad μd t Q R τ B`. -/
@[simp, grind =] lemma lindyTauStep_apply
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (B : Matrix ι ι ℝ) (i : ι) :
    lindyTauStep lam Ad μd t Q R τ B i =
      ((lam • (lindyHessian lam Q B)⁻¹) *ᵥ (Bᵀ *ᵥ t + τ - Rᵀ *ᵥ ((1 - Ad) *ᵥ μd))) i := by rfl

/-- Difference identity for $\tau_k - R_k^\top a_{k+1}^d$:
$\tau_k - R_k^\top a_{k+1}^d = \lambda (\lambda I + Q_{k+1} + B_{k+1}^\top B_{k+1})^{-1}
  (B_{k+1}^\top(t - a_{k+1}^d) + \tau_{k+1} - R_{k+1}^\top((I - A^d)\mu^d + A^d a_{k+1}^d))$
(Appendix A, proof of Theorem 2, `appendix-a-proofs.tex` lines 78–80). -/
theorem lindyTauStep_sub_transpose_lindyRStep_mulVec
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (QNext RNext : Matrix ι ι ℝ) (τNext : ι → ℝ) (BNext : Matrix ι ι ℝ)
    (aNext : ι → ℝ) :
    lindyTauStep lam Ad μd t QNext RNext τNext BNext -
        (lindyRStep lam Ad QNext RNext BNext)ᵀ *ᵥ aNext =
      (lam • (lindyHessian lam QNext BNext)⁻¹) *ᵥ
        (BNextᵀ *ᵥ (t - aNext) + τNext - RNextᵀ *ᵥ kalmanPredMean Ad μd aNext) := by
  rw [lindyTauStep_def, transpose_lindyRStep, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
  congr 1
  rw [kalmanPredMean_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_add]
  abel

/-- Backward recursion for the price-independent scalar offset $H_{s-1,K}$ in Lemma 1
(, `appendix-a-proofs.tex` line 52). -/
noncomputable def lindyHStep
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (H cs : ℝ) (B : Matrix ι ι ℝ) (aCur : ι → ℝ) : ℝ :=
  let w := Bᵀ *ᵥ (t - aCur) + τ - Rᵀ *ᵥ kalmanPredMean Ad μd aCur
  cs + H - w ⬝ᵥ ((lindyHessian lam Q B)⁻¹ *ᵥ w)

/-- Definitional unfolding of `lindyHStep lam Ad μd t Q R τ H cs B aCur`. -/
lemma lindyHStep_def
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (H cs : ℝ) (B : Matrix ι ι ℝ) (aCur : ι → ℝ) :
    lindyHStep lam Ad μd t Q R τ H cs B aCur =
      cs + H -
        (Bᵀ *ᵥ (t - aCur) + τ - Rᵀ *ᵥ kalmanPredMean Ad μd aCur) ⬝ᵥ
          ((lindyHessian lam Q B)⁻¹ *ᵥ
            (Bᵀ *ᵥ (t - aCur) + τ - Rᵀ *ᵥ kalmanPredMean Ad μd aCur)) := by rfl

/-- Optimal finite-horizon Bellman price update
$p_{s,K}^* = -(\lambda I + Q_{s,K} + B_s^\top B_s)^{-1}
  (B_s^\top a_s^d - B_s^\top t - \lambda p_{s-1} - \tau_{s,K}
    + R_{s,K}^\top [(I - A^d)\mu^d + A^d a_s^d])$
(Appendix A, proof of Lemma 1, `appendix-a-proofs.tex` line 49). -/
noncomputable def lindyBellmanOptPrice
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (B : Matrix ι ι ℝ)
    (pPrev aCur : ι → ℝ) : ι → ℝ :=
  - (lindyHessian lam Q B)⁻¹ *ᵥ
    (Bᵀ *ᵥ aCur - Bᵀ *ᵥ t - lam • pPrev - τ + Rᵀ *ᵥ ((1 - Ad) *ᵥ μd + Ad *ᵥ aCur))

/-- Definitional unfolding of `lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur`. -/
lemma lindyBellmanOptPrice_def
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (B : Matrix ι ι ℝ)
    (pPrev aCur : ι → ℝ) :
    lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur =
      - (lindyHessian lam Q B)⁻¹ *ᵥ
        (Bᵀ *ᵥ aCur - Bᵀ *ᵥ t - lam • pPrev - τ + Rᵀ *ᵥ ((1 - Ad) *ᵥ μd + Ad *ᵥ aCur)) := by rfl

/-- Coordinate `i` of `lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur`. -/
@[simp, grind =] lemma lindyBellmanOptPrice_apply
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (B : Matrix ι ι ℝ)
    (pPrev aCur : ι → ℝ) (i : ι) :
    lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur i =
      (- (lindyHessian lam Q B)⁻¹ *ᵥ
        (Bᵀ *ᵥ aCur - Bᵀ *ᵥ t - lam • pPrev - τ +
          Rᵀ *ᵥ ((1 - Ad) *ᵥ μd + Ad *ᵥ aCur))) i := by rfl

/-- Positive-sign representation of `lindyBellmanOptPrice`:
$p_{s,K}^* = (\lambda I + Q_{s,K} + B_s^\top B_s)^{-1}
  (\lambda p_{s-1} + B_s^\top(t - a_s^d) + \tau_{s,K} - R_{s,K}^\top a_{s+1|s-1}^d)$. -/
theorem lindyBellmanOptPrice_eq_inv_mulVec
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (B : Matrix ι ι ℝ)
    (pPrev aCur : ι → ℝ) :
    lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur =
      (lindyHessian lam Q B)⁻¹ *ᵥ
        (lam • pPrev + (Bᵀ *ᵥ (t - aCur) + τ - Rᵀ *ᵥ kalmanPredMean Ad μd aCur)) := by
  rw [lindyBellmanOptPrice_def, kalmanPredMean_def, Matrix.neg_mulVec, ← Matrix.mulVec_neg]
  congr 1
  rw [Matrix.mulVec_sub]
  abel

/-- First-order stationarity equation satisfied by `lindyBellmanOptPrice`:
$(\lambda I + Q_{s,K} + B_s^\top B_s) p_{s,K}^* =
  \lambda p_{s-1} + B_s^\top(t - a_s^d) + \tau_{s,K} - R_{s,K}^\top ((I - A^d)\mu^d + A^d a_s^d)$
(`appendix-a-proofs.tex` lines 49–50). -/
theorem lindyHessian_mulVec_lindyBellmanOptPrice
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    {Q : Matrix ι ι ℝ} (R : Matrix ι ι ℝ) (τ : ι → ℝ) (B : Matrix ι ι ℝ)
    (hH : IsUnit (lindyHessian lam Q B)) (pPrev aCur : ι → ℝ) :
    lindyHessian lam Q B *ᵥ lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur =
      lam • pPrev + (Bᵀ *ᵥ (t - aCur) + τ - Rᵀ *ᵥ kalmanPredMean Ad μd aCur) := by
  have hHinv : lindyHessian lam Q B * (lindyHessian lam Q B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (((lindyHessian lam Q B).isUnit_iff_isUnit_det).mp hH)
  rw [lindyBellmanOptPrice_eq_inv_mulVec, Matrix.mulVec_mulVec, hHinv, Matrix.one_mulVec]

/-- Linear relation multiplying `lindyBellmanOptPrice` by $\lambda$:
$\lambda p_{k+1}^* = (\lambda p_k - Q_k p_k) + (\tau_k - R_k^\top a_{k+1}^d)$. -/
theorem smul_lindyBellmanOptPrice_eq
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (QNext RNext : Matrix ι ι ℝ) (τNext : ι → ℝ) (BNext : Matrix ι ι ℝ)
    (pk aNext : ι → ℝ) :
    lam • lindyBellmanOptPrice lam Ad μd t QNext RNext τNext BNext pk aNext =
      (lam • pk - lindyQStep lam QNext BNext *ᵥ pk) +
        (lindyTauStep lam Ad μd t QNext RNext τNext BNext -
          (lindyRStep lam Ad QNext RNext BNext)ᵀ *ᵥ aNext) := by
  rw [lindyBellmanOptPrice_eq_inv_mulVec, ← Matrix.smul_mulVec, Matrix.mulVec_add,
    ← lindyTauStep_sub_transpose_lindyRStep_mulVec, lindyQStep_def, Matrix.sub_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.one_mulVec, smul_smul, ← sq]
  abel

/-- One-step conditional expected Bellman objective at stage $s$:
$p_s^\top (B_s^\top B_s) p_s + 2 (a_s^d - t)^\top B_s p_s + c_s + \lambda \|p_s - p_{s-1}\|_2^2 +
  J_{s,K}(p_s, (I - A^d)\mu^d + A^d a_s^d)$
(Appendix A, proof of Lemma 1, `appendix-a-proofs.tex` lines 45–47). -/
def lindyBellmanObj
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (H cs : ℝ) (B : Matrix ι ι ℝ)
    (pPrev aCur ps : ι → ℝ) : ℝ :=
  ps ⬝ᵥ ((Bᵀ * B) *ᵥ ps) + 2 * ((aCur - t) ⬝ᵥ (B *ᵥ ps)) + cs +
    lam * priceFluctStageLoss ps pPrev +
    costToGoQuad Q R τ H ps (kalmanPredMean Ad μd aCur)

/-- Definitional unfolding of `lindyBellmanObj`. -/
lemma lindyBellmanObj_def
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R : Matrix ι ι ℝ) (τ : ι → ℝ) (H cs : ℝ) (B : Matrix ι ι ℝ)
    (pPrev aCur ps : ι → ℝ) :
    lindyBellmanObj lam Ad μd t Q R τ H cs B pPrev aCur ps =
      ps ⬝ᵥ ((Bᵀ * B) *ᵥ ps) + 2 * ((aCur - t) ⬝ᵥ (B *ᵥ ps)) + cs +
        lam * priceFluctStageLoss ps pPrev +
        costToGoQuad Q R τ H ps (kalmanPredMean Ad μd aCur) := by rfl

/-- Exact dynamic programming completion-of-squares identity (Appendix A, Lemma 1,
, `appendix-a-proofs.tex` lines 45–57): for any candidate price vector
$p_s$, the one-step conditional expected Bellman objective decomposes into the updated quadratic
cost-to-go $J_{s-1,K}(p_{s-1}, a_s^d)$ plus the quadratic deviation form
$(p_s - p_{s,K}^*)^\top (\lambda I + Q_{s,K} + B_s^\top B_s)(p_s - p_{s,K}^*)$. -/
theorem lindyBellmanObj_eq_costToGoQuad_add_quad
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (R : Matrix ι ι ℝ) (τ : ι → ℝ) (H cs : ℝ)
    (B : Matrix ι ι ℝ) (hH : IsUnit (lindyHessian lam Q B))
    (pPrev aCur ps : ι → ℝ) :
    lindyBellmanObj lam Ad μd t Q R τ H cs B pPrev aCur ps =
      costToGoQuad (lindyQStep lam Q B) (lindyRStep lam Ad Q R B)
        (lindyTauStep lam Ad μd t Q R τ B)
        (lindyHStep lam Ad μd t Q R τ H cs B aCur) pPrev aCur +
      (ps - lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur) ⬝ᵥ
        (lindyHessian lam Q B *ᵥ
          (ps - lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur)) := by
  set Hmat := lindyHessian lam Q B
  set w := Bᵀ *ᵥ (t - aCur) + τ - Rᵀ *ᵥ kalmanPredMean Ad μd aCur
  set b := lam • pPrev + w
  set pOpt := lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur
  have hHsymm : Hmat.IsSymm := isSymm_lindyHessian lam hQ B
  have hHinvsymm : Hmat⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hHsymm.eq]
  have hpOpt_eq : pOpt = Hmat⁻¹ *ᵥ b :=
    lindyBellmanOptPrice_eq_inv_mulVec lam Ad μd t Q R τ B pPrev aCur
  have hHpOpt : Hmat *ᵥ pOpt = b :=
    lindyHessian_mulVec_lindyBellmanOptPrice lam Ad μd t R τ B hH pPrev aCur
  have hquad_ps :
      ps ⬝ᵥ ((Bᵀ * B) *ᵥ ps) + lam * (ps ⬝ᵥ ps) + ps ⬝ᵥ (Q *ᵥ ps) =
        ps ⬝ᵥ (Hmat *ᵥ ps) := by
    dsimp only [Hmat]
    rw [lindyHessian_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hlin_B : (aCur - t) ⬝ᵥ (B *ᵥ ps) = - ((Bᵀ *ᵥ (t - aCur)) ⬝ᵥ ps) := by
    have hsub : aCur - t = -(t - aCur) := by abel
    rw [hsub, neg_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hlin_R :
      kalmanPredMean Ad μd aCur ⬝ᵥ (R *ᵥ ps) =
        (Rᵀ *ᵥ kalmanPredMean Ad μd aCur) ⬝ᵥ ps := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hfluct :
      priceFluctStageLoss ps pPrev =
        ps ⬝ᵥ ps - 2 * (pPrev ⬝ᵥ ps) + pPrev ⬝ᵥ pPrev := by
    rw [priceFluctStageLoss_def, vecNormSq_def, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, dotProduct_comm ps pPrev]
    ring
  have hobj_expand :
      lindyBellmanObj lam Ad μd t Q R τ H cs B pPrev aCur ps =
        ps ⬝ᵥ (Hmat *ᵥ ps) - 2 * (b ⬝ᵥ ps) +
          (cs + H + lam * (pPrev ⬝ᵥ pPrev)) := by
    rw [lindyBellmanObj_def, costToGoQuad_def, hfluct, hlin_B, hlin_R]
    have hb_dot :
        b ⬝ᵥ ps =
          lam * (pPrev ⬝ᵥ ps) + (Bᵀ *ᵥ (t - aCur)) ⬝ᵥ ps + τ ⬝ᵥ ps -
            (Rᵀ *ᵥ kalmanPredMean Ad μd aCur) ⬝ᵥ ps := by
      dsimp only [b, w]
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, sub_dotProduct, add_dotProduct]
      ring
    rw [hb_dot, ← hquad_ps]
    ring
  have hcomp_sq :
      (ps - pOpt) ⬝ᵥ (Hmat *ᵥ (ps - pOpt)) =
        ps ⬝ᵥ (Hmat *ᵥ ps) - 2 * (b ⬝ᵥ ps) + b ⬝ᵥ (Hmat⁻¹ *ᵥ b) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_mulVec_of_isSymm hHsymm pOpt ps, hHpOpt, dotProduct_comm ps b,
      dotProduct_comm pOpt b, hpOpt_eq]
    ring
  have hb_quad :
      b ⬝ᵥ (Hmat⁻¹ *ᵥ b) =
        (lam ^ 2) * (pPrev ⬝ᵥ (Hmat⁻¹ *ᵥ pPrev)) +
          2 * (((lam • Hmat⁻¹) *ᵥ w) ⬝ᵥ pPrev) + w ⬝ᵥ (Hmat⁻¹ *ᵥ w) := by
    have hsymm_pw : pPrev ⬝ᵥ (Hmat⁻¹ *ᵥ w) = (Hmat⁻¹ *ᵥ w) ⬝ᵥ pPrev := by
      rw [dotProduct_comm pPrev (Hmat⁻¹ *ᵥ w)]
    have hsymm_wp : w ⬝ᵥ (Hmat⁻¹ *ᵥ pPrev) = (Hmat⁻¹ *ᵥ w) ⬝ᵥ pPrev :=
      dotProduct_mulVec_of_isSymm hHinvsymm w pPrev
    dsimp only [b]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      Matrix.mulVec_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, hsymm_pw, hsymm_wp, Matrix.smul_mulVec, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  have hw_decomp :
      (((lam • Hmat⁻¹) *ᵥ w) ⬝ᵥ pPrev) =
        lindyTauStep lam Ad μd t Q R τ B ⬝ᵥ pPrev -
          aCur ⬝ᵥ (lindyRStep lam Ad Q R B *ᵥ pPrev) := by
    have h1 := (lindyTauStep_sub_transpose_lindyRStep_mulVec lam Ad μd t Q R τ B aCur).symm
    have hR_dot :
        ((lindyRStep lam Ad Q R B)ᵀ *ᵥ aCur) ⬝ᵥ pPrev =
          aCur ⬝ᵥ (lindyRStep lam Ad Q R B *ᵥ pPrev) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    dsimp only [Hmat, w]
    rw [h1, sub_dotProduct, hR_dot]
  have hcost_prev :
      costToGoQuad (lindyQStep lam Q B) (lindyRStep lam Ad Q R B)
          (lindyTauStep lam Ad μd t Q R τ B)
          (lindyHStep lam Ad μd t Q R τ H cs B aCur) pPrev aCur =
        cs + H + lam * (pPrev ⬝ᵥ pPrev) - b ⬝ᵥ (Hmat⁻¹ *ᵥ b) := by
    have hQ_dot :
        pPrev ⬝ᵥ (lindyQStep lam Q B *ᵥ pPrev) =
          lam * (pPrev ⬝ᵥ pPrev) - (lam ^ 2) * (pPrev ⬝ᵥ (Hmat⁻¹ *ᵥ pPrev)) := by
      rw [lindyQStep_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
    have hHStep_eq :
        lindyHStep lam Ad μd t Q R τ H cs B aCur = cs + H - w ⬝ᵥ (Hmat⁻¹ *ᵥ w) := by rfl
    rw [costToGoQuad_def, hQ_dot, hHStep_eq, hb_quad, hw_decomp]
    ring
  linarith

/-- Minimum value of the one-step Bellman objective attained at `lindyBellmanOptPrice`
(Appendix A, Lemma 1, `appendix-a-proofs.tex` lines 51–52). -/
theorem lindyBellmanObj_eval_opt
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (R : Matrix ι ι ℝ) (τ : ι → ℝ) (H cs : ℝ)
    (B : Matrix ι ι ℝ) (hH : IsUnit (lindyHessian lam Q B))
    (pPrev aCur : ι → ℝ) :
    lindyBellmanObj lam Ad μd t Q R τ H cs B pPrev aCur
        (lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur) =
      costToGoQuad (lindyQStep lam Q B) (lindyRStep lam Ad Q R B)
        (lindyTauStep lam Ad μd t Q R τ B)
        (lindyHStep lam Ad μd t Q R τ H cs B aCur) pPrev aCur := by
  rw [lindyBellmanObj_eq_costToGoQuad_add_quad lam Ad μd t hQ R τ H cs B hH pPrev aCur,
    sub_self, Matrix.mulVec_zero, dotProduct_zero, add_zero]

/-- Global optimality of `lindyBellmanOptPrice` when $\lambda > 0$ and $Q \succeq 0$. -/
theorem lindyBellmanObj_opt_le
    {lam : ℝ} (hlam : 0 < lam) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (R : Matrix ι ι ℝ) (τ : ι → ℝ) (H cs : ℝ)
    (B : Matrix ι ι ℝ) (pPrev aCur ps : ι → ℝ) :
    lindyBellmanObj lam Ad μd t Q R τ H cs B pPrev aCur
        (lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur) ≤
      lindyBellmanObj lam Ad μd t Q R τ H cs B pPrev aCur ps := by
  have hHpos : (lindyHessian lam Q B).PosDef := posDef_lindyHessian hlam hQ B
  rw [lindyBellmanObj_eval_opt lam Ad μd t hQ.isHermitian.isSymm R τ H cs B hHpos.isUnit,
    lindyBellmanObj_eq_costToGoQuad_add_quad lam Ad μd t hQ.isHermitian.isSymm R τ H cs B
      hHpos.isUnit pPrev aCur ps]
  exact le_add_of_nonneg_right
    (hHpos.posSemidef.dotProduct_mulVec_nonneg
      (ps - lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur))

/-- Uniqueness of the global minimizer `lindyBellmanOptPrice` when $\lambda > 0$ and
$Q \succeq 0$. -/
theorem lindyBellmanObj_eq_opt_iff
    {lam : ℝ} (hlam : 0 < lam) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (R : Matrix ι ι ℝ) (τ : ι → ℝ) (H cs : ℝ)
    (B : Matrix ι ι ℝ) (pPrev aCur ps : ι → ℝ) :
    lindyBellmanObj lam Ad μd t Q R τ H cs B pPrev aCur ps =
      lindyBellmanObj lam Ad μd t Q R τ H cs B pPrev aCur
        (lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur) ↔
      ps = lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur := by
  have hHpos : (lindyHessian lam Q B).PosDef := posDef_lindyHessian hlam hQ B
  rw [lindyBellmanObj_eval_opt lam Ad μd t hQ.isHermitian.isSymm R τ H cs B hHpos.isUnit,
    lindyBellmanObj_eq_costToGoQuad_add_quad lam Ad μd t hQ.isHermitian.isSymm R τ H cs B
      hHpos.isUnit pPrev aCur ps, add_eq_left]
  set d := ps - lindyBellmanOptPrice lam Ad μd t Q R τ B pPrev aCur
  constructor
  · intro hd
    have hd0 : d = 0 := by
      by_contra hne
      exact (ne_of_gt (hHpos.dotProduct_mulVec_pos hne)) hd
    exact sub_eq_zero.mp hd0
  · intro hps
    have hd0 : d = 0 := sub_eq_zero.mpr hps
    simp [hd0]

/-- Variational quadratic form identity for `lindyQStep`: for any vector $p$,
$p^\top (\mathrm{lindyQStep}\ \lambda\ Q\ B) p =
  (p^*)^\top (Q + B^\top B) p^* + \lambda \|p^* - p\|_2^2$,
where $p^* = \lambda (\lambda I + Q + B^\top B)^{-1} p$. -/
theorem dotProduct_lindyQStep_mulVec_eq
    (lam : ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (B : Matrix ι ι ℝ)
    (hH : IsUnit (lindyHessian lam Q B)) (p : ι → ℝ) :
    p ⬝ᵥ (lindyQStep lam Q B *ᵥ p) =
      let pOpt := lindyBellmanOptPrice lam 0 0 0 Q 0 0 B p 0
      pOpt ⬝ᵥ ((Q + Bᵀ * B) *ᵥ pOpt) + lam * priceFluctStageLoss pOpt p := by
  set pOpt := lindyBellmanOptPrice lam 0 0 0 Q 0 0 B p 0
  have hEval :=
    lindyBellmanObj_eval_opt lam 0 0 0 hQ 0 0 0 0 B hH p 0
  have hLHS :
      lindyBellmanObj lam 0 0 0 Q 0 0 0 0 B p 0 pOpt =
        pOpt ⬝ᵥ ((Q + Bᵀ * B) *ᵥ pOpt) + lam * priceFluctStageLoss pOpt p := by
    rw [lindyBellmanObj_def, costToGoQuad_def, Matrix.add_mulVec, dotProduct_add]
    simp [Matrix.zero_mulVec]
    ring
  have hRHS :
      costToGoQuad (lindyQStep lam Q B) (lindyRStep lam 0 Q 0 B)
          (lindyTauStep lam 0 0 0 Q 0 0 B)
          (lindyHStep lam 0 0 0 Q 0 0 0 0 B 0) p 0 =
        p ⬝ᵥ (lindyQStep lam Q B *ᵥ p) := by
    rw [costToGoQuad_def, lindyTauStep_def, lindyHStep_def, kalmanPredMean_def]
    simp [Matrix.mulVec_zero]
  change p ⬝ᵥ (lindyQStep lam Q B *ᵥ p) =
    pOpt ⬝ᵥ ((Q + Bᵀ * B) *ᵥ pOpt) + lam * priceFluctStageLoss pOpt p
  linarith

/-- Positive semidefiniteness of `lindyQStep lam Q B` when $\lambda > 0$ and $Q \succeq 0$. -/
theorem posSemidef_lindyQStep {lam : ℝ} (hlam : 0 < lam) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (B : Matrix ι ι ℝ) :
    (lindyQStep lam Q B).PosSemidef := by
  have hH : IsUnit (lindyHessian lam Q B) := isUnit_lindyHessian hlam hQ B
  have hQB : (Q + Bᵀ * B).PosSemidef :=
    hQ.add (Matrix.posSemidef_conjTranspose_mul_self B)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_lindyQStep lam hQ.isHermitian.isSymm B))
    fun p ↦ ?_
  change p ⬝ᵥ (lindyQStep lam Q B *ᵥ p) ≥ 0
  rw [dotProduct_lindyQStep_mulVec_eq lam hQ.isHermitian.isSymm B hH p]
  exact add_nonneg (hQB.dotProduct_mulVec_nonneg _)
    (mul_nonneg hlam.le (priceFluctStageLoss_nonneg _ p))

/-- Positive definiteness of `lindyQStep lam Q B` when $\lambda > 0$, $Q \succeq 0$, and
$Q + B^\top B \succ 0$ (Theorem 2, `optimal-policy.tex` line 153). -/
theorem posDef_lindyQStep {lam : ℝ} (hlam : 0 < lam) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) {B : Matrix ι ι ℝ} (hQB : (Q + Bᵀ * B).PosDef) :
    (lindyQStep lam Q B).PosDef := by
  have hH : IsUnit (lindyHessian lam Q B) := isUnit_lindyHessian hlam hQ B
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_lindyQStep lam hQ.isHermitian.isSymm B),
      fun p hp ↦ ?_⟩
  change 0 < p ⬝ᵥ (lindyQStep lam Q B *ᵥ p)
  rw [dotProduct_lindyQStep_mulVec_eq lam hQ.isHermitian.isSymm B hH p]
  set pOpt := lindyBellmanOptPrice lam 0 0 0 Q 0 0 B p 0
  by_cases hpOpt : pOpt = 0
  · have hfluct_pos : 0 < priceFluctStageLoss pOpt p := by
      by_contra hle
      have h0 : priceFluctStageLoss pOpt p = 0 :=
        le_antisymm (not_lt.mp hle) (priceFluctStageLoss_nonneg pOpt p)
      have hpp : pOpt = p := (priceFluctStageLoss_eq_zero_iff pOpt p).mp h0
      exact hp (hpp.symm.trans hpOpt)
    have hquad0 : pOpt ⬝ᵥ ((Q + Bᵀ * B) *ᵥ pOpt) = 0 := by simp [hpOpt]
    linarith [mul_pos hlam hfluct_pos]
  · have hquad_pos : 0 < pOpt ⬝ᵥ ((Q + Bᵀ * B) *ᵥ pOpt) :=
      hQB.dotProduct_mulVec_pos hpOpt
    have hfluct_nonneg : 0 ≤ lam * priceFluctStageLoss pOpt p :=
      mul_nonneg hlam.le (priceFluctStageLoss_nonneg pOpt p)
    linarith

end DynamicProgrammingLemma1

/-! ### Section 3.2 Theorem 2: Regularized Price Update, Aim Price, and Market-Clearing Price -/

section RegularizedPolicyTheorem2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Aim price $\mathrm{aim}_k = Q_k^{-1}(\tau_k - R_k^\top a_{k+1}^d)$ expressed in terms of the
cost-to-go coefficients $(Q_k, R_k, \tau_k)$ and predicted next-block demand $a_{k+1}^d$
(Appendix A, proof of Theorem 2, `appendix-a-proofs.tex` line 70). -/
noncomputable def lindyAimFromCoeffs
    (Qk Rk : Matrix ι ι ℝ) (τk aNext : ι → ℝ) : ι → ℝ :=
  Qk⁻¹ *ᵥ (τk - Rkᵀ *ᵥ aNext)

/-- Definitional unfolding of `lindyAimFromCoeffs Qk Rk τk aNext`. -/
lemma lindyAimFromCoeffs_def
    (Qk Rk : Matrix ι ι ℝ) (τk aNext : ι → ℝ) :
    lindyAimFromCoeffs Qk Rk τk aNext = Qk⁻¹ *ᵥ (τk - Rkᵀ *ᵥ aNext) := by rfl

/-- Coordinate `i` of `lindyAimFromCoeffs Qk Rk τk aNext`. -/
@[simp, grind =] lemma lindyAimFromCoeffs_apply
    (Qk Rk : Matrix ι ι ℝ) (τk aNext : ι → ℝ) (i : ι) :
    lindyAimFromCoeffs Qk Rk τk aNext i = (Qk⁻¹ *ᵥ (τk - Rkᵀ *ᵥ aNext)) i := by rfl

/-- Multiplication of `lindyAimFromCoeffs Qk Rk τk aNext` by an invertible matrix $Q_k$ recovers
$\tau_k - R_k^\top a_{k+1}^d$. -/
theorem mulVec_lindyAimFromCoeffs
    {Qk : Matrix ι ι ℝ} (hQ : IsUnit Qk) (Rk : Matrix ι ι ℝ) (τk aNext : ι → ℝ) :
    Qk *ᵥ lindyAimFromCoeffs Qk Rk τk aNext = τk - Rkᵀ *ᵥ aNext := by
  have hQinv : Qk * Qk⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Qk ((Qk.isUnit_iff_isUnit_det).mp hQ)
  rw [lindyAimFromCoeffs_def, Matrix.mulVec_mulVec, hQinv, Matrix.one_mulVec]

/-- Regularized optimal price update rule
$p_{k+1}^* = (I - \lambda^{-1} Q_k) p_k + (\lambda^{-1} Q_k)\,\mathrm{aim}_k$
(Section 3.2, Theorem 2, , Eq. (7) ,
`appendix-a-proofs.tex` line 69). -/
noncomputable def lindyRegularizedUpdate
    (lam : ℝ) (Qk : Matrix ι ι ℝ) (pk aimk : ι → ℝ) : ι → ℝ :=
  ((1 : Matrix ι ι ℝ) - lam⁻¹ • Qk) *ᵥ pk + (lam⁻¹ • Qk) *ᵥ aimk

/-- Definitional unfolding of `lindyRegularizedUpdate lam Qk pk aimk`. -/
lemma lindyRegularizedUpdate_def
    (lam : ℝ) (Qk : Matrix ι ι ℝ) (pk aimk : ι → ℝ) :
    lindyRegularizedUpdate lam Qk pk aimk =
      ((1 : Matrix ι ι ℝ) - lam⁻¹ • Qk) *ᵥ pk + (lam⁻¹ • Qk) *ᵥ aimk := by rfl

/-- Coordinate `i` of `lindyRegularizedUpdate lam Qk pk aimk`. -/
@[simp, grind =] lemma lindyRegularizedUpdate_apply
    (lam : ℝ) (Qk : Matrix ι ι ℝ) (pk aimk : ι → ℝ) (i : ι) :
    lindyRegularizedUpdate lam Qk pk aimk i =
      (((1 : Matrix ι ι ℝ) - lam⁻¹ • Qk) *ᵥ pk) i + ((lam⁻¹ • Qk) *ᵥ aimk) i := by rfl

/-- Fixed-point property: when $p_k = \mathrm{aim}_k$, `lindyRegularizedUpdate` leaves the price
unchanged. -/
@[simp] theorem lindyRegularizedUpdate_self
    (lam : ℝ) (Qk : Matrix ι ι ℝ) (pk : ι → ℝ) :
    lindyRegularizedUpdate lam Qk pk pk = pk := by
  rw [lindyRegularizedUpdate_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]

/-- Envelope gradient identity connecting the cost-to-go partial derivative in $p_k$ to the price
increment $p_{k+1}^* - p_k$:
$2 Q_k p_k - 2 \tau_k + 2 R_k^\top a_{k+1}^d = - 2 \lambda (p_{k+1}^* - p_k)$
(Appendix A, proof of Theorem 2, `appendix-a-proofs.tex` line 67). -/
theorem lindyCostToGo_grad_eq
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (QNext RNext : Matrix ι ι ℝ) (τNext : ι → ℝ) (BNext : Matrix ι ι ℝ)
    (pk aNext : ι → ℝ) :
    let Qk := lindyQStep lam QNext BNext
    let Rk := lindyRStep lam Ad QNext RNext BNext
    let τk := lindyTauStep lam Ad μd t QNext RNext τNext BNext
    let pOpt := lindyBellmanOptPrice lam Ad μd t QNext RNext τNext BNext pk aNext
    (2 : ℝ) • (Qk *ᵥ pk) - (2 : ℝ) • τk + (2 : ℝ) • (Rkᵀ *ᵥ aNext) =
      - ((2 * lam) • (pOpt - pk)) := by
  intro Qk Rk τk pOpt
  have hStep :
      Qk *ᵥ pk - τk + Rkᵀ *ᵥ aNext = - (lam • (pOpt - pk)) := by
    have h1 := smul_lindyBellmanOptPrice_eq lam Ad μd t QNext RNext τNext BNext pk aNext
    dsimp only [Qk, Rk, τk, pOpt]
    rw [smul_sub, h1]
    abel
  calc
    (2 : ℝ) • (Qk *ᵥ pk) - (2 : ℝ) • τk + (2 : ℝ) • (Rkᵀ *ᵥ aNext) =
        (2 : ℝ) • (Qk *ᵥ pk - τk + Rkᵀ *ᵥ aNext) := by
      rw [smul_add, smul_sub]
    _ = - ((2 * lam) • (pOpt - pk)) := by
      rw [hStep, smul_neg, ← mul_smul]

/-- Equivalence between the Bellman optimal price `lindyBellmanOptPrice` and the Theorem 2
regularized convex-combination price update `lindyRegularizedUpdate` Eq. (7)
(, `appendix-a-proofs.tex` lines 67–70). -/
theorem lindyBellmanOptPrice_eq_lindyRegularizedUpdate
    {lam : ℝ} (hlam : lam ≠ 0) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (QNext RNext : Matrix ι ι ℝ) (τNext : ι → ℝ) (BNext : Matrix ι ι ℝ)
    (hQk : IsUnit (lindyQStep lam QNext BNext))
    (pk aNext : ι → ℝ) :
    let Qk := lindyQStep lam QNext BNext
    let Rk := lindyRStep lam Ad QNext RNext BNext
    let τk := lindyTauStep lam Ad μd t QNext RNext τNext BNext
    lindyBellmanOptPrice lam Ad μd t QNext RNext τNext BNext pk aNext =
      lindyRegularizedUpdate lam Qk pk (lindyAimFromCoeffs Qk Rk τk aNext) := by
  intro Qk Rk τk
  have hStep :
      lam • lindyBellmanOptPrice lam Ad μd t QNext RNext τNext BNext pk aNext =
        (lam • pk - Qk *ᵥ pk) + (τk - Rkᵀ *ᵥ aNext) :=
    smul_lindyBellmanOptPrice_eq lam Ad μd t QNext RNext τNext BNext pk aNext
  have hAim : τk - Rkᵀ *ᵥ aNext = Qk *ᵥ lindyAimFromCoeffs Qk Rk τk aNext :=
    (mulVec_lindyAimFromCoeffs hQk Rk τk aNext).symm
  have hSmul := congr_arg (fun v : ι → ℝ ↦ lam⁻¹ • v) hStep
  rw [inv_smul_smul₀ hlam, hAim, smul_add, smul_sub, inv_smul_smul₀ hlam] at hSmul
  rw [hSmul, lindyRegularizedUpdate_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec]

/-- Inverse of `lindyQStep`:
$Q_k^{-1} = \lambda^{-1} (Q_{k+1} + B_{k+1}^\top B_{k+1})^{-1}
  (\lambda I + Q_{k+1} + B_{k+1}^\top B_{k+1})$
(Appendix A, proof of Theorem 2, `appendix-a-proofs.tex` line 77). -/
theorem inv_lindyQStep
    {lam : ℝ} (hlam : lam ≠ 0) {QNext BNext : Matrix ι ι ℝ}
    (hQB : IsUnit (QNext + BNextᵀ * BNext))
    (hH : IsUnit (lindyHessian lam QNext BNext)) :
    (lindyQStep lam QNext BNext)⁻¹ =
      lam⁻¹ • ((QNext + BNextᵀ * BNext)⁻¹ * lindyHessian lam QNext BNext) := by
  set H := lindyHessian lam QNext BNext
  set M := QNext + BNextᵀ * BNext
  have hHinv : H⁻¹ * H = 1 :=
    Matrix.nonsing_inv_mul H ((H.isUnit_iff_isUnit_det).mp hH)
  have hMinv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((M.isUnit_iff_isUnit_det).mp hQB)
  refine Matrix.inv_eq_right_inv ?_
  rw [lindyQStep_eq_smul_inv_mul lam hH, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hlam, one_smul]
  calc
    H⁻¹ * M * (M⁻¹ * H) = H⁻¹ * (M * M⁻¹) * H := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hMinv, Matrix.mul_one, hHinv]

/-- Invertibility (`IsUnit`) of `lindyQStep lam QNext BNext` when $\lambda \ne 0$,
$Q_{\mathrm{next}} + B_{\mathrm{next}}^\top B_{\mathrm{next}}$ is invertible, and
`lindyHessian lam QNext BNext` is invertible. -/
theorem isUnit_lindyQStep
    {lam : ℝ} (hlam : lam ≠ 0) {QNext BNext : Matrix ι ι ℝ}
    (hQB : IsUnit (QNext + BNextᵀ * BNext))
    (hH : IsUnit (lindyHessian lam QNext BNext)) :
    IsUnit (lindyQStep lam QNext BNext) := by
  have hR :
      lindyQStep lam QNext BNext *
        (lam⁻¹ • ((QNext + BNextᵀ * BNext)⁻¹ * lindyHessian lam QNext BNext)) = 1 := by
    set H := lindyHessian lam QNext BNext
    set M := QNext + BNextᵀ * BNext
    have hHinv : H⁻¹ * H = 1 :=
      Matrix.nonsing_inv_mul H ((H.isUnit_iff_isUnit_det).mp hH)
    have hMinv : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv M ((M.isUnit_iff_isUnit_det).mp hQB)
    rw [lindyQStep_eq_smul_inv_mul lam hH, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ hlam, one_smul]
    calc
      H⁻¹ * M * (M⁻¹ * H) = H⁻¹ * (M * M⁻¹) * H := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMinv, Matrix.mul_one, hHinv]
  exact matrix_isUnit_of_mul_eq_one hR

/-- One-step reduction of the aim price before splitting into market-clearing and future aim
terms (`appendix-a-proofs.tex` line 84):
$\mathrm{aim}_k = (Q_{k+1} + B_{k+1}^\top B_{k+1})^{-1}
  (B_{k+1}^\top(t - a_{k+1}^d) + \tau_{k+1} - R_{k+1}^\top((I - A^d)\mu^d + A^d a_{k+1}^d))$. -/
theorem lindyAimFromCoeffs_step_eq
    {lam : ℝ} (hlam : lam ≠ 0) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    {QNext : Matrix ι ι ℝ} (RNext : Matrix ι ι ℝ) (τNext : ι → ℝ)
    {BNext : Matrix ι ι ℝ}
    (hQB : IsUnit (QNext + BNextᵀ * BNext))
    (hH : IsUnit (lindyHessian lam QNext BNext))
    (aNext : ι → ℝ) :
    lindyAimFromCoeffs (lindyQStep lam QNext BNext)
        (lindyRStep lam Ad QNext RNext BNext)
        (lindyTauStep lam Ad μd t QNext RNext τNext BNext) aNext =
      (QNext + BNextᵀ * BNext)⁻¹ *ᵥ
        (BNextᵀ *ᵥ (t - aNext) + τNext - RNextᵀ *ᵥ kalmanPredMean Ad μd aNext) := by
  set H := lindyHessian lam QNext BNext
  have hHinv : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((H.isUnit_iff_isUnit_det).mp hH)
  rw [lindyAimFromCoeffs_def, inv_lindyQStep hlam hQB hH,
    lindyTauStep_sub_transpose_lindyRStep_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam, one_smul,
    Matrix.mul_assoc, hHinv, Matrix.mul_one]

/-- Market-clearing price $\bar{p}_s \triangleq B_s^{-1}(t - a_s^d)$ at block $s$ matching
conditional expected demand to the target $t$
(Section 3.2, Theorem 2, `optimal-policy.tex` lines 160–161; Appendix A,
`appendix-a-proofs.tex` line 87). -/
noncomputable def marketClearingPrice
    (Bs : Matrix ι ι ℝ) (t aDemand : ι → ℝ) : ι → ℝ :=
  Bs⁻¹ *ᵥ (t - aDemand)

/-- Definitional unfolding of `marketClearingPrice Bs t aDemand`. -/
lemma marketClearingPrice_def
    (Bs : Matrix ι ι ℝ) (t aDemand : ι → ℝ) :
    marketClearingPrice Bs t aDemand = Bs⁻¹ *ᵥ (t - aDemand) := by rfl

/-- Coordinate `i` of `marketClearingPrice Bs t aDemand`. -/
@[simp, grind =] lemma marketClearingPrice_apply
    (Bs : Matrix ι ι ℝ) (t aDemand : ι → ℝ) (i : ι) :
    marketClearingPrice Bs t aDemand i = (Bs⁻¹ *ᵥ (t - aDemand)) i := by rfl

/-- Market-clearing specification
$\mathbf{E}[y_s \mid I_k, p_s = \bar{p}_s] = a_s^d + B_s \bar{p}_s = t$
when $B_s$ is invertible (`optimal-policy.tex` line 161, `appendix-a-proofs.tex` line 87). -/
theorem marketClearingPrice_spec
    {Bs : Matrix ι ι ℝ} (hB : IsUnit Bs) (t aDemand : ι → ℝ) :
    aDemand + Bs *ᵥ marketClearingPrice Bs t aDemand = t := by
  have hBinv : Bs * Bs⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Bs ((Bs.isUnit_iff_isUnit_det).mp hB)
  rw [marketClearingPrice_def, Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec,
    add_sub_cancel]

/-- Zero-noise observed demand at `marketClearingPrice` equals the target vector $t$. -/
theorem observedDemand_marketClearingPrice_zero
    {Bs : Matrix ι ι ℝ} (hB : IsUnit Bs) (t aDemand : ι → ℝ) :
    observedDemand aDemand Bs (marketClearingPrice Bs t aDemand) 0 = t := by
  rw [observedDemand_def, add_zero, marketClearingPrice_spec hB]

/-- Weight matrix $Z_s \triangleq (Q_s + B_s^\top B_s)^{-1} Q_s$ governing the geometric decay of
future market-clearing prices in the aim price (Section 3.2, Theorem 2, `optimal-policy.tex`
line 159). -/
noncomputable def lindyWeightZ (Qs Bs : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (Qs + Bsᵀ * Bs)⁻¹ * Qs

/-- Definitional unfolding of `lindyWeightZ Qs Bs`. -/
lemma lindyWeightZ_def (Qs Bs : Matrix ι ι ℝ) :
    lindyWeightZ Qs Bs = (Qs + Bsᵀ * Bs)⁻¹ * Qs := by rfl

/-- Entry `(i, j)` of `lindyWeightZ Qs Bs`. -/
@[simp, grind =] lemma lindyWeightZ_apply (Qs Bs : Matrix ι ι ℝ) (i j : ι) :
    lindyWeightZ Qs Bs i j = ((Qs + Bsᵀ * Bs)⁻¹ * Qs) i j := by rfl

/-- Complementary weight identity
$I - Z_s = (Q_s + B_s^\top B_s)^{-1} B_s^\top B_s$ when $Q_s + B_s^\top B_s$ is invertible
(`optimal-policy.tex` line 159, `appendix-a-proofs.tex` line 85). -/
theorem one_sub_lindyWeightZ
    {Qs Bs : Matrix ι ι ℝ} (hQB : IsUnit (Qs + Bsᵀ * Bs)) :
    (1 : Matrix ι ι ℝ) - lindyWeightZ Qs Bs = (Qs + Bsᵀ * Bs)⁻¹ * (Bsᵀ * Bs) := by
  set M := Qs + Bsᵀ * Bs
  have hMinv : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((M.isUnit_iff_isUnit_det).mp hQB)
  have hSum : M⁻¹ * Qs + M⁻¹ * (Bsᵀ * Bs) = 1 := by
    rw [← Matrix.mul_add, hMinv]
  rw [lindyWeightZ_def, ← hSum, add_sub_cancel_left]

/-- One-step aim-price recurrence (Appendix A, proof of Theorem 2, `appendix-a-proofs.tex`
lines 83–86):
$\mathrm{aim}_k = (I - Z_{k+1})\,\bar{p}_{k+1} +
  Z_{k+1}\,\mathbf{E}[\mathrm{aim}_{k+1} \mid I_k]$. -/
theorem lindyAimFromCoeffs_eq_one_sub_weightZ_add
    {lam : ℝ} (hlam : lam ≠ 0) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    {QNext : Matrix ι ι ℝ} (RNext : Matrix ι ι ℝ) (τNext : ι → ℝ)
    {BNext : Matrix ι ι ℝ}
    (hQB : IsUnit (QNext + BNextᵀ * BNext))
    (hH : IsUnit (lindyHessian lam QNext BNext))
    (hQNext : IsUnit QNext) (hBNext : IsUnit BNext)
    (aNext : ι → ℝ) :
    lindyAimFromCoeffs (lindyQStep lam QNext BNext)
        (lindyRStep lam Ad QNext RNext BNext)
        (lindyTauStep lam Ad μd t QNext RNext τNext BNext) aNext =
      ((1 : Matrix ι ι ℝ) - lindyWeightZ QNext BNext) *ᵥ
          marketClearingPrice BNext t aNext +
        lindyWeightZ QNext BNext *ᵥ
          lindyAimFromCoeffs QNext RNext τNext (kalmanPredMean Ad μd aNext) := by
  have hBinv : BNext * BNext⁻¹ = 1 :=
    Matrix.mul_nonsing_inv BNext ((BNext.isUnit_iff_isUnit_det).mp hBNext)
  have hMCP :
      (BNextᵀ * BNext) *ᵥ marketClearingPrice BNext t aNext =
        BNextᵀ *ᵥ (t - aNext) := by
    rw [marketClearingPrice_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, hBinv,
      Matrix.mul_one]
  have hAimNext :
      QNext *ᵥ lindyAimFromCoeffs QNext RNext τNext (kalmanPredMean Ad μd aNext) =
        τNext - RNextᵀ *ᵥ kalmanPredMean Ad μd aNext :=
    mulVec_lindyAimFromCoeffs hQNext RNext τNext (kalmanPredMean Ad μd aNext)
  rw [lindyAimFromCoeffs_step_eq hlam Ad μd t RNext τNext hQB hH aNext,
    one_sub_lindyWeightZ hQB, lindyWeightZ_def, ← Matrix.mulVec_mulVec, hMCP,
    ← Matrix.mulVec_mulVec, hAimNext, ← Matrix.mulVec_add, add_sub_assoc]

/-! ### Aim-Price Coefficient Products and Telescoping Expansion -/

/-- Backward-ordered matrix product $Z_{m-1} Z_{m-2} \cdots Z_0$ matching the paper's notation
$Z_{s-1} Z_{s-2} \cdots Z_{k+1}$ in Theorem 2 Eq. (8) (, `optimal-policy.tex`
lines 157, 164). -/
def aimPrefixProd (Z : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | m + 1 => Z m * aimPrefixProd Z m

/-- Definitional recursor form of `aimPrefixProd`. -/
lemma aimPrefixProd_def (Z : ℕ → Matrix ι ι ℝ) :
    aimPrefixProd Z = Nat.rec 1 fun m Pm ↦ Z m * Pm := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih => simp [aimPrefixProd, ih]

/-- Empty product `aimPrefixProd Z 0 = 1`. -/
@[simp, grind =] lemma aimPrefixProd_zero (Z : ℕ → Matrix ι ι ℝ) :
    aimPrefixProd Z 0 = 1 := by rfl

/-- Step equation `aimPrefixProd Z (m + 1) = Z m * aimPrefixProd Z m`. -/
@[simp, grind =] lemma aimPrefixProd_succ (Z : ℕ → Matrix ι ι ℝ) (m : ℕ) :
    aimPrefixProd Z (m + 1) = Z m * aimPrefixProd Z m := by rfl

/-- Forward-ordered matrix product $Z_0 Z_1 \cdots Z_{m-1}$ arising from iterating the one-step
aim-price recurrence $\mathrm{aim}_m = (I - Z_m)\bar{p}_m + Z_m\,\mathrm{aim}_{m+1}$. -/
def aimForwardProd (Z : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | m + 1 => aimForwardProd Z m * Z m

/-- Definitional recursor form of `aimForwardProd`. -/
lemma aimForwardProd_def (Z : ℕ → Matrix ι ι ℝ) :
    aimForwardProd Z = Nat.rec 1 fun m Pm ↦ Pm * Z m := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih => simp [aimForwardProd, ih]

/-- Empty product `aimForwardProd Z 0 = 1`. -/
@[simp, grind =] lemma aimForwardProd_zero (Z : ℕ → Matrix ι ι ℝ) :
    aimForwardProd Z 0 = 1 := by rfl

/-- Step equation `aimForwardProd Z (m + 1) = aimForwardProd Z m * Z m`. -/
@[simp, grind =] lemma aimForwardProd_succ (Z : ℕ → Matrix ι ι ℝ) (m : ℕ) :
    aimForwardProd Z (m + 1) = aimForwardProd Z m * Z m := by rfl

/-- For a stationary weight sequence $Z_m \equiv Z$, `aimPrefixProd` equals the matrix power
$Z^m$. -/
@[simp] theorem aimPrefixProd_const (Z : Matrix ι ι ℝ) (m : ℕ) :
    aimPrefixProd (fun _ ↦ Z) m = Z ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [aimPrefixProd_succ, ih, pow_succ']

/-- For a stationary weight sequence $Z_m \equiv Z$, `aimForwardProd` equals the matrix power
$Z^m$. -/
@[simp] theorem aimForwardProd_const (Z : Matrix ι ι ℝ) (m : ℕ) :
    aimForwardProd (fun _ ↦ Z) m = Z ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [aimForwardProd_succ, ih, pow_succ]

/-- For a stationary weight matrix $Z$, the backward-ordered and forward-ordered aim coefficient
weights $(I - Z)\,\mathrm{aimPrefixProd}\ Z\ m$ and
$\mathrm{aimForwardProd}\ Z\ m\,(I - Z)$ both equal $(I - Z) Z^m = Z^m (I - Z)$. -/
theorem one_sub_mul_aimPrefixProd_const_eq (Z : Matrix ι ι ℝ) (m : ℕ) :
    ((1 : Matrix ι ι ℝ) - Z) * aimPrefixProd (fun _ ↦ Z) m =
      aimForwardProd (fun _ ↦ Z) m * ((1 : Matrix ι ι ℝ) - Z) := by
  rw [aimPrefixProd_const, aimForwardProd_const, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, ← pow_succ', ← pow_succ]

/-- Exact finite-horizon telescoping identity for the Theorem 2 aim-price coefficient matrices
(`optimal-policy.tex` line 164):
$\sum_{m=0}^{N-1} (I - Z_m) Z_{m-1} \cdots Z_0 = I - Z_{N-1} \cdots Z_0$. -/
theorem sum_one_sub_mul_aimPrefixProd (Z : ℕ → Matrix ι ι ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range N, ((1 : Matrix ι ι ℝ) - Z m) * aimPrefixProd Z m) =
      1 - aimPrefixProd Z N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Matrix.sub_mul, Matrix.one_mul, aimPrefixProd_succ]
    abel

/-- Exact finite-horizon telescoping identity for the forward-ordered aim-price coefficient
matrices:
$\sum_{m=0}^{N-1} Z_0 \cdots Z_{m-1} (I - Z_m) = I - Z_0 \cdots Z_{N-1}$. -/
theorem sum_aimForwardProd_mul_one_sub (Z : ℕ → Matrix ι ι ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range N, aimForwardProd Z m * ((1 : Matrix ι ι ℝ) - Z m)) =
      1 - aimForwardProd Z N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Matrix.mul_sub, Matrix.mul_one, aimForwardProd_succ]
    abel

/-- Partial sums of the Theorem 2 aim-price coefficient matrices converge to the identity matrix $I$
whenever the prefix product $Z_{N-1} \cdots Z_0 \to 0$ as $N \to \infty$
(`optimal-policy.tex` line 164). -/
theorem tendsto_sum_one_sub_mul_aimPrefixProd
    {Z : ℕ → Matrix ι ι ℝ}
    (hLim : Filter.Tendsto (aimPrefixProd Z) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun N ↦ ∑ m ∈ Finset.range N, ((1 : Matrix ι ι ℝ) - Z m) * aimPrefixProd Z m)
      Filter.atTop (nhds (1 : Matrix ι ι ℝ)) := by
  simp_rw [sum_one_sub_mul_aimPrefixProd]
  simpa using tendsto_const_nhds.sub hLim

/-- Partial sums of the forward-ordered aim-price coefficient matrices converge to $I$ whenever
$Z_0 \cdots Z_{N-1} \to 0$ as $N \to \infty$. -/
theorem tendsto_sum_aimForwardProd_mul_one_sub
    {Z : ℕ → Matrix ι ι ℝ}
    (hLim : Filter.Tendsto (aimForwardProd Z) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun N ↦ ∑ m ∈ Finset.range N, aimForwardProd Z m * ((1 : Matrix ι ι ℝ) - Z m))
      Filter.atTop (nhds (1 : Matrix ι ι ℝ)) := by
  simp_rw [sum_aimForwardProd_mul_one_sub]
  simpa using tendsto_const_nhds.sub hLim

/-- Infinite-horizon coefficient sum identity (`optimal-policy.tex` Theorem 2, line 164):
$\sum_{m=0}^\infty (I - Z_m) Z_{m-1} \cdots Z_0 = I$ as a `HasSum` whenever the series is
summable and $Z_{N-1} \cdots Z_0 \to 0$. -/
theorem hasSum_one_sub_mul_aimPrefixProd
    {Z : ℕ → Matrix ι ι ℝ}
    (hSum : Summable (fun m ↦ ((1 : Matrix ι ι ℝ) - Z m) * aimPrefixProd Z m))
    (hLim : Filter.Tendsto (aimPrefixProd Z) Filter.atTop (nhds 0)) :
    HasSum (fun m ↦ ((1 : Matrix ι ι ℝ) - Z m) * aimPrefixProd Z m) 1 :=
  hSum.hasSum_iff_tendsto_nat.mpr (tendsto_sum_one_sub_mul_aimPrefixProd hLim)

/-- Infinite-horizon `tsum` identity (`optimal-policy.tex` Theorem 2, line 164):
$\sum_{m=0}^\infty (I - Z_m) Z_{m-1} \cdots Z_0 = I$. -/
theorem tsum_one_sub_mul_aimPrefixProd
    {Z : ℕ → Matrix ι ι ℝ}
    (hSum : Summable (fun m ↦ ((1 : Matrix ι ι ℝ) - Z m) * aimPrefixProd Z m))
    (hLim : Filter.Tendsto (aimPrefixProd Z) Filter.atTop (nhds 0)) :
    (∑' m : ℕ, ((1 : Matrix ι ι ℝ) - Z m) * aimPrefixProd Z m) = 1 :=
  (hasSum_one_sub_mul_aimPrefixProd hSum hLim).tsum_eq

/-- Infinite-horizon `HasSum` identity for the forward-ordered aim-price coefficient matrices:
$\sum_{m=0}^\infty Z_0 \cdots Z_{m-1}(I - Z_m) = I$. -/
theorem hasSum_aimForwardProd_mul_one_sub
    {Z : ℕ → Matrix ι ι ℝ}
    (hSum : Summable (fun m ↦ aimForwardProd Z m * ((1 : Matrix ι ι ℝ) - Z m)))
    (hLim : Filter.Tendsto (aimForwardProd Z) Filter.atTop (nhds 0)) :
    HasSum (fun m ↦ aimForwardProd Z m * ((1 : Matrix ι ι ℝ) - Z m)) 1 :=
  hSum.hasSum_iff_tendsto_nat.mpr (tendsto_sum_aimForwardProd_mul_one_sub hLim)

/-- Infinite-horizon `tsum` identity for the forward-ordered aim-price coefficient matrices:
$\sum_{m=0}^\infty Z_0 \cdots Z_{m-1}(I - Z_m) = I$. -/
theorem tsum_aimForwardProd_mul_one_sub
    {Z : ℕ → Matrix ι ι ℝ}
    (hSum : Summable (fun m ↦ aimForwardProd Z m * ((1 : Matrix ι ι ℝ) - Z m)))
    (hLim : Filter.Tendsto (aimForwardProd Z) Filter.atTop (nhds 0)) :
    (∑' m : ℕ, aimForwardProd Z m * ((1 : Matrix ι ι ℝ) - Z m)) = 1 :=
  (hasSum_aimForwardProd_mul_one_sub hSum hLim).tsum_eq

/-- Finite-$N$ iterated expansion of the aim-price recurrence
$\mathrm{aim}_m = (I - Z_m)\bar{p}_m + Z_m\,\mathrm{aim}_{m+1}$
(Appendix A, proof of Theorem 2, `appendix-a-proofs.tex` lines 85–88; Theorem 2 Eq. (8),
). -/
theorem aimPrice_finite_expansion
    (Z : ℕ → Matrix ι ι ℝ) (pBar aim : ℕ → ι → ℝ)
    (hRec : ∀ m : ℕ, aim m = ((1 : Matrix ι ι ℝ) - Z m) *ᵥ pBar m + Z m *ᵥ aim (m + 1))
    (N : ℕ) :
    aim 0 =
      (∑ m ∈ Finset.range N,
        (aimForwardProd Z m * ((1 : Matrix ι ι ℝ) - Z m)) *ᵥ pBar m) +
      aimForwardProd Z N *ᵥ aim N := by
  induction N with
  | zero => simp [Matrix.one_mulVec]
  | succ N ih =>
    rw [ih, hRec N, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Finset.sum_range_succ, aimForwardProd_succ, add_assoc]

/-- Stationary finite-$N$ aim-price expansion when $Z_m \equiv Z$ is constant:
$\mathrm{aim}_0 = \sum_{m=0}^{N-1} ((I - Z) Z^m) \bar{p}_m + Z^N \mathrm{aim}_N$. -/
theorem aimPrice_finite_expansion_const
    (Z : Matrix ι ι ℝ) (pBar aim : ℕ → ι → ℝ)
    (hRec : ∀ m : ℕ, aim m = ((1 : Matrix ι ι ℝ) - Z) *ᵥ pBar m + Z *ᵥ aim (m + 1))
    (N : ℕ) :
    aim 0 =
      (∑ m ∈ Finset.range N,
        (((1 : Matrix ι ι ℝ) - Z) * Z ^ m) *ᵥ pBar m) +
      (Z ^ N) *ᵥ aim N := by
  rw [aimPrice_finite_expansion (fun _ ↦ Z) pBar aim hRec N, aimForwardProd_const]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← one_sub_mul_aimPrefixProd_const_eq, aimPrefixProd_const]

end RegularizedPolicyTheorem2

/-! ### Section 3.2 Model Predictive Control (MPC) Sensitivity Rollout -/

section ModelPredictiveControl
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Model Predictive Control (MPC) certainty-equivalent price-sensitivity rollout starting from the
posterior Kalman filter estimate $\hat{B}_k = \mathbf{E}[B_k \mid I_k]$ and evolving
deterministically under Assumption 2 Eq. (6) (,
`optimal-policy.tex` lines 189–203). -/
def mpcSensitivityRollout
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ)
    (Bhat : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => Bhat
  | s + 1 => detSensitivityStep AB μB (mpcSensitivityRollout AB μB Bhat s)

/-- Definitional recursor form of `mpcSensitivityRollout`. -/
lemma mpcSensitivityRollout_def
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ) (Bhat : Matrix ι ι ℝ) :
    mpcSensitivityRollout AB μB Bhat =
      Nat.rec Bhat fun _ Bs ↦ detSensitivityStep AB μB Bs := by
  funext s
  induction s with
  | zero => rfl
  | succ s ih => simp [mpcSensitivityRollout, ih]

/-- Initial MPC price-sensitivity estimate `mpcSensitivityRollout AB μB Bhat 0 = Bhat`. -/
@[simp, grind =] lemma mpcSensitivityRollout_zero
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ) (Bhat : Matrix ι ι ℝ) :
    mpcSensitivityRollout AB μB Bhat 0 = Bhat := by rfl

/-- One-step deterministic sensitivity update for `mpcSensitivityRollout`. -/
@[simp, grind =] lemma mpcSensitivityRollout_succ
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ) (Bhat : Matrix ι ι ℝ) (s : ℕ) :
    mpcSensitivityRollout AB μB Bhat (s + 1) =
      detSensitivityStep AB μB (mpcSensitivityRollout AB μB Bhat s) := by rfl

/-- Vectorization of `mpcSensitivityRollout` coincides with the deterministic (zero-noise)
`meanRevertingTrajectory` initialized at $\mathbf{vec}(\hat{B}_k)$. -/
theorem matVec_mpcSensitivityRollout_eq_meanRevertingTrajectory
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ) (Bhat : Matrix ι ι ℝ) (s : ℕ) :
    matVec (mpcSensitivityRollout AB μB Bhat s) =
      meanRevertingTrajectory AB μB (matVec Bhat) (fun _ ↦ 0) s := by
  induction s with
  | zero => rw [mpcSensitivityRollout_zero, meanRevertingTrajectory_zero]
  | succ s ih =>
    rw [mpcSensitivityRollout_succ, matVec_detSensitivityStep, ih,
      meanRevertingTrajectory_succ]

/-- Closed-form centered deviation of the MPC sensitivity rollout from the long-term mean $\mu^B$:
$\mathbf{vec}(\hat{B}_{k+s|k}) - \mu^B = (A^B)^s (\mathbf{vec}(\hat{B}_k) - \mu^B)$
(`optimal-policy.tex` Eq. (6) and lines 195–203). -/
theorem matVec_mpcSensitivityRollout_sub_mean
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ) (Bhat : Matrix ι ι ℝ) (s : ℕ) :
    matVec (mpcSensitivityRollout AB μB Bhat s) - μB =
      (AB ^ s) *ᵥ (matVec Bhat - μB) := by
  rw [matVec_mpcSensitivityRollout_eq_meanRevertingTrajectory,
    meanRevertingTrajectory_zero_noise_sub_mean]

end ModelPredictiveControl

/-! ### Non-Vacuity Witness on `Fin 2` -/

section NonVacuityWitness

private def witnessBFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => -2 | 0, 1 => -1 | 1, 0 => 0 | 1, 1 => -1

private noncomputable def witnessBInvFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => -(1 / 2 : ℝ) | 0, 1 => (1 / 2 : ℝ) | 1, 0 => 0 | 1, 1 => -1

private lemma isUnit_witnessBFin2 : IsUnit witnessBFin2 := by
  refine matrix_isUnit_of_mul_eq_one (B := witnessBInvFin2) ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessBFin2, witnessBInvFin2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete 2-resource witness on `Fin 2` with regularization weight $\lambda = 1 > 0$,
positive definite $Q_{\mathrm{next}} = I_2$, and coupled non-diagonal invertible sensitivity
matrix $B_{\mathrm{next}} \in \mathbb{R}^{2 \times 2}$ simultaneously satisfying all hypotheses of
Appendix A Lemma 1 and Section 3.2 Theorem 2. -/
theorem exists_lindy_regularized_policy_witness_fin_two :
    ∃ (lam : ℝ) (Ad QNext RNext BNext : Matrix (Fin 2) (Fin 2) ℝ)
      (μd t τNext pk aNext : Fin 2 → ℝ),
      0 < lam ∧
      BNext 0 1 ≠ 0 ∧
      QNext.PosDef ∧
      IsUnit BNext ∧
      (lindyQStep lam QNext BNext).PosDef ∧
      lindyBellmanOptPrice lam Ad μd t QNext RNext τNext BNext pk aNext =
        lindyRegularizedUpdate lam (lindyQStep lam QNext BNext) pk
          (lindyAimFromCoeffs (lindyQStep lam QNext BNext)
            (lindyRStep lam Ad QNext RNext BNext)
            (lindyTauStep lam Ad μd t QNext RNext τNext BNext) aNext) ∧
      lindyAimFromCoeffs (lindyQStep lam QNext BNext)
          (lindyRStep lam Ad QNext RNext BNext)
          (lindyTauStep lam Ad μd t QNext RNext τNext BNext) aNext =
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) - lindyWeightZ QNext BNext) *ᵥ
            marketClearingPrice BNext t aNext +
          lindyWeightZ QNext BNext *ᵥ
            lindyAimFromCoeffs QNext RNext τNext (kalmanPredMean Ad μd aNext) ∧
      aNext + BNext *ᵥ marketClearingPrice BNext t aNext = t := by
  let lam : ℝ := 1
  let Ad : Matrix (Fin 2) (Fin 2) ℝ := 1
  let QNext : Matrix (Fin 2) (Fin 2) ℝ := 1
  let RNext : Matrix (Fin 2) (Fin 2) ℝ := 1
  let BNext : Matrix (Fin 2) (Fin 2) ℝ := witnessBFin2
  let μd : Fin 2 → ℝ := ![10, 12]
  let t : Fin 2 → ℝ := ![8, 9]
  let τNext : Fin 2 → ℝ := ![1, 2]
  let pk : Fin 2 → ℝ := ![2, 3]
  let aNext : Fin 2 → ℝ := ![11, 13]
  have hlam : 0 < lam := one_pos
  have hQPos : QNext.PosDef := Matrix.PosDef.one
  have hQBPos : (QNext + BNextᵀ * BNext).PosDef :=
    hQPos.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self BNext)
  have hQStepPos : (lindyQStep lam QNext BNext).PosDef :=
    posDef_lindyQStep hlam hQPos.posSemidef hQBPos
  have hH : IsUnit (lindyHessian lam QNext BNext) :=
    isUnit_lindyHessian hlam hQPos.posSemidef BNext
  exact ⟨lam, Ad, QNext, RNext, BNext, μd, t, τNext, pk, aNext,
    hlam, by simp [BNext, witnessBFin2], hQPos, isUnit_witnessBFin2, hQStepPos,
    lindyBellmanOptPrice_eq_lindyRegularizedUpdate hlam.ne' Ad μd t QNext RNext τNext BNext
      hQStepPos.isUnit pk aNext,
    lindyAimFromCoeffs_eq_one_sub_weightZ_add hlam.ne' Ad μd t RNext τNext
      hQBPos.isUnit hH hQPos.isUnit isUnit_witnessBFin2 aNext,
    marketClearingPrice_spec isUnit_witnessBFin2 t aNext⟩

end NonVacuityWitness

end Papers.arxiv_2309_12735
