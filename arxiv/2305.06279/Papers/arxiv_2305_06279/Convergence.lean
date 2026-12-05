module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Shi, Shuhao Xia, Yong Zhou, Yijie
   Mao, Chunxiao Jiang, Meixia Tao, "Vertical Federated Learning over Cloud-RAN: Convergence
   Analysis and System Optimization", arXiv:2305.06279 (v1), https://arxiv.org/abs/2305.06279.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2305_06279.CloudRAN
public import Papers.arxiv_2305_06279.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration

/-!
# Convergence Analysis for Vertical Federated Learning over Cloud-RAN

Formalizes Section III.B and Appendix A of Yuanming Shi, Shuhao Xia, Yong Zhou, Yijie Mao,
Chunxiao Jiang, and Meixia Tao, *Vertical Federated Learning over Cloud-RAN: Convergence Analysis
and System Optimization*, `arXiv:2305.06279v1` (`cran4vfl.tex`),
under standard Lean axioms.

## Main declarations

- **Assumptions 1 and 2**: `IsAlphaStronglyConvex`,
  `IsBetaSmooth`, canonical bridges `isAlphaStronglyConvex_of_strongConvexOn` and
  `isBetaSmooth_of_hasLipschitzGrad`, and `norm_sq_gradient_ge_of_isAlphaStronglyConvex`.
- **Appendix A gradient decomposition and error second moment**: `commErrorBlock`, `commErrorVec`,
  `noisyGradEstimate`, `noisyGradEstimate_eq_gradient_add_commErrorVec`, `phi1Grad`, `phi2Grad`,
  `phi1Feature`, `phi2Feature`, `phi1Feature_eq_phi1Grad_of_linear`,
  `phi2Feature_eq_phi2Grad_of_linear`, `integral_norm_sq_commErrorBlock`,
  `integral_norm_sq_commErrorVec`, and `integral_norm_sq_commErrorVec_of_iIndepFun_gaussianReal`.
- **Noisy GD descent, contraction, and Theorem 1**: `noisyGdStep`,
  `smooth_one_step_descent`, `stronglyConvex_smooth_one_step_contraction`, `noisyGdTrajectory`,
  `noisyGdTrajectory_sub_le`, `optimalityGapB`, `convergence_optimalityGap_sharp`,
  `convergence_optimalityGap_paper`, and `convergence_linearPred_of_gaussian`.
- **Eq. (27) counterexample and joint witness**:
  `exists_counterexample_eq27_phi_feature_vs_grad` and `exists_joint_vfl_convergence_witness`.

## Formalization Notes

1. In `\eqref{eq: phi}` (`cran4vfl.tex:634`), `Theorem 1` writes feature norms
   `‖x_{i,k}‖^2` (`phi1Feature`, `phi2Feature`) in place of local predictor gradient norms
   `‖∇ g_{k,i}(w_k)‖^2` (`phi1Grad`, `phi2Grad`) from Appendix A (`cran4vfl.tex:1130-1131`).
   While these agree for linear local predictors `linearLocalPred`,
   `exists_counterexample_eq27_phi_feature_vs_grad` exhibits a smooth strongly convex composite
   ERM instance with nonlinear `g_k` where `phi1Feature < phi1Grad`, `phi2Feature < phi2Grad`,
   and the literal Eq. (27) bound fails.
2. In Theorem 1 (`cran4vfl.tex:625`), the error coefficient is stated as `3 / (2 L^2 \beta)`,
   whereas Appendix A (`cran4vfl.tex:1154, 1187`) proves the sharper `1 / (2 L^2 \beta)` bound;
   since `optimalityGapB ≥ 0`, the sharp bound implies the stated bound.
-/

public section

namespace Papers.arxiv_2305_06279

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal ComplexOrder

/-! ### Assumptions 1 and 2, Canonical Bridges, and PL Inequality -/

section Assumptions

variable {K : ℕ} {d : Fin K → ℕ}

/-- Assumption 1: `F` is `α`-strongly convex in first-order tangent form. -/
def IsAlphaStronglyConvex (F : BlockParam K d → ℝ) (α : ℝ) : Prop :=
  ∀ x y : BlockParam K d, F x + ⟪gradient F x, y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2 ≤ F y

theorem isAlphaStronglyConvex_def (F : BlockParam K d → ℝ) (α : ℝ) :
    IsAlphaStronglyConvex F α = (∀ x y : BlockParam K d,
      F x + ⟪gradient F x, y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2 ≤ F y) := by rfl

@[simp, grind =]
theorem isAlphaStronglyConvex_iff (F : BlockParam K d → ℝ) (α : ℝ) :
    IsAlphaStronglyConvex F α ↔ ∀ x y : BlockParam K d,
      F x + ⟪gradient F x, y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2 ≤ F y := by rfl

theorem IsAlphaStronglyConvex.apply {F : BlockParam K d → ℝ} {α : ℝ}
    (hF : IsAlphaStronglyConvex F α) (x y : BlockParam K d) :
    F x + ⟪gradient F x, y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2 ≤ F y := hF x y

/-- Assumption 2: `F` is `β`-smooth in first-order descent-lemma form. -/
def IsBetaSmooth (F : BlockParam K d → ℝ) (β : ℝ) : Prop :=
  ∀ x y : BlockParam K d, F y ≤ F x + ⟪gradient F x, y - x⟫_ℝ + (β / 2) * ‖y - x‖ ^ 2

theorem isBetaSmooth_def (F : BlockParam K d → ℝ) (β : ℝ) :
    IsBetaSmooth F β = (∀ x y : BlockParam K d,
      F y ≤ F x + ⟪gradient F x, y - x⟫_ℝ + (β / 2) * ‖y - x‖ ^ 2) := by rfl

@[simp, grind =]
theorem isBetaSmooth_iff (F : BlockParam K d → ℝ) (β : ℝ) :
    IsBetaSmooth F β ↔ ∀ x y : BlockParam K d,
      F y ≤ F x + ⟪gradient F x, y - x⟫_ℝ + (β / 2) * ‖y - x‖ ^ 2 := by rfl

theorem IsBetaSmooth.apply {F : BlockParam K d → ℝ} {β : ℝ} (hF : IsBetaSmooth F β)
    (x y : BlockParam K d) :
    F y ≤ F x + ⟪gradient F x, y - x⟫_ℝ + (β / 2) * ‖y - x‖ ^ 2 := hF x y

private theorem toDual_eq_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : E) : InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
  ext w; simp

private theorem gradient_eq_of_hasLipschitzGrad {β : ℝ} {F : BlockParam K d → ℝ}
    {g : BlockParam K d → BlockParam K d} (hF : TauCeti.HasLipschitzGrad β F g)
    (x : BlockParam K d) : gradient F x = g x := by
  have hd : HasGradientAt F (g x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL (g x)]
    exact hF.hasFDerivAt x
  exact hd.gradient

/-- Canonical bridge from Mathlib `StrongConvexOn` (with differentiability) to
`IsAlphaStronglyConvex`. -/
theorem isAlphaStronglyConvex_of_strongConvexOn {α : ℝ} {F : BlockParam K d → ℝ}
    (hF : StrongConvexOn Set.univ α F) (hdiff : Differentiable ℝ F) :
    IsAlphaStronglyConvex F α := fun x y ↦ by
  have hd : HasFDerivAt F (innerSL ℝ (gradient F x)) x := by
    rw [← toDual_eq_innerSL (gradient F x)]
    exact (hdiff x).hasGradientAt.hasFDerivAt
  exact hF.add_inner_add_half_le_of_hasFDerivAt hd y

/-- Canonical bridge from `TauCeti.HasLipschitzGrad` to `IsBetaSmooth`. -/
theorem isBetaSmooth_of_hasLipschitzGrad {β : ℝ} {F : BlockParam K d → ℝ}
    {g : BlockParam K d → BlockParam K d} (hF : TauCeti.HasLipschitzGrad β F g) :
    IsBetaSmooth F β := fun x y ↦ by
  rw [gradient_eq_of_hasLipschitzGrad hF x]
  exact hF.apply_le_add_inner_add_div_norm_sq x y

private theorem sub_div_two_mul_norm_sq_grad_le {α : ℝ} {F : BlockParam K d → ℝ}
    (hF : IsAlphaStronglyConvex F α) (hα : 0 < α) (x y : BlockParam K d) :
    F x - (1 / (2 * α)) * ‖gradient F x‖ ^ 2 ≤ F y := by
  have hconv := hF.apply x y
  have hsq : 0 ≤ (α / 2) * ‖y - x + α⁻¹ • gradient F x‖ ^ 2 :=
    mul_nonneg (div_nonneg hα.le zero_le_two) (sq_nonneg _)
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hα.le), mul_pow, real_inner_comm] at hsq
  have hmul : (α / 2) * (‖y - x‖ ^ 2 + 2 * (α⁻¹ * ⟪gradient F x, y - x⟫_ℝ) +
      (α⁻¹) ^ 2 * ‖gradient F x‖ ^ 2) =
      (α / 2) * ‖y - x‖ ^ 2 + ⟪gradient F x, y - x⟫_ℝ +
        (1 / (2 * α)) * ‖gradient F x‖ ^ 2 := by field_simp
  rw [hmul] at hsq
  linarith

/-- Polyak-Lojasiewicz gradient lower bound (`\eqref{eq: lower bound of local gradient}`). -/
theorem norm_sq_gradient_ge_of_isAlphaStronglyConvex {α : ℝ} {F : BlockParam K d → ℝ}
    (hF : IsAlphaStronglyConvex F α) (hα : 0 < α) (w w_star : BlockParam K d) :
    2 * α * (F w - F w_star) ≤ ‖gradient F w‖ ^ 2 := by
  have hlow := sub_div_two_mul_norm_sq_grad_le hF hα w w_star
  have h2a : 2 * α * (F w - F w_star) ≤ 2 * α * ((1 / (2 * α)) * ‖gradient F w‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc 2 * α * (F w - F w_star)
      ≤ 2 * α * ((1 / (2 * α)) * ‖gradient F w‖ ^ 2) := h2a
    _ = ‖gradient F w‖ ^ 2 := by field_simp

/-- Corollary of `norm_sq_gradient_ge_of_isAlphaStronglyConvex` from Mathlib `StrongConvexOn`. -/
theorem norm_sq_gradient_ge_of_strongConvexOn {α : ℝ} {F : BlockParam K d → ℝ}
    (hF : StrongConvexOn Set.univ α F) (hdiff : Differentiable ℝ F) (hα : 0 < α)
    (w w_star : BlockParam K d) : 2 * α * (F w - F w_star) ≤ ‖gradient F w‖ ^ 2 :=
  norm_sq_gradient_ge_of_isAlphaStronglyConvex
    (isAlphaStronglyConvex_of_strongConvexOn hF hdiff) hα w w_star

end Assumptions

/-! ### Appendix A Noisy Gradient Decomposition and Error Second Moments -/

section CommError

variable {L K : ℕ} {d : Fin K → ℕ}

/-- Device-`k` communication error block `e_k` from Appendix A (`cran4vfl.tex:1118`). -/
noncomputable def commErrorBlock (G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    (n_UL : Fin L → ℝ) (n_DL : Fin K → Fin L → ℝ) (k : Fin K) :
    EuclideanSpace ℝ (Fin (d k)) :=
  (1 / (L : ℝ)) • ∑ i : Fin L, (G'_val i * n_UL i + n_DL k i) • grad_g i k

theorem commErrorBlock_def (G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    (n_UL : Fin L → ℝ) (n_DL : Fin K → Fin L → ℝ) :
    commErrorBlock G'_val grad_g n_UL n_DL = fun k ↦
      (1 / (L : ℝ)) • ∑ i : Fin L, (G'_val i * n_UL i + n_DL k i) • grad_g i k := by rfl

@[simp, grind =]
theorem commErrorBlock_apply (G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    (n_UL : Fin L → ℝ) (n_DL : Fin K → Fin L → ℝ) (k : Fin K) :
    commErrorBlock G'_val grad_g n_UL n_DL k =
      (1 / (L : ℝ)) • ∑ i : Fin L, (G'_val i * n_UL i + n_DL k i) • grad_g i k := by rfl

/-- Concatenated communication error vector `e ∈ BlockParam K d` across all `K` devices. -/
noncomputable def commErrorVec (G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    (n_UL : Fin L → ℝ) (n_DL : Fin K → Fin L → ℝ) : BlockParam K d :=
  WithLp.toLp 2 (commErrorBlock G'_val grad_g n_UL n_DL)

theorem commErrorVec_def (G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    (n_UL : Fin L → ℝ) (n_DL : Fin K → Fin L → ℝ) :
    commErrorVec G'_val grad_g n_UL n_DL =
      WithLp.toLp 2 (commErrorBlock G'_val grad_g n_UL n_DL) := by rfl

@[simp, grind =]
theorem commErrorVec_apply (G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    (n_UL : Fin L → ℝ) (n_DL : Fin K → Fin L → ℝ) (k : Fin K) :
    commErrorVec G'_val grad_g n_UL n_DL k =
      (1 / (L : ℝ)) • ∑ i : Fin L, (G'_val i * n_UL i + n_DL k i) • grad_g i k := by rfl

/-- Noisy full-batch gradient estimate `\hat{∇} F(w)` (`\eqref{eq: biased local gradient}`). -/
noncomputable def noisyGradEstimate (G_hat : Fin K → Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    (grad_r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k))) (lam : ℝ) : BlockParam K d :=
  WithLp.toLp 2 fun k : Fin K ↦
    (1 / (L : ℝ)) • (∑ i : Fin L, G_hat k i • grad_g i k) + lam • grad_r k

theorem noisyGradEstimate_def (G_hat : Fin K → Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    (grad_r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k))) (lam : ℝ) :
    noisyGradEstimate G_hat grad_g grad_r lam = WithLp.toLp 2 fun k : Fin K ↦
      (1 / (L : ℝ)) • (∑ i : Fin L, G_hat k i • grad_g i k) + lam • grad_r k := by rfl

@[simp, grind =]
theorem noisyGradEstimate_apply (G_hat : Fin K → Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    (grad_r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k))) (lam : ℝ) (k : Fin K) :
    noisyGradEstimate G_hat grad_g grad_r lam k =
      (1 / (L : ℝ)) • (∑ i : Fin L, G_hat k i • grad_g i k) + lam • grad_r k := by rfl

/-- Algebraic separation of `noisyGradEstimate` under linearized channel noise. -/
theorem noisyGradEstimate_eq_add_commErrorVec (G_val G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    (grad_r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k))) (lam : ℝ)
    (n_UL : Fin L → ℝ) (n_DL : Fin K → Fin L → ℝ) :
    noisyGradEstimate (fun k i ↦ G_val i + G'_val i * n_UL i + n_DL k i) grad_g grad_r lam =
      noisyGradEstimate (fun _ i ↦ G_val i) grad_g grad_r lam +
        commErrorVec G'_val grad_g n_UL n_DL := by
  apply PiLp.ext; intro k
  simp only [PiLp.add_apply, noisyGradEstimate_apply, commErrorVec_apply, add_smul,
    Finset.sum_add_distrib, smul_add]
  abel

/-- Appendix A noisy gradient decomposition (`\eqref{eq: biased local gradient}`):
`noisyGradEstimate = gradient (compositeErmObjective ...) w + commErrorVec`. -/
theorem noisyGradEstimate_eq_gradient_add_commErrorVec {ℓ ℓ' : Fin L → ℝ → ℝ} {σ σ' : ℝ → ℝ}
    {g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ}
    {x : Fin L → BlockParam K d} {r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ}
    {lam : ℝ} {w : BlockParam K d} {G'_val : Fin L → ℝ}
    {grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k))}
    {grad_r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k))}
    (n_UL : Fin L → ℝ) (n_DL : Fin K → Fin L → ℝ)
    (hℓ : ∀ i, HasDerivAt (ℓ i) (ℓ' i (σ (aggPrediction g w (x i))))
      (σ (aggPrediction g w (x i))))
    (hσ : ∀ i, HasDerivAt σ (σ' (aggPrediction g w (x i))) (aggPrediction g w (x i)))
    (hg : ∀ i k, HasGradientAt (fun u ↦ g k u (x i k)) (grad_g i k) (w k))
    (hr : ∀ k, HasGradientAt (r k) (grad_r k) (w k)) :
    noisyGradEstimate (fun k i ↦
        auxGradScalar (ℓ' i) σ σ' (aggPrediction g w (x i)) + G'_val i * n_UL i + n_DL k i)
        grad_g grad_r lam =
      gradient (compositeErmObjective ℓ σ g x r lam) w +
        commErrorVec G'_val grad_g n_UL n_DL := by
  rw [noisyGradEstimate_eq_add_commErrorVec]
  congr 1
  have hf_diff : ∀ i : Fin L, DifferentiableAt ℝ (sampleLoss (ℓ i) σ g (x i)) w := fun i ↦
    (hasGradientAt_sampleLoss (hℓ i) (hσ i) (hg i)).differentiableAt
  have hr_diff : ∀ k : Fin K, DifferentiableAt ℝ (r k) (w k) := fun k ↦
    (hr k).differentiableAt
  rw [compositeErmObjective_def, gradient_ermObjective_eq hf_diff hr_diff]
  apply PiLp.ext; intro k
  rw [noisyGradEstimate_apply, ermBlockGrad_apply]
  have hpg : ∀ i : Fin L, partialGrad (sampleLoss (ℓ i) σ g (x i)) w k =
      auxGradScalar (ℓ' i) σ σ' (aggPrediction g w (x i)) • grad_g i k := fun i ↦
    partialGrad_sampleLoss_eq (hℓ i) (hσ i) (hg i k)
  simp_rw [hpg, (hr k).gradient]

/-- Exact Appendix A uplink gradient-norm coefficient `Φ_{1,k}` (`cran4vfl.tex:1130`). -/
noncomputable def phi1Grad (G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k))) (k : Fin K) : ℝ :=
  ∑ i : Fin L, (G'_val i) ^ 2 * ‖grad_g i k‖ ^ 2

theorem phi1Grad_def (G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k))) :
    phi1Grad G'_val grad_g = fun k ↦ ∑ i : Fin L, (G'_val i) ^ 2 * ‖grad_g i k‖ ^ 2 := by rfl

@[simp, grind =]
theorem phi1Grad_apply (G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k))) (k : Fin K) :
    phi1Grad G'_val grad_g k = ∑ i : Fin L, (G'_val i) ^ 2 * ‖grad_g i k‖ ^ 2 := by rfl

theorem phi1Grad_nonneg (G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k))) (k : Fin K) :
    0 ≤ phi1Grad G'_val grad_g k :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Exact Appendix A downlink gradient-norm coefficient `Φ_{2,k}` (`cran4vfl.tex:1131`). -/
noncomputable def phi2Grad
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k))) (k : Fin K) : ℝ :=
  ∑ i : Fin L, ‖grad_g i k‖ ^ 2

theorem phi2Grad_def (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k))) :
    phi2Grad grad_g = fun k ↦ ∑ i : Fin L, ‖grad_g i k‖ ^ 2 := by rfl

@[simp, grind =]
theorem phi2Grad_apply (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k))) (k : Fin K) :
    phi2Grad grad_g k = ∑ i : Fin L, ‖grad_g i k‖ ^ 2 := by rfl

theorem phi2Grad_nonneg
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k))) (k : Fin K) :
    0 ≤ phi2Grad grad_g k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Eq. (27) uplink feature-norm coefficient `Φ_{1,k}` (`cran4vfl.tex:634`). -/
noncomputable def phi1Feature (G'_val : Fin L → ℝ) (x : Fin L → BlockParam K d) (k : Fin K) : ℝ :=
  ∑ i : Fin L, (G'_val i) ^ 2 * ‖x i k‖ ^ 2

theorem phi1Feature_def (G'_val : Fin L → ℝ) (x : Fin L → BlockParam K d) :
    phi1Feature G'_val x = fun k ↦ ∑ i : Fin L, (G'_val i) ^ 2 * ‖x i k‖ ^ 2 := by rfl

@[simp, grind =]
theorem phi1Feature_apply (G'_val : Fin L → ℝ) (x : Fin L → BlockParam K d) (k : Fin K) :
    phi1Feature G'_val x k = ∑ i : Fin L, (G'_val i) ^ 2 * ‖x i k‖ ^ 2 := by rfl

theorem phi1Feature_nonneg (G'_val : Fin L → ℝ) (x : Fin L → BlockParam K d) (k : Fin K) :
    0 ≤ phi1Feature G'_val x k :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Eq. (27) downlink feature-norm coefficient `Φ_{2,k}` (`cran4vfl.tex:634`). -/
noncomputable def phi2Feature (x : Fin L → BlockParam K d) (k : Fin K) : ℝ :=
  ∑ i : Fin L, ‖x i k‖ ^ 2

theorem phi2Feature_def (x : Fin L → BlockParam K d) :
    phi2Feature x = fun k ↦ ∑ i : Fin L, ‖x i k‖ ^ 2 := by rfl

@[simp, grind =]
theorem phi2Feature_apply (x : Fin L → BlockParam K d) (k : Fin K) :
    phi2Feature x k = ∑ i : Fin L, ‖x i k‖ ^ 2 := by rfl

theorem phi2Feature_nonneg (x : Fin L → BlockParam K d) (k : Fin K) :
    0 ≤ phi2Feature x k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For linear local predictors `linearLocalPred`, `phi1Feature` coincides with `phi1Grad`. -/
theorem phi1Feature_eq_phi1Grad_of_linear (G'_val : Fin L → ℝ)
    (x : Fin L → BlockParam K d) (w_ref : Fin L → BlockParam K d) (k : Fin K) :
    phi1Feature G'_val x k = phi1Grad G'_val
      (fun i m ↦ gradient (fun u ↦ linearLocalPred u (x i m)) (w_ref i m)) k := by
  simp [gradient_linearLocalPred]

/-- For linear local predictors `linearLocalPred`, `phi2Feature` coincides with `phi2Grad`. -/
theorem phi2Feature_eq_phi2Grad_of_linear (x : Fin L → BlockParam K d)
    (w_ref : Fin L → BlockParam K d) (k : Fin K) :
    phi2Feature x k = phi2Grad
      (fun i m ↦ gradient (fun u ↦ linearLocalPred u (x i m)) (w_ref i m)) k := by
  simp [gradient_linearLocalPred]

/-- Exact expected squared norm of a device communication error block `commErrorBlock ... k`
(`cran4vfl.tex:1121-1127`) for pairwise uncorrelated finite-variance noise. -/
theorem integral_norm_sq_commErrorBlock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G'_val : Fin L → ℝ) (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    {n_UL : Fin L → Ω → ℝ} {n_DL : Fin K → Fin L → Ω → ℝ}
    {σ_UL_sq σ_DL_sq : ℝ} (k : Fin K)
    (hn_UL_mem : ∀ i, MemLp (n_UL i) 2 P) (hn_DL_mem : ∀ i, MemLp (n_DL k i) 2 P)
    (hn_UL_sq : ∀ i, ∫ ω, (n_UL i ω) ^ 2 ∂P = σ_UL_sq)
    (hn_DL_sq : ∀ i, ∫ ω, (n_DL k i ω) ^ 2 ∂P = σ_DL_sq)
    (hn_UL_uncorr : ∀ i j, i ≠ j → ∫ ω, n_UL i ω * n_UL j ω ∂P = 0)
    (hn_DL_uncorr : ∀ i j, i ≠ j → ∫ ω, n_DL k i ω * n_DL k j ω ∂P = 0)
    (hn_cross : ∀ i j, ∫ ω, n_UL i ω * n_DL k j ω ∂P = 0) :
    Integrable (fun ω ↦
        ‖commErrorBlock G'_val grad_g (fun i ↦ n_UL i ω) (fun m i ↦ n_DL m i ω) k‖ ^ 2) P ∧
      ∫ ω, ‖commErrorBlock G'_val grad_g (fun i ↦ n_UL i ω) (fun m i ↦ n_DL m i ω) k‖ ^ 2 ∂P =
        (1 / (L : ℝ) ^ 2) *
          (phi1Grad G'_val grad_g k * σ_UL_sq + phi2Grad grad_g k * σ_DL_sq) := by
  classical
  let c : Fin L → Ω → ℝ := fun i ω ↦ G'_val i * n_UL i ω + n_DL k i ω
  have hc_mem : ∀ i : Fin L, MemLp (c i) 2 P := fun i ↦
    ((hn_UL_mem i).const_mul (G'_val i)).add (hn_DL_mem i)
  have hc_prod_int : ∀ i j : Fin L, Integrable (fun ω ↦ c i ω * c j ω) P := fun i j ↦
    (hc_mem i).integrable_mul (hc_mem j)
  have hnorm_eq : (fun ω ↦
      ‖commErrorBlock G'_val grad_g (fun i ↦ n_UL i ω) (fun m i ↦ n_DL m i ω) k‖ ^ 2) =
      fun ω ↦ (1 / (L : ℝ) ^ 2) *
        ∑ i : Fin L, ∑ j : Fin L, (c i ω * c j ω) * ⟪grad_g i k, grad_g j k⟫_ℝ := by
    funext ω
    rw [commErrorBlock_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1; simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change c i ω * (c j ω * ⟪grad_g i k, grad_g j k⟫_ℝ) = _
    ring
  have hint_sum : Integrable (fun ω ↦ (1 / (L : ℝ) ^ 2) *
      ∑ i : Fin L, ∑ j : Fin L, (c i ω * c j ω) * ⟪grad_g i k, grad_g j k⟫_ℝ) P :=
    Integrable.const_mul (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hc_prod_int i j).mul_const _) _
  have hc_exp (i j : Fin L) :
      ∫ ω, c i ω * c j ω ∂P = G'_val i * G'_val j * (∫ ω, n_UL i ω * n_UL j ω ∂P) +
        G'_val i * (∫ ω, n_UL i ω * n_DL k j ω ∂P) +
        G'_val j * (∫ ω, n_UL j ω * n_DL k i ω ∂P) + (∫ ω, n_DL k i ω * n_DL k j ω ∂P) := by
    have h1 : Integrable (fun ω ↦ G'_val i * G'_val j * (n_UL i ω * n_UL j ω)) P :=
      ((hn_UL_mem i).integrable_mul (hn_UL_mem j)).const_mul (G'_val i * G'_val j)
    have h2 : Integrable (fun ω ↦ G'_val i * (n_UL i ω * n_DL k j ω)) P :=
      ((hn_UL_mem i).integrable_mul (hn_DL_mem j)).const_mul (G'_val i)
    have h3 : Integrable (fun ω ↦ G'_val j * (n_UL j ω * n_DL k i ω)) P :=
      ((hn_UL_mem j).integrable_mul (hn_DL_mem i)).const_mul (G'_val j)
    have h4 : Integrable (fun ω ↦ n_DL k i ω * n_DL k j ω) P :=
      (hn_DL_mem i).integrable_mul (hn_DL_mem j)
    have h12 : Integrable (fun ω ↦ G'_val i * G'_val j * (n_UL i ω * n_UL j ω) +
        G'_val i * (n_UL i ω * n_DL k j ω)) P := h1.add h2
    have h123 : Integrable (fun ω ↦ G'_val i * G'_val j * (n_UL i ω * n_UL j ω) +
        G'_val i * (n_UL i ω * n_DL k j ω) + G'_val j * (n_UL j ω * n_DL k i ω)) P := h12.add h3
    rw [show (fun ω ↦ c i ω * c j ω) = fun ω ↦
        G'_val i * G'_val j * (n_UL i ω * n_UL j ω) + G'_val i * (n_UL i ω * n_DL k j ω) +
        G'_val j * (n_UL j ω * n_DL k i ω) + (n_DL k i ω * n_DL k j ω) by
      funext ω; dsimp only [c]; ring]
    rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hc_ne : ∀ i j : Fin L, i ≠ j → ∫ ω, c i ω * c j ω ∂P = 0 := fun i j hij ↦ by
    rw [hc_exp, hn_UL_uncorr i j hij, hn_cross i j, hn_cross j i, hn_DL_uncorr i j hij]; ring
  have hc_eq : ∀ i : Fin L, ∫ ω, c i ω * c i ω ∂P = (G'_val i) ^ 2 * σ_UL_sq + σ_DL_sq :=
    fun i ↦ by rw [hc_exp]; simp_rw [← sq]; rw [hn_UL_sq i, hn_cross i i, hn_DL_sq i]; ring
  refine ⟨hnorm_eq ▸ hint_sum, ?_⟩
  rw [hnorm_eq, integral_const_mul]
  congr 1
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hc_prod_int i j).mul_const _]
  calc ∑ i : Fin L, ∫ ω, ∑ j : Fin L, (c i ω * c j ω) * ⟪grad_g i k, grad_g j k⟫_ℝ ∂P
      = ∑ i : Fin L, ∑ j : Fin L, (∫ ω, c i ω * c j ω ∂P) * ⟪grad_g i k, grad_g j k⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ (hc_prod_int i j).mul_const _]
          exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    _ = ∑ i : Fin L, ((G'_val i) ^ 2 * σ_UL_sq + σ_DL_sq) * ‖grad_g i k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i
            (fun j _ hji ↦ by rw [hc_ne i j hji.symm, zero_mul])
            (fun hi ↦ (hi (Finset.mem_univ i)).elim) |>.trans ?_
          rw [hc_eq i, real_inner_self_eq_norm_sq]
    _ = phi1Grad G'_val grad_g k * σ_UL_sq + phi2Grad grad_g k * σ_DL_sq := by
          simp_rw [add_mul, Finset.sum_add_distrib, phi1Grad_apply, phi2Grad_apply,
            Finset.sum_mul]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact expected global squared norm `E[‖commErrorVec‖^2]` (`cran4vfl.tex:1121-1127`). -/
theorem integral_norm_sq_commErrorVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G'_val : Fin L → ℝ) (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    {n_UL : Fin L → Ω → ℝ} {n_DL : Fin K → Fin L → Ω → ℝ}
    {σ_UL_sq : ℝ} {σ_DL_sq : Fin K → ℝ}
    (hn_UL_mem : ∀ i, MemLp (n_UL i) 2 P) (hn_DL_mem : ∀ k i, MemLp (n_DL k i) 2 P)
    (hn_UL_sq : ∀ i, ∫ ω, (n_UL i ω) ^ 2 ∂P = σ_UL_sq)
    (hn_DL_sq : ∀ k i, ∫ ω, (n_DL k i ω) ^ 2 ∂P = σ_DL_sq k)
    (hn_UL_uncorr : ∀ i j, i ≠ j → ∫ ω, n_UL i ω * n_UL j ω ∂P = 0)
    (hn_DL_uncorr : ∀ k i j, i ≠ j → ∫ ω, n_DL k i ω * n_DL k j ω ∂P = 0)
    (hn_cross : ∀ k i j, ∫ ω, n_UL i ω * n_DL k j ω ∂P = 0) :
    Integrable (fun ω ↦
        ‖commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)‖ ^ 2) P ∧
      ∫ ω, ‖commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)‖ ^ 2 ∂P =
        (1 / (L : ℝ) ^ 2) * ∑ k : Fin K,
          (phi1Grad G'_val grad_g k * σ_UL_sq + phi2Grad grad_g k * σ_DL_sq k) := by
  have hk : ∀ k : Fin K, Integrable (fun ω ↦
      ‖commErrorBlock G'_val grad_g (fun i ↦ n_UL i ω) (fun m i ↦ n_DL m i ω) k‖ ^ 2) P ∧
      ∫ ω, ‖commErrorBlock G'_val grad_g (fun i ↦ n_UL i ω) (fun m i ↦ n_DL m i ω) k‖ ^ 2 ∂P =
        (1 / (L : ℝ) ^ 2) *
          (phi1Grad G'_val grad_g k * σ_UL_sq + phi2Grad grad_g k * σ_DL_sq k) := fun k ↦
    integral_norm_sq_commErrorBlock G'_val grad_g k hn_UL_mem (hn_DL_mem k) hn_UL_sq
      (hn_DL_sq k) hn_UL_uncorr (hn_DL_uncorr k) (hn_cross k)
  have hnorm : (fun ω ↦
      ‖commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)‖ ^ 2) =
      fun ω ↦ ∑ k : Fin K,
        ‖commErrorBlock G'_val grad_g (fun i ↦ n_UL i ω) (fun m i ↦ n_DL m i ω) k‖ ^ 2 := by
    funext ω; rw [blockParam_norm_sq]; rfl
  refine ⟨hnorm ▸ integrable_finsetSum _ fun k _ ↦ (hk k).1, ?_⟩
  rw [hnorm, integral_finsetSum _ fun k _ ↦ (hk k).1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (hk k).2

private theorem gaussianReal_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v) (hX : HasLaw X (gaussianReal 0 v.toNNReal) P) :
    MemLp X 2 P ∧ (∫ ω, X ω ∂P = 0) ∧ ∫ ω, (X ω) ^ 2 ∂P = v := by
  have hm : ∫ ω, X ω ∂P = 0 := by
    simpa only [id_eq, hX.map_eq, integral_id_gaussianReal] using
      (integral_map hX.aemeasurable measurable_id.aestronglyMeasurable).symm
  have hsq : ∫ ω, (X ω) ^ 2 ∂P = v := by
    have hve := variance_eq_integral hX.aemeasurable
    simp only [hm, sub_zero] at hve
    rw [← hve, ← variance_id_map hX.aemeasurable, hX.map_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ hv]
  exact ⟨hX.memLp (memLp_id_gaussianReal' 2 (by simp)), hm, hsq⟩

private theorem indep_zero_mean_mul_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hXm : AEMeasurable X P) (hYm : AEMeasurable Y P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0) : ∫ ω, X ω * Y ω ∂P = 0 := by
  rw [hXY.integral_fun_mul_eq_mul_integral hXm.aestronglyMeasurable hYm.aestronglyMeasurable,
    hX0, hY0, mul_zero]

/-- Exact expected global squared norm `E[‖commErrorVec‖^2]` for independent mean-zero
Gaussian uplink and downlink noises. -/
theorem integral_norm_sq_commErrorVec_of_iIndepFun_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    {n_UL : Fin L → Ω → ℝ} {n_DL : Fin K → Fin L → Ω → ℝ}
    {σ_UL_sq : ℝ} {σ_DL_sq : Fin K → ℝ}
    (hσ_UL : 0 ≤ σ_UL_sq) (hσ_DL : ∀ k, 0 ≤ σ_DL_sq k)
    (hUL : ∀ i, HasLaw (n_UL i) (gaussianReal 0 σ_UL_sq.toNNReal) P)
    (hDL : ∀ k i, HasLaw (n_DL k i) (gaussianReal 0 (σ_DL_sq k).toNNReal) P)
    (hIndep : ∀ k : Fin K, iIndepFun (Sum.elim n_UL (n_DL k)) P) :
    Integrable (fun ω ↦
        ‖commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)‖ ^ 2) P ∧
      ∫ ω, ‖commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)‖ ^ 2 ∂P =
        (1 / (L : ℝ) ^ 2) * ∑ k : Fin K,
          (phi1Grad G'_val grad_g k * σ_UL_sq + phi2Grad grad_g k * σ_DL_sq k) := by
  by_cases hK : Nonempty (Fin K)
  · obtain ⟨k₀⟩ := hK
    have hUL_mom := fun i ↦ gaussianReal_moments hσ_UL (hUL i)
    have hDL_mom := fun k i ↦ gaussianReal_moments (hσ_DL k) (hDL k i)
    refine integral_norm_sq_commErrorVec G'_val grad_g
      (fun i ↦ (hUL_mom i).1) (fun k i ↦ (hDL_mom k i).1)
      (fun i ↦ (hUL_mom i).2.2) (fun k i ↦ (hDL_mom k i).2.2) ?_ ?_ ?_
    · intro i j hij
      exact indep_zero_mean_mul_integral
        ((hIndep k₀).indepFun (i := Sum.inl i) (j := Sum.inl j) (by simp [hij]))
        (hUL i).aemeasurable (hUL j).aemeasurable (hUL_mom i).2.1 (hUL_mom j).2.1
    · intro k i j hij
      exact indep_zero_mean_mul_integral
        ((hIndep k).indepFun (i := Sum.inr i) (j := Sum.inr j) (by simp [hij]))
        (hDL k i).aemeasurable (hDL k j).aemeasurable (hDL_mom k i).2.1 (hDL_mom k j).2.1
    · intro k i j
      exact indep_zero_mean_mul_integral
        ((hIndep k).indepFun (i := Sum.inl i) (j := Sum.inr j) (by simp))
        (hUL i).aemeasurable (hDL k j).aemeasurable (hUL_mom i).2.1 (hDL_mom k j).2.1
  · have : IsEmpty (Fin K) := not_nonempty_iff.mp hK
    have h0 : (fun ω ↦ ‖commErrorVec G'_val grad_g
        (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)‖ ^ 2) = fun _ ↦ 0 := by
      funext ω; rw [blockParam_norm_sq]; simp
    rw [h0]
    simp

end CommError

/-! ### One-Step Descent, Contraction, and Deterministic Recursion -/

section Descent

variable {K : ℕ} {d : Fin K → ℕ}

/-- One noisy gradient descent update `w - μ • (gradient F w + e)` (`cran4vfl.tex:1137`). -/
noncomputable def noisyGdStep (F : BlockParam K d → ℝ) (μ : ℝ)
    (w e : BlockParam K d) : BlockParam K d := w - μ • (gradient F w + e)

theorem noisyGdStep_def (F : BlockParam K d → ℝ) (μ : ℝ) :
    noisyGdStep F μ = fun w e ↦ w - μ • (gradient F w + e) := by rfl

@[simp, grind =]
theorem noisyGdStep_apply (F : BlockParam K d → ℝ) (μ : ℝ) (w e : BlockParam K d) :
    noisyGdStep F μ w e = w - μ • (gradient F w + e) := by rfl

theorem noisyGdStep_block (F : BlockParam K d → ℝ) (μ : ℝ) (w e : BlockParam K d) (k : Fin K) :
    noisyGdStep F μ w e k = w k - μ • ((gradient F w) k + e k) := by rfl

/-- One-step smooth descent inequality (`\eqref{eq: smooth bound}`): at `μ = 1 / β`, the inner
product `⟪∇F(w), e⟫` cancels identically. -/
theorem smooth_one_step_descent {β : ℝ} {F : BlockParam K d → ℝ}
    (hF : IsBetaSmooth F β) (hβ : 0 < β) (w e : BlockParam K d) :
    F (noisyGdStep F (1 / β) w e) ≤
      F w - (1 / (2 * β)) * ‖gradient F w‖ ^ 2 + (1 / (2 * β)) * ‖e‖ ^ 2 := by
  have hsm := hF.apply w (noisyGdStep F (1 / β) w e)
  have hdiff : noisyGdStep F (1 / β) w e - w = -(1 / β) • (gradient F w + e) := by
    rw [noisyGdStep_apply, sub_sub_cancel_left, neg_smul]
  rw [hdiff, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hβ.le),
    mul_pow, norm_add_sq_real] at hsm
  have halg : -(1 / β) * (‖gradient F w‖ ^ 2 + ⟪gradient F w, e⟫_ℝ) +
      β / 2 * ((1 / β) ^ 2 * (‖gradient F w‖ ^ 2 + 2 * ⟪gradient F w, e⟫_ℝ + ‖e‖ ^ 2)) =
      -(1 / (2 * β)) * ‖gradient F w‖ ^ 2 + (1 / (2 * β)) * ‖e‖ ^ 2 := by field_simp; ring
  linarith

/-- One-step contraction (`cran4vfl.tex:1172-1175`) with contraction factor `1 - α / β`. -/
theorem stronglyConvex_smooth_one_step_contraction {α β : ℝ} {F : BlockParam K d → ℝ}
    (hconv : IsAlphaStronglyConvex F α) (hsmooth : IsBetaSmooth F β)
    (hα : 0 < α) (hβ : 0 < β) (w w_star e : BlockParam K d) :
    F (noisyGdStep F (1 / β) w e) - F w_star ≤
      (1 - α / β) * (F w - F w_star) + (1 / (2 * β)) * ‖e‖ ^ 2 := by
  have hdesc := smooth_one_step_descent hsmooth hβ w e
  have hpl := norm_sq_gradient_ge_of_isAlphaStronglyConvex hconv hα w w_star
  have hscaled : (1 / (2 * β)) * (2 * α * (F w - F w_star)) ≤
      (1 / (2 * β)) * ‖gradient F w‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hpl (one_div_nonneg.mpr (by positivity))
  have hid : (1 / (2 * β)) * (2 * α * (F w - F w_star)) = (α / β) * (F w - F w_star) := by
    field_simp
  rw [hid] at hscaled
  linarith

/-- Multi-round noisy gradient descent trajectory driven by error sequence `e`. -/
noncomputable def noisyGdTrajectory (F : BlockParam K d → ℝ) (μ : ℝ)
    (e : ℕ → BlockParam K d) (w₀ : BlockParam K d) : ℕ → BlockParam K d
  | 0 => w₀
  | t + 1 => noisyGdStep F μ (noisyGdTrajectory F μ e w₀ t) (e t)

theorem noisyGdTrajectory_def (F : BlockParam K d → ℝ) (μ : ℝ)
    (e : ℕ → BlockParam K d) (w₀ : BlockParam K d) :
    noisyGdTrajectory F μ e w₀ = fun t ↦ Nat.rec w₀
      (fun k w_k ↦ noisyGdStep F μ w_k (e k)) t := by
  funext t; induction t with | zero => rfl | succ t ih => simp [noisyGdTrajectory, ih]

@[simp, grind =]
theorem noisyGdTrajectory_zero (F : BlockParam K d → ℝ) (μ : ℝ)
    (e : ℕ → BlockParam K d) (w₀ : BlockParam K d) :
    noisyGdTrajectory F μ e w₀ 0 = w₀ := by rfl

theorem noisyGdTrajectory_succ (F : BlockParam K d → ℝ) (μ : ℝ)
    (e : ℕ → BlockParam K d) (w₀ : BlockParam K d) (t : ℕ) :
    noisyGdTrajectory F μ e w₀ (t + 1) =
      noisyGdStep F μ (noisyGdTrajectory F μ e w₀ t) (e t) := by rfl

@[simp, grind =]
theorem noisyGdTrajectory_succ_apply (F : BlockParam K d → ℝ) (μ : ℝ)
    (e : ℕ → BlockParam K d) (w₀ : BlockParam K d) (t : ℕ) :
    noisyGdTrajectory F μ e w₀ (t + 1) =
      noisyGdTrajectory F μ e w₀ t -
        μ • (gradient F (noisyGdTrajectory F μ e w₀ t) + e t) := by rfl

/-- Deterministic `T`-round trajectory recursion (`\eqref{eq: original convergence}`). -/
theorem noisyGdTrajectory_sub_le {α β : ℝ} {F : BlockParam K d → ℝ}
    (hconv : IsAlphaStronglyConvex F α) (hsmooth : IsBetaSmooth F β)
    (hα : 0 < α) (hαβ : α ≤ β) (w₀ w_star : BlockParam K d)
    (e : ℕ → BlockParam K d) (T : ℕ) :
    F (noisyGdTrajectory F (1 / β) e w₀ T) - F w_star ≤
      (1 - α / β) ^ T * (F w₀ - F w_star) +
        (1 / (2 * β)) * ∑ t ∈ Finset.range T, (1 - α / β) ^ (T - 1 - t) * ‖e t‖ ^ 2 := by
  have hβ : 0 < β := hα.trans_le hαβ
  set ρ : ℝ := 1 - α / β
  have hρ_nonneg : 0 ≤ ρ := sub_nonneg.mpr ((div_le_one hβ).mpr hαβ)
  induction T with
  | zero => simp
  | succ T ih =>
    have hstep := stronglyConvex_smooth_one_step_contraction hconv hsmooth hα hβ
      (noisyGdTrajectory F (1 / β) e w₀ T) w_star (e T)
    have hmul := mul_le_mul_of_nonneg_left ih hρ_nonneg
    have hsum_eq : ∑ t ∈ Finset.range (T + 1), ρ ^ (T + 1 - 1 - t) * ‖e t‖ ^ 2 =
        ρ * (∑ t ∈ Finset.range T, ρ ^ (T - 1 - t) * ‖e t‖ ^ 2) + ‖e T‖ ^ 2 := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_lt : t < T := Finset.mem_range.mp ht
      have hpow : T - t = (T - 1 - t) + 1 := by omega
      rw [hpow, pow_succ', mul_assoc]
    rw [noisyGdTrajectory_succ, hsum_eq]
    calc F (noisyGdStep F (1 / β) (noisyGdTrajectory F (1 / β) e w₀ T) (e T)) - F w_star
        ≤ ρ * (F (noisyGdTrajectory F (1 / β) e w₀ T) - F w_star) +
            (1 / (2 * β)) * ‖e T‖ ^ 2 := hstep
      _ ≤ ρ * (ρ ^ T * (F w₀ - F w_star) + (1 / (2 * β)) *
              ∑ t ∈ Finset.range T, ρ ^ (T - 1 - t) * ‖e t‖ ^ 2) +
            (1 / (2 * β)) * ‖e T‖ ^ 2 := by linarith
      _ = ρ ^ (T + 1) * (F w₀ - F w_star) + (1 / (2 * β)) *
            (ρ * ∑ t ∈ Finset.range T, ρ ^ (T - 1 - t) * ‖e t‖ ^ 2 + ‖e T‖ ^ 2) := by ring

end Descent

/-! ### Theorem 1: Convergence Bounds (`1/(2 L^2 β)` Sharp and `3/(2 L^2 β)` Paper) -/

section Theorem1

variable {L K : ℕ} {d : Fin K → ℕ}

/-- Optimality gap term `B(T)` from `\eqref{eq: optimality gap}` (`cran4vfl.tex:629`). -/
noncomputable def optimalityGapB (T : ℕ) (ρ : ℝ) (Phi1 Phi2 : ℕ → Fin K → ℝ)
    (σ_UL_sq : ℕ → ℝ) (σ_DL_sq : ℕ → Fin K → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T, ρ ^ (T - 1 - t) *
    ∑ k : Fin K, (Phi1 t k * σ_UL_sq t + Phi2 t k * σ_DL_sq t k)

theorem optimalityGapB_def (T : ℕ) (ρ : ℝ) (Phi1 Phi2 : ℕ → Fin K → ℝ)
    (σ_UL_sq : ℕ → ℝ) (σ_DL_sq : ℕ → Fin K → ℝ) :
    optimalityGapB T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq = ∑ t ∈ Finset.range T,
      ρ ^ (T - 1 - t) * ∑ k : Fin K, (Phi1 t k * σ_UL_sq t + Phi2 t k * σ_DL_sq t k) := by rfl

@[simp, grind =]
theorem optimalityGapB_apply (T : ℕ) (ρ : ℝ) (Phi1 Phi2 : ℕ → Fin K → ℝ)
    (σ_UL_sq : ℕ → ℝ) (σ_DL_sq : ℕ → Fin K → ℝ) :
    optimalityGapB T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq = ∑ t ∈ Finset.range T,
      ρ ^ (T - 1 - t) * ∑ k : Fin K, (Phi1 t k * σ_UL_sq t + Phi2 t k * σ_DL_sq t k) := by rfl

theorem optimalityGapB_nonneg {T : ℕ} {ρ : ℝ} {Phi1 Phi2 : ℕ → Fin K → ℝ}
    {σ_UL_sq : ℕ → ℝ} {σ_DL_sq : ℕ → Fin K → ℝ} (hρ : 0 ≤ ρ)
    (hPhi1 : ∀ t ∈ Finset.range T, ∀ k, 0 ≤ Phi1 t k)
    (hPhi2 : ∀ t ∈ Finset.range T, ∀ k, 0 ≤ Phi2 t k)
    (hUL : ∀ t ∈ Finset.range T, 0 ≤ σ_UL_sq t)
    (hDL : ∀ t ∈ Finset.range T, ∀ k, 0 ≤ σ_DL_sq t k) :
    0 ≤ optimalityGapB T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq :=
  Finset.sum_nonneg fun t ht ↦ mul_nonneg (pow_nonneg hρ _) <| Finset.sum_nonneg fun k _ ↦
    add_nonneg (mul_nonneg (hPhi1 t ht k) (hUL t ht)) (mul_nonneg (hPhi2 t ht k) (hDL t ht k))

/-- **Sharp Theorem 1 (`cran4vfl.tex:1187`)**: `1 / (2 L^2 β)` optimality-gap bound. -/
theorem convergence_optimalityGap_sharp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : ℝ} {F : BlockParam K d → ℝ}
    (hconv : IsAlphaStronglyConvex F α) (hsmooth : IsBetaSmooth F β)
    (hα : 0 < α) (hαβ : α ≤ β)
    (w₀ : Ω → BlockParam K d) (w_star : BlockParam K d) (e : ℕ → Ω → BlockParam K d)
    (Phi1 Phi2 : ℕ → Fin K → ℝ) (σ_UL_sq : ℕ → ℝ) (σ_DL_sq : ℕ → Fin K → ℝ) (T : ℕ)
    (hF0_int : Integrable (fun ω ↦ F (w₀ ω) - F w_star) P)
    (hFT_int : Integrable
      (fun ω ↦ F (noisyGdTrajectory F (1 / β) (fun s ↦ e s ω) (w₀ ω) T) - F w_star) P)
    (he_int : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ ‖e t ω‖ ^ 2) P)
    (he_bound : ∀ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂P ≤
      (1 / (L : ℝ) ^ 2) * ∑ k : Fin K, (Phi1 t k * σ_UL_sq t + Phi2 t k * σ_DL_sq t k)) :
    ∫ ω, (F (noisyGdTrajectory F (1 / β) (fun s ↦ e s ω) (w₀ ω) T) - F w_star) ∂P ≤
      (1 - α / β) ^ T * ∫ ω, (F (w₀ ω) - F w_star) ∂P +
        (1 / (2 * (L : ℝ) ^ 2 * β)) *
          optimalityGapB T (1 - α / β) Phi1 Phi2 σ_UL_sq σ_DL_sq := by
  have hβ : 0 < β := hα.trans_le hαβ
  set ρ : ℝ := 1 - α / β
  have hρ_nonneg : 0 ≤ ρ := sub_nonneg.mpr ((div_le_one hβ).mpr hαβ)
  let rhs : Ω → ℝ := fun ω ↦
    ρ ^ T * (F (w₀ ω) - F w_star) +
      (1 / (2 * β)) * ∑ t ∈ Finset.range T, ρ ^ (T - 1 - t) * ‖e t ω‖ ^ 2
  have hsum_int : Integrable
      (fun ω ↦ ∑ t ∈ Finset.range T, ρ ^ (T - 1 - t) * ‖e t ω‖ ^ 2) P :=
    integrable_finsetSum _ fun t ht ↦ (he_int t ht).const_mul _
  have hrhs_int : Integrable rhs P := (hF0_int.const_mul (ρ ^ T)).add (hsum_int.const_mul _)
  have hint_mono := integral_mono hFT_int hrhs_int fun ω ↦
    noisyGdTrajectory_sub_le hconv hsmooth hα hαβ (w₀ ω) w_star (fun s ↦ e s ω) T
  have hrhs_eq : ∫ ω, rhs ω ∂P = ρ ^ T * (∫ ω, (F (w₀ ω) - F w_star) ∂P) +
      (1 / (2 * β)) * ∑ t ∈ Finset.range T, ρ ^ (T - 1 - t) * ∫ ω, ‖e t ω‖ ^ 2 ∂P := by
    dsimp only [rhs]
    rw [integral_add (hF0_int.const_mul _) (hsum_int.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun t ht ↦ (he_int t ht).const_mul _]
    congr 2; exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
  have hsum_bound : ∑ t ∈ Finset.range T, ρ ^ (T - 1 - t) * ∫ ω, ‖e t ω‖ ^ 2 ∂P ≤
      (1 / (L : ℝ) ^ 2) * optimalityGapB T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq := by
    rw [optimalityGapB_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he_bound t ht) (pow_nonneg hρ_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsum_bound
    (one_div_nonneg.mpr (by positivity : 0 ≤ 2 * β))
  have hcoeff : (1 / (2 * β)) *
      ((1 / (L : ℝ) ^ 2) * optimalityGapB T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq) =
      (1 / (2 * (L : ℝ) ^ 2 * β)) * optimalityGapB T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq := by ring
  linarith [hint_mono, hrhs_eq, hmul, hcoeff]

/-- **Stated Theorem 1 (`\label{the1}`, `cran4vfl.tex:625`)**: `3 / (2 L^2 β)` bound. -/
theorem convergence_optimalityGap_paper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : ℝ} {F : BlockParam K d → ℝ}
    (hconv : IsAlphaStronglyConvex F α) (hsmooth : IsBetaSmooth F β)
    (hα : 0 < α) (hαβ : α ≤ β)
    (w₀ : Ω → BlockParam K d) (w_star : BlockParam K d) (e : ℕ → Ω → BlockParam K d)
    (Phi1 Phi2 : ℕ → Fin K → ℝ) (σ_UL_sq : ℕ → ℝ) (σ_DL_sq : ℕ → Fin K → ℝ) (T : ℕ)
    (hPhi1 : ∀ t ∈ Finset.range T, ∀ k, 0 ≤ Phi1 t k)
    (hPhi2 : ∀ t ∈ Finset.range T, ∀ k, 0 ≤ Phi2 t k)
    (hUL : ∀ t ∈ Finset.range T, 0 ≤ σ_UL_sq t)
    (hDL : ∀ t ∈ Finset.range T, ∀ k, 0 ≤ σ_DL_sq t k)
    (hF0_int : Integrable (fun ω ↦ F (w₀ ω) - F w_star) P)
    (hFT_int : Integrable
      (fun ω ↦ F (noisyGdTrajectory F (1 / β) (fun s ↦ e s ω) (w₀ ω) T) - F w_star) P)
    (he_int : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ ‖e t ω‖ ^ 2) P)
    (he_bound : ∀ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂P ≤
      (1 / (L : ℝ) ^ 2) * ∑ k : Fin K, (Phi1 t k * σ_UL_sq t + Phi2 t k * σ_DL_sq t k)) :
    ∫ ω, (F (noisyGdTrajectory F (1 / β) (fun s ↦ e s ω) (w₀ ω) T) - F w_star) ∂P ≤
      (1 - α / β) ^ T * ∫ ω, (F (w₀ ω) - F w_star) ∂P +
        (3 / (2 * (L : ℝ) ^ 2 * β)) *
          optimalityGapB T (1 - α / β) Phi1 Phi2 σ_UL_sq σ_DL_sq := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hB := optimalityGapB_nonneg (sub_nonneg.mpr ((div_le_one hβ).mpr hαβ)) hPhi1 hPhi2 hUL hDL
  have hsharp := convergence_optimalityGap_sharp (L := L) hconv hsmooth hα hαβ w₀ w_star e
    Phi1 Phi2 σ_UL_sq σ_DL_sq T hF0_int hFT_int he_int he_bound
  have hle : 1 / (2 * (L : ℝ) ^ 2 * β) ≤ 3 / (2 * (L : ℝ) ^ 2 * β) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact hsharp.trans (add_le_add_right (mul_le_mul_of_nonneg_right hle hB) _)

private theorem aemeasurable_commErrorVec_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (G'_val : Fin L → ℝ)
    (grad_g : Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)))
    {n_UL : Fin L → Ω → ℝ} {n_DL : Fin K → Fin L → Ω → ℝ}
    (hn_UL : ∀ i, AEMeasurable (n_UL i) P) (hn_DL : ∀ k i, AEMeasurable (n_DL k i) P) :
    AEStronglyMeasurable
      (fun ω ↦ commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)) P := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → BlockParam K d) (m : Fin K),
      (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := fun s f m ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have heq : (fun ω ↦ commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)) =
      fun ω ↦ (1 / (L : ℝ)) • ∑ k : Fin K, ∑ i : Fin L,
        (G'_val i * n_UL i ω + n_DL k i ω) • blockSingleCLM k (grad_g i k) := by
    funext ω; apply PiLp.ext; intro m
    rw [commErrorVec_apply, PiLp.smul_apply, hsum]
    congr 1; symm; rw [Finset.sum_eq_single m]
    · rw [hsum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [PiLp.smul_apply, blockSingleCLM_apply, PiLp.single_eq_same]
    · intro k _ hk; rw [hsum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [PiLp.smul_apply, blockSingleCLM_apply, PiLp.single_eq_of_ne 2 hk.symm, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  rw [heq]
  refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_smul (1 / (L : ℝ))
  exact (((hn_UL i).aestronglyMeasurable.const_mul _).add
    (hn_DL k i).aestronglyMeasurable).smul_const (blockSingleCLM k (grad_g i k))

private theorem integrable_trajectory_sub_of_smooth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β : ℝ} {F : BlockParam K d → ℝ}
    {g : BlockParam K d → BlockParam K d} (hconv : IsAlphaStronglyConvex F α)
    (hlip : TauCeti.HasLipschitzGrad β F g) (hα : 0 < α) (hαβ : α ≤ β)
    (w₀ : Ω → BlockParam K d) (hw₀ : AEStronglyMeasurable w₀ P) (w_star : BlockParam K d)
    (e : ℕ → Ω → BlockParam K d) (he_meas : ∀ t, AEStronglyMeasurable (e t) P)
    (hF0_int : Integrable (fun ω ↦ F (w₀ ω) - F w_star) P)
    (he_int : ∀ t, Integrable (fun ω ↦ ‖e t ω‖ ^ 2) P) (T : ℕ) :
    Integrable
      (fun ω ↦ F (noisyGdTrajectory F (1 / β) (fun s ↦ e s ω) (w₀ ω) T) - F w_star) P := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hcont_grad : Continuous (gradient F) :=
    (funext (gradient_eq_of_hasLipschitzGrad hlip)) ▸ hlip.continuous_grad
  have hw_meas : ∀ t : ℕ,
      AEStronglyMeasurable (fun ω ↦ noisyGdTrajectory F (1 / β) (fun s ↦ e s ω) (w₀ ω) t) P := by
    intro t; induction t with
    | zero => simpa using hw₀
    | succ t ih =>
      simp only [noisyGdTrajectory_succ_apply]
      exact ih.sub
        (((hcont_grad.comp_aestronglyMeasurable ih).add (he_meas t)).const_smul (1 / β))
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ F (noisyGdTrajectory F (1 / β) (fun s ↦ e s ω) (w₀ ω) T) - F w_star) P :=
    (hlip.continuous.comp_aestronglyMeasurable (hw_meas T)).sub aestronglyMeasurable_const
  set ρ : ℝ := 1 - α / β
  let C : ℝ := (1 / (2 * α)) * ‖gradient F w_star‖ ^ 2
  let gsum : Ω → ℝ := fun ω ↦ ρ ^ T * (F (w₀ ω) - F w_star) +
    (1 / (2 * β)) * ∑ t ∈ Finset.range T, ρ ^ (T - 1 - t) * ‖e t ω‖ ^ 2
  have hbound_int : Integrable (fun ω ↦ C + ‖gsum ω‖) P := (integrable_const C).add
    (((hF0_int.const_mul (ρ ^ T)).add
      ((integrable_finsetSum _ fun t _ ↦ (he_int t).const_mul _).const_mul _)).norm)
  refine hbound_int.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlow := sub_div_two_mul_norm_sq_grad_le hconv hα w_star
    (noisyGdTrajectory F (1 / β) (fun s ↦ e s ω) (w₀ ω) T)
  have hupp := noisyGdTrajectory_sub_le hconv (isBetaSmooth_of_hasLipschitzGrad hlip) hα hαβ
    (w₀ ω) w_star (fun s ↦ e s ω) T
  have hC_nonneg : 0 ≤ C := mul_nonneg (one_div_nonneg.mpr (by positivity)) (sq_nonneg _)
  have habs := abs_nonneg (gsum ω)
  have hle : gsum ω ≤ |gsum ω| := le_abs_self _
  have hge : -|gsum ω| ≤ gsum ω := neg_abs_le _
  simp_rw [Real.norm_eq_abs]
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> dsimp only [C, gsum] at * <;> linarith

/-- **End-to-end Theorem 1 for linear local predictors (`linearLocalPred`)**: discharges both
`commErrorVec` error moments (via `phi1Feature`, `phi2Feature`) and trajectory integrability. -/
theorem convergence_linearPred_of_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β : ℝ} {F : BlockParam K d → ℝ}
    {g : BlockParam K d → BlockParam K d} (hconv : StrongConvexOn Set.univ α F)
    (hlip : TauCeti.HasLipschitzGrad β F g) (hα : 0 < α) (hαβ : α ≤ β)
    (w₀ : Ω → BlockParam K d) (hw₀ : AEStronglyMeasurable w₀ P) (w_star : BlockParam K d)
    (hF0_int : Integrable (fun ω ↦ F (w₀ ω) - F w_star) P)
    (x : Fin L → BlockParam K d) (w_ref : ℕ → Fin L → BlockParam K d)
    (G'_val : ℕ → Fin L → ℝ) (n_UL : ℕ → Fin L → Ω → ℝ) (n_DL : ℕ → Fin K → Fin L → Ω → ℝ)
    (σ_UL_sq : ℕ → ℝ) (σ_DL_sq : ℕ → Fin K → ℝ)
    (hσ_UL : ∀ t, 0 ≤ σ_UL_sq t) (hσ_DL : ∀ t k, 0 ≤ σ_DL_sq t k)
    (hUL : ∀ t i, HasLaw (n_UL t i) (gaussianReal 0 (σ_UL_sq t).toNNReal) P)
    (hDL : ∀ t k i, HasLaw (n_DL t k i) (gaussianReal 0 (σ_DL_sq t k).toNNReal) P)
    (hIndep : ∀ t (k : Fin K), iIndepFun (Sum.elim (n_UL t) (n_DL t k)) P) (T : ℕ) :
    let grad_g : ℕ → Fin L → (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) :=
      fun t i k ↦ gradient (fun u ↦ linearLocalPred u (x i k)) (w_ref t i k)
    let e : ℕ → Ω → BlockParam K d := fun t ω ↦
      commErrorVec (G'_val t) (grad_g t) (fun i ↦ n_UL t i ω) (fun k i ↦ n_DL t k i ω)
    let B_feat := optimalityGapB T (1 - α / β)
      (fun t ↦ phi1Feature (G'_val t) x) (fun _ ↦ phi2Feature x) σ_UL_sq σ_DL_sq
    ∫ ω, (F (noisyGdTrajectory F (1 / β) (fun s ↦ e s ω) (w₀ ω) T) - F w_star) ∂P ≤
        (1 - α / β) ^ T * ∫ ω, (F (w₀ ω) - F w_star) ∂P +
          (1 / (2 * (L : ℝ) ^ 2 * β)) * B_feat ∧
      ∫ ω, (F (noisyGdTrajectory F (1 / β) (fun s ↦ e s ω) (w₀ ω) T) - F w_star) ∂P ≤
        (1 - α / β) ^ T * ∫ ω, (F (w₀ ω) - F w_star) ∂P +
          (3 / (2 * (L : ℝ) ^ 2 * β)) * B_feat := by
  intro grad_g e B_feat
  have hconv' : IsAlphaStronglyConvex F α :=
    isAlphaStronglyConvex_of_strongConvexOn hconv (fun x ↦ (hlip.hasFDerivAt x).differentiableAt)
  have hsmooth' : IsBetaSmooth F β := isBetaSmooth_of_hasLipschitzGrad hlip
  have he_mom : ∀ t : ℕ, Integrable (fun ω ↦ ‖e t ω‖ ^ 2) P ∧
      ∫ ω, ‖e t ω‖ ^ 2 ∂P = (1 / (L : ℝ) ^ 2) * ∑ k : Fin K,
        (phi1Feature (G'_val t) x k * σ_UL_sq t + phi2Feature x k * σ_DL_sq t k) := fun t ↦ by
    have hm := integral_norm_sq_commErrorVec_of_iIndepFun_gaussianReal (G'_val t) (grad_g t)
      (hσ_UL t) (hσ_DL t) (hUL t) (hDL t) (hIndep t)
    refine ⟨hm.1, hm.2.trans ?_⟩
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [phi1Feature_eq_phi1Grad_of_linear (G'_val t) x (w_ref t) k,
      phi2Feature_eq_phi2Grad_of_linear x (w_ref t) k]
  have he_meas : ∀ t : ℕ, AEStronglyMeasurable (e t) P := fun t ↦
    aemeasurable_commErrorVec_of_gaussian (G'_val t) (grad_g t)
      (fun i ↦ (hUL t i).aemeasurable) (fun k i ↦ (hDL t k i).aemeasurable)
  have hFT_int := integrable_trajectory_sub_of_smooth hconv' hlip hα hαβ w₀ hw₀ w_star e
    he_meas hF0_int (fun t ↦ (he_mom t).1) T
  exact ⟨convergence_optimalityGap_sharp (L := L) hconv' hsmooth' hα hαβ w₀ w_star e
      (fun t ↦ phi1Feature (G'_val t) x) (fun _ ↦ phi2Feature x) σ_UL_sq σ_DL_sq T
      hF0_int hFT_int (fun t _ ↦ (he_mom t).1) (fun t _ ↦ (he_mom t).2.le),
    convergence_optimalityGap_paper (L := L) hconv' hsmooth' hα hαβ w₀ w_star e
      (fun t ↦ phi1Feature (G'_val t) x) (fun _ ↦ phi2Feature x) σ_UL_sq σ_DL_sq T
      (fun t _ k ↦ phi1Feature_nonneg _ _ k) (fun _ _ k ↦ phi2Feature_nonneg _ k)
      (fun t _ ↦ hσ_UL t) (fun t _ k ↦ hσ_DL t k)
      hF0_int hFT_int (fun t _ ↦ (he_mom t).1) (fun t _ ↦ (he_mom t).2.le)⟩

end Theorem1

/-! ### Eq. (27) Counterexample and Joint Cloud-RAN Witness -/

section Witnesses

private noncomputable def unitVec1 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

private theorem norm_unitVec1 : ‖unitVec1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
  simp [unitVec1]

/-- **Counterexample to literal Eq. (27) (`\eqref{eq: phi}`, `cran4vfl.tex:634`) for nonlinear
local predictors**: with `K = 1, L = 1, d = 1`, `ℓ(z) = z^2 / 2`, `σ = id`, and
`g 0 u v = (9 + ‖v‖^2) * ⟪u, v⟫_ℝ`, `phi1Feature < phi1Grad`, `phi2Feature < phi2Grad`,
and both the `1/(2 L^2 β)` and `3/(2 L^2 β)` Theorem 1 bounds using feature norms fail at `T = 1`.
-/
theorem exists_counterexample_eq27_phi_feature_vs_grad :
    ∃ (d : Fin 1 → ℕ) (ℓ : Fin 1 → ℝ → ℝ) (σ : ℝ → ℝ)
      (g : (k : Fin 1) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
      (x : Fin 1 → BlockParam 1 d)
      (r : (k : Fin 1) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
      (w₀ w_star : BlockParam 1 d) (G'_val : Fin 1 → ℝ)
      (grad_g : Fin 1 → (k : Fin 1) → EuclideanSpace ℝ (Fin (d k)))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n_UL : Fin 1 → Ω → ℝ) (n_DL : Fin 1 → Fin 1 → Ω → ℝ),
      let F := compositeErmObjective ℓ σ g x r 0
      let α : ℝ := 100
      let β : ℝ := 100
      let e : ℕ → Ω → BlockParam 1 d :=
        fun _ ω ↦ commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)
      IsAlphaStronglyConvex F α ∧ IsBetaSmooth F β ∧ 0 < α ∧ α ≤ β ∧
      IsMinOn F Set.univ w_star ∧
      (∀ i, HasDerivAt (fun z ↦ ℓ i (σ z)) (G'_val i) (aggPrediction g w₀ (x i))) ∧
      (∀ i k, HasGradientAt (fun u ↦ g k u (x i k)) (grad_g i k) (w₀ k)) ∧
      HasLaw (n_UL 0) (gaussianReal 0 1) P ∧
      HasLaw (n_DL 0 0) (gaussianReal 0 1) P ∧ IndepFun (n_UL 0) (n_DL 0 0) P ∧
      phi1Feature G'_val x 0 < phi1Grad G'_val grad_g 0 ∧
      phi2Feature x 0 < phi2Grad grad_g 0 ∧
      (1 / (1 : ℝ) ^ 2) * (phi1Feature G'_val x 0 * 1 + phi2Feature x 0 * 1) <
        ∫ ω, ‖e 0 ω‖ ^ 2 ∂P ∧
      (1 - α / β) ^ 1 * (F w₀ - F w_star) + (3 / (2 * (1 : ℝ) ^ 2 * β)) *
        optimalityGapB 1 (1 - α / β) (fun _ ↦ phi1Feature G'_val x)
          (fun _ ↦ phi2Feature x) (fun _ ↦ 1) (fun _ _ ↦ 1) <
        ∫ ω, (F (noisyGdTrajectory F (1 / β) (fun s ↦ e s ω) w₀ 1) - F w_star) ∂P := by
  let d : Fin 1 → ℕ := fun _ ↦ 1
  let ℓ : Fin 1 → ℝ → ℝ := fun _ z ↦ z ^ 2 / 2
  let σ : ℝ → ℝ := id
  let g : (k : Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ u v ↦ (9 + ‖v‖ ^ 2) * ⟪u, v⟫_ℝ
  let x : Fin 1 → BlockParam 1 d := fun _ ↦ WithLp.toLp 2 (fun _ ↦ unitVec1)
  let r : (k : Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let w₀ : BlockParam 1 d := WithLp.toLp 2 (fun _ ↦ (1 / 10 : ℝ) • unitVec1)
  let w_star : BlockParam 1 d := 0
  let G'_val : Fin 1 → ℝ := fun _ ↦ 1
  let grad_g : Fin 1 → (k : Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ (10 : ℝ) • unitVec1
  let F : BlockParam 1 d → ℝ := compositeErmObjective ℓ σ g x r 0
  have hx0 : x 0 0 = unitVec1 := rfl
  have hg_eval : ∀ u : EuclideanSpace ℝ (Fin 1), g 0 u (x 0 0) = 10 * ⟪u, unitVec1⟫_ℝ :=
    fun u ↦ by simp only [g, hx0, norm_unitVec1, one_pow]; norm_num
  have he₀_inner : ∀ u : EuclideanSpace ℝ (Fin 1), ⟪u, unitVec1⟫_ℝ ^ 2 = ‖u‖ ^ 2 := fun u ↦ by
    have hnorm : ‖u‖ ^ 2 = (u 0) ^ 2 := by
      simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 ↦ ℝ) u
    have hin : ⟪u, unitVec1⟫_ℝ = u 0 := by simp [PiLp.inner_apply, unitVec1]
    rw [hin, hnorm]
  have hF_eq : ∀ w : BlockParam 1 d, F w = 50 * ‖w‖ ^ 2 := fun w ↦ by
    have hw : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 := by simp [blockParam_norm_sq]
    simp only [F, compositeErmObjective_apply, ℓ, σ, id_eq, zero_mul, add_zero, Nat.cast_one,
      div_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [hg_eval (w 0), hw, ← he₀_inner (w 0)]; ring
  have hF_fderiv : ∀ w : BlockParam 1 d, HasFDerivAt F (innerSL ℝ ((100 : ℝ) • w)) w := fun w ↦ by
    have hfun : F = fun v : BlockParam 1 d ↦ (50 : ℝ) • ‖v‖ ^ 2 := funext hF_eq
    rw [hfun]
    refine ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_smul (50 : ℝ)).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]; ring
  have hF_grad : ∀ w : BlockParam 1 d, gradient F w = (100 : ℝ) • w := fun w ↦ by
    have hd : HasGradientAt F ((100 : ℝ) • w) w := by
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL ((100 : ℝ) • w)]
      exact hF_fderiv w
    exact hd.gradient
  have hquad_id : ∀ u v : BlockParam 1 d,
      50 * ‖v‖ ^ 2 - (50 * ‖u‖ ^ 2 + ⟪(100 : ℝ) • u, v - u⟫_ℝ + (100 / 2) * ‖v - u‖ ^ 2) = 0 := by
    intro u v
    rw [real_inner_smul_left, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm v u]
    ring
  have hconv : IsAlphaStronglyConvex F 100 := fun u v ↦ by
    rw [hF_grad u, hF_eq u, hF_eq v]; linarith [hquad_id u v]
  have hsmooth : IsBetaSmooth F 100 := fun u v ↦ by
    rw [hF_grad u, hF_eq u, hF_eq v]; linarith [hquad_id u v]
  have hmin : IsMinOn F Set.univ w_star := fun w _ ↦ by
    change F w_star ≤ F w
    rw [hF_eq w, hF_eq w_star]
    simp only [w_star, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity
  have hG'_deriv : ∀ i, HasDerivAt (fun z ↦ ℓ i (σ z)) (G'_val i) (aggPrediction g w₀ (x i)) := by
    intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    have hagg : aggPrediction g w₀ (x 0) = 1 := by
      rw [aggPrediction_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      change g 0 (w₀ 0) (x 0 0) = 1
      rw [hg_eval (w₀ 0)]
      change 10 * ⟪(1 / 10 : ℝ) • unitVec1, unitVec1⟫_ℝ = 1
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitVec1]; norm_num
    rw [hagg]
    simpa [ℓ, σ, G'_val] using (hasDerivAt_pow 2 (1 : ℝ)).div_const 2
  have hg_grad : ∀ i k, HasGradientAt (fun u ↦ g k u (x i k)) (grad_g i k) (w₀ k) := by
    intro i k; obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [show (fun u ↦ g 0 u (x 0 0)) = InnerProductSpace.toDual ℝ _ ((10 : ℝ) • unitVec1) by
      funext u; rw [hg_eval u]; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm],
      hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ _ ((10 : ℝ) • unitVec1)).hasFDerivAt
  let μ : Measure ℝ := gaussianReal 0 1
  let Ω := ℝ × ℝ
  let P : Measure Ω := μ.prod μ
  let n_UL : Fin 1 → Ω → ℝ := fun _ ω ↦ ω.1
  let n_DL : Fin 1 → Fin 1 → Ω → ℝ := fun _ _ ω ↦ ω.2
  have hUL_law : HasLaw (n_UL 0) (gaussianReal 0 1) P := by
    simpa [n_UL, μ] using measurePreserving_fst.hasLaw
  have hDL_law : HasLaw (n_DL 0 0) (gaussianReal 0 1) P := by
    simpa [n_DL, μ] using measurePreserving_snd.hasLaw
  have hUL_mom := gaussianReal_moments zero_le_one (by simpa using hUL_law)
  have hDL_mom := gaussianReal_moments zero_le_one (by simpa using hDL_law)
  have hind : IndepFun (n_UL 0) (n_DL 0 0) P := indepFun_prod measurable_id measurable_id
  have he_moment := integral_norm_sq_commErrorVec G'_val grad_g
    (fun _ ↦ hUL_mom.1) (fun _ _ ↦ hDL_mom.1) (fun _ ↦ hUL_mom.2.2) (fun _ _ ↦ hDL_mom.2.2)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun _ i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun _ _ _ ↦ indep_zero_mean_mul_integral hind hUL_law.aemeasurable hDL_law.aemeasurable
      hUL_mom.2.1 hDL_mom.2.1)
  have he_val : ∫ ω, ‖commErrorVec G'_val grad_g (fun i ↦ n_UL i ω)
      (fun k i ↦ n_DL k i ω)‖ ^ 2 ∂P = 200 := by
    rw [he_moment.2]
    simp [phi1Grad_apply, phi2Grad_apply, G'_val, grad_g, norm_smul, norm_unitVec1]; norm_num
  have hphi1 : phi1Feature G'_val x 0 < phi1Grad G'_val grad_g 0 := by
    simp [phi1Feature_apply, phi1Grad_apply, G'_val, hx0, grad_g, d, norm_smul, norm_unitVec1]
  have hphi2 : phi2Feature x 0 < phi2Grad grad_g 0 := by
    simp [phi2Feature_apply, phi2Grad_apply, hx0, grad_g, d, norm_smul, norm_unitVec1]
  have hfeat_var : (1 / (1 : ℝ) ^ 2) * (phi1Feature G'_val x 0 * 1 + phi2Feature x 0 * 1) <
      ∫ ω, ‖commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)‖ ^ 2 ∂P := by
    rw [he_val]
    simp [phi1Feature_apply, phi2Feature_apply, G'_val, hx0, d, norm_unitVec1]; norm_num
  have htraj_eq : ∀ ω : Ω,
      F (noisyGdTrajectory F (1 / 100) (fun _ ↦ commErrorVec G'_val grad_g
          (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)) w₀ 1) - F w_star =
        (1 / 200 : ℝ) *
          ‖commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)‖ ^ 2 := fun ω ↦ by
    have hstep : w₀ - (1 / 100 : ℝ) • (gradient F w₀ +
        commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)) =
        -(1 / 100 : ℝ) •
          commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω) := by
      rw [hF_grad w₀, smul_add, smul_smul]; norm_num
    rw [noisyGdTrajectory_succ_apply, noisyGdTrajectory_zero, hstep, hF_eq, hF_eq w_star]
    simp only [w_star, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 100), norm_zero, sq, mul_zero, sub_zero]
    ring
  have hFT_val : ∫ ω, (F (noisyGdTrajectory F (1 / 100) (fun _ ↦ commErrorVec G'_val grad_g
      (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)) w₀ 1) - F w_star) ∂P = 1 := by
    simp_rw [htraj_eq]; rw [integral_const_mul, he_val]; norm_num
  refine ⟨d, ℓ, σ, g, x, r, w₀, w_star, G'_val, grad_g, Ω, inferInstance, P, inferInstance,
    n_UL, n_DL, hconv, hsmooth, by norm_num, le_rfl, hmin, hG'_deriv, hg_grad,
    hUL_law, hDL_law, hind, hphi1, hphi2, hfeat_var, ?_⟩
  rw [hFT_val]
  simp only [optimalityGapB_apply, Finset.range_one, Finset.sum_singleton, tsub_zero,
    Finset.univ_unique, Fin.default_eq_zero, phi1Feature_apply, phi2Feature_apply, G'_val, hx0,
    norm_unitVec1, one_pow, mul_one, d]
  norm_num

/-- **Joint Cloud-RAN non-vacuity witness**: constructs a concrete `K = 2, L = 1, M = 1, N = 2`
Cloud-RAN VFL system satisfying Assumptions 1-2, positive noise variances, `CloudRAN` Gaussian
channel laws, and both Theorem 1 bounds for every round `T`. -/
theorem exists_joint_vfl_convergence_witness (T : ℕ) :
    ∃ (d : Fin 2 → ℕ) (ℓ : Fin 1 → ℝ → ℝ) (σ : ℝ → ℝ)
      (g : (k : Fin 2) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
      (x : Fin 1 → BlockParam 2 d)
      (r : (k : Fin 2) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
      (w₀ w_star : BlockParam 2 d) (G'_val : Fin 1 → ℝ)
      (Q_UL_n Q_DL_n : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ)
      (m_beam : Fin 1 × Fin 2 → ℂ) (b_DL : Fin 2 → ℂ) (h_DL : Fin 2 → Fin 1 × Fin 2 → ℂ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (z_UL q_UL q_DL : Ω → Fin 1 × Fin 2 → ℂ) (z_DL : Fin 2 → Ω → ℂ),
      let F := compositeErmObjective ℓ σ g x r 1
      let σ_UL_sq := uplinkNoiseVar 1 (Matrix.blockDiagonal Q_UL_n) m_beam 1
      let σ_DL_sq : Fin 2 → ℝ :=
        fun k ↦ downlinkNoiseVar (b_DL k) 1 (h_DL k) (Matrix.blockDiagonal Q_DL_n)
      let n_UL : Fin 1 → Ω → ℝ := fun _ ω ↦ effectiveUplinkNoise m_beam 1 (z_UL ω) (q_UL ω)
      let n_DL : Fin 2 → Fin 1 → Ω → ℝ :=
        fun k _ ω ↦ effectiveDownlinkNoise (b_DL k) (h_DL k) (q_DL ω) (z_DL k ω)
      let grad_g : Fin 1 → (k : Fin 2) → EuclideanSpace ℝ (Fin (d k)) :=
        fun i k ↦ gradient (fun u ↦ g k u (x i k)) (w₀ k)
      let e : ℕ → Ω → BlockParam 2 d :=
        fun _ ω ↦ commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)
      let B_T := optimalityGapB T (1 - (1 : ℝ) / 3) (fun _ ↦ phi1Feature G'_val x)
        (fun _ ↦ phi2Feature x) (fun _ ↦ σ_UL_sq) (fun _ ↦ σ_DL_sq)
      (∀ n, IsPosDiag (Q_UL_n n)) ∧ (∀ n, IsPosDiag (Q_DL_n n)) ∧
      (∀ k, g k = linearLocalPred) ∧ 0 < σ_UL_sq ∧ (∀ k, 0 < σ_DL_sq k) ∧
      HasLaw z_UL (TauCeti.Probability.properComplexGaussianMeasure 0 ((1 : ℂ) • 1)) P ∧
      HasLaw q_UL (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.blockDiagonal Q_UL_n)) P ∧
      HasLaw q_DL (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.blockDiagonal Q_DL_n)) P ∧
      (∀ k, HasLaw (fun ω (_ : Fin 1) ↦ z_DL k ω)
        (TauCeti.Probability.properComplexGaussianMeasure 0 ((1 : ℂ) • 1)) P) ∧
      IsAlphaStronglyConvex F 1 ∧ IsBetaSmooth F 3 ∧ IsMinOn F Set.univ w_star ∧
      (∀ i, HasDerivAt (fun z ↦ ℓ i (σ z)) (G'_val i) (aggPrediction g w₀ (x i))) ∧
      0 < F w₀ - F w_star ∧
      (∫ ω, ‖e 0 ω‖ ^ 2 ∂P = (1 / (1 : ℝ) ^ 2) * ∑ k : Fin 2,
        (phi1Feature G'_val x k * σ_UL_sq + phi2Feature x k * σ_DL_sq k)) ∧
      ∫ ω, (F (noisyGdTrajectory F (1 / 3) (fun s ↦ e s ω) w₀ T) - F w_star) ∂P ≤
        (1 - (1 : ℝ) / 3) ^ T * (F w₀ - F w_star) + (1 / (2 * (1 : ℝ) ^ 2 * 3)) * B_T ∧
      ∫ ω, (F (noisyGdTrajectory F (1 / 3) (fun s ↦ e s ω) w₀ T) - F w_star) ∂P ≤
        (1 - (1 : ℝ) / 3) ^ T * (F w₀ - F w_star) + (3 / (2 * (1 : ℝ) ^ 2 * 3)) * B_T := by
  let d : Fin 2 → ℕ := fun _ ↦ 1
  let ℓ : Fin 1 → ℝ → ℝ := fun _ z ↦ z ^ 2 / 2
  let σ : ℝ → ℝ := id
  let g : (k : Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ ↦ linearLocalPred
  let x₀ : BlockParam 2 d := WithLp.toLp 2 (fun _ ↦ unitVec1)
  let x : Fin 1 → BlockParam 2 d := fun _ ↦ x₀
  let r : (k : Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ ‖u‖ ^ 2 / 2
  let w₀ : BlockParam 2 d := (1 / 2 : ℝ) • x₀
  let w_star : BlockParam 2 d := 0
  let G'_val : Fin 1 → ℝ := fun _ ↦ 1
  let F : BlockParam 2 d → ℝ := compositeErmObjective ℓ σ g x r 1
  have hx₀_norm_sq : ‖x₀‖ ^ 2 = 2 := by simp [blockParam_norm_sq, x₀, d, norm_unitVec1]
  have hF_eq : ∀ w : BlockParam 2 d, F w = ⟪w, x₀⟫_ℝ ^ 2 / 2 + ‖w‖ ^ 2 / 2 := fun w ↦ by
    have hagg := aggPrediction_linearLocalPred w x₀
    rw [aggPrediction_apply] at hagg
    simp only [F, compositeErmObjective_apply, ℓ, σ, id_eq, Nat.cast_one, div_one, one_mul,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, r]
    rw [show (∑ k : Fin 2, g k (w k) (x 0 k)) =
          ∑ k : Fin 2, linearLocalPred (w k) (x₀ k) from rfl,
      hagg, blockParam_norm_sq, ← Finset.sum_div]
  let gradF : BlockParam 2 d → BlockParam 2 d := fun w ↦ ⟪w, x₀⟫_ℝ • x₀ + w
  have hF_fderiv : ∀ w : BlockParam 2 d, HasFDerivAt F (innerSL ℝ (gradF w)) w := fun w ↦ by
    rw [show F = fun v ↦ (2⁻¹ : ℝ) * ⟪v, x₀⟫_ℝ ^ 2 + (2⁻¹ : ℝ) * ‖v‖ ^ 2 by
      funext v; rw [hF_eq v]; ring]
    have hl_in : HasFDerivAt (fun v : BlockParam 2 d ↦ ⟪v, x₀⟫_ℝ) (innerSL ℝ x₀) w := by
      rw [show (fun v : BlockParam 2 d ↦ ⟪v, x₀⟫_ℝ) = innerSL ℝ x₀ by
        funext v; simp [real_inner_comm]]
      exact (innerSL ℝ x₀).hasFDerivAt
    refine (((hl_in.pow 2).const_mul (2⁻¹ : ℝ)).add
      ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (2⁻¹ : ℝ))).congr_fderiv ?_
    ext v; simp only [gradF, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_add_left, real_inner_smul_left]; ring
  have hlip : TauCeti.HasLipschitzGrad 3 F gradF := by
    refine ⟨by norm_num, hF_fderiv, fun u v ↦ ?_⟩
    rw [show gradF u - gradF v = ⟪u - v, x₀⟫_ℝ • x₀ + (u - v) by
      simp only [gradF, inner_sub_left, sub_smul]; abel]
    have hcs : |⟪u - v, x₀⟫_ℝ| * ‖x₀‖ ≤ (‖u - v‖ * ‖x₀‖) * ‖x₀‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    calc ‖⟪u - v, x₀⟫_ℝ • x₀ + (u - v)‖
        ≤ ‖⟪u - v, x₀⟫_ℝ • x₀‖ + ‖u - v‖ := norm_add_le _ _
      _ = |⟪u - v, x₀⟫_ℝ| * ‖x₀‖ + ‖u - v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖x₀‖ ^ 2 + 1) * ‖u - v‖ := by linarith
      _ = 3 * ‖u - v‖ := by rw [hx₀_norm_sq]; norm_num
  have hF_grad : ∀ w, gradient F w = gradF w := gradient_eq_of_hasLipschitzGrad hlip
  have hconv : IsAlphaStronglyConvex F 1 := fun u v ↦ by
    rw [hF_grad u, hF_eq u, hF_eq v]
    simp only [gradF, inner_add_left, real_inner_smul_left, ← real_inner_self_eq_norm_sq]
    have hid : ⟪v, x₀⟫_ℝ ^ 2 / 2 + ⟪v, v⟫_ℝ / 2 - (⟪u, x₀⟫_ℝ ^ 2 / 2 + ⟪u, u⟫_ℝ / 2 +
        (⟪u, x₀⟫_ℝ * ⟪x₀, v - u⟫_ℝ + ⟪u, v - u⟫_ℝ) + (1 / 2) * ⟪v - u, v - u⟫_ℝ) =
        ⟪v - u, x₀⟫_ℝ ^ 2 / 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_left, inner_sub_right,
        real_inner_comm x₀ v, real_inner_comm x₀ u, real_inner_comm v u]; ring
    linarith [sq_nonneg ⟪v - u, x₀⟫_ℝ]
  have hsmooth : IsBetaSmooth F 3 := isBetaSmooth_of_hasLipschitzGrad hlip
  have hmin : IsMinOn F Set.univ w_star := fun w _ ↦ by
    change F w_star ≤ F w
    rw [hF_eq w, hF_eq w_star]
    simp only [w_star, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, add_zero]
    positivity
  have hG'_deriv : ∀ i, HasDerivAt (fun z ↦ ℓ i (σ z)) (G'_val i) (aggPrediction g w₀ (x i)) := by
    intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    have hagg : aggPrediction g w₀ (x 0) = 1 := by
      change aggPrediction (fun _ ↦ linearLocalPred) w₀ x₀ = 1
      rw [aggPrediction_linearLocalPred, show w₀ = (1 / 2 : ℝ) • x₀ from rfl,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hx₀_norm_sq]
      norm_num
    rw [hagg]
    simpa [ℓ, σ, G'_val] using (hasDerivAt_pow 2 (1 : ℝ)).div_const 2
  have hgap0 : 0 < F w₀ - F w_star := by
    rw [hF_eq w₀, hF_eq w_star]
    simp only [w_star, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero, sub_zero]
    have hpos : 0 < ‖w₀‖ ^ 2 / 2 := by
      rw [show w₀ = (1 / 2 : ℝ) • x₀ from rfl, norm_smul,
        Real.norm_of_nonneg (by norm_num), mul_pow, hx₀_norm_sq]
      norm_num
    linarith [sq_nonneg ⟪w₀, x₀⟫_ℝ]
  let Q_UL_n : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let Q_DL_n : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  have hQ_UL : ∀ n, IsPosDiag (Q_UL_n n) := fun _ ↦ (isPosDiag_complex_iff 1).mpr
    ⟨fun _ ↦ by simp, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hQ_DL : ∀ n, IsPosDiag (Q_DL_n n) := hQ_UL
  let m_beam : Fin 1 × Fin 2 → ℂ := fun _ ↦ 1
  let b_DL : Fin 2 → ℂ := fun _ ↦ 1
  let h_DL : Fin 2 → Fin 1 × Fin 2 → ℂ := fun _ _ ↦ 1
  have hm_stk : m_beam = stackVec (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℂ)) := by
    ext p; simp [m_beam]
  have hσ_UL_pos : 0 < uplinkNoiseVar 1 (Matrix.blockDiagonal Q_UL_n) m_beam 1 := by
    rw [uplinkNoiseVar_def, Matrix.add_mulVec, dotProduct_add, Complex.ofReal_one, one_smul,
      Matrix.one_mulVec, hm_stk, dotProduct_stackVec, dotProduct_blockDiagonal_mulVec]
    dsimp only [Q_UL_n]
    simp [dotProduct]
  have hh_stk : ∀ k, h_DL k = stackVec (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℂ)) := fun _ ↦ by
    ext p; simp [h_DL]
  have hσ_DL_pos : ∀ k : Fin 2,
      0 < downlinkNoiseVar (b_DL k) 1 (h_DL k) (Matrix.blockDiagonal Q_DL_n) := fun k ↦ by
    rw [downlinkNoiseVar_def, hh_stk k, dotProduct_blockDiagonal_mulVec]
    dsimp only [b_DL, Q_DL_n]
    simp [dotProduct]; norm_num
  let μ_zUL := TauCeti.Probability.properComplexGaussianMeasure
    (0 : Fin 1 × Fin 2 → ℂ) ((1 : ℂ) • 1)
  let μ_qUL := TauCeti.Probability.properComplexGaussianMeasure
    (0 : Fin 1 × Fin 2 → ℂ) (Matrix.blockDiagonal Q_UL_n)
  let μ_qDL := TauCeti.Probability.properComplexGaussianMeasure
    (0 : Fin 1 × Fin 2 → ℂ) (Matrix.blockDiagonal Q_DL_n)
  let μ_zDL := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) ((1 : ℂ) • 1)
  have hμ_zUL : IsProbabilityMeasure μ_zUL := inferInstanceAs (IsProbabilityMeasure
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 × Fin 2 → ℂ) ((1 : ℂ) • 1)))
  have hμ_qUL : IsProbabilityMeasure μ_qUL := inferInstanceAs (IsProbabilityMeasure
    (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin 1 × Fin 2 → ℂ) (Matrix.blockDiagonal Q_UL_n)))
  have hμ_qDL : IsProbabilityMeasure μ_qDL := inferInstanceAs (IsProbabilityMeasure
    (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin 1 × Fin 2 → ℂ) (Matrix.blockDiagonal Q_DL_n)))
  have hμ_zDL : IsProbabilityMeasure μ_zDL := inferInstanceAs (IsProbabilityMeasure
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) ((1 : ℂ) • 1)))
  let P_UL := μ_zUL.prod μ_qUL
  let P_DL := μ_qDL.prod (μ_zDL.prod μ_zDL)
  have hP_UL : IsProbabilityMeasure P_UL := inferInstance
  have hP_zDL2 : IsProbabilityMeasure (μ_zDL.prod μ_zDL) := inferInstance
  have hS_zDL2 : SFinite (μ_zDL.prod μ_zDL) := Measure.prod.instSFinite
  have hP_DL : IsProbabilityMeasure P_DL := inferInstance
  have hS_DL : SFinite P_DL := Measure.prod.instSFinite
  let Ω := ((Fin 1 × Fin 2 → ℂ) × (Fin 1 × Fin 2 → ℂ)) ×
    ((Fin 1 × Fin 2 → ℂ) × ((Fin 1 → ℂ) × (Fin 1 → ℂ)))
  let P : Measure Ω := P_UL.prod P_DL
  have hP : IsProbabilityMeasure P := inferInstance
  let z_UL : Ω → Fin 1 × Fin 2 → ℂ := fun ω ↦ ω.1.1
  let q_UL : Ω → Fin 1 × Fin 2 → ℂ := fun ω ↦ ω.1.2
  let q_DL : Ω → Fin 1 × Fin 2 → ℂ := fun ω ↦ ω.2.1
  let z_DL : Fin 2 → Ω → ℂ := fun k ω ↦ match k with | 0 => ω.2.2.1 0 | 1 => ω.2.2.2 0
  have hz_UL : HasLaw z_UL μ_zUL P := (measurePreserving_fst.comp measurePreserving_fst).hasLaw
  have hq_UL : HasLaw q_UL μ_qUL P := (measurePreserving_snd.comp measurePreserving_fst).hasLaw
  have hq_DL : HasLaw q_DL μ_qDL P := (measurePreserving_fst.comp measurePreserving_snd).hasLaw
  have hz_DL : ∀ k : Fin 2, HasLaw (fun ω (_ : Fin 1) ↦ z_DL k ω) μ_zDL P := fun k ↦ by
    fin_cases k
    · rw [show (fun ω (_ : Fin 1) ↦ z_DL 0 ω) = (Prod.fst ∘ Prod.snd) ∘ Prod.snd by
        ext ω i; simp [z_DL, Fin.eq_zero i]]
      exact ((measurePreserving_fst.comp measurePreserving_snd).comp
        measurePreserving_snd).hasLaw
    · rw [show (fun ω (_ : Fin 1) ↦ z_DL 1 ω) = (Prod.snd ∘ Prod.snd) ∘ Prod.snd by
        ext ω i; simp [z_DL, Fin.eq_zero i]]
      exact ((measurePreserving_snd.comp measurePreserving_snd).comp
        measurePreserving_snd).hasLaw
  have hzq_UL : IndepFun z_UL q_UL P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).2 ?_
    rw [hz_UL.map_eq, hq_UL.map_eq]
    exact measurePreserving_fst.map_eq
  have hq_pair_DL : IndepFun q_DL (fun ω : Ω ↦ ω.2.2) P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).2 ?_
    rw [hq_DL.map_eq, show (fun ω : Ω ↦ (q_DL ω, ω.2.2)) = Prod.snd from rfl,
      measurePreserving_snd.map_eq, show (fun ω : Ω ↦ ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
      (measurePreserving_snd.comp measurePreserving_snd).map_eq]
  have hqz_DL : ∀ k : Fin 2, IndepFun q_DL (z_DL k) P := fun k ↦ by
    fin_cases k
    · exact hq_pair_DL.comp measurable_id ((measurable_pi_apply 0).comp measurable_fst)
    · exact hq_pair_DL.comp measurable_id ((measurable_pi_apply 0).comp measurable_snd)
  have hn_UL_law : HasLaw (fun ω ↦ effectiveUplinkNoise m_beam 1 (z_UL ω) (q_UL ω))
      (gaussianReal 0 (uplinkNoiseVar 1 (Matrix.blockDiagonal Q_UL_n) m_beam 1).toNNReal) P :=
    hasLaw_effectiveUplinkNoise zero_le_one zero_le_one (IsPosDiag.blockDiagonal hQ_UL).posSemidef
      hz_UL hq_UL hzq_UL m_beam
  have hn_DL_law : ∀ k : Fin 2,
      HasLaw (fun ω ↦ effectiveDownlinkNoise (b_DL k) (h_DL k) (q_DL ω) (z_DL k ω))
        (gaussianReal 0
          (downlinkNoiseVar (b_DL k) 1 (h_DL k) (Matrix.blockDiagonal Q_DL_n)).toNNReal) P :=
    fun k ↦ hasLaw_effectiveDownlinkNoise (b_DL k) zero_le_one (h_DL k)
      (IsPosDiag.blockDiagonal hQ_DL).posSemidef hq_DL (hz_DL k) (hqz_DL k)
  have hn_indep : ∀ k : Fin 2,
      IndepFun (fun ω ↦ effectiveUplinkNoise m_beam 1 (z_UL ω) (q_UL ω))
        (fun ω ↦ effectiveDownlinkNoise (b_DL k) (h_DL k) (q_DL ω) (z_DL k ω)) P := fun k ↦ by
    have hm1 : Measurable (fun u : (Fin 1 × Fin 2 → ℂ) × (Fin 1 × Fin 2 → ℂ) ↦
        effectiveUplinkNoise m_beam 1 u.1 u.2) := by
      simp only [effectiveUplinkNoise_def]; fun_prop
    fin_cases k
    · exact indepFun_prod hm1 (show Measurable (fun v : (Fin 1 × Fin 2 → ℂ) ×
          ((Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦
          effectiveDownlinkNoise (b_DL 0) (h_DL 0) v.1 (v.2.1 0)) by
        simp only [effectiveDownlinkNoise_def]; fun_prop)
    · exact indepFun_prod hm1 (show Measurable (fun v : (Fin 1 × Fin 2 → ℂ) ×
          ((Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦
          effectiveDownlinkNoise (b_DL 1) (h_DL 1) v.1 (v.2.2 0)) by
        simp only [effectiveDownlinkNoise_def]; fun_prop)
  let σ_UL_sq := uplinkNoiseVar 1 (Matrix.blockDiagonal Q_UL_n) m_beam 1
  let σ_DL_sq : Fin 2 → ℝ :=
    fun k ↦ downlinkNoiseVar (b_DL k) 1 (h_DL k) (Matrix.blockDiagonal Q_DL_n)
  let n_UL : Fin 1 → Ω → ℝ := fun _ ω ↦ effectiveUplinkNoise m_beam 1 (z_UL ω) (q_UL ω)
  let n_DL : Fin 2 → Fin 1 → Ω → ℝ :=
    fun k _ ω ↦ effectiveDownlinkNoise (b_DL k) (h_DL k) (q_DL ω) (z_DL k ω)
  let grad_g : Fin 1 → (k : Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun i k ↦ gradient (fun u ↦ g k u (x i k)) (w₀ k)
  let e_vec : Ω → BlockParam 2 d :=
    fun ω ↦ commErrorVec G'_val grad_g (fun i ↦ n_UL i ω) (fun k i ↦ n_DL k i ω)
  have hn_UL_mom := gaussianReal_moments hσ_UL_pos.le hn_UL_law
  have hn_DL_mom := fun k ↦ gaussianReal_moments (hσ_DL_pos k).le (hn_DL_law k)
  have he_mom := integral_norm_sq_commErrorVec G'_val grad_g
    (fun _ ↦ hn_UL_mom.1) (fun k _ ↦ (hn_DL_mom k).1)
    (fun _ ↦ hn_UL_mom.2.2) (fun k _ ↦ (hn_DL_mom k).2.2)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun _ i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun k _ _ ↦ indep_zero_mean_mul_integral (hn_indep k)
      hn_UL_law.aemeasurable (hn_DL_law k).aemeasurable hn_UL_mom.2.1 (hn_DL_mom k).2.1)
  have he_eq : ∫ ω, ‖e_vec ω‖ ^ 2 ∂P = (1 / (1 : ℝ) ^ 2) * ∑ k : Fin 2,
      (phi1Feature G'_val x k * σ_UL_sq + phi2Feature x k * σ_DL_sq k) := by
    rw [he_mom.2, Nat.cast_one]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [phi1Feature_eq_phi1Grad_of_linear G'_val x (fun _ ↦ w₀) k,
      phi2Feature_eq_phi2Grad_of_linear x (fun _ ↦ w₀) k]
  have he_meas : AEStronglyMeasurable e_vec P :=
    aemeasurable_commErrorVec_of_gaussian G'_val grad_g
      (fun _ ↦ hn_UL_law.aemeasurable) (fun k _ ↦ (hn_DL_law k).aemeasurable)
  have hF0_int : Integrable (fun _ : Ω ↦ F w₀ - F w_star) P := integrable_const _
  have hFT_int := integrable_trajectory_sub_of_smooth hconv hlip zero_lt_one (by norm_num)
    (fun _ ↦ w₀) aestronglyMeasurable_const w_star (fun _ ↦ e_vec) (fun _ ↦ he_meas)
    hF0_int (fun _ ↦ he_mom.1) T
  have he_bound : ∀ t ∈ Finset.range T, ∫ ω, ‖e_vec ω‖ ^ 2 ∂P ≤
      (1 / ((1 : ℕ) : ℝ) ^ 2) * ∑ k : Fin 2,
        (phi1Feature G'_val x k * σ_UL_sq + phi2Feature x k * σ_DL_sq k) :=
    fun _ _ ↦ by simpa only [Nat.cast_one] using he_eq.le
  have hsharp := convergence_optimalityGap_sharp (L := 1) hconv hsmooth zero_lt_one (by norm_num)
    (fun _ ↦ w₀) w_star (fun _ ↦ e_vec) (fun _ ↦ phi1Feature G'_val x)
    (fun _ ↦ phi2Feature x) (fun _ ↦ σ_UL_sq) (fun _ ↦ σ_DL_sq) T
    hF0_int hFT_int (fun _ _ ↦ he_mom.1) he_bound
  have hpaper := convergence_optimalityGap_paper (L := 1) hconv hsmooth zero_lt_one (by norm_num)
    (fun _ ↦ w₀) w_star (fun _ ↦ e_vec) (fun _ ↦ phi1Feature G'_val x)
    (fun _ ↦ phi2Feature x) (fun _ ↦ σ_UL_sq) (fun _ ↦ σ_DL_sq) T
    (fun _ _ k ↦ phi1Feature_nonneg _ _ k) (fun _ _ k ↦ phi2Feature_nonneg _ k)
    (fun _ _ ↦ hσ_UL_pos.le) (fun _ _ k ↦ (hσ_DL_pos k).le)
    hF0_int hFT_int (fun _ _ ↦ he_mom.1) he_bound
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Nat.cast_one]
    at hsharp hpaper
  exact ⟨d, ℓ, σ, g, x, r, w₀, w_star, G'_val, Q_UL_n, Q_DL_n, m_beam, b_DL, h_DL,
    Ω, inferInstance, P, inferInstance, z_UL, q_UL, q_DL, z_DL,
    hQ_UL, hQ_DL, fun _ ↦ rfl, hσ_UL_pos, hσ_DL_pos, hz_UL, hq_UL, hq_DL, hz_DL,
    hconv, hsmooth, hmin, hG'_deriv, hgap0, he_eq, hsharp, hpaper⟩

end Witnesses

end Papers.arxiv_2305_06279
