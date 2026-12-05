module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08431.GradientCalculus

import PaperLib.Statistics.Whitening.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Nonlinear-Scale Gradient Bounds, Hessian Coercivity, and Quadratic Taylor Estimates

This module isolates the sharp nonlinear policy scale `nlScale B C K` and scaled
gradient-Lipschitz constant `L_G_scaled`, derives `nlScale`-factored bounds on `F21_K`, `F12_K`,
`gradG_K`, `SigmaGPsi`, and the second-order Taylor remainder of `costFun`, and proves the
Riccati-Hessian quadratic lower bound `hessianQuad_lower_bound` and simultaneous quadratic bounds
`costFun_quad_bounds_on_lambda` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_08431.nlScale`, `L_G_scaled`, `nlScale_le_linK_add`, `mul_L_G_scaled_eq`:
  nonlinear policy scale and scaled residual-gradient Lipschitz constant.
* `Papers.arxiv_2303_08431.spectralNorm_F21_K_le_scaled`, `spectralNorm_F12_K_le_scaled`,
  `norm_gradG_K_sub_le_scaled`, `norm_gradG_K_le_scaled`, `abs_G_K_sub_sub_inner_le_scaled`,
  `norm_SigmaGPsi_sub_le_scaled`, `costFun_sub_costFun_sub_inner_gradC_sub_quad_le_scaled`:
  `nlScale`-factored bounds on residual couplings, gradients, moments, and Taylor remainders.
* `Papers.arxiv_2303_08431.hessianQuad_lower_bound`,
  `Papers.arxiv_2303_08431.costFun_quad_bounds_on_lambda`: Riccati-Hessian quadratic lower bound
  and simultaneous upper/lower quadratic Taylor bounds on `Lambda (linK A B C Q R) r`.

## Source correspondence

* `arxiv.tex`, Sections 4 and 6 (`\label{lemma:lip of G}`, `arXiv:2303.08431v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

variable {n p d : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
  {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
  {R : Matrix (Fin p) (Fin p) ℝ}
  {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
  {K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
  {ℓ ℓ' c₁ ρ₁ c₂ σ δ D₀ : ℝ}

/-! ### 1. Nonlinear Policy Scale `nlScale` and `L_G_scaled` -/

/-- Nonlinear policy scale `max ‖K₂‖₂ ‖C - B K₂‖₂` governing the residual value function `G_K`. -/
def nlScale {n p d : ℕ} (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : ℝ :=
  max (Matrix.spectralNorm (k2 K)) (Matrix.spectralNorm (C - B * k2 K))

/-- Definitional expansion of `nlScale`. -/
theorem nlScale_def {n p d : ℕ} (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    nlScale B C K = max (Matrix.spectralNorm (k2 K)) (Matrix.spectralNorm (C - B * k2 K)) := by
  rfl

/-- Nonnegativity of `nlScale`. -/
theorem nlScale_nonneg {n p d : ℕ} (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    0 ≤ nlScale B C K :=
  le_max_of_le_left (Matrix.spectralNorm_nonneg _)

/-- Perturbation bound relating `nlScale B C K` to `nlScale B C (linK A B C Q R)`. -/
theorem nlScale_le_linK_add {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    nlScale B C K ≤
      nlScale B C (linK A B C Q R) + Gamma A B C Q R * ‖K - linK A B C Q R‖ := by
  let Klin := linK A B C Q R; let Γ := Gamma A B C Q R
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hk2_diff : Matrix.spectralNorm (k2 (K - Klin)) ≤ ‖K - Klin‖ :=
    (spectralNorm_k2_le _).trans (Matrix.spectralNorm_le_frobenius_norm _)
  have hk2_eq : k2 K = k2 Klin + k2 (K - Klin) := by rw [← k2_add, add_sub_cancel]
  have h1 : Matrix.spectralNorm (k2 K) ≤ nlScale B C Klin + Γ * ‖K - Klin‖ := by
    rw [hk2_eq]
    exact (Matrix.spectralNorm_add_le _ _).trans <| add_le_add (le_max_left _ _)
      (hk2_diff.trans (le_mul_of_one_le_left (norm_nonneg _) hΓ))
  have h2 : Matrix.spectralNorm (C - B * k2 K) ≤ nlScale B C Klin + Γ * ‖K - Klin‖ := by
    rw [show C - B * k2 K = (C - B * k2 Klin) - B * k2 (K - Klin) by
      rw [k2_sub, Matrix.mul_sub]; abel]
    have hBk := (Matrix.spectralNorm_mul_le B (k2 (K - Klin))).trans <|
      mul_le_mul (spectralNorm_B_le_gamma A B C Q R) hk2_diff
        (Matrix.spectralNorm_nonneg _) (zero_le_one.trans hΓ)
    exact (Matrix.spectralNorm_sub_le _ _).trans (add_le_add (le_max_right _ _) hBk)
  exact max_le h1 h2

/-- Nonlinear-scale-factored residual-gradient Lipschitz constant `L_G_scaled` satisfying
`c₂ * L_G_scaled = L_G`. -/
def L_G_scaled (c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' : ℝ) : ℝ :=
  40 * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
    96 * ((c₁ + c₂) * (2 * c₁) ^ 2 * D₀) * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ'

/-- Definitional expansion of `L_G_scaled`. -/
theorem L_G_scaled_def (c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' : ℝ) :
    L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' =
      40 * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
        96 * ((c₁ + c₂) * (2 * c₁) ^ 2 * D₀) * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 /
          (1 - ρ₁) ^ 3 * ℓ' := by
  rfl

/-- Nonnegativity of `L_G_scaled` under nonnegative parameters and `ρ₁ < 1`. -/
theorem L_G_scaled_nonneg {c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hρ₁ : ρ₁ < 1) (hΓ : 0 ≤ Γ) (hD₀ : 0 ≤ D₀) (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') :
    0 ≤ L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' := by
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁
  have h1G : 0 ≤ 1 + Γ := add_nonneg zero_le_one hΓ
  rw [L_G_scaled_def]; positivity

/-- Identity `c₂ * L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' = L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ'` whenever `ρ₁ ≠ 1`. -/
theorem mul_L_G_scaled_eq {c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' : ℝ} (hρ₁ : ρ₁ ≠ 1) :
    c₂ * L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' = L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' := by
  have h1m : 1 - ρ₁ ≠ 0 := sub_ne_zero.mpr hρ₁.symm
  rw [L_G_scaled_def, L_G_def, show 1 - (ρ₁ + 1) / 2 = (1 - ρ₁) / 2 by ring]
  field_simp [h1m]; ring

/-! ### 2. `nlScale`-Factored Coupling, Gradient, Moment, and Taylor Bounds -/

private lemma isSymm_of_posDef' {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    M.IsSymm := by
  simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq

private lemma lip_le_quarter' (hFeat : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) : ℓ ≤ 1 / 4 := by
  have h1 : 1 ≤ c₁ * c₂ := by nlinarith
  linarith [le_mul_of_one_le_left hFeat.pos_lip.le h1, hρ₁.1]

private lemma spectralNorm_closedLoop_A_le_sc (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) : Matrix.spectralNorm (A - B * k1 K) ≤ c₁ := by
  have h1 := spectralNorm_pow_le_of_mem_omega hc₁ hK 1; rw [pow_one, pow_one] at h1
  exact h1.trans (mul_le_of_le_one_right (zero_le_one.trans hc₁) hρ₁.2.le)

/-- `nlScale`-factored spectral norm upper bound on `F21_K` in `Omega ∩ Lambda(δ)`. -/
theorem spectralNorm_F21_K_le_scaled (hCost : CostAssump B Q R σ) (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1) :
    Matrix.spectralNorm (F21_K A B C Q R K) ≤
      (5 / 2 : ℝ) * nlScale B C K * c₁ ^ 3 * (1 + Gamma A B C Q R) ^ 2 / (1 - ρ₁) := by
  let Γ := Gamma A B C Q R; let η := nlScale B C K
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R; have hη : 0 ≤ η := nlScale_nonneg B C K
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  obtain ⟨_, hQ_pd, hR_pd, _, hR_sn, _⟩ := costAssump_iff.mp hCost
  have hk1 : Matrix.spectralNorm (k1 K) ≤ 1 + Γ := (spectralNorm_k1_le K).trans <|
    (Matrix.spectralNorm_le_frobenius_norm K).trans (norm_le_one_add_gamma_of_mem_lambda hK_lam hδ)
  have hk2_sn : Matrix.spectralNorm (k2 K) ≤ η := le_max_left _ _
  have hC_sn : Matrix.spectralNorm (C - B * k2 K) ≤ η := le_max_right _ _
  have hterm1 : Matrix.spectralNorm ((k2 K)ᵀ * R * k1 K) ≤ (1 / 2 : ℝ) * η * (1 + Γ) ^ 2 := by
    have h2 : 1 + Γ ≤ (1 / 2 : ℝ) * (1 + Γ) ^ 2 := by nlinarith
    have h0 := (Matrix.spectralNorm_mul_le ((k2 K)ᵀ * R) (k1 K)).trans
      (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le (k2 K)ᵀ R)
        (Matrix.spectralNorm_nonneg _))
    rw [Matrix.spectralNorm_transpose] at h0
    have h1 := h0.trans (mul_le_mul (mul_le_mul hk2_sn hR_sn (Matrix.spectralNorm_nonneg _) hη)
      hk1 (Matrix.spectralNorm_nonneg _) (by positivity))
    exact (h1.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left h2 hη).trans_eq (by ring))
  have hterm2 : Matrix.spectralNorm ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K) * (A - B * k1 K)) ≤
      2 * η * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) := by
    have h0 := (Matrix.spectralNorm_mul_le ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K))
      (A - B * k1 K)).trans (mul_le_mul_of_nonneg_right
        (Matrix.spectralNorm_mul_le (C - B * k2 K)ᵀ (P_K1 A B Q R (k1 K)))
        (Matrix.spectralNorm_nonneg _))
    rw [Matrix.spectralNorm_transpose] at h0
    exact (h0.trans (mul_le_mul (mul_le_mul hC_sn (spectralNorm_P_K1_le_C_P hCost hc₁ hρ₁ hK
      hK_lam hδ) (Matrix.spectralNorm_nonneg _) hη)
      (spectralNorm_closedLoop_A_le_sc hc₁ hρ₁ hK) (Matrix.spectralNorm_nonneg _)
      (by rw [C_P_def]; positivity))).trans_eq (by rw [C_P_def]; ring)
  have h1_le : (1 / 2 : ℝ) * η * (1 + Γ) ^ 2 ≤
      (1 / 2 : ℝ) * η * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) := by
    rw [le_div_iff₀ h1m]
    have h1m_le : 1 - ρ₁ ≤ c₁ ^ 3 := (by linarith [hρ₁.1] : 1 - ρ₁ ≤ 1).trans (one_le_pow₀ hc₁)
    nlinarith [mul_nonneg hη (sq_nonneg (1 + Γ))]
  rw [F21_K_eq_of_isSymm (isSymm_of_posDef' hQ_pd) (isSymm_of_posDef' hR_pd) hρ₁ hK]
  exact (Matrix.spectralNorm_add_le _ _).trans <|
    ((add_le_add hterm1 hterm2).trans (add_le_add h1_le le_rfl)).trans_eq (by ring)

/-- `nlScale`-factored spectral norm upper bound on `F12_K` in `Omega ∩ Lambda(δ)`. -/
theorem spectralNorm_F12_K_le_scaled (hCost : CostAssump B Q R σ) (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1) :
    Matrix.spectralNorm (F12_K A B C Q R K) ≤
      (5 / 2 : ℝ) * nlScale B C K * c₁ ^ 3 * (1 + Gamma A B C Q R) ^ 2 / (1 - ρ₁) := by
  simpa only [F21_K_def, Matrix.spectralNorm_transpose] using
    spectralNorm_F21_K_le_scaled hCost hc₁ hρ₁ hK hK_lam hδ

private lemma norm_k2_R_policyAct_sub_le_scaled (hCost : CostAssump B Q R σ)
    (hFeat : FeatureAssump φ ℓ ℓ') (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1)
    (hℓ_q : ℓ ≤ 1 / 4) (u v : EuclideanSpace ℝ (Fin n)) :
    ‖-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K u) -
        (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K v))‖ ≤
      nlScale B C K * ((5 / 8 : ℝ) * (1 + Gamma A B C Q R) ^ 2) * ‖u - v‖ := by
  let Γ := Gamma A B C Q R; let η := nlScale B C K
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R; have hη : 0 ≤ η := nlScale_nonneg B C K
  obtain ⟨_, _, _, _, hR_sn, _⟩ := costAssump_iff.mp hCost
  rw [show -((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K u) -
      (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K v)) =
      ((k2 K)ᵀ * R).toEuclideanLin
        ((k1 K).toEuclideanLin (u - v) + (k2 K).toEuclideanLin (φ u - φ v)) by
    rw [policyAct_eq_neg_k1_sub_k2, policyAct_eq_neg_k1_sub_k2, map_neg, map_neg, neg_neg,
      neg_neg, ← map_sub, add_sub_add_comm, ← map_sub, ← map_sub]]
  have hM : Matrix.spectralNorm ((k2 K)ᵀ * R) ≤ η := (Matrix.spectralNorm_mul_le _ _).trans <| by
    rw [Matrix.spectralNorm_transpose]
    exact (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) hR_sn).trans (le_max_left _ _)
  have hk1 : Matrix.spectralNorm (k1 K) ≤ 1 + Γ := (spectralNorm_k1_le K).trans <|
    (Matrix.spectralNorm_le_frobenius_norm K).trans (norm_le_one_add_gamma_of_mem_lambda hK_lam hδ)
  have hk2 : Matrix.spectralNorm (k2 K) ≤ 1 + Γ := (spectralNorm_k2_le K).trans <|
    (Matrix.spectralNorm_le_frobenius_norm K).trans (norm_le_one_add_gamma_of_mem_lambda hK_lam hδ)
  have harg : ‖(k1 K).toEuclideanLin (u - v) + (k2 K).toEuclideanLin (φ u - φ v)‖ ≤
      (1 + ℓ) * (1 + Γ) * ‖u - v‖ := by
    have h1 := (Matrix.norm_toEuclideanLin_le_spectralNorm (k1 K) (u - v)).trans
      (mul_le_mul_of_nonneg_right hk1 (norm_nonneg _))
    have h2 : ‖(k2 K).toEuclideanLin (φ u - φ v)‖ ≤ ℓ * (1 + Γ) * ‖u - v‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm (k2 K) (φ u - φ v)).trans
        ((mul_le_mul hk2 (hFeat.lip u v) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact (norm_add_le _ _).trans (by linarith)
  have h58 : η * ((1 + ℓ) * (1 + Γ)) ≤ η * ((5 / 8 : ℝ) * (1 + Γ) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hη
  exact ((Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
    (mul_le_mul hM harg (norm_nonneg _) hη)).trans
    ((mul_le_mul_of_nonneg_right h58 (norm_nonneg _)).trans_eq' (by ring))

private lemma norm_k2_R_policyAct_le_scaled (hCost : CostAssump B Q R σ)
    (hFeat : FeatureAssump φ ℓ ℓ') (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1)
    (hℓ_q : ℓ ≤ 1 / 4) (u : EuclideanSpace ℝ (Fin n)) :
    ‖-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K u)‖ ≤
      nlScale B C K * ((5 / 8 : ℝ) * (1 + Gamma A B C Q R) ^ 2) * ‖u‖ := by
  have h0 : -((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K 0) = 0 := by
    rw [policyAct_eq_neg_k1_sub_k2, map_zero, hFeat.map_zero, map_zero, add_zero, neg_zero,
      map_zero, neg_zero]
  simpa only [h0, sub_zero] using
    norm_k2_R_policyAct_sub_le_scaled hCost hFeat hK_lam hδ hℓ_q u 0

private lemma spectralNorm_C_sub_B_k2_mul_P_K1_le_scaled (hCost : CostAssump B Q R σ)
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1) :
    Matrix.spectralNorm ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)) ≤
      2 * nlScale B C K * c₁ ^ 2 * (1 + Gamma A B C Q R) ^ 2 / (1 - ρ₁) := by
  have h0 := Matrix.spectralNorm_mul_le (C - B * k2 K)ᵀ (P_K1 A B Q R (k1 K))
  rw [Matrix.spectralNorm_transpose] at h0
  exact (h0.trans (mul_le_mul (le_max_right _ _)
    (spectralNorm_P_K1_le_C_P hCost hc₁ hρ₁ hK hK_lam hδ) (Matrix.spectralNorm_nonneg _)
    (nlScale_nonneg B C K))).trans_eq (by rw [C_P_def, nlScale_def]; ring)

private lemma norm_gradGStage_traj_sub_le_scaled (hCost : CostAssump B Q R σ)
    (hFeat : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1) (hD₀ : 0 < D₀)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) {x x' : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) (hx' : ‖x'‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) (t : ℕ) :
    ‖gradGStage A B C Q R φ K (traj A B C φ K x t) -
        gradGStage A B C Q R φ K (traj A B C φ K x' t)‖ ≤
      nlScale B C K * (2 * (5 * ℓ * c₁ ^ 4 * (1 + Gamma A B C Q R) ^ 2 / (1 - ρ₁) +
        2 * (ℓ + (c₁ + c₂) * (2 * c₁) ^ 2 * D₀ * ℓ') * (1 + Gamma A B C Q R) ^ 2 * c₁ +
        4 * c₁ ^ 3 * (1 + Gamma A B C Q R) ^ 2 / (1 - ρ₁) *
          (ℓ + (c₁ + c₂) * (2 * c₁) ^ 2 * D₀ * ℓ'))) * ‖x - x'‖ := by
  let Γ := Gamma A B C Q R; let η := nlScale B C K
  let c := 2 * c₁; let ρ := (ρ₁ + 1) / 2; let D := (c₁ + c₂) * c ^ 2 * D₀
  let xt := traj A B C φ K x t; let xt' := traj A B C φ K x' t
  let xt1 := traj A B C φ K x (t + 1); let xt1' := traj A B C φ K x' (t + 1)
  have hη : 0 ≤ η := nlScale_nonneg B C K
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have hρ_pow : ∀ k : ℕ, ρ ^ k ≤ 1 := fun k ↦
    pow_le_one₀ (by dsimp [ρ]; linarith [hρ₁.1]) (by dsimp [ρ]; linarith [hρ₁.2])
  have hℓ_q : ℓ ≤ 1 / 4 := lip_le_quarter' hFeat hc₁ hc₂ hρ₁ hℓ
  have hxt_diff : ‖xt - xt'‖ ≤ c * ‖x - x'‖ :=
    (traj_sub_norm_le hFeat hc₁ hρ₁ hK hℓ x x' t).trans <|
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (hρ_pow t)) (norm_nonneg _)
  have hxt1_diff : ‖xt1 - xt1'‖ ≤ c * ‖x - x'‖ :=
    (traj_sub_norm_le hFeat hc₁ hρ₁ hK hℓ x x' (t + 1)).trans <| mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (hρ_pow (t + 1))) (norm_nonneg _)
  have hxt_bd : ‖xt‖ ≤ D := (traj_norm_le hFeat hc₁ hρ₁ hK hℓ x t).trans <| (mul_le_mul
    (mul_le_of_le_one_right (by positivity) (hρ_pow t)) hx (norm_nonneg _) (by positivity)).trans_eq
    (by dsimp [D, c]; ring)
  have hxt1'_bd : ‖xt1'‖ ≤ D := (traj_norm_le hFeat hc₁ hρ₁ hK hℓ x' (t + 1)).trans <| (mul_le_mul
    (mul_le_of_le_one_right (by positivity) (hρ_pow (t + 1))) hx' (norm_nonneg _)
    (by positivity)).trans_eq (by dsimp [D, c]; ring)
  let M12 := F12_K A B C Q R K
  let M2 := -((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt)
  let M2' := -((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt')
  let MC := (C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)
  have h1 : ‖M12.toEuclideanLin (φ xt) - M12.toEuclideanLin (φ xt')‖ ≤
      η * (5 * ℓ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁)) * ‖x - x'‖ := by
    rw [← map_sub]
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans <|
      (mul_le_mul (spectralNorm_F12_K_le_scaled hCost hc₁ hρ₁ hK hK_lam hδ)
        ((hFeat.lip xt xt').trans (mul_le_mul_of_nonneg_left hxt_diff hFeat.pos_lip.le))
        (norm_nonneg _) (by positivity)).trans_eq (by dsimp [c]; ring)
  have hM2 : ‖M2‖ ≤ η * ((5 / 8 : ℝ) * (1 + Γ) ^ 2) * D :=
    (norm_k2_R_policyAct_le_scaled hCost hFeat hK_lam hδ hℓ_q xt).trans
      (mul_le_mul_of_nonneg_left hxt_bd (by positivity))
  have hadj : ∀ z, ‖(fderiv ℝ φ z).adjoint‖ ≤ ℓ := fun z ↦ by
    rw [LinearIsometryEquiv.norm_map]; exact hFeat.opNorm_fderiv_le z
  have hadj_diff : ‖(fderiv ℝ φ xt).adjoint - (fderiv ℝ φ xt').adjoint‖ ≤ ℓ' * c * ‖x - x'‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact (hFeat.gradLip xt xt').trans
      ((mul_le_mul_of_nonneg_left hxt_diff hFeat.pos_gradLip.le).trans_eq (by ring))
  have h2 : ‖(fderiv ℝ φ xt).adjoint M2 - (fderiv ℝ φ xt').adjoint M2'‖ ≤
      η * (2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁) * ‖x - x'‖ := by
    rw [show (fderiv ℝ φ xt).adjoint M2 - (fderiv ℝ φ xt').adjoint M2' =
        (fderiv ℝ φ xt').adjoint (M2 - M2') +
          ((fderiv ℝ φ xt).adjoint - (fderiv ℝ φ xt').adjoint) M2 by
      simp only [map_sub, sub_apply]; abel]
    have h2a := (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul (hadj xt')
      ((norm_k2_R_policyAct_sub_le_scaled hCost hFeat hK_lam hδ hℓ_q xt xt').trans
        (mul_le_mul_of_nonneg_left hxt_diff (by positivity))) (norm_nonneg _) hFeat.pos_lip.le
    have h2b := (ContinuousLinearMap.le_opNorm _ _).trans <|
      mul_le_mul hadj_diff hM2 (norm_nonneg _) (by have := hFeat.pos_gradLip.le; positivity)
    calc _ ≤ ‖(fderiv ℝ φ xt').adjoint (M2 - M2')‖ +
            ‖((fderiv ℝ φ xt).adjoint - (fderiv ℝ φ xt').adjoint) M2‖ := norm_add_le _ _
      _ ≤ (5 / 8 : ℝ) * (η * ((ℓ + D * ℓ') * (1 + Γ) ^ 2 * c * ‖x - x'‖)) :=
          (add_le_add h2a h2b).trans_eq (by ring)
      _ ≤ 1 * (η * ((ℓ + D * ℓ') * (1 + Γ) ^ 2 * c * ‖x - x'‖)) := mul_le_mul_of_nonneg_right
          (by norm_num) (by have := hFeat.pos_lip.le; have := hFeat.pos_gradLip.le; positivity)
      _ = η * (2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁) * ‖x - x'‖ := by dsimp [c]; ring
  have hMC := spectralNorm_C_sub_B_k2_mul_P_K1_le_scaled hCost hc₁ hρ₁ hK hK_lam hδ
  have htraj1 : traj A B C φ K xt 1 = xt1 := by dsimp [xt, xt1]; rw [← traj_add, Nat.add_comm 1 t]
  have htraj1' : traj A B C φ K xt' 1 = xt1' := by
    dsimp [xt', xt1']; rw [← traj_add, Nat.add_comm 1 t]
  have h3 : ‖(fderiv ℝ φ xt).adjoint (MC.toEuclideanLin (traj A B C φ K xt 1)) -
        (fderiv ℝ φ xt').adjoint (MC.toEuclideanLin (traj A B C φ K xt' 1))‖ ≤
      η * (4 * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ')) * ‖x - x'‖ := by
    rw [htraj1, htraj1', show (fderiv ℝ φ xt).adjoint (MC.toEuclideanLin xt1) -
        (fderiv ℝ φ xt').adjoint (MC.toEuclideanLin xt1') =
        (fderiv ℝ φ xt).adjoint (MC.toEuclideanLin (xt1 - xt1')) +
          ((fderiv ℝ φ xt).adjoint - (fderiv ℝ φ xt').adjoint) (MC.toEuclideanLin xt1') by
      simp only [map_sub, sub_apply]; abel]
    have h3a := (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul (hadj xt)
      ((Matrix.norm_toEuclideanLin_le_spectralNorm MC _).trans
        (mul_le_mul hMC hxt1_diff (norm_nonneg _) (by positivity))) (norm_nonneg _) hFeat.pos_lip.le
    have h3b := (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul hadj_diff
      ((Matrix.norm_toEuclideanLin_le_spectralNorm MC _).trans (mul_le_mul hMC hxt1'_bd
        (norm_nonneg _) (by positivity))) (norm_nonneg _)
      (by have := hFeat.pos_gradLip.le; positivity)
    exact ((norm_add_le _ _).trans (add_le_add h3a h3b)).trans_eq (by dsimp [c]; ring)
  rw [gradGStage_def, gradGStage_def, ← smul_sub, two_smul ℕ, ← two_smul ℝ, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h123 : ‖(M12.toEuclideanLin (φ xt) + (fderiv ℝ φ xt).adjoint (M2 + MC.toEuclideanLin
      (traj A B C φ K xt 1))) - (M12.toEuclideanLin (φ xt') + (fderiv ℝ φ xt').adjoint (M2' +
      MC.toEuclideanLin (traj A B C φ K xt' 1)))‖ ≤
      η * (5 * ℓ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) + 2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ +
        4 * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ')) * ‖x - x'‖ := by
    rw [show (M12.toEuclideanLin (φ xt) + (fderiv ℝ φ xt).adjoint (M2 + MC.toEuclideanLin
        (traj A B C φ K xt 1))) - (M12.toEuclideanLin (φ xt') + (fderiv ℝ φ xt').adjoint (M2' +
        MC.toEuclideanLin (traj A B C φ K xt' 1))) =
        (M12.toEuclideanLin (φ xt) - M12.toEuclideanLin (φ xt')) +
        (((fderiv ℝ φ xt).adjoint M2 - (fderiv ℝ φ xt').adjoint M2') +
        ((fderiv ℝ φ xt).adjoint (MC.toEuclideanLin (traj A B C φ K xt 1)) -
          (fderiv ℝ φ xt').adjoint (MC.toEuclideanLin (traj A B C φ K xt' 1)))) by
      simp only [map_add]; abel]
    exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans <|
      (add_le_add h1 (add_le_add h2 h3)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h123 (by norm_num)).trans_eq (by dsimp [Γ, D, c, η]; ring)

private lemma norm_gradGStage_traj_le_scaled (hCost : CostAssump B Q R σ)
    (hFeat : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1) (hD₀ : 0 < D₀)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) {x' : EuclideanSpace ℝ (Fin n)}
    (hx' : ‖x'‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) (t : ℕ) :
    ‖gradGStage A B C Q R φ K (traj A B C φ K x' t)‖ ≤
      nlScale B C K * (2 * (21 / 4 : ℝ) * ℓ * ((c₁ + c₂) * (2 * c₁) ^ 2 * D₀) * c₁ ^ 3 *
        (1 + Gamma A B C Q R) ^ 2 / (1 - ρ₁) * ((ρ₁ + 1) / 2) ^ t) := by
  let Γ := Gamma A B C Q R; let η := nlScale B C K
  let c := 2 * c₁; let ρ := (ρ₁ + 1) / 2; let D := (c₁ + c₂) * c ^ 2 * D₀
  let xt' := traj A B C φ K x' t; let xt1' := traj A B C φ K x' (t + 1)
  have hη : 0 ≤ η := nlScale_nonneg B C K; have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have hℓ_q : ℓ ≤ 1 / 4 := lip_le_quarter' hFeat hc₁ hc₂ hρ₁ hℓ
  have hxt' : ‖xt'‖ ≤ D * ρ ^ t := (traj_norm_le hFeat hc₁ hρ₁ hK hℓ x' t).trans
    ((mul_le_mul_of_nonneg_left hx' (by positivity)).trans_eq (by dsimp [D, c, ρ]; ring))
  have hxt1' : ‖xt1'‖ ≤ D * ρ ^ t := by
    have hp : ρ ^ (t + 1) ≤ ρ ^ t := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ_pos.le t) hρ_lt1.le
    exact (traj_norm_le hFeat hc₁ hρ₁ hK hℓ x' (t + 1)).trans <| (mul_le_mul
      (mul_le_mul_of_nonneg_left hp (by positivity)) hx' (norm_nonneg _)
      (by positivity)).trans_eq (by dsimp [D, c]; ring)
  have h1 : ‖(F12_K A B C Q R K).toEuclideanLin (φ xt')‖ ≤
      (5 / 2 : ℝ) * η * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ * D * ρ ^ t) :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans <| mul_le_mul
      (spectralNorm_F12_K_le_scaled hCost hc₁ hρ₁ hK hK_lam hδ) ((hFeat.norm_le xt').trans
        ((mul_le_mul_of_nonneg_left hxt' hFeat.pos_lip.le).trans_eq (by ring)))
      (norm_nonneg _) (by positivity)
  have hadj : ‖(fderiv ℝ φ xt').adjoint‖ ≤ ℓ := by
    rw [LinearIsometryEquiv.norm_map]; exact hFeat.opNorm_fderiv_le xt'
  have h2 : ‖(fderiv ℝ φ xt').adjoint (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt'))‖ ≤
      (3 / 4 : ℝ) * ℓ * D * η * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t := by
    have hm := ((norm_k2_R_policyAct_le_scaled hCost hFeat hK_lam hδ hℓ_q xt').trans
      (mul_le_mul_of_nonneg_left hxt' (by positivity))).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num : (5 / 8 : ℝ) ≤ 3 / 4)
          (sq_nonneg _)) hη) (by positivity)
    have hc3 : 1 ≤ c₁ ^ 3 := one_le_pow₀ hc₁
    have h1m_le : 1 - ρ₁ ≤ 1 := by linarith [hρ₁.1]
    have hdiv : (1 : ℝ) ≤ c₁ ^ 3 / (1 - ρ₁) := (le_div_iff₀ h1m).mpr (by nlinarith)
    have hbd1 := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hadj hm (norm_nonneg _) hFeat.pos_lip.le)
    exact ((one_mul _).symm.le.trans' hbd1).trans <|
      (mul_le_mul_of_nonneg_right hdiv (by have := hFeat.pos_lip.le; positivity)).trans_eq (by ring)
  have h3 : ‖(fderiv ℝ φ xt').adjoint
      (((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin (traj A B C φ K xt' 1))‖ ≤
      2 * ℓ * D * η * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t := by
    have htraj1' : traj A B C φ K xt' 1 = xt1' := by
      dsimp [xt', xt1']; rw [← traj_add, Nat.add_comm 1 t]
    have hm := spectralNorm_C_sub_B_k2_mul_P_K1_le_scaled hCost hc₁ hρ₁ hK hK_lam hδ
    have hbd1 : ‖(fderiv ℝ φ xt').adjoint
        (((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin (traj A B C φ K xt' 1))‖ ≤
        (2 * η * c₁ ^ 2) * (ℓ * D * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t) := by
      rw [htraj1']
      exact (ContinuousLinearMap.le_opNorm _ _).trans <| (mul_le_mul hadj
        ((Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
          (mul_le_mul hm hxt1' (norm_nonneg _) (by positivity)))
        (norm_nonneg _) hFeat.pos_lip.le).trans_eq (by ring)
    have hmul : 2 * η * c₁ ^ 2 ≤ 2 * η * c₁ ^ 3 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg c₁]) (by positivity)
    exact (hbd1.trans (mul_le_mul_of_nonneg_right hmul
      (by have := hFeat.pos_lip.le; positivity))).trans_eq (by ring)
  rw [gradGStage_def, two_smul ℕ, ← two_smul ℝ, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), map_add]
  have hsum : ‖(F12_K A B C Q R K).toEuclideanLin (φ xt') +
      ((fderiv ℝ φ xt').adjoint (-((k2 K)ᵀ * R).toEuclideanLin (policyAct φ K xt')) +
        (fderiv ℝ φ xt').adjoint
          (((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin (traj A B C φ K xt' 1)))‖ ≤
      η * ((21 / 4 : ℝ) * ℓ * D * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ρ ^ t) :=
    ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans <|
      (add_le_add h1 (add_le_add h2 h3)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by dsimp [Γ, D, c, ρ, η]; ring)

private lemma tsum_geom_odd_le_scaled {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1) :
    (∑' t : ℕ, ρ ^ (2 * t + 1)) ≤ 1 / (2 * (1 - ρ)) := by
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
  have hsum : (∑' t : ℕ, ρ ^ (2 * t + 1)) = ρ / (1 - ρ ^ 2) := by
    have hcongr : (fun t : ℕ ↦ ρ ^ (2 * t + 1)) = fun t : ℕ ↦ ρ * (ρ ^ 2) ^ t := by
      ext t; rw [pow_succ', ← pow_mul, mul_comm 2 t]
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt]; ring
  rw [hsum, div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith

private lemma term1_coeff_le_scaled {c₁ c₂ ρ₁ Γ D ℓ ℓ' : ℝ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hΓ : 1 ≤ Γ) (hD : 0 ≤ D) (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') :
    (2 * c₁ / (1 - (ρ₁ + 1) / 2)) * (2 * (5 * ℓ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) +
      2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ +
      4 * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ'))) ≤
      40 * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
        48 * D * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' := by
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have h1m_le : 1 - ρ₁ ≤ 1 := by linarith [hρ₁.1]
  have hc2 : 1 ≤ c₁ ^ 2 := one_le_pow₀ hc₁; have hc3 : 1 ≤ c₁ ^ 3 := one_le_pow₀ hc₁
  have hm1 : 2 * (1 + Γ) ^ 2 * c₁ ≤ 2 * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) := (le_div_iff₀ h1m).mpr <|
    by have : c₁ * (1 - ρ₁) ≤ c₁ ^ 4 := (mul_le_of_le_one_right (by positivity) h1m_le).trans
        (by nlinarith); nlinarith [sq_nonneg (1 + Γ)]
  have hm2 : 4 * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) ≤ 4 * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith : c₁ ^ 3 ≤ c₁ ^ 4) (by norm_num)) (sq_nonneg _)) h1m.le
  have hm3 : 2 * D * (1 + Γ) ^ 2 * c₁ ≤ 2 * D * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) :=
    (le_div_iff₀ h1m).mpr <| by
      have : c₁ * (1 - ρ₁) ≤ c₁ ^ 3 := (mul_le_of_le_one_right (by positivity) h1m_le).trans
        (by nlinarith); nlinarith [mul_nonneg hD (sq_nonneg (1 + Γ))]
  have hinner : 2 * (5 * ℓ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) +
      2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ +
      4 * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ')) ≤
      22 * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) * ℓ +
        12 * D * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * ℓ' := by
    calc _ = (10 * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) + 2 * (2 * (1 + Γ) ^ 2 * c₁) +
              2 * (4 * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁))) * ℓ +
            (2 * (2 * D * (1 + Γ) ^ 2 * c₁) +
              8 * D * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁)) * ℓ' := by ring
      _ ≤ (10 * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) + 2 * (2 * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁)) +
              2 * (4 * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁))) * ℓ +
            (2 * (2 * D * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁)) +
              8 * D * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁)) * ℓ' := by gcongr
      _ = _ := by ring
  have houter : 2 * c₁ / (1 - (ρ₁ + 1) / 2) = 4 * c₁ / (1 - ρ₁) := by
    rw [show 1 - (ρ₁ + 1) / 2 = (1 - ρ₁) / 2 by ring]; field_simp [h1m.ne']; ring
  have h88 : 88 * c₁ ^ 5 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 2 * ℓ ≤
      40 * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ := by
    have h4Γ : 4 * (1 + Γ) ^ 2 ≤ (1 + Γ) ^ 4 := (mul_le_mul_of_nonneg_right
      (by nlinarith : (4 : ℝ) ≤ (1 + Γ) ^ 2) (sq_nonneg (1 + Γ))).trans_eq (by ring)
    have h88_40 : 88 * (1 + Γ) ^ 2 ≤ 40 * (1 + Γ) ^ 4 := by
      linarith [pow_nonneg (by positivity : 0 ≤ 1 + Γ) 4]
    exact (mul_le_mul_of_nonneg_right h88_40 (by positivity : 0 ≤ c₁ ^ 5 / (1 - ρ₁) ^ 2 * ℓ)
      ).trans_eq (by ring) |>.trans_eq' (by ring)
  have h48 : 48 * D * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 2 * ℓ' ≤
      48 * D * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' := by
    have hdiv : 1 / (1 - ρ₁) ^ 2 ≤ c₂ * c₁ ^ 2 / (1 - ρ₁) ^ 3 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos h1m) (pow_pos h1m 3)]
      have hc1_2 : 1 ≤ c₂ * c₁ ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 - ρ₁)]
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 48 * D * c₁ ^ 4 * (1 + Γ) ^ 2 * ℓ')
      ).trans_eq (by ring) |>.trans_eq' (by ring)
  rw [houter]
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans <|
    (add_le_add h88 h48).trans_eq' (by field_simp [h1m.ne']; ring)

/-- `nlScale`-factored local Lipschitz continuity of `gradG_K` on
`closedBall 0 ((c₁ + c₂) * (2 * c₁) * D₀)`. -/
theorem norm_gradG_K_sub_le_scaled (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1)
    (hD₀ : 0 < D₀) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    {x x' : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀)
    (hx' : ‖x'‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) :
    ‖gradG_K A B C Q R φ K x - gradG_K A B C Q R φ K x'‖ ≤
      nlScale B C K * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' * ‖x - x'‖ := by
  let Γ := Gamma A B C Q R; let η := nlScale B C K
  let c := 2 * c₁; let ρ := (ρ₁ + 1) / 2; let D := (c₁ + c₂) * c ^ 2 * D₀
  have hη : 0 ≤ η := nlScale_nonneg B C K
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2; have hρ_eq : (ρ₁ + 1) / 2 = ρ := rfl
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have h1mρ : 1 - ρ = (1 - ρ₁) / 2 := by dsimp [ρ]; ring
  have hℓ_q : ℓ ≤ 1 / 4 := lip_le_quarter' hFeat hc₁ hc₂ hρ₁ hℓ
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  obtain ⟨_, hQ_pd, hR_pd, _, _, _⟩ := costAssump_iff.mp hCost
  have hQ_symm := isSymm_of_posDef' hQ_pd; have hR_symm := isSymm_of_posDef' hR_pd
  have hsum_x := summable_adjoint_fderiv_traj_gradGStage hQ_symm hR_symm hFeat hc₁ hρ₁ hK hℓ x
  have hsum_x' := summable_adjoint_fderiv_traj_gradGStage hQ_symm hR_symm hFeat hc₁ hρ₁ hK hℓ x'
  rw [gradG_K_eq_tsum hQ_symm hR_symm hFeat hc₁ hρ₁ hK hℓ x,
    gradG_K_eq_tsum hQ_symm hR_symm hFeat hc₁ hρ₁ hK hℓ x', ← hsum_x.tsum_sub hsum_x']
  let J := fun z t ↦ (fderiv ℝ (fun y ↦ traj A B C φ K y t) z).adjoint
  let g := fun z t ↦ gradGStage A B C Q R φ K (traj A B C φ K z t)
  let A1 : ℝ := 2 * (5 * ℓ * c₁ ^ 4 * (1 + Γ) ^ 2 / (1 - ρ₁) +
    2 * (ℓ + D * ℓ') * (1 + Γ) ^ 2 * c₁ + 4 * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁) * (ℓ + D * ℓ'))
  let A2 : ℝ := 2 * (21 / 4 : ℝ) * ℓ * D * c₁ ^ 3 * (1 + Γ) ^ 2 / (1 - ρ₁)
  let B2 : ℝ := c₂ * ℓ' * c ^ 3 / (1 - ρ)
  have hA1_nn : 0 ≤ A1 := by
    have := hFeat.pos_lip.le; have := hFeat.pos_gradLip.le; positivity
  have hA2_nn : 0 ≤ A2 := by have := hFeat.pos_lip.le; positivity
  have hB2_nn : 0 ≤ B2 := by
    have := hFeat.pos_gradLip.le; have : 0 < 1 - ρ := sub_pos.mpr hρ_lt1; positivity
  have hbd1 : ∀ t : ℕ, ‖J x t (g x t - g x' t)‖ ≤ (c * (η * A1) * ‖x - x'‖) * ρ ^ t := fun t ↦ by
    have hJ : ‖J x t‖ ≤ c * ρ ^ t := by
      dsimp [J]; rw [LinearIsometryEquiv.norm_map]
      exact opNorm_fderiv_traj_init_le hFeat hc₁ hρ₁ hK hℓ x t
    have hg := norm_gradGStage_traj_sub_le_scaled hCost hFeat hc₁ hc₂ hρ₁ hK hK_lam hδ hD₀ hℓ
      hx hx' t
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul hJ hg (norm_nonneg _) (by positivity)).trans_eq (by dsimp [A1, D, c, η]; ring)
  have hbd2_zero : ‖(J x 0 - J x' 0) (g x' 0)‖ = 0 := by
    dsimp [J]; rw [fderiv_traj_init_zero, fderiv_traj_init_zero, sub_self, zero_apply, norm_zero]
  have hbd2_succ : ∀ t : ℕ,
      ‖(J x (t + 1) - J x' (t + 1)) (g x' (t + 1))‖ ≤
        (B2 * (η * A2) * ‖x - x'‖) * ρ ^ (2 * t + 1) := fun t ↦ by
    have hJ : ‖J x (t + 1) - J x' (t + 1)‖ ≤ (B2 * ‖x - x'‖) * ρ ^ t := by
      dsimp [J]; rw [← map_sub, LinearIsometryEquiv.norm_map]
      simpa only [Nat.add_sub_cancel, hρ_eq] using
        (fderiv_traj_init_sub_norm_le hFeat hc₁ hρ₁ hK hℓ x x' (t + 1)).trans_eq
          (by dsimp [B2, c]; ring)
    have hg := norm_gradGStage_traj_le_scaled hCost hFeat hc₁ hc₂ hρ₁ hK hK_lam hδ hD₀ hℓ hx'
      (t + 1)
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul hJ hg (norm_nonneg _) (by positivity)).trans_eq (by
        dsimp [B2, A2, D, c, ρ, η]; rw [show 2 * t + 1 = t + (t + 1) by omega, pow_add]; ring)
  have hsum_1 : Summable (fun t : ℕ ↦ J x t (g x t - g x' t)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ_pos.le hρ_lt1).mul_left _) hbd1
  have hsum_2 : Summable (fun t : ℕ ↦ (J x t - J x' t) (g x' t)) := by
    have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
    exact (summable_nat_add_iff 1).mp <| Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
        (B2 * (η * A2) * ‖x - x'‖ * ρ))
      fun t ↦ (hbd2_succ t).trans_eq (by rw [pow_add, pow_one, pow_mul]; ring)
  have hsplit : (∑' t : ℕ, (J x t (g x t) - J x' t (g x' t))) =
      (∑' t : ℕ, J x t (g x t - g x' t)) + (∑' t : ℕ, (J x t - J x' t) (g x' t)) := by
    rw [← hsum_1.tsum_add hsum_2]
    exact tsum_congr fun t ↦ by simp only [map_sub, sub_apply]; abel
  have hT1 : ‖∑' t : ℕ, J x t (g x t - g x' t)‖ ≤
      η * (40 * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
        48 * D * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ') * ‖x - x'‖ := by
    have hgeom : Summable (fun t : ℕ ↦ (c * (η * A1) * ‖x - x'‖) * ρ ^ t) :=
      (summable_geometric_of_lt_one hρ_pos.le hρ_lt1).mul_left _
    have hts : ‖∑' t : ℕ, J x t (g x t - g x' t)‖ ≤ η * (c / (1 - ρ) * A1) * ‖x - x'‖ :=
      (norm_tsum_le_tsum_norm hsum_1.norm).trans <|
        (hsum_1.norm.tsum_le_tsum hbd1 hgeom).trans_eq <| by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_pos.le hρ_lt1]; ring
    exact hts.trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (term1_coeff_le_scaled hc₁ hc₂ hρ₁ hΓ (by dsimp [D, c]; positivity)
        hFeat.pos_lip.le hFeat.pos_gradLip.le) hη) (norm_nonneg _)
  have hT2 : ‖∑' t : ℕ, (J x t - J x' t) (g x' t)‖ ≤
      η * (42 * D * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ') * ‖x - x'‖ := by
    have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
    have hgeom : Summable (fun t : ℕ ↦ (B2 * (η * A2) * ‖x - x'‖) * ρ ^ (2 * t + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
        (B2 * (η * A2) * ‖x - x'‖ * ρ)).congr
        fun t ↦ by rw [pow_add, pow_one, pow_mul]; ring
    have hts : ‖∑' t : ℕ, (J x t - J x' t) (g x' t)‖ ≤ η * (B2 * A2 / (2 * (1 - ρ))) * ‖x - x'‖ :=
      (norm_tsum_le_tsum_norm hsum_2.norm).trans <| by
        rw [tsum_eq_zero_add_succ hsum_2.norm, hbd2_zero, zero_add]
        exact ((hsum_2.norm.comp_injective Nat.succ_injective).tsum_le_tsum hbd2_succ
          hgeom).trans <| by
            rw [tsum_mul_left]
            exact (mul_le_mul_of_nonneg_left (tsum_geom_odd_le_scaled hρ_pos hρ_lt1)
              (by positivity)).trans_eq (by ring)
    have h_eq : B2 * A2 / (2 * (1 - ρ)) =
        (168 * ℓ) * (ℓ' * D * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3) := by
      dsimp [B2, A2, c]; rw [h1mρ]; field_simp [h1m.ne']; ring
    have hpos : 0 ≤ ℓ' * D * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 := by
      have := hFeat.pos_gradLip.le; positivity
    refine hts.trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hη) (norm_nonneg _)
    rw [h_eq]
    exact (mul_le_mul_of_nonneg_right (by linarith : 168 * ℓ ≤ 42) hpos).trans_eq (by ring)
  have hpos : 0 ≤ D * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' := by
    have := hFeat.pos_gradLip.le; positivity
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add hT1 hT2)).trans ?_
  rw [← add_mul, L_G_scaled_def]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hcoeff : (40 * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
      48 * D * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ') +
      42 * D * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' ≤
      40 * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
        96 * D * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ' :=
    calc _ = 40 * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
          90 * (D * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ') := by ring
      _ ≤ 40 * c₁ ^ 5 * (1 + Γ) ^ 4 / (1 - ρ₁) ^ 2 * ℓ +
          96 * (D * c₂ * c₁ ^ 6 * (1 + Γ) ^ 2 / (1 - ρ₁) ^ 3 * ℓ') :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (by norm_num : (90 : ℝ) ≤ 96) hpos)
      _ = _ := by ring
  exact ((mul_le_mul_of_nonneg_left hcoeff hη).trans_eq' (by ring)).trans_eq (by dsimp [D, c, η])

/-- `nlScale`-factored linear norm bound on `gradG_K` inside the local radius
`(c₁ + c₂) * (2 * c₁) * D₀`. -/
theorem norm_gradG_K_le_scaled (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1)
    (hD₀ : 0 < D₀) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) :
    ‖gradG_K A B C Q R φ K x‖ ≤
      nlScale B C K * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' * ‖x‖ := by
  obtain ⟨_, hQ_pd, hR_pd, _, _, _⟩ := costAssump_iff.mp hCost
  have h0 : gradG_K A B C Q R φ K 0 = 0 :=
    gradG_K_zero (isSymm_of_posDef' hQ_pd) (isSymm_of_posDef' hR_pd) hFeat hc₁ hρ₁ hK hℓ
  have h0_le : ‖(0 : EuclideanSpace ℝ (Fin n))‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀ := by
    rw [norm_zero]; positivity
  simpa only [h0, sub_zero] using
    norm_gradG_K_sub_le_scaled hCost hFeat hc₁ hc₂ hρ₁ hK hK_lam hδ hD₀ hℓ hx h0_le

/-- `nlScale`-factored second-order Taylor remainder bound for `G_K` on
`closedBall 0 ((c₁ + c₂) * (2 * c₁) * D₀)`. -/
theorem abs_G_K_sub_sub_inner_le_scaled {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' c₁ ρ₁ c₂ δ D₀ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1)
    (hD₀ : 0 < D₀) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) (hv : ‖v‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) :
    |G_K A B C Q R φ K u - G_K A B C Q R φ K v -
        ⟪gradG_K A B C Q R φ K u, u - v⟫_ℝ| ≤
      (nlScale B C K * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' / 2) *
        ‖u - v‖ ^ 2 := by
  obtain ⟨_, hQ_pd, hR_pd, _, _, _⟩ := costAssump_iff.mp hCost
  have hQ_symm := isSymm_of_posDef' hQ_pd; have hR_symm := isSymm_of_posDef' hR_pd
  let Rad := (c₁ + c₂) * (2 * c₁) * D₀
  let L := nlScale B C K * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ'
  have hL_nn : 0 ≤ L := mul_nonneg (nlScale_nonneg B C K) (L_G_scaled_nonneg
    (zero_le_one.trans hc₁) (zero_le_one.trans hc₂) hρ₁.2
    (zero_le_one.trans (one_le_gamma A B C Q R)) hD₀.le hFeat.pos_lip.le hFeat.pos_gradLip.le)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ v + t • (u - v)
  have hγ_rad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ Rad := fun t ht ↦ by
    rw [show γ t = (1 - t) • v + t • u by dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel]
    exact (norm_add_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
      exact (add_le_add (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hu ht.1)).trans_eq (by ring)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ G_K A B C Q R φ K (γ s)) ⟪gradG_K A B C Q R φ K (γ t), u - v⟫_ℝ t :=
    fun t _ ↦ by
      have hγ_d : HasDerivAt γ (u - v) t := by
        have hd := (hasDerivAt_const t v).add ((hasDerivAt_id t).smul_const (u - v))
        rw [zero_add, one_smul] at hd; exact hd
      have hcomp := ((differentiable_G_K hQ_symm hR_symm hFeat hc₁ hρ₁ hK hℓ
        (γ t)).hasFDerivAt).comp_hasDerivAt t hγ_d
      rwa [← inner_gradG_K_eq_fderiv] at hcomp
  have hcont_g : ContinuousOn (fun t ↦ ⟪gradG_K A B C Q R φ K (γ t), u - v⟫_ℝ) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine Metric.continuousOn_iff.mpr fun t ht ε hε ↦
      ⟨ε / (L * ‖u - v‖ ^ 2 + 1), by positivity, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq, ← inner_sub_left]
    have h1 := norm_gradG_K_sub_le_scaled hCost hFeat hc₁ hc₂ hρ₁ hK hK_lam hδ hD₀ hℓ
      (hγ_rad s hs) (hγ_rad t ht)
    have hγ_diff : γ s - γ t = (s - t) • (u - v) := by dsimp [γ]; rw [sub_smul]; abel
    have hbd : |⟪gradG_K A B C Q R φ K (γ s) - gradG_K A B C Q R φ K (γ t), u - v⟫_ℝ| ≤
        (L * ‖u - v‖ ^ 2 + 1) * |s - t| := (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans <| (mul_le_mul_of_nonneg_right
        (by linarith : L * ‖u - v‖ ^ 2 ≤ L * ‖u - v‖ ^ 2 + 1) (abs_nonneg _)).trans_eq'
        (by rw [hγ_diff, norm_smul, Real.norm_eq_abs]; ring)
    rw [Real.dist_eq] at hdist
    exact hbd.trans_lt <| (mul_lt_mul_of_pos_left hdist (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g.intervalIntegrable
  rw [show γ 0 = v by simp [γ], show γ 1 = u by simp [γ]] at hFTC
  have hdiff_int : G_K A B C Q R φ K u - G_K A B C Q R φ K v -
      ⟪gradG_K A B C Q R φ K u, u - v⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradG_K A B C Q R φ K (γ t) - gradG_K A B C Q R φ K u, u - v⟫_ℝ := by
    rw [← hFTC, ← show (∫ _ in (0 : ℝ)..1, ⟪gradG_K A B C Q R φ K u, u - v⟫_ℝ) =
      ⟪gradG_K A B C Q R φ K u, u - v⟫_ℝ by simp,
      ← intervalIntegral.integral_sub hcont_g.intervalIntegrable intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [inner_sub_left]
  have hcont_abs : ContinuousOn
      (fun t : ℝ ↦ |⟪gradG_K A B C Q R φ K (γ t) - gradG_K A B C Q R φ K u, u - v⟫_ℝ|)
      (Set.uIcc 0 1) := by
    refine ContinuousOn.abs ?_
    rw [show (fun t : ℝ ↦ ⟪gradG_K A B C Q R φ K (γ t) - gradG_K A B C Q R φ K u, u - v⟫_ℝ) =
      fun t ↦ ⟪gradG_K A B C Q R φ K (γ t), u - v⟫_ℝ - ⟪gradG_K A B C Q R φ K u, u - v⟫_ℝ from
      funext fun t ↦ inner_sub_left _ _ _]
    exact hcont_g.sub continuousOn_const
  have hcont_bd : ContinuousOn (fun t : ℝ ↦ L * ‖u - v‖ ^ 2 * (1 - t)) (Set.uIcc 0 1) :=
    continuousOn_const.mul (continuousOn_const.sub continuousOn_id)
  rw [hdiff_int]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one hcont_abs.intervalIntegrable
      hcont_bd.intervalIntegrable fun t ht ↦ ?_).trans_eq ?_
  · have h1 := norm_gradG_K_sub_le_scaled hCost hFeat hc₁ hc₂ hρ₁ hK hK_lam hδ hD₀ hℓ
      (hγ_rad t ht) hu
    have hγ_u : γ t - u = (-(1 - t)) • (u - v) := by
      dsimp [γ]; rw [neg_smul, sub_smul, one_smul]; abel
    exact (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right h1
      (norm_nonneg _)).trans_eq (by rw [hγ_u, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr ht.2)]; ring)
  · have hlin : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
      change (∫ t in (0 : ℝ)..1, ((fun _ ↦ (1 : ℝ)) t - id t)) = 1 / 2
      rw [intervalIntegral.integral_sub intervalIntegrable_const continuousOn_id.intervalIntegrable,
        intervalIntegral.integral_const,
        show (∫ x in (0 : ℝ)..1, id x) = ∫ x in (0 : ℝ)..1, x from rfl, integral_id]; norm_num
    rw [intervalIntegral.integral_const_mul, hlin]; dsimp [L]; ring

private lemma stronglyMeasurable_tsum_sc {α β : Type*} [MeasurableSpace α] [NormedAddCommGroup β]
    {f : ℕ → α → β} (hf : ∀ t, StronglyMeasurable (f t))
    (hsum : ∀ x, Summable (fun t ↦ f t x)) :
    StronglyMeasurable (fun x ↦ ∑' t : ℕ, f t x) :=
  stronglyMeasurable_of_tendsto (f := fun N x ↦ ∑ t ∈ Finset.range N, f t x) atTop (fun N ↦ by
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact stronglyMeasurable_const
    | succ N ih => simp only [Finset.sum_range_succ]; exact ih.add (hf N))
    (tendsto_pi_nhds.mpr fun x ↦ (hsum x).hasSum.tendsto_sum_nat)

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private lemma continuous_vecMulVec_sc {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      Matrix.vecMulVec q.1.ofLp q.2.ofLp) :=
  continuous_matrix fun i j ↦ ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp
    continuous_fst).mul ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j).comp continuous_snd)

private def traceMulCLM_sc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : Matrix κ ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (M * X).trace
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }

private lemma SigmaGPsi_eq_integral_sc (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K K_eval : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    SigmaGPsi μ₀ A B C Q R φ K K_eval = ∫ x₀, (∑' t : ℕ,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K_eval x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K_eval x₀ t)).ofLp) ∂μ₀ :=
  SigmaGPsi_def μ₀ A B C Q R φ K K_eval

private lemma inner_neg_mul_toEuclideanLin_eq_trace_sc
    (B : Matrix (Fin n) (Fin p) ℝ) (Δ : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (ψ : EuclideanSpace ℝ (Fin n ⊕ Fin d)) :
    ⟪g, -((B * Δ).toEuclideanLin ψ)⟫_ℝ =
      -((Δᵀ * Bᵀ) * Matrix.vecMulVec g.ofLp ψ.ofLp).trace := by
  rw [inner_neg_right, inner_toEuclideanLin_eq_trace_vecMulVec]; congr 1
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul]
  have hvecT : (Matrix.vecMulVec ψ.ofLp g.ofLp)ᵀ = Matrix.vecMulVec g.ofLp ψ.ofLp := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [hvecT, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]

private lemma gradG_K_norm_global_le_sc (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hFeat : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    ∃ M ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖gradG_K A B C Q R φ K x‖ ≤ M * ‖x‖ := by
  let C_g := 2 * (2 * Matrix.spectralNorm (F12_K A B C Q R K) * ℓ +
    Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2)
  have hCg_nn : 0 ≤ C_g := by
    have := hFeat.pos_lip.le; have := Matrix.spectralNorm_nonneg (F12_K A B C Q R K)
    have := Matrix.spectralNorm_nonneg (F22_K A B C Q R K); positivity
  let ρ := (ρ₁ + 1) / 2
  have hρ_eq : (ρ₁ + 1) / 2 = ρ := rfl
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith [hρ₁.1, hρ₁.2, hρ_eq]
  refine ⟨C_g * (2 * c₁) ^ 2 / (1 - ρ ^ 2),
    by have : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ_sq_lt; positivity, fun x ↦ ?_⟩
  rw [gradG_K_eq_tsum hQ hR hFeat hc₁ hρ₁ hK hℓ x]
  have hterm : ∀ t : ℕ, ‖(fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
      (gradGStage A B C Q R φ K (traj A B C φ K x t))‖ ≤
      (C_g * (2 * c₁) ^ 2 * ‖x‖) * (ρ ^ 2) ^ t := fun t ↦ by
    have hJ := opNorm_fderiv_traj_init_le hFeat hc₁ hρ₁ hK hℓ x t
    have hxt := traj_norm_le hFeat hc₁ hρ₁ hK hℓ x t
    have hgs := norm_gradGStage_le hQ hR hFeat hρ₁ hK (traj A B C φ K x t)
    rw [hρ_eq] at hJ hxt
    exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_mul hJ (hgs.trans (mul_le_mul_of_nonneg_left hxt hCg_nn))
        (norm_nonneg _) (by have := hρ₁.1; positivity)).trans_eq <| by
          dsimp [C_g]; rw [← pow_mul, mul_comm 2 t, pow_mul]; ring
  have hgeom := (summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
    (C_g * (2 * c₁) ^ 2 * ‖x‖)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
  exact (norm_tsum_le_tsum_norm hs).trans <| (hs.tsum_le_tsum hterm hgeom).trans_eq <| by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt]; ring

private lemma integrable_tsum_gradG_psi_sc {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} {σ_x : ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK' : K' ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    (∀ x₀, Summable (fun t : ℕ ↦
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp)) ∧
    Integrable (fun x₀ ↦ ∑' t : ℕ,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp) μ₀ := by
  obtain ⟨M, hM, hG⟩ := gradG_K_norm_global_le_sc hQ hR hFeat hc₁ hρ₁ hK hℓ
  have hbd_step : ∀ x₀, (Summable (fun t : ℕ ↦
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp)) ∧
      ‖∑' t : ℕ, Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp‖ ≤
      ((M * (2 * c₁) * Real.sqrt (1 + ℓ ^ 2)) * (2 * c₁) ^ 2 /
        (1 - ((ρ₁ + 1) / 2) ^ 2)) * ‖x₀‖ ^ 2 := fun x₀ ↦ by
    have := hFeat.pos_lip.le
    refine norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hK' hℓ (x₀ := x₀) (fun t ↦ ?_) (by positivity)
    rw [frobenius_norm_vecMulVec]
    have hxt1 : ‖traj A B C φ K' x₀ (t + 1)‖ ≤ (2 * c₁) * ‖traj A B C φ K' x₀ t‖ := by
      rw [show traj A B C φ K' x₀ (t + 1) =
          traj A B C φ K' (traj A B C φ K' x₀ t) 1 by rw [← traj_add, Nat.add_comm 1 t]]
      have hbd := traj_norm_le hFeat hc₁ hρ₁ hK' hℓ (traj A B C φ K' x₀ t) 1
      rw [pow_one] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (by linarith [hρ₁.2])) (norm_nonneg _))
    exact (mul_le_mul ((hG _).trans (mul_le_mul_of_nonneg_left hxt1 hM))
      (norm_psi_le hFeat _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨fun x₀ ↦ (hbd_step x₀).1, ?_⟩
  have hmeas_G : Measurable (gradG_K A B C Q R φ K) := by
    rw [show gradG_K A B C Q R φ K = fun x ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (G_K A B C Q R φ K) x) from funext (gradG_K_def A B C Q R φ K)]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
      (measurable_fderiv (𝕜 := ℝ) (f := G_K A B C Q R φ K))
  have hsm := stronglyMeasurable_tsum_sc (fun t ↦
    continuous_vecMulVec_sc.stronglyMeasurable.comp_measurable
      ((hmeas_G.comp (differentiable_traj_init A B C hFeat K' (t + 1)).continuous.measurable).prodMk
        ((continuous_psi hFeat.continuous).comp
          (differentiable_traj_init A B C hFeat K' t).continuous).measurable))
    (fun x₀ ↦ (hbd_step x₀).1)
  obtain ⟨_, _, _, hae, _⟩ := initDistrAssump_iff.mp hμ₀
  have h1m : 0 < 1 - ((ρ₁ + 1) / 2) ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
  have hM_tot : 0 ≤ (M * (2 * c₁) * Real.sqrt (1 + ℓ ^ 2)) * (2 * c₁) ^ 2 /
      (1 - ((ρ₁ + 1) / 2) ^ 2) := by positivity
  refine Integrable.of_bound hsm.aestronglyMeasurable (((M * (2 * c₁) * Real.sqrt (1 + ℓ ^ 2)) *
    (2 * c₁) ^ 2 / (1 - ((ρ₁ + 1) / 2) ^ 2)) * D₀ ^ 2) ?_
  filter_upwards [hae] with x₀ hx₀
  exact (hbd_step x₀).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x₀) hx₀ 2) hM_tot)

private lemma traj_rad_le_sc (hFeat : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ ≤ D₀)
    (hD₀ : 0 ≤ D₀) (hc₂ : 0 ≤ c₂) (t : ℕ) :
    ‖traj A B C φ K x₀ t‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀ := by
  have hρ_pos : 0 < (ρ₁ + 1) / 2 := by linarith [hρ₁.1]
  have h1 := ((traj_norm_le hFeat hc₁ hρ₁ hK hℓ x₀ t).trans
    (mul_le_mul_of_nonneg_left hx₀ (by positivity))).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_one₀ hρ_pos.le (by linarith [hρ₁.2]))
      (by positivity)) hD₀
  exact h1.trans <| ((one_mul _).symm.trans_le
    (mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ c₁ + c₂) (by positivity))).trans_eq
    (by ring)

/-- `nlScale`-factored residual-gradient feature cross-moment Lipschitz bound. -/
theorem norm_SigmaGPsi_sub_le_scaled {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ δ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (hδ : δ ≤ 1)
    (hLam_om : Lambda (linK A B C Q R) δ ⊆ Omega A B C c₁ ρ₁ c₂)
    (hK : K ∈ Lambda (linK A B C Q R) δ) (hK' : K' ∈ Lambda (linK A B C Q R) δ) :
    ‖SigmaGPsi μ₀ A B C Q R φ K K - SigmaGPsi μ₀ A B C Q R φ K K'‖ ≤
      ((nlScale B C K * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ') *
        C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ / 2) * ‖K' - K‖ := by
  obtain ⟨_, hQ_pd, hR_pd, _, _, _⟩ := costAssump_iff.mp hCost
  have hQ_symm := isSymm_of_posDef' hQ_pd; have hR_symm := isSymm_of_posDef' hR_pd
  have hK_om := hLam_om hK; have hK'_om := hLam_om hK'
  have hℓ1 : ℓ ≤ 1 := by linarith [lip_le_quarter' hFeat hc₁ hc₂ hρ₁ hℓ]
  have hsq : Real.sqrt (1 + ℓ ^ 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by nlinarith [hFeat.pos_lip.le])
  obtain ⟨hsum_K, hint_K⟩ :=
    integrable_tsum_gradG_psi_sc hQ_symm hR_symm hFeat hμ₀ hc₁ hρ₁ hK_om hK_om hℓ
  obtain ⟨hsum_K', hint_K'⟩ :=
    integrable_tsum_gradG_psi_sc hQ_symm hR_symm hFeat hμ₀ hc₁ hρ₁ hK_om hK'_om hℓ
  rw [SigmaGPsi_eq_integral_sc, SigmaGPsi_eq_integral_sc, ← integral_sub hint_K hint_K']
  let c := 2 * c₁; let ρ := (ρ₁ + 1) / 2; let Γ := Gamma A B C Q R
  let L := nlScale B C K * L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ'
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hμ₀).2.1
  have hae : ∀ᵐ x₀ ∂μ₀, ‖x₀‖ ≤ D₀ := (initDistrAssump_iff.mp hμ₀).2.2.2.1
  have : IsProbabilityMeasure μ₀ := (initDistrAssump_iff.mp hμ₀).1
  have hL_nn : 0 ≤ L := mul_nonneg (nlScale_nonneg B C K) (L_G_scaled_nonneg
    (zero_le_one.trans hc₁) (zero_le_one.trans hc₂) hρ₁.2 (zero_le_one.trans hΓ) hD₀.le
    hFeat.pos_lip.le hFeat.pos_gradLip.le)
  let Bnd := (L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖K' - K‖
  have hpt : ∀ x₀, ‖x₀‖ ≤ D₀ →
      ‖(∑' t : ℕ, Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K x₀ (t + 1))).ofLp
          (psi φ (traj A B C φ K x₀ t)).ofLp) -
        ∑' t : ℕ, Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
          (psi φ (traj A B C φ K' x₀ t)).ofLp‖ ≤ Bnd := fun x₀ hx₀ ↦ by
    rw [← (hsum_K x₀).tsum_sub (hsum_K' x₀)]
    let dterm : ℕ → Matrix (Fin n) (Fin n ⊕ Fin d) ℝ := fun t ↦
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K x₀ t)).ofLp -
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp
    have hterm_le : ∀ t : ℕ,
        ‖dterm t‖ ≤ (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) * ρ ^ (2 * t + 1) :=
      fun t ↦ by
        let x₁ := traj A B C φ K x₀ (t + 1); let x₁' := traj A B C φ K' x₀ (t + 1)
        let x₀t := traj A B C φ K x₀ t; let x₀t' := traj A B C φ K' x₀ t
        have hrad1 := traj_rad_le_sc hFeat hc₁ hρ₁ hK_om hℓ hx₀ hD₀.le
          (zero_le_one.trans hc₂) (t + 1)
        have hrad2 := traj_rad_le_sc hFeat hc₁ hρ₁ hK'_om hℓ hx₀ hD₀.le
          (zero_le_one.trans hc₂) (t + 1)
        have hG_diff : ‖gradG_K A B C Q R φ K x₁ - gradG_K A B C Q R φ K x₁'‖ ≤
            L * ((Real.sqrt 2 * c ^ 2 * Γ / (1 - ρ)) * ρ ^ (t + 1) * D₀ * ‖K' - K‖) := by
          refine (norm_gradG_K_sub_le_scaled hCost hFeat hc₁ hc₂ hρ₁ hK_om hK hδ hD₀ hℓ
            hrad1 hrad2).trans (mul_le_mul_of_nonneg_left ?_ hL_nn)
          rw [norm_sub_rev x₁ x₁']
          exact (norm_traj_policy_sub_le_lambda hFeat hc₁ hρ₁ hℓ hℓ1 hK hK' hLam_om x₀
            (t + 1)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx₀
              (by positivity)) (norm_nonneg _))
        have hG_bd : ‖gradG_K A B C Q R φ K x₁'‖ ≤ L * (c * ρ ^ (t + 1) * D₀) :=
          (norm_gradG_K_le_scaled hCost hFeat hc₁ hc₂ hρ₁ hK_om hK hδ hD₀ hℓ hrad2).trans
            (mul_le_mul_of_nonneg_left ((traj_norm_le hFeat hc₁ hρ₁ hK'_om hℓ x₀ (t + 1)).trans
              (mul_le_mul_of_nonneg_left hx₀ (by positivity))) hL_nn)
        have hg_bd : ‖psi φ x₀t‖ ≤ Real.sqrt 2 * (c * ρ ^ t * D₀) :=
          ((norm_psi_le hFeat _).trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_left ((traj_norm_le hFeat hc₁ hρ₁ hK_om hℓ x₀ t).trans
              (mul_le_mul_of_nonneg_left hx₀ (by positivity))) (Real.sqrt_nonneg _))
        have hg_diff : ‖psi φ x₀t - psi φ x₀t'‖ ≤ Real.sqrt 2 *
            ((Real.sqrt 2 * c ^ 2 * Γ / (1 - ρ)) * ρ ^ t * D₀ * ‖K' - K‖) := by
          refine ((lip_psi hFeat.lip _ _).trans (mul_le_mul_of_nonneg_right hsq
            (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
          rw [norm_sub_rev x₀t x₀t']
          exact (norm_traj_policy_sub_le_lambda hFeat hc₁ hρ₁ hℓ hℓ1 hK hK' hLam_om x₀ t).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx₀ (by positivity))
              (norm_nonneg _))
        have htri : ‖dterm t‖ ≤
            ‖gradG_K A B C Q R φ K x₁ - gradG_K A B C Q R φ K x₁'‖ * ‖psi φ x₀t‖ +
              ‖gradG_K A B C Q R φ K x₁'‖ * ‖psi φ x₀t - psi φ x₀t'‖ := by
          rw [show dterm t = Matrix.vecMulVec (gradG_K A B C Q R φ K x₁ - gradG_K A B C Q R φ K
              x₁').ofLp (psi φ x₀t).ofLp + Matrix.vecMulVec (gradG_K A B C Q R φ K x₁').ofLp
              (psi φ x₀t - psi φ x₀t').ofLp by
            ext i j; simp only [dterm, Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
              PiLp.sub_apply]; ring]
          refine (norm_add_le _ _).trans ?_
          rw [frobenius_norm_vecMulVec, frobenius_norm_vecMulVec]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        exact htri.trans <| (add_le_add (mul_le_mul hG_diff hg_bd (norm_nonneg _) (by positivity))
          (mul_le_mul hG_bd hg_diff (norm_nonneg _) (by positivity))).trans_eq <| by
            rw [show 2 * t + 1 = (t + 1) + t by omega, pow_add]
            calc _ = (Real.sqrt 2 * Real.sqrt 2) *
                  (2 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖ * (ρ ^ (t + 1) * ρ ^ t)) :=
                  by ring
              _ = _ := by rw [hsq2]; ring
    have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
    have hgeom : Summable (fun t : ℕ ↦
        (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) * ρ ^ (2 * t + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
        (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖ * ρ)).congr
        fun t ↦ by rw [pow_add, pow_one, ← pow_mul, mul_comm 2 t]; ring
    have hs_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
    have hc_nn : 0 ≤ 4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖ := by positivity
    calc ‖∑' t : ℕ, dterm t‖
        ≤ ∑' t : ℕ, ‖dterm t‖ := norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' t : ℕ, (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) * ρ ^ (2 * t + 1) :=
          hs_norm.tsum_le_tsum hterm_le hgeom
      _ = (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) * ∑' t : ℕ, ρ ^ (2 * t + 1) :=
          tsum_mul_left
      _ ≤ (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) * (1 / (2 * (1 - ρ))) :=
          mul_le_mul_of_nonneg_left (tsum_geom_odd_le_scaled hρ_pos hρ_lt1) hc_nn
      _ = Bnd := by
          dsimp [Bnd, L, ρ, c]; rw [C_1_def]
          have h1mρ' : 1 - (ρ₁ + 1) / 2 ≠ 0 := by linarith [hρ₁.2]
          field_simp [h1mρ']
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono_ae (hint_K.sub hint_K').norm (integrable_const Bnd)
      (hae.mono fun x₀ hx₀ ↦ hpt x₀ hx₀)).trans_eq (by simp [Bnd, L, Γ])

private lemma rterm_tsum_norm_le_scaled (hCost : CostAssump B Q R σ)
    (hFeat : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK_om : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hK'_om : K' ∈ Omega A B C c₁ ρ₁ c₂) (hK : K ∈ Lambda (linK A B C Q R) δ) (hδ1 : δ ≤ 1)
    (hD₀ : 0 < D₀) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ ≤ D₀) :
    ‖∑' t : ℕ, (G_K A B C Q R φ K ((Hmat A C - B * K').toEuclideanLin
          (psi φ (traj A B C φ K' x₀ t))) -
        G_K A B C Q R φ K ((Hmat A C - B * K).toEuclideanLin
          (psi φ (traj A B C φ K' x₀ t))) -
        ⟪gradG_K A B C Q R φ K ((Hmat A C - B * K').toEuclideanLin
          (psi φ (traj A B C φ K' x₀ t))),
          (Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t)) -
          (Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))⟫_ℝ)‖ ≤
      (Gamma A B C Q R *
        (nlScale B C K * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ') *
        C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ / 2) * ‖K' - K‖ ^ 2 := by
  let Γ := Gamma A B C Q R; let c := 2 * c₁; let ρ := (ρ₁ + 1) / 2
  let L := nlScale B C K * L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ'
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have hL_nn : 0 ≤ L := mul_nonneg (nlScale_nonneg B C K) (L_G_scaled_nonneg
    (zero_le_one.trans hc₁) (zero_le_one.trans hc₂) hρ₁.2 (zero_le_one.trans hΓ) hD₀.le
    hFeat.pos_lip.le hFeat.pos_gradLip.le)
  have hℓ1 : ℓ ≤ 1 := by linarith [lip_le_quarter' hFeat hc₁ hc₂ hρ₁ hℓ]
  have hsq : Real.sqrt (1 + ℓ ^ 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by nlinarith [hFeat.pos_lip.le])
  let rterm : ℕ → ℝ := fun t ↦
    G_K A B C Q R φ K ((Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t))) -
    G_K A B C Q R φ K ((Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))) -
    ⟪gradG_K A B C Q R φ K ((Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t))),
      (Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t)) -
      (Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))⟫_ℝ
  have hr_term_le : ∀ t : ℕ,
      ‖rterm t‖ ≤ (L * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2) * (ρ ^ 2) ^ t := fun t ↦ by
    let ut := (Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t))
    let vt := (Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))
    have hxt : ‖traj A B C φ K' x₀ t‖ ≤ c * D₀ :=
      (traj_norm_le hFeat hc₁ hρ₁ hK'_om hℓ x₀ t).trans <| (mul_le_mul_of_nonneg_left hx₀
        (by positivity)).trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_one₀ hρ_pos.le hρ_lt1.le) (by positivity)) hD₀.le).trans_eq (by ring)
    have hut_rad : ‖ut‖ ≤ (c₁ + c₂) * c * D₀ := by
      rw [show ut = traj A B C φ K' x₀ (t + 1) from (traj_succ_Hmat A B C φ K' x₀ t).symm]
      exact traj_rad_le_sc hFeat hc₁ hρ₁ hK'_om hℓ hx₀ hD₀.le (zero_le_one.trans hc₂) (t + 1)
    have hvt_rad : ‖vt‖ ≤ (c₁ + c₂) * c * D₀ := by
      rw [show vt = (A - B * k1 K).toEuclideanLin (traj A B C φ K' x₀ t) +
          (C - B * k2 K).toEuclideanLin (φ (traj A B C φ K' x₀ t)) from
        Hmat_sub_mul_toEuclideanLin_psi A B C φ K _]
      have hC : Matrix.spectralNorm (C - B * k2 K) ≤ c₂ := (mem_omega_iff.mp hK_om).2
      have h1 : ‖(A - B * k1 K).toEuclideanLin (traj A B C φ K' x₀ t)‖ ≤
          c₁ * ‖traj A B C φ K' x₀ t‖ := (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
        (mul_le_mul_of_nonneg_right (spectralNorm_closedLoop_A_le_sc hc₁ hρ₁ hK_om)
          (norm_nonneg _))
      have h2 : ‖(C - B * k2 K).toEuclideanLin (φ (traj A B C φ K' x₀ t))‖ ≤
          c₂ * ‖traj A B C φ K' x₀ t‖ := (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans <|
        mul_le_mul hC ((hFeat.norm_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ1))
          (norm_nonneg _) ((Matrix.spectralNorm_nonneg _).trans hC)
      exact (norm_add_le _ _).trans (by nlinarith)
    have hG_step := abs_G_K_sub_sub_inner_le_scaled hCost hFeat hc₁ hc₂ hρ₁ hK_om hK hδ1 hD₀ hℓ
      hut_rad hvt_rad
    have huv_eq : ut - vt = -((B * (K' - K)).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))) := by
      dsimp [ut, vt]; rw [← LinearMap.sub_apply, ← map_sub, show (Hmat A C - B * K') -
        (Hmat A C - B * K) = -(B * (K' - K)) by rw [Matrix.mul_sub]; abel, map_neg,
        LinearMap.neg_apply]
    have huv_bd : ‖ut - vt‖ ≤ Γ * ‖K' - K‖ * (Real.sqrt 2 * (c * ρ ^ t * D₀)) := by
      rw [huv_eq, norm_neg]
      have hB := (Matrix.spectralNorm_mul_le B (K' - K)).trans (mul_le_mul
        (spectralNorm_B_le_gamma A B C Q R) (Matrix.spectralNorm_le_frobenius_norm _)
        (Matrix.spectralNorm_nonneg _) (zero_le_one.trans hΓ))
      have hψ := ((norm_psi_le hFeat _).trans (mul_le_mul_of_nonneg_right hsq
        (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left ((traj_norm_le hFeat hc₁ hρ₁ hK'_om hℓ
          x₀ t).trans (mul_le_mul_of_nonneg_left hx₀ (by positivity))) (Real.sqrt_nonneg _))
      exact (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
        ((mul_le_mul hB hψ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have huv_sq : ‖ut - vt‖ ^ 2 ≤ 2 * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2 * (ρ ^ 2) ^ t :=
      (pow_le_pow_left₀ (norm_nonneg _) huv_bd 2).trans_eq <| by
        rw [show (Γ * ‖K' - K‖ * (Real.sqrt 2 * (c * ρ ^ t * D₀))) ^ 2 =
          (Real.sqrt 2 ^ 2) * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2 * (ρ ^ 2) ^ t by
          rw [← pow_mul, mul_comm 2 t, pow_mul]; ring, Real.sq_sqrt (by norm_num)]
    rw [Real.norm_eq_abs]
    exact hG_step.trans ((mul_le_mul_of_nonneg_left huv_sq (by positivity)).trans_eq (by ring))
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
  have hgeom : Summable (fun t : ℕ ↦ (L * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2) * (ρ ^ 2) ^ t) :=
    (summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left _
  have hs_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hr_term_le hgeom
  have hgeom_bd : 1 / (1 - ρ ^ 2) ≤ 1 / (1 - ρ) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos h1mρ) (by nlinarith)
  have hc2_c3 : c ^ 2 ≤ 2 * c ^ 3 := by have : (2 : ℝ) ≤ c := by dsimp [c]; linarith
                                        nlinarith [sq_nonneg c]
  calc ‖∑' t : ℕ, rterm t‖ ≤ ∑' t : ℕ, ‖rterm t‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ (L * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2) * (1 / (1 - ρ ^ 2)) :=
        (hs_norm.tsum_le_tsum hr_term_le hgeom).trans_eq <| by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt, one_div]
    _ ≤ (L * Γ ^ 2 * (2 * c ^ 3) * D₀ ^ 2 * ‖K' - K‖ ^ 2) * (1 / (1 - ρ) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc2_c3 (by positivity)) (sq_nonneg _)) (sq_nonneg _))
          hgeom_bd (by positivity) (by positivity)
    _ = (Γ * L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖K' - K‖ ^ 2 := by dsimp [L, c, ρ]; rw [C_1_def]; ring

/-- `nlScale`-factored second-order Taylor remainder bound around `gradC` and the Riccati-Hessian
quadratic term. -/
theorem costFun_sub_costFun_sub_inner_gradC_sub_quad_le_scaled {n p d : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ δ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hctrl : Matrix.IsControllable A B)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (hLam_om : Lambda (linK A B C Q R) δ ⊆ Omega A B C c₁ ρ₁ c₂)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂)
    (hδ : δ ≤ 1 / (c₁ * Gamma A B C Q R))
    (hK : K ∈ Lambda (linK A B C Q R) δ) (hK' : K' ∈ Lambda (linK A B C Q R) δ) :
    |costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
        policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) -
        ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
          SigmaPsiPsi μ₀ A B C φ K').trace| ≤
      (2 * C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ * C_E c₁ ρ₁ c₂ (Gamma A B C Q R) *
          ‖K - linK A B C Q R‖ +
        Gamma A B C Q R * (nlScale B C K * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ') *
          C_1 c₁ ρ₁ (Gamma A B C Q R) D₀) * ‖K' - K‖ ^ 2 := by
  obtain ⟨_, hQ_pd, hR_pd, _, _, _⟩ := costAssump_iff.mp hCost
  have hQ_symm := isSymm_of_posDef' hQ_pd; have hR_symm := isSymm_of_posDef' hR_pd
  have hK_om := hLam_om hK; have hK'_om := hLam_om hK'
  let Γ := Gamma A B C Q R; let L := nlScale B C K * L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ'
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hδ1 : δ ≤ 1 := hδ.trans (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hμ₀).2.1
  have hae : ∀ᵐ x₀ ∂μ₀, ‖x₀‖ ≤ D₀ := (initDistrAssump_iff.mp hμ₀).2.2.2.1
  have : IsProbabilityMeasure μ₀ := (initDistrAssump_iff.mp hμ₀).1
  have hcd := costFun_sub_costFun hQ_symm hR_symm hFeat hμ₀ hc₁ hρ₁ hK_om hK'_om hℓ
  have hgradC_ip : policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) =
      2 * ((K' - K)ᵀ * E_K A B C Q R K * SigmaPsiPsi μ₀ A B C φ K).trace -
        ((K' - K)ᵀ * Bᵀ * SigmaGPsi μ₀ A B C Q R φ K K).trace := by
    rw [policyInnerCLM_apply, gradC_def, ← Matrix.trace_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [two_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Matrix.mul_assoc]
    ring
  let Δ := K' - K
  let u := fun x₀ t ↦ (Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t))
  let v := fun x₀ t ↦ (Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))
  let gterm := fun x₀ t ↦ G_K A B C Q R φ K (u x₀ t) - G_K A B C Q R φ K (v x₀ t)
  let iterm := fun x₀ t ↦ ⟪gradG_K A B C Q R φ K (u x₀ t), u x₀ t - v x₀ t⟫_ℝ
  let rterm := fun x₀ t ↦ gterm x₀ t - iterm x₀ t
  have hu_eq : ∀ x₀ t, u x₀ t = traj A B C φ K' x₀ (t + 1) :=
    fun x₀ t ↦ (traj_succ_Hmat A B C φ K' x₀ t).symm
  have huv_eq : ∀ x₀ t, u x₀ t - v x₀ t =
      -((B * Δ).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))) := fun x₀ t ↦ by
    dsimp [u, v, Δ]; rw [← LinearMap.sub_apply, ← map_sub, show (Hmat A C - B * K') -
      (Hmat A C - B * K) = -(B * (K' - K)) by rw [Matrix.mul_sub]; abel,
      map_neg, LinearMap.neg_apply]
  let C_G := (Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2 +
    2 * Matrix.spectralNorm (F12_K A B C Q R K) * ℓ) * (2 * c₁) ^ 2 / (1 - ((ρ₁ + 1) / 2) ^ 2)
  have h1m_sq2 : 0 < 1 - ((ρ₁ + 1) / 2) ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
  have hCG_nn : 0 ≤ C_G := by
    have := hFeat.pos_lip.le; have := Matrix.spectralNorm_nonneg (F22_K A B C Q R K)
    have := Matrix.spectralNorm_nonneg (F12_K A B C Q R K); positivity
  have hG_bd : ∀ y : EuclideanSpace ℝ (Fin n), |G_K A B C Q R φ K y| ≤ C_G * ‖y‖ ^ 2 := fun y ↦ by
    rw [G_K_def, ← Real.norm_eq_abs]
    have := hFeat.pos_lip.le; have := Matrix.spectralNorm_nonneg (F22_K A B C Q R K)
    have := Matrix.spectralNorm_nonneg (F12_K A B C Q R K)
    exact (norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hK_om hℓ (fun t ↦ by
      simpa only [Real.norm_eq_abs] using abs_gStage_le A B C Q R hFeat K _) (by positivity)).2
  let C_H := C_G * (Matrix.spectralNorm (Hmat A C - B * K') ^ 2 +
    Matrix.spectralNorm (Hmat A C - B * K) ^ 2) * (1 + ℓ ^ 2)
  have hCH_nn : 0 ≤ C_H := by
    have := hFeat.pos_lip.le; have := Matrix.spectralNorm_nonneg (Hmat A C - B * K')
    have := Matrix.spectralNorm_nonneg (Hmat A C - B * K); positivity
  have hg_bd : ∀ x₀ t, |gterm x₀ t| ≤ C_H * ‖traj A B C φ K' x₀ t‖ ^ 2 := fun x₀ t ↦ by
    have hb : ∀ M : Matrix (Fin n) (Fin n ⊕ Fin d) ℝ,
        |G_K A B C Q R φ K (M.toEuclideanLin (psi φ (traj A B C φ K' x₀ t)))| ≤
          C_G * Matrix.spectralNorm M ^ 2 * (1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2 := fun M ↦ by
      have hψ_sq : ‖psi φ (traj A B C φ K' x₀ t)‖ ^ 2 ≤
          (1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2 := by
        rw [norm_psi_sq]
        have := pow_le_pow_left₀ (norm_nonneg _) (hFeat.norm_le (traj A B C φ K' x₀ t)) 2; nlinarith
      calc |G_K A B C Q R φ K (M.toEuclideanLin (psi φ (traj A B C φ K' x₀ t)))|
          ≤ C_G * (Matrix.spectralNorm M * ‖psi φ (traj A B C φ K' x₀ t)‖) ^ 2 :=
            (hG_bd _).trans <| mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm M _) 2)
              hCG_nn
        _ ≤ C_G * (Matrix.spectralNorm M ^ 2 *
              ((1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2)) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hψ_sq (sq_nonneg _)) hCG_nn
        _ = C_G * Matrix.spectralNorm M ^ 2 * (1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2 := by ring
    exact (abs_sub _ _).trans
      (by dsimp [C_H]; linarith [hb (Hmat A C - B * K'), hb (Hmat A C - B * K)])
  have hsum_g : ∀ x₀, Summable (gterm x₀) := fun x₀ ↦
    (norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hK'_om hℓ (fun t ↦ by
      simpa only [Real.norm_eq_abs] using hg_bd x₀ t) hCH_nn).1
  have hGK_sm : StronglyMeasurable (G_K A B C Q R φ K) :=
    (differentiable_G_K hQ_symm hR_symm hFeat hc₁ hρ₁ hK_om hℓ).continuous.stronglyMeasurable
  have hint_g : Integrable (fun x₀ ↦ ∑' t : ℕ, gterm x₀ t) μ₀ := by
    have hsm_g := stronglyMeasurable_tsum_sc (fun t ↦ by
      have hψc := (continuous_psi hFeat.continuous).comp
        (differentiable_traj_init A B C hFeat K' t).continuous
      exact (hGK_sm.comp_measurable (((LinearMap.toContinuousLinearMap
        (Hmat A C - B * K').toEuclideanLin).continuous.comp hψc).measurable)).sub
        (hGK_sm.comp_measurable (((LinearMap.toContinuousLinearMap
          (Hmat A C - B * K).toEuclideanLin).continuous.comp hψc).measurable))) hsum_g
    refine Integrable.of_bound hsm_g.aestronglyMeasurable
      ((C_H * (2 * c₁) ^ 2 / (1 - ((ρ₁ + 1) / 2) ^ 2)) * D₀ ^ 2) ?_
    filter_upwards [hae] with x₀ hx₀
    exact (norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hK'_om hℓ (fun t ↦ by
      simpa only [Real.norm_eq_abs] using hg_bd x₀ t) hCH_nn).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x₀) hx₀ 2) (by positivity))
  obtain ⟨hsum_S', hint_S'⟩ :=
    integrable_tsum_gradG_psi_sc hQ_symm hR_symm hFeat hμ₀ hc₁ hρ₁ hK_om hK'_om hℓ
  have hinner_eq : ∀ x₀ t, iterm x₀ t = -(traceMulCLM_sc (Δᵀ * Bᵀ)
      (Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp)) := fun x₀ t ↦ by
    dsimp [iterm, traceMulCLM_sc]; rw [huv_eq, hu_eq]
    exact inner_neg_mul_toEuclideanLin_eq_trace_sc B Δ _ _
  have hsum_i : ∀ x₀, Summable (iterm x₀) := fun x₀ ↦ by
    change Summable (fun t ↦ iterm x₀ t); simp_rw [hinner_eq]
    exact ((hsum_S' x₀).map (traceMulCLM_sc (Δᵀ * Bᵀ)) (traceMulCLM_sc (Δᵀ * Bᵀ)).continuous).neg
  have hitsum_i : ∀ x₀, ∑' t : ℕ, iterm x₀ t = -(traceMulCLM_sc (Δᵀ * Bᵀ) (∑' t : ℕ,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp)) := fun x₀ ↦ by
    simp_rw [hinner_eq, tsum_neg, (traceMulCLM_sc (Δᵀ * Bᵀ)).map_tsum (hsum_S' x₀)]
  have hint_i : Integrable (fun x₀ ↦ ∑' t : ℕ, iterm x₀ t) μ₀ := by
    simp_rw [hitsum_i]; exact ((traceMulCLM_sc (Δᵀ * Bᵀ)).integrable_comp hint_S').neg
  have hint_i_eq : ∫ x₀, (∑' t : ℕ, iterm x₀ t) ∂μ₀ =
      -((Δᵀ * Bᵀ) * SigmaGPsi μ₀ A B C Q R φ K K').trace := by
    simp_rw [hitsum_i]; rw [integral_neg, (traceMulCLM_sc (Δᵀ * Bᵀ)).integral_comp_comm hint_S',
      ← SigmaGPsi_eq_integral_sc]; rfl
  have hint_r : Integrable (fun x₀ ↦ ∑' t : ℕ, rterm x₀ t) μ₀ := by
    rw [show (fun x₀ ↦ ∑' t : ℕ, rterm x₀ t) = fun x₀ ↦ (∑' t : ℕ, gterm x₀ t) -
      (∑' t : ℕ, iterm x₀ t) from funext fun x₀ ↦ (hsum_g x₀).tsum_sub (hsum_i x₀)]
    exact hint_g.sub hint_i
  have hint_g_split : ∫ x₀, (∑' t : ℕ, gterm x₀ t) ∂μ₀ =
      ∫ x₀, (∑' t : ℕ, rterm x₀ t) ∂μ₀ + ∫ x₀, (∑' t : ℕ, iterm x₀ t) ∂μ₀ := by
    rw [← integral_add hint_r hint_i]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ by
      dsimp only [rterm]; rw [(hsum_g x₀).tsum_sub (hsum_i x₀), sub_add_cancel])
  have hmain_eq : costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
        policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) -
        ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
          SigmaPsiPsi μ₀ A B C φ K').trace =
      2 * (Δᵀ * E_K A B C Q R K * (SigmaPsiPsi μ₀ A B C φ K' - SigmaPsiPsi μ₀ A B C φ K)).trace +
        (∫ x₀, (∑' t : ℕ, rterm x₀ t) ∂μ₀ +
          (Δᵀ * Bᵀ * (SigmaGPsi μ₀ A B C Q R φ K K - SigmaGPsi μ₀ A B C Q R φ K K')).trace) := by
    change costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K = _ at hcd
    rw [hcd, hgradC_ip, show (∫ x₀, (∑' t : ℕ, (G_K A B C Q R φ K ((Hmat A C -
        B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t))) - G_K A B C Q R φ K ((Hmat A C -
        B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))))) ∂μ₀) =
        ∫ x₀, (∑' t : ℕ, gterm x₀ t) ∂μ₀ from rfl, hint_g_split, hint_i_eq,
      Matrix.mul_sub (Δᵀ * E_K A B C Q R K), Matrix.trace_sub,
      Matrix.mul_sub (Δᵀ * Bᵀ), Matrix.trace_sub]
    dsimp [Δ]; ring
  have hterm1_bd : |2 * (Δᵀ * E_K A B C Q R K *
        (SigmaPsiPsi μ₀ A B C φ K' - SigmaPsiPsi μ₀ A B C φ K)).trace| ≤
      (2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * ‖K - linK A B C Q R‖) * ‖Δ‖ ^ 2 := by
    have hE := norm_E_K_le hCost hctrl hc₁ hc₂ hρ₁ hK_om hK hlinK hδ
    have hS := norm_SigmaPsiPsi_sub_le hFeat hμ₀ hc₁ hc₂ hρ₁ hℓ hLam_om hK hK'
    have hCE_nn : 0 ≤ C_E c₁ ρ₁ c₂ Γ := by
      rw [C_E_def]; have : 0 ≤ c₂ := zero_le_one.trans hc₂; positivity
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (abs_trace_transpose_mul_mul_le _ _ _) (by norm_num)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hE (norm_nonneg _)) hS
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg hCE_nn (norm_nonneg _))))
        (by norm_num)).trans_eq (by ring))
  have hterm3_bd :
      |(Δᵀ * Bᵀ * (SigmaGPsi μ₀ A B C Q R φ K K - SigmaGPsi μ₀ A B C Q R φ K K')).trace| ≤
      (Γ * L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖Δ‖ ^ 2 := by
    have hB : Matrix.spectralNorm Bᵀ ≤ Γ := by
      rw [Matrix.spectralNorm_transpose]; exact spectralNorm_B_le_gamma A B C Q R
    have hS := norm_SigmaGPsi_sub_le_scaled hCost hFeat hμ₀ hc₁ hc₂ hρ₁ hℓ hδ1 hLam_om hK hK'
    have hL_nn : 0 ≤ L := mul_nonneg (nlScale_nonneg B C K) (L_G_scaled_nonneg
      (zero_le_one.trans hc₁) (zero_le_one.trans hc₂) hρ₁.2 (zero_le_one.trans hΓ) hD₀.le
      hFeat.pos_lip.le hFeat.pos_gradLip.le)
    have hC1_nn : 0 ≤ C_1 c₁ ρ₁ Γ D₀ := by
      have : 0 < 1 - (ρ₁ + 1) / 2 := by linarith [hρ₁.2]
      rw [C_1_def]; positivity
    exact (abs_trace_transpose_mul_mul_le _ _ _).trans <| (mul_le_mul
      (mul_le_mul_of_nonneg_left hB (norm_nonneg _)) hS (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hterm2_bd : |∫ x₀, (∑' t : ℕ, rterm x₀ t) ∂μ₀| ≤ (Γ * L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖Δ‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans <| (integral_mono_ae hint_r.norm
      (integrable_const ((Γ * L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖Δ‖ ^ 2)) (hae.mono fun x₀ hx₀ ↦
        rterm_tsum_norm_le_scaled hCost hFeat hc₁ hc₂ hρ₁ hK_om hK'_om hK hδ1 hD₀ hℓ hx₀)).trans_eq
      (by simp)
  rw [hmain_eq]
  exact (abs_add_le _ _).trans <| (add_le_add le_rfl (abs_add_le _ _)).trans <|
    (add_le_add hterm1_bd (add_le_add hterm2_bd hterm3_bd)).trans_eq (by dsimp [L, Γ]; ring)

end

/-! ### 3. Riccati Hessian Lower Bound and Simultaneous Quadratic Bounds -/

private lemma posSemidef_mul_trace_nonneg {κ : Type*} [Fintype κ] {X Y : Matrix κ κ ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  let S := Matrix.covSqrt X
  have hS : S.IsSymm := Matrix.isSymm_covSqrt X
  have hSS : S * S = X := hX.covSqrt_mul_self
  have hpsd : (Sᵀ * Y * S).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hY.conjTranspose_mul_mul_same S
  rw [← hSS, Matrix.mul_assoc, Matrix.trace_mul_comm]
  nth_rw 1 [← hS.eq]
  simpa only [Matrix.mul_assoc] using hpsd.trace_nonneg

/-- Riccati-Hessian quadratic lower bound
`σ_x * σ * ‖Δ‖_F^2 ≤ Tr((Δᵀ (R + Bᵀ P_{K₁} B) Δ) Σ_{K'}^{ψψ})`. -/
theorem hessianQuad_lower_bound {n p d : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK' : K' ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (Δ : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    σ_x * σ * ‖Δ‖ ^ 2 ≤
      ((Δᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * Δ) *
        SigmaPsiPsi μ₀ A B C φ K').trace := by
  obtain ⟨hσ, hQ_pd, hR_pd, _, _, hRQB⟩ := costAssump_iff.mp hCost
  let H := R + Bᵀ * P_K1 A B Q R (k1 K) * B
  let S := SigmaPsiPsi μ₀ A B C φ K'
  have hBPB_sub : (Bᵀ * (P_K1 A B Q R (k1 K) - Q) * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_P_K1_sub_Q hQ_pd.posSemidef hR_pd.posSemidef hρ₁ hK).conjTranspose_mul_mul_same B
  have hH_sub : (H - σ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
    rw [show H - σ • (1 : Matrix (Fin p) (Fin p) ℝ) = ((R + Bᵀ * Q * B) -
      σ • (1 : Matrix (Fin p) (Fin p) ℝ)) + Bᵀ * (P_K1 A B Q R (k1 K) - Q) * B by
      dsimp [H]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel]
    exact hRQB.add hBPB_sub
  have hΔHΔ : (Δᵀ * (H - σ • (1 : Matrix (Fin p) (Fin p) ℝ)) * Δ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH_sub.conjTranspose_mul_mul_same Δ
  have hΔΔ : (Δᵀ * Δ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Δ
  have h1 := posSemidef_mul_trace_nonneg hΔHΔ
    (posDef_SigmaPsiPsi hFeat hμ₀ hc₁ hρ₁ hK' hℓ).posSemidef
  have h2 := posSemidef_mul_trace_nonneg hΔΔ
    (posSemidef_SigmaPsiPsi_sub_smul_one hFeat hμ₀ hc₁ hρ₁ hK' hℓ)
  have h1' : σ * ((Δᵀ * Δ) * S).trace ≤ ((Δᵀ * H * Δ) * S).trace := by
    rw [show (Δᵀ * (H - σ • (1 : Matrix (Fin p) (Fin p) ℝ)) * Δ) * S = (Δᵀ * H * Δ) * S -
      σ • ((Δᵀ * Δ) * S) by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one], Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at h1
    linarith
  have h2' : σ_x * (Δᵀ * Δ).trace ≤ ((Δᵀ * Δ) * S).trace := by
    rw [show (Δᵀ * Δ) * (S - σ_x • (1 : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ)) =
      (Δᵀ * Δ) * S - σ_x • (Δᵀ * Δ) by simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one],
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at h2
    linarith
  have htr : (Δᵀ * Δ).trace = ‖Δ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  calc σ_x * σ * ‖Δ‖ ^ 2 = σ * (σ_x * (Δᵀ * Δ).trace) := by rw [htr]; ring
    _ ≤ σ * ((Δᵀ * Δ) * S).trace := mul_le_mul_of_nonneg_left h2' hσ.le
    _ ≤ ((Δᵀ * H * Δ) * S).trace := h1'

/-- Simultaneous lower and upper quadratic Taylor bounds for `costFun` on `Lambda (linK ...) r`
with `nlScale`-factored remainder. -/
theorem costFun_quad_bounds_on_lambda {n p d : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ r : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hctrl : Matrix.IsControllable A B)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (hLam_om : Lambda (linK A B C Q R) r ⊆ Omega A B C c₁ ρ₁ c₂)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂)
    (hr : r ≤ 1 / (c₁ * Gamma A B C Q R))
    (hK : K ∈ Lambda (linK A B C Q R) r) (hK' : K' ∈ Lambda (linK A B C Q R) r) :
    (σ_x * σ - (2 * C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ * C_E c₁ ρ₁ c₂ (Gamma A B C Q R) * r +
        Gamma A B C Q R * (nlScale B C (linK A B C Q R) + Gamma A B C Q R * r) *
          L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
          C_1 c₁ ρ₁ (Gamma A B C Q R) D₀)) * ‖K' - K‖ ^ 2 ≤
      costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
        policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) ∧
    costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
      policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) ≤
      ((1 + Gamma A B C Q R ^ 2 * C_P c₁ ρ₁ (Gamma A B C Q R)) *
          (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2)) +
        (2 * C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ * C_E c₁ ρ₁ c₂ (Gamma A B C Q R) * r +
          Gamma A B C Q R * (nlScale B C (linK A B C Q R) + Gamma A B C Q R * r) *
            L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
            C_1 c₁ ρ₁ (Gamma A B C Q R) D₀)) * ‖K' - K‖ ^ 2 := by
  let Γ := Gamma A B C Q R; let η₀ := nlScale B C (linK A B C Q R)
  let err := 2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * r +
    Γ * (η₀ + Γ * r) * L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * C_1 c₁ ρ₁ Γ D₀
  let diff := costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
    policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K)
  let quad := ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
    SigmaPsiPsi μ₀ A B C φ K').trace
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R; have hΓ0 : 0 ≤ Γ := zero_le_one.trans hΓ
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hμ₀).2.1
  have h1mρ : 0 < 1 - (ρ₁ + 1) / 2 := by linarith [hρ₁.2]
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have hr1 : r ≤ 1 := hr.trans (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have hℓ1 : ℓ ≤ 1 := by linarith [lip_le_quarter' hFeat hc₁ hc₂ hρ₁ hℓ]
  have hK_dist : ‖K - linK A B C Q R‖ ≤ r := mem_lambda_iff.mp hK
  have hη_le : nlScale B C K ≤ η₀ + Γ * r := (nlScale_le_linK_add A B C Q R K).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hK_dist hΓ0))
  have hrem := costFun_sub_costFun_sub_inner_gradC_sub_quad_le_scaled hCost hFeat hμ₀ hctrl hc₁ hc₂
    hρ₁ hℓ hLam_om hlinK hr hK hK'
  have hC1_nn : 0 ≤ C_1 c₁ ρ₁ Γ D₀ := by rw [C_1_def]; positivity
  have hCE_nn : 0 ≤ C_E c₁ ρ₁ c₂ Γ := by
    rw [C_E_def]; have : 0 ≤ c₂ := zero_le_one.trans hc₂; positivity
  have hLG_nn := L_G_scaled_nonneg (zero_le_one.trans hc₁) (zero_le_one.trans hc₂) hρ₁.2 hΓ0
    hD₀.le hFeat.pos_lip.le hFeat.pos_gradLip.le
  have herr_bd : |diff - quad| ≤ err * ‖K' - K‖ ^ 2 := by
    refine hrem.trans (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hK_dist
      (by positivity)) ?_) (sq_nonneg _))
    rw [← mul_assoc Γ (nlScale B C K)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hη_le hΓ0) hLG_nn) hC1_nn
  obtain ⟨hlow_diff, hup_diff⟩ := abs_sub_le_iff.mp herr_bd
  have hlow_quad : σ_x * σ * ‖K' - K‖ ^ 2 ≤ quad :=
    hessianQuad_lower_bound hCost hFeat hμ₀ hc₁ hρ₁ (hLam_om hK) (hLam_om hK') hℓ (K' - K)
  have hlow : (σ_x * σ - err) * ‖K' - K‖ ^ 2 ≤ diff := by linarith
  obtain ⟨_, _, _, _, hR_sn, _⟩ := costAssump_iff.mp hCost
  have hH_sn : Matrix.spectralNorm (R + Bᵀ * P_K1 A B Q R (k1 K) * B) ≤
      1 + Γ ^ 2 * C_P c₁ ρ₁ Γ := by
    have hBPB : Matrix.spectralNorm (Bᵀ * P_K1 A B Q R (k1 K) * B) ≤ Γ ^ 2 * C_P c₁ ρ₁ Γ :=
      ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))).trans <| by
          rw [Matrix.spectralNorm_transpose]
          exact (mul_le_mul (mul_le_mul (spectralNorm_B_le_gamma A B C Q R)
            (spectralNorm_P_K1_le_C_P hCost hc₁ hρ₁ (hLam_om hK) hK hr1)
            (Matrix.spectralNorm_nonneg _) hΓ0) (spectralNorm_B_le_gamma A B C Q R)
            (Matrix.spectralNorm_nonneg _) (by rw [C_P_def]; positivity)).trans_eq (by ring)
    exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add hR_sn hBPB)
  have hSig := spectralNorm_SigmaPsiPsi_le hFeat hμ₀ hc₁ hρ₁ (hLam_om hK') hℓ hℓ1
  have hquad_bd : quad ≤ ((1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) *
      (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2))) * ‖K' - K‖ ^ 2 := by
    refine (le_abs_self quad).trans ?_
    dsimp [quad]; rw [Matrix.mul_assoc ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B))]
    exact (abs_trace_transpose_mul_mul_le (K' - K) (R + Bᵀ * P_K1 A B Q R (k1 K) * B)
      ((K' - K) * SigmaPsiPsi μ₀ A B C φ K')).trans <| (mul_le_mul
      (mul_le_mul_of_nonneg_left hH_sn (norm_nonneg _))
      ((Matrix.frobenius_norm_mul_le_mul_spectralNorm (K' - K) (SigmaPsiPsi μ₀ A B C φ K')).trans
        (mul_le_mul_of_nonneg_left hSig (norm_nonneg _)))
      (norm_nonneg _) (by rw [C_P_def]; positivity)).trans_eq (by ring)
  exact ⟨hlow, by linarith⟩

end Papers.arxiv_2303_08431

end
end
