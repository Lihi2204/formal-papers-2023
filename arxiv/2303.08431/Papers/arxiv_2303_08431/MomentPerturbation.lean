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

public import Papers.arxiv_2303_08431.GradientG
public import Papers.arxiv_2303_08431.PolicySensitivity

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Matrix Trace-Spectral Inequalities and Moment-Matrix Perturbation Bounds

This module proves finite-matrix trace-spectral-Frobenius inequalities, closed-loop block
spectral norm bounds, and the perturbation bounds for `E_K`, `SigmaPsiPsi`, `SigmaGPsi`, and
`SigmaGx` (Lemma 6.10 of `arXiv:2303.08431v5`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_08431.abs_trace_transpose_mul_le`,
  `Papers.arxiv_2303_08431.abs_trace_transpose_mul_mul_le`,
  `Papers.arxiv_2303_08431.spectralNorm_Hmat_sub_mul_le`: general trace-spectral-Frobenius
  bounds and closed-loop block spectral norm estimate.
* `Papers.arxiv_2303_08431.E_K_linK_eq_zero`, `Papers.arxiv_2303_08431.norm_E_K_le`,
  `Papers.arxiv_2303_08431.norm_SigmaPsiPsi_sub_le`,
  `Papers.arxiv_2303_08431.norm_SigmaGPsi_sub_le`,
  `Papers.arxiv_2303_08431.norm_SigmaGPsi_sub_symm_le`,
  `Papers.arxiv_2303_08431.norm_SigmaGx_sub_le`: Lemma 6.10 perturbation bounds.

## Source correspondence

* `arxiv.tex`, Lemma 6.10 (`\label{lemma: bound Sigma}`, lines 1144--1199), `arXiv:2303.08431v5`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

/-! ### 1. Matrix Trace-Spectral-Frobenius Inequalities -/

/-- Frobenius Cauchy--Schwarz trace bound `|(Xᵀ * Y).trace| ≤ ‖X‖ * ‖Y‖`. -/
theorem abs_trace_transpose_mul_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X Y : Matrix ι κ ℝ) :
    |(Xᵀ * Y).trace| ≤ ‖X‖ * ‖Y‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  exact abs_real_inner_le_norm X Y

/-- Mixed Frobenius--spectral trace bound
`|(Xᵀ * M * Y).trace| ≤ ‖X‖ * Matrix.spectralNorm M * ‖Y‖`. -/
theorem abs_trace_transpose_mul_mul_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq μ] (X : Matrix ι κ ℝ) (M : Matrix ι μ ℝ) (Y : Matrix μ κ ℝ) :
    |(Xᵀ * M * Y).trace| ≤ ‖X‖ * Matrix.spectralNorm M * ‖Y‖ := by
  rw [Matrix.mul_assoc]
  exact (abs_trace_transpose_mul_le X (M * Y)).trans
    ((mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul_le_spectralNorm_mul M Y)
      (norm_nonneg X)).trans_eq (by ring))

/-- Closed-loop combined matrix spectral norm bound `‖H - B K‖₂ ≤ c₁ + c₂` for
`K ∈ Omega A B C c₁ ρ₁ c₂`. -/
theorem spectralNorm_Hmat_sub_mul_le {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {c₁ ρ₁ c₂ : ℝ}
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    Matrix.spectralNorm (Hmat A C - B * K) ≤ c₁ + c₂ := by
  have hA : Matrix.spectralNorm (A - B * k1 K) ≤ c₁ := by
    have h1 := spectralNorm_pow_le_of_mem_omega hc₁ hK 1
    rw [pow_one, pow_one] at h1
    exact h1.trans (mul_le_of_le_one_right (zero_le_one.trans hc₁) hρ₁.2.le)
  have hC : Matrix.spectralNorm (C - B * k2 K) ≤ c₂ := (mem_omega_iff.mp hK).2
  have hc₂ : 0 ≤ c₂ := (Matrix.spectralNorm_nonneg _).trans hC
  refine (Matrix.spectralNorm_le_iff (by linarith)).mpr fun z ↦ ?_
  let z₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ z (Sum.inl i)
  let z₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ z (Sum.inr j)
  have hsplit : (Hmat A C - B * K).toEuclideanLin z =
      (A - B * k1 K).toEuclideanLin z₁ + (C - B * k2 K).toEuclideanLin z₂ := by
    ext i
    simp only [Hmat_def, Matrix.toLpLin_apply, PiLp.add_apply, Matrix.sub_mulVec, Pi.sub_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, WithLp.ofLp_toLp, Finset.sum_mul,
      k1_apply, k2_apply, z₁, z₂]
    abel
  have hz₁ : ‖z₁‖ ≤ ‖z‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, z₁]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hz₂ : ‖z₂‖ ≤ ‖z‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, z₂]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hsplit]
  have h1 : ‖(A - B * k1 K).toEuclideanLin z₁‖ ≤ c₁ * ‖z‖ :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
      (mul_le_mul hA hz₁ (norm_nonneg _) (by linarith))
  have h2 : ‖(C - B * k2 K).toEuclideanLin z₂‖ ≤ c₂ * ‖z‖ :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
      (mul_le_mul hC hz₂ (norm_nonneg _) hc₂)
  exact (norm_add_le _ _).trans (by linarith)

/-! ### 2. Perturbation Bounds for `E_K`, `SigmaPsiPsi`, `SigmaGPsi`, `SigmaGx` (Lemma 6.10) -/

/-- Exact optimality identity `E_{K^{lin}} = 0` for the LQR initialization (`arxiv.tex:1188`). -/
theorem E_K_linK_eq_zero {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hctrl : Matrix.IsControllable A B) :
    E_K A B C Q R (linK A B C Q R) = 0 := by
  let P₀ := dareP A B Q R
  have hP₀_eq : P_K1 A B Q R (k1 (linK A B C Q R)) = P₀ := by
    rw [k1_linK, dareP_eq_P_K1_linK1 A B hQ hR hctrl]
  have hP₀_psd : P₀.PosSemidef := (dareP_isStabilizingDARE A B hQ hR hctrl).2.posSemidef
  have hunit : IsUnit (Matrix.lqrControlHessian B R P₀) :=
    Matrix.isUnit_lqrControlHessian B hR hP₀_psd
  have h1 : Matrix.lqrControlHessian B R P₀ * linK1 A B Q R = Bᵀ * P₀ * A := by
    rw [linK1_def]; exact Matrix.lqrControlHessian_mul_lqrGain A B hunit
  have h2 : Matrix.lqrControlHessian B R P₀ * linK2 A B C Q R = Bᵀ * P₀ * C := by
    rw [linK2_def, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mul]
  rw [E_K_def, hP₀_eq]
  have hexp : R * linK A B C Q R - Bᵀ * P₀ * (Hmat A C - B * linK A B C Q R) =
      Matrix.lqrControlHessian B R P₀ * linK A B C Q R - Bᵀ * P₀ * Hmat A C := by
    rw [Matrix.lqrControlHessian_def, Matrix.mul_sub, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [hexp, sub_eq_zero]
  ext i s
  cases s with
  | inl j =>
    have hij := congr_fun (congr_fun h1 i) j
    simpa [linK_def, Hmat_def, Matrix.mul_apply] using hij
  | inr j =>
    have hij := congr_fun (congr_fun h2 i) j
    simpa [linK_def, Hmat_def, Matrix.mul_apply] using hij

/-- Spectral norm perturbation bound `‖E_K‖₂ ≤ C_E * ‖K - K^{lin}‖_F`
(`arxiv.tex:1148, 1189-1197`). -/
theorem norm_E_K_le {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ c₁ ρ₁ c₂ δ : ℝ}
    (hCost : CostAssump B Q R σ) (hctrl : Matrix.IsControllable A B)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK_lam : K ∈ Lambda (linK A B C Q R) δ)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂)
    (hδ : δ ≤ 1 / (c₁ * Gamma A B C Q R)) :
    Matrix.spectralNorm (E_K A B C Q R K) ≤
      C_E c₁ ρ₁ c₂ (Gamma A B C Q R) * ‖K - linK A B C Q R‖ := by
  let Γ := Gamma A B C Q R
  let P₀ := dareP A B Q R
  obtain ⟨_, hQ_pd, hR_pd, _, hR_sn, _⟩ := costAssump_iff.mp hCost
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have h1m_le : 1 - ρ₁ ≤ 1 := by linarith [hρ₁.1]
  have hE0 : E_K A B C Q R (linK A B C Q R) = 0 := E_K_linK_eq_zero A B C hQ_pd hR_pd hctrl
  have hP₀_eq : P_K1 A B Q R (k1 (linK A B C Q R)) = P₀ := by
    rw [k1_linK, dareP_eq_P_K1_linK1 A B hQ_pd hR_pd hctrl]
  have hsplit : E_K A B C Q R K =
      (R + Bᵀ * P₀ * B) * (K - linK A B C Q R) -
        Bᵀ * (P_K1 A B Q R (k1 K) - P₀) * (Hmat A C - B * K) := by
    rw [← sub_zero (E_K A B C Q R K), ← hE0, E_K_def, E_K_def, hP₀_eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (mem_lambda_iff.mp hK_lam)
  have hδ1 : δ ≤ 1 := hδ.trans (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have hlin_lam : linK A B C Q R ∈ Lambda (linK A B C Q R) δ := by
    rw [mem_lambda_iff, sub_self, norm_zero]; exact hδ0
  have hP₀_sn : Matrix.spectralNorm P₀ ≤ C_P c₁ ρ₁ Γ := by
    rw [← hP₀_eq]
    exact spectralNorm_P_K1_le_C_P hCost hc₁ hρ₁ hlinK hlin_lam hδ1
  have hB_sn : Matrix.spectralNorm B ≤ Γ := spectralNorm_B_le_gamma A B C Q R
  have hH_sn : Matrix.spectralNorm (R + Bᵀ * P₀ * B) ≤ 1 + Γ ^ 2 * C_P c₁ ρ₁ Γ := by
    have hBPB : Matrix.spectralNorm (Bᵀ * P₀ * B) ≤ Γ ^ 2 * C_P c₁ ρ₁ Γ :=
      ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))).trans (by
          rw [Matrix.spectralNorm_transpose]
          exact (mul_le_mul (mul_le_mul hB_sn hP₀_sn (Matrix.spectralNorm_nonneg _)
            (by positivity)) hB_sn (Matrix.spectralNorm_nonneg _) (by
              rw [C_P_def]; positivity)).trans_eq (by ring))
    exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add hR_sn hBPB)
  have hterm1 : Matrix.spectralNorm ((R + Bᵀ * P₀ * B) * (K - linK A B C Q R)) ≤
      (1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) * ‖K - linK A B C Q R‖ :=
    (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul hH_sn
      (Matrix.spectralNorm_le_frobenius_norm _) (Matrix.spectralNorm_nonneg _) (by
        rw [C_P_def]; positivity))
  have hP_diff := norm_P_K1_sub_dareP_le hCost hctrl hc₁ hρ₁ hK hK_lam hlinK hδ
  have hH_cl := spectralNorm_Hmat_sub_mul_le hc₁ hρ₁ hK
  have hc₂_nn : 0 ≤ c₂ := zero_le_one.trans hc₂
  have hterm2 : Matrix.spectralNorm (Bᵀ * (P_K1 A B Q R (k1 K) - P₀) * (Hmat A C - B * K)) ≤
      (2 * (c₁ + c₂) * Γ ^ 4 * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) ^ 2) *
        ‖K - linK A B C Q R‖ := by
    calc Matrix.spectralNorm (Bᵀ * (P_K1 A B Q R (k1 K) - P₀) * (Hmat A C - B * K))
        ≤ (Matrix.spectralNorm Bᵀ * Matrix.spectralNorm (P_K1 A B Q R (k1 K) - P₀)) *
            Matrix.spectralNorm (Hmat A C - B * K) :=
          (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))
      _ ≤ (Γ * ((2 * Γ ^ 3 * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) ^ 2) *
            ‖K - linK A B C Q R‖)) * (c₁ + c₂) := by
          rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul
            (mul_le_mul hB_sn hP_diff (Matrix.spectralNorm_nonneg _) (by positivity))
            hH_cl (Matrix.spectralNorm_nonneg _) (by
              have : 0 < 1 - (ρ₁ + 1) / 2 := by linarith [hρ₁.2]
              positivity)
      _ = (2 * (c₁ + c₂) * Γ ^ 4 * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) ^ 2) *
            ‖K - linK A B C Q R‖ := by ring
  have hcoeff1 : 1 + Γ ^ 2 * C_P c₁ ρ₁ Γ ≤
      (c₁ + c₂) * Γ ^ 4 * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) ^ 2 := by
    have hCP_le : 1 + Γ ^ 2 * C_P c₁ ρ₁ Γ ≤ 9 * c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁) := by
      have h1G : 1 + Γ ≤ 2 * Γ := by linarith
      have h1G2 : (1 + Γ) ^ 2 ≤ 4 * Γ ^ 2 :=
        (pow_le_pow_left₀ (by positivity) h1G 2).trans_eq (by ring)
      have hCP : C_P c₁ ρ₁ Γ ≤ 8 * c₁ ^ 2 * Γ ^ 2 / (1 - ρ₁) := by
        rw [C_P_def]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg c₁]) h1m.le
      have hone : 1 ≤ c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁) := by
        rw [le_div_iff₀ h1m]
        have : 1 ≤ c₁ ^ 2 := by nlinarith
        have : 1 ≤ Γ ^ 4 := one_le_pow₀ hΓ
        nlinarith
      have hmul : Γ ^ 2 * C_P c₁ ρ₁ Γ ≤ 8 * c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁) :=
        (mul_le_mul_of_nonneg_left hCP (sq_nonneg _)).trans_eq (by ring)
      have hadd : c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁) + 8 * c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁) =
          9 * c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁) := by ring
      linarith
    have hrhs : (c₁ + c₂) * Γ ^ 4 * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) ^ 2 =
        32 * (c₁ + c₂) * c₁ ^ 3 * Γ ^ 4 / (1 - ρ₁) ^ 2 := by
      rw [show 1 - (ρ₁ + 1) / 2 = (1 - ρ₁) / 2 by ring]; field_simp [h1m.ne']; ring
    rw [hrhs]
    refine hCP_le.trans ?_
    rw [div_le_div_iff₀ h1m (sq_pos_of_pos h1m)]
    have hc12 : c₁ ^ 2 ≤ c₁ ^ 3 := by nlinarith
    have hc12_sum : (2 : ℝ) ≤ c₁ + c₂ := by linarith
    have h9 : 9 * c₁ ^ 2 * (1 - ρ₁) ≤ 32 * (c₁ + c₂) * c₁ ^ 3 := by
      have h1 : 9 * c₁ ^ 2 * (1 - ρ₁) ≤ 9 * c₁ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left h1m_le (by positivity)
      nlinarith [sq_nonneg c₁]
    calc 9 * c₁ ^ 2 * Γ ^ 4 * (1 - ρ₁) ^ 2
        = (9 * c₁ ^ 2 * (1 - ρ₁)) * (Γ ^ 4 * (1 - ρ₁)) := by ring
      _ ≤ (32 * (c₁ + c₂) * c₁ ^ 3) * (Γ ^ 4 * (1 - ρ₁)) :=
          mul_le_mul_of_nonneg_right h9 (by positivity)
      _ = 32 * (c₁ + c₂) * c₁ ^ 3 * Γ ^ 4 * (1 - ρ₁) := by ring
  rw [hsplit]
  refine (Matrix.spectralNorm_sub_le _ _).trans ?_
  calc Matrix.spectralNorm ((R + Bᵀ * P₀ * B) * (K - linK A B C Q R)) +
        Matrix.spectralNorm (Bᵀ * (P_K1 A B Q R (k1 K) - P₀) * (Hmat A C - B * K))
      ≤ (1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) * ‖K - linK A B C Q R‖ +
          (2 * (c₁ + c₂) * Γ ^ 4 * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) ^ 2) *
            ‖K - linK A B C Q R‖ := add_le_add hterm1 hterm2
    _ ≤ ((c₁ + c₂) * Γ ^ 4 * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) ^ 2) * ‖K - linK A B C Q R‖ +
          (2 * (c₁ + c₂) * Γ ^ 4 * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) ^ 2) *
            ‖K - linK A B C Q R‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff1 (norm_nonneg _)) le_rfl
    _ = C_E c₁ ρ₁ c₂ Γ * ‖K - linK A B C Q R‖ := by rw [C_E_def]; ring

private lemma stronglyMeasurable_tsum' {α β : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] {f : ℕ → α → β}
    (hf : ∀ t, StronglyMeasurable (f t)) (hsum : ∀ x, Summable (fun t ↦ f t x)) :
    StronglyMeasurable (fun x ↦ ∑' t : ℕ, f t x) :=
  stronglyMeasurable_of_tendsto (f := fun N x ↦ ∑ t ∈ Finset.range N, f t x) atTop
    (fun N ↦ by
      induction N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact stronglyMeasurable_const
      | succ N ih => simp only [Finset.sum_range_succ]; exact ih.add (hf N))
    (tendsto_pi_nhds.mpr fun x ↦ (hsum x).hasSum.tendsto_sum_nat)

private lemma integrable_of_quad_bound' {n d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {D₀ σ_x : ℝ}
    {E : Type*} [NormedAddCommGroup E]
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf_sm : StronglyMeasurable f) {M : ℝ} (hbd : ∀ x, ‖f x‖ ≤ M * ‖x‖ ^ 2) (hM : 0 ≤ M) :
    Integrable f μ₀ := by
  obtain ⟨_, _, _, hae, _⟩ := initDistrAssump_iff.mp hμ₀
  refine Integrable.of_bound hf_sm.aestronglyMeasurable (M * D₀ ^ 2) ?_
  filter_upwards [hae] with x hx
  exact (hbd x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) hM)

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private lemma continuous_vecMulVec' {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      Matrix.vecMulVec q.1.ofLp q.2.ofLp) :=
  continuous_matrix fun i j ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j).comp continuous_snd)

end

private lemma vecMulVec_sub_vecMulVec_eq {ι κ : Type*}
    (u₁ u₂ : EuclideanSpace ℝ ι) (v₁ v₂ : EuclideanSpace ℝ κ) :
    Matrix.vecMulVec u₁.ofLp v₁.ofLp - Matrix.vecMulVec u₂.ofLp v₂.ofLp =
      Matrix.vecMulVec (u₁ - u₂).ofLp v₁.ofLp + Matrix.vecMulVec u₂.ofLp (v₁ - v₂).ofLp := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, PiLp.sub_apply]
  ring

private lemma norm_vecMulVec_sub_vecMulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u₁ u₂ : EuclideanSpace ℝ ι) (v₁ v₂ : EuclideanSpace ℝ κ) :
    ‖Matrix.vecMulVec u₁.ofLp v₁.ofLp - Matrix.vecMulVec u₂.ofLp v₂.ofLp‖ ≤
      ‖u₁ - u₂‖ * ‖v₁‖ + ‖u₂‖ * ‖v₁ - v₂‖ := by
  rw [vecMulVec_sub_vecMulVec_eq]
  exact (norm_add_le _ _).trans <| by
    rw [frobenius_norm_vecMulVec, frobenius_norm_vecMulVec]

private lemma tsum_geom_even_succ_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∑' t : ℕ, ρ ^ (2 * (t + 1))) ≤ 1 / (2 * (1 - ρ)) := by
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
  have hcongr : (fun t : ℕ ↦ ρ ^ (2 * (t + 1))) = fun t : ℕ ↦ ρ ^ 2 * (ρ ^ 2) ^ t := by
    ext t; rw [mul_add, mul_one, pow_add, ← pow_mul, mul_comm 2 t]; ring
  rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt]
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1m2 : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ_sq_lt
  rw [← div_eq_mul_inv, div_le_div_iff₀ h1m2 (by linarith)]
  calc ρ ^ 2 * (2 * (1 - ρ))
      ≤ ρ ^ 2 * (2 * (1 - ρ)) + (1 - ρ) ^ 2 * (1 + 2 * ρ) :=
        le_add_of_nonneg_right (by positivity)
    _ = 1 * (1 - ρ ^ 2) := by ring

private lemma tsum_geom_odd_le' {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∑' t : ℕ, ρ ^ (2 * t + 1)) ≤ 1 / (2 * (1 - ρ)) := by
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
  have hcongr : (fun t : ℕ ↦ ρ ^ (2 * t + 1)) = fun t : ℕ ↦ ρ * (ρ ^ 2) ^ t := by
    ext t; rw [pow_succ', ← pow_mul, mul_comm 2 t]
  rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt]
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1m2 : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ_sq_lt
  rw [← div_eq_mul_inv, div_le_div_iff₀ h1m2 (by linarith)]
  calc ρ * (2 * (1 - ρ)) ≤ ρ * (2 * (1 - ρ)) + (1 - ρ) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
    _ = 1 * (1 - ρ ^ 2) := by ring

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private lemma SigmaPsiPsi_eq_integral' {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    SigmaPsiPsi μ₀ A B C φ K = ∫ x₀, (∑' t : ℕ,
      Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
        (psi φ (traj A B C φ K x₀ t)).ofLp) ∂μ₀ :=
  SigmaPsiPsi_def μ₀ A B C φ K

private lemma SigmaGPsi_eq_integral' {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K K_eval : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    SigmaGPsi μ₀ A B C Q R φ K K_eval = ∫ x₀, (∑' t : ℕ,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K_eval x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K_eval x₀ t)).ofLp) ∂μ₀ :=
  SigmaGPsi_def μ₀ A B C Q R φ K K_eval

private lemma SigmaGx_eq_integral' {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K K_eval : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    SigmaGx μ₀ A B C Q R φ K K_eval = ∫ x₀, (∑' t : ℕ,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K_eval x₀ (t + 1))).ofLp
        (traj A B C φ K_eval x₀ t).ofLp) ∂μ₀ :=
  SigmaGx_def μ₀ A B C Q R φ K K_eval

private lemma summable_psi_vecMulVec' {n p d : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {ℓ ℓ' c₁ ρ₁ c₂ : ℝ}
    (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Summable (fun t : ℕ ↦ Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
      (psi φ (traj A B C φ K x₀ t)).ofLp) :=
  (norm_tsum_le_of_traj_sq hφ hc₁ hρ₁ hK hℓ (fun t ↦ by
    rw [frobenius_norm_vecMulVec, ← sq, norm_psi_sq]
    have := pow_le_pow_left₀ (norm_nonneg _) (hφ.norm_le (traj A B C φ K x₀ t)) 2
    nlinarith) (by positivity : 0 ≤ 1 + ℓ ^ 2)).1

private lemma integrable_tsum_psi_vecMulVec' {n p d : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ : ℝ}
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    Integrable (fun x₀ ↦ ∑' t : ℕ, Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
      (psi φ (traj A B C φ K x₀ t)).ofLp) μ₀ := by
  have hsm := stronglyMeasurable_tsum' (fun t ↦ by
    have hc := (continuous_psi hφ.continuous).comp
      (differentiable_traj_init A B C hφ K t).continuous
    exact (continuous_vecMulVec'.comp (hc.prodMk hc)).stronglyMeasurable)
    (summable_psi_vecMulVec' hφ hc₁ hρ₁ hK hℓ)
  have h1m : 0 < 1 - ((ρ₁ + 1) / 2) ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
  exact integrable_of_quad_bound' hμ₀ hsm (fun x₀ ↦
    (norm_tsum_le_of_traj_sq hφ hc₁ hρ₁ hK hℓ (fun t ↦ by
      rw [frobenius_norm_vecMulVec, ← sq, norm_psi_sq]
      have := pow_le_pow_left₀ (norm_nonneg _) (hφ.norm_le (traj A B C φ K x₀ t)) 2
      nlinarith) (by positivity : 0 ≤ 1 + ℓ ^ 2)).2) (by positivity)

/-- Lipschitz perturbation bound
`‖SigmaPsiPsi ... K' - SigmaPsiPsi ... K‖_F ≤ C_1 * ‖K' - K‖_F` (`arxiv.tex:1148, 1154-1168`). -/
theorem norm_SigmaPsiPsi_sub_le {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ δ : ℝ}
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (hLam_om : Lambda (linK A B C Q R) δ ⊆ Omega A B C c₁ ρ₁ c₂)
    (hK : K ∈ Lambda (linK A B C Q R) δ) (hK' : K' ∈ Lambda (linK A B C Q R) δ) :
    ‖SigmaPsiPsi μ₀ A B C φ K' - SigmaPsiPsi μ₀ A B C φ K‖ ≤
      C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ * ‖K' - K‖ := by
  have hK_om : K ∈ Omega A B C c₁ ρ₁ c₂ := hLam_om hK
  have hK'_om : K' ∈ Omega A B C c₁ ρ₁ c₂ := hLam_om hK'
  have hℓ1 : ℓ ≤ 1 := by
    have h12 : 1 ≤ c₁ * c₂ := by nlinarith
    have hle : ℓ ≤ c₁ * c₂ * ℓ := le_mul_of_one_le_left hφ.pos_lip.le h12
    linarith [hρ₁.1]
  have hint_K := integrable_tsum_psi_vecMulVec' hφ hμ₀ hc₁ hρ₁ hK_om hℓ
  have hint_K' := integrable_tsum_psi_vecMulVec' hφ hμ₀ hc₁ hρ₁ hK'_om hℓ
  rw [SigmaPsiPsi_eq_integral', SigmaPsiPsi_eq_integral', ← integral_sub hint_K' hint_K]
  let c := 2 * c₁
  let ρ := (ρ₁ + 1) / 2
  let Γ := Gamma A B C Q R
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hμ₀).2.1
  have hae : ∀ᵐ x₀ ∂μ₀, ‖x₀‖ ≤ D₀ := (initDistrAssump_iff.mp hμ₀).2.2.2.1
  have : IsProbabilityMeasure μ₀ := (initDistrAssump_iff.mp hμ₀).1
  let Bnd := C_1 c₁ ρ₁ Γ D₀ * ‖K' - K‖
  have hpt : ∀ x₀, ‖x₀‖ ≤ D₀ →
      ‖(∑' t : ℕ, Matrix.vecMulVec (psi φ (traj A B C φ K' x₀ t)).ofLp
          (psi φ (traj A B C φ K' x₀ t)).ofLp) -
        ∑' t : ℕ, Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
          (psi φ (traj A B C φ K x₀ t)).ofLp‖ ≤ Bnd := fun x₀ hx₀ ↦ by
    have hsK := summable_psi_vecMulVec' hφ hc₁ hρ₁ hK_om hℓ x₀
    have hsK' := summable_psi_vecMulVec' hφ hc₁ hρ₁ hK'_om hℓ x₀
    rw [← hsK'.tsum_sub hsK]
    let dterm : ℕ → Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ := fun t ↦
      Matrix.vecMulVec (psi φ (traj A B C φ K' x₀ t)).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp -
      Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
        (psi φ (traj A B C φ K x₀ t)).ofLp
    have hd0 : dterm 0 = 0 := by simp [dterm]
    have hterm_le : ∀ t : ℕ,
        ‖dterm t‖ ≤ (4 * Real.sqrt 2 * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) *
          ρ ^ (2 * t) := fun t ↦ by
      let u := psi φ (traj A B C φ K' x₀ t)
      let v := psi φ (traj A B C φ K x₀ t)
      have hψ_diff : ‖u - v‖ ≤ Real.sqrt (1 + ℓ ^ 2) *
          ((Real.sqrt 2 * c ^ 2 * Γ / (1 - ρ)) * ρ ^ t * D₀ * ‖K' - K‖) :=
        (lip_psi hφ.lip _ _).trans (mul_le_mul_of_nonneg_left
          ((norm_traj_policy_sub_le_lambda hφ hc₁ hρ₁ hℓ hℓ1 hK hK'
            (fun M hM ↦ hLam_om hM) x₀ t).trans (by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              exact mul_le_mul_of_nonneg_left hx₀ (by positivity)))
          (Real.sqrt_nonneg _))
      have hψ_u : ‖u‖ ≤ Real.sqrt (1 + ℓ ^ 2) * (c * ρ ^ t * D₀) :=
        (norm_psi_le hφ _).trans (mul_le_mul_of_nonneg_left
          ((traj_norm_le hφ hc₁ hρ₁ hK'_om hℓ x₀ t).trans
            (mul_le_mul_of_nonneg_left hx₀ (by positivity))) (Real.sqrt_nonneg _))
      have hψ_v : ‖v‖ ≤ Real.sqrt (1 + ℓ ^ 2) * (c * ρ ^ t * D₀) :=
        (norm_psi_le hφ _).trans (mul_le_mul_of_nonneg_left
          ((traj_norm_le hφ hc₁ hρ₁ hK_om hℓ x₀ t).trans
            (mul_le_mul_of_nonneg_left hx₀ (by positivity))) (Real.sqrt_nonneg _))
      have hsq1 : Real.sqrt (1 + ℓ ^ 2) * Real.sqrt (1 + ℓ ^ 2) ≤ 2 := by
        rw [Real.mul_self_sqrt (by positivity)]
        nlinarith [hφ.pos_lip.le]
      calc ‖dterm t‖ ≤ ‖u - v‖ * ‖u‖ + ‖v‖ * ‖u - v‖ :=
            norm_vecMulVec_sub_vecMulVec_le u v u v
        _ = ‖u - v‖ * (‖u‖ + ‖v‖) := by ring
        _ ≤ (Real.sqrt (1 + ℓ ^ 2) *
              ((Real.sqrt 2 * c ^ 2 * Γ / (1 - ρ)) * ρ ^ t * D₀ * ‖K' - K‖)) *
              (2 * Real.sqrt (1 + ℓ ^ 2) * (c * ρ ^ t * D₀)) :=
            mul_le_mul hψ_diff (by linarith) (by positivity) (by positivity)
        _ = (Real.sqrt (1 + ℓ ^ 2) * Real.sqrt (1 + ℓ ^ 2)) *
              (2 * Real.sqrt 2 * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖ *
                ρ ^ (2 * t)) := by
            rw [two_mul t, pow_add]; ring
        _ ≤ 2 * (2 * Real.sqrt 2 * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖ *
              ρ ^ (2 * t)) :=
            mul_le_mul_of_nonneg_right hsq1 (by positivity)
        _ = (4 * Real.sqrt 2 * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) *
              ρ ^ (2 * t) := by ring
    have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
    have hs_norm : Summable (fun t : ℕ ↦ ‖dterm t‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
        (((summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left _).congr
          fun t ↦ by rw [← pow_mul, mul_comm 2 t])
    have hgeom_succ : Summable (fun t : ℕ ↦
        (4 * Real.sqrt 2 * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) *
          ρ ^ (2 * (t + 1))) :=
      ((summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
        ((4 * Real.sqrt 2 * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) * ρ ^ 2)).congr
        fun t ↦ by rw [mul_add, mul_one, pow_add, ← pow_mul, mul_comm 2 t]; ring
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc ‖∑' t : ℕ, dterm t‖ ≤ ∑' t : ℕ, ‖dterm t‖ := norm_tsum_le_tsum_norm hs_norm
      _ = ∑' t : ℕ, ‖dterm (t + 1)‖ := by
          rw [tsum_eq_zero_add_succ hs_norm, hd0, norm_zero, zero_add]
      _ ≤ ∑' t : ℕ, (4 * Real.sqrt 2 * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) *
            ρ ^ (2 * (t + 1)) :=
          (hs_norm.comp_injective Nat.succ_injective).tsum_le_tsum
            (fun t ↦ hterm_le (t + 1)) hgeom_succ
      _ = (4 * Real.sqrt 2 * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) *
            ∑' t : ℕ, ρ ^ (2 * (t + 1)) := tsum_mul_left
      _ ≤ (4 * Real.sqrt 2 * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) *
            (1 / (2 * (1 - ρ))) :=
          mul_le_mul_of_nonneg_left (tsum_geom_even_succ_le hρ_pos hρ_lt1) (by positivity)
      _ = (2 * Real.sqrt 2) * (c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) ^ 2 * ‖K' - K‖) := by
          field_simp [h1mρ.ne']; ring
      _ ≤ 4 * (c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) ^ 2 * ‖K' - K‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Bnd := by dsimp [Bnd]; rw [C_1_def]; ring
  calc ‖∫ x₀, ((∑' t : ℕ, Matrix.vecMulVec (psi φ (traj A B C φ K' x₀ t)).ofLp
          (psi φ (traj A B C φ K' x₀ t)).ofLp) -
        ∑' t : ℕ, Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
          (psi φ (traj A B C φ K x₀ t)).ofLp) ∂μ₀‖
      ≤ ∫ x₀, ‖(∑' t : ℕ, Matrix.vecMulVec (psi φ (traj A B C φ K' x₀ t)).ofLp
          (psi φ (traj A B C φ K' x₀ t)).ofLp) -
        ∑' t : ℕ, Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
          (psi φ (traj A B C φ K x₀ t)).ofLp‖ ∂μ₀ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : EuclideanSpace ℝ (Fin n), Bnd ∂μ₀ :=
        integral_mono_ae (hint_K'.sub hint_K).norm (integrable_const _)
          (hae.mono fun x₀ hx₀ ↦ hpt x₀ hx₀)
    _ = Bnd := by simp

end

private lemma gradG_K_norm_global_le {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {ℓ ℓ' c₁ ρ₁ c₂ : ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    ∃ M ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖gradG_K A B C Q R φ K x‖ ≤ M * ‖x‖ := by
  let C_g := 2 * (2 * Matrix.spectralNorm (F12_K A B C Q R K) * ℓ +
    Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2)
  have hCg_nn : 0 ≤ C_g := by
    have := hFeat.pos_lip.le; have := Matrix.spectralNorm_nonneg (F12_K A B C Q R K)
    have := Matrix.spectralNorm_nonneg (F22_K A B C Q R K); positivity
  let ρ := (ρ₁ + 1) / 2
  have hρ_eq : (ρ₁ + 1) / 2 = ρ := rfl
  have hρ_pos : 0 < ρ := by linarith [hρ₁.1, hρ₁.2, hρ_eq]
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
    calc ‖(fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
            (gradGStage A B C Q R φ K (traj A B C φ K x t))‖
        ≤ ‖(fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint‖ *
            ‖gradGStage A B C Q R φ K (traj A B C φ K x t)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * c₁ * ρ ^ t) * (C_g * (2 * c₁ * ρ ^ t * ‖x‖)) := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul hJ (hgs.trans (mul_le_mul_of_nonneg_left hxt hCg_nn))
            (norm_nonneg _) (by positivity)
      _ = (C_g * (2 * c₁) ^ 2 * ‖x‖) * (ρ ^ 2) ^ t := by ring
  have hgeom := (summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
    (C_g * (2 * c₁) ^ 2 * ‖x‖)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
  calc ‖∑' t : ℕ, (fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
          (gradGStage A B C Q R φ K (traj A B C φ K x t))‖
      ≤ ∑' t : ℕ, ‖(fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
            (gradGStage A B C Q R φ K (traj A B C φ K x t))‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' t : ℕ, (C_g * (2 * c₁) ^ 2 * ‖x‖) * (ρ ^ 2) ^ t :=
        hs.tsum_le_tsum hterm hgeom
    _ = (C_g * (2 * c₁) ^ 2 / (1 - ρ ^ 2)) * ‖x‖ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt]; ring

private lemma continuous_gradGStage {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {ℓ ℓ' : ℝ}
    (hFeat : FeatureAssump φ ℓ ℓ') :
    Continuous (gradGStage A B C Q R φ K) := by
  have hfn : gradGStage A B C Q R φ K = fun x ↦
      (2 : ℝ) • ((LinearMap.toContinuousLinearMap (F12_K A B C Q R K).toEuclideanLin) (φ x) +
        (fderiv ℝ φ x).adjoint
          ((LinearMap.toContinuousLinearMap (-((k2 K)ᵀ * R)).toEuclideanLin) (policyAct φ K x) +
            (LinearMap.toContinuousLinearMap
              ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin)
              (traj A B C φ K x 1))) := by
    ext x i
    rw [gradGStage_def, two_smul ℕ, ← two_smul ℝ]
    simp [Matrix.toLpLin_apply]
  rw [hfn]
  have hpa : Continuous (policyAct φ K) := by
    have hpe : policyAct φ K = fun x ↦
        -(LinearMap.toContinuousLinearMap K.toEuclideanLin (psi φ x)) :=
      funext (policyAct_def φ K)
    rw [hpe]
    exact ((LinearMap.toContinuousLinearMap K.toEuclideanLin).continuous.comp
      (continuous_psi hFeat.continuous)).neg
  have hadj : Continuous (fun x ↦ (fderiv ℝ φ x).adjoint) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin d))).continuous.comp hFeat.continuous_fderiv
  have htr1 : Continuous (fun x ↦ traj A B C φ K x 1) :=
    (differentiable_traj_init A B C hFeat K 1).continuous
  refine continuous_const_smul (2 : ℝ) |>.comp ?_
  refine ((LinearMap.toContinuousLinearMap _).continuous.comp hFeat.continuous).add ?_
  refine hadj.clm_apply ?_
  exact ((LinearMap.toContinuousLinearMap _).continuous.comp hpa).add
    ((LinearMap.toContinuousLinearMap _).continuous.comp htr1)

private lemma stronglyMeasurable_gradG_K {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {ℓ ℓ' c₁ ρ₁ c₂ : ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    StronglyMeasurable (gradG_K A B C Q R φ K) := by
  have heq : gradG_K A B C Q R φ K = fun x ↦
      ∑' t : ℕ, (fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
        (gradGStage A B C Q R φ K (traj A B C φ K x t)) :=
    funext (gradG_K_eq_tsum hQ hR hFeat hc₁ hρ₁ hK hℓ)
  rw [heq]
  refine stronglyMeasurable_tsum' (fun t ↦ ?_)
    (summable_adjoint_fderiv_traj_gradGStage hQ hR hFeat hc₁ hρ₁ hK hℓ)
  have hf_lip : Continuous (fun x ↦ fderiv ℝ (fun y ↦ traj A B C φ K y t) x) := by
    let L := c₂ * ℓ' * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) * ((ρ₁ + 1) / 2) ^ (t - 1)
    have hL_nn : 0 ≤ L := by
      have := hFeat.pos_gradLip.le
      have : 0 ≤ c₂ := (Matrix.spectralNorm_nonneg _).trans (mem_omega_iff.mp hK).2
      have : 0 < 1 - (ρ₁ + 1) / 2 := by linarith [hρ₁.2]
      have : 0 ≤ (ρ₁ + 1) / 2 := by linarith [hρ₁.1]
      positivity
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc ‖fderiv ℝ (fun z ↦ traj A B C φ K z t) y -
            fderiv ℝ (fun z ↦ traj A B C φ K z t) x‖
        ≤ L * ‖y - x‖ := fderiv_traj_init_sub_norm_le hFeat hc₁ hρ₁ hK hℓ y x t
      _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hadj : Continuous (fun x ↦ (fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n))).continuous.comp hf_lip
  have hgs : Continuous (fun x ↦ gradGStage A B C Q R φ K (traj A B C φ K x t)) :=
    (continuous_gradGStage hFeat).comp (differentiable_traj_init A B C hFeat K t).continuous
  exact (hadj.clm_apply hgs).stronglyMeasurable

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private lemma summable_gradG_vecMulVec_gen {n p d : ℕ} {κ : Type*} [Fintype κ]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K K_eval : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {ℓ ℓ' c₁ ρ₁ c₂ : ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK_eval : K_eval ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ κ)
    (hg_norm : ∀ x, ‖g x‖ ≤ Real.sqrt 2 * ‖x‖)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Summable (fun t : ℕ ↦
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K_eval x₀ (t + 1))).ofLp
        (g (traj A B C φ K_eval x₀ t)).ofLp) := by
  obtain ⟨M, hM, hG⟩ := gradG_K_norm_global_le hQ hR hFeat hc₁ hρ₁ hK hℓ
  refine (norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hK_eval hℓ (x₀ := x₀) (fun t ↦ ?_)
    (by positivity : 0 ≤ M * (2 * c₁) * Real.sqrt 2)).1
  rw [frobenius_norm_vecMulVec]
  have hxt1 : ‖traj A B C φ K_eval x₀ (t + 1)‖ ≤
      (2 * c₁) * ‖traj A B C φ K_eval x₀ t‖ := by
    have h1 : traj A B C φ K_eval x₀ (t + 1) =
        traj A B C φ K_eval (traj A B C φ K_eval x₀ t) 1 := by
      rw [← traj_add, Nat.add_comm 1 t]
    rw [h1]
    have hbd := traj_norm_le hFeat hc₁ hρ₁ hK_eval hℓ (traj A B C φ K_eval x₀ t) 1
    rw [pow_one] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (by linarith [hρ₁.2])) (norm_nonneg _))
  calc ‖gradG_K A B C Q R φ K (traj A B C φ K_eval x₀ (t + 1))‖ *
        ‖g (traj A B C φ K_eval x₀ t)‖
      ≤ (M * (2 * c₁ * ‖traj A B C φ K_eval x₀ t‖)) *
          (Real.sqrt 2 * ‖traj A B C φ K_eval x₀ t‖) :=
        mul_le_mul ((hG _).trans (mul_le_mul_of_nonneg_left hxt1 hM))
          (hg_norm _) (norm_nonneg _) (by positivity)
    _ = M * (2 * c₁) * Real.sqrt 2 * ‖traj A B C φ K_eval x₀ t‖ ^ 2 := by ring

private lemma integrable_tsum_gradG_vecMulVec_gen {n p d : ℕ} {κ : Type*} [Fintype κ]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K K_eval : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ : ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK_eval : K_eval ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ κ) (hg_cont : Continuous g)
    (hg_norm : ∀ x, ‖g x‖ ≤ Real.sqrt 2 * ‖x‖) :
    Integrable (fun x₀ ↦ ∑' t : ℕ,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K_eval x₀ (t + 1))).ofLp
        (g (traj A B C φ K_eval x₀ t)).ofLp) μ₀ := by
  have hsm_G := stronglyMeasurable_gradG_K hQ hR hFeat hc₁ hρ₁ hK hℓ
  have hsm := stronglyMeasurable_tsum' (fun t ↦ by
    have h1 := hsm_G.comp_measurable
      (differentiable_traj_init A B C hFeat K_eval (t + 1)).continuous.measurable
    have h2 := (hg_cont.comp
      (differentiable_traj_init A B C hFeat K_eval t).continuous).stronglyMeasurable
    exact (continuous_vecMulVec'.stronglyMeasurable.comp_measurable
      (h1.measurable.prodMk h2.measurable)))
    (summable_gradG_vecMulVec_gen hQ hR hFeat hc₁ hρ₁ hK hK_eval hℓ g hg_norm)
  obtain ⟨M, hM, hG⟩ := gradG_K_norm_global_le hQ hR hFeat hc₁ hρ₁ hK hℓ
  have h1m : 0 < 1 - ((ρ₁ + 1) / 2) ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
  exact integrable_of_quad_bound' hμ₀ hsm (fun x₀ ↦
    (norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hK_eval hℓ (x₀ := x₀) (fun t ↦ by
      rw [frobenius_norm_vecMulVec]
      have hxt1 : ‖traj A B C φ K_eval x₀ (t + 1)‖ ≤
          (2 * c₁) * ‖traj A B C φ K_eval x₀ t‖ := by
        have h1 : traj A B C φ K_eval x₀ (t + 1) =
            traj A B C φ K_eval (traj A B C φ K_eval x₀ t) 1 := by
          rw [← traj_add, Nat.add_comm 1 t]
        rw [h1]
        have hbd := traj_norm_le hFeat hc₁ hρ₁ hK_eval hℓ (traj A B C φ K_eval x₀ t) 1
        rw [pow_one] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) (by linarith [hρ₁.2])) (norm_nonneg _))
      calc ‖gradG_K A B C Q R φ K (traj A B C φ K_eval x₀ (t + 1))‖ *
            ‖g (traj A B C φ K_eval x₀ t)‖
          ≤ (M * (2 * c₁ * ‖traj A B C φ K_eval x₀ t‖)) *
              (Real.sqrt 2 * ‖traj A B C φ K_eval x₀ t‖) :=
            mul_le_mul ((hG _).trans (mul_le_mul_of_nonneg_left hxt1 hM))
              (hg_norm _) (norm_nonneg _) (by positivity)
        _ = M * (2 * c₁) * Real.sqrt 2 * ‖traj A B C φ K_eval x₀ t‖ ^ 2 := by ring)
      (by positivity : 0 ≤ M * (2 * c₁) * Real.sqrt 2)).2) (by positivity)

private lemma norm_tsum_gradG_vecMulVec_sub_le {n p d : ℕ} {κ : Type*} [Fintype κ]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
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
    (hK : K ∈ Lambda (linK A B C Q R) δ) (hK' : K' ∈ Lambda (linK A B C Q R) δ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ κ) (hg_cont : Continuous g)
    (hg_norm : ∀ x, ‖g x‖ ≤ Real.sqrt 2 * ‖x‖)
    (hg_lip : ∀ x y, ‖g x - g y‖ ≤ Real.sqrt 2 * ‖x - y‖) :
    ‖(∫ x₀, (∑' t : ℕ, Matrix.vecMulVec
          (gradG_K A B C Q R φ K (traj A B C φ K x₀ (t + 1))).ofLp
          (g (traj A B C φ K x₀ t)).ofLp) ∂μ₀) -
      (∫ x₀, (∑' t : ℕ, Matrix.vecMulVec
          (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
          (g (traj A B C φ K' x₀ t)).ofLp) ∂μ₀)‖ ≤
      C_2 c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' * ‖K' - K‖ := by
  obtain ⟨_, hQ_pd, hR_pd, _, _, _⟩ := costAssump_iff.mp hCost
  have hQ_symm : Q.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ_pd.isHermitian.eq
  have hR_symm : R.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR_pd.isHermitian.eq
  have hK_om : K ∈ Omega A B C c₁ ρ₁ c₂ := hLam_om hK
  have hK'_om : K' ∈ Omega A B C c₁ ρ₁ c₂ := hLam_om hK'
  have hℓ1 : ℓ ≤ 1 := by
    have h12 : 1 ≤ c₁ * c₂ := by nlinarith
    have hle : ℓ ≤ c₁ * c₂ * ℓ := le_mul_of_one_le_left hFeat.pos_lip.le h12
    linarith [hρ₁.1]
  have hint_K := integrable_tsum_gradG_vecMulVec_gen hQ_symm hR_symm hFeat hμ₀ hc₁ hρ₁ hK_om
    hK_om hℓ g hg_cont hg_norm
  have hint_K' := integrable_tsum_gradG_vecMulVec_gen hQ_symm hR_symm hFeat hμ₀ hc₁ hρ₁ hK_om
    hK'_om hℓ g hg_cont hg_norm
  rw [← integral_sub hint_K hint_K']
  let c := 2 * c₁
  let ρ := (ρ₁ + 1) / 2
  let Γ := Gamma A B C Q R
  let L := L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ'
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hμ₀).2.1
  have hae : ∀ᵐ x₀ ∂μ₀, ‖x₀‖ ≤ D₀ := (initDistrAssump_iff.mp hμ₀).2.2.2.1
  have : IsProbabilityMeasure μ₀ := (initDistrAssump_iff.mp hμ₀).1
  have hL_nn : 0 ≤ L := by
    dsimp [L]; rw [L_G_def]; have := hFeat.pos_lip.le; have := hFeat.pos_gradLip.le; positivity
  let Bnd := C_2 c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * ‖K' - K‖
  have hpt : ∀ x₀, ‖x₀‖ ≤ D₀ →
      ‖(∑' t : ℕ, Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K x₀ (t + 1))).ofLp
          (g (traj A B C φ K x₀ t)).ofLp) -
        ∑' t : ℕ, Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
          (g (traj A B C φ K' x₀ t)).ofLp‖ ≤ Bnd := fun x₀ hx₀ ↦ by
    have hsK := summable_gradG_vecMulVec_gen hQ_symm hR_symm hFeat hc₁ hρ₁ hK_om hK_om hℓ g
      hg_norm x₀
    have hsK' := summable_gradG_vecMulVec_gen hQ_symm hR_symm hFeat hc₁ hρ₁ hK_om hK'_om hℓ g
      hg_norm x₀
    rw [← hsK.tsum_sub hsK']
    let dterm : ℕ → Matrix (Fin n) κ ℝ := fun t ↦
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K x₀ (t + 1))).ofLp
        (g (traj A B C φ K x₀ t)).ofLp -
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (g (traj A B C φ K' x₀ t)).ofLp
    have hterm_le : ∀ t : ℕ,
        ‖dterm t‖ ≤ (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) *
          ρ ^ (2 * t + 1) := fun t ↦ by
      let x₁ := traj A B C φ K x₀ (t + 1)
      let x₁' := traj A B C φ K' x₀ (t + 1)
      let x₀t := traj A B C φ K x₀ t
      let x₀t' := traj A B C φ K' x₀ t
      have hrad : ∀ {M : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}, M ∈ Omega A B C c₁ ρ₁ c₂ →
          ‖traj A B C φ M x₀ (t + 1)‖ ≤ (c₁ + c₂) * c * D₀ := fun {M} hM ↦ by
        have h1 : ‖traj A B C φ M x₀ (t + 1)‖ ≤ c * ρ ^ (t + 1) * D₀ :=
          (traj_norm_le hFeat hc₁ hρ₁ hM hℓ x₀ (t + 1)).trans
            (mul_le_mul_of_nonneg_left hx₀ (by positivity))
        have h2 : c * ρ ^ (t + 1) * D₀ ≤ c * 1 * D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_one₀ hρ_pos.le hρ_lt1.le) (by positivity)) hD₀.le
        have h3 : 1 ≤ c₁ + c₂ := by linarith
        calc ‖traj A B C φ M x₀ (t + 1)‖ ≤ c * 1 * D₀ := h1.trans h2
          _ = 1 * (c * D₀) := by ring
          _ ≤ (c₁ + c₂) * (c * D₀) := mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = (c₁ + c₂) * c * D₀ := by ring
      have hG_diff : ‖gradG_K A B C Q R φ K x₁ - gradG_K A B C Q R φ K x₁'‖ ≤
          L * ((Real.sqrt 2 * c ^ 2 * Γ / (1 - ρ)) * ρ ^ (t + 1) * D₀ * ‖K' - K‖) := by
        refine (norm_gradG_K_sub_le hCost hFeat hc₁ hc₂ hρ₁ hK_om hK hδ hD₀ hℓ (hrad hK_om)
          (hrad hK'_om)).trans (mul_le_mul_of_nonneg_left ?_ hL_nn)
        rw [norm_sub_rev x₁ x₁']
        exact (norm_traj_policy_sub_le_lambda hFeat hc₁ hρ₁ hℓ hℓ1 hK hK'
          (fun M hM ↦ hLam_om hM) x₀ (t + 1)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx₀ (by positivity))
            (norm_nonneg _))
      have hG_bd : ‖gradG_K A B C Q R φ K x₁'‖ ≤ L * (c * ρ ^ (t + 1) * D₀) :=
        (norm_gradG_K_le hCost hFeat hc₁ hc₂ hρ₁ hK_om hK hδ hD₀ hℓ (hrad hK'_om)).trans
          (mul_le_mul_of_nonneg_left ((traj_norm_le hFeat hc₁ hρ₁ hK'_om hℓ x₀ (t + 1)).trans
            (mul_le_mul_of_nonneg_left hx₀ (by positivity))) hL_nn)
      have hg_bd : ‖g x₀t‖ ≤ Real.sqrt 2 * (c * ρ ^ t * D₀) :=
        (hg_norm _).trans (mul_le_mul_of_nonneg_left
          ((traj_norm_le hFeat hc₁ hρ₁ hK_om hℓ x₀ t).trans
            (mul_le_mul_of_nonneg_left hx₀ (by positivity))) (Real.sqrt_nonneg _))
      have hg_diff : ‖g x₀t - g x₀t'‖ ≤ Real.sqrt 2 *
          ((Real.sqrt 2 * c ^ 2 * Γ / (1 - ρ)) * ρ ^ t * D₀ * ‖K' - K‖) := by
        refine (hg_lip _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        rw [norm_sub_rev x₀t x₀t']
        exact (norm_traj_policy_sub_le_lambda hFeat hc₁ hρ₁ hℓ hℓ1 hK hK'
          (fun M hM ↦ hLam_om hM) x₀ t).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx₀ (by positivity))
            (norm_nonneg _))
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc ‖dterm t‖
          ≤ ‖gradG_K A B C Q R φ K x₁ - gradG_K A B C Q R φ K x₁'‖ * ‖g x₀t‖ +
              ‖gradG_K A B C Q R φ K x₁'‖ * ‖g x₀t - g x₀t'‖ :=
            norm_vecMulVec_sub_vecMulVec_le _ _ _ _
        _ ≤ (L * ((Real.sqrt 2 * c ^ 2 * Γ / (1 - ρ)) * ρ ^ (t + 1) * D₀ * ‖K' - K‖)) *
              (Real.sqrt 2 * (c * ρ ^ t * D₀)) +
            (L * (c * ρ ^ (t + 1) * D₀)) *
              (Real.sqrt 2 *
                ((Real.sqrt 2 * c ^ 2 * Γ / (1 - ρ)) * ρ ^ t * D₀ * ‖K' - K‖)) :=
            add_le_add
              (mul_le_mul hG_diff hg_bd (norm_nonneg _) (by positivity))
              (mul_le_mul hG_bd hg_diff (norm_nonneg _) (by positivity))
        _ = (Real.sqrt 2 * Real.sqrt 2) *
              (2 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖ * ρ ^ (2 * t + 1)) := by
            rw [show 2 * t + 1 = (t + 1) + t by omega, pow_add]; ring
        _ = (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) * ρ ^ (2 * t + 1) := by
            rw [hsq2]; ring
    have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
    have hgeom : Summable (fun t : ℕ ↦
        (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) * ρ ^ (2 * t + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
        (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖ * ρ)).congr
        fun t ↦ by rw [pow_add, pow_one, ← pow_mul, mul_comm 2 t]; ring
    have hs_norm : Summable (fun t : ℕ ↦ ‖dterm t‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
    calc ‖∑' t : ℕ, dterm t‖ ≤ ∑' t : ℕ, ‖dterm t‖ := norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' t : ℕ, (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) *
            ρ ^ (2 * t + 1) := hs_norm.tsum_le_tsum hterm_le hgeom
      _ = (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) *
            ∑' t : ℕ, ρ ^ (2 * t + 1) := tsum_mul_left
      _ ≤ (4 * L * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) * ‖K' - K‖) * (1 / (2 * (1 - ρ))) :=
          mul_le_mul_of_nonneg_left (tsum_geom_odd_le' hρ_pos hρ_lt1) (by positivity)
      _ = Bnd := by
          dsimp [Bnd, L, ρ, c]; rw [C_2_def, C_1_def]
          have h1mρ' : 1 - (ρ₁ + 1) / 2 ≠ 0 := by linarith [hρ₁.2]
          field_simp [h1mρ']
  calc ‖∫ x₀, ((∑' t : ℕ, Matrix.vecMulVec
          (gradG_K A B C Q R φ K (traj A B C φ K x₀ (t + 1))).ofLp
          (g (traj A B C φ K x₀ t)).ofLp) -
        ∑' t : ℕ, Matrix.vecMulVec
          (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
          (g (traj A B C φ K' x₀ t)).ofLp) ∂μ₀‖
      ≤ ∫ x₀, ‖(∑' t : ℕ, Matrix.vecMulVec
          (gradG_K A B C Q R φ K (traj A B C φ K x₀ (t + 1))).ofLp
          (g (traj A B C φ K x₀ t)).ofLp) -
        ∑' t : ℕ, Matrix.vecMulVec
          (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
          (g (traj A B C φ K' x₀ t)).ofLp‖ ∂μ₀ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : EuclideanSpace ℝ (Fin n), Bnd ∂μ₀ :=
        integral_mono_ae (hint_K.sub hint_K').norm (integrable_const _)
          (hae.mono fun x₀ hx₀ ↦ hpt x₀ hx₀)
    _ = Bnd := by simp

end

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-- Residual-gradient feature cross-moment Lipschitz bound
`‖SigmaGPsi ... K K - SigmaGPsi ... K K'‖_F ≤ C_2 * ‖K' - K‖_F`
(`arxiv.tex:1148, 1170-1181`). -/
theorem norm_SigmaGPsi_sub_le {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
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
      C_2 c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' * ‖K' - K‖ := by
  have hℓ1 : ℓ ≤ 1 := by
    have h12 : 1 ≤ c₁ * c₂ := by nlinarith
    have hle : ℓ ≤ c₁ * c₂ * ℓ := le_mul_of_one_le_left hFeat.pos_lip.le h12
    linarith [hρ₁.1]
  have hsq : Real.sqrt (1 + ℓ ^ 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by nlinarith [hFeat.pos_lip.le])
  rw [SigmaGPsi_eq_integral', SigmaGPsi_eq_integral']
  exact norm_tsum_gradG_vecMulVec_sub_le hCost hFeat hμ₀ hc₁ hc₂ hρ₁ hℓ hδ hLam_om hK hK'
    (psi φ) (continuous_psi hFeat.continuous)
    (fun x ↦ (norm_psi_le hFeat x).trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)))
    (fun x y ↦ (lip_psi hFeat.lip x y).trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)))

end

/-- Symmetric form of `norm_SigmaGPsi_sub_le`. -/
theorem norm_SigmaGPsi_sub_symm_le {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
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
    ‖SigmaGPsi μ₀ A B C Q R φ K K' - SigmaGPsi μ₀ A B C Q R φ K K‖ ≤
      C_2 c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' * ‖K' - K‖ := by
  rw [norm_sub_rev]
  exact norm_SigmaGPsi_sub_le hCost hFeat hμ₀ hc₁ hc₂ hρ₁ hℓ hδ hLam_om hK hK'

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-- State-only residual-gradient moment Lipschitz bound (`\label{eq:C1,C2,CE}`,
`arxiv.tex:1148`): `‖SigmaGx ... K K - SigmaGx ... K K'‖_F ≤ C_2 * ‖K' - K‖_F`. -/
theorem norm_SigmaGx_sub_le {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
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
    ‖SigmaGx μ₀ A B C Q R φ K K - SigmaGx μ₀ A B C Q R φ K K'‖ ≤
      C_2 c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' * ‖K' - K‖ := by
  have h1s : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  rw [SigmaGx_eq_integral', SigmaGx_eq_integral']
  exact norm_tsum_gradG_vecMulVec_sub_le hCost hFeat hμ₀ hc₁ hc₂ hρ₁ hℓ hδ hLam_om hK hK'
    id continuous_id
    (fun x ↦ (le_mul_of_one_le_left (norm_nonneg x) h1s))
    (fun x y ↦ (le_mul_of_one_le_left (norm_nonneg (x - y)) h1s))

end

end Papers.arxiv_2303_08431

end
end
