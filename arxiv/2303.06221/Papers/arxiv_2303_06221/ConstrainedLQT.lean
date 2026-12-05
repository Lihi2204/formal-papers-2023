module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06221.ProblemFormulation
public import Mathlib.Analysis.ODE.Gronwall

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Affine Feedback Policy Sensitivity for Saturated LQT Control

Formalization in Lean with standard axioms of Section III.A Proposition 2 of Sunbochen Tang and
Anuradha M. Annaswamy, *Indirect Adaptive Optimal Control in the Presence of Input Saturation*,
`arXiv:2303.06221`:

1. **Affine feedback policy sensitivity (`policyEval_sensitivity_bounds`,
   `printedProp2_not_quadratic_fin1`, `lqtCost_sub_quadValue_le_sq_of_gain_bound`,
   `quadValue_sub_quadValue_uc_le_sq`)**:
   - Grönwall perturbation bounds showing `O(δ)` sensitivity of `(S₂, S₁, S₀)` and `quadValue`
     for general affine feedback policies within `δ ∈ [0, 1]`.
   - Explicit `Fin 1` counterexample (`printedProp2_not_quadratic_fin1`) demonstrating that
     `O(δ ^ 2)` does not hold around arbitrary non-optimal policies (`|ΔV| = 2 δ + δ ^ 2`).
   - Sharp `O(δ ^ 2)` cost-gap bound (`lqtCost_sub_quadValue_le_sq_of_gain_bound`) when the
     affine policy approximates the unconstrained optimal LQT feedback gains `(ucGainK1, ucGainK0)`.
   - Trajectory-free quadratic value sensitivity (`quadValue_sub_quadValue_uc_le_sq`) constructing
     the closed-loop Carathéodory trajectory and bounding `|V_hat(x₀, τ₀) - V_uc(x₀, τ₀)|` on
     bounded initial-state sets `‖x₀‖ ≤ M_x0`.

## Main declarations

- `Papers.arxiv_2303_06221.policyEval_sensitivity_bounds`,
  `Papers.arxiv_2303_06221.printedProp2_not_quadratic_fin1`,
  `Papers.arxiv_2303_06221.lqtCost_sub_quadValue_le_sq_of_gain_bound`,
  `Papers.arxiv_2303_06221.quadValue_sub_quadValue_uc_le_sq`.

## Source correspondence

Anchored to `main.tex`:
- `\label{prop: dist_LQ_HJB}` (lines 179–185): `policyEval_sensitivity_bounds`,
  `printedProp2_not_quadratic_fin1`, `lqtCost_sub_quadValue_le_sq_of_gain_bound`,
  `quadValue_sub_quadValue_uc_le_sq`.

## Formalization notes

Proposition 2 (`\label{prop: dist_LQ_HJB}`, lines 179–185) asserts `O(δ ^ 2)` value sensitivity
around arbitrary affine feedback laws, which fails in general (`printedProp2_not_quadratic_fin1`
shows `|ΔV| = 2 δ + δ ^ 2`); `policyEval_sensitivity_bounds` proves the general `O(δ)` bound, and
`lqtCost_sub_quadValue_le_sq_of_gain_bound` / `quadValue_sub_quadValue_uc_le_sq` establish the
sharp `O(δ ^ 2)` bound around the unconstrained optimal LQT policy.
-/

public section

open Filter MeasureTheory Matrix Set
open scoped InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2303_06221

/-! ### Private matrix and backward-Grönwall helpers -/

section Helpers

private lemma toEuclideanLin_add_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  simp [Matrix.toEuclideanLin, map_add]

private lemma toEuclideanLin_sub_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  simp [Matrix.toEuclideanLin, map_sub]

private lemma matCLM_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matCLM (A + B) = matCLM A + matCLM B := by
  ext v i; simp [matCLM_apply, Matrix.toLpLin_apply]

private lemma matCLM_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matCLM (A - B) = matCLM A - matCLM B := by
  ext v i; simp [matCLM_apply, Matrix.toLpLin_apply]

private lemma matCLM_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matCLM (-A) = -matCLM A := by
  ext v i; simp [matCLM_apply, Matrix.toLpLin_apply]

private lemma norm_matCLM_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ‖matCLM (A + B)‖ ≤ ‖matCLM A‖ + ‖matCLM B‖ := by
  rw [matCLM_add]; exact norm_add_le _ _

private lemma norm_matCLM_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ‖matCLM (A - B)‖ ≤ ‖matCLM A‖ + ‖matCLM B‖ := by
  rw [matCLM_sub]; exact norm_sub_le _ _

private lemma norm_matCLM_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖matCLM (-A)‖ = ‖matCLM A‖ := by
  rw [matCLM_neg, norm_neg]

private lemma norm_matCLM_mul3_le {k l m n : ℕ} (A : Matrix (Fin k) (Fin l) ℝ)
    (B : Matrix (Fin l) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    ‖matCLM (A * B * C)‖ ≤ ‖matCLM A‖ * ‖matCLM B‖ * ‖matCLM C‖ :=
  (norm_matCLM_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_matCLM_mul_le _ _) (norm_nonneg _))

private lemma norm_toEuclideanLin_mul_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(A * B).toEuclideanLin v‖ ≤ ‖matCLM A‖ * ‖matCLM B‖ * ‖v‖ :=
  (norm_toEuclideanLin_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_matCLM_mul_le _ _) (norm_nonneg _))

private lemma weightedNormSq_le_opNorm_mul_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Optimization.weightedNormSq A v ≤ ‖matCLM A‖ * ‖v‖ ^ 2 := by
  rw [Optimization.weightedNormSq_def]
  calc ⟪v, A.toEuclideanLin v⟫_ℝ
      ≤ ‖v‖ * ‖A.toEuclideanLin v‖ := real_inner_le_norm v _
    _ ≤ ‖v‖ * (‖matCLM A‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A v) (norm_nonneg v)
    _ = ‖matCLM A‖ * ‖v‖ ^ 2 := by ring

private lemma gronwallBound_zero_factor (K ε T : ℝ) :
    gronwallBound 0 K ε T = ε * gronwallBound 0 K 1 T := by
  by_cases hK : K = 0
  · simp [gronwallBound_K0, hK]
  · simp only [gronwallBound_of_K_ne_0 hK, zero_mul, zero_add]; ring

private lemma gronwallBound_zero_one_nonneg {K T : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T) :
    0 ≤ gronwallBound 0 K 1 T := by
  calc (0 : ℝ) = gronwallBound 0 K 1 0 := (gronwallBound_x0 0 K 1).symm
    _ ≤ gronwallBound 0 K 1 T := gronwallBound_mono le_rfl zero_le_one hK hT

private lemma norm_le_of_backward_deriv_le {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g dg : ℝ → E} {t₀ t₁ K ε : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hg_t1 : g t₁ = 0)
    (hg_deriv : ∀ τ ∈ Icc t₀ t₁, HasDerivAt g (dg τ) τ)
    (hbound : ∀ τ ∈ Icc t₀ t₁, ‖dg τ‖ ≤ K * ‖g τ‖ + ε) :
    ∀ τ ∈ Icc t₀ t₁, ‖g τ‖ ≤ ε * gronwallBound 0 K 1 (t₁ - t₀) := by
  let f : ℝ → E := fun s ↦ g (t₁ - s)
  let f' : ℝ → E := fun s ↦ -dg (t₁ - s)
  have hf_deriv : ∀ s ∈ Icc 0 (t₁ - t₀), HasDerivAt f (f' s) s := by
    intro s hs
    have hτ : t₁ - s ∈ Icc t₀ t₁ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hsub : HasDerivAt (fun r : ℝ ↦ t₁ - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t₁
    have hcomp := (hg_deriv (t₁ - s) hτ).hasFDerivAt.comp_hasDerivAt s hsub
    simpa [f, f', Function.comp_def] using hcomp
  have hf_cont : ContinuousOn f (Icc 0 (t₁ - t₀)) :=
    fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt
  have hgron : ∀ s ∈ Icc 0 (t₁ - t₀), ‖f s‖ ≤ gronwallBound 0 K ε (s - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le hf_cont
      (fun s hs ↦ (hf_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (by simp [f, hg_t1]) ?_
    intro s hs
    have hτ : t₁ - s ∈ Icc t₀ t₁ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [f, f'] using hbound (t₁ - s) hτ
  intro τ hτ
  have hs : t₁ - τ ∈ Icc 0 (t₁ - t₀) := ⟨sub_nonneg.mpr hτ.2, sub_le_sub_left hτ.1 t₁⟩
  calc ‖g τ‖ = ‖f (t₁ - τ)‖ := by simp [f]
    _ ≤ gronwallBound 0 K ε ((t₁ - τ) - 0) := hgron (t₁ - τ) hs
    _ ≤ gronwallBound 0 K ε (t₁ - t₀) :=
        gronwallBound_mono le_rfl hε hK (by linarith [hτ.1])
    _ = ε * gronwallBound 0 K 1 (t₁ - t₀) := gronwallBound_zero_factor K ε (t₁ - t₀)

private lemma matCLM_eq_sum_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matCLM A = ∑ i : Fin m, ∑ j : Fin n, A i j • matCLM (Matrix.single i j 1) := by
  ext v i
  simp [matCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.single_apply,
    sum_apply, ite_and, Finset.sum_ite_eq]

private lemma hasDerivAt_matCLM_comp {m n : ℕ} {M dM : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {τ : ℝ} (hM : HasDerivAt M (dM τ) τ) :
    HasDerivAt (fun s ↦ matCLM (M s)) (matCLM (dM τ)) τ := by
  have hd : HasDerivAt
      (fun s ↦ ∑ i : Fin m, ∑ j : Fin n, M s i j • matCLM (Matrix.single i j 1))
      (∑ i : Fin m, ∑ j : Fin n, dM τ i j • matCLM (Matrix.single i j 1)) τ := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    have hi := hasDerivAt_pi.mp hM i
    exact (hasDerivAt_pi.mp hi j).smul_const (matCLM (Matrix.single i j (1 : ℝ)))
  simpa only [← matCLM_eq_sum_single] using hd

private lemma norm_matCLM_mul2_bound {l m n : ℕ} {A : Matrix (Fin l) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin n) ℝ} {a b : ℝ} (ha : ‖matCLM A‖ ≤ a) (hb : ‖matCLM B‖ ≤ b) :
    ‖matCLM (A * B)‖ ≤ a * b :=
  (norm_matCLM_mul_le A B).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private lemma norm_matCLM_mul3_bound {k l m n : ℕ} {A : Matrix (Fin k) (Fin l) ℝ}
    {R : Matrix (Fin l) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ} {a c : ℝ}
    (ha : ‖matCLM A‖ ≤ a) (hc : ‖matCLM C‖ ≤ c) :
    ‖matCLM (A * R * C)‖ ≤ a * ‖matCLM R‖ * c :=
  (norm_matCLM_mul3_le A R C).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) hc (norm_nonneg _)
      (mul_nonneg ((norm_nonneg (matCLM A)).trans ha) (norm_nonneg (matCLM R))))

private lemma policyEvalS2RHS_sub_bound {n_x n_u : ℕ}
    {Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {K₁_1 K₁_2 : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {S₂_1 S₂_2 : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} {M_K1 M_S2 δ τ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hK₁₂ : ‖matCLM (K₁_2 τ)‖ ≤ M_K1) (hS₂₂ : ‖matCLM (S₂_2 τ)‖ ≤ M_S2)
    (hΔK₁ : ‖matCLM (K₁_1 τ - K₁_2 τ)‖ ≤ δ) :
    ‖matCLM (policyEvalS2RHS Q R A_p B_p lam K₁_1 S₂_1 τ -
      policyEvalS2RHS Q R A_p B_p lam K₁_2 S₂_2 τ)‖ ≤
      (2 * (‖matCLM A_p‖ + ‖matCLM (effInputMatrix B_p lam)‖ * M_K1 +
        ‖matCLM (effInputMatrix B_p lam)‖)) * ‖matCLM (S₂_1 τ - S₂_2 τ)‖ +
        (2 * M_S2 * ‖matCLM (effInputMatrix B_p lam)‖ + 2 * ‖matCLM R‖ * M_K1 + ‖matCLM R‖) *
          (δ + δ ^ 2) := by
  set B_eff := effInputMatrix B_p lam
  set ΔS₂ := S₂_1 τ - S₂_2 τ
  set ΔK₁ := K₁_1 τ - K₁_2 τ
  set Acl₁ := closedLoopMatrix A_p B_p lam K₁_1 τ
  set Acl₂ := closedLoopMatrix A_p B_p lam K₁_2 τ
  have hA1 : Acl₁ = Acl₂ + B_eff * ΔK₁ := by
    simp only [Acl₁, Acl₂, closedLoopMatrix_def, B_eff, ΔK₁, Matrix.mul_sub]; abel
  have hquad_id :
      policyEvalS2RHS Q R A_p B_p lam K₁_1 S₂_1 τ - policyEvalS2RHS Q R A_p B_p lam K₁_2 S₂_2 τ =
        -(ΔS₂ * Acl₁ + S₂_2 τ * (B_eff * ΔK₁)) -
          (Acl₁ᵀ * ΔS₂ᵀ + (B_eff * ΔK₁)ᵀ * (S₂_2 τ)ᵀ) -
          (ΔK₁ᵀ * R * K₁_2 τ + (K₁_2 τ)ᵀ * R * ΔK₁ + ΔK₁ᵀ * R * ΔK₁) := by
    simp only [policyEvalS2RHS_def]
    have hS1 : S₂_1 τ = ΔS₂ + S₂_2 τ := by simp [ΔS₂]
    have hK1 : K₁_1 τ = ΔK₁ + K₁_2 τ := by simp [ΔK₁]
    have h1 : S₂_1 τ * Acl₁ - S₂_2 τ * Acl₂ = ΔS₂ * Acl₁ + S₂_2 τ * (B_eff * ΔK₁) := by
      calc S₂_1 τ * Acl₁ - S₂_2 τ * Acl₂
          = (ΔS₂ + S₂_2 τ) * Acl₁ - S₂_2 τ * Acl₂ := by rw [hS1]
        _ = ΔS₂ * Acl₁ + S₂_2 τ * (Acl₁ - Acl₂) := by
            rw [Matrix.add_mul, Matrix.mul_sub]; abel
        _ = ΔS₂ * Acl₁ + S₂_2 τ * (B_eff * ΔK₁) := by rw [hA1, add_sub_cancel_left]
    have h2 : Acl₁ᵀ * (S₂_1 τ)ᵀ - Acl₂ᵀ * (S₂_2 τ)ᵀ =
        Acl₁ᵀ * ΔS₂ᵀ + (B_eff * ΔK₁)ᵀ * (S₂_2 τ)ᵀ := by
      calc Acl₁ᵀ * (S₂_1 τ)ᵀ - Acl₂ᵀ * (S₂_2 τ)ᵀ
          = Acl₁ᵀ * (ΔS₂ + S₂_2 τ)ᵀ - Acl₂ᵀ * (S₂_2 τ)ᵀ := by rw [hS1]
        _ = Acl₁ᵀ * ΔS₂ᵀ + Acl₁ᵀ * (S₂_2 τ)ᵀ - Acl₂ᵀ * (S₂_2 τ)ᵀ := by
            rw [Matrix.transpose_add, Matrix.mul_add]
        _ = Acl₁ᵀ * ΔS₂ᵀ + (Acl₂ + B_eff * ΔK₁)ᵀ * (S₂_2 τ)ᵀ - Acl₂ᵀ * (S₂_2 τ)ᵀ := by
            rw [hA1]
        _ = Acl₁ᵀ * ΔS₂ᵀ + (B_eff * ΔK₁)ᵀ * (S₂_2 τ)ᵀ := by
            rw [Matrix.transpose_add, Matrix.add_mul]; abel
    have h3 : (K₁_1 τ)ᵀ * R * K₁_1 τ - (K₁_2 τ)ᵀ * R * K₁_2 τ =
        ΔK₁ᵀ * R * K₁_2 τ + (K₁_2 τ)ᵀ * R * ΔK₁ + ΔK₁ᵀ * R * ΔK₁ := by
      calc (K₁_1 τ)ᵀ * R * K₁_1 τ - (K₁_2 τ)ᵀ * R * K₁_2 τ
          = (ΔK₁ + K₁_2 τ)ᵀ * R * (ΔK₁ + K₁_2 τ) - (K₁_2 τ)ᵀ * R * K₁_2 τ := by rw [hK1]
        _ = ΔK₁ᵀ * R * K₁_2 τ + (K₁_2 τ)ᵀ * R * ΔK₁ + ΔK₁ᵀ * R * ΔK₁ := by
            rw [Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
              Matrix.mul_add]
            abel
    calc -Q - S₂_1 τ * Acl₁ - Acl₁ᵀ * (S₂_1 τ)ᵀ - (K₁_1 τ)ᵀ * R * K₁_1 τ -
          (-Q - S₂_2 τ * Acl₂ - Acl₂ᵀ * (S₂_2 τ)ᵀ - (K₁_2 τ)ᵀ * R * K₁_2 τ)
        = -(S₂_1 τ * Acl₁ - S₂_2 τ * Acl₂) - (Acl₁ᵀ * (S₂_1 τ)ᵀ - Acl₂ᵀ * (S₂_2 τ)ᵀ) -
            ((K₁_1 τ)ᵀ * R * K₁_1 τ - (K₁_2 τ)ᵀ * R * K₁_2 τ) := by abel
      _ = _ := by rw [h1, h2, h3]
  have hAcl₂ : ‖matCLM Acl₂‖ ≤ ‖matCLM A_p‖ + ‖matCLM B_eff‖ * ‖matCLM (K₁_2 τ)‖ := by
    have hdef : Acl₂ = A_p + B_eff * K₁_2 τ := closedLoopMatrix_def A_p B_p lam K₁_2 τ
    rw [hdef]
    exact (norm_matCLM_add_le A_p (B_eff * K₁_2 τ)).trans
      (add_le_add_right (norm_matCLM_mul_le B_eff (K₁_2 τ)) ‖matCLM A_p‖)
  have hAcl₁ : ‖matCLM Acl₁‖ ≤
      ‖matCLM A_p‖ + ‖matCLM B_eff‖ * ‖matCLM (K₁_2 τ)‖ + ‖matCLM B_eff‖ * ‖matCLM ΔK₁‖ := by
    rw [hA1]; linarith [norm_matCLM_add_le Acl₂ (B_eff * ΔK₁), norm_matCLM_mul_le B_eff ΔK₁]
  have hAcl₁_ub : ‖matCLM Acl₁‖ ≤ ‖matCLM A_p‖ + ‖matCLM B_eff‖ * M_K1 + ‖matCLM B_eff‖ := by
    have : ‖matCLM B_eff‖ * ‖matCLM (K₁_2 τ)‖ ≤ ‖matCLM B_eff‖ * M_K1 :=
      mul_le_mul_of_nonneg_left hK₁₂ (norm_nonneg _)
    have : ‖matCLM B_eff‖ * ‖matCLM ΔK₁‖ ≤ ‖matCLM B_eff‖ * 1 :=
      mul_le_mul_of_nonneg_left (hΔK₁.trans hδ₁) (norm_nonneg _)
    linarith
  have hBΔ : ‖matCLM (B_eff * ΔK₁)‖ ≤ ‖matCLM B_eff‖ * δ :=
    norm_matCLM_mul2_bound le_rfl hΔK₁
  have hb1 : ‖matCLM (ΔS₂ * Acl₁ + S₂_2 τ * (B_eff * ΔK₁))‖ ≤
      (‖matCLM A_p‖ + ‖matCLM B_eff‖ * M_K1 + ‖matCLM B_eff‖) * ‖matCLM ΔS₂‖ +
        M_S2 * ‖matCLM B_eff‖ * δ := by
    have ha := norm_matCLM_mul2_bound (le_rfl : ‖matCLM ΔS₂‖ ≤ _) hAcl₁_ub
    have hb := norm_matCLM_mul2_bound hS₂₂ hBΔ
    linarith [norm_matCLM_add_le (ΔS₂ * Acl₁) (S₂_2 τ * (B_eff * ΔK₁)),
      mul_comm ‖matCLM ΔS₂‖ (‖matCLM A_p‖ + ‖matCLM B_eff‖ * M_K1 + ‖matCLM B_eff‖),
      mul_assoc M_S2 ‖matCLM B_eff‖ δ]
  have hb2 : ‖matCLM (Acl₁ᵀ * ΔS₂ᵀ + (B_eff * ΔK₁)ᵀ * (S₂_2 τ)ᵀ)‖ ≤
      (‖matCLM A_p‖ + ‖matCLM B_eff‖ * M_K1 + ‖matCLM B_eff‖) * ‖matCLM ΔS₂‖ +
        M_S2 * ‖matCLM B_eff‖ * δ := by
    have ha := norm_matCLM_mul2_bound
      ((norm_matCLM_transpose Acl₁).le.trans hAcl₁_ub) (norm_matCLM_transpose ΔS₂).le
    have hb := norm_matCLM_mul2_bound
      ((norm_matCLM_transpose (B_eff * ΔK₁)).le.trans hBΔ)
      ((norm_matCLM_transpose (S₂_2 τ)).le.trans hS₂₂)
    linarith [norm_matCLM_add_le (Acl₁ᵀ * ΔS₂ᵀ) ((B_eff * ΔK₁)ᵀ * (S₂_2 τ)ᵀ),
      mul_comm (‖matCLM B_eff‖ * δ) M_S2, mul_assoc M_S2 ‖matCLM B_eff‖ δ]
  have hb3 : ‖matCLM (ΔK₁ᵀ * R * K₁_2 τ + (K₁_2 τ)ᵀ * R * ΔK₁ + ΔK₁ᵀ * R * ΔK₁)‖ ≤
      2 * ‖matCLM R‖ * M_K1 * δ + ‖matCLM R‖ * δ ^ 2 := by
    have ha := norm_matCLM_mul3_bound (R := R) ((norm_matCLM_transpose ΔK₁).le.trans hΔK₁) hK₁₂
    have hb := norm_matCLM_mul3_bound (R := R) ((norm_matCLM_transpose (K₁_2 τ)).le.trans hK₁₂) hΔK₁
    have hc := norm_matCLM_mul3_bound (R := R) ((norm_matCLM_transpose ΔK₁).le.trans hΔK₁) hΔK₁
    linarith [norm_matCLM_add_le (ΔK₁ᵀ * R * K₁_2 τ + (K₁_2 τ)ᵀ * R * ΔK₁) (ΔK₁ᵀ * R * ΔK₁),
      norm_matCLM_add_le (ΔK₁ᵀ * R * K₁_2 τ) ((K₁_2 τ)ᵀ * R * ΔK₁),
      show δ * ‖matCLM R‖ * M_K1 + M_K1 * ‖matCLM R‖ * δ + δ * ‖matCLM R‖ * δ =
        2 * ‖matCLM R‖ * M_K1 * δ + ‖matCLM R‖ * δ ^ 2 by ring]
  rw [hquad_id]
  have hsub := norm_matCLM_sub_le
    (-(ΔS₂ * Acl₁ + S₂_2 τ * (B_eff * ΔK₁)) - (Acl₁ᵀ * ΔS₂ᵀ + (B_eff * ΔK₁)ᵀ * (S₂_2 τ)ᵀ))
    (ΔK₁ᵀ * R * K₁_2 τ + (K₁_2 τ)ᵀ * R * ΔK₁ + ΔK₁ᵀ * R * ΔK₁)
  have hsub2 := norm_matCLM_sub_le
    (-(ΔS₂ * Acl₁ + S₂_2 τ * (B_eff * ΔK₁))) (Acl₁ᵀ * ΔS₂ᵀ + (B_eff * ΔK₁)ᵀ * (S₂_2 τ)ᵀ)
  rw [norm_matCLM_neg] at hsub2
  have hMK1 : 0 ≤ M_K1 := (norm_nonneg _).trans hK₁₂
  have hMS2 : 0 ≤ M_S2 := (norm_nonneg _).trans hS₂₂
  have h1_nn : 0 ≤ 2 * M_S2 * ‖matCLM B_eff‖ + 2 * ‖matCLM R‖ * M_K1 := by positivity
  have h2_nn : 0 ≤ ‖matCLM R‖ := norm_nonneg _
  have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
  nlinarith

private lemma policyEvalS1RHS_sub_bound {n_x n_u : ℕ}
    {Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {K₁_1 K₁_2 : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {K₀_1 K₀_2 : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {S₂_1 S₂_2 : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ}
    {S₁_1 S₁_2 : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {M_K1 M_K0 M_S2 M_S1 C₂ δ τ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC₂ : 0 ≤ C₂)
    (hK₁₂ : ‖matCLM (K₁_2 τ)‖ ≤ M_K1) (hK₀₂ : ‖K₀_2 τ‖ ≤ M_K0)
    (hS₂₂ : ‖matCLM (S₂_2 τ)‖ ≤ M_S2) (hS₁₂ : ‖S₁_2 τ‖ ≤ M_S1)
    (hΔK₁ : ‖matCLM (K₁_1 τ - K₁_2 τ)‖ ≤ δ) (hΔK₀ : ‖K₀_1 τ - K₀_2 τ‖ ≤ δ)
    (hΔS₂ : ‖matCLM (S₂_1 τ - S₂_2 τ)‖ ≤ C₂ * (δ + δ ^ 2)) :
    ‖policyEvalS1RHS Q R A_p B_p lam x_d K₁_1 K₀_1 S₂_1 S₁_1 τ -
      policyEvalS1RHS Q R A_p B_p lam x_d K₁_2 K₀_2 S₂_2 S₁_2 τ‖ ≤
      (‖matCLM A_p‖ + ‖matCLM (effInputMatrix B_p lam)‖ * M_K1 +
        ‖matCLM (effInputMatrix B_p lam)‖) * ‖S₁_1 τ - S₁_2 τ‖ +
        (C₂ * ‖matCLM (effInputMatrix B_p lam)‖ * (M_K0 + 1) +
          M_S2 * ‖matCLM (effInputMatrix B_p lam)‖ +
          ‖matCLM (effInputMatrix B_p lam)‖ * M_S1 + ‖matCLM R‖ * (M_K0 + M_K1 + 1)) *
          (δ + δ ^ 2 + δ ^ 3) := by
  set B_eff := effInputMatrix B_p lam
  set ΔS₂ := S₂_1 τ - S₂_2 τ
  set ΔS₁ := S₁_1 τ - S₁_2 τ
  set ΔK₁ := K₁_1 τ - K₁_2 τ
  set ΔK₀ := K₀_1 τ - K₀_2 τ
  set Acl₁ := closedLoopMatrix A_p B_p lam K₁_1 τ
  set Acl₂ := closedLoopMatrix A_p B_p lam K₁_2 τ
  have hA1 : Acl₁ = Acl₂ + B_eff * ΔK₁ := by
    simp only [Acl₁, Acl₂, closedLoopMatrix_def, B_eff, ΔK₁, Matrix.mul_sub]; abel
  have hAcl₁ : ‖matCLM Acl₁‖ ≤
      ‖matCLM A_p‖ + ‖matCLM B_eff‖ * ‖matCLM (K₁_2 τ)‖ + ‖matCLM B_eff‖ * ‖matCLM ΔK₁‖ := by
    have hsplit : Acl₁ = A_p + B_eff * K₁_2 τ + B_eff * ΔK₁ := by
      simp only [Acl₁, closedLoopMatrix_def, B_eff, ΔK₁, Matrix.mul_sub]; abel
    rw [hsplit]; linarith [norm_matCLM_add_le (A_p + B_eff * K₁_2 τ) (B_eff * ΔK₁),
      norm_matCLM_add_le A_p (B_eff * K₁_2 τ), norm_matCLM_mul_le B_eff (K₁_2 τ),
      norm_matCLM_mul_le B_eff ΔK₁]
  have hdiff :
      policyEvalS1RHS Q R A_p B_p lam x_d K₁_1 K₀_1 S₂_1 S₁_1 τ -
        policyEvalS1RHS Q R A_p B_p lam x_d K₁_2 K₀_2 S₂_2 S₁_2 τ =
        -((ΔS₂ * B_eff).toEuclideanLin (K₀_1 τ) + (S₂_2 τ * B_eff).toEuclideanLin ΔK₀ +
          Acl₁ᵀ.toEuclideanLin ΔS₁ + (B_eff * ΔK₁)ᵀ.toEuclideanLin (S₁_2 τ) +
          (ΔK₁ᵀ * R).toEuclideanLin (K₀_2 τ) + ((K₁_2 τ)ᵀ * R).toEuclideanLin ΔK₀ +
          (ΔK₁ᵀ * R).toEuclideanLin ΔK₀) := by
    simp only [policyEvalS1RHS_def]
    have hS2 : S₂_1 τ = ΔS₂ + S₂_2 τ := by simp [ΔS₂]
    have hS1 : S₁_1 τ = ΔS₁ + S₁_2 τ := by simp [ΔS₁]
    have hK1 : K₁_1 τ = ΔK₁ + K₁_2 τ := by simp [ΔK₁]
    have hK0 : K₀_1 τ = ΔK₀ + K₀_2 τ := by simp [ΔK₀]
    change Q.toEuclideanLin (x_d τ) -
      ((S₂_1 τ * B_eff).toEuclideanLin (K₀_1 τ) + Acl₁ᵀ.toEuclideanLin (S₁_1 τ) +
        ((K₁_1 τ)ᵀ * R).toEuclideanLin (K₀_1 τ)) -
      (Q.toEuclideanLin (x_d τ) -
        ((S₂_2 τ * B_eff).toEuclideanLin (K₀_2 τ) + Acl₂ᵀ.toEuclideanLin (S₁_2 τ) +
          ((K₁_2 τ)ᵀ * R).toEuclideanLin (K₀_2 τ))) = _
    rw [hS2, Matrix.add_mul, toEuclideanLin_add_apply, hK0, map_add, map_add, hS1, map_add]
    nth_rw 2 [hA1]
    rw [Matrix.transpose_add, toEuclideanLin_add_apply, hK1, Matrix.transpose_add,
      Matrix.add_mul, toEuclideanLin_add_apply, map_add, map_add]
    abel
  have hK₀₁ : ‖K₀_1 τ‖ ≤ ‖K₀_2 τ‖ + ‖ΔK₀‖ := by
    have hsplit : K₀_1 τ = K₀_2 τ + ΔK₀ := by simp [ΔK₀]
    rw [hsplit]; exact norm_add_le _ _
  have ht1 := norm_toEuclideanLin_mul_le ΔS₂ B_eff (K₀_1 τ)
  have ht2 := norm_toEuclideanLin_mul_le (S₂_2 τ) B_eff ΔK₀
  have ht3 := norm_toEuclideanLin_le Acl₁ᵀ ΔS₁
  have ht4 := norm_toEuclideanLin_le (B_eff * ΔK₁)ᵀ (S₁_2 τ)
  have ht5 := norm_toEuclideanLin_mul_le ΔK₁ᵀ R (K₀_2 τ)
  have ht6 := norm_toEuclideanLin_mul_le (K₁_2 τ)ᵀ R ΔK₀
  have ht7 := norm_toEuclideanLin_mul_le ΔK₁ᵀ R ΔK₀
  have hBΔ := norm_matCLM_mul_le B_eff ΔK₁
  simp only [norm_matCLM_transpose] at ht3 ht4 ht5 ht6 ht7
  have hht4 : ‖(B_eff * ΔK₁)ᵀ.toEuclideanLin (S₁_2 τ)‖ ≤ ‖matCLM B_eff‖ * ‖matCLM ΔK₁‖ * ‖S₁_2 τ‖ :=
    ht4.trans (mul_le_mul_of_nonneg_right hBΔ (norm_nonneg _))
  rw [hdiff, norm_neg]
  have htri : ‖(ΔS₂ * B_eff).toEuclideanLin (K₀_1 τ) + (S₂_2 τ * B_eff).toEuclideanLin ΔK₀ +
      Acl₁ᵀ.toEuclideanLin ΔS₁ + (B_eff * ΔK₁)ᵀ.toEuclideanLin (S₁_2 τ) +
      (ΔK₁ᵀ * R).toEuclideanLin (K₀_2 τ) + ((K₁_2 τ)ᵀ * R).toEuclideanLin ΔK₀ +
      (ΔK₁ᵀ * R).toEuclideanLin ΔK₀‖ ≤
      ‖(ΔS₂ * B_eff).toEuclideanLin (K₀_1 τ)‖ + ‖(S₂_2 τ * B_eff).toEuclideanLin ΔK₀‖ +
        ‖Acl₁ᵀ.toEuclideanLin ΔS₁‖ + ‖(B_eff * ΔK₁)ᵀ.toEuclideanLin (S₁_2 τ)‖ +
        ‖(ΔK₁ᵀ * R).toEuclideanLin (K₀_2 τ)‖ + ‖((K₁_2 τ)ᵀ * R).toEuclideanLin ΔK₀‖ +
        ‖(ΔK₁ᵀ * R).toEuclideanLin ΔK₀‖ := by
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left
      ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left
        ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _)) _)) _)
  have hMK1 : 0 ≤ M_K1 := (norm_nonneg _).trans hK₁₂
  have hMK0 : 0 ≤ M_K0 := (norm_nonneg _).trans hK₀₂
  have hMS2 : 0 ≤ M_S2 := (norm_nonneg _).trans hS₂₂
  have hMS1 : 0 ≤ M_S1 := (norm_nonneg _).trans hS₁₂
  have hK₀₁_ub : ‖K₀_1 τ‖ ≤ M_K0 + 1 := by linarith
  have hb_ht1 : ‖(ΔS₂ * B_eff).toEuclideanLin (K₀_1 τ)‖ ≤
      C₂ * ‖matCLM B_eff‖ * (M_K0 + 1) * (δ + δ ^ 2) := by
    calc ‖(ΔS₂ * B_eff).toEuclideanLin (K₀_1 τ)‖
        ≤ ‖matCLM ΔS₂‖ * ‖matCLM B_eff‖ * ‖K₀_1 τ‖ := ht1
      _ ≤ (C₂ * (δ + δ ^ 2)) * ‖matCLM B_eff‖ * (M_K0 + 1) := by
          refine mul_le_mul ?_ hK₀₁_ub (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hΔS₂ (norm_nonneg _)
      _ = C₂ * ‖matCLM B_eff‖ * (M_K0 + 1) * (δ + δ ^ 2) := by ring
  have hb_ht2 : ‖(S₂_2 τ * B_eff).toEuclideanLin ΔK₀‖ ≤ M_S2 * ‖matCLM B_eff‖ * δ := by
    calc ‖(S₂_2 τ * B_eff).toEuclideanLin ΔK₀‖
        ≤ ‖matCLM (S₂_2 τ)‖ * ‖matCLM B_eff‖ * ‖ΔK₀‖ := ht2
      _ ≤ M_S2 * ‖matCLM B_eff‖ * δ := by
          refine mul_le_mul ?_ hΔK₀ (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hS₂₂ (norm_nonneg _)
  have hb_ht3 : ‖Acl₁ᵀ.toEuclideanLin ΔS₁‖ ≤
      (‖matCLM A_p‖ + ‖matCLM B_eff‖ * M_K1 + ‖matCLM B_eff‖) * ‖ΔS₁‖ := by
    have hAcl₁_ub : ‖matCLM Acl₁‖ ≤ ‖matCLM A_p‖ + ‖matCLM B_eff‖ * M_K1 + ‖matCLM B_eff‖ := by
      have : ‖matCLM B_eff‖ * ‖matCLM (K₁_2 τ)‖ ≤ ‖matCLM B_eff‖ * M_K1 :=
        mul_le_mul_of_nonneg_left hK₁₂ (norm_nonneg _)
      have : ‖matCLM B_eff‖ * ‖matCLM ΔK₁‖ ≤ ‖matCLM B_eff‖ * 1 :=
        mul_le_mul_of_nonneg_left (hΔK₁.trans hδ₁) (norm_nonneg _)
      linarith
    exact ht3.trans (mul_le_mul_of_nonneg_right hAcl₁_ub (norm_nonneg _))
  have hb_ht4 : ‖(B_eff * ΔK₁)ᵀ.toEuclideanLin (S₁_2 τ)‖ ≤ ‖matCLM B_eff‖ * M_S1 * δ := by
    calc ‖(B_eff * ΔK₁)ᵀ.toEuclideanLin (S₁_2 τ)‖
        ≤ ‖matCLM B_eff‖ * ‖matCLM ΔK₁‖ * ‖S₁_2 τ‖ := hht4
      _ ≤ ‖matCLM B_eff‖ * δ * M_S1 := by
          refine mul_le_mul ?_ hS₁₂ (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hΔK₁ (norm_nonneg _)
      _ = ‖matCLM B_eff‖ * M_S1 * δ := by ring
  have hb_ht5 : ‖(ΔK₁ᵀ * R).toEuclideanLin (K₀_2 τ)‖ ≤ ‖matCLM R‖ * M_K0 * δ := by
    calc ‖(ΔK₁ᵀ * R).toEuclideanLin (K₀_2 τ)‖
        ≤ ‖matCLM ΔK₁‖ * ‖matCLM R‖ * ‖K₀_2 τ‖ := ht5
      _ ≤ δ * ‖matCLM R‖ * M_K0 := by
          refine mul_le_mul ?_ hK₀₂ (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hΔK₁ (norm_nonneg _)
      _ = ‖matCLM R‖ * M_K0 * δ := by ring
  have hb_ht6 : ‖((K₁_2 τ)ᵀ * R).toEuclideanLin ΔK₀‖ ≤ ‖matCLM R‖ * M_K1 * δ := by
    calc ‖((K₁_2 τ)ᵀ * R).toEuclideanLin ΔK₀‖
        ≤ ‖matCLM (K₁_2 τ)‖ * ‖matCLM R‖ * ‖ΔK₀‖ := ht6
      _ ≤ M_K1 * ‖matCLM R‖ * δ := by
          refine mul_le_mul ?_ hΔK₀ (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hK₁₂ (norm_nonneg _)
      _ = ‖matCLM R‖ * M_K1 * δ := by ring
  have hb_ht7 : ‖(ΔK₁ᵀ * R).toEuclideanLin ΔK₀‖ ≤ ‖matCLM R‖ * δ ^ 2 := by
    calc ‖(ΔK₁ᵀ * R).toEuclideanLin ΔK₀‖
        ≤ ‖matCLM ΔK₁‖ * ‖matCLM R‖ * ‖ΔK₀‖ := ht7
      _ ≤ δ * ‖matCLM R‖ * δ := by
          refine mul_le_mul ?_ hΔK₀ (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hΔK₁ (norm_nonneg _)
      _ = ‖matCLM R‖ * δ ^ 2 := by ring
  have h1_nonneg : 0 ≤ C₂ * ‖matCLM B_eff‖ * (M_K0 + 1) := by positivity
  have h2_nonneg : 0 ≤ M_S2 * ‖matCLM B_eff‖ + ‖matCLM B_eff‖ * M_S1 +
      ‖matCLM R‖ * (M_K0 + M_K1) := by positivity
  have h3_nonneg : 0 ≤ ‖matCLM R‖ := norm_nonneg _
  have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hcube : 0 ≤ δ ^ 3 := pow_nonneg hδ₀ 3
  nlinarith

private lemma policyEvalS0RHS_sub_bound {n_x n_u : ℕ}
    {Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {B_p : Matrix (Fin n_x) (Fin n_u) ℝ} {lam : Fin n_u → ℝ}
    {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {K₀_1 K₀_2 : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {S₁_1 S₁_2 : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {M_K0 M_S1 C₁ δ τ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC₁ : 0 ≤ C₁)
    (hK₀₂ : ‖K₀_2 τ‖ ≤ M_K0) (hS₁₂ : ‖S₁_2 τ‖ ≤ M_S1)
    (hΔK₀ : ‖K₀_1 τ - K₀_2 τ‖ ≤ δ)
    (hΔS₁ : ‖S₁_1 τ - S₁_2 τ‖ ≤ C₁ * (δ + δ ^ 2 + δ ^ 3)) :
    |policyEvalS0RHS Q R B_p lam x_d K₀_1 S₁_1 τ -
      policyEvalS0RHS Q R B_p lam x_d K₀_2 S₁_2 τ| ≤
      (2 * C₁ * ‖matCLM (effInputMatrix B_p lam)‖ * (M_K0 + 1) +
        2 * M_S1 * ‖matCLM (effInputMatrix B_p lam)‖ + ‖matCLM R‖ * (2 * M_K0 + 1)) *
        (δ + δ ^ 2 + δ ^ 3 + δ ^ 4) := by
  set B_eff := effInputMatrix B_p lam
  set ΔS₁ := S₁_1 τ - S₁_2 τ
  set ΔK₀ := K₀_1 τ - K₀_2 τ
  have hK₀₁ : ‖K₀_1 τ‖ ≤ ‖K₀_2 τ‖ + ‖ΔK₀‖ := by
    have hsplit : K₀_1 τ = K₀_2 τ + ΔK₀ := by simp [ΔK₀]
    rw [hsplit]; exact norm_add_le _ _
  have hdiff :
      policyEvalS0RHS Q R B_p lam x_d K₀_1 S₁_1 τ -
        policyEvalS0RHS Q R B_p lam x_d K₀_2 S₁_2 τ =
        -(2 * (⟪ΔS₁, B_eff.toEuclideanLin (K₀_1 τ)⟫_ℝ + ⟪S₁_2 τ, B_eff.toEuclideanLin ΔK₀⟫_ℝ) +
          (Optimization.weightedNormSq R (K₀_1 τ) - Optimization.weightedNormSq R (K₀_2 τ))) := by
    simp only [policyEvalS0RHS_def]
    have hS1 : S₁_1 τ = ΔS₁ + S₁_2 τ := by simp [ΔS₁]
    have hK0 : K₀_1 τ = ΔK₀ + K₀_2 τ := by simp [ΔK₀]
    change -Optimization.weightedNormSq Q (x_d τ) -
      2 * ⟪S₁_1 τ, B_eff.toEuclideanLin (K₀_1 τ)⟫_ℝ - Optimization.weightedNormSq R (K₀_1 τ) -
      (-Optimization.weightedNormSq Q (x_d τ) -
        2 * ⟪S₁_2 τ, B_eff.toEuclideanLin (K₀_2 τ)⟫_ℝ - Optimization.weightedNormSq R (K₀_2 τ)) = _
    rw [hS1, inner_add_left]; nth_rw 2 [hK0]; rw [map_add, inner_add_right]; ring
  have h1 : |⟪ΔS₁, B_eff.toEuclideanLin (K₀_1 τ)⟫_ℝ| ≤ ‖ΔS₁‖ * (‖matCLM B_eff‖ * ‖K₀_1 τ‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (norm_nonneg _))
  have h2 : |⟪S₁_2 τ, B_eff.toEuclideanLin ΔK₀⟫_ℝ| ≤ ‖S₁_2 τ‖ * (‖matCLM B_eff‖ * ‖ΔK₀‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (norm_nonneg _))
  have hR_id :
      Optimization.weightedNormSq R (K₀_1 τ) - Optimization.weightedNormSq R (K₀_2 τ) =
        ⟪ΔK₀, R.toEuclideanLin (K₀_1 τ)⟫_ℝ + ⟪K₀_2 τ, R.toEuclideanLin ΔK₀⟫_ℝ := by
    have hK0 : K₀_1 τ = ΔK₀ + K₀_2 τ := by simp [ΔK₀]
    simp only [Optimization.weightedNormSq_def]
    calc ⟪K₀_1 τ, R.toEuclideanLin (K₀_1 τ)⟫_ℝ - ⟪K₀_2 τ, R.toEuclideanLin (K₀_2 τ)⟫_ℝ
        = ⟪ΔK₀ + K₀_2 τ, R.toEuclideanLin (K₀_1 τ)⟫_ℝ -
            ⟪K₀_2 τ, R.toEuclideanLin (K₀_2 τ)⟫_ℝ := by nth_rw 1 [hK0]
      _ = ⟪ΔK₀, R.toEuclideanLin (K₀_1 τ)⟫_ℝ +
            (⟪K₀_2 τ, R.toEuclideanLin (K₀_1 τ)⟫_ℝ -
              ⟪K₀_2 τ, R.toEuclideanLin (K₀_2 τ)⟫_ℝ) := by rw [inner_add_left]; ring
      _ = ⟪ΔK₀, R.toEuclideanLin (K₀_1 τ)⟫_ℝ +
            ⟪K₀_2 τ, R.toEuclideanLin (ΔK₀ + K₀_2 τ) - R.toEuclideanLin (K₀_2 τ)⟫_ℝ := by
          rw [← inner_sub_right]; nth_rw 2 [hK0]
      _ = ⟪ΔK₀, R.toEuclideanLin (K₀_1 τ)⟫_ℝ + ⟪K₀_2 τ, R.toEuclideanLin ΔK₀⟫_ℝ := by
          rw [map_add, add_sub_cancel_right]
  have h3 : |Optimization.weightedNormSq R (K₀_1 τ) - Optimization.weightedNormSq R (K₀_2 τ)| ≤
      ‖ΔK₀‖ * (‖matCLM R‖ * ‖K₀_1 τ‖) + ‖K₀_2 τ‖ * (‖matCLM R‖ * ‖ΔK₀‖) := by
    rw [hR_id]
    have ha := (abs_real_inner_le_norm ΔK₀ (R.toEuclideanLin (K₀_1 τ))).trans
      (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le R (K₀_1 τ)) (norm_nonneg _))
    have hb := (abs_real_inner_le_norm (K₀_2 τ) (R.toEuclideanLin ΔK₀)).trans
      (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le R ΔK₀) (norm_nonneg _))
    linarith [abs_add_le ⟪ΔK₀, R.toEuclideanLin (K₀_1 τ)⟫_ℝ ⟪K₀_2 τ, R.toEuclideanLin ΔK₀⟫_ℝ]
  rw [hdiff, abs_neg]
  have habs :
      |2 * (⟪ΔS₁, B_eff.toEuclideanLin (K₀_1 τ)⟫_ℝ + ⟪S₁_2 τ, B_eff.toEuclideanLin ΔK₀⟫_ℝ) +
        (Optimization.weightedNormSq R (K₀_1 τ) - Optimization.weightedNormSq R (K₀_2 τ))| ≤
      2 * (|⟪ΔS₁, B_eff.toEuclideanLin (K₀_1 τ)⟫_ℝ| + |⟪S₁_2 τ, B_eff.toEuclideanLin ΔK₀⟫_ℝ|) +
        |Optimization.weightedNormSq R (K₀_1 τ) - Optimization.weightedNormSq R (K₀_2 τ)| := by
    have hmul :
        |2 * (⟪ΔS₁, B_eff.toEuclideanLin (K₀_1 τ)⟫_ℝ + ⟪S₁_2 τ, B_eff.toEuclideanLin ΔK₀⟫_ℝ)| =
        2 * |⟪ΔS₁, B_eff.toEuclideanLin (K₀_1 τ)⟫_ℝ + ⟪S₁_2 τ, B_eff.toEuclideanLin ΔK₀⟫_ℝ| := by
      rw [abs_mul, abs_of_pos zero_lt_two]
    linarith [abs_add_le
      (2 * (⟪ΔS₁, B_eff.toEuclideanLin (K₀_1 τ)⟫_ℝ + ⟪S₁_2 τ, B_eff.toEuclideanLin ΔK₀⟫_ℝ))
      (Optimization.weightedNormSq R (K₀_1 τ) - Optimization.weightedNormSq R (K₀_2 τ)),
      abs_add_le ⟪ΔS₁, B_eff.toEuclideanLin (K₀_1 τ)⟫_ℝ ⟪S₁_2 τ, B_eff.toEuclideanLin ΔK₀⟫_ℝ]
  have hMK0 : 0 ≤ M_K0 := (norm_nonneg _).trans hK₀₂
  have hMS1 : 0 ≤ M_S1 := (norm_nonneg _).trans hS₁₂
  have hK₀₁_ub : ‖K₀_1 τ‖ ≤ M_K0 + 1 := by linarith
  have hb_h1 : |⟪ΔS₁, B_eff.toEuclideanLin (K₀_1 τ)⟫_ℝ| ≤
      C₁ * ‖matCLM B_eff‖ * (M_K0 + 1) * (δ + δ ^ 2 + δ ^ 3) := by
    calc |⟪ΔS₁, B_eff.toEuclideanLin (K₀_1 τ)⟫_ℝ|
        ≤ ‖ΔS₁‖ * (‖matCLM B_eff‖ * ‖K₀_1 τ‖) := h1
      _ ≤ (C₁ * (δ + δ ^ 2 + δ ^ 3)) * (‖matCLM B_eff‖ * (M_K0 + 1)) := by
          refine mul_le_mul hΔS₁ ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hK₀₁_ub (norm_nonneg _)
      _ = C₁ * ‖matCLM B_eff‖ * (M_K0 + 1) * (δ + δ ^ 2 + δ ^ 3) := by ring
  have hb_h2 : |⟪S₁_2 τ, B_eff.toEuclideanLin ΔK₀⟫_ℝ| ≤ M_S1 * ‖matCLM B_eff‖ * δ := by
    calc |⟪S₁_2 τ, B_eff.toEuclideanLin ΔK₀⟫_ℝ|
        ≤ ‖S₁_2 τ‖ * (‖matCLM B_eff‖ * ‖ΔK₀‖) := h2
      _ ≤ M_S1 * (‖matCLM B_eff‖ * δ) := by
          refine mul_le_mul hS₁₂ ?_ (by positivity) hMS1
          exact mul_le_mul_of_nonneg_left hΔK₀ (norm_nonneg _)
      _ = M_S1 * ‖matCLM B_eff‖ * δ := by ring
  have hb_h3 : |Optimization.weightedNormSq R (K₀_1 τ) - Optimization.weightedNormSq R (K₀_2 τ)| ≤
      ‖matCLM R‖ * (2 * M_K0 + 1) * δ := by
    have ha : ‖ΔK₀‖ * (‖matCLM R‖ * ‖K₀_1 τ‖) ≤ δ * (‖matCLM R‖ * (M_K0 + 1)) := by
      refine mul_le_mul hΔK₀ ?_ (by positivity) hδ₀
      exact mul_le_mul_of_nonneg_left hK₀₁_ub (norm_nonneg _)
    have hb : ‖K₀_2 τ‖ * (‖matCLM R‖ * ‖ΔK₀‖) ≤ M_K0 * (‖matCLM R‖ * δ) := by
      refine mul_le_mul hK₀₂ ?_ (by positivity) hMK0
      exact mul_le_mul_of_nonneg_left hΔK₀ (norm_nonneg _)
    linarith [show δ * (‖matCLM R‖ * (M_K0 + 1)) + M_K0 * (‖matCLM R‖ * δ) =
      ‖matCLM R‖ * (2 * M_K0 + 1) * δ by ring]
  have h1_nonneg : 0 ≤ 2 * C₁ * ‖matCLM B_eff‖ * (M_K0 + 1) := by positivity
  have h2_nonneg : 0 ≤ 2 * M_S1 * ‖matCLM B_eff‖ + ‖matCLM R‖ * (2 * M_K0 + 1) := by positivity
  have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hcube : 0 ≤ δ ^ 3 := pow_nonneg hδ₀ 3
  have hquart : 0 ≤ δ ^ 4 := pow_nonneg hδ₀ 4
  nlinarith

end Helpers

/-! ### Part 1: Section III.A Proposition 2 — Policy sensitivity & counterexample -/

/-- **General affine-policy sensitivity (`O(δ)` on `[t₀, t₁]`)**: for two affine feedback policies
`(K₁_1, K₀_1)` and `(K₁_2, K₀_2)` within `δ ∈ [0, 1]` on `[t₀, t₁]`, Grönwall's inequality yields
explicit polynomial bounds `‖matCLM (S₂_1 τ - S₂_2 τ)‖ ≤ C₂ * (δ + δ ^ 2)`,
`‖S₁_1 τ - S₁_2 τ‖ ≤ C₁ * (δ + δ ^ 2 + δ ^ 3)`,
`|S₀_1 τ - S₀_2 τ| ≤ C₀ * (δ + δ ^ 2 + δ ^ 3 + δ ^ 4)`, and linear `O(δ)` value-function
sensitivity `|quadValue S₂_1 S₁_1 S₀_1 x τ - quadValue S₂_2 S₁_2 S₀_2 x τ| ≤ C_V * δ`. -/
theorem policyEval_sensitivity_bounds {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ : ℝ}
    {K₁_1 K₁_2 : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {K₀_1 K₀_2 : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {S₂_1 S₂_2 : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ}
    {S₁_1 S₁_2 : ℝ → EuclideanSpace ℝ (Fin n_x)} {S₀_1 S₀_2 : ℝ → ℝ}
    {M_K1 M_K0 M_S2 M_S1 δ : ℝ}
    (ht : t₀ ≤ t₁) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hSol₁ : IsPolicyEvalSol Q_f Q R A_p B_p lam x_d t₀ t₁ K₁_1 K₀_1 S₂_1 S₁_1 S₀_1)
    (hSol₂ : IsPolicyEvalSol Q_f Q R A_p B_p lam x_d t₀ t₁ K₁_2 K₀_2 S₂_2 S₁_2 S₀_2)
    (hK₁₂ : ∀ τ ∈ Icc t₀ t₁, ‖matCLM (K₁_2 τ)‖ ≤ M_K1)
    (hK₀₂ : ∀ τ ∈ Icc t₀ t₁, ‖K₀_2 τ‖ ≤ M_K0)
    (hS₂₂ : ∀ τ ∈ Icc t₀ t₁, ‖matCLM (S₂_2 τ)‖ ≤ M_S2)
    (hS₁₂ : ∀ τ ∈ Icc t₀ t₁, ‖S₁_2 τ‖ ≤ M_S1)
    (hK_close : ∀ τ ∈ Icc t₀ t₁, ‖matCLM (K₁_1 τ - K₁_2 τ)‖ ≤ δ ∧ ‖K₀_1 τ - K₀_2 τ‖ ≤ δ) :
    let B_eff := effInputMatrix B_p lam
    let K₂ := 2 * (‖matCLM A_p‖ + ‖matCLM B_eff‖ * M_K1 + ‖matCLM B_eff‖)
    let C₂ := (2 * M_S2 * ‖matCLM B_eff‖ + 2 * ‖matCLM R‖ * M_K1 + ‖matCLM R‖) *
      gronwallBound 0 K₂ 1 (t₁ - t₀)
    let K₁_rate := ‖matCLM A_p‖ + ‖matCLM B_eff‖ * M_K1 + ‖matCLM B_eff‖
    let C₁ := (C₂ * ‖matCLM B_eff‖ * (M_K0 + 1) + M_S2 * ‖matCLM B_eff‖ +
      ‖matCLM B_eff‖ * M_S1 + ‖matCLM R‖ * (M_K0 + M_K1 + 1)) *
      gronwallBound 0 K₁_rate 1 (t₁ - t₀)
    let C₀ := (2 * C₁ * ‖matCLM B_eff‖ * (M_K0 + 1) + 2 * M_S1 * ‖matCLM B_eff‖ +
      ‖matCLM R‖ * (2 * M_K0 + 1)) * (t₁ - t₀)
    (∀ τ ∈ Icc t₀ t₁, ‖matCLM (S₂_1 τ - S₂_2 τ)‖ ≤ C₂ * (δ + δ ^ 2)) ∧
    (∀ τ ∈ Icc t₀ t₁, ‖S₁_1 τ - S₁_2 τ‖ ≤ C₁ * (δ + δ ^ 2 + δ ^ 3)) ∧
    (∀ τ ∈ Icc t₀ t₁, |S₀_1 τ - S₀_2 τ| ≤ C₀ * (δ + δ ^ 2 + δ ^ 3 + δ ^ 4)) ∧
    (∀ x : EuclideanSpace ℝ (Fin n_x), ∀ τ ∈ Icc t₀ t₁,
      |quadValue S₂_1 S₁_1 S₀_1 x τ - quadValue S₂_2 S₁_2 S₀_2 x τ| ≤
        (2 * C₂ * ‖x‖ ^ 2 + 6 * C₁ * ‖x‖ + 4 * C₀) * δ) := by
  intro B_eff K₂ C₂ K₁_rate C₁ C₀
  rcases hSol₁ with ⟨_, hS2_1, hS1_1, hS0_1, hS2_1_t1, hS1_1_t1, hS0_1_t1⟩
  rcases hSol₂ with ⟨_, hS2_2, hS1_2, hS0_2, hS2_2_t1, hS1_2_t1, hS0_2_t1⟩
  have ht1 : t₁ ∈ Icc t₀ t₁ := ⟨ht, le_rfl⟩
  have hMK1 : 0 ≤ M_K1 := (norm_nonneg _).trans (hK₁₂ t₁ ht1)
  have hMK0 : 0 ≤ M_K0 := (norm_nonneg _).trans (hK₀₂ t₁ ht1)
  have hMS2 : 0 ≤ M_S2 := (norm_nonneg _).trans (hS₂₂ t₁ ht1)
  have hMS1 : 0 ≤ M_S1 := (norm_nonneg _).trans (hS₁₂ t₁ ht1)
  have hT : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht
  have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hK₁_nn : 0 ≤ K₁_rate := by dsimp only [K₁_rate]; positivity
  have hG₂_nn : 0 ≤ gronwallBound 0 K₂ 1 (t₁ - t₀) := gronwallBound_zero_one_nonneg hK₂_nn hT
  have hG₁_nn : 0 ≤ gronwallBound 0 K₁_rate 1 (t₁ - t₀) :=
    gronwallBound_zero_one_nonneg hK₁_nn hT
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  let E₂ := (2 * M_S2 * ‖matCLM B_eff‖ + 2 * ‖matCLM R‖ * M_K1 + ‖matCLM R‖) * (δ + δ ^ 2)
  have hE₂_nn : 0 ≤ E₂ := by dsimp only [E₂]; positivity
  have hΔS₂ : ∀ τ ∈ Icc t₀ t₁, ‖matCLM (S₂_1 τ - S₂_2 τ)‖ ≤ C₂ * (δ + δ ^ 2) := by
    have hgron := norm_le_of_backward_deriv_le hK₂_nn hE₂_nn
      (g := fun τ ↦ matCLM (S₂_1 τ - S₂_2 τ))
      (dg := fun τ ↦ matCLM (policyEvalS2RHS Q R A_p B_p lam K₁_1 S₂_1 τ -
        policyEvalS2RHS Q R A_p B_p lam K₁_2 S₂_2 τ))
      (by
        have hzero : S₂_1 t₁ - S₂_2 t₁ = 0 := sub_eq_zero.mpr (hS2_1_t1.trans hS2_2_t1.symm)
        rw [hzero]; ext v i; simp [matCLM_apply])
      (fun τ hτ ↦ by
        rw [matCLM_sub]
        exact ((hasDerivAt_matCLM_comp (hS2_1 τ hτ)).sub
          (hasDerivAt_matCLM_comp (hS2_2 τ hτ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ matCLM_sub (S₂_1 s) (S₂_2 s)))
      (fun τ hτ ↦ policyEvalS2RHS_sub_bound hδ₀ hδ₁ (hK₁₂ τ hτ) (hS₂₂ τ hτ) (hK_close τ hτ).1)
    intro τ hτ
    calc ‖matCLM (S₂_1 τ - S₂_2 τ)‖
        ≤ E₂ * gronwallBound 0 K₂ 1 (t₁ - t₀) := hgron τ hτ
      _ = C₂ * (δ + δ ^ 2) := by dsimp only [E₂, C₂]; ring
  let E₁ := (C₂ * ‖matCLM B_eff‖ * (M_K0 + 1) + M_S2 * ‖matCLM B_eff‖ +
    ‖matCLM B_eff‖ * M_S1 + ‖matCLM R‖ * (M_K0 + M_K1 + 1)) * (δ + δ ^ 2 + δ ^ 3)
  have hE₁_nn : 0 ≤ E₁ := by dsimp only [E₁]; positivity
  have hΔS₁ : ∀ τ ∈ Icc t₀ t₁, ‖S₁_1 τ - S₁_2 τ‖ ≤ C₁ * (δ + δ ^ 2 + δ ^ 3) := by
    have hgron := norm_le_of_backward_deriv_le hK₁_nn hE₁_nn
      (g := fun τ ↦ S₁_1 τ - S₁_2 τ)
      (dg := fun τ ↦ policyEvalS1RHS Q R A_p B_p lam x_d K₁_1 K₀_1 S₂_1 S₁_1 τ -
        policyEvalS1RHS Q R A_p B_p lam x_d K₁_2 K₀_2 S₂_2 S₁_2 τ)
      (by simp [hS1_1_t1, hS1_2_t1])
      (fun τ hτ ↦ (hS1_1 τ hτ).sub (hS1_2 τ hτ))
      (fun τ hτ ↦ policyEvalS1RHS_sub_bound hδ₀ hδ₁ hC₂_nn (hK₁₂ τ hτ) (hK₀₂ τ hτ)
        (hS₂₂ τ hτ) (hS₁₂ τ hτ) (hK_close τ hτ).1 (hK_close τ hτ).2 (hΔS₂ τ hτ))
    intro τ hτ
    calc ‖S₁_1 τ - S₁_2 τ‖
        ≤ E₁ * gronwallBound 0 K₁_rate 1 (t₁ - t₀) := hgron τ hτ
      _ = C₁ * (δ + δ ^ 2 + δ ^ 3) := by dsimp only [E₁, C₁]; ring
  let E₀ := (2 * C₁ * ‖matCLM B_eff‖ * (M_K0 + 1) + 2 * M_S1 * ‖matCLM B_eff‖ +
    ‖matCLM R‖ * (2 * M_K0 + 1)) * (δ + δ ^ 2 + δ ^ 3 + δ ^ 4)
  have hE₀_nn : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hΔS₀ : ∀ τ ∈ Icc t₀ t₁, |S₀_1 τ - S₀_2 τ| ≤ C₀ * (δ + δ ^ 2 + δ ^ 3 + δ ^ 4) := by
    have hgron := norm_le_of_backward_deriv_le le_rfl hE₀_nn
      (g := fun τ ↦ S₀_1 τ - S₀_2 τ)
      (dg := fun τ ↦ policyEvalS0RHS Q R B_p lam x_d K₀_1 S₁_1 τ -
        policyEvalS0RHS Q R B_p lam x_d K₀_2 S₁_2 τ)
      (by simp [hS0_1_t1, hS0_2_t1])
      (fun τ hτ ↦ (hS0_1 τ hτ).sub (hS0_2 τ hτ))
      (fun τ hτ ↦ by
        rw [Real.norm_eq_abs, zero_mul, zero_add]
        exact policyEvalS0RHS_sub_bound hδ₀ hδ₁ hC₁_nn (hK₀₂ τ hτ) (hS₁₂ τ hτ)
          (hK_close τ hτ).2 (hΔS₁ τ hτ))
    intro τ hτ
    have hG0 : gronwallBound 0 0 1 (t₁ - t₀) = t₁ - t₀ := by simp [gronwallBound_K0]
    calc |S₀_1 τ - S₀_2 τ|
        = ‖S₀_1 τ - S₀_2 τ‖ := (Real.norm_eq_abs _).symm
      _ ≤ E₀ * gronwallBound 0 0 1 (t₁ - t₀) := hgron τ hτ
      _ = C₀ * (δ + δ ^ 2 + δ ^ 3 + δ ^ 4) := by rw [hG0]; dsimp only [E₀, C₀]; ring
  refine ⟨hΔS₂, hΔS₁, hΔS₀, fun x τ hτ ↦ ?_⟩
  have hV_diff :
      quadValue S₂_1 S₁_1 S₀_1 x τ - quadValue S₂_2 S₁_2 S₀_2 x τ =
        Optimization.weightedNormSq (S₂_1 τ - S₂_2 τ) x +
          2 * ⟪x, S₁_1 τ - S₁_2 τ⟫_ℝ + (S₀_1 τ - S₀_2 τ) := by
    simp only [quadValue_def, Optimization.weightedNormSq_sub_matrix, inner_sub_right]
    ring
  have h1 : |Optimization.weightedNormSq (S₂_1 τ - S₂_2 τ) x| ≤ C₂ * ‖x‖ ^ 2 * (δ + δ ^ 2) := by
    calc |Optimization.weightedNormSq (S₂_1 τ - S₂_2 τ) x|
        ≤ ‖x‖ * (‖matCLM (S₂_1 τ - S₂_2 τ)‖ * ‖x‖) :=
          (abs_real_inner_le_norm x _).trans
            (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (norm_nonneg x))
      _ ≤ (C₂ * (δ + δ ^ 2)) * ‖x‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_right (hΔS₂ τ hτ) (sq_nonneg ‖x‖)
          linarith [show ‖x‖ * (‖matCLM (S₂_1 τ - S₂_2 τ)‖ * ‖x‖) =
            ‖matCLM (S₂_1 τ - S₂_2 τ)‖ * ‖x‖ ^ 2 by ring]
      _ = C₂ * ‖x‖ ^ 2 * (δ + δ ^ 2) := by ring
  have h2 : |2 * ⟪x, S₁_1 τ - S₁_2 τ⟫_ℝ| ≤ 2 * C₁ * ‖x‖ * (δ + δ ^ 2 + δ ^ 3) := by
    calc |2 * ⟪x, S₁_1 τ - S₁_2 τ⟫_ℝ|
        = 2 * |⟪x, S₁_1 τ - S₁_2 τ⟫_ℝ| := by rw [abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * (‖x‖ * ‖S₁_1 τ - S₁_2 τ‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
      _ ≤ 2 * (‖x‖ * (C₁ * (δ + δ ^ 2 + δ ^ 3))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hΔS₁ τ hτ) (norm_nonneg x)) zero_le_two
      _ = 2 * C₁ * ‖x‖ * (δ + δ ^ 2 + δ ^ 3) := by ring
  have htri : |Optimization.weightedNormSq (S₂_1 τ - S₂_2 τ) x +
      2 * ⟪x, S₁_1 τ - S₁_2 τ⟫_ℝ + (S₀_1 τ - S₀_2 τ)| ≤
      |Optimization.weightedNormSq (S₂_1 τ - S₂_2 τ) x| +
        |2 * ⟪x, S₁_1 τ - S₁_2 τ⟫_ℝ| + |S₀_1 τ - S₀_2 τ| := by
    linarith [abs_add_le
      (Optimization.weightedNormSq (S₂_1 τ - S₂_2 τ) x + 2 * ⟪x, S₁_1 τ - S₁_2 τ⟫_ℝ)
      (S₀_1 τ - S₀_2 τ),
      abs_add_le (Optimization.weightedNormSq (S₂_1 τ - S₂_2 τ) x)
        (2 * ⟪x, S₁_1 τ - S₁_2 τ⟫_ℝ)]
  have hS0 := hΔS₀ τ hτ
  have hpow2 : δ ^ 2 ≤ δ := by simpa [sq] using mul_le_mul_of_nonneg_right hδ₁ hδ₀
  have hpow3 : δ ^ 3 ≤ δ := by
    calc δ ^ 3 = δ ^ 2 * δ := by ring
      _ ≤ δ * 1 := mul_le_mul hpow2 hδ₁ hδ₀ hδ₀
      _ = δ := mul_one _
  have hpow4 : δ ^ 4 ≤ δ := by
    calc δ ^ 4 = δ ^ 3 * δ := by ring
      _ ≤ δ * 1 := mul_le_mul hpow3 hδ₁ hδ₀ hδ₀
      _ = δ := mul_one _
  have hd2 : δ + δ ^ 2 ≤ 2 * δ := by linarith only [hpow2]
  have hd3 : δ + δ ^ 2 + δ ^ 3 ≤ 3 * δ := by linarith only [hpow2, hpow3]
  have hd4 : δ + δ ^ 2 + δ ^ 3 + δ ^ 4 ≤ 4 * δ := by linarith only [hpow2, hpow3, hpow4]
  have hb1 : C₂ * ‖x‖ ^ 2 * (δ + δ ^ 2) ≤ 2 * C₂ * ‖x‖ ^ 2 * δ := by
    calc C₂ * ‖x‖ ^ 2 * (δ + δ ^ 2)
        ≤ C₂ * ‖x‖ ^ 2 * (2 * δ) := mul_le_mul_of_nonneg_left hd2 (by positivity)
      _ = 2 * C₂ * ‖x‖ ^ 2 * δ := by ring
  have hb2 : 2 * C₁ * ‖x‖ * (δ + δ ^ 2 + δ ^ 3) ≤ 6 * C₁ * ‖x‖ * δ := by
    calc 2 * C₁ * ‖x‖ * (δ + δ ^ 2 + δ ^ 3)
        ≤ 2 * C₁ * ‖x‖ * (3 * δ) := mul_le_mul_of_nonneg_left hd3 (by positivity)
      _ = 6 * C₁ * ‖x‖ * δ := by ring
  have hb3 : C₀ * (δ + δ ^ 2 + δ ^ 3 + δ ^ 4) ≤ 4 * C₀ * δ := by
    calc C₀ * (δ + δ ^ 2 + δ ^ 3 + δ ^ 4)
        ≤ C₀ * (4 * δ) := mul_le_mul_of_nonneg_left hd4 hC₀_nn
      _ = 4 * C₀ * δ := by ring
  rw [hV_diff]
  have hgoal : (2 * C₂ * ‖x‖ ^ 2 + 6 * C₁ * ‖x‖ + 4 * C₀) * δ =
      2 * C₂ * ‖x‖ ^ 2 * δ + 6 * C₁ * ‖x‖ * δ + 4 * C₀ * δ := by ring
  linarith only [htri, h1, h2, hS0, hb1, hb2, hb3, hgoal]

/-- **Counterexample to `O(δ ^ 2)` value sensitivity around arbitrary non-optimal policies**:
on `Fin 1` with `t₀ = 0, t₁ = 1, A_p = 0, B_p = 1, lam = ![1], Q_f = 0, Q = 0, R = 1, x_d = 0`,
`K₁_1 = K₁_2 = 0`, `K₀_2 = const (single 0 1)`, and `K₀_1 = const (single 0 (1 + δ))` (`δ > 0`),
the gain distance is `δ` while
`|quadValue S₂_1 S₁_1 S₀_1 0 0 - quadValue S₂_2 S₁_2 S₀_2 0 0| = 2 * δ + δ ^ 2 > C * δ ^ 2`
for all `0 < δ < 2 / C`. -/
theorem printedProp2_not_quadratic_fin1 (δ : ℝ) (hδ : 0 < δ) :
    let A_p : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B_p : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : Fin 1 → ℝ := ![1]
    let Q_f : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x_d : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let K₁_1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let K₁_2 : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let K₀_1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 + δ)
    let K₀_2 : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let S₂_1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let S₁_1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let S₀_1 : ℝ → ℝ := fun τ ↦ (1 - τ) * (1 + δ) ^ 2
    let S₂_2 : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let S₁_2 : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let S₀_2 : ℝ → ℝ := fun τ ↦ (1 - τ) * 1 ^ 2
    IsPolicyEvalSol Q_f Q R A_p B_p lam x_d 0 1 K₁_1 K₀_1 S₂_1 S₁_1 S₀_1 ∧
    IsPolicyEvalSol Q_f Q R A_p B_p lam x_d 0 1 K₁_2 K₀_2 S₂_2 S₁_2 S₀_2 ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ‖matCLM (K₁_1 τ - K₁_2 τ)‖ ≤ δ ∧ ‖K₀_1 τ - K₀_2 τ‖ ≤ δ) ∧
    |quadValue S₂_1 S₁_1 S₀_1 0 0 - quadValue S₂_2 S₁_2 S₀_2 0 0| = 2 * δ + δ ^ 2 ∧
    ∀ C : ℝ, 0 < C → δ < 2 / C →
      C * δ ^ 2 < |quadValue S₂_1 S₁_1 S₀_1 0 0 - quadValue S₂_2 S₁_2 S₀_2 0 0| := by
  intro A_p B_p lam Q_f Q R x_d K₁_1 K₁_2 K₀_1 K₀_2 S₂_1 S₁_1 S₀_1 S₂_2 S₁_2 S₀_2
  have hnorm_single : ∀ c : ℝ, ‖EuclideanSpace.single (0 : Fin 1) c‖ = |c| := by
    intro c
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hnorm_vec : ∀ c : ℝ,
      Optimization.weightedNormSq R (EuclideanSpace.single (0 : Fin 1) c) = c ^ 2 := by
    intro c
    rw [show R = (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl, Optimization.weightedNormSq_one,
      hnorm_single, sq_abs]
  have hSol_const : ∀ c : ℝ,
      IsPolicyEvalSol Q_f Q R A_p B_p lam x_d 0 1 (fun _ ↦ 0)
        (fun _ ↦ EuclideanSpace.single 0 c) (fun _ ↦ 0) (fun _ ↦ 0) (fun τ ↦ (1 - τ) * c ^ 2) := by
    intro c
    refine ⟨fun _ _ ↦ by simp, ?_, ?_, ?_, by simp [Q_f], by simp [Q_f], by simp [Q_f]⟩
    · intro τ _
      have hd : HasDerivAt (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) 0 τ := by
        change HasDerivAt (fun (_ : ℝ) (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ))
          (fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ)) τ
        rw [hasDerivAt_pi]; intro _; rw [hasDerivAt_pi]; intro _; exact hasDerivAt_const τ (0 : ℝ)
      convert hd using 1
      ext i j; fin_cases i; fin_cases j
      simp [policyEvalS2RHS_def, closedLoopMatrix_def, A_p, Q]
    · intro τ _
      have hd : HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 τ :=
        hasDerivAt_const τ (0 : EuclideanSpace ℝ (Fin 1))
      convert hd using 1
      ext i; fin_cases i
      simp [policyEvalS1RHS_def, closedLoopMatrix_def, A_p, Q]
    · intro τ _
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) τ := by
        simpa using (hasDerivAt_id τ).const_sub (1 : ℝ)
      have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) * c ^ 2) ((-1 : ℝ) * c ^ 2) τ :=
        h1.mul_const (c ^ 2)
      convert hd using 1
      simp [policyEvalS0RHS_def, Q, hnorm_vec]
  have hSol₁ : IsPolicyEvalSol Q_f Q R A_p B_p lam x_d 0 1 K₁_1 K₀_1 S₂_1 S₁_1 S₀_1 :=
    hSol_const (1 + δ)
  have hSol₂ : IsPolicyEvalSol Q_f Q R A_p B_p lam x_d 0 1 K₁_2 K₀_2 S₂_2 S₁_2 S₀_2 :=
    hSol_const 1
  have hclose : ∀ τ ∈ Icc (0 : ℝ) 1, ‖matCLM (K₁_1 τ - K₁_2 τ)‖ ≤ δ ∧ ‖K₀_1 τ - K₀_2 τ‖ ≤ δ := by
    intro τ _
    refine ⟨?_, ?_⟩
    · have hzero : K₁_1 τ - K₁_2 τ = 0 := by simp [K₁_1, K₁_2]
      have hclm0 : matCLM (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
        ext v i; simp [matCLM_apply]
      rw [hzero, hclm0, norm_zero]
      exact hδ.le
    · have hvec : K₀_1 τ - K₀_2 τ = EuclideanSpace.single (0 : Fin 1) δ := by
        ext i; fin_cases i; simp [K₀_1, K₀_2]
      rw [hvec, hnorm_single, abs_of_pos hδ]
  have hval : |quadValue S₂_1 S₁_1 S₀_1 0 0 - quadValue S₂_2 S₁_2 S₀_2 0 0| = 2 * δ + δ ^ 2 := by
    have hsub : quadValue S₂_1 S₁_1 S₀_1 0 0 - quadValue S₂_2 S₁_2 S₀_2 0 0 = 2 * δ + δ ^ 2 := by
      simp only [quadValue_def, Optimization.weightedNormSq_zero, inner_zero_left, S₀_1, S₀_2]
      ring
    rw [hsub, abs_of_pos (by positivity)]
  refine ⟨hSol₁, hSol₂, hclose, hval, fun C hC hlt ↦ ?_⟩
  rw [hval]
  have hCδ : C * δ < 2 := by linarith [(lt_div_iff₀ hC).mp hlt, mul_comm C δ]
  nlinarith [sq_pos_of_pos hδ]

/-- **Sharp `O(δ ^ 2)` value sensitivity around the unconstrained optimal policy**:
when `(S₂, S₁, S₀)` solves `IsUnconstrainedLQTSol` and `(K₁, K₀)` stays within `δ` of
`(ucGainK1 R B_p lam S₂, ucGainK0 R B_p lam S₁)` along a trajectory `x` bounded by `M_x`,
`0 ≤ lqtCost - quadValue ≤ (t₁ - τ₀) * ‖matCLM R‖ * (M_x + 1) ^ 2 * δ ^ 2`. -/
theorem lqtCost_sub_quadValue_le_sq_of_gain_bound {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ τ₀ M_x δ : ℝ}
    {S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} {S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {S₀ : ℝ → ℝ} {K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {K₀ : ℝ → EuclideanSpace ℝ (Fin n_u)} {x : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (ht : t₀ ≤ t₁) (hδ : 0 ≤ δ) (hR : R.PosDef) (hQ : Q.IsSymm)
    (hSol : IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d t₀ t₁ S₂ S₁ S₀)
    (hxd_cont : ContinuousOn x_d (Icc t₀ t₁)) (hτ₀ : τ₀ ∈ Icc t₀ t₁)
    (hK₁_cont : ContinuousOn K₁ (Icc τ₀ t₁)) (hK₀_cont : ContinuousOn K₀ (Icc τ₀ t₁))
    (hx : ∀ τ ∈ Icc τ₀ t₁,
      HasDerivAt x (linearPlantRHS A_p B_p lam (x τ) (linearFeedback K₁ K₀ (x τ) τ)) τ)
    (hK₁_bound : ∀ τ ∈ Icc τ₀ t₁, ‖matCLM (K₁ τ - ucGainK1 R B_p lam S₂ τ)‖ ≤ δ)
    (hK₀_bound : ∀ τ ∈ Icc τ₀ t₁, ‖K₀ τ - ucGainK0 R B_p lam S₁ τ‖ ≤ δ)
    (hx_bound : ∀ τ ∈ Icc τ₀ t₁, ‖x τ‖ ≤ M_x) :
    0 ≤ lqtCost Q_f Q R x_d τ₀ t₁ x (fun s ↦ linearFeedback K₁ K₀ (x s) s) -
          quadValue S₂ S₁ S₀ (x τ₀) τ₀ ∧
    lqtCost Q_f Q R x_d τ₀ t₁ x (fun s ↦ linearFeedback K₁ K₀ (x s) s) -
          quadValue S₂ S₁ S₀ (x τ₀) τ₀ ≤
      (t₁ - τ₀) * ‖matCLM R‖ * (M_x + 1) ^ 2 * δ ^ 2 := by
  have hx_cont : ContinuousOn x (Icc τ₀ t₁) :=
    fun τ hτ ↦ (hx τ hτ).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn (fun s ↦ linearFeedback K₁ K₀ (x s) s) (Icc τ₀ t₁) :=
    (ContinuousOn.clm_apply (continuous_matCLM.comp_continuousOn hK₁_cont) hx_cont).add hK₀_cont
  have hlower := quadValue_le_lqtCost_of_isUnconstrainedLQTSol ht hR hQ hSol hxd_cont hτ₀ hu_cont hx
  have hdecomp := lqtCost_eq_quadValue_add_integral_sub_ucOptControl ht hR hQ hSol hxd_cont
    hτ₀ hu_cont hx
  have hMx : 0 ≤ M_x := (norm_nonneg (x τ₀)).trans (hx_bound τ₀ ⟨le_rfl, hτ₀.2⟩)
  have hsub : Icc τ₀ t₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_left hτ₀.1
  have hS2_cont : ContinuousOn S₂ (Icc τ₀ t₁) :=
    continuousOn_matrix_of_hasDerivAt fun τ hτ ↦ hSol.2.1 τ (hsub hτ)
  have hS1_cont : ContinuousOn S₁ (Icc τ₀ t₁) :=
    fun τ hτ ↦ (hSol.2.2.1 τ (hsub hτ)).continuousAt.continuousWithinAt
  have hu_uc_cont : ContinuousOn (fun τ ↦ ucOptControl R B_p lam S₂ S₁ (x τ) τ) (Icc τ₀ t₁) := by
    have hsum := hS1_cont.add
      (ContinuousOn.clm_apply (continuous_matCLM.comp_continuousOn hS2_cont) hx_cont)
    have hlin := (ContinuousOn.clm_apply
      (continuousOn_const (c := matCLM (R⁻¹ * (effInputMatrix B_p lam)ᵀ))) hsum).neg
    exact hlin.congr fun τ _ ↦ ucOptControl_eq_neg_inv_mul R B_p lam S₂ S₁ (x τ) τ
  have hres_cont : ContinuousOn
      (fun τ ↦ Optimization.weightedNormSq R
        (linearFeedback K₁ K₀ (x τ) τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ)) (Icc τ₀ t₁) := by
    have hdiff := hu_cont.sub hu_uc_cont
    exact hdiff.inner (ContinuousOn.clm_apply (continuousOn_const (c := matCLM R)) hdiff)
  have hint_res : IntervalIntegrable
      (fun τ ↦ Optimization.weightedNormSq R
        (linearFeedback K₁ K₀ (x τ) τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ))
      volume τ₀ t₁ := ((uIcc_of_le hτ₀.2).symm ▸ hres_cont).intervalIntegrable
  have hpt : ∀ τ ∈ Icc τ₀ t₁,
      Optimization.weightedNormSq R
        (linearFeedback K₁ K₀ (x τ) τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ) ≤
      ‖matCLM R‖ * (M_x + 1) ^ 2 * δ ^ 2 := by
    intro τ hτ
    have hdiff : linearFeedback K₁ K₀ (x τ) τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ =
        (K₁ τ - ucGainK1 R B_p lam S₂ τ).toEuclideanLin (x τ) +
          (K₀ τ - ucGainK0 R B_p lam S₁ τ) := by
      rw [linearFeedback_def, ucOptControl_def, linearFeedback_def, toEuclideanLin_sub_apply]
      abel
    have hnorm : ‖linearFeedback K₁ K₀ (x τ) τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ‖ ≤
        (M_x + 1) * δ := by
      rw [hdiff]
      have h1 := norm_add_le ((K₁ τ - ucGainK1 R B_p lam S₂ τ).toEuclideanLin (x τ))
        (K₀ τ - ucGainK0 R B_p lam S₁ τ)
      have h2 := norm_toEuclideanLin_le (K₁ τ - ucGainK1 R B_p lam S₂ τ) (x τ)
      have h3 := mul_le_mul (hK₁_bound τ hτ) (hx_bound τ hτ) (norm_nonneg _) hδ
      have h4 := hK₀_bound τ hτ
      have h5 : δ * M_x + δ = (M_x + 1) * δ := by ring
      linarith only [h1, h2, h3, h4, h5]
    have hsq_le : ‖linearFeedback K₁ K₀ (x τ) τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ‖ ^ 2 ≤
        ((M_x + 1) * δ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    calc Optimization.weightedNormSq R
            (linearFeedback K₁ K₀ (x τ) τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ)
        ≤ ‖matCLM R‖ *
            ‖linearFeedback K₁ K₀ (x τ) τ - ucOptControl R B_p lam S₂ S₁ (x τ) τ‖ ^ 2 :=
          weightedNormSq_le_opNorm_mul_sq R _
      _ ≤ ‖matCLM R‖ * ((M_x + 1) * δ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (norm_nonneg _)
      _ = ‖matCLM R‖ * (M_x + 1) ^ 2 * δ ^ 2 := by ring
  have hint_ub := intervalIntegral.integral_mono_on hτ₀.2 hint_res
    (intervalIntegrable_const (μ := volume) (c := ‖matCLM R‖ * (M_x + 1) ^ 2 * δ ^ 2)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_ub
  refine ⟨sub_nonneg.mpr hlower, ?_⟩
  linarith only [hdecomp, hint_ub]

private lemma exists_linear_forward_ode_sol_Icc_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {τ₀ t₁ K_A K_g M_x0 : ℝ} (hτ : τ₀ ≤ t₁) (hKA : 0 ≤ K_A) (hKg : 0 ≤ K_g) (hMx0 : 0 ≤ M_x0)
    {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA_cont : ContinuousOn A (Icc τ₀ t₁)) (hg_cont : ContinuousOn g (Icc τ₀ t₁))
    (hA_bound : ∀ τ ∈ Icc τ₀ t₁, ‖A τ‖ ≤ K_A) (hg_bound : ∀ τ ∈ Icc τ₀ t₁, ‖g τ‖ ≤ K_g)
    {x₀ : E} (hx₀ : ‖x₀‖ ≤ M_x0) :
    ∃ x : ℝ → E,
      x τ₀ = x₀ ∧
      (∀ τ ∈ Icc τ₀ t₁, HasDerivAt x (A τ (x τ) + g τ) τ) ∧
      (∀ τ ∈ Icc τ₀ t₁, ‖x τ‖ ≤ (M_x0 + (t₁ - τ₀) * K_g) * Real.exp (K_A * (t₁ - τ₀))) := by
  let Aext : ℝ → E →L[ℝ] E := fun t ↦ A (Set.projIcc τ₀ t₁ hτ t)
  let gext : ℝ → E := fun t ↦ g (Set.projIcc τ₀ t₁ hτ t)
  have hAext_cont : Continuous Aext :=
    hA_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ Subtype.coe_prop (Set.projIcc τ₀ t₁ hτ t)
  have hgext_cont : Continuous gext :=
    hg_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ Subtype.coe_prop (Set.projIcc τ₀ t₁ hτ t)
  let f : ℝ → E → E := fun t z ↦ Aext t z + gext t
  have ha1 : τ₀ - 1 ≤ τ₀ := by linarith
  have hb1 : τ₀ ≤ t₁ + 1 := by linarith
  have hab1 : τ₀ - 1 ≤ t₁ + 1 := ha1.trans hb1
  have hA_meas : ∀ a b : ℝ, AEStronglyMeasurable Aext (volume.restrict (Icc a b)) :=
    fun _ _ ↦ hAext_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hAnorm_int : ∀ a b : ℝ, IntegrableOn (fun t ↦ ‖Aext t‖) (Icc a b) :=
    fun _ _ ↦ (continuous_norm.comp hAext_cont).continuousOn.integrableOn_Icc
  have hg_int : ∀ a b : ℝ, IntegrableOn gext (Icc a b) :=
    fun _ _ ↦ hgext_cont.continuousOn.integrableOn_Icc
  have hf1 : ODE.IsCaratheodoryLipschitzOn f (τ₀ - 1) τ₀ (fun t ↦ ‖Aext t‖) :=
    ODE.isCaratheodoryLipschitzOn_linear ha1 (hA_meas _ _) (hAnorm_int _ _) (hg_int _ _)
  have hf2 : ODE.IsCaratheodoryLipschitzOn f τ₀ (t₁ + 1) (fun t ↦ ‖Aext t‖) :=
    ODE.isCaratheodoryLipschitzOn_linear hb1 (hA_meas _ _) (hAnorm_int _ _) (hg_int _ _)
  let xBwd : ℝ → E := hf1.backwardSol x₀
  let xFwd : ℝ → E := hf2.forwardSol x₀
  let x : ℝ → E := fun t ↦ if t ≤ τ₀ then xBwd t else xFwd t
  have hx_τ₀ : x τ₀ = x₀ := by simp [x, xBwd]
  have hx_bwd_eq : EqOn x xBwd (Icc (τ₀ - 1) τ₀) := fun _ h ↦
    ite_eq_left_iff.mpr fun hn ↦ absurd h.2 hn
  have hx_fwd_eq : EqOn x xFwd (Icc τ₀ (t₁ + 1)) := fun t h ↦ by
    rcases eq_or_lt_of_le h.1 with rfl | hlt
    · simp [x, xBwd, xFwd]
    · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hlt)
  have hx_cont_all : ContinuousOn x (Icc (τ₀ - 1) (t₁ + 1)) := by
    rw [← Icc_union_Icc_eq_Icc ha1 hb1]
    exact ((hf1.continuousOn_backwardSol x₀).congr hx_bwd_eq).union_of_isClosed
      ((hf2.continuousOn_forwardSol x₀).congr hx_fwd_eq) isClosed_Icc isClosed_Icc
  have hx_int_eq1 : ∀ t ∈ Icc (τ₀ - 1) τ₀, x t = x₀ - ∫ s in t..τ₀, f s (x s) := by
    intro t h
    rw [hx_bwd_eq h]
    dsimp only [xBwd]
    rw [hf1.backwardSol_eq_sub_intervalIntegral x₀ t h]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le h.2] at hs
    rw [hx_bwd_eq ⟨h.1.trans hs.1, hs.2⟩]
  have hx_int_eq2 : ∀ t ∈ Icc τ₀ (t₁ + 1), x t = x₀ + ∫ s in τ₀..t, f s (x s) := by
    intro t h
    rw [hx_fwd_eq h]
    dsimp only [xFwd]
    rw [hf2.forwardSol_eq_add_intervalIntegral x₀ t h]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le h.1] at hs
    rw [hx_fwd_eq ⟨hs.1, hs.2.trans h.2⟩]
  have hf_cont_on : ContinuousOn (fun s ↦ f s (x s)) (Icc (τ₀ - 1) (t₁ + 1)) :=
    (hAext_cont.continuousOn.clm_apply hx_cont_all).add hgext_cont.continuousOn
  have hint_all : IntervalIntegrable (fun s ↦ f s (x s)) volume (τ₀ - 1) (t₁ + 1) :=
    ((uIcc_of_le hab1).symm ▸ hf_cont_on).intervalIntegrable
  have hmem_u : ∀ {s : ℝ}, s ∈ Icc (τ₀ - 1) (t₁ + 1) → s ∈ uIcc (τ₀ - 1) (t₁ + 1) := by
    intro s hs; rwa [uIcc_of_le hab1]
  have hx_fwd_all : ∀ t ∈ Icc (τ₀ - 1) (t₁ + 1),
      x t = x (τ₀ - 1) + ∫ s in (τ₀ - 1)..t, f s (x s) := by
    intro t h
    have h0 := hx_int_eq1 (τ₀ - 1) ⟨le_rfl, ha1⟩
    rcases le_total t τ₀ with ht0 | ht0
    · have ht_sub := hx_int_eq1 t ⟨h.1, ht0⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (hmem_u h)))
        (hint_all.mono_set (uIcc_subset_uIcc (hmem_u h) (hmem_u ⟨ha1, hb1⟩)))
      rw [h0, ht_sub, ← hadj]
      abel
    · have ht_sub := hx_int_eq2 t ⟨ht0, h.2⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (hmem_u ⟨ha1, hb1⟩)))
        (hint_all.mono_set (uIcc_subset_uIcc (hmem_u ⟨ha1, hb1⟩) (hmem_u h)))
      rw [h0, ht_sub, ← hadj]
      abel
  have hx_deriv : ∀ τ ∈ Icc τ₀ t₁, HasDerivAt x (A τ (x τ) + g τ) τ := by
    intro τ hτ_mem
    have hτ_int : τ ∈ Ioo (τ₀ - 1) (t₁ + 1) := ⟨by linarith [hτ_mem.1], by linarith [hτ_mem.2]⟩
    have hF_deriv : HasDerivAt (fun t ↦ x (τ₀ - 1) + ∫ s in (τ₀ - 1)..t, f s (x s))
        (f τ (x τ)) τ := by
      have hcont_at : ContinuousAt (fun s ↦ f s (x s)) τ :=
        (hf_cont_on τ (Ioo_subset_Icc_self hτ_int)).continuousAt
          (Icc_mem_nhds hτ_int.1 hτ_int.2)
      have hstrong : StronglyMeasurableAtFilter (fun s ↦ f s (x s)) (𝓝 τ) volume :=
        ⟨Ioo (τ₀ - 1) (t₁ + 1), Ioo_mem_nhds hτ_int.1 hτ_int.2,
          (hf_cont_on.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      have hint_τ : IntervalIntegrable (fun s ↦ f s (x s)) volume (τ₀ - 1) τ :=
        hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (hmem_u (Ioo_subset_Icc_self hτ_int)))
      simpa using (intervalIntegral.integral_hasDerivAt_right hint_τ hstrong hcont_at).const_add
        (x (τ₀ - 1))
    have hderiv_f : HasDerivAt x (f τ (x τ)) τ := by
      refine hF_deriv.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hτ_int.1 hτ_int.2] with t ht_mem
      exact hx_fwd_all t (Ioo_subset_Icc_self ht_mem)
    simpa [f, Aext, gext, Set.projIcc_of_mem hτ hτ_mem] using hderiv_f
  have hf_sub : ODE.IsCaratheodoryLipschitzOn f τ₀ t₁ (fun t ↦ ‖Aext t‖) :=
    ODE.isCaratheodoryLipschitzOn_linear hτ (hA_meas _ _) (hAnorm_int _ _) (hg_int _ _)
  have hx_cont_sub : ContinuousOn x (Icc τ₀ t₁) :=
    hx_cont_all.mono (Icc_subset_Icc (by linarith) (by linarith))
  have hx_int_sub : ∀ t ∈ Icc τ₀ t₁, x t = x τ₀ + ∫ s in τ₀..t, f s (x s) := fun t ht ↦ by
    rw [hx_τ₀]
    exact hx_int_eq2 t ⟨ht.1, by linarith [ht.2]⟩
  have hgron := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := fun _ _ ↦ (0 : E)) (x₂ := fun _ ↦ (0 : E))
    hf_sub hx_cont_sub continuousOn_const integrableOn_zero hx_int_sub (fun _ _ ↦ by simp)
  refine ⟨x, hx_τ₀, hx_deriv, fun τ hτ_mem ↦ ?_⟩
  have hgr := hgron τ hτ_mem
  simp only [sub_zero, hx_τ₀] at hgr
  have hg_pt : ∀ s ∈ Icc τ₀ τ, ‖f s 0‖ ≤ K_g := fun s hs ↦ by
    have hs' : s ∈ Icc τ₀ t₁ := ⟨hs.1, hs.2.trans hτ_mem.2⟩
    simpa [f, gext, Set.projIcc_of_mem hτ hs'] using hg_bound s hs'
  have hg_int_sub : IntervalIntegrable (fun s ↦ ‖f s 0‖) volume τ₀ τ := by
    have heq : (fun s ↦ ‖f s 0‖) = (fun s ↦ ‖gext s‖) := funext fun s ↦ by simp [f]
    rw [heq]
    exact (continuous_norm.comp hgext_cont).intervalIntegrable τ₀ τ
  have hg_le : (∫ s in τ₀..τ, ‖f s 0‖) ≤ (t₁ - τ₀) * K_g := by
    have h1 := intervalIntegral.integral_mono_on hτ_mem.1 hg_int_sub intervalIntegrable_const hg_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [hτ_mem.2]) hKg)
  have hA_pt : ∀ s ∈ Icc τ₀ τ, ‖Aext s‖ ≤ K_A := fun s hs ↦ by
    have hs' : s ∈ Icc τ₀ t₁ := ⟨hs.1, hs.2.trans hτ_mem.2⟩
    simpa [Aext, Set.projIcc_of_mem hτ hs'] using hA_bound s hs'
  have hA_int_sub : IntervalIntegrable (fun s ↦ ‖Aext s‖) volume τ₀ τ :=
    (continuous_norm.comp hAext_cont).intervalIntegrable τ₀ τ
  have hA_le : (∫ s in τ₀..τ, ‖Aext s‖) ≤ K_A * (t₁ - τ₀) := by
    have h1 := intervalIntegral.integral_mono_on hτ_mem.1 hA_int_sub intervalIntegrable_const hA_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans
      ((mul_le_mul_of_nonneg_right (by linarith [hτ_mem.2]) hKA).trans_eq (mul_comm _ _))
  have hleft : ‖x₀‖ + ∫ s in τ₀..τ, ‖f s 0‖ ≤ M_x0 + (t₁ - τ₀) * K_g := by linarith
  have hexp : Real.exp (∫ s in τ₀..τ, ‖Aext s‖) ≤ Real.exp (K_A * (t₁ - τ₀)) :=
    Real.exp_le_exp.mpr hA_le
  exact hgr.trans (mul_le_mul hleft hexp (Real.exp_pos _).le (by positivity))

/-- **Trajectory-free `O(δ ^ 2)` quadratic value sensitivity around the unconstrained optimal
policy**: given `IsUnconstrainedLQTSol` for `(S₂, S₁, S₀)` and
`IsPolicyEvalSol` for `δ`-perturbed continuous gains `(K₁_hat, K₀_hat)` (`δ ∈ [0, 1]`) satisfying
`‖matCLM (K₁_hat τ - ucGainK1 R B_p lam S₂ τ)‖ ≤ C₁ * δ` and
`‖K₀_hat τ - ucGainK0 R B_p lam S₁ τ‖ ≤ C₀ * δ` on `[τ₀, t₁]`, constructing the closed-loop
Carathéodory trajectory `x` starting from `x₀` (`‖x₀‖ ≤ M_x0`) and combining
`lqtCost_eq_quadValue_of_isPolicyEvalSol`, `quadValue_le_lqtCost_of_isUnconstrainedLQTSol`, and
`lqtCost_sub_quadValue_le_sq_of_gain_bound` yields an explicit uniform constant `C ≥ 0`
(independent of `δ` and `x₀`) such that
`0 ≤ quadValue S₂_hat S₁_hat S₀_hat x₀ τ₀ - quadValue S₂ S₁ S₀ x₀ τ₀` and
`|quadValue S₂_hat S₁_hat S₀_hat x₀ τ₀ - quadValue S₂ S₁ S₀ x₀ τ₀| ≤ C * δ ^ 2`. -/
theorem quadValue_sub_quadValue_uc_le_sq {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {t₀ t₁ τ₀ M_S2 M_S1 C₁ C₀ M_x0 δ : ℝ}
    {S₂ S₂_hat : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ}
    {S₁ S₁_hat : ℝ → EuclideanSpace ℝ (Fin n_x)} {S₀ S₀_hat : ℝ → ℝ}
    {K₁_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {K₀_hat : ℝ → EuclideanSpace ℝ (Fin n_u)}
    (ht : t₀ ≤ t₁) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hMx0 : 0 ≤ M_x0)
    (hR : R.PosDef) (hQ : Q.IsSymm)
    (hSol : IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d t₀ t₁ S₂ S₁ S₀)
    (hSol_hat : IsPolicyEvalSol Q_f Q R A_p B_p lam x_d t₀ t₁
      K₁_hat K₀_hat S₂_hat S₁_hat S₀_hat)
    (hxd_cont : ContinuousOn x_d (Icc t₀ t₁)) (hτ₀ : τ₀ ∈ Icc t₀ t₁)
    (hK₁_cont : ContinuousOn K₁_hat (Icc τ₀ t₁))
    (hK₀_cont : ContinuousOn K₀_hat (Icc τ₀ t₁))
    (hS₂_bound : ∀ τ ∈ Icc τ₀ t₁, ‖matCLM (S₂ τ)‖ ≤ M_S2)
    (hS₁_bound : ∀ τ ∈ Icc τ₀ t₁, ‖S₁ τ‖ ≤ M_S1)
    (hK₁_bound : ∀ τ ∈ Icc τ₀ t₁, ‖matCLM (K₁_hat τ - ucGainK1 R B_p lam S₂ τ)‖ ≤ C₁ * δ)
    (hK₀_bound : ∀ τ ∈ Icc τ₀ t₁, ‖K₀_hat τ - ucGainK0 R B_p lam S₁ τ‖ ≤ C₀ * δ) :
    let B_eff := effInputMatrix B_p lam
    let M_K1 := ‖matCLM (R⁻¹ * B_effᵀ)‖ * M_S2
    let M_K0 := ‖matCLM (R⁻¹ * B_effᵀ)‖ * M_S1
    let K_A := ‖matCLM A_p‖ + ‖matCLM B_eff‖ * (M_K1 + C₁)
    let K_g := ‖matCLM B_eff‖ * (M_K0 + C₀)
    let M_x := (M_x0 + (t₁ - τ₀) * K_g) * Real.exp (K_A * (t₁ - τ₀))
    let C := (t₁ - τ₀) * ‖matCLM R‖ * (M_x + 1) ^ 2 * (max C₁ C₀) ^ 2
    0 ≤ C ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin n_x), ‖x₀‖ ≤ M_x0 →
        0 ≤ quadValue S₂_hat S₁_hat S₀_hat x₀ τ₀ - quadValue S₂ S₁ S₀ x₀ τ₀ ∧
        |quadValue S₂_hat S₁_hat S₀_hat x₀ τ₀ - quadValue S₂ S₁ S₀ x₀ τ₀| ≤ C * δ ^ 2 := by
  intro B_eff M_K1 M_K0 K_A K_g M_x C
  have hτ₀_le : τ₀ ≤ t₁ := hτ₀.2
  have hτ₀_mem : τ₀ ∈ Icc τ₀ t₁ := ⟨le_rfl, hτ₀_le⟩
  have hMS2_nn : 0 ≤ M_S2 := (norm_nonneg _).trans (hS₂_bound τ₀ hτ₀_mem)
  have hMS1_nn : 0 ≤ M_S1 := (norm_nonneg _).trans (hS₁_bound τ₀ hτ₀_mem)
  have hMK1_nn : 0 ≤ M_K1 := mul_nonneg (norm_nonneg _) hMS2_nn
  have hMK0_nn : 0 ≤ M_K0 := mul_nonneg (norm_nonneg _) hMS1_nn
  have hKA_nn : 0 ≤ K_A := by dsimp only [K_A]; positivity
  have hKg_nn : 0 ≤ K_g := by dsimp only [K_g]; positivity
  have hT_nn : 0 ≤ t₁ - τ₀ := sub_nonneg.mpr hτ₀_le
  have hMx_nn : 0 ≤ M_x := by dsimp only [M_x]; positivity
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hK₁_ub : ∀ τ ∈ Icc τ₀ t₁, ‖matCLM (K₁_hat τ)‖ ≤ M_K1 + C₁ := fun τ hτ ↦ by
    have huc : ‖matCLM (ucGainK1 R B_p lam S₂ τ)‖ ≤ M_K1 := by
      rw [ucGainK1_def, norm_matCLM_neg]
      exact norm_matCLM_mul2_bound le_rfl (hS₂_bound τ hτ)
    have h1 := norm_matCLM_add_le (K₁_hat τ - ucGainK1 R B_p lam S₂ τ) (ucGainK1 R B_p lam S₂ τ)
    rw [sub_add_cancel] at h1
    have h2 : C₁ * δ ≤ C₁ := by simpa using mul_le_mul_of_nonneg_left hδ₁ hC₁
    linarith [hK₁_bound τ hτ]
  have hK₀_ub : ∀ τ ∈ Icc τ₀ t₁, ‖K₀_hat τ‖ ≤ M_K0 + C₀ := fun τ hτ ↦ by
    have huc : ‖ucGainK0 R B_p lam S₁ τ‖ ≤ M_K0 := by
      rw [ucGainK0_def, norm_neg]
      exact (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_left (hS₁_bound τ hτ)
        (norm_nonneg _))
    have h1 := norm_add_le (K₀_hat τ - ucGainK0 R B_p lam S₁ τ) (ucGainK0 R B_p lam S₁ τ)
    rw [sub_add_cancel] at h1
    have h2 : C₀ * δ ≤ C₀ := by simpa using mul_le_mul_of_nonneg_left hδ₁ hC₀
    linarith [hK₀_bound τ hτ]
  let A_cl : ℝ → EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x) :=
    fun τ ↦ matCLM (closedLoopMatrix A_p B_p lam K₁_hat τ)
  let g_cl : ℝ → EuclideanSpace ℝ (Fin n_x) := fun τ ↦ B_eff.toEuclideanLin (K₀_hat τ)
  have hA_cont : ContinuousOn A_cl (Icc τ₀ t₁) := by
    refine continuous_matCLM.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    change ContinuousOn (fun τ ↦ A_p i j + ∑ k : Fin n_u, B_eff i k * K₁_hat τ k j) (Icc τ₀ t₁)
    refine continuousOn_const.add ?_
    refine Finset.induction_on (Finset.univ : Finset (Fin n_u))
      (by simpa using continuousOn_const) fun k S hk ih ↦ ?_
    exact ((continuousOn_const.mul
      ((continuousOn_pi.mp (continuousOn_pi.mp hK₁_cont k)) j)).add ih).congr
      fun τ _ ↦ Finset.sum_insert hk
  have hg_cont : ContinuousOn g_cl (Icc τ₀ t₁) :=
    (matCLM B_eff).continuous.comp_continuousOn hK₀_cont
  have hA_bound : ∀ τ ∈ Icc τ₀ t₁, ‖A_cl τ‖ ≤ K_A := fun τ hτ ↦ by
    dsimp only [A_cl, K_A]
    rw [closedLoopMatrix_def]
    exact (norm_matCLM_add_le A_p (B_eff * K₁_hat τ)).trans
      (add_le_add_right (norm_matCLM_mul2_bound le_rfl (hK₁_ub τ hτ)) _)
  have hg_bound : ∀ τ ∈ Icc τ₀ t₁, ‖g_cl τ‖ ≤ K_g := fun τ hτ ↦
    (norm_toEuclideanLin_le B_eff (K₀_hat τ)).trans
      (mul_le_mul_of_nonneg_left (hK₀_ub τ hτ) (norm_nonneg _))
  have hR_sym : R.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have hsub : Icc τ₀ t₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_left hτ₀.1
  have hSol_hat_sub :
      IsPolicyEvalSol Q_f Q R A_p B_p lam x_d τ₀ t₁ K₁_hat K₀_hat S₂_hat S₁_hat S₀_hat :=
    ⟨fun τ hτ ↦ hSol_hat.1 τ (hsub hτ), fun τ hτ ↦ hSol_hat.2.1 τ (hsub hτ),
      fun τ hτ ↦ hSol_hat.2.2.1 τ (hsub hτ), fun τ hτ ↦ hSol_hat.2.2.2.1 τ (hsub hτ),
      hSol_hat.2.2.2.2⟩
  refine ⟨hC_nn, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨x, hx_τ₀, hx_ode, hx_bound⟩ := exists_linear_forward_ode_sol_Icc_bound hτ₀_le
    hKA_nn hKg_nn hMx0 hA_cont hg_cont hA_bound hg_bound hx₀
  have hx_deriv : ∀ τ ∈ Icc τ₀ t₁,
      HasDerivAt x (linearPlantRHS A_p B_p lam (x τ) (linearFeedback K₁_hat K₀_hat (x τ) τ)) τ :=
    fun τ hτ ↦ by
      refine (hx_ode τ hτ).congr_deriv ?_
      simp only [A_cl, g_cl, closedLoopMatrix_def, linearPlantRHS_def, linearFeedback_def,
        matCLM_apply, map_add, LinearMap.add_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_mul_same, LinearMap.comp_apply, B_eff]
      abel
  have hx_cont : ContinuousOn x (Icc τ₀ t₁) :=
    fun τ hτ ↦ (hx_deriv τ hτ).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn (fun s ↦ linearFeedback K₁_hat K₀_hat (x s) s) (Icc τ₀ t₁) :=
    (ContinuousOn.clm_apply (continuous_matCLM.comp_continuousOn hK₁_cont) hx_cont).add hK₀_cont
  have hlqt_eq :
      lqtCost Q_f Q R x_d τ₀ t₁ x (fun s ↦ linearFeedback K₁_hat K₀_hat (x s) s) =
        quadValue S₂_hat S₁_hat S₀_hat x₀ τ₀ := by
    have h := lqtCost_eq_quadValue_of_isPolicyEvalSol hτ₀_le hQ hR_sym hK₁_cont hK₀_cont
      (hxd_cont.mono hsub) hSol_hat_sub hx_deriv hτ₀_mem
    rwa [hx_τ₀] at h
  have hlower := quadValue_le_lqtCost_of_isUnconstrainedLQTSol ht hR hQ hSol hxd_cont hτ₀
    hu_cont hx_deriv
  rw [hx_τ₀, hlqt_eq] at hlower
  have hCK : 0 ≤ max C₁ C₀ := hC₁.trans (le_max_left C₁ C₀)
  have hgap := lqtCost_sub_quadValue_le_sq_of_gain_bound ht (mul_nonneg hCK hδ₀) hR hQ hSol
    hxd_cont hτ₀ hK₁_cont hK₀_cont hx_deriv
    (fun τ hτ ↦ (hK₁_bound τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₀) hδ₀))
    (fun τ hτ ↦ (hK₀_bound τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₀) hδ₀))
    hx_bound
  rw [hx_τ₀, hlqt_eq] at hgap
  have hnonneg : 0 ≤ quadValue S₂_hat S₁_hat S₀_hat x₀ τ₀ - quadValue S₂ S₁ S₀ x₀ τ₀ :=
    sub_nonneg.mpr hlower
  have hrew : (t₁ - τ₀) * ‖matCLM R‖ * (M_x + 1) ^ 2 * (max C₁ C₀ * δ) ^ 2 = C * δ ^ 2 := by
    dsimp only [C]; ring
  refine ⟨hnonneg, ?_⟩
  rw [abs_of_nonneg hnonneg]
  linarith [hgap.2, hrew]

end Papers.arxiv_2303_06221
