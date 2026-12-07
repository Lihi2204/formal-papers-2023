module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarit Khirirat, Eduard Gorbunov, Samuel
   Horváth, Rustem Islamov, Fakhri Karray, Peter Richtárik, "Clip21: Error Feedback for Gradient
   Clipping", arXiv:2305.18929 (v1), https://arxiv.org/abs/2305.18929. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18929.MultiNodeLyapunov

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Multi-Node `Clip21-GD`: Lyapunov Descent, Finite-Time Deactivation, and Convergence

Formalization, under standard Lean axioms, of the repaired multi-node `Clip21-GD` Lyapunov
descent lemmas, per-client finite-time clipping deactivation, and `O(1 / K)` convergence rate
(`arXiv:2305.18929v1`).

## Main declarations

* `Papers.arxiv_2305_18929.multiNodeClip21_descent`,
  `Papers.arxiv_2305_18929.multiNodeClip21_descent_explicit`: repaired Lyapunov descent lemmas
  with guarded and explicit closed-form stepsizes.
* `Papers.arxiv_2305_18929.multiNodeClip21_inactive_of_norm_le`,
  `Papers.arxiv_2305_18929.multiNodeClip21_inactive_of_le_steps`,
  `Papers.arxiv_2305_18929.multiNodeClip21_finite_time_no_clipping`: finite-time deactivation
  of clipping per client `i`.
* `Papers.arxiv_2305_18929.multiNodeClip21_convergence`,
  `Papers.arxiv_2305_18929.multiNodeClip21_convergence_succ`: `O(1 / K)` convergence rates
  under uniform iterate selection over `{x_0, ..., x_{K-1}}` and `{x_0, ..., x_K}`.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`):

* Section 5.2 (Lemma 5.4, lines 492–507) and Appendix I.2: `multiNodeClip21_descent`,
  `multiNodeClip21_descent_explicit`.
* Section 5.2 (Proposition 5.5, lines 511–518) and Appendix J:
  `multiNodeClip21_inactive_of_norm_le`, `multiNodeClip21_inactive_of_le_steps`,
  `multiNodeClip21_finite_time_no_clipping`.
* Section 5.2 (Theorem 5.6, first bound, lines 522–534) and Appendix K:
  `multiNodeClip21_convergence`, `multiNodeClip21_convergence_succ`.

## Formalization Notes

* In Lemma 5.4, Equation (13) (lines 499–506 of `Clip21-neurIPS.tex`), replacing the implicit
  condition `γ ≤ φ_0 / (B - τ)^2` (refuted when `F_0 = 0` and `(B - τ)^2 > c_η * D_0^2` by
  `not_exists_pos_stepsize_multiNode_literal`) by `B ≤ τ ∨ γ * (B - τ)^2 ≤ φ_0` in
  `multiNodeClip21_descent` — or the explicit closed-form condition
  `B ≤ τ ∨ (B - τ)^2 ≤ c_η * D_0^2 ∨ γ ≤ F_0 / ((B - τ)^2 - c_η * D_0^2)` in
  `multiNodeClip21_descent_explicit` — restores feasibility and the full descent proof.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

/-! ### Repaired multi-node descent, finite-time deactivation, and convergence -/

section MultiNodeConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma multiNode_norm_grad_sub_vel_succ_sq_le {n : ℕ} (hn : 0 < n)
    {f : Fin n → E → ℝ} {L_i : Fin n → ℝ} {LMax γ τ : ℝ} (hτ : 0 < τ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax) (x₀ : E) (vInit : Fin n → E) (k : ℕ)
    (hk_bound : ∀ i : Fin n,
      ‖gradient (f i) (multiNodeIter f γ τ x₀ vInit (k + 1)) -
        multiNodeVel f γ τ x₀ vInit k i‖ ≤
      max (multiNodeMaxGradNorm hn f x₀) τ) (i : Fin n) :
    let η := multiNodeEta hn f τ x₀
    let x := multiNodeIter f γ τ x₀ vInit k
    let xNext := multiNodeIter f γ τ x₀ vInit (k + 1)
    let v := multiNodeVel f γ τ x₀ vInit k
    let vNext := multiNodeVel f γ τ x₀ vInit (k + 1)
    ‖gradient (f i) xNext - vNext i‖ ^ 2 ≤
      (1 - η) * (1 - η / 2) * ‖gradient (f i) x - v i‖ ^ 2 +
        (1 + 2 / η) * (1 - η) ^ 2 * LMax ^ 2 * ‖xNext - x‖ ^ 2 := by
  intro η x xNext v vNext
  set u : E := gradient (f i) xNext - v i
  have hη_pos : 0 < η := multiNodeEta_pos hn f hτ x₀
  have hη_le : η ≤ 1 := multiNodeEta_le_one hn f hτ.le x₀
  have hclip_sq : ‖u - clip τ u‖ ^ 2 ≤ (1 - η) ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sub_clip_sq_eq hτ.le u]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hη_le_cf : η ≤ clipFactor τ u := by
      set B : ℝ := multiNodeMaxGradNorm hn f x₀
      by_cases hBτ : B ≤ τ
      · dsimp only [η]; rw [multiNodeEta_of_le hn hBτ,
          clipFactor_of_norm_le ((hk_bound i).trans (max_le hBτ le_rfl))]
      · dsimp only [η]; rw [multiNodeEta_of_lt hn (not_le.1 hBτ)]
        have hcf := clipFactor_le_clipFactor hτ.le
          ((hk_bound i).trans (max_le le_rfl (not_le.1 hBτ).le))
        rwa [ite_eq_right_iff.2 fun h ↦ absurd h hBτ] at hcf
    exact pow_le_pow_left₀ (sub_nonneg.2 (clipFactor_le_one hτ.le u)) (by linarith) 2
  have hyoung : ‖u‖ ^ 2 ≤ (1 + η / 2) * ‖gradient (f i) x - v i‖ ^ 2 +
      (1 + 2 / η) * LMax ^ 2 * ‖xNext - x‖ ^ 2 := by
    have hy := norm_add_sq_le_young (half_pos hη_pos)
      (gradient (f i) x - v i) (gradient (f i) xNext - gradient (f i) x)
    rw [show (gradient (f i) x - v i) + (gradient (f i) xNext - gradient (f i) x) = u by
      dsimp only [u]; abel] at hy
    have hgrad_sq : ‖gradient (f i) xNext - gradient (f i) x‖ ^ 2 ≤ LMax ^ 2 * ‖xNext - x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (((hf_i i).lipschitz xNext x).trans
        (mul_le_mul_of_nonneg_right (hLMax i) (norm_nonneg _))) 2).trans_eq (by ring)
    have hmul_lip : (1 + (η / 2)⁻¹) * ‖gradient (f i) xNext - gradient (f i) x‖ ^ 2 ≤
        (1 + 2 / η) * LMax ^ 2 * ‖xNext - x‖ ^ 2 := by
      rw [show (η / 2)⁻¹ = 2 / η by field_simp, mul_assoc]
      exact mul_le_mul_of_nonneg_left hgrad_sq (by positivity)
    linarith
  have hnn : 0 ≤ (1 - η) * η ^ 2 / 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hη_le) (sq_nonneg η)) zero_le_two
  have hcoef1 : (1 - η) ^ 2 * (1 + η / 2) ≤ (1 - η) * (1 - η / 2) := by
    linarith [show (1 - η) * (1 - η / 2) - (1 - η) ^ 2 * (1 + η / 2) =
      (1 - η) * η ^ 2 / 2 by ring]
  rw [show gradient (f i) xNext - vNext i = u - clip τ u by
    dsimp only [u, vNext]; rw [multiNodeVel_succ_apply]; abel]
  calc ‖u - clip τ u‖ ^ 2 ≤ (1 - η) ^ 2 * ‖u‖ ^ 2 := hclip_sq
    _ ≤ (1 - η) ^ 2 * ((1 + η / 2) * ‖gradient (f i) x - v i‖ ^ 2 +
          (1 + 2 / η) * LMax ^ 2 * ‖xNext - x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hyoung (sq_nonneg _)
    _ = ((1 - η) ^ 2 * (1 + η / 2)) * ‖gradient (f i) x - v i‖ ^ 2 +
          (1 + 2 / η) * (1 - η) ^ 2 * LMax ^ 2 * ‖xNext - x‖ ^ 2 := by ring
    _ ≤ (1 - η) * (1 - η / 2) * ‖gradient (f i) x - v i‖ ^ 2 +
          (1 + 2 / η) * (1 - η) ^ 2 * LMax ^ 2 * ‖xNext - x‖ ^ 2 := by gcongr

private lemma multiNode_lyapunov_succ_le_of_norm_le {n : ℕ} (hn : 0 < n)
    {f : Fin n → E → ℝ} {L_i : Fin n → ℝ} {L LMax fInf γ τ : ℝ}
    (hτ : 0 < τ) (hL : 0 < L) (hLMax : 0 < LMax) (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax_i : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (x₀ : E) (vInit : Fin n → E) (k : ℕ)
    (hγ_quad : γ ≤ ((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 *
      (2 * ((1 - multiNodeEta hn f τ x₀) ^ 2 * (1 + 2 / multiNodeEta hn f τ x₀)) /
        (1 - (1 - multiNodeEta hn f τ x₀) * (1 - multiNodeEta hn f τ x₀ / 2)) *
        (LMax / L) ^ 2))))
    (hk_bound : ∀ i : Fin n,
      ‖gradient (f i) (multiNodeIter f γ τ x₀ vInit (k + 1)) -
        multiNodeVel f γ τ x₀ vInit k i‖ ≤ max (multiNodeMaxGradNorm hn f x₀) τ) :
    multiNodeLyapunov hn f fInf γ τ x₀ vInit (k + 1) ≤
      multiNodeLyapunov hn f fInf γ τ x₀ vInit k -
        γ / 2 * ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
          (multiNodeIter f γ τ x₀ vInit k)‖ ^ 2 := by
  set F : E → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
  set η : ℝ := multiNodeEta hn f τ x₀
  set A : ℝ := multiNodeLyapunovCoeff η γ
  set x := multiNodeIter f γ τ x₀ vInit k
  set xNext := multiNodeIter f γ τ x₀ vInit (k + 1)
  set v := multiNodeVel f γ τ x₀ vInit k
  set vNext := multiNodeVel f γ τ x₀ vInit (k + 1)
  set vAvg := multiNodeAvgVel f γ τ x₀ vInit k
  set S : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) x - v i‖ ^ 2
  set SNext : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) xNext - vNext i‖ ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hη_pos : 0 < η := multiNodeEta_pos hn f hτ x₀
  have hη_le : η ≤ 1 := multiNodeEta_le_one hn f hτ.le x₀
  have hA_nn : 0 ≤ A := multiNodeLyapunovCoeff_nonneg hη_pos hη_le hγ_pos.le
  have hF_desc := descent_inexact_step hγ_pos hf x vAvg
  dsimp only at hF_desc
  rw [show x - γ • vAvg = xNext from (multiNodeIter_succ f γ τ x₀ vInit k).symm] at hF_desc
  have hgrad_err : ‖gradient F x - vAvg‖ ^ 2 ≤ S := by
    rw [show gradient F x - vAvg = (n : ℝ)⁻¹ • ∑ i : Fin n, (gradient (f i) x - v i) by
      dsimp only [vAvg]
      rw [PaperLib.Optimization.gradient_avg f
          (fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (hf_i i) x),
        multiNodeAvgVel_def, ← smul_sub, ← Finset.sum_sub_distrib]]
    exact norm_avg_sq_le_avg_norm_sq hn (fun i ↦ gradient (f i) x - v i)
  have herr_avg : SNext ≤
      (1 - η) * (1 - η / 2) * S + (1 + 2 / η) * (1 - η) ^ 2 * LMax ^ 2 * ‖xNext - x‖ ^ 2 := by
    have hs : ∑ i : Fin n, ‖gradient (f i) xNext - vNext i‖ ^ 2 ≤
        ∑ i : Fin n, ((1 - η) * (1 - η / 2) * ‖gradient (f i) x - v i‖ ^ 2 +
          (1 + 2 / η) * (1 - η) ^ 2 * LMax ^ 2 * ‖xNext - x‖ ^ 2) :=
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        multiNode_norm_grad_sub_vel_succ_sq_le hn hτ hf_i hLMax_i x₀ vInit k hk_bound i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hn_pos.le)).trans_eq
      (by dsimp only [S]; field_simp [hn_pos.ne'])
  have hA_err := mul_le_mul_of_nonneg_left herr_avg hA_nn
  have h3η : 3 - η ≠ 0 := by linarith
  have hcancel : (γ / 2) * S + A * ((1 - η) * (1 - η / 2) * S +
      (1 + 2 / η) * (1 - η) ^ 2 * LMax ^ 2 * ‖xNext - x‖ ^ 2) =
      A * S + A * ((1 + 2 / η) * (1 - η) ^ 2 * LMax ^ 2) * ‖xNext - x‖ ^ 2 := by
    have h1 : γ / 2 + A * ((1 - η) * (1 - η / 2)) = A := by
      dsimp only [A]
      rw [multiNodeLyapunovCoeff_def, show 2 * (1 - (1 - η) * (1 - η / 2)) = η * (3 - η) by ring]
      field_simp [hη_pos.ne', h3η]; ring
    calc (γ / 2) * S + A * ((1 - η) * (1 - η / 2) * S +
          (1 + 2 / η) * (1 - η) ^ 2 * LMax ^ 2 * ‖xNext - x‖ ^ 2)
        = (γ / 2 + A * ((1 - η) * (1 - η / 2))) * S +
          A * ((1 + 2 / η) * (1 - η) ^ 2 * LMax ^ 2) * ‖xNext - x‖ ^ 2 := by ring
      _ = A * S + A * ((1 + 2 / η) * (1 - η) ^ 2 * LMax ^ 2) * ‖xNext - x‖ ^ 2 := by rw [h1]
  set β₁ : ℝ := 2 * ((1 - η) ^ 2 * (1 + 2 / η)) /
    (1 - (1 - η) * (1 - η / 2)) * (LMax / L) ^ 2
  have hden1_pos : 0 < 1 - (1 - η) * (1 - η / 2) := by
    linarith [two_mul_eta_le_denom hη_pos hη_le]
  have hβ₁_nn : 0 ≤ β₁ := by positivity
  have hγ_quad2 : γ ≤ 2 / (L * (2 + Real.sqrt (2 ^ 2 + 4 * β₁))) := by
    have hnum_le : (1 - 1 / Real.sqrt 2) / L ≤ 1 / L :=
      div_le_div_of_nonneg_right (by linarith [show 0 < 1 / Real.sqrt 2 by positivity]) hL.le
    have hstep1 : γ ≤ (1 / L) / (1 + Real.sqrt (1 + β₁)) :=
      (hγ_quad.trans (div_le_div_of_nonneg_right hnum_le (by positivity))).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (add_le_add_right (Real.sqrt_le_sqrt (by linarith)) 1))
    have hsqrt_eq : Real.sqrt (2 ^ 2 + 4 * β₁) = 2 * Real.sqrt (1 + β₁) := by
      rw [show (2 : ℝ) ^ 2 + 4 * β₁ = 2 ^ 2 * (1 + β₁) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    rwa [show 2 / (L * (2 + Real.sqrt (2 ^ 2 + 4 * β₁))) =
        (1 / L) / (1 + Real.sqrt (1 + β₁)) by
      rw [hsqrt_eq]; have hne : 1 + Real.sqrt (1 + β₁) ≠ 0 := by positivity
      field_simp [hL.ne', hne]]
  have hquad := stepsize_quadratic_bound hL (by norm_num : (0 : ℝ) ≤ 2) hβ₁_nn
    (by positivity) hγ_pos hγ_quad2
  have hstep_le : A * ((1 + 2 / η) * (1 - η) ^ 2 * LMax ^ 2) * ‖xNext - x‖ ^ 2 ≤
      (1 / (2 * γ) - L / 2) * ‖xNext - x‖ ^ 2 := by
    have hid : 1 / (2 * γ) - L / 2 - A * ((1 + 2 / η) * (1 - η) ^ 2 * LMax ^ 2) =
        1 / (4 * γ) + (1 / 4) * (1 / γ - 2 * L - γ * β₁ * L ^ 2) := by
      dsimp only [A, β₁]
      rw [multiNodeLyapunovCoeff_def, show 2 * (1 - (1 - η) * (1 - η / 2)) = η * (3 - η) by ring,
        show 1 - (1 - η) * (1 - η / 2) = η * (3 - η) / 2 by ring]
      field_simp [hγ_pos.ne', hL.ne', hη_pos.ne', h3η]; ring
    exact mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ 1 / (4 * γ) by positivity]) (sq_nonneg _)
  have hmul_g := mul_le_mul_of_nonneg_left hgrad_err (by positivity : 0 ≤ γ / 2)
  have hA1 : A * (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) xNext - vNext i‖ ^ 2 = A * SNext := by
    dsimp only [SNext]; ring
  have hA2 : A * (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) x - v i‖ ^ 2 = A * S := by
    dsimp only [S]; ring
  rw [multiNodeLyapunov_def, multiNodeLyapunov_def, hA1, hA2]
  dsimp only [F, x, xNext] at hF_desc hmul_g ⊢
  linarith

private lemma multiNode_core_invariant {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax fInf γ τ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hLMax : 0 < LMax)
    (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax_i : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) (x₀ : E)
    (hB_cond : multiNodeMaxGradNorm hn f x₀ ≤ τ ∨
      γ * (multiNodeMaxGradNorm hn f x₀ - τ) ^ 2 ≤
        multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0)
    (hγ_quad : γ ≤ ((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 *
      (2 * ((1 - multiNodeEta hn f τ x₀) ^ 2 * (1 + 2 / multiNodeEta hn f τ x₀)) /
        (1 - (1 - multiNodeEta hn f τ x₀) * (1 - multiNodeEta hn f τ x₀ / 2)) *
        (LMax / L) ^ 2))))
    (hγ_rad : 4 * LMax * Real.sqrt (γ * multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0) ≤
      τ / 2) :
    (∀ k : ℕ, multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) (k + 1) ≤
      multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) k -
        γ / 2 * ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
          (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k)‖ ^ 2) ∧
    (∀ k : ℕ, ∀ i : Fin n,
      ‖gradient (f i) (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k) -
        multiNodePrevVel f γ τ x₀ (fun _ ↦ 0) k i‖ ≤ τ →
      ‖gradient (f i) (multiNodeIter f γ τ x₀ (fun _ ↦ 0) (k + 1)) -
        multiNodeVel f γ τ x₀ (fun _ ↦ 0) k i‖ ≤ τ) ∧
    (∀ k : ℕ, ∀ i : Fin n,
      τ < ‖gradient (f i) (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k) -
        multiNodePrevVel f γ τ x₀ (fun _ ↦ 0) k i‖ →
      ‖gradient (f i) (multiNodeIter f γ τ x₀ (fun _ ↦ 0) (k + 1)) -
        multiNodeVel f γ τ x₀ (fun _ ↦ 0) k i‖ ≤
      ‖gradient (f i) (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k) -
        multiNodePrevVel f γ τ x₀ (fun _ ↦ 0) k i‖ - τ / 2) ∧
    (∀ k : ℕ, 0 ≤ multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) k) := by
  set F : E → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
  set B : ℝ := multiNodeMaxGradNorm hn f x₀
  set η : ℝ := multiNodeEta hn f τ x₀
  set x := multiNodeIter f γ τ x₀ (fun _ ↦ 0)
  set v := multiNodeVel f γ τ x₀ (fun _ ↦ 0)
  set vPrev := multiNodePrevVel f γ τ x₀ (fun _ ↦ 0)
  set vAvg := multiNodeAvgVel f γ τ x₀ (fun _ ↦ 0)
  set φ := multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0)
  have hη_pos : 0 < η := multiNodeEta_pos hn f hτ x₀
  have hη_le : η ≤ 1 := multiNodeEta_le_one hn f hτ.le x₀
  have hden1_pos : 0 < 1 - (1 - η) * (1 - η / 2) := by
    linarith [two_mul_eta_le_denom hη_pos hη_le]
  have hφ_nn : ∀ k : ℕ, 0 ≤ φ k := fun k ↦
    multiNodeLyapunov_nonneg hn hlow hγ_pos.le hτ x₀ (fun _ ↦ 0) k
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hγ_le_sub : γ ≤ (1 - 1 / Real.sqrt 2) / L := by
    have h1m_nn : 0 ≤ (1 - 1 / Real.sqrt 2) / L :=
      div_nonneg (by linarith [(div_lt_one (Real.sqrt_pos.2 two_pos)).2 hsqrt2_gt]) hL.le
    have hden_ge1 : 1 ≤ 1 + Real.sqrt (1 + 2 * (2 * ((1 - η) ^ 2 * (1 + 2 / η)) /
        (1 - (1 - η) * (1 - η / 2)) * (LMax / L) ^ 2)) := by
      linarith [Real.sqrt_nonneg (1 + 2 * (2 * ((1 - η) ^ 2 * (1 + 2 / η)) /
        (1 - (1 - η) * (1 - η / 2)) * (LMax / L) ^ 2))]
    exact (hγ_quad.trans (div_le_div_of_nonneg_left h1m_nn zero_lt_one hden_ge1)).trans
      (div_one _).le
  have hγ_le_one_div : γ ≤ 1 / L :=
    hγ_le_sub.trans (div_le_div_of_nonneg_right
      (by linarith [show 0 < 1 / Real.sqrt 2 by positivity]) hL.le)
  have hγ_le_two_div : γ ≤ 2 / L :=
    hγ_le_one_div.trans (div_le_div_of_nonneg_right one_le_two hL.le)
  have hLγ_le1 : L * γ ≤ 1 := (le_div_iff₀' hL).1 hγ_le_one_div
  have hLMax_vel_le : LMax * γ * (Real.sqrt (4 / γ * φ 0) + 2 * max 0 (B - τ)) ≤ τ / 2 := by
    have h1 : LMax * γ * Real.sqrt (4 / γ * φ 0) = 2 * LMax * Real.sqrt (γ * φ 0) := by
      rw [show 4 / γ * φ 0 = (2 / γ) ^ 2 * (γ * φ 0) by field_simp [hγ_pos.ne']; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      field_simp [hγ_pos.ne']
    have h2 : LMax * γ * (2 * max 0 (B - τ)) ≤ 2 * LMax * Real.sqrt (γ * φ 0) := by
      by_cases hBτ : B ≤ τ
      · rw [max_eq_left (sub_nonpos.2 hBτ), mul_zero, mul_zero]; positivity
      · have hτB : τ < B := not_le.1 hBτ
        rw [max_eq_right (sub_nonneg.2 hτB.le)]
        have hmul_sq : (γ * (B - τ)) ^ 2 ≤ γ * φ 0 :=
          (by ring : (γ * (B - τ)) ^ 2 = γ * (γ * (B - τ) ^ 2)).trans_le
            (mul_le_mul_of_nonneg_left (hB_cond.resolve_left hBτ) hγ_pos.le)
        exact (by ring : LMax * γ * (2 * (B - τ)) = 2 * LMax * (γ * (B - τ))).trans_le
          (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hmul_sq) (by positivity))
    linarith [show LMax * γ * (Real.sqrt (4 / γ * φ 0) + 2 * max 0 (B - τ)) =
      LMax * γ * Real.sqrt (4 / γ * φ 0) + LMax * γ * (2 * max 0 (B - τ)) by ring]
  have hinv : ∀ k : ℕ, φ k ≤ φ 0 ∧
      (∀ i : Fin n, ‖gradient (f i) (x k) - vPrev k i‖ ≤ max B τ) ∧
      ‖vAvg k‖ ≤ Real.sqrt (4 / γ * φ 0) + 2 * max 0 (B - τ) := by
    intro k; induction k with
    | zero =>
        refine ⟨le_rfl, fun i ↦ ?_, ?_⟩
        · simp only [x, vPrev, multiNodeIter_zero, multiNodePrevVel_zero, sub_zero]
          exact (norm_grad_le_multiNodeMaxGradNorm hn f x₀ i).trans (le_max_left B τ)
        · by_cases hBτ : B ≤ τ
          · rw [max_eq_left (sub_nonpos.2 hBτ), mul_zero, add_zero]
            exact multiNode_norm_avgVel_zero_le_of_le hn hτ hγ_pos hγ_le_two_div hf_i hf hlow hBτ
          · rw [max_eq_right (sub_nonneg.2 (not_le.1 hBτ).le)]
            exact multiNode_norm_avgVel_zero_le hn hτ hγ_pos hγ_le_two_div hf_i hf hlow
              (not_le.1 hBτ)
    | succ k ih =>
        rcases ih with ⟨hφk, hresk, hvk⟩
        have hres_succ : ∀ i : Fin n, ‖gradient (f i) (x (k + 1)) - v k i‖ ≤ max B τ := by
          intro i
          have hstep := multiNode_norm_grad_sub_vel_le hγ_pos.le hτ.le hf_i hLMax_i
            x₀ (fun _ ↦ 0) k i
          have hv_step : LMax * γ * ‖vAvg k‖ ≤ τ / 2 :=
            (mul_le_mul_of_nonneg_left hvk (mul_nonneg hLMax.le hγ_pos.le)).trans hLMax_vel_le
          by_cases hi : ‖gradient (f i) (x k) - vPrev k i‖ ≤ τ
          · rw [max_eq_left (sub_nonpos.2 hi), zero_add] at hstep
            exact hstep.trans (hv_step.trans (by linarith [le_max_right B τ]))
          · have hτ_lt : τ < ‖gradient (f i) (x k) - vPrev k i‖ := not_le.1 hi
            have hτB : τ < B := by
              by_contra hBτ; have hlt := hτ_lt.trans_le (hresk i)
              rw [max_eq_right (not_lt.1 hBτ)] at hlt; exact lt_irrefl τ hlt
            rw [max_eq_right (sub_nonneg.2 hτ_lt.le)] at hstep
            have hki_le : ‖gradient (f i) (x k) - vPrev k i‖ ≤ B := by
              simpa [max_eq_left hτB.le] using hresk i
            exact (by linarith : ‖gradient (f i) (x (k + 1)) - v k i‖ ≤ B).trans
              (le_max_left B τ)
        have hdesc_k : φ (k + 1) ≤ φ k - γ / 2 * ‖gradient F (x k)‖ ^ 2 :=
          multiNode_lyapunov_succ_le_of_norm_le hn hτ hL hLMax hγ_pos hf_i hLMax_i hf
            x₀ (fun _ ↦ 0) k hγ_quad hres_succ
        have hφ_succ : φ (k + 1) ≤ φ 0 := by
          linarith [show 0 ≤ γ / 2 * ‖gradient F (x k)‖ ^ 2 by positivity]
        have hgrad_prev : ‖gradient F (x k)‖ ≤ Real.sqrt (2 / γ * φ 0) :=
          multiNode_norm_grad_avg_le_sqrt hn hτ hγ_pos
            (by rw [le_div_iff₀ hγ_pos]; linarith) hf hlow hφk
        have hv_succ : ‖vAvg (k + 1)‖ ≤ Real.sqrt (4 / γ * φ 0) + 2 * max 0 (B - τ) := by
          by_cases hBτ : B ≤ τ
          · rw [max_eq_left (sub_nonpos.2 hBτ), mul_zero, add_zero]
            have hv_eq : vAvg (k + 1) = gradient F (x (k + 1)) := by
              dsimp only [vAvg]
              rw [multiNodeAvgVel_def,
                PaperLib.Optimization.gradient_avg f
                  (fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (hf_i i)
                    (x (k + 1)))]
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [multiNodeVel_succ_apply]
              rw [clip_of_norm_le ((hres_succ i).trans (max_le hBτ le_rfl)), add_sub_cancel]
            rw [hv_eq]
            exact multiNode_norm_grad_avg_le_sqrt hn hτ hγ_pos
              (by rw [le_div_iff₀ hγ_pos]; linarith) hf hlow hφ_succ
          · have hτB : τ < B := not_le.1 hBτ
            rw [max_eq_right (sub_nonneg.2 hτB.le)]
            have hact : ∀ i : Fin n, τ < ‖gradient (f i) (x (k + 1)) - v k i‖ →
                ‖gradient (f i) (x (k + 1)) - v k i‖ ≤ B := fun i _ ↦
              (hres_succ i).trans (max_le le_rfl hτB.le)
            have hvk' : ‖multiNodeAvgVel f γ τ x₀ (fun _ ↦ 0) k‖ ≤
                Real.sqrt (4 / γ * multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0) +
                  2 * (multiNodeMaxGradNorm hn f x₀ - τ) := by
              simpa [vAvg, φ, B, max_eq_right (sub_nonneg.2 hτB.le)] using hvk
            exact multiNode_norm_avgVel_succ_le hn hτ hL hγ_pos hγ_le_sub hf_i hf
              (fun _ ↦ 0) k hτB hact hvk' hgrad_prev
        exact ⟨hφ_succ, fun i ↦ by simpa [vPrev] using hres_succ i, hv_succ⟩
  refine ⟨fun k ↦ multiNode_lyapunov_succ_le_of_norm_le hn hτ hL hLMax hγ_pos hf_i hLMax_i hf
      x₀ (fun _ ↦ 0) k hγ_quad
      (fun i ↦ by simpa [x, vPrev, multiNodePrevVel_succ] using (hinv (k + 1)).2.1 i),
    fun k i hi ↦ ?_, fun k i hi ↦ ?_, hφ_nn⟩
  · have hstep := multiNode_norm_grad_sub_vel_le hγ_pos.le hτ.le hf_i hLMax_i x₀ (fun _ ↦ 0) k i
    have hv_step : LMax * γ * ‖vAvg k‖ ≤ τ / 2 :=
      (mul_le_mul_of_nonneg_left (hinv k).2.2 (mul_nonneg hLMax.le hγ_pos.le)).trans hLMax_vel_le
    rw [max_eq_left (sub_nonpos.2 hi), zero_add] at hstep; linarith
  · have hstep := multiNode_norm_grad_sub_vel_le hγ_pos.le hτ.le hf_i hLMax_i x₀ (fun _ ↦ 0) k i
    have hv_step : LMax * γ * ‖vAvg k‖ ≤ τ / 2 :=
      (mul_le_mul_of_nonneg_left (hinv k).2.2 (mul_nonneg hLMax.le hγ_pos.le)).trans hLMax_vel_le
    rw [max_eq_right (sub_nonneg.2 hi.le)] at hstep; linarith

private lemma multiNode_rad_bound_of_disj {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {fInf LMax γ τ : ℝ} (hτ : 0 < τ) (hLMax : 0 < LMax) (hγ_pos : 0 < γ)
    {x₀ : E} (hF₀ : 0 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf)
    (hγ_rad : (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) = 0 ∨
      γ ≤ τ ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
          Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
            Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) * τ /
              (2 * Real.sqrt (2 * multiNodeEta hn f τ x₀) * LMax))) ^ 2)) :
    4 * LMax * Real.sqrt (γ * multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0) ≤ τ / 2 := by
  set F₀ : ℝ := ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf
  set G₀ : ℝ := Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2)
  by_cases hzero : F₀ + G₀ = 0
  · have hG₀_nn : 0 ≤ G₀ := Real.sqrt_nonneg _
    have hF₀_eq : F₀ = 0 := by linarith
    have hG₀_eq : Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) = 0 := by
      linarith
    have hsum0 : (n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2 = 0 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (‖gradient (f i) x₀‖ - τ) ^ 2), hG₀_eq, zero_pow two_ne_zero]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hφ₀_eq : multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 = 0 := by
      rw [multiNodeLyapunov_zero]
      have herr0 : ∑ i : Fin n,
          ‖gradient (f i) x₀ - ((0 : E) + clip τ (gradient (f i) x₀ - 0))‖ ^ 2 = 0 := by
        have hmul : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) = 0 := by
          rw [hsum0]; ring
        rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnorm_eq : ‖gradient (f i) x₀‖ = τ := sub_eq_zero.1 <| sq_eq_zero_iff.1 <|
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).1 hmul i hi
        simp only [sub_zero, zero_add]
        rw [clip_of_norm_le hnorm_eq.le, sub_self, norm_zero, zero_pow two_ne_zero]
      change F₀ + multiNodeLyapunovCoeff (multiNodeEta hn f τ x₀) γ * (n : ℝ)⁻¹ *
          ∑ i : Fin n, ‖gradient (f i) x₀ - ((0 : E) + clip τ (gradient (f i) x₀ - 0))‖ ^ 2 = 0
      rw [hF₀_eq, herr0, mul_zero, add_zero]
    rw [hφ₀_eq, mul_zero, Real.sqrt_zero, mul_zero]; positivity
  · rcases hγ_rad with hzero' | hle
    · exact absurd hzero' hzero
    · exact multiNode_four_mul_LMax_mul_sqrt_le hn hτ hLMax hγ_pos hF₀
        (lt_of_le_of_ne (add_nonneg hF₀ (Real.sqrt_nonneg _)) (Ne.symm hzero)) hle

/-- **Repaired multi-node Lyapunov descent lemma:** under component `L_i`-smoothness, average
`L`-smoothness, lower bound `fInf`, and the guarded stepsize conditions (replacing the literal
implicit bound `γ ≤ φ_0 / (B - τ)^2` by `B ≤ τ ∨ γ * (B - τ)^2 ≤ φ_0`), every step satisfies
`φ_{k+1} ≤ φ_k - (γ / 2) * ‖gradient F x_k‖^2`. -/
theorem multiNodeClip21_descent {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax fInf γ τ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hLMax : 0 < LMax)
    (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax_i : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) (x₀ : E)
    (hB_cond : multiNodeMaxGradNorm hn f x₀ ≤ τ ∨
      γ * (multiNodeMaxGradNorm hn f x₀ - τ) ^ 2 ≤
        multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0)
    (hγ_quad : γ ≤ ((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 *
      (2 * ((1 - multiNodeEta hn f τ x₀) ^ 2 * (1 + 2 / multiNodeEta hn f τ x₀)) /
        (1 - (1 - multiNodeEta hn f τ x₀) * (1 - multiNodeEta hn f τ x₀ / 2)) *
        (LMax / L) ^ 2))))
    (hγ_rad : (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) = 0 ∨
      γ ≤ τ ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
          Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
            Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) * τ /
              (2 * Real.sqrt (2 * multiNodeEta hn f τ x₀) * LMax))) ^ 2))
    (k : ℕ) :
    multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) (k + 1) ≤
      multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) k -
        γ / 2 * ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
          (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k)‖ ^ 2 :=
  (multiNode_core_invariant hn hτ hL hLMax hγ_pos hf_i hLMax_i hf hlow x₀ hB_cond hγ_quad
    (multiNode_rad_bound_of_disj hn hτ hLMax hγ_pos (sub_nonneg.2 (hlow x₀)) hγ_rad)).1 k

/-- **Explicit closed-form multi-node descent lemma:** replaces `γ * (B - τ)^2 ≤ φ_0` by the
explicit `γ`-free condition `B ≤ τ ∨ (B - τ)^2 ≤ c_η * D_0^2 ∨ γ ≤ F_0 / ((B - τ)^2 - c_η * D_0^2)`
with `c_η = (2 * (1 - (1 - η) * (1 - η / 2)))⁻¹` and
`D_0^2 = (n : ℝ)⁻¹ * ∑ i, max 0 (‖gradient (f i) x_0‖ - τ)^2`. -/
theorem multiNodeClip21_descent_explicit {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax fInf γ τ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hLMax : 0 < LMax)
    (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax_i : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) (x₀ : E)
    (hB_exp :
      let B := multiNodeMaxGradNorm hn f x₀
      let η := multiNodeEta hn f τ x₀
      let cη := (2 * (1 - (1 - η) * (1 - η / 2)))⁻¹
      let D₀Sq := (n : ℝ)⁻¹ * ∑ i : Fin n, max 0 (‖gradient (f i) x₀‖ - τ) ^ 2
      let F₀ := ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf
      B ≤ τ ∨ (B - τ) ^ 2 ≤ cη * D₀Sq ∨ γ ≤ F₀ / ((B - τ) ^ 2 - cη * D₀Sq))
    (hγ_quad : γ ≤ ((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 *
      (2 * ((1 - multiNodeEta hn f τ x₀) ^ 2 * (1 + 2 / multiNodeEta hn f τ x₀)) /
        (1 - (1 - multiNodeEta hn f τ x₀) * (1 - multiNodeEta hn f τ x₀ / 2)) *
        (LMax / L) ^ 2))))
    (hγ_rad : (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) = 0 ∨
      γ ≤ τ ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
          Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
            Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) * τ /
              (2 * Real.sqrt (2 * multiNodeEta hn f τ x₀) * LMax))) ^ 2))
    (k : ℕ) :
    multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) (k + 1) ≤
      multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) k -
        γ / 2 * ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
          (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k)‖ ^ 2 := by
  set B : ℝ := multiNodeMaxGradNorm hn f x₀
  set η : ℝ := multiNodeEta hn f τ x₀
  set cη : ℝ := (2 * (1 - (1 - η) * (1 - η / 2)))⁻¹
  set D₀Sq : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, max 0 (‖gradient (f i) x₀‖ - τ) ^ 2
  set F₀ : ℝ := ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf
  have hφ₀_eq : multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 = F₀ + γ * (cη * D₀Sq) := by
    rw [multiNodeLyapunov_zero, multiNodeLyapunovCoeff_def]
    have herr_eq : ∑ i : Fin n,
        ‖gradient (f i) x₀ - ((0 : E) + clip τ (gradient (f i) x₀ - 0))‖ ^ 2 =
        ∑ i : Fin n, max 0 (‖gradient (f i) x₀‖ - τ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [sub_zero, zero_add]
      rw [show gradient (f i) x₀ - clip τ (gradient (f i) x₀) =
        -(clip τ (gradient (f i) x₀) - gradient (f i) x₀) by module,
        norm_neg, norm_clip_sub_eq_max hτ.le]
    rw [herr_eq]; dsimp only [F₀, cη, D₀Sq, η]; ring
  have hF₀_nn : 0 ≤ F₀ := sub_nonneg.2 (hlow x₀)
  have hB_cond :
      B ≤ τ ∨ γ * (B - τ) ^ 2 ≤ multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 := by
    rcases hB_exp with h1 | h2 | h3
    · exact Or.inl h1
    · refine Or.inr ?_; rw [hφ₀_eq]
      linarith [mul_le_mul_of_nonneg_left (h2 : (B - τ) ^ 2 ≤ cη * D₀Sq) hγ_pos.le]
    · refine Or.inr ?_; rw [hφ₀_eq]
      by_cases hdiff : (B - τ) ^ 2 - cη * D₀Sq ≤ 0
      · linarith [mul_le_mul_of_nonneg_left (by linarith : (B - τ) ^ 2 ≤ cη * D₀Sq) hγ_pos.le]
      · linarith [(le_div_iff₀ (not_le.1 hdiff)).1 h3]
  exact multiNodeClip21_descent hn hτ hL hLMax hγ_pos hf_i hLMax_i hf hlow x₀
    hB_cond hγ_quad hγ_rad k

/-- **Multi-node finite-time clipping deactivation, part (i):**
if `‖gradient (f i) x₀‖ ≤ τ`, then `‖gradient (f i) x_k - v_{k-1}^i‖ ≤ τ` for all `k : ℕ`. -/
theorem multiNodeClip21_inactive_of_norm_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax fInf γ τ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hLMax : 0 < LMax)
    (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax_i : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) (x₀ : E)
    (hB_cond : multiNodeMaxGradNorm hn f x₀ ≤ τ ∨
      γ * (multiNodeMaxGradNorm hn f x₀ - τ) ^ 2 ≤
        multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0)
    (hγ_quad : γ ≤ ((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 *
      (2 * ((1 - multiNodeEta hn f τ x₀) ^ 2 * (1 + 2 / multiNodeEta hn f τ x₀)) /
        (1 - (1 - multiNodeEta hn f τ x₀) * (1 - multiNodeEta hn f τ x₀ / 2)) *
        (LMax / L) ^ 2))))
    (hγ_rad : (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) = 0 ∨
      γ ≤ τ ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
          Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
            Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) * τ /
              (2 * Real.sqrt (2 * multiNodeEta hn f τ x₀) * LMax))) ^ 2))
    (i : Fin n) (hi : ‖gradient (f i) x₀‖ ≤ τ) (k : ℕ) :
    ‖gradient (f i) (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k) -
      multiNodePrevVel f γ τ x₀ (fun _ ↦ 0) k i‖ ≤ τ := by
  have hstep := (multiNode_core_invariant hn hτ hL hLMax hγ_pos hf_i hLMax_i hf hlow x₀
    hB_cond hγ_quad
    (multiNode_rad_bound_of_disj hn hτ hLMax hγ_pos (sub_nonneg.2 (hlow x₀)) hγ_rad)).2.1
  induction k with
  | zero => simpa using hi
  | succ k ih => simpa [multiNodePrevVel_succ] using hstep k i ih

/-- **Multi-node finite-time clipping deactivation, part (ii):**
if `τ < ‖gradient (f i) x₀‖`, then for all `k : ℕ` with
`(2 / τ * (‖gradient (f i) x₀‖ - τ) + 1 : ℝ) ≤ k`,
`‖gradient (f i) x_k - v_{k-1}^i‖ ≤ τ`. -/
theorem multiNodeClip21_inactive_of_le_steps {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax fInf γ τ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hLMax : 0 < LMax)
    (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax_i : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) (x₀ : E)
    (hB_cond : multiNodeMaxGradNorm hn f x₀ ≤ τ ∨
      γ * (multiNodeMaxGradNorm hn f x₀ - τ) ^ 2 ≤
        multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0)
    (hγ_quad : γ ≤ ((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 *
      (2 * ((1 - multiNodeEta hn f τ x₀) ^ 2 * (1 + 2 / multiNodeEta hn f τ x₀)) /
        (1 - (1 - multiNodeEta hn f τ x₀) * (1 - multiNodeEta hn f τ x₀ / 2)) *
        (LMax / L) ^ 2))))
    (hγ_rad : (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) = 0 ∨
      γ ≤ τ ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
          Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
            Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) * τ /
              (2 * Real.sqrt (2 * multiNodeEta hn f τ x₀) * LMax))) ^ 2))
    (i : Fin n) (hi : τ < ‖gradient (f i) x₀‖) {k : ℕ}
    (hk : 2 / τ * (‖gradient (f i) x₀‖ - τ) + 1 ≤ (k : ℝ)) :
    ‖gradient (f i) (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k) -
      multiNodePrevVel f γ τ x₀ (fun _ ↦ 0) k i‖ ≤ τ := by
  have hk_gt_one : (1 : ℝ) < (k : ℝ) := by
    linarith [mul_pos (div_pos two_pos hτ) (sub_pos.2 hi)]
  have hk_ge_one : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := Nat.lt_one_iff.1 (not_le.1 hlt)
    subst hk0
    norm_num at hk_gt_one
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_ge_one
  have hcore := multiNode_core_invariant hn hτ hL hLMax hγ_pos hf_i hLMax_i hf hlow x₀
    hB_cond hγ_quad
    (multiNode_rad_bound_of_disj hn hτ hLMax hγ_pos (sub_nonneg.2 (hlow x₀)) hγ_rad)
  have hdisj : ∀ j : ℕ,
      ‖gradient (f i) (multiNodeIter f γ τ x₀ (fun _ ↦ 0) j) -
        multiNodePrevVel f γ τ x₀ (fun _ ↦ 0) j i‖ ≤ τ ∨
      ‖gradient (f i) (multiNodeIter f γ τ x₀ (fun _ ↦ 0) j) -
        multiNodePrevVel f γ τ x₀ (fun _ ↦ 0) j i‖ ≤
          ‖gradient (f i) x₀‖ - (j : ℝ) * (τ / 2) := by
    intro j; induction j with
    | zero => right; simp
    | succ j ih =>
        rcases ih with hj_le | hj_dec
        · exact Or.inl (by simpa [multiNodePrevVel_succ] using hcore.2.1 j i hj_le)
        · by_cases hjτ : ‖gradient (f i) (multiNodeIter f γ τ x₀ (fun _ ↦ 0) j) -
              multiNodePrevVel f γ τ x₀ (fun _ ↦ 0) j i‖ ≤ τ
          · exact Or.inl (by simpa [multiNodePrevVel_succ] using hcore.2.1 j i hjτ)
          · right
            have hstep := hcore.2.2.1 j i (not_le.1 hjτ)
            have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
            rw [multiNodePrevVel_succ, hcast]; linarith
  rcases hdisj (m + 1) with hk_le | hk_dec
  · exact hk_le
  · have hmul := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ τ / 2)
    have hid : (2 / τ * (‖gradient (f i) x₀‖ - τ) + 1) * (τ / 2) =
        (‖gradient (f i) x₀‖ - τ) + τ / 2 := by field_simp [hτ.ne']
    linarith

/-- **Multi-node finite-time clipping deactivation:** combined per-client statement covering
both `‖gradient (f i) x₀‖ ≤ τ` and `τ < ‖gradient (f i) x₀‖`. -/
theorem multiNodeClip21_finite_time_no_clipping {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax fInf γ τ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hLMax : 0 < LMax)
    (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax_i : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) (x₀ : E)
    (hB_cond : multiNodeMaxGradNorm hn f x₀ ≤ τ ∨
      γ * (multiNodeMaxGradNorm hn f x₀ - τ) ^ 2 ≤
        multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0)
    (hγ_quad : γ ≤ ((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 *
      (2 * ((1 - multiNodeEta hn f τ x₀) ^ 2 * (1 + 2 / multiNodeEta hn f τ x₀)) /
        (1 - (1 - multiNodeEta hn f τ x₀) * (1 - multiNodeEta hn f τ x₀ / 2)) *
        (LMax / L) ^ 2))))
    (hγ_rad : (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) = 0 ∨
      γ ≤ τ ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
          Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
            Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) * τ /
              (2 * Real.sqrt (2 * multiNodeEta hn f τ x₀) * LMax))) ^ 2))
    (i : Fin n) :
    (‖gradient (f i) x₀‖ ≤ τ → ∀ k : ℕ,
      ‖gradient (f i) (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k) -
        multiNodePrevVel f γ τ x₀ (fun _ ↦ 0) k i‖ ≤ τ) ∧
    (τ < ‖gradient (f i) x₀‖ → ∀ k : ℕ,
      2 / τ * (‖gradient (f i) x₀‖ - τ) + 1 ≤ (k : ℝ) →
      ‖gradient (f i) (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k) -
        multiNodePrevVel f γ τ x₀ (fun _ ↦ 0) k i‖ ≤ τ) :=
  ⟨fun hi k ↦ multiNodeClip21_inactive_of_norm_le hn hτ hL hLMax hγ_pos hf_i hLMax_i hf
      hlow x₀ hB_cond hγ_quad hγ_rad i hi k,
   fun hi _ hk ↦ multiNodeClip21_inactive_of_le_steps hn hτ hL hLMax hγ_pos hf_i hLMax_i hf
      hlow x₀ hB_cond hγ_quad hγ_rad i hi hk⟩

private lemma multiNode_empirical_grad_sq_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax fInf γ τ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hLMax : 0 < LMax)
    (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax_i : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) (x₀ : E)
    (hB_cond : multiNodeMaxGradNorm hn f x₀ ≤ τ ∨
      γ * (multiNodeMaxGradNorm hn f x₀ - τ) ^ 2 ≤
        multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0)
    (hγ_quad : γ ≤ ((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 *
      (2 * ((1 - multiNodeEta hn f τ x₀) ^ 2 * (1 + 2 / multiNodeEta hn f τ x₀)) /
        (1 - (1 - multiNodeEta hn f τ x₀) * (1 - multiNodeEta hn f τ x₀ / 2)) *
        (LMax / L) ^ 2))))
    (hγ_rad : (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) = 0 ∨
      γ ≤ τ ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
          Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
            Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) * τ /
              (2 * Real.sqrt (2 * multiNodeEta hn f τ x₀) * LMax))) ^ 2))
    {M : ℕ} (hM : 0 < M) :
    ∫ k : Fin M, ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
        (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k)‖ ^ 2 ∂(uniformFinPMF M hM).toMeasure ≤
      2 / γ * (multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 / M) := by
  set F : E → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
  set x := multiNodeIter f γ τ x₀ (fun _ ↦ 0)
  set φ := multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0)
  have hcore := multiNode_core_invariant hn hτ hL hLMax hγ_pos hf_i hLMax_i hf hlow x₀
    hB_cond hγ_quad
    (multiNode_rad_bound_of_disj hn hτ hLMax hγ_pos (sub_nonneg.2 (hlow x₀)) hγ_rad)
  rw [integral_uniformFinPMF hM]
  have hsum_step : ∑ k : Fin M, ‖gradient F (x k)‖ ^ 2 ≤
      ∑ k : Fin M, (2 / γ) * (φ k - φ (k + 1)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := hcore.1 k
    have hmul := mul_le_mul_of_nonneg_left (by linarith : γ / 2 * ‖gradient F (x k)‖ ^ 2 ≤
      φ k - φ (k + 1)) (by positivity : 0 ≤ 2 / γ)
    have hid : (2 / γ) * (γ / 2 * ‖gradient F (x k)‖ ^ 2) = ‖gradient F (x k)‖ ^ 2 := by
      field_simp [hγ_pos.ne']
    linarith
  have htel : ∑ k : Fin M, (φ k - φ (k + 1)) = φ 0 - φ M := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ φ k - φ (k + 1)) M]
    exact Finset.sum_range_sub' φ M
  have hφM_nn : 0 ≤ φ M := hcore.2.2.2 M
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  calc (M : ℝ)⁻¹ * ∑ k : Fin M, ‖gradient F (x k)‖ ^ 2
      ≤ (M : ℝ)⁻¹ * ∑ k : Fin M, (2 / γ) * (φ k - φ (k + 1)) :=
        mul_le_mul_of_nonneg_left hsum_step (inv_nonneg.2 hM_pos.le)
    _ = (M : ℝ)⁻¹ * ((2 / γ) * (φ 0 - φ M)) := by rw [← Finset.mul_sum, htel]
    _ ≤ (M : ℝ)⁻¹ * ((2 / γ) * φ 0) := by gcongr; linarith
    _ = 2 / γ * (φ 0 / M) := by ring

/-- **Multi-node `Clip21-GD` convergence theorem (uniform over `{x_0, ..., x_{K-1}}`):**
for `K ≥ 1`, under the repaired stepsize bounds, `𝔼[‖gradient F x̂_K‖^2] ≤ (2 / γ) * (φ_0 / K)`. -/
theorem multiNodeClip21_convergence {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax fInf γ τ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hLMax : 0 < LMax)
    (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax_i : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) (x₀ : E)
    (hB_cond : multiNodeMaxGradNorm hn f x₀ ≤ τ ∨
      γ * (multiNodeMaxGradNorm hn f x₀ - τ) ^ 2 ≤
        multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0)
    (hγ_quad : γ ≤ ((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 *
      (2 * ((1 - multiNodeEta hn f τ x₀) ^ 2 * (1 + 2 / multiNodeEta hn f τ x₀)) /
        (1 - (1 - multiNodeEta hn f τ x₀) * (1 - multiNodeEta hn f τ x₀ / 2)) *
        (LMax / L) ^ 2))))
    (hγ_rad : (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) = 0 ∨
      γ ≤ τ ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
          Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
            Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) * τ /
              (2 * Real.sqrt (2 * multiNodeEta hn f τ x₀) * LMax))) ^ 2))
    {K : ℕ} (hK : 0 < K) :
    ∫ k : Fin K, ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
        (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k)‖ ^ 2 ∂(uniformFinPMF K hK).toMeasure ≤
      2 / γ * (multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 / K) :=
  multiNode_empirical_grad_sq_le hn hτ hL hLMax hγ_pos hf_i hLMax_i hf hlow x₀
    hB_cond hγ_quad hγ_rad hK

/-- **Multi-node `Clip21-GD` convergence theorem (uniform over `{x_0, ..., x_K}`):**
for `K ≥ 1`, under the repaired stepsize bounds, uniform sampling over `{x_0, ..., x_K}`
(`Fin (K + 1)`) satisfies both the `(K + 1)⁻¹` bound and the `K⁻¹` bound
`𝔼[‖gradient F x̂_K‖^2] ≤ (2 / γ) * (φ_0 / (K + 1)) ≤ (2 / γ) * (φ_0 / K)`. -/
theorem multiNodeClip21_convergence_succ {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax fInf γ τ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hLMax : 0 < LMax)
    (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax_i : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) (x₀ : E)
    (hB_cond : multiNodeMaxGradNorm hn f x₀ ≤ τ ∨
      γ * (multiNodeMaxGradNorm hn f x₀ - τ) ^ 2 ≤
        multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0)
    (hγ_quad : γ ≤ ((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 *
      (2 * ((1 - multiNodeEta hn f τ x₀) ^ 2 * (1 + 2 / multiNodeEta hn f τ x₀)) /
        (1 - (1 - multiNodeEta hn f τ x₀) * (1 - multiNodeEta hn f τ x₀ / 2)) *
        (LMax / L) ^ 2))))
    (hγ_rad : (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) = 0 ∨
      γ ≤ τ ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
          Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
            Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) * τ /
              (2 * Real.sqrt (2 * multiNodeEta hn f τ x₀) * LMax))) ^ 2))
    {K : ℕ} (hK : 0 < K) :
    ∫ k : Fin (K + 1), ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
        (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k)‖ ^ 2
        ∂(uniformFinPMF (K + 1) (Nat.succ_pos K)).toMeasure ≤
      2 / γ * (multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 / (K + 1)) ∧
    ∫ k : Fin (K + 1), ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
        (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k)‖ ^ 2
        ∂(uniformFinPMF (K + 1) (Nat.succ_pos K)).toMeasure ≤
      2 / γ * (multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 / K) := by
  have h1 := multiNode_empirical_grad_sq_le hn hτ hL hLMax hγ_pos hf_i hLMax_i hf hlow x₀
    hB_cond hγ_quad hγ_rad (Nat.succ_pos K)
  have hφ₀_nn : 0 ≤ multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 :=
    multiNodeLyapunov_nonneg hn hlow hγ_pos.le hτ x₀ (fun _ ↦ 0) 0
  have hdiv_le := div_le_div_of_nonneg_left hφ₀_nn (Nat.cast_pos.2 hK)
    (by linarith : (K : ℝ) ≤ (K : ℝ) + 1)
  have h2 := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ 2 / γ)
  push_cast at h1; exact ⟨h1, h1.trans h2⟩

end MultiNodeConvergence

end Papers.arxiv_2305_18929

end
