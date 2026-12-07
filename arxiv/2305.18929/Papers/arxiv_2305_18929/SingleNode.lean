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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_18929.SingleNodeLyapunov

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Single-Node `Clip21-GD`: Lyapunov Descent, Finite-Time Deactivation, and Convergence

Formalization, under standard Lean axioms, of the single-node (`n = 1`) Lyapunov descent lemma,
finite-time clipping deactivation, `O(1 / K)` convergence rate, explicit non-asymptotic complexity
bound at the maximal stepsize, and 2-dimensional non-vacuity witness for `Clip21-GD`
(`arXiv:2305.18929v1`).

## Main declarations

* `Papers.arxiv_2305_18929.singleNodeLyapunov_descent`,
  `Papers.arxiv_2305_18929.singleNodeLyapunov_descent_of_le_maxStepsize`,
  `Papers.arxiv_2305_18929.singleNodeLyapunov_descent_of_abs_sub`: Lyapunov descent lemma.
* `Papers.arxiv_2305_18929.norm_grad_sub_singleNodePrevVel_le_of_le`,
  `Papers.arxiv_2305_18929.norm_grad_sub_singleNodePrevVel_le_of_lt`: finite-time deactivation
  of the clipping operator after `2 / τ * (‖∇f(x₀)‖ - τ) + 1` iterations.
* `Papers.arxiv_2305_18929.singleNode_expectation_grad_sq_le`,
  `Papers.arxiv_2305_18929.singleNode_complexity_bound`,
  `Papers.arxiv_2305_18929.singleNode_complexity_div_K_le`: `O(1 / K)` convergence rate and
  explicit non-asymptotic complexity bound at the maximal stepsize.
* `Papers.arxiv_2305_18929.singleNode_nonvacuity_witness`: explicit 2-dimensional non-vacuity
  witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`):

* Section 5.1 (Lemma 5.1, lines 423–439) and Appendix F.2: `singleNodeLyapunov_descent`,
  `singleNodeLyapunov_descent_of_le_maxStepsize`, `singleNodeLyapunov_descent_of_abs_sub`.
* Section 5.1 (Proposition 5.2, lines 448–457) and Appendix G:
  `norm_grad_sub_singleNodePrevVel_le_of_le`, `norm_grad_sub_singleNodePrevVel_le_of_lt`.
* Section 5.1 (Theorem 5.3, lines 469–478) and Appendix H: `singleNode_expectation_grad_sq_le`,
  `singleNode_complexity_bound`, `singleNode_complexity_div_K_le`.

## Formalization Notes

All main statements in Section 5.1 hold under the paper's standing assumptions (`L > 0`, `τ > 0`,
`γ > 0`, and non-stationary initialization `f x₀ > fInf`, with the stationary case `f x₀ = fInf`
also covered by `singleNodeLyapunov_descent` and `singleNode_complexity_bound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

private lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith

private lemma eta_le_one_sub_prod {η : ℝ} (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1) :
    η ≤ 1 - (1 - η) * (1 - η / 2) := by
  have hnn : 0 ≤ η * (1 - η) / 2 := by positivity
  linarith [show 1 - (1 - η) * (1 - η / 2) - η = η * (1 - η) / 2 by ring]

private lemma one_sub_prod_pos {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1) :
    0 < 1 - (1 - η) * (1 - η / 2) :=
  hη_pos.trans_le (eta_le_one_sub_prod hη_pos.le hη_le)

private lemma one_sub_inv_sqrt_two_pos : 0 < 1 - 1 / Real.sqrt 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith [(div_lt_one (by positivity : (0 : ℝ) < Real.sqrt 2)).2 h1]

/-! ### Lyapunov descent, finite-time clipping deactivation, and convergence rate -/

section MainConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma inv_one_sub_inv_sqrt_two_lt : 1 / (1 - 1 / Real.sqrt 2) < 7 / 2 := by
  have hsqrt2 : (7 / 5 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hinv : 1 / Real.sqrt 2 < 5 / 7 := by
    rw [one_div, inv_lt_comm₀ (by positivity) (by positivity)]
    linarith
  rw [div_lt_div_iff₀ one_sub_inv_sqrt_two_pos (by norm_num)]
  linarith

private lemma mul_gamma_mul_sqrt_four_div {L γ φ₀ : ℝ} (hγ : 0 < γ) (hφ₀ : 0 ≤ φ₀) :
    L * γ * Real.sqrt (4 / γ * φ₀) = 2 * L * Real.sqrt (γ * φ₀) := by
  have hγ_eq : γ * Real.sqrt (4 / γ * φ₀) = 2 * Real.sqrt (γ * φ₀) := by
    have hsq : (γ * Real.sqrt (4 / γ * φ₀)) ^ 2 = (2 * Real.sqrt (γ * φ₀)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hγ.ne']; ring
    nlinarith [show 0 ≤ γ * Real.sqrt (4 / γ * φ₀) by positivity,
      show 0 ≤ 2 * Real.sqrt (γ * φ₀) by positivity]
  rw [mul_assoc, hγ_eq]; ring

private lemma singleNode_inactive_step {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    (hτ : 0 < τ) (x₀ : E) (hγ_pos : 0 < γ) (hγ_one_div_L : γ ≤ 1 / L)
    (hsmall : 2 * L * Real.sqrt (γ * singleNodeLyapunov f fInf γ τ x₀ 0 0) ≤ τ / 2)
    (k : ℕ)
    (hφk : singleNodeLyapunov f fInf γ τ x₀ 0 k ≤ singleNodeLyapunov f fInf γ τ x₀ 0 0)
    (hinact : ‖gradient f (singleNodeIter f γ τ x₀ 0 k) -
      singleNodePrevVel f γ τ x₀ 0 k‖ ≤ τ) :
    ‖gradient f (singleNodeIter f γ τ x₀ 0 (k + 1)) -
      singleNodeVel f γ τ x₀ 0 k‖ ≤ τ ∧
      singleNodeLyapunov f fInf γ τ x₀ 0 (k + 1) ≤
        singleNodeLyapunov f fInf γ τ x₀ 0 k -
          γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2 := by
  have hL_pos : 0 < L := by
    rcases hf.nonneg.eq_or_lt with hL0 | hLpos
    · rw [← hL0, div_zero] at hγ_one_div_L; linarith
    · exact hLpos
  have hLγ : L * γ ≤ 1 := by
    have hmul : γ * L ≤ 1 := (le_div_iff₀ hL_pos).1 hγ_one_div_L
    linarith
  set xk := singleNodeIter f γ τ x₀ 0 k
  set vk := singleNodeVel f γ τ x₀ 0 k
  set xNext := singleNodeIter f γ τ x₀ 0 (k + 1)
  set vNext := singleNodeVel f γ τ x₀ 0 (k + 1)
  set φ₀ := singleNodeLyapunov f fInf γ τ x₀ 0 0
  have hvk_eq : vk = gradient f xk := by
    dsimp only [vk]
    rw [singleNodeVel_eq_prev_add_clip, clip_of_norm_le hinact, add_sub_cancel]
  have hφk_eq : singleNodeLyapunov f fInf γ τ x₀ 0 k = f xk - fInf := by
    rw [singleNodeLyapunov_def]
    change f xk - fInf + _ * ‖gradient f xk - vk‖ ^ 2 = f xk - fInf
    rw [hvk_eq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  have hf_next : f xNext - fInf ≤
      singleNodeLyapunov f fInf γ τ x₀ 0 k - γ / 2 * ‖gradient f xk‖ ^ 2 := by
    have hdesc := descent_inexact_step hγ_pos hf xk vk
    dsimp only at hdesc
    rw [show xk - γ • vk = xNext from (singleNodeIter_succ f γ τ x₀ 0 k).symm] at hdesc
    rw [hvk_eq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hdesc
    have hcoef_nn : 0 ≤ 1 / (2 * γ) - L / 2 := by
      have h1 : L / 2 ≤ 1 / (2 * γ) := by
        rw [div_le_div_iff₀ zero_lt_two (by positivity)]; linarith
      linarith
    linarith [mul_nonneg hcoef_nn (sq_nonneg ‖xNext - xk‖)]
  have hgk_bd : ‖gradient f xk‖ ≤ Real.sqrt (2 / γ * φ₀) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hf_nn : 0 ≤ f xNext - fInf := sub_nonneg.2 (hlow xNext)
    have hmul := mul_le_mul_of_nonneg_left (show γ / 2 * ‖gradient f xk‖ ^ 2 ≤ φ₀ by linarith)
      (by positivity : 0 ≤ 2 / γ)
    have hid : 2 / γ * (γ / 2 * ‖gradient f xk‖ ^ 2) = ‖gradient f xk‖ ^ 2 := by
      field_simp [hγ_pos.ne']
    linarith
  have hdx : ‖xNext - xk‖ = γ * ‖vk‖ := by
    have hsub : xNext - xk = -(γ • vk) := by
      dsimp only [xNext, xk, vk]; rw [singleNodeIter_succ]; module
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le]
  have hnext_inact : ‖gradient f xNext - vk‖ ≤ τ := by
    have hφ₀_nn : 0 ≤ φ₀ := singleNodeLyapunov_nonneg hlow hγ_pos.le hτ x₀ 0 0
    have hsqrt2_le : Real.sqrt (2 / γ * φ₀) ≤ Real.sqrt (4 / γ * φ₀) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) hγ_pos.le) hφ₀_nn)
    have hprod := mul_gamma_mul_sqrt_four_div (L := L) hγ_pos hφ₀_nn
    calc ‖gradient f xNext - vk‖
        = ‖gradient f xNext - gradient f xk‖ := by rw [hvk_eq]
      _ ≤ L * ‖xNext - xk‖ := hf.lipschitz xNext xk
      _ = L * γ * ‖gradient f xk‖ := by rw [hdx, hvk_eq, mul_assoc]
      _ ≤ L * γ * Real.sqrt (2 / γ * φ₀) := mul_le_mul_of_nonneg_left hgk_bd (by positivity)
      _ ≤ L * γ * Real.sqrt (4 / γ * φ₀) := mul_le_mul_of_nonneg_left hsqrt2_le (by positivity)
      _ = 2 * L * Real.sqrt (γ * φ₀) := hprod
      _ ≤ τ / 2 := hsmall
      _ ≤ τ := by linarith
  have hvNext_eq : vNext = gradient f xNext := by
    dsimp only [vNext, xNext, vk]
    rw [singleNodeVel_succ, clip_of_norm_le hnext_inact, add_sub_cancel]
  have hφNext_eq : singleNodeLyapunov f fInf γ τ x₀ 0 (k + 1) = f xNext - fInf := by
    rw [singleNodeLyapunov_def]
    change f xNext - fInf + _ * ‖gradient f xNext - vNext‖ ^ 2 = f xNext - fInf
    rw [hvNext_eq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  rw [hφNext_eq]
  exact ⟨hnext_inact, hf_next⟩

private lemma singleNode_active_step {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    (hτ : 0 < τ) (x₀ : E) (hγ_pos : 0 < γ)
    (hγ_bound6 : γ ≤ 1 / (L * (1 + Real.sqrt (1 + 2 *
      (1 - (1 - clipFactor τ (gradient f x₀)) * (1 - clipFactor τ (gradient f x₀) / 2))⁻¹ *
      (1 - clipFactor τ (gradient f x₀)) ^ 2 *
      (1 + 2 / clipFactor τ (gradient f x₀))))))
    (hsmall : 2 * L * Real.sqrt (γ * singleNodeLyapunov f fInf γ τ x₀ 0 0) ≤ τ / 2)
    (k : ℕ)
    (hvk : ‖singleNodeVel f γ τ x₀ 0 k‖ ≤
      Real.sqrt (4 / γ * singleNodeLyapunov f fInf γ τ x₀ 0 0))
    (herr_k : ‖gradient f (singleNodeIter f γ τ x₀ 0 k) -
      singleNodePrevVel f γ τ x₀ 0 k‖ ≤ ‖gradient f x₀‖ - (k : ℝ) * (τ / 2))
    (hact : τ < ‖gradient f (singleNodeIter f γ τ x₀ 0 k) -
      singleNodePrevVel f γ τ x₀ 0 k‖) :
    ‖gradient f (singleNodeIter f γ τ x₀ 0 (k + 1)) - singleNodeVel f γ τ x₀ 0 k‖ ≤
      ‖gradient f x₀‖ - ((k + 1 : ℕ) : ℝ) * (τ / 2) ∧
      singleNodeLyapunov f fInf γ τ x₀ 0 (k + 1) ≤
        singleNodeLyapunov f fInf γ τ x₀ 0 k -
          γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2 -
          γ / 4 * ‖singleNodeVel f γ τ x₀ 0 k‖ ^ 2 := by
  have hclaim2 := norm_grad_succ_sub_singleNodeVel_le hf hτ.le hγ_pos.le x₀ 0 k
  have hmax : max 0 (‖gradient f (singleNodeIter f γ τ x₀ 0 k) -
      singleNodePrevVel f γ τ x₀ 0 k‖ - τ) =
      ‖gradient f (singleNodeIter f γ τ x₀ 0 k) -
        singleNodePrevVel f γ τ x₀ 0 k‖ - τ :=
    max_eq_right (sub_nonneg.2 hact.le)
  have hφ0_nn := singleNodeLyapunov_nonneg hlow hγ_pos.le hτ x₀ 0 0
  have hprod_eq := mul_gamma_mul_sqrt_four_div (L := L) hγ_pos hφ0_nn
  have hLγv : L * γ * ‖singleNodeVel f γ τ x₀ 0 k‖ ≤ τ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hvk (mul_nonneg hf.nonneg hγ_pos.le)
    linarith
  have herr_next : ‖gradient f (singleNodeIter f γ τ x₀ 0 (k + 1)) -
      singleNodeVel f γ τ x₀ 0 k‖ ≤
      ‖gradient f x₀‖ - ((k + 1 : ℕ) : ℝ) * (τ / 2) := by
    have hcast : ((k + 1 : ℕ) : ℝ) * (τ / 2) = (k : ℝ) * (τ / 2) + τ / 2 := by push_cast; ring
    linarith
  have hbd_next : ‖gradient f (singleNodeIter f γ τ x₀ 0 (k + 1)) -
      singleNodeVel f γ τ x₀ 0 k‖ ≤ ‖gradient f x₀‖ := by
    linarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (τ / 2) by positivity]
  exact ⟨herr_next, singleNodeLyapunov_succ_le_of_norm_le hf hτ hγ_pos x₀ 0 hγ_bound6 k hbd_next⟩

private lemma singleNode_induction {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    (hL : 0 < L) (hτ : 0 < τ) (x₀ : E) (hγ_pos : 0 < γ)
    (hγ_le₁ : γ ≤ singleNodeQuadStepsize f L τ x₀)
    (hγ_le₂ : 0 < (f x₀ - fInf) + max 0 (‖gradient f x₀‖ - τ) →
      γ ≤ singleNodeRadStepsize f fInf L τ x₀)
    (k : ℕ) :
    singleNodeLyapunov f fInf γ τ x₀ 0 k ≤ singleNodeLyapunov f fInf γ τ x₀ 0 0 ∧
      ‖singleNodeVel f γ τ x₀ 0 k‖ ≤
        Real.sqrt (4 / γ * singleNodeLyapunov f fInf γ τ x₀ 0 0) ∧
      (τ < ‖gradient f (singleNodeIter f γ τ x₀ 0 k) - singleNodePrevVel f γ τ x₀ 0 k‖ →
        ‖gradient f (singleNodeIter f γ τ x₀ 0 k) - singleNodePrevVel f γ τ x₀ 0 k‖ ≤
          ‖gradient f x₀‖ - (k : ℝ) * (τ / 2)) ∧
      singleNodeLyapunov f fInf γ τ x₀ 0 (k + 1) ≤
        singleNodeLyapunov f fInf γ τ x₀ 0 k -
          γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2 ∧
      (‖gradient f (singleNodeIter f γ τ x₀ 0 k) - singleNodePrevVel f γ τ x₀ 0 k‖ ≤ τ →
        ‖gradient f (singleNodeIter f γ τ x₀ 0 (k + 1)) -
          singleNodeVel f γ τ x₀ 0 k‖ ≤ τ) ∧
      (τ < ‖gradient f (singleNodeIter f γ τ x₀ 0 k) - singleNodePrevVel f γ τ x₀ 0 k‖ →
        ‖gradient f (singleNodeIter f γ τ x₀ 0 (k + 1)) - singleNodeVel f γ τ x₀ 0 k‖ ≤
          ‖gradient f x₀‖ - ((k + 1 : ℕ) : ℝ) * (τ / 2) ∧
        singleNodeLyapunov f fInf γ τ x₀ 0 (k + 1) ≤
          singleNodeLyapunov f fInf γ τ x₀ 0 k -
            γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2 -
            γ / 4 * ‖singleNodeVel f γ τ x₀ 0 k‖ ^ 2) := by
  rw [singleNodeQuadStepsize_def] at hγ_le₁
  set η := clipFactor τ (gradient f x₀)
  set F₀ := f x₀ - fInf
  set G₀ := max 0 (‖gradient f x₀‖ - τ)
  set β₁ := (1 - η) ^ 2 * (1 + 2 / η) / (1 - (1 - η) * (1 - η / 2))
  have hη_pos : 0 < η := clipFactor_pos hτ _
  have hη_le : η ≤ 1 := clipFactor_le_one hτ.le _
  have hden_pos := one_sub_prod_pos hη_pos hη_le
  have hβ₁_nn : 0 ≤ β₁ := by positivity
  have hsqrt_ge : (2 : ℝ) ≤ 1 + Real.sqrt (1 + 2 * β₁) := by
    linarith [Real.one_le_sqrt.2 (by linarith : (1 : ℝ) ≤ 1 + 2 * β₁)]
  have hγ_bound6 : γ ≤ 1 / (L * (1 + Real.sqrt (1 + 2 *
      (1 - (1 - η) * (1 - η / 2))⁻¹ * (1 - η) ^ 2 * (1 + 2 / η)))) := by
    have hdiv : 2 * ((1 - η) ^ 2 * (1 + 2 / η) / (1 - (1 - η) * (1 - η / 2))) =
        2 * (1 - (1 - η) * (1 - η / 2))⁻¹ * (1 - η) ^ 2 * (1 + 2 / η) := by ring
    change γ ≤ (1 - 1 / Real.sqrt 2) / (L * (1 + Real.sqrt (1 +
      2 * ((1 - η) ^ 2 * (1 + 2 / η) / (1 - (1 - η) * (1 - η / 2)))))) at hγ_le₁
    rw [hdiv] at hγ_le₁
    refine hγ_le₁.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    linarith [div_pos zero_lt_one hsqrt2_pos]
  have hγ_fu9o : γ ≤ (1 - 1 / Real.sqrt 2) / L :=
    hγ_le₁.trans (div_le_div_of_nonneg_left one_sub_inv_sqrt_two_pos.le hL
      (le_mul_of_one_le_right hL.le (by linarith)))
  have hγ_one_div_L : γ ≤ 1 / L :=
    hγ_fu9o.trans (div_le_div_of_nonneg_right
      (by linarith [show 0 < 1 / Real.sqrt 2 by positivity]) hL.le)
  have hγ_two_div_L : γ ≤ 2 / L :=
    hγ_one_div_L.trans (div_le_div_of_nonneg_right (by norm_num) hL.le)
  rcases (sub_nonneg.2 (hlow x₀)).eq_or_lt with hF₀_symm | hF₀_pos
  · have hF₀_eq : f x₀ - fInf = 0 := hF₀_symm.symm
    obtain ⟨_, hvk, hprevk, hgk, hφk⟩ := singleNode_stationary_trajectory hf hlow hF₀_eq k
    obtain ⟨_, _, _, hgk1, hφnext⟩ := singleNode_stationary_trajectory hf hlow hF₀_eq (k + 1)
    have hgrad0 : gradient f x₀ = 0 := by
      have hsq := norm_grad_sq_le_two_mul_sub hf hlow x₀
      rw [hF₀_eq, mul_zero] at hsq
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
    rw [hφk, hφnext, hvk, hprevk, hgk, hgrad0]
    refine ⟨singleNodeLyapunov_nonneg hlow hγ_pos.le hτ x₀ 0 0, ?_, fun hlt ↦ ?_, ?_,
      fun _ ↦ ?_, fun hlt ↦ ?_⟩
    · simp
    · simp only [sub_zero, norm_zero] at hlt; linarith
    · simp
    · rw [hgk1, sub_zero, norm_zero]; exact hτ.le
    · simp only [sub_zero, norm_zero] at hlt; linarith
  · have hpos : 0 < F₀ + G₀ := add_pos_of_pos_of_nonneg hF₀_pos (le_max_left _ _)
    have hsmall : 2 * L * Real.sqrt (γ * singleNodeLyapunov f fInf γ τ x₀ 0 0) ≤ τ / 2 :=
      two_mul_L_sqrt_gamma_mul_lyapunov_zero_le hlow hτ hL x₀ hγ_pos.le (hγ_le₂ hpos)
    have hφ0_nn := singleNodeLyapunov_nonneg hlow hγ_pos.le hτ x₀ 0 0
    induction k with
    | zero =>
        have hv0 : ‖singleNodeVel f γ τ x₀ 0 0‖ ≤
            Real.sqrt (4 / γ * singleNodeLyapunov f fInf γ τ x₀ 0 0) :=
          norm_singleNodeVel_zero_le hf hlow hτ hγ_pos hγ_two_div_L x₀
        have herr0 : ‖gradient f (singleNodeIter f γ τ x₀ 0 0) -
            singleNodePrevVel f γ τ x₀ 0 0‖ ≤ ‖gradient f x₀‖ - ((0 : ℕ) : ℝ) * (τ / 2) := by
          simp
        refine ⟨le_rfl, hv0, fun _ ↦ herr0, ?_⟩
        rcases le_or_gt ‖gradient f (singleNodeIter f γ τ x₀ 0 0) -
            singleNodePrevVel f γ τ x₀ 0 0‖ τ with hle | hlt
        · obtain ⟨hin, hdesc⟩ :=
            singleNode_inactive_step hf hlow hτ x₀ hγ_pos hγ_one_div_L hsmall 0 le_rfl hle
          exact ⟨hdesc, fun _ ↦ hin, fun hlt' ↦ absurd hlt' (not_lt.2 hle)⟩
        · obtain ⟨herr1, hdesc⟩ := singleNode_active_step hf hlow hτ x₀ hγ_pos hγ_bound6
            hsmall 0 hv0 herr0 hlt
          have hdesc0 : singleNodeLyapunov f fInf γ τ x₀ 0 1 ≤
              singleNodeLyapunov f fInf γ τ x₀ 0 0 - γ / 2 * ‖gradient f x₀‖ ^ 2 := by
            have hv_nn : 0 ≤ γ / 4 * ‖singleNodeVel f γ τ x₀ 0 0‖ ^ 2 := by positivity
            simp only [singleNodeIter_zero] at hdesc
            linarith
          exact ⟨by simpa [singleNodeIter_zero] using hdesc0,
            fun hle' ↦ absurd hlt (not_lt.2 hle'), fun _ ↦ ⟨herr1, hdesc⟩⟩
    | succ m ih =>
        obtain ⟨ih_φ, _, _, ih_desc, ih_inact, ih_act⟩ := ih
        have hφ_next : singleNodeLyapunov f fInf γ τ x₀ 0 (m + 1) ≤
            singleNodeLyapunov f fInf γ τ x₀ 0 0 := by
          have hg_nn : 0 ≤ γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 m)‖ ^ 2 := by positivity
          linarith
        have hdec : (τ < ‖gradient f (singleNodeIter f γ τ x₀ 0 (m + 1)) -
              singleNodePrevVel f γ τ x₀ 0 (m + 1)‖ →
            ‖gradient f (singleNodeIter f γ τ x₀ 0 (m + 1)) -
              singleNodePrevVel f γ τ x₀ 0 (m + 1)‖ ≤
              ‖gradient f x₀‖ - ((m + 1 : ℕ) : ℝ) * (τ / 2)) ∧
            ‖singleNodeVel f γ τ x₀ 0 (m + 1)‖ ≤
              Real.sqrt (4 / γ * singleNodeLyapunov f fInf γ τ x₀ 0 0) := by
          rcases le_or_gt ‖gradient f (singleNodeIter f γ τ x₀ 0 m) -
              singleNodePrevVel f γ τ x₀ 0 m‖ τ with hle | hlt
          · have hin := ih_inact hle
            have hin' : ‖gradient f (singleNodeIter f γ τ x₀ 0 (m + 1)) -
                singleNodePrevVel f γ τ x₀ 0 (m + 1)‖ ≤ τ := by
              simpa [singleNodePrevVel_succ] using hin
            obtain ⟨_, hdesc_next⟩ :=
              singleNode_inactive_step hf hlow hτ x₀ hγ_pos hγ_one_div_L hsmall
                (m + 1) hφ_next hin'
            have hv_next_eq : singleNodeVel f γ τ x₀ 0 (m + 1) =
                gradient f (singleNodeIter f γ τ x₀ 0 (m + 1)) := by
              rw [singleNodeVel_succ, clip_of_norm_le hin, add_sub_cancel]
            have hφ2_nn := singleNodeLyapunov_nonneg hlow hγ_pos.le hτ x₀ 0 (m + 2)
            have hg_le : γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 (m + 1))‖ ^ 2 ≤
                singleNodeLyapunov f fInf γ τ x₀ 0 0 := by linarith
            have hv_le : ‖singleNodeVel f γ τ x₀ 0 (m + 1)‖ ≤
                Real.sqrt (4 / γ * singleNodeLyapunov f fInf γ τ x₀ 0 0) := by
              rw [hv_next_eq]
              refine Real.le_sqrt_of_sq_le ?_
              have hmul := mul_le_mul_of_nonneg_left hg_le (by positivity : 0 ≤ 2 / γ)
              have hid : 2 / γ * (γ / 2 *
                  ‖gradient f (singleNodeIter f γ τ x₀ 0 (m + 1))‖ ^ 2) =
                  ‖gradient f (singleNodeIter f γ τ x₀ 0 (m + 1))‖ ^ 2 := by
                field_simp [hγ_pos.ne']
              have h24 : 2 / γ * singleNodeLyapunov f fInf γ τ x₀ 0 0 ≤
                  4 / γ * singleNodeLyapunov f fInf γ τ x₀ 0 0 :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hγ_pos.le)
                  hφ0_nn
              linarith
            exact ⟨fun hlt' ↦ absurd hlt' (not_lt.2 hin'), hv_le⟩
          · obtain ⟨herr_m, hdesc_m⟩ := ih_act hlt
            have hφ1_nn := singleNodeLyapunov_nonneg hlow hγ_pos.le hτ x₀ 0 (m + 1)
            have hg_nn : 0 ≤ γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 m)‖ ^ 2 := by
              positivity
            have hv_nn : 0 ≤ γ / 4 * ‖singleNodeVel f γ τ x₀ 0 m‖ ^ 2 := by positivity
            have hg_prev : γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 m)‖ ^ 2 ≤
                singleNodeLyapunov f fInf γ τ x₀ 0 0 := by linarith
            have hv_prev : γ / 4 * ‖singleNodeVel f γ τ x₀ 0 m‖ ^ 2 ≤
                singleNodeLyapunov f fInf γ τ x₀ 0 0 := by linarith
            have hv_next := norm_singleNodeVel_succ_le (fInf := fInf) hf hτ.le hγ_pos hγ_fu9o
              x₀ 0 m hg_prev hv_prev
            exact ⟨fun _ ↦ by simpa [singleNodePrevVel_succ] using herr_m, hv_next⟩
        obtain ⟨hdec_err, hv_next⟩ := hdec
        refine ⟨hφ_next, hv_next, hdec_err, ?_⟩
        rcases le_or_gt ‖gradient f (singleNodeIter f γ τ x₀ 0 (m + 1)) -
            singleNodePrevVel f γ τ x₀ 0 (m + 1)‖ τ with hle | hlt
        · obtain ⟨hin, hdesc⟩ :=
            singleNode_inactive_step hf hlow hτ x₀ hγ_pos hγ_one_div_L hsmall (m + 1) hφ_next hle
          exact ⟨hdesc, fun _ ↦ hin, fun hlt' ↦ absurd hlt' (not_lt.2 hle)⟩
        · obtain ⟨herr_next, hdesc⟩ := singleNode_active_step hf hlow hτ x₀ hγ_pos hγ_bound6
            hsmall (m + 1) hv_next (hdec_err hlt) hlt
          have hdesc0 : singleNodeLyapunov f fInf γ τ x₀ 0 (m + 2) ≤
              singleNodeLyapunov f fInf γ τ x₀ 0 (m + 1) -
                γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 (m + 1))‖ ^ 2 := by
            have hv_nn : 0 ≤ γ / 4 * ‖singleNodeVel f γ τ x₀ 0 (m + 1)‖ ^ 2 := by positivity
            linarith
          exact ⟨hdesc0, fun hle' ↦ absurd hlt (not_lt.2 hle'), fun _ ↦ ⟨herr_next, hdesc⟩⟩

/-- **Lyapunov descent lemma for single-node `Clip21-GD`** (guarded stepsize form covering both
non-stationary and stationary initial points): `φ_{k+1} ≤ φ_k - (γ / 2) * ‖∇f(x_k)‖ ^ 2`. -/
theorem singleNodeLyapunov_descent {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    (hL : 0 < L) (hτ : 0 < τ) (x₀ : E) (hγ_pos : 0 < γ)
    (hγ_le₁ : γ ≤ singleNodeQuadStepsize f L τ x₀)
    (hγ_le₂ : 0 < (f x₀ - fInf) + max 0 (‖gradient f x₀‖ - τ) →
      γ ≤ singleNodeRadStepsize f fInf L τ x₀)
    (k : ℕ) :
    singleNodeLyapunov f fInf γ τ x₀ 0 (k + 1) ≤
      singleNodeLyapunov f fInf γ τ x₀ 0 k -
        γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2 :=
  (singleNode_induction hf hlow hL hτ x₀ hγ_pos hγ_le₁ hγ_le₂ k).2.2.2.1

/-- **Lyapunov descent lemma for single-node `Clip21-GD`** at stepsizes bounded by
`singleNodeMaxStepsize`. -/
theorem singleNodeLyapunov_descent_of_le_maxStepsize {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    (hL : 0 < L) (hτ : 0 < τ) (x₀ : E)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ singleNodeMaxStepsize f fInf L τ x₀) (k : ℕ) :
    singleNodeLyapunov f fInf γ τ x₀ 0 (k + 1) ≤
      singleNodeLyapunov f fInf γ τ x₀ 0 k -
        γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2 := by
  rw [singleNodeMaxStepsize_eq_min f fInf hL.le] at hγ_le
  rcases le_min_iff.1 hγ_le with ⟨h1, h2⟩
  exact singleNodeLyapunov_descent hf hlow hL hτ x₀ hγ_pos h1 (fun _ ↦ h2) k

/-- **Lyapunov descent lemma for single-node `Clip21-GD`** with `G_0 = |‖∇f(x_0)‖ - τ|`. -/
theorem singleNodeLyapunov_descent_of_abs_sub {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    (hL : 0 < L) (hτ : 0 < τ) (x₀ : E) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ (1 / L) * min
      ((1 - 1 / Real.sqrt 2) / (1 + Real.sqrt (1 + 2 *
        ((1 - clipFactor τ (gradient f x₀)) ^ 2 * (1 + 2 / clipFactor τ (gradient f x₀)) /
          (1 - (1 - clipFactor τ (gradient f x₀)) *
            (1 - clipFactor τ (gradient f x₀) / 2))))))
      (τ ^ 2 / (4 * L *
        (Real.sqrt (f x₀ - fInf) + Real.sqrt ((f x₀ - fInf) +
          τ * |‖gradient f x₀‖ - τ| /
            (Real.sqrt (2 * clipFactor τ (gradient f x₀)) * L))) ^ 2)))
    (k : ℕ) :
    singleNodeLyapunov f fInf γ τ x₀ 0 (k + 1) ≤
      singleNodeLyapunov f fInf γ τ x₀ 0 k -
        γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2 := by
  rw [mul_min_of_nonneg _ _ (one_div_nonneg.2 hL.le)] at hγ_le
  rcases le_min_iff.1 hγ_le with ⟨h1, h2⟩
  have hγ_le₁ : γ ≤ singleNodeQuadStepsize f L τ x₀ := by
    rw [singleNodeQuadStepsize_def]; exact h1.trans_eq (by field_simp [hL.ne'])
  have hγ_le₂ : 0 < (f x₀ - fInf) + max 0 (‖gradient f x₀‖ - τ) →
      γ ≤ singleNodeRadStepsize f fInf L τ x₀ := by
    intro hpos'
    rw [singleNodeRadStepsize_def]
    set η := clipFactor τ (gradient f x₀)
    set F₀ := f x₀ - fInf
    set G₁ := max 0 (‖gradient f x₀‖ - τ)
    set G₂ := |‖gradient f x₀‖ - τ|
    have hη_pos : 0 < η := clipFactor_pos hτ _
    have hF₀_nn : 0 ≤ F₀ := sub_nonneg.2 (hlow x₀)
    have hβ_le : F₀ + τ * G₁ / (Real.sqrt (2 * η) * L) ≤
        F₀ + τ * G₂ / (Real.sqrt (2 * η) * L) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (max_le (abs_nonneg _) (le_abs_self _)) hτ.le) (by positivity))
    have hden_pos : 0 < Real.sqrt F₀ + Real.sqrt (F₀ + τ * G₁ / (Real.sqrt (2 * η) * L)) := by
      rcases lt_or_eq_of_le hF₀_nn with hF_pos | hF_zero
      · linarith [Real.sqrt_pos.2 hF_pos,
          Real.sqrt_nonneg (F₀ + τ * G₁ / (Real.sqrt (2 * η) * L))]
      · have hG_pos : 0 < G₁ := by linarith
        have hden_rt : 0 < Real.sqrt (2 * η) * L := by positivity
        linarith [Real.sqrt_nonneg F₀, Real.sqrt_pos.2
          (show 0 < F₀ + τ * G₁ / (Real.sqrt (2 * η) * L) by
            linarith [div_pos (mul_pos hτ hG_pos) hden_rt])]
    have hsum_le := add_le_add (le_rfl : Real.sqrt F₀ ≤ Real.sqrt F₀) (Real.sqrt_le_sqrt hβ_le)
    have hdiv_le := div_le_div_of_nonneg_left (sq_nonneg τ)
      (by positivity : 0 < 4 * L ^ 2 * (Real.sqrt F₀ + Real.sqrt (F₀ +
        τ * G₁ / (Real.sqrt (2 * η) * L))) ^ 2)
      (mul_le_mul_of_nonneg_left (sq_le_sq_of_nonneg hden_pos.le hsum_le) (by positivity))
    exact (h2.trans_eq (by field_simp [hL.ne'])).trans hdiv_le
  exact singleNodeLyapunov_descent hf hlow hL hτ x₀ hγ_pos hγ_le₁ hγ_le₂ k

/-- **Finite-time clipping deactivation, part (i)**: if `‖∇f(x_0)‖ ≤ τ`, then
`‖∇f(x_k) - v_{k-1}‖ ≤ τ` for all `k ≥ 0`. -/
theorem norm_grad_sub_singleNodePrevVel_le_of_le {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    (hL : 0 < L) (hτ : 0 < τ) (x₀ : E) (hγ_pos : 0 < γ)
    (hγ_le₁ : γ ≤ singleNodeQuadStepsize f L τ x₀)
    (hγ_le₂ : 0 < (f x₀ - fInf) + max 0 (‖gradient f x₀‖ - τ) →
      γ ≤ singleNodeRadStepsize f fInf L τ x₀)
    (hx₀ : ‖gradient f x₀‖ ≤ τ) (k : ℕ) :
    ‖gradient f (singleNodeIter f γ τ x₀ 0 k) - singleNodePrevVel f γ τ x₀ 0 k‖ ≤ τ := by
  induction k with
  | zero => simpa using hx₀
  | succ m ih =>
      simpa [singleNodePrevVel_succ] using
        (singleNode_induction hf hlow hL hτ x₀ hγ_pos hγ_le₁ hγ_le₂ m).2.2.2.2.1 ih

/-- **Finite-time clipping deactivation, part (ii)**: if `τ < ‖∇f(x_0)‖`, then
`‖∇f(x_k) - v_{k-1}‖ ≤ τ` for all `k ≥ 2 / τ * (‖∇f(x_0)‖ - τ) + 1`. -/
theorem norm_grad_sub_singleNodePrevVel_le_of_lt {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    (hL : 0 < L) (hτ : 0 < τ) (x₀ : E) (hγ_pos : 0 < γ)
    (hγ_le₁ : γ ≤ singleNodeQuadStepsize f L τ x₀)
    (hγ_le₂ : 0 < (f x₀ - fInf) + max 0 (‖gradient f x₀‖ - τ) →
      γ ≤ singleNodeRadStepsize f fInf L τ x₀)
    (hx₀ : τ < ‖gradient f x₀‖) {k : ℕ}
    (hk : 2 / τ * (‖gradient f x₀‖ - τ) + 1 ≤ (k : ℝ)) :
    ‖gradient f (singleNodeIter f γ τ x₀ 0 k) - singleNodePrevVel f γ τ x₀ 0 k‖ ≤ τ := by
  have hk_pos_real : (1 : ℝ) < (k : ℝ) := by
    linarith [mul_pos (by positivity : 0 < 2 / τ) (sub_pos.2 hx₀)]
  have hk_ge_one : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := Nat.lt_one_iff.1 (not_le.1 hlt)
    subst hk0
    norm_num at hk_pos_real
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_ge_one
  by_contra hnot
  have hlt : τ < ‖gradient f (singleNodeIter f γ τ x₀ 0 (m + 1)) -
      singleNodePrevVel f γ τ x₀ 0 (m + 1)‖ := not_le.1 hnot
  have hbd := (singleNode_induction hf hlow hL hτ x₀ hγ_pos hγ_le₁ hγ_le₂ (m + 1)).2.2.1 hlt
  have h2 : ((m + 1 : ℕ) : ℝ) * (τ / 2) < ‖gradient f x₀‖ - τ := by linarith
  have hmul := mul_lt_mul_of_pos_right h2 (by positivity : 0 < 2 / τ)
  have hid : ((m + 1 : ℕ) : ℝ) * (τ / 2) * (2 / τ) = ((m + 1 : ℕ) : ℝ) := by
    field_simp [hτ.ne']
  linarith

/-- **Single-node `Clip21-GD` convergence theorem (general stepsize):**
for `K ≥ 1` and `x̂_K` chosen uniformly from `{x_0, ..., x_{K-1}}`,
`𝔼[‖∇f(x̂_K)‖ ^ 2] ≤ (2 / γ) * (φ_0 / K)`. -/
theorem singleNode_expectation_grad_sq_le {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    (hL : 0 < L) (hτ : 0 < τ) (x₀ : E) (hγ_pos : 0 < γ)
    (hγ_le₁ : γ ≤ singleNodeQuadStepsize f L τ x₀)
    (hγ_le₂ : 0 < (f x₀ - fInf) + max 0 (‖gradient f x₀‖ - τ) →
      γ ≤ singleNodeRadStepsize f fInf L τ x₀)
    (K : ℕ) (hK : 0 < K) :
    ∫ k : Fin K, ‖gradient f (singleNodeIter f γ τ x₀ 0 k.1)‖ ^ 2
        ∂(uniformFinPMF K hK).toMeasure ≤
      2 / γ * (singleNodeLyapunov f fInf γ τ x₀ 0 0 / K) := by
  rw [integral_uniformFinPMF hK,
    Fin.sum_univ_eq_sum_range (fun k ↦ ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2) K]
  have hterm : ∀ k ∈ Finset.range K,
      ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2 ≤
        (2 / γ) * (singleNodeLyapunov f fInf γ τ x₀ 0 k -
          singleNodeLyapunov f fInf γ τ x₀ 0 (k + 1)) := by
    intro k _
    have hdesc := singleNodeLyapunov_descent hf hlow hL hτ x₀ hγ_pos hγ_le₁ hγ_le₂ k
    have hmul := mul_le_mul_of_nonneg_left
      (show γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2 ≤
        singleNodeLyapunov f fInf γ τ x₀ 0 k - singleNodeLyapunov f fInf γ τ x₀ 0 (k + 1) by
        linarith)
      (by positivity : 0 ≤ 2 / γ)
    have hid : 2 / γ * (γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2) =
        ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2 := by
      field_simp [hγ_pos.ne']
    linarith
  have hsum : ∑ k ∈ Finset.range K, ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2 ≤
      (2 / γ) * singleNodeLyapunov f fInf γ τ x₀ 0 0 := by
    calc ∑ k ∈ Finset.range K, ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2
        ≤ ∑ k ∈ Finset.range K, (2 / γ) * (singleNodeLyapunov f fInf γ τ x₀ 0 k -
            singleNodeLyapunov f fInf γ τ x₀ 0 (k + 1)) := Finset.sum_le_sum hterm
      _ = (2 / γ) * ∑ k ∈ Finset.range K, (singleNodeLyapunov f fInf γ τ x₀ 0 k -
            singleNodeLyapunov f fInf γ τ x₀ 0 (k + 1)) := by rw [← Finset.mul_sum]
      _ = (2 / γ) * (singleNodeLyapunov f fInf γ τ x₀ 0 0 -
            singleNodeLyapunov f fInf γ τ x₀ 0 K) := by
          rw [Finset.sum_range_sub' (fun k ↦ singleNodeLyapunov f fInf γ τ x₀ 0 k) K]
      _ ≤ (2 / γ) * singleNodeLyapunov f fInf γ τ x₀ 0 0 :=
          mul_le_mul_of_nonneg_left
            (by linarith [singleNodeLyapunov_nonneg hlow hγ_pos.le hτ x₀ 0 K]) (by positivity)
  have hinv_nn : 0 ≤ (K : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg K)
  calc (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2
      ≤ (K : ℝ)⁻¹ * ((2 / γ) * singleNodeLyapunov f fInf γ τ x₀ 0 0) :=
        mul_le_mul_of_nonneg_left hsum hinv_nn
    _ = 2 / γ * (singleNodeLyapunov f fInf γ τ x₀ 0 0 / K) := by ring

/-- **Single-node `Clip21-GD` convergence theorem at the maximal stepsize:**
explicit `O(1 / K)` rate `(K : ℝ) * 𝔼[‖∇f(x̂_K)‖ ^ 2] ≤ C_explicit`, valid for all `x_0`. -/
theorem singleNode_complexity_bound {L fInf τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    (hL : 0 < L) (hτ : 0 < τ) (x₀ : E) (K : ℕ) (hK : 0 < K) :
    let γ := singleNodeMaxStepsize f fInf L τ x₀
    let F₀ := f x₀ - fInf
    (K : ℝ) * ∫ k : Fin K,
      ‖gradient f (singleNodeIter f γ τ x₀ 0 k.1)‖ ^ 2 ∂(uniformFinPMF K hK).toMeasure ≤
      37 * (1 + ‖gradient f x₀‖ / τ) * max (L * F₀) (‖gradient f x₀‖ ^ 2) +
        40 * (L ^ 2 * F₀ ^ 2 / τ ^ 2) := by
  intro γ F₀
  set G₀ := max 0 (‖gradient f x₀‖ - τ)
  set C := max (L * F₀) (‖gradient f x₀‖ ^ 2)
  set R := 1 + ‖gradient f x₀‖ / τ
  have hF₀_nn : 0 ≤ F₀ := sub_nonneg.2 (hlow x₀)
  have hG₀_nn : 0 ≤ G₀ := le_max_left _ _
  have hC_nn : 0 ≤ C := (sq_nonneg ‖gradient f x₀‖).trans (le_max_right _ _)
  have hR_ge : 1 ≤ R := by linarith [show 0 ≤ ‖gradient f x₀‖ / τ by positivity]
  rcases hF₀_nn.eq_or_lt with hF₀_symm | hF₀_pos
  · have hstat : ∀ k : ℕ, ‖gradient f (singleNodeIter f γ τ x₀ 0 k)‖ ^ 2 = 0 := fun k ↦ by
      rw [(singleNode_stationary_trajectory hf hlow hF₀_symm.symm k).2.2.2.1, norm_zero,
        zero_pow two_ne_zero]
    simp only [hstat, integral_zero, mul_zero]; positivity
  · have hpos : 0 < F₀ + G₀ := add_pos_of_pos_of_nonneg hF₀_pos hG₀_nn
    have hγ_pos : 0 < γ := singleNodeMaxStepsize_pos hlow hL hτ hpos
    have hγ_min : γ = min (singleNodeQuadStepsize f L τ x₀)
        (singleNodeRadStepsize f fInf L τ x₀) :=
      singleNodeMaxStepsize_eq_min f fInf hL.le τ x₀
    have hγ_le₁ : γ ≤ singleNodeQuadStepsize f L τ x₀ := hγ_min ▸ min_le_left _ _
    have hγ_le₂ : 0 < F₀ + G₀ → γ ≤ singleNodeRadStepsize f fInf L τ x₀ :=
      fun _ ↦ hγ_min ▸ min_le_right _ _
    have hexp := singleNode_expectation_grad_sq_le hf hlow hL hτ x₀ hγ_pos hγ_le₁ hγ_le₂ K hK
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hK_mul : (K : ℝ) * ∫ k : Fin K, ‖gradient f (singleNodeIter f γ τ x₀ 0 k.1)‖ ^ 2
        ∂(uniformFinPMF K hK).toMeasure ≤
        2 * singleNodeLyapunov f fInf γ τ x₀ 0 0 / γ := by
      have hmul := mul_le_mul_of_nonneg_left hexp hK_pos.le
      have hid : (K : ℝ) * (2 / γ * (singleNodeLyapunov f fInf γ τ x₀ 0 0 / K)) =
          2 * singleNodeLyapunov f fInf γ τ x₀ 0 0 / γ := by
        field_simp [hK_pos.ne', hγ_pos.ne']
      linarith
    set η := clipFactor τ (gradient f x₀)
    set β₁ := (1 - η) ^ 2 * (1 + 2 / η) / (1 - (1 - η) * (1 - η / 2))
    set β₂ := F₀ + τ * G₀ / (Real.sqrt (2 * η) * L)
    set b₁ := singleNodeQuadStepsize f L τ x₀
    set b₂ := singleNodeRadStepsize f fInf L τ x₀
    have hb₁_pos : 0 < b₁ := lt_of_lt_of_le hγ_pos hγ_le₁
    have hb₂_pos : 0 < b₂ := lt_of_lt_of_le hγ_pos (hγ_le₂ hpos)
    have hη_pos : 0 < η := clipFactor_pos hτ _
    have hη_le : η ≤ 1 := clipFactor_le_one hτ.le _
    have hinv_η : 1 / η ≤ R := by
      dsimp only [η, R]; rw [clipFactor_def]
      split_ifs with h
      · rw [div_one]; exact hR_ge
      · have hlt : τ < ‖gradient f x₀‖ := not_le.1 h
        have hpos_g : 0 < ‖gradient f x₀‖ := hτ.trans hlt
        rw [one_div_div]; linarith
    have hden_ge : η ≤ 1 - (1 - η) * (1 - η / 2) := eta_le_one_sub_prod hη_pos.le hη_le
    have hden_pos : 0 < 1 - (1 - η) * (1 - η / 2) := hη_pos.trans_le hden_ge
    have hβ₁_le : β₁ ≤ 3 / η ^ 2 := by
      have hnum1 : (1 - η) ^ 2 ≤ 1 :=
        (sq_le_sq_of_nonneg (sub_nonneg.2 hη_le) (by linarith : 1 - η ≤ 1)).trans_eq (one_pow 2)
      have hnum2 : 1 + 2 / η ≤ 3 / η := by
        have h1 : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).2 hη_le
        linarith [show 1 + 2 / η = 1 + 2 * (1 / η) by ring, show 3 / η = 3 * (1 / η) by ring]
      have hnum_le : (1 - η) ^ 2 * (1 + 2 / η) ≤ 3 / η :=
        (mul_le_mul hnum1 hnum2 (by positivity) zero_le_one).trans_eq (one_mul _)
      calc β₁ = (1 - η) ^ 2 * (1 + 2 / η) / (1 - (1 - η) * (1 - η / 2)) := rfl
        _ ≤ (3 / η) / (1 - (1 - η) * (1 - η / 2)) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ ≤ (3 / η) / η := div_le_div_of_nonneg_left (by positivity) hη_pos hden_ge
        _ = 3 / η ^ 2 := by ring
    have hsqrt_β₁ : 1 + Real.sqrt (1 + 2 * β₁) ≤ 4 * R := by
      have hsq_le : 1 + 2 * β₁ ≤ (3 / η) ^ 2 := by
        have h1 : (1 : ℝ) ≤ 1 / η ^ 2 := (one_le_div (sq_pos_of_pos hη_pos)).2 (by nlinarith)
        calc 1 + 2 * β₁
            ≤ 1 / η ^ 2 + 2 * (3 / η ^ 2) := by linarith
          _ = 7 / η ^ 2 := by ring
          _ ≤ 9 / η ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg η)
          _ = (3 / η) ^ 2 := by ring
      have hrt : Real.sqrt (1 + 2 * β₁) ≤ 3 / η := Real.sqrt_le_iff.2 ⟨by positivity, hsq_le⟩
      have h1 : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).2 hη_le
      linarith [show 1 / η + 3 / η = 4 * (1 / η) by ring,
        mul_le_mul_of_nonneg_left hinv_η (by norm_num : (0 : ℝ) ≤ 4)]
    have hinv_b₁ : 2 * F₀ / b₁ ≤ 28 * R * C := by
      dsimp only [b₁]; rw [singleNodeQuadStepsize_def]
      have hdiv_eq : 2 * F₀ / ((1 - 1 / Real.sqrt 2) / (L * (1 + Real.sqrt (1 + 2 * β₁)))) =
          (1 / (1 - 1 / Real.sqrt 2)) * (2 * (L * F₀) * (1 + Real.sqrt (1 + 2 * β₁))) := by
        field_simp [one_sub_inv_sqrt_two_pos.ne']
      rw [hdiv_eq]
      have h1 : 1 / (1 - 1 / Real.sqrt 2) ≤ 7 / 2 := inv_one_sub_inv_sqrt_two_lt.le
      have h2 : 2 * (L * F₀) * (1 + Real.sqrt (1 + 2 * β₁)) ≤ 2 * C * (4 * R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
          hsqrt_β₁ (by positivity) (by positivity)
      calc (1 / (1 - 1 / Real.sqrt 2)) * (2 * (L * F₀) * (1 + Real.sqrt (1 + 2 * β₁)))
          ≤ (7 / 2) * (2 * C * (4 * R)) := mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = 28 * R * C := by ring
    have hcross : (L * F₀ * G₀) / (τ * Real.sqrt (2 * η)) ≤
        (L ^ 2 * F₀ ^ 2 / τ ^ 2 + R * C) / 2 := by
      rcases le_or_gt ‖gradient f x₀‖ τ with hle | hlt
      · have hG₀_zero : G₀ = 0 := max_eq_left (sub_nonpos.2 hle)
        rw [hG₀_zero, mul_zero, zero_div]; positivity
      · have hG₀_le : G₀ ≤ ‖gradient f x₀‖ := by
          dsimp only [G₀]; rw [max_eq_right (sub_nonneg.2 hlt.le)]; linarith
        have hη_eq : η = τ / ‖gradient f x₀‖ := clipFactor_of_lt_norm hlt
        set g := ‖gradient f x₀‖
        have hg_pos : 0 < g := hτ.trans hlt
        have hinv_sqrt_le : 1 / Real.sqrt (2 * η) ≤ Real.sqrt (g / τ) := by
          have h1 : Real.sqrt (2 * η) = Real.sqrt 2 * Real.sqrt η := Real.sqrt_mul zero_le_two η
          have h2 : Real.sqrt η ≤ Real.sqrt 2 * Real.sqrt η :=
            le_mul_of_one_le_left (Real.sqrt_nonneg η) (Real.one_le_sqrt.2 (by norm_num))
          have h3 : 1 / Real.sqrt (2 * η) ≤ 1 / Real.sqrt η := by
            rw [h1]; exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 hη_pos) h2
          have h4 : 1 / Real.sqrt η = Real.sqrt (g / τ) := by
            rw [hη_eq, Real.sqrt_div hτ.le, one_div_div, Real.sqrt_div hg_pos.le]
          linarith
        have hstep1 : (L * F₀ * G₀) / (τ * Real.sqrt (2 * η)) ≤
            (L * F₀ / τ) * (Real.sqrt (g / τ) * g) := by
          rw [show (L * F₀ * G₀) / (τ * Real.sqrt (2 * η)) =
            (L * F₀ / τ) * ((1 / Real.sqrt (2 * η)) * G₀) by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hinv_sqrt_le hG₀_le hG₀_nn (by positivity)) (by positivity)
        have hamgm : (L * F₀ / τ) * (Real.sqrt (g / τ) * g) ≤
            ((L * F₀ / τ) ^ 2 + (Real.sqrt (g / τ) * g) ^ 2) / 2 := by
          nlinarith [sq_nonneg (L * F₀ / τ - Real.sqrt (g / τ) * g)]
        have hsq1 : (L * F₀ / τ) ^ 2 = L ^ 2 * F₀ ^ 2 / τ ^ 2 := by ring
        have hsq2 : (Real.sqrt (g / τ) * g) ^ 2 ≤ R * C := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          exact mul_le_mul (by dsimp only [R]; linarith) (le_max_right _ _)
            (sq_nonneg g) (by positivity)
        linarith
    have hinv_b₂ : 2 * F₀ / b₂ ≤ 8 * R * C + 40 * (L ^ 2 * F₀ ^ 2 / τ ^ 2) := by
      dsimp only [b₂]; rw [singleNodeRadStepsize_def]
      have hdiv_eq : 2 * F₀ / (τ ^ 2 / (4 * L ^ 2 * (Real.sqrt F₀ + Real.sqrt β₂) ^ 2)) =
          (8 * L ^ 2 * F₀ / τ ^ 2) * (Real.sqrt F₀ + Real.sqrt β₂) ^ 2 := by
        field_simp [hτ.ne']; norm_num
      rw [hdiv_eq]
      have hsum_sq : (Real.sqrt F₀ + Real.sqrt β₂) ^ 2 ≤
          4 * F₀ + 2 * τ * G₀ / (Real.sqrt (2 * η) * L) := by
        have h1 : (Real.sqrt F₀ + Real.sqrt β₂) ^ 2 ≤
            2 * Real.sqrt F₀ ^ 2 + 2 * Real.sqrt β₂ ^ 2 :=
          by nlinarith [sq_nonneg (Real.sqrt F₀ - Real.sqrt β₂)]
        dsimp only [β₂] at h1 ⊢
        rw [Real.sq_sqrt hF₀_nn, Real.sq_sqrt (by positivity)] at h1
        linarith [show 2 * F₀ + 2 * (F₀ + τ * G₀ / (Real.sqrt (2 * η) * L)) =
          4 * F₀ + 2 * τ * G₀ / (Real.sqrt (2 * η) * L) by ring]
      have hmul := mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ 8 * L ^ 2 * F₀ / τ ^ 2)
      have hid : (8 * L ^ 2 * F₀ / τ ^ 2) * (4 * F₀ + 2 * τ * G₀ / (Real.sqrt (2 * η) * L)) =
          32 * (L ^ 2 * F₀ ^ 2 / τ ^ 2) + 16 * ((L * F₀ * G₀) / (τ * Real.sqrt (2 * η))) := by
        field_simp [hτ.ne', hL.ne', (Real.sqrt_pos.2 (mul_pos zero_lt_two hη_pos)).ne']; ring
      linarith
    have hinv_γ : 2 * F₀ / γ ≤ 36 * R * C + 40 * (L ^ 2 * F₀ ^ 2 / τ ^ 2) := by
      have hle_sum : 1 / γ ≤ 1 / b₁ + 1 / b₂ := by
        rw [hγ_min]
        rcases le_total b₁ b₂ with h12 | h21
        · rw [min_eq_left h12]; linarith [show 0 ≤ 1 / b₂ by positivity]
        · rw [min_eq_right h21]; linarith [show 0 ≤ 1 / b₁ by positivity]
      have hmul := mul_le_mul_of_nonneg_left hle_sum (by positivity : 0 ≤ 2 * F₀)
      have hid0 : 2 * F₀ * (1 / γ) = 2 * F₀ / γ := by ring
      have hid1 : 2 * F₀ * (1 / b₁ + 1 / b₂) = 2 * F₀ / b₁ + 2 * F₀ / b₂ := by ring
      linarith
    have herr_term : 2 * (γ / (2 * (1 - (1 - η) * (1 - η / 2)))) * G₀ ^ 2 / γ ≤ R * C := by
      rw [show 2 * (γ / (2 * (1 - (1 - η) * (1 - η / 2)))) * G₀ ^ 2 / γ =
          (1 / (1 - (1 - η) * (1 - η / 2))) * G₀ ^ 2 by field_simp [hγ_pos.ne', hden_pos.ne']]
      have h1 : 1 / (1 - (1 - η) * (1 - η / 2)) ≤ R :=
        (div_le_div_of_nonneg_left zero_le_one hη_pos hden_ge).trans hinv_η
      have hG₀_le : G₀ ≤ ‖gradient f x₀‖ := by
        dsimp only [G₀]
        rcases le_total ‖gradient f x₀‖ τ with hle | hlt
        · rw [max_eq_left (sub_nonpos.2 hle)]; exact norm_nonneg _
        · rw [max_eq_right (sub_nonneg.2 hlt)]; linarith
      exact mul_le_mul h1 ((sq_le_sq_of_nonneg hG₀_nn hG₀_le).trans (le_max_right _ _))
        (sq_nonneg G₀) (by positivity)
    have hlyap_split : 2 * singleNodeLyapunov f fInf γ τ x₀ 0 0 / γ =
        2 * F₀ / γ + 2 * (γ / (2 * (1 - (1 - η) * (1 - η / 2)))) * G₀ ^ 2 / γ := by
      rw [singleNodeLyapunov_zero]
      have herr : ‖gradient f x₀ - (0 + clip τ (gradient f x₀ - 0))‖ = G₀ := by
        rw [zero_add, sub_zero, norm_sub_rev, norm_clip_sub_eq_max hτ.le]
      change 2 * (F₀ + γ / (2 * (1 - (1 - η) * (1 - η / 2))) *
          ‖gradient f x₀ - (0 + clip τ (gradient f x₀ - 0))‖ ^ 2) / γ = _
      rw [herr]; ring
    linarith

/-- **Single-node `Clip21-GD` convergence theorem at the maximal stepsize (divided form):**
`𝔼[‖∇f(x̂_K)‖ ^ 2] ≤ (37 * (1 + ‖∇f(x_0)‖ / τ) * max (L * F_0) ‖∇f(x_0)‖ ^ 2 +`
`40 * (L ^ 2 * F_0 ^ 2 / τ ^ 2)) / K`. -/
theorem singleNode_complexity_div_K_le {L fInf τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    (hL : 0 < L) (hτ : 0 < τ) (x₀ : E) (K : ℕ) (hK : 0 < K) :
    let γ := singleNodeMaxStepsize f fInf L τ x₀
    let F₀ := f x₀ - fInf
    ∫ k : Fin K,
      ‖gradient f (singleNodeIter f γ τ x₀ 0 k.1)‖ ^ 2 ∂(uniformFinPMF K hK).toMeasure ≤
      (37 * (1 + ‖gradient f x₀‖ / τ) * max (L * F₀) (‖gradient f x₀‖ ^ 2) +
        40 * (L ^ 2 * F₀ ^ 2 / τ ^ 2)) / K := by
  intro γ F₀
  exact (le_div_iff₀' (Nat.cast_pos.2 hK)).2 (singleNode_complexity_bound hf hlow hL hτ x₀ K hK)

end MainConvergence

/-! ### Non-vacuity witness -/

section NonVacuityWitness

/-- Concrete 2-dimensional non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`:
for `f x = ‖x‖ ^ 2 / 2`, `x₀ = !₂[3, 4]`, `fInf = 0`, `L = 1`, `τ = 1`, clipping is active
initially (`‖∇f(x₀)‖ = 5 > 1`), `singleNodeMaxStepsize f 0 1 1 x₀ > 0`, clipping becomes
inactive for all `k ≥ 9`, and the explicit `O(1 / K)` complexity bound holds for all `K ≥ 1`. -/
theorem singleNode_nonvacuity_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let γ := singleNodeMaxStepsize f 0 1 1 x₀
    TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ≤ f y) ∧
      1 < ‖gradient f x₀‖ ∧
      0 < γ ∧
      (∀ k : ℕ, 9 ≤ k →
        ‖gradient f (singleNodeIter f γ 1 x₀ 0 k) -
          singleNodePrevVel f γ 1 x₀ 0 k‖ ≤ 1) ∧
      (∀ (K : ℕ) (hK : 0 < K),
        (K : ℝ) * ∫ k : Fin K,
          ‖gradient f (singleNodeIter f γ 1 x₀ 0 k.1)‖ ^ 2 ∂(uniformFinPMF K hK).toMeasure ≤
          37 * (1 + ‖gradient f x₀‖ / 1) * max (1 * (f x₀ - 0)) (‖gradient f x₀‖ ^ 2) +
            40 * (1 ^ 2 * (f x₀ - 0) ^ 2 / 1 ^ 2)) := by
  intro f x₀ γ
  have hf_id : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hgrad : gradient f = id :=
    funext (PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf_id)
  have hf : TauCeti.HasLipschitzGrad 1 f (gradient f) := by rw [hgrad]; exact hf_id
  have hlow : ∀ y : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ≤ f y := fun y ↦ by
    dsimp only [f]; positivity
  have hx₀_sq : ‖x₀‖ ^ 2 = 25 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x₀]; norm_num
  have hx₀_norm : ‖x₀‖ = 5 := by
    have h25 : (25 : ℝ) = 5 ^ 2 := by norm_num
    rw [← Real.sqrt_sq (norm_nonneg x₀), hx₀_sq, h25, Real.sqrt_sq (by norm_num)]
  have hgrad_x₀ : ‖gradient f x₀‖ = 5 := by rw [hgrad, id_eq, hx₀_norm]
  have hlt_tau : (1 : ℝ) < ‖gradient f x₀‖ := by linarith
  have hpos : 0 < (f x₀ - 0) + max 0 (‖gradient f x₀‖ - 1) := by
    have hf_x₀ : f x₀ = 25 / 2 := by dsimp only [f]; rw [hx₀_sq]
    linarith [le_max_left (0 : ℝ) (‖gradient f x₀‖ - 1)]
  have hγ_pos : 0 < γ := singleNodeMaxStepsize_pos hlow zero_lt_one zero_lt_one hpos
  have hγ_min : γ = min (singleNodeQuadStepsize f 1 1 x₀) (singleNodeRadStepsize f 0 1 1 x₀) :=
    singleNodeMaxStepsize_eq_min f 0 zero_le_one 1 x₀
  have hγ_le₁ : γ ≤ singleNodeQuadStepsize f 1 1 x₀ := hγ_min ▸ min_le_left _ _
  have hγ_le₂ : 0 < (f x₀ - 0) + max 0 (‖gradient f x₀‖ - 1) →
      γ ≤ singleNodeRadStepsize f 0 1 1 x₀ :=
    fun _ ↦ hγ_min ▸ min_le_right _ _
  refine ⟨hf, hlow, hlt_tau, hγ_pos, fun k hk ↦ ?_, fun K hK ↦ ?_⟩
  · have hk_real : (2 : ℝ) / 1 * (‖gradient f x₀‖ - 1) + 1 ≤ (k : ℝ) := by
      have hk' : (9 : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
      linarith
    exact norm_grad_sub_singleNodePrevVel_le_of_lt hf hlow zero_lt_one zero_lt_one x₀ hγ_pos
      hγ_le₁ hγ_le₂ hlt_tau hk_real
  · exact singleNode_complexity_bound hf hlow zero_lt_one zero_lt_one x₀ K hK

end NonVacuityWitness

end Papers.arxiv_2305_18929

end
