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

public import Papers.arxiv_2305_18929.DPClipClaims

/-!
# DP-Clip21-GD Pathwise Lyapunov Contraction and Residual Invariance

Unified one-step shift-residual contraction, inactive-clipping invariance, and inductive pathwise
Lyapunov boundedness and contraction for `DP-Clip21-GD` under Polyak–Łojasiewicz geometry
(`arXiv:2305.18929v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_18929.dpClip21_worker_residual_sq_succ_le`: one-step Young contraction of
  worker shift residuals with bounded additive noise.
* `Papers.arxiv_2305_18929.dpClip21_step_contraction_of_residual_le`: unified one-step Lyapunov
  contraction under Polyak–Łojasiewicz geometry.
* `Papers.arxiv_2305_18929.dpClip21_inactive_invariance`: invariance of the clipping-free regime
  `∀ i, ‖∇ f_i(x_k) - v_{k-1}^i‖ ≤ τ`.
* `Papers.arxiv_2305_18929.dpClip21_pathwise_descent`,
  `Papers.arxiv_2305_18929.dpClip21_pathwise_descent_explicit`: pathwise Lyapunov boundedness,
  residual invariance/shrinkage, and one-step contraction under the guarded deterministic stepsize
  condition `B ≤ τ ∨ γ * (B - τ / 2)^2 ≤ F₀` and under the unconditionally feasible explicit
  stepsize condition `2 * LMax * γ * max 0 (B - τ / 2) ≤ τ / 8`.
* `Papers.arxiv_2305_18929.dpClip21_case2_off_counterexample`: counterexample to the literal
  Case-2 (`|I_k| = 0`) inequality `\eqref{eq:DP_DescentIneq_DP_Off}`.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`):

* Appendix N.2 (proof of `thm:DP-clippedEF21`, `\eqref{eqn:TrickFromEF21_DP}`,
  `\eqref{eq:detailed_descent_inequality_DP}`, `\eqref{eq:DP_DescentIneq_DP_Case1}`,
  `\eqref{eq:DP_DescentIneq_DP_Off}`, and Case-2 invariance lines 2149–2176):
  `dpClip21_worker_residual_sq_succ_le`, `dpClip21_step_contraction_of_residual_le`,
  `dpClip21_inactive_invariance`, `dpClip21_pathwise_descent`,
  `dpClip21_pathwise_descent_explicit`, `dpClip21_case2_off_counterexample`.

## Formalization Notes

* On lines 2135–2142 of `Clip21-neurIPS.tex` (Case 2, `|I_k| = 0`,
  `\eqref{eq:DP_DescentIneq_DP_Off}`), the proof writes `φ_{k+1} = f(x_{k+1}) - f_⋆`, omitting the
  Lyapunov shift-error term `(2 * γ / η) * (1 / n) * ∑ i, ‖∇ f_i(x_{k+1}) - v_{k+1}^i‖^2` (which
  equals `(2 * γ / η) * (1 / n) * ∑ i, ‖z_k^i‖^2` even when clipping is inactive, refuting
  `φ_{k+1} ≤ (1 - γ * μ) * φ_k + (γ / 2) * ν^2` in `dpClip21_case2_off_counterexample`). Evaluating
  the unified contraction argument (`dpClip21_step_contraction_of_residual_le`) across both active
  and inactive clipping regimes recovers the `(2 * γ / η) * (1 + 2 / η) * (1 / n) * ∑ i, ‖z_k^i‖^2`
  bound stated in `thm:DP-clippedEF21`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

private lemma sqrt_add_le_lyap (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [show (Real.sqrt a + Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) + Real.sqrt b ^ 2 by ring,
    Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma one_sub_div_sqrt_two_lt_half_lyap : 1 - 1 / Real.sqrt 2 < 1 / 2 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hgt : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := one_div_lt_one_div_of_lt hpos hlt
  linarith

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-! ### Pathwise Lyapunov contraction and residual invariance -/

section DPClipPathwiseContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One-step shift-residual contraction: if every worker residual at `x_{k+1}` has norm at most
`max B τ`, then
`‖∇ f_i(x_{k+1}) - v_{k+1}^i‖ ^ 2 ≤ (1 - η / 2) ^ 2 * ‖∇ f_i(x_k) - v_k^i‖ ^ 2 +
(1 + 2 / η) * (1 - η) * (1 - η / 2) * LMax ^ 2 * ‖x_{k+1} - x_k‖ ^ 2 +
(1 + 2 / η) * ‖clip ν (ζ (k + 1) i)‖ ^ 2`. -/
theorem dpClip21_worker_residual_sq_succ_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {LMax γ τ ν : ℝ} (hτ : 0 < τ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    {x₀ : E} (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) (i : Fin n)
    (hres : ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ (k + 1)) -
        dpClip21Vel f γ τ ν x₀ vInit ζ k i‖ ≤ max (dpClip21MaxGradNorm hn f x₀) τ) :
    let η := dpClip21Eta hn f τ x₀
    let xk := dpClip21Iter f γ τ ν x₀ vInit ζ k
    let xNext := dpClip21Iter f γ τ ν x₀ vInit ζ (k + 1)
    let vk := dpClip21Vel f γ τ ν x₀ vInit ζ k i
    let vNext := dpClip21Vel f γ τ ν x₀ vInit ζ (k + 1) i
    ‖gradient (f i) xNext - vNext‖ ^ 2 ≤
      (1 - η / 2) ^ 2 * ‖gradient (f i) xk - vk‖ ^ 2 +
        (1 + 2 / η) * (1 - η) * (1 - η / 2) * LMax ^ 2 * ‖xNext - xk‖ ^ 2 +
        (1 + 2 / η) * ‖clip ν (ζ (k + 1) i)‖ ^ 2 := by
  intro η xk xNext vk vNext
  have hη_pos : 0 < η := dpClip21Eta_pos hn f hτ x₀
  have hη_le : η ≤ 1 := dpClip21Eta_le_one hn f hτ.le x₀
  set u := gradient (f i) xNext - vk
  set z := clip ν (ζ (k + 1) i)
  have hsub : gradient (f i) xNext - vNext = (u - clip τ u) + (-z) := by
    dsimp only [vNext, u, z, xNext, vk]
    rw [dpClip21Vel_succ_apply]
    module
  have hy1 := norm_add_sq_le_young (half_pos hη_pos) (u - clip τ u) (-z)
  rw [norm_neg, show (η / 2)⁻¹ = 2 / η by ring] at hy1
  have hclip_sq : ‖u - clip τ u‖ ^ 2 ≤ (1 - η) ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sub_clip_sq_eq hτ.le]
    have hη_le_cf : η ≤ clipFactor τ u :=
      dpClip21Eta_le_clipFactor_of_le_max hn f hτ.le x₀ hres
    have hcf_le_one : clipFactor τ u ≤ 1 := clipFactor_le_one hτ.le u
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _)
  have hu_young : ‖u‖ ^ 2 ≤
      (1 + η / 2) * ‖gradient (f i) xk - vk‖ ^ 2 +
        (1 + 2 / η) * (LMax ^ 2 * ‖xNext - xk‖ ^ 2) := by
    have hu_split : u = (gradient (f i) xk - vk) + (gradient (f i) xNext - gradient (f i) xk) := by
      dsimp only [u]; module
    have hy2 := norm_add_sq_le_young (half_pos hη_pos)
      (gradient (f i) xk - vk) (gradient (f i) xNext - gradient (f i) xk)
    rw [← hu_split, show (η / 2)⁻¹ = 2 / η by ring] at hy2
    have hgrad_lip : ‖gradient (f i) xNext - gradient (f i) xk‖ ^ 2 ≤
        LMax ^ 2 * ‖xNext - xk‖ ^ 2 := by
      have h1 : ‖gradient (f i) xNext - gradient (f i) xk‖ ≤ LMax * ‖xNext - xk‖ :=
        ((hf_i i).lipschitz xNext xk).trans
          (mul_le_mul_of_nonneg_right (hLMax i) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow LMax _ 2)
    linarith [mul_le_mul_of_nonneg_left hgrad_lip (by positivity : 0 ≤ 1 + 2 / η)]
  have hcoef1 : (1 + η / 2) * (1 - η) ^ 2 * (1 + η / 2) ≤ (1 - η / 2) ^ 2 := by
    have hfac : (1 + η / 2) * (1 - η) ≤ 1 - η / 2 := by nlinarith [sq_nonneg η]
    have hnn : 0 ≤ (1 + η / 2) * (1 - η) := mul_nonneg (by positivity) (by linarith)
    calc (1 + η / 2) * (1 - η) ^ 2 * (1 + η / 2)
        = ((1 + η / 2) * (1 - η)) ^ 2 := by ring
      _ ≤ (1 - η / 2) ^ 2 := pow_le_pow_left₀ hnn hfac 2
  have hcoef2 : (1 + η / 2) * (1 - η) ^ 2 * (1 + 2 / η) ≤
      (1 + 2 / η) * (1 - η) * (1 - η / 2) := by
    have hfac : (1 + η / 2) * (1 - η) ≤ 1 - η / 2 := by nlinarith [sq_nonneg η]
    have hnn : 0 ≤ (1 + 2 / η) * (1 - η) := mul_nonneg (by positivity) (by linarith)
    calc (1 + η / 2) * (1 - η) ^ 2 * (1 + 2 / η)
        = ((1 + 2 / η) * (1 - η)) * ((1 + η / 2) * (1 - η)) := by ring
      _ ≤ ((1 + 2 / η) * (1 - η)) * (1 - η / 2) := mul_le_mul_of_nonneg_left hfac hnn
      _ = (1 + 2 / η) * (1 - η) * (1 - η / 2) := by ring
  rw [hsub]
  have hstep1 : (1 + η / 2) * ‖u - clip τ u‖ ^ 2 ≤
      (1 + η / 2) * (1 - η) ^ 2 * ‖u‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hclip_sq (by positivity : 0 ≤ 1 + η / 2)]
  have hstep2 : (1 + η / 2) * (1 - η) ^ 2 * ‖u‖ ^ 2 ≤
      (1 + η / 2) * (1 - η) ^ 2 * (1 + η / 2) * ‖gradient (f i) xk - vk‖ ^ 2 +
        (1 + η / 2) * (1 - η) ^ 2 * (1 + 2 / η) * (LMax ^ 2 * ‖xNext - xk‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hu_young
      (mul_nonneg (by positivity : 0 ≤ 1 + η / 2) (sq_nonneg (1 - η)))
    linarith
  have hm1 := mul_le_mul_of_nonneg_right hcoef1 (sq_nonneg ‖gradient (f i) xk - vk‖)
  have hm2 := mul_le_mul_of_nonneg_right hcoef2
    (mul_nonneg (sq_nonneg LMax) (sq_nonneg ‖xNext - xk‖))
  linarith

/-- Unified one-step Lyapunov contraction for `DP-Clip21-GD`: whenever
`∀ i, ‖∇ f_i(x_{k+1}) - v_k^i‖ ≤ max B τ`,
`φ_{k+1} ≤ (1 - γ * μ) * φ_k - (γ / 4) * ‖v_k‖ ^ 2 +
(2 * γ / η) * (1 + 2 / η) * ((n : ℝ)⁻¹ * ∑ i, ‖clip ν (ζ (k + 1) i)‖ ^ 2)`. -/
theorem dpClip21_step_contraction_of_residual_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax μ fStar γ τ ν : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    {x₀ : E} (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ)
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ))
    (hγ_quad : γ ≤ 1 / (L * (1 + Real.sqrt (1 +
      8 * ((1 + 2 / dpClip21Eta hn f τ x₀) * (1 - dpClip21Eta hn f τ x₀) *
        (1 - dpClip21Eta hn f τ x₀ / 2) / dpClip21Eta hn f τ x₀ * (LMax / L) ^ 2)))))
    (hres : ∀ i : Fin n,
      ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ (k + 1)) -
        dpClip21Vel f γ τ ν x₀ vInit ζ k i‖ ≤ max (dpClip21MaxGradNorm hn f x₀) τ) :
    let η := dpClip21Eta hn f τ x₀
    dpClip21Lyapunov f fStar γ τ ν η x₀ vInit ζ (k + 1) ≤
      (1 - γ * μ) * dpClip21Lyapunov f fStar γ τ ν η x₀ vInit ζ k -
        (γ / 4) * ‖dpClip21AvgVel f γ τ ν x₀ vInit ζ k‖ ^ 2 +
        (2 * γ / η) * (1 + 2 / η) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖clip ν (ζ (k + 1) i)‖ ^ 2) := by
  intro η
  set fAvg : E → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
  set xk := dpClip21Iter f γ τ ν x₀ vInit ζ k
  set xNext := dpClip21Iter f γ τ ν x₀ vInit ζ (k + 1)
  set vk := dpClip21Vel f γ τ ν x₀ vInit ζ k
  set vAvg := dpClip21AvgVel f γ τ ν x₀ vInit ζ k
  set β₁ := (1 + 2 / η) * (1 - η) * (1 - η / 2) / η * (LMax / L) ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hη_pos : 0 < η := dpClip21Eta_pos hn f hτ x₀
  have hη_le : η ≤ 1 := dpClip21Eta_le_one hn f hτ.le x₀
  have hμ_pos : 0 < μ := hPL.pos
  have hdesc := descent_inexact_step hγ_pos hf xk vAvg
  change fAvg xNext ≤ fAvg xk - γ / 2 * ‖gradient fAvg xk‖ ^ 2 -
    (1 / (2 * γ) - L / 2) * ‖xNext - xk‖ ^ 2 + γ / 2 * ‖gradient fAvg xk - vAvg‖ ^ 2 at hdesc
  have hpl_step : (fAvg xk - fStar) - γ / 2 * ‖gradient fAvg xk‖ ^ 2 ≤
      (1 - γ * μ) * (fAvg xk - fStar) := by
    have hpl_x := hPL.two_mul_sub_le_norm_sq xk
    have hmul := mul_le_mul_of_nonneg_left hpl_x (by positivity : 0 ≤ γ / 2)
    linarith
  have havg_err : ‖gradient fAvg xk - vAvg‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) xk - vk i‖ ^ 2 := by
    have hdiff : gradient fAvg xk - vAvg =
        (n : ℝ)⁻¹ • ∑ i : Fin n, (gradient (f i) xk - vk i) := by
      dsimp only [vAvg, vk]
      rw [gradient_avg_eq hf_i xk, dpClip21AvgVel_def, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff]
    exact norm_avg_sq_le_avg_norm_sq hn fun i ↦ gradient (f i) xk - vk i
  have hsum_res : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gradient (f i) xNext - dpClip21Vel f γ τ ν x₀ vInit ζ (k + 1) i‖ ^ 2 ≤
      (1 - η / 2) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) xk - vk i‖ ^ 2) +
        (1 + 2 / η) * (1 - η) * (1 - η / 2) * LMax ^ 2 * ‖xNext - xk‖ ^ 2 +
        (1 + 2 / η) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖clip ν (ζ (k + 1) i)‖ ^ 2) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      dpClip21_worker_residual_sq_succ_le hn hτ hf_i hLMax vInit ζ k i (hres i)
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hmul
    have hn_cancel : (n : ℝ)⁻¹ * ((n : ℝ) *
        ((1 + 2 / η) * (1 - η) * (1 - η / 2) * LMax ^ 2 * ‖xNext - xk‖ ^ 2)) =
        (1 + 2 / η) * (1 - η) * (1 - η / 2) * LMax ^ 2 * ‖xNext - xk‖ ^ 2 := by
      field_simp [hn_pos.ne']
    linarith
  have herr_coef : γ / 2 + (2 * γ / η) * (1 - η / 2) ^ 2 ≤ (1 - γ * μ) * (2 * γ / η) := by
    have hsq_le : (1 - η / 2) ^ 2 ≤ 1 - η / 2 := by nlinarith [hη_pos, hη_le]
    have h1 : γ / 2 + (2 * γ / η) * (1 - η / 2) ^ 2 ≤ (1 - η / 4) * (2 * γ / η) := by
      have hm := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ 2 * γ / η)
      have hid : γ / 2 + (2 * γ / η) * (1 - η / 2) = (1 - η / 4) * (2 * γ / η) := by
        field_simp [hη_pos.ne']
        ring
      linarith
    have hγμ_le : γ * μ ≤ η / 4 := by
      have := (le_div_iff₀ (mul_pos (by norm_num) hμ_pos)).1 hγ_mu
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hstep_coef : 1 / (4 * γ) ≤
      1 / (2 * γ) - L / 2 - (2 * γ / η) * ((1 + 2 / η) * (1 - η) * (1 - η / 2) * LMax ^ 2) := by
    have hβ₁_nn : 0 ≤ β₁ :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
        (by linarith)) hη_pos.le) (sq_nonneg _)
    have hγ_quad' : γ ≤ 2 / (L * (2 + Real.sqrt ((2 : ℝ) ^ 2 + 4 * (8 * β₁)))) := by
      have hsq_rw : Real.sqrt ((2 : ℝ) ^ 2 + 4 * (8 * β₁)) = 2 * Real.sqrt (1 + 8 * β₁) := by
        rw [show (2 : ℝ) ^ 2 + 4 * (8 * β₁) = 4 * (1 + 8 * β₁) by ring,
          Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
      have hden_pos : 0 < 1 + Real.sqrt (1 + 8 * β₁) := by positivity
      have hfrac_rw : 2 / (L * (2 + 2 * Real.sqrt (1 + 8 * β₁))) =
          1 / (L * (1 + Real.sqrt (1 + 8 * β₁))) := by
        field_simp [hL.ne', hden_pos.ne']
      rw [hsq_rw, hfrac_rw]
      exact hγ_quad
    have hq := stepsize_quadratic_bound hL (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg (by norm_num) hβ₁_nn) (by positivity) hγ_pos hγ_quad'
    have hβL : γ * (8 * β₁) * L ^ 2 =
        γ * (8 * ((1 + 2 / η) * (1 - η) * (1 - η / 2) / η) * LMax ^ 2) := by
      dsimp only [β₁]
      field_simp [hL.ne']
    rw [hβL] at hq
    have hdiv4 : 0 ≤ (1 / γ - 2 * L -
        γ * (8 * ((1 + 2 / η) * (1 - η) * (1 - η / 2) / η) * LMax ^ 2)) / 4 :=
      div_nonneg hq (by norm_num)
    have hrew : (1 / γ - 2 * L -
        γ * (8 * ((1 + 2 / η) * (1 - η) * (1 - η / 2) / η) * LMax ^ 2)) / 4 =
        (1 / (2 * γ) - L / 2 -
          (2 * γ / η) * ((1 + 2 / η) * (1 - η) * (1 - η / 2) * LMax ^ 2)) - 1 / (4 * γ) := by
      field_simp [hγ_pos.ne', hη_pos.ne']
      ring
    linarith
  have hdx_sq : (1 / (4 * γ)) * ‖xNext - xk‖ ^ 2 = (γ / 4) * ‖vAvg‖ ^ 2 := by
    have hdx : xNext - xk = -(γ • vAvg) := by
      dsimp only [xNext, xk, vAvg]
      rw [dpClip21Iter_succ]
      module
    rw [hdx, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
    field_simp [hγ_pos.ne']
  rw [dpClip21Lyapunov_def, dpClip21Lyapunov_def]
  dsimp only
  change (fAvg xNext - fStar) + (2 * γ / η) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖gradient (f i) xNext - dpClip21Vel f γ τ ν x₀ vInit ζ (k + 1) i‖ ^ 2) ≤
    (1 - γ * μ) * ((fAvg xk - fStar) +
      (2 * γ / η) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) xk - vk i‖ ^ 2)) -
      (γ / 4) * ‖vAvg‖ ^ 2 +
      (2 * γ / η) * (1 + 2 / η) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖clip ν (ζ (k + 1) i)‖ ^ 2)
  set E_k := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) xk - vk i‖ ^ 2
  set E_next := (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gradient (f i) xNext - dpClip21Vel f γ τ ν x₀ vInit ζ (k + 1) i‖ ^ 2
  set Z_next := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖clip ν (ζ (k + 1) i)‖ ^ 2
  have hE_k_nn : 0 ≤ E_k :=
    mul_nonneg (inv_nonneg.2 hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hm_res := mul_le_mul_of_nonneg_left hsum_res (by positivity : 0 ≤ 2 * γ / η)
  have hm_avg := mul_le_mul_of_nonneg_left havg_err (by positivity : 0 ≤ γ / 2)
  have hm_err := mul_le_mul_of_nonneg_right herr_coef hE_k_nn
  have hm_step := mul_le_mul_of_nonneg_right hstep_coef (sq_nonneg ‖xNext - xk‖)
  have hlin_alg :
      (2 * γ / η) * ((1 - η / 2) ^ 2 * E_k +
        (1 + 2 / η) * (1 - η) * (1 - η / 2) * LMax ^ 2 * ‖xNext - xk‖ ^ 2 +
        (1 + 2 / η) * Z_next) =
      (2 * γ / η) * (1 - η / 2) ^ 2 * E_k +
        (2 * γ / η) * ((1 + 2 / η) * (1 - η) * (1 - η / 2) * LMax ^ 2) * ‖xNext - xk‖ ^ 2 +
        (2 * γ / η) * (1 + 2 / η) * Z_next := by ring
  have hlin_rhs :
      (1 - γ * μ) * ((fAvg xk - fStar) + (2 * γ / η) * E_k) =
      (1 - γ * μ) * (fAvg xk - fStar) + (1 - γ * μ) * (2 * γ / η) * E_k := by ring
  have hlin_dx :
      (1 / (2 * γ) - L / 2 -
        (2 * γ / η) * ((1 + 2 / η) * (1 - η) * (1 - η / 2) * LMax ^ 2)) * ‖xNext - xk‖ ^ 2 =
      (1 / (2 * γ) - L / 2) * ‖xNext - xk‖ ^ 2 -
        (2 * γ / η) * ((1 + 2 / η) * (1 - η) * (1 - η / 2) * LMax ^ 2) * ‖xNext - xk‖ ^ 2 := by
    ring
  have hlin_err :
      (γ / 2 + (2 * γ / η) * (1 - η / 2) ^ 2) * E_k =
      (γ / 2) * E_k + (2 * γ / η) * (1 - η / 2) ^ 2 * E_k := by ring
  linarith

/-- Inactive clipping invariance: if `‖∇ f_i(x_k) - v_{k-1}^i‖ ≤ τ` for all `i`, then
`‖∇ f_i(x_{k+1}) - v_k^i‖ ≤ τ` for all `i`. -/
theorem dpClip21_inactive_invariance {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax C fLow γ τ ν η : ℝ} (hL : 0 < L) (hLMax_nn : 0 ≤ LMax)
    (hC : 0 ≤ C) (hτ : 0 < τ) (hν_nn : 0 ≤ ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * C) + 2)))
    (hγ_pos : 0 < γ) (hγ_L : γ ≤ 1 / (2 * L)) (hLMax_γ : LMax * γ ≤ 1)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ x : E, fLow ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
    {x₀ : E} (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) (hη : 0 < η)
    (hsqrt_φ : 4 * LMax * Real.sqrt (γ * dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ 0) ≤ τ / 4)
    (hφ_k : dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ k ≤
      dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ 0 + C * ν ^ 2)
    (hinact : ∀ j : Fin n,
      ‖gradient (f j) (dpClip21Iter f γ τ ν x₀ vInit ζ k) -
        dpClip21PrevVel f γ τ ν x₀ vInit ζ k j‖ ≤ τ) :
    ∀ i : Fin n,
      ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ (k + 1)) -
        dpClip21Vel f γ τ ν x₀ vInit ζ k i‖ ≤ τ := by
  intro i
  set fAvg : E → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, f j x
  set xk := dpClip21Iter f γ τ ν x₀ vInit ζ k
  set φ₀ := dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ 0
  set φk := dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hclaim1 := dpClip21_norm_grad_sub_vel_le hγ_pos.le hτ.le hν_nn hf_i hLMax x₀ vInit ζ k i
  rw [max_eq_left (sub_nonpos.2 (hinact i)), zero_add] at hclaim1
  have hv_eq : dpClip21AvgVel f γ τ ν x₀ vInit ζ k =
      gradient fAvg xk + (n : ℝ)⁻¹ • ∑ j : Fin n, clip ν (ζ k j) := by
    rw [dpClip21AvgVel_def, gradient_avg_eq hf_i xk, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dpClip21Vel_eq_prevVel_add_clip, clip_of_norm_le (hinact j)]
    abel
  have hv_norm : ‖dpClip21AvgVel f γ τ ν x₀ vInit ζ k‖ ≤ ‖gradient fAvg xk‖ + ν := by
    rw [hv_eq]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hsum : ‖∑ j : Fin n, clip ν (ζ k j)‖ ≤ (n : ℝ) * ν := by
      calc ‖∑ j : Fin n, clip ν (ζ k j)‖
          ≤ ∑ j : Fin n, ‖clip ν (ζ k j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, ν := Finset.sum_le_sum fun _ _ ↦ norm_clip_le hν_nn _
        _ = (n : ℝ) * ν := by simp [nsmul_eq_mul]
    calc _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ν) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
      _ = ν := by field_simp [hn_pos.ne']
  have hφ₀_nn : 0 ≤ φ₀ := dpClip21Lyapunov_nonneg hlow hγ_pos.le hη x₀ vInit ζ 0
  have hg_le : ‖gradient fAvg xk‖ ≤
      Real.sqrt ((1 / γ) * φ₀) + Real.sqrt (2 * L * C) * ν := by
    have hsq := norm_grad_sq_le_two_mul_sub hf hlow xk
    have hsub_le_φk : fAvg xk - fLow ≤ φk := by
      dsimp only [φk]
      rw [dpClip21Lyapunov_def]
      have hnn : 0 ≤ (2 * γ / η) * ((n : ℝ)⁻¹ * ∑ j : Fin n,
          ‖gradient (f j) xk - dpClip21Vel f γ τ ν x₀ vInit ζ k j‖ ^ 2) :=
        mul_nonneg (by positivity)
          (mul_nonneg (inv_nonneg.2 hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      linarith
    have h2L_le : 2 * L ≤ 1 / γ := by
      rw [le_div_iff₀ hγ_pos]
      have := (le_div_iff₀ (mul_pos two_pos hL)).1 hγ_L
      linarith
    have hbound : ‖gradient fAvg xk‖ ^ 2 ≤ (1 / γ) * φ₀ + (2 * L * C) * (ν ^ 2) := by
      have h1 : 2 * L * (fAvg xk - fLow) ≤ 2 * L * φ₀ + (2 * L * C) * (ν ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left (hsub_le_φk.trans hφ_k) hL.le]
      have h2 : 2 * L * φ₀ ≤ (1 / γ) * φ₀ := mul_le_mul_of_nonneg_right h2L_le hφ₀_nn
      linarith
    calc ‖gradient fAvg xk‖
        = Real.sqrt (‖gradient fAvg xk‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((1 / γ) * φ₀ + (2 * L * C) * (ν ^ 2)) := Real.sqrt_le_sqrt hbound
      _ ≤ Real.sqrt ((1 / γ) * φ₀) + Real.sqrt ((2 * L * C) * (ν ^ 2)) :=
          sqrt_add_le_lyap _ _ (by positivity) (by positivity)
      _ = Real.sqrt ((1 / γ) * φ₀) + Real.sqrt (2 * L * C) * ν := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * L * C) (ν ^ 2), Real.sqrt_sq hν_nn]
  have hγ_sqrt_rel : γ * Real.sqrt ((1 / γ) * φ₀) = Real.sqrt (γ * φ₀) := by
    calc γ * Real.sqrt ((1 / γ) * φ₀)
        = Real.sqrt (γ ^ 2) * Real.sqrt ((1 / γ) * φ₀) := by rw [Real.sqrt_sq hγ_pos.le]
      _ = Real.sqrt (γ ^ 2 * ((1 / γ) * φ₀)) := (Real.sqrt_mul (sq_nonneg γ) _).symm
      _ = Real.sqrt (γ * φ₀) := by congr 1; field_simp [hγ_pos.ne']
  have hterm_φ : LMax * γ * Real.sqrt ((1 / γ) * φ₀) ≤ τ / 16 := by
    rw [mul_assoc, hγ_sqrt_rel]
    linarith
  have hterm_ν : (LMax * γ * Real.sqrt (2 * L * C) + LMax * γ + 1) * ν ≤ τ / 2 := by
    have hcoef_le : LMax * γ * Real.sqrt (2 * L * C) + LMax * γ + 1 ≤
        Real.sqrt (2 * L * C) + 2 := by
      have := mul_le_mul_of_nonneg_right hLMax_γ (Real.sqrt_nonneg (2 * L * C))
      linarith
    have hν_prod : (Real.sqrt (2 * L * C) + 2) * ν ≤ τ / 2 := by
      have hden_pos : 0 < 2 * (Real.sqrt (2 * L * C) + 2) := by positivity
      have hmul := (le_div_iff₀ hden_pos).1 hν_le
      linarith
    exact (mul_le_mul_of_nonneg_right hcoef_le hν_nn).trans hν_prod
  have hmul_v := mul_le_mul_of_nonneg_left (hv_norm.trans (add_le_add hg_le le_rfl))
    (mul_nonneg hLMax_nn hγ_pos.le)
  linarith

private def dpClip21PathwiseConclusion {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ)
    (μ fStar γ τ ν : ℝ) (x₀ : E) (ζ : ℕ → Fin n → E) : Prop :=
  let η := dpClip21Eta hn f τ x₀
  let B := dpClip21MaxGradNorm hn f x₀
  let C := dpClip21NoiseConst η μ
  ∀ k : ℕ,
    (0 ≤ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ∧
      dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ≤
        dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ 0 + C * ν ^ 2) ∧
    (∀ i : Fin n,
      ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
        dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ ≤ max B τ) ∧
    ((∀ i : Fin n,
        ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
          dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ ≤ τ) →
      ∀ i : Fin n,
        ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ (k + 1)) -
          dpClip21Vel f γ τ ν x₀ 0 ζ k i‖ ≤ τ) ∧
    (τ < B → ∀ i : Fin n,
      τ < ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
          dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ →
        ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ (k + 1)) -
          dpClip21Vel f γ τ ν x₀ 0 ζ k i‖ ≤
        ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
          dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ - τ / 4) ∧
    dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ (k + 1) ≤
      (1 - γ * μ) * dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k -
        (γ / 4) * ‖dpClip21AvgVel f γ τ ν x₀ 0 ζ k‖ ^ 2 +
        (2 * γ / η) * (1 + 2 / η) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖clip ν (ζ (k + 1) i)‖ ^ 2)

private lemma dpClip21_pathwise_core {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax μ fStar γ τ ν : ℝ} {x₀ : E} (hL : 0 < L)
    (hLMax_pos : 0 < LMax) (hτ : 0 < τ) (hν_nn : 0 ≤ ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L *
      dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (ζ : ℕ → Fin n → E)
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ))
    (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) / (L * (1 + Real.sqrt (1 +
      8 * ((1 + 2 / dpClip21Eta hn f τ x₀) * (1 - dpClip21Eta hn f τ x₀) *
        (1 - dpClip21Eta hn f τ x₀ / 2) / dpClip21Eta hn f τ x₀ * (LMax / L) ^ 2)))))
    (hsqrt_φ : 4 * LMax * Real.sqrt (γ * dpClip21Lyapunov f fStar γ τ ν
      (dpClip21Eta hn f τ x₀) x₀ 0 ζ 0) ≤ τ / 4)
    (hB_step : dpClip21MaxGradNorm hn f x₀ ≤ τ ∨
      2 * LMax * Real.sqrt (γ * dpClip21Lyapunov f fStar γ τ ν
        (dpClip21Eta hn f τ x₀) x₀ 0 ζ 0) +
        2 * LMax * γ * (dpClip21MaxGradNorm hn f x₀ - τ / 2) ≤ τ / 4) :
    dpClip21PathwiseConclusion hn f μ fStar γ τ ν x₀ ζ := by
  dsimp only [dpClip21PathwiseConclusion]
  set η := dpClip21Eta hn f τ x₀
  set B := dpClip21MaxGradNorm hn f x₀
  set C := dpClip21NoiseConst η μ
  set fAvg : E → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
  set φ₀ := dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hη_pos : 0 < η := dpClip21Eta_pos hn f hτ x₀
  have hη_le : η ≤ 1 := dpClip21Eta_le_one hn f hτ.le x₀
  have hμ_pos : 0 < μ := hPL.pos
  have hC_pos : 0 < C := dpClip21NoiseConst_pos hη_pos hμ_pos
  have hlow : ∀ x : E, fStar ≤ fAvg x := hPL.le_apply
  set β₁ := (1 + 2 / η) * (1 - η) * (1 - η / 2) / η * (LMax / L) ^ 2
  have hβ₁_nn : 0 ≤ β₁ :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (by linarith)) hη_pos.le) (sq_nonneg _)
  have hden_ge_two : 2 ≤ 1 + Real.sqrt (1 + 8 * β₁) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 8 * β₁) := Real.one_le_sqrt.2 (by linarith)
    linarith
  have hγ_le_rad : γ ≤ (1 - 1 / Real.sqrt 2) / L := by
    have hpos_num : 0 ≤ 1 - 1 / Real.sqrt 2 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
      exact sub_nonneg.2 ((div_le_one (Real.sqrt_pos.2 two_pos)).2 h1)
    refine hγ_quad.trans (div_le_div_of_nonneg_left hpos_num hL ?_)
    nlinarith
  have hγ_le_half_L : γ ≤ 1 / (2 * L) := by
    refine hγ_le_rad.trans ?_
    rw [div_le_div_iff₀ hL (mul_pos two_pos hL)]
    nlinarith [one_sub_div_sqrt_two_lt_half_lyap]
  have hγ_le_two_L : γ ≤ 2 / L :=
    hγ_le_half_L.trans (by rw [div_le_div_iff₀ (mul_pos two_pos hL) hL]; linarith)
  have hγ_quad_one : γ ≤ 1 / (L * (1 + Real.sqrt (1 + 8 * β₁))) := by
    refine hγ_quad.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith [div_nonneg zero_le_one (Real.sqrt_nonneg 2)]
  have hLMax_γ : LMax * γ ≤ 1 := by
    have hsq : (LMax * γ) ^ 2 ≤ 1 := by
      have h1 : γ ≤ 1 / (4 * μ) := hγ_mu.trans (div_le_div_of_nonneg_right hη_le (by positivity))
      have hprod : γ * γ ≤ (1 / (4 * μ)) * (2 * μ / LMax ^ 2) :=
        mul_le_mul h1 hγ_LMax hγ_pos.le (by positivity)
      have hrw : (1 / (4 * μ)) * (2 * μ / LMax ^ 2) = 1 / (2 * LMax ^ 2) := by
        field_simp [hμ_pos.ne', hLMax_pos.ne']
        ring
      rw [hrw, le_div_iff₀ (mul_pos two_pos (sq_pos_of_pos hLMax_pos))] at hprod
      nlinarith [sq_nonneg (LMax * γ)]
    nlinarith [sq_nonneg (LMax * γ - 1), mul_pos hLMax_pos hγ_pos]
  have hν_half : ν ≤ τ / 2 := by
    have hden : 2 ≤ 2 * (Real.sqrt (2 * L * C) + 2) := by
      linarith [Real.sqrt_nonneg (2 * L * C)]
    exact hν_le.trans (div_le_div_of_nonneg_left hτ.le two_pos hden)
  have hsqrt_scale : LMax * γ * Real.sqrt (4 / γ * φ₀) = 2 * LMax * Real.sqrt (γ * φ₀) := by
    have hrw : γ ^ 2 * (4 / γ * φ₀) = 4 * (γ * φ₀) := by field_simp [hγ_pos.ne']
    calc LMax * γ * Real.sqrt (4 / γ * φ₀)
        = LMax * (Real.sqrt (γ ^ 2) * Real.sqrt (4 / γ * φ₀)) := by
          rw [Real.sqrt_sq hγ_pos.le]; ring
      _ = LMax * Real.sqrt (γ ^ 2 * (4 / γ * φ₀)) := by
          rw [← Real.sqrt_mul (sq_nonneg γ)]
      _ = 2 * LMax * Real.sqrt (γ * φ₀) := by
          rw [hrw, Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
          ring
  have hind : ∀ k : ℕ,
      (0 ≤ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ∧
        dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ≤ φ₀ + C * ν ^ 2) ∧
      (∀ i : Fin n,
        ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
          dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ ≤ max B τ) ∧
      (τ < B → ‖dpClip21AvgVel f γ τ ν x₀ 0 ζ k‖ ≤
        Real.sqrt (4 / γ * φ₀) + 2 * (B - τ / 2)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨⟨dpClip21Lyapunov_nonneg hlow hγ_pos.le hη_pos x₀ 0 ζ 0,
            by linarith [mul_nonneg hC_pos.le (sq_nonneg ν)]⟩,
          fun i ↦ ?_, fun hB_gt ↦ ?_⟩
        · simp only [dpClip21Iter_zero, dpClip21PrevVel_zero, Pi.zero_apply, sub_zero]
          exact (norm_grad_le_dpClip21MaxGradNorm hn f x₀ i).trans (le_max_left B τ)
        · have hv0 := dpClip21_norm_avgVel_zero_le hn hL hγ_pos hγ_le_two_L hτ.le hν_nn
            hη_pos hf_i hf hlow hB_gt ζ
          linarith
    | succ k ih =>
        obtain ⟨⟨hφ_nn, hφ_ub⟩, hres_k, hv_k⟩ := ih
        have hres_succ : ∀ i : Fin n,
            ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ (k + 1)) -
              dpClip21Vel f γ τ ν x₀ 0 ζ k i‖ ≤ max B τ := by
          rcases le_or_gt B τ with hB_le | hB_gt
          · have hinact_k : ∀ j : Fin n,
                ‖gradient (f j) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
                  dpClip21PrevVel f γ τ ν x₀ 0 ζ k j‖ ≤ τ := by
              intro j
              simpa [max_eq_right hB_le] using hres_k j
            intro i
            rw [max_eq_right hB_le]
            exact dpClip21_inactive_invariance hn hL hLMax_pos.le hC_pos.le hτ hν_nn hν_le
              hγ_pos hγ_le_half_L hLMax_γ hf_i hLMax hf hlow 0 ζ k hη_pos hsqrt_φ hφ_ub
              hinact_k i
          · have hstep_bound : 2 * LMax * Real.sqrt (γ * φ₀) +
                2 * LMax * γ * (B - τ / 2) ≤ τ / 4 :=
              hB_step.resolve_left (not_le.2 hB_gt)
            have hv_bound := hv_k hB_gt
            have hLγv : LMax * γ * ‖dpClip21AvgVel f γ τ ν x₀ 0 ζ k‖ ≤ τ / 4 := by
              have hm := mul_le_mul_of_nonneg_left hv_bound
                (mul_nonneg hLMax_pos.le hγ_pos.le)
              linarith
            intro i
            rw [max_eq_left hB_gt.le]
            have hc1 := dpClip21_norm_grad_sub_vel_le hγ_pos.le hτ.le hν_nn hf_i hLMax x₀ 0 ζ k i
            have hri : ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
                dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ ≤ B := by
              simpa [max_eq_left hB_gt.le] using hres_k i
            rcases le_or_gt (‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
                dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖) τ with hle_τ | hgt_τ
            · rw [max_eq_left (sub_nonpos.2 hle_τ)] at hc1
              linarith
            · rw [max_eq_right (sub_nonneg.2 hgt_τ.le)] at hc1
              linarith
        have hcontr := dpClip21_step_contraction_of_residual_le hn hL hτ hγ_pos
          hf_i hLMax hf hPL 0 ζ k hγ_mu hγ_quad_one hres_succ
        dsimp only at hcontr
        have hφ_succ_ub : dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ (k + 1) ≤ φ₀ + C * ν ^ 2 := by
          have hnoise_ub : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖clip ν (ζ (k + 1) i)‖ ^ 2 ≤ ν ^ 2 := by
            have hsum : ∑ i : Fin n, ‖clip ν (ζ (k + 1) i)‖ ^ 2 ≤ (n : ℝ) * ν ^ 2 := by
              calc ∑ i : Fin n, ‖clip ν (ζ (k + 1) i)‖ ^ 2
                  ≤ ∑ _i : Fin n, ν ^ 2 := Finset.sum_le_sum fun _ _ ↦
                      pow_le_pow_left₀ (norm_nonneg _) (norm_clip_le hν_nn _) 2
                _ = (n : ℝ) * ν ^ 2 := by simp [nsmul_eq_mul]
            calc _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ν ^ 2) :=
                  mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
              _ = ν ^ 2 := by field_simp [hn_pos.ne']
          have hγμ_le_one : γ * μ ≤ 1 := by
            have := (le_div_iff₀ (mul_pos (by norm_num) hμ_pos)).1 hγ_mu
            linarith
          have hC_rel : (2 * γ / η) * (1 + 2 / η) * ν ^ 2 = (γ * μ) * (C * ν ^ 2) := by
            dsimp only [C]
            rw [dpClip21NoiseConst_def]
            field_simp [hη_pos.ne', hμ_pos.ne']
          have hm_noise := mul_le_mul_of_nonneg_left hnoise_ub
            (by positivity : 0 ≤ (2 * γ / η) * (1 + 2 / η))
          have hm_ub := mul_le_mul_of_nonneg_left hφ_ub (by linarith : 0 ≤ 1 - γ * μ)
          have hφ₀_nn : 0 ≤ φ₀ := dpClip21Lyapunov_nonneg hlow hγ_pos.le hη_pos x₀ 0 ζ 0
          have hm_φ₀ : (1 - γ * μ) * φ₀ ≤ φ₀ := by
            nlinarith [mul_pos hγ_pos hμ_pos]
          have hexp_ub : (1 - γ * μ) * (φ₀ + C * ν ^ 2) =
              (1 - γ * μ) * φ₀ + C * ν ^ 2 - (γ * μ) * (C * ν ^ 2) := by ring
          have hv_sq_nn : 0 ≤ (γ / 4) * ‖dpClip21AvgVel f γ τ ν x₀ 0 ζ k‖ ^ 2 := by positivity
          linarith
        refine ⟨⟨dpClip21Lyapunov_nonneg hlow hγ_pos.le hη_pos x₀ 0 ζ (k + 1), hφ_succ_ub⟩,
          hres_succ, fun hB_gt ↦ ?_⟩
        have hres_B : ∀ i : Fin n,
            ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ (k + 1)) -
              dpClip21PrevVel f γ τ ν x₀ 0 ζ (k + 1) i‖ ≤ B := by
          intro i
          simpa [dpClip21PrevVel_succ, max_eq_left hB_gt.le] using hres_succ i
        have hg_k : ‖gradient fAvg (dpClip21Iter f γ τ ν x₀ 0 ζ k)‖ ≤
            Real.sqrt (2 / γ * φ₀) + Real.sqrt (2 * L * C) * ν := by
          have hsq := norm_grad_sq_le_two_mul_sub hf hlow (dpClip21Iter f γ τ ν x₀ 0 ζ k)
          have hsub_le_φk : fAvg (dpClip21Iter f γ τ ν x₀ 0 ζ k) - fStar ≤
              dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k := by
            rw [dpClip21Lyapunov_def]
            have hnn : 0 ≤ (2 * γ / η) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
                  dpClip21Vel f γ τ ν x₀ 0 ζ k i‖ ^ 2) :=
              mul_nonneg (by positivity)
                (mul_nonneg (inv_nonneg.2 hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            linarith
          have h2L_le : 2 * L ≤ 2 / γ := by
            rw [le_div_iff₀ hγ_pos]
            have := (le_div_iff₀ (mul_pos two_pos hL)).1 hγ_le_half_L
            linarith
          have hφ₀_nn : 0 ≤ φ₀ := dpClip21Lyapunov_nonneg hlow hγ_pos.le hη_pos x₀ 0 ζ 0
          have hbound : ‖gradient fAvg (dpClip21Iter f γ τ ν x₀ 0 ζ k)‖ ^ 2 ≤
              (2 / γ) * φ₀ + (2 * L * C) * (ν ^ 2) := by
            have h1 : 2 * L * (fAvg (dpClip21Iter f γ τ ν x₀ 0 ζ k) - fStar) ≤
                2 * L * φ₀ + (2 * L * C) * (ν ^ 2) := by
              linarith [mul_le_mul_of_nonneg_left (hsub_le_φk.trans hφ_ub) hL.le]
            have h2 : 2 * L * φ₀ ≤ (2 / γ) * φ₀ := mul_le_mul_of_nonneg_right h2L_le hφ₀_nn
            linarith
          calc ‖gradient fAvg (dpClip21Iter f γ τ ν x₀ 0 ζ k)‖
              = Real.sqrt (‖gradient fAvg (dpClip21Iter f γ τ ν x₀ 0 ζ k)‖ ^ 2) :=
                (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt ((2 / γ) * φ₀ + (2 * L * C) * (ν ^ 2)) := Real.sqrt_le_sqrt hbound
            _ ≤ Real.sqrt ((2 / γ) * φ₀) + Real.sqrt ((2 * L * C) * (ν ^ 2)) :=
                sqrt_add_le_lyap _ _ (by positivity) (by positivity)
            _ = Real.sqrt (2 / γ * φ₀) + Real.sqrt (2 * L * C) * ν := by
                rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * L * C) (ν ^ 2), Real.sqrt_sq hν_nn]
        exact dpClip21_norm_avgVel_le_of_pos hn hL hγ_pos hγ_le_rad hτ hν_nn hν_le
          hf_i hf 0 ζ (Nat.succ_pos k) hB_gt hres_B (hv_k hB_gt) hg_k
  intro k
  obtain ⟨hφ_k, hres_k, hv_k⟩ := hind k
  obtain ⟨_, hres_succ, _⟩ := hind (k + 1)
  have hres_succ' : ∀ i : Fin n,
      ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ (k + 1)) -
        dpClip21Vel f γ τ ν x₀ 0 ζ k i‖ ≤ max B τ := by
    intro i
    simpa [dpClip21PrevVel_succ] using hres_succ i
  refine ⟨hφ_k, hres_k, fun hinact ↦ ?_, fun hB_gt i hact ↦ ?_,
    dpClip21_step_contraction_of_residual_le hn hL hτ hγ_pos hf_i hLMax hf hPL 0 ζ k
      hγ_mu hγ_quad_one hres_succ'⟩
  · exact dpClip21_inactive_invariance hn hL hLMax_pos.le hC_pos.le hτ hν_nn hν_le hγ_pos
      hγ_le_half_L hLMax_γ hf_i hLMax hf hlow 0 ζ k hη_pos hsqrt_φ hφ_k.2 hinact
  · have hstep_bound : 2 * LMax * Real.sqrt (γ * φ₀) + 2 * LMax * γ * (B - τ / 2) ≤ τ / 4 :=
      hB_step.resolve_left (not_le.2 hB_gt)
    have hv_bound := hv_k hB_gt
    have hLγv : LMax * γ * ‖dpClip21AvgVel f γ τ ν x₀ 0 ζ k‖ ≤ τ / 4 := by
      have hm := mul_le_mul_of_nonneg_left hv_bound (mul_nonneg hLMax_pos.le hγ_pos.le)
      linarith
    have hc1 := dpClip21_norm_grad_sub_vel_le hγ_pos.le hτ.le hν_nn hf_i hLMax x₀ 0 ζ k i
    rw [max_eq_right (sub_nonneg.2 hact.le)] at hc1
    linarith

/-- Pathwise Lyapunov boundedness, residual invariance/shrinkage, and one-step contraction for
`DP-Clip21-GD` under the deterministic guarded stepsize condition
`B ≤ τ ∨ γ * (B - τ / 2) ^ 2 ≤ F₀`. -/
theorem dpClip21_pathwise_descent {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax μ fStar γ τ ν : ℝ} {x₀ : E} (hL : 0 < L)
    (hLMax_pos : 0 < LMax) (hτ : 0 < τ) (hν_pos : 0 < ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L *
      dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (ζ : ℕ → Fin n → E)
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ))
    (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_B : dpClip21MaxGradNorm hn f x₀ ≤ τ ∨
      γ * (dpClip21MaxGradNorm hn f x₀ - τ / 2) ^ 2 ≤
        ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) / (L * (1 + Real.sqrt (1 +
      8 * ((1 + 2 / dpClip21Eta hn f τ x₀) * (1 - dpClip21Eta hn f τ x₀) *
        (1 - dpClip21Eta hn f τ x₀ / 2) / dpClip21Eta hn f τ x₀ * (LMax / L) ^ 2)))))
    (hγ_rad : γ ≤ τ ^ 2 / (64 * LMax ^ 2 *
      (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar) +
        Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar) +
          dpClip21ResidualBound f τ ν x₀ * τ /
            (2 * Real.sqrt (2 * dpClip21Eta hn f τ x₀) * LMax))) ^ 2)) :
    let η := dpClip21Eta hn f τ x₀
    let B := dpClip21MaxGradNorm hn f x₀
    let C := dpClip21NoiseConst η μ
    ∀ k : ℕ,
      (0 ≤ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ∧
        dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ≤
          dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ 0 + C * ν ^ 2) ∧
      (∀ i : Fin n,
        ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
          dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ ≤ max B τ) ∧
      ((∀ i : Fin n,
          ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
            dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ ≤ τ) →
        ∀ i : Fin n,
          ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ (k + 1)) -
            dpClip21Vel f γ τ ν x₀ 0 ζ k i‖ ≤ τ) ∧
      (τ < B → ∀ i : Fin n,
        τ < ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
            dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ →
          ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ (k + 1)) -
            dpClip21Vel f γ τ ν x₀ 0 ζ k i‖ ≤
          ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
            dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ - τ / 4) ∧
      dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ (k + 1) ≤
        (1 - γ * μ) * dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k -
          (γ / 4) * ‖dpClip21AvgVel f γ τ ν x₀ 0 ζ k‖ ^ 2 +
          (2 * γ / η) * (1 + 2 / η) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖clip ν (ζ (k + 1) i)‖ ^ 2) := by
  change dpClip21PathwiseConclusion hn f μ fStar γ τ ν x₀ ζ
  have hF₀_nn : 0 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar := hPL.sub_nonneg x₀
  have hsqrt_φ := dpClip21_four_mul_LMax_mul_sqrt_le_of_nu_pos hn hτ hν_pos hLMax_pos hγ_pos.le
    hF₀_nn hγ_rad ζ
  have hB_step : dpClip21MaxGradNorm hn f x₀ ≤ τ ∨
      2 * LMax * Real.sqrt (γ * dpClip21Lyapunov f fStar γ τ ν
        (dpClip21Eta hn f τ x₀) x₀ 0 ζ 0) +
        2 * LMax * γ * (dpClip21MaxGradNorm hn f x₀ - τ / 2) ≤ τ / 4 := by
    rcases hγ_B with hB_le | hγ_F₀
    · exact Or.inl hB_le
    · rcases le_or_gt (dpClip21MaxGradNorm hn f x₀) τ with hB_le | hB_gt
      · exact Or.inl hB_le
      · refine Or.inr ?_
        set η := dpClip21Eta hn f τ x₀
        set B := dpClip21MaxGradNorm hn f x₀
        set φ₀ := dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ 0
        have hη_pos : 0 < η := dpClip21Eta_pos hn f hτ x₀
        have hF₀_le_φ₀ : ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar ≤ φ₀ := by
          dsimp only [φ₀]
          rw [dpClip21Lyapunov_def, dpClip21Iter_zero]
          have hnn : 0 ≤ (2 * γ / η) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖gradient (f i) x₀ - dpClip21Vel f γ τ ν x₀ 0 ζ 0 i‖ ^ 2) :=
            mul_nonneg (by positivity)
              (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          linarith
        have hsq_le : (γ * (B - τ / 2)) ^ 2 ≤ γ * φ₀ := by
          calc (γ * (B - τ / 2)) ^ 2
              = γ * (γ * (B - τ / 2) ^ 2) := by ring
            _ ≤ γ * φ₀ := mul_le_mul_of_nonneg_left (hγ_F₀.trans hF₀_le_φ₀) hγ_pos.le
        have hγB_le : γ * (B - τ / 2) ≤ Real.sqrt (γ * φ₀) := by
          have hnn : 0 ≤ γ * (B - τ / 2) := mul_nonneg hγ_pos.le (by linarith)
          exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
        have hm := mul_le_mul_of_nonneg_left hγB_le (by positivity : 0 ≤ 2 * LMax)
        linarith
  exact dpClip21_pathwise_core hn hL hLMax_pos hτ hν_pos.le hν_le hγ_pos hf_i hLMax hf hPL ζ
    hγ_mu hγ_LMax hγ_quad hsqrt_φ hB_step

/-- Pathwise Lyapunov boundedness, residual invariance/shrinkage, and one-step contraction for
`DP-Clip21-GD` under the unconditionally feasible explicit stepsize condition
`2 * LMax * γ * max 0 (B - τ / 2) ≤ τ / 8`. -/
theorem dpClip21_pathwise_descent_explicit {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax μ fStar γ τ ν : ℝ} {x₀ : E} (hL : 0 < L)
    (hLMax_pos : 0 < LMax) (hτ : 0 < τ) (hν_pos : 0 < ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L *
      dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (ζ : ℕ → Fin n → E)
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ))
    (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_B : 2 * LMax * γ * max 0 (dpClip21MaxGradNorm hn f x₀ - τ / 2) ≤ τ / 8)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) / (L * (1 + Real.sqrt (1 +
      8 * ((1 + 2 / dpClip21Eta hn f τ x₀) * (1 - dpClip21Eta hn f τ x₀) *
        (1 - dpClip21Eta hn f τ x₀ / 2) / dpClip21Eta hn f τ x₀ * (LMax / L) ^ 2)))))
    (hγ_rad : γ ≤ τ ^ 2 / (64 * LMax ^ 2 *
      (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar) +
        Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar) +
          dpClip21ResidualBound f τ ν x₀ * τ /
            (2 * Real.sqrt (2 * dpClip21Eta hn f τ x₀) * LMax))) ^ 2)) :
    let η := dpClip21Eta hn f τ x₀
    let B := dpClip21MaxGradNorm hn f x₀
    let C := dpClip21NoiseConst η μ
    ∀ k : ℕ,
      (0 ≤ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ∧
        dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ≤
          dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ 0 + C * ν ^ 2) ∧
      (∀ i : Fin n,
        ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
          dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ ≤ max B τ) ∧
      ((∀ i : Fin n,
          ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
            dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ ≤ τ) →
        ∀ i : Fin n,
          ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ (k + 1)) -
            dpClip21Vel f γ τ ν x₀ 0 ζ k i‖ ≤ τ) ∧
      (τ < B → ∀ i : Fin n,
        τ < ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
            dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ →
          ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ (k + 1)) -
            dpClip21Vel f γ τ ν x₀ 0 ζ k i‖ ≤
          ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ 0 ζ k) -
            dpClip21PrevVel f γ τ ν x₀ 0 ζ k i‖ - τ / 4) ∧
      dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ (k + 1) ≤
        (1 - γ * μ) * dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k -
          (γ / 4) * ‖dpClip21AvgVel f γ τ ν x₀ 0 ζ k‖ ^ 2 +
          (2 * γ / η) * (1 + 2 / η) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖clip ν (ζ (k + 1) i)‖ ^ 2) := by
  change dpClip21PathwiseConclusion hn f μ fStar γ τ ν x₀ ζ
  have hF₀_nn : 0 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar := hPL.sub_nonneg x₀
  have hsqrt_φ := dpClip21_four_mul_LMax_mul_sqrt_le_of_nu_pos hn hτ hν_pos hLMax_pos hγ_pos.le
    hF₀_nn hγ_rad ζ
  have hB_step : dpClip21MaxGradNorm hn f x₀ ≤ τ ∨
      2 * LMax * Real.sqrt (γ * dpClip21Lyapunov f fStar γ τ ν
        (dpClip21Eta hn f τ x₀) x₀ 0 ζ 0) +
        2 * LMax * γ * (dpClip21MaxGradNorm hn f x₀ - τ / 2) ≤ τ / 4 := by
    rcases le_or_gt (dpClip21MaxGradNorm hn f x₀) τ with hB_le | hB_gt
    · exact Or.inl hB_le
    · refine Or.inr ?_
      rw [max_eq_right (by linarith : 0 ≤ dpClip21MaxGradNorm hn f x₀ - τ / 2)] at hγ_B
      linarith
  exact dpClip21_pathwise_core hn hL hLMax_pos hτ hν_pos.le hν_le hγ_pos hf_i hLMax hf hPL ζ
    hγ_mu hγ_LMax hγ_quad hsqrt_φ hB_step

end DPClipPathwiseContraction

/-! ### Counterexample to literal Case-2 inequality `\eqref{eq:DP_DescentIneq_DP_Off}` -/

section DPClipCase2Counterexample

/-- Counterexample to the literal Case-2 (`|I_k| = 0`) intermediate inequality
`\eqref{eq:DP_DescentIneq_DP_Off}` (`φ_{k+1} ≤ (1 - γ * μ) * φ_k + (γ / 2) * ν ^ 2`, lines
2135–2142 of `Clip21-neurIPS.tex`): on `ℝ` (`n = 1`) with `f_0(x) = ‖x‖ ^ 2 / 2`
(`L = LMax = μ = 1`, `f_⋆ = 0`), `x_0 = 0`, `v_{-1} = 0`, `τ = 10`, `ν = 1 / 100`, `γ = 1 / 1000`,
and noise `ζ 0 = 0`, `ζ 1 = ν`, clipping is inactive (`‖∇ f_0(x_0) - v_{-1}‖ = 0 ≤ τ`, `η = 1`) and
all stepsize and noise bounds of `thm:DP-clippedEF21` hold, yet `φ_0 = 0` and
`φ_1 = 2 * γ * ν ^ 2 > (1 - γ * 1) * φ_0 + (γ / 2) * ν ^ 2` because `φ_1` includes the shift-error
term `(2 * γ / η) * ‖∇ f_0(x_1) - v_1‖ ^ 2 = 2 * γ * ν ^ 2`. -/
theorem dpClip21_case2_off_counterexample :
    let f : Fin 1 → ℝ → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
    let hn : 0 < 1 := Nat.zero_lt_one
    let τ : ℝ := 10; let ν : ℝ := 1 / 100; let γ : ℝ := 1 / 1000
    let ζ : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 0 else ν
    let η : ℝ := dpClip21Eta hn f τ 0
    let φ₀ : ℝ := dpClip21Lyapunov f 0 γ τ ν η 0 0 ζ 0
    let φ₁ : ℝ := dpClip21Lyapunov f 0 γ τ ν η 0 0 ζ 1
    (∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (f i) (gradient (f i))) ∧
      TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, f i x)
        (gradient (fun x : ℝ ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, f i x)) ∧
      TauCeti.IsPolyakLojasiewicz 1 0 (fun x : ℝ ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, f i x)
        (gradient (fun x : ℝ ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, f i x)) ∧
      dpClip21MaxGradNorm hn f 0 ≤ τ ∧ η = 1 ∧
      ν ≤ τ / (2 * (Real.sqrt (2 * 1 * dpClip21NoiseConst η 1) + 2)) ∧
      γ ≤ η / (4 * 1) ∧ γ ≤ 2 * 1 / 1 ^ 2 ∧
      γ ≤ (1 - 1 / Real.sqrt 2) / (1 * (1 + Real.sqrt (1 +
        8 * ((1 + 2 / η) * (1 - η) * (1 - η / 2) / η * (1 / 1) ^ 2)))) ∧
      γ ≤ τ ^ 2 / (64 * 1 ^ 2 * (Real.sqrt (((1 : ℝ)⁻¹ * ∑ i : Fin 1, f i 0) - 0) +
        Real.sqrt ((((1 : ℝ)⁻¹ * ∑ i : Fin 1, f i 0) - 0) +
          dpClip21ResidualBound f τ ν 0 * τ / (2 * Real.sqrt (2 * η) * 1))) ^ 2) ∧
      (∀ i : Fin 1,
        ‖gradient (f i) (dpClip21Iter f γ τ ν 0 0 ζ 0) - dpClip21PrevVel f γ τ ν 0 0 ζ 0 i‖ ≤ τ) ∧
      φ₀ = 0 ∧ φ₁ = 2 * γ * ν ^ 2 ∧
      ¬ (φ₁ ≤ (1 - γ * 1) * φ₀ + (γ / 2) * ν ^ 2) := by
  intro f hn τ ν γ ζ η φ₀ φ₁
  have hraw := TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
  have hgrad : gradient (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) = id :=
    funext (PaperLib.Optimization.HasLipschitzGrad.gradient_eq hraw)
  have hf_eq : (fun x : ℝ ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, f i x) = fun x : ℝ ↦ ‖x‖ ^ 2 / 2 := by
    ext x; simp [f]
  have hf_lip : TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ ‖x‖ ^ 2 / 2)
      (gradient (fun x : ℝ ↦ ‖x‖ ^ 2 / 2)) := by rwa [hgrad]
  have hPL₀ : TauCeti.IsPolyakLojasiewicz 1 0 (fun x : ℝ ↦ ‖x‖ ^ 2 / 2)
      (gradient (fun x : ℝ ↦ ‖x‖ ^ 2 / 2)) := by
    rw [hgrad, TauCeti.isPolyakLojasiewicz_iff]
    exact ⟨zero_lt_one, fun x ↦ ⟨by positivity, by dsimp only [id]; linarith⟩⟩
  have hg0 : gradient (f 0) 0 = 0 := PaperLib.Optimization.HasLipschitzGrad.gradient_eq hraw 0
  have hB0 : dpClip21MaxGradNorm hn f 0 = 0 := by
    rw [dpClip21MaxGradNorm_def]
    simp [Finset.univ_unique, hg0]
  have hη1 : η = 1 := dpClip21Eta_of_le hn (by rw [hB0]; norm_num [τ])
  have hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * 1 * dpClip21NoiseConst η 1) + 2)) := by
    rw [hη1, dpClip21NoiseConst_def]
    have hsq : Real.sqrt (2 * 1 * (2 * (1 + 2 / (1 : ℝ)) / (1 * 1))) < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact (by norm_num [ν, τ] : ν ≤ τ / 12).trans
      (div_le_div_of_nonneg_left (by norm_num [τ]) (by positivity) (by linarith))
  have hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) / (1 * (1 + Real.sqrt (1 +
      8 * ((1 + 2 / η) * (1 - η) * (1 - η / 2) / η * (1 / 1) ^ 2)))) := by
    rw [hη1]; simp only [sub_self, zero_mul, mul_zero, zero_div, add_zero, Real.sqrt_one, one_mul]
    have hinv : 1 / Real.sqrt 2 < 3 / 4 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [Real.lt_sqrt_of_sq_lt (by norm_num : ((4 / 3 : ℝ) ^ 2) < 2)]
    dsimp only [γ]; linarith
  have hγ_rad : γ ≤ τ ^ 2 / (64 * 1 ^ 2 * (Real.sqrt (((1 : ℝ)⁻¹ * ∑ i : Fin 1, f i 0) - 0) +
      Real.sqrt ((((1 : ℝ)⁻¹ * ∑ i : Fin 1, f i 0) - 0) +
        dpClip21ResidualBound f τ ν 0 * τ / (2 * Real.sqrt (2 * η) * 1))) ^ 2) := by
    have hf00 : ((1 : ℝ)⁻¹ * ∑ i : Fin 1, f i 0) - 0 = 0 := by simp [f]
    have hG0 : dpClip21ResidualBound f τ ν 0 = 1001 / 100 := by
      rw [dpClip21ResidualBound_def, Fin.sum_univ_one, hg0, norm_zero, zero_sub, abs_neg,
        abs_of_pos (by norm_num [τ]), Nat.cast_one, inv_one, one_mul,
        Real.sqrt_sq (by norm_num [τ, ν])]
      norm_num [τ, ν]
    rw [hf00, hG0, hη1, Real.sqrt_zero, zero_add, zero_add, Real.sq_sqrt (by positivity)]
    have hden : 64 * (1 : ℝ) ^ 2 * ((1001 / 100 : ℝ) * τ / (2 * Real.sqrt (2 * 1) * 1)) ≤ 4000 := by
      have hs2 : (1 : ℝ) ≤ Real.sqrt (2 * 1) := (Real.le_sqrt' zero_lt_one).2 (by norm_num)
      have hdiv : (1001 / 100 : ℝ) * τ / (2 * Real.sqrt (2 * 1) * 1) ≤ (1001 / 100) * τ / 2 :=
        div_le_div_of_nonneg_left (by norm_num [τ]) zero_lt_two (by linarith)
      dsimp only [τ] at hdiv ⊢; linarith
    exact (by norm_num [γ, τ] : γ ≤ τ ^ 2 / 4000).trans
      (div_le_div_of_nonneg_left (by norm_num [τ]) (by positivity) hden)
  have hv0 : dpClip21Vel f γ τ ν 0 0 ζ 0 0 = 0 := by
    rw [dpClip21Vel_zero]; simp [hg0, ζ]
  have hx1 : dpClip21Iter f γ τ ν 0 0 ζ 1 = 0 := by
    rw [dpClip21Iter_succ, dpClip21Iter_zero, dpClip21AvgVel_def, Fin.sum_univ_one, hv0]
    simp
  have hv1 : dpClip21Vel f γ τ ν 0 0 ζ 1 0 = ν := by
    rw [dpClip21Vel_succ_apply, hx1, hv0, hg0]
    simp only [sub_zero, clip_zero, zero_add, ζ, one_ne_zero, ↓reduceIte]
    exact clip_of_norm_le (by norm_num [ν])
  have hφ₀ : φ₀ = 0 := by
    dsimp only [φ₀]
    rw [dpClip21Lyapunov_def]; dsimp only
    rw [dpClip21Iter_zero, Fin.sum_univ_one, Fin.sum_univ_one, hv0, hg0]
    simp [f]
  have hφ₁ : φ₁ = 2 * γ * ν ^ 2 := by
    dsimp only [φ₁]
    rw [dpClip21Lyapunov_def]; dsimp only
    rw [hx1, hη1, Fin.sum_univ_one, Fin.sum_univ_one, hv1, hg0]
    simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      mul_zero, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨fun _ ↦ hf_lip, by rwa [hf_eq], by rwa [hf_eq], by rw [hB0]; norm_num [τ], hη1, hν_le,
    by rw [hη1]; norm_num [γ], by norm_num [γ], hγ_quad, hγ_rad, fun i ↦ ?_, hφ₀, hφ₁, ?_⟩
  · rw [Subsingleton.elim i 0, dpClip21Iter_zero, dpClip21PrevVel_zero, hg0]
    norm_num [τ]
  · rw [hφ₀, hφ₁]; norm_num [γ, ν]

end DPClipCase2Counterexample

end Papers.arxiv_2305_18929

end
