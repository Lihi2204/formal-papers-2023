/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valdines Leite de Sousa Junior, Lucas Vidal
   de Meireles, Samara Costa Lima, Gilson do Nascimento Silva, "Local convergence of an inexact
   proximal algorithm for weakly convex functions", arXiv:2308.02014,
   https://arxiv.org/abs/2308.02014v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2308_02014.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Existence of Iterates via Banach Fixed-Point Contraction

Formalizes the Banach fixed-point theorem and the local Yosida fixed-point existence, uniqueness,
and closed-ball invariance lemma for the inexact proximal algorithm on weakly convex functions.

## Main declarations

- `Papers.arxiv_2308_02014.banach_fixed_point`,
  `Papers.arxiv_2308_02014.banach_fixed_point_lt`.
- `Papers.arxiv_2308_02014.lemma31L`, `Papers.arxiv_2308_02014.lemma31Kappa`,
  `Papers.arxiv_2308_02014.lemma_3_1_params`.
- `Papers.arxiv_2308_02014.lemma_3_1`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2308.02014v1`):
- Banach fixed-point theorem: `banach_fixed_point` (repaired
  non-strict contraction form) and `banach_fixed_point_lt` (distinct-point strict contraction
  form; see `README.md#formalization-notes` for the diagonal `x = y` vacuity in the source wording).
- Existence and closed-ball invariance of the intermediate Yosida point and proximal iterate:
  `lemma31L`, `lemma31Kappa`, `lemma_3_1_params`, `lemma_3_1` (using global weak convexity on
  `ℝ^n` consistent with Proposition `\label{Mainprop}`; see `README.md#formalization-notes` for
  local `U`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2308_02014

/-! ### Banach Fixed-Point Theorem -/

section FixedPoint

/-- Banach fixed-point theorem on a nonempty complete metric space for a contraction mapping
with constant `0 ≤ θ < 1`. -/
theorem banach_fixed_point {X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X]
    {Φ : X → X} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hcontr : ∀ x y : X, dist (Φ x) (Φ y) ≤ θ * dist x y) :
    ∃! z : X, Φ z = z := by
  have hK : ContractingWith ⟨θ, hθ0⟩ Φ :=
    ⟨NNReal.coe_lt_one.1 hθ1, LipschitzWith.of_dist_le_mul hcontr⟩
  exact ⟨hK.fixedPoint Φ, hK.fixedPoint_isFixedPt, fun y hy ↦ hK.fixedPoint_unique hy⟩

/-- Strict-contraction variant of the Banach fixed-point theorem assuming strict contraction on
distinct points `x ≠ y` with `0 < θ < 1`. -/
theorem banach_fixed_point_lt {X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X]
    {Φ : X → X} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcontr : ∀ x y : X, x ≠ y → dist (Φ x) (Φ y) < θ * dist x y) :
    ∃! z : X, Φ z = z := by
  refine banach_fixed_point hθ0.le hθ1 fun x y ↦ ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact (hcontr x y hxy).le

end FixedPoint

/-! ### Step-Size Contraction Parameters and Local Existence Lemma -/

section ExistenceLemma

/-- Lipschitz constant `L = 1 + ((λ - γ) / γ) * (1 + 1 / (1 - γ * ρ))` for the Yosida step
operator `S(z) = z + (λ - γ) ∇ e_γ f(z)`. -/
noncomputable def lemma31L (ρ γ lam : ℝ) : ℝ :=
  1 + ((lam - γ) / γ) * (1 + 1 / (1 - γ * ρ))

/-- Definitional unfolding of `lemma31L`. -/
theorem lemma31L_def (ρ γ lam : ℝ) :
    lemma31L ρ γ lam = 1 + ((lam - γ) / γ) * (1 + 1 / (1 - γ * ρ)) := rfl

/-- Evaluation rule for `lemma31L`. -/
@[simp, grind =]
theorem lemma31L_apply (ρ γ lam : ℝ) :
    lemma31L ρ γ lam = 1 + ((lam - γ) / γ) * (1 + 1 / (1 - γ * ρ)) := rfl

/-- Contraction modulus squared `κ = 1 - 2 * σ + σ ^ 2 * L ^ 2`. -/
noncomputable def lemma31Kappa (ρ γ lam σ : ℝ) : ℝ :=
  1 - 2 * σ + σ ^ 2 * lemma31L ρ γ lam ^ 2

/-- Definitional unfolding of `lemma31Kappa`. -/
theorem lemma31Kappa_def (ρ γ lam σ : ℝ) :
    lemma31Kappa ρ γ lam σ = 1 - 2 * σ + σ ^ 2 * lemma31L ρ γ lam ^ 2 := rfl

/-- Evaluation rule for `lemma31Kappa`. -/
@[simp, grind =]
theorem lemma31Kappa_apply (ρ γ lam σ : ℝ) :
    lemma31Kappa ρ γ lam σ = 1 - 2 * σ + σ ^ 2 * lemma31L ρ γ lam ^ 2 := rfl

/-- Positivity and strict unit upper bound `1 < L` and `0 < κ < 1` for the contraction parameters
when `0 < 2 * γ < λ < 1 / ρ` and `0 < σ < 2 / L ^ 2`. -/
theorem lemma_3_1_params {ρ γ lam σ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (h2γ : 2 * γ < lam) (hlam : lam < 1 / ρ)
    (hσ_pos : 0 < σ) (hσ_lt : σ < 2 / lemma31L ρ γ lam ^ 2) :
    1 < lemma31L ρ γ lam ∧ 0 < lemma31Kappa ρ γ lam σ ∧ lemma31Kappa ρ γ lam σ < 1 := by
  set L : ℝ := lemma31L ρ γ lam
  have hγρ : 0 < 1 - γ * ρ := by
    have h1 : lam * ρ < 1 := (lt_div_iff₀ hρ).1 hlam
    nlinarith
  have hlg : 0 < (lam - γ) / γ := div_pos (by linarith) hγ
  have hinv : 1 < 1 + 1 / (1 - γ * ρ) := by
    linarith [one_div_pos.2 hγρ]
  have hL : 1 < L := by
    change 1 < 1 + ((lam - γ) / γ) * (1 + 1 / (1 - γ * ρ))
    nlinarith
  have hL2 : 1 < L ^ 2 := by nlinarith
  have hκ_pos : 0 < lemma31Kappa ρ γ lam σ := by
    change 0 < 1 - 2 * σ + σ ^ 2 * L ^ 2
    nlinarith [sq_nonneg (σ - 1), sq_pos_of_pos hσ_pos]
  have hκ_lt : lemma31Kappa ρ γ lam σ < 1 := by
    change 1 - 2 * σ + σ ^ 2 * L ^ 2 < 1
    have hL2_pos : 0 < L ^ 2 := by linarith
    have hσL2 : σ * L ^ 2 < 2 := (lt_div_iff₀ hL2_pos).1 hσ_lt
    have hσ2L2 : σ ^ 2 * L ^ 2 < 2 * σ := by
      calc σ ^ 2 * L ^ 2 = σ * (σ * L ^ 2) := by ring
        _ < σ * 2 := mul_lt_mul_of_pos_left hσL2 hσ_pos
        _ = 2 * σ := by ring
    linarith
  exact ⟨hL, hκ_pos, hκ_lt⟩

/-- **Existence and closed-ball invariance of the proximal step**: for proper lower semicontinuous
`ρ`-weakly convex `f : ℝ^n → EReal` (`ρ > 0`) with stationary point `x̄ ∈ dom f`, if `e_γ f` is
convex on `B[x̄, δ]`, `0 < 2 * γ < λ < 1 / ρ`, `0 < σ < 2 / L^2`, and
`0 < β < min δ ((δ / σ) * (1 - √κ))`, then for every `x ∈ B[x̄, β]`:
(i) there exists a unique `z ∈ B[x̄, δ]` (moreover `z ∈ B(x̄, δ)`) solving
`z = x - (λ - γ) • ∇ e_γ f(z)`, and
(ii) `y := z - (γ / (λ - γ)) • (x - z)` satisfies `y ∈ B[x̄, β]` and `y = P_λ f(x)`. -/
theorem lemma_3_1 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hlsc : LowerSemicontinuous f)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar_dom : xbar ∈ effectiveDomain f)
    (hxbar_stat : IsStationary f xbar)
    {ρ : ℝ} (hwc : NonsmoothOptimization.IsErealWeaklyConvex ρ f) (hρ : 0 < ρ)
    {δ : ℝ} (hδ : 0 < δ)
    {γ lam : ℝ≥0} (hγ : 0 < γ) (h2γ : 2 * (γ : ℝ) < (lam : ℝ)) (hlam : (lam : ℝ) < 1 / ρ)
    (hconv_eg : ConvexOn ℝ (Metric.closedBall xbar δ) (TauCeti.moreauEnvelope f γ))
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_lt : σ < 2 / lemma31L ρ γ lam ^ 2)
    {β : ℝ} (hβ_lt : β < min δ ((δ / σ) * (1 - Real.sqrt (lemma31Kappa ρ γ lam σ))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall xbar β) :
    (∃ z ∈ Metric.ball xbar δ,
      (z = x - ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) z) ∧
      (∀ w ∈ Metric.closedBall xbar δ,
        w = x - ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) w → w = z) ∧
      let y : EuclideanSpace ℝ (Fin n) :=
        z - ((γ : ℝ) / ((lam : ℝ) - (γ : ℝ))) • (x - z)
      y ∈ Metric.closedBall xbar β ∧ y = TauCeti.proximalMap f lam x) := by
  have hprop : TauCeti.IsProper f :=
    TauCeti.isProper_iff.2 ⟨hbot, ⟨xbar, mem_effectiveDomain_iff_ne_top.1 hxbar_dom⟩⟩
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.2 hγ
  have hlam_pos_nn : 0 < lam := by
    rw [← NNReal.coe_pos]
    linarith
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := NNReal.coe_pos.2 hlam_pos_nn
  have hρl : 0 < 1 - ρ * (lam : ℝ) := by
    have hmul : (lam : ℝ) * ρ < 1 := (lt_div_iff₀ hρ).1 hlam
    linarith
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by nlinarith
  have hγ_lt_1ρ : (γ : ℝ) < 1 / ρ := lt_trans (by linarith) hlam
  obtain ⟨_, _, _, _, _, _, _, _, hgrad_xbar⟩ :=
    proposition_2_1 hbot hlsc hxbar_dom hxbar_stat hwc hρ hγ hγ_lt_1ρ
  obtain ⟨hL_gt, hκ_pos, hκ_lt⟩ :=
    lemma_3_1_params hρ hγ_pos h2γ hlam hσ_pos hσ_lt
  set L : ℝ := lemma31L ρ γ lam
  set κ : ℝ := lemma31Kappa ρ γ lam σ
  set θ : ℝ := Real.sqrt κ
  have hθ_nn : 0 ≤ θ := Real.sqrt_nonneg κ
  have hθ_lt : θ < 1 := (Real.sqrt_lt' (by norm_num)).2 (by simpa using hκ_lt)
  have hθ_sq : θ ^ 2 = κ := Real.sq_sqrt hκ_pos.le
  let S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ z + ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) z
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ σ • x - σ • S z + z
  have hS_xbar : S xbar = xbar := by
    simp only [S, hgrad_xbar, smul_zero, add_zero]
  have hS_mono : ∀ z ∈ Metric.closedBall xbar δ, ∀ w ∈ Metric.closedBall xbar δ,
      ‖z - w‖ ^ 2 ≤ ⟪S z - S w, z - w⟫ := by
    intro z hz w hw
    have hgrad_z : HasGradientAt (TauCeti.moreauEnvelope f γ)
        (∇ (TauCeti.moreauEnvelope f γ) z) z :=
      (NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex
        hprop hlsc hwc hγ hργ z).differentiableAt.hasGradientAt
    have hgrad_w : HasGradientAt (TauCeti.moreauEnvelope f γ)
        (∇ (TauCeti.moreauEnvelope f γ) w) w :=
      (NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex
        hprop hlsc hwc hγ hργ w).differentiableAt.hasGradientAt
    have hm := NonsmoothOptimization.ConvexOn.inner_gradient_sub_gradient_nonneg
      hconv_eg hz hw hgrad_z hgrad_w
    have hsub_eq : S z - S w = (z - w) +
        ((lam : ℝ) - (γ : ℝ)) •
          (∇ (TauCeti.moreauEnvelope f γ) z - ∇ (TauCeti.moreauEnvelope f γ) w) := by
      simp only [S]
      module
    rw [hsub_eq, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    nlinarith [show (0 : ℝ) < (lam : ℝ) - (γ : ℝ) by linarith]
  have hS_lip : ∀ z w : EuclideanSpace ℝ (Fin n), ‖S z - S w‖ ≤ L * ‖z - w‖ := by
    intro z w
    have hsub_eq : S z - S w = (z - w) +
        ((lam : ℝ) - (γ : ℝ)) •
          (∇ (TauCeti.moreauEnvelope f γ) z - ∇ (TauCeti.moreauEnvelope f γ) w) := by
      simp only [S]
      module
    have hgrad_diff : ‖∇ (TauCeti.moreauEnvelope f γ) z - ∇ (TauCeti.moreauEnvelope f γ) w‖ ≤
        (1 / (γ : ℝ)) * (1 + 1 / (1 - (γ : ℝ) * ρ)) * ‖z - w‖ := by
      have hgz := NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
        hprop hlsc hwc hγ hργ z
      have hgw := NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
        hprop hlsc hwc hγ hργ w
      rw [hgz, hgw,
        show (γ : ℝ)⁻¹ • (z - TauCeti.proximalMap f γ z) -
            (γ : ℝ)⁻¹ • (w - TauCeti.proximalMap f γ w) =
          (γ : ℝ)⁻¹ • ((z - w) -
            (TauCeti.proximalMap f γ z - TauCeti.proximalMap f γ w)) by module,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ_pos.le)]
      have hp_lip :=
        NonsmoothOptimization.lipschitzWith_proximalMap_of_isErealWeaklyConvex
          hprop hlsc hwc hγ hργ
      have hpw := hp_lip.dist_le_mul z w
      have h1γρ_nn : 0 ≤ 1 - ρ * (γ : ℝ) := hργ.le
      rw [dist_eq_norm, dist_eq_norm,
        Real.coe_toNNReal _ (inv_nonneg.2 h1γρ_nn),
        show (1 - ρ * (γ : ℝ))⁻¹ = 1 / (1 - (γ : ℝ) * ρ) by ring] at hpw
      have htri : ‖(z - w) - (TauCeti.proximalMap f γ z - TauCeti.proximalMap f γ w)‖ ≤
          ‖z - w‖ + ‖TauCeti.proximalMap f γ z - TauCeti.proximalMap f γ w‖ :=
        norm_sub_le _ _
      calc (γ : ℝ)⁻¹ * ‖(z - w) - (TauCeti.proximalMap f γ z - TauCeti.proximalMap f γ w)‖
          ≤ (γ : ℝ)⁻¹ * (‖z - w‖ + (1 / (1 - (γ : ℝ) * ρ)) * ‖z - w‖) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hγ_pos.le)
        _ = (1 / (γ : ℝ)) * (1 + 1 / (1 - (γ : ℝ) * ρ)) * ‖z - w‖ := by ring
    have hlg_nn : 0 ≤ (lam : ℝ) - (γ : ℝ) := by linarith
    calc ‖S z - S w‖
        = ‖(z - w) + ((lam : ℝ) - (γ : ℝ)) •
            (∇ (TauCeti.moreauEnvelope f γ) z - ∇ (TauCeti.moreauEnvelope f γ) w)‖ := by
          rw [hsub_eq]
      _ ≤ ‖z - w‖ + ‖((lam : ℝ) - (γ : ℝ)) •
            (∇ (TauCeti.moreauEnvelope f γ) z - ∇ (TauCeti.moreauEnvelope f γ) w)‖ :=
          norm_add_le _ _
      _ = ‖z - w‖ + ((lam : ℝ) - (γ : ℝ)) *
            ‖∇ (TauCeti.moreauEnvelope f γ) z - ∇ (TauCeti.moreauEnvelope f γ) w‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlg_nn]
      _ ≤ ‖z - w‖ + ((lam : ℝ) - (γ : ℝ)) *
            ((1 / (γ : ℝ)) * (1 + 1 / (1 - (γ : ℝ) * ρ)) * ‖z - w‖) := by
          gcongr
      _ = L * ‖z - w‖ := by
          simp only [L, lemma31L_apply]
          ring
  have hΦ_contr : ∀ z ∈ Metric.closedBall xbar δ, ∀ w ∈ Metric.closedBall xbar δ,
      ‖Φ z - Φ w‖ ≤ θ * ‖z - w‖ := by
    intro z hz w hw
    have hdiff : Φ z - Φ w = (z - w) - σ • (S z - S w) := by
      simp only [Φ]
      module
    have hsq : ‖Φ z - Φ w‖ ^ 2 ≤ (θ * ‖z - w‖) ^ 2 := by
      rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hσ_pos.le, mul_pow,
        real_inner_smul_right, mul_pow, hθ_sq]
      have hm : ‖z - w‖ ^ 2 ≤ ⟪z - w, S z - S w⟫ := by
        rw [real_inner_comm]
        exact hS_mono z hz w hw
      have hl := hS_lip z w
      have hl_sq : ‖S z - S w‖ ^ 2 ≤ L ^ 2 * ‖z - w‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hl 2
      have h1 : -2 * (σ * ⟪z - w, S z - S w⟫) ≤ -2 * σ * ‖z - w‖ ^ 2 := by nlinarith
      have h2 : σ ^ 2 * ‖S z - S w‖ ^ 2 ≤ σ ^ 2 * L ^ 2 * ‖z - w‖ ^ 2 := by
        nlinarith [sq_nonneg σ]
      calc ‖z - w‖ ^ 2 - 2 * (σ * ⟪z - w, S z - S w⟫) + σ ^ 2 * ‖S z - S w‖ ^ 2
          ≤ ‖z - w‖ ^ 2 - 2 * σ * ‖z - w‖ ^ 2 + σ ^ 2 * L ^ 2 * ‖z - w‖ ^ 2 := by linarith
        _ = (1 - 2 * σ + σ ^ 2 * L ^ 2) * ‖z - w‖ ^ 2 := by ring
        _ = κ * ‖z - w‖ ^ 2 := rfl
    exact (abs_le_of_sq_le_sq' (by linarith) (mul_nonneg hθ_nn (norm_nonneg _))).2
  have hΦ_xbar : ‖Φ xbar - xbar‖ < δ * (1 - θ) := by
    have hdiff : Φ xbar - xbar = σ • (x - xbar) := by
      simp only [Φ, hS_xbar]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg hσ_pos.le]
    have hx_norm : ‖x - xbar‖ ≤ β := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hβ_right : β < (δ / σ) * (1 - θ) := lt_of_lt_of_le hβ_lt (min_le_right _ _)
    calc σ * ‖x - xbar‖ ≤ σ * β := mul_le_mul_of_nonneg_left hx_norm hσ_pos.le
      _ < σ * ((δ / σ) * (1 - θ)) := mul_lt_mul_of_pos_left hβ_right hσ_pos
      _ = δ * (1 - θ) := by field_simp
  have hΦ_maps : ∀ w ∈ Metric.closedBall xbar δ, Φ w ∈ Metric.ball xbar δ := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm]
    have hw_norm : ‖w - xbar‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    calc ‖Φ w - xbar‖
        = ‖(Φ w - Φ xbar) + (Φ xbar - xbar)‖ := by abel_nf
      _ ≤ ‖Φ w - Φ xbar‖ + ‖Φ xbar - xbar‖ := norm_add_le _ _
      _ ≤ θ * ‖w - xbar‖ + ‖Φ xbar - xbar‖ :=
          add_le_add (hΦ_contr w hw xbar (Metric.mem_closedBall_self hδ.le)) le_rfl
      _ < θ * δ + δ * (1 - θ) :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hw_norm hθ_nn) hΦ_xbar
      _ = δ := by ring
  have hmaps : MapsTo Φ (Metric.closedBall xbar δ) (Metric.closedBall xbar δ) :=
    fun w hw ↦ Metric.ball_subset_closedBall (hΦ_maps w hw)
  have hK : ContractingWith ⟨θ, hθ_nn⟩ (hmaps.restrict Φ _ _) :=
    ⟨NNReal.coe_lt_one.1 hθ_lt, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦
      hΦ_contr w₁.1 w₁.2 w₂.1 w₂.2⟩
  obtain ⟨z, hz_closed, hz_fix, _, _⟩ := hK.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps (Metric.mem_closedBall_self hδ.le)
    (edist_ne_top _ _)
  have hz_eq_Φ : Φ z = z := hz_fix
  have hz_ball : z ∈ Metric.ball xbar δ := by
    rw [← hz_eq_Φ]
    exact hΦ_maps z hz_closed
  have hz_yosida : z = x - ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) z := by
    have hσ_diff : σ • (x - S z) = 0 := by
      have : σ • x - σ • S z + z = z := hz_eq_Φ
      calc σ • (x - S z) = (σ • x - σ • S z + z) - z := by module
        _ = z - z := by rw [this]
        _ = 0 := sub_self z
    have hxS : x - S z = 0 := (smul_eq_zero.1 hσ_diff).resolve_left hσ_pos.ne'
    change x - (z + ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) z) = 0 at hxS
    rw [sub_eq_zero] at hxS
    rw [hxS, add_sub_cancel_right]
  refine ⟨z, hz_ball, hz_yosida, fun w hw_closed hw_yosida ↦ ?_, ?_⟩
  · have hw_fix : Φ w = w := by
      simp only [Φ, S]
      have hwx : x - (w + ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) w) = 0 := by
        calc x - (w + ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) w)
            = (x - ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) w) - w := by abel
          _ = w - w := by rw [← hw_yosida]
          _ = 0 := sub_self w
      calc σ • x - σ • (w + ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) w) + w
          = σ • (x - (w + ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) w)) + w := by
            module
        _ = σ • (0 : EuclideanSpace ℝ (Fin n)) + w := by rw [hwx]
        _ = w := by simp
    exact Subtype.ext_iff.1 (hK.fixedPoint_unique' (x := ⟨w, hw_closed⟩) (y := ⟨z, hz_closed⟩)
      (Subtype.ext hw_fix) (Subtype.ext hz_eq_Φ))
  · dsimp only
    set y : EuclideanSpace ℝ (Fin n) := z - ((γ : ℝ) / ((lam : ℝ) - (γ : ℝ))) • (x - z)
    have hlg_pos : 0 < (lam : ℝ) - (γ : ℝ) := by linarith
    have hlg_ne : (lam : ℝ) - (γ : ℝ) ≠ 0 := hlg_pos.ne'
    have hxz_grad : x - z = ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) z := by
      conv_lhs => rw [hz_yosida]
      rw [sub_sub_cancel]
    have hgrad_at : ∀ u : EuclideanSpace ℝ (Fin n),
        HasGradientAt (TauCeti.moreauEnvelope f γ)
          (∇ (TauCeti.moreauEnvelope f γ) u) u := fun u ↦
      (NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex
        hprop hlsc hwc hγ hργ u).differentiableAt.hasGradientAt
    have hinner_xz_nn : 0 ≤ ⟪x - z, z - xbar⟫ := by
      have hm := NonsmoothOptimization.ConvexOn.inner_gradient_sub_gradient_nonneg
        hconv_eg hz_closed (Metric.mem_closedBall_self hδ.le) (hgrad_at z) (hgrad_at xbar)
      have hm0 : 0 ≤ ⟪∇ (TauCeti.moreauEnvelope f γ) z, z - xbar⟫ := by
        simpa only [hgrad_xbar, sub_zero] using hm
      rw [hxz_grad, real_inner_smul_left]
      exact mul_nonneg hlg_pos.le hm0
    have hx_norm_ge : ‖x - z‖ ^ 2 + ‖z - xbar‖ ^ 2 ≤ ‖x - xbar‖ ^ 2 := by
      have hsplit : x - xbar = (x - z) + (z - xbar) := by abel
      rw [hsplit, norm_add_sq_real]
      nlinarith
    have hy_ball : y ∈ Metric.closedBall xbar β := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hx_norm : ‖x - xbar‖ ≤ β := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hyz : y - z = -((γ : ℝ) / ((lam : ℝ) - (γ : ℝ))) • (x - z) := by
        simp only [y]
        module
      have hyx_split : y - xbar = (y - z) + (z - xbar) := by abel
      have hinner_yz : ⟪y - z, z - xbar⟫ =
          -((γ : ℝ) / ((lam : ℝ) - (γ : ℝ))) * ⟪x - z, z - xbar⟫ := by
        rw [hyz, neg_smul, inner_neg_left, real_inner_smul_left]
        ring
      have hratio_lt : (γ : ℝ) / ((lam : ℝ) - (γ : ℝ)) < 1 := by
        rw [div_lt_one hlg_pos]
        linarith
      have hratio_sq : ((γ : ℝ) / ((lam : ℝ) - (γ : ℝ))) ^ 2 ≤ 1 := by
        have hr_nn : 0 ≤ (γ : ℝ) / ((lam : ℝ) - (γ : ℝ)) := div_nonneg hγ_pos.le hlg_pos.le
        nlinarith
      have hy_sq : ‖y - xbar‖ ^ 2 ≤ ‖x - xbar‖ ^ 2 := by
        rw [hyx_split, norm_add_sq_real, hinner_yz, hyz, neg_smul, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_nonneg hγ_pos.le hlg_pos.le), mul_pow]
        have hdrop1 : -((γ : ℝ) / ((lam : ℝ) - (γ : ℝ))) * ⟪x - z, z - xbar⟫ ≤ 0 := by
          have hr_nn : 0 ≤ (γ : ℝ) / ((lam : ℝ) - (γ : ℝ)) :=
            div_nonneg hγ_pos.le hlg_pos.le
          nlinarith [mul_nonneg hr_nn hinner_xz_nn]
        have hdrop2 : ((γ : ℝ) / ((lam : ℝ) - (γ : ℝ))) ^ 2 * ‖x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) hratio_sq
        linarith
      have hy_le_x : ‖y - xbar‖ ≤ ‖x - xbar‖ :=
        (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2
      exact hy_le_x.trans hx_norm
    refine ⟨hy_ball, ?_⟩
    have hsemi := (NonsmoothOptimization.moreauEnvelope_eq_moreauEnvelope_add_div_of_yosida
      hprop hlsc hwc hρ.le hγ (NNReal.coe_lt_coe.1 (by linarith)) hρl hz_yosida).1
    rw [hsemi]
    simp only [y, hxz_grad, smul_smul, div_mul_cancel₀ _ hlg_ne]
    rw [NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
      hprop hlsc hwc hγ hργ z, smul_inv_smul₀ hγ_pos.ne', sub_sub_cancel]

end ExistenceLemma

end Papers.arxiv_2308_02014
