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

public import Papers.arxiv_2308_02014.Convergence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples to Unrepaired Statements in the Source Preprint

Formalizes compiling counterexamples on canonical carriers establishing two genuine mathematical
errata in `main.tex` (`arXiv:2308.02014v1`):

1. **Diagonal vacuity of the strict contraction hypothesis**: quantifying
   `d(Φ(x), Φ(y)) < θ d(x, y)` over all `x, y ∈ X` (including `x = y`) forces `0 < 0` on every
   nonempty metric space, so no map satisfies the literal hypothesis even when it is a genuine
   contraction on distinct points.
2. **Insufficiency of local weak convexity for proximal step validity**: assuming `ρ`-weak
   convexity of `f` only on a proper open neighborhood `U` of `x̄` together with local convexity of
   `e_γ f` on `B[x̄, δ]` allows `e_γ f` to be flat near `x̄` (so the Yosida equation has unique
   solution `z = 0` and `y = 0 ∈ B[x̄, β]`) while a distant lower-energy region outside `U` pulls
   the true global proximal point `P_λ f(0)` outside `B[x̄, β]` and `U`, causing Algorithm 1 to
   produce the constant sequence `x^k = 0 ≠ P_λ f(x^k)`.

## Main declarations

- `Papers.arxiv_2308_02014.erratum_theorem_3_1_vacuous`,
  `Papers.arxiv_2308_02014.erratum_theorem_3_1_concrete_witness`.
- `Papers.arxiv_2308_02014.erratumLocalWCFun`,
  `Papers.arxiv_2308_02014.erratumLocalWCFun_def`,
  `Papers.arxiv_2308_02014.erratumLocalWCFun_apply`.
- `Papers.arxiv_2308_02014.erratum_local_weak_convexity_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2308.02014v1`):
- Banach fixed-point strict contraction wording (`\label{pointfixedtheorem}`, lines 199–206):
  `erratum_theorem_3_1_vacuous`, `erratum_theorem_3_1_concrete_witness`.
- Local vs. global weak convexity in the local Yosida existence lemma (`\label{mainlemma}`,
  line 210) and Algorithm 1 well-definedness (`\label{welldefinedness}`, line 410):
  `erratumLocalWCFun`, `erratum_local_weak_convexity_counterexample`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2308_02014

/-! ### Erratum 1: Diagonal Vacuity of Strict Contraction on All Pairs -/

section StrictContractionErratum

/-- Quantifying a strict metric contraction `dist (Φ x) (Φ y) < θ * dist x y` over all pairs
`x, y : X` without `x ≠ y` is vacuously false on every nonempty metric space, since `x = y`
forces `0 < 0`. -/
theorem erratum_theorem_3_1_vacuous {X : Type*} [MetricSpace X] [Nonempty X]
    (Φ : X → X) (θ : ℝ) :
    ¬ (∀ x y : X, dist (Φ x) (Φ y) < θ * dist x y) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hxx := h x x
  simp at hxx

/-- Concrete witness on `ℝ`: `Φ x = x / 2` with `θ = 3 / 4` satisfies `0 < θ < 1`, the repaired
distinct-point strict contraction `∀ x y : ℝ, x ≠ y → dist (Φ x) (Φ y) < θ * dist x y`, and
fixed point `Φ 0 = 0`, yet fails `∀ x y : ℝ, dist (Φ x) (Φ y) < θ * dist x y` at `x = y`. -/
theorem erratum_theorem_3_1_concrete_witness :
    let Φ : ℝ → ℝ := fun x ↦ x / 2
    let θ : ℝ := 3 / 4
    0 < θ ∧ θ < 1 ∧ (∀ x y : ℝ, x ≠ y → dist (Φ x) (Φ y) < θ * dist x y) ∧
      Φ 0 = 0 ∧ ¬ (∀ x y : ℝ, dist (Φ x) (Φ y) < θ * dist x y) := by
  refine ⟨by norm_num, by norm_num, fun x y hxy ↦ ?_, by norm_num,
    erratum_theorem_3_1_vacuous (fun x : ℝ ↦ x / 2) (3 / 4)⟩
  have habs : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
  rw [Real.dist_eq, Real.dist_eq, show x / 2 - y / 2 = (x - y) / 2 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end StrictContractionErratum

/-! ### Erratum 2: Local vs. Global Weak Convexity Counterexample -/

section LocalWeakConvexityErratum

/-- Piecewise-linear extended-real function on `ℝ¹` equal to `0` on `(-∞, 9]`, `-20 * (y 0 - 9)`
on `[9, 10]`, and `-20` on `[10, ∞)`. -/
noncomputable def erratumLocalWCFun (y : EuclideanSpace ℝ (Fin 1)) : EReal :=
  ((max (-20 : ℝ) (min (0 : ℝ) (-20 * (y 0 - 9))) : ℝ) : EReal)

/-- Definitional unfolding of `erratumLocalWCFun`. -/
theorem erratumLocalWCFun_def (y : EuclideanSpace ℝ (Fin 1)) :
    erratumLocalWCFun y =
      ((max (-20 : ℝ) (min (0 : ℝ) (-20 * (y 0 - 9))) : ℝ) : EReal) := rfl

/-- Evaluation rule for `erratumLocalWCFun`. -/
@[simp, grind =]
theorem erratumLocalWCFun_apply (y : EuclideanSpace ℝ (Fin 1)) :
    erratumLocalWCFun y =
      ((max (-20 : ℝ) (min (0 : ℝ) (-20 * (y 0 - 9))) : ℝ) : EReal) := rfl

private def erratumScalar (t : ℝ) : ℝ :=
  max (-20 : ℝ) (min (0 : ℝ) (-20 * (t - 9)))

private lemma erratumScalar_eq_zero_of_le {t : ℝ} (ht : t ≤ 9) : erratumScalar t = 0 := by
  have h1 : (0 : ℝ) ≤ -20 * (t - 9) := by linarith
  simp only [erratumScalar]
  rw [min_eq_left h1, max_eq_right (by norm_num)]

private lemma erratumScalar_eq_linear_of_mem {t : ℝ} (ht9 : 9 ≤ t) (ht10 : t ≤ 10) :
    erratumScalar t = -20 * (t - 9) := by
  have h1 : -20 * (t - 9) ≤ (0 : ℝ) := by linarith
  have h2 : (-20 : ℝ) ≤ -20 * (t - 9) := by linarith
  simp only [erratumScalar]
  rw [min_eq_right h1, max_eq_right h2]

private lemma erratumScalar_eq_neg_twenty_of_ge {t : ℝ} (ht : 10 ≤ t) :
    erratumScalar t = -20 := by
  have h1 : -20 * (t - 9) ≤ (-20 : ℝ) := by linarith
  have h2 : (-20 : ℝ) ≤ (0 : ℝ) := by norm_num
  simp only [erratumScalar]
  rw [min_eq_right (h1.trans h2), max_eq_left h1]

private lemma neg_twenty_le_erratumScalar (t : ℝ) : -20 ≤ erratumScalar t :=
  le_max_left _ _

private lemma norm_sq_fin_one (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ ^ 2 = (z 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private lemma norm_sub_sq_fin_one (x z : EuclideanSpace ℝ (Fin 1)) :
    ‖x - z‖ ^ 2 = (x 0 - z 0) ^ 2 := by
  rw [norm_sq_fin_one, PiLp.sub_apply]

private lemma coord_lt_of_mem_ball_zero {z : EuclideanSpace ℝ (Fin 1)} {r : ℝ} (hr : 0 ≤ r)
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r) :
    -r < z 0 ∧ z 0 < r := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hsq : (z 0) ^ 2 < r ^ 2 := by
    rw [← norm_sq_fin_one]
    exact pow_lt_pow_left₀ hz (norm_nonneg z) (by norm_num)
  exact ⟨by by_contra! h; nlinarith, by by_contra! h; nlinarith⟩

private lemma coord_le_of_mem_closedBall_zero {z : EuclideanSpace ℝ (Fin 1)} {r : ℝ} (hr : 0 ≤ r)
    (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r) :
    -r ≤ z 0 ∧ z 0 ≤ r := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hsq : (z 0) ^ 2 ≤ r ^ 2 := by
    rw [← norm_sq_fin_one]
    exact pow_le_pow_left₀ (norm_nonneg z) hz 2
  exact ⟨by by_contra! h; nlinarith, by by_contra! h; nlinarith⟩

private lemma erratumLocalWCFun_eq_zero_of_mem_ball {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 9) :
    erratumLocalWCFun y = 0 := by
  have hy_lt : y 0 < 9 := (coord_lt_of_mem_ball_zero (by norm_num) hy).2
  change ((erratumScalar (y 0) : ℝ) : EReal) = 0
  rw [erratumScalar_eq_zero_of_le hy_lt.le, EReal.coe_zero]

private lemma lowerSemicontinuous_erratumLocalWCFun : LowerSemicontinuous erratumLocalWCFun := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦
      max (-20 : ℝ) (min (0 : ℝ) (-20 * (y 0 - 9)))) :=
    continuous_const.max (continuous_const.min
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).sub continuous_const)))
  exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous

private lemma isStationary_erratumLocalWCFun_zero :
    IsStationary erratumLocalWCFun (0 : EuclideanSpace ℝ (Fin 1)) := by
  rw [isStationary_iff]
  refine VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ ?_
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨9, by norm_num, fun y hy ↦ ?_⟩⟩
  have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 9 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  rw [erratumLocalWCFun_eq_zero_of_mem_ball hy_ball,
    erratumLocalWCFun_eq_zero_of_mem_ball (Metric.mem_ball_self (by norm_num))]
  simp only [EReal.toReal_zero, inner_zero_left, sub_zero, zero_add, zero_sub]
  exact EReal.coe_nonpos.2 (neg_nonpos.2 (mul_nonneg hε.le (norm_nonneg _)))

private lemma isWeaklyConvexOn_erratumLocalWCFun :
    NonsmoothOptimization.IsErealWeaklyConvexOn (1 / 10 : ℝ)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 9) erratumLocalWCFun := by
  rw [NonsmoothOptimization.isErealWeaklyConvexOn_iff_Icc]
  intro x hx y hy α hα
  have hcomb : α • x + (1 - α) • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 9 :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 9) hx hy hα.1 (sub_nonneg.2 hα.2)
      (add_sub_cancel α 1)
  rw [erratumLocalWCFun_eq_zero_of_mem_ball hcomb, erratumLocalWCFun_eq_zero_of_mem_ball hx,
    erratumLocalWCFun_eq_zero_of_mem_ball hy]
  simp only [mul_zero, zero_add, EReal.coe_nonneg]
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  have hcoeff : 0 ≤ (1 / 10 : ℝ) * α * (1 - α) / 2 := by nlinarith [hα.1]
  exact mul_nonneg hcoeff (sq_nonneg _)

private def erratumGamma : ℝ≥0 := ⟨1, by norm_num⟩

private def erratumLam : ℝ≥0 := ⟨3, by norm_num⟩

private lemma erratumGamma_coe : (erratumGamma : ℝ) = 1 := rfl

private lemma erratumLam_coe : (erratumLam : ℝ) = 3 := rfl

private lemma moreauYosida_erratumLocalWCFun_eq_zero {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) :
    TauCeti.moreauYosida erratumLocalWCFun erratumGamma z = 0 := by
  have hγ : 0 < erratumGamma := by rw [← NNReal.coe_pos, erratumGamma_coe]; norm_num
  have hz9 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 9 :=
    Metric.ball_subset_ball (by norm_num) hz
  have hz_coord := coord_lt_of_mem_ball_zero (by norm_num) hz
  refine le_antisymm ?_ ?_
  · have hle := TauCeti.moreauYosida_le erratumLocalWCFun erratumGamma (edist_ne_top z z)
    rw [erratumLocalWCFun_eq_zero_of_mem_ball hz9] at hle
    simpa using hle
  · refine TauCeti.le_moreauYosida_iff.2 fun w _ ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm, norm_sub_sq_fin_one,
      erratumGamma_coe]
    change (0 : EReal) ≤ ((erratumScalar (w 0) : ℝ) : EReal) +
      (((z 0 - w 0) ^ 2 / (2 * (1 : ℝ)) : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_nonneg]
    rcases le_total (w 0) 9 with hw9 | hw9
    · rw [erratumScalar_eq_zero_of_le hw9]
      positivity
    · rcases le_total (w 0) 10 with hw10 | hw10
      · rw [erratumScalar_eq_linear_of_mem hw9 hw10]
        nlinarith [sq_nonneg (w 0 - z 0 - 7)]
      · rw [erratumScalar_eq_neg_twenty_of_ge hw10]
        nlinarith [sq_nonneg (w 0 - z 0 - 8)]

private lemma moreauEnvelope_erratumLocalWCFun_eq_zero {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) :
    TauCeti.moreauEnvelope erratumLocalWCFun erratumGamma z = 0 := by
  rw [TauCeti.moreauEnvelope_def, moreauYosida_erratumLocalWCFun_eq_zero hz, EReal.toReal_zero]

private lemma gradient_moreauEnvelope_erratumLocalWCFun_eq_zero {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ∇ (TauCeti.moreauEnvelope erratumLocalWCFun erratumGamma) z = 0 := by
  have hz2 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 :=
    Metric.closedBall_subset_ball (by norm_num) hz
  have hev : TauCeti.moreauEnvelope erratumLocalWCFun erratumGamma =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz2)
      fun u hu ↦ moreauEnvelope_erratumLocalWCFun_eq_zero hu
  exact ((hasGradientAt_const z (0 : ℝ)).congr_of_eventuallyEq hev).gradient

private lemma erratum_params_spec :
    let ρ : ℝ := 1 / 10
    let δ : ℝ := 1
    let γ : ℝ≥0 := erratumGamma
    let lam : ℝ≥0 := erratumLam
    let σ : ℝ := 1 / 25
    let β : ℝ := 1 / 10
    σ < 2 / lemma31L ρ γ lam ^ 2 ∧
      β < min δ ((δ / σ) * (1 - Real.sqrt (lemma31Kappa ρ γ lam σ))) := by
  intro ρ δ γ lam σ β
  have hL : lemma31L ρ γ lam = 47 / 9 := by
    rw [lemma31L_apply]
    change 1 + ((erratumLam : ℝ) - (erratumGamma : ℝ)) / (erratumGamma : ℝ) *
      (1 + 1 / (1 - (erratumGamma : ℝ) * (1 / 10))) = 47 / 9
    rw [erratumGamma_coe, erratumLam_coe]
    norm_num
  have hκ : lemma31Kappa ρ γ lam σ = 48784 / 50625 := by
    rw [lemma31Kappa_apply, hL]
    norm_num [σ]
  have hσ_lt : σ < 2 / lemma31L ρ γ lam ^ 2 := by
    rw [hL]
    norm_num [σ]
  have hsqrt_lt : Real.sqrt (lemma31Kappa ρ γ lam σ) < 99 / 100 := by
    rw [hκ, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hright_lt : β < (δ / σ) * (1 - Real.sqrt (lemma31Kappa ρ γ lam σ)) := by
    have h1 : (1 / 10 : ℝ) < 25 * (1 - 99 / 100) := by norm_num
    have h2 : 25 * (1 - 99 / 100) < 25 * (1 - Real.sqrt (lemma31Kappa ρ γ lam σ)) := by
      gcongr
    have hδσ : δ / σ = 25 := by norm_num [δ, σ]
    rw [hδσ]
    exact h1.trans h2
  exact ⟨hσ_lt, lt_min (by norm_num [β, δ]) hright_lt⟩

private lemma neg_ten_thirds_le_erratumScalar_add (t : ℝ) :
    (-10 / 3 : ℝ) ≤ erratumScalar t + t ^ 2 / 6 := by
  rcases le_total t 9 with ht9 | ht9
  · rw [erratumScalar_eq_zero_of_le ht9]
    nlinarith [sq_nonneg t]
  · rcases le_total t 10 with ht10 | ht10
    · rw [erratumScalar_eq_linear_of_mem ht9 ht10]
      nlinarith
    · rw [erratumScalar_eq_neg_twenty_of_ge ht10]
      nlinarith

private lemma eq_ten_of_erratumScalar_add_le {t : ℝ}
    (ht : erratumScalar t + t ^ 2 / 6 ≤ (-10 / 3 : ℝ)) : t = 10 := by
  rcases le_total t 9 with ht9 | ht9
  · rw [erratumScalar_eq_zero_of_le ht9] at ht
    nlinarith [sq_nonneg t]
  · rcases le_total t 10 with ht10 | ht10
    · rw [erratumScalar_eq_linear_of_mem ht9 ht10] at ht
      have hprod : (t - 10) * (t - 110) ≤ 0 := by linarith
      have ht_ge : 10 ≤ t := by
        by_contra! hlt
        have hneg1 : t - 10 < 0 := by linarith
        have hneg2 : t - 110 < 0 := by linarith
        have hpos : 0 < (t - 10) * (t - 110) := mul_pos_of_neg_of_neg hneg1 hneg2
        linarith
      exact le_antisymm ht10 ht_ge
    · rw [erratumScalar_eq_neg_twenty_of_ge ht10] at ht
      have ht_le : t ≤ 10 := by nlinarith
      exact le_antisymm ht_le ht10

private lemma proximalMap_erratumLocalWCFun_zero :
    let lam : ℝ≥0 := erratumLam
    let w₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (10 : ℝ)
    erratumLocalWCFun w₁ +
        ((‖(0 : EuclideanSpace ℝ (Fin 1)) - w₁‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) =
      ((-10 / 3 : ℝ) : EReal) ∧
      TauCeti.proximalMap erratumLocalWCFun lam 0 = w₁ := by
  intro lam w₁
  have hlam_pos : 0 < lam := by rw [← NNReal.coe_pos, erratumLam_coe]; norm_num
  have hw₁_coord : w₁ 0 = 10 := by simp [w₁]
  have hval : ∀ w : EuclideanSpace ℝ (Fin 1),
      erratumLocalWCFun w +
          ((‖(0 : EuclideanSpace ℝ (Fin 1)) - w‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) =
        ((erratumScalar (w 0) + (w 0) ^ 2 / 6 : ℝ) : EReal) := by
    intro w
    rw [norm_sub_sq_fin_one, erratumLam_coe]
    change ((erratumScalar (w 0) : ℝ) : EReal) +
      (((0 - w 0) ^ 2 / (2 * (3 : ℝ)) : ℝ) : EReal) = _
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring
  have hw₁_eq : erratumLocalWCFun w₁ +
      ((‖(0 : EuclideanSpace ℝ (Fin 1)) - w₁‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) =
      ((-10 / 3 : ℝ) : EReal) := by
    rw [hval w₁, hw₁_coord, erratumScalar_eq_neg_twenty_of_ge le_rfl, EReal.coe_eq_coe_iff]
    norm_num
  have hw₁_res : w₁ ∈ TauCeti.moreauYosidaResolvent erratumLocalWCFun lam 0 := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro w
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam_pos,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam_pos, dist_eq_norm, dist_eq_norm,
      hw₁_eq, hval w, EReal.coe_le_coe_iff]
    exact neg_ten_thirds_le_erratumScalar_add (w 0)
  have hmem := TauCeti.proximalMap_mem_of_nonempty ⟨w₁, hw₁_res⟩
  have hle := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hlam_pos hmem w₁
  simp only [dist_eq_norm] at hle
  rw [hw₁_eq, hval _, EReal.coe_le_coe_iff] at hle
  have hp0 : TauCeti.proximalMap erratumLocalWCFun lam 0 0 = 10 :=
    eq_ten_of_erratumScalar_add_le hle
  refine ⟨hw₁_eq, ?_⟩
  ext i
  fin_cases i
  simpa [w₁] using hp0

/-- **Local vs. global weak convexity counterexample**: on `ℝ¹`, `f := erratumLocalWCFun` is
proper, bounded below by `-20`, continuous (hence lower semicontinuous), stationary at `xbar = 0`,
identically `0` (hence `(1 / 10)`-weakly convex) on `U = B(0, 9)`, and has Moreau envelope
`e_1 f = 0` (hence convex) on `B[0, 1]`. For `ρ = 1 / 10`, `δ = 1`, `γ = 1`, `λ = 3`,
`σ = 1 / 25`, `β = 1 / 10`, all local and parameter conditions hold, yet at `x = 0 ∈ B[0, β]`
the unique solution `z ∈ B[0, δ]` to `z = x - (λ - γ) ∇ e_γ f(z)` is `z = 0` (giving `y = 0`),
whereas the true proximal point is `P_3 f(0) = 10 ∉ B[0, β]` with objective `-10 / 3 < 0`, and the
constant Algorithm 1 sequence `x^k = 0, z^k = 0` satisfies `IsAlgo1Sequence` while failing
`x^1 = P_3 f(x^0)`. -/
theorem erratum_local_weak_convexity_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → EReal := erratumLocalWCFun
    let xbar : EuclideanSpace ℝ (Fin 1) := 0
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 9
    let ρ : ℝ := 1 / 10
    let δ : ℝ := 1
    let γ : ℝ≥0 := ⟨1, by norm_num⟩
    let lam : ℝ≥0 := ⟨3, by norm_num⟩
    let σ : ℝ := 1 / 25
    let β : ℝ := 1 / 10
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (10 : ℝ)
    let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let zSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    (∀ y, f y ≠ ⊥) ∧
      (∀ y, f y ≠ ⊤) ∧
      LowerSemicontinuous f ∧
      (∀ y, ((-20 : ℝ) : EReal) ≤ f y) ∧
      xbar ∈ effectiveDomain f ∧
      xbar ∈ U ∧
      IsStationary f xbar ∧
      (∀ y ∈ U, f y = 0) ∧
      NonsmoothOptimization.IsErealWeaklyConvexOn ρ U f ∧
      0 < ρ ∧
      0 < δ ∧
      0 < γ ∧
      2 * (γ : ℝ) < (lam : ℝ) ∧
      (lam : ℝ) < 1 / ρ ∧
      (∀ z ∈ Metric.closedBall xbar δ, TauCeti.moreauEnvelope f γ z = 0) ∧
      ConvexOn ℝ (Metric.closedBall xbar δ) (TauCeti.moreauEnvelope f γ) ∧
      0 < σ ∧
      σ < 2 / lemma31L ρ γ lam ^ 2 ∧
      0 < β ∧
      β < min δ ((δ / σ) * (1 - Real.sqrt (lemma31Kappa ρ γ lam σ))) ∧
      x ∈ Metric.closedBall xbar β ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball xbar δ ∧
      ((0 : EuclideanSpace ℝ (Fin 1)) =
        x - ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) 0) ∧
      (∀ z ∈ Metric.closedBall xbar δ,
        z = x - ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) z → z = 0) ∧
      f w + ((‖x - w‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) = ((-10 / 3 : ℝ) : EReal) ∧
      ((-10 / 3 : ℝ) : EReal) <
        f 0 + ((‖x - 0‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) ∧
      ¬ IsMinOn (fun u ↦ f u + ((‖x - u‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal)) Set.univ 0 ∧
      TauCeti.proximalMap f lam x ≠ 0 ∧
      TauCeti.proximalMap f lam x ∉ Metric.closedBall xbar β ∧
      IsAlgo1Sequence f xbar δ β (fun _ ↦ γ) (fun _ ↦ lam) xSeq zSeq ∧
      xSeq 1 ≠ TauCeti.proximalMap f lam (xSeq 0) := by
  intro f xbar U ρ δ γ lam σ β x w xSeq zSeq
  have hγ_def : γ = erratumGamma := rfl
  have hlam_def : lam = erratumLam := rfl
  have hbot : ∀ y, f y ≠ ⊥ := fun y ↦ EReal.coe_ne_bot _
  have htop : ∀ y, f y ≠ ⊤ := fun y ↦ EReal.coe_ne_top _
  have hlsc : LowerSemicontinuous f := lowerSemicontinuous_erratumLocalWCFun
  have hbdd : ∀ y, ((-20 : ℝ) : EReal) ≤ f y :=
    fun y ↦ EReal.coe_le_coe_iff.2 (neg_twenty_le_erratumScalar (y 0))
  have hxbar_dom : xbar ∈ effectiveDomain f :=
    mem_effectiveDomain_iff_ne_top.2 (htop xbar)
  have hxbar_U : xbar ∈ U := Metric.mem_ball_self (by norm_num)
  have hxbar_stat : IsStationary f xbar := isStationary_erratumLocalWCFun_zero
  have hf_U : ∀ y ∈ U, f y = 0 := fun y hy ↦ erratumLocalWCFun_eq_zero_of_mem_ball hy
  have hwc : NonsmoothOptimization.IsErealWeaklyConvexOn ρ U f :=
    isWeaklyConvexOn_erratumLocalWCFun
  have hρ_pos : 0 < ρ := by norm_num [ρ]
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hγ_pos : 0 < γ := by rw [hγ_def, ← NNReal.coe_pos, erratumGamma_coe]; norm_num
  have h2γ : 2 * (γ : ℝ) < (lam : ℝ) := by
    rw [hγ_def, hlam_def, erratumGamma_coe, erratumLam_coe]
    norm_num
  have hlam_lt : (lam : ℝ) < 1 / ρ := by
    rw [hlam_def, erratumLam_coe]
    norm_num [ρ]
  have henv_zero : ∀ z ∈ Metric.closedBall xbar δ, TauCeti.moreauEnvelope f γ z = 0 :=
    fun z hz ↦ moreauEnvelope_erratumLocalWCFun_eq_zero
      (Metric.closedBall_subset_ball (by norm_num [δ]) hz)
  have hconv_eg : ConvexOn ℝ (Metric.closedBall xbar δ) (TauCeti.moreauEnvelope f γ) :=
    (convexOn_const (0 : ℝ) (convex_closedBall xbar δ)).congr
      (fun z hz ↦ (henv_zero z hz).symm)
  have hσ_pos : 0 < σ := by norm_num [σ]
  obtain ⟨hσ_lt, hβ_lt⟩ := erratum_params_spec
  have hβ_pos : 0 < β := by norm_num [β]
  have hx_ball : x ∈ Metric.closedBall xbar β := Metric.mem_closedBall_self hβ_pos.le
  have h0_ball : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball xbar δ :=
    Metric.mem_ball_self hδ_pos
  have hgrad_zero : ∀ z ∈ Metric.closedBall xbar δ,
      ∇ (TauCeti.moreauEnvelope f γ) z = 0 :=
    fun z hz ↦ gradient_moreauEnvelope_erratumLocalWCFun_eq_zero hz
  have h0_yosida : (0 : EuclideanSpace ℝ (Fin 1)) =
      x - ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) 0 := by
    rw [hgrad_zero 0 (Metric.mem_closedBall_self hδ_pos.le), smul_zero, sub_zero]
  have hz_uniq : ∀ z ∈ Metric.closedBall xbar δ,
      z = x - ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) z → z = 0 := by
    intro z hz hzeq
    rw [hgrad_zero z hz, smul_zero, sub_zero] at hzeq
    exact hzeq
  obtain ⟨hw_obj_raw, hprox_eq⟩ := proximalMap_erratumLocalWCFun_zero
  have hw_obj : f w + ((‖x - w‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) = ((-10 / 3 : ℝ) : EReal) :=
    hw_obj_raw
  have h0_obj : f 0 + ((‖x - 0‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) = 0 := by
    have h0U : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U := Metric.mem_ball_self (by norm_num)
    rw [hf_U 0 h0U]
    simp [x]
  have hw_lt : ((-10 / 3 : ℝ) : EReal) <
      f 0 + ((‖x - 0‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) := by
    rw [h0_obj, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    norm_num
  have hnot_min : ¬ IsMinOn (fun u ↦ f u + ((‖x - u‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal))
      Set.univ 0 := by
    intro hmin
    have hle := (isMinOn_univ_iff.1 hmin) w
    rw [hw_obj, h0_obj, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
    norm_num at hle
  have hprox_ne : TauCeti.proximalMap f lam x ≠ 0 := by
    rw [show x = 0 from rfl, hlam_def, hprox_eq]
    intro h0
    have h10 : (EuclideanSpace.single 0 (10 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 =
        (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrArg (fun u ↦ u 0) h0
    simp at h10
  have hprox_not_mem : TauCeti.proximalMap f lam x ∉ Metric.closedBall xbar β := by
    rw [show x = 0 from rfl, hlam_def, hprox_eq]
    intro hmem
    have hle := (coord_le_of_mem_closedBall_zero hβ_pos.le hmem).2
    simp at hle
    norm_num [β] at hle
  have halgo : IsAlgo1Sequence f xbar δ β (fun _ ↦ γ) (fun _ ↦ lam) xSeq zSeq := by
    rw [isAlgo1Sequence_iff]
    refine ⟨hx_ball, fun k ↦ ⟨h0_ball, h0_yosida, ?_⟩⟩
    simp [xSeq, zSeq]
  have hx1_ne : xSeq 1 ≠ TauCeti.proximalMap f lam (xSeq 0) :=
    Ne.symm hprox_ne
  exact ⟨hbot, htop, hlsc, hbdd, hxbar_dom, hxbar_U, hxbar_stat, hf_U, hwc, hρ_pos, hδ_pos,
    hγ_pos, h2γ, hlam_lt, henv_zero, hconv_eg, hσ_pos, hσ_lt, hβ_pos, hβ_lt, hx_ball, h0_ball,
    h0_yosida, hz_uniq, hw_obj, hw_lt, hnot_min, hprox_ne, hprox_not_mem, halgo, hx1_ne⟩

end LocalWeakConvexityErratum

end Papers.arxiv_2308_02014
