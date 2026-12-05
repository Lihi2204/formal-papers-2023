module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, "Convergence results for
   gradient flow and gradient descent systems in the artificial neural network training",
   arXiv:2306.13086, https://arxiv.org/abs/2306.13086v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2306_13086/README.md.
-/

public import Papers.arxiv_2306_13086.GradientDescent
public import Papers.arxiv_2306_13086.GradientFlow

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Proof-Step Formalization Notes: Counterexamples and Sharp Repaired Statements

Formal counterexamples and sharp repaired bounds for two intermediate proof steps in
Arzu Ahmadova's *Convergence results for gradient flow and gradient descent systems in the
artificial neural network training* (`arXiv:2306.13086v1`).

## Main declarations

- `Papers.arxiv_2306_13086.gradientFlow_nonEuclidean_integral_counterexample_values`: concrete
  `d = 1` gradient flow witness with `N = 2 • ‖·‖` satisfying all hypotheses of
  while the integral of `N (∇F (x s)) ^ 2` on `[0, 1]` equals `2 * (1 - exp (-2))` rather than
  `F (x 0) - F (x 1) = (1 / 2) * (1 - exp (-2))`.
- `Papers.arxiv_2306_13086.not_integral_seminorm_sq_eq_sub_nonEuclidean`,
  `Papers.arxiv_2306_13086.not_hasDerivWithinAt_comp_gradientFlow_nonEuclidean`: formal
  refutations of the arbitrary-norm versions of `\eqref{integral}` and `\eqref{chain rule}` in
  .
- `Papers.arxiv_2306_13086.integral_seminorm_sq_le_mul_sub`,
  `Papers.arxiv_2306_13086.exists_pos_integral_seminorm_sq_le_mul_sub`,
  `Papers.arxiv_2306_13086.integral_normSeminorm_sq_eq_sub`: sharp repaired integral comparison
  bounds for arbitrary seminorms dominated by `c₂ * ‖·‖`, finite-dimensional definite seminorms,
  and the ambient Euclidean norm equality case.
- `Papers.arxiv_2306_13086.errataGrad`, `Papers.arxiv_2306_13086.errataPotential`: continuous
  `1D` gradient profile and antiderivative satisfying the global one-sided `(1 + 1 / 2)`-Hölder
  growth condition while failing the two-sided bound.
- `Papers.arxiv_2306_13086.errataPotential_gd_counterexample`,
  `Papers.arxiv_2306_13086.not_tsum_abs_diff_le_oneSided_holder_step_bound`: concrete witness
  and formal refutation of the claimed `∑ |F (x (n + 1)) - F (x n)|` upper bound in Step 2
  (`α < 1`) of .
- `Papers.arxiv_2306_13086.gradientDescent_summable_holder_remainder_finiteDim`,
  `Papers.arxiv_2306_13086.gradientDescent_tsum_abs_diff_le_repaired_finiteDim`,
  `Papers.arxiv_2306_13086.gradientDescent_tsum_abs_diff_le_repaired`: summability of the
  one-step Hölder remainder and the sharp repaired total-variation bound for all `α ∈ (0, 1]`.

## Source correspondence

`main.tex` (`arXiv:2306.13086v1`):
- Note 1 ( proof lines 118 and 123, `\eqref{chain rule}` and `\eqref{integral}`;
  also  proof line 197):
  `not_hasDerivWithinAt_comp_gradientFlow_nonEuclidean`,
  `not_integral_seminorm_sq_eq_sub_nonEuclidean`, `integral_seminorm_sq_le_mul_sub`.
- Note 2 ( proof lines 237--245, Step 2 `α < 1`):
  `errataGrad`, `errataPotential`, `errataPotential_gd_counterexample`,
  `not_tsum_abs_diff_le_oneSided_holder_step_bound`,
  `gradientDescent_tsum_abs_diff_le_repaired`.

## Formalization notes

Two intermediate proof steps in `main.tex` (`arXiv:2306.13086v1`)
leave all main theorem statements intact while requiring sharpened estimates in the formal proofs:
1. In  (lines 118 and 123) and  (line 197), the proofs write the
   chain rule `(F ∘ x)'(t) = -‖∇F(x(t))‖²` and integral identity
   `∫₀ᵗ ‖∇F(x(s))‖² ds = F(x(0)) - F(x(t))` as though the arbitrary norm `N` were the Euclidean
   norm dual to `∇F`; for `N = 2 • ‖·‖` in dimension `1`, the identity fails by a factor of `4`,
   and the sharp repair replaces equality by `≤ c₂ ^ 2 * (F (x 0) - F (x t))` when
   `∀ v, N v ≤ c₂ * ‖v‖`.
2. In Step 2 (`α < 1`) of  (lines 237--245), the proof invokes `\eqref{**}` to
   bound `∑ |F(x_{n+1}) - F(x_n)|` by
   `∑ γ_n N(∇F(x_n))² + (c / (1 + α)) ∑ γ_n^{1+α} N(∇F(x_n))^{1+α}`,
   whereas the one-sided condition `\eqref{eq5.1}` yields only an upper bound on
   `F(x_{n+1}) - F(x_n)`. The `1D` potential `errataPotential` shows the claimed bound on
   `∑ |F(x_{n+1}) - F(x_n)|` can fail (`3 ≤ LHS` while `RHS < 3`), and the sharp repair gives
   `∑ |F(x_{n+1}) - F(x_n)| ≤ 2 * ∑ (c / (1 + α)) γ_n^{1+α} N(∇F(x_n))^{1+α} + F(x_0) - inf F(x_n)`
   for all `α ∈ (0, 1]`.
-/

public section

namespace Papers.arxiv_2306_13086

open Filter MeasureTheory Set
open scoped NNReal Topology

section GradientFlowDiscrepancy

/-- Explicit `d = 1` witness showing that `\eqref{integral}` in  does not hold for
an arbitrary definite seminorm `N`: with `F(v) = (1 / 2) * ‖v‖ ^ 2`,
`x(t) = Real.exp (-t) • EuclideanSpace.single 0 1`, and `N = (2 : ℝ≥0) • normSeminorm`, all
hypotheses of `Papers.arxiv_2306_13086.gradientFlow_converges` hold, the integral of
`N (gradient F (x s)) ^ 2` over `[0, 1]` equals `2 * (1 - Real.exp (-2))`, and
`F (x 0) - F (x 1)` equals `(1 / 2) * (1 - Real.exp (-2))`. -/
theorem gradientFlow_nonEuclidean_integral_counterexample_values :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
    let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ Real.exp (-t) • EuclideanSpace.single 0 (1 : ℝ)
    let N : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) :=
      (2 : ℝ≥0) • normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))
    ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)) ∧
      ContDiff ℝ 1 F ∧
      N.IsDefinite ∧
      BddBelow ((fun t ↦ F (x t)) '' Set.Ici (0 : ℝ)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) ∧
      (∫ s in (0 : ℝ)..1, N (gradient F (x s)) ^ 2) = 2 * (1 - Real.exp (-2)) ∧
      F (x 0) - F (x 1) = (1 / 2 : ℝ) * (1 - Real.exp (-2)) ∧
      (∫ s in (0 : ℝ)..1, N (gradient F (x s)) ^ 2) ≠ F (x 0) - F (x 1) := by
  intro F x N
  have hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)) :=
    ((Real.contDiff_exp.comp contDiff_neg).smul contDiff_const).contDiffOn
  have hF : ContDiff ℝ 1 F := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hN : N.IsDefinite :=
    (Seminorm.isDefinite_normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))).smul_of_pos (by norm_num)
  have hinf : BddBelow ((fun t ↦ F (x t)) '' Set.Ici (0 : ℝ)) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; dsimp [F]; positivity⟩
  have hgrad : ∀ v : EuclideanSpace ℝ (Fin 1), gradient F v = v := fun v ↦ by
    simpa [F] using TauCeti.gradient_mul_norm_sq_add 1 0 v
  have hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t) := by
    intro t ht
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      rw [mul_neg, mul_one] at h; exact h
    have hd_x : HasDerivAt x (-x t) t := by
      have h := hd_exp.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      rw [neg_smul] at h; exact h
    rw [hd_x.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht), hgrad]
  have he_norm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hF_val : ∀ t : ℝ, F (x t) = (1 / 2 : ℝ) * Real.exp (-2 * t) := fun t ↦ by
    have hxt_norm : ‖x t‖ = Real.exp (-t) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he_norm, mul_one]
    dsimp [F]
    rw [hxt_norm, ← Real.exp_nat_mul]
    ring_nf
  have hsub : F (x 0) - F (x 1) = (1 / 2 : ℝ) * (1 - Real.exp (-2)) := by
    rw [hF_val 0, hF_val 1]; norm_num; ring
  have hint_eq : (∫ s in (0 : ℝ)..1, N (gradient F (x s)) ^ 2) = 2 * (1 - Real.exp (-2)) := by
    have hfun : (fun s ↦ N (gradient F (x s)) ^ 2) = fun s ↦ (4 : ℝ) * ‖gradient F (x s)‖ ^ 2 := by
      ext s; dsimp [N]
      rw [smul_apply, NNReal.smul_def, smul_eq_mul, coe_normSeminorm]
      norm_num; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      integral_norm_gradient_sq_eq_sub hF hx hode (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num),
      hsub]
    ring
  have hne : (∫ s in (0 : ℝ)..1, N (gradient F (x s)) ^ 2) ≠ F (x 0) - F (x 1) := by
    have hlt : Real.exp (-2) < 1 := by simp
    rw [hint_eq, hsub]; linarith
  exact ⟨hx, hF, hN, hinf, hode, hint_eq, hsub, hne⟩

/-- Refutation of the arbitrary-norm integral identity `\eqref{integral}` in :
under all hypotheses of `Papers.arxiv_2306_13086.gradientFlow_converges`,
`(∫ s in 0..t, N (gradient F (x s)) ^ 2) = F (x 0) - F (x t)` need not hold when `N` is not
the ambient Euclidean norm. -/
theorem not_integral_seminorm_sq_eq_sub_nonEuclidean :
    ¬ ∀ {d : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin d)} {F : EuclideanSpace ℝ (Fin d) → ℝ}
        {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))},
        ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)) →
        ContDiff ℝ 1 F →
        N.IsDefinite →
        BddBelow ((fun t ↦ F (x t)) '' Set.Ici (0 : ℝ)) →
        (∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) →
        ∀ t ∈ Set.Ici (0 : ℝ),
          (∫ s in (0 : ℝ)..t, N (gradient F (x s)) ^ 2) = F (x 0) - F (x t) := by
  intro hall
  obtain ⟨hx, hF, hN, hinf, hode, _, _, hne⟩ :=
    gradientFlow_nonEuclidean_integral_counterexample_values
  exact hne (hall hx hF hN hinf hode 1 (by norm_num))

/-- Refutation of the arbitrary-norm chain rule identity `\eqref{chain rule}` in :
under all hypotheses of `Papers.arxiv_2306_13086.gradientFlow_converges`, `F ∘ x` need not have
derivative `-N (gradient F (x t)) ^ 2` within `[0, ∞)` when `N` is not the ambient Euclidean
norm. -/
theorem not_hasDerivWithinAt_comp_gradientFlow_nonEuclidean :
    ¬ ∀ {d : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin d)} {F : EuclideanSpace ℝ (Fin d) → ℝ}
        {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))},
        ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)) →
        ContDiff ℝ 1 F →
        N.IsDefinite →
        BddBelow ((fun t ↦ F (x t)) '' Set.Ici (0 : ℝ)) →
        (∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) →
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ F (x s)) (-N (gradient F (x t)) ^ 2)
            (Set.Ici (0 : ℝ)) t := by
  intro hall
  obtain ⟨hx, hF, hN, hinf, hode, _, _, _⟩ :=
    gradientFlow_nonEuclidean_integral_counterexample_values
  let F₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
  let x₀ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ Real.exp (-t) • EuclideanSpace.single 0 (1 : ℝ)
  let N₀ : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (2 : ℝ≥0) • normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))
  have hd1 := hasDerivWithinAt_comp_gradientFlow hF hx hode (t := 0) Set.self_mem_Ici
  have hd2 := hall (x := x₀) (F := F₀) (N := N₀) hx hF hN hinf hode 0 Set.self_mem_Ici
  have heq : -‖gradient F₀ (x₀ 0)‖ ^ 2 = -N₀ (gradient F₀ (x₀ 0)) ^ 2 :=
    ((uniqueDiffOn_Ici (0 : ℝ)) 0 Set.self_mem_Ici).eq_deriv _ hd1 hd2
  have hgrad0 : gradient F₀ (x₀ 0) = EuclideanSpace.single 0 (1 : ℝ) := by
    have hgrad : gradient F₀ (x₀ 0) = x₀ 0 := by
      simpa [F₀] using TauCeti.gradient_mul_norm_sq_add 1 0 (x₀ 0)
    simpa [x₀] using hgrad
  have hnorm0 : ‖gradient F₀ (x₀ 0)‖ = 1 := by rw [hgrad0]; simp [PiLp.norm_single]
  have hN0 : N₀ (gradient F₀ (x₀ 0)) = 2 := by
    dsimp [N₀]; rw [smul_apply, NNReal.smul_def, smul_eq_mul, coe_normSeminorm, hnorm0]; norm_num
  rw [hnorm0, hN0] at heq
  norm_num at heq

/-- **Sharp repaired integral bound for arbitrary seminorms along gradient flow**: if `N` is a
seminorm on a real Hilbert space `E` satisfying `∀ v, N v ≤ c₂ * ‖v‖` (`0 ≤ c₂`), then along any
`C¹([0, ∞), E)` gradient flow solution `x` of a `C¹` potential `F`, integrating
`N (gradient F (x s)) ^ 2` over `[0, t]` is at most `c₂ ^ 2 * (F (x 0) - F (x t))` for every
`t ∈ [0, ∞)`. -/
theorem integral_seminorm_sq_le_mul_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {x : ℝ → E}
    {N : Seminorm ℝ E} {c₂ : ℝ}
    (hF : ContDiff ℝ 1 F) (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t))
    (hc₂ : 0 ≤ c₂) (hN_le : ∀ v : E, N v ≤ c₂ * ‖v‖)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    (∫ s in (0 : ℝ)..t, N (gradient F (x s)) ^ 2) ≤ c₂ ^ 2 * (F (x 0) - F (x t)) :=
  Optimization.IsGradientFlowSol.integral_seminorm_sq_le_mul_sub ⟨hx, hode⟩
    (fun _ _ ↦ (hF.differentiable one_ne_zero).differentiableAt) hc₂ hN_le ht

/-- Finite-dimensional existence form of
`Papers.arxiv_2306_13086.integral_seminorm_sq_le_mul_sub`: for any definite seminorm `N` on a
finite-dimensional real inner product space `E`, there exists `c₂ > 0` such that
`(∫ s in 0..t, N (gradient F (x s)) ^ 2) ≤ c₂ ^ 2 * (F (x 0) - F (x t))` for all `t ∈ [0, ∞)`. -/
theorem exists_pos_integral_seminorm_sq_le_mul_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} {x : ℝ → E}
    {N : Seminorm ℝ E}
    (hF : ContDiff ℝ 1 F) (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ))) (hN : N.IsDefinite)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) :
    ∃ c₂ > 0, ∀ t ∈ Set.Ici (0 : ℝ),
      (∫ s in (0 : ℝ)..t, N (gradient F (x s)) ^ 2) ≤ c₂ ^ 2 * (F (x 0) - F (x t)) := by
  obtain ⟨_, c₂, _, hc₂, hle⟩ := exists_pos_norm_equiv hN
  exact ⟨c₂, hc₂, fun t ht ↦
    integral_seminorm_sq_le_mul_sub hF hx hode hc₂.le (fun v ↦ (hle v).2) ht⟩

/-- Equality case of `Papers.arxiv_2306_13086.integral_seminorm_sq_le_mul_sub` when `N` is the
ambient Euclidean norm seminorm (`c₂ = 1`). -/
theorem integral_normSeminorm_sq_eq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {x : ℝ → E}
    (hF : ContDiff ℝ 1 F) (hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)))
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t))
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    (∫ s in (0 : ℝ)..t, (normSeminorm ℝ E) (gradient F (x s)) ^ 2) =
      F (x 0) - F (x t) :=
  Optimization.IsGradientFlowSol.integral_normSeminorm_sq_eq_sub ⟨hx, hode⟩
    (fun _ _ ↦ (hF.differentiable one_ne_zero).differentiableAt) ht

end GradientFlowDiscrepancy

section GradientDescentDiscrepancy

/-- Continuous `1D` gradient profile used to refute the Step 2 absolute-increment bound in
: `0` on `(-∞, 0]`, `-2 * t` on `(0, 2]`, and `min 0 (-4 + Real.sqrt (t - 2))` on
`(2, ∞)`. -/
@[expose] noncomputable def errataGrad (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 2 then -2 * t else min 0 (-4 + Real.sqrt (t - 2))

/-- Definitional unfolding of `Papers.arxiv_2306_13086.errataGrad`. -/
theorem errataGrad_def (t : ℝ) :
    errataGrad t =
      if t ≤ 0 then 0 else if t ≤ 2 then -2 * t else min 0 (-4 + Real.sqrt (t - 2)) :=
  rfl

/-- Evaluation of `Papers.arxiv_2306_13086.errataGrad` on `(-∞, 0]`. -/
@[simp, grind =]
theorem errataGrad_of_nonpos {t : ℝ} (ht : t ≤ 0) : errataGrad t = 0 := by
  simp [errataGrad_def, ht]

/-- Evaluation of `Papers.arxiv_2306_13086.errataGrad` on `(0, 2]`. -/
@[simp, grind =]
theorem errataGrad_of_pos_le_two {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) :
    errataGrad t = -2 * t := by
  simp [errataGrad_def, ht0.not_ge, ht2]

/-- Evaluation of `Papers.arxiv_2306_13086.errataGrad` on `(2, ∞)`. -/
@[simp, grind =]
theorem errataGrad_of_two_lt {t : ℝ} (ht : 2 < t) :
    errataGrad t = min 0 (-4 + Real.sqrt (t - 2)) := by
  simp [errataGrad_def, show ¬ t ≤ 0 by linarith, ht.not_ge]

/-- `Papers.arxiv_2306_13086.errataGrad` is nonpositive everywhere. -/
theorem errataGrad_nonpos (t : ℝ) : errataGrad t ≤ 0 := by
  rw [errataGrad_def]
  split_ifs with h0 h2
  · exact le_rfl
  · linarith
  · exact min_le_left _ _

/-- `Papers.arxiv_2306_13086.errataGrad` is bounded below by `-4` everywhere. -/
theorem neg_four_le_errataGrad (t : ℝ) : -4 ≤ errataGrad t := by
  rw [errataGrad_def]
  split_ifs with h0 h2
  · norm_num
  · linarith
  · exact le_min (by norm_num) (by linarith [Real.sqrt_nonneg (t - 2)])

/-- Uniform bound `|errataGrad t| ≤ 4` for all `t : ℝ`. -/
theorem abs_errataGrad_le_four (t : ℝ) : |errataGrad t| ≤ 4 :=
  abs_le.mpr ⟨neg_four_le_errataGrad t, (errataGrad_nonpos t).trans (by norm_num)⟩

/-- `Papers.arxiv_2306_13086.errataGrad` vanishes on `[18, ∞)`. -/
theorem errataGrad_eq_zero_of_eighteen_le {t : ℝ} (ht : 18 ≤ t) : errataGrad t = 0 := by
  rw [errataGrad_of_two_lt (by linarith)]
  have hsqrt : 4 ≤ Real.sqrt (t - 2) := by
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (t - 2) := Real.sqrt_le_sqrt (by linarith)
  exact min_eq_left (by linarith)

/-- `Papers.arxiv_2306_13086.errataGrad` is continuous on `ℝ`. -/
theorem continuous_errataGrad : Continuous errataGrad := by
  let g₁ : ℝ → ℝ := fun t ↦ min 0 (-4 + Real.sqrt (t - 2))
  have hg₁ : Continuous g₁ :=
    continuous_const.min
      (continuous_const.add (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)))
  let g₂ : ℝ → ℝ := fun t ↦ if t ≤ 2 then -2 * t else g₁ t
  have hg₂ : Continuous g₂ :=
    Continuous.if_le (continuous_const.mul continuous_id) hg₁ continuous_id continuous_const
      fun t ht ↦ by rw [ht]; norm_num [g₁]
  have hfun : errataGrad = fun t ↦ if t ≤ 0 then 0 else g₂ t := funext fun t ↦ errataGrad_def t
  rw [hfun]
  exact Continuous.if_le continuous_const hg₂ continuous_id continuous_const fun t ht ↦ by
    rw [ht]; simp [g₂]

private lemma errataGrad_sub_le_sqrt {u v : ℝ} (hvu : v ≤ u) :
    errataGrad u - errataGrad v ≤ Real.sqrt (u - v) := by
  by_cases hu2 : u ≤ 2
  · have hle : errataGrad u ≤ errataGrad v := by
      rcases le_or_gt v 0 with hv0 | hv0
      · rw [errataGrad_of_nonpos hv0]; exact errataGrad_nonpos u
      · rw [errataGrad_of_pos_le_two (lt_of_lt_of_le hv0 hvu) hu2,
          errataGrad_of_pos_le_two hv0 (hvu.trans hu2)]
        linarith
    linarith [Real.sqrt_nonneg (u - v)]
  · push Not at hu2
    rcases le_or_gt 2 v with hv2 | hv2
    · have hv_eq : errataGrad v = min 0 (-4 + Real.sqrt (v - 2)) := by
        rcases hv2.eq_or_lt with rfl | hv2_lt
        · rw [errataGrad_of_pos_le_two (by norm_num) le_rfl]; norm_num
        · exact errataGrad_of_two_lt hv2_lt
      rw [errataGrad_of_two_lt hu2, hv_eq]
      have harg : -4 + Real.sqrt (v - 2) ≤ -4 + Real.sqrt (u - 2) := by
        linarith [Real.sqrt_le_sqrt (show v - 2 ≤ u - 2 by linarith)]
      have hdiff : min 0 (-4 + Real.sqrt (u - 2)) - min 0 (-4 + Real.sqrt (v - 2)) ≤
          Real.sqrt (u - 2) - Real.sqrt (v - 2) := by
        rcases le_total 0 (-4 + Real.sqrt (v - 2)) with ha | ha <;>
          rcases le_total 0 (-4 + Real.sqrt (u - 2)) with hb | hb <;>
          simp only [min_eq_left, min_eq_right, ha, hb] <;> linarith
      have hsqrt_sub : Real.sqrt (u - 2) ≤ Real.sqrt (v - 2) + Real.sqrt (u - v) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hsq : Real.sqrt (v - 2) ^ 2 + Real.sqrt (u - v) ^ 2 = u - 2 := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
        nlinarith [Real.sqrt_nonneg (v - 2), Real.sqrt_nonneg (u - v)]
      linarith
    · have hu_le : errataGrad u ≤ -4 + Real.sqrt (u - 2) := by
        rw [errataGrad_of_two_lt hu2]; exact min_le_right _ _
      linarith [neg_four_le_errataGrad v, Real.sqrt_le_sqrt (show u - 2 ≤ u - v by linarith)]

/-- Global one-sided `(1 + 1 / 2)`-Hölder growth bound for
`Papers.arxiv_2306_13086.errataGrad`. -/
theorem errataGrad_one_sided_holder (u v : ℝ) :
    (errataGrad u - errataGrad v) * (u - v) ≤ |u - v| ^ (1 + (1 / 2 : ℝ)) := by
  wlog hvu : v ≤ u generalizing u v
  · calc (errataGrad u - errataGrad v) * (u - v)
        = (errataGrad v - errataGrad u) * (v - u) := by ring
      _ ≤ |v - u| ^ (1 + (1 / 2 : ℝ)) := this v u (lt_of_not_ge hvu).le
      _ = |u - v| ^ (1 + (1 / 2 : ℝ)) := by rw [abs_sub_comm]
  · have hnn : 0 ≤ u - v := sub_nonneg.mpr hvu
    rcases hnn.eq_or_lt with h0 | hpos
    · have huv : u = v := by linarith
      subst huv; simp only [sub_self, zero_mul]; positivity
    · have hmul : (errataGrad u - errataGrad v) * (u - v) ≤ Real.sqrt (u - v) * (u - v) :=
        mul_le_mul_of_nonneg_right (errataGrad_sub_le_sqrt hvu) hnn
      have hrpow : Real.sqrt (u - v) * (u - v) = |u - v| ^ (1 + (1 / 2 : ℝ)) := by
        rw [abs_of_nonneg hnn, Real.sqrt_eq_rpow]
        conv_lhs => rhs; rw [← Real.rpow_one (u - v)]
        rw [← Real.rpow_add hpos]; congr 1; ring
      exact hmul.trans_eq hrpow

/-- Potential `errataPotential t := ∫ s in 0..t, errataGrad s` on `ℝ`, giving a `C¹` globally
bounded-below potential satisfying the global one-sided `(1 + 1 / 2)`-Hölder derivative
inequality while failing the claimed Step 2 `∑ |F (x (n + 1)) - F (x n)|` bound. -/
@[expose] noncomputable def errataPotential (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, errataGrad s

/-- Definitional unfolding of `Papers.arxiv_2306_13086.errataPotential`. -/
theorem errataPotential_def (t : ℝ) :
    errataPotential t = ∫ s in (0 : ℝ)..t, errataGrad s :=
  rfl

/-- Evaluation of `Papers.arxiv_2306_13086.errataPotential` at `0`. -/
@[simp, grind =]
theorem errataPotential_zero : errataPotential 0 = 0 := by
  simp [errataPotential_def]

/-- `Papers.arxiv_2306_13086.errataPotential` has derivative
`Papers.arxiv_2306_13086.errataGrad t` at every `t : ℝ`. -/
theorem hasDerivAt_errataPotential (t : ℝ) : HasDerivAt errataPotential (errataGrad t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_errataGrad.intervalIntegrable 0 t)
    (continuous_errataGrad.stronglyMeasurableAtFilter volume (𝓝 t))
    continuous_errataGrad.continuousAt

/-- Derivative formula for `Papers.arxiv_2306_13086.errataPotential`. -/
@[simp, grind =]
theorem deriv_errataPotential (t : ℝ) : deriv errataPotential t = errataGrad t :=
  (hasDerivAt_errataPotential t).deriv

/-- `Papers.arxiv_2306_13086.errataPotential` is continuously differentiable on `ℝ`. -/
theorem contDiff_errataPotential : ContDiff ℝ 1 errataPotential := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t ↦ (hasDerivAt_errataPotential t).differentiableAt,
    by simpa only [funext deriv_errataPotential] using continuous_errataGrad⟩

/-- Increment formula for `Papers.arxiv_2306_13086.errataPotential` on any interval `a..b`. -/
theorem errataPotential_sub (a b : ℝ) :
    errataPotential b - errataPotential a = ∫ s in a..b, errataGrad s := by
  rw [errataPotential_def, errataPotential_def]
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_errataGrad.intervalIntegrable 0 a)
    (continuous_errataGrad.intervalIntegrable a b)
  linarith

/-- Global lower bound `-72 ≤ errataPotential t` for all `t : ℝ`. -/
theorem neg_72_le_errataPotential (t : ℝ) : -72 ≤ errataPotential t := by
  have hint_0_le : ∀ u : ℝ, 0 ≤ u → u ≤ 18 → -72 ≤ ∫ s in (0 : ℝ)..u, errataGrad s := by
    intro u hu0 hu18
    have hmono : (∫ _ in (0 : ℝ)..u, (-4 : ℝ)) ≤ ∫ s in (0 : ℝ)..u, errataGrad s :=
      intervalIntegral.integral_mono_on hu0 (continuous_const.intervalIntegrable 0 u)
        (continuous_errataGrad.intervalIntegrable 0 u) fun s _ ↦ neg_four_le_errataGrad s
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith
  rcases le_or_gt t 0 with ht0 | ht0
  · have hzero : errataPotential t = 0 := by
      rw [errataPotential_def,
        intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
          rw [Set.uIcc_of_ge ht0] at hs; exact errataGrad_of_nonpos hs.2,
        intervalIntegral.integral_zero]
    linarith
  · rcases le_or_gt t 18 with ht18 | ht18
    · exact (hint_0_le t ht0.le ht18).trans_eq (errataPotential_def t).symm
    · have hsplit : errataPotential t =
          (∫ s in (0 : ℝ)..18, errataGrad s) + (∫ s in (18 : ℝ)..t, errataGrad s) := by
        rw [errataPotential_def, intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (continuous_errataGrad.intervalIntegrable 0 18)
          (continuous_errataGrad.intervalIntegrable 18 t)]
      have htail : (∫ s in (18 : ℝ)..t, errataGrad s) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
          rw [Set.uIcc_of_le ht18.le] at hs; exact errataGrad_eq_zero_of_eighteen_le hs.1,
          intervalIntegral.integral_zero]
      rw [hsplit, htail, add_zero]
      exact hint_0_le 18 (by norm_num) le_rfl

/-- Exact increment `errataPotential 2 - errataPotential 1 = -3`. -/
theorem errataPotential_two_sub_one : errataPotential 2 - errataPotential 1 = -3 := by
  rw [errataPotential_sub]
  have hcongr : (∫ s in (1 : ℝ)..2, errataGrad s) = ∫ s in (1 : ℝ)..2, (-2 : ℝ) * s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hs
    exact errataGrad_of_pos_le_two (by linarith [hs.1]) hs.2
  rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- Explicit `d = 1` counterexample to the claimed Step 2 inequality in :
all hypotheses of `Papers.arxiv_2306_13086.gradientDescent_converges` hold for
`F v = errataPotential (v 0)`, `c = 1`, `α = 1 / 2`, `C = Set.univ`, `N = normSeminorm`,
`γ 0 = 1 / 2`, `γ (n + 1) = (1 / 1000) * (1 / 2) ^ (n + 1)`, and `x 0 = single 0 1`, while
`¬ ((∑' n, |F (x (n + 1)) - F (x n)|) ≤ ...)`. -/
theorem errataPotential_gd_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ errataPotential (v 0)
    let c : ℝ := 1
    let α : ℝ := 1 / 2
    let C : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let N : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) :=
      normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))
    let γ : ℕ → ℝ :=
      fun n ↦ Nat.casesOn n (1 / 2 : ℝ) (fun k ↦ (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1))
    let x : ℕ → EuclideanSpace ℝ (Fin 1) :=
      Nat.rec (EuclideanSpace.single 0 (1 : ℝ)) (fun n xn ↦ xn - γ n • gradient F xn)
    (0 < c) ∧
      (α ∈ Set.Ioo (0 : ℝ) 1) ∧
      ContDiff ℝ 1 F ∧
      N.IsDefinite ∧
      (∀ n : ℕ, 0 < γ n) ∧
      (Filter.limsup (fun n ↦ Real.toEReal (γ n)) Filter.atTop = 0) ∧
      Convex ℝ C ∧
      (∀ u ∈ C, ∀ v ∈ C, (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α)) ∧
      Summable (fun n ↦
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α) ∧
      (∀ n : ℕ, x n ∈ C) ∧
      BddBelow (Set.range (fun n ↦ F (x n))) ∧
      (∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) ∧
      ¬ ((∑' n, |F (x (n + 1)) - F (x n)|) ≤
          (∑' n, γ n * N (gradient F (x n)) ^ 2) +
            (c / (1 + α)) * (∑' n, γ n ^ (1 + α) * N (gradient F (x n)) ^ (1 + α))) := by
  intro F c α C N γ x
  have hc : 0 < c := by norm_num [c]
  have hα_oo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hα : α ∈ Set.Ioc (0 : ℝ) 1 := ⟨hα_oo.1, hα_oo.2.le⟩
  have hF : ContDiff ℝ 1 F :=
    contDiff_errataPotential.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hN : N.IsDefinite := Seminorm.isDefinite_normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦ by
    cases n with
    | zero => norm_num [γ]
    | succ k => dsimp [γ]; positivity
  have hγ_succ : ∀ k : ℕ, γ (k + 1) = (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := fun _ ↦ rfl
  have hγ_le1 : ∀ k : ℕ, γ (k + 1) ≤ 1 := fun k ↦ by
    rw [hγ_succ]
    have hp1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hγ_tend : Filter.Tendsto γ Filter.atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [γ, pow_succ'] using (h0.const_mul (1 / 2 : ℝ)).const_mul (1 / 1000 : ℝ)
  have hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0 :=
    (ereal_limsup_eq_zero_iff_tendsto_zero (Eventually.of_forall fun n ↦ (hγ_pos n).le)).mpr
      hγ_tend
  have hC_conv : Convex ℝ C := convex_univ
  have hproj_grad : ∀ u : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (EuclideanSpace.single 0 (1 : ℝ)) u := fun u ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.congr_fderiv ?_
    ext w; simp [EuclideanSpace.inner_single_left]
  have hgrad_F : ∀ u : EuclideanSpace ℝ (Fin 1),
      gradient F u = errataGrad (u 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := fun u ↦
    ((hasDerivAt_errataPotential (u 0)).comp_hasGradientAt
      (g := fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hproj_grad u)).gradient
  have he_norm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hnorm_eq : ∀ w : EuclideanSpace ℝ (Fin 1), ‖w‖ = |w 0| := fun w ↦ by
    have hcoord : w = w 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i; fin_cases i; simp
    conv_lhs => rw [hcoord]
    rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
  have hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α) := by
    intro u _ v _
    have hu_diff : DifferentiableAt ℝ F u := (hF.differentiable one_ne_zero).differentiableAt
    have hv_diff : DifferentiableAt ℝ F v := (hF.differentiable one_ne_zero).differentiableAt
    rw [sub_apply, hu_diff.hasGradientAt.hasFDerivAt.fderiv,
      hv_diff.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, ← inner_sub_left, hgrad_F u, hgrad_F v,
      ← sub_smul, inner_smul_left, EuclideanSpace.inner_single_left,
      coe_normSeminorm, hnorm_eq (u - v)]
    simpa [c, α] using errataGrad_one_sided_holder (u 0) (v 0)
  have hhalf_sum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ'] using
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (1 / 2 : ℝ)
  have hhalf_tsum : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    simp only [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  have hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α) := by
    simp only [Set.indicator_of_mem hα_oo]
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (hγ_pos (k + 1)).le _) (fun k ↦ ?_)
      (hhalf_sum.mul_left (1 / 1000 : ℝ))
    rw [show (1 + α) / (1 - α) = ((3 : ℕ) : ℝ) by norm_num [α], Real.rpow_natCast]
    have hsq : γ (k + 1) ^ 2 ≤ 1 := by nlinarith [hγ_pos (k + 1), hγ_le1 k]
    calc γ (k + 1) ^ 3 = γ (k + 1) * γ (k + 1) ^ 2 := by ring
      _ ≤ γ (k + 1) * 1 := mul_le_mul_of_nonneg_left hsq (hγ_pos (k + 1)).le
      _ = (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by rw [hγ_succ, mul_one]
  have hx_mem : ∀ n : ℕ, x n ∈ C := fun _ ↦ Set.mem_univ _
  have hF_bdd : BddBelow (Set.range (fun n ↦ F (x n))) :=
    ⟨-72, by rintro _ ⟨n, rfl⟩; exact neg_72_le_errataPotential ((x n) 0)⟩
  have hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n) := fun _ ↦ rfl
  refine ⟨hc, hα_oo, hF, hN, hγ_pos, hγ_limsup, hC_conv, hF_holder, hγ_sum, hx_mem, hF_bdd,
    hx_gd, ?_⟩
  have hx0_val : (x 0) 0 = 1 := by simp [x]
  have hx1_val : (x 1) 0 = 2 := by
    have hx1_eq : x 1 = EuclideanSpace.single 0 (2 : ℝ) := by
      change x (0 + 1) = EuclideanSpace.single 0 (2 : ℝ)
      rw [hx_gd 0, hgrad_F (x 0), hx0_val, errataGrad_of_pos_le_two (by norm_num) (by norm_num)]
      ext i; fin_cases i; norm_num [x, γ]
    simp [hx1_eq]
  have hstep0_abs : |F (x 1) - F (x 0)| = 3 := by
    dsimp [F]; rw [hx1_val, hx0_val, errataPotential_two_sub_one]; norm_num
  have hN_grad_eq : ∀ n : ℕ, N (gradient F (x n)) = |errataGrad ((x n) 0)| := fun n ↦ by
    dsimp [N]
    rw [coe_normSeminorm, hgrad_F (x n), norm_smul, Real.norm_eq_abs, he_norm, mul_one]
  have hN_grad_0 : N (gradient F (x 0)) = 2 := by
    rw [hN_grad_eq 0, hx0_val, errataGrad_of_pos_le_two (by norm_num) (by norm_num)]; norm_num
  have hN_grad_le : ∀ n : ℕ, N (gradient F (x n)) ≤ 4 := fun n ↦ by
    rw [hN_grad_eq n]; exact abs_errataGrad_le_four ((x n) 0)
  let a : ℕ → ℝ := fun n ↦ γ n * N (gradient F (x n)) ^ 2
  let b : ℕ → ℝ := fun n ↦ γ n ^ (1 + α) * N (gradient F (x n)) ^ (1 + α)
  have ha_succ_le : ∀ k : ℕ, a (k + 1) ≤ (16 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    dsimp [a]; rw [hγ_succ]
    have hsq : N (gradient F (x (k + 1))) ^ 2 ≤ 4 ^ 2 :=
      pow_le_pow_left₀ (apply_nonneg N _) (hN_grad_le (k + 1)) 2
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (k + 1)]
  have hb_succ_le : ∀ k : ℕ, b (k + 1) ≤ (8 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    dsimp [b]
    have hγ_rpow : γ (k + 1) ^ (1 + α) ≤ γ (k + 1) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (hγ_pos (k + 1)) (hγ_le1 k)
          (show (1 : ℝ) ≤ 1 + α by norm_num [α])
    have h4_rpow : (4 : ℝ) ^ (1 + α) = 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        show (1 + α : ℝ) = 3 / 2 by norm_num [α], ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hN_rpow : N (gradient F (x (k + 1))) ^ (1 + α) ≤ 8 :=
      (Real.rpow_le_rpow (apply_nonneg N _) (hN_grad_le (k + 1)) (by norm_num [α])).trans_eq h4_rpow
    calc γ (k + 1) ^ (1 + α) * N (gradient F (x (k + 1))) ^ (1 + α)
        ≤ γ (k + 1) * 8 :=
          mul_le_mul hγ_rpow hN_rpow (Real.rpow_nonneg (apply_nonneg N _) _) (hγ_pos (k + 1)).le
      _ = (8 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by rw [hγ_succ]; ring
  have ha_sum : Summable a := (summable_nat_add_iff 1).mp <|
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hγ_pos (k + 1)).le (sq_nonneg _))
      ha_succ_le (hhalf_sum.mul_left _)
  have hb_sum : Summable b := (summable_nat_add_iff 1).mp <|
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (hγ_pos (k + 1)).le _)
        (Real.rpow_nonneg (apply_nonneg N _) _))
      hb_succ_le (hhalf_sum.mul_left _)
  have ha_tsum : (∑' n, a n) ≤ 2 + 16 / 1000 := by
    rw [ha_sum.tsum_eq_zero_add]
    have ha0 : a 0 = 2 := by dsimp [a]; rw [hN_grad_0]; norm_num [γ]
    have hatail : (∑' k, a (k + 1)) ≤ 16 / 1000 := by
      calc (∑' k, a (k + 1))
          ≤ ∑' k, (16 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) :=
            ((summable_nat_add_iff 1).mpr ha_sum).tsum_le_tsum ha_succ_le (hhalf_sum.mul_left _)
        _ = 16 / 1000 := by rw [tsum_mul_left, hhalf_tsum, mul_one]
    linarith
  have hb_tsum : (∑' n, b n) ≤ 1 + 8 / 1000 := by
    rw [hb_sum.tsum_eq_zero_add]
    have hb0 : b 0 = 1 := by
      dsimp [b]; rw [hN_grad_0]
      change (1 / 2 : ℝ) ^ (1 + α) * (2 : ℝ) ^ (1 + α) = 1
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hbtail : (∑' k, b (k + 1)) ≤ 8 / 1000 := by
      calc (∑' k, b (k + 1))
          ≤ ∑' k, (8 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) :=
            ((summable_nat_add_iff 1).mpr hb_sum).tsum_le_tsum hb_succ_le (hhalf_sum.mul_left _)
        _ = 8 / 1000 := by rw [tsum_mul_left, hhalf_tsum, mul_one]
    linarith
  have hsum_abs : Summable (fun n ↦ |F (x (n + 1)) - F (x n)|) := by
    have hstep_le : ∀ n, F (x (n + 1)) - F (x n) ≤ (c / (1 + α)) * b n := fun n ↦ by
      have h1 := gradientDescent_step_le hc hα hF hC_conv hF_holder hx_mem (hγ_pos n) (hx_gd n)
      have hgn_nn : 0 ≤ γ n * ‖gradient F (x n)‖ ^ 2 := mul_nonneg (hγ_pos n).le (sq_nonneg _)
      dsimp [b]; linarith
    have hε_nn : ∀ n, 0 ≤ (c / (1 + α)) * b n := fun n ↦
      mul_nonneg (div_nonneg hc.le (by norm_num [α]))
        (mul_nonneg (Real.rpow_nonneg (hγ_pos n).le _) (Real.rpow_nonneg (apply_nonneg N _) _))
    exact (exists_tendsto_and_summable_abs_sub_of_sub_le hF_bdd hε_nn (hb_sum.mul_left _)
      hstep_le).choose_spec.2.1
  have hlhs_ge : (3 : ℝ) ≤ ∑' n, |F (x (n + 1)) - F (x n)| := by
    rw [← hstep0_abs]; exact hsum_abs.le_tsum 0 (fun _ _ ↦ abs_nonneg _)
  have hrhs_lt : (∑' n, a n) + (c / (1 + α)) * (∑' n, b n) < 3 := by
    rw [show c / (1 + α) = 2 / 3 by norm_num [c, α]]; linarith
  intro hle
  change (∑' n, |F (x (n + 1)) - F (x n)|) ≤ (∑' n, a n) + (c / (1 + α)) * (∑' n, b n) at hle
  linarith

/-- Formal refutation of the Step 2 (`α < 1`) claimed upper bound in : under all
hypotheses of `Papers.arxiv_2306_13086.gradientDescent_converges` with `α ∈ (0, 1)`,
`∑' n, |F (x (n + 1)) - F (x n)|` need not be bounded by
`(∑' n, γ n * N (gradient F (x n)) ^ 2) +`
`(c / (1 + α)) * ∑' n, γ n ^ (1 + α) * N (gradient F (x n)) ^ (1 + α)`. -/
theorem not_tsum_abs_diff_le_oneSided_holder_step_bound :
    ¬ ∀ {d : ℕ} {c α : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
        {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {γ : ℕ → ℝ}
        {C : Set (EuclideanSpace ℝ (Fin d))} {x : ℕ → EuclideanSpace ℝ (Fin d)},
        0 < c →
        α ∈ Set.Ioo (0 : ℝ) 1 →
        ContDiff ℝ 1 F →
        N.IsDefinite →
        (∀ n : ℕ, 0 < γ n) →
        Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0 →
        Convex ℝ C →
        (∀ u ∈ C, ∀ v ∈ C,
          (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α)) →
        Summable (fun n ↦
          Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α) →
        (∀ n : ℕ, x n ∈ C) →
        BddBelow (Set.range (fun n ↦ F (x n))) →
        (∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) →
        (∑' n, |F (x (n + 1)) - F (x n)|) ≤
          (∑' n, γ n * N (gradient F (x n)) ^ 2) +
            (c / (1 + α)) * (∑' n, γ n ^ (1 + α) * N (gradient F (x n)) ^ (1 + α)) := by
  intro hall
  obtain ⟨hc, hα, hF, hN, hγ_pos, hγ_limsup, hC_conv, hF_holder, hγ_sum, hx_mem, hF_bdd,
    hx_gd, hnot⟩ := errataPotential_gd_counterexample
  exact hnot (hall hc hα hF hN hγ_pos hγ_limsup hC_conv hF_holder hγ_sum hx_mem hF_bdd hx_gd)

/-- Summability of the one-step `(1 + α)`-Hölder remainder term
`(c / (1 + α)) * γ n ^ (1 + α) * N (gradient F (x n)) ^ (1 + α)` under all hypotheses of
`Papers.arxiv_2306_13086.gradientDescent_converges_finiteDim` for every `α ∈ (0, 1]`. -/
theorem gradientDescent_summable_holder_remainder_finiteDim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c α : ℝ}
    {F : E → ℝ} {N : Seminorm ℝ E} {γ : ℕ → ℝ} {C : Set E} {x : ℕ → E}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0)
    (hC_conv : Convex ℝ C)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hx_mem : ∀ n : ℕ, x n ∈ C)
    (hF_bdd : BddBelow (Set.range (fun n ↦ F (x n))))
    (hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) :
    Summable (fun n ↦ (c / (1 + α)) * γ n ^ (1 + α) * N (gradient F (x n)) ^ (1 + α)) :=
  Optimization.HasOneSidedHolderGrad.summable_holder_remainder
    ⟨hα.1.le, hα.2, hc.le,
      fun y _ ↦ (hF.differentiable one_ne_zero y).hasGradientAt.hasFDerivAt, hF_holder⟩
    hc hα.1 hα.2 hF hN hγ_pos
    ((ereal_limsup_eq_zero_iff_tendsto_zero
      (Eventually.of_forall fun n ↦ (hγ_pos n).le)).mp hγ_limsup)
    hC_conv ((summable_indicator_Ioo_iff hα).mp hγ_sum) hx_mem hF_bdd hx_gd

/-- **Sharp repaired total-variation bound for discrete gradient descent** on a finite-dimensional
real inner product space `E`: under all hypotheses of
`Papers.arxiv_2306_13086.gradientDescent_converges_finiteDim` (for every `α ∈ (0, 1]`),
`n ↦ |F (x (n + 1)) - F (x n)|` is summable and bounded by
`2 * (∑' n, (c / (1 + α)) * γ n ^ (1 + α) * N (gradient F (x n)) ^ (1 + α)) +`
`F (x 0) - sInf (Set.range (fun n ↦ F (x n)))`. -/
theorem gradientDescent_tsum_abs_diff_le_repaired_finiteDim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c α : ℝ}
    {F : E → ℝ} {N : Seminorm ℝ E} {γ : ℕ → ℝ} {C : Set E} {x : ℕ → E}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0)
    (hC_conv : Convex ℝ C)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hx_mem : ∀ n : ℕ, x n ∈ C)
    (hF_bdd : BddBelow (Set.range (fun n ↦ F (x n))))
    (hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) :
    Summable (fun n ↦ |F (x (n + 1)) - F (x n)|) ∧
      (∑' n, |F (x (n + 1)) - F (x n)|) ≤
        2 * (∑' n, (c / (1 + α)) * γ n ^ (1 + α) * N (gradient F (x n)) ^ (1 + α)) +
          F (x 0) - sInf (Set.range (fun n ↦ F (x n))) :=
  Optimization.HasOneSidedHolderGrad.tsum_abs_diff_le
    ⟨hα.1.le, hα.2, hc.le,
      fun y _ ↦ (hF.differentiable one_ne_zero y).hasGradientAt.hasFDerivAt, hF_holder⟩
    hc hα.1 hα.2 hF hN hγ_pos
    ((ereal_limsup_eq_zero_iff_tendsto_zero
      (Eventually.of_forall fun n ↦ (hγ_pos n).le)).mp hγ_limsup)
    hC_conv ((summable_indicator_Ioo_iff hα).mp hγ_sum) hx_mem hF_bdd hx_gd

/-- **Sharp repaired total-variation bound for discrete gradient descent** on
`EuclideanSpace ℝ (Fin d)`: under all hypotheses of
`Papers.arxiv_2306_13086.gradientDescent_converges` (for every `α ∈ (0, 1]`),
`n ↦ |F (x (n + 1)) - F (x n)|` is summable and bounded by
`2 * (∑' n, (c / (1 + α)) * γ n ^ (1 + α) * N (gradient F (x n)) ^ (1 + α)) +`
`F (x 0) - sInf (Set.range (fun n ↦ F (x n)))`. -/
theorem gradientDescent_tsum_abs_diff_le_repaired {d : ℕ} {c α : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    {γ : ℕ → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hc : 0 < c) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ContDiff ℝ 1 F) (hN : N.IsDefinite)
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0)
    (hC_conv : Convex ℝ C)
    (hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α))
    (hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α))
    (hx_mem : ∀ n : ℕ, x n ∈ C)
    (hF_bdd : BddBelow (Set.range (fun n ↦ F (x n))))
    (hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) :
    Summable (fun n ↦ |F (x (n + 1)) - F (x n)|) ∧
      (∑' n, |F (x (n + 1)) - F (x n)|) ≤
        2 * (∑' n, (c / (1 + α)) * γ n ^ (1 + α) * N (gradient F (x n)) ^ (1 + α)) +
          F (x 0) - sInf (Set.range (fun n ↦ F (x n))) :=
  gradientDescent_tsum_abs_diff_le_repaired_finiteDim hc hα hF hN hγ_pos hγ_limsup hC_conv
    hF_holder hγ_sum hx_mem hF_bdd hx_gd

end GradientDescentDiscrepancy

end Papers.arxiv_2306_13086
