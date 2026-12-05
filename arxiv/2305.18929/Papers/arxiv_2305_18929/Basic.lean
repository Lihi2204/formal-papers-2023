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

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Clip21 Foundations: Clipping Operator, Average Estimation, and Descent Auxiliary Lemmas

Foundational definitions and auxiliary lemmas, formalized under standard Lean axioms, for the
`Clip21` family of error-feedback gradient clipping algorithms (`arXiv:2305.18929v1`):

1. **Euclidean ball clipping operator (`clip`) and guarded scaling factor (`clipFactor`)**:
   radial projection onto the centered closed ball of radius `τ` via `TauCeti.projClosedBall 0 τ`,
   homogeneity, contraction identities, and Lipschitz-to-error identities.
2. **Divergence counterexample for distributed `Clip-GD` without error feedback**: explicit
   2-client quadratic objective on `ℝ` where `Clip-GD` stalls at arbitrarily large gradient norm
   and objective suboptimality.
3. **`Clip21-Avg` error-feedback average estimation**: finite-time contraction and exact convergence
   of the worker control variates `v_k^i` and their average `v_k` to `a = (1/n) ∑ i, a^i`.
4. **Smoothness and stepsize algebraic lemmas**: Young's inequality, gradient self-bounding
   inequality, inexact gradient descent inequality, and quadratic/radical stepsize bounds.

## Main declarations

* `Papers.arxiv_2305_18929.clip`, `Papers.arxiv_2305_18929.clipFactor`: Euclidean clipping
  operator and guarded shrinkage multiplier.
* `Papers.arxiv_2305_18929.clip_smul_eq_smul_clip`,
  `Papers.arxiv_2305_18929.norm_clip_sub_eq_zero`,
  `Papers.arxiv_2305_18929.norm_clip_sub_eq_sub`,
  `Papers.arxiv_2305_18929.norm_clip_sub_sq_eq_mul`: basic clipping identities.
* `Papers.arxiv_2305_18929.clipGD_divergence_example`: failure of distributed `Clip-GD` for
  `n > 1`.
* `Papers.arxiv_2305_18929.clip21AvgWorker`, `Papers.arxiv_2305_18929.clip21Avg`,
  `Papers.arxiv_2305_18929.norm_clip21AvgWorker_sub_le`,
  `Papers.arxiv_2305_18929.norm_clip21Avg_sub_le`,
  `Papers.arxiv_2305_18929.clip21Avg_eq_of_forall_ceil_le`: `Clip21-Avg` convergence.
* `Papers.arxiv_2305_18929.descent_inexact_step`,
  `Papers.arxiv_2305_18929.stepsize_quadratic_bound`,
  `Papers.arxiv_2305_18929.stepsize_sqrt_linear_bound`: descent and stepsize lemmas.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`):

* Section 1.2 (`\eqref{eq:clip}`) and Section 1.4 (`Example 1.1`, lines 221–223): `clip`,
  `clipGDIter`, `clipGD_divergence_example`.
* Section 4 (`alg:Clip21-Avg`, `lem:clip`, `lem:a^i`, `thm:Clip21-Avg`) and Appendix E (proofs of
  `lem:a^i` and `thm:Clip21-Avg`): `clip_smul_eq_smul_clip`, `norm_clip_sub_eq_zero`,
  `norm_clip_sub_eq_sub`, `norm_clip_sub_sq_eq_mul`, `clip21AvgWorker`, `clip21Avg`,
  `norm_clip21AvgWorker_sub_le`, `clip21AvgWorker_eq_of_norm_le`, `clip21AvgWorker_eq_of_ceil_le`,
  `norm_clip21Avg_sub_le`, `clip21Avg_eq_of_forall_ceil_le`.
* Appendix D (`\eqref{eq:Young}`, `\eqref{eq:ssss}`, `\eqref{eq:ssss_ineq}`,
  `lemma:descent_li2021page`, `lemma:trick_stepsize_EF21`, `lemma:trick_stepsize_clippedEF21`):
  `norm_add_sq_le_young`, `norm_grad_sq_le_two_mul_sub`,
  `not_apply_le_add_inner_rev_add_div_norm_sq`, `descent_inexact_step`,
  `stepsize_quadratic_bound`, `stepsize_sqrt_linear_bound`.

## Formalization Notes

* Equation `\eqref{eq:ssss_ineq}` (line 892 of `Clip21-neurIPS.tex`) contains an unused sign
  typographical error in the inner product (`\langle \nabla f(y), y - x \rangle` instead of
  `\langle \nabla f(y), x - y \rangle`); `not_apply_le_add_inner_rev_add_div_norm_sq` records the
  counterexample to the literal sign while
  `TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq` provides the standard inequality.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set PaperLib.Optimization
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

/-! ### Clipping operator and guarded shrinkage multiplier -/

section ClippingOperator

section NormedSpaceClip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Euclidean closed-ball gradient clipping operator at threshold `τ`, defined via radial
projection `TauCeti.projClosedBall 0 τ x`. -/
def clip (τ : ℝ) (x : E) : E :=
  TauCeti.projClosedBall 0 τ x

/-- Unfolding formula for `clip`. -/
theorem clip_def (τ : ℝ) (x : E) :
    clip τ x = if ‖x‖ ≤ τ then x else (τ / ‖x‖) • x := by
  simp [clip, TauCeti.projClosedBall_def]

/-- Clipping `0` returns `0`. -/
@[simp, grind =]
theorem clip_zero (τ : ℝ) : clip τ (0 : E) = 0 := by
  simp [clip]

/-- Inside the closed ball `‖x‖ ≤ τ`, `clip τ x` equals `x`. -/
theorem clip_of_norm_le {τ : ℝ} {x : E} (hx : ‖x‖ ≤ τ) : clip τ x = x :=
  TauCeti.projClosedBall_of_norm_sub_le (by simpa using hx)

/-- Outside the closed ball `τ < ‖x‖`, `clip τ x` rescales `x` by `τ / ‖x‖`. -/
theorem clip_of_lt_norm {τ : ℝ} {x : E} (hx : τ < ‖x‖) : clip τ x = (τ / ‖x‖) • x := by
  rw [clip]
  simpa using TauCeti.projClosedBall_of_lt_norm_sub (c := (0 : E)) (by simpa using hx)

/-- For `0 ≤ τ`, `clip τ x` lies in `Metric.closedBall 0 τ`. -/
theorem mem_closedBall_clip {τ : ℝ} (hτ : 0 ≤ τ) (x : E) : clip τ x ∈ closedBall (0 : E) τ :=
  TauCeti.mem_closedBall_projClosedBall hτ x

/-- For `0 ≤ τ`, `‖clip τ x‖ ≤ τ`. -/
theorem norm_clip_le {τ : ℝ} (hτ : 0 ≤ τ) (x : E) : ‖clip τ x‖ ≤ τ := by
  simpa [clip] using TauCeti.norm_projClosedBall_sub_le (c := (0 : E)) hτ x

/-- For `0 ≤ τ`, clipping never increases the norm: `‖clip τ x‖ ≤ ‖x‖`. -/
theorem norm_clip_le_norm {τ : ℝ} (hτ : 0 ≤ τ) (x : E) : ‖clip τ x‖ ≤ ‖x‖ := by
  rw [clip_def]
  split_ifs with hx
  · exact le_rfl
  · have hlt : τ < ‖x‖ := not_le.1 hx
    have hpos : 0 < ‖x‖ := hτ.trans_lt hlt
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hτ hpos.le), div_mul_cancel₀ _ hpos.ne']
    exact hlt.le

/-- Continuity of `clip τ` for `0 ≤ τ`. -/
theorem continuous_clip {τ : ℝ} (hτ : 0 ≤ τ) : Continuous (clip τ : E → E) :=
  TauCeti.continuous_projClosedBall 0 hτ

/-- Borel measurability of `clip τ` for any `τ : ℝ`. -/
theorem measurable_clip [MeasurableSpace E] [BorelSpace E] (τ : ℝ) :
    Measurable (clip τ : E → E) :=
  TauCeti.measurable_projClosedBall 0 τ

/-- Positive homogeneity of clipping: `clip (γ * τ) x = γ • clip τ (γ⁻¹ • x)` for `τ > 0`
and `γ > 0`. -/
theorem clip_smul_eq_smul_clip {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (x : E) :
    clip (γ * τ) x = γ • clip τ (γ⁻¹ • x) := by
  rw [clip_def, clip_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
  have hle_iff : γ⁻¹ * ‖x‖ ≤ τ ↔ ‖x‖ ≤ γ * τ := by
    rw [inv_mul_le_iff₀ hγ]
  split_ifs with h1 h2 h2
  · rw [smul_inv_smul₀ hγ.ne']
  · exact absurd (hle_iff.2 h1) h2
  · exact absurd (hle_iff.1 h2) h1
  · have hgt : γ * τ < ‖x‖ := not_le.1 h1
    have hx_pos : 0 < ‖x‖ := lt_trans (mul_pos hγ hτ) hgt
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [hγ.ne', hx_pos.ne']

/-- When `‖x‖ ≤ τ`, the clipping residual `‖clip τ x - x‖` vanishes. -/
theorem norm_clip_sub_eq_zero {τ : ℝ} {x : E} (hx : ‖x‖ ≤ τ) : ‖clip τ x - x‖ = 0 := by
  rw [clip_of_norm_le hx, sub_self, norm_zero]

/-- When `0 ≤ τ` and `τ ≤ ‖x‖`, the clipping residual has norm `‖clip τ x - x‖ = ‖x‖ - τ`. -/
theorem norm_clip_sub_eq_sub {τ : ℝ} (hτ : 0 ≤ τ) {x : E} (hx : τ ≤ ‖x‖) :
    ‖clip τ x - x‖ = ‖x‖ - τ := by
  rcases hx.eq_or_lt with rfl | hlt
  · rw [norm_clip_sub_eq_zero le_rfl, sub_self]
  · rw [clip_of_lt_norm hlt]
    have hx_pos : 0 < ‖x‖ := hτ.trans_lt hlt
    have hsub : (τ / ‖x‖) • x - x = (τ / ‖x‖ - 1) • x := by
      rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonpos (sub_nonpos.2 ((div_le_one hx_pos).2 hlt.le)),
      neg_sub, one_sub_div hx_pos.ne', div_mul_cancel₀ _ hx_pos.ne']

/-- For `0 ≤ τ`, the clipping residual has norm `max 0 (‖x‖ - τ)`. -/
theorem norm_clip_sub_eq_max {τ : ℝ} (hτ : 0 ≤ τ) (x : E) :
    ‖clip τ x - x‖ = max 0 (‖x‖ - τ) := by
  rcases le_total ‖x‖ τ with hx | hx
  · rw [norm_clip_sub_eq_zero hx, max_eq_left (sub_nonpos.2 hx)]
  · rw [norm_clip_sub_eq_sub hτ hx, max_eq_right (sub_nonneg.2 hx)]

/-- When `τ > 0` and `τ ≤ ‖x‖`, `‖clip τ x - x‖ ^ 2 = (1 - τ / ‖x‖) ^ 2 * ‖x‖ ^ 2`. -/
theorem norm_clip_sub_sq_eq_mul {τ : ℝ} (hτ : 0 < τ) {x : E} (hx : τ ≤ ‖x‖) :
    ‖clip τ x - x‖ ^ 2 = (1 - τ / ‖x‖) ^ 2 * ‖x‖ ^ 2 := by
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hτ hx
  rw [norm_clip_sub_eq_sub hτ.le hx, ← mul_pow, sub_mul, one_mul, div_mul_cancel₀ _ hx_pos.ne']

end NormedSpaceClip

section ClipFactorDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Guarded clipping multiplier `η(u) = min {1, τ / ‖u‖}` (evaluating to `1` at `u = 0`). -/
def clipFactor (τ : ℝ) (u : E) : ℝ :=
  if ‖u‖ ≤ τ then 1 else τ / ‖u‖

/-- Unfolding formula for `clipFactor`. -/
theorem clipFactor_def (τ : ℝ) (u : E) :
    clipFactor τ u = if ‖u‖ ≤ τ then 1 else τ / ‖u‖ := rfl

/-- When `‖u‖ ≤ τ`, `clipFactor τ u = 1`. -/
theorem clipFactor_of_norm_le {τ : ℝ} {u : E} (hu : ‖u‖ ≤ τ) : clipFactor τ u = 1 :=
  ite_eq_left_iff.2 fun h ↦ absurd hu h

/-- When `τ < ‖u‖`, `clipFactor τ u = τ / ‖u‖`. -/
theorem clipFactor_of_lt_norm {τ : ℝ} {u : E} (hu : τ < ‖u‖) :
    clipFactor τ u = τ / ‖u‖ :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hu)

/-- For `0 < τ`, `0 < clipFactor τ u`. -/
theorem clipFactor_pos {τ : ℝ} (hτ : 0 < τ) (u : E) : 0 < clipFactor τ u := by
  rw [clipFactor_def]
  split_ifs with h
  · exact zero_lt_one
  · exact div_pos hτ (lt_of_lt_of_le hτ (le_of_not_ge h))

/-- For `0 ≤ τ`, `clipFactor τ u ≤ 1`. -/
theorem clipFactor_le_one {τ : ℝ} (hτ : 0 ≤ τ) (u : E) : clipFactor τ u ≤ 1 := by
  rw [clipFactor_def]
  split_ifs with h
  · exact le_rfl
  · exact (div_le_one (lt_of_le_of_lt hτ (not_le.1 h))).2 (not_le.1 h).le

/-- Antitonicity of `clipFactor τ`: if `‖u‖ ≤ B`, then `clipFactor τ B ≤ clipFactor τ u` for
`0 ≤ τ`. -/
theorem clipFactor_le_clipFactor {τ B : ℝ} (hτ : 0 ≤ τ) {u : E}
    (huB : ‖u‖ ≤ B) : (if B ≤ τ then 1 else τ / B) ≤ clipFactor τ u := by
  rw [clipFactor_def]
  split_ifs with hBτ huτ huτ
  · exact le_rfl
  · exact absurd (huB.trans hBτ) huτ
  · exact (div_le_one (lt_of_le_of_lt hτ (not_le.1 hBτ))).2 (not_le.1 hBτ).le
  · exact div_le_div_of_nonneg_left hτ (lt_of_le_of_lt hτ (not_le.1 huτ)) huB

end ClipFactorDefs

section ClipFactorAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex-combination representation `clip τ u = clipFactor τ u • u`. -/
theorem clip_eq_clipFactor_smul (τ : ℝ) (u : E) : clip τ u = clipFactor τ u • u := by
  rw [clip_def, clipFactor_def]
  split_ifs <;> simp

/-- Error identity `u - clip τ u = (1 - clipFactor τ u) • u`. -/
theorem sub_clip_eq_one_sub_clipFactor_smul (τ : ℝ) (u : E) :
    u - clip τ u = (1 - clipFactor τ u) • u := by
  rw [clip_eq_clipFactor_smul, sub_smul, one_smul]

/-- Squared clipping residual `‖u - clip τ u‖ ^ 2 = (1 - clipFactor τ u) ^ 2 * ‖u‖ ^ 2` for
`0 ≤ τ`. -/
theorem norm_sub_clip_sq_eq {τ : ℝ} (hτ : 0 ≤ τ) (u : E) :
    ‖u - clip τ u‖ ^ 2 = (1 - clipFactor τ u) ^ 2 * ‖u‖ ^ 2 := by
  rw [sub_clip_eq_one_sub_clipFactor_smul, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.2 (clipFactor_le_one hτ u)), mul_pow]

end ClipFactorAlgebra

end ClippingOperator

/-! ### Divergence of distributed `Clip-GD` without error feedback -/

section ClipGDDivergence

/-- Distributed `Clip-GD` without error feedback:
`x_{k+1} = x_k - γ • ((n : ℝ)⁻¹ • ∑ i : Fin n, clip τ (gradient (f i) x_k))`. -/
def clipGDIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
      let x := clipGDIter f γ τ x₀ k
      x - γ • ((n : ℝ)⁻¹ • ∑ i : Fin n, clip τ (gradient (f i) x))

/-- Unfolding formula for `clipGDIter` at `0`. -/
@[simp, grind =]
theorem clipGDIter_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E) :
    clipGDIter f γ τ x₀ 0 = x₀ := rfl

/-- Unfolding formula for `clipGDIter` at `k + 1`. -/
@[simp, grind =]
theorem clipGDIter_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E) (k : ℕ) :
    clipGDIter f γ τ x₀ (k + 1) =
      let x := clipGDIter f γ τ x₀ k
      x - γ • ((n : ℝ)⁻¹ • ∑ i : Fin n, clip τ (gradient (f i) x)) := rfl

private lemma hasLipschitzGrad_const_mul_half_sq {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad c (fun x : ℝ ↦ c / 2 * x ^ 2) (fun x : ℝ ↦ c * x) := by
  refine ⟨hc, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasDerivAt (fun y : ℝ ↦ c / 2 * y ^ 2) (c * x) x := by
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      simpa [show c / 2 * (2 * x) = c * x by ring] using hpow.const_mul (c / 2)
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [mul_comm]
  · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc, Real.norm_eq_abs]

private lemma hasLipschitzGrad_neg_const_mul_half_sq {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad c (fun x : ℝ ↦ -(c / 2) * x ^ 2) (fun x : ℝ ↦ -(c * x)) := by
  have h := (hasLipschitzGrad_const_mul_half_sq hc).neg
  have hf_eq : -(fun x : ℝ ↦ c / 2 * x ^ 2) = fun x : ℝ ↦ -(c / 2) * x ^ 2 := by
    ext x; simp
  have hg_eq : -(fun x : ℝ ↦ c * x) = fun x : ℝ ↦ -(c * x) := rfl
  rwa [hf_eq, hg_eq] at h

/-- **Counterexample to distributed `Clip-GD` convergence (`n > 1`)**: for any
`β > α ≥ τ > 0` and `x₀ ≥ τ / α`, on `ℝ` with `n = 2` clients `f₀ x = (β / 2) x^2` and
`f₁ x = -(α / 2) x^2`, `f = (f₀ + f₁)/2` is `((β - α) / 2)`-smooth (hence `(β - α)`-smooth)
and lower bounded by `0`, yet `Clip-GD` remains stationary at `x₀` for all stepsizes `γ` and
all iterations `k`, with arbitrarily large objective value `f x₀ = ((β - α) / 4) x₀^2` and
gradient norm `‖∇ f x₀‖ = ((β - α) / 2) x₀`. -/
theorem clipGD_divergence_example {α β τ x₀ : ℝ} (hτ : 0 < τ) (hα : τ ≤ α) (hβ : α < β)
    (hx₀ : τ / α ≤ x₀) :
    let f₀ : ℝ → ℝ := fun x ↦ β / 2 * x ^ 2
    let f₁ : ℝ → ℝ := fun x ↦ -(α / 2) * x ^ 2
    let f : ℝ → ℝ := fun x ↦ (2 : ℝ)⁻¹ * (f₀ x + f₁ x)
    TauCeti.HasLipschitzGrad β f₀ (gradient f₀) ∧
      TauCeti.HasLipschitzGrad α f₁ (gradient f₁) ∧
      TauCeti.HasLipschitzGrad (β - α) f (gradient f) ∧
      (∀ x : ℝ, 0 ≤ f x) ∧
      (∀ (γ : ℝ) (k : ℕ), clipGDIter ![f₀, f₁] γ τ x₀ k = x₀) ∧
      f x₀ = (β - α) / 4 * x₀ ^ 2 ∧
      ‖gradient f x₀‖ = (β - α) / 2 * x₀ := by
  intro f₀ f₁ f
  have hα_pos : 0 < α := hτ.trans_le hα
  have hβ_pos : 0 < β := hα_pos.trans hβ
  have hf₀_raw := hasLipschitzGrad_const_mul_half_sq hβ_pos.le
  have hf₁_raw := hasLipschitzGrad_neg_const_mul_half_sq hα_pos.le
  have hf_eq : f = fun x : ℝ ↦ ((β - α) / 2) / 2 * x ^ 2 := by
    ext x
    dsimp only [f, f₀, f₁]
    ring
  have hf_half :
      TauCeti.HasLipschitzGrad ((β - α) / 2) f (fun x : ℝ ↦ ((β - α) / 2) * x) := by
    rw [hf_eq]
    exact hasLipschitzGrad_const_mul_half_sq (div_nonneg (sub_pos.2 hβ).le zero_le_two)
  have hf₀ : TauCeti.HasLipschitzGrad β f₀ (gradient f₀) := by
    have hg : gradient f₀ = fun x : ℝ ↦ β * x := funext (HasLipschitzGrad.gradient_eq hf₀_raw)
    rw [hg]
    exact hf₀_raw
  have hf₁ : TauCeti.HasLipschitzGrad α f₁ (gradient f₁) := by
    have hg : gradient f₁ = fun x : ℝ ↦ -(α * x) := funext (HasLipschitzGrad.gradient_eq hf₁_raw)
    rw [hg]
    exact hf₁_raw
  have hf : TauCeti.HasLipschitzGrad (β - α) f (gradient f) := by
    have hg : gradient f = fun x : ℝ ↦ ((β - α) / 2) * x :=
      funext (HasLipschitzGrad.gradient_eq hf_half)
    rw [hg]
    exact hf_half.mono (half_le_self (sub_pos.2 hβ).le)
  have hx₀_pos : 0 < x₀ := (div_pos hτ hα_pos).trans_le hx₀
  have hclip_sum : ∑ i : Fin 2, clip τ (gradient (![f₀, f₁] i) x₀) = 0 := by
    rw [Fin.sum_univ_two]
    have hg0 : gradient f₀ x₀ = β * x₀ := HasLipschitzGrad.gradient_eq hf₀_raw x₀
    have hg1 : gradient f₁ x₀ = -(α * x₀) := HasLipschitzGrad.gradient_eq hf₁_raw x₀
    have hτ_le_αx : τ ≤ α * x₀ := (div_le_iff₀' hα_pos).1 hx₀
    have hlt0 : τ < ‖gradient f₀ x₀‖ := by
      rw [hg0, Real.norm_of_nonneg (mul_pos hβ_pos hx₀_pos).le]
      nlinarith
    have hle1 : τ ≤ ‖gradient f₁ x₀‖ := by
      rw [hg1, norm_neg, Real.norm_of_nonneg (mul_pos hα_pos hx₀_pos).le]
      exact hτ_le_αx
    have hc0 : clip τ (gradient f₀ x₀) = τ := by
      rw [clip_of_lt_norm hlt0, hg0, Real.norm_of_nonneg (mul_pos hβ_pos hx₀_pos).le,
        smul_eq_mul, div_mul_cancel₀ _ (mul_pos hβ_pos hx₀_pos).ne']
    have hc1 : clip τ (gradient f₁ x₀) = -τ := by
      rcases hle1.eq_or_lt with heq1 | hlt1
      · rw [clip_of_norm_le heq1.symm.le, hg1]
        rw [hg1, norm_neg, Real.norm_of_nonneg (mul_pos hα_pos hx₀_pos).le] at heq1
        linarith
      · rw [clip_of_lt_norm hlt1, hg1, norm_neg,
          Real.norm_of_nonneg (mul_pos hα_pos hx₀_pos).le, smul_eq_mul]
        have hne : α * x₀ ≠ 0 := (mul_pos hα_pos hx₀_pos).ne'
        field_simp [hne]
    simp [hc0, hc1]
  refine ⟨hf₀, hf₁, hf, fun x ↦ ?_, fun γ k ↦ ?_, ?_, ?_⟩
  · rw [hf_eq]
    exact mul_nonneg (div_nonneg (div_nonneg (sub_pos.2 hβ).le zero_le_two) zero_le_two)
      (sq_nonneg x)
  · induction k with
    | zero => rfl
    | succ k ih => simp [clipGDIter_succ, ih, hclip_sum]
  · rw [hf_eq]; ring
  · rw [HasLipschitzGrad.gradient_eq hf_half x₀,
      Real.norm_of_nonneg (mul_pos (div_pos (sub_pos.2 hβ) two_pos) hx₀_pos).le]

end ClipGDDivergence

/-! ### `Clip21-Avg`: error feedback for distributed average estimation -/

section Clip21Avg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Per-worker `Clip21-Avg` iterate sequence `v_k^i` (0-indexed:
`v_0^i = v_{-1}^i + clip τ (a^i - v_{-1}^i)`). -/
def clip21AvgWorker (τ : ℝ) (a vInit : E) : ℕ → E
  | 0 => vInit + clip τ (a - vInit)
  | k + 1 =>
      let vPrev := clip21AvgWorker τ a vInit k
      vPrev + clip τ (a - vPrev)

/-- Unfolding formula for `clip21AvgWorker` at `0`. -/
@[simp, grind =]
theorem clip21AvgWorker_zero (τ : ℝ) (a vInit : E) :
    clip21AvgWorker τ a vInit 0 = vInit + clip τ (a - vInit) := rfl

/-- Unfolding formula for `clip21AvgWorker` at `k + 1`. -/
@[simp, grind =]
theorem clip21AvgWorker_succ (τ : ℝ) (a vInit : E) (k : ℕ) :
    clip21AvgWorker τ a vInit (k + 1) =
      let vPrev := clip21AvgWorker τ a vInit k
      vPrev + clip τ (a - vPrev) := rfl

/-- Distributed `Clip21-Avg` average estimator `v_k = (n : ℝ)⁻¹ • ∑ i : Fin n, v_k^i`. -/
def clip21Avg {n : ℕ} (τ : ℝ) (a vInit : Fin n → E) (k : ℕ) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, clip21AvgWorker τ (a i) (vInit i) k

/-- Unfolding formula for `clip21Avg`. -/
theorem clip21Avg_def {n : ℕ} (τ : ℝ) (a vInit : Fin n → E) (k : ℕ) :
    clip21Avg τ a vInit k = (n : ℝ)⁻¹ • ∑ i : Fin n, clip21AvgWorker τ (a i) (vInit i) k := rfl

private lemma norm_sub_add_clip_le {τ : ℝ} (hτ : 0 ≤ τ) (a v : E) :
    ‖v + clip τ (a - v) - a‖ ≤ max 0 (‖v - a‖ - τ) := by
  have hsub : v + clip τ (a - v) - a = clip τ (a - v) - (a - v) := by module
  rw [hsub, norm_clip_sub_eq_max hτ, norm_sub_rev a v]

/-- Per-worker error bound for `Clip21-Avg`:
`‖v_k^i - a^i‖ ≤ max 0 (‖v_{-1}^i - a^i‖ - (k + 1) τ)` for all `k ≥ 0`. -/
theorem norm_clip21AvgWorker_sub_le {τ : ℝ} (hτ : 0 ≤ τ) (a vInit : E) (k : ℕ) :
    ‖clip21AvgWorker τ a vInit k - a‖ ≤ max 0 (‖vInit - a‖ - ((k + 1 : ℕ) : ℝ) * τ) := by
  induction k with
  | zero =>
      simpa using norm_sub_add_clip_le hτ a vInit
  | succ k ih =>
      set vPrev := clip21AvgWorker τ a vInit k
      have hstep : ‖clip21AvgWorker τ a vInit (k + 1) - a‖ ≤ max 0 (‖vPrev - a‖ - τ) := by
        rw [clip21AvgWorker_succ]
        exact norm_sub_add_clip_le hτ a vPrev
      refine hstep.trans ?_
      rcases le_max_iff.1 ih with h0 | hk
      · rw [max_eq_left (by linarith)]
        exact le_max_left _ _
      · refine max_le_max_left 0 ?_
        have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith

/-- Single-step exact convergence of `Clip21-Avg` when `‖v_{-1}^i - a^i‖ ≤ τ`. -/
theorem clip21AvgWorker_eq_of_norm_le {τ : ℝ} {a vInit : E} (h : ‖vInit - a‖ ≤ τ) :
    clip21AvgWorker τ a vInit 0 = a := by
  rw [norm_sub_rev] at h
  rw [clip21AvgWorker_zero, clip_of_norm_le h, add_sub_cancel]

/-- Finite-time exact convergence of `Clip21-Avg` for `k ≥ Nat.ceil (‖v_{-1}^i - a^i‖ / τ - 1)`
when `τ > 0`. -/
theorem clip21AvgWorker_eq_of_ceil_le {τ : ℝ} (hτ : 0 < τ) {a vInit : E} {k : ℕ}
    (hk : Nat.ceil (‖vInit - a‖ / τ - 1) ≤ k) :
    clip21AvgWorker τ a vInit k = a := by
  have hle : ‖vInit - a‖ ≤ ((k + 1 : ℕ) : ℝ) * τ := by
    have hkR : ‖vInit - a‖ / τ - 1 ≤ (k : ℝ) := Nat.ceil_le.1 hk
    rw [div_sub_one hτ.ne', div_le_iff₀ hτ] at hkR
    push_cast
    linarith
  have hnorm := norm_clip21AvgWorker_sub_le hτ.le a vInit k
  rw [max_eq_left (sub_nonpos.2 hle)] at hnorm
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hnorm)

/-- Convergence bound for the `Clip21-Avg` average estimator `v_k` toward
`a = (n : ℝ)⁻¹ • ∑ i : Fin n, a^i` (`n > 0`). -/
theorem norm_clip21Avg_sub_le {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 ≤ τ)
    (a vInit : Fin n → E) (k : ℕ) :
    ‖clip21Avg τ a vInit k - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, max 0 (‖vInit i - a i‖ - ((k + 1 : ℕ) : ℝ) * τ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [clip21Avg_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn_pos.le)
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ norm_clip21AvgWorker_sub_le hτ (a i) (vInit i) k)

/-- Single-step exact convergence of `Clip21-Avg` when `‖v_{-1}^i - a^i‖ ≤ τ` for all `i`. -/
theorem clip21Avg_eq_of_norm_le {n : ℕ} {τ : ℝ} {a vInit : Fin n → E}
    (h : ∀ i : Fin n, ‖vInit i - a i‖ ≤ τ) :
    clip21Avg τ a vInit 0 = (n : ℝ)⁻¹ • ∑ i : Fin n, a i := by
  rw [clip21Avg_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ clip21AvgWorker_eq_of_norm_le (h i)

/-- Finite-time exact convergence of `Clip21-Avg` when `k ≥ Nat.ceil (‖v_{-1}^i - a^i‖ / τ - 1)`
for all `i`. -/
theorem clip21Avg_eq_of_forall_ceil_le {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {a vInit : Fin n → E} {k : ℕ} (hk : ∀ i : Fin n, Nat.ceil (‖vInit i - a i‖ / τ - 1) ≤ k) :
    clip21Avg τ a vInit k = (n : ℝ)⁻¹ • ∑ i : Fin n, a i := by
  rw [clip21Avg_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ clip21AvgWorker_eq_of_ceil_le hτ (hk i)

end Clip21Avg

/-! ### Auxiliary inequalities, descent lemma, and stepsize bounds -/

section AuxiliaryLemmas

section NormedGroupAux

variable {E : Type*} [NormedAddCommGroup E]

/-- **Young's squared norm inequality:** for any `θ > 0`,
`‖x + y‖ ^ 2 ≤ (1 + θ) * ‖x‖ ^ 2 + (1 + θ⁻¹) * ‖y‖ ^ 2`. -/
theorem norm_add_sq_le_young {θ : ℝ} (hθ : 0 < θ) (x y : E) :
    ‖x + y‖ ^ 2 ≤ (1 + θ) * ‖x‖ ^ 2 + (1 + θ⁻¹) * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have h2 : 2 * ‖x‖ * ‖y‖ ≤ θ * ‖x‖ ^ 2 + θ⁻¹ * ‖y‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt θ * ‖x‖ - (Real.sqrt θ)⁻¹ * ‖y‖) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt θ * (Real.sqrt θ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.2 hθ).ne'
    have hsq_eq : (Real.sqrt θ * ‖x‖ - (Real.sqrt θ)⁻¹ * ‖y‖) ^ 2 =
        θ * ‖x‖ ^ 2 - 2 * ‖x‖ * ‖y‖ + θ⁻¹ * ‖y‖ ^ 2 := by
      calc (Real.sqrt θ * ‖x‖ - (Real.sqrt θ)⁻¹ * ‖y‖) ^ 2
          = (Real.sqrt θ) ^ 2 * ‖x‖ ^ 2 -
              2 * (Real.sqrt θ * (Real.sqrt θ)⁻¹) * ‖x‖ * ‖y‖ +
              ((Real.sqrt θ) ^ 2)⁻¹ * ‖y‖ ^ 2 := by ring
        _ = θ * ‖x‖ ^ 2 - 2 * ‖x‖ * ‖y‖ + θ⁻¹ * ‖y‖ ^ 2 := by
            rw [Real.sq_sqrt hθ.le, hmul, mul_one]
    linarith
  linarith [show (‖x‖ + ‖y‖) ^ 2 = ‖x‖ ^ 2 + 2 * ‖x‖ * ‖y‖ + ‖y‖ ^ 2 by ring,
    show (1 + θ) * ‖x‖ ^ 2 + (1 + θ⁻¹) * ‖y‖ ^ 2 =
      ‖x‖ ^ 2 + (θ * ‖x‖ ^ 2 + θ⁻¹ * ‖y‖ ^ 2) + ‖y‖ ^ 2 by ring]

/-- Average of squared norms dominates the squared norm of the average:
`‖(n : ℝ)⁻¹ • ∑ i : Fin n, u i‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2` for `n > 0`. -/
theorem norm_avg_sq_le_avg_norm_sq [NormedSpace ℝ E] {n : ℕ} (hn : 0 < n) (u : Fin n → E) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, u i‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), mul_pow]
  have hsum : ‖∑ i : Fin n, u i‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖u i‖ ^ 2 := by
    have h1 : ‖∑ i : Fin n, u i‖ ^ 2 ≤ (∑ i : Fin n, ‖u i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have h2 : (∑ i : Fin n, ‖u i‖) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖u i‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun i ↦ ‖u i‖)
    exact h1.trans h2
  calc ((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n, u i‖ ^ 2
      ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖u i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2 := by
        field_simp [hn_pos.ne']

end NormedGroupAux

section SmoothnessAndDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient self-bounding inequality: for `L`-smooth `f` bounded below by `fLow`,
`‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - fLow)`. -/
theorem norm_grad_sq_le_two_mul_sub {L fLow : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fLow ≤ f y) (x : E) :
    ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - fLow) :=
  HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hf hlow x

/-- Counterexample showing that reversing the inner-product sign to `⟪gradient f y, y - x⟫` in
`f x ≤ f y + ⟪gradient f y, y - x⟫ + L / 2 * ‖x - y‖ ^ 2` fails for smooth functions (witnessed on
`f x = x ^ 2 / 2` with `L = 1`, `x = 2`, `y = 1`). The valid upper bound with `⟪gradient f y,
x - y⟫` is `TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq`. -/
theorem not_apply_le_add_inner_rev_add_div_norm_sq :
    ∃ (f : ℝ → ℝ) (L x y : ℝ),
      TauCeti.HasLipschitzGrad L f (gradient f) ∧
      ¬ (f x ≤ f y + ⟪gradient f y, y - x⟫ + L / 2 * ‖x - y‖ ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ (1 : ℝ) / 2 * t ^ 2
  have hf_raw := hasLipschitzGrad_const_mul_half_sq zero_le_one
  have hf_eq : (fun t : ℝ ↦ (1 : ℝ) / 2 * t ^ 2) = f := rfl
  rw [hf_eq] at hf_raw
  have hf : TauCeti.HasLipschitzGrad 1 f (gradient f) := by
    have hg : gradient f = fun t : ℝ ↦ 1 * t := funext (HasLipschitzGrad.gradient_eq hf_raw)
    rw [hg]
    exact hf_raw
  refine ⟨f, 1, 2, 1, hf, ?_⟩
  rw [HasLipschitzGrad.gradient_eq hf_raw 1]
  simp only [f]
  norm_num

/-- **Inexact gradient descent inequality:** for `L`-smooth `f` and
`xNext = x - γ • v` with `γ > 0`,
`f xNext ≤ f x - (γ / 2) * ‖gradient f x‖ ^ 2 - (1 / (2 * γ) - L / 2) * ‖xNext - x‖ ^ 2 +
(γ / 2) * ‖gradient f x - v‖ ^ 2`. -/
theorem descent_inexact_step {L γ : ℝ} (hγ : 0 < γ) {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (x v : E) :
    let xNext := x - γ • v
    f xNext ≤ f x - γ / 2 * ‖gradient f x‖ ^ 2 -
      (1 / (2 * γ) - L / 2) * ‖xNext - x‖ ^ 2 + γ / 2 * ‖gradient f x - v‖ ^ 2 := by
  intro xNext
  have hin := HasLipschitzGrad.apply_sub_smul_le_inexact hf x v γ
  have hdx : ‖xNext - x‖ ^ 2 = γ ^ 2 * ‖v‖ ^ 2 := by
    have hsub : xNext - x = -(γ • v) := by dsimp only [xNext]; module
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  have hcoef : (1 / (2 * γ) - L / 2) * (γ ^ 2 * ‖v‖ ^ 2) =
      γ / 2 * (1 - L * γ) * ‖v‖ ^ 2 := by
    field_simp [hγ.ne']
  rw [hdx, hcoef, norm_sub_rev (gradient f x) v]
  exact hin

end SmoothnessAndDescent

section StepsizeAlgebra

/-- **Quadratic stepsize bound:** if `L > 0`, `β₁ ≥ 0`, `β₂ ≥ 0`
with `β₁ + β₂ > 0`, and `0 < γ ≤ 2 / (L * (β₁ + √(β₁ ^ 2 + 4 * β₂)))`, then
`1 / γ - β₁ * L - γ * β₂ * L ^ 2 ≥ 0`. -/
theorem stepsize_quadratic_bound {L β₁ β₂ γ : ℝ} (hL : 0 < L) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hsum : 0 < β₁ + β₂) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 2 / (L * (β₁ + Real.sqrt (β₁ ^ 2 + 4 * β₂)))) :
    0 ≤ 1 / γ - β₁ * L - γ * β₂ * L ^ 2 := by
  set S : ℝ := Real.sqrt (β₁ ^ 2 + 4 * β₂)
  have hS_sq : S ^ 2 = β₁ ^ 2 + 4 * β₂ := Real.sq_sqrt (by positivity)
  have hden_pos : 0 < β₁ + S := by
    rcases lt_or_eq_of_le hβ₁ with h1 | rfl
    · exact add_pos_of_pos_of_nonneg h1 (Real.sqrt_nonneg _)
    · have h2 : 0 < β₂ := by linarith
      have hS_pos : 0 < S := Real.sqrt_pos.2 (by positivity)
      linarith
  set θ : ℝ := (γ * L)⁻¹
  have hθ_pos : 0 < θ := inv_pos.2 (mul_pos hγ_pos hL)
  have hθ_ge : (β₁ + S) / 2 ≤ θ := by
    rw [div_le_iff₀ two_pos]
    have hmul : γ * (L * (β₁ + S)) ≤ 2 := (le_div_iff₀ (mul_pos hL hden_pos)).1 hγ_le
    dsimp only [θ]
    rw [← div_eq_inv_mul, le_div_iff₀' (mul_pos hγ_pos hL)]
    linarith
  have hquad : 0 ≤ θ ^ 2 - β₁ * θ - β₂ := by
    have hfac : θ ^ 2 - β₁ * θ - β₂ = (θ - (β₁ + S) / 2) * (θ - (β₁ - S) / 2) := by
      calc θ ^ 2 - β₁ * θ - β₂
          = θ ^ 2 - β₁ * θ + (β₁ ^ 2 - S ^ 2) / 4 := by linarith [hS_sq]
        _ = (θ - (β₁ + S) / 2) * (θ - (β₁ - S) / 2) := by ring
    have hge2 : (β₁ - S) / 2 ≤ θ := by
      have : (β₁ - S) / 2 ≤ (β₁ + S) / 2 := by linarith [Real.sqrt_nonneg (β₁ ^ 2 + 4 * β₂)]
      exact this.trans hθ_ge
    rw [hfac]
    exact mul_nonneg (sub_nonneg.2 hθ_ge) (sub_nonneg.2 hge2)
  have hγ_eq : γ = (θ * L)⁻¹ := by
    dsimp only [θ]
    field_simp [hγ_pos.ne', hL.ne']
  have hrew : 1 / γ - β₁ * L - γ * β₂ * L ^ 2 = L * (θ ^ 2 - β₁ * θ - β₂) / θ := by
    rw [hγ_eq]
    field_simp [hL.ne', hθ_pos.ne']
  rw [hrew]
  exact div_nonneg (mul_nonneg hL.le hquad) hθ_pos.le

/-- **Radical-linear stepsize bound:** if
`c₁ > 0, c₂ ≥ 0, c₃ > 0, F₀ ≥ 0, G₀ ≥ 0, τ > 0, L > 0` with `F₀ + C * G₀ > 0` where
`C = 4 * c₂ * c₃ * τ / (c₁ ^ 2 * L)`, and
`0 ≤ γ ≤ 4 * c₃ ^ 2 * τ ^ 2 / (c₁ ^ 2 * L ^ 2 * (√F₀ + √(F₀ + C * G₀)) ^ 2)`,
then `c₁ * L * √(γ * F₀) + c₂ * L * G₀ * γ ≤ c₃ * τ`. -/
theorem stepsize_sqrt_linear_bound {c₁ c₂ c₃ F₀ G₀ τ L γ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃) (hF₀ : 0 ≤ F₀) (hG₀ : 0 ≤ G₀)
    (hτ : 0 < τ) (hL : 0 < L)
    (hpos : 0 < F₀ + 4 * c₂ * c₃ * τ / (c₁ ^ 2 * L) * G₀)
    (hγ_nonneg : 0 ≤ γ)
    (hγ_le : γ ≤ 4 * c₃ ^ 2 * τ ^ 2 /
      (c₁ ^ 2 * L ^ 2 * (Real.sqrt F₀ + Real.sqrt (F₀ +
        4 * c₂ * c₃ * τ / (c₁ ^ 2 * L) * G₀)) ^ 2)) :
    c₁ * L * Real.sqrt (γ * F₀) + c₂ * L * G₀ * γ ≤ c₃ * τ := by
  rcases eq_or_lt_of_le hγ_nonneg with rfl | hγ_pos
  · simp [mul_nonneg hc₃.le hτ.le]
  · set C : ℝ := 4 * c₂ * c₃ * τ / (c₁ ^ 2 * L)
    set β₁ : ℝ := c₁ * Real.sqrt F₀ / (c₃ * τ)
    set β₂ : ℝ := c₂ * G₀ / (c₃ * τ * L)
    have hβ₁_nn : 0 ≤ β₁ := by positivity
    have hβ₂_nn : 0 ≤ β₂ := by positivity
    have hsum_pos : 0 < β₁ + β₂ := by
      rcases lt_or_eq_of_le hF₀ with hF_pos | rfl
      · exact add_pos_of_pos_of_nonneg (by positivity) hβ₂_nn
      · rw [zero_add] at hpos
        have hC_pos : 0 < C := pos_of_mul_pos_left hpos hG₀
        have hc₂_pos : 0 < c₂ := by
          by_contra hc₂_le
          have hc₂_eq : c₂ = 0 := le_antisymm (not_lt.1 hc₂_le) hc₂
          simp [C, hc₂_eq] at hC_pos
        have hG₀_pos : 0 < G₀ := pos_of_mul_pos_right hpos hC_pos.le
        exact add_pos_of_nonneg_of_pos hβ₁_nn (div_pos (mul_pos hc₂_pos hG₀_pos) (by positivity))
    have hsqrt_γ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ_pos
    have hden_eq : β₁ + Real.sqrt (β₁ ^ 2 + 4 * β₂) =
        c₁ * (Real.sqrt F₀ + Real.sqrt (F₀ + C * G₀)) / (c₃ * τ) := by
      have hinside : β₁ ^ 2 + 4 * β₂ = c₁ ^ 2 * (F₀ + C * G₀) / (c₃ * τ) ^ 2 := by
        dsimp only [β₁, β₂, C]
        have hsqF : Real.sqrt F₀ ^ 2 = F₀ := Real.sq_sqrt hF₀
        field_simp [hc₁.ne', hc₃.ne', hτ.ne', hL.ne']
        rw [hsqF]
        ring
      rw [hinside, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg c₁),
        Real.sqrt_sq hc₁.le, Real.sqrt_sq (mul_pos hc₃ hτ).le]
      dsimp only [β₁]
      ring
    have hsqrt_γ_le : Real.sqrt γ ≤ 2 / (L * (β₁ + Real.sqrt (β₁ ^ 2 + 4 * β₂))) := by
      have hden2_pos : 0 < c₁ * L * (Real.sqrt F₀ + Real.sqrt (F₀ + C * G₀)) := by
        have h2_pos : 0 < Real.sqrt (F₀ + C * G₀) := Real.sqrt_pos.2 hpos
        have hsum_s : 0 < Real.sqrt F₀ + Real.sqrt (F₀ + C * G₀) := by
          linarith [Real.sqrt_nonneg F₀]
        exact mul_pos (mul_pos hc₁ hL) hsum_s
      have hrw : 2 / (L * (β₁ + Real.sqrt (β₁ ^ 2 + 4 * β₂))) =
          2 * c₃ * τ / (c₁ * L * (Real.sqrt F₀ + Real.sqrt (F₀ + C * G₀))) := by
        rw [hden_eq]
        field_simp [hc₁.ne', hc₃.ne', hτ.ne', hL.ne']
      rw [hrw, Real.sqrt_le_left (div_nonneg (by positivity) hden2_pos.le), div_pow]
      convert hγ_le using 1
      ring
    have hquad := stepsize_quadratic_bound hL hβ₁_nn hβ₂_nn hsum_pos hsqrt_γ_pos hsqrt_γ_le
    have hmul := mul_nonneg hquad (mul_pos (mul_pos hc₃ hτ) hsqrt_γ_pos).le
    have hsq_g : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ_nonneg
    have hsq_prod : Real.sqrt (γ * F₀) = Real.sqrt γ * Real.sqrt F₀ :=
      Real.sqrt_mul hγ_nonneg F₀
    rw [hsq_prod]
    dsimp only [β₁, β₂] at hmul
    have hrew : (1 / Real.sqrt γ - c₁ * Real.sqrt F₀ / (c₃ * τ) * L -
          Real.sqrt γ * (c₂ * G₀ / (c₃ * τ * L)) * L ^ 2) *
        (c₃ * τ * Real.sqrt γ) =
        c₃ * τ - (c₁ * L * (Real.sqrt γ * Real.sqrt F₀) +
          c₂ * L * G₀ * (Real.sqrt γ * Real.sqrt γ)) := by
      field_simp [hsqrt_γ_pos.ne', hc₃.ne', hτ.ne', hL.ne']
      ring
    rw [hrew, hsq_g] at hmul
    linarith

end StepsizeAlgebra

/-! ### Uniform discrete expectation helper -/

section UniformExpectation

/-- Uniform probability mass function on `Fin K` for `K > 0`. -/
def uniformFinPMF (K : ℕ) (hK : 0 < K) : PMF (Fin K) :=
  PMF.ofFintype (fun _ : Fin K ↦ (K : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hK.ne') (ENNReal.natCast_ne_top K)])

/-- Evaluation of `uniformFinPMF K hK`. -/
@[simp]
theorem uniformFinPMF_apply {K : ℕ} (hK : 0 < K) (k : Fin K) :
    uniformFinPMF K hK k = (K : ℝ≥0∞)⁻¹ := rfl

/-- Expectation over `uniformFinPMF K hK` equals the empirical average `(K : ℝ)⁻¹ * ∑ k, h k`. -/
theorem integral_uniformFinPMF {K : ℕ} (hK : 0 < K) (h : Fin K → ℝ) :
    ∫ k : Fin K, h k ∂(uniformFinPMF K hK).toMeasure = (K : ℝ)⁻¹ * ∑ k : Fin K, h k := by
  rw [PMF.integral_eq_sum]
  simp only [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← Finset.mul_sum]

end UniformExpectation

end AuxiliaryLemmas

end Papers.arxiv_2305_18929

end
