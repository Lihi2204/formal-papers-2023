module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Garg, Neeraj Misra, "Isotonic
   Regression Estimators For Simultaneous Estimation of Order Restricted Location/Scale
   Parameters of a Bivariate Distribution: A Unified Study", arXiv:2301.00690,
   https://arxiv.org/abs/2301.00690. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.00690/README.md.
-/

public import Papers.arxiv_2301_00690.Preliminaries

import Mathlib.Analysis.Convex.Slope

/-!
# General Inadmissibility of Order-Violating Estimators

Formalization of Section 3 of Garg and Misra (`arXiv:2301.00690`, `Paper5.tex`), generalizing
Katz (1963) to weighted sums of strictly convex bowl-shaped component losses:

- **Ordered parameter spaces and loss function** (`\eqref{eq:3.1}`, `Assumption D1`):
  `orderedParamSpace`, `posOrderedParamSpace`, `weightedCompLoss`, and `IsBowlLoss`.
- **Mixed (isotonic regression) estimators**: `mixedPoint` and `mixedEstimator`.
- **Pointwise loss dominance** (`Lemma 3.1 (a), (b), (c)`): `weightedCompLoss_mixedPoint_lt_of_lt`,
  `weightedCompLoss_mixedPoint_lt_of_le`, and `weightedCompLoss_mixedPoint_strictMono`.
- **Risk dominance and inadmissibility** (`Theorem 3.1 (a), (b)`):
  `strictlyDominatesOn_mixedEstimator`, `strictlyDominatesOn_mixedEstimator_mono`, and
  `not_isAdmissibleEstimator_of_prob_gt`.
- **Properties and scale-invariant variant** (`Remark 3.1 (a), (b), (c)`):
  `mixedEstimator_one`, `mixedEstimator_eq_min_max`, `mixedEstimator_order_violation_iff`,
  `scaleRelLoss`, `scaleRelLoss_counterexample`, `scaleRelLoss_mixedPoint_lt_of_eq`, and
  `scaleRelLoss_mixedPoint_lt_of_le_fst`.

## Main declarations

- `Papers.«arxiv-2301.00690».orderedParamSpace`, `Papers.«arxiv-2301.00690».posOrderedParamSpace`
- `Papers.«arxiv-2301.00690».IsBowlLoss`, `Papers.«arxiv-2301.00690».weightedCompLoss`
- `Papers.«arxiv-2301.00690».mixedPoint`, `Papers.«arxiv-2301.00690».mixedEstimator`
- `Papers.«arxiv-2301.00690».weightedCompLoss_mixedPoint_lt_of_lt`,
  `Papers.«arxiv-2301.00690».weightedCompLoss_mixedPoint_lt_of_le`,
  `Papers.«arxiv-2301.00690».weightedCompLoss_mixedPoint_strictMono`
- `Papers.«arxiv-2301.00690».strictlyDominatesOn_mixedEstimator`,
  `Papers.«arxiv-2301.00690».strictlyDominatesOn_mixedEstimator_mono`,
  `Papers.«arxiv-2301.00690».not_isAdmissibleEstimator_of_prob_gt`
- `Papers.«arxiv-2301.00690».mixedEstimator_one`,
  `Papers.«arxiv-2301.00690».mixedEstimator_eq_min_max`,
  `Papers.«arxiv-2301.00690».mixedEstimator_order_violation_iff`,
  `Papers.«arxiv-2301.00690».scaleRelLoss`,
  `Papers.«arxiv-2301.00690».scaleRelLoss_counterexample`,
  `Papers.«arxiv-2301.00690».scaleRelLoss_mixedPoint_lt_of_eq`,
  `Papers.«arxiv-2301.00690».scaleRelLoss_mixedPoint_lt_of_le_fst`

## Source correspondence

- `\eqref{eq:3.1}` and `Assumption D1` (`Paper5.tex:135-140`): `orderedParamSpace`,
  `weightedCompLoss`, `IsBowlLoss`.
- `Lemma 3.1 (a), (b), (c)` (`Paper5.tex:154-188`, `\eqref{eq:3.2}`):
  `weightedCompLoss_mixedPoint_lt_of_lt`, `weightedCompLoss_mixedPoint_lt_of_le`,
  `weightedCompLoss_mixedPoint_strictMono`.
- `Theorem 3.1 (a), (b)` (`Paper5.tex:194-218`): `strictlyDominatesOn_mixedEstimator`,
  `strictlyDominatesOn_mixedEstimator_mono`, `not_isAdmissibleEstimator_of_prob_gt`.
- `Remark 3.1 (a), (b), (c)` (`Paper5.tex:225-237`): `mixedEstimator_one`,
  `mixedEstimator_eq_min_max`, `mixedEstimator_order_violation_iff`, `scaleRelLoss`,
  `scaleRelLoss_counterexample`, `scaleRelLoss_mixedPoint_lt_of_eq`,
  `scaleRelLoss_mixedPoint_lt_of_le_fst`.

## Formalization notes

- `Remark 3.1 (c)` (`Paper5.tex:232-236`): the unguarded claim that Lemma 3.1 and Theorem 3.1
  hold for the scale-invariant relative loss `p₁ W(a₁/θ₁ - 1) + p₂ W(a₂/θ₂ - 1)` whenever
  `0 < θ₁ ≤ θ₂` and `δ₁ > δ₂ > 0` fails when `δ₁ < θ₁ < θ₂` (`scaleRelLoss_counterexample`);
  the sharp positive bounds hold when `θ₁ = θ₂` (`scaleRelLoss_mixedPoint_lt_of_eq`) or when
  `θ₁ ≤ δ₂` (`scaleRelLoss_mixedPoint_lt_of_le_fst`).
-/

@[expose] public section

namespace Papers.arxiv_2301_00690

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-! ### Ordered Parameter Spaces, Bowl Loss, and Mixed Estimators -/

section Definitions

/-- The order-restricted bivariate parameter space `Θ₀ = {(θ₁, θ₂) ∈ ℝ² : θ₁ ≤ θ₂}`. -/
def orderedParamSpace : Set (ℝ × ℝ) := {θ | θ.1 ≤ θ.2}

/-- The positive order-restricted bivariate parameter space
`Θ₀⁺ = {(θ₁, θ₂) ∈ (0, ∞)² : θ₁ ≤ θ₂}`. -/
def posOrderedParamSpace : Set (ℝ × ℝ) := {θ | 0 < θ.1 ∧ θ.1 ≤ θ.2}

/-- **Assumption D1**: `W : ℝ → [0, ∞)` is nonnegative, strictly convex on `ℝ`, vanishes at `0`,
strictly decreasing on `(-∞, 0]`, and strictly increasing on `[0, ∞)`. -/
structure IsBowlLoss (W : ℝ → ℝ) : Prop where
  nonneg : ∀ t : ℝ, 0 ≤ W t
  strictConvex : StrictConvexOn ℝ univ W
  zero : W 0 = 0
  strictAnti_Iic : StrictAntiOn W (Iic 0)
  strictMono_Ici : StrictMonoOn W (Ici 0)

/-- The weighted sum of component losses (`\eqref{eq:3.1}`):
`L(θ, a) = p₁ W(a₁ - θ₁) + p₂ W(a₂ - θ₂)`. -/
def weightedCompLoss (p₁ p₂ : ℝ) (W : ℝ → ℝ) (θ a : ℝ × ℝ) : ℝ :=
  p₁ * W (a.1 - θ.1) + p₂ * W (a.2 - θ.2)

/-- Mixed point `δ_α = (δ_{1,α}, δ_{2,α})` associated with an order-violating estimate
`d = (δ₁, δ₂)`:
`δ_{1,α} = α δ₁ + (1 - α) δ₂`,
`δ_{2,α} = (p₁ / p₂)(1 - α) δ₁ + (1 - (p₁ / p₂)(1 - α)) δ₂`. -/
noncomputable def mixedPoint (p₁ p₂ α : ℝ) (d : ℝ × ℝ) : ℝ × ℝ :=
  (α * d.1 + (1 - α) * d.2,
    (p₁ / p₂) * (1 - α) * d.1 + (1 - (p₁ / p₂) * (1 - α)) * d.2)

/-- Mixed (isotonic regression) estimator `δ_α^M` based on `δ = (δ₁, δ₂)`: leaves `δ(x)`
unchanged when `δ₁(x) ≤ δ₂(x)`, and replaces `δ(x)` by `mixedPoint p₁ p₂ α (δ x)` when
`δ₁(x) > δ₂(x)`. -/
noncomputable def mixedEstimator (p₁ p₂ α : ℝ) (δ : (ℝ × ℝ) → (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ × ℝ :=
  if (δ x).1 ≤ (δ x).2 then δ x else mixedPoint p₁ p₂ α (δ x)

lemma weightedCompLoss_nonneg {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    {W : ℝ → ℝ} (hW : IsBowlLoss W) (θ a : ℝ × ℝ) :
    0 ≤ weightedCompLoss p₁ p₂ W θ a :=
  add_nonneg (mul_nonneg hp₁ (hW.nonneg _)) (mul_nonneg hp₂ (hW.nonneg _))

lemma weightedCompLoss_mixedEstimator_of_le (p₁ p₂ α : ℝ) (W : ℝ → ℝ)
    (δ : (ℝ × ℝ) → (ℝ × ℝ)) (θ x : ℝ × ℝ) (h : (δ x).1 ≤ (δ x).2) :
    weightedCompLoss p₁ p₂ W θ (mixedEstimator p₁ p₂ α δ x) =
      weightedCompLoss p₁ p₂ W θ (δ x) := by
  simp [mixedEstimator, h]

lemma weightedCompLoss_mixedEstimator_of_gt (p₁ p₂ α : ℝ) (W : ℝ → ℝ)
    (δ : (ℝ × ℝ) → (ℝ × ℝ)) (θ x : ℝ × ℝ) (h : (δ x).2 < (δ x).1) :
    weightedCompLoss p₁ p₂ W θ (mixedEstimator p₁ p₂ α δ x) =
      weightedCompLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α (δ x)) := by
  simp [mixedEstimator, not_le.2 h]

end Definitions

/-! ### Lemma 3.1: Pointwise Loss Dominance for Order-Violating Estimates -/

section Lemma31

/-- Secant slope strict monotonicity (`\eqref{eq:3.2}`): for a strictly convex function `W` on `ℝ`,
`(W x₂ - W x₁) / (x₂ - x₁) < (W y₂ - W y₁) / (y₂ - y₁)` whenever `x₁ ≤ y₁`, `x₂ ≤ y₂`,
`x₁ < x₂`, `y₁ < y₂`, and at least one of `x₁ < y₁`, `x₂ < y₂` holds. -/
private lemma strictConvexOn_secant_lt {W : ℝ → ℝ} (hW : StrictConvexOn ℝ univ W)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁y₁ : x₁ ≤ y₁) (hx₂y₂ : x₂ ≤ y₂)
    (hx₁₂ : x₁ < x₂) (hy₁₂ : y₁ < y₂) (hstrict : x₁ < y₁ ∨ x₂ < y₂) :
    (W x₂ - W x₁) / (x₂ - x₁) < (W y₂ - W y₁) / (y₂ - y₁) := by
  have h_left : (W x₂ - W x₁) / (x₂ - x₁) ≤ (W y₂ - W x₁) / (y₂ - x₁) := by
    rcases hx₂y₂.eq_or_lt with rfl | h2
    · exact le_rfl
    · have hadj := hW.slope_strict_mono_adjacent (mem_univ x₁) (mem_univ y₂) hx₁₂ h2
      set s₁ := (W x₂ - W x₁) / (x₂ - x₁)
      set s₂ := (W y₂ - W x₂) / (y₂ - x₂)
      have hs1 : W x₂ - W x₁ = s₁ * (x₂ - x₁) := (div_mul_cancel₀ _ (sub_ne_zero.2 hx₁₂.ne')).symm
      have hs2 : W y₂ - W x₂ = s₂ * (y₂ - x₂) := (div_mul_cancel₀ _ (sub_ne_zero.2 h2.ne')).symm
      rw [le_div_iff₀ (sub_pos.2 (hx₁₂.trans h2))]
      nlinarith [sub_pos.2 hx₁₂, sub_pos.2 h2]
  have h_right : (W y₂ - W x₁) / (y₂ - x₁) ≤ (W y₂ - W y₁) / (y₂ - y₁) := by
    rcases hx₁y₁.eq_or_lt with rfl | h1
    · exact le_rfl
    · have hadj := hW.slope_strict_mono_adjacent (mem_univ x₁) (mem_univ y₂) h1 hy₁₂
      set s₁ := (W y₁ - W x₁) / (y₁ - x₁)
      set s₂ := (W y₂ - W y₁) / (y₂ - y₁)
      have hs1 : W y₁ - W x₁ = s₁ * (y₁ - x₁) := (div_mul_cancel₀ _ (sub_ne_zero.2 h1.ne')).symm
      have hs2 : W y₂ - W y₁ = s₂ * (y₂ - y₁) := (div_mul_cancel₀ _ (sub_ne_zero.2 hy₁₂.ne')).symm
      rw [div_le_iff₀ (sub_pos.2 (h1.trans hy₁₂))]
      nlinarith [sub_pos.2 h1, sub_pos.2 hy₁₂]
  rcases hstrict with h1 | h2
  · have hadj := hW.slope_strict_mono_adjacent (mem_univ x₁) (mem_univ y₂) h1 hy₁₂
    set s₁ := (W y₁ - W x₁) / (y₁ - x₁)
    set s₂ := (W y₂ - W y₁) / (y₂ - y₁)
    have hs1 : W y₁ - W x₁ = s₁ * (y₁ - x₁) := (div_mul_cancel₀ _ (sub_ne_zero.2 h1.ne')).symm
    have hs2 : W y₂ - W y₁ = s₂ * (y₂ - y₁) := (div_mul_cancel₀ _ (sub_ne_zero.2 hy₁₂.ne')).symm
    have hlt_r : (W y₂ - W x₁) / (y₂ - x₁) < (W y₂ - W y₁) / (y₂ - y₁) := by
      rw [div_lt_iff₀ (sub_pos.2 (h1.trans hy₁₂))]
      nlinarith [sub_pos.2 h1, sub_pos.2 hy₁₂]
    exact h_left.trans_lt hlt_r
  · have hadj := hW.slope_strict_mono_adjacent (mem_univ x₁) (mem_univ y₂) hx₁₂ h2
    set s₁ := (W x₂ - W x₁) / (x₂ - x₁)
    set s₂ := (W y₂ - W x₂) / (y₂ - x₂)
    have hs1 : W x₂ - W x₁ = s₁ * (x₂ - x₁) := (div_mul_cancel₀ _ (sub_ne_zero.2 hx₁₂.ne')).symm
    have hs2 : W y₂ - W x₂ = s₂ * (y₂ - x₂) := (div_mul_cancel₀ _ (sub_ne_zero.2 h2.ne')).symm
    have hlt_l : (W x₂ - W x₁) / (x₂ - x₁) < (W y₂ - W x₁) / (y₂ - x₁) := by
      rw [lt_div_iff₀ (sub_pos.2 (hx₁₂.trans h2))]
      nlinarith [sub_pos.2 hx₁₂, sub_pos.2 h2]
    exact hlt_l.trans_le h_right

private lemma weightedCompLoss_mixedPoint_lt_of_coeff {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hcoeff : (p₁ / p₂) * (1 - α) ≤ 1)
    {W : ℝ → ℝ} (hW : IsBowlLoss W) {d : ℝ × ℝ} (hd : d.2 < d.1)
    {θ : ℝ × ℝ} (hθ_le : θ.1 ≤ θ.2)
    (hstrict0 : α = 0 → θ.1 < θ.2)
    (hstrict1 : (p₁ / p₂) * (1 - α) = 1 → θ.1 < θ.2) :
    weightedCompLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α d) < weightedCompLoss p₁ p₂ W θ d := by
  have hΔ : 0 < d.1 - d.2 := sub_pos.2 hd
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  set x₁ : ℝ := d.2 - θ.2
  set x₂ : ℝ := (p₁ / p₂) * (1 - α) * d.1 + (1 - (p₁ / p₂) * (1 - α)) * d.2 - θ.2
  set y₁ : ℝ := α * d.1 + (1 - α) * d.2 - θ.1
  set y₂ : ℝ := d.1 - θ.1
  have hx₂_sub : x₂ - x₁ = (p₁ / p₂) * (1 - α) * (d.1 - d.2) := by
    dsimp [x₁, x₂]
    ring
  have hy₂_sub : y₂ - y₁ = (1 - α) * (d.1 - d.2) := by
    dsimp [y₁, y₂]
    ring
  have hx₁₂ : x₁ < x₂ := by
    rw [← sub_pos, hx₂_sub]
    positivity
  have hy₁₂ : y₁ < y₂ := by
    rw [← sub_pos, hy₂_sub]
    positivity
  have hx₁y₁ : x₁ < y₁ := by
    have h_eq : y₁ - x₁ = (θ.2 - θ.1) + α * (d.1 - d.2) := by
      dsimp [x₁, y₁]
      ring
    rw [← sub_pos, h_eq]
    rcases hα0.eq_or_lt with rfl | hα_pos
    · have hθ_lt := hstrict0 rfl
      linarith
    · have : 0 < α * (d.1 - d.2) := mul_pos hα_pos hΔ
      linarith
  have hx₂y₂ : x₂ < y₂ := by
    have h_eq : y₂ - x₂ = (θ.2 - θ.1) + (1 - (p₁ / p₂) * (1 - α)) * (d.1 - d.2) := by
      dsimp [x₂, y₂]
      ring
    rw [← sub_pos, h_eq]
    rcases hcoeff.eq_or_lt with heq | hlt
    · have hθ_lt := hstrict1 heq
      rw [heq]
      linarith
    · have : 0 < (1 - (p₁ / p₂) * (1 - α)) * (d.1 - d.2) := mul_pos (sub_pos.2 hlt) hΔ
      linarith
  have hsl := strictConvexOn_secant_lt hW.strictConvex hx₁y₁.le hx₂y₂.le hx₁₂ hy₁₂ (Or.inl hx₁y₁)
  have hdiff : weightedCompLoss p₁ p₂ W θ d - weightedCompLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α d) =
      p₁ * (1 - α) * (d.1 - d.2) *
        ((W y₂ - W y₁) / (y₂ - y₁) - (W x₂ - W x₁) / (x₂ - x₁)) := by
    dsimp [weightedCompLoss, mixedPoint, x₁, x₂, y₁, y₂]
    rw [hx₂_sub, hy₂_sub]
    field_simp [hp₁.ne', hp₂.ne', h1α.ne', hΔ.ne']
    ring
  have hpos : 0 < weightedCompLoss p₁ p₂ W θ d -
      weightedCompLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α d) := by
    rw [hdiff]
    exact mul_pos (by positivity) (sub_pos.2 hsl)
  linarith

/-- **Lemma 3.1 (b)**: Under Assumption D1, if `δ₁ > δ₂` and `max {0, (p₁ - p₂) / p₁} ≤ α < 1`,
then `L(θ, δ_α) < L(θ, δ)` for all `θ ∈ Θ₀` with `θ₁ < θ₂`. -/
theorem weightedCompLoss_mixedPoint_lt_of_lt {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hα0 : 0 ≤ α) (hαp : (p₁ - p₂) / p₁ ≤ α) (hα1 : α < 1)
    {W : ℝ → ℝ} (hW : IsBowlLoss W) {d : ℝ × ℝ} (hd : d.2 < d.1)
    {θ : ℝ × ℝ} (hθ : θ.1 < θ.2) :
    weightedCompLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α d) < weightedCompLoss p₁ p₂ W θ d := by
  have hcoeff : (p₁ / p₂) * (1 - α) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hp₂]
    have h1 : p₁ - p₂ ≤ α * p₁ := (div_le_iff₀ hp₁).1 hαp
    linarith
  exact weightedCompLoss_mixedPoint_lt_of_coeff hp₁ hp₂ hα0 hα1 hcoeff hW hd hθ.le
    (fun _ ↦ hθ) (fun _ ↦ hθ)

/-- **Lemma 3.1 (a)**: Under Assumption D1, if `δ₁ > δ₂` and `max {0, (p₁ - p₂) / p₁} < α < 1`,
then `L(θ, δ_α) < L(θ, δ)` for all `θ ∈ Θ₀`. -/
theorem weightedCompLoss_mixedPoint_lt_of_le {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hα0 : 0 < α) (hαp : (p₁ - p₂) / p₁ < α) (hα1 : α < 1)
    {W : ℝ → ℝ} (hW : IsBowlLoss W) {d : ℝ × ℝ} (hd : d.2 < d.1)
    {θ : ℝ × ℝ} (hθ : θ ∈ orderedParamSpace) :
    weightedCompLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α d) < weightedCompLoss p₁ p₂ W θ d := by
  have hcoeff : (p₁ / p₂) * (1 - α) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hp₂]
    have h1 : p₁ - p₂ < α * p₁ := (div_lt_iff₀ hp₁).1 hαp
    linarith
  exact weightedCompLoss_mixedPoint_lt_of_coeff hp₁ hp₂ hα0.le hα1 hcoeff.le hW hd hθ
    (fun h0 ↦ absurd h0 hα0.ne') (fun heq ↦ absurd heq hcoeff.ne)

/-- **Lemma 3.1 (c)**: Under Assumption D1 (without requiring differentiability of `W`), if
`δ₁ > δ₂` and `p₁ / (p₁ + p₂) ≤ α₁ < α₂`, then `L(θ, δ_{α₁}) < L(θ, δ_{α₂})` for all
`θ ∈ Θ₀`. -/
theorem weightedCompLoss_mixedPoint_strictMono {p₁ p₂ α₁ α₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hα₁ : p₁ / (p₁ + p₂) ≤ α₁) (hα₁₂ : α₁ < α₂)
    {W : ℝ → ℝ} (hW : IsBowlLoss W) {d : ℝ × ℝ} (hd : d.2 < d.1)
    {θ : ℝ × ℝ} (hθ : θ ∈ orderedParamSpace) :
    weightedCompLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α₁ d) <
      weightedCompLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α₂ d) := by
  have hΔ : 0 < d.1 - d.2 := sub_pos.2 hd
  have hη : 0 < α₂ - α₁ := sub_pos.2 hα₁₂
  set z₁ : ℝ := (p₁ / p₂) * (1 - α₁) * d.1 + (1 - (p₁ / p₂) * (1 - α₁)) * d.2 - θ.2
  set z₂ : ℝ := (p₁ / p₂) * (1 - α₂) * d.1 + (1 - (p₁ / p₂) * (1 - α₂)) * d.2 - θ.2
  set y₁ : ℝ := α₁ * d.1 + (1 - α₁) * d.2 - θ.1
  set y₂ : ℝ := α₂ * d.1 + (1 - α₂) * d.2 - θ.1
  have hz_sub : z₁ - z₂ = (p₁ / p₂) * (α₂ - α₁) * (d.1 - d.2) := by
    dsimp [z₁, z₂]
    ring
  have hy_sub : y₂ - y₁ = (α₂ - α₁) * (d.1 - d.2) := by
    dsimp [y₁, y₂]
    ring
  have hz₂₁ : z₂ < z₁ := by
    rw [← sub_pos, hz_sub]
    positivity
  have hy₁₂ : y₁ < y₂ := by
    rw [← sub_pos, hy_sub]
    positivity
  have hθ_le : θ.1 ≤ θ.2 := hθ
  have hp12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  have hα_rel : p₁ ≤ (p₁ + p₂) * α₁ := by
    have h1 := (div_le_iff₀ hp12).1 hα₁
    linarith
  have hz₁y₁ : z₁ ≤ y₁ := by
    have h_eq : y₁ - z₁ = (θ.2 - θ.1) + ((p₁ + p₂) * α₁ - p₁) / p₂ * (d.1 - d.2) := by
      dsimp [y₁, z₁]
      field_simp [hp₂.ne']
      ring
    rw [← sub_nonneg, h_eq]
    have h1 : 0 ≤ θ.2 - θ.1 := sub_nonneg.2 hθ_le
    have h2 : 0 ≤ ((p₁ + p₂) * α₁ - p₁) / p₂ * (d.1 - d.2) := by
      have : 0 ≤ (p₁ + p₂) * α₁ - p₁ := sub_nonneg.2 hα_rel
      positivity
    linarith
  have hz₁y₂ : z₁ < y₂ := lt_of_le_of_lt hz₁y₁ hy₁₂
  have hsl := strictConvexOn_secant_lt hW.strictConvex (x₁ := z₂) (x₂ := z₁) (y₁ := y₁) (y₂ := y₂)
    ((le_of_lt hz₂₁).trans hz₁y₁) (le_of_lt hz₁y₂) hz₂₁ hy₁₂ (Or.inr hz₁y₂)
  have hdiff : weightedCompLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α₂ d) -
      weightedCompLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α₁ d) =
      p₁ * (α₂ - α₁) * (d.1 - d.2) *
        ((W y₂ - W y₁) / (y₂ - y₁) - (W z₁ - W z₂) / (z₁ - z₂)) := by
    dsimp [weightedCompLoss, mixedPoint, z₁, z₂, y₁, y₂]
    rw [hz_sub, hy_sub]
    field_simp [hp₁.ne', hp₂.ne', hη.ne', hΔ.ne']
    ring
  have hpos : 0 < weightedCompLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α₂ d) -
      weightedCompLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α₁ d) := by
    rw [hdiff]
    exact mul_pos (by positivity) (sub_pos.2 hsl)
  linarith

end Lemma31

/-! ### Theorem 3.1: Risk Dominance and Inadmissibility -/

section Theorem31

private lemma integral_lt_of_ae_le_of_measure_pos {μ : Measure (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ x, f x ≤ g x) {S : Set (ℝ × ℝ)} (_hS : MeasurableSet S)
    (hμS : 0 < μ S) (hlt : ∀ x ∈ S, f x < g x) :
    ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  have hdiff_nonneg : ∀ x, 0 ≤ g x - f x := fun x ↦ sub_nonneg.2 (hle x)
  have hdiff_int : Integrable (fun x ↦ g x - f x) μ := hg.sub hf
  have hdiff_pos : 0 < ∫ x, (g x - f x) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hdiff_nonneg hdiff_int]
    refine lt_of_lt_of_le hμS (measure_mono fun x hx ↦ ?_)
    exact Function.mem_support.2 (sub_pos.2 (hlt x hx)).ne'
  rw [integral_sub hg hf] at hdiff_pos
  linarith

/-- **Theorem 3.1 (a)**: Under Assumption D1, if `P_{θ₀} {x | δ₁(x) > δ₂(x)} > 0` for some
`θ₀ ∈ Θ₀` with `θ₀.1 < θ₀.2`, and `max {0, (p₁ - p₂) / p₁} ≤ α < 1`, then `δ_α^M` strictly
risk-dominates `δ` on `Θ₀`. -/
theorem strictlyDominatesOn_mixedEstimator {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hα0 : 0 ≤ α) (hαp : (p₁ - p₂) / p₁ ≤ α) (hα1 : α < 1)
    {W : ℝ → ℝ} (hW : IsBowlLoss W)
    {P : (ℝ × ℝ) → Measure (ℝ × ℝ)} {δ : (ℝ × ℝ) → (ℝ × ℝ)} (hδ : Measurable δ)
    (hint : ∀ θ ∈ orderedParamSpace,
      Integrable (fun x ↦ weightedCompLoss p₁ p₂ W θ (δ x)) (P θ))
    (hintM : ∀ θ ∈ orderedParamSpace,
      Integrable (fun x ↦ weightedCompLoss p₁ p₂ W θ (mixedEstimator p₁ p₂ α δ x)) (P θ))
    {θ₀ : ℝ × ℝ} (hθ₀_lt : θ₀.1 < θ₀.2)
    (hprob : 0 < P θ₀ {x | (δ x).2 < (δ x).1}) :
    StrictlyDominatesOn orderedParamSpace P (weightedCompLoss p₁ p₂ W)
      (mixedEstimator p₁ p₂ α δ) δ := by
  have h_pt_le : ∀ θ ∈ orderedParamSpace, ∀ x,
      weightedCompLoss p₁ p₂ W θ (mixedEstimator p₁ p₂ α δ x) ≤
        weightedCompLoss p₁ p₂ W θ (δ x) := by
    intro θ hθ x
    have hθ_le : θ.1 ≤ θ.2 := hθ
    by_cases hx : (δ x).1 ≤ (δ x).2
    · rw [weightedCompLoss_mixedEstimator_of_le p₁ p₂ α W δ θ x hx]
    · have hxgt : (δ x).2 < (δ x).1 := not_le.1 hx
      rw [weightedCompLoss_mixedEstimator_of_gt p₁ p₂ α W δ θ x hxgt]
      rcases hθ_le.eq_or_lt with heq | hlt
      · by_cases hα0' : 0 < α
        · by_cases hαp' : (p₁ - p₂) / p₁ < α
          · exact (weightedCompLoss_mixedPoint_lt_of_le hp₁ hp₂ hα0' hαp' hα1 hW hxgt hθ).le
          · have hαp_eq : α = (p₁ - p₂) / p₁ := le_antisymm (not_lt.1 hαp') hαp
            have h1 : mixedPoint p₁ p₂ α (δ x) = ((δ x).2 + ((p₁ - p₂) / p₁) * ((δ x).1 - (δ x).2),
                (δ x).1) := by
              dsimp [mixedPoint]
              rw [hαp_eq]
              ext <;> dsimp only <;> field_simp [hp₁.ne', hp₂.ne'] <;> ring
            dsimp [weightedCompLoss]
            rw [h1, heq]
            have hmid : (δ x).2 ≤ (δ x).2 + ((p₁ - p₂) / p₁) * ((δ x).1 - (δ x).2) := by
              have hnonneg : 0 ≤ (p₁ - p₂) / p₁ := hαp_eq ▸ hα0
              have : 0 ≤ ((p₁ - p₂) / p₁) * ((δ x).1 - (δ x).2) :=
                mul_nonneg hnonneg (sub_nonneg.2 hxgt.le)
              linarith
            have hmid_le : (δ x).2 + ((p₁ - p₂) / p₁) * ((δ x).1 - (δ x).2) ≤ (δ x).1 := by
              have hle1 : (p₁ - p₂) / p₁ ≤ 1 := by
                rw [div_le_one hp₁]
                linarith
              nlinarith [sub_pos.2 hxgt]
            have hy_eq : (δ x).2 + ((p₁ - p₂) / p₁) * ((δ x).1 - (δ x).2) - θ.2 =
                ((p₁ - p₂) / p₁) * ((δ x).1 - θ.2) + (1 - (p₁ - p₂) / p₁) * ((δ x).2 - θ.2) := by
              ring
            have hconv := hW.strictConvex.convexOn.2 (mem_univ ((δ x).1 - θ.2))
              (mem_univ ((δ x).2 - θ.2)) (hαp_eq ▸ hα0)
              (sub_nonneg.2 (by rw [div_le_one hp₁]; linarith)) (add_sub_cancel _ _)
            simp only [smul_eq_mul] at hconv
            rw [← hy_eq] at hconv
            have hmul := mul_le_mul_of_nonneg_left hconv hp₁.le
            have hlin : p₁ * (((p₁ - p₂) / p₁) * W ((δ x).1 - θ.2) +
                (1 - (p₁ - p₂) / p₁) * W ((δ x).2 - θ.2)) =
                p₁ * W ((δ x).1 - θ.2) + p₂ * W ((δ x).2 - θ.2) -
                  p₂ * W ((δ x).1 - θ.2) := by
              have h1' : p₁ * ((p₁ - p₂) / p₁) = p₁ - p₂ := by field_simp [hp₁.ne']
              have h2' : p₁ * (1 - (p₁ - p₂) / p₁) = p₂ := by field_simp [hp₁.ne']; ring
              calc p₁ * (((p₁ - p₂) / p₁) * W ((δ x).1 - θ.2) +
                    (1 - (p₁ - p₂) / p₁) * W ((δ x).2 - θ.2))
                  = (p₁ * ((p₁ - p₂) / p₁)) * W ((δ x).1 - θ.2) +
                      (p₁ * (1 - (p₁ - p₂) / p₁)) * W ((δ x).2 - θ.2) := by ring
                _ = (p₁ - p₂) * W ((δ x).1 - θ.2) + p₂ * W ((δ x).2 - θ.2) := by rw [h1', h2']
                _ = p₁ * W ((δ x).1 - θ.2) + p₂ * W ((δ x).2 - θ.2) -
                      p₂ * W ((δ x).1 - θ.2) := by ring
            have hnonneg2 : 0 ≤ p₂ * W ((δ x).1 - θ.2) :=
              mul_nonneg hp₂.le (hW.nonneg _)
            linarith
        · have hα_eq : α = 0 := le_antisymm (not_lt.1 hα0') hα0
          have hp_le : p₁ ≤ p₂ := by
            have h1 : (p₁ - p₂) / p₁ ≤ 0 := hα_eq ▸ hαp
            have h2 : p₁ - p₂ ≤ 0 * p₁ := (div_le_iff₀ hp₁).1 h1
            linarith
          have h1 : mixedPoint p₁ p₂ α (δ x) =
              ((δ x).2, (p₁ / p₂) * (δ x).1 + (1 - p₁ / p₂) * (δ x).2) := by
            dsimp [mixedPoint]
            rw [hα_eq]
            ext <;> dsimp only <;> ring
          dsimp [weightedCompLoss]
          rw [h1, heq]
          have hconv := hW.strictConvex.convexOn.2 (mem_univ ((δ x).1 - θ.2))
            (mem_univ ((δ x).2 - θ.2)) (div_nonneg hp₁.le hp₂.le)
            (sub_nonneg.2 ((div_le_one hp₂).2 hp_le)) (add_sub_cancel _ _)
          simp only [smul_eq_mul] at hconv
          have hy_eq : (p₁ / p₂) * (δ x).1 + (1 - p₁ / p₂) * (δ x).2 - θ.2 =
              (p₁ / p₂) * ((δ x).1 - θ.2) + (1 - p₁ / p₂) * ((δ x).2 - θ.2) := by ring
          rw [← hy_eq] at hconv
          have hmul := mul_le_mul_of_nonneg_left hconv hp₂.le
          have hlin : p₂ * ((p₁ / p₂) * W ((δ x).1 - θ.2) +
              (1 - p₁ / p₂) * W ((δ x).2 - θ.2)) =
              p₁ * W ((δ x).1 - θ.2) + p₂ * W ((δ x).2 - θ.2) - p₁ * W ((δ x).2 - θ.2) := by
            have h1' : p₂ * (p₁ / p₂) = p₁ := mul_div_cancel₀ p₁ hp₂.ne'
            have h2' : p₂ * (1 - p₁ / p₂) = p₂ - p₁ := by
              rw [mul_sub, mul_one, h1']
            calc p₂ * ((p₁ / p₂) * W ((δ x).1 - θ.2) + (1 - p₁ / p₂) * W ((δ x).2 - θ.2))
                = (p₂ * (p₁ / p₂)) * W ((δ x).1 - θ.2) +
                    (p₂ * (1 - p₁ / p₂)) * W ((δ x).2 - θ.2) := by ring
              _ = p₁ * W ((δ x).1 - θ.2) + (p₂ - p₁) * W ((δ x).2 - θ.2) := by rw [h1', h2']
              _ = p₁ * W ((δ x).1 - θ.2) + p₂ * W ((δ x).2 - θ.2) - p₁ * W ((δ x).2 - θ.2) := by
                  ring
          have hnonneg1 : 0 ≤ p₁ * W ((δ x).2 - θ.2) :=
            mul_nonneg hp₁.le (hW.nonneg _)
          linarith
      · exact (weightedCompLoss_mixedPoint_lt_of_lt hp₁ hp₂ hα0 hαp hα1 hW hxgt hlt).le
  refine ⟨fun θ hθ ↦ integral_mono (hintM θ hθ) (hint θ hθ) (h_pt_le θ hθ),
    ⟨θ₀, hθ₀_lt.le, ?_⟩⟩
  have hS : MeasurableSet {x : ℝ × ℝ | (δ x).2 < (δ x).1} :=
    measurableSet_lt (measurable_snd.comp hδ) (measurable_fst.comp hδ)
  refine integral_lt_of_ae_le_of_measure_pos (hintM θ₀ hθ₀_lt.le) (hint θ₀ hθ₀_lt.le)
    (h_pt_le θ₀ hθ₀_lt.le) hS hprob fun x hx ↦ ?_
  rw [weightedCompLoss_mixedEstimator_of_gt p₁ p₂ α W δ θ₀ x hx]
  exact weightedCompLoss_mixedPoint_lt_of_lt hp₁ hp₂ hα0 hαp hα1 hW hx hθ₀_lt

/-- **Theorem 3.1 (b)**: Under Assumption D1, if `P_{θ₀} {x | δ₁(x) > δ₂(x)} > 0` for some
`θ₀ ∈ Θ₀`, and `p₁ / (p₁ + p₂) ≤ α₁ < α₂`, then `δ_{α₁}^M` strictly risk-dominates
`δ_{α₂}^M` on `Θ₀`. -/
theorem strictlyDominatesOn_mixedEstimator_mono {p₁ p₂ α₁ α₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hα₁ : p₁ / (p₁ + p₂) ≤ α₁) (hα₁₂ : α₁ < α₂)
    {W : ℝ → ℝ} (hW : IsBowlLoss W)
    {P : (ℝ × ℝ) → Measure (ℝ × ℝ)} {δ : (ℝ × ℝ) → (ℝ × ℝ)} (hδ : Measurable δ)
    (hint₁ : ∀ θ ∈ orderedParamSpace,
      Integrable (fun x ↦ weightedCompLoss p₁ p₂ W θ (mixedEstimator p₁ p₂ α₁ δ x)) (P θ))
    (hint₂ : ∀ θ ∈ orderedParamSpace,
      Integrable (fun x ↦ weightedCompLoss p₁ p₂ W θ (mixedEstimator p₁ p₂ α₂ δ x)) (P θ))
    {θ₀ : ℝ × ℝ} (hθ₀ : θ₀ ∈ orderedParamSpace)
    (hprob : 0 < P θ₀ {x | (δ x).2 < (δ x).1}) :
    StrictlyDominatesOn orderedParamSpace P (weightedCompLoss p₁ p₂ W)
      (mixedEstimator p₁ p₂ α₁ δ) (mixedEstimator p₁ p₂ α₂ δ) := by
  have h_pt_le : ∀ θ ∈ orderedParamSpace, ∀ x,
      weightedCompLoss p₁ p₂ W θ (mixedEstimator p₁ p₂ α₁ δ x) ≤
        weightedCompLoss p₁ p₂ W θ (mixedEstimator p₁ p₂ α₂ δ x) := by
    intro θ hθ x
    by_cases hx : (δ x).1 ≤ (δ x).2
    · rw [weightedCompLoss_mixedEstimator_of_le p₁ p₂ α₁ W δ θ x hx,
        weightedCompLoss_mixedEstimator_of_le p₁ p₂ α₂ W δ θ x hx]
    · have hxgt : (δ x).2 < (δ x).1 := not_le.1 hx
      rw [weightedCompLoss_mixedEstimator_of_gt p₁ p₂ α₁ W δ θ x hxgt,
        weightedCompLoss_mixedEstimator_of_gt p₁ p₂ α₂ W δ θ x hxgt]
      exact (weightedCompLoss_mixedPoint_strictMono hp₁ hp₂ hα₁ hα₁₂ hW hxgt hθ).le
  refine ⟨fun θ hθ ↦ integral_mono (hint₁ θ hθ) (hint₂ θ hθ) (h_pt_le θ hθ), ⟨θ₀, hθ₀, ?_⟩⟩
  have hS : MeasurableSet {x : ℝ × ℝ | (δ x).2 < (δ x).1} :=
    measurableSet_lt (measurable_snd.comp hδ) (measurable_fst.comp hδ)
  refine integral_lt_of_ae_le_of_measure_pos (hint₁ θ₀ hθ₀) (hint₂ θ₀ hθ₀)
    (h_pt_le θ₀ hθ₀) hS hprob fun x hx ↦ ?_
  rw [weightedCompLoss_mixedEstimator_of_gt p₁ p₂ α₁ W δ θ₀ x hx,
    weightedCompLoss_mixedEstimator_of_gt p₁ p₂ α₂ W δ θ₀ x hx]
  exact weightedCompLoss_mixedPoint_strictMono hp₁ hp₂ hα₁ hα₁₂ hW hx hθ₀

/-- **Theorem 3.1 (a) in `ProbabilityTheory.IsAdmissibleEstimator` form**: an order-violating
measurable estimator `δ` is not admissible over `Θ₀` in the sense of
`PaperLib.Probability.Decision.Admissibility.Basic`. -/
theorem not_isAdmissibleEstimator_of_prob_gt {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hα0 : 0 ≤ α) (hαp : (p₁ - p₂) / p₁ ≤ α) (hα1 : α < 1)
    {W : ℝ → ℝ} (hW : IsBowlLoss W)
    {K : Kernel {θ : ℝ × ℝ // θ ∈ orderedParamSpace} (ℝ × ℝ)}
    {δ : (ℝ × ℝ) → (ℝ × ℝ)} (hδ : Measurable δ)
    (hδM : Measurable (mixedEstimator p₁ p₂ α δ))
    (hint : ∀ θ : {θ : ℝ × ℝ // θ ∈ orderedParamSpace},
      Integrable (fun x ↦ weightedCompLoss p₁ p₂ W θ.1 (δ x)) (K θ))
    (hintM : ∀ θ : {θ : ℝ × ℝ // θ ∈ orderedParamSpace},
      Integrable (fun x ↦ weightedCompLoss p₁ p₂ W θ.1 (mixedEstimator p₁ p₂ α δ x)) (K θ))
    {θ₀ : ℝ × ℝ} (hθ₀_lt : θ₀.1 < θ₀.2)
    (hprob : 0 < K ⟨θ₀, hθ₀_lt.le⟩ {x | (δ x).2 < (δ x).1}) :
    ¬ IsAdmissibleEstimator
      (fun (θ : {θ : ℝ × ℝ // θ ∈ orderedParamSpace}) (a : ℝ × ℝ) ↦
        ENNReal.ofReal (weightedCompLoss p₁ p₂ W θ.1 a))
      K (Kernel.deterministic δ hδ) := by
  intro hadm
  let P : (ℝ × ℝ) → Measure (ℝ × ℝ) := fun θ ↦
    @dite _ (θ ∈ orderedParamSpace) (Classical.propDecidable _) (fun h ↦ K ⟨θ, h⟩) (fun _ ↦ 0)
  have hP : ∀ θ (hθ : θ ∈ orderedParamSpace), P θ = K ⟨θ, hθ⟩ := fun θ hθ ↦ dite_eq_left hθ
  have hdom := strictlyDominatesOn_mixedEstimator hp₁ hp₂ hα0 hαp hα1 hW
    (P := P) hδ
    (fun θ hθ ↦ by rw [hP θ hθ]; exact hint ⟨θ, hθ⟩)
    (fun θ hθ ↦ by rw [hP θ hθ]; exact hintM ⟨θ, hθ⟩) hθ₀_lt
    (by rw [hP θ₀ hθ₀_lt.le]; exact hprob)
  have hstrict : StrictlyRiskDominates
      (fun (θ : {θ : ℝ × ℝ // θ ∈ orderedParamSpace}) (a : ℝ × ℝ) ↦
        ENNReal.ofReal (weightedCompLoss p₁ p₂ W θ.1 a))
      K (Kernel.deterministic (mixedEstimator p₁ p₂ α δ) hδM) (Kernel.deterministic δ hδ) := by
    refine strictlyRiskDominates_deterministic_of_strictlyDominatesOn
      (fun θ a ↦ weightedCompLoss_nonneg hp₁.le hp₂.le hW θ.1 a)
      (fun θ ↦ ?_) hδM hδ hintM hint
      ⟨fun (θ : {θ : ℝ × ℝ // θ ∈ orderedParamSpace}) _ ↦ by
        have h1 := hdom.1 θ.1 θ.2
        rw [densityRisk_def, densityRisk_def] at h1 ⊢
        rwa [hP θ.1 θ.2] at h1,
        ⟨⟨θ₀, hθ₀_lt.le⟩, mem_univ _, ?_⟩⟩
    · have hW_cont : Continuous W :=
        continuousOn_univ.1 (hW.strictConvex.convexOn.continuousOn isOpen_univ)
      exact ((hW_cont.comp (continuous_fst.sub continuous_const)).const_mul p₁ |>.add
        ((hW_cont.comp (continuous_snd.sub continuous_const)).const_mul p₂)).measurable
    · have hlt0 : densityRisk P (weightedCompLoss p₁ p₂ W) (mixedEstimator p₁ p₂ α δ) θ₀ <
          densityRisk P (weightedCompLoss p₁ p₂ W) δ θ₀ := by
        have hS : MeasurableSet {x : ℝ × ℝ | (δ x).2 < (δ x).1} :=
          measurableSet_lt (measurable_snd.comp hδ) (measurable_fst.comp hδ)
        refine integral_lt_of_ae_le_of_measure_pos
          (by rw [hP θ₀ hθ₀_lt.le]; exact hintM ⟨θ₀, hθ₀_lt.le⟩)
          (by rw [hP θ₀ hθ₀_lt.le]; exact hint ⟨θ₀, hθ₀_lt.le⟩)
          (fun x ↦ ?_) hS (by rw [hP θ₀ hθ₀_lt.le]; exact hprob) (fun x hx ↦ ?_)
        · by_cases hx : (δ x).1 ≤ (δ x).2
          · rw [weightedCompLoss_mixedEstimator_of_le p₁ p₂ α W δ θ₀ x hx]
          · rw [weightedCompLoss_mixedEstimator_of_gt p₁ p₂ α W δ θ₀ x (not_le.1 hx)]
            exact (weightedCompLoss_mixedPoint_lt_of_lt hp₁ hp₂ hα0 hαp hα1 hW
              (not_le.1 hx) hθ₀_lt).le
        · rw [weightedCompLoss_mixedEstimator_of_gt p₁ p₂ α W δ θ₀ x hx]
          exact weightedCompLoss_mixedPoint_lt_of_lt hp₁ hp₂ hα0 hαp hα1 hW hx hθ₀_lt
      rw [densityRisk_def, densityRisk_def] at hlt0 ⊢
      rwa [hP θ₀ hθ₀_lt.le] at hlt0
  exact hadm.not_strictlyRiskDominates hstrict

end Theorem31

/-! ### Remark 3.1: Boundary Cases, Order-Violation Preservation, and Scale Loss -/

section Remark31

/-- **Remark 3.1 (a), first identity**: `δ_1^M = δ`. -/
@[simp]
theorem mixedEstimator_one (p₁ p₂ : ℝ) (δ : (ℝ × ℝ) → (ℝ × ℝ)) :
    mixedEstimator p₁ p₂ 1 δ = δ := by
  ext x <;> dsimp [mixedEstimator, mixedPoint] <;> split_ifs <;> ring

/-- **Remark 3.1 (a), min/max representation**: for `p₁ > 0`, `p₂ > 0`, and `α ≤ 1`,
`δ_{1,α}^M(x) = min {δ₁(x), α δ₁(x) + (1 - α) δ₂(x)}` and
`δ_{2,α}^M(x) = max {δ₂(x), (p₁ / p₂)(1 - α) δ₁(x) + (1 - (p₁ / p₂)(1 - α)) δ₂(x)}`. -/
theorem mixedEstimator_eq_min_max {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hα : α ≤ 1)
    (δ : (ℝ × ℝ) → (ℝ × ℝ)) (x : ℝ × ℝ) :
    mixedEstimator p₁ p₂ α δ x =
      (min (δ x).1 (α * (δ x).1 + (1 - α) * (δ x).2),
        max (δ x).2 ((p₁ / p₂) * (1 - α) * (δ x).1 + (1 - (p₁ / p₂) * (1 - α)) * (δ x).2)) := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα
  have hp_nonneg : 0 ≤ p₁ / p₂ := div_nonneg hp₁.le hp₂.le
  have hcoeff : 0 ≤ (p₁ / p₂) * (1 - α) := mul_nonneg hp_nonneg h1α
  have hid2 : (p₁ / p₂) * (1 - α) * (δ x).1 + (1 - (p₁ / p₂) * (1 - α)) * (δ x).2 - (δ x).2 =
      (p₁ / p₂) * (1 - α) * ((δ x).1 - (δ x).2) := by ring
  dsimp [mixedEstimator, mixedPoint]
  split_ifs with h
  · ext
    · dsimp only
      symm
      exact min_eq_left (by nlinarith)
    · dsimp only
      symm
      refine max_eq_left (sub_nonpos.1 ?_)
      rw [hid2]
      exact mul_nonpos_of_nonneg_of_nonpos hcoeff (sub_nonpos.2 h)
  · have hgt : (δ x).2 < (δ x).1 := not_le.1 h
    ext
    · dsimp only
      symm
      exact min_eq_right (by nlinarith)
    · dsimp only
      symm
      refine max_eq_right (sub_nonneg.1 ?_)
      rw [hid2]
      exact mul_nonneg hcoeff (sub_nonneg.2 hgt.le)

/-- **Remark 3.1 (b)**: For `α > p₁ / (p₁ + p₂)`, `δ_α^M` violates the parameter order at `x`
if and only if `δ` itself violates the parameter order at `x`. -/
theorem mixedEstimator_order_violation_iff {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hα : p₁ / (p₁ + p₂) < α) (δ : (ℝ × ℝ) → (ℝ × ℝ)) (x : ℝ × ℝ) :
    (mixedEstimator p₁ p₂ α δ x).2 < (mixedEstimator p₁ p₂ α δ x).1 ↔ (δ x).2 < (δ x).1 := by
  dsimp [mixedEstimator, mixedPoint]
  split_ifs with h
  · simp
  · have hgt : (δ x).2 < (δ x).1 := not_le.1 h
    simp only [hgt, iff_true]
    have hp12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
    have hα_gt : p₁ < (p₁ + p₂) * α := by
      have h1 := (div_lt_iff₀ hp12).1 hα
      linarith
    have hdiff : α * (δ x).1 + (1 - α) * (δ x).2 -
        ((p₁ / p₂) * (1 - α) * (δ x).1 + (1 - (p₁ / p₂) * (1 - α)) * (δ x).2) =
        ((p₁ + p₂) * α - p₁) / p₂ * ((δ x).1 - (δ x).2) := by
      field_simp [hp₂.ne']
      ring
    rw [← sub_pos, hdiff]
    have h1 : 0 < (p₁ + p₂) * α - p₁ := sub_pos.2 hα_gt
    have h2 : 0 < (δ x).1 - (δ x).2 := sub_pos.2 hgt
    positivity

/-- Scale-invariant componentwise loss function from Remark 3.1 (c):
`L(θ, a) = p₁ W(a₁ / θ₁ - 1) + p₂ W(a₂ / θ₂ - 1)`. -/
noncomputable def scaleRelLoss (p₁ p₂ : ℝ) (W : ℝ → ℝ) (θ a : ℝ × ℝ) : ℝ :=
  p₁ * W (a.1 / θ.1 - 1) + p₂ * W (a.2 / θ.2 - 1)

/-- Quadratic bowl loss `W(t) = t ^ 2` satisfies Assumption D1. -/
theorem isBowlLoss_sq : IsBowlLoss (fun t : ℝ ↦ t ^ 2) where
  nonneg _ := sq_nonneg _
  strictConvex := ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    have hsq : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
    have hpos : 0 < a * b * (x - y) ^ 2 := by positivity
    simp only [smul_eq_mul]
    linarith⟩
  zero := by norm_num
  strictAnti_Iic := fun x hx y hy hxy ↦ by
    have hx0 : x ≤ 0 := hx
    have hy0 : y ≤ 0 := hy
    nlinarith
  strictMono_Ici := fun x hx y hy hxy ↦ by
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    nlinarith

/-- **Counterexample to unguarded Remark 3.1 (c)**: Under quadratic bowl loss `W(t) = t ^ 2` with
`p₁ = p₂ = 1`, `α = 1 / 2`, `θ = (1, 100) ∈ Θ₀⁺`, and `δ = (1 / 2, 1 / 10)` (`δ₁ > δ₂ > 0`),
the mixed point `δ_{1/2} = (3 / 10, 3 / 10)` strictly increases `scaleRelLoss`. -/
theorem scaleRelLoss_counterexample :
    IsBowlLoss (fun t : ℝ ↦ t ^ 2) ∧
      (1 : ℝ) < 100 ∧ (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 / 2 ∧
      scaleRelLoss 1 1 (fun t : ℝ ↦ t ^ 2) (1, 100) (1 / 2, 1 / 10) <
        scaleRelLoss 1 1 (fun t : ℝ ↦ t ^ 2) (1, 100) (mixedPoint 1 1 (1 / 2) (1 / 2, 1 / 10)) := by
  refine ⟨isBowlLoss_sq, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp [scaleRelLoss, mixedPoint]
  norm_num

/-- **Repaired Remark 3.1 (c), equal-scale boundary case**: When `θ₁ = θ₂ > 0`,
`max {0, (p₁ - p₂) / p₁} < α < 1`, and `d₁ > d₂`, `scaleRelLoss` strictly decreases at
`mixedPoint p₁ p₂ α d`. -/
theorem scaleRelLoss_mixedPoint_lt_of_eq {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hα0 : 0 < α) (hαp : (p₁ - p₂) / p₁ < α) (hα1 : α < 1)
    {W : ℝ → ℝ} (hW : IsBowlLoss W) {d : ℝ × ℝ} (hd : d.2 < d.1)
    {t : ℝ} (ht : 0 < t) :
    scaleRelLoss p₁ p₂ W (t, t) (mixedPoint p₁ p₂ α d) <
      scaleRelLoss p₁ p₂ W (t, t) d := by
  have h1 : ∀ a : ℝ × ℝ, scaleRelLoss p₁ p₂ W (t, t) a =
      weightedCompLoss p₁ p₂ W (1, 1) (a.1 / t, a.2 / t) := fun _ ↦ rfl
  rw [h1, h1]
  have hmix : ((mixedPoint p₁ p₂ α d).1 / t, (mixedPoint p₁ p₂ α d).2 / t) =
      mixedPoint p₁ p₂ α (d.1 / t, d.2 / t) := by
    ext <;> dsimp [mixedPoint] <;> ring
  rw [hmix]
  exact weightedCompLoss_mixedPoint_lt_of_le hp₁ hp₂ hα0 hαp hα1 hW
    (div_lt_div_of_pos_right hd ht) (le_rfl : (1 : ℝ) ≤ 1)

/-- **Repaired Remark 3.1 (c), right-branch dominance**: When `0 < θ₁ < θ₂`, `0 < θ₁ ≤ d₂ < d₁`,
and `max {0, (p₁ - p₂) / p₁} ≤ α < 1`, `scaleRelLoss` strictly decreases at
`mixedPoint p₁ p₂ α d`. -/
theorem scaleRelLoss_mixedPoint_lt_of_le_fst {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hα0 : 0 ≤ α) (hαp : (p₁ - p₂) / p₁ ≤ α) (hα1 : α < 1)
    {W : ℝ → ℝ} (hW : IsBowlLoss W) {d : ℝ × ℝ} (hd : d.2 < d.1)
    {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ : θ.1 < θ.2) (hθ₁d₂ : θ.1 ≤ d.2) :
    scaleRelLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α d) < scaleRelLoss p₁ p₂ W θ d := by
  have hd₂ : 0 < d.2 := hθ₁.trans_le hθ₁d₂
  have hθ₁d₁ : θ.1 < d.1 := hθ₁d₂.trans_lt hd
  have hθ₂ : 0 < θ.2 := hθ₁.trans hθ
  have hΔ : 0 < d.1 - d.2 := sub_pos.2 hd
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  set x₁ : ℝ := d.2 / θ.2 - 1
  set x₂ : ℝ := ((p₁ / p₂) * (1 - α) * d.1 + (1 - (p₁ / p₂) * (1 - α)) * d.2) / θ.2 - 1
  set y₁ : ℝ := (α * d.1 + (1 - α) * d.2) / θ.1 - 1
  set y₂ : ℝ := d.1 / θ.1 - 1
  have hx₂_sub : x₂ - x₁ = (p₁ / p₂) * (1 - α) * (d.1 - d.2) / θ.2 := by
    dsimp [x₁, x₂]
    ring
  have hy₂_sub : y₂ - y₁ = (1 - α) * (d.1 - d.2) / θ.1 := by
    dsimp [y₁, y₂]
    ring
  have hx₁₂ : x₁ < x₂ := by
    rw [← sub_pos, hx₂_sub]
    positivity
  have hy₁₂ : y₁ < y₂ := by
    rw [← sub_pos, hy₂_sub]
    positivity
  have h_coeff : (p₁ / p₂) * (1 - α) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hp₂]
    have h1 : p₁ - p₂ ≤ α * p₁ := (div_le_iff₀ hp₁).1 hαp
    linarith
  have hx₁y₁ : x₁ < y₁ := by
    dsimp [x₁, y₁]
    have h_num : d.2 ≤ α * d.1 + (1 - α) * d.2 := by nlinarith
    have h_div1 : d.2 / θ.2 < d.2 / θ.1 := div_lt_div_of_pos_left hd₂ hθ₁ hθ
    have h_div2 : d.2 / θ.1 ≤ (α * d.1 + (1 - α) * d.2) / θ.1 :=
      div_le_div_of_nonneg_right h_num hθ₁.le
    linarith
  have hx₂y₂ : x₂ < y₂ := by
    dsimp [x₂, y₂]
    have h_num : (p₁ / p₂) * (1 - α) * d.1 + (1 - (p₁ / p₂) * (1 - α)) * d.2 ≤ d.1 := by nlinarith
    have h_div1 : ((p₁ / p₂) * (1 - α) * d.1 + (1 - (p₁ / p₂) * (1 - α)) * d.2) / θ.2 ≤
        d.1 / θ.2 := div_le_div_of_nonneg_right h_num hθ₂.le
    have h_div2 : d.1 / θ.2 < d.1 / θ.1 := div_lt_div_of_pos_left (hd₂.trans hd) hθ₁ hθ
    linarith
  have hsl := strictConvexOn_secant_lt hW.strictConvex (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
    hx₁y₁.le hx₂y₂.le hx₁₂ hy₁₂ (Or.inl hx₁y₁)
  have hy₁_nn : 0 ≤ y₁ := by
    have h_num : θ.1 ≤ α * d.1 + (1 - α) * d.2 := by nlinarith
    exact sub_nonneg.2 ((one_le_div hθ₁).2 h_num)
  have hy₂_pos : 0 < y₂ := sub_pos.2 ((one_lt_div hθ₁).2 hθ₁d₁)
  have hslope_y_pos : 0 < (W y₂ - W y₁) / (y₂ - y₁) :=
    div_pos (sub_pos.2 (hW.strictMono_Ici hy₁_nn hy₂_pos.le hy₁₂)) (sub_pos.2 hy₁₂)
  have hinv_lt : 1 / θ.2 < 1 / θ.1 := one_div_lt_one_div_of_lt hθ₁ hθ
  have hdiff : scaleRelLoss p₁ p₂ W θ d - scaleRelLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α d) =
      p₁ * (1 - α) * (d.1 - d.2) *
        ((1 / θ.1) * ((W y₂ - W y₁) / (y₂ - y₁)) -
          (1 / θ.2) * ((W x₂ - W x₁) / (x₂ - x₁))) := by
    dsimp [scaleRelLoss, mixedPoint, x₁, x₂, y₁, y₂]
    rw [hx₂_sub, hy₂_sub]
    field_simp [hp₁.ne', hp₂.ne', h1α.ne', hΔ.ne', hθ₁.ne', hθ₂.ne']
    ring
  have hpos : 0 < scaleRelLoss p₁ p₂ W θ d -
      scaleRelLoss p₁ p₂ W θ (mixedPoint p₁ p₂ α d) := by
    rw [hdiff]
    refine mul_pos (by positivity) ?_
    nlinarith [div_pos (one_pos : (0 : ℝ) < 1) hθ₂]
  linarith

end Remark31

end Papers.arxiv_2301_00690
