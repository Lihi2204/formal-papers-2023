/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharadwaj B V K, Pallav Kumar Baruah,
   "Oscillation criteria for higher order coupled systems", arXiv:2303.02914,
   https://arxiv.org/abs/2303.02914. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02914.Example
public import Papers.arxiv_2303_02914.Necessity
public import Papers.arxiv_2303_02914.Sufficiency

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Main Oscillation Criterion and Concrete Examples

Combines the sufficiency theorem (`Sufficiency.lean`), the Schauder–Avramescu necessity theorem
(`Necessity.lean`), and the concrete evaluations (`Example.lean`) to establish:

* **Theorem 3.2 (`theorem2`, `theorem2_symmetric`)**: the necessary and sufficient integral
  criterion for all bounded proper solutions of system (1.4) to oscillate under two-sided
  sign-power growth bounds and same-parity differential orders (`Even (n₁ + n₂)`).
* **Example 3.3 (`example3_3_case1_oscillating`, `example3_3_case2_oscillating`)**: full
  oscillation conclusions for both second-order coupled systems in Section 3.

## Main declarations

* `Papers.«arxiv-2303.02914».theorem2`: full necessary and sufficient oscillation criterion
  (`k = 1`, Theorem 3.2, `\label{theorem2 for simp osc system}`).
* `Papers.«arxiv-2303.02914».theorem2_symmetric`: symmetric `k ∈ {1, 2}` version of Theorem 3.2.
* `Papers.«arxiv-2303.02914».example3_3_case1_oscillating`: oscillation of all bounded proper
  solutions for $a_1(t) = t^2$, $a_2(t) = t^4$ (Example 3.3, Case 1).
* `Papers.«arxiv-2303.02914».example3_3_case2_oscillating`: oscillation of all bounded proper
  solutions for $a_1(t) = t^2 e^{2t}$, $a_2(t) = e^{-t}$ (Example 3.3, Case 2).
* `Papers.«arxiv-2303.02914».bounded_properSolution_oscillating_witness`: explicit non-vacuity
  witness of a bounded proper oscillating solution for `(n₁, n₂) = (2, 2)` satisfying the standing
  Carathéodory and two-sided sign-power growth conditions.

## Source correspondence

* B. V. K. Bharadwaj and P. K. Baruah, *Oscillation Criteria for Higher Order Coupled Systems*,
  `arXiv:2303.02914v1` (`main.tex`):
  - Theorem 3.2 (`main.tex:420-427`, `\label{theorem2 for simp osc system}`): `theorem2`,
    `theorem2_symmetric`.
  - Example 3.3 (`main.tex:595-615`, `\label{example1 for simp osc system}`):
    `example3_3_case1_oscillating`, `example3_3_case2_oscillating`.

See `README.md#formalization-notes` and `Papers/arxiv-2303.02914/Counterexamples.lean`
(`erratum_theorem1_odd_order_counterexample`, `erratum_theorem1_unbounded_counterexample`) for the
sharp same-parity condition `Even (n₁ + n₂)` and explicit boundedness hypothesis required in
Theorems 3.1 and 3.2.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2303_02914

/-! ### 1. Theorem 3.2: Necessary and Sufficient Oscillation Criterion -/

private lemma iteratedDerivWithin_neg_Ici {k : ℕ} {u : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Ici T) :
    iteratedDerivWithin k (fun r ↦ -u r) (Set.Ici T) t =
      -iteratedDerivWithin k u (Set.Ici T) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr (fun r hr ↦ ih hr) (ih ht)]
    by_cases hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin k u (Set.Ici T)) (Set.Ici T) t
    · have hneg : HasDerivWithinAt (fun r ↦ -iteratedDerivWithin k u (Set.Ici T) r)
          (-derivWithin (iteratedDerivWithin k u (Set.Ici T)) (Set.Ici T) t) (Set.Ici T) t := by
        convert (hdiff.hasDerivWithinAt.const_smul (-1 : ℝ)) using 1
        · ext; simp
        · simp
      exact hneg.derivWithin (uniqueDiffOn_Ici T t ht)
    · have hndiff :
          ¬ DifferentiableWithinAt ℝ (fun r ↦ -iteratedDerivWithin k u (Set.Ici T) r)
              (Set.Ici T) t := by
        intro hneg
        exact hdiff (by simpa using hneg.neg)
      rw [derivWithin_zero_of_not_differentiableWithinAt hdiff,
        derivWithin_zero_of_not_differentiableWithinAt hndiff, neg_zero]

private lemma isProperSolution_unswap {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {T : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h : IsProperSolution n₂ n₁ (fun t y ↦ f₂ t (-y)) (fun t y ↦ -f₁ t y) T y₁ y₂) :
    IsProperSolution n₁ n₂ f₁ f₂ T (fun t ↦ -y₂ t) y₁ := by
  rcases h with ⟨⟨h1, h2⟩, hprop⟩
  refine ⟨⟨?_, h1⟩, fun t ht ↦ ?_⟩
  · rcases h2 with ⟨hn₁, hc₁, hint₁⟩
    refine ⟨hn₁, hc₁.neg, fun a b ha hab ↦ ?_⟩
    rcases hint₁ a b ha hab with ⟨hi, heq⟩
    have hi' : IntervalIntegrable (fun t ↦ f₁ t (y₁ t)) volume a b := by
      convert hi.neg using 1
      ext t; simp
    refine ⟨hi', ?_⟩
    rw [intervalIntegral.integral_neg] at heq
    rw [iteratedDerivWithin_neg_Ici (le_trans ha hab), iteratedDerivWithin_neg_Ici ha]
    linarith
  · obtain ⟨τ, hτ, hpos⟩ := hprop t ht
    exact ⟨τ, hτ, by simpa [abs_neg, add_comm] using hpos⟩

/-- **Theorem 3.2 (`k = 1` case)** of Bharadwaj–Baruah (`arXiv:2303.02914v1`,
`\label{theorem2 for simp osc system}`): under the two-sided sign-power bounds (3.14) with
`1 ≤ M`, same-parity differential orders `n₁, n₂` (`1 ≤ n₁`, `1 ≤ n₂`, `Even (n₁ + n₂)`),
superlinearity `1 < lam₁ * lam₂`, and divergence of the `n₁`-moment integral of `a₁`, every
bounded proper solution of system (1.4) on `[T, ∞)` (`T ≥ 1`) oscillates if and only if
convergence of the `n₂`-moment integral of `a₂` implies divergence of the nested moment integral
(3.5). -/
theorem theorem2
    {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ M : ℝ}
    (hn₁_pos : 1 ≤ n₁) (hn₂_pos : 1 ≤ n₂) (hpar : Even (n₁ + n₂))
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (_hlam : 1 < lam₁ * lam₂) (hM : 1 ≤ M)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (ha₁_loc : LocallyIntegrableOn a₁ (Set.Ici 0))
    (ha₂_loc : LocallyIntegrableOn a₂ (Set.Ici 0))
    (hf₁ : IsCaratheodoryOn f₁ 0) (hf₂ : IsCaratheodoryOn f₂ 0)
    (hbounds : SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M)
    (hdiv₁ : DivergesMomentIntegral n₁ a₁) :
    (∀ T ≥ (1 : ℝ), ∀ x₁ x₂ : ℝ → ℝ,
      IsProperSolution n₁ n₂ f₁ f₂ T x₁ x₂ →
      (∃ B : ℝ, ∀ t ≥ T, |x₁ t| ≤ B ∧ |x₂ t| ≤ B) →
      IsOscillatingOn T x₁ x₂) ↔
    (ConvergesMomentIntegral n₂ a₂ → DivergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁) := by
  refine ⟨fun hall ↦ (theorem2_necessity hn₁_pos hn₂_pos hlam₁ hlam₂ hM
      ha₁_nn ha₂_nn hf₁ hf₂ hbounds hall).1,
    fun himp T hT x₁ x₂ hprop hbdd ↦ ?_⟩
  by_cases hconv₂ : ConvergesMomentIntegral n₂ a₂
  · exact theorem1_k1 (le_trans zero_le_one hT) hpar hlam₁ hlam₂
      ha₁_nn ha₂_nn ha₁_loc ha₂_loc hbounds.toLowerBound hdiv₁
      (Or.inr ⟨hconv₂, himp hconv₂⟩) hprop hbdd
  · exact theorem1_k1 (le_trans zero_le_one hT) hpar hlam₁ hlam₂
      ha₁_nn ha₂_nn ha₁_loc ha₂_loc hbounds.toLowerBound hdiv₁
      (Or.inl (divergesMomentIntegral_iff.mpr hconv₂)) hprop hbdd

/-- **Theorem 3.2 (`k ∈ {1, 2}` symmetric form)** of Bharadwaj–Baruah (`arXiv:2303.02914v1`,
`\label{theorem2 for simp osc system}`): given `k ∈ {1, 2}` such that the `n_k`-moment integral
of `a_k` diverges, every bounded proper solution of system (1.4) on `[T, ∞)` (`T ≥ 1`) oscillates
if and only if convergence of the `n_{3-k}`-moment integral of `a_{3-k}` implies divergence of
the corresponding nested moment integral. -/
theorem theorem2_symmetric
    {k n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ M : ℝ}
    (hk : k = 1 ∨ k = 2)
    (hn₁_pos : 1 ≤ n₁) (hn₂_pos : 1 ≤ n₂) (hpar : Even (n₁ + n₂))
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : 1 < lam₁ * lam₂) (hM : 1 ≤ M)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (ha₁_loc : LocallyIntegrableOn a₁ (Set.Ici 0))
    (ha₂_loc : LocallyIntegrableOn a₂ (Set.Ici 0))
    (hf₁ : IsCaratheodoryOn f₁ 0) (hf₂ : IsCaratheodoryOn f₂ 0)
    (hbounds : SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M)
    (hdiv_k : if k = 1 then DivergesMomentIntegral n₁ a₁ else DivergesMomentIntegral n₂ a₂) :
    (∀ T ≥ (1 : ℝ), ∀ x₁ x₂ : ℝ → ℝ,
      IsProperSolution n₁ n₂ f₁ f₂ T x₁ x₂ →
      (∃ B : ℝ, ∀ t ≥ T, |x₁ t| ≤ B ∧ |x₂ t| ≤ B) →
      IsOscillatingOn T x₁ x₂) ↔
    (if k = 1 then
        (ConvergesMomentIntegral n₂ a₂ → DivergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁)
      else
        (ConvergesMomentIntegral n₁ a₁ → DivergesNestedMomentIntegral n₂ n₁ a₂ a₁ lam₂)) := by
  rcases hk with rfl | rfl
  · simp only [↓reduceIte] at hdiv_k ⊢
    exact theorem2 hn₁_pos hn₂_pos hpar hlam₁ hlam₂ hlam hM
      ha₁_nn ha₂_nn ha₁_loc ha₂_loc hf₁ hf₂ hbounds hdiv_k
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hdiv_k ⊢
    have h_swap := theorem2 hn₂_pos hn₁_pos (add_comm n₂ n₁ ▸ hpar) hlam₂ hlam₁
      (mul_comm lam₁ lam₂ ▸ hlam) hM
      ha₂_nn ha₁_nn ha₂_loc ha₁_loc hf₂.swap_fst hf₁.swap_snd hbounds.swap hdiv_k
    refine ⟨fun hall ↦ h_swap.mp fun T hT y₁ y₂ hprop hbdd ↦ ?_,
      fun himp T hT x₁ x₂ hprop hbdd ↦ ?_⟩
    · obtain ⟨B, hB⟩ := hbdd
      have hbdd' : ∃ B : ℝ, ∀ t ≥ T, |-y₂ t| ≤ B ∧ |y₁ t| ≤ B :=
        ⟨B, fun t ht ↦ ⟨by simpa [abs_neg] using (hB t ht).2, (hB t ht).1⟩⟩
      have hosc := hall T hT (fun t ↦ -y₂ t) y₁ (isProperSolution_unswap hprop) hbdd'
      simpa only [isOscillatingOn_iff, neg_eq_zero, and_comm] using hosc
    · obtain ⟨B, hB⟩ := hbdd
      have hbdd' : ∃ B : ℝ, ∀ t ≥ T, |x₂ t| ≤ B ∧ |-x₁ t| ≤ B :=
        ⟨B, fun t ht ↦ ⟨(hB t ht).2, by simpa [abs_neg] using (hB t ht).1⟩⟩
      exact isOscillatingOn_swap_iff.mp (h_swap.mpr himp T hT x₂ (fun t ↦ -x₁ t) hprop.swap hbdd')

/-! ### 2. Example 3.3: Complete Oscillation Conclusions -/

/-- **Example 3.3, Case 1** (`\label{example1 for simp osc system}`, `main.tex:602-611`):
for the second-order coupled system `x₁'' = t² |x₂|² sign x₂`, `x₂'' = -t⁴ |x₁|³ sign x₁`,
every bounded proper solution on `[t₀, ∞)` (`t₀ ≥ 0`) oscillates. -/
theorem example3_3_case1_oscillating {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ} (ht₀ : 0 ≤ t₀)
    (hsol : IsProperSolution 2 2
      (exampleSystemF₁ (fun t ↦ t ^ (2 : ℕ)))
      (exampleSystemF₂ (fun t ↦ t ^ (4 : ℕ))) t₀ x₁ x₂)
    (hbdd : ∃ B : ℝ, ∀ t ≥ t₀, |x₁ t| ≤ B ∧ |x₂ t| ≤ B) :
    IsOscillatingOn t₀ x₁ x₂ :=
  theorem1_k1 (n₁ := 2) (n₂ := 2) (a₁ := fun t ↦ t ^ (2 : ℕ)) (a₂ := fun t ↦ t ^ (4 : ℕ))
    (lam₁ := 2) (lam₂ := 3)
    ht₀ (by decide) (by norm_num) (by norm_num)
    (fun _ _ ↦ sq_nonneg _) (fun _ h ↦ pow_nonneg h 4)
    ((by fun_prop : Continuous fun t : ℝ ↦ t ^ (2 : ℕ)).continuousOn.locallyIntegrableOn
      measurableSet_Ici)
    ((by fun_prop : Continuous fun t : ℝ ↦ t ^ (4 : ℕ)).continuousOn.locallyIntegrableOn
      measurableSet_Ici)
    example3_3_case1_satisfiesSignBounds.toLowerBound
    example3_3_case1_diverges.1 (Or.inl example3_3_case1_diverges.2) hsol hbdd

/-- **Example 3.3, Case 2** (`\label{example1 for simp osc system}`, `main.tex:613`):
for the second-order coupled system `x₁'' = t² e^{2t} |x₂|² sign x₂`,
`x₂'' = -e^{-t} |x₁|³ sign x₁`, every bounded proper solution on `[t₀, ∞)` (`t₀ ≥ 0`)
oscillates. -/
theorem example3_3_case2_oscillating {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ} (ht₀ : 0 ≤ t₀)
    (hsol : IsProperSolution 2 2
      (exampleSystemF₁ (fun t ↦ t ^ (2 : ℕ) * Real.exp (2 * t)))
      (exampleSystemF₂ (fun t ↦ Real.exp (-t))) t₀ x₁ x₂)
    (hbdd : ∃ B : ℝ, ∀ t ≥ t₀, |x₁ t| ≤ B ∧ |x₂ t| ≤ B) :
    IsOscillatingOn t₀ x₁ x₂ :=
  theorem1_k1 (n₁ := 2) (n₂ := 2)
    (a₁ := fun t ↦ t ^ (2 : ℕ) * Real.exp (2 * t)) (a₂ := fun t ↦ Real.exp (-t))
    (lam₁ := 2) (lam₂ := 3)
    ht₀ (by decide) (by norm_num) (by norm_num)
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    (fun _ _ ↦ Real.exp_nonneg _)
    ((by fun_prop :
      Continuous fun t : ℝ ↦ t ^ (2 : ℕ) * Real.exp (2 * t)).continuousOn.locallyIntegrableOn
      measurableSet_Ici)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t)).continuousOn.locallyIntegrableOn
      measurableSet_Ici)
    example3_3_case2_satisfiesSignBounds.toLowerBound
    example3_3_case2_diverges₁
    (Or.inr ⟨example3_3_case2_converges₂, example3_3_case2_divergesNested⟩)
    hsol hbdd

/-- Non-vacuity witness showing that `IsProperSolution` (`n₁ = n₂ = 2`), global boundedness,
`IsOscillatingOn`, `IsCaratheodoryOn`, and `SatisfiesSignBounds` are jointly satisfiable by
genuine objects: for `f₁(t, y) = y`, `f₂(t, y) = -4 y`, the damped harmonic oscillator
`x₁(t) = e^{-t} sin t`, `x₂(t) = -2 e^{-t} cos t` is an explicit bounded (`|xᵢ(t)| ≤ 2`) proper
oscillating solution on `[0, ∞)` satisfying `IsCaratheodoryOn` and `SatisfiesSignBounds`. -/
theorem bounded_properSolution_oscillating_witness :
    let f₁ : ℝ → ℝ → ℝ := fun _ y ↦ y
    let f₂ : ℝ → ℝ → ℝ := fun _ y ↦ -4 * y
    let x₁ : ℝ → ℝ := fun t ↦ Real.exp (-t) * Real.sin t
    let x₂ : ℝ → ℝ := fun t ↦ -2 * Real.exp (-t) * Real.cos t
    IsCaratheodoryOn f₁ 0 ∧ IsCaratheodoryOn f₂ 0 ∧
      SatisfiesSignBounds f₁ f₂ (fun _ ↦ 1) (fun _ ↦ 4) 1 1 1 ∧
      IsProperSolution 2 2 f₁ f₂ 0 x₁ x₂ ∧
      (∀ t ≥ (0 : ℝ), |x₁ t| ≤ 2 ∧ |x₂ t| ≤ 2) ∧
      IsOscillatingOn 0 x₁ x₂ := by
  intro f₁ f₂ x₁ x₂
  have hid₁ : (fun (_ : ℝ) (y : ℝ) ↦ (1 : ℝ) * (1 : ℝ) * |y| ^ (1 : ℝ) * Real.sign y) =
      f₁ := by
    funext _ y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [abs_of_neg hy, Real.sign_of_neg hy, Real.rpow_one]
      simp [f₁]
    · simp [f₁]
    · rw [abs_of_pos hy, Real.sign_of_pos hy, Real.rpow_one]
      simp [f₁]
  have hid₂ : (fun (_ : ℝ) (y : ℝ) ↦ (-1 : ℝ) * (4 : ℝ) * |y| ^ (1 : ℝ) * Real.sign y) =
      f₂ := by
    funext _ y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [abs_of_neg hy, Real.sign_of_neg hy, Real.rpow_one]
      simp [f₂]
    · simp [f₂]
    · rw [abs_of_pos hy, Real.sign_of_pos hy, Real.rpow_one]
      simp [f₂]
  have hcara₁ : IsCaratheodoryOn f₁ 0 := by
    rw [← hid₁]
    exact IsCaratheodoryOn.of_mul_rpow_sign measurable_const
      (continuous_const.locallyIntegrable.locallyIntegrableOn _) zero_lt_one
  have hcara₂ : IsCaratheodoryOn f₂ 0 := by
    rw [← hid₂]
    exact IsCaratheodoryOn.of_mul_rpow_sign measurable_const
      (continuous_const.locallyIntegrable.locallyIntegrableOn _) zero_lt_one
  have hbounds : SatisfiesSignBounds f₁ f₂ (fun _ ↦ 1) (fun _ ↦ 4) 1 1 1 := by
    intro _ _ y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp only [f₁, f₂, one_mul, Real.rpow_one, abs_of_neg hy, Real.sign_of_neg hy]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · simp [f₁, f₂]
    · simp only [f₁, f₂, one_mul, Real.rpow_one, abs_of_pos hy, Real.sign_of_pos hy]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h_exp : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := fun s ↦
    ((hasDerivAt_neg s).exp).congr_deriv (by ring)
  have hx₁_cd : ContDiffOn ℝ 2 x₁ (Set.Ici 0) :=
    (Real.contDiff_exp.comp contDiff_neg).mul Real.contDiff_sin |>.contDiffOn
  have hx₂_cd : ContDiffOn ℝ 2 x₂ (Set.Ici 0) :=
    ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).mul Real.contDiff_cos).contDiffOn
  have hx₁_d1 : ∀ r ∈ Set.Ici (0 : ℝ),
      iteratedDerivWithin 1 x₁ (Set.Ici 0) r =
        Real.exp (-r) * (Real.cos r - Real.sin r) := fun r hr ↦ by
    rw [iteratedDerivWithin_one]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * Real.sin t)
        (-Real.exp (-r) * Real.sin r + Real.exp (-r) * Real.cos r) r :=
      (h_exp r).mul (Real.hasDerivAt_sin r)
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)
  have hx₁_d2 : ∀ s ∈ Set.Ici (0 : ℝ),
      iteratedDerivWithin 2 x₁ (Set.Ici 0) s = x₂ s := fun s hs ↦ by
    change iteratedDerivWithin (1 + 1) x₁ (Set.Ici 0) s = x₂ s
    rw [iteratedDerivWithin_succ,
      derivWithin_congr (fun r hr ↦ hx₁_d1 r hr) (hx₁_d1 s hs)]
    have hsub : HasDerivAt (fun r : ℝ ↦ Real.cos r - Real.sin r) (-Real.sin s - Real.cos s) s :=
      (Real.hasDerivAt_cos s).sub (Real.hasDerivAt_sin s)
    have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r) * (Real.cos r - Real.sin r)) (x₂ s) s :=
      ((h_exp s).mul hsub).congr_deriv (by dsimp only [x₂]; ring)
    exact hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs)
  have hx₂_d1 : ∀ r ∈ Set.Ici (0 : ℝ),
      iteratedDerivWithin 1 x₂ (Set.Ici 0) r =
        2 * Real.exp (-r) * (Real.cos r + Real.sin r) := fun r hr ↦ by
    rw [iteratedDerivWithin_one]
    have hd : HasDerivAt (fun t : ℝ ↦ (-2 * Real.exp (-t)) * Real.cos t)
        ((-2 * -Real.exp (-r)) * Real.cos r + (-2 * Real.exp (-r)) * (-Real.sin r)) r :=
      ((h_exp r).const_mul (-2 : ℝ)).mul (Real.hasDerivAt_cos r)
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)
  have hx₂_d2 : ∀ s ∈ Set.Ici (0 : ℝ),
      iteratedDerivWithin 2 x₂ (Set.Ici 0) s = -4 * x₁ s := fun s hs ↦ by
    change iteratedDerivWithin (1 + 1) x₂ (Set.Ici 0) s = -4 * x₁ s
    rw [iteratedDerivWithin_succ,
      derivWithin_congr (fun r hr ↦ hx₂_d1 r hr) (hx₂_d1 s hs)]
    have hadd : HasDerivAt (fun r : ℝ ↦ Real.cos r + Real.sin r) (-Real.sin s + Real.cos s) s :=
      (Real.hasDerivAt_cos s).add (Real.hasDerivAt_sin s)
    have hd1 : HasDerivAt (fun r : ℝ ↦ 2 * Real.exp (-r) * (Real.cos r + Real.sin r))
        (-4 * x₁ s) s := by
      have h0 : HasDerivAt (fun r : ℝ ↦ (2 * Real.exp (-r)) * (Real.cos r + Real.sin r))
          ((2 * -Real.exp (-s)) * (Real.cos s + Real.sin s) +
            (2 * Real.exp (-s)) * (-Real.sin s + Real.cos s)) s :=
        ((h_exp s).const_mul (2 : ℝ)).mul hadd
      exact h0.congr_deriv (by dsimp only [x₁]; ring)
    exact hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs)
  have hsol₁ : ODE.HasCaratheodoryDerivOn 2 x₁ (fun t ↦ f₁ t (x₂ t)) 0 := by
    rcases ODE.HasCaratheodoryDerivOn.of_contDiffOn (by decide : 1 ≤ 2) hx₁_cd with
      ⟨hn, hc, hint⟩
    refine ⟨hn, hc, fun a b ha hab ↦ ?_⟩
    rcases hint a b ha hab with ⟨hi, heq⟩
    have hcongr : ∀ s ∈ Set.Icc a b,
        iteratedDerivWithin 2 x₁ (Set.Ici 0) s = f₁ s (x₂ s) := fun s hs ↦
      hx₁_d2 s (le_trans ha hs.1)
    exact ⟨hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Filter.Eventually.of_forall fun s hs ↦
          hcongr s (Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc hs))),
      heq.trans (intervalIntegral.integral_congr fun s hs ↦
        hcongr s (Set.uIcc_of_le hab ▸ hs))⟩
  have hsol₂ : ODE.HasCaratheodoryDerivOn 2 x₂ (fun t ↦ f₂ t (x₁ t)) 0 := by
    rcases ODE.HasCaratheodoryDerivOn.of_contDiffOn (by decide : 1 ≤ 2) hx₂_cd with
      ⟨hn, hc, hint⟩
    refine ⟨hn, hc, fun a b ha hab ↦ ?_⟩
    rcases hint a b ha hab with ⟨hi, heq⟩
    have hcongr : ∀ s ∈ Set.Icc a b,
        iteratedDerivWithin 2 x₂ (Set.Ici 0) s = f₂ s (x₁ s) := fun s hs ↦
      hx₂_d2 s (le_trans ha hs.1)
    exact ⟨hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Filter.Eventually.of_forall fun s hs ↦
          hcongr s (Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc hs))),
      heq.trans (intervalIntegral.integral_congr fun s hs ↦
        hcongr s (Set.uIcc_of_le hab ▸ hs))⟩
  have hk_mul_pi_ge : ∀ T ≥ (0 : ℝ), ∃ k : ℕ, T ≤ (k : ℝ) * Real.pi := fun T hT ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (T / Real.pi)
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ Real.pi_pos] at hk
    exact le_of_lt hk
  have hzeros₁ : ∀ T ≥ (0 : ℝ), ∃ t ≥ T, x₁ t = 0 := fun T hT ↦ by
    obtain ⟨k, hk⟩ := hk_mul_pi_ge T hT
    exact ⟨(k : ℝ) * Real.pi, hk, by simp [x₁, Real.sin_nat_mul_pi k]⟩
  have hzeros₂ : ∀ T ≥ (0 : ℝ), ∃ t ≥ T, x₂ t = 0 := fun T hT ↦ by
    obtain ⟨k, hk⟩ := hk_mul_pi_ge T hT
    refine ⟨(k : ℝ) * Real.pi + Real.pi / 2, by linarith [Real.pi_pos], ?_⟩
    simp [x₂, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi k]
  refine ⟨hcara₁, hcara₂, hbounds, ⟨⟨hsol₁, hsol₂⟩, fun t ht ↦ ?_⟩, fun t ht ↦ ?_,
    ⟨hzeros₁, hzeros₂⟩⟩
  · obtain ⟨k, hk⟩ := hk_mul_pi_ge t ht
    refine ⟨(k : ℝ) * Real.pi + Real.pi / 2, by linarith [Real.pi_pos], ?_⟩
    have hsin : |Real.sin ((k : ℝ) * Real.pi + Real.pi / 2)| = 1 := by
      rw [Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]
    have hpos : 0 < |x₁ ((k : ℝ) * Real.pi + Real.pi / 2)| := by
      dsimp only [x₁]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), hsin, mul_one]
      exact Real.exp_pos _
    linarith [abs_nonneg (x₂ ((k : ℝ) * Real.pi + Real.pi / 2))]
  · have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine ⟨?_, ?_⟩
    · dsimp only [x₁]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-t) * |Real.sin t| ≤ 1 * 1 :=
            mul_le_mul hexp_le (Real.abs_sin_le_one t) (abs_nonneg _) zero_le_one
        _ ≤ 2 := by norm_num
    · dsimp only [x₂]
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos (Real.exp_pos _)]
      calc 2 * Real.exp (-t) * |Real.cos t| ≤ 2 * 1 * 1 := by
            gcongr
            exact Real.abs_cos_le_one t
        _ = 2 := by norm_num

end Papers.arxiv_2303_02914
