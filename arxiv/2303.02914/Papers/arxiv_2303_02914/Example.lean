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

public import Papers.arxiv_2303_02914.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Example 3.3: Concrete Second-Order Coupled Nonlinear Systems

Formalization of the concrete system verifications and improper integral criteria in Example 3.3
of Bharadwaj and Baruah for the second-order coupled system (`n₁ = 2`, `n₂ = 2`, `λ₁ = 2`,
`λ₂ = 3`):
$$x_1'' = a_1(t) |x_2|^2 \mathrm{sign}(x_2), \quad
  x_2'' = -a_2(t) |x_1|^3 \mathrm{sign}(x_1)$$
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.02914».exampleSystemF₁`, `Papers.«arxiv-2303.02914».exampleSystemF₂`
  (with unfolding lemmas `exampleSystemF₁_def`, `exampleSystemF₂_def`): right-hand side
  nonlinearities of the second-order coupled system.
* `Papers.«arxiv-2303.02914».exampleSystem_isCaratheodoryOn`,
  `Papers.«arxiv-2303.02914».exampleSystem_satisfiesSignBounds`,
  `Papers.«arxiv-2303.02914».exampleSystem_satisfiesSignLowerBound`: verification of Carathéodory
  conditions and sign-power growth bounds on `[0, ∞) × ℝ`.
* `Papers.«arxiv-2303.02914».example3_3_case1_diverges`,
  `Papers.«arxiv-2303.02914».example3_3_case1_conditions`: Case 1 (`a₁(t) = t²`, `a₂(t) = t⁴`),
  where both moment integrals diverge.
* `Papers.«arxiv-2303.02914».example3_3_case2_diverges₁`,
  `Papers.«arxiv-2303.02914».example3_3_case2_converges₂`,
  `Papers.«arxiv-2303.02914».example3_3_case2_tailPolyIntegral`,
  `Papers.«arxiv-2303.02914».example3_3_case2_divergesNested`,
  `Papers.«arxiv-2303.02914».example3_3_case2_conditions`: Case 2 (`a₁(t) = t² e^{2t}`,
  `a₂(t) = e^{-t}`), where the first moment integral diverges, the second moment integral
  converges (`J₁[e^{-s}](t) = e^{-t}`), and the nested moment integral diverges.

## Source correspondence

* B. V. K. Bharadwaj and P. K. Baruah, *Oscillation Criteria for Higher Order Coupled Systems*,
  `arXiv:2303.02914v1` (`main.tex`, lines 595–615):
  - System (3.22) (`\label{example1 for simp osc system}`): `exampleSystemF₁`, `exampleSystemF₂`,
    `exampleSystem_isCaratheodoryOn`, `exampleSystem_satisfiesSignBounds`.
  - Example 3.3, Case 1 (`a₁(t) = t²`, `a₂(t) = t⁴`): `example3_3_case1_diverges`,
    `example3_3_case1_conditions`.
  - Example 3.3, Case 2 (`a₁(t) = t² e^{2t}`, `a₂(t) = e^{-t}`): `example3_3_case2_diverges₁`,
    `example3_3_case2_converges₂`, `example3_3_case2_tailPolyIntegral`,
    `example3_3_case2_divergesNested`, `example3_3_case2_conditions`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2303_02914

/-! ### 1. System Nonlinearities, Carathéodory Conditions, and Sign Bounds -/

/-- First nonlinearity `f₁(t, y) = a₁(t) |y|^2 sign(y)` of the second-order coupled system. -/
@[expose] noncomputable def exampleSystemF₁ (a₁ : ℝ → ℝ) (t y : ℝ) : ℝ :=
  a₁ t * |y| ^ (2 : ℝ) * Real.sign y

/-- Definitional unfolding lemma for `exampleSystemF₁`. -/
theorem exampleSystemF₁_def (a₁ : ℝ → ℝ) :
    exampleSystemF₁ a₁ = fun t y ↦ a₁ t * |y| ^ (2 : ℝ) * Real.sign y := rfl

@[simp, grind =]
theorem exampleSystemF₁_apply (a₁ : ℝ → ℝ) (t y : ℝ) :
    exampleSystemF₁ a₁ t y = a₁ t * |y| ^ (2 : ℝ) * Real.sign y := rfl

/-- Second nonlinearity `f₂(t, y) = -a₂(t) |y|^3 sign(y)` of the second-order coupled system. -/
@[expose] noncomputable def exampleSystemF₂ (a₂ : ℝ → ℝ) (t y : ℝ) : ℝ :=
  -(a₂ t * |y| ^ (3 : ℝ) * Real.sign y)

/-- Definitional unfolding lemma for `exampleSystemF₂`. -/
theorem exampleSystemF₂_def (a₂ : ℝ → ℝ) :
    exampleSystemF₂ a₂ = fun t y ↦ -(a₂ t * |y| ^ (3 : ℝ) * Real.sign y) := rfl

@[simp, grind =]
theorem exampleSystemF₂_apply (a₂ : ℝ → ℝ) (t y : ℝ) :
    exampleSystemF₂ a₂ t y = -(a₂ t * |y| ^ (3 : ℝ) * Real.sign y) := rfl

/-- When `a₁` and `a₂` are measurable and locally integrable on `[0, ∞)`, both right-hand side
nonlinearities `exampleSystemF₁ a₁` and `exampleSystemF₂ a₂` satisfy the Carathéodory conditions
on `[0, ∞) × ℝ`. -/
theorem exampleSystem_isCaratheodoryOn {a₁ a₂ : ℝ → ℝ}
    (ha₁_meas : Measurable a₁) (ha₁_loc : LocallyIntegrableOn a₁ (Set.Ici 0))
    (ha₂_meas : Measurable a₂) (ha₂_loc : LocallyIntegrableOn a₂ (Set.Ici 0)) :
    IsCaratheodoryOn (exampleSystemF₁ a₁) 0 ∧ IsCaratheodoryOn (exampleSystemF₂ a₂) 0 := by
  refine ⟨?_, ?_⟩
  · have h1 := IsCaratheodoryOn.of_mul_rpow_sign (c := 1) (lam := 2) ha₁_meas ha₁_loc (by norm_num)
    have heq : (fun t y ↦ (1 : ℝ) * a₁ t * |y| ^ (2 : ℝ) * Real.sign y) = exampleSystemF₁ a₁ := by
      ext t y
      simp [exampleSystemF₁_apply]
    rwa [heq] at h1
  · have h2 := IsCaratheodoryOn.of_mul_rpow_sign (c := -1) (lam := 3) ha₂_meas ha₂_loc (by norm_num)
    have heq : (fun t y ↦ (-1 : ℝ) * a₂ t * |y| ^ (3 : ℝ) * Real.sign y) = exampleSystemF₂ a₂ := by
      ext t y
      simp only [exampleSystemF₂_apply]
      ring
    rwa [heq] at h2

private lemma sign_mul_sign_le_one (x : ℝ) : Real.sign x * Real.sign x ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Real.sign_of_neg hx]
  · simp
  · simp [Real.sign_of_pos hx]

private lemma rpow_mul_sign_sq {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    |x| ^ r * (Real.sign x * Real.sign x) = |x| ^ r := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Real.sign_of_neg hx]
  · simp [Real.zero_rpow hr]
  · simp [Real.sign_of_pos hx]

/-- For non-negative coefficient functions `a₁, a₂` on `[0, ∞)`, the system nonlinearities
`exampleSystemF₁ a₁` and `exampleSystemF₂ a₂` satisfy the two-sided sign-power growth bounds with
exponents `λ₁ = 2`, `λ₂ = 3`, and constant `M = 1`. -/
theorem exampleSystem_satisfiesSignBounds {a₁ a₂ : ℝ → ℝ}
    (ha₁ : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂ : ∀ t ≥ 0, 0 ≤ a₂ t) :
    SatisfiesSignBounds (exampleSystemF₁ a₁) (exampleSystemF₂ a₂) a₁ a₂ 2 3 1 := by
  intro t ht x
  have h1_id : exampleSystemF₁ a₁ t x * Real.sign x =
      a₁ t * |x| ^ (2 : ℝ) * (Real.sign x * Real.sign x) := by
    simp only [exampleSystemF₁_apply]
    ring
  have h2_id : -exampleSystemF₂ a₂ t x * Real.sign x =
      a₂ t * |x| ^ (3 : ℝ) * (Real.sign x * Real.sign x) := by
    simp only [exampleSystemF₂_apply]
    ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h1_id, mul_assoc, rpow_mul_sign_sq (by norm_num : (2 : ℝ) ≠ 0) x]
  · rw [h1_id, one_mul]
    exact mul_le_of_le_one_right
      (mul_nonneg (ha₁ t ht) (Real.rpow_nonneg (abs_nonneg x) (2 : ℝ))) (sign_mul_sign_le_one x)
  · rw [h2_id, mul_assoc, rpow_mul_sign_sq (by norm_num : (3 : ℝ) ≠ 0) x]
  · rw [h2_id, one_mul]
    exact mul_le_of_le_one_right
      (mul_nonneg (ha₂ t ht) (Real.rpow_nonneg (abs_nonneg x) (3 : ℝ))) (sign_mul_sign_le_one x)

/-- For non-negative coefficient functions `a₁, a₂` on `[0, ∞)`, the system nonlinearities
`exampleSystemF₁ a₁` and `exampleSystemF₂ a₂` satisfy the one-sided sign-power lower bound with
exponents `λ₁ = 2` and `λ₂ = 3`. -/
theorem exampleSystem_satisfiesSignLowerBound {a₁ a₂ : ℝ → ℝ}
    (ha₁ : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂ : ∀ t ≥ 0, 0 ≤ a₂ t) :
    SatisfiesSignLowerBound (exampleSystemF₁ a₁) (exampleSystemF₂ a₂) a₁ a₂ 2 3 :=
  (exampleSystem_satisfiesSignBounds ha₁ ha₂).toLowerBound

/-! ### 2. Improper Integral Helpers -/

private lemma not_integrableOn_Ioi_of_ge_one {f : ℝ → ℝ} (hf : ∀ t ≥ 1, 1 ≤ f t) :
    ¬ IntegrableOn f (Set.Ioi 0) := by
  intro hint
  have hint1 : IntegrableOn f (Set.Ioi 1) := hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 1) := by
    refine hint1.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_one]
    exact hf t (le_of_lt ht)
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h0 | hvol
  · norm_num at h0
  · simp [Real.volume_Ioi] at hvol

private lemma hasDerivAt_neg_sub_add_one_mul_exp_neg (t s : ℝ) :
    HasDerivAt (fun r ↦ -(r - t + 1) * Real.exp (-r)) ((s - t) * Real.exp (-s)) s := by
  have h1 : HasDerivAt (fun r ↦ -(r - t + 1)) (-1) s :=
    (((hasDerivAt_id s).sub_const t).add_const 1).neg
  have h2 : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s :=
    ((hasDerivAt_neg s).exp).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

private lemma tendsto_neg_sub_add_one_mul_exp_neg (t : ℝ) :
    Tendsto (fun s ↦ -(s - t + 1) * Real.exp (-s)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ s * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun s : ℝ ↦ (t - 1) * Real.exp (-s)) atTop (𝓝 ((t - 1) * 0)) :=
    tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
  have hsum : Tendsto (fun s : ℝ ↦ -(s * Real.exp (-s)) + (t - 1) * Real.exp (-s))
      atTop (𝓝 (-0 + (t - 1) * 0)) :=
    h1.neg.add h2
  have heq : (fun s : ℝ ↦ -(s * Real.exp (-s)) + (t - 1) * Real.exp (-s)) =
      fun s ↦ -(s - t + 1) * Real.exp (-s) := by
    ext s
    ring
  rw [heq] at hsum
  simpa using hsum

private lemma integrableOn_Ioi_sub_mul_exp_neg (t : ℝ) :
    IntegrableOn (fun s ↦ (s - t) * Real.exp (-s)) (Set.Ioi t) := by
  refine integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_neg_sub_add_one_mul_exp_neg t t).continuousAt.continuousWithinAt
    (fun s _ ↦ hasDerivAt_neg_sub_add_one_mul_exp_neg t s)
    (fun s hs ↦ mul_nonneg (sub_nonneg.mpr (le_of_lt hs)) (Real.exp_nonneg _))
    (tendsto_neg_sub_add_one_mul_exp_neg t)

/-! ### 3. Example 3.3, Case 1: `a₁(t) = t²` and `a₂(t) = t⁴` -/

/-- In Example 3.3 Case 1 (`a₁(t) = t²`, `a₂(t) = t⁴`), the nonlinearities satisfy the
Carathéodory conditions on `[0, ∞) × ℝ`. -/
theorem example3_3_case1_isCaratheodoryOn :
    IsCaratheodoryOn (exampleSystemF₁ (fun t ↦ t ^ (2 : ℕ))) 0 ∧
      IsCaratheodoryOn (exampleSystemF₂ (fun t ↦ t ^ (4 : ℕ))) 0 :=
  exampleSystem_isCaratheodoryOn
    (by fun_prop)
    ((by fun_prop : Continuous fun t : ℝ ↦ t ^ (2 : ℕ)).locallyIntegrable.locallyIntegrableOn _)
    (by fun_prop)
    ((by fun_prop : Continuous fun t : ℝ ↦ t ^ (4 : ℕ)).locallyIntegrable.locallyIntegrableOn _)

/-- In Example 3.3 Case 1 (`a₁(t) = t²`, `a₂(t) = t⁴`), the nonlinearities satisfy the two-sided
sign-power growth bounds with `λ₁ = 2`, `λ₂ = 3`, `M = 1`. -/
theorem example3_3_case1_satisfiesSignBounds :
    SatisfiesSignBounds
      (exampleSystemF₁ (fun t ↦ t ^ (2 : ℕ)))
      (exampleSystemF₂ (fun t ↦ t ^ (4 : ℕ)))
      (fun t ↦ t ^ (2 : ℕ)) (fun t ↦ t ^ (4 : ℕ)) 2 3 1 :=
  exampleSystem_satisfiesSignBounds (fun t _ ↦ sq_nonneg t) (fun t _ ↦ by positivity)

/-- Example 3.3, Case 1 (`a₁(t) = t²`, `a₂(t) = t⁴`): both moment integrals
`∫₀^∞ t a₁(t) dt = ∫₀^∞ t³ dt` and `∫₀^∞ t a₂(t) dt = ∫₀^∞ t⁵ dt` diverge. -/
theorem example3_3_case1_diverges :
    DivergesMomentIntegral 2 (fun t ↦ t ^ (2 : ℕ)) ∧
      DivergesMomentIntegral 2 (fun t ↦ t ^ (4 : ℕ)) := by
  refine ⟨?_, ?_⟩
  · rw [divergesMomentIntegral_def]
    refine not_integrableOn_Ioi_of_ge_one fun t ht ↦ ?_
    have heq : (t ^ (2 - 1) / ((2 - 1).factorial : ℝ)) * t ^ (2 : ℕ) = t ^ (3 : ℕ) := by
      simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      ring
    rw [heq]
    exact one_le_pow₀ ht
  · rw [divergesMomentIntegral_def]
    refine not_integrableOn_Ioi_of_ge_one fun t ht ↦ ?_
    have heq : (t ^ (2 - 1) / ((2 - 1).factorial : ℝ)) * t ^ (4 : ℕ) = t ^ (5 : ℕ) := by
      simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      ring
    rw [heq]
    exact one_le_pow₀ ht

/-- Combined verification of all system and integral conditions for Example 3.3, Case 1. -/
theorem example3_3_case1_conditions :
    IsCaratheodoryOn (exampleSystemF₁ (fun t ↦ t ^ (2 : ℕ))) 0 ∧
      IsCaratheodoryOn (exampleSystemF₂ (fun t ↦ t ^ (4 : ℕ))) 0 ∧
      SatisfiesSignLowerBound
        (exampleSystemF₁ (fun t ↦ t ^ (2 : ℕ)))
        (exampleSystemF₂ (fun t ↦ t ^ (4 : ℕ)))
        (fun t ↦ t ^ (2 : ℕ)) (fun t ↦ t ^ (4 : ℕ)) 2 3 ∧
      DivergesMomentIntegral 2 (fun t ↦ t ^ (2 : ℕ)) ∧
      DivergesMomentIntegral 2 (fun t ↦ t ^ (4 : ℕ)) :=
  ⟨example3_3_case1_isCaratheodoryOn.1, example3_3_case1_isCaratheodoryOn.2,
    example3_3_case1_satisfiesSignBounds.toLowerBound,
    example3_3_case1_diverges.1, example3_3_case1_diverges.2⟩

/-! ### 4. Example 3.3, Case 2: `a₁(t) = t² e^{2t}` and `a₂(t) = e^{-t}` -/

/-- In Example 3.3 Case 2 (`a₁(t) = t² e^{2t}`, `a₂(t) = e^{-t}`), the nonlinearities satisfy the
Carathéodory conditions on `[0, ∞) × ℝ`. -/
theorem example3_3_case2_isCaratheodoryOn :
    IsCaratheodoryOn (exampleSystemF₁ (fun t ↦ t ^ (2 : ℕ) * Real.exp (2 * t))) 0 ∧
      IsCaratheodoryOn (exampleSystemF₂ (fun t ↦ Real.exp (-t))) 0 :=
  exampleSystem_isCaratheodoryOn
    (by fun_prop)
    ((by fun_prop : Continuous fun t : ℝ ↦
      t ^ (2 : ℕ) * Real.exp (2 * t)).locallyIntegrable.locallyIntegrableOn _)
    (by fun_prop)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t)).locallyIntegrable.locallyIntegrableOn _)

/-- In Example 3.3 Case 2 (`a₁(t) = t² e^{2t}`, `a₂(t) = e^{-t}`), the nonlinearities satisfy the
two-sided sign-power growth bounds with `λ₁ = 2`, `λ₂ = 3`, `M = 1`. -/
theorem example3_3_case2_satisfiesSignBounds :
    SatisfiesSignBounds
      (exampleSystemF₁ (fun t ↦ t ^ (2 : ℕ) * Real.exp (2 * t)))
      (exampleSystemF₂ (fun t ↦ Real.exp (-t)))
      (fun t ↦ t ^ (2 : ℕ) * Real.exp (2 * t)) (fun t ↦ Real.exp (-t)) 2 3 1 :=
  exampleSystem_satisfiesSignBounds
    (fun t _ ↦ mul_nonneg (sq_nonneg t) (Real.exp_nonneg _))
    (fun _ _ ↦ Real.exp_nonneg _)

/-- Example 3.3, Case 2: the first moment integral `∫₀^∞ t · t² e^{2t} dt = ∫₀^∞ t³ e^{2t} dt`
diverges. -/
theorem example3_3_case2_diverges₁ :
    DivergesMomentIntegral 2 (fun t ↦ t ^ (2 : ℕ) * Real.exp (2 * t)) := by
  rw [divergesMomentIntegral_def]
  refine not_integrableOn_Ioi_of_ge_one fun t ht ↦ ?_
  have heq : (t ^ (2 - 1) / ((2 - 1).factorial : ℝ)) * (t ^ (2 : ℕ) * Real.exp (2 * t)) =
      t ^ (3 : ℕ) * Real.exp (2 * t) := by
    simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    ring
  rw [heq]
  have hpow : (1 : ℝ) ≤ t ^ (3 : ℕ) := one_le_pow₀ ht
  have hexp : (1 : ℝ) ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  nlinarith

/-- Example 3.3, Case 2: the second moment integral `∫₀^∞ t e^{-t} dt` converges. -/
theorem example3_3_case2_converges₂ :
    ConvergesMomentIntegral 2 (fun t ↦ Real.exp (-t)) := by
  rw [convergesMomentIntegral_def]
  have heq : (fun t : ℝ ↦ (t ^ (2 - 1) / ((2 - 1).factorial : ℝ)) * Real.exp (-t)) =
      fun t ↦ (t - 0) * Real.exp (-t) := by
    ext t
    simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one, sub_zero]
  rw [heq]
  exact integrableOn_Ioi_sub_mul_exp_neg 0

/-- Example 3.3, Case 2: exact evaluation `J₁[e^{-s}](t) = ∫_t^∞ (s - t) e^{-s} ds = e^{-t}`
for every `t : ℝ`. -/
theorem example3_3_case2_tailPolyIntegral :
    ∀ t : ℝ, ODE.tailPolyIntegral 1 (fun s ↦ Real.exp (-s)) t = Real.exp (-t) := by
  intro t
  rw [ODE.tailPolyIntegral_apply]
  have heq : (fun s : ℝ ↦ ((s - t) ^ 1 / ((1 : ℕ).factorial : ℝ)) * Real.exp (-s)) =
      fun s ↦ (s - t) * Real.exp (-s) := by
    ext s
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [heq, integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ ↦ hasDerivAt_neg_sub_add_one_mul_exp_neg t s)
    (integrableOn_Ioi_sub_mul_exp_neg t)
    (tendsto_neg_sub_add_one_mul_exp_neg t)]
  simp

/-- Example 3.3, Case 2: the nested moment integral
`∫₀^∞ t · t² e^{2t} (J₁[e^{-s}](t))² dt = ∫₀^∞ t³ dt` diverges. -/
theorem example3_3_case2_divergesNested :
    DivergesNestedMomentIntegral 2 2
      (fun t ↦ t ^ (2 : ℕ) * Real.exp (2 * t)) (fun t ↦ Real.exp (-t)) 2 := by
  rw [divergesNestedMomentIntegral_def]
  refine not_integrableOn_Ioi_of_ge_one fun t ht ↦ ?_
  simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    example3_3_case2_tailPolyIntegral t, Real.rpow_two]
  have hexp : Real.exp (2 * t) * Real.exp (-t) ^ 2 = 1 := by
    calc Real.exp (2 * t) * Real.exp (-t) ^ 2
        = (Real.exp (2 * t) * Real.exp (-t)) * Real.exp (-t) := by ring
      _ = Real.exp (2 * t + -t) * Real.exp (-t) := by rw [← Real.exp_add]
      _ = Real.exp (2 * t + -t + -t) := by rw [← Real.exp_add]
      _ = Real.exp 0 := by ring_nf
      _ = 1 := Real.exp_zero
  calc (1 : ℝ) ≤ t ^ (3 : ℕ) := one_le_pow₀ ht
    _ = t * (t ^ (2 : ℕ) * Real.exp (2 * t)) * Real.exp (-t) ^ 2 := by
        calc t ^ (3 : ℕ) = t ^ (3 : ℕ) * 1 := (mul_one _).symm
          _ = t ^ (3 : ℕ) * (Real.exp (2 * t) * Real.exp (-t) ^ 2) := by rw [hexp]
          _ = t * (t ^ (2 : ℕ) * Real.exp (2 * t)) * Real.exp (-t) ^ 2 := by ring

/-- Combined verification of all system and integral conditions for Example 3.3, Case 2. -/
theorem example3_3_case2_conditions :
    IsCaratheodoryOn (exampleSystemF₁ (fun t ↦ t ^ (2 : ℕ) * Real.exp (2 * t))) 0 ∧
      IsCaratheodoryOn (exampleSystemF₂ (fun t ↦ Real.exp (-t))) 0 ∧
      SatisfiesSignLowerBound
        (exampleSystemF₁ (fun t ↦ t ^ (2 : ℕ) * Real.exp (2 * t)))
        (exampleSystemF₂ (fun t ↦ Real.exp (-t)))
        (fun t ↦ t ^ (2 : ℕ) * Real.exp (2 * t)) (fun t ↦ Real.exp (-t)) 2 3 ∧
      DivergesMomentIntegral 2 (fun t ↦ t ^ (2 : ℕ) * Real.exp (2 * t)) ∧
      ConvergesMomentIntegral 2 (fun t ↦ Real.exp (-t)) ∧
      DivergesNestedMomentIntegral 2 2
        (fun t ↦ t ^ (2 : ℕ) * Real.exp (2 * t)) (fun t ↦ Real.exp (-t)) 2 :=
  ⟨example3_3_case2_isCaratheodoryOn.1, example3_3_case2_isCaratheodoryOn.2,
    example3_3_case2_satisfiesSignBounds.toLowerBound,
    example3_3_case2_diverges₁, example3_3_case2_converges₂, example3_3_case2_divergesNested⟩

end Papers.arxiv_2303_02914
