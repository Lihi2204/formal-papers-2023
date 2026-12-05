module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Tang, "Hinged-rulers fold in
   $2-\Theta(\frac{1}{2^{n/4}})$", arXiv:2301.08465 (v1), https://arxiv.org/abs/2301.08465v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Density Evolution Operator and Adjoint Random-Walk Kernel

Formalizes the density-evolution operators `gammaMinus`, `gammaPlus`, and `stepDensity`
(`Γ_-`, `Γ_+`, and `Φ`), the two-step supremum doubling claim, the random-walk transition
probabilities `stepProbPlus` and `stepProbMinus`, and the adjoint interval-integral identity on
`[-1, 1]` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_08465.gammaMinus`: left-shift mass-transport operator `Γ_-(q, a)`.
- `Papers.arxiv_2301_08465.gammaPlus`: right-shift mass-transport operator `Γ_+(q, a)`.
- `Papers.arxiv_2301_08465.stepDensity`: one-step density evolution
  `Φ(q, a) = Γ_-(q, a) + Γ_+(q, a)`.
- `Papers.arxiv_2301_08465.stepDensity_two_const_half_le_one`: uniform two-step density bound
  `Φ(Φ(1 / 2, b), b') ≤ 1` when `b + b' > 1`.
- `Papers.arxiv_2301_08465.stepDensity_two_sSup_le`: two-step supremum bound
  `sup Φ(Φ(q, b), b') ≤ 2 * sup q` when `b + b' > 1`.
- `Papers.arxiv_2301_08465.stepProbPlus`, `Papers.arxiv_2301_08465.stepProbMinus`: random-walk
  transition probabilities on `[-1, 1]`.
- `Papers.arxiv_2301_08465.intervalIntegral_stepDensity_eq`: adjoint integral identity relating
  `∫ f(y) Φ(q, a)(y) dy` and `∫ (p_+(x) f(x + a) + p_-(x) f(x - a)) q(x) dx`.
- `Papers.arxiv_2301_08465.intervalIntegral_stepDensity_one`: total mass preservation under `Φ`.

## Source correspondence

Formalizes Section 2 (`stepcover.tex:103-117, 167-191`) of Colin Tang (`arXiv:2301.08465v1`), using
closed half-mass intervals `[-1, 1 - 2a]` and `[-1 + 2a, 1]` as the canonical almost-everywhere
representative consistent with the particle random-walk description.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08465

open MeasureTheory

/-- Left-shift component `Γ_-(q, a)` of the density evolution operator on `[-1, 1]`. -/
noncomputable def gammaMinus (q : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if -1 ≤ x ∧ x ≤ 1 - 2 * a then (1 / 2 : ℝ) * q (x + a)
  else if 1 - 2 * a < x ∧ x ≤ 1 - a then q (x + a)
  else 0

theorem gammaMinus_def :
    gammaMinus = fun (q : ℝ → ℝ) (a x : ℝ) ↦
      if -1 ≤ x ∧ x ≤ 1 - 2 * a then (1 / 2 : ℝ) * q (x + a)
      else if 1 - 2 * a < x ∧ x ≤ 1 - a then q (x + a)
      else 0 := by
  ext q a x
  simp only [gammaMinus]

theorem gammaMinus_apply (q : ℝ → ℝ) (a x : ℝ) :
    gammaMinus q a x =
      if -1 ≤ x ∧ x ≤ 1 - 2 * a then (1 / 2 : ℝ) * q (x + a)
      else if 1 - 2 * a < x ∧ x ≤ 1 - a then q (x + a)
      else 0 := by
  simp only [gammaMinus]

/-- Right-shift component `Γ_+(q, a)` of the density evolution operator on `[-1, 1]`. -/
noncomputable def gammaPlus (q : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if -1 + 2 * a ≤ x ∧ x ≤ 1 then (1 / 2 : ℝ) * q (x - a)
  else if -1 + a ≤ x ∧ x < -1 + 2 * a then q (x - a)
  else 0

theorem gammaPlus_def :
    gammaPlus = fun (q : ℝ → ℝ) (a x : ℝ) ↦
      if -1 + 2 * a ≤ x ∧ x ≤ 1 then (1 / 2 : ℝ) * q (x - a)
      else if -1 + a ≤ x ∧ x < -1 + 2 * a then q (x - a)
      else 0 := by
  ext q a x
  simp only [gammaPlus]

theorem gammaPlus_apply (q : ℝ → ℝ) (a x : ℝ) :
    gammaPlus q a x =
      if -1 + 2 * a ≤ x ∧ x ≤ 1 then (1 / 2 : ℝ) * q (x - a)
      else if -1 + a ≤ x ∧ x < -1 + 2 * a then q (x - a)
      else 0 := by
  simp only [gammaPlus]

/-- One-step density evolution operator `Φ(q, a) = Γ_-(q, a) + Γ_+(q, a)`. -/
noncomputable def stepDensity (q : ℝ → ℝ) (a x : ℝ) : ℝ :=
  gammaMinus q a x + gammaPlus q a x

theorem stepDensity_def :
    stepDensity = fun (q : ℝ → ℝ) (a x : ℝ) ↦ gammaMinus q a x + gammaPlus q a x := by
  ext q a x
  simp only [stepDensity]

theorem stepDensity_apply (q : ℝ → ℝ) (a x : ℝ) :
    stepDensity q a x = gammaMinus q a x + gammaPlus q a x := by
  simp only [stepDensity]

/-- Probability that a particle at `x ∈ [-1, 1]` moves right by `a`. -/
noncomputable def stepProbPlus (a x : ℝ) : ℝ :=
  if -1 ≤ x ∧ x < -1 + a then 1
  else if -1 + a ≤ x ∧ x ≤ 1 - a then 1 / 2
  else 0

theorem stepProbPlus_def :
    stepProbPlus = fun a x : ℝ ↦
      if -1 ≤ x ∧ x < -1 + a then 1
      else if -1 + a ≤ x ∧ x ≤ 1 - a then 1 / 2
      else 0 := by
  ext a x
  simp only [stepProbPlus]

theorem stepProbPlus_apply (a x : ℝ) :
    stepProbPlus a x =
      if -1 ≤ x ∧ x < -1 + a then 1
      else if -1 + a ≤ x ∧ x ≤ 1 - a then 1 / 2
      else 0 := by
  simp only [stepProbPlus]

/-- Probability that a particle at `x ∈ [-1, 1]` moves left by `a`. -/
noncomputable def stepProbMinus (a x : ℝ) : ℝ :=
  if -1 + a ≤ x ∧ x ≤ 1 - a then 1 / 2
  else if 1 - a < x ∧ x ≤ 1 then 1
  else 0

theorem stepProbMinus_def :
    stepProbMinus = fun a x : ℝ ↦
      if -1 + a ≤ x ∧ x ≤ 1 - a then 1 / 2
      else if 1 - a < x ∧ x ≤ 1 then 1
      else 0 := by
  ext a x
  simp only [stepProbMinus]

theorem stepProbMinus_apply (a x : ℝ) :
    stepProbMinus a x =
      if -1 + a ≤ x ∧ x ≤ 1 - a then 1 / 2
      else if 1 - a < x ∧ x ≤ 1 then 1
      else 0 := by
  simp only [stepProbMinus]

/-- `gammaMinus q a` is nonnegative whenever `q` is nonnegative on `[-1, 1]` and `a ∈ [0, 1]`. -/
theorem gammaMinus_nonneg {q : ℝ → ℝ} {a : ℝ} (hq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q y)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) : 0 ≤ gammaMinus q a x := by
  rw [gammaMinus_apply]
  split_ifs with h1 h2
  · have hy : x + a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h1.1, ha.1], by linarith [h1.2, ha.1]⟩
    exact mul_nonneg (by norm_num) (hq (x + a) hy)
  · have hy : x + a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h2.1, ha.2], by linarith [h2.2]⟩
    exact hq (x + a) hy
  · exact le_rfl

/-- `gammaPlus q a` is nonnegative whenever `q` is nonnegative on `[-1, 1]` and `a ∈ [0, 1]`. -/
theorem gammaPlus_nonneg {q : ℝ → ℝ} {a : ℝ} (hq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q y)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) : 0 ≤ gammaPlus q a x := by
  rw [gammaPlus_apply]
  split_ifs with h1 h2
  · have hy : x - a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h1.1, ha.1], by linarith [h1.2, ha.1]⟩
    exact mul_nonneg (by norm_num) (hq (x - a) hy)
  · have hy : x - a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h2.1], by linarith [h2.2, ha.2]⟩
    exact hq (x - a) hy
  · exact le_rfl

/-- `stepDensity q a` is nonnegative whenever `q` is nonnegative on `[-1, 1]` and `a ∈ [0, 1]`. -/
theorem stepDensity_nonneg {q : ℝ → ℝ} {a : ℝ} (hq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q y)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) : 0 ≤ stepDensity q a x :=
  add_nonneg (gammaMinus_nonneg hq ha x) (gammaPlus_nonneg hq ha x)

/-- For `a ∈ [0, 1]`, `gammaMinus` is monotone with respect to pointwise order on `[-1, 1]`. -/
theorem gammaMinus_mono {q₁ q₂ : ℝ → ℝ} {a : ℝ} (hq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, q₁ y ≤ q₂ y)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) : gammaMinus q₁ a x ≤ gammaMinus q₂ a x := by
  rw [gammaMinus_apply, gammaMinus_apply]
  split_ifs with h1 h2
  · have hy : x + a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h1.1, ha.1], by linarith [h1.2, ha.1]⟩
    exact mul_le_mul_of_nonneg_left (hq (x + a) hy) (by norm_num)
  · have hy : x + a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h2.1, ha.2], by linarith [h2.2]⟩
    exact hq (x + a) hy
  · exact le_rfl

/-- For `a ∈ [0, 1]`, `gammaPlus` is monotone with respect to pointwise order on `[-1, 1]`. -/
theorem gammaPlus_mono {q₁ q₂ : ℝ → ℝ} {a : ℝ} (hq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, q₁ y ≤ q₂ y)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) : gammaPlus q₁ a x ≤ gammaPlus q₂ a x := by
  rw [gammaPlus_apply, gammaPlus_apply]
  split_ifs with h1 h2
  · have hy : x - a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h1.1, ha.1], by linarith [h1.2, ha.1]⟩
    exact mul_le_mul_of_nonneg_left (hq (x - a) hy) (by norm_num)
  · have hy : x - a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h2.1], by linarith [h2.2, ha.2]⟩
    exact hq (x - a) hy
  · exact le_rfl

/-- For `a ∈ [0, 1]`, `stepDensity` is monotone with respect to pointwise order on `[-1, 1]`. -/
theorem stepDensity_mono {q₁ q₂ : ℝ → ℝ} {a : ℝ} (hq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, q₁ y ≤ q₂ y)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) : stepDensity q₁ a x ≤ stepDensity q₂ a x :=
  add_le_add (gammaMinus_mono hq ha x) (gammaPlus_mono hq ha x)

/-- Scalar homogeneity of `gammaMinus`. -/
theorem gammaMinus_smul (c : ℝ) (q : ℝ → ℝ) (a x : ℝ) :
    gammaMinus (fun y ↦ c * q y) a x = c * gammaMinus q a x := by
  rw [gammaMinus_apply, gammaMinus_apply]
  split_ifs <;> ring

/-- Scalar homogeneity of `gammaPlus`. -/
theorem gammaPlus_smul (c : ℝ) (q : ℝ → ℝ) (a x : ℝ) :
    gammaPlus (fun y ↦ c * q y) a x = c * gammaPlus q a x := by
  rw [gammaPlus_apply, gammaPlus_apply]
  split_ifs <;> ring

/-- Scalar homogeneity of `stepDensity`. -/
theorem stepDensity_smul (c : ℝ) (q : ℝ → ℝ) (a x : ℝ) :
    stepDensity (fun y ↦ c * q y) a x = c * stepDensity q a x := by
  rw [stepDensity_apply, stepDensity_apply, gammaMinus_smul, gammaPlus_smul, mul_add]

/-- On the uniform density `1 / 2`, `gammaMinus` never exceeds `1 / 2`. -/
theorem gammaMinus_const_half_le (a x : ℝ) :
    gammaMinus (fun _ ↦ (1 / 2 : ℝ)) a x ≤ 1 / 2 := by
  rw [gammaMinus_apply]
  split_ifs <;> norm_num

/-- On the uniform density `1 / 2`, `gammaPlus` never exceeds `1 / 2`. -/
theorem gammaPlus_const_half_le (a x : ℝ) :
    gammaPlus (fun _ ↦ (1 / 2 : ℝ)) a x ≤ 1 / 2 := by
  rw [gammaPlus_apply]
  split_ifs <;> norm_num

/-- One step of `stepDensity` applied to the uniform density `1 / 2` never exceeds `1`. -/
theorem stepDensity_const_half_le_one (a x : ℝ) :
    stepDensity (fun _ ↦ (1 / 2 : ℝ)) a x ≤ 1 := by
  rw [stepDensity_apply]
  have hm := gammaMinus_const_half_le a x
  have hp := gammaPlus_const_half_le a x
  linarith

/-- For `a ∈ [0, 1]` and `0 ≤ M`, one step of `stepDensity` satisfies `stepDensity q a x ≤ 2 * M`
whenever `0 ≤ q ≤ M` on `[-1, 1]`. -/
theorem stepDensity_le_two_mul_bound {q : ℝ → ℝ} {a M : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hM : 0 ≤ M) (hq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q y ∧ q y ≤ M) (x : ℝ) :
    stepDensity q a x ≤ 2 * M := by
  have hle : ∀ y ∈ Set.Icc (-1 : ℝ) 1, q y ≤ (2 * M) * (1 / 2 : ℝ) := fun y hy ↦ by
    linarith [(hq y hy).2]
  have h1 := stepDensity_mono hle ha x
  rw [stepDensity_smul (2 * M) (fun _ ↦ (1 / 2 : ℝ)) a x] at h1
  exact h1.trans (by nlinarith [stepDensity_const_half_le_one a x])

private lemma gammaMinus_le_of_nonneg {q : ℝ → ℝ} {a x : ℝ} (hq : 0 ≤ q (x + a)) :
    gammaMinus q a x ≤ q (x + a) := by
  rw [gammaMinus_apply]
  split_ifs <;> linarith

private lemma gammaPlus_le_of_nonneg {q : ℝ → ℝ} {a x : ℝ} (hq : 0 ≤ q (x - a)) :
    gammaPlus q a x ≤ q (x - a) := by
  rw [gammaPlus_apply]
  split_ifs <;> linarith

private lemma gammaMinus_eq_zero_of_lt {q : ℝ → ℝ} {a x : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hx : x < -1) : gammaMinus q a x = 0 := by
  rw [gammaMinus_apply]
  split_ifs with h1 h2
  · exact absurd h1.1 (not_le_of_gt hx)
  · linarith [h2.1, ha.2]
  · rfl

private lemma gammaMinus_eq_zero_of_gt {q : ℝ → ℝ} {a x : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hx : 1 - a < x) : gammaMinus q a x = 0 := by
  rw [gammaMinus_apply]
  split_ifs with h1 h2
  · linarith [h1.2, ha.1]
  · exact absurd h2.2 (not_le_of_gt hx)
  · rfl

private lemma gammaPlus_eq_zero_of_lt {q : ℝ → ℝ} {a x : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hx : x < -1 + a) : gammaPlus q a x = 0 := by
  rw [gammaPlus_apply]
  split_ifs with h1 h2
  · linarith [h1.1, ha.1]
  · exact absurd h2.1 (not_le_of_gt hx)
  · rfl

private lemma gammaPlus_eq_zero_of_gt {q : ℝ → ℝ} {a x : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hx : 1 < x) : gammaPlus q a x = 0 := by
  rw [gammaPlus_apply]
  split_ifs with h1 h2
  · exact absurd h1.2 (not_le_of_gt hx)
  · linarith [h2.2, ha.2]
  · rfl

/-- Two-step uniform density bound: if `b, b' ∈ [0, 1]` satisfy `1 < b + b'`, then
`Φ(Φ(1 / 2, b), b')(x) ≤ 1` for every `x : ℝ`. -/
theorem stepDensity_two_const_half_le_one {b b' : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hb' : b' ∈ Set.Icc (0 : ℝ) 1) (hsum : 1 < b + b') (x : ℝ) :
    stepDensity (stepDensity (fun _ ↦ (1 / 2 : ℝ)) b) b' x ≤ 1 := by
  set q₀ : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  set q₁ : ℝ → ℝ := stepDensity q₀ b
  have hq₁_nonneg : ∀ y : ℝ, 0 ≤ q₁ y := fun y ↦
    stepDensity_nonneg (fun _ _ ↦ by norm_num) hb y
  have hq₁_le : ∀ y : ℝ, q₁ y ≤ 1 := fun y ↦ stepDensity_const_half_le_one b y
  by_cases hx_low : x < -1 + b'
  · rw [stepDensity_apply, gammaPlus_eq_zero_of_lt hb' hx_low, add_zero]
    exact (gammaMinus_le_of_nonneg (hq₁_nonneg (x + b'))).trans (hq₁_le (x + b'))
  by_cases hx_high : 1 - b' < x
  · rw [stepDensity_apply, gammaMinus_eq_zero_of_gt hb' hx_high, zero_add]
    exact (gammaPlus_le_of_nonneg (hq₁_nonneg (x - b'))).trans (hq₁_le (x - b'))
  have hxl : -1 + b' ≤ x := le_of_not_gt hx_low
  have hxr : x ≤ 1 - b' := le_of_not_gt hx_high
  rcases le_total b b' with hbb' | hb'b
  · have hm_val : gammaMinus q₀ b (x - b') = 1 / 4 := by
      rw [gammaMinus_apply]
      have hcond : -1 ≤ x - b' ∧ x - b' ≤ 1 - 2 * b := ⟨by linarith, by linarith⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim]
      norm_num [q₀]
    have hp_val : gammaPlus q₀ b (x + b') = 1 / 4 := by
      rw [gammaPlus_apply]
      have hcond : -1 + 2 * b ≤ x + b' ∧ x + b' ≤ 1 := ⟨by linarith, by linarith⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim]
      norm_num [q₀]
    have hcross : gammaPlus q₀ b (x - b') + gammaMinus q₀ b (x + b') ≤ 1 / 2 := by
      rcases lt_or_ge x (-1 + b + b') with hx_lt | hx_ge
      · have hp0 : gammaPlus q₀ b (x - b') = 0 :=
          gammaPlus_eq_zero_of_lt hb (by linarith)
        rw [hp0, zero_add]
        exact gammaMinus_const_half_le b (x + b')
      · have hm0 : gammaMinus q₀ b (x + b') = 0 :=
          gammaMinus_eq_zero_of_gt hb (by linarith)
        rw [hm0, add_zero]
        exact gammaPlus_const_half_le b (x - b')
    have h2 : stepDensity q₁ b' x ≤ q₁ (x + b') + q₁ (x - b') := by
      rw [stepDensity_apply]
      exact add_le_add (gammaMinus_le_of_nonneg (hq₁_nonneg (x + b')))
        (gammaPlus_le_of_nonneg (hq₁_nonneg (x - b')))
    have hsum_q₁ : q₁ (x + b') + q₁ (x - b') =
        gammaMinus q₀ b (x - b') + gammaPlus q₀ b (x + b') +
          (gammaPlus q₀ b (x - b') + gammaMinus q₀ b (x + b')) := by
      simp only [q₁, stepDensity_apply]
      ring
    linarith
  · have hm_le : gammaMinus q₁ b' x ≤ 1 / 2 := by
      rcases le_or_gt x (1 - 2 * b') with hle | hgt
      · rw [gammaMinus_apply]
        have hcond : -1 ≤ x ∧ x ≤ 1 - 2 * b' := ⟨by linarith [hb'.1], hle⟩
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim]
        linarith [hq₁_le (x + b')]
      · have hm0 : gammaMinus q₀ b (x + b') = 0 :=
          gammaMinus_eq_zero_of_gt hb (by linarith)
        have hq₁_half : q₁ (x + b') ≤ 1 / 2 := by
          simp only [q₁, stepDensity_apply, hm0, zero_add]
          exact gammaPlus_const_half_le b (x + b')
        exact (gammaMinus_le_of_nonneg (hq₁_nonneg (x + b'))).trans hq₁_half
    have hp_le : gammaPlus q₁ b' x ≤ 1 / 2 := by
      rcases le_or_gt (-1 + 2 * b') x with hle | hgt
      · rw [gammaPlus_apply]
        have hcond : -1 + 2 * b' ≤ x ∧ x ≤ 1 := ⟨hle, by linarith [hb'.1]⟩
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim]
        linarith [hq₁_le (x - b')]
      · have hp0 : gammaPlus q₀ b (x - b') = 0 :=
          gammaPlus_eq_zero_of_lt hb (by linarith)
        have hq₁_half : q₁ (x - b') ≤ 1 / 2 := by
          simp only [q₁, stepDensity_apply, hp0, add_zero]
          exact gammaMinus_const_half_le b (x - b')
        exact (gammaPlus_le_of_nonneg (hq₁_nonneg (x - b'))).trans hq₁_half
    rw [stepDensity_apply]
    linarith

/-- Pointwise two-step density bound: for `b, b' ∈ [0, 1]` with `1 < b + b'` and `0 ≤ M`,
`Φ(Φ(q, b), b')(x) ≤ 2 * M` whenever `0 ≤ q ≤ M` on `[-1, 1]`. -/
theorem stepDensity_two_le_bound {q : ℝ → ℝ} {b b' M : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hb' : b' ∈ Set.Icc (0 : ℝ) 1) (hsum : 1 < b + b') (hM : 0 ≤ M)
    (hq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q y ∧ q y ≤ M) (x : ℝ) :
    stepDensity (stepDensity q b) b' x ≤ 2 * M := by
  have h1 : ∀ y : ℝ, stepDensity q b y ≤ (2 * M) * stepDensity (fun _ ↦ (1 / 2 : ℝ)) b y := by
    intro y
    have hmono := stepDensity_mono (q₁ := q) (q₂ := fun _ ↦ (2 * M) * (1 / 2 : ℝ))
      (fun z hz ↦ by linarith [(hq z hz).2]) hb y
    rwa [stepDensity_smul (2 * M) (fun _ ↦ (1 / 2 : ℝ)) b y] at hmono
  have h2 := stepDensity_mono (fun y _ ↦ h1 y) hb' x
  rw [stepDensity_smul (2 * M) (stepDensity (fun _ ↦ (1 / 2 : ℝ)) b) b' x] at h2
  exact h2.trans (by nlinarith [stepDensity_two_const_half_le_one hb hb' hsum x])

/-- Two-step supremum bound: for `b, b' ∈ [0, 1]` with `1 < b + b'` and a bounded-above
nonnegative function `q` on `[-1, 1]`, `sup Φ(Φ(q, b), b') ≤ 2 * sup q` on `[-1, 1]`. -/
theorem stepDensity_two_sSup_le {q : ℝ → ℝ} {b b' : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hb' : b' ∈ Set.Icc (0 : ℝ) 1) (hsum : 1 < b + b')
    (hq_nonneg : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q y)
    (hq_bdd : BddAbove (q '' Set.Icc (-1 : ℝ) 1)) :
    sSup (stepDensity (stepDensity q b) b' '' Set.Icc (-1 : ℝ) 1) ≤
      2 * sSup (q '' Set.Icc (-1 : ℝ) 1) := by
  set M : ℝ := sSup (q '' Set.Icc (-1 : ℝ) 1)
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hM_nonneg : 0 ≤ M := (hq_nonneg 0 h0).trans (le_csSup hq_bdd ⟨0, h0, rfl⟩)
  have hq_bound : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q y ∧ q y ≤ M := fun y hy ↦
    ⟨hq_nonneg y hy, le_csSup hq_bdd ⟨y, hy, rfl⟩⟩
  refine csSup_le ⟨stepDensity (stepDensity q b) b' 0, 0, h0, rfl⟩ ?_
  rintro z ⟨x, _, rfl⟩
  exact stepDensity_two_le_bound hb hb' hsum hM_nonneg hq_bound x

/-- The right-step probability `stepProbPlus a x` is nonnegative. -/
theorem stepProbPlus_nonneg (a x : ℝ) : 0 ≤ stepProbPlus a x := by
  rw [stepProbPlus_apply]
  split_ifs <;> norm_num

/-- The left-step probability `stepProbMinus a x` is nonnegative. -/
theorem stepProbMinus_nonneg (a x : ℝ) : 0 ≤ stepProbMinus a x := by
  rw [stepProbMinus_apply]
  split_ifs <;> norm_num

/-- On `[-1, 1]`, the right- and left-step probabilities sum to `1` for `a ∈ [0, 1]`. -/
theorem stepProbPlus_add_stepProbMinus {a x : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : stepProbPlus a x + stepProbMinus a x = 1 := by
  rw [stepProbPlus_apply, stepProbMinus_apply]
  rcases lt_or_ge x (-1 + a) with hlt | hge
  · have hp1 : -1 ≤ x ∧ x < -1 + a := ⟨hx.1, hlt⟩
    have hm1 : ¬ (-1 + a ≤ x ∧ x ≤ 1 - a) := fun h ↦ absurd hlt (not_lt_of_ge h.1)
    have hm2 : ¬ (1 - a < x ∧ x ≤ 1) := fun h ↦ by linarith [h.1, ha.2, hlt]
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hp1).elim,
      ite_eq_right_iff.mpr fun h ↦ (hm1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hm2 h).elim]
    norm_num
  · rcases le_or_gt x (1 - a) with hle | hgt
    · have hp1 : ¬ (-1 ≤ x ∧ x < -1 + a) := fun h ↦ absurd hge (not_le_of_gt h.2)
      have hmid : -1 + a ≤ x ∧ x ≤ 1 - a := ⟨hge, hle⟩
      rw [ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn hmid).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn hmid).elim]
      norm_num
    · have hp1 : ¬ (-1 ≤ x ∧ x < -1 + a) := fun h ↦ absurd hge (not_le_of_gt h.2)
      have hmid : ¬ (-1 + a ≤ x ∧ x ≤ 1 - a) := fun h ↦ absurd hgt (not_lt_of_ge h.2)
      have hm2 : 1 - a < x ∧ x ≤ 1 := ⟨hgt, hx.2⟩
      rw [ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hmid h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hmid h).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn hm2).elim]
      norm_num

/-- Whenever `0 < stepProbPlus a x` with `a ∈ [0, 1]`, the right-shifted point `x + a` lies in
`[-1, 1]`. -/
theorem add_mem_Icc_of_stepProbPlus_pos {a x : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hpos : 0 < stepProbPlus a x) :
    x + a ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [stepProbPlus_apply] at hpos
  split_ifs at hpos with h1 h2
  · exact ⟨by linarith [h1.1, ha.1], by linarith [h1.2, ha.2]⟩
  · exact ⟨by linarith [h2.1, ha.1], by linarith [h2.2]⟩
  · exact absurd hpos (lt_irrefl 0)

/-- Whenever `0 < stepProbMinus a x` with `a ∈ [0, 1]`, the left-shifted point `x - a` lies in
`[-1, 1]`. -/
theorem sub_mem_Icc_of_stepProbMinus_pos {a x : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hpos : 0 < stepProbMinus a x) :
    x - a ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [stepProbMinus_apply] at hpos
  split_ifs at hpos with h1 h2
  · exact ⟨by linarith [h1.1], by linarith [h1.2, ha.1]⟩
  · exact ⟨by linarith [h2.1, ha.2], by linarith [h2.2, ha.1]⟩
  · exact absurd hpos (lt_irrefl 0)

/-- `gammaMinus q a` is Borel measurable whenever `q` is measurable. -/
theorem measurable_gammaMinus {q : ℝ → ℝ} (hq : Measurable q) (a : ℝ) :
    Measurable (gammaMinus q a) := by
  simp only [gammaMinus_def]
  exact (measurable_const.mul (hq.comp (measurable_id.add_const a))).ite measurableSet_Icc
    ((hq.comp (measurable_id.add_const a)).ite measurableSet_Ioc measurable_const)

/-- `gammaPlus q a` is Borel measurable whenever `q` is measurable. -/
theorem measurable_gammaPlus {q : ℝ → ℝ} (hq : Measurable q) (a : ℝ) :
    Measurable (gammaPlus q a) := by
  simp only [gammaPlus_def]
  exact (measurable_const.mul (hq.comp (measurable_id.sub_const a))).ite measurableSet_Icc
    ((hq.comp (measurable_id.sub_const a)).ite measurableSet_Ico measurable_const)

/-- `stepDensity q a` is Borel measurable whenever `q` is measurable. -/
theorem measurable_stepDensity {q : ℝ → ℝ} (hq : Measurable q) (a : ℝ) :
    Measurable (stepDensity q a) := by
  simp only [stepDensity_def]
  exact (measurable_gammaMinus hq a).add (measurable_gammaPlus hq a)

/-- `stepProbPlus a` is Borel measurable. -/
theorem measurable_stepProbPlus (a : ℝ) : Measurable (stepProbPlus a) := by
  simp only [stepProbPlus_def]
  exact measurable_const.ite measurableSet_Ico
    (measurable_const.ite measurableSet_Icc measurable_const)

/-- `stepProbMinus a` is Borel measurable. -/
theorem measurable_stepProbMinus (a : ℝ) : Measurable (stepProbMinus a) := by
  simp only [stepProbMinus_def]
  exact measurable_const.ite measurableSet_Icc
    (measurable_const.ite measurableSet_Ioc measurable_const)

private lemma intervalIntegrable_of_measurable_bounded {g : ℝ → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) (u v : ℝ) : IntervalIntegrable g volume u v :=
  (intervalIntegrable_const (c := B)).mono_fun hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using (hB x).trans (le_abs_self B))

private lemma abs_gammaMinus_le {q : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |q x| ≤ C) (a x : ℝ) :
    |gammaMinus q a x| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg (q 0)).trans (hC 0)
  rw [gammaMinus_apply]
  split_ifs
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [hC (x + a)]
  · exact hC (x + a)
  · simpa only [abs_zero] using hC0

private lemma abs_gammaPlus_le {q : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |q x| ≤ C) (a x : ℝ) :
    |gammaPlus q a x| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg (q 0)).trans (hC 0)
  rw [gammaPlus_apply]
  split_ifs
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [hC (x - a)]
  · exact hC (x - a)
  · simpa only [abs_zero] using hC0

private lemma abs_stepProbPlus_le (a x : ℝ) : |stepProbPlus a x| ≤ 1 := by
  rw [stepProbPlus_apply]
  split_ifs <;> norm_num

private lemma abs_stepProbMinus_le (a x : ℝ) : |stepProbMinus a x| ≤ 1 := by
  rw [stepProbMinus_apply]
  split_ifs <;> norm_num

private lemma intervalIntegral_mul_gammaMinus {q f : ℝ → ℝ} {a C D : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hq : Measurable q) (hf : Measurable f)
    (hC : ∀ x, |q x| ≤ C) (hD : ∀ x, |f x| ≤ D) :
    (∫ y in (-1 : ℝ)..1, f y * gammaMinus q a y) =
      ∫ x in (-1 : ℝ)..1, (stepProbMinus a x * f (x - a)) * q x := by
  have hC0 : 0 ≤ C := (abs_nonneg (q 0)).trans (hC 0)
  have hD0 : 0 ≤ D := (abs_nonneg (f 0)).trans (hD 0)
  let g : ℝ → ℝ := fun y ↦ f y * gammaMinus q a y
  let h : ℝ → ℝ := fun x ↦ (stepProbMinus a x * f (x - a)) * q x
  have hg_meas : Measurable g := hf.mul (measurable_gammaMinus hq a)
  have hh_meas : Measurable h :=
    ((measurable_stepProbMinus a).mul (hf.comp (measurable_id.sub_const a))).mul hq
  have hg_int : ∀ u v, IntervalIntegrable g volume u v := fun u v ↦
    intervalIntegrable_of_measurable_bounded hg_meas
      (fun y ↦ by
        dsimp only [g]
        rw [abs_mul]
        exact mul_le_mul (hD y) (abs_gammaMinus_le hC a y) (abs_nonneg _) hD0) u v
  have hh_int : ∀ u v, IntervalIntegrable h volume u v := fun u v ↦
    intervalIntegrable_of_measurable_bounded hh_meas
      (fun x ↦ by
        dsimp only [h]
        rw [abs_mul, abs_mul]
        have h1 : |stepProbMinus a x| * |f (x - a)| ≤ 1 * D :=
          mul_le_mul (abs_stepProbMinus_le a x) (hD (x - a)) (abs_nonneg _) zero_le_one
        exact mul_le_mul h1 (hC x) (abs_nonneg _) (by linarith)) u v
  have hsplit_lhs :
      (∫ y in (-1 : ℝ)..1, g y) =
        (∫ y in (-1 : ℝ)..(1 - 2 * a), g y) +
          ((∫ y in (1 - 2 * a)..(1 - a), g y) + ∫ y in (1 - a)..1, g y) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg_int (1 - 2 * a) (1 - a))
      (hg_int (1 - a) 1),
      intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) (1 - 2 * a))
      (hg_int (1 - 2 * a) 1)]
  have hsplit_rhs :
      (∫ x in (-1 : ℝ)..1, h x) =
        (∫ x in (-1 : ℝ)..(-1 + a), h x) +
          ((∫ x in (-1 + a)..(1 - a), h x) + ∫ x in (1 - a)..1, h x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hh_int (-1 + a) (1 - a))
      (hh_int (1 - a) 1),
      intervalIntegral.integral_add_adjacent_intervals (hh_int (-1) (-1 + a))
      (hh_int (-1 + a) 1)]
  have hp1 :
      (∫ y in (-1 : ℝ)..(1 - 2 * a), g y) = ∫ x in (-1 + a)..(1 - a), h x := by
    have heq1 :
        (∫ y in (-1 : ℝ)..(1 - 2 * a), g y) =
          ∫ y in (-1 : ℝ)..(1 - 2 * a), ((1 / 2 : ℝ) * f ((y + a) - a)) * q (y + a) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [ha.2]) fun y hy ↦ ?_
      have hcond : -1 ≤ y ∧ y ≤ 1 - 2 * a := ⟨hy.1.le, hy.2.le⟩
      dsimp only [g]
      rw [gammaMinus_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim, add_sub_cancel_right]
      ring
    rw [heq1, intervalIntegral.integral_comp_add_right
      (fun x ↦ ((1 / 2 : ℝ) * f (x - a)) * q x) a]
    have hend : (1 - 2 * a) + a = 1 - a := by ring
    rw [hend]
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [ha.2]) fun x hx ↦ ?_
    have hcond : -1 + a ≤ x ∧ x ≤ 1 - a := ⟨hx.1.le, hx.2.le⟩
    dsimp only [h]
    rw [stepProbMinus_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim]
  have hp2 :
      (∫ y in (1 - 2 * a)..(1 - a), g y) = ∫ x in (1 - a)..1, h x := by
    have heq2 :
        (∫ y in (1 - 2 * a)..(1 - a), g y) =
          ∫ y in (1 - 2 * a)..(1 - a), f ((y + a) - a) * q (y + a) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [ha.1]) fun y hy ↦ ?_
      have hn1 : ¬ (-1 ≤ y ∧ y ≤ 1 - 2 * a) := fun h' ↦ absurd hy.1 (not_lt_of_ge h'.2)
      have h2 : 1 - 2 * a < y ∧ y ≤ 1 - a := ⟨hy.1, hy.2.le⟩
      dsimp only [g]
      rw [gammaMinus_apply, ite_eq_right_iff.mpr fun h' ↦ (hn1 h').elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn h2).elim, add_sub_cancel_right]
    rw [heq2, intervalIntegral.integral_comp_add_right (fun x ↦ f (x - a) * q x) a]
    have hstart : (1 - 2 * a) + a = 1 - a := by ring
    have hend : (1 - a) + a = 1 := by ring
    rw [hstart, hend]
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [ha.1]) fun x hx ↦ ?_
    have hn1 : ¬ (-1 + a ≤ x ∧ x ≤ 1 - a) := fun h' ↦ absurd hx.1 (not_lt_of_ge h'.2)
    have h2 : 1 - a < x ∧ x ≤ 1 := ⟨hx.1, hx.2.le⟩
    dsimp only [h]
    rw [stepProbMinus_apply, ite_eq_right_iff.mpr fun h' ↦ (hn1 h').elim,
      ite_eq_left_iff.mpr fun hn ↦ (hn h2).elim, one_mul]
  have hp3 : (∫ y in (1 - a)..1, g y) = 0 := by
    have heq3 : (∫ y in (1 - a)..1, g y) = ∫ _ in (1 - a)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [ha.1]) fun y hy ↦ ?_
      dsimp only [g]
      rw [gammaMinus_eq_zero_of_gt ha hy.1, mul_zero]
    rw [heq3, intervalIntegral.integral_zero]
  have hr1 : (∫ x in (-1 : ℝ)..(-1 + a), h x) = 0 := by
    have heq0 : (∫ x in (-1 : ℝ)..(-1 + a), h x) = ∫ _ in (-1 : ℝ)..(-1 + a), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [ha.1]) fun x hx ↦ ?_
      have hn1 : ¬ (-1 + a ≤ x ∧ x ≤ 1 - a) := fun h' ↦ absurd hx.2 (not_lt_of_ge h'.1)
      have hn2 : ¬ (1 - a < x ∧ x ≤ 1) := fun h' ↦ by linarith [hx.2, h'.1, ha.2]
      dsimp only [h]
      rw [stepProbMinus_apply, ite_eq_right_iff.mpr fun h' ↦ (hn1 h').elim,
        ite_eq_right_iff.mpr fun h' ↦ (hn2 h').elim, zero_mul, zero_mul]
    rw [heq0, intervalIntegral.integral_zero]
  rw [hsplit_lhs, hsplit_rhs, hp1, hp2, hp3, hr1]
  ring

private lemma intervalIntegral_mul_gammaPlus {q f : ℝ → ℝ} {a C D : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hq : Measurable q) (hf : Measurable f)
    (hC : ∀ x, |q x| ≤ C) (hD : ∀ x, |f x| ≤ D) :
    (∫ y in (-1 : ℝ)..1, f y * gammaPlus q a y) =
      ∫ x in (-1 : ℝ)..1, (stepProbPlus a x * f (x + a)) * q x := by
  have hC0 : 0 ≤ C := (abs_nonneg (q 0)).trans (hC 0)
  have hD0 : 0 ≤ D := (abs_nonneg (f 0)).trans (hD 0)
  let g : ℝ → ℝ := fun y ↦ f y * gammaPlus q a y
  let h : ℝ → ℝ := fun x ↦ (stepProbPlus a x * f (x + a)) * q x
  have hg_meas : Measurable g := hf.mul (measurable_gammaPlus hq a)
  have hh_meas : Measurable h :=
    ((measurable_stepProbPlus a).mul (hf.comp (measurable_id.add_const a))).mul hq
  have hg_int : ∀ u v, IntervalIntegrable g volume u v := fun u v ↦
    intervalIntegrable_of_measurable_bounded hg_meas
      (fun y ↦ by
        dsimp only [g]
        rw [abs_mul]
        exact mul_le_mul (hD y) (abs_gammaPlus_le hC a y) (abs_nonneg _) hD0) u v
  have hh_int : ∀ u v, IntervalIntegrable h volume u v := fun u v ↦
    intervalIntegrable_of_measurable_bounded hh_meas
      (fun x ↦ by
        dsimp only [h]
        rw [abs_mul, abs_mul]
        have h1 : |stepProbPlus a x| * |f (x + a)| ≤ 1 * D :=
          mul_le_mul (abs_stepProbPlus_le a x) (hD (x + a)) (abs_nonneg _) zero_le_one
        exact mul_le_mul h1 (hC x) (abs_nonneg _) (by linarith)) u v
  have hsplit_lhs :
      (∫ y in (-1 : ℝ)..1, g y) =
        (∫ y in (-1 : ℝ)..(-1 + a), g y) +
          ((∫ y in (-1 + a)..(-1 + 2 * a), g y) + ∫ y in (-1 + 2 * a)..1, g y) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg_int (-1 + a) (-1 + 2 * a))
      (hg_int (-1 + 2 * a) 1),
      intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) (-1 + a))
      (hg_int (-1 + a) 1)]
  have hsplit_rhs :
      (∫ x in (-1 : ℝ)..1, h x) =
        (∫ x in (-1 : ℝ)..(-1 + a), h x) +
          ((∫ x in (-1 + a)..(1 - a), h x) + ∫ x in (1 - a)..1, h x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hh_int (-1 + a) (1 - a))
      (hh_int (1 - a) 1),
      intervalIntegral.integral_add_adjacent_intervals (hh_int (-1) (-1 + a))
      (hh_int (-1 + a) 1)]
  have hp1 : (∫ y in (-1 : ℝ)..(-1 + a), g y) = 0 := by
    have heq1 : (∫ y in (-1 : ℝ)..(-1 + a), g y) = ∫ _ in (-1 : ℝ)..(-1 + a), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [ha.1]) fun y hy ↦ ?_
      dsimp only [g]
      rw [gammaPlus_eq_zero_of_lt ha hy.2, mul_zero]
    rw [heq1, intervalIntegral.integral_zero]
  have hp2 :
      (∫ y in (-1 + a)..(-1 + 2 * a), g y) = ∫ x in (-1 : ℝ)..(-1 + a), h x := by
    have heq2 :
        (∫ y in (-1 + a)..(-1 + 2 * a), g y) =
          ∫ y in (-1 + a)..(-1 + 2 * a), f ((y - a) + a) * q (y - a) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [ha.1]) fun y hy ↦ ?_
      have hn1 : ¬ (-1 + 2 * a ≤ y ∧ y ≤ 1) := fun h' ↦ absurd hy.2 (not_lt_of_ge h'.1)
      have h2 : -1 + a ≤ y ∧ y < -1 + 2 * a := ⟨hy.1.le, hy.2⟩
      dsimp only [g]
      rw [gammaPlus_apply, ite_eq_right_iff.mpr fun h' ↦ (hn1 h').elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn h2).elim, sub_add_cancel]
    rw [heq2, intervalIntegral.integral_comp_sub_right (fun x ↦ f (x + a) * q x) a]
    have hstart : (-1 + a) - a = -1 := by ring
    have hend : (-1 + 2 * a) - a = -1 + a := by ring
    rw [hstart, hend]
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [ha.1]) fun x hx ↦ ?_
    have hcond : -1 ≤ x ∧ x < -1 + a := ⟨hx.1.le, hx.2⟩
    dsimp only [h]
    rw [stepProbPlus_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim, one_mul]
  have hp3 :
      (∫ y in (-1 + 2 * a)..1, g y) = ∫ x in (-1 + a)..(1 - a), h x := by
    have heq3 :
        (∫ y in (-1 + 2 * a)..1, g y) =
          ∫ y in (-1 + 2 * a)..1, ((1 / 2 : ℝ) * f ((y - a) + a)) * q (y - a) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [ha.2]) fun y hy ↦ ?_
      have hcond : -1 + 2 * a ≤ y ∧ y ≤ 1 := ⟨hy.1.le, hy.2.le⟩
      dsimp only [g]
      rw [gammaPlus_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim, sub_add_cancel]
      ring
    rw [heq3, intervalIntegral.integral_comp_sub_right
      (fun x ↦ ((1 / 2 : ℝ) * f (x + a)) * q x) a]
    have hstart : (-1 + 2 * a) - a = -1 + a := by ring
    rw [hstart]
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [ha.2]) fun x hx ↦ ?_
    have hn1 : ¬ (-1 ≤ x ∧ x < -1 + a) := fun h' ↦ absurd h'.2 (not_lt_of_gt hx.1)
    have h2 : -1 + a ≤ x ∧ x ≤ 1 - a := ⟨hx.1.le, hx.2.le⟩
    dsimp only [h]
    rw [stepProbPlus_apply, ite_eq_right_iff.mpr fun h' ↦ (hn1 h').elim,
      ite_eq_left_iff.mpr fun hn ↦ (hn h2).elim]
  have hr3 : (∫ x in (1 - a)..1, h x) = 0 := by
    have heq0 : (∫ x in (1 - a)..1, h x) = ∫ _ in (1 - a)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [ha.1]) fun x hx ↦ ?_
      have hn1 : ¬ (-1 ≤ x ∧ x < -1 + a) := fun h' ↦ by linarith [hx.1, h'.2, ha.2]
      have hn2 : ¬ (-1 + a ≤ x ∧ x ≤ 1 - a) := fun h' ↦ absurd hx.1 (not_lt_of_ge h'.2)
      dsimp only [h]
      rw [stepProbPlus_apply, ite_eq_right_iff.mpr fun h' ↦ (hn1 h').elim,
        ite_eq_right_iff.mpr fun h' ↦ (hn2 h').elim, zero_mul, zero_mul]
    rw [heq0, intervalIntegral.integral_zero]
  rw [hsplit_lhs, hsplit_rhs, hp1, hp2, hp3, hr3]
  ring

/-- Adjoint integral identity relating `Φ(q, a)` to the random-walk transition kernel
`stepProbPlus`, `stepProbMinus` on `[-1, 1]`. -/
theorem intervalIntegral_stepDensity_eq {q f : ℝ → ℝ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hq : Measurable q) (hf : Measurable f) (hqb : ∃ C, ∀ x, |q x| ≤ C)
    (hfb : ∃ D, ∀ x, |f x| ≤ D) :
    (∫ y in (-1 : ℝ)..1, f y * stepDensity q a y) =
      ∫ x in (-1 : ℝ)..1, (stepProbPlus a x * f (x + a) + stepProbMinus a x * f (x - a)) * q x := by
  rcases hqb with ⟨C, hC⟩
  rcases hfb with ⟨D, hD⟩
  have hD0 : 0 ≤ D := (abs_nonneg (f 0)).trans (hD 0)
  have hgm_meas : Measurable fun y ↦ f y * gammaMinus q a y := hf.mul (measurable_gammaMinus hq a)
  have hgp_meas : Measurable fun y ↦ f y * gammaPlus q a y := hf.mul (measurable_gammaPlus hq a)
  have hpp_meas : Measurable fun x ↦ (stepProbPlus a x * f (x + a)) * q x :=
    ((measurable_stepProbPlus a).mul (hf.comp (measurable_id.add_const a))).mul hq
  have hpm_meas : Measurable fun x ↦ (stepProbMinus a x * f (x - a)) * q x :=
    ((measurable_stepProbMinus a).mul (hf.comp (measurable_id.sub_const a))).mul hq
  have hgm_int : IntervalIntegrable (fun y ↦ f y * gammaMinus q a y) volume (-1) 1 :=
    intervalIntegrable_of_measurable_bounded hgm_meas
      (fun y ↦ by
        rw [abs_mul]
        exact mul_le_mul (hD y) (abs_gammaMinus_le hC a y) (abs_nonneg _) hD0) (-1) 1
  have hgp_int : IntervalIntegrable (fun y ↦ f y * gammaPlus q a y) volume (-1) 1 :=
    intervalIntegrable_of_measurable_bounded hgp_meas
      (fun y ↦ by
        rw [abs_mul]
        exact mul_le_mul (hD y) (abs_gammaPlus_le hC a y) (abs_nonneg _) hD0) (-1) 1
  have hpp_int :
      IntervalIntegrable (fun x ↦ (stepProbPlus a x * f (x + a)) * q x) volume (-1) 1 :=
    intervalIntegrable_of_measurable_bounded hpp_meas
      (fun x ↦ by
        rw [abs_mul, abs_mul]
        have h1 : |stepProbPlus a x| * |f (x + a)| ≤ 1 * D :=
          mul_le_mul (abs_stepProbPlus_le a x) (hD (x + a)) (abs_nonneg _) zero_le_one
        exact mul_le_mul h1 (hC x) (abs_nonneg _) (by linarith)) (-1) 1
  have hpm_int :
      IntervalIntegrable (fun x ↦ (stepProbMinus a x * f (x - a)) * q x) volume (-1) 1 :=
    intervalIntegrable_of_measurable_bounded hpm_meas
      (fun x ↦ by
        rw [abs_mul, abs_mul]
        have h1 : |stepProbMinus a x| * |f (x - a)| ≤ 1 * D :=
          mul_le_mul (abs_stepProbMinus_le a x) (hD (x - a)) (abs_nonneg _) zero_le_one
        exact mul_le_mul h1 (hC x) (abs_nonneg _) (by linarith)) (-1) 1
  have h_lhs :
      (∫ y in (-1 : ℝ)..1, f y * stepDensity q a y) =
        (∫ y in (-1 : ℝ)..1, f y * gammaMinus q a y) +
          ∫ y in (-1 : ℝ)..1, f y * gammaPlus q a y := by
    simp_rw [stepDensity_apply, mul_add]
    exact intervalIntegral.integral_add hgm_int hgp_int
  have h_rhs :
      (∫ x in (-1 : ℝ)..1,
          (stepProbPlus a x * f (x + a) + stepProbMinus a x * f (x - a)) * q x) =
        (∫ x in (-1 : ℝ)..1, (stepProbPlus a x * f (x + a)) * q x) +
          ∫ x in (-1 : ℝ)..1, (stepProbMinus a x * f (x - a)) * q x := by
    simp_rw [add_mul]
    exact intervalIntegral.integral_add hpp_int hpm_int
  rw [h_lhs, h_rhs, intervalIntegral_mul_gammaMinus ha hq hf hC hD,
    intervalIntegral_mul_gammaPlus ha hq hf hC hD, add_comm]

/-- Conservation of total integral: `∫ Φ(q, a) = ∫ q` on `[-1, 1]` for `a ∈ [0, 1]`. -/
theorem intervalIntegral_stepDensity_one {q : ℝ → ℝ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hq : Measurable q) (hqb : ∃ C, ∀ x, |q x| ≤ C) :
    (∫ y in (-1 : ℝ)..1, stepDensity q a y) = ∫ x in (-1 : ℝ)..1, q x := by
  have h := intervalIntegral_stepDensity_eq (f := fun _ ↦ (1 : ℝ)) ha hq measurable_const hqb
    ⟨1, fun _ ↦ by norm_num⟩
  simp only [one_mul, mul_one] at h
  rw [h]
  refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun x hx ↦ ?_
  rw [stepProbPlus_add_stepProbMinus ha (Set.Ioo_subset_Icc_self hx), one_mul]

end Papers.arxiv_2301_08465
