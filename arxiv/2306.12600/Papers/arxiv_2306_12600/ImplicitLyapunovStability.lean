module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600 (v2), https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2306_12600.ImplicitStability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lyapunov Contraction and Asymptotic Stability for Implicit Volterra Steps (§3.1)

Quadratic Lyapunov functional and impulse-response contraction proof for Section 3.1 of
J. S. C. Prentice, *"Stability analysis of an implicit and explicit numerical method for Volterra
integro-differential equations with kernel $K(x, y(t), t)$"* (`arXiv:2306.12600` v1), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_12600.abs_implicitStabilityFn_lt_two_of_nonpos_of_neg`: strict bound
  `|P_i(z, w)| < 2` for all `i ≥ 1` whenever `z ≤ 0` and `w < 0`.
* `Papers.arxiv_2306_12600.tendsto_implicitStabilityFn_zero`: asymptotic decay `P_i(z, w) → 0`
  as `i → ∞` for all `z ≤ 0` and `w < 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12600

open Filter
open scoped Topology

/-! ### Quadratic Lyapunov Functional and Impulse-Response Proof for `z ≤ 0`, `w < 0` -/

private def lyapB (z w x₀ x₁ y₀ y₁ : ℝ) : ℝ :=
  ((2 - 2 * z - w) * x₁ - (2 - z) * x₀) * ((2 - 2 * z - w) * y₁ - (2 - z) * y₀) +
    (z ^ 2 + 3 * z * w - 4 * w) * x₀ * y₀

private def lyapQ (z w x₀ x₁ : ℝ) : ℝ :=
  lyapB z w x₀ x₁ x₀ x₁

private def impSeq (z w : ℝ) : ℕ → ℝ
  | 0 => 1 / (2 - 2 * z - w)
  | 1 => (4 - 2 * z + w) / (2 - 2 * z - w) ^ 2
  | k + 2 =>
      ((4 - 2 * z + w) * impSeq z w (k + 1) - 2 * impSeq z w k) / (2 - 2 * z - w)

private lemma impSeq_zero (z w : ℝ) : impSeq z w 0 = 1 / (2 - 2 * z - w) := rfl

private lemma impSeq_one (z w : ℝ) :
    impSeq z w 1 = (4 - 2 * z + w) / (2 - 2 * z - w) ^ 2 := rfl

private lemma impSeq_succ_succ (z w : ℝ) (k : ℕ) :
    impSeq z w (k + 2) =
      ((4 - 2 * z + w) * impSeq z w (k + 1) - 2 * impSeq z w k) / (2 - 2 * z - w) := rfl

private lemma lyapQ_nonneg {z w : ℝ} (hz : z ≤ 0) (hw : w ≤ 0) (x₀ x₁ : ℝ) :
    0 ≤ lyapQ z w x₀ x₁ := by
  dsimp [lyapQ, lyapB]
  have hc : 0 ≤ z ^ 2 + 3 * z * w - 4 * w := by nlinarith
  have hsq₁ : 0 ≤ ((2 - 2 * z - w) * x₁ - (2 - z) * x₀) ^ 2 := sq_nonneg _
  have hsq₀ : 0 ≤ x₀ ^ 2 := sq_nonneg _
  have hterm₁ :
      ((2 - 2 * z - w) * x₁ - (2 - z) * x₀) * ((2 - 2 * z - w) * x₁ - (2 - z) * x₀) =
        ((2 - 2 * z - w) * x₁ - (2 - z) * x₀) ^ 2 := by ring
  have hterm₂ : (z ^ 2 + 3 * z * w - 4 * w) * x₀ * x₀ =
      (z ^ 2 + 3 * z * w - 4 * w) * x₀ ^ 2 := by ring
  rw [hterm₁, hterm₂]
  exact add_nonneg hsq₁ (mul_nonneg hc hsq₀)

private lemma lyapQ_step {z w : ℝ} (ha : 2 - 2 * z - w ≠ 0) (x₀ x₁ : ℝ) :
    let x₂ := ((4 - 2 * z + w) * x₁ - 2 * x₀) / (2 - 2 * z - w)
    lyapQ z w x₀ x₁ - lyapQ z w x₁ x₂ =
      (z * w) * (x₁ + x₀) ^ 2 + (2 * (-z - w) * (2 - z)) * (x₁ - x₀) ^ 2 := by
  intro x₂
  have hx₂ : (2 - 2 * z - w) * x₂ = (4 - 2 * z + w) * x₁ - 2 * x₀ := mul_div_cancel₀ _ ha
  dsimp [lyapQ, lyapB]
  rw [hx₂]
  ring

private lemma lyapQ_impSeq_antitone_step {z w : ℝ} (hz : z ≤ 0) (hw : w ≤ 0) (k : ℕ) :
    lyapQ z w (impSeq z w (k + 1)) (impSeq z w (k + 2)) ≤
      lyapQ z w (impSeq z w k) (impSeq z w (k + 1)) := by
  have ha : 2 - 2 * z - w ≠ 0 := implicitDenom_ne_zero hz hw
  have hstep := lyapQ_step ha (impSeq z w k) (impSeq z w (k + 1))
  dsimp only at hstep
  rw [← impSeq_succ_succ z w k] at hstep
  have hα : 0 ≤ z * w := mul_nonneg_of_nonpos_of_nonpos hz hw
  have hβ : 0 ≤ 2 * (-z - w) * (2 - z) := by nlinarith
  have hrhs :
      0 ≤ (z * w) * (impSeq z w (k + 1) + impSeq z w k) ^ 2 +
        (2 * (-z - w) * (2 - z)) * (impSeq z w (k + 1) - impSeq z w k) ^ 2 := by
    positivity
  linarith

private lemma lyapQ_impSeq_antitone {z w : ℝ} (hz : z ≤ 0) (hw : w ≤ 0) {m n : ℕ}
    (hmn : m ≤ n) :
    lyapQ z w (impSeq z w n) (impSeq z w (n + 1)) ≤
      lyapQ z w (impSeq z w m) (impSeq z w (m + 1)) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih => exact (lyapQ_impSeq_antitone_step hz hw k).trans ih

private lemma lyapQ_impSeq_zero {z w : ℝ} (ha : 2 - 2 * z - w ≠ 0) :
    (z * w + 2 * (-z - w) * (2 - z)) * (impSeq z w 0) ^ 2 +
      lyapQ z w (impSeq z w 0) (impSeq z w 1) = 1 := by
  have ha2 : (2 - 2 * z - w) ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hd0 : (2 - 2 * z - w) * impSeq z w 0 = 1 := by
    rw [impSeq_zero]
    exact mul_div_cancel₀ _ ha
  have hd1 : (2 - 2 * z - w) ^ 2 * impSeq z w 1 = 4 - 2 * z + w := by
    rw [impSeq_one]
    exact mul_div_cancel₀ _ ha2
  apply mul_left_cancel₀ ha2
  dsimp [lyapQ, lyapB]
  linear_combination
    (z * w + 2 * (-z - w) * (2 - z) + (2 - z) ^ 2 + (z ^ 2 + 3 * z * w - 4 * w)) *
      ((2 - 2 * z - w) * impSeq z w 0 + 1) * hd0 +
    ((2 - 2 * z - w) ^ 2 * impSeq z w 1 + (4 - 2 * z + w) -
      2 * (2 - z) * ((2 - 2 * z - w) * impSeq z w 0)) * hd1 -
    2 * (2 - z) * (4 - 2 * z + w) * hd0

private lemma lyapQ_impSeq_zero_lt_one {z w : ℝ} (hz : z ≤ 0) (hw : w < 0) :
    lyapQ z w (impSeq z w 0) (impSeq z w 1) < 1 := by
  have ha : 2 - 2 * z - w ≠ 0 := implicitDenom_ne_zero hz hw.le
  have hid := lyapQ_impSeq_zero ha
  have hd₀_sq : 0 < (impSeq z w 0) ^ 2 := by
    rw [impSeq_zero]
    exact sq_pos_of_pos (div_pos one_pos (implicitDenom_pos hz hw.le))
  have hcoef : 0 < z * w + 2 * (-z - w) * (2 - z) := by nlinarith
  have hpos : 0 < (z * w + 2 * (-z - w) * (2 - z)) * (impSeq z w 0) ^ 2 :=
    mul_pos hcoef hd₀_sq
  linarith

private lemma lincomb_recurrence {d b c₀ c₁ c₂ : ℝ} {s : ℕ → ℝ}
    (hs : ∀ k, d * s (k + 2) = b * s (k + 1) - 2 * s k) (k : ℕ) :
    let f : ℕ → ℝ := fun m => c₀ * s m + c₁ * s (m + 1) + c₂ * s (m + 2)
    d * f (k + 2) = b * f (k + 1) - 2 * f k := by
  intro f
  have h0 := hs k
  have h1 := hs (k + 1)
  have h2 := hs (k + 2)
  dsimp [f]
  linear_combination c₀ * h0 + c₁ * h1 + c₂ * h2

private lemma implicitStabilityFn_half_eq {z w : ℝ} (ha : 2 - 2 * z - w ≠ 0) (n : ℕ) :
    implicitStabilityFn z w (n + 1) / 2 =
      (z * w) * impSeq z w 0 * (impSeq z w (n + 1) + impSeq z w n) +
        (2 * (-z - w) * (2 - z)) * impSeq z w 0 * (impSeq z w (n + 1) - impSeq z w n) +
          lyapB z w (impSeq z w 0) (impSeq z w 1) (impSeq z w (n + 1)) (impSeq z w (n + 2)) := by
  let a := 2 - 2 * z - w
  let b := 4 - 2 * z + w
  let α := z * w
  let β := 2 * (-z - w) * (2 - z)
  let c := z ^ 2 + 3 * z * w - 4 * w
  let c₀ := (α - β) * impSeq z w 0
  let c₁ := (α + β + c) * impSeq z w 0 - (2 - z) * (a * impSeq z w 1 - (2 - z) * impSeq z w 0)
  let c₂ := a * (a * impSeq z w 1 - (2 - z) * impSeq z w 0)
  let R : ℕ → ℝ := fun k => c₀ * impSeq z w k + c₁ * impSeq z w (k + 1) + c₂ * impSeq z w (k + 2)
  have hR_def : ∀ k,
      α * impSeq z w 0 * (impSeq z w (k + 1) + impSeq z w k) +
        β * impSeq z w 0 * (impSeq z w (k + 1) - impSeq z w k) +
        lyapB z w (impSeq z w 0) (impSeq z w 1) (impSeq z w (k + 1)) (impSeq z w (k + 2)) =
        R k := by
    intro k
    dsimp [R, lyapB, c₀, c₁, c₂, a, α, β, c]
    ring
  rw [hR_def n]
  have himp_rec : ∀ k, a * impSeq z w (k + 2) = b * impSeq z w (k + 1) - 2 * impSeq z w k := by
    intro k
    rw [impSeq_succ_succ]
    exact mul_div_cancel₀ _ ha
  have hR_rec : ∀ k, a * R (k + 2) = b * R (k + 1) - 2 * R k :=
    fun k => lincomb_recurrence himp_rec k
  have hd0 : a * impSeq z w 0 = 1 := by
    dsimp [a]
    rw [impSeq_zero]
    exact mul_div_cancel₀ _ ha
  have hd1 : a ^ 2 * impSeq z w 1 = b := by
    dsimp [a, b]
    rw [impSeq_one]
    exact mul_div_cancel₀ _ (pow_ne_zero 2 ha)
  have hd2 : a ^ 3 * impSeq z w 2 = b ^ 2 - 2 * a := by
    have hrec := himp_rec 0
    linear_combination a ^ 2 * hrec + b * hd1 - 2 * a * hd0
  have hd3 : a ^ 4 * impSeq z w 3 = b * (b ^ 2 - 2 * a) - 2 * a * b := by
    have hrec := himp_rec 1
    linear_combination a ^ 3 * hrec + b * hd2 - 2 * a * hd1
  have hp1 : a * implicitStabilityFn z w 1 = 2 * (2 - z + w) := by
    dsimp [a]
    rw [implicitStabilityFn_one]
    calc
      (2 - 2 * z - w) * (2 * ((2 - z + w) / (2 - 2 * z - w)))
          = 2 * ((2 - 2 * z - w) * ((2 - z + w) / (2 - 2 * z - w))) := by ring
      _ = 2 * (2 - z + w) := by rw [mul_div_cancel₀ _ ha]
  have hp2 : a ^ 2 * implicitStabilityFn z w 2 = 2 * b * (2 - z + w) - 4 * a := by
    have hrec := implicitStabilityFn_recurrence ha 0
    rw [implicitStabilityFn_zero, zero_add] at hrec
    have hrec' : a * implicitStabilityFn z w 2 = b * implicitStabilityFn z w 1 - 4 := by
      dsimp [a, b]
      linarith [hrec]
    linear_combination a * hrec' + b * hp1
  have hc₀ : a * c₀ = α - β := by
    dsimp [c₀]
    calc
      a * ((α - β) * impSeq z w 0) = (α - β) * (a * impSeq z w 0) := by ring
      _ = α - β := by rw [hd0, mul_one]
  have hc₂ : c₂ = b - (2 - z) := by
    dsimp [c₂]
    calc
      a * (a * impSeq z w 1 - (2 - z) * impSeq z w 0)
          = a ^ 2 * impSeq z w 1 - (2 - z) * (a * impSeq z w 0) := by ring
      _ = b - (2 - z) := by rw [hd1, hd0, mul_one]
  have hc₁ : a * c₁ = (α + β + c) - (2 - z) * (b - (2 - z)) := by
    dsimp [c₁]
    calc
      a * ((α + β + c) * impSeq z w 0 - (2 - z) * (a * impSeq z w 1 - (2 - z) * impSeq z w 0))
          = (α + β + c) * (a * impSeq z w 0) -
              (2 - z) * (a * (a * impSeq z w 1 - (2 - z) * impSeq z w 0)) := by ring
      _ = (α + β + c) - (2 - z) * (b - (2 - z)) := by
          rw [hd0, mul_one, ← hc₂]
  have h0 : implicitStabilityFn z w 1 / 2 = R 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ha)
    have hlhs : a ^ 3 * (implicitStabilityFn z w 1 / 2) = a ^ 2 * (2 - z + w) := by
      calc
        a ^ 3 * (implicitStabilityFn z w 1 / 2)
            = a ^ 2 * (a * implicitStabilityFn z w 1) / 2 := by ring
        _ = a ^ 2 * (2 * (2 - z + w)) / 2 := by rw [hp1]
        _ = a ^ 2 * (2 - z + w) := by ring
    have hrhs : a ^ 3 * R 0 =
        (α - β) * a + ((α + β + c) - (2 - z) * (b - (2 - z))) * b +
          (b - (2 - z)) * (b ^ 2 - 2 * a) := by
      dsimp [R]
      calc
        a ^ 3 * (c₀ * impSeq z w 0 + c₁ * impSeq z w 1 + c₂ * impSeq z w 2)
            = (a * c₀) * a * (a * impSeq z w 0) + (a * c₁) * (a ^ 2 * impSeq z w 1) +
                c₂ * (a ^ 3 * impSeq z w 2) := by ring
        _ = (α - β) * a + ((α + β + c) - (2 - z) * (b - (2 - z))) * b +
              (b - (2 - z)) * (b ^ 2 - 2 * a) := by
            rw [hc₀, hc₁, hc₂, hd0, mul_one, hd1, hd2]
    rw [hlhs, hrhs]
    dsimp [a, b, α, β, c]
    ring
  have h1 : implicitStabilityFn z w 2 / 2 = R 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 ha)
    have hlhs : a ^ 4 * (implicitStabilityFn z w 2 / 2) = a ^ 2 * (b * (2 - z + w) - 2 * a) := by
      calc
        a ^ 4 * (implicitStabilityFn z w 2 / 2)
            = a ^ 2 * (a ^ 2 * implicitStabilityFn z w 2) / 2 := by ring
        _ = a ^ 2 * (2 * b * (2 - z + w) - 4 * a) / 2 := by rw [hp2]
        _ = a ^ 2 * (b * (2 - z + w) - 2 * a) := by ring
    have hrhs : a ^ 4 * R 1 =
        (α - β) * (a * b) + ((α + β + c) - (2 - z) * (b - (2 - z))) * (b ^ 2 - 2 * a) +
          (b - (2 - z)) * (b * (b ^ 2 - 2 * a) - 2 * a * b) := by
      dsimp [R]
      calc
        a ^ 4 * (c₀ * impSeq z w 1 + c₁ * impSeq z w 2 + c₂ * impSeq z w 3)
            = (a * c₀) * a * (a ^ 2 * impSeq z w 1) + (a * c₁) * (a ^ 3 * impSeq z w 2) +
                c₂ * (a ^ 4 * impSeq z w 3) := by ring
        _ = (α - β) * (a * b) + ((α + β + c) - (2 - z) * (b - (2 - z))) * (b ^ 2 - 2 * a) +
              (b - (2 - z)) * (b * (b ^ 2 - 2 * a) - 2 * a * b) := by
            rw [hc₀, hc₁, hc₂, hd1, hd2, hd3]
            ring
    rw [hlhs, hrhs]
    dsimp [a, b, α, β, c]
    ring
  induction n using Nat.strong_induction_on with
  | ind m ih =>
      match m with
      | 0 => exact h0
      | 1 => exact h1
      | k + 2 =>
          have ih1 := ih (k + 1) (by omega)
          have ih0 := ih k (by omega)
          have hP : a * (implicitStabilityFn z w (k + 3) / 2) =
              b * (implicitStabilityFn z w (k + 2) / 2) -
                2 * (implicitStabilityFn z w (k + 1) / 2) := by
            have hr := implicitStabilityFn_recurrence ha (k + 1)
            dsimp [a, b]
            linarith
          have hR := hR_rec k
          have hmul : a * (implicitStabilityFn z w (k + 3) / 2) = a * R (k + 2) := by
            rw [hP, hR, ih1, ih0]
          exact mul_left_cancel₀ ha hmul

private lemma weighted_cauchy_schwarz_four
    {w₁ w₂ w₃ w₄ a₁ a₂ a₃ a₄ x₁ x₂ x₃ x₄ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄) :
    (w₁ * a₁ * x₁ + w₂ * a₂ * x₂ + w₃ * a₃ * x₃ + w₄ * a₄ * x₄) ^ 2 ≤
      (w₁ * a₁ ^ 2 + w₂ * a₂ ^ 2 + w₃ * a₃ ^ 2 + w₄ * a₄ ^ 2) *
        (w₁ * x₁ ^ 2 + w₂ * x₂ ^ 2 + w₃ * x₃ ^ 2 + w₄ * x₄ ^ 2) := by
  have hdiff :
      (w₁ * a₁ ^ 2 + w₂ * a₂ ^ 2 + w₃ * a₃ ^ 2 + w₄ * a₄ ^ 2) *
          (w₁ * x₁ ^ 2 + w₂ * x₂ ^ 2 + w₃ * x₃ ^ 2 + w₄ * x₄ ^ 2) -
        (w₁ * a₁ * x₁ + w₂ * a₂ * x₂ + w₃ * a₃ * x₃ + w₄ * a₄ * x₄) ^ 2 =
        w₁ * w₂ * (a₁ * x₂ - a₂ * x₁) ^ 2 + w₁ * w₃ * (a₁ * x₃ - a₃ * x₁) ^ 2 +
          w₁ * w₄ * (a₁ * x₄ - a₄ * x₁) ^ 2 + w₂ * w₃ * (a₂ * x₃ - a₃ * x₂) ^ 2 +
          w₂ * w₄ * (a₂ * x₄ - a₄ * x₂) ^ 2 + w₃ * w₄ * (a₃ * x₄ - a₄ * x₃) ^ 2 := by
    ring
  have hnonneg :
      0 ≤ w₁ * w₂ * (a₁ * x₂ - a₂ * x₁) ^ 2 + w₁ * w₃ * (a₁ * x₃ - a₃ * x₁) ^ 2 +
        w₁ * w₄ * (a₁ * x₄ - a₄ * x₁) ^ 2 + w₂ * w₃ * (a₂ * x₃ - a₃ * x₂) ^ 2 +
        w₂ * w₄ * (a₂ * x₄ - a₄ * x₂) ^ 2 + w₃ * w₄ * (a₃ * x₄ - a₄ * x₃) ^ 2 := by
    positivity
  linarith

private lemma implicitStabilityFn_half_sq_le_lyapQ {z w : ℝ} (hz : z ≤ 0) (hw : w ≤ 0) (n : ℕ) :
    (implicitStabilityFn z w (n + 1) / 2) ^ 2 ≤
      lyapQ z w (impSeq z w n) (impSeq z w (n + 1)) := by
  have ha : 2 - 2 * z - w ≠ 0 := implicitDenom_ne_zero hz hw
  have hw₁ : 0 ≤ z * w := mul_nonneg_of_nonpos_of_nonpos hz hw
  have hw₂ : 0 ≤ 2 * (-z - w) * (2 - z) := by nlinarith
  have hw₃ : (0 : ℝ) ≤ 1 := zero_le_one
  have hw₄ : 0 ≤ z ^ 2 + 3 * z * w - 4 * w := by nlinarith
  let a := 2 - 2 * z - w
  let a₁ := impSeq z w 0
  let a₂ := impSeq z w 0
  let a₃ := a * impSeq z w 1 - (2 - z) * impSeq z w 0
  let a₄ := impSeq z w 0
  let x₁ := impSeq z w (n + 1) + impSeq z w n
  let x₂ := impSeq z w (n + 1) - impSeq z w n
  let x₃ := a * impSeq z w (n + 2) - (2 - z) * impSeq z w (n + 1)
  let x₄ := impSeq z w (n + 1)
  have hcs := weighted_cauchy_schwarz_four hw₁ hw₂ hw₃ hw₄
    (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄)
    (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (x₄ := x₄)
  have hlhs :
      (z * w) * a₁ * x₁ + (2 * (-z - w) * (2 - z)) * a₂ * x₂ +
        1 * a₃ * x₃ + (z ^ 2 + 3 * z * w - 4 * w) * a₄ * x₄ =
        implicitStabilityFn z w (n + 1) / 2 := by
    rw [implicitStabilityFn_half_eq ha n]
    dsimp [lyapB, a, a₁, a₂, a₃, a₄, x₁, x₂, x₃, x₄]
    ring
  have hfac₁ :
      (z * w) * a₁ ^ 2 + (2 * (-z - w) * (2 - z)) * a₂ ^ 2 +
        1 * a₃ ^ 2 + (z ^ 2 + 3 * z * w - 4 * w) * a₄ ^ 2 = 1 := by
    have h0 := lyapQ_impSeq_zero ha
    dsimp [lyapQ, lyapB] at h0
    dsimp [a, a₁, a₂, a₃, a₄]
    linarith
  have hfac₂ :
      (z * w) * x₁ ^ 2 + (2 * (-z - w) * (2 - z)) * x₂ ^ 2 +
        1 * x₃ ^ 2 + (z ^ 2 + 3 * z * w - 4 * w) * x₄ ^ 2 =
        lyapQ z w (impSeq z w n) (impSeq z w (n + 1)) := by
    have hstep := lyapQ_step ha (impSeq z w n) (impSeq z w (n + 1))
    dsimp only at hstep
    rw [← impSeq_succ_succ z w n] at hstep
    dsimp [lyapQ, lyapB] at hstep ⊢
    dsimp [a, x₁, x₂, x₃, x₄]
    linarith
  rw [hlhs, hfac₁, hfac₂, one_mul] at hcs
  exact hcs

/-- Strict stability bound for `z ≤ 0`, `w < 0`: `|P_i(z, w)| < 2` for every step `i ≥ 1`. -/
theorem abs_implicitStabilityFn_lt_two_of_nonpos_of_neg {z w : ℝ} (hz : z ≤ 0) (hw : w < 0)
    {i : ℕ} (hi : 1 ≤ i) :
    |implicitStabilityFn z w i| < 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hi)
  have hsq : (implicitStabilityFn z w (n + 1) / 2) ^ 2 < 1 := by
    calc
      (implicitStabilityFn z w (n + 1) / 2) ^ 2
          ≤ lyapQ z w (impSeq z w n) (impSeq z w (n + 1)) :=
        implicitStabilityFn_half_sq_le_lyapQ hz hw.le n
      _ ≤ lyapQ z w (impSeq z w 0) (impSeq z w 1) :=
        lyapQ_impSeq_antitone hz hw.le (Nat.zero_le n)
      _ < 1 := lyapQ_impSeq_zero_lt_one hz hw
  have habs_sq : |implicitStabilityFn z w (n + 1) / 2| ^ 2 < 1 ^ 2 := by
    simpa [sq_abs] using hsq
  have habs : |implicitStabilityFn z w (n + 1) / 2| < 1 := by
    nlinarith [abs_nonneg (implicitStabilityFn z w (n + 1) / 2)]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
  linarith

private lemma lyapQ_two_step_diff {z w : ℝ} (hz : z ≤ 0) (hw : w ≤ 0) (x₀ x₁ : ℝ) :
    let a := 2 - 2 * z - w
    let b := 4 - 2 * z + w
    let x₂ := (b * x₁ - 2 * x₀) / a
    let x₃ := (b * x₂ - 2 * x₁) / a
    2 * (-z - w) * (2 - z) * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2) ≤
      lyapQ z w x₀ x₁ - lyapQ z w x₂ x₃ := by
  intro a b x₂ x₃
  have ha : 2 - 2 * z - w ≠ 0 := implicitDenom_ne_zero hz hw
  have h1 := lyapQ_step ha x₀ x₁
  have h2 := lyapQ_step ha x₁ x₂
  dsimp only at h1 h2
  have hα : 0 ≤ z * w := mul_nonneg_of_nonpos_of_nonpos hz hw
  have hαsq : 0 ≤ (z * w) * ((x₁ + x₀) ^ 2 + (x₂ + x₁) ^ 2) := by positivity
  change 2 * (-z - w) * (2 - z) * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2) ≤
    lyapQ z w x₀ x₁ - lyapQ z w x₂ x₃
  linarith [h1, h2, hαsq]

private lemma lyapQ_le_two_step_diff_sq {z w : ℝ} (hz : z ≤ 0) (hw : w < 0) (x₀ x₁ : ℝ) :
    let a := 2 - 2 * z - w
    let b := 4 - 2 * z + w
    let x₂ := (b * x₁ - 2 * x₀) / a
    let k₀ := 2 * (a ^ 2 + (2 + 2 * w) ^ 2) / (4 * w ^ 2)
    let c := z ^ 2 + 3 * z * w - 4 * w
    let C := 2 * a ^ 2 * (2 * k₀ + 2) + (2 * (2 - z) ^ 2 + c) * k₀
    lyapQ z w x₀ x₁ ≤ C * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2) := by
  intro a b x₂ k₀ c C
  have ha : a ≠ 0 := implicitDenom_ne_zero hz hw.le
  have hw_ne : w ≠ 0 := hw.ne
  have hw2 : 0 < 4 * w ^ 2 := by positivity
  have hx₂ : a * x₂ = b * x₁ - 2 * x₀ := mul_div_cancel₀ _ ha
  have hlin : 2 * w * x₀ = a * (x₂ - x₁) - (2 + 2 * w) * (x₁ - x₀) := by
    dsimp [a, b] at hx₂ ⊢
    linarith [hx₂]
  have hx₀_bound :
      4 * w ^ 2 * x₀ ^ 2 ≤ 2 * (a ^ 2 + (2 + 2 * w) ^ 2) * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2) := by
    have hsq : (2 * w * x₀) ^ 2 = (a * (x₂ - x₁) - (2 + 2 * w) * (x₁ - x₀)) ^ 2 := by
      rw [hlin]
    have hcs :
        (a * (x₂ - x₁) - (2 + 2 * w) * (x₁ - x₀)) ^ 2 ≤
          2 * a ^ 2 * (x₂ - x₁) ^ 2 + 2 * (2 + 2 * w) ^ 2 * (x₁ - x₀) ^ 2 := by
      nlinarith [sq_nonneg (a * (x₂ - x₁) + (2 + 2 * w) * (x₁ - x₀))]
    have hmon :
        2 * a ^ 2 * (x₂ - x₁) ^ 2 + 2 * (2 + 2 * w) ^ 2 * (x₁ - x₀) ^ 2 ≤
          2 * (a ^ 2 + (2 + 2 * w) ^ 2) * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2) := by
      nlinarith [sq_nonneg (x₁ - x₀), sq_nonneg (x₂ - x₁), sq_nonneg a, sq_nonneg (2 + 2 * w)]
    nlinarith [hsq, hcs, hmon]
  have hx₀_le : x₀ ^ 2 ≤ k₀ * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2) := by
    dsimp [k₀]
    rw [← mul_div_right_comm]
    exact (le_div_iff₀ hw2).2 (by linarith [hx₀_bound])
  have hx₁_le : x₁ ^ 2 ≤ (2 * k₀ + 2) * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2) := by
    have h1 : x₁ ^ 2 ≤ 2 * x₀ ^ 2 + 2 * (x₁ - x₀) ^ 2 := by
      nlinarith [sq_nonneg (x₁ - 2 * x₀)]
    have h2 : 0 ≤ (x₂ - x₁) ^ 2 := sq_nonneg _
    nlinarith [h1, h2, hx₀_le]
  have hQ_le : lyapQ z w x₀ x₁ ≤ 2 * a ^ 2 * x₁ ^ 2 + (2 * (2 - z) ^ 2 + c) * x₀ ^ 2 := by
    dsimp [lyapQ, lyapB, a, c]
    have hsq :
        ((2 - 2 * z - w) * x₁ - (2 - z) * x₀) ^ 2 ≤
          2 * (2 - 2 * z - w) ^ 2 * x₁ ^ 2 + 2 * (2 - z) ^ 2 * x₀ ^ 2 := by
      nlinarith [sq_nonneg ((2 - 2 * z - w) * x₁ + (2 - z) * x₀)]
    nlinarith [hsq]
  have ha2 : 0 ≤ 2 * a ^ 2 := by positivity
  have hc2 : 0 ≤ 2 * (2 - z) ^ 2 + c := by
    dsimp [c]
    nlinarith
  have hmul1 :
      2 * a ^ 2 * x₁ ^ 2 ≤ 2 * a ^ 2 * ((2 * k₀ + 2) * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2)) :=
    mul_le_mul_of_nonneg_left hx₁_le ha2
  have hmul0 :
      (2 * (2 - z) ^ 2 + c) * x₀ ^ 2 ≤
        (2 * (2 - z) ^ 2 + c) * (k₀ * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2)) :=
    mul_le_mul_of_nonneg_left hx₀_le hc2
  dsimp [C]
  linarith

private lemma lyapQ_two_step_contraction {z w : ℝ} (hz : z ≤ 0) (hw : w < 0) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ k, lyapQ z w (impSeq z w (k + 2)) (impSeq z w (k + 3)) ≤
        θ * lyapQ z w (impSeq z w k) (impSeq z w (k + 1)) := by
  let a := 2 - 2 * z - w
  let k₀ := 2 * (a ^ 2 + (2 + 2 * w) ^ 2) / (4 * w ^ 2)
  let c := z ^ 2 + 3 * z * w - 4 * w
  let C := 2 * a ^ 2 * (2 * k₀ + 2) + (2 * (2 - z) ^ 2 + c) * k₀
  let β := 2 * (-z - w) * (2 - z)
  have hw_ne : w ≠ 0 := hw.ne
  have ha_pos : 0 < 2 - 2 * z - w := implicitDenom_pos hz hw.le
  have hk₀_pos : 0 < k₀ := by
    dsimp [k₀, a]
    positivity
  have hC_pos : 0 < C := by
    dsimp [C, c, a]
    have ha2 : 0 < 2 * (2 - 2 * z - w) ^ 2 := by positivity
    have h2k : 0 < 2 * k₀ + 2 := by linarith
    have hc_nonneg : 0 ≤ 2 * (2 - z) ^ 2 + (z ^ 2 + 3 * z * w - 4 * w) := by nlinarith
    have h1 : 0 < 2 * (2 - 2 * z - w) ^ 2 * (2 * k₀ + 2) := mul_pos ha2 h2k
    have h2 : 0 ≤ (2 * (2 - z) ^ 2 + (z ^ 2 + 3 * z * w - 4 * w)) * k₀ :=
      mul_nonneg hc_nonneg hk₀_pos.le
    linarith
  have hβ_pos : 0 < β := by
    dsimp [β]
    nlinarith
  let θ := 1 - β / C
  have hθ_lt : θ < 1 := by
    dsimp [θ]
    linarith [div_pos hβ_pos hC_pos]
  have hstep_gen : ∀ x₀ x₁ : ℝ,
      let b := 4 - 2 * z + w
      let x₂ := (b * x₁ - 2 * x₀) / a
      let x₃ := (b * x₂ - 2 * x₁) / a
      lyapQ z w x₂ x₃ ≤ θ * lyapQ z w x₀ x₁ := by
    intro x₀ x₁ b x₂ x₃
    have hdiff : β * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2) ≤ lyapQ z w x₀ x₁ - lyapQ z w x₂ x₃ := by
      simpa [a, b, β, x₂, x₃] using lyapQ_two_step_diff hz hw.le x₀ x₁
    have hle : lyapQ z w x₀ x₁ ≤ C * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2) := by
      simpa [a, b, k₀, c, C, x₂] using lyapQ_le_two_step_diff_sq hz hw x₀ x₁
    have hβC : (β / C) * lyapQ z w x₀ x₁ ≤ β * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2) := by
      have hdiv : lyapQ z w x₀ x₁ / C ≤ (x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2 :=
        (div_le_iff₀ hC_pos).2 (by rw [mul_comm]; exact hle)
      have hmul := mul_le_mul_of_nonneg_left hdiv hβ_pos.le
      calc
        (β / C) * lyapQ z w x₀ x₁ = β * (lyapQ z w x₀ x₁ / C) := by ring
        _ ≤ β * ((x₁ - x₀) ^ 2 + (x₂ - x₁) ^ 2) := hmul
    dsimp [θ]
    linarith [hdiff, hβC]
  have hθ_nonneg : 0 ≤ θ := by
    have h10 := hstep_gen 1 0
    dsimp only at h10
    have hQ_pos : 0 < lyapQ z w 1 0 := by
      dsimp [lyapQ, lyapB]
      have h1 : 0 ≤ ((2 - 2 * z - w) * 0 - (2 - z) * 1) *
          ((2 - 2 * z - w) * 0 - (2 - z) * 1) := by nlinarith
      have hc : 0 < z ^ 2 + 3 * z * w - 4 * w := by nlinarith
      linarith
    let b := 4 - 2 * z + w
    let x₂ := (b * 0 - 2 * 1) / a
    let x₃ := (b * x₂ - 2 * 0) / a
    have hQ23_nonneg : 0 ≤ lyapQ z w x₂ x₃ := lyapQ_nonneg hz hw.le x₂ x₃
    have hmul : 0 ≤ θ * lyapQ z w 1 0 := hQ23_nonneg.trans h10
    exact nonneg_of_mul_nonneg_left hmul hQ_pos
  refine ⟨θ, hθ_nonneg, hθ_lt, fun k => ?_⟩
  have hk := hstep_gen (impSeq z w k) (impSeq z w (k + 1))
  dsimp only at hk
  simpa [a, ← impSeq_succ_succ z w k, ← impSeq_succ_succ z w (k + 1)] using hk

private lemma tendsto_lyapQ_impSeq_zero {z w : ℝ} (hz : z ≤ 0) (hw : w < 0) :
    Tendsto (fun n => lyapQ z w (impSeq z w n) (impSeq z w (n + 1))) atTop (𝓝 0) := by
  obtain ⟨θ, hθ0, hθ1, hstep⟩ := lyapQ_two_step_contraction hz hw
  have hQ0 : lyapQ z w (impSeq z w 0) (impSeq z w 1) ≤ 1 := (lyapQ_impSeq_zero_lt_one hz hw).le
  have hbound : ∀ m : ℕ,
      lyapQ z w (impSeq z w (2 * m)) (impSeq z w (2 * m + 1)) ≤ θ ^ m := by
    intro m
    induction m with
    | zero => simpa using hQ0
    | succ m ih =>
        have hstepm := hstep (2 * m)
        have hmul : θ * lyapQ z w (impSeq z w (2 * m)) (impSeq z w (2 * m + 1)) ≤ θ * θ ^ m :=
          mul_le_mul_of_nonneg_left ih hθ0
        calc
          lyapQ z w (impSeq z w (2 * (m + 1))) (impSeq z w (2 * (m + 1) + 1))
              = lyapQ z w (impSeq z w (2 * m + 2)) (impSeq z w (2 * m + 3)) := by ring_nf
          _ ≤ θ * lyapQ z w (impSeq z w (2 * m)) (impSeq z w (2 * m + 1)) := hstepm
          _ ≤ θ * θ ^ m := hmul
          _ = θ ^ (m + 1) := by ring
  have hbound_all : ∀ n : ℕ,
      lyapQ z w (impSeq z w n) (impSeq z w (n + 1)) ≤ θ ^ (n / 2) := by
    intro n
    have hanti :
        lyapQ z w (impSeq z w n) (impSeq z w (n + 1)) ≤
          lyapQ z w (impSeq z w (2 * (n / 2))) (impSeq z w (2 * (n / 2) + 1)) :=
      lyapQ_impSeq_antitone hz hw.le (by omega)
    exact hanti.trans (hbound (n / 2))
  have hpow : Tendsto (fun m : ℕ => θ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
  have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun n hn => by omega⟩
  have hpow_div : Tendsto (fun n : ℕ => θ ^ (n / 2)) atTop (𝓝 0) := hpow.comp hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_div
    (fun n => lyapQ_nonneg hz hw.le _ _) hbound_all

/-- For all `z ≤ 0` and `w < 0`, the implicit stability function converges to `0` as `i → ∞`. -/
theorem tendsto_implicitStabilityFn_zero {z w : ℝ} (hz : z ≤ 0) (hw : w < 0) :
    Tendsto (implicitStabilityFn z w) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hlimQ := tendsto_lyapQ_impSeq_zero hz hw
  have hlim_sq : Tendsto (fun n => (implicitStabilityFn z w (n + 1) / 2) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimQ
      (fun n => sq_nonneg _) (fun n => implicitStabilityFn_half_sq_le_lyapQ hz hw.le n)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < (ε / 2) ^ 2 := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim_sq) ((ε / 2) ^ 2) hε2
  refine ⟨N, fun n hn => ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdist
  rw [Real.dist_eq, sub_zero]
  have hsq : (implicitStabilityFn z w (n + 1)) ^ 2 < ε ^ 2 := by linarith
  have habs : |implicitStabilityFn z w (n + 1)| ^ 2 < ε ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (implicitStabilityFn z w (n + 1))]

end Papers.arxiv_2306_12600
