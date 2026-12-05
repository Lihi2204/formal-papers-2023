module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600 (v1), https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Implicit Test-Equation Stability Function and `w = 0` Closed Form (§3.1)

Formalization of the implicit composite-trapezium test-step relation, the stability function
`P_i(z, w)`, its three-term linear recurrence, and exact `w = 0` ray stability from Section 3.1
of J. S. C. Prentice, *"Stability analysis of an implicit and explicit numerical method for Volterra
integro-differential equations with kernel $K(x, y(t), t)$"* (`arXiv:2306.12600` v1), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_12600.IsImplicitTestStep`: implicit composite-trapezium step relation
  for the test equation `y'(x) = λ (y - 1) + γ ∫_0^x y(t) dt` with `y(0) = 2`.
* `Papers.arxiv_2306_12600.implicitStabilityFn`: the recursive implicit stability function
  `P_i(z, w)` defined by `P_0(z, w) = 2` and the cumulative-sum recurrence for `i ≥ 1`.
* `Papers.arxiv_2306_12600.isImplicitTestStep_iff_eq_implicitStabilityFn`: equivalence
  between test-equation trajectories with `y 0 = 2` and `implicitStabilityFn (h * λ) (h ^ 2 * γ)`.
* `Papers.arxiv_2306_12600.implicitStabilityFn_recurrence`: the three-term linear recurrence
  `(2 - 2*z - w) * P_{i+2} = (4 - 2*z + w) * P_{i+1} - 2 * P_i`.
* `Papers.arxiv_2306_12600.implicitStabilityFn_w_zero`,
  `Papers.arxiv_2306_12600.abs_implicitStabilityFn_w_zero_lt_two`, and
  `Papers.arxiv_2306_12600.tendsto_implicitStabilityFn_w_zero`: exact geometric closed form on
  the ray `w = 0`, strict bound `|P_i(z, 0)| < 2` for `i ≥ 1`, and convergence to `1`.

## Source correspondence

* Section 3.1 (Eq. for `y_1`, `P_i(z, w)`, `P_0 = 2`, and `w = 0` ray): `IsImplicitTestStep`,
  `implicitStabilityFn`, `implicitStabilityFn_one`, `implicitDenom_pos_of_lt`,
  `implicitDenom_pos`, `implicitDenom_ne_zero`, `two_lt_implicitDenom`,
  `isImplicitTestStep_iff_eq_implicitStabilityFn`, and `implicitStabilityFn_w_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12600

open Filter
open scoped Topology

/-! ### Implicit Test-Equation Step Relation and Stability Function -/

/-- The implicit composite-trapezium step relation at index `i` for the linear test equation
`y'(x) = lam * (y - 1) + gam * ∫_0^x y(t) dt` with stepsize `h`. -/
def IsImplicitTestStep (lam gam h : ℝ) (y : ℕ → ℝ) (i : ℕ) : Prop :=
  y (i + 1) =
    y i + h * (lam * (y (i + 1) - 1)) +
      (gam * h ^ 2 / 2) *
        ((∑ j ∈ Finset.range (i + 2), 2 * y j) - y 0 - y (i + 1))

/-- Unfolding lemma for `IsImplicitTestStep`. -/
@[simp]
theorem isImplicitTestStep_def (lam gam h : ℝ) (y : ℕ → ℝ) (i : ℕ) :
    IsImplicitTestStep lam gam h y i ↔
      y (i + 1) =
        y i + h * (lam * (y (i + 1) - 1)) +
          (gam * h ^ 2 / 2) *
            ((∑ j ∈ Finset.range (i + 2), 2 * y j) - y 0 - y (i + 1)) := by
  rfl

/-- Equivalence between the factored `gam * h ^ 2 / 2` test-step equation and the unfactored
kernel form with `K(x, y, t) = gam * y`. -/
theorem isImplicitTestStep_eq_kernel_form (lam gam h : ℝ) (y : ℕ → ℝ) (i : ℕ) :
    IsImplicitTestStep lam gam h y i ↔
      y (i + 1) =
        y i + h * (lam * (y (i + 1) - 1)) +
          (h ^ 2 / 2) *
            ((∑ j ∈ Finset.range (i + 2), 2 * (gam * y j)) -
              gam * y 0 - gam * y (i + 1)) := by
  rw [isImplicitTestStep_def]
  have hsum :
      ∑ j ∈ Finset.range (i + 2), 2 * (gam * y j) =
        gam * ∑ j ∈ Finset.range (i + 2), 2 * y j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  constructor <;> intro hEq <;> linarith

private def implicitStepAux (z w : ℝ) : ℕ → ℝ × ℝ
  | 0 => (2, 2)
  | n + 1 =>
      let prev := implicitStepAux z w n
      let pNext := 2 * ((prev.1 - z - w + w * prev.2) / (2 - 2 * z - w))
      (pNext, prev.2 + pNext)

/-- The implicit stability function `P_i(z, w)` evaluated at step index `i`, defined recursively
by `P_0(z, w) = 2` and `P_{n+1}(z, w) = 2 * ((P_n(z, w) - z - w + w * ∑_{j ≤ n} P_j(z, w)) /
(2 - 2 * z - w))`. -/
def implicitStabilityFn (z w : ℝ) (i : ℕ) : ℝ :=
  (implicitStepAux z w i).1

private lemma implicitStepAux_snd_eq_sum (z w : ℝ) (n : ℕ) :
    (implicitStepAux z w n).2 = ∑ j ∈ Finset.range (n + 1), implicitStabilityFn z w j := by
  induction n with
  | zero =>
      simp [implicitStepAux, implicitStabilityFn]
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl

/-- At `i = 0`, the implicit stability function evaluates to `2`. -/
@[simp, grind =]
theorem implicitStabilityFn_zero (z w : ℝ) : implicitStabilityFn z w 0 = 2 := by
  rfl

/-- At `i = 0`, the absolute value of the implicit stability function is `2`. -/
theorem abs_implicitStabilityFn_zero (z w : ℝ) : |implicitStabilityFn z w 0| = 2 := by
  simp

/-- Recursive defining equation for `implicitStabilityFn z w (n + 1)` in terms of the prior
values `implicitStabilityFn z w j` for `j ≤ n`. -/
theorem implicitStabilityFn_succ (z w : ℝ) (n : ℕ) :
    implicitStabilityFn z w (n + 1) =
      2 * ((implicitStabilityFn z w n - z - w +
        w * ∑ j ∈ Finset.range (n + 1), implicitStabilityFn z w j) /
          (2 - 2 * z - w)) := by
  dsimp [implicitStabilityFn, implicitStepAux]
  rw [implicitStepAux_snd_eq_sum]
  rfl

/-- Explicit closed-form formula for `implicitStabilityFn z w 1`. -/
theorem implicitStabilityFn_one (z w : ℝ) :
    implicitStabilityFn z w 1 = 2 * ((2 - z + w) / (2 - 2 * z - w)) := by
  rw [implicitStabilityFn_succ, zero_add, Finset.sum_range_one, implicitStabilityFn_zero]
  ring

/-- The implicit denominator `2 - 2 * z - w` is strictly positive whenever `2 * z + w < 2`. -/
theorem implicitDenom_pos_of_lt {z w : ℝ} (hzw : 2 * z + w < 2) : 0 < 2 - 2 * z - w := by
  linarith

/-- The implicit denominator `2 - 2 * z - w` is strictly positive on the nonpositive quadrant
`z ≤ 0`, `w ≤ 0`. -/
theorem implicitDenom_pos {z w : ℝ} (hz : z ≤ 0) (hw : w ≤ 0) : 0 < 2 - 2 * z - w :=
  implicitDenom_pos_of_lt (by linarith)

/-- The implicit denominator `2 - 2 * z - w` is nonzero on the nonpositive quadrant
`z ≤ 0`, `w ≤ 0`. -/
theorem implicitDenom_ne_zero {z w : ℝ} (hz : z ≤ 0) (hw : w ≤ 0) : 2 - 2 * z - w ≠ 0 :=
  (implicitDenom_pos hz hw).ne'

/-- On the punctured nonpositive quadrant (`z ≤ 0`, `w ≤ 0`, `(z, w) ≠ (0, 0)`), the implicit
denominator strictly exceeds `2`. -/
theorem two_lt_implicitDenom {z w : ℝ} (hz : z ≤ 0) (hw : w ≤ 0) (hne : z < 0 ∨ w < 0) :
    2 < 2 - 2 * z - w := by
  rcases hne with hz' | hw' <;> linarith

/-- Step-level algebraic equivalence between `IsImplicitTestStep lam gam h y i` (given `y 0 = 2`
and a nonzero denominator) and the explicit update formula in `(z, w) = (h * lam, h ^ 2 * gam)`. -/
theorem isImplicitTestStep_iff_eq_next {lam gam h : ℝ}
    (hden : 2 - 2 * (h * lam) - h ^ 2 * gam ≠ 0) {y : ℕ → ℝ} (hy0 : y 0 = 2) (i : ℕ) :
    IsImplicitTestStep lam gam h y i ↔
      y (i + 1) =
        2 * ((y i - h * lam - h ^ 2 * gam +
          h ^ 2 * gam * ∑ j ∈ Finset.range (i + 1), y j) /
            (2 - 2 * (h * lam) - h ^ 2 * gam)) := by
  rw [isImplicitTestStep_def, Finset.sum_range_succ, hy0]
  have hsum :
      ∑ j ∈ Finset.range (i + 1), 2 * y j =
        2 * ∑ j ∈ Finset.range (i + 1), y j := by
    rw [Finset.mul_sum]
  rw [hsum]
  set S : ℝ := ∑ j ∈ Finset.range (i + 1), y j
  set z : ℝ := h * lam
  set w : ℝ := h ^ 2 * gam
  have hlin :
      h * (lam * (y (i + 1) - 1)) +
          (gam * h ^ 2 / 2) * (2 * S + 2 * y (i + 1) - 2 - y (i + 1)) =
        z * y (i + 1) - z + w * S - w + (w / 2) * y (i + 1) := by
    dsimp [z, w]
    ring
  constructor
  · intro hStep
    have h1 : y (i + 1) = y i + z * y (i + 1) - z + w * S - w + (w / 2) * y (i + 1) := by
      linarith [hStep, hlin]
    have h2 : (2 - 2 * z - w) * y (i + 1) = 2 * (y i - z - w + w * S) := by
      linarith
    apply mul_left_cancel₀ hden
    calc
      (2 - 2 * z - w) * y (i + 1) = 2 * (y i - z - w + w * S) := h2
      _ = 2 * ((2 - 2 * z - w) * ((y i - z - w + w * S) / (2 - 2 * z - w))) := by
        rw [mul_div_cancel₀ _ hden]
      _ = (2 - 2 * z - w) * (2 * ((y i - z - w + w * S) / (2 - 2 * z - w))) := by ring
  · intro hNext
    have hmul : (2 - 2 * z - w) * y (i + 1) =
        (2 - 2 * z - w) * (2 * ((y i - z - w + w * S) / (2 - 2 * z - w))) :=
      congrArg (fun t => (2 - 2 * z - w) * t) hNext
    have h2 : (2 - 2 * z - w) * y (i + 1) = 2 * (y i - z - w + w * S) := by
      calc
        (2 - 2 * z - w) * y (i + 1)
            = 2 * ((2 - 2 * z - w) * ((y i - z - w + w * S) / (2 - 2 * z - w))) := by
          linarith [hmul]
        _ = 2 * (y i - z - w + w * S) := by
          rw [mul_div_cancel₀ _ hden]
    have h1 : y (i + 1) = y i + z * y (i + 1) - z + w * S - w + (w / 2) * y (i + 1) := by
      linarith
    linarith [h1, hlin]

/-- Derivation equivalence: assuming `2 - 2 * (h * lam) - h ^ 2 * gam ≠ 0`, a sequence `y`
satisfies `y 0 = 2` and `∀ i, IsImplicitTestStep lam gam h y i` if and only if `y` coincides with
`implicitStabilityFn (h * lam) (h ^ 2 * gam)`. -/
theorem isImplicitTestStep_iff_eq_implicitStabilityFn {lam gam h : ℝ}
    (hden : 2 - 2 * (h * lam) - h ^ 2 * gam ≠ 0) {y : ℕ → ℝ} :
    (y 0 = 2 ∧ ∀ i, IsImplicitTestStep lam gam h y i) ↔
      ∀ i, y i = implicitStabilityFn (h * lam) (h ^ 2 * gam) i := by
  constructor
  · rintro ⟨hy0, hSteps⟩ i
    induction i using Nat.strong_induction_on with
    | ind n ih =>
        cases n with
        | zero => simp [hy0]
        | succ k =>
            have hk := (isImplicitTestStep_iff_eq_next hden hy0 k).1 (hSteps k)
            rw [hk, implicitStabilityFn_succ]
            have ihk : y k = implicitStabilityFn (h * lam) (h ^ 2 * gam) k :=
              ih k (Nat.lt_succ_self k)
            have ihsum :
                ∑ j ∈ Finset.range (k + 1), y j =
                  ∑ j ∈ Finset.range (k + 1), implicitStabilityFn (h * lam) (h ^ 2 * gam) j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              exact ih j (Finset.mem_range.1 hj)
            rw [ihk, ihsum]
  · intro hy
    have hy0 : y 0 = 2 := by simpa using hy 0
    refine ⟨hy0, fun i => ?_⟩
    rw [isImplicitTestStep_iff_eq_next hden hy0 i]
    rw [hy (i + 1), hy i, implicitStabilityFn_succ]
    have hsum :
        ∑ j ∈ Finset.range (i + 1), y j =
          ∑ j ∈ Finset.range (i + 1), implicitStabilityFn (h * lam) (h ^ 2 * gam) j := by
      refine Finset.sum_congr rfl fun j _ => hy j
    rw [hsum]

/-- Uniqueness of the implicit test-equation trajectory when `2 - 2 * (h * lam) - h ^ 2 * gam ≠ 0`.
-/
theorem isImplicitTestStep_unique {lam gam h : ℝ}
    (hden : 2 - 2 * (h * lam) - h ^ 2 * gam ≠ 0) {y₁ y₂ : ℕ → ℝ}
    (h₁ : y₁ 0 = 2 ∧ ∀ i, IsImplicitTestStep lam gam h y₁ i)
    (h₂ : y₂ 0 = 2 ∧ ∀ i, IsImplicitTestStep lam gam h y₂ i) (i : ℕ) :
    y₁ i = y₂ i := by
  have hy₁ := (isImplicitTestStep_iff_eq_implicitStabilityFn hden).1 h₁ i
  have hy₂ := (isImplicitTestStep_iff_eq_implicitStabilityFn hden).1 h₂ i
  exact hy₁.trans hy₂.symm

/-- At `(z, w) = (0, 0)`, the implicit stability function is identically equal to `2`. -/
@[simp]
theorem implicitStabilityFn_zero_zero (i : ℕ) : implicitStabilityFn 0 0 i = 2 := by
  induction i with
  | zero => simp
  | succ n ih =>
      rw [implicitStabilityFn_succ, ih]
      ring

/-- At `(z, w) = (0, 0)`, `|P_i(0, 0)| = 2` for every `i`. -/
theorem abs_implicitStabilityFn_zero_zero (i : ℕ) : |implicitStabilityFn 0 0 i| = 2 := by
  simp

/-! ### Three-Term Recurrence and Exact `w = 0` Closed Form -/

/-- Exact three-term linear recurrence satisfied by `implicitStabilityFn z w`:
`(2 - 2 * z - w) * P_{i+2} = (4 - 2 * z + w) * P_{i+1} - 2 * P_i` for all `i : ℕ`. -/
theorem implicitStabilityFn_recurrence {z w : ℝ} (hden : 2 - 2 * z - w ≠ 0) (i : ℕ) :
    (2 - 2 * z - w) * implicitStabilityFn z w (i + 2) =
      (4 - 2 * z + w) * implicitStabilityFn z w (i + 1) -
        2 * implicitStabilityFn z w i := by
  have h1 :
      (2 - 2 * z - w) * implicitStabilityFn z w (i + 1) =
        2 * (implicitStabilityFn z w i - z - w +
          w * ∑ j ∈ Finset.range (i + 1), implicitStabilityFn z w j) := by
    rw [implicitStabilityFn_succ]
    calc
      (2 - 2 * z - w) *
          (2 * ((implicitStabilityFn z w i - z - w +
            w * ∑ j ∈ Finset.range (i + 1), implicitStabilityFn z w j) / (2 - 2 * z - w)))
          = 2 * ((2 - 2 * z - w) *
              ((implicitStabilityFn z w i - z - w +
                w * ∑ j ∈ Finset.range (i + 1), implicitStabilityFn z w j) / (2 - 2 * z - w))) := by
        ring
      _ = 2 * (implicitStabilityFn z w i - z - w +
            w * ∑ j ∈ Finset.range (i + 1), implicitStabilityFn z w j) := by
        rw [mul_div_cancel₀ _ hden]
  have h2 :
      (2 - 2 * z - w) * implicitStabilityFn z w (i + 2) =
        2 * (implicitStabilityFn z w (i + 1) - z - w +
          w * ∑ j ∈ Finset.range (i + 2), implicitStabilityFn z w j) := by
    rw [implicitStabilityFn_succ]
    calc
      (2 - 2 * z - w) *
          (2 * ((implicitStabilityFn z w (i + 1) - z - w +
            w * ∑ j ∈ Finset.range (i + 2), implicitStabilityFn z w j) / (2 - 2 * z - w)))
          = 2 * ((2 - 2 * z - w) *
              ((implicitStabilityFn z w (i + 1) - z - w +
                w * ∑ j ∈ Finset.range (i + 2), implicitStabilityFn z w j) / (2 - 2 * z - w))) := by
        ring
      _ = 2 * (implicitStabilityFn z w (i + 1) - z - w +
            w * ∑ j ∈ Finset.range (i + 2), implicitStabilityFn z w j) := by
        rw [mul_div_cancel₀ _ hden]
  rw [Finset.sum_range_succ] at h2
  linarith

/-- Explicit formula for `implicitStabilityFn z w 2` whenever `2 - 2 * z - w ≠ 0`. -/
theorem implicitStabilityFn_two {z w : ℝ} (hden : 2 - 2 * z - w ≠ 0) :
    implicitStabilityFn z w 2 =
      ((4 - 2 * z + w) * implicitStabilityFn z w 1 - 4) / (2 - 2 * z - w) := by
  have hrec := implicitStabilityFn_recurrence hden 0
  rw [implicitStabilityFn_zero] at hrec
  apply mul_left_cancel₀ hden
  rw [mul_div_cancel₀ _ hden]
  linarith

/-- One-step recursion for `implicitStabilityFn z 0` when `1 - z ≠ 0`. -/
theorem implicitStabilityFn_w_zero_succ {z : ℝ} (hz : 1 - z ≠ 0) (n : ℕ) :
    implicitStabilityFn z 0 (n + 1) = (implicitStabilityFn z 0 n - z) / (1 - z) := by
  rw [implicitStabilityFn_succ]
  have hden : 2 - 2 * z - 0 = 2 * (1 - z) := by ring
  rw [hden]
  apply mul_left_cancel₀ hz
  have h2z : 2 * (1 - z) ≠ 0 := mul_ne_zero two_ne_zero hz
  calc
    (1 - z) *
        (2 * ((implicitStabilityFn z 0 n - z - 0 +
          0 * ∑ j ∈ Finset.range (n + 1), implicitStabilityFn z 0 j) / (2 * (1 - z))))
        = 2 * (1 - z) * ((implicitStabilityFn z 0 n - z) / (2 * (1 - z))) := by ring
    _ = implicitStabilityFn z 0 n - z := mul_div_cancel₀ _ h2z
    _ = (1 - z) * ((implicitStabilityFn z 0 n - z) / (1 - z)) := (mul_div_cancel₀ _ hz).symm

/-- Exact geometric closed form on the ray `w = 0`:
`implicitStabilityFn z 0 i = 1 + (1 - z)⁻¹ ^ i` whenever `1 - z ≠ 0`. -/
theorem implicitStabilityFn_w_zero {z : ℝ} (hz : 1 - z ≠ 0) (i : ℕ) :
    implicitStabilityFn z 0 i = 1 + (1 - z)⁻¹ ^ i := by
  induction i with
  | zero =>
      simp only [implicitStabilityFn_zero, pow_zero]
      norm_num
  | succ n ih =>
      rw [implicitStabilityFn_w_zero_succ hz n, ih, pow_succ]
      apply mul_left_cancel₀ hz
      rw [mul_div_cancel₀ _ hz]
      have hinv : (1 - z) * (1 - z)⁻¹ = 1 := mul_inv_cancel₀ hz
      calc
        1 + (1 - z)⁻¹ ^ n - z = (1 - z) + 1 * (1 - z)⁻¹ ^ n := by ring
        _ = (1 - z) + ((1 - z) * (1 - z)⁻¹) * (1 - z)⁻¹ ^ n := by rw [hinv]
        _ = (1 - z) * (1 + (1 - z)⁻¹ ^ n * (1 - z)⁻¹) := by ring

/-- For `z < 0` and `w = 0`, `1 < P_i(z, 0)` for all `i : ℕ`. -/
theorem one_lt_implicitStabilityFn_w_zero {z : ℝ} (hz : z < 0) (i : ℕ) :
    1 < implicitStabilityFn z 0 i := by
  have h1z : 1 < 1 - z := by linarith
  have hne : 1 - z ≠ 0 := by linarith
  rw [implicitStabilityFn_w_zero hne i]
  have hpos : 0 < (1 - z)⁻¹ ^ i := pow_pos (inv_pos.mpr (by linarith)) i
  linarith

/-- For `z < 0` and `w = 0`, `P_i(z, 0) < 2` for all `i ≥ 1`. -/
theorem implicitStabilityFn_w_zero_lt_two {z : ℝ} (hz : z < 0) {i : ℕ} (hi : 1 ≤ i) :
    implicitStabilityFn z 0 i < 2 := by
  have h1z : 1 < 1 - z := by linarith
  have hne : 1 - z ≠ 0 := by linarith
  rw [implicitStabilityFn_w_zero hne i]
  have hinv_lt : (1 - z)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1z
  have hinv_nonneg : 0 ≤ (1 - z)⁻¹ := (inv_pos.mpr (by linarith)).le
  have hpow_lt : (1 - z)⁻¹ ^ i < 1 := pow_lt_one₀ hinv_nonneg hinv_lt (Nat.pos_iff_ne_zero.1 hi)
  linarith

/-- For `z < 0` and `w = 0`, `|P_i(z, 0)| < 2` for all `i ≥ 1`. -/
theorem abs_implicitStabilityFn_w_zero_lt_two {z : ℝ} (hz : z < 0) {i : ℕ} (hi : 1 ≤ i) :
    |implicitStabilityFn z 0 i| < 2 := by
  have hpos : 0 < implicitStabilityFn z 0 i := by linarith [one_lt_implicitStabilityFn_w_zero hz i]
  rw [abs_of_pos hpos]
  exact implicitStabilityFn_w_zero_lt_two hz hi

/-- On the ray `w = 0` with `z < 0`, `P_i(z, 0)` converges to `1` (the `γ = 0` equilibrium of
the test equation `y' = λ(y - 1)`). -/
theorem tendsto_implicitStabilityFn_w_zero {z : ℝ} (hz : z < 0) :
    Tendsto (fun i => implicitStabilityFn z 0 i) atTop (𝓝 1) := by
  have h1z : 1 < 1 - z := by linarith
  have hne : 1 - z ≠ 0 := by linarith
  have heq : (fun i => implicitStabilityFn z 0 i) = fun i => 1 + (1 - z)⁻¹ ^ i := by
    ext i
    exact implicitStabilityFn_w_zero hne i
  rw [heq]
  have hpow : Tendsto (fun i : ℕ => (1 - z)⁻¹ ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (by linarith)).le
      (inv_lt_one_of_one_lt₀ h1z)
  simpa using tendsto_const_nhds.add hpow

end Papers.arxiv_2306_12600
