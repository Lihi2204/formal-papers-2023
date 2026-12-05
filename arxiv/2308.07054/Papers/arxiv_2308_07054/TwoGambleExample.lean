module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Price, Colm Connaughton,
   "Distinguishing Risk Preferences using Repeated Gambles", arXiv:2308.07054 (v1),
   https://arxiv.org/abs/2308.07054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two-Gamble Logarithmic Decision Convergence Example

Formalizes the Section 3.2 two-gamble example (lines 256–310) of Price and Connaughton
(`arXiv:2308.07054v1`) under standard Lean axioms, comparing expected linear utility changes
against expected logarithmic utility changes as initial wealth `X → ∞`:
- Gamble 1 pays `+10` or `+100` with equal probability `1/2`, so its expected linear utility
  change is `55` independently of `X`.
- Gamble 2 pays `+x` deterministically, so a linear (growth-rate maximizing) agent prefers
  Gamble 1 over Gamble 2 if and only if `x < 55`.
- A logarithmic utility agent (`η = 1` under additive dynamics `γ = 0`) prefers Gamble 1 over
  Gamble 2 at wealth `X > 0` if and only if `X + x < √((X + 55)^2 - 2025)`.
- Because `√((X + 55)^2 - 2025) - (X + 55) → 0` as `X → +∞`, the logarithmic agent prefers
  Gamble 1 for all sufficiently large `X` whenever `x < 55`, and never strictly prefers Gamble 1
  at any `X > 0` whenever `55 ≤ x`.

## Main declarations
- `twoGambleGamble1ExpectedLinearChange`, `twoGambleGamble1ExpectedLinearChange_def`,
  `twoGambleGamble1ExpectedLinearChange_apply`, `twoGambleGamble1ExpectedLinearChange_eq`:
  expected linear utility change of Gamble 1 and its constant value `55`.
- `twoGambleLinearPrefersOne_iff`: linear preference criterion `x < 55`.
- `twoGambleGamble1ExpectedLogChange`, `twoGambleGamble1ExpectedLogChange_def`,
  `twoGambleGamble1ExpectedLogChange_apply`, `twoGambleGamble2ExpectedLogChange`,
  `twoGambleGamble2ExpectedLogChange_def`, `twoGambleGamble2ExpectedLogChange_apply`,
  `twoGambleGamble1ExpectedLogChange_eq`: expected logarithmic utility changes of Gambles 1 and 2.
- `twoGambleLogPrefersOne_iff`: exact finite-wealth logarithmic preference inequality
  `X + x < √((X + 55)^2 - 2025)`.
- `tendsto_twoGamble_sqrt_div_atTop`, `tendsto_twoGamble_sqrt_sub_atTop`: ratio and difference
  asymptotics of `√((X + 55)^2 - 2025)` as `X → +∞`.
- `twoGamble_decision_convergence_lt`, `twoGamble_decision_convergence_ge`: asymptotic alignment
  of logarithmic preferences with linear growth-rate preferences as `X → ∞`.

## Source correspondence
- Section 3.2 (lines 256–310).
-/

public section

namespace Papers.arxiv_2308_07054

open Real Filter Topology

section TwoGambleExample

/-- Expected linear utility change for Gamble 1 (paying `+10` or `+100` with equal probability
`1/2`) at wealth `X`. -/
noncomputable def twoGambleGamble1ExpectedLinearChange (X : ℝ) : ℝ :=
  (1 / 2) * ((X + 10) - X) + (1 / 2) * ((X + 100) - X)

/-- Definitional unfolding of `twoGambleGamble1ExpectedLinearChange`. -/
theorem twoGambleGamble1ExpectedLinearChange_def (X : ℝ) :
    twoGambleGamble1ExpectedLinearChange X =
      (1 / 2) * ((X + 10) - X) + (1 / 2) * ((X + 100) - X) := by
  unfold twoGambleGamble1ExpectedLinearChange; rfl

/-- Evaluation of `twoGambleGamble1ExpectedLinearChange`. -/
@[simp]
theorem twoGambleGamble1ExpectedLinearChange_apply (X : ℝ) :
    twoGambleGamble1ExpectedLinearChange X =
      (1 / 2) * ((X + 10) - X) + (1 / 2) * ((X + 100) - X) :=
  twoGambleGamble1ExpectedLinearChange_def X

/-- The expected linear utility change of Gamble 1 equals `55` independently of `X`. -/
theorem twoGambleGamble1ExpectedLinearChange_eq (X : ℝ) :
    twoGambleGamble1ExpectedLinearChange X = 55 := by
  rw [twoGambleGamble1ExpectedLinearChange_def]; ring

/-- A linear (growth-rate maximizing) agent prefers Gamble 1 over Gamble 2 (`+x`) iff `x < 55`. -/
theorem twoGambleLinearPrefersOne_iff (X x : ℝ) :
    x < twoGambleGamble1ExpectedLinearChange X ↔ x < 55 := by
  rw [twoGambleGamble1ExpectedLinearChange_eq]

/-- Expected logarithmic utility change for Gamble 1 at positive wealth `X`. -/
noncomputable def twoGambleGamble1ExpectedLogChange (X : ℝ) : ℝ :=
  (1 / 2) * Real.log (X + 10) + (1 / 2) * Real.log (X + 100) - Real.log X

/-- Definitional unfolding of `twoGambleGamble1ExpectedLogChange`. -/
theorem twoGambleGamble1ExpectedLogChange_def (X : ℝ) :
    twoGambleGamble1ExpectedLogChange X =
      (1 / 2) * Real.log (X + 10) + (1 / 2) * Real.log (X + 100) - Real.log X := by
  unfold twoGambleGamble1ExpectedLogChange; rfl

/-- Evaluation of `twoGambleGamble1ExpectedLogChange`. -/
@[simp]
theorem twoGambleGamble1ExpectedLogChange_apply (X : ℝ) :
    twoGambleGamble1ExpectedLogChange X =
      (1 / 2) * Real.log (X + 10) + (1 / 2) * Real.log (X + 100) - Real.log X :=
  twoGambleGamble1ExpectedLogChange_def X

/-- Logarithmic utility change for deterministic Gamble 2 (`+x`) at positive wealth `X`. -/
noncomputable def twoGambleGamble2ExpectedLogChange (X x : ℝ) : ℝ :=
  Real.log (X + x) - Real.log X

/-- Definitional unfolding of `twoGambleGamble2ExpectedLogChange`. -/
theorem twoGambleGamble2ExpectedLogChange_def (X x : ℝ) :
    twoGambleGamble2ExpectedLogChange X x = Real.log (X + x) - Real.log X := by
  unfold twoGambleGamble2ExpectedLogChange; rfl

/-- Evaluation of `twoGambleGamble2ExpectedLogChange`. -/
@[simp]
theorem twoGambleGamble2ExpectedLogChange_apply (X x : ℝ) :
    twoGambleGamble2ExpectedLogChange X x = Real.log (X + x) - Real.log X :=
  twoGambleGamble2ExpectedLogChange_def X x

private lemma twoGamble_prod_eq_sub_sq (X : ℝ) :
    (X + 10) * (X + 100) = (X + 55) ^ 2 - 2025 := by ring

/-- Closed-form rewrite `log(√((X + 55)^2 - 2025)) - log X` for Gamble 1's expected logarithmic
utility change when `X > 0`. -/
theorem twoGambleGamble1ExpectedLogChange_eq {X : ℝ} (hX : 0 < X) :
    twoGambleGamble1ExpectedLogChange X =
      Real.log (Real.sqrt ((X + 55) ^ 2 - 2025)) - Real.log X := by
  have h1 : 0 < X + 10 := by linarith
  have h2 : 0 < X + 100 := by linarith
  rw [twoGambleGamble1ExpectedLogChange_def, ← twoGamble_prod_eq_sub_sq,
    Real.log_sqrt (le_of_lt (mul_pos h1 h2)), Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]
  ring

/-- For `X > 0` and `X + x > 0`, a logarithmic utility agent prefers Gamble 1 over Gamble 2 iff
`X + x < √((X + 55)^2 - 2025)`. -/
theorem twoGambleLogPrefersOne_iff {X x : ℝ} (hX : 0 < X) (hXx : 0 < X + x) :
    twoGambleGamble2ExpectedLogChange X x < twoGambleGamble1ExpectedLogChange X ↔
      X + x < Real.sqrt ((X + 55) ^ 2 - 2025) := by
  have hrad_pos : 0 < (X + 55) ^ 2 - 2025 := by
    rw [← twoGamble_prod_eq_sub_sq]; exact mul_pos (by linarith) (by linarith)
  rw [twoGambleGamble2ExpectedLogChange_def, twoGambleGamble1ExpectedLogChange_eq hX,
    sub_lt_sub_iff_right, Real.log_lt_log_iff hXx (Real.sqrt_pos.mpr hrad_pos)]

/-- Ratio asymptotic `√((X + 55)^2 - 2025) / (X + 55) → 1` as `X → +∞`. -/
theorem tendsto_twoGamble_sqrt_div_atTop :
    Tendsto (fun X : ℝ ↦ Real.sqrt ((X + 55) ^ 2 - 2025) / (X + 55)) atTop (𝓝 1) := by
  have h_id : ∀ᶠ X : ℝ in atTop,
      Real.sqrt ((X + 55) ^ 2 - 2025) / (X + 55) = Real.sqrt (1 - 2025 / (X + 55) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hpos : 0 < X + 55 := by linarith
    have hsq_pos : 0 < (X + 55) ^ 2 := sq_pos_of_pos hpos
    conv_lhs => arg 2; rw [← Real.sqrt_sq (le_of_lt hpos)]
    rw [← Real.sqrt_div (by nlinarith) _]
    congr 1; field_simp [ne_of_gt hsq_pos]
  have h55 := tendsto_atTop_add_const_right atTop (55 : ℝ) tendsto_id
  have hsub : Tendsto (fun X : ℝ ↦ 1 - (2025 : ℝ) / (X + 55) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h55))
  have hc := (Real.continuous_sqrt.tendsto 1).comp hsub
  rw [Real.sqrt_one] at hc
  exact hc.congr' (h_id.mono fun _ h ↦ h.symm)

/-- Difference asymptotic `√((X + 55)^2 - 2025) - (X + 55) → 0` as `X → +∞`. -/
theorem tendsto_twoGamble_sqrt_sub_atTop :
    Tendsto (fun X : ℝ ↦ Real.sqrt ((X + 55) ^ 2 - 2025) - (X + 55)) atTop (𝓝 0) := by
  have h_id : ∀ᶠ X : ℝ in atTop,
      Real.sqrt ((X + 55) ^ 2 - 2025) - (X + 55) =
        -2025 / (Real.sqrt ((X + 55) ^ 2 - 2025) + (X + 55)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hden_pos : 0 < Real.sqrt ((X + 55) ^ 2 - 2025) + (X + 55) := by
      linarith [Real.sqrt_nonneg ((X + 55) ^ 2 - 2025)]
    rw [eq_div_iff (ne_of_gt hden_pos)]
    linear_combination Real.sq_sqrt (by nlinarith : 0 ≤ (X + 55) ^ 2 - 2025)
  have hden : Tendsto (fun X : ℝ ↦ Real.sqrt ((X + 55) ^ 2 - 2025) + (X + 55)) atTop atTop :=
    tendsto_atTop_mono (fun X ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (tendsto_atTop_add_const_right atTop 55 tendsto_id)
  exact (tendsto_const_nhds.div_atTop hden).congr' (h_id.mono fun _ h ↦ h.symm)

/-- When `x < 55`, a logarithmic utility agent strictly prefers Gamble 1 for all sufficiently
large wealth `X`. -/
theorem twoGamble_decision_convergence_lt {x : ℝ} (hx : x < 55) :
    ∀ᶠ X : ℝ in atTop,
      twoGambleGamble2ExpectedLogChange X x < twoGambleGamble1ExpectedLogChange X := by
  have hdiff := tendsto_twoGamble_sqrt_sub_atTop.eventually (eventually_gt_nhds (sub_neg.mpr hx))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-x), hdiff] with X hX hXx hd
  rw [twoGambleLogPrefersOne_iff hX (by linarith)]; linarith

/-- When `55 ≤ x`, a logarithmic utility agent never strictly prefers Gamble 1 at any positive
wealth `X > 0`. -/
theorem twoGamble_decision_convergence_ge {x : ℝ} (hx : 55 ≤ x) {X : ℝ} (hX : 0 < X) :
    twoGambleGamble1ExpectedLogChange X ≤ twoGambleGamble2ExpectedLogChange X x := by
  have hrad_pos : 0 < (X + 55) ^ 2 - 2025 := by
    rw [← twoGamble_prod_eq_sub_sq]; exact mul_pos (by linarith) (by linarith)
  have hsqrt_le : Real.sqrt ((X + 55) ^ 2 - 2025) ≤ X + x := by
    have h1 : Real.sqrt ((X + 55) ^ 2 - 2025) ≤ X + 55 := by
      rw [Real.sqrt_le_left (by linarith)]; linarith
    linarith
  rw [twoGambleGamble1ExpectedLogChange_eq hX, twoGambleGamble2ExpectedLogChange_def,
    sub_le_sub_iff_right]
  exact Real.log_le_log (Real.sqrt_pos.mpr hrad_pos) hsqrt_le

end TwoGambleExample

end Papers.arxiv_2308_07054
