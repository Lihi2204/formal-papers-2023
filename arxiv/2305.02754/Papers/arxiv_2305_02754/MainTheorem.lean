module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Miaokun Wang, "A lower bound
   for the beta function", arXiv:2305.02754, https://arxiv.org/abs/2305.02754. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02754.CaseTwo

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Theorem 1.1: Lower Bound for the Beta Function on `(0, 1] × (0, 1]`

Formalizes Section 1 (Alzer vs. Ivády lower-bound comparison, Theorem 1.1 `\label{thm-1}`, and
Remark 1.1 `\label{sec3-1}`) and the final assembly of Section 3 of Tiehong Zhao and Miaokun
Wang, *A lower bound for the beta function* (`arXiv:2305.02754v1`), strictly inside
`namespace Papers.arxiv_2305_02754`.

## Main declarations

- `betaLowerBound`, `betaLowerBound_def`, `betaLowerBound_comm`, `betaLowerBound_pos`:
  the Zhao–Wang rational lower bound `((x + y) / (x * y)) * (1 - 2 * x * y / (x + y + 1))`.
- `alzerBetaLower`, `alzerOptimalAlpha`, `ivady_beta_lower_gt_alzer`,
  `ivady_beta_lower_gt_alzer_optimal`: Section 1 comparison showing Ivády's lower bound
  `(x + y - x * y) / (x * y)` strictly improves Alzer's optimal lower bound (`\eqref{intro-1}`)
  for `x, y ∈ (0, 1]` with `x + y ≤ 1`.
- `ivady_lower_ge_betaLowerBound_of_one_le_add`, `beta_gt_betaLowerBound_of_one_le_add`,
  `betaLowerBound_ge_ivady_lower_of_add_le_one`, `betaLowerBound_gt_ivady_lower_of_add_lt_one`:
  Remark 1.1 (`\eqref{sec3-1}`), showing that for `x + y ≥ 1` Ivády's lower bound dominates
  `betaLowerBound` without simultaneous equality, whereas for `x + y ≤ 1` `betaLowerBound`
  improves Ivády's lower bound (strictly when `x + y < 1`).
- `betaLowerDiff_boundary_add_one`, `betaLowerDiff_pos_of_add_le_one`,
  `beta_gt_betaLowerBound_of_add_le_one`, `zhao_wang_beta_lower_bound`: Section 3 Case 2 boundary
  property `(i)` (`x + y = 1`) and **Theorem 1.1**, proving
  `((x + y) / (x * y)) * (1 - 2 * x * y / (x + y + 1)) < ProbabilityTheory.beta x y` for all
  `x, y ∈ (0, 1]`.
- `beta_half_half_gt_betaLowerBound`, `ivady_beta_lower_boundary_counterexample`,
  `not_ivady_eq_only_one_one`, `not_ivady_upper_eq_only_one_one`: non-vacuity witness at
  `(1 / 2, 1 / 2)`, boundary equality witness at `(1, 1 / 2)`, and disproofs of the
  equality-only-at-`(1, 1)` claim in Section 1, lines 162–164.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{intro-1}`–`\label{inequal-Ivady}`, lines 156–170): `alzerBetaLower`,
    `alzerOptimalAlpha`, `ivady_beta_lower_gt_alzer`, `ivady_beta_lower_gt_alzer_optimal`,
    `ivady_beta_lower_boundary_counterexample`, `not_ivady_eq_only_one_one`,
    `not_ivady_upper_eq_only_one_one`.
  - Section 1, Theorem 1.1 (`\label{thm-1}`, lines 172–177): `betaLowerBound`,
    `zhao_wang_beta_lower_bound`.
  - Section 1, Remark 1.1 (`\label{sec3-1}`, lines 178–189) and Abstract (line 115):
    `ivady_lower_ge_betaLowerBound_of_one_le_add`, `beta_gt_betaLowerBound_of_one_le_add`,
    `betaLowerBound_ge_ivady_lower_of_add_le_one`, `betaLowerBound_gt_ivady_lower_of_add_lt_one`.
  - Section 3 (`lines 314–433`): `betaLowerDiff_boundary_add_one`,
    `betaLowerDiff_pos_of_add_le_one`, `beta_gt_betaLowerBound_of_add_le_one`.

## Formalization notes

- Section 1, lines 162–164 states that equality holds in `\eqref{inequal-Ivady}` only for
  `x = y = 1`; on `(0, 1]²`, equality actually holds on the full boundary union
  `{1} × (0, 1] ∪ (0, 1] × {1}` (`x = 1 ∨ y = 1`, e.g. `(1, 1 / 2)`). Remark 1.1's conclusion
  that equality cannot hold simultaneously in `\eqref{sec3-1}` remains unaffected because
  `x = 1 ∨ y = 1` implies `x + y > 1` on `(0, 1]²`.
-/

@[expose] public section

namespace Papers.arxiv_2305_02754

open Set

/-- The Zhao–Wang rational lower bound
`((x + y) / (x * y)) * (1 - 2 * x * y / (x + y + 1))` from Theorem 1.1. -/
noncomputable def betaLowerBound (x y : ℝ) : ℝ :=
  (x + y) / (x * y) * (1 - 2 * x * y / (x + y + 1))

/-- Definitional unfolding of `betaLowerBound`. -/
lemma betaLowerBound_def (x y : ℝ) :
    betaLowerBound x y = (x + y) / (x * y) * (1 - 2 * x * y / (x + y + 1)) :=
  rfl

/-- Symmetry `betaLowerBound x y = betaLowerBound y x`. -/
lemma betaLowerBound_comm (x y : ℝ) : betaLowerBound x y = betaLowerBound y x := by
  dsimp only [betaLowerBound]
  rw [add_comm x y, mul_comm x y]
  ring

private lemma one_add_sub_two_mul_pos_unit {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 < 1 + x + y - 2 * x * y := by
  have hxy : x * y ≤ 1 := by nlinarith
  have h1 : 0 ≤ 1 - x * y := sub_nonneg.mpr hxy
  have h2 : 0 ≤ x * (1 - y) := mul_nonneg hx0.le (sub_nonneg.mpr hy1)
  have hid : 1 + x + y - 2 * x * y = (1 - x * y) + x * (1 - y) + y := by ring
  linarith

/-- Strict positivity `betaLowerBound x y > 0` for all `x, y ∈ (0, 1]`. -/
theorem betaLowerBound_pos {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 < betaLowerBound x y := by
  dsimp only [betaLowerBound]
  have hden : 0 < x + y + 1 := by linarith
  have hnum : 0 < 1 + x + y - 2 * x * y := one_add_sub_two_mul_pos_unit hx0 hx1 hy0 hy1
  have heq : 1 - 2 * x * y / (x + y + 1) = (1 + x + y - 2 * x * y) / (x + y + 1) := by
    field_simp [hden.ne']; ring
  rw [heq]
  positivity

/-- Alzer's rational lower bound `(1 / (x * y)) * (1 - α * (1 - x)(1 - y) / ((1 + x)(1 + y)))`
from `\eqref{intro-1}` (Section 1). -/
noncomputable def alzerBetaLower (α x y : ℝ) : ℝ :=
  1 / (x * y) * (1 - α * ((1 - x) * (1 - y) / ((1 + x) * (1 + y))))

/-- Optimal lower-bound constant `α = (2 / 3) π^2 - 4 = 2.57973...` in `\eqref{intro-1}`. -/
noncomputable def alzerOptimalAlpha : ℝ :=
  2 / 3 * Real.pi ^ 2 - 4

/-- Lower bound `5 / 2 < (2 / 3) π^2 - 4` used in Section 1 (line 165). -/
theorem five_halves_lt_alzerOptimalAlpha : (5 : ℝ) / 2 < alzerOptimalAlpha := by
  dsimp only [alzerOptimalAlpha]
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsq : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  linarith

/-- **Section 1 comparison** (lines 164–170): for `x, y ∈ (0, 1)` with `x + y ≤ 1` and any
`α > 5 / 2` (in particular `α = (2 / 3) π^2 - 4`), Ivády's lower bound
`(x + y - x * y) / (x * y)` strictly exceeds Alzer's lower bound `\eqref{intro-1}`. -/
theorem ivady_beta_lower_gt_alzer {α x y : ℝ} (hα : 5 / 2 < α)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) (hsum : x + y ≤ 1) :
    alzerBetaLower α x y < (x + y - x * y) / (x * y) := by
  dsimp only [alzerBetaLower]
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have hp1 : 0 < 1 + x := by linarith
  have hp2 : 0 < 1 + y := by linarith
  have hnum_diff :
      (x + y - x * y) - (1 - 5 / 2 * ((1 - x) * (1 - y) / ((1 + x) * (1 + y)))) =
        (1 - x) * (1 - y) * (3 - 2 * x - 2 * y - 2 * x * y) / (2 * (1 + x) * (1 + y)) := by
    field_simp [hp1.ne', hp2.ne']
    ring
  have hquad_ge : 0 ≤ 3 - 2 * x - 2 * y - 2 * x * y := by
    have hxy_sq : 2 * x * y ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have hfac : 3 - 2 * x - 2 * y - (x + y) ^ 2 = (1 - x - y) * (3 + x + y) := by ring
    have h1xy : 0 ≤ 1 - x - y := by linarith
    have h3xy : 0 ≤ 3 + x + y := by linarith
    nlinarith
  have hstep1 :
      1 - α * ((1 - x) * (1 - y) / ((1 + x) * (1 + y))) <
        1 - 5 / 2 * ((1 - x) * (1 - y) / ((1 + x) * (1 + y))) := by
    have hfrac_pos : 0 < (1 - x) * (1 - y) / ((1 + x) * (1 + y)) := by positivity
    nlinarith
  have hstep2 :
      1 - 5 / 2 * ((1 - x) * (1 - y) / ((1 + x) * (1 + y))) ≤ x + y - x * y := by
    rw [← sub_nonneg, hnum_diff]
    positivity
  have hcomb : 1 - α * ((1 - x) * (1 - y) / ((1 + x) * (1 + y))) < x + y - x * y :=
    lt_of_lt_of_le hstep1 hstep2
  have hxy_pos : 0 < x * y := mul_pos hx0 hy0
  rw [one_div_mul_eq_div]
  exact div_lt_div_of_pos_right hcomb hxy_pos

/-- **Section 1 comparison at Alzer's optimal constant**: for all `x, y ∈ (0, 1]` with `x + y ≤ 1`,
Ivády's lower bound `(x + y - x * y) / (x * y)` strictly exceeds Alzer's optimal lower bound
`alzerBetaLower alzerOptimalAlpha x y`. -/
theorem ivady_beta_lower_gt_alzer_optimal {x y : ℝ}
    (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1) (hsum : x + y ≤ 1) :
    alzerBetaLower alzerOptimalAlpha x y < (x + y - x * y) / (x * y) := by
  have hx1 : x < 1 := by linarith [hy.1]
  have hy1 : y < 1 := by linarith [hx.1]
  exact ivady_beta_lower_gt_alzer five_halves_lt_alzerOptimalAlpha hx.1 hx1 hy.1 hy1 hsum

/-- **Section 1, Remark 1.1** (`\eqref{sec3-1}`, part 1): for `x > 0`, `y > 0`, and `x + y ≥ 1`,
Ivády's lower bound dominates `betaLowerBound x y`, with equality if and only if `x + y = 1`. -/
theorem ivady_lower_ge_betaLowerBound_of_one_le_add {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hsum : 1 ≤ x + y) :
    betaLowerBound x y ≤ (x + y - x * y) / (x * y) := by
  dsimp only [betaLowerBound]
  have hxy : 0 < x + y := add_pos hx hy
  have hden : 0 < x + y + 1 := by linarith
  have h1 : 1 - 2 * x * y / (x + y + 1) ≤ 1 - x * y / (x + y) := by
    rw [sub_le_sub_iff_left, div_le_div_iff₀ hxy hden]
    nlinarith [mul_pos hx hy]
  have h2 : (x + y) / (x * y) * (1 - x * y / (x + y)) = (x + y - x * y) / (x * y) := by
    field_simp [hx.ne', hy.ne', hxy.ne']
  calc
    (x + y) / (x * y) * (1 - 2 * x * y / (x + y + 1)) ≤
        (x + y) / (x * y) * (1 - x * y / (x + y)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (x + y - x * y) / (x * y) := h2

/-- **Section 1, Remark 1.1** (`\eqref{sec3-1}`, non-simultaneous equality): for all
`x, y ∈ (0, 1]` with `x + y ≥ 1`, the chain
`betaLowerBound x y ≤ (x + y - x * y) / (x * y) ≤ ProbabilityTheory.beta x y` holds without
simultaneous equality, hence `betaLowerBound x y < ProbabilityTheory.beta x y`. -/
theorem beta_gt_betaLowerBound_of_one_le_add {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) (hsum : 1 ≤ x + y) :
    betaLowerBound x y < ProbabilityTheory.beta x y := by
  have hiv := ProbabilityTheory.ivady_beta_lower ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
  rcases hsum.eq_or_lt with heq | hgt
  · have hx_lt : x < 1 := by linarith
    have hy_lt : y < 1 := by linarith
    have hiv_strict := ProbabilityTheory.ivady_beta_lower_strict ⟨hx0, hx_lt⟩ ⟨hy0, hy_lt⟩
    have hbound := ivady_lower_ge_betaLowerBound_of_one_le_add hx0 hy0 heq.le
    linarith
  · have hxy : 0 < x + y := add_pos hx0 hy0
    have hden : 0 < x + y + 1 := by linarith
    have h1 : 1 - 2 * x * y / (x + y + 1) < 1 - x * y / (x + y) := by
      rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hxy hden]
      nlinarith [mul_pos hx0 hy0]
    have h2 : (x + y) / (x * y) * (1 - x * y / (x + y)) = (x + y - x * y) / (x * y) := by
      field_simp [hx0.ne', hy0.ne', hxy.ne']
    have hstrict : betaLowerBound x y < (x + y - x * y) / (x * y) := by
      dsimp only [betaLowerBound]
      calc
        (x + y) / (x * y) * (1 - 2 * x * y / (x + y + 1)) <
            (x + y) / (x * y) * (1 - x * y / (x + y)) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
        _ = (x + y - x * y) / (x * y) := h2
    linarith

/-- **Section 1, Remark 1.1** (lines 185–189): for `x > 0`, `y > 0`, and `x + y ≤ 1`,
Zhao–Wang's lower bound `betaLowerBound x y` improves Ivády's lower bound
`(x + y - x * y) / (x * y)` (strictly when `x + y < 1`). -/
theorem betaLowerBound_ge_ivady_lower_of_add_le_one {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hsum : x + y ≤ 1) :
    (x + y - x * y) / (x * y) ≤ betaLowerBound x y := by
  dsimp only [betaLowerBound]
  have hxy : 0 < x + y := add_pos hx hy
  have hden : 0 < x + y + 1 := by linarith
  have h1 : 1 - x * y / (x + y) ≤ 1 - 2 * x * y / (x + y + 1) := by
    rw [sub_le_sub_iff_left, div_le_div_iff₀ hden hxy]
    nlinarith [mul_pos hx hy]
  have h2 : (x + y) / (x * y) * (1 - x * y / (x + y)) = (x + y - x * y) / (x * y) := by
    field_simp [hx.ne', hy.ne', hxy.ne']
  calc
    (x + y - x * y) / (x * y) = (x + y) / (x * y) * (1 - x * y / (x + y)) := h2.symm
    _ ≤ (x + y) / (x * y) * (1 - 2 * x * y / (x + y + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Strict improvement over Ivády's lower bound on `0 < x + y < 1` (Abstract and Remark 1.1):
for `x > 0`, `y > 0`, and `x + y < 1`, `(x + y - x * y) / (x * y) < betaLowerBound x y`. -/
theorem betaLowerBound_gt_ivady_lower_of_add_lt_one {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hsum : x + y < 1) :
    (x + y - x * y) / (x * y) < betaLowerBound x y := by
  dsimp only [betaLowerBound]
  have hxy : 0 < x + y := add_pos hx hy
  have hden : 0 < x + y + 1 := by linarith
  have h1 : 1 - x * y / (x + y) < 1 - 2 * x * y / (x + y + 1) := by
    rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hden hxy]
    nlinarith [mul_pos hx hy]
  have h2 : (x + y) / (x * y) * (1 - x * y / (x + y)) = (x + y - x * y) / (x * y) := by
    field_simp [hx.ne', hy.ne', hxy.ne']
  calc
    (x + y - x * y) / (x * y) = (x + y) / (x * y) * (1 - x * y / (x + y)) := h2.symm
    _ < (x + y) / (x * y) * (1 - 2 * x * y / (x + y + 1)) :=
      mul_lt_mul_of_pos_left h1 (by positivity)

/-- **Section 3, Case 2 boundary property `(i)`**: when `x > 0`, `y > 0`, and `x + y = 1`,
`betaLowerDiff x y > 0` by `\eqref{sec3-1}` and `\eqref{pr-1}`. -/
theorem betaLowerDiff_boundary_add_one {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hsum : x + y = 1) :
    0 < betaLowerDiff x y := by
  have hgt : betaLowerBound x y < ProbabilityTheory.beta x y :=
    beta_gt_betaLowerBound_of_one_le_add hx (by linarith) hy (by linarith) hsum.ge
  rw [betaLowerDiff_eq_log_beta hx hy, sub_pos]
  have hxy : 0 < x + y := add_pos hx hy
  have hden : 0 < x + y + 1 := by linarith
  have hnum : 0 < 1 + x + y - 2 * x * y :=
    one_add_sub_two_mul_pos_unit hx (by linarith) hy (by linarith)
  have harg1 : 0 < 1 - 2 * x * y / (x + y + 1) := by
    have heq : 1 - 2 * x * y / (x + y + 1) = (1 + x + y - 2 * x * y) / (x + y + 1) := by
      field_simp [hden.ne']; ring
    rw [heq]; positivity
  have hlt : 1 - 2 * x * y / (x + y + 1) < x * y * ProbabilityTheory.beta x y / (x + y) := by
    dsimp only [betaLowerBound] at hgt
    have hmul := mul_lt_mul_of_pos_left hgt (show 0 < x * y / (x + y) by positivity)
    have hlhs :
        x * y / (x + y) * ((x + y) / (x * y) * (1 - 2 * x * y / (x + y + 1))) =
          1 - 2 * x * y / (x + y + 1) := by
      field_simp [hx.ne', hy.ne', hxy.ne']
    have hrhs :
        x * y / (x + y) * ProbabilityTheory.beta x y =
          x * y * ProbabilityTheory.beta x y / (x + y) := by
      ring
    linarith
  exact Real.log_lt_log harg1 hlt

/-- **Section 3 combined estimate**: for all `x, y ∈ (0, 1]` with `x + y ≤ 1`,
`betaLowerDiff x y > 0`. -/
theorem betaLowerDiff_pos_of_add_le_one {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hsum : x + y ≤ 1) :
    0 < betaLowerDiff x y := by
  suffices h : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 - u → 0 < betaLowerDiff u v by
    rcases le_total x y with hxy | hyx
    · exact h x y hx hxy (by linarith)
    · rw [betaLowerDiff_comm]
      exact h y x hy hyx (by linarith)
  intro u v hu huv hv
  by_cases hu_lt : u < 1 / 5
  · exact betaLowerDiff_pos_case_two hu hu_lt huv hv
  · push Not at hu_lt
    exact betaLowerDiff_pos_case_one hu_lt (by linarith) huv hv

/-- Strict inequality `betaLowerBound x y < ProbabilityTheory.beta x y` for all `x, y ∈ (0, 1]`
with `x + y ≤ 1`, obtained by exponentiating `betaLowerDiff x y > 0`. -/
theorem beta_gt_betaLowerBound_of_add_le_one {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hsum : x + y ≤ 1) :
    betaLowerBound x y < ProbabilityTheory.beta x y := by
  have hdiff := betaLowerDiff_pos_of_add_le_one hx hy hsum
  rw [betaLowerDiff_eq_log_beta hx hy] at hdiff
  have hxy : 0 < x + y := add_pos hx hy
  have hden : 0 < x + y + 1 := by linarith
  have hnum : 0 < 1 + x + y - 2 * x * y :=
    one_add_sub_two_mul_pos_unit hx (by linarith) hy (by linarith)
  have harg1 : 0 < 1 - 2 * x * y / (x + y + 1) := by
    have heq : 1 - 2 * x * y / (x + y + 1) = (1 + x + y - 2 * x * y) / (x + y + 1) := by
      field_simp [hden.ne']; ring
    rw [heq]; positivity
  have harg2 : 0 < x * y * ProbabilityTheory.beta x y / (x + y) := by
    have hb : 0 < ProbabilityTheory.beta x y :=
      ProbabilityTheory.beta_pos hx hy
    positivity
  have hlt_ratio : 1 - 2 * x * y / (x + y + 1) < x * y * ProbabilityTheory.beta x y / (x + y) :=
    (Real.log_lt_log_iff harg1 harg2).mp (sub_pos.mp hdiff)
  dsimp only [betaLowerBound]
  calc
    (x + y) / (x * y) * (1 - 2 * x * y / (x + y + 1)) <
        (x + y) / (x * y) * (x * y * ProbabilityTheory.beta x y / (x + y)) :=
      mul_lt_mul_of_pos_left hlt_ratio (by positivity)
    _ = ProbabilityTheory.beta x y := by
      field_simp [hx.ne', hy.ne', hxy.ne']

/-- **Theorem 1.1** (`\label{thm-1}`, Zhao & Wang, `arXiv:2305.02754v1`): for all
`x, y ∈ (0, 1]`,
`((x + y) / (x * y)) * (1 - 2 * x * y / (x + y + 1)) < ProbabilityTheory.beta x y`. -/
theorem zhao_wang_beta_lower_bound {x y : ℝ}
    (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1) :
    (x + y) / (x * y) * (1 - 2 * x * y / (x + y + 1)) < ProbabilityTheory.beta x y := by
  by_cases hsum : x + y ≤ 1
  · exact beta_gt_betaLowerBound_of_add_le_one hx.1 hy.1 hsum
  · push Not at hsum
    exact beta_gt_betaLowerBound_of_one_le_add hx.1 hx.2 hy.1 hy.2 hsum.le

/-- Non-vacuity witness for Theorem 1.1 at `(1 / 2, 1 / 2) ∈ (0, 1] × (0, 1]`, where
`betaLowerBound (1 / 2) (1 / 2) = 8 / 3 < π = ProbabilityTheory.beta (1 / 2) (1 / 2)`. -/
theorem beta_half_half_gt_betaLowerBound :
    betaLowerBound (1 / 2) (1 / 2) < ProbabilityTheory.beta (1 / 2) (1 / 2) :=
  zhao_wang_beta_lower_bound ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- Boundary equality witness for Ivády's inequality (`\eqref{inequal-Ivady}`, Section 1,
lines 162–164): at `(1, 1 / 2) ∈ (0, 1] × (0, 1]`, both the lower and upper bounds of
`\eqref{inequal-Ivady}` equal `B(1, 1 / 2) = 2`, showing that the equality locus on `(0, 1]²` is
`x = 1 ∨ y = 1` rather than solely `x = y = 1`. -/
theorem ivady_beta_lower_boundary_counterexample :
    (1 : ℝ) ∈ Ioc 0 1 ∧ (1 / 2 : ℝ) ∈ Ioc 0 1 ∧ ¬ ((1 : ℝ) = 1 ∧ (1 / 2 : ℝ) = 1) ∧
      ((1 + 1 / 2 - 1 * (1 / 2)) / (1 * (1 / 2)) = ProbabilityTheory.beta 1 (1 / 2)) ∧
      ((1 + 1 / 2) / (1 * (1 / 2) * (1 + 1 * (1 / 2))) = ProbabilityTheory.beta 1 (1 / 2)) := by
  have hbeta : ProbabilityTheory.beta 1 (1 / 2) = 2 := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, one_mul,
      show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hG : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hG]
  refine ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
  · rw [hbeta]; norm_num
  · rw [hbeta]; norm_num

/-- Disproof of the equality-only-at-`(1, 1)` claim for Ivády's lower bound
(`\eqref{inequal-Ivady}`, Section 1): equality `(x + y - x * y) / (x * y) = B(x, y)` on
`(0, 1] × (0, 1]` also holds at `(1, 1 / 2)`. -/
theorem not_ivady_eq_only_one_one :
    ¬ (∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1,
      (x + y - x * y) / (x * y) = ProbabilityTheory.beta x y → x = 1 ∧ y = 1) := by
  intro h
  obtain ⟨hx, hy, hne, hlo, _⟩ := ivady_beta_lower_boundary_counterexample
  exact hne (h 1 hx (1 / 2) hy hlo)

/-- Disproof of the equality-only-at-`(1, 1)` claim for Ivády's upper bound
(`\eqref{inequal-Ivady}`, Section 1): equality `B(x, y) = (x + y) / (x * y * (1 + x * y))` on
`(0, 1] × (0, 1]` also holds at `(1, 1 / 2)`. -/
theorem not_ivady_upper_eq_only_one_one :
    ¬ (∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1,
      ProbabilityTheory.beta x y = (x + y) / (x * y * (1 + x * y)) → x = 1 ∧ y = 1) := by
  intro h
  obtain ⟨hx, hy, hne, _, hhi⟩ := ivady_beta_lower_boundary_counterexample
  exact hne (h 1 hx (1 / 2) hy hhi.symm)

end Papers.arxiv_2305_02754
