module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodor Cimpeanu, Luis Moniz Pereira, The
   Anh Han, "The evolutionary advantage of guilt: co-evolution of social and non-social guilt in
   structured populations", arXiv:2302.09859 (v1), https://arxiv.org/abs/2302.09859. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09859.Defs
public import PaperLib.Optimization.GameTheory.EvolutionaryGame.FixationDynamics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Risk-Dominance Conditions for Social and Non-Social Guilt

This module formalizes Section 4.1 ("Risk dominance of guilt-prone strategies", lines 417–442) of
`arXiv:2302.09859v2` on `GameTheory.RiskDominates`:

- **Pairwise risk-dominance criteria for `DGCS`** (`Equations (6)–(8)`):
  - `riskDominates_DGCS_DGDS_iff` & `riskDominates_DGCS_DGDS_donation_iff` (Equation (6), line 422):
    `DGCS` risk-dominates `DGDS` iff `γ + γ_s > (T - R + P - S) / 2` (`= c` in the Donation game).
  - `riskDominates_DGCS_C_iff` & `riskDominates_DGCS_C_donation_iff` (line 424): reverse inequality
    `γ + γ_s < (T - R + P - S) / 2` (`= c`), together with `riskDominates_C_DGCS_iff`.
  - `riskDominates_DGCS_DGDN_iff` & `riskDominates_DGCS_DGDN_donation_iff` (Equation (7), line 427):
    `DGCS` risk-dominates `DGDN` iff `(Ω - 1) * γ - γ_s > (Ω - 1) * (T - R + P - S) / 2`
    (`= (Ω - 1) * c`).
  - `riskDominates_DGCS_DGDS_of_DGDN` & `gamma_gt_cost_of_riskDominates_DGCS_DGDN` (lines 429–430):
    subsumption of Equation (6) by Equation (7) and necessity of `γ > (T - R + P - S) / 2` (`γ > c`)
    whenever `2 ≤ Ω` and `0 ≤ γ_s`.
  - `riskDominates_DGCS_D_iff` & `riskDominates_DGCS_D_donation_iff` (Equation (8)
    `\label{equation:riskDGCSvsD}`, line 435): `DGCS` risk-dominates `D` iff
    `γ + (Ω + 1) * γ_s < (Ω - 1) * (R - P)` (`= (Ω - 1) * (b - c)`).
- **Direct competition between `DGCN`, `DGCS`, and `D`, and evolutionary cycles** (lines 437–440):
  - `riskDominates_DGCN_DGCS_iff` & `neutral_DGCN_DGCS_iff`: `DGCN` risk-dominates `DGCS` iff
    `0 < γ_s`, and they are neutral in pairwise payoff sum iff `γ_s = 0`.
  - `riskDominates_D_DGCN`: in any Iterated Prisoner's Dilemma (`2 ≤ Ω`, `T > R > P > S`,
    `0 ≤ γ`), `D` unconditionally risk-dominates `DGCN` (and `DGCN` never risk-dominates `D`).
  - `cyclic_riskDominance_DGCS_D_DGCN`: rock-paper-scissors risk-dominance cycle
    `DGCS ≻ D ≻ DGCN ≻ DGCS` whenever `0 < γ_s` and Equation (8) holds, plus monotonicity of
    Equation (8) in benefit `b`.
- **Simultaneous viability of `DGCS` against all defective strategies** (lines 441–442):
  - `riskDominates_DGCS_all_defective_iff`: `DGCS` simultaneously risk-dominates `D`, `DGDN`, and
    `DGDS` iff Equations (7) and (8) both hold.
  - `gamma_s_lt_bound_of_all_defective_nonneg_gamma` &
    `exists_gamma_riskDominates_DGCS_all_defective_iff`: under `0 ≤ γ`, Equation (8) yields the
    upper bound `γ_s < (Ω - 1) * (R - P) / (Ω + 1)` (`= (Ω - 1) * (b - c) / (Ω + 1)`), while
    combining `γ > c + γ_s / (Ω - 1)` from Equation (7) with Equation (8) yields the exact
    feasibility threshold `(Ω ^ 2) * γ_s < (Ω - 1) * ((Ω - 1) * (R - P) - (T - R + P - S) / 2)`
    (with an explicit Donation-game counterexample to sufficiency of the looser `γ = 0` bound at
    `Ω = 2, b = 3, c = 1, γ_s = 1 / 2`, documented in `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2302_09859.stageCoopCost`,
  `Papers.arxiv_2302_09859.riskDominates_DGCS_DGDS_iff`,
  `Papers.arxiv_2302_09859.riskDominates_DGCS_C_iff`,
  `Papers.arxiv_2302_09859.riskDominates_DGCS_DGDN_iff`,
  `Papers.arxiv_2302_09859.riskDominates_DGCS_DGDS_of_DGDN`,
  `Papers.arxiv_2302_09859.gamma_gt_cost_of_riskDominates_DGCS_DGDN`,
  `Papers.arxiv_2302_09859.riskDominates_DGCS_D_iff`.
- `Papers.arxiv_2302_09859.riskDominates_DGCN_DGCS_iff`,
  `Papers.arxiv_2302_09859.neutral_DGCN_DGCS_iff`,
  `Papers.arxiv_2302_09859.riskDominates_D_DGCN`,
  `Papers.arxiv_2302_09859.cyclic_riskDominance_DGCS_D_DGCN`.
- `Papers.arxiv_2302_09859.riskDominates_DGCS_all_defective_iff`,
  `Papers.arxiv_2302_09859.gamma_s_lt_bound_of_all_defective_nonneg_gamma`,
  `Papers.arxiv_2302_09859.exists_gamma_riskDominates_DGCS_all_defective_iff`,
  `Papers.arxiv_2302_09859.counterexample_loose_gamma_s_bound`.

## Source correspondence

Anchored to `Journal_version.tex` (`arXiv:2302.09859v2`):

- Section 4.1, Equation (6) & line 424 (lines 420–424): `riskDominates_DGCS_DGDS_iff`,
  `riskDominates_DGCS_DGDS_donation_iff`, `riskDominates_DGCS_C_iff`, `riskDominates_C_DGCS_iff`,
  `riskDominates_DGCS_C_donation_iff`.
- Section 4.1, Equation (7) & lines 429–430 (lines 425–431): `riskDominates_DGCS_DGDN_iff`,
  `riskDominates_DGCS_DGDN_donation_iff`, `riskDominates_DGCS_DGDS_of_DGDN`,
  `gamma_gt_cost_of_riskDominates_DGCS_DGDN`.
- Section 4.1, Equation (8) `\label{equation:riskDGCSvsD}` (lines 432–436):
  `riskDominates_DGCS_D_iff`, `riskDominates_DGCS_D_donation_iff`,
  `riskDominates_DGCS_D_donation_mono_benefit`.
- Section 4.1, cyclic dynamics (lines 437–440): `riskDominates_DGCN_DGCS_iff`,
  `neutral_DGCN_DGCS_iff`, `riskDominates_D_DGCN`, `not_riskDominates_DGCN_D`,
  `cyclic_riskDominance_DGCS_D_DGCN`.
- Section 4.1, simultaneous dominance against defective strategies (lines 441–442):
  `riskDominates_DGCS_all_defective_iff`, `gamma_s_lt_bound_of_all_defective_nonneg_gamma`,
  `exists_gamma_riskDominates_DGCS_all_defective_iff`, `counterexample_loose_gamma_s_bound`.

## Formalization Notes

In Section 4.1 (line 442 of `Journal_version.tex`, `arXiv:2302.09859v2`), after noting that for
`DGCS` to risk-dominate all defective strategies (`D`, `DGDN`, `DGDS`) the guilt cost `γ` must
exceed `c`, the prose states the social-cost upper bound `((Ω - 1)(b - c)) / (Ω + 1)` (obtained by
setting `γ = 0` in Equation (8)). Because Equation (7) simultaneously requires
`γ > c + γ_s / (Ω - 1)`, the exact upper bound on `γ_s` for the existence of a valid `γ` is the
tighter quantity `((Ω - 1) / Ω ^ 2) * ((Ω - 1)(b - c) - c)`. Both the relaxed `γ ≥ 0` bound
(`gamma_s_lt_bound_of_all_defective_nonneg_gamma`) and the exact feasibility characterization
(`exists_gamma_riskDominates_DGCS_all_defective_iff`), together with a concrete Donation-game
counterexample (`counterexample_loose_gamma_s_bound`), are proved here and recorded in
`README.md#formalization-notes`.
-/

public section

open PaperLib.GameTheory

namespace Papers.arxiv_2302_09859

/-- Generalized stage cost of cooperation `(T - R + P - S) / 2` appearing in Equations (6)–(7)
(Section 4.1, lines 422 and 427), which equals `c` in the Donation game `donationPayoffs b c`. -/
noncomputable def stageCoopCost (p : PDPayoffs) : ℝ :=
  (p.T - p.R + p.P - p.S) / 2

theorem stageCoopCost_def (p : PDPayoffs) :
    stageCoopCost p = (p.T - p.R + p.P - p.S) / 2 := by
  rfl

@[simp, grind =]
theorem stageCoopCost_donationPayoffs (b c : ℝ) :
    stageCoopCost (donationPayoffs b c) = c :=
  donationPayoffs_cost_formula b c

/-- Under strict Prisoner's Dilemma payoffs (`T > R > P > S`), `0 < stageCoopCost p`. -/
theorem stageCoopCost_pos {p : PDPayoffs} (hp : p.IsPrisonersDilemma) :
    0 < stageCoopCost p := by
  rw [PDPayoffs.isPrisonersDilemma_iff] at hp
  rcases hp with ⟨hSP, _, hRT⟩
  rw [stageCoopCost_def]
  linarith

/-! ### 1. Analytical conditions for `DGCS` pairwise risk-dominance (Equations (6)–(8)) -/

/-- Equation (6) (Section 4.1, line 422): for `2 ≤ m.Ω`, `DGCS` risk-dominates `DGDS` if and only
if `stageCoopCost m.pd < m.γ + m.γ_s` (i.e. `γ + γ_s > (T - R + P - S) / 2`). -/
theorem riskDominates_DGCS_DGDS_iff (m : GuiltGame) (hΩ : 2 ≤ m.Ω) :
    RiskDominates (payoffMatrix m) .DGCS .DGDS ↔ stageCoopCost m.pd < m.γ + m.γ_s := by
  have hΩ_pos : (0 : ℝ) < (m.Ω : ℝ) := by exact_mod_cast (by omega : 0 < m.Ω)
  have hΘ_pos : (0 : ℝ) < (m.Ω : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m.Ω : ℝ) := by exact_mod_cast hΩ
    linarith
  rw [riskDominates_iff, payoffMatrix_DGCS_DGCS, payoffMatrix_DGCS_DGDS, payoffMatrix_DGDS_DGCS,
    payoffMatrix_DGDS_DGDS, GuiltGame.theta_def, stageCoopCost_def]
  have hdiff :
      ((m.pd.P - m.γ - m.γ_s + m.pd.R * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ) +
        (m.pd.P - m.γ - m.γ_s + m.pd.S * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ)) -
      (((m.pd.P + m.pd.T * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ) - m.γ - m.γ_s) +
        (m.pd.P - m.γ - m.γ_s)) =
      2 * (((m.Ω : ℝ) - 1) / (m.Ω : ℝ)) *
        ((m.γ + m.γ_s) - (m.pd.T - m.pd.R + m.pd.P - m.pd.S) / 2) := by
    field_simp [hΩ_pos.ne']
    ring
  have hfac : 0 < 2 * (((m.Ω : ℝ) - 1) / (m.Ω : ℝ)) := by positivity
  constructor
  · intro h
    have hpos : 0 < 2 * (((m.Ω : ℝ) - 1) / (m.Ω : ℝ)) *
        ((m.γ + m.γ_s) - (m.pd.T - m.pd.R + m.pd.P - m.pd.S) / 2) := by linarith
    have := (mul_pos_iff_of_pos_left hfac).mp hpos
    linarith
  · intro h
    have hpos : 0 < 2 * (((m.Ω : ℝ) - 1) / (m.Ω : ℝ)) *
        ((m.γ + m.γ_s) - (m.pd.T - m.pd.R + m.pd.P - m.pd.S) / 2) :=
      mul_pos hfac (by linarith)
    linarith

/-- Donation game form of Equation (6) (Section 4.1, line 422): for `2 ≤ Ω`, `DGCS` risk-dominates
`DGDS` if and only if `c < γ + γ_s`. -/
theorem riskDominates_DGCS_DGDS_donation_iff (b c γ γ_s : ℝ) {Ω : ℕ} (hΩ : 2 ≤ Ω) :
    RiskDominates (payoffMatrix ⟨donationPayoffs b c, γ, γ_s, Ω⟩) .DGCS .DGDS ↔
      c < γ + γ_s := by
  rw [riskDominates_DGCS_DGDS_iff _ hΩ, stageCoopCost_donationPayoffs]

/-- Section 4.1 (line 424): for `1 ≤ m.Ω`, `DGCS` risk-dominates `C` if and only if
`m.γ + m.γ_s < stageCoopCost m.pd` (the exact reverse inequality of Equation (6)). -/
theorem riskDominates_DGCS_C_iff (m : GuiltGame) (hΩ : 1 ≤ m.Ω) :
    RiskDominates (payoffMatrix m) .DGCS .C ↔ m.γ + m.γ_s < stageCoopCost m.pd := by
  have hΩ_pos : (0 : ℝ) < (m.Ω : ℝ) := by exact_mod_cast (by omega : 0 < m.Ω)
  rw [riskDominates_iff, payoffMatrix_DGCS_DGCS, payoffMatrix_DGCS_C, payoffMatrix_C_DGCS,
    payoffMatrix_C_C, GuiltGame.theta_def, stageCoopCost_def]
  have hdiff :
      ((m.pd.P - m.γ - m.γ_s + m.pd.R * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ) +
        (m.pd.T - m.γ - m.γ_s + m.pd.R * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ)) -
      ((m.pd.S + m.pd.R * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ) + m.pd.R) =
      (2 / (m.Ω : ℝ)) * ((m.pd.T - m.pd.R + m.pd.P - m.pd.S) / 2 - (m.γ + m.γ_s)) := by
    field_simp [hΩ_pos.ne']
    ring
  have hfac : 0 < 2 / (m.Ω : ℝ) := by positivity
  constructor
  · intro h
    have hpos : 0 < (2 / (m.Ω : ℝ)) *
        ((m.pd.T - m.pd.R + m.pd.P - m.pd.S) / 2 - (m.γ + m.γ_s)) := by linarith
    have := (mul_pos_iff_of_pos_left hfac).mp hpos
    linarith
  · intro h
    have hpos : 0 < (2 / (m.Ω : ℝ)) *
        ((m.pd.T - m.pd.R + m.pd.P - m.pd.S) / 2 - (m.γ + m.γ_s)) :=
      mul_pos hfac (by linarith)
    linarith

/-- Conversely, for `1 ≤ m.Ω`, `C` risk-dominates `DGCS` if and only if
`stageCoopCost m.pd < m.γ + m.γ_s` (identical to the condition of Equation (6)). -/
theorem riskDominates_C_DGCS_iff (m : GuiltGame) (hΩ : 1 ≤ m.Ω) :
    RiskDominates (payoffMatrix m) .C .DGCS ↔ stageCoopCost m.pd < m.γ + m.γ_s := by
  have hΩ_pos : (0 : ℝ) < (m.Ω : ℝ) := by exact_mod_cast (by omega : 0 < m.Ω)
  rw [riskDominates_iff, payoffMatrix_C_C, payoffMatrix_C_DGCS, payoffMatrix_DGCS_C,
    payoffMatrix_DGCS_DGCS, GuiltGame.theta_def, stageCoopCost_def]
  have hdiff :
      (m.pd.R + (m.pd.S + m.pd.R * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ)) -
      ((m.pd.T - m.γ - m.γ_s + m.pd.R * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ) +
        (m.pd.P - m.γ - m.γ_s + m.pd.R * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ)) =
      (2 / (m.Ω : ℝ)) * ((m.γ + m.γ_s) - (m.pd.T - m.pd.R + m.pd.P - m.pd.S) / 2) := by
    field_simp [hΩ_pos.ne']
    ring
  have hfac : 0 < 2 / (m.Ω : ℝ) := by positivity
  constructor
  · intro h
    have hpos : 0 < (2 / (m.Ω : ℝ)) *
        ((m.γ + m.γ_s) - (m.pd.T - m.pd.R + m.pd.P - m.pd.S) / 2) := by linarith
    have := (mul_pos_iff_of_pos_left hfac).mp hpos
    linarith
  · intro h
    have hpos : 0 < (2 / (m.Ω : ℝ)) *
        ((m.γ + m.γ_s) - (m.pd.T - m.pd.R + m.pd.P - m.pd.S) / 2) :=
      mul_pos hfac (by linarith)
    linarith

/-- Donation game form of `DGCS` vs `C` (Section 4.1, line 424): for `1 ≤ Ω`, `DGCS`
risk-dominates `C` if and only if `γ + γ_s < c`. -/
theorem riskDominates_DGCS_C_donation_iff (b c γ γ_s : ℝ) {Ω : ℕ} (hΩ : 1 ≤ Ω) :
    RiskDominates (payoffMatrix ⟨donationPayoffs b c, γ, γ_s, Ω⟩) .DGCS .C ↔ γ + γ_s < c := by
  rw [riskDominates_DGCS_C_iff _ hΩ, stageCoopCost_donationPayoffs]

/-- Equation (7) (Section 4.1, line 427): for `1 ≤ m.Ω`, `DGCS` risk-dominates `DGDN` if and only
if `((m.Ω : ℝ) - 1) * stageCoopCost m.pd < ((m.Ω : ℝ) - 1) * m.γ - m.γ_s`. -/
theorem riskDominates_DGCS_DGDN_iff (m : GuiltGame) (hΩ : 1 ≤ m.Ω) :
    RiskDominates (payoffMatrix m) .DGCS .DGDN ↔
      ((m.Ω : ℝ) - 1) * stageCoopCost m.pd < ((m.Ω : ℝ) - 1) * m.γ - m.γ_s := by
  have hΩ_pos : (0 : ℝ) < (m.Ω : ℝ) := by exact_mod_cast (by omega : 0 < m.Ω)
  rw [riskDominates_iff, payoffMatrix_DGCS_DGCS, payoffMatrix_DGCS_DGDN, payoffMatrix_DGDN_DGCS,
    payoffMatrix_DGDN_DGDN, GuiltGame.theta_def, stageCoopCost_def]
  have hdiff :
      ((m.pd.P - m.γ - m.γ_s + m.pd.R * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ) +
        (m.pd.P - m.γ - m.γ_s + m.pd.S * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ)) -
      (((m.pd.P + m.pd.T * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ) - m.γ) + (m.pd.P - m.γ)) =
      (2 / (m.Ω : ℝ)) *
        ((((m.Ω : ℝ) - 1) * m.γ - m.γ_s) -
          ((m.Ω : ℝ) - 1) * ((m.pd.T - m.pd.R + m.pd.P - m.pd.S) / 2)) := by
    field_simp [hΩ_pos.ne']
    ring
  have hfac : 0 < 2 / (m.Ω : ℝ) := by positivity
  constructor
  · intro h
    have hpos : 0 < (2 / (m.Ω : ℝ)) *
        ((((m.Ω : ℝ) - 1) * m.γ - m.γ_s) -
          ((m.Ω : ℝ) - 1) * ((m.pd.T - m.pd.R + m.pd.P - m.pd.S) / 2)) := by linarith
    have := (mul_pos_iff_of_pos_left hfac).mp hpos
    linarith
  · intro h
    have hpos : 0 < (2 / (m.Ω : ℝ)) *
        ((((m.Ω : ℝ) - 1) * m.γ - m.γ_s) -
          ((m.Ω : ℝ) - 1) * ((m.pd.T - m.pd.R + m.pd.P - m.pd.S) / 2)) :=
      mul_pos hfac (by linarith)
    linarith

/-- Donation game form of Equation (7) (Section 4.1, line 427): for `1 ≤ Ω`, `DGCS` risk-dominates
`DGDN` if and only if `(Ω - 1) * c < (Ω - 1) * γ - γ_s`. -/
theorem riskDominates_DGCS_DGDN_donation_iff (b c γ γ_s : ℝ) {Ω : ℕ} (hΩ : 1 ≤ Ω) :
    RiskDominates (payoffMatrix ⟨donationPayoffs b c, γ, γ_s, Ω⟩) .DGCS .DGDN ↔
      ((Ω : ℝ) - 1) * c < ((Ω : ℝ) - 1) * γ - γ_s := by
  rw [riskDominates_DGCS_DGDN_iff _ hΩ, stageCoopCost_donationPayoffs]

/-- Section 4.1 (line 430): for `2 ≤ m.Ω` and nonnegative social cost `0 ≤ m.γ_s`, risk-dominance
of `DGCS` against `DGDN` (Equation (7)) implies `stageCoopCost m.pd < m.γ` (`γ > c`). -/
theorem gamma_gt_cost_of_riskDominates_DGCS_DGDN {m : GuiltGame} (hΩ : 2 ≤ m.Ω)
    (hγs : 0 ≤ m.γ_s) (h : RiskDominates (payoffMatrix m) .DGCS .DGDN) :
    stageCoopCost m.pd < m.γ := by
  rw [riskDominates_DGCS_DGDN_iff m (by omega)] at h
  have hΘ : (0 : ℝ) < (m.Ω : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m.Ω : ℝ) := by exact_mod_cast hΩ
    linarith
  have hmul : ((m.Ω : ℝ) - 1) * stageCoopCost m.pd < ((m.Ω : ℝ) - 1) * m.γ := by linarith
  exact lt_of_mul_lt_mul_left hmul hΘ.le

/-- Section 4.1 (line 429): for `2 ≤ m.Ω` and `0 ≤ m.γ_s`, Equation (7) subsumes Equation (6): if
`DGCS` risk-dominates `DGDN`, then `DGCS` also risk-dominates `DGDS`. -/
theorem riskDominates_DGCS_DGDS_of_DGDN {m : GuiltGame} (hΩ : 2 ≤ m.Ω) (hγs : 0 ≤ m.γ_s)
    (h : RiskDominates (payoffMatrix m) .DGCS .DGDN) :
    RiskDominates (payoffMatrix m) .DGCS .DGDS := by
  have hγ := gamma_gt_cost_of_riskDominates_DGCS_DGDN hΩ hγs h
  rw [riskDominates_DGCS_DGDS_iff m hΩ]
  linarith

/-- Equation (8) (`\label{equation:riskDGCSvsD}`, Section 4.1, line 435): for `1 ≤ m.Ω`, `DGCS`
risk-dominates `D` if and only if
`m.γ + ((m.Ω : ℝ) + 1) * m.γ_s < ((m.Ω : ℝ) - 1) * (m.pd.R - m.pd.P)`. -/
theorem riskDominates_DGCS_D_iff (m : GuiltGame) (hΩ : 1 ≤ m.Ω) :
    RiskDominates (payoffMatrix m) .DGCS .D ↔
      m.γ + ((m.Ω : ℝ) + 1) * m.γ_s < ((m.Ω : ℝ) - 1) * (m.pd.R - m.pd.P) := by
  have hΩ_pos : (0 : ℝ) < (m.Ω : ℝ) := by exact_mod_cast (by omega : 0 < m.Ω)
  rw [riskDominates_iff, payoffMatrix_DGCS_DGCS, payoffMatrix_DGCS_D, payoffMatrix_D_DGCS,
    payoffMatrix_D_D, GuiltGame.theta_def]
  have hdiff :
      ((m.pd.P - m.γ - m.γ_s + m.pd.R * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ) + (m.pd.P - m.γ_s)) -
      (m.pd.P + m.pd.P) =
      (1 / (m.Ω : ℝ)) *
        (((m.Ω : ℝ) - 1) * (m.pd.R - m.pd.P) - (m.γ + ((m.Ω : ℝ) + 1) * m.γ_s)) := by
    field_simp [hΩ_pos.ne']
    ring
  have hfac : 0 < 1 / (m.Ω : ℝ) := by positivity
  constructor
  · intro h
    have hpos : 0 < (1 / (m.Ω : ℝ)) *
        (((m.Ω : ℝ) - 1) * (m.pd.R - m.pd.P) - (m.γ + ((m.Ω : ℝ) + 1) * m.γ_s)) := by linarith
    have := (mul_pos_iff_of_pos_left hfac).mp hpos
    linarith
  · intro h
    have hpos : 0 < (1 / (m.Ω : ℝ)) *
        (((m.Ω : ℝ) - 1) * (m.pd.R - m.pd.P) - (m.γ + ((m.Ω : ℝ) + 1) * m.γ_s)) :=
      mul_pos hfac (by linarith)
    linarith

/-- Donation game form of Equation (8) (`\label{equation:riskDGCSvsD}`, Section 4.1, line 435): for
`1 ≤ Ω`, `DGCS` risk-dominates `D` if and only if `γ + (Ω + 1) * γ_s < (Ω - 1) * (b - c)`. -/
theorem riskDominates_DGCS_D_donation_iff (b c γ γ_s : ℝ) {Ω : ℕ} (hΩ : 1 ≤ Ω) :
    RiskDominates (payoffMatrix ⟨donationPayoffs b c, γ, γ_s, Ω⟩) .DGCS .D ↔
      γ + ((Ω : ℝ) + 1) * γ_s < ((Ω : ℝ) - 1) * (b - c) := by
  rw [riskDominates_DGCS_D_iff _ hΩ, donationPayoffs_reward_sub_punishment]

/-- Section 4.1 (line 440): fixing `c, γ, γ_s` and `2 ≤ Ω`, increasing the benefit `b₁ ≤ b₂`
monotonically preserves risk-dominance of `DGCS` against `D`. -/
theorem riskDominates_DGCS_D_donation_mono_benefit {b₁ b₂ c γ γ_s : ℝ} {Ω : ℕ} (hΩ : 2 ≤ Ω)
    (hb : b₁ ≤ b₂)
    (h : RiskDominates (payoffMatrix ⟨donationPayoffs b₁ c, γ, γ_s, Ω⟩) .DGCS .D) :
    RiskDominates (payoffMatrix ⟨donationPayoffs b₂ c, γ, γ_s, Ω⟩) .DGCS .D := by
  rw [riskDominates_DGCS_D_donation_iff _ _ _ _ (by omega)] at h ⊢
  have hΘ : (0 : ℝ) < (Ω : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Ω : ℝ) := by exact_mod_cast hΩ
    linarith
  nlinarith

/-! ### 2. Competition between `DGCN`, `DGCS`, and `D`, and cyclic dynamics (lines 437–440) -/

/-- Section 4.1 (line 437): for `1 ≤ m.Ω`, `DGCN` risk-dominates `DGCS` if and only if
`0 < m.γ_s`. -/
theorem riskDominates_DGCN_DGCS_iff (m : GuiltGame) (hΩ : 1 ≤ m.Ω) :
    RiskDominates (payoffMatrix m) .DGCN .DGCS ↔ 0 < m.γ_s := by
  have hΩ_pos : (0 : ℝ) < (m.Ω : ℝ) := by exact_mod_cast (by omega : 0 < m.Ω)
  rw [riskDominates_iff, payoffMatrix_DGCN_DGCN, payoffMatrix_DGCN_DGCS, payoffMatrix_DGCS_DGCN,
    payoffMatrix_DGCS_DGCS]
  have hdiff :
      ((m.pd.P - m.γ + m.pd.R * m.theta) / (m.Ω : ℝ) +
        (m.pd.P - m.γ + m.pd.R * m.theta) / (m.Ω : ℝ)) -
      ((m.pd.P - m.γ - m.γ_s + m.pd.R * m.theta) / (m.Ω : ℝ) +
        (m.pd.P - m.γ - m.γ_s + m.pd.R * m.theta) / (m.Ω : ℝ)) =
      (2 / (m.Ω : ℝ)) * m.γ_s := by
    field_simp [hΩ_pos.ne']
    ring
  have hfac : 0 < 2 / (m.Ω : ℝ) := by positivity
  constructor
  · intro h
    have hpos : 0 < (2 / (m.Ω : ℝ)) * m.γ_s := by linarith
    exact (mul_pos_iff_of_pos_left hfac).mp hpos
  · intro h
    have hpos : 0 < (2 / (m.Ω : ℝ)) * m.γ_s := mul_pos hfac h
    linarith

/-- Section 4.1 (line 437): for `1 ≤ m.Ω`, `DGCN` and `DGCS` are neutral in pairwise risk-dominance
sum if and only if `m.γ_s = 0`. -/
theorem neutral_DGCN_DGCS_iff (m : GuiltGame) (hΩ : 1 ≤ m.Ω) :
    payoffMatrix m .DGCN .DGCN + payoffMatrix m .DGCN .DGCS =
      payoffMatrix m .DGCS .DGCN + payoffMatrix m .DGCS .DGCS ↔ m.γ_s = 0 := by
  have hΩ_ne : (m.Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [payoffMatrix_DGCN_DGCN, payoffMatrix_DGCN_DGCS, payoffMatrix_DGCS_DGCN,
    payoffMatrix_DGCS_DGCS]
  constructor
  · intro h
    have hdiff :
        ((m.pd.P - m.γ + m.pd.R * m.theta) / (m.Ω : ℝ) +
          (m.pd.P - m.γ + m.pd.R * m.theta) / (m.Ω : ℝ)) -
        ((m.pd.P - m.γ - m.γ_s + m.pd.R * m.theta) / (m.Ω : ℝ) +
          (m.pd.P - m.γ - m.γ_s + m.pd.R * m.theta) / (m.Ω : ℝ)) =
        (2 / (m.Ω : ℝ)) * m.γ_s := by
      field_simp [hΩ_ne]
      ring
    have hzero : (2 / (m.Ω : ℝ)) * m.γ_s = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h2 | hγs
    · exfalso
      exact (div_ne_zero two_ne_zero hΩ_ne) h2
    · exact hγs
  · intro hγs
    rw [hγs]
    ring

/-- Section 4.1 (line 438): in any repeated Prisoner's Dilemma (`2 ≤ m.Ω`, `T > R > P > S`) with
nonnegative guilt cost `0 ≤ m.γ`, `D` unconditionally risk-dominates `DGCN`. -/
theorem riskDominates_D_DGCN (m : GuiltGame) (hPD : m.pd.IsPrisonersDilemma) (hΩ : 2 ≤ m.Ω)
    (hγ : 0 ≤ m.γ) :
    RiskDominates (payoffMatrix m) .D .DGCN := by
  rw [PDPayoffs.isPrisonersDilemma_iff] at hPD
  rcases hPD with ⟨hSP, _, hRT⟩
  have hΩ_pos : (0 : ℝ) < (m.Ω : ℝ) := by exact_mod_cast (by omega : 0 < m.Ω)
  have hΘ_pos : (0 : ℝ) < (m.Ω : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m.Ω : ℝ) := by exact_mod_cast hΩ
    linarith
  rw [riskDominates_iff, payoffMatrix_D_D, payoffMatrix_D_DGCN, payoffMatrix_DGCN_D,
    payoffMatrix_DGCN_DGCN, GuiltGame.theta_def]
  have hdiff :
      (m.pd.P + (m.pd.P + m.pd.T * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ)) -
      ((m.pd.P - m.γ + m.pd.S * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ) +
        (m.pd.P - m.γ + m.pd.R * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ)) =
      (2 * m.γ + ((m.Ω : ℝ) - 1) * ((m.pd.T - m.pd.R) + (m.pd.P - m.pd.S))) / (m.Ω : ℝ) := by
    field_simp [hΩ_pos.ne']
    ring
  have hnum : 0 < 2 * m.γ + ((m.Ω : ℝ) - 1) * ((m.pd.T - m.pd.R) + (m.pd.P - m.pd.S)) := by
    nlinarith
  have hquot : 0 <
      (2 * m.γ + ((m.Ω : ℝ) - 1) * ((m.pd.T - m.pd.R) + (m.pd.P - m.pd.S))) / (m.Ω : ℝ) :=
    div_pos hnum hΩ_pos
  linarith

/-- Consequently, `DGCN` never risk-dominates `D` under `T > R > P > S`, `2 ≤ m.Ω`, and
`0 ≤ m.γ`. -/
theorem not_riskDominates_DGCN_D (m : GuiltGame) (hPD : m.pd.IsPrisonersDilemma) (hΩ : 2 ≤ m.Ω)
    (hγ : 0 ≤ m.γ) :
    ¬ RiskDominates (payoffMatrix m) .DGCN .D :=
  (riskDominates_D_DGCN m hPD hΩ hγ).asymm

/-- Section 4.1 (lines 439–440): rock-paper-scissors risk-dominance cycle among `DGCS`, `DGCN`,
and `D` (`DGCN` risk-dominates `DGCS`, `D` risk-dominates `DGCN`, and `DGCS` risk-dominates `D`)
whenever `2 ≤ m.Ω`, `0 ≤ m.γ`, `0 < m.γ_s`, and Equation (8) holds. -/
theorem cyclic_riskDominance_DGCS_D_DGCN (m : GuiltGame) (hPD : m.pd.IsPrisonersDilemma)
    (hΩ : 2 ≤ m.Ω) (hγ : 0 ≤ m.γ) (hγs : 0 < m.γ_s)
    (hEq8 : m.γ + ((m.Ω : ℝ) + 1) * m.γ_s < ((m.Ω : ℝ) - 1) * (m.pd.R - m.pd.P)) :
    RiskDominates (payoffMatrix m) .DGCN .DGCS ∧
      RiskDominates (payoffMatrix m) .D .DGCN ∧
      RiskDominates (payoffMatrix m) .DGCS .D :=
  ⟨(riskDominates_DGCN_DGCS_iff m (by omega)).mpr hγs,
    riskDominates_D_DGCN m hPD hΩ hγ,
    (riskDominates_DGCS_D_iff m (by omega)).mpr hEq8⟩

/-! ### 3. Simultaneous dominance of `DGCS` against all defective strategies (lines 441–442) -/

/-- Section 4.1 (lines 441–442): for `2 ≤ m.Ω` and `0 ≤ m.γ_s`, `DGCS` simultaneously
risk-dominates all three defective strategies (`D`, `DGDN`, and `DGDS`) if and only if both
Equation (7) and Equation (8) hold. -/
theorem riskDominates_DGCS_all_defective_iff (m : GuiltGame) (hΩ : 2 ≤ m.Ω) (hγs : 0 ≤ m.γ_s) :
    (RiskDominates (payoffMatrix m) .DGCS .D ∧
      RiskDominates (payoffMatrix m) .DGCS .DGDN ∧
      RiskDominates (payoffMatrix m) .DGCS .DGDS) ↔
      ((m.Ω : ℝ) - 1) * stageCoopCost m.pd < ((m.Ω : ℝ) - 1) * m.γ - m.γ_s ∧
        m.γ + ((m.Ω : ℝ) + 1) * m.γ_s < ((m.Ω : ℝ) - 1) * (m.pd.R - m.pd.P) := by
  constructor
  · rintro ⟨hD, hDGDN, _⟩
    exact ⟨(riskDominates_DGCS_DGDN_iff m (by omega)).mp hDGDN,
      (riskDominates_DGCS_D_iff m (by omega)).mp hD⟩
  · rintro ⟨h7, h8⟩
    have hDGDN := (riskDominates_DGCS_DGDN_iff m (by omega)).mpr h7
    exact ⟨(riskDominates_DGCS_D_iff m (by omega)).mpr h8, hDGDN,
      riskDominates_DGCS_DGDS_of_DGDN hΩ hγs hDGDN⟩

/-- Necessary upper bound on `γ_s` from Equation (8) alone under `0 ≤ γ` (matching the expression
`((Ω - 1)(b - c)) / (Ω + 1)` written at Section 4.1, line 442). -/
theorem gamma_s_lt_bound_of_all_defective_nonneg_gamma {m : GuiltGame} (hΩ : 1 ≤ m.Ω)
    (hγ : 0 ≤ m.γ) (hD : RiskDominates (payoffMatrix m) .DGCS .D) :
    m.γ_s < ((m.Ω : ℝ) - 1) * (m.pd.R - m.pd.P) / ((m.Ω : ℝ) + 1) := by
  rw [riskDominates_DGCS_D_iff m hΩ] at hD
  have hden : (0 : ℝ) < (m.Ω : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ hden]
  linarith

/-- Exact existence criterion for a guilt cost `γ` making `DGCS` simultaneously risk-dominant
against all defective strategies (`D`, `DGDN`, `DGDS`): for `2 ≤ Ω` and `0 ≤ γ_s`, such a `γ`
exists if and only if
`((Ω : ℝ) ^ 2) * γ_s < ((Ω : ℝ) - 1) * (((Ω : ℝ) - 1) * (pd.R - pd.P) - stageCoopCost pd)`. -/
theorem exists_gamma_riskDominates_DGCS_all_defective_iff (pd : PDPayoffs) (γ_s : ℝ) {Ω : ℕ}
    (hΩ : 2 ≤ Ω) (hγs : 0 ≤ γ_s) :
    (∃ γ : ℝ,
      RiskDominates (payoffMatrix ⟨pd, γ, γ_s, Ω⟩) .DGCS .D ∧
        RiskDominates (payoffMatrix ⟨pd, γ, γ_s, Ω⟩) .DGCS .DGDN ∧
        RiskDominates (payoffMatrix ⟨pd, γ, γ_s, Ω⟩) .DGCS .DGDS) ↔
      ((Ω : ℝ) ^ 2) * γ_s <
        ((Ω : ℝ) - 1) * (((Ω : ℝ) - 1) * (pd.R - pd.P) - stageCoopCost pd) := by
  have hΘ : (0 : ℝ) < (Ω : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Ω : ℝ) := by exact_mod_cast hΩ
    linarith
  have hall : ∀ γ : ℝ,
      (RiskDominates (payoffMatrix ⟨pd, γ, γ_s, Ω⟩) .DGCS .D ∧
        RiskDominates (payoffMatrix ⟨pd, γ, γ_s, Ω⟩) .DGCS .DGDN ∧
        RiskDominates (payoffMatrix ⟨pd, γ, γ_s, Ω⟩) .DGCS .DGDS) ↔
      ((Ω : ℝ) - 1) * stageCoopCost pd < ((Ω : ℝ) - 1) * γ - γ_s ∧
        γ + ((Ω : ℝ) + 1) * γ_s < ((Ω : ℝ) - 1) * (pd.R - pd.P) := fun γ ↦
    riskDominates_DGCS_all_defective_iff ⟨pd, γ, γ_s, Ω⟩ hΩ hγs
  simp_rw [hall]
  let L : ℝ := stageCoopCost pd + γ_s / ((Ω : ℝ) - 1)
  let U : ℝ := ((Ω : ℝ) - 1) * (pd.R - pd.P) - ((Ω : ℝ) + 1) * γ_s
  have hlower : ∀ γ : ℝ,
      (((Ω : ℝ) - 1) * stageCoopCost pd < ((Ω : ℝ) - 1) * γ - γ_s) ↔ L < γ := by
    intro γ
    dsimp only [L]
    constructor
    · intro h
      have hdiv : (((Ω : ℝ) - 1) * stageCoopCost pd + γ_s) / ((Ω : ℝ) - 1) < γ :=
        (div_lt_iff₀ hΘ).mpr (by linarith)
      have heq : (((Ω : ℝ) - 1) * stageCoopCost pd + γ_s) / ((Ω : ℝ) - 1) =
          stageCoopCost pd + γ_s / ((Ω : ℝ) - 1) := by
        field_simp [hΘ.ne']
      linarith
    · intro h
      have heq : (((Ω : ℝ) - 1) * stageCoopCost pd + γ_s) / ((Ω : ℝ) - 1) =
          stageCoopCost pd + γ_s / ((Ω : ℝ) - 1) := by
        field_simp [hΘ.ne']
      have hmul := (div_lt_iff₀ hΘ).mp (show
        (((Ω : ℝ) - 1) * stageCoopCost pd + γ_s) / ((Ω : ℝ) - 1) < γ by linarith)
      linarith
  have hupper : ∀ γ : ℝ,
      (γ + ((Ω : ℝ) + 1) * γ_s < ((Ω : ℝ) - 1) * (pd.R - pd.P)) ↔ γ < U := by
    intro γ
    dsimp only [U]
    constructor <;> intro h <;> linarith
  have hLU : (L < U) ↔
      ((Ω : ℝ) ^ 2) * γ_s <
        ((Ω : ℝ) - 1) * (((Ω : ℝ) - 1) * (pd.R - pd.P) - stageCoopCost pd) := by
    dsimp only [L, U]
    constructor
    · intro h
      have hdiff : 0 < (((Ω : ℝ) - 1) * (pd.R - pd.P) - stageCoopCost pd) -
          (((Ω : ℝ) + 1) * γ_s + γ_s / ((Ω : ℝ) - 1)) := by linarith
      have hmul : 0 < ((Ω : ℝ) - 1) *
          ((((Ω : ℝ) - 1) * (pd.R - pd.P) - stageCoopCost pd) -
            (((Ω : ℝ) + 1) * γ_s + γ_s / ((Ω : ℝ) - 1))) := mul_pos hΘ hdiff
      have hring : ((Ω : ℝ) - 1) * (((Ω : ℝ) + 1) * γ_s + γ_s / ((Ω : ℝ) - 1)) =
          ((Ω : ℝ) ^ 2) * γ_s := by
        field_simp [hΘ.ne']
        ring
      linarith
    · intro h
      have hring : ((Ω : ℝ) - 1) * (((Ω : ℝ) + 1) * γ_s + γ_s / ((Ω : ℝ) - 1)) =
          ((Ω : ℝ) ^ 2) * γ_s := by
        field_simp [hΘ.ne']
        ring
      have hmul : 0 < ((Ω : ℝ) - 1) *
          ((((Ω : ℝ) - 1) * (pd.R - pd.P) - stageCoopCost pd) -
            (((Ω : ℝ) + 1) * γ_s + γ_s / ((Ω : ℝ) - 1))) := by linarith
      have hdiff := (mul_pos_iff_of_pos_left hΘ).mp hmul
      linarith
  constructor
  · rintro ⟨γ, h7, h8⟩
    exact hLU.mp (lt_trans ((hlower γ).mp h7) ((hupper γ).mp h8))
  · intro h
    have hlt : L < U := hLU.mpr h
    exact ⟨(L + U) / 2, (hlower _).mpr (by linarith), (hupper _).mpr (by linarith)⟩

/-- Concrete Donation-game counterexample (`b = 3, c = 1, Ω = 2, γ_s = 1 / 2`) satisfying all
standing IPD hypotheses (`0 < c < b`, `2 ≤ Ω`, `0 ≤ γ_s`) and the looser upper bound
`γ_s < ((Ω - 1)(b - c)) / (Ω + 1)` (`1 / 2 < 2 / 3`) from Section 4.1 line 442, yet admitting no
`γ : ℝ` for which `DGCS` simultaneously risk-dominates `D`, `DGDN`, and `DGDS` (documented in
`README.md#formalization-notes`). -/
theorem counterexample_loose_gamma_s_bound :
    let b : ℝ := 3
    let c : ℝ := 1
    let γ_s : ℝ := 1 / 2
    let Ω : ℕ := 2
    (donationPayoffs b c).IsIPD ∧
      γ_s < ((Ω : ℝ) - 1) * (b - c) / ((Ω : ℝ) + 1) ∧
      ¬ ∃ γ : ℝ,
        RiskDominates (payoffMatrix ⟨donationPayoffs b c, γ, γ_s, Ω⟩) .DGCS .D ∧
          RiskDominates (payoffMatrix ⟨donationPayoffs b c, γ, γ_s, Ω⟩) .DGCS .DGDN ∧
          RiskDominates (payoffMatrix ⟨donationPayoffs b c, γ, γ_s, Ω⟩) .DGCS .DGDS := by
  refine ⟨isIPD_donationPayoffs (by norm_num) (by norm_num), by norm_num, ?_⟩
  rw [exists_gamma_riskDominates_DGCS_all_defective_iff _ _ (by decide) (by norm_num),
    donationPayoffs_reward_sub_punishment, stageCoopCost_donationPayoffs]
  norm_num

end Papers.arxiv_2302_09859
