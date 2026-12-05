module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Ottino-Loffler, Gabriel Victora,
   "On Possible Indicators of Negative Selection in Germinal Centers", arXiv:2312.05785 (v1),
   https://arxiv.org/abs/2312.05785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05785.MomentSystem
public import Papers.arxiv_2312_05785.SelectionModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steady-State Uniqueness, Two-Daughter Ancestry, and Infinite-Fitness Limits

Formalizes Sections III–IV and Appendices A, B.1, and B.2 of Ottino-Loffler and Victora,
*On Possible Indicators of Negative Selection in Germinal Centers* (`arXiv:2312.05785v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Quadratic equivalence `hDotAtCap_eq_zero_iff_quadratic` and uniqueness
  `steadyStateH_unique_of_hDotAtCap_eq_zero` of `steadyStateH p` on `[0, 1]`, plus exact threshold
  characterization of the positive-selection ceiling `1 - \beta_H` at `r_D = 1`
  (`steadyStateH_lt_ceiling_iff`, `steadyStateH_eq_ceiling_iff`, `ceiling_lt_steadyStateH_iff`).
- Two-daughter steady-state ancestry balance equations (`twoDaughter_ancestryRatioH_balance`,
  `twoDaughter_ancestryRatioL_balance`) in Appendix A.
- Large positive selection (`r_B \to \infty`) mutant ODE limits (`infBirthMutantHDot`,
  `infBirthMutantLDot`) and exact limits of `\tau`, `M_M`, `M_S`, `S_M`, `S_S`, and `\mu`
  (Appendix B.1).
- Large negative selection (`r_D \to \infty`) high-affinity drift positivity (`infDeathHDot_pos`),
  limiting mean and variance growth rates `\mu, C_2[t^1] \to \alpha_H / 2`, exact hierarchical
  moment ODE `infDeathMomentDot` and closed-form solutions (`infDeathM1`, `infDeathM2`,
  `infDeathM3`) with uniqueness, exact central moments (`infDeathC2`, `infDeathC3`), and skewness
  decay `infDeathSkewness \to 0` (Appendix B.2).
-/

public section
noncomputable section

namespace Papers.arxiv_2312_05785

/-! ## Section 1: Steady-State Uniqueness, Ceiling Thresholds, and Two-Daughter Ancestry -/

/-- Equivalence between `\partial_t h = 0` at carrying capacity `n = N = 1` and the quadratic
equation in `h` (Section III, lines 232–235). -/
theorem hDotAtCap_eq_zero_iff_quadratic (p : SelectionParams) {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    hDotAtCap p h = 0 ↔
      (-p.rB * p.betaH / p.rD + p.rB * p.betaH - p.rB - p.betaL / p.rD + p.betaL + 1 / p.rD) *
          h ^ 2 +
        (p.rB - p.rB * p.betaH + p.betaL / p.rD - 2 * p.betaL - 1 / p.rD) * h +
        p.betaL = 0 := by
  have hrD : 0 < p.rD := p.rD_pos
  have hrD_ne : p.rD ≠ 0 := ne_of_gt hrD
  have hdenB_pos : 0 < p.rB * h + (1 - h) := rB_mul_h_add_one_sub_h_pos p.rB_pos hh0 hh1
  have hdenD_pos : 0 < h / p.rD + (1 - h) := h_div_rD_add_one_sub_h_pos hrD hh0 hh1
  have hdenB_ne : p.rB * h + (1 - h) ≠ 0 := ne_of_gt hdenB_pos
  have hdenD_ne : h / p.rD + (1 - h) ≠ 0 := ne_of_gt hdenD_pos
  have h2B_ne : 2 * (p.rB * h + (1 - h)) ≠ 0 := by positivity
  have hfac_ne : 2 * (p.rB * h + (1 - h)) * (h / p.rD + (1 - h)) ≠ 0 := by positivity
  rw [hDotAtCap_def, hDot_def, normBirth_at_cap zero_lt_one, normDeath_at_cap zero_lt_one]
  have hdenD'_ne : h + (1 - h) * p.rD ≠ 0 := by
    have : 0 ≤ 1 - h := sub_nonneg.mpr hh1
    nlinarith [p.rD_ge_one]
  have hid :
      (p.rB * h * (1 / 2 / (p.rB * h + (1 - h))) * (1 - p.betaH) +
        (1 - h) * (1 / 2 / (p.rB * h + (1 - h))) * p.betaL -
        h / p.rD * (1 / 2 / (h / p.rD + (1 - h)))) *
        (2 * (p.rB * h + (1 - h)) * (h / p.rD + (1 - h))) =
      (-p.rB * p.betaH / p.rD + p.rB * p.betaH - p.rB - p.betaL / p.rD + p.betaL + 1 / p.rD) *
          h ^ 2 +
        (p.rB - p.rB * p.betaH + p.betaL / p.rD - 2 * p.betaL - 1 / p.rD) * h +
        p.betaL := by
    field_simp [hdenB_ne, hdenD_ne, hdenD'_ne, hrD_ne]; ring
  rw [← mul_eq_zero_iff_right hfac_ne, hid]

/-- Uniqueness of the positive steady state `steadyStateH p` on `[0, 1]` (Section III,
`\eqref{eq_h}`). -/
theorem steadyStateH_unique_of_hDotAtCap_eq_zero (p : SelectionParams) {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (heq : hDotAtCap p h = 0) :
    h = steadyStateH p := by
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, hDotAtCap_def, hDot_def, normBirth_at_cap zero_lt_one, normDeath_at_cap zero_lt_one]
      at heq
    simp only [mul_zero, zero_mul, sub_zero, zero_div] at heq
    linarith [p.betaL_pos]
  have hh_pos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh_ne)
  have hrB : 0 < p.rB := p.rB_pos; have hrD : 0 < p.rD := p.rD_pos
  have hrB_ne : p.rB ≠ 0 := ne_of_gt hrB; have hrD_ne : p.rD ≠ 0 := ne_of_gt hrD
  set g : ℝ := (1 - h) / (p.rB * h)
  have hg_nonneg : 0 ≤ g := div_nonneg (sub_nonneg.mpr hh1) (mul_nonneg (le_of_lt hrB) hh0)
  have hh_rep : h = 1 / (1 + p.rB * g) := by dsimp [g]; field_simp [hh_ne, hrB_ne]; ring
  have h1 : 1 + p.rB * g ≠ 0 := by positivity
  have h2 : 1 + g ≠ 0 := by positivity
  have h3 : 1 + p.rB * p.rD * g ≠ 0 := by positivity
  have hq_g :
      (p.betaL * (p.rB * p.rD)) * g ^ 2 +
        ((p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) * g - p.betaH = 0 := by
    rw [hDotAtCap_def, hDot_def, normBirth_at_cap zero_lt_one, normDeath_at_cap zero_lt_one,
      hh_rep] at heq
    have h1mh : 1 - 1 / (1 + p.rB * g) = p.rB * g / (1 + p.rB * g) := by field_simp; ring
    have hdenB :
        p.rB * (1 / (1 + p.rB * g)) + (1 - 1 / (1 + p.rB * g)) =
          p.rB * (1 + g) / (1 + p.rB * g) := by rw [h1mh]; field_simp
    have hdenD :
        1 / (1 + p.rB * g) / p.rD + (1 - 1 / (1 + p.rB * g)) =
          (1 + p.rB * p.rD * g) / (p.rD * (1 + p.rB * g)) := by rw [h1mh]; field_simp
    rw [hdenB, hdenD, h1mh] at heq
    field_simp at heq
    rw [mul_zero] at heq
    linarith [heq, show (1 - p.betaH + g * p.betaL) * (1 + p.rB * g * p.rD) - (1 + g) =
      (p.betaL * (p.rB * p.rD)) * g ^ 2 +
        ((p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) * g - p.betaH by ring]
  set g₀ := gRatio p.betaH p.betaL (p.rB * p.rD)
  have hg₀ : 0 < g₀ := gRatio_pos p.betaH_pos p.betaL_pos (mul_pos hrB hrD)
  have hq_g₀ := gRatio_quad p.betaH_pos p.betaL_pos (mul_pos hrB hrD)
  change (p.betaL * (p.rB * p.rD)) * g₀ ^ 2 +
      ((p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) * g₀ - p.betaH = 0 at hq_g₀
  have hdiff :
      (g - g₀) * (p.betaL * (p.rB * p.rD) * (g + g₀) +
        (p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) = 0 := by
    linarith [show ((p.betaL * (p.rB * p.rD)) * g ^ 2 +
          ((p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) * g - p.betaH) -
        ((p.betaL * (p.rB * p.rD)) * g₀ ^ 2 +
          ((p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) * g₀ - p.betaH) =
      (g - g₀) * (p.betaL * (p.rB * p.rD) * (g + g₀) +
        (p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) by ring]
  have hpos_g₀ : 0 < p.betaL * (p.rB * p.rD) * g₀ +
      (p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1 :=
    pos_of_mul_pos_left (by linarith [p.betaH_pos]) (le_of_lt hg₀)
  have hpos_fac : 0 < p.betaL * (p.rB * p.rD) * (g + g₀) +
      (p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1 := by
    have hnonneg : 0 ≤ p.betaL * (p.rB * p.rD) * g := by
      have := le_of_lt p.betaL_pos; positivity
    linarith [show p.betaL * (p.rB * p.rD) * (g + g₀) +
        (p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1 =
      (p.betaL * (p.rB * p.rD) * g₀ +
        (p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) + p.betaL * (p.rB * p.rD) * g by ring]
  have hg_eq : g = g₀ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (ne_of_gt hpos_fac))
  rw [hh_rep, hg_eq, steadyStateH_def]

/-- Characterization of equilibrium `\partial_t h = 0` on `[0, 1]` at carrying capacity. -/
theorem hDotAtCap_eq_zero_iff (p : SelectionParams) {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    hDotAtCap p h = 0 ↔ h = steadyStateH p :=
  ⟨steadyStateH_unique_of_hDotAtCap_eq_zero p hh0 hh1,
    fun heq ↦ heq ▸ steadyStateH_is_steadyState p⟩

private lemma ceiling_threshold_factor (p : SelectionParams) :
    let g := gRatio p.betaH p.betaL p.rB
    let g₀ := p.betaH / (p.rB * (1 - p.betaH))
    (g - g₀) * (p.betaL * p.rB * (g + g₀) + p.rB * (1 - p.betaH) + p.betaL - 1) =
      g₀ * (1 - (p.betaH + p.betaL)) / (1 - p.betaH) ∧
    0 < p.betaL * p.rB * (g + g₀) + p.rB * (1 - p.betaH) + p.betaL - 1 ∧
    0 < g₀ / (1 - p.betaH) := by
  intro g g₀
  have hrB : 0 < p.rB := p.rB_pos
  have h1mH : 0 < 1 - p.betaH := p.one_sub_betaH_pos
  have hg : 0 < g := gRatio_pos p.betaH_pos p.betaL_pos hrB
  have hg₀ : 0 < g₀ := div_pos p.betaH_pos (mul_pos hrB h1mH)
  have hq := gRatio_quad p.betaH_pos p.betaL_pos hrB
  have hrB1mH_ne : p.rB * (1 - p.betaH) ≠ 0 := by positivity
  have hq₀ :
      (p.betaL * p.rB) * g₀ ^ 2 + (p.rB * (1 - p.betaH) + p.betaL - 1) * g₀ - p.betaH =
        g₀ * (p.betaH + p.betaL - 1) / (1 - p.betaH) := by dsimp [g₀]; field_simp; ring
  have hfac :
      (g - g₀) * (p.betaL * p.rB * (g + g₀) + p.rB * (1 - p.betaH) + p.betaL - 1) =
        g₀ * (1 - (p.betaH + p.betaL)) / (1 - p.betaH) := by
    have hsub :
        (g - g₀) * (p.betaL * p.rB * (g + g₀) + p.rB * (1 - p.betaH) + p.betaL - 1) =
          -((p.betaL * p.rB) * g₀ ^ 2 + (p.rB * (1 - p.betaH) + p.betaL - 1) * g₀ - p.betaH) := by
      linarith [show ((p.betaL * p.rB) * g ^ 2 +
            (p.rB * (1 - p.betaH) + p.betaL - 1) * g - p.betaH) -
          ((p.betaL * p.rB) * g₀ ^ 2 +
            (p.rB * (1 - p.betaH) + p.betaL - 1) * g₀ - p.betaH) =
        (g - g₀) * (p.betaL * p.rB * (g + g₀) + p.rB * (1 - p.betaH) + p.betaL - 1) by ring]
    rw [hsub, hq₀]; ring
  have hpos1 : 0 < p.betaL * p.rB * g + p.rB * (1 - p.betaH) + p.betaL - 1 :=
    pos_of_mul_pos_left (by linarith [p.betaH_pos]) (le_of_lt hg)
  have hpos2 : 0 < p.betaL * p.rB * (g + g₀) + p.rB * (1 - p.betaH) + p.betaL - 1 := by
    have hmul : 0 < p.betaL * p.rB * g₀ := mul_pos (mul_pos p.betaL_pos hrB) hg₀
    linarith [show p.betaL * p.rB * (g + g₀) + p.rB * (1 - p.betaH) + p.betaL - 1 =
      (p.betaL * p.rB * g + p.rB * (1 - p.betaH) + p.betaL - 1) + p.betaL * p.rB * g₀ by ring]
  exact ⟨hfac, hpos2, div_pos hg₀ h1mH⟩

private lemma steadyStateH_sub_ceiling_eq (p : SelectionParams) (hrD : p.rD = 1) :
    let g := gRatio p.betaH p.betaL p.rB
    let g₀ := p.betaH / (p.rB * (1 - p.betaH))
    steadyStateH p - (1 - p.betaH) =
      p.rB * (1 - p.betaH) * (g₀ - g) / (1 + p.rB * g) := by
  intro g g₀
  rw [steadyStateH_def, hrD, mul_one]
  change 1 / (1 + p.rB * g) - (1 - p.betaH) = p.rB * (1 - p.betaH) * (g₀ - g) / (1 + p.rB * g)
  have hrB : 0 < p.rB := p.rB_pos; have h1mH : 0 < 1 - p.betaH := p.one_sub_betaH_pos
  have hg : 0 < g := gRatio_pos p.betaH_pos p.betaL_pos hrB
  have hden1 : 1 + p.rB * g ≠ 0 := by positivity
  have hden2 : p.rB * (1 - p.betaH) ≠ 0 := by positivity
  dsimp [g₀]; field_simp; ring

/-- Without negative selection (`r_D = 1`), `h(r_B, 1) < 1 - \beta_H` if and only if
`\beta_H + \beta_L < 1` (Section III, lines 271–275). -/
theorem steadyStateH_lt_ceiling_iff (p : SelectionParams) (hrD : p.rD = 1) :
    steadyStateH p < 1 - p.betaH ↔ p.betaH + p.betaL < 1 := by
  rcases ceiling_threshold_factor p with ⟨hfac, hposA, hposB⟩
  have hsub := steadyStateH_sub_ceiling_eq p hrD
  dsimp only at hfac hposA hposB hsub
  set g := gRatio p.betaH p.betaL p.rB; set g₀ := p.betaH / (p.rB * (1 - p.betaH))
  have hrB : 0 < p.rB := p.rB_pos; have h1mH : 0 < 1 - p.betaH := p.one_sub_betaH_pos
  have hg : 0 < g := gRatio_pos p.betaH_pos p.betaL_pos hrB
  have hden : 0 < 1 + p.rB * g := by positivity
  have hpre : 0 < p.rB * (1 - p.betaH) := mul_pos hrB h1mH
  constructor
  · intro hlt
    have hneg : steadyStateH p - (1 - p.betaH) < 0 := sub_neg.mpr hlt
    rw [hsub, div_neg_iff] at hneg
    have hnum_neg : p.rB * (1 - p.betaH) * (g₀ - g) < 0 := by
      rcases hneg with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    have hg_gt : 0 < g - g₀ := by nlinarith
    have hprod_pos : 0 < (g - g₀) * (p.betaL * p.rB * (g + g₀) +
        p.rB * (1 - p.betaH) + p.betaL - 1) := mul_pos hg_gt hposA
    rw [hfac, show g₀ * (1 - (p.betaH + p.betaL)) / (1 - p.betaH) =
      (g₀ / (1 - p.betaH)) * (1 - (p.betaH + p.betaL)) by ring] at hprod_pos
    linarith [pos_of_mul_pos_right hprod_pos (le_of_lt hposB)]
  · intro hsum
    have hprod_pos : 0 < (g - g₀) * (p.betaL * p.rB * (g + g₀) +
        p.rB * (1 - p.betaH) + p.betaL - 1) := by
      rw [hfac, show g₀ * (1 - (p.betaH + p.betaL)) / (1 - p.betaH) =
        (g₀ / (1 - p.betaH)) * (1 - (p.betaH + p.betaL)) by ring]
      exact mul_pos hposB (by linarith)
    have hg_gt : 0 < g - g₀ := pos_of_mul_pos_left hprod_pos (le_of_lt hposA)
    have hnum_neg : p.rB * (1 - p.betaH) * (g₀ - g) < 0 := by nlinarith
    linarith [show steadyStateH p - (1 - p.betaH) < 0 by
      rw [hsub]; exact div_neg_of_neg_of_pos hnum_neg hden]

/-- Without negative selection (`r_D = 1`), `h(r_B, 1) = 1 - \beta_H` if and only if
`\beta_H + \beta_L = 1`. -/
theorem steadyStateH_eq_ceiling_iff (p : SelectionParams) (hrD : p.rD = 1) :
    steadyStateH p = 1 - p.betaH ↔ p.betaH + p.betaL = 1 := by
  rcases ceiling_threshold_factor p with ⟨hfac, hposA, hposB⟩
  have hsub := steadyStateH_sub_ceiling_eq p hrD
  dsimp only at hfac hposA hposB hsub
  set g := gRatio p.betaH p.betaL p.rB; set g₀ := p.betaH / (p.rB * (1 - p.betaH))
  have hrB : 0 < p.rB := p.rB_pos; have h1mH : 0 < 1 - p.betaH := p.one_sub_betaH_pos
  have hg : 0 < g := gRatio_pos p.betaH_pos p.betaL_pos hrB
  have hden_ne : 1 + p.rB * g ≠ 0 := by positivity
  have hpre_ne : p.rB * (1 - p.betaH) ≠ 0 := by positivity
  rw [← sub_eq_zero, hsub, div_eq_zero_iff]
  simp only [hden_ne, or_false, mul_eq_zero, hpre_ne, false_or]
  rw [sub_eq_zero, eq_comm, ← sub_eq_zero]
  have hiff1 : g - g₀ = 0 ↔
      (g - g₀) * (p.betaL * p.rB * (g + g₀) + p.rB * (1 - p.betaH) + p.betaL - 1) = 0 := by
    rw [mul_eq_zero]
    exact ⟨fun h0 ↦ Or.inl h0, fun h0 ↦ h0.resolve_right (ne_of_gt hposA)⟩
  rw [hiff1, hfac, show g₀ * (1 - (p.betaH + p.betaL)) / (1 - p.betaH) =
    (g₀ / (1 - p.betaH)) * (1 - (p.betaH + p.betaL)) by ring, mul_eq_zero]
  simp only [ne_of_gt hposB, false_or]
  constructor <;> intro h <;> linarith

/-- Without negative selection (`r_D = 1`), `1 - \beta_H < h(r_B, 1)` if and only if
`1 < \beta_H + \beta_L`. -/
theorem ceiling_lt_steadyStateH_iff (p : SelectionParams) (hrD : p.rD = 1) :
    1 - p.betaH < steadyStateH p ↔ 1 < p.betaH + p.betaL := by
  have h1 := steadyStateH_lt_ceiling_iff p hrD
  have h2 := steadyStateH_eq_ceiling_iff p hrD
  rcases lt_trichotomy (steadyStateH p) (1 - p.betaH) with hlt | heq | hgt <;>
    rcases lt_trichotomy (p.betaH + p.betaL) 1 with hlt' | heq' | hgt' <;>
    simp_all [lt_asymm, ne_of_lt, ne_of_gt]

private lemma twoDaughter_probBL_eq (q : TwoDaughterParams) :
    let p := q.toSelectionParams
    let h := steadyStateH p
    probBL q.rB h 1 1 =
      probBH q.rB h 1 1 * gRatio q.barBetaH q.barBetaL (q.rB * q.rD) ∧
    0 < probBH q.rB h 1 1 := by
  intro p h
  have hh_mem := steadyStateH_mem_Ioo p
  have hrB : 0 < q.rB := p.rB_pos
  have hpBH_pos : 0 < probBH q.rB h 1 1 := by
    dsimp [h]; rw [probBH_def, normBirth_at_cap zero_lt_one]
    have := rB_mul_h_add_one_sub_h_pos hrB (le_of_lt hh_mem.1) (le_of_lt hh_mem.2)
    have := hh_mem.1; positivity
  refine ⟨?_, hpBH_pos⟩
  have hdiv := probBL_div_probBH_steadyState p
  change probBL q.rB h 1 1 / probBH q.rB h 1 1 =
    gRatio q.barBetaH q.barBetaL (q.rB * q.rD) at hdiv
  rw [div_eq_iff (ne_of_gt hpBH_pos)] at hdiv
  exact hdiv.trans (mul_comm _ _)

/-- Two-daughter steady-state balance equation for `F_H` (Appendix A, lines 744–746): each
`H`-cell division produces `2 - \bar\rho_H` non-mutated `H` daughters preserving the parent's
ancestor and `\bar\alpha_H` neutral-mutated `H^*` daughters whose ancestor is the `H` parent. -/
theorem twoDaughter_ancestryRatioH_balance (q : TwoDaughterParams) :
    let p := q.toSelectionParams
    let h := steadyStateH p
    let pBH := probBH q.rB h 1 1
    let pBL := probBL q.rB h 1 1
    ancestryRatioH p =
      (ancestryRatioH p * pBH * (2 - q.barRhoH) + pBH * q.barAlphaH) /
        (pBH * (2 - q.barRhoH) + pBH * q.barAlphaH + pBL * q.barBetaL) := by
  intro p h pBH pBL
  rcases twoDaughter_probBL_eq q with ⟨hpBL_eq, hpBH_pos⟩
  set g := gRatio q.barBetaH q.barBetaL (q.rB * q.rD)
  have hg : 0 < g := gRatio_pos q.barBetaH_pos q.barBetaL_pos (mul_pos p.rB_pos p.rD_pos)
  dsimp only [pBL, pBH, h, p] at *
  rw [twoDaughter_ancestryRatioH_eq, hpBL_eq, TwoDaughterParams.barRhoH_def]
  change q.barAlphaH / (q.barAlphaH + q.barBetaL * g) =
    (q.barAlphaH / (q.barAlphaH + q.barBetaL * g) *
        probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * (2 - (q.barAlphaH + q.barBetaH)) +
      probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * q.barAlphaH) /
    (probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * (2 - (q.barAlphaH + q.barBetaH)) +
      probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * q.barAlphaH +
      probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * g * q.barBetaL)
  have hden1 : q.barAlphaH + q.barBetaL * g ≠ 0 := by
    have h1 : 0 ≤ q.barAlphaH := add_nonneg q.alphaH1_nonneg q.alphaH2_nonneg
    have h2 : 0 < q.barBetaL * g := mul_pos q.barBetaL_pos hg
    linarith
  have hden1' : q.barAlphaH + g * q.barBetaL ≠ 0 := by convert hden1 using 1; ring
  have hden3 : 2 - q.barBetaH + q.barBetaL * g ≠ 0 := by
    have h1 : q.barBetaH < 1 := q.barBetaH_lt_one
    have h2 : 0 < q.barBetaL * g := mul_pos q.barBetaL_pos hg
    linarith
  have hden2 : probBH q.rB (steadyStateH q.toSelectionParams) 1 1 *
      (2 - (q.barAlphaH + q.barBetaH)) +
      probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * q.barAlphaH +
      probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * g * q.barBetaL ≠ 0 := by
    convert mul_ne_zero (ne_of_gt hpBH_pos) hden3 using 1; ring
  rw [div_eq_div_iff hden1 hden2]
  field_simp [hden1']; ring

/-- Two-daughter steady-state balance equation for `F_L` (Appendix A, lines 744–747). -/
theorem twoDaughter_ancestryRatioL_balance (q : TwoDaughterParams) :
    let p := q.toSelectionParams
    let h := steadyStateH p
    let pBH := probBH q.rB h 1 1
    let pBL := probBL q.rB h 1 1
    ancestryRatioL p =
      (ancestryRatioL p * pBL * (2 - q.barRhoL) + pBH * q.barBetaH) /
        (pBL * (2 - q.barRhoL) + pBL * q.barAlphaL + pBH * q.barBetaH) := by
  intro p h pBH pBL
  rcases twoDaughter_probBL_eq q with ⟨hpBL_eq, hpBH_pos⟩
  set g := gRatio q.barBetaH q.barBetaL (q.rB * q.rD)
  have hg : 0 < g := gRatio_pos q.barBetaH_pos q.barBetaL_pos (mul_pos p.rB_pos p.rD_pos)
  dsimp only [pBL, pBH, h, p] at *
  rw [twoDaughter_ancestryRatioL_eq, hpBL_eq, TwoDaughterParams.barRhoL_def]
  change q.barBetaH / (q.barBetaH + q.barAlphaL * g) =
    (q.barBetaH / (q.barBetaH + q.barAlphaL * g) *
        (probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * g) *
        (2 - (q.barAlphaL + q.barBetaL)) +
      probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * q.barBetaH) /
    (probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * g * (2 - (q.barAlphaL + q.barBetaL)) +
      probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * g * q.barAlphaL +
      probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * q.barBetaH)
  have hden1 : q.barBetaH + q.barAlphaL * g ≠ 0 := by
    have h1 : 0 < q.barBetaH := q.barBetaH_pos
    have h2 : 0 ≤ q.barAlphaL * g :=
      mul_nonneg (add_nonneg q.alphaL1_nonneg q.alphaL2_nonneg) (le_of_lt hg)
    linarith
  have hden1' : q.barBetaH + g * q.barAlphaL ≠ 0 := by convert hden1 using 1; ring
  have hden3 : q.barBetaH + g * (2 - q.barBetaL) ≠ 0 := by
    have h1 : 0 < q.barBetaH := q.barBetaH_pos
    have h2 : q.barBetaL < 1 := q.barBetaL_lt_one
    nlinarith
  have hden2 : probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * g *
      (2 - (q.barAlphaL + q.barBetaL)) +
      probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * g * q.barAlphaL +
      probBH q.rB (steadyStateH q.toSelectionParams) 1 1 * q.barBetaH ≠ 0 := by
    convert mul_ne_zero (ne_of_gt hpBH_pos) hden3 using 1; ring
  rw [div_eq_div_iff hden1 hden2]
  field_simp [hden1']; ring

/-! ## Section 2: Appendix B.1 — Limit of Large Positive Selection (`r_B \to \infty`) -/

/-- Limiting `r_B = \infty` master ODE for the `m`-mutation high-affinity fraction `h_m`
(Appendix B.1, corrected eq. 787). -/
@[expose] def infBirthMutantHDot (alphaH betaH rD h h_m h_prev : ℝ) : ℝ :=
  (h_m / (2 * h)) * (1 - (alphaH + betaH)) +
    (h_prev / (2 * h)) * alphaH -
    (h_m / rD) * normDeath rD h 1 1

/-- Limiting `r_B = \infty` master ODE for the `m`-mutation low-affinity fraction `\ell_m`
(Appendix B.1, eq. 788). -/
@[expose] def infBirthMutantLDot (betaH rD h l_m h_prev : ℝ) : ℝ :=
  (h_prev / (2 * h)) * betaH - normDeath rD h 1 1 * l_m

theorem infBirthMutantHDot_def (alphaH betaH rD h h_m h_prev : ℝ) :
    infBirthMutantHDot alphaH betaH rD h h_m h_prev =
      (h_m / (2 * h)) * (1 - (alphaH + betaH)) +
        (h_prev / (2 * h)) * alphaH -
        (h_m / rD) * normDeath rD h 1 1 := rfl

theorem infBirthMutantLDot_def (betaH rD h l_m h_prev : ℝ) :
    infBirthMutantLDot betaH rD h l_m h_prev =
      (h_prev / (2 * h)) * betaH - normDeath rD h 1 1 * l_m := rfl

/-- Algebraic substitution `r_B Z_B \mapsto 1 / (2 h)` and `Z_B \mapsto 0` in `mutantHDot`. -/
theorem infBirthMutantHDot_eq_subst (p : SelectionParams) (h h_m h_prev : ℝ) :
    (1 - p.rhoH) * (h_m * (1 / (2 * h))) +
      p.alphaH * (h_prev * (1 / (2 * h))) +
      p.betaL * (0 * 0) -
      (h_m / p.rD) * normDeath p.rD h 1 1 =
    infBirthMutantHDot p.alphaH p.betaH p.rD h h_m h_prev := by
  rw [infBirthMutantHDot_def, SelectionParams.rhoH_def]; ring

/-- Algebraic substitution `r_B Z_B \mapsto 1 / (2 h)` and `Z_B \mapsto 0` in `mutantLDot`. -/
theorem infBirthMutantLDot_eq_subst (p : SelectionParams) (h l_m h_prev : ℝ) :
    (1 - p.rhoL) * (l_m * 0) +
      p.alphaL * (0 * 0) +
      p.betaH * (h_prev * (1 / (2 * h))) -
      l_m * normDeath p.rD h 1 1 =
    infBirthMutantLDot p.betaH p.rD h l_m h_prev := by
  rw [infBirthMutantLDot_def]; ring

/-- Family of `SelectionParams` indexed by birth fitness `r_B \in \mathbb{R}` (clamped below at `1`)
with fixed mutation rates and death fitness `r_D \ge 1`. -/
@[expose] def mkParamsRB {alphaH alphaL betaH betaL rD : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrD : 1 ≤ rD) (rB : ℝ) : SelectionParams where
  alphaH := alphaH; alphaL := alphaL; betaH := betaH; betaL := betaL
  rB := max rB 1; rD := rD
  alphaH_nonneg := haH; alphaL_nonneg := haL; betaH_pos := hbH0; betaL_pos := hbL0
  betaH_lt_one := hbH1; betaL_lt_one := hbL1; rhoH_le_one := hrhoH; rhoL_le_one := hrhoL
  rB_ge_one := le_max_right rB 1; rD_ge_one := hrD

private lemma tendsto_rb_building_blocks {alphaH alphaL betaH betaL rD : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrD : 1 ≤ rD) :
    let P := mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD
    let h_inf := infBirthSteadyStateH betaH rD
    Filter.Tendsto (fun rB ↦ steadyStateH (P rB)) Filter.atTop (nhds h_inf) ∧
    Filter.Tendsto (fun rB ↦ ssG (P rB)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun rB ↦ (P rB).rB * ssG (P rB)) Filter.atTop
      (nhds (betaH / (rD * (1 - betaH)))) ∧
    Filter.Tendsto (fun rB ↦ ssZB (P rB)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun rB ↦ (P rB).rB * ssZB (P rB)) Filter.atTop
      (nhds (1 / (2 * h_inf))) ∧
    Filter.Tendsto (fun rB ↦ normDeath rD (steadyStateH (P rB)) 1 1) Filter.atTop
      (nhds (normDeath rD h_inf 1 1)) := by
  intro P h_inf
  have hrD_pos : 0 < rD := by linarith
  have hh_mem := infBirthSteadyStateH_mem_Ioo hbH0 hbH1 hrD_pos
  have hh_lim : Filter.Tendsto (fun rB ↦ steadyStateH (P rB)) Filter.atTop (nhds h_inf) := by
    have h0 := tendsto_steadyStateH_atTop_rB hbH0 hbH1 hbL0 hrD_pos
    rw [← infBirthSteadyStateH_eq_inv hbH1 hrD_pos] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with rB hrB
    simp only [steadyStateH_def, P, mkParamsRB, max_eq_left hrB]
  have h_rg : Filter.Tendsto (fun rB ↦ (P rB).rB * ssG (P rB)) Filter.atTop
      (nhds (betaH / (rD * (1 - betaH)))) := by
    refine (tendsto_mul_gRatio_atTop_rB hbH0 hbH1 hbL0 hrD_pos).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with rB hrB
    simp only [ssG_def, P, mkParamsRB, max_eq_left hrB]
  have h_g : Filter.Tendsto (fun rB ↦ ssG (P rB)) Filter.atTop (nhds 0) := by
    refine (h_rg.div_atTop Filter.tendsto_id).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with rB hrB
    have hrB_ne : rB ≠ 0 := by linarith
    simp only [P, mkParamsRB, max_eq_left hrB, id_eq]; field_simp
  have h_ZB : Filter.Tendsto (fun rB ↦ ssZB (P rB)) Filter.atTop (nhds 0) := by
    refine (tendsto_normBirth_atTop_rB hbH0 hbH1 hbL0 hrD_pos).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with rB hrB
    simp only [ssZB_def, steadyStateH_def, P, mkParamsRB, max_eq_left hrB]
  have h_rZB : Filter.Tendsto (fun rB ↦ (P rB).rB * ssZB (P rB)) Filter.atTop
      (nhds (1 / (2 * h_inf))) := by
    refine (tendsto_mul_normBirth_atTop_rB hbH0 hbH1 hbL0 hrD_pos).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with rB hrB
    simp only [ssZB_def, steadyStateH_def, P, mkParamsRB, max_eq_left hrB]
  have h_ZD : Filter.Tendsto (fun rB ↦ normDeath rD (steadyStateH (P rB)) 1 1) Filter.atTop
      (nhds (normDeath rD h_inf 1 1)) := by
    have hden_lim := (hh_lim.div_const rD).add ((tendsto_const_nhds (x := (1 : ℝ))).sub hh_lim)
    have hden_ne : h_inf / rD + (1 - h_inf) ≠ 0 :=
      ne_of_gt (h_div_rD_add_one_sub_h_pos hrD_pos (le_of_lt hh_mem.1) (le_of_lt hh_mem.2))
    have hquot : Filter.Tendsto
        (fun rB ↦ (1 / 2 : ℝ) / (steadyStateH (P rB) / rD + (1 - steadyStateH (P rB))))
        Filter.atTop (nhds ((1 / 2 : ℝ) / (h_inf / rD + (1 - h_inf)))) :=
      tendsto_const_nhds.div hden_lim hden_ne
    rw [normDeath_at_cap zero_lt_one]
    refine hquot.congr fun rB ↦ ?_
    rw [normDeath_at_cap zero_lt_one]
  exact ⟨hh_lim, h_g, h_rg, h_ZB, h_rZB, h_ZD⟩

/-- Convergence of the steady-state `h_m` master ODE as `r_B \to \infty` (Appendix B.1,
corrected eq. 787). -/
theorem tendsto_mutantHDot_atTop_rB {alphaH alphaL betaH betaL rD : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrD : 1 ≤ rD) (h_m h_prev l_prev : ℝ) :
    Filter.Tendsto
      (fun rB ↦
        let p := mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD rB
        mutantHDot p (steadyStateH p) h_m h_prev l_prev 1 1)
      Filter.atTop
      (nhds (infBirthMutantHDot alphaH betaH rD (infBirthSteadyStateH betaH rD) h_m h_prev)) := by
  set P := mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD
  have hrD_pos : 0 < rD := by linarith
  have hh_ne : infBirthSteadyStateH betaH rD ≠ 0 :=
    ne_of_gt (infBirthSteadyStateH_mem_Ioo hbH0 hbH1 hrD_pos).1
  rcases tendsto_rb_building_blocks haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD with
    ⟨_, _, _, h_ZB, h_rZB, h_ZD⟩
  have hcomb :=
    ((((tendsto_const_nhds (x := 1 - (alphaH + betaH))).mul
        ((tendsto_const_nhds (x := h_m)).mul h_rZB)).add
      ((tendsto_const_nhds (x := alphaH)).mul
        ((tendsto_const_nhds (x := h_prev)).mul h_rZB))).add
      ((tendsto_const_nhds (x := betaL)).mul
        ((tendsto_const_nhds (x := l_prev)).mul h_ZB))).sub
      ((tendsto_const_nhds (x := h_m / rD)).mul h_ZD)
  have hlim_eq :
      (1 - (alphaH + betaH)) * (h_m * (1 / (2 * infBirthSteadyStateH betaH rD))) +
        alphaH * (h_prev * (1 / (2 * infBirthSteadyStateH betaH rD))) +
        betaL * (l_prev * 0) -
        (h_m / rD) * normDeath rD (infBirthSteadyStateH betaH rD) 1 1 =
      infBirthMutantHDot alphaH betaH rD (infBirthSteadyStateH betaH rD) h_m h_prev := by
    rw [infBirthMutantHDot_def]; field_simp; ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr fun rB ↦ ?_
  dsimp only [P, mkParamsRB]
  rw [mutantHDot_def, SelectionParams.rhoH_def, ← ssZB_def]; ring

/-- Convergence of the steady-state `\ell_m` master ODE as `r_B \to \infty` (Appendix B.1,
eq. 788). -/
theorem tendsto_mutantLDot_atTop_rB {alphaH alphaL betaH betaL rD : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrD : 1 ≤ rD) (l_m l_prev h_prev : ℝ) :
    Filter.Tendsto
      (fun rB ↦
        let p := mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD rB
        mutantLDot p (steadyStateH p) l_m l_prev h_prev 1 1)
      Filter.atTop
      (nhds (infBirthMutantLDot betaH rD (infBirthSteadyStateH betaH rD) l_m h_prev)) := by
  set P := mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD
  have hrD_pos : 0 < rD := by linarith
  have hh_ne : infBirthSteadyStateH betaH rD ≠ 0 :=
    ne_of_gt (infBirthSteadyStateH_mem_Ioo hbH0 hbH1 hrD_pos).1
  rcases tendsto_rb_building_blocks haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD with
    ⟨_, _, _, h_ZB, h_rZB, h_ZD⟩
  have hcomb :=
    ((((tendsto_const_nhds (x := 1 - (alphaL + betaL))).mul
        ((tendsto_const_nhds (x := l_m)).mul h_ZB)).add
      ((tendsto_const_nhds (x := alphaL)).mul
        ((tendsto_const_nhds (x := l_prev)).mul h_ZB))).add
      ((tendsto_const_nhds (x := betaH)).mul
        ((tendsto_const_nhds (x := h_prev)).mul h_rZB))).sub
      ((tendsto_const_nhds (x := l_m)).mul h_ZD)
  have hlim_eq :
      (1 - (alphaL + betaL)) * (l_m * 0) +
        alphaL * (l_prev * 0) +
        betaH * (h_prev * (1 / (2 * infBirthSteadyStateH betaH rD))) -
        l_m * normDeath rD (infBirthSteadyStateH betaH rD) 1 1 =
      infBirthMutantLDot betaH rD (infBirthSteadyStateH betaH rD) l_m h_prev := by
    rw [infBirthMutantLDot_def]; field_simp; ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr fun rB ↦ ?_
  dsimp only [P, mkParamsRB]
  rw [mutantLDot_def, SelectionParams.rhoL_def, ← ssZB_def]; ring

/-- Limit `\lim_{r_B \to \infty} \tau = r_D (1 - \beta_H) / (2 h(\infty, r_D))` (Appendix B.1,
line 799). -/
theorem tendsto_tau_atTop_rB {alphaH alphaL betaH betaL rD : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrD : 1 ≤ rD) :
    Filter.Tendsto
      (fun rB ↦ tau (mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD rB))
      Filter.atTop (nhds (rD * (1 - betaH) / (2 * infBirthSteadyStateH betaH rD))) := by
  set P := mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD
  have hrD_pos : 0 < rD := by linarith
  have h1mH : 0 < 1 - betaH := by linarith
  have hh_ne : infBirthSteadyStateH betaH rD ≠ 0 :=
    ne_of_gt (infBirthSteadyStateH_mem_Ioo hbH0 hbH1 hrD_pos).1
  have hH_ne : betaH ≠ 0 := ne_of_gt hbH0
  rcases tendsto_rb_building_blocks haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD with
    ⟨_, _, h_rg, h_ZB, _, _⟩
  have h_div : Filter.Tendsto (fun rB ↦ ssZB (P rB) / ssG (P rB)) Filter.atTop
      (nhds (rD * (1 - betaH) / (2 * infBirthSteadyStateH betaH rD * betaH))) := by
    refine (tendsto_normBirth_div_gRatio_atTop_rB hbH0 hbH1 hbL0 hrD_pos).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with rB hrB
    simp only [ssZB_def, ssG_def, steadyStateH_def, P, mkParamsRB, max_eq_left hrB]
  have hcomb := (h_div.mul_const betaH).add (((tendsto_const_nhds (x := betaL)).mul h_ZB).mul h_rg)
  have hlim_eq :
      rD * (1 - betaH) / (2 * infBirthSteadyStateH betaH rD * betaH) * betaH +
        betaL * 0 * (betaH / (rD * (1 - betaH))) =
      rD * (1 - betaH) / (2 * infBirthSteadyStateH betaH rD) := by field_simp; ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr fun rB ↦ ?_
  rw [tau_def]
  change (ssZB _ / ssG _) * betaH + betaL * ssZB _ * (_ * ssG _) =
    ssZB _ * (betaH / ssG _ + betaL * _ * ssG _); ring

/-- Limit `\lim_{r_B \to \infty} M_M = 0` (Appendix B.1, line 800). -/
theorem tendsto_coeffMM_atTop_rB {alphaH alphaL betaH betaL rD : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrD : 1 ≤ rD) :
    Filter.Tendsto
      (fun rB ↦ coeffMM (mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD rB))
      Filter.atTop (nhds 0) := by
  set P := mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD
  rcases tendsto_rb_building_blocks haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD with
    ⟨_, h_g, h_rg, h_ZB, _, _⟩
  have hnum : Filter.Tendsto
      (fun rB ↦ (P rB).rhoL * (P rB).betaH - (P rB).rB * (P rB).rhoH * (P rB).betaL * ssG (P rB))
      Filter.atTop
      (nhds ((alphaL + betaL) * betaH -
        (alphaH + betaH) * betaL * (betaH / (rD * (1 - betaH))))) := by
    have h1 : Filter.Tendsto (fun _ : ℝ ↦ (alphaL + betaL) * betaH) Filter.atTop
        (nhds ((alphaL + betaL) * betaH)) := tendsto_const_nhds
    refine (h1.sub ((tendsto_const_nhds (x := (alphaH + betaH) * betaL)).mul h_rg)).congr
      fun rB ↦ ?_
    dsimp only [P, mkParamsRB]; rw [SelectionParams.rhoH_def, SelectionParams.rhoL_def]
    dsimp only [mkParamsRB]; ring
  have hden : Filter.Tendsto (fun rB ↦ (P rB).betaH - (P rB).betaL * ssG (P rB))
      Filter.atTop (nhds betaH) := by
    simpa [P, mkParamsRB] using
      (tendsto_const_nhds (x := betaH)).sub ((tendsto_const_nhds (x := betaL)).mul h_g)
  simpa [P, coeffMM_def] using h_ZB.mul (hnum.div hden (ne_of_gt hbH0))

/-- Limit `\lim_{r_B \to \infty} M_S = (1 - h(\infty, r_D)) (\alpha_H + \beta_H) / \beta_H`
(Appendix B.1, line 801). -/
theorem tendsto_coeffMS_atTop_rB {alphaH alphaL betaH betaL rD : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrD : 1 ≤ rD) :
    Filter.Tendsto
      (fun rB ↦ coeffMS (mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD rB))
      Filter.atTop
      (nhds ((1 - infBirthSteadyStateH betaH rD) * (alphaH + betaH) / betaH)) := by
  set P := mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD
  have hrD_pos : 0 < rD := by linarith
  have hh_mem := infBirthSteadyStateH_mem_Ioo hbH0 hbH1 hrD_pos
  have h1mh_pos : 0 < 1 - infBirthSteadyStateH betaH rD := by linarith
  rcases tendsto_rb_building_blocks haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD with
    ⟨hh_lim, _, _, _, _, _⟩
  have h1mh_lim := (tendsto_const_nhds (x := (1 : ℝ))).sub hh_lim
  have hnum : Filter.Tendsto (fun rB : ℝ ↦ (alphaH + betaH) - (alphaL + betaL) / rB)
      Filter.atTop (nhds (alphaH + betaH)) := by
    simpa using (tendsto_const_nhds (x := alphaH + betaH)).sub
      ((tendsto_const_nhds (x := alphaL + betaL)).div_atTop Filter.tendsto_id)
  have hden : Filter.Tendsto
      (fun rB : ℝ ↦ betaH / (1 - steadyStateH (P rB)) - betaL / (rB * steadyStateH (P rB)))
      Filter.atTop (nhds (betaH / (1 - infBirthSteadyStateH betaH rD))) := by
    simpa using ((tendsto_const_nhds (x := betaH)).div h1mh_lim (ne_of_gt h1mh_pos)).sub
      ((tendsto_const_nhds (x := betaL)).div_atTop
        (Filter.tendsto_id.atTop_mul_pos hh_mem.1 hh_lim))
  have hden_ne : betaH / (1 - infBirthSteadyStateH betaH rD) ≠ 0 := by positivity
  have hquot := hnum.div hden hden_ne
  have hlim_eq : (alphaH + betaH) / (betaH / (1 - infBirthSteadyStateH betaH rD)) =
      (1 - infBirthSteadyStateH betaH rD) * (alphaH + betaH) / betaH := by
    have h1mh_ne : 1 - infBirthSteadyStateH betaH rD ≠ 0 := ne_of_gt h1mh_pos
    have hH_ne : betaH ≠ 0 := ne_of_gt hbH0; field_simp
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with rB hrB
  have hrB_ne : rB ≠ 0 := by linarith
  rw [coeffMS_def, SelectionParams.rhoH_def, SelectionParams.rhoL_def]
  have hp_rB : (P rB).rB = rB := by simp only [P, mkParamsRB, max_eq_left hrB]
  change ((alphaH + betaH) - (alphaL + betaL) / rB) /
      (betaH / (1 - steadyStateH (P rB)) - betaL / (rB * steadyStateH (P rB))) =
    ((P rB).rB * (alphaH + betaH) - (alphaL + betaL)) /
      ((P rB).rB * betaH / (1 - steadyStateH (P rB)) - betaL / steadyStateH (P rB))
  rw [hp_rB]
  have hh_p := steadyStateH_mem_Ioo (P rB)
  have hh_p_ne : steadyStateH (P rB) ≠ 0 := ne_of_gt hh_p.1
  have h1mh_p_ne : 1 - steadyStateH (P rB) ≠ 0 := by linarith [hh_p.2]
  field_simp

/-- Limit `\lim_{r_B \to \infty} S_M = 0` (Appendix B.1, line 802). -/
theorem tendsto_coeffSM_atTop_rB {alphaH alphaL betaH betaL rD : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrD : 1 ≤ rD) :
    Filter.Tendsto
      (fun rB ↦ coeffSM (mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD rB))
      Filter.atTop (nhds 0) := by
  set P := mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD
  have hrD_pos : 0 < rD := by linarith
  have h1mH : 0 < 1 - betaH := by linarith
  have hh_pos := (infBirthSteadyStateH_mem_Ioo hbH0 hbH1 hrD_pos).1
  rcases tendsto_rb_building_blocks haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD with
    ⟨hh_lim, h_g, h_rg, h_ZB, h_rZB, _⟩
  have h1mh_lim := (tendsto_const_nhds (x := (1 : ℝ))).sub hh_lim
  have h_rg_pos : 0 < betaH / (rD * (1 - betaH)) := by positivity
  have hfac1_num : Filter.Tendsto (fun rB ↦ ((P rB).rB * ssZB (P rB)) * ssZB (P rB) * betaH * betaL)
      Filter.atTop (nhds 0) := by
    simpa using ((h_rZB.mul h_ZB).mul_const betaH).mul_const betaL
  have hfac1_den : Filter.Tendsto
      (fun rB : ℝ ↦ betaH * steadyStateH (P rB) - (betaL / rB) * (1 - steadyStateH (P rB)))
      Filter.atTop (nhds (betaH * infBirthSteadyStateH betaH rD)) := by
    simpa using ((tendsto_const_nhds (x := betaH)).mul hh_lim).sub
      (((tendsto_const_nhds (x := betaL)).div_atTop Filter.tendsto_id).mul h1mh_lim)
  have hfac1_den_ne : betaH * infBirthSteadyStateH betaH rD ≠ 0 := by positivity
  have hfac2 : Filter.Tendsto
      (fun rB : ℝ ↦ betaH / ((P rB).rB * ssG (P rB)) - betaL * ssG (P rB) + alphaL / rB - alphaH)
      Filter.atTop (nhds (betaH / (betaH / (rD * (1 - betaH))) - betaL * 0 + 0 - alphaH)) :=
    ((((tendsto_const_nhds (x := betaH)).div h_rg (ne_of_gt h_rg_pos)).sub
      ((tendsto_const_nhds (x := betaL)).mul h_g)).add
      ((tendsto_const_nhds (x := alphaL)).div_atTop Filter.tendsto_id)).sub tendsto_const_nhds
  have hprod := (hfac1_num.div hfac1_den hfac1_den_ne).mul hfac2
  rw [zero_div, zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with rB hrB
  have hrB_ne : rB ≠ 0 := by linarith
  rw [coeffSM_def]
  have hp_rB : (P rB).rB = rB := by simp only [P, mkParamsRB, max_eq_left hrB]
  change (((P rB).rB * ssZB (P rB)) * ssZB (P rB) * betaH * betaL /
        (betaH * steadyStateH (P rB) - (betaL / rB) * (1 - steadyStateH (P rB)))) *
      (betaH / ((P rB).rB * ssG (P rB)) - betaL * ssG (P rB) + alphaL / rB - alphaH) =
    ((P rB).rB * (ssZB (P rB)) ^ 2 * betaH * betaL /
        ((P rB).rB * betaH * steadyStateH (P rB) - betaL * (1 - steadyStateH (P rB)))) *
      (betaH / ssG (P rB) - (P rB).rB * betaL * ssG (P rB) + alphaL - (P rB).rB * alphaH)
  rw [hp_rB]; field_simp

/-- Limit `\lim_{r_B \to \infty} S_S = \alpha_H / (2 h(\infty, r_D))` (Appendix B.1, line 803). -/
theorem tendsto_coeffSS_atTop_rB {alphaH alphaL betaH betaL rD : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrD : 1 ≤ rD) :
    Filter.Tendsto
      (fun rB ↦ coeffSS (mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD rB))
      Filter.atTop (nhds (alphaH / (2 * infBirthSteadyStateH betaH rD))) := by
  set P := mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD
  have hrD_pos : 0 < rD := by linarith
  have hh_ne : infBirthSteadyStateH betaH rD ≠ 0 :=
    ne_of_gt (infBirthSteadyStateH_mem_Ioo hbH0 hbH1 hrD_pos).1
  have hH_ne : betaH ≠ 0 := ne_of_gt hbH0
  rcases tendsto_rb_building_blocks haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD with
    ⟨_, h_g, h_rg, h_ZB, h_rZB, _⟩
  have hnum : Filter.Tendsto
      (fun rB ↦ ((P rB).rB * ssZB (P rB)) * betaH * alphaH +
        ssZB (P rB) * betaH * betaL * ((P rB).rB * ssG (P rB) - 1) -
        ssZB (P rB) * alphaL * betaL * ssG (P rB))
      Filter.atTop (nhds ((1 / (2 * infBirthSteadyStateH betaH rD)) * betaH * alphaH)) := by
    simpa using (((h_rZB.mul_const betaH).mul_const alphaH).add
      (((h_ZB.mul_const betaH).mul_const betaL).mul
        (h_rg.sub (tendsto_const_nhds (x := (1 : ℝ)))))).sub
      (((h_ZB.mul_const alphaL).mul_const betaL).mul h_g)
  have hden : Filter.Tendsto (fun rB ↦ betaH - ssG (P rB) * betaL)
      Filter.atTop (nhds betaH) := by
    simpa using (tendsto_const_nhds (x := betaH)).sub (h_g.mul_const betaL)
  have hquot := hnum.div hden hH_ne
  have hlim_eq : (1 / (2 * infBirthSteadyStateH betaH rD)) * betaH * alphaH / betaH =
      alphaH / (2 * infBirthSteadyStateH betaH rD) := by field_simp
  rw [hlim_eq] at hquot
  refine hquot.congr fun rB ↦ ?_
  rw [coeffSS_def]
  change ((_ * ssZB _) * betaH * alphaH + ssZB _ * betaH * betaL * (_ * ssG _ - 1) -
      ssZB _ * alphaL * betaL * ssG _) / (betaH - ssG _ * betaL) =
    ssZB _ * ((_ * betaH * alphaH + betaH * betaL * (_ * ssG _ - 1) -
      alphaL * betaL * ssG _) / (betaH - ssG _ * betaL)); ring

/-- Limit `\lim_{r_B \to \infty} \mu = \alpha_H / (2 h(\infty, r_D))` of the mean mutation
accumulation rate under large positive selection (Appendix B.1). -/
theorem tendsto_mu_atTop_rB {alphaH alphaL betaH betaL rD : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrD : 1 ≤ rD) :
    Filter.Tendsto
      (fun rB ↦ mu (mkParamsRB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD rB))
      Filter.atTop (nhds (alphaH / (2 * infBirthSteadyStateH betaH rD))) := by
  have hrD_pos : 0 < rD := by linarith
  have h1mH : 0 < 1 - betaH := by linarith
  have hh_pos := (infBirthSteadyStateH_mem_Ioo hbH0 hbH1 hrD_pos).1
  have htau_ne : rD * (1 - betaH) / (2 * infBirthSteadyStateH betaH rD) ≠ 0 := by positivity
  simpa [mu_def] using
    ((tendsto_coeffSM_atTop_rB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD).div
      (tendsto_tau_atTop_rB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD) htau_ne).add
      (tendsto_coeffSS_atTop_rB haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrD)

/-! ## Section 3: Appendix B.2 — Limit of Large Negative Selection (`r_D \to \infty`) -/

/-- Limiting `r_D = \infty` high-affinity fraction drift `\partial_t h = \ell Z_B \bar\beta_L +
h (1 - \bar\beta_H) Z_B` at carrying capacity (Appendix B.2, line 812). -/
@[expose] def infDeathHDot (q : TwoDaughterParams) (h : ℝ) : ℝ :=
  (1 - h) * normBirth q.rB h 1 1 * q.barBetaL + h * (1 - q.barBetaH) * normBirth q.rB h 1 1

theorem infDeathHDot_def (q : TwoDaughterParams) (h : ℝ) :
    infDeathHDot q h =
      (1 - h) * normBirth q.rB h 1 1 * q.barBetaL + h * (1 - q.barBetaH) * normBirth q.rB h 1 1 :=
  rfl

/-- Strict positivity `0 < \partial_t h` on `[0, 1]` in the large negative selection limit
whenever `\bar\beta_H < 1` and `0 < \bar\beta_L` (Appendix B.2, line 814). -/
theorem infDeathHDot_pos (q : TwoDaughterParams) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 < infDeathHDot q h := by
  have hrB : 0 < q.rB := by linarith [q.rB_ge_one]
  have hzB_pos : 0 < normBirth q.rB h 1 1 := by
    rw [normBirth_at_cap zero_lt_one]
    have := rB_mul_h_add_one_sub_h_pos hrB hh0 hh1; positivity
  have h1mH : 0 < 1 - q.barBetaH := by
    rw [TwoDaughterParams.barBetaH_def]; linarith [q.barBetaH_lt_one]
  have hL : 0 < q.barBetaL := q.barBetaL_pos
  rw [infDeathHDot_def]
  by_cases h0 : h = 0
  · subst h0; simp only [sub_zero, one_mul, zero_mul, add_zero]; positivity
  · have hh_pos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm h0)
    have h1 : 0 ≤ (1 - h) * normBirth q.rB h 1 1 * q.barBetaL := by
      have : 0 ≤ 1 - h := sub_nonneg.mpr hh1; positivity
    have h2 : 0 < h * (1 - q.barBetaH) * normBirth q.rB h 1 1 := by positivity
    linarith

/-- Linear variance growth rate `C_2[t^1] = \mu + \frac{2 S_M}{\tau} (\frac{M_M}{\tau} + M_S -
\frac{\mu}{\tau})` (`\eqref{eq_Cta-1}`, line 580). -/
@[expose] def varSlope (p : SelectionParams) : ℝ :=
  mu p + 2 * coeffSM p / tau p * (coeffMM p / tau p + coeffMS p - mu p / tau p)

theorem varSlope_def (p : SelectionParams) :
    varSlope p =
      mu p + 2 * coeffSM p / tau p * (coeffMM p / tau p + coeffMS p - mu p / tau p) := rfl

/-- Family of `SelectionParams` indexed by death fitness `r_D \in \mathbb{R}` (clamped below at `1`)
with fixed mutation rates and birth fitness `r_B \ge 1`. -/
@[expose] def mkParamsRD {alphaH alphaL betaH betaL rB : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrB : 1 ≤ rB) (rD : ℝ) : SelectionParams where
  alphaH := alphaH; alphaL := alphaL; betaH := betaH; betaL := betaL
  rB := rB; rD := max rD 1
  alphaH_nonneg := haH; alphaL_nonneg := haL; betaH_pos := hbH0; betaL_pos := hbL0
  betaH_lt_one := hbH1; betaL_lt_one := hbL1; rhoH_le_one := hrhoH; rhoL_le_one := hrhoL
  rB_ge_one := hrB; rD_ge_one := le_max_right rD 1

private lemma tendsto_rd_building_blocks {alphaH alphaL betaH betaL rB : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrB : 1 ≤ rB) :
    let P := mkParamsRD haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrB
    Filter.Tendsto (fun rD ↦ ssG (P rD)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun rD ↦ steadyStateH (P rD)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun rD ↦ ssZB (P rD)) Filter.atTop (nhds (1 / (2 * rB))) := by
  intro P
  have hrB_pos : 0 < rB := by linarith
  have h_g : Filter.Tendsto (fun rD ↦ ssG (P rD)) Filter.atTop (nhds 0) := by
    have hmul := tendsto_mul_gRatio_atTop_rB hbH0 hbH1 hbL0 hrB_pos
    refine (hmul.div_atTop Filter.tendsto_id).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with rD hrD
    have hrD_ne : rD ≠ 0 := by linarith
    simp only [id_eq, ssG_def, P, mkParamsRD, max_eq_left hrD]; rw [mul_comm rB rD]; field_simp
  have hh_lim : Filter.Tendsto (fun rD ↦ steadyStateH (P rD)) Filter.atTop (nhds 1) := by
    refine (tendsto_steadyStateH_atTop_rD hbH0 hbH1 hbL0 hrB_pos).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with rD hrD
    simp only [steadyStateH_def, P, mkParamsRD, max_eq_left hrD]
  have h_ZB : Filter.Tendsto (fun rD ↦ ssZB (P rD)) Filter.atTop (nhds (1 / (2 * rB))) := by
    have hden_lim : Filter.Tendsto (fun rD ↦ rB * steadyStateH (P rD) + (1 - steadyStateH (P rD)))
        Filter.atTop (nhds rB) := by
      simpa using ((tendsto_const_nhds (x := rB)).mul hh_lim).add
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hh_lim)
    have hquot : Filter.Tendsto (fun rD ↦ (1 / 2 : ℝ) / (rB * steadyStateH (P rD) +
        (1 - steadyStateH (P rD)))) Filter.atTop (nhds ((1 / 2 : ℝ) / rB)) :=
      tendsto_const_nhds.div hden_lim (ne_of_gt hrB_pos)
    rw [show (1 / 2 : ℝ) / rB = 1 / (2 * rB) by ring] at hquot
    refine hquot.congr fun rD ↦ ?_
    rw [ssZB_def, normBirth_at_cap zero_lt_one]; rfl
  exact ⟨h_g, hh_lim, h_ZB⟩

/-- Limit `\lim_{r_D \to \infty} \mu = \alpha_H / 2` of the mean mutation accumulation rate
under large negative selection (Appendix B.2, line 824). -/
theorem tendsto_mu_atTop_rD {alphaH alphaL betaH betaL rB : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrB : 1 ≤ rB) :
    Filter.Tendsto
      (fun rD ↦ mu (mkParamsRD haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrB rD))
      Filter.atTop (nhds (alphaH / 2)) := by
  have hrB_pos : 0 < rB := by linarith
  have hrB_ne : rB ≠ 0 := ne_of_gt hrB_pos
  have hH_ne : betaH ≠ 0 := ne_of_gt hbH0
  rcases tendsto_rd_building_blocks haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrB with
    ⟨h_g, _, h_ZB⟩
  set P := mkParamsRD haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrB
  have hnum : Filter.Tendsto
      (fun rD ↦ alphaH * betaH + alphaL * betaL * (ssG (P rD)) ^ 2 + 2 * betaH * betaL * ssG (P rD))
      Filter.atTop (nhds (alphaH * betaH)) := by
    simpa using ((tendsto_const_nhds (x := alphaH * betaH)).add
      ((tendsto_const_nhds (x := alphaL * betaL)).mul (h_g.pow 2))).add
      ((tendsto_const_nhds (x := 2 * betaH * betaL)).mul h_g)
  have hden : Filter.Tendsto (fun rD ↦ betaH + rB * betaL * (ssG (P rD)) ^ 2)
      Filter.atTop (nhds betaH) := by
    simpa using (tendsto_const_nhds (x := betaH)).add
      ((tendsto_const_nhds (x := rB * betaL)).mul (h_g.pow 2))
  have hcomb := ((tendsto_const_nhds (x := rB)).mul h_ZB).mul (hnum.div hden hH_ne)
  rw [show rB * (1 / (2 * rB)) * (alphaH * betaH / betaH) = alphaH / 2 by field_simp] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with rD hrD
  have hsel : 1 < (P rD).rB * (P rD).rD := by
    simp only [P, mkParamsRD, max_eq_left (le_of_lt hrD)]
    exact one_lt_mul_of_le_of_lt hrB hrD
  rw [mu_eq_explicit _ hsel]
  have hg_ne : ssG (P rD) ≠ 0 := ne_of_gt (ssG_pos (P rD))
  change rB * ssZB (P rD) *
      ((alphaH * betaH + alphaL * betaL * (ssG (P rD)) ^ 2 + 2 * betaH * betaL * ssG (P rD)) /
        (betaH + rB * betaL * (ssG (P rD)) ^ 2)) =
    rB * ssZB (P rD) *
      ((alphaH * betaH / ssG (P rD) + alphaL * betaL * ssG (P rD) + 2 * betaH * betaL) /
        (betaH / ssG (P rD) + rB * betaL * ssG (P rD)))
  field_simp

/-- Limit `\lim_{r_D \to \infty} C_2[t^1] = \alpha_H / 2` of the variance growth rate under
large negative selection, matching the mean growth rate `\alpha_H / 2` (Appendix B.2, line 833). -/
theorem tendsto_varSlope_atTop_rD {alphaH alphaL betaH betaL rB : ℝ}
    (haH : 0 ≤ alphaH) (haL : 0 ≤ alphaL)
    (hbH0 : 0 < betaH) (hbL0 : 0 < betaL) (hbH1 : betaH < 1) (hbL1 : betaL < 1)
    (hrhoH : alphaH + betaH ≤ 1) (hrhoL : alphaL + betaL ≤ 1)
    (hrB : 1 ≤ rB) :
    Filter.Tendsto
      (fun rD ↦ varSlope (mkParamsRD haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrB rD))
      Filter.atTop (nhds (alphaH / 2)) := by
  set P := mkParamsRD haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrB
  have hrB_pos : 0 < rB := by linarith
  have hrB_ne : rB ≠ 0 := ne_of_gt hrB_pos
  have hH_ne : betaH ≠ 0 := ne_of_gt hbH0
  have h_mu := tendsto_mu_atTop_rD haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrB
  rcases tendsto_rd_building_blocks haH haL hbH0 hbL0 hbH1 hbL1 hrhoH hrhoL hrB with
    ⟨h_g, h_h, h_ZB⟩
  have h_SS : Filter.Tendsto (fun rD ↦ coeffSS (P rD))
      Filter.atTop (nhds (alphaH / 2 - betaL / (2 * rB))) := by
    have hnum : Filter.Tendsto
        (fun rD ↦ rB * betaH * alphaH + betaH * betaL * (rB * ssG (P rD) - 1) -
          alphaL * betaL * ssG (P rD))
        Filter.atTop (nhds (rB * betaH * alphaH - betaH * betaL)) := by
      simpa [sub_eq_add_neg] using
        ((tendsto_const_nhds (x := rB * betaH * alphaH)).add
          ((tendsto_const_nhds (x := betaH * betaL)).mul
            (((tendsto_const_nhds (x := rB)).mul h_g).sub (tendsto_const_nhds (x := (1 : ℝ)))))).sub
          ((tendsto_const_nhds (x := alphaL * betaL)).mul h_g)
    have hden : Filter.Tendsto (fun rD ↦ betaH - ssG (P rD) * betaL)
        Filter.atTop (nhds betaH) := by
      simpa using (tendsto_const_nhds (x := betaH)).sub (h_g.mul_const betaL)
    have hquot := h_ZB.mul (hnum.div hden hH_ne)
    rw [show (1 / (2 * rB)) * ((rB * betaH * alphaH - betaH * betaL) / betaH) =
        alphaH / 2 - betaL / (2 * rB) by field_simp] at hquot
    refine hquot.congr fun rD ↦ ?_
    rw [coeffSS_def]; rfl
  have h_SM_div_tau : Filter.Tendsto (fun rD ↦ coeffSM (P rD) / tau (P rD))
      Filter.atTop (nhds (betaL / (2 * rB))) := by
    have hsub := h_mu.sub h_SS
    rw [show alphaH / 2 - (alphaH / 2 - betaL / (2 * rB)) = betaL / (2 * rB) by ring] at hsub
    refine hsub.congr fun rD ↦ ?_
    rw [mu_def]; ring
  have h_inv_tau : Filter.Tendsto (fun rD ↦ (tau (P rD))⁻¹) Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun rD ↦ ssZB (P rD) * (betaH + betaL * rB * (ssG (P rD)) ^ 2))
        Filter.atTop (nhds ((1 / (2 * rB)) * betaH)) := by
      simpa using h_ZB.mul ((tendsto_const_nhds (x := betaH)).add
        ((tendsto_const_nhds (x := betaL * rB)).mul (h_g.pow 2)))
    have hden_ne : (1 / (2 * rB)) * betaH ≠ 0 := by positivity
    have hquot := h_g.div hden hden_ne
    rw [zero_div] at hquot
    refine hquot.congr fun rD ↦ ?_
    rw [tau_def]
    have hg_ne : ssG (P rD) ≠ 0 := ne_of_gt (ssG_pos (P rD))
    change ssG (P rD) / (ssZB (P rD) * (betaH + betaL * rB * (ssG (P rD)) ^ 2)) =
      (ssZB (P rD) * (betaH / ssG (P rD) + betaL * rB * ssG (P rD)))⁻¹
    field_simp
  have h_MM : Filter.Tendsto (fun rD ↦ coeffMM (P rD))
      Filter.atTop (nhds ((1 / (2 * rB)) * ((alphaL + betaL) * betaH / betaH))) := by
    have hnum : Filter.Tendsto
        (fun rD ↦ (alphaL + betaL) * betaH - rB * (alphaH + betaH) * betaL * ssG (P rD))
        Filter.atTop (nhds ((alphaL + betaL) * betaH)) := by
      simpa using (tendsto_const_nhds (x := (alphaL + betaL) * betaH)).sub
        ((tendsto_const_nhds (x := rB * (alphaH + betaH) * betaL)).mul h_g)
    have hden : Filter.Tendsto (fun rD ↦ betaH - betaL * ssG (P rD))
        Filter.atTop (nhds betaH) := by
      simpa using (tendsto_const_nhds (x := betaH)).sub ((tendsto_const_nhds (x := betaL)).mul h_g)
    refine (h_ZB.mul (hnum.div hden hH_ne)).congr fun rD ↦ ?_
    rw [coeffMM_def, SelectionParams.rhoH_def, SelectionParams.rhoL_def]; rfl
  have h_MS : Filter.Tendsto (fun rD ↦ coeffMS (P rD)) Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto (fun rD ↦ (rB * (alphaH + betaH) - (alphaL + betaL)) * ssG (P rD))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := rB * (alphaH + betaH) - (alphaL + betaL))).mul h_g
    have hden : Filter.Tendsto
        (fun rD ↦ betaH * (1 + rB * ssG (P rD)) - betaL * ssG (P rD) / steadyStateH (P rD))
        Filter.atTop (nhds betaH) := by
      simpa using ((tendsto_const_nhds (x := betaH)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := rB)).mul h_g))).sub
        (((tendsto_const_nhds (x := betaL)).mul h_g).div h_h one_ne_zero)
    have hquot := hnum.div hden hH_ne
    rw [zero_div] at hquot
    refine hquot.congr fun rD ↦ ?_
    rw [coeffMS_def, SelectionParams.rhoH_def, SelectionParams.rhoL_def]
    have hg_ne : ssG (P rD) ≠ 0 := ne_of_gt (ssG_pos (P rD))
    have h1 : 1 + rB * ssG (P rD) ≠ 0 := by have := ssG_pos (P rD); positivity
    have h1mh : 1 - steadyStateH (P rD) = rB * ssG (P rD) / (1 + rB * ssG (P rD)) := by
      rw [steadyStateH_def, ← ssG_def]
      change 1 - 1 / (1 + rB * ssG (P rD)) = rB * ssG (P rD) / (1 + rB * ssG (P rD))
      field_simp; ring
    have hh_ne : steadyStateH (P rD) ≠ 0 := ne_of_gt (steadyStateH_mem_Ioo (P rD)).1
    change (rB * (alphaH + betaH) - (alphaL + betaL)) * ssG (P rD) /
        (betaH * (1 + rB * ssG (P rD)) - betaL * ssG (P rD) / steadyStateH (P rD)) =
      (rB * (alphaH + betaH) - (alphaL + betaL)) /
        (rB * betaH / (1 - steadyStateH (P rD)) - betaL / steadyStateH (P rD))
    rw [h1mh]; field_simp
  have h_bracket : Filter.Tendsto
      (fun rD ↦ coeffMM (P rD) / tau (P rD) + coeffMS (P rD) - mu (P rD) / tau (P rD))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun rD ↦ coeffMM (P rD) * (tau (P rD))⁻¹) Filter.atTop (nhds 0) := by
      simpa using h_MM.mul h_inv_tau
    have h3 : Filter.Tendsto (fun rD ↦ mu (P rD) * (tau (P rD))⁻¹) Filter.atTop (nhds 0) := by
      simpa using h_mu.mul h_inv_tau
    simpa [div_eq_mul_inv] using (h1.add h_MS).sub h3
  have htotal := h_mu.add (((tendsto_const_nhds (x := (2 : ℝ))).mul h_SM_div_tau).mul h_bracket)
  rw [show alphaH / 2 + 2 * (betaL / (2 * rB)) * 0 = alphaH / 2 by ring] at htotal
  refine htotal.congr fun rD ↦ ?_
  rw [varSlope_def]; ring

/-- Exact `r_D = \infty` hierarchical moment ODE `\partial_t \mathcal{M}_k = \gamma \sum_{w=0}^{k-1}
\binom{k}{w} \mathcal{M}_w` with `\gamma = \bar\alpha_H / 2` (Appendix B.2, line 822). -/
@[expose] def infDeathMomentDot (gamma : ℝ) (M : ℕ → ℝ) (k : ℕ) : ℝ :=
  gamma * ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * M w

theorem infDeathMomentDot_def (gamma : ℝ) (M : ℕ → ℝ) (k : ℕ) :
    infDeathMomentDot gamma M k =
      gamma * ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * M w := rfl

@[simp] theorem infDeathMomentDot_zero (gamma : ℝ) (M : ℕ → ℝ) :
    infDeathMomentDot gamma M 0 = 0 := by simp [infDeathMomentDot_def]

theorem infDeathMomentDot_one (gamma : ℝ) (M : ℕ → ℝ) :
    infDeathMomentDot gamma M 1 = gamma * M 0 := by simp [infDeathMomentDot_def]

theorem infDeathMomentDot_two (gamma : ℝ) (M : ℕ → ℝ) :
    infDeathMomentDot gamma M 2 = gamma * (M 0 + 2 * M 1) := by
  simp [infDeathMomentDot_def, Finset.sum_range_succ]

theorem infDeathMomentDot_three (gamma : ℝ) (M : ℕ → ℝ) :
    infDeathMomentDot gamma M 3 = gamma * (M 0 + 3 * M 1 + 3 * M 2) := by
  simp [infDeathMomentDot_def, Finset.sum_range_succ, Nat.choose]

/-- Derivation of the `r_D = \infty` moment ODE `\partial_t \mathcal{M}_k = \gamma \sum_{w=0}^{k-1}
\binom{k}{w} \mathcal{M}_w` from `\partial_t h_m = \gamma (h_{m-1} - h_m)` for distributions
supported below `M` (`h_M = 0`) (Appendix B.2, lines 818–822). -/
theorem sum_infDeathMutantHDot_eq_infDeathMomentDot (gamma : ℝ) (h_m : ℕ → ℝ)
    (M k : ℕ) (hM : h_m M = 0) :
    ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k *
        (gamma * ((if m = 0 then 0 else h_m (m - 1)) - h_m m)) =
      infDeathMomentDot gamma
        (fun w ↦ ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ w * h_m m) k := by
  have hexp :
      ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k *
          (gamma * ((if m = 0 then 0 else h_m (m - 1)) - h_m m)) =
        gamma * ((∑ m ∈ Finset.range (M + 1),
              (m : ℝ) ^ k * (if m = 0 then 0 else h_m (m - 1))) -
            ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k * h_m m) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hexp, sum_mul_pow_shift, Finset.sum_range_succ _ M, hM, mul_zero, add_zero]
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  rw [add_sub_cancel_left, Finset.sum_comm, infDeathMomentDot_def]
  refine congrArg (gamma * ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
  rw [← Finset.mul_sum, Finset.sum_range_succ _ M, hM, mul_zero, add_zero]

/-- Exact first-order solution `\mathcal{M}_1(t) = \gamma t + \theta_1^M` at `r_D = \infty`
(Appendix B.2, line 826). -/
@[expose] def infDeathM1 (gamma theta1 t : ℝ) : ℝ := gamma * t + theta1

/-- Exact second-order solution `\mathcal{M}_2(t) = \gamma^2 t^2 + (2 \gamma \theta_1^M + \gamma) t
+ \theta_2^M` at `r_D = \infty` (Appendix B.2, line 827). -/
@[expose] def infDeathM2 (gamma theta1 theta2 t : ℝ) : ℝ :=
  gamma ^ 2 * t ^ 2 + (2 * gamma * theta1 + gamma) * t + theta2

/-- Exact third-order solution `\mathcal{M}_3(t) = \gamma^3 t^3 + 3 \gamma^2 (\theta_1^M + 1) t^2
+ \gamma (3 \theta_2^M + 3 \theta_1^M + 1) t + \theta_3^M` at `r_D = \infty` (Appendix B.2,
line 828). -/
@[expose] def infDeathM3 (gamma theta1 theta2 theta3 t : ℝ) : ℝ :=
  gamma ^ 3 * t ^ 3 + 3 * gamma ^ 2 * (theta1 + 1) * t ^ 2 +
    gamma * (3 * theta2 + 3 * theta1 + 1) * t + theta3

theorem infDeathM1_def (gamma theta1 t : ℝ) : infDeathM1 gamma theta1 t = gamma * t + theta1 := rfl
theorem infDeathM2_def (gamma theta1 theta2 t : ℝ) :
    infDeathM2 gamma theta1 theta2 t =
      gamma ^ 2 * t ^ 2 + (2 * gamma * theta1 + gamma) * t + theta2 := rfl
theorem infDeathM3_def (gamma theta1 theta2 theta3 t : ℝ) :
    infDeathM3 gamma theta1 theta2 theta3 t =
      gamma ^ 3 * t ^ 3 + 3 * gamma ^ 2 * (theta1 + 1) * t ^ 2 +
        gamma * (3 * theta2 + 3 * theta1 + 1) * t + theta3 := rfl

@[simp] theorem infDeathM1_zero (gamma theta1 : ℝ) : infDeathM1 gamma theta1 0 = theta1 := by
  simp [infDeathM1_def]
@[simp] theorem infDeathM2_zero (gamma theta1 theta2 : ℝ) :
    infDeathM2 gamma theta1 theta2 0 = theta2 := by simp [infDeathM2_def]
@[simp] theorem infDeathM3_zero (gamma theta1 theta2 theta3 : ℝ) :
    infDeathM3 gamma theta1 theta2 theta3 0 = theta3 := by simp [infDeathM3_def]

/-- Vector of the first four exact moments `(1, \mathcal{M}_1(t), \mathcal{M}_2(t),
\mathcal{M}_3(t))` in the `r_D = \infty` limit. -/
@[expose] def infDeathMomentVec (gamma theta1 theta2 theta3 t : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => infDeathM1 gamma theta1 t
  | 2 => infDeathM2 gamma theta1 theta2 t
  | _ => infDeathM3 gamma theta1 theta2 theta3 t

/-- Derivative verification that `infDeathM1` solves the `k = 1` `r_D = \infty` moment ODE. -/
theorem infDeathM1_hasDerivAt (gamma theta1 theta2 theta3 t : ℝ) :
    HasDerivAt (infDeathM1 gamma theta1)
      (infDeathMomentDot gamma (infDeathMomentVec gamma theta1 theta2 theta3 t) 1) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ gamma * s + theta1) gamma t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul gamma).add_const theta1
  have hval : infDeathMomentDot gamma (infDeathMomentVec gamma theta1 theta2 theta3 t) 1 =
      gamma := by
    rw [infDeathMomentDot_one]; simp only [infDeathMomentVec]; ring
  rw [hval]; exact hd

/-- Derivative verification that `infDeathM2` solves the `k = 2` `r_D = \infty` moment ODE. -/
theorem infDeathM2_hasDerivAt (gamma theta1 theta2 theta3 t : ℝ) :
    HasDerivAt (infDeathM2 gamma theta1 theta2)
      (infDeathMomentDot gamma (infDeathMomentVec gamma theta1 theta2 theta3 t) 2) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ gamma ^ 2 * s ^ 2) (gamma ^ 2 * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul (gamma ^ 2)
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 * gamma * theta1 + gamma) * s)
      (2 * gamma * theta1 + gamma) t := by
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id t).const_mul (2 * gamma * theta1 + gamma)
  have hd := (h2.add h1).add_const theta2
  have hval : infDeathMomentDot gamma (infDeathMomentVec gamma theta1 theta2 theta3 t) 2 =
      gamma ^ 2 * (2 * t ^ 1) + (2 * gamma * theta1 + gamma) := by
    rw [infDeathMomentDot_two]; simp only [infDeathMomentVec, infDeathM1]; ring
  rw [hval]; convert hd using 1; ext s; simp only [Pi.add_apply]; rfl

/-- Derivative verification that `infDeathM3` solves the `k = 3` `r_D = \infty` moment ODE. -/
theorem infDeathM3_hasDerivAt (gamma theta1 theta2 theta3 t : ℝ) :
    HasDerivAt (infDeathM3 gamma theta1 theta2 theta3)
      (infDeathMomentDot gamma (infDeathMomentVec gamma theta1 theta2 theta3 t) 3) t := by
  have h3 : HasDerivAt (fun s : ℝ ↦ gamma ^ 3 * s ^ 3) (gamma ^ 3 * (3 * t ^ 2)) t :=
    (hasDerivAt_pow 3 t).const_mul (gamma ^ 3)
  have h2 : HasDerivAt (fun s : ℝ ↦ 3 * gamma ^ 2 * (theta1 + 1) * s ^ 2)
      (3 * gamma ^ 2 * (theta1 + 1) * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul (3 * gamma ^ 2 * (theta1 + 1))
  have h1 : HasDerivAt (fun s : ℝ ↦ gamma * (3 * theta2 + 3 * theta1 + 1) * s)
      (gamma * (3 * theta2 + 3 * theta1 + 1)) t := by
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id t).const_mul (gamma * (3 * theta2 + 3 * theta1 + 1))
  have hd := ((h3.add h2).add h1).add_const theta3
  have hval : infDeathMomentDot gamma (infDeathMomentVec gamma theta1 theta2 theta3 t) 3 =
      gamma ^ 3 * (3 * t ^ 2) + 3 * gamma ^ 2 * (theta1 + 1) * (2 * t ^ 1) +
        gamma * (3 * theta2 + 3 * theta1 + 1) := by
    rw [infDeathMomentDot_three]; simp only [infDeathMomentVec, infDeathM1, infDeathM2]; ring
  rw [hval]; convert hd using 1; ext s; simp only [Pi.add_apply]; rfl

private lemma eq_of_hasDerivAt_eq_of_zero_eq {f g : ℝ → ℝ} {d : ℝ → ℝ}
    (h0 : f 0 = g 0) (hf : ∀ t : ℝ, HasDerivAt f (d t) t)
    (hg : ∀ t : ℝ, HasDerivAt g (d t) t) :
    f = g := by
  have hconst := is_const_of_deriv_eq_zero
    (fun t ↦ ((hf t).sub (hg t)).differentiableAt)
    (fun t ↦ by rw [((hf t).sub (hg t)).deriv, sub_self])
  ext t; have ht := hconst t 0; simp only [Pi.sub_apply] at ht; linarith

/-- Uniqueness of the hierarchical solutions `(infDeathM1, infDeathM2, infDeathM3)` to the
`r_D = \infty` moment ODE system (Appendix B.2, lines 824–828). -/
theorem infDeathM1_M2_M3_unique (gamma theta1 theta2 theta3 : ℝ)
    (M : ℕ → ℝ → ℝ) (hM0 : ∀ t, M 0 t = 1)
    (h1_0 : M 1 0 = theta1) (h2_0 : M 2 0 = theta2) (h3_0 : M 3 0 = theta3)
    (hode : ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ t : ℝ,
      HasDerivAt (M k) (infDeathMomentDot gamma (fun w ↦ M w t) k) t) :
    M 1 = infDeathM1 gamma theta1 ∧
      M 2 = infDeathM2 gamma theta1 theta2 ∧
      M 3 = infDeathM3 gamma theta1 theta2 theta3 := by
  have hM1 : M 1 = infDeathM1 gamma theta1 := by
    refine eq_of_hasDerivAt_eq_of_zero_eq (by rw [h1_0, infDeathM1_zero])
      (hode 1 (by simp)) (fun t ↦ ?_)
    have hd := infDeathM1_hasDerivAt gamma theta1 theta2 theta3 t
    convert hd using 1; simp only [infDeathMomentDot_one, infDeathMomentVec, hM0 t]
  have hM2 : M 2 = infDeathM2 gamma theta1 theta2 := by
    refine eq_of_hasDerivAt_eq_of_zero_eq (by rw [h2_0, infDeathM2_zero])
      (hode 2 (by simp)) (fun t ↦ ?_)
    have hd := infDeathM2_hasDerivAt gamma theta1 theta2 theta3 t
    convert hd using 1; simp only [infDeathMomentDot_two, infDeathMomentVec, hM0 t, hM1]
  have hM3 : M 3 = infDeathM3 gamma theta1 theta2 theta3 := by
    refine eq_of_hasDerivAt_eq_of_zero_eq (by rw [h3_0, infDeathM3_zero])
      (hode 3 (by simp)) (fun t ↦ ?_)
    have hd := infDeathM3_hasDerivAt gamma theta1 theta2 theta3 t
    convert hd using 1; simp only [infDeathMomentDot_three, infDeathMomentVec, hM0 t, hM1, hM2]
  exact ⟨hM1, hM2, hM3⟩

/-- Exact variance `C_2(t) = \mathcal{M}_2(t) - \mathcal{M}_1(t)^2` at `r_D = \infty`
(Appendix B.2, line 832). -/
@[expose] def infDeathC2 (gamma theta1 theta2 t : ℝ) : ℝ :=
  infDeathM2 gamma theta1 theta2 t - (infDeathM1 gamma theta1 t) ^ 2

/-- Exact third central moment `C_3(t) = \mathcal{M}_3(t) - 3 \mathcal{M}_2(t) \mathcal{M}_1(t)
+ 2 \mathcal{M}_1(t)^3` at `r_D = \infty` (Appendix B.2, line 837). -/
@[expose] def infDeathC3 (gamma theta1 theta2 theta3 t : ℝ) : ℝ :=
  infDeathM3 gamma theta1 theta2 theta3 t -
    3 * infDeathM2 gamma theta1 theta2 t * infDeathM1 gamma theta1 t +
    2 * (infDeathM1 gamma theta1 t) ^ 3

/-- Skewness `\mathrm{Skew}(t) = C_3(t) / C_2(t)^{3/2}` at `r_D = \infty` (Appendix B.2,
line 842). -/
@[expose] def infDeathSkewness (gamma theta1 theta2 theta3 t : ℝ) : ℝ :=
  infDeathC3 gamma theta1 theta2 theta3 t /
    (infDeathC2 gamma theta1 theta2 t) ^ ((3 : ℝ) / 2)

theorem infDeathC2_def (gamma theta1 theta2 t : ℝ) :
    infDeathC2 gamma theta1 theta2 t =
      infDeathM2 gamma theta1 theta2 t - (infDeathM1 gamma theta1 t) ^ 2 := rfl
theorem infDeathC3_def (gamma theta1 theta2 theta3 t : ℝ) :
    infDeathC3 gamma theta1 theta2 theta3 t =
      infDeathM3 gamma theta1 theta2 theta3 t -
        3 * infDeathM2 gamma theta1 theta2 t * infDeathM1 gamma theta1 t +
        2 * (infDeathM1 gamma theta1 t) ^ 3 := rfl
theorem infDeathSkewness_def (gamma theta1 theta2 theta3 t : ℝ) :
    infDeathSkewness gamma theta1 theta2 theta3 t =
      infDeathC3 gamma theta1 theta2 theta3 t /
        (infDeathC2 gamma theta1 theta2 t) ^ ((3 : ℝ) / 2) := rfl

/-- Exact linear variance growth `C_2(t) = \gamma t + (\theta_2^M - (\theta_1^M)^2)` at
`r_D = \infty` (Appendix B.2, line 833). -/
theorem infDeathC2_eq (gamma theta1 theta2 t : ℝ) :
    infDeathC2 gamma theta1 theta2 t = gamma * t + (theta2 - theta1 ^ 2) := by
  rw [infDeathC2_def, infDeathM2_def, infDeathM1_def]; ring

/-- Exact linear third central moment growth `C_3(t) = \gamma t + (\theta_3^M - 3 \theta_2^M
\theta_1^M + 2 (\theta_1^M)^3)` at `r_D = \infty` (Appendix B.2, line 838). -/
theorem infDeathC3_eq (gamma theta1 theta2 theta3 t : ℝ) :
    infDeathC3 gamma theta1 theta2 theta3 t =
      gamma * t + (theta3 - 3 * theta2 * theta1 + 2 * theta1 ^ 3) := by
  rw [infDeathC3_def, infDeathM3_def, infDeathM2_def, infDeathM1_def]; ring

/-- Vanishing long-time skewness `\lim_{t \to \infty} \mathrm{Skew}(t) = 0` at `r_D = \infty`
whenever `\gamma > 0` (Appendix B.2, line 842). -/
theorem tendsto_infDeathSkewness_atTop {gamma : ℝ} (hgamma : 0 < gamma)
    (theta1 theta2 theta3 : ℝ) :
    Filter.Tendsto (infDeathSkewness gamma theta1 theta2 theta3) Filter.atTop (nhds 0) := by
  set c2 : ℝ := theta2 - theta1 ^ 2
  set c3 : ℝ := theta3 - 3 * theta2 * theta1 + 2 * theta1 ^ 3
  have hid_atTop : Filter.Tendsto (fun t : ℝ ↦ t) Filter.atTop Filter.atTop := Filter.tendsto_id
  have hc2_atTop : Filter.Tendsto (fun t : ℝ ↦ gamma * t + c2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop c2 (hid_atTop.const_mul_atTop hgamma)
  have hsqrt_atTop :
      Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (gamma * t + c2)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨t₀, ht₀⟩ := Filter.tendsto_atTop_atTop.mp hc2_atTop ((max B 0) ^ 2)
      refine ⟨t₀, fun t ht ↦ ?_⟩
      have h1 : max B 0 ≤ Real.sqrt (gamma * t + c2) := by
        rw [← Real.sqrt_sq (le_max_right B 0)]; exact Real.sqrt_le_sqrt (ht₀ t ht)
      exact le_trans (le_max_left B 0) h1
  have hratio1 :
      Filter.Tendsto (fun t : ℝ ↦ (gamma * t + c3) / (gamma * t + c2))
        Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ 1 + (c3 - c2) / (gamma * t + c2))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := c3 - c2)).div_atTop hc2_atTop)
    refine h0.congr' ?_
    filter_upwards [hc2_atTop.eventually_gt_atTop (0 : ℝ)] with t ht
    have ht_ne : gamma * t + c2 ≠ 0 := ne_of_gt ht; field_simp; ring
  have hprod := hratio1.mul ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_atTop)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hc2_atTop.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [infDeathSkewness_def, infDeathC3_eq, infDeathC2_eq]
  change ((gamma * t + c3) / (gamma * t + c2)) * (1 / Real.sqrt (gamma * t + c2)) =
    (gamma * t + c3) / (gamma * t + c2) ^ ((3 : ℝ) / 2)
  have hpow : (gamma * t + c2) ^ ((3 : ℝ) / 2) =
      (gamma * t + c2) * Real.sqrt (gamma * t + c2) := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpow, div_mul_eq_div_div, mul_one_div]

end Papers.arxiv_2312_05785
