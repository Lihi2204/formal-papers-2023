module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Ruggeri, Shigeru Taniguchi, "Effect
   of the dynamic pressure on the shock structure and sub-shocks formation in a mixture of
   polyatomic gases", arXiv:2305.10802 (v1), https://arxiv.org/abs/2305.10802v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10802.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibrium Subsystem Averages and Production-Vanishing Characterization

Formalizes Section 2.2 of Ruggeri–Taniguchi (`arXiv:2305.10802v1`): the equilibrium average
molecular mass $m(c)$ and ratio of specific heats $\gamma(c)$ (`\eqref{equ:avgTemp2}`), their
bounds and thermodynamic consistency with the constituent equations of state, and the sharp
equilibrium characterization when all production terms vanish (alongside the counterexample when
only the binary interchange terms vanish).

## Main declarations

- `avgMass`, `avgGamma`, `avgMass_eq_div`, `avgMass_pos`, `avgMass_bounds`,
  `avgGamma_sub_one_eq`, `avgGamma_gt_one`, `avgGamma_lt_five_thirds`: equilibrium mixture
  averages from `\eqref{equ:avgTemp2}` and their domain bounds.
- `avgPressure_eq_sum`, `avgInternalEnergy_eq_sum`: consistency of $p^{(\mathrm{eq})}$ and
  $\varepsilon_{\mathrm{int}}^{(\mathrm{eq})}$ with constituent sums at common temperature $T$.
- `equilibrium_vanishing_iff`, `interchange_zero_not_implies_dynPress_zero`: sharp equilibrium
  characterization and counterexample showing that vanishing of $\hat{m}_1, \hat{e}_1,
  \hat{\omega}_1$ alone permits nonzero dynamic pressures.

## Source correspondence

- `arXiv_shock_binary_ET6.tex` (`arXiv:2305.10802v1`):
  - Section 2.2 (line 240, `\eqref{equ:avgTemp2}`): `avgMass`, `avgGamma`,
    `avgPressure_eq_sum`, `avgInternalEnergy_eq_sum`, `equilibrium_vanishing_iff`,
    `interchange_zero_not_implies_dynPress_zero`.

## Formalization Notes

- Section 2.2 (line 240) states that vanishing of $\hat{m}_\alpha$, $\hat{e}_\alpha$, and
  $\hat{\omega}_\alpha$ via `\eqref{eq:production_interaction}` and `\eqref{eq:main_field}` yields
  $v_1 = v_2 = v$, $T_1 = T_2 = T$, and $\Pi_1 = \Pi_2 = 0$; in fact, the relaxation terms
  $-3\Pi_\alpha/\tau_\alpha = 0$ from `\eqref{finale1}` are also required to force
  $\Pi_1 = \Pi_2 = 0$ (`interchange_zero_not_implies_dynPress_zero`, `equilibrium_vanishing_iff`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_10802

section EquilibriumSubsystem

/-- Average molecular mass $m(c)$ defined by $\frac{1}{m} = \frac{c}{m_1} + \frac{1-c}{m_2}$. -/
def avgMass (m₁ m₂ c : ℝ) : ℝ :=
  (c / m₁ + (1 - c) / m₂)⁻¹

/-- Defining equation of `avgMass`. -/
theorem avgMass_def (m₁ m₂ c : ℝ) : avgMass m₁ m₂ c = (c / m₁ + (1 - c) / m₂)⁻¹ := by rfl

/-- Explicit rational expression for `avgMass` when $m_1, m_2 \ne 0$:
$m(c) = \frac{m_1 m_2}{c m_2 + (1 - c) m_1}$. -/
theorem avgMass_eq_div {m₁ m₂ c : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    avgMass m₁ m₂ c = (m₁ * m₂) / (c * m₂ + (1 - c) * m₁) := by
  rw [avgMass_def]
  have : c / m₁ + (1 - c) / m₂ = (c * m₂ + (1 - c) * m₁) / (m₁ * m₂) := by
    field_simp [hm₁, hm₂]
  rw [this, inv_div]

/-- Positivity of `avgMass` for $0 < m_1, m_2$ and $c \in [0, 1]$. -/
theorem avgMass_pos {m₁ m₂ c : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 < avgMass m₁ m₂ c := by
  rw [avgMass_def, inv_pos]
  by_cases hc : c = 0
  · subst hc; positivity
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    have h1 : 0 < c / m₁ := div_pos hcpos hm₁
    have h2 : 0 ≤ (1 - c) / m₂ := div_nonneg (sub_nonneg.mpr hc1) hm₂.le
    linarith

/-- Ratio $m(c) / m_1 = (c + (1 - c) (m_1 / m_2))^{-1}$. -/
theorem avgMass_div_m₁ {m₁ m₂ c : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    avgMass m₁ m₂ c / m₁ = (c + (1 - c) * (m₁ / m₂))⁻¹ := by
  rw [avgMass_eq_div hm₁ hm₂]
  field_simp [hm₁, hm₂]

/-- Ratio $m(c) / m_2 = (m_1 / m_2) (c + (1 - c) (m_1 / m_2))^{-1}$. -/
theorem avgMass_div_m₂ {m₁ m₂ c : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    avgMass m₁ m₂ c / m₂ = (m₁ / m₂) / (c + (1 - c) * (m₁ / m₂)) := by
  rw [avgMass_eq_div hm₁ hm₂]
  field_simp [hm₁, hm₂]

/-- Bounds $m_1 \le m(c) \le m_2$ when $0 < m_1 \le m_2$ and $0 \le c \le 1$. -/
theorem avgMass_bounds {m₁ m₂ c : ℝ} (hm₁ : 0 < m₁) (hm : m₁ ≤ m₂) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    m₁ ≤ avgMass m₁ m₂ c ∧ avgMass m₁ m₂ c ≤ m₂ := by
  have hm₂ : 0 < m₂ := lt_of_lt_of_le hm₁ hm
  have hpos : 0 < c * m₂ + (1 - c) * m₁ := by nlinarith
  rw [avgMass_eq_div hm₁.ne' hm₂.ne']
  constructor
  · rw [le_div_iff₀ hpos]
    have hdiff : m₁ * m₂ - m₁ * (c * m₂ + (1 - c) * m₁) = m₁ * (1 - c) * (m₂ - m₁) := by ring
    have hnonneg : 0 ≤ m₁ * (1 - c) * (m₂ - m₁) := by
      have hc1' : 0 ≤ 1 - c := sub_nonneg.mpr hc1
      have hm' : 0 ≤ m₂ - m₁ := sub_nonneg.mpr hm
      positivity
    linarith
  · rw [div_le_iff₀ hpos]
    have hdiff : m₂ * (c * m₂ + (1 - c) * m₁) - m₁ * m₂ = m₂ * c * (m₂ - m₁) := by ring
    have hnonneg : 0 ≤ m₂ * c * (m₂ - m₁) := by
      have hm' : 0 ≤ m₂ - m₁ := sub_nonneg.mpr hm
      positivity
    linarith

/-- Average ratio of specific heats $\gamma(c)$ defined by
$\frac{1}{\gamma - 1} = \frac{m}{m_1}\frac{c}{\gamma_1 - 1} +
\frac{m}{m_2}\frac{1 - c}{\gamma_2 - 1}$. -/
def avgGamma (m₁ m₂ γ₁ γ₂ c : ℝ) : ℝ :=
  1 + (avgMass m₁ m₂ c / m₁ * (c / (γ₁ - 1)) +
    avgMass m₁ m₂ c / m₂ * ((1 - c) / (γ₂ - 1)))⁻¹

/-- Defining equation of `avgGamma`. -/
theorem avgGamma_def (m₁ m₂ γ₁ γ₂ c : ℝ) :
    avgGamma m₁ m₂ γ₁ γ₂ c =
      1 + (avgMass m₁ m₂ c / m₁ * (c / (γ₁ - 1)) +
        avgMass m₁ m₂ c / m₂ * ((1 - c) / (γ₂ - 1)))⁻¹ := by rfl

/-- Explicit fractional formula for $\gamma(c) - 1$:
$\gamma(c) - 1 = \frac{c + (1-c)\mu}{\frac{c}{\gamma_1 - 1} + \frac{(1-c)\mu}{\gamma_2 - 1}}$
with $\mu = m_1/m_2$. -/
theorem avgGamma_sub_one_eq {m₁ m₂ γ₁ γ₂ c : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    avgGamma m₁ m₂ γ₁ γ₂ c - 1 =
      (c + (1 - c) * (m₁ / m₂)) /
        (c / (γ₁ - 1) + (1 - c) * (m₁ / m₂) / (γ₂ - 1)) := by
  rw [avgGamma_def, add_sub_cancel_left, avgMass_div_m₁ hm₁.ne' hm₂.ne',
    avgMass_div_m₂ hm₁.ne' hm₂.ne']
  have hcμ : 0 < c + (1 - c) * (m₁ / m₂) := by
    by_cases hc : c = 0
    · subst hc; positivity
    · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
      have hnonneg : 0 ≤ (1 - c) * (m₁ / m₂) := mul_nonneg (sub_nonneg.mpr hc1) (div_pos hm₁ hm₂).le
      linarith
  have h1 : (c + (1 - c) * (m₁ / m₂))⁻¹ * (c / (γ₁ - 1)) +
      (m₁ / m₂) / (c + (1 - c) * (m₁ / m₂)) * ((1 - c) / (γ₂ - 1)) =
      (c / (γ₁ - 1) + (1 - c) * (m₁ / m₂) / (γ₂ - 1)) / (c + (1 - c) * (m₁ / m₂)) := by
    field_simp [hcμ.ne']
  rw [h1, inv_div]

/-- If $1 < \gamma_1$ and $1 < \gamma_2$, then $1 < \gamma(c)$ for $0 < m_1, m_2$ and
$c \in [0, 1]$. -/
theorem avgGamma_gt_one {m₁ m₂ γ₁ γ₂ c : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    1 < avgGamma m₁ m₂ γ₁ γ₂ c := by
  rw [← sub_pos, avgGamma_sub_one_eq hm₁ hm₂ hc0 hc1]
  have hγ₁' : 0 < γ₁ - 1 := sub_pos.mpr hγ₁
  have hγ₂' : 0 < γ₂ - 1 := sub_pos.mpr hγ₂
  by_cases hc : c = 0
  · subst hc
    have hpos1 : 0 < 0 + (1 - 0) * (m₁ / m₂) := by positivity
    have hpos2 : 0 < 0 / (γ₁ - 1) + (1 - 0) * (m₁ / m₂) / (γ₂ - 1) := by positivity
    exact div_pos hpos1 hpos2
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    have hnum : 0 < c + (1 - c) * (m₁ / m₂) := by
      have : 0 ≤ (1 - c) * (m₁ / m₂) := mul_nonneg (sub_nonneg.mpr hc1) (div_pos hm₁ hm₂).le
      linarith
    have hden : 0 < c / (γ₁ - 1) + (1 - c) * (m₁ / m₂) / (γ₂ - 1) := by
      have h1 : 0 < c / (γ₁ - 1) := div_pos hcpos hγ₁'
      have h2 : 0 ≤ (1 - c) * (m₁ / m₂) / (γ₂ - 1) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (div_pos hm₁ hm₂).le) hγ₂'.le
      linarith
    exact div_pos hnum hden

/-- If $1 < \gamma_1 < 5/3$ and $1 < \gamma_2 < 5/3$, then $\gamma(c) < 5/3$ for $0 < m_1, m_2$
and $c \in [0, 1]$. -/
theorem avgGamma_lt_five_thirds {m₁ m₂ γ₁ γ₂ c : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    avgGamma m₁ m₂ γ₁ γ₂ c < 5 / 3 := by
  have hsub : avgGamma m₁ m₂ γ₁ γ₂ c - 1 < 2 / 3 := by
    rw [avgGamma_sub_one_eq hm₁ hm₂ hc0 hc1]
    have hA : (3 / 2 : ℝ) < (γ₁ - 1)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) (sub_pos.mpr hγ₁)]
      linarith
    have hB : (3 / 2 : ℝ) < (γ₂ - 1)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) (sub_pos.mpr hγ₂)]
      linarith
    have hcμ : 0 < c + (1 - c) * (m₁ / m₂) := by
      by_cases hc : c = 0
      · subst hc; positivity
      · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
        have hnonneg : 0 ≤ (1 - c) * (m₁ / m₂) :=
          mul_nonneg (sub_nonneg.mpr hc1) (div_pos hm₁ hm₂).le
        linarith
    have hden_gt : (3 / 2 : ℝ) * (c + (1 - c) * (m₁ / m₂)) <
        c / (γ₁ - 1) + (1 - c) * (m₁ / m₂) / (γ₂ - 1) := by
      have h1 : (3 / 2 : ℝ) * c ≤ c / (γ₁ - 1) := by
        rw [div_eq_mul_inv c, mul_comm c]
        exact mul_le_mul_of_nonneg_right hA.le hc0
      have h2 : (3 / 2 : ℝ) * ((1 - c) * (m₁ / m₂)) ≤ (1 - c) * (m₁ / m₂) / (γ₂ - 1) := by
        rw [div_eq_mul_inv ((1 - c) * (m₁ / m₂)), mul_comm ((1 - c) * (m₁ / m₂))]
        exact mul_le_mul_of_nonneg_right hB.le
          (mul_nonneg (sub_nonneg.mpr hc1) (div_pos hm₁ hm₂).le)
      by_cases hc : c = 0
      · subst hc
        have hy : 0 < (1 - 0) * (m₁ / m₂) := by positivity
        have h2s : (3 / 2 : ℝ) * ((1 - 0) * (m₁ / m₂)) <
            (1 - 0) * (m₁ / m₂) / (γ₂ - 1) := by
          rw [div_eq_mul_inv ((1 - 0) * (m₁ / m₂)), mul_comm ((1 - 0) * (m₁ / m₂))]
          exact mul_lt_mul_of_pos_right hB hy
        linarith
      · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
        have h1s : (3 / 2 : ℝ) * c < c / (γ₁ - 1) := by
          rw [div_eq_mul_inv c, mul_comm c]
          exact mul_lt_mul_of_pos_right hA hcpos
        linarith
    have hden_pos : 0 < c / (γ₁ - 1) + (1 - c) * (m₁ / m₂) / (γ₂ - 1) := by
      have : 0 < (3 / 2 : ℝ) * (c + (1 - c) * (m₁ / m₂)) := by positivity
      linarith
    rw [div_lt_iff₀ hden_pos]
    linarith
  linarith

/-- Equilibrium pressure consistency:
$\frac{k_B}{m(c)} (\rho_1 + \rho_2) T = p_1 + p_2$ at common temperature $T$ and
$c = \rho_1 / (\rho_1 + \rho_2)$. -/
theorem avgPressure_eq_sum {kB m₁ m₂ ρ₁ ρ₂ T : ℝ}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hρ : ρ₁ + ρ₂ ≠ 0) :
    let c := ρ₁ / (ρ₁ + ρ₂)
    speciesPressure kB (avgMass m₁ m₂ c) (globalDensity ρ₁ ρ₂) T =
      speciesPressure kB m₁ ρ₁ T + speciesPressure kB m₂ ρ₂ T := by
  dsimp only
  rw [speciesPressure_def, speciesPressure_def, speciesPressure_def, globalDensity_def,
    avgMass_eq_div hm₁ hm₂]
  have hc : ρ₁ / (ρ₁ + ρ₂) * m₂ + (1 - ρ₁ / (ρ₁ + ρ₂)) * m₁ =
      (ρ₁ * m₂ + ρ₂ * m₁) / (ρ₁ + ρ₂) := by
    field_simp [hρ]
    ring
  rw [hc]
  field_simp [hm₁, hm₂, hρ]

/-- Equilibrium internal energy consistency:
$(\rho_1 + \rho_2) \frac{k_B}{m(c) (\gamma(c) - 1)} T =
\rho_1 \varepsilon_1(T) + \rho_2 \varepsilon_2(T)$ at common temperature $T$ and
$c = \rho_1 / (\rho_1 + \rho_2)$. -/
theorem avgInternalEnergy_eq_sum {kB m₁ m₂ γ₁ γ₂ ρ₁ ρ₂ T : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    let c := ρ₁ / (ρ₁ + ρ₂)
    globalDensity ρ₁ ρ₂ *
        speciesInternalEnergy kB (avgMass m₁ m₂ c) (avgGamma m₁ m₂ γ₁ γ₂ c) T =
      ρ₁ * speciesInternalEnergy kB m₁ γ₁ T + ρ₂ * speciesInternalEnergy kB m₂ γ₂ T := by
  dsimp only
  have hρ : 0 < ρ₁ + ρ₂ := add_pos hρ₁ hρ₂
  have hc0 : 0 ≤ ρ₁ / (ρ₁ + ρ₂) := (div_pos hρ₁ hρ).le
  have hc1 : ρ₁ / (ρ₁ + ρ₂) ≤ 1 := (div_le_one hρ).mpr (by linarith)
  rw [globalDensity_def, speciesInternalEnergy_def, speciesInternalEnergy_def,
    speciesInternalEnergy_def, avgGamma_sub_one_eq hm₁ hm₂ hc0 hc1,
    avgMass_eq_div hm₁.ne' hm₂.ne']
  have hγ₁' : γ₁ - 1 ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hγ₂' : γ₂ - 1 ≠ 0 := (sub_pos.mpr hγ₂).ne'
  have hden2 : ρ₁ / (ρ₁ + ρ₂) * m₂ + (1 - ρ₁ / (ρ₁ + ρ₂)) * m₁ ≠ 0 := by
    have : 0 < ρ₁ / (ρ₁ + ρ₂) * m₂ := by positivity
    have : 0 ≤ (1 - ρ₁ / (ρ₁ + ρ₂)) * m₁ := mul_nonneg (sub_nonneg.mpr hc1) hm₁.le
    linarith
  have hden3 : ρ₁ / (ρ₁ + ρ₂) / (γ₁ - 1) +
      (1 - ρ₁ / (ρ₁ + ρ₂)) * (m₁ / m₂) / (γ₂ - 1) ≠ 0 := by
    have : 0 < ρ₁ / (ρ₁ + ρ₂) / (γ₁ - 1) := div_pos (div_pos hρ₁ hρ) (sub_pos.mpr hγ₁)
    have : 0 ≤ (1 - ρ₁ / (ρ₁ + ρ₂)) * (m₁ / m₂) / (γ₂ - 1) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (div_pos hm₁ hm₂).le) (sub_pos.mpr hγ₂).le
    linarith
  have hden1 : ρ₁ / (ρ₁ + ρ₂) + (1 - ρ₁ / (ρ₁ + ρ₂)) * (m₁ / m₂) ≠ 0 := by
    have : 0 < ρ₁ / (ρ₁ + ρ₂) := div_pos hρ₁ hρ
    have : 0 ≤ (1 - ρ₁ / (ρ₁ + ρ₂)) * (m₁ / m₂) :=
      mul_nonneg (sub_nonneg.mpr hc1) (div_pos hm₁ hm₂).le
    linarith
  have hden4 : ρ₁ * m₂ + m₁ * ρ₂ ≠ 0 := by positivity
  have hden_prod : (m₁ * m₂ / (ρ₁ / (ρ₁ + ρ₂) * m₂ + (1 - ρ₁ / (ρ₁ + ρ₂)) * m₁) *
      ((ρ₁ / (ρ₁ + ρ₂) + (1 - ρ₁ / (ρ₁ + ρ₂)) * (m₁ / m₂)) /
      (ρ₁ / (ρ₁ + ρ₂) / (γ₁ - 1) +
        (1 - ρ₁ / (ρ₁ + ρ₂)) * (m₁ / m₂) / (γ₂ - 1)))) ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (mul_ne_zero hm₁.ne' hm₂.ne') hden2)
      (div_ne_zero hden1 hden3)
  field_simp [hm₁.ne', hm₂.ne', hρ.ne', hγ₁', hγ₂', hden1, hden2, hden3, hden4, hden_prod]
  ring

/-- Sharp equilibrium characterization (repairing Section 2.2, line 240):
vanishing of all production terms of `\eqref{finale1}` — both the dynamic-pressure relaxation
terms $-3\Pi_\alpha/\tau_\alpha = 0$ and the binary interchange terms
$\hat{m}_1 = \hat{e}_1 = \hat{\omega}_1 = 0$ — is equivalent to
$v_1 = v_2 = v$, $T_1 = T_2$, and $\Pi_1 = \Pi_2 = 0$. -/
theorem equilibrium_vanishing_iff {ρ₁ ρ₂ v₁ v₂ T₁ T₂ p₁ p₂ dynP₁ dynP₂ γ₁ γ₂ τ₁ τ₂
    ψ₁₁ θ₁₁ κ₁₁ φ₁₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (_hp₁ : 0 < p₁) (_hp₂ : 0 < p₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hγ₁ : γ₁ < 5 / 3) (hγ₂ : γ₂ < 5 / 3) (hψ : 0 < ψ₁₁)
    (hmat : (stabilityMatrix θ₁₁ κ₁₁ φ₁₁).PosDef) :
    let v := globalVelocity ρ₁ v₁ ρ₂ v₂
    let u₁ := v₁ - v
    let u₂ := v₂ - v
    let Λ₁ := prodLambda u₁ u₂ T₁ T₂ p₁ p₂ dynP₁ dynP₂
    let η₁ := prodEta T₁ T₂ p₁ p₂ dynP₁ dynP₂
    let ζ₁ := prodZeta γ₁ γ₂ T₁ T₂ p₁ p₂ dynP₁ dynP₂
    (-3 * dynP₁ / τ₁ = 0 ∧ -3 * dynP₂ / τ₂ = 0 ∧
      prodMomentum ψ₁₁ Λ₁ = 0 ∧ prodEnergy θ₁₁ κ₁₁ η₁ ζ₁ = 0 ∧
      prodMomFlux κ₁₁ φ₁₁ η₁ ζ₁ = 0) ↔
      v₁ = v ∧ v₂ = v ∧ T₁ = T₂ ∧ dynP₁ = 0 ∧ dynP₂ = 0 := by
  dsimp only
  have hρ : 0 < ρ₁ + ρ₂ := add_pos hρ₁ hρ₂
  constructor
  · rintro ⟨hdyn₁eq, hdyn₂eq, hm, hE, hW⟩
    have hdyn₁ : dynP₁ = 0 := by
      have : -3 * dynP₁ = 0 := (div_eq_zero_iff.mp hdyn₁eq).resolve_right hτ₁.ne'
      linarith
    have hdyn₂ : dynP₂ = 0 := by
      have : -3 * dynP₂ = 0 := (div_eq_zero_iff.mp hdyn₂eq).resolve_right hτ₂.ne'
      linarith
    have h0 := (prodInterchange_zero_iff hψ hmat).mp ⟨hm, hE, hW⟩
    have hη : prodEta T₁ T₂ p₁ p₂ dynP₁ dynP₂ = 0 := h0.2.1
    rw [prodEta_def, hdyn₁, hdyn₂] at hη
    simp only [zero_div, sub_zero, mul_one] at hη
    have hT : T₁ = T₂ := by
      have hinv : 1 / (2 * T₁) = 1 / (2 * T₂) := sub_eq_zero.mp hη
      field_simp [hT₁.ne', hT₂.ne'] at hinv
      linarith
    have hΛ : prodLambda (v₁ - globalVelocity ρ₁ v₁ ρ₂ v₂)
        (v₂ - globalVelocity ρ₁ v₁ ρ₂ v₂) T₁ T₂ p₁ p₂ dynP₁ dynP₂ = 0 := h0.1
    rw [prodLambda_def, hdyn₁, hdyn₂, hT] at hΛ
    simp only [zero_div, sub_zero, mul_one] at hΛ
    have hu₂ : v₂ - globalVelocity ρ₁ v₁ ρ₂ v₂ =
        -(ρ₁ / ρ₂) * (v₁ - globalVelocity ρ₁ v₁ ρ₂ v₂) :=
      diffusionVel_two_eq (ρ₁ := ρ₁) (v₁ := v₁) (ρ₂ := ρ₂) (v₂ := v₂) hρ.ne' hρ₂.ne'
    rw [hu₂] at hΛ
    have hfac : -(1 + ρ₁ / ρ₂) / T₂ * (v₁ - globalVelocity ρ₁ v₁ ρ₂ v₂) = 0 := by
      have : -((v₁ - globalVelocity ρ₁ v₁ ρ₂ v₂) / T₂) +
          -(ρ₁ / ρ₂) * (v₁ - globalVelocity ρ₁ v₁ ρ₂ v₂) / T₂ =
          -(1 + ρ₁ / ρ₂) / T₂ * (v₁ - globalVelocity ρ₁ v₁ ρ₂ v₂) := by ring
      rw [← this]
      exact hΛ
    have hcoeff : -(1 + ρ₁ / ρ₂) / T₂ ≠ 0 := by
      have : 0 < 1 + ρ₁ / ρ₂ := by positivity
      exact div_ne_zero (by linarith) hT₂.ne'
    have hu₁ : v₁ - globalVelocity ρ₁ v₁ ρ₂ v₂ = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hcoeff
    have hv₁ : v₁ = globalVelocity ρ₁ v₁ ρ₂ v₂ := sub_eq_zero.mp hu₁
    rw [hu₁, mul_zero] at hu₂
    have hv₂ : v₂ = globalVelocity ρ₁ v₁ ρ₂ v₂ := sub_eq_zero.mp hu₂
    exact ⟨hv₁, hv₂, hT, hdyn₁, hdyn₂⟩
  · rintro ⟨hv₁, hv₂, hT, hdyn₁, hdyn₂⟩
    have h51 : (5 - 3 * γ₁) * T₁ ≠ 0 := mul_ne_zero (by linarith) hT₁.ne'
    have h52 : (5 - 3 * γ₂) * T₂ ≠ 0 := mul_ne_zero (by linarith) hT₂.ne'
    refine ⟨?_, ?_, ?_⟩
    · rw [hdyn₁]; ring
    · rw [hdyn₂]; ring
    · rw [prodInterchange_zero_iff hψ hmat]
      refine ⟨?_, ?_, ?_⟩
      · have hu₁ : v₁ - globalVelocity ρ₁ v₁ ρ₂ v₂ = 0 := sub_eq_zero.mpr hv₁
        have hu₂ : v₂ - globalVelocity ρ₁ v₁ ρ₂ v₂ = 0 := sub_eq_zero.mpr hv₂
        rw [prodLambda_def, hu₁, hu₂]
        simp
      · rw [prodEta_def, hdyn₁, hdyn₂, hT]
        simp
      · rw [prodZeta_def, hdyn₁, hdyn₂]
        simp

/-- Counterexample showing that vanishing of the binary interchange terms
$\hat{m}_1 = \hat{e}_1 = \hat{\omega}_1 = 0$ alone (without setting the dynamic-pressure
relaxation terms $-3\Pi_\alpha/\tau_\alpha = 0$) does not imply $\Pi_1 = \Pi_2 = 0$ under
positive pressures, temperatures, and positive-definite stability matrix. -/
theorem interchange_zero_not_implies_dynPress_zero :
    ∃ (kB m₁ m₂ γ₁ γ₂ ρ₁ ρ₂ T₁ T₂ v₁ v₂ dynP₁ dynP₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ : ℝ),
      0 < kB ∧ 0 < m₁ ∧ m₁ ≤ m₂ ∧ 1 < γ₁ ∧ γ₁ < 5 / 3 ∧ 1 < γ₂ ∧ γ₂ < 5 / 3 ∧
      0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < T₁ ∧ 0 < T₂ ∧ 0 < ψ₁₁ ∧
      (stabilityMatrix θ₁₁ κ₁₁ φ₁₁).PosDef ∧
      (let p₁ := speciesPressure kB m₁ ρ₁ T₁
       let p₂ := speciesPressure kB m₂ ρ₂ T₂
       let v := globalVelocity ρ₁ v₁ ρ₂ v₂
       let Λ₁ := prodLambda (v₁ - v) (v₂ - v) T₁ T₂ p₁ p₂ dynP₁ dynP₂
       let η₁ := prodEta T₁ T₂ p₁ p₂ dynP₁ dynP₂
       let ζ₁ := prodZeta γ₁ γ₂ T₁ T₂ p₁ p₂ dynP₁ dynP₂
       prodMomentum ψ₁₁ Λ₁ = 0 ∧ prodEnergy θ₁₁ κ₁₁ η₁ ζ₁ = 0 ∧
         prodMomFlux κ₁₁ φ₁₁ η₁ ζ₁ = 0) ∧
      dynP₁ ≠ 0 ∧ dynP₂ ≠ 0 := by
  refine ⟨1, 1, 1, 7 / 5, 7 / 5, 1, 1, 1, 1, 0, 0, 1 / 2, 1 / 2, 1, 1, 0, 1, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
    by norm_num, by norm_num⟩
  · rw [stabilityMatrix_posDef_iff]
    norm_num
  · dsimp only
    rw [globalVelocity_def, prodMomentum_def,
      prodEnergy_def, prodMomFlux_def, prodLambda_def, prodEta_def, prodZeta_def]
    norm_num

end EquilibriumSubsystem

end Papers.arxiv_2305_10802
